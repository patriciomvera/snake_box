import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2049255 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 138554572243056) (lf 90119) (lf 90119)) (lf 129205167038635) (lf 53331750412365) (lf 843831)) (node (lf 96216999387275) (lf 132504104607889) (lf 119311441748167) (lf 3359035)) (node (lf 963857191810515078) (lf 1414163272303001626) (lf 1843359) (lf 3391869)) (node (lf 53330676293663) (lf 47834057990151) (lf 129758144512202) (lf 105564793733166))) (node (node (lf 13355835527) (lf 12684992683) (lf 132506252353741) (lf 1711436585126035516)) (node (lf 114908697059469) (lf 133602945163411) (lf 15101272265) (lf 3162443)) (node (lf 87421711769747) (lf 68723570860061) (lf 1585320401054597152) (lf 123154966773776)) (node (lf 160532187676712) (lf 14027399367) (lf 139104396091597) (lf 113262180548666))) (node (node (lf 5033517067) (lf 97318524510375) (lf 133605092925651) (lf 3350935)) (node (lf 1543675923) (lf 12416622741) (lf 14698569931) (lf 3539291)) (node (lf 85837127663781805736280076) (lf 139101174472877) (lf 1892455) (lf 1884262)) (node (lf 127005875298439) (lf 129206375243915) (lf 132507057856689) (lf 117661569302606))) (node (node (lf 95118293082253) (lf 62126769446929) (lf 14832836821) (lf 3227941)) (node (lf 14161436819) (lf 101167352135830) (lf 139103053766861) (lf 3506539)) (node (lf 10551681742394114621454) (lf 106115557171377) (lf 132506789404873) (lf 133051376877596)) (node (lf 11879653513) (lf 14027432077) (lf 134156727763122) (lf 128657491050586)))) (node (node (node (lf 1204359) (lf 129204361715851) (lf 62128917192783) (lf 16443449529)) (node (lf 113809185431687) (lf 8855301943827497287824) (lf 119311441649815) (lf 3522875)) (node (lf 1269787) (lf 103916399648923) (lf 1761487) (lf 3539325)) (node (lf 106113677910173) (lf 127008023060679) (lf 129207784521898) (lf 131953073193006))) (node (node (lf 7305658333200028598407) (lf 11879686285) (lf 123709085524113) (lf 139104597410012)) (node (lf 114908697043081) (lf 1089973376486105234) (lf 51133398278171) (lf 3457359)) (node (lf 102814874558603) (lf 106115557187765) (lf 15101304993) (lf 133050571571216)) (node (lf 12081004712) (lf 14564335817) (lf 1135039063399416012) (lf 126456320278586))) (node (node (lf 10403045515) (lf 96768768688294) (lf 133605092909203) (lf 3383707)) (node (lf 3422773267) (lf 9002857885867424759956) (lf 1810525) (lf 3473761)) (node (lf 103914654638229) (lf 7084401006900703232156) (lf 6912794663) (lf 2064508)) (node (lf 1035927981128999046) (lf 1053955576194228362) (lf 132506990739632) (lf 128656685744206))) (node (node (lf 918828891648401546) (lf 106114751783081) (lf 14832803989) (lf 3162407)) (node (lf 117110136348821) (lf 35737953558581) (lf 123709890863261) (lf 3408241)) (node (lf 1288046537603203086) (lf 106115490054304) (lf 16175145161) (lf 102265185058846)) (node (lf 15637749897) (lf 8707854109071898132620) (lf 16980549875) (lf 128657893703776)))) (node (node (node (lf 2617368583) (lf 1053944578930204810) (lf 62128917192777) (lf 16376332472)) (node (lf 113811198697611) (lf 11289920813158069854226) (lf 972895731106496662) (lf 3473729)) (node (lf 32437673615379) (lf 103366643826842) (lf 1843297) (lf 86871082516496)) (node (lf 123705863938193) (lf 1035945575865450695) (lf 68726792478765) (lf 117659958689846))) (node (node (lf 92368641532038) (lf 15906218125) (lf 8265082710607389065360) (lf 1139544861982818492)) (node (lf 114910844559497) (lf 4094107701) (lf 1558296054712647706) (lf 3277139)) (node (lf 120409073868947) (lf 103916399665309) (lf 123709622460577) (lf 1425454)) (node (lf 100617059377319) (lf 15638012041) (lf 1135039063399170220) (lf 113262583201856))) (node (node (lf 13624369291) (lf 1450033) (lf 5973385299) (lf 3490077)) (node (lf 10403094675) (lf 3825655831) (lf 53332555816989) (lf 3162467)) (node (lf 6936696433977169445004) (lf 9298010295745849426076) (lf 127008828350631) (lf 105563585773596)) (node (lf 3825606697) (lf 7315529805) (lf 1990771) (lf 119861129461846))) (node (node (lf 43431850270727) (lf 132504104607919) (lf 5973401683) (lf 3326251)) (node (lf 47830836371475) (lf 12953526455) (lf 9298167940976811344076) (lf 3539313)) (node (lf 10671579287) (lf 1679561) (lf 1080992019110232232) (lf 119857371365406)) (node (lf 58827026554891) (lf 1504246261309030414) (lf 139104664576181) (lf 128658296356966)))) (node (node (node (lf 11208302727) (lf 4094042157) (lf 132505178595529) (lf 68726792364093)) (node (lf 7600842271574581174410) (lf 133603213615283) (lf 14564384981) (lf 3178821)) (node (lf 50031738740763) (lf 35738222026781) (lf 1585320401323098192) (lf 105562780467216)) (node (lf 1008911880453079196) (lf 7047028807) (lf 132507057873069) (lf 128655075131446))) (node (node (lf 1006739467) (lf 1360113478899417126) (lf 8855446076609772716176) (lf 3227907)) (node (lf 7674638247921714299016) (lf 12685058227) (lf 14832853195) (lf 3391835)) (node (lf 8043618172539944263818) (lf 139100906021021) (lf 133606435250403) (lf 1687630)) (node (lf 127004935774343) (lf 12175256455500821782538) (lf 1657386792527724592) (lf 126456722931776))) (node (node (lf 95117487743115) (lf 62126769446957) (lf 14564368595) (lf 3490079)) (node (lf 12013723795) (lf 101717107957911) (lf 68725987057741) (lf 3342697)) (node (lf 8117414155484147122316) (lf 1441187618913452080) (lf 127008761233574) (lf 123155772080156)) (node (lf 12416524455) (lf 15906480331) (lf 134706483585203) (lf 133055269191766))) (node (node (lf 25840603750407) (lf 132503030833297) (lf 5839151127) (lf 3506479)) (node (lf 100615985488007) (lf 864792845495992488) (lf 9298154428528259072156) (lf 3449251)) (node (lf 35736342749213) (lf 1630279) (lf 1630361895557480490) (lf 131951999451166)) (node (lf 102816082665643) (lf 14027448519) (lf 942183) (lf 131957099724906))))) (node (node (node (node (node (lf 155655) (lf 138554706460786) (lf 155655) (lf 155655)) (lf 129204227498123) (lf 62127843434573) (lf 712759)) (node (lf 113809185431691) (lf 8855301943827497320616) (lf 119311441748119) (lf 3391803)) (node (lf 963870386419851410) (lf 1414163272302936090) (lf 1794263) (lf 3416479)) (node (lf 53328528777233) (lf 56630151012359) (lf 129758144512170) (lf 113261375242286))) (node (node (lf 11208417415) (lf 11611234445) (lf 123709085556881) (lf 139104664527069)) (node (lf 97317584773263) (lf 133603213598867) (lf 1008925627905638600) (lf 3244363)) (node (lf 87421711769739) (lf 68723839311925) (lf 12986944727638820388896) (lf 126453501706256)) (node (lf 1417385) (lf 14564270279) (lf 139104396091565) (lf 117660227125306))) (node (node (lf 10403029131) (lf 97318524510351) (lf 133605361361107) (lf 3482023)) (node (lf 1812127763) (lf 16443187381) (lf 14698569883) (lf 3318163)) (node (lf 103914654638235) (lf 139101174472861) (lf 7047274567) (lf 1917034)) (node (lf 819750800968704134) (lf 129207314768011) (lf 132507057660081) (lf 119860592590926))) (node (node (lf 112710479126669) (lf 106114751783085) (lf 16443449557) (lf 3260709)) (node (lf 7748434236364146507923) (lf 101167352037526) (lf 139103322218709) (lf 3539307)) (node (lf 1288047087694594070) (lf 106115557105825) (lf 132506789404841) (lf 138548935098396)) (node (lf 15637815465) (lf 15906611405) (lf 133605831098546) (lf 131956025983066)))) (node (node (node (lf 1204363) (lf 129205167022219) (lf 53331750412305) (lf 15638143161)) (node (lf 96217938927759) (lf 8855301943827363070096) (lf 14430134471) (lf 3350935)) (node (lf 32437673631771) (lf 103916399583387) (lf 1761439) (lf 3383707)) (node (lf 106113677910161) (lf 118210990497927) (lf 1941613) (lf 102266795671606))) (node (node (lf 110510650499207) (lf 15906250925) (lf 132505178546321) (lf 139104597409980)) (node (lf 97317584773261) (lf 3825639475) (lf 50033349713947) (lf 3490127)) (node (lf 120409073885339) (lf 106115557187757) (lf 15101272273) (lf 138548129792016)) (node (lf 1368103) (lf 15638077641) (lf 1135039063399415980) (lf 128655343566906))) (node (node (lf 11476787339) (lf 96768768688270) (lf 981902380739747986) (lf 3244315)) (node (lf 5570256915) (lf 1499191) (lf 53332555817045) (lf 3490145)) (node (lf 103914654638221) (lf 9298023808194401697964) (lf 128108608643271) (lf 86871887822876)) (node (lf 1384489) (lf 1053962173263995018) (lf 132506990543024) (lf 131955220676686))) (node (node (lf 918828892453707914) (lf 97318524493969) (lf 16443416725) (lf 3211559)) (node (lf 98966516703378) (lf 106115288719541) (lf 139103322218653) (lf 3457393)) (node (lf 10805829787) (lf 106115489988768) (lf 16175145129) (lf 105563719991326)) (node (lf 1400875) (lf 1695823) (lf 16443662549) (lf 131956428636256)))) (node (node (node (lf 2617434119) (lf 1053944579064422538) (lf 62128917192721) (lf 134155989614776)) (node (lf 113811198697607) (lf 102816619602099) (lf 1777753) (lf 3506497)) (node (lf 50029859659795) (lf 103366643761306) (lf 53332555800657) (lf 95667175669776)) (node (lf 123708011454621) (lf 963883583378350214) (lf 13429734148749316948012) (lf 119858981978166))) (node (node (lf 109962438189190) (lf 8707709976289488486540) (lf 8855378520966094717072) (lf 3162371)) (node (lf 114910844690577) (lf 7852204085) (lf 1558296054712582170) (lf 3424599)) (node (lf 120409073868939) (lf 139100906021045) (lf 1013430876934635680) (lf 1490998)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 1974385) (lf 117660629778496))) (node (node (lf 13624500363) (lf 35737416622097) (lf 7852433491) (lf 3359007)) (node (lf 12013707411) (lf 3691405335) (lf 68725718605909) (lf 3309923)) (node (lf 8117288054694580748428) (lf 9298023808193998979228) (lf 127558852821190) (lf 113260167282716)) (node (lf 7046832169) (lf 5436448781) (lf 7852679251) (lf 126458199326806))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 5973401671) (lf 3359023)) (node (lf 47832447049751) (lf 12416639145) (lf 8265136760400524181660) (lf 3309941)) (node (lf 720663361889681550) (lf 1745097) (lf 1630362445917470794) (lf 123155906297886)) (node (lf 10994520702001000833034) (lf 1504245711217672206) (lf 16980549845) (lf 131956831289446)))) (node (node (node (lf 13355786375) (lf 7315267629) (lf 114912858284177) (lf 1711436585663037532)) (node (lf 7600842271574581174406) (lf 133602810945683) (lf 15101272279) (lf 3227973)) (node (lf 50031738707987) (lf 68723839311931) (lf 12986944727638820388896) (lf 113259361976336)) (node (lf 1008911880453079184) (lf 5973352521) (lf 139104127639757) (lf 131953610063926))) (node (node (lf 1812062219) (lf 1360113478899417102) (lf 1728595) (lf 3285391)) (node (lf 7674638256168252850316) (lf 12148170901) (lf 121510733439179) (lf 3440987)) (node (lf 8043618172539877081226) (lf 106115557138589) (lf 15705358563) (lf 1753174)) (node (lf 100617059360903) (lf 12175328513094859710474) (lf 1657386792259289136) (lf 128655746220096))) (node (node (lf 95118293049483) (lf 62125695672337) (lf 14832804051) (lf 3522847)) (node (lf 14161207443) (lf 101717107859607) (lf 68725987057693) (lf 3359083)) (node (lf 8117414157133615890572) (lf 1441187618913452064) (lf 1908841) (lf 126454307012636)) (node (lf 11342766217) (lf 13758980237) (lf 133605898215603) (lf 138552827412566))) (node (node (lf 43432789794823) (lf 106114751733905) (lf 5839052823) (lf 3522863)) (node (lf 118209782210711) (lf 1531963) (lf 1843419) (lf 3187075)) (node (lf 53328528793629) (lf 47834058006599) (lf 130307900334251) (lf 133051511095326)) (node (lf 96218878664843) (lf 14027448463) (lf 942167) (lf 133056611369066))))) (node (node (node (node (lf 141838208024582) (lf 102816082649227) (lf 53331750412361) (lf 16443580633)) (node (lf 87420906365063) (lf 8855234388183685070992) (lf 14564384967) (lf 3473723)) (node (lf 963870385950048390) (lf 1414162721943142426) (lf 1794255) (lf 3473789)) (node (lf 53330676293661) (lf 127007486189767) (lf 129758144315562) (lf 119858445107246))) (node (node (lf 13355901063) (lf 15906218155) (lf 132505178579089) (lf 139104664527037)) (node (lf 114909770817679) (lf 837769598330101906) (lf 1794139) (lf 3359055)) (node (lf 102815008792731) (lf 68723839311917) (lf 15101305049) (lf 128652524994576)) (node (lf 1482921) (lf 15638012103) (lf 132507057627309) (lf 119859250413626))) (node (node (lf 11476770955) (lf 97318524477583) (lf 133604958691475) (lf 3514795)) (node (lf 3422740499) (lf 16443220149) (lf 14698504347) (lf 3375457)) (node (lf 121506840682651) (lf 139100905971869) (lf 7047274535) (lf 1966192)) (node (lf 1035927981531660455) (lf 1053962173398221003) (lf 132506789224625) (lf 123159127523406))) (node (node (lf 112711552868493) (lf 97318524526737) (lf 14564368533) (lf 3309861)) (node (lf 1220629) (lf 100617260679318) (lf 123709890928797) (lf 3309933)) (node (lf 1288047087694594062) (lf 106115288670369) (lf 15638257865) (lf 95668115193886)) (node (lf 12416524425) (lf 14832738445) (lf 2007157) (lf 138553095848026)))) (node (node (node (lf 9799024774) (lf 837765199746654346) (lf 62127843434513) (lf 16376463576)) (node (lf 113811198713999) (lf 1466419) (lf 14430134423) (lf 3375425)) (node (lf 50029859676187) (lf 102816351084699) (lf 1695903) (lf 1179664)) (node (lf 123708011454623) (lf 127007486173319) (lf 68727060930667) (lf 105565330604086))) (node (node (lf 110512261111943) (lf 12684992653) (lf 132506252353681) (lf 139104597278908)) (node (lf 114909770817677) (lf 4094074931) (lf 1558296054712647754) (lf 3539279)) (node (lf 102815008776339) (lf 106115557187741) (lf 15101272225) (lf 1277980)) (node (lf 56628540203047) (lf 14027399305) (lf 1080994218401956012) (lf 131953878499386))) (node (node (lf 13624270987) (lf 96768768655502) (lf 1089990970819895442) (lf 3375389)) (node (lf 5570453523) (lf 3825655859) (lf 53332555817037) (lf 3514795)) (node (lf 121508719763613) (lf 9298023808194401697948) (lf 128108608643239) (lf 100066027552796)) (node (lf 3288670247) (lf 1053962173398212746) (lf 132506722107568) (lf 133054732320846))) (node (node (lf 1171471) (lf 132503030849705) (lf 9003002018649834406036) (lf 3309863)) (node (lf 116560313360530) (lf 12416639157) (lf 139103053717661) (lf 3482023)) (node (lf 10805829783) (lf 106115221553312) (lf 132506789159081) (lf 113260301500446)) (node (lf 58827026571307) (lf 1504246261309063238) (lf 16443662517) (lf 133055940280416)))) (node (node (node (lf 9597689991) (lf 3288703019) (lf 132505178595533) (lf 15571026104)) (node (lf 6420178585566483398790) (lf 100617462112403) (lf 53332287348821) (lf 3522881)) (node (lf 32437673615371) (lf 102816283967642) (lf 53332555800609) (lf 100065222246416)) (node (lf 123708011454609) (lf 1035941177416278150) (lf 139104396091627) (lf 123157516910646))) (node (node (lf 109962438246537) (lf 1433647) (lf 8855446076609906966672) (lf 3187075)) (node (lf 6493974569610265067656) (lf 7852236853) (lf 1558295504352788506) (lf 3539287)) (node (lf 8043492070650799079562) (lf 103916399599773) (lf 1859683) (lf 1523770)) (node (lf 100616656707719) (lf 1663051) (lf 1657386792527921232) (lf 119859653066816))) (node (node (lf 7453250302387237781643) (lf 62126769446959) (lf 7852466261) (lf 3408159)) (node (lf 14161191059) (lf 3691307031) (lf 68725718605853) (lf 3342691)) (node (lf 8117414157133615939732) (lf 1581121) (lf 127558852821158) (lf 117658213859356)) (node (lf 7046897705) (lf 14027432139) (lf 134706483716307) (lf 128657222615126))) (node (node (lf 43432789811215) (lf 106114751766673) (lf 5973401623) (lf 3408175)) (node (lf 100615985488019) (lf 12953526453) (lf 9298167940976811344028) (lf 3342709)) (node (lf 1318945) (lf 1745101) (lf 1630362445917470762) (lf 126454441230366)) (node (lf 10994736874783114616842) (lf 14027448523) (lf 16980549813) (lf 133056342933606)))) (node (node (node (lf 10134610055) (lf 7315234829) (lf 132506252353743) (lf 1711436585663037500)) (node (lf 7600842271574514024582) (lf 102816619585683) (lf 14564384969) (lf 3293509)) (node (lf 50031738707979) (lf 68723570860085) (lf 1585320401323098144) (lf 117657408552976)) (node (lf 434217) (lf 7047094345) (lf 139104127639725) (lf 138550679928886))) (node (node (lf 2885902347) (lf 1360113478899384334) (lf 63228026216531) (lf 3293443)) (node (lf 7674638256168252850312) (lf 16443154611) (lf 121510733439131) (lf 3473755)) (node (lf 1286173) (lf 139101174472885) (lf 16242229475) (lf 1785946)) (node (lf 127005875364007) (lf 129206509478091) (lf 13577312604388730732592) (lf 131954281152576))) (node (node (lf 112710479093899) (lf 62126769446953) (lf 16443416787) (lf 3178789)) (node (lf 12013756563) (lf 100617327796375) (lf 139103322218715) (lf 3391851)) (node (lf 1302559) (lf 1441187618913386528) (lf 1621353597059530792) (lf 128653330300956)) (node (lf 15637749927) (lf 14832771277) (lf 134156727894226) (lf 123159932829786))) (node (node (lf 43433863667727) (lf 132504104607913) (lf 12617969311018801217558) (lf 3162419)) (node (lf 118209782145159) (lf 33539064422427) (lf 1843415) (lf 3219847)) (node (lf 35736342749201) (lf 56630151028807) (lf 130307900137643) (lf 138549069316126)) (node (lf 129204361732267) (lf 936862535504150670) (lf 942135) (lf 138554169589866))))) (node (node (node (node (lf 1138823) (lf 129205167055019) (lf 62127843434569) (lf 16443580601)) (node (lf 96216999387271) (lf 8855301943827497320592) (lf 14564384919) (lf 3506491)) (node (lf 963870386419851398) (lf 103916399648939) (lf 1794207) (lf 3506557)) (node (lf 53330676293649) (lf 113812943986823) (lf 1062978719843958954) (lf 123156980039726))) (node (node (lf 13356032135) (lf 12685025453) (lf 132506252353737) (lf 139104127525053)) (node (lf 97316510998665) (lf 1089971177462849682) (lf 51133398278219) (lf 3408207)) (node (lf 102814874558611) (lf 68723839311901) (lf 15101305041) (lf 131951059927056)) (node (lf 1482925) (lf 13490512009) (lf 139104127393965) (lf 123157785346106))) (node (node (lf 13624254603) (lf 96218744414351) (lf 133605361377491) (lf 3547567)) (node (lf 5570224147) (lf 16443154581) (lf 990912328639266970) (lf 3408225)) (node (lf 121508719730843) (lf 139100905906333) (lf 6913024071) (lf 1982578)) (node (lf 1035923583082487942) (lf 981897982156300426) (lf 132506990739664) (lf 126457662455886))) (node (node (lf 112711552966797) (lf 132503030849709) (lf 16443482325) (lf 3326245)) (node (lf 99516339626131) (lf 1515577) (lf 139103322218701) (lf 3375473)) (node (lf 1288047087694561294) (lf 106115490054320) (lf 15638257833) (lf 100066161770526)) (node (lf 15637881001) (lf 15906480269) (lf 1675403390463148084) (lf 126458870415456)))) (node (node (node (lf 1543626759) (lf 1053937981860438154) (lf 62128917192781) (lf 16376463544)) (node (lf 96217938911371) (lf 32439150206995) (lf 14430036119) (lf 3408193)) (node (lf 50031738724379) (lf 103366643826858) (lf 1008926177661403294) (lf 85771570872336)) (node (lf 106113677893777) (lf 127008023044231) (lf 68726792478797) (lf 113261912113206))) (node (node (lf 110512261177481) (lf 15906349229) (lf 8855446076609906966728) (lf 139104060407996)) (node (lf 114910844559501) (lf 7852171315) (lf 12765561280206010400794) (lf 3162451)) (node (lf 102815008776331) (lf 139101174472891) (lf 15101206689) (lf 1294366)) (node (lf 10847144912192706764806) (lf 15638143177) (lf 1135037413930401964) (lf 138550948364346))) (node (node (lf 11476885643) (lf 96218677297294) (lf 1089990970954113170) (lf 3391773)) (node (lf 10134659219) (lf 3825655847) (lf 68725987057755) (lf 3539297)) (node (lf 121508719730837) (lf 9298023808194401632412) (lf 128108608413863) (lf 102265050841116)) (node (lf 3825541159) (lf 1679437) (lf 1085497268139327664) (lf 138552290541646))) (node (node (lf 17043571204103) (lf 106114751783057) (lf 1761367) (lf 3244331)) (node (lf 1237015) (lf 106115288719529) (lf 139103053652125) (lf 3506545)) (node (lf 10805829775) (lf 178126521466952) (lf 15638012073) (lf 117658348077086)) (node (lf 58827831894059) (lf 1504246261309063182) (lf 139104664576213) (lf 138553498501216)))) (node (node (node (lf 10134560903) (lf 4094009387) (lf 114912858316945) (lf 2072701)) (node (lf 7600770206283894702214) (lf 133602945179827) (lf 53332287348809) (lf 3547567)) (node (lf 50029859659787) (lf 1548349) (lf 53332287299617) (lf 102264245534736)) (node (lf 1008894837821505680) (lf 1035945575865442438) (lf 132507057873101) (lf 126456051843126))) (node (node (lf 1138699) (lf 26941189349391) (lf 8855446076609906933904) (lf 3195139)) (node (lf 7674566190327676371080) (lf 12416622771) (lf 14832853203) (lf 3359067)) (node (lf 8043618172539944263826) (lf 139100906021037) (lf 194621209362531) (lf 1572928)) (node (lf 127005875314855) (lf 58829979639883) (lf 1657386792527921200) (lf 123158187999296))) (node (node (lf 86321394720907) (lf 62125695688721) (lf 7852433429) (lf 3473695)) (node (lf 10403111059) (lf 101717107957927) (lf 68725987057749) (lf 3309929)) (node (lf 8117414157133615939724) (lf 35738221944865) (lf 127558852591782) (lf 119857237147676)) (node (lf 11879653543) (lf 14832738507) (lf 134706483716275) (lf 131955757547606))) (node (node (lf 43433863553039) (lf 132504104607917) (lf 5839151175) (lf 3457327)) (node (lf 118209782145171) (lf 12953526441) (lf 9298167940976811278492) (lf 3252619)) (node (lf 18144022470673) (lf 14228750536) (lf 1630362445917274154) (lf 128653464518686)) (node (lf 10994736881380184383498) (lf 114912858300559) (lf 1135041812513849524) (lf 138553901154406)))) (node (node (node (lf 11208351879) (lf 11879686315) (lf 132505178595473) (lf 1711436585662906428)) (node (lf 88520417992845) (lf 133603213631667) (lf 15101272277) (lf 3342661)) (node (lf 85231410240267290920763402) (lf 68723570860077) (lf 1585320401323032608) (lf 119856431841296)) (node (lf 434221) (lf 7047159881) (lf 130307900154029) (lf 105565599039546))) (node (node (lf 5033385995) (lf 1360112928808026126) (lf 12470512451469814947858) (lf 3326211)) (node (lf 7674638256168252833928) (lf 12685090997) (lf 121510733373595) (lf 3490139)) (node (lf 85837127663781805736280084) (lf 106115557073053) (lf 16242262243) (lf 1835104)) (node (lf 127005338427527) (lf 129207314784459) (lf 132507057856721) (lf 138551351017536))) (node (node (lf 112711552835723) (lf 62125695639569) (lf 14295916693) (lf 3195173)) (node (lf 14161240211) (lf 101167352135846) (lf 139103053766869) (lf 3457387)) (node (lf 17044242358287) (lf 1441187618644951072) (lf 16175145191) (lf 131951865233436)) (node (lf 12416589993) (lf 15906513101) (lf 134156727894194) (lf 126458467762266))) (node (node (lf 87420906365067) (lf 132503030800529) (lf 14564384979) (lf 3309875)) (node (lf 819742003734659206) (lf 1414163272303001642) (lf 1843407) (lf 3375485)) (node (lf 53328528793617) (lf 56630687948871) (lf 129207851638955) (lf 100067235512366)) (node (lf 102815948431499) (lf 1712209) (lf 843863) (lf 133057014022256))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e1e39082570f0d 0x201612b82610f01 0x201438982550e31 0x201620483ec8e27) (w 0x194a403c3a906ed 0x202e34688098e16 0x1c2c346480d82c6 0x2046405835c901f)) (q (w 0x32409c11902c5 0x191c34a48158416 0xd7c32286928d2b 0x42418848178cb2) (w 0x206e29c85529033 0x148240ec70b0ce5 0x2024362481f8302 0x1a02411c1671043))) (q (q (w 0x104c39146818e16 0x76417048258fe6 0xa84006482785ca 0x20ae40786729053) (w 0x201a416c2e705c1 0x1c2c373482f87aa 0x105c20d83769063 0x106e1f48376882f)) (q (w 0x93a419c6470cb5 0x20743734835840e 0x20e612a835e906f 0x20ee33b86ed0cad) (w 0xb8241ec1d70391 0x4640b2483f81de 0x8ea421c1811083 0x1d943b4884583de)))) (q (q (q (w 0x6040be8720908f 0x212e151800c9093 0xa4432e86fb0cf9 0xc6c1ac467d8342) (w 0x213e00c8032909b 0xe841ca841506ed 0x214e13385c890a3 0x2156125804d0b09)) (q (w 0x215e0fe82670b32 0x206242cc83b02c9 0x195c1ad8165062e 0x19dc32486430d1a) (w 0xadc15248198ce6 0x884112862a90b7 0x217e340868c90bb 0x60418d835b05fe))) (q (q (w 0x18ec33181a090c3 0x198e2ca85c68c77 0x1ee42af81bd0aa9 0x1e063de87810f1a) (w 0x59a431c5e90bc1 0x1eba432c35d1016 0x1e7a433c7bf065a 0x219e43383430672)) (q (w 0xa74434c2050019 0x1b1a435c3110626 0x147c436c7010e06 0x21c62b4860c90df) (w 0x1b2a439c6490dfd 0x21de34988758d9a 0x1bb435448798a3e 0x21ee13e836c8d53))))) (q (q (q (q (w 0x19e4355c6cd0d55 0x21fe19e81a890fb 0x147a329c8730ca5 0x1c0c34748739042) (w 0x4a400648818e02 0x1c2c35b4883824e 0x1a1a442c6c50d6f 0x1c0c34148878c8a)) (q (w 0x1afa445c6551113 0x1adc37f4887910e 0x484091800c911b 0xdb41138350911f) (w 0x138c1bb489186d2 0x8ac1b5489389ce 0x225e0de8248912b 0x8f433bc6430ced))) (q (q (w 0x8f244dc6911133 0x4da324c6490ce6 0xc0209bc1390016 0x1be43594139851a) (w 0x16ec32386f08ce7 0x1ecc301878c8d67 0x1d9c301876e8df3 0x227e323867a913b)) (q (w 0xd04450c26306d5 0x2296301879c9147 0xdda453c1bd05c9 0x1c0c38044e189c2) (w 0x196632286589153 0x147a455c1dd0351 0x6a2322c6450d96 0x1a641b748ad84c6)))) (q (q (q (w 0x6843208666915f 0x199e024824e8c83 0x22b2458c5e90c21 0x87c18748ad84d2) (w 0x22aa459c32b06ce 0x22ae30886150bda 0xc3a32fc65f0341 0xd7245ac311009e)) (q (w 0x81c2c248b790ee 0x22ee13883669173 0x177a45ec29f0e8d 0xa7400648bf8bd2) (w 0x230e2dd87449183 0xd72462c5390b05 0x6f412648c79136 0x232e38586a49193))) (q (q (w 0x233e1f888cd8d8a 0x178a468c7030d71 0x157c40048d38a72 0x17a430648d58fee) (w 0x2366354865691af 0x157c3e948db87e2 0x9dc1b548dd8fae 0x22b415c82de91bf)) (q (w 0x6f42ab48e1837a 0x23960de824e91c7 0x239e18d83190ec5 0xc4a40bc81702cd) (w 0x1f72333c2050cce 0x59a474c759021a 0x1732475c23d1076 0x9a412648ed90a2)))))) (q (q (q (q (q (w 0x17e43ec48ef8362 0x42c3ad47d98bfe 0xc3a478c7a90eea 0x1732479c3290526) (w 0x1baa47ac3a9075e 0x161429f48f78c86 0x13543ee48f980a2 0x161247dc7590fde)) (q (w 0x16c247ec221045e 0xdd421c48ff87be 0x1c2c36d443986e6 0xc840f783028e17) (w 0x240e129835e9203 0xa9a482c89b06bd 0xa9e187831301ba 0x241e022804b0169))) (q (q (w 0x16ba484c8310db5 0x242e2e685c907be 0x71236dc80f0db5 0x22041ad480f83b2) (w 0x1c2c37f490d8c3e 0x244615f8350921f 0x244e15b82bf0621 0xd6a48ac21f0351)) (q (w 0x217c18049178d1a 0x6a248dc35b1233 0x93412781f903be 0xc54110820e923b) (w 0x1bec319491f8622 0x684002865d1243 0x7c60f681f11247 0xd72492c2510b95)))) (q (q (q (w 0x12493c23b1056 0x32319c6350c66 0x1ba231ac0f901ea 0x87c10846e99152) (w 0x24ae38186749253 0x24a412646838d06 0x217c1814929849e 0x24be1a88366925b)) (q (w 0xdda498c1ef0e69 0x191c34449338832 0x1a262c586208c8f 0x162249ac6810dfd) (w 0x10c249bc04f00a2 0x24e62e485cb0756 0x24ee025804d0b11 0x1a9249ec5950b05))) (q (q (w 0x190c34846a59062 0x75c0e346438dd6 0x137e26f84e08dd7 0x138619983370351) (w 0x1a14418c6ed0dbd 0x89c12546858af2 0x75c125493f8442 0x250e19e862c9283)) (q (w 0x1b724a2c1ef0aed 0xbbc1b349478e06 0x20de41b823a9293 0x1aba36ec92b0db9) (w 0x6a2357c6990df6 0x1bec350492b8b46 0xee61b783b90d32 0x1c9a350c18d0e5d))))) (q (q (q (q (w 0x9543c4c78904a6 0x1c4c3c4494b846a 0x25362c686208f13 0x16e24a7c0df0019) (w 0x11841bb49518b1a 0x255629f855292a7 0xdda4abc2270691 0xe8c1bb49598942)) (q (w 0x24962c5892492b7 0x1eea4aec28d05c9 0x116c1bb495f8b0a 0x185416185f692c3) (w 0x68c14349638c1a 0x179430642878512 0xadc17c42898ab6 0x18440f3857092cb))) (q (q (w 0x78c30a49678c1a 0x25ae104824e92d3 0x18a4316822f0b59 0x23fc117889492db) (w 0x19ee359867a912b 0x1ace17081d9038d 0x25be1b682bf06d5 0xdbc00289210d31)) (q (w 0x109e21383769243 0xdda4b8c29f05c9 0xa7c18a49738852 0x25de195831292eb) (w 0xdb24bcc4630c51 0x43c3aa497b915a 0xbc1bb497d8fa2 0x26061d1839292ff)))) (q (q (q (w 0x13da4c1c8b70a39 0x148227ac4f506ea 0x1b3437744f78826 0x261e0ec81a8930b) (w 0x324c4c4670bb9 0xd724c5c049003e 0x127430649199232 0x79c308498d8ade)) (q (w 0x1cc38a498f8c1a 0xf9405c477f8efe 0x9bc125499187ba 0x3dc07e800c9327) (w 0x58c410851c932b 0x266614f85e2932f 0x19524cdc29505c1 0xe842ab499d8e06))) (q (q (w 0x8bc0d4499f8756 0x268e193835a9343 0x17224d2c3e30b5d 0x16342b949a784fa) (w 0x6c1d380329353 0x17324d6c1e51357 0x11d428e49af8abe 0x1ae64ce86b89363)) (q (w 0x267608c84b31026 0x109a4acc49f12b1 0x43425944278842 0x8ac4d249b3876e) (w 0x1af24d2c5cd0b8e 0x12b436fc6df0dda 0x6a2376c3b70af2 0x6cc00689b583f6))))))) (q (q (q (q (q (q (w 0x16941bb49b7837e 0xc3a4dcc8f50b92 0x14824ddc2bd058a 0x26fe0b289bd9042) (w 0x58a4e0c0750816 0x5dc39649c38216 0x5401949c58e1a 0x12ca00ac0bf0176)) (q (w 0x250412749c7899e 0x12c4442851c9283 0x1b2e4c286ca9393 0xfb24c2c29f0bbd) (w 0xbdc0d449cb919a 0x26f64de8162939b 0x25d24e7c4090b69 0x9ec1b649d18416))) (q (q (w 0x27561a1836893a7 0x8324ebc6c70a39 0xe5424849d9844a 0xdba4eec99513b7) (w 0x2204310469f8d3e 0x27861ff851e93bf 0x16224f1c5bf0c19 0x212a4f2c5b1044a)) (q (w 0x2c10649e78416 0x27ae410816293d3 0x27b636786951345 0x18824f7c3210601) (w 0x16e2380c7030e02 0x8c0e349f18812 0x1a624f9c2df05c2 0x1a661b786d10df6)))) (q (q (q (w 0xb8a368c2f30351 0x36c17049f583be 0x15540ec861493ef 0xadc0d449f98ace) (w 0x27f60db855493f7 0xa5c2ef49ff8ace 0x1a6c1b74a018bda 0x16d4374861a8d37)) (q (w 0x155401383929407 0x1562503c553140b 0xc1c1524a09871a 0x28362af860c9417) (w 0x1612507c5e90c51 0xb82508c1eb076a 0x4641824a138c12 0x285e0ee8570942b))) (q (q (w 0x28662f682970bc1 0x12ca50dc0ed02a5 0x1a741b74a1d8232 0x287e21285ca8d3b) (w 0x832379c6f30bcd 0x15ac0d44a21843e 0x3bc32d81669447 0x233428f465b8d2e)) (q (w 0xdba34bc07507de 0x233c290436f8d5e 0x1afe36686be8d5f 0x1472467c21f13f5) (w 0x14c1e349ed93da 0x6a24fdc5830b02 0x9e40d44a2584ee 0x8841064a2784fe))))) (q (q (q (q (w 0x3640064a29860e 0x28b62af85c69457 0xb7a517c07502c9 0x592518c2e10046) (w 0xf1a46dc07511b6 0xbc43084a3380a2 0x213e0ed884e946b 0x25aa3c4c3550f11)) (q (w 0xd84470496b811e 0x18f631e800486c3 0x1231fc63f0009 0x18e400246378c6e) (w 0x18e632e81a0800b 0x68232ec6610341 0x1c0c32741a18cca 0x194636686508c9f))) (q (q (w 0x18da330c6fb0cd1 0x1bf432f46378dfa 0x1637b80048cbf 0x1a6a32ec6f70cb9) (w 0x1b0c31e46658dee 0x19a6361869c8c7b 0x18fa338c68b0ce1 0x13c47c463f8d16)) (q (w 0x1a6e0bf89c08d17 0x6a234ec2bb01d9 0x8840d446c38bda 0x1bde46886a68d9b) (w 0x216a37dc10f13dd 0xf8c2e546fd85b2 0x2386027820e8e07 0x23e600580df123d)))) (q (q (q (w 0x6a217ec2fd0aed 0x1ae40b249c184fa 0x262622d898893df 0x28de2ef845d0bc5) (w 0xfcc51cc8d902c9 0x173411585ae9477 0x22342594a3d8b8e 0xc8426a810f0c42)) (q (w 0x29062f58a0c947f 0xd72521c33f06d5 0x26ca522c31b0c86 0x23dc2dc4a4789aa) (w 0x277e4ef835c9493 0x112a525c0db0895 0x10ec2f04a4d81c2 0x155a528c28d149f))) (q (q (w 0x28e41f74a538356 0x295603a840d1473 0x295e15080f505c1 0x183c52cc54d05bd) (w 0x29761788a5694b7 0x20b252fc55f1349 0x9444ef482d851a 0x157c2e385cd0b16)) (q (w 0x29860eb82de93bf 0x6a2531c49f1481 0x194c30d4a658ac6 0x273617a89cc8ca7) (w 0x6a2533c6b90961 0xce43164a6984ea 0x29b6146883e94d7 0x164e2c986690dc9)))))) (q (q (q (q (q (w 0xdb41b482270509 0x29be454861c8dcb 0x29c613b832b06d5 0x6a2539c58d0b69) (w 0x4240b14a75857e 0x29e62f9896c94ef 0x29ee1af86430b75 0x29f608684d50961)) (q (w 0x56c0ab80d101d9 0x27ec1eb858094ff 0xdbe1b7843e9503 0x12b2541c4050802) (w 0x21d428c4a85876e 0x13b42778376950f 0x25e623089789513 0xdaa545c58d0c35))) (q (q (w 0xe242a94a8d8502 0x172c1d585c8951f 0x2a4e29c85809523 0x17be2f784410bb9) (w 0x3254ac2970351 0xefc2c04a9781b6 0x190436c4a998b2e 0x2a6e436851c8db3)) (q (w 0xaf40d44a9d8c3e 0x2a861da83ee953f 0x2a8e2ac83a50aa9 0xc4a552c1a30385) (w 0xf5c4fd4aa7865e 0x58a554c5391526 0xebc3314aab90e6 0x17543154aad8752)))) (q (q (q (w 0x2ac60948312955f 0x2abc4fd4ab38416 0x23e607088f8955f 0xcac55ac2010625) (w 0xdc42b08a3c956f 0x27ec2b0853c947b 0x261a331c5950cc6 0xa7c16f4ab9857e)) (q (w 0x299e53381629577 0x183a37ac6410de9 0xd6c30f82e70bca 0x1b3c36386951152) (w 0x277e4ef83ff0a3e 0x2af632e866f03e9 0xd9a4efc55f13bd 0xa042e54abf85e2))) (q (q (w 0x154c01381c29583 0xadc1544ac38aaa 0x1842562c2e505c6 0x165c2c04ac78926) (w 0x2b2e2b483769593 0x2b3624e849906ed 0x2a3a567c5650aa5 0x119c4b14a8f8aca)) (q (w 0x201a568c55f141a 0x171a403c46107ba 0x17dc3084ad38b2e 0x2b5e2cd837695ab) (w 0xd7256cc31b06b5 0xbb43074adb8636 0xcdc3174add8bea 0xccc3164adf8b3a))))) (q (q (q (q (w 0x8c07f4ae18bea 0xdcc1d5896295c7 0x2b9e2ad855295cb 0x23dc30d82890b69) (w 0xa2636388a90d92 0xc42574c2ed0c21 0x17da575c3310526 0xd1c3174aed858a)) (q (w 0xbcc30a4aef8b3a 0x1852579c56715e3 0x16542b585c903be 0x2bde2fa81a895eb) (w 0x17da522ca450b75 0x191257cc571034a 0xd1c0d44afb87fe 0xc6c4c14afd868a))) (q (q (w 0x2c0614981a895ff 0xbb40d44b03836e 0x2c1e44284b2960b 0x154a584c0251301) (w 0x109c5694b0b890a 0x284e50985de95a7 0x2ba2586c3ff0b95 0x263c0d44ae98bda)) (q (w 0x2c464fc8ac2961f 0x277a589c4df141d 0xea451e4b158636 0x2c66117862c962f) (w 0x128a34cc6990a6d 0xdd42514b1b86e2 0x56258fc371163b 0xa7c1884b2181da)))) (q (q (q (w 0x2c962048a729647 0x2c9e2f682990bc1 0x13ca594c0610169 0x17a4507862b0672) (w 0x2cb62d1862a9657 0x2cbe1bb85a1141d 0x29362ee8a4d0bbd 0x27ca598c32b06cd)) (q (w 0x57c2584b33853e 0x2cd60f1857082bf 0xdda59bc59706ed 0x16743154b39877a) (w 0x166413c85ca9677 0x29e653c8376967b 0x2b2259fc6cb0b71 0xd0443f43bd877a))) (q (q (w 0x2b261b984f290ff 0x97612c825d0c81 0x19f2320c10902c9 0x4cc0064b418556) (w 0xbc41b441318262 0x1bce33486f29687 0x179a4a9c3d712a5 0x115437945e78dea)) (q (w 0x186c20782b5856a 0x17ac2ee46f58c42 0x186a5a3c441168b 0x24ca15ac621056a) (w 0x25e41bb4933882a 0x17324bcc595155a 0xa8c18a4b4983be 0x2d3635c81689697)))))))) (q (q (q (q (q (q (q (w 0x17825a7c1190966 0xf5c4b04b518536 0x2d4e14685de92c3 0x16d45aac6cb0a41) (w 0x28260e08a0896af 0x2d660e0838d0aad 0x2b3a5adc4590899 0xbcc3074acf870a)) (q (w 0x1b2c2dd4b5d8ace 0x2d8620984f716bf 0xc0a5b1c84b0621 0x21fc1b44887910e) (w 0x2d9e4e6836896cb 0x18b25b4c5f50c21 0x166c3144b6b8bea 0x2dbe2f8862c96db))) (q (q (w 0x291a5b8c6ab0dc1 0x9dc4e04b7393de 0x2dd62d189cc9383 0x18aa5bbc2f70c29) (w 0xca40d44b798456 0x2df623185f696f7 0x2cfc27b4b7f8c1e 0x9ec5344b3f8826)) (q (w 0x2e0e08784b09703 0x2a5a5c2c55b0b75 0x6fc29d4a978046 0x2bfa5c3c207049a) (w 0x136c4f64aff899e 0xc9c26d898293db 0x2e2e10383149713 0x2e36267887915b5)))) (q (q (q (w 0x25425c7c5390b11 0x20ac11d4b918c86 0xcd419881a89727 0x44408a863e972b) (w 0xd6c159861e8c7f 0x24b456d42b38646 0x45c31e492d8636 0x221425741138226)) (q (w 0x13941bb41178a3e 0x14d457344af89d2 0x118c22c85dc95cf 0x2e66043824c972f) (w 0xcec5cdc33f0351 0x2e7e1038312973b 0x2e8608c8b070a31 0x9325d1c539172d))) (q (q (w 0x92a5d2c54d0b8a 0x11642254ba784ce 0x2eae15c862c9753 0x25625d6c1b30351) (w 0x1552569c49f15a6 0x11645254baf8366 0x147444284ac9497 0x160c1ec83c69763)) (q (w 0x23341f74bb38b12 0x290e13a8a42919b 0xda25dac2a30621 0x3440ad4bb78676) (w 0xec400a4bb982ae 0x7225ddc0bf03d2 0x14e44f24bbd83ba 0xebc1bb49e59526))))) (q (q (q (q (w 0xa642f685de977f 0x2f0e0c5836c9783 0x2dea5e2c1b30491 0x3741874bc78656) (w 0x89c2e54bc98626 0x55411680689797 0x4340b24bcd82a6 0x2f4618b835c979f)) (q (w 0xc8448089351299 0x24d60d5823c9203 0x258e4b18af912cd 0x92a57cc58b0b71) (w 0x2f4e2d785c3044a 0x8f25eac89f0475 0x7bc41b467b8cf6 0xf54218483792a2))) (q (q (w 0x89c15c835297af 0x177415e82a497b3 0x8940d44bdb8bc6 0x85e10b892297bb) (w 0x2b6a491cacd0c21 0xb8a5c8c2611722 0x8942e44bdf837a 0x15640ee81c297c3)) (q (w 0x1a0c1814be38aa6 0x1fac20f872097cb 0xbfa5f3c25504a6 0x27642c046838d06) (w 0x1b742bb49d98b12 0x2fa61d785568dbb 0x148e4a886cb0a45 0x18b431583e309e5)))) (q (q (q (w 0x2fb626d890097d7 0x8e25f7c2570e2d 0x9dc598482b9056 0x2fce11785b097e3) (w 0x1562341c683047d 0xdda5fac01f0042 0x94c56d4bf788b2 0x1c005810497f3)) (q (w 0xb7c07c8a2a97f7 0x14fc2ac4bfd85c6 0x30062af855497ff 0x6940d181d7125d) (w 0xb8416f80f9038e 0x764231860e925f 0x300e2aa8ac31622 0x2cda602c5a70c5d))) (q (q (w 0x19ac0d74b3791ea 0x17a44c246378c6e 0x216c5df860e980f 0xae45058586977f) (w 0x166c314862b07ae 0xc1c25b862c8b0f 0x183c42d84c10b12 0xddc56683af149a)) (q (w 0x177c2ee80e10b0e 0x18aa2c3cb970bd2 0xadc0d4859d066e 0x161c308898f10b6) (w 0x17a42ef85dd01c2 0x160c1ec85888b0f 0x1dc03e871087b3 0x1db4039871a9417)))))) (q (q (q (q (q (w 0x18043e34c099416 0x95439b4c0b8f1e 0x303e1bf83f0981b 0x16ea608c3910051) (w 0x18043f94c13881a 0x10245ab4c158f36 0x1e5430087e696af 0x1ee4300878c982f)) (q (w 0x102446685209833 0x3076301873a9837 0x5fc38c4c1f8e66 0x1e42610c7b70ed6) (w 0x1e463a085ff0c02 0x1d04611c5ff0e75 0x309e2678748984b 0x18043a04c298e7a))) (q (q (w 0x42c3af4c2b8e66 0x2792616c7ad0ef2 0x293426084fb1636 0x2e5c2ee858708fe) (w 0x77c3074b1b9856 0xddc2b788f5185f 0x16245e082010352 0x293454c84c1177e)) (q (w 0x3845cb8b1b08fe 0x160a54cc5df0bba 0x180c3e84b1b8b32 0x104c3864bbf8f26) (w 0x1d245df84cf022e 0x180c46e41178e7e 0x2e40ba81170f36 0x156409a801902b6)))) (q (q (q (w 0x13fc1fa838d0a1a 0x14400683c717ea 0x10ec2c383130212 0x8c41178589076a) (w 0x259c2a085830456 0x110c4c48b471636 0x8041ec837708be 0x216c4c782b70352)) (q (w 0x18342ef80e10c22 0x1fca08bc5dd1532 0x13045264c318bfe 0x14245194c338bba) (w 0xdcc61984470626 0x16242c1822f022e 0x6a442d820107b2 0x2a644c78611056e))) (q (q (w 0x45e2ef85dd01c2 0x111e3fb86010f39 0x28ce3b386010ee9 0x1ec254cc40907dd) (w 0x16d42db840904aa 0x30c661887d69867 0xf642c18bf30625 0x1ec403e876a97e7)) (q (w 0x30de37b83ee986b 0x262e125898b0491 0x7e461cc3131792 0x1a9635283ee9877) (w 0x7e40d44c3d92a2 0x3106133898a987f 0x310e18a82210621 0x1562622caa30725))))) (q (q (q (q (w 0xdfc3d94c478a72 0x14e42aa437f8f72 0x312e15f830e9893 0x31360ef81d90491) (w 0x112a153c337054d 0x7f44944c4f88b6 0xadc6254c51849e 0x102c20987ca9897)) (q (w 0x133c268876298a7 0x315e21385cc98ab 0x1d3a20dc4370835 0xfba62cc7a709a2) (w 0xedc1f64c5b9196 0x317e1db83ee98bb 0x318639282650351 0x1f92631c1bb05c9))) (q (q (w 0x319662a875709b6 0x2452633c5e90c55 0xf840354c6983be 0x1a22635c0b5017a) (w 0xf8c2d646899152 0x261e489898698db 0x293a637c2071765 0xdcc27c4a4f8bca)) (q (w 0x319447d4c7186e2 0x31ce17b836c91f7 0x31d65da80df0bc1 0x18b263bc58d0eed) (w 0x242a636c62b18da 0x313a63cc249040e 0x13f42254c7b897a 0x13f43b94c7d89f6)))) (q (q (q (w 0x3206040800c98ff 0x10ba4b9c42312e5 0x16fe1ef83ab0b7e 0x320e00e80230499) (w 0xb8c16f8c859456 0x322613381a8990f 0x137c2794c8b84da 0x119c54483dd1126)) (q (w 0x894317885d191b 0x7f458d4c8f8442 0x18441d78a169923 0x285c30a4c938c1e) (w 0x324c2fb846306e6 0x10d41b88436992b 0x10de1ba8430886b 0x325e112822b0491))) (q (q (w 0x84264cc4090a3d 0x313464dc24d0096 0x32760ef81d90346 0x14f264fc27f0351) (w 0xcbc1b34ca18bae 0xdcc2138a3c9947 0x18ac646862e947b 0x32962af85c8991b)) (q (w 0xb8a653c1df0b9d 0x16543154ca9890e 0x32b61db87709957 0xdda657c3b70965) (w 0x157c3ba4cb18856 0x32d61a2862c9967 0xa4265bcacd1751 0x19b433f81af033a))))))) (q (q (q (q (q (q (w 0xc0c00880c90c7a 0x1a0411c823b05fe 0x7bc1ac868d103a 0x8ec01d8302833b) (w 0x1a34148c81d0d02 0x6760f78359033a 0x1dc2148c1ef0521 0xe8c40d466d899e)) (q (w 0x159c2aa467f875e 0x32ee18b81589973 0x32f61c980090895 0x8f265fc3c30019) (w 0x15841bb4cc190fa 0x15941bb45618b2e 0x3316028813a9987 0xd361a681a7069d))) (q (q (w 0xd3e26d886f0c3d 0x2cc2437c5ff0edd 0xd1c3184cc785e2 0xbc430a46319512) (w 0x332e280872e9993 0xaa2666c2ef06d9 0x333e15e85d901c2 0x33461b983750865)) (q (w 0xb7a669c3b70ff9 0x333c1704cd5857a 0x336607b800c99af 0xd9a66dc3410351) (w 0x92266ec2630682 0x3641544cdf8096 0x6a2670c2e305be 0xd3c3be4ce38362)))) (q (q (q (w 0xc5c16281a919ba 0x82442a434f8bca 0x337e66f824c90ab 0x8ec1f78a110eed) (w 0x1db4604840b108e 0x32ca3b2c7650e22 0x2cda423c7670c02 0x1854485860f08c6)) (q (w 0x2cde2b5890a9423 0x14ea659c4930c29 0x8145154ce5975a 0x1dca673c3110626) (w 0x21264248711030e 0x39414685e50591 0x22a409f83010c3e 0x396190864f1112))) (q (q (w 0x292a327c4090a41 0x212461044838906 0x30860fe8ba69093 0x2e22631c0fd18c5) (w 0x68c59b4b89830a 0x264003809a966f 0x40c00481068133 0x40e1518c748137)) (q (w 0x16b2083c3710cc5 0xc9c4864663844a 0x206c29c8a04921b 0xbac19e8366940b) (w 0x1f3c205872a98eb 0x33ae175836699d3 0x213a51fc3b7147d 0xdc44274ced8762))))) (q (q (q (q (w 0x266e07a899a99df 0x10c2678c3d5078d 0x240e34b1d963a 0xae41704cf38552) (w 0x33de00e82e299eb 0x324a67cc2ed0da1 0x7ec0064cfb837a 0x33fe2c6857499fb)) (q (w 0xb8a680c1fd0351 0x13c4c54d0399f6 0x1dcc0ca87109a0b 0x266e4cd81a89a0f) (w 0x832684c9891499 0x342e2c1858100a6 0x231454980531441 0x27560c489d49443))) (q (q (w 0x3b236cc6d90ab9 0x6245db4d0d88d6 0x2ff40dd800c976f 0x3446162860e9a1f) (w 0x344e390840d0f89 0x345630782bd05c1 0x16c268bc29705bd 0x156268cc58307b2)) (q (w 0xedc4af4c45988a 0xedc25a495f876a 0x34761db85789a37 0x4d2046c08d032d) (w 0xec40194d1f81ae 0x348e093800c9a43 0xc42692c277198d 0x23841884d2781ae)))) (q (q (q (w 0xca40d388f311c3 0x252613e89489a53 0x15e2695c57b0b91 0x168c31746df8dbe) (w 0x34be112830e9a5b 0x34c659981d71575 0x2f1a699c2631661 0x9041b34d358362)) (q (w 0xb2269bc32911e6 0xd9a164c45f08ba 0x4d269cc2f704d2 0x34ee5e4831300a2) (w 0x254269ec2071871 0x92a374c94d0dd2 0xcd45804d3f84e6 0x2c026a0c3150626))) (q (q (w 0xc3a6a1c27504f6 0x941714d45853e 0x2aec01182e09a8f 0x2c041704d49853e) (w 0x4026a5c023036a 0x12240804d4d8936 0x354618b830e9a9f 0x155a66ccc6319b1)) (q (w 0x34ea6a9c53b071e 0x7c67b44bf897e 0xeac1d4861499ef 0xe1e1c383fc9aab) (w 0x355e14f82930bed 0x356618a8049127d 0xc3a6adc1bb049d 0x89c66f4d599ab2)))))) (q (q (q (q (q (w 0x357e06b82e09abb 0x160a6b0c93b1069 0x1c426b1cd190456 0x3dc1704d6584ae) (w 0x359e0de82de81ef 0x2c0e1708b0305c5 0x4026b4c1b71889 0x293c30f4d6b890e)) (q (w 0xedc3b64a4f8962 0x2dfc6644d6d8eee 0x35be07e82e296ff 0x35c63078b7d0c29) (w 0x183a6b9c2f70ace 0x29404b4d7585ee 0x168c1178bd306d6 0x2c2e483df0b32))) (q (q (w 0x70c07f82770b9a 0xb6c01181a905f2 0x28342ab82c303b2 0x157c243848f0c2a) (w 0xc4216dc5090a16 0x300c4ad4bd38666 0x18424adc55f1622 0x11ec0b34b1185f2)) (q (w 0x23e647c85e09807 0x236c47b85431825 0x103442081190cae 0x14243e1454380ea) (w 0x9f41b34d778a06 0xedc466851a9af3 0xa5416f451b80ee 0x23360858756852b)))) (q (q (q (w 0x21126bdc1651082 0x183a36ec1ef0dba 0x35f61b3862b0b82 0x35f26bfc55f1585) (w 0xd9c13b8d7915ee 0x269a6bec87f1af3 0x35e42b5860f0c4a 0x17a430749a79afa)) (q (w 0x1e84268851a9af3 0x1d3c3d387a50e2e 0xedc3ee451b8f56 0x15241f84d7d8f8a) (w 0x1fec2fc87f08a93 0x233608c88cc8ff7 0x269a5bacb75134d 0xcbc3154d81939a))) (q (q (w 0x17ec2ff87f49b07 0x18043fa4d858e76 0x1cea3fac7330bfa 0x157c3fa40f381e6) (w 0x9dc4d382f10b92 0x2dd46c0834118ce 0x36060c1870c96eb 0x56c0aa804300d1)) (q (w 0x36262fe87329b0f 0x362e08781190e95 0x1cca6c6c10d0e9d 0x317c3c740f381e6) (w 0x20ec4204d8f8f32 0xcf41b44d918476 0x3656039870c9b27 0x21f611d887d07dd))))) (q (q (q (q (w 0x146a6cbc0731b21 0x60c28887a10816 0x365a0c1c74f0e2e 0x208a28dc1ef02fe) (w 0x366664c882380fa 0x35126cdc18b06d5 0x9541ae4d9d8402 0x36861f385b09b3f)) (q (w 0x94412082390e61 0xb7a6d1c1ab03d6 0x159c5bb4da585e2 0x369e03e88ea96ef) (w 0x205a6d4c6b914f9 0x2b1a6d5c25300e6 0x36b630f851d0bca 0x1c4e4a587130f79))) (q (q (w 0xa0a4a5c1df0505 0x36be05d80b703c2 0x6a45808d3705bd 0x34de1b38d3304d2) (w 0x9226d8c26f06d5 0x17826d9c30f05ae 0x22c69f4db5853e 0x36e613a836a9b6f)) (q (w 0x12ca560c5951581 0x6f464b4887910e 0x36f603981649b77 0x7bc6cb4dbf8232) (w 0x3706039876e9b2f 0x15da334c4d70cd1 0x9ac0d44dc383d6 0x135c34f4dc584ca)))) (q (q (q (w 0x17945a94dc789b2 0x19a626c866896a7 0x1b626e4c5d119c1 0x440d741d583aa) (w 0x1482008c2390476 0x372e20885b5073e 0x186a6e6c07d0edd 0x10241dc46698cd2)) (q (w 0xee626784d909ae 0xee226bc2051ab1 0x21d44a689511b96 0x1a4434988a911ee) (w 0xee62c6835d0d1e 0x4631c86610021 0x147a31cc2090495 0x136c3aa4661899e))) (q (q (w 0x373e03e81649ab3 0x21826e8c0931251 0x4543194861851a 0x374e2af860e822b) (w 0x1d5265cc1b31971 0x24941ae4dd58216 0x89448549258c42 0x24cc2e54dd7994a)) (q (w 0x376e1308c129bb3 0x37762f18a370895 0x109a4c9c1eb1325 0x23445274ddf94c6) (w 0x1b41264a4f9152 0x2f1664d8bc49bc3 0x244264dc6c51931 0xbd43084911927e))))))))) (q (q (q (q (q (q (q (q (w 0x104c3304de38bda 0x3c1cd89208cc3 0xf4c01c84570182 0x58c28e851f0c3e) (w 0x1bfc0a0813f02ca 0x1a04328865910ea 0x42c26d83010d0e 0x133c555400f8642)) (q (w 0xadc45d40398232 0x1ae44d940c18572 0x194600f8bbc87a7 0x248657e8b6f0351) (w 0x5ca57ec4d11705 0x17a43164b6f81de 0x379623189b8977b 0x256a6f3c07d124d))) (q (q (w 0xef629c881b077a 0xdda4adc1a705f1 0x37a62e588f507c6 0x4522e7cbbb0b9d) (w 0x16342db41118222 0x6a417a8368822b 0x133c30f4deb973a 0x2dbe0368b6e9bdb)) (q (w 0xdda6f7c68d06b1 0x14e42c34df18b42 0x37d607082a49be7 0x37a26fbc5950b95) (w 0x10742e64de988c2 0x37ee41d823a9bf3 0x37f62678119149d 0x311203dc07b0c7d)))) (q (q (q (w 0x4e46fe463f8a72 0xedc50e4dfd8232 0x87c11585849bff 0xa441dc85769c03) (w 0x1a3438581ef0b1a 0xa4618d825506ba 0x172c2e685a51595 0x2b2e2128cb08773)) (q (w 0x128c3084cb18772 0x24d649a82e29c07 0xabc2c981ef05fd 0xf4422a86f3033e) (w 0x1a0445486210c3e 0x2bfc346868f0736 0x133c18d835d171a 0xbfc0648b40833f))) (q (q (w 0x26d412540c98606 0xb7c66f8c84855f 0x32521e8c1bd17be 0xc022c9cc93057a) (w 0x2024340881314da 0x26d608c835d0d1a 0x29b616182bf0c55 0x9225a0ccdf190d)) (q (w 0x2cd2642ccdf0422 0x2cd64588d79075e 0x35e45de83af1511 0xebc3084c879162) (w 0x381656e85f50ae2 0x16ea4fec1e713f9 0x25741824e078812 0x1b40d581730212))))) (q (q (q (q (w 0x191c0f788450472 0xafc16f495d913e 0x1f44204e098572 0x383604786349c17) (w 0x28b24a2c3b71289 0x3bc1714e0f884e 0x2112708c1670356 0x38025f2c1ef17ca)) (q (w 0x28442e44e13809a 0x157c13889f29423 0x8145584e1585e2 0xc5411083529563) (w 0x20ec11f4e178622 0x3bc0f5883b82ce 0xb7c17083150356 0x8bc11283129c33))) (q (q (w 0x38761ff80b89c37 0x1b1432a88a91b59 0x15ac2e64dad9012 0x147423c89ea9c3f) (w 0x11d453349c99392 0xfc24e4c9c908e2 0x1b1441988cb1806 0x2444a049eb8d9e)) (q (w 0x299e03988649283 0x1612710c53907b1 0xc9c3a94e238b3e 0x389e2b58a109c4b) (w 0x38a62ec85db022d 0x136c3a585070ead 0x89c6524e2b98aa 0x8047114e2d845e)))) (q (q (q (w 0x38c6049824e9c5f 0x155a533c25314cd 0x157c3cd4e3391aa 0x9f471347978f2e) (w 0x1c6c20487269c4f 0x87c4bb4c5398a6 0x7741714e359662 0x265e08689969c6f)) (q (w 0xa7c71cc5fb0ef5 0x38f62b385569c77 0x38fe0a681450621 0x128a720c4671aad) (w 0x183c2308e43875e 0x9fc2e64e458c22 0x92a723c41f0ad6 0x1fe2724c1f904ca))) (q (q (w 0x1cba725c7c91836 0x1f40b34e4d81e6 0x9ac0d8824c9c9f 0x6c44fa824c9ca3) (w 0xef62af83bc9ca7 0x2c3a72ac5e91499 0x2ce42c04e578bd2 0x34be19b8d2e9cb3)) (q (w 0xc3a4cbc4d1132d 0xcdc55a48e191c2 0x94c03b8926956b 0x34b619b8d2c9cb7) (w 0x27c2524ca490cad 0xf0c2c249f184aa 0x386603e8e188787 0x39764f886cb1931)))))) (q (q (q (q (q (w 0x326272fc2551869 0x1f8a5afc40916be 0x1c7a730c801099e 0x1b3a731c72b099e) (w 0x19b43be465b8cb6 0x1d7c19388008cdb 0x399e02481349ccb 0x39a63af810d0fc5)) (q (w 0x39ae64c88771071 0x39b62e5842509e5 0x13441e9c3d3179d 0x34b42338e6c9cdf) (w 0x39b613c8b2d0b46 0x2f3a738c4c90a3d 0x4644e44e739066 0x6b46608c0e9ceb))) (q (q (w 0xa3441f89c2835b 0x156c5b0483f9b5a 0x2d864588d790926 0x33823b0c5fb0ec1) (w 0xb9c1714cc1836e 0x39de11e835f0356 0x185273cc3b70e49 0x6dc55d4e7b8abe)) (q (w 0x144c5c286149cfb 0x352400645138926 0x39fe0ff8312970b 0x55a740cb0113e5) (w 0x2409a4e8380c2 0x2bec3494e85800e 0xd6c41c8e6495f7 0x6a45808bd29d0f)))) (q (q (q (w 0x39fe19a8e7e97a7 0x3a2600380090275 0x3012741c3471d05 0x3382745c34709de) (w 0x3a3630a88b103ba 0xeea747c4cf1ce9 0xb446d3403f807e 0xb5432442cf859e)) (q (w 0x1c1ca43bb8d1a 0x319a324c3c70922 0x32748c59d068e 0x35a2749c8b51462) (w 0x355c3084e958a72 0x3a666be87e89d2f 0x3a6e282850d0ee1 0x32c002864b023d))) (q (q (w 0x18b42bd8d088197 0xa7c3bd411f8c56 0x192e3b785fb1d26 0x156c4238b250ef1) (w 0x3a762f686109a13 0x1f2a50fc597143d 0x1f6a74fc7c90b1a 0x1d843aa48a5914a)) (q (w 0x3a866508c928ec3 0x3a8e3fe84cf0fc1 0x3a961a5822d02a5 0x3a9e2c182211a15) (w 0x17742ef80e110b5 0x17746fa85de9d53 0x18f608e863c9beb 0x18f2755c22f0b05))))) (q (q (q (q (w 0x15bc1bb463d8236 0x3abe2f6860e9d5b 0x183a758c9e707b1 0x12e43174eb38bae) (w 0x3ade0bd87509d6b 0x26ca50ac1ef1429 0x1b7c50e4eb989a2 0x223430d46df83de)) (q (w 0x3af60f189149d77 0x3afe3b68c0f0ee9 0x1b02760c10b02c9 0x39ce75c817b1ce6) (w 0x3b0e1db810d14a9 0x1eac3bb8dbf0e49 0x1db46df871a9d8b 0x1f40bd8d7a9d8f))) (q (q (w 0x1e943e187710eae 0x13444398bce9d93 0x3b362dd87269d97 0x177a6b2cd650ef1) (w 0x3b22767c2b9058a 0x157c5294ed1979e 0x1e8442287c894a7 0x1eb40f787f89da7)) (q (w 0x1cac41b87269dab 0x1df276bc7170e4a 0x254276cc7af1082 0x69c1424edb8de2) (w 0x39c43174edd834a 0x1e8403e87689ce3 0x3b860eb82e29dbf 0x1eb2341c1ef0d05)))) (q (q (q (w 0x304c3d64bef97de 0x1f2c12b871a9dc7 0x1a2634485ca9dcb 0x1d3a773c2571825) (w 0x1c6a768cd7b1da2 0xcac1b44ee982fe 0x34642eb83149dd7 0x3bbe26d8c989ddb)) (q (w 0xc426eacdd50f45 0x1f82098ca310262 0x362c4804ec59d8a 0x3a6c3bb87690e96) (w 0x3bc6286877d0a1a 0x3bce0d385f118d9 0x4d277ac32b1b71 0x272277bc311116a))) (q (q (w 0x20fa4e4ce751b1a 0x1d5c3f2800f0642 0x3914316400f8f4a 0x1cda77cc5f5107f) (w 0x6043974efb8302 0x1cd4705872e9dfb 0x2ef277fc7390e7a 0x27e2780c5e91c8a)) (q (w 0x17ec3a34b0b9616 0x3c04782c73b1e07 0xd0c284851105e2 0x5fc534870c9e03) (w 0x159c6bc8ce094d3 0x17fc4784f07836e 0x2e41ff89bd1baa 0xdd4003801d00d6))))))) (q (q (q (q (q (q (w 0x65c15080ef0202 0x31cc6d282e30946 0x2cd464983af03d2 0x3c1c6c285e91af2) (w 0xd0419e8e8d0926 0x269c288887f065e 0x3be40d448f185e2 0xda40cb827b04ea)) (q (w 0xbc447889bd957e 0x347c17048f18a22 0x350c18888b51df3 0x3c261b38369032e) (w 0x1cbc780850911e1 0x1cbc0bd872c91e3 0x23c678088f11e17 0xda41b38281032d))) (q (q (w 0x23c647887369e03 0x1f4204810b137d 0x1cb43a287390e6a 0x3c366ea8dce937f) (w 0x4c61b38d430261 0x21fc7468493137d 0x26f44d3832f067a 0x65a4dec2f10a22)) (q (w 0x1cf2736ca711cda 0x1ce403e84091d96 0x39b4787c72d0e8a 0x14444de85030352) (w 0x1c32736c2ef05d6 0x102c3a287431582 0x3ae47658c9907fe 0x2344362873d09a2)))) (q (q (q (w 0x1f476886551012 0x140c736872d0e72 0xbac1778cdb137a 0x140c7808f0e9583) (w 0x2b065608511137a 0x1d1413e8df70e85 0x39bc76583ff0812 0x1cb439c873d00fa)) (q (w 0x26f42818ac110fe 0x36e24decf0b0e5e 0x20cc77f4ac1831e 0x9dc49c4cdb8d9e) (w 0xd0c7458ac10b46 0x20cc708823c9273 0x314c7384ac1913e 0x144449c8df78456))) (q (q (w 0x102c38649398686 0xa12708c51f0e72 0x1b3c49c823516ea 0xd0c1b38369031e) (w 0x18bc57c87449273 0x9f4629851f0992 0x2b0436786f11272 0xd9c0c782511812)) (q (w 0x26f41a182f106d2 0xbac1778a689273 0x24e40ba836906d6 0x24e639789bd0686) (w 0x1cda4dec2ed16d1 0x366a478c8f11272 0x94449a493984ea 0x24d61b4836702da))))) (q (q (q (q (w 0x1b3c44f834105e2 0x24e403b870c95f3 0x2be60d4834115f2 0xbc44d38df7157d) (w 0x6a428683411272 0x2be6286873915f2 0xda40c58b751db9 0x2be4175833d19d6)) (q (w 0x5b47704af9846a 0x33ae177836906ce 0x25f63d1897d0601 0x3b9a4e9c18b13a5) (w 0x35e43f987230ab6 0x366e39d8d850bfe 0x3b943e38b610fb1 0x23dc6cd871b0f96))) (q (q (w 0x3c1c62985210d92 0x33ac19781a5134e 0x143457c82ef13a6 0x124c74647d98a16) (w 0xbbc675832f0fb2 0x1cb23eccaf9034a 0xbc45b249a79b02 0x269a57cc7d902ea)) (q (w 0x2be417789d513a6 0x1f6647887370fb2 0x23c65c782251525 0x27563d185090f41) (w 0x1f0257cc4a519b5 0x141439e4b619aee 0x336e281873c96cb 0x3b242818f0d0edd)))) (q (q (q (w 0x35643ed4d8196c2 0x356628888fb0a06 0x360428285090fa1 0x366e26d872c9b03) (w 0x136c3e74df78e92 0x29a43974e6d8ea6 0x1cd46df870c94d3 0x3a36613851c9cdf)) (q (w 0x20cc737ce6f0e5d 0x133c6744ec98d9e 0x3852768c5210a3a 0x28d46648277153e) (w 0x1d24330870c9dc3 0x3a342498ee10e8a 0x140c3b84e8d9d92 0x3bfe5608ec98ede))) (q (q (w 0xa1411e837914a5 0x102c11583f11d7e 0x2b0438887650eda 0x94411a8c091dfe) (w 0x1b144658b65113e 0x140c38e4a538d9e 0x3afe5b0840b0e3e 0x3b843eb85030fc5)) (q (w 0x148428f85130926 0x94477f8ebf0de2 0x374c39145139812 0x17ec39485ff0bda) (w 0x9dc0d487390816 0x230a394c52118a6 0x32cc770855b18a6 0x2b0437887290926)))))) (q (q (q (q (q (w 0x3024289872f04a2 0x5d40c78e8d14a6 0x2d94178836706d2 0xda40ba818f1d1a) (w 0x1d7a394c2f106ce 0x3c0a461c80109b6 0x26fe4df849315d2 0x1db43bc8e2b1931)) (q (w 0x26fc0d44a538efa 0x6a4072875e937f 0x19544008c2d0f5a 0x35646c08b611932) (w 0x26fe5b28a53137e 0x2b046c0c07d0e71 0x3a715c2510e5e 0x141474d800f91f6))) (q (q (w 0x14444df86cf1c56 0xc846d68812937f 0x369c76f87530f9e 0x294e62a8a5311d6) (w 0x1dba6d3c9c90e5d 0xed46d389d5133a 0x294c1f5850907fa 0x27cc0d5854f01de)) (q (w 0x6a415e82df05c2 0x14742498cc9146a 0x6a24cecc55046a 0x1f6c3aa8dd501ca) (w 0x272662a89c913aa 0x1d2c0d48d8b01c9 0x14244e4877d0ed2 0x26743638af907d6)))) (q (q (q (w 0x28c05989bf18aa 0x1ca4780819704ea 0xda41b3817504a2 0x3322051c51105e2) (w 0x13dc73040e58926 0x147462985051cc6 0x162c59f44f78a42 0x2b0438887790eca)) (q (w 0x1ca644f82351812 0xdc46aa83cb070d 0x118c2eb84a31ac6 0x33dc106860f1992) (w 0x14142848101000e 0x1b3c36288cb0e52 0x338406c80e509ee 0x75c0f182e305be))) (q (q (w 0x5d4128827b04fa 0x68c177836906ce 0x144411a80a3034a 0x39657581a88147) (w 0x3afc237850f0256 0x124c77043878a22 0xe1e13b83870a42 0x4ac289846f0a1d)) (q (w 0x65c1c382851c6a 0x3c221c3c511046a 0xe1c098c18f0262 0xd9c1b480a30a22) (w 0x144e6138e10870f 0x144c3b2c18f1e11 0x28c2888387094a 0x49c749438786d2))))) (q (q (q (q (w 0x9dc0d48b0115d6 0x58c325451386ce 0x1d244e386c11066 0xb8c1fe80ef076a) (w 0x340e08cf7071a 0x17dc1b984390ae2 0xa7c0848129146a 0x38d42498cb3053a)) (q (w 0x3b7414284f71166 0xd9c1b481970a26 0xe1c28285090e7a 0x1d9428882350146) (w 0x14441b483870a0a 0x3921c3c2f10146 0x11bc287812b1c6a 0x39660481971dfe))) (q (q (w 0x2f52098c13106d1 0x32289c8f303d6 0xa7409481ab1ade 0xa144598e35047a) (w 0x129428785131382 0x4c4604819701ca 0x9441b4889f046a 0x28c408040e586ce)) (q (w 0x2bac149812705c2 0x144e6ca81648263 0x17de38e8dbd0edd 0x4242fb85131c75) (w 0x289414288b31c6a 0x144411a81970262 0x39428285090eca 0x20cc288836906ce)))) (q (q (q (w 0x4c66c0816481cb 0xe1c36782f101c9 0x2aec5bf40e58146 0xd9c1c3c1d703c6) (w 0x28c07281a505de 0xbac1778a688147 0x28c0ba836906d6 0x131c68583c88147)) (q (w 0x116400580d70b62 0x143c0808e4506ea 0x374c2b284870946 0x28c451a860f0a9a) (w 0xb1470482e113e6 0x1d12072c1a70572 0xf263a4872d1dde 0x2782007c511001d))) (q (q (w 0x1ce41e485cb1bee 0x1cb408587348a27 0x1b3c419872f0262 0x8bc113833f0a26) (w 0x8d407281a90146 0x3a6a072c0a30a22 0x1de2007c505001e 0x1d8400789971de2)) (q (w 0x374c249854d1a32 0x23ec2848a350c1e 0x8342f085050a22 0x3bc080800b01b6) (w 0x382417089f31462 0x69c19d82b9058a 0x39428480a3046a 0x3c6d3873a8a27)))))))) (q (q (q (q (q (q (q (w 0x14440d4833f11f6 0x39428285090146 0xbc40518bc70a26 0x3c5ce8f0a801f) (w 0x9f470f400f8146 0x9ec0c78c7281cb 0x13dc1ff80e48a27 0x1a0c72545f78a42)) (q (w 0x128c1da8cbf11ea 0x144428184c70e6a 0x7bc1ec87e08c97 0x1e9417f8acd03d6) (w 0xa840a6864b0a1e 0x31cc2318ccf0bae 0xa34664860f16fe 0x6ac0ee81b503ae))) (q (q (w 0x42407782e305c2 0xc5c288813102ce 0x302419682ef034a 0x3594394464b8a26) (w 0x191c465864b1c4e 0x17dc36786c51066 0x28c19682ef0346 0x1ce22fbc00f0a26)) (q (w 0x1f8a263c4c71542 0x131c3e1871f1dce 0x131e62988f70d52 0x131c32b81670e5d) (w 0x5340a180ef199e 0x15ac63982e305be 0x33242ad81e303ba 0xbbc2fb8493146a)))) (q (q (q (w 0x144c60480a3065a 0x121c71b4143801e 0x131e1778a350c1e 0x20cc4548ded1db1) (w 0x150a2fbc6cf0d8e 0x1f3c40087f704ae 0x133c3368e630f5e 0x33242b58c530a3e)) (q (w 0x17dc768849316ee 0x129428784c70bca 0x14442898c090286 0x28c196800f062e) (w 0x9ec0c7836c8287 0x1d242678dac898f 0x131c0a18b651cde 0xbbc0518317065a))) (q (q (w 0x6941c34143801e 0x394461438785de 0x1474290840907fe 0x2aec6c240e58e72) (w 0x17945ae8c930a87 0x164c17145f78c3e 0x59c14f80ef1ae6 0x389c39c807d1c32)) (q (w 0x1b3c41981310212 0xd4439782ef01ca 0x3c0d181a50286 0x196c17140e58146) (w 0x7742b583c900fa 0xbbc0728cb30e72 0x39600781430e5e 0x4c617781a31c4d))))) (q (q (q (q (w 0x1d8c3e7807d179d 0x2ddc0ee85428c97 0x150e17784931966 0x1b1c45485f70e91) (w 0x142447d85430a3a 0xc5c09880e50a0a 0x6940a1835105de 0x28c288800f0346)) (q (w 0x39620487448147 0x5fc39741438e72 0x3c2c26385438e1a 0x3e00782ef0146) (w 0x28e1b48bb71735 0x28a263c18905e2 0x28941b540a38312 0x28c1758189173a))) (q (q (w 0xbbc43d40a3801e 0x3c0c480a30bef 0x196e48a83128147 0x1f7a341c4c7001d) (w 0x1fda394c7d10bfe 0x1ca46f687db0bfe 0x183c4c085e50aae 0x1d9636388a91992)) (q (w 0xb8c65980f909ee 0xdb418b81d703c6 0x1a0c1778ceb13a6 0x142c28381890146) (w 0x1ca2051c00f0a1a 0xc8430f85e51ba6 0x22a43d287570fca 0x144447d851d0d8e)))) (q (q (q (w 0xa5c6e98d848313 0x9dc17081a9057a 0x142c1b48abf02da 0x62c21844f785e2) (w 0xd44113836d0b96 0x24bc25182b906ea 0x28d43078dd3075e 0x187c31085e50b16)) (q (w 0x24ba341c31705e2 0xed43fe8803171e 0x32bc21e828d03d6 0x2e0c18083030966) (w 0x1f6c3b187cf021e 0x13dc18b86830f5e 0x191c35b88a90312 0x147436786c50d8e))) (q (q (w 0x23ec286850b046a 0x141c17885110146 0x17fc3a04189801e 0x1c24323897d09ef) (w 0x24bc18b8683051a 0x1d24770855f157e 0x8d40c484931966 0x28c47d850d0a16)) (q (w 0xbc400785070a22 0xca40b683688313 0x349458081a905c2 0x62600782f10312) (w 0x1a0e3e180770e3d 0x7bc3fe86fb0eb9 0x175c64946fb8306 0x15345bf48039442)))))) (q (q (q (q (q (w 0x1bec6b188030a7a 0xa3411582390d06 0x3b7414281ab1b46 0x62c12882e305c2) (w 0xda455f893502da 0xbc42868507046a 0x2ba45d48a189007 0x8f243dc50b0a0e)) (q (w 0x1f8c38f868304ae 0x60c37d82fe8d07 0x23147508ea68307 0x6ac14686830306) (w 0x5b40c582e305c2 0x89c117822106da 0x8d452e887b0352 0xc5c178850d0a0e))) (q (q (w 0x2d7c74f87ce8df7 0x8e46b18ed50b6e 0x15341b682511b46 0x6ac307816d0ab6) (w 0x23ec70482c519ea 0x143428385110146 0x60a461c2f1001e 0x62c1708683051a)) (q (w 0x15341b68ea702da 0x2dfc113822f0356 0x361446181a919c2 0x23dc40183170df6) (w 0x1b3c364889f0c8e 0x23ec28582350a3a 0x14340c485110146 0x60e007850705e2)))) (q (q (q (w 0x94403b8c531d99 0xda455f89350316 0x23dc454861f062e 0x1b3c36486c7113e) (w 0x28d42ad83c90bca 0x124c65987390e92 0x144405188fb0306 0x3c28681890a0e)) (q (w 0x38d4581418385e2 0xa121e4c16d02d6 0x2afc0b5818b1c6a 0xbc40c18bc706d2) (w 0x5ae0c4800f046a 0xb8c170829f1929 0xe1c639816d0792 0xd4417781a50262))) (q (q (w 0x5ac0d281a319d6 0x3c12051c00f0146 0x89c1a8899b10f6 0xbc4263836906da) (w 0x3c05181750a16 0x269c09283128263 0xbac0d48939043e 0x2f1c0ba836906d6)) (q (w 0x4c6051800f0262 0x32cc28c80f90ec9 0x75c0f18c5305c6 0xdb418b8c2904fa) (w 0x4c41778ceb13a6 0x142c28680a302ea 0x1eaa007c00f0a0e 0x3a7c31040a38a72))))) (q (q (q (q (w 0x49457541318f9e 0x55c23480ec82d7 0x3c39b418382a2 0x63c546400f8fb2) (w 0x2e5c2b784a28313 0x25c20c5cd791162 0x8a40ac43c9803a 0x1f92234c33f06ce)) (q (w 0x4643f244c79db2 0xf7427846fb8f5e 0x1f660c78a428ecb 0x1f0a401c1190e2d) (w 0x1ff243dc7a11d8e 0x3302461c7af03de 0x3494740492f834a 0xa4c694493585e2))) (q (q (w 0xdcc1d78ad49273 0x27cc1498b7f0ae2 0x17e43f9497d85e2 0x17e43e647f38ffe) (w 0x102c62d47cd8f8e 0xd5400747ff8d8a 0x3b7c08c87c2932f 0x266e0b3816300fa)) (q (w 0x2cea4cecb7918d9 0x17a464949bf8682 0x27cc0eb8366938f 0x31643d249c985be) (w 0xb8c0eb8b0093a7 0x242a4eacca305c2 0x68c13e89e18ac6 0x9424489809443)))) (q (q (q (w 0x294e20487389487 0x1e9252ec22b0509 0x2a363a78a69821a 0x3322550c33f06d1) (w 0xb1455f4ac18abe 0x17e43a34ad59dba 0x232c2a4823c95f3 0x304c37886e7113e)) (q (w 0x1b9c2dd454984ae 0x27cc6798ce09677 0x270c409875696cb 0x2e6e42c823a96f3) (w 0x1f525dbc5f90e81 0x1f8a5e3c7f10bfe 0x17fc3aa4bd5929a 0x7045fe4c558eb6))) (q (q (w 0x25143a94bfd801a 0xca62cc7570eba 0xeb605a80bb075a 0x348246fc33f11bd) (w 0x8c46d04c5b83d2 0x1c4e11a87129967 0x2c2a65fc1291cfd 0xbb468a4b0b8ace)) (q (w 0x33ae06c8d269983 0x33d2679c56b1c29 0xa8c47c4cf5857e 0x299e0be8a6691f3) (w 0x3c1a68ac17d1b55 0x5dc7614d2185e6 0x2dfe1788b7e9a4f 0x389a25fc4bf0625))))))) (q (q (q (q (q (q (w 0x14e42ee4d2996ea 0x2b961d48ae49acb 0x32c2690c1a51a41 0x6144f64cb184f2) (w 0x5ee0bd8eca93db 0x10da6b7c40b07dd 0x2dec55f443786e6 0xca41c381a896f7)) (q (w 0x35ce17882e0870f 0x33326cac21f041d 0xbac6c9427b84f6 0x1fa26c9c1a9199b) (w 0x265c39f4da18b1a 0x2b4e5698ac09b47 0x1c926d3ce390edd 0x36ae0f78ed504ae))) (q (q (w 0x1d8c0398177179d 0x5de3be872b0fca 0xe1a4e2c9c50e5d 0x78c5bf4387844e) (w 0x33cc3074dbd834a 0x37de17882b9058a 0x3462480c10f1201 0xf443984e11845e)) (q (w 0x9c44b781a89c2b 0x147270cc5f70e62 0xcfc4504e27899e 0x368e6d187309143) (w 0x1de46168a2f0e4d 0x38de0fe824a9c57 0x1adc1808a511705 0x6547154e398d02)))) (q (q (q (w 0xd9a715c175031a 0x392e19f8e3b84c6 0x293a497c2ef125d 0x42c1804e6189aa) (w 0x13544804e6f8642 0x1da43bb874b0ee2 0x9a41e849018ef2 0x337c4ca4e7f85de)) (q (w 0x3a3651e83769d03 0x1d3c38b8073179d 0xc0d74e938f4a 0x73432f867d0cd6) (w 0xc0c11f8219055a 0x19dc0f78845142a 0x46432a86571112 0x73653089f28007))) (q (q (w 0x6a210cc28d1429 0x221465742ad937e 0x211608784d11932 0xaba442c11914a9) (w 0x23343b842af915a 0x64c7154a619b16 0x1dd44e1875a9c57 0x3a4e74987689d37)) (q (w 0xe03e80031c15 0x3da6dcc3411b71 0x6c466f4ebf853a 0x18e604086389d87) (w 0xeb2680cd010495 0x1daa763c24b0446 0x662765cefb1dfa 0x3b3605e80b900ae))))) (q (q (q (q (w 0x52e05e814b0171 0x8e611c8e5f047d 0x25c272fc4cf0e79 0x37b2359c29f0d66) (w 0x317254dc4cf1536 0xcdc5e94ed98812 0x7fc5e94edd8626 0xc5c4934bd39dba)) (q (w 0x3b7618a831103d6 0xd72770c29f1bb9 0x2d542dd482b9056 0x3ade75b876a96ab) (w 0x1d2a773c4410bc1 0x3ade75b81850302 0x3bbe3d881810ed9 0x3bc63dc81810ee9))) (q (q (w 0x1eec3da8d1b0f61 0x1bde37b8c5c9dff 0x34fa780c46b02b1 0x4643974d3f8102) (w 0x3c260cd81549e0f 0x922761c26d1d85 0x1cd2786c26d0362 0x3844fb4f0f8636)) (q (w 0x2eae15e8baa93ef 0x25fc1d94f118552 0x66c6c34f138ada 0x37406f85e29e2b) (w 0xfde1fb83c69e2f 0x1db278cc1870e19 0x13c278dc777195e 0xc6c6fe4f1d9312)))) (q (q (q (w 0x20b41804f1f9112 0x20b6349868706b6 0x178a790c3190e59 0x1cc2791c2a10892) (w 0x2b942194f2580e6 0x20e412a889a9e4f 0x3ca612a85b69137 0x1db43a98e6f0f41)) (q (w 0x226612b88989e57 0x1872796c38d0019 0x2f926a8c1eb1aa2 0x7840184be58632) (w 0x376a018c5cd0766 0x25942ef41e191ee 0x2cda797c611131e 0x35fc2af855503ae))) (q (q (w 0x3cc647387349aff 0x221a799c64306b1 0x1bdc6574f358636 0x3cde0f787428def) (w 0x1ff43e78caf0fc9 0x3cee1eb83c49e73 0x3cf63c586010f51 0x12c45eacbd50fc1)) (q (w 0x3cfe45488d11e72 0x85435881d10c75 0x114c21f8adb0566 0x1f2210ac35b0c3e) (w 0x7bc40487e11c16 0x10fe1ae892d0d1a 0x1ec43df858d147d 0x1ef43a887b50f76)))))) (q (q (q (q (q (w 0xc0406682148c77 0x1a3a066c3031e7e 0x46425846b19e7e 0x28fe40986b9125b) (w 0x3cfe3c986010fbd 0x1c6a3b2c4370ec9 0x1db43e487c30a36 0x150c39f451b8f8a)) (q (w 0x1e6430087f08a87 0x1f1401c87c29e83 0x3bbe77787c49e87 0x3d163f481810f75) (w 0x1bda7a3c1810f69 0x3b2c39f46f78232 0x1ec40c3871a9e93 0x31433e4f4b8f8a))) (q (q (w 0x74412c82ab05a2 0x2b6c1ad88130602 0x1c2434a88330c8e 0x1ec408c831b0262) (w 0x4c63b687cb0f86 0xc6c50e888d1299 0x1f743f48d7d0ee6 0x1dc212cc7b70fd6)) (q (w 0x3d143bb42ab9e8e 0x1b44c987308cfb 0x1c844208e0b0aee 0x1af452a88331062) (w 0x163450e81190d82 0x1f743f48d7d0ee6 0x297c3d449938fd6 0x1adc6574f478c02)))) (q (q (q (w 0xedc6c588869e9b 0x43c19088869e9f 0x1d0a7a9c3b71ea3 0x10242914f55995e) (w 0x179a291caff0f7a 0x18840e884530b22 0xc6c1598ad91bda 0x25342c682fc88a7)) (q (w 0x12b429184530f7a 0x1b3c34a8caf076e 0x22a4362870b0d6e 0x2f52229c51d0d8e) (w 0x1c1a291c7b50636 0x148c2048a87950e 0x3bbc0984aff8fc6 0x31c10a41318f9e))) (q (q (w 0x204c496831b0606 0x114c3bb87bb0232 0x20cc32386b71152 0x1b3c36286c70d2a) (w 0x2a1c4a640c78a3a 0xc6c0c087790812 0x1dac2048ba0842b 0x19f41db82150f7a)) (q (w 0x31e2888aff018e 0x1de210ac07710f9 0x32ba33ec7e31bfe 0x1c2c35b83b705fa) (w 0x2a1e0f78f5285fb 0x1c4257fc1ef1e9d 0xc6c4438e5b0232 0x28725d0c1ef076e))))) (q (q (q (q (w 0x2e843b588410d72 0x94c21f4ba1876e 0x1eec39281190636 0x10fe6048ba10eee) (w 0x1c7c0f7831b1cb5 0x10fe21f87e10f6a 0x13c25d0c139149d 0x396a5eac37106e6)) (q (w 0x396e38f8dff83de 0x102c03b87ff0a3d 0x3d3e2f68a0c8fff 0x31ca78ccf190e7d) (w 0x94c28d4f5784fa 0x212421f87b10e36 0x3c7c74c8a1c887f 0x1a3434788470d6e))) (q (q (w 0x212460c851b95b6 0xf8c2e582511e7e 0x297c29d898909e2 0x211e3b284c9134a) (w 0x99c74ccae90351 0x13c41f185cb03c6 0x269452f853b1312 0x132421f87310eca)) (q (w 0x1ae4657443f908e 0x1a544548924908f 0x102c28f86cf0d8e 0x1f743da871f0636) (w 0x142c21f49259aee 0x2904278443f89fa 0x146a6bbca5f07ba 0xf8c4d285cb04a2)))) (q (q (q (w 0x14ec4c484f107ba 0x35da28dc4c91aee 0x9e474c4f5989fa 0xf741f185cb04fe) (w 0x3d6429d898909e2 0x10fc27e850b0a36 0x1cc40f78de68a37 0xf8c2e5825104e6)) (q (w 0x14ec4c484f107ba 0x1dc43f087c3162a 0x132418d851b0fba 0x146e21f84fd0a16) (w 0x9cc2e5858b0569 0x1cc41ff8401080a 0x1bfc705851f0a3a 0x1b0435b88330d8a))) (q (q (w 0x1dac3dd8119195e 0x146c3da87b10f6e 0x13f428585d10992 0x21c414451b887e) (w 0x3b2c3b94de785ca 0xf7422d84f09d33 0x17942c585cb0bc2 0x187c3108273051a)) (q (w 0x191c37f87310602 0x221c36086b703de 0x3d1408c83b7195e 0x3bbc21f8e990992) (w 0xc6c27e850b0a36 0x142c76587b6887f 0x10fe28d843f09fa 0x146c21f82ab0fb9)))))))))) (q (q (q (q (q (q (w 0x3c7221fc50b09fa 0x146e554853907c6 0x147c12886890d8d 0x1db4388840b171a) (w 0x1782344c31b0ee6 0x116c23386470272 0xf8c31084f10e12 0x2e8209cc4c90b16)) (q (w 0x2e86346868f0d02 0x4e42e5825115b6 0x13243b286890232 0x21c61046898636) (w 0x263c150800d0352 0x13c422d84670bc2 0x2ba41398a1f0c72 0x1a344048e0a943f))) (q (q (w 0x9441398adb0e62 0x1cc40cf87c49843 0x16cc12882731842 0xc0442f8ad8833f) (w 0x1784308828d05ce 0xf74278845b08ce 0x46409c819f0b96 0x142c2e886890e5e)) (q (w 0x3a6409cc31b09fa 0x1cfa0cfc4fd0a16 0x13f409c819f0302 0x102c4398a2e8273) (w 0x287c0078730833f 0x67c38c86010f1a 0x1ee43db87b10992 0x46427e843f0a36)))) (q (q (q (w 0x3b2c28581390ed6 0x13f428581390f6e 0x13243b289248273 0x142c27e87dd0556) (w 0xf7438146898272 0x2b6457d8b3c8e07 0x119c30882e719f2 0x2ba4513870309e2)) (q (w 0xaac34486010f26 0x4e43ee87b50fbe 0x10fc28d850b0992 0x273474e413989fa) (w 0x13c438182771382 0x13f46bb853b1312 0x62438a42ab8272 0x265c70c4189973a))) (q (q (w 0x1a26285872e887f 0x6a41eb8e010e05 0x3324233856b09e2 0x1e5242fca3515d2) (w 0x4e43f3885f0c02 0x217e27e82ab0a36 0x265c17888bb0e61 0x63c39186010e2a)) (q (w 0xa044b74873829a 0x62430087230352 0x6267ab88df087e 0x464264819f10e6) (w 0x5d40bf8188887f 0x1a2442f8739087e 0xaac28d813909ea 0x3644ed413989fa))))) (q (q (q (q (w 0x63c2e741898012 0xf941f183dd0502 0x10fe30087928557 0x2bc209cc1390e79) (w 0x62442d45cf8ad6 0x4e609c874890b7 0x178451a885b0c21 0x1c3242dc45b08ce)) (q (w 0x2d4c30f485f82fa 0x67c39248738602 0x249622482a491bf 0x5d40c7819f0e45) (w 0xe7e1cf86d89383 0x1b3c36386470199 0x33664c886d1932 0x12b428f840506dd))) (q (q (w 0x1a3434986b710ea 0xacc0e885e6880b 0x11542028ad915b6 0x163c2c883b708a6) (w 0x2a0a202c6210c3e 0x21d4256851f08a2 0x101437f87070d6e 0xe7a202c3b708a6)) (q (w 0x254428c8b2503a6 0xbf420486c50dce 0x1ef43dd87b70b1a 0xc6c18e831f0f62) (w 0x191c0628300863f 0x1b0432a8813080a 0x19f408c8f1f0302 0x1ef4062c5d10ef2)))) (q (q (q (w 0x6045d080cc873f 0x1fe43dd87770232 0xde457340cd8ba2 0x23dc62e8573164a) (w 0x1bfc38288cb0e16 0xedc4a6858d0812 0x4c4066839f080b 0x146c18f850b04b2)) (q (w 0x1324237854109fa 0x1bf2098c1390ba2 0x3aec657431f81b2 0x151c778439f8b1a) (w 0x1c2c64c8c5d0ae6 0x102437f82891196 0xedc062894d0b1a 0x3162378259019a))) (q (q (w 0xc0a066cecb1931 0x191c2c281eb1e0e 0x13c438483e307ae 0x3142f284670c3e) (w 0x4c427e850b0e72 0x4c44b384c90272 0x31609c84fd17aa 0x114e4a6888d195d)) (q (w 0x187c38388750199 0x1edc4b384c90bca 0x2f5409880c50f7a 0x4e427e850b0e72) (w 0xdf41e786f2818b 0x1bdc1cf845509e2 0x14ec3dd80c71312 0x10243dc85d10992)))))) (q (q (q (q (w 0x1dac08c87b70f7a 0x1b1477d8c98819b 0x132421d892d0d6e 0x318c10489dc86fb) (w 0x16142c087310bae 0xf8c1eb837d001e 0x1ef45ea846709e2 0x3344b387b70272)) (q (w 0x1dac3dc86010f1a 0x1ce4062831b063a 0x4c427e8bd50a16 0x37f2062c13908de) (w 0x4c632a80cd9112 0xc761ee83e51775 0xdf6306854b0bb9 0x16344a289091a11))) (q (q (w 0x11563bc87730eee 0x14d432382190bbd 0xedc65786df0d82 0x11543a182198232) (w 0x285222ac60d0e72 0x1e6c360864705a6 0xedc1cf8caf169e 0x12b2169c07d0232)) (q (w 0x20cc35b88411ada 0x147c21d86cf0d8a 0x1cfc6418c530922 0x9342a1806d012e) (w 0x153413187d919be 0x3aa439881a90a96 0x1844306845505ea 0x11565bb82fb146a)))) (w 0x1c6c43a817f0cc1 0x6a430d87d90e0e 0x1f143e5876d1d3e 0xa8f))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,18943669410329915909079727572120764447),(2,218254266155014),(7,100611824025647),(8,6125540256393235927987932551790632),(10,62871522110316105037914252),(24,596757224603021240072737521798),(28,309514329630138465305336471574),(31,12175328513094859710491),(61,15089792469102649106447),(70,67707483638684205618266255),(76,927837191354318991),(77,117659959279767),(81,8966158076143817539642),(96,1085473625216540847),(98,343045005639630267544795933911632210255931),(99,21925134043909900487850247135544708002255414616123),(100,6368958884011645846577117779017768),(101,25087350714439489479065606),(102,1032515439619671655611281924127),(114,131947905556559),(121,117659958239255),(123,968375087236792467),(129,1099011912359174291),(131,626470808782878213465190285513),(136,1751932692720738310),(137,1824007878944710662),(138,13577366650333239771184),(139,1099011915513610422),(143,626471413319574997075018350763),(152,710651029405472784137509625887),(155,981886983952629915),(156,5111768931825248716213776148971579),(161,131955220553809),(165,62871116281940435107168392),(175,104575478007447634317598735),(181,842273747780231325),(187,708177872841365309530366246959),(189,3579078221848289452046),(193,56826155070416369027793036),(196,569517707998579937309007175827),(197,76473524226181793593098409),(206,18943669410322057190275958781503733807),(207,29319845682366284873023505),(208,222104838832168),(214,255041945181199821217651351566),(230,8486331036855090684078),(234,3874275662227241861164),(240,15680241426590918516753),(248,32340684347767820887670790),(266,24181431311148993462222865),(267,18438037404183536125165574),(268,4949509614492260563728624028868639),(284,747778050492341194612722188326),(300,326709956706777189055988631770224998973499),(302,1842034374364004401),(317,869295344739156113),(323,1080969475564880016),(324,106695673137442950270910544),(328,309519165923789298674753200160),(330,828762948898177171),(339,76473487157030168680571050),(341,8892326051758547902609),(342,9335151508811681267880),(343,7121253956603356496011),(345,114859759342597481028821024),(346,940872212995096054234085949512),(356,7859263338288086687922),(359,23878388113937700028153887),(361,326701314716593466648681481434195609116703),(365,132506655056023),(382,1022571117394871315027036971067),(398,8597178146578054250641),(399,102266997989527),(422,1135012671898730652),(423,2732104016214008096447423082221740781618839581),(432,8523265060698026549423),(439,34457559077345613054541842),(446,9003105609687802462407),(447,8486466149785069477952),(451,9298028311794096201905),(463,309520072839559989372977274906),(470,53198934889708114599313542),(476,1085484072388919469),(477,11843057419692470886414),(478,73451135930705170285379758),(481,1062978719373934731),(484,8965959893569615552647),(488,1040432681274704047),(489,264946977058585738679398146062),(492,129207784546474),(507,8043721780623295242378),(514,4685546137609459657245335354990652),(523,116562259992721),(525,39881627076877574323610770959315894412),(531,132506252378321),(538,1080987069898670224),(539,1008923428546789520),(540,1080987070167130256),(543,119858982084698),(547,138553901629564),(553,309519165923766794971609792538),(554,12254392352751220727686099636024524137398616270928197064548411),(564,66498041350774506225090708),(577,119861331779735),(599,123709890822301),(607,66800641758581733673123996),(611,708177872841491411418101317646),(619,842270998598623371),(623,139103053766856),(624,139100906021032),(634,1135030266232520860),(635,1884247),(649,106114214764689),(653,623995230714383416589069009102),(657,7707909931336695836263705259753531),(673,123155906691105),(675,179610698154631202021096814316113897391482653641498702),(676,279805884750195533073965260814),(688,8892398125847945208020),(707,1139544312159944886),(713,76171255940843680185082023),(735,1067481219825541326),(743,132505648160937),(755,4317051569788533702696),(759,1139544311555875029),(763,1085473625350676640),(792,9335151509361906786461),(793,213856219643910),(794,100615985488010),(795,30829600828698431366184966),(796,1058442681200550027),(797,5111761502069282085085689812615227),(798,1824007880823758854),(799,73450914551752541345202310),(800,1288114707726852110),(801,3023169),(802,1932097572630560800),(803,3547451),(804,38219726978965011892785803203463151766),(805,5801393130689613225708247631265823),(807,12987016787981637378080),(808,1049465169229701263),(809,1292601820317581404),(812,3514655),(813,6936818043813035835546),(814,218256548134952),(815,216057524879400),(816,106390084321065885076029457),(817,1080994218401956011),(818,218258695880776),(819,846779546028261515),(820,122417759324490955542503496),(822,9298140884736309698590),(824,3350827),(825,3449175),(827,3481903),(829,34155991687194967395319822),(830,7018307999974621793804271076630587),(831,1094503917571219657),(832,3383611),(833,747788327321254800621033611302),(834,1418692713071067178),(836,1761310),(837,1090000867430719627),(842,3547457),(843,240188175867049786649616834577),(844,4206317070399232901192),(845,3579064710499651502097),(846,116560246251666),(847,224306009833544),(848,123708011454494),(850,1661872248267030542),(852,3481935),(853,3514703),(855,29319698112943135964528654),(856,53340385092371818682350289003013963802),(857,73450729886136376067539078),(859,3383643),(860,2842911),(863,3514715),(865,134706483265704),(869,3023201),(870,103915929821352),(872,101717107966124),(877,2974017),(878,32644945066125572801159182),(882,72542670448848202592682128),(884,37783101309053563100954672),(885,1035925232752582790),(886,32342381650910976496230442),(890,63140865383268445518138264389539209288),(892,117660630564928),(893,9298140900131283918875),(896,1878069771338743868),(897,132505983885488),(901,3383659),(905,1080969473349263407),(916,126458468679770),(944,133055269535772),(946,76170591772482038329360528),(959,6715398548333900587023),(960,68311392862410090492641326),(963,8264925050529462878257),(964,1080959577744744497),(968,15436791990),(971,1049438776252481590),(998,133056343687246),(1004,106114483200145),(1017,133057014972528),(1018,16242229430),(1021,133056612319338),(1023,29319845682389375690997777),(1025,6862837363796154212368),(1026,12322934001327489499206),(1027,14832836817),(1028,3383583),(1029,2629919),(1030,1445673074652561430),(1031,1035929631336022183),(1032,1292568831210160160),(1033,10551947470165694996502),(1034,1058448728246075526),(1035,19647110820264355939139598),(1036,750248187656341085507639566350),(1037,1094503917638443206),(1038,3383599),(1039,12986944725439260139551),(1040,2892063),(1041,13023757126250176700438),(1042,8855473062466563088465),(1043,100617260703894),(1044,1094475326778589318),(1045,19647258394225192691089440),(1046,1059731987518848873676346228762),(1047,119311240405195),(1048,3481963),(1049,3547423),(1050,1058448728514674830),(1051,309519165923712734181814820878),(1052,11806425149669892284448),(1053,14206428078128464511811598),(1054,1035927981732978822),(1055,9335151502765776666808),(1056,10551947470165694996494),(1057,86441775180659589822799886),(1058,279806791223248854758038175773),(1059,10588913034053053702170),(1060,1008911880251637793),(1061,1094477525801844870),(1062,11806479192865622130736),(1063,13423141001),(1064,8892366588004559020166),(1065,1085497268139057325),(1066,1062978716488294539),(1067,1085496714558021771),(1068,1364608281359892494),(1069,40379965873410446815107250483516416186),(1070,139104596893867),(1071,79169199546399),(1072,443220316574990212290379595807),(1073,139104530088114),(1074,19647258394216945615552526),(1075,851266649557827642),(1076,842269349062525062),(1077,6936818045462168944774),(1079,117658348216350),(1080,134156593594569),(1081,7708093149182888012823166202634266),(1082,3514721),(1083,2892097),(1084,1445708812874547232),(1085,5801308950768048777645503533146144),(1086,24181431311148993462222862),(1087,139101174472872),(1088,3121473),(1089,102814874558598),(1090,279801954855811037397201969169),(1091,27808651491857247890653210),(1092,3416379),(1093,2580767),(1094,3121499),(1095,87421711769734),(1096,76169447916704787734986908),(1097,139103322218696),(1098,9298240007366338158752),(1099,1040432131049119914),(1100,15680241395252085268494),(1101,34154552733070276633559054),(1102,117659959279646),(1103,3547439),(1104,869290946961080477),(1105,1139516820342284448),(1106,138552827887740),(1107,1040432131183337622),(1108,3416445),(1109,1094493469056270503),(1110,106114953126063),(1111,213310893555784),(1112,139104530137272),(1113,869297544769192109),(1114,103366643826827),(1115,1589806406616612896),(1116,1062978718233223343),(1117,1085473625686343855),(1118,102816619585650),(1119,139104530219186),(1120,842273747645841542),(1121,9298212957725321977899),(1122,1094504467595583658),(1123,19647258394225192422604814),(1124,1040432131049119886),(1125,3383631),(1126,981870484633411611),(1127,833264349233897640),(1128,3416411),(1129,1094503917571162290),(1130,1135035207524417638),(1131,139104530268376),(1132,2744607),(1133,24181431293125797785845777),(1134,1049456368438526038),(1135,4746440406025918371235399106551834),(1136,8633923006042299809964),(1137,1044962120432017583),(1138,1040432130981970062),(1139,1134992872366907451),(1140,8265123215508995563547),(1141,14508844000472858901004302),(1142,72846340956976084891861126),(1143,869295345141883022),(1144,1094503917571096749),(1145,869297544702107818),(1146,132505715417264),(1147,3481969),(1148,9003105611335123452051),(1149,1135030266030686301),(1150,129206173802669),(1151,1135039063399211180),(1152,4868357726708106529163214493966366),(1153,11806208971939372072977),(1154,19647110820272602746191886),(1155,6494024117452704669832),(1156,3023211),(1157,9298244509318241452204),(1158,37783211921949165929889821),(1159,3121515),(1160,76169300342752747478810766),(1161,102816753819802),(1162,98967926169768),(1163,1855518784631537696),(1164,19647258443766438262210586),(1165,19647258443769736931311642),(1166,6899915548466227757198),(1167,8633918497494601515146),(1168,9335146996964307304605),(1169,134154848665784),(1170,73450176591902205642440883),(1171,19647258394225192691040270),(1172,8633913992245169733770),(1173,1139543212782157992),(1174,12765561280206010277919),(1175,8929264569304701395113),(1176,102261762416683),(1177,132505379938511),(1178,72846267003352858871840936),(1179,129207784136843),(1180,8633945524040772264110),(1181,129207784038539),(1182,1139543212648317098),(1183,103915594293390),(1184,932341341543014539),(1185,1139544860908855477),(1186,109411771653779054783848495),(1187,3416427),(1188,1085473625686335657),(1189,8855301948225745174700),(1190,14020088508102268911676),(1191,116008879734918),(1192,13577366650333239574576),(1193,121510599155912),(1194,1089999768255258822),(1195,7084401006900703273116),(1196,15101272268),(1197,864792845495935144),(1198,8782736492798451267549151449448495),(1199,71333707672649395509747776),(1200,121510196502728),(1201,76171255940843682332836040),(1202,864792845495984296),(1203,1099010265910542536),(1204,118759605280937),(1205,1058442130840871051),(1206,9335151511563212128460),(1207,106115020226720),(1208,1094477526070509718),(1209,123709286916241),(1210,1094477526070542490),(1211,869297544030929050),(1212,1139543212648243404),(1213,869295895233290400),(1214,5111766455643270619336960078364840),(1215,954875282531164297),(1216,977398780709625990),(1217,29319845722916825407553568),(1218,1099011914909311159),(1219,842274846687944858),(1220,133605831188693),(1221,792729753094414482),(1222,134154848641193),(1223,16376332457),(1224,8154384215269987958920),(1225,21925134052080998258663105355092679466063824904224),(1226,118209782145162),(1227,106115153797167),(1228,1094498968359362743),(1229,5801308950768048777592174132060182),(1230,9335151511563211866289),(1231,127007620407462),(1232,130304812941480),(1233,11806479192865420607517),(1234,9298244509318241820880),(1235,85771571437601),(1236,13356005721448725102666),(1237,13356040329),(1238,13356179593),(1239,132506654998704),(1240,12986944727638752886807),(1241,104576031414278396255133725),(1242,3732416480631746550397719739105311),(1243,8523206506205483950226),(1244,8892375597952793968813),(1245,134702725243050),(1246,139102717927605),(1247,1139544861915488429),(1248,38219219782533982870261288298623524890),(1249,10551803340134145040406),(1250,86871888756769),(1251,9335147007963316027559),(1252,69520355917831526730317998),(1253,1589814654229102662),(1254,12953526444),(1255,13577312604388730871887),(1256,8966176068551893532811),(1257,8265123232005697019962),(1258,76471679376112044857458838),(1259,1873550777474809888),(1260,8670987639222433071242),(1263,596756919013758955509357445152),(1264,76171219020334484220641449),(1265,1099010816136118481),(1266,76171292834334579537576138),(1267,8966176068551625236614),(1268,837765199746654355),(1269,106690913674791253176475662),(1270,4612122915974116999197),(1271,1562766664964194318),(1272,111225344855148633803726895),(1273,8486331036855090659496),(1274,824256049930616982),(1275,116010826260627),(1276,127008761381033),(1277,8707921672962785788108),(1278,1040455771153162409),(1279,127008761110697),(1280,133605830877365),(1281,37783212016548400826384464),(1282,73450914556265487358607560),(1283,8560329705974331457736),(1284,1040455772629557383),(1285,711647911263723535),(1286,134156593717464),(1287,139104530301148),(1288,9298244508215508598956),(1289,8966135552647921811606),(1291,1080992019110232231),(1292,133604757135541),(1293,544757696995555425099690688652),(1294,12765561280205473407007),(1296,9298244509318174482601),(1297,132506788987052),(1298,1085473625149415592),(1299,132503232192657),(1300,851278747542053002),(1301,98416425255046),(1302,132506990731472),(1303,10551893412126692425745),(1304,101167352135815),(1305,126456052301854),(1306,134154915684535),(1307,133605831123122),(1308,24181431311140196295327758),(1309,23879015370781403396653070),(1310,9298244509318174744777),(1311,27808651527885493341773846),(1312,1094507216106094805),(1313,119310837670039),(1314,309519165813032273038830600224),(1315,104576695564619044209549341),(1316,1292595222710714416),(1317,981904030141407383),(1318,9003105606939157643476),(1319,1032515441575152628765896966170),(1320,134156726722611),(1321,113257281757265),(1322,34155069322960886986653713),(1323,1094475876803010707),(1324,8597223194669492920498),(1325,9003051564291103056050),(1326,8855504605810728960144),(1327,9298244509318174712016),(1328,981871590654828571),(1329,1094507216106168533),(1330,1085495618804547756),(1331,2398346971400487747601),(1332,8043618117555973234715),(1333,1139544860908806301),(1334,139104060121269),(1335,1878069771875745852),(1336,1085473625619144864),(1337,13577366650333239771216),(1338,103916265373864),(1339,1288114707726852118),(1340,9335133493865228107976),(1341,34155991687204313848217632),(1342,12765709898993713274909),(1343,66498742345067554189582476),(1344,8707921672962987213006),(1346,12765628834750780817487),(1347,309517351981630540618521763869),(1348,139103053611165),(1349,14020088509751939129436),(1350,8043618171433854951451),(1351,127008761372873),(1352,132506990485680),(1353,1094504467595583690),(1354,1094475326778867880),(1355,116009685147786),(1356,12322934001327489499150),(1357,37783211944481459865616416),(1358,37783211944482009621430304),(1359,134702188298408),(1360,869295894763405469),(1361,127008761258150),(1362,819750801304248454),(1363,1139516821147566234),(1364,73450951463264434129682638),(1365,29319845686869884500394006),(1366,1139543212648243401),(1367,5132051339918259620950751416254652),(1368,846779546028187787),(1369,1058449279075721355),(1370,1139539910891774106),(1371,1058452027854921882),(1372,103916265373863),(1373,1094477526137757862),(1374,32038452888361113923944458),(1375,106115490046128),(1376,1085494518286393527),(1377,8560329705972183711912),(1378,8929061901822569136274),(1379,16376070233),(1380,8265136760399987286172),(1381,132505379938449),(1382,14564384972),(1383,127008761307337),(1384,9298249016766092779736),(1385,72846451646458173509345463),(1386,74055561757846763080106128),(1387,1139541013624946888),(1388,11806479192865622130720),(1389,11806479192865622065184),(1390,139103791669429),(1391,1139539913106481325),(1392,139102986395829),(1393,819746952006787218),(1394,138554707157193),(1396,133605159788725),(1397,842273747780214938),(1398,1135041812513849533),(1399,1139539913106366621),(1400,127557845835945),(1401,127008090022057),(1402,1139543212648235177),(1403,139104663994536),(1404,1982567),(1406,12765583798204147130397),(1407,3205006987011381251101328037863471),(1408,842273747646120104),(1409,8523238036351483216022),(1410,101717107900584),(1411,1589821252104175642),(1412,977398780709626007),(1413,127008761372841),(1414,132506990280785),(1415,134154915578028),(1416,9002983991055104770216),(1417,1139544312226996424),(1418,596756919013758955509357436960),(1419,9298244509318174679241),(1420,1139544862049927341),(1421,1085496717980573866),(1422,67707852749232456777400464),(1423,123159866687693),(1424,544757697290793402271590924428),(1425,1094478076094898330),(1426,111225787599529900205940815),(1427,133604757168309),(1428,53199119357155448965939336),(1429,626471110829816136789755789499),(1430,1139544862318100653),(1431,9335147008512400982216),(1432,869297544769175725),(1433,73450729886136926427529384),(1434,9335147007963316027569),(1435,1135039612953428137),(1436,1058462474557808840),(1437,1855545175863590960),(1438,1085496716772614289),(1439,34156139337730741036646417),(1440,828762948562706598),(1441,106115490046112),(1442,133605831123154),(1443,133605831139541),(1444,1085495067505270953),(1445,1094477525197996179),(1446,1562766114872803342),(1448,1099011913835520147),(1450,34155991763778153507848224),(1451,34156139369260888915304480),(1452,1044962121035997319),(1453,1089990971155439762),(1454,134155922235561),(1455,34155991763780352463994912),(1456,113255738163278),(1457,8965964399367460831366),(1458,599232499111769452597506064552),(1459,106115489956000),(1460,139102717935797),(1461,139102986404021),(1462,1139544861915709645),(1463,720663361888641039),(1464,2974031),(1465,2535566147130843000300927109513230),(1466,16980517057),(1467,127008090103977),(1468,86446239585456102966550550),(1469,7121285486199331717288),(1470,1135041812513890484),(1471,9298249011815740006580),(1472,106114953126033),(1473,12765561280206010277917),(1474,8965959894120512241802),(1475,68613440138143526198296711),(1476,4612122915974116933661),(1477,1058448728716075162),(1478,309514329630138468605683433504),(1479,1094503917571096746),(1480,309519165923712737481087778833),(1481,1445681871819456526),(1482,103916399558813),(1483,133605831155925),(1484,792729752825897095),(1485,14508844018487257410519054),(1487,1058449279075868826),(1489,1094503917571219669),(1490,72846377854976078946623630),(1491,1085463729074946190),(1492,981904030141407378),(1493,139102986346675),(1494,1040430481714544807),(1495,1044962122311000233),(1496,29319845736440270149992480),(1497,8670987648019868237962),(1498,1094478076094660755),(1499,1884275),(1500,8117414157133615882380),(1502,139104530170044),(1503,119861130215514),(1504,133605830910133),(1505,869295894964723857),(1506,579425760714622238660811366566),(1507,128658297241706),(1508,103366643761299),(1509,1085497266528559277),(1510,544755278406032920444406988938),(1511,10551947455322220896270),(1512,1441255788969852960),(1513,9334894775043940892811),(1514,1135030266232520905),(1515,8265082710607321956496),(1516,9298023808193931911324),(1517,8966135548799832473746),(1518,130304208887976),(1519,1040432681274695830),(1520,1085495065357689003),(1521,8523413684433464967302),(1522,264938815628572115872812056590),(1523,67707557569739948162424879),(1524,1040450824424702118),(1525,76473561110659443088392348),(1526,309519165923789295375412863002),(1527,8855274904080005603375),(1528,1085473625619234989),(1529,76171182131347188388020378),(1530,127008760782983),(1531,119311173255368),(1532,96718677547955175890878481),(1533,117659959222411),(1534,8523224525001234464906),(1535,1089999768187879590),(1536,132506655146150),(1537,10551929462364255281166),(1538,1139531665762648237),(1539,1139544311555645623),(1540,927828394320977935),(1541,126457663111246),(1542,105560699969583),(1543,12322888959833724805134),(1544,4665484109443757495728421985124487),(1545,13577312602188029493265),(1546,131956831862896),(1547,126458871070816),(1548,126456723587136),(1549,34155733468823776722681870),(1550,1753143),(1551,1753270),(1553,1753191),(1554,1884374),(1555,138544975421531),(1556,138553095626845),(1557,1884342),(1558,8855274911783164182555),(1559,134155989295273),(1560,131956832125040),(1561,911186135677808726171221499951),(1562,7600923336362504347663),(1563,1562793056464879630),(1564,846779546095444138),(1565,846779546095444141),(1566,309519165923712745178675937294),(1567,842272098110234792),(1568,8892118868581959295122),(1569,102816283992218),(1570,8523413693231168536710),(1571,1094503917571063974),(1572,1094503917638443174),(1573,102816753819818),(1574,101716571013289),(1575,995415378779332754),(1576,6862977020473640075402),(1577,1080977169931051089),(1578,126458199769116),(1579,1085495068646342832),(1580,7342811698354348181614135569932316),(1581,15637487750),(1582,12322906976431257542726),(1583,12322906976431257542670),(1584,70728802072555694746058768),(1585,968374537145409671),(1586,1135026963334570077),(1587,139104530301116),(1588,101716906614955),(1589,435806883542358030672054009992),(1590,9335151511563211866284),(1591,71032730812578761746538634),(1592,1135028616763613340),(1593,106114684625056),(1594,1139516820879220912),(1595,8633787863964255625246),(1596,623994626140594960057253593254),(1597,995413179554291858),(1598,123709286932626),(1599,118208103972894),(1600,788210208870621318),(1601,96768768532615),(1602,8633913992795529773222),(1603,1139544309005484189),(1604,1085466478122492072),(1605,132503232192687),(1606,1139540462124204220),(1607,1139525618113028267),(1608,1085496717980590253),(1609,1099010265910280359),(1610,76171255940843680185090215),(1611,130303873360038),(1612,12987016787981905813536),(1613,15200626076827052007456),(1614,1053944579802652841),(1615,1085466478122467473),(1616,134705611301043),(1617,1139516821147680944),(1618,132506990731440),(1619,8892393620597372297385),(1620,977399328988913830),(1621,1139544862318485692),(1622,8043492043707663343646),(1623,12765628834750780792858),(1624,132505379643537),(1625,138554573168781),(1626,1139544860908757149),(1627,981904029940023442),(1628,127008761045161),(1629,8117274542246028476477),(1630,65894353330339971014918343),(1631,102815948316811),(1632,127555631227030),(1633,128108608520396),(1634,8043694749126906568850),(1635,869297544702066861),(1636,127557845917879),(1637,1843230),(1638,1139516820879220896),(1639,134704335896755),(1640,1080981022584717456),(1641,9298212923638247186507),(1642,1103483076057931942),(1643,9039854957905986379926),(1644,7932924208295196156042),(1645,1761370),(1646,1139516820946280621),(1647,96768768655499),(1648,8929061902373466046630),(1649,824257699600760999),(1650,8634098642579275219111),(1651,6936818041062713122950),(1652,9298086833846011830353),(1653,103366643605651),(1654,15637733513),(1655,13758685321),(1656,981899631557959818),(1657,8892380088356335665329),(1658,103916131229846),(1659,101167351849095),(1660,12416639148),(1661,9003092073048182218919),(1662,788225054022451334),(1663,13356005721448725102634),(1664,8670780459345184620686),(1665,9003092073048182218902),(1666,792729752087707787),(1667,7121168378859754864656),(1669,8707921672960638042284),(1670,134702255218834),(1671,6789226074074862731402),(1672,127556033904821),(1673,8265069165717538734161),(1674,2398328957001978265617),(1675,1094475876803190950),(1676,9298240006267967209642),(1677,12765628834200420999194),(1678,13355924648408021327914),(1679,8043492070650799120522),(1680,1139537711801491625),(1681,842259452384067718),(1682,1085473625619226797),(1683,34156102417216046910119953),(1684,1085473625417810089),(1685,8892389116999019921579),(1686,1139543211641364653),(1687,1139541010403442861),(1688,73450729886136926427553966),(1689,869297544769167533),(1690,7121294495598079500455),(1691,7121289991998519304367),(1692,106115489980585),(1693,65893947393870761792094364),(1694,1058449279075877039),(1695,1085463728873414795),(1696,6899906535768945041562),(1697,7121285486199533084817),(1698,1094478076094898346),(1699,896317493198766215),(1700,1094477526137757831),(1701,6899911046515666509959),(1702,8302012201159990853766),(1703,8006783231187345358982),(1704,114854852747382799903588395),(1705,8634121186418619629703),(1706,14027399352),(1707,9298262511619103187123),(1708,1134992874514653270),(1709,824254950485901447),(1710,851276548451647627),(1711,828762948696760467),(1712,8670987630975357599883),(1713,9298240006267967250602),(1714,1099011915513651410),(1715,1040432681274720431),(1716,69823804974949733793865862),(1717,977367990692626566),(1719,12322861933837510909966),(1720,1135040162575089844),(1721,106115154460822),(1722,134155989426345),(1723,5111768931825728390110886202392792),(1724,139104530268344),(1725,86446239585456102966550542),(1726,8265123242997524987979),(1727,76171219020334487576166574),(1728,113252852031503),(1729,1139544861982597307),(1730,16242229462),(1731,544755279439118145865691332752),(1732,1491059),(1733,711654509138894875),(1734,6862891406993494630427),(1735,827014676003959742973000204302),(1736,225322920576877649162462814222),(1737,9334921796641973665952),(1738,1053939631262097546),(1739,264946673646399610962649014289),(1740,279803768724178316658479456278),(1741,85770296369245),(1742,8966176069101918019757),(1743,11806425149670160719904),(1744,8634085101539662078048),(1745,123158255820974),(1746,106115154460838),(1747,133055269552158),(1748,10588994098295986184221),(1749,594281947880267333963476230187),(1750,86747216522172054309928992),(1751,4868293345967603203088656224075916),(1752,869298093920878737),(1753,56826413437437686773571754),(1754,1099011913835569335),(1755,1085463728873529489),(1756,1139516820207960209),(1757,1067480117562171565),(1758,9298248990374592127145),(1759,86441553675605619815735313),(1760,7895918079570966880271),(1761,1630397080600928330),(1762,98967926202513),(1763,1837537373954220104),(1764,6863017558368784269427),(1765,111234162421339913628229664),(1766,7895918079573114609679),(1767,10551893420373096783898),(1768,70729798237268071574225031),(1769,134156593717432),(1770,7896044218846057586715),(1771,76171219020335037667475627),(1772,1085497266797142192),(1773,13577312602188029632529),(1774,8966135553199758000274),(1775,1094507216106168529),(1776,96768768655375),(1777,133605159870645),(1778,9039990091185789468845),(1779,601694173906050288695307788426),(1780,1085489020795486384),(1781,869289297358094493),(1782,14020088509750865256508),(1783,1855518784631537712),(1784,1139543212782420168),(1785,1139544312159985846),(1786,9003105606937009897652),(1787,8892199942172217614513),(1788,1085495068646301872),(1789,1292559484488859662),(1790,8458542304514273450104985848602655),(1791,264943047090355745753244368913),(1792,129206173704365),(1793,9003020031948765069496),(1794,76473413563709757532315816),(1795,13577312602189237706800),(1796,103916131229862),(1797,86441553765684210439553055),(1798,824254949747777679),(1799,1085497268072358100),(1800,76171182140359338062487722),(1801,1058443230822129803),(1802,1040432681274703918),(1803,76169411027718040785748122),(1804,8892199938872944361518),(1805,130304678666394),(1806,6493907013966452818001),(1807,132505111232681),(1808,1094503917571121322),(1809,1058458625931321514),(1810,7600761188634916823101),(1811,12987070831177367224352),(1812,1094503916228755635),(1813,708174246322318525155548987471),(1814,132506654843053),(1815,1058458625931436205),(1816,932341341542989959),(1817,76170849923287685826216038),(1818,869297544769151130),(1819,1058442681200779406),(1820,8377239354492949303023205873852442),(1821,869298094524981421),(1822,127006881947814),(1823,995398333932773533),(1824,9298262516566905512115),(1825,1049461873044013268),(1826,1099001469213524152),(1827,132505044066449),(1828,842269349196734606),(1829,869295894897729693),(1830,117659959279639),(1831,10551893420373096783894),(1832,824254950418817166),(1833,824254950418858126),(1834,9335147000265929572564),(1835,1139544310884499628),(1836,8707921672962383143112),(1837,36224383817068255530060829392864927776),(1838,279807093454708262015361998880),(1839,119855156830301),(1840,1032515441575152628214060523546),(1841,9298140877039728304144),(1842,9298239962829606625341),(1843,8043492070650799079567),(1844,8855419025868774957083),(1845,279803768724178326555694850080),(1846,9298086840441269624910),(1847,11585118260681968443421),(1848,106394807241541537069924384),(1849,32342344752912628957028366),(1850,29319845736439718850330655),(1851,6491118844266153468700924303376398),(1852,8633724794875492786192),(1853,132506655064248),(1854,8966158054153451397289),(1855,1040437629077020841),(1856,7932924207195684651159),(1857,76472675437228434505547921),(1858,981871590655615111),(1859,792357796324418850233786949664),(1860,981886983952621703),(1861,139101979648157),(1862,76171219020334487509303500),(1863,37782510941182860168790047),(1864,1139544312159510685),(1865,5801308944722386652897029327806496),(1866,601709892007956818701038461062),(1867,76170296584027418222059699),(1869,708171221535739103332985470998),(1871,8855491110951476633678),(1872,8855473108101799239847),(1873,9298212975316300472413),(1874,41875144472763757057525538908229812372),(1875,8707921672960839467182),(1876,9003105606937009922230),(1877,1058470169930997930),(1878,128107333386409),(1879,133606233538741),(1880,73450914529229594131062918),(1881,1094502268035072179),(1882,1139540462795317436),(1883,864778000343506977),(1884,104576031436796394391986205),(1886,128105185681579),(1887,968376736571383955),(1888,10551803340134145040398),(1889,1085468127255666827),(1890,5801348568476083368658189708288032),(1891,435807790716392139002450395270),(1892,86867459096606),(1893,105563720261665),(1894,4543774792309250200223153719959688),(1895,133605830926517),(1896,871585957584250565214088134688),(1897,747786513489713412628992614414),(1898,8855491099955487432747),(1899,41875550224941885146564326238527291406),(1900,100949475383920686996774982),(1901,15938549891768062181424),(1902,463043377573595008880301309966),(1903,7600896314764337471503),(1904,73450582451812418142527634),(1905,911196411325873973292039536657),(1906,8855364976073895190575),(1907,1099011914171326642),(1908,7600707130046225326111),(1909,869297544769151136),(1910,5111773884190569820362239156502682),(1911,8265069192108837552161),(1913,9335147007963584495797),(1914,869297544030847121),(1915,65893393987040002270527634),(1916,539797474468438131381311332490),(1918,86867928686625),(1919,856725237389638869256136818714),(1920,74054823978158554413744268),(1921,1982551),(1922,1982678),(1924,4543804502870635771214118203326608),(1925,86871888371745),(1926,1085468127255675049),(1927,102262970523709),(1928,9335142493365619548306),(1929,4888595568657767060404891605606545),(1930,37222846517228019213326998165016182928),(1931,133605830647955),(1932,123154966519841),(1933,856725236946700783730016108570),(1935,1032515439619671655611617468447),(1936,85766269542459),(1937,1094498968694874259),(1938,95659592130575),(1939,76171255940832136789590160),(1940,13577312604388730609711),(1941,777488611213829415970521333810),(1942,1040445326731919498),(1943,9003105606939023245494),(1944,1135009371148263485),(1945,1661864000654606384),(1946,309512818472836928721450778650),(1947,128646820257835),(1948,856730678146176996341057290266),(1949,1053963823470985419),(1950,126456320933946),(1951,126458468417626),(1952,128658296979562),(1953,37222805957340318574729013610982662166),(1954,8634085138372831223839),(1955,623994626214535076332345704503),(1956,123158188507169),(1957,8265069192107898028065),(1958,15237492540627860709402),(1959,1094507216106094773),(1960,37782326473734976247775261),(1961,309517351981630540618521722909),(1962,12766200791903456845850)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2049255,get4 s2049255 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2049255 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c922c7cc770ef1 0x163c08c819f195e 0x1b1c35b88a90c36 0x264c629851f0d8a) (w 0x1fa22c8c175031e 0x1cc4169854311be 0xcfc3ec88a11686 0x164439781190352)) (q (w 0x11542f285ed0a8e 0x2ddc27e84f50a36 0x142c06281390992 0x177c17a892488ab) (w 0x1b6651a86110bba 0x1c6c62982890cc1 0xa263e287cb1d3e 0x1dcc30089970ecd))) (q (q (w 0x3ba414446df8eea 0x1f143b685470a26 0xbdc4b48c728a8f 0x1cc41698f408de7) (w 0x1cbc66481a91142 0x151c2c886f30ae2 0x302a169c9670bca 0x314c7a180ef1ae6)) (q (w 0x151e3e28175031e 0x6a419f8e0106d5 0x1db42a386f78de6 0x272472588aa8a8f) (w 0x1c5237ec2f11b4a 0x27040cf87058c02 0x63c0ba8119182e 0x1bdc264814d0dfa)))) (q (q (q (w 0x16042eb85470e5e 0x17b41f183d705a6 0x2f544b3885b06ee 0x142c22a84fd09ea) (w 0x31409c82fb0992 0x1cb2062c7490e7a 0x31c12c413982f2 0x9666d087ea818f)) (q (w 0x1db47778f1f13ad 0xb4e3e287c30f62 0x32222aca850eed 0x1612064c2ff059a) (w 0x74410d80c903d6 0x191c4548ad90c42 0x260c36786c70d2a 0xf5c1f1831b0a3a))) (q (q (w 0x1c02064c4c90926 0x146436286c705fa 0x3d0460a84090b1a 0xb3630285dc8437) (w 0x151e52f85c70a76 0x31e2e880c705a5 0x17840d482b706d1 0x17943ec8513062e)) (q (w 0xe7c0ba854308a6 0x1dcc3f589930232 0x19f43fc46f78fd2 0x1bf61db89a88cfb) (w 0x1c2c29a867d0e86 0x179436285dd0d6e 0x5d40c785911da2 0x163c17e84048e03))))) (q (q (q (q (w 0x1f644e642fd8eee 0x32bc18b872506d2 0xbf408c8dfd0d36 0x1b1436386470d6e) (w 0x1d1420485190d9e 0x25ea17ec6f70e02 0x3c2f287310b22 0x86c2ee8a0105e2)) (q (w 0x1cf437b82fd0a76 0x31c39c835509ea 0x118427883e30a8e 0x1324249847f100e) (w 0x314292850b08de 0x7f467c82e0818f 0xc143c68731051a 0x191c08c86011c16))) (q (q (w 0x1ed43b587b91066 0x3b2c28e80c90d9e 0x174426482d30e7e 0x146c243850b0926) (w 0x254c063858503d6 0x149427883e317aa 0x1dca064c0c508c2 0x147410dc7dd1c16)) (q (w 0x19e432c887510f6 0x9c43988c090476 0xaac6f4854304a2 0xaae24982fb0992) (w 0xbc41718ea105c1 0x7ac06482ab1856 0x31c28d85810b0a 0x13c4403895307c6)))) (q (q (q (w 0x142c24384f517aa 0x1d2406284610a4a 0x31e18c8886818b 0x1f143e18afd0ea5) (w 0xaae18c89168193 0x1edc3ac81790ee5 0x24b422a41799d6e 0xbf6139824c85a7)) (q (w 0x13ca22ac4fd0e7d 0x2aa429c83e30bde 0x16461b88ac88a8f 0x1a6e3b684090ef1) (w 0xd6237bc3a11035 0xafc17c435984aa 0x38e448b470197d6 0x1edc3ac8d8b0632))) (q (q (w 0x218a383c1790fba 0x1c0242dc48d063e 0x3aa42a5849108b6 0xdf4248470189fa) (w 0x32416987b486fb 0x1b1434a86b706b6 0xc74629851f0d9e 0x2fac18b8349044e)) (q (w 0xdf421d845b09e6 0x1c1c3808ae90332 0x263c30684c90abe 0x22c442d82e70bd2) (w 0x142c27e817905f6 0x6a411387028193 0x177c2798beb056e 0x32429d89670bde)))))) (q (q (q (q (q (w 0x17a44c788b10b22 0x8643b940c989fa 0xc763f487dd0f8a 0x1f2c3fc82190ef1) (w 0x20e43218c328433 0x86610c87e28bdf 0x3c10c8ecb0bdd 0x9242c58731063a)) (q (w 0xd1c42e862b133a 0x3aa416b82b70352 0x15a42b2853b0bbe 0xbec26480c91512) (w 0x156c45882e7131e 0x13f406285e90c1a 0x258432440c98a16 0x29b40d488fd07ae))) (q (q (w 0x151c4b3859518ce 0x17a44c788b10b22 0x1b4680421989fa 0x210457482510e62) (w 0x20cc3ca835f1072 0x24b436086010d2a 0x1edc3f387eb0ee6 0x1adc64d431d8fba)) (q (w 0x1cbc4968c0b0bdf 0x162c5574649982a 0x23dc1ad89cf062e 0x326436786c90d2a) (w 0x19243e187b50fc6 0x22c4173898f063a 0x10ec2f4860d0ab6 0x3a4472b8ae91e92)))) (q (q (q (w 0x15a42b283a50922 0x32410c84ef1512 0x183427e850b10b6 0xbec26485e91162) (w 0x7bc37640c9818a 0xb4c08c8b4c8433 0xc7631185e085a7 0x19260ba8db10a85)) (q (w 0x36c2380cd8b0601 0x216c2484707831e 0x15942a5837708b6 0x26fc633853b07c6) (w 0x1b6417a81a910fe 0x17a4458860d131e 0x32606282fb0192 0x362c3808a510961))) (q (q (w 0x1b1435b86cf0c8e 0x39607285188db3 0x142c78586d90a39 0x17a424d84930e7e) (w 0x13245f5873d062e 0x3142f4849b08c2 0x32424e8a890192 0x13f427a40c5818a)) (q (w 0x1cdc09c872e8193 0x13d671287ce8273 0x2e6a42dc0c50e69 0x2f3c396486d83d6) (w 0x103412b8b3a90f7 0x1f0c341871f103a 0x36a474946838fc6 0x1e943d7874f0ed2))))) (q (q (q (q (w 0x1d4c53e876c90ff 0x245e4408d9e91bf 0x1fe43bc8e6916e5 0x254e74f861a924b) (w 0x25863a686010eb5 0x139627284e91d19 0x30fa3ffc3b70ffd 0x38fc18989698532)) (q (w 0x1a5a4bdc145029a 0x1e9c1db86978816 0x1e843d587690e2e 0x1d944d2856312f6) (w 0x27823b2c1750992 0x2ac45b149938346 0xec03880ca937f 0x1adc1f784ad195e))) (q (q (w 0x102c28f86c51196 0x1ddc388803b876e 0xc4c4b4831080e3 0x25a60df8b988197) (w 0x67c0b288470e49 0x1eec3ff87188e4b 0x211c0b247ff8f62 0x297c4038d76908f)) (q (w 0x275e425891e9383 0x276e0e080fd12e1 0x3514591804f1a45 0x139627289c093bb) (w 0x1a5c01d49c18192 0x1c0c1398717030e 0xedc27e84f10f4e 0x13243d087ab0f3e)))) (q (q (q (w 0x2624064813d018a 0x1c0a01dc9c10a76 0x2f0427e84f11916 0x270429d89890076) (w 0x61e4e08c2a8077 0x26924f0c4831425 0x27842e78b330c0e 0x61c14f8999130a)) (q (w 0x216c27e84f107ba 0x270429d89890076 0x1d94450403b8e7a 0x30451081a90fb2) (w 0x119c4c485e10a76 0x142c38184f108b6 0x1d96062827109fa 0x265c1ee8f470f15))) (q (q (w 0x1cc427e87a709e2 0x61c4a48934934b 0x14ec4c489a5065a 0x324062876509ca) (w 0x25ec1b541878076 0x13f438184f08ecb 0x265c21f493584e2 0x13f449a87dd0f0a)) (q (w 0x139429d87df1312 0xee064803b030e 0x61e35e88310df9 0x10fe5588d23137d) (w 0x2542272c48d12e1 0x21d43738c9906ae 0xd5e20486e10e16 0x254401e8f4d0dcd))))))) (q (q (q (q (q (q (w 0x1b54338825d03e6 0xd5c4d485770a6e 0x163420483250646 0x1eb43d383b7080a) (w 0x1e843d587af0f3e 0x25320f9c2350a82 0x1fa43f586fd121e 0x30fc12745778fde)) (q (w 0x12442ab801d0ace 0x32338c38f037e 0x3134247820501c6 0x263c30a85570bae) (w 0xcd40d481b30ace 0x19c421f8147029e 0x3a7c2ba40e3964e 0x1d0a0a7c7cf0f92))) (q (q (w 0x1af4418814f0dda 0xc3c08481eb0962 0x263c5ca85350622 0x38c21d85db0baa) (w 0x1c9403840e38992 0x93c424806d0e7e 0x7e411982650212 0x354c2b381a90196)) (q (w 0x15d609e843f037e 0x1ce2338c1b31c79 0x19c40d483350aea 0x12141f183e5164e) (w 0x142c0718acd08fe 0x13242e884fd03e6 0xe3c0df855881c7 0x1b5665c81a88aeb)))) (q (q (q (w 0x2f042ba843f066a 0x174426481f301c6 0x32427e803b018a 0x10241ab86e881c7) (w 0x1e9c39886fd04aa 0x1eac3d7879f0f5a 0x34743a141f38f42 0x1474362870b06af)) (q (w 0x60c0f581750e7e 0x14d400681290626 0x163c72e46e98926 0x1e1603887728e4b) (w 0x2124604883302ca 0x51425880b70d82 0x243e09e84c90212 0x24d64c7895b0c21))) (q (q (w 0x1ce24a4c2590fdd 0x175c022837d0dd2 0x3407f82990bb6 0x220c5da83110626) (w 0x2e6c3c246e993ba 0x7ac38988491812 0xf741f280b70212 0x13c471f891f061e)) (q (w 0xbe430884670bae 0x7401185570ace 0x4f45938491002e 0x276c39c838f000e) (w 0x1cc4062853503e6 0x23823c2c4c90a16 0x1e142ed85d5126a 0x31429a81f313b6))))) (q (q (q (q (w 0x7ac1ab47858992 0x1c2c7aa81090626 0x3b2c28e86c50d6e 0x1e1424987390e7e) (w 0x14d40f9850b0dd2 0xec06484fd01c6 0x1ffa1abc4c9018a 0xb7a374cc091dba)) (q (w 0x1e1614f8cf9036e 0x241c76587130dd1 0x7942bb891f062a 0x185439c85d71296) (w 0x1cc42b3850b131e 0x1324062853503e6 0x347454e87fc8dd3 0xc542f081eb0bca))) (q (q (w 0x24d628e86c50e16 0x155c2eb81d90c1d 0x11fc2428ecb126a 0x124c39c85770a16) (w 0x5340a383170dd2 0xcd419881a90ace 0x13f429a81f306ae 0x1324062803b0192)) (q (w 0x245c4a6414d81c6 0xd5e4ed89dc83e7 0x1c841db8d130429 0x2d7a10ac7e90fd6) (w 0x22dc3ff457784aa 0x32fc0d446e98a3e 0x22de44189d68fff 0x10ec2ec890f123d)))) (q (q (q (w 0x3cbc01180190922 0x276c5fa85590e72 0x22dc3988735071e 0xf742858b0b0ffe) (w 0x13f439a8bc107ca 0x245e16a8d8e8047 0x11fc24282cd0aa5 0x5344c484f10046)) (q (w 0x32406284fd01c6 0x5fc34b40238e7a 0x5144508b6681c7 0x5361968d390196) (w 0xa247728493167d 0x1f3c74f87cb0e36 0x1e1c10a42898f8a 0x245c72742158fd6))) (q (q (w 0x227c41988cb047e 0x1c428f86cf0d8a 0x85462982cd9812 0x60c0ba818f0512) (w 0xc440f580450532 0x220c45b8313176a 0x1a5e398832d027a 0x63c18981eb0429)) (q (w 0x211a10ac32d028a 0x1f6418985430212 0xdac1b489cd043e 0x1fa43b9807d042a) (w 0xb3210ac32d0992 0x63c1898c5303d6 0x4f42648175028a 0x59403842cd865a)))))) (q (q (q (q (q (w 0x20cc5c08c090a86 0x1c617a8f550d82 0x1c40848d950625 0x854166836b06d2) (w 0x132434b80070e72 0x142c398832d027a 0xcb40a6835700e3 0x8c39e84fd0e6a)) (q (w 0x8e01d80c9018a 0x21a418a413d9856 0xa7c63189dd028e 0x243c4248288828f) (w 0x6400f891f016e 0x12343598971000e 0x10ec0a387311c7e 0xa7c2858f231332))) (q (q (w 0xec39a84c9027a 0xf941ee80c50192 0x14ec4c484fd09e2 0x5141b5413d8046) (w 0x34e44568764828f 0xbc44e4414d865a 0xcb40a68071053e 0x1cd45e084fd027a)) (q (w 0x14ec01d80c9018a 0x30e2011c73d0046 0xee1ad8251062e 0x1e543b381811931) (w 0x8ea038c78f0f36 0x119c6da40c59812 0x1c1439140c988b6 0x30aa0a6cd15027b)))) (q (q (q (w 0x85601184fd0a36 0x119c593898f1621 0x3afc40a428988b6 0x16147178cf91a92) (w 0x32427883e307ae 0x85401184fd10b6 0x32603e88468047 0x85601184fd0a8d)) (q (w 0x1dda01dc03b06bd 0x77c59a42cd995a 0x1c84693877286af 0x1f743ac87e90fd6) (w 0xa26230828888cf 0x314c4c186e90f69 0x35e228dc713134e 0x151e0d4856b194e))) (q (q (w 0x1ce405f851b08cd 0x35e4249894b03ca 0x1cc42f48567131e 0x177429d86710332) (w 0x151c4c7847f090a 0xcdc1ee83e50352 0x13cc18b86270666 0x17a4264828917d6)) (q (w 0x8c42d84fd0a16 0x146e23f88628513 0x16140d48307131e 0x189c199833707ae) (w 0x13f42f48beb09e6 0x6a419b8b2c8a8f 0x1184593898f12ce 0x13f42c8854708b6))))) (q (q (q (q (w 0x17a442d8289042a 0x3a1407f42158046 0x259c22d837d0a16 0x2f2427e859117d6) (w 0x263c17a8bdd154e 0x360c1f18acd1162 0x216c10a8b75065e 0x3cba10ac0230bd2)) (q (w 0x2b3430685650a76 0x312c0d442898bd2 0xa242c3859d0af6 0x17a42778c87131a) (w 0x2a9a144c3391512 0xab45ee899d028e 0x18342b4828905ea 0x2a245668c87131a))) (q (q (w 0x13b427583391656 0x216c2f4821509de 0x30dc25641478046 0x13c6a24215876e) (w 0xcdc6ce42899646 0xcdc3c281a8855b 0x276c00682890666 0x11862f48db50892)) (q (w 0x33e4458848305c1 0x36d4230853b055a 0x216c2f48c07053e 0xb92011c023028e) (w 0xa3448d414799b2 0x6f45ef82e505ce 0x2c0462582e0855b 0x313417144618352)))) (q (q (q (w 0x337a230c4610362 0x746ad44ed83c6 0x161e6ae86668a8f 0x3d422c8c91d0e61) (w 0x9c6a3462789aa 0x1b0e3618a4c8d2f 0x263a374cf4f0351 0x25942f047058bd6)) (q (w 0x1d962f5845b0c22 0x1da23c2c6030e65 0x1db43b8877715fe 0x1eac1e9874e8f0f) (w 0x7221e9c7a50f42 0x14b430841c9803e 0x924328824a902b 0x58c4098d8c8ca3))) (q (q (w 0x216e6e0871c9027 0x1622434c07502cd 0x205a487c2071a76 0xb3c12a88390776) (w 0x187a1ddc07d04aa 0x9844324917864e 0xb0c17c493580ea 0xedc0f7887c9297)) (q (w 0x21044058ad890fb 0x25961288e1492b7 0x95c70a497b85ce 0x25ec1ad498384a2) (w 0x21a24bdc35d1b3e 0x3354308486981de 0x941c949a585da 0xbcc33884a117be)))))))) (q (q (q (q (q (q (q (w 0x21a417149a995e6 0x19ec37881ab1066 0x662434c07d1826 0xdba4dfc0b900c2) (w 0xfc21b7c45108e2 0x133428f445180fa 0x14240c444018802 0x27061ea842e8313)) (q (w 0x59a4e6c8d91531 0x284e03989e19bf6 0x172450885a11599 0x68c2b582f30b9e) (w 0x1c0058100942b 0x15642bf853e943f 0xb1c7224a2187fa 0x60c0ab815105da))) (q (q (w 0x4c0e7821694a3 0x8f411d80c3007a 0x20cc44f816702ca 0x168c5e5403d8562) (w 0xac64df80bc842f 0x26ba4dfc5f31419 0xd7252fca2d0456 0xf634a835f007a)) (q (w 0x2a0e34a889f1ced 0x3412542c08f174d 0x119434e4aaf8016 0xc4c188804502b2) (w 0x1aba34ec1290016 0xc9c6cf46af8812 0xfde1ea83f69593 0x90e12182411441)))) (q (q (q (w 0x167470082271d69 0x12fe25f85849443 0xc52573c4d70019 0xa74170829d01ae) (w 0x2bf646884b495f7 0x135a2a3c5470201 0x93a57fc58705ae 0xb7458082491c26)) (q (w 0x61c5234b01840a 0xb840dd88c0830f 0xc5c4a64a4785c6 0xb841108ab8929b) (w 0xa7c4b889751646 0x3e00787b69573 0x1b24588c8f71649 0x183c249855b0a3a))) (q (q (w 0x2ac44874b2b8c22 0x13fc27d850118de 0x1cc45f38d96921f 0x23f43908ba70fd2) (w 0xfd420f83fb0ee6 0x1f42c84ab18a1a 0x30bc2e6459180da 0xafc3164b3b8ad6)) (q (w 0x2d362fa8611167f 0x2d3e2fa8a6d0c21 0x2d4e113822d017d 0x2cee59d852b131d) (w 0x1cea35cc6b90969 0xf5c1e34b6389fa 0x99c5f08ba696cf 0xafc4c786cc96e7))))) (q (q (q (q (w 0x15ac5a446cd8c22 0xfbc46c8a2e9693 0x27e457a853e91b3 0x210257ac56b11ae) (w 0x383a35cc1190d72 0x21d47384b99937e 0x99c3c189030d26 0xffc38d87c51e96)) (q (w 0x32c47168b99194a 0x1ec40d485a314be 0x28342fa8af5137e 0x6a23c1ce7b05ce) (w 0x17d43c1893314be 0x1e0e50689bf15ea 0x18342d18b4915ed 0x24aa481c5c70c2a))) (q (q (w 0x240a495c9030ad6 0x14246c24a239446 0x24ac511821718ce 0x288e26f862c9257) (w 0x17d430882ed0fe9 0x224c5f547f59256 0x1fd45de87651512 0x184415f82ed1446)) (q (w 0x15a42b5892b0bea 0x222c18147659206 0x1d963c187648feb 0x1f746478ab10f4d) (w 0x21d428f81a909c2 0x10741ff835b0d26 0x1e0e18b85050832 0x1c6449f8f2502f5)))) (q (q (q (w 0x6a43da87510f6e 0x21241ff87830ed6 0x14141fd841f083a 0x323431484c91512) (w 0x18444f182e714da 0x106449985f3131e 0x1f9c2fc87ec8833 0x2de440987a4883b)) (q (w 0x143420c8764883f 0x16041ea89fa8833 0x1d961338c3a8bf3 0x1ce23c1c60713e5) (w 0x13fc39c44198832 0xbcc0d88b408fdb 0x240e12a8a7a9027 0x24ae50383a10aa5))) (q (q (w 0x2aa427186231499 0x14e427e84fb09fe 0x2ad40288b6693c7 0x3772511ce0115be) (w 0x3b3c5d64a6d824e 0x243c0268d61127e 0x13fc29c8b8f1766 0x932487c20709f6)) (q (w 0x64c5504aa9915a 0x162c4628e9e9543 0x1c246a8814e9563 0x2bde3e78e9f0dc6) (w 0x18442928b6d12b1 0x2db634a897a9693 0x2de614f8d5f1709 0x185223cc47902c5)))))) (q (q (q (q (q (w 0x2e162b28aa305ae 0xcdc31785a714f1 0xb1415c85e09733 0x2e860fe8eaa973b) (w 0x9ee13d8db91b25 0x337c04b4bad832a 0x34da477c8ef0362 0x17ec39d4bbb8652)) (q (w 0xb8c58486149793 0x17142a682489613 0x2f861db80e29797 0x1dda4e9c9d307a5) (w 0x1dcc3bc8771108a 0x21163a5876d0ed2 0x1f24087825517c9 0x1e843d887cb0f86))) (q (q (w 0x180c3cc4be58ea6 0x175c2aa4beb8faa 0x301e0ef81d70c1e 0x2c9a610c2bf1a21) (w 0xb54482494f929e 0xb3e03e82cf102e 0x2ed433882051e59 0x284216ac0cb0626)) (q (w 0x1d940658311180e 0xd7417383171af2 0xb4453b490586be 0x1a54419835f120a) (w 0x42406549058abe 0xd74168831702c6 0x29de34a883306be 0x30e25dac1031751)))) (q (q (q (w 0x30be0fc832b04c6 0xe4a61fc2f51d5d 0x252c30a4c4b8042 0x1f45c9494b8c1a) (w 0x5925c9c2551072 0x130c2254c639012 0xc442f18a3701be 0x922261c2991d9e)) (q (w 0x37320e4c24b0392 0x205a63bc7ed0a02 0x162c5ab4c879c9a 0x374c5be8e7a9917) (w 0x32c63d85e096fb 0x31ee08181a50532 0x116c25e80df0895 0x172447a8df088b7))) (q (q (w 0x235c2f081df08b2 0x12f62f4856b1af2 0x8f411f8dab17dd 0x236603a88d897df) (w 0x31a61b58c6906d1 0x2362647c5391765 0x1fe43e58c53076e 0x2041454ca78e4e)) (q (w 0x32b61028cdf049e 0x6f454b853b1331 0x335610282071576 0x1d3a480c9010ef9) (w 0x28763a58757143a 0x33663f181190f59 0xbc45a1838706d9 0x222e4458e6e870f))))) (q (q (q (q (w 0x36ca5ddc2eb1775 0x34cc13181f90656 0x34161d785709a03 0x2e24f8c64313e1) (w 0xea61bb897f0752 0x1cc2098a4902c9 0x1a9635285b88827 0x367a4bfc45f02b1)) (q (w 0x75c41a49f193e2 0x399a524c2070496 0x1341fb4d0981ba 0x344648a8ca487ef) (w 0x2a663f78a990f9d 0x34561308811145d 0x9226a3c8071bd1 0x6a40d8834b115a))) (q (q (w 0x35c40f182489aa3 0x6a40d88d51053e 0x1ee449a87229aa3 0x1dca49acaf90f9a) (w 0x265c20e4d5b96ae 0x13f40804d5d8e62 0x35446ae801d1abf 0x78c6518367060e)) (q (w 0xa7414f81a315e6 0x35b666482d90526 0x2646b9c5090201 0x6a45988d331a86) (w 0x74149829d1ada 0x2ffc4be4d6d85b2 0x4045538ab70912 0x87c6a180950092)))) (q (q (q (w 0x6a45988d3317e2 0xb74149829d053e 0x2566b682d9003a 0x12262b38d4f0aad) (w 0x2542448d4d1ab9 0xa7416e801d1ada 0xc1c6a84489853e 0x12241348d391946)) (q (w 0xb6414980950346 0x74640819a812b 0xa7c2768d708913 0x13b616e82d90526) (w 0xc5c49a8af90ee9 0x32b41138ce6926b 0x12400e83d116fa 0xdcc1d78e9692fb))) (q (q (w 0xa4c14f8d710ae2 0x9225f8c2d9156f 0x25f45f88bff9912 0xb64149829f09da) (w 0x23c04a820505ba 0xa4c7868bfe811f 0x2dc0a2819889db 0x8ac11483130c5e)) (q (w 0x51619b82b1122a 0xa4c0a28d431945 0x25f62ab8d84828b 0x2e6656f8d2d1731) (w 0x17e2062c7130189 0x159c6c24bf191fe 0x1de4609871097ff 0x230407e8f049913))))))) (q (q (q (q (q (q (w 0x10342a448c1853e 0x249649287e28a93 0x350c1b64cad8ebe 0x34ce0ba85431e92) (w 0x22061ae88811bd9 0x2dfa6a6c25512a1 0x331c65181a917fe 0x83a5ffc293053e)) (q (w 0x30126a7c0b90446 0x1d02602c4e7066e 0x35b614f8d5195f2 0x35b2276c20509d9) (w 0xb7414f853f1802 0xf044bc8e7a9803 0x24f42ca85850a7a 0x230414f8c010416))) (q (q (w 0x2b34080493d85b2 0x24f45be8d5092f3 0x24f616c829f0526 0x1d6c391832714cd) (w 0x300657c87b90fee 0x35b67208f011aad 0x1edc3f589491e51 0x1d5419381f29aef)) (q (w 0x23743ea87b30fb6 0xdd453c41f39e06 0x360e30284a31c8a 0x3c126c6cc451b09) (w 0x3ee07d8d93853e 0x230410282dd049d 0x21ac65c89349b2f 0x254047808117a6)))) (q (q (q (w 0x3bc29f8d970092 0x1d1407d88c1000e 0x14f2047c29f127a 0x2c046b0848f0ce2) (w 0x25646082dd053e 0x25416c8d33011d 0x3ec46080070202 0x1174226408f853a)) (q (w 0x40427e808e812b 0xa7407d88c1000e 0xf9c331408f8e62 0x4a431781570626) (w 0x230409c8ab309d6 0x5d41b480fb127a 0x3c9c299444d85b2 0x55c02e805712f2))) (q (q (w 0x4e40038129095e 0x11760ba856f00bb 0x117455b856500b9 0xa7414f844d1ae2) (w 0x24f407d88c10526 0x34cc16c817506d2 0x2c8202ec2d901f6 0x113630a856f1512)) (q (w 0x11344bc84ef0d39 0x68c0228c6d0be6 0x2acc0948bd30626 0x1c6b5444d800e) (w 0x1dd4739875a88bb 0x1a7657c87fb0fbe 0x1f34233cc0908ce 0x66428180bf10d7))))) (q (q (q (q (w 0x78c0f48ca30202 0x169c1f381a915e6 0x1c149829d053e 0x24f404780fb1182) (w 0x24d616c86150b7e 0x4cc580c0b910d5 0x8c42b283b10092 0x16b41bb83130456)) (q (w 0x18442f989350cc6 0x113422e86150b7e 0x24f407d808f0526 0xb6414f829d1182) (w 0x166c75681a8926b 0x1854317893515be 0xa4c22e86110be6 0xb6414e88c101f6))) (q (q (w 0x12fe10584be926b 0x2bcc0f181e91601 0x211c3f14b018c2a 0x1f7265cc7790ff2) (w 0x2d7c3b987e9108e 0x2d7c3b94d619972 0x35866b0807d0ef2 0xa4c0d48c5b0289)) (q (w 0x1f144cb82d9050e 0x6a411982511ac2 0x10c27983dd1602 0xc4c08480490266) (w 0x156c2f9805d000e 0x188c25f84c90c2a 0x113449a845d0c22 0xb6449e808f046a)))) (q (q (q (w 0x230407d829d0526 0x26444354145853e 0x15bc0f4837709be 0xc345e98af303c6) (w 0x188c25f81450096 0x184430a85f3126a 0xa7414f844d08ba 0x3ec16c88c10526)) (q (w 0x1fda0a2c93d011e 0x2be43fd87f31656 0x156455b441d883a 0x35c449e82dd03c6) (w 0x113614982d9053e 0x1f3222ec1ff0465 0x11740d48567083a 0x290c1f283e3089a))) (q (q (w 0x1324720861112f2 0x3ec4608007053a 0xa4c16c8d7100ba 0xa7c0a2853f127a) (w 0x184423280ec87cb 0xa4c14e8d6d02b2 0x10740228312883b 0x51446083e50252)) (q (w 0x241c23343e585b2 0x358405e8712883b 0x107418981090092 0x258c1ba87cd085e) (w 0x664281848711f6 0x7a41b383e50202 0xa742b381e30ade 0x23c07d88c1000e)))))) (q (q (q (q (q (w 0x35c42ad893d00ba 0xa7c0a2829305b2 0x3114247855887cb 0x1ec427a8864883b) (w 0x23dc619444d8eda 0x58c74f89970cae 0x1db43e587cf0f8a 0x14fc003841c88cf)) (q (w 0xb7414f83e5156e 0x51416c893d1182 0x186c2db880087cb 0x195432b88a911ee) (w 0x1dcc34d8a02897f 0x12fc0b081770ef2 0x18443898c090bca 0x316c24383670562))) (q (q (w 0x159c0d4850f1c02 0x58647d855b01de 0x124c6008d5b0ef1 0x1c4c6048963089a) (w 0x16c41b380b906ea 0x68c0f1856f03d2 0x162c2df8161156e 0x14409980430b0a)) (q (w 0x2acc18981090092 0x35c42ad83e50416 0x3bc149829f028a 0x3ec16c88c1000e) (w 0x17602e893d011e 0x51640082550f7d 0x1c07d8d5f00b9 0x40202ec29d1182)))) (q (q (q (w 0x18420b0c0070a06 0x1a7204acb5b012a 0x2be43f3877500fa 0x2bcc29e85830f9a) (w 0xd4a0bbcbd30c4a 0x107455b81a31aba 0x5dc00382dd0a7e 0xa4c11a81610c22)) (q (w 0x1741838309053a 0x230407d82d9011e 0x32220f4c93d053e 0xd74432869111ee) (w 0x1c4c604844d001e 0x89c1168199002a 0x14f457981a90656 0xdd421781e917e6))) (q (q (w 0x34cc0bb8d5706e6 0x3bc30886150ab6 0xc241838161062e 0x24f407d808f00ba) (w 0xa7414982d91182 0x15dc3b54177853e 0x7a63bc876d0ee6 0x3ec0038d6b02ed)) (q (w 0x7a20bbc29d1182 0x1f320f4c7730cda 0x367c3dc43539b32 0x393c4048af90d1a) (w 0x1f14267835287cb 0x1fcc1f287cf0f86 0x156c2b38d3303d2 0xcb419c8d411ae2))))) (q (q (q (q (w 0x3bc149816102ee 0x1741838309062e 0x230449e80fb011e 0x357c14f829d05b2) (w 0xa74460800701f6 0x23e27e8d8480bb 0x22020b0c66d0ee5 0x1df43b8817784aa)) (q (w 0xce63bc87730ed6 0x1f143d881770f85 0x1faa0bbc7cb0f9e 0x27021a9cc531a26) (w 0x58439243e58756 0x1db43b9876b0efa 0x2d4424441d8ef2 0x4a447d444d82ea))) (q (q (w 0x1c6b944f38266 0xa7446080fb00ba 0x1dd4533872280bb 0x38040f940fb8f72) (w 0x66405b80b507ea 0x1ffc02c817911f6 0x14242a085670352 0x1c27f8c5b0a0a)) (q (w 0x95408a45778e62 0x1d143a18749022b 0x1f5c08a87d48be7 0x24dc5f941158fb6) (w 0x15dc6c246238416 0x15de14f85090526 0x15dc1788d4317fd 0x7743ff45778a12)))) (q (q (q (w 0xbc41c382e3032e 0x188c47d81f28c4b 0x32542a687ff0a82 0x150c28282e303ba) (w 0x13fc28486250e62 0x1f4442d8bce83e7 0x19b67818da70ec2 0x1ffc392c68d1012)) (q (w 0x7cc17381e706be 0x1894398800f0e26 0x13fc28485050a86 0x7cc041857683e7) (w 0x7ce02e8293053e 0xc4c34585551b09 0x7fc28482270456 0x189602c83ac8aef))) (q (q (w 0x1c941af47d5800e 0x5e428285090e26 0x20c312472589fe 0x66400785770e4a) (w 0xb5c0d487ff0e62 0x35c45bf82e705e6 0x1c149829f03e6 0xb5c55b408389fe)) (q (w 0x2444a088e5049e 0x6a2041c083040a 0x8140488ec3174e 0x2df40e341f38526) (w 0xfe452f457785c6 0xb5c6c2855f0aae 0xa4c14f81a90aee 0x1896284800700ba))))))))) (q (q (q (q (q (q (q (q (w 0x1c96179856b1ae1 0xa7c04181f30c4a 0x140c34e40838526 0x2be43e68d850fce) (w 0x38b447e85cb085a 0x6a43ff8a271c36 0x1b414f82930e4a 0xc4c0418099009a)) (q (w 0x1f7a025c04b0092 0x1f343fd8775108e 0x4cc08484f315f2 0x1554279c08f03e7) (w 0x3024189868b126e 0x9e4113822b0b8a 0x25f2312c13903fe 0xe4c227846d0c0e))) (q (q (w 0x256427e84fb0a4e 0x113e0038421084e 0x17c02a830908b9 0x1f542188bd70b4a) (w 0x2b94312844f0332 0x3ac0d481ff0096 0xb5c17887310ffe 0x1c942bb829d0106)) (q (w 0xa4c14f805d000e 0x23c60481f281d7 0x316c70d82310172 0x4e400385cd0b96) (w 0x297c29e8b1b05e2 0x13cc18941f383fe 0x7cc13c82271812 0x3ac52f853d1636)))) (q (q (q (w 0x6a43ff81ff0272 0x15dc17887310096 0x1c94041800700ba 0x1f9a025c29f0526) (w 0x1f34075caf90d3a 0x355c30884a30a06 0x172c047829f086e 0x35c470d806d0ad2)) (q (w 0x31041338857174e 0x11843ff81bd05ae 0x12c1028d3f09da 0xa4c14e829f0e4a) (w 0x3252025c08300ba 0x11842c38aff037a 0x174149829f040a 0xa4c36882e283e7))) (q (q (w 0x2c0c2c9430980ba 0xa7c18482d7089f 0x13f4007430980ba 0x10246bb44618f66) (w 0x19ec37884f509db 0x13ce12a8a83118e 0x1f3c3a98b890f89 0x13ce12a84f300fa)) (q (w 0x1f2c734807d1971 0x23ec248849309e6 0x25627e8503012a 0x1f6c08a86431591) (w 0x3c0c2ad876111ba 0x140c04a81e8822b 0x3c0c230811509fa 0xa7409c87310ab6))))) (q (q (q (q (w 0xa4c14f8d7100ba 0x19e432c866c812b 0x13f43988c09047a 0x9446a18133032e) (w 0xe1c598897702ea 0x15342a78623012a 0xb5c0e38d710a82 0x1c149829f0356)) (q (w 0x32fc0ff81a30106 0x25602581f30612 0xc4a08ac53f1b19 0x16405b8b530092) (w 0x35dc28f83ff18a6 0x1a4434988f710ea 0x11840cc88fb1d0e 0x45423784fd0a06))) (q (q (w 0x7fc003855b18b6 0x3aa02cccbf0272 0x1dd427e85030b22 0x45657c8d850f9a) (w 0x45214ece870e6d 0xb9c29f80590aaa 0x4e414e4059997e 0x4cc70d83c2822b)) (q (w 0x3874505413383fe 0xed402683f307da 0xa761168bd911fa 0x369c05a84fd0331) (w 0x31fa1e1c5911416 0xfc43bc8da70812 0x10c70083c302ca 0xc4c69d81090092)))) (q (q (q (w 0x7fc149829f053a 0xde40998cbf0272 0x174c46f429d935a 0x1f3c27a8b6102ee) (w 0x326447443c38fda 0x23ec2c881651cd2 0x31dc5e741e983d2 0x13f43b08da70fa2)) (q (w 0xa742ab855b03d2 0x1d1c78184610786 0x232c35b88750266 0x45434686931012) (w 0x1cc402c86230a7a 0xb8c17382f10272 0x7cc1848cbf012a 0xa4c14f80830096))) (q (q (w 0x142c782404b80ba 0xb8a025c29f0096 0x6a41798725089e 0x16602e8293053e) (w 0x2752041cd011b45 0xa4c0d482ef00ba 0x20e04180590106 0x3204acbbb19c5)) (q (w 0x24e4105811599d6 0x2540d488f30652 0xea4036883a8267 0xdc457d806b03d6) (w 0x128c0808a1f032e 0x121c2f5832d0e5e 0x35c4578860f1392 0x6940ee81b703ae)))))) (q (q (q (q (q (w 0x5d40b687310266 0x3bc0d58a31070e 0x3694459809505c2 0x45204ac2f10106) (w 0x28c404a832f116a 0x20e04182f105c2 0x8e28185090045 0x26242ee84b71499)) (q (w 0x6c41778b40812b 0x147a08ac1a904d2 0x24445e141338d96 0x3c2c137808b1b62) (w 0x24fa0f4c175134e 0x98c1b6836702de 0x5d445081e882df 0xffc2e58c5283d3))) (q (q (w 0xdb4725808c83e7 0x2afc178893f02de 0x1024400429384c6 0x187c14ec51f0f9e) (w 0x315426d87f685df 0x31946ac85030bfe 0x6f467d85e505de 0x39b423983f08613)) (q (w 0xffc290851f1ab2 0xc24036822f0b96 0x195c35486551152 0xc5c72588090d8a) (w 0x20c1788cdd03d2 0x2afc1108249127e 0x1df2149c29304c6 0xc263d787631d82)))) (q (q (q (w 0xca61ff85cb0d35 0x2be42ff86d91d91 0x1dd4194851f069e 0x392c13181a31d82) (w 0x1b4117831702de 0xc2439a84db127e 0x392c0b7893f00da 0x234725872d19ba)) (q (w 0x24fc0f48249037a 0x392c1b6816f0442 0x20c1788abf19ba 0x23639f829304c6) (w 0x5be3f483b71471 0x16040f583b50c4d 0xaf468141e98b06 0xa4e17582e10182))) (q (q (w 0x2ba461f84431c85 0x2be4184c5031432 0x28645258ae88653 0x2f821a7c29315f2) (w 0x286457c43a9899e 0xa4c194834f091a 0x17d4243883e8653 0xc246c2434f937a)) (q (w 0x1dd401c87df0a06 0xca43d487f7104a 0xd8c138826f069e 0x3bc175873f0106) (w 0xe60ba829302da 0x1d6c74d84db1b59 0x1cfc04187a90fee 0x11645ce8af88613))))) (q (q (q (q (w 0x324c51a85690946 0x5b407783091842 0xc5c63a81750526 0xd9c1628e090676) (w 0x28d2184c2eb0072 0xd9c1628309090e 0xe614982eb0072 0xc143d08ee30e2d)) (q (w 0x1b3c364864711ee 0x56462981090a42 0xdd421c80690486 0x39142b284930946) (w 0x7ac471855b146a 0x40450f8547004a 0xd8439f808d0106 0xa341388251052a))) (q (q (w 0x359c14b82bb057a 0x5d4149816d032e 0xe40de83d104de 0x121c4d2408385d6) (w 0xe40de808302db 0xd8464940398526 0xdb41b48e09058a 0x8d417580391c32)) (q (w 0x23408a4039811a 0xd5c67040398072 0xe46d1408383ae 0x1f1454387588073) (w 0x1e9c3ee87e90fde 0x16343dd408d91f6 0x16ec2da814504aa 0x1de403e8924822b)))) (q (q (q (w 0x90e3e588010ebe 0x2024086847914f9 0x1a3439782938d6e 0xa7c0278ef8852b) (w 0xc5c3a78b231a8a 0x9546cf82e715b6 0xc2630b875f1d0e 0x253c4138bdd1a21)) (q (w 0x35141448e851a3e 0xc6c3a7829f1646 0x37945084329862e 0xb9c1288dd31cf6) (w 0x157c194835b06ba 0x179a184c6170612 0xacc310821d08ae 0x1bfc0a0813f122e))) (q (q (w 0x1cbc08682930c9a 0xd740e884d50bf6 0xa5439b89a3064e 0x5061798e7c827f) (w 0x20cc41c81630ef1 0x33fc3a241d18d2a 0x377429a8d4503d6 0x49c252829f08de)) (q (w 0x20e210ecf031646 0x8743fc8777101a 0x25c407781d10dc6 0x346a481c105ce) (w 0x2f7448a8731194a 0x3514084812703f2 0xcd46ce8b230512 0x87678181a3034e))))))) (q (q (q (q (q (q (w 0xa4e45384d71a3d 0x1cdc09f821d0e59 0x2c8c29d8a6c843b 0x11bc62a83351b3a) (w 0x129410e8f03053e 0xbe46e9421d827e 0x68c0d38cb10bd6 0x1634351803e852b)) (q (w 0xad433284ad0962 0x103c208849508e2 0x1c2428f851d1932 0x133c2fd86c10d9e) (w 0x180c10e8732807f 0xace6ef8a5e843b 0x1c5215ac40d07e1 0x1f403a87311c92))) (q (q (w 0xe740ea432980da 0x7dc2c68d4d0b6e 0x19ac33781af0002 0xc8c0e7865f0cba) (w 0x20e46cf89e111d6 0x1a3432b88f704aa 0x1b52000c1671012 0x300c1f941af9782)) (q (w 0x1b8c37088330d56 0x243c3cc83b70dfa 0x1e4478184ff0f1e 0xb520e7c60308de) (w 0x1b1c3c788a9129a 0x11d44d881090d5e 0x20cc0b381651806 0x73c3ca84cf007e)))) (q (q (q (w 0x180c23787911e06 0x2c9c5da8f4e839f 0x9b40d48b950bda 0x73c3cd87971216) (w 0x6bc29a85390f32 0x185c25285ff1e06 0x73e301846f0f22 0x17b46e982e7190d)) (q (w 0x129c726847c83ab 0x28b42c585730c36 0x389c1bb87950842 0x17ac2498b1706f2) (w 0x374c73d85570bca 0x7540d481df03ae 0x1ad436786e30e12 0x157c4858251007a))) (q (q (w 0x1e6429a87670c2e 0x11bc3c88f030a72 0x3cc00041d58c06 0xf43718cff03da) (w 0x1e640ea879b04aa 0x17fc78185350a72 0x180c23787910ece 0x4192886481e7)) (q (w 0x1d9c2ff82551c9a 0x2812000c60308de 0x35fc4fc867f077a 0x6a42b380010f36) (w 0x73c39880f31782 0x1e443b38f030c2e 0x1e3a000c60308de 0x1cc43bf807d1c8e))))) (q (q (q (q (w 0x6cc1368c7881e7 0x10fa079c56701e6 0x1a541c6835d062e 0x33fc03a86e30f1e) (w 0x94413581eb0e2a 0x14d4126824f0f32 0x6bc0d98a490ce2 0x3cc3cd806d1e06)) (q (w 0x180c30b846f0f22 0x44c0788162835f 0xc9400881a103e2 0x227c419835d0646) (w 0x1fb43ca40118d2a 0x31243cc8011007e 0x1e6c12a85ff1e06 0x3c623787910c06))) (q (q (w 0x1e541ff81910179 0x44378803f1a9a 0x4612a86030bfe 0xddc65983e31975) (w 0x3964415812701aa 0x82c00685e3146e 0x34644f38acf03d6 0x76c0088beb0a72)) (q (w 0x3c40d581d70372 0x1f403c82550f1e 0x1e6c0d787310efe 0x185c0e5856701e6) (w 0x180c23787911e06 0xa64470401180da 0x33fa01fcbc10a72 0xb9c3cd835f0db6)))) (q (q (q (w 0x2e1c1648f4f04a2 0xc3c2258ba903d6 0x1e6401f843f0206 0x2f0459385350a72) (w 0x6a45ca85ed0532 0x1e44000806d0022 0x180c23787670e9a 0x2aea000cf03094a)) (q (w 0x14ec0de801199f2 0x36c41386c2807f 0xa7c4cc8ddd146e 0x31540dd888280f3) (w 0xfc29c88351716 0xfe781829f08de 0x105c54b85eb1b69 0x2774441814b13a2))) (q (q (w 0x34c439187c703b6 0x2aec6a48b3305c2 0x1dd467c807300fa 0x17fc237853918aa) (w 0x3c60368f03053e 0xcc41628dd30ebd 0x20ac0d48255057e 0x7ac18b81ab036e)) (q (w 0x3cc50f897081e7 0x1cc4237891f12ea 0x40e781829f11c2 0x33d450c84830c25) (w 0x15340d482bf1376 0x40c1858011036e 0x1cc407888e10a76 0x3c0c14f806d007e)))))) (q (q (q (q (q (w 0x1cc43468308807f 0x1d2c0b381bd1012 0xb8444180ef18aa 0x3c0c14f846f1a92) (w 0x3c0c03c803f19f2 0x3c6781801108de 0x1cc441d80f30ee9 0x261c1708cd501de)) (q (w 0x25d40f580110356 0x1e401f80f11646 0x11bc10e8001053e 0x4fc25285ff1e06) (w 0x3abc0d440018e6e 0x4667c81b70a9a 0x374a000c0010e69 0x314201fc2ed0bda))) (q (q (w 0x6f4622800717ea 0x654137836c80f3 0x23d421384a281e3 0x374c73d89af08c6) (w 0x39b4099895081e7 0xcbc1c341038f9e 0x6c464241139686 0x17a44ce41338352)) (q (w 0x6be44589c28343 0x73e0c983431685 0x7561a08275157d 0xb8c14680ef035d) (w 0xda20edc2f11b4a 0x6a20f6c2eb1c12 0x3b0439641f19c5a 0x7de11e86790cb2)))) (q (q (q (w 0x12cc50e83210fc9 0x195444488d10602 0x289210ec8cd1af6 0x17dc5a1836d1bee) (w 0x1fb401c42c985e2 0x34c46de8ab685ab 0xbae1788abf1392 0x369402ec05d05c5)) (q (w 0x7c1e4430985e2 0x1d2c730877c8647 0x1a3c40481650ee2 0x398432a43258d1a) (w 0x1d443da87bf02ca 0xc96192835b0ed6 0x1dac19c8efd0ee5 0x7440b1876a8673))) (q (q (w 0x20e43a241d19066 0xd0e2b787828677 0x198c2d681a7054d 0x17602e82de854f) (w 0x8fa1a7c1b505e6 0x137a1abc07d1032 0x17a42ee43618aca 0xe761008b1a870f)) (q (w 0x2a1204ac0230129 0x13547a943bd83f6 0xf265108a228787 0x34a2207c1a30fa9) (w 0x5744cd441185ee 0x5fe0bf819e882f 0xd0a070c0e10311 0xa9c2d441898aca))))) (q (q (q (q (w 0xa9e1b98f12833f 0x3b1a1a1c563180d 0x95c20944398346 0x1de03b85488827) (w 0x10420fbc9c503ed 0xbb470244118346 0xa9e21582a68887 0xb4a21cc2650871)) (q (w 0x9a447742d382ba 0x10162678404889f 0x1cc129881102c9 0x9840108e3288af) (w 0x6fc4b4872b049a 0x93223cc54104a2 0x2842253c00d0042 0x159c29d44d58abe))) (q (q (w 0x137626e8e8489b7 0xddc31683e318cd 0x17a42b3856509c2 0x13ce4e6816687c7) (w 0x1da22a3c4e10c59 0x38dc39845498dba 0xc0a2b7c06d00fa 0x11dc57e45779e6e)) (q (w 0x12ca2c8c6551476 0x23345344593986e 0x69417880828b5b 0x159c6bc892e8107) (w 0x20e04185d385e2 0x179e1b68ccd0352 0xbc467085e91029 0xbc42f345f798ea)))) (q (q (q (w 0x59427d8e688bcf 0x654393807502ea 0x184e0c6877905aa 0x33841b38a5d18cd) (w 0x68c1a08cdd03aa 0x75618482f1034e 0x324c2a68a011e09 0x30841628a350936)) (q (w 0x2d0c11381a903da 0x30920f6c2f106da 0x78c30785d713fe 0xdb40eb8dbd1b4a) (w 0x7b4379849b05e2 0xc2624d8c2483db 0x12312c4fd0fa5 0x7d455e866f051e))) (q (q (w 0xc5c18183010082 0x97c12d858d157e 0x23dc60985b504a2 0x195432b83831112) (w 0x10345178a5511b6 0x2332002c2d500ee 0x1060c98dd50a06 0x10400284fd0fb5)) (q (w 0xbc430a855b02ea 0x1427e871c800b 0x65418484f70c4a 0x13f43b7400583da) (w 0x7b40c684f7000a 0x13f461840058e6a 0x27dc4694005800a 0xb843eb81011e06)))))))) (q (q (q (q (q (q (w 0xa3476a84fd05e2 0x22243988e6f0606 0x76c32a81c1037a 0x20043bc8c2d0642) (w 0xb543af87ad1c56 0x7b40c9818d02ea 0x1a840f64041800a 0x195c44c873080ef)) (q (w 0x76c76081ab037a 0x5d439682d500ea 0x7b403b87490326 0x332203bc041000a) (w 0x1cc4434855b0a5a 0x1044c1840d02ea 0x6343b4800505e2 0x1e8a020c2d503da))) (q (q (w 0x2a544d28f030936 0x39fc1e88263115a 0x1dc02081bd1ace 0x3c0a020c00505e2) (w 0x13ec38e8a1f191e 0xa340f582e109fa 0x19dc737830317de 0x3b0432a86571112)) (q (w 0x6ac0de87311812 0x341c085832103b6 0x10438787170e56 0xbc416a83eb000a) (w 0x6540c681750a22 0x1c32002c1ed0326 0x6a2020c1ed032a 0x118c56a8d571166)))) (q (q (q (w 0x6f40db860f1992 0x184a03bc2f100ba 0x207432c86e71826 0x6ac0c9823d0cf2) (w 0x302403b855b0082 0x1402e81bd0e62 0x7b40c6819505e2 0x2dea020c2d507d6)) (q (w 0x9440204077998e 0x1402e81b700ee 0x34dc175404185e2 0x106020800505e2) (w 0x1dc0ee852d15e1 0x1402e804106c6 0x3612002c2f103da 0x77457880418936))) (q (q (w 0xd042fb81a9138e 0x2afc1b68c751946 0x2d9203bc00505e2 0x20c22181a919ba) (w 0x18ba080c2f1166a 0x8ac55386eb09ba 0x17d40d4891519ba 0xcbc64981d7031a)) (q (w 0x1dc080805d0226 0x1de00281cf05e2 0x65452e85290c5d 0x44c19781d7037a) (w 0x1dc00282f100ba 0x42e6338f028203 0x30240fb8a5d0ede 0x6340ca83630e6a))))) (q (q (q (q (w 0x20c12881cf07d6 0x404398800509fa 0x9ec372411385aa 0x20c17881ab0226) (w 0xa12089c0050202 0x20c08981d5175a 0x2052089c0050202 0x33742f381a90bea)) (q (w 0xbc408080830226 0x174c0d44083800a 0x2afc63a8ca30682 0xbc400280770106) (w 0x3dc6c240058072 0x46446c4077801a 0x20e1f587dd1afa 0x2c9207bc3b70f49))) (q (q (w 0x34d445d41018ab6 0x44e178805d000a 0x25520cace2d09a9 0x33cc560803f1486) (w 0xb541f582e1039a 0x9dc13e81a905e2 0x17ac51a403f800a 0x8bc2e58531084e)) (q (w 0xe406082a90352 0x9c41b681131176 0xb82060c2f1000a 0x25c00580c11abe) (w 0x3c41b6818d089e 0x1416a83eb04e2 0x3061788cf70072 0xfa089c2c90009)))) (q (q (q (w 0xbc40e68cf315a6 0xfe00282710072 0x6a401f82bd1029 0x44c178827704fa) (w 0x2e9a01fc0050072 0x2afc11080050182 0x21bc3ba40c1807e 0x2dd46928058831b)) (q (w 0x14bc2e54059800a 0x64c02c8351045e 0xfc55f8b750572 0x16600280390226) (w 0x1466485310b99 0x64e01f80390226 0x15ac0d482c51029 0xe408980050326))) (q (q (w 0xe6178803f157e 0xe40d180c113e5 0xfc55f8059032a 0x16178800516ea) (w 0x256430885eb084d 0x8bc11385cb0842 0x105c5fc87108073 0x1a0432c868d098e)) (q (w 0xfe60483010d0e 0xfc38b8a670ed1 0x3a240e382e301de 0x140c0cd81530212) (w 0x3c644f9828d0a16 0xfe3988005001e 0x1ea43918dff0f8d 0xfc39d8bc70bfe)))))) (q (q (q (w 0xddc4998f190e06 0x2c6c00780ed1596 0x88418b8ca10bd6 0x8bc11385cb045a) (w 0x1cc41508039069a 0x68c4f981a716ca 0x128a02cc0051c5a 0x3062ee8b9708fe)) (q (w 0x2b6c17f823707dd 0x1b1434a86471196 0x1ea43e385210d9e 0x44e2ff87f70fce) (w 0x54c02884c519e1 0x119439d811302ea 0xed41fa882f0932 0x3c060853b0b0a))) (w 0x124c398800507fe 0x183 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,18943669410329915909079727572120764447),(2,1581239),(7,1008911881928704047),(8,8966158076143616753831),(10,62871522110316105037914252),(17,16309264599),(24,596757224603021240072737521798),(28,8966203111040781582509),(29,96720965439677298989531168),(30,130868618266211813188427790),(31,12656047162073942864973067375189300054324531439167111318044732),(32,133056343843033),(37,1135009922716950667),(44,41875651654325296855964843995762639021),(46,102816686727334),(56,7140002459411691748480985925689398),(59,73148498417721920160088198),(60,571996610354788220889556443309),(61,15089792469102649106447),(65,37222805712219426084036016719066816529),(70,5111746643766496111482519551737903),(71,16242229473),(74,134156727894237),(76,927837191354318991),(77,117659959279767),(81,8966158076143817539642),(96,849338707997374368609763520727451234424737415179786601040548117053490),(98,747788326878469900157426458666),(99,227808473021317092718367973402),(100,264946977058585746925802479642),(101,8965964399368870363290),(102,1032515439619671655611281924127),(112,8486475169636828995731),(113,3579082724901046706193),(114,12987588745134581940303),(117,4908922549543589551621677681074190),(120,1013416031379906705),(121,1085494518152102064),(123,8043618144497229717562),(125,569510452340436130371662635030),(128,111229772150296315733745743),(129,41874860429874650600060139498706960416),(131,626470808782878213465190285513),(133,139104060145751),(136,1751932692720738310),(138,7464550728467797665528642026471471),(139,1099011915513610422),(143,626471413319574997075018350763),(152,710651029405472784137509625887),(153,70729023460508926341406892),(155,981886983952629915),(156,105563720744993),(158,126456052187152),(159,58034269075629479643316253),(160,1094501715594895529),(161,131955220553809),(162,9298239982621621100591),(163,7932924208295196278922),(165,62871116281940435107168392),(166,569507429509022450074656170006),(167,896344759624742151614636867626),(175,104575478007447634317598735),(176,9298167939323516395550),(181,842273747780231325),(182,968374537346662551),(183,38884462374172000813635420050201722894),(187,343044507239979073989135101605219794280480),(188,1008911880251736097),(189,3579078221848289452046),(191,3579082724898160984081),(193,56826155070416369027793036),(195,309519165923793816569373777949),(196,9039954045344058589358),(197,76473524226181793593098409),(198,126458199785502),(206,18943669410322057190275958781503733807),(207,73148867591322213893497014),(208,9335147007963584495793),(214,255041945181199821217651351566),(215,37781108803955435071840278),(228,8486322025807343861928),(232,8782877627634299040958023794376726),(240,15680241426590918516753),(244,71335294344860006166781981),(248,1085494516474347688),(249,8707791041080834400337),(266,32342160285473544417697806),(267,1139543210836074669),(268,264948790484262719457119920175),(269,5801323809674264364125649811922976),(270,2810190652146569483155411855225516885367054350),(284,747778050492341194612722188326),(289,41875550224951558840868848560834469920),(300,8855491120847081283680),(302,1842034374364004401),(323,1080969475564880016),(324,1094478076094898315),(328,309519165923789298674753200160),(329,38385880406627931511058556757141061787),(330,73451135912669329621360785),(334,871585958838908400247044276256),(339,72845750544066088493457553),(341,15200409883151800991773),(342,4685689757393953241241532473016346),(343,7121253956603356496011),(344,4543774792309250267784295157448840),(345,1094507216106168493),(346,12322933991431280402446),(358,8634058098081557733406),(359,23878683261842879380979743),(361,4746311655727807407251948566659086),(365,132506655056023),(375,63145469831958312300509630353008721952),(382,1085463728604979342),(398,9335147006313444819122),(399,102266997989527),(401,1094477526070321287),(402,2810224685700863216557257870946810973326098446),(404,56523997460992914062827535),(412,41875550200192757538652387005262323742),(413,11806997106822568337440),(417,8966203114338645319849),(422,1135012671898730652),(423,102816619503751),(425,1080987069696835665),(427,31074314865996031844367802333183344671),(428,11806425149670160793647),(432,1139538814333329627),(439,4206258514807447158802),(446,73753441154562478107672726),(447,8486466149785069477952),(451,139104530219218),(462,1085496717980688557),(463,309520072839559989372977274906),(468,37782879903088132489469969),(470,53198934889708114599313542),(476,1085484072388919469),(477,34155069282441135797829663),(478,1085463729074856075),(481,37782879876059936313393181),(484,9335110960471713652909),(488,1040432681274704047),(489,38884340952089902338576044580126580750),(492,129207784546474),(497,9335147004115092668603),(498,8855486617253091852491),(507,119860794843279),(512,12986944727088460570656),(514,571966081251154743316013768764),(519,6494033124651959435403),(520,16174817449),(521,279807093454505574191325200401),(523,708167596529302768272017711126),(524,1139543211372970062),(525,39881627076877574323610770959315894412),(526,343044507442818028933417540403493760925726),(527,86446239720617418101612566),(531,132506252378321),(538,1080987069898670224),(539,1008923428546789520),(540,6457139636504540332166),(543,8965964399368870273158),(547,138553901629564),(550,554655172533157426116802183201),(552,12322785372643577421855),(553,309519165923766794971609792538),(554,1761376),(555,19647258389713345988214801),(557,121510397894811),(558,71333560175304735051579531),(560,864791739540963375),(563,23021327195927062636994912010663819882326988636182),(564,66498041350774506225090708),(572,76170849819687851966079025),(577,119861331779735),(580,554655172496277457565096493199),(595,7342596871089227448458),(599,123709890822301),(606,1139544312562204841),(607,710653753731403631748071522352),(609,1094498968627798197),(619,842270998598623371),(621,128658498674857),(623,139103053766856),(624,139100906021032),(626,8966086009753754329254),(630,500937519657846371589800308885430922240047),(633,279803768244540444497489870862),(634,9298086840439994327101),(635,1884247),(649,106114214764689),(653,1139544310951895218),(657,7707909931336695836263705259753531),(673,123155906691105),(675,1139544860908806312),(676,3772919407976569945140582282412046),(688,8892398125847945208020),(695,8670762443290964123663),(698,1040455773166362759),(699,11585609153591711752218),(707,842269349196906635),(711,8855491084563197567006),(712,5821276887632230846348690110758926),(713,27808651518889292021841934),(726,8043618171432042995739),(735,1067481219825541326),(743,132505648160937),(759,12802549347244810297376),(761,111230473644551594096205871),(764,8707921672962785812686),(785,9298240006267967332491),(792,9335151509361906786461),(793,213856219643910),(794,100615985488010),(795,30829600828698431366184966),(796,1058442681200550027),(797,5111761502069282085085689812615227),(798,1824007880823758854),(799,73450914551752541345202310),(800,1288114707726852110),(802,1932097572630560800),(804,8265010643115799986209),(805,5801393130689613225708247631265823),(807,12987016787981637378080),(808,8597218666330316988586),(809,1292601820317581404),(812,3514655),(813,6936818043813035835546),(816,106390084321065885076029457),(819,846779546028261515),(820,122417759324490955542503496),(824,127006881996969),(825,3449175),(827,3481903),(830,7018308004812538888719964559761467),(831,1094503917571219657),(832,3383611),(833,594277112914858663136922558502),(834,1418692713071067178),(836,1761310),(842,3547457),(843,109413756493959),(844,4206317070399232901192),(845,8855364983771751915550),(847,224306009833544),(850,34156139261164601313984526),(852,3481935),(853,3514703),(855,34155733468823776454246414),(856,53340385092371818682350289003013963802),(857,73450729886136376067539078),(859,3383643),(860,27506087995559712257204238),(863,3514715),(865,73450582451812419820159144),(870,134154915651755),(879,8486511186336400400414),(884,8966203114341128306856),(886,32342381650910976496230442),(889,118760209195168),(890,63140865383268445518138264389539209288),(891,8966176093294126833865),(892,117660630564928),(893,9298140900131283918875),(894,109412398870107956041179215),(896,94906506713487256108621874),(898,133605160034473),(899,869298093920854161),(901,3383659),(905,1080969473349263407),(916,126458468679770),(946,1085470876840091821),(960,68311392862410090492641326),(962,1491031),(963,38884340952089902412651269944693350430),(964,1080959577744744497),(968,15436791990),(998,133056343687246),(1004,106114483200145),(1014,1843278),(1018,1292566082363932698),(1023,842272097640358027),(1025,6862837363796154212368),(1026,12322934001327489499206),(1027,14832836817),(1028,3383583),(1029,2629919),(1031,1035929631336022183),(1033,100617126535337),(1034,134155519590561),(1035,19647110820264355939139598),(1037,1094503917638443206),(1038,3383599),(1039,12986944725439260139551),(1040,2892063),(1041,13023757126250176700438),(1043,100617260703894),(1044,1094475326778589318),(1046,1059731987518848873676346228762),(1047,119311240405195),(1048,3481963),(1049,3547423),(1050,1058448728514674830),(1051,309519165923712734181814820878),(1052,11806425149669892284448),(1054,1035927981732978822),(1056,10551947470165694996494),(1057,86441775180659589822799886),(1058,39881586512057762335909090680954421278),(1059,264946977058585738679398121486),(1060,1008911880251637793),(1061,1094477525801844870),(1062,11806479192865622130736),(1063,13423141001),(1064,8892366588004559020166),(1065,1085497268139057325),(1066,1062978716488294539),(1067,1085496714558021771),(1068,1364608281359892494),(1070,139104596893867),(1071,79169199546399),(1072,443220316574990212290379595807),(1073,139104530088114),(1074,19647258394216945615552526),(1075,851266649557827642),(1078,51683349887643250088689678),(1080,134156593594569),(1081,7708093149182888012823166202634266),(1082,3514721),(1083,2892097),(1084,1445708812874547232),(1085,10552240221733660123150),(1086,264946674421302480245042307086),(1087,41875103893079899000691297442077204512),(1089,102814874558598),(1090,279801954855811037397201969169),(1091,27808651491857247890653210),(1092,3416379),(1094,3121499),(1095,87421711769734),(1096,76169447916704787734986908),(1097,139103322218696),(1098,9298240007366338158752),(1099,1040432131049119914),(1101,34154552733070276633559054),(1102,117659959279646),(1103,3547439),(1104,869290946961080477),(1105,1139516820342284448),(1106,138552827887740),(1108,3416445),(1109,1094493469056270503),(1111,213310893555784),(1112,139104530137272),(1113,869297544769192109),(1114,103366643826827),(1115,73450877460084016800678022),(1116,1062978718233223343),(1118,102816619585650),(1119,139104530219186),(1121,9298212957725321977899),(1122,1094504467595583658),(1123,19647258394225192422604814),(1124,1040432131049119886),(1125,3383631),(1126,981870484633411611),(1127,833264349233897640),(1128,3416411),(1130,1135035207524417638),(1131,139104530268376),(1132,24181431311140196295327761),(1136,8633923006042299809964),(1137,1044962120432017583),(1138,1040432130981970062),(1139,1134992872366907451),(1140,8265123215508995563547),(1142,72846340956976084891861126),(1144,1094503917571096749),(1146,132505715417264),(1147,3481969),(1148,9003105611335123452051),(1149,1135030266030686301),(1150,129206173802669),(1151,1135039063399211180),(1152,5111761502069281994995005567393822),(1153,34155991687204313848209440),(1154,589409439696070084840145411243497343942687),(1155,6494024117452704669832),(1156,3023211),(1157,9298244509318241452204),(1158,37783211921949165929889821),(1159,8966176092743968186543),(1161,102816753819802),(1162,98967926169768),(1164,19647258443766438262210586),(1165,19647258443769736931311642),(1166,6899915548466227757198),(1168,9335146996964307304605),(1169,134154848665784),(1171,19647258394225192691040270),(1172,8633913992245169733770),(1173,8560329705974331482318),(1174,12765561280206010277919),(1176,102261762416683),(1177,132505379938511),(1179,129207784136843),(1181,129207784038539),(1182,1085470326815875223),(1183,103915594293390),(1185,1139544860908855477),(1186,109411771653779054783848495),(1187,3416427),(1188,9298240005718076661856),(1189,1044953873692147880),(1192,13577366650333239574576),(1193,940906974040069923420387377230),(1195,7084401006900703273116),(1196,15101272268),(1197,309512515282083774287235506190),(1198,8782736492798451267549151449448495),(1199,71333707672649395509747776),(1200,126456052285468),(1202,1040432681273663534),(1203,1099010265910542536),(1204,1040428282691068039),(1205,1058442130840871051),(1206,9335151511563212128460),(1207,106115020226720),(1208,1094477526070509718),(1209,123709286916241),(1210,1094477526070542490),(1212,8006805749185482211462),(1213,96722588789153246367678496),(1215,66498779342142890883367052),(1216,977398780709625990),(1218,1099011914909311159),(1220,133605831188693),(1221,792729753094414482),(1222,134154848641193),(1223,16376332457),(1225,9298244509318174343337),(1226,118209782145162),(1228,1094498968359362743),(1231,127007620407462),(1232,130304812941480),(1233,11806479192865420607517),(1234,118759538204838),(1236,69823768081461586374811817),(1237,13356040329),(1239,132506654998704),(1241,104576031414278396255133725),(1242,3732416480631746550397719739105311),(1243,8523206506205483950226),(1244,8892375597952793968813),(1246,139102717927605),(1247,1139543212379799765),(1250,86871888756769),(1253,1589814654229102662),(1255,13577312604388730871887),(1257,38884462676264130927638662805811617806),(1259,73450877460084016599351430),(1260,8670987639222433071242),(1261,8966158069546815512711),(1263,596756919013758955509357445152),(1264,14508844018487257410486286),(1265,9335147005214604402909),(1266,76171292834334579537576138),(1268,837765199746654355),(1269,106690913674791253176475662),(1270,4612122915974116999197),(1271,1562766664964194318),(1272,279807093454649707523289243680),(1273,8486331036855090659496),(1274,824256049930616982),(1275,116010826260627),(1276,127008761381033),(1277,8707921672962785788108),(1278,1040455771153162409),(1280,133605830877365),(1281,37783212016548400826384464),(1282,73450914556265487358607560),(1283,8560329705974331457736),(1284,1040455772629557383),(1286,134156593717464),(1287,139104530301148),(1288,9298244508215508598956),(1289,14508844018487257410486289),(1290,1085485719978639529),(1291,1080992019110232231),(1292,133604757135541),(1293,544757696995555425099690688652),(1294,856720400505552597449374777372),(1300,851278747542053002),(1301,98416425255046),(1302,132506990731472),(1304,101167352135815),(1305,126456052301854),(1307,133605831123122),(1308,24181431311140196295327758),(1309,23879015370781403396653070),(1310,9298244509318174744777),(1311,27808651527885493341773846),(1312,1094507216106094805),(1314,309519165813032273038830600224),(1315,6899911046515867697290),(1316,1058448728514699406),(1318,9003105606939157643476),(1319,1032515441575152628765896966170),(1320,4543789646381054068602652398338188),(1321,113257281757265),(1323,1094475876803010707),(1324,8597223194669492920498),(1325,9003051564291103056050),(1327,132506654998701),(1328,981871590654828571),(1329,1094507216106168533),(1330,1085495618804547756),(1333,1139544860908806301),(1335,1878069771875745852),(1336,1085473625619144864),(1337,13577366650333239771216),(1338,103916265373864),(1339,71949394360434730372570712140381683743),(1340,9335133493865228107976),(1341,34155991687204313848217632),(1343,66498742345067554189582476),(1344,8707921672962987213006),(1345,1072111387911702669827462397966),(1348,139103053611165),(1349,14020088509751939129436),(1350,8043618171433854951451),(1351,127008761372873),(1352,132506990485680),(1353,1094504467595583690),(1354,1094475326778867880),(1356,827020116834338899993043746830),(1357,37783211944481459865616416),(1358,37783211944482009621430304),(1359,134702188298408),(1360,1013416031379890333),(1361,127008761258150),(1362,819750801304248454),(1364,869293695874416782),(1365,29319845686869884500394006),(1366,1139543212648243401),(1367,96768768565387),(1368,601711403165195288395385774158),(1370,1139539910891774106),(1372,1094477526070411414),(1373,1094477526137757862),(1377,8560329705972183711912),(1378,8929061901822569136274),(1379,16376070233),(1381,132505379938449),(1382,14564384972),(1384,9298249016766092779736),(1387,1139541013624946888),(1388,11806479192865622130720),(1389,11806479192865622065184),(1390,139103791669429),(1391,1139539913106481325),(1392,139102986395829),(1393,819746952006787218),(1395,6899884020519922712710),(1396,133605159788725),(1397,842273747780214938),(1398,1135041812513849533),(1399,1139539913106366621),(1400,127557845835945),(1401,127008090022057),(1402,1139543212379799721),(1403,71783423533887525976083233083736473678),(1405,842274297670353043),(1410,101717107900584),(1411,1589821252104175642),(1412,70125593671962976815866022),(1413,127008761372841),(1414,132506990280785),(1415,134154915578028),(1416,128452980529038365945503823),(1417,1139544312226996424),(1418,596756919013758955509357436960),(1420,1139544862049927341),(1421,1085496717980573866),(1422,67707852749232456777400464),(1423,123159866687693),(1424,544757697290793402271590924428),(1425,1094478076094898330),(1426,111225787599529900205940815),(1427,133604757168309),(1428,53199119357155448965939336),(1430,1139544862318100653),(1431,9335147008512400982216),(1432,869297544769175725),(1433,73450729886136926427529384),(1435,1135039612953428137),(1436,1058462474557808840),(1437,134156593668265),(1438,1085496716772614289),(1439,1139544860908789941),(1440,828762948562706598),(1442,133605831123154),(1443,133605831139541),(1444,1139544861915750584),(1445,1094477525197996179),(1446,139102986633397),(1447,139104060375221),(1448,1099011913835520147),(1449,7674696810111240904840),(1450,34155991763778153507848224),(1451,34156139369260888915304480),(1452,1044962121035997319),(1454,134155922235561),(1455,34155991763780352463994912),(1457,1843286),(1458,599232499111769452597506064552),(1459,995415378242396298),(1460,139102717935797),(1461,139102986404021),(1462,130874743193266520553127968),(1463,720663361888641039),(1464,2974031),(1465,1085495065290580110),(1467,127008090103977),(1468,8965959894120512315530),(1472,106114953126033),(1473,12765561280206010277917),(1474,8523413694330344759475),(1475,68613440138143526198296711),(1478,309514329630138468605683433504),(1479,1094503917571096746),(1480,309519165923712737481087778833),(1481,279798327561762288056119066655),(1484,1139531665427095725),(1485,14508844018487257410519054),(1486,133604757184693),(1487,1058449279075868826),(1488,1058470169931014317),(1489,1094503917571219669),(1490,72846377854976078946623630),(1491,1085463729074946190),(1493,139102986346675),(1495,1044962122311000233),(1496,29319845736440270149992480),(1497,8670987648019868237962),(1499,1884275),(1500,8117414157133615882380),(1502,139104530170044),(1503,119861130215514),(1504,133605830910133),(1506,579425760714622238660811366566),(1508,1753203),(1509,72846377854976078946623658),(1510,544755278406032920444406988938),(1511,10551947455322220896270),(1512,1441255788969852960),(1514,1135030266232520905),(1516,9298023808193931911324),(1517,8966135548799832473746),(1518,130304208887976),(1519,1040432681274695830),(1520,32342344757422828875407377),(1521,8523413684433464967302),(1522,39881586497198854570516848326027370510),(1523,67707557569739948162424879),(1524,1040450824424702118),(1525,128657223237738),(1526,309519165923789295375412863002),(1527,747788327911460538984306098190),(1528,623994324019996184319710838956),(1530,127008760782983),(1531,119311173255368),(1533,117659959222411),(1534,8523224525001234464906),(1538,1139534414541709485),(1540,927828394320977935),(1541,126457663111246),(1542,105560699969583),(1543,12322888959833724805134),(1544,4665484109443757495728421985124487),(1546,131956831862896),(1547,126458871070816),(1548,126456723587136),(1549,34155733468823776722681870),(1550,1753143),(1551,1753270),(1553,1753191),(1554,1884374),(1555,138544975421531),(1556,138553095626845),(1557,1884342),(1559,106115422871725),(1560,131956832125040),(1562,7600923336362504347663),(1564,846779546095444138),(1565,846779546095444141),(1566,309519165923712745178675937294),(1567,133606233612469),(1569,102816283992218),(1570,8523413693231168536710),(1571,1094503917571063974),(1572,1094503917638443174),(1573,963883583378350223),(1574,101716571013289),(1575,995415378779332754),(1576,6862977020473640075402),(1577,1080977169931051089),(1578,126458199769116),(1579,1085495068646342832),(1580,7342811698354348181614135569932316),(1581,15637487750),(1582,12322906976431257542726),(1583,12322906976431257542670),(1584,70728802072555694746058768),(1585,1860004240370647054),(1587,139104530301116),(1588,869298094256513184),(1589,435806883542358030672054009992),(1590,9335151511563211866284),(1591,71032730812578761746538634),(1592,1135028616763613340),(1593,106114684625056),(1597,604188189569231917139658973359),(1598,123709286932626),(1600,788210208870621318),(1601,96768768532615),(1605,71633024244755130426712096),(1606,1139540462124204220),(1607,73450914551754740368490634),(1608,1085496717980590253),(1609,1099010265910280359),(1611,130303873360038),(1612,12987016787981905813536),(1613,15200626076827052007456),(1614,1053944579802652841),(1615,1085466478122467473),(1618,132506990731440),(1619,39881586467469552325583787078661169178),(1620,977399328988913830),(1621,1139544862318485692),(1622,39881586497184346132241155702384754702),(1623,12765628834750780792858),(1624,132505379643537),(1625,138554573168781),(1626,1139544860908757149),(1627,981904029940023442),(1628,39881586497184344508779040283144962062),(1630,65894353330339971014918343),(1631,102815948316811),(1632,127555631227030),(1633,128108608520396),(1634,8043694749126906568850),(1637,1843230),(1639,134704335896755),(1640,1080981022584717456),(1641,9298212923638247186507),(1643,9039854957905986379926),(1644,8855419042361449373723),(1645,1761370),(1647,96768768655499),(1650,8634098642579275219111),(1651,6936818041062713122950),(1652,9298086833846011830353),(1653,103366643605651),(1654,15637733513),(1655,13758685321),(1656,981899631557959818),(1659,101167351849095),(1660,12416639148),(1662,788225054022451334),(1663,13356005721448725102634),(1666,1080992019110371496),(1668,8043586647342552670351),(1669,8707921672960638042284),(1670,134702255218834),(1671,6789226074074862731402),(1673,8265069165717538734161),(1674,279798327561780294207553093649),(1675,1094475876803190950),(1676,9298240006267967209642),(1677,12765628834200420999194),(1678,13355924648408021327914),(1679,8043492070650799120522),(1680,1139537711801491625),(1681,842259452384067718),(1683,34156102417216046910119953),(1685,8892389116999019921579),(1686,1139543211641364653),(1687,1139541010403442861),(1692,106115489980585),(1693,65893947393870761792094364),(1694,1058449279075877039),(1695,1085463728873414795),(1698,1094478076094898346),(1699,132505983983792),(1700,1094477526137757831),(1701,6899911046515666509959),(1702,111225787599529898595065903),(1703,4746598883509989897574609851596936),(1704,1982694),(1705,8634121186418619629703),(1706,14027399352),(1712,2676407965341918613877816296856245255612399642),(1713,9298240006267967250602),(1714,1099011915513651410),(1716,69823804974949733793865862),(1719,12322861933837510909966),(1720,1135040162575089844),(1722,134155989426345),(1723,7464550728467797809687260811755567),(1724,139104530268344),(1725,86446239585456102966550542),(1726,8265123242997524987979),(1728,113252852031503),(1729,5132043911673487238910389431894200),(1730,16242229462),(1731,544755279439118145865691332752),(1732,1491059),(1733,711654509138894875),(1735,827014676003959742973000204302),(1736,225322920576877649162462814222),(1737,117660295028915),(1738,1053939631262097546),(1740,279803768724178316658479456278),(1741,85770296369245),(1742,8966176069101918019757),(1743,11806425149670160719904),(1751,4868293345967603203088656224075916),(1752,869298093920878737),(1754,1099011913835569335),(1755,1085463728873529489),(1757,1067480117562171565),(1759,86441553675605619815735313),(1761,1630397080600928330),(1762,98967926202513),(1763,1837537373954220104),(1764,6863017558368784269427),(1765,111234162421339913628229664),(1767,10551893420373096783898),(1768,70729798237268071574225031),(1769,134156593717432),(1771,76171219020335037667475627),(1772,1085497266797142192),(1773,13577312602188029632529),(1774,8966135553199758000274),(1775,1094507216106168529),(1776,96768768655375),(1777,133605159870645),(1779,601694173906050288695307788426),(1781,869289297358094493),(1783,1855518784631537712),(1785,1139544312159985846),(1786,9003105606937009897652),(1788,1085495068646301872),(1792,129206173704365),(1793,9003020031948765069496),(1795,13577312602189237706800),(1796,103916131229862),(1797,86441553765684210439553055),(1798,824254949747777679),(1800,76171182140359338062487722),(1803,76169411027718040785748122),(1805,130304678666394),(1807,132505111232681),(1808,1094503917571121322),(1809,1058458625931321514),(1811,12987070831177367224352),(1812,1094503916228755635),(1814,132506654843053),(1815,1058458625931436205),(1816,932341341542989959),(1818,869297544769151130),(1821,869298094524981421),(1826,1099001469213524152),(1828,842269349196734606),(1830,117659959279639),(1832,824254950418817166),(1833,824254950418858126),(1834,9335147000265929572564),(1835,1139544310884499628),(1837,36224383817068255530060829392864927776),(1838,279807093454708262015361998880),(1839,119855156830301),(1841,9298140877039728304144),(1842,9298239962829606625341),(1845,279803768724178326555694850080),(1850,29319845736439718850330655),(1852,8633724794875492786192),(1853,132506655064248),(1856,7932924207195684651159),(1857,76472675437228434505547921),(1858,981871590655615111),(1859,792357796324418850233786949664),(1860,981886983952621703),(1861,139101979648157),(1863,37782510941182860168790047),(1864,1139544312159510685),(1866,601709892007956818701038461062),(1871,8855491110951476633678),(1873,9298212975316300472413),(1874,41875144472763757057525538908229812372),(1875,8707921672960839467182),(1876,9003105606937009922230),(1880,73450914529229594131062918),(1881,1094502268035072179),(1884,104576031436796394391986205),(1886,128105185681579),(1890,5801348568476083368658189708288032),(1893,105563720261665),(1894,4543774792309250200223153719959688),(1895,133605830926517),(1897,747786513489713412628992614414),(1898,8855491099955487432747),(1899,41875550224941885146564326238527291406),(1900,100949475383920686996774982),(1901,15938549891768062181424),(1902,463043377573595008880301309966),(1903,7600896314764337471503),(1904,73450582451812418142527634),(1907,1099011914171326642),(1909,869297544769151136),(1910,5111773884190569820362239156502682),(1911,8265069192108837552161),(1913,9335147007963584495797),(1914,869297544030847121),(1915,65893393987040002270527634),(1918,86867928686625),(1919,856725237389638869256136818714),(1921,1982551),(1922,1982678),(1924,4543804502870635771214118203326608),(1925,86871888371745),(1927,102262970523709),(1928,9335142493365619548306),(1930,37222846517228019213326998165016182928),(1931,133605830647955),(1932,123154966519841),(1933,856725236946700783730016108570),(1935,1032515439619671655611617468447),(1936,85766269542459),(1937,1094498968694874259),(1941,777488611213829415970521333810),(1944,1135009371148263485),(1945,1661864000654606384),(1946,309512818472836928721450778650),(1948,856730678146176996341057290266),(1949,1053963823470985419),(1950,126456320933946),(1951,126458468417626),(1954,8634085138372831223839),(1956,123158188507169),(1959,1094507216106094773)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2049255 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x103a089c3d50789 0x201c06041938092 0xa341168221062e 0xd3411782270b96) (w 0x27cc0d38b650072 0x18440028e2d0346 0x361201cc56900b2 0x2ccc6a840598a06)) (q (w 0xe601c81a31c5a 0xe411782270b91 0x22c46a38a0e8073 0x69c01c833716ca) (w 0x8bc71682270346 0x1f1c4f5881e8073 0x17fc0c687810fce 0x1cec42480050596))) (q (q (w 0xa84006847f077a 0x161429d85df0bba 0x16cc002882f1596 0xffc11a82211c5a) (w 0x14ac2e486050926 0x30611782270b96 0x10dc2f080811051 0x14ac1fd80c108b2)) (q (w 0x1724302806d0b96 0x1c82060c22f044e 0x6ec06040838106 0xe41108ba70492) (w 0x2b2c04b40c1844e 0xb742f1418d94ae 0x17ac0c6800c832b 0x12420c6c1bb0c22)))) (q (q (q (w 0x123466b4195832a 0x14ec6128611032a 0x21446ec818d10ae 0x38b406086110bd6) (w 0x8845d382490376 0x89c11780390b96 0xa7c57d8ae68183 0x88412481bb0182)) (q (w 0x1da060c039044e 0x135c49e82490376 0xe41138221127a 0x291a0c6c0c11c5a) (w 0xcdc0c682e10096 0x105404b404b8072 0x36140708acd084a 0x172c5488ba71c5a))) (q (q (w 0x88412481bb045e 0xaa40058039044e 0x30402581a705c2 0x12c2858d848097) (w 0x2f32025c0c11c5a 0x54c07540e18336 0x122421b87cd01da 0x34fc5578091100e)) (q (w 0x69c00280770016 0xb7403681bb045a 0x14f42c1804b0492 0xe45d380c10b96) (w 0x89c7168221045e 0x3040258e0d0082 0x38b401c8221174e 0xd1c07584188083))))) (q (q (q (q (w 0x23c308843715da 0x160c0258e0d0082 0x2e9c03680c10a7a 0x88411780050b96) (w 0x1067168039044e 0x6ec020808100ed 0x2e9c025824905ba 0x89c01c80c10442)) (q (w 0x2e9c2e583fb1c5a 0x89c1108039045e 0x38b406080588073 0x3a8c3f440398072) (w 0xc0c46181ef10e6 0x59432a88891152 0x1f0c72d87b48083 0x464020404b8fc2))) (q (q (w 0x1c44129887c80b3 0x1643bb876b0eda 0x1664248c090096 0x1de71685031849) (w 0x1104248831f0bc1 0x17243058607184a 0x172c6788007072a 0x1ae2047c3730b0a)) (q (w 0x1ed43cf876b186a 0x23c29e8ea68123 0x89c03b82350072 0xe67168221045e) (w 0xe44ba853d0739 0x8842c28cf100a2 0x8bc11385cb1c5a 0x8842c283f500ee)))) (q (q (q (w 0xe611782270b96 0x147a047c0050e6d 0xe439840eb9852 0x172c03b83f7174e) (w 0x8841178585044e 0x226c00986368073 0x105c0b28cd90186 0x175c17240139012)) (q (w 0x90a03bc9fd03b2 0x30e47d808d1932 0x20b20c6c3d30ed1 0x23346bd8659132a) (w 0x23ec0c688e70f0e 0x118428584fd0a12 0x656281800508de 0x196429d82db1059))) (q (q (w 0x1e1c4668d7b0082 0x5e447d818d11ce 0x11bc230850309fa 0x142428580050e62) (w 0x18bc2c58c588083 0x7362bb83170632 0x35ec32a8889128e 0x140c28489d3119a)) (q (w 0x13f428581790046 0x73e002846f08c2 0x7bc1db84d1018d 0x1ddc3a587691b16) (w 0x31e3b687710ee6 0x118406381cf0081 0x13f4002873108de 0x10628485030a16)))))) (q (q (q (q (q (w 0x1045f281cd0185 0x202444489470d8a 0x274c4668d7b0caa 0x11bc3988461018e) (w 0x5e401185030a12 0x10627e80050a16 0xb9c2f183d10a75 0xd6c146848d04a2)) (q (w 0x3c84180882d06ba 0x13f4002850b02f2 0x1964444868d0e6e 0x23346bd86551012) (w 0x5e4284884513a6 0x140c27e80050a16 0x211c3a940c38082 0x1cf406683210eba))) (q (q (w 0x195439f88d11e72 0x31e46688fb1af6 0x6320e6cf0b0e7d 0x23ec0e7c1cd018e) (w 0x26cc3a141d58e5e 0x147436286b70e7a 0x13f434481cd0a06 0x142439c872d0a16)) (q (w 0x7b649d8a4883b7 0x8ac6b18bab0351 0x24ec462824b0ac2 0x156400681b30412) (w 0x11042ef85751036 0x359429c84490916 0x7b463741f58046 0x6a42b18bae83db)))) (q (q (q (w 0x15ec62641f79922 0x33c42c242378b92 0x97e4f784b084b7 0x1ce213dc0cd0d1d) (w 0x9ec56d427d8a12 0x4c4421427b8636 0x188c63741318636 0xa3e2d889fa850b)) (q (w 0x24ec154cd630495 0x172c75e85c68593 0xb561ec85970bf2 0xbae0ba81550271) (w 0xbc65d989370625 0x814333883d1871 0xc060308158840b 0xc263be86fb1e71))) (q (q (w 0x4ec09b804302b5 0x1cc403e8040826f 0x24343a9431f8d12 0x1424398831f001e) (w 0xcbe18f87cf09fa 0x1eba1a3cea502a9 0x1df43fe87e50006 0x73c344434d8f9e)) (q (w 0x142c28184fd0a12 0x17743028490839f 0x11fc2ec861086a3 0x2f8c61782f906a2) (w 0x3fc58581a90aa6 0xd8e28582a3053e 0x1c4c2c584bf02c9 0x4240c9845d1812))))) (q (q (q (q (w 0x1f241ff810286db 0x9441438d61016e 0xc4c0848d0906da 0x1cc412188fb03fe) (w 0x2d7a081c1991e16 0x40c18b8177181a 0x3c2c398824311f6 0xda45c081968207)) (q (w 0x161c081832b1662 0x156c2af854f0c0e 0x30bc4a541038bca 0x17741c381031586) (w 0x1a241b184850916 0xddc3ff8eb100be 0x2a3c0d480331096 0x142c28185091616))) (q (q (w 0x1cfc14f8b4709fa 0x18405c410389fa 0x150c320831286c7 0xdb619a80610446) (w 0x56c084817502c9 0xdb619a836d02b2 0xe0e1b68f0b10f5 0x1cb41ff83630e19)) (q (w 0xedc75c83ef1ade 0x9440f58c8f0e86 0x19dc354823d047e 0xe0c32a865711a2) (w 0x8c39e873900fa 0x2d1c0768bf5000e 0x6a439f80190546 0xe3c2ac81ab0372)))) (q (q (q (w 0x13f408185750e62 0x1cbc28485030a16 0x392439841038a16 0x45428f806d1cc6) (w 0x102454c81811bb6 0x6e62ad88d50f7e 0x1b140dc8b250e89 0x12d435e86b70d52)) (q (w 0x310c084855b076e 0x1f9459287e28373 0x12c20dcc55b0372 0x3a8c7a287f90bde) (w 0x310c08481b90fc2 0x12c444689528373 0xd8e3e187cf099e 0x1cc401dc1f90075))) (q (q (w 0x58c194807d05a2 0x1adc77f818102ca 0x1bc437386951066 0x181c45983630372) (w 0x17942a088bf0abe 0x310c084872f0bbe 0x178c21d848b0aa6 0x1424281850b09fa)) (q (w 0xcdc697862e8303 0x24dc1008c8e8373 0x20c46e1830e85a3 0x12d447d86bd066a) (w 0x9643f483b7073e 0x1f743e287ef0fd6 0xca417081808653 0x6e42af860705a2))))))) (q (q (q (q (q (q (w 0x7740d48c430212 0x122c2f285530ab2 0x178c2ef843b091a 0x13f428185090206) (w 0x10d41f441038046 0x10c4c582650456 0x331409d8be303f6 0x2e3438f41819d12)) (q (w 0xb4638b87190e56 0xe0e39788d906c5 0x336403a8c3d1d45 0x1daa071c0e30df6) (w 0x1dc43b4877d171a 0x1e845c687b0877b 0xef437d80e30f86 0x212462982d10706))) (q (q (w 0xabc125825104ca 0x1e82071c3b5009a 0xe0e3b687c30232 0x133c3d28b910f69) (w 0x33645018ea31cc6 0x2124629872f0df6 0x273c65387e2878b 0xd8c0b2865711ee)) (q (w 0xd9c42483c50e5e 0x10d41f4858b045e 0x15403682450102 0x1c02f8be301c6) (w 0x154c0ee81a90ab6 0x21645f740558ab2 0x2a6446a405f8a86 0x3a8c26786a9076e)))) (q (q (q (w 0x38e0b2825f0cae 0x9160ba81531e15 0x1f843f28b110fc5 0x9140b280e30cae) (w 0xd8c03e805f00ca 0x157c2ad85410e5e 0x8543d5405f917e 0x102439e8119099e)) (q (w 0x17c37d8cd900fa 0x38e45f855f0e5e 0x15d44db80550019 0x60445f85e50876) (w 0x12342ef860705c2 0x157c5a38a8f06ee 0x15642a981dd0352 0x40c2f184490916))) (q (q (w 0x140c28584fd0046 0x38c1c140558a12 0x15439880ed00be 0x6040d585e50876) (w 0x12342ef860705c2 0x157c5a38a8f06ee 0x15642a981dd0352 0x40c2f184490916)) (q (w 0x140c28584fd0046 0x364443f40558a12 0x5643c48c090d06 0x3b476580910562) (w 0x1cc41b38bf50032 0x7f410f8221001a 0xf541ed83c103d6 0x1544788e21076a))))) (q (q (q (q (w 0x6ac2ad843b0e5e 0x181c1708181117e 0x2a3c1bb848d0bbe 0x7740d4855f168e) (w 0x112424585590aa6 0x13f401181030bc6 0x15628485030a16 0xf6c1108b210eb1)) (q (w 0x23c4710859f03d2 0x1bf4203869880bf 0x1af447b88310b6a 0x35f41cf84b509a6) (w 0x46402f82590fd2 0x1f143d387ef0fd6 0x60402a87730fba 0x181c1bb82e1079e))) (q (q (w 0x174454788bf0abe 0x13f428585030a12 0x40c2a08b470046 0x1794224848d0876) (w 0x7740d4855b0bbe 0x178c24585590aa6 0x17e08c8d1a80ab 0x24643f8c090439)) (q (w 0x56c02480b90335 0x9ec3d040e382b2 0x1eb20c0c7c30f8a 0x7a63f187f90006) (w 0x5d42a18193068d 0xb5c23f86108327 0xa942ac8245999e 0x40c02a848b0892)))) (q (q (q (w 0xf1658c86288783 0x1564303848f05c5 0x153c30a43cf8aaa 0xd442a943d3890a) (w 0xb7416b83d306a3 0xf0402a85dd079e 0x23343fa8d7a879f 0xfd61e0838687d7)) (q (w 0xfee03688fb039d 0x13f4281893f067e 0x91c04f8232882b 0x1914343409f812e) (w 0xbfe17f873f0833 0x1ebc3d584050f59 0xbfc3d087a70f4a 0x1d3c086839e85ff))) (q (q (w 0x1e943d787ab0f5a 0x1064182439f8f42 0x1a241cf88cd0e7e 0xfa40ac83ff11f6) (w 0x27c12581eb0446 0xf3427e80230a16 0xfea04fc5030a12 0x2f74118824b02b2)) (q (w 0x1054324836b013e 0x142c28182f904c6 0x27e0e1802309fa 0x233431d88e71235) (w 0x23ec0bc8845073e 0x10d60fe8c8e8833 0x10d404f85a510a5 0x14240e1854f07a6)))))) (q (q (q (q (q (w 0x239c39b409f8a06 0xbac47d82ff031a 0x7ac1108c6902a6 0xfa412483ff014a) (w 0x1b404b806504ca 0x8c27e8c971252 0x140c28483cd0a16 0x1f3c5f6875280cb)) (q (w 0x23340e7807d0f92 0x2340e6839f0486 0x140c28488fb1202 0x1d12046c50b09fa) (w 0x232c373818d822a 0x10740bb807d07e2 0x5d4113814b07fe 0x11a40ac819b062e))) (q (q (w 0xcc046806702a6 0x14240328731013a 0x142c01184fd0a06 0x2e6c10e8a8c80cb) (w 0xac447d87131812 0xd9c0ac803302f2 0x87c1108731013a 0xed41f283db03d6)) (q (w 0x1cbc4788c8f086a 0x156c2af860700ca 0xd441bc809f0aaa 0x2c2c54781a906ee) (w 0x3c5c06980d907ea 0xf3c5ed80090016 0xa341e085dd0bca 0x140c284810300aa)))) (q (q (q (w 0x2d1c01184fd0a16 0x5d46398eca8067 0x32cc4fd40558e7e 0x7f40e4406580c6) (w 0x27e02a808d8352 0x1f8c3d681310f79 0xf6c2c041039002 0xcc61541c987ce)) (q (w 0xd461a781a885ff 0x188c5d9800d0402 0x22a430d86fa8783 0x31438986751736) (w 0x1a240cc8daf1812 0x24ec175815911f6 0xd2c0e4858b126e 0x2fc41478d0b041a))) (q (q (w 0x142c00287310046 0x3c8c1e084fd01da 0x140c2848b4705fe 0x16b450e428f83d6) (w 0x1c4c33a8b9b11a2 0xdc400a8c09018a 0xbac47d86890332 0x5642fc89fb076a)) (q (w 0x88c11289d90276 0x68c10f82210406 0x1cc401181eb051e 0x13f4076850b000a) (w 0x2d1c17f8f230782 0xe0a147c5090a06 0xf3e4748cd91cba 0xf3c0b286530e91))))) (q (q (q (q (w 0x1a240cc83ad1812 0x8bc175815911f6 0x24dc49d80470b16 0x160c6b181a3000e) (w 0xa3c68c8bb30b12 0x1cc4076800f0782 0x2d1c01185030a12 0xbfc0028f2309fa)) (q (w 0xa743f7428f8a16 0x202445486c50c36 0x2a340b2429d8caa 0xbcc17143c19af6) (w 0x340d880fd079f 0x160c0fe82090352 0x142427e829d0b16 0x6a40fe82a887a7))) (q (q (w 0xf04077806d1ca6 0x3c8c34483d3083e 0x140c147828505fe 0x24dc09d42a98a12) (w 0x140c47d82a887a7 0x2e841a542a989fa 0x66c032815887cb 0xbac1544065868e)) (q (w 0x8c27e80ed00ca 0x142c79183d3168e 0x1424281828507ca 0xa1617f8005051e) (w 0x2c3a147c2c91765 0x140c23f828f03fa 0xa142f285dd0a12 0x177423f8b0e8553)))) (q (q (q (w 0xf02164c2850bca 0x1a3420788091812 0xbac74386890332 0x3c11782e700ca) (w 0x160c6b182e3000a 0x24ec10181c71bea 0xcc0038623126e 0x140c27e848d01da)) (q (w 0x17742248b470a12 0xa142f282a90e62 0xb240d1850b0046 0x66400a809080cb) (w 0xbac1b888fb0d12 0x17e44fd8159076a 0x88c74489d9000a 0x80417f8225043e))) (q (q (w 0x1945d98a29001a 0xaa439882c90346 0xa3421d844901da 0xa142f285df0bba) (w 0x13f428585030a12 0x32032cb470046 0x147a048cf23069e 0x361c47d86891046)) (q (w 0x3bc24685e31452 0x66c1ff802904fa 0xecc4078ecb0132 0xe2c30a8c17054e) (w 0x10441bb8acd005a 0xcc011800901da 0x244285873109fa 0x15ac5a38bb3041a)))))))) (q (q (q (q (q (q (q (w 0xb544fd85990352 0xb6281850900ca 0x24622482a30bc5 0x834048802d0019) (w 0xb544fd85991766 0xb603285030a12 0x21fc34488e707d5 0xbac78a8c191812)) (q (w 0x122c20882a70696 0x8c5ed843b08fe 0x27ec2cc81a90066 0xddc49b850b0e62) (w 0x3b4284806505aa 0x7ac27e8b470016 0x246281802d0416 0x244142cacd15e1))) (q (q (w 0x6a45a383770ada 0x142416a89fb0b32 0xa12048c0650a06 0x6a45a383770ada) (w 0x142416a89fb0b32 0x28e2142c0650a06 0xd1c43f8689119a 0x38a40cd831504fa)) (q (w 0x150c01883ff0822 0x11fc24582a71812 0x142c39880230876 0x13f400580ed126e) (w 0x6a45a383770ada 0x142416a89fb0b32 0x16241da80650a06 0xb400382850122)))) (q (q (q (w 0x12440ef88ec8063 0x3fc0188acd0c2a 0x2c1bb856d050a 0x2d1c285802d000e) (w 0x27ec2cc81a90066 0x140c284806505aa 0x147c41083c0805b 0x3a240c188fb0d12)) (q (w 0x1a40cd806d0012 0x1cfc104824d012e 0x31340ec83ff1596 0x185470f809f07ca) (w 0xddc2b688f50822 0x142c0198b4709fa 0x6a401681ed04da 0x19416a89fb0b32))) (q (q (w 0x9b450a85090a06 0x27ec2cc81a9005a 0x194281850905aa 0x173c0eb8ca8805b) (w 0x19659b803185e6 0x119a048c1d713e9 0x954703409f8706 0x35dc04f807d0206)) (q (w 0x107420b865711ee 0x3c30a80550ab6 0x4cc07784870e62 0x140c2848abb05c6) (w 0x68c285800509fa 0x1f2a0f6c02d00ca 0x1f243e78eef0522 0x82603e8edf0f8a))))) (q (q (q (q (w 0x56400680570335 0x19640b2810902aa 0x1faa11ec23d0cf2 0x4dc17542858206) (w 0x95411e42a782ea 0x10741048041050a 0x140c284834b054e 0x142c398800f0046)) (q (w 0x1aca11ec00509fa 0x3b411e8999091a 0xcc0d581b50362 0xb403281a31e46) (w 0x13944cc4065968e 0x18540f181ec836b 0x121c24685e305b2 0x19603283cf00ca))) (q (q (w 0x114430e840904b1 0x1a3c46188cb1152 0x5dc6cf8b930d1a 0x38c1048317050a) (w 0x64c02d83a1083a 0x7b61bc800d072a 0x1f7c3f880030f51 0x240c0bb889b0a8a)) (q (w 0x8241ff8317050a 0x19c20e82b102b2 0xd1c1bb81750336 0x7b4744838b0042) (w 0x142c28485d1001e 0x140c01680330046 0x3b427e80050596 0x1944d58f23168e)))) (q (q (q (w 0x1cc466f84a683db 0x182420c849103da 0x14242ee81a90bca 0x3c8c01684fd0a06) (w 0x6d4032850b000a 0xb8c17382e5051a 0x21c07080c283db 0x934006813b00da)) (q (w 0x13f4285850319be 0x3b4a043c0050046 0x240c40e88f709da 0xa14346869104aa) (w 0x5d418b841d06b6 0x10403080bf02b2 0x3a24014806d0132 0xb9c01185030a12))) (q (q (w 0x142c398800f05c6 0x602070c00509fa 0x1bc44618d770812 0x9544818a83124e) (w 0x38c1048285062e 0x140c9805b083a 0x30c104890081c7 0x3c070800d01c6)) (q (w 0x3b40d480870e62 0x156c1d883710756 0x140c284860d12ce 0xb40198b470046) (w 0x142c0028f2309fa 0x11fc17182e700ca 0x6d40f68ccf0916 0x5640ea408785ca)))))) (q (q (q (q (q (w 0x4ec03682210446 0x38666f824d0492 0x66c60483470329 0x13f428585091092) (w 0x1da2071c0050046 0xd6c02c868d18c6 0xd1c0848137062e 0x66c60483ff0082)) (q (w 0x3c65883b91092 0x6a407680e10e62 0x8c2818509010e 0x3c8c27e802d168e) (w 0x6d4032850b000a 0x10202cc2e305ce 0x1cc40cd8c0902b6 0x99c114822704f2))) (q (q (w 0x1401184fd0a12 0x562043c0ed0a16 0x1a3402088090c82 0x3c20e835f0412) (w 0x8c28185090e62 0x106285800509fa 0x1b40cd815b0185 0xa9c020824f04ca)) (q (w 0x13f4285850301da 0x8a412880050046 0x106043821f044e 0x6a2024c0490275) (w 0xb8c17380590082 0x194791802d168e 0x18642db4041836a 0x27846b088f71186)))) (q (q (q (w 0x105c12a865710ca 0x3c20e807d050a 0x93c6588731013e 0x4ec02780490336) (w 0xa9c0ac815b0212 0x4ec5e64059800a 0x18402d80670336 0x219412a8284810f)) (q (w 0x3c19c819300da 0x1cc401f8a2b1d9a 0x8842b882490756 0x16418b80c1044e) (w 0x8c27e8509010e 0x14281802d0066 0x3b407781b50a16 0x179403281a91e46))) (q (q (w 0x185462d855b0bba 0x123424385e305b2 0xfe02080fd168e 0x142c281850903a9) (w 0x7ec127405989fa 0x164036809f9252 0x23441848f2b063e 0x5e420f86551112)) (q (w 0xa3401f88fb0d12 0x3bc24685e30352 0x13f428481b50082 0x142c0028503005a) (w 0x12342f1403f80ca 0x239c358404185ba 0x94431d88cd06be 0x7ec5d3824b073e))))) (q (q (q (q (w 0xcbc00281bb001a 0x6a421d85e505ce 0x14242f185df05c2 0xfc02080651e46) (w 0x142c0bc850311f6 0x1b434484fd000a 0x2462060c02d00b2 0x94431d88cd11ce)) (q (w 0x33f45d3824b073e 0x822061c0050376 0x1cc40078c091962 0x17740d485e50186) (w 0x1b4060828d048a 0x2d1c284868900b2 0xfc0328f23005a 0x142c0bc850311f6))) (q (q (w 0x1eea02cc4fd000a 0x1ddc3f087ab0262 0xd1c024893e8183 0x7ec09d40c382b6) (w 0x99449f824b02b2 0x30c0cd8c81010e 0x30e00280870376 0x8241428255118d)) (q (w 0xd1c18b8175083a 0x3a240718cb102b2 0x1cc40e3800f000e 0x14240d480870186) (w 0xb401980230a06 0x194285800509fa 0x3b402c803f0356 0xd8a02ccf23168e)))) (q (q (q (w 0x3c20e832906ae 0x88c398844d0b92 0x640f58225043e 0x346a281bb0646) (w 0x6ac00287ff066a 0x71a043c1a9053e 0x21c09a8e8509ae 0x4240d482e70c0e)) (q (w 0x2ae42f282e10876 0x1644c2829f1332 0x3c8c032803f0082 0x13f428585030a12) (w 0x1e9a016c02d0066 0x1dcc3e287e90106 0xb601682fe8067 0x252201fc04d0799))) (q (q (w 0xa7445486c505de 0x25a020c6551012 0x3b402cc0090016 0x20e66987e480cb) (w 0x21e3e788011532 0x152061cd810d11 0x13f428581a903ae 0x2ef44d08a0e80ab)) (q (w 0x38423f898e81c3 0xb401185e9070e 0x38e2048a38805b 0x1dcc3ee816f0f89) (w 0x2b2c1d0843081fb 0x5be2e485cd0b42 0x64e09a8e850409 0x656076819b02b5))))))) (q (q (q (q (q (q (w 0x1fac3908d1311b1 0x6520dac7730f8a 0x6d20e3c3c706ea 0x1f743e287e9076e) (w 0x58446c8e62836b 0x7b4583851e83db 0x29dc76d41ed876e 0x1f943c987e30f6a)) (q (w 0x7ee42481ed0ee2 0x1ddc6308ea302fd 0x7ee128829f03f6 0x1ec42dc8a770de1) (w 0x1e3c3e78ab10f96 0x6d462981fb0eda 0x2124128829f0a76 0x71a0fdc1a904ca))) (q (q (w 0x14e4700819300a2 0x1d94132822903f6 0x140c2848c3b185e 0xa7c15181a909fa) (w 0xb42eb85470a16 0x64e18981090046 0xf6c69d8b3d0329 0x127471183d50ae2)) (q (w 0x18443078acd0932 0x13f4285850305f2 0x16140218cf0832b 0x9dc2cc82330b96) (w 0x16141ed83c6838f 0xa2021c2310086 0x26401a8487090a 0x341b887d912ce)))) (q (q (q (w 0x142402883c71a76 0xd6189850b0a06 0x4f436286610e7d 0x202460a84471e7e) (w 0x2e460486df06da 0x124407f801d1d0a 0x16fc1b983a501da 0x18344b381750762)) (q (w 0x38042c28acd06d6 0x71c02180351c5e 0x142429c81c5032a 0xa8c2ed81a90a06) (w 0x13f41898547053e 0xb42eb81930e62 0x1f8a01ac50b0046 0x3a8c267860d0202))) (q (q (w 0x1b14290851f0926 0x195c404808311ee 0x1cbc07fc1651472 0x1f2c209871a8203) (w 0x4043b687cf1562 0x30242a181b518a6 0x1f8c2678cb88203 0x1f407f84091002)) (q (w 0x140c28587390d12 0x3bd476540ff8a12 0x13f408080ff02ea 0x1cfc28485030a16) (w 0x9dc4dc40ff89fa 0x374c2af849905f2 0xd429d80ff141a 0xc4c08481930e62))))) (q (q (q (q (w 0x175c2a3829f0352 0x21a01ac023005a 0x1d1439e8c99099e 0x21e03e86ab10ea) (w 0x36640418cff1d45 0x182c1be80ef09e6 0x140c20481151c6a 0x1fe207fc55b00fa)) (q (w 0x140c07f87e31a3a 0x8fc0d585570dc2 0x1f404386790dde 0x21e284850309fa) (w 0x147c7138dcb0de9 0x1c2c43a86e70dfe 0x3a7c0a784cf0dc2 0x21c3e187cf0f96))) (q (q (w 0x1cbc28185090ba2 0x3bd42a140878a16 0x142c04381751d96 0xe3c652873f09fa) (w 0x7fc006853b0e62 0x7e4112830d122a 0x13f401a81eb0402 0xa8c2ed81a90a6a)) (q (w 0x8c01685d70a8e 0x21e56381da806b 0x13f447d82f90e7e 0x175c2a3829f0a06) (w 0xd419583350046 0x15c207fc02d0352 0x126424e882f0b96 0x23f417c86110c1e)))) (q (q (q (w 0x2f6411780ff0a72 0x151c01a832b066a 0x6a401185d7053e 0x28e40bb4035805a) (w 0x543988c0918a6 0x664344873f011a 0x1794248860905c2 0x172c1b885e1072a)) (q (w 0x33c41e38d1f0892 0x3a141da8051001a 0x89c11788fd02f2 0x10c18b832b066a) (w 0x14241008539061e 0x6e427e850b0a06 0xd462181090046 0x5da028c02d0352))) (q (q (w 0x2e6a07fc0411b9e 0x24541d68c090e26 0xc3c04e81eb0446 0x179407f8317116a) (w 0xbe40cc8689010e 0x14408485090e62 0x13f401181b911f6 0x310c28585031d0a)) (q (w 0x1a2207fc1a9006a 0x17842f2804102ca 0xc5c49f844900da 0x7e426b830f001a) (w 0x144084850901fe 0x13f401181b911f6 0x310c28585031d0a 0x252a07fc1a9006a)))))) (q (q (q (q (q (w 0xc3c21b89151372 0x38b42af8a5f052a 0x347408a87e28203 0x3a8c4a388f715ee) (w 0x2aac32a86571066 0xfa407783ff02c6 0x17542f583770922 0x18442ad85650bca)) (q (w 0x14ec29a80231296 0x13f42818509083a 0x8e43a241778a16 0x155c36781ab113e) (w 0x17841ff86050a42 0x124c566847f07d2 0x88c39882f902ee 0xe3c0f581f9044a))) (q (q (w 0xcd444183cd061e 0x142408080ff197e 0x310c08484fd0a16 0x6a401a81b90a06) (w 0xb4028853b0046 0x182423f85e081ff 0x15943ec841a8203 0x178430681350882)) (q (w 0x8c27e850b11f2 0xf34617853b1886 0x8942818509116a 0x404195830f0446) (w 0x33ac57141779166 0x64e28584910aae 0x232c3858451029d 0x1a241ff851f0d8a)))) (q (q (q (w 0xddc44183e911f6 0x64c1bc8389071e 0x5dc2ea85eb0c0e 0x88c48a8ca50202) (w 0xc3c1e681eb044a 0x22cc1958731116a 0x13f428480ff185e 0x6e42818c430a6a)) (q (w 0x14ec01181a9006a 0xc3a07fc02d00a2 0x3b2c0bbc32b18d2 0xd428580ff02ea) (w 0x1fa207fc4550352 0x3263ee87c50192 0x32641ff8a5f0485 0x59440486c50a3e))) (q (q (w 0x1ce447d80c900fa 0x5e414987310d12 0x3fc00289db1106 0x42427e850b0a12) (w 0xd40dc85031886 0x14429d80230352 0x326433e4035805a 0x23444a386c5029e)) (q (w 0x3bc20f86551012 0x11242f28491073e 0x340f58b730c1a 0xabc4b4854d0aa2) (w 0x4040cb8aa90496 0x73c71d836b00da 0x14d428484150d12 0x6a413180350a16))))) (q (q (q (q (w 0x140c47d802d0a76 0x4643d5405189fa 0x326386817f17c2 0xedc67486fb11b1) (w 0x32475184cf1cc6 0x40639e873901ff 0x14419f87070e5e 0x142c01a85030a12)) (q (w 0x14e404640518352 0x234028873e811b 0xb40d484fd04c6 0x251c68e4051800a) (w 0x1fa410d81ef0caa 0x53e3ee87c50f4e 0x64e0f78d1d0e71 0x100408d839b06dd))) (q (q (w 0x3c6c71382190a3e 0x1ce4705877d02c2 0x1b8441986bf10ea 0x5860a781930dc6) (w 0x3b7c4e987d901fd 0x31a0c9c7690f42 0x3a8c03e80c90fb2 0x64c0b087770f92)) (q (w 0x4020b0c14f0ba2 0x1e9403e80c70fb2 0x53c0b087c30ee2 0x1f644b040c78a6a) (w 0x5fc527813d0642 0x111c08c8005099e 0x1cfc79e88410caa 0x1a2403e873d000a)))) (q (q (q (w 0x14e439c850309fa 0x14240288731018e 0x6a427e850b0a06 0x150a028c035005a) (w 0x1440e681018fb2 0x1460d484fd0a16 0x58627e850b0399 0x6a427e850b0202)) (q (w 0x13f428183fa8203 0x124c0ed873e8327 0x64c55485510922 0x6a4131808d0a76) (w 0xa9406c802d0bb6 0x23ec0288005006a 0x9f20c9c4fd0a06 0x16142cc87451932))) (q (q (w 0x2224362830503d6 0x87432a8809076a 0x13f447d850b0782 0x14246c08503119a) (w 0x31c27e873f0e6a 0x140c28481930e62 0xb40d484fd0a16 0x40401a8051051a)) (q (w 0x161406341938d12 0x19c12583c70e62 0x1641b282230462 0x1f640aa815908d2) (w 0x34c0808193067e 0x144152800b01ba 0x13f428585030a12 0xd401681a90046))))))))) (q (q (q (q (q (q (q (w 0xd045de4051800a 0x1460d4802300a2 0x19e5de822f141d 0x1db43e781810f61) (w 0x1a945c880f6818f 0x1d414280c10b1a 0x21240638c5305a2 0x1e9c08c81b481ef)) (q (w 0x4640f641018fba 0x21243cf87b50f76 0x1bec0f687fc8303 0x60407b81938fca) (w 0x2124063810118a6 0x1dcc34d83bc81ef 0x99c132884901ee 0x32943f140f784a2))) (q (q (w 0x1e943da871f1722 0x3c7c3d841958fc2 0x200c0f641978f42 0x3c7c3d541b597c2) (w 0x1b1c0cb8181036a 0x6060ca84cf0a3e 0x7cc0c081930f9d 0xcc58681008303)) (q (w 0x972019c72f0302 0x1a7c56d8ad905d2 0x114c37184d30d2a 0x1fac2b984070806) (w 0xedc1ff85cb1292 0x4063f7831b0fd2 0x92c0f586850605 0x46408080fd00da)))) (q (q (q (w 0x1fa43db83b70636 0x1f143f787950f4e 0x188418440fd8fba 0x239c32a88d11152) (w 0x23ec39b83c113a6 0x60614287788203 0x3cfc79e88850279 0x64e42481810e5e)) (q (w 0x6563908c5305a1 0x64c62980750779 0x161429c83b50e7e 0x245411580f7032a) (w 0x150c06381a904ce 0x4044c581828327 0x8c4125806d00b2 0x1cbc2c5822f17ba))) (q (q (w 0x656046853b0066 0x66c2a181a90326 0x1cbc07f873c8327 0x6d62a18535029e) (w 0x111c09e84cf02fd 0x1cd4519873d0232 0x6d20e3c73f038b 0x64c39881c70a72)) (q (w 0xb42818509018e 0x13f40288543006a 0xa9477341938a16 0x56c5dc80ed08d6) (w 0x754019822f0462 0x6a401185030a76 0x66c2a18035005a 0x142c604825109fa))))) (q (q (q (q (w 0xce02881930a12 0x14e439f81c504f9 0xd4281802d0066 0x1cc2019c4fd0a16) (w 0x64c1288033032a 0x140c28485430336 0xd401681a909fa 0x1b5a019c0510a16)) (q (w 0xe642ae88a90cd2 0x1abc363808303a6 0x1ce43278c1b16ae 0x178424985e508aa) (w 0x33c06981938922 0xa1422485410a12 0x64a0cac50309fa 0x6540ac80dd01ae))) (q (q (w 0x2ee405285cd050a 0x162c2a080230202 0x15442a68231045e 0x92c6408449192e) (w 0x25a401a805117ba 0x994284808d0a76 0x13f4019802d0352 0x1cf206bc5030a16)) (q (w 0x1a9404180c1076e 0x1734142873f0812 0x35c5dc80c7014a 0x1534640872f0202) (w 0x2f741188c970496 0x13f4285858b045e 0x25a402880350046 0x1424281808d0a76)))) (q (q (q (w 0xcc01681a904ca 0x340528bb881af 0x2f2c5d28cdf0442 0x17242e580610a9a) (w 0x99429d896903aa 0x1bec04180e2814b 0x1bf40cb40dd8f9e 0x38e36286c70e16)) (q (w 0x32643d081310f61 0x30439e84cf01c6 0x1cbc07e810181ba 0x142c06b80a50302) (w 0xd429a802309fa 0x6a4132808d00a2 0x1424281802d0066 0x1d0c202873c814b))) (q (q (w 0x38c64c40d78636 0x38e3d287ab099e 0x1ce407180d70e6d 0x1cbc07e87490e8a) (w 0x92c2a6822516e6 0x142c052806d049a 0xd4028853509fa 0x6a4132808d0a76)) (q (w 0xb428485030066 0x3cf40988c18811b 0x111c39c807d0e7a 0x40414a8284814b) (w 0x29429c873900fa 0x1cbc7a4873f0a6a 0x1424019808d0e62 0xd401681a90a06)))))) (q (q (q (q (q (w 0x142c27e80511e92 0x19a019c02301c2 0x9442b7408d8046 0x1cd43a4813104f6) (w 0x1cfc39c87370e7a 0x142c27e8f490a12 0x1cbc29d8503011a 0x232439840d78a16)) (q (w 0x4c4128806d0412 0x2db438440e184f6 0x2c5407085230fc6 0x378442340e18636) (w 0x1cc408c81bd01ee 0x11843da87b10f76 0xb9c43040e181c2 0x9245a081eb028e))) (q (q (w 0x14240de80f719be 0x3f627e850b0a06 0x51e65884991481 0x1cc4148804b03d2) (w 0x1f0c3da831b01fa 0x11bc0708ea3099e 0x142c28185090ba2 0x12e2a082cb09fa)) (q (w 0xea43d681470e2d 0x1e943d087ab01c6 0x14d428185090096 0x374400404b8a72) (w 0x3dc1268ca500da 0xd343988dbb037a 0x140c28485d10096 0x1504165850b09fa)))) (q (q (q (w 0x20dc071404b8a72 0xa1412a80c70812 0x12a063c2090182 0x142c27e872f1e92) (w 0x6f407b8e808097 0x46418d8731055a 0x1fbc3d387b7029e 0x14e4397804b0fba)) (q (w 0x14247a4808d01ae 0x142c29a84fd0a06 0x6a401a80510066 0x26546f34033805a) (w 0xd601981b11ca2 0xb401a85391855 0xd6019826b0c72 0x172c2e6857b0ca1))) (q (q (w 0x14624c87048097 0x283c028898d15ad 0x14e4519408d8bd2 0x23206bc50b005a) (w 0x2e7a046c0330046 0x3cf4084869517a2 0x1984098817f0d9e 0x305c1308075099e)) (q (w 0x302c79f8c15027a 0x14240468c19088e 0x212401685390a06 0xd406b84fd0a16) (w 0xb7c0f18eb2806b 0x6c40d18cf91026 0xd60168033006a 0x15ac04682371421))))) (q (q (q (q (w 0xcc13681a3005a 0x21b42c24035806a 0x171c76e882f0212 0x2b3413e8597038e) (w 0x183c30a8c090bae 0x142412881df04fe 0x14e427e850b0a06 0xcc028856b005a)) (q (w 0x3bc0a640d7811a 0x263c1d085d50922 0x2b2c2cb8acd06ee 0x28442e685c905ce) (w 0x68c5198c1901ae 0x3d24398802d0a72 0x15ac28584fd006a 0x35e046803300a2))) (q (q (w 0xcc06b80311429 0x306412a8c148063 0xf4367807081af 0x1cfc1678793099e) (w 0x28cc60c80d70e92 0x140c284827d1e92 0x9f2038c50b09fa 0x142c0388a3300fa)) (q (w 0x1cc40168539011a 0x2ae201ac031006a 0x32a2038c0ef0212 0x22aa06bc98f1926) (w 0x175c41382df090e 0x68c0168cf901ae 0x14e401880350066 0x31c1a64031805a)))) (q (q (q (w 0xd60a785d1083a 0x4c036814b1811 0xd241ad868d0e5e 0x18a431683df062e) (w 0x4e2a0803512da 0x1b446583f10e71 0x5241ad80b50d1a 0x11b418b834900ae)) (q (w 0x5bc31683ff086e 0xdc00989930b9a 0xde4242838f001a 0x79c0f2800f0aae) (w 0xa84099873105ce 0x25c417185d70bb6 0x140c284809105ca 0x72c0d185350046))) (q (q (w 0xc429d81b70596 0x13f40198f49005a 0x7a43e540138a16 0x27c439c40378ef2) (w 0x18b42c58317006e 0x53c00780350c52 0xb7c55d87310bae 0x158c0f181e719be)) (q (w 0x4c24789950aae 0x174416581b71e92 0x8c27e85030a12 0x150428580330a6a) (w 0x3e01680310a76 0x1e4c3cc80030f15 0x1cba009c78f0ece 0x4c39c87450776))))))) (q (q (q (q (q (q (w 0x150400784fd1e92 0x142c018802d0a76 0x1cdc2e885090a06 0x19c42428614806b) (w 0x1cc464e80378ace 0xc429d8033006a 0x326c27a4035805a 0x59419288091cca)) (q (w 0x23ec70b87370212 0xb9c28185090d12 0x13f47a4856711ae 0xdc48e806d0a16) (w 0x263c2eb80350366 0xc429d8671090a 0x2bda05ac02d0066 0x1a3434a88cb07e2))) (q (q (w 0x1ef42028866818f 0xd6c3da87b10f76 0xc5c1f483ff018e 0x8c05a843f00c6) (w 0xb9c1bc82fb0a6a 0x3d24028838906ee 0x140c01f806d09fa 0x17940d188d70b56)) (q (w 0x19c4242898f0bae 0x14240ef8cdf012e 0x142c01a8037123a 0xcc0d985671aa6) (w 0xfe01680310a76 0x35f468e8b7107e5 0xfc3ee87c50fd2 0x313448e81eb00da)))) (q (q (q (w 0x6cc338803706f2 0x14d427e85030a12 0xb4018853b0066 0xf43564035806a) (w 0x9541dd87931b1e 0x1cdc28484090d12 0x142c27e8f490e7e 0x1cc401887450a06)) (q (w 0x142439c800f006a 0xfe26787ce801f 0x1cc400785090185 0x175c470400f806a) (w 0x155c2428e7a806b 0x158c4c981df03ae 0x2cbc1a188f4812f 0x8c02884bd15ea))) (q (q (w 0xb429d8033001e 0x14ec00780970062 0x3e0198031005a 0xc600784110065) (w 0x68c29d8ce51789 0x17a46ba405184d2 0xb4046853b0ace 0x1cf2046c00f0066)) (q (w 0x75c1b383171536 0x124c24285e50aae 0x159c5bb82f70c1e 0x13f4398814f0e92) (w 0x14d428485030a16 0xb401980510a76 0x582028c08d001e 0x3c02885430a26))))) (q (q (q (q (w 0x14627e80330a16 0x159c17b80350c1d 0x61c3ac832d1a72 0x1f143f487eb0fde) (w 0x14ec0d185350fba 0x10432587e4806b 0xc5c19688fb153a 0x155c39888e100aa)) (q (w 0x121401b85e50bae 0x2ddc17b860f0926 0xd429d81a30ace 0x3c018808d00a2) (w 0x140c27e802d0066 0xc6285872f0a12 0x14e400780051855 0x2d32007c02d0062))) (q (q (w 0x3c0118bab0a36 0x8c4a18748805b 0x17c43a44031801e 0x3a018c00f0062) (w 0x36fc39840338bda 0xa04138813d1e7a 0x16f43e540359ba6 0x63c06483531d3e)) (q (w 0xd42b88d65010e 0x1b3c364883311ee 0x124c0d284cf1c4e 0x2c9c61f855b093a) (w 0xd9c128836902ea 0xbd46f1847f173a 0x13f422a80310066 0xd6344800f0a12)))) (q (q (q (w 0x1f8c3f0858d16ad 0x1f0c79f8dd31aca 0x30fc2ad8493006a 0x11fc5ce836902ea) (w 0xc401982f51bc6 0x3c284850308aa 0x3c2248b508063 0xf040af873c8067)) (q (w 0x1a3440486b7083e 0xb9c15f835b1dee 0x178421d847f0c22 0x1a24018850b02f2) (w 0x23ec00785ed0066 0xd627e8503005a 0x111c79f80cd1e79 0x11fc28e8d650d8e))) (q (q (w 0xadc30880870926 0x5e422a80350532 0x17b434480310a16 0x140c01688fb001e) (w 0xa6477b403589fa 0x140c01a83171e62 0x17b4019802d0a16 0xb60188737001e)) (q (w 0x1562019c5f11969 0x14e46b280358916 0xd601a85dc806f 0x404020cdd30301) (w 0xaf401b80350a6a 0xc4052807d056e 0xb4019829908aa 0x142c27e8023001e)))))) (q (q (q (q (q (w 0x40a01ac5090a06 0x16bc2e587370776 0x2ac03180ad0026 0x5540ac8c8f0336) (w 0x70c0038e89041a 0x1f40528541006a 0x140c28485d1046a 0x11540d381a509fa)) (q (w 0xb4019850b0062 0xae415d82990046 0x10ec10a4013801e 0x1cf406084cf0bba) (w 0x40406e84090a6a 0xfa449140358082 0x331413980b30b56 0x15c0ad8159155e))) (q (q (w 0x69c281850901fe 0x8c016803308aa 0xae415b82bb0532 0x1cc400782bd0536) (w 0x24a201bc50b0026 0x1cf401b800d037e 0x140c284803500da 0xb4019845509fa)) (q (w 0xa6c15b82990046 0xc4009873103ea 0x4e00782bd0a16 0x389c79e8f1f0d8d) (w 0x184424987491832 0xc422a801319b6 0xaf4011802d0066 0x4e00782b70532)))) (q (q (q (w 0x9f201ac13702a9 0xa6c01a81750026 0x3c14c82bb0572 0x140c2858023005a) (w 0x1f0a009c50b0e5e 0x24143fc4037807e 0x1eec29d879904a2 0x1b141038b871932)) (q (w 0x1f436086b70e62 0x97c25886ed00da 0x1cf439c853503d6 0xfe593843b1782) (w 0x2384204847914f5 0x111c300853911aa 0x397c2ad879d0f7e 0xc3c0d3803f006e))) (q (q (w 0xb9c5e083110212 0x11fc2f6860d0c22 0xcc41888b271106 0x8c01980130e5e) (w 0x3c22a8031005a 0xde28485030a16 0x28a01fc2730095 0x24b42568f3d076e)) (q (w 0x3cf47a787ac8083 0x1467a787448097 0x14ec09e803f1829 0x12c705873100a2) (w 0x147c64c83ff0816 0x1b0435b88330d8a 0x10ec23f87390082 0x4c39785df0bc2))))) (q (q (q (q (w 0x1424285800f08aa 0x336c00785ed006e 0x4c6138cda8027 0x3c016803308aa) (w 0x142c0188f490046 0x11fc574401389fa 0x4c50c8013001e 0x2f742c4400f801e)) (q (w 0x2a0429940138b02 0xb64ac86148047 0xc62ce88fd18cd 0xde29c89f90025) (w 0xfe2f68a01022d 0x2fdc2f040418026 0x12e0d485f11756 0x1c02028ca950e8d))) (q (q (w 0x6b202ac74b0632 0x1e42031c2571812 0x21e2ce88b119f2 0x2f405f808100d5) (w 0xcf40d4897303ca 0x36c413780f11146 0x20627384e309d6 0x1d3438a8d270f31)) (q (w 0x138c661408d8f36 0x8ac085409789ce 0x319c3a340a3844e 0x28e0518b62814b) (w 0xa64779811f061d 0xc742c240ab8666 0xa341da877b03d6 0x10ec21e8f1b0606)))) (w 0x43c18c80550966 0x1d2c3b4876b1706 0x15635b86810992 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,18943669410329915909079727572120764447),(2,1581239),(7,1990871),(8,8966158076143616753831),(9,1058470170803470504),(10,62871522110316105037914252),(17,4787230566592869173743951543910560),(22,127558449987768),(24,1139544312159748269),(25,1139544311152943261),(26,4462669911486872350414054800654482),(27,8966176092743364329652),(28,8892389106551109378221),(29,96720965439678948256972832),(30,130868618266211813188427790),(31,133606435209397),(32,1094503917235552424),(33,71032435610612243782393997),(36,8043618172539877081231),(37,626471110239488793536271581352),(40,824257149643587698),(42,562188511471679651344482416693292902834206),(44,927828394523099279),(46,102816686727334),(47,104576031409769848825667615),(49,280418925516716834490079512580680231280657),(50,64080669308868518940377231),(51,139104530170029),(56,1094477526069370903),(59,74055672609449090823299222),(60,571996610354788220889556443309),(61,15089792469102649106447),(64,76472860120860096864714897),(65,9298212975317508284491),(67,76473524275727437882130646),(70,4868357715826667284900997350473759),(71,1499200),(72,100617193595030),(74,134156727894237),(75,1139538814333362397),(76,927837191354318991),(77,117659959279767),(79,8633913992245639692430),(81,139103321858221),(82,139104060145778),(85,626471413319597515073155195061),(98,747788326878469900157426458666),(101,8965964399368870363290),(114,12987588745134581940303),(117,12987642854850899345440),(121,1085494518152102064),(125,569510452340436130371662635030),(131,626470808782878213465190285513),(136,1751932692720738310),(137,1053962173599563979),(138,7464550728467797665528642026471471),(139,1099011915513610422),(156,105563720744993),(159,58034269075629479643316253),(160,1094501715594895529),(161,131955220553809),(162,9298239982621621100591),(181,842273747780231325),(182,968374537346662551),(187,7121285484550198501536),(189,3579078221848289452046),(191,3579082724898160984081),(193,56826155070416369027793036),(196,9039954045344058589358),(197,76473524226181793593098409),(198,911200040096166707217247633455),(206,18943669410322057190275958781503733807),(207,73148867591322213893497014),(208,9335147007963584495793),(214,255041945181199821217651351566),(215,37781108803955435071840278),(220,1139531664554606765),(228,129207784546445),(232,8782877627634299040958023794376726),(240,15680241426590918516753),(248,1085494516474347688),(251,8892389116449197031599),(267,1139543210836074669),(268,264948790484262719457119920175),(289,41875550224951558840868848560834469920),(301,71335294308877396354613386),(318,1761358),(323,1080969475564880016),(324,1094478076094898315),(327,623994324019996184319509258410),(328,309519165923789298674753200160),(341,15200409883151800991773),(345,1094507216106168493),(346,12322933991431280402446),(358,8634058098081557733406),(361,4746311655727807407251948566659086),(365,132506655056023),(376,71032730812578761813745834),(382,1085463728604979342),(384,66497856833785376934101137),(388,7018337715373481954060030612308060),(401,1094477526070321287),(413,11806997106822568337440),(419,5111711971772808855189187672096916),(422,2810212435535938036314063761064562042285187104),(423,102816619503751),(424,842273747713228935),(428,11806425149670160793647),(432,1139538814333329627),(447,8486466149785069477952),(462,1085496717980688557),(470,53198934889708114599313542),(480,86446239720617418101612558),(481,37782879876059936313393181),(482,139104597278893),(484,9335110960471713652909),(488,1040432681274704047),(489,71032730812567764683939986),(492,129207784546474),(497,9335147004115092668603),(507,119860794843279),(519,6494033124651959435403),(523,708167596529302768272017711126),(527,86446239720617418101612566),(531,132506252378321),(538,601709892007974833099011104906),(540,6457139636504540332166),(552,12322785372643577421855),(554,1761376),(555,19647258389713345988214801),(557,121510397894811),(577,119861331779735),(599,123709890822301),(609,1094498968627798197),(621,128658498674857),(623,139103053766856),(624,139100906021032),(635,1884247),(649,106114214764689),(673,123155906691105),(675,1139544860908806312),(676,3772919407976569945140582282412046),(695,8670762443290964123663),(711,8855491084563197567006),(712,5821276887632230846348690110758926),(713,27808651518889292021841934),(735,1067481219825541326),(743,132505648160937),(761,111230473644551594096205871),(792,9335151509361906786461),(793,213856219643910),(794,100615985488010),(798,1824007880823758854),(799,73450914551752541345202310),(807,12987016787981637378080),(813,6936818043813035835546),(825,3449175),(831,1094503917571219657),(836,1761310),(842,3547457),(843,109413756493959),(852,3481935),(853,3514703),(859,3383643),(860,27506087995559712257204238),(865,73450582451812419820159144),(870,134154915651755),(884,8966203114341128306856),(889,118760209195168),(891,8966176093294126833865),(892,117660630564928),(893,9298140900131283918875),(894,109412398870107956041179215),(901,3383659),(905,1080969473349263407),(916,126458468679770),(946,1085470876840091821),(962,1491031),(964,1080959577744744497),(968,15436791990),(1004,106114483200145),(1014,1843278),(1023,842272097640358027),(1026,12322934001327489499206),(1028,3383583),(1029,2629919),(1034,134155519590561),(1035,19647110820264355939139598),(1037,1094503917638443206),(1038,3383599),(1039,12986944725439260139551),(1048,3481963),(1049,3547423),(1050,1058448728514674830),(1052,11806425149669892284448),(1056,10551947470165694996494),(1061,1094477525801844870),(1062,11806479192865622130736),(1063,13423141001),(1066,1062978716488294539),(1070,139104596893867),(1071,79169199546399),(1073,139104530088114),(1080,134156593594569),(1082,3514721),(1083,2892097),(1084,1445708812874547232),(1086,264946674421302480245042307086),(1089,102814874558598),(1091,27808651491857247890653210),(1095,87421711769734),(1096,76169447916704787734986908),(1097,139103322218696),(1098,9298240007366338158752),(1099,1040432131049119914),(1102,117659959279646),(1103,3547439),(1104,869290946961080477),(1106,138552827887740),(1108,3416445),(1111,213310893555784),(1112,139104530137272),(1115,73450877460084016800678022),(1116,1062978718233223343),(1118,102816619585650),(1122,1094504467595583658),(1125,3383631),(1126,981870484633411611),(1127,833264349233897640),(1128,3416411),(1131,139104530268376),(1136,8633923006042299809964),(1137,1044962120432017583),(1138,1040432130981970062),(1144,1094503917571096749),(1147,3481969),(1150,129206173802669),(1151,1135039063399211180),(1153,34155991687204313848209440),(1155,6494024117452704669832),(1156,3023211),(1157,9298244509318241452204),(1159,8966176092743968186543),(1161,102816753819802),(1162,98967926169768),(1166,6899915548466227757198),(1168,9335146996964307304605),(1172,8633913992245169733770),(1173,8560329705974331482318),(1176,102261762416683),(1177,132505379938511),(1179,129207784136843),(1183,103915594293390),(1186,109411771653779054783848495),(1189,1044953873692147880),(1192,13577366650333239574576),(1195,7084401006900703273116),(1196,15101272268),(1197,309512515282083774287235506190),(1198,8782736492798451267549151449448495),(1199,71333707672649395509747776),(1202,1040432681273663534),(1203,1099010265910542536),(1204,1040428282691068039),(1205,1058442130840871051),(1207,106115020226720),(1208,1094477526070509718),(1209,123709286916241),(1210,1094477526070542490),(1212,8006805749185482211462),(1213,96722588789153246367678496),(1215,66498779342142890883367052),(1216,977398780709625990),(1218,1099011914909311159),(1220,133605831188693),(1223,16376332457),(1228,1094498968359362743),(1231,127007620407462),(1233,11806479192865420607517),(1234,118759538204838),(1236,69823768081461586374811817),(1239,132506654998704),(1242,3732416480631746550397719739105311),(1243,8523206506205483950226),(1246,139102717927605),(1247,1139543212379799765),(1250,86871888756769),(1253,1589814654229102662),(1259,73450877460084016599351430),(1260,8670987639222433071242),(1263,596756919013758955509357445152),(1264,14508844018487257410486286),(1265,9335147005214604402909),(1266,76171292834334579537576138),(1268,837765199746654355),(1270,4612122915974116999197),(1275,116010826260627),(1276,127008761381033),(1277,8707921672962785788108),(1280,133605830877365),(1282,73450914556265487358607560),(1283,8560329705974331457736),(1284,1040455772629557383),(1286,134156593717464),(1287,139104530301148),(1289,14508844018487257410486289),(1291,1080992019110232231),(1292,133604757135541),(1293,544757696995555425099690688652),(1302,132506990731472),(1304,101167352135815),(1307,133605831123122),(1309,23879015370781403396653070),(1310,9298244509318174744777),(1311,27808651527885493341773846),(1312,1094507216106094805),(1314,309519165813032273038830600224),(1318,9003105606939157643476),(1319,1032515441575152628765896966170),(1320,4543789646381054068602652398338188),(1321,113257281757265),(1324,8597223194669492920498),(1325,9003051564291103056050),(1327,132506654998701),(1328,981871590654828571),(1329,1094507216106168533),(1330,1085495618804547756),(1333,1139544860908806301),(1335,1878069771875745852),(1336,1085473625619144864),(1337,13577366650333239771216),(1338,103916265373864),(1340,9335133493865228107976),(1341,34155991687204313848217632),(1343,66498742345067554189582476),(1345,1072111387911702669827462397966),(1348,139103053611165),(1349,14020088509751939129436),(1351,127008761372873),(1353,1094504467595583690),(1359,134702188298408),(1360,1013416031379890333),(1361,127008761258150),(1362,819750801304248454),(1365,29319845686869884500394006),(1366,1139543212648243401),(1370,1139539910891774106),(1372,1094477526070411414),(1373,1094477526137757862),(1377,8560329705972183711912),(1378,8929061901822569136274),(1381,132505379938449),(1382,14564384972),(1384,9298249016766092779736),(1388,11806479192865622130720),(1389,11806479192865622065184),(1390,139103791669429),(1391,1139539913106481325),(1392,139102986395829),(1396,133605159788725),(1397,842273747780214938),(1399,1139539913106366621),(1400,127557845835945),(1401,127008090022057),(1410,101717107900584),(1412,70125593671962976815866022),(1417,1139544312226996424),(1418,596756919013758955509357436960),(1421,1085496717980573866),(1422,67707852749232456777400464),(1423,123159866687693),(1425,1094478076094898330),(1427,133604757168309),(1428,53199119357155448965939336),(1430,1139544862318100653),(1436,1058462474557808840),(1437,134156593668265),(1439,1139544860908789941),(1442,133605831123154),(1444,1139544861915750584),(1445,1094477525197996179),(1446,139102986633397),(1447,139104060375221),(1449,7674696810111240904840),(1450,34155991763778153507848224),(1452,1044962121035997319),(1454,134155922235561),(1457,1843286),(1459,995415378242396298),(1460,139102717935797),(1461,139102986404021),(1462,130874743193266520553127968),(1463,720663361888641039),(1468,8965959894120512315530),(1474,8523413694330344759475),(1479,1094503917571096746),(1484,1139531665427095725),(1489,1094503917571219669),(1490,72846377854976078946623630),(1496,29319845736440270149992480),(1497,8670987648019868237962),(1499,1884275),(1500,8117414157133615882380),(1502,139104530170044),(1503,119861130215514),(1508,1753203),(1510,544755278406032920444406988938),(1511,10551947455322220896270),(1514,1135030266232520905),(1517,8966135548799832473746),(1518,130304208887976),(1519,1040432681274695830),(1521,8523413684433464967302),(1523,67707557569739948162424879),(1524,1040450824424702118),(1525,128657223237738),(1527,747788327911460538984306098190),(1530,127008760782983),(1533,117659959222411),(1534,8523224525001234464906),(1538,1139534414541709485),(1540,927828394320977935),(1543,12322888959833724805134),(1544,4665484109443757495728421985124487),(1550,1753143),(1551,1753270),(1553,1753191),(1554,1884374),(1560,131956832125040),(1565,846779546095444141),(1569,102816283992218),(1570,8523413693231168536710),(1571,1094503917571063974),(1572,1094503917638443174),(1573,963883583378350223),(1574,101716571013289),(1575,995415378779332754),(1576,6862977020473640075402),(1578,126458199769116),(1579,1085495068646342832),(1582,12322906976431257542726),(1583,12322906976431257542670),(1587,139104530301116),(1589,435806883542358030672054009992),(1590,9335151511563211866284),(1592,1135028616763613340),(1597,604188189569231917139658973359),(1598,123709286932626),(1601,96768768532615),(1605,71633024244755130426712096),(1606,1139540462124204220),(1607,73450914551754740368490634),(1611,130303873360038),(1612,12987016787981905813536),(1615,1085466478122467473),(1618,132506990731440),(1621,1139544862318485692),(1622,39881586497184346132241155702384754702),(1623,12765628834750780792858),(1624,132505379643537),(1625,138554573168781),(1627,981904029940023442),(1630,65894353330339971014918343),(1632,127555631227030),(1637,1843230),(1640,1080981022584717456),(1651,6936818041062713122950),(1654,15637733513),(1655,13758685321),(1656,981899631557959818),(1659,101167351849095),(1660,12416639148),(1663,13356005721448725102634),(1666,1080992019110371496),(1670,134702255218834),(1671,6789226074074862731402),(1674,279798327561780294207553093649),(1675,1094475876803190950),(1678,13355924648408021327914),(1679,8043492070650799120522),(1680,1139537711801491625),(1681,842259452384067718),(1685,8892389116999019921579),(1686,1139543211641364653),(1694,1058449279075877039),(1698,1094478076094898346),(1700,1094477526137757831),(1701,6899911046515666509959),(1702,111225787599529898595065903),(1703,4746598883509989897574609851596936),(1706,14027399352),(1713,9298240006267967250602),(1716,69823804974949733793865862),(1720,1135040162575089844),(1724,139104530268344),(1729,5132043911673487238910389431894200),(1730,16242229462),(1731,544755279439118145865691332752),(1732,1491059),(1733,711654509138894875),(1735,827014676003959742973000204302),(1737,117660295028915),(1738,1053939631262097546),(1741,85770296369245),(1742,8966176069101918019757),(1743,11806425149670160719904),(1754,1099011913835569335),(1755,1085463728873529489),(1762,98967926202513),(1763,1837537373954220104),(1764,6863017558368784269427),(1768,70729798237268071574225031),(1769,134156593717432),(1771,76171219020335037667475627),(1774,8966135553199758000274),(1775,1094507216106168529),(1781,869289297358094493),(1783,1855518784631537712),(1785,1139544312159985846),(1786,9003105606937009897652),(1788,1085495068646301872),(1792,129206173704365),(1793,9003020031948765069496),(1796,103916131229862),(1800,76171182140359338062487722),(1805,130304678666394),(1811,12987070831177367224352),(1812,1094503916228755635),(1814,132506654843053),(1815,1058458625931436205),(1816,932341341542989959),(1818,869297544769151130),(1826,1099001469213524152),(1830,117659959279639),(1832,824254950418817166),(1834,9335147000265929572564),(1835,1139544310884499628),(1842,9298239962829606625341),(1845,279803768724178326555694850080),(1850,29319845736439718850330655),(1852,8633724794875492786192),(1853,132506655064248),(1857,76472675437228434505547921),(1858,981871590655615111),(1860,981886983952621703),(1861,139101979648157),(1863,37782510941182860168790047),(1864,1139544312159510685),(1866,601709892007956818701038461062),(1875,8707921672960839467182),(1876,9003105606937009922230),(1890,5801348568476083368658189708288032),(1895,133605830926517),(1898,8855491099955487432747),(1899,41875550224941885146564326238527291406),(1900,100949475383920686996774982),(1904,73450582451812418142527634),(1909,869297544769151136),(1910,5111773884190569820362239156502682),(1914,869297544030847121),(1918,86867928686625),(1921,1982551),(1922,1982678),(1924,4543804502870635771214118203326608),(1925,86871888371745),(1927,102262970523709),(1928,9335142493365619548306),(1931,133605830647955),(1932,123154966519841),(1944,1135009371148263485),(1945,1661864000654606384),(1946,309512818472836928721450778650),(1949,1053963823470985419),(1956,123158188507169)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2049255 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3c48984e10cb5 0x77c084810d1b16 0x1da402a82aa815b 0x1d3a02ac74b0ed6) (w 0x1e9405ac10d1b16 0x28c1b540c1919a 0x20439840a38682 0x5a44e2873900fa)) (q (w 0x12c4360883302c6 0x1cbc0028e4d0992 0x13fc27e84eb0a52 0x10f43a340818a02) (w 0x13f439d80810187 0x1cbc19e8369015a 0x1404275852912de 0x178421d8080818f))) (q (q (w 0x13ac39780ad018e 0xb0c15b896f0a02 0x1cf4294833d06d2 0x1bcc0d4408189f6) (w 0x14a429280a30102 0x234406184b08103 0x1cec05a841f0caa 0x20409c84c909fa)) (q (w 0x28e27d84eb0a02 0x8ca056cf0316c5 0x2ad410083c90086 0xcdc27d84ff0b3a) (w 0x138c72a80ac8087 0x235a05ac4fd09f6 0x149405a853b0aca 0x6a402180b59126)))) (q (q (q (w 0x25c29d4043815a 0x149427188d71caa 0x30e27d84fd015a 0x1c4c4048def06fd) (w 0x15bc39883c11476 0x1343f68855081e 0x255c10b83b516ce 0x20409c831711fa)) (q (w 0x13ac66580430182 0x167401185390a02 0x149c27d84fd0352 0x2b427f85290a4a) (w 0x30c2ce8c670186 0x22c2011c0ad0352 0x2b4292802305ce 0x10e2f4898e8047))) (q (q (w 0x8e29280ad0046 0x13ec78185f10155 0x13627e873b0046 0x32ac2f881071125) (w 0x8c29384fb09fe 0x1360118333009a 0x17c414c8c7b11c1 0x13f4199804d015a)) (q (w 0x1dc2026c023034e 0x21c5a7405580aa 0x149427e80b513c6 0x180c3c940878046) (w 0x393417380550146 0x13ec27f89bd16d2 0x140404081390a4a 0x13439d802309d6))))) (q (q (q (q (w 0x3822011c08709fa 0x34840d48ecf0022 0x1ccc5de806709ee 0x8c781873b0c06) (w 0x10a026c4fd0e76 0x1460f405592b2 0x6dc03b82e28103 0x283c2cd805480ef)) (q (w 0x312c2ab40878046 0x2fc29d81e303ae 0xf7c1f38a4d016e 0x3452051c37106ea) (w 0x238c39840ab82fa 0x1e340be8714816b 0x2b8472b80ac817f 0x2efa061c023009a))) (q (q (w 0x31e44e8603011a 0x3c0c02a80870146 0x2cec535873b0fda 0x182417981e50c52) (w 0x8c27d84fd09fe 0x1562968501009a 0x35e45a483e30a75 0x13ec27e85e91caa)) (q (w 0x13f424f8f05009a 0x6dc02e405580aa 0x6a402a80c2810f 0x156026802315c2) (w 0xbc05b852d0765 0x3ccc2dc402f8852 0x1a3440e80c48147 0xb9c0f3835b005e)))) (q (q (q (w 0xbc2017c50109fe 0x152061c30f0bae 0x326011804d1732 0x34b46028bbd033d) (w 0x8c19b862f15be 0x3612066c04d00aa 0x32429f8959170a 0x6e460280cd053e)) (q (w 0x8c026805515be 0x2dc143402389fa 0x88c6a2404d8452 0xb0c59f4055845a) (w 0x32941ef89ae8193 0x22c40218a74819b 0x5f422b4043977a 0x1cfc0c2873681af))) (q (q (w 0x19c02140dd8e5a 0x22c44ac8e448087 0x103403140e18bd2 0x1c643de87b90f1a) (w 0x2efc3018d8e80c7 0x232c11d81eb0b0a 0x38e37886e7113e 0x1cda05fc0bf0ecd)) (q (w 0x19fc1bb40f190be 0x391478840f79746 0x3d2207ec05d05be 0xf207fc0050a1a) (w 0x353a039c25300e6 0x3c439741019b2a 0x14ec7708d8481e3 0xcd40ad41038012)))))) (q (q (q (q (q (w 0x112c22d845f1a3e 0xa7c02a89711886 0x181c29f8cf91b6a 0x7045ac8a0900ba) (w 0x24002819b0206 0x13fc2868505000e 0xe346238f048207 0x4d2083c1030382)) (q (w 0x6a46ce8c43066a 0x36146a4829f05da 0x41c0048007069e 0x40e282850d0206) (w 0x3612083cd491b09 0x13fc07f410b853e 0x14ec6ee8d84821f 0x4d419a830f0402))) (q (q (w 0x1c004850d1886 0xbb40d4810b0a0a 0x632083c34f020e 0x80442e810107fe) (w 0x74419a86f1061e 0x5c62181091a3e 0x1417280ef01f2 0xb9c6c98731000e)) (q (w 0x156c2af860719f2 0x41c0e08b5900ba 0x40c0448505021e 0x1741768dc4820f) (w 0x22408381bb049a 0x31440d441038206 0x24c0dd80070206 0x78c5ac8c24820f)))) (q (q (q (w 0x24c0dd824d020e 0xb7c15e860e820f 0x42e0dd810705da 0x2be05980af02a1) (w 0x15fc4d28a091a09 0x1414580af07fa 0x694049824d1c62 0xb7c15d86971c12)) (q (w 0x3c22059c1bb05da 0x1405982fd1c8a 0xaec15e8e0918a2 0x24a42828e8905be) (w 0xbb468780930376 0x40c0038009020e 0x1cd40d7872e8127 0x42c04987490e5a))) (q (q (w 0x3bc0048d0f01fe 0xbb416f828d05c6 0x1c0dd8103020e 0xb7c14b82bd01fa) (w 0x6ec004810705da 0x184423583768127 0x40c39a40b39aaa 0x41e2af8b5881fb)) (q (w 0xf2c2eb83751c05 0xffc1fe85051462 0x1594623855b16aa 0x7041c68b591412) (w 0x1cc4003808f04aa 0x1d12085c5110126 0xb9c4ad410f820e 0x124c085810e823f))))) (q (q (q (q (w 0x33dc28484ff01fe 0x1fba085cb590c16 0x1e9c3f58be7148a 0xf2c1fe83ff0216) (w 0x128c3988d8306ea 0x13fc6e88cf701fe 0x2d642ad85650c16 0x1414284808f0206)) (q (w 0x7046238007020e 0x3ac3f7410b871a 0x1a5443a80fd15b6 0x9542dd86f10dde) (w 0x1cc40478b590ab6 0x14240028f490126 0x2ff445887450a0a 0x41c0858009000e))) (q (q (w 0x3f41738a7a81fb 0x95407f8b590ab6 0x14240498731011e 0xb7c2eb861081fb) (w 0x42e0858a090382 0xf2c1eb80670be5 0x704623855b07fa 0x23dc67c8b59071a)) (q (w 0x42c17388390d22 0x1c04780fd07fe 0x142407f80930e62 0x3b1207ec1070a0a) (w 0x1b4044823b1262 0x1a34404881d01fa 0x143408582e71072 0x311c047810304aa)))) (q (q (q (w 0x24c398838d0382 0x1d14282850901fe 0x1cec78184ff020e 0x2262848c250a12) (w 0x3612049c31b0339 0x15243bb40fd8bd6 0x40e12a8b5481ff 0x377406f80db1571)) (q (w 0x160a06dc29f1332 0x3c3a341079c22 0x2004130872a8217 0x233a087cad906be) (w 0x4c668782e50122 0x4c2099c2971bb9 0x1bc08841318482 0x34f2037c16702c6))) (q (q (w 0x44610381071ac6 0x24aa09ac2571425 0x375a09bca5f0abe 0x1d44ad413d8abe) (w 0x26bc6fc892a80eb 0x17ac4b941478abe 0x33fc4848a728293 0x53646287468297)) (q (w 0x25e021809711ad 0x27ea0a7c58b1289 0x281a0afc5bf174a 0x339a0afc15f1a56) (w 0x5cc0af82110662 0x6cc00681a90242 0x1434285850712d2 0x213c4838b29084a))))))) (q (q (q (q (q (q (w 0x9cc04582fd0856 0x5d406e84f71b6e 0x3bf4285873b06aa 0x2f20afcf190e7e) (w 0xbf40af85cd19da 0x3c64045817504e6 0x1e120afc73f1dfa 0x4840b9816181ea)) (q (w 0x6402b816f801a 0x37412680bd0176 0x142c39d835502ea 0x1cfc77e8f190116) (w 0x54c1a28bd48177 0x39e09080e702a2 0x5cc5fd88e509ed 0x213c073800d0246))) (q (q (w 0x1cec28380a70032 0x9ac0d4808b0a16 0x37200cc24104ca 0x1cec0ba835502de) (w 0x1cfc77e808b0a16 0x6fc3c840a79e32 0x15c05380e78376 0x5d406e8019016e)) (q (w 0x3c64045850b06aa 0x6605d873f1dfa 0x1cec0b881310f09 0x6412780bb0a16) (w 0x1cfc77e8f190116 0x1e12053c009000e 0x1c05381730c6a 0x22c285873b02ea)))) (q (q (q (w 0x29e39f8efd1e32 0x307a05bcc470e8d 0x1cfc77e81218a16 0x38240228a508247) (w 0x5cc091863501ea 0x6412780a7111e 0x2ec132826b0352 0x142c0ba835501ba)) (q (w 0x1cfc77e8f190116 0xf7463684f08033 0x2bc0ab80e9058e 0x15c283896b1c12) (w 0x29c0de84f6814f 0x15c72883ad0352 0xd5406e800d020a 0x640af850b0e76))) (q (q (w 0x3c6404581750872 0x29e39f8efd02e2 0x29c28581610e75 0x5ca053c73f1dfa) (w 0x3740ba80a7111e 0x3bf478c808b06aa 0xf7c54940a78e7e 0x17f421783910e8e)) (q (w 0x4c401487330742 0x93c12689290162 0x33c4004808b0a16 0x39c2868507000e) (w 0x5d406e8173024a 0x3c64045850b06aa 0x6439f8efd02be 0x3e43c24019814e))))) (q (q (q (q (w 0x1cec05380190117 0x6639f8efd0a16 0x3bf4285808b0e75 0x142c60e408b8e7e) (w 0x1b8a053c73f1dfa 0x7bc12a857912ba 0x14d43a18745076e 0x155c2ac8c470abe)) (q (w 0x1ccc56285ff0e82 0x142c39d873d014e 0x64398850d0e72 0x5cc09287350012) (w 0x3c6404281750116 0x3bf4283835501ba 0x24c3a440a78e7e 0x89c64781a10e86))) (q (q (w 0x2ca41288279043e 0xb9417382f300a2 0x17ec301873305c6 0x141c28687411e06) (w 0x5d477e850b0e76 0x1cec053801b0bfe 0x1c00c87310a16 0x22c0b981250e6a)) (q (w 0x37478c808502ea 0x6e39f8efd06aa 0x308c3a081c10f09 0x3bf4285873b0036) (w 0x323c3a1401b8e7e 0x103a028c1eb03de 0x7ac028806d1ac6 0xc6c52988870b26)))) (q (q (q (w 0x4dc3a48745099e 0x1cd40d483b51d22 0x3a5406d8a010082 0x5d478c80dd0a72) (w 0x1cc428687390e7a 0x180c3998f030032 0x1cec1aa85070036 0x14639f8efd0a16)) (q (w 0x18aa042c4cf1e69 0x1af418b8831029e 0x7bc1db8caf110e 0x132403389208117) (w 0x1d242f48d210116 0x37439a81ef010a 0x1ccc78180190e62 0xedc285873b0c06))) (q (q (w 0x143439c80510e86 0x1cfc77e85070e7a 0x1ffc4eb408586aa 0x214092814102d6) (w 0x3c0c301873300a2 0x64285873b01ba 0xd5439f8efd0036 0x21662181a880a3)) (q (w 0x1e140b5829f0282 0x3c0c084850b0e76 0x3bf4285873b01ba 0x1d0402883550e7e) (w 0x132c26688ae8117 0x1061da80408127 0x1adc362855f01c9 0x2f8c6b48041095a)))))) (q (q (q (q (q (w 0x8643a185391036 0x11dc1bc87310e72 0x18cc36985370126 0x1cec1bd83810c7a) (w 0x47408d87410e72 0x272c28c40418ba2 0x297c64f89ae8127 0x1d1430187331432)) (q (w 0x12a404983ff14a6 0x141c39e843b0956 0x143439c850b0e76 0x2dbc23e40939dfa) (w 0x1aec354867307e6 0x2fea053c4ad0d7a 0x1fc6ee817305ba 0x18fc29c89d90016))) (q (q (w 0x1ce41da83b70e86 0x6a4690873280ff 0x1d2474180330c06 0x24c05384c9099e) (w 0x1fc39c873b0082 0x1cf43a081091e0a 0x3bf4283850b0a1a 0x11c4256403382ea)) (q (w 0xfb2020c6a711a2 0x145c28a804108e6 0x1cd4782807f0066 0x1d0402881090116) (w 0x1cf40ba8f1901ba 0x143439c850b0e76 0x3bf4283801b0032 0x1cec2ff83550e7e)))) (q (q (q (w 0x6639f8efd0a16 0x6e28987d91bd5 0x1dc43f181350e3d 0xa6014800c8067) (w 0x180c5f581ef0f15 0x178c3a340518e76 0x22e3558c0e80ff 0x15c2049c5391ac5)) (q (w 0x218c3a340a78a72 0x2c65668b68815f 0x1ba205dcb4b0e8d 0x23c3c640dd94be) (w 0x39e04786f881cb 0x1f0c3a9813f0f81 0x4fc39d40e98f9e 0x24541768d1681eb))) (q (q (w 0x26a40de88e5049a 0x3c036807d0e62 0x16445e740f989fe 0x1f6c2ff87f701f2) (w 0x43407a88a50106 0x3d601184fb001e 0xb9c12880f31959 0xc9c4d1835d12f6)) (q (w 0xf040388166820b 0x414346880902ca 0x2efc39487e501f2 0x8c074873701ea) (w 0x4e400784ff09f6 0x1ae423b8a3a80e3 0xedc3a68a6101f2 0x1d8c3ae86030002))))) (q (q (q (q (w 0x1c462a87550eae 0x13fc007813901d2 0x1c6397802309f6 0x59207ac00f1849) (w 0x4fc3af410581f2 0x367c0a381450fc6 0x94417383d10e62 0x2024346835d06b6)) (q (w 0x13fc09c80e9020a 0x8c39b8f310e76 0x3d429c80db0182 0x1cbc27d800f00e2) (w 0x3060fe828e80e3 0x3c261839d14c9 0x4fc3a640e98a72 0x1cec30188a5177e))) (q (q (w 0x4e427d802300e2 0xbe40704071801e 0x13842a3862b0b4e 0x38600780810352) (w 0x144407ac0190e6d 0x3c2c00d8542820b 0x1e2a00dc51102ea 0x2294028874d0786)) (q (w 0x46e3018beb177e 0x41408ec0050f09 0x1a9a007c00f0e76 0x41662f858d14de) (w 0x10b401b814912cd 0x52c3cd41238852 0x180c5f588a500a2 0x24ac3c840518e76)))) (q (q (q (w 0x1da2098c4fd09fe 0x4d63b5877d109a 0xd7a09cc5d714b1 0x1a5430186f9017e) (w 0x302438983f10d5a 0xde4010824d0e62 0x1cec28084ff0aae 0x1cc209fc7ed09fa)) (q (w 0x1b342a682490236 0x1f6477a836b1bea 0x14bc39d82f904ea 0x259c30680230fda) (w 0x263c0d4842d0852 0x46e29584fb09fa 0xfbc1ac895f0f69 0x1bc437386951196))) (q (q (w 0x1fb401184fb022a 0x143f680f90e8a 0x163c12a80a28283 0x5043b5877d0ef2) (w 0x89c36688970e62 0xffc2808023062e 0x14295860d0ab6 0x3e423d81688147)) (q (w 0x20cc465813508a2 0x45437886e70d2a 0x1401187ed0a02 0x21f208ac4fd0e76) (w 0x1fe43f187ad01f2 0x94439881150ef2 0x4ec744840f0872 0x2ee40ab81090092)))))))) (q (q (q (q (q (q (q (w 0x149c1ff84fb0146 0x8c2d487ed0a5e 0x10b421489670846 0x184295860d0ab6) (w 0x126280800500e2 0xcd46da845f02b5 0x1403880610092 0x17ac4c781a90236)) (q (w 0x14ac29785270a02 0xeb2024c97305ce 0x17ac4c789670126 0x11c1bb800700a6) (w 0x1240918cf107ee 0x13fc21684290846 0x14ac297802309f6 0x55c101813a8093))) (q (q (w 0x96a049cbb90466 0x3674049822300b6 0x1e44002803900e2 0x334453185c50b32) (w 0x14bc293850109fe 0x263c0d4860d0092 0xe629584fb09fa 0xe45268427014d)) (q (w 0x13ec306898f0756 0x1c201cc52b09fa 0x380447e809306d6 0xf7c1ea83e11c5e) (w 0x14bc29384fb0a02 0x24e27e8c2480b7 0x140419a832b00e1 0x13fc10080c3014f)))) (q (q (q (w 0x1bdc04940c389f6 0x13fc02d84270866 0x2c07641158bd6 0x29fc1f08d8700d2) (w 0xbc0d680be8237 0x3024031871301f6 0x2d2c3f6873103d6 0x315c1bb8069106a)) (q (w 0x2c02c8127072e 0x77c1ff84ff0012 0x764624850100e2 0x23fa017c4fd0e76) (w 0x2f341858585084e 0x8c27d84ff19e2 0x3bb2031c52f0a4e 0x8c105812918ae))) (q (q (w 0xbc076806280d3 0x1a418b8af11c9a 0x8c293811b0696 0x140429786f300e2) (w 0x45427e81a903be 0xe42f586070092 0x22c33c402f8a56 0x1cc40628c0901f6)) (q (w 0x1fb42c288b903d6 0x33c4017842107be 0x46c18b834b00d2 0x1c4624873b1c9a) (w 0x1bcc0ec81df15e2 0x17ac30381150352 0x13f427d84ff0072 0x149c1ff85010046))))) (q (q (q (q (w 0xbe024852b0a5e 0xc2c126806502a5 0x46c27f8501041e 0x304201cc5270a5e) (w 0x22dc27e84ff027e 0x13fc01c8c4d0132 0x7940ec82e707fe 0x77c0f3890b00e2)) (q (w 0x140427e809b0046 0x286a01cc3e106e2 0xf8401c800b0252 0x1404038852f0a4e) (w 0x10cc4cf87908073 0x2bc448585eb0072 0x79c0ec81df131e 0x13f427f81a90de6))) (q (q (w 0xbc024852b0a5e 0x334453f40398046 0x36c02a853b1bbe 0x13fc280807105f2) (w 0x14bc29384fd09f6 0x29c0d1802f0092 0x175c30640558072 0x16ea031c52b0262)) (q (w 0x30242ad824301c6 0x1cc40318895138a 0x944114826314fe 0x5dc1b5873b19a2) (w 0x29c02a800514e2 0x140401184fd0072 0x124297852707fe 0x13fc27d802f0226)))) (q (q (q (w 0xdac1148a7e8073 0x2343c94055867e 0x1fb402a86030ece 0x13ec2978527084e) (w 0x1428084fd0e76 0x298c29d8ea880ab 0x1402a8cd10bd6 0xe4017804909fe)) (q (w 0x33445318c2480ab 0x18e27e804909fe 0x1c6418d80f90209 0x1c5c39587270e46) (w 0x2aa032c7ed0046 0x1d1439b831b0232 0x8c03287350e92 0x28c53f40658fda))) (q (q (w 0x15c421983df07c2 0x149c27f860d0756 0x109c0d1852f0a56 0x1cf42ff806480d3) (w 0x1d0c39780690bca 0x1c417c8063084e 0xffc28081a300aa 0x13ec017804905ce)) (q (w 0xbe27e80390e76 0x1c41a585eb0235 0xbc0d486f3131e 0x8c28080490072) (w 0x2b4295852f0a4e 0x2a406f8028805f 0x15342a580570142 0x177c2f0815b02aa)))))) (q (q (q (q (q (w 0x14bc293850100e2 0xbd421689671e06 0x1cec15f82c1056e 0x140427e82ed0136) (w 0xbc161860d0756 0x1c478140298a56 0x13fc21983e102b6 0xb0417a852f0a4e)) (q (w 0x140427e873b057e 0xbc161860d0756 0x1e42014c0290a56 0xb0c1768029141a) (w 0xa629584fd005e 0x13f473d80fd084d 0xbe29580290c22 0xa841a580ed0069))) (q (q (w 0xb7c55d80710bd6 0x1e440d281a30de6 0x14042b88a171b0a 0x149c27e802309f6) (w 0x14ac30886150a5e 0xe601780291aaa 0x153404f80510e61 0x310c02c805b0a6a)) (q (w 0x25cc05982e10bc6 0x33c06980d101aa 0x140401184ff01da 0x6a4017855b07fe) (w 0xe42b385ed09fa 0xa430885eb0c2a 0x35c39740498a56 0x1c4c18b8ed70e6e)))) (q (q (q (w 0x25cc01a83d31812 0xd1c39881091e2e 0x307c09c80db00f2 0x140401184ff1542) (w 0xbc297852707fe 0x17b427d84fd0352 0x17ac30a80390ace 0x12429580290c22)) (q (w 0x1c47758890805f 0x14042f681a9005e 0x159c308852f0046 0x14ac01486150072) (w 0x29fa014c4fd1e0a 0x1c9a017c229044e 0x14e401f403580ea 0x12614b87468073))) (q (q (w 0x1d1a028c5ed0e8d 0x17843a340558bba 0x16629c874680af 0x14fa02dc84b0e8d) (w 0x17a43a340638ba2 0x1a6222874680cb 0x1d1a03ac5d90e8d 0xa8c3a340798bd6)) (q (w 0x23615087468117 0x1d1a04dca0f0e8d 0x28643a3409f92e2 0x28e52087468143) (w 0x1d1a054ca630e8d 0x26243a340ab9036 0x2ce51b8746815b 0x1d1a05fc5d115a1))))) (q (q (q (q (w 0x29343a340c59526 0x3465748746819f 0x1d1a06bc5d11589 0x27943a340e3822e) (w 0x3ee502874681db 0x1d1a07ec9850e8d 0x2aec3a341059a8a 0x4566bc87468227)) (q (w 0x1d1a08bcb270e8d 0x2c4c3a3411997b6 0x48e45887468237 0x1d1a093ca010e8d) (w 0x293c3a341299bba 0x4d66f987468263 0x361209ccb8f0e8d 0x23c43a3413b8ba2))) (q (q (w 0x5060c58746827f 0x1d1a0a2cf170e8d 0x32c3a341478512 0x52671487468197) (w 0x1d1a0a5c9750e8d 0x235c3a3414f8d86 0x55e261874682a7 0x1d1a0adcb790e8d)) (q (w 0x31ec3a3415f921e 0x5a6591874682c3 0x1d1a008c0110e8d 0x17446b84095812a) (w 0x5be159874682d7 0x1d1a0b9c3230e8d 0x19c3a34177968a 0x5e621a874680cf)))) (q (q (q (w 0x1d1a018c0310e8d 0xfc3a34037806e 0x1de03b8746807f 0x1d1a025c04b0e8d) (w 0x3dc3a341338266 0x10e021874681ef 0x1d1a06dc0db0e8d 0x3743a34097812e)) (q (w 0x3e607c874681bb 0x1d1a074c0e90e8d 0x3843a3407180e2 0x3e007874681c3) (w 0x1d1a053c0a70e8d 0xe43a340c38186 0xb0c54f82de8073 0x2fba0bec1a7034a))) (q (q (w 0x3b643c741819812 0x31f20c2c7990f36 0x44456140df81be 0x61e1d18be88223) (w 0x21c20c5c0d500fd 0x165408d8065155a 0x6362858bc88237 0xeb46358cef00d5)) (q (w 0x1ae4b4824d0872 0x50c52f8b051cf5 0x3ca0a1c49307fe 0xb1444840f384f2) (w 0xa4439b418f86d2 0x1d143a187350e92 0x65625d8c4e8327 0x69c1768d4b00b9))))))) (q (q (q (q (q (q (w 0x30c152419786a2 0x13f409482bd153e 0x2ac0ee805901c6 0x38e05b81c10012) (w 0x16408c81490251 0x5e401c81a88337 0x13fc0af819b0016 0x77402c8be30216)) (q (w 0x57e07180b70156 0x2340a2818b02b1 0x15f400681c91d4e 0x27645d983c716ce) (w 0x25fa0bcc10b01b6 0x5620c5cc7d032a 0x159425741959a1a 0x41c0c58055032a))) (q (q (w 0x6a402380531636 0x2c49b81330026 0x13fc011807102f2 0x77402c810b0a02) (w 0x6f400280e30156 0xb2009c0b702be 0xf641bb8aa305ae 0x374088402d80b2)) (q (w 0xb408c802313f2 0xf1c00581290896 0xe141d083a50712 0xf6407b813906ee) (w 0x1c2016c01300b2 0x1428083d302b2 0x52422f80fd1966 0x1e404b810700d2)))) (q (q (q (w 0x3dc0a680a902ee 0xb405680b307b2 0x120465e402d80b2 0x14e1c28b38808f) (w 0x1a616282210695 0x15427e860501f5 0x11e0098059008e 0x9430382e30549)) (q (w 0x30c03f8009004e 0x33c65e839301f6 0xfc4fc84fd0352 0xfe023801300b2) (w 0x16402989fb06e2 0x27ea023c0c50026 0x164023837509fe 0x3a412689d8808f))) (q (q (w 0x1c5fa80270b82 0x4c085839301f6 0xdd407684ff06e6 0xb4023857d0046) (w 0xfe01f805380b2 0x2b0c09480db13d1 0x33c0eb8241153e 0xe941c480ed18ae)) (q (w 0x4c02c83711546 0x11c112857d0046 0xfa009c053005a 0x2a92009c01309fe) (w 0xb6109820f01b6 0x2f8c0e1898113f1 0x6542948182807f 0x1406d806900e2))))) (q (q (q (q (w 0xaf44db8501007e 0x2c02780450252 0x11627f80cf000e 0x11e06d81bd0425) (w 0xfa4027c4af00e1 0x159430383771c6a 0x68c11282231586 0xa428080cf041e)) (q (w 0x32a029c013008e 0xc3418380530366 0xf34094844b0232 0x4c022804709fe) (w 0x55c045808480a7 0xd9c0384055828a 0x281c1f48607095e 0x1a6014850106ee))) (q (q (w 0x216294815109f1 0x2160428159018d 0x25e3f6850101aa 0x25c03f80d30109) (w 0x15942a983a70172 0x28b43f6806906e2 0x8441128223127e 0x6cc120824700aa)) (q (w 0x14c0048145005a 0xf342808029008e 0x1cec00984ff008a 0x15944a5402d819e) (w 0x281a022c08d06ee 0x1c4638818f0c0e 0x13fc28084fb0216 0x1d12023c0950a52)))) (q (q (q (w 0x234445483091516 0x2f40c087430cea 0x53c2a983a7009a 0x6dc398809d0312) (w 0x28f43c28005037a 0xb405d8047095e 0x240058c450356 0x1324225807501be)) (q (w 0x14a427f8029015a 0x1794280810b0e76 0x2e27d8013012a 0x11c45084e90089) (w 0x2340458c45007e 0x14a427f810b0012 0x25403f82bd0352 0x1494056800b13f2))) (q (q (w 0x88c5518068807f 0xc4c70d802d122a 0x29c27f84fb0216 0x12bc742402d8352) (w 0x1c2022caa3188a 0x281c257860706d2 0x14a427f85010216 0x9c02d4047812a)) (q (w 0x31c42b287ff0aa6 0x13ec0858045008e 0x6a405384ff0a02 0x14944fc8095057a) (w 0x13fc79d8119005a 0x27e404a807f057a 0x4c056800b0a4a 0x13a013c03f09f6)))))) (q (q (q (q (q (w 0x1fc0138005170a 0x2e28085250016 0x3942fe810b01cd 0x541138282804f) (w 0xfe085850e805b 0xcc419a83511105 0x42c6124045820a 0x6dc5848556808f)) (q (w 0x307c026c56705e6 0x11e08584ff008e 0x13e0a084db0229 0x1e52029c10b183d) (w 0x1cec30188a51c4e 0xb7c06c897880ab 0x6dc03b850d0112 0xbcc085804d16ba))) (q (q (w 0x11c0858b1f184a 0x2bcc612405b80a6 0x14e029805b0216 0x399440081250001) (w 0x1641078225014a 0x51c0b480db020a 0xd542fd86030f36 0x1eb418b84a50fae)) (q (w 0x7dc06081a880b7 0x143409a80590072 0x1cc2034c50700a6 0xb9c12883d10326) (w 0xbec0028ad915b6 0x163c286814280eb 0x21d4310851d01d6 0x1d434786931152)))) (q (q (q (w 0x14c18d8e75162a 0x9c00784cf094a 0x1cec30b800f800a 0x374c3d640278216) (w 0x1794173897b004e 0x64267861f06b6 0x1b3c34a8511011e 0x23c78786c71152)) (q (w 0x1cc441c805a804f 0xbec67c813d03f2 0x56c173835f04a2 0xc5c0a3810502d2) (w 0x4202dc10b0c2e 0xb9c08481131886 0x36c02d835b0262 0x1b1c34a8027117a))) (q (q (w 0x133c252810b0d9e 0x46288808f0032 0x185c39d800f0001 0x147402981430a1a) (w 0x64008851f0216 0x133c2888005011e 0x133c43c8ad8801f 0x66022814a8023)) (q (w 0xba013c50100e1 0x634034402f834e 0x6e00d8f48808b 0x16e04186fb1475) (w 0x1f8a034c87706bd 0x20043d68779006a 0x1b8c34a810e806b 0x43d740719a3a))))) (q (q (q (q (w 0x2104388407180e2 0x1a3420688090e2e 0x924128835f14f6 0xd439e807103d6) (w 0x64404c8743011e 0x1fb4257853302ea 0x156c2af860b0aca 0x140429a853b0aae)) (q (w 0x8c27d84ff0052 0x8403684fd0e76 0x35c0138cf705ce 0x14004801d003e) (w 0x6445a9818280e3 0x1564049407580c2 0x8600f802100e2 0x13f401080131849))) (q (q (w 0x7400f80d709f6 0xaec0aa401d8012 0x269440a8a310a4a 0x3a24704817d05da) (w 0x3fa00fc50109f6 0x3b52010c2cd0b1e 0x278432b870d03c2 0x1fb43c48021082e)) (q (w 0x4c0b7855b069a 0x30240788c250aae 0x3bc00b802500ea 0xa401180090596) (w 0x140427d8e8909fe 0x1cec2fd80270bfe 0x1cc40d3800509fa 0x9600e800718a2)))) (q (q (q (w 0x1cf439a86e31289 0x1d0c01a8a830b1a 0xd6398807d0f12 0x184015802d0305) (w 0x69c004819100ea 0x302401a80208013 0x240788789069a 0xb2c009816f0fda)) (q (w 0x3a2427f80290046 0x1401385ff0a02 0x13f439d85fb00a6 0x1c628873109f6) (w 0x9417182e7003a 0x2400f81a88013 0x9c0298c250382 0x13f439d80050bf6))) (q (q (w 0x2f22004c0050e6e 0xb342bc401d89fa 0x1c2c0b187430eda 0x5d41af868d1012) (w 0x15c0b084830a66 0x3824575817d0212 0x1404641891d04a2 0x22f404784ff0052)) (q (w 0x27c077801302e6 0x14d40e0811305ce 0x7ac27e84fb01b6 0x7401380090032) (w 0x43b7401f800a 0x1e240788033102e 0x365408089af1812 0xb9c0f5801f0e62))))))))) (q (q (q (q (q (q (q (w 0x4c00c80ef002e 0x27c0898173004e 0x704047801d0e92 0x13ec0118007000a) (w 0x13f427f80290a02 0x36a003c00905f6 0x65a00bc53b0276 0x4ec01380190402)) (q (w 0x13f427d8005002e 0x3302003c0070012 0x39ec2af816b090e 0x2dac27780b08013) (w 0x2a3c53c4017868a 0x2b3473d401980c6 0xcdc4ab401d819a 0x2174318862b112e))) (q (q (w 0x7e0de8c97000a 0x62010c16d1b91 0x142401f8aef1d16 0x6627e850b0a06) (w 0x9669082f3010d 0xb6c66080910351 0xae4d7855f14be 0x6a42358e2d0601)) (q (w 0x173c50689bf017e 0xb6c5658cc10932 0x142401f802b0abe 0x42427e850b0a06) (w 0x2f7c02e8020805b 0x140c284803f037a 0xfa010c4fd0a16 0x142c28185090012)))) (q (q (q (w 0xf4367400989fa 0x243a282551932 0x1cf40478617099e 0x84398807d0a06) (w 0x62004c68904fa 0x5c28f81a90992 0x5ec01e872d0d9e 0x1cf42d9840904aa)) (q (w 0x1a2413e807d0a06 0x33040f88c8c802f 0x157c00e8d550b86 0x5c3a2802b05b6) (w 0x1cc40048749004a 0x147a004c08f0042 0x3294264825100d2 0x38b42d183ff0c5e))) (q (q (w 0x6a4173808f0056 0x5e00482f305da 0x39ac1c485650169 0x9f400c84c91512) (w 0xbb40d482e7011e 0x5c3a2800905e6 0x3714207806a8033 0x5fc03687310e1a)) (q (w 0x1344086817b1cd6 0x102400c81990e5a 0x1a2428580170e8a 0x13f4047800504fa) (w 0x6a417385030e7a 0x5e00482f305da 0x1cc439a86950075 0x326473580110d9e))))) (q (q (q (q (w 0x1c32008c4cf0812 0x1cc03e8165005a 0x1cb436787311066 0x1cd4193851f0eca) (w 0x38b458a89df07fe 0x133c00887450056 0xbcc0d480170e92 0x1cf400482e705da)) (q (w 0x9f43448503011e 0x140c284803f176e 0xfc6c484fd0a16 0x13f428585030a12) (w 0x6a004c4fd0e7e 0x1154004850b09fa 0xb0c15b80568013 0x5e02c8ac28023))) (q (q (w 0x6615a8e7907e5 0x1d2439d85fb00c9 0xf140d4401d8012 0x2f22010c98f169a) (w 0x240c39840258012 0x15940a1801f0e8a 0x18342ad898f141a 0x1d2467c82ed05ce)) (q (w 0x124c00e86110e7e 0x13dc002873701ea 0x3d473a872f0a1a 0x84264873b000a) (w 0x124c39f8749003a 0x1cec3c287350012 0x2f74082401f8012 0x116c08b402b85da)))) (q (q (q (w 0x18ac01580e11226 0x1cf2015c00909c2 0x84012802b003e 0x742498611131e) (w 0xc429d401f8e92 0x137c00885650352 0x25400f84b70972 0x18444c78021004a)) (q (w 0x124c3a4801d0c1a 0x1ffc6918c42803b 0x14000401f8352 0x2439d872f1d1e) (w 0x1cfc39e873b0f0a 0x2012010c009003a 0xdc3a283b50082 0x17fc3a08b15001e))) (q (q (w 0x14068873708e6 0x133c004873b0926 0x9400e873f0e7a 0x484010850d0e72) (w 0x7043a0402d8042 0x4bc2ff809f001a 0x6a4621812d02e2 0x1cec24980d1117a)) (q (w 0x1cd4010802500a6 0x840908009005a 0x3408e80f4801b 0x1cfa006c0090e76) (w 0x2db43a2401b8036 0xc6c28f8b150d9e 0x2b64405806e8043 0x39ec65882e70e1a)))))) (q (q (q (q (q (w 0x58a016c4930146 0x1a34404816700f6 0x22bc016874512f6 0x6a401084d91b8e) (w 0x11d43a08af30286 0x1cfc24b84950bfe 0x1cbc28287390e76 0x34400685070036)) (q (w 0xc6c00480250926 0x1cd400e80050e6e 0x86004873b0f0a 0x4240958d9b1555) (w 0x2bcc0a181a91886 0x1cec2ff84750e82 0x1cbc282801d0e7e 0x34400685070036))) (q (q (w 0x9445e80090926 0x2439d87850042 0x10c1b08152801b 0x76004873a8037) (w 0x11c402d8a3f0001 0x8c07c801308e6 0x1427d801d0a02 0x9400484c9184a)) (q (w 0x643fc4021801a 0x2344354800100be 0x11c432a865700b6 0x374009816708e6) (w 0x8c014849301f2 0x13ec023801d0a02 0x14cc0c88c25000a 0xa424980090042)))) (q (q (q (w 0x940068005004e 0x22f400f80268033 0x11c002800701a2 0x143c2801c800b) (w 0x11d400c8732800f 0x1cf4004873b0c06 0x1ce4280872f09f6 0x124c003800d09fe)) (q (w 0x1cd2003c025001a 0x1400980f905a6 0x17fc23a87330e82 0x1cec012860308e2) (w 0x5d429984c90012 0x1cf42498029000e 0x1ce4280872f09f6 0x26d2002c00d09fe))) (q (q (w 0xe18d800312ca 0xbb458f89f7196d 0x1e00480d10142 0x297c6e980791265) (w 0x12dc1d7804a801b 0x3440508add163e 0x6627d80090352 0x156c04d8c8b1861)) (q (w 0x1f1c08a8e450236 0x134179804f0fce 0x13ec28280050012 0x61c00d401d80ca) (w 0x2bc01882d70a76 0x12e426f8e45012a 0x7400c8067096e 0x6627d800900ca))))) (q (q (q (q (w 0x144093804914b5 0xdda00dccf90352 0x3dc03f8177170a 0x16409f83bf0982) (w 0x5747478000803b 0x39ec6aa8b1c803f 0x860048a5f01e6 0x32421d84c91761)) (q (w 0x2c7c025402d8022 0x4540918e450aca 0x69c0028009005a 0x374c0c2402d80a2) (w 0x232c21d84770022 0x15426786c51762 0x1e3c1db802d114a 0x243018beb0f2a))) (q (q (w 0x4601c8051000a 0x2cb444b833b0e61 0xd6c1af831704a2 0x147417386cf0d2a) (w 0x19c42e84c91c8a 0xb6002800900ca 0x1cc400b855b0205 0x23a00bc005008a)) (q (w 0x6c3c2402d805a 0xc602980090e76 0x128424f802f0029 0x15a00ac0610a66) (w 0x1e4051845905ae 0xbe41fc89330aae 0x157c0d4800d14be 0xbe0038784801b)))) (q (q (q (w 0x2439d803f001a 0x42006c02500a6 0x3d4004873b000e 0x1e01280530e7a) (w 0x3c008c02d0e91 0x4dc010805905f2 0x3428680070352 0x1cf407a873f0012)) (q (w 0x1cea006c02500a6 0x3e0128009005e 0x39140158e750e69 0x1cec03280670992) (w 0x1cf407a873f0012 0x1d22015c02500a6 0x2439d802b003e 0x6a439e80f50e7e))) (q (q (w 0x94029872f001e 0x36c7878748801f 0x5c02c802d12f6 0x6a420487370012) (w 0x1a540128053000e 0x143439c864f0d9e 0x343a280f5001e 0x4200bc0050e7e)) (q (w 0x180c5d88733099e 0x1d0c1db8c5d08ee 0x6a436288cb002e 0x1ce400384090c9e) (w 0x343a2800f0a1a 0x1cfc004873b000a 0x94029873d01ea 0x1e004873b09ee))))))) (q (q (q (q (w 0x2b6439a812b02d1 0x27b4367872d0d2a 0x841ff82e7103e 0x1cfc0028a5f1c5a) (w 0x141c39780f50e6e 0x1414004804d0036 0x1cd2006c025000e 0xc6c12887311876)) (q (w 0x25ec4a88d4d062e 0x1b3c364869511ee 0x343a284090c9e 0x743a180190e92) (w 0x14004804d0036 0x9407a87370e7e 0x150400385050e72 0x16004873b0f0a))) (q (q (w 0x20400280091849 0x3e408f40058012 0x180c00087330006 0x1d2439e80090e76) (w 0x1ce4280872f0046 0x4c3a1854109fe 0x1cdc012800509f6 0x179437f8a8a8003)) (q (w 0x159437e860d0e16 0x2c25787450a6a 0x540b784c90a4a 0x40ba80f10062) (w 0x140401480130e86 0x1ce401187490e7a 0x94023802709fe 0x1cec27b800509f6)))) (q (w 0x2439d811d0012 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h12 h59 h61 h76 h95 h111 h119 h124 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u47 := (R u111 Z2382 111)
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u125 := (R u127 (R u111 Z3255 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2049255 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4164,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1058,Z2013,(R u63 (R u59 Z3036 59) 63)⟩,⟨Z329,Z1228,Z2198,Z3589⟩,⟨(R Z560 u76 76),(R (R Z1470 u31 31) u61 61),(R u127 (R u111 Z2418 111) 127),Z3874⟩,⟨Z787,Z1764,(R (R Z2747 u119 119) u125 125),Z4019⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1107 82),Z2051,(R (R Z3201 u61 61) u64 64)⟩,⟨Z383,Z1277,(R u124 Z2266 124),Z3661⟩,⟨Z645,Z1510,(R (R Z2460 u47 47) u64 64),Z3909⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),Z2793,Z4053⟩⟩,⟨⟨(R u1 Z213 1),Z1156,Z2093,Z3328⟩,⟨(R u1 Z408 1),(R u82 Z1328 82),(R u111 Z2313 111),Z3741⟩,⟨Z695,Z1541,Z2594,(R (R Z3934 u12 12) u76 76)⟩,⟨Z963,Z1888,Z2898,Z4103⟩⟩,⟨⟨Z287,Z1202,(R u98 Z2154 98),Z3491⟩,⟨(R u65 Z452 65),(R (R Z1390 u95 95) u123 123),Z2363,Z3808⟩,⟨(R Z745 u31 31),Z1643,Z2679,Z3958⟩,⟨(R u82 Z1008 82),(R u98 Z1944 98),(R (R Z2961 u123 123) u125 125),Z4128⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1065,Z2019,(R u124 Z3113 124)⟩,⟨Z333,Z1233,Z2205,Z3596⟩,⟨Z618,Z1479,(R u127 (R u111 Z2425 111) 127),Z3879⟩,⟨Z806,Z1780,(R (R Z2752 u119 119) u125 125),Z4030⟩⟩,⟨⟨Z139,(R u82 Z1114 82),Z2055,(R (R Z3224 u125 125) u128 128)⟩,⟨Z392,(R Z1286 u81 81),Z2283,Z3684⟩,⟨Z652,Z1527,(R u111 Z2465 111),Z3915⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),(R Z2800 u114 114),Z4059⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1177 u95 95) u119 119),Z2106,Z3341⟩,⟨(R u1 Z423 1),Z1337,Z2329,Z3761⟩,⟨Z709,Z1547,(R u59 Z2614 59),(R (R Z3939 u12 12) u76 76)⟩,⟨(R Z967 u81 81),(R Z1901 u97 97),(R (R Z2907 u119 119) u128 128),Z4109⟩⟩,⟨⟨(R Z296 u66 66),Z1213,(R u98 Z2161 98),Z3498⟩,⟨Z504,Z1395,Z2370,Z3827⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1655 u95 95) u128 128),(R u124 Z2690 124),Z3965⟩,⟨(R u82 Z1012 82),Z1955,(R u124 Z2992 124),Z4136⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z1074 u81 81),Z2028,(R (R u124 (R Z3120 u123 123) 124) u128 128)⟩,⟨Z342,(R Z1259 u17 17),(R Z2220 u123 123),Z3617⟩,⟨Z630,(R (R Z1496 u95 95) u125 125),Z2435,Z3897⟩,⟨Z818,(R Z1793 u97 97),Z2762,Z4039⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),(R u82 Z1121 82),Z2059,(R Z3229 u128 128)⟩,⟨Z398,(R u18 Z1299 18),(R (R Z2299 u47 47) u61 61),Z3703⟩,⟨Z663,Z1532,Z2479,(R (R Z3922 u12 12) u76 76)⟩,⟨Z948,(R u98 Z1841 98),(R Z2805 u114 114),Z4067⟩⟩,⟨⟨(R u65 Z238 65),Z1182,(R u34 Z2119 34),Z3456⟩,⟨(R u65 Z437 65),(R u59 Z1351 59),Z2333,Z3765⟩,⟨Z718,Z1551,Z2636,Z3946⟩,⟨(R u18 Z981 18),(R u34 Z1917 34),Z2912,Z4114⟩⟩,⟨⟨Z307,Z1217,(R u59 Z2173 59),Z3525⟩,⟨Z525,(R u124 Z1427 124),Z2376,Z3832⟩,⟨(R u111 Z763 111),(R u98 Z1735 98),(R Z2696 u114 114),Z3971⟩,⟨Z1039,(R (R Z1983 u47 47) u55 55),Z2998,Z4153⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1087 18),Z2043,Z3197⟩,⟨Z350,Z1268,(R u124 Z2252 124),Z3632⟩,⟨Z634,Z1503,(R (R Z2456 u47 47) u64 64),Z3903⟩,⟨(R Z826 u76 76),(R u34 Z1802 34),Z2783,Z4045⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z1151 u31 31) u55 55),Z2063,Z3321⟩,⟨Z402,(R u82 Z1319 82),(R u111 Z2304 111),Z3735⟩,⟨Z668,Z1536,Z2525,(R (R Z3928 u12 12) u76 76)⟩,⟨Z953,(R Z1874 u33 33),(R (R Z2883 u55 55) u64 64),Z4073⟩⟩,⟨⟨Z276,Z1197,(R u98 Z2145 98),Z3465⟩,⟨(R u65 Z446 65),Z1370,Z2343,Z3800⟩,⟨Z722,(R (R Z1628 u31 31) u64 64),(R (R Z2646 u119 119) u123 123),Z3952⟩,⟨(R u82 Z998 82),(R u98 Z1937 98),Z2948,Z4121⟩⟩,⟨⟨Z317,Z1224,(R u59 Z2186 59),Z3542⟩,⟨Z555,(R Z1441 u76 76),Z2380,Z3861⟩,⟨Z780,Z1746,(R (R Z2726 u55 55) u61 61),Z3977⟩,⟨Z1051,(R u111 Z1989 111),(R u63 (R u59 Z3029 59) 63),Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4166,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1059,Z2014,(R u63 (R u59 Z3037 59) 63)⟩,⟨Z330,Z1230,Z2200,Z3591⟩,⟨(R Z561 u76 76),(R (R Z1471 u31 31) u61 61),(R u127 (R u111 Z2420 111) 127),Z3875⟩,⟨Z792,Z1765,(R (R Z2748 u119 119) u125 125),Z4022⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1108 82),Z2052,Z3220⟩,⟨Z387,Z1280,(R Z2271 u76 76),Z3665⟩,⟨Z646,Z1513,(R Z2461 u64 64),Z3912⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z2794,Z4054⟩⟩,⟨⟨(R u65 Z225 65),Z1158,Z2096,Z3335⟩,⟨(R u1 Z417 1),(R u82 Z1329 82),(R u111 Z2315 111),Z3756⟩,⟨Z700,Z1542,(R u59 Z2602 59),(R (R Z3935 u12 12) u76 76)⟩,⟨(R Z964 u81 81),Z1898,Z2901,Z4104⟩⟩,⟨⟨Z288,Z1210,(R u98 Z2157 98),Z3493⟩,⟨Z455,(R (R Z1392 u95 95) u123 123),Z2367,Z3809⟩,⟨(R (R Z747 u31 31) u47 47),Z1646,Z2680,Z3960⟩,⟨(R u82 Z1009 82),(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4129⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1069,Z2020,(R u124 Z3117 124)⟩,⟨Z334,Z1234,(R u111 Z2207 111),Z3613⟩,⟨Z621,Z1481,(R u127 (R u111 Z2427 111) 127),Z3881⟩,⟨Z811,Z1781,Z2753,Z4034⟩⟩,⟨⟨Z174,(R u82 Z1115 82),Z2056,(R (R Z3225 u125 125) u128 128)⟩,⟨Z393,(R u18 Z1290 18),Z2294,Z3686⟩,⟨Z654,Z1528,(R u111 Z2466 111),Z3917⟩,⟨Z917,(R u98 Z1837 98),(R Z2801 u114 114),Z4060⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1179 u95 95) u119 119),(R Z2112 u97 97),Z3445⟩,⟨(R u1 Z424 1),Z1341,Z2330,Z3762⟩,⟨Z711,Z1548,Z2623,Z3940⟩,⟨Z970,(R Z1903 u97 97),(R (R Z2909 u119 119) u128 128),Z4110⟩⟩,⟨⟨(R Z298 u66 66),Z1214,(R u98 Z2163 98),Z3500⟩,⟨(R (R Z506 u66 66) u76 76),Z1421,Z2371,Z3829⟩,⟨(R u111 Z754 111),(R (R Z1656 u95 95) u128 128),(R u124 Z2691 124),Z3966⟩,⟨Z1023,Z1958,(R u124 Z2994 124),Z4137⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1075 u81 81),Z2031,(R u124 (R Z3121 u123 123) 124)⟩,⟨Z345,Z1262,Z2223,Z3618⟩,⟨Z631,(R (R Z1497 u95 95) u125 125),Z2446,Z3900⟩,⟨Z819,(R Z1794 u97 97),(R Z2776 u50 50),Z4040⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1126,Z2060,Z3317⟩,⟨Z399,(R u18 Z1303 18),(R (R Z2300 u47 47) u61 61),Z3719⟩,⟨Z664,Z1533,(R Z2487 u128 128),(R (R Z3923 u12 12) u76 76)⟩,⟨Z950,Z1850,Z2859,Z4068⟩⟩,⟨⟨(R u65 Z239 65),Z1190,(R u34 Z2125 34),Z3460⟩,⟨(R u65 Z440 65),(R u59 Z1357 59),Z2335,Z3773⟩,⟨Z719,Z1552,(R (R Z2641 u119 119) u123 123),Z3949⟩,⟨(R u18 Z983 18),(R u34 Z1918 34),(R u59 Z2915 59),Z4118⟩⟩,⟨⟨Z308,Z1218,(R u59 Z2178 59),Z3536⟩,⟨Z531,(R u124 Z1429 124),Z2377,Z3848⟩,⟨(R Z771 u95 95),(R u98 Z1736 98),(R (R Z2721 u55 55) u61 61),Z3972⟩,⟨(R Z1044 u17 17),(R (R Z1984 u47 47) u55 55),(R u124 Z3003 124),Z4154⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1089 18),Z2044,(R (R Z3198 u61 61) u64 64)⟩,⟨Z351,Z1271,(R u124 Z2255 124),Z3635⟩,⟨Z637,Z1504,(R Z2457 u47 47),Z3906⟩,⟨(R Z828 u76 76),(R u34 Z1810 34),Z2787,Z4046⟩⟩,⟨⟨(R u1 Z205 1),(R (R Z1153 u31 31) u55 55),Z2064,Z3324⟩,⟨Z403,(R u82 Z1322 82),Z2307,Z3737⟩,⟨Z670,Z1538,(R (R (R Z2537 u81 81) u97 97) u114 114),(R (R Z3929 u12 12) u76 76)⟩,⟨Z960,(R Z1875 u33 33),(R (R Z2884 u55 55) u64 64),Z4074⟩⟩,⟨⟨Z281,Z1198,(R u98 Z2148 98),Z3467⟩,⟨(R u65 Z447 65),Z1375,Z2345,Z3801⟩,⟨Z723,(R (R Z1629 u31 31) u64 64),Z2647,Z3955⟩,⟨(R u82 Z999 82),(R u98 Z1938 98),Z2958,Z4123⟩⟩,⟨⟨Z318,Z1225,(R u59 Z2190 59),Z3543⟩,⟨Z557,Z1447,(R u127 (R u111 Z2411 111) 127),Z3866⟩,⟨Z781,Z1751,Z2733,Z3978⟩,⟨Z1052,(R u111 Z1993 111),(R u63 (R u59 Z3030 59) 63),Z4159⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1063,Z2016,(R u124 Z3111 124)⟩,⟨Z331,Z1231,(R u111 Z2201 111),Z3594⟩,⟨(R Z562 u76 76),(R (R Z1473 u31 31) u61 61),(R u127 (R u111 Z2422 111) 127),Z3877⟩,⟨Z793,Z1778,(R (R Z2750 u119 119) u125 125),Z4024⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1109 82),Z2053,Z3221⟩,⟨Z388,(R Z1282 u81 81),Z2276,Z3680⟩,⟨Z647,Z1515,(R u111 Z2462 111),Z3913⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),Z2795,Z4055⟩⟩,⟨⟨(R u65 Z226 65),Z1161,Z2100,Z3337⟩,⟨(R u1 Z420 1),(R u82 Z1332 82),(R u111 Z2317 111),Z3758⟩,⟨Z701,Z1545,(R u59 Z2603 59),(R (R Z3936 u12 12) u76 76)⟩,⟨(R Z965 u81 81),(R Z1899 u97 97),Z2904,Z4105⟩⟩,⟨⟨Z289,Z1211,(R u98 Z2158 98),Z3495⟩,⟨Z459,(R (R Z1393 u95 95) u123 123),Z2368,Z3816⟩,⟨(R (R Z748 u31 31) u47 47),Z1649,(R u124 Z2681 124),Z3963⟩,⟨(R u82 Z1010 82),(R u98 Z1949 98),Z2965,Z4132⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1070 u81 81),Z2021,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨Z336,Z1235,(R u111 Z2209 111),Z3614⟩,⟨Z622,Z1490,(R u127 (R u111 Z2428 111) 127),(R (R Z3895 u12 12) u76 76)⟩,⟨Z813,Z1791,Z2755,Z4035⟩⟩,⟨⟨Z177,(R u82 Z1119 82),Z2057,(R (R Z3226 u125 125) u128 128)⟩,⟨Z394,(R u18 Z1293 18),(R (R Z2297 u47 47) u61 61),Z3688⟩,⟨Z656,Z1529,(R u111 Z2468 111),(R (R Z3918 u12 12) u76 76)⟩,⟨Z935,(R u98 Z1838 98),(R Z2802 u114 114),Z4061⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1180 u95 95) u119 119),(R Z2115 u97 97),Z3451⟩,⟨(R u1 Z426 1),(R u59 Z1345 59),Z2331,Z3763⟩,⟨Z713,Z1549,Z2624,Z3944⟩,⟨(R u18 Z971 18),(R Z1904 u97 97),(R (R Z2910 u119 119) u128 128),Z4111⟩⟩,⟨⟨Z300,Z1215,Z2166,Z3505⟩,⟨(R (R Z509 u66 66) u76 76),(R u124 Z1424 124),Z2374,Z3830⟩,⟨(R u111 Z757 111),(R (R Z1657 u95 95) u128 128),Z2692,Z3969⟩,⟨Z1027,(R (R Z1979 u47 47) u55 55),(R u124 Z2995 124),Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1077 18),Z2040,(R (R u124 (R Z3122 u123 123) 124) u128 128)⟩,⟨Z347,Z1264,Z2224,Z3619⟩,⟨Z632,(R (R Z1499 u95 95) u125 125),Z2448,Z3901⟩,⟨Z823,(R Z1795 u97 97),Z2781,Z4041⟩⟩,⟨⟨(R (R Z193 u66 66) u76 76),Z1129,Z2061,Z3318⟩,⟨Z400,(R u18 Z1306 18),(R (R Z2302 u47 47) u61 61),Z3724⟩,⟨Z666,Z1534,Z2488,(R (R Z3924 u12 12) u76 76)⟩,⟨Z951,Z1852,(R (R Z2880 u55 55) u64 64),Z4069⟩⟩,⟨⟨Z244,Z1191,(R u34 Z2131 34),Z3462⟩,⟨(R u65 Z441 65),(R u59 Z1361 59),Z2339,Z3774⟩,⟨Z720,Z1606,(R (R Z2642 u119 119) u123 123),Z3950⟩,⟨(R u18 Z985 18),(R u98 Z1932 98),Z2946,Z4119⟩⟩,⟨⟨Z309,Z1222,(R u59 Z2180 59),Z3538⟩,⟨Z550,(R u124 Z1433 124),Z2378,Z3849⟩,⟨Z777,(R u98 Z1739 98),(R (R Z2722 u55 55) u61 61),Z3975⟩,⟨(R Z1046 u17 17),(R u111 Z1986 111),(R u124 Z3004 124),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u18 Z1095 18),Z2045,(R (R Z3199 u61 61) u64 64)⟩,⟨Z352,Z1273,(R u124 Z2257 124),Z3639⟩,⟨Z638,Z1507,(R (R Z2458 u47 47) u64 64),Z3907⟩,⟨(R u18 Z891 18),(R u34 Z1811 34),Z2788,Z4049⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z1154 u31 31) u55 55),Z2076,Z3325⟩,⟨Z404,(R u82 Z1323 82),Z2309,Z3738⟩,⟨Z671,Z1539,(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3930 u12 12) u76 76)⟩,⟨Z961,Z1881,(R Z2885 u64 64),Z4075⟩⟩,⟨⟨Z282,Z1200,(R u98 Z2151 98),Z3488⟩,⟨(R u65 Z449 65),Z1381,Z2358,Z3803⟩,⟨Z724,(R (R Z1630 u31 31) u64 64),(R (R Z2671 u50 50) u60 60),Z3956⟩,⟨(R u82 Z1000 82),(R u98 Z1942 98),(R (R Z2959 u123 123) u125 125),Z4124⟩⟩,⟨⟨Z320,Z1226,(R Z2192 u47 47),Z3553⟩,⟨Z558,Z1455,(R u127 (R u111 Z2414 111) 127),Z3868⟩,⟨Z785,Z1752,Z2736,Z3980⟩,⟨Z1053,(R Z2007 u119 119),(R u63 (R u59 Z3031 59) 63),Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1064,Z2017,(R u124 Z3112 124)⟩,⟨Z332,Z1232,(R u111 Z2203 111),Z3595⟩,⟨(R Z563 u76 76),Z1478,(R u127 (R u111 Z2424 111) 127),Z3878⟩,⟨Z797,Z1779,(R Z2751 u125 125),Z4025⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1113 82),Z2054,Z3223⟩,⟨Z391,(R Z1285 u81 81),Z2281,Z3682⟩,⟨Z650,Z1516,(R u111 Z2463 111),Z3914⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),Z2799,Z4056⟩⟩,⟨⟨(R u65 Z227 65),Z1167,Z2102,Z3339⟩,⟨(R u1 Z421 1),(R u82 Z1334 82),(R Z2327 u125 125),Z3759⟩,⟨Z707,Z1546,(R u59 Z2608 59),(R (R Z3937 u12 12) u76 76)⟩,⟨(R Z966 u81 81),(R Z1900 u97 97),(R (R Z2906 u119 119) u128 128),Z4108⟩⟩,⟨⟨Z293,Z1212,(R u98 Z2160 98),Z3496⟩,⟨Z491,Z1394,Z2369,Z3826⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1654 u95 95) u128 128),(R u124 Z2682 124),Z3964⟩,⟨(R u82 Z1011 82),(R u98 Z1950 98),(R (R Z2989 u50 50) u60 60),Z4135⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z1072 u81 81),Z2025,(R (R u124 (R Z3119 u123 123) 124) u128 128)⟩,⟨Z340,Z1241,(R u111 Z2214 111),Z3615⟩,⟨Z628,(R (R Z1495 u95 95) u125 125),(R u111 Z2430 111),Z3896⟩,⟨Z817,Z1792,Z2761,Z4038⟩⟩,⟨⟨Z186,(R u82 Z1120 82),Z2058,(R (R Z3227 u125 125) u128 128)⟩,⟨Z395,(R u18 Z1297 18),(R Z2298 u47 47),Z3697⟩,⟨Z658,Z1530,(R u111 Z2470 111),(R (R Z3919 u12 12) u76 76)⟩,⟨(R Z941 u17 17),(R u98 Z1839 98),(R Z2804 u114 114),Z4064⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1181 u95 95) u119 119),(R Z2116 u97 97),Z3452⟩,⟨(R u65 Z434 65),(R u59 Z1350 59),Z2332,Z3764⟩,⟨Z716,Z1550,Z2630,Z3945⟩,⟨(R u18 Z972 18),Z1905,(R Z2911 u128 128),Z4113⟩⟩,⟨⟨Z305,Z1216,Z2170,Z3521⟩,⟨Z512,Z1425,Z2375,Z3831⟩,⟨(R u111 Z759 111),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u124 Z2693 124),Z3970⟩,⟨Z1038,(R (R Z1982 u47 47) u55 55),Z2997,Z4140⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u18 Z1081 18),Z2041,Z3177⟩,⟨Z348,Z1265,Z2228,Z3620⟩,⟨Z633,Z1500,Z2453,Z3902⟩,⟨(R Z825 u76 76),(R Z1798 u97 97),Z2782,Z4044⟩⟩,⟨⟨Z194,Z1132,Z2062,Z3319⟩,⟨Z401,(R u82 Z1316 82),(R u111 Z2303 111),Z3733⟩,⟨Z667,Z1535,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3925 u12 12) u76 76)⟩,⟨Z952,Z1866,(R (R Z2881 u55 55) u64 64),Z4070⟩⟩,⟨⟨Z275,Z1192,(R u34 Z2137 34),Z3464⟩,⟨(R u65 Z443 65),Z1369,Z2341,Z3799⟩,⟨Z721,Z1620,(R (R Z2645 u119 119) u123 123),Z3951⟩,⟨(R u82 Z997 82),(R u98 Z1936 98),Z2947,Z4120⟩⟩,⟨⟨Z310,Z1223,(R u59 Z2184 59),Z3540⟩,⟨Z554,(R u124 Z1438 124),Z2379,Z3854⟩,⟨Z779,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2724 u55 55) u61 61),Z3976⟩,⟨(R Z1048 u17 17),Z1988,(R Z3016 u114 114),Z4157⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1103 82),Z2047,(R (R Z3200 u61 61) u64 64)⟩,⟨Z381,Z1274,(R u124 Z2261 124),Z3641⟩,⟨Z639,Z1509,(R (R Z2459 u47 47) u64 64),Z3908⟩,⟨(R u18 Z894 18),(R u34 Z1813 34),Z2789,Z4050⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1155 u31 31) u55 55),(R Z2088 u33 33),Z3327⟩,⟨Z405,(R u82 Z1325 82),Z2311,Z3739⟩,⟨Z694,Z1540,(R (R (R Z2539 u81 81) u97 97) u114 114),(R (R Z3931 u12 12) u76 76)⟩,⟨Z962,Z1886,Z2897,Z4078⟩⟩,⟨⟨Z283,Z1201,(R u98 Z2152 98),Z3489⟩,⟨(R u65 Z450 65),(R (R Z1389 u95 95) u123 123),Z2361,Z3806⟩,⟨Z735,(R (R Z1631 u31 31) u64 64),(R u124 Z2678 124),Z3957⟩,⟨(R u82 Z1007 82),(R u98 Z1943 98),(R (R Z2960 u123 123) u125 125),Z4127⟩⟩,⟨⟨Z328,Z1227,(R u111 Z2197 111),Z3560⟩,⟨(R Z559 u76 76),(R (R Z1469 u31 31) u61 61),(R u127 (R u111 Z2416 111) 127),Z3873⟩,⟨Z786,Z1763,Z2745,Z4017⟩,⟨Z1057,Z2011,(R u63 (R u59 Z3035 59) 63),Z4162⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
