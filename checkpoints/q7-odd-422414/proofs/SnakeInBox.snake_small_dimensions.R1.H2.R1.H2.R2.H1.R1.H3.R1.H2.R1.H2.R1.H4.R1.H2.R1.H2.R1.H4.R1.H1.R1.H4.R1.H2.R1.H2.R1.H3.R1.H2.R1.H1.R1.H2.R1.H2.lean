import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 117660227125306) (lf 90119) (lf 90119)) (lf 58827026571307) (lf 58829979607051) (lf 3514795)) (node (lf 25840603750411) (lf 62125695672337) (lf 1777817) (lf 3522881)) (node (lf 6715326495144419672198) (lf 100617260679318) (lf 1925227) (lf 3383707)) (node (lf 18144022470681) (lf 68723570860077) (lf 66528440295481) (lf 105563719991326))) (node (node (node (lf 2617368583) (lf 16241918016) (lf 2617368583) (lf 2617368583)) (lf 8633913991695749628042) (lf 50033618214931) (lf 3408159)) (node (lf 3422773267) (lf 102816619602099) (lf 68725718491165) (lf 3473751)) (node (lf 50029725442067) (lf 66524816023577) (lf 62129722712109) (lf 14362001424)) (node (lf 1466531) (lf 9298023808194401632412) (lf 2072795) (lf 12483584058))) (node (node (node (lf 40133852274697) (lf 14362214486) (lf 40133852274697) (lf 40133852274697)) (lf 8707709976289488486540) (lf 1777813) (lf 3244331)) (node (lf 99516339626131) (lf 7852204085) (lf 133056343859362) (lf 3211625)) (node (lf 102814874558603) (lf 136902151184553) (lf 62129856946225) (lf 105563317338136)) (node (lf 56628540137479) (lf 96718788228421268288241712) (lf 14020102025498824769596) (lf 1982627))) (node (node (node (lf 13624270987) (lf 16912449637) (lf 13624270987) (lf 13624270987)) (lf 96768768688294) (lf 972895731106496662) (lf 3473719)) (node (lf 47832446984199) (lf 30239992635415) (lf 127008828350631) (lf 3252619)) (node (lf 8117414155484147122316) (lf 103916399648923) (lf 1675407238955302964) (lf 102265050841116)) (node (lf 3825541159) (lf 630851) (lf 8658067521) (lf 136351119769646)))) (node (node (node (node (lf 548875) (lf 128655343566906) (lf 548875) (lf 548875)) (lf 58827026554891) (lf 15772246155) (lf 3490065)) (node (lf 10671480971) (lf 62126769446929) (lf 52233044189259) (lf 3293509)) (node (lf 84628054252200188107210772) (lf 66524279136309) (lf 13355938164705535475786) (lf 3506559)) (node (lf 35736342749209) (lf 68723570810909) (lf 113643749955258445950812216) (lf 10604027934))) (node (node (node (lf 10134560903) (lf 14630469699) (lf 10134560903) (lf 10134560903)) (lf 3020251149) (lf 16309248211) (lf 3522847)) (node (lf 12013707411) (lf 102816619585683) (lf 1810589) (lf 3473755)) (node (lf 50029859659795) (lf 106115288719541) (lf 68727060930605) (lf 15704342544)) (node (lf 1384611) (lf 4362592303) (lf 1990843) (lf 1335363))) (node (node (node (lf 2885787659) (lf 14630559834) (lf 2885787659) (lf 2885787659)) (lf 26941189316623) (lf 1761367) (lf 3440943)) (node (lf 17044108140563) (lf 16443154611) (lf 893029) (lf 3457387)) (node (lf 102815008776331) (lf 9150449853405433594008) (lf 13577380161132323242032) (lf 10201374744)) (node (lf 127005338443943) (lf 96718788228420168508112928) (lf 1056879) (lf 16912769148))) (node (node (node (lf 15944059559947) (lf 136354877866086) (lf 15944059559947) (lf 15944059559947)) (lf 1450033) (lf 118211594469526) (lf 3359035)) (node (lf 87421443301511) (lf 93696104730989123407855654) (lf 127558852591782) (lf 3449251)) (node (lf 18144022454287) (lf 102816351084699) (lf 16443662517) (lf 10469810204)) (node (lf 89464347826477860678582280) (lf 47833655336967) (lf 3162371) (lf 12214362166)))) (node (node (node (node (lf 1335431) (lf 138550948364346) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 7315628109) (lf 3375385)) (node (lf 11745222791) (lf 105564995961004) (lf 12765570287955624935450) (lf 3424585)) (node (lf 972861642219094152) (lf 31339772715033) (lf 15772442827) (lf 10603446288)) (node (lf 35736342732817) (lf 106115557187741) (lf 136905574121688) (lf 16241639454))) (node (node (node (lf 13355835527) (lf 917571) (lf 13355835527) (lf 13355835527)) (lf 11879686315) (lf 133605092909203) (lf 3260709)) (node (lf 12013756563) (lf 8929061901273753084066) (lf 6376054815) (lf 3162467)) (node (lf 50031738707987) (lf 106115288719513) (lf 16913375404) (lf 16912449552)) (node (lf 1482921) (lf 4228341791) (lf 1135040162709586106) (lf 14631067738))) (node (node (node (lf 2885902347) (lf 16242131034) (lf 2885902347) (lf 2885902347)) (lf 91277957943850287122169870) (lf 65426780905495) (lf 3162419)) (node (lf 30238247673863) (lf 12685058197) (lf 57731273482279) (lf 3375473)) (node (lf 1286173) (lf 1531963) (lf 134706483716275) (lf 16241590296)) (node (lf 127005338427527) (lf 12953551032) (lf 974943) (lf 11677491246))) (node (node (node (lf 95118293049483) (lf 136355146301546) (lf 95118293049483) (lf 95118293049483)) (lf 35737416622121) (lf 66526426882073) (lf 3506491)) (node (lf 118209782161559) (lf 101717107957927) (lf 66527500755017) (lf 3219847)) (node (lf 86441664369572614550765582) (lf 1548349) (lf 8121147495) (lf 16241623068)) (node (lf 12416589993) (lf 14430036103) (lf 3260675) (lf 126456051843126)))) (node (node (node (node (lf 89070240874630) (lf 12885729344) (lf 89070240874630) (lf 89070240874630)) (lf 129204361715851) (lf 1630351) (lf 3391773)) (node (lf 3422724115) (lf 32439284441139) (lf 990912328639266970) (lf 3457357)) (node (lf 1269787) (lf 66524816023605) (lf 1062978719843958954) (lf 12214255632)) (node (lf 417827) (lf 106115557073053) (lf 136904768684216) (lf 11678277678))) (node (node (node (lf 1122313) (lf 119861129461846) (lf 1122313) (lf 1122313)) (lf 11879686285) (lf 2007251) (lf 3211559)) (node (lf 29139004497941) (lf 3825639475) (lf 13060754226330580041762) (lf 3359079)) (node (lf 102815008792731) (lf 106115288703129) (lf 7449960551) (lf 10939990040)) (node (lf 30239724216359) (lf 1581121) (lf 68727329366109) (lf 15704809578))) (node (node (node (lf 10403029131) (lf 15704342629) (lf 10403029131) (lf 10403029131)) (lf 97318524510351) (lf 103367511432038939215052822) (lf 3326259)) (node (lf 47830836371475) (lf 31339772796951) (lf 108203214782563847118569510) (lf 3482023)) (node (lf 846763051944411276) (lf 11584834534455804051498) (lf 1099011914909499570) (lf 10469269532)) (node (lf 8486322021408760414342) (lf 614467) (lf 778303) (lf 126455514972206))) (node (node (node (lf 17043571204107) (lf 16912449648) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446959) (lf 16711885015) (lf 3408193)) (node (lf 100615985488007) (lf 828762948696850582) (lf 108807751456828358694338600) (lf 3441021)) (node (lf 10671571094) (lf 68723839311931) (lf 7986798647) (lf 10940039198)) (node (lf 15637881001) (lf 7047028807) (lf 3350935) (lf 136351656640566))))) (node (node (node (node (node (lf 155655) (lf 119859250413626) (lf 155655) (lf 155655)) (lf 58827831877675) (lf 12175328511995280900106) (lf 3547567)) (node (lf 25840603750407) (lf 35737416572945) (lf 16711884953) (lf 3547567)) (node (lf 7895918115861830975622) (lf 1515577) (lf 61030211084363) (lf 3408255)) (node (lf 18144022470673) (lf 68723570860061) (lf 66528306077753) (lf 10603749406))) (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 1417261) (lf 14698602707) (lf 3440927)) (node (lf 5570453523) (lf 100617462112403) (lf 1810651) (lf 3490135)) (node (lf 32437539397643) (lf 66524279021593) (lf 68726792478797) (lf 14630469648)) (node (lf 1859747) (lf 9298010295745849426076) (lf 2072763) (lf 12885426211))) (node (node (node (lf 92919001325703) (lf 16242098262) (lf 92919001325703) (lf 92919001325703)) (lf 1433647) (lf 2007261) (lf 3326251)) (node (lf 10537345173) (lf 7852171285) (lf 133056612294818) (lf 3359083)) (node (lf 120407060603019) (lf 136902151184537) (lf 62129722695729) (lf 10201096216)) (node (lf 88859811084653856798556166) (lf 96718788228421268288241696) (lf 14020102025498287898684) (lf 16643981347))) (node (node (node (lf 11476885643) (lf 128658296356966) (lf 11476885643) (lf 11476885643)) (lf 96768768688270) (lf 118761685926038) (lf 3506487)) (node (lf 87421443301523) (lf 65424633258023) (lf 127558852821190) (lf 3375481)) (node (lf 990895282651824268) (lf 12685107379) (lf 139104933028083) (lf 105563585773596)) (node (lf 7046766631) (lf 1459221259950293058) (lf 8658034801) (lf 138550143057966)))) (node (node (node (node (lf 9518817198302440800262) (lf 12483166266) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 90068884478223274941366282) (lf 128657491845258) (lf 3178773)) (node (lf 11745222795) (lf 106114751783085) (lf 51133398212635) (lf 3342661)) (node (lf 84628054252200188107210760) (lf 35737953558569) (lf 13355938164705535475754) (lf 3539327)) (node (lf 35736342749201) (lf 68723570745373) (lf 113643749955258445145505848) (lf 126454441230366))) (node (node (node (lf 11208302727) (lf 827459) (lf 11208302727) (lf 11208302727)) (lf 7315234859) (lf 14698569875) (lf 3178789)) (node (lf 10403111059) (lf 133603213631667) (lf 16980353181) (lf 3490139)) (node (lf 32437673615371) (lf 101717107974297) (lf 62129722466349) (lf 917520)) (node (lf 1417379) (lf 4362592287) (lf 1925339) (lf 14362001443))) (node (node (node (lf 1812062219) (lf 126458467762266) (lf 1812062219) (lf 1812062219)) (lf 61026184060943) (lf 48934106488855) (lf 3457327)) (node (lf 17044108140551) (lf 12685090997) (lf 958565) (lf 3506539)) (node (lf 120407194820747) (lf 9150418326558640242840) (lf 13577380161132323209264) (lf 126454038577176)) (node (lf 127005875314855) (lf 106115557171377) (lf 1056863) (lf 100067235512366))) (node (node (node (lf 24740957921293) (lf 138553901154406) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622125) (lf 1777753) (lf 3391803)) (node (lf 100615985504407) (lf 93696104730989123407855638) (lf 127008761233574) (lf 3473785)) (node (lf 17044242358287) (lf 12550824091) (lf 16980582645) (lf 126454307012636)) (node (lf 11879653543) (lf 56630687883271) (lf 3187075) (lf 117659958689846)))) (node (node (node (node (lf 1204363) (lf 12885450816) (lf 1204363) (lf 1204363)) (lf 129204361732267) (lf 12249124504285601153036) (lf 3424537)) (node (lf 11745353871) (lf 105564995961000) (lf 12765570287405265141786) (lf 3162443)) (node (lf 972878684850667668) (lf 66524279136297) (lf 15772442795) (lf 286736)) (node (lf 35736342700049) (lf 139101174472891) (lf 136905574121656) (lf 136350046027806))) (node (node (node (lf 11208417415) (lf 1982531) (lf 11208417415) (lf 11208417415)) (lf 12684992683) (lf 133605361344659) (lf 3309861)) (node (lf 14161240211) (lf 8929043885775664726162) (lf 1810649) (lf 3260771)) (node (lf 50031738707979) (lf 136902151184567) (lf 7584211051) (lf 85772107743256)) (node (lf 1482925) (lf 4228309039) (lf 2072701) (lf 15435874339))) (node (node (node (lf 5033385995) (lf 136354072559706) (lf 5033385995) (lf 5033385995)) (lf 91277957943850287122137102) (lf 103367511432038939215151174) (lf 3195187)) (node (lf 47830433718279) (lf 16443220149) (lf 57731273252903) (lf 3408241)) (node (lf 85837127663781805736280084) (lf 33539064487963) (lf 134706483585203) (lf 136349643374616)) (node (lf 127005875298439) (lf 12953551024) (lf 974911) (lf 117659421818926))) (node (node (node (lf 10470137994) (lf 138554169589866) (lf 10470137994) (lf 10470137994)) (lf 26941189333009) (lf 66526426767385) (lf 3522875)) (node (lf 100615985488019) (lf 101717107957911) (lf 66527500754985) (lf 3375485)) (node (lf 86441664369572064459407374) (lf 35738222026805) (lf 8121147479) (lf 136349911810076)) (node (lf 11879653513) (lf 15503777927) (lf 3285391) (lf 128655075131446)))) (node (node (node (node (lf 1105927) (lf 126456722931776) (lf 1105927) (lf 1105927)) (lf 8633913991695816810658) (lf 13624729743) (lf 3490077)) (node (lf 1812127763) (lf 32439284424723) (lf 1810525) (lf 3359063)) (node (lf 32437673631771) (lf 66524279119897) (lf 1941613) (lf 12482723856)) (node (lf 811043) (lf 139101174472877) (lf 1121530463204868280) (lf 12214255651))) (node (node (node (lf 13745036271623) (lf 14362124374) (lf 13745036271623) (lf 13745036271623)) (lf 15906250925) (lf 1728661) (lf 3309863)) (node (lf 1243022086067363858) (lf 4094074931) (lf 13060772240729089523746) (lf 3424615)) (node (lf 120407194837147) (lf 136902151184565) (lf 7449960495) (lf 95667712540696)) (node (lf 30239321546759) (lf 35738222010417) (lf 68727329235005) (lf 917539))) (node (node (node (lf 13624254603) (lf 917605) (lf 13624254603) (lf 13624254603)) (lf 97318524477583) (lf 103367511432038389123694614) (lf 3359031)) (node (lf 30238650327047) (lf 65424767508531) (lf 108203214782563297027211302) (lf 3539313)) (node (lf 990878240020267148) (lf 11584834534455804051482) (lf 2007157) (lf 10940022812)) (node (lf 8486322024707295297670) (lf 680003) (lf 14093888997944969642046) (lf 128654538260526))) (node (node (node (lf 25839664226315) (lf 16644980856) (lf 25839664226315) (lf 25839664226315)) (lf 62125695688721) (lf 14564384921) (lf 3440961)) (node (lf 118208171532423) (lf 101167352135846) (lf 136904835915945) (lf 3473789)) (node (lf 10671571086) (lf 33539064504349) (lf 7986667575) (lf 95668115193886)) (node (lf 1400875) (lf 12101532535098123534344) (lf 3416479) (lf 138550679928886))))) (node (node (node (node (node (lf 548871) (lf 12483076154) (lf 548871) (lf 548871)) (lf 32438747488267) (lf 15772377291) (lf 3383707)) (node (lf 9961448974183116652550) (lf 62126769446953) (lf 16711884953) (lf 3178821)) (node (lf 7896026202252887867526) (lf 35737953558581) (lf 59930565173291) (lf 3441023)) (node (lf 35736342749213) (lf 68723839311925) (lf 113643749955258445950943320) (lf 117658348077086))) (node (node (node (lf 4765048839) (lf 138551351017536) (lf 4765048839) (lf 4765048839)) (lf 3288703019) (lf 16309215443) (lf 3473695)) (node (lf 10134659219) (lf 133602945179827) (lf 14832853149) (lf 3359067)) (node (lf 50031738724379) (lf 94298575369917379513745432) (lf 68726792478765) (lf 827408)) (node (lf 434217) (lf 4362592315) (lf 1990891) (lf 12886237248))) (node (node (node (lf 11275411590) (lf 136353804124246) (lf 11275411590) (lf 11275411590)) (lf 26941189349391) (lf 1810581) (lf 3359023)) (node (lf 12147990677) (lf 12416622771) (lf 827491) (lf 3391851)) (node (lf 102815008776339) (lf 136901614182553) (lf 13577380161132323242088) (lf 117657945423896)) (node (lf 88859811120682653817520134) (lf 96718788228421268288176160) (lf 1139544861982818492) (lf 16644333688))) (node (node (node (lf 13624369291) (lf 15435956326) (lf 13624369291) (lf 13624369291)) (lf 96768768655502) (lf 972895731106496662) (lf 3522871)) (node (lf 100615582834835) (lf 65424633258007) (lf 127558852821158) (lf 3408249)) (node (lf 1302559) (lf 12685107371) (lf 16712114419) (lf 117658213859356)) (node (lf 3825606697) (lf 1630279) (lf 8658034753) (lf 102266795671606)))) (node (node (node (node (lf 1138823) (lf 16241868858) (lf 1138823) (lf 1138823)) (lf 90068884532266470469812234) (lf 6241755211) (lf 3227925)) (node (lf 96217938911367) (lf 106114751783081) (lf 12765570287955625001034) (lf 3293511)) (node (lf 119309428007063) (lf 35737953558553) (lf 13355938164705535279146) (lf 10200743952)) (node (lf 18143888220177) (lf 106115557187765) (lf 113643749955257345633878072) (lf 128653464518686))) (node (node (node (lf 10134610055) (lf 15435874371) (lf 10134610055) (lf 10134610055)) (lf 4094042157) (lf 133605361377491) (lf 3195173)) (node (lf 12013723795) (lf 133602945163411) (lf 6376087639) (lf 3318163)) (node (lf 50029859659787) (lf 136901614297269) (lf 16913375466) (lf 1982480)) (node (lf 1482915) (lf 4228341815) (lf 1925307) (lf 14362632278))) (node (node (node (lf 2885804043) (lf 128657491050586) (lf 2885804043) (lf 2885804043)) (lf 61026049810447) (lf 65426915254295) (lf 3506479)) (node (lf 30238650343447) (lf 12416622741) (lf 1892455) (lf 3539307)) (node (lf 120409073901723) (lf 9150449853405433495704) (lf 16443662563) (lf 128653061865496)) (node (lf 100617059360903) (lf 106115490054320) (lf 1056831) (lf 102266258800686))) (node (node (node (lf 42333143965709) (lf 15704391786) (lf 42333143965709) (lf 42333143965709)) (lf 26941189365777) (lf 66526426882121) (lf 3440955)) (node (lf 118208171548823) (lf 93696104730989123407757334) (lf 1908841) (lf 3506553)) (node (lf 86441664369572614550798358) (lf 12550758555) (lf 139104933028021) (lf 128653330300956)) (node (lf 12416524455) (lf 12027736542807803314182) (lf 3195139) (lf 119858981978166)))) (node (node (node (node (lf 1335435) (lf 117660629778496) (lf 1335435) (lf 1335435)) (lf 102816082649227) (lf 1663175) (lf 3490073)) (node (lf 10035244966473436872716) (lf 105564995944616) (lf 121510733373595) (lf 3244363)) (node (lf 972878684850667656) (lf 66524279136281) (lf 129207851638955) (lf 1335312)) (node (lf 319523) (lf 106115557138589) (lf 136905573990584) (lf 138549069316126))) (node (node (node (lf 13355901063) (lf 16643981379) (lf 13355901063) (lf 13355901063)) (lf 11611234445) (lf 1777875) (lf 3326245)) (node (lf 14161436819) (lf 8929061900174174208146) (lf 1802456) (lf 3309923)) (node (lf 87421711769747) (lf 136901614297257) (lf 7584211047) (lf 86871619387416)) (node (lf 98967590600866) (lf 4228309023) (lf 70926889492573) (lf 15436374118))) (node (node (node (lf 5033517067) (lf 138553095848026) (lf 5033517067) (lf 5033517067)) (lf 91277957943849737030778894) (lf 103366625961301253300994070) (lf 3277107)) (node (lf 47832447000599) (lf 1499191) (lf 108203214782563847118798918) (lf 3441009)) (node (lf 85837127663781805736280076) (lf 33539064422427) (lf 16309313747) (lf 138548666662936)) (node (lf 6715398561535624495238) (lf 12953518256) (lf 909407) (lf 119858445107246))) (node (node (node (lf 11543879818) (lf 1982576) (lf 11543879818) (lf 11543879818)) (lf 62125695688745) (lf 1777879) (lf 3350935)) (node (lf 118208171532435) (lf 101717107859607) (lf 66528037642313) (lf 3391869)) (node (lf 87421577519247) (lf 35738222026797) (lf 8121147447) (lf 138548935098396)) (node (lf 15637815465) (lf 127008023044231) (lf 3293443) (lf 12214730806)))) (node (node (node (node (lf 2617319431) (lf 128655746220096) (lf 2617319431) (lf 2617319431)) (lf 8633859947400709554314) (lf 13557612686) (lf 3522845)) (node (lf 3422740499) (lf 11289650596080848748562) (lf 68725718605901) (lf 3408215)) (node (lf 50029859676187) (lf 35737953443865) (lf 68727060930667) (lf 12885426192)) (node (lf 1368227) (lf 9298023808194401697964) (lf 2072819) (lf 12215148598))) (node (node (node (lf 40133315338247) (lf 126458199326806) (lf 40133315338247) (lf 40133315338247)) (lf 12684992653) (lf 1810649) (lf 3326247)) (node (lf 1243022086335799314) (lf 7852171315) (lf 133606435250403) (lf 3457383)) (node (lf 102814874558611) (lf 136901614280857) (lf 7449927727) (lf 100065759117336)) (node (lf 30239724199943) (lf 35738222010401) (lf 14020102025498824900700) (lf 1335408))) (node (node (node (lf 10403045515) (lf 1982565) (lf 10403045515) (lf 10403045515)) (lf 96218744414351) (lf 118211661586583) (lf 3408183)) (node (lf 47830836371463) (lf 65424767508519) (lf 128108608643271) (lf 3178869)) (node (lf 990895282651873428) (lf 11584834534455803985946) (lf 68727597867061) (lf 95667980976156)) (node (lf 1384489) (lf 811075) (lf 8658067577) (lf 11677859886))) (node (node (node (lf 25839664226311) (lf 16913416316) (lf 25839664226311) (lf 25839664226311)) (lf 35737416605713) (lf 136903762043033) (lf 3473729)) (node (lf 118209782210711) (lf 101167352135830) (lf 15638249640) (lf 3539325)) (node (lf 10671538318) (lf 68723570860085) (lf 2039929) (lf 100066161770526)) (node (lf 32438747504683) (lf 1663051) (lf 3449251) (lf 105565599039546))))) (node (node (node (node (node (lf 155659) (lf 126456320278586) (lf 155659) (lf 155659)) (lf 58827831894059) (lf 14698504331) (lf 3244303)) (node (lf 96217938911371) (lf 62125695639569) (lf 1794139) (lf 3195205)) (node (lf 1253401) (lf 31339772813337) (lf 59930564976683) (lf 3473791)) (node (lf 18144022437905) (lf 68723839311901) (lf 113643749955258445950943288) (lf 119857371365406))) (node (node (node (lf 9597689991) (lf 14362001475) (lf 9597689991) (lf 9597689991)) (lf 4094009387) (lf 14430134419) (lf 3490079)) (node (lf 10403094675) (lf 102816485367955) (lf 2072797) (lf 3391835)) (node (lf 32437673615379) (lf 94300641405253634983526424) (lf 68727060930637) (lf 15435874320)) (node (lf 10773348927599370633250) (lf 4362592311) (lf 1990875) (lf 548899))) (node (node (node (lf 1138699) (lf 138552827412566) (lf 1138699) (lf 1138699)) (lf 61026184060971) (lf 1098999269854691476) (lf 3408175)) (node (lf 1237015) (lf 12685058227) (lf 860261) (lf 3441003)) (node (lf 120407194820755) (lf 7084382990303170461848) (lf 111225898279995991999184944) (lf 119856968712216)) (node (lf 100617059377319) (lf 96718788228421268019740704) (lf 1056887) (lf 16912449571))) (node (node (node (lf 13624500363) (lf 16242229350) (lf 13624500363) (lf 13624500363)) (lf 96218677297294) (lf 118761685827734) (lf 3211577)) (node (lf 118207768879251) (lf 65424633159703) (lf 1044962122311188646) (lf 3424633)) (node (lf 18144022454295) (lf 12685107355) (lf 136905641320629) (lf 119857237147676)) (node (lf 7046832169) (lf 56630687899719) (lf 8657969217) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 136351925076026) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 7315497035) (lf 3293461)) (node (lf 10671480967) (lf 97318457409704) (lf 12765570287955625000986) (lf 3408201)) (node (lf 828746454143238280) (lf 66524816023607) (lf 13355938164155175485482) (lf 10469212176)) (node (lf 35736342732825) (lf 106115557187757) (lf 136904835801273) (lf 10604118046))) (node (node (node (lf 11208351879) (lf 15704342595) (lf 11208351879) (lf 11208351879)) (lf 7315365933) (lf 120410953375891) (lf 3227941)) (node (lf 14161207443) (lf 6863008549520194945170) (lf 6376087583) (lf 3514795)) (node (lf 50031738740763) (lf 106115288719529) (lf 15906717868) (lf 16643981328)) (node (lf 1417385) (lf 4228341807) (lf 1794235) (lf 14630469667))) (node (node (node (lf 5033287691) (lf 14630649946) (lf 5033287691) (lf 5033287691)) (lf 91277957943850287122169894) (lf 65426781003799) (lf 3522863)) (node (lf 47830836387863) (lf 16443187381) (lf 65427989127267) (lf 3285391)) (node (lf 8043618171440365453450) (lf 9150449853405299277976) (lf 16443662515) (lf 10201464856)) (node (lf 127005875364007) (lf 106115490054320) (lf 974959) (lf 105564793733166))) (node (node (node (lf 42334217707533) (lf 16242262122) (lf 42334217707533) (lf 42334217707533)) (lf 62125695688749) (lf 48934106505241) (lf 3473723)) (node (lf 100615582834823) (lf 93696104730988573316399126) (lf 66528037642343) (lf 3187075)) (node (lf 86441664369572614550798350) (lf 846779546229620890) (lf 16712114357) (lf 10469900316)) (node (lf 15637749927) (lf 15503909063) (lf 3227907) (lf 12214640694)))) (node (node (node (node (lf 1335443) (lf 119859653066816) (lf 1335443) (lf 1335443)) (lf 129205167055019) (lf 1663119) (lf 3522841)) (node (lf 1204243) (lf 1466419) (lf 14698504347) (lf 3342667)) (node (lf 972878684850651272) (lf 35737953542169) (lf 15772246187) (lf 11677319184)) (node (lf 352291) (lf 139101174472885) (lf 1121530463204868280) (lf 11677319203))) (node (node (node (lf 13356032135) (lf 16912449603) (lf 13356032135) (lf 13356032135)) (lf 12685025453) (lf 1810643) (lf 3162407)) (node (lf 15944596496403) (lf 1482805) (lf 1859683) (lf 3342691)) (node (lf 87421711769739) (lf 136901614297241) (lf 7584210991) (lf 10200834072)) (node (lf 1368103) (lf 4228243487) (lf 70926889492541) (lf 15704342563))) (node (node (node (lf 9597722763) (lf 15435874405) (lf 9597722763) (lf 9597722763)) (lf 97318524510375) (lf 103367511432038939215151126) (lf 3309875)) (node (lf 30238650327059) (lf 31339772796967) (lf 108203214782563847118798886) (lf 3457393)) (node (lf 121508719730843) (lf 32439015923739) (lf 16309313715) (lf 86871887822876)) (node (lf 8486285992611741450374) (lf 581699) (lf 909375) (lf 11677769774))) (node (node (node (lf 1171471) (lf 16643981424) (lf 1171471) (lf 1171471)) (lf 35737416622097) (lf 16711885015) (lf 3375425)) (node (lf 118209782145171) (lf 100617327796375) (lf 66528037642281) (lf 3416479)) (node (lf 87421510402190) (lf 35738222026781) (lf 7986798679) (lf 10603487262)) (node (lf 12416524425) (lf 126458200121478) (lf 3326211) (lf 16241836086)))) (node (node (node (node (lf 1543626759) (lf 12885819456) (lf 1543626759) (lf 1543626759)) (lf 8633913990596238000266) (lf 1728595) (lf 3359007)) (node (lf 5570224147) (lf 11289668610479358230546) (lf 68725718605853) (lf 3424599)) (node (lf 32437539397651) (lf 66524816023593) (lf 62129722712141) (lf 548880)) (node (lf 1400995) (lf 9298023808194401697948) (lf 2072811) (lf 12482723875))) (node (node (node (lf 22541666230281) (lf 128657222615126) (lf 22541666230281) (lf 22541666230281)) (lf 15906349229) (lf 2007257) (lf 3375401)) (node (lf 99516071190675) (lf 4094107701) (lf 128658297348258) (lf 3178857)) (node (lf 120407060603027) (lf 106115288604825) (lf 62129856946281) (lf 102264782405656)) (node (lf 56628540203047) (lf 35737953509409) (lf 14020102025498824900668) (lf 1982499))) (node (node (node (lf 11476787339) (lf 16643981413) (lf 11476787339) (lf 11476787339)) (lf 792729753094504590) (lf 118761685926086) (lf 3424567)) (node (lf 47832447049751) (lf 65424767508503) (lf 128108608643239) (lf 3342709)) (node (lf 990895282651873420) (lf 11584834533905444192282) (lf 1675405039932047412) (lf 100066027552796)) (node (lf 3288670247) (lf 598083) (lf 8658067569) (lf 16241770542))) (node (node (node (lf 25840603766799) (lf 138555109113976) (lf 25840603766799) (lf 25840603766799)) (lf 62126769446957) (lf 2040025) (lf 3506497)) (node (lf 118209782145159) (lf 101167352037526) (lf 16644907176) (lf 3359103)) (node (lf 87421510402190) (lf 33539064438813) (lf 66528440393833) (lf 102265185058846)) (node (lf 25841543503883) (lf 58829979623499) (lf 3482023) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x220613d82890f9d 0x220438b82790e39 0xf5c1ee84d49103 0x6540cd84d69107) (w 0x13562b884d4910b 0x221e43285370fb1 0x221c29a853d0fb9 0x222603f8250910f)) (q (w 0x187a445c7010d71 0x223633b861f8e02 0x1ba4324488f82da 0x224e38086769123) (w 0x19fa340c6030d01 0x225631383c70c02 0x1b5244bc6e90dcd 0x152c44cc6e70dd2))) (q (q (w 0x227614483c69137 0x1f2a44fc7010c89 0x1612450c3a9074e 0x201a451c4ef0ae2) (w 0x176a452c84b025e 0x1b8a453c6050dfe 0x1c0437f48a98e02 0x22b638086689157)) (q (w 0x1b8a457c5ff0d79 0x224c32248ab9156 0x22a6454865a8c8b 0x13fa458c30305f9) (w 0x1c0436848b383de 0x18a245bc6ff116b 0x1abc30448b98c06 0x22ee10b82668c13)))) (q (q (q (w 0x228a45ec1bf049d 0x227c368489b9136 0xf1a460c24f117f 0x1c242ed48c384f2) (w 0x176c301870a918b 0x1b6431246298c52 0xddc3b748c78c96 0x232e06382fc9193)) (q (w 0x992466c3af0f9d 0xed43c048cf8126 0xe9c3f248d18fce 0x15cc41e48d3874a) (w 0x14e443248d58ae2 0x15dc42248d78a66 0x5ba46ac8d510d2 0x15cc3e948d9825e))) (q (q (w 0x15ec3fc48db8fc2 0x15d43f548dd8ae6 0x1fc246ec8dd108a 0x21a246fc5710aea) (w 0x237e46f87f90af2 0x1f32470c20704a1 0x1c9a471c3a9074a 0x1942472c72107de)) (q (w 0xa7431586518dde 0x3f40bf48e7834e 0x23ae18782e891d3 0x1914476c3790781) (w 0x23be1d78279049e 0x17742ae837d0b7d 0x9d427b854691e3 0x1ae645a86b891e7))))) (q (q (q (q (w 0x22d62c588990a8d 0x14e42ee851d09de 0xb1415748f58ae2 0x23e6456867691ef) (w 0x1392306c6e10c19 0x11f42cc48fb839e 0x23f619c81b488fb 0x1faa47fc0ed02f9)) (q (w 0x24060bc80eb01da 0x62481c09302f5 0x24c3e549058f5a 0x24261d283c4920f) (w 0x19e2485c5fd0cbd 0xf14486c6f50dee 0x24462568786921f 0x1a92489c3ad0efd))) (q (q (w 0x180433846a58e02 0x245e37b866a922b 0x245435549198c42 0x1ec63d88018922b) (w 0x211a48dc6a50de5 0x6248ec855095a 0x1e9400c491f8f92 0x248e3d080189243)) (q (w 0xe8a492c135026e 0x249e1e883d5046e 0x18d41f185f90d15 0x24ae25384b49253) (w 0x24aa382c7050bb5 0x8ec1e9492d8902 0x23f619f88fc925f 0x1ec2498c0930fa9)))) (q (q (q (w 0x17fc32549338112 0x24de33e8253126b 0x211a49cc30305d9 0x205249dc7950962) (w 0x1fb249ec7810962 0x6249fc7eb095a 0x196a4a0c1470296 0x22a417649438e02)) (q (w 0x251e4a18676928b 0x1804331494985da 0x1a7a331c62705da 0x1164311869f8dd2) (w 0x1a6e380869a8c47 0x252e423857310fd 0x25362a586030db5 0x253e1d283b10f01))) (q (q (w 0x254640a857b0fcd 0x254e3be857b0f09 0x1c1a4aac79d0031 0x192e2ed864b0db2) (w 0x3ac087495784a6 0x180c32749598662 0x2576108826292b7 0xe6c4afc28b07a5)) (q (w 0x1fac187884492c3 0x73c1804963902a 0x1bd637b86f492cb 0x6d2300c6010c4d) (w 0x1bc4316462783de 0x5ea4b3c1a70cce 0xa2c0da49698112 0x25b63e487e312d7)))))) (q (q (q (q (q (w 0x1f943ce838f11f9 0x25be04982628f3b 0x23f41d9828b0f99 0x19523d0c7a10fca) (w 0x17ce318829f0be6 0x18c64b6828d0fc5 0xf8a3d6c7ad0369 0x1f240da48fd8d0a)) (q (w 0x20042b9880e8f93 0x1e142b9879292db 0x69c2fc863492e3 0x18d6043817a8bf3) (w 0x24841d981490f9e 0x5e24b9c7fd0fce 0x25de0a2897581c6 0x25aa4b9c7fd12e6))) (q (q (w 0x159c313496b851a 0x189e0ce85950b32 0xc024bcc0891241 0x1ec24bdc19d0342) (w 0x25f60a68149028a 0x5fa4bfc21704c1 0x1f3a4c0c149010e 0x24c0bf49838766)) (q (w 0x1f9c2ba8822930b 0xd6c48b865c930f 0xf124c5c2ef1313 0x1bdc3534937926e) (w 0x136234ec69d131b 0x1a824c7c5fd0d76 0x1a8622c84d9115e 0x6d2448c8910cbd)))) (q (q (q (w 0x16542cc82d303ea 0x177c3a74991846e 0x68417d49938eaa 0x12144c88995833a) (w 0x264619883d107aa 0x265e3bd84b10fa5 0x12d24ccc2c705f5 0x1f324cdc117088a)) (q (w 0x1dfa4cec77b0762 0x26764ce83b7075e 0x26540e7899912d5 0x2564220899a92d7) (w 0x24443c249598662 0x12c425788389223 0x14cc3c649119222 0x73c27449958f1e))) (q (q (w 0x267e0e782669337 0x26861bc83770ee9 0x176c1e288930dfd 0x201c1bb876a8dff) (w 0x1dc41bb880c9127 0x26962d487909347 0x20824d3c5a91041 0x12bc42949a98b4a)) (q (w 0x13bc26c49ab8f26 0x26be3c5878f135b 0x22561d5889502e1 0x13bc4d786b90a95) (w 0x26be3c5878f0a6a 0x624b3c967064d 0x25ec00c47998f32 0x1e4c2b889ae92f7))))) (q (q (q (q (w 0x22c10a8262935f 0x94c46381709363 0x6740eb49b3876e 0x14e429a886c83af) (w 0xb242a782b4936b 0x26e62bb8842936f 0x201c3c5811b0ed5 0x1c2635787089377)) (q (w 0x1b5a314c62902e1 0x14ec3ee49bd8bfe 0x14cc3ed49bf90da 0x1b0a4dfc9bf0a6e) (w 0x22642c546c38e02 0xd7244cc5450e03 0xd224e0c383040e 0xd2a1a4c34d0362))) (q (q (w 0xf1a1a6c1af0366 0x24341e149c384ee 0x1fb40df884a938b 0x272616583a2938f) (w 0x1b8a4e5c6e30b15 0x17f437c49cd915a 0x62373c6e70b82 0x226237cc0fb01ea)) (q (w 0x172c44cc51d09de 0x1bd437249cf8baa 0xf0c47c835a8dcb 0x2246448825493a3) (w 0x18ac4e9c6ef0bd1 0x8244eac1a70016 0x81c12a42018402 0x94432283c48413)))) (q (q (q (w 0x17ac2f4800a93af 0x17ae37a86d28bd3 0x22a42c549d98b86 0xfdc20e48a985da) (w 0x87a4eec40713b7 0x1bdc32349df8462 0x9924f1c66b13c3 0x1d4a4f2c26713be)) (q (w 0xd724f3c30d061e 0xde41e188f991f2 0x1f824f4c5d90b96 0x19ca4f5c80f040e) (w 0x68c26046038c06 0x19ce45686f28983 0x162a4f6c08f02f9 0x17fc33e49ef89de))) (q (q (w 0x172c1bb89d093e3 0x27c436b49f38bb2 0x1c06380854a8daf 0xbaa4f8c30f0f01) (w 0x1b224fac3c3128e 0x27e633789f78db2 0x27ee119823704c5 0xd724fec1eb04c5)) (q (w 0x1b124fcc50d13f2 0x180c1ac49ff8dee 0x22fe45f82509403 0x143c12889e10d89) (w 0xba2362c5d90baa 0x1bbc34949e1837e 0x280e25184b48d27 0x281604780930f31))))))) (q (q (q (q (q (q (w 0x22762ec85cb1139 0x281e3ee82770e55 0x281a504c24304f2 0x172c4f74a079102) (w 0x6dc1764a0b8ba2 0x283e28e85c2941b 0x205c508c5a71041 0x285640a84ad1427)) (q (w 0x5fa50bc3151045 0x118a50cc08f0066 0x642178a1b88ea 0x1e042578817080e) (w 0x205a50ec7a502fe 0x1e0449084af080e 0x119a50fc0fd01ee 0x288650d8435082a))) (q (q (w 0x11a250fca15143e 0xdc511c467086a 0x107450a8a1f0066 0x152250fc037005e) (w 0x1ba435d4a258a3a 0x75c0f682fc8d77 0x285407e8a1a944f 0x2cc4bc817c9453)) (q (w 0x285407e8a1f1452 0x28b61f7841c9457 0x28ac0bf842712f1 0x287c50a80fd1452) (w 0x28a623a8a02943f 0x287c3c084af102e 0xe0c3b14a1f942a 0x28be2318a149457)))) (q (q (q (w 0x764518c06313f9 0x117c1f7817b03b6 0x28bc07a86f912f2 0x285423a8a1f0f4a) (w 0x284440b84af0f02 0xcc01b8460945f 0x118650a8475145e 0x28be019803708d1)) (q (w 0x25e2519c42d1041 0x28c40bf4979811e 0x117449081db03b2 0x25e420e803707de) (w 0x109c40b84af0f02 0x287c50a87a50846 0x1be450e445d88c2 0x16bc40b84af0f02))) (q (q (w 0x145c033821f06da 0x117450a87a504c6 0x76c0ec81af03d6 0x287c50a87a507de) (w 0x27f40ec4461806e 0x106c23041db83b6 0x11d422f446188ba 0x10be2308a15085e)) (q (w 0x287637c842708d1 0x10bc40b84af0f02 0x1174030801908c2 0x205a518ca150f4a) (w 0x2852217c4af085e 0x1e9400c8461143a 0x28742178780943b 0xa52217c7a50032))))) (q (q (q (q (w 0x98c1a38a1d8366 0x7bc27f81d50b2a 0x109421c84c309c6 0x76c0bf845f01da) (w 0x205c23a84af0f02 0x28543d28409080e 0x19c5188461143e 0x76e22e842f00ca)) (q (w 0x28bc1a3c43508cd 0x76c0198461142a 0x135c282854683b7 0x1674410442f849e) (w 0x12b4510881488bb 0xfc42344461902e 0x287e2118a1a8a0b 0x1182510c4311041))) (q (q (w 0x6bc1a744619422 0x28c610387fc945f 0x1072519ca3308d1 0x28d624c8941011e) (w 0x28d420e842b12f1 0x11843d28a33127a 0x107451089788857 0x1e0423084ad102a)) (q (w 0x11a42158817095e 0x10ac40b84ad102a 0x10ac21b84688857 0x12b4251881688c3) (w 0x10ae2158461102a 0x151c12784d10a15 0x17fc36886470d92 0x19ac33786050bf6)))) (q (q (q (w 0xe0c28e835d0cd2 0x81c2ec85d50b96 0x17ee22e882488c3 0xc04334c0b102f1) (w 0x118644084608cd7 0x1f3a364c4710b11 0x6bc148446188c2 0x109441042918526)) (q (w 0x279423042939436 0x1e9440d83f7001a 0x118640e87fd03b6 0x209423083f31281) (w 0x4ec3b185a10b56 0x205c0bf8119029a 0x207c1498815095a 0xa4e21587a50832))) (q (q (w 0x24f42578a1f102d 0x1ff2149c2930f02 0x13b42cc442b934e 0x192435e842e88c3) (w 0x18142fe85ff0da2 0xbb432d865f0cc2 0x17442e5831509de 0x10be0df85d90baa)) (q (w 0x16442ca81f909f9 0x206c21788230bfb 0x130c3e7888109d6 0x19c2048267103a) (w 0xa4c06381db0f4a 0x109421c841d103e 0x25e43d286f908be 0x1d0407e87e701ea)))))) (q (q (q (q (q (w 0xa4c257878101da 0x17fe508881708ea 0x172c2a586b909b1 0x2082302c5d50ba2) (w 0x197e2c8865b8aca 0x1662330c60509da 0xa540f886b983ea 0x1af613282670422)) (q (w 0x1f3c44081bf0cc1 0x198640f81db0d7a 0x5ea217c27b085d 0x1f3c13386bd80c6) (w 0x76c3308823085e 0x1e044bc8293018e 0x207c38e8741095e 0x198610c8266885f))) (q (q (w 0x13b4277865f1045 0x1f3c44081bf0c0a 0x206c217881d0cc2 0x207c2ff83e507de) (w 0x3b44bc87e708ea 0x1e0407e86f901ea 0x1e945088817095e 0x76e50a829303b6)) (q (w 0x24ba149c4d10a8d 0x1072217c531047e 0x253432745ff8126 0x1ec425689048c0b) (w 0x197e0f681d68c9f 0x6237cca270601 0x9a41ea47398e72 0xf5416583d28f4b)))) (q (q (q (w 0x2c4e98684925f 0x10401d868587c6 0x634084810b016e 0x250616383d0927b) (w 0x253614c829b13a9 0x624bcc4370969 0x7c41a541a98352 0xc024e9c3d307a2)) (q (w 0x2ac0be49e58556 0x69a50fc17b142b 0x8dc1e849299252 0x27345054a2187aa) (w 0x20042568802939b 0x20e40928764944f 0x20f4256884a9467 0x1f4c25687d4946b))) (q (q (w 0x1d142568746946f 0x28ee24f85c29473 0x213a51ec5cb0a3a 0x5f251fc841095a) (w 0x7e42ca4a418112 0x251c1e34a438b22 0x17cc0d3494785d6 0x12c4067816c8be7)) (q (w 0xa8e15182fc948b 0x1622523c6f70c41 0x1c0a455c5db1156 0xc8c0854a49931a) (w 0x24641ae4a4b807e 0x118a526c11b148a 0x14742844a4f88f2 0xec40b64a518a66))))) (q (q (q (q (w 0x291c3534a53825e 0x1a1621086848d4f 0x291e1d8811b02d9 0x295638681830e65) (w 0x99a52bc3ef08d1 0x7dc02249fd93fa 0x17dc33a869683ef 0x5b252cc00b0806)) (q (w 0x188e1da80df0c46 0x1a8a52dc1eb03ad 0x1c2622c85db0e12 0xf42381c7030bb5) (w 0x1a2c1f14a5d8722 0x297e37985be8d17 0x170a530c3b50f95 0x1abc3514a63921a))) (q (q (w 0x37c1da87088d47 0x2996301870a8e13 0x170a533c5db06be 0x1a0c3324a698ce6) (w 0x176c175870b0ccb 0x29b606a831514d7 0x29be22f803508c5 0x1072538c38306b5)) (q (w 0xc0c1ea4a73806a 0x29de0fc83d494eb 0x75a53cc4790bf9 0x29ee17d82fd0066) (w 0x26741da82ab0f95 0x29fe06f816c94fb 0x135245bc8b70bb5 0xcbc17d44d589de)))) (q (q (q (w 0x2a0e0e584e49503 0xfcc2754a8589f6 0x138c45984ea950f 0x2a26051848e9167) (w 0x1f8a545c12f06bd 0x7bc27e4a8d8b3a 0x1a2634483e2951f 0x1aaa241c4830b29)) (q (w 0x29942ed46ab8d5e 0x2a4606f82ea94cb 0x1f3253eca7d0ef5 0xaac4504a93875a) (w 0x29941ad4a9591c6 0x1dee530877a94cb 0x123a530c371079d 0x117a524c5db1492))) (q (q (w 0x19cc2e04a9787de 0x2a6e19985949533 0xad225fc1a3097d 0x6740ea42b58342) (w 0x130e0d184c283ab 0x86a159c1a10565 0x67c10f421b833e 0x8760cf821c843f)) (q (w 0xac20ecc19d03b1 0x68415742b18342 0x8860cf8220855f 0x26da47bc1a111ed) (w 0xee450349b78342 0x28160448a04940f 0x82a4efc19f13bd 0x178c451420b832e)))))))) (q (q (q (q (q (q (q (w 0x158626585609147 0x832201c3d90805 0x131c27c420d832e 0x157e265855e89f3) (w 0xa7214fc199053d 0x6540e2429d8332 0x70e0ca81c2838b 0x12e21f6c3d707d9)) (q (w 0x66c25d44b98336 0x1e76198879c8977 0x1982529c4af14a5 0x178c4794661810e) (w 0x23b61d288ec91e7 0x1e82475c3a711d5 0xed453f47a18662 0x239e0cc88e694ff))) (q (q (w 0x12d24b5c3cb12d5 0xf6452c4a9d8952 0x23be2f388ee94b3 0x262a468c97311a1) (w 0x17444e74973875a 0x8060cb82009317 0x1a124e7c3b11499 0x15ec384468587b6)) (q (w 0x26be4d7878a8e13 0x294a526c57b14d9 0x17d40054a6d830e 0x17de2fb800a8beb) (w 0x2a2f6c5ed0015 0x17c400545ef8bde 0x17c631581a68017 0x69a315c62d034d)))) (q (q (q (w 0x18cc0d3462d8c5e 0x7a631f81e8834f 0xfea1f1c68707c5 0x1a3c1fd462f8d22) (w 0x104e34c841287f7 0x176a319c70b0bb5 0x1bdc30c45db8e0e 0x184e37486128c33)) (q (w 0x104a317c6e90c5d 0x1abc30a44138db2 0x186e357861a8c2b 0x187230bc6830c2d) (w 0x1bbc358461d8d06 0x18de37786368c7f 0x17b2329c6f10ca5 0x1bc431545ed8de2))) (q (q (w 0xf8e37883e28c57 0x18b22f7c6e10bdd 0x1b3c359462d8dc2 0x2e367800a8d07) (w 0x1a32307c6ad0c1d 0x1ab42fa46878d5a 0x1a2635686888beb 0x190a31ec6750c79)) (q (w 0x19d432c46438cea 0x17de33a85f68cb3 0x620cec19d0031 0x68c00c41ad835a) (w 0x67e0cf80188347 0x620d0c1a10031 0x1ea400c41ab8356 0x1a363bc80188ceb))))) (q (q (q (q (w 0x62347c7b50031 0x1ef400c46918f82 0x1ab63ad80188d33 0x62357c7c50031) (w 0x1c5400c46b18f72 0x4600881b48033 0x6d200ac0150369 0xf7425c4017802e)) (q (w 0x12e61ee84ba836b 0x12e20dac4c50369 0x14dc47944b9898a 0x1ace2f088ec8977) (w 0x29fa367c57511d5 0xebc4e046d98962 0x1ba629b88ee8dc3 0x1c22377c181139d))) (q (q (w 0x11b434446f18962 0x151428e8a8c8def 0x16943ed853909de 0x1c1c28e89d88e0f) (w 0x1c263ee85a50fb6 0x1c22385c91706b5 0x126c254875d0706 0xe8c09b87988e13)) (q (w 0x5ec0be823701f2 0xc0c50283d507a2 0x13bc36a88970b16 0xab43ee85770e0e) (w 0x12d43e5846b054a 0x29f454a83ad0f9e 0x1c1c3ee47158f9a 0x1c2438a85db137a)))) (q (q (q (w 0x16943ed85390fc2 0x15dc51b87cd0fc6 0x1f2a383c7d90fa6 0x1c261d687cf0666) (w 0x17f238ac12514e1 0x1c1e383875b88fe 0x29f41d680fd0f95 0x1bcc51e87dc8ef3)) (q (w 0xd6c48b88ad0e06 0x12a43ae81250706 0x1f643f085710a72 0x1b6c45c8a6c8f53) (w 0x1f6c3d484b48f6b 0x23da3d4c2970b4a 0x1ea42ca87b985e6 0x11d423180ad0ef2))) (q (q (w 0x1f8c2ac87d50e0e 0x12fc2d487cd0b3a 0x262417547078b4a 0x1d7406a81250706) (w 0x111c23184a90fa6 0x23dc39d80a9015a 0xccc1a183030f96 0x1f843e7847f0b2a)) (q (w 0x171c2e685dd0bc2 0xa5c3f187cd0e0e 0x12fc2ac859d0b52 0x12d2223c5a50faa) (w 0x1de621f87078886 0xeec2c34447888e 0x1ef621a89788f53 0x5f2223c5a7088e)))))) (q (q (q (q (q (w 0x440d047c1940a 0xddc1e147c5802a 0x13c427989288fb3 0x13ce453867689e3) (w 0x1522475c8b70a91 0x17d432b48ed8dae 0xe4409c815c91df 0x1c2e385862091e7)) (q (w 0x5ea4bcc66505d5 0x109451b49898232 0x22042a444298852 0x170c48d84909383) (w 0x246e1c1849f024a 0x17409a81d30339 0x273e0be81790602 0x4dc0bd805702b5))) (q (q (w 0x3e407981a293b3 0xf4a4e7c557139e 0x34c49e4a058732 0x13d439d868508e2) (w 0xf543f083030662 0x1c5c27682690b22 0x1f3c3e585450a92 0x1f443eb83a5075a)) (q (w 0xccc4e040d38f2e 0x15ec46d87cb0b2a 0x26f424780d30e06 0x1bec37a86170d4a) (w 0x14742e186fd0de6 0x4941c187dd137e 0x10041ff8a970fa6 0x10dc221849b0fb6)))) (q (q (q (w 0x34e254875d0fc6 0x34c48d851d0fb9 0x1f8c3ed84a90eba 0x29c62128a9681a7) (w 0x24a2069c0d30969 0x1ac05c84f709ea 0x26f40aa81530a8a 0x170c37e86fb0c3a)) (q (w 0xe0c24f8125031a 0xab41f987988c3b 0x27644e785591166 0xeb43e5899d088e) (w 0x18724e7c5a90f9a 0x273c3ae891b07fe 0x1e5c3e887d70e2e 0x169c3ea85a90f9a))) (q (q (w 0x1f7428e89bf0fc2 0x16743f185a50fb6 0xdc424e85c28c3b 0xa042fc83d30d16) (w 0x1c5c27b84f504d2 0x1f5c4e085450a92 0x1b4447887970fa2 0x187438188a70dea)) (q (w 0x1f6c3ee89bf0a3a 0x1f342ce87e30b4a 0x1f842d387d50b52 0x11fc21f873b11b6) (w 0x10f422084350902 0x111c2d280d308ea 0x1f542d487cd0b3a 0x11d454b40d38b4e))))) (q (q (q (q (w 0x169c0698429146e 0x23b41e240d3888e 0x111e2f585be8853 0x1e6230ec4f3078d) (w 0x1c5e00a80170022 0xf9427681b709d1 0x1e5e007814e8ebb 0xbf23eac11d1489)) (q (w 0x22c23ebc2ad01e6 0x147447547db852e 0x22c60f582fa8fc7 0x34c54685df0fb9) (w 0x2314300816c81a7 0x9a41b883d28fbb 0x23ae34083c291b7 0x23b6247869d08ad))) (q (q (w 0x1f7a48dc30307a1 0x238c38440d381a6 0x1a041e447098f9a 0x33c3ee43c98dfa) (w 0x273e017819c9383 0x162253ec2971195 0x61c52246e78dce 0x29de0fa8a7694ff)) (q (w 0x5f2546c0f902f9 0x149c4944a95818e 0x9a42a54a9f8a52 0x2a86181858307aa) (w 0xf541e88237051d 0x1b8c550858a9547 0x2a8637185850da2 0xf4a552c37107a1)))) (q (q (q (w 0x22dc2a24aa7871e 0x2aae2ad85949553 0x2ab61e386d70a95 0x17641c3890f1479) (w 0x47424f848e921f 0x2abe13483d2947b 0xf5411b81f3051d 0x2ac64ac833107a2)) (q (w 0x52559c0ed08c5 0x10342844ab5872a 0xfd4233440d8822 0x2ade33b83c68a13) (w 0x1aca55cc0b105f9 0x242255dc285063e 0x18a2279c37909e6 0xa141e04abd819e))) (q (q (w 0x17042ae8a9f063e 0x16a43ef4abf8b86 0x2b0e22281169583 0xf3a562c0fb08cd) (w 0xdc0ea4ac78666 0xad2564c4e509c6 0x2b2e18082ff058a 0x1422566c0f903a6)) (q (w 0xd0c1ea4acf81fe 0x2b4e1bc83c295a3 0x164a56ac3791211 0x16522b6c56d065a) (w 0xcd42cc4ad7865a 0x159c56b4ad989f6 0x27164e285c095af 0x58a56dc0cd02d9))))))) (q (q (q (q (q (q (w 0xe3c1e74add8472 0x2b861f784e295bf 0x17f22b7c56f0b29 0x1a4c201456b8ad6) (w 0x3dc52b469391fa 0x9fc14285f891fb 0x2b9606f817095c7 0xf42573c2b911cd)) (q (w 0x13b42744ae98666 0x2314355849095d7 0x10c407b846295db 0x2bc6179855895df) (w 0x102a579c43108c5 0x1940bd4af58b4e 0x37c5294af7883a 0x2bee16382ae95f3))) (q (q (w 0x116257ec3fd0839 0xfcc20e4aff87ca 0x2a1e0e98a869603 0x2c0e0e983f309d1) (w 0xfbc23380af152d 0x13ec1a28598960b 0x2c1e2058b00868b 0x5e2584cac10f99)) (q (w 0x24541ae4b0b81e6 0x2c3614b82fa922b 0x1662587c60306b9 0x110c2ca4b118682) (w 0x2c5621f85929627 0x5f258bc2d30b25 0x13bc44d4b1981d6 0x2c6e560899c9137)))) (q (q (q (w 0x2a7a58ec1f509fd 0xc8c2c54b1f8aba 0xc8e2e985cd09ee 0x1702590c125091d) (w 0x2bc0ce4aab9556 0xfc42334b238066 0x23741f788de964b 0x2ca609a8954964f)) (q (w 0x1fe2595c47b08cd 0x18c0cf4b2d8642 0x2cc61c185c2965f 0xd1a599c1fb04c5) (w 0x2a7a282c50507e2 0x289254fc4f509ee 0x4dc5944a258a66 0x298e5318ad49653))) (q (q (w 0x239a59ac6d71449 0xe141e14b378142 0x9c42f84b398632 0x23e456a4b3b84d6) (w 0xc5c1e14b3d86f2 0x544aa431786e6 0x10c452b4b3f802e 0x2d0e0088b3e9683)) (q (w 0x1fd25a2c5a50fed 0x2d145a3c7f30a66 0x1fb42d387f69693 0x2d36045841c9697) (w 0x2d3e4fe81d904cd 0x2d143f94b518432 0x2d4e24f875e968b 0x99a5aac03704cd))))) (q (q (q (q (w 0x9825abc26513be 0x16743fd4b59843e 0x4e40bd4b5b8fee 0x124c34e845296bb) (w 0xe641ca8b3e8d3b 0x2d7e1ca83d0967f 0x2d861cc83951685 0x1b9a5b1c1ef03b1)) (q (w 0x16a43fb46e78ba6 0x57411e807496cb 0x494370423d82b6 0xce419f8b4296cf) (w 0x474257816e96d3 0x2db60db826696d7 0x1e425b7c37106b9 0xe0c3ab4b718b4e))) (q (q (w 0x1b843398a0e96e7 0x25145054b758706 0x110c2c84945837e 0x117c59184669417) (w 0x13b40db88a89647 0x682454c4e309d6 0x94a5bbc0ad005a 0x81c45f46058c0a)) (q (w 0x23e448448bf944a 0x172c18689f491f3 0x27d614b85d10bb2 0xf1a4a3c30d128d) (w 0x2b40d049499292 0x7640d7821e96f3 0x2d3c0318b57169e 0x2df620585fe96f7)))) (q (q (q (w 0x2dfe133806316ad 0x27525c0c3ef169d 0xa040d34b83844e 0x17642e58946970b) (w 0x2cd456a49478ba2 0x73c17f4b358512 0x2e262d38842970f 0x2e2e0cf819d04cd)) (q (w 0x21425c6c0fb0a09 0xc344a44b8f8b4a 0x2bde0448af69723 0x138c27581ef03a9) (w 0x2e5613c884e9727 0x24225cbc9e306b9 0x22725ccc3770322 0x23c5804b9b8326))) (q (q (w 0x2e760478a8c9603 0x5e24f1c9e306b1 0x9dc4a34b9f81ea 0x1d1407a87389743) (w 0x2e961f784ea9747 0x2d9c24f838314d1 0x2e3c4264a698b96 0x2ea613d871a974f)) (q (w 0x93c129807d0401 0x151a5d5c5d50bb2 0x1654276855b088e 0x130428c44478b32) (w 0x256c1274bad8b4a 0xfbc1a38a56975f 0x1916322824e868f 0x2ec61ee84c513a9)))))) (q (q (q (q (q (w 0x27a25d9c3ef09d1 0x17c1104bb583f6 0x3e407989048443 0x340098104976f) (w 0xd640db8b0c9773 0x2c364ad8603049e 0xbfc17d80f916f1 0x1b9637285be9777)) (q (w 0xd625dec4c309d5 0x2efe1d6829906fa 0x17642e580d51721 0x1ec25e0c1930ba2) (w 0x44a5e1c0e301d2 0x30e2408bc30186 0x94c5e2c07702f9 0xe1c1e28677113e))) (q (q (w 0x2f0c06187670322 0x2f043a3892d10aa 0x24442ea85d90b96 0x2e542568723095a) (w 0x2ac32740c3895a 0x2a844a182ec972b 0x28e427780d5062a 0x11ac23f848110a6)) (q (w 0x17442ea85d90b96 0x21325e3ca3f095a 0x11c42d683151316 0x2b0c42983a31472) (w 0x12d42cc88550952 0xf4411b8bc71256 0x2f2651f84ad07aa 0xfcc0be8b9502f5)))) (q (q (q (w 0x2f2e2748b958832 0x7d40f98bc9146a 0xf5455181b103d6 0x12b448880c3102e) (w 0x7d45e540c38486 0x2f264888aa307aa 0x102a5cacb951221 0xc144ea45118a22)) (q (w 0x215435981fd040a 0x21242d6859f144e 0x289a5e5c8290f5e 0x213426182070b52) (w 0x24cc12880971796 0x144420e8077011e 0x256c48885d50bb2 0x13b42a586db0d02))) (q (q (w 0x172c5ca84e909d6 0x9ec0dc81bd0baa 0x76c51f84ad0e46 0x6dc0df8a351792) (w 0x2142061c2430186 0xbf25caca270b52 0x24445e4c0f30cd2 0x2f36019817c9797)) (q (w 0x2f2c3d88bcf811e 0x244406187ed1776 0x5c32740c3895a 0x23c0bd4bcb8022) (w 0x24aa5e8c7b1029e 0x17644a24bd388fe 0x3cc32749458ba2 0x1712327c91101f2))))) (q (q (q (q (w 0xdc41e9823b094e 0x81c370835d123a 0x16242ad8b8f109a 0x28e44298bcb08e2) (w 0x205c19883330652 0x245c44b86771732 0x94c3238649113e 0x17442ea85d90b96)) (q (w 0x1c8c08c80770606 0x4d43b3897d144e 0x2c418081ed036e 0x23c256893302f2) (w 0x30c488864f02fa 0x2f2c13d8a3e9797 0x21325e5c4ad0e46 0x275c42882070b4a))) (q (q (w 0x289c3b383770322 0x23c499897d026a 0x172c0be817900ee 0x9dc48885d50bb2) (w 0x2e561038b9497ab 0x289c1f985a91779 0x4640558b3d0f62 0x2e54128807702f6)) (q (w 0x19dc44f8b8f109a 0x6fc1e38855146a 0x2f040c98bd3036e 0x2f545e18a390692) (w 0x17542ec85cb04ee 0x30c18184ad1222 0x1c8c0ed8bcb127e 0x2f1c54e4349895a)))) (q (q (q (w 0x16b451a8bd1037e 0x1074288840b09d6 0x2ac3d88033006a 0x24fc256817d02f6) (w 0xd2648883491796 0x21525cac4ad171d 0x16a42ce8a27117e 0x22cc5ca884d0986)) (q (w 0x214c06a8945146a 0x11ac240847f1472 0xc0c2ea85d90b96 0x251651f84ad127e) (w 0x6f40dc83890401 0x1bd412982510b86 0x147436d86d312b6 0x17542ec85cb144a))) (q (q (w 0x8045ca884c8403 0x215424d84a90ece 0x9ec4a2892b096a 0x20a44248419147e) (w 0x24cc04b8077127e 0xd24488808f095a 0x2f2c06184ad0e46 0x80623f84b48187)) (q (w 0x15242f4852b0be1 0x42401d80b9016e 0x17542e5893d0216 0x3420489da8693) (w 0x110c27685908a57 0x11c442982010a96 0x12b42ea85cb08d6 0x24f623f85989267))))))))) (q (q (q (q (q (q (q (q (w 0x2dbc2e249458666 0x213448e8207094e 0x13d45c7855b163e 0x146c4a288530b12) (w 0x289c2a5854909da 0x5ec5dc811912fa 0x1bb444e881702fa 0x184430a88ad0cfe)) (q (w 0x17642e589330692 0x1ebc42485d10baa 0x41c023800d1052 0x12b40618089152a) (w 0xd2613d818d1222 0x2eac2f686390389 0x213405c80b70076 0x11c45c781090216))) (q (q (w 0x12b441487af1092 0x11fc58945ed831a 0x251610083330f5f 0x276c26685ed10a6) (w 0x5ec5dc806505aa 0x185c44e881702fa 0xd2436d868112b6 0x2a540838047001a)) (q (w 0x244425680c30112 0x8021a4c27b031a 0x167415a45ed8f5e 0x7ac4be83a305f6) (w 0x2a8c0bd82370362 0x205c3f683d107aa 0x17b44298321062a 0x90c25683490606)))) (q (q (q (w 0x30c0448013001a 0x42a1a4c1511222 0x19f430989bd1266 0x172c5cc831d0cf6) (w 0x5ec4be8a27152a 0xfc13d818d001a 0x24440448a3f0692 0x162a18ec4ad0186)) (q (w 0x292c27b86150dda 0xc0c199885308e2 0x2a8c25685d10b96 0x5f45dc831d102e) (w 0x90c0c6834903ba 0x22454a8107147e 0x1c8c48884ad0186 0x2dd45d3431d895a))) (q (q (w 0x5ec08c897d144e 0x342e584b50936 0x22451f892d10aa 0xc743a384811222) (w 0x5ea18ec0c3095a 0xc743b38349826e 0x12b448880c30112 0x2e3c2ac85b08187)) (q (w 0x13841c18973052e 0x289c2218437036e 0x12d41fb82670ece 0x18c09b8149127e) (w 0x3ac240885515ee 0x17444968bc301d2 0x5ec08c817d018e 0x24440618a371262))))) (q (q (q (q (w 0x267c1fb431d895a 0x3457b80631772 0xd722f6c17b02fa 0xc541b88a35139a) (w 0x2c74429816309ce 0x12d4100846b0882 0x289c5e880750952 0x7ec10b82130a2a)) (q (w 0x99c13285ff16fa 0x1ec449f8033006a 0xc7451c85ed0c9e 0x5ec05581190bb2) (w 0x30c4988a3702fa 0x30e51f84ad1222 0x275218ec36d04cd 0x54a035c06900d6))) (q (q (w 0x1f9a090c121016e 0x1df21b6c8a11306 0x34a28ac3b70766 0x46c3b7461393c2) (w 0x21e233dc80b0f1e 0x177c2a246ed8bce 0x227650086328f5f 0x4434848a186f2)) (q (w 0xa2c0084931802a 0xa2c3e24933851a 0x8cc10f493f851a 0x257c5b4497384c2) (w 0xcc41da83b10f3a 0x440cf826092fb 0x54008819d002a 0x5400889229307)))) (q (q (q (w 0xecc4c18716939b 0xcfc1988b43002e 0xeb449149e18672 0x28d6046817c9403) (w 0x28044aa4a3981d2 0x200c1d687ec9403 0x244e489877c96df 0x1f2a549c3b31525)) (q (w 0xcc4549879d075e 0x2e3e2d2880c8f3b 0x1e744be896f1225 0xf4c198838f0466) (w 0x1744e7479d93c2 0x2d924bec26304c2 0x27864d289cf876a 0x2e561da83b10fc9))) (q (q (w 0x1f2a5ccc0171399 0xeb41d78b690516 0x6841b74ba78662 0x28e40bd8259010e) (w 0x24c5c54bab92ee 0x2eac51c8149177b 0x5c3464bab92ee 0xed45d58933002a)) (q (w 0xce4198828b1686 0x2e9c3d083cb067e 0x14543bd4bab8f3a 0xdbc2d482b28a2b) (w 0x1e6407487c08ef7 0x25dc28a877b0292 0x145628a87170462 0x2eac28a83b316c9)))))) (q (q (q (q (q (w 0x1e741e58ba70f42 0x145619f83390662 0x260a38bcb951225 0x54346479d802e) (w 0x26943bf47a18022 0x1e8600b87a08f83 0x64424f83c9141d 0x1b942c343c9870e)) (q (w 0x1f02372c5d30b9a 0x24824c1c515129e 0x2e9e0088015002e 0x2eae0e680ef0601) (w 0xeac28a894f0855 0x13bc37249839306 0x23449046e58a3a 0x21c04681ac9783))) (q (q (w 0x1f9c1d6842a9787 0xab44104bc78a2a 0xc0428a8bc71797 0x2f465e3898301d6) (w 0x20825e0c0871781 0x1f3c1d787fd13ca 0x3ac5e8817d1782 0x14544c189e5978e)) (q (w 0x5f40598bc0978f 0x16a43fe4bd182f2 0xdb451c81d897ab 0x2f1c0f685151306) (w 0x10fc022811097af 0x2f445e08559014e 0x1f3c0e6817902fa 0x20842d487fd075e)))) (q (q (q (w 0xbc44c180eb03da 0x140425f8bc717ae 0x24c0eb4bc78a2a 0x2f660be89ed17af) (w 0x24825ebc02f17ad 0x23425edc1450292 0xdb43f381d1075a 0x2f6c1d787fc91a3)) (q (w 0x2f760e781d30f9e 0x7441d68bdb0ff9 0xdb65ee836d0fce 0x234628a88d1178d) (w 0x73c3e783af0855 0x23465e3851511a2 0x2792466c8cd0ff9 0x23464c1851511a2))) (q (q (w 0x20724f2c4bd09d5 0x14544688bc79352 0x234625e84e48a2b 0x2f6e0f881ed04c1) (w 0x2f76133821316ad 0x14541d48ac111c5 0x2d965b287e49583 0x145628a83a7074a)) (q (w 0x2f7e0f881ed04bd 0x24c4c18b190a29 0x99228acac11306 0x3f40be4983811a) (w 0x2b0452b8bd69583 0x2c4059830103da 0x5f25ebc0fd12f6 0x2f5e07e8bd700ba))))) (q (q (q (q (w 0x5e2466c8e31199 0xc02471c0fd17ae 0x23341a781cd058a 0x260c4664bd78a2a) (w 0x260e19781f103da 0x238a5f0c3991399 0x5f2471c0fd13da 0xeb43f34be3805e)) (q (w 0x2802469c8d30ffa 0x5f45f2c08d010e 0xeb45a14be791c6 0x3ec5f349cd939a) (w 0xa2c12f82111402 0xcec1a08be5139a 0xf4a12fc8e311a6 0x234c1458be78466))) (q (q (w 0x5c145826111c6 0x234c19d834104be 0x2cc527425f91c6 0x2fa65f280f502f2) (w 0x2734500828b12b9 0x2fa40be80f50066 0x234c19d834104be 0xebc3f2425f91c6)) (q (w 0x238c12f8a930e12 0x99c51681d884bf 0x2804031806517be 0x5f40bd80f501f6) (w 0xeb447183af0f96 0x238c1d683af120e 0x2f7e2ce880c8e13 0x3d45f24be99022)))) (q (q (q (w 0x107c08c846302f6 0x20241ff848d0922 0x17642d385a516de 0x12d424d87e51526) (w 0x1a245c2448d88ea 0xc8c27a8a25170b 0x126c5074beb8b9a 0x142c23a8227096a)) (q (w 0x69c36186f5036a 0x1a2436886d30d6a 0x1ffc2eb85cd17d6 0x13bc191879f100a) (w 0x1adc0da422789ea 0x1bc5288beb8bf2 0xffc354841313ee 0x2014113848d093a))) (q (q (w 0x20242d38b6f0f3e 0x13bc191880d0b4a 0x202c19184f5163e 0x1e7c40287ff0aba) (w 0x162447185150e7e 0x203c18185d30b16 0x1be2e6825f0e12 0x2044113c4751255)) (q (w 0x2f7a037c70900de 0x2a7c2a443238e12 0xb2c1e982690a96 0x1ffc2eb85cd056e) (w 0x2e7a209c79f100a 0x9941d18be502ae 0xd2c14681ed07a6 0x14541a684b50826))))))) (q (q (q (q (q (q (w 0x1f94549825f101e 0x1c2440888e311a6 0x104e09a8b9e82af 0xf4c13283a317ca) (w 0xd341a5828d03da 0x1f94549851504be 0x97e47188d30e12 0x1bac4de847502ad)) (q (w 0x1c24405806f0646 0x55e21b8a9680df 0x248c031826703b2 0x5f40bd80f501f6) (w 0x2a4c12f81b10126 0x1bc23584b50fca 0x12d4253870911c6 0x1c2438d806f08d6))) (q (q (w 0x97e0a28b9e80df 0x25ea191c1ed04c9 0x734180448d81fa 0x2a4e1b283d28e13) (w 0x5245c54b6f84b2 0x97c0be817b01f6 0x288a5cfc09300de 0xecc4aa4be58062)) (q (w 0x1fda3ccc48d0f32 0x2fb62d487df0766 0x1e640a4817901fa 0x2e7c037825f171a) (w 0x17642e988ec80df 0x5ec5bb836e8f33 0xdbc056877a91db 0x454220810e97df)))) (q (q (q (w 0x1d42021c0e90086 0xe341e84bf18b52 0x2e2c0a4817a97e7 0x24c5f64bf597da) (w 0xe34153836e97ef 0x964145828d002e 0x2fe60a2817a854f 0x5ea5fdc07502b1)) (q (w 0xcc18e4bf797ee 0x2fb40468bf702fa 0x2ff40ba8bf497fb 0x24c0be417597ee) (w 0x5d60ba8bed17eb 0xe341ea81ed002d 0x2fe65fc817497ef 0x16a43fb83a71041))) (q (q (w 0xa9c5fb826097fb 0x2fe400988ed071e 0x5140bc8bfd17da 0x2fe45fe8b6f02ea) (w 0xd041ea417597da 0x23b628e878c854f 0x5d64e781751349 0x269624d846b0969)) (q (w 0x16b42d484c309c9 0xb4019826496df 0x2fe62b888a697ef 0x16625feca8f0b25) (w 0x2ffe5fe843f151e 0x87a600c5370a95 0x6bc5ed826500be 0x151a601c1f103da))))) (q (q (q (q (w 0x14f413c8c0589de 0x302626e845e980f 0xbfc045809116f1 0xf52605c26505f6) (w 0x303e4a78c0d8666 0x2aa62ef851d1551 0x163e2c781f909fd 0x195c0e281a50539)) (q (w 0x8405085f50c76 0x93c128835906ba 0xf0433b889f115a 0xd720d2c2070a76) (w 0x227c45682510096 0xf040d286771823 0x30420d2c2070a76 0x142a608c2070a76))) (q (q (w 0x13ec2724c13840e 0x5860b08b72982b 0xfe020803f1251 0x1061cf81b30741) (w 0x2bb21cfc33305f5 0x44a1d0c3af024a 0x11c439f49298a2a 0x11c439e4aed901e)) (q (w 0x24c4fd4b738ff2 0x2d0c14583d3182f 0x110c52185950676 0x1f9c38b846b096a) (w 0xd441d787cb074a 0x3d45974a43875a 0x286c54b817b169e 0x12d421b8b8d0126)))) (q (q (q (w 0x1c5c5218b730fd6 0xebc1a8846b0f96 0x96c1ea4a43875a 0x3f4471817d05fe) (w 0x3e42f68b8a91c7 0x1aba597c17d01e6 0x2cba5a1c73908e2 0x238e52188e30126)) (q (w 0x26bc3d081b71331 0xf54134823712d6 0x8cc130499987a2 0xa2c1e9846305ea) (w 0xf944cc83290f42 0x1e4c238878508be 0x1cd422184371536 0x290c1d885cd11c6))) (q (q (w 0x1662471c46b096a 0x6745dd49998666 0xa3419783d4935f 0x238e52188e3165f) (w 0x11c441185650b29 0x3cc07e82b5102a 0x6c423582ff05f6 0x205423888229833)) (q (w 0x71c60c8b9f066a 0x19ae079866a9833 0x3e4490821104cd 0x306e3358bc102fa) (w 0x306c0e782f517b1 0x11c4411832d174e 0x118a5cfcb9f102a 0x16525e8c0fd17a2)))))) (q (q (q (q (q (w 0x11c44118c1b8e0e 0x30645cf8bd1102a 0x11ac471894f0e82 0x238e52183a506a2) (w 0x2082521cbcb0601 0xe9432d4b9f874a 0x11761d2845c8cb7 0x2f2e0a3814b0339)) (q (w 0x1e425e8c2c905f5 0xe6c1e74c198762 0x17c1304c1d8516 0xbec05682b480bf) (w 0x16943c84c1f85fe 0xebc47180d29843 0x2b0c146804491c7 0x29c5e04c2387aa))) (q (q (w 0x3ac0be892902f2 0x308c25a4c2591a6 0x308e28a8a39184a 0xe941a8846b01a6) (w 0x112612c8e3075e 0xb44494811701de 0xf54146828b0f42 0x11ac494c51507a2)) (q (w 0xec43c0891311c6 0xd44612899d074a 0xe641ca87a091c7 0x17e02f82649227) (w 0x309660f836305f5 0x7be0fa81ef04c9 0x23a40a4814512f5 0x60456d4c2781fa)))) (q (q (q (w 0x30a61a183d095b7 0x5fc0a481450339 0x190e32186969857 0x18dc1f180050389) (w 0x78c27c86bf0d82 0xd0c52e43e3898e 0x14d45fc86e289f3 0xa402246bf9146)) (q (w 0x1b0629d88e08053 0x228e07180e912a9 0x24cc03a839502c5 0xebc3e5826517ba) (w 0x30a470c35111a6 0x8ec29740c38892 0x273e4e78b948a5f 0x2da252ec0fd176d))) (q (q (w 0x3ac4514b698662 0x2b562f08ad49147 0x1f12512c5df1449 0x177c50747c5802e) (w 0x1c2607f8708941f 0x28f24e6c0171399 0x12bc46c4a3d895e 0x1f560c087d491b3)) (q (w 0xc5a59cc5dd1671 0x12c45724317874a 0x2e560cd8bb095cb 0x2b325d8c5e3180d) (w 0xf643494acd801e 0x2cf61d28b3c8d27 0x2cd25bac5df16e9 0x17343734b358bce))))) (q (q (q (q (w 0x2e860c98ba08dcf 0x243a35fc5e30d7d 0x17844e2490f8bbe 0x1a76256869c938b) (w 0x2c7a54fc4c7153d 0xea44eb4b1f8992 0x13ce1d284f293af 0x22825c8c3a71721)) (q (w 0x131c27848a1874a 0xf262f383c889e3 0x22fa554c5331551 0x178c55048bf8a76) (w 0x111e2ef84469543 0x22a2586c3af1619 0xec446c48a98aea 0x2b961da8ae491b3))) (q (q (w 0x2cf25dbc53b1825 0x17842794b3d8bc2 0x22862f088a089e7 0x22fa1e4c2890791) (w 0x27f427e48bf8bbe 0x301e1bb86fe97f3 0x2162f786070109 0x125603284950815)) (q (w 0x1fea2f7c1cd1595 0x16942ce87f30a3a 0x173413487f50a92 0x2cfc5a946078bae) (w 0x1fcc60187fb141e 0x169c2d2859d0fda 0xf4c3fa8b3f86e2 0x2343fb860707aa)))) (q (q (q (w 0x1b441d683af0f96 0xd4446987170de6 0x9940198b3e8c0f 0x289413483d507a6) (w 0x16942ce87f30ff6 0xeb41d787cb0fea 0x234c0be86f30da2 0x181e30383510e2e)) (q (w 0x99428a80330209 0x2ac1ea806f07aa 0x1c5c469817d02f6 0xeb430387f6967f) (w 0x30409a8bfa8c0f 0xf42060c013072a 0x2d4e19d8b17962e 0x53c06284a911c1))) (q (q (w 0xcc2ff8b57080a 0x11640828bb907ca 0x238c2ec85d30892 0x1f2c145828d139a) (w 0x287c0bd83ad075e 0x1c5c469817d018e 0x18c5c040c586a2 0x1fac07d8a0115ee)) (q (w 0x5f40bd8a1f018a 0xeb41d787cb120e 0xd4438b86070d36 0x23861f28af6818b) (w 0x43c06388a308b2 0x11ec02282d10fd6 0x14546118a3907a2 0xa2c14689cd018a)))))))) (q (q (q (q (q (q (q (w 0xe9447185d90ba6 0xeb41d787cb11a6 0xd4438b86070d36 0x3144838b3e818b) (w 0xd4438b83af0f96 0x343cb40c5875a 0x19c28b89de875b 0xca43ce460784ce)) (q (w 0x3cc1514797865e 0x3cc1d28a428547 0x1564059817e920f 0xbf40588984939b) (w 0xad400781d693bf 0x84c2ab84c29403 0x2cfe01682fe9487 0x164c17d81cf151d))) (q (q (w 0x3125c0c2d3058e 0x305c1ce4bfb981e 0x158c1698c0d119a 0xe765fd80c506a2) (w 0x8cc1968335002d 0x98402f8bbb1782 0x205a607c1cf04ca 0xbd45fe4c138b4e)) (q (w 0x2c2a611c26502fa 0x308c5e08c2d826a 0x2334607859d0082 0x2fec06283a506a2) (w 0x73c5fe439d873a 0x314606839c97fb 0x159c1088ba6873b 0x71c0e68bfd1242)))) (q (q (q (w 0x1f5c5e0826504c6 0x308e09a8178981f 0x3141ce8ac70cb5 0x3cc15683008cb7) (w 0x2332617c2651782 0x2482618c3510126 0x84c10884bf139a 0xbd432d8c3104c6)) (q (w 0xcb419a8ba705e2 0x30bc0e781cd181e 0x2b1c1a888cd17f6 0xe761d280c5073a) (w 0xab45d382110355 0x1474285465b854a 0x2b1e1fb8b7c939b 0x2e7a5fdc06713b5))) (q (q (w 0xe760628c0d073a 0x2f5a5cfcbfd05fd 0x73407c8bbb1306 0xe940a581471242) (w 0xd44466894f018a 0x73403181a09307 0x2c45e0826504c6 0x19428b840a97af)) (q (w 0xf9404985ff04c6 0x162c371888b09b2 0xdb4181881b09de 0x260c18082fd036e) (w 0x238c2eb85d30b9a 0xe7440f8bd71046 0x3144a78351119a 0x18c4be436d874a))))) (q (q (q (q (w 0x3e407989211307 0x23344a780c506da 0x1a821b6c3a506a2 0x1a862ec85d70ba6) (w 0x13bc35083e50bfd 0x6dc0e780671036 0x2f04490826504c6 0x3e407e80f3102a)) (q (w 0x253c06288e3018e 0x207c4118351119a 0x253a350c39d074a 0xdb61b686a102f2) (w 0x1392350c5130985 0x290c3cb48cd89fe 0xbfc180832f119a 0x984062836d073a))) (q (q (w 0x13b41f2899a9487 0x225c34f858b08b2 0x1e5428e850b0d8e 0x12dc261878d0b3a) (w 0x1e843c288cd0426 0xcbc194878f0f26 0xbec07980f70606 0x31c0168b79033e)) (q (w 0x98402f81fb1486 0x175c2e985cd04ca 0x31447183b10bb2 0xbea521c36d073a) (w 0x84c3cb82ff16ee 0x17c1308265097e 0x2dde048819e8f2f 0x1e54372844302c1)))) (q (q (q (w 0x8d42ce855b0f1a 0x1e2c2ac82130466 0x2943c787930f42 0xc0407980ab015e) (w 0xcbc1948b77055a 0xe741d88c0b0606 0x1e5c02f826104ca 0x586062836d1486)) (q (w 0x58413280931831 0xa1c58f86e682c3 0x1e543c38711093e 0xe6c5b883e70eae) (w 0xf4c3c283711226 0x1e0c2a585451446 0xf9437589bd0eee 0x6dc371888b09b2))) (q (q (w 0xca43d082f50bae 0x13bc2c581c706da 0x5840e7878b0f1e 0x1e4c47185cd018a) (w 0xf541d885d3073a 0x8d61b68a7506da 0x21fa143c2a3002d 0xdb2151c86b09de)) (q (w 0x73c5ec436d87aa 0x5841b682f5038e 0xfda0b0c235018a 0x19c031841d11d2) (w 0x175c2e989ac846b 0xe762d3885286db 0x34a372c0eb02f1 0x34a0b0c3af02c2)))))) (q (q (q (q (q (w 0x167460f43af875e 0x1bae0f58c248dcf 0x1a123cbc1eb183d 0x4dc4b4491387ce) (w 0x26be07c89ae9487 0x29d60bd817d00ca 0x2dc65dd81cd0339 0x2e2a5bbc2f504cd)) (q (w 0x5f45ebc0f301f2 0x2f661d780c50126 0x303e048808b0d19 0xca460cc96b07a1) (w 0xa3414587a1184b 0x30c615284c2985f 0xec40b08c2f075d 0xbea617c94f018a))) (q (q (w 0xe5c1e84c33854a 0x24a42128102986b 0xbec0e68435015e 0xa2c3d08329054a) (w 0x3144a78161051a 0x156417e83b1075e 0xbec0db84d7096e 0x16142ad8791054a)) (q (w 0x1b4436a888b112e 0x30bc3c584ef0a96 0x238c2eb85d30b9a 0xa2c3d0832904d2) (w 0x3140b083af051a 0x24a61d88793129e 0xca44948b8107a1 0xebc146828b0f42)))) (q (q (q (w 0x253c06283b102c2 0x219c277887a9253 0x218c2778870929f 0x30de00b8b8a985f) (w 0xa2c1468933002a 0x175c2e6889a9873 0x226e0b0826911c6 0x24cc00a80170d1d)) (q (w 0xbe261dc28d0516 0x1c0261ec1cd01f2 0x238c2eb85d30b9a 0x30ea61fc16104d2) (w 0x5a620c81b0652 0x5c3574c438652 0xccc622c011002a 0x311e0f8828b0652))) (q (q (w 0xd4449081cd17b9 0xe941d78bc1018a 0x283c5e34c499252 0x1d8c40b8383093e) (w 0x1b4c37a81370296 0x3145bb817e978f 0x17ea625c929075e 0x2f046248c4b178e)) (q (w 0xcb45d383af0462 0x24a40b081f1018a 0x1940bf45fb874a 0x2094512881d175a) (w 0x312411d826908ba 0xebc1188bc1133e 0x7c4062832d174e 0x17ec1d2892902c2))))) (q (q (q (q (w 0x24a41d78bc116ee 0x3141968ba70462 0x11760b083a503e2 0x17ee0628929120e) (w 0x5fc0a389a9158d 0x3cc2fd825b039e 0x208c22e800f0026 0x3141d2806f188e)) (q (w 0x117649483af02c2 0x277a2fdc0f31571 0x241e0498b7117ae 0x276a4d4c0fd17e9) (w 0x3400989a914ea 0xebc0628093120e 0x267a4efc4cd1252 0x73c5dd80870d7a))) (q (q (w 0x3141d289df1036 0x5ea35ec929075e 0x117435e49df8296 0xebc04389de8d7b) (w 0xa1c5b849df9252 0xa3422e89df050f 0xebc35e828b1252 0x3124efc0c502c2)) (q (w 0xa2c22e8929050e 0x5841d786bd051a 0x2c5c60c84fc850f 0xa34143828b002a) (w 0xebc35e845d02c2 0x169425f4a75818a 0x107c43d85591573 0x49443f849f0f32)))) (q (q (q (w 0x25ac16982c7072e 0x238c5af83d10ee6 0x277c42980c708ba 0x24a406280fd108a) (w 0xa1c1458a75002a 0x5841d786bd051a 0x54152887a8f33 0x1af414682870516)) (q (w 0x1e6417e8161075e 0x524efc45d018a 0xbf44ef8bfd0592 0xa34143879905fe) (w 0x31422e86bd0516 0x5f2143c3af02c2 0x24a41d7845d810e 0x73c3e283008d7b))) (q (q (w 0xc0c61f84ef1882 0xa2c14380c5074a 0x1e660b083af051a 0x2dc412d85fb02fd) (w 0x24a4062879905fe 0x5f23ccc161075e 0xca44efc2ff04b6 0x24a406286bd0f32)) (q (w 0x31235ec3af02c2 0x24a41d7816113be 0xc040e7881a8f33 0xd3c61f82c509de) (w 0x1e64181851503e2 0x58406283a50d7a 0x1af6143857d075e 0x5840f88a1d069d))))))) (q (q (q (q (q (q (w 0x1af407582870afa 0x23321a7c929018a 0x139232dc65b0986 0x6c40fa82b50aae) (w 0xbec0b083510cb6 0xa1c2be8267069e 0x3e449086611782 0x31449486bd01e6)) (q (w 0x99c11a83a5075e 0x3e449083af1782 0x24a406286bd01e6 0x1564410434f874a) (w 0x115c26b841f096e 0x152c368869b1116 0x206c44d84ef0ab6 0xd3c0db81cf05ee))) (q (q (w 0x175c2e985cd102a 0x9a41d288e30bb2 0x31c14383af02c2 0x24a406286bd01fa) (w 0x3cc57b819c869f 0xf94062892901f2 0x174c368869b08b2 0x238c2ec86bd018e)) (q (w 0xe5c54f82a28cb7 0x1ecc61c82b707a2 0x152c2a484ef105a 0x9a42eb85cd0cb6) (w 0x96c1a782870afa 0xbd41d78161039e 0x28ea32dc6bd018a 0x23841b64799963e)))) (q (q (q (w 0x13bc2a586d11116 0x73c32d8905107a 0x9a42eb85cd036e 0x3f407c80f3050e) (w 0xebc49480c50d7a 0x8d4133436d82c2 0x3cc1d78691010e 0x24a406286bd01f2)) (q (w 0xc0c17d82a506da 0xdb40628287187e 0xd3c146828b0f8a 0xc0c17d8161075e) (w 0xdb40628287187e 0x198461880148cb7 0x15f432d88cd16e2 0xa2c49486bd01e6))) (q (q (w 0x5841d7834f051a 0xa1c61f830305f6 0x5232dc36d018a 0xd3c146828b1282) (w 0xe940b08c4105f6 0x3cc07c868f06da 0x31449483af0d7a 0x196e143865b09de)) (q (w 0x19841948c330985 0x196c46681a3002a 0xd3c145828d06da 0x15f435e80f301f2) (w 0x5840628929050e 0x11fc54d4287875e 0xb2415284c3119a 0x198400a832905f6))))) (q (q (q (q (w 0xca4499434f839e 0x2eea1b6c69916e2 0xa341a7836d1886 0x207a1a7c1cf0516) (w 0xa1c1a783a5050e 0x5861d780c502c2 0xbf21a7c5690ab1 0x2b044ed436d80de)) (q (w 0x5845ec800d00ca 0x5ec06283af0126 0xa1c3c783af0126 0x5863e080c58762) (w 0x1e72143c9e10e2d 0x130a1d2c38f071a 0x3c417e43af8b5a 0xe2e1c581a68763))) (q (q (w 0x90232dc0171261 0x2a9a039c52d00e6 0xcbc2d4865b0516 0x68a120cb1b0652) (w 0x14b60088015002e 0x1f1235ec1cf1199 0x5c0ce42a18542 0x2b7a3e0c0150e2f)) (q (w 0x127c429489b8516 0x127c42848e18ee6 0x2dcc3f548e38ee2 0x277e27785869253) (w 0x54c05b80b900d5 0x10b453740b782aa 0x14c034815493c3 0x287637a8aaa80d3)))) (q (q (q (w 0x283c2f5c5eb1449 0x29d64de8a249477 0x2a9e1c8813d06dd 0x13aa56fc03505fd) (w 0x83c13043af875e 0x2c6e0178b3e962f 0x2cfe23c84850205 0xbf25b9c27b0e21)) (q (w 0x73c17d4b7781ee 0x266658a8998974f 0x2c561a084fb1279 0xf5425a81f31585) (w 0xcb419a852c9783 0x17642e58948866b 0x16943a849498ba2 0x1cfa5e3ca3b0e9a))) (q (q (w 0x2f1e5e3838317e2 0x287c01980630339 0x98c132817d02f6 0x9a413d873b0126) (w 0x1ccc2578735178e 0x12a438687470eaa 0x126c25184a70e9e 0x112407d8ba2978f)) (q (w 0x3cc07c87389747 0x5400b873897b3 0x443584bf18022 0x67a60cc017002a) (w 0x218a0cfc0170022 0x1d9a618c53d0a76 0x5bc46c8c338236 0x5c2ce8930987f)))))) (q (q (q (q (q (w 0x81c29d89f89263 0x4bc61949f9818a 0x29be21b8a6e9867 0x1d12621c57910cd) (w 0x1fca624c0df019a 0x196a625c7e5040e 0x16403a42cf859e 0x1d5a02cc16302ba)) (q (w 0x20020aec125025e 0x313639f877f019e 0x312439e80cf0fd5 0x94446388d8989f) (w 0x5400c4c51818a 0x5c008868e98a7 0x1fc6284c55802a 0x2ebe5d7863298a3))) (q (q (w 0x315e3fc81bf10d1 0x316606285df0bb5 0xf3262dc0df05d9 0x46c56d4c5d8606) (w 0x29960628a6498bf 0xf12630c02d02f1 0x6241e14c6384f2 0x13ec5884c65861a)) (q (w 0x9dc03f88949623 0x31a61d5816098cf 0x1b7a635c3b702c1 0xaf414e855f0cb2) (w 0x31b62bd88428cb3 0x207a60dc4851835 0x218a637ca091102 0x94c36087f3037e)))) (q (q (q (w 0x21cc359881c98e3 0x1acc37683c098e7 0x31de28e8bb698eb 0x187618785750c39) (w 0x28ba63cc05f1775 0x24542484a2f8366 0x31ee0db88cc922b 0x31f6097807f02dd)) (q (w 0x314629d820718a1 0x2fd263fca5d02f1 0x4dc4824c8181d6 0x2b8c36f4c839472) (w 0x321e160855f190b 0x6d24f1c9e3049d 0x15745f54c898d6a 0x94401081c49917))) (q (q (w 0xc242fc4c8d849e 0x4f448243098626 0x151c2c185be827b 0x323e09a89748627) (w 0x32462f886371919 0x324e2f886370385 0x142a64ac5a71071 0x14cc3f14c9793ee)) (q (w 0x326604582628fc7 0x2dc264dc09116ad 0x4ac2f44c9d810e 0x327e23f85948257) (w 0x316260ac1c91829 0x325e299851d192e 0x1c82587cb0f0c65 0x328e1e18ca18316))))) (q (q (q (q (w 0x178406288a70cee 0x14cc4204ca586f2 0x32845294ca7907e 0x187c456835b05ca) (w 0x3146528ca30cee 0x4bc1bc85e10fd6 0x299416c87dc9947 0x1c2c5294ca5818a)) (q (w 0x328465282df05b6 0x24440978ca71946 0x3142d385a51072 0x20541bc85e10fd6) (w 0x1c2e40088430f0a 0x2d3c006803716f9 0x1d92651c1fb04ce 0x64c0c88745191e))) (q (q (w 0x2340438721120a 0x32a60318904994b 0x24c4c48ca306b9 0x1d12651c0c5115a) (w 0x258c655c30d1836 0x1fac1e18cad8606 0x32a2657c8150bc2 0x32a6055826317ee)) (q (w 0x32a41348cad0d65 0x32bc652817d02f6 0x1fac0628ca30cee 0x16942d3881506f2) (w 0x6dc54a82ec9947 0x27a40fd8caf84ce 0x19dc4a188a71312 0xde406285e10786)))) (q (q (w 0x170c28384909963 0x2ac24281049967 0x126c0be817b096a 0x7ec13381d11966) (w 0x174446e898906ba 0x1a9437a80931962 0xf0c33b8679115a 0xde42f087eb018a)) (w 0x1fac6538cad1072 0x169441f85a7102a 0xca39946 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,80273610948624),(20,11275526281),(31,2028429147200333103398633951338505),(32,1135012671898730652),(33,828755250840281223),(44,990895283658530964),(47,96768768655499),(52,703177750375228977241928114187),(53,16616688715103144019930474951534026758),(55,118209916428351),(57,623992508897047614724253122698),(66,163421989087055435124835434502),(91,25942769225118331704186684376394212782683042488326),(96,7121258458553112567955),(97,14630510679),(98,516155),(105,1425454),(144,703177750965524787600633831443),(149,963137300016918435382201303046),(158,64684431138816591129526358),(171,127008425836759),(174,711654509138894875),(176,10603716638),(186,12550848575),(206,91819019944070),(207,810742502403670154),(208,98416089710726),(209,124804368777350),(210,11693206327361517887185816409960374047060114399266),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,99515601338502),(218,23757373539),(225,10847144907794660253702),(226,10847144912192706764806),(234,819750800968704134),(235,1035923583082487942),(236,1035927981128999046),(237,12885680192),(244,124523196595302106745061384),(247,128104850071694),(251,12416262278),(256,2040028),(260,747749033136291575730863915022),(261,10994736874783114616842),(262,10994736881380184383498),(269,1053944579064430763),(270,1053937981860438154),(271,1053944578930204810),(272,1053944579064422543),(275,2072791),(282,69519986906375112226857094),(286,990878240020267146),(288,58337570711955972033077294),(303,118210050646163),(323,12215107647),(328,12886352046),(329,7464243680950084947617844184875047),(334,1378131176279400466),(335,1378133375302656018),(336,842273747646120104),(337,9298276032309361516649),(339,136902151110825),(343,837769598330101906),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(359,1103514962029281448),(388,123617129618052973334986786),(393,517290344804090521445893640713561082110000),(395,96718788228419618550841369),(398,842269348727054478),(401,833262699832221838),(410,1121521114201645228),(418,1121523315305160857),(419,15503909014),(420,87421711663243),(422,1116994424628682904),(423,1094498968359313586),(438,7932924208294122405951),(453,1000293334364073782189368819741),(462,136355750281306),(463,1121502422369714342),(464,21270041529267106657726320818088435741),(466,7121294495597609738408),(470,981886983818403975),(471,1089998116705755302),(472,968375087236792473),(484,309519165923762277076787503121),(497,36271648864103302512951335),(502,1468229558448218118),(509,15348159492071004618760),(513,1486246156249423882),(518,13355938164155175641165),(521,118208171581587),(532,2596428236965737139097663600721952),(533,12885426234),(535,16913375425),(547,5050854837021437117100229696913456),(558,96217938968715),(560,136903694680169),(574,1121523864993988761),(577,136905573728409),(582,7932924197847889428614),(586,128657693171867),(604,23757406307),(605,13577348635934796931113),(607,15705358563),(608,16242229475),(609,16242262243),(618,108203325476542386793103430),(632,299613227610198499584645627938),(633,309520677191730770604596789280),(636,1121502422637977753),(642,14429634695),(644,1040450275608019079),(648,124809201148042),(650,12416393279),(661,1058472370631721099),(662,124806650757288),(663,15906717873),(687,204517216788532),(688,204517485223988),(693,139104932905176),(694,1139547610493149365),(695,136903694680245),(711,15638143161),(749,15643415500136571977790),(756,14351864145614343323654),(757,1715940185089073200),(758,7895994680903854047371),(759,73146875099735434166681735),(760,14315123789751604543522),(761,247605539200151558541587791890),(762,14942159955973048975366),(763,15089733908562725388294),(764,15089887040847405711394),(765,828762947421692051),(766,136905574105304),(767,111063963394207),(768,3514655),(769,3547451),(770,2596428236965589551626577588305934),(771,7490215860775293337742),(772,3514641),(774,3252501),(775,3318037),(777,767575416983984513052249088050),(778,3514649),(779,3547417),(780,3416349),(781,3514653),(782,2596448044005849196347997783719968),(783,3383583),(785,2393557092557860841790336626057242),(787,9187573042176412975271),(788,2596440616365613470539055221620750),(789,14499591230488700059682),(790,14647165183078376472610),(791,15532626932808100134920),(792,9298028306845622304814),(793,15938563405315924803646),(794,96217939001483),(795,3186983),(798,3350823),(799,3187043),(801,2711851),(802,97020355587019775702024230),(805,11179303434298860486718),(807,8043744287073070301279),(808,3186995),(809,3219763),(812,540496280338980882),(813,133052987965608),(815,1035929630799093894),(816,1058442130840871051),(817,86744781268205005653196822),(818,3547447),(820,98416962224275),(821,100616455315603),(825,3121467),(826,80273610948675),(829,837756402579406875),(832,3547457),(833,3285347),(834,2028466291749516060052333485178886),(835,3318087),(836,1824012829767303234),(837,1837523628649414722),(838,711649014735487006),(839,1035908187906162790),(840,133050705985670),(841,3911160145375637602314),(844,80273610948720),(845,3383639),(846,292181355580764792915323568154),(847,3449175),(848,16242204843),(849,3514711),(850,3383643),(851,2842911),(853,3514715),(854,702641815480746012),(855,1116972981198831736),(856,1053922586415644778),(857,11806479192865622130736),(860,1121515066820534441),(861,3449191),(862,9150625516330956480680),(863,36574286196931022201487422),(864,91277847263391892245962766),(865,3383659),(866,264948790594866604011866636302),(868,930969599633477189228986564633),(871,11437526296992653131814),(875,3023169),(876,10551929453568162258970),(880,94905289007684416478355482),(882,100615985512601),(883,9334890271995076182182),(884,309519164374091654748703113254),(885,73146985784707876111392937),(886,138547123159105),(887,26296350451642499535708185),(888,38689684907728950354436127),(890,3416445),(891,122408203798455938494070850),(892,8486326530506415587462),(895,2596440616365613484066348724518944),(896,2596448046424402014537132286607408),(897,15348267594957219151934),(898,15495841547546895564862),(899,2007256),(900,968374537145409671),(901,64684615736876562167865430),(906,94905288935628472513347613),(907,6641602578041531351174),(924,684627416971264024),(941,16712106214),(942,127000640020519),(956,245),(957,56826413423925238221193362),(971,73146875104243433854083241),(972,34712091304462940674445777229089105203582569037853),(974,810744701695393960),(976,810742502202261534),(978,12953518129),(980,7626502960197445134173204390584369),(982,963869287847886934),(983,13577366650333441130600),(984,981864992377716826),(986,111526764432600378628030481),(988,837771247530205330),(990,211),(992,810742502202335366),(994,98968060395688),(996,1135006073687965820),(1002,86441553801714655652192281),(1003,1094475876803010707),(1004,792320313167227029267520159773),(1005,100615380738099),(1006,2596440616365613470539055221653526),(1009,316950433342860874519413243952),(1088,105564794134577),(1089,13208400242012188368963),(1090,13208400242012188368931),(1091,15436464239),(1092,747749031476021552104815714321),(1093,3383655),(1094,2629919),(1095,97019765291200619829477398),(1096,93998041037982652673867790),(1097,8486340029205837258813),(1098,2596381181641910286021285139103758),(1099,3449209),(1100,21270183533376267413464179905292599352),(1101,869297544769167533),(1102,2596440616365613470554450263687210),(1103,3383599),(1104,309520677191730770604596805674),(1105,716156463526002742),(1106,8486484160886587252763),(1107,15237587130514961842238),(1108,38386042693122816755359914631568482326),(1109,2596448046424512694996076985827384),(1110,3383611),(1111,3481959),(1112,828762948696940713),(1113,136354945843398),(1114,21270102396308701303106210888637939760),(1115,13614273652028521300030),(1116,3547423),(1117,1058448728514674830),(1118,747749032988717620942231429162),(1119,309519165923631669388522151950),(1120,111527465422395325798498342),(1121,792320314938127972791786790944),(1122,15790989452726248390718),(1123,2482463),(1124,702623118883528763),(1125,101167352135703),(1126,1117019716348870822),(1127,96768768655519),(1128,1094503917638443174),(1129,105565600006207),(1130,136354878636151),(1131,15435948139),(1132,10551947470165694996494),(1133,12952510513),(1134,136353804632183),(1135,136354878374007),(1136,9150566931049000927325),(1137,1089990967061094493),(1138,109408252772368),(1139,30225137972940911122120722),(1140,968374535870169230),(1141,130870942632534542473691168),(1142,8633787863964255625246),(1143,11326598117525976858630),(1144,14020088512500382261301),(1145,8117436689975294009492),(1146,309521583996834513706558095408),(1147,837771247731761298),(1148,2596309380213084992755351517659162),(1149,1044962122311065775),(1150,1040449725516931219),(1151,118208171548814),(1152,716157013415608374),(1153,11745353882),(1154,963850593868234838),(1155,828762948495466634),(1156,96718788228420168709439520),(1157,3449143),(1158,3121473),(1159,2535581007247608264864172291129373),(1160,119861130018911),(1161,17115838912022541379696567684838801414),(1162,1906774311216278323433512003518490),(1163,3416379),(1164,2580767),(1165,12953550905),(1166,1135026967227105375),(1167,1134987379708313724),(1168,864771402066083904),(1169,837749804301860922),(1170,6862904954082770862138),(1171,9298028310144627409052),(1172,9150548930945954291766),(1173,2072792),(1174,2072729),(1175,12953493680),(1176,139100301918376),(1177,869293696008708231),(1178,3481903),(1179,21269879158566001321336497119554699278),(1180,93698576846899878155304982),(1181,1135024764445753439),(1182,16712007864),(1183,7121253958802984001682),(1184,106115221594291),(1185,3383607),(1186,16711688375),(1187,235228254538158044434768535574),(1188,235228254575074050580727201814),(1189,1135043459901522039),(1190,16616688732438838669006218255830958086),(1191,1117025763930808425),(1192,963875885588340800),(1193,963870386419589150),(1194,819735405792378934),(1195,2596440616365613470547852388515854),(1196,869295344068010120),(1197,3547439),(1198,792729753295634571),(1199,106115489980589),(1200,139101174358189),(1201,9150548936445525671993),(1202,1040432131183337622),(1203,2434136757675242939008448914014232),(1204,10671571083),(1205,8523265060698026549423),(1206,1117010367815278650),(1207,96768768688287),(1208,1117010365936230430),(1209,70729134154481968390389898),(1210,87421510426771),(1211,102815008759955),(1212,130870573684138970530070550),(1213,824241204979908742),(1214,792729753094414482),(1215,1058448728581857446),(1216,842269348257251467),(1217,792729752087707787),(1218,96217939001494),(1219,1116998272918937664),(1220,10671472667),(1221,309521583996834513707028119608),(1222,3416411),(1223,127243796441494256620191782),(1224,136902151168153),(1225,138548666703896),(1226,128653464559646),(1227,963865988372881454),(1228,1121523863517593783),(1229,1044962120432017583),(1230,102266259619903),(1231,1040432130981970062),(1232,1134992872366907451),(1233,1089973374874558525),(1234,761945),(1235,12886433856),(1236,118209782341791),(1237,1117012564959494239),(1238,886401642488316187993707167782),(1239,6789226065278232838282),(1240,102816149790859),(1241,2231297803637913398598737577820174),(1242,15704383591),(1243,134702658117778),(1244,133055269232743),(1245,8486340030308973068315),(1246,3481969),(1247,15704899695),(1248,21270041529267106473128252600175771673),(1249,792320313167227027617648738321),(1250,309520072064607570598071566368),(1251,8486484158686758821927),(1252,9298010295746184970396),(1253,124524082331790107717861432),(1254,109412398870109605912657962),(1255,12214329375),(1256,2596309380213084992759750101041178),(1257,9150454358654328406168),(1258,2028404384168011861222355525255174),(1259,2596420795723314992150918662979598),(1260,990879339733221515),(1261,1035945575596540038),(1262,8486488679882062651526),(1263,930969599633477189230731780152),(1264,1094495120471548039),(1265,2231218579102619369014793282600998),(1266,1094503917571063974),(1267,1116976274834137143),(1268,309513724207903388917081309210),(1269,9150422825756194070571),(1270,10671538311),(1271,930969599633477187580793126968),(1272,7084261359569871495198),(1273,235228254685759019721720832026),(1274,443211248450728961655387136022),(1275,3481963),(1276,32644945066126123295170586),(1277,103915594293390),(1278,96218677321870),(1279,3416427),(1280,599232499111751435999570624679),(1281,1794264),(1282,106114684657821),(1283,11677474865),(1284,4362477615),(1285,136904768725208),(1286,93697912764113224678694934),(1287,14020088508102268911676),(1288,14698414144),(1289,12885639232),(1290,87421577486478),(1291,9150449786876590481433),(1292,91819892490375),(1293,14430126230),(1294,1032517256366100332483091071036),(1295,10671513742),(1296,12953518253),(1297,14430027926),(1298,1657393389933256752),(1299,981902378993967162),(1300,1794263),(1301,7084252354570109820987),(1302,127008023068814),(1303,1116998273120706712),(1304,7084387452663326171179),(1305,8043744272225300602907),(1306,96217938968711),(1307,981902378188660782),(1308,96217938993287),(1309,4612194984015327363120),(1310,12765709898993713274909),(1311,119861129642079),(1312,10671538315),(1313,10671595659),(1314,86441406115155582617075737),(1315,86441664356061815668711446),(1316,2596440616365613605679483058634778),(1317,693282995252667918627511648273),(1318,2596448044005849295427189585887257),(1319,136903627784342),(1320,13356005721448725102666),(1321,10551947470165694996502),(1322,702645106968354840),(1323,127008023134358),(1324,32039338462675541940060166),(1325,1035925232752582790),(1326,824246153117778006),(1327,15200693646216236204092),(1328,106115221553213),(1329,2596457946921626782605488307961888),(1330,316948317427443049505212481562),(1331,2596440616365613470553899903827994),(1332,309517654766505787482681237533),(1333,2596440616365613470552250971996182),(1334,86441553675596823252877329),(1335,121510532145287),(1336,133606166692055),(1337,111060809007239),(1338,1914098568693375024),(1339,15637946537),(1340,136905574105303),(1341,8486331036855090659496),(1342,101167351095319),(1343,86441406115155032525709329),(1344,869295345343209638),(1345,1044962122311065769),(1346,1121523315976364201),(1347,127008761110663),(1348,104575551798932477927702547),(1349,94904034426425421198606367),(1350,100615985414279),(1351,15638249639),(1352,767558490878627124790486777887),(1353,106115422879915),(1354,10671472663),(1355,127008090284242),(1356,11622025295916583059516),(1357,1121530462130938039),(1358,1769629),(1359,309521583996843522003848036386),(1360,1020120927506593305098088939608),(1361,106115221536936),(1362,12953518141),(1363,7121285483450149871763),(1364,37783285803524145908793406),(1365,940909693458982192140555878460),(1366,2596428236965589565145073655873568),(1367,12953550897),(1368,869295345074692249),(1369,972895731106177177),(1370,7121294487350735511691),(1371,124524082079557739037982752),(1372,16309338339),(1373,96718677800186443045756969),(1374,21270041529267106473128252600175763470),(1375,284378990019264943820358941187833030701461579550392354),(1376,118209782210702),(1377,995414277253963912),(1378,972895730300870791),(1379,579425459663930092505896403078),(1380,8560329705972183711912),(1381,8929061901822569136274),(1382,8929264565456209174663),(1383,1040450275608289415),(1384,136902151110809),(1385,792320315380849830561017430048),(1386,11806479192865622065184),(1387,1121529912375042229),(1388,1121523315305275561),(1389,708130114515642441191771029529),(1390,8117414166480538542228),(1391,896317493198766215),(1392,127558852821207),(1393,123616834470152191827386402),(1394,10551929453568162258958),(1395,30225248662412552634171410),(1396,136902151209143),(1397,127006881923177),(1398,9150422813659485626426),(1399,1094493471136735379),(1400,73753441132041179422449815),(1401,1094493471136465043),(1402,133606367912074),(1403,13288857739),(1404,86441553801713007995387935),(1405,851282596369686674),(1406,13288718411),(1407,103370499912668569821437974),(1408,127007150301319),(1409,127558852468871),(1410,127008090284179),(1411,8634116677866290757767),(1412,11677417518),(1413,100615985512595),(1414,8782738975628045114824239985582122),(1415,2596440616365613470554450263621658),(1416,1121523315305357481),(1417,136904030486712),(1418,136904701386921),(1419,842269899086995622),(1420,100615985504398),(1421,101167351849095),(1422,16644907185),(1423,2535600817311215543840439949131810),(1424,104575551798932480008347677),(1425,972895730300936330),(1426,118761685434503),(1427,136352797999223),(1428,6715331001493094449206),(1429,118210788794518),(1430,9150404751430072582169),(1431,106115154436265),(1432,114852675792881974466011165),(1433,96768768458795),(1434,37783101309038718284464145),(1435,30225137972940911122120731),(1436,96718677800160054565314592),(1437,117269494144196338226946082),(1438,37781330205425513064038426),(1439,9187455916698049331334),(1440,1094501717473673363),(1441,74959009283906837427200087),(1442,12214681654),(1443,128655075172406),(1444,12214722614),(1445,12214550582),(1446,111063963394187),(1447,8486322025257252274310),(1448,71032878224384719387189382),(1449,136904768495797),(1450,896312544523829383),(1451,8633913992245169733770),(1452,70729023428980979902234762),(1453,12214829110),(1454,102815008792718),(1455,106115221594269),(1456,7121294492848293650486),(1457,1049465169229701254),(1458,12214288438),(1459,94905289007702009469853725),(1460,869296444452053046),(1461,86441553689108172293513230),(1462,96218677100583),(1463,127558852501670),(1464,6789226074074862731402),(1465,711630866820227102),(1466,309519165923766777377276010522),(1467,968375087236792467),(1468,98416425255046),(1469,579425458483194356600140841094),(1470,8634058120078233428106),(1471,8633913992245169840270),(1472,9187329830204281888943),(1473,16616688737389691836617105506075492358),(1474,18777373869610950943143966412403654673),(1475,1040432681274695830),(1476,14698594390),(1477,788210208669253766),(1478,14429708423),(1479,15772106810),(1480,2596440602763759090789631479980054),(1481,8523413684433464967302),(1482,29922832695026112912244742),(1483,11179006164834193850394),(1484,837768498281513018),(1485,96718234961208694821560337),(1486,12282224775),(1487,9187577528183787217046),(1488,235228254538158043884542935057),(1489,7932816107608877383704),(1490,127008761372838),(1491,1040432681274720431),(1492,837731656990597167),(1493,824256600088977543),(1494,1062978720112394410),(1495,2596440616365613470547852388548646),(1496,111225640025577860217970735),(1497,127558852731046),(1498,423413275872637151597155319834),(1499,13355929156955920621615),(1500,963870386017198219),(1501,828762947891486858),(1502,788217355763269766),(1503,11585118260682304167978),(1504,972883634733523097),(1505,815247750492995727),(1506,10671538191),(1507,121506236194840),(1508,101167351980179),(1509,986380138286637190),(1510,91819892392071),(1511,11208482951),(1512,1103483076057931942),(1513,2072825),(1514,133603548201018),(1515,6752296548333794738314),(1516,6752224486891466080280),(1517,101716571013289),(1518,6862977020473640075402),(1519,16980066362),(1520,477901983772133113061960728634),(1521,91819892457607),(1522,118207567487111),(1523,106114684657835),(1524,12483264570),(1525,30831298194872739230449698),(1526,102816552435775),(1527,56826413423925238221193367),(1528,810742502202212376),(1529,106115422945461),(1530,11745353878),(1531,96768768532615),(1532,1049465168759963790),(1533,8486466138244425801862),(1534,9187577528183787217063),(1535,136904634204327),(1536,13577380161131920097327),(1537,1053944579802652841),(1538,911162559004888583535338512432),(1539,21270041529267105661471528201503375389),(1540,8597223194671640666322),(1541,828762948562706598),(1542,136902151168176),(1543,788216806007496734),(1544,1022570813503065311953541259275),(1545,133603548414016),(1546,1121523315976298665),(1547,103915594293407),(1548,1053941280395296874),(1549,16711614617),(1550,1139516820946280621),(1551,8929061902373466046630),(1552,15771877406),(1553,87421711728787),(1554,8523265057399357448367),(1555,7932942225441410891910),(1556,136902151209113),(1557,6899834472126385078406),(1558,100615985537171),(1559,9150639029324163661929),(1560,128658296397871),(1561,981870484633411611),(1562,139101174431925),(1563,54408119017795615619891334),(1564,869293696008708238),(1565,8486371567602402451558),(1566,6789226075725204021383),(1567,5801308935653081399160779732934670),(1568,69520060747404500412448832),(1569,133056342974519),(1570,1116991675178483832),(1571,7121276479000144109688),(1572,963853886832238615),(1573,8633913996085943459883),(1574,7896044219949998620695),(1575,963870386016215063),(1576,264946673646399610962649014289),(1577,6641602578040122032144),(1578,1035926881885814886),(1579,9150620988537844391975),(1580,128150749096656005726191675),(1581,767558490878627124790486679583),(1582,106115489988665),(1583,708130114515660468784554287129),(1584,87421510344839),(1585,792320314938127972792055226400),(1586,792320313167227029817208856601),(1587,2596381181641910281517685511733265),(1588,10603733055),(1589,10603716655),(1590,133055269232695),(1591,105564793610287),(1592,50183103494235256947628264095243165710),(1593,792357796103220073476047437872),(1594,792357789867635083321893388336),(1595,109412398870107956040917039),(1596,6789226074625692450975),(1597,1117019716348870695),(1598,5801001906877113450976767297970193),(1599,824246153319104598),(1600,100617059295385),(1601,529891233185522663486773149782),(1602,112736502093620529255030818),(1603,297140974678129550238199193634),(1604,27112816739),(1605,2535600817310809674953263623241762),(1606,50184320141681686332046676450519367720),(1607,87421711753363),(1608,27587070084458534076700648891946116545352124661794),(1609,2069053383298060412922936460328966),(1610,133605024809046),(1611,309520677302469799986300674090),(1612,96768768688267),(1613,8633913992245169700999),(1614,6789226074074862731407),(1615,16712106168),(1616,963817603619627039),(1617,40379641283045988764378922220847063072),(1618,64683988425959420795035681),(1619,128657222656086),(1620,64684025391511763684540502),(1621,75263528306183828612259895),(1623,6287980307530981752333064588427319),(1625,517286689427102108695301729244003095109658)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6443a28c830ec9 0x5f40bd80ab0326 0x20546518721194a 0x1c2e421870b1002) (w 0x30e2641c3990f59 0x1dc1e883d30672 0x328e52988d9189e 0x5bc1ae80771665)) (q (w 0xcfc3d64b33818a 0x32961e983d50732 0xf42656c07704c9 0x32d61ca8cb18672) (w 0x180c5994ca5994a 0x177c3f14cb79172 0x313c3da85468fc7 0x164c24284ed0e8a))) (q (q (w 0x23742b3833b088e 0x1eb42ef851d0fc6 0xa3414588410e42 0x320a223c0c504d2) (w 0x1ed61e9892f054e 0x127c65cca0f1081 0x32ee46e87b50eca 0x18cc65ec5df1081)) (q (w 0x111c65b86fd1976 0x329c097883f018a 0x111e2d285a71072 0x177c19d88dd0c65) (w 0xa3414588410f5a 0x328c45c83d307a2 0x2444653844706e2 0x3142d385a51072)))) (q (q (q (w 0x111e3c2870b1002 0x300c641c3951905 0x210a651c3d307aa 0x60c3904447888e) (w 0x5ca652cca50eca 0x3141ae8cb79232 0x1d1465a87649977 0x1c843d681870306)) (q (w 0x329465fc28d0516 0x32963858785088e 0x6043b285a51945 0x1e1465f8ca50e8a) (w 0x111e42184470e16 0x28ea651c5a5107d 0x169441c883f093e 0x32d43b283830b4e))) (q (q (w 0x1eb442082691002 0x3296385828d0516 0x5ec50f85ed029d 0x26f462c45ed8126) (w 0x4140198b56997f 0x2f0c0bd817d026e 0x169c2d285ed0182 0xa2c3d68447194a)) (q (w 0x17b6421870b051a 0x16946018c170f59 0xf4c1ea892f1086 0x111e223870b0bda) (w 0x24422f6c4850225 0x4bc64a470b8b4e 0x187c4568b32982f 0x111c2ce8846992b))))) (q (q (q (q (w 0x329611c8158888f 0x112660c4810969 0xb2c168810f0056 0x43e0178b628057) (w 0x210a5b1c1df1925 0x16744214447888e 0x5f4654817a9927 0x58e22081629953)) (q (w 0x330e1e182db06b5 0x14ba662c5a11221 0x1eb2663c5c50b3e 0x16944214cc98736) (w 0x333629d883f1997 0x31412782e306b1 0x33461038ca2999f 0x1f4a669cb891221))) (q (q (w 0x22b46674ccd999a 0xb744f14ccf913e 0x333c33b86b305b6 0x1aca16dc379018a) (w 0x210216ec0c50c8a 0x81c42381bf0dd2 0x6d45db46e9907e 0x17c435a852513c7)) (q (w 0x2efc14d85e90bea 0x22b43618c1106b2 0xb7433b81bd0372 0x81c1bc80c50d66) (w 0x304613c88408a4b 0x332c41f86e90a4a 0x1eac41d882712c6 0x205466687d30fd6)))) (q (q (q (w 0x1ba64008447108e 0x3141278a1d0c8d 0x28761818caa92c7 0x258a655c7070905) (w 0x1d1424284b50936 0x178416e8303061a 0x287429242dd86f2 0x81c60882dd037e)) (q (w 0x33343748ccb107e 0x1eac41d8827102a 0x211c22387d30fd6 0x14ec65142dd9002) (w 0x314557824e8a4b 0x1ba60dc8371040e 0x5ae12a816b05dd 0xb8612a82e102e5))) (q (q (w 0xd7a093c1270255 0x6e42f88127196e 0x3140de82e705c6 0xd4c17281728257) (w 0x14742a34963818a 0x49e09385f0943b 0x5ac1c081bd0372 0x256c5338359177e)) (q (w 0x31431986030cca 0x245c385870282d7 0x328e28e8840955f 0x33340628aaf06b9) (w 0x20043c28c17088e 0x211c42285dd11ba 0x20c374894c955f 0x169441f82e10102)))))) (q (q (q (q (q (w 0x18cc533860112b6 0x1eac41d8827118a 0x33343e987eb018a 0x23743c28c17088e) (w 0x2abc1c088450bba 0x1ba616e8801108e 0x9ec03f88bf107d 0x244442087210b56)) (q (w 0x1f4c40080c50dd2 0x33443c28847088e 0x1ba640084470fa6 0x2abe48b8cbd0e05) (w 0x18cc300895b05c1 0xb863f58cbd118a 0xb8465bc07f0e41 0x305c0628aaf06be))) (q (q (w 0x24d412a42e18f0a 0xd7465d866f05ce 0x258c1af4aaf818a 0x191c32689170c02) (w 0xe041be812b04aa 0xb8465b80c5155e 0x1fac3d5883b104e 0x2102095c785182e)) (q (w 0x802170c25104f6 0xe0c5cb4963894a 0x258c03f876505c2 0x31409589110e42) (w 0x2532095c785182e 0x7f410281bd0372 0x1ba4668812a85c3 0x111c66688470fa6)))) (q (q (q (w 0xf42095c8431002 0x1ec39046e98676 0x9440de81b9129a 0x1d943da8269049e) (w 0x299c1ae83830702 0x245c3d5883b104e 0x314319895b0e06 0x258e15e85c08f6b)) (q (w 0x31429d82071139 0x294254823c913b 0xb45198089120a 0x169c08c817b02f2) (w 0x245c668835c814b 0x21142ee80a50e06 0x4ac29288dd108e 0x200406284470fa6))) (q (q (w 0x305e13a8b1e955f 0x5f41ea80c71271 0x954127807704d2 0x27e424485c29273) (w 0x81c1ae88ad0de6 0x20fc41c8ca3018a 0x16942d38489908e 0x4ac40080a5155e)) (q (w 0x21142ee84470fa6 0x27b448240a5908e 0x5e40be805d026a 0x242c17680c713f3) (w 0x13c2874aaf8c92 0x18fc17581b5129a 0x6e40be85f1018e 0x93c03b81bf037a))))) (q (q (q (q (w 0x27fc4ad86650d82 0x81c06287030c66 0x2abe557824e996f 0x241401a84ff09d1) (w 0x5f40bd8a1f026e 0x100404b85e8999b 0x22404786c5120a 0x20e40da8ccd00ee)) (q (w 0x20f42f885a70c7e 0x6dc0df81bd0372 0x20fc1038cb7155e 0x1d9413481f10b4a) (w 0xdf448d83d307a2 0x2941b883830702 0x209c42288dd0bba 0x1fac06287ab1076))) (q (q (w 0xb742928801108e 0x29622387d30256 0x1b1649a8c591081 0x5ec48b811906b9) (w 0x95449c80770cba 0x253249cc207018a 0x22744fb850d00a6 0x177c62c851d04de)) (q (w 0x5ec03b82511082 0x1eac41d88270232 0x24e40dc81bd018a 0x169441f82070d8a) (w 0x32f43da46c58a4a 0x20fc10385250d8a 0x12a451946c58b4a 0x172c2d384890402)))) (q (q (q (w 0x122642385a50d8a 0x1d94362c4a90401 0x122642384890706 0x93c420827b0e41) (w 0x20fc1038525018a 0x111c3e988010b4a 0x1ed624d82008a4b 0x22b437989399972)) (q (w 0x191c37a8938955f 0x2abc1ac82e30a4a 0x20fc1038847018a 0x1fac05284890b4a) (w 0x1f4c400812b05ba 0xb8c1af4939888e 0x180c0bd85250232 0x22fc36d807712b6))) (q (q (w 0xf4c1348841144a 0x20fc103893906e2 0x31405284890b4a 0x211c22387d30fd6) (w 0x210c09582dd1002 0xe5c66440a59926 0x20c04085f48257 0x20e62787848103)) (q (w 0x94216ec3430905 0x32cc1ae42e3918e 0x19e445686a50dea 0x1962223c0c50cee) (w 0x10d42ac40a38146 0xd62292c2f70913 0x28457348bf840e 0xd66062835d06b2))))))) (q (q (q (q (q (q (w 0x2de2463c0c714a5 0x2e1c17d805f17ee 0x17c5ac4939839e 0x15b627e856c955f) (w 0x161a541c1f91505 0x22b41ac45618ac2 0x24240d28677063e 0x151a573c207018a)) (q (w 0x69429085818b02 0x1bfc33e89bd15ce 0x9e429d80c51212 0x13bc45b8c008a43) (w 0x3145e286c0916f 0x4bc5994ae792b6 0xb1c16582fa9667 0x1f5c64e8ca896b3))) (q (q (w 0x169c41c8b330f0a 0xc0c4218801014a 0x19dc30089170786 0x229c462870304d2) (w 0x332c41f853909e6 0x1784062883d11aa 0x2054400884706f2 0x9a418189389667)) (q (w 0x17840628ad50786 0x155c1804bc586f2 0x16fc2bf8544993b 0x329c45388410a3a) (w 0x1bd44de8ccb107e 0x2f1433b86790cfa 0xde42f080c51666 0x211440a8801108e)))) (q (q (q (w 0x32044884b33814a 0x26f41348c049903 0xf0c0fd867d04c6 0x1d144c4832113d2) (w 0x3144888c810126 0x205440083790bc2 0x14745c485d5014a 0x20f4665883f1082)) (q (w 0x1f4c5998845108e 0x267c1908bb493d3 0x320404987451312 0x29440a88011222) (w 0x1f4c59989e91712 0x13ca4f4c845108e 0x20f446a853d1822 0x275a599c8151002))) (q (q (w 0x1e144c480771822 0x17842d38839025e 0x2ed640a880106f2 0x169441f85211081) (w 0xb543d5883b104e 0x20041bc85e1014a 0x2ccc2668845102a 0x13ca290c84713d2)) (q (w 0x210a3d5c53704f2 0x2ed459e45218a42 0x20fc103884104f2 0x205440088470b4a) (w 0x210c29085d513d2 0x196465185be8a43 0x1bd4529835b013a 0x19dc33c861f115a))))) (q (q (q (q (w 0xde42f082d5018a 0x200409780a50afa 0x16fc2ad8c9e9077 0xc0c64a86f31946) (w 0x20ec56a83c304d2 0xde42f080c5025e 0x148440a8801108e 0x31fa41dcccb107e)) (q (w 0x29408c8989010e 0x17843da844693d3 0x159c292444786f2 0x18c3d6862702fe) (w 0x71c04382630422 0x12fc3eb8c7916e2 0xf0c5e282690606 0x1e144f4844715aa))) (q (q (w 0x178406285b11076 0x2054400884706f2 0x332c41f80a50a42 0x2ed42d844479072) (w 0x14ec1038c11167a 0x205440084470fa6 0x2e24665883f108e 0x111c0b28cd2888f)) (q (w 0x48432c85c08a4b 0x22b430c86f506b6 0x127c06286770cf2 0x241c0e682348243) (w 0x9a4181826504c6 0x48456a83c3178a 0x24c36287450eca 0x31441c8c8113d2)))) (q (q (q (w 0x211c1bc85e105aa 0x111c2be88151002 0x14943c280a50a42 0x28cc59e41219712) (w 0x81c5c48c110d8a 0x332c41f81210fa6 0x205440088470a42 0x1ea460241219926)) (q (w 0x8d62f2857109de 0x151a223c1c7183d 0x2e5c3604521899e 0xcdc60d4525840e) (w 0x1ea653a867c8c4f 0x1ed63a281930e41 0x1c8461681910ec9 0x5f44f6805d120a))) (q (q (w 0x1e1416a80eb1202 0x205405287b51942 0xac17c41218242 0x218a015c2c70362) (w 0x1d7a17cc8d7136a 0x15cc43d47b5861e 0x20ee477829e8fa7 0x92446bc26501a5)) (q (w 0x9261348077036e 0x20ee0cc80a11075 0x2652477c283078d 0x24413349018b4a) (w 0x27a6299884e920f 0x1fc2480c9010f21 0x1cf253ac57b0aee 0x1d02596c9e7165a)))))) (q (q (q (q (q (w 0x1cd24f3c9e7142e 0x285e2248c4f01aa 0x2cce3a083a90e75 0x67a5c4c2790dfd) (w 0x6fc4ab419f802a 0xbea4abc5790a7a 0xe1c43c4b97833a 0x4bc3ee4bb58ede)) (q (w 0xd741238908978b 0x188430f89170cee 0x259e15c8966848f 0x2cf2608c1cb183d) (w 0x91c46c824b049a 0x2362123c379025e 0x13cc5878601048a 0x4bc1bc8247118a))) (q (q (w 0x132c2638584848b 0x6dc18182fe848f 0x1fb2125c253078e 0x4f2126c83901be) (w 0x5c629413d8282 0x4bc3f241418022 0x31e6022811698a7 0x2e5a628c27718a1)) (q (w 0x27ac4384b978342 0x245c33b8cc298ff 0xec2640c6210c3e 0x1872195c32b054a) (w 0xec62f2853704f2 0xbba649ca9f1801 0x178412248919122 0x179c5c442458756)))) (q (q (q (w 0x1f4e3e988429713 0xcf619e85670b29 0x10f464ac4450221 0x1ed63da8772993f) (w 0x29d441e85790fd5 0x4400b86ac8fd7 0x26e443346ad802a 0x24de1d489369373)) (q (w 0x29d63c985710f15 0x5400880170d31 0x4c409985f49943 0x328e2b385928263) (w 0x15dc22b891308b1 0x2a2e1038a8a9227 0x1fda653c231033d 0x31f43944c439886))) (q (q (w 0x1e3a654c8090f1a 0x2d9c4294b7396e6 0x203c438887f0ee6 0x202c103886c996f) (w 0x1fec2ba887e9973 0x330e07582fe997b 0x33260d881b3051d 0x203a5d4cba91015)) (q (w 0x2132665c7e50aea 0x46c3ee4ca99952 0x214c097880e999b 0x33c03f8170999f) (w 0x334e2b987ac99a3 0x266619781f51331 0x1d5442387d50ee9 0x20e42bb884a99ab))))) (q (q (q (q (w 0x211c2bb886a99af 0x214c2b9883899b3 0x1d945b3883e99b7 0x252c4b68cb70ae6) (w 0x15cc43b4cdd99b6 0x2d6460f4cdf9082 0x564222815e99c3 0x57e1ca865a82b3)) (q (w 0x3062671c5ab137d 0x3292672c76d140a 0x4bc42a4ca58732 0x15544594ce79022) (w 0x32a2674ca5707de 0x15c44074ca998d6 0x4bc38d4ceb900e 0x5b403f872319db))) (q (q (w 0x3fc0d14cef82e2 0x15c44334cf181ee 0x2ad61cc8ab499e7 0x21ca67ac3ef1165) (w 0x304267bc811040e 0xe3432d4c118362 0x33ce679887a99f3 0x2a5a67dc2f51199)) (q (w 0xfbc2334cfd8872 0x54008871699ff 0x272e45389ca8e2f 0xe6c32d4d0189de) (w 0x5c0ce839e9a07 0x341e2a785929a0b 0x31ea1e6cab50799 0x81c64b8baf096e)))) (q (q (q (w 0x31ee1cc865a956b 0x34263b0811d1005 0x1522685c53710e9 0x307a649c5371926) (w 0x15c445b4d0d97fe 0x29ec5008c1e916f 0x1cac28e8c049403 0x34463988d0f8e52)) (q (w 0x218a689c2a50f89 0x21c268ac807113a 0x21ba68bc80f113a 0x294c3b34d198a3a) (w 0x7d42724d1b948e 0x2f841e84d1d8396 0x15dc41f4be196be 0x10245cb4d1f90c6))) (q (q (w 0x348e062880c9a43 0x3472692c573107d 0x34a65408d278aae 0x34ae55181cb07aa) (w 0x34b643285771081 0x5f409b8b1b172d 0x1f5e3eb89af02f2 0x26be5cb81d31775)) (q (w 0x19aa5cbc57110e1 0x2c2a0ebc00f03ae 0x68c4664bbb828e 0x272a697c0f305ea) (w 0x248c34c84ef018a 0x562698c68f0d5e 0x233409b852d00e2 0x562038c2f51a5e)))))))) (q (q (q (q (q (q (q (w 0x4dc0bd805718f6 0x5fa02bcc2d0d22 0x9c02241598112 0x303e0498c0e804f) (w 0x31ba1b6c0fd06d9 0x3b45d14c6f8486 0x2f660758bd89747 0xd6a50bc2d5142d)) (q (w 0x3141ae435b818a 0xd7e062835e86bb 0x1b0238ac0c50e29 0xed456d46c1818a) (w 0x3060d980c095b7 0x1b2262dc57b18b5 0xcfc5e046c98ae6 0x317e1da8c5e9783))) (q (q (w 0x230a632c3a718c9 0x178c60248c38bce 0x14960628524980b 0x2a424e1c3a91385) (w 0x31ac1204a918af6 0x31ee0cd8c8a8483 0x245261fc0c5187d 0x31463a4915818a)) (q (w 0x31f61db8c7c98eb 0xb6a015c2cb0055 0x66417042db8b9e 0x188e258862285c3) (w 0x319a4abc3b312ad 0xecc1d84c678316 0x299e0628a668763 0x1872638c0c518e1)))) (q (q (q (w 0x14d411a461d874e 0x25360cc894c846b 0x2242587c0c5161d 0x15e430948918766) (w 0x301e0628c068c27 0x244a4dac9b51a21 0x177464944ad895a 0x2de0c680b69227)) (q (w 0x2afa0d2c3a90349 0x14d426a4abf8bce 0x316e1da8c5a89ab 0x3012461c3a91185) (w 0xed45484c058a6a 0x22fe06288be9523 0x31f263dc4cb18f5 0x15ec3114c7d895e))) (q (q (w 0x2a2e0628a8a8c47 0x1872618cc3118e1 0xca432d461d8bca 0x2a8c1c686ea98e3) (w 0x90c645c3d107aa 0x34460a486909927 0xf441cb86eb07a9 0x334e6698c448dd7)) (q (w 0x30d210ec2310439 0x2c6c4bd4c358652 0x5e40be805d1792 0x33443c74d2f81fa) (w 0x3346635874f0e56 0x1cb43a8807f1579 0x342c3e98c6b0f22 0x11c43a84abd9086))))) (q (q (q (q (w 0x11c43aa4d339086 0x34de0678a469a6b 0x1ca269cc29706b5 0x34ee1038cb904f6) (w 0x1c024d7cbc9135d 0x21d4238827b129e 0xc0c3a8887b0e5a 0x90c44387d31926)) (q (w 0x10640be47019086 0x139427182f51927 0x130c645832f09fe 0x90c55887010b5a) (w 0x11044ec81a889c7 0x33243cb4701896a 0x90c27183d51546 0x34f657688008f2f))) (q (q (w 0x31469fc94f1395 0x21ec406887508e2 0x1e5c18187511086 0x90c55887d3110e) (w 0x3044551479789c6 0xcbc67d81789a83 0x33ec0a5869099f7 0x2eec1218d41159a)) (q (w 0x1e6267dc4c30b62 0x13d427b86f30706 0x272c45388ab0ee2 0x11c4062853700ae) (w 0x21ec406887d10ea 0x20cc3df87511086 0xca467d85ab10a2 0x2b346a08303065e)))) (q (q (q (w 0x90c55884e30f2e 0x4943ba40578fa6 0x200c24f876089c7 0x1e665a18d308f2f) (w 0x2ac607c8b1b02f9 0x52c0bd80610931 0x2b3625a8435035a 0x1cb43a88a7f0f21)) (q (w 0x1e5466a885494ff 0x1d340c387289687 0x16b45a187e30f1a 0x335663587d3157a) (w 0x58e25481630969 0x90c147823919aa 0x18041e98269065e 0x31ac3e98875118a))) (q (q (w 0x26fa66ac05707a2 0x61c3a34cfb8b5a 0x1dc26a1c7870e46 0x1d4442187910faa) (w 0x35160c3870e8fab 0x180455e87d51a85 0xe4463587d3118a 0x15c1218cfb19aa)) (q (w 0x1fc0c18b6a957b 0x1e4439688510ee2 0xcc46454b6b98d6 0x29b255ecabd0486) (w 0x61c63e4cd5819e 0x1e1439088011072 0x33544284d478e8a 0x1d443c8872d101a)))))) (q (q (q (q (q (w 0x23143008abd1a8e 0x2af602b8c6b0fa6 0x2af266ac32f0cb5 0x12045e04abd9a16) (w 0x90c1988aa31a8f 0x1cd255ecabd1a93 0x6043b74a5594aa 0xe346224d4b8f1e)) (q (w 0xe3c67c4d4d871e 0x35462d78abc9a9f 0x31126a9c181148d 0x2b7402c4d55872a) (w 0x304432d4add87a6 0x2b741ca839919aa 0x12d45508441129e 0x33c6a98771094a))) (q (q (w 0x1e44406887508e2 0x2af43a8884310f6 0x1f4c4628601114e 0x352402b8c6b1aa2) (w 0x15e1218abd19c6 0x2af652a81811a89 0x1f1400880151a09 0x2b7611b838d1332)) (q (w 0xf544cc82431545 0x1e3a02bc0570666 0x1cac3a78cd1030e 0x196c37580569333) (w 0x15c61a83d10736 0x12d421f8cc68dd7 0x15c1e98c11894e 0x30d4375832f1a06)))) (q (q (q (w 0xcbc1e8405780ae 0x28942d28c188dd7 0x32845cc8c59137a 0x331e19480570f92) (w 0x69c52883ff0d11 0x283c2de838918f6 0x1e5c3b086c30dea 0x28940b186d10da6)) (q (w 0x14743cf87ff100a 0x314404880f1006 0x22d427b84f50b4e 0x203c404851d11ea) (w 0x3144008aed1016 0x22d606288110b4a 0x204440587e31011 0x272c51282a299a3))) (q (q (w 0x1d52671c8a70da2 0x338e67184710fc6 0x21a428e829318ed 0x81c5d78ce310fe) (w 0x1c0c4ff88a70da2 0x218c2388d008527 0xa4e14988710e9a 0x20fc671c51d1809)) (q (w 0xa4c4238845107a 0x2faa149c8a70da2 0x31dc25d88f1098a 0x2bfc2744d038a3a) (w 0x1a7c23889cb09da 0x2b9c06388470e0a 0x1d54398807f0f2a 0x1bcc36886331a06))))) (q (q (q (q (w 0x133438189ff114e 0x6dc2ed89350d82 0x2bfe1038baf032a 0x2ad657f8ab510fd) (w 0x1d34364855d1225 0x21cc41f87b7105e 0x1b441498ab510e2 0xfb2149c8a70dc6)) (q (w 0x116434384d307f2 0x31c03e81e3034e 0x1b045d789cb0aba 0x32e423886c915ce) (w 0x1d3c4cc872b10da 0x21e442087bb10b6 0x1804668829310ee 0x18cc371869f126a))) (q (q (w 0x229c38285db118a 0x8e445a85a503c7 0x16a41348cc70446 0xf4c1e883030662) (w 0x3372149c0570dd6 0x28940b186db0c06 0x169441f894b0b4e 0x1b6c3018cb687db)) (q (w 0x21c42d38a2502c6 0x252c1f685730b4a 0xa4c669823919be 0x16a413483290dd6) (w 0xa4e02b83d107a6 0xa4c1f6c5a5137d 0x1c02149c0570486 0x26745078ab10936)))) (q (q (q (w 0x1b4436988a70dea 0x2044404851d180a 0x1b442a543f986e2 0x13bc1fc80c5114e) (w 0x6c41d182691a2a 0xa5c68b82ad046e 0xf2c2d481eb1502 0xa4c1b8824300ae)) (q (w 0x15c0f58a811a4e 0x202c44e886c87f3 0x2a0414b83f90d0f 0xa4c2d4837103d6) (w 0x1e5c51d43f980ae 0xfe455146d39022 0xfe614982430796 0x1bae46a81eb1a51))) (q (q (w 0x93c63f82071a49 0x169c66e866f126a 0x334c1ca8b59036e 0xfe42e9896d0dd6) (w 0xa4c2d4823704d2 0x15c2d2824300ae 0xdc42d386d287f3 0xe64404880b0da7)) (q (w 0x16a4497832f1732 0x15c14983f907aa 0x1bae02b85a91752 0x32da0f1c0c503c5) (w 0xc0c0f148b58b4e 0x1bac1978cc70446 0xf5419880570b52 0x131447341e387f2))))))) (q (q (q (q (q (q (w 0xd7463b88f10142 0x266628e889d040e 0x1a24540c4a11661 0x272c0d384f5153e) (w 0x1d3436484710aba 0x1edc417885919ca 0x1bcc3718999107e 0x1c0c4ff8917114e)) (q (w 0xe6445a4999818a 0x22d62d4832f188a 0x22741ae82bd166d 0x21cc67b87550d92) (w 0x22d44cc8861108e 0xdc416a827504de 0xcc41978303125e 0x1c0c48b88a70dc6))) (q (q (w 0xa4c1ea85a9018a 0x79c47348b580ae 0x11c42ae80a11396 0x1d3c364835d0446) (w 0x216c65c86871942 0x22d443b88791082 0x1c0c371891703c6 0xb5437580c5114e)) (q (w 0xcbc181892f06e2 0xfe41ea85a90662 0x2dd2050c0570526 0x1d9466d8a33093e) (w 0x252c4b6883f0b4e 0x23840928b7483c7 0x21c42d3877319b6 0x252c4b681e30ae6)))) (q (q (q (w 0x284669839919be 0xf542d4832f125e 0x28602b829307f2 0x78e0d384a10d11) (w 0xfb402b85a50141 0x1d32050c0570486 0x1e620f3c83f08e2 0x1eb40088015002e)) (q (w 0x15c2ce80a08527 0x2860e3897e80af 0xfb643a853510cd 0x1d2a1fccce31875) (w 0x2142250c83d08e2 0x46c52246878faa 0x147442187950eaa 0x21ca344c0c5180a))) (q (q (w 0x219c60286891a32 0x34d442346898ee2 0x19ec522878e8dd7 0x180434488410e9e) (w 0x31445388c50da2 0x3332344c2f9101a 0x16ac3434799818a 0x1a1e29a88c50c02)) (q (w 0x1f4c062887510ce 0x46c4e047d5901a 0x16b43ea48b58a6a 0xc9469b87908fab) (w 0xb04140862b0cce 0x1dc40f288430e5a 0x1b8c69f86bf048e 0x22144628601114e))))) (q (q (q (q (w 0x31438286bb09de 0x1dba140cd330fa6 0x21043a7878f1a6e 0x231430088670502) (w 0x353c344880d018a 0xa0617c87d30772 0x33c6a68799101d 0x21143b987530f26)) (q (w 0x1f543e982f90502 0x21cc29c886a8503 0x11c41c187328583 0xe0c400432595da) (w 0x3352192c3250eca 0x24bc1e983d5071e 0x1a261468cf88a73 0x130c5b78a771199))) (q (q (w 0x31c23ccc5ad039e 0x14b23eac28b051a 0xa2c14686bd184a 0x266602b87de92ff) (w 0x32843d6847111e9 0x310460c863117e2 0x16b41818329188e 0xa3413483b907a2)) (q (w 0x26641468d4f0516 0x1e643ef48f580ae 0x34a3ccc05711ea 0xa3432d48f580ae) (w 0x8dc1c688f51333 0x14e43cc833107a2 0x1f4c2778aa08f33 0x34cc43382f910ea)))) (q (q (q (w 0xbe440680c5114e 0x14ac5c548f58fa6 0x23d45588093143e 0x15c069897f0faa) (w 0x6043c549c18f32 0x29546a586870ed6 0x23d43e989c10502 0xf4469182d5051a)) (q (w 0x15c069897f0faa 0x14d443a42818f32 0x57c140887a8d0f 0xa2c14687d507a2) (w 0x14aa140c05701a6 0x120463c452b8116 0xb4401580ef0fab 0xf44145828d0746))) (q (q (w 0xa2c146815f0662 0xf4402b879901a6 0x21d2015c2810662 0x1f4c343815f9a7e) (w 0x21ec4338d231a66 0xf5419883030f32 0x1a8413042818056 0xcbc14086bd039e)) (q (w 0x15c069802b07aa 0xa06536878e8057 0x26d4405874f109e 0x12fc1a7479989de) (w 0x73408185a5015e 0x2e6415282fb05fa 0x22d43d048f5818a 0x2e643d68bf10d5a)))))) (q (q (q (q (q (w 0x346c3c746ad9942 0x17042df87970a3a 0x1e642c2832503ce 0x1b8c37986011686) (w 0x229c462855b0da2 0x2bc17c84bf0ab2 0x31c08185a70b4a 0xa9417d82fd039a)) (q (w 0x23d446a82690d5a 0xc962d282f8815f 0x26ec3c580cf0fba 0x23d4057883d0e96) (w 0x155c17d40af91aa 0x3402356c1cf0b0b 0x2aa437547998a6a 0x1bae3cc84ef03ce))) (q (q (w 0xf541e882690da5 0x1512369c5a51012 0x2f245f047a1937a 0x1b4c146828b11ea) (w 0x174c44c830307aa 0x202c408880f0bae 0x201c2d288091a7a 0xac2d480d3018a)) (q (w 0x8cc5cc45d780ae 0x24bc1e98261065e 0x175c4bf81cf1272 0xac2d480d3018a) (w 0x281414945d780ae 0x276a41ecc410da7 0x6b444cc17b00ca 0xe8c5e48ab11786)))) (q (q (q (w 0xf44146828b015e 0x15c2d480d307aa 0x88c0f140af8056 0x1dac58f82931662) (w 0x15743d9882d100e 0x16243cc84f709ea 0xc0c194832f0b16 0x1bcc3718247015e)) (q (w 0xac2d488d5114e 0x169c47041e38bae 0x1dcc28e85899662 0x128245ac80f10e2) (w 0x2bc0f183030dd6 0x229c37985a5116a 0xac2d485d711aa 0x2bc18186ea83c7))) (q (q (w 0x16940f1887f10d6 0x78e2eb802b11aa 0xa2c1ca83f91831 0xf541e88269051a) (w 0x23541dc883c87f3 0x128619783290606 0x13bc3cc8aa903cd 0x34c1fc83030942)) (q (w 0x235445386d100ae 0xa341458d548943 0x1b4a41ec3d507a2 0xc0c194832f188e) (w 0x18c2369c8d5107a 0xc0c1ea83d1072a 0x1d5415184711396 0x1b4c250c4a1108e))))) (q (q (q (q (w 0x16a406985a503c6 0x23542eb802b00ae 0x13c42918a8083c7 0xa4c2c5855d0446) (w 0xc0c194832f0d92 0x1bcc371876f015e 0x1eec2eb88d5114e 0x202c43288791062)) (q (w 0xac2d485a510da 0x210443b874f08e2 0xe5465040af83c6 0xf541e8828d0516) (w 0x148e1cc895e89e3 0xc0c194832f0526 0x78c057829389e2 0xac02b85a901a6))) (q (q (w 0x1ef42ac40af91aa 0xa2c1d182d3054a 0x169425f83d507a2 0xac02b85a901a6) (w 0x1dac0c6872683c7 0x169445a86eb0e96 0x175c46a88a70de6 0xc0c057802b0b52)) (q (w 0x1bac43544f183c6 0x23542d284f110fe 0x78c18185d70056 0x1dbc0c6872a83c7) (w 0x78c364c74f09e3 0x175c25040af815e 0x169405786d311aa 0x15c01585a901a6)))) (q (q (q (w 0x34c46a80af0526 0x2be01580570b52 0x73c1e9805f12e5 0x10d463c41e392fe) (w 0xa941688bab0ab2 0xf5414683d105a6 0x26f41fc42938662 0x31141d18b9918b2)) (q (w 0xa2c14986311942 0xcc41ea83d1051a 0x235419284bf015e 0x16a406985a503c6) (w 0x3012015c02b00ae 0x352c3a740af9a32 0x6ac53784b48527 0x57c147814908d6))) (q (q (w 0x75c07e806f02f2 0xc961818cf319f6 0x231430085af16d5 0x33ec67983250482) (w 0x6aa192c32f0056 0x5f40bc8149011e 0x1f8a0ebc1d701fa 0x21c462281d70482)) (q (w 0xcbc192887f10ee 0x9a46798c8b0652 0x11d454e41d78056 0xac3ef81d7064b) (w 0x1c9a0ebc5ad0a72 0x75a1fcc86504f6 0x21c61341d78b52 0xaa417f8b71039a))))))))) (q (q (q (q (q (q (q (q (w 0x128607e836d00de 0xaa29cc1c70cb5 0xbea2ebc1d71352 0xf3c1c683630a72) (w 0xf4434483d48a73 0x175c12081d71136 0x30646718ca08483 0x175e14682691876)) (q (w 0xbe445386d117e6 0x226c67985391136 0x9040eb887d10f6 0x175e14585d68a73) (w 0x118c1b780b312f9 0x175c13082f505e2 0x57c23586d10056 0xcbc32d820f071e))) (q (q (w 0x229c29c83030652 0x75c67982f90482 0x16b42d4887b10fa 0x307c0f58a0083af) (w 0x328465f85d68483 0x90c17c8b990c62 0x152a178c28b051a 0x1bc4ce453989de)) (q (w 0x1b4468c85448baf 0x21f467982f9114e 0x21d40eb8d2309de 0x2672344c87b10ce) (w 0x169c3cb46d39a5e 0xbc41ea46eb8b86 0x226e01581d70da6 0x1e5c08e8afd0921)))) (q (q (q (w 0xf945af88030ec2 0x1b44352888b09b2 0x13bc134825b180a 0x28f226cc1b70a3a) (w 0x1564379841f0d4a 0xe5416987610dd6 0x58426c83cf06e2 0x169c17d836d1006)) (q (w 0x12fc17c889b054a 0x2044404851d0d12 0xac0eb86d3018a 0x14743d28c04879f) (w 0xf541348c0089b3 0xbe445386d109de 0x3f453687948da7 0xbf442a8755018e))) (q (q (w 0xa942d3832b0e62 0x22e41ea881105e2 0x1e32445c2f90c66 0x1d3406380fd14da) (w 0xcac68782fd109a 0x9a417882a50b4e 0x13641ea880905f2 0x1b4436980d31116)) (q (w 0xf3c31988a71172 0x1a240eb82f90056 0x340c1c08b0c879f 0x29b43c544d9840e) (w 0x212c3a580c701fa 0x169c195872705fa 0x13640698c3b054a 0xf5445c87b304d2))))) (q (q (q (q (w 0x229c4de89f70de6 0x218c0628c590c66 0xac1e7886b100e 0xf3e34481d705f2) (w 0x13662bf8aa50b7d 0x2cc424f85a71095 0x222e1038b0c8da7 0xe5461d889b81a6)) (q (w 0x1b4c3b583d106e2 0x201c26c85470db6 0x17ac134851d0ae2 0xf542b8886304d2) (w 0xbe41e7857110d6 0xa021e7c68903ae 0x213c3a780c701fa 0x169c195872b05fa))) (q (q (w 0x15c440582f1054a 0x2a94445428190ca 0x21b4134828101a6 0x202c06286331172) (w 0xf5417c88650ae2 0x1a240eb802b079e 0x229c36885388503 0x21ac51288628657)) (q (w 0x175c45386d10656 0x75c17c802b05e2 0xbc614082690652 0x212c0988a8906bd) (w 0x20b43d985bb0b4e 0x16f44d2858c8657 0x13c35a85f50656 0x225c5db850d036a)))) (q (q (q (w 0x1b4436a86a50d86 0x8464884bb09ee 0x256c30186c1049e 0x81c42b882d0f66) (w 0xcae1c0851d11e2 0xcac36686db1a05 0x1432195c7b30702 0x180c361835d0916)) (q (w 0x151c42586db0da2 0x283c2df857f0b4e 0x14742b885d30656 0x18f435b432b840e) (w 0x2edc25d81b5191a 0x1bec4ad86c3137a 0x81c19586fd0de6 0x218c61d851d01a6))) (q (q (w 0x174c2b8886b100e 0xbe416a826905e2 0xca4181868903ae 0x2bc423142f18502) (w 0xdc41cc86ea8657 0x1474178868907a6 0xa0419783291732 0x1e8437d43cf83ae)) (q (w 0x147427782f9079e 0xf3c0628aa8879f 0xa5c2ac43cf89de 0xe643b684250e2a) (w 0x156c2d3884d07a6 0x229c30186e30b0e 0x202460c80c50c66 0x12fc17c802b079e)))))) (q (q (q (q (q (w 0xca4181868903ae 0x13bc1788281065e 0x156c212832a879f 0x1e64371846b0b0e) (w 0xf3c40880c5114e 0x12fc17c802b09de 0xa04181868903ae 0xf4c1cc8c548657)) (q (w 0x229c37986d30ed6 0x201c43180c50a3a 0x75c17c832b10d6 0xa0419783290d12) (w 0x1de42ac432b85e2 0x1c545908297083e 0x169c425849f079f 0x1bf437986030d4a))) (q (q (w 0x31541cc876b0da6 0x201c431851d07a6 0xbc4195857110d6 0xca434481d7097e) (w 0x2c3a178c281065e 0x213c24f81251966 0x21b443c83830b4e 0x1c0c4c688a70de6)) (q (w 0x2b043c7432b818a 0x34c360807700fe 0x1cac1e982690516 0x256c195876f0732) (w 0x32842b880c50c66 0xbc443688651016 0xac1408329065e 0xa0634481d705f2)))) (q (q (q (w 0x226a178c5890ee5 0xf5441e837104d2 0x203c062863307a2 0x31dc2688bae8657) (w 0xa2c2a380d318fe 0x31141cc83d304d2 0xbc41958329065e 0x229c4de89f70de6)) (q (w 0x147440780c518b2 0xcae43f887710e2 0x151c06984cf18ed 0x122e28e8269188e) (w 0x169c47083cf10a5 0x1bf437986030d4a 0x1474407877305e2 0xbc643f887710e2))) (q (q (w 0x1b3436d852118ed 0xdc413480d31116 0x203c1e883d5107a 0xf3e43f88770a3a) (w 0x1dc03f8ac10f25 0x27fc368848a8977 0x12ec3608647113e 0xf4c1348c4701a6)) (q (w 0xcbc62283990e5e 0xcac17883cf0652 0x21dc434880f10e2 0x12fc344828110fe) (w 0xa060eb802b05f2 0x95c690842f1759 0xb1c5bb8a7b0e12 0x338411b81eb0746))))) (q (q (q (q (w 0xa0401583d107aa 0x95e14085a503ae 0x161c6008c170a89 0xbc62778883110a) (w 0xcc43a8847310ce 0x229c371830302be 0x316445789bd018a 0x33cc0eb8257101a)) (q (w 0x146420d84668657 0x98c130823f05ea 0x34c145821307a6 0x57c23584c10656) (w 0xa0440680c50cb6 0xca467981d70056 0x21d412b8303065e 0xbc211fc87d07da))) (q (q (w 0x11cc36886e30d76 0x15c43cc88a70e0a 0xbc614b871484af 0x8fe14085a5047d) (w 0x902195c1b1088d 0xf541cc83951332 0xf3e0eb823f07a2 0x148c06985d704ad)) (q (w 0xc0c403873f1732 0x34fc2358a9c84af 0x8fc6798257018a 0xca4181802b03ae) (w 0x75e1e7832f0662 0x221c29a852318a9 0xf3c194832f03ae 0x169443e8875047e)))) (q (q (q (w 0xa042d2887b0502 0x8fe2d7885083af 0xd6a12bc4c319e9 0xf3e1c182818236) (w 0xac0eb85ad04ad 0x288a20dc1d71a82 0x13fc1f784e905ea 0x75c015841b065e)) (q (w 0x8dc66483a28837 0x13a417a8ce8888f 0x11ce19784ff07de 0x34aa11cc23902c5) (w 0x106c01581d708e6 0xcbc14689388057 0x144c4bf82608837 0x73c20d86bd0986))) (q (q (w 0x78a239c02b03ae 0x1af423984bd0b52 0xae0eb802b0836 0x14b20ebc32916bd) (w 0xc0e24329872a 0x66431588e70c72 0x13142648bb68007 0x8b415d81df0006)) (q (w 0x1b04545835d04aa 0x245c4ff8935040e 0x4bc29d86210c4a 0x77e197832a8007) (w 0xaa20dc43111f9 0xf2c60844738b46 0x11cc0158c350482 0xf541cd8cd48483))))))) (q (q (q (q (q (q (w 0xac12083d3186a 0xe6e4588a7a8483 0x29543ab818d0e21 0x16741204473957a) (w 0x14d440342418056 0xa341ea448b9016 0x30d459789308977 0x30cc3c344c192c2)) (q (w 0x130412044c582ba 0x95c02b42418056 0xac120859f01a6 0x1af202bc02b0b3a) (w 0x16742d184c303be 0xac120859f00ae 0x1be0378d2e80af 0x19aa0efcbcb02f5))) (q (q (w 0x14c2120cbc90cbe 0x22c1318bad0476 0x1a3a11dc2190812 0x1b9212bc6990a6a) (w 0x2d456544c18272 0x19141e244cf8602 0x51c52e897a89a3 0x4dc075873289b3)) (q (w 0x148634984908a27 0x219a29ccc850ac1 0x167443f45898b4a 0x16ee04388e88b1b) (w 0x21f221fc43f0ab1 0xc7c47745bd8b46 0x19402e89da8baf 0x11240a584d88bd7)))) (q (q (q (w 0x29e053811089b3 0x19c41e187db06b5 0x16ac26141118cfe 0x10602080728c7b) (w 0x1e44039c4b11085 0x191e205841c8c8b 0x193c4f6465f806e 0x20fa33fc00d1222)) (q (w 0x2b2a344c78d0962 0x3e400785a717c6 0x7c414a468f8b5e 0x1b5625887908da7) (w 0x169c039868f0f21 0x1a3e07f850480e7 0x73464d407380e6 0x20444f987748dd7))) (q (q (w 0x1de62d488428e13 0x1e2a039c0730cfd 0x1e5233fc84b095e 0x1ca3d0c855095e) (w 0x52c0ac40738d1e 0x1f6e04488988d1f 0x193e48880730c9e 0x2240498241029d)) (q (w 0x16a40be817913f2 0x30c03989110c9e 0x1a3425787b08c9f 0x213c257878e907b) (w 0x1d1c257873490d3 0x13bc1908aac9107 0x30e44ae80149117 0xd3e152834e912f))))) (q (q (q (q (w 0x17542ec85cb1115 0x22662b28a789117 0x222c134805f1101 0xbdc179892703b6) (w 0x12a422184730ab2 0xd3c44c89ab096a 0x169425f842508ea 0x21a444185a90b3a)) (q (w 0x3f4078867f107a 0x169c327807301ee 0x20f62128a1a869f 0xd3e2d3864f069e) (w 0x193e48284b10d19 0x1a3642084b10f1d 0x1e32213c4271435 0x1e42440c84d095e))) (q (q (w 0x1912441c851095e 0x128c25a8475069e 0x2eec322c34f1106 0x1a4404489dc9137) (w 0xd3c32280731136 0x3f426c8178869f 0xd3e3228073069e 0x136632280730fb5)) (q (w 0x1cc0be80930481 0x136452e8073120a 0x906322834f0186 0x1be21a7cb0b0c89) (w 0x25ec1a780b117ea 0x191412080fd00e6 0x191412080fd1482 0xd3e06188428483)))) (q (q (q (w 0x2c1459181a31749 0x108c54b44d987de 0x16ac2618cf508f2 0x2892322c8830482) (w 0x1f6e2ea85d91182 0x9ec5b984b10e41 0x291439f44b18d1a 0x81c45c88010efe)) (q (w 0x12c451287db0db6 0x2b2c4cb81b70963 0x50c081899f08e6 0x1cc2ec801300c6) (w 0x46434689110482 0x73c25889968287 0x2c42398301036e 0x50c327813f0156))) (q (q (w 0x106420a84990232 0x11fc24088b3086a 0x244412080730bb2 0x1a2426184b50d1a) (w 0x244449d85af0b56 0x55c120413f8c8a 0x128c48841438966 0x191466241438286)) (q (w 0x29c209fc143027e 0x1c2c09f824108ea 0x3f41a3413f827e 0x12c609f82410287) (w 0x77c17d858f09c9 0x22cc5668419056a 0x16bc120807308fe 0x4fc5dd85ab0986)))))) (q (q (q (q (q (w 0x12c41a784a3096a 0x20f21a7c5a703bf 0x75c03844b181fa 0x276438087d71906) (w 0x29a43b28c2d13f2 0x80422081e3146e 0x289c48e851d096a 0x48441c8841107e)) (q (w 0x16942d4859d0962 0xd3c06181df00e6 0x28da038c241027e 0x1d9454d8a6903c6) (w 0x247428e84a90886 0x20e4420883f144e 0x1c425984b10242 0x30c2d285a90b3a))) (q (q (w 0x90409f81df069e 0x11d436a80a480e3 0x1ce25a85af00e2 0x1fd439e888b0fe1) (w 0xa24556413f80e2 0x1df425787ec83af 0x9a413041df80e2 0x1ce039888283c7)) (q (w 0x1ca041ca170105 0x11d425a40738b4e 0x1ce03989110483 0x2f0463c434f8946) (w 0xc541878bc703b6 0xd3c0ef80730606 0x12c61a78882895f 0xa5c36d84af12f1)))) (q (q (q (w 0x12fc27785590a8a 0x1e8454b851d0cfe 0x10942228443018e 0x20f4537892b10d2) (w 0x17642e588810966 0x77c03985d10baa 0xd3c48884b11356 0x17f20efc4b10b4a)) (q (w 0x2a5c2fe44af8886 0x12c623c84370886 0x1cc1a7891103be 0x77e0c8870c80e7) (w 0xd3e0c781930e1d 0x21d443783c910a1 0x2bca1e4c7710e5a 0x1916039858f81ea))) (q (q (w 0x1cca327c3c910f1 0x64c3a741df83be 0x3d4348467f8e56 0x1cc07a84268d13) (w 0x1a3607489ec884f 0x1b560ce81a91199 0x1fe43f08c571291 0xa2451d470180e2)) (q (w 0x1e86144888a8e17 0x1644181855b1389 0x2e401f47d78b32 0x2b1201fc1090216) (w 0x29205cc07307e2 0x1ea45cd47db8b5a 0x12cc53847a98512 0x1ea45d087f48fc3))))) (q (q (q (q (w 0x4645bd870901a6 0x16a420c829702f6 0x110c063845f0ab2 0x1c4254883d086e) (w 0x12fc25980b900e6 0x41c59681930fc2 0xe1c4fa470980e2 0xd3c38780c70ab2)) (q (w 0x12a441e84370886 0x1ea603887190e62 0x21c443687a110c5 0x12fc3d481930e12) (w 0x250415747098fc2 0x110c2ac42af91ee 0x16a415787a1886e 0x1f8425f870903b6))) (q (q (w 0x191625980710c8a 0xa2455683c90545 0x2cb41a7864f0e5a 0x1c42ea85d90b96) (w 0x6a41a543c9820e 0xd9c0a483d1035a 0xf240ed817b0b62 0x12a421b845f0832)) (q (w 0x19142618cf5084e 0x2e40398071020e 0x324c59540b98966 0x2e45e3810781da) (w 0x904259892b00e6 0x6b62d188468173 0x2e41b3c7790149 0x1a6205cc0c300e2)))) (q (q (q (w 0xc8a1e4c1450292 0xf4c51b83a50126 0x1cc134827b07aa 0x1c8451f8071014a) (w 0x12c425a43238186 0x175605c83a588f2 0x19161448191121d 0x193e50f810502f9)) (q (w 0x1cc0388b930832 0x340478b068e13 0x16a42fe84c30e12 0x30a423f84b50886) (w 0xcec1a087ad0516 0x28ec1b883d307a2 0x1c4052849f0646 0x1d9432281db00e6))) (q (q (w 0x28fc39080b90d8a 0x30c2ea8839107e 0x30c2ea80a5035a 0x21d42d380b980e2) (w 0xc8e51480b8835b 0xf541e9834d1391 0x19161c3870a8bab 0x193a384c4a30171)) (q (w 0x219c454841907e6 0x21bc3a8898b01aa 0x1cc03885d90b96 0x29426181ad0646) (w 0x1d420d6c0710646 0x169c24081ad062a 0x12d423580b90b5e 0x169c03887f70e12)))))))) (q (q (q (q (q (q (w 0x2e42d3887b0172 0x168405c85a710fa 0x128c10040b98172 0x12d423f80b8835b) (w 0x20b44a640b98e12 0x6f40dc8857100e 0xd3c4a38b91037e 0x30a191c5d10b96)) (q (w 0x4fc38045cb8b56 0x88c596834f0646 0x10bc2988c6f03b6 0x11c11d8bad01a6) (w 0x10540bd814f00c6 0x286c22f80c70832 0x12a42138437152e 0x30c05280b900e6))) (q (q (w 0x9045e384b300e2 0x4fe03880c3014a 0x4fa0edc08f02fd 0x1c406180a5074a) (w 0x2e42d680b90b56 0x1c43ed8073020e 0x167c05c85cb0172 0xd3c0ef40718172)) (q (w 0x1cfc0c7876080e7 0x30e4f387e68173 0x1fcc3af8b750fe9 0x177443c41078ff6) (w 0x138c42a413f8bc6 0x90618a874c83bf 0xc6018802d08cd 0xc8e2ee85df10ed)))) (q (q (q (w 0x10560c581850e1d 0x109e038812f091d 0x283a271c0c515a5 0x1bcc2a4853191b6) (w 0x1e022e5c51d0da2 0x17463b187410302 0x28922ecc1890e65 0x33444745318a62)) (q (w 0x952380c07118ca 0x1c40df85790c96 0x1c261818aaa8c97 0x1c2e41185711035) (w 0x207a3bcc0ad0f71 0x1e3a3d4c5df0bc2 0x15e43fa47b991da 0x1ae415347db90ca))) (q (q (w 0x4fc43f46b98682 0x17660c285d88fc3 0x12ea400c57110c9 0x15c43b944bb867e) (w 0x218a41cc89306ee 0x198c0b6483f972e 0x200443b466380e2 0x20e61a888389003)) (q (w 0xf02434c3190be1 0x232440f488184f2 0x1cd40c787569107 0x318a2e8c5d10bb2) (w 0xc8c3f045d98752 0x222e48685d88fc3 0x223e39381bf0e31 0xfd61fa81d109d5))))) (q (q (q (q (w 0x2092445c88b141d 0x1fd2376c7a90dda 0x1c423d4c865037e 0x2922449c7570322) (w 0x1054449489b80e2 0x224e2ba887a882b 0xc04181829713a1 0x5b2454c1cf170e)) (q (w 0x1c40b8416d80e2 0x114e038845282e3 0x5ca0b7c07102dd 0x1c4248417380e2) (w 0x123e038848e8923 0x116a22cc07108b1 0x1c422b445b80e2 0x124e038849288af))) (q (q (w 0x18a222ac07108a9 0x1c44d9462980e2 0x225603888949163 0x29aa45ac071148d) (w 0x1c452648c180e2 0x229e03888a69193 0x18ca455c0711155 0x1c4382463380e2)) (q (w 0x1c0e03887028e0b 0x176a462c0711189 0x1c453345db80e2 0x1f7603887dc91b7) (w 0x2282279c07109e5 0x1c41d048a180e2 0x23860388b208743 0x301a476c0711551)))) (q (q (q (w 0x1c435f48ef80e2 0x23d60388ada8d7f 0x299247ec071187d 0x1c448a490d80e2) (w 0x24460388c5e921f 0x316230ec0710c39 0x1c464b491580e2 0x24c60388cb2923b)) (q (w 0x1f8a44ec0711139 0x1c43d547e380e2 0x1bfe03886fe8f57 0x32ea0b5c07102d5) (w 0x1c45d7493b80e2 0x251e03889569283 0x319a4a4c071161d 0x1c4122495780e2))) (q (q (w 0xec603883b0848b 0x32a24aec0711711 0x1c40af495f80e2 0x1e66038879882bf) (w 0x33ba4b9c0711a61 0x1c44e5497980e2 0x15e038805692f7 0x22da015c0710055)) (q (w 0x1c429048b780e2 0x1c60388bc48a43 0x8fa4bec1190925 0xcec2b7497f823a) (w 0x262e35184588adf 0x20e62780830ef9 0x116a4cbc03715bd 0xbc0ec441f883e)))))) (q (q (q (q (q (w 0xd0419d879c805f 0x984087826283b3 0x32842ef87c8821f 0xd061a0833b1333) (w 0x20324d2c5df0b79 0x26a608d811d047e 0x4bc3a884f91019 0x5c40b98b6b030e)) (q (w 0x181436d82e71172 0x13b443a827b0a96 0x171c3ef81d509d2 0xfbc42885cf0ba6) (w 0x1cb451680770f22 0x224c63682d51886 0xb9e23c84d883ab 0x224c58a81d5169a))) (q (q (w 0x31b416a8c4307de 0x18160168be483ab 0xb546218a2d03aa 0x144427541d598da) (w 0x31b41f785050066 0x144600682d51886 0x11dc2618b231749 0x3428883ef080a)) (q (w 0xb546218c6d1126 0x31b423c8892880b 0x26ae13482628a23 0x26ac55683030b29) (w 0x19c2e785d30b8e 0x2b842768b9300c2 0x224c67e88750986 0x144420284d90812)))) (q (q (q (w 0xb546218c6d07de 0x6140ad87709357 0x136402d80651356 0x2a5c21d8437080a) (w 0x31b416a8c430a22 0x10ec31a87908877 0x130c1f78b9300ca 0x101428884d90812)) (q (w 0x10ee63682d51886 0x2e4c60a856f112d 0x102403084c308ee 0x101421d882105ce) (w 0x310c63683ef1126 0x2240ea406185aa 0x310c6368061145a 0xc0c24141d585aa))) (q (q (w 0x31c080895705cf 0x208423b8cfd08ce 0x1f7c3c8872d03aa 0x340098b4d0112) (w 0x18451683ef0b8e 0x31b444982d51886 0x101601884d883ab 0x2a5c202842303a9)) (q (w 0x31b40308a2d0a22 0x3202030c2d51886 0x27420eac5d30b8e 0x300216fc2e505be) (w 0xc0c2768c750dae 0x9e42e385950b22 0x10162d0885085cb 0xd240be80fb0d11))))) (q (q (q (q (w 0x236444684e28847 0x208418181d68877 0x2a6c2ca84ed0306 0x12a42218a0b0ee2) (w 0x171c23f84b50e5a 0x1843fb85cf0ba6 0x24e4069446790ea 0x268a23bc30304d2)) (q (w 0x14463b883870b7a 0xf142ec84770785 0x119e233879088ef 0xcb61968bd10b29) (w 0x16861998add1a81 0x3f4231843914f1 0x11e423380610fee 0x25ac2d044399372))) (q (q (w 0x16861998ae907aa 0x1c1c49582e50fbd 0x144423f880d133e 0x1a441a4814900c6) (w 0x5f40bd80f901e6 0x10e42d0882110ea 0xb9603087f708ce 0x6dc1a78511126d)) (q (w 0xcdc3358c2d0ea2 0x23c3ef89af0d22 0xb9403b80930112 0x1cb414485cf0b8e) (w 0x119c21c85a11042 0xb9643a80610fee 0xeba1a7c5ab10a1 0x33ca1d7c1d307e6)))) (q (q (q (w 0x1843fb80fd068e 0x71221cc2e50fa6 0x18ec51782a103ba 0x6dc2fa82ff0602) (w 0x5bc129825100a2 0x324065861f113e 0xf1c4ab8677018e 0x3260c5807f04ee)) (q (w 0x7c454180a10985 0x2e1c1808a2f0542 0x1dc44a40a1839e 0x17c10a8269133e) (w 0x31c07f80f70d22 0x32406981cf0142 0x1efc41987510642 0x133443d85cf0ba6))) (w 0x15c410818b19e6 0x1fdc2e382e50fa6 0x28621c879100c2 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,47688224819178721033435256744558452750),(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,80273610948624),(19,11275460745),(20,11275526281),(21,1135043458492719232),(23,1035927981128999055),(24,118761685377159),(31,25577393810342749760629553623197782305482322657297),(32,5111746634093908827829634036105354),(33,828755250840281223),(43,136352395354240),(44,990895283658530964),(47,96768768655499),(48,16241319991),(52,703177750375228977241928114187),(53,16616688715103144019930474951534026758),(55,118209782210623),(56,2596440616365502790089456438468630),(57,85772108046369),(64,122406174417886809864421391),(65,963870386419859479),(66,163421989087055435124835434502),(80,1089973924362379281),(81,540496282285162547),(82,117660227911766),(83,7969691581907475783816),(87,911197017559765810368354246704),(91,3166841946425577600608726120151796729356886022),(92,6862891440529069260833),(96,869294244556415123),(97,9150449851754151936057),(98,516155),(105,1425454),(131,5111746631070487095783589878816794),(135,8597218666330316988586),(136,71117409826871167266238996423758839834),(144,117660630597718),(147,16616688732437931716369072554770653190),(149,9335016377732847435862),(152,122407096840672632358789126),(158,7896048723000072126550),(159,16912490617),(160,98967590600720),(161,127008022913183),(171,127008425836759),(172,87421510402187),(174,711654509138894875),(175,41210976781947583926406759763476463672),(176,10603716638),(177,12617752716),(181,11693407055853687609605208276125465695437935886367),(182,10551816850933027127318),(183,10551816850933027127310),(184,10551816850933027094542),(185,10551816850382935736334),(186,12550848575),(206,91819019944070),(207,98967590625448),(208,98416089710726),(209,124804368777350),(210,1427393350507997788962507854914683611738660898),(211,14905419600110310195234),(212,92918531571846),(213,95117554827398),(214,2040027),(218,23757373539),(225,10847144907794660253702),(226,10847144912192706764806),(234,710613550491288791009213022234),(235,2596428236965589565145073655742481),(236,9187347845152077373612),(237,87421510402183),(239,9298140883638609731611),(241,96218677297201),(243,8634040080387332194393),(244,124523196595302106745061384),(247,128104850071694),(251,12416262278),(256,2040028),(260,747749033136291575730863915022),(261,10994736874783114616842),(262,10994736881380184383498),(269,1053944579064430763),(270,1053939631262097546),(271,1053944578930204810),(272,1053944579064422543),(275,2072791),(282,7627097171416228316220263823319101),(284,103365972697245),(285,1135036314150101131),(286,990878240020267146),(287,16241877082),(288,8633760840166997958711),(290,309520676490623888115099762719),(291,13872528070710259392600),(292,3288653839),(293,3568530323273273278275974938840425835614437390),(294,8043744286519219970071),(299,1035908187906162799),(303,118210050646163),(320,11584825526706189361181),(323,12215107647),(328,12886352046),(329,711654513232969761),(334,1378131176279400466),(335,1378133375302656018),(336,842273747646120104),(337,9298276032309361516649),(339,136902151110825),(343,869296994879168658),(344,1089973376620331187),(345,1089971177462849682),(346,1089973376486105234),(352,1135035764393869423),(359,1103514962029281448),(365,309520977762821076142776508458),(366,136905573802137),(367,21270061700252434186419856638361157655),(368,247607957310063223079140941863),(369,86744486120295427717021710),(370,16712089719),(371,136905573474361),(376,11585361491348481859613),(380,15705358447),(388,123617129618052973334986786),(393,517290344804090521445893640713561082110000),(395,96718788228419618550841369),(398,842269348727054478),(401,16644055165),(402,1761437),(404,8375691108107611865245),(405,8929061902373466005673),(406,1121515066753458342),(410,1121521114201645228),(414,1121529912375025817),(416,9298280515572117897345),(418,1121523315305160857),(419,15503909014),(420,87421711663243),(422,1116994424628682904),(423,16242270298),(428,6368924221690545855929420603539496),(429,1414163272303001626),(430,1414163272302936090),(431,1414162721943142426),(435,14362787926),(438,968374537145278527),(453,1000293334364073782189368819741),(461,8486331036855090684078),(462,136355750281306),(463,1121502422369714342),(464,2596440616365539814190241200594973),(466,2040023),(470,981886983818403975),(471,1089998115967524999),(472,4464621008333423632416),(484,842260551895662704),(486,7121271971551621914763),(487,11585118260681968443421),(497,36271648864103302512951335),(502,16242229359),(506,1040455773166362759),(508,126450682699823),(509,15348159492071004618760),(513,1486246156249423882),(514,16980525146),(518,13355938164155175641165),(521,118208171581587),(522,86871888109601),(525,1094501717473943699),(527,12618523270815733563414),(529,1089989317995241614),(531,12765561280206010277919),(532,2596428236965737139097663600721952),(533,12885426234),(535,16913375425),(540,16241647735),(541,2596457941782695898039535400116238),(543,1094498968829313202),(547,9298010295745648115868),(553,12618104419557713788998),(554,12617969311018801217558),(555,12618104419557713788950),(556,12618104419557713690646),(557,12618104419007622332438),(558,96217938968715),(560,136903694680169),(569,86871888822305),(571,6490943056779763504144774376947744),(574,1121523864993988761),(577,136905573728409),(580,1099011914909556914),(581,126456320352314),(582,7932924197847889428614),(583,1558296054712647706),(584,1558296054712582170),(585,1558295504352788506),(586,128657693171867),(592,7932942225442484772927),(598,465523393786755840861655188370248951742470),(599,136904634507480),(600,16711917783),(604,23757406307),(605,106114617516185),(607,15705358563),(608,842273746303819929),(609,16242262243),(610,981871590654828571),(615,8929174493463661822102),(616,21269879158566001321336497119823183904),(618,13208413754460270772294),(620,1040450275607920774),(625,96718788498638895130804256),(632,85769423429657),(633,37783285789990254262222880),(636,1121502422637977753),(642,14429634695),(644,1040450275608019079),(649,55314223010125689078906904),(650,12416393279),(656,7017976196378346568448671849070602),(657,106114617548957),(658,32340979549718945017839630),(661,1058472370631991435),(662,124806650757288),(663,15906717873),(664,114861530536291476970496092),(668,34346715893769085497493515700750133352763471831074),(687,204517216788532),(688,7627107077052457967527538069012532),(693,139104932905176),(694,9335174024060367970472),(695,136903694753973),(704,7464243683368268650762276337819696),(706,1094499516370313382),(708,15772467302),(710,136355750314104),(711,1094493471136538771),(733,7932924206644854997131),(734,16241877116),(741,1020120927764879247327414280284),(744,864778000343957537),(746,623996740321928747607938793624),(747,792320315233275877970132860945),(748,96718788444595699669393440),(749,1909596618669015102),(756,14351864145614343323654),(757,1035945572442398854),(758,1121497472553894036),(759,73146875099735434166681735),(760,14315123789751604543522),(761,247605539200151558541587791890),(762,14942159955973048975366),(763,15089733908562725388294),(764,15089887040847405711394),(765,828762947421692051),(766,136905574105304),(767,111063963394207),(768,3514655),(769,3547451),(770,14429577351),(771,7490215860775293337742),(772,3514641),(774,3252501),(775,3318037),(777,93698170950976262201860146),(778,3514649),(779,3547417),(780,3416349),(781,3514653),(782,4464607497534541529120),(783,3383583),(785,26599578080272879938953242),(787,16711606425),(788,316948317427298918922094559246),(789,14499591230488700059682),(790,14647165183078376472610),(791,15532626932808100134920),(792,9298028306845622304814),(793,1945625415687979070),(794,96217939001483),(795,3186983),(798,16242204891),(799,3187043),(801,2711851),(802,37783101309053562094067729),(803,1053962172860842122),(805,316945899317405285277269049358),(807,7896026206101245640838),(808,3186995),(809,3219763),(812,540496280338980882),(813,133052987965608),(815,8634058103033588433031),(816,1058442130840871051),(817,2393477854722759284787159746428950),(818,3547447),(820,98416962224275),(821,100616455315603),(825,3121467),(826,80273610948675),(829,837756402579406875),(831,83570400436257),(832,3547457),(833,3285347),(834,2028466291749516060052333485178886),(835,16241254503),(837,1837523628649414722),(838,10671562887),(839,120407194779787),(840,133050705985670),(841,3911160145375637602314),(844,80273610948720),(845,3383639),(846,292181355580764792915323568154),(847,3449175),(848,16242204843),(849,3514711),(850,3383643),(851,2842911),(853,3514715),(854,8966158076143683952815),(855,1116972981198831736),(856,1053922586415644778),(857,11806479192865622130736),(860,136903694753961),(861,3449191),(862,9150625516330956480680),(863,4464634545523806371902),(864,11142315338119512449038),(865,3383659),(866,2039965),(868,85772108431393),(871,11437526296992653131814),(873,105565532856492),(874,9150625516328473149574),(876,10551929453568162258970),(880,94905289007684416478355482),(882,100615985512601),(883,9334890271995076182182),(884,136902151209141),(885,8633913996643820191879),(886,16913006721),(887,26296350451642499535708185),(888,38689684907728950354436127),(890,3416445),(891,122408203798455938494070850),(892,8486326530506415587462),(895,316948317427312446215597457440),(896,2596309380213084974732156176908313),(897,1873567821650051134),(898,1891582220159533118),(899,2007256),(900,940909693458729988909940834361),(901,1117019164310954048),(906,11585118278274758623261),(907,98967590600871),(924,684627416971264024),(941,16712106214),(942,127000640020519),(956,102266997989527),(957,56826413423925238221193362),(971,8043618171438351753274),(972,316949224417041257690812629048),(974,810744701695393960),(976,133605831188658),(978,12953518129),(980,1035927977369919527),(981,37783285803501053144326176),(982,963869287847886934),(983,13577366650333441130600),(984,981864992377716826),(986,9150404801458388541468),(988,1053929182612791326),(990,211),(992,810742502202335366),(994,98968060395688),(996,1135006073687965820),(1001,136355683942519),(1002,828754700681773190),(1003,5050894460774100711585725593124896),(1004,792320313167227029267520159773),(1005,126456051982448),(1006,316948317427298918922094592022),(1008,16913465473),(1009,4612217505313005748272),(1013,126458199982199),(1024,136354877857904),(1052,74961887021007882399752251),(1053,19949416080169151672434694),(1054,16309215382),(1055,1117021365884346474),(1076,960678044181140015910979174434),(1088,792320314938127972792055300143),(1089,864776897878794299),(1090,13208400242012188368931),(1091,15436464239),(1092,747749031476021552104815714321),(1093,2596457948433337581045924848066592),(1094,2629919),(1095,1035927973007777808),(1096,2393596696664114799487050347364366),(1099,7121253956603356496011),(1100,136905506996439),(1101,316948317427434059349931573274),(1102,38689980141187678482087983),(1103,3383599),(1104,37783285789990254262239274),(1105,716156463526002742),(1106,8486484160886587252763),(1107,1860057022767939646),(1108,314451316675143821529603333780578490384410),(1109,316949224417054772337985437752),(1110,3383611),(1111,3481959),(1112,272361317486784133336708333582),(1113,136354945843398),(1114,10551803340134145040406),(1115,316949224232560306153090056239),(1116,3547423),(1117,1058448728514674830),(1118,747749032988717620942231429162),(1119,11585037196439035723823),(1120,316948317427298932117844934678),(1121,11806425149669892284448),(1122,1927611017178497086),(1123,10552217703737335218207),(1124,316949224121776236378945110041),(1125,101167352135703),(1126,1117019716348870822),(1127,96768768655519),(1128,1094503917638443174),(1129,105565600006207),(1130,136354878636151),(1131,96768164479022),(1132,10551947470165694996494),(1133,38689980154697927004340250),(1134,136353804632183),(1135,136354878374007),(1136,12765561280206010277917),(1137,1089990967061094493),(1138,109408252772368),(1139,30225137972940911122120722),(1140,968374535870169230),(1141,130870942632534542473691168),(1142,4612217505313006092350),(1143,316948317427312444565524578333),(1144,14020088512500382261301),(1145,8117436689975294009492),(1146,10551785325185745502233),(1147,837771247731761298),(1148,2596309380213084992755351517659162),(1149,1044962122311065775),(1150,86446239585456102966550542),(1151,118208171548814),(1152,10604109854),(1153,11745353882),(1154,963850593868234838),(1155,96218677297287),(1156,96718788228420168709439520),(1157,3449143),(1158,38689980154698477364199450),(1159,27808651491857247890653210),(1160,10551803352778528759833),(1161,7464236255727811365850670078222370),(1162,15643401989337891323963),(1163,3416379),(1164,2580767),(1165,12953550905),(1166,37783285803524145505853482),(1167,1134987379708313724),(1168,864771402066083904),(1169,837749804301860922),(1170,6862904954082770862138),(1171,9298028310144627409052),(1172,9150548930945954291766),(1173,2072792),(1174,2072729),(1175,12953493680),(1176,63145347830456800377835441619514777626),(1177,869293696008708231),(1178,3481903),(1180,1040432681274704047),(1181,18136064199188363872485390),(1182,16712007864),(1183,7121253958802984001682),(1184,316948317427298927719261487142),(1185,3383607),(1186,16711688375),(1187,4722830383871055749134),(1188,38689980154698477364133914),(1189,1135043459901522039),(1190,2028404386284037923462673126735878),(1191,1117025763930808425),(1192,963875885588340800),(1193,963870386419589150),(1194,819735405792378934),(1195,38688024556625135568863249),(1196,869295344068010120),(1197,3547439),(1198,292188005484330322431146582048),(1199,708172432675303145585607303200),(1200,139101174358189),(1201,114852675792873176225456179),(1202,1040432131183337622),(1203,2434136757675242934504849286643736),(1204,10671571083),(1205,8523265060698026549423),(1206,1117010367815278650),(1207,96768768688287),(1208,1117010365936230430),(1209,337598327063339478570580705561847968497720),(1210,87421510426771),(1211,102815008759955),(1212,708167595790874558969841704982),(1213,316949224417027747441686331448),(1214,1558330689328922698),(1215,1089973916241469467),(1216,842269348257251467),(1217,792729752087707787),(1218,96217939001494),(1219,1116998272918937664),(1220,10671472667),(1221,15827837888383175671830),(1222,3416411),(1223,127243796441494256620191782),(1224,136902151168153),(1225,138548666703896),(1226,128653464559646),(1227,109413756493959),(1228,1135006073687965825),(1229,1044962120432017583),(1230,102266259619903),(1231,1040432130981970062),(1232,1134992872366907451),(1234,133053457375345),(1235,12886433856),(1236,133042987573275),(1238,886401642488316187993707167782),(1239,1040432681274564746),(1240,102816149790859),(1243,134702658117778),(1244,133056343752823),(1246,3481969),(1247,15704899695),(1249,96718788228417968880746513),(1251,8486484158686758821927),(1254,109412398870109605912657962),(1255,12214329375),(1257,9150454358654328406168),(1258,2028404384168011861222355525255174),(1259,2596420795723314992150918662979598),(1260,990879339733221515),(1261,1035945575596540038),(1263,930969599633477189230731780152),(1264,1094495120471548039),(1265,109420847456375717147140143),(1266,1094503917571063974),(1268,119854217388122),(1269,9150422825756194070571),(1270,10671538311),(1271,930969599633477187580793126968),(1272,7084261359569871495198),(1275,3481963),(1277,103915594293390),(1278,96218677321870),(1279,3416427),(1281,1794264),(1283,11677474865),(1284,4362477615),(1285,136904768725208),(1286,93697912764113224678694934),(1287,14020088508102268911676),(1288,14698414144),(1289,12885639232),(1290,87421577486478),(1292,91819892490375),(1294,911162559152462536124947824688),(1295,10671513742),(1296,12953518253),(1297,14430027926),(1298,1657393389933256752),(1301,7084252354570109820987),(1302,127008023068814),(1303,1116998273120706712),(1304,7084387452663326171179),(1306,96217938968711),(1308,96217938993287),(1313,10671595659),(1314,86441406115155582617075737),(1317,693282995252667918627511648273),(1319,136903627784342),(1320,13356005721448725102666),(1321,10551947470165694996502),(1323,127008023134358),(1324,32039338462675541940060166),(1325,1035925232752582790),(1326,824246153117778006),(1327,15200693646216236204092),(1328,106115221553213),(1329,2596457946921626782605488307961888),(1337,111060809007239),(1338,1117019162029252638),(1340,136905574105303),(1342,101167351095319),(1343,86447125038229971261702170),(1346,1121523315976364201),(1347,127008761110663),(1350,100615985414279),(1351,15638249639),(1352,11437373169657520209951),(1353,106115422879915),(1354,10671472663),(1355,127008090284242),(1356,11622025295916583059516),(1358,1769629),(1359,309521583996843522003848036386),(1361,106115221536936),(1363,7121285483450149871763),(1367,8633913992795529773222),(1369,972895731106177177),(1371,124524082079557739037982752),(1372,16309338339),(1373,96718677800186443045756969),(1375,34714232176001999533105540104646632769758310137890),(1376,118209782210702),(1377,995414277253963912),(1379,579425459663930092505896403078),(1380,8560329705972183711912),(1381,8929061901822569136274),(1383,1040450275608289415),(1384,136902151110809),(1386,11806479192865622065184),(1387,1121529912375042229),(1388,1121523315305275561),(1390,9187347847351838892209),(1393,123616834470152191827386402),(1394,10551929453568162258958),(1396,136902151209143),(1397,127006881923177),(1398,9150422813659485626426),(1399,1094493471136735379),(1402,133606367912074),(1403,13288857739),(1404,86441553801713007995387935),(1405,851282596369686674),(1408,127007150301319),(1409,127558852468871),(1412,11677417518),(1416,1121523315305357481),(1417,136904030486712),(1418,136904701386921),(1419,842269899086995622),(1420,100615985504398),(1421,101167351849095),(1422,16644907185),(1423,2535600817311215543840439949131810),(1426,118761685434503),(1427,136352797999223),(1428,6715331001493094449206),(1430,1116992773347090489),(1431,106115154436265),(1432,114852675792881974466011165),(1433,864786796167815192),(1434,37783101309038718284464145),(1436,96718677800160054565314592),(1437,117269494144196338226946082),(1438,37781330205425513064038426),(1439,9187455916698049331334),(1440,1094501717473673363),(1442,12214681654),(1443,128655075172406),(1444,12214722614),(1445,12214550582),(1446,111063963394187),(1447,8486322025257252274310),(1448,71032878224384719387189382),(1449,136904768495797),(1450,896312544523829383),(1451,8633913992245169733770),(1453,12214829110),(1454,102815008792718),(1456,7121294492848293650486),(1457,2069053383298171102396776995635206),(1458,12214288438),(1459,94905289007702009469853725),(1460,869296444452053046),(1462,96218677100583),(1463,127558852501670),(1468,98416425255046),(1469,579425458483194356600140841094),(1470,8634058120078233428106),(1471,8633913992245169840270),(1472,9187329830204281888943),(1473,16616688737389691836617105506075492358),(1474,18777373869610950943143966412403654673),(1475,1040432681274695830),(1477,788210208669253766),(1478,14429708423),(1479,15772106810),(1482,29922832695026112912244742),(1484,837768498281513018),(1486,12282224775),(1487,9187577528183787217046),(1489,968361341193633816),(1490,127008761372838),(1491,1040432681274720431),(1492,102258474098735),(1496,111225640025577860217970735),(1497,127558852731046),(1498,1134992875521056829),(1500,963870386017198219),(1502,788217355763269766),(1503,11585118260682304167978),(1504,118760209195161),(1508,101167351980179),(1509,986380138286637190),(1510,91819892392071),(1511,11208482951),(1513,2072825),(1514,133603548201018),(1515,6752296548333794738314),(1516,824246153117777944),(1517,101716571013289),(1518,6862977020473640075402),(1519,16980066362),(1523,106114684657835),(1524,12483264570),(1525,30831298194872739230449698),(1526,102816552435775),(1527,56826413423925238221193367),(1528,810742502202212376),(1531,96768768532615),(1532,1049465168759963790),(1533,8486466138244425801862),(1534,9187577528183787217063),(1535,136904634204327),(1536,13577380161131920097327),(1537,1053944579802652841),(1538,13577348635934797389872),(1540,8597223194671640666322),(1541,828762948562706598),(1542,136902151168176),(1543,96217066496030),(1545,133603548414016),(1546,1121523315976298665),(1549,16711614617),(1550,1139516820946280621),(1551,8929061902373466046630),(1552,15771877406),(1553,87421711728787),(1556,136902151209113),(1557,6899834472126385078406),(1558,100615985537171),(1559,9150639029324163661929),(1560,747786514375139103323181146126),(1561,981870484633411611),(1562,139101174423733),(1563,54408119017795615619891334),(1564,869293696008708238),(1565,8486371567602402451558),(1566,6789226075725204021383),(1572,963853886832238615),(1573,8633913996085943459883),(1574,7896044219949998620695),(1575,963870386016215063),(1576,264946673867810079443064709137),(1577,6863008500583537827867),(1581,11437373169657520111647),(1582,106115489988665),(1584,87421510344839),(1586,96718788228420168440864793),(1588,10603733055),(1589,10603716655),(1591,12885303343),(1593,792357796103220073476047437872),(1595,109412398870107956040917039),(1596,7969822194543208071302),(1597,37783396502000237560561704),(1598,86441553675605619815735313),(1599,9150639005139001606187),(1601,7896075762190894997590),(1603,297140974678129550238199193634),(1604,27112816739),(1607,87421711753363),(1608,27587070084458534076700648891946116545352124661794),(1610,995414275173564552),(1612,96768768688267),(1614,1094499516303065238),(1615,121506303754376),(1616,98967590600816),(1617,1121529913448792245),(1618,7121240444704224657556),(1619,98967926169768),(1621,136903694680217),(1622,96768768655375),(1623,6287980307530981752333064588427319),(1624,106115490029721),(1626,106115020071065),(1627,6369300612288459218998474782474287),(1628,1053944574902657067),(1630,1135043457754038391),(1632,1802393),(1633,828762947891486873),(1636,12148154542),(1637,1116994974384054330),(1639,9150566947541339070491),(1643,1035947775424913498),(1644,1135033564296872055),(1645,1117012568717582426),(1647,136353804116080),(1648,8929075414271926919334),(1651,9298140900131283918875),(1653,1117019163908300858),(1654,837719560550572048),(1656,1022435325195247754),(1657,136355684073591),(1659,9298212957725321977899),(1663,127008090284182),(1665,4237642543515028428393549876454362307396730914),(1667,1121529913448792243),(1668,8043618171433854951451),(1669,16241254447),(1670,75264561531072522774569140),(1672,8929066392227318743174),(1673,1094475326778867880),(1678,1040455771018895529),(1679,1053968771004162154),(1686,126458199466096),(1692,1414228693312036890),(1693,8633913928465642807339),(1694,9150548933144977547322),(1697,981871590386647073),(1699,12953395353),(1703,1089977225380847784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x73c2cf8a2f155d 0x9a4069887d1272 0x19dc1e389c309c6 0x62c67985d30c3e) (w 0xc8440684390f22 0x171c02b88210ea2 0xb9443d80610fee 0x73c2678a568193)) (q (w 0x1b042d5886e8197 0x270c4288677113e 0x1f7c03f827718fa 0x1e440c58cf30196) (w 0x1d44190880d0872 0x171c3e980571042 0x32443d80610fee 0x28b2065c2e50e5a))) (q (q (w 0x1a4403b8851080e 0x3fc07b817114a6 0x11ec67f40f7818e 0x3dc406446781e2) (w 0x174c05080c90196 0x2084396818b19e6 0x171c17287d300ae 0x10e43c880610fee)) (q (w 0xb943e98cf308ce 0x21f2030c0610fee 0x2c92050c80d15aa 0x11842a340c981fe) (w 0x21f41c387708197 0x3fe171817081ef 0x4c08142e380fe 0x78412742e5801a)))) (q (q (q (w 0x8c0f08b828873 0x94c128809b00a2 0x22e44ad817102de 0xe142de4023857e) (w 0x10e621c8c9088c3 0xf12233c59f10f9 0x8e34083c70046 0x92e340895b0495)) (q (w 0x133e07480e30d21 0xcfe19f83390cb5 0x18ca288caeb10cd 0x1a260b985a19172) (w 0x1645fb83951871 0x5f436bc441020a 0x24c02b8423143e 0x14dc069852308fe))) (q (q (w 0x1cb40c387910b92 0x1b5a211c43d0ea2 0x287c0be834917ae 0x11d4291843d0126) (w 0x1d4439681870f22 0xcc01a85108daf 0x1a444f688b712f6 0x1fdc11e8315026a)) (q (w 0x178c220805713b2 0x61c3c8806110f6 0x108c21e846b0ea2 0x1cb436b87df04f6) (w 0x314479880c8847 0x10f423f84230882 0x1d4439681870f22 0x2032211ca9d10ea))))) (q (q (q (q (w 0x2032288c0c502ea 0x63439646d78b5a 0x108e3a884230ee2 0x1f4e08980e918f1) (w 0x1a343488481014d 0x5e402e8423004e 0x12d2053c1af02fa 0x22444b4893992a)) (q (w 0x6bc0d9853701a6 0x6e44a686d6912b 0x21bc33087df037a 0x6dc495887d0a62) (w 0x199436886f305da 0x22544608633114e 0x43402384b50936 0x178c05380c7099e))) (q (q (w 0xcc41a187f710f6 0x20cc42e83030a2a 0x88c43a842300c2 0x351c14740a79442) (w 0xcfc3ea410d8c6a 0x6c4168842301d2 0x16b40868137124e 0x29c19f83d107aa)) (q (w 0x21ba086c423099e 0x18443e810d0fc6 0x29c19f83d504d2 0x21d421180eb0a22) (w 0x1f4a086c423125a 0x9c561428f888a 0x5f424084b51782 0x108c053833f021a)))) (q (q (q (w 0x4362408112814f 0x1dc2198c4810845 0x1cb40c184238952 0x29c3c88331096a) (w 0x1a043798abe814f 0x3141bc8633114e 0x64421143318bc2 0x108e39680a71042)) (q (w 0x330228ac0131305 0x64c39644238846 0x29c41084230ea2 0x108e1d4895c814f) (w 0x1a423e9c20711b5 0xe1c2ec48958156 0xae4c8802a912f 0x2222211c5370845))) (q (q (w 0x594635853704f6 0x23ce0e688ba9113 0x1d02215c0c50855 0x197c18e4937830e) (w 0x734615431d8b5a 0x3ec07a89208cbf 0x1a9e353849292bb 0x260e00a8011186d)) (q (w 0x2fea4d1c0df1161 0x86c10f800d0116 0x21d42f388208437 0x2612376c6ed0b3a) (w 0x8ac1ae49ab8232 0x2cb4061422b845e 0x8be25584b48187 0x1a9e09786a711b1)))))) (q (q (q (q (q (w 0x5ba4d9c8a7156d 0x251c3f249b580fe 0xd724ddcc31100e 0x31a421549c19232) (w 0x27260068646938b 0x272e00780f91595 0x176a380c1890e01 0x190c10549d1937a)) (q (w 0x624522420b8806 0x116e351845a8c87 0x1d12475c8eb0c65 0x6440c688151962) (w 0x27762408a9c93b3 0x1d940c1868d0f09 0x2d724f3c72113ba 0x21024f9c13918c2))) (q (q (w 0x2ba442280570bc6 0x1e144f980a5108b 0x1d940c98815030e 0x1c844f38745031a) (w 0x320c1978b1a93eb 0x29452e817d13ea 0x20543b2878513e6 0x1d140c9818d030e)) (q (w 0x279e390800d13ce 0x1d946168a431209 0x1c844ac8745031a 0xcbc1ea81f313ce) (w 0x61c6a3874483e7 0x7ce39081f30f0a 0x1d144c887e10055 0x320c0958765031a)))) (q (q (q (w 0xae422872103e6 0x4e4095cbef02f1 0x6340c387650f0a 0xd0c19d8745194e) (w 0x7c401580a50e42 0x1dea0f9c3d307a2 0x279c4bb89050292 0x2a43bd4845814a)) (q (w 0x1d9409e836f194a 0x329c42287850306 0x279c39089d30f5a 0xf440f8802b014a) (w 0x412054c1f307a6 0x4f43c281790182 0x27643a28765030e 0x1c841e880a90672))) (q (q (w 0x2a601580a513ce 0x2414060c14912d1 0x6343c2874512ee 0x2a41c887650306) (w 0x279c390802b014a 0x2d7404489048057 0x1d143b2878512ee 0x20540c981910316)) (q (w 0x1c844f3802b0242 0x296048831c8057 0x328a054c4dd0b21 0x27dc2ed413d8676) (w 0x177c4538a5e83e7 0x924176431d8a3a 0x98c01782608e43 0x130c0f68ac8805f))))) (q (q (q (q (w 0x17ca3a2c5ad16de 0xba417682bb013a 0x9fc34086650786 0x1d964d98633050a) (w 0x241a3bdc533114d 0x1a0c32a47ad83a2 0x211629d88a68d07 0x140e2e185030921)) (q (w 0x1f9245ec53d1179 0x2ea2482c0c502ea 0x256612982551a76 0x13400f820313a9) (w 0x18043ee816f06ba 0x3143818917118a 0x1fc446f89ee8407 0x329a4eac7f90bc6))) (q (q (w 0xf4c1e889d983e2 0xddc37686fe93cf 0x23124f7c3b90322 0xa0c43449f39316) (w 0x9f61e283c304fa 0x21d2229c68508a5 0x288437648698b4a 0x1d162d4874493eb)) (q (w 0x59463481850fb1 0x27e62d48874830b 0x280637689c50e05 0x2816439849f0ed9) (w 0x1ff20f9c1f30a1d 0x2b9250bc80f061e 0x286e3fb8791014e 0x2886427812f1015)))) (q (q (q (w 0x93a513c077128d 0x173c4e64a2984f2 0x1c3418a872e939b 0x2ba456e83d4945f) (w 0x24640b94a338666 0x16fa0b9c3cf0236 0x229c37983790abe 0x28de1a38842879f)) (q (w 0x28da51dc373034d 0x21d251bc0c701be 0xed40b04a3d8bbe 0x1843bd886e947f) (w 0xb3a3bdc80d018a 0xb3e1e983d103e2 0x219a520c0931435 0x10f40894a47946e))) (q (q (w 0x11e424181029493 0xaa41558690949b 0x295613c8a248557 0x151a52ec5ad0c8d) (w 0x297e3c787950f72 0xd458d85af14b9 0x15aa155c2ab05e6 0x29342ca456b88fe)) (q (w 0x29761d4842a949b 0x99a060c0c10555 0x2312532c089042a 0x262c533c6ed14ba) (w 0x207c5da83c49317 0x293459f870694d3 0xaac00682f30552 0x168446c40c18182))))))) (q (q (q (q (q (q (w 0xaae2d280608553 0xbce097800302dd 0xbcc2d0c07f0e39 0xa52179c57b0aee) (w 0x994108847f15b2 0x15cc411899f16ae 0x206c2bd87e7039e 0x1a0c14e4a4d8aee)) (q (w 0xd7c4e6837d036a 0xd7e2bb857b06ba 0x7ec13082691449 0x248404b881f06be) (w 0x1f9c0e780910116 0x26f42bb881b0af6 0x1884312891713fe 0x1f3c526807702de))) (q (q (w 0x20741a8812f05e6 0x27143c082ab17aa 0x295410642ab80c2 0x18e432081c50002) (w 0xe140f0862b0c5a 0x230c2ec80ff1162 0x19dc31289bd04f2 0x182000c1710c3e)) (q (w 0x328c296420d8b52 0x161419a81cb09be 0xbec3f242f3866a 0xd7e03085570af6) (w 0x13b440581d70e35 0x25920ebc3030b9e 0x1c6c4ab80d30aae 0xd7c19b8c4d0606)))) (q (q (q (w 0x203c030857b0fca 0x15dc403877f0ae6 0x1bb422482ab041a 0x34c03b8bdc870b) (w 0x1a0445c88c302e2 0x28940f180d28a5b 0x1b6c28581fb14aa 0xe14172852d0d9a)) (q (w 0xcdc626880b0a3a 0x173c4e2835f0606 0x202425b877f0556 0x15cc40782f3097a) (w 0x15ec3f28577100e 0x78e2248061041a 0xcdc62689570e35 0x1dfc15586ed0606))) (q (q (w 0x34c2248573101e 0x15ec3f281e3039e 0xd7e2bb820d100e 0x41c2c07f0e35) (w 0x15dc2bd85cf0003 0x14b606988050f3e 0x31c17e85510b25 0x1dfc2bd87e50a5a)) (q (w 0x202c0308573101e 0x78c0e784df06be 0x271437682f30446 0x15ec3f282ab00c2) (w 0x15cc4078577100e 0x169440441e3841a 0x1214626800085e7 0x20143cf877f0b9e))))) (q (q (q (q (w 0x11242b9880f1016 0x15dc40388fb01a6 0x1642000c57b0fca 0x184000835f8aca) (w 0x23ea000c573101e 0x1f942bb880703ae 0x22c4cf41d78af6 0x2e1c17d823116f2)) (q (w 0x13ac1f981d71272 0x201c2bd87e5039e 0x122456b41d78aee 0x2e64244c2a50ace) (w 0x203c542806103ae 0x201c2bd87e50ae6 0x12142cc41d78aee 0x88c5cc452d866e))) (q (q (w 0x15dc4038001150a 0x1f942b9880f0912 0x8a000c0610af6 0x173c2a386db070a) (w 0x9e440287ff0f3e 0x147417945859016 0x16140eb80d285e7 0x13b4405877f05e6)) (q (w 0x8340f180610002 0x615589c50dda 0x2cbc61d84fd0279 0x1fac030833307aa) (w 0x75e22488d50aee 0xf541b88d390735 0x188448b81d707a2 0xccc4c8874b148a)))) (q (q (q (w 0x15dc2e9812f0fd6 0x100a0ebc44911aa 0x12742af85bf0a0e 0x1c21084270926) (w 0x17e447386970dbe 0x2b5418b81e5044a 0x263437a867709c6 0x171c52286210c3e)) (q (w 0x4bc2b9857b0ba6 0x7944b3400786f2 0x16fc2718ad50456 0x188430f86f50cee) (w 0x1ecc2b9857b0b8e 0x78e1bc857710ae 0x156c0f188cb14a5 0x1c3a583370906))) (q (q (w 0x11243f588d506ba 0xde409788570f66 0xa5c2bb81d71036 0xa743298666800f) (w 0x3640f282b9064e 0x294c52284e315aa 0x19c445686010cee 0x15ec2e985c7000e)) (q (w 0x75c40d812f0ae6 0xfec34540078aee 0x13b408a85f70072 0x14b4242849d009e) (w 0x1d2c18184270926 0x36422680dd089e 0x291427180c708a2 0x1aac33b88d914a6)))))) (q (q (q (q (q (w 0x19c445689170c02 0x1ecc3f5800706b6 0x174c0978857105a 0xde422488d50b8e) (w 0x1e2c2bb81d71036 0x28fc34440078aee 0x1564406403982ca 0xb4c1688117086a)) (q (w 0xb5406282af07a2 0x4141d3842b0672 0x2d3c02284e1145a 0x18c1468c3904ce) (w 0x2ac01a8b8b0a2a 0x10ac16a890302fa 0x4562ff8093074e 0x2f7a08bc0d508b1))) (q (q (w 0x4540b041d7818a 0x5d208ac2d502ea 0x2fdc0ce417585aa 0x78e04982651362) (w 0x5340a280a51715 0x10245e78922814b 0xcc491420d818a 0x314481817d00ca)) (q (w 0x89604986070126 0xbce0498a151205 0x8960498a1f0449 0x286401b849716f9) (w 0x994062820d1246 0x24c112826300ce 0x24c08a8175143e 0x2fb43e6411582c2)))) (q (q (q (w 0x4541d982d5018a 0x5d60628b08822b 0x17457483611245 0xccc2fd80c51636) (w 0x15c19982fd02fa 0x3324493420d8b9a 0x2b744918bd3026e 0x83407c8ae907aa)) (q (w 0x15c19980c50bf6 0x25a4491420d8b9a 0x31407c80f31466 0x5e410685cd00ae) (w 0x2412106ca5d041a 0x5841068115822a 0x27ec14a417582ea 0x197c45d420d86de))) (q (q (w 0x14ac10c899e844b 0xc9e04980fd17ae 0x3141938225171d 0xdb456343618126) (w 0x26145c581470162 0x30f20a3c09317ae 0x83c1b4829503e2 0x734483826516ae)) (q (w 0xda60498bd7130a 0x2e2c0a380b112c9 0x24c5eb898506d2 0x2024322880a828f) (w 0xbdc10643698e36 0x52410a8a6513fa 0xda40f1c98103c6 0x3141b081470026))))) (q (q (q (q (w 0x5d40b08093022a 0x24c0f1420d8856 0xf9420f41e38026 0x1264063869b0242) (w 0x1a3c36885bb0bfe 0xa24512814b080e 0x1c6c404880b0f2e 0x5d42e980c503c6)) (q (w 0x126c2158161022a 0x5d40b08115028e 0x8942d58796828f 0x3141068147064e) (w 0x5d40b08093022a 0x25ac1ea414782a2 0x2ba407c8bd70bd6 0x15c0be806f0666))) (q (q (w 0x58404985cd02f6 0xd240a4876080df 0x2f5c04980c51206 0x1bc0a381610126) (w 0x24c0be8175022a 0x26120a3c17502c2 0x3145f48093014a 0xdb40d982b4814b)) (q (w 0x267c1fb82950b3a 0x18c40885ff13fa 0x4c4c080650a2a 0x3144c280a5001a) (w 0x75c40840a58126 0x2945eb81e3018a 0x24c08a806f028e 0x17aa037c17502c2)))) (q (q (q (w 0x267c2f540a5801a 0x73c069411580c6 0x173402b8bff028f 0x1bc0b289c5076e) (w 0xe7c02b414b85ea 0x1bc0b289c50b9a 0x1734060805682eb 0x3060378165138a)) (q (w 0x306060814b02e9 0x2b449f847f0659 0x3044ce81751816 0x27142e680570666) (w 0x2ba20a5c06f02ca 0xccc5fe817585a6 0x26742e689c500ae 0x2e6414583d483af))) (q (q (w 0xccc0a581c703ae 0x3044ce80c500ae 0x1bc0b285cd138a 0x3060378165050e) (w 0x15a0a5c9cf00dd 0x5944e2814b0b9a 0x75e0a58a3300de 0x78e0378165138a)) (q (w 0xbf4164854f1a19 0x15c1998b9f170e 0x3040a581e3133a 0x17340378165138a) (w 0x1e740e38aae80df 0x335c003886a8183 0x303402b40078aee 0x2ff40ba8d0c8297)))))))) (q (q (q (q (q (q (q (w 0x5d602b8333039e 0xccc0ba8ce115d1 0x159c61c417580ae 0x344c1cf8bfd04b6) (w 0x52c146828b02ea 0x27ca0a5c0570666 0x296c1ea417580c2 0x2a8a0e3c0330666)) (q (w 0x15c0e383330396 0x33840fa8d06838f 0xe7c57483d51546 0x71e02b8333038e) (w 0xf540f582370f89 0xbf417f8ae9058e 0x71e0e380570666 0x72e1ea81eb1545))) (q (q (w 0x71a0f1c11902b5 0x11fc35c414b8296 0xcbc2ce832a838f 0x8340e586e6841b) (w 0x6c419781c70fc2 0x178c43d41b18296 0x167443a87e10b3a 0x72e0a581c78fc2)) (q (w 0x2a8a106c33313e9 0x8346508ae91702 0x72c0d8814b0666 0xccc0d88aa2841b) (w 0x30d460f42258396 0xa1e2ce8333039e 0x15b400887c1183d 0x89460e859d050e)))) (q (q (q (w 0x8960e583330362 0xa1e19989f50f91 0xa9409e8a8f073d 0x2ba209ec28710fa) (w 0xccc09e893912d6 0x8342ef82251546 0x52c0d881cb0666 0x52e51e887c827b)) (q (w 0x6c63ee8a7d1219 0x4f40e5c5a30295 0x4f42d4894500ae 0x10cc216810280af) (w 0x4f613c8cb88207 0x1d8c3c081830e39 0x144c5ec420d882a 0xa1e2f084e2844b))) (q (q (w 0x22f215ac3410dd9 0xeac32142c98766 0xcae29a89ac864f 0x225a197c3a70e01) (w 0x3143ec43338bce 0xd861d48a288683 0x1e621b4c5e50bad 0xedc4bc436d8ae2)) (q (w 0x1c606280708737 0x198a1cfc53d0c95 0x177c44543b5876a 0xb8e1db82e287f7) (w 0x10ea07fc3b701fd 0x3144f743b78bc2 0x5ce0628172880f 0x22da08ac05d0229))))) (q (q (q (q (w 0xea4268441f8bc6 0x10b62f38476884f 0x29a2219c99514bd 0x314001443b8dda) (w 0x11362ef85ca8007 0x57a227c4cb0a41 0x95c4b9413f827e 0x446062811082bf)) (q (w 0x8a12bc0c51151 0xea412540238756 0xfe0c6803e8497 0xf121d4c4df0a31) (w 0x19dc228c3b90dda 0xeae1d581710c3e 0xcaa15ac2b50fc1 0x14dc1b0432b8ae2))) (q (q (w 0xdb62f1836c86c3 0xc721cfc3b3073d 0x3408a431d8a66 0xece29b841e822b) (w 0x4fa20fc5330899 0x27c43be413f8afa 0x11661348cac889b 0xf4a23bccb513cd)) (q (w 0x1d9a24bc28b13f6 0x177c3b744998306 0x1c40344d18eea 0xc8440740078aee) (w 0xc5445544e38e7e 0x84c01745078aea 0x23f4684816e8a27 0x113622687928a33)))) (q (q (q (w 0x21da290ca170fc9 0x14ae3fa881f061e 0x14b63c589df0f25 0x159e3f28579100d) (w 0x214c2b6c30f050d 0x1e3c14487108b0b 0x20422ccc7810b27 0x16ee4d08761070e)) (q (w 0xe2a2e5c37914c5 0x14ec3e942bf857e 0x207c29a881a8717 0x175e471887c8ba7) (w 0x486090805706cd 0xf022ecca070dfd 0x1a0445389bd0b02 0x160637e86f30df6))) (q (q (w 0x17962e1867306b9 0x10c420d84bf087d 0x1bfa21fcaef055a 0x21a417c45938b26) (w 0x17ac29a85888bd7 0x14cc404458985f2 0x14743d745eb9016 0x4740ae87608bef)) (q (w 0x5766198803023b 0x17ee39481830ed9 0x1c8a2ffc2071291 0x1fb2303c8170316) (w 0x164c3c0462598a6 0x1cd22c9c9c50dda 0x1d8a315c79308e2 0xc54190875f00ae)))))) (q (q (q (q (q (w 0x4941bb89488c73 0x18e631c87328c83 0x250433b82d70d65 0x81c16d88a7113a) (w 0x3445ca42d786f2 0x2d3c01b89c881a3 0xb2201bc09304ce 0x2a641ae42db840e)) (q (w 0x25ec22582ec8c87 0x135c25c86b70612 0x18cc33285db115e 0x5e409a89208613) (w 0x243417089488897 0x1cac0c5878e8973 0x10245a644d7903e 0x13aa26cc4d907de))) (q (q (w 0x13ae1f981d3193a 0x13ac0168af50839 0x206c1f981d313ca 0x205441080570aee) (w 0x2082275c0571242 0xa5c1c5464580ae 0x3e40ed83010232 0x194e2d286448c97)) (q (w 0x289232fc12f0925 0x34a331c81f18de 0x1bb432546678dd6 0x24dc314464b80ae) (w 0x15c37680c701de 0xe2c1be81268ce7 0x167414b8825113a 0x19cc1368acb0602)))) (q (q (q (w 0x1e0403f86c104e6 0x1e8c40988190c96 0x1ff42ed89350036 0x2074037853b0dda) (w 0x31bc4a0464b80ae 0x14ec103864b036e 0x1ff438e86ed00de 0x24843338057103a)) (q (w 0x3e40ed464b80ae 0x192e329864a83b7 0x194e29b89d11801 0x192a333c09111e5) (w 0x13ae02b84eb134e 0x1cb4325c07f0045 0x192a339c8330f22 0xc841b6464b84ee))) (q (q (w 0x210c19387508d07 0xebc4dc43278f22 0x16a41d746898b52 0x181e3038786875f) (w 0x31bc44380a71365 0x15c376806f0486 0x16a4006800f09d6 0x1a3e18183af0d12)) (q (w 0x241c132820f0da5 0x1a3c0698091039a 0x2bc43e468f80ae 0x191a057c86710f6) (w 0x340488667132e 0x16f2333c68f0b5e 0x76c09c87710666 0x21d43df80a70ce6))))) (q (q (q (q (w 0x3c2758a0701a6 0x21743198681001a 0x1bc1d78667110e 0x16a434480570dda) (w 0xc040fc82a08273 0x192c31941db85fe 0xc5c0938a448543 0x1eec3c7827104d6)) (q (w 0x1bfc3a7883110b6 0x49e31986810846 0xc0654385a70c79 0x2a1c0068cf10a09) (w 0xa4454e8040862f 0x102c20e80910442 0x11fc56b80110b3a 0xfcc0e9805713ca))) (q (q (w 0x4e40068b0309f6 0x21e2008c301062e 0x213c3c782450b3e 0x34c50386531016) (w 0x260a020c4ed00de 0x2444838213065a 0x130c58184fb03a6 0x135a110ca870022)) (q (w 0x34c50380410ca6 0x1bb4037847f0442 0x13ac58184ed00ae 0x2a1c261800d001e) (w 0x4403081d31396 0x4618083170272 0x26dc19b80ef05f9 0x10600783370906)))) (q (q (q (w 0x3be2b280110eb5 0x74e143888d14a5 0x1804462801107d9 0x444dc80570dda) (w 0x3c2f7422180de 0x4bc11083268523 0x886006800f09d6 0x14f453386010735)) (q (w 0xc5e28b8a728603 0x734483829116ae 0x29120e6c00d0122 0xa463aa879519ce) (w 0x180400d8379024d 0x49e03786ed14ce 0x1804093856b0521 0x444dc805714ce))) (q (q (w 0x3400784eb0242 0x3bc0e680d30082 0x884425412780de 0x10407780110f16) (w 0x88429e81268443 0x49e07781cd01a6 0x31343bf8301100d 0x444dc8057024e)) (q (w 0x3bc0e680d30082 0x4436285d08023 0x322008c04100ae 0x2e74008404188f2) (w 0x10409c81ad0082 0x1e00381208023 0x832020c00d0dd5 0x14dc4d940c980ae))))))) (q (q (q (q (q (q (w 0x15e447540ef84f2 0x7e446641278a6a 0x150c2df413989ca 0x20464441cd8782) (w 0x88610386c10592 0x18fc040839f0369 0x9bc13a85f1034e 0x8861038c770442)) (q (w 0xb643f787e90405 0xa0c15c8197013a 0x23ac4a4890d0fba 0x9d61bc80c509e6) (w 0xa242a3857f0cb1 0x2743fa851d0b7e 0x22b437a89bd06b6 0x9d433b86790cfa))) (q (q (w 0x1fd2141c3790bc2 0xa0c148cad50512 0x187c33b82908507 0xa0e062828302da) (w 0xa0c0ea82df02d9 0xde42f080c504ea 0x3ec07a86ae84eb 0x4dc09a86ae8507)) (q (w 0xa0c0328a2c8523 0x237c2ba817b02fa 0xb2616a857b06ce 0x2241418b410d5d) (w 0x4640bc4283811e 0x237c14182c885bf 0x15ec1b385750f26 0x2072141c06105aa)))) (q (q (q (w 0xd9a164c7290512 0xc0616a857b08f2 0x15620eac37903a9 0x159423185950ef2) (w 0x11e446f4327884a 0x17f416a857b06ce 0x237c2b282d511be 0xa0a196c06105aa)) (q (w 0xc9a180c1650602 0x15ec1b3806106a2 0xc040b2828305aa 0x1534054845e8667) (w 0x59414183330aaa 0xd9c0308301065a 0xc9a054c2d50af6 0x5a180c4251812))) (q (q (w 0x5f200bc3950732 0x6dc1da432781f6 0x1b7c1e7433384c2 0xbaa1cdc0c515c6) (w 0xa64143890d02ce 0x18cc3328681060a 0x1f8a0b3c379018a 0x217c3e1839b018a)) (q (w 0x21c4299851d0646 0x31c16f43af901e 0x59c175890d0f26 0x19941d783050532) (w 0x14cc06283230c66 0x59e407837910e2 0x21ec21f808b0d5d 0x27ac13482630122))))) (q (q (q (q (w 0x19dc1ae83c503f6 0x21c4310861f122e 0xd4402b88230dda 0x20f216fc057138a) (w 0x1e4c16f816d018e 0xb7e43d8057138a 0x1632182c12f0739 0x1e4c18282df06f2)) (q (w 0x151a16fc0571046 0x147418185830f4a 0x178c29985db137a 0xc7418788210aea) (w 0x3ec688430580c2 0x1a4207dc17d02f6 0x3ec0bc81490c0a 0x224348432384be))) (q (q (w 0x97c07d8323005a 0x97e507887481f7 0x24c3ef88450de6 0x175c1b885ad10de) (w 0x1a445bc8aa706de 0xb443e814b0112 0x144403081790b46 0x874549432380ae)) (q (w 0x23c34881450646 0x8762d680930112 0x70a191c4f51709 0x21c3484025804a) (w 0x5140bc408d811a 0x15c15980ad0387 0xe3416283d08567 0x251c52342b38566)))) (q (q (q (w 0xe7603780610c52 0xe72171c0cd05c5 0x1fc02b87f7134a 0x29c43a827b0a6e) (w 0xacc3c887df0e5a 0x177429d88c48567 0x168c2d6887d10de 0x1f7c03780610c02)) (q (w 0x29c4da439d90f6 0x1f7c037839d0e5a 0xe4423b836e873b 0xebc4bf8770875f) (w 0xace159839d0232 0x5e40bd8089099d 0x353c19f8042873b 0x8740be4043871e))) (q (q (w 0xe740a68149099e 0x5ea159c2b30f22 0x219c0a485df144e 0x21f458a869110ea) (w 0x9a41c98d4f0086 0x1f7c56883d112ee 0xacc1a180570fee 0x6fc4d188428087)) (q (w 0x7d4433888708fa 0xf441348d4f162a 0xd0c02b87f715a2 0x1fc27c87710306) (w 0xacc39680430f22 0x33431440438fbe 0x15c3fb806f00c2 0x2a159c5370ea2)))))) (q (q (q (q (q (w 0x9bc32a825103fe 0x26400e85f3053e 0x13dc084810b05da 0x256c30b8665057a) (w 0x18cc464850712f6 0x1efc07d884308e2 0x1bc030885d1066 0xacc3c8853706a2)) (q (w 0x1fdc43d83150fbe 0x2e021875100ae 0x219c27687451279 0x1bc03089470ca6) (w 0x1f7c43a80570fee 0x21d4005872d04f6 0x3ec421400b8fbe 0xacc3c8800b01aa))) (q (q (w 0x10c3a880570fee 0x279a005c7df10ea 0x2694005401d8dd2 0x175a005c0a710ea) (w 0xe244b140998b46 0x157c2e041ff853e 0x23241838311057e 0x1b7432b81ff1182)) (q (w 0x108402785e90bea 0x1aac37a848f0922 0x20cc3df88c50e06 0x52c037806110ba) (w 0x6c04c85a310fa 0x31c3b8884310a2 0x4640a681490d22 0x287c0be8b5d01f6)))) (q (q (q (w 0xd4402b87f702f6 0x21d429b80430ea2 0x6e00580770fbe 0x6c3c8807f0e59) (w 0x21f2005c7df0016 0x178c2ef887b17a6 0x21bc29d86328037 0x2f02021c06f00c2)) (q (w 0x6c43a4099890a 0x8ac35a89e281f7 0x236c14d894d0bea 0x1ec3c8817b0232) (w 0x6f40dc807700fe 0x1efc4a082db04a2 0x15c3fb885d1066 0x10c301895b040e))) (q (q (w 0x14ec2ed89f70a02 0x9520a6c06100de 0x4cc4a681bd00fa 0xf4c1b8889d0bfe) (w 0x534134827304da 0x1bc030885d1066 0x81c29d80570fee 0x7fe280804312b6)) (q (w 0x464097817b0f21 0x21440ff872c853f 0x29c15441ff901a 0x1843c8807f1a16) (w 0xace396885100de 0x4d409b89ed0d21 0x246a15fc0c702f2 0xb8425c88c106e2))))) (q (q (q (q (w 0x18cc4ad825104a6 0xc0c25c82ec8713 0xe761e983d506e2 0x18cc332838904d2) (w 0x217441982bf0713 0x1bc15980570fee 0x13d434242bf80c2 0x21ec24884930822)) (q (w 0xff413d85491802 0x107425a887508fe 0xc9c01a88430952 0x287c0be83490d22) (w 0xafc03b807d00f6 0x1cb4428885d0f7e 0x2314355880d0566 0x18403785db137a))) (q (q (w 0x4c418381a6806b 0xd5c0de81b91182 0x256c128825303fa 0x9ec43a407b8c66) (w 0x133c3a8807b0263 0x217441987bf1486 0x15c3fb806f00c2 0x4640bc80c700ee)) (q (w 0x1cb44288035053e 0x2c40680fb0566 0xd63ef8d0b0fbe 0x296203dcd0b0fbd) (w 0x103c1768253003e 0x252425c829b00aa 0x1c541d08b310606 0x21f42eb89270706)))) (q (q (q (w 0x1fdc42e88330f7e 0x1dc409281ff00ae 0x19944ad8851101a 0x1c0c37a86330c06) (w 0x33242cf806100de 0x1f7c0ff886f04d2 0x3ec03d800b006a 0x1dc098825283ff)) (q (w 0x12e417680c702fa 0xf4c1ea83710606 0x15c3fb885d1066 0x21444068771024a) (w 0x184319866512b6 0xacc39681ff00de 0x1f7c005880d01f6 0xe7201ac07b006a))) (q (q (w 0x21ea07dc6330cca 0xd2098c7511836 0x6c0a640358b56 0xd4437887504f6) (w 0x1cb4005880d0fbe 0x16b433b80a08017 0x1bc03088a70b3e 0x21d429b88210dda)) (q (w 0x1cb40c987df04ee 0x6e00588210ea2 0x29c01ac9c30e59 0x6c02186811042) (w 0x2863ef800b0dda 0x1a441c38a430ee1 0x445e98bc910fa 0x21ec39682770dfe))))))))) (q (q (q (q (q (q (q (q (w 0xc0c18683210fee 0x29c03780610142 0x21bc29d88210ea2 0x1f7c00586ed0036) (w 0x1e44325872c8143 0x21bc021853b0142 0x20cc3df80a70036 0x208437687df10ba)) (q (w 0xd43ef401b8016 0x18445386771042 0x29c00586ed00de 0x1f7c13c8874806b) (w 0x6a021c00b1042 0x130433940a1925a 0x2b541c3880d0ee2 0x10c37f80a110fa))) (q (q (w 0x1efc43d830f0fee 0x6c41087df10ba 0x18445386770c66 0xd400586ed00de) (w 0xc0c60d400b814e 0x6c00580350087 0x27c249400b80f6 0x231435581290fba)) (q (w 0x1efc1dd85388037 0xdcc2a5806110ba 0xbaa01ac4ef0dae 0x199406687dd06a6) (w 0x4dc31a407b8c66 0x2862998874813f 0xf14410412990de 0x2de41b783711a9e)))) (q (q (q (w 0x99c13481eb0066 0x19dc08c807704c6 0x18445387dd0c52 0x536063800b00de) (w 0x168c0a581290fb9 0x5243c885ad00c2 0x31c053806f0232 0x9de4d8800a83ff)) (q (w 0x1fda159c6350015 0x18414b82f705de 0xafe0db80c700de 0xdc46a786ff1041) (w 0x99c0f582bf06de 0xacc3c8862900ee 0x18cc332827704d2 0x854063806f00c2))) (q (q (w 0x16b409442158016 0xacc0e582148567 0x5ea0ffc0a703fe 0x23aa10ac5af043a) (w 0x1fdc10a8821061a 0x1e4426780f30ea2 0x2ac0378061029a 0xdc405085a30296)) (q (w 0x16b443780a706de 0x7fc34880ab16f2 0xa241e98820829b 0x1474396854904d2) (w 0x5341b2886f10ea 0xacc45386d110fa 0x16b403785a30296 0x24c3c8414d80c2))))) (q (q (q (q (w 0x85603b862903ff 0x9a443a8a2510f9 0x229c3688bf70b46 0x21bc005806f00c2) (w 0x72c0a685ad0566 0x20841e68770829b 0xc0c182830f0706 0x7240db87f705da)) (q (w 0x13b44a7805f11f6 0x1bc51285f704d2 0x24544de887b0016 0x72e43784c300c2) (w 0x2c03780610429 0x142c1118bea842b 0x13bc13181fb043e 0x17dc0e5826909ee))) (q (q (w 0x14744788215144a 0x2c42e87bf10de 0x26f443d80c7014e 0x1bcc43e891513ee) (w 0x20343198665114e 0x72e0378061029a 0xc0c18783d51041 0x73c0db87f705da)) (q (w 0x1514134894f04ca 0x31c03780610a92 0xbb210ec00b10f6 0x1d443fb82b3862a) (w 0x1c43c884cf17ae 0x8640db85ab10a2 0x1bc030826304ca 0x152a15fc00b018e)))) (q (q (q (w 0x20cc3df821d153e 0x184319866510f6 0xadc063821500de 0x9a427988211872) (w 0x31c0538215057e 0x21f448a89bd10f6 0x53440686330cca 0x2c0e5806f00c2)) (q (w 0x99c01683168397 0x1a42016c00b005a 0x2c01681010cc2 0x2d3c2048a2c805b) (w 0x1a44082808d0432 0x2c01680330202 0x18451b87dc805b 0x4b4428410180de))) (q (q (w 0xba42d780db1076 0x20cc13281b705da 0xd44005806f00c2 0x4b411f42158606) (w 0x8661a888331076 0x36c10c8b6305d1 0x1efc10a80770c52 0x2c266824310ba)) (q (w 0x18431986650606 0x404230826900de 0x18447589b3045a 0x208437687f700de) (w 0x85c09440db8606 0x1b410541018016 0xd7424882290092 0x186448b898d02aa)))))) (q (q (q (q (q (w 0x1b623881168093 0xb6179802d02f9 0x14cc53f886f0126 0x12d423a88751086) (w 0x15c005806f1982 0xc440dd81e8822f 0xf4306862d0176 0xb0c227869514b2)) (q (w 0x210c03484030842 0x2a5c248848f02a6 0x10dc428872d0ee2 0x1efc251843d0952) (w 0x1e42034c49b10ba 0x1bc03b809302de 0x1a443340bb8016 0x14a42a085270a7e))) (q (q (w 0x190c43a85350a66 0x1fdc08b849b0b86 0x16cc0a5894900ae 0x1aac300861b00c2) (w 0xd7445686f30ce2 0xb34254805880d3 0xa2c146865b02a7 0xe0c1e983d10ee2)) (q (w 0x1a6005806906e2 0x20840aac2890e59 0x1a44108b3d10ea 0x6bc119802e80d3) (w 0x2c1e9892f0746 0x24bc32d41bb80ae 0x253c29a854a83d3 0x15ac396828910ce)))) (q (q (q (w 0x85619b82fc8417 0x21bc29981551365 0x179c03780610b3e 0x85c034880c8433) (w 0x2592034c00b03f6 0x19c3234217858a 0xa1c406421d883a 0xc3c114c0a70b5a)) (q (w 0x2c03b8a40845b 0xade1148466847f 0x54e1ca815307a1 0x11d40abc1570969) (w 0x1cb2161c843057f 0xc0c11486790092 0x110c3b88595024a 0xde425a849b0952))) (q (q (w 0x1404053800b0486 0x8a643e847f101a 0x125c13084170751 0xcec32d828b0426) (w 0x12d45058b13085e 0x214411488211622 0x2c2d5859f08fe 0x31c1da87908453)) (q (w 0x6dc0928c9f0126 0x84c29182610ee2 0x184013865b0696 0x12d402b87f7014e) (w 0xba6005892f0606 0x7b45ed86a10271 0x96c20c84e88273 0x4e427f880d05d2))))) (q (q (q (q (w 0x1e4209cc2290016 0x6dc06a83b5005a 0x1a419f82670ea2 0x18409c829f092e) (w 0x2034161800b014e 0xc0c02b87f710fa 0xc545068266805b 0x19743a8823f01aa)) (q (w 0x1eb40248c790c42 0xb443b8812500d2 0xa341b8865b072a 0xf541e8872d0516) (w 0x18425a849b005a 0x2c053824300de 0x21ec40685010586 0x15c3fb887d0452))) (q (q (w 0x188408b8702805b 0x49408bc43d0092 0x196c1ca87710bae 0x1cb4145828d06e2) (w 0x1bc03083d507a2 0x178c053800b0486 0x4e6243887510f6 0x1dc42eb8383022d)) (q (w 0x2c121806f00c2 0x45e243887d014e 0x1cb408b843d00b1 0x2f6c32d82cb059a) (w 0x178c00580a700d2 0x4e41a6887d10f6 0x12041148501101a 0xb602b8875005a)))) (q (q (q (w 0x45e14f812f03fd 0xd3c406800b005a 0x45e08b800a805b 0x19dc30f80bb04cd) (w 0x29c03781cf085a 0x32bc3c841398016 0x187c4a18af90176 0x1fdc116830f0cee)) (q (w 0x214408b80690272 0xb441083790b56 0x29c037806110fa 0x21ec40682c30016) (w 0x16b42cf88750452 0x1a605088ea805b 0x29c0378061061a 0xee4376802d10de))) (q (q (w 0x1dec43a40bb8fee 0x156c18e411786a2 0xc3c43d848310ea 0x45c33b82870606) (w 0x1843fb80bb0ea2 0xb443780a700de 0x2ee1bc83b90dda 0x2ec49c830300d1)) (q (w 0x29c037806106f2 0x1bb4016886f0016 0xc0c10c40698772 0x2ee053800b1272) (w 0x2ec3fb8af90809 0x18429986331172 0x21bc16180a700de 0x21f41dc86ed005a))))))) (q (q (q (q (q (q (w 0x1872034c87500d2 0x286c06f830f0e42 0x59416180a70fee 0x1bb431986651172) (w 0x2ee03780610772 0x73c47d8b1703b5 0x1d4405f85ec822f 0x196c3b28691061a)) (q (w 0x305410781b703a2 0x21ec13b826304ca 0x36c50d80bb00ee 0x18cc45c81170fee) (w 0x20340a688750a66 0x21743df816500d2 0x2c053806f00c2 0xb443784c30586))) (q (q (w 0x2252034c3b90dda 0x5f40bd800b0a2a 0x744034879104ba 0xc3409840bf8016) (w 0x45e181830f01b7 0x1e4400580bf12dd 0x1e4400588cf00d2 0x5340e1406980d2)) (q (w 0x17c0468233043e 0xf4c016826504c2 0x23600580691042 0x72432d823312dd) (w 0x2c1e9892f011a 0x7a2046c0691042 0xed44d487710a46 0x6dc0e483d50606)))) (q (q (q (w 0x37c00580a700c2 0x1fdc161808d0f22 0x2fe034882100ae 0x2f9c03481e91041) (w 0x2fc13080691042 0x178c43a41318016 0x87c43d81010c52 0x1bc03081af182a)) (q (w 0x37c01684c3014e 0x17c13087f70f22 0x2c05f826500ee 0xb0c034882100ae) (w 0x21f2034c131011a 0x1841e883970fc6 0x9a4016886f00de 0xa34145865b10ea))) (q (q (w 0xc0c046c00b00d2 0x199450684e6817f 0x178c0ba863307ca 0x21ec27f80d508e2) (w 0x23419f833b0ea2 0x21d432d8533017e 0x15c146828b0fee 0xb0c005806f00c2)) (q (w 0x1a4016886f0986 0x26bc08a8902811b 0x2c18181170fee 0x23441082c30892) (w 0x2fc05089b2817f 0x21bc053806f00c2 0x1bb40348269005a 0x2872050c08d1042))))) (q (q (q (q (w 0x2f4c453887d0da2 0x18443a88cd0a66 0x1bb4134886f00de 0x73c0348d1d011a) (w 0xb426188fb09da 0xb409440bf8016 0x2ec18180da805b 0x2fc3fb802d1366)) (q (w 0x1bb441080a10f22 0x1840348269011a 0x3da016c0a700de 0x12d4034c4a70952) (w 0x26cc1868751090a 0x1874376887b0dfe 0x29c03780610772 0x129c16785c4811b))) (q (q (w 0x196c3f1887d072e 0x2084146828b10ea 0x184134852f011a 0x236437800b00de) (w 0x11ac43d836d10e9 0x129c32d84b5054e 0xb4433806f12c2 0x2c1ea8303125e)) (q (w 0x4fc23f887a8143 0xb4037806108d6 0x97a05dc3d50606 0x1bcc05d84b50936) (w 0x28443e814b114e 0x1bc03083d306e2 0x1f8a046c08d10de 0x21d4037806102aa)))) (q (q (q (w 0x286046882110de 0x21ec4a780c312f5 0x1bc030847f0902 0x21d423586ed005a) (w 0x28443e84a7096a 0x16b4046c08d05aa 0x16b413481ba8143 0x12d425384a90a96)) (q (w 0xd205dc08d005a 0x2ec4108127045a 0x11ac33b86d10dc6 0x178c277836d114e) (w 0x219c053806f00c2 0xd643a808d005a 0xb442f181cb0219 0xa2c32d8875072e))) (q (q (w 0x1d441ea84bb07a2 0xc0c18783151042 0xd601a857d0016 0x9a42cd81fb021d) (w 0x1dc437f84430c82 0x128c254806910a2 0x2c0378061096a 0x284406802d014e)) (q (w 0xc0c1868751090a 0x208401a887b05aa 0x229c33b82b70dda 0x1bc03086ed1042) (w 0x2d4c32d4069811a 0x2c146828b09fa 0x1a401a887b005a 0xbc10981d88143)))))) (q (q (q (q (q (w 0xa9c005802d07aa 0x21ec04682d50142 0x219c3438069006a 0x1a0c3a8400b805a) (w 0x1bc23f848110f6 0x15c410802d10ce 0xbe235800b0fee 0x14d445386d10415)) (q (w 0x219c037806110ea 0x15c41086ed005a 0x21d201ac00b0fee 0x1474065402f805e) (w 0xc0c2d6886f015e 0x29c27989b3101a 0xbc01a887d1042 0x21d429a88a70da2))) (q (q (w 0x15c376802d10ce 0x1bc030800b0fee 0x15c43a882102aa 0x23aa005c00b0fee) (w 0xee4376857f0b06 0xbe2d2800a805b 0x167441282ab1825 0x207437685330c52)) (q (w 0x61c017843f102a 0x259406380e50e82 0x2440458921055a 0x1f3c04987810c8a) (w 0x15c40f80570856 0x1ab201ac0570e3a 0xa54030cd1d03e2 0x9944cf82310c8a)))) (q (q (q (w 0x15c3e781cf006a 0x18402b8294806b 0x9944cf82310c8a 0x1f3c0e7803500ee) (w 0xfbc4cd403580ae 0x11c42b9898a80c3 0x236092876280d3 0x174a048cc6f0d81)) (q (w 0x1d52050c537006a 0x16a400540a78b3a 0x2ee2d3800a815f 0x23aa05fc59d0015) (w 0x75c3a040cb8aea 0x36e062873f074e 0x2e9a072cab90f41 0x128459940f7852e))) (q (q (w 0x1cfc39e8057138a 0x2a06dc0c501b6 0xc439c41018b1e 0x43629988ee8063) (w 0x16943a682d7014d 0x34a087c73b04f2 0x14dc3a6874b09b2 0x2d3a08ac5330a6a)) (q (w 0x18c005810f145a 0x1bb439e817b00ca 0x454057873f0e82 0x11d43a780db001a) (w 0xc2087c0891582 0x5f2018c00b0b1e 0x43c018810f1746 0x62c279403188ea))))) (q (q (q (q (w 0xefc2a5410f8512 0x62c38641178b0e 0x49e01887350e82 0x1d2c06984bd07e9) (w 0x14d429b81150e9a 0x75405341158a66 0x31c097807114a6 0x2b3c28487470e7a)) (q (w 0xd7c005412993c2 0x11d4005830108ea 0x1cf406180ca8263 0x32e3a987410dda) (w 0x1af428e84bd0e99 0x26f413481f50a8e 0x73c39c867d00be 0xde40658aef085a))) (q (q (w 0x1d3c08a87410dda 0x45409480a709da 0x2c093874f01b6 0x1d0401887350e7e) (w 0x29e09884750dda 0x1d541bc80610195 0x1cfc3a080a7017e 0x36c0058115024e)) (q (w 0x18609884750e9e 0x31c0818a530e8d 0x19dc30f8cff152e 0x9e405f875515aa) (w 0x1bb409480610e76 0x1cfc01887350e82 0x1d3c0058115024e 0x43c386406188ea)))) (q (q (q (w 0x1d4c2b880bf0eaa 0x1cfc01887350e82 0x11d43a7800b022a 0xa1a018c0610e96) (w 0xc2053c3790e12 0xc6030800b1132 0xc2030c8990015 0x151a018c00b0b52)) (q (w 0x19f42df89bd005a 0x2a016c3c50b02 0xbc439940cb884a 0x1d1c25480e50eaa) (w 0x180c25a84a31256 0x1cfc06d84750c66 0x1d4c2ba85e3015e 0xc402b873d074a))) (q (q (w 0x1d3c15f874b0a6a 0x4d439c40db8016 0x14ec103816a8207 0xa6414d8220822b) (w 0x176c08a895b13ee 0x274a08ac53b0c66 0x49e02b83d31992 0x4a63a780d50fe9)) (q (w 0x1caa098c0bf19ed 0x1fd209cc7310bbe 0x1bb402b87fb0bbe 0x216c2ef8860827f) (w 0x1e542ef878e8297 0x32e42ef8130829b 0x16741584131815e 0x5ae2ef875482ab)))))))) (q (q (q (q (q (q (w 0x13440a681810526 0x33606680da82eb 0x242c54882eb06ce 0x171c03f82510c92) (w 0x1bb402b85cd0b92 0x1de433488f68303 0x15c09541bb80ae 0xb14376836b0257)) (q (w 0x6040a682310376 0xf4418182b50272 0x4fc3f086ed1852 0x2fc098829704d2) (w 0x6ee1e986ec8303 0x5cc43c41818302 0x60c07f827b1752 0x55207fc5c90272))) (q (q (w 0xb1c37680570726 0xa9c00b84d082ab 0x313c09c807f01fe 0x5e452782dd029a) (w 0x2b405880b50a9e 0x1f841b18afb0562 0x4c4376805702aa 0x5e0c082c7052e)) (q (w 0x24f2056c1550301 0x2b43f0899903ea 0x1bb400b83cb046e 0x2a5200bc181058e) (w 0x242c12a82ed00ee 0x171c337866d126a 0x2442056c5cd0b92 0x21b205ac11b1382)))) (q (q (q (w 0x2da07fc8730bbe 0x5aa05bc5b50b6e 0x1bb402b812901aa 0x246447a4129827e) (w 0x19ec405874f0dc2 0x20420aac16510f2 0x5542ef8755016a 0xdc41cc838f09a2)) (q (w 0xa9c56883d31332 0x1f8409886ed125e 0x2d605f80ff027e 0x2a8a0aac18705c5) (w 0x5ae24283431782 0x1bb42e481550e9e 0x4fc3f081310486 0x4e405a8269017e))) (q (q (w 0x5ac3aa4173817e 0x5cc2ef813902aa 0x1bb42e480b504d2 0x4fc3f081310486) (w 0x1ae437640b5817e 0x1f841218aa308fe 0xf4a0aac6ed017e 0x55415a83990472)) (q (w 0x1f820aac0bf0dda 0x16c20b5c0bf0402 0x2dc28541738946 0x12dc4fb861b037a) (w 0x1e843378671015a 0x169c4278b67024a 0x5c09885c902e6 0x134407f814b027e))))) (q (q (q (q (w 0x2fc43c88310f76 0x9ec5d4874f016f 0x55405a814d04e6 0x1bb43f083430606) (w 0xfa0b9c16b017e 0x243c1ff86710c2a 0x20440ef885506ba 0x2b201fc7c7106e)) (q (w 0x213c5b380b70372 0x4fc09885df1016 0x264c18184d101fe 0x1bb43f0834302d6) (w 0x2fc05a814d02aa 0x1a1435588e0815b 0x1004237867100fa 0xd74292890f07fe))) (q (q (w 0x20440ef8855007e 0xd9c09480ad0f8e 0x52c09880570962 0x88c18184d101fe) (w 0x5cc1b889930936 0xd0c15a816b071e 0x2fc0aa86ed0fc2 0x5aa01fc16b0946)) (q (w 0x6f403540b78946 0x182417680950372 0x19341bd80971216 0x94429281a30c92) (w 0x102c20e8077011e 0x3943d084dd15ee 0xd9c094800b0b22 0x1f1c41b881103be)))) (q (q (q (w 0x2dc05684b10886 0x17342e485c70966 0x4fc00b813100ae 0x2d40a680ff0296) (w 0x264c0c6816b0606 0x55426887e10686 0xfc1e98269017e 0x2c0425740178dda)) (q (w 0x5240d584b30fc2 0x5c0958145092a 0xcec0b5803f003a 0x5343f086ed056a) (w 0x1ae200bc0bf016a 0x5c55187e10966 0x80405f86ed0486 0x5ea00bc0bf0fc2))) (q (q (w 0x4e201fca1f029e 0x204200bc0bf002e 0x5a035c80b0bbe 0x15940054017805e) (w 0x2b60668c48812b 0x2d63768ad1038d 0x30a41688a3918f1 0xa2c0a68999090a)) (q (w 0x34c1a180b5051a 0x71c05f86ed002e 0xb4c2ca81c6816b 0x34a05bc6ed07a2) (w 0x3fe00b80cd8126 0x5f4327803304cd 0xad405b847901fe 0xa34145814d1332)))))) (w 0x1bb400b80d300ae 0xce05a81c7017e 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,475416732267682800230327599136),(1,5821316506247402456388216608251918),(3,623991301078203788449511563296),(5,242),(8,16711606407),(10,98967590600843),(11,1056815),(12,80273610948624),(13,2596440616365502844134301234356243),(14,136902151209131),(17,4828285578332656777066466674635170098574516238),(18,10847144921538958262311),(19,11275460745),(20,11275526281),(21,14362001441),(22,174245343505406002343937367120415046369312),(23,235),(24,118210386133016),(25,97318188621854),(26,127005874454574),(27,70730646931614499184394399),(28,316948317427267393174611607566),(31,8043618173089699971210),(32,1053944579668435079),(33,16711360569),(36,567608602161276513951392656056229189337105),(43,1581239),(44,990895283658530964),(47,96768768655499),(48,16711991511),(52,475405549150304915963542446102),(53,138550948405306),(54,103367622220589221632466969),(55,63),(56,316948317427429538154762461206),(57,85772108046369),(61,174244180207676900207223981103100083822617),(64,122406174417886809864421391),(65,963870386419859479),(66,163421989087055435124835434502),(70,7084252335878412132379),(72,11142698170476856205326),(74,2040053),(76,136902151053465),(79,96217939026059),(80,864791741353287744),(81,540496282285162547),(82,126458199761035),(83,63144820787416098778774548763889852448),(84,87419160846391),(86,83566574952471),(87,187),(91,118759605313665),(92,6862891440529069260833),(93,219),(95,253),(96,70729023460508926341406892),(97,1116998272919207993),(98,516155),(100,100615918420001),(101,1761491),(102,10671480878),(104,2008094739883495912427413026521098),(105,1425454),(109,14429650968),(114,133606099624114),(119,316948317537992910657586323488),(123,1040432681274695731),(125,17631326140125667353439388599325795477933244235798),(128,118761685508243),(129,48060594305462168882036760),(131,5111746631070487095783589878816794),(134,2596440617272787464121586981011485),(135,309520677302483292640891887633),(136,8681324441756734285428465414176794),(138,11693407055854186212164676883689382728837458313247),(139,511845826933345601603581693217825320607777),(142,6862900449929091866651),(144,14362820694),(147,1116998823077855384),(158,8633913931764177690667),(159,16912490550),(160,98967590600720),(161,127008022913183),(163,127005875298350),(166,138549069357086),(169,106115020193949),(171,15503917271),(172,87421510402187),(174,8043618172539943247899),(175,41210733284099057442697840034405089336),(176,10603716638),(177,12617752716),(179,5030616993863662661703089175142455),(182,10551816850933027127318),(183,10551816850933027127310),(184,10551816850933027094542),(186,9297870667662847123489),(194,96718788228419618752159773),(206,91819019944070),(207,98967590625448),(208,98416089710726),(209,124804368777350),(210,1427393350507997788962507854914683611738660898),(211,14905419600110310195234),(212,92918531571846),(214,2040027),(216,250478230740654905424069255582267346247706),(218,23757373539),(221,12617908353),(226,10847144912192706764806),(227,2031745),(230,517282369436115810439498920811275429052472),(233,309512515282083774287235506198),(239,9298140883638609731611),(241,990878239617548315),(243,8634040080387332194393),(247,128104850071694),(249,316948317427501617192095957034),(251,12416262278),(257,784726025055273061952172939143496877368489757139030720530),(260,747749033136291575730863915022),(262,105563720744993),(266,1121496924475826326),(267,8523229028602338467990),(269,8634112172070593200299),(270,1053962172861079694),(274,6752224488540732620824),(275,2072791),(277,1414190210337841178),(279,16980312221),(282,7627097171416228316220263823319101),(285,1135036314150101131),(286,990878240020267146),(288,8633760840166997958711),(290,309520676490623888115099762719),(291,13872528070710259392600),(292,3288653839),(293,71948177324236741347024346671300739086),(294,8043744286519219970071),(299,38385170492571267276562905856058064922),(314,30242472477686442374165415390542512145),(318,528171405177575932912538265659765367767057),(320,11584825526706189361181),(321,136347428249630),(323,11806479192865622130720),(327,8154433759265479188633),(328,9150301219222755262584),(334,1378131176279400466),(336,1427408324262059910443731619580831762051489809),(337,9298276032309361516649),(339,136902151110825),(340,2596440616365502790089456438468622),(343,869296994879168658),(345,767559398716689967781463138326),(346,138550881648769),(351,1892567),(352,1135035764393869423),(356,1053947873505132593),(363,21270183506138260232078243377550065711),(365,91277847448039477437923375),(366,136905573802137),(367,5030639291294800331605622401753120),(368,247607957310063223079140941863),(370,963857191877664907),(371,136905573474361),(377,11745353875),(380,15705358447),(388,784728270652572280175396066367590742520017379204037656610),(393,517290344804090521445893640713561082110000),(398,37783285817038243526852668),(401,164715443065075297616286323950948807098385),(402,1761437),(404,8375691108107611865245),(405,13208413754460270542886),(406,15436013623),(407,38688024574643932124889113),(408,1393961291182158803052055612238810979617955874),(409,29246565749884066981198922950740492310),(410,1121521114201645228),(414,1121529912375025817),(416,96718788228419618752167965),(418,1121523315305160857),(419,15503909014),(420,87421711663243),(428,6368924221690545855929420603539496),(429,1414163272303001626),(430,1414163272302936090),(432,11142342363015744405542),(435,14362787926),(436,96718529974004235079254033),(438,4464621029226359275576),(450,837701419682488335),(452,17630790908628278510742391119454735616891041267726),(453,38689980141187128122269722),(461,11693407058577276036748779281635760143891152904226),(463,4722830383870988599310),(469,19647258394216945615552526),(470,981886983818403975),(472,4464621008333423632416),(473,4464621029224614330415),(475,309512515282083774287235506190),(484,842260551895662704),(497,36271648864103302512951335),(508,126450682699823),(509,309519165923766780676683456544),(515,35667370255094191348752401),(518,13355938164155175641165),(521,118208171581587),(522,86871888109601),(525,1094501717473943699),(527,15200986380191813951580),(529,4353940543891501867040),(531,2596420795723314992150918663028768),(532,2596428236965737139097663600721952),(534,792351447360743394244156686368),(537,911200039874463469576680505374),(540,27587070084458534076708077136792317092154812219426),(541,792357794553531444996595908640),(543,1094503366741385363),(547,9298010295745648115868),(549,58034306113265254154682432),(550,9150449851754554531870),(552,11806208975238779502624),(553,3813588058843119104646487105776688494496792582),(554,12617969311018801217558),(555,12618104419557713788950),(556,96218407903247),(557,15827837887833084313622),(558,96217938968715),(569,86871888822305),(580,1121529913046130869),(581,126456320352314),(582,7932924197847889428614),(584,1558296054712582170),(585,1558295504352788506),(587,106114617548942),(588,8043483027159472398353),(598,465523393786755840861655188370248951742470),(600,16711917783),(604,174244180207770985161403851521226193559578),(605,106114617516185),(607,15705358563),(610,981871590654828571),(616,138548935139356),(618,13208413754460270772294),(619,105563720384545),(625,9150422813657874776121),(632,85769423429657),(633,37783285789990254262222880),(641,63145347830456800525476948755438075930),(643,316949224343240762349010214937),(649,71032878224385271357874344),(650,96768768565387),(652,708167595791297905581151739918),(656,9150449853955188408377),(657,106114617548957),(661,1116998272918880313),(662,62478746408972927004791746462426267678),(664,114861530536291476970496092),(688,7627107077052457967527538069012532),(691,1035930181091385402),(694,96718677800160054364004384),(695,136903694753973),(706,6490985157319089344654892337651744),(708,1884271),(713,58034269044114725800247326),(716,105563719868446),(720,864726315981594639),(733,1135009371148263485),(741,316950432973831394360954322976),(744,864778000343957537),(745,126456723005504),(746,623996740321928747607938793624),(748,430841823651467036891239907360),(749,1909596618669015102),(754,316950432973831391612175204378),(756,14351864145614343323654),(757,128655343607866),(760,14315123789751604543522),(762,14942159955973048975366),(763,13577366650333441122408),(764,15089887040847405711394),(765,1053928081825472543),(767,316948317427501596300368273434),(768,3514655),(769,3547451),(771,981890282486972449),(775,3318037),(777,93698170950976262201860146),(782,4464607497534541529120),(783,3383583),(785,26599578080272879938953242),(786,8043618185727237677083),(787,16711606425),(788,316948317427298918922094559246),(789,9150296712869919252510),(791,15532626932808100134920),(792,9298028306845622304814),(793,1945625415687979070),(794,96217939001483),(795,3186983),(796,702645112874147868),(799,3187043),(803,1053962172860842122),(807,7896026206101245640838),(808,3186995),(812,540496280338980882),(815,12765556771658043711519),(817,13577668398105343033391),(818,3547447),(821,100616455315603),(826,80273610948675),(831,83570400436257),(832,3547457),(837,1837523628649414722),(838,10671562887),(841,3911160145375637602314),(844,80273610948720),(846,292181355580764792915323568154),(847,3449175),(849,3514711),(850,3383643),(851,27506087995559712257204238),(853,3514715),(856,1053922586415644778),(857,11806479192865622130736),(861,3449191),(863,4464634545523806371902),(864,11142315338119512449038),(865,3383659),(866,2039965),(868,85772108431393),(871,11437526296992653131814),(874,9150625516328473149574),(876,10551929453568162258970),(882,100615985512601),(886,1572993),(887,26296350451642499535708185),(888,38689684907728950354436127),(890,3416445),(891,122408203798455938494070850),(892,8486326530506415587462),(895,316948317427312446215597457440),(897,1873567821650051134),(898,1891582220159533118),(899,2007256),(901,1117019164310954048),(906,11585118278274758623261),(907,98967590600871),(942,127000640020519),(956,102266997989527),(971,8043618171438351753274),(974,810744701695393960),(980,1035927977369919527),(981,37783285803501053144326176),(984,981864992377716826),(986,9150404801458388541468),(988,1053929182612791326),(990,211),(1002,828754700681773190),(1003,5050894460774100711585725593124896),(1005,126456051982448),(1006,316948317427298918922094592022),(1009,4612217505313005748272),(1013,126458199982199),(1024,136354877857904),(1052,74961887021007882399752251),(1053,19949416080169151672434694),(1054,16309215382),(1055,1117021365884346474),(1088,792320314938127972792055300143),(1089,864776897878794299),(1090,13208400242012188368931),(1091,15436464239),(1092,11142342353119804121105),(1094,2629919),(1095,1035927973007777808),(1096,2393596696664114799487050347364366),(1097,118757524684936),(1101,316948317427434059349931573274),(1102,38689980141187678482087983),(1103,3383599),(1104,37783285789990254262239274),(1105,716156463526002742),(1106,8486484160886587252763),(1107,1860057022767939646),(1109,316949224417054772337985437752),(1110,3383611),(1111,3481959),(1113,136354945843398),(1114,10551803340134145040406),(1116,3547423),(1119,11585037196439035723823),(1120,316948317427298932117844934678),(1122,1927611017178497086),(1123,10552217703737335218207),(1124,316949224121776236378945110041),(1127,96768768655519),(1128,1094503917638443174),(1129,105565600006207),(1130,136354878636151),(1131,96768164479022),(1132,10551947470165694996494),(1133,38689980154697927004340250),(1134,136353804632183),(1135,136354878374007),(1136,12765561280206010277917),(1138,109408252772368),(1139,30225137972940911122120722),(1140,968374535870169230),(1141,316948317427312446215597522976),(1142,4612217505313006092350),(1144,14020088512500382261301),(1148,2596309380213084992755351517659162),(1151,118208171548814),(1152,10604109854),(1153,11745353882),(1154,12214329398),(1156,96718788228420168709439520),(1157,3449143),(1158,38689980154698477364199450),(1161,7464236255727811365850670078222370),(1162,15643401989337891323963),(1163,3416379),(1166,37783285803524145505853482),(1167,1134987379708313724),(1168,864771402066083904),(1169,837749804301860922),(1170,6862904954082770862138),(1171,9298028310144627409052),(1172,9150548930945954291766),(1173,2072792),(1174,2072729),(1175,12953493680),(1176,63145347830456800377835441619514777626),(1177,869293696008708231),(1181,18136064199188363872485390),(1182,16712007864),(1184,316948317427298927719261487142),(1185,3383607),(1187,4722830383871055749134),(1188,38689980154698477364133914),(1189,1135043459901522039),(1190,2028404386284037923462673126735878),(1192,963875885588340800),(1193,963870386419589150),(1194,819735405792378934),(1196,747786512751501367312770187278),(1197,3547439),(1198,7932964730244871307328),(1199,708172432675303145585607303200),(1202,1040432131183337622),(1204,10671571083),(1206,1117010367815278650),(1207,96768768688287),(1208,1117010365936230430),(1210,87421510426771),(1213,316949224417027747441686331448),(1214,1558330689328922698),(1217,810744151738220686),(1218,96217939001494),(1219,1116998272918937664),(1220,10671472667),(1222,3416411),(1223,127243796441494256620191782),(1225,138548666703896),(1226,128653464559646),(1228,1135006073687965825),(1231,1040432130981970062),(1237,96217938968603),(1241,316948317427312446215329021984),(1245,6125867125761287662362824324538382),(1246,3481969),(1247,15704899695),(1249,96718788228417968880746513),(1251,8486484158686758821927),(1257,9150454358654328406168),(1258,931005871429744064899861381174),(1259,2596420795723314992150918662979598),(1260,101716906614955),(1261,1035945575596540038),(1262,1286297),(1268,119854217388122),(1270,10671538311),(1275,3481963),(1276,1532016),(1279,3416427),(1280,1873603008706560110),(1281,1794264),(1282,9298212941231439978587),(1284,4362477615),(1287,14020088508102268911676),(1288,14698414144),(1289,12885639232),(1296,981886980864598043),(1297,14430027926),(1298,1657393389933256752),(1301,7084252354570109820987),(1302,127008023068814),(1303,1116976274297249808),(1304,7084387452663326171179),(1306,96217938968711),(1308,96217938993287),(1309,1000285777286429109445917474850),(1313,10671595659),(1314,86441406115155582617075737),(1316,995396682987520148),(1317,693282995252667918627511648273),(1319,136903627784342),(1320,13356005721448725102666),(1321,10551947470165694996502),(1322,13577366650333239451695),(1323,127008023134358),(1324,32039338462675541940060166),(1328,106115221553213),(1331,1927646201550585903),(1338,1117019162029252638),(1340,136905574105303),(1346,1121523315976364201),(1350,100615985414279),(1352,11437373169657520209951),(1358,1769629),(1359,309521583996843522003848036386),(1367,8633913992795529773222),(1369,972895731106177177),(1373,96718677800186443045756969),(1376,118209782210702),(1377,995414277253963912),(1379,579425459663930092505896403078),(1384,136902151110809),(1386,11806479192865622065184),(1393,123616834470152191827386402),(1397,127006881923177),(1398,9150422813659485626426),(1403,13288857739),(1404,86441553801713007995387935),(1420,100615985504398),(1422,16644907185),(1423,2535600817311215543840439949131810),(1427,136352797999223),(1428,6715331001493094449206),(1432,114852675792881974466011165),(1434,37783101309038718284464145),(1436,96718677800160054565314592),(1437,117269494144196338226946082),(1438,37781330205425513064038426),(1442,12214681654),(1443,128655075172406),(1444,12214722614),(1445,12214550582),(1447,8486322025257252274310),(1448,71032878224384719387189382),(1450,896312544523829383),(1451,8633913992245169733770),(1453,12214829110),(1456,7121294492848293650486),(1458,12214288438),(1460,869296444452053046),(1462,96218677100583),(1469,579425458483194356600140841094),(1471,8633913992245169840270),(1475,1040432681274695830),(1478,14429708423),(1486,12282224775),(1489,968361341193633816),(1490,127008761372838),(1491,1040432681274720431),(1496,111225640025577860217970735),(1497,127558852731046),(1500,963870386017198219),(1502,788217355763269766),(1503,11585118260682304167978),(1504,118760209195161),(1508,101167351980179),(1509,986380138286637190),(1510,91819892392071),(1524,12483264570),(1528,810742502202212376),(1531,96768768532615),(1532,1049465168759963790),(1537,1053944579802652841),(1538,13577348635934797389872),(1543,96217066496030),(1549,16711614617),(1552,15771877406),(1553,87421711728787),(1558,100615985537171),(1559,9150639029324163661929),(1564,869293696008708238),(1573,8633913996085943459883),(1574,7896044219949998620695),(1576,264946673867810079443064709137),(1581,11437373169657520111647),(1582,106115489988665),(1586,96718788228420168440864793),(1591,12885303343),(1593,792357796103220073476047437872),(1597,37783396502000237560561704),(1599,9150639005139001606187),(1603,297140974678129550238199193634),(1607,87421711753363),(1612,96768768688267),(1615,121506303754376),(1619,98967926169768),(1621,136903694680217),(1627,6369300612288459218998474782474287),(1628,1053944574902657067),(1630,1135043457754038391),(1632,1802393),(1633,828762947891486873),(1636,12148154542),(1637,1116994974384054330),(1639,9150566947541339070491),(1644,1135033564296872055),(1645,1117012568717582426),(1647,136353804116080),(1651,9298140900131283918875),(1653,1117019163908300858),(1654,837719560550572048),(1656,1022435325195247754),(1659,9298212957725321977899),(1663,127008090284182),(1665,4237642543515028428393549876454362307396730914),(1678,1040455771018895529),(1679,1053968771004162154),(1686,126458199466096),(1694,9150548933144977547322),(1697,981871590386647073)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5c069896f0299 0xcca019c033017e 0x13440ba806b0236 0xad40568523071e) (w 0xf541e98ad10606 0x1bb400b80d30b8e 0x4fc0198165038e 0x11fc0e34033817e)) (q (w 0x2fc14589990ade 0x34c3768033051a 0x329a019c1c7002e 0xad41ea828d016e) (w 0x1bb400b80d30466 0x1bb400e80bf0066 0xad205ac033038e 0x1bb40dd83d50466))) (q (q (w 0xfa05bc033017e 0x1bbc0a6817d1772 0xe541c684d100d6 0xd9c01981fb06e2) (w 0x12144c986ed00ae 0x7405f81c7016a 0xa2c12c819f0b4e 0x1bb400b80d3051a)) (q (w 0x11e405b8033038e 0x5e00580b5038e 0x140a00ec9950b25 0xce00b898d0dea) (w 0x1ae393818b1035 0x1e043ca86b30efd 0x2de00b8880816b 0x3fe16682cb00b1)))) (q (q (q (w 0x4a638881890e19 0x4a40c9818b0e69 0x6640ca88908253 0x30bc436412b832e) (w 0x4bc1bc835a8263 0x4fe152800a8273 0x2a0a2c5690015 0x1544005414b8ab2)) (q (w 0x5562ab800a829b 0xf020b5c017078d 0x158c0054173802e 0x60600b858a82eb) (w 0x2a0cfc0170b0d 0x154c00541ab8862 0x70e00b85488377 0x170a0e3c0170a89))) (q (q (w 0x5c2a341cb802e 0x75600b85be83a3 0x2a0ebc0170b81 0x5c1e141d9855a) (w 0x7a600b854a83b7 0x18a20fac0171211 0x5c46041ff802e 0x82e00b88c88403)) (q (w 0x229a107c0170de1 0x5c4554213802e 0x87e00b86328433 0x1c0a110c0170e09) (w 0x5c4624223802e 0x8b600b85da8453 0x1f72118c01711b5 0x5c4eb4233802e))))) (q (q (q (q (w 0x69600b81a4846f 0x319211cc0171219 0x5c498423f802e 0x96e00b889c84b3) (w 0x158212ec0170dfd 0x5c4a0425f802e 0x91e00b824684e7 0x251a13bc0171385)) (q (w 0x5c4a44293802e 0x57e00b815e853f 0x2cc2152c01712f5 0x5c08842ab802e) (w 0xab600b84268223 0x2a038c01700e1 0x5c19742b1907a 0x95e00b8256856b))) (q (q (w 0x226a15bc017073d 0x5c01142c3802e 0xb1600b89b28047 0x26ea125c0170495) (w 0x5c0c242c7802e 0x80e00b8202830b 0x2a165c0170681 0x5c13e42cf91a2)) (q (w 0x7ce00b81f284fb 0x6c201cc0170071 0x5c21941b1802e 0xb8e244800a85a7) (w 0x1762174c41b0015 0x5c47542f1802e 0xc1600b84288603 0xe2a18bc0170b95)))) (q (q (q (w 0x5c2f24327802e 0xcce00b852c865f 0xaa219bc0170a0d 0x10fc00542a9802e) (w 0xa8600b82a08677 0x17fa07dc01701f5 0x5c25c433f802e 0x3be00b80ee8683)) (q (w 0x73216fc2df0015 0x5c1c441cd802e 0xb5e00b82d68697 0x1ea1a6c0170735) (w 0x5c00d407b802e 0xc2600b83088037 0x2a1a7c01711f1 0x5c08640e581ca))) (q (q (w 0x45e00b8116821b 0x29a189c0170625 0x5c01640a7802e 0x5e00b8114805b) (w 0x202a005c33d0015 0x81c1b041159106 0xcf6401884f109a 0x165a1a9c30d0601)) (q (w 0x12344aa435f88d6 0x2074299881e86c7 0xe0c12c835c86cb 0x1d8a12cc125093e) (w 0x1aac48b8259013e 0x84c11482230de6 0xd9405787fd11a6 0x2a441280bb102e)))))) (q (q (q (q (q (w 0xdae40e80af0ffa 0xbc1b5895d068d 0x340438b5086d7 0x1d8c12c8a1286df) (w 0xe1e29d80d286f7 0x93606389650499 0x34a1c4c9e91099 0x15c0e78817067a)) (q (w 0x2ee411e433d836e 0x12940bc84750882 0xbc083413b8276 0x1cf21c5c7cb047b) (w 0x1d7c38c818d1982 0x12141a1828e871b 0xa2c1c540998132 0xa3e1c6849b017e))) (q (q (w 0x1f9408c80bf0479 0xa3c13187cb0292 0x2f040228ac316d2 0x464074849b087a) (w 0x228c0a487e500c6 0x1c640c6873d02fa 0x1163af838d02f6 0x9c64f80891145)) (q (w 0x1cf421e80451782 0x1d7c1c68719031a 0x1df40c18718808b 0x2922022c75f008a) (w 0x64438c40e9888a 0x1163af80450fce 0x2a11eccc10952 0xb3c3f9400b890a)))) (q (q (q (w 0x2fc3fd853113aa 0x1fd437986e30da2 0xbc625428f88d6 0x289447883228687) (w 0xb3c3f9851d0bee 0x1bcc147849d13aa 0x1e6c3f786d10dc6 0x1f9c5a4846b0fd2)) (q (w 0x11409d87ed0326 0x1fe40ee80bf0ff6 0x8f439e81870efa 0x7765d988dc8277) (w 0xdb409d87f10426 0xa9c3f287f90fea 0xe4418181ed03f2 0x24141e983d516c2))) (q (q (w 0x64c3f38b4908d6 0x11411e873d0e32 0x1f8c0ee87f08277 0x2fc3fd89050766) (w 0xa343e58b450ff2 0x274c58e8b6103d6 0x4ec3fa8269008a 0x1cf438c81930fce)) (q (w 0x11209dc47f047a 0x11209dc13b153a 0x11609d81b302a6 0x1143f381930e31) (w 0x1c2022c23d0e7a 0x2d94022877d0106 0x30c1bc81da8277 0x8e20a9c0450fce))))) (q (q (q (q (w 0x19442f4829d0266 0x157401d80bd0c16 0x1e6c10c810b0212 0x84c30880450fd2) (w 0x1f2c48987f48077 0xf545b08269051a 0xec181831b07a2 0x1b440a887e90f36)) (q (w 0x2f4084403b8426 0xf440d383030c1e 0xec1b8837d0702 0x1fbc52584570842) (w 0x18440a880450f36 0xee11486a30426 0x31c0bc89ed1651 0x1cf43fc81530076))) (q (q (w 0x84c33b892906ce 0x2bc3f28b5b00de 0xc945a587190276 0x11d4065845e8077) (w 0x2d2401d88dd164e 0x19e437a81d48077 0x1fec28e8ad506f2 0x2f6022855b02ea)) (q (w 0x1b1401dc9dd0075 0x42603b82928197 0x3262085c1b503e5 0x23440b41338422) (w 0x1f603e8a58811b 0x111408981f7193d 0x7c416680148227 0x1dca09dc3d307a2)))) (q (q (q (w 0x260a0a8c72f0322 0x2634111415383de 0x77618781da82eb 0x5ce10f868102e5) (w 0x7ae2dd8a2b1049 0x14cc50786f50445 0x7c623d8ab283df 0x21520fbc2690525)) (q (w 0x56a0fcc379017e 0x8a202dc05b00ca 0x16ec3fe415b88b6 0x5c39841eb83d6) (w 0x1c7c39287130e52 0x10dc66042198e36 0x1e0422680ee847b 0x1a4411428f8f1e))) (q (q (w 0xc0c17d40698e82 0xbc25f814a8527 0xace06a82b2854f 0xb361b88119067d) (w 0x24bc1ea8c030f39 0xc04643825c859f 0x1e2a18dc533063a 0xf9426984ed09d2)) (q (w 0xacc03682a5036e 0x87c3328735062a 0x5842ba82290d46 0x5862be87850c56) (w 0x96426283830091 0x81c0f94323893e 0xf741ec80d3070e 0xb3a1bec7ff018a))))))) (q (q (q (q (q (q (w 0x2bc3ff42cf8a46 0x7761bc81dc870f 0x197a1c5c02f105d 0x1e0a1c6c3db07b2) (w 0xf641c684931356 0x62c38f438f87b6 0xe5e40987830727 0x55a1cdc0bf106d)) (q (w 0xdf41c5439d88f2 0x5d60ba838c873f 0x56c35580c7071d 0x1bc1ed83d70452) (w 0xe1e062838682b7 0xe6a1c7c5330715 0x8b44fb83a194a2 0xf64017882f0a66))) (q (q (w 0xe1e1c3883107ba 0x20d42bd839d104d 0xe1c2bc882d0aea 0xf741ec83a0870f) (w 0x240c3e843a1905e 0x4bc11487830a6e 0x114c34e86a30232 0x20ac1f083d907ae)) (q (w 0xf6c00480050f4e 0x1ffc062883107be 0x15cc05d8829015e 0x261c78830800b) (w 0x1e0c4c6897d0dc9 0x1d0c00481750446 0xf642b9800508e2 0x3141c387e907b6)))) (q (q (q (w 0x2ec41480af0ffe 0x1ffc0ad839e800b 0x56e05d8829015e 0x5d63c183970d4d) (w 0x19d45ab866b00ee 0x20a402b83db07b2 0x4405787ff0176 0x521c7c3870fd2)) (q (w 0xe3c045899f0422 0x1fa40e78a8505c6 0x54c1af4015870e 0x31c09f814d08aa) (w 0x1b1c5c38ba70d3e 0x7ec108850f066a 0xf641eb808b133e 0x15dc41683db07ba))) (q (q (w 0x4fe1c387e902b6 0x5363c183930d4d 0x19d45ab866b00ee 0xbc4178015027e) (w 0x204c1ed83d9039e 0x1ffc05d882900ae 0xe1c3f48011015e 0x240ad8577105a)) (q (w 0x14741cd4015904e 0x1b4412783e303a2 0x143c36686c312b6 0xf841ee83d9040e) (w 0x2bc3ff80c507be 0x1fa402b881304f2 0x1f441c58831070e 0x240ad8577002a))))) (q (q (q (q (w 0x164138005106a 0xf6403b808902e9 0xe1c3f4805707b6 0x2bc3ff80bb1052) (w 0x46447487828013 0x1b2c3558493071a 0x81c33a850f0012 0x14dc017882f0676)) (q (w 0x20c41ed83dd07b2 0x2ec41480af0ffe 0xe1c3f48011000a 0x1fa456080048013) (w 0xe844184015870e 0xe3435489f7005e 0x2bc3ff80150f06 0xcea09fc0bb1052))) (q (q (w 0x22c09f4153805e 0x1f440a98675027f 0xe1c3f480110012 0xe343c14009800a) (w 0x1b2c1a386ab01fa 0x81c2b8850f105a 0x1fa41ee83d906fa 0x20a405787ff070e)) (q (w 0x2441a80050176 0x56e41887d10a6e 0x102451683b31059 0x1ffc062815b105e) (w 0x2441a8005015e 0x204c09f87d104f2 0x20c41c387e900ae 0x1dc044814c818b)))) (q (q (q (w 0x204c1ed83d9018a 0x20a41c387e900ae 0x31605787ff0176 0x3c423d8cff1059) (w 0x624457874309aa 0xf5c1c686a70d52 0x204c1ed83dd07b2 0x20a41c387e900ae)) (q (w 0x2bc3ff88310176 0x3c60048835000a 0x19d40ec82e90df1 0x1e0c07e8093011e) (w 0xe1c3f4807701e2 0x5600a80c5000a 0xfbc1a38cf11165 0x1aa445784d5105a))) (q (q (w 0x31400a8783071a 0xf5c0028009106a 0x20a41c387e907ba 0x2bc3ff88310176) (w 0x261bb8280800b 0x5c200ac43d02ad 0x1a0445c816b08b2 0x5b444681da818b)) (q (w 0xa240c582c481e3 0x5bc446816a827f 0x56e4fc880a829b 0x1e020b6c1af0a25) (w 0x4a43a0871d030e 0xfbc10783668253 0x63c165417187ca 0x6260c9827682eb)))))) (q (q (q (q (q (w 0x1fd443b81dd1015 0x21e20d7c879103e 0x45418041dd817e 0xd6208ac06f103e) (w 0x180c0fa81db03ca 0xd4a0edc06f0d02 0xbc4df41f580de 0xa0623d810084ef)) (q (w 0x454165c2f304ed 0x3c1e4813500ae 0x45605882fd0606 0x1caa174c02f1971) (w 0x7c466f81150322 0x85402b881f0ede 0x25d405981350162 0xba414f411581c6))) (q (q (w 0x15ec40583830232 0x210210ac0d304ee 0x24b443c82150502 0x1dbc00783c905e6) (w 0x4543fa8975026a 0x4561868188801f 0x136c0fe820501a1 0xc4418382b705de)) (q (w 0x34c30980770f52 0xa5c058898502fe 0x2194007874f012e 0x19943fa846907ca) (w 0x1f6c11688af043e 0xb2c0d58a5702a6 0x293c43b409780de 0x25c153855b066e)))) (q (q (q (w 0x404235800f0e9e 0x6ac52b81530fea 0x21b204bc06f0596 0x1bd401780b184b2) (w 0x19dc33c86ab115a 0x4940c781750222 0xc0c1bc8c2d0ede 0x207c05f8bc910f2)) (q (w 0x213c007874f00ae 0xc340ba40d18176 0xbc05888788203 0x87c30186f3017e) (w 0x84c3b782290d56 0xb2c04b88410af6 0x3443fa80bb109e 0x233a04bcc2300de))) (q (q (w 0x4540b580d304d2 0xbb40db872b0cfe 0x2c6037874f061a 0x2534200863f0215) (w 0xbc136886d0be2 0x6fc0de81b904a2 0xbac176829905c2 0x256c3fa885b0f76)) (q (w 0x14037821f0cca 0xc54362887681a3 0x5ec069807701a2 0xb2c3a7872b05e6) (w 0x21042bd80bb109e 0x2ac07987f501ea 0x3460078097018e 0xbcc03b834b01a5))))) (q (q (q (q (w 0x3443b78125007e 0x216c00980b1103e 0x19dc0638351001e 0x15ec10f86650426) (w 0x3d442080f30fea 0xb2c05d884f012e 0x3e0ad806f000a 0x202c51083790569)) (q (w 0x2c61bc81dc812f 0x1bc06988870541 0x37c07840d1800a 0x44604a82dc8217) (w 0x42a08ac06f0465 0x1bc40f87f50a56 0x4d603782528217 0x93a0adc06f04a1))) (q (q (w 0x1bc12a417580de 0x5ae037816a8313 0x5ba0d5c06f08a1 0x1bc176416f80de) (w 0x7fe03781fe842b 0x802116c06f1489 0x1bc105420180de 0x84e03782128417)) (q (w 0x88210fc06f043d 0x1bc111422180de 0x8a603782288447 0x17d2119c0050ded) (w 0x14345424f800a 0x94e00285e884a3 0x2ce212ac005153d 0x1458f426d80de)))) (q (q (q (w 0xa8603788ec8503 0x1afa0d2c0050349 0x1bc3f142b580de 0x976037825c8597) (w 0x2532040c0050101 0x1bc13942dd800a 0xb86002883a84e7 0xa92174c06f06d9)) (q (w 0x1bc16142a580de 0xbae03787d68587 0x10e2011c0050045 0x1bc21642ed80de) (w 0xb1603782c485df 0x256217ec0050661 0x14101430780de 0xc4603783688407))) (q (q (w 0xc7213ec06f04f9 0x1bc0f9431d80de 0x216002808483e7 0x10ea0d8c06f0361) (w 0x1bc178433180de 0xc06037830085e3 0xcda182c06f0609 0x1bc154433580de)) (q (w 0xcde03785188553 0x3ee002806f01f5 0x3ba1a0c0050681 0x1bc0e640ef80de) (w 0xb5e03782d6839b 0x6a03dc06f00f5 0x1bc184401b80de 0x1403780168613)))))))) (q (q (q (q (q (q (q (w 0x5e037834e800b 0x2da016c06f0059 0x1bc14740b780de 0x7be03781ee851f) (w 0x5ca104c06f0411 0x1bc10c417380de 0xace03782b28433 0x31218dc06f0635)) (q (w 0x1bc07840c580de 0x4fe037813e81e3 0x6ba0a6c06f0299 0x6443b7406f80de) (w 0x28602b80a0835f 0x4720aec16502b9 0x14cc2fb411d82ca 0x3260b280c88697))) (q (q (w 0xaca036c57300d9 0x15c15742b38ae6 0x3fe0d980fe855f 0x274a0d9c0570c9d) (w 0x29d4199434f80ae 0xd4616a836a8667 0x56a1a9c0570ba9 0x256c0b781ab06aa)) (q (w 0x299c10f86010d02 0x20441fd880882b7 0x2d1a0d5c7fd1016 0x1db21aac99501be) (w 0x15b443843598a66 0x21cc3f9881d1012 0x1cac10c871086bf 0xda65ab80d28433)))) (q (q (q (w 0xdae0a4813703d5 0x5f40638b6d0429 0x15c3fd863500c6 0xdb6110890b010e) (w 0x1d540c7857704b9 0x117407e80eb108e 0x209409b87750582 0x267c435805706d6)) (q (w 0x14541348063010e 0x14cc43c418f805e 0xdf601782c190e6 0x209439880a9080d) (w 0x4dc3ba81491022 0xe1e1be818f0ff6 0x4121c5c3030fa9 0xb445a7838b145a))) (q (q (w 0x5f41b6830307a2 0x18c0438013001a 0x18c4146818f00ca 0x2a41c3837d0486) (w 0x63c3fd81491022 0x2042043c51504d2 0x1c442940a98002 0x8e416c8114820b)) (q (w 0xe0411581ca8293 0x72e01082e0831f 0x2ef2115ca311039 0xe540a042d1979a) (w 0xbcc5de41418732 0x112a16cca430d1a 0x85c5c3436d9472 0x205c09787fc842f))))) (q (q (q (q (w 0x1c6c0c6876086fb 0xe2e4728af6870f 0xe2c0c68a2d0ed5 0x17409b84490a7a) (w 0x256c0ba438b80ca 0x87c0df820704f6 0xcb43b5876d0ede 0x5d63878a2d005e)) (q (w 0xf2c66480bf124d 0x11e4141812701f6 0x31c1218165096a 0x5407240fb8e4a) (w 0xe2c0ba818d01f6 0x174032817d070e 0x15c0228119026e 0x4e00982af01b6))) (q (q (w 0x5618381bf07f1 0x7da009c01312d1 0xfc393835300ee 0x12d450181570962) (w 0x1daa032c475044e 0x280c0ab803f0212 0xc5417440fb88ea 0x63413d80fa8213)) (q (w 0x15c02284f100ca 0xd4a009c01301b6 0xb72032c127088e 0xd6c14f81fd040a) (w 0x4a07dc21f0c06 0x2ef2009c0af064a 0x24c4818b7b0476 0x89c0ab8b8d05e6)))) (q (q (q (w 0x4c06980af00ae 0x6343b6401388ea 0x16ac39141758e52 0x7ec03b893b025e) (w 0x148c1308aaf04ca 0x7b41c8871b06e2 0x5060a0828d07aa 0x69a0f6c32508e5)) (q (w 0x4c0f641f78102 0x39405782ae8027 0x12d4158815701ce 0x4e00980e588f6) (w 0x1cc38e818d0ec5 0x83423d8a9c81cf 0x2e34009818d8252 0x9944ec826683db))) (q (q (w 0x4c07380da83fb 0x23fc013889281b7 0x64c0188ba308f6 0x4c49080190352) (w 0x66521841303da 0x1740a780b303e1 0x36c07688ff02f2 0xcfa00cc0bb0032)) (q (w 0x9e4088873197a 0x63202ec16710fd 0x4e05780130032 0x88200cc1cd033d) (w 0xa92059c309131e 0x34a06dc1b715d6 0x14c0f940ed85e6 0x33c082405180a2)))))) (q (q (q (q (q (w 0xde40fa405388e2 0x4161ba82ec819f 0x5b20a7c1b70429 0x18ea0b3c0570516) (w 0x43c401416d849e 0x43e3c388550e46 0x2e1a0c6c3590edd 0xde418d419f83fa)) (q (w 0x7361bb83008353 0x4d20edc26b03b5 0x217a09ac189027a 0x14426413d848e) (w 0x73c10b819e8313 0x5bc0638077033f 0x7b61148601022a 0x3da0f8c0c704ad))) (q (q (w 0x245c0e981390606 0xde40f88a530c42 0xdd451d40f7825e 0x94c127827d0622) (w 0x3de07b80d283e3 0x20432b41f5848a 0x6745d24081853a 0x17c0ec81a0842f)) (q (w 0x5ac063826912ca 0x17e0e78681018a 0xbba001c00311b1 0x231c0cf40c583f2) (w 0x53433b80770c3e 0x3120a6c12f02d6 0x316427821f0d02 0x37c0e7c2bf0241)))) (q (q (q (w 0x67c06941f980e2 0x8ee05f887e844f 0x25b2122c2bf19bd 0xde411d4247857e) (w 0x31c0cf8c7e849f 0x2364529835d00ee 0xbbc33b861f115a 0x73a0cfc12f049e)) (q (w 0x91c0cf81cf8ae6 0x336a122c02f048a 0x772122c245057e 0xb020eec80b03ea) (w 0x20420f6c1ed017e 0x17c05f83bb144a 0x84c36888090082 0x91e10f868105de))) (q (q (w 0x34c13c83850045 0x1e7c2f5821f048e 0x9140ee802f100a 0xc9c3db81f68047) (w 0x13240e841f791ce 0x48406c81f7098e 0xc7c1ba86d1057e 0x56c10980710632)) (q (w 0x9dc077842304f2 0x7d40cf81ed01a6 0xbc0ee8023025e 0x312011c24505aa) (w 0x8c401802f0712 0xafc46e4023848a 0x4fc38d40c58046 0x8c290880b0bd6))))) (q (q (q (q (w 0x7e20adc02f018a 0x1fe4438819f8a66 0x484058810a83a3 0x56c0978023057e) (w 0xddc06c82028163 0x1fcc5a3875f00e2 0xc7c3f7879b0196 0x42e097830f0632)) (q (w 0x32c5a381cd0ebd 0x19dc164816a839b 0x7e457c85330c3e 0xafc090810b039a) (w 0xbc0ad80b103a2 0x1c8a058c0c50046 0xc3c0178389027e 0x2c4429884f0fda))) (q (q (w 0xaa2011c023018a 0xafc09085730b42 0x1ff440b80350142 0x286011881f1046) (w 0x261c017819f1039 0x1ff440f80a10fce 0x4a2011c023102e 0x2c610680a193ba)) (q (w 0xb12011c02302ca 0x5b40e240c58606 0x21c429988768217 0xddc0a48184827f) (w 0x52610986770236 0x1eea011c0bb0045 0x76a0adc19506c2 0x21e465c84f306f2)))) (q (q (q (w 0x5b610f880b10b6 0x1e6c15c809d0405 0x52400488b50fde 0x9743da81e50236) (w 0x8a430081eb0602 0x172004c21f0c06 0x6320c2c52b061e 0xc0407885eb0236)) (q (w 0x31417f40f183d6 0xf9419581b70492 0x31611086bb1446 0x11c1fe801b0109) (w 0x1dc1218647083a 0x13bc1dd81e88037 0x8cc2ad82b4833f 0x12ac28d851f0b8a))) (q (q (w 0x18e46028121034e 0xc43a487370e96 0x205a018c74d0e9e 0x67c07741c58552) (w 0x2fc673419f8846 0x1b7c12f41cd8176 0x1e40f841d18bf2 0x6c618181b080f3)) (q (w 0x6e02083f70035 0x31c42a80c50551 0x21e44358571022a 0x8c0e68be90476) (w 0x1e439840c5817e 0x31409080d900f3 0xaa400f87c710c2 0x84c33b8be910aa))))))) (q (q (q (q (q (q (w 0x2fc4358571022a 0x3160e6823b0046 0x3143fd80d700f1 0x84c08a801f0cee) (w 0x1f1c42a85710552 0x8ec05f886b10c2 0x2ec5f481cd0046 0x10602080d280f3)) (q (w 0x2882062c1b10601 0x70417040d7821e 0x1b6462d8a91025a 0x201c40187e50a42) (w 0xa2438d40d98046 0x288428e8c05025b 0x2024403880f0363 0x70667582130da2))) (q (q (w 0x70408a80c70561 0xbc03c802319d6 0x15c40b280d68383 0x16cc09788531096) (w 0x76e0b282de839b 0x147401682890e4d 0x20fc0ed85711002 0xde40e680c506f2)) (q (w 0xbc03c80230382 0x203c36881b0839b 0xa2400d41b18426 0x14745d88c0501a6) (w 0x4540b780dd1016 0x201c40188090362 0x1b44090879f101e 0x235411486010426)))) (q (q (q (w 0x59409780d68037 0x6c1bc80c50b66 0x1e401181cd11aa 0x4bc2c2401b805e) (w 0x7c04240c58c4a 0xcfc0cc809d009a 0x45411c829f02de 0x7041bc80c504ea)) (q (w 0x19dc1af82290c02 0x16cc01188df0426 0x7e00d802f00f2 0x136407826d01b1) (w 0x2406286d90195 0xd7c00f8121009a 0x88433b86011216 0x6c46f82130452))) (q (q (w 0x1e42d98023005e 0x13240ea40098176 0x8c2c4401b8996 0xa8441240098012) (w 0x207440f84ef017e 0x206c3858823005e 0x62004c0230012 0x1aa00cc3190aba)) (q (w 0x1cba00fc0090046 0x33b2026c0090316 0x7a203cc0090316 0x8bc23582e9077e) (w 0x8d400d408589de 0x1cc2062c4cb0992 0x8340c584d7010a 0x235410986d102ca))))) (q (q (q (q (w 0x2400f804d0026 0x83c47340d78046 0x63c00c83e708da 0xde455d813905fa) (w 0x19dc16184210e36 0x180c10986f30dc6 0x1aec2778885043e 0x45a06cc8d50442)) (q (w 0xac06c81c70b72 0x84c37186d10316 0x314277801311aa 0x13403c80d709ae) (w 0x1b8c368801f02ca 0x4c46a82130de6 0x59430380230012 0x14d426b401f8012))) (q (q (w 0x8c0b2801f00d6 0x209200fc0bb0012 0x2074094892d0696 0x1b4440f84ef005e) (w 0x208c00988d50426 0x7c40d81650012 0x8c00f85d30046 0xc2c142816a8013)) (q (w 0x1edc48e87c6803f 0x85a011c1970336 0x9643f9404d8346 0x24b4017875f0ff6) (w 0x180c05d87ed0076 0x8a410f86f30d56 0x20c02b87e50426 0xd1c0b2805711ba)))) (q (q (q (w 0x2ec312403b818e 0xec15f88dd022a 0x444041403b80ae 0xe7401d805702ca) (w 0x9645ad406b8076 0xbc3af87f300f3 0x245c4c686f50d8a 0x2ec3f68a530c42)) (q (w 0x1ac01d80570fca 0x59405f82188077 0xc540b880da80d7 0x27743a384710566) (w 0x88408a890b02ba 0x237405d807110a6 0xec09080df00ae 0xacc15e81ca8107))) (q (q (w 0x1cfc576820b066a 0x242c025811d13ba 0x200c11081ff022a 0x237406f8083101e) (w 0x2ec01d80570242 0x1b140ae404b857e 0x48406f857b022a 0xe7405d804b0076)) (q (w 0x904438403b8096 0x20e01785ea8097 0x22ca062c2770075 0x11041f280590652) (w 0x11ac14684b30c46 0x2d2454e82cf0a46 0xbc09080570076 0x9643944059818a)))))) (q (q (q (q (q (w 0x90c0b2818d0646 0x1bd44c689170712 0x2be402c862101af 0xbc1c482c1025e) (w 0x2d2406280bf0242 0xafc01d80570176 0x35a02cc03b0106 0xe2457c86210d8a)) (q (w 0x15c5a385eb0176 0x31405f802f0582 0x48201dc03b00b2 0xee02c803b073a) (w 0x60c39f89dd0ec1 0x62202cc71b030e 0x2884673812b1092 0x37c2bd8169025e))) (q (q (w 0x2982041c0130056 0x7ec10a835d0606 0x1dc1328263036e 0x88448580df0072) (w 0xac2bd821f0c06 0x31602b80450026 0x20c01c807f00d5 0xac02280df0af6)) (q (w 0x2fc4df80d30026 0x1ae02b803b0176 0x1204561802901d1 0x330403b8c390672) (w 0x12ec0ae8039018a 0x11406f857b13ba 0x2ec02b80130056 0x4ec02d40298076)))) (q (q (q (w 0x191c20e83950966 0x11ac03b81711872 0xb3c2918a9d0072 0xa46a18473025e) (w 0x11406f857b02ca 0x2ec02b80130056 0x1caa014c03b00d6 0x6342fd81830a66)) (q (w 0x5040c38bf080b7 0x15c02280df072a 0x20e29180130056 0x1b141a784b301fd) (w 0x2a74146808307a2 0xa402d82cf13ba 0x164017806b0076 0x1443540298076))) (q (q (w 0x4ac01dc86510ae 0x85202dc207056e 0xb6c0df826918ba 0xcfc0cc83710076) (w 0x242c02d8169064e 0x11410f895b0442 0x2d545a7403b80ae 0x2040b7405b883a)) (q (w 0x454300809d0576 0x1ae1148327067e 0x8f423283f10225 0x2b40908cc108f6) (w 0x15c3f280c701be 0x1d1c02981088103 0x1c451088a5199e 0x3940904053822a))))) (q (q (q (q (w 0x602041c0df015a 0x277424c409d862a 0x3160b28d430e46 0x202c39f8109101d) (w 0x345a740d7900e 0x3602b8647043a 0x1fc4478a2f0429 0xe403b800d01a6)) (q (w 0x35c02980c5025e 0x87c107866507ca 0xcb4056846b0242 0x1b144ee8a9d064a) (w 0xbe405d80570196 0x452006c02f0052 0x1e43af40538106 0x20402987f30fda))) (q (q (w 0x45435586030de6 0xbc114821f0426 0x14e05d815d00ae 0x14c46f80610fd5) (w 0xbc01482f900ae 0x86c02d4053801a 0x34c248849707fa 0x24b4660803b0936)) (q (w 0x31423985fb00b2 0xe411480770d56 0xac02287eb01be 0x340ae80530026) (w 0xbe405d805702ca 0x3084006c02f0052 0xbcc1688b7e8053 0xb1a01cc9030126)))) (q (q (q (w 0xe200ac077002a 0xde481803700c6 0x2ac1578095054d 0x1dc0bd817d0f7a) (w 0x13201dc0d3060e 0x10d457b846901ea 0x1360ab83ef171a 0x9a40bd82cd07a5)) (q (w 0x256c104827300ee 0x2ef2029c207043e 0x41a02cc2f306de 0x1a6202dc75f024a) (w 0x9643b74063801e 0x1cfc04e880e80f3 0x1c3c12c872280ff 0xeb448140818e62))) (q (q (w 0x34f406b408380b2 0x21c4036874c8127 0x121404c84b4812b 0x1d41ca81628133) (w 0x20c4f68bf71266 0x15c02c816706de 0x1b4427781e880b3 0x14c438886d0426)) (q (w 0x11ac0844083837e 0x1d5c4ee8a9d0e6a 0x1e4c3c6878704b2 0x1dfc3c7878b0f2a) (w 0x180c11486ab001a 0xbe410986f3043e 0xfa04ec0bb065a 0x39400a817b014a))))))))) (q (q (q (q (q (q (q (q (w 0xbe410f895b13ba 0x15c01b80d3065a 0x4c413780b2802b 0x20c3db887110da) (w 0xfe17c81bf00a6 0x218c43583f90595 0x24c09e803f10ca 0x2a74192846b0242)) (q (w 0xdc069801500ca 0x84c37180bb013a 0x56196805705f2 0x1a6412c809f0edd) (w 0x3c405884f10f2 0x2fc0178014807f 0x9640d687868107 0x1e543c686c50eae))) (q (q (w 0x8a4355800d0efe 0x84c379821f0c06 0x24e196802f05f2 0xbe410f895b0075) (w 0xee02b8037065a 0x218c43582590ed5 0xec0df89c7100e 0x15c362803701a6)) (q (w 0x87c30182290d56 0xbc17c82130de6 0xee05d8093065a 0x21cc3b687151099) (w 0x5ec1d681b28127 0x2fc01d8082813b 0x24ac23a81608107 0xc940b040ab925a)))) (q (q (q (w 0x1e5412c875713ba 0x1dfc05d87870156 0x8a4355878d0f26 0x84c379821f0c06) (w 0xa40068283132a 0x2ae0d186d48053 0x221a056c26701a5 0x22c06940b38486)) (q (w 0x3160e480d28117 0x26fa06bc21101a5 0x90c37c40d98486 0x37e51c80d281bb) (w 0x34a072cc0301a5 0x261406940e9981e 0x3fe4cf80d281eb 0x34a083cac701a5))) (q (q (w 0x18d4069410997f2 0x4564c180d28227 0x34a08bc96f01a5 0x304069411d9206) (w 0x4ae24b80d28183 0xbc2097cba701a5 0x27c06941318486 0x49e1218126813f)) (q (w 0x34a09cc24d01a5 0xd4406941338266 0x4f65bf80d28277 0x3420a0c24304ed) (w 0x21c06940d18486 0x55e1b680d2810f 0x34a0aec1fd01a5 0xb640694161946a))))) (q (q (q (q (w 0x17e02f80d282c7 0x34a01cc03901a5 0x5340694037806e 0x16602c80d2829b) (w 0x34a032c24300c9 0x4c015403f807e 0xde05d80368057 0x34e6818381141d)) (q (w 0x84c24f86f30555 0xe7436289530eae 0x1e5402b80290f72 0x1dfc05d8787017e) (w 0xa60068083005e 0x27740b3c7970a61 0x1b43ae82b282d3 0x15ec39f8aed00fe))) (q (q (w 0x5a4405407f901e 0x5a6404881100fe 0x5a436281671015 0x1b8c37986a30cca) (w 0x84c114821f0da2 0x202402683670af6 0xbc05d80571022 0x59e05f80830052)) (q (w 0x149c102807d060d 0xaac14f84910682 0xe0c092829b0092 0x88c3b68093140a) (w 0x8a435582130de6 0x213410f860312b6 0x1ca43db885910e6 0xf9406d407d90da)))) (q (q (q (w 0x2540f382b301b7 0x12e4ee874d0096 0x1a8c05f887100fa 0x15ec10f86650452) (w 0x2ec0b3804d06ce 0x20c01780570052 0x4740438038812b 0x5ae1bf82dc810f)) (q (w 0xcfc19381bd0372 0x1244200808700a6 0x21840ef88550eea 0x15ec11486ab017e) (w 0x2ec0b3804d06ce 0x20c01780570052 0x5be660849b13ba 0x1a34379841f007d))) (q (q (w 0x213a01fccc10936 0x654069807980f2 0x5bc01f8053196e 0x13344ee8cc10936) (w 0x84c37986d1017e 0x87c30182290d56 0xd9c2bd822313fe 0xa405d8167009a)) (q (w 0x254041802f00ae 0xe41a4809c81a7 0x11040f1416f819a 0x2a74254833f00ea) (w 0x1941b883991486 0x34c032c16f024e 0xd9c2bd80bf012a 0x20c0178167009a)))))) (q (q (q (q (q (w 0x1d602b80290176 0x224360827b00c5 0x2740408077011e 0x1b1404c807d02de) (w 0x1aac4ad860300ea 0x84c114821f0de6 0x59c02683670af6 0xa401780bb00ae)) (q (w 0x1cfa031c0bf0106 0xec00a4075870e 0x1b4405d8168802b 0x1a8c10986f30dc6) (w 0x15ec10f86650452 0xbc05f80150056 0xfa4317403b80c6 0x1a4c52c803d08da))) (q (q (w 0xd74293825500aa 0xa6c14c82ab0922 0x24c5028383024a 0x2164439884d0eda) (w 0x21c4436804b0f6e 0x84c37982210e52 0x199411486ab0d46 0xf62bd821f0c06)) (q (w 0x5aa01fc03f010d 0x124419380270802 0x218442a81df0eea 0x1e2013c2290d56) (w 0x6f40dc80270a62 0x330424d803f00a6 0x84c37986d113ba 0x87c30182290d56)))) (q (q (q (w 0xec05d803d0af6 0x15c05f80150052 0x18c009802b005e 0xec05d803d00ca) (w 0x54015857b0026 0xa4031802f017e 0x9e0ba874c802b 0x204360827b0d91)) (q (w 0x5bc03a8077004e 0x1b140d68099013a 0x4c01480bf002a 0x8a435582130de6) (w 0xbc10f860312b6 0x56031802b0af6 0x9e00a800d1201 0xbe405985ab00b1))) (q (q (w 0x13840a2814a8053 0xabc57b80c50e2e 0x1ef401c813d0256 0x504066811d01da) (w 0x540138029005e 0x2fc15087fa802b 0x1fe43f887f509de 0x15c01788df0fe6)) (q (w 0x127c02d4027802a 0x6b401b80298fda 0x1d7c3f280bf0ff6 0x3400a877d0196) (w 0x9e017802700ae 0x1fb446e849f03dd 0x1fcc01380bb009a 0x343be802f0fea))))) (q (q (q (q (w 0x1f9405f87fb0706 0x5402b80cb0ebe 0xe74014816e8077 0x444065875f035a) (w 0x9c3f280bf0ff6 0x343be802f0076 0x742006c057002a 0x1b8c142827f06e6)) (q (w 0xc3c109861d0602 0x7ec1348116802b 0xa61bc8300804f 0xd5c0bb8077056d) (w 0x31c07080fb0232 0x19940df86cf042a 0xc3c0b98271043e 0xa040e3403b8a7a))) (q (q (w 0x26f437182850666 0x2454109817308da 0x1ddc29a84ef05d2 0xf63c083790f16) (w 0x37c0ab80e31241 0x21841518014807f 0x12e06f8698802b 0x1363c787ab0f29)) (q (w 0x1ff43bf818b0e35 0x64438d4053801a 0x1ec11f40558ec2 0x19dc3ca8755061a) (w 0x27c01f40578426 0x16620980aa807f 0x16202dc2890589 0x247a02ccb8d013e)))) (q (q (q (w 0x18e04f80df191e 0x3540bc81610205 0x1cc2032c09f018e 0x15203ac7750322) (w 0x15600687fd0d8a 0x1db203cc00d0161 0x56a03dc74d0202 0x14740e1407d832e)) (q (w 0x203c096861c8103 0x7aa041c00d0ffa 0x15f418d80878d8a 0x17ac402879f0106) (w 0x2fc408800d0ffa 0x20e01788091016 0x332c047c39d06cd 0xb54041857b0ace))) (q (q (w 0x25616a80368107 0x266041802f00a6 0x2f2c1b5879703dd 0x47401c8163027a) (w 0x2044404800d019a 0x53c09e409d81be 0x27403f40c5818e 0x26402a802f0af6)) (q (w 0x8a437186650d46 0x14c05f8213043e 0x15ec405802f0bd6 0x2042029c0830056) (w 0xbc40480bf0596 0x9e4041802b0af6 0x343fe880b00a6 0x3c04f804a80a7))))))) (q (q (q (q (q (q (w 0x1741438014801f 0x19dc0378023030a 0xbc16a82f90426 0x34004828300a6) (w 0x1d3c05d8096802b 0x1560de82148097 0x243c0802f0129 0xfc1bd407f801a)) (q (w 0x1b201fc781103a 0x30c159847101b6 0x4ec1b3803f0e82 0x180c35186ab00fe) (w 0x87c11486f30cca 0x261c41187810426 0xd9402982d50012 0x3405f8825005e))) (q (q (w 0x205c12c8762807f 0x20740298a110d8a 0x1bcc01f80bf104a 0x1aac10f86030426) (w 0x3401783650452 0x20e1ce832c80ff 0x3401f807f12a2 0x2654014407f85aa)) (q (w 0x18dc01240298f2a 0xd9c2f882b300da 0x21fc02c801f0eaa 0x1bc3e3886100c6) (w 0xde41b9837503d6 0xc0433b86650d46 0x1334109821f0452 0xb540c28029002a)))) (q (q (q (w 0x2fc00680090506 0x56017805300fe 0x47200fc09f0071 0x334017817d018a) (w 0x16605d8388804b 0x15b433b89430049 0xa400a82c1027e 0x340048283030a)) (q (w 0x2fc03f805305aa 0x1d640d44015805e 0x1dd43b6876f0ed2 0x1fc029814913ba) (w 0xbc05f80150afa 0x1ddc3c481a88053 0x1b63ca878f0f1a 0x1d343a787370351))) (q (q (w 0x2561bc80cf0036 0x84c379802900ae 0x2fc00a857d00da 0xa6017805300fe) (w 0x344ee804301e1 0xc340e980588087 0x12c16085330e9a 0xd9c1aa80430582)) (q (w 0xa416a82f9073a 0x2fc00a857d00da 0xa6017805300fe 0x7ac18083031955) (w 0x12d424d80a700c6 0x1bcc33b800d090a 0x16c39840438426 0x12e43c8755061a))))) (q (q (q (q (w 0x16610986f30129 0x1fc02980430096 0x542be802f017e 0x137c0a540438052) (w 0x1ef4383815d0ef2 0x121460d817d05d6 0x1ca2025c0cd0016 0x49403d86790092)) (q (w 0x1d3c33c81008093 0x12c02485330066 0xe240c68125093e 0xb0405d801f06f2) (w 0x14c014804305f2 0x5401780bf00fe 0x15ec04183668053 0x5600a82d50052))) (q (q (w 0x340048283051d 0x2092014c01505aa 0x207c40e8781000a 0x1dd2002c7a31032) (w 0x1db43b787690352 0x277402c80568067 0x1f402681490066 0x87c4ad80bf000a)) (q (w 0x5406c8053001a 0x16014857d005e 0x15ec1b380830051 0x2092002c2d5000a) (w 0xd7c36880298cc6 0x3406c82130cee 0x5416a802f017e 0xcc1d8805c8067)))) (q (q (q (w 0x2fc109867700de 0x5406c82d5001a 0x1b443314033805e 0x2fc41280438426) (w 0x5406c800d103a 0x1eac4394049805e 0x21c211404b90da 0x54019800d009b)) (q (w 0x4c2019c049017e 0x14c019887906f2 0x2fc017801501b2 0x23c14140158092) (w 0x59400a857b065a 0x1db2002c2d5000a 0xa9200ac7290322 0x1034119825109ea))) (q (q (w 0xc7457181a718f6 0x6450784cd04fe 0xf405a8abb06f2 0x1e343bb87890f2a) (w 0x11343c987810f1e 0x27fc02982d50012 0x19dc0068a010dea 0xac2bd82130dc6)) (q (w 0x1200cc02f000a 0x15ec012403380f2 0x61401980050056 0x199401f800d05aa) (w 0x14015857b043e 0x1d52012c02f017e 0x5201ec7310326 0xbc0128533003e)))))) (q (q (q (q (q (w 0x9601f8033000a 0x19fc395800f035d 0x1401f8025001f 0xb2463940258066) (w 0x1260318074807f 0x75c01f855b05cd 0x126c024837903de 0x1bcc33b8485096a)) (q (w 0x147414c834c8093 0x19dc01f86b30402 0x1bcc1bc801b0046 0x28943a6401b8426) (w 0x19400d83bf061a 0x340248073007a 0x942be803300a6 0x15ec10986d100fe))) (q (q (w 0xbc05f80050056 0x1fc0198005001e 0x54299800e8037 0xcc03f801b003e) (w 0x10a007c005005e 0x207405f88250af6 0x364002802b001a 0x8c200dc02f001e)) (q (w 0xb7412982010136 0x1adc0da81f3009e 0x840dc85f90be2 0x33dc16d86c106c2) (w 0x31cc1b9837510c2 0x3413c80b70d66 0x1f4109867700a6 0x15ec05f821f12b6)))) (q (q (q (w 0xbc06c80050056 0x152011c01b001e 0x6d402882dd01c2 0x9ac1388b3b0c7e) (w 0x2efc450803b067e 0x32e443b837905ae 0x8c42d887910da 0xb540068019030a)) (q (w 0x1f4301866500a6 0x15ec05f821f12b6 0xbc06c80050056 0x1d3200cc01b001e) (w 0xc3460d803d05ae 0x14c13c80230606 0xbc06c8005017e 0x1600c801b001e))) (q (q (w 0x21e44368a0905ad 0x36400d80bf000a 0x160178053001e 0x3e39481930e99) (w 0x1dc154810f109d 0x6e09980c08033 0x4c01c80a50225 0x9609e811c8047)) (q (w 0x1dc00680190389 0x1c6c271805a8033 0x343fe880b0916 0x1fec13a87188067) (w 0x1d7c01cc11b017e 0x1f9c3f287f30196 0x1401782f9001a 0xec01b877c8077))))) (q (q (q (q (w 0x7201bc02f000a 0x1e043bf879506f2 0xbc006800914ea 0xa24512401d817e) (w 0x1ff440588110e36 0x84c368800d1012 0xac4090403b85f2 0x1d8c4ee8741045a)) (q (w 0x205c0388259018e 0x20743c0837d104a 0x18400e403d801a 0x10e1fb8646807f) (w 0x180c35586f30079 0x8a4109803b1172 0xc0c00382c5043e 0x19c1348109127a))) (q (q (w 0xfc4ed80430036 0xb8c05f804105f2 0x7401784bf0176 0xa4c1db401b806e) (w 0x247c49081a1033a 0xcec3d880e91246 0x2ec05f8041001a 0x313201dc08b00ee)) (q (w 0x1dfc0ff833713ba 0x1e0201ec21f1172 0x1c01e801900da 0x2ec00d80770076) (w 0xbe4006801d0afa 0x6601b80bf005e 0x209200dc0fd0561 0x974198881d063a)))) (q (q (q (w 0x235201dc21f0d02 0xa9c2ad803b127a 0x1ef417b82f504d2 0x3d408b80ad0212) (w 0x276c08380a500ce 0x7c05d81eb0036 0x10405f8019019a 0xbc17c800d006e)) (q (w 0x6401180b08033 0x1df200cc00d005e 0x1f9c065875f0072 0x1fcc5a387e5001a) (w 0xc5a00dc005005e 0x49424f832f004e 0x2ec3fd87ed0a3a 0xbc3f9801b017e))) (q (q (w 0x1fd4065875f06ee 0x1400687e70fca 0xde42cc802c8037 0x265405f87950f72) (w 0x243c9877f0f1e 0x6400d8035001a 0xeec0e1401f805e 0x147418d805f0da2)) (q (w 0x2044000821f0426 0x2024405877f1006 0x343cf88050bd6 0xd1408a4001806a) (w 0xb9406b800b090a 0x51c11380ff06d2 0x534181812e8017 0x1cc448f828903b2)))))))) (q (q (q (q (q (q (w 0x8e01a887910aa 0x76414481390755 0xde442787b10e46 0x8e01a802301ee) (w 0x1e3c3888b350f29 0x1dc04580230f1a 0x2ec05f80010016 0x7c2be839d0242)) (q (w 0xbc0208019006a 0x55409740018036 0x35c14a8d1d01ca 0x334056836911ae) (w 0x6c0a3802f0002 0x1e4000c019001a 0x2c06680248017 0x40228147005e))) (q (q (w 0x30a000c0050032 0x1eac07787fb125a 0x1f9402287f511be 0x400680050fce) (w 0x21b40cf88628017 0x6605982130da2 0xc7c19080310ea9 0x4341b8837306ea)) (q (w 0x9e421180ef0f56 0x2cc10986d1001a 0x34115401b8032 0x46414b8326803f) (w 0x3f4474802381ba 0x8e011817e804b 0x12b428f83ff0a19 0x11c05d8471102e)))) (q (q (q (w 0x1a4490874107d6 0x8c06380f301d6 0x1ff400e80250242 0x207440f88190f46) (w 0xbc00f88231036 0x88c4ff82290d46 0x4059800d0e16 0x1dc04840258016)) (q (w 0x9c5468024804f 0x2074385821f12b6 0x4059800d0ffa 0x96005801d005e) (w 0x66438883f0031 0xb60be80eb09c5 0x5b2018c80b01de 0x2cc002801b017e))) (q (q (w 0x64018802301d6 0x74000802f004a 0x6a411d401b8016 0xc400d885f10ee) (w 0x1f40178019003a 0x2c059821f12b6 0x92a00dc0250002 0x9c637803301d6)) (q (w 0x87c4ad801b00ee 0x6400e80b3001a 0x4017800b004a 0x4dc41c80168037) (w 0x3f41b181590232 0x235413c820702a6 0x1400d880119d6 0x2c0128019003a))))) (q (q (q (q (w 0x745ce8001005e 0x24b42e840198016 0x9e427782d3010a 0x1e3c3c987810f16) (w 0x4c46a82130da2 0x290c073401b8166 0x3e407987411242 0x2074013817d1632)) (q (w 0x235410f895b0ffa 0x6400d80b30026 0x340008009005e 0x2c64007401d8016) (w 0x5461686b0801f 0x2e2007c00f0112 0x11c40af4015924a 0x1cc0bd82910692))) (q (q (w 0xcfc1de8377044a 0x5ec0798119002a 0xac059817d1632 0x74007801311aa) (w 0x3400080090036 0x56017800b0032 0x248c0c88c2d0ec1 0x5404480270e36)) (q (w 0x235410f895b001e 0x6400d80b30026 0x4004802f0016 0x6c5ce801d001a) (w 0x4017800b0032 0x3082005c00d0012 0x41200ac00d0012 0x108c077895b06e6)))) (q (q (q (w 0x25c200cc279043e 0x13343c78019057e 0x81c29d87890eee 0x2c00080150f1a) (w 0x243c0877f000a 0x24b4094401b801a 0xde42c1831c803b 0x743ca82d3016a)) (q (w 0x1dfc3c9878f04f2 0x84c36886770f02 0x400a878d0a76 0x2400d801312e2) (w 0x108c3fa4009801a 0x1f94065875f06ee 0x4002800d0fce 0x3bc03b802c8027))) (q (q (w 0x343fe880b026a 0x5606c821f12b6 0x6dc1818cc309c5 0x1ff4405801501de) (w 0xa440e4015801a 0x6200dc001001a 0x12c3d5820710c2 0x5400d816d00fa)) (q (w 0x84c10f86d112b6 0x1334000800501b2 0x4c00580bf005e 0x73c00540138012) (w 0x147418240158026 0x2fc0a1894b06f2 0x21c42e7887704f2 0x203c3fc8823005e)))))) (q (q (q (q (w 0x140068013002a 0x4e004800b0002 0x2e746168a430155 0x2dc28e8312802b) (w 0x1ff4405881104f2 0x6606c800d1012 0x3c0138989067d 0x2fc0f580190036)) (q (w 0x19dc36886f312b6 0xac2b98213043e 0x406c800d173a 0x140228015005e) (w 0x3e00580090026 0x5400781511045 0x4c0228009001a 0x5a004c00b000a))) (q (q (w 0x1d7c1bb811b0686 0x1f9c3fa82790196 0x143be80450fca 0x1c6a005c00d0002) (w 0x20143cf800101a2 0x339c035804a801f 0x9e40408be88027 0x84c36888091016)) (q (w 0x200ac00101b2 0x1c7200cc02f12be 0x256c006801f1112 0x6e00080d9043e) (w 0x207c00d8061000d 0x2401780bf001a 0x184004401b8176 0x3c3d58012803b)))) (q (q (q (w 0x1c10f895b00fa 0x406c8005003a 0x6c05d802f017e 0x5b40308d2c800f) (w 0x364002801b000e 0x2401780bf0002 0x540548802800f 0xbc05f800d0ffa)) (q (w 0x2ec004839d0242 0x1684001400f800e 0x14006881d102e 0x2ec266802f0002) (w 0x1cc2001c00f000e 0x442a887318a2 0x295405d8018800f 0x19dc33e861f137a))) (q (q (w 0xbc05f800715aa 0xc13c800f0176 0x282459e40078002 0x32e451088790027) (w 0x2ec0078003000e 0xe000802f017e 0x1e543dc83790609 0x1e043c78279017e)) (w 0x36400680030efe 0x322001c001005e 0xc005800d0142 0xf)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523758),(1,12483543072),(2,1523767),(3,12483543071),(4,2031802),(6,1581242),(8,16711606407),(9,37781330205424963308224538),(11,19647258443765338347929626),(15,1053944571681431595),(23,235),(34,12214255649),(38,5111783772295087127996110226186272),(57,85772108046369),(62,166030618255395),(70,8043645193032022056987),(73,777502515631912631258514415666),(80,105563720753185),(81,540496282285162547),(87,187),(89,15435948079),(93,219),(94,5050926636938810010444750165295152),(95,253),(101,12215099446),(108,15704383535),(110,8486326530504804843567),(133,252556089988697558548417167366),(134,292188005373649856338816401437),(144,14362820694),(182,41875428411621466545755324086462308384),(210,17780493410353163441833349192282923042),(213,5111746634093908449465135412928544),(221,16443400371),(235,1711436585662906428),(239,9298140883638609731611),(245,1135012671697158205),(283,272366455901177885670498369550),(300,940939013525403961419945697309),(301,4353913519544891490351),(342,272366455901177885670498418720),(375,96722588789153246367678496),(386,34156213174233988197646368),(398,4612217506962676211772),(407,37782916774041237999403034),(414,747786514412194790885234630746),(415,35667370444245926192472090),(522,86871888109601),(787,16711606425),(812,540496280338980882),(850,3383643),(866,2039965),(890,3416445),(971,8043618171438351753274),(1013,126458199982199),(1103,3383599),(1110,3383611),(1119,11585037196439035723823),(1136,12765561280206010277917),(1246,3481969),(1282,9298212941231439978587),(1319,136903627784342),(1322,13577366650333239451695),(1340,136905574105303),(1573,8633913996085943459883),(1628,1053944574902657067),(1644,1135033564296872055),(1659,9298212957725321977899),(1679,1053968771004162154),(1686,126458199466096)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404124 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (w 0x1c3c080a10829 0x6aa001c00d0006 0x29e43f5400783d6 0x9e405e875f021a) (w 0x1f943fa80cb0fe6 0x4002800d0fce 0x1962005c02f0012 0xc7419f825b023e)) (q (w 0x3740dd8a78801f 0x4600880fd149e 0x1b143b181eb001d 0x1ff440f881d104a) (w 0x15f40008005001a 0x1340b6400f8012 0x4002800d001e 0xc12007c009017e))) (q (q (w 0x206c28e837904f2 0x34b42bb8cd9100e 0x44090800f1a3e 0x2cc017800b017e) (w 0xc0048001001a 0xbc06c800e8007 0x84085400b8002 0x69408f812303c2)) (q (w 0x1fcc00b8237055a 0xbc13c83771896 0x1e6c3fa80cb0ebe 0x1400687e70fca) (w 0x173c00184cd0002 0x127c197400b8016 0x14743b181eb011a 0x207400f88170d8a)))) (q (q (q (w 0x343fe881f104a 0x1a007c0090002 0x3440886c50f2e 0x2ec01780bf0002) (w 0x29543b640078012 0x77c00b40118eea 0x2ec007800119ee 0x2fc0f58007005e)) (q (w 0x28c0eb4015801a 0x21340498a0511c2 0xa5c19e82fa802f 0x69445f82590606) (w 0x1f40088015002e 0x22b435286f5137a 0x19dc33c867d113e 0x4002827905de))) (q (q (w 0x2ec00784cd0afa 0x1b140f58007005e 0x24001800b017e 0x4940094003801a) (w 0x21e4427876f1972 0x3c00086c50006 0x2405f802f0176 0x189c0394001800e)) (q (w 0x2ec00740038d8a 0x114001802f017e 0x2bc0008009000a 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1755 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h57 h80 h97 h103 h104 h112 h114 h125
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u40 := (R u104 Z2011 104)
  have u102 := (R u112 (R u104 (R u103 Z2039 103) 104) 112)
  have u100 := (R u112 (R u104 (R u103 Z2042 103) 104) 112)
  have u120 := (R u112 (R u104 (R u103 Z2045 103) 104) 112)
  have u72 := (R u112 (R u104 (R u103 Z2046 103) 104) 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u106 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u102 102) u114 114)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4054,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1027,Z1872,Z3337⟩,⟨Z314,Z1198,(R u112 (R u106 Z2262 106) 112),Z3619⟩,⟨Z559,(R (R Z1393 u95 95) u123 123),Z2700,Z3881⟩,⟨Z778,Z1509,Z3080,Z3966⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4076 u57 57),(R u1 Z100 1),(R u1 Z100 1)⟩,Z1075,Z2077,Z3462⟩,⟨(R u1 Z423 1),Z1262,Z2349,Z3721⟩,⟨Z625,Z1413,Z2757,(R Z3907 u72 72)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1550,(R u127 (R u125 Z3153 125) 127),Z3986⟩⟩,⟨⟨⟨Z159,(R Z4120 u120 120),Z159,Z159⟩,Z1126,(R u106 (R u98 Z2158 98) 106),Z3521⟩,⟨Z491,(R u18 Z1303 18),(R (R Z2538 u97 97) u114 114),Z3794⟩,⟨Z652,Z1438,Z2863,Z3925⟩,⟨Z937,Z1628,(R Z3200 u61 61),(R Z4012 u57 57)⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4151,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2218 u111 111),Z3577⟩,⟨Z532,Z1355,Z2636,Z3854⟩,⟨Z722,Z1479,(R (R Z2990 u42 42) u57 57),Z3945⟩,⟨(R u18 Z972 18),(R u34 Z1715 34),(R u63 Z3268 63),Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4060,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1039,(R u103 Z1894 103),Z3397⟩,⟨(R u103 Z341 103),Z1202,Z2278,Z3639⟩,⟨Z588,Z1398,(R Z2721 u61 61),Z3885⟩,⟨Z783,Z1519,Z3094,Z3973⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4083,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u18 Z1082 18),(R u106 Z2096 106),Z3467⟩,⟨(R u65 Z440 65),Z1273,(R u112 (R u106 Z2368 106) 112),Z3738⟩,⟨Z631,Z1421,Z2768,(R Z3913 u72 72)⟩,⟨(R u82 Z901 82),(R u63 Z1562 63),(R u127 (R u125 Z3163 125) 127),Z3991⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4125,(R u1 Z200 1),(R u1 Z200 1)⟩,Z1135,Z2170,Z3539⟩,⟨Z513,(R u82 Z1323 82),(R u34 (R u18 Z2560 18) 34),Z3806⟩,⟨Z658,Z1443,(R Z2883 u40 40),Z3932⟩,⟨Z950,Z1632,(R u63 Z3234 63),Z4016⟩⟩,⟨⟨⟨Z249,Z4156,Z249,Z249⟩,Z1182,(R (R Z2222 u111 111) u123 123),Z3589⟩,⟨Z543,Z1363,(R (R Z2645 u119 119) u123 123),Z3861⟩,⟨Z726,Z1490,(R u106 Z3001 106),Z3953⟩,⟨Z995,Z1755,Z3317,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4064,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,(R u34 Z1922 34),Z3432⟩,⟨(R u103 Z345 103),(R (R Z1232 u72 72) u120 120),(R Z2300 u61 61),Z3654⟩,⟨(R Z613 u80 80),Z1402,(R u125 Z2743 125),(R Z3897 u72 72)⟩,⟨Z791,Z1529,(R (R Z3118 u123 123) u128 128),(R Z3978 u57 57)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4095 u120 120),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1103 82),Z2106,Z3493⟩,⟨(R u65 Z449 65),Z1283,(R u63 Z2401 63),Z3765⟩,⟨Z637,Z1426,(R (R (R Z2805 u102 102) u114 114) u120 120),(R Z3917 u72 72)⟩,⟨(R u82 Z907 82),(R u63 Z1569 63),(R u125 Z3175 125),Z3998⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4130 u57 57),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1153,Z2190,Z3553⟩,⟨Z520,(R u82 Z1331 82),Z2598,Z3826⟩,⟨Z671,Z1447,Z2947,(R Z3937 u57 57)⟩,⟨Z962,(R (R (R Z1655 u80 80) u95 95) u128 128),(R u63 Z3242 63),Z4020⟩⟩,⟨⟨⟨Z281,Z4160,Z281,Z281⟩,Z1187,Z2233,Z3595⟩,⟨Z548,Z1369,Z2655,Z3868⟩,⟨Z749,Z1500,(R u63 Z3023 63),(R Z3958 u57 57)⟩,⟨(R u82 Z1007 82),(R u103 Z1790 103),Z3323,Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4071,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1065,(R u104 (R u103 Z1991 103) 104),Z3452⟩,⟨(R u1 Z414 1),Z1236,(R Z2324 u111 111),Z3675⟩,⟨Z618,Z1407,(R Z2749 u119 119),(R Z3901 u72 72)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1540,(R (R Z3122 u123 123) u128 128),Z3982⟩⟩,⟨⟨⟨Z141,Z4114,Z141,Z141⟩,(R u82 Z1114 82),(R u106 (R u98 Z2151 98) 106),Z3500⟩,⟨Z471,(R u18 Z1290 18),(R Z2512 u57 57),Z3784⟩,⟨Z647,Z1432,(R u63 Z2817 63),Z3921⟩,⟨Z922,Z1606,Z3194,Z4008⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4143,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1158,Z2195,Z3561⟩,⟨Z525,Z1344,Z2619,Z3830⟩,⟨(R Z718 u80 80),(R Z1469 u61 61),(R Z2962 u123 123),Z3941⟩,⟨Z967,(R u34 (R u1 Z1666 1) 34),(R u63 Z3246 63),Z4028⟩⟩,⟨⟨⟨Z302,(R Z4164 u120 120),Z302,Z302⟩,Z1191,(R u112 Z2255 112),Z3615⟩,⟨Z555,(R Z1388 u95 95),Z2671,Z3876⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),Z1504,(R u63 Z3036 63),Z3962⟩,⟨(R u82 Z1011 82),(R u34 Z1802 34),Z3328,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4055,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1032,(R Z1875 u39 39),Z3339⟩,⟨Z317,Z1199,(R u106 Z2265 106),Z3620⟩,⟨Z560,Z1394,Z2703,Z3882⟩,⟨Z779,Z1510,Z3086,Z3967⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1076,(R u106 Z2091 106),Z3463⟩,⟨(R u1 Z426 1),Z1264,(R u112 (R u106 Z2356 106) 112),Z3722⟩,⟨Z626,Z1414,Z2761,(R Z3908 u72 72)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1551,(R u127 (R u125 Z3154 125) 127),Z3987⟩⟩,⟨⟨⟨Z175,(R Z4121 u57 57),Z175,Z175⟩,Z1129,(R u106 (R u98 Z2160 98) 106),Z3525⟩,⟨(R u106 Z498 106),(R u18 Z1308 18),(R (R Z2539 u97 97) u114 114),Z3801⟩,⟨Z653,Z1439,Z2872,Z3926⟩,⟨Z940,Z1629,(R Z3201 u61 61),Z4013⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4153,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3578⟩,⟨Z539,Z1356,(R (R Z2641 u119 119) u123 123),Z3858⟩,⟨(R Z723 u80 80),(R u125 Z1480 125),Z2992,Z3946⟩,⟨(R u18 Z974 18),(R (R u34 (R Z1729 u2 2) 34) u42 42),(R u63 Z3269 63),Z4033⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4061 u120 120),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1046,(R (R Z1903 u97 97) u102 102),Z3412⟩,⟨(R u103 Z342 103),Z1210,Z2285,Z3641⟩,⟨Z590,Z1399,(R Z2722 u61 61),Z3886⟩,⟨Z785,Z1520,Z3096,Z3975⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4087,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u18 Z1083 18),(R u106 Z2097 106),Z3488⟩,⟨(R u65 Z443 65),Z1274,(R u112 Z2371 112),Z3739⟩,⟨Z632,Z1423,Z2769,(R (R Z3914 u72 72) u120 120)⟩,⟨(R u82 Z902 82),(R u63 Z1563 63),(R u127 (R u125 Z3164 125) 127),Z3995⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4127,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1139,Z2179,Z3540⟩,⟨Z517,(R u82 Z1325 82),(R u34 (R u18 Z2561 18) 34),Z3808⟩,⟨Z659,Z1444,(R Z2884 u40 40),Z3934⟩,⟨Z952,Z1643,(R u63 Z3235 63),Z4017⟩⟩,⟨⟨⟨Z261,Z4157,Z261,Z261⟩,Z1184,Z2223,Z3591⟩,⟨Z544,Z1364,(R (R Z2646 u119 119) u123 123),Z3862⟩,⟨Z735,(R u125 Z1492 125),(R u106 Z3003 106),Z3955⟩,⟨(R u82 Z997 82),Z1766,Z3318,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4065,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1053,(R Z1929 u40 40),Z3434⟩,⟨(R u103 Z346 103),(R (R Z1233 u72 72) u120 120),(R Z2302 u61 61),Z3661⟩,⟨(R Z614 u80 80),Z1403,(R u125 Z2744 125),(R Z3898 u72 72)⟩,⟨Z794,Z1530,(R (R Z3119 u123 123) u128 128),Z3979⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4097 u57 57),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1107 82),Z2109,Z3495⟩,⟨(R u65 Z450 65),Z1285,(R u112 (R u104 Z2472 104) 112),Z3771⟩,⟨Z638,Z1427,(R u63 Z2808 63),Z3918⟩,⟨(R u82 Z910 82),(R u63 Z1571 63),Z3177,Z4005⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4131,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1154,Z2191,Z3555⟩,⟨Z521,(R u82 Z1332 82),Z2604,Z3827⟩,⟨Z694,Z1453,Z2948,Z3938⟩,⟨Z963,(R (R (R Z1656 u80 80) u95 95) u128 128),(R u63 Z3243 63),Z4023⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u102 102),Z4161,(R (R (R Z295 u66 66) u72 72) u102 102),(R (R (R Z295 u66 66) u72 72) u102 102)⟩,Z1188,Z2243,Z3596⟩,⟨Z550,Z1370,Z2656,Z3873⟩,⟨Z750,Z1501,(R u63 Z3024 63),Z3959⟩,⟨(R u82 Z1008 82),(R u103 Z1791 103),Z3324,Z4045⟩⟩⟩,⟨⟨⟨⟨Z88,Z4073,Z88,Z88⟩,Z1071,(R u103 Z1997 103),Z3456⟩,⟨(R u1 Z417 1),Z1247,Z2329,Z3716⟩,⟨Z621,Z1410,Z2753,(R Z3902 u72 72)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1541,(R Z3123 u128 128),Z3983⟩⟩,⟨⟨⟨Z146,Z4116,Z146,Z146⟩,(R u82 Z1115 82),(R u106 (R u98 Z2152 98) 106),Z3505⟩,⟨(R (R Z483 u2 2) u42 42),(R u18 Z1293 18),(R Z2513 u57 57),Z3787⟩,⟨Z648,Z1433,(R u63 Z2821 63),Z3922⟩,⟨Z925,Z1617,Z3196,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4145 u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1161,Z2196,Z3572⟩,⟨Z529,Z1345,Z2620,Z3832⟩,⟨(R Z719 u80 80),(R Z1470 u61 61),Z2965,Z3942⟩,⟨Z969,(R u34 (R u1 Z1668 1) 34),(R u63 (R Z3247 u61 61) 63),Z4029⟩⟩,⟨⟨⟨Z303,(R Z4165 u57 57),Z303,Z303⟩,Z1192,(R u112 Z2256 112),Z3616⟩,⟨Z556,(R (R Z1389 u95 95) u123 123),Z2682,Z3877⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1506,(R u63 Z3037 63),Z3963⟩,⟨Z1023,(R Z1824 u40 40),Z3331,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4057,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1037,(R u103 Z1892 103),Z3341⟩,⟨(R Z323 u39 39),Z1200,(R u112 Z2268 112),Z3632⟩,⟨Z562,Z1395,Z2707,Z3883⟩,⟨Z780,Z1513,Z3092,Z3970⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u18 Z1077 18),(R u106 Z2093 106),Z3464⟩,⟨(R u65 Z434 65),Z1265,(R u112 Z2359 112),Z3733⟩,⟨Z628,Z1415,Z2762,(R Z3910 u72 72)⟩,⟨(R u18 Z891 18),(R u63 Z1557 63),(R u127 (R u125 Z3161 125) 127),Z3988⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u72 72) u100 100),Z4122,(R (R (R Z190 u66 66) u72 72) u100 100),(R (R (R Z190 u66 66) u72 72) u100 100)⟩,Z1132,(R u106 (R u98 Z2161 98) 106),Z3536⟩,⟨(R u106 Z504 106),(R u82 Z1316 82),(R u34 (R u18 Z2551 18) 34),Z3803⟩,⟨Z656,Z1440,(R Z2880 u40 40),Z3929⟩,⟨Z941,Z1630,(R Z3229 u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z4154 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1180 u95 95) u119 119),(R Z2220 u123 123),Z3579⟩,⟨Z541,Z1357,(R (R Z2642 u119 119) u123 123),Z3859⟩,⟨Z724,(R u125 Z1482 125),(R u106 Z2994 106),Z3950⟩,⟨(R u18 Z981 18),Z1746,(R u63 Z3271 63),Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4062 u57 57),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1048,(R u34 Z1910 34),Z3415⟩,⟨Z343,Z1213,(R Z2297 u61 61),Z3649⟩,⟨Z601,Z1400,(R Z2724 u61 61),(R Z3895 u72 72)⟩,⟨Z788,Z1527,Z3097,Z3976⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4091,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z1087 18),Z2102,Z3489⟩,⟨(R u65 Z446 65),Z1277,(R u63 Z2394 63),Z3756⟩,⟨Z633,Z1424,(R (R (R Z2800 u102 102) u114 114) u120 120),(R (R Z3915 u57 57) u72 72)⟩,⟨(R u82 Z903 82),(R u63 Z1566 63),(R u127 (R u125 Z3165 125) 127),Z3996⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4128,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1145,Z2180,Z3542⟩,⟨Z518,(R u82 Z1328 82),Z2594,Z3809⟩,⟨Z660,Z1445,(R u125 Z2943 125),Z3935⟩,⟨Z960,(R (R Z1653 u80 80) u95 95),(R u63 Z3236 63),Z4018⟩⟩,⟨⟨⟨Z262,(R Z4158 u120 120),Z262,Z262⟩,Z1185,Z2231,Z3593⟩,⟨Z545,Z1366,Z2647,Z3863⟩,⟨Z747,(R u125 Z1493 125),Z3004,Z3956⟩,⟨(R u82 Z998 82),(R Z1769 u39 39),Z3319,Z4040⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4068,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1063,(R u104 (R u103 Z1985 103) 104),Z3437⟩,⟨(R Z377 u40 40),(R (R Z1234 u72 72) u120 120),Z2311,Z3665⟩,⟨(R Z616 u80 80),Z1404,Z2745,(R Z3899 u72 72)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1538,(R (R Z3120 u123 123) u128 128),Z3980⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4099,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1108 82),(R u106 (R u98 Z2145 98) 106),Z3496⟩,⟨(R u65 Z452 65),Z1286,(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3773⟩,⟨Z645,Z1429,(R u63 Z2811 63),Z3919⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u63 Z1572 63),Z3191,Z4006⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4132,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1155,Z2192,Z3559⟩,⟨Z522,Z1341,Z2615,Z3828⟩,⟨Z695,Z1455,(R u125 Z2955 125),Z3939⟩,⟨Z964,(R (R (R Z1657 u80 80) u95 95) u128 128),(R u63 Z3244 63),Z4024⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u72 72) u102 102),(R (R Z4162 u57 57) u120 120),(R (R (R Z296 u66 66) u72 72) u102 102),(R (R (R Z296 u66 66) u72 72) u102 102)⟩,Z1189,(R u112 (R u106 Z2250 106) 112),Z3613⟩,⟨Z551,Z1375,Z2664,Z3874⟩,⟨Z761,Z1502,(R u63 Z3025 63),Z3960⟩,⟨(R u82 Z1009 82),Z1792,Z3325,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4074,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1072,(R (R (R u103 Z2010 103) u111 111) u119 119),Z3458⟩,⟨(R u1 Z420 1),(R Z1259 u57 57),Z2337,Z3718⟩,⟨Z622,Z1411,Z2755,(R Z3903 u72 72)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1548,(R u127 (R u125 Z3151 125) 127),Z3984⟩⟩,⟨⟨⟨Z148,Z4118,Z148,Z148⟩,(R u82 Z1119 82),(R u106 (R u98 Z2154 98) 106),Z3506⟩,⟨(R (R Z484 u2 2) u42 42),(R u18 Z1297 18),Z2525,Z3789⟩,⟨Z650,Z1436,(R u63 Z2824 63),Z3923⟩,⟨Z934,Z1618,(R Z3198 u61 61),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4147 u57 57),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1167,Z2211,Z3574⟩,⟨Z530,Z1350,Z2623,Z3842⟩,⟨(R Z720 u80 80),(R Z1471 u61 61),Z2978,Z3943⟩,⟨Z970,(R u34 (R u1 Z1669 1) 34),(R u63 Z3265 63),(R Z4030 u120 120)⟩⟩,⟨⟨⟨Z306,(R Z4166 u57 57),Z306,Z306⟩,Z1196,Z2259,Z3617⟩,⟨Z557,(R (R Z1390 u95 95) u123 123),(R (R (R Z2696 u100 100) u114 114) u120 120),Z3879⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),Z1507,Z3071,Z3964⟩,⟨Z1025,Z1852,Z3333,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4059,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1038,(R u103 Z1893 103),Z3385⟩,⟨Z340,Z1201,Z2276,Z3633⟩,⟨Z565,Z1397,Z2710,Z3884⟩,⟨Z782,Z1516,Z3093,Z3971⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4081,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1081 18),(R u106 Z2094 106),Z3465⟩,⟨(R u65 Z437 65),Z1267,(R u112 (R u106 Z2367 106) 112),Z3735⟩,⟨Z630,Z1418,Z2767,(R Z3912 u72 72)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u63 Z1560 63),(R u127 (R u125 Z3162 125) 127),Z3989⟩⟩,⟨⟨⟨Z194,Z4123,Z194,Z194⟩,Z1133,(R u106 Z2166 106),Z3538⟩,⟨Z512,(R u82 Z1319 82),(R u34 (R u18 Z2557 18) 34),Z3805⟩,⟨Z657,Z1441,Z2881,Z3930⟩,⟨Z948,Z1631,(R u63 Z3233 63),Z4015⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4155 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3582⟩,⟨Z542,Z1361,(R Z2643 u119 119),Z3860⟩,⟨Z725,(R u125 Z1483 125),Z2995,Z3951⟩,⟨(R u18 Z983 18),Z1754,(R u63 Z3273 63),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4063,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,(R u34 Z1911 34),Z3418⟩,⟨(R u103 Z344 103),(R (R Z1231 u72 72) u120 120),(R Z2299 u61 61),Z3653⟩,⟨(R Z612 u80 80),Z1401,(R Z2726 u61 61),(R Z3896 u72 72)⟩,⟨Z789,Z1528,Z3117,(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4093,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z1094 18),Z2103,Z3491⟩,⟨(R u65 Z447 65),Z1282,(R u63 Z2398 63),Z3763⟩,⟨Z634,Z1425,(R (R (R Z2802 u102 102) u114 114) u120 120),(R Z3916 u72 72)⟩,⟨(R u82 Z906 82),(R u63 Z1568 63),(R u127 (R u125 Z3166 125) 127),Z3997⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4129 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,Z1151,Z2186,Z3543⟩,⟨Z519,(R u82 Z1329 82),Z2596,Z3823⟩,⟨Z669,Z1446,(R u125 Z2945 125),(R Z3936 u120 120)⟩,⟨Z961,(R (R Z1654 u95 95) u128 128),(R u63 Z3241 63),Z4019⟩⟩,⟨⟨⟨Z263,(R Z4159 u57 57),Z263,Z263⟩,Z1186,Z2232,Z3594⟩,⟨Z546,Z1367,Z2652,Z3866⟩,⟨Z748,(R Z1494 u95 95),(R u106 Z3007 106),(R Z3957 u120 120)⟩,⟨(R u82 Z1000 82),(R u103 Z1789 103),Z3321,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4069,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1064,(R u104 (R u103 Z1988 103) 104),Z3439⟩,⟨Z406,Z1235,(R u125 Z2322 125),Z3670⟩,⟨(R Z617 u80 80),Z1406,(R u125 Z2746 125),(R Z3900 u72 72)⟩,⟨(R u18 (R u1 Z836 1) 18),Z1539,(R Z3121 u123 123),Z3981⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4101,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1113 82),(R u106 (R u98 Z2148 98) 106),Z3498⟩,⟨Z460,Z1288,Z2488,Z3774⟩,⟨Z646,Z1430,(R u63 Z2815 63),Z3920⟩,⟨Z917,(R u63 Z1573 63),Z3192,Z4007⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4141,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1156,Z2193,Z3560⟩,⟨Z524,Z1343,Z2616,Z3829⟩,⟨Z707,Z1464,(R u125 Z2956 125),Z3940⟩,⟨Z966,(R u34 (R u1 Z1663 1) 34),(R u63 Z3245 63),Z4026⟩⟩,⟨⟨⟨Z300,(R Z4163 u120 120),Z300,Z300⟩,Z1190,(R u106 Z2252 106),Z3614⟩,⟨Z554,Z1381,Z2665,Z3875⟩,⟨(R (R Z772 u80 80) u111 111),Z1503,(R u63 Z3035 63),Z3961⟩,⟨(R u82 Z1010 82),(R (R Z1796 u97 97) u100 100),Z3327,(R Z4047 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4075 u120 120),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1074,Z2064,Z3460⟩,⟨(R u1 Z421 1),(R Z1260 u57 57),Z2339,Z3719⟩,⟨Z624,Z1412,Z2756,(R Z3904 u72 72)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1549,(R u127 (R u125 Z3152 125) 127),Z3985⟩⟩,⟨⟨⟨Z158,Z4119,Z158,Z158⟩,(R u82 Z1120 82),(R u106 (R u98 Z2157 98) 106),Z3508⟩,⟨Z488,(R u18 Z1299 18),(R (R Z2537 u97 97) u114 114),Z3793⟩,⟨Z651,Z1437,Z2860,Z3924⟩,⟨Z935,Z1623,(R Z3199 u61 61),(R Z4011 u57 57)⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4149,(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3575⟩,⟨Z531,Z1351,Z2624,Z3849⟩,⟨(R Z721 u80 80),(R Z1473 u61 61),(R (R Z2989 u42 42) u57 57),Z3944⟩,⟨(R u18 Z971 18),(R u34 Z1714 34),(R u63 Z3266 63),(R Z4031 u57 57)⟩⟩,⟨⟨⟨Z308,Z4167,Z308,Z308⟩,Z1197,(R u112 (R u106 Z2261 106) 112),Z3618⟩,⟨Z558,(R (R Z1392 u95 95) u123 123),(R (R (R Z2699 u100 100) u114 114) u120 120),Z3880⟩,⟨(R (R Z776 u95 95) u111 111),Z1508,Z3073,Z3965⟩,⟨Z1026,Z1860,Z3335,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
