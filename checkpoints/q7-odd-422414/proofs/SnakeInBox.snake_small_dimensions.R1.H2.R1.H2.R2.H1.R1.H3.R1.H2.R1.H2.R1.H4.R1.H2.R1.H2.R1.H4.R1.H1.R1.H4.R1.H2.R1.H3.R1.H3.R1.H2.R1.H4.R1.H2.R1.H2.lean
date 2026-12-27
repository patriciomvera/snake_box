import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 1982694) (lf 155655) (lf 155655)) (lf 4094042157) (lf 7852433429) (lf 3359023)) (node (lf 7674638247921714299016) (lf 4094074901) (lf 139103053766869) (lf 3539307)) (node (lf 102815008792731) (lf 175925887434784) (lf 1630362445917470762) (lf 119857237147676)) (node (lf 1008894837821505688) (lf 14832738507) (lf 7852597337) (lf 119859250413626))) (node (node (lf 109962438312073) (lf 1433647) (lf 118761685926086) (lf 3375425)) (node (lf 10182981059645284720658) (lf 101167352135830) (lf 9298154428528259072156) (lf 3219847)) (node (lf 103914654638221) (lf 1876173) (lf 110016824881924623227781164) (lf 123155906297886)) (node (lf 1876149) (lf 936862535504150670) (lf 2072801) (lf 16107044931))) (node (node (lf 95118293082253) (lf 3288719377) (lf 119311441666201) (lf 3408207)) (node (lf 117659959279767) (lf 1414163272303001626) (lf 1859683) (lf 14362476560)) (node (lf 720663361889681550) (lf 14564270279) (lf 1657386792259289136) (lf 16107044899)) (node (lf 3288670217) (lf 123709085573325) (lf 3162383) (lf 1876182))) (node (node (lf 113811198713999) (lf 1466419) (lf 53332555817045) (lf 3440993)) (node (lf 6789122479188201341064) (lf 68723570860061) (lf 127008828350631) (lf 119856968712216)) (node (lf 2214830105) (lf 14698520779) (lf 133605831098546) (lf 12483739706)) (node (lf 58827831894059) (lf 8855446076609906966672) (lf 3473695) (lf 128657893703776)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 7315234829) (lf 14295916693) (lf 3522863)) (node (lf 1812111379) (lf 12148170901) (lf 139103053766813) (lf 3285391)) (node (lf 120409073885339) (lf 581699) (lf 129758144512202) (lf 128653330300956)) (node (lf 352291) (lf 14027432077) (lf 1711436585663037532) (lf 15436562490))) (node (node (lf 1663117) (lf 1360113478899384334) (lf 1777753) (lf 3506497)) (node (lf 116560313385109) (lf 1515577) (lf 53332555800609) (lf 3473789)) (node (lf 6936696433977169445004) (lf 118211393167559) (lf 139104127639757) (lf 131951999451166)) (node (lf 1324080283297005574) (lf 1712209) (lf 3187075) (lf 119860592590926))) (node (node (lf 25840603766799) (lf 7583703081) (lf 1794139) (lf 3162451)) (node (lf 84628054252200188107210772) (lf 103916399583387) (lf 128658297356515) (lf 128652524994576)) (node (lf 87971601760398) (lf 15638077641) (lf 132507057660081) (lf 11677491246)) (node (lf 15637749927) (lf 132505178595529) (lf 3277079) (lf 1982678))) (node (node (lf 113811198828687) (lf 133602945179827) (lf 68725718605909) (lf 3539297)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 127008761233574) (lf 128653061865496)) (node (lf 6509830169) (lf 15772278987) (lf 13724936101521842143284) (lf 14631223386)) (node (lf 11745468587) (lf 1522262859110170642) (lf 3195173) (lf 1884261)))) (node (node (node (lf 13745036271623) (lf 15906218155) (lf 16443482325) (lf 3391797)) (node (lf 5570224147) (lf 16443187381) (lf 123709890863261) (lf 3482023)) (node (lf 14698373275) (lf 630857) (lf 1941613) (lf 10603487262)) (node (lf 434217) (lf 8707854109071898132620) (lf 16980549869) (lf 138550948364346))) (node (node (lf 1400987) (lf 96768768688294) (lf 6510288969) (lf 3195205)) (node (lf 17044108140551) (lf 466969) (lf 1585320401054597152) (lf 83572547584016)) (node (lf 8117414155484147122316) (lf 117661570236615) (lf 9298240007368016167116) (lf 1490979)) (node (lf 127005875364007) (lf 62128917192783) (lf 3293443) (lf 15436726350))) (node (node (lf 43433863536647) (lf 132503030849709) (lf 1558295504352788506) (lf 3359067)) (node (lf 119307280507029) (lf 103366643761306) (lf 893029) (lf 85772107743256)) (node (lf 2214846493) (lf 8560262142083443769480) (lf 1085497268139327664) (lf 123156980039726)) (node (lf 12416524425) (lf 132505178595473) (lf 3522841) (lf 15369715802))) (node (node (lf 114908697059465) (lf 133053122248883) (lf 68725987057741) (lf 3309923)) (node (lf 50029859676187) (lf 139100906021021) (lf 13282160193960214593576) (lf 86871887822876)) (node (lf 123705863954589) (lf 5436448843) (lf 1103514964915290292) (lf 1884342)) (node (lf 12550791339) (lf 133605361377491) (lf 3326245) (lf 16107044965)))) (node (node (node (lf 110511187435657) (lf 12684992653) (lf 119311441748167) (lf 3473723)) (node (lf 1220629) (lf 101717107957911) (lf 9298167940976811344076) (lf 3252619)) (node (lf 85837127663781805736280076) (lf 1679561) (lf 68727060930637) (lf 10603749406)) (node (lf 1482921) (lf 1504246261309030414) (lf 16980353213) (lf 15033172035))) (node (node (lf 10537279629) (lf 1450033) (lf 123709622509781) (lf 3211591)) (node (lf 118209782161559) (lf 101716906541208) (lf 15101272273) (lf 12214992912)) (node (lf 1288047087694594062) (lf 4899528713) (lf 1974385) (lf 14630469667)) (node (lf 1384489) (lf 53331750395921) (lf 3514795) (lf 138552290541646))) (node (node (lf 11745239183) (lf 132503030833297) (lf 120960977617050) (lf 3539291)) (node (lf 119307280490633) (lf 4094124077) (lf 1941733) (lf 102264782405656)) (node (lf 2214846481) (lf 120410416455883) (lf 133605898215603) (lf 128654538260526)) (node (lf 1400875) (lf 132505178546321) (lf 3522845) (lf 16242131034))) (node (node (lf 114910844559497) (lf 4094074931) (lf 123709890978005) (lf 3359083)) (node (lf 50031738740763) (lf 1135011022027194524) (lf 8855486620552901755048) (lf 102265050841116)) (node (lf 88521223381137) (lf 5436448781) (lf 958521) (lf 16912924796)) (node (lf 1417261) (lf 5973385299) (lf 3326247) (lf 16912449637))))) (node (node (node (node (node (lf 1161964990027153414) (lf 16913318012) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 3288702989) (lf 14564368595) (lf 3408175)) (node (lf 7674638256168252850316) (lf 93091568025198314593337364) (lf 121510733455517) (lf 3244397)) (node (lf 120407194837147) (lf 175925887369248) (lf 1630362445917274154) (lf 123155772080156)) (node (lf 1008894837821472912) (lf 15906480331) (lf 7047159865) (lf 123157785346106))) (node (node (lf 1171597) (lf 26941189349391) (lf 118761685926038) (lf 3408193)) (node (lf 99516339658901) (lf 828762948696850582) (lf 9298167940976408625308) (lf 3375485)) (node (lf 121508719763613) (lf 125358554317000) (lf 139104396091627) (lf 15369224222)) (node (lf 125356406571176) (lf 114363102478478) (lf 1974497) (lf 1982531))) (node (node (lf 112710479126669) (lf 7583703087) (lf 123709622493337) (lf 3457359)) (node (lf 1253401) (lf 1414163272302936090) (lf 13060772240729089523746) (lf 119856431841296)) (node (lf 720663361889681550) (lf 15638012103) (lf 16175177961) (lf 1982499)) (node (lf 11879653543) (lf 132505178595533) (lf 3277077) (lf 1884374))) (node (node (lf 11745353871) (lf 32439150206995) (lf 53332555817037) (lf 3473761)) (node (lf 7969714099905612644488) (lf 8389107765) (lf 127558852821190) (lf 123155503644696)) (node (lf 2214830097) (lf 15772262603) (lf 2007157) (lf 1491011)) (node (lf 10994520702001000833058) (lf 8855446076609906933904) (lf 3490079) (lf 131956428636256)))) (node (node (node (node (lf 4764852231) (lf 16242311280) (lf 4764852231) (lf 4764852231)) (lf 11879686315) (lf 14832836821) (lf 3211569)) (node (lf 5570207763) (lf 16443154611) (lf 139103322218709) (lf 3375473)) (node (lf 12550660251) (lf 614467) (lf 129758144512170) (lf 131951865233436)) (node (lf 417827) (lf 15906611405) (lf 1711436585663037500) (lf 128655343566906))) (node (node (lf 1269903) (lf 1360112928808026126) (lf 6510288981) (lf 3522881)) (node (lf 116560313417877) (lf 3825639449) (lf 1585320401323098192) (lf 3506557)) (node (lf 8117288054694580748428) (lf 127007486189767) (lf 139104127639725) (lf 16241639454)) (node (lf 100617059377319) (lf 53331750412365) (lf 3195139) (lf 123159127523406))) (node (node (lf 43432789811215) (lf 7583703057) (lf 1558296054712647754) (lf 3277139)) (node (lf 84628054252200188107210760) (lf 846779546229620890) (lf 133056612303075) (lf 131951059927056)) (node (lf 87421510402190) (lf 14027399305) (lf 16175145137) (lf 113261375242286)) (node (lf 12416589993) (lf 114912858284177) (lf 3375385) (lf 16913186940))) (node (node (lf 927837191354318991) (lf 133603213615283) (lf 68725718605853) (lf 3162467)) (node (lf 1269787) (lf 139100906021045) (lf 1908841) (lf 131951596797976)) (node (lf 6509830161) (lf 15772377291) (lf 139104664576213) (lf 15033876576)) (node (lf 12550774955) (lf 120410953392339) (lf 3227941) (lf 1884389)))) (node (node (node (lf 40133852274697) (lf 12685025453) (lf 14832803989) (lf 3473717)) (node (lf 3422773267) (lf 12685058197) (lf 139103322218653) (lf 3506545)) (node (lf 981886983952629915) (lf 696393) (lf 68727060930667) (lf 95668115193886)) (node (lf 434221) (lf 1695823) (lf 16980549821) (lf 13825065027))) (node (node (lf 1663131) (lf 96768768688270) (lf 53332287234073) (lf 3227973)) (node (lf 1252013892092182534) (lf 101717107974297) (lf 15101305049) (lf 85771570872336)) (node (lf 8117414157133615890572) (lf 126457663258823) (lf 9298240007368016167084) (lf 12482723875)) (node (lf 100067236446375) (lf 53331750412305) (lf 3326211) (lf 128656685744206))) (node (node (lf 43433863667727) (lf 97318524493969) (lf 121510733439179) (lf 3391835)) (node (lf 119307817394327) (lf 102816283967642) (lf 958565) (lf 86871619387416)) (node (lf 53328528793629) (lf 1663051) (lf 134706483716307) (lf 11677769774)) (node (lf 15637881001) (lf 123709085556881) (lf 3244315) (lf 15436824666))) (node (node (lf 114910844559503) (lf 133053390684339) (lf 53332555702301) (lf 3342691)) (node (lf 50031738724379) (lf 139100905971869) (lf 132506789404873) (lf 10469269532)) (node (lf 88521357598865) (lf 6241755211) (lf 1135041811574325428) (lf 15704965226)) (node (lf 129205167055019) (lf 119861130461395) (lf 3162407) (lf 16108003440)))) (node (node (node (lf 110512261177481) (lf 15906349229) (lf 119311441748119) (lf 3506491)) (node (lf 15944596496403) (lf 101717107859607) (lf 8265136760400524181660) (lf 3424633)) (node (lf 121506840682651) (lf 1745097) (lf 68727060930605) (lf 113260301500446)) (node (lf 1876137) (lf 1504245711217672206) (lf 139104664395965) (lf 1876035))) (node (node (lf 11611021453) (lf 3288719405) (lf 119311441764505) (lf 3342663)) (node (lf 118209782210711) (lf 1531963) (lf 15101272225) (lf 102264245534736)) (node (lf 1288047087694561294) (lf 5973352521) (lf 1657386792527921232) (lf 1876003)) (node (lf 3288670247) (lf 62128917192777) (lf 3547567) (lf 14631485530))) (node (node (lf 13892722831) (lf 132503030800529) (lf 120960977551514) (lf 3318163)) (node (lf 119309428007061) (lf 4094124061) (lf 2007269) (lf 10201096216)) (node (lf 53328528793617) (lf 129206509478091) (lf 134156727894226) (lf 131953073193006)) (node (lf 32438747504683) (lf 132506252353681) (lf 3359007) (lf 138553095848026))) (node (node (lf 114910844690577) (lf 4094107701) (lf 123709890977997) (lf 3391851)) (node (lf 50031738707987) (lf 4094107697) (lf 1080992018976014504) (lf 10469531676)) (node (lf 123705863938201) (lf 7315628109) (lf 860249) (lf 12482797626)) (node (lf 3288703019) (lf 7852433491) (lf 3244331) (lf 16913309820))))) (node (node (node (node (node (lf 1006706695) (lf 131957099724906) (lf 1006706695) (lf 1006706695)) (lf 7315267629) (lf 14832804051) (lf 3457327)) (node (lf 7674638256168252833928) (lf 12416622771) (lf 139103053766861) (lf 3309933)) (node (lf 12550643867) (lf 175925618933792) (lf 1630361895557480490) (lf 15369207836)) (node (lf 1008894837687255184) (lf 14832771277) (lf 1693417238545760312) (lf 12483076154))) (node (node (lf 1269901) (lf 1360113478899417126) (lf 118761685827734) (lf 3440961)) (node (lf 117108525703317) (lf 101167352037526) (lf 1843297) (lf 3391869)) (node (lf 121508719730837) (lf 1630279) (lf 132507057873101) (lf 15436333086)) (node (lf 1368103) (lf 114363102445710) (lf 16913400032) (lf 16912449603))) (node (node (lf 1171471) (lf 62125695688721) (lf 123709622395033) (lf 3490127)) (node (lf 48932092846101) (lf 1414162721943142426) (lf 1594329250314862626) (lf 123154966773776)) (node (lf 87971601793174) (lf 13490512009) (lf 16175177937) (lf 12215238702)) (node (lf 12416524455) (lf 114912858316945) (lf 3162391) (lf 15705227370))) (node (node (lf 13892837519) (lf 1378130076700524562) (lf 68725987057755) (lf 3490145)) (node (lf 7969822190145161576596) (lf 8389107757) (lf 127558852821158) (lf 15369175064)) (node (lf 6509830173) (lf 129207314800843) (lf 8389566549) (lf 13825917006)) (node (lf 10994736874783114616866) (lf 8855446076609772716176) (lf 3522847) (lf 16242180192)))) (node (node (node (node (lf 2617434119) (lf 138554572243056) (lf 2617434119) (lf 2617434119)) (lf 12684992683) (lf 16443449557) (lf 3162419)) (node (lf 1812127763) (lf 12685090997) (lf 123709890928797) (lf 3408241)) (node (lf 14698143899) (lf 680003) (lf 129758144315562) (lf 16241623068)) (node (lf 811043) (lf 14832738445) (lf 1711436585662906428) (lf 131953878499386))) (node (node (lf 1400975) (lf 97318524477583) (lf 53332287332377) (lf 3547567)) (node (lf 1237015) (lf 466997) (lf 1585320401323098144) (lf 3539325)) (node (lf 8117414157133615939732) (lf 127008023060679) (lf 139104396091597) (lf 138549069316126)) (node (lf 127005338443943) (lf 53331750412361) (lf 3227907) (lf 13825253454))) (node (node (lf 43433863553039) (lf 91882494582086001678942224) (lf 1558296054712647706) (lf 3293523)) (node (lf 84628054252200188107194376) (lf 103366643826858) (lf 827491) (lf 16241524752)) (node (lf 1318945) (lf 15638143177) (lf 132506789224625) (lf 14362722350)) (node (lf 11879653513) (lf 132506252353743) (lf 3424537) (lf 123159932829786))) (node (node (lf 79724190736521) (lf 133603213631667) (lf 68725987057749) (lf 3195235)) (node (lf 17044376608787) (lf 103916399599773) (lf 7584161865) (lf 16241590296)) (node (lf 88521357631641) (lf 1053962173398221003) (lf 139104664576181) (lf 1491045)) (node (lf 129205167038635) (lf 133605092925651) (lf 3260709) (lf 15704342629)))) (node (node (node (lf 9740205152083120300038) (lf 11879686285) (lf 16443416725) (lf 3359035)) (node (lf 5570256915) (lf 16443220149) (lf 139103053717661) (lf 3539313)) (node (lf 1286173) (lf 696397) (lf 62129722712109) (lf 12215107614)) (node (lf 10773348927599370633250) (lf 1504246261309063238) (lf 16980484317) (lf 1753155))) (node (node (lf 1663147) (lf 96768768655502) (lf 6510288921) (lf 3293509)) (node (lf 100615985504407) (lf 101717107875993) (lf 15101305041) (lf 86871082516496)) (node (lf 1302559) (lf 126458200129735) (lf 9298226494919463764140) (lf 13825064995)) (node (lf 126455515512999) (lf 62127843434513) (lf 3350935) (lf 131955220676686))) (node (node (lf 9961593105863934074886) (lf 132503030849705) (lf 121510733373595) (lf 3473755)) (node (lf 119307280507017) (lf 1548349) (lf 1876195) (lf 95667712540696)) (node (lf 2214846489) (lf 58829979639883) (lf 134706483716275) (lf 15369355310)) (node (lf 15637749897) (lf 132505178579089) (lf 3375389) (lf 128657491050586))) (node (node (lf 97316510998665) (lf 1482805) (lf 68725987057693) (lf 3309929)) (node (lf 32437673615379) (lf 139100905906333) (lf 132506789404841) (lf 95667980976156)) (node (lf 123705863954585) (lf 6241787981) (lf 958569) (lf 16107618416)) (node (lf 15772016811) (lf 133055538430163) (lf 3211559) (lf 1982565)))) (node (node (node (lf 110512261243017) (lf 15906218125) (lf 119311441649815) (lf 3522875)) (node (lf 29139004497941) (lf 100617327796375) (lf 9298167940976811344028) (lf 3449251)) (node (lf 103914386186389) (lf 1876169) (lf 110016382146554406048989228) (lf 14362591262)) (node (lf 1482925) (lf 113813078204559) (lf 1139544861982818492) (lf 1884227))) (node (node (lf 13758505101) (lf 3288719401) (lf 123709622509769) (lf 3293515)) (node (lf 100066162573463) (lf 33539064422427) (lf 15101206689) (lf 9664225296)) (node (lf 1288046537603203086) (lf 5436416009) (lf 1657386792527921200) (lf 1884195)) (node (lf 3825541159) (lf 53331750363153) (lf 3383707) (lf 15034138720))) (node (node (lf 96217938927759) (lf 1080961229026328744) (lf 120410617757850) (lf 3375457)) (node (lf 119309428072601) (lf 8389107771) (lf 128108608643271) (lf 113259898847256)) (node (lf 6509830175) (lf 13893214411) (lf 134156727894194) (lf 16241770542)) (node (lf 58827026571307) (lf 8265082710607389065360) (lf 3408159) (lf 15369764960))) (node (node (lf 6493974569610265067656) (lf 3825639445) (lf 139103322218715) (lf 3457387)) (node (lf 10404224882845128286226) (lf 3825606689) (lf 1925227) (lf 113260167282716)) (node (lf 123705863938193) (lf 7315496973) (lf 860217) (lf 113262180548666)) (node (lf 4094009387) (lf 5973385237) (lf 3309867) (lf 15705358442))))) (node (node (node (node (node (lf 1543626759) (lf 16242262122) (lf 1543626759) (lf 1543626759)) (lf 7315365933) (lf 16443416787) (lf 3506479)) (node (lf 1543675923) (lf 12685058227) (lf 121510733389981) (lf 3342701)) (node (lf 14698127515) (lf 1441184869865881632) (lf 130307900137643) (lf 15436316700)) (node (lf 319523) (lf 15906513101) (lf 2072701) (lf 15369453626))) (node (node (lf 1400973) (lf 1360113478899417102) (lf 118211594469526) (lf 3473729)) (node (lf 117110136348821) (lf 100617260679318) (lf 53332555800657) (lf 3416479)) (node (lf 121508719730829) (lf 1468213065706651654) (lf 132507057873069) (lf 128653464518686)) (node (lf 25841275035655) (lf 113813011087502) (lf 3162371) (lf 14362984526))) (node (node (lf 43431850270727) (lf 7583703085) (lf 1008925627771322520) (lf 3539279)) (node (lf 84626873552489231146975240) (lf 103916399648923) (lf 133606435250403) (lf 15436218384)) (node (lf 87971601793166) (lf 14564335817) (lf 16175177905) (lf 102266258800686)) (node (lf 11342766217) (lf 123709085573321) (lf 3211543) (lf 16107880560))) (node (node (lf 13892968591) (lf 102816619602099) (lf 53332555816989) (lf 3514795)) (node (lf 7969822190145161576584) (lf 8389107741) (lf 127558852591782) (lf 15436283928)) (node (lf 2214797329) (lf 14698537163) (lf 8389566517) (lf 1753270)) (node (lf 102816082665643) (lf 1728595) (lf 3178789) (lf 138553498501216)))) (node (node (node (node (lf 4764917767) (lf 16913416316) (lf 4764917767) (lf 4764917767)) (lf 11611234445) (lf 14564368533) (lf 3309875)) (node (lf 3422740499) (lf 12416622741) (lf 139103322218701) (lf 3457393)) (node (lf 120409073901723) (lf 811075) (lf 129207784521898) (lf 138548935098396)) (node (lf 434211) (lf 15906480269) (lf 1711436585126035516) (lf 16241868858))) (node (node (lf 1663119) (lf 792729753094504590) (lf 5973385241) (lf 3178821)) (node (lf 17044108140563) (lf 466985) (lf 1585320401323032608) (lf 3383707)) (node (lf 8117414157133615939724) (lf 127008023109831) (lf 132507057627309) (lf 11677319203)) (node (lf 127005875314855) (lf 62127843434569) (lf 3260675) (lf 15369617486))) (node (node (lf 43432789794823) (lf 97318524526737) (lf 1558296054712582170) (lf 3342675)) (node (lf 101715094462613) (lf 103366643826842) (lf 860261) (lf 138548129792016)) (node (lf 18144022470673) (lf 15638012041) (lf 16174948529) (lf 119858445107246)) (node (lf 15637815465) (lf 123709085573265) (lf 3490073) (lf 14630559834))) (node (node (lf 97316511015049) (lf 102266796671155) (lf 53332555767837) (lf 3228003)) (node (lf 32437673631771) (lf 139100906021037) (lf 7584161833) (lf 138548666662936)) (node (lf 88521357631633) (lf 1679437) (lf 134706483601589) (lf 1876150)) (node (lf 15772000427) (lf 133605361361107) (lf 3309861) (lf 15705350250)))) (node (node (node (lf 92919001391241) (lf 15906250925) (lf 9003002018649834406036) (lf 3391803)) (node (lf 5570453523) (lf 16443154581) (lf 139103053652125) (lf 3178869)) (node (lf 85837127663781805736280084) (lf 11953940565911115726914) (lf 68726792478765) (lf 102265185058846)) (node (lf 1417385) (lf 1504246261309063182) (lf 16980484285) (lf 14630469699))) (node (node (lf 909820593553129612) (lf 96218677297294) (lf 5973286937) (lf 3342661)) (node (lf 118208171548823) (lf 101717040857256) (lf 15101304993) (lf 95667175669776)) (node (lf 1288047087694594070) (lf 1646665) (lf 9298240007367613317292) (lf 1753123)) (node (lf 126456052383911) (lf 62128917192781) (lf 3482023) (lf 16242032718))) (node (node (lf 10671497359) (lf 132503030849681) (lf 120960977617098) (lf 3490139)) (node (lf 119309428007063) (lf 4094124085) (lf 1908965) (lf 12215058456)) (node (lf 53328528793625) (lf 12175256455500821782594) (lf 134706483585203) (lf 15436464174)) (node (lf 8560118009301034123400) (lf 123709085524113) (lf 3391773) (lf 131956025983066))) (node (node (lf 114908697043081) (lf 3825639475) (lf 68725718491165) (lf 3342697)) (node (lf 50029859659795) (lf 1135011022429913260) (lf 128108608430249) (lf 12215091228)) (node (lf 123705863954577) (lf 7315529805) (lf 958553) (lf 1982646)) (node (lf 15772115115) (lf 1744981) (lf 3309863) (lf 1982693)))) (node (node (node (lf 109962438246537) (lf 8707709976289488486540) (lf 118211661586583) (lf 3350935)) (node (lf 46731190542357) (lf 101167352135846) (lf 9298167940976811278492) (lf 3187075)) (node (lf 121508719730843) (lf 1745101) (lf 110016824868412175078228012) (lf 119857371365406)) (node (lf 1876141) (lf 114363102478534) (lf 2072817) (lf 15704342595))) (node (node (lf 13758603405) (lf 62125695688745) (lf 123709622509721) (lf 3359055)) (node (lf 117658348617879) (lf 1414163272303001642) (lf 1013430876934635680) (lf 113259361976336)) (node (lf 88521357582479) (lf 14027399367) (lf 1657386792527724592) (lf 15704342563)) (node (lf 3825606697) (lf 62128917192721) (lf 3178761) (lf 1753189))) (node (node (lf 113810124972175) (lf 1080961228892078224) (lf 1810525) (lf 3408225)) (node (lf 119309428007049) (lf 68723570860085) (lf 128108608413863) (lf 14362542104)) (node (lf 18143888220177) (lf 129207314784459) (lf 134156727763122) (lf 138550143057966)) (node (lf 58827831877675) (lf 8855378520966094717072) (lf 3440927) (lf 15436873824))) (node (node (lf 7674566190327676371080) (lf 7852204085) (lf 123709890977949) (lf 3506539)) (node (lf 10671595675) (lf 175925887434800) (lf 1630362445917470794) (lf 14362574876)) (node (lf 123705863905425) (lf 14027432139) (lf 729145) (lf 14362820666)) (node (lf 7315234859) (lf 6241820693) (lf 3326251) (lf 16108011632))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d42408c3f10841 0x147a409c6c5048a 0x90c35b451f89a2 0xec41ca48158496) (w 0xa842ab8422902f 0x206e1a383229033 0x20761d3833f0745 0x188440fc6af0bb5)) (q (w 0x1b9a411c1371043 0x1abc3104825886a 0x20a64108302904f 0x20943ef482b826e) (w 0x1f8c21a86ea904b 0x20be07c8136905b 0x18aa418c02d0745 0x20d618288338b76))) (q (q (w 0x178c18285b90c51 0x1a6e34e869a906f 0x138a41cc0f90f05 0x1104191483b898e) (w 0x20fe3578600907b 0x1972420c15d0961 0x211609d8843903e 0x1b1a423c6af0c29)) (q (w 0x1ad2424c7ff077e 0x17ba425c729077e 0x21360ca86350cb6 0xcbc3b8484f862e) (w 0x214e0e282a090a3 0x115a42ac8270c01 0x131c3e1485786ca 0x216e15482a090b3)))) (q (q (q (w 0x206a42ec1c909f5 0x21861d2885f86fe 0x1a2a431c35d0645 0xbc1d248658d5e) (w 0xf141e5832290cf 0xe9c40e833490d3 0x17962dd85e490d7 0xb42436c1f3046d)) (q (w 0x9b4150486f83b2 0x21ce41f868a90e3 0x1c2a43ac2430609 0x178243bc7d708ce) (w 0x1c2a43cc6050d22 0xb6c380487b85b6 0x3e409c487d8602 0xe9a440c15d10ff))) (q (q (w 0x6bc3ba486190c2 0x74c14f48838ffe 0x89a442c1af09ce 0x564362488783c2) (w 0x160c2a0488982ba 0x197434583050962 0xf3c1d245838c42 0x22360bb81489117)) (q (w 0x223e3ec84c70fa5 0x9942f3869f0c19 0x2ec0a5460d832a 0x108c206855a9123) (w 0xb7417f489387da 0x225e1488572912b 0xb7e2b382df0b15 0x8fe11f84ef0a79))))) (q (q (q (q (w 0x226619f83470849 0x9ba44dc8790271 0x211c310489d850a 0xb7418082bf113f) (w 0x181411448a182ba 0x228e09d85e10b6e 0x139242fc40310bd 0x208409d48a58362)) (q (w 0x176c09d48a78606 0x1a9c32f45db8b7a 0x2dc0a448a98d4a 0x22b605b81449157) (w 0x1d9a457c7130e9a 0x22ce05a88b1816e 0x1a40a348b5828a 0x22e60318744916f))) (q (q (w 0x199245dc0630ebd 0x22fe31488bd8cce 0x230e18188c1895e 0x8a2321c6910c85) (w 0x180631085bd0c02 0x18fc1cc48c58606 0x232632e88c78b7a 0x181c322c6670c89)) (q (w 0x233611483991197 0x188a467c843095d 0xc0a468c6a50d4e 0x234e33285b90c52) (w 0x197446ac6af0ca1 0x23662dc861a91af 0x177446dc6a70c2d 0x236646c865691bb)))) (q (q (q (w 0x237e08281070f01 0x17b2470c8d50d45 0x2840ca85c30d12 0x170e197839e8143) (w 0x122e247848b0645 0x1214471c35908b5 0x20f621d883c91cb 0xc8a302c5b70c09)) (q (w 0x98416048e78782 0x15042dd869491d3 0x16ec304462b8c56 0x23ae0f482328c13) (w 0xc8a476c1b1054d 0x1a9c35248ef890a 0x16e62dc85e291e3 0x51a2f1c0690295))) (q (q (w 0x16843bc48f380ca 0x23de3e081a291eb 0x68a47cc62f062d 0x10fc3b348fb8ff6) (w 0x6542da85f091fb 0xc5c13e884c8b6b 0x21361b3845a8be3 0x157247fc063028d)) (q (w 0x240e26a890189b6 0x241616780310599 0x51c483c02d05a5 0x20fc32e49098216) (w 0x194031874a9217 0x243e0f98230921b 0x42c488c0630295 0x231e46386209227)))))) (q (q (q (q (q (w 0x142a48ac1f30a19 0x6c411a4917898e 0x246e357863e9233 0x1a9c329491d8cba) (w 0x24862638560923f 0x1782491c32f0749 0xbc1cf49258c86 0xd9c22b4927874a)) (q (w 0x24ae0d884e69253 0xd4496c1b1046d 0xe941d18335125f 0xb6c387433580ce) (w 0xb6c383493185ba 0x1e3a49ac7891267 0x1d7a49bc70d05b6 0x4ea49cc6f505ce))) (q (q (w 0xa24055493b906e 0x135426d855a8513 0x24fe0f88232927b 0x3bc383494180ce) (w 0xf924a1c7890e4a 0xe941d3834706fe 0x251e2db868e928b 0x1c0c3f3846b0f99)) (q (w 0x83410d850c9293 0x13641c385369297 0xc6c18f83e4929b 0x25463578678929f) (w 0x254e17081e10585 0xc124aac2410609 0x21cc29e49578c02 0x9c016807c92b3)))) (q (q (q (w 0x2dc0b6814492b7 0x19e6413867892bb 0x209e0cb819d056d 0x1a8a4afc8d10601) (w 0x136429a496192a2 0xa1414682ce92c7 0xc0444f82c092cb 0x25a634f85a692cf)) (q (w 0x25ae0ca80030bce 0x784115496d83ba 0x89c42a830292df 0x16a42d3800292e3) (w 0x16a6478868c8b4f 0x185c4b9c6a70c05 0x25d644f83008c2f 0xb4a44fc89f0585))) (q (q (w 0xf241914977806a 0x16ee2dd861c92f3 0x143a30ec8470d45 0x143a4bdc0310066) (w 0x18fa4bec02d005e 0x16dc313463f90ca 0x21960f982328b6f 0xc142dbc5b70d1d)) (q (w 0x23ba4bfc53f0d1f 0x260622b88ef8902 0x19f24c1c959044d 0x261e30c89858d22) (w 0x262610682130465 0x8da4c5c1c30465 0x784281498d8062 0x140c4c382c2931f))))) (q (q (q (q (w 0x2646353867a930f 0x19ea439c873044d 0x1a7c324467b92e6 0x90436546498c5e) (w 0x88412189738eb6 0x25ce40a89729327 0xc8a4cac5130b1d 0x109c21183290872)) (q (w 0x108c1a08332932f 0xca42124999884e 0x11724cec43d1337 0x144c29f499f87e2) (w 0x25664ac82289343 0xe9a429c8530369 0x11ec19149a3865e 0x269e2058322934b))) (q (q (w 0x26a61c288990846 0x97a4d5c329073d 0x217c21249ad833a 0x10e421e832290bf) (w 0x26c613082a6935f 0xc8a4d9c1970571 0x11e44d249b5880a 0x26e60fa8236936f)) (q (w 0x14fa473c3c711cd 0x7140da49bb90e6 0x26fe42982a6937b 0x16f62de86a30b1d) (w 0xc5c00189690c5d 0x27c04d80130022 0x4e0af80c90196 0x26e2cd82950ae5)))) (q (q (q (w 0xa9a04fc057028d 0x9b4169415f84da 0x15c0bb81468b37 0x132626a84c88c5f) (w 0x12b24b4c3410661 0xc7c24f48d391a6 0xefc258449d893a 0x270601983a6893f)) (q (w 0x108a4e1c6670d25 0x10442ad49c587e2 0x27261f78459138f 0x108a4e5c365073d) (w 0x25ca4e6c4270682 0x213a4e7c2390466 0xabc200837d0412 0x4642c6858f055a))) (q (q (w 0x17543518301022e 0x210c25642098c42 0x117c200c13706fb 0xfc44cf845701d6) (w 0x11741c084588bab 0x274e136856093a3 0x139a4eac6a70bb9 0xb0a4ebc349067e)) (q (w 0xcc22b49d991ba 0xc024eec45913b7 0x155c2b849df85ce 0xe2c29a45578516) (w 0x15c62de86508a6b 0x107420b45bd8896 0x24742554651883e 0x13fa4f0c3b1072e))))))) (q (q (q (q (q (q (w 0xd1401049e38a26 0x194e4ea865293cb 0x275607c844f105e 0x110e22284430645) (w 0x11161aa80f1089d 0x42422e803505a1 0x19f4348865493cf 0x1a46282844b0cfb)) (q (w 0xa5416649e986aa 0x210c25849eb8516 0x4da4f6c1391087 0xcbc21349ef81de) (w 0x27ce232844e93e3 0xbe24c5c98b046d 0xac1d149f58b42 0x235c25649f78066))) (q (q (w 0x1d1a4fdc44d13f3 0x14a428449fd84da 0x28060b9814893ff 0x14f2332c9c30cc9) (w 0x9b42ae49c38492 0x270e27789c29407 0x15bc0d1852709f5 0x15c0b98140940b)) (q (w 0x12c448e83948283 0x28260b586b6940f 0x1bd2421c843026d 0x166a505c71301fe) (w 0x13d42724a0d83ee 0xeb42584a0f835e 0x284e0e181b49423 0xc5a50ac15d0e25)))) (q (q (q (w 0x2e436a46378c6e 0x2866468858e942f 0x12b4334883313bd 0x287617082c09437) (w 0x287e29d86650955 0x9ba510c63f0a75 0x14dc0d18a23941e 0x2896263821103ee)) (q (w 0x13d427281af0e89 0x205c3ad85270346 0x162435286a70c82 0x1a96288875508ca) (w 0x2814272829d0365 0x168c29b4a05898e 0x1a943a88a05032e 0x1d2c512850f06a6))) (q (q (w 0x10842118325065e 0x15bc2b18755063e 0x15ac3af8561081a 0x1d343ab84c70ab6) (w 0x276c4e446a58e9e 0x131c2ad84110d4a 0xccc21046a58eae 0x276e0da829e9393)) (q (w 0x281614f81990369 0x156c2b0828b0ae5 0x1d5c513c4c7144b 0x1d5435283230a52) (w 0x28a646b84ae8d4b 0x116a515c17f0da9 0xe2c516c50f0062 0x28be1f783230706))))) (q (q (q (q (w 0x1392518c02d0291 0x18cc18b4a33835e 0xc8c29485a48c67 0x138a51ac4a50eaa) (w 0xfb43a64a378662 0x28d63528a351473 0x2176271885d09d1 0x162a51dc4eb0a75)) (q (w 0x1a8c1808a3d8af2 0xb0c30a86af0c42 0x52c38982dd01f2 0x7dc018814d0e8e) (w 0x1d7c25f81d9005a 0x14a41c583870a1e 0x106420f83230706 0x1a94288875507da))) (q (q (w 0x28d43a8874d098e 0x1d5c3aa84c710ba 0x1854517874e8c2b 0x1d5c26386a50eaa) (w 0x149451c83228c2b 0x185635287550c2a 0x115a352c0f90589 0x13e2357c35f08f6)) (q (w 0x5f435b44f98392 0x28d607c844e945f 0x108421380b9088d 0x18d631a8316947f) (w 0x290615881610601 0x5740b28a0b115d 0x167c3af4a0b829a 0x291648e84ae9487)))) (q (q (q (w 0x29260258a47872e 0xc5a525c3b302b6 0x232425846498c92 0x195e33386569193) (w 0x1bd2526c11108b9 0x29420b4a4f93be 0x294621c89c8882f 0x142c529c0350a11)) (q (w 0x1d141588a1694ab 0x29661d4854094af 0x1d3452dc32f0841 0x245c2638a5294bb) (w 0x297e30a875714a7 0xe62530c04b0271 0x71c0104a63864a 0x225e26d889694cb))) (q (q (w 0x13ea2b9c4db0ae5 0x136429b44fb89ae 0x14c626c85308a6f 0x155a299c4d90a65) (w 0x104404d455789b6 0x7960c481e48137 0x15a2267c4cf09e1 0xc2419344f189a6)) (q (w 0xd5e1858356864f 0x1482132c18b04c9 0x134428e452189a2 0xfa618683e88a3b) (w 0x6a20f1c18903c5 0x63426241a9830e 0x130e0c684c2898b 0x18322b4c0631371)))))) (q (q (q (q (q (w 0x6244b6460d8316 0x16c62d8800292db 0xa2d9c5b30005 0x16b400145ab8b56) (w 0xe2d780028b5b 0x6522d7c5e70329 0x17ac0ca45e78bd2 0x17ae2f681948bd3)) (q (w 0xa0a0cac5ef0329 0x184c14145ed8c22 0xc5e31883168507 0x17b22ebc6a70bad) (w 0x1a742e645ed8d4e 0x173e33385ce8b9b 0x17622e8c62d0ba1 0x1a7c33545d98c5a))) (q (q (w 0x170634f85c08bdf 0x17ca2e2c69f0b89 0x1a8433645f38d3e 0x16ae35085aa8c23) (w 0xc5a2f3c6a10bcd 0x1a6433743178d42 0x16b634c85ac8c27 0x18ca2f4c6990bd1)) (q (w 0x1a24001462d8d32 0x17ae34485ea8007 0x1932318c65b0c79 0x196c2d846338cb6) (w 0x18d632d86348b63 0x17fa2fcc61f0bf1 0x187c2d945ff8c3e 0x131618784c48b67)))) (q (q (q (w 0x1312261c30f0985 0x133426144c5899a 0x132e26a84ca8987 0x26a2abc4070aad) (w 0x3cc50e409b89b6 0x18f605d87448c3f 0x162a326c2991139 0xc0232dc2c10c3a)) (q (w 0xac4182466785b6 0xc0c2db853e8cd7 0x9942d8860e8cdb 0x1a2620289c68cdf) (w 0x101e2ae84070ac1 0xe6c34cc9250271 0x1a7e32984508d3b 0xd542c7896113c5))) (q (q (w 0x1a243a789390982 0x144c22f8479091a 0x5f452746a18ebe 0x1b5425f86b702aa) (w 0x2e41d483b50e26 0x19143a283950176 0x278c340867f1066 0x16843af85a30eb6)) (q (w 0x196a353ca570eb2 0x1d1c38980f905ba 0x158c3a289d30176 0x1304203855b04c2) (w 0x108421183250d4e 0x27743a783550e9a 0x1d2c350875f0a26 0xc8c2d085a30eb6))))) (q (q (q (q (w 0x196e52f87590eaa 0x196c350c4390e99 0x196e3aa83231472 0x2972353c2e50b69) (w 0x24e418146a18d42 0x28e4350489d902a 0x1d5419187570cb6 0x163c470844e8cb7)) (q (w 0x1a86170846b01e6 0x18f6417863d0e25 0x213a4dcc3ed14b5 0xc024e3c4ef09da) (w 0x11ac2224a1d8562 0xc94260885c9473 0x246c4a8839509fe 0xf4c40a853f0d16))) (q (q (w 0x130427f4a4f8752 0x1a8c52eca2512a2 0x24e42de858f07ce 0xc7c3aa845f0922) (w 0x15c42224a678b0e 0x161c37a893908d6 0xac41da897e8ae3 0x5f436a86b7102a)) (q (w 0xc0a4bfc14d02f6 0x1ab40bb8833102a 0x15c4235858f0e26 0x5344bf86f51272) (w 0x144c5278a67097e 0x1d541aa85a30eb6 0x297c3ac865b0eae 0xcbc49345718b0e)))) (q (q (q (w 0x1d2c1e0874d12ff 0x15c632d87570ae2 0x2a2527c4c10ac1 0x4ac533c12f0526) (w 0x13142d9867294d3 0x29b62d4858a94d7 0x1b54158816113bd 0x1ab4419874d087e)) (q (w 0x29be23582e70b1e 0xd4c1aa85c30e95 0x1d142b18a0294e3 0x23c44f1858b0982) (w 0xc04310862312a2 0x9b44824a738a26 0x29cc53bc2d514eb 0x2bc3374a738eb2))) (q (q (w 0x4e416082df000e 0x207c42388f1026e 0xb7418086210c46 0x1d14539874701f2) (w 0x144c397874902aa 0x1d6453882b10eb6 0xc7c01f8a688cdf 0x3fc21f84b30976)) (q (w 0xb54075812e94e3 0x29c4337871294e7 0x1bd43a6843f0daa 0x196c3ab84b914de) (w 0x1d643ad85130ae2 0xf9c2af457194be 0x15c62d185708cdf 0x12c34cc699072d)))))))) (q (q (q (q (q (q (q (w 0x12c1da869894df 0x9841f38a4e94e3 0x29e60228138949f 0x16843af4a7b903e) (w 0x98442d45718ae2 0x29f628986a090b7 0x1d1a53fc99109fd 0xc0437a82dd0212)) (q (w 0x40c3894a8193be 0x2a040b081550dea 0x2e42114a818562 0x1d1454086d5087e) (w 0x130427f86811066 0x274422b8a2506a6 0x1d6c289874d07e2 0x1d542d085a30ebe))) (q (q (w 0x11ec18f8a5f0eb2 0x15c632d85710e9e 0x1d7232dc8330601 0x29fc3204a818ae2) (w 0x144c1aa85bc94ff 0x2a16321839a9507 0x4dc543c8210601 0x2a2e10885369513)) (q (w 0x2b42124a8d8a1e 0x147431a8684951f 0x2a461f589dc8d0b 0x213a455c1751155) (w 0x162a549c51b0a32 0x144c29d4a9591e2 0xd4c075845a952f 0x2a6e1f384229533)))) (q (q (q (w 0x1132315c62b0609 0x1b5254ec0f108d6 0x5340bd88150cd6 0x11a431a466b82fa) (w 0xc9c18983e888d3 0x2542d9863b0c9e 0x205c225844f0016 0x13fc0ff8520953f)) (q (w 0x1d540d141ff8a0a 0x2a8e0b288d29543 0x112a324c64907d1 0x2a9e1f38aa586aa) (w 0x205c554c00b064d 0x1b52555c3b1072e 0x1c4c0b48423016e 0x18ea556c4ad02ba))) (q (q (w 0x108a557c00b0b66 0x125c1914ab1816e 0x282c2574ab3892a 0x15ec5108aaa956b) (w 0x144430a875906aa 0xab40ca4a218862 0x2ae64198646956f 0x105e2b583ed082d)) (q (w 0x2c31d80950b65 0x205c225844f1577 0x13b41aa89e11556 0x144430a8a1f0eb2) (w 0x2af61d8872f0e92 0x19c455584c514fd 0x29fe18b86350c72 0xe5c1ca86391551))))) (q (q (q (q (w 0x2aae21884a7062e 0x1b5255fc1690601 0x20542c14a0b9416 0x10d437a86d502f2) (w 0x53425784b108ce 0xc941f384209583 0x1082561c8170896 0x13cc2714ac587ea)) (q (w 0x5a45054ac7865a 0x131c19684e29417 0x297c1aa87589593 0x1094192832d072a) (w 0x246c3ab87450172 0xec455a84290cba 0x1b543ae874d0eb6 0x131c5634ab5886a))) (q (q (w 0x2b3605b84249597 0x108a567cacb0c29 0x1d54296832307da 0x18cc3384ad18172) (w 0x13fc04a84c507d2 0x23544a889f30896 0xa82319c5890d46 0xcb42124ad38566)) (q (w 0x18cc3af8ad115ab 0x1444567875906aa 0x2b4605c87570eba 0x2aa61cb8aa90729) (w 0xc0428282dd03c5 0x19c44198985098a 0x196432a85170bf6 0x112c319862d0c6a)))) (q (q (q (w 0x1d64191835506de 0x294c19683e707da 0x2e456884250846 0x15fc2bb87570e8a) (w 0x2ad42cf875f1416 0x10c421584350daa 0x1d4c3aa84290e9a 0x2aa20f1c75d0e92)) (q (w 0x112c22788171576 0x20ec3ac835513c2 0x287c19b832d09d6 0x1cbc3a48511157a) (w 0x2782319c7570762 0x294c3ac8355153e 0x1d5c48d88d50c66 0xec4255874d0cba))) (q (q (w 0x78c3ae872f0e92 0x1624296875e8c67 0x1d541fb83fb0646 0x2b3c5294a1f8a22) (w 0x2c04a8a6a953f 0xe5c227844b09fe 0x246c46a8951072a 0x29ae1aa84ab0cba)) (q (w 0xc8c351852d14b9 0xf9c32483f7143e 0x1d54227844b012a 0x14443ae87490ea6) (w 0x287e50584ac8a5b 0x1d64296891f0cbe 0x14b63ae8757153e 0x13fc33f88bd143d)))))) (q (q (q (q (q (w 0xeac2968ac70982 0x1d242888a6b075a 0x1d641aa81e30e5e 0x1d6c3a68757153e) (w 0x2aa2296c75d0c66 0x192c31c83e90626 0x2c04a80030b56 0xe541cb844f0896)) (q (w 0x12ac32e891b11aa 0x57445784468627 0x1294256814d155a 0xb544378746915f) (w 0x13042c682dd0a0a 0x23c42cf8a250ebe 0x22bc32e865f12a2 0xf9c32483f707f6))) (q (q (w 0x113c22580eb012a 0xd543a487530eaa 0x21be3ae8a9f0eb2 0x8e42138a570609) (w 0xf9c279832d0aa2 0x20cc46a844b10de 0x282c25686690cba 0xc4c1d483ad0756)) (q (w 0x2a7c3ac83550a5a 0x18cc3ad874d0eae 0x1d74397874903c6 0xc4e263850883c7) (w 0x14b61a983550eb2 0x1d243a987571556 0x2882319c46108c6 0x18e4253842915aa)))) (q (q (q (w 0x1d243a98431062e 0x1cbe3ab846108c6 0xc040218a7308a1 0xc8c211881507ce) (w 0x1b5420b84a90eaa 0x117c232875f086a 0x10a423386f50eba 0x147c1aa8ad50eb6)) (q (w 0x2b0429d8541040a 0x20cc48f86630d16 0x191c32086431236 0x11943ad872f0c66) (w 0x1a0c3ae84a70852 0x1d243a984310c5a 0x12a63ab846108c6 0x2aac320899103fd))) (q (q (w 0x14e454f875906aa 0x13143a280b90952 0x19c42bf857b0eae 0x18b431a86d50d06) (w 0x1d4c3a68431086a 0x1194231875d0e92 0x18520ffc1e308c2 0x2aa41aa87591592)) (q (w 0x13ac27683170c72 0x1d243a985110a76 0x14b455444a98eae 0x1d6c1d887570952) (w 0x1d243a983170c72 0x15ac1f6855a8953 0x18b605c84248a5b 0x18ce0f184651485))))) (q (q (q (q (w 0x246c41d868b1475 0x1d7453f8aa90eb2 0xc5c31c83b10eae 0x157218bc7490ea6) (w 0x21be134872f8ada 0x20ec29584f71542 0xc5c1aa8759098e 0x1d5c3ae8337065a)) (q (w 0x282c25843178a22 0x13b429d8693117a 0x18543ac835514fe 0x1d243a98511062e) (w 0x1d7c23084630eba 0x1d340ff81e308ca 0x18cc3ad83b10e8a 0x246c4a384a8862f))) (q (q (w 0x282c258865d0cc6 0x12a63ad83b1066e 0x295c29dc1af0549 0xbcc1808aa10552) (w 0x28fa349c2d505ea 0x16742b587538aa6 0x281c192885d0d26 0x20cc529875906aa)) (q (w 0x12a450584b10cd2 0x18cc3ad83b1062e 0x7fc3a687570e8a 0x1184233875f0dea) (w 0x78c22f846308ca 0x78e25287550eba 0x7fe0a3802f08b5 0xc5e292835f0a11)))) (q (q (q (w 0x2772254c10708b5 0x117c3ae863387e2 0x22be0f1874f0e9a 0xdce1bd837309fd) (w 0x12b21bdc32d0841 0x1d1a27fc58d1152 0xb5416e893913ce 0x12b432f88f10b1a)) (q (w 0x22a62c383f11416 0x279e18088bf0959 0x196e16e865b0cd1 0x9b43a38a0b095a) (w 0x22a42b185790abe 0x22bc3ae83f10e8a 0x22a60f1874f0e9a 0x3ac3a380350b35))) (q (q (w 0x55c09b89ef0baa 0x2b405d86d50e26 0x1bd42108427107a 0x23bc2428489065a) (w 0x12ac33485e513ba 0x1d7c2cf875b0762 0x1d143ae83f11152 0x1d3c3aa874d0eae)) (q (w 0x267a454c8af03c6 0x2e44e248af820e 0x10d436a87450eba 0x1d3c45484290e9a) (w 0x5c0eb41e383c6 0x84418c853683af 0x131c189850f0c2a 0x13a41a184e48c2b))))))) (q (q (q (q (q (q (w 0x15cc44b8a049153 0x288616d8aa2940b 0x4da51dc2950ae5 0x4141684a43919e) (w 0x23a2535c1f714bb 0x29ce22c855f01d6 0x29fe12482af1129 0x24e637a89391481)) (q (w 0x1adc37a81631139 0x227449c8a2a913b 0x20ec2898758913b 0xcfc40a87570a7e) (w 0x15c41d483d70692 0xabc12482fe9273 0x16342b385651526 0x19ac44e4a2b8b1e))) (q (q (w 0xc6c1968ac48cd7 0x59c50b8744913b 0x205452b8833060a 0xf5c44c86950d6e) (w 0x28ba35bc5711272 0x2a7409d86f50096 0xf9c05680bb0e26 0x1d141968421084a)) (q (w 0x188440f88d50eae 0x1adc25f814d0cd6 0x18cc2d1874f0eb6 0x1d742b8843d0ebe) (w 0x19ae0f187510e9a 0x10f4408832d0ead 0x28343a346b78ae2 0x18541a9803313aa)))) (q (q (q (w 0x16f453b87468c2b 0x1d641aa851313aa 0x1b5438981550c2a 0xf9c05680b90176) (w 0x1d141968421084a 0x1d6c35b874f0eae 0x15c421e875f0b46 0x78c3a8874d0eba)) (q (w 0xa7a30ac66b08be 0x168430a466b84da 0xc8a0f1c1e30ea2 0x27a30ac4870906) (w 0xe2c54546b78206 0x7923acc5090a1e 0x14fa2fdc5e90bf6 0x285e1cb89398c7e))) (q (q (w 0x28be081816f03fd 0x9ca520c1b309c9 0x295e15382a5050a 0x52c212804514c5) (w 0x29de292850894c7 0x206e20583851035 0xc0a545c2dd0601 0xd7c4ff4a9f85ba)) (q (w 0x27fe1f38ab086bf 0x39a551c1f70a19 0xc6c5404aab802e 0xbcc17a8aa09503) (w 0x2ab616e88d29543 0x163255ac3e708a1 0x22fc258495f92be 0x246c46a8ac29577))))) (q (q (q (q (w 0x12c2560c65d157b 0xe141914ac3917a 0x2b1e13682ce958b 0x276a564c3b1152d) (w 0x17bc2d749db84da 0x5bc0a34acf8986 0xcbc271405f80be 0x2b5e201885695a3)) (q (w 0x170a56cc05b074d 0xa541674adb90ce 0x2b7e30a845a95bb 0x2b861b488310a1d) (w 0x29da56bc40b15ad 0xd9c2e14a7786b6 0x2b961f3842695c7 0x16d2573c31b0935))) (q (q (w 0xc14574c2470492 0x2bb613b860c95d7 0x52a577c3530745 0x16c1d14af180ca) (w 0x2bd61c089a695e7 0xd9c38981690ba9 0x1d2c05c80bb0daa 0x17563a280ad03c6)) (q (w 0x2bde3a783f113e2 0x5a441789fd0abd 0x28fc36a87130ad6 0xd1c05680b90176) (w 0xcbc3a88a5b13e2 0xc142be8a5893fb 0xd4c1d3805b102a 0x27f41f3844b1416)))) (q (q (q (w 0x179446a894712fe 0x19a432e86631066 0x1d2c197875d0ea2 0x1d4450f874503c6) (w 0x16943ad875115ee 0x1d340f1874b0eba 0x4445064a0b8eae 0x29661b483a2943f)) (q (w 0x214c0af4af780b6 0x1d14197862c90a7 0x2be621a86d50eae 0x78c3a584290e9a) (w 0xe7a505c7511416 0xf0c4bc4afb86b6 0x296c2a98ad092f3 0x26ae1e489aa95fb))) (q (q (w 0x170a41ac8350cd1 0x25fc3ab4aff86ba 0x18f2580c1e30e96 0x1d1231ec9f1015a) (w 0x17543a74b0384da 0x27c458187470c7a 0x5a42ad855f0992 0x1b541f6840d0bca)) (q (w 0x20f41918a5f0cd2 0xea41e183c90956 0x1d743a887551602 0x10a40f1874b1416) (w 0xfb44bc43c98e9a 0x1d542eaca5b12fe 0x1d1e19489268c7b 0x78c3a5863d0ead)))))) (q (q (q (q (q (w 0x282c3ae83c90e9a 0x18f61c089b48793 0x18ca4dac2610ab9 0x41c4264a0b88be) (w 0x1d3c23a86f508be 0x1d441e4875f08ca 0x20523afc1e30e96 0xd3442e4a5f8796)) (q (w 0x70c0d94b0189c6 0xe1c1c185c29607 0x15644428aa10b3a 0xc6418f885d147e) (w 0x28fe197859f0eaa 0x14441918a5f0a7d 0x1a4c4fe859d07da 0x198c41985e5128e))) (q (q (w 0x25fc1d484b10cd2 0x1bd422f8755147e 0x1d441e4874f08ce 0x78c3a5875d0eb6) (w 0x2172349c75f0b3e 0xd2457e47538ea6 0x15ac3a9897f068e 0x167c19787550d26)) (q (w 0x78c3a5875f0eba 0x10a457c46938e8a 0x1d440f1874b0d26 0xf22349c7570e9a) (w 0x1d34349875d1416 0x199633285408d27 0x2b323a9c3bf093e 0x17a3abc32f107a)))) (q (q (q (w 0x574389805f81fe 0x1a4c1e484670dea 0x28240f1874b0ea2 0x1d6e3a8874f0d26) (w 0x117c3ad8a2f1429 0x1bd43a886930792 0x28243a8869302ca 0x1d321e4c6930ea2)) (q (w 0x239c3ae85710e8e 0x1d540f1874b1502 0x236416141e38792 0x1a4e22984208793) (w 0xa7a3a5c3291021 0x1994258475184c2 0x1d56079844c8ccb 0x21723adc4eb0a81))) (q (q (w 0x67429b475f898e 0x51a46cc5910ae6 0x282602b89fd81fe 0x57435c86f70e2a) (w 0x282e0a6816b02ca 0x167c37b84750ef1 0xec435c877502de 0xfc43bb4a158766)) (q (w 0xb541688760945f 0x1d1445c8232947f 0x8ca52fc2390486 0x2ab2540c50d0a8e) (w 0x21443b34aa188ca 0x2ab6535877290a3 0x12c2566c851074d 0x1b5c1d482b1106a))))) (q (q (q (q (w 0x1d9c3b8875712fe 0xf444bf47578ede 0x1d9c3b88af98d72 0x8cc3ba87450482) (w 0xd743ab823914be 0x7c41684757806a 0x1943ab8acc95fb 0xc142be85408eaf)) (q (w 0x2c1e22f858c960b 0x1bdc36b82db1439 0x7c40b781730ec2 0xc43a286b9028e) (w 0x297c121824b005a 0x198c4198947160a 0x1d941d884b10cd2 0x27c35c4b098eae))) (q (q (w 0x12c425683b3142a 0x163250ac7570eca 0x1de4585c3010af2 0x197c2cf883311e2) (w 0x2c2425687750cd2 0x119c085876105b6 0x3fc37b810d0ed2 0x9f404580a0961b)) (q (w 0x6fc10180c507fa 0xc0c08c8117089a 0x20cc2ec88d50602 0x22e16d86690cba) (w 0x235436b89ff0899 0x1de43b38209086a 0x1d941d887750b3e 0x12bc1d4833b13ee)))) (q (q (q (w 0x119c58684290116 0x1bdc3b0876905b6 0x3ac07f810b021a 0x22e3b687310ec6) (w 0x80c1bc83fd0be1 0x28608c8117037e 0x1444289850d0ee5 0xc0c54f8a3e818b)) (q (w 0x4660ec8226822f 0x45a101c43f0849 0x45e41986090232 0x117c232845b0ed1) (w 0x9f623a8a1a8233 0x1d9406283b50a7d 0x1b5a1bcc065005e 0x45c0a68167116a))) (q (q (w 0x1ae401683790d2a 0x1dd4121802b0c5e 0x1142d085a30ef2 0x19a408c84ae86f3) (w 0x1b5a1feca0b022e 0x10d453185d9816e 0x160c584891b0852 0xff43bc859f0eea)) (q (w 0xbc3b380451416 0x1d941d982410056 0x1ae41bc876b00ca 0xc94464437980ae) (w 0x17c621184270852 0x2a7a1bcc3791171 0x176245cc4651182 0x22a2ecc767086a))))))))) (q (q (q (q (q (q (q (q (w 0x131c28748c99416 0x58445886d693ff 0x163c3568833153e 0x24c43ba846b018a) (w 0x1dac2d085a30ef2 0x1d8437b87691192 0x3fc0188033021a 0x23d43b548b18216)) (q (w 0x297a50dc46708d6 0x28fe2d187750062 0x1daa52fc2e10b1d 0x22c64588a3f1192) (w 0x1ae4446808b0ed5 0xde44588149029a 0x13b42778a929163 0x31450c8a9e9193))) (q (q (w 0x42c01880330ec2 0x22c42d187750496 0xb9c08687691436 0x22c3b585a10ef2) (w 0x1bda045c0ff0dee 0x22c404580ff02c6 0x11dc28c858e8117 0x1d840fb82d2818b)) (q (w 0x4413085b304c6 0x232404e80c70bda 0x18dc29f85410b02 0x3140098437085e) (w 0x1cc43b189a10ee6 0x188c47880ad0eda 0x189c4a386250b9a 0x5d436b82b1060e)))) (q (q (q (w 0x1ae42d187750496 0x1de4173814d02ee 0x51c0b886f70b42 0x461bc808b0296) (w 0x1d94009c8510749 0x1dd435c8011076a 0x51c2d18177097a 0x1d5a008c3790116)) (q (w 0x51c0a6814b0bb2 0x443b583790116 0x3164ca8772813b 0x2dc4198a1d0dad) (w 0x176450a87670cd2 0xde40a3814d0296 0x31e04580110ed6 0x1dd2131c5b71341))) (q (q (w 0x52c2cf85d91612 0xde40458147029a 0xff2183c0110ed6 0xecc3a28241009a) (w 0xb4435c803503e2 0xb7437b876102de 0xb54183877905ce 0x1dac04e8765018e)) (q (w 0xde404581470022 0x14c56687648023 0xb4008871507fa 0xb4401a81f10e8a) (w 0xb9c37b810505aa 0xc12045c2dd0ec2 0x19a431084ad0afe 0x14c1138117107e))))) (q (q (q (q (w 0x22c1d483a30eca 0x76400887151416 0x4640f88745005a 0x41416a82d1006a) (w 0xb743b082e70dee 0x27626785848117 0x159425686610d36 0xeac36b8635086a)) (q (w 0x20c3b28179075a 0x1db43b183a90746 0x267c1aa8768818f 0x1d943bb8053072e) (w 0x197448d8767159a 0x16d433b80c7095e 0xbec11e86b9032a 0x22c11c82410486))) (q (q (w 0x9c0f887450232 0xb443b9802d006a 0x1bdc3b0810514d6 0xb9c17182e505ba) (w 0x282c3b6873105aa 0x2ada045c0110e2a 0x4ec046800f0b62 0x8ec02983990272)) (q (w 0x282c3b687310ec6 0x31e0df80110e2a 0x4ec046800f0b61 0x9340258a610732) (w 0x9360ca85e70c16 0x932183c2050b1d 0x1db43988763055a 0x6fc00887151416)))) (q (q (q (w 0x7d4062424d818e 0x92c35c80590466 0x31c3a28307049a 0x23c432e891b0bca) (w 0xc0c11c83010cbe 0x22c25786691066 0xf441d140c59416 0x90c35c877500b6)) (q (w 0x24c30640c78482 0xafc161827f049b 0x1d8411981d90b1a 0x1d144a0830700ce) (w 0x6fc0628765018e 0x23c418183010472 0x19a432f88330b76 0x22c505876d095e))) (q (q (w 0xc1e03383a2818f 0x3bc16188470411 0xd3c4b185508413 0x1bdc0bc8a650632) (w 0x20c04087610412 0x9c0f881e903ea 0x95c119823503b2 0xeb435c877500b2)) (q (w 0xc1c3b283b30762 0x1c543b687310ec6 0x22c50585870022 0x279a1bcc0c70752) (w 0x89a1fec4350562 0x159427f442f90aa 0x9d40ca86350856 0x8243b081eb0346)))))) (q (q (q (q (q (w 0x2040bc80170dee 0x8e411d823d0106 0x764016802712e2 0x1db439887630ede) (w 0x282c04583fd0dae 0x25aa104c0110e2a 0x4ec156808d001a 0x1794180822b0272)) (q (w 0x8f411d88330c12 0x159c2c6443792e2 0x12b42158635032a 0x8f421b86690d5a) (w 0x257a21bc9710476 0x16ca23bc2ad0ace 0x4e4114808d034e 0x229c310881f107e))) (q (q (w 0x69e029823d0606 0x108c143855904e1 0x143c05682d305a2 0x76c3b988a70ec2) (w 0x69c0ca81dd03f6 0x10ac31a863708ee 0x1ae410484290ece 0x14c21b83a90766)) (q (w 0x1d1406383ad0756 0x282c045811906f2 0x1cc43b680110e2a 0x15942c641a78ec6) (w 0xc0415681950c6a 0x19a432f883311e2 0x234c256823b047a 0x1d8c1d683ab034e)))) (q (q (q (w 0x22c505876d0e62 0x4641bc8745018e 0x1d9c2e18770834f 0x31c1d481a70eca) (w 0xfe432441198232 0x23544f9844b01ee 0x119418188d30c42 0x1dd41e88012834f)) (q (w 0x69c12082430d72 0x1db43b183670ed2 0x22c00887151416 0x213a0d3c02f06a6) (w 0xc0425682ad0856 0x6520eec6210cba 0x3b400785b108ee 0x246c09c813b0736))) (q (q (w 0x5e437b81dd103e 0xff41d486d70106 0x1db43988763018a 0xbc1a9808b1416) (w 0x69c3b280530052 0x8ec11c80110e2a 0x3b612086b9047a 0x2774104ca2f0ecd)) (q (w 0x3b422f84650ed2 0x10ac23688d281db 0x3c04685b30c6e 0x191c40f839b0272) (w 0xc0c08b88a70c42 0x69c3b2805301da 0x282c3b687310ec6 0xd4c04580110e2a))))) (q (q (q (q (w 0x12bc1bb858e81db 0x188c31488f1117a 0x2144493411788e2 0x312138c3d1034f) (w 0x1dd413887650756 0xc0c12082430d72 0x22c5058471022e 0x3161d680c4822f)) (q (w 0x197c41988f11615 0x9c650584af0cd2 0x1d9413883a90025 0x4e017808b018a) (w 0x277419183eb0ecd 0x117c232876906c2 0x45c07683370026 0x95c35c40138ede))) (q (q (w 0x26841cb87750096 0x3b611c80110e2a 0xec435c82570ee9 0x1d943b980ed0766) (w 0x8cc1a9836706d6 0x68a076c035005e 0xb4408bc2ed05d2 0x3c407c86f70ec2)) (q (w 0x251c076876913e6 0x1884313891b11aa 0x8dc11c81c30606 0xd400987450466) (w 0x1dbc08c8353005e 0x22c50580110e2a 0x1bdc08387688027 0x772076c47508ca)))) (q (q (q (w 0x1884181823b047a 0x14c0628139103e 0x1d141d187650756 0x3b406383790752) (w 0x4c075802b0066 0x1db439887630116 0x4e00887151416 0xc02045c0f50b65)) (q (w 0x31e15680c585c6 0xb8c180827f0b19 0x8ec11e85ae81db 0xb7444f8a9e8233) (w 0x3de07b85b083bb 0x9c6248848d0645 0xc0213fc4671441 0x6521bcc2d70556))) (q (q (w 0xb4a21bc23b047a 0x133e1688477850e 0x16d228cc76f0345 0x8b458145ed855e) (w 0x1034201855a845b 0x5ac12088b88c17 0x182e263860a8cbf 0xfca33bc067074d)) (q (w 0x6dc11b47578806 0x102c4d241b79316 0x23260d684e49163 0xe5a4b1c45f0959) (w 0x7344f2491d923a 0x2a324d2c07f0106 0x16224f2c313098e 0x6b411845818b02))))))) (q (q (q (q (q (q (w 0x286e0788138942b 0xb844a9861d1329 0x26840f088728c3b 0x287644f830290e7) (w 0x84c517c28705f1 0x116c2028ac4947f 0xa2c1374a6588ba 0xe92546c5610ab6)) (q (w 0x145c2c5485f90be 0x2ade1f885609527 0xfc42ad828b0ac1 0x2b360fe896a958b) (w 0xfc4562826f0ac1 0x92c1318a9e958b 0x2c0e0d882a484c7 0xb5416e82cf0efd))) (q (q (w 0x13a40e481b29613 0x5a43704b0b89c6 0xb6c0b18302961b 0x1f8c1e886c4961f) (w 0xafa588c2430482 0x19ec2814b138c2e 0x2c561a684e68a07 0x299258bc32f09d1)) (q (w 0x29961d383a3067e 0x2c2a58cc32d0645 0x91435d4b1b865e 0x29b6536853c963b) (w 0x1faa1f2c38507c9 0x2c7e26a84d715a2 0xcbc4d1885f13e1 0x100c20c886090bf)))) (q (q (q (w 0x215642a82249643 0x139a591c3530a09 0x86c29b4b25865e 0x2c4e589822a964f) (w 0x1092594c2d512e1 0x22643a34b2b8852 0x40c244845a965b 0xafc0d287508207)) (q (w 0x1d4630485bb044a 0x26c2597c32b1629 0x87c0d149b1834a 0x142c1c1850e9663) (w 0x260e12189829667 0x2cd602680530d69 0x2cd438d80490d7d 0x2ce61da8540966f))) (q (q (w 0x24761d8891d0961 0x14f259dc10b0289 0x3bc37e4b3d928e 0x1c2a59fc77d0e36) (w 0x2d063c6872901de 0x142a5a1c4750959 0x90c3474b458a4e 0x2d1e1d883968d1f)) (q (w 0x2ccc2858b2705a1 0x144449c8816964f 0xec4287850b06a6 0x2d263fb81a29273) (w 0x8ca5a5c7870345 0x2d3e1688b4d8056 0x2d4639181a303ce 0xe5a5a9c7230345))))) (q (q (q (q (w 0x101c44b463f8c7e 0x3740a448978aba 0x22a41984b559562 0x2d6626384e896af) (w 0xb325adc4c709c9 0x7141184b5d851a 0x10141f94b5f8396 0x2d8e295850a96c3)) (q (w 0x2d960f3898905a1 0x8ba5aec28516b9 0x1ed2117c1cb038a 0x1c3a5b3c3b3077e) (w 0x2d525b4c46508ce 0x10d43704b55816a 0x1e0c23386f896d7 0x2dbe48d839696db))) (q (q (w 0x2dc62da86730989 0xe5a5b9c3550729 0x2a1432a4b7586aa 0xb42542c44b064a) (w 0x11d43ed410f821e 0xb425b4cb690e02 0x2dde0858147005a 0x19ba5bcc02f133d)) (q (w 0xc6c250466f8ac6 0x2da44a44b7b8632 0x2df628987269293 0xc8a5bfc0bd0845) (w 0x2d425c0c3d307ae 0x86c10b8197033a 0xf8418c83e296a3 0xf7618f83dc87c3)))) (q (q (q (w 0x8d21f1c3b1095d 0x72c0e28b5f005a 0x96412d8b529707 0x2e1e1aa871e970b) (w 0xc8a5c4c355089d 0x42422c43d987b2 0x74c1a684fa9717 0x6a40c88264971b)) (q (w 0x24c2d885f70c1e 0x89c15f82c30012 0x188441f8847044a 0x14020c8c1e105fe) (w 0x119438f4b8f83c2 0xd341a0883a9723 0x2e560d7826e9727 0x143a5cbc38715c1))) (q (q (w 0x288c5a94b9986d2 0x143c4f2821103ee 0x1542511c4c70626 0x4c43784b9b89ea) (w 0x14dc350821d0436 0x29025cec72d0a22 0xcbc38e4b9f89f6 0x2e8e1b583f29743)) (q (w 0x20541cd88cb0451 0x25f40148081166a 0x70c0d6871306a6 0x148c295872916a6) (w 0x156c2b08a250516 0xd1445481a51746 0x1c8c18d833f065a 0x142c5d0871b064a)))))) (q (q (q (q (q (w 0x29025d1c4c7006a 0x2e7438b8b5104da 0x142c5a98b4509f6 0x2ccc19184070d12) (w 0x1c525cec4c70e46 0x14dc27a84e5035e 0x15bc20a8b9d032e 0xcc41f6852d0ab6)) (q (w 0xc8c1b5871f0066 0xd42858b331746 0x2e84263872306a6 0x156c2b78a22973b) (w 0xc7c20383ed0a5a 0x225c40c4a23898e 0x13ec52082690aba 0x2cd44c148198332))) (q (q (w 0x13ac0e781d50102 0x157413781af09ca 0x106440c857316a6 0x14a43948a25083e) (w 0x288c1918525070e 0x7dc01383310e26 0x1c6c391897d03ea 0xc4c10885111742)) (q (w 0x131c5ce850f03b2 0x260e2d187209033 0x206640c832d0e39 0xc8a511c2a504dd) (w 0x279259ac52509e6 0x15b459a84fb0632 0x2d4c134855d080e 0x7d40f783131616)))) (q (q (q (w 0x13a40e48723006a 0x2e7640c883b098e 0x15745d0c2690e29 0x7242958b530ada) (w 0x142c40c883b09d2 0x9ba5d1c4c7173a 0x2d460ce81b116a2 0x1ad459b824512b1)) (q (w 0x13ac4be83690102 0x206427481a51076 0x2e7428585110a1e 0x15745a88713098e) (w 0xc6c1a4834f0ae6 0x20ec27481c909f6 0x85c0ce87291032 0x2e8c5998537043a))) (q (q (w 0x1c4e2638b9d0a16 0x2cd45a98ba1080d 0x7243918713168a 0x142c40c883b09d2) (w 0xe8a389c4c7173a 0x1841d1481986ca 0xd2427d4959879e 0x1ef421a86de96a3)) (q (w 0x2e8621a86d2973b 0x2e8e18d831f07bd 0x27225d2c3551011 0x22425d3c4210686) (w 0xb41184ba980c6 0x9ce139829e9757 0x1caa5d5cbab0469 0x2ebe3928bad8e26))))) (q (q (q (q (w 0x24fa5d8c10b1121 0x11644a44bb380c6 0x5ac3904bb588be 0x1d92444c8890d6a) (w 0x1d925dbc7750762 0xec42584bb980a6 0xb6c0b288c29777 0x22c621e88b09187)) (q (w 0x14d25dec41b0ead 0x135c27c453589b2 0x105e21d841689f3 0x289259ac4d91669) (w 0xc343244a25927a 0x105e24a84168c93 0x15721fec16907f9 0x257a5dfc4070ae6))) (q (q (w 0xcc441d4bc185ce 0x81e103884e9787 0x1b3a5e2c8bd0959 0x1a825e3c7b90766) (w 0x136452a4bc986aa 0x2f3614382a09797 0x2d325e7c3330849 0x22a427d4bd18062)) (q (w 0x2d40a24bd389ca 0x1b141da87aa97ab 0x2f6602e888c97af 0x2f6e2858b330a6d) (w 0x21aa5abcb5709d1 0x156422e4bdd86d2 0x14442864bdf8996 0x2f8e1aa845097c3)))) (q (q (q (w 0x16325f2c3550a09 0xa825f3ca9d11c2 0x9b444b4be98172 0x19f633e850497d7) (w 0x19ac5df81af0991 0x12444d74bed84da 0x2fc626a81a297df 0x1eda5f9c2670345)) (q (w 0xb425fac6cd076a 0xfc42ad4bf78066 0x2fee05885b297f3 0x26825fec36b1499) (w 0x8ca2d4c9950b52 0x9b41664bff84ae 0x109c1a089a69803 0xb5416649a78846))) (q (q (w 0xb4c01589889807 0x2e43694c05859a 0x2f6c10b850a980f 0x302e0e78bd29813) (w 0x2fca606c1b1053d 0x303e15082a5035e 0x1632608c1af16ad 0x1c9a337c44d0cde)) (q (w 0x2c0a609c72b0e26 0x2d7c5f84c158176 0x2b745014c1796ba 0xc401a899e95bb) (w 0x306e30082fe9833 0x68a60ec6e50345 0x3bc3804c1f8f5e 0x308e09c887f1843)))))))) (q (q (q (q (q (q (q (w 0x140e0f08503110d 0xb040f080ef0e11 0x308c2ee88db057e 0x261e0f08986984b) (w 0x309e3d583550f99 0x2752610c0f91841 0x7641184c2986aa 0x30b602687b69857)) (q (w 0x30be3b081e10ee5 0x30c607980f90de1 0x1d92619c0f10df1 0x21fa5bac77316ea) (w 0x68a61ac22710f2 0x242c1134c378fba 0x30e63f581a29217 0x232e11388cb072d))) (q (q (w 0x116261dc0491869 0x30f61f889d1134e 0x30fe1a1834d1021 0x310619f83471021) (w 0x204426e8367174d 0x30fc1918af50d12 0xfc422c89d1133e 0xf8c029884489bb)) (q (w 0x2e9e029839a908b 0x1cba28fc51f0a79 0x7b45b1472f84d6 0x30fe121830296c7) (w 0x302628585471811 0x14da621c1e5057d 0x14c3d5438f871e 0x904024893a988b)))) (q (q (q (w 0xb40118b30988f 0x286650c88949663 0x2e3a624c1cb04b9 0x73412e4c4b8a26) (w 0x1c9212ec08300fe 0x2f9a626c6e702aa 0x157a5f3c2e708d6 0x6744d94c4f84da)) (q (w 0x31461e4844e9367 0x642629c8e9054d 0x20a62ac2d7055a 0x4ba62bc21d042e) (w 0x78461d4c5988be 0x2d402b81489877 0x2b3e2b38ace98b7 0x8162c6858f040a))) (q (q (w 0x2afa62ec46d0c69 0xb8c3534c5f8562 0x1bfc02e89fc8d4f 0x5ac0b2871d0d82) (w 0x81a630c14d02ba 0x81e2a0853d076e 0x2f6c604821b169d 0x1bfa5a7c1f30a16)) (q (w 0x119423a87bb0d6e 0x318e2c989048d6f 0x1d9c632ca0304da 0x1bfc080809e98cf) (w 0x31ae01889ea98d3 0x18da636ca750efd 0x26d2637c47108da 0x7645ed49b58ac6))))) (q (q (q (q (w 0x310e62182bf03f2 0x16d40fc81f517b5 0x1efc44a8a7f055a 0x1f142c384c10e6e) (w 0x168c3e384c30ce6 0x13b41ba863498e3 0x163c29e853f0aca 0x251c52a85110b16)) (q (w 0x31ce311862711e2 0x6c41308897053d 0x1f0c260874d1886 0x130c33985ff0f8a) (w 0x1efc3ca8c728bff 0x130c33887c50982 0x1ab2621c5a30f8e 0x76c63ac58b0ea2))) (q (q (w 0x15e42da874d0a36 0x29fc63882a9055a 0x1dfc16e8c43112a 0x130c33987370f7e) (w 0x146e3b385a30f8e 0x9b45df81f713d5 0x1f2428d8c439406 0x1f142c384c10ece)) (q (w 0x28462188a108a37 0x295262ec47118b9 0x31de2c58c718a22 0x2d5a45ac0ff1169) (w 0x13a42848235073a 0x22940d885430a96 0x13043a685a50ece 0xe763e285870f86)))) (q (q (q (w 0x2d1456781b911ed 0x9a415f81d903b6 0x1efc2b1855d04c2 0x31dc3e284c10e6e) (w 0xe743e485a50ece 0x1884311884711e2 0x1dfc3e285870982 0x1c7445a86fe959f)) (q (w 0x22d60ae81650dbe 0x2a7c5abc14d02d2 0x1ef43bf82dd159e 0x31a4360451b8a36) (w 0x5740b581650e3a 0x310c3e44acf829a 0x130428d8c698ece 0x17fa28dc7c50b0e))) (q (q (w 0x161c1ce87670b46 0xe763e48621108e 0x81416f84710a39 0x4643e385a30f7a) (w 0xe74121823d0476 0x17bc39b87bf05ba 0x146c26186130d06 0x2eaa102c62311e2)) (q (w 0x14763e1839d8362 0x5343de8c5f1169 0x4643e380c70b46 0x1d9c28e874d0486) (w 0x31a43bf82dd040a 0x130c2f7851b0472 0x130439b87bf0f8a 0x19c426242058b0e)))))) (q (q (q (q (q (w 0x146e2b38b708987 0xe7445281b11815 0x89c00481a88bff 0x17fc3b34613844a) (w 0x2dc63e184c1116b 0x644154857918e9 0x1d3412181e10ece 0x1e543bf82dd16e2)) (q (w 0x8143e385130e6e 0x302e14a890496e3 0x31d6501826d177e 0x13045b887670f92) (w 0x152c28e4b718b0e 0x14763e184c1114a 0x1d442da86ad1525 0x6441548579055e))) (q (q (w 0x1d460f082dd18aa 0xc042c6814d0d6d 0x211c38e86210d46 0x2efc13082bf1142) (w 0x9d415685670d82 0x7843a881190482 0x1cdc3df879505ba 0x168c3de82050982)) (q (w 0x1d3426285ef0ce6 0x2dc43b387c90a3a 0x31d43bf42058b0e 0x161c3b387c9040a) (w 0x13042ff42058982 0x1ade2cf87c30a3b 0x98415f81d91731 0x6e45e947518aba)))) (q (q (q (w 0x1d443d348a1834a 0xc942da893905ae 0x184c27481d903b6 0x9a447b81b9035e) (w 0x294c29585910aba 0x1cdc3df883f108e 0x16843de87c30982 0x1adc3a682430f92)) (q (w 0x17e42cf87c70ece 0x8143e584c50ce6 0xb5c2f641db8efe 0x90c181887505b2) (w 0x89445086128bdb 0x20fc0ed87c503c2 0x1efc3bf85ed0c42 0x90c3e184c10e6e))) (q (q (w 0x1f1c3b386b70e9a 0x131433985f90b3e 0x1f2c2d087bd16ae 0x1d9c3e48c65040a) (w 0x76e26082050f96 0x14f2102c5810955 0x1394275858198e2 0x19ce2b187508bf3)) (q (w 0x1f0a35bc1f11809 0x271a3a8c5390bfe 0xb7c29e81df0aca 0x251c28083730b16) (w 0x188c313895111e2 0xb7444a8a190c42 0x1d443b343738a26 0x13ac27287c28acb))))) (q (q (q (q (w 0x31cc0ca4751834a 0x8fc31188f105be 0x2c9a16fc627128e 0x7e416f877f0066) (w 0x8940ec850f17b6 0x251c3e185f9034a 0x1cdc3df87950c4e 0x7e62c3874d0a72)) (q (w 0xb7e2be857914d9 0x295428881f905fe 0x161c634877f05ba 0xbfc2be858083f3) (w 0x7e441f86210d16 0x1594634877f05ba 0x30020fcc7c50b0e 0x27ac5df458183b2))) (q (q (w 0x1dfc0ec8a0304da 0x161c0ed8c4b0a02 0x16043bf48a18a26 0x162c1b9822505aa) (w 0x14f42ba857d0ea2 0x2544304868b0d46 0x1e543e488a10d02 0x1d340ed87370f7e)) (q (w 0x1d9c0fc85130aca 0x1b7c05a871c83f3 0x2b43dd82b1105e 0x20cc15283ef060a) (w 0x22a434a81d30646 0x23dc0d785f909ca 0x16442ae855b04d2 0x1dfc52985290a56)))) (q (q (q (w 0x2d5c3e187670f82 0x207c3e485a10f7a 0x15f4343851e87df 0xc142f683b705b2) (w 0x188434585830606 0x1f24632877f07de 0x1efc3e2876716ae 0x1ef42b2874d0e6e)) (q (w 0xfbe0fc87cb0b42 0x6e42d785f30c25 0x89428a81a517a6 0x14e40f08b8f18aa) (w 0x1dfa28fc951107e 0x1f0c3e4851f18ca 0x76c39b87bf0f2a 0x1f2c2b287670e9a))) (q (q (w 0x141228fc3ef03f2 0x184c301899106ae 0x16bc0f086310be6 0x1454230877f032a) (w 0x14f410384ad18ce 0xec42be857f0f92 0xab415783b70776 0x2d5c43a85830606)) (q (w 0x76c39b87bf0f2a 0x197431085a10f7a 0x1f2c1f7851f0d16 0x7e62b2874d03f2) (w 0xefc1d280610d81 0x42437f43578752 0x1f221f7c2e71612 0x147e3e2851590b2))))))) (q (q (q (q (q (w 0x159618182d51209 0x225228fc51f03f1 0x1a3441988f1147a 0x144c16e89a10d2a) (w 0x15042bd84b08b03 0x189c3148947117a 0x15f42bf86648b23 0x1ef45ab8591060a)) (q (w 0x16062c087cb0b42 0xb7428982df06e5 0x1cdc3df879506e7 0xcac19a45ed83b6) (w 0xec43d383a906ae 0x14140228aee8657 0xcac3a681e1110e 0x1ef43b383b10f4e))) (q (q (w 0xea42f687cb0b42 0xcae0ed877f0b02 0x20cc4788a3d05fd 0xbfa19ac6950d1a) (w 0x15d42be858b11a2 0x300416a83350a7a 0x144c28081d90ece 0xcd627e84cb03b6)) (q (w 0x1ef456785910ac9 0x2c8a1abc76704da 0x25dc1d1456583b2 0x1e9c360805b13ee) (w 0xd5c1d483b1077e 0x16843de876704da 0x132419583350f96 0x254428f84fd0996)))) (q (q (q (w 0x652195c1f9107e 0xb8c17287bb08d2 0x16242c583ef06ea 0x15d427784ed04da) (w 0x26841b9853d0efe 0x1cdc3df87950a26 0x154c494433583b6 0x118422f87bb0b3a)) (q (w 0x14f410384ad0a22 0xabc2be857f0f4e 0xeec1d882d504f6 0x2d5c2c18303060a) (w 0xcd43e585a10f7a 0x147c27e84cb0ece 0x188432e868b0d46 0x1efc3ca81f90656))) (q (q (w 0x7d411941f98e6e 0x17fa195c97d040f 0x1f143b387c30a2a 0x7e4121874d0a72) (w 0xd5e02c893e866b 0x90c3a685391169 0x23aa1b9c7c303f2 0xe743b3437580b2)) (q (w 0x8e41b984c907df 0x13f40fc82430e9a 0x119425741f9866a 0xdce0338232866b) (w 0x151c195446983ea 0x13be0fc87c714aa 0x10ac21886490895 0x2a8423280fb06ee))))) (q (q (q (q (w 0x7643dd81dd1172 0x1424285835306ca 0x168c3de87bf0a22 0x1f2c54f862111aa) (w 0xdde0fc87c70b3e 0x211c47886730b15 0x2a7c1bb86210c46 0x1f1c2cf87cb05ba)) (q (w 0x17c37f437783f2 0x5740b286c10e3a 0x168c3de837702d6 0x290202fc1f90f8e) (w 0xdde2a584e50386 0x12bc1d48035060d 0x147e2d187bd18c2 0x117c232884d0f75))) (q (q (w 0x1f2c2d187bd0a3e 0x76416180eb0b3e 0x1f1c2cf87cb05ba 0x11a43e2451f83f2) (w 0x147c1b945478472 0x13be26384ee8a3f 0x160646985770b19 0x7646088b450345)) (q (w 0x15741308269057e 0x1f0c02f87670f82 0x2a7c3e48621108e 0x1ef45ab8c690efe) (w 0x14542cf87cb0b46 0x31da02fc1f90f8e 0x188c478805f0ac6 0x1ef45ab87cb153e)))) (q (q (q (w 0x1454634877f0b46 0x7e43e3859f0f8a 0x150c1b28a3680bf 0x142c28787bb066e) (w 0x10dc0ec846518ba 0x22f43a682bf095a 0x188431484ef108e 0x15dc2ae830104c2)) (q (w 0x1e542b185790ace 0x1f0c3e587370f7e 0x1f242d187bd16ae 0x1f1428a8c690efe) (w 0x17c0fc87c70b3e 0x1b041e88ae08b23 0x14542a3874d0482 0x17c0fc87c70f8a))) (q (q (w 0x1f2427787c28a8f 0x1aac2bf8bc489df 0x1a122f6c58d12be 0x23c445e858b1422) (w 0x28da2fcc6230c52 0x317419b8a550a86 0x11b42fc80c7086e 0x1d3411d85ed08e2)) (q (w 0x16442a387a709de 0x1e543e2851500be 0x167c3e587370f7e 0x168c3de8b570f86) (w 0xc1a02fc1f90f8e 0x1f1c28f854f06ce 0x277c77f03f2 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(8,1491103),(9,12214837345),(47,14362165308),(69,123615100291544634567647238),(77,16443482301),(78,931039717146520359992090361896),(79,87971601793169),(80,212523165492200682788326650029407069528578917757329434),(98,1441220603993825312),(99,175930249486368),(118,14020966716625668972576),(123,122407096840658888262115334),(129,1139531115805270173),(135,986391685037899935),(139,1026924631440031901),(140,14315123789751940145186),(160,716157013416132753),(175,1094477526070509718),(200,264939117896970052222503477282),(202,14905419600110310195234),(211,13960339638),(212,161630893957126),(219,1035927981598785678),(235,70124486732194071539032209),(237,1753187),(238,4611951757196500664346),(241,1425454),(242,1342130966160048171),(252,1753201),(255,990912325283471514),(257,1013428126947156118),(258,940940819941187561208723243088),(259,129204428857486),(260,14698569910),(278,100067437764751),(279,833262149740863630),(287,1657386792527454249),(294,3689583029963033215003),(302,594274089419844137426158207116),(305,37783101309046964621672465),(306,168228769128466),(312,1026944424931295389),(313,8929061902373466046630),(318,4612122915973512822813),(319,3579078226248215167005),(321,128150416794022560659816468),(324,116560246309013),(367,4612194984562935668784),(387,114363102478511),(393,1094504467595583690),(395,1085496717980950733),(403,179225227747334),(405,129207784308911),(410,12987070831177367158816),(427,102816149790865),(431,1139539913509396685),(441,113811266068650),(442,96768768712849),(443,8892371099298955665582),(444,1441184319908610073),(445,1040450275608510665),(446,1292586425544015904),(455,1135039063398908045),(462,127005875372207),(484,1562782060006162458),(492,8892357580805304320145),(494,8265100726655300206736),(496,1080987069898670224),(497,12987016787981905813536),(498,8855446083207178027152),(500,185823102918674),(503,127007955746991),(510,53332488454169),(512,29319845722898681519357974),(515,133605831123122),(523,9335146994218279608473),(535,1445681871819456526),(539,14905419600110645796898),(545,1026944424662892697),(546,104576031414278396255133725),(564,129206509240495),(571,851283146058317978),(581,1139536065151606984),(590,1135030266232520860),(591,12987016787981636993041),(596,120960977551517),(609,3309667),(610,2900067),(612,15705358563),(613,16242262243),(615,102816485294234),(622,8966167083895043580058),(631,106397057667771637003927727),(632,1675407238955171892),(636,1080992019110232231),(637,131957033337000),(639,37783211944482009621430304),(641,32644945066125572801159182),(652,100067639132328),(653,37783248851484801260388386),(654,1080990916444282979),(656,13429788193594314162220),(662,1139544311555875029),(664,1135039063399416012),(665,1135039063399415980),(666,1135037413930541228),(667,1135039063399170220),(669,1040432681274646678),(683,16443400371),(690,1630414677014831202),(692,129204361674911),(696,1094498417932353582),(697,138554908508340),(704,114852564986307944401731616),(705,15200626076826246447136),(717,1094477526070542490),(723,1751936541212688390),(724,37783101309053563100954672),(725,1769950939722170374),(726,1787965338231652358),(727,14315123789751604543522),(728,1823994135250616326),(729,1842008533760098310),(730,15089887040847405711394),(731,3023169),(732,3514655),(733,3547451),(734,37782916774058281973399612),(736,3186959),(737,1040449725382910154),(738,3186967),(742,3449113),(743,3514649),(744,3547417),(746,73451135912689123112706255),(747,3416349),(748,819742553490071641),(749,1860004240370614286),(753,932341340804694166),(754,3547423),(755,14499591230488700059682),(756,14647165183078376472610),(757,14794739135668052885538),(758,4612208489316651335712),(759,3187043),(760,532377691032703401500782886926),(761,3186983),(765,262473513392659557448776220706),(767,1080990919330029743),(768,1445681871819423758),(770,3481903),(772,3547439),(773,1094503917571219669),(774,3689583029963033214994),(776,3219811),(778,1026942225773822109),(779,2580783),(782,309519165923766777377276010522),(783,11585118278274758623261),(789,4169432579003828797472),(790,972895730301067417),(791,123705729695889),(793,133605428519127),(794,14942313105852063088706),(795,15052993570294320398402),(798,1026942225236975816),(799,1661872248267030542),(801,3481935),(802,3514703),(804,3689727162745442861074),(806,102266997989527),(808,73752592532275843088703636),(809,2842911),(811,3514715),(813,1589839391898402848),(815,37782510941179011878215697),(818,34155991763778153507848224),(819,1441184320109936669),(821,1094477526137757862),(822,4169450593402606714912),(823,7708172377343631389729685710012442),(827,113813011087535),(828,2974017),(829,2973999),(830,1562807901146923050),(836,133605831188693),(839,1661890388665163808),(840,32342381650910976496189482),(841,8154447287659701821638),(844,24181431311140196295327758),(845,3449209),(846,23879015370781403396653070),(847,1292583126337929242),(848,4612172457219889520669),(850,11584965138294637936671),(851,15089999657227509891106),(855,1058469622188753101),(859,102816284008621),(905,1094503917570736158),(919,1139544311555645621),(931,118211460325577),(933,8966104026902922125513),(937,34155991763778151360233489),(938,12765561280206010277917),(939,119861331804371),(940,9298240006267967611082),(941,1657452763560935472),(943,73451099037217024275710150),(1032,1094495120471548102),(1033,8264925050529462878257),(1034,95667176218673),(1035,12322934001327489499206),(1036,1058466322915647630),(1037,125359158403281),(1038,113813011112078),(1039,3383583),(1040,2629919),(1041,1445673074652561430),(1042,126458870825049),(1043,12416630957),(1044,157783945510944),(1045,2213825479221526609942),(1046,1080987066072694873),(1047,10551947470165694996502),(1048,114363102478507),(1049,3547457),(1050,194067560792096),(1051,157783677075488),(1052,8264979067335235330075),(1053,1094503917638443206),(1054,1026940026482163865),(1055,3383599),(1056,1585320401054597151),(1057,29319698112917294823981078),(1058,279803768724178316658479456278),(1059,3383611),(1060,1080990364070584401),(1061,8855148803293056737310),(1063,2028448957264014187371642338213922),(1064,13893165238),(1065,73450729886136376336171158),(1066,1445681871819456550),(1067,1058466873409683663),(1069,100615380738099),(1070,8855477612254001168582),(1071,8523422700980246069390),(1072,8412692695292820635790),(1073,1026937277166215368),(1074,1058448728581857422),(1075,114363102486726),(1076,1026937277300465809),(1077,1035945575932575886),(1078,1058448728514674830),(1079,1139544311555612853),(1080,1094477526137757846),(1081,309519165923712734181814820878),(1082,1441214006924009504),(1083,8855419025868775497821),(1084,2482463),(1085,1080949679992578107),(1086,96722109052197495193927712),(1087,10551947470165694996494),(1088,10551974509357457203214),(1089,131952738099312),(1090,1040440377856114857),(1091,11142315338119512449038),(1092,123155906691105),(1093,1013423728900579470),(1094,1013397337400287374),(1095,129207851761754),(1096,968374535870169230),(1097,1094498968695120022),(1098,1441220604195176496),(1099,1135040711928258738),(1100,118211527385238),(1101,1364608281359892494),(1102,8929264583050610270409),(1103,1445688469694529562),(1105,14508844000472858901004302),(1106,1044962122311065775),(1107,2213825479221526577166),(1108,127008761258150),(1109,1013428124329910414),(1110,968361891486449817),(1111,1094495120404332701),(1112,8412728729038447386839),(1113,10671562903),(1115,932341340871843994),(1117,1134994526869356590),(1118,3514721),(1119,2892097),(1120,1445708812874547232),(1121,3579082725449796026397),(1122,2213825487468333629454),(1123,1445699466153213966),(1124,1044962122311000233),(1125,24181431311148993462222862),(1126,24181431293134594952708110),(1127,1292586425543950368),(1128,3121473),(1129,3579082729847909646368),(1130,3383643),(1131,2892123),(1132,1103513866007642316),(1133,3416379),(1134,2580767),(1135,86322065391674),(1136,3121499),(1137,990912328437964954),(1138,1139531116141191322),(1139,1026944424327389391),(1140,1414228693312036890),(1142,1040432131183337622),(1143,1139536064883155144),(1144,3416445),(1145,113810192195738),(1146,15100985468),(1147,117659825176744),(1148,14315123807345938333762),(1149,1135006073687965820),(1150,123709622239385),(1151,96218006151322),(1152,133606032556210),(1153,16309330098),(1154,12617998514),(1155,102816283836559),(1156,102816283885727),(1157,1589797059895312398),(1158,87420771614766),(1159,1058448728581857446),(1160,96217939001494),(1161,102816082550934),(1162,1062978718233223343),(1163,1094504467595583658),(1164,1040432131049119886),(1165,3383631),(1166,34155733468823776722681870),(1167,3416411),(1168,1094503917571162290),(1169,1040449725382910094),(1170,2744607),(1171,13960339654),(1172,120960977617103),(1173,1044962120432017583),(1174,1040432130981970062),(1175,1040443126635159694),(1176,138548934582331),(1177,126454306676795),(1178,126456320720957),(1179,133053390487613),(1181,2066251526631850164238),(1182,16309330130),(1184,113812004274351),(1185,1035930179481075739),(1186,72543814295617704243101838),(1187,3481969),(1188,1135030266030686301),(1189,129206173802669),(1190,1135039063399211180),(1191,1080987070167130256),(1192,3383659),(1193,94905289007684416478355482),(1194,1441182670238515217),(1195,2066251534878657216526),(1196,1013423729169260689),(1197,792727553399988360),(1198,968361341596418201),(1199,4612208486565724749856),(1200,3121515),(1201,1585388571379564576),(1202,102816753819802),(1203,2213875032012842336282),(1204,119311374598343),(1205,247607957051759260403119570950),(1206,2170465435547780508135207559380998),(1207,11142315338119445266446),(1208,2213825487468602064910),(1209,131953073455153),(1210,173177108365344),(1212,1085492868750647503),(1213,15772434587),(1214,15772434575),(1215,127008023118031),(1216,9335079442422691348680),(1217,132501755133982),(1218,3481963),(1219,32644945066126123295170586),(1220,103915594293390),(1221,96218677321870),(1222,96218408771726),(1223,13355929156954310008879),(1224,3416427),(1225,131951059410991),(1226,14020088508102268911676),(1227,68917073721256414755258518),(1228,1035946125889749142),(1229,972895730905194646),(1230,1013428127551529110),(1231,1094495120404332698),(1232,13577366650333239574576),(1233,1040449725315760270),(1234,62871485144761566481203340),(1235,8412710711340798935190),(1236,8412710711340798976150),(1237,1085485721589465289),(1238,1080963428250878096),(1239,1026944424662982860),(1240,100615380688935),(1241,12416557208),(1242,133605830336563),(1243,1026944424931451080),(1244,8966158070098450620623),(1245,34156139261147557071765518),(1246,126456253759655),(1247,1035928531555958934),(1248,113812742299790),(1249,202317723697193),(1250,1094495120471548054),(1252,8486475169637500305608),(1253,1058466322915647686),(1254,118211594494102),(1255,1080957378722119729),(1256,120410617782426),(1257,1094498968359362743),(1258,27808651491856696322809878),(1259,127007620407462),(1260,1292566082363932698),(1261,73450729886136926427529384),(1262,14765744338),(1263,1441220603993653277),(1264,34155733486843123370377230),(1265,13356005721448725102666),(1266,76171292834334579537576138),(1267,3579082729847909711904),(1268,32342381650910976496230442),(1269,134702725243050),(1270,29319698112917294823981070),(1271,10551803340134145040406),(1272,1040449725517127830),(1273,12765709902292852490266),(1274,1013413832088191132),(1275,13960339611),(1276,1562802403186245664),(1277,29319845736440270149648410),(1278,87971601817742),(1279,1094503917571096746),(1280,716156463458951310),(1281,1099011914909311159),(1282,76171366576262230496919726),(1283,29319698112943136233275424),(1284,87971601817745),(1285,12214607905),(1286,1094503914618151066),(1287,1085494518957400233),(1288,1585320400450560032),(1289,126455716888743),(1290,1040428282691272873),(1291,34156139261164601313984526),(1292,37782916774041237999517744),(1293,10551947455322220896270),(1294,2213875027614258954266),(1295,1094503916765667511),(1296,3579082729847842537501),(1297,6863017556719449718934),(1298,1135040711928479954),(1299,76171292811814382176207058),(1300,1562802403186180128),(1301,63144820480375838162978865977171083298),(1302,1058470172011749578),(1303,1135011021960085660),(1304,94018982895766),(1305,1044962122311065769),(1306,12765561280205473407007),(1308,104576695564619044209549341),(1309,138554908508349),(1311,1135011021960126620),(1312,8560329705972183711912),(1313,29319845686869884500394006),(1314,1508759207657734176),(1315,29319845686895725909377038),(1316,240188175867049786649616834577),(1317,3579082724901046706193),(1318,120410617757883),(1319,133597307232307),(1320,69521536631065378811396296),(1321,133606502392039),(1322,15839617250),(1323,1089973376687325334),(1324,129206576603278),(1325,1040450275608510671),(1326,103366643761309),(1327,14020088505352482938909),(1328,10551893412126692425745),(1329,827009236169709322316370542671),(1330,8412701699742960402574),(1331,544757696257672149703024877708),(1332,66498742218954119836795020),(1333,129205234262173),(1335,24181431311140196295327761),(1336,34155069322960886986653713),(1337,777500098112323837167787278395),(1338,133603280773303),(1339,1085496717980852429),(1340,1288108110657085466),(1341,1860065263333138458),(1342,37783101309053012942479389),(1343,1441220607819079721),(1344,8892389100502855794830),(1345,309519165923766794971811274812),(1346,60147454136610015368790030),(1347,157783945576480),(1348,2213861508018545573910),(1349,1441220604195176480),(1350,1094498968359354550),(1351,118761685827607),(1352,120960977658069),(1354,1878069771875745852),(1355,13577366650333239771216),(1356,120960976511003),(1357,118761685434451),(1358,12765709898993713274909),(1359,1441220604195110944),(1361,129758144315579),(1362,12765628834750780817487),(1363,12766097217358431739983),(1364,12323893258702270578760),(1365,65288783422205408773849233),(1366,846779546497949802),(1367,12064490416065755627535),(1368,972895731106177177),(1369,1139536064882999453),(1370,1558361475654434842),(1371,1094498968963571890),(1372,2744641),(1373,1445708812606111776),(1374,8377170021389043374715695199281226),(1375,1441205211099496473),(1376,7160225445169943149278860122120266),(1377,1932097572362125344),(1378,8966135553749580988598),(1379,1094478076094898330),(1380,111225787599529900205940815),(1381,8966203116541158547657),(1382,2028404386888390116774549011972102),(1384,1044962122311327951),(1385,824258249557745814),(1386,1040450275608436886),(1387,1058466323519676623),(1388,113813011087505),(1389,1040449725382910150),(1390,73450582312183786861117594),(1391,8412701696994047139994),(1392,129207784571087),(1393,1040451924875935951),(1394,118210788769875),(1395,8265136760399987286172),(1396,15089945614031377539106),(1397,1012731670370424786612371341344),(1398,3689605547961170067474),(1400,113810125045910),(1401,114363102478481),(1402,1026942225639629000),(1403,129206576603281),(1404,8892371093253319475216),(1405,1058460275534569670),(1406,103366643802266),(1407,1040449725382910157),(1408,8855477612254001307846),(1409,1040432681274695830),(1410,13578244852258764619808),(1411,1711489362825216060),(1413,1040455772025569454),(1414,981868288160776225),(1415,1441184319573041169),(1416,8265082711149895884847),(1417,18136064235225958058344462),(1418,1040450824424702118),(1419,1040455773166624934),(1420,8523422700980582056135),(1421,8523413693780991590574),(1422,6862837375892594237487),(1423,15369691343),(1424,8412692696942356586638),(1425,1630414672719790122),(1426,1044962121573064870),(1427,76171182131347188388020378),(1428,6973085458485666381838),(1429,118210788769881),(1430,118211393167510),(1431,1040450824827379878),(1432,71335035919336430667890831),(1433,129207784546474),(1434,8892398125847945208020),(1435,927828394320977935),(1436,13577312602188029493265),(1437,102815075917974),(1438,1914091971288039472),(1439,7600896314770914394139),(1440,8855274911783164182555),(1441,12987070831177165439005),(1442,1085496717980573866),(1443,12322934001327489499150),(1444,133052987965608),(1445,837768498281513018),(1446,96768768688283),(1447,9298240006267967332527),(1448,131957033410728),(1449,810742502202261534),(1450,64987511270063823201181838),(1451,14362091553),(1452,1094503917571063974),(1453,1094503917638443174),(1454,102816753819818),(1455,101716571013289),(1456,121510666354899),(1457,1139539913509134509),(1458,842269349196808334),(1459,1080977166776803345),(1460,1135026963334570077),(1461,981868288160776281),(1462,8264979100320718872634),(1463,1860030631871332366),(1465,12322906976431257542726),(1466,100953939941889617062133774),(1467,103366643679391),(1468,1094495120403939471),(1469,1135028616763613340),(1470,8633787863964255625246),(1471,7969961829223346978968),(1472,1026944424327389329),(1473,12416573609),(1474,8892141388778314014750),(1475,8043492043707663343646),(1476,12765628834750780792858),(1477,990912328639144093),(1478,131957033476281),(1479,13355929156955920621615),(1480,8043492053604476100638),(1481,1094503917571219657),(1482,8523233530552564129959),(1483,1067482319471370445),(1485,8892393620047616409769),(1486,123159664853081),(1487,72544072590563283458965672),(1488,711652310518538270),(1489,1080981022584717456),(1490,9298212923638247186507),(1491,12322780866295170981919),(1492,968374536943952026),(1493,11812593830),(1494,129208119705630),(1495,15771877406),(1496,968376736504078478),(1497,102816149790879),(1498,9298167934925336166493),(1499,1080977172481187921),(1500,927841581950820367),(1501,12987016787981637378080),(1502,119861331779735),(1503,1135040711928217778),(1504,4612208486565456117789),(1505,73450914556265487358607560),(1507,9298086833846011830353),(1508,37782916841612276182507549),(1509,15772459234),(1510,851281496925184150),(1511,8486475169637231820950),(1512,11812593819),(1513,1080990919329906854),(1514,824246703410593945),(1515,8265069165717538734161),(1516,1013406134097330321),(1517,9298240006267967209642),(1518,1058472370632253582),(1519,8634098664021563957402),(1520,129206173646957),(1521,12765628834200420999194),(1522,13355924648408021327914),(1523,4612208486017445126173),(1524,968375087236792473),(1525,9298253512116429856951),(1526,623995230677291748065262600361),(1527,8412728729038313152669),(1528,124806650757288),(1529,8412557571359201657000),(1530,1089984369185923153),(1531,111613048217770),(1532,1099011914909573335),(1533,123615100178952994213257234),(1534,129207314825403),(1535,1085463728873414798),(1536,1094478076094898346),(1537,102816283967549),(1539,7932924197298468274200),(1540,1135036313881682090),(1541,134702725243058),(1542,1040432681274720431),(1543,69823878640316744065187990),(1545,127004197077022),(1546,8523364137141049614495),(1547,8375664084311025746090),(1548,133605361377451),(1549,2213861516815712436238),(1550,810742502202212376),(1551,927840490828922958),(1552,981870484633411611),(1553,86446239585456102966550542),(1554,38884340828257813667862648739894386702),(1555,8265123242997524987979),(1556,264946977058585753522872246294),(1557,96768768655403),(1558,1089984362675576847),(1559,1053944579600277547),(1560,711654509138894875),(1561,6862891406993494630427),(1562,225322920576877649162462814222),(1563,1008905284121591904),(1564,126455918198952),(1565,264946673646399610962649014289),(1566,8966144560948835467414),(1567,1441214007192444960),(1568,1094495120404390089),(1569,9298253517066849444023),(1570,8265069139324829949967),(1571,2066247023032222793745),(1572,1080965627274182828),(1574,126454441639969),(1575,1099011913835569335),(1576,27808651491857247890653210),(1577,94907429095759373452927002),(1578,32341200910650578378809378),(1579,8744693534779314937998),(1580,6936696433977169379421),(1581,824246703410585745),(1582,122408351372412926619615298),(1583,175928370495513),(1585,139104664117426),(1589,134702725243035),(1590,1094492369813168186),(1591,123315045737123898500644930)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd4c19283b30729 0x95c22d84e70d82 0x1e9c5d581070a96 0x1f0c3b381b109de) (w 0x1bfc23287bb08be 0x1f2c2d187bd08ea 0xe560fc87c70b3e 0x77415f82af0499)) (q (w 0x31540f081910a2e 0x1dfc1ca874d171e 0x76c39b87bf0f2a 0x254448d884700be) (w 0x160431488bd0c42 0x2d5c181862311e2 0x168c3de859f0f96 0x116a0eec1f90f8e))) (q (q (w 0x9b408482d30aca 0x11d43dd86ff03ba 0x23c42c0845f08ca 0xc0c310862312a2) (w 0x1d9c2cf87cb03b6 0x1f242d187bd16ae 0x77602f81f90f8e 0x17b42bc857713cd)) (q (w 0x8e41f787c2849b 0x2a64282439583ba 0xfbe42389510586 0x13be02d83670745) (w 0x12c450883a90f4e 0xc040ca857f18ba 0xfbc310865d018e 0x8f411d81e10d82)))) (q (q (q (w 0x1dfc1ca874d0482 0x76c39b87bf0f2a 0x1eec22f81dd00be 0x1ef45ab824d08ca) (w 0x1f1c2cf87cb0b46 0xd422d405f83f2 0x17c136810905a6 0x119423a87bb0dfe)) (q (w 0x167c3e5824d08be 0x168c3de8b570ece 0x17e0fc87c70f92 0x17c16a82dd18d9) (w 0x167c3e587670f92 0x143202fc1f90f8e 0x2ce20edc52506b6 0x101c1f941dd8496))) (q (q (w 0x247c33741f98ac2 0x11411a435b91e2 0xfbe3298444872b 0x207c09c451594c2) (w 0x262453d86208a2f 0x150e23387548a3f 0x230a2a3c0ef0581 0xf941d1454b88ce)) (q (w 0x3d42d343e5903a 0x153e43c822681eb 0x159623280f906b5 0x10da2c0c8970541) (w 0x23a42b2459198ba 0xd5451a456581f2 0x82c10b850c8bdb 0xf561ea83d88bf3))))) (q (q (q (q (w 0x2bb21ecc1e1057d 0x24e16182bf0126 0x20a301c0ad105d 0x74c51946138082) (w 0x19be1aa88ca8c63 0x14f2339c179025d 0xa3414f46858afa 0x14c43f4687850e)) (q (w 0x1b7e235835a8d57 0x9ca39bc355131d 0x185c16142738356 0x146230bc1e1110e) (w 0x29723a6c2e905da 0xc94273475183e2 0x4ec43c822a8f7f 0x1f161ad85dc8f83))) (q (q (w 0x213612080491145 0x25c242cc23503c5 0x9c09848a18482 0x22e6232858c916b) (w 0x78a475c049114d 0x904475493996ca 0x1afc1d886ca91d7 0x3c4200493f96ce)) (q (w 0x19be026866e8803 0x1b5a4bbcbb90e29 0x14c09d498f8562 0x94c0d58234938f) (w 0xbbc1758c3693cf 0x28de07b84369467 0x1fda200c4670801 0x1344b84a3d927a)))) (q (q (q (w 0xd544f94a5d8482 0x1b3c23286c293e7 0x29ee5c8872c94db 0x1f5a549c45f0261) (w 0x21d254cc70b01e2 0x2b3e1f18aa1917e 0x12ba577c3ef1435 0x11d41264b0988be)) (q (w 0x2d5e2f28a1a9673 0x145e31080eb0a2d 0x1bf232fc3b30cbd 0xa925b3c7a901e6) (w 0x8a418281a50552 0xc0c11182c296e3 0x184a111c6290c36 0x104097461384b2))) (q (q (w 0x2e6623a870c9723 0x87a145c28b0345 0x3e43b04bb985aa 0x3016021812a978b) (w 0xe425c8c2f51721 0x2940954c118066 0x71c1524c4b8906 0x2aae15a8aaa98c3)) (q (w 0x9322e3c5c70165 0x61c1154c6588ca 0x9a45f44c678312 0xe403f4c698566) (w 0x3046608812e98db 0x2542d685d301f9 0x3f61f18774812b 0x16b60b2816b0d65)))))) (q (q (q (q (q (w 0x1ed22e9c4651005 0x307a638c7b30a26 0x3a2639c6fd05d2 0x3fc0a04c75814a) (w 0x31de0b286fc8283 0x1f3c39c8797109d 0x1fc43d0884e98f3 0x118431b484f8e82)) (q (w 0x6d60e381b498f7 0x31f640484650fa9 0xad4630cc6101cd 0x320607d85b098ff) (w 0x23e2352c1e10d49 0x119c22245c58b8a 0x78433e8a349907 0x82e10581a28cfb))) (q (q (w 0x54c5abcb570cb1 0x3c453841539906 0x6cc5e94c8386aa 0x1e403a83908367) (w 0x1e340f0880480eb 0x1e4443f872c990b 0x2d5e5ab8a38990f 0x32263be80530e2d)) (q (w 0x1e32589c1e11625 0x14444dd4b1d963a 0x5a437549bb83b2 0x5740b486d29917) (w 0x323e3f981a2991b 0x68a648c4350db9 0x8441894c938fa2 0x10d43774c9593fe)))) (q (q (q (w 0x326621a86d8992f 0x1c3c3dc80531435 0x32441d8882c9937 0x324625284ad095e) (w 0x32763d4804d0d85 0x1b0c64e82450451 0x31c42c74c9d8fae 0x194c5c44c9f8f72)) (q (w 0x310a651c1391943 0x321c3ed4c43898e 0x32962708426990f 0x329e3c880f90fb5) (w 0x1262654c8490961 0x3e435d4cab870a 0x4ec09b80490d86 0x207c32e8ca8995b))) (q (q (w 0x1edc1d986cc9953 0x32c6029891c995f 0x32ce3c881e11011 0x21745a88ae31139) (w 0xcbc58f8ad11602 0x2b8e1928ae490bb 0x1432572c4d709c5 0xecc5b7494d929a)) (q (w 0xcbc2124b518cba 0x32d60fb850e96df 0x14c64480f90f51 0x1f4a65bc13b026e) (w 0x111a200c7070802 0x32e621184270682 0x2a3a65dc32f10c1 0x2db43c04cbd865a))))) (q (q (q (q (w 0x1be4078878096db 0x3942048288997f 0xa2605c8be90846 0x31a415281af0345) (w 0x20bc3804cc18172 0x73c2724cc393de 0x226c1134cc5835e 0x331e38281a29137)) (q (w 0x332635983bf0e15 0x23ca665c9950fad 0x4340a348f381fe 0xe1c62b4ccd80ae) (w 0x522298c5330a62 0x7a62bc0570176 0x217a00fc0e718c2 0x24f461e4c6180ca))) (q (q (w 0x82667c3f1021a 0xd2e03e80830696 0x33460a2802b0291 0x30b43664cd38176) (w 0x87610e838e985b 0xdd21c7c4d709b9 0x5bc5044375849e 0x28261338adc89bb)) (q (w 0x146a56ec28d1799 0x564475451b831a 0x2f360ac8c4691d7 0x31520a7c14f1905) (w 0x6645f6418f831e 0x311e263855a97db 0x286228dc4d30a35 0x59413e4a1985ba)))) (q (q (q (w 0xf7618d83dc84fb 0x1b22108c2110345 0x31560f08c85048a 0x2f6a641c0f30e1d) (w 0x3cc3e94bdb8436 0x6ac4874cd58e0e 0x335e0d88bd2921f 0x2a72547c325151d)) (q (w 0x26bc4e44cd991aa 0x9ca357c3f10d5e 0x72442e42738332 0x115a42ecad1162e) (w 0x3fc0a24cdb87e2 0xdee1bd832299bb 0x180a66fc43f0511 0x1a245124ce18bca))) (q (q (w 0x33961f889dd19c7 0x18342fa80010351 0x2e3a000c18b0bce 0x6ec00084cd09a2) (w 0xb0c115820104f2 0x60f088870d4a 0x178446d89910c0a 0x1a920c5c0f90bba)) (q (w 0x235c5c441bb84c2 0x3cc23383e304f3 0x179e0798b8889a3 0x17d6029818b0d55) (w 0x296246bc1e70345 0x2eaa4a6c369129a 0x2d345bc4ce78356 0x81a5bccc190466))))))) (q (q (q (q (q (q (w 0x90c112420780b2 0x33a60b486d8844b 0x1324675ca09177d 0x214a676c26d141a) (w 0x4dc392485384da 0x33be25686690bca 0x522678c8bd1775 0x33ce0a680b500c6)) (q (w 0xb2a339c0390ce5 0x2e43e142cb85aa 0x17602e8a0099eb 0x2b7a500c2dd0f1d) (w 0xec45b94adf820e 0x33e625285a499ef 0x68c0d5822f0cd5 0xb4c17582ef0056))) (q (q (w 0x8be13681f11802 0x107c47783cb0741 0x16c1b3845d08b6 0x33ee05d87c28797) (w 0x33ec67ec8531001 0x1c941588bcc99ff 0x160a680c6e70d8e 0x90c1d880530bb6)) (q (w 0x26604c8a928bb7 0x32425682f10072 0xf2c2e688bd0802 0x21d43d886250c52) (w 0x1b9c39282b10bb6 0x2b405f8d010fd6 0x33e40f18cff19fa 0x33fe20087249527)))) (q (q (q (w 0x44467f80ad19f9 0x2a4e549810b020a 0x239619488e50645 0x2a4e25288251525) (w 0x323436882f116ed 0x2a4c0a6816502d2 0x7645944a9399f2 0x2a4a594c2d3059e)) (q (w 0x1bc2549ccfd19ea 0xc0a67fc10b020a 0x2a4c3ff485590aa 0x20bc41088749527) (w 0x1c9437387d30562 0x176c3d84d038f12 0x34043f587250796 0x33e467d80bf1a06))) (q (q (w 0x33d40568a9303c6 0x176e41988748797 0x12c467ac2b11541 0x33ee25288250dce) (w 0x1e243e9854b0e0d 0x20540f18cfb02da 0x20cc49a83028a97 0x116c22f84af0cd2)) (q (w 0x205449f854b0206 0x52c02b8065005e 0xeec63d4103828a 0x2bc25884ad0b66) (w 0x21041db814b886a 0x2c443a8629117a 0x1b9c39287d30562 0x1cf43ce87e9104a))))) (q (q (q (q (w 0x152e0f184a51a06 0x97400c8ab31721 0x16c0bc803900fe 0x20563f583a91092) (w 0x1994334857d0bb5 0x1ec22edc2430962 0x1c1c2ed83b1102a 0x19960f1824304fe)) (q (w 0x1ff432b82230c2d 0x205457b844d126a 0x1e241d484a71092 0x15fc34785408c2f) (w 0x1ec2347c2430af6 0xf9c34783b10c2e 0x1994214805f0846 0x1e2439287d301f2))) (q (q (w 0x40c0f182430a96 0x185e67c8a930796 0x117c244893511a5 0xd9c65887b08ccb) (w 0x90c332845b06a6 0x1ec41d8868e902b 0x108c21283eb11ca 0x1c9440a842900be)) (q (w 0xf2c08186170fd6 0x40e54981e319f2 0x1c945ea809f0d61 0x5340b5815d02d2) (w 0x1d2081c103013f 0x9745598323042e 0xe84194808300fe 0xec442487b102f2)))) (q (q (q (w 0x20042ed84170752 0x1c1c07f854b0f86 0xcc12187d304fe 0x1e243f5802b004a) (w 0x2a4c67c81e30206 0x1f0c1f8880080eb 0x90c03a866508ae 0x78c54981030066)) (q (w 0x27dc3d8407599f2 0x1a3c12ec3a90762 0x1d608181e300ea 0xf2e214842300bd) (w 0x105e07f80b50da1 0x524392454b8e4a 0x5740b2814d0a96 0x40c015807502d2))) (q (q (w 0x22443e140758ffe 0x1ac2081c07500c6 0x9b4400454b8172 0x23e230bc1f105a6) (w 0xb5404c46658b82 0xe418080c9095a 0xac42e686210cba 0x1b9c2ef881f1952)) (q (w 0x2b405c8401026e 0xfdc0618cb88133 0x193c2e483e90166 0x1c04885b30006) (w 0xf9c2f2882f10fe 0x129425689fb0cd2 0xde4575464f81f2 0x207c1dd86210c6e)))))) (q (q (q (q (q (w 0x161240ac1371086 0x1a6c276837909e2 0x198434b88f91066 0x2c40a585a70cd2) (w 0x3e41588815015e 0x13b600b81a28297 0xe40bc8b9100fe 0x210c65483a900b2)) (q (w 0x5e45c844f1826e 0x1d4c0d586c71872 0xc14154857d054a 0x16163e1880118d2) (w 0x5e45c884ed00f9 0x8e412586c70072 0x199402a44ed8fd6 0x12c424f83b10776))) (q (q (w 0x13b42c28629117a 0x1e741108045000e 0x1f0c4008c690fd2 0x1642768584893f) (w 0x21fc40f8ca90c42 0x1b9c63484f1093e 0x119c23087070296 0x264327845f08c6)) (q (w 0x1f0c2c387d301f2 0x1fa43ce873d1002 0x24d41fe40998fd6 0x2e422f84890dce) (w 0x1fac1f88c3d08b2 0x1542e085ae8297 0x92412382d7000e 0x20bc43f83e30496)))) (q (q (q (w 0x179432e83050602 0x113432c88d51066 0x164363405581f2 0x1c1c315824b09da) (w 0x15422f84a708ce 0x2e463483cb07ce 0x2642bd857f104a 0x1cf43f4814b0fa6)) (q (w 0x1f0c40087890e4a 0x40c30b8221094a 0x2d3204cc07519f2 0x251c58281038472) (w 0x12c433486631066 0x15fc081862a8297 0x1d412e814b0af6 0x4a204cc0990062))) (q (q (w 0x574378414b82f2 0x57438d425d82ca 0x129e2448458893f 0x23fc276c15d0e49) (w 0x13c604c8075029a 0x3fc0b281690da1 0x26427884ed19e6 0x6403f407580ea)) (q (w 0x161616d83fc89e3 0x2f3a03ac0750ffd 0x26641fa831b0806 0x2ea405d806510a6) (w 0xfd63e187251122 0x68a2e0c0351061 0x2094200461784a2 0x7c442980ad0172))))) (q (q (q (q (w 0x33b416782d305e2 0xfd4252880104da 0x167c67543f58f86 0x9b416981f30992) (w 0x19862cf88028803 0x1194332c2dd0499 0x1d43c486610d2f 0x19a21fac3f50cc3)) (q (w 0x1d4e256864f19c2 0x11a418385490a19 0x339a183c1f506d2 0x3024195446984aa) (w 0xfd43e9432b83ea 0x1526063859087eb 0x200422c83f10f85 0x199440143f587ea))) (q (q (w 0x33b440ac7890b23 0xfd640083f508be 0xfd4418c59f00e9 0x21064bc839e87eb) (w 0xc44f5859f177d 0xfd403a826d1406 0x1f4a424c4c91002 0x1f4a330c8490cc2)) (q (w 0x33ba2e9c8150ba6 0x269c05680b9104a 0x115c672845f090a 0xfc4086893d0066) (w 0x198407584a50f86 0x19861fa88010992 0xbe40cc8b5d13b5 0xc408289051296)))) (q (q (q (w 0x2056136859f0066 0xc428685230ba5 0x200433088150066 0x2a0240ac07507ea) (w 0x2054019802b0062 0x2056330807507ea 0x102c4e485451031 0xfc422b84a30636)) (q (w 0x143429185250f86 0xcc0158031020e 0x198403a83f5094a 0x1ac21fac8151002) (w 0x1c6a251c16b02d2 0x105a291c7271712 0xac0a4816502d2 0x27c1fa4417829a))) (q (q (w 0x27c20b84ec813f 0x1a2424c409f87ea 0x105e0ae872287eb 0xb02277c3d109dd) (w 0x18a430d830110b6 0x205613083d88cc3 0x8d411b81cb11ad 0x212626a8bca904b)) (q (w 0x15642738b8d0545 0x434578485b962e 0x24d60f882d291af 0x265a4a5c2391755) (w 0x265e1e088e707da 0x180643a82430c01 0x241a540cae51601 0x241e5d8826d0216)))))))) (q (q (q (q (q (q (q (w 0x162a549c24b0c55 0x132a572c1d91806 0x2bae42e85c306ca 0x1a24512863d0eb1) (w 0x98e1da826295ef 0x1d943b986b90ec2 0x1ac2580c7750ef2 0x18743c04b5d82c6)) (q (w 0x2dc02e461d8faa 0x5840b386b2971b 0x2d765ae86d09723 0x20425e5c2e71329) (w 0x2f2c3c84c039632 0x302637c878b0f1a 0xc8a61cc33f0841 0x16dc17f4c7b8fe6))) (q (q (w 0x32a6085862e8b6f 0x38c073828f0155 0x235422687688157 0x24b40f14cb18c42) (w 0x2d765c88b5c9973 0x8cc0f182430ee9 0x32cc3374ce18472 0x202436787b90fb6)) (q (w 0x1ee45c487da8cdf 0x320c3ed4ce59012 0x25d64ba82c29907 0x232a665cccb0fa9) (w 0x332a675c35503c2 0x23c448f8ce5089a 0x192c0df85ea99df 0x2a7c07681fb09a6)))) (q (q (q (w 0xc042c683fb07d2 0x1ca42898bc887d3 0x1c7c38d87270de2 0x62404b83e887f7) (w 0x24c41618cef0582 0x207c31088f111b6 0x308461183e98bba 0x54435944d387f6)) (q (w 0x3e422645eb82b2 0x194e41786530c97 0x1b7412582b11431 0x286663887b50d7e) (w 0x1fb440282dd1455 0xd5447886210e7e 0x27542ee881f061a 0x26524eac82f0ca6))) (q (q (w 0x298436486cb05ba 0x196446a85e50d46 0x2b421183e70c96 0x26824eac0f913aa) (w 0xb741fe463f8c7e 0x2f3e05d8bce9793 0x12ba1eec3dd1955 0x1b4a655c7e702d6)) (q (w 0x1eaa5e4c7211792 0x5743f0449f893e 0x2b432b866099e7 0x33ee0ae871e99f3) (w 0x2e22680ccf30e4d 0x1bdc31080f311aa 0x7643308ce1153e 0x314402280ad0cae))))) (q (q (q (q (w 0xb742698c29146a 0x134e1aa83fb1862 0x235435189950ee9 0xd546188c5099c3) (w 0x1c7c0a887009a07 0x341e0f081e29a0b 0x3142684c1550da1 0x342e1aa80f305c2)) (q (w 0x332a686c0b719b9 0x1344654d0f85ba 0x1f5c2f687289a23 0x2dc0a086ba8bdb) (w 0x78a689cce902d6 0x1a242504d1584a2 0x345e52984c70716 0x297268cc1e11a15))) (q (q (w 0x340a68dc1e105ba 0x9843e24d0383c2 0x14c0a88c250d56 0x30c468187270e12) (w 0x23a41ad47c585ba 0xc6418d8498984b 0x34760b68d0c9a07 0x1eac16e83fd0dba)) (q (w 0x347e2d1849d08be 0x112a690c1e114b9 0x7841ec8505149e 0x254446a884706aa) (w 0xf6434b87e087b3 0xf6616e8a9f0c42 0xecc0268b51095d 0x2d465d48010949f)))) (q (q (q (w 0x334c0084d238236 0x348e2d1849d1a46 0x90426e86970d89 0x117c69181e307b2) (w 0xf6668f85a3093a 0x117c1ec824d0f99 0x1b121ecc2dd0b46 0x128e25186e302ce)) (q (w 0x343626e814d1a1a 0xf662d1849d07b2 0x12641c58a530665 0x2ec2118425080a) (w 0x168c0088d1f9a06 0x90433743d987b2 0x19be15d8bc70d9e 0x1de422580bb1535))) (q (q (w 0x1b3c655865d11aa 0x1ee41aa87e7178e 0x32ac3674a9b89ba 0x1de2655c7e7178e) (w 0x117c54d88091a3e 0xf643ed85a3093a 0x2a6e12687aa87b3 0x1c8268fcca114c1)) (q (w 0x88c43f4d238d2e 0x192c32c86570bca 0x33ec3e6422381f2 0x131c1c583f49a4b) (w 0x23a42af43f594a6 0x188c4238c2491d3 0x233c5304c258c42 0x33e45c44d278766)))))) (q (q (q (q (q (w 0x3e43f0876b1852 0x348c54d824d19f3 0x184c5a94d2385ba 0xe14321839b008a) (w 0xc9422584990caa 0x109455583e7080a 0x1c5405c8c690846 0x12743938bc906aa)) (q (w 0x348c24f8889029a 0x95c1ce4b5388be 0x7843ef81e31793 0x5741aa8c510ed6) (w 0x127c5a98cf301f2 0x117c16e8d231112 0x3e41e4864a96a7 0x76416e87250793))) (q (q (w 0x12641c583810a1a 0xfd44e483e7080a 0xf64681845f16a6 0x33ec3324b538b46) (w 0x168c22f8b530f9a 0x13046714b5387b2 0x1de448c85d299c7 0x1aac02281e304ae)) (q (w 0x339432c85e5190e 0x57469386cf0576 0x1ee439687db01f2 0x200a48cc45f0fce) (w 0x168c48c8c8787ea 0x327a1eccb5307b2 0x5dc50c491985ba 0x1c6c3b28cd302ea)))) (q (q (q (w 0x2c0615d8b009433 0x2c045a9c4b719a5 0x33866708b889603 0xb7407981630d92) (w 0xdee49e837a99e7 0xdec1f38a830ee5 0x33cc37b848d0922 0x534669877505ba)) (q (w 0x117c1ec8a191602 0x12342488b189603 0xf9c37b893d0842 0xd542898a830d42) (w 0x117c3ba82dd0ee6 0x2c660bb8cd28d43 0x117c50c86a11602 0xf9c1bd4b0187b2))) (q (q (w 0x123424882dd1506 0x2c041fd87290e4e 0xfee1ec845f1432 0x183420882750ae5) (w 0x98404b83e70abe 0xb0c160864b03be 0x20cc2dd88d514fe 0x246416e86ad0d46)) (q (w 0x117c3d687b50f66 0x134c364409781f2 0x4d42f583e914c2 0x5542a541df81f2) (w 0xcb44ea842502b2 0x157426a8323066e 0xb042c682610ac6 0x196446a85bb0d46))))) (q (q (q (q (w 0x12441bd83e70c96 0xf6422f81df091a 0x26920efc2dd01f2 0x2fc4013892b18d2) (w 0x164129892d09f6 0x12d425b8bab06ea 0x1f140f185ff0362 0x32e21f4c45f16f6)) (q (w 0x2b409e804500a6 0x1354138832d084a 0x163413085630aba 0x17742dd86a30582) (w 0x33bc32c88d503b2 0xdec1f3864b0792 0x77c1f4848d0922 0x4d41ec845f05ba))) (q (q (w 0xfec04b86a101f2 0x2dec5e7409787b2 0x77c0b88cdc83bf 0x26d42c641df8176) (w 0x16ec35182dd0582 0x3e4325865911aa 0x1dc40ef83c98e4a 0x13243448a2507ce)) (q (w 0xa8a04bc45f012e 0x78c15480ad0362 0x5444ef89ef04c2 0x308438082c10c3a) (w 0x2a2a151c2dd0576 0x2e437081550562 0xa8c138832d084a 0x1da43e98b530e3e)))) (q (q (q (w 0x1ab441985e50b76 0x25c3e887d71a1e 0xf642d283d908be 0xf9c1a985bc812f) (w 0x2f9c2bc8a8a8547 0x19645d7883302a2 0x1c1c1f3875503be 0x2dec68b89c90ee2)) (q (w 0xa8a1f4c09708be 0x289c151c9e50a22 0x1fcc3ff82dd14a6 0xa8c1bd43fb88be) (w 0x20ba151c45f14a6 0x108c05680b9189a 0x179446a844d07ce 0x1fa451586ad0d46))) (q (q (w 0x309407c873d0f3a 0x77c19b8baf01f2 0xa8c3b887eb04e2 0x123424883fb08be) (w 0x77e1ec809707d2 0x10940ce829d177d 0x131c19685371152 0xb740ef42a394a6)) (q (w 0x13b462b86c683bf 0x1f7c2e9816b029a 0x77c1fa82bb0ee2 0x13545df41df812e) (w 0x55c64843e98342 0xfee3d5871b0dba 0x78c10b80811939 0xd3c1a48609005e))))))) (q (q (q (q (q (q (w 0x163c29b883b0d5a 0x87419681a50362 0x1d6445485110716 0x1da43e98a5315ee) (w 0x1f4422f82dd111e 0x25e1ec809703be 0x2e220efc06313f9 0x15921a7c99511c2)) (q (w 0x1572269c5dd11b6 0x196426085bb0376 0x3e41aa8b890cfa 0x152e5be87288377) (w 0x22ec056813d0e59 0x6c449682a7008a 0xb040f182610ef2 0x17942dd81d91966))) (q (q (w 0x33941aa865918a2 0x345c64189311012 0x1ee43ed82bb08be 0x554329413d812e) (w 0x2e405d86ef0e5a 0xf9c2128779015a 0x1244138837b065a 0x1fec22f813d091a)) (q (w 0x28d209ec0970fb6 0x1de22b2c15d1452 0x5bc33781e31752 0xd542b2872d01fe) (w 0x1f9c3dc83b11012 0x2dc37745d38fb6 0xf8c02b81690286 0x174c55e865d1956)))) (q (q (q (w 0xd542b2872d01fe 0x1f9c1fa83b11012 0x1ee422f813d093a 0xf6404b880d0fb6) (w 0x12cc04bc0971006 0xf660a88d08827b 0x1eac68e849f0499 0x156415345d385ba)) (q (w 0x93467c87208c1b 0x282c3b5461d85ba 0x6c412b8c2a8cdf 0x6ec1aa81e318a2) (w 0x6ee39087e101f2 0x9840d28b1303c5 0x37c5f482a51606 0x2e140418085008a))) (q (q (w 0x15cc0dd815d0e4e 0x222433780b918d2 0x169416e861d029a 0x127422f85d31a3a) (w 0xfd424c838d070a 0x4f4681840b088e 0x33ec12640df812e 0x37c3e682dd1a3a)) (q (w 0x340c24e845f088e 0x37e09e80970816 0xf220ddc16d19b9 0x2ef43e981bb0992) (w 0x111c2648a2507ce 0x5b4518850c8377 0xe362058447016e 0xe343ef84ed0b21))))) (q (q (q (q (w 0x6ec1c0838b08be 0x1264681849d08be 0x37c09e80970816 0x6ee552872681bf) (w 0x2ec448811b0291 0xf262898736871b 0x13b63d483b10fad 0x278a2c8c5ed1009)) (q (w 0x27e451a45d386aa 0x347439645ed82ba 0x1ee440483550bda 0x111c64387db0fce) (w 0x340c24e842908be 0x4f406f80970816 0xac40f08974812f 0x1b743d982db02c2))) (q (q (w 0x2a3206fcb670dfa 0x1c6a09ec4230176 0x1afa2f6c7a90ca6 0x25a30ec71b02b2) (w 0x195c2a146538b42 0x2ac416183e70c36 0x1ecc06f82db03c2 0x1eac3d48b670dfa)) (q (w 0x1bdc2f3877281bf 0x1bda2a1c8d50ed2 0x1dc22f3c76b02ca 0x14b424d8319179e) (w 0x135c520467d8992 0x25a350c4d50336 0x11454247378b3e 0x2ec1c68355084a)))) (q (q (q (w 0x1f4c22f87710ffa 0xc4496473d8f62 0x78c48687651752 0x13443b540df81be) (w 0x13463ba86f70ee6 0x18360d8860d0bfd 0x324438182db0cc1 0x113446a86570cba)) (q (w 0x61402b889101d6 0x2ec2118cd307ce 0xb6c62847c589a2 0x309c0f0888f81e6) (w 0x176a45dc7e10e06 0x230c38588e18d1e 0x5cc4c988bb127e 0x134430681e319a6))) (q (q (w 0x37c3e28ab1016e 0x2dc30681e282e7 0x1b8412187691562 0xb6c1d883fd1186) (w 0x5cc38087cd0fae 0x334c2f340df81be 0x19f406f8173829a 0x1cdc329809708be)) (q (w 0x109405d876481bf 0x19f63d78ab3065a 0x1dac1aa8ac107c5 0x1b923e2c7750ee6) (w 0x1f7456782b11a3a 0x78c1968ab318f6 0x1f1405d860d084a 0x125c24a837b08be)))))) (q (q (q (q (q (w 0xc942ec84249187 0x197432184ab102e 0xd542258abd0caa 0x1dd43b9876b0762) (w 0x117c461814d19a6 0x125c24a837b07ce 0x2ec3b445d98cfa 0x1f44559832d084a)) (q (w 0x37c39b86530bb2 0x1cf406f45d9812e 0x1764264813d07ce 0x15fc02a40df8576) (w 0x108c1f3864f0446 0xff43b286dd0172 0x1c6c24f87b505b6 0x1eb43c987350dfa))) (q (q (w 0xb6c67c40558f56 0x1ba209ec7030e42 0x23545c487090b0a 0xc02111cc910cba) (w 0xf8c38582db0afe 0x196446a88330cba 0x108c1f3844d13f6 0x134409e82230172)) (q (w 0x544390413d9862 0x152111c25d0e06 0x1da202ac223027a 0x290c45e80ad0cc2) (w 0xb6c61083b107c6 0x1c043e6871f0fae 0x1cdc11180550f52 0x15606f865308be)))) (q (q (q (w 0x1c845598cbd1851 0x117c3ee87ab0fc2 0x17b465e8ab2827b 0x6ea12ec45f0f5e) (w 0x2b5463d41bb8c96 0x197464883e30172 0x9743e281bb11aa 0x12541bd83e7027a)) (q (w 0x4f622f8097092e 0xc943ef88170ffd 0x2b432a84250c86 0x3e41aa8c291712) (w 0x4f43d887250ffa 0x18b4371413d88be 0x1c845598155065a 0x1c5212ec7dd0ed6))) (q (q (w 0x109405c849582ba 0x105c6468ab3065a 0x5743ef425d84ba 0x4f412e84d18e4a) (w 0x15406f8653012e 0xe740f140558e6e 0x97611c8243027b 0x20cc4a387d3160a)) (q (w 0xf8c33486630ed2 0x1f343eb8cfb0762 0x37c39b80550f52 0x198202ac45f0ca6) (w 0xff432b86d30172 0x1c9c38a82db1712 0x8d206fcc310de2 0x1654529458584ae))))) (q (q (q (q (w 0xe2c296849a8bb3 0x2b9a2f6ca53098e 0x20c43b8464b8632 0xec4394464f8bb2) (w 0x7d40f146538e36 0x17642d087de8cfb 0x1543278055012e 0x2a1c4f74055812e)) (q (w 0xb160f082c48c9f 0x131c39ec32d1615 0x20c661882c08f8b 0x3ec5a38aaf1551) (w 0x1c9c291835516e6 0xec40dd830d0e22 0x12b42a1865c8377 0xbfa291c5e70eca))) (q (q (w 0xaa411888330472 0x2c0c0d8865903b2 0x2e43ef8b8918a2 0x309c07982db03c6) (w 0x1c0c45d876b088e 0x117c32587e10f56 0x150e02a84b30816 0xb6c25688bd0cc1)) (q (w 0x179e5b386fd18ee 0x22ee3fe8aa71331 0x2c0c306806316a9 0x12ac32e88d51176) (w 0x2e4214805d127e 0x2e2439f87528c1b 0x37c32e830d11aa 0x88c61884ad13f6)))) (q (q (q (w 0x148c05c85e70c1a 0x15c35940df8852 0x293c07580f31122 0x9fa306c3551712) (w 0x1cfe38488050486 0x12b432e88d50c19 0x278443d8c508c1b 0x5245ea804501d6)) (q (w 0xd5405c860d029a 0x9e4256460d83c2 0x1cfc30682231862 0x2e42f380df03c6) (w 0x10a422f85430a46 0x102c32584470e6e 0x1dc206fc0550966 0x148e3ef827980ea))) (q (q (w 0x12cc39b80df0bda 0x26206fc055012e 0xaa43b480b91606 0x19a40f188330602) (w 0xb6c51084ad0486 0x1f3438087d702ca 0x12cc325844701be 0x154205842908be)) (q (w 0x2f5c46540998e6e 0x1eac1c6804500ae 0x1c840aa85f481bf 0x78c12181e101be) (w 0x309c3b587df1256 0x37e37187ab0fc2 0xd0406f8b930fbd 0x1f8c559883d069a))))))))) (q (q (q (q (q (q (q (q (w 0x124c39b80550fba 0x37e04b8099092e 0x16ac26281890a09 0x2c31c80fb0c22) (w 0x205c5548b890612 0x197448d88d512a2 0xd541d889e10956 0x2e3b987650eea)) (q (w 0x24ac2568aa103c5 0x1b743d881690562 0x24ac03a40fb8f6a 0x234c15e890a8a87) (w 0x24fc25189fb0956 0x11402b83e71326 0x117c05d838d134e 0x1aac0dd8590871b))) (q (q (w 0x19742f2891b11aa 0xe3464684ad0cd2 0x3ec2a181e308be 0xcdc1a683410016) (w 0x10a422f8447063a 0x1064540400b8816 0x20f426a893d0fd6 0x124c39b80550016)) (q (w 0x37c04b8099092e 0x111c5c982788017 0x294c3f540fb8816 0x2c07d883d09b2) (w 0x124c39b805501be 0x2e04b8099092e 0x1f4c0f1892b0ed1 0x2c3437082b1159e)))) (q (q (q (w 0x2acc41e834d0682 0x1f443d487cd0fae 0x26424984970016 0x15404b845f0e6e) (w 0x15649581e28017 0x281204bc98f0609 0x145204cca0304da 0x1be438b86bb01e2)) (q (w 0x127206fc77d0f16 0x13042e940fb8b46 0xcde4a88a250377 0x302454186a307ce) (w 0x1e4437c878d05ce 0x1bda1c6c77d0f16 0x1de43b987751796 0x263c180862311e2))) (q (q (w 0x277c1ad8622892f 0x1bac3948a990562 0x14c59444ab8e16 0x327c2c780eb0a96) (w 0xc0c31188f106b6 0x326a1adc4ab0486 0x1c3c404872d07de 0x1ac21adc35b0f72)) (q (w 0xfbe0b081631952 0x1b4467f862f1721 0x1bc21f7c13507de 0xf661ec86d302c2) (w 0x334c24b82d516ed 0x1bdc17387788957 0x125e22f84970a2b 0x6c435b868713e9))))) (q (q (q (q (w 0xd6c2b84543920a 0x9b448282d50a86 0xe345bd84ab092e 0x12dc22f800b01f6) (w 0x31ac5df435b893a 0x125c1368ced1406 0x3ec1c6835b0992 0xf621adc45f0016)) (q (w 0xe3424e835b07de 0xd6e22f800b01f6 0x5d424bc0b71675 0x150e25b849c82eb) (w 0x1d943bc8ce10ee5 0x163c07886f68b1f 0x117c28ac5150e2a 0x109427085808b1f))) (q (q (w 0x163c13680b9054e 0x163e24e8175087e 0x13243b88beb0511 0xd6c21f85430b1e) (w 0x127407d800b071a 0x54438a435b88be 0x25845e5438d8dee 0x1e4437c878d0ba6)) (q (w 0x2dfa2c7c77d0f16 0x5d428a44ab8956 0x2ac41f741758956 0x313c2a18175071a) (w 0x1a2421c84c10b1e 0x3ec1ad84050822 0x5d624e800b08be 0x1e221adc40514a1)))) (q (q (q (w 0x2a8c0ba8d170016 0xd6c250838b0702 0x5d45bd849d1a2e 0xd6e0ec889a82eb) (w 0xe721c6c1510e1d 0x15c418187690472 0x20cc24e8b7b187e 0x1c041738ccb0d5a)) (q (w 0xfbe3eb845f0fb6 0x58438f84970dc1 0xfbc3e9449782a2 0x1e0407d8543092e) (w 0x3ee0ba87010016 0x5d407d8d170fa5 0x2024222872c81f7 0x30fa0bac7b90e1e))) (q (q (w 0xd5452743ef91a2 0x78c35d8783092f 0x4224ec77d0f16 0x12ae5a8849d120e) (w 0x1456681840b088d 0x12ac3c089070ed1 0x534005845f02de 0x12ae07d85a30236)) (q (w 0x185a2a1c3b31491 0x1d841ce846918d2 0x60e0c187510f0e 0x95c3a8839d0ec1) (w 0x168c091800b0306 0x3da0c1c4ab01f6 0x32dc09c84370162 0x19a441985e5060a)))))) (q (q (q (q (q (w 0x326415882e3095a 0x32243c186d9049a 0x1ccc3c2877b0e2e 0x2b409d87148ae3) (w 0x156430384230b72 0x78c11c8377044e 0x14d45cd81a286ef 0x9b4350837703d6)) (q (w 0xb4416781d904d6 0x117c1ee8b37093a 0x46c091814d0016 0x12ac0f180fb0b46) (w 0xc14076811886ef 0x23542f788330d46 0x63426684c50cb2 0x1dcc1aa89e90896))) (q (q (w 0x2dfc3b283e7131e 0xb4416781d904da 0x117c1bb81790ae2 0x46c091814d0016) (w 0x12ac0f180fb0b46 0x2b1c3b440ed8306 0x2c07681838f02 0x3b607d811b0246)) (q (w 0x48c00587510ec1 0x145406980dd1606 0x34e07680fb0b46 0x181c45e84ad0ed5) (w 0x89c12086b881bb 0x2b1c06e82d103b2 0x78c214845f093a 0x34c0f18b370306)))) (q (q (q (w 0x2c076851502f2 0x168c08d8123029a 0x1de2069c4ab01f6 0x46c0698791158e) (w 0x34e07d800b0246 0x112c5c480470129 0x197448d88d5072e 0x11e1aa83b3095e)) (q (w 0x4d402384dd0d75 0x2563bd8733022a 0x150c35d8bc90ec1 0x1e0c22f80950e2e) (w 0x2563c583550b46 0x5ac38b8b8d0d75 0x1e0c04a8ce902ba 0x2c07d85a30efa))) (q (q (w 0x37608088fe812b 0x1c6438880470d69 0xd543b940478e4e 0x1d9402386b90a86) (w 0x45422f80ed8ed6 0x168c069809501ba 0x305a08dc00b01f6 0x2e45f589b303e2)) (q (w 0x9b40d882a70cd6 0x46e04a811b0307 0x30da0c6c1ad1755 0x117c0c688fb049a) (w 0x1d4417682e905aa 0x2542d1811b04ae 0x105c61b411b81f6 0xba4176818d0346))))) (q (q (q (q (w 0x46c44482570ea2 0x168c069809501ba 0x60c3b4409581f6 0x25400587810237) (w 0x117c2d1849c812b 0x1de4126876a831b 0x2ddc48382d5059f 0x2ca40758d1e86ef)) (q (w 0x1c84076824104da 0x2cdc3d587e10d8a 0x3004075835a87bb 0x2a6c12082d51652) (w 0x9b459b871b0d7e 0x4e465086c886b7 0xb5412644179a4e 0x105c0758ac7093b))) (q (q (w 0x11e59b835b008e 0x1ee440484970d9d 0x78c1ee80ed008e 0x6342d1811506ee) (w 0x34c07d800b08be 0x315c3b04047812a 0x96412d8b4a81db 0x2d2c15a8cc0831b)) (q (w 0x184a12ccc690f0e 0x12641c2838b1662 0x65c02081290826 0x1e1c634818d04b2) (w 0xb543b08ca301d6 0x1c5c6448571049a 0x11c069845f01da 0x1df43c5809503c6)))) (q (q (q (w 0x3ec2d187830f22 0xf9c54240418016 0x1daa04ac423084a 0x4e3bc85a30026) (w 0x2fb412d81d100f9 0xbb416981a3005a 0x29d408f82e9024e 0x3ec009826d07d2)) (q (w 0x4e020804701a6 0x1e043b4849d14e9 0x1f6c2d187cd0083 0x4e005845f0026) (w 0x1e0c0ae8d130e2d 0x51405b84a2808f 0x168c3b540ed89ba 0x168c08080ec824f))) (q (q (w 0x125407d80d30026 0x2c2d18047024e 0x256a076c0fb0026 0x2fb40e5888903a2) (w 0xbb416981a3120e 0xfa453a811f05d2 0x34c02380ed04da 0x2c07d85a30026)) (q (w 0x1002069c7710027 0x3ec3c480d3020a 0x1dc2069c0130016 0x34c3c480998132) (w 0x4c26486890016 0x34e080895c8027 0x174c2c489c30a35 0x23544a389850d46))))))) (q (q (q (q (q (q (w 0x2a0c22582e50caa 0xdea076c51306aa 0x49e246849117de 0x1a2c35182051591) (w 0x144c33f8951117a 0x338c2e9418d8762 0xf9c0938783031a 0x1e2c3c8878d01da)) (q (w 0x63622f87870efa 0x81632a89850ba5 0x1dcc1aa844b0eea 0x117c26087650ef2) (w 0x45c3a8425987ce 0xd6e13888a9035a 0x3b63f780ed0fe5 0x9643b2877906b6))) (q (q (w 0x60c259837b07ce 0x60e248848d08be 0x89c41f862105fd 0x7444ad8993166e) (w 0x7645f682a91892 0x48c0f182d30346 0x41416a82e905da 0x109412c80bb14ea)) (q (w 0x9c4093832d0ab2 0x48e0c184d517de 0x48c0c1873d04e1 0x117c3b2877901da) (w 0x12340918a2507ce 0x280c04d8a7481db 0x6342d2812301da 0x3b600580fb0026)))) (q (q (q (w 0x1402091c11f1269 0x49e3dc87b318e2 0x1da20c1c3ef1329 0x6c1a8418d94ea) (w 0xea41da84f70d86 0xba417685a91926 0x1d3c121818d05aa 0x2fbc138832d0236)) (q (w 0x1f543ed87d108be 0x241c67d401b8fae 0x6c3e687690082 0x1ea43c087db08be) (w 0x4c07d800b01da 0x4c3a887888027 0x1dc200dc00b01f6 0x106264809b1406))) (q (q (w 0x1e24020801b0131 0x2c00984c90d12 0x9b40918a748027 0x4c1fa87888037) (w 0x2b2c3c440418016 0x1e2415180128133 0x2fbc13887610132 0x1e1c00980fb0922)) (q (w 0x3a2020c0410016 0x6c2ac8b7f003a 0x2c9c1698bf1182e 0x47c174812505da) (w 0xc8c25b80dd0ea2 0x12442d18849135e 0x4c0f980fb091a 0xe2c1c089148037))))) (q (q (q (q (w 0x2660ae83e2803b 0x10142088c4f0ee1 0x6c1fa801d0932 0x2bda00dc0410026) (w 0x37626386a10f8a 0x3b636381590e49 0x6c00980dd0ee1 0x414676401b8b46)) (q (w 0x4c07d801b1886 0x102c4e4401b8082 0x26438a40dd880a 0x2663b287750ed6) (w 0x12641c583811545 0x4c1fa8d0301ba 0x10142088c4e8027 0x10400d801281bb))) (q (q (w 0x6e00587608027 0x1df438b8c8902a5 0x3ee2ec80128083 0x2b8a08dc5a10025) (w 0x4438a411f816e 0x197446a84450247 0x5942cf877507c6 0x1d9437b876b0ee6)) (q (w 0x46c009845f0ed2 0x112c08f8446824b 0x246c46a8abd16e6 0xd541d883e30cba) (w 0x4c2d085ec823f 0x1ad2092c1250ee2 0x1f8a0c6c6f102c6 0x1daa12cc70b02ca)))) (q (q (q (w 0x5345bb82a3892a 0x78c21485da86a3 0xec432e8751157a 0x443ba809906aa) (w 0x1da43b2876b0ee6 0x6c178845f14a6 0x16542cf81250926 0xd4204cc7710026)) (q (w 0x124c04c801b05e2 0x1d4200dc013024a 0xd5404a409985e2 0xd465c38726824b) (w 0xf8c3c48bc90f19 0x11140f188d50cba 0x1e2c38b80df0082 0x10637c81650efa))) (q (q (w 0x47c32e840b1579 0x1042cf878d07c6 0x16843c1864b02ca 0x6c009845f0df2) (w 0x1e2c3c0877d06aa 0x18b467440418016 0x197404f84af065a 0x1e2206fc3b1157a)) (q (w 0x1b641588acf00aa 0x37c220834d0682 0x1e0c2cf80470f1a 0xd5402084931566) (w 0x1e1c3c0877d0f16 0x6c009800b08be 0x1b7467a83fa8083 0x166448240478f6a)))))) (q (q (q (q (q (w 0x6c009804104da 0x10407d87888083 0x208461f400b8016 0x37e05d885280ab) (w 0x14c07dc2d5114d 0x1f8c3908a750486 0x11c42980ad00ea 0x214a023c0df03c6)) (q (w 0x37c11180470172 0x46c2f6849b003a 0x4c2cf80dd08be 0x7600d800b0082) (w 0x2c00e82f114e9 0x632005c0130036 0x2fbc44e40138bd6 0x9844b3401b84e2))) (q (q (w 0x6c458182a70552 0x10611981e2803b 0x1be2023c3550a05 0x1e043be878b15de) (w 0x4dc4178c3281bb 0x46e025813a81bf 0xe6208fc0490275 0xe4095418d951e)) (q (w 0x93c12981a2869b 0x12c12588a686b7 0xdee015814486ef 0x1fdc00dc47f0035) (w 0x10b4219863687bb 0x21fc4108a8a87c7 0xfd611c813c87df 0x8a21fdc303187e)))) (q (q (q (w 0x6940d8875d185a 0x1efc1cc44018eee 0x13ac20087b7185a 0x20fc48d894703ba) (w 0x2fd43db86210c4e 0x33420eec6cd0496 0x200419784250976 0x102e3e487770176)) (q (w 0x104e3e48b190eed 0x105e3e48cd30eed 0x78c200891314ad 0xc0c31081dd107e) (w 0x202c2098417029a 0x1ddc05d88010b46 0x202a200c40b0f92 0x104e125840b8b46))) (q (q (w 0x1d74222c2430815 0x2ec20986cd17b2 0x203a209c7c90eee 0x1c3417384958b42) (w 0x100420b8171092f 0x6e40d444018826 0xa9c2fb89b317e6 0x8a40d285b1054a)) (q (w 0x2b405780b1107e 0x9041828bcd0c42 0x132a209c1590092 0x2fcc0e58631121e) (w 0x6c458182a71366 0x1266022893a882f 0x2eac0f88239125a 0x78c0d88417015a))))) (q (q (q (q (w 0x1fdc37682b10826 0x56440087430f46 0x104e200872b0eee 0x7c4109802b05a1) (w 0xacc15a8b49104a 0x1fdc0d88b031756 0x1f2440087770172 0xc0c0ee840a8937)) (q (w 0xcbc24d875d0482 0x5ec05c8203092e 0x1b340ac88010826 0x100439587770f92) (w 0x29842dc866083bb 0x24dc19780ef0f6e 0x5ec05c82030e1a 0x1ddc3e481591002))) (q (q (w 0x102e3c784010e56 0x207c3108a8b0929 0x1e3c200872b02b2 0x295a24bc6ed0562) (w 0x69452b449d8362 0x188441f82290957 0x1d74024824112aa 0x1cac0ac8801093a)) (q (w 0x1ddc37682b10802 0xd9c4d1449d8d9a 0x20bc3db80450fb2 0x12de056811b0276) (w 0x1e3c2058497093a 0x1b340ac880103ba 0x776200872b0f92 0x125c24e84b70f1d)))) (q (q (q (w 0x1b340ac88010826 0x102e200872b0f92 0x92c5fa88c70609 0x1edc40582a90096) (w 0xcb419785a3003e 0x2e421f8203064a 0x1b340ac81dd0816 0x1cac3bb87c91002)) (q (w 0x286c3ec41dd8802 0x12fc1ee89b70e1a 0x207c48d83990752 0x5fc200872b0fee) (w 0xcb4192843f03ba 0x2e4101832f0f6e 0x102e3e488010eee 0x20042d1825d1015))) (q (q (w 0x41409744138eee 0xa2401d83dd092f 0xaa416a878f181e 0x10fc1828303153e) (w 0x5fc2d0880f0172 0x1ddc40087c903ba 0x295a144c4130fee 0x2e440081b10936)) (q (w 0x188224dc7c90eee 0x1d7402982890816 0x80c19787b70936 0x1f2440087770172) (w 0x29aa144c4010e56 0x2f4c5f984cb05da 0x2332205c2a714ae 0x102c25f81a50752)))))))) (q (q (q (q (q (q (w 0xa240a8870d07ba 0x104c24d875d00a6 0xc9419785a30f6e 0x2e421f82031556) (w 0x1f2440087f702fe 0x774200872b0eee 0x102e22289568513 0x55419787b700a6)) (q (w 0x1f2415884010e56 0x20040d8875d034a 0x222c3db44138eee 0xe92222c04500a6) (w 0x1114205449b80b6 0x6940d8875d0826 0x1cac0aa81dd1002 0xa2437682b10802))) (q (q (w 0x1a1c054440b8eee 0x4e4075812b025e 0xb5424b878e8827 0x207c31083011516) (w 0x1684021880f0826 0xf7425f8439135e 0x77440087f702fa 0xac4200872b02aa)) (q (w 0x1ddc3e482890dda 0x10f456a43dd8816 0x286c05687d9136e 0x1f2440087f70276) (w 0x1252209c4010e56 0x1004395815513be 0xebc19344958562 0x1edc1a983970736)))) (q (q (q (w 0x16cc575845b0c76 0x3ac04680b10fb2 0x4e409d8a1b0826 0x1254310881f1236) (w 0x1d0c3d183dd0e1a 0xa2437681551002 0x202c3e484010e56 0x63409d43278b46)) (q (w 0x78a1d7c81f1236 0x188443a83dd9756 0x1cc21c87b7075e 0xc9c1d48b81079e) (w 0x1fdc02285a31016 0x1004395815503ba 0x1f2414486ed0562 0x8e442c40738816))) (q (q (w 0xebc310830510ea 0x2e041e784390f6e 0x168c193880b0752 0x1cac0aa81dd0fee) (w 0xa2437682b10802 0xa26039840b0f92 0x14c222832f0f6d 0x2f4c0fa84ca864f)) (q (w 0x279c496823504ae 0x1cc144832703c6 0x1f2440087770816 0x1ce0ee84010e56) (w 0x11402989230f6d 0xa261fc864883bb 0x4e4006808d0165 0x1712193c13b0452))))) (q (q (q (q (w 0xe6c19383af06e2 0xc9419787b700a6 0x109440f883f1236 0x1bb418280b90c42) (w 0x1fd440084350afe 0x5743e484290f46 0x1cc3f2872b0eee 0xdc60298398864f)) (q (w 0xfe61d58463095d 0x4e2200c1e714ad 0x72c139440b81de 0x1bb4158893a84e7) (w 0x2b405c872b191a 0x1cc3f28b03182a 0x8e449680450f92 0x1ddc40081b10462))) (q (q (w 0x1cac646893a8827 0x1ddc05680bb0172 0x2b0a222c0730fca 0xc1431586290af6) (w 0x202c366816b077e 0xa145a48251049e 0xaa422282a70396 0x8c402282390826)) (q (w 0x1f2403987e5125a 0x104e3bb88010362 0x1fdc15a841714ad 0x1ddc40081b1054a) (w 0x105c2008b48882f 0xa9415382850826 0x10063bb88010362 0x1edc02582570d99)))) (q (q (q (w 0x268c158893b19ae 0x323413984cb0472 0x2eac01a872b0dda 0x2e401681f103ea) (w 0x104c20080ad0176 0x1ddc40087c90362 0x4ea139c0730fca 0x104e02484018a9e)) (q (w 0x5a439580b50dd9 0x1cc3f2877702ba 0x1cac05d87c8882f 0x132c42e44958eee) (w 0x1edc02289a306d2 0x9cc3ae849500a6 0x1edc3e483d11002 0x1254139875d00a6))) (q (q (w 0x10cc2168326892f 0x9cc3ae80730fca 0x10ce168878e885b 0x1d7424b81dd1001) (w 0x125e3e4849504e6 0x12c440582430859 0xcbc1d283a907a2 0x1d7403987e500b6)) (q (w 0x2e4376813504e6 0x207c32e87770f92 0x105c05684970276 0x10d4258449d892a) (w 0x3241408436896f 0x1d0c1588c5f088a 0x177c2e682730eba 0x4ec40f84350c42)))))) (q (q (q (q (w 0x105c24b8495015a 0x1f243bb80b90dda 0x11163fa80730fca 0x18d41ff82b10191) (w 0xeac21a84ad088a 0x12743db84b7075a 0x1cc3f287a30fea 0x1ddc3e480b90dda)) (q (w 0x207c32e85df0b9a 0x105c05684970276 0x1f62222c801092a 0x27dc1fb846111ca) (w 0x317431b880f124e 0x12b41d48caf077a 0x2e4376842d0962 0x1f943bb87a30fee))) (q (q (w 0x6542da813500e6 0x2f3445181bd04f6 0x90420981fd0e86 0x207c32e87f511d6) (w 0x111436680490276 0x105c05682730eba 0x12c20fec7c9092a 0xc4418a83b9064e)) (q (w 0x4ec40f865d03fa 0x111436682410092 0x2b420b8495026a 0x9cc3ae80730fca) (w 0x340de8acc83fb 0x4e41148227011a 0x9ec2f286090276 0x1f2442f8800837b)))) (q (q (q (w 0x1edc13dc1fd0fee 0xc0c0de804500a6 0x1d0c3d187f5060a 0x19a441982730eba) (w 0xc4603987e50962 0x200402d885f0f91 0x90436681fd0fee 0xee6139875d062b)) (q (w 0xa0406683390029 0x172405982ab0602 0x169c00185bf0232 0xdc409c808d001e) (w 0xee43db8053138e 0x246c1888241047a 0x197441985e50ba2 0x1e8c3fa84b10cd2))) (q (q (w 0x1d7403987e50e86 0x167c407400f84e6 0x16c2066c2e3002b 0xc462f289c7011a) (w 0x8ac0ec82bd0865 0x33421b8311001a 0x1e8c3fa830105aa 0x182407580530e86)) (q (w 0x9cc3ae85e5138e 0x31bc12640cd8f6e 0x1e8c3fa8015057b 0x1fd42da80730fca) (w 0x1d7411d823d0e86 0x33415682fb04e6 0x1f9400787b7075a 0xcd80e6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,60153936233631115725027925917840916494),(1,1805979736741134342),(5,1094496220117393614),(7,1089919493704253471),(8,1491103),(9,86871888756769),(10,16242319484),(13,73148535509391543813988509),(14,571983612963129055019895357466),(15,534850550051491076043279876240),(32,96768432914478),(35,267427390608980068933149515790),(42,1292595219489218592),(46,788217356233130129),(47,214),(57,1982689),(58,131956831871073),(69,123615100291544634567647238),(73,777456570030584210928213245992),(74,534855082268526168386226962446),(75,1441251946517626912),(76,139100771704989),(77,16443482301),(78,931039717146520359992090361896),(79,15436537953),(80,212523165492200682788326650029407069528578917757329434),(85,65289816399338940839149704),(98,1441220603993825312),(99,175930249486368),(102,71950956242167564550664956792763834395),(105,968376734893449369),(110,38884340952089902338576044580126580750),(111,86445058993852977741291542),(118,126454441574433),(122,117570471193471488694116358),(123,122407096840658888262115334),(125,6973085450238590894094),(126,106394327382951212628959264),(129,96218677207089),(135,986391685037899935),(139,1026924631440031901),(140,14315123789751940145186),(141,10551893412126692392977),(143,10551749296938616537105),(145,1490974),(146,534855082268593722931198681102),(147,896344759624742151614636867626),(158,127005875372078),(160,716158662683574417),(165,56825306493165181198278796),(167,34156102417216046910119953),(169,32342344752912628957028366),(175,1094477526070509718),(185,1008924524702564385),(186,7018337715373039016012984512905307),(193,37783101309053561758670880),(197,86744375570441421967319054),(198,100953275899579284265820174),(199,3947900501788400681007),(200,264939117896970052222503477282),(202,14905419600110310195234),(211,13960339638),(212,161630893957126),(217,8855477611151536537768),(218,126455515504777),(219,1035927981598785678),(221,109416162059945487457017935),(222,589385676195802809921743210661550512922638),(235,70124486732194071539032209),(237,1085496716705767594),(238,73148535450835391130886159),(239,96218006151325),(241,1425454),(242,1342130966160048171),(252,1094498968896454834),(254,1982615),(255,990912325283471514),(257,1013428126947156118),(258,104878927046553096636031055),(259,129204428857489),(260,14698569910),(261,1026919682966642856),(264,1067478468093370536),(270,138554573168781),(273,123155906789409),(274,1360149213027319846),(278,100067437764751),(279,9335147001363360571567),(287,1657386792527454249),(294,563003285909766176),(300,1080987066341130273),(302,127005874855985),(305,37783101309046414865858577),(306,168228769128466),(312,1026944424931295389),(313,1982639),(316,16108011617),(317,16242040974),(318,563003285641297949),(319,3579078226248215167005),(321,128150416794022560659816468),(324,3689749680743579713554),(325,1103507265045233832),(337,123157517418529),(350,1010196854678518964972008472608),(354,11585037195888675905562),(357,842270998262923325),(359,9298167919527877640224),(367,4612194984562935668784),(387,132506923425967),(393,1094504467595583690),(394,133054798897199),(395,1085496717980950733),(403,73145841658678908444606511),(405,138554237534383),(410,12987070831177367158816),(411,68626507051319342068935786182552019023),(421,53198934889711963091353740),(422,8117288054694580748433),(423,309519165923766794971609792538),(424,8634058098081557733406),(427,102816149790865),(429,1026919682966675601),(431,1139539913509396685),(440,12322785372643577421855),(441,113811266068650),(442,11745468561),(443,34155069259910492203434001),(444,1441184319908610073),(445,87971601760399),(446,1292586425544015904),(454,1134992876326101023),(455,1094502817254269082),(458,96768768655375),(462,127005875372207),(471,1022603762376443580140264611854),(476,16242040881),(484,896306371543924372040243961903),(485,14094090329),(490,1085492868750647441),(492,86871888822305),(494,11812519982),(496,1080987069898670224),(497,123314123386405014953541657),(498,72543814313632103021019278),(500,138554774429874),(503,37782289436121743336136718),(506,127005874331694),(508,12986944727088460570656),(509,11806956639300933353504),(510,53332488454169),(512,14508844018487257410486286),(515,133605831123122),(517,10551803340134145040398),(521,14508844018487257410486289),(535,1445681871819456526),(539,14905419600110645796898),(545,1026944424662892697),(564,132503433502889),(571,851283146058317978),(581,1139536065151606984),(588,5276021033050491314198),(589,114363102445713),(591,1008919576832491553),(593,123155504037921),(595,1139531116342124698),(596,120960977551517),(597,1089973376687194151),(609,3309667),(610,2900067),(612,15705358563),(613,16242262243),(615,102816485294234),(616,126458870874145),(617,710651029405472784137509625887),(622,10671595665),(630,8855419053355559501905),(631,132505849684113),(632,62871558931738411075223692),(636,1080992019110232231),(637,131957033337000),(639,37783211944482009621430304),(651,1445740694684819470),(652,100067639132328),(654,1080990916444282979),(655,97023270681558898174058522),(656,13429788193594314162220),(657,16108011744),(662,1139544311555875029),(664,76171182140358783877128334),(665,1135039063399415980),(667,1135039063399170220),(669,1040432681274646678),(675,11584825526706189361181),(676,435582200874716521386603960117294832828448),(677,8855491084563197567006),(683,16443400371),(690,29319845736435871566487583),(692,129204361674911),(697,138554908508340),(704,9298253512116161364118),(705,15200626076826246447136),(706,1085463728604979342),(717,1094477526070542490),(723,1751936541212688390),(724,37783101309053563100954672),(725,1769950939722170374),(726,85771571437601),(727,14315123789751604543522),(728,1823994135250616326),(729,1842008533760098310),(730,15089887040847405711394),(731,202863922315312),(733,3547451),(734,37782916774058281973399612),(736,13960339627),(737,1040449725382910154),(739,1765424249612419078),(743,3514649),(744,3547417),(745,109412398870107956041179215),(746,73451135912689123112706255),(747,3416349),(749,4169401058206094319648),(753,932341340804694166),(754,3547423),(756,14647165183078376472610),(757,85771570913311),(759,3187043),(760,532377691032703401500782886926),(761,3186983),(762,32342123337929554871451679),(764,129206173704365),(765,262473513392659557448776220706),(767,1080990919330029743),(768,4169216388078565064718),(769,10552217703737335218207),(770,3481903),(772,3547439),(773,1094503917571219669),(778,1026942225773822109),(779,8892357563210970554536),(782,927828394321231905),(783,11585118278274758623261),(789,4169432579003828797472),(790,972895730301067417),(791,123705729695889),(793,133605428519127),(794,14942313105852063088706),(795,15052993570294320398402),(798,1026942225236975816),(799,309519165923712745178675937294),(801,3481935),(802,3514703),(806,102266997989527),(807,18136064262239308747087894),(808,73752592532275843088703636),(809,8855364983771751915550),(811,3514715),(813,1589839391898402848),(815,37782510941178462122401809),(816,129361814882669232803545114),(818,563003285909757984),(819,1441184320109936669),(821,1094477526137757862),(822,4169450593402606714912),(823,15033876513),(825,8117414155484147163281),(827,113813011087535),(828,2974017),(829,2973999),(830,15771983918),(834,1657386792527536176),(835,103916131229862),(836,133605831188693),(839,508955691529396256),(840,32342381650910976496189482),(841,8154447287659701821638),(843,563003285842649120),(844,24181431311140196295327758),(845,3449209),(846,23879015370781403396653070),(847,1292583126337929242),(850,94904624852840169098043423),(851,15089999657227509891106),(853,86441553765684210439553055),(855,4929207435027467398317500863725768),(859,102816284008621),(879,1032515441575152628214060523546),(905,1094503917570736158),(919,1139544311555645621),(931,118211460325577),(933,8966104026902922125513),(934,851283146125410461),(936,103366643802269),(938,12765561280206010277917),(939,119861331804371),(940,9298240006267967611082),(941,1657452763560935472),(943,73451099037217024275710150),(992,14206428078128464511811598),(1032,1094495120471548102),(1033,8264925050529462878257),(1034,11585361481450796834863),(1035,12322934001327489499206),(1036,1058466322915647630),(1037,125359158403281),(1038,113813011112078),(1039,3383583),(1040,2629919),(1041,1445673074652561430),(1043,12416630957),(1044,157783945510944),(1045,2213825479221526609942),(1046,1080987066072694873),(1047,10551947470165694996502),(1048,94906506713487256108621874),(1049,3547457),(1050,194067560792096),(1051,157783677075488),(1052,8264979067335235330075),(1053,1094503917638443206),(1054,1026940026482163865),(1055,3383599),(1056,8892357580805170086086),(1057,29319698112917294823981078),(1058,279803768724178316658479456278),(1059,3383611),(1061,8855148803293056737310),(1062,1734165097308804530193),(1063,594245071879327059109264850984),(1064,13893165238),(1066,2213825487468602114080),(1067,1058466873409683663),(1068,96768164479022),(1069,330794342172799683370721218246018749218966),(1070,8929305122594753274063),(1071,8523422700980246069390),(1072,8412692695292820635790),(1073,1026937277166215368),(1074,1058448728581857422),(1075,114363102486726),(1076,1026937277300465809),(1077,1035945575932575886),(1078,1058448728514674830),(1079,1139544311555612853),(1080,1094477526137757846),(1081,309519165923712734181814820878),(1082,1441214006924009504),(1083,8855419025868775497821),(1084,2482463),(1086,96722109052197495193927712),(1087,10551947470165694996494),(1088,10551974509357457203214),(1089,131952738099312),(1090,1040440377856114857),(1091,11142315338119512449038),(1092,123155906691105),(1094,1013397337400287374),(1095,3394610777814538207261),(1096,968374535870169230),(1097,1094498968695120022),(1098,1441220604195176496),(1099,1135040711928258738),(1100,118211527385238),(1101,14508844018487257410519054),(1103,1445688469694529562),(1104,2213820981119524413454),(1105,14508844000472858901004302),(1106,1044962122311065775),(1107,2213825479221526577166),(1108,127008761258150),(1109,1013428124329910414),(1110,968361891486449817),(1111,1094495120404332701),(1112,8412728729038447386839),(1113,10671562903),(1114,8117414163180929892500),(1115,932341340871843994),(1116,14020088509750865256508),(1118,3514721),(1119,2892097),(1120,1445708812874547232),(1122,2213825487468333629454),(1124,1044962122311000233),(1125,24181431311148993462222862),(1127,1292586425543950368),(1128,3121473),(1129,3579082729847909646368),(1130,3383643),(1131,120410416078998),(1132,1103513866007642316),(1133,3416379),(1134,2580767),(1135,86322065391674),(1136,508960089575907360),(1137,990912328437964954),(1139,1026944424327389391),(1140,94909679945346522674585626),(1142,1040432131183337622),(1143,1139536064883155144),(1144,3416445),(1145,113810192195741),(1146,15100985468),(1147,117659825176744),(1148,14315123807345938333762),(1149,1135006073687965820),(1150,123709622239385),(1151,96218006151322),(1152,133606032556210),(1153,16309330098),(1154,12617998514),(1155,1094492919501873311),(1156,102816283885727),(1160,96217939001494),(1161,102816082550934),(1163,1094504467595583658),(1165,3383631),(1166,34155733468823776722681870),(1167,3416411),(1168,1094503917571162290),(1170,2744607),(1171,13960339654),(1172,120960977617103),(1173,1044962120432017583),(1174,1040432130981970062),(1175,1040443126635159694),(1176,138548934582331),(1177,126454306676795),(1178,102816284008602),(1180,842268248410013742),(1181,2066251526631850164238),(1183,1080977169931051089),(1184,113812004274351),(1185,1035930179481075739),(1186,72543814295617704243101838),(1187,3481969),(1188,1135030266030686301),(1189,11745411121),(1190,76171182131336742020923534),(1191,1080987070167130256),(1192,3383659),(1193,94905289007684416478355482),(1194,1441182670238515217),(1195,2066251534878657216526),(1196,1013423729169260689),(1197,792727553399988360),(1198,968361341596418201),(1199,4612208486565724749856),(1201,1585388571379564576),(1202,102816753819802),(1204,119311374598343),(1205,247607957051759260403119570950),(1206,2170465435547780508135207559380998),(1207,11142315338119445266446),(1208,2213825487468602064910),(1209,131953073455153),(1211,927841589400035343),(1212,1085492868750647503),(1213,15772434587),(1214,15772434575),(1215,127008023118031),(1216,9335079442422691348680),(1217,132501755133982),(1218,3481963),(1219,32644945066126123295170586),(1220,103915594293390),(1221,96218677321870),(1222,96218408771726),(1223,12215058489),(1224,3416427),(1225,131951059410991),(1226,14020088508102268911676),(1227,73450656270314461604733078),(1228,1035946125889749142),(1229,972895730905194646),(1230,1013428127551529110),(1231,1094495120404332698),(1232,13577366650333239574576),(1233,1040449725315760270),(1235,8412710711340798935190),(1236,8412710711340798976150),(1237,1085485721589465289),(1238,1080963428250878096),(1239,1026944424662982860),(1240,100615380688935),(1242,133605830336563),(1243,1026944424931451080),(1244,8966158070098450620623),(1245,71635164107590728847581198),(1246,126456253759655),(1247,1035928531555958934),(1248,113812742299790),(1250,1094495120471548054),(1251,10551893420373096783894),(1252,8486475169637500305608),(1253,1058466322915647686),(1254,118211594494102),(1255,1080957378722119729),(1256,120410617782426),(1257,1094498968359362743),(1259,127007620407462),(1260,1292566082363932698),(1261,73450729886136926427529384),(1262,14765744338),(1263,1441220603993653277),(1265,13356005721448725102666),(1266,76171292834334579537576138),(1269,134702725243050),(1270,29319698112917294823981070),(1271,10551803340134145040406),(1272,1040449725517127830),(1273,104576695564622343550132250),(1274,1013413832088191132),(1275,13960339611),(1278,87971601817742),(1279,1094503917571096746),(1280,133053390233661),(1281,1099011914909311159),(1283,29319698112943136233275424),(1284,8966135536155247419546),(1286,1094503914618151066),(1287,1085494518957400233),(1288,1585320400450560032),(1289,126455716888743),(1290,1040428282691272873),(1291,34156139261164601313984526),(1294,2213875027614258954266),(1295,1094503916765667511),(1297,6863017556719449718934),(1298,1135040711928479954),(1299,76171292811814382176207058),(1302,1058470172011749578),(1303,1135011021960085660),(1305,9335061411529963667552),(1307,16617195810009183742623961019127652358),(1308,104576695564619044209549341),(1309,138554908508349),(1310,1876178),(1311,1135011021960126620),(1312,8560329705972183711912),(1313,29319845686869884500394006),(1314,1508759207657734176),(1315,29319845686895725909377038),(1317,3579082724901046706193),(1318,120410617757883),(1319,29319845682389375690997777),(1321,133606502392039),(1322,15839617250),(1323,1089973376687325334),(1324,129206576603278),(1325,1040450275608510671),(1326,2914855805465093472273),(1327,14020088505352482938909),(1328,10551893412126692425745),(1329,827009236169709322316370542671),(1330,8412701699742960402574),(1331,544757696257672149703024877708),(1332,66498742218954119836795020),(1334,9298140877039728304144),(1335,24181431311140196295327761),(1336,34155069322960886986653713),(1337,777500098112323837167787278395),(1338,133603280773303),(1339,1085496717980852429),(1340,1288108110657085466),(1341,9298140884736309698590),(1342,37783101309053012942479389),(1344,1080990919330308294),(1345,309519165923766794971811274812),(1347,157783945576480),(1348,2213861508018545573910),(1349,1441220604195176480),(1350,1094498968359354550),(1352,120960977658069),(1353,4169432579003828666385),(1354,1878069771875745852),(1355,13577366650333239771216),(1358,12765709898993713274909),(1359,1441220604195110944),(1365,65288746528717261354746001),(1366,846779546497949802),(1368,972895731106177177),(1370,1558361475654434842),(1371,1094498968963571890),(1372,2744641),(1373,1445708812606111776),(1375,1441205211099496473),(1378,8966135553749580988598),(1379,1094478076094898330),(1381,8966203116541158547657),(1384,1044962122311327951),(1385,824258249557745814),(1386,1040450275608436886),(1387,1058466323519676623),(1388,113813011087505),(1389,1040449725382910150),(1390,103916131229846),(1391,1026941125121343645),(1392,129207784571087),(1394,114854852747382799903588395),(1396,15089945614031377539106),(1398,3689605547961170067474),(1400,113810125045910),(1401,114363102478481),(1402,1026942225639629000),(1404,8892371093253319475216),(1405,1058460275534569670),(1406,103366643802266),(1407,1040449725382910157),(1409,1040432681274695830),(1410,13578244852258764619808),(1411,1711489362825216060),(1412,1585388571379499040),(1413,1040455772025569454),(1415,1441184319573041169),(1416,8265082711149895884847),(1418,1040450824424702118),(1419,1040455773166624934),(1420,1013428125940572305),(1421,8523413693780991590574),(1422,8855274904080005603375),(1423,15369691343),(1424,8412692696942356586638),(1425,1630414672719790122),(1426,1044962121573064870),(1428,56523849801454888566390798),(1429,118210788769881),(1430,118211393167510),(1431,1040450824827379878),(1433,129207784546474),(1434,8892398125847945208020),(1435,927828394320977935),(1436,563003283762053149),(1438,1914091971288039472),(1439,7600896314770914394139),(1440,8855274911783164182555),(1441,12987070831177165439005),(1442,1085496717980573866),(1444,133052987965608),(1446,96768768688283),(1447,9298240006267967332527),(1451,309517351944682983435171766286),(1452,1094503917571063974),(1453,1094503917638443174),(1454,85772108693537),(1455,101716571013289),(1456,121510666354899),(1457,1139539913509134509),(1458,842269349196808334),(1459,8043708243427744768027),(1460,1135026963334570077),(1461,981868288160776281),(1462,8265123232005697019962),(1463,1040450275608486038),(1464,792372905794208177751364730894),(1465,12322906976431257542726),(1466,100953939941889617062133774),(1468,1094495120404119727),(1471,7969961829223346978968),(1472,1026944424327389329),(1473,12416573609),(1476,12765628834750780792858),(1477,990912328639144093),(1479,13355929156955920621615),(1481,1094503917571219657),(1482,8523233530552564129959),(1483,1067482319471370445),(1484,1089956880120029277),(1486,123159664853081),(1487,72544072590563283458965672),(1488,711652310518538270),(1489,1080981022584717456),(1490,9298212923638247186507),(1491,12322780866295170981919),(1492,968374536943952026),(1493,11812593830),(1494,129208119705630),(1495,15771877406),(1496,968376736504078478),(1497,102816149790879),(1498,9298167934925336166493),(1499,1080977172481187921),(1500,8707655931444491026493),(1501,12987016787981637378080),(1503,1135040711928217778),(1504,4612208486565456117789),(1505,73450914556265487358607560),(1506,837769592356200475),(1507,9298086833846011830353),(1509,14020088508102268911645),(1510,252227419736555537),(1512,11812593819),(1513,1080990919329906854),(1515,8265069165717538734161),(1516,1013406134097330321),(1517,76171182140359338062487722),(1518,1058472370632253582),(1519,8634098664021563957402),(1520,129206173646957),(1521,12765628834200420999194),(1522,13355924648408021327914),(1524,968375087236792473),(1525,9298253512116429856951),(1526,76171292807286590339997865),(1527,8412728729038313152669),(1528,124806650757288),(1529,8412557571359201657000),(1531,111613048217770),(1532,1099011914909573335),(1533,123615100178952994213257234),(1534,129207314825403),(1535,1085463728873414798),(1536,1094478076094898346),(1537,601708682971479263127449272524),(1538,66498483964537087903039633),(1539,7932924197298468274200),(1541,134702725243058),(1542,1040432681274720431),(1543,69823878640316744065187990),(1544,584374197137547170308611612812),(1545,127004197077022),(1547,8375664084311025746090),(1548,133605361377451),(1549,2213861516815712436238),(1550,810742502202212376),(1551,927840490828922958),(1552,981870484633411611),(1553,86446239585456102966550542),(1555,8265123242997524987979),(1556,264946977058585753522872246294),(1559,1053944579600277547),(1560,711654509138894875),(1562,225322920576877649162462814222),(1564,972895731106586825),(1565,264946673646399610962649014289),(1566,8966144560948835467414),(1567,1441214007192444960),(1568,1094495120404390089),(1570,8265069139324829949967),(1571,1099011915513651410),(1572,1080965627274182828),(1573,66196547657538609962229900),(1575,1099011913835569335),(1577,94907429095759373452927002),(1578,594281947880267333963476230187),(1579,968374535937319057),(1580,6936696433977169379421),(1581,824246703410585745),(1582,122408351372412926619615298),(1583,175928370495513),(1584,8523422700980246143126),(1585,139104664117426),(1586,563003285842657312),(1587,166029410197518),(1588,1094492919233421465),(1590,7674566196924947480712),(1591,123315045737123898500644930),(1592,8855491110951476633678),(1593,62266653421680964301078556),(1594,65289853400915678606860424),(1596,539769061058762446553242501160),(1598,9298212975316300472413),(1599,7969817691493806317718),(1600,122407096840672632358789126),(1602,8855491099955487432747),(1604,7600896314764337471503),(1605,1080947480969617441),(1606,86871619936289),(1607,1080962878159519856),(1609,981883686357368922),(1610,1094503917571096749),(1611,1134990677303369817),(1612,837753100084912186),(1617,264946977058585738679398121486),(1618,8523418197380820164758),(1619,9298140900131283918875),(1622,708167595791243854139286085654),(1623,1089984369185792081),(1624,11843791580102031720474),(1625,9298212957725321977899),(1626,129207784521915),(1627,5801308950768048777592174132060182),(1628,1040432130646196270),(1629,69823878775441777262977166),(1631,8043618171433854951451),(1633,86446239585456102966550550),(1634,1040455771018895529),(1635,810742502202245148),(1636,8855139796093801996316),(1638,120407261962385),(1639,1094495120403980438),(1640,10738720918),(1641,118209782218911),(1642,1035947771532107803),(1643,8855477611151603654824),(1644,15237573604870793191453),(1645,1094495670428688586),(1647,68010010282037533673226393),(1651,100617126535337),(1653,264946674421302480245042307086),(1656,15827815375332908326944),(1659,100949475383920686996774982),(1662,1035930730914758806),(1663,102814739316764),(1664,1053965468711075873),(1666,981871590655082529),(1667,95664692748331),(1669,309517351981630540618521722909),(1670,1008924524702572577),(1672,24181431311148993462222865),(1674,132503030833198),(1676,309517351981630540618521763869),(1677,37782879822005744863281169),(1680,32341680530503392922173457),(1682,1008926173902356513),(1683,29319845682366284873023505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19a425685490029 0x1d0c3d187f5019a 0x1edc1d682730eba 0x33603987e5001e) (w 0x19d415685670139 0x203c6378c5d0b6a 0x1d0c3d187f50b3e 0x8f429c80730fca)) (q (w 0x12b4139875d0476 0x18a434d88bd013b 0x1edc1d680cd0c4a 0x33603987e5001e) (w 0x207c34d865d0139 0x14c06681390bbe 0x1edc1d682730eba 0x27603987e5001e))) (q (q (w 0x8a4046800d0b65 0x207c41f89c70272 0xabc35340cd80a6 0xc1418187430fea) (w 0x1fd42cf880f18de 0xc4603987e50f46 0x18840668c6f0029 0x1d0c3d187f50622)) (q (w 0x1edc1d682730eba 0x27403987e5001e 0x20cc0de8304819b 0x33425688d30cd2) (w 0x1fd43db8053013a 0x1cc3f287430f46 0x9ea04ec2730eba 0x234c18281bd008a)))) (q (q (q (w 0x12b433488330772 0x1f943a187a30fea 0x274139875d00e6 0x1f642328014819b) (w 0x1094376883d06b2 0x1f242e1832f0562 0x7f403987e50fee 0x33404e800f0752)) (q (w 0x33640083050e56 0x2cbc26581db0645 0x6940ec8403162e 0xcbc1148227084a) (w 0x1d743fb81dd13e2 0x20043e481fd04e6 0xea40668621107e 0xc54395809d001e))) (q (q (w 0x1cac139875d013a 0x10941978800801f 0x3c3e4842903fa 0x10c42158326813b) (w 0x9cc3ae80730fca 0x1f642328124819b 0x149c191880707d6 0x1cc3f287f70a5e)) (q (w 0xaf2092c1fd0846 0xacc2da8c0f1402 0x1fd43fb8b4904ea 0x1f943bb87430f46) (w 0x257a0edc1fd00e6 0x87c16a82ed1732 0x137c52b81eb0076 0x14c3bb81250aa2))))) (q (q (q (q (w 0x1b34395809d0f6e 0x15dc2bf875d0482 0x33411c8425065a 0x7f413980730fca) (w 0x3c3e488010852 0x13d415a81d6824b 0x76c00a41d7835e 0x75c218823b047a)) (q (w 0x1cc3f284350dda 0x9cc3ae82410d9a 0x200400780cd0472 0x49400a40cd8eee) (w 0x6f432340cd819a 0x18841b883050606 0x1fd421283af064a 0x10a40fe87430f46))) (q (q (w 0x9cc3ae80530f92 0xcd43ec41258e56 0x108c1d783eb0cba 0x14c0fe80730fca) (w 0x10a439582730eba 0x90436683d50f92 0x2743db83a9024a 0x334139875d001e)) (q (w 0x2f02007c0150fee 0x1bb40b6870d08ea 0x334421a857f0aee 0x3c0fe80730fca) (w 0x2aec4aa409d802a 0x9042558c1a819b 0x5bc37686cd0562 0x22440a2895d008a)))) (q (q (q (w 0x1f6423a810d0e1a 0x1f9416e8697049a 0x7f4139875d00e6 0x543c7800f0eee) (w 0x4040b78144802b 0x1f941738b388203 0x3184657412580e6 0xc1431488bd0962)) (q (w 0x1cc3f287f70562 0x90406986ed013a 0x49438681010d9a 0x54400859f101e) (w 0x9cc3ae81fd001e 0x6944ab400f8f92 0xc8c3768b2f0562 0x11457d883d0806))) (q (q (w 0x27c41978b6f0996 0xec43db885d10be 0x1fdc2ed87c90752 0x90c0fe80730fca) (w 0x9cc3ae800f1016 0xec45b787b6802b 0x1cc3f2868f0f92 0x202c0fe82730eba)) (q (w 0x3e00a8429001e 0x20cc18281bd0605 0x3240448136802b 0x18245b84089815e) (w 0x3c400409d9066 0x1c340a086cc801f 0x5940b5872b0dda 0x7f4007815d02d2)))))) (q (q (q (q (q (w 0x3a2007c0730fca 0x4ca039c12b1036 0x3a629b821d0436 0x40609580d90109) (w 0x66427d41258086 0xd1c1a089ca8283 0x5b6232844a82d7 0x68a0dec2051471)) (q (w 0x75e0f88b651316 0x8ca0edc1b109d1 0x30ec39041dd947e 0xda0fec6c50fc2) (w 0xd9c4fb85c100ce 0x3e434f887e840b 0x330c06f8780843b 0x87e125853e81bf))) (q (q (w 0x1a043568ae5024d 0x18fa113c7b918e2 0xd9422e427386aa 0x9ee2488c0484eb) (w 0x12b215ecba314d1 0xd54525431188ca 0xc9e41b8138862b 0x10ba06ecb6d01b9)) (q (w 0xcd6121887500a6 0x2c72116c22d0749 0xce6114822b18aa 0x25aa1a3c035074d) (w 0x70400282010502 0x32c18280890192 0xd5453740058276 0x1b2c40287b5127e)))) (q (q (q (w 0xd660a886668113 0x1f8a1b2cc011015 0x6c42d0837180ea 0xbac1778c8e875f) (w 0x323c14682a08773 0xef60d587f317e6 0xa84154851f13bd 0xb1c085872902a2)) (q (w 0x1c2c1d7880d01d6 0x202a163c3bd05da 0xef410682c70b36 0xb1c563880a858f) (w 0xb1c0188364875f 0xd9615282c7875e 0x8c45af8213191d 0x7c416383af851a))) (q (q (w 0xac57e436586ca 0xb1c0f88365046e 0x160028300858f 0x2a1a1b2c1cb1755) (w 0xa6c1b243bd85aa 0x97a1f5cc8f058e 0x7c45d5823700b2 0xb1c14d83eb0332)) (q (w 0x79c1d782cc87d7 0xb1c14d829907d6 0x6c43ff4299853e 0x9b440542998532) (w 0x341443e42998532 0x3e43c642c78f02 0x2ec3de43af8fae 0xd411943eb8ed6))))) (q (q (q (q (w 0x105e12a8a1487ef 0x2eea215c2d715d1 0x70c436442d9932 0x1aa119c1f30466) (w 0x47a035c3d512f2 0x90c42c411f82b2 0x20a4530442f8472 0x5641bb44338496)) (q (w 0x1b8c0aa872086ef 0x234445c4445991a 0x8dc0f144758606 0x125e121880c892b) (w 0x2e9a24eca7b0e41 0x11d2255c9c7124a 0x1ee43d587a90486 0x2f5c3f144758f6a))) (q (q (w 0x4144a444b7927e 0xec1a544bb8222 0xc5623283148077 0x1f9c3d58d190e05) (w 0x25243c187cd0fc2 0x3e40c58138899b 0x13a61768a748317 0x179443a81370e51)) (q (w 0x93c0f144f59066 0xe661da8398849f 0x13de0e289650345 0x14065e8807b13ed) (w 0xe92281cce70345 0x13e21bfc3a706fe 0x13a437e44df89be 0xaa415a827d17e2)))) (q (q (q (w 0x1ea41f88b8a89d3 0xb541fe845f08ca 0xac413e86fd14ea 0x138459544f9886a) (w 0x2e45df82a709d2 0x13e436e8c6917d2 0x1eac3dc87a7013e 0x13a62cf85a304da)) (q (w 0xb4a27cc9a300bd 0x313a28ac5c113ee 0x1ef42ea83ed081a 0xfa428a89790fbe) (w 0x313a28dc59f04da 0x17544bc840d0806 0x17c13683e90a2a 0x13a428d809f0b3e))) (q (q (w 0x318c5f543e98b46 0x1e9a201c26d0aba 0xae417785a50406 0x138453a828d0346) (w 0xa6c0e287af1406 0x20cc260822689d3 0x86c48b82ff17d6 0x29d40f582d50b26)) (q (w 0x68c2b182a904da 0x78c12184e90522 0xa6c0e287b111da 0xfa43da87af04da) (w 0x103421087a6844f 0x2efc2b984e10aa6 0x9b40ce8a750b26 0x6746058c1e833b))))))) (q (q (q (q (q (q (w 0x49a0cec1af04da 0x49e3da82250cf6 0x1c6c23581510305 0x60e088810b0f52) (w 0x1ee409381d905a6 0x1ed460f8c7305d6 0x1bf2093c2d50f66 0xbb416987b90306)) (q (w 0xb5409381eb05de 0x130426387b314ea 0x6943da826d1406 0x6740d881e3035e) (w 0x40c0f1412787d2 0x207c3108c3f0606 0x1bf438d8151026e 0xb4c07581050216))) (q (q (w 0x1872081c0ad04da 0x534016895b028e 0x284c12188550307 0xb240f881e3036a) (w 0x1ed416a810303b2 0x9b411382a1034a 0x9b448283e9024e 0x306407b87a8824f)) (q (w 0x1e4c38d80bf026e 0x1e9a07bc0ad0e6a 0x6a42fb80f70176 0x18844b88009103e) (w 0x78c61f824310aa 0x72c0e883650306 0x83460f81b9056a 0xa3408181d90592)))) (q (q (q (w 0x57c335890505aa 0xfa413687b5024e 0x100c27c84c88013 0xb401a80f78cd6) (w 0x2e402f410383ee 0x143407b412787b2 0xcc121853f0a22 0x2b407584f50d2a)) (q (w 0xac11b81e30216 0x19ac154826d05a6 0xc04411872881ef 0x414085812701ee) (w 0xaa408182d301d6 0xea453a82d50cd6 0x3de056826d0a2a 0x2c4461f8877095d))) (q (q (w 0x273c5e883cf03c6 0xc41d483030472 0x40e32e86210056 0xf3c5f485eb0e39) (w 0x12ba093c22307b2 0x1cb42d0872108ce 0x188c31486df117a 0x6765e881e28307)) (q (w 0x60c1818c3f0472 0x4dc3948cff0e3e 0x9b40938103103e 0x3ac1d48a7505aa) (w 0x1454088810b020a 0x3dc14d80ad04da 0x132420f89d28207 0x68a093c3a710d6))))) (q (q (q (q (w 0x13842ae8a0909b6 0xd41d38127035e 0x166c506820d005a 0x29d413680f70206) (w 0x13dc5f8890081ef 0x714136859b041a 0x164c5f54103851a 0x26f2093c26d0aba)) (q (w 0x49c2708bf10d6e 0x40c019802b074e 0xa9c15081c5051a 0x3de1368a7501ee) (w 0x1c7c37886df0e59 0x1884311881f0272 0xfa407b8008824f 0xa9c0818ac68013))) (q (q (w 0x2e0207bc26d0542 0x136410841039522 0x6d61f880be8307 0x2adc1f88ca50991) (w 0x7460be827a8373 0xea108c46b1a15 0x4d465b403b832e 0x56e0ad8d26844f)) (q (w 0x75a0c4c1890bf5 0x5e409241d78216 0x9ee42d89f0824b 0x9ea0ebc06303ad) (w 0x3e4000427b865e 0xa6e12084128003 0xb2617782eb17e1 0xe521b2c1111269)))) (q (q (q (w 0x3cc38143958472 0x112c0758c5887d3 0xd0c26f440388a2 0x103602686ca8687) (w 0x2202209c02b0075 0x1f6a269c2dd09a6 0x94099417582ea 0x17d43c841138226)) (q (w 0x1ee439688090fb6 0x13a615886d889bf 0x13d646481cf1429 0x1c6c3d480f90ef9) (w 0x145607c8be289ef 0x4e228dc46707f9 0x1f6a28fcc23197e 0x247c28a452f974a))) (q (q (w 0x53409782228a6b 0x1b145eb8a6e8a87 0xd5439087ab0fc6 0x15263e687ab0fc2) (w 0x153e59b89931135 0x2c409c8a370029 0xb8c2f2822700a6 0x1194188824d0cd2)) (q (w 0x1dec3c286d91932 0x15463c0877d0e66 0x159e394824b0d69 0x1c6c390891d0e51) (w 0x15ce62287208ae3 0x1ed22c4c4650f71 0x2a722c7c72900a6 0xb9c3c8459187ce)))))) (q (q (q (q (q (w 0x4b22c9c9310df2 0x16243d441138226 0x95612a8616825b 0x4ba2c4c067046d) (w 0x143a2cac1790086 0x2b7a0c1c5090306 0xf342e0459986ce 0x16ce12181e2879b)) (q (w 0x16b438181630d89 0x16e61b588ae82c7 0x31ba2dfc36b19b5 0xeb625684b1075a) (w 0x2ec2e2c2b10da5 0x173615482a117d2 0x2822eac0bb180d 0x219c4d540a18676))) (q (q (w 0xf6219dc32912f2 0x1a1417f45d985e2 0x1ab43548833128e 0x22240f088a08bb7) (w 0x19c02d81e30d6a 0x9c425f45df808a 0x175421f8997133a 0x53400981670da6)) (q (w 0x78412085df12e2 0x19c02d81e30d6a 0x2b6a2efc723008a 0xcbc52d840511ce) (w 0x17ae38987248bcf 0x2438b85930bbd 0x17ac38a87270726 0x26dc00582710916)))) (q (q (q (w 0x18f452d45df8e46 0x268c1d283c71036 0x17ae3918725065e 0x17ac2ef83c70e8d) (w 0x10f46018724878f 0x2c4db847b08f2 0xf1e38e8723078e 0x11ee39181510e09)) (q (w 0x1bdc35c814f0ee5 0xa3c071414f8eea 0x30c437c428f81ce 0x1c1424545df81e2) (w 0x177c3c0448b8926 0xb6c37e44939842 0x17ae0f087b28bbf 0x10ca2f6c02f0721))) (q (q (w 0x56435c443382b2 0x17ee0ac86c28bef 0x139a304cbc50ed1 0x18360d7866b03a6) (w 0x184639481510e15 0x87a2dbc5b70a7d 0x83c600421f876a 0x284256420f8432)) (q (w 0x19741818301095e 0x177440f85d70c42 0x267c00540a185b6 0x175e15886d08433) (w 0x1ae447680bb0025 0x1b042bc86c713be 0x187c2c68261022a 0x235441985bb0d46))))) (q (q (q (q (w 0x7845c481e30cb2 0xb9c235821101e6 0x846263897a822b 0xd6616d889f06b1) (w 0x16361f6843b0845 0x2f940288c810985 0x211c4a888870586 0x1b8a028c1e1107e)) (q (w 0xc8a261c6d102ca 0x2bc20b5cad702d6 0x26ec287461393ee 0x56439445098a12) (w 0x17dc38a450f8d96 0xcbc1b486768bef 0x182c5c983228c2f 0x187e149812e8c17))) (q (q (w 0x1142312c03914cd 0x12400a463181f2 0x17ec38f40498482 0x2a2c410882e8bf7) (w 0xc0411c8bb88c73 0x1634007463b860a 0xf5c1e983230b1b 0xf6411180b90026)) (q (w 0x2bcc005463f88f6 0x4c4db863d001e 0x2e421184bf08f6 0x5341ec843f0c7e) (w 0xd14055447b8446 0x12fc211840508f6 0x18fc05c8203087e 0x2ae1ec8223029a)))) (q (q (q (w 0xd7401e85c1006d 0x1bfa01ec05b13ee 0x18c0f143458156 0x117c22d8b6888f7) (w 0x2da41f88bb48c7b 0x8e412180408c93 0x199e5fc86fe8c97 0x51c359814d04c5)) (q (w 0x199c38088310c5e 0xbc01985390b4a 0x13042ae826111b6 0x158c1a9899113c6) (w 0x144c478858b0e1a 0x166c37b46678e1e 0xcc38686670df2 0x2ac1fd4667806a))) (q (q (w 0x1bdc37f87070ceb 0x1a3410f86b30c5e 0x1c3c28986670c46 0x87e01985390b4a) (w 0x1bfc38388910ce9 0xd12333c6230dee 0x1be20a3c14d028e 0x224450686f10d56)) (q (w 0x188437f881f0e1a 0x78c12181470606 0xbc01a8033125a 0x1c1a0a3c36b0e02) (w 0x1c1a33ac6f7125a 0x87c38486f7028e 0xfec33c85d2828f 0x130426383450e12)))))))) (q (q (q (q (q (q (q (w 0x267c5d485ff0e02 0x14e437f870d0e0e 0x87e0a386f70e1e 0xb416188911861) (w 0x14438489ff03b2 0x1c0437d86f3108e 0x337c2eb4051933e 0x30fc17f814d0552)) (q (w 0x1c3438380510c42 0x1bdc29c85a50dfe 0x87c0f18243028e 0x144c16f819080a3) (w 0x1c3438389ff0e12 0xac325867503c6 0x1bec37980510062 0x49a028c1470e1e))) (q (q (w 0x2ca461f80eb0222 0x9b437880530156 0x1bdc37f870d120e 0x2ae12180510df2) (w 0x49e0f8802b0ce9 0x1be405581e3043e 0x6644d6405180a2 0x42c26781d68157)) (q (w 0x99c37b414783e2 0x8ca10fc2eb120a 0x99e0f8850d005e 0x8bc04f84cb0bfd) (w 0x165c66382670dee 0x87c09382d105de 0x1c0c29c870503e2 0x267c38641278b42)))) (q (q (q (w 0x1acc21986ff1842 0x18c01780590de2 0x1bdc04f892d0056 0x49c37c85a10e06) (w 0x267c37f412780a2 0x13042658be50e02 0x199c04f89910bfe 0xd40fa87090dee)) (q (w 0x14e40ec802d0062 0x49c02885a10e06 0x27fc2cb8bf6824f 0x316c368421f922e) (w 0x534111816902c6 0x1bdc16fc8e104cf 0xec409381e30e06 0x14602885a10e06))) (q (q (w 0x49e2c98a750e19 0x99c381434585aa 0x168416f870284cf 0xb7e02886f7068a) (w 0xec438185a1024d 0x1bdc02882d505be 0x18a42bd8cf085bf 0xd161d883050c56)) (q (w 0x175c219c0b91605 0x8e437f83450552 0x99c04f81b11756 0xb7c37a85a10e06) (w 0xb5437b81270dee 0x3324470405180a2 0x19c02d81e302c6 0x1c0c02886fd0a72))))) (q (q (q (q (w 0x24b404f41278b42 0x238437a80310dee 0xe8c08683a90446 0x1684381812714ca) (w 0x49e02886fd0e0a 0x164c1e780130cd9 0xea429c85a50c96 0xc4086811102c7)) (q (w 0x1bf43828a650746 0x49c387851300a2 0x1c341f886fe85bf 0xb7e16f802b08ba) (w 0xc8c386874b0dfd 0x1434202838b02d6 0xac016827508b6 0x1c2402886fd0e0a))) (q (q (w 0x14440b1416b85be 0xc408681110a1a 0x1c140b58a650746 0xb7c38480510dfa) (w 0x62c3844127824e 0x1c342cd89ff0df2 0x1c1c37880130dee 0x19c02d806503c6)) (q (w 0x1bf4022802b005a 0x49e093870100a2 0xe9c37f832f0e0d 0x49e02886fd024e) (w 0x192c06f85d7106d 0x2b405c86f10c7e 0x217c448897f0b36 0x1c1c37b86ff0e1a)))) (q (q (q (w 0xcc01a802f06ce 0x1c1402886fd024e 0xb5453a859280a3 0x19240198cda81bf) (w 0x37c126845f16d2 0x1bdc37f870d04ce 0x167c38785a30e06 0x2f4a028c0510e16)) (q (w 0x2eea093c4e503a6 0x142a0b1c875117e 0x26c168416b97b6 0xfc422c8a8d17f2) (w 0x2c2c20f8a8c8137 0x75c0f8847683a7 0x153411641d795fa 0x8b61978ad1162e))) (q (q (w 0x2a133c37f0645 0x206c4dc42df92fe 0xb7e00582df12f2 0x27da1a2cc391391) (w 0x2c7c133437f870a 0x296c1f68267865e 0x1b0c08a86b2870b 0xe2e32b844a822b)) (q (w 0x24a0fcc26903f1 0x10d406642fb85f6 0x402066c1690562 0x117c523410182f2) (w 0x11de22e845906a6 0xd4c32e8b0908ad 0x3ac09c8699103e 0x16140c2445788ee)))))) (q (q (q (q (q (w 0x132e46e840a88ef 0x27a285c28511d9 0x70c273454d8362 0xf0457d41c3839e) (w 0xb341098c168b2f 0x175e0d88231181a 0x30341ce826904a9 0x26bc57f86e6873b)) (q (w 0x10e437286dd11ce 0x1d7c20c8a268c93 0x10f437285870dda 0x199e2d186e70872) (w 0x199c33ac5a10ddd 0x19ee1f88a728ccf 0x176c41982fd07f5 0xbf62bc858b0d5a))) (q (q (w 0x162c31385751679 0x9742ed88950d0b 0x1ba428986d705fa 0x1832346c6d905ba) (w 0x280c2af8bf10832 0x29d451d82ed05d2 0x183600786d704da 0x1a8c1f38337001d)) (q (w 0x11ac1738bcb1506 0xcdc30686d0866f 0x1bac32484390d1a 0x1ba42d086ef0b46) (w 0xd8466d43378cce 0x12cc37289af001e 0xcde37383370dc2 0x303219dc31b0675)))) (q (q (q (w 0x2ec489460d84c2 0x2ec36b46498dae 0x298a333c10b028a 0xed436b809d0c8e) (w 0x11409f80650dba 0x4fe0a6810b0486 0x199c09f8bb10dad 0x1b54085862f0d62)) (q (w 0x168c37583370c92 0x2c23c8c02827f 0x11ac33a45e78bce 0x2c3c31088d50eaa) (w 0xf9c37086d10496 0x108c08680ff0d62 0x1b5c05d88911632 0x168c375813f0db2))) (q (q (w 0x274323413f866e 0x2ec0a28a63029a 0x1b544b983b50dae 0x18c01586b10dba) (w 0x4fc022805700ca 0x4fe2d186eb066e 0x2e0407c83ed11d1 0x158c33d84bf0dc2)) (q (w 0x144c4ca858b08be 0x53437685a30dd6 0x168437782dd0dca 0xcdc36981590d62) (w 0xb02324c6d9027e 0x144407c858b136a 0x131c2dc8a550dc2 0x1bbc16e86490dd2))))) (q (q (q (q (w 0x1b4c37386d90b42 0x1926376813f07b2 0x144412182fd05fd 0x131c2ff8a550daa) (w 0xbfe36b86e70dd6 0x15d425f83a9152d 0x144c4ca858b08be 0x251c31082ff0dd2)) (q (w 0x1bac3248619108e 0x168437782dd0b46 0x1bb419b814d0db2 0x144c12e85da8aeb) (w 0x1ab441982ff0dd2 0x1bac37386d70aea 0x1bbc16e86ed0b46 0x1ba212ec6d90b42))) (q (q (w 0x14f466b8513098e 0x2eac4a38239039e 0x1b5c1fd81b10c4e 0x73e27586eb05ba) (w 0x1bb412e85a30cea 0x336c37042ff8db2 0x1b744f185d306a6 0x2c9426089510dd2)) (q (w 0x6c4452862116b6 0x1bbc16e86d707f6 0x97436c82ff0b42 0xbfe2d186eb0dda) (w 0x2c9419689b70015 0x73c36b81b11256 0x1bb412e85a30dca 0x179a0e7c2ff0db2)))) (q (q (q (w 0xbfc0e786ef091e 0x73e19b86ed0dca 0x271c37080ad1389 0x20bc37042ff8d56) (w 0x2dbc52d80ad036a 0x188440f82ff0dba 0x90c2d086ef153e 0x4fc36981cf0daa)) (q (w 0x1bac376825d0db2 0x6d637383370b46 0x23c44ca8bfd0dd1 0x2b41ec81370bba) (w 0xcdc1f889c508fe 0x4fc36985a30dd6 0x1b5a0e7c45f036a 0x97600583930012))) (q (q (w 0x1bb437781b5039e 0x6d423f825c839f 0x2dfc136836484bb 0xd4c36e84ab03c6) (w 0x267c1928329015a 0x20441f889c5136e 0x1b441ec80f10dc2 0x6d409f86d30dca)) (q (w 0x1bb412e833701d6 0x97436840f1839e 0x73e37780f105ce 0x1b440e7801b0dcd) (w 0x1b9437780f105ce 0xd5c0f1401b8b42 0x17fa078c2390486 0x1b9c4a881e30376))))))) (q (q (q (q (q (q (w 0x285c34580530dae 0x1b841aa80f11342 0x1b941e786dd0206 0x6c0da813f0da6) (w 0x1bbc2d186eb0a26 0x3c433641038b42 0x5340be86d105ce 0x6d42898103097e)) (q (w 0x168437785a30dd6 0x78a081c3370036 0x6ee11c8243040e 0x3c37381f7122d) (w 0xb9c0dd866d0a22 0x6d40a6817d0da2 0x168437785a30dd6 0xd120e7c1030dd2))) (q (q (w 0x3c13683ed1242 0x12fc1e78b810dae 0x1b9408186e9039e 0x40e00d81b5066e) (w 0x16fc49085910dc1 0x3c37388d504da 0x1bac0dd83030c42 0x1a120ddc6ef05ce)) (q (w 0x3c40e7c3030bb6 0x1b5c0dd86e90a26 0x5340be86d105ce 0x1b4c08183a9097e) (w 0x168c37581b5027e 0xcdc00d85a10dde 0x1b9c52986e88037 0x73c2888513001e)))) (q (q (q (w 0x1b5c53a86ec81e3 0x92c0ac80f105aa 0x1bbc00d86b10dd6 0x4fc36981b50b42) (w 0x63408d401b8b46 0x2d6400740f18096 0x130c26e8c8c8207 0x3a09fc4a30dc6)) (q (w 0x12c3b2418d956e 0x309c68841b58d72 0x1b143f187ab1026 0x6ee0f184b70fc2) (w 0x1162103c4db0515 0x1584007425d88fa 0xbfe529800e8517 0xf1c21f863f097d))) (q (q (w 0xcde0a6871d0e2a 0xf6419b815100a1 0x55435843378446 0x56436943458d6a) (w 0xb020b3c34502ce 0xb0a1a2c0f905ba 0x15bc623435785ba 0x233c08d43c7944e)) (q (w 0x10343da411b8766 0x123e48b800e881b 0x3a1f8c3f1001d 0x9ac007426984d2) (w 0x130e2b6800e84d7 0x3a2aec55d001d 0x157c007455b8ab6 0x131e263800e8abf))))) (q (q (q (q (w 0x3a2aac555001d 0x154c00745598ab2 0x15862b5800e8aa7 0x3a1f6c3ed001d) (w 0x224c007426d84da 0x15b64cf800e8ad7 0x3a2b7ca25001d 0x57c0074575941a)) (q (w 0x162e513800e82bf 0x3a296c52d001d 0x20ec00745919596 0x179e344800e8bb7) (w 0x3a203c407001d 0x204400743138626 0x18fe4ed800e8c4f 0x3a324c75f001d))) (q (q (w 0x2b1400746678e96 0x19d64f2800e8cdb 0x3a33dc897001d 0x2efc007468597d6) (w 0x1a365e1800e8d13 0x3a347cbf9001d 0x3004007469b9406 0x19ae335800e8d43)) (q (w 0x3a351cbed001d 0x2a3400746a9989e 0x1ac660c800e8d5b 0x3a35bc871001d) (w 0xe3c00746cd938a 0x1b46620800e871f 0x3a36acc3d001d 0x21bc00746d98e5e)))) (q (q (q (w 0x1b9e4ff800e8dcb 0x3a2c0c581001d 0x325400746e998d2 0x1bce623800e8ddb) (w 0x3a357c6af001d 0x9ec00746f5999e 0x1c164cb800e84f7 0x3a117c22f001d)) (q (w 0x241c007470796f2 0x2e005800e8e1b 0x3a388ccdb001d 0x300c007471394ea) (w 0x166e2cd800e8e47 0x3a395cb5b001d 0x24007472f958e 0x1b7e36f800e8013))) (q (q (w 0x3a07bc0f7001d 0x240c00741b98372 0x16fe2df800e8e6f 0x3a10cc219001d) (w 0x83c00745b98b72 0x134e269800e841f 0x3a16fc2df001d 0x18cc007421f843e)) (q (w 0x37e06f800e8c67 0x3a0fcc1f9001d 0x844007460b8c16 0x74e0e9800e8423) (w 0x3a1c2c385001d 0x26c007473d943e 0xe761ce800e8137 0x3a19bc337001d)))))) (q (q (q (q (q (w 0x28f40eb400f878e 0xcaa1e3c10b07e2 0x6dc5b28bf1043e 0x7c426780630466) (w 0x97c116836c8467 0x6dc4c584d50642 0x8cc1e381471766 0xdc17684dd1752)) (q (w 0x42c47f82d10242 0x18c0ee81f100c6 0x42c0f882d105a6 0x324c28d8c1c806f) (w 0x27d4028898b1466 0xb5401b809905de 0x7c416884cf078e 0x244c05b810b00c6))) (q (q (w 0x48607f8910806f 0x22d20a3c16100a1 0x29c09841618062 0x6de1f38514814f) (w 0x281a09fc169027d 0x36403f41698762 0x442d082a2845b 0x1bdc0a881228467)) (q (w 0x97c0a68c6c84bf 0xdb601c825e8643 0xf1e5c084b918e9 0x1dbc190851b8cde) (w 0x97a190c25f029a 0x146e3b7814d0a36 0xac06082190255 0xe439fc05b005e)))) (q (q (q (w 0x97c0a680e100ae 0x86425f40e18642 0x304017802b0546 0x15c28d814d01a2) (w 0x34619080e100b6 0x34407388fd0545 0x3460a6832100ae 0x1f403f83d51891)) (q (w 0xa8c02e805701c3 0x10ec41e8043104e 0x97c0a6876f087e 0x1763b380d101ae) (w 0xbda06bcb81097d 0x4ac099828d020a 0x8cc0a6848d104e 0x84c17b432184be))) (q (q (w 0xc8426e82a28a37 0x344067836d04be 0x53402b873e8643 0x3441b680cf04be) (w 0x52c10980e08e7f 0x2e0415180ff03be 0xc8439f807d00fe 0x97c0a6876f019e)) (q (w 0xa8a067c36d01a2 0x1dbc03f8b810292 0x33c07180a506da 0x38612f805d029a) (w 0x2e0415b81cb0109 0x1dbc07080570546 0x294147836d01a2 0x1740a680cf01c6))))) (q (q (q (q (w 0xac080405d84be 0x1b43378271097e 0x5343b7807100de 0x1b602e801904be) (w 0x14344bb88730ee5 0xc401987450c96 0xf3c1e980e917a2 0x1de40a680830752)) (q (w 0x1dd4008825f0466 0x157c083875680df 0x146421f8295050e 0x1bc03c8213097e) (w 0x5c08e874d0ec2 0x9c42d1814d00da 0x1dbc12f805d0032 0x29406c80d680df))) (q (q (w 0x12fa03cc01904e2 0x9c402180770886 0x1bc09540778032 0x9c403c80770266) (w 0x6412f814d0ede 0x22cc0a1405d80ba 0x97c0a682a301fe 0x17da02ec05d00da)) (q (w 0x157a02ec05d0022 0x554091406d84c2 0x1202ec05d0dae 0x263c5454005931e) (w 0xfb4473406f80ba 0x1e62108adb00ef 0x25a067c04d19d5 0xed41258b751572)))) (q (q (q (w 0x1743b787750c92 0x2c3b340d18eca 0x207c48d80f081c3 0x3e4471876881c7) (w 0x11fc00540e981d6 0x1d9c428807881e3 0x4063b788fd0ee2 0x10e465d80e914f1)) (q (w 0x207c03c84b3135e 0x18843b8876710a2 0x1743b7810100de 0x1de43b080110e2a) (w 0x64c0f240e98b42 0xd1416185d304ca 0x1bc310884712a2 0x172426280b30186))) (q (q (w 0xc33885fd0c1e 0xb743b187310b62 0x163406b400381f2 0xc05786d711fa) (w 0x168c3ba80e10ece 0x6d402780ad02fa 0x1124355887f105e 0x4438a805d0ede)) (q (w 0xe07487650ec2 0x2ce1f8810708b1 0xc3b4847f00be 0x764038864a8007) (w 0x91c35c82fb078e 0x168c25f87750496 0x5ec02f80f1087e 0x2a7c03782a9055e))))))))) (q (q (q (q (q (q (q (q (w 0x207c46d86211516 0x1dbc3b680030bba 0x23d43b080e900ba 0x1c65a78a408007) (w 0x342061c2091715 0xe6421e8769064a 0x246c07180c30ee2 0x25c3b3862101e2)) (q (w 0xe4c125800300ba 0xed400887150096 0x2ab204bc5a30eea 0x1a2c18189a105aa) (w 0x17421f80e30c42 0x1de400180110e2a 0x1dd41da824b0b42 0x25e3b380970b46))) (q (q (w 0x2d3a061c97f0ecd 0x144c0e740d1898e 0x1d4416a80d10ee6 0xc2d0877900ba) (w 0x35e2d187750496 0x13041a989e30ee5 0x26bc54085c315f6 0x1d9c42880790972)) (q (w 0x35c3a280490d02 0x1db404b87650ee2 0x1743b787630e62 0x1dd43bc80110e2a) (w 0x69a04bc5a10b46 0x340d440d7879e 0x16bc49d89570be6 0x8fc17182e50afa)))) (q (q (q (w 0x5434a81cf0a7a 0x174121876d0ec6 0xbfc3b940e18e62 0x38e3ba85110a26) (w 0x1c5407080d712ed 0x25c35c87750022 0x16843bc877101c6 0x6b421740d78b46)) (q (w 0x17416a874d039e 0x16842d187750ef2 0x1de407187510006 0x16400185a10b46) (w 0x25c35c80d70e8a 0x122c2ce40038ee2 0x35e0f48372812f 0x2c52070c3e90f99))) (q (q (w 0x16842b740e38682 0x406088866c81d3 0x26e08086b10135 0x13fc160856300d9) (w 0x1de402e876105c2 0x269c24384850dee 0x4438a8137015a 0x16ec2f283f101d6)) (q (w 0x22c43b584ad0cd2 0x117c214805d0ede 0x1bc3bc406d8c66 0x1744f786f70912) (w 0x2744056883d0246 0xfc43b0806d0daa 0x12b433485e51066 0x1743b788b10ed6))))) (q (q (q (q (w 0x1b6319845f0852 0x20f405680050dad 0x1db422a83810daa 0x179441987630e62) (w 0x1dac25686690ba2 0x10a402e876f1162 0x4438a863308be 0x161f8806d149a)) (q (w 0x4341d48a430e29 0x1dac13a80eb13ee 0x199c52d89b70992 0x26c1f8876f00ba) (w 0x1b34056863308be 0x3f43b5406d800a 0x297c3bc847d0b3e 0x177440f88f10cba))) (q (q (w 0x1bdc28689ef0a22 0x16e435887610e2a 0x17422a8bfd021a 0x1b34056863308be) (w 0xfc4002806d0eca 0x1bc1b5856c80df 0x1d84170824c80df 0x185437b845f00ba)) (q (w 0x23bc3bc89b70ed6 0x189c04d84c9065a 0x1bc319876f000a 0x12ac11b874481fb) (w 0x29343588353005e 0x138407e80110e2a 0xfc402e806f0992 0x2b431383250136)))) (q (q (q (w 0x1b43b280050d9a 0x135426d869a800b 0xb6c04b87fa80db 0x136c18e82d505ba) (w 0xbf40c8406f89b2 0x295447d87ef0a26 0x135445281e30b42 0x1e6c39d84d909ae)) (q (w 0x6840cd878700de 0x168c3f9806d033e 0x1fcc3f58cd70b66 0x1dbc0cd84d50b46) (w 0x1be21f8ab080db 0x1dba04bc47f1715 0x26e26d84d50d36 0x11941aa838b0c35))) (q (q (w 0xf9c3e887af057e 0x28f43478b1f04c2 0x1fbc0f088f70e6e 0x136426d81e314aa) (w 0x1e1c16e806d0fba 0x67c0cd88fb0136 0x1cda07ec4d50342 0x1dba080c1a104de)) (q (w 0x13543f580fd114a 0x1f4207ec59f09ae 0x2b4434787af19ee 0x89430388f70c8a) (w 0x139427181a5064a 0x1f7426b84db09aa 0x67c0d0819b00da 0x7843f580fd0fe6)))))) (q (q (q (q (q (w 0x136426a8a550fde 0x1faa036c1e30f0e 0x1354080806d114a 0x2222036c09b09ae) (w 0xea4066409b80b6 0x27c38e85c30baa 0x19c0f1802f0d6a 0xcbc20d8078819b)) (q (w 0x3ac50e407980da 0x239c4bf872481fb 0x1c741f6806d0e3a 0x4761f6871c8203) (w 0x1b419d88631081 0x1b4434849a8287 0x24b447081e28297 0xbc0a5884b00ea))) (q (q (w 0x4042228721006a 0x4740a187290172 0xe9a0bdc71d083e 0x5ec0808721019a) (w 0xe82066c71d083e 0x334080c05b10d2 0x1c7420f811d02f6 0xea429f40cd80da)) (q (w 0x1ff4286839f0a22 0x264c0168789110e 0x4ec2f08605128e 0x2b44738445008a) (w 0xe4c00488410172 0x1ffc0f1839f00da 0x2c9208ec06d1082 0x69464289470eb6)))) (q (q (q (w 0x4ec45184010bc2 0x25fc37384450752 0x2b4004811d00f2 0x264c01680450172) (w 0x2b641c9806703c6 0xfb40368841019a 0x3e434f4079874e 0x1b0c35d8cad023b)) (q (w 0x25e45828c8482f7 0xda403683a907da 0x251c1c9829b0012 0x47c2f0881f0c42) (w 0xe1208fc6c70482 0xb4c0bd419393ae 0x64c0d2829d109a 0x47c1b380350066))) (q (q (w 0xe940b3835307ce 0x33420d80b900f2 0x474417411f815a 0x59c1f38789023b) (w 0xd449687d30012 0x2e408f81e306ce 0x2b4066807906a6 0x1e603c802f0726)) (q (w 0x16c1d283ed10d1 0x4aa03cc06d00f2 0x402066c0290066 0x1e402f410180da) (w 0x1e420f805e80f3 0x47e0bc834c80f3 0x2c2a0bcc0790181 0x107c3b88617098e))))) (q (q (q (q (w 0x11320bdc07902f2 0x5e20c9c9490926 0x1e438a419b87e2 0x5340668222833f) (w 0x2b442ac82d2819b 0xe9c1c280350692 0x156416541a195b6 0xb458d8973114e)) (q (w 0x50c0d0804500ce 0xac4e041a187da 0x2b40a587710342 0x107c1f6819f0836) (w 0x1da20a5c07902f2 0x1ae20cdc0790336 0x13ac3ba8541048a 0x11419c81a5164a))) (q (q (w 0x19dc0f187711346 0x17841a989470c0a 0x4020d0c82f023a 0x1d8408e81a106a6) (w 0xfb40a183e70336 0x107c0bd819f0296 0x476056807902f2 0x1e408e83a9034d)) (q (w 0xa42788322823b 0x21a402d810106ba 0x4740a6888900da 0xfb420f8079017a) (w 0x1dc493407982f2 0x1b403c8179083e 0x17a03cc01100ef 0x1dc03c81018176)))) (q (q (q (w 0x1e62298b6080ef 0x1b420e843b10c1 0x50e0368322823b 0x26a20a5c06d1079) (w 0x1b4477417980da 0x66e03688e682f7 0x21820cfc06d135d 0x1b42c541a180da)) (q (w 0x68e03681a2834f 0x18520dac06d1035 0x1b432441e580da 0x826036885e83d3) (w 0x2c82112c06d1301 0x1b45c0423380da 0x9160368978847f 0x269a12fc06d15e9))) (q (q (w 0x1b436a428780da 0xa6e0368c60851f 0x1c1215bc06d0d5d 0x1b439142cb80da) (w 0xb8e03689b685c3 0x9c2172c06d17dd 0x1b41ea427180da 0x1ce036807285f7)) (q (w 0x82a08bc06d022d 0x1b4434420b80da 0xbfe036850285fb 0x1662035c06d00d5) (w 0x1b412a431d80da 0xb7e03682de84ab 0x75a190c06d0c15 0x1b400741d780da))))))) (q (q (q (q (q (q (w 0x8be036822e801f 0xcea191c06d0739 0x1b41ad433980da 0x1b603688b08677) (w 0xc021a0c0a30251 0x1dc5b743498d4e 0xc2c318434d94b6 0x10442df435b861a)) (q (w 0x164418b868f0286 0xc2c0b64317898e 0x2b4521416d861a 0x131c58d435d82f2) (w 0xec40b28a4486db 0x12243cc86fb102e 0xc2c184845f08fa 0x2d8c27a81a282cb))) (q (q (w 0x131c06881f30db2 0x7ce2cb819e81a3 0x189c19682e313b9 0x12cc4ee437387e2) (w 0x28b21b9c3f106e6 0xb6c50e438186d6 0x1dec37d81e1070b 0x4340888107066e)) (q (w 0x1e521c5c79f01d6 0x27721ccc79d06e6 0x1e7c4f187a502ca 0x1e6440b86411322) (w 0x1e84184830b0732 0x5963ca83f1061e 0x594358836b0dcd 0xd720b2c7950f3a)))) (q (q (q (w 0x27dc1aec45f0752 0x3ac086871902ba 0xe643cc885704ea 0x5943c9879507e2) (w 0x1d24121838a84eb 0x1c64111835d040a 0x3ac0868025020e 0x9d41b389dd0ada)) (q (w 0x1e541f881650f26 0x5961cc87990f42 0x4344fb835d0e31 0xc742b685ad01d6) (w 0xce427783671252 0xfc40b283990f32 0x9d65ff8748840b 0x56c35e869d00a6))) (q (q (w 0xc2c18480eb0056 0x1e6438c815d02ca 0x12ac13a431d8732 0x2b4017811b0d7a) (w 0x57418e828f0ada 0x1e6418583090e32 0x1e4c35881650732 0x2ec37a411b840a)) (q (w 0x81622f89dc82cb 0xfc43b181650236 0x168c3cc411b8f2a 0xb540ae8c6484eb) (w 0x168c38987190f32 0x1e5c2cf87a50e1a 0xc763ca87630236 0x16f419cc46504e9))))) (q (q (q (q (w 0x1e9416e8a550a22 0x46c3cb830d0616 0x167c263831d0ef6 0xc2c19c8690863b) (w 0x1e5c3d2830d061e 0xce618e879f0236 0x305c342435d83b2 0x23540b682748717)) (q (w 0xe2c3bd88950c42 0x8c4154823904a2 0x1e5c3b181b10646 0x1c620b6c7a50236) (w 0xe6c5d380451762 0x195432187950012 0x1dec2cd80eb08a2 0x5b43a4833903c2))) (q (q (w 0xc34185830906ba 0x1e7c08d87970ec6 0x5b63ce859f063a 0x278c3ce84c70f3d) (w 0x3ac2288655130a 0xc3c18580f70b02 0x9b40b687a1061a 0x46c3cb87a50ec6)) (q (w 0x1e740f8892c84a3 0x12ac35e874900b2 0x1c6416a815506ee 0x2e405d87130db6) (w 0x1e540048251015a 0x1e843b1830b0612 0x12ac3a4425182da 0x1c4c38c85d9045e)))) (q (q (q (w 0xc2c18480b90176 0x1e5405682510ec6 0x9d4004876284eb 0x714164871284eb) (w 0xb260af826d0542 0x1b940d182ef0e25 0xa840e282510592 0x1d8c13a815f04da)) (q (w 0x8740ac86bc84a3 0xd1c496421d8e32 0x19c3ce832f04eb 0xb263ca87930ec6) (w 0x195c05d835b0e31 0x14143ce867f0412 0x1d8c187830b03c2 0x46c3cb82510ef6))) (q (q (w 0xc3e3a487950f26 0x1e7c1b489a30f39 0xb243ca8793061e 0x19402d821c8593) (w 0xc3418582c9008a 0x9443bd811b0f2e 0x7641ab421d8f26 0x3e42d0892d0f4a)) (q (w 0x205c3cc86590b76 0x2e9c3a4816d0f42 0x1e5c1ad86550c86 0x874128877b0236) (w 0x1e743b1830b0612 0x92c4198b0e8593 0x114437d86bd0cb2 0x524075817102ee)))))) (q (q (q (q (q (w 0xc3418580bb1122 0x9443bd816d0f42 0x1c643b1811b0f2e 0x22443ca41778592) (w 0x190448f845101d6 0xc2c1848799102e 0x87408d8797061a 0xb2438c816d0f42)) (q (w 0x5dc3ca42c98ec6 0x2ec3ca41778592 0x1bec0758171028a 0x1c64186845101e6) (w 0xe6c320891f06b6 0xc2410e8177008a 0x1dec08d87970616 0x5a2164c76304a2))) (q (q (w 0x257436d813f086a 0x1bec16487990f2a 0xd6c07580f30e32 0xe6c320891f08a2) (w 0x1dec10e8177008a 0x1e5c0b687a104a2 0xc3418583090236 0x4fe16d85468237)) (q (w 0x5b61a681b50b85 0x179418283950275 0x10e40d041779066 0xcaa0d0c32f069a) (w 0x8762638b0b0b42 0x14ac0f4831b034d 0x156c1458207168a 0x40c2ed81c9098e)))) (q (q (q (w 0x2d140f44207891e 0xc6c1f681f90346 0x40c2ed81c9098e 0x15720f4c21d040e) (w 0x2cd4212829d11b2 0xc8410381e907e6 0x40c263848f1666 0x19d20f4c21d0bb6)) (q (w 0x101c59a84fb0632 0xc4c0c182690dca 0x72426381e9006a 0x40e10e81030bb6) (w 0xcb41f985a1034d 0x40c2638b330286 0x13ec1b4868c8393 0x168c0f4c537032e))) (q (q (w 0x2ccc373848f07da 0x81e26381c90636 0x13ec14e80710d59 0x7a40cb842317a6) (w 0x1b9c24785a30a6e 0x101c18d8b330642 0x168410384c70392 0x1c401a831280e3)) (q (w 0x7a62d186748393 0x72428385a1063e 0x9a4520420780e2 0x60a10ec4c70332) (w 0x131c395821d172a 0x49c0cc8a22843b 0x131c10e834309f6 0x16040cc8b9e84a3))))) (q (q (q (q (w 0xcac0fb82510d12 0x14940d38331083e 0x168408184c70286 0x81c03881c90a0e) (w 0x168418c81e88207 0x1c603881c90a0e 0x40c2638b970285 0x1c610381c900e2)) (q (w 0x2be08d80af17f5 0x12fa081c47f097d 0xc940b441c9847e 0x315a0f4c4270796) (w 0x276409b416f82de 0x94631281d0840f 0x2b52164c1550e59 0xc4a184c1430642))) (q (q (w 0x14b4184852906c6 0x50410e430b898e 0x6640d9414184de 0xe0c0fa81410d12) (w 0xfb418483191666 0x108a0a0c4c70d5a 0x6ce190830907da 0x14941c18cb50281)) (q (w 0xeba0a0c1b3098e 0x264c2a78b370a12 0x7542a18081096e 0x68c17b821d198a) (w 0x131c4be80710d12 0x147a040cbad03c6 0x11d4029822b10f2 0xa5c2a181610b26)))) (q (q (q (w 0x15740d285631476 0x2040cc826917a6 0x14940a08891175a 0x25f4013821903c6) (w 0x7dc189838715c2 0xc401a81f503de 0x6cc59981d9063e 0x1ac41858071098e)) (q (w 0x20626381b31666 0x3e00784c30de5 0x24a0a0c32f1501 0x16ec1818301037e) (w 0x25c3f140939066 0x586394861102ba 0x6ce23288c11515 0x20320eac43f0845))) (q (q (w 0x30340f141ef8b42 0x9be08d896c843b 0x18d214bc11b0b61 0x46c47c43098236) (w 0xc3e08d8636861b 0x16aa189c11b0b4d 0x46c045431b8236 0x64608d81908117)) (q (w 0x31ba0c7c11b031d 0x46c07a431d8236 0x5608d801481eb 0xeb219cc11b07c5) (w 0x46c05043438236 0x12608d80488143 0x75a08dc0090ee9 0x4142cd41d78216)))))))) (q (q (q (q (q (q (w 0x1c4c1de89c6868f 0xac44df8357815a 0xa6413681e302aa 0xd6e39487b50eea) (w 0xd5c180851701ed 0xd7616a81550562 0x1c342c787130e52 0xd8e3da829903c6)) (q (w 0xff21bbc111051d 0x2dc08786eb05aa 0x116422f83770fc6 0x43e08886b107e2) (w 0x78c267833b0e0d 0x1b2c21083250956 0x58405e8a4b0296 0x166c3da810f0e52))) (q (q (w 0x1ac41a9836708be 0x117422c89d1015a 0xfc43f1811106ee 0xd940ee8afc821f) (w 0x12ac358802f03c6 0x108433383250f6a 0x9741a9806d05c6 0x1c2c0a8845d08b2)) (q (w 0x4441f8810f012e 0x2ec3ba406d815a 0x1b61bb806d0e52 0xa844418add0571) (w 0x1dd413682a70e26 0x1c341ad410f887e 0xe4c08d41518eea 0x1dd20a8c1510237)))) (q (q (q (w 0x1bac0a8834d06c6 0xee43444151821e 0xa9c389888309c2 0x10943ba826d0dd2) (w 0x43e3ff8151021e 0x322c0ae80d30e51 0x1ca2069c7e304b2 0x20142c788771946)) (q (w 0x78c07581050216 0x1ffc14c80f70102 0x1b43eb87b50eea 0x46c08780d30fc6) (w 0x1ca42c7835c80db 0x2ec38981e30dd6 0x1ed43ba82990172 0x124a036c06d0236))) (q (q (w 0x2c5b0410f826a 0x5460fb821e8237 0x43446b807708b9 0xfc402f416186ce) (w 0xd9c2b6805e83bb 0xac1b3881c843f 0xdfc4ee4259843e 0x104a12ec21f03ba)) (q (w 0x15144a683e50bf2 0x143414380b90302 0x179c2648bdd1032 0xac018825d0286) (w 0x9641718367044a 0x87c0ee810713ba 0x87c01584f902c2 0x145ee416186ce))))) (q (q (q (q (w 0x77610f802b02c2 0x774264866d0f85 0x77610f811102c2 0x58401589a30ecd) (w 0x5860ee821f06ce 0x7763f3815d0e59 0x1b3a10fc3f108b1 0xe340ac82710392)) (q (w 0x53416486ef087e 0x72618f83190e5a 0x89659480eb064d 0x1f2c0a981b90fb5) (w 0x57c07b81050e1e 0x200c263880906ae 0x14c13682a90d0a 0x5d212cc7910012))) (q (q (w 0x44401984bb0dce 0x247c2cd8347013e 0x271c3e085dd03b2 0x1adc33580ad034a) (w 0xe4c09a84a504b2 0x5d63c8800900a6 0x1f2c35b80b90ddd 0x125c11282a90562)) (q (w 0x9b40ba87e70b46 0x5d63c8800900a6 0xbb417486a311f5 0x8961a3871303ee) (w 0xad447d820d0e25 0x1bbc1a382250566 0x83609a8155066e 0x89634284c71005)))) (q (q (q (w 0x175a12cc70d0f95 0x5d40f1425d83e2 0x5d40f385d682eb 0x1cb434284c904da) (w 0x9720f3c79104b2 0x2212ec4c904da 0x23ec0e2815f06ae 0x9740f18713051a)) (q (w 0xaa412c872d03ce 0x1e4411287910d0a 0x5d615d8174838b 0x13242978ab50515) (w 0x1884181823910ca 0x177440f87db123e 0x3ac09b83650056 0x2b40f882d50b36))) (q (q (w 0x9b41508713181a 0x2415d81c502ea 0x71615d81c482eb 0x18bc3f3863d07f9) (w 0x78c52e86cf09ba 0xb4c0ec81f1006a 0x2d416a810b0dde 0x240e282a10e26)) (q (w 0xd613681750e5a 0x1cb40a6826d1211 0x200a01ac035041a 0x1de40188063125a) (w 0x6fc0fd8aec80c7 0xebc16a872e82eb 0x18a409b8abf01d6 0x55c2e585cf103e)))))) (q (q (q (q (q (w 0x1b43e341bf8892 0x7162248729075e 0x7042318461109d 0x197418284ad0402) (w 0xcf440f82810c42 0x71442181371512 0x55c0df80cb0192 0x1c5a065c4350e52)) (q (w 0x2fc40c1415782ba 0x30606080e6837f 0x3ea0e0c50b1605 0x10dc09e40fb815a) (w 0x124334413d8472 0x13c18d85c6838b 0x157a0f3c87f105e 0x1b8a0fdc291050a))) (q (q (w 0xb9453442018036 0x4741a6420d8872 0x29b4362411d8412 0x10c30f81d0844b) (w 0x55e0ab878283a3 0x8d411b81cb0415 0x8de25482228417 0x88c0b081070431)) (q (w 0x12240594219846e 0x96611181dd046f 0x47c09780a30a35 0x1f419f86930072) (w 0x52c0a1801900fe 0xe401783611896 0x22241118445029a 0x86412c81070b0e)))) (q (q (q (w 0x11fc059407d8446 0x2d7203ec33700fa 0x2ce0a688ad199a 0x434059847f03fd) (w 0x2dc14740b3829a 0x128c62b805c83ff 0x1f4059814d03fe 0x8203ec07d021a)) (q (w 0x8603f8083039a 0x5ca059c9cd0285 0x1bc5ae41739a1a 0x2a037c4a1080a) (w 0x12fc037814d11e6 0x1be0a685a1033e 0x10fc07f803f0419 0xfe0a68491097e))) (q (q (w 0x2d7405b837b1155 0x1ba106c14d03ff 0xaf201fc20d007e 0x8c25a895d0b46) (w 0x53407f88f313fa 0x1f40a681ff007e 0x51c00d402382e6 0xfe0b9802309ba)) (q (w 0x5cc01f80b71119 0x152a011c02300ae 0xb7412185b7175e 0x5542e287170e52) (w 0x2724496803f83c6 0x8c164803107da 0xbdc28d803a80af 0x15c097812b0526))))) (q (w 0x8c1ec8039029a 0xec02c803e8077 0x168424682c900ba 0xea401183d90036) (w 0x67c11f83d707b6 0x2e42c6403b87a6 0xee01d823f00ba 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,7343009794144423306277822988017678),(1,15100985501),(2,14698602678),(4,12550856782),(5,121510666363086),(7,129208120131765),(8,1491103),(9,86871888756769),(10,1072086298937728802744458010638),(13,123709487775768),(14,571983612963129055019895357466),(15,534850550051491076043279876240),(16,62871522038249713900306572),(17,118209983537185),(26,138551015956604),(27,118210050777247),(29,68010010394640170485948449),(30,114363102503057),(32,96768432914478),(35,267427390608980068933149515790),(36,130869909533786226404089873),(40,1277980),(42,1292595219489218592),(46,1490977),(47,214),(49,1135003324036374652),(53,8892285521559649763471),(54,131955825270896),(56,129208120254682),(57,4239479217460481894408915371786376),(58,131956831871073),(59,14161666199),(60,121510397894859),(62,120410953170977),(64,129208120172694),(68,39881586467469552325583787078661169178),(69,15089702383366206349318),(73,130869909592346766260650016),(74,534855082268526168386226962446),(75,1013430326775996573),(76,139100771704989),(77,1008920126588837921),(78,130872972157180921396854798),(79,15436537953),(80,5821299173575732080023232848306202),(83,66498779238556251163148428),(85,131953543487632),(87,1841990941372784663),(89,968390482211733654),(96,534854781291855223646099546248),(97,127007553347766),(98,1441220603993825312),(99,175930249486368),(101,4868231438687481733277512120868886),(102,8265132248550935265313),(103,264946674421302480245042307089),(104,1080993118688862383),(105,8855446079907166027809),(107,113811266068653),(110,38884462676264130927638662805811617806),(111,138550747299901),(112,8265123215508995792923),(113,127008157278374),(116,124259915170002),(118,126454441574433),(120,1013431426623324317),(122,14351832620417824284678),(123,102816619380886),(125,6973549329796370259982),(126,5718760911266417819680),(128,12282224791),(129,8302021240248908120221),(135,981886983817388059),(137,544759510679549847462653173908),(138,539789010548616072404778049552),(139,103916399558813),(140,14315123789751940145186),(141,121510666330318),(142,1040449725315358862),(143,8117274542246364086417),(144,96217939026070),(145,1490974),(146,4462667441652123926058495919726737),(147,1080990919330046118),(150,9298140911124588765262),(158,122110031001053311338422306),(159,1414162721943052317),(160,8855477611153885683919),(161,14228750536),(165,119311441690777),(167,594281947732747471301391278111),(168,139103993389243),(169,32342344752912628957028366),(171,1008908581716049953),(173,3579082724898160984081),(175,102816619479190),(176,1794255),(177,34155733468823775514845216),(178,120410953146527),(179,86871620321313),(180,34155733468823776722993184),(181,9298240006267967348906),(182,1040453024387555530),(183,968374535870193809),(186,3689605547961505636370),(187,130872677081337733121826838),(188,995413729243439254),(189,139103053766856),(193,1058470170803470504),(196,32040223802814887383883816),(197,32342123247850964247633934),(198,124259512541362),(199,481917599278825519),(200,32340979549723343131631650),(201,57494222539580762643956300438370402335),(202,14905419600110310195234),(205,123709286916303),(206,11812429870),(207,123709622509772),(208,1040455223410811022),(209,12081004712),(211,1135036314217513170),(212,161630893957126),(217,37782510941179011878289440),(218,14832836817),(219,104579868404599722252656671),(220,8634062633023911026838),(221,4868357728522676066388554661232682),(222,309519165923793816569373777949),(223,1058456975187476648),(224,1040432131384664214),(225,127006882013353),(226,106691393141493642909966353),(228,76170628638941437735436321),(231,4612194984562935595040),(232,557139516162480238034152538257),(233,69823804979442338237890711),(234,1013428127752462486),(235,12550791327),(237,1040455772025577647),(238,1135030262003892257),(239,96218006151325),(241,1425454),(242,121510733349021),(243,5800994475609989486788551033159698),(244,532377691032775468440669995040),(247,131956495843440),(249,8670983143871089336518),(252,1017933376915955893),(253,14094377141),(254,38884462527692584542482336373040078880),(256,118207701319704),(257,1013428126947156118),(258,14698561629),(259,18136064199188913963876374),(260,1040449725315334286),(261,833264898855452814),(263,102816619536525),(264,15772475547),(270,1040432681274720302),(271,120960977658010),(273,123155906789409),(274,9298167939322576871440),(275,708167596529302768272017711126),(278,537328847096122236276697055372),(279,139100771770543),(281,977399330801049742),(283,139102919516317),(287,123709286916241),(290,132505379938511),(294,563003285909766176),(295,97318390079534),(296,4564086918519543738016916707672209),(298,132503232192687),(303,121510599155912),(305,37783101309046414865858577),(306,168228769128466),(307,8523364152535823220878),(308,12282405043),(309,12550840499),(310,12550856883),(311,264949393471234821048244518918),(312,123709890822301),(313,309519165923762285324668370958),(314,8523328116040612044942),(316,16108011617),(317,594281042329920592507984724118),(318,563003285641297949),(319,3579078226248215167005),(321,128150416794022560659816468),(324,3689749680743579713554),(327,120410952908950),(331,222653386473478),(333,1040449725315408022),(337,123157517418529),(347,71032878418063697519427784),(354,11585037195888675905562),(355,96722109187342873920225336),(357,1013428127685795990),(359,9298167919527877640224),(367,1085494518622142679),(368,8523382169133892927692),(370,1013431426757615773),(381,132505379938449),(382,116562259992721),(383,824257699667894444),(387,132506923425967),(388,1824012830304206920),(389,1139539913844908182),(390,1747451636638908488),(391,1837523629186318408),(392,12987070831177367224352),(393,213857293451270),(394,37782879903088132489469969),(395,1085496718316495063),(398,15053106169082507141192),(400,129208120189132),(401,1085494516138827951),(403,2066251526631850197006),(405,138554237534383),(410,34155069241904340769439775),(411,10604478497),(412,15052993577442018426905),(413,98967926202513),(416,56826191963904516446953612),(417,1010265462141132823407404638240),(418,11585118278274758623263),(419,102816619511965),(420,1012731670813146644380595273760),(421,53198934889711963091353740),(422,127008090284239),(423,309519165923766794971609792538),(424,8634058098081557733406),(428,2176968025368684634138),(431,1139539913509396685),(434,120409074057391),(438,8671010164368804855982),(440,1080990369439998064),(441,127008694296791),(442,11745468561),(444,1441184319908610073),(446,1292586425544015904),(448,129207784669403),(450,2176931996571732779034),(455,128107803238554),(471,8855419042361449373723),(484,896306371543924372040243961903),(485,14094090329),(486,132506252337323),(492,86871888822305),(494,11812519982),(496,1080987069898670224),(498,72543814313632103021019278),(501,123155973857376),(502,14430150867),(503,37782289436121743336136718),(504,14698602707),(506,127005874331694),(507,111612242813070),(508,12986944727088460570656),(509,11806956639300933353504),(510,53332488454169),(512,14508844018487257410486286),(513,856711332602670283501880361034),(515,15168348338),(517,10551803340134145040398),(518,8855364976076176875535),(523,1085494515534741673),(533,123616834470149993273892898),(534,871566008315838952282819870752),(535,91268995489841),(537,8523364137141049614489),(546,123155906756641),(555,542281209391555010140188172302),(564,132503433502889),(571,596754805238559823592804253838),(573,10671480878),(583,129758144553130),(586,93469629595694),(588,5276021033050491314198),(589,114363102445713),(590,9298167939323516395550),(591,1008919576832491553),(595,1139531116342124698),(597,23879015370789649801011222),(603,1080987069696835665),(605,1135030263950303325),(610,2900067),(611,15772475619),(612,15705358563),(613,11621714496409299034126),(614,5111746643766496111482519551737903),(615,102816485294234),(616,126458870874145),(617,4612122917622981582862),(622,10671595665),(623,5111746641952664570115418902356000),(628,102264782405689),(630,8855419053355559501905),(634,1040455770481967273),(635,8043708259925788049435),(640,932341340938920081),(647,1080950781652107297),(650,104576031409769848825667615),(653,1135011022429913265),(654,1080990916444282979),(655,86446239720617418101612558),(656,13429788193594314162220),(657,16108011744),(662,139103389278421),(663,9298212975317508284491),(664,76171182140358783877128334),(665,1135039063399415980),(666,126034464707929516676702239),(669,1040432681274646678),(673,67707963312575267686416417),(676,39881586512057762335782982190780121114),(677,8855491084563197567006),(678,100617059360865),(680,36225641522076948188165793177751781407),(681,16443531475),(682,16443531443),(683,16443400371),(684,15235440819),(686,16376414386),(687,16376283314),(688,16980549845),(690,29319845736435871566487583),(691,1080950781651591198),(692,129204361674911),(693,124259244089494),(694,120410953302170),(695,138553633439954),(696,4868332964279510029748641118535694),(697,8265069173412978876431),(698,129205167120538),(705,15200626076826246447136),(706,1085463728604979342),(708,113811198918822),(710,118211795427478),(713,138550948626493),(714,66498484090637877469454481),(717,102816619511962),(724,37783101309053563100954672),(730,15089887040847405711394),(731,4169450593402606780464),(733,3547451),(735,129207382008023),(736,13960339627),(737,1040449725382910154),(738,86871619608606),(742,968374537144442910),(746,968374535332282392),(747,69823841746828046554751146),(751,927827290380279867),(753,932341340804694166),(754,3547423),(756,14647165183078376472610),(757,8634004010904221769771),(758,8707854109071897649292),(759,3187043),(760,532377691032703401500782886926),(761,3186983),(762,32342123337929554871451679),(765,981871589849776161),(767,1080990919330029743),(768,4169216388078565064718),(769,10552217703737335218207),(770,3481903),(772,981886985562218523),(774,1040432681274695731),(777,114363102126230),(782,927828394321231905),(786,544757696257672149703024877713),(789,4169432579003828797472),(790,972895730301067417),(793,14765744343),(796,37782289436121743336136726),(797,96722773211589328304013344),(799,8486344548204064129192),(801,3481935),(805,93468018745393),(806,102266997989527),(807,18136064262239308747087894),(808,73752592532275843088703636),(809,8855364983771751915550),(811,3514715),(813,1589839391898402848),(815,37782510941178462122401809),(816,129361814882669232803545114),(818,563003285909757984),(821,102816686727334),(822,1017933926738903222),(825,8117414155484147163281),(827,113813011087535),(828,2974017),(829,138553633218738),(830,15771983918),(834,1135031363462176951),(835,103916131229862),(843,563003285842649120),(844,24181431311140196295327758),(845,134155586724023),(846,23879015370781403396653070),(848,103366643867818),(849,9298212958279105437865),(850,94904624852840169098043423),(852,134154512982199),(853,86441553765684210439553055),(856,14698602667),(870,120411020517526),(872,120410953359561),(879,126037084298715317290639386),(883,129208120066218),(884,118209782390937),(886,129208120066221),(899,120410953089199),(902,118210050842783),(904,120960977658058),(905,12617998519),(917,129208187412646),(926,129207314636983),(940,9298240006267967611082),(992,14206428078128464511811598),(1034,11585361481450796834863),(1035,12322934001327489499206),(1039,3383583),(1045,2213825479221526609942),(1046,1080987066072694873),(1047,10551947470165694996502),(1049,3547457),(1050,194067560792096),(1052,8264979067335235330075),(1055,3383599),(1057,29319698112917294823981078),(1058,279803768724178316658479456278),(1059,3383611),(1064,13893165238),(1066,2213825487468602114080),(1068,96768164479022),(1082,1441214006924009504),(1087,10551947470165694996494),(1090,1040440377856114857),(1092,123155906691105),(1095,3394610777814538207261),(1096,968374535870169230),(1100,118211527385238),(1101,14508844018487257410519054),(1108,127008761258150),(1109,1013428124329910414),(1115,932341340871843994),(1118,3514721),(1122,2213825487468333629454),(1125,24181431311148993462222862),(1130,3383643),(1133,3416379),(1135,86322065391674),(1136,508960089575907360),(1142,1040432131183337622),(1144,3416445),(1146,15100985468),(1150,123709622239385),(1167,3416411),(1171,13960339654),(1174,1040432130981970062),(1175,1040443126635159694),(1177,126454306676795),(1180,842268248410013742),(1181,2066251526631850164238),(1184,113812004274351),(1185,1035930179481075739),(1186,72543814295617704243101838),(1187,3481969),(1188,1135030266030686301),(1189,11745411121),(1191,1080987070167130256),(1193,94905289007684416478355482),(1196,1013423729169260689),(1197,792727553399988360),(1201,1585388571379564576),(1204,119311374598343),(1207,11142315338119445266446),(1208,2213825487468602064910),(1211,927841589400035343),(1213,15772434587),(1214,15772434575),(1215,127008023118031),(1217,132501755133982),(1218,3481963),(1219,32644945066126123295170586),(1220,103915594293390),(1221,96218677321870),(1222,96218408771726),(1223,12215058489),(1224,3416427),(1225,131951059410991),(1228,1035946125889749142),(1229,972895730905194646),(1230,1013428127551529110),(1232,13577366650333239574576),(1233,1040449725315760270),(1240,100615380688935),(1251,10551893420373096783894),(1254,118211594494102),(1262,14765744338),(1263,1441220603993653277),(1265,13356005721448725102666),(1269,134702725243050),(1270,29319698112917294823981070),(1272,1040449725517127830),(1273,104576695564622343550132250),(1275,13960339611),(1287,1085494518957400233),(1288,1585320400450560032),(1290,1040428282691272873),(1294,2213875027614258954266),(1303,1135011021960085660),(1309,138554908508349),(1313,29319845686869884500394006),(1319,29319845682389375690997777),(1322,15839617250),(1324,129206576603278),(1334,9298140877039728304144),(1336,34155069322960886986653713),(1339,1085496717980852429),(1341,9298140884736309698590),(1342,37783101309053012942479389),(1344,1080990919330308294),(1348,2213861508018545573910),(1349,1441220604195176480),(1353,4169432579003828666385),(1354,1878069771875745852),(1359,1441220604195110944),(1365,65288746528717261354746001),(1370,1558361475654434842),(1385,824258249557745814),(1396,15089945614031377539106),(1400,113810125045910),(1404,8892371093253319475216),(1409,1040432681274695830),(1410,13578244852258764619808),(1411,1711489362825216060),(1413,1040455772025569454),(1415,1441184319573041169),(1416,8265082711149895884847),(1420,1013428125940572305),(1425,1630414672719790122),(1430,118211393167510),(1433,129207784546474),(1435,927828394320977935),(1436,563003283762053149),(1439,7600896314770914394139),(1440,8855274911783164182555),(1441,12987070831177165439005),(1442,1085496717980573866),(1446,96768768688283),(1451,309517351944682983435171766286),(1455,101716571013289),(1459,8043708243427744768027),(1461,981868288160776281),(1465,12322906976431257542726),(1471,7969961829223346978968),(1473,12416573609),(1479,13355929156955920621615),(1486,123159664853081),(1488,711652310518538270),(1489,1080981022584717456),(1491,12322780866295170981919),(1492,968374536943952026),(1493,11812593830),(1494,129208119705630),(1495,15771877406),(1499,1080977172481187921),(1501,12987016787981637378080),(1507,9298086833846011830353),(1510,252227419736555537),(1516,1013406134097330321),(1518,1058472370632253582),(1519,8634098664021563957402),(1520,129206173646957),(1522,13355924648408021327914),(1524,968375087236792473),(1528,124806650757288),(1531,111613048217770),(1534,129207314825403),(1544,584374197137547170308611612812),(1545,127004197077022),(1547,8375664084311025746090),(1556,264946977058585753522872246294),(1559,1053944579600277547),(1562,225322920576877649162462814222),(1567,1441214007192444960),(1577,94907429095759373452927002),(1583,175928370495513),(1586,563003285842657312),(1587,166029410197518),(1590,7674566196924947480712),(1596,539769061058762446553242501160),(1598,9298212975316300472413),(1599,7969817691493806317718),(1602,8855491099955487432747),(1604,7600896314764337471503),(1611,1134990677303369817),(1612,837753100084912186),(1617,264946977058585738679398121486),(1619,9298140900131283918875),(1624,11843791580102031720474),(1625,9298212957725321977899),(1626,129207784521915),(1628,1040432130646196270),(1641,118209782218911),(1642,1035947771532107803),(1644,15237573604870793191453),(1653,264946674421302480245042307086),(1662,1035930730914758806),(1664,1053965468711075873),(1667,95664692748331),(1674,132503030833198),(1677,37782879822005744863281169),(1680,32341680530503392922173457),(1682,1008926173902356513)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568065 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16dc32085350acd 0xfe16e851316e6 0x15e60981590d91 0xfc35d81590e2d) (w 0x7c0e482a900ae 0xccc1f380710b42 0x109421183df064a 0x143c02e80b91132)) (q (w 0x17ec30e843f0b46 0x1f40a6803b02ce 0x112a00fc3a90046 0x190448f8515093a) (w 0x340201dcb7306aa 0x161c01d803f8102 0x1f469281570752 0xcfc1998325093e))) (q (q (w 0x8c00f84450172 0xbcc0d1403b87ce 0x247c201805785ea 0x34045b983550c82) (w 0xec0ee80390102 0x5341f384191556 0x349444482230752 0xccc192849f00fa)) (q (w 0x7c22280b9067e 0xad429d403b8046 0x98416281e280df 0xc406d8be9125a) (w 0x150c08980eb0056 0x1f40a6806f00ae 0xe2405c81570446 0x169401184450296)))) (q (q (q (w 0xea45b986470b76 0xc9424f807d1a4a 0x222421d82fb02f2 0xcfc199803b0846) (w 0x8c00f84450172 0x7c22280b9007e 0xa8c19f83330046 0x167201dc023003e)) (q (w 0x15642a9888500ae 0x169402e84d11502 0xbec0da8223084e 0x52c1c3843b1112) (w 0x2e402e403f888a 0x7c222803b007e 0xfb4210403f8046 0x111431682a280df))) (q (q (w 0xec011801f007e 0x52c1a684d0803f 0x7c2228889078a 0x564363403b8046) (w 0x8c0b3843f069a 0x1c9401d801f079e 0xf3c0b3843f069a 0x7e01d801f0046)) (q (w 0xca401dc0770841 0x12fc138803f933a 0x2224009843f00ef 0xcda05bc14d02ce) (w 0x53425f803f04e2 0x78a06dc023003e 0x36c268414780c2 0x10fc26840db8046))))) (q (q (q (q (w 0x1da06dc02301b6 0x11141ec803d033e 0x8c0a680b701b6 0x744054403d803e) (w 0x10c010802b0256 0x12fc21c843d033e 0x53400f807d0016 0xf4222816707b2)) (q (w 0x189409540778046 0x10c010802b016f 0x10e01184d08043 0x2c021843f097d) (w 0x1f40a6803d00ee 0x2c25f403d803e 0x7c03e814d0087 0x2a03bc03d069a))) (q (q (w 0x36e01e807d069a 0x78a037c65100dd 0x14c40aac98704ae 0x1bc0a183910a22) (w 0xd5414a828d01ca 0x84c68080570346 0x20c37380170032 0xac01882d500fe)) (q (w 0x4ac066811301d6 0x34940ab801f029a 0xf41a6849f00fa 0x1dc44482230072) (w 0xa8a037c0db0046 0x39601180770172 0x5c04281cb01cd 0x86c2f68082810b)))) (q (q (q (w 0x21402b81a30a36 0x394212832d0286 0xe401e801f029a 0x29405180db1112) (w 0x8c03b822300de 0x50c10b8c10810b 0x20c00b80190346 0x2142a1802b00fe)) (q (w 0x36c03780a3014a 0x1dc11188890072 0x1be00f8023029a 0x150c099802b0459) (w 0x2164448223029a 0x21412f816d0015 0x1f4220803d003e 0x10fc44482230072))) (q (q (w 0x11a042c02300de 0x49468085110472 0x78c00586e70722 0xb402c802b093e) (w 0x7c022809b005e 0x1f46928157007a 0xe421d84410286 0x1bc21f88890446)) (q (w 0x55429940478046 0x3ac1c883550a22 0x20408f80cd1a02 0x88c01c8d250016) (w 0x84c02b849f1112 0x20c00b80d501b2 0xb54023826700fe 0x55c0a18039010a)))))) (q (q (q (q (q (w 0x10ec22082231112 0x1f40a6806f087e 0xf601e801f0046 0x10e421e82e50041) (w 0xf640b38077033e 0x8c00f803d088a 0xbc636401f829a 0x15b40f280190da2)) (q (w 0x11140a68109043e 0x6600f88890446 0x88c082857500b9 0xd1c02e4021803e) (w 0x4a2011c01f0446 0x77201ec0a305d2 0xb54178849d0b52 0xd54465854300a6))) (q (q (w 0x29417e849f0016 0x72c1d480d300e6 0x256c03f823904b6 0xb40f181a3002e) (w 0x34940ec81eb03e2 0xf40108d010032 0x88c08288890072 0x8c0a6801f088a)) (q (w 0x10e417280b6802f 0x102411f40198072 0x46a010c4bf0256 0x84138847f007e) (w 0x12fc052823e8043 0xfc0054023823e 0x8404b802304e2 0x7c0a681050072)))) (q (q (q (w 0x3b2011c017087e 0x53413884bf079e 0x5c1a6803f066e 0xf641288166805b) (w 0x10fc21c84b3033e 0xb600b814d005a 0x4144fb83cf0025 0x4e00b801f005a)) (q (w 0x10fc19f862d00b9 0x31fa016c01702ce 0xbb40d1805d0172 0x50c1c4803d025e) (w 0x53425a8ba3005a 0x7c08285a30026 0xb600b8167087e 0x10fc01681030085))) (q (q (w 0x5c009814d02ce 0x8fc20a86a8805b 0x2dfc07884bf0256 0x8c00c80390042) (w 0x7c0a68105005a 0x4e19b80170026 0x42c0a280bb00b9 0x4e009814d003e)) (q (w 0x5e394882d13d9 0x662128233084d 0x7e2f289c703c5 0xfe409e83ff0611) (w 0xde418280c9095a 0x8631085cb0cba 0xae2011c65b0621 0x3440f1402d9706))))) (q (q (q (q (w 0x10e41c87cc807b 0x6c40e0820b1605 0x7402280dc808f 0x2a240568081008e) (w 0xb3c08783230552 0x88c02f89490b26 0x15e1c9859f026a 0x1c243f084670141)) (q (w 0x43c06e80010fda 0x319c2ee899111b6 0x88c28f85e10c0a 0x3c0c14001826a) (w 0x113c1f38a0f06a6 0x167c4a4819303a6 0x43c00084c70102 0x147c2ee891f03c6))) (q (q (w 0xc0a000c1350446 0x9dc2398309027a 0x284423782db027e 0x1da438082c70142) (w 0x43e787cd0f02 0x1814310865d18ce 0x17742f0881f11b6 0x15c0f180530a3e)) (q (w 0x4d4111839300be 0x193433d4001821e 0x2eaa007c4c70102 0x1e2c18a86bb04ae) (w 0x1dfc0d88323001e 0x10c07c8609194e 0x328c022858480af 0x3c0ad878b0d76)))) (q (q (q (w 0x1e440d8832308ca 0x1be3c1877f0ec2 0x76c454800f0661 0x3e26381b10646) (w 0x1de416e8c650ed5 0xaa44a5832680e7 0x1b241128c2880ef 0x12c0238585015a)) (q (w 0xc8c0078077008a 0x15c03780730362 0x52a007c3930b3e 0xc5404a86bb0b2a) (w 0x2e4040878b06aa 0x9342a8800b05aa 0x1824653877f08ca 0xe4c075804301f2))) (q (q (w 0x2e42a8404380a6 0x1dfc3b087910102 0xac401040578f06 0x134c3fc8c970dde) (w 0x2b405c865d1422 0x802010c05f0102 0x2041f780b90562 0x1cc01087bd0fce)) (q (w 0x86029839300ae 0x15e3c189f30f15 0x17d43f08c7d0cc9 0x319c01084df00ae) (w 0x178440f891f0c0a 0x167c02181390bba 0x4d400781e300a6 0x17a000c0010726))))))) (q (q (q (q (q (q (w 0x6000800f8026 0x2b40e082551755 0x860d8804f0276 0xc4c160808f1511) (w 0xc3418e80210116 0x207c42388bd1422 0xaa418086210c52 0xb743e787390646)) (q (w 0x1f6c238846d0f02 0x207c3108c5e8043 0x2b405c82270dc2 0x3407a82c28087) (w 0x20fc423822712de 0x31e40638621103e 0x24c3348a11061a 0x7844b8823d0476))) (q (q (w 0x14c02180810faa 0x11b4238802103c6 0x167c3ed82dd049a 0x1ce41c987bb0ed2) (w 0x1f3469287810f9e 0x72000c1350002 0x168c000400d815a 0xd14154860c8003)) (q (w 0x20bc2ee88db0c72 0x8607c82dd001a 0x10e3dc812d0499 0xb7402185a30f55) (w 0x167c000877d0f72 0x7e437681be809f 0xc841a684c706d2 0x15e2638a0f14ee)))) (q (q (q (w 0x126a033c06704e9 0x168c3c1406f87a2 0x1aec02486690622 0x10a403381e300de) (w 0x1ccc3c2834d065e 0x1dfc2cf804f0f22 0x210c58881fc8093 0x9141f689f1015a)) (q (w 0x4d44bf83a907a2 0x168c1a6842901f2 0x15c197806703c6 0x12602f8049009e) (w 0x2b442186390fcd 0x52c1f6898f13e2 0x25fc1d483c3048a 0x168c07c834d0852))) (q (q (w 0x124027859f0ec2 0x13c0248766809f 0x13e19780668093 0x1b0a02bc7a90f76) (w 0xea41e884b1038a 0x168c21487cd124e 0x1f3c39c834d065e 0x1ea402b87bb03c6)) (q (w 0x1243b480490002 0x12600987bc8003 0x6000815d0b46 0x15e12583bf0b05) (w 0x11440f8603008d 0x3e418283270c42 0xd3419781f280cf 0x20405c801680df))))) (q (q (q (q (w 0x12dc36580890096 0x1dd43f187b5026a 0x70401640178f8e 0x20142fa81e31606) (w 0x8c056880d0616 0x20b437582b10196 0x1f8c3eb878d026a 0x8e00087c70eea)) (q (w 0x78c016c059008d 0x204402804b8bea 0x1f1c00b80230172 0x1f5c3c687b50eea) (w 0x7ba00bc001075e 0x1dd42fa81e30042 0x1f5c00b8071100a 0x5e00087b50f1a))) (q (q (w 0x10b4011c1770cd1 0xd540f4407389d2 0x23b43c581270ab2 0x1de0d880811606) (w 0x1dc05680b900e5 0xec447081e30362 0x1ce3be87830efe 0x1a640f18045008d)) (q (w 0x1de07c83550bea 0x160a03ec04703c5 0x207c1d888e107ea 0x164496407f905e) (w 0x1f842a48be503b2 0x4d42ff84c1098e 0x2e4100408381f2 0x21d43f082b10102)))) (q (q (q (w 0x1fc04181e30bea 0x177440f89910c42 0x1fe039805f105e 0x68c2ce82171755) (w 0xb540938b830aaa 0x2c0c0e088ed1012 0x78c0d88021003a 0x3e41d888e100ee)) (q (w 0x152203bc05f0102 0x20403b87e10096 0x3e409a807f015a 0x12e039805f0016) (w 0x2eac158823900cd 0xb40d880b90dba 0x6542308308805b 0xeec2bf82af095a))) (q (q (w 0x78c4708875076e 0x1afc16c82d7005a 0x188432e805707f6 0x183a016c7350f5a) (w 0x63c0478265052e 0x11c0f182430d4a 0x1c05680810f66 0x211c43f882f008a)) (q (w 0x1cd43d5802d103e 0x1e039805f0096 0x160c544842b061d 0x1184231857f0862) (w 0x20bc5218843103e 0x244144402d81f2 0x197428a8bbb1422 0x12e2ee881f123e)))))) (q (q (q (q (q (w 0x205c16b86430505 0xc94047808715d2 0x109431581e7061e 0x15dc2bf84350862) (w 0xb405684290af6 0xec42b2846308c2 0x23540db842680af 0x2eec0b4865d064a)) (q (w 0x1594231804b00ae 0x2b4040877306aa 0xec43b68731005a 0x1dac3b287670ec2) (w 0x8c5dd4007800e 0x8e3708b6b0562 0x114154894b1275 0x8c05c80471606))) (q (q (w 0x15642f840238362 0x2c0c4768045024e 0x6c401180ad008e 0x1da427688e103c6) (w 0x1c3d487cd0f76 0x67a003c0170002 0x12fc21f843904a2 0x8e075810f02fa)) (q (w 0x17744c8851d13c5 0xed435d8023026e 0x1c43c583550752 0x13a2016c5a10f22) (w 0x10ba025c2a90866 0x1a541cb89a1008a 0xb402581770c8e 0x5c0d885a10f22)))) (q (q (q (w 0x1e2c1aa800b0002 0x80a016c00700e2 0x24ec19284e90172 0x78c64482430956) (w 0xd5400b8135005a 0xb600380710f16 0x2e0c2ac81d50571 0x2c0c0e088ed024e)) (q (w 0x8c55a404b8362 0xed419286bb084e 0x19641cb8ba70752 0x322412180150c8e) (w 0xb4056804b03c6 0x1dfc3c5800b06aa 0x5c09a87850e66 0x8e00380710002))) (q (q (w 0x164158842f00cd 0x12c36780b90036 0x168429787cb14e2 0x5c00081b10042) (w 0x8c07c800700e2 0x30d42d08cb28043 0x78c1218053153e 0x5c40f86210042)) (q (w 0x86011800700e2 0x78c02280ad008d 0x84355887f105e 0x16843dc40218046) (w 0x12c0f1402385ba 0x20bc16180ad03c2 0xfec310881f108e 0x13dc3d387b30046))))) (q (q (q (q (w 0x409a80210efa 0x860038071002e 0x144c5d58239039d 0x6c42d087db05ba) (w 0x8e03887d50f02 0x25c416e85a10fb5 0x78c121805303c2 0x1ea43c087d50046)) (q (w 0x1c03880170042 0x168453e87788043 0x1d841aa80030dee 0x843b987690eca) (w 0x1e00b800700e2 0x210c02280ad0031 0x25fc0f183a90316 0x2a042638805009e))) (q (q (w 0x1f8c1a6832f0852 0x5e3c683af0f8e 0x238400cc3a9124d 0x13c011c1e30043) (w 0xb63c1877f065e 0x131c02f81410699 0x1c0a025c0070002 0xb6c01980290262)) (q (w 0x11450e89a305aa 0xbf40c581e1081e 0x23840da81fd0fc2 0x25fc0f183a90486) (w 0x12c02f834d009e 0x4d400b802d01f2 0x78a00bc0070002 0x68402780450316)))) (q (q (q (w 0x1c43c687c7100a 0x694056827a8053 0x13a430082431276 0x13c21f804503c6) (w 0xb63bf834d0342 0x6c12182b1064d 0x13c21f804503c6 0x3e402f834d0342)) (q (w 0x400b8029005a 0x1a045914017800e 0x1140cd80150b86 0x8c3e681a10872) (w 0x13c0f1824303c2 0x2a0426084c70faa 0x1f5c3dd834d065e 0x5c39c87cf0f02))) (q (q (w 0x2f200ac0070002 0x5e0308209023a 0x11435c83bf13d9 0x10a44288775128a) (w 0xea4470401b8ed6 0x6c00b81e312fe 0xd343ba81350ed6 0x5e3b480f90ece)) (q (w 0x1144c783ef11e9 0xd3400b81a111fa 0x43b487670ec2 0xd02000c015000e) (w 0xc401c80bf0d0e 0x8d449680470676 0x3c00040078362 0x1e03080068003)))))))) (q (q (q (q (q (q (q (w 0x12ba00ac15d0091 0xd0a00bc3ab08e2 0xaac2da801b8672 0xc5c02f4023802e) (w 0x14b417040298002 0x131c1af832100be 0xb601485a50002 0xe3a018c66d0ecd)) (q (w 0x63414e872b12f6 0x69a01cc4c70102 0x131c23c875900f2 0xe401485a10702) (w 0xc42638001005a 0x2ce2014c001098e 0x1e0c2cf87910b26 0x7c334402d8df2))) (q (q (w 0xbc64c84ad125a 0x2b405c845f0d62 0x237c2b6828f043e 0xb43bf877d0892) (w 0x24b200fc7830002 0x11464481e30d62 0x1df409a83f108ae 0x7c3c683b10efe)) (q (w 0x7e000877d0f06 0xc8c154864f00a1 0x15fc10284ac805b 0x207c310865d0602) (w 0x164c01681e3138e 0x41f8801f0b3e 0x81c0168d068063 0xc43d98b3f0bbe)))) (q (q (q (w 0xc600f8029026a 0xd4c32e89630e21 0x14c09c869d103e 0x167c2c9801d03c6) (w 0xa3c07583cb003e 0xc40568427064a 0x2e3a01cc00107e2 0x2d0c262836f0a42)) (q (w 0x22f42f7814b0d06 0x46436e85e9130a 0xab430c861b0476 0xb0c50e82af0562) (w 0x740f181e106b2 0x1cd43d986fd0bbe 0xf2c07580390f5a 0xc405686cd051e))) (q (q (w 0xfc429c801f0052 0x41c147401d8002 0x2e0c0fd82b90172 0x271a018c3f10646) (w 0xb84056842906fa 0x7942418487139a 0xe61f889dd08be 0x129c22f86650f71)) (q (w 0x78c01c8107043e 0xfc400f801d0062 0x34016401d8002 0x15cc2658952801b) (w 0x1c0c077800d03c6 0x1f02006c2dd026a 0x273427380ad034a 0x15cc0f084f3065a))))) (q (q (q (q (w 0xc44ee81e303ca 0x1f842cf87e7001a 0xa409a83f1003a 0x3602f801f0002) (w 0x5ec24080e305c1 0x761f889dd090a 0x282016c1b100be 0x2d044ee840b08be)) (q (w 0xec43a087f10e16 0xc609a805308ae 0x1ed40f082431439 0xc43d98b3f0bbe) (w 0x17c1f88237026a 0xa4000802d03c6 0xb6006801f0b4a 0xc60d8801d0f79))) (q (q (w 0x1ef405680eb051d 0x78412184011136 0x169201cc1350ae6 0x1f8c01c81e30062) (w 0x7c006802d0fc2 0x3600a80290002 0x3400ac0050ecd 0x3600081610002)) (q (w 0x4006837300bd 0x3621f86cc8003 0xfa00fc467111d 0x1e22014c27105ca) (w 0x3e43e9402d8002 0xe61df8a928063 0x42d0809f0fbd 0x2b4a01fc0010ee2)))) (q (q (q (w 0xfc401404784d2 0x9240c4403f8002 0x2a7c61f8277048e 0x207c46d8621068a) (w 0x18e441782070bba 0x5d2024c0f905ba 0xb0c5458a9f011e 0x207c46d8621068a)) (q (w 0x12e07c82dd0bba 0x1e2202bc2cb14b1 0x31943ef40598062 0x19e3e9806185ba) (w 0x4e2039c7890b46 0x15602987ff00aa 0x192c1a98be1039d 0xf9c02281f508a2))) (q (q (w 0x19844cc81390cae 0x1fa402480ad0096 0x1f4c16e84fd0ffe 0xb74039805503c6) (w 0xfc02c83930f12 0x11452c40558002 0x2b402582cb0272 0x1ffc3d887e90092)) (q (w 0x1cc03387d309fa 0x402c80550f12 0x1f0c0008771007e 0x2a542ee40498002) (w 0xb7431c882f0af2 0x195c0db856e8097 0x12c05686610ad6 0x161c2d187ff0a26)))))) (q (q (q (q (q (w 0x2562025c7d305ba 0x1b1c0f1805b07ee 0x73c11c824b0486 0x1ec42d187ff0a26) (w 0x1ff43e980610096 0xb401882dd0992 0x1f0c024803f0002 0xc600087710002)) (q (w 0x250c3ef802901e1 0x1f0c075821f013e 0xa609a80310002 0x13242b18b070b7d) (w 0xb04130818d0abe 0x1261f888db11e2 0xac4056800d0401 0x188c2ee8a8b026e))) (q (q (w 0xb7404f87df0092 0x401680290f86 0x43b88031007e 0x52c4cd8142801b) (w 0x9a40d581a28053 0xada016c2a1054a 0x1f0a018c3f1139a 0x600680130002)) (q (w 0xbfa006c0130f85 0x116a01fc33b06ea 0x1c1c0f140498eb2 0x52c01d80288097) (w 0x11da014c1430652 0x78a01dc1e300d2 0x8c40f140558356 0x16e0f881e280b3)))) (q (q (q (w 0x78a030c1b103c5 0x6b40f1406780d2 0x1ce12981e280d3 0x78a03bc94103c5) (w 0x15a40f140799312 0x20e4c581e280ff 0x2c2a042c2210c7d 0x28540f140878442)) (q (w 0x22e5a681e28113 0x78a047cb5f03c5 0x2f640f140918bc6 0x25660b81e28127) (w 0x78a04bc5ff03c5 0x2ea40f1409b8cee 0x28618381e2813f 0x78a051c46903c5))) (q (q (w 0x22dc0f140a58656 0x2fe20b81e2816f 0x78a063c36503c5 0xbfc0f140c98a02) (w 0x1ae110806a8197 0x78a066c58903c5 0x88467e40d184aa 0x35627a81e281a7)) (q (w 0x78a06cc22103a5 0x77c0f140db83ae 0x38e11081ba81bb 0x78a072c5d703c5) (w 0xc8c0f140e7845e 0x26604c81e281db 0x78a077c54d03c5 0xdc0f140d781ae))))) (q (q (q (q (w 0x3c609081e2806f 0xdb207ac98d03c5 0x18c0f140f98442 0x40e10581e280c7) (w 0x78a083c92f03c5 0x13c0f1402d805a 0xfe01f81e2809f 0x2f72003c00703c5)) (q (w 0x11ac1a7410980ca 0xa62c68028821f 0x36626380d90101 0x1261b5810d0091) (w 0x24603380f50121 0x2eba086c0010e49 0x13c38e41138002 0x429187150237))) (q (q (w 0x1e0a090c011023f 0x211c45e82bf0962 0xb5418186210c52 0x2a410e813104c2) (w 0xf94055894f0206 0x2e741d4807b030a 0x9c2e080b70472 0x216405d80b503b2)) (q (w 0x1f465c80f5020e 0x47c033812100c2 0x35c065407b8a46 0x222400382228153) (w 0x1e02e8013029a 0x32e23d80f5016d 0x1742918061000e 0x48a003c07b029a)))) (q (q (q (w 0xb2c309407b8002 0x1ec08687c30176 0x438e40d7800e 0x1c037805e823f) (w 0x51c42c406f81ae 0xb740e782390ace 0x1ca42d0872d0a96 0x18400380010e2e)) (q (w 0x1be03780d700f6 0x3d42e084bd016d 0x1840378067092a 0x1e06b800700f6) (w 0x32c0038013023d 0x1c0a6805d00c2 0x438a400781ae 0x68c68a80a880df))) (q (q (w 0x612051c0070146 0x1ba40a480f10192 0x7e403380bb1122 0x13242d181610146) (w 0x1ec08680070142 0x1ec000811a8143 0x12b43de40a38142 0x29c314845f117a)) (q (w 0x1a1c5ce803b060a 0x2dc05a8239048a 0xe8c08183cd004e 0x3d40488859020e) (w 0x13c0518067092a 0x28407682a900c2 0x28a003c07b000e 0x53405080610196))))))) (q (q (q (q (q (q (w 0x15a003c00700ba 0x1d43ef81090176 0x4340328771021a 0x3fc4998a1c804f) (w 0x78405d8af101d6 0x1ffc3c487c30486 0x9c3b887fd021a 0x612013c00d000e)) (q (w 0x5241e883c30052 0x19430980ff0b46 0x9c3e180bb15e2 0x1ca2013c10d0ee2) (w 0x249a010c32f0042 0x84390819f0782 0x8638e832f069a 0x167c3968a7b0cc9))) (q (q (w 0x9c38b802102c2 0x844c180070002 0x1e0008027000e 0x1c010c0130e39) (w 0x2ec14d40078002 0xee00880068053 0x9c01d802900bd 0xec44704007800e)) (q (w 0x1ca4390871b004f 0xfc35a40298002 0x2e8401c85d5008e 0x17c2bf857b086a) (w 0x10bc58240398e52 0x198c0228833128e 0xe45dd85710cd2 0x1c94077801d06a2)))) (q (q (q (w 0x1ca439083b100be 0x1c089806f0e36 0x1c01485a50002 0x1df2014c011003b) (w 0x287201cc0070bd6 0x1df45b380390bbe 0x2ec078403b800e 0x11e23d807c807f)) (q (w 0x2662027c0bb00ea 0x13c014405787e2 0x15a014c05f003a 0x2edc470404f8176) (w 0xa3a032c00700af 0x5bc01d85df01fa 0x1df401c88e1096e 0x2ec0408243000e))) (q (q (w 0x9e400e802900ca 0x9e02f8029004e 0x103467540398ffe 0x1c2c0b784b71326) (w 0x20146428355003e 0x2ec0b280810fae 0x1c3da878d0eea 0x7401380390f8e)) (q (w 0xa63ef80278052 0x1dac00e83eb008d 0xe1201cc029004e 0x38c0b7870301c2) (w 0x59404087e103c2 0x1ef43f182430176 0x1dac3c180290072 0x76003801d004e))))) (q (q (q (q (w 0x90c54f86790791 0x211c40a829e804f 0x215431082a9034a 0x7841218c3f0322) (w 0x1c02780048053 0x37201cc10d0f86 0x2ac15c404f82e2 0x22ac02a80410542)) (q (w 0x1fc33e80a50ab2 0x1c2d0899908f6 0x452020c0bb0126 0x1684031405584c6) (w 0x1043fe809f00aa 0x1e2405d8093009e 0x1dc43d887c30ffe 0xe4086801d000e))) (q (q (w 0x10e426480e88083 0xfc405d86cd0062 0x13e0b88cd28063 0x4343b887c3003a) (w 0xb044d888c480ab 0x211c3638cd5009a 0x1544998c3f0c42 0x2ec01882431632)) (q (w 0x1f0c3d887ff0f12 0x4340208007003a 0x168402440318ee2 0xc400e84c700e2) (w 0x27432383968083 0x1df435d83b5009a 0x73a024c243000e 0x1cb411c82dd0a96)))) (q (q (q (w 0x2ebc03085a107ba 0x7438a87290e2e 0x11a02ac0310002 0x15401880110202) (w 0x9c2d0872c80ab 0x1c6c1b98c130e3e 0x1c38e87290e2e 0x1540008031003a)) (q (w 0x30bc0798a1c804f 0x1406c82db0ed2 0xc3b382430dee 0x2c6402440638ec2) (w 0x1e04038878b06aa 0x1df43bf81650176 0x9a024c063000e 0x2c6402f40418082))) (q (q (w 0xc402a802700c6 0x6946294065803a 0x13431088c5108e 0x1f5416d8b0f01e6) (w 0x2152026c7090d92 0x7841218029030e 0x1c041da80ce8053 0x13401482db0d66)) (q (w 0x2ec02782430076 0x19402f801d02ca 0x7403180490082 0xa601380550062) (w 0x32144b882dd03dd 0x2c640388993081a 0x1dd43c687c702ca 0x1c02a80270052)))))) (q (q (q (q (q (w 0x760078031003a 0x93422f86330939 0x1c5c39682dd0e3a 0x168c2cf80010e42) (w 0x60008021003a 0x7200bc0170035 0x1374000401b8b3e 0x9e01f80008043)) (q (w 0x6c40186970fa5 0x168c01c87890fbe 0x904067401b803a 0x149c0fc81a28053) (w 0x283c4be8a551122 0x400e84c70422 0x1ec0b2805e8063 0xecc0d940398002))) (q (q (w 0x1f2c3dd877f0d82 0x9c15487bd0f4e 0x6c2cf800701da 0x1ec01c8021003a) (w 0xee05d8080804f 0x1b043de865f0efd 0x1c3d387cb0f76 0x1ee416e8042807f)) (q (w 0x293a020c0070efa 0x1e4435d835508ca 0xa2021c7810f16 0x1f6c40486cf178e) (w 0x31f46908a6c8053 0x10c01482dd049a 0x1f82014c0070082 0x1eac3f386c51a36)))) (q (q (q (w 0xfc01d80290f06 0x167c0038021004e 0x403d801d0036 0x9fc37f40218072) (w 0x8e43dd877f173a 0xf741f580b50176 0x60008061008e 0x7a013c24d0f21)) (q (w 0x1c3c3ed852f1966 0x13340208027049a 0x164c4a480010062 0x1ec2cf80390042) (w 0x168c00e801b000e 0x9ac000c00f003a 0x6e1758000800f 0x200ec1ed0001))) (q (q (w 0x444000401f83ee 0x9e08580008043 0x2014c1050001 0xb440004031859a) (w 0xee17880008073 0x201fc2d30001 0x16c000404184da 0x11e17780008087)) (q (w 0x2024c2ed0001 0x57c000404d80ee 0x1564f58000809f 0x202dc0850001) (w 0x1a1400040619272 0x1965fe800080c7 0x2033c69b0001 0x1a84000406f97ee))))) (q (q (q (q (w 0x1de335800080e3 0x203dc6a30001 0x1c4c000407d812a 0x21665a800080ff) (w 0x2048c59b0001 0x240004093822e 0x25606380008013 0x204ec0f70001)) (q (w 0x34c000409f8976 0x28e10780008143 0x2052c1510001 0x36c00040a78e7a) (w 0x2de38680008153 0x205dc0e50001 0x39c00040c7899e 0x26604c80008193))) (q (q (w 0x201bc0370001 0xd1c000403d807a 0xd601a80008197 0x68a000c06d0001) (w 0x1f0a030c0610106 0x31c0304037806e 0x1b651d855c80c3 0x1660e681c700b1)) (q (w 0x1dc2036c06d0061 0x1c92041c67d0122 0x1f401680ad1056 0xb540ce82390426) (w 0x25ec0148071066e 0x20c075867d0ee2 0x1c60648770805b 0x1c4020840700d9)))) (q (q (q (w 0x10c01684c90ee2 0x10c01f402d806e 0x545ab8768806f 0x1c543bc87730eca) (w 0x84c0248051009a 0x11401c803d008e 0xfe016804300c2 0x1c543b2814f0ed1)) (q (w 0x1a406680730132 0x184044802f17be 0xfc0d180d5007a 0x10c0168037000e) (w 0x16940018a2e805f 0xe401b803f005e 0x25a4060402f8086 0x33403981c302ce))) (q (q (w 0x1a4044808f00b2 0x4c19b80490346 0x1c01c802f029a 0xbe01680370086) (w 0x1daa01bc04b00bd 0x1dcc3b2876902a6 0x14402680370e2a 0x11410d8049091e)) (q (w 0x31c03081a301a2 0x168c02180bf0072 0x1da2017c02d005e 0x1de43b98765037a) (w 0xcc428809a806f 0x22c0174033805e 0xdc3ba40398086 0xc42ae801b0982))))))))) (q (q (q (q (q (q (w 0x93c0d1800700aa 0x1c54014805100e6 0x8401980430072 0x6e016803d005e) (w 0x2f419684410841 0x155c2b080b30286 0xf8400583910b3a 0x85c10a85a10ece)) (q (w 0x68c03c806f0062 0xe4055849500d2 0x84019801b0056 0x6e021802f005a) (w 0x1d943b482e7021d 0x6c3ba87790ee6 0x3ac014802100a2 0xcc016803d005e))) (q (q (w 0x27c65883028037 0x157c16a83e7012a 0x68c00380550062 0x3ac01c82391a2a) (w 0x6c2cf85a3017e 0x1e0178043005a 0xbc0038029066d 0x6e02180ba800f)) (q (w 0xb400380970082 0x3b400d8062805f 0x1c017859f0082 0x8aa003c0a9005a) (w 0x8c1a4401b84de 0x197400b823b047a 0x6a400d40238c42 0x6e11e81190be6)))) (q (q (q (w 0x20cc00d82ab0189 0x2c405780170cd2 0x207c09c89c7011a 0x8c41f80530046) (w 0x6e1b48084802f 0x1c263832d010d 0x1dc405e80808047 0x2e840b1402d8ece)) (q (w 0x3ac048402f8e42 0x14c19a832703b2 0x1c1218009005e 0x1fc02980fa8063) (w 0x90c01885c50142 0x11143ff8009000e 0x2b4075809c8063 0x2400389c70272))) (q (q (w 0xce004800700a6 0x167c05285a10061 0x277c37b4031805a 0x188201bc7790006) (w 0x68a01cc6f719b2 0x6bc14a816b168a 0x18c03b807f003e 0x32a01ec4c700ce)) (q (w 0x69417c822b03b2 0x1dc03f8199032e 0x1fa01fc00700b6 0xaa4180804385aa) (w 0x207c3028621007e 0x2402980330bc2 0x1c92022c03d000e 0x1160228047807a))))) (q (q (q (q (w 0x126018802d088a 0xaa443a80010f85 0x207c3028621007e 0x1c02980330bc2) (w 0xc401e80470012 0x3401680490b46 0x36018802d007a 0x400380570ed5)) (q (w 0xb622287670b3e 0x1da421a88350621 0x1db436b8005002e 0x1dac3b987790e62) (w 0x343b28007131e 0x1c5402f802d088a 0x1bda016c5a1002f 0x14001876916ae))) (q (q (w 0x1c02987730ef2 0x5c006802d0eca 0x1638a805d0ece 0x8a415481a500ed) (w 0x5e003824310ea 0x1f1a016c59f0001 0x188400b802d0b3e 0x14c2f0881f0c0a)) (q (w 0xb600480070066 0x1ca2018c445000a 0x1c2e6802f0b3e 0x111400280090082) (w 0xbe018871d0062 0xac36f834b0d85 0x2440758021004a 0x8ac0c0805103b2)))) (q (q (q (w 0x1dc03d81a50126 0xc0c15482390482 0x10403f82d50602 0x207c31085dd006a) (w 0x14c01985e10c0a 0x342228009000e 0xff2010c005005e 0x1fc35882d5093a)) (q (w 0x2e8413e86f10196 0x1b4c01a80410b9a 0xbc010871d0e42 0x188400b4021800a) (w 0x14c2f0881f0c0a 0x5e00480070066 0xd42898043039d 0x90c00b87270b42))) (q (q (w 0x1c00985a30002 0x36010800d000a 0x3c00b85a30f8d 0x1c74002800d0042) (w 0xfc40324005801a 0x4e0088004801b 0x4c00280b700bd 0x22f400c84b0800b)) (q (w 0x443a876b0c52 0xd34214832f000e 0x141c98009131e 0x243b885a10027) (w 0x1d9c2cf80050726 0x6600283930012 0x6600c85a10889 0x4c12184990341)))))) (q (q (q (q (q (w 0xe4c004898f0002 0x2f3457c8005000e 0x243b38007131e 0xe2009c0050726) (w 0xfb422380370006 0x2b44f88b2d07ce 0xd340b087690026 0x263c00c87670ef2)) (q (w 0x1c5400283930012 0x1dc400283930012 0x17400283930012 0x4e00283930012) (w 0x141c980090021 0x343b340058026 0x7c599400d814e 0x131c29680230286))) (q (q (w 0x661a984aa8027 0x1d943bc84651089 0x20407c8013015a 0x1d9c3b587750ed2) (w 0x1dc40068007175a 0x5c03a8720801b 0x169400680a506e2 0xc9400c8084801b)) (q (w 0x1d9404080ad010e 0x6c26380070ece 0x4e38a8771098e 0x28c00e85270c75) (w 0xad4159806317e2 0x1814310803f0552 0xcc02985e1103e 0xf40048005000e)))) (q (q (q (w 0x1c94009800d0b3e 0x34009859f007a 0x3600980450b42 0x7c065401380ba) (w 0x3600683370026 0x23841d480c3176d 0x4e003876b0eea 0x3ac33940198b3e)) (q (w 0x1d9418a8ca30d72 0x1194002800712ee 0x10ec035897e8037 0xb7c00d834d023a) (w 0x1d9c0038769000a 0x93416a82e70dee 0x1dcc3bc876908ca 0x4c00c80150ed6))) (q (q (w 0x4e38a8771001a 0x6e40274015805a 0x6602080050172 0xaa401480df0601) (w 0x1405c8be9013a 0x188400a805f0082 0x560098033103e 0x238200cc0190e39)) (q (w 0xe4c2cf87290ca6 0x932004c0070012 0x2401a8a7b0086 0x4c00a87210032) (w 0x4e02e8009801a 0xcdc009803b00fd 0xad403d40158012 0x540068013000a))))) (q (q (q (w 0xcdc049807e802b 0x2600a80130012 0xdcc3b340138b42 0x14c13940158012) (w 0x1dcc3b487790eca 0x12fc00083a90486 0x34003817f0b46 0x10fc1a6800b0026)) (q (w 0x2e00a8009000a 0x1d945ab80030ded 0x2cdc3b987690ef2 0x1c21f834d0016) (w 0x4c004800d000a 0x1c543b88767002a 0x5c3e3400380ba 0x5c00040078006))) (q (q (w 0x168c0078003000e 0x138403140018012 0x2fa42d0862d009e 0x104002843f0172) (w 0x400480030e3a 0x44000c0010e4a 0x2d4013809c8007 0x280010006)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h32 h59 h60 h69 h96 h97 h124 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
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
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u57 := (R u63 (R u60 (R u59 Z3019 59) 60) 63)
  have u51 := (R u63 (R u60 (R u59 Z3023 59) 60) 63)
  have u43 := (R u63 (R u60 (R u59 Z3024 59) 60) 63)
  have u27 := (R u63 (R u60 (R u59 Z3025 59) 60) 63)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4155 u51 51) u57 57),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u18 Z1087 18),(R u34 Z2137 34),Z3536⟩,⟨Z402,(R u18 Z1305 18),Z2361,Z3809⟩,⟨Z647,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R Z2722 u55 55) u61 61),Z3951⟩,⟨(R Z826 u96 96),(R u98 Z1936 98),(R u60 Z3085 60),Z4055⟩⟩,⟨⟨(R (R Z191 u66 66) u67 67),Z1129,(R (R Z2217 u111 111) u123 123),Z3614⟩,⟨(R Z483 u2 2),(R (R Z1390 u95 95) u123 123),Z2380,Z3868⟩,⟨Z711,(R u98 Z1740 98),Z2779,Z3972⟩,⟨(R u82 Z914 82),(R Z2006 u111 111),(R u128 (R u127 Z3293 127) 128),Z4095⟩⟩,⟨⟨Z287,(R u32 Z1190 32),Z2258,Z3682⟩,⟨(R (R Z564 u67 67) u73 73),(R (R Z1470 u31 31) u61 61),Z2488,(R Z3907 u43 43)⟩,⟨(R Z771 u95 95),(R u98 Z1827 98),(R (R Z2884 u55 55) u64 64),Z4009⟩,⟨(R u18 Z982 18),Z2039,Z3382,(R Z4117 u43 43)⟩⟩,⟨⟨Z336,Z1235,Z2330,Z3760⟩,⟨Z612,Z1510,Z2636,Z3930⟩,⟨(R u32 Z789 32),(R u69 Z1887 69),(R (R Z2964 u123 123) u125 125),(R Z4034 u27 27)⟩,⟨Z1038,Z2061,Z3464,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u18 Z1095 18),(R u98 Z2152 98),Z3543⟩,⟨(R u1 Z411 1),(R u82 Z1322 82),Z2365,Z3823⟩,⟨Z654,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3956⟩,⟨(R u18 (R u1 Z836 1) 18),(R u98 Z1944 98),(R (R Z3198 u61 61) u64 64),(R Z4059 u51 51)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1154 u31 31) u55 55),Z2223,Z3618⟩,⟨(R (R Z509 u66 66) u73 73),Z1394,Z2448,Z3877⟩,⟨Z718,Z1777,Z2787,Z3977⟩,⟨(R (R Z941 u27 27) u51 51),Z2011,Z3318,Z4104⟩⟩,⟨⟨Z308,(R u32 Z1200 32),Z2276,Z3697⟩,⟨Z588,Z1481,(R (R Z2537 u81 81) u97 97),Z3913⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1837 98),Z2901,Z4020⟩,⟨(R u82 Z1000 82),Z2043,Z3427,(R (R Z4121 u43 43) u57 57)⟩⟩,⟨⟨Z346,Z1265,Z2335,Z3764⟩,⟨Z617,Z1532,(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨(R u32 Z796 32),(R u69 Z1894 69),(R Z2990 u57 57),(R Z4040 u27 27)⟩,⟨(R u69 Z1052 69),(R (R Z2088 u43 43) u57 57),Z3489,(R Z4141 u51 51)⟩⟩⟩,⟨⟨⟨Z146,(R u82 Z1109 82),(R u98 Z2160 98),Z3564⟩,⟨(R u1 Z421 1),(R u82 Z1329 82),Z2370,Z3830⟩,⟨(R u69 Z664 69),(R u34 Z1719 34),Z2753,Z3961⟩,⟨(R u18 Z891 18),Z1955,(R u128 Z3214 128),Z4064⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1177 u95 95) u119 119),(R u60 Z2240 60),Z3633⟩,⟨Z517,(R u60 (R u32 Z1413 32) 60),(R (R Z2460 u47 47) u64 64),Z3895⟩,⟨Z722,(R (R Z1794 u67 67) u97 97),Z2800,(R Z3983 u27 27)⟩,⟨Z961,Z2019,Z3325,(R Z4108 u51 51)⟩⟩,⟨⟨Z319,Z1212,(R (R Z2302 u47 47) u61 61),Z3733⟩,⟨Z595,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),Z3918⟩,⟨(R u32 Z780 32),Z1850,(R Z2908 u119 119),Z4025⟩,⟨(R u82 Z1010 82),Z2047,Z3439,Z4126⟩⟩,⟨⟨Z386,(R (R Z1285 u73 73) u81 81),Z2343,Z3773⟩,⟨Z622,Z1536,(R Z2670 u51 51),Z3940⟩,⟨Z807,(R u34 Z1906 34),(R Z3015 u124 124),(R (R Z4044 u27 27) u51 51)⟩,⟨(R u69 Z1063 69),Z2102,Z3496,Z4145⟩⟩⟩,⟨⟨⟨Z185,(R u82 Z1119 82),Z2198,Z3594⟩,⟨Z459,Z1370,Z2376,Z3854⟩,⟨Z695,(R u98 Z1735 98),Z2767,Z3967⟩,⟨(R u82 Z907 82),(R (R Z1983 u47 47) u55 55),(R u128 Z3219 128),Z4085⟩⟩,⟨⟨(R u69 Z275 69),Z1182,Z2250,Z3644⟩,⟨Z548,(R (R Z1446 u96 96) u124 124),(R u128 Z2478 128),(R Z3901 u27 27)⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1803 34),Z2859,Z3997⟩,⟨Z970,Z2026,Z3337,Z4113⟩⟩,⟨⟨(R u69 Z329 69),Z1224,(R (R Z2325 u111 111) u125 125),Z3741⟩,⟨Z606,(R u32 Z1502 32),(R u98 (R u82 Z2586 82) 98),Z3924⟩,⟨(R u32 Z785 32),Z1880,Z2958,Z4029⟩,⟨Z1023,Z2056,Z3458,(R Z4130 u57 57)⟩⟩,⟨⟨Z398,(R u18 Z1293 18),Z2356,Z3801⟩,⟨Z634,(R Z1552 u96 96),Z2696,Z3945⟩,⟨Z814,(R u34 Z1918 34),(R u60 (R u59 Z3075 59) 60),(R Z4049 u27 27)⟩,⟨Z1076,(R u34 Z2119 34),Z3506,Z4151⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R Z4157 u51 51),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u18 Z1088 18),(R u98 Z2145 98),Z3538⟩,⟨Z403,Z1311,Z2362,Z3813⟩,⟨Z648,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R Z2724 u55 55) u61 61),Z3952⟩,⟨(R Z828 u96 96),(R u98 Z1937 98),(R u60 Z3091 60),Z4056⟩⟩,⟨⟨(R u69 (R u65 Z221 65) 69),Z1132,(R (R Z2219 u111 111) u123 123),Z3615⟩,⟨Z497,(R Z1391 u123 123),Z2381,Z3873⟩,⟨Z713,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2781,Z3974⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R (R Z2008 u111 111) u119 119),(R u128 (R u127 Z3298 127) 128),(R Z4097 u57 57)⟩⟩,⟨⟨Z288,(R u32 Z1191 32),Z2262,Z3684⟩,⟨Z565,(R (R Z1471 u31 31) u61 61),(R Z2511 u51 51),Z3908⟩,⟨(R Z772 u111 111),(R u98 Z1828 98),(R u128 Z2896 128),(R Z4011 u57 57)⟩,⟨(R u82 Z997 82),Z2040,Z3417,(R (R Z4118 u43 43) u51 51)⟩⟩,⟨⟨(R u69 Z340 69),Z1241,Z2331,Z3761⟩,⟨Z613,(R u32 Z1513 32),(R (R Z2641 u119 119) u123 123),Z3931⟩,⟨(R u32 Z791 32),(R u69 Z1888 69),Z2965,(R Z4036 u27 27)⟩,⟨(R Z1044 u5 5),Z2062,Z3465,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4162 u57 57),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1103 82),(R u98 Z2154 98),Z3546⟩,⟨(R u1 Z415 1),(R u82 Z1323 82),Z2367,Z3826⟩,⟨(R u69 Z658 69),(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3957⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1948 98),(R (R Z3199 u61 61) u64 64),Z4060⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1155 u31 31) u55 55),(R u60 Z2235 60),Z3619⟩,⟨(R (R Z510 u66 66) u73 73),(R u32 Z1406 32),(R (R Z2456 u47 47) u64 64),Z3878⟩,⟨Z719,Z1778,Z2788,(R Z3978 u57 57)⟩,⟨Z948,Z2013,Z3319,Z4105⟩⟩,⟨⟨Z309,(R u32 Z1202 32),(R (R Z2297 u47 47) u61 61),Z3703⟩,⟨Z590,(R Z1494 u95 95),(R (R Z2539 u81 81) u97 97),Z3914⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1838 98),(R u128 Z2903 128),Z4022⟩,⟨(R u82 Z1007 82),Z2044,Z3432,(R Z4123 u43 43)⟩⟩,⟨⟨(R Z351 u67 67),Z1268,Z2339,Z3765⟩,⟨Z618,Z1533,Z2647,Z3936⟩,⟨(R u32 Z797 32),(R u69 Z1898 69),Z2997,(R Z4041 u27 27)⟩,⟨(R u69 Z1057 69),Z2091,Z3491,(R Z4142 u51 51)⟩⟩⟩,⟨⟨⟨Z159,(R u82 Z1113 82),(R u98 Z2161 98),Z3568⟩,⟨(R u1 Z423 1),(R u82 Z1331 82),Z2371,Z3831⟩,⟨(R Z667 u73 73),(R u34 Z1720 34),Z2755,Z3963⟩,⟨(R u18 Z894 18),Z1958,(R u128 Z3216 128),Z4079⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1179 u95 95) u119 119),Z2241,Z3635⟩,⟨(R (R Z536 u27 27) u43 43),Z1423,(R u128 Z2473 128),Z3896⟩,⟨Z723,(R (R Z1795 u67 67) u97 97),Z2801,Z3985⟩,⟨(R (R Z964 u67 67) u81 81),Z2020,Z3327,Z4109⟩⟩,⟨⟨Z320,Z1214,Z2307,Z3735⟩,⟨Z598,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2561 18) 34),Z3919⟩,⟨Z781,Z1852,Z2946,Z4026⟩,⟨(R u82 Z1011 82),Z2052,Z3445,(R Z4127 u51 51)⟩⟩,⟨⟨Z389,(R (R Z1286 u73 73) u81 81),Z2344,Z3774⟩,⟨Z628,Z1545,Z2679,Z3941⟩,⟨Z808,(R u34 Z1910 34),(R Z3017 u124 124),(R Z4045 u27 27)⟩,⟨Z1064,(R (R Z2112 u73 73) u97 97),Z3498,Z4146⟩⟩⟩,⟨⟨⟨Z186,(R u82 Z1120 82),Z2200,Z3595⟩,⟨Z460,Z1375,Z2377,Z3860⟩,⟨Z701,(R u98 Z1736 98),Z2768,Z3969⟩,⟨(R u82 Z909 82),(R (R Z1984 u47 47) u55 55),Z3222,Z4088⟩⟩,⟨⟨(R u69 Z276 69),(R u32 Z1184 32),Z2253,Z3651⟩,⟨Z557,Z1447,(R u128 Z2480 128),Z3902⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1810 34),(R (R Z2880 u55 55) u64 64),Z4002⟩,⟨(R u18 Z971 18),Z2028,Z3339,(R Z4114 u43 43)⟩⟩,⟨⟨(R u69 Z330 69),Z1227,(R (R Z2326 u111 111) u125 125),Z3756⟩,⟨Z607,(R u32 Z1503 32),(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨Z786,Z1881,(R (R Z2959 u123 123) u125 125),Z4030⟩,⟨Z1025,Z2057,Z3460,Z4132⟩⟩,⟨⟨Z399,(R u18 Z1299 18),Z2357,Z3803⟩,⟨Z637,(R u32 Z1617 32),(R Z2699 u124 124),Z3947⟩,⟨Z816,(R u34 Z1922 34),(R u60 (R u59 Z3079 59) 60),Z4051⟩,⟨(R u18 Z1077 18),(R u34 Z2125 34),Z3521,Z4152⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4158,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u18 Z1089 18),(R u98 Z2148 98),Z3540⟩,⟨Z405,(R u82 Z1316 82),Z2363,Z3816⟩,⟨(R u69 Z652 69),(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R Z2726 u55 55) u61 61),Z3954⟩,⟨(R Z829 u96 96),(R u98 Z1942 98),(R (R u60 Z3097 60) u64 64),Z4057⟩⟩,⟨⟨(R u69 (R u65 Z225 65) 69),(R (R Z1151 u31 31) u55 55),(R (R Z2221 u111 111) u123 123),Z3616⟩,⟨Z498,(R (R Z1392 u95 95) u123 123),Z2435,Z3874⟩,⟨Z716,Z1746,Z2782,(R Z3975 u51 51)⟩,⟨Z917,(R (R Z2009 u111 111) u119 119),(R u128 (R (R Z3316 u96 96) u124 124) 128),Z4101⟩⟩,⟨⟨Z300,Z1192,Z2267,Z3686⟩,⟨Z581,(R (R Z1473 u31 31) u61 61),(R (R Z2512 u51 51) u57 57),Z3909⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1829 98),(R u128 Z2899 128),(R Z4017 u27 27)⟩,⟨(R u82 Z998 82),Z2041,Z3422,(R Z4119 u43 43)⟩⟩,⟨⟨(R u69 Z341 69),(R (R Z1259 u27 27) u57 57),Z2332,Z3762⟩,⟨Z614,(R u32 Z1515 32),(R (R Z2642 u119 119) u123 123),Z3933⟩,⟨(R u32 Z793 32),Z1892,(R u60 Z2977 60),(R Z4038 u27 27)⟩,⟨(R Z1046 u5 5),Z2063,Z3467,(R Z4138 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4164,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1107 82),(R u98 Z2157 98),Z3553⟩,⟨(R u1 Z417 1),(R u82 Z1325 82),Z2368,Z3827⟩,⟨(R u69 Z659 69),(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),(R Z3958 u57 57)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1949 98),(R (R Z3200 u61 61) u64 64),Z4061⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),Z1161,Z2236,Z3620⟩,⟨Z512,(R u60 (R u32 Z1407 32) 60),(R (R Z2458 u47 47) u64 64),Z3879⟩,⟨Z720,Z1780,Z2793,Z3980⟩,⟨Z950,Z2016,Z3321,Z4106⟩⟩,⟨⟨Z310,Z1205,(R (R Z2299 u47 47) u61 61),Z3704⟩,⟨Z591,(R (R Z1495 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),(R Z3915 u57 57)⟩,⟨Z777,(R u98 Z1839 98),Z2904,(R Z4023 u43 43)⟩,⟨(R u82 Z1008 82),Z2045,Z3434,Z4124⟩⟩,⟨⟨Z380,Z1274,Z2341,Z3767⟩,⟨Z619,Z1534,(R u60 Z2664 60),(R Z3937 u57 57)⟩,⟨Z804,(R Z1899 u97 97),Z2998,(R Z4042 u27 27)⟩,⟨Z1058,Z2093,Z3493,Z4143⟩⟩⟩,⟨⟨⟨(R Z164 u2 2),(R u82 Z1114 82),(R u98 Z2163 98),Z3589⟩,⟨(R u1 Z424 1),(R u82 Z1332 82),Z2374,Z3832⟩,⟨Z671,(R u34 Z1723 34),Z2757,(R Z3964 u27 27)⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z1979 u47 47) u55 55),(R u128 Z3217 128),(R Z4081 u43 43)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1180 u95 95) u119 119),(R u60 Z2242 60),Z3639⟩,⟨Z544,Z1428,(R u128 Z2475 128),Z3897⟩,⟨Z724,(R (R Z1796 u67 67) u97 97),Z2804,Z3993⟩,⟨(R (R Z966 u67 67) u81 81),Z2021,Z3328,Z4110⟩⟩,⟨⟨(R Z323 u5 5),Z1215,Z2311,Z3738⟩,⟨Z600,Z1500,(R u98 (R u82 Z2577 82) 98),Z3922⟩,⟨(R u32 Z783 32),Z1866,Z2947,Z4027⟩,⟨(R u82 Z1012 82),Z2053,Z3451,Z4128⟩⟩,⟨⟨Z391,Z1288,Z2345,Z3799⟩,⟨Z630,Z1546,Z2680,Z3943⟩,⟨Z810,(R u34 Z1916 34),(R u60 (R u59 Z3073 59) 60),(R Z4046 u27 27)⟩,⟨(R u69 Z1065 69),(R (R Z2115 u73 73) u97 97),Z3500,(R Z4147 u57 57)⟩⟩⟩,⟨⟨⟨Z187,(R u82 Z1121 82),Z2205,Z3596⟩,⟨Z471,Z1381,Z2378,Z3861⟩,⟨Z703,(R u98 Z1737 98),Z2776,(R Z3970 u43 43)⟩,⟨(R u82 Z910 82),Z1997,(R Z3228 u125 125),(R Z4091 u51 51)⟩⟩,⟨⟨(R u69 Z277 69),(R u32 Z1187 32),Z2254,Z3668⟩,⟨(R (R Z559 u67 67) u73 73),Z1455,(R u128 Z2481 128),Z3904⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1812 34),(R (R Z2881 u55 55) u64 64),(R Z4005 u51 51)⟩,⟨(R u18 Z972 18),Z2029,Z3341,(R Z4115 u43 43)⟩⟩,⟨⟨Z334,(R Z1230 u96 96),(R (R Z2328 u111 111) u125 125),Z3758⟩,⟨Z610,(R u32 Z1504 32),Z2623,Z3928⟩,⟨(R u32 Z787 32),(R u69 Z1882 69),(R (R Z2960 u123 123) u125 125),(R Z4031 u57 57)⟩,⟨Z1027,Z2059,Z3462,Z4134⟩⟩,⟨⟨Z400,(R u18 Z1302 18),Z2358,Z3806⟩,⟨(R Z639 u5 5),(R u32 Z1623 32),Z2700,Z3949⟩,⟨Z818,(R u34 Z1924 34),(R u60 (R u59 Z3080 59) 60),Z4053⟩,⟨(R u18 Z1081 18),(R u34 Z2132 34),Z3524,(R Z4153 u51 51)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z99 1),(R Z4159 u57 57),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u18 Z1094 18),(R u98 Z2151 98),Z3542⟩,⟨(R u1 Z408 1),(R u82 Z1319 82),Z2364,Z3817⟩,⟨(R u69 Z653 69),(R (R u32 Z1632 32) u64 64),Z2736,(R Z3955 u51 51)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1943 98),Z3177,Z4058⟩⟩,⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1153 u31 31) u55 55),(R (R Z2222 u111 111) u123 123),Z3617⟩,⟨Z504,(R (R Z1393 u95 95) u123 123),Z2446,Z3875⟩,⟨Z717,(R (R Z1770 u43 43) u51 51),Z2783,Z3976⟩,⟨Z923,(R (R Z2010 u111 111) u119 119),Z3317,(R Z4103 u43 43)⟩⟩,⟨⟨Z307,(R u32 Z1197 32),(R Z2275 u124 124),Z3688⟩,⟨Z586,Z1479,Z2525,(R Z3912 u51 51)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1836 98),(R u128 Z2900 128),Z4018⟩,⟨(R u82 Z999 82),Z2042,Z3424,(R Z4120 u43 43)⟩⟩,⟨⟨(R u69 Z342 69),Z1262,Z2333,Z3763⟩,⟨Z616,(R u32 Z1516 32),(R (R Z2645 u119 119) u123 123),(R Z3934 u51 51)⟩,⟨(R u32 Z794 32),(R u69 Z1893 69),(R u60 Z2978 60),(R (R Z4039 u27 27) u43 43)⟩,⟨Z1051,Z2064,Z3488,Z4140⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4166 u57 57),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1108 82),(R u98 Z2158 98),Z3560⟩,⟨(R u1 Z420 1),(R u82 Z1328 82),Z2369,Z3829⟩,⟨Z660,(R u34 (R u1 Z1669 1) 34),(R (R Z2752 u119 119) u125 125),Z3960⟩,⟨(R u18 Z887 18),(R u98 Z1950 98),(R (R Z3201 u61 61) u64 64),(R Z4062 u57 57)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R Z1176 u95 95),(R u60 Z2239 60),Z3632⟩,⟨Z513,(R u60 (R u32 Z1412 32) 60),(R (R Z2459 u47 47) u64 64),Z3881⟩,⟨Z721,Z1789,Z2795,Z3981⟩,⟨Z952,Z2017,Z3323,Z4107⟩⟩,⟨⟨Z318,Z1211,(R (R Z2300 u47 47) u61 61),Z3706⟩,⟨Z594,(R (R Z1496 u95 95) u125 125),(R u34 (R u18 Z2557 18) 34),Z3917⟩,⟨Z779,(R u98 Z1841 98),(R u128 Z2905 128),Z4024⟩,⟨(R u82 Z1009 82),Z2046,Z3437,Z4125⟩⟩,⟨⟨Z385,(R (R Z1282 u73 73) u81 81),Z2342,Z3769⟩,⟨Z621,Z1535,(R u60 Z2665 60),Z3939⟩,⟨Z805,Z1905,Z3001,(R Z4043 u27 27)⟩,⟨(R u69 Z1059 69),Z2096,Z3495,Z4144⟩⟩⟩,⟨⟨⟨Z184,(R u82 Z1115 82),Z2166,Z3591⟩,⟨(R u1 Z426 1),(R u82 Z1334 82),Z2375,Z3842⟩,⟨Z694,(R u34 (R Z1729 u2 2) 34),Z2762,Z3965⟩,⟨(R u82 Z906 82),(R (R Z1982 u47 47) u55 55),(R u128 Z3218 128),Z4083⟩⟩,⟨⟨(R u69 Z244 69),(R (R Z1181 u95 95) u119 119),(R u60 Z2243 60),Z3641⟩,⟨Z545,(R (R Z1442 u96 96) u124 124),(R u128 Z2477 128),Z3900⟩,⟨(R (R Z747 u31 31) u47 47),Z1799,Z2805,(R Z3995 u43 43)⟩,⟨(R (R Z967 u67 67) u81 81),Z2025,Z3335,(R Z4111 u57 57)⟩⟩,⟨⟨(R u69 Z328 69),Z1218,(R (R Z2323 u111 111) u125 125),Z3739⟩,⟨Z601,(R u32 Z1501 32),(R u98 (R u82 Z2583 82) 98),(R Z3923 u27 27)⟩,⟨Z784,(R Z1874 u5 5),Z2948,(R Z4028 u51 51)⟩,⟨Z1021,Z2055,Z3452,Z4129⟩⟩,⟨⟨Z392,(R u18 Z1290 18),Z2349,Z3800⟩,⟨Z631,(R Z1548 u96 96),Z2683,(R Z3944 u27 27)⟩,⟨Z812,(R u34 Z1917 34),(R u60 (R u59 Z3074 59) 60),(R (R Z4047 u27 27) u57 57)⟩,⟨(R u69 Z1069 69),Z2117,Z3505,(R Z4148 u57 57)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1126,Z2211,Z3613⟩,⟨Z472,(R (R Z1389 u95 95) u123 123),Z2379,Z3866⟩,⟨Z707,(R u98 Z1739 98),Z2778,Z3971⟩,⟨(R u82 Z912 82),(R (R Z2005 u111 111) u119 119),(R u128 (R u127 Z3292 127) 128),Z4093⟩⟩,⟨⟨(R u69 Z282 69),Z1189,Z2256,Z3680⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1469 u31 31) u61 61),(R Z2483 u111 111),Z3906⟩,⟨Z755,(R u98 Z1826 98),(R (R Z2883 u55 55) u64 64),Z4007⟩,⟨(R u18 Z981 18),Z2031,Z3351,(R Z4116 u43 43)⟩⟩,⟨⟨Z335,(R Z1234 u96 96),Z2329,Z3759⟩,⟨Z611,Z1507,Z2630,(R Z3929 u43 43)⟩,⟨Z788,Z1886,(R (R Z2961 u123 123) u125 125),Z4033⟩,⟨Z1032,Z2060,Z3463,(R Z4135 u51 51)⟩⟩,⟨⟨Z401,(R u18 Z1303 18),Z2359,Z3808⟩,⟨(R u69 Z646 69),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R Z2721 u55 55) u61 61),(R Z3950 u43 43)⟩,⟨Z821,(R u98 Z1932 98),(R u60 (R u59 Z3081 59) 60),(R Z4054 u43 43)⟩,⟨(R u18 Z1083 18),(R u34 Z2135 34),Z3525,(R Z4154 u51 51)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
