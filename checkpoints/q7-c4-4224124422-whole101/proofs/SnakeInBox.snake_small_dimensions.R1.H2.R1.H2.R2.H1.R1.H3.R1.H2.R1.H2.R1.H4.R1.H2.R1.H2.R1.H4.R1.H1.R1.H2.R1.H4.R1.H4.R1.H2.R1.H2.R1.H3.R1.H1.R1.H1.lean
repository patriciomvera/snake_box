import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1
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
private def s2536443 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12416622771) (lf 129758144512170) (lf 131956831289446)) (node (lf 86321931657363) (lf 11953940565911115726914) (lf 1711436585662906428) (lf 86321931657363)) (node (lf 1302559) (lf 123709085573321) (lf 3391851) (lf 1302559)) (node (lf 12416524455) (lf 53332555817037) (lf 138549069316126) (lf 12416524455))) (node (node (lf 110511187370119) (lf 66524279136281) (lf 1135037413930401964) (lf 110511187370119)) (node (lf 118208171532435) (lf 5973352521) (lf 3383707) (lf 118208171532435)) (node (lf 18143888220177) (lf 8855446076609772716176) (lf 3539325) (lf 18143888220177)) (node (lf 11879686315) (lf 139103322218701) (lf 548918) (lf 11879686315))) (node (node (lf 112710479126669) (lf 35738222026781) (lf 134706483585203) (lf 112710479126669)) (node (lf 1269787) (lf 120410416439435) (lf 3359035) (lf 1269787)) (node (lf 106113677893785) (lf 5973385237) (lf 10939990040) (lf 106113677893785)) (node (lf 35737416622097) (lf 15101296848) (lf 138550948364346) (lf 35737416622097))) (node (node (lf 936845490254913676) (lf 1581231) (lf 991287) (lf 936845490254913676)) (node (lf 8043618172539944263826) (lf 8707854109071898132620) (lf 3457359) (lf 8043618172539944263826)) (node (lf 10773348927599370633250) (lf 66526963769431) (lf 123155772080156) (lf 10773348927599370633250)) (node (lf 132503030800529) (lf 127558852821158) (lf 13825409102) (lf 132503030800529)))) (node (node (node (lf 1204363) (lf 12416622741) (lf 68727060930667) (lf 16107110512)) (node (lf 954862087250813074) (lf 14228750536) (lf 139104597410012) (lf 954862087250813074)) (node (lf 87971601793174) (lf 123709085573265) (lf 3375473) (lf 87971601793174)) (node (lf 15637815465) (lf 68725987057693) (lf 12886237248) (lf 15637815465))) (node (node (lf 900812294115631238) (lf 105565532881064) (lf 1657386792527724592) (lf 900812294115631238)) (node (lf 963857191810515078) (lf 13490512009) (lf 3359007) (lf 963857191810515078)) (node (lf 53330676293661) (lf 118211795902611) (lf 86871082516496) (lf 53330676293661)) (node (lf 15906250925) (lf 139103053652125) (lf 15033172022) (lf 15906250925))) (node (node (lf 5301854225) (lf 68723570860061) (lf 134156727763122) (lf 5301854225)) (node (lf 50031738740763) (lf 981897982156300426) (lf 3522875) (lf 50031738740763)) (node (lf 123708011454621) (lf 14295916693) (lf 117657945423896) (lf 123708011454621)) (node (lf 62126769446953) (lf 15101198496) (lf 123158187999296) (lf 62126769446953))) (node (node (lf 1543675923) (lf 1433759) (lf 843831) (lf 1543675923)) (node (lf 85837127663781805736280084) (lf 114363102478534) (lf 3391835) (lf 85837127663781805736280084)) (node (lf 1417385) (lf 1558296054712647706) (lf 10940039198) (lf 1417385)) (node (lf 8855234388183685070992) (lf 132506789404873) (lf 123159932829786) (lf 8855234388183685070992)))) (node (node (node (lf 188423) (lf 3825655859) (lf 132507057873069) (lf 188423)) (node (lf 30238650327059) (lf 127008023060679) (lf 3162371) (lf 30238650327059)) (node (lf 35736342749213) (lf 132505178579089) (lf 3309941) (lf 35736342749213)) (node (lf 8560118009301034123400) (lf 123709890977949) (lf 15436374118) (lf 8560118009301034123400))) (node (node (lf 13624254603) (lf 1414163272303001626) (lf 132507057660081) (lf 13624254603)) (node (lf 101715094462601) (lf 1044949476249747592) (lf 3522847) (lf 101715094462601)) (node (lf 53330676293649) (lf 120410953375891) (lf 119856431841296) (lf 53330676293649)) (node (lf 1433647) (lf 9298167940976811278492) (lf 16107044918) (lf 1433647))) (node (node (lf 5301985311) (lf 139101174472885) (lf 139104664576213) (lf 5301985311)) (node (lf 102814874558611) (lf 5436448781) (lf 3473729) (lf 102814874558611)) (node (lf 123708011454609) (lf 1761367) (lf 138548666662936) (lf 123708011454609)) (node (lf 132503030849705) (lf 133056612294818) (lf 12885884992) (lf 132503030849705))) (node (node (lf 10403094675) (lf 1441187618913452064) (lf 8121032793) (lf 10403094675)) (node (lf 103914386137229) (lf 1712209) (lf 3318163) (lf 103914386137229)) (node (lf 127005338443943) (lf 121510733439131) (lf 113260301500446) (lf 127005338443943)) (node (lf 133603213598867) (lf 131957033337000) (lf 14630715482) (lf 133603213598867)))) (node (node (node (lf 13355901063) (lf 3691405335) (lf 139104396091565) (lf 13355901063)) (node (lf 118207768879251) (lf 127008023044231) (lf 3350935) (lf 118207768879251)) (node (lf 53328528793625) (lf 132506252353681) (lf 3391869) (lf 53328528793625)) (node (lf 129204361715851) (lf 121510733389981) (lf 11677384750) (lf 129204361715851))) (node (node (lf 909820593553113227) (lf 12550824091) (lf 132506990543024) (lf 909820593553113227)) (node (lf 828750302635278484) (lf 113813212455051) (lf 3359023) (lf 828750302635278484)) (node (lf 88521357598865) (lf 1089990970819895442) (lf 9664659472) (lf 88521357598865)) (node (lf 11879702695) (lf 1585320401323098144) (lf 105565599039546) (lf 11879702695))) (node (node (lf 114910844559497) (lf 139100905906333) (lf 138554908508340) (lf 114910844559497)) (node (lf 120407194820755) (lf 14832771277) (lf 3293509) (lf 120407194820755)) (node (lf 1400995) (lf 118211594469526) (lf 102265050841116) (lf 1400995)) (node (lf 132504104607917) (lf 1892455) (lf 119860592590926) (lf 132504104607917))) (node (node (lf 12013756563) (lf 12953526449) (lf 66527500640313) (lf 12013756563)) (node (lf 8117288054694580748428) (lf 53331750412305) (lf 3514795) (lf 8117288054694580748428)) (node (lf 1035923583015338118) (lf 120960977551514) (lf 126454441230366) (lf 1035923583015338118)) (node (lf 7852171315) (lf 1630362445917274154) (lf 15033368672) (lf 7852171315))))) (node (node (node (node (lf 1138823) (lf 12685058227) (lf 129758144315562) (lf 15436021862)) (node (lf 99516339658901) (lf 1679561) (lf 1711436585126035516) (lf 99516339658901)) (node (lf 1288047087694594070) (lf 132505178595529) (lf 3457387) (lf 1288047087694594070)) (node (lf 15637749927) (lf 68725987057755) (lf 442403) (lf 15637749927))) (node (node (lf 92919001391241) (lf 66524816023577) (lf 1135039063399170220) (lf 92919001391241)) (node (lf 118208171532423) (lf 7047159881) (lf 3211543) (lf 118208171532423)) (node (lf 35736342732825) (lf 1728595) (lf 3383707) (lf 35736342732825)) (node (lf 12684992683) (lf 123709890863261) (lf 13825065014) (lf 12684992683))) (node (node (lf 918828891648401546) (lf 68723839311931) (lf 133605898215603) (lf 918828891648401546)) (node (lf 32437673631771) (lf 129206509461643) (lf 3391803) (lf 32437673631771)) (node (lf 123705863938201) (lf 7852433429) (lf 10200989720) (lf 123705863938201)) (node (lf 62126769446959) (lf 123709823778976) (lf 12885450816) (lf 62126769446959))) (node (node (lf 936845490254913672) (lf 1581215) (lf 942183) (lf 936845490254913672)) (node (lf 8043618172539944263818) (lf 1695823) (lf 3162451) (lf 8043618172539944263818)) (node (lf 1384611) (lf 66526963769417) (lf 128653330300956) (lf 1384611)) (node (lf 132504104607889) (lf 127558852591782) (lf 138552290541646) (lf 132504104607889)))) (node (node (node (lf 1335435) (lf 12685058197) (lf 110016382146554406048989228) (lf 16241328242)) (node (lf 954862087519248530) (lf 1630279) (lf 139104597409980) (lf 954862087519248530)) (node (lf 1318945) (lf 132505178595473) (lf 3457393) (lf 1318945)) (node (lf 12416524425) (lf 123709890978005) (lf 13825761358) (lf 12416524425))) (node (node (lf 900812294652502150) (lf 1531963) (lf 1657386792259289136) (lf 900812294652502150)) (node (lf 88520954929301) (lf 15638077641) (lf 3408159) (lf 88520954929301)) (node (lf 35736342700049) (lf 133605361361107) (lf 9664118800) (lf 35736342700049)) (node (lf 12684992653) (lf 9298167940976811344076) (lf 827446) (lf 12684992653))) (node (node (lf 5301985297) (lf 68723839311901) (lf 133605831098546) (lf 5301985297)) (node (lf 87421711769747) (lf 1053955576194228362) (lf 3350935) (lf 87421711769747)) (node (lf 106113677861009) (lf 16443482325) (lf 119856968712216) (lf 106113677861009)) (node (lf 106114751783085) (lf 1859683) (lf 12885729344) (lf 106114751783085))) (node (node (lf 3422740499) (lf 105565599940766) (lf 712759) (lf 3422740499)) (node (lf 85837127663781805736280076) (lf 13960339658) (lf 3473755) (lf 85837127663781805736280076)) (node (lf 1482921) (lf 1558296054712582170) (lf 10603642910) (lf 1482921)) (node (lf 1466419) (lf 132506789404841) (lf 126458467762266) (lf 1466419)))) (node (node (node (lf 11208302727) (lf 3825655847) (lf 139104127639757) (lf 11208302727)) (node (lf 30238650327047) (lf 118210990497927) (lf 3187075) (lf 30238650327047)) (node (lf 53328528793629) (lf 132506252353737) (lf 3187075) (lf 53328528793629)) (node (lf 1400875) (lf 139103053766869) (lf 983075) (lf 1400875))) (node (node (lf 11476885643) (lf 1414163272302936090) (lf 132506789224625) (lf 11476885643)) (node (lf 101715094446217) (lf 1663051) (lf 3178789) (lf 101715094446217)) (node (lf 88521357631641) (lf 133605092909203) (lf 123154966773776) (lf 88521357631641)) (node (lf 1360113478899417126) (lf 9298154428528259072156) (lf 16241279030) (lf 1360113478899417126))) (node (node (lf 1187857) (lf 106115557073053) (lf 139104664576181) (lf 1187857)) (node (lf 120407060603027) (lf 14027432139) (lf 3506497) (lf 120407060603027)) (node (lf 8265006124671624773776) (lf 5973401683) (lf 86871887822876) (lf 8265006124671624773776)) (node (lf 132504104607919) (lf 860261) (lf 138551351017536) (lf 132504104607919))) (node (node (lf 10403111059) (lf 1441187618913386528) (lf 8121032761) (lf 10403111059)) (node (lf 121506572181645) (lf 53331750412365) (lf 3375457) (lf 121506572181645)) (node (lf 127005338427527) (lf 120960977617098) (lf 117658348077086) (lf 127005338427527)) (node (lf 837768498751226002) (lf 1925227) (lf 138553095848026) (lf 837768498751226002)))) (node (node (node (lf 13356032135) (lf 1515577) (lf 1135039063399416012) (lf 13356032135)) (node (lf 87421443301511) (lf 963883583378350214) (lf 3482023) (lf 87421443301511)) (node (lf 35736342749201) (lf 8855446076609906966728) (lf 3416479) (lf 35736342749201)) (node (lf 129205167022219) (lf 139103053766813) (lf 11677925422) (lf 129205167022219))) (node (node (lf 86321394720907) (lf 846779546229620890) (lf 132506722107568) (lf 86321394720907)) (node (lf 828746454143238280) (lf 120410282221707) (lf 3408175) (lf 828746454143238280)) (node (lf 123705863954585) (lf 1089990970954113170) (lf 138548129792016) (lf 123705863954585)) (node (lf 11745452199) (lf 1585320401323032608) (lf 119859250413626) (lf 11745452199))) (node (node (lf 792721505079361672) (lf 7084401006900703232156) (lf 991347) (lf 792721505079361672)) (node (lf 120407194820747) (lf 15906513101) (lf 3342661) (lf 120407194820747)) (node (lf 1466531) (lf 14430126230) (lf 105563585773596) (lf 1466531)) (node (lf 132503030833297) (lf 128108608643271) (lf 123159127523406) (lf 132503030833297))) (node (node (lf 14161240211) (lf 12953460897) (lf 2072701) (lf 14161240211)) (node (lf 8117414157133615939732) (lf 123709085573325) (lf 3539297) (lf 8117414157133615939732)) (node (lf 3825606697) (lf 120410617757850) (lf 128653464518686) (lf 3825606697)) (node (lf 3825639445) (lf 1630361895557480490) (lf 138553498501216) (lf 3825639445))))) (node (node (node (node (lf 1204359) (lf 16443154611) (lf 129207784521898) (lf 15704457322)) (node (lf 117108525703317) (lf 1745097) (lf 139104664527069) (lf 117108525703317)) (node (lf 10805829783) (lf 114912858284177) (lf 3539307) (lf 10805829783)) (node (lf 12416589993) (lf 53332555816989) (lf 1335350) (lf 12416589993))) (node (node (lf 110511187435657) (lf 106115288703129) (lf 1974385) (lf 110511187435657)) (node (lf 711652314142883974) (lf 14027399367) (lf 3391773) (lf 711652314142883974)) (node (lf 53328528777241) (lf 102158438002440724053245970) (lf 83572547584016) (lf 53328528777241)) (node (lf 15906218155) (lf 139103322218653) (lf 14362001462) (lf 15906218155))) (node (node (lf 918828892453732493) (lf 68723570860085) (lf 134156727894226) (lf 918828892453732493)) (node (lf 50029859676187) (lf 129207314768011) (lf 3473723) (lf 50029859676187)) (node (lf 106113677893777) (lf 14832804051) (lf 105563317338136) (lf 106113677893777)) (node (lf 62126769446957) (lf 15101296800) (lf 113262583201856) (lf 62126769446957))) (node (node (lf 7674638256168252833928) (lf 1532079) (lf 942135) (lf 7674638256168252833928)) (node (lf 8043618171440365453450) (lf 1504246261309063238) (lf 3342675) (lf 8043618171440365453450)) (node (lf 1417379) (lf 66526963769369) (lf 10469965852) (lf 1417379)) (node (lf 7084346957107568115856) (lf 127008761233574) (lf 126458199326806) (lf 7084346957107568115856)))) (node (node (node (lf 1335443) (lf 16443220149) (lf 139104396091627) (lf 16912449656)) (node (lf 1237015) (lf 118211393167559) (lf 139104597278908) (lf 1237015)) (node (lf 18144022470681) (lf 132506252353741) (lf 3482023) (lf 18144022470681)) (node (lf 15637881001) (lf 123709890977997) (lf 14631067738) (lf 15637881001))) (node (node (lf 106507) (lf 33539064422427) (lf 132507057856721) (lf 106507)) (node (lf 84122774184073) (lf 14027399305) (lf 3473695) (lf 84122774184073)) (node (lf 53328528744465) (lf 133604958691475) (lf 105562780467216) (lf 53328528744465)) (node (lf 15906349229) (lf 8265136760400524181660) (lf 15435874358) (lf 15906349229))) (node (node (lf 5301854219) (lf 139100906021021) (lf 2007157) (lf 5301854219)) (node (lf 87421711769739) (lf 1053962173263995018) (lf 3375425) (lf 87421711769739)) (node (lf 123705863905425) (lf 14832803989) (lf 123155503644696) (lf 123705863905425)) (node (lf 132503030849709) (lf 133606435250403) (lf 126456722931776) (lf 132503030849709))) (node (node (lf 5570224147) (lf 1581121) (lf 8121131097) (lf 5570224147)) (node (lf 86322065875085) (lf 13960339654) (lf 3490139) (lf 86322065875085)) (node (lf 1482925) (lf 1558295504352788506) (lf 102265185058846) (lf 1482925)) (node (lf 63225878470707) (lf 132506789159081) (lf 128657491050586) (lf 63225878470707)))) (node (node (node (lf 13355786375) (lf 3825655831) (lf 139104127639725) (lf 13355786375)) (node (lf 84023517546404981246148614) (lf 127008023109831) (lf 3195139) (lf 84023517546404981246148614)) (node (lf 18144022437905) (lf 123709085524113) (lf 3219847) (lf 18144022437905)) (node (lf 58827831877675) (lf 121510733455517) (lf 1335416) (lf 58827831877675))) (node (node (lf 13624369291) (lf 12685107379) (lf 132506990739664) (lf 13624369291)) (node (lf 6789122479188201341064) (lf 58829979639883) (lf 3309861) (lf 6789122479188201341064)) (node (lf 88521357631633) (lf 133605361344659) (lf 126453501706256) (lf 88521357631633)) (node (lf 97318524510375) (lf 1843297) (lf 983094) (lf 97318524510375))) (node (node (lf 97316510998665) (lf 139101174472861) (lf 139104664330421) (lf 97316510998665)) (node (lf 102814874558603) (lf 14832738507) (lf 3522881) (lf 102814874558603)) (node (lf 417827) (lf 118211661586583) (lf 10940022812) (lf 417827)) (node (lf 132503030849681) (lf 893029) (lf 15704342595) (lf 132503030849681))) (node (node (lf 12013723795) (lf 1441187618644951072) (lf 8120901689) (lf 12013723795)) (node (lf 121508719730837) (lf 53331750412361) (lf 3408225) (lf 121508719730837)) (node (lf 783718705347707014) (lf 990912328639266970) (lf 119857371365406) (lf 783718705347707014)) (node (lf 1089973376418857106) (lf 59930564976683) (lf 126458870415456) (lf 1089973376418857106)))) (node (node (node (lf 84122371432583) (lf 35737953558553) (lf 1135039063399415980) (lf 84122371432583)) (node (lf 118208171548823) (lf 1035941177416278150) (lf 3514795) (lf 118208171548823)) (node (lf 53328528793617) (lf 8265082710607389065360) (lf 3473789) (lf 53328528793617)) (node (lf 6862972516324592599178) (lf 139103322218709) (lf 12482723894) (lf 6862972516324592599178))) (node (node (lf 95118293049483) (lf 1548349) (lf 1990771) (lf 95118293049483)) (node (lf 828750302635278472) (lf 129206375243915) (lf 3162419) (lf 828750302635278472)) (node (lf 123705863954577) (lf 5973385299) (lf 85772107743256) (lf 123705863954577)) (node (lf 96768768688294) (lf 1585320401054597152) (lf 123157785346106) (lf 96768768688294))) (node (node (lf 936836693155217544) (lf 9298023808194401697964) (lf 991335) (lf 936836693155217544)) (node (lf 120409073868939) (lf 15906611405) (lf 3359055) (lf 120409073868939)) (node (lf 1859747) (lf 14430027926) (lf 113260167282716) (lf 1859747)) (node (lf 106114751733905) (lf 128108608413863) (lf 126457662455886) (lf 106114751733905))) (node (node (lf 14161436819) (lf 869298094524989600) (lf 1711436585663037532) (lf 14161436819)) (node (lf 8117414157133615939724) (lf 132505178595533) (lf 3342697) (lf 8117414157133615939724)) (node (lf 7046832169) (lf 1810525) (lf 133051511095326) (lf 7046832169)) (node (lf 7852236853) (lf 130307900137643) (lf 983141) (lf 7852236853))))) (node (node (node (node (lf 1335431) (lf 12685090997) (lf 1941613) (lf 138554169589866)) (node (lf 117110136348821) (lf 1745101) (lf 139104664395965) (lf 117110136348821)) (node (lf 10671579287) (lf 132506252353743) (lf 3309933) (lf 10671579287)) (node (lf 11879653513) (lf 68725718605853) (lf 12483584058) (lf 11879653513))) (node (node (lf 110512261243017) (lf 106115288604825) (lf 1657386792527921232) (lf 110512261243017)) (node (lf 963853893275631750) (lf 15638012103) (lf 3490077) (lf 963853893275631750)) (node (lf 35736342732817) (lf 133605092925651) (lf 85771570872336) (lf 35736342732817)) (node (lf 12685025453) (lf 139103053717661) (lf 14630469686) (lf 12685025453))) (node (node (lf 3154370577) (lf 68723570860077) (lf 134156727894194) (lf 3154370577)) (node (lf 50031738724379) (lf 1053962173398221003) (lf 3506491) (lf 50031738724379)) (node (lf 123705863938193) (lf 16443416787) (lf 113259898847256) (lf 123705863938193)) (node (lf 35737416572945) (lf 123709823778976) (lf 119859653066816) (lf 35737416572945))) (node (node (lf 1204243) (lf 1532063) (lf 843863) (lf 1204243)) (node (lf 8043618172539877081226) (lf 114912858300615) (lf 3359067) (lf 8043618172539877081226)) (node (lf 1482915) (lf 1558296054712647754) (lf 138548935098396) (lf 1482915)) (node (lf 8855301943827497320616) (lf 108807751456828358694338600) (lf 14362280022) (lf 8855301943827497320616)))) (node (node (node (lf 89070240874630) (lf 9002857885867424759956) (lf 132507057873101) (lf 89070240874630)) (node (lf 30238650343447) (lf 127007486189767) (lf 139104060407996) (lf 30238650343447)) (node (lf 18144022470673) (lf 123709085556881) (lf 3506545) (lf 18144022470673)) (node (lf 15637749897) (lf 139103322218715) (lf 15033720928) (lf 15637749897))) (node (node (lf 10403029131) (lf 1414163272303001642) (lf 132507057856689) (lf 10403029131)) (node (lf 101715094462613) (lf 15638012041) (lf 3490079) (lf 101715094462613)) (node (lf 53330676293657) (lf 133605361377491) (lf 113259361976336) (lf 53330676293657)) (node (lf 15906218125) (lf 9298167940976811344028) (lf 15704342582) (lf 15906218125))) (node (node (lf 5301854215) (lf 106115557138589) (lf 112434528969722038816768052) (lf 5301854215)) (node (lf 120407194837147) (lf 7315529805) (lf 3408193) (lf 120407194837147)) (node (lf 123708011454617) (lf 1098999269653364884) (lf 10201530392) (lf 123708011454617)) (node (lf 106114751783081) (lf 128658297348258) (lf 128655746220096) (lf 106114751783081))) (node (node (lf 5570453523) (lf 1441187618913452080) (lf 8121131065) (lf 5570453523)) (node (lf 103914386186389) (lf 13893189830) (lf 3539291) (lf 103914386186389)) (node (lf 98967590600866) (lf 121510733439179) (lf 105563719991326) (lf 98967590600866)) (node (lf 92487031301390908245950482) (lf 128108541313192) (lf 131956025983066) (lf 92487031301390908245950482)))) (node (node (node (lf 11208417415) (lf 3691405351) (lf 139104396091597) (lf 11208417415)) (node (lf 87421443301523) (lf 127007486173319) (lf 3326211) (lf 87421443301523)) (node (lf 35736342749209) (lf 132505178546321) (lf 3375485) (lf 35736342749209)) (node (lf 58827831894059) (lf 139103053766861) (lf 16912769148) (lf 58827831894059))) (node (node (lf 13624500363) (lf 12550824107) (lf 132506990739632) (lf 13624500363)) (node (lf 720660063086346376) (lf 129206509478091) (lf 3326245) (lf 720660063086346376)) (node (lf 123705863954589) (lf 981902380739747986) (lf 128652524994576) (lf 123705863954589)) (node (lf 11879702699) (lf 1585320401323098192) (lf 16912449590) (lf 11879702699))) (node (node (lf 114910844559501) (lf 139100905971869) (lf 138554908754132) (lf 114910844559501)) (node (lf 120407060603019) (lf 15906480331) (lf 3178821) (lf 120407060603019)) (node (lf 1368227) (lf 14430126278) (lf 10469425180) (lf 1368227)) (node (lf 106114751766673) (lf 958565) (lf 983107) (lf 106114751766673))) (node (node (lf 14161207443) (lf 12953559201) (lf 66528306077785) (lf 14161207443)) (node (lf 6936696433977169445004) (lf 62128917192783) (lf 3490145) (lf 6936696433977169445004)) (node (lf 1035920284480454790) (lf 120960977617050) (lf 123155906297886) (lf 1035920284480454790)) (node (lf 3825639475) (lf 1630362445917470794) (lf 128657893703776) (lf 3825639475)))) (node (node (node (lf 110510650499207) (lf 66524816023607) (lf 1080994218401956012) (lf 110510650499207)) (node (lf 118207768879239) (lf 5973286983) (lf 3547567) (lf 118207768879239)) (node (lf 53330676293663) (lf 8855378520966094717072) (lf 3506557) (lf 53330676293663)) (node (lf 3288702989) (lf 123709890928797) (lf 12885426230) (lf 3288702989))) (node (node (lf 95118293082253) (lf 35738222026805) (lf 134706483716307) (lf 95118293082253)) (node (lf 828750302635262088) (lf 129207314800843) (lf 3473717) (lf 828750302635262088)) (node (lf 88521223381137) (lf 7852466261) (lf 86871619387416) (lf 88521223381137)) (node (lf 1450033) (lf 123709890896033) (lf 12483231802) (lf 1450033))) (node (node (lf 936845489248239752) (lf 1581243) (lf 991319) (lf 936845489248239752)) (node (lf 6862900449933387776138) (lf 14832738445) (lf 3408207) (lf 6862900449933387776138)) (node (lf 434221) (lf 118211594469526) (lf 119857237147676) (lf 434221)) (node (lf 132504104607913) (lf 127558852821190) (lf 128656685744206) (lf 132504104607913))) (node (node (lf 7748434236364146507923) (lf 680003) (lf 1711436585663037500) (lf 7748434236364146507923)) (node (lf 8117414157133615890572) (lf 114912858316945) (lf 3359083) (lf 8117414157133615890572)) (node (lf 11879653543) (lf 53332555817045) (lf 10604183582) (lf 11879653543)) (node (lf 93091568025198314593337364) (lf 129758144512202) (lf 128658296356966) (lf 93091568025198314593337364))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb92307c32f06ad 0x17e42f0861185ee 0x148c25446138c12 0x40c30ac4cd0953) (w 0x186606481028c2f 0xf7a26ac49f09a9 0x148c25c461b879a 0x187625484f28973)) (q (w 0x12d2260c5230981 0x12d60b084d909e2 0xfc230fc35505dd 0xb4c17646218306) (w 0xbfc18282888c47 0x189615c828885ff 0x9d2258c49f0961 0xbfc17446278386))) (q (q (w 0x18ae04f835c8c53 0x117e22f846b0b69 0x117c2f384610b49 0x117423085ac8bcf) (w 0x16d423486028c5b 0x46c29946038c5a 0x11e4215462d823e 0x13cc2848275077a)) (q (w 0x7c40074479899a 0x144c25e462f82b6 0x18c6121826e897b 0x7ca319c2a506b9) (w 0x130426646358402 0x146428d84f48c6f 0x18ee27c84f68c73 0x18fe1dd863d89a6)))) (q (q (q (w 0x1434270464184e6 0x190e18983c889c3 0x133a322c61d0775 0x139a323c5190a36) (w 0x192e27986498a46 0x130a326c49d098d 0x1934276464f8a36 0x16362c6800e8c9b)) (q (w 0x3a328c6490a2d 0x162400746538b2e 0x163e2c7800e8b13 0xa222c3c587001d) (w 0xf241d0839d0602 0xe741444655878a 0x18f413946578742 0x38c00480e08cb3))) (q (q (w 0x38e17d828881c3 0x7ac11842fb8b8a 0x178423085a28cb7 0x15ac23585728cbb) (w 0x16162c2800e8ae7 0x16d21cbc3970511 0xd862d485a506c2 0x12ba28cc51b0a31)) (q (w 0x87c2fc44af893a 0x16da32fc5a90b92 0xa0232ac5a30caa 0x165c0b7466189ae) (w 0x15ac230857e8b2f 0x58424c84b68cc7 0xa040fd84b48933 0x167c23085d083f7))))) (q (q (q (q (w 0x16a423085f8896b 0x127427b83bb096f 0x19961e68400893b 0x13cc26ec52309b9) (w 0x19a628d84e88ccf 0xbb2335c29505d9 0x105c21c466d851a 0x5c41f583e28cdf)) (q (w 0x19ce16083728ce3 0x19d612182410acd 0xd6a2c5c58b001d 0x60c21d43298652) (w 0x126c285467782fe 0x17ec1c385e88cf3 0xb6c211467b8ac2 0xa1414383208cfb))) (q (q (w 0x13fe29184fe8643 0x8ca291c29705d9 0x9d233fc249032e 0x191c13846818382) (w 0x1a0e27f85168c8f 0x8c20c6c18d0561 0x1242342c2710c6e 0x124400046878a26)) (q (w 0x6417644918926 0x1a2606c858e8927 0x12ee261851b0975 0x130e10e821f0a9d) (w 0x8ca345c63704e1 0x65c2cd468d8c6e 0xc0c144468f8b7e 0x127e24f84c88d23)))) (q (q (q (w 0xbba264c4070905 0xd420246938586 0xafc17746958066 0x1a6620684008d2f) (w 0x126e285849b09a1 0x103424444d184ea 0xe4e1c983968a17 0x13141cbc50d0a05)) (q (w 0x123c1068488898b 0x7b60f682308d37 0x8ca34ec19707f1 0x1402262c3f9098a) (w 0x77402d45018a36 0x10c6218841e8d3f 0x1a8611e8407091d 0x138a351c3e90869))) (q (q (w 0xf02271c4d70a26 0xafc1bd4513860e 0x1a9e20484828d4b 0x1742341c6830905) (w 0xcbc1bd42218442 0x1aae20484288d53 0xbea356c29505dd 0xa2217dc5c50602)) (q (w 0x9242ad46af871a 0x1ace15583c08d63 0x10d421c818907dd 0x1ad6152828887df) (w 0x1aba35bc3450511 0x4141e446af8716 0x1aee08283c48d73 0x1aea35ec03505d5)))))) (q (q (q (q (q (w 0xc0407146bb868a 0x15062a0800e81c7 0x128625085170905 0xa04000868709ad) (w 0x121c106845889af 0xf412980f6890f 0xd6c1a283c48d0f 0x58e0b1800e8d7f)) (q (w 0xf12360c3130511 0xee2361c3c905b2 0xa1c1d846598cb2 0x13e428743af875e) (w 0x143e197835a8763 0xddc362c34b0889 0xe441bb46c78656 0x1664023852a8d93))) (q (q (w 0xdec16a83768d97 0x1b3e28d84aa8d9b 0x1b4615582a507c5 0xb2a369c3cd0889) (w 0xb2e1bb8373006a 0xf041e28147063d 0x108236ac287050a 0x128427346d785ba)) (q (w 0xd541a744a186ce 0x1b660ef843689cf 0x5600a82a90055 0x1864274c6cf09d1) (w 0x1b02367c0c906d6 0x6a436b46c1861a 0x13aa36bc43b086a 0xfec1b385030a1a)))) (q (q (q (w 0x18741de4503856a 0x187606181028a1b 0x1b6e292810f0a79 0xb921d8c3b109ed) (w 0x199e1de84f78cce 0xef2286c50d0205 0x136c14046dd85ea 0x1b7e00e80b489b7)) (q (w 0xd6a370c14d0791 0x1662371c3570032 0xd5a2cdc59b08c2 0x116214ec6e3053a) (w 0x1b96222844b040a 0x192c1dd46e7879a 0xb7416d83c08dd3 0x1282376c2890dd7))) (q (q (w 0x6c14d46ef8566 0x18841f246f187c2 0xb0c175462187be 0x1bd6064836a8de7) (w 0xa0226cc4d90501 0x13e4276428189c6 0x13b606e837a89c7 0xb221a7c085069d)) (q (w 0x1bde20083ff006e 0x114437cc39d0911 0x1bf614a83568df7 0xf3a37fc21d04e9) (w 0x55c0ba43cf82ba 0x5e60ab817882eb 0x6721e8c15d07a1 0x55c0bb419d82b2))))) (q (q (q (q (w 0x7d60ad81f482ef 0x18d20f9c15b03e5 0xd2c243463582b6 0xf9e1e983e6890f) (w 0x7ba227c3d7089d 0xf54205415582aa 0xc9613f832483df 0x1b52194c0990651)) (q (w 0x125c00043d5873e 0x624a80008817 0x7fa0b0c4b302c1 0x146c25241ff897e) (w 0x125e27c84a6892b 0x1362000c5150001 0x132c20544a589e2 0x55e0ab800e8817))) (q (q (w 0x3a0b3c167001d 0x564007415d82ba 0x56e0ad800e82b3 0x3a0b2c165001d) (w 0x164400744a78ad2 0x12fe2aa800e8967 0x5ba007c595001d 0x2c0b74007800e)) (q (w 0x36006816e8017 0x7ca0b7c2db0861 0x1f411b819d02da 0x132e33484de8863) (w 0x1366005800702b5 0x9c2175c2d505d5 0x1f422344df8482 0xb7421c407d866e)))) (q (q (q (w 0x8b611683f889e3 0x112a1fcc3450d89 0xdb21a3c447068e 0x6b420f44f989d2) (w 0xdaa20fc6f9091a 0xe1c06384830ca2 0xc9c37e45158492 0x15561e5844a8a37)) (q (w 0x7ac2b4c3230891 0x39600280e48b23 0x15560f583230aa9 0x128620482b50941) (w 0x120c2cac4070871 0x185413846c5837e 0x1b560d284228c2b 0x2341ae46f9880a))) (q (q (w 0x7bc25285068e03 0x141e204842683df 0x1c0e13a849b0855 0x1c16062838706d1) (w 0xd5a383c20d091d 0xd9c384c28b0646 0x1c2e26e86490c22 0xb541ff470d89e6)) (q (w 0xa0614083248e1f 0xd6a388c63b076d 0xea41444713813a 0xc9c1a74715874e) (w 0x1dc19c434f88a2 0xa4438bc35d06ae 0xa441f483de8e33 0x1c6614287188e37))))))) (q (q (q (q (q (q (w 0x1c6a38ec29106b9 0x2741ae471f879a 0x1c8e04e81088e43 0x1112392c3cd07fd) (w 0xf8a393c451064e 0xb141bc47298522 0x93c005472b81ae 0x13f624c84fc8e5b)) (q (w 0xd5a397c01702e9 0x18e41dc47318522 0x18f41dc47338902 0xa441c9463d84e2) (w 0x1cde06b86a88e6b 0x1ce61f282a707c1 0xf3439282d50ded 0x1cf614c835c8e77))) (q (q (w 0x1c5a322c6450205 0xa2239fc285054a 0x1d0e1cc8741872a 0xffc20282dd0da9) (w 0x1d16051873c8dab 0x9241dd86390905 0x6c0ba46398712 0x1d2620b84888e8f)) (q (w 0x1d1e1f0874707bd 0xdda3a5c24304e1 0x90c139474d81a6 0x1d4612c848e8e9f) (w 0x17232cc2430cb1 0x191c24047538216 0x1d5619a844a8c8f 0x141a3abc1ad0919)))) (q (q (q (w 0xfc02d450785ee 0x1f603e84448eb3 0xa223adc29507bd 0xacc17742b7856e) (w 0x7140e484988ebb 0x1294288844e838b 0x11f40fe833f0393 0xbf434841fd8906)) (q (w 0x113e199835a85fb 0x1ada24cc20303e5 0xec41de44a585aa 0xcd619a874c8763) (w 0x1bf2288c2950d25 0x1a4614a835d00ee 0x422349c65b0891 0x1934119474d8196))) (q (q (w 0xcbc14683568c9b 0x1d86229848c8ebf 0x18823b1c0c706d1 0x1dc0ab4621879a) (w 0xe0c32c4765802e 0x179c14a86028cb3 0xb441a081fa8ecf 0x3ac074817b033e)) (q (w 0x67e065858482f7 0x16d20fdc4090b5d 0x2742a143418446 0x1dae12082728ed3) (w 0x1d3a3b6c04b0b31 0x1da231fc3830c7e 0xed42da836106ca 0x1da61e6840486c3))))) (q (q (q (q (w 0x168a0cfc0cd033d 0x1442cc476f80a2 0xe8c1cf82888ee3 0x19be188866e8ee7) (w 0x1c006800b0b09 0x124134856a8eeb 0x66401c47778b32 0x1dee131859e8ef3)) (q (w 0x474098877d8ad6 0x1e0612b848c8eff 0xf823c1c2630ad5 0xb4c166417182e2) (w 0x1840c380148f0b 0x93c3ba418780ba 0x1c407f478784a6 0x6a4247407181fa))) (q (q (w 0x60c0bb4789834e 0x1c941e686f882ef 0x161431787548df3 0x11de23b847c8c5f) (w 0x19fa3aac04b0b45 0x1af42c2478b818e 0x89c3ba46bd80e6 0x1d941ae478d844a)) (q (w 0x1a34139478f86ae 0x56e03a815a8d1b 0x11143c8c20503e5 0x1e1417647938896) (w 0x112a3cac2ef0f0b 0x8142254797865e 0x112a3ccc32f088a 0x1e6e197879903e6)))) (q (q (q (w 0xf7c1f2818302e9 0x1e7e06681088f3b 0x1a223d0c12f0a95 0xa443ce468981b6) (w 0x12ee25d822e8f47 0x15062a480a10a81 0xa222a4c29507c9 0xa543ce47a58522)) (q (w 0x1bfe0e186fe8f4f 0xd723d4c29506b9 0x2405347ab854e 0xe7c07147ad8006) (w 0xf143d8c3c90f5f 0x100416b84048f67 0x12c02885288f6b 0x15c4023852e8f6f))) (q (q (w 0x47429647b78f6e 0x10023dcc5c90ade 0x70c26847bb8822 0x1ef63db859a89a3) (w 0x3400580070b0d 0x1c00584a68b0f 0xb6c21047bf801a 0x8a23e0c4370876)) (q (w 0xf92100c1810402 0xd1419b4229879a 0x8601080b68f87 0x159a244c7570911) (w 0x152a3abc383070a 0x10ea2a5c5f106ca 0xad417247c58d82 0x1f1e025852a85cb)))))) (q (q (q (q (q (w 0x17ca3aac7550a55 0x1d5e3ab855f0712 0x1f261e286c30765 0x15a2264c5190991) (w 0xa141d94569889a 0x1d5c33d47cb8506 0xd6c37180a48cf7 0xc3c18a82888eaf)) (q (w 0xde606b8378861f 0xeea3e6c2870639 0xfe41e047cf85ee 0x1f4e01280b68fa3) (w 0xd1c14447d58296 0x1034383850a8faf 0x37e01a80de8a17 0x15aa383c6c10781))) (q (q (w 0x15f62be87d988ca 0xa223edc2b506d5 0x9943a347dd862e 0x103c1f482888fbf) (w 0x1f8e01a80e68fc3 0xd6a3f2c2ab07e1 0xab401447e780f6 0x94c12787be8fd3)) (q (w 0xc1c18c87b68f7f 0x111403a87908fd7 0x1e461a3832706b6 0x15da3f6c2a90051) (w 0x18b631685290262 0x1fbe2d882f70b45 0x1fc60eb81dd0ee9 0x15aa3f9c3910789)))) (q (q (q (w 0x1fd613082630d96 0x20c05f47f78fe2 0x1dbc3b382ec8ff3 0x98c2b582610b32) (w 0x123422a82888edf 0x5b60b6867d05b6 0x98c2b582610ee1 0x1ea439783e288ab)) (q (w 0x1f9430185e70ece 0x11542d186cb03c6 0x15ac3fb816b0ede 0x190222ac26104c6) (w 0x3da320c2410252 0x1fe405b8207020e 0x26c2c2467d8106 0x6a40b74097812e))) (q (q (w 0x18b631687b882df 0xa0226cc00d09b1 0xf5c0e4427f84fe 0xa06099867c8393) (w 0x159a1a7c3a7069d 0x111a33ec5fb0226 0x1bc222cc34708b2 0x392365c61b079a)) (q (w 0xf740bb40e58006 0x18ec1dc41778036 0x178c17c853a87bb 0x1dbe16982c88de3) (w 0x156a3b8c5190d4d 0x1ce41f847b9824a 0x6840ce43e187c2 0x6763328725006e))))) (q (q (q (q (w 0x108a1f3c4fd07cd 0x123227ec4010f6a 0x3400747f784b6 0xdb23fdc0070016) (w 0xad41fd47fd856a 0x1c1432884808fff 0xae157802a8ca3 0x572157c36f06ad)) (q (w 0xdbe003800b001a 0x1112382c00d02ad 0xcbc3714801865e 0x13b616284ec9007) (w 0x15a61b485690901 0xd461a880a30a81 0x1506006800702b1 0x201625984690b09))) (q (q (w 0x1312403c0c30abd 0xad42f444c5832e 0x32440348098bb6 0x1b3e15a86ce900f) (w 0x16ba35bc6b70dc5 0x163a405c59d032e 0x2036005800d000e 0x3fc07d802f0085)) (q (w 0x31c06485528087 0x45408c8532901f 0x204e1b283b69023 0xd6a40ac2a50c1d) (w 0x45c138415b82b6 0x6140f3421d843a 0x92c1c3865083cf 0x205e03a835a8ca3)))) (q (q (q (w 0xdaa40cc13b0791 0x6a4030464d8c9a 0xd8c36e481b835e 0x12ee25d81b28dbb) (w 0x3da23bc477076d 0xec3bc481d8076 0x147c23a83dc8ef3 0x18f21eec4810c8e)) (q (w 0xf761ee846f08da 0xf222f2c4690bc9 0xe7c18743098612 0x169231ec3c9078a) (w 0x42c1e445a58bca 0x146433485688bcb 0x124604984908ad3 0x135a40fc1bf04e5))) (q (q (w 0xd0c03480110542 0xeec24082d1005a 0x3ac07481030772 0x125c257863b0a2e) (w 0xe2411884c70982 0x1912008c2490186 0x1d8a016c0c90706 0x81424640e9870a)) (q (w 0x5cc0de40eb8406 0x9c4108823085a3 0x6cc10b822e8687 0x12ea1c4c4b90982) (w 0x133431882110426 0xf22108c2430712 0x24424842138632 0x124636886a28713)))))))) (q (q (q (q (q (q (q (w 0xf1a24bc4510919 0x15a2257c13d0632 0x193225dc3830192 0x196c25d44d7856a) (w 0x6a420144bb8192 0xc443ee46318342 0x8be0cb822e8d47 0x7240af81f903de)) (q (w 0x120c24082cf067e 0x133c15084c10a32 0x9cc31f8659099a 0x10ea0afc3830486) (w 0xf020e4c3e9062e 0xad434e41ef8fd6 0xb3e0a683c483f3 0x17c218bc03f01fd))) (q (q (w 0x178219fc60d0706 0x1442ae46598092 0x1f761c184808d3b 0x14e2410c0510aa5) (w 0x119c2d64823808e 0xbe42ec446788d6 0x11ae1dc83bd0706 0xd0626183410a85)) (q (w 0x88626182210a89 0x1362261c00b0a81 0x14c22a0c1db03c2 0x87c29548258096) (w 0xe0c29848278a72 0x31c2ae48298a76 0x11842b2482b8bb2 0xfc07e482d8aae)))) (q (q (q (w 0x20c610284d8905f 0x3e2419c02500b9 0x96441748358082 0xb8403887e2905f) (w 0xe5404280f88fc7 0x20e604180b4906f 0x20ee041825701f5 0x252347c68f0c09)) (q (w 0x13341a140958946 0xd0e25584a90c9e 0x172251c0830171 0x1f8c07e483d8076) (w 0x202640485f68fc7 0x20fe2d1821f0bc1 0x21063ba821f0ff5 0x1692421c085017d))) (q (q (w 0x11742bc446788ce 0x6b43e045a58afe 0x6ac07c41ad886e 0x44c2ad47c184ba) (w 0x6240d084c2908b 0x119423185ac8313 0x16b6028857488c7 0x1e34423c4610ff5)) (q (w 0x169a424c225044e 0xf82425c5f108c2 0x19f42c0484d82ea 0x16dc230860c8cfb) (w 0x21460288662909f 0x10e2429c1130c39 0x118429c44c98992 0x167423085be90ab))))) (q (q (q (q (w 0x47c08c854490af 0x47c097853e90b3 0x16c4230860890b7 0x2c003858c90bb) (w 0x44c29e458d801a 0x4942a9485f8232 0x1782092c85f0a7e 0x149242fc54706ca)) (q (w 0x217c17c853906ca 0x183242fc3b90776 0x1bc2430c55106ca 0x1bc61de83b90706) (w 0x1bc442f838310c1 0x474096853e8de3 0x14a408c852490c3 0x75c13e486190c2))) (q (q (w 0x93c2c64863828a 0x152c235486584a6 0x217c37888290be6 0x152e129886288d7) (w 0x1cb2378c2d90755 0x116c29c472d84a6 0x17040cb86069053 0x66e0cd840490bf)) (q (w 0x1c1600580070e09 0x3ea380c2910e01 0x1cb413e4145828a 0x12429c48638282) (w 0x157a434c5e110cf 0x17ba435c61d0c32 0xb6c40d486d8d4e 0x17c216dc41d0836)))) (q (q (q (w 0x181220dc5eb08ba 0x12c2f0441d88ba 0x63c01545eb8a72 0xd4604e83508057) (w 0xf9a20fc39d083d 0x4fc31e43d387a6 0x46089801087cf 0x1f3220fc451083d)) (q (w 0x69426147cd850a 0x130e0638566834b 0x14fa437c1150a4d 0x4342b346db8db6) (w 0x93c40648718b02 0x1b6c086886e90e7 0xf243f480be90df 0x21d608685608fd3))) (q (q (w 0x192411885910ec5 0xcbc1b945918982 0x1afe35f830e90ef 0x1e92398c7310511) (w 0xf2243cc35d0d86 0xfe437247eb8fd6 0x154c090852890f7 0x1f6a36dc86f0db6)) (q (w 0x31c1c287cf0c96 0x21be06387da8c97 0x15ba27ec15909f9 0x14b243ec85910b6) (w 0xd2c224412d825a 0x220609f881c90ff 0x10aa313c4d50c4d 0x11cc31343b18762)))))) (q (q (q (q (q (w 0x70c1de83b109f6 0x11d4268842a8763 0x1512215c1c308e2 0x4fc05a412d825a) (w 0x21142b744738102 0x13ee193844889a3 0x154a313c13f01ed 0x13462688129023e)) (q (w 0x21162e2811f0ae1 0x15e2441c39b06ed 0x129a2bcc5cd023e 0xb92253c589023e) (w 0x90c1ee44cb8996 0xbf417648858706 0x22260df874e910f 0x166a445c2fd05d1))) (q (q (w 0x1ec225488d84d2 0x4bc292488f80f2 0x4a425f48918262 0x22561fc83aa9127) (w 0x12ee32782430975 0x13ea244c4890fed 0xc9c1ad44fb88a2 0xdca44bc0e30fef)) (q (w 0xd2405b48998576 0x1e3c0ae85489137 0xb2a348c2950d22 0x14441e842cb9132) (w 0x2276130859a9133 0x4c0ba489f8f6e 0xf8c15886770372 0x1b52009c3e90876)))) (q (q (q (w 0xac61fc86e5094a 0x13f2227c0a1089d 0xa4c1ac44fd82ca 0x13f60ae84fc86b3) (w 0xf1233bc7a50c1d 0xa941ab46d58276 0x126e24d826e9143 0x228e14e83cd0f25)) (q (w 0x2dc05e82090115 0x229e20686f6914b 0x167a265c4cb0fb5 0x130c2f942218442) (w 0xb1e16a82c68987 0x17b2345c68b0465 0x1f6c2b1486d90da 0x8cc124855d0abe))) (q (q (w 0x21ac255864f0cd2 0x444293486b900e 0x3241b445278236 0x178422e85dc86d3) (w 0x186427483688bbb 0xc8c2d2841b09d3 0x1eac1f48357011a 0xefc36b8773054e)) (q (w 0x1b041e4837d0216 0x11ac25b43e9873e 0x11ae3a784d30c76 0x9c40df84c9099d) (w 0x12d4121834108d6 0x167c23485cc88d7 0x14dc17c863e8b9b 0x1bc2360c5f70b9e))))) (q (q (q (q (w 0x118429546f18f9a 0x18123d5c04b0bd6 0x8423e6c5af08c2 0x17142d188a9832e) (w 0x20442bb48ab8bbe 0x176a408c8610a9a 0x47c2e74845908a 0x47c2e348618bee)) (q (w 0x132e06484ca915b 0x176c2e281310a5d 0x14c409885c6915f 0x22c609885368a63) (w 0x15ea2bac8ad0ae9 0x1442cd48ad90c2 0x1f6a45ac1d51167 0x75429648b78c92))) (q (q (w 0x15bc3c580490b36 0x1e2e0df874f0ab6 0x22e615a880f0c99 0x156c2a2810d0add) (w 0x22f608b853c9177 0x22fe06382490c99 0x21b23d0c7a10b8d 0x147a436c5c70486)) (q (w 0x17bc43682f70e22 0xad411687da8a3f 0x190a116c4ff0c92 0xeca09bc773026e) (w 0x1cec1e682dd07f2 0x65c45f882c8e23 0x9a42cd87cd056a 0x230632e884b06fa)))) (q (q (q (w 0x217c15a86750c99 0x181c2f985d30986 0x166c32e837d1182 0x98c09b822b04d2) (w 0xefc37583ee8987 0xa741a287c90766 0x130c09b87cb0e22 0x13342268590826f)) (q (w 0x130e124874b0c8e 0x1faa323c111107e 0xd6c046886b0216 0x131c27187630646) (w 0x9842cd867f032e 0x20ac2ef86470b8a 0x178c2ec85710aba 0x10e418c88268bc7))) (q (q (w 0x1e2c02484c3080e 0x135424f81110a2a 0x1f6c2778663105a 0x130a323c80f056a) (w 0x18142d78111043e 0x203c323857b0ac6 0x130e0cb88b8843f 0x4dc1be821f0bc5)) (q (w 0x208210fc84b096a 0x1f3415a8197117e 0x9842cd837d0bc6 0x166c2d68137043e) (w 0x4dc2f1821f04c2 0x5dc0de421f86fa 0xd7418c81d50dae 0x64c2cd808d0a76))))))) (q (q (q (q (q (q (w 0x22e426186cf0092 0x159c2c086750222 0x22ca0bbc37d0c0e 0x5dc2e981bd84c2) (w 0x178c10f85f30b02 0x9aa0bbc13706fa 0x100c21c827b036e 0xecc1df86eb05aa)) (q (w 0x1c4414e83450f92 0x4dc11587cb02ee 0x874047861682ef 0x1dcc38f8602836f) (w 0x87e32d8568843b 0x5dc09b821d07d1 0xb7440d8420826f 0x22142f041778872))) (q (q (w 0x87609b85db0bb2 0xeaa0afc88502bd 0x22aa16ac283050a 0x9a42cd8177037e) (w 0x1c4c1a283ab05b2 0x42c457812f0a8e 0x171409b85db043a 0x4cc1be846a843b)) (q (w 0x4dc1d781350de2 0x12c108852a8767 0x7e21dfc6c1032e 0x10e429b84070d06) (w 0x90c1df81bf0382 0xefe1be86f1104a 0x8bc1fd855506cd 0x192426082b5032e)))) (q (q (q (w 0x17540af43e989fe 0x12041eb83e90bee 0x1d3c26684cf0a32 0x20720afc243087a) (w 0x57408381f30406 0xd2c1fc835b0892 0xeac35b8345069a 0xb541d7817705b2)) (q (w 0x22a42d34107889e 0x41c0df815f0bda 0x4dc212837d077e 0x8ac134859b043a) (w 0x4c432f415f8766 0x5de266826f104e 0x5da1d9c8b10bed 0xecc1f485170d8a))) (q (q (w 0x5de121837d0de2 0xd04420809d0945 0x9be266826f0436 0x76c13783e90f99) (w 0x5dc08381bf03c2 0x87409b83af06fa 0x90c11582690b36 0x842083c15f0216)) (q (w 0xb6416f8061037e 0x1c4c1a285a70756 0x17b43d08531032e 0x57c08581070bd2) (w 0x12d4134859b026e 0x15340958532820f 0x113c451415f9122 0xb7439d83ee82ef))))) (q (q (q (q (w 0x5dc1a283ab05b2 0x41c09b82d50456 0x1e4a083c84f04c6 0xd5c1ad83db0132) (w 0x10e444484b482ef 0xeac27782dd09aa 0xdf4191834506d2 0x8740bb829c843b)) (q (w 0x8ac1be866308d6 0x4dc31686f105aa 0x4dc37886d7020e 0x202437a41779096) (w 0x133c33186490976 0x1d2a10ec74f099a 0x176c41f84bb099e 0x145c45b860484df))) (q (q (w 0x101c24184b707ba 0x9bc0df84390192 0x90c1be821d0cc6 0x8c424e84c6843b) (w 0x112433181eb0192 0xb641d583450696 0x90c1be821d05e2 0x17c210ec137020e)) (q (w 0x90c10e85e907ba 0x7f210ec13706fa 0x10e4203847d08da 0xbc417982f503aa) (w 0x1441dd83b90b36 0x1f6c32484f30a2e 0x17242b785cf0192 0x172c2e385c50b86)))) (q (q (q (w 0x41c21e837d043a 0x198a0fec177026e 0xd141d5421d820e 0x101c21c844905b2) (w 0x120c0ea81eb089a 0x145c2cd82310902 0x13bc3248197093e 0x32415a87db0c9a)) (q (w 0x5dc10e837d10c2 0x4dc08381fd108a 0x17a20bbc4b50486 0x7f40bb826f8aea) (w 0x22520bbc107026e 0x7f639d83cd05ba 0xeec0df84c909e9 0x15c429482f90c7e))) (q (q (w 0x1a4a16fc2430aee 0x14841a2834b093e 0x101c16e84830756 0x130410f42f386fa) (w 0x6fc3a784cd099e 0xb7c06482f30872 0x87e121837d0de2 0xb641d583450539)) (q (w 0xb542ee88b50872 0x18dc3a542d5826e 0xbcc16a42df8462 0x41c10f86630192) (w 0x90c09b817703fa 0x17d423485a8820f 0x7f4083821d023e 0x1732083c13702ee)))))) (q (q (q (q (q (w 0x41c09b817703fa 0x5dc0fe841a820f 0x13c2083c107026e 0x6f432e413785b2) (w 0x213c083821d02ef 0xe7c1d187a4820f 0x1454191882d06ae 0x1f3415a84090942)) (q (w 0xdf425a885d0486 0x212c30181070cba 0x137414582e4837b 0x1a9c191851706ae) (w 0x21743e682f70942 0x90c1be821d896e 0x141a10fc4b50cba 0x147c28e867908e2))) (q (q (w 0x17bc43685f10bda 0x6f410f85e90bb2 0x22720dec10706fa 0xd9c275839703f2) (w 0xe7c1d187310646 0x197415a8515105a 0x1f34301885d0812 0x6f60de810706fa)) (q (w 0x5f423b859307a5 0xedc21386ab0546 0x8b427985090a2e 0x91c17b83d90812) (w 0x180c42e87cd048a 0x6f432e821d096e 0x5f6425810706fa 0xf220dec3230ddd)))) (q (q (q (w 0x1c44301421d862a 0x101c0de421f82fa 0xdf439d87310df2 0x87c1cf83a30c06) (w 0x12d20dec10702fa 0x180a0dec1bd0486 0x5f40de81fd83fa 0x21e40b4872e837b)) (q (w 0x108c158873904c2 0xe8c1cf873b079a 0x41c30187110292 0x5f40fe81bd02fa) (w 0x10742ff41079096 0x6f6234852a82fb 0x1bd2083c107109d 0x22f20fec11f0dd2))) (q (q (w 0x5dc331421f8222 0x88c0cb868a845b 0x151c2ef82410246 0x17142f0882b0aba) (w 0x166a122c88d0447 0x91612282690f56 0xc3c1224247827a 0x1c82122c2470792)) (q (w 0xe741228819054a 0x91608383a50cae 0x15c2123c2910025 0x198a151c5d909d2) (w 0xac642587cd0d9e 0xc8c1ae808d0546 0xb5630187310522 0xb54085821d0db5))))) (q (q (q (q (w 0xbce18a86e0843b 0x17142b8811b0a5d 0x6bc0d5848a85eb 0x6ec21f8039008a) (w 0xaac36883df0eca 0x166c3018633054a 0xa941ab82f50f56 0xbcc16a810b0792)) (q (w 0xdf412280e1043a 0x195c1ce83a1058e 0xe6083822b074a 0x3a2022c2930c55) (w 0x8cc19184c709c6 0x88c12081970e26 0x1714415855d0bbe 0x1f320d5c5db0bb2))) (q (q (w 0x1924425882d10de 0x12d43b5882c835f 0x88e0d784cd043b 0x12dc25a81291059) (w 0x4dc0df8223048b 0xbc4409413786fa 0x10ec2b2853d0ac2 0x9d413881bf0482)) (q (w 0xf6c25a82450682 0xd141fc83570e26 0x13342798137075a 0x6ac301837d035e) (w 0xa2209bc2690b36 0x65c28183cb0e36 0xc8c32e884b0f9a 0x9a42cd837d0e62)))) (q (q (q (w 0xe409b83a70752 0x12da09bc603020e 0x217441687cd0c96 0x31c120864c832f) (w 0x65e0cb865c8357 0xbdc32081c31119 0x171c2af85e90bde 0xdf4122865d032e)) (q (w 0x1f3a111c1370072 0x1f3425b82b50e1a 0x9d61be824590ba 0xd84163c4610a9d) (w 0x1844145835d013a 0x13ac27984e1076e 0xad409783670e16 0x12d43e684b705ee))) (q (q (w 0xc8c1be827510ba 0x19741d483a70e62 0x88c09b80391096 0xeb209bc603020e) (w 0xd140df88270cde 0x13341ad821d04e2 0x6bc0248241011a 0x198c41684b50562)) (q (w 0x12dc268865d06fa 0x6be09b8039020e 0x17242b081110aed 0x212c0cb821d89a2) (w 0x65e09b8039035e 0x112a0d7c2470e29 0x88e1ad879300ea 0x6bc15a82f103f9))))))))) (q (q (q (q (q (q (q (q (w 0x198c30184b50f9a 0x65c32e84b706fa 0x212c0838039026e 0xa8c3808714835f) (w 0x1cc4191824506fa 0xdf408383a9074e 0x17d43088600848b 0x1384145861308ba)) (q (w 0x1f6c04684eb06ba 0x5f406482b50d9e 0xdf412285dd0b4a 0x198c08f84b482fb) (w 0xe40be8245896e 0x212c0d78197026e 0x4de0ea81c88073 0x5f60408099016d))) (q (q (w 0x9a40cbc7a30511 0xf343a282dd0e4e 0x23427441af8e76 0x1cc4148832306ba) (w 0x6bc30142478cc6 0xa2213ac039020e 0xf3416e8727048e 0x180c083837d0e76)) (q (w 0xeb2123c03904ea 0x1cec1e682dd0e4e 0x91e123884a8547 0x195c15582a50c35) (w 0x41c30182a30792 0xa8e123810b0072 0x41c15183a5096d 0x136401287f88557)))) (q (q (q (w 0x21f430d81830402 0x105424284470c5a 0xf340d7829107ca 0x6be1da810b0e76) (w 0x9d42e6811f0b49 0xaac1518715035e 0xe60838039048e 0x41e0af812d0b91)) (q (w 0xe411682630071 0x4b6428865c8073 0x154a0afc0c70b21 0x22ec10f853f0246) (w 0xe601c8856835f 0x21fa100c8170ead 0x99401c421f868a 0x99c096859a845b))) (q (q (w 0x57201cc22d0072 0x1662068c0d501a2 0x99c2b5805104ca 0x154c0938528825b) (w 0x17e408f857e845b 0x16a408f856a848f 0xa8e02d87b684eb 0x182a116c5270459)) (q (w 0x16d2155c46108ca 0xaac2d982b188b6 0xc3421686f685ab 0xbd6023859a85bb) (w 0xc5610c82150d09 0x166a1b3c03b01f1 0x12c446439d84ca 0xcf41a9827e8743))))) (q (q (q (q (w 0xcf621583b084ff 0xf121a9c2ab0b65 0x33407c43a3874a 0x5ac1f843a98076) (w 0xec608a8544875f 0xece05180a10b11 0x8821dac26505e9 0xc3c1e342218682)) (q (w 0xf1209ec13d0683 0x1d421dbc3a5028e 0xb4c37b43bf8832 0x45c0db42d387fe) (w 0xf1e00e8752836f 0x190c1e9c7730789 0x104188806487af 0xe76028839c87b3))) (q (q (w 0xf7e16782f30cad 0xf5a1f4c2f70779 0x8e41bb43d78286 0x1ec19b42398882) (w 0x1f5a1b8c34506e2 0xfbe30d83cd054a 0x1aba201c6af0789 0x37c1bb43138626)) (q (w 0x44426f40df86e6 0x106642c85c886e7 0x100220dc23f0389 0x1f4a0d1c48f0346) (w 0xf5418d4401827e 0x7e00f805c8637 0x15342bb81170831 0x22642a4441990fa)))) (q (q (q (w 0x109631182ee883b 0xa2217ac2f50a71 0xbfc1764427884a 0x1106441821c8857) (w 0x11760ee822704f9 0x156c2b7810f0a59 0x52c22e422d845a 0x107e143841e88bb)) (q (w 0xb2a1d4c1350751 0x105c24742cb8ce6 0xc6e142831a88d7 0xc6a16ec30705b9) (w 0x894003431b850e 0xe42464477844e 0xa54001878e88fb 0xf12241c7a70a92))) (q (q (w 0x9443b0448f8292 0x1276204863884a3 0x128609288750a99 0x10d2251c0eb09b1) (w 0x103c16984390312 0xbc07f41898f6a 0x3ea070c0e701c2 0x52c01444358f82)) (q (w 0x1ff205dc0bb0172 0x6f429a414b8192 0x39e34a80e6837b 0x7e611786a103f1) (w 0x1ef2117c2470ba1 0x62445341cf839e 0x1a8c152831c8313 0x91e21b843b082e)))))) (q (q (q (q (q (w 0x19743e682b507ed 0x26423943f79096 0x11ce09f817c882f 0x170203fc09900fd) (w 0x92e33a85590496 0x3ea25dc4530f01 0x8d424640e181c2 0xd5c152828908a2)) (q (w 0x69420244c38782 0x4fc00a41a587fe 0x16221ffc06100be 0x1cda06cc0db01b2) (w 0x4e405b4405858a 0xa840bd44c7803a 0xa36146888682f7 0xa8638a846b0511))) (q (q (w 0xc6a235c01d0eb1 0xc6e1e4830f0632 0xbb418084a50df9 0x13262d282950d5a) (w 0xe341c586770b49 0x15f42b984c90072 0x2f410480b68993 0x31440785588413)) (q (w 0x14aa062c8070b76 0x10a2267c59f0236 0x5ec1dc44298936 0x13cc13982710776) (w 0x12ac2548495099a 0x1aa401c417b8482 0x159409a85388773 0x68e20a81a2892b)))) (q (q (q (w 0x1ce224dc3cd111d 0x13461e682910f1e 0x56e193815b068d 0x4c21f830308f9) (w 0xa4438d867706ae 0x125a009c2a10506 0x15943068013074e 0x174411e82410486)) (q (w 0xa8633580388027 0x1aba181c1230ac1 0x1c3c45343a785e6 0x133c2b5443f881a) (w 0x14b41eb83b088fb 0x46c1eb85248763 0x21521d8c3b1022e 0xf2224bc47d0236))) (q (q (w 0x125c296804905f6 0x8b4316839f0216 0xe7e288869085f7 0x3f204dc09b0211) (w 0x2401d80890416 0x82e17e866a8113 0x125e03b80730d49 0x8b408586bf0791)) (q (w 0xbcc20144cf843a 0x100e22d856485e7 0x168c2f387a90c05 0xb5226ec08d0092) (w 0xb442c242d5887a 0xdb42d3832f0596 0x11fc24083f506fa 0x16d42f3860308de))))) (q (q (q (q (w 0xd4c0aa806700de 0x71c0b084bd05aa 0x64c0ca81f7037e 0x8cc118874f04e2) (w 0x193c3348519099a 0x137408184ab0952 0x166c1f985ab0b06 0x40a033c243008e)) (q (w 0x90c0338343062a 0x28c050800e80cf 0xcbc133879280df 0x1264243844882ab) (w 0x1bfc009885c82c3 0x11941a985e704e2 0x4e23085d10c06 0x12dc2b2831b0a71))) (q (q (w 0x4c09781230256 0x8841fd850509aa 0x98c2cd868f0ba2 0x99c2df810504d2) (w 0xb0430281550796 0x36c1bd82b3058a 0x274050806f0a9e 0xd4c2f3832f0a1e)) (q (w 0x14e2037c46108ca 0x4ac25b85650c7a 0x42c230812f0246 0x1ea401c83c4820b) (w 0x55623283530bce 0x1e7c04d844f001d 0x1d140074195813a 0x654065c0cb038f)))) (q (q (q (w 0x12dc09485650f3e 0x274301806f02aa 0x98c2e881050a9e 0xd4c2f3810b08c2) (w 0x1a3c26b410588ca 0x3a0cac5bf0c0a 0x65424d83cd0d2a 0x20b407283850482)) (q (w 0x212c301846506a6 0x39606084610b7e 0x424072879f0195 0x9a413387a90bc2) (w 0x12dc23082630ba2 0x1bc2f3809d02aa 0xbe432040cb8c06 0x20b42f081c1070a))) (q (q (w 0x4cc3d484b70a72 0x274065813b0272 0x1bc42586030bce 0x9a42cd82670b7e) (w 0x32e23082630ba2 0x71a072c4610bd5 0x3a42b284950f3e 0x16fc1ad83230666)) (q (w 0x7e2029c05304ce 0x22a40d9884f042e 0x180c02980e481d3 0x4c26686491096) (w 0x9a42cd81050442 0x153c13385bf04c6 0x179c03784610196 0x14e2029c46506a6))))))) (q (q (q (q (q (q (w 0xf2c0e08791027a 0x181434787ff01d2 0x212c23283530bce 0x130425c85d100de) (w 0x88400984cd09fe 0x98c134859b020a 0x32c2a782670b7e 0x4f42f540e588c2)) (q (w 0x12dc07283cd0f22 0x1ea42f0803900a6 0x180c23283530bce 0x99c134859b00de) (w 0xd543c9405388c2 0xacc35640e58f3a 0x1a3c3ff83fb0bc2 0x3941e583cd0c0a))) (q (q (w 0x179c02980a30142 0x212c301846506a6 0x4c26684ff00de 0x9a42cd81050442) (w 0x153c13385bf04c6 0x15fc009c4610196 0x78c411405388c2 0x32e454806f896a)) (q (w 0x1d2421787290511 0x1fec27d84530d36 0x1e240e881b90946 0x77c12887fa81d3) (w 0x3a63c480e904d6 0x41613081e305e9 0x5bc1f187350541 0x57c2664133885e)))) (q (q (q (w 0xe4c139882d1096 0x122c248823d04ae 0xbec3fd84530266 0x7540e881cd0372) (w 0xdf408285d104d6 0x15fc11585e701d2 0xd4c1e681bf0026 0x1d02082c46108ca)) (q (w 0x183c36683770522 0x3242b2884b065e 0x46c03380c10186 0x7540e985390ba2) (w 0x1814009857f0bce 0x11842328353079a 0x166a099c105109e 0x41442781330196))) (q (q (w 0x11941a983cd0c0a 0x6fc00984610afe 0x1ed43c882888197 0x41638d81930d1e) (w 0x213c082821100dd 0x11941a985e701d2 0x4c230857f0456 0x1be2cd80cb037e)) (q (w 0x3a6197839310f5 0x1bc07484830071 0x32c38d846506a6 0x10cc176406f8bce) (w 0x14e432c82950eb6 0x179c065806f03aa 0x1be00984610afe 0xb7a065c2430685))))) (q (q (q (q (w 0x32c30c8219042a 0x32413085d10486 0x4c230857f1096 0x98411740e9909e) (w 0x416230810b078a 0x1c9c144866f10cd 0x11941a9810501d2 0x15fc2f3871b00de)) (q (w 0x1784459801308c2 0x3a600984610afe 0xc1c046802d096d 0x15fc17687a905e2) (w 0x179c14a84610026 0xb600981051096 0xb44278727084d 0xd4c07482950906))) (q (q (w 0xb62f3871b08ca 0xcbc3cd888f06ed 0x11941a985e7005a 0x1cc287402d8456) (w 0x3a074c32f06ee 0xcbc16580e91006 0xd4c1e684610bce 0x1bf42f340e988ca)) (q (w 0x123403a84988267 0x132c19f845109f6 0x12dc1ab835b0516 0x12429c86a30632) (w 0x15fc11585e705e2 0xf3430281330bc2 0x212c230846506a6 0x4e6009802d01d2)))) (q (q (q (w 0x22ca09dc06f0875 0x3a44258619020a 0x4c230857f005a 0x14042ca83f6820b) (w 0xd7c04681050956 0x178409c813b07b6 0xf341e585e70266 0x3a4230846506a6)) (q (w 0x1652082c06f005a 0xe5c29c83f70d46 0xb8c0a584eb0092 0xf3430283cb0afe) (w 0xb4074884b08c2 0xc9c191801300de 0x11941a985e7020a 0xb410585e0805b))) (q (q (w 0xd4c2f38105064e 0xbf2016c46108ca 0x3a601c82a10a36 0x183c11183db0875) (w 0x3a4197806f0456 0x11941a985e7005a 0x20b40618644820b 0xd6c3a184b7011a)) (q (w 0x41417888150626 0xcbc1be80130afe 0x179c230802d01d2 0x20b2082c46506a6) (w 0xc4c3a184b70226 0x11941a985e7102a 0x14e40e487428267 0x12dc089811d0aca)))))) (q (q (q (q (q (w 0x41408581330792 0x15fc037802d01d2 0xd4c2f384610026 0xa72016c60308ca) (w 0x23c30c406f9142 0x41609a879e811f 0x1bf41938295084d 0x93c129800c8267)) (q (w 0x4ee0a3863c8273 0xf2209ec0f3017d 0x11842a1414f829e 0x135440f41558a9e) (w 0xdac20384ef0872 0x90c1c38515018e 0x5be142828c82bf 0x7ca074c38f01d1))) (q (q (w 0x3ac1ad84c300ea 0x1c1c18684fb064e 0x1aba074c0e90782 0x65601c8193902a) (w 0xd4a0d9c3270555 0xe0433041b98452 0x2241d441c186fe 0x150c009885a8113)) (q (w 0x19b414441c78a9a 0xd4408441c985fe 0x74e3cb8352839b 0x15fc29c811d0bf1) (w 0x7e61c7837683ef 0xd4a105c44b06a5 0xe416742118e76 0x179c10ac30905e6)))) (q (q (q (w 0x42c10e822d035e 0x71e0e38544842f 0x45e29481170a49 0x45c095811b0a7d) (w 0xf3416e86ca822f 0x86633283528237 0x1974028805308a9 0x8ae19783528453)) (q (w 0xd4a118c44706a5 0x11241a94233888a 0x9ae1e6835284a3 0xf42138c43d08ad) (w 0x110c1a94273887a 0xa5621e8338851b 0xd4a150c45106a5 0xcac1a942ab864e))) (q (q (w 0xb461968352858b 0xd4a16fc43d0675 0x10f40fa42f38666 0x7c60f8835283eb) (w 0xd4a17ac6a906a5 0x1b941a942fb8d8e 0xc4e37d8352860f 0xd4a18ac41f06a5)) (q (w 0x10f438b431b8dce 0xcae3938352864f 0xd4a196c61b06a5 0xfe41a9432f869e) (w 0xce61a383528667 0x1c6219dc72506a5 0x183c1a9433f887a 0xd1e21e873e8687))))) (q (q (q (q (w 0xd4a03ec07d06a5 0x1d7c1a9434f8c42 0xcd619a835286a3 0xd4a1b5c79b06a5) (w 0x1be41a9436d8f32 0xe1e317835286f7 0xd4a1cbc7d106a5 0x1b2c1a943cb88b2)) (q (w 0xf464018352879b 0xd4a1edc80106a5 0x1e4c1a943f38f22 0xfde40a835287eb) (w 0xd4a1fcc50f06a5 0x1da41a9419d833a 0x107e369835287f7 0xd4a213c4fb06a5))) (q (q (w 0xe41a9442f912e 0x88e11183528073 0xd4a219c87706a5 0xfbc1a944438cee) (w 0x8e611c835287df 0xd4a20ec43d0839 0x12ec1a943b98772 0x10162028352887b)) (q (w 0xd4a222c4d106a5 0x3941a9416182c2 0x4ce099835281cb 0xd4a0adc15b06a5) (w 0x87c1a944478fee 0x3a60748352843f 0xd4a0c9c19306a5 0x8541a94195832a)))) (q (q (q (w 0x85e10b8352842b 0xb3a08dc11b06a5 0xcc41ad4353874e 0x1126191814a874f) (w 0x1e32225c2f70ccd 0x1e0a18bc255062e 0xf7c295444f8226 0x114e22a827c88a3)) (q (w 0x16a1d0c3a10b45 0x4bc3be445781e2 0x4343be44598232 0xe94237c5570246) (w 0x11fe2a184590b52 0x49c228c4510b51 0x43c22844878252 0x121c2cf87830226))) (q (q (w 0x16a2243c47f08a3 0x121c2ab83a50efe 0x1e7c02285848917 0x179c012809d08e6) (w 0xec04b44738e2a 0x1d62248c10900ba 0x114c112878d0fe2 0x11cc13a859f04aa)) (q (w 0xe94245852b004a 0x11fc24385570e2a 0x2cc3ac43a58216 0x89418b878d0fe2) (w 0x9d42cf825508a6 0xc5e1ef83a50216 0x424239c09d0bcd 0x1e240f380bc88ff)))))))) (q (q (q (q (q (q (q (w 0x11fc066809704d2 0x79e13180850d46 0x25c3ba81850169 0x3fc1d4825704b2) (w 0x131a0f3c05b03ce 0x25c084819f01da 0x131a0f3c1e70076 0xec0cf80ed012e)) (q (w 0x79e0f3805d0922 0x67c417883b0ee9 0xc5c0f3801d0046 0x155a0f3c3a50216) (w 0x150a0f3c1e708a2 0x16a218bc1e708de 0x98c2cf812f076e 0x114618b81e70a86))) (q (q (w 0x15ac08c83a30b51 0x79c2a1831708a2 0xf142d441e78216 0xe94085856b023a) (w 0x98c18bc1e70a56 0x1954134876c8747 0xe8c2cf81310b52 0x14ac23d810b062e)) (q (w 0x113c2d441e783ce 0xac410a43178aae 0x14ac158c5e70216 0xc5c0868543021e) (w 0xc5e131856b0aae 0x1f241a287130bcd 0x48c2a18353059e 0x42c0f381110ad6)))) (q (q (q (w 0x4a42d481270a56 0x4462ab83170b3e 0x167a093c13d0785 0x2d404b827508aa) (w 0x9d42cf41298216 0x20c07687f10922 0x18c01d81270252 0x49e088810b00ba)) (q (w 0x16142cf809b04e9 0x3c4076808104fa 0x2fc088803b0216 0xc3a02bc0570216) (w 0x44408580571086 0x4a608580be80af 0x2f209ec10b08fd 0x9d409e80cd012e))) (q (q (w 0x4a404187f10b3e 0x49c02b805b07ce 0x161202bc1110216 0x2dc04080ed0136) (w 0x44401d810b012e 0x26c1f382748137 0x44401f878d0b3e 0x42c31e409b80ae)) (q (w 0x972093c11101db 0xa043138129834e 0x25c066805b04ce 0x42c136812704ea) (w 0x2bc04d811103ce 0x1fc402d413d80ae 0x9b6085822504bb 0x15c136813d0b3d))))) (q (q (q (q (w 0x18c40fd413d8136 0x33c121876f0852 0x99c3cf81090b3a 0xc3c3ba85b104ea) (w 0x61417882ff0d46 0x16dc02d805d037e 0x26c02b821b03ce 0x4f405b80850412)) (q (w 0x167a02bc1110216 0x4f4104805704ba 0x11fa02bc10b0136 0x1e1c2cf8275033e) (w 0x8c00e81110216 0x25a04dc2b100ae 0x67c08480ad1102 0x15c00e81110216))) (q (q (w 0x2c422940978136 0xac404b82750b3e 0x42602b809b0216 0x94406880790c69) (w 0xb64144834b0666 0x42c3c681d700c2 0x3dc1b880bb0222 0xbaa03cc10b0222)) (q (w 0xe4223828905fe 0x8c00e82d500f2 0x25c13a859f0136 0x9408887430562) (w 0x2e203cc10900ae 0x42c03c803f0f1a 0x25c13a859f0222 0x9f203cc1090562)))) (q (q (q (w 0x42c04180b30fe2 0x1e3413e40bb8222 0x1e407f803f00aa 0x25c13a859f0176) (w 0x42c02b82b10136 0x15e3fa80558222 0x11f409886d50b51 0x15429580570b3e)) (q (w 0x206418083a080af 0x11f409885a90ee6 0x15429581110b3e 0x9843b6407980ae) (w 0x168c02a852b00f2 0x16a408e8782812f 0x25c3d7852b0137 0x1e402b80550222))) (q (q (w 0x15c0a7809a80af 0x15602a852b00f2 0x4542b5812b0ef5 0x49c02a85430a56) (w 0x15c22c85a880af 0x123a02ac0550a86 0x38a02bc1490f62 0x1d9c1ab82ed0556)) (q (w 0x1dda03cc5e705aa 0x168c09d852b0096 0x179c16a80388097 0x26e1c88038812f) (w 0x215a025c0790095 0x89c005402d805a 0xc0cb4079844a 0x3460c383568177)))))) (q (q (q (q (q (w 0xc0a084c46500a9 0x1ee42e44111825e 0x15da088c1c70222 0x7e42204125824a) (w 0x74c03a83f8824f 0x150402f407586d6 0xbdc17c85b10a56 0x17c27b83ba80bf)) (q (w 0xe3c183405f80aa 0x168c018805f0b52 0xd442c2828b0552 0xacc1fb83d10686) (w 0xbd4366828906fa 0xdb411582fb06ee 0xf3c03a81d303e2 0x74c11c83da80bf))) (q (q (w 0x13b402f412b80ea 0x1b341e884430b0a 0x1d40e981f10456 0x3741e8838680bf) (w 0xccc02f40dd80ea 0xfe202fc12b01ba 0xd41e8858500e6 0x1ce115843306ee)) (q (w 0x36c17886450ad5 0x125c06085850d7a 0x1abc1e785a90d4a 0x8ac02a83510dfa) (w 0xf44039837d00be 0x180a06ec3f9011a 0x15aa095c05f04d6 0x1484258861d06c2)))) (q (q (q (w 0xdf402a84810e66 0x1abc2d483f9011a 0x16dc3a185570492 0x17c1e782910726) (w 0x167a098c0730686 0x442b5826307ba 0x113412881eb0b6a 0x16ac2ce82490262)) (q (w 0x8ac02a85a10b06 0x16a43a1855706fa 0xa441c985b70d5e 0x1cc1a1805f079e) (w 0x3742d1812d0256 0x17e44985888023 0x1ce12586b10ba5 0x222a06ec4a70b1d))) (q (q (w 0x13e2095c16f0c4a 0x1b44099412d8192 0x4b430c4131883a 0x1b441628288825b) (w 0x1a5c249842504e6 0xd407c413d87ca 0x4fc1b341498062 0x1cc12585b8827f)) (q (w 0x5c09e846680e7 0x53e03b80a90032 0xb340b7c1b908cd 0xc19b828705de) (w 0x640a782df002e 0x20120a7c0770152 0x27c1cf82ef0586 0x61e0a7835500ee))))) (q (q (q (q (w 0xd5400b81b90c05 0x1dc0c380a5029e 0x65e23285b6830f 0x53a0c3c2d5030d) (w 0x1524231419f8c3e 0x67c1608765037f 0x61c0a7822b04e6 0x71e1aa8794833f)) (q (w 0x11942d3812d0b39 0xacc130862d03a7 0x9cc3d382ef04ca 0x79e17684630616) (w 0x9940f5c7a702f1 0x98410e41f1802e 0x4fc0f581f103a6 0xc8417782b3006a))) (q (q (w 0x5c05282ed03ce 0x198c191808d0f1e 0xd240c3827300ee 0x53c1aa8327068a) (w 0x52410e4035833e 0xd40df41d38216 0xd60c3814f04e6 0x166c02388550a55)) (q (w 0x35409f804784ca 0x198c03b8003014a 0x6f61da81bc837f 0x2fc0c0826502e9) (w 0xc0998131055a 0x6f412f815305da 0xaac33181bf0856 0x2940a78355006a)))) (q (q (q (w 0xf8a098c0770006 0xbb413281750fca 0x22c215816b037a 0x22e155812b0006) (w 0x22c02382ff1079 0xd5409880ab015a 0x53c01a82ab0cc6 0x11e03b8003014a)) (q (w 0x2ec01b828d0475 0x93413286030d5a 0xaac17682d90756 0xb64174408b81aa) (w 0x11c04583ad0572 0xd5401a82ab033e 0x67c4254047829e 0x215c3ae812c8117))) (q (q (w 0x198c02383230116 0x11e046814f06aa 0xae401888330511 0x7da018c2ff0c52) (w 0x42c02a803108c2 0x1dc00180a5008e 0x53c01a82ab06aa 0x67c0c381c68063)) (q (w 0xaaa018c14f0062 0xd5417680e305aa 0x38a018c031029e 0xc201ac0310d76) (w 0x4aa01ac0350d72 0x4c2d440478366 0xbf2045c0350062 0x179c1aa82ed0366))))))) (q (q (q (q (q (q (w 0x18ec1b083bc8157 0x134c340888c8177 0xbc4185852b0176 0x179c018835505da) (w 0x2ae110808b0156 0xc41aa80470765 0x11e2f380ab0b3e 0x12d4055c33d0b69)) (q (w 0x166c029885d0177 0x404335826905e2 0x11c04580310c06 0x119c09e8784808f) (w 0x1dc0538019002e 0x5ba045c0470f5a 0x6404582bf05be 0x1dc02380a7002e))) (q (q (w 0xc4239803104c6 0x1d1c216816c8033 0x66c0f9849902d6 0x5640cc83390de6) (w 0xa141fd826b0676 0xbbc1aa85e6808f 0x120c25940198032 0x9a40ae84690bce)) (q (w 0x6402a803100ee 0x1dc05185e680ef 0xd240a440778062 0x44418281c9094a) (w 0xbb42128263020e 0xd43d6835505de 0xc403b80190216 0x3da00cc03108e6)))) (q (q (q (w 0x1bf4301403182c2 0xd600180a90032 0x1de05f8023113d 0x8c045c035113d) (w 0x83a051c003014a 0xd0c0fa839b04e2 0x35614a8038814f 0xf401d826103d1)) (q (w 0x28c431872d01ee 0xc05281410162 0x2fc34380788147 0xc05281410146) (w 0x72c2a587bc8147 0x73a083c14104fa 0x9f4083800b08ba 0x20c05780350282))) (q (q (w 0x41e00180a50146 0x1cb4078869f0115 0x50405180ad020e 0x1da051c003014a) (w 0x94c39680ef00f2 0x9e402d40778282 0x8a444e40ef8162 0x50404580ef04fa)) (q (w 0xd40518077005e 0xa22017c003014a 0x1bc0c882ab004e 0xc7203bc3ef02f2) (w 0xcfa013c0270046 0x3d40bc82890e56 0x9c05f8191010a 0x6b421d840f00ee))))) (q (q (q (q (w 0x9841eb80030db2 0x89c0ef827d04aa 0xd2405f40278282 0x1eda03bc289053a) (w 0xfb40c7807707b2 0x97c0f9802707d6 0x5040b5822703be 0x1fe2013c2610b36)) (q (w 0x352014c0030052 0x2fc1548357014e 0xa414182850086 0x78c0ec800b0106) (w 0x1cb40a0886304be 0x76401e82a28053 0x9c01480b100f2 0xd401782610b36))) (q (q (w 0xc05480a50282 0x1bf400c87a8804f 0x1d0c06980fa8053 0xd623085d6805f) (w 0x168201ec38307b9 0x1f942914035806a 0x8643da84110592 0x81411b84d9034a)) (q (w 0x60c119820b07ea 0x9ac0028003065a 0xb741a740438372 0xcb41358285072e) (w 0x212c328882c80ef 0x113433184b5109e 0x7941188267028e 0x10c40d0827b033a)))) (q (q (q (w 0xc341e287e10872 0x1114144834f0f6a 0x1dc19b80290072 0xcb40c180430646) (w 0x5cc001800504d6 0x142c38240798372 0xe422281a3069e 0x10c03b83370052)) (q (w 0x9ac001800500f2 0x10e0dc832d0306 0xa414480390d65 0x9940dd83f30f6a) (w 0x9ac3ce832d0372 0xb743f240798086 0x22e0c182c905da 0x241fa8077066d))) (q (q (w 0x6ec1fd87b50116 0x1e7419681b904ca 0x10e03c804304d6 0xc6c03bc4850781) (w 0xb2403e8009066e 0xa2414782a50522 0x9ac3da83fb0432 0xb0c1e640798086)) (q (w 0xf841f8801b02ae 0x6e135842302d2 0x144c16480030535 0x86416882ab0036) (w 0xa1402187b507f6 0x6e13580790666 0xfd42cd826703dd 0x1eec41883eb02e2)))))) (q (q (q (q (q (w 0x8cc03c83390666 0xfd2045c01b04d6 0x108c0b483f10fbe 0xa143da82190116) (w 0x6e00d826b00f2 0x2416482e7072d 0x10c3da83fb0036 0x96a00dc26b00f2)) (q (w 0x9dc11a82e707aa 0x123407583c1078a 0x6c34c84150542 0xfec03c83390666) (w 0x6e021826b0432 0xedc0a882a10911 0x3ac152831f0512 0x1f203cc3c1078a))) (q (q (w 0x1e419984850072 0x107c168804680f3 0xa3c14486570542 0x9ac11b8079052e) (w 0x104c206801b07fa 0x1ad403b40478086 0x104c02382310672 0xb4a023c04304d6)) (q (w 0x8441e0407781c6 0x11c189807700f3 0xa3c15b407d84d6 0xc4c19d807d0117) (w 0x1e2023c043008e 0x10c13580770116 0xb9c1e040778676 0x1dc14383330dee)))) (q (q (q (w 0x1de021826b0676 0xfca03cc26b072d 0x144c03c811b046e 0xa1c19c833306f6) (w 0xff4023826b050a 0x1d1a03cc01b00ee 0x1f60f9826b02d6 0x22e03c86ed00ed)) (q (w 0x1f140bf81b50e8d 0xa0c39c82a706f6 0xff4023804304d6 0x22c03c801b00ee) (w 0x10e18783c08037 0x40a023c46900a9 0xbcc0ac40778c2a 0x14b408a856e80f3))) (q (q (w 0x14ea045c1170a8a 0x46408a85fb0276 0xa22051c58110e2 0x1cf403c40a58e3a) (w 0x104c19d82bd06b6 0x9ac19580a50f6a 0xbcc0ad831a80f3 0x1f2053c26b0012)) (q (w 0x213203ec1f3075e 0x66403e83cb02d6 0xaac05282830f6a 0x29c27e826b07ea) (w 0x111c052407d8e7a 0xb5c0cd807c814b 0x294135840f09fa 0xdc19d873d014e))))) (q (q (q (q (w 0x1ed439e80a702b2 0xde03c826b014a 0x142a03cc1350e99 0x1134118407d887e) (w 0x1f603e8188814b 0x1cf400b82990371 0x5f40c580b8802f 0xda053c0810286)) (q (w 0xd420540a98142 0x2fe01a84da8163 0xe22000c0350001 0xd40bd40eb806a) (w 0xd601a81c081df 0x312078c1010941 0x2401340c58202 0x3c60788124804f))) (q (q (w 0x8b206ac0d50f85 0x179a07ac62d0762 0x41e30182c10d5a 0x20e208ac22b06ed) (w 0x7740eb859708ee 0x174c00e804100b6 0x19f408e811f0a76 0x1b0c2c0810b0bf6)) (q (w 0x42c32980450512 0x1160518551088e 0x65c02282f306b5 0x28e13583f4808b) (w 0x45e2dc811f0ad9 0x46e2c0811f0ba5 0x3fe01f825901fd 0x25208ec0a1074d)))) (q (q (q (w 0x13430c804f0002 0x27c00e82088003 0x4640298054809f 0x2541638054812b) (w 0x4662308054812b 0x47e2b281210a71 0x48613e854b10e5 0x25609d8095096d)) (q (w 0x1a72092c4c90789 0x434130859b0612 0x254078810b024a 0x1eda04ac26302aa) (w 0x25440886db00ae 0x25613182610b36 0x26e3b983470135 0xf141c883c900ae))) (w 0xaf 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,389298149470488493894053819065873750753298),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,80273610948728),(8,120410952581174),(9,1302583),(10,109412682498185),(11,1058472920454586482),(12,14161666199),(13,1058472921126355058),(15,7674750846158937096327),(16,7416311777694326096007),(19,869281600038428811),(20,15503909071),(21,128103306305670),(22,16174759991),(23,66196068168295132548989075),(24,36724183150137125279674021253550801010),(26,14315123814493904920648),(27,1058472920454709362),(28,995415378846400626),(30,37783396411922195417628704),(33,123709823811729),(34,76170259447324546872344609),(35,843809),(37,15100780598),(39,7932915191198860320903),(41,450590),(42,442401),(43,1013428126611669149),(47,58034195383254618657792033),(51,309517350985362219609727647761),(55,1035946125889773774),(56,8117414157133615882380),(57,1135012671697158205),(58,1017933926738903154),(59,19647258430245742634549270),(60,716158662482223249),(62,9335137998015014060238),(63,64987511238522682488291475),(68,4462655047742924050855373231497355),(69,864778000075456545),(71,86441553675610017862246425),(74,12953255969),(75,14832845006),(77,68010231796106400993231005),(81,8671010161618616205426),(82,124256760275058),(83,68010010214469245141696659),(84,8671010164365583343730),(85,34155733432787281780269088),(88,1841990940500246534),(93,58032608742556006688874528),(95,1837523629186318408),(98,981886983817388059),(101,86745039536134485736423450),(104,64987511373633969777156236),(106,8154442781860782784658),(108,8080538682834816122944),(110,67706930159792552986853409),(111,66499000698567076326113426),(112,4462669911486872350414054800654482),(113,123709286916303),(114,4685796232327918636607165634232434),(115,71032730812567764683939986),(116,9335137995815923671154),(117,14351814606019314769930),(118,123705595404321),(119,47688082829932397421023843468236267546),(122,8892195421527541555231),(127,76472675437228434505498769),(130,716158662482206859),(131,14698537099),(132,942113),(136,1008911880117485601),(138,990912328974418034),(139,7084387480703087362081),(140,991265),(141,9298023791147810037793),(142,120410952949907),(143,702640714760331289),(144,4543737651690220044629892014415968),(147,76472638710391065552306209),(148,9298023808194401697969),(150,27506087995559712257204246),(155,1085494517279613073),(156,869298643206906003),(157,15100780689),(159,66496713050082214595928203),(162,66498041368780108440174737),(165,104576031409769848825667615),(170,1245208),(175,4888575735318684794046332956573725),(177,92918531571846),(178,95117554827398),(179,99515601338502),(187,13826007071),(190,7932820613957418115208),(198,7674750867052342616200),(201,8302030249097900466290),(202,8302030246898474532978),(213,27808651491859996669722653),(215,864778000343957537),(219,2398346975798534291481),(226,123616834470152191827386402),(230,7932820615056996778008),(233,554663636010172039685301428257),(246,11585073225236054728730),(249,102266662445202),(251,1008893187614244897),(254,240188176272882659873069162527),(255,128150416794022560659816468),(256,968389380619354264),(265,132506251952273),(266,8302003195060381950066),(267,864778000343646241),(270,1008911880251736097),(271,121510330515570),(272,12886147129),(273,1017931727380103282),(277,120410953375858),(278,864778000343892001),(279,1008911880251441185),(290,123158188507169),(291,626470506219332373586554446000),(309,129208120270962),(311,8265123235304366096417),(319,34458075608697675058839570),(341,118211795902578),(343,995415928602190022),(357,1053963273782313099),(362,115),(365,9298240007368015610001),(370,12322906976431257542726),(377,118211661160562),(383,116562259992721),(391,123709286916241),(394,9335133493865563725938),(402,12470512451469814947858),(404,118211795427475),(407,9335020892325443477618),(410,990912325082046578),(416,1013430876665806993),(417,120410953269362),(425,123709756219537),(428,968389382095683719),(436,12765561280206010277919),(439,124806650757288),(441,11806208973589243486237),(444,990912328102027403),(457,139103053766856),(462,12550004767),(468,8117283551094550700171),(476,8154429267762761384050),(479,1139543211641249949),(483,7674534665130150518817),(487,15705358563),(489,123708481208477),(494,37783396411922745173442592),(495,139103321661585),(500,12987016787981637378080),(506,1017928976990093426),(508,120410952876146),(509,1058472919582457970),(511,62871485216827957417484428),(512,7416298266895443984529),(513,10469924892),(514,8670956121169920614514),(523,64986551913254707258335368),(524,1008911880251703329),(525,1012669107979486760398422941730),(531,1139528917520367730),(535,8302003222002040750194),(538,5111711971772808855189187672096916),(542,1139531664151781490),(545,8523382168583935721586),(547,118211795402866),(548,104579868404599722252656671),(549,34155733468823776722993184),(555,57128238951367436309504136),(558,869298093518168209),(559,87),(565,53199119357155449502834823),(572,1020099166546597742856454406176),(588,103916332540050),(590,309519165923789306921090285597),(591,3547451),(596,3383583),(599,1085491220019667089),(602,1572928),(603,1835104),(607,702641815480746012),(610,32644945066126123295170586),(615,7932964729695451136033),(624,3481935),(627,73752592532275843088703636),(646,29319698112917294823981078),(650,4612172457219889520669),(700,8486367051903113371681),(706,80273610948662),(707,837768498281513018),(708,864771402066083904),(709,927821796849270862),(710,981883686357368922),(711,1008886590141939808),(715,1135006073687965820),(717,1425454),(754,15101198369),(755,214),(769,230),(776,12322934001327489499206),(780,10551947470165694996502),(787,56825306493165181198278796),(790,1008911880251637793),(793,118211527385238),(794,102266997989522),(802,29319845686869884500394006),(804,3383643),(814,1687630),(817,1294366),(820,3416411),(823,1139543210634641553),(824,1085494517078286505),(829,1135030266030686301),(836,8265127720761850642528),(838,19647258443765338347929626),(849,132505379938449),(868,1013430326775750810),(878,12987052816778052313120),(879,55616491349509745386070151),(881,14430126215),(897,34155991687204313848217632),(900,14429085767),(905,118211594150041),(906,139103053611165),(913,968361891486449817),(918,869298643206905995),(926,127008022642823),(929,121510733349021),(930,127008022716551),(938,113259361779759),(952,15385147569556775731260),(953,123709890822301),(954,98967590600758),(956,71031845175181499461410955),(961,12952453150),(985,123708950970525),(991,7121294485151041167390),(995,79170139242543),(998,1917034),(999,12987016787981905813536),(1002,7416460396482029322385),(1004,10604142622),(1006,14020088509750865256508),(1009,321263112565330333312722423503567937839244),(1011,118207903088787),(1012,557128634464950065476003823750),(1014,896308694488260742),(1015,1080977166776803382),(1017,123709756276893),(1029,1053944571010342955),(1030,1008905284121591904),(1044,9664618512),(1046,1277980),(1050,66498483964537087903039633),(1051,66196547657538609962229900),(1058,8265069192108837552161),(1059,98967590600759),(1060,106115288629401),(1061,1785946),(1063,2064508),(1065,10551974491763392094230),(1067,1523770),(1070,1966192),(1074,8043649714780571410522),(1076,113259362320415),(1094,1302574),(1101,7859263322892843270280),(1106,64078972100324597892792456),(1110,8634085138376321482785),(1113,11677589535)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2536443,get4 s2536443 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2536443 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x100c3ec810f1051 0x1fa202bc10b00ae 0x97c31a81f302d6 0x26404f834d043e) (w 0xf140ca842f01c6 0x42c04a80570792 0x15c232821480af 0x15e02a810b012a)) (q (w 0x3c604f802702c5 0x105c07884570169 0x77422e8023044e 0xa2205ac10b012a) (w 0x16c03180410c66 0x38404280b3015e 0x3fc00640f184fa 0x9f411280f10102))) (q (q (w 0x94c2cb40ff84aa 0x1c4078410d849e 0x8942cb8071807e 0x2d407f810d04fa) (w 0x163207fc10b012a 0x219413e822500e2 0x20341298070821f 0x43c1c18121044a)) (q (w 0x42c04a805701fe 0x1d2038c37d016a 0x15407fc36f08ca 0x592087c095044a) (w 0x35c087812188d6 0x9f403880b501a6 0x18a087c0950216 0x2bc144835d054a)))) (q (q (q (w 0x51402080850166 0x25413e810f01fa 0x3fa031c37d0216 0x18c057c24f04a6) (w 0x18e05a805500e2 0x1c605a80af00a9 0x42c038884904f9 0x18cc03240af812a)) (q (w 0x3f407b87430166 0xfc090802701ae 0x1c413e8095015e 0x1f5401740af8216) (w 0x1c405780990102 0x189a017c10b012a 0x204006803f0fce 0x1041ff400d8132))) (q (q (w 0xd1406a828905fe 0x3841ad835d0802 0x35417f806480e3 0x2cc1ad80f101e6) (w 0x8940068071010a 0x594424407184fa 0x34038809f004e 0x42c04a827d044a)) (q (w 0x162a006c02f016a 0x166c02883f50032 0x1c1b7846504c2 0x7b405287dc80e3) (w 0x13bc324849f0a2e 0x161c064836f06d2 0x294191835a814b 0x1264086880d00e2))))) (q (q (q (q (w 0x1efc396813910ca 0x8f412a824f04a6 0x154031802f001a 0x3612f80b500ae) (w 0x2e2017c09f0dbd 0x2e2031c0830132 0xbc0318167004e 0x25442382250106)) (q (w 0x75c05a810b00aa 0x226c1ad400d801a 0x44c25b4027914a 0x34416402f80ae) (w 0xe4c06f400d805e 0xd0c1fc82910132 0x34029402f8456 0x27c010400d80aa))) (q (q (w 0x3408c81f68043 0x47a006c26300ae 0x1d14301405788b6 0x1c149818c80c7) (w 0x1e020803f0512 0x42c1e383c90c59 0x1dca01fc063001a 0x106404583c3003e)) (q (w 0x18c006810b007e 0x42c1e48418803f 0x8201fc063001a 0x861e1877301e6) (w 0x2f405b8085000d 0x84316801d009e 0x42c00f803f013e 0x872003c063001a)))) (q (q (q (w 0x3408580070792 0x15e42fa400780c6 0x8608b85bc803f 0xfe0d7813b0115) (w 0x42c31683d30459 0x1c1568063001a 0x106409d81ae809f 0x18c006804f003a)) (q (w 0x18c006803e803b 0x1dcc06a8358807f 0x21407183c50722 0x27c05b8007000a) (w 0x9c00e810b007e 0x14085803f013e 0x11c00f4005803a 0x106404f873d000f))) (q (q (w 0x160318005001a 0x7619880d306e9 0x1400e837901b9 0xee200ec00d043a) (w 0x37408380d70212 0x74006821d000a 0x2042008742803f 0x106400e801f0132)) (q (w 0x76006862d043a 0xcc406981270089 0x87420c80090132 0x46c2fd401f801a) (w 0x35c0848114804f 0x7c01380dd0736 0x7e006821d000a 0x4fc07e80830251)))))) (q (q (q (q (q (w 0x16c15282af0076 0x20dc144802500ba 0x1064085803b0576 0x11ec006862d043a) (w 0x1d0c012817c804f 0x3ec1018434807f 0x204198807f007e 0x14085802701ba)) (q (w 0x34316821d0832 0x34c06e402788f6 0x7400f802701ae 0x76002800d043a) (w 0x741c8810b0789 0x6bc1a9822c803f 0x7600e801f001a 0xe2c0c9830f00ad))) (q (q (w 0x55408583c50792 0x7e1ad809d0d92 0x12fc091871302a9 0x7c06d80cf01b2) (w 0x7e08e8005001a 0x7e00f81090455 0x163c2c4812f0399 0x42c08e8005001a)) (q (w 0xf3a013c01d003e 0x10141ca83990886 0x154232811500ea 0x1c8c0884027804e) (w 0x7c085800d004e 0x17c3444027803a 0x7c01380db019e 0x14006801d023a)))) (q (q (q (w 0x7e0098054803b 0xf12013c0cd0111 0x85a01fc7b30136 0x7c022c00d0212) (w 0x42c01f404781da 0x7c023822d003a 0x95c0054047801a 0x34122404f84b2)) (q (w 0x11e00f804700af 0x179202fc2ab06ad 0x2b402e4071808e 0x42c1e4800680ff) (w 0x1ec41a4007801a 0x204194835b0512 0x4a403040898132 0x7c02380068117))) (q (q (w 0x3dc103808a800f 0x42c1ad80b900f6 0x340408099008e 0xca438a82890082) (w 0x26408584010112 0x1fb40be40418102 0x10431680a706ba 0x7c002800d0216)) (q (w 0x3404c84cf0132 0x42401c4041803e 0xe6003801d0052 0x166a02fc4e700bd) (w 0x101c16d84c503aa 0x2e402f828905c2 0x2c15a820d040e 0x940d388ad009e))))) (q (q (q (q (w 0x17403083fb0046 0x3840608033047a 0x11c08580f903a6 0x211400e826f0042) (w 0x37401d80070052 0x18b410e80050082 0xe4006801f00e2 0x42c03f40078212)) (q (w 0x10406e803b008e 0x874003862d000a 0x8600f800d00e2 0x8c03281850179) (w 0xcc027808a8067 0xec023810b0042 0x18b4002804101ba 0x1c410e80070106))) (q (q (w 0x1f8a010c01f001a 0x9400582890352 0x8402e80610046 0xe40038083010a) (w 0x87431680dd0076 0x14006810b00e2 0x104023801f003a 0x140388418800b)) (q (w 0xfa002c00d003e 0x42c1e480450fe6 0x16002826700ae 0x1e03180130b09) (w 0x1e00380a100f1 0x7cc05184270841 0x5ac0b482d5086e 0xc4400a802b00b2)))) (q (q (q (w 0x361ab830b00de 0x21c16a80310751 0x16c0f081db0016 0x1a8c0668009001a) (w 0xec082809d01a2 0x2ea001c1350006 0xc42e84b70026 0x4d400280d105e2)) (q (w 0x9a42cd826304ce 0x1c082809d0076 0xaac04b80268007 0x6400982d50022) (w 0x41404e81350006 0x9ac03e4003800e 0x19bc2238288800f 0x14ac04681d5026e))) (q (q (w 0xe14077804910a6 0x20b442b85ab0b06 0x40410e84b7096a 0xf742da4009805a) (w 0x1cc25b84b50b6e 0xb4080821d0cf6 0x2c00485a68017 0xb42f382d5018a)) (q (w 0x80421340099166 0x19c412382ab065e 0xefc3ba81d107d6 0xb8c2f38097087a) (w 0x90c01e84b68017 0x3625a85b5109e 0x24080800b10ae 0x914459802d05aa))))))) (q (q (q (q (q (w 0x179a004c84b0202 0xc640af400b81d2 0x12c15a852b105a 0x12d442787cd00ce) (w 0x215c064801b0016 0x2e00482d5005a 0x2c085821301e9 0x2642580090202)) (q (w 0x2e04680370bcd 0x179a004c0090cb9 0x2600480138052 0x2172002c0050bcd) (w 0xacc3bc40158012 0xbcc096800f01ce 0x9ac00b82230646 0x1c2417240198202))) (q (q (w 0x20b400c86050296 0x12b41c2866909c2 0x12dc30c86450956 0x6642b80c90bce) (w 0x13cc172829f07d1 0x52c275864909c2 0x2c401a84e5064a 0x7f41bf804d01d6)) (q (w 0x24c0488605056a 0x1442cd80190016 0x17f42c985b510d2 0x197425b82f708be) (w 0x106c05f400b90ae 0x11d41b1847900ee 0x1434254837f0702 0x6606486190c8a)))) (q (q (q (w 0xfa436e806d04fd 0x12a433484f30296 0x13840ff401d8956 0x1a40e28611047e) (w 0x405f828b00d6 0xd941b1835d0e06 0x1184238846d08ea 0xe041bf8019011a)) (q (w 0xd7a000c2f703fa 0x13cc14586490892 0x7400083e90896 0x16bc15a81fd0702) (w 0x160c00c808d006e 0xbdc00584610b56 0x19742f3845f10ae 0x5416a884b096e))) (q (q (w 0x8841b985648003 0x133442783df0276 0x2e2da84a90196 0x2340a684470681) (w 0x2c04786190a9e 0x3242f385b510d2 0x7618a80428033 0x742db84090a29)) (q (w 0x1184025852b0aae 0x215c15a80490032 0x1f34425865d012e 0x2400a80010036) (w 0x1425a801305aa 0x403a85e68003 0x16d2004c2d504d6 0xbc2a74015805a))))) (q (q (q (q (w 0x90424e81b7109e 0x16fc08085650186 0x662f382f70b6a 0xcd416586e3001d) (w 0x90c3b8400f8456 0xe6c3e7860d09ea 0x179c00c800f06fa 0x178430285f90b7e)) (q (w 0xb5400080150c12 0x4c0048101045e 0x179c23080108013 0xb400885e6801f) (w 0xb540078008802b 0x110a004c4b50002 0xfe200cc38b071a 0x14e40058103011a))) (q (q (w 0x6408a80c10092 0x19742f38857001e 0x12d400082d50012 0x6aa000c0050026) (w 0x43014005870a 0x180c00981768003 0x392005c0530013 0x2c3c1400f8362)) (q (w 0x2a400740098012 0x2e1358017006e 0x3e004800100a5 0x24000888d0cc5) (w 0x4007856a802f 0x3c02a40018012 0x4e00986028033 0x6e00780090b3d)))) (q (q (q (w 0x4c00787ef0155 0x3c2d880170036 0x1a3200dc00f0b52 0x9042d3880b018e) (w 0x70c2ab80110016 0x167402582d50bce 0x400780090b3e 0x16c400d8603002e)) (q (w 0x3c3aa400b801e 0x6400540118026 0x155c00187c68017 0x16bc40582b5000a) (w 0x169c0068007111a 0x168c2d480150bce 0x3c004859f0b3a 0x180c16a80010026))) (q (w 0x5400540038016 0x44446400585aa 0x4c0028097095e 0x15400180010016) (w 0xe1338001801e 0x198c32e839d0001 0x180c2f380290006 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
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
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h59 h91 h95 h97 h108 h114 h124
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2536443 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1316 82),(R (R Z2748 u119 119) u125 125),Z4154⟩,⟨Z486,(R u34 (R Z1729 u2 2) 34),(R (R Z3200 u61 61) u64 64),Z486⟩,⟨Z724,Z2042,Z3803,Z724⟩,⟨(R u82 Z998 82),Z2331,Z3980,(R u82 Z998 82)⟩⟩,⟨⟨Z176,Z1404,(R Z2804 u114 114),Z176⟩,⟨Z551,(R u34 Z1810 34),Z3341,Z551⟩,⟨Z788,Z2063,Z3879,Z788⟩,⟨(R u82 Z1103 82),Z2369,(R Z4036 u91 91),(R u82 Z1103 82)⟩⟩,⟨⟨Z288,Z1503,Z2948,Z288⟩,⟨Z618,Z1893,Z3589,Z618⟩,⟨Z815,(R u34 Z2132 34),Z3921,Z815⟩,⟨Z1190,(R (R (R Z2482 u108 108) u111 111) u128 128),Z4064,Z1190⟩⟩,⟨⟨(R Z403 u71 71),(R u127 (R u95 Z1588 95) 127),(R u63 (R u59 Z3025 59) 63),(R Z403 u71 71)⟩,⟨Z667,Z1955,Z3684,Z667⟩,⟨(R u18 (R Z900 u2 2) 18),Z2229,Z3952,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1227,(R (R Z2642 u119 119) u123 123),(R Z4112 u124 124),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1328 82),Z2755,(R Z4163 u124 124)⟩,⟨(R Z509 u66 66),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z3224 u125 125) u128 128),(R Z509 u66 66)⟩,⟨(R (R Z772 u71 71) u111 111),Z2046,Z3826,(R (R Z772 u71 71) u111 111)⟩,⟨(R u82 Z1009 82),Z2345,Z3988,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z190 u66 66),(R (R Z1442 u91 91) u124 124),(R (R Z2883 u55 55) u64 64),(R Z190 u66 66)⟩,⟨(R Z564 u91 91),(R u98 Z1829 98),Z3460,(R Z564 u91 91)⟩,⟨Z793,Z2094,Z3897,Z793⟩,⟨(R u82 Z1115 82),Z2375,(R Z4041 u91 91),(R u82 Z1115 82)⟩⟩,⟨⟨(R u7 Z309 7),Z1510,(R (R Z2961 u123 123) u125 125),(R u7 Z309 7)⟩,⟨Z634,(R Z1900 u97 97),Z3596,Z634⟩,⟨Z819,(R u98 Z2152 98),Z3929,Z819⟩,⟨Z1200,(R (R (R Z2486 u108 108) u111 111) u128 128),Z4070,Z1200⟩⟩,⟨⟨(R u1 Z408 1),(R u127 (R u95 Z1599 95) 127),(R u63 (R u59 Z3036 59) 63),(R u1 Z408 1)⟩,⟨Z694,(R (R Z2005 u111 111) u119 119),Z3735,Z694⟩,⟨(R u82 Z906 82),(R (R Z2299 u47 47) u61 61),Z3962,(R u82 Z906 82)⟩,⟨Z1231,Z2679,Z4124,Z1231⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u59 Z1345 59),Z2783,(R u7 (R u1 Z99 1) 7)⟩,⟨Z524,Z1780,Z3317,Z524⟩,⟨Z780,Z2053,Z3848,Z780⟩,⟨Z1021,Z2359,Z4006,Z1021⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1470 u31 31) u61 61),Z2901,(R u65 Z227 65)⟩,⟨Z599,(R Z1850 u108 108),Z3467,Z599⟩,⟨Z797,Z2103,Z3908,Z797⟩,⟨Z1129,Z2379,(R Z4046 u91 91),Z1129⟩⟩,⟨⟨(R u7 Z320 7),Z1539,Z2997,(R u7 Z320 7)⟩,⟨Z650,(R u34 Z1918 34),Z3617,Z650⟩,⟨Z823,Z2170,Z3939,Z823⟩,⟨Z1215,(R (R Z2539 u97 97) u114 114),(R Z4077 u124 124),Z1215⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z1629 u31 31) u64 64),(R u59 Z3079 59),(R u65 Z437 65)⟩,⟨Z714,Z2011,Z3756,Z714⟩,⟨Z950,Z2309,Z3969,Z950⟩,⟨Z1280,(R (R Z2699 u114 114) u124 124),(R Z4131 u124 124),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R u59 Z1357 59),Z2794,(R u65 Z129 65)⟩,⟨Z542,Z1792,Z3328,Z542⟩,⟨Z784,Z2057,Z3874,Z784⟩,⟨Z1065,Z2364,(R Z4017 u91 91),Z1065⟩⟩,⟨⟨(R Z244 u71 71),(R u95 Z1485 95),(R (R Z2909 u119 119) u128 128),(R Z244 u71 71)⟩,⟨(R Z614 u108 108),Z1882,Z3536,(R Z614 u108 108)⟩,⟨Z808,(R Z2115 u97 97),(R Z3916 u124 124),Z808⟩,⟨(R u95 Z1160 95),(R (R Z2458 u47 47) u64 64),Z4050,(R u95 Z1160 95)⟩⟩,⟨⟨Z398,Z1546,(R (R Z3017 u114 114) u124 124),Z398⟩,⟨Z657,(R u98 Z1942 98),Z3639,Z657⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2218 u108 108) u111 111),Z3945,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1223,Z2594,Z4104,Z1223⟩⟩,⟨⟨(R u65 Z449 65),(R u95 Z1637 95),Z3091,(R u65 Z449 65)⟩,⟨Z719,Z2020,Z3763,Z719⟩,⟨(R Z969 u91 91),(R (R Z2326 u111 111) u125 125),Z3975,(R Z969 u91 91)⟩,⟨(R u18 Z1297 18),(R (R Z2724 u55 55) u61 61),(R Z4139 u124 124),(R u18 Z1297 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1319 82),(R (R Z2750 u119 119) u125 125),(R Z4156 u124 124)⟩,⟨Z497,(R u98 Z1735 98),(R (R Z3201 u61 61) u64 64),Z497⟩,⟨(R (R Z747 u31 31) u47 47),Z2043,Z3806,(R (R Z747 u31 31) u47 47)⟩,⟨(R u82 Z1000 82),Z2332,(R Z3983 u91 91),(R u82 Z1000 82)⟩⟩,⟨⟨Z184,Z1413,(R Z2805 u114 114),Z184⟩,⟨Z556,(R u34 Z1813 34),Z3424,Z556⟩,⟨Z789,Z2064,Z3881,Z789⟩,⟨(R u82 Z1107 82),Z2370,(R Z4038 u91 91),(R u82 Z1107 82)⟩⟩,⟨⟨(R Z296 u66 66),Z1504,Z2958,(R Z296 u66 66)⟩,⟨Z621,Z1894,Z3591,Z621⟩,⟨Z816,(R u34 Z2137 34),(R Z3923 u91 91),Z816⟩,⟨Z1191,(R (R Z2483 u108 108) u111 111),Z4065,Z1191⟩⟩,⟨⟨(R Z404 u71 71),(R u127 (R u95 Z1589 95) 127),(R u63 (R u59 Z3029 59) 63),(R Z404 u71 71)⟩,⟨Z668,Z1958,Z3697,Z668⟩,⟨(R u82 Z901 82),Z2240,Z3956,(R u82 Z901 82)⟩,⟨Z1228,(R (R Z2645 u119 119) u123 123),Z4113,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1331 82),Z2776,(R Z4165 u124 124)⟩,⟨(R Z510 u66 66),Z1746,(R (R Z3225 u125 125) u128 128),(R Z510 u66 66)⟩,⟨Z777,Z2047,Z3829,Z777⟩,⟨(R u82 Z1010 82),Z2356,Z3994,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1447,(R (R Z2884 u55 55) u64 64),(R Z191 u66 66)⟩,⟨Z592,(R u98 Z1837 98),Z3462,Z592⟩,⟨Z794,Z2096,(R Z3901 u91 91),Z794⟩,⟨(R u82 Z1119 82),Z2376,(R Z4042 u91 91),(R u82 Z1119 82)⟩⟩,⟨⟨(R u7 Z310 7),Z1516,(R (R Z2964 u123 123) u125 125),(R u7 Z310 7)⟩,⟨Z645,(R Z1901 u97 97),Z3613,Z645⟩,⟨Z820,(R u98 Z2160 98),Z3930,Z820⟩,⟨Z1210,Z2488,Z4071,Z1210⟩⟩,⟨⟨(R u1 Z420 1),(R u95 (R Z1600 u91 91) 95),(R u63 (R u59 Z3037 59) 63),(R u1 Z420 1)⟩,⟨Z695,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3738,Z695⟩,⟨(R u82 Z907 82),(R (R Z2300 u47 47) u61 61),(R Z3964 u91 91),(R u82 Z907 82)⟩,⟨Z1235,Z2680,Z4127,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u59 Z1350 59),Z2787,(R u65 Z117 65)⟩,⟨Z529,Z1781,Z3318,Z529⟩,⟨Z781,Z2054,Z3866,Z781⟩,⟨Z1023,Z2361,(R Z4013 u124 124),Z1023⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1471 u31 31) u61 61),Z2904,(R u65 Z237 65)⟩,⟨Z605,Z1852,Z3488,Z605⟩,⟨Z804,Z2106,Z3909,Z804⟩,⟨(R (R Z1151 u31 31) u55 55),Z2380,(R Z4047 u91 91),(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z353,Z1540,Z2998,Z353⟩,⟨Z651,(R u98 Z1932 98),Z3618,Z651⟩,⟨Z827,(R u59 Z2173 59),Z3940,Z827⟩,⟨Z1217,(R u34 (R u18 Z2557 18) 34),Z4078,Z1217⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z1630 u31 31) u64 64),(R u59 Z3080 59),(R u65 Z443 65)⟩,⟨Z715,Z2013,Z3758,Z715⟩,⟨Z962,(R (R Z2323 u111 111) u125 125),Z3970,Z962⟩,⟨(R Z1282 u91 91),Z2700,Z4132,(R Z1282 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1394,(R Z2800 u114 114),(R u65 Z130 65)⟩,⟨Z543,(R Z1794 u97 97),Z3335,Z543⟩,⟨Z785,Z2058,Z3875,Z785⟩,⟨Z1069,Z2365,(R Z4032 u124 124),Z1069⟩⟩,⟨⟨Z275,(R Z1498 u125 125),(R (R Z2910 u119 119) u128 128),Z275⟩,⟨(R Z615 u108 108),Z1887,Z3538,(R Z615 u108 108)⟩,⟨Z810,(R Z2116 u97 97),Z3917,Z810⟩,⟨(R u95 Z1166 95),(R (R Z2459 u47 47) u64 64),Z4055,(R u95 Z1166 95)⟩⟩,⟨⟨(R Z400 u71 71),Z1547,(R u63 (R u59 Z3019 59) 63),(R Z400 u71 71)⟩,⟨Z659,(R u98 Z1943 98),Z3641,Z659⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3946,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1224,Z2623,Z4105,Z1224⟩⟩,⟨⟨(R u65 Z450 65),(R u95 Z1640 95),Z3177,(R u65 Z450 65)⟩,⟨Z720,Z2039,Z3764,Z720⟩,⟨(R u18 Z981 18),(R (R Z2328 u111 111) u125 125),Z3976,(R u18 Z981 18)⟩,⟨(R u18 Z1302 18),(R (R Z2726 u55 55) u61 61),Z4140,(R u18 Z1302 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1323 82),(R (R Z2752 u119 119) u125 125),(R Z4160 u124 124)⟩,⟨Z498,(R u98 Z1736 98),Z3220,Z498⟩,⟨(R u95 Z756 95),Z2044,Z3809,(R u95 Z756 95)⟩,⟨(R u82 Z1007 82),Z2333,(R Z3984 u91 91),(R u82 Z1007 82)⟩⟩,⟨⟨Z185,Z1432,Z2859,Z185⟩,⟨(R Z559 u91 91),(R u98 Z1826 98),Z3452,(R Z559 u91 91)⟩,⟨Z790,Z2088,Z3895,Z790⟩,⟨(R u82 Z1109 82),Z2371,(R Z4039 u91 91),(R u82 Z1109 82)⟩⟩,⟨⟨(R Z299 u66 66),Z1507,(R (R Z2959 u123 123) u125 125),(R Z299 u66 66)⟩,⟨Z622,Z1898,Z3594,Z622⟩,⟨Z817,(R u98 Z2148 98),Z3925,Z817⟩,⟨Z1197,(R (R (R Z2484 u108 108) u111 111) u128 128),Z4067,Z1197⟩⟩,⟨⟨Z405,(R u127 (R u95 Z1594 95) 127),(R u63 (R u59 Z3031 59) 63),Z405⟩,⟨Z669,(R (R Z1979 u47 47) u55 55),Z3706,Z669⟩,⟨(R u82 Z902 82),Z2242,(R Z3959 u124 124),(R u82 Z902 82)⟩,⟨Z1229,(R (R Z2646 u119 119) u123 123),Z4118,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1332 82),Z2781,(R Z4167 u124 124)⟩,⟨Z512,Z1777,(R (R Z3226 u125 125) u128 128),Z512⟩,⟨Z778,Z2051,Z3830,Z778⟩,⟨(R u82 Z1011 82),Z2357,Z3998,(R u82 Z1011 82)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z1455,Z2897,(R u7 (R u1 Z195 1) 7)⟩,⟨Z593,(R u98 Z1838 98),Z3464,Z593⟩,⟨Z795,Z2100,Z3903,Z795⟩,⟨(R u82 Z1120 82),Z2377,(R Z4044 u91 91),(R u82 Z1120 82)⟩⟩,⟨⟨(R u7 Z315 7),Z1536,Z2965,(R u7 Z315 7)⟩,⟨Z646,(R Z1903 u97 97),Z3614,Z646⟩,⟨Z821,(R u98 Z2161 98),Z3931,Z821⟩,⟨Z1212,Z2525,Z4073,Z1212⟩⟩,⟨⟨(R u1 Z421 1),Z1606,(R u59 Z3074 59),(R u1 Z421 1)⟩,⟨Z702,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3739,Z702⟩,⟨(R u82 Z910 82),(R (R Z2302 u47 47) u61 61),Z3965,(R u82 Z910 82)⟩,⟨Z1248,Z2692,Z4128,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u59 Z1351 59),Z2788,(R u65 Z118 65)⟩,⟨Z536,Z1789,Z3319,Z536⟩,⟨Z782,Z2055,Z3868,Z782⟩,⟨Z1032,Z2362,(R Z4014 u124 124),Z1032⟩⟩,⟨⟨(R u65 Z238 65),(R u95 Z1474 95),(R (R Z2906 u119 119) u128 128),(R u65 Z238 65)⟩,⟨Z612,Z1866,Z3495,Z612⟩,⟨Z805,Z2109,Z3912,Z805⟩,⟨Z1156,Z2435,(R (R Z4048 u91 91) u124 124),Z1156⟩⟩,⟨⟨Z391,Z1542,Z3010,Z391⟩,⟨Z652,(R u98 Z1936 98),Z3619,Z652⟩,⟨(R u18 (R u1 Z838 1) 18),Z2211,Z3942,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1218,(R u34 (R u18 Z2560 18) 34),Z4093,Z1218⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z1631 u31 31) u64 64),(R u59 Z3081 59),(R u65 Z446 65)⟩,⟨Z716,Z2016,Z3759,Z716⟩,⟨(R Z964 u91 91),(R Z2324 u111 111),Z3971,(R Z964 u91 91)⟩,⟨(R Z1287 u91 91),Z2710,Z4135,(R Z1287 u91 91)⟩⟩⟩,⟨⟨⟨Z172,Z1400,(R Z2801 u114 114),Z172⟩,⟨Z545,(R Z1795 u97 97),Z3337,Z545⟩,⟨Z786,Z2059,Z3877,Z786⟩,⟨Z1070,Z2367,(R Z4034 u91 91),Z1070⟩⟩,⟨⟨Z281,Z1500,Z2912,Z281⟩,⟨(R Z616 u108 108),Z1888,Z3553,(R Z616 u108 108)⟩,⟨Z812,(R u34 Z2119 34),Z3918,Z812⟩,⟨(R (R Z1178 u71 71) u119 119),(R (R Z2460 u47 47) u64 64),Z4056,(R (R Z1178 u71 71) u119 119)⟩⟩,⟨⟨(R Z401 u71 71),Z1548,(R u63 (R u59 Z3023 59) 63),(R Z401 u71 71)⟩,⟨Z664,(R u98 Z1948 98),Z3680,Z664⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3949,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1225,Z2630,Z4108,Z1225⟩⟩,⟨⟨(R u65 Z452 65),(R Z1658 u128 128),(R (R Z3198 u61 61) u64 64),(R u65 Z452 65)⟩,⟨Z721,Z2040,Z3800,Z721⟩,⟨(R u18 Z983 18),Z2329,Z3978,(R u18 Z983 18)⟩,⟨(R u18 Z1306 18),Z2736,(R Z4149 u124 124),(R u18 Z1306 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1325 82),Z2753,Z4161⟩,⟨Z504,(R u98 Z1739 98),Z3222,Z504⟩,⟨(R u95 Z762 95),Z2045,Z3816,(R u95 Z762 95)⟩,⟨(R u82 Z1008 82),Z2339,Z3986,(R u82 Z1008 82)⟩⟩,⟨⟨Z187,Z1437,(R (R Z2880 u55 55) u64 64),Z187⟩,⟨(R Z562 u91 91),(R u98 Z1828 98),Z3456,(R Z562 u91 91)⟩,⟨Z791,Z2093,Z3896,Z791⟩,⟨(R u82 Z1113 82),Z2374,(R Z4040 u91 91),(R u82 Z1113 82)⟩⟩,⟨⟨(R u7 Z308 7),Z1509,(R (R Z2960 u123 123) u125 125),(R u7 Z308 7)⟩,⟨Z628,(R Z1899 u97 97),Z3595,Z628⟩,⟨Z818,(R u98 Z2151 98),Z3928,Z818⟩,⟨Z1199,(R (R Z2485 u111 111) u128 128),Z4069,Z1199⟩⟩,⟨⟨Z406,(R u127 (R u95 Z1595 95) 127),(R u63 (R u59 Z3035 59) 63),Z406⟩,⟨Z670,Z1985,Z3733,Z670⟩,⟨(R u82 Z903 82),(R (R Z2297 u47 47) u61 61),Z3960,(R u82 Z903 82)⟩,⟨Z1230,Z2671,(R Z4122 u124 124),Z1230⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z1337,Z2782,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨Z518,Z1778,(R (R Z3227 u125 125) u128 128),Z518⟩,⟨Z779,Z2052,Z3831,Z779⟩,⟨(R u82 Z1012 82),Z2358,Z4000,(R u82 Z1012 82)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1469 u31 31) u61 61),Z2898,(R u65 Z225 65)⟩,⟨Z594,(R u98 Z1841 98),Z3465,Z594⟩,⟨Z796,Z2102,Z3906,Z796⟩,⟨(R u82 Z1121 82),Z2378,(R Z4045 u91 91),(R u82 Z1121 82)⟩⟩,⟨⟨(R u7 Z318 7),Z1538,Z2989,(R u7 Z318 7)⟩,⟨Z648,(R u34 Z1917 34),Z3615,Z648⟩,⟨Z822,(R Z2166 u108 108),(R Z3938 u124 124),Z822⟩,⟨Z1213,(R (R Z2537 u97 97) u114 114),Z4074,Z1213⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1628 u31 31) u64 64),(R u59 Z3075 59),(R u1 Z426 1)⟩,⟨Z703,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3741,Z703⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z2307,Z3966,(R (R u82 (R Z916 u66 66) 82) u114 114)⟩,⟨Z1259,(R (R Z2697 u114 114) u124 124),Z4129,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u59 Z1356 59),Z2793,(R u65 Z128 65)⟩,⟨Z539,Z1791,Z3327,Z539⟩,⟨Z783,Z2056,Z3873,Z783⟩,⟨Z1038,Z2363,Z4016,Z1038⟩⟩,⟨⟨(R u65 Z239 65),(R u95 Z1484 95),(R (R Z2907 u119 119) u128 128),(R u65 Z239 65)⟩,⟨(R Z613 u108 108),Z1881,Z3496,(R Z613 u108 108)⟩,⟨Z807,(R Z2112 u97 97),Z3913,Z807⟩,⟨(R u95 Z1157 95),(R (R Z2456 u47 47) u64 64),(R Z4049 u91 91),(R u95 Z1157 95)⟩⟩,⟨⟨Z395,Z1545,(R (R Z3012 u114 114) u124 124),Z395⟩,⟨Z653,(R u98 Z1937 98),Z3632,Z653⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R (R Z2217 u108 108) u111 111) u123 123),(R Z3944 u91 91),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1222,(R u34 (R u18 Z2561 18) 34),(R Z4099 u124 124),Z1222⟩⟩,⟨⟨(R u65 Z447 65),(R u95 Z1635 95),Z3085,(R u65 Z447 65)⟩,⟨Z718,Z2019,Z3762,Z718⟩,⟨(R Z967 u91 91),(R (R Z2325 u111 111) u125 125),Z3972,(R Z967 u91 91)⟩,⟨(R u18 Z1290 18),(R (R Z2721 u55 55) u61 61),Z4136,(R u18 Z1290 18)⟩⟩⟩,⟨⟨⟨Z174,Z1401,(R Z2802 u114 114),Z174⟩,⟨Z547,(R u34 Z1801 34),Z3339,Z547⟩,⟨Z787,Z2060,Z3878,Z787⟩,⟨(R u18 Z1088 18),Z2368,(R Z4035 u91 91),(R u18 Z1088 18)⟩⟩,⟨⟨Z287,Z1501,Z2946,Z287⟩,⟨(R Z617 u108 108),Z1892,Z3568,(R Z617 u108 108)⟩,⟨Z814,(R u34 Z2131 34),Z3919,Z814⟩,⟨Z1182,Z2476,(R Z4063 u124 124),Z1182⟩⟩,⟨⟨(R Z402 u71 71),(R u127 (R u95 Z1583 95) 127),(R u63 (R u59 Z3024 59) 63),(R Z402 u71 71)⟩,⟨Z665,(R u98 Z1949 98),Z3682,Z665⟩,⟨(R u18 Z894 18),(R (R Z2222 u111 111) u123 123),Z3951,(R u18 Z894 18)⟩,⟨Z1226,(R (R Z2641 u119 119) u123 123),Z4109,Z1226⟩⟩,⟨⟨Z455,(R u34 (R u1 Z1668 1) 34),(R (R Z3199 u61 61) u64 64),Z455⟩,⟨Z723,Z2041,Z3801,Z723⟩,⟨(R u82 Z997 82),Z2330,(R Z3979 u124 124),(R u82 Z997 82)⟩,⟨Z1311,(R (R Z2747 u119 119) u125 125),Z4153,Z1311⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
