import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2568064 : Store4 := (node (node (node (node (node (lf 1161964990027153414) (lf 11879702701) (lf 53332287348821) (lf 3539291)) (node (lf 47830836371475) (lf 94298575369917379513745432) (lf 1908965) (lf 15369109520)) (node (lf 8117414155484147122316) (lf 126457663258823) (lf 1908913) (lf 15435874339)) (node (lf 126456052433063) (lf 53331750412305) (lf 3408159) (lf 15704342595))) (node (node (lf 1663117) (lf 133603213615283) (lf 1794139) (lf 3228009)) (node (lf 48932092846101) (lf 103366643761306) (lf 127558852821158) (lf 10201333784)) (node (lf 53328528793629) (lf 14564270217) (lf 2007157) (lf 128654538260526)) (node (lf 10994736874783114616866) (lf 63227757748243) (lf 3211569) (lf 14362124374))) (node (node (lf 5301985311) (lf 16443154611) (lf 53332555816989) (lf 3506547)) (node (lf 32437673631771) (lf 103916332548268) (lf 59930564976683) (lf 10469769244)) (node (lf 88521357631633) (lf 1053962173398221003) (lf 68727329235005) (lf 12214796342)) (node (lf 7315267629) (lf 7852433491) (lf 3506491) (lf 1876064))) (node (node (lf 5570256915) (lf 101167352135830) (lf 1585320401323098144) (lf 3441021)) (node (lf 120409073901723) (lf 1745097) (lf 15906726093) (lf 10603986974)) (node (lf 1482925) (lf 8707854109071898132620) (lf 3514795) (lf 13825065024)) (node (lf 385067) (lf 1761367) (lf 3342663) (lf 128658296356966)))) (node (node (node (lf 319495) (lf 11879686289) (lf 53332287348761) (lf 3408225)) (node (lf 47832447049751) (lf 1531963) (lf 7047274595) (lf 9664659472)) (node (lf 1288047087694594070) (lf 7047028807) (lf 1990771) (lf 1015843)) (node (lf 7046832169) (lf 114912858316945) (lf 3178789) (lf 117661569302606))) (node (node (lf 111062084173964) (lf 133053390684339) (lf 1558295504352788506) (lf 3244397)) (node (lf 84122774184073) (lf 35738222026797) (lf 1908841) (lf 133051108442136)) (node (lf 53328528793617) (lf 58829979639883) (lf 68727597867093) (lf 102266795671606)) (node (lf 12550774955) (lf 102158438020455122562727954) (lf 3309875) (lf 133055269191766))) (node (node (lf 936836693155217544) (lf 16443220149) (lf 68725987057749) (lf 3252619)) (node (lf 50029859659795) (lf 1441187618913452080) (lf 130307900137643) (lf 133051376877596)) (node (lf 88521290481808) (lf 7315497035) (lf 1711436585126035516) (lf 113262180548666)) (node (lf 12684992683) (lf 7852499029) (lf 3408193) (lf 983136))) (node (node (lf 10182981059645553156114) (lf 35737953558581) (lf 106993846205060452603936802) (lf 83572547584016)) (node (lf 33537319477275) (lf 1876181) (lf 876623) (lf 128653464518686)) (node (lf 1368103) (lf 663631) (lf 3277077) (lf 827456)) (node (lf 96768768688294) (lf 12617969311018801217558) (lf 3277139) (lf 133056611369066)))) (node (node (node (lf 22541666230281) (lf 63225878454323) (lf 66526963769417) (lf 3539297)) (node (lf 118209782161559) (lf 1414163272303001642) (lf 6913024071) (lf 95667712540696)) (node (lf 87971601793174) (lf 7047159881) (lf 1666395641519685682) (lf 11677491246)) (node (lf 11342766217) (lf 14027432081) (lf 3309861) (lf 15369617486))) (node (node (lf 112710479126669) (lf 7852171315) (lf 990912328639266970) (lf 3211631)) (node (lf 119309428007049) (lf 68723570860077) (lf 15638257865) (lf 95667980976156)) (node (lf 35736342732817) (lf 13893214411) (lf 134706483601589) (lf 117659958689846)) (node (lf 129205167055019) (lf 133605361377491) (lf 3424567) (lf 14630559834))) (node (node (lf 1543675923) (lf 1396146674501828630) (lf 121510733455517) (lf 3449251)) (node (lf 10671595675) (lf 581699) (lf 1062978719843958954) (lf 95668115193886)) (node (lf 417827) (lf 7315628109) (lf 3195139) (lf 12483076154)) (node (lf 15906349229) (lf 14832804051) (lf 3547567) (lf 15704342629))) (node (node (lf 116560313417877) (lf 66524816023607) (lf 128658297356515) (lf 100065222246416)) (node (lf 121506840682651) (lf 56630687899719) (lf 647215) (lf 11677319203)) (node (lf 88859811084653856798556166) (lf 114912858300615) (lf 3490073) (lf 16241279040)) (node (lf 1450033) (lf 119311441748167) (lf 3408215) (lf 16241361010)))) (node (node (node (lf 109962438246537) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3342691)) (node (lf 117659959279767) (lf 102816351084699) (lf 128108608643271) (lf 10201096216)) (node (lf 1318945) (lf 15638012103) (lf 134156727894226) (lf 11677728814)) (node (lf 15637881001) (lf 63227757764691) (lf 3309863) (lf 13825409102))) (node (node (lf 5301854225) (lf 7852171285) (lf 1810525) (lf 3342703)) (node (lf 7969822186296669536392) (lf 68723839311901) (lf 7315742819) (lf 10469531676)) (node (lf 53328528744465) (lf 129207314800843) (lf 1693419988130267224) (lf 15369420854)) (node (lf 3288703019) (lf 133055538446547) (lf 3277113) (lf 133055537627226))) (node (node (lf 1812127763) (lf 101717107957911) (lf 121510666272924) (lf 3219847)) (node (lf 14698127515) (lf 630857) (lf 68726792478797) (lf 10603749406)) (node (lf 10773348927599370633250) (lf 15906480331) (lf 3293443) (lf 133053390143546)) (node (lf 3288719399) (lf 16443449557) (lf 3260741) (lf 983141))) (node (node (lf 47830836387863) (lf 66524816023605) (lf 860261) (lf 113259361976336)) (node (lf 6936696433977169445004) (lf 127007486189767) (lf 1941713) (lf 13825064995)) (node (lf 127005875364007) (lf 13893189830) (lf 3391773) (lf 14362001475)) (node (lf 35737416605713) (lf 118761685926038) (lf 3359067) (lf 35737416605713))))) (node (node (node (node (lf 73735) (lf 97318524493969) (lf 66526426882133) (lf 3244381)) (node (lf 47832446984211) (lf 94300641405253634983526424) (lf 1941733) (lf 126453501706256)) (node (lf 8117414157133615890572) (lf 126458200129735) (lf 15638077617) (lf 15704342563)) (node (lf 1384489) (lf 53331750395921) (lf 3440927) (lf 16241279043))) (node (node (lf 1400987) (lf 133603213631667) (lf 1558296054712647754) (lf 3309929)) (node (lf 84628054252200188107210772) (lf 102816283967642) (lf 1044962122311188646) (lf 15369175064)) (node (lf 35736342749209) (lf 15638012041) (lf 68727597867123) (lf 133052584837166)) (node (lf 102816082665643) (lf 63228026183699) (lf 3162419) (lf 15369683030))) (node (node (lf 1187857) (lf 12685090997) (lf 68725718605909) (lf 3539315)) (node (lf 50029859676187) (lf 103915929829532) (lf 7181459531) (lf 15369207836)) (node (lf 88521357598865) (lf 1679437) (lf 1711436585663037532) (lf 12214829110)) (node (lf 7315365933) (lf 6241853525) (lf 3522875) (lf 15435874400))) (node (node (lf 5570453523) (lf 101167352037526) (lf 1585320401323032608) (lf 3506557)) (node (lf 14698373275) (lf 1876169) (lf 15906726061) (lf 10604027934)) (node (lf 1876141) (lf 1695823) (lf 3547567) (lf 14362001472)) (node (lf 385063) (lf 48934106587159) (lf 3162443) (lf 133056342933606)))) (node (node (node (lf 2617434119) (lf 11879653521) (lf 66526426882121) (lf 3440993)) (node (lf 47832446984199) (lf 33539064487963) (lf 57731273482279) (lf 9664692240)) (node (lf 88521357615255) (lf 5973352521) (lf 64329148424243) (lf 100067235512366)) (node (lf 7046897705) (lf 14027448521) (lf 3195173) (lf 119860592590926))) (node (node (lf 10537279629) (lf 1482805) (lf 121510733439179) (lf 3309933)) (node (lf 119307817394327) (lf 35738222026781) (lf 66527500755017) (lf 10201530392)) (node (lf 53330676293663) (lf 12175328513094859710530) (lf 68727597867061) (lf 12214337590)) (node (lf 129205167038635) (lf 120410953392339) (lf 3326259) (lf 14362280022))) (node (node (lf 936845489248239752) (lf 1499191) (lf 68725987057741) (lf 3375481)) (node (lf 50031738740763) (lf 1441187618913452064) (lf 129207851638955) (lf 10469965852)) (node (lf 88521156264080) (lf 6241787981) (lf 14020088509751603462204) (lf 117660227125306)) (node (lf 15906218155) (lf 6241820693) (lf 3440961) (lf 1015904))) (node (node (lf 99516339658901) (lf 66524279136309) (lf 106994141352965631956762658) (lf 85771570872336)) (node (lf 51131384569877) (lf 125358554317000) (lf 876591) (lf 133051511095326)) (node (lf 30239724216359) (lf 5302214727) (lf 3326229) (lf 1876032)) (node (lf 11812593834) (lf 1540279456911474710) (lf 3293523) (lf 15704457322)))) (node (node (node (lf 92919001391241) (lf 63225878470707) (lf 66526963769369) (lf 3162467)) (node (lf 118209782210711) (lf 1414163272303001626) (lf 6913024039) (lf 100065759117336)) (node (lf 10738720922) (lf 7047028745) (lf 1666395090623021106) (lf 113261375242286)) (node (lf 15637749927) (lf 14027399313) (lf 3326245) (lf 126457662455886))) (node (node (lf 918828892453732493) (lf 4094107701) (lf 120960977617050) (lf 3244399)) (node (lf 6789122479188201341064) (lf 68723570860061) (lf 15638257833) (lf 100066027552796)) (node (lf 53328528777233) (lf 129207314784459) (lf 134705476960436) (lf 119858981978166)) (node (lf 15772016811) (lf 119861130461395) (lf 3506487) (lf 15369715802))) (node (node (lf 1812111379) (lf 1396146674501730326) (lf 121510733389981) (lf 3506553)) (node (lf 102815008792731) (lf 614467) (lf 129758144315562) (lf 100066161770526)) (node (lf 811043) (lf 7315496973) (lf 3227907) (lf 15369453626)) (node (lf 1433647) (lf 16443416787) (lf 3178821) (lf 15705350250))) (node (node (lf 1237015) (lf 66524279136297) (lf 133056343867619) (lf 102264245534736)) (node (lf 103914654638221) (lf 56630687948871) (lf 1648375744579616814) (lf 12214255651)) (node (lf 100617059377319) (lf 114363102478534) (lf 3522841) (lf 983104)) (node (lf 35737416622125) (lf 119311441748119) (lf 3424599) (lf 1015928)))) (node (node (node (lf 109962438312073) (lf 92487031319405306755432466) (lf 119311374647496) (lf 3359079)) (node (lf 1253401) (lf 846779546229620890) (lf 128108608413863) (lf 113259898847256)) (node (lf 18144022470681) (lf 14564335817) (lf 134156727894194) (lf 11677769774)) (node (lf 1400875) (lf 63228026200147) (lf 3244331) (lf 13825441870))) (node (node (lf 5301985297) (lf 12416622771) (lf 53332555817045) (lf 3359091)) (node (lf 7969822190145161576584) (lf 68723570745373) (lf 7315742795) (lf 113260167282716)) (node (lf 53330676293657) (lf 14698537163) (lf 1693419988130267192) (lf 126456051843126)) (node (lf 4094009387) (lf 1744981) (lf 3359035) (lf 14630715482))) (node (node (lf 3422740499) (lf 100617327796375) (lf 121510263619740) (lf 3375485)) (node (lf 120409073885339) (lf 696397) (lf 68726792478765) (lf 113260301500446)) (node (lf 1417385) (lf 14832771277) (lf 3326211) (lf 12483231802)) (node (lf 3288719399) (lf 16443482325) (lf 3293509) (lf 1876088))) (node (node (lf 30238247673863) (lf 35737953443865) (lf 893029) (lf 117657408552976)) (node (lf 8117288054694580748428) (lf 127008023060679) (lf 1941681) (lf 14362001443)) (node (lf 100067236446375) (lf 1712209) (lf 3490077) (lf 14630469699)) (node (lf 35737416572945) (lf 118761685827734) (lf 3391835) (lf 35737416572945))))) (node (node (node (node (lf 2617319431) (lf 11879702697) (lf 53332287348809) (lf 3318163)) (node (lf 30238650327047) (lf 101717107974297) (lf 2007269) (lf 128652524994576)) (node (lf 1302559) (lf 1646665) (lf 1712305) (lf 16241279011)) (node (lf 3288670247) (lf 53331750363153) (lf 3490079) (lf 983107))) (node (node (lf 1663131) (lf 102266796671155) (lf 1558296054712647706) (lf 3342697)) (node (lf 84628054252200188107210760) (lf 1548349) (lf 127558852591782) (lf 126454038577176)) (node (lf 53328528793625) (lf 8560262142083443769480) (lf 66528306159701) (lf 11677925422)) (node (lf 11745468587) (lf 102157552558725185994768402) (lf 3195187) (lf 126458199326806))) (node (node (lf 114910844690577) (lf 16443187381) (lf 68725718605901) (lf 3309941)) (node (lf 50031738724379) (lf 35738222010417) (lf 7181459499) (lf 126454307012636)) (node (lf 88521223381137) (lf 5436448843) (lf 1711436585663037500) (lf 12482773050)) (node (lf 7315234829) (lf 7852466261) (lf 3350935) (lf 15704342624))) (node (node (lf 1220629) (lf 100617260679318) (lf 1585320401054597152) (lf 3539325)) (node (lf 981886983952629915) (lf 1745101) (lf 1067481769849749676) (lf 15369224222)) (node (lf 1876149) (lf 5436465227) (lf 3383707) (lf 14630469696)) (node (lf 96768768688294) (lf 48934106488855) (lf 3342667) (lf 15436021862)))) (node (node (node (lf 4764917767) (lf 1466419) (lf 66526426882073) (lf 3490145)) (node (lf 100615985504407) (lf 33539064422427) (lf 7047274567) (lf 85772107743256)) (node (lf 87971601793174) (lf 7047094345) (lf 1666395641519816786) (lf 102266258800686)) (node (lf 11879653543) (lf 114912858284177) (lf 3227941) (lf 13825212494))) (node (node (lf 13758603405) (lf 3825639475) (lf 121510733439131) (lf 3342701)) (node (lf 119307280507017) (lf 68723839311931) (lf 66527500754985) (lf 10201563160)) (node (lf 35736342732825) (lf 120410416455883) (lf 112434528969722038816768052) (lf 12214362166)) (node (lf 15772000427) (lf 133605092925651) (lf 3359031) (lf 14362312790))) (node (node (lf 936845490254913676) (lf 31339772796951) (lf 68725987057693) (lf 3408249)) (node (lf 50031738707987) (lf 1441187618913386528) (lf 129758144512202) (lf 10469998620)) (node (lf 319523) (lf 7315529805) (lf 3162371) (lf 119859250413626)) (node (lf 12685025453) (lf 7852433429) (lf 3506497) (lf 15435874405))) (node (node (lf 117108525703317) (lf 35737953558569) (lf 106994141370980030466244642) (lf 86871082516496)) (node (lf 85837127663781805736280084) (lf 1630279) (lf 843855) (lf 10604183582)) (node (lf 56628540153895) (lf 647243) (lf 3375385) (lf 15435874368)) (node (lf 11812593830) (lf 1540279456911376406) (lf 3342675) (lf 15704490090)))) (node (node (node (lf 110511187435657) (lf 63225610002451) (lf 66526426767385) (lf 3228003)) (node (lf 117658348617879) (lf 1414163272302936090) (lf 6912794663) (lf 102264782405656)) (node (lf 10738720918) (lf 14027399367) (lf 134706483716275) (lf 117659421818926)) (node (lf 12416589993) (lf 941365585509941392) (lf 3162407) (lf 128656685744206))) (node (node (lf 2080514055) (lf 3825639445) (lf 120960977551514) (lf 3285391)) (node (lf 7969714099905612644488) (lf 68723839311925) (lf 1049465172316979368) (lf 102265050841116)) (node (lf 53330676293661) (lf 14698520779) (lf 66528306077785) (lf 12214599734)) (node (lf 15772115115) (lf 133055269994707) (lf 3522871) (lf 126458467762266))) (node (node (lf 3422724115) (lf 1396146124410372118) (lf 121510666338508) (lf 3539321)) (node (lf 120407194837147) (lf 680003) (lf 129207784521898) (lf 102265185058846)) (node (lf 368681) (lf 14027432139) (lf 3260675) (lf 126456320278586)) (node (lf 26941189349415) (lf 14295916693) (lf 3195205) (lf 16241279077))) (node (node (lf 17044108140563) (lf 66524279136281) (lf 133056612303075) (lf 9664200720)) (node (lf 121506840682637) (lf 98531217785703672605851654) (lf 1941737) (lf 12482723875)) (node (lf 127005338443943) (lf 13960339658) (lf 3244315) (lf 1015872)) (node (lf 35737416622121) (lf 118211661586583) (lf 3490135) (lf 35737416622121)))) (node (node (node (lf 1269901) (lf 102816619602099) (lf 119311374549144) (lf 3178857)) (node (lf 31338296188951) (lf 103366643826858) (lf 127008828350631) (lf 117657945423896)) (node (lf 18144022470673) (lf 15638077641) (lf 134156727763122) (lf 15369355310)) (node (lf 32438747504683) (lf 63228026216531) (lf 3309867) (lf 119861129461846))) (node (node (lf 3154370567) (lf 12685058227) (lf 53332555817037) (lf 3391859)) (node (lf 7969822190145161560200) (lf 103916399665309) (lf 7315742763) (lf 117658213859356)) (node (lf 53330676293649) (lf 15772278987) (lf 1693419988130136120) (lf 128655075131446)) (node (lf 7315234859) (lf 5973385299) (lf 3391803) (lf 14630748250))) (node (node (lf 5570224147) (lf 828762948696850582) (lf 53332555800657) (lf 3391869)) (node (lf 12550660251) (lf 11953940565911115726914) (lf 68726792233005) (lf 117658348077086)) (node (lf 1482921) (lf 15906513101) (lf 3350935) (lf 12483264570)) (node (lf 401455) (lf 16443416725) (lf 3342661) (lf 1015909))) (node (node (lf 47832447000599) (lf 66524816023593) (lf 958565) (lf 119856431841296)) (node (lf 8117414157133615939732) (lf 127008023109831) (lf 15906513073) (lf 14630469667)) (node (lf 126455515512999) (lf 53331750412365) (lf 3522845) (lf 786499)) (node (lf 11215841098488869093392) (lf 118211594469526) (lf 3440987) (lf 11215841098488869093392))))) (node (node (node (node (lf 188423) (lf 11879702673) (lf 66526963769431) (lf 3375457)) (node (lf 47830836371463) (lf 101717107875993) (lf 1892455) (lf 133050571571216)) (node (lf 2080595991) (lf 5436416071) (lf 129757943038128) (lf 983075)) (node (lf 3825606697) (lf 14027448525) (lf 3522847) (lf 1015875))) (node (node (lf 1663147) (lf 133053122248883) (lf 1558296054712582170) (lf 3178861)) (node (lf 84628054252200188107194376) (lf 35738222026805) (lf 127008761233574) (lf 128653061865496)) (node (lf 35736342749201) (lf 1663051) (lf 66528306159669) (lf 11677958190)) (node (lf 129204361732267) (lf 102158438002440724053245970) (lf 3277107) (lf 128657222615126))) (node (node (lf 792721505079361672) (lf 12685058197) (lf 68725718605853) (lf 3342709)) (node (lf 32437673615379) (lf 35738222010401) (lf 130307900334283) (lf 128653330300956)) (node (lf 88521290514576) (lf 6241755211) (lf 1711436585662906428) (lf 12482797626)) (node (lf 11879686315) (lf 5973385237) (lf 3375425) (lf 16241279072))) (node (node (lf 10182981059645284720658) (lf 1515577) (lf 1859683) (lf 3383707)) (node (lf 1286173) (lf 1876173) (lf 876647) (lf 126454441230366)) (node (lf 125356406571176) (lf 5436465223) (lf 3178773) (lf 786496)) (node (lf 96768768688294) (lf 1540279456911474758) (lf 3162451) (lf 15436054630)))) (node (node (node (lf 4765048839) (lf 32439284441139) (lf 66526963769429) (lf 3514795)) (node (lf 118208171548823) (lf 32439015923739) (lf 7047274535) (lf 86871619387416)) (node (lf 87971601793174) (lf 5436416009) (lf 1666395641519816754) (lf 11677466670)) (node (lf 12416524455) (lf 14027448465) (lf 3260709) (lf 13825253454))) (node (node (lf 95118293082253) (lf 4094074931) (lf 120960977617098) (lf 3162479)) (node (lf 119307280490633) (lf 68723570860085) (lf 13282128667113555558440) (lf 86871887822876)) (node (lf 53328528777241) (lf 129206509478091) (lf 112434676543674628493180980) (lf 113261912113206)) (node (lf 12550791339) (lf 133605361361107) (lf 3408183) (lf 14630518874))) (node (node (lf 936845490254913672) (lf 1396146674501828646) (lf 105180088500219139439820828) (lf 3424633)) (node (lf 10404369013426366930962) (lf 1441187618644951072) (lf 129758144512170) (lf 10603487262)) (node (lf 352291) (lf 5436448781) (lf 3187075) (lf 12483035194)) (node (lf 15906250925) (lf 14564368595) (lf 3522881) (lf 15436914790))) (node (node (lf 117110136316053) (lf 35737953558553) (lf 133606435250403) (lf 95667175669776)) (node (lf 85837127663781805736280076) (lf 47834058006599) (lf 843823) (lf 10604216350)) (node (lf 30239724199943) (lf 647239) (lf 3424537) (lf 15704342592)) (node (lf 11745444006) (lf 1540278906820018198) (lf 3359063) (lf 16241328242)))) (node (node (node (lf 110512261243017) (lf 92484965266054652776169490) (lf 119311441764505) (lf 3309923)) (node (lf 117659959230615) (lf 1414162721943142426) (lf 13208337187768711561254) (lf 10201071640)) (node (lf 10671571094) (lf 14564270279) (lf 133605898215603) (lf 119858445107246)) (node (lf 15637815465) (lf 1728595) (lf 3211559) (lf 133054732320846))) (node (node (lf 3154370577) (lf 7852204085) (lf 120410617757850) (lf 3309935)) (node (lf 7969822190145161576596) (lf 68723839311917) (lf 1925227) (lf 10469507100)) (node (lf 35736342700049) (lf 15772262603) (lf 66528305946681) (lf 12214640694)) (node (lf 1053944579064430763) (lf 133055538430163) (lf 3211577) (lf 128657491050586))) (node (node (lf 5570207763) (lf 101717107957927) (lf 121510666338460) (lf 3187075)) (node (lf 12550643867) (lf 811075) (lf 1941613) (lf 10603724830)) (node (lf 434217) (lf 14832738507) (lf 3285391) (lf 128655343566906)) (node (lf 3288719403) (lf 14832836821) (lf 3227973) (lf 16242221170))) (node (node (lf 30238650343447) (lf 35737953542169) (lf 827491) (lf 9664225296)) (node (lf 121508719763613) (lf 118211393167559) (lf 15906709713) (lf 524323)) (node (lf 127005875314855) (lf 13960339654) (lf 3375389) (lf 13825065027)) (node (lf 35737416622097) (lf 118761685926086) (lf 3539287) (lf 35737416622097)))) (node (node (node (lf 1400973) (lf 133602945179827) (lf 119311240331416) (lf 3211625)) (node (lf 48932092846103) (lf 103366643826842) (lf 127558852821190) (lf 119856968712216)) (node (lf 35736342749213) (lf 15638143177) (lf 133605831098546) (lf 126455514972206)) (node (lf 58827831894059) (lf 50033618214931) (lf 3326251) (lf 14362083414))) (node (node (lf 5301854215) (lf 12148170901) (lf 68725987057755) (lf 3424627)) (node (lf 1269787) (lf 103916399599773) (lf 59930565173323) (lf 119857237147676)) (node (lf 88521357631641) (lf 15772377291) (lf 1693419987324829752) (lf 133053121708086)) (node (lf 3288702989) (lf 6241820755) (lf 3440955) (lf 827488))) (node (node (lf 3422773267) (lf 101167352135846) (lf 1585320401323098192) (lf 3416479)) (node (lf 14698143899) (lf 1679561) (lf 13429720636300764741676) (lf 119857371365406)) (node (lf 1876137) (lf 15906611405) (lf 3449251) (lf 548928)) (node (lf 3154468903) (lf 9003002018649834406036) (lf 3162439) (lf 1876092))) (node (node (lf 30238650327059) (lf 66524816023577) (lf 1876195) (lf 9664462864)) (node (lf 8117414157133615939724) (lf 117661570236615) (lf 1908945) (lf 786467)) (node (lf 126456052383911) (lf 53331750412361) (lf 3359007) (lf 15435874371)) (node (lf 97318524526737) (lf 1777753) (lf 3490139) (lf 97318524526737))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xbaa3fac3b107ed 0xdec1ba47f78636 0xde418a83748ff3 0x1ff601b86828ff7) (w 0x15fa30dc6670c35 0x1ffe2e3857f8cce 0x104c35248018212 0x201633385c69007)) (q (w 0x173a403c0cb0211 0x202616785cf8ac6 0x200e3f288030f85 0x172c405c6510c9d) (w 0x203e065874e901b 0xbaa408c46f093d 0x194430548138832 0x119440bc64f102b))) (q (q (w 0x4ac23248198a7a 0x20762bf86069037 0x16ea40fc6670c95 0x208630385bb8cce) (w 0x5642ed86050b21 0x2034167482385ba 0x207c2d648258a7a 0x209e2658378903f)) (q (w 0xde2414c339085d 0x99c130482b85da 0x20be1d8842e905b 0xddc418c3550fed) (w 0x20d61aa83769067 0xe261c4838d05d5 0xe361bc87fb0605 0x133a41bc5630b0d)))) (q (q (q (w 0x6c40f748398336 0x20f61bd83769077 0xdda41fc089100d 0x210e1f3884185da) (w 0xdca422c07304c1 0x20cc1bc48478712 0x212619d83789067 0x5dc252819904bd)) (q (w 0x4ac093867e8333 0x168e32b85a29097 0x21360ac82190b12 0x93a427c093022d) (w 0x126c25a485184e2 0xab416444b58632 0x2156122853290a7 0x215e18a831b07f5))) (q (q (w 0xc54180838705d5 0x216e10081ea90b3 0x8ec112485d834e 0x21862dd85c690bf) (w 0x4ac15682cb0522 0x180c32485d690c7 0x1282227c44f05ba 0x197c304460382f2)) (q (w 0x23c08a48658cba 0x1c54047811090cf 0x23c39848698da2 0x196a435c111011a) (w 0x183c306486d8aca 0x118c438c5cd10df 0x157e2af85b090e7 0x17222d8c81d08c5))))) (q (q (q (q (w 0xb3443ac65d0cbe 0x21e633385f890ef 0x15842e0487b8c0e 0x16f632f85bc90fb) (w 0x21f42ff487f8b02 0x220643c865a90fb 0x163a441c8730599 0x19c0ac85690c6a)) (q (w 0x221617e837280cf 0x16b2409c4171025 0x207c12948878cce 0x222e406853c9113) (w 0x94c446c8870b8d 0x22461068292911f 0x94c449c5610b65 0x19442f948958b0a))) (q (q (w 0xfb444cc583112f 0x227633385ee9137 0x157c2c1489f8c96 0x228e0d281ea9143) (w 0x1d8c39882710f55 0x229e0bc8264914b 0x1cd439884070e81 0x22ae44e86069153)) (q (w 0x1612456c65f0cb9 0x9c43e445618ac2 0x44a2c2c7350ece 0x155c2d348af81ba) (w 0x59a2abc58f0436 0x174c16e48b18f46 0x22d63ef81669167 0x164a45bc4ef095d)))) (q (q (q (w 0x7ba2aec1590aba 0x95c0f74593835e 0xfb212bc1a3053a 0xcec21a48b98bde) (w 0x11fc242851a9177 0xa7c011829c917b 0x230643882cc917f 0x134a461c0dd022d)) (q (w 0x16f42d748c58362 0x232612a8293118f 0x7b2465c46f099d 0x197c2fd48cd82f2) (w 0x147a468c5f1119f 0xbf41bb48d388de 0x235e17b837691ab 0x129246cc33b085d))) (q (q (w 0x5e40f748db82f2 0xc0c46fc02711bb 0x1b6a470c37706ea 0x1ed2471c6e709da) (w 0x1ba2472c7e3073a 0x1b32473c6db09d2 0x1d62474c2ad0556 0x1c9a475c6c90556)) (q (w 0x1fb2476c6b10572 0x1d82477c6c70572 0x23ce38788f189e2 0x23d63c484ed0f49) (w 0x1462038c23f00e1 0x7aa47bc47f090a 0x134c23a48f9835e 0x101c39248fb804a)))))) (q (q (q (q (q (w 0x13ac3e248fd8e2a 0x1eba480c71911ff 0x240e36087cb088e 0x7460e481d109a5) (w 0x7b2482c1f7059d 0x194431f490783e2 0x11a484c5bf0c7f 0x199c31d490b803e)) (q (w 0x442487c5c7121b 0x244e0478911827e 0xb2a48ac0f70585 0x16ba48bc54710ea) (w 0x246e31e89198cbe 0x139231dc86d0c75 0x90c14f486d8906 0xc9c415491d8476))) (q (q (w 0xb2c43082929057 0x248632b854c923f 0x14f2491c4a90a75 0x104c29e45258a4a) (w 0x249e29186ec924b 0x6231ec65f0c79 0x9c43b743218642 0x249c37749298fd6)) (q (w 0x153c2a68000924f 0x153e29185108a9b 0x207e129881f0a7d 0x1aaa495c3d108b5) (w 0xa52496c26f04e2 0x67c392492f90c2 0x9c438749318eb6 0x9bc39449338e16)))) (q (q (q (w 0x24de01382a2926b 0x170a49cc38b05d5 0xce426645638ac6 0x249613a89248b87) (w 0x11ca49dc073022d 0x16ec32d447388fe 0xde249fc293127b 0x9426a4941867a)) (q (w 0x24fc2a349438046 0x25161678766927f 0x14fa4a3c271059d 0x66c0f74949902e) (w 0x6c40f5494b82d2 0x231e463824e929b 0x144a4a7c2710dad 0xdc33f49518426))) (q (q (w 0x7aa4aac6e112a7 0x25660e48957839a 0xa4a4adc18d03d5 0x195c2f3495d8426) (w 0x178a4afc5d30bcf 0x148c3cd45e38cae 0x258e19c843692c3 0x94a251c4a90945)) (q (w 0x9d43b9496582d2 0x25a617c837692cf 0xde24b5c3b1086d 0x222429d496d85fa) (w 0x25be1eb82ea9113 0x25c61ad885707f2 0x7aa4b9c2f706e5 0x24642fd49758046))))) (q (q (q (q (w 0x25de1e882ea9233 0x14f24bcc65f0be1 0x941ba497b881a 0x25fe0d981ee92fb) (w 0x994130818f02f9 0x159432d85489303 0x449085d28acb 0x37c08945d385ba)) (q (w 0x260e11182649243 0x1af24c2c2230545 0x11c24c3c79d018a 0x2304230447188fe) (w 0x115c17284589183 0x26261ed851888af 0x5624c5c3af0866 0x71441145578aae))) (q (q (w 0x9e413e83cd06a6 0x3b407785470a92 0x171c2bb865b0596 0xd4e40e8460838b) (w 0x2fc21c85778212 0x26361d8896b085e 0x263e21b83570865 0x11ca4c8c2230a3d)) (q (w 0x197c2c04993893a 0x109448c8250932b 0x129248cc39d0426 0x10ba18ec31d062a) (w 0x26662198997804a 0xb2a4cdc2b90595 0xd7c272488b9116 0x108c2b285f889cb)))) (q (q (q (w 0x267645584648acb 0x26542fd499f87da 0x32c2138807132b 0x1184163853c9343) (w 0x904124829c858f 0x269640e84649347 0xff24d3c0c10211 0x10fc21349a985fa)) (q (w 0x256e4ad81ee9357 0x11824d6c32706e9 0x26c621289af90f6 0xcac2ad85c50bc9) (w 0x88c38649b38002 0x26de0a18114936b 0x44c4dcc0250719 0x88c28d49bb8286))) (q (q (w 0x26fe0698112937b 0x26da4e0c0d50225 0x138c0b349b7811e 0x83428e49c38a62) (w 0x4360a1810c938b 0x2712449c8930be9 0xa9415049c58a42 0x228412849c78e1a)) (q (w 0x17cc40a84609393 0x16cc24a8254902b 0x1256044860d0c1e 0x4224d2c9a50211) (w 0x1ac244dc0891136 0x4bc4e5c6d101a2 0x6d44c249cd824a 0x274625984a0939f))))))) (q (q (q (q (q (q (w 0xdfc23249d382ee 0x22e633388b893ab 0x2242308607092a 0x17762ee82dc892b) (w 0x27408c80b70d21 0x14f423083ed04ce 0x197c32686090be2 0x1c9c21f85430cba)) (q (w 0x27629083d907ba 0x11844ebc43f0e4d 0x19744bc83ec93b3 0x10fc04e854300e6) (w 0x270a04ec5210e4e 0x244348415b82b6 0x270e43a854892f3 0x118a4edc4f906e9))) (q (q (w 0x27761ba860706f6 0x4ac12885ad0cce 0x16b6385870f1266 0x1c7a4efc8650a85) (w 0x4ec4cf49e189da 0x46408849e380fa 0x17d630785f493cb 0x276c4f3c4ed0e25)) (q (w 0xcf418049db8e3e 0xcf438949e987ee 0x150a4f5c71f09da 0x23f438c49ed8cb6) (w 0x276e4f589da93df 0x27ae30885cf1335 0x1b444f8c1190225 0x16d62e885b493e7)))) (q (q (q (w 0x183430786630a91 0x27de159829293eb 0x27e629f848f10a1 0xfb24fdc48d07d9) (w 0x95438549fd902a 0x12cc250816902ee 0x197c2d784e302ce 0x1c7421f85430cba)) (q (w 0xfe438c807309ae 0x8341ec85310a42 0x11bc28c87270a3e 0x23f404e465d93b6) (w 0x12cc24f82ed0e32 0x197438a815b02ce 0x14c438e84d70e2e 0x276c23785190e4a))) (q (q (w 0x2744cb898a813b 0x276c237851907b6 0x56e18083f6813b 0x27432ec4e105d5) (w 0x5f412f409d8e3a 0x147c1208532932f 0x27fe23789db8a32 0x2fc07480fd0d61)) (q (w 0x1094074c119054a 0x196c2fe89d90a92 0x17cc33386510c0e 0x1c4c17983e70bde) (w 0x1c5447e84f906ea 0x10fc1d683d507a2 0x1c74270872705d6 0x1c7c04e839709ae))))) (q (q (q (q (w 0xddc38949d98e32 0xf9c17682f31403 0x197c2f888fd09f2 0x1c9c21f84230bf6) (w 0xd6417583ad0e2a 0xe5c38e89d9064e 0x17ee38c871f013a 0x19724ecc0890211)) (q (w 0x1c742fd8717075e 0x181432245fb813a 0x197616e852f0bb6 0xfaa501c19504c5) (w 0x1a42502c60b112e 0x4ac09d86d110ce 0x175c16e4a078232 0x282617f849e8baf))) (q (q (w 0xdd2505c249053d 0x5ec2534a0d867a 0x12cc0b3821f05fe 0x2832507c46f1412) (w 0x146c5078a1189f2 0x138417583ad07a6 0x11bc04e871d09c6 0xdec4d6409d8bf6)) (q (w 0x17f422f84230bf7 0x17cc33386510c0e 0xcbc1ba45ef8bde 0x26b629085468ccf) (w 0x117a507c0cb084d 0xb72509c3ed1156 0x205c29c45db8bb6 0x285e1c38374942b)))) (q (q (q (w 0x1c741758a19865e 0x4d44e588689437 0x21a61f081190256 0x279a4e5c9e70e3d) (w 0xb7250dc71f1436 0x183c2ff495f92be 0x287608986d08bff 0x17e250fc0e3086d)) (q (w 0x22412845f9900a 0x201c0da870c900b 0x118c30885d10b0e 0x161e337843f0252) (w 0x24cc12883e50a7d 0x4ac24a43e58e16 0x278c26587f8892b 0x4fc07b86910542))) (q (q (w 0x125436880d3137e 0x1c5438f82230e16 0xa4a4f1c713041a 0x4ac06584611042) (w 0xa44410845e9443 0x134c1ba819b06f6 0x1f409d89fc9447 0xab419e8a2293fb)) (q (w 0x11644f18a258e1a 0x1c4c1068421013a 0x28824f1c719087e 0x1c2c111870d055a) (w 0x125621f820d092a 0x4cc4f5c9eb08c1 0x26ec036866f0d62 0x1c2c49989fd0d22)))))) (q (q (q (q (q (w 0x28924fec70f0e2a 0x278c1ef89fd0446 0x10fc1068a1b05ca 0x23f438784950da2) (w 0x14644f087130e32 0x1c5428e809d0e4a 0x209c15049e38e3e 0x1c4c06989bf01ee)) (q (w 0x83404e8459144a 0x3de38787190e26 0x3b411180c50e19 0x194c2d9857d07ca) (w 0x1834308860f0ba2 0x23b409a8461091a 0x1c3c21f820d0d62 0x1184246894887cb))) (q (q (w 0x1b4348827f0276 0x3dc1ef806507ca 0x125436889e305da 0x1c6421f88fd0e1e) (w 0x1c9450d82e513c2 0x147438a84210e3e 0x133207bc7270a32 0x4521f2c4cf004e)) (q (w 0x3a42a34459811a 0x17f433084611356 0xf92074c43f0c16 0x17ec22f45158a2a) (w 0x10fc074c60b01d2 0x98403989fa904f 0x14e429e82671266 0x209c32885f30c9e)))) (q (q (q (w 0x1c6447e89e70a2a 0x14841ee83db0e4e 0x1c9450d809d01ee 0x27e207bc7150e3e) (w 0x1456387870b1266 0xa4c2f9c0bf022d 0x88c046870d055a 0x194c2d985c10a2a)) (q (w 0x4f4230860d0c1e 0x125436889bb0cde 0x1c6420e843f0e1e 0x1c7c39289e10e26) (w 0x1c9c10683ff0e2a 0x286c07b83d90a3a 0x2442d686d081ef 0xa4220ec073011e))) (q (q (w 0x183c2e0870f055a 0x1a44209845f0c1a 0x1c341ba837b083a 0x27a4269819b036a) (w 0x1c9404e815b07f2 0x107628e820d0e32 0xb2c28a82ad1369 0x183c2e686530b66)) (q (w 0x9fc09d84610c1a 0xffc40986910e1e 0x1c7428e820d083a 0x1c7c3928a1b05ca) (w 0x125607b8719087e 0xdd41bd838f0b0d 0x23c19e86d109a6 0x145603984130d22))))) (q (q (q (q (w 0x1c3c499827f12f1 0x193c32880e88b0f 0xfe428a85870a7a 0xf641ee83db02b6) (w 0x1c6421f84950a42 0x3dc3928a1b013a 0x203416540e98e4e 0xa64511870c81ef)) (q (w 0x1144269843711da 0x1c4c41483390872 0x1c6447e870f09da 0x286c04e851d041a) (w 0xf7607487170e3e 0xf741ed882913cd 0x3a438b871f1436 0x1256414815a87bb))) (q (q (w 0x20a421c83d70839 0x1c5c1ee87271396 0x125220eca1b01d2 0xf7420e83d907b6) (w 0x3a650d80e90e2e 0x282447e84a90a71 0xbf41fb43dd8e4a 0x133401388ca883b)) (q (w 0x3a404e849588de 0x145649e854681d3 0x6a2d6c27f1115 0x120425a401b8322) (w 0x18362428854896b 0x682299c4850a65 0x11e425741a1829e 0x14be23e852e895f)))) (q (q (q (w 0x14b2195c2d30655 0x54410d452d88fa 0x8660a882188437 0x137a10bc151042d) (w 0xb541d444df88f6 0xe9616a83a48753 0x5c21d3c2d5074d 0xb4417a4171829a)) (q (w 0x11ae0a9846a85eb 0x11b2234c15308d1 0x11e445b415382a6 0x193e0a8884c88db) (w 0x2413c2d31365 0x156c00045598ab2 0x15462a880008ab7 0x22a9c5530001))) (q (q (w 0x16240ac40018aaa 0x16262c581588aab 0x5622c5c58d02b1 0x16440ac458d8b1e) (w 0x163e2ea82dc82b3 0x13ca16ec5d905b9 0x18c427945918c66 0x176631b84f28bab)) (q (w 0x13ca318c63909e5 0x197c2bc44f38c5e 0x15be328856e8af3 0x15ea2b8c60f0ae1) (w 0x17442b9457b8c1e 0x15f62e8857c8ae7 0x177a2e8c6570c25 0x195c2ca45df8cae)))))))) (q (q (q (q (q (q (q (w 0x13ce32b84f28b2b 0x15422d2c6590b49 0x19642c445518cb2 0x163e32c858e8b13) (w 0x1882307c6490c29 0x19242a946138c92 0x162e324858a8aa7 0x22ebc6490bad)) (q (w 0x18d42c640018c6a 0xb7631a82dc8b1b 0x15622f5c6050bd5 0x18142ed45598c0a) (w 0x15ae2e2856a8bb7 0x16aa2cfc5c50b3d 0x17142ad45ab8b8a 0x11ae16b846a8ab7))) (q (q (w 0x54a234c2d708d1 0x11dc235415385ae 0x11a623b846888d7 0x11d20a9c47702a5) (w 0x64c25a447588fe 0x171601188fa896b 0x100e20584030bb5 0x27da302c2ed06e5)) (q (w 0x96442f4615818a 0x188649e854484b3 0x208a317c2ab0595 0x152a319c4ab095a) (w 0x22b414a84270982 0x16a22a5c5bd119e 0xcb41ba45a98ab2 0x18de273871e8c6b)))) (q (q (q (w 0x147a31cc3d11311 0x1572324c51b07a6 0x3440894651856e 0x19662ad86188caf) (w 0x147232fc8d50e25 0x5a42524823872e 0x2156176884d8952 0x1c32416c20d1059)) (q (w 0x146242fc2ad01b6 0x220421248b78a42 0x220615980c50a8e 0x108c28684bf0a85) (w 0x193443c890d115a 0x151a25fc5230c96 0x111c15c887790ee 0x1f41f548fb8a46))) (q (q (w 0x2116106884492f3 0x18aa4c4c5db0c45 0x70c4d9c4df0bb6 0x272e30f84ae9377) (w 0x196423449e38b12 0x1246248850c8cb3 0xce421a49e787ce 0x27de00c80b893d3)) (q (w 0x22024fcc349104d 0x22b42a24881888e 0x27f631f85fc93f7 0xe9a50dc1351181) (w 0xd9c22f43a792be 0x233c44b860907ce 0x22ac1f34a218bfa 0x108c1b2836b08be))))) (q (q (q (q (w 0x62c2574a219442 0x28961ce8a209447 0x144a513c08f07f1 0x4ec1654a2988ce) (w 0x28b645685429457 0x137a517c3b707ed 0x28c62a185470386 0x127a519c62909bd)) (q (w 0x151a51ac2fb0962 0x1c3c3938523058e 0x28de1b689aa858f 0x28da51cc1b50541) (w 0xab43868a39017e 0x21e44568547054a 0xda423186070c12 0x1c3c39388690a46))) (q (q (w 0x1c9447e84130d22 0x28c2434c4e90e42 0x189431684af05b2 0x70c0c582330aba) (w 0x150c2a385390a7a 0x182430588ad1016 0x11a42874a3788be 0x15741308619041a)) (q (w 0x62c13389330b0e 0x14e429e81c3056a 0x22b440585430a8e 0x181c304860b121a) (w 0x1c9c2918a0708c2 0x21a451287150e1e 0x1bc438d84ed09d2 0x28d2434c9d70e4a)))) (q (q (q (w 0x278404e8a2588de 0x28e627487210e46 0x1c7c23783370999 0x3a41d682eb09da) (w 0x1c8439183378e3a 0x278251dca3909d2 0x1c8451d8a3d944a 0x21a447e872309d2)) (q (w 0x28fe27487209477 0xcda503ca070e1d 0x28f443487231472 0xcde51f88690e46) (w 0x27417089ff13c1 0xe5c43487230e3a 0x28ec19b87151442 0x11bc38f4337947e))) (q (q (w 0x28fc39183e509da 0x118219bc869066e 0x11bc2664869940e 0xcde4eb83369443) (w 0x12924ebc2fb07f5 0x1741d44a3985f6 0x204251dc3e707da 0x1b4204ec09d0962)) (q (w 0xcfc21a4a3d9382 0x1c84521c0d91483 0x257c51d4a4589d2 0x3a24afc36706fe) (w 0x291e38e82eb075e 0x1c9c2268a450d61 0x288c29e4a458872 0x163c30f8a238a72)))))) (q (q (q (q (q (w 0xcdc52287168c3f 0x934130870a948b 0x99c0398511041a 0x143403183a49493) (w 0x28940744a4b8a1e 0xccc2664a4d8762 0x36421a4a4f89c2 0x294e1d8899894a3)) (q (w 0x18a432688ad1461 0x175e29185d70c3e 0x28c451186130c51 0x2274456864b0c27) (w 0x175c1cc83e70be2 0x13b41b3837f06fa 0x288a1ccc52309d2 0x295651885d785b2))) (q (q (w 0x13b42918399146d 0x1c4438d872709d2 0x291438a87250de2 0x187c44f895e8733) (w 0x187e1be837f09da 0x8cc0c5855d0c49 0x14e429e8a230386 0x22b432585430a8e)) (q (w 0xe5c1f385f1113a 0x13b430f83bb13fe 0x1ac230fc37f06ce 0x1c3c09a812b147a) (w 0x225c30584610232 0xdf430f852912be 0x1bc4388871b0e3a 0x1c8439387150e4a)))) (q (q (q (w 0xe643918a4509d2 0xcdc38b84ed0e3e 0x62c18289e28c3f 0x14f41ee81c30466) (w 0x1c6c2a185470a72 0xc1638f87250de2 0x12c45108333148d 0x22da04ec811013a)) (q (w 0x202c1f38305072e 0x1824305889d115a 0x187c393845f0c0e 0xbb4237871506c6) (w 0x1c7c2748721013a 0x29141cc872309da 0x184a04ec3370e2e 0x182430588ad1016))) (q (q (w 0xdfc1be88690a46 0x28c416d8a4a860b 0x17ac2e8862908d2 0x8cc0ac85550b16) (w 0x14e429e81c30316 0x22b440585470a86 0x181c304860b121a 0x1c6c291830508be)) (q (w 0x293439183e10de2 0x13b438f84e90e42 0xb6e39287270e2e 0xc164b580d908b5) (w 0xcdc04e8a4505b5 0xb6e4328460813b 0xcce165887108c1 0x1c341598213127d))))) (q (q (q (q (w 0x2fc06c80e30d62 0x24419f870b086e 0x104c34883ff07f2 0x18ec52543998a46) (w 0x18ac2f384691462 0xf762ed88b30c2e 0x1b441c981290cdd 0x21bc047832508c6)) (q (w 0x2440bd8641002e 0x119c1fd84a50a1a 0xbac51a82fb0962 0xeac1ee834306fa) (w 0x1c7425b8399072e 0x10441ff87110e36 0x1a4438b840f080e 0x28fc24385230826))) (q (q (w 0xc1200bc9e10e46 0x3a419f82df05c2 0x5c5298a3f0762 0xcdc38b88fd148a) (w 0x5e3938725013a 0x128204ec07307d5 0x1182182c4a70632 0x9242994337940a)) (q (w 0xa8411e82268493 0x4221ccc2a3044f 0x9d412843dd8b62 0x83411185b18e16) (w 0x184e01382a08bd7 0x187e0da80d70541 0x224200bc0170e31 0x18a6219851d017e)))) (q (q (q (w 0x22fa315c2f307cd 0x88c12f471b8446 0x114c22882ea90d3 0x162c2cd81a0913f) (w 0x24fe0a08112916f 0x113415989f508c5 0x27860bd84a092bf 0x994131823b0451)) (q (w 0xb3442f88ec93eb 0x20c61e7883090bf 0x28161d0808107dd 0x1fda518c4e10999) (w 0xb2a3fbc3d706b6 0xab41664a37855a 0x165e2cb8170947b 0x2ea51fc397144d))) (q (q (w 0xab446040bb8026 0x18ae1ce862a948b 0xbaa526c0770211 0x88c14f4a5386b6) (w 0x29661d9851894af 0x15524cbc223132d 0x181252dc1530ba2 0xbf44194605864e)) (q (w 0xf9c302842294bb 0xdd2302c89d10f2 0x18d41754a5f8672 0x298617e849e8c6b) (w 0x273609289cd13e5 0xbd24f9c3cf1051 0x156c41385e105b2 0x108c212800d00b2))))))) (q (q (q (q (q (q (w 0x168216cc3eb07ce 0xde20fec1fd0b12 0xe5c2d0c423064e 0xdc426645e187ee) (w 0x118c30388790bc2 0x17861bd80170e26 0x178430484d71459 0xcaa2f0c37b08c6)) (q (w 0x20a2516c8b30bc6 0x25e2531c3db07a6 0xce44b649798812 0x217e42f872694cb) (w 0x197a533c89f0869 0x3417a465f802e 0xb62006c3eb07ce 0x148c52a42d9873a))) (q (q (w 0xb8417b8a2e85eb 0x178629185e0945f 0x279e44e890d13cd 0xbd24f9c3d713e5) (w 0x1874313841d07fe 0x202c28684f3072e 0x182c233890d115a 0x118c53086070c12)) (q (w 0x121c32f837b09fe 0x281c25b80170e26 0x98217ac7270a46 0x161c499850f041a) (w 0x14e429e848904ce 0x181c305890d1016 0xcbc51844f388c2 0xffc2f08a0c8b0f)))) (q (q (q (w 0xbd438f847309e6 0x1c5c50387270a46 0x1c8c38c80170e26 0x1c4c53282f58e4a) (w 0x13e452f44f3802e 0x11cc313c4cd0bc3 0x1c4c17a833909e6 0x196c16342f5802e)) (q (w 0x1814163c6070c96 0x13ce00b8713073a 0x1c5a32fc8650a8d 0x1c4c39184f314be) (w 0x85a279c715002e 0xab415a82710742 0x14f4286850f0b4a 0x148c23385d50a8e))) (q (q (w 0x13e4393870f099a 0x202c16c87170672 0x227443c890d115a 0x117c30386090c16) (w 0x1c4424384f306f6 0x1c4c25b87230de2 0xb1a10bc715002e 0xe74393852313ce)) (q (w 0xce431343a18e3e 0x11cc1d0871709e7 0xbd438a88fd042e 0x1c8c38c80170e26) (w 0x20ac21142178e4a 0x28021d0c3e705eb 0x148c2a345a5802e 0x227c39388ed0c4f))))) (q (q (q (q (w 0x13fc46a48658e3a 0x292429e49e794c2 0x243429184bf07d6 0xe741638727113a) (w 0x205c23042c78e42 0x205e19d8374897f 0xb1c38b80170e26 0x14f4162885e9403)) (q (w 0xdc409e84350a8e 0x127c33788650a46 0xe3c1c587270e1e 0x173c456880b09fe) (w 0x117c30886090c16 0xb1c38b8a0106f6 0x1c4c4f3871511fa 0x11d43928719002e))) (q (q (w 0x1c8431b8723042e 0xce43fc4217842e 0x217e1ce8604858f 0x3a2116c22d0c9d) (w 0xdec46a464f85ee 0x176c322852c90cb 0x28061ab896e93cf 0xcec36889cd1319)) (q (w 0x1c4c04880930d22 0x14f24c6c073002e 0x14fa503c5211266 0x24cc428884d909a) (w 0x1c3c10682230e16 0x193e32783f69463 0xcbc07483f106e5 0x29561e780e89493)))) (q (q (q (w 0x24e2534c32f06e5 0x285c1754939870e 0x193e32783ad0e3a 0x210a4b9c38b12e5) (w 0x17be38b87150bde 0x2972421c8090c21 0xdda50bc2e50e3a 0x285c23889db07e2)) (q (w 0x1c7416f82e51492 0x285e00b8713042e 0x1c7417583ad01d1 0x29ae18b88329493) (w 0x29b638e8a4905c2 0x29b4537c4e70e41 0x85c50b88d50e3e 0x94a50bc0170e26))) (q (q (w 0x24c3858275109a 0x26a403988070da2 0x26342d8484d85fa 0x17ac386884d0e2e) (w 0x11c410689a900e6 0x202c4e685190a3a 0xeb41ec88370b6a 0x2924308860b0d22)) (q (w 0xe2c22f881305d6 0x1c7450b837b070e 0x5c38982170e32 0x106a2d8c3ff0e4a) (w 0x44a2f5c2df05ca 0x21361bc8691804a 0xb3c2a881850b2d 0x1c2c499808b10a2)))))) (q (q (q (q (q (w 0x83437887111306 0x141a2a8c70f00e6 0xab40f8854909ae 0x15442cbc70d147a) (w 0x126424e83ed0e1e 0x18141bb839f05da 0x121c44e80170e26 0x236438b439f8e4e)) (q (w 0xf3c28c851d073e 0x5c38983d907ae 0x29ac20d439f87fe 0x1c4c10b871d073e) (w 0x1c942d88715002e 0x181c30885b50b9e 0x1c642308609115a 0x271c166439f87fe))) (q (q (w 0x141c0f8870f147a 0xc7c4ed84c70996 0xe5c05f80e905c2 0xce438b8605084e) (w 0x1c9c00b87130e3a 0x29bc193887907fe 0x173c1cf871f06ea 0x1c6423086110c0e)) (q (w 0xffc00b8713042e 0x28721cfc5b10e2a 0x464387812b12fa 0x106a263c7190933) (w 0x131c1cf46f194aa 0xa421cfc0170e26 0x131e1568549097a 0x9441f3805d0aa1)))) (q (q (q (w 0x1c2c49982ed093a 0x131c38682231462 0x147410685190e1e 0x4f4387498d890e) (w 0x1464238898d138f 0x158c44e88ad1016 0xf3c39085cf0b6a 0x181c304860b07b2)) (q (w 0x19bc20d86f10c22 0xdec1c7838b08be 0xffc2d88715073e 0x5c38982170e32) (w 0x24e21cfc7270e4a 0x16c620e88d5075a 0xcbc52446f18e3a 0xe2c46b464f8c9e))) (q (q (w 0x1c7c537864f131b 0x193e00b87130de2 0x23f41ba83390bdd 0xe822f7c0e9072e) (w 0x181c38b889d10f2 0xdec1c3845f148e 0x1c4c07483970bde 0x3a647e8715002e)) (q (w 0x1c321d0c97d0225 0x99450345ef898e 0x15442f746f18a3a 0x1c3c03986f1041a) (w 0x1c344c8870a8aa3 0x147c10684c710a2 0x1c3c2a88169093a 0xbb41f383ed00ba))))) (q (q (q (q (w 0x1c9c39084870b4a 0x18442b185b50b9e 0x18244568607113a 0x17be230860b1016) (w 0x181438b83af0c69 0x118430385ef072e 0x126400b87130e3a 0x23f438a80170e26)) (q (w 0x3a4390863701d2 0x131c4e285468bdf 0x22fa302c70d055a 0x14842a38635854a) (w 0x1c7c3028a310a3a 0x1c5a302c70f09ce 0x18141cb83af0b42 0x1c2a2d0c0170e26))) (q (q (w 0x83442884c7136a 0x15440b4849d0c92 0xfb41f3805d072e 0xbac38785a105da) (w 0x1c7400b8713070e 0x18442b185b50b9e 0x18244568879113a 0x139c38f860b1016)) (q (w 0x271c1bd845f0c0e 0x1c842f7838f0cde 0x1c9c00b871301d2 0x98202ec8fd0e2a) (w 0x3a6111851d0c1a 0xb2c152861f11d9 0x165c38780e91266 0xfb41f38073072e)))) (q (q (q (w 0x1c9c2d282ed0632 0x5c389838b05c2 0x1c7a074c70f113a 0x3a439084e712d2) (w 0x181c30485cf115a 0x23f438a84610c22 0x1c4c327805d0716 0x1741c58499002e)) (q (w 0x85c38c839f0c9e 0x17639280170e26 0x25da074c38f06ed 0x21e416c421786ae) (w 0xb662308607113a 0x11921cfc20d0a25 0xbb441e4499880e 0x154609f8112898f))) (q (q (w 0x5c38980d91175 0x10fc38b844d0d62 0x17421c87190e4e 0x1761e783b6802f) (w 0x11922cbc2fd1281 0x285423245a190ca 0x17be2ef800c8b4b 0xf9a302c39d07d5)) (q (w 0x148c4454637873a 0x108c46883ee8c9f 0x1bc643e82948cdf 0x94a386c20d04bd) (w 0xb6c2a147198b6a 0x1c8606284248e3b 0x1d0a393c52310ed 0xa8415288c1087e))))))))) (q (q (q (q (q (q (q (q (w 0x134c27d81ea907b 0x1c2c39e81b310cb 0xde439784f109d2 0x22741f5873107ea) (w 0xe5c21c84610c0e 0x21de0398437086a 0x21f639e84e90e5d 0x45a476c33f0676)) (q (w 0x21de47680df10ee 0x230441e82ad0e51 0x1d0c269843f004a 0x6cc0f581f109f6) (w 0x13c4274870b0e7a 0x23f621f8a4491db 0x7c441e87290e86 0x134a41ec02703d6))) (q (q (w 0x1cf427c89338366 0x1cc417e873b09ce 0xde41bd82ed133e 0x45c039883d06ea) (w 0x21dc39988ed0e5e 0xaac0f888c0907b 0x1acc39481eb0882 0x20f406880dd0046)) (q (w 0x1cfa41ec8770e66 0x10fc27c82d91442 0x25b43a183750e62 0x13bc39e873b067a) (w 0x1cbc41e870b09d6 0x1cb443b873311da 0x210c232483d8de6 0x21de0d782a09087)))) (q (q (q (w 0xf1c11a805700cd 0x10940c381bf0142 0xb2c16680ef01da 0x181c2e7857d10f2) (w 0x109202bc2ab0c22 0x104c43c8693147e 0x1d0c3a088a9038a 0xffc02b84630616)) (q (w 0x1ccc1558441107a 0x37406f86b30e52 0x1bcc39680bf01a2 0x195c36940578e6e) (w 0x46409a812b0d66 0x10fc21a873280cf 0x11344f540a18872 0xae422688c0837f))) (q (q (w 0xf1e13f8740846b 0xa8a2bec08f0d25 0x21cc51e48ed8362 0x104c2be4969887e) (w 0x15a2bec7411152 0x135202bc72b00ce 0x81c0f6497788de 0x26d615985489323)) (q (w 0x7aa02bc0570e69 0x271e14a89c58336 0x28f24e6c4ed0e75 0x6d415149c39386) (w 0x20f62be883c93d7 0x45a503c5230e81 0x1cd40898119107a 0x1c2a02bc72b00ae))))) (q (q (q (q (w 0x187c39e81af09d6 0x1acc06b82a50542 0x20f615687290572 0xdd450ac0410e5d) (w 0xa5402f8218942f 0x1ca40f5819b0522 0x288439d4a1d91f2 0x1c2c27584ef0e7a)) (q (w 0x1d04291873f143a 0x70411b85550b46 0x1bcc2a4854709ae 0x168e0c381f10e6e) (w 0xb2a50ec38f06e9 0x158c45682cd0b46 0x118c30886090b9e 0x7122d1c83d00ce))) (q (q (w 0x71606082950b76 0xb7c191886d0a0d 0x71435981450036 0x6cc026804b0e52) (w 0x66c00f81af034a 0x81c0f581ed0e82 0x1cbc1c0837f0ce2 0x1cdc379872d06ea)) (q (w 0x20f403380570da6 0xcca00dc5a306f6 0x1c2a025c41304fe 0x1b4c050801b0082) (w 0xdd439741c580ae 0x2842d1837b038a 0x716275873c8143 0x15c3698a15067a)))) (q (q (q (w 0xe410386708647 0xcec39780570da6 0x59a199c02703d6 0x1ca415082bf057a) (w 0x26ac06180cb0d66 0x171c43c83330e66 0x7bc0f8818d059a 0x9c191870b03d6)) (q (w 0x1b4c39c80a1064e 0x19e41e806700ae 0x10fc35980d90e65 0x285c38540a1889a) (w 0x2842d1801b06f6 0x15c3698067004a 0x19e063855a8037 0x28613c82b50595))) (q (q (w 0xad416582370a8d 0x7cc0fa8554846f 0xab44978a3c8647 0x168e26581ee8667) (w 0x9de15382770595 0x1c2e0f981f502b1 0xa8441ec23d0545 0x28c639c8166942f)) (q (w 0x26c251fc5230a19 0x2fc14a4a458882 0xf3c28c4a478866 0xe43974a4987b2) (w 0x1d0c00d872a94ab 0xab4313401b8e6a 0x29b610381ea94d7 0x7aa537c1b10541)))))) (q (q (q (q (q (w 0x11bc5244a7189fa 0x29d628281ea94e7 0x29de4ad817f03dd 0x15c3694a798366) (w 0x29f628281ec94f7 0x197a53fc4bd0a89 0xf3c1d9465f8a46 0x21ee43d84229503)) (q (w 0x23441f34a8388c2 0x64c0bf4a858852 0x2a260ba81e6950f 0x1aba545c16903dd) (w 0xfc44194a8d8266 0x20ce1c5837287e3 0x129c2548169103d 0xf5c2194a8f893e))) (q (q (w 0x8f41614a9185d6 0xa8a54ac1cd1527 0xb3a54bc1ef04b6 0xf44529488f911e) (w 0xc54529c437086a 0x89254cc37906ea 0x2a6e28f85190482 0xfea54ec02303dd)) (q (w 0xc02418c3771062 0x2a7e1fe83f9062e 0xec428c82410a3d 0x2a84112851e9543) (w 0x6bc1cc4aa18762 0x2a464c78a909547 0xb3c552c1f103d5 0x2aa60bc8262954f)))) (q (q (q (w 0x29da555c33b1531 0xddc1ba82fd004e 0x223e137888e955b 0x127c253819302f5) (w 0x43e068810e82f7 0x2abe15581310599 0x116a463c8c70525 0xbf42534ab186be)) (q (w 0x2ad617e817a9567 0x5740c7822904c1 0x134a0bec9f502fa 0x24242884ab789f2) (w 0x2ae610985109213 0x1f3a55dc213049d 0x2af623f848114c2 0xbf44b688311351))) (q (q (w 0xfc61e783f09063 0xa255fc2fd0949 0xc641fd4ac181ea 0x221c1274319863e) (w 0xec33f4ac38b8e 0x2b1e106854e958b 0xff41fc82fb1521 0x2b261ff83fa9523)) (q (w 0x28f242bc85711ad 0xf4421a48d783ee 0xed2565ca1f076a 0xabc14843b587a2) (w 0xd6426a4acd841e 0x1043364acf899e 0xdc33c4ad18076 0x1b82568cad10db6))))) (q (q (q (q (w 0x2241f54ad38082 0x1b5c094867495ab 0x30435d4ad78ece 0x118256cc7490db6) (w 0x138c2674adb889a 0x2b7e568801695bb 0x2b863b080410dad 0x59a571c5590b39)) (q (w 0x101c4d84ae58fae 0x2ba606e82a095cf 0x59a575c6e502cd 0x19243064aed8ed6) (w 0x18ec3134aef8a36 0x6540c781ec95e3 0xe74291888095e7 0x2bd610081ec9103))) (q (q (w 0xa8225fc4bf0a79 0xc1417f4af792b2 0x2bee23784a695f3 0xa7257ec46f0941) (w 0x63c0f34aff8486 0xe74573418f832a 0x2c061e883b295cf 0x2bfa57bc1a315ed)) (q (w 0x11043664aff8476 0x3743a74b03887e 0x1b2c209868c960b 0x1eec209869e960f) (w 0x1d3c22086b49613 0x2c3629184be9617 0x52a587c43f1361 0x3841504b118202)))) (q (q (q (w 0x1afc22687bc9627 0x25843cb4b039606 0x205640a8604962b 0x208a11fc23f0539) (w 0x2c0c48148238a42 0x2b0e56182c89207 0x1b9a4abc9570539 0x13ac273801702f2)) (q (w 0x69e0d38adc962f 0xbaa58cc2e50729 0xe4c1754b1b8c92 0x20260f888088727) (w 0x1b7a58ec0db0865 0xe1c5344b1f887e 0xc7c18b88109643 0x2c8e0bb8224863f))) (q (q (w 0xcbc510835d1419 0x1abc08c80fa964b 0x158c303861508c2 0x101c1f385f7113a) (w 0x1b5437786e1087e 0x13540da8023003e 0xebc1ea86df067a 0x83431c86dd072e)) (q (w 0x1282593c46f0c92 0x6d457584b31646 0x11bc51084d50396 0x2c9c28c8531067a) (w 0x1bb459282eb0c92 0x11bc37282fd05f2 0x5d44e84b2385da 0x2c9627886d093a3))))))) (q (q (q (q (q (q (w 0xeca4c5c98b05d5 0xb8417d89db067e 0x2baa593c46f0dca 0x2c92594c46f15ba) (w 0x2ca425984a102ea 0xbfc1d685190a62 0x9c5678b2705d6 0x2c8c36d846f0dca)) (q (w 0x2ca65778260964f 0x135436d81b31649 0x2c8e2378b23164e 0x192427084b105d5) (w 0x28840bd8aeb043e 0x1b9401381b3035a 0x204423784a70326 0x192429941939646))) (q (q (w 0x13d440841ad8a36 0x11bc0c984cf1646 0x101c20686a08327 0x1aac20487c889eb) (w 0x104c34e4b2389ea 0x104c3474b258f3e 0x2c8c59287aa964f 0x18ee31d85449657)) (q (w 0x2cb635484090f8d 0x792114c22904bd 0x6cc0f54b2f8336 0x2cce0c986ea9663) (w 0x29d64be802314e9 0x179208dc11b1499 0x4f437045e58b3e 0x134a425c84b0cda)))) (q (q (q (w 0x29543384a4d8336 0xaac09a888294ab 0x2a061f98a809107 0x2b5a272c48309c9) (w 0x13d4592484b9096 0x171623f85c489eb 0xe9a4edc8f713b5 0x11f44f343a785aa)) (q (w 0x28b61698a2c93cf 0x18ca11ac1350469 0x4ec025463388f2 0x2b5e21c84328097) (w 0x2a62592c2ff1021 0x126c5434b358672 0x1e6c1c0868a8937 0x19ac1c086ba950f))) (q (q (w 0x7b40b98166966f 0x2cee06f81169673 0x1f9a59ec99f0ecd 0x98259fc79b05e6) (w 0xc041fd4b41847a 0x87c0d28aec9687 0x2d1e013838c968b 0xdd417683271509)) (q (w 0x2d2609786b6950b 0xa062c485b70501 0x4422c4c51708e5 0xbc02645b7811a) (w 0x2d3615986269697 0x59a5a7c3390ff5 0x2be42534b518fb6 0x2d4e19e838c95f3))))) (q (q (q (q (w 0x2d563d485230f59 0x1dd25abc50306e9 0xd644364b59887e 0x7b425a837690db) (w 0x2d6e0488260896b 0x11c25aec22315dd 0x88c43481ad02ee 0x1f5c29187de96bf)) (q (w 0x59a5b0c1670fb6 0x8740b34b6388fe 0x2d9e1d8851896cb 0xde25b4c33d09a9) (w 0x287a5b5c4d51326 0x87414d4b6d867e 0xc5c4b7429b857a 0xa7218bc3f907fa))) (q (q (w 0x128a4b7c20d054a 0x35c14d44a385da 0x2dbe0b981ec8537 0x2b5a5b8c17904bd) (w 0x9c1ba4ad7872e 0x98c0bb8b6496e7 0x208c2a3426384c2 0x197c2304823884a)) (q (w 0x1bac0c986e88cbf 0x103403e881e96eb 0x84c128481f84ea 0x18ee31d850e96ef) (w 0x63e57f818f16c5 0x25aa505ca0b1379 0xa5a5bcc023004e 0x10bc05f83971212)))) (q (q (q (w 0x1f4c0b34909886a 0x2df63c8816696f7 0x2dfe27784eb0fc1 0x160a5c0c0c10d7d) (w 0x32c5c04b838c7e 0x2e160bf81ec9703 0x1a72597c169165d 0x1aba5c3c08900ee)) (q (w 0x1ad25c4c0c50196 0x1e43984b8b8186 0x59a5c3cb870d26 0x1f3c0b34b8d8f82) (w 0x1a1401b86e8971f 0x263c18b84329723 0xc6c3fa498f8762 0x7dc166431b862a))) (q (q (w 0x2e4e04482528feb 0x6d426a85890545 0x256a2c4ca1f01c6 0x2b143c64a1f8362) (w 0x2b4e569878c958b 0xb2a5cac38f0a0d 0x133a5cbc26f0246 0x6841484b9989f6)) (q (w 0x2ae61ce8ab89737 0x6842cf862d09bd 0x77c0de835109bf 0x158c32d82910a8e) (w 0x143c31d8643121a 0x16ac323459f855a 0x14b611882190a5a 0x18b627884eb0f29)))))) (q (q (q (q (q (w 0x109a31dc2230a39 0x13245ca46478de2 0xe3c0f58375096a 0x148428d8b54896b) (w 0x12d447a44c9841a 0x1d8c24381fb0cf6 0x14ac52d4b9583e2 0x25343a54a5b8a46)) (q (w 0x2e763b187ad055a 0x21bc2ed838308c5 0x151c13c866302b2 0x4f4208840f122e) (w 0x151443a80a0973f 0x112c2ed89b302b2 0x4f40fc8a5b173e 0x1de447a84b50cf6))) (q (q (w 0x1d8c3d686fb0f42 0x103c3d381f1173a 0x2e7e3d5879f0822 0x151c2a481c114b5) (w 0x121c5ca8b9e9743 0x2e7e3d384ef0e2a 0x2e845d1c4490bb5 0xe0c1c288ad02b2)) (q (w 0x222c2d2864d04f2 0x4f40fc8a5b0a72 0x23d424484b50cf6 0x121c37d87a10ef2) (w 0x1d8c3d6879f0f56 0x1c545ca81f1173a 0x28aa244c7a709de 0x2e7c24445a584fe)))) (q (q (q (w 0x87c56187308913 0x14845aa851b041a 0x172c40584930a76 0x12b413e81670592) (w 0x1eac23387a30306 0x112c26e85489457 0x296c0a986170bb6 0x54e208840f0a46)) (q (w 0x13345cac3390f39 0x151c5cfc4d7087e 0x22b40a98ba18a8a 0x19ec09e82cd0b92) (w 0x1bec3d08779096a 0x1d8c3d6879f0f56 0x23d423387a7173a 0x1d8c2438b9d1456))) (q (q (w 0x1e9c23381a70912 0x283c2a886dc9457 0x297c3ce8987087e 0x171c47a80bf10f2) (w 0x4f41938a3d0666 0x6c433d84cd0e96 0x81c27d85050336 0x119c5958a2b1732)) (q (w 0x1eb43cf87a7090e 0x11924c3c4890ec6 0x17343ce886f058e 0x4f446082cd087e) (w 0x1e7c3b184b50cf6 0x12d647a8b9d0f5a 0x23f43ce833911e9 0x19ec266874b027a))))) (q (q (q (q (w 0x2e6410384fb0362 0x121c2338987096a 0x1d8c3d6879f0f4e 0x16c12944898912) (w 0x2b0c2e3821b110e 0xad432844b58592 0x122427787148ca3 0x14fc40682c88913)) (q (w 0x261e5cc81ea901b 0xab43a58a2b8362 0x1b7432b86bc974b 0x2e9e08c812b026a) (w 0x2ea629089bd16a9 0x4d436e89bf0d79 0xb3c5d5c1190256 0x12225d6c8530e96))) (q (q (w 0x2e9c51e448989ce 0x2e564d58b94975f 0x2ec622584490bb9 0x268a5d9c33f09a9) (w 0x26f411181ad036a 0x275620889d4976b 0x176a5d1c44b1745 0x15242a3834d0a52)) (q (w 0x2e9c4ea8ba308c6 0x1e7c3d087790b22 0x2e7c2a24bb7855a 0x22c25cfc5230c4e) (w 0x15743988183043e 0x77c0ce8add10a2 0x146c10682910336 0x1bec3d085210a56)))) (q (q (q (w 0x2e7c3d48ba1055a 0x1eac5db84f10f12 0x221c2dd88ad10de 0x119c2e385c90b9a) (w 0x183c30c86170f4e 0xab43cf848908d2 0x151426b83e4976f 0x21ae068886a9773)) (q (w 0x2ebe3cf8bb7175d 0x180c0bc850103d9 0x2ebe5d7874a9777 0x2ebc3d384671455) (w 0x54c254880c9457 0x12d40b4816b0942 0x14ac5d48731114a 0x119c37d87a10ef2))) (q (q (w 0x11a430c85ab0f4a 0x2ebc144879f0912 0x2e843d58a2b0e2a 0x13c43c487ab173e) (w 0x1c543cf87a708ce 0x54e2e488ad1456 0x12d417581690609 0x146439888a5075e)) (q (w 0x1e8c290852b1752 0xa2424487a508ce 0x1af225ac7ab0f52 0x203615282b90c3e) (w 0x54e0a987a7175e 0x54c5d5880d0599 0x54e3d3879f175e 0x16442a489d51745)))))))) (q (q (q (q (q (q (q (w 0x1c540d884cf09ae 0x1e9c23387a10ef2 0x1224234860f0c2e 0x104425745918f56) (w 0x296c13c888b0a76 0x16440fa81f30646 0x174430e86fb0f42 0x1724456848908d2)) (q (w 0x173443785cb1016 0x54c3cf8bab0f56 0x1c522c8cbb70e96 0x16445ce82b50646) (w 0x17443d386fb0f42 0x54c0f8848908d2 0xb2c46688a48b23 0x1c543cf8ba70c1f))) (q (q (w 0x164415681f10f4a 0x214230ec48902a6 0x199410785b503b6 0x1b7435e8bb910d6) (w 0x169409581350d3a 0x296c05081190f3e 0x18740fa81f30646 0x1bec3d082ad0f56)) (q (w 0x11a42e887a708ce 0x83e2c881530912 0x79c16581791149 0xc8c38a81b1173a) (w 0x1e7c3d58bab0142 0x1e842c8820f0e96 0x17443d387a50df6 0x54c0f8848908d2)))) (q (q (q (w 0x122446687a482a7 0x1b7443586bc841f 0xa4426485448b23 0xab423384c50972) (w 0x1eac2e488ad0b76 0x12d2264c1530b8e 0x36c21a85ab065a 0x11ac3ce86bd0c32)) (q (w 0x148c21c843f089a 0x12e43c485450a92 0x22b4244879f09d2 0x1d2c0a987ab0b92) (w 0x23e438a432d8992 0xcb425ac1f109d6 0xcb6264874b02a6 0xd0c18280db1315))) (q (q (w 0x108c2ed81690f3a 0xe5c30b841110a2 0x11ac3988461041a 0x2ea42a0851b0a32) (w 0x14845aa85230a52 0x119c3d187a10ef2 0xae435e84890f4a 0x36c45d45ab9756)) (q (w 0x150c21c843f0f3a 0x130c25c87890b56 0x21e4443879f09d2 0x173443785c9115a) (w 0x1d2c0a985c70f56 0xcb415c86bd0992 0x4ac09a8590865b 0x214c51e82710232))))) (q (q (q (q (w 0x83c45282ca8987 0x17441918715174e 0x1e84291852b08d6 0x7c43d584890df6) (w 0x99c5b888a4841f 0x1512235cba70596 0x130c10781530972 0x1e7c3d585a50d3a)) (q (w 0x83e196874b055a 0x1c54148820d08d5 0x19942b184eb098a 0x1d2c156879f041e) (w 0xcb40a984890f4a 0x11ae2758714841f 0x12243d284671775 0x1e7c5d688a508d6))) (q (q (w 0x83c25a8153065a 0x66c5b4415382a6 0x83e28d820d0522 0x1a720b8c00b02e1) (w 0x5a441d432d8b22 0x54e0a987ac8913 0x4ac09a813b0659 0x9ac2ae432d8232)) (q (w 0x54c3b1426b84e6 0x12d60d7895682a7 0x27a225cc061074d 0x57411244c381b6) (w 0x13261cb850c898b 0x11343ce84c30d79 0xa5a2c8c439087e 0x2fc5ca45ab8336)))) (q (q (q (w 0x132e19384cb0542 0x187611186350599 0xdd231ac33b0ff5 0x25fa34ec97d126e) (w 0x187445246fb82f2 0xb7230ec763059e 0x20a42f4878913aa 0x112c224879d074a)) (q (w 0xe5c0318439087e 0x2d54286850f0a8e 0x54c3d087790f52 0x1fee3d587ad0f3e) (w 0x21ae1f284fb1661 0x103c20883a70845 0x23f421f80cd069a 0x66c3ce833312d2))) (q (q (w 0x133426783270672 0x1eac3cf87a109ae 0x1eb451e85c710f2 0x148410743a78ec6) (w 0x13d429f420f8a8a 0x87c12f8267050a 0x7b410282011162 0x28f42e5880b0f56)) (q (w 0x1d8c3cf8ba70f5a 0x255e2828376926f 0x5a424b82ed1662 0x1e9430d8153126e) (w 0x1fec435846f11ea 0x172445685cd10de 0xab451e85c7121a 0x1d8c3cf8ba70f5a)))))) (q (q (q (q (q (w 0x10fc29a8546892f 0x141452f879d11fa 0x23d43d584971662 0x21bc3fd886b08de) (w 0x24342e488ad0b9a 0x1eb41568a3d0b8e 0x125e3b1879f174e 0x7b428285a306e9)) (q (w 0x2cc4102817e8a6b 0x11bc47a84970a6a 0x173443787fb10d6 0x171c48685c9115a) (w 0x2e9c3d682ad147a 0x108a24bc7630f3e 0xce43ce89ab0972 0x135c1a684d3064e))) (q (q (w 0x12e63d6879f0f42 0x2e7426584fb1189 0x104425c8549054a 0x16442308463081e) (w 0x2e9c3d587ad11ea 0x12e60d887630f3e 0x12e2265c33f0b11 0x173443c88ad10de)) (q (w 0x11bc30e85c70b92 0x1d2c3b1879f174e 0x6c44c38509092e 0x1fea25cc4970e96) (w 0x22b4437885112de 0x17242e68887121a 0x1cc44528bad0b8e 0x2e9c3d5816902f2)))) (q (q (q (w 0x1d2c0d887630f3e 0x20ec3d684b9092e 0x12e424b874b08e6 0x16264fd85c88a6b) (w 0x2e9426782cd09ae 0x6c425c8b550a6a 0x1e7c5d384970e96 0x125e3d587630f5a)) (q (w 0x1c5423784ef0f49 0x22b410744b9892e 0xe9c2e385c90b76 0x1d8c1568509147a) (w 0x1d8c3cf8ba70f5a 0xe9e2788788841f 0x12e424b8715041e 0x14d61bd8a0c841f))) (q (q (w 0x2eac2c885a388c6 0x22945d685cd10de 0x12e4107874b176a 0xe9c3d6879f0ec6) (w 0x1fea107c4970e2a 0x173448688ad10de 0xab451e85c70b92 0x2b0a1d3c7ad0ec6)) (q (w 0xcb413882130b3e 0x1e7c0a982ad074e 0x1eac5aa84b70ec6 0xcb63d6820f0f52) (w 0x1e242c8880d0e4d 0xcb43a58bab09e2 0x125c38a820f0f52 0x1eac3b187ad0f3e))))) (q (q (q (q (w 0x1e9c27387a4841f 0x2dca1d3c20f065b 0x1e7c5d3846306f6 0x22ec3ce44978ec6) (w 0x1e7c24b8439087e 0x66c14a80bf0f5a 0x125e3d68763055a 0x7bc0f5849d12ad)) (q (w 0xcc41068b1a8973 0x127c1ba8ac305f2 0x14042828731114a 0x7ac46e84b902d2) (w 0x16ec437849703de 0x2e9c51e85c70b9a 0x1d8c156879f0f46 0x16463a583a70f5a))) (q (q (w 0x12f421980bf0665 0x14342a2879d072e 0x24344568439087e 0x2d542e385c90e4e) (w 0x2e9c2c88a3d0f52 0x13ac27487150f12 0x1e7c0a9874b055a 0x83c3d387ab0ec6)) (q (w 0x6bc25c45918f5a 0x22c411082a28973 0x23e40d7820114ea 0x13a43c484b913a2) (w 0xe9c2c8820f0f4e 0xe9e10787a708d6 0x6bc25cca750545 0x16440a9850f041a)))) (q (q (q (w 0xe9c3d58b550f52 0x167e06b8876874f 0xb3415282b90d7a 0x1eb41d386430b9e) (w 0x1e7c3b185911756 0x5e4133870c874f 0xe9c27487888b23 0x1e9c235820f0f4e)) (q (w 0x2cc43d3420f841e 0x125c0f543a783e2 0x171c2e685bb10de 0xe9c27387a50c1e) (w 0x1eb43a582ad03e2 0x11ae3b1879f174e 0x13a43d3846f10d5 0x83c235878911ea))) (q (q (w 0xe9e1d3820e88d7 0x10fc25e8a470f39 0x151c2a283970872 0x16ec48688ad0a1a) (w 0x1e7c0a985c70b92 0x1ea43d68763055a 0x1e9430787ab16aa 0x83c0f883a709ce)) (q (w 0x1e7c5d387ad055a 0x54e3a5846b0ec6 0x1e241d3c38f1419 0x19ec27584f10f4e) (w 0x11ae3b1871503ee 0x23e20a9c20f02a6 0x11ac0a9820f03e2 0xe3c52f4153841e))))))) (q (q (q (q (q (q (w 0x11ae2c58a32841f 0x125e270832f09a5 0x17ca1d2c3a50a25 0x19241d9450d80e6) (w 0x1304213458b8a3e 0x233c41144c18a92 0x5d40f645f3915a 0x183e2b189c682eb)) (q (w 0x153230dc16910a1 0xc4023461d810a 0x1c18585d28063 0x151c1a783cd00a2) (w 0x3b4084846108c6 0x1584437865b01de 0xa4c2e085bb0af6 0x1e15980c1089a))) (q (q (w 0x3be065843f07b9 0x2ce05b83210165 0x1c82123c243048e 0x16542aa43218882) (w 0x15ee09f89c0869f 0x16562e385bb12b9 0x93a33dc5bd12b9 0x15320b5c27302d6)) (q (w 0x1fc30e470d818e 0x15542e884688c3b 0x11a4293850e8e43 0x1562393c61702b2) (w 0x2e1c36e4731807a 0x10fc06585f28f3f 0x1e8e08c84588f43 0x1e8606588910f41)))) (q (q (q (w 0x73e0e381cf09a5 0x8b21c8c3910725 0x8b614a829100be 0x16ec40388450525) (w 0x32c16685c70afe 0x1eae03580fc8727 0x97e11e824304bd 0x1fee36485230d99)) (q (w 0x20363f484e90f2d 0x86a411c2710d65 0x10fc3dd421b8b52 0xe43b045a98fe6) (w 0x14f2452c6d7108b 0x150632582cb0a82 0x1bba47ac1f7128d 0x15d40674937806e))) (q (q (w 0xd342a440cf8aa6 0x15d6134870b0bb6 0x1c2e16882d507dd 0x7644a3c1ed002d) (w 0x86a0ecc1f102d2 0xb3a02fc15100be 0x27244ec415183f6 0x10fc2a3421b8112)) (q (w 0x262e15c86ba92df 0x13a43f3846f0fd9 0x64c47149c189da 0xdfc4cf419391ce) (w 0xb0a177c2ef080a 0x13c43c649c7843a 0x27a62698b7e9393 0x1a1a4fdc0370d15))))) (q (q (q (q (w 0x13bc3c94a2b8072 0x13b43e74a3389e2 0xb8c24087911412 0x30c2bb4a0988fe) (w 0x291e02087988aef 0x119421f83810f15 0x10fc40a4a5b88c2 0x285650a86d29587)) (q (w 0xf1e49683c70d25 0x1a4e49689670d2d 0xf845c3807d0d1d 0x2d5627486a692cf) (w 0xb625b4c0370d0d 0x1b1c3c087030882 0x11042bb4b958fd2 0x2e7647b87d68aef))) (q (q (w 0x2e7e34482710ce1 0x1c7a5d0c33f09a5 0x1c5c38987230c56 0x1a2c21f867c8c57) (w 0x1c7e58f86ee8e27 0x1b5258fc10515a1 0x19ca5d2c7490082 0x2dd43734ba7806e)) (q (w 0x1e2c06286ba9753 0x8a60bb82289757 0x32c0ee81e10665 0x11f423c8538975b) (w 0x2ed61068b5a975f 0x1e763ce80890e65 0x150c2a3834d1375 0x2ede4468b929377)))) (q (q (q (w 0xb3a104c2091695 0x2ede0958b4b976e 0x2e525dcc1a90541 0x2e563f587b7080e) (w 0x122120c24102cd 0x1b407d4bbd802a 0x24c43f54bbf88a2 0x2ee14380ba9263)) (q (w 0x2f06142821f16b5 0x19aa5e1c02b0091 0x14fa5e2c135027a 0x2df25e3c271080e) (w 0x1b2a5e4c6bb057a 0x9c43cc48239046 0x9c45a84bcb8e5e 0x1b405b4a319462))) (q (q (w 0x2f3e09a86ba979b 0x2f46109839d0a25 0x2f4e3f6843f0f6d 0x2812066c0cd0ab1) (w 0x10f4516882705e2 0xe7421284290876 0x209e09086b685e3 0x1a12502c1c702cd)) (q (w 0x4a43354bd5806e 0xf3c20d41298242 0x4a4546866c8837 0x1a2c01c86ee8253) (w 0x47608e86c0951b 0x1b8249bc9370d15 0x2e543d34bd7806e 0x4ac0928696972b)))))) (q (q (q (q (q (w 0x4ac09d868e97b3 0x1a6c209879897b7 0x2f7e3d9816697bb 0x19a25f0c4130eb5) (w 0x2f741c086890826 0x28825f1c46108c6 0x1fca5f2c9770396 0x1a525f3c6ad0826)) (q (w 0x11343654be197c2 0x1aec226879a97d3 0x118421f8a8697d7 0x10fc5f34bed88ca) (w 0x2fa43f94bef97c6 0x2fbe5f78bec97d3 0x1d825cac4eb1729 0xd4c4034bf18082))) (q (q (w 0x273c2384353887e 0x1d241a9878a97e7 0x181444c880686a7 0x1f8c21f82d897eb) (w 0x1ed43f387010efe 0x1ef45848a5a97ef 0x296e5f18bef0e26 0xd4a5f1c3570051)) (q (w 0x1ef21a9c79b17ba 0x11525fcc75d0196 0x32c3394bfb86b6 0x2ff608480370cfa) (w 0x10c25ffc33b12d9 0xe043434c0181b2 0x5741144c038f2e 0x301617e83fa8453)))) (q (q (q (w 0x1d32603c1b509a9 0x13c436d4b0b9616 0x302e27786e69813 0xa02606c0c30e99) (w 0xacc32f42818316 0xf540384c0f889a 0x2445ad83f9016e 0x1ff627787fc80e3)) (q (w 0x1a22608c4ef0d49 0x1afa609c7990072 0x59a60ac9a7100e 0x23dc4c74c178d86) (w 0x296a47bc3b101be 0x13c45ca4c198c0e 0x259e1258966972b 0x282a0a0c1410cad))) (q (q (w 0x5741234a0b843a 0x2d061218b40848f 0x11aa4d9c47b1365 0x484003446b88f6) (w 0x2d7e0ae8b5e800f 0x15da28cc46f0a31 0x4d40df45778242 0x2c661708b18837f)) (q (w 0x29120e5c1cb02cd 0x13bc5ca4a45818a 0x18042b18292972b 0x307638587789837) (w 0x1d2e3a584070e9d 0x1a2a440c8810d81 0x139c3f34c1f8072 0x2c5c3744c218fda))))) (q (q (q (q (w 0x1fa427387e2962f 0x1f0c276878c9847 0x309e276879a984b 0x30a601c84ed0d05) (w 0x4a433f811d0dc1 0x1f2c20387ac823b 0x1d5c27387548253 0x1b1427386c68f5b)) (q (w 0x1ed427387b69857 0x7960b981e4985b 0x1a12617c0390d05 0x10fc3da4c318072) (w 0x30d606082929867 0x111c5a64c378566 0x266431c89da969b 0x13a43c94c398762))) (q (q (w 0x309e61387e69877 0x22c45a884071719 0x1d2e3a5875a96a3 0x1d2461ec0390ce5) (w 0x310622087ba987f 0x7aa621c4eb002d 0x2f6c36b4c45804e 0x4e433a4c4797b2)) (q (w 0x11c450581ac8273 0x54a624c223139e 0xb6c4b74c4b87da 0x36453342db887e) (w 0x313e12d81ee989b 0x1aba628c09102a5 0xcda629c0dd01ae 0x10dc21a83970872)))) (q (w 0x4e609c8696866f 0xffc20383f902a5 0x234097869698ab 0x46406881150d6e) (w 0x209e41386d698af 0x109c21283c11459 0x783 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1805979736741134342),(3,2535548817783202240660741470543901),(6,846849518089030855946956030024),(11,1425454),(13,1490998),(24,7563957791726800871560),(37,4464548965583463874585),(43,12215115830),(46,133055538471123),(47,34456821090472030252523526),(51,123615100291544634567647238),(56,65289927187904618030137497),(78,1540314091594899538),(80,11806479223652350337056),(89,55616786528941771532173456),(93,65288746528717261354746001),(102,122407096840672632358789126),(103,222849156487367541195838472198),(116,13893157009),(119,309514329630138465305336471574),(123,1697892797673570336),(134,716157013416132753),(135,87971601817750),(141,10551785325185745502233),(142,86871888756769),(148,117656066662489),(156,684626314707599393),(160,10671595665),(168,11806208971938969419793),(169,1753174),(172,14905419600110310195234),(173,8486475169637500305608),(181,11437526291494759424041),(184,10847144907794660253719),(186,127005405601961),(189,1040455772025569454),(190,8929260061856581927062),(199,8375664084311025746090),(201,133604488495134),(204,1040440377856114857),(208,1342130966160048171),(211,129207784300717),(214,133605830852786),(223,4612122915974116999197),(226,128655074705455),(229,1067478468093370536),(231,129206173704365),(232,129206173802669),(236,401447),(242,824255500577489065),(254,247603725700719154157431570448),(260,936843840987570321),(263,129207314800785),(267,1026942225236975816),(268,11289920813158069854226),(269,26296202859679909463449626),(275,8929066404873313271962),(276,8929264565456276480169),(278,52174511276858908223245567086349860904),(282,4612122915974116933661),(283,114859759342597481028821024),(287,846779546430947477),(288,1103507265045233832),(291,6973684499365963677840),(292,16443408573),(299,6936818046562217615533),(300,102266997989527),(303,103916131229862),(305,69823878640316744065187990),(309,123617129618052973334986786),(315,11806208973589042167833),(320,2129900615736198756450881027457048),(333,842273747780321437),(355,129207314800721),(364,1282437145588709876344517400990511179273355296),(365,37783211944481459865616416),(366,14794739153262386675778),(375,3579060206902842753046),(376,258939178936379207570420014674497476082149824294764550),(378,12766079194713517867079),(386,127008761258150),(395,8412710711340798935190),(396,128107534688406),(397,1094495120404390089),(398,127007620407462),(399,1094503917571219657),(400,12765583798204147130397),(401,117269494144196338226946082),(405,1486246156383649867),(406,128658297241686),(409,37781330205425513064038426),(411,542278793642921171429886263318),(423,10884029392041627942946),(425,4422075381112908588264470503219222),(452,1026937277300465809),(454,126458200187082),(456,125358554357905),(457,3732416480631746550397719739105311),(460,1089973926376063130),(463,1666430276136091730),(464,114363102134431),(466,7505328435577908255056601729613842),(467,15772278929),(468,12470512453668838203410),(474,133055739773139),(480,57491484122094753617131021208209915930),(483,100065759207481),(494,29319845686869884500394006),(498,15839617250),(504,1026940026482221263),(513,122408203798455938494070850),(525,119311374639304),(526,1040450275608510671),(551,2028478672963555933725056765018140),(555,14832844956),(556,100616052662425),(564,194620672491619),(565,32947139636544433371283490),(566,1621353595046060072),(568,15705358563),(569,16242229475),(570,16242262243),(580,129205167054887),(584,13651113095330674655303),(586,133606502392039),(587,129206509478058),(588,12987052816778589241376),(589,128106460790951),(593,1040455769877454919),(599,1621353597059530792),(602,102816284008621),(604,932347939149701290),(607,36574286124867380446691360),(608,7708172341677700124820318760296474),(609,8670960626971927077021),(610,102266796662953),(611,13892198471),(612,1666447868389384290),(613,129208053096635),(623,4021867631413712748587),(626,130307833176236),(633,129207784661199),(634,117657945710681),(646,10670530583),(650,1418702609883824188),(652,1099011915513651410),(658,13872496542212319518776),(662,36272091640008663909163026),(663,13724936101522781667380),(665,16443408564),(666,15772278865),(672,8357145076113027251948350610014240),(677,8458074324795364698291946002014234),(678,1751936541212688390),(679,13651153631026661179442),(680,87421711761561),(681,1787965338231652358),(682,14315123789751604543522),(683,2312442300355490579888528234397714),(684,1823994135250616326),(685,1842008533760098310),(686,15089887040847405711394),(687,3449143),(688,3514655),(689,3547451),(690,37782916774058281973399612),(693,3350805),(695,3449113),(696,3514649),(697,3547417),(698,2329486767356351424437063343924869841002446768916767563810),(699,3579078226246335963158),(700,3416349),(701,120407194837145),(702,6715330998190666883126),(703,3383583),(706,12214599737),(707,129207784562893),(708,1445724207648178236),(709,1094498968896454834),(710,14794739135668052885538),(711,14499591248083033849922),(712,1040432130981044275),(713,12550791334),(714,11843327642267988451354),(715,129208120172751),(719,103366643802269),(720,106393995490237147035402272),(721,12987566287609920192544),(722,11806461196059701379097),(724,119854821285981),(725,1414224295198343194),(726,36574286084320138514137113),(728,8966158076695587512527),(730,3547447),(731,824246703410593945),(733,3383611),(734,3416379),(737,1062978719844098255),(738,133056746512539),(743,3547457),(744,3187043),(745,247613398103517356855681761286),(746,1765469334891249710),(747,113652309244507546731610189),(748,1819512530419695662),(749,14942313105852063088706),(750,15052993570294320398402),(751,3187015),(752,130307900268751),(753,3187019),(754,2711851),(755,3187027),(757,14564376781),(759,963220717485135060304172531784),(761,1032515441575152628765896966170),(762,3514711),(764,2842945),(765,13892198475),(767,3514715),(769,1044962122311065775),(770,12618090910408166268950),(774,16443408569),(775,15975673097578183352346),(777,111613048217754),(778,11585118278274758623261),(781,11437733493362508881970),(782,14351864157160289329175),(783,129205234262173),(784,1418702609883955260),(787,14020088512500852293692),(788,777500098112323837167787278395),(789,6937183316949163745137512682283054),(790,15705161775),(791,11806208973589243494429),(792,1837526928929177646),(793,2454431560583041301546289728946210),(794,14698537161),(795,12618090910408166268998),(796,133605831188693),(797,1099011913835569335),(798,3416435),(799,3449203),(803,27808651491857247890653210),(804,133605831123122),(807,309521584070535900715876286496),(808,123617277192009961460531234),(811,10738720925),(812,32040297801471359153487878),(814,2515308503280075497729613917339700),(815,309521584070576447957808676896),(819,129206576603341),(823,27808651550416138681237526),(829,15385102504420222361626),(840,13624410271),(841,10201014327),(846,114363102355634),(888,1562782060006162458),(893,129208119910575),(901,188022327369750),(902,117570471193471488694116358),(905,981863890114289680),(908,1950089428668301334),(909,133603280773303),(910,37783211994024354570240032),(911,981871586695684126),(912,262474119626695491017844785186),(915,549957784193497929607120731413282958934050),(920,14942159963120948469778),(933,117660227149882),(974,8043744286519219970071),(975,7896026205551489368087),(976,8458542304514273450104985848602655),(977,100615985504289),(981,66497856869815823421882521),(982,128658297012282),(1018,11806208974138395328529),(1019,125359158403281),(1020,13893189713),(1021,1089956879851757596),(1022,126453501255711),(1023,2629919),(1024,1445673074652561430),(1025,126454038577241),(1026,11437373169657520209951),(1027,10551947470165694996502),(1028,1950155949793017888),(1029,3449209),(1030,133056612122738),(1031,837722313356206107),(1032,1094503917638443206),(1033,1026940026482163865),(1034,284755528881373903497283764246),(1035,14698545359),(1036,36574286124865180886564896),(1037,12986944725439260139551),(1038,2892063),(1039,4464580488031405129753),(1040,2892091),(1041,819740898450939932),(1042,36574286084320138245832736),(1043,711654509541589025),(1044,1058466873409683663),(1045,13892149319),(1046,100615380738099),(1047,1094495670428688586),(1048,1040456872678252694),(1049,113813011112134),(1050,113813212455110),(1051,3547423),(1052,129758144512043),(1053,129205167055014),(1054,851283146058317978),(1055,86441553801713007995387935),(1056,13960339527),(1057,29319698112935438443741216),(1058,113253992882193),(1059,8412670174545569169553),(1060,14698537158),(1061,10604380193),(1062,113812742340767),(1063,118209782210714),(1064,11437526296992653131814),(1065,11806479192865622130736),(1066,127000640020519),(1067,118211393167510),(1068,1035953272849572039),(1069,11745468586),(1070,15772016813),(1071,1022601344229814078840305811543),(1072,2629947),(1073,309514328670813196232205615135),(1074,129206173687978),(1075,118208238706841),(1076,1094477526137757862),(1077,15772434607),(1078,130307833028780),(1079,3514721),(1080,2892097),(1081,1445708812874547232),(1082,3121473),(1083,103366643802266),(1084,3383643),(1085,1589821252104241226),(1086,128656686366774),(1087,2580767),(1088,386275075653531635507761176635),(1089,29319845686888028321480733),(1090,1040449725382910154),(1091,3383607),(1092,36574286156372784414244886),(1093,36574286084320138514333728),(1094,2629943),(1095,19647073926779507122053142),(1096,1414228693312036890),(1097,2810167),(1098,1292563883072208918),(1099,3449175),(1100,2810143),(1101,26599578080272879938953242),(1102,3383639),(1103,1026942225773822109),(1104,2547999),(1105,11812593837),(1106,113260301385745),(1107,1040432131183337622),(1108,117659958714422),(1109,2892119),(1110,3416445),(1111,12550668447),(1112,963869287847886934),(1113,14315123807345938333762),(1114,98967590600828),(1115,262473513392659557448776220706),(1116,1860035030454681622),(1117,120960977592474),(1118,16309330098),(1119,12617998514),(1120,29319845722916825407553568),(1121,12550660246),(1122,1062978718233223343),(1123,18136064262251954405949466),(1124,18136064257745605194104854),(1125,1094504467595583658),(1126,127005875372207),(1127,3416411),(1128,2842967),(1129,1094503917571162290),(1130,127008023118031),(1131,96718677547955175890878481),(1132,120960977617103),(1133,1044962120432017583),(1134,127005875364010),(1135,127007217606831),(1136,7896143326083057901743),(1137,126457662914590),(1138,8929260079443331440723),(1139,128656686170142),(1140,85766269542459),(1141,8929061886975671803965),(1142,1058448728716075162),(1143,1053928081825734717),(1144,13824950319),(1145,13825851456),(1146,96718529974000387191210001),(1147,1094495120403980438),(1148,12550799535),(1149,309521584070549411513952895005),(1150,309514329630174497402702397472),(1151,15704260655),(1152,15704899680),(1153,14631010397),(1154,11806208971939372072977),(1155,11745411121),(1156,544759813427198308464242081834),(1157,792727553399988360),(1158,3383667),(1159,3039553),(1160,716158662750707862),(1161,968361341596418201),(1162,995399433578709153),(1163,37783211921949166198521888),(1164,2332704912893443004169322554933270),(1165,3039543),(1166,102816753819802),(1167,19647258443769736931311642),(1168,14698152095),(1169,1693481561117065272),(1170,13872496542762679066649),(1171,86869271273502),(1172,128649974456375),(1173,121510196510876),(1174,83567246254135),(1175,1445688469694529562),(1176,1053944579064004651),(1177,129758144315567),(1178,6863008486290155315225),(1179,86871083286575),(1180,125358554357967),(1181,10671570967),(1182,3121467),(1183,87421711761553),(1184,15772278982),(1185,15772434587),(1186,1441204661075181600),(1187,11812519982),(1188,1589837195895308344),(1189,11744403495),(1190,129205167063215),(1191,711635265403674654),(1192,13651108582383788974135),(1193,79171280035871),(1194,86871083057199),(1195,13893157041),(1196,12685009069),(1197,11745444009),(1198,11585073225236054728730),(1199,37782916796570231252451357),(1200,927808051544481870),(1201,1058466323049865370),(1202,1396207697464320022),(1203,711652309847171095),(1204,309514329630138468605683433504),(1205,1094495120404332698),(1206,127008023109834),(1207,14020088509750865256508),(1208,8412710711340798976150),(1209,118211393175753),(1210,11812593819),(1211,1094503917571096746),(1212,12618009843415447429145),(1213,13872496542762007986201),(1214,13960339611),(1215,15772016806),(1216,1035928531555958934),(1217,1094477526070509718),(1218,1094477526070542490),(1219,129207784300714),(1220,13318999627365622546498),(1221,7600761188634916823101),(1222,14430101705),(1223,8966144560948835467414),(1224,11745411217),(1225,133056142303399),(1226,2842911),(1227,73450729886136926427529384),(1228,14765744338),(1229,11806479192865420607517),(1230,1544788004408262688),(1231,29319698144468883111936022),(1232,27808651491856696322809878),(1233,134702725243050),(1234,29319698112917294823981078),(1235,10551803340134145040406),(1236,1040449725517127830),(1237,12765709902292852490266),(1238,1711502556964552764),(1239,1562802403186245664),(1240,29319845736440270149648410),(1241,32947139672586426409041964),(1242,14020088505352482938909),(1243,118208171548817),(1244,126458200187035),(1245,63140865388218089759925032312006836290),(1246,1099011914909311159),(1247,102815075917981),(1248,133605897502799),(1249,309517654212968340240143351840),(1250,11812593707),(1251,6973711533609856630940),(1252,13825212463),(1253,1765468785135386664),(1254,126456051654710),(1255,1094503914618151066),(1256,127008761045161),(1257,127008761110697),(1258,12987052816778052313120),(1259,1040450275608436886),(1260,10551929453568162258970),(1261,133605831114962),(1262,15201049472916720943136),(1263,1589839395724034140),(1264,8560329705972183711912),(1265,259998239548003133278107533346),(1266,87421510402081),(1267,297140974714950986839901093940),(1268,1062975969454014511),(1269,129205167079578),(1270,1855551773738893404),(1271,117659421843502),(1272,10671570977),(1273,1058466323519676623),(1274,1089973376687325334),(1275,534850550051423518200377278608),(1276,32947139645564276338475014),(1277,79173159084063),(1278,3039579),(1279,8966176092744169717970),(1280,1026942225639629000),(1281,824256049930616982),(1282,1026919682966642856),(1283,819723859510845494),(1284,15369683150),(1285,8966135536155247419546),(1286,15772287183),(1287,12765561280205473407007),(1288,15906726095),(1289,29319845722928921377816598),(1290,927841589400092719),(1291,102816485294234),(1292,15772278989),(1293,29319845722916825407553565),(1294,13893189777),(1295,129205167055017),(1296,1094504467595583690),(1297,113652309244507546731610184),(1298,1094503917571203273),(1299,972895731106177177),(1300,1666456664415027250),(1301,1089950282311917599),(1303,8929206035155875651785),(1304,6715425585332478287929),(1305,15436726319),(1306,127008761372873),(1307,11806479192865622130720),(1308,1044962121573015718),(1309,846853145309220565352855535686),(1310,11806479192865622065184),(1311,13651153631026661310546),(1312,129207382007962),(1313,129207382007965),(1314,29319808829438023770046493),(1315,113257751109663),(1316,133605831155925),(1317,916177787583101432530488442964),(1318,129758144315435),(1319,129207784661197),(1320,120960977551517),(1321,8412701700842472407194),(1322,927841588460568607),(1323,1094478076094898330),(1324,9003105606939157643476),(1325,106393515834328600525152288),(1326,8523422702080295076047),(1327,129207314809039),(1328,1044962122311327951),(1329,1103511116020621519),(1330,1058472920723677391),(1331,8412701696994047139994),(1332,1058460275534569670),(1333,114852565094406981989965883),(1334,11745443985),(1335,1058449279075868826),(1336,130306155077802),(1337,1094503917571219669),(1338,13892968603),(1339,126456052441258),(1340,129208052793519),(1341,12214255646),(1342,14027186342),(1343,14020088509751536091179),(1344,119861331779735),(1345,29319845736440270149992480),(1346,515045625596097268704669745178),(1347,927820696397815889),(1348,1040428282691272873),(1349,11745443879),(1350,86871083286607),(1351,571996609764109550677930729494),(1352,69823878784448976383066262),(1353,103915862720668),(1354,103915862761628),(1355,6899906538517858304151),(1356,1026941125456904346),(1357,1094498968359354550),(1358,11745411227),(1359,1035946125889749142),(1360,8966135553749580988598),(1361,1089973926376104090),(1362,11745443889),(1363,11806704430571753766944),(1364,1040432681274695830),(1365,125359024103578),(1366,968388282986971311),(1367,11806208973588706598929),(1368,130306960687260),(1369,1040455773166624934),(1370,8523413693780991590574),(1371,129206643671210),(1372,111829918476942290041921591),(1373,11437499272096421175334),(1374,125908511481958),(1375,1044962121573064870),(1376,8154370701173644828826),(1377,309519770017737215563647942678),(1378,113259362123823),(1379,13651396827605965365330),(1380,118210788769881),(1381,8929210537655118815386),(1382,11585118260682304167978),(1383,129207784546474),(1384,113260302041135),(1385,113260301647919),(1386,12617969311018801094687),(1387,120406858768467),(1388,7600896314770914394139),(1389,12987070831177165439005),(1390,129207784284330),(1391,113261375897744),(1392,113260301385775),(1393,1346612574749343750),(1394,1089970077414260850),(1395,299616249703458678613349761050),(1396,103366643761311),(1397,810742502202261534),(1398,98967590600768),(1399,133605830893746),(1400,13688047119174080364604),(1401,12416573609),(1402,11745468582),(1403,102816082665626),(1404,1040455773099507878),(1405,1094503917571063974),(1406,1094503917638443174),(1407,102816753819818),(1408,121510666354899),(1409,119857237205085),(1410,87421577068602),(1411,702645111263797276),(1412,981868288160776281),(1413,981886983817895994),(1414,309521584070576447957808644128),(1415,37782510941183411468107802),(1416,544750442739634438176733528204),(1417,986391685037899935),(1418,1089984367642452046),(1419,1053942929327112222),(1420,117112015798416),(1421,8966144564796388343986),(1422,990912328639144093),(1423,113259361722399),(1424,129206509478086),(1425,10201276503),(1426,73450914556265487358607560),(1427,5829855740962542395422),(1428,1094498966547349654),(1429,14362542169),(1430,1089954680358510679),(1431,96768767647783),(1432,15772025007),(1433,1058472916629209118),(1434,1058471271456170138),(1435,7600761199081552486428),(1436,8412539555311223431340),(1437,14698143894),(1438,26599578125317124697358358),(1439,1035941172315086919),(1440,103916131229846),(1441,8486475169637231820950),(1442,73448995856160252103032896),(1443,126458200187051),(1444,702614872478982169),(1445,215421213946507966182341214239),(1446,114852565094406981922807837),(1447,129207314800841),(1448,963869287847886937),(1449,129208053055695),(1450,128653061644312),(1451,128106997825713),(1452,53332555817024),(1453,968375087236792473),(1454,1094498966815842487),(1455,8966171564952333508777),(1456,1089970077414260853),(1457,124806650757288),(1458,8412557571359201657000),(1459,1099011914909573335),(1460,1089950282311655455),(1461,8929282591400865906855),(1462,129207314825403),(1463,100617126535337),(1464,1040432681274720431),(1465,13960339627),(1466,1040418382992457758),(1467,11437499272096421175318),(1468,133605361377451),(1469,1053941280395296874),(1470,927840490828922958),(1471,15705358383),(1472,981870484633411611),(1473,3039519),(1474,1035927981665935528),(1475,963870386016215063),(1476,711654509138894875),(1477,6862891406993494630427),(1478,98967590600800),(1479,1035926881885814886),(1480,1053929183887835183),(1481,11437373169657520111647),(1482,599233709218315781083935137824),(1483,11806208974138932191257),(1484,129207784317098),(1485,777516413555760094553181634604),(1486,15369650290),(1487,819734301381173264),(1488,129758144454826),(1489,122408351372412926619615298),(1490,927843788423381039),(1491,837748699420811295),(1492,711631420401696798),(1493,8043708243427744768027),(1494,37782289463144991374442527),(1495,206716307021912),(1496,123315045737123898500644930),(1497,129207784661162),(1498,968375087236587571),(1499,240186664156269352916145717279),(1500,103366643785882),(1501,127008761110703),(1502,7674750846159474008204),(1503,66196547657538609962229900),(1504,1094492919233421465),(1505,936836693960564872),(1506,702640713217089569),(1507,113643491624268673533354039),(1508,62266653421680964301078556),(1509,927841584031473721),(1510,65289853400915678606860438),(1511,7600761173241754034209),(1512,111829881506892948957519927),(1513,1053962166686457949),(1514,1053921484755820575),(1515,86867861430289),(1516,83569393541151),(1517,711652310518341665),(1518,927825092632322126),(1519,981883686357368922),(1520,837753100084912186),(1521,995408229000495244),(1522,1094503917571096749),(1523,83571206004825),(1524,85769960824925),(1525,927827291655610446),(1526,106393072833217414472335392),(1527,106393072869272050417229856),(1528,113253993013279),(1529,8966153572544257908890),(1530,284753715345052498618726211606),(1531,40213812366476442465755947555378282528),(1532,981886981669904411),(1533,121510666338513),(1534,708167595791243854139286085654),(1535,127008291610831),(1536,990912328639266973),(1537,8929151952371149709393),(1538,1040450275608486038),(1539,129207784521915),(1540,113260301246494),(1541,126454440779806),(1542,8043618117555973234715),(1543,309521584070576445756839034909),(1544,126454038126616),(1545,113259362320415),(1546,86446239585456102966550550),(1547,810742502202245148),(1548,124527403128548038145744928),(1549,1562782060006227994),(1550,188030850195478),(1551,79173159346207),(1552,15705358460),(1553,133056612319346),(1554,15436726368),(1555,15436726396),(1556,126453501517855),(1557,128658296766492),(1558,128658297274458),(1559,1035907085978165279),(1560,1053921484756082719),(1561,8486484127351483146333),(1562,11584825526706189361181),(1563,11585118260681968443421),(1564,133605831172311),(1565,126457662496870),(1566,837748700830187551),(1567,927843787483856927),(1568,981850695974756381),(1569,1425515),(1570,13624541359),(1571,86871619936289),(1572,1094501165839081626),(1573,1540348726211035158),(1574,1026941125121343645),(1575,824257149844930711),(1576,100615582834774),(1577,102814739316764),(1578,945838393240854617),(1579,6752224488537109037089)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568064,get4 s2568064 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568064 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c5f088071611 0x2cc2516c0730122 0x6cc5d94c5983e2 0x4d409586ae9767) (w 0x4ac36d4827904e 0x4ac3734c5b8ec2 0x4ec3464c5d8eda 0x1e8c62b80d1026a)) (q (w 0x7c430786108f47 0x21e419889dc8c1f 0xeb417b842505d6 0x27761fc83fb072e) (w 0x312a62bc4e70edd 0x181c1bb889d05da 0x2cac0a58461071e 0x44c08b8073011a))) (q (q (w 0x1184455862a9897 0x312c5ca89ef0e2a 0x29b4046814a8c57 0x1c560d788c30226) (w 0x1c546248b030c55 0xa8456e8a928c57 0x11cc31581b50546 0x4fc2db462b9892)) (q (w 0x1c565bf80168b6f 0x1c540d78a971185 0xbce17987969187 0xfac1f6860511ca) (w 0x1cc3038153113a 0x230c5a9811714b6 0x18ac2db8b2b0282 0x8045ef48c39892)))) (q (q (q (w 0x6bc47c895b0536 0x27be277871691cb 0x18ac46187b511ca 0x139c5a986e88c57) (w 0x13b436d88c38dce 0x2d0a315c62b0dce 0x23961db82e1079e 0x1b4637384ef0da1)) (q (w 0x261c549c4e70dd1 0x11cc37386d1035e 0x2a4a368c62b109e 0x213c37386d1139e) (w 0x2b744e3462b8c56 0x1b460da82a30542 0xcb24c3cc570ed9 0x30ac22080c315ce))) (q (q (w 0x312423986d11846 0x1e542738792938f 0xbb4193836b06f2 0x227443c86370846) (w 0xdae1ce84610c0e 0x101c1b5843f1841 0x3124196cc23065a 0x2b9e5198016952f)) (q (w 0xa6c241816712b6 0x6d42678b5315ba 0x11cc31589c7152e 0x13b43c549c79892) (w 0x271c3da8c2d16a6 0x8041c38032938f 0xc9c1ba802914da 0x21e454f842711f2))))) (q (q (q (q (w 0x26c43038073072e 0x11040d784610aee 0x23ec3f640338186 0x15de27388f903e2) (w 0x641ea81470169 0x256c51783b714da 0x13a4048879307f2 0x261c2bb87e11006)) (q (w 0x308c615803307fe 0x4143688715035e 0xce23989c70c56 0x256c05ac20102cd) (w 0x6bc27387d311f2 0x256c1008b8e8aef 0x6bc14d857711f2 0x2b9a019c0330e2a))) (q (q (w 0x135419e8b9903d6 0x31242398033036a 0xa6e27787b48067 0xcf43c545778066) (w 0x6bc61684ed09aa 0x1ed423985770e2e 0x273c61645778066 0x2c32019c0330aee)) (q (w 0x15de6108c23087e 0x1ed2315c4ef0fcd 0xbcc3f146d193de 0x28b2179c60507da) (w 0x2d4c3c946058126 0x5c38bc4ef09e2 0x23964728a9e9363 0x1f9c0498bad0dcd)))) (q (q (q (w 0x1db43aa801702fa 0x5c38a89b109de 0x9f40a8417d8066 0x15de13f857682a3) (w 0x15dc35249b18d4e 0x261c04889b109ce 0x7c447e8c208aef 0x29aa4d8cb7303d6)) (q (w 0x182445687ed17a6 0x139c4d8837b08ca 0x10fc291854a938f 0x11943048c21055a) (w 0x271c3f089b106f6 0x23944fa8b170196 0x5f4196884f0aee 0x308c4c380330f5a))) (q (q (w 0x2e414281668a97 0x29b40f580190402 0xe3c14289f68033 0x640d28b7302ce) (w 0x27d41db83d502e6 0x24400cc85718aa 0x13b43e986a70f2a 0x5ce20983ff09ce)) (q (w 0x13a404880190f25 0x5cc3e787e11006 0xcc196854b07fe 0x32c178401982fa) (w 0x13b43a487970df2 0x5cc6178bf682e7 0x1cc08b88e3010e 0x21e44058baf05e6)))))) (q (q (q (q (q (w 0x2fb4303860b113a 0x12dc0a9840716a6 0xdd453884d082e7 0xd4a178c1b3067a) (w 0xbce04888e31852 0x213c17888e500e6 0x640d98a6d02e6 0x66019847302fa)) (q (w 0x22da0b9c84f0dcd 0x704116814f097a 0x15240508baf04fa 0x158c456880b0596) (w 0x182c47e82ad0b9e 0x11844c386110c12 0xcb6610817d887e 0xcb21a9c24b080e))) (q (q (w 0x139c353432d83a6 0x32c4ee44d19006 0x13a43e786e70f26 0x27743ca454b89ce) (w 0x1f4c37484ed0196 0x1344048854b0fc2 0x104c1ff884f087e 0xd4c0a9832d1842)) (q (w 0x74c284824b0f5a 0xcb600c80330e2a 0x5c1a9c4ef0ea9 0x75c0fa822c8a97) (w 0xab451e82cb03e6 0x1f343b685cf0ac6 0x10fc23084ef0c22 0x1db45d681728aef)))) (q (q (q (w 0x15dc203815309de 0x152c00b85090496 0x5a0b9c0330032 0x134a0b9c1730c56) (w 0xcf4598837509fa 0x13b43a444fd8366 0x215e27e87cd8eaa 0x1d844d8cc5911f9)) (q (w 0x26c43f349c78f36 0x26c64e384ed0eda 0x1a6a4e3c20516dd 0x2f0440189cf89da) (w 0x26c4203841302a6 0x21ac5b184fd10ae 0xcb40b989c710ba 0x1e2a00cc0330032))) (q (q (w 0x1ed461684ed05e2 0xce14d801708e6 0x1e2a0b9c20503c9 0x1ed461684ed09fa) (w 0x2b2a00cc0190da2 0x1f8a0f2cb13004e 0x139c5c7429b89de 0x3082196caf716f6)) (q (w 0xcb242bcc230cbe 0x271c0d782a3043a 0xcb600c84cb0e2a 0x197a4d8c4ef0ed9) (w 0xcfc21b49ef855a 0x13c454c879293ef 0xcfc266848309de 0x6400b847316fe))))) (q (q (q (q (w 0x135c21c871c945b 0x261a38ec4cd086a 0x1e52517c47310d6 0x29ae27384ed0676) (w 0x1f84274833b0f25 0x215c21c843514d6 0x215e61087ad055a 0x1c72535c3810ce5)) (q (w 0x1e5a38ec523067e 0x1c743f184ed05e2 0x1c76517885708e6 0x1f7c2768b350f35) (w 0x28bc42b871d0fce 0xdd41d589388e3b 0x13b43e98795071a 0x1c74516485789ce))) (q (q (w 0x1e4a38ec019065a 0x1f8442c84e906ea 0x2d6a42cc8570f9e 0x171c142890d158e) (w 0x8041718a3d02ce 0xcec0f5830103e2 0xeac42c89c7004e 0x24462a83fb072e)) (q (w 0x1eb46118c2109a2 0x101c20981531766 0x28b4517871d07fe 0xcb619684730032) (w 0xa5238ec93906ed 0xcfc5bf48598556 0x2745944a2d802e 0x59c2e3821f113a)))) (q (q (q (w 0x30840f88201147a 0x1f345048471130e 0x9c19d833f03d6 0x101c5168153138e) (w 0xe5c1d88c4902a6 0x641968433086a 0xce44b58b52813b 0x13bc2788b7f0f26)) (q (w 0x282600c832d002e 0x3084516c1f11479 0xcfc0f587cd130e 0x18442e780270676) (w 0x10dc21c8c4908c2 0x2442684a2f8032 0x104c4fb8c5502a6 0x27de00c8a2f080e))) (q (q (w 0x215c517cc3b0fc1 0x1524156869690af 0x134c13084d7050a 0x21ac0d98b630a2e) (w 0x2cfc03c885710ba 0xbb41bc87cd0326 0x45c44e88ad07ce 0x118403986070c12)) (q (w 0x54c4e38407066e 0x27dc1cb83b10856 0x27421c8c491412 0xdca00cc019065a) (w 0x23ec615409d9272 0x261c6168c231842 0x8c06b81eb03e2 0x308a196c7150032))))))) (q (q (q (q (q (q (w 0xcc610843f06d6 0x24c179403382a6 0xcc53a88e500e6 0x8c38a8a6d065a) (w 0x15fc60c40338032 0x29d447286050122 0xcc203841302a6 0x1c5400c802314da)) (q (w 0xdec4be4033865a 0x261c11a8c2a85e7 0x5c0f581f11842 0xcb601180d916fe) (w 0x245c0a3826700e1 0x148c156844d14da 0x261c61584d1002e 0x2dfc6118c210f5a))) (q (q (w 0x104c01180df01b2 0xcb41ff840702a6 0xce00c803301c6 0xcc23989430031) (w 0x139c27687948067 0x2a4c3734071945e 0x8c4d181ac865b 0xcc00c8223137a)) (q (w 0x26e4038436b88e2 0x5f43d644d18032 0x2f9a0becc2d1842 0x25a228bc8b51782) (w 0x1eb44c3807105e6 0x7c40be8517185a 0x8c4e381eb10b6 0x134428480190496)))) (q (q (q (w 0xdac019871503a6 0x5f461c84d082fb 0x265a0bec03308e2 0x744161815d15fe) (w 0x9401180d7117e 0x15dc31542f38446 0x101c368854b06d7 0x92c179801702a6)) (q (w 0xcc0be85090032 0xdae125836a89a3 0x1e4c048843f13b9 0x13bc27888030fce) (w 0x1b442a5836b07fe 0x142405f894308fe 0x5f426882f3002e 0x2192179c0190066))) (q (q (w 0xbcc1b5c0250046 0x56a179c17d0032 0x116c17083d70bc2 0x138438b83b1085e) (w 0x9401180d909a6 0xcc0be8019002e 0x640be836b05e6 0x4f409d86688033)) (q (w 0x5f62778c5c8067 0xbce00c801713e2 0xbce17987a30031 0x5a22dc0d7104d) (w 0x5f600c82f302fa 0x1c2179c63908a9 0xac598804d071e 0x212c10388270232))))) (q (q (q (q (w 0x134600c89f102fa 0x2f1435b81330ce9 0x145e00a83028267 0x212c2a5c20712e9) (w 0x5f400c84d10f46 0x1b94095876a8033 0x1e645a987ea82fb 0x1f9442784ed09ce)) (q (w 0x213c0f244d18032 0x15de27387ea83cb 0x291c2f0c3a716fd 0x134437680370d12) (w 0x134600c87250032 0x1e82302c38f102d 0x1faa368c5bd055a 0x13b4273879909fa))) (q (q (w 0x134600c87e509a2 0xa4a38bc4ef0fc9 0x17342e082cb105a 0x1e4e0d782a28e4b) (w 0xa23d1c0e31595 0x37c45d482d81ae 0x21960498b3a90af 0x22ee19a80e30869)) (q (w 0x10724b4c59708e9 0x2fc4ae4997875a 0x1e8e19d87a293bb 0x26a23cfc9670f3d) (w 0xcf4442496780e6 0xae4291891693ef 0x28be06f8a409413 0x2a6a520c1af14ed)))) (q (q (q (w 0x1962523c15b08de 0x1a4c395465985ae 0x29c61ab83408d27 0x12a549c0cb0849) (w 0x1fac3538a97855a 0x2fea563c7c50ede 0x316c3c64acb9632 0x1f14095876e95ff)) (q (w 0x2c4e0958764961b 0x1eec3b28a970d3d 0x4f43424a978f5e 0x2c4e58986de9633) (w 0x2a3a594cb0d0dd1 0x1dc4004b3f84ea 0xb8422a4b43972e 0x4fc43342df85be))) (q (q (w 0x1e64025869b16df 0x10e43c68761055a 0x2c643e24b9588ae 0x2e5e5b784569633) (w 0x10e45cb84e9158d 0x4dc33f4ac7972a 0x219c019c0330d42 0x18b400b4b958232)) (q (w 0x2f7e274876e9733 0x11541af84950601 0x24c1fc83fb07a2 0x2fbc6124bed85be) (w 0x17341af886f092a 0xf1c1e88a3708aa 0x2e5c54b8bed148e 0x50416f82890872)))))) (q (q (q (q (q (w 0x2e5254bcac708ae 0x2a5e22b8a970282 0x12545cac4ed0ed9 0x291c1e8845506be) (w 0x2b1c54b876117da 0x1e6a54bc2df0512 0x27042664ac789d2 0xf4410b845506be)) (q (w 0x2b1c3f68bed148e 0x1e6c3ef82df0512 0x2f7c3b04217952e 0x1edc274878a8fbf) (w 0x291e2e48a369383 0x2a5e3c68bcb0da2 0x2332563c4e91861 0x158c1164b97840e))) (q (q (w 0x2c4e58987ae845b 0x1fac3688271148d 0x2a5c27487c50e7a 0x18b400b8071119a) (w 0x11bc1af82f2948f 0x224428e42f3892a 0x19941e883db0ac6 0x135c1af854908aa)) (q (w 0x2e543b048918872 0x1e2c27687b4952f 0x32c3788a92972b 0x1724368878c8de3) (w 0x7c41038a3d158e 0x1b463168017148e 0x1b4457f84e91619 0x134a368c1930fbe)))) (q (q (q (w 0x1154448819b06ae 0xe5c1e882ad0de2 0x1b44179815b152e 0xb7c21c81930196) (w 0xbcc3da4217842e 0x1e2c27484ed0f6e 0x13a43f64217842e 0x13b43f346f18f36)) (q (w 0x1e6c378889185e6 0x5b41294217842e 0x16f43d04a4784e6 0x2f7e32d896e8f43) (w 0x1b445f6c13f0cad 0xf5c20f82f308ae 0xbcc4e0821705be 0x2fbe0d980168da3))) (q (q (w 0xd5c1af8a3309a6 0x85c1eb845500e2 0x26bc50746d18da2 0x2dbc37749af8256) (w 0x1e6c3f68329135e 0x22443de87cb0eea 0x1e6c1ff8439083e 0x85c1eb82df08ae)) (q (w 0x47c37042178da2 0xca641387670d82 0x107e3c684e90f89 0x1552368c8950211) (w 0x4e43b3489184f2 0x2f3c3b041398066 0x1e4427487d2912b 0x2f3e1e382ce935f))))) (q (q (q (q (w 0x1d5a4c5c98b0f35 0x6bc5fbc74909d2 0x29c410b8b990052 0x3c622b80f501e2) (w 0x3d611081a302cd 0xa7a0d1c21717ed 0x2f2207ac2a101ea 0x12cc06b80f5057e)) (q (w 0x81428340f581ce 0xaf415f84e516fa 0x115c56580f50b3e 0x26fc0c98ac7135e) (w 0x3c622b80f10346 0x2f2407ac4e916f5 0xafc15e80e702ea 0x68c07882070b3e))) (q (q (w 0x244a078cb9908ae 0x3c403841a381a6 0x3c417987cc81e3 0x13c400b4217842e) (w 0xd7c1ab88c489cb 0xf441eb815a86af 0x85c1ab8ae682b7 0x3c4179815b08aa)) (q (w 0x4ac37640f185be 0x4ac369415b8f92 0x2c543cc42178e6a 0x1e6427487ea85bf) (w 0x2d3449e861485e7 0xa4c49e862686af 0x23161b4846287af 0xdb421388790c0e)))) (q (q (q (w 0x99c106891e9227 0x247e0bc8aa904ca 0x1b4a49ec1eb002d 0x23223cfcb870f3e) (w 0x10400b48c98566 0x29c60628646935f 0x109244cc89907dd 0x2e2a563c581119e)) (q (w 0x5a565c109100e 0xac07d4ae7806e 0x2d364388464962b 0x174a515c2071455) (w 0x174a030c3bf00c2 0x1fba1dfc3cb00a6 0x2d3448245d384fa 0x2e1e60287a896f7))) (q (q (w 0x1d405180530211 0x1b41c8804880a7 0x50434340758152 0x4d409e86eb0d92) (w 0x1fdc05e40a98256 0x2a43b840bd81f6 0x1a1c01d87228153 0x27ae06e89ea8077)) (q (w 0x2b92054c0a90f8d 0x10fc2114b8b850a 0x17ce2f986089793 0x313a5fdc0390dad) (w 0x10fc3b34c19835e 0x256c57b81669853 0x233c2114c2f835e 0x5e42534c318be2)))))))) (q (q (q (q (q (q (q (w 0x140628084a0894f 0x10a254aca9503d5 0x21740b34995932a 0x30e64c8801690bb) (w 0x1caa61dc1ef002d 0xa52624c69700fa 0x1a4a625c1c3037a 0x9c1b043c7878e)) (q (w 0x84c463401f803e 0x231e30180168d27 0x1d32627c39d0849 0x2d0a565cc151596) (w 0x6c45534b438246 0x2f2e5e58760954f 0x6824a5c94b052d 0x6ec1a3832b0bca))) (q (q (w 0xa5c1498a930852 0x190c32085630bfe 0x11820ddc0cb0a26 0x8bc2ab4347887e) (w 0x17962208426845f 0x186a4f1c18913c5 0x227c261461b841a 0xf7e22b83de8987)) (q (w 0x115e2a484bb084d 0x204423783151635 0x2ddc29b8ab89023 0x18042da808915aa) (w 0xe742fe863f112e 0xa5426b8a4c9637 0x1772526c2b3136a 0x119260ac401080a)))) (q (q (q (w 0x3142f24c578812 0x7e40fd88908bcb 0x22ca448c2cd0596 0x18ba62cc383070a) (w 0x20041654c5b823e 0x191e15686469003 0x30c631b839d1861 0x317e3ad82710e89)) (q (w 0x31125eccbd90ecd 0x2ab4530896d0a06 0x6d41134c618126 0x29fc148422793d6) (w 0x30da4f5c5bd115a 0x814544487f90fe 0xfb44498b7694ff 0x28da631c07d186f))) (q (q (w 0x2512632cb77111a 0x221c43785c708ca 0xef41d449458b66 0xfb21dec3ed07de) (w 0x20c43d44c6786de 0x31ae44c810898d3 0x1fba636c2a702b1 0x2246344c6f84e2)) (q (w 0xfaa634c7d700e6 0x297c3a4499d933a 0x2d365a685a498e3 0x267a574c1b515d1) (w 0xde4639c37b05da 0xa1410e826098eb 0x10d4495843698ef 0x5cc05a81e69257))))) (q (q (q (q (w 0x48c5ec4173843a 0x311c35086e117b3 0xb3443a896e98f3 0x19a6204866890eb) (w 0x1b820b9c1af02e5 0x35c58a4c7b8e3e 0x31f608c83291096 0x240a0bec17d0f81)) (q (w 0x2aca63fc0e301ae 0x6c4267496992d2 0x320e42286749903 0xfb2642c2230b15) (w 0x32262048c8780fa 0x322e04986fb16a5 0x26e2561cac30eb9 0x25f2646c02311ba))) (q (q (w 0xde2022c975008a 0x21fc4d34835906a 0x323e41a82ea90ff 0x282a285c50b12dd) (w 0x282e11181ad01c6 0x1cc44a8027066d 0x1e242038c77057a 0x295c4c287990f1a)) (q (w 0xa1c5af489581c6 0x295c0e4889516c6 0x64071846f130a 0x225650587990f1a) (w 0x2d8c35d82bf0e35 0x1d841338287037e 0x21a40bc8c429417 0x6b423787951416)))) (q (q (q (w 0x1e24203879b0446 0x1e5252bc78d0f32 0x21a423781791886 0x6452b8285190a) (w 0x22563cc878d112a 0x295e176839707cd 0x14840cc889d0c76 0x16944458b7d0b8e)) (q (w 0x1c6c15282bf057a 0x1aec09d82230032 0x225434d827f037e 0x1e643c68789080e) (w 0x2c720ccc7610f36 0x10e421f878b0762 0x1aec38d82a50096 0x1d84209827f037e))) (q (q (w 0x282c24e8ac88b4b 0x2d6c04881ad04ca 0x642d2869b1782 0x1e343cd87990332) (w 0x12d44c041998446 0x2d6c048828702ce 0x16c400c86ab1782 0x2a622d2c223117a)) (q (w 0x26e42684895804e 0x1eec2f984629417 0x31fc071845b06f6 0x1fcc05f897d01ba) (w 0x97c14381668be7 0xde4324849d10d2 0x2dcc0e480271272 0x1c6c15285f3130a)))))) (q (q (q (q (q (w 0x54c59584071416 0x88c45e83ff0b4a 0x1a5c019899e9593 0x97c0398167050e) (w 0x12740a9898310d2 0xde44b6864905da 0x9c1bd838f1272 0x88c45e8b730392)) (q (w 0x1cc50941c98e36 0x54c176849d1306 0x24e44b683790c92 0x25f463f802506f6) (w 0x88c45e81c90546 0x6c424b41c99592 0x204c0d6898108e2 0x282c2d28bc10122))) (q (q (w 0x22f40e480190d56 0x256412b41c98446 0x2441438981171a 0x95e1118bc116b6) (w 0x95c4dc8b471309 0x2b9a12bc1c90d42 0xe3c282867f11f2 0x88c04686e10d3a)) (q (w 0x19fc06e8bd6892f 0x1a740d4838f0546 0x5c0bb81670446 0x125c453826518ee) (w 0x22f40e486a104ae 0x13bc3e141c98446 0x1f0c40888fe84af 0x13fc47c801709de)))) (q (q (q (w 0x22f434e83870a0a 0xf3c31d44978446 0x1a742d8893907b2 0x2d321e7c223117a) (w 0x1c6c34e82a506f6 0x1696209813b0446 0x184400b85cf0fe9 0x1414232868911f2)) (q (w 0x1a74152837b071e 0x88c09d85a50e36 0x23e4621876e8b4b 0xe1c28284ff1022) (w 0x2cac2d288bd0d3a 0x72404d8223079e 0x2fcc32441c9892e 0x1a7415289390be6))) (q (q (w 0x125c0e480190e36 0x6660cc8223117a 0x5d20e4caa5002d 0x101c2304175840a) (w 0x72e24181ca8447 0x2b721e7c09b17b1 0x69442d44978356 0x14160a788b689ff)) (q (w 0x7922d2c47913c5 0xb5403041e581ba 0x17ce06e8c2e80c3 0xf0203ac14500e9) (w 0xb142ba43c188fa 0x18ee06a89108aeb 0x1e4a34ec407097d 0x253c36946ab81c6))))) (q (q (q (q (w 0x1fd60f985a48f27 0x2e4a408c8710445 0x9d425f485b83b2 0x22de06286c090d3) (w 0xd02488cb811819 0x8dc2c6435586aa 0x30c489494f83ea 0x25264a4834692b3)) (q (w 0x76072801d0205 0x39634a827f0eb5 0x1b6c3c580cb0e91 0x6360c68a028207) (w 0x1bb20adc15b0ee5 0x317c39449818f26 0x278e1388a369307 0x1d72501c43f0f35))) (q (q (w 0x282e47486b50572 0x1e2a00ec01d01f9 0x81405a40fd9406 0x1e6427687e4816b) (w 0x10d41da84369407 0x270e15689c2876b 0x2b2626681cb09a9 0x1dba56ec33b1899)) (q (w 0xf1c38c4ae789d6 0x5a421f84630c22 0x9c19d81ef0eca 0x23c427896d0e56) (w 0x1c6600b811700e6 0x1bc09f80ab07bd 0x1dc40b380970a62 0xe5c1ce895b11ba)))) (q (q (q (w 0xc9c21184ff004e 0x10843b180170ed6 0x2ae203877280df 0x1bc1bc82ed07da) (w 0x118c303889d10f2 0x1d8c0398119087e 0x267c176884880df 0x1d8c03787650156)) (q (w 0x1cc4c389390e32 0x12dc1bd876b022e 0x37c555406f8232 0x224c1f740ab8ed6) (w 0x84c3f843df84aa 0x13fe14a8297055a 0x1b043b381310cfd 0xcfc41741318266))) (q (q (w 0x11941bf8bb08267 0x6e4282471988c2 0x9fc37648938522 0xbdc38e468f8d1e) (w 0x113e1a8844e8e3b 0xd5a24dc49b06ed 0x13a436343578426 0x30c5c486b4969b)) (q (w 0x4225afcb810e9a 0xaac3b04ac7958e 0x2a2c00b4b818d76 0x1f2409e86889713) (w 0xaac4978c5a971b 0xeb420b83f8925f 0x2f66438834697af 0x1a3435081350d2d))))))) (q (q (q (q (q (q (w 0x1cd410d86e097e7 0x12262448744981b 0x20dc2da880704a6 0x18441a38774985f) (w 0xf1c3b98413185e 0x1a5c3958077079e 0x2ddc00480ce985f 0x16d4084805304a6)) (q (w 0x14f432a88370ae6 0x1d7c3ba852315b6 0x1dc1e784130dee 0x94c5bb848880a7) (w 0x14a067c0770b6a 0x1dcc61780cf0c22 0x14e34b83c70e56 0x195449285230ee9))) (q (q (w 0x122618783be819f 0x29405182530012 0x20dc2b985b50212 0x1194230834b019e) (w 0x104c37b875f0ed2 0x94a067c077079e 0x33c30885b503c6 0x1a5c03b8053002e)) (q (w 0x14e1e3872b0ee6 0x1dd2067c5150529 0x44a28ac6b70566 0xa14576454b8a96) (w 0x2ae62918ab895b7 0xc7e539831f05d5 0x29ce30885630521 0x2812617c0cb0851)))) (q (q (q (w 0x87c05a4c4d850a 0x1f1427387c298b7 0x31de20383e698bf 0x1e943f284990f85) (w 0x32162778b8e8f4b 0x1ffe51b87ff100d 0x32463738bad0f69 0x7b2649c5cf11ad)) (q (w 0x13d42d648099012 0x16b619e893289eb 0x24ce21c84351605 0xca409d886717e5) (w 0x25dc3634c958232 0x1b244178152992f 0x37450b85f29933 0x11643464c9b835e))) (q (q (w 0x1b0408c83290276 0xa9438d8a0a993b 0x328662186c6993f 0x94011897711ba) (w 0x328e36586c10032 0xcec19f8b4d0d75 0x2c0c6518435169b 0x1aea652c6c10872)) (q (w 0xf9c176837309d2 0x288430386c7113a 0xd7c1ad84070446 0x10dc49586bd072e) (w 0x328c5a6843512d6 0x329436586c10032 0x5e453e837486bf 0x13ac27486b10d76))))) (q (q (q (q (w 0xdce36586c10032 0x305c10f8bc10b15 0x1b1c2378be513a6 0x64025868d06e6) (w 0x1adc64f86cb0d82 0xb0a1afc35f194a 0x5cc45f84b504be 0x2874335417382f2)) (q (w 0x12d602080370d76 0x24c04684f50d19 0xb0c5a084b50d5e 0xd7c3fd86b7054a) (w 0x150a161c0170d96 0xa8426b865b18fe 0x143c0da84d3121a 0x2d944e9846708ea))) (q (q (w 0x1b3416188bf041a 0x5cc1af87fb0d92 0x1b0c36586c10032 0xb0e27184d282e7) (w 0x6a416183730d8d 0x12d400b417382e6 0x24cc06f86af11ba 0x1b2c36080191606)) (q (w 0xfec4c989f48587 0x1b1c0a984d50122 0xdcc1ff8407160e 0x1b0436582c30cbe) (w 0x282c1af86c90d9a 0xa42161c6b702e6 0x99c2b18153176a 0x245c3328407160e)))) (q (q (q (w 0x8c49985470cbe 0x1ad450582c30336 0xd7c36487fb02e6 0x1adc36686c10d96) (w 0x1b1c19e86ba82e7 0x237400b84eb09e2 0x1b0400c8173004e 0x276464c41738d96)) (q (w 0x37c35a86af12ba 0x2d3449980bf01c6 0xb2c2e3857f0b76 0x1adc0b988230d66) (w 0xb0e3608b030872 0x22ec63f86131255 0x2c0c16182a51416 0xb0e35b86c10872))) (q (q (w 0x282c0d781b51941 0x13e44f4435f8d6e 0x29d44be896d002e 0x86c0a989130d76) (w 0x940718c530d7e 0x8341af82a1017e 0x1b041528a0b117e 0x1adc0b988230d66)) (q (w 0x16c435d435f8586 0x1b0c27784f10d8a 0x29b40d986c686e7 0x2ab435d8b3709d2) (w 0x189c36483730d62 0xdec36685c9115a 0x54c23083ff08c6 0xb2c2e6886f0446)))))) (q (q (q (q (q (w 0x1adc0b9882306be 0x5ce36082c30d96 0x13bc2758c970d89 0x1cc35a89190d92) (w 0x5c05f802318a6 0x44c08a86bf1206 0x1af435988230a96 0x325464e86911242)) (q (w 0x464194812b0262 0x5ce36086b702e6 0x1b12161c50103d9 0x5fa1afc6bb09da) (w 0xb3a0c8c1910032 0xdce2e785b510b6 0x173c2a044b58caa 0x153a280c5f7113a))) (q (q (w 0x171c1f18541921a 0xfd454d45b198ca 0x21c451b461382f6 0x17cc0d7883c8d1b) (w 0x2fc4f245f390ee 0x298428183768d23 0x235407846b185fa 0x24e43fb89968d7b)) (q (w 0x45a35ec0f10d7a 0x11fc52e47fb81a2 0xbf455e8c8e907b 0x21de20e83ad10b7) (w 0x2a0a45dc17915f1 0x87c2c548bf8812 0x24ce23789429233 0x9524a4c4131291)))) (q (q (q (w 0x46403982cd111a 0x7bc089811702d2 0x1d0446e87e4932f 0x7c43f5899709ce) (w 0x66c3b981eb0dda 0xa3414780bf1262 0xd4386428d8eb6 0x13ac3f4428f8212)) (q (w 0x15ee2bd86c88e1b 0x1c8c1c78a5f0e19 0x24c427887969263 0x10fc3f849318e46) (w 0x2cb44fb87a8932f 0x29c028806893cb 0x16941898529014a 0x252429e85691336))) (q (q (w 0x1fbc11b894f04fe 0x1f5438281f30fe2 0x173c24387b90e46 0x182445686110ae6) (w 0x4ec230860b1016 0x9fc3f743138ee2 0x173c18982cf0ad3 0x1dc409d84610c22)) (q (w 0x1c8c14d87b9132e 0xc4e20987ee8537 0xa6e49886a90536 0x11b22b4c5690ee1) (w 0x14f429f83c91312 0x202c43784610fde 0x15a448285cb0b9a 0xdec1c1838513ca))))) (q (q (q (q (w 0x1aa409d87d50f06 0x1fa414d86870ee2 0x1c8c27787e309d6 0x9fc2098b7a88db) (w 0x24c63f785698276 0x1dc4354872308da 0x11b63cb829b0d0e 0x191403481bf0a5d)) (q (w 0x14f42ee85db0ad6 0x29c3f783cb00a2 0xe144f28461014a 0x1f543c1837b0706) (w 0x15bc405801102ae 0x1c342e6886f0b96 0x1e5c27787e3120a 0x11b413d813b0d0e))) (q (q (w 0x1c8c354829b0076 0xa6c34389310ee2 0x1f1c35487710e46 0xee20387ee8023) (w 0x1e5a028ca5f0f71 0x13ac27887e9074e 0x29e3918b690e46 0x1d64364813f137d)) (q (w 0x443b882ad0572 0x1ee213dc0a70dd6 0x118c21f844d0af6 0x9ec16685cd10de) (w 0x1e5c1c7868703ee 0x1f1c008872309e2 0x29c37587710152 0x1e5a008c7f106f6)))) (q (q (q (w 0x1c3400884f1141a 0x26440a540118e46 0x1f5c64d8010814f 0x23b460c839884f7) (w 0x1e5a14dc011035e 0x264c220837912b2 0x35c3dc883b0d92 0xa6c4a1802501c6)) (q (w 0x9ec37580a90022 0x237435880988537 0x7ac23a80111846 0x9ec14d8011035e) (w 0x1dc214dc29b101a 0xa6c3e343cb859a 0x11b613a82528537 0x440ba820115c9))) (q (q (w 0x15ae22684628a5f 0x1b243f8844d0f8d 0xf2e0f883ca8af7 0x321a322cb350f71) (w 0x16c571470d881a 0xa541498c4b0342 0x1fa6637873e8e47 0x171c3f182cb119a)) (q (w 0x7c414a85bb09da 0x1dc40088333055a 0x5e43f447e38f2e 0x2cd23f4c0111846) (w 0x23b63eb87e901b2 0xd140e084bb08d5 0x10fc11b84630a92 0x8de16581871356))))))))) (q (q (q (q (q (q (q (q (w 0x297c364837b0ad5 0x8dc3dc87e911da 0x171c32d82cb03da 0x17042dd85ff10de) (w 0xccc15681f1052a 0x1c143e387e30ee2 0x1ea211bc7f10022 0x7ac008433380fa)) (q (w 0xa1e1438b8a8ad7 0x224354873f1552 0x1e6008807300f2 0x2eda3f1ca1f15c9) (w 0x8ec45347e984e2 0x24c615687f091db 0x624a7c02706f1 0x5e400c4989919a))) (q (q (w 0x126e24d81ec9327 0xd8c00882071805 0x1dc447582cc932f 0x1ee42f286010b9e) (w 0x7bc5b583270672 0xa240f880a90022 0x11343f845e581ce 0x1e5c4cb87711106)) (q (w 0x286a2f2c1f10bca 0x1ea4475803b0af6 0x203461186b10ee2 0x7c407385e508ea) (w 0xccc447457b8512 0x5a439f86b10ee2 0x203461181ef11ba 0x7c4054801108ea)))) (q (q (q (w 0x28f42fc89aa8667 0x1ee43b880a90fe2 0x7bc5b583270672 0x1aa419981f10022) (w 0x66c2bd86c917da 0x1192199c0a9046e 0x28f42e6886f0626 0x265c3b885e58fe2)) (q (w 0x2fb435483330f2e 0x8dc0cd857b0d92 0x1fc2199c1f10152 0x1dc40f880a911fa) (w 0x45c63087a90076 0x9ec3ac8333017e 0x308c40684750022 0x205c19d8c748bf3))) (q (q (w 0x1ea401d85f90f72 0x308c23a80a918c2 0x2fc406811700e6 0x4413d87590666) (w 0x2a42f286a88bf3 0x17963b8899703e2 0x2fb40d9857b0d91 0x4413d87590bf2)) (q (w 0x223c0b4897e8af7 0x1e5c645873f0ee2 0x1cc2bd86a90bca 0xccc05f85f9022e) (w 0x440f8827b0eb2 0x44598827b8152 0x15ee47c80108667 0x221c2e38a370fe1))))) (q (q (q (q (w 0x24ec3b8826f04a6 0x15ec3ac8237017e 0xccc61181790e7e 0x7ac0cd81ed02d2) (w 0x1aa413d80a90022 0x17e64e282368bcb 0x422bdc27b0af5 0x1d6413d80a90bf2)) (q (w 0x23ae05f85f98af6 0x1ee249dcb310021 0x17e40f580c5112a 0x1d644758333101a) (w 0x17945f686c90af6 0x9ee00887d704f6 0x9c0bc896d0131 0x2034611827b03da))) (q (q (w 0xec4cf43338022 0x1cfc3d482ed18d2 0x5e4418837b06f2 0xccc0f68b73004e) (w 0x1bac05480110fae 0x15ac611880d04f6 0xd9c44d43339276 0x1d642cf86c88ad7)) (q (w 0xa943f88a3d0572 0x1dc40f880a90796 0xa0a1e5c3330022 0x20ec24380b90322) (w 0x18c403585b90c3a 0x1b242c685550eb2 0xae415b82ad0ca2 0x74c3ea87830e0a)))) (q (q (q (w 0x12dc13d86eb0022 0x1aa403982670456 0x4415e859e8173 0x3b403280b68507) (w 0x2a43648147089a 0xccc008820704f6 0xf0c29b852c80cb 0x15242a2824d00b6)) (q (w 0xa0c3ac87230526 0x1e0c38280b900ca 0x2b943b884b703a6 0xffc01a8201040a) (w 0x22b42bc85bb04ce 0x27c35480730b92 0xf2c2e3857f0212 0x4410386870072))) (q (q (w 0x9ec37580a90666 0x1963b885d30fe2 0x154c02d89310525 0x1c1411b81a10b36) (w 0x16ec00881d30f06 0x1bac054857f0212 0x91c11f409f84f6 0x6c41418147016e)) (q (w 0x29da05cc27b0022 0x18c410c84870496 0x16c000855b0b4e 0x27c0cd82a90526) (w 0x1c1405c8759046e 0x8ac25b81d30f06 0xd4100820515ca 0xffc10386870072)))))) (q (q (q (q (q (w 0x15fc08480730b76 0x1dc403282cf0b8e 0x2a419981f10022 0x1aa2000c27b0dd6) (w 0x118a000c0010626 0x103c62c855b1762 0x1fbc30e807f0822 0xc4c35482870e7e)) (q (w 0x21bc08480010fe2 0xb3c2e385cd0afe 0x1f543c1870500ca 0x8043b881f10152) (w 0x441038687006a 0x613d86eb0666 0x11941a3837b00a1 0x173c1e540358152))) (q (q (w 0x1fc43cb80350c22 0x81c34380390002 0xccc13d86eb0022 0x1ee419c81ce8003) (w 0x73453787590196 0xccc13d86eb0022 0x1f8a01ac001017e 0x6c453782a3047a)) (q (w 0xd400080bf0022 0x14617c8832806b 0xd43ac80cb0c89 0x2fc13d86eb0fae) (w 0x28ac00840018002 0x1e5c13d86eb0666 0x2aa455140018002 0x308c2978011123a)))) (q (q (q (w 0xd614d80010666 0x20341ff803b170d 0x119202dc0011846 0x225c30383ed098e) (w 0xd2032c5830afe 0x1e40328109017e 0xa6c02d88310f52 0x9ec37580a90fae)) (q (w 0x308c2978161101a 0x119201ac0010666 0x2304437844918b2 0x1fc451e82ad0b9a) (w 0x1e0c3828065051e 0x20340f880a90faa 0x4410386870ee2 0x1e401d80350eb2))) (q (q (w 0x1bac199852f02c2 0x460008c2304f6 0x308c00886b10f51 0xccc0008475101a) (w 0xd2426f40018f8e 0x21e44e18427037a 0x319a008ca3d0b8e 0x1bec3874035913a)) (q (w 0x2be44278bfa8077 0x140c33a83750ec2 0x7b40118027040e 0xec23a860302f2) (w 0x16e38788dd0e1e 0x1965b88c5b1199 0x4641bd82ed1679 0x1034089837506f2))))) (q (q (q (q (w 0x1a5c4b68763012a 0x1e6013802300e6 0x254032819515b5 0x16c0f681c70ed6) (w 0x27e38788dd02f2 0x27c04680790fbd 0xee01d870f11ba 0x16c453818d1689)) (q (w 0x1c3c0bc81ed11ba 0x27c01d8772813f 0x1b5c17e88448077 0x6340cb809311b6) (w 0x229204fc17903da 0x1dcc45380790126 0x27c576821f1782 0x23740f681c70076))) (q (q (w 0x16c38781790cea 0xec103870e8077 0x18a201dc70f119a 0x1c7203cc0010762) (w 0x2cbc148409f85c2 0x84c2da85631576 0x2e657d80008153 0x22ca076c43f0c8d)) (q (w 0x2fca0a3c43b087a 0x4643508bdb0cae 0x2aec0ea8290831b 0x273c35241978426) (w 0x73e3d08000838f 0x20eac4850481 0x125400042198a3e 0x8de2bb87e48457)))) (q (q (q (w 0x181a11ec5a90f91 0x115a01ac089006a 0x1d2211fc8cf115a 0x1043cd878b175a) (w 0x91e0c686968483 0xa4a126c1c108d5 0x146213dc0cb055a 0x224a141c9ff0a62)) (q (w 0xa1e0c3821304d2 0xa6e1b78369133d 0xae619d889f1801 0x1bb2189c8cb0001) (w 0xec40004333964e 0x87e10f80008763 0x2110c2210001 0x147400043cb8a36))) (q (q (w 0x115e2378000884f 0xeda237c50908e9 0xeb400043b78a12 0xebe1d78000875b) (w 0x17121dcc5090771 0x25ac00044758a12 0x11ce2848472892b 0x2263c9db0001)) (q (w 0x289400044df93fe 0x147631c80008a37 0x228fc6490001 0x18a4000452d9442) (w 0x14c652c80008a5f 0x229bca490001 0x14244fa45539542 0x15e62848aa28aef))))))) (q (q (q (q (q (q (w 0x22bdcaef0001 0x6b4000458d96ba 0x166e5928000835b 0x2d822cfcb670001) (w 0x26f400045a78a12 0x171654d80008b73 0x22e9cb790001 0x263c000431b8636)) (q (w 0x162e2c580008bcb 0x22fcc9770001 0x2f0400041938326 0x18c65f280008c53) (w 0x228cc5190001 0x1424114463991ee 0x191628488e48453 0x1e8a0f2c50903c9))) (q (q (w 0x3c400046478a12 0x1926417800081e3 0xb7a328c71b0001 0x261400042df8a12) (w 0x1aa646980008d0f 0x89a364cafd0001 0x66400042278a12 0xe6628483988333)) (q (w 0x25a202ec50900b9 0x22f400046eb8a12 0xed628483b48e0b 0x227fc50909fd) (w 0x246400046bd8d7a 0xc7e18f80008e1f 0x238dc9330001 0x21dc00046138c26)))) (q (q (q (w 0x1c8e5eb80008e3b 0x16a39fc50916d5 0x194000405b8a12 0x4ce099800080cb) (w 0x1f22000c2830001 0x9c450442839882 0xec45ce85f28a13 0x1d6606e884f0af2)) (q (w 0x287c57b8b6310d5 0xd023b1c1af142e 0x29dc23f82e70d62 0x1d8c3ac8c9b11f2) (w 0xa840798029109e 0x2a540d780dd0226 0x3740d782a10546 0xacc26082948053))) (q (q (w 0x1d9a079c0c5088e 0x25b4426802500de 0x74c3ef8aad05fa 0x59a037c76f0eea) (w 0x1dca0ffc20303fe 0x3443b286b706ae 0xa43a2811701be 0x134c1e88ab08407)) (q (w 0x1d9419f8435086e 0x1d143ba86b70c2a 0x10d2150c1b30052 0x1d821a0c33f1582) (w 0x30a423183810b2e 0x19d43b383410eca 0x1dd408582a10282 0x232435b410b8366))))) (q (q (q (q (w 0x42c0898657017e 0x16cc2d7886f0b7a 0x84c101807304aa 0x5a401487450eea) (w 0x115c435410b92fe 0x5ca037c06f0216 0x23c5f9810b825a 0x46408a81190cae)) (q (w 0x23043078460825b 0xa86622896c8407 0x1d6c34a85231249 0x6cc20f86f1146e) (w 0x192c16781f103d6 0x5a412988870b8e 0x1cc0478c610586 0xb0e0968029022e))) (q (q (w 0x1d3435a88fb0eb5 0x171c4438abb0eba 0x7bc0f882cb02d2 0x34401189751416) (w 0xa409682c301be 0x171c4438b768587 0x24c04783c686af 0x101c3dd42c38586)) (q (w 0x188414844478f5e 0x88c45586368983 0x1b2a307c441080e 0x632190c7c90642) (w 0x113c2a2418d8276 0x1572227c5230c4e 0x29ea310c5450382 0x47e359872b023e)))) (q (q (q (w 0x85c33ac0d113e1 0xb0208fc11f0e56 0x21b428341cd839a 0x85e1c783750936) (w 0x1d3a160cb8d0ee5 0x126e3a286b5026a 0x1d6632a853f05e5 0x1eba3b1c3210f75)) (q (w 0x3143dd476b916e 0x9c407b853a818b 0x31606286ca81ef 0x5c61288171049d) (w 0x91c0858b490ecd 0x1cf4273873a8217 0x281c3118a228ee3 0x1d0439687371746))) (q (q (w 0x94c10989828f07 0x246c5e8479784aa 0x2bc455c47a19576 0x15e606e85788f47) (w 0xbca3d4c595155d 0x19fa3dcc41f080e 0xe744bc46698cd2 0x81407a8b7c8f8f)) (q (w 0x1f5613882ca81eb 0x15e62bc81790b25 0x11922c9c5231245 0x282c28a47d78702) (w 0x1f8e40887d48a2b 0x1f4c3f7cc81002d 0x120c23f84e709de 0x203610683ca8fe3)))))) (q (q (q (q (q (w 0x170a408c8871575 0x32122e1c48308fe 0x120423f801713c2 0x20be0b1816502be) (w 0x1fc4176849f0f9d 0x11fc2d985f507ce 0x18ec35148338902 0x2014039807d0dca)) (q (w 0x6fc361883304a2 0x1f045768a3116a2 0x2e741cb8705041a 0x5940b1859f1162) (w 0x12142dc873902be 0x310c3e9483388fe 0x1f4c2e187909077 0x170e00b8c4309e2))) (q (q (w 0x211630187f1171d 0x57c240847f0b86 0x14f2436c16502c6 0x2d440be8aeb096a) (w 0x1e4453085791162 0x1f4c3f884e90f9e 0x120c240847f1902 0x20cc2d387db0e72)) (q (w 0x5945768a31116a 0x170c0b1886d02be 0x2bac0b48b9282fb 0x15e444384a11162) (w 0x3d42e387cf14c2 0x1a0409e82cf0fe2 0x2bb424081f1040e 0x1f040b1816502be)))) (q (q (q (w 0x3d6241847f1902 0x20643f88abd16a1 0xb8c3408395027a 0x5940af8aed05ce) (w 0x1f6c1bd87c102c6 0xe3c274879085c7 0x3d428385a705c6 0x5940b1815f0902)) (q (w 0x120c23f8c810fa6 0x57c576824b1462 0x1ce207ac16302ca 0x120423f80f5108a) (w 0x3d60b2816302be 0xc9c4588b511861 0x1f4c3c88ac9157a 0x127c1768c4309e2))) (q (q (w 0x57c23f81650f9e 0x1f0421f848102c6 0x5f43d984ef002e 0x5940b1815f116a) (w 0x2af207ac0f5002e 0x1f4c27487910fe2 0x16e4298882f1902 0x121423f817d01ea)) (q (w 0x1b9207ac48305d2 0x32c36186a30aa2 0x3b4538804b017e 0xc9c19c87b3087e) (w 0x1e442678ac90336 0x11fc27384ed0fa6 0x2bb415687c10906 0x1d4c0b1816502be))))) (q (q (q (q (w 0x58c0af88b501ea 0x20ea076c7db02ca 0x5f623f848307ca 0xb8e0b282250e09) (w 0x16f43e988390521 0x84c55d85af13d6 0x1ce451882e30b4e 0x12840b4817d0c06)) (q (w 0x120423f80ed0f9e 0x3d43a982ad0906 0x58c0af88b515da 0x191c1dc40ed82ca) (w 0x284a07ac3630332 0xbb4376840718f6 0x238446e837b129e 0xb8437086dd00e6))) (q (q (w 0x2dd20afc8c30766 0x230c1dc815f1886 0x57c646889482bf 0x58e07688c311ba) (w 0xde41ba840718e5 0x1ba41d3884b0dda 0x1b8436e80731886 0x57e0af833b02c6)) (q (w 0x11040b1c87b08c5 0x941bd80fb0d5e 0xde41bb83270042 0x1b841fa83970292) (w 0xf441ea809118f2 0x3a40af83ab0dbe 0x323a0a4c15f07ea 0x52404fc0ed013e)))) (q (q (q (w 0x26520a4c15f07ea 0x19cc5fe815f8196 0xcf45bf41658cfa 0x1bac18e871c82fb) (w 0xa8c0b242e3890e 0x94171825b006e 0xe5c3fe833b004e 0xde41bb884b064e)) (q (w 0xb8e039814907e6 0x317a0afc15f100d 0x9446e82e789a2 0xb8c00b833d004e) (w 0x3ea171c0e906f2 0xde407dc021004a 0xecc1ea81190652 0x162a174c8491602))) (q (q (w 0x23740f7847104b6 0x9c19e82e30772 0x1afc0cf885884b7 0x10a43b287b70e9a) (w 0x2d7c2c085bd119e 0xdc0b2419f9596 0x5c0cf80fb028a 0x1cc193833d04b6)) (q (w 0x52404a82e9072e 0x3d41d983d51602 0x211a0b2c37905c6 0x21240b2419f81da) (w 0x3b42168aaa82cb 0x3641948c6a84b7 0xe5c12d8435017e 0x96e0a9833b05da)))))))) (q (q (q (q (q (q (q (w 0xb8e00b8c4317a9 0xfd40a4807304b5 0x51458a425b82ca 0xba40cc8aca85d3) (w 0xc761b18109017e 0x2c321cac3630331 0x8c2fc88dd1886 0x46419480fb05d2)) (q (w 0xfbc2fb8837063a 0x2c04176839702a6 0xb8418183b907aa 0xfbc0a9431d8766) (w 0x5c44c8bfc87e7 0x3134032442d82a6 0x23740bc81ed138e 0x212c1768397085a))) (q (q (w 0xc0c18e839501da 0x96c1d983b905c2 0xfd404a814900e6 0x4a43f9414982ca) (w 0x1454505874482cb 0x1f14203899c84b7 0x101c541431d8fd6 0x19fc3898462872b)) (q (w 0x11fe0a48098885b 0x120623f83f51281 0x7ba029c0530dad 0xeb449c4483929e) (w 0x1ac40f5448586ee 0x127e2378ab5129e 0x127c0c0894f14ed 0x11fc1fa84810292)))) (q (q (q (w 0x46407d83288293 0xfd4241871481f7 0x11bc23f81491566 0xeb404f41498902) (w 0x52623f83f50292 0xcc40108bbd05d5 0x6060768389033e 0x67e0a4809302a5)) (q (w 0x7ac0f68179168d 0x3b455583b28663 0x119445583e888ff 0xdec59584648903) (w 0x2cac1f4449f827a 0x21bc24f837705da 0xe5c2e385cd113a 0x841ea8b10896b))) (q (q (w 0xdd41d98b010226 0xfaa267c81712fa 0x181c44e83971646 0xb3415284cf093e) (w 0x10c09e81f7096a 0x4e4334899c893f 0x12d61cb837b071e 0x1184481893f0e25)) (q (w 0x2c8c1f4889d0c0e 0xddc08982ed0232 0x1cc25a881712fa 0x5240cf808d072e) (w 0x323446d84d0896b 0xbb45958480899f 0x23841bd8503099e 0x3234198847f05c2))))) (q (q (q (q (w 0x1cc09e849f002e 0x24c0cf808d072e 0x22fa23fc4b50292 0xc9c19d876516b2) (w 0xbb4240449f872e 0x127c1ba837906f6 0x11fc09c86970812 0xe5c03984b50086)) (q (w 0x11fe0cf8149011a 0xb3c00b81f10661 0x9fc2fb85cf120a 0x19fc59187c907d2) (w 0xe5c0398375071e 0x2343508767033e 0xcc60a4809308fe 0xecc17088e11201))) (q (q (w 0x24c1b8833b067a 0x4e21b8c14908fe 0xdc41ba8331071e 0xcc60a4808d05da) (w 0x9fc2fb85cf146d 0x1f2c59187c907d6 0x1d3c198884d0232 0x11fc3b386a101ea)) (q (w 0x1cc0468093033e 0x25a07ac149072e 0x5ea0cfc0f507c2 0xeb42378c5f0586) (w 0x54c1fa833d013e 0x52439a8767033e 0xb0c55a419f81ea 0x25a198c0f50292)))) (q (q (q (w 0x404583437181ea 0x118c1528b090882 0x171c30382cb08ca 0x94c0be8b888203) (w 0x840138101110e 0xf541e883ab004a 0xddc076837b1272 0xfd4039846f0662)) (q (w 0xdc41fa848506e2 0x1192010c19f01da 0x722080c86f0afa 0x4042e682cf120a) (w 0xddc1bd838f0ce2 0x3d40a483f5004e 0x67c07a8021012e 0x261a010c0f5078e))) (q (q (w 0xf1c3b98413151e 0xfd404f83ad08de 0x1cac34b819f00e6 0x3d404b80f50042) (w 0x1d8c3ad4021867a 0x29dc0be8016813f 0x20341ef4101804e 0x255c0b482ed093a)) (q (w 0xe5c0f781eb00ae 0xe520bec02707a6 0x1edc36387eb0882 0x4040be89011886) (w 0xe5c0398113027e 0xee407a8153064e 0x8404780250766 0x8619d833d0292)))))) (q (q (q (q (q (w 0xfca080c0ed1532 0xe5c03982ed07ea 0x52406f810082fb 0x310c3fc831c8203) (w 0x1dac4818424833f 0x267a0e4c7af0e9e 0x326c04f81c9080e 0x67c1ba837b17da)) (q (w 0x840a4839700e6 0x40404b815305da 0x5f42f888cf07ea 0x278204fc0ed01ea) (w 0x301c112815d09ee 0x14b40d9851f141a 0xc0c04f85f908ae 0xfd41dc83b305c2))) (q (q (w 0xde4080802101ea 0x195c09840218042 0x5241c7809f8232 0x46449040f58042) (w 0x52407a83a08203 0x3fa010c0210232 0x592016c02d17c6 0x3d629d853f0a46)) (q (w 0x204a0a4c0ed05d5 0x3b44b8417d81da 0x72607684de833f 0x1fda0b3c0ed02cd) (w 0x3b444f42eb81da 0xc7607688308607 0x2a62198c0ed14a5 0x3b4548437181da)))) (q (q (q (w 0xe8607683f0872b 0x28021dcc0ed1271 0x3b418b43d381da 0x98e0768262862f) (w 0x299a1eac0ed0bc9 0x3b404e43df81da 0xfa6076885c813b 0x1d21c8c0ed0721)) (q (w 0x3b405e407581da 0xfc607684c2817b 0xe221f9c0ed1409 0x3b459c438981da) (w 0x12160768adc88ff 0x2cd205ac0ed0169 0x3b435e449f81da 0xc7e076831e896b))) (q (q (w 0x2261c0ed0be5 0x3b4032400181da 0xae607682b880cb 0x15ea076c0ed03fd) (w 0x1ac07c41ff8476 0x11b603e846c899f 0xd2c05184890149 0x310c2778ba88913)) (q (w 0xb5c51f44df802e 0x8460244f785aa 0x10436c441d883a 0x154627487768a2b) (w 0x310c05a81af1511 0x2d445145798442 0x15f620e8778816b 0x15e40b380b51885))))) (q (q (q (q (w 0x12e42a840b58442 0x2d605a8c43035e 0x14f41ff84070af9 0x148c27b890d0c96) (w 0x1e143be878704e2 0x2d605a85510ebe 0x4fc4ae82ab0d71 0x1a6408b8115017e)) (q (w 0x1cc044807d0db2 0x19042b185f50e16 0xb5c10985130c86 0x101c3c244b985aa) (w 0x1ae43be877b148a 0x1a6408c813f01be 0x1cc03e8117022a 0x15e605a874705aa))) (q (q (w 0x2fc21480df0ef5 0x1ae22bec2d505a6 0x1e1409f82710c5e 0x44c08c87470ebe) (w 0x233c2be8117012e 0x1c2c2fb85f10b9e 0xf8405a824b0af2 0x276414582ca8af3)) (q (w 0x1d7c402877d0256 0xa2c13887848517 0x17dc2e788370b6a 0x1b64145c0890e16) (w 0x2d43a3875f0af2 0xbf441a817c8af3 0x2ffc3bd457d883a 0xb54169807702be)))) (q (q (q (w 0x1de42be86990246 0x154405a87470af2 0x5a444740b58ebe 0xcc55f86990247) (w 0x81c2818073011e 0xa8418e837703e2 0x1de417e80b50db2 0x15443af8c430af2)) (q (w 0x2d64a687468067 0x1aa40d389d103a9 0x7561d884570a32 0x15465538a370e8d) (w 0x13dc0ea8bc90ef5 0x15442e38879121a 0x1d7c3c2878704e2 0xcc3c082d505a6))) (q (q (w 0x4ac3af41d58efa 0x1d7c4f187848af3 0x81c4a687470f0e 0x17dc01c85cf0cee) (w 0x7543bc80890e16 0xcc3c0877d0af2 0x1074145877883ab 0x161c18f428b8ebe)) (q (w 0x27cc04e457988ae 0x1de43bd82fd0672 0x15e410984b90376 0x1e0416a82d70516) (w 0x7543bb81d30066 0x1e0405a81bb8ebe 0x243c2a840b58066 0x1e1c189827109ee))))))) (q (q (w 0x1e040d884fb0f0a 0x81c33b81270066 0x1d1a05ac0b50ebe 0x254205ac0b50376) (w 0x3072093c2d505ae 0x32c044842911a2 0x13cc20e877b0ef2 0x115c16a82d30af2)) (w 0xd8c0330f02 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1058472920119418994),(3,2535548817783202240660741470543901),(6,846849518089030855946956030024),(8,170158797597620390137328398109107162447898),(11,1425454),(12,126456119107681),(13,1490998),(14,544759510679549847462653173908),(15,1062970472298815659),(16,14161666199),(20,118210050777247),(22,7564011840420088881306),(24,7563957791726800871560),(25,127000774205495),(26,13023797680640209903647),(29,127005874454574),(34,932341340938920081),(37,4464548965583463874585),(40,127007486197961),(41,71031107228854606017339456),(43,12215115830),(45,1040432126954569774),(46,119861331779699),(47,34456821090472030252523526),(48,247616118444883924500303011846),(50,1040432681274695794),(51,123615100291544634567647238),(55,571993284628053033502072299552),(56,15705358542),(58,5792966772910915199116),(60,777500097263769103972054827067),(78,116562125734086),(79,10671489057),(80,11806479223652350337056),(83,788221205060747416),(84,1072109273214080734491128037431),(85,120410416078912),(89,55616786528941771532173456),(90,1040427725686759455),(92,1058472919313989746),(93,65288746528717261354746001),(94,4239479217460481894408915371786376),(98,981870488727281691),(102,122407096840672632358789126),(103,37783211921946417352228890),(114,837753097937174585),(116,13893157009),(118,98967926202513),(119,309514329630138465305336471574),(120,995415378846400626),(121,940939013525403961419945697309),(122,13872915380278011953208),(123,36574286156377732552253472),(125,990903529056141345),(126,981897974974750798),(128,14698143777),(129,8043708259925788049435),(133,10470228001),(134,716157013416132753),(135,87971601817750),(141,10551785325185745502233),(142,86871888756769),(143,12214255649),(145,50475051293364720217825302),(147,1666395088542457911),(148,117656066662489),(150,118208170827809),(152,10470162465),(153,1058466873409724530),(156,10201727009),(160,10671595665),(163,117269494288334069109948482),(164,14228750536),(168,11806461178465904492561),(169,1753174),(172,14905419600110310195234),(173,10604183585),(175,27506087995559712257204246),(177,29319845736436971480891424),(178,14362312793),(179,12081004712),(181,11437526291494759424041),(184,767611684168065468537604784168),(185,1277980),(186,15503581353),(189,1040455772025569454),(190,119311441690777),(192,7822351841238105399441),(198,83569393803297),(199,8375664084311025746090),(200,1035919732711039073),(201,113260301795358),(203,6369444173129812637842476311650351),(204,102816619053134),(207,995413729243439254),(208,1342130966160048171),(209,968376734893449369),(211,129207784300717),(214,124256894992498),(216,69823103548238545713291295),(223,4612122915974116999197),(226,128655074705455),(227,126457662865432),(228,1058472920253874290),(229,130304208887976),(230,103916332548273),(231,1032479775902164654429017956383),(232,129206173802669),(236,401447),(242,8080520683831348682867),(254,247603725700719154157431570448),(255,124257230561394),(257,3549661868815204458824508392079386),(260,936843840987570321),(263,129207314800785),(267,70729798219254223424815249),(268,124258908258418),(269,26296202859679909463449626),(271,100617462112370),(272,102816485367922),(273,12987052816778924843040),(275,8670811987840037240947),(276,8523233532751855820915),(277,129758144553074),(278,71946777714159531832689697108019986472),(279,2312442301262406305528384630046738),(282,4612122915974116933661),(283,15705358456),(286,14630715485),(287,126035128862779262621941786),(288,65894058065260926329946143),(291,10200817688),(292,16443408573),(294,32947139636544433706827810),(299,15435825199),(300,102266997989527),(301,12483526717),(303,103916131229862),(305,8523238036351483216022),(309,123617129618052973334986786),(315,11806208973589042167833),(317,94905288935630121780789279),(320,2129900615736198756450881027457048),(321,119854821253149),(323,427413762655321143917864083924467887513646),(326,8633913962000344662043),(327,7890565457472423925014783756255249),(333,3579064714900919287830),(336,1040449725315547311),(348,986403781008228509),(352,9664659489),(353,4685796232327512740683547532599351),(355,129207314800721),(364,1282437145588709876344517400990511179273355296),(365,37783211944481459865616416),(366,14794739153262386675778),(367,113257550340174),(369,128654538571807),(371,128658296987802),(372,8117274542246364086417),(373,14832836817),(375,3579060206902842753046),(376,129207784562863),(377,15705161848),(378,12766079194713517867079),(385,121510733349021),(386,127008761258150),(393,1062978720179241074),(395,995413729243398294),(396,128107534688406),(397,986406529921523826),(398,127008023109782),(399,1058472920589369458),(400,12765849526525684760635),(401,117269494144196338226946082),(404,10604478497),(405,1486246156383649867),(406,128658296782878),(408,986403230916870298),(409,711652310518538270),(411,542278793642921171429886263318),(416,8670956096431177572506),(419,12987070831177367224352),(423,10884029392041627942946),(425,126456319918127),(426,1053962173599563979),(427,11843327641718031310870),(431,126457662898204),(437,15772016795),(440,120410416431258),(441,130869429999517199419834399),(452,116562259992721),(454,126458200187082),(456,14228791441),(457,3732416480631746550397719739105311),(458,8523382168583801094294),(460,842273197286178931),(463,1666430276136091730),(464,119311441748175),(466,7505328435577908255056601729613842),(467,15772278929),(468,12470512453668838203410),(470,118211795902578),(471,120410819158130),(472,120410953375858),(474,986405979695562867),(475,119860996235379),(476,14228791503),(478,846853145309220564801958363154),(479,2028471240184721324206693776793606),(480,7018003432872599576237763172302874),(483,12215058489),(485,134155586650226),(487,2214846489),(489,121510599155912),(490,986406526230118514),(491,309521584070553912365539541018),(494,29319845686869884500394006),(495,986399382491603098),(498,15839617250),(500,129204697292968),(504,8670956116774760177821),(505,98967926169768),(513,122408203798455938494070850),(525,119311374639304),(526,127008090284239),(527,15705161824),(531,134154512908402),(534,12987489691780497276944),(547,119852807954519),(551,4237311749011185027091816076414821594164592668),(555,129208120270962),(556,100616052662425),(557,842260002139545633),(564,194620672491619),(565,32947139636544433371283490),(566,11437526309087280939033),(567,15705333875),(568,15705358563),(569,15436898419),(570,129757607059571),(575,824257699667894444),(576,240186967199498103152342990870),(577,113812742463654),(578,120410416414877),(580,25577393817150391245302906748612852972202871668742),(584,13651113095330674655303),(586,986406529451376754),(587,129207784399021),(588,12987052816778589241376),(589,102265050841121),(591,129207314800794),(593,1040455769877454919),(595,1040455772025577647),(599,1621353597059530792),(602,1040453024588947570),(607,36574286124867380446691360),(608,37783211994004011390222378),(609,102816082550938),(610,102266796662953),(611,124259042738290),(612,1666447868389384290),(613,129208053096635),(615,56826191963904516446953612),(616,126456119378017),(623,95668115750942),(626,1425487),(633,129207784661199),(634,529884280459922632698105167897),(635,1666400589724934211),(638,15772278959),(639,94904919883651758474739738),(640,849264650346164774728439889952),(642,32040223802814887383883816),(644,309521584070553915114050027549),(645,940872213031940002235445379123),(646,10670530583),(650,86866720743471),(651,8486466153638326837385),(652,1099007517198532722),(653,1058472920455127154),(654,124259646742642),(655,124259109585010),(658,13872496542212319518776),(662,1062978720179503218),(663,777500097263769101223275757627),(664,9003029041347177382002),(665,16443408564),(666,15772278865),(667,124259378307186),(672,15237573621365682618418),(677,96218006151313),(678,1751936541212688390),(679,13651153631026661179442),(680,792352655991469147989219934240),(681,8338914727845095194738),(682,14315123789751604543522),(683,2312442300355490579888528234397714),(684,1823994135250616326),(685,1842008533760098310),(686,15089887040847405711394),(687,3449143),(688,3514655),(689,3547451),(690,37782916774058281973399612),(692,36573585072016539659739153),(693,217903744039531901117022855194),(695,3449113),(696,3514649),(697,3547417),(698,284361177655804617240852458975203837999482091549876258),(699,837770147146154099),(700,1058472920589394034),(701,124257230536818),(702,127008023109785),(703,3383583),(706,12214599737),(707,129207784562893),(708,1445724207648178236),(709,1017933376915914866),(710,1017916332539568242),(711,14499591248083033849922),(712,1040432130981044275),(713,13873000950870357991480),(714,11843327642267988451354),(715,129208120172751),(717,71032952232058840738758770),(719,1099002568590942322),(720,106393995490237147035402272),(721,12987566287609920192544),(722,31738066224962816346259490),(724,119854821285981),(725,1414224295198343194),(726,129758144356527),(728,3579439765654531617179110517549393493321203744),(730,3547447),(731,824246153520562329),(733,3383611),(734,3416379),(738,1017928976990388338),(743,3547457),(744,3187043),(745,120410953048178),(746,1765469334891249710),(747,113652309244507546731610189),(748,1819512530419695662),(749,14942313105852063088706),(750,15052993570294320398402),(751,3187015),(752,126457729916975),(753,3187019),(755,3187027),(757,14564376781),(759,963220717485135060304172531784),(762,3514711),(764,1058472919582457970),(765,13892198475),(767,3514715),(769,1044962122311065775),(770,14698537105),(774,16443408569),(775,299616249703454172813558284317),(777,571996610391591634844800704626),(778,11585118278274758623261),(781,11437787561850562945079),(782,14351864157160289329175),(783,129205234262173),(784,67964488909673283996701188193312374818),(787,14020088512500852293692),(788,968374537346556018),(789,15436054575),(790,15705161775),(791,11806208973589243494429),(792,1058472919582482546),(793,2454431560583041301546289728946210),(794,14698537161),(795,12618090910408166268998),(796,986406526565662834),(797,986375740105891990),(798,3416435),(799,3449203),(802,8486484176836486152307),(803,986405980031377523),(804,990912328974811250),(807,309521584070535900715876286496),(808,103366643867762),(811,10738720925),(812,3911169165216524156934),(814,2515308503280075497729613917339700),(815,309521584070576447957808676896),(819,129206576603341),(823,27808651550416138681237526),(826,10671595553),(829,15385102504420222361626),(835,842273747041992818),(838,13023964301730452537376),(839,711652308370792478),(840,87421241008155),(841,34758831188952601950732314),(846,36574286124867380379582496),(853,120409074057391),(868,1058473471284396146),(872,16926990787607296603275286),(888,15705161852),(893,129208119910575),(902,12618117929805699014681),(903,8338910223695510675570),(905,981863890114289680),(907,15436021807),(908,8276094665860160089353458796740640),(909,129208119681138),(911,981871586695684126),(912,262474119626695491017844785186),(913,968391028141899890),(914,1059731987518848873676346228762),(915,549957784193497929607120731413282958934050),(920,14942159963120948469778),(927,8670902070828439232627),(933,117660227149882),(940,15939040835254534996024),(952,128658296979510),(961,62477407509958680832727770880264437814),(969,819742001720664094),(971,93698614028647538784256022),(974,8043744286519219970071),(975,963870386419859479),(976,284755831075917288663650066470),(977,2535600816705977789725482202652727),(978,12987543773460409483296),(980,2332638054761113455934175862538257),(981,66497856869815823421882521),(982,128658297012282),(988,128656685604951),(995,103367400765086945107173401),(998,126457663143994),(1002,11806461178467179749408),(1003,12986944725439192760337),(1007,15705161792),(1009,299610809352780439751368302624),(1012,299610809168213914324107051039),(1015,1062978719843835950),(1018,259998238514953939953316651042),(1021,10671595670),(1023,309512515282083774287235506198),(1024,19647258430245742634549270),(1025,126454038577241),(1026,11437373169657520209951),(1027,10551947470165694996502),(1028,15975668589031089176608),(1029,3449209),(1031,837722313356206107),(1032,15237528551280588808230),(1034,284755528881373903497283764246),(1036,36574286124865180886564896),(1037,12986944725439260139551),(1038,2892063),(1039,4464580488031405129753),(1040,2892091),(1041,819740898450939932),(1042,36574286084320138245832736),(1043,86871888371745),(1044,1058466873409683663),(1045,13892149319),(1046,909829940475830412),(1051,3547423),(1054,8523418198480667705551),(1055,86441553801713007995387935),(1056,13960339527),(1057,29319698112935438443741216),(1061,10604380193),(1063,118209782210714),(1064,11437526296992653131814),(1065,11806479192865622130736),(1066,127000640020519),(1067,120960977592479),(1069,8523364152535823220838),(1071,1022601344229814078840305811543),(1072,2629947),(1073,309514328670813196232205615135),(1074,120410953146527),(1075,118208238706841),(1076,299616551934913580619228512281),(1077,15772434607),(1079,3514721),(1080,2892097),(1081,1445708812874547232),(1082,309520072249192106574746091552),(1084,3383643),(1086,128656686366774),(1087,37781108803955435071840278),(1088,386275075653531635507761176635),(1089,29319845686888028321480733),(1090,1040449725382910154),(1091,3383607),(1092,36574286156372784414244886),(1093,36574286084320138514333728),(1094,2629943),(1095,19647073926779507122053142),(1096,7870367244415686452791706793541649),(1099,3449175),(1100,1292580927314640918),(1101,26599578080272879938953242),(1102,3383639),(1104,2547999),(1105,11812593837),(1107,1040432131183337622),(1108,117659958714422),(1109,2892119),(1110,3416445),(1111,12550668447),(1113,14315123807345938333762),(1114,98967590600828),(1116,1860035030454681622),(1117,8523413693231168676015),(1120,29319845722916825407553568),(1122,1585320401323024416),(1123,1044962122311065646),(1128,2842967),(1130,127008023118031),(1131,96718677547955175890878481),(1132,120960977617103),(1133,1044962120432017583),(1134,127005875364010),(1135,127007217606831),(1136,7896143326083057901743),(1137,126457662914590),(1139,128656686170142),(1140,85766269542459),(1142,8523229028602338467990),(1143,1053928081825734717),(1144,13824950319),(1145,13825851456),(1146,96718529974000387191210001),(1149,309521584070549411513952895005),(1150,309514329630174497402702397472),(1151,15704260655),(1152,15704899680),(1153,14631010397),(1154,11806208971939372072977),(1155,11745411121),(1156,544759813427198308464242081834),(1157,792727553399988360),(1158,3383667),(1160,8043618171432042995739),(1161,3579082731498452025370),(1162,995399433578709153),(1163,37783211921949166198521888),(1165,3039543),(1166,102816753819802),(1167,4685689757393953241241532473016346),(1168,14698152095),(1170,13872496542762679066649),(1171,86869271273502),(1172,128649974456375),(1173,986400482137440410),(1174,83567246254135),(1175,19647221536763092773609498),(1178,6863008486290155315225),(1179,86871083286575),(1182,11812552750),(1183,87421711761553),(1185,15772434587),(1186,11474271174598773309472),(1187,11812519982),(1188,309521583664748077784295014425),(1189,11585343440663337033754),(1191,13893157035),(1193,79171280035871),(1194,86871083057199),(1196,29319845736435318991872029),(1197,11745444009),(1198,11585073225236054728730),(1199,37782916796570231252451357),(1200,927808051544481870),(1201,1058466323049865370),(1202,1396207697464320022),(1203,1040449725517127703),(1206,127008023109834),(1207,14020088509750865256508),(1209,118211393175753),(1210,11812593819),(1213,13872496542762007986201),(1214,13960339611),(1215,15772016806),(1216,100066161795102),(1217,102266795671609),(1219,15705358400),(1220,824255500577087585),(1221,927827290380312637),(1222,14430101705),(1224,11745411217),(1225,824254950284402785),(1228,14765744338),(1231,29319698144468883111936022),(1232,27808651491856696322809878),(1233,134702725243050),(1234,29319698112917294823981078),(1235,10551803340134145040406),(1236,1040449725517127830),(1237,12765709902292852490266),(1238,1711502556964552764),(1239,11677589535),(1240,15435563055),(1241,32947139672586426409041964),(1242,14020088505352482938909),(1243,118208171548817),(1244,126458200187035),(1245,63140865388218089759925032312006836290),(1248,128657491869786),(1249,37782916774043986778521632),(1251,12282355881),(1252,13825212463),(1253,1765468785135386664),(1254,126456051654710),(1257,127008761110697),(1258,12987052816778052313120),(1259,1040450275608436886),(1260,10551929453568162258970),(1262,11585253399457786454071),(1263,1589839395724034140),(1264,8560329705972183711912),(1265,96718677800160054364004384),(1267,297140974714950986839901093940),(1269,126035128903319903525101618),(1270,1855551773738893404),(1271,2535600816706162261670369016897568),(1272,10671570977),(1276,32947139645564276338475014),(1277,79173159084063),(1278,3039579),(1281,15436726392),(1286,15772287183),(1287,12765561280205473407007),(1288,15906726095),(1290,927841589400092719),(1291,102816485294234),(1292,15772278989),(1295,129205167055017),(1299,972895731106177177),(1300,1666456664415027250),(1302,11806713413031996907552),(1303,129207382007967),(1305,15436726319),(1306,127008761372873),(1307,11806479192865622130720),(1308,1044962121573015718),(1309,846853145309220565352855535686),(1310,11806479192865622065184),(1312,126456388042927),(1313,129207382007965),(1315,11437526317883373985814),(1317,916177787583101432530488442964),(1318,7708093146764150929878369727389722),(1319,129207784661197),(1320,120960977551517),(1322,927841588460568607),(1323,1540347084392824919),(1325,106393515834328600525152288),(1327,129207314809039),(1328,1044962122311327951),(1329,1103511116020621519),(1330,1058472920723677391),(1332,1058460275534569670),(1333,6862837367098044964922),(1334,11745443985),(1337,1589803657770450986),(1338,13892968603),(1339,126456052441258),(1340,129208052793519),(1343,127005338452137),(1344,119861331779735),(1345,29319845736440270149992480),(1346,515045625596097268704669745178),(1347,927820696397815889),(1349,11745443879),(1350,86871083286607),(1351,571996609764109550677930729494),(1353,12765561280206010277919),(1355,15436726336),(1358,11745411227),(1359,1035946125889749142),(1362,11745443889),(1364,1040432681274695830),(1366,968388282986971311),(1369,1040455773166624934),(1370,8523413693780991590574),(1371,129206643671210),(1372,916113412467674390415538610231),(1373,11437499272096421175334),(1375,1044962121573064870),(1377,3772812941808055165758188019777558),(1378,113259362123823),(1379,27808651527870649867649046),(1380,1058470170803470504),(1382,11585118260682304167978),(1383,129207784546474),(1384,113260302041135),(1385,113260301647919),(1386,12617969311018801094687),(1387,120406858768467),(1388,7600896314770914394139),(1391,113261375897744),(1392,113260301385775),(1395,15703998511),(1396,129205234262175),(1401,12416573609),(1402,11745468582),(1403,102816082665626),(1407,113260301500449),(1410,87421577068602),(1412,981868288160776281),(1413,981886983817895994),(1415,37782510941183411468107802),(1417,119857371365409),(1419,1053942929327112222),(1420,1053921484755968033),(1421,859166961513258265664530341919),(1422,990912328639144093),(1423,113259361722399),(1424,129206509478086),(1428,128653464518689),(1429,14362542169),(1432,15772025007),(1433,1058472916629209118),(1437,14698143894),(1439,571996609764109550677863374870),(1441,2398346975798534291481),(1445,215421213946507966182341214239),(1447,129207314800841),(1449,129208053055695),(1450,128653061644312),(1451,128106997825713),(1453,968375087236792473),(1455,8043618172539943247899),(1457,124806650757288),(1462,129207314825403),(1463,118208171581593),(1464,1040432681274720431),(1467,11437499272096421175318),(1471,15705358383),(1472,927827290380279867),(1473,3039519),(1474,1035927981665935528),(1480,1053929183887835183),(1482,126458468614234),(1483,127005875363985),(1484,15705161902),(1485,777516413555760094553181634604),(1487,819734301381173264),(1488,129758144454826),(1489,122408351372412926619615298),(1490,927843788423381039),(1491,837748699420811295),(1493,8043708243427744768027),(1494,37782289463144991374442527),(1495,206716307021912),(1496,123315045737123898500644930),(1497,129207784661167),(1499,240186664156269352916145717279),(1500,103366643785882),(1501,127008761110703),(1503,66196547657538609962229900),(1505,936836693960564872),(1506,702640713217089569),(1507,113643491624268673533354039),(1508,12765709902292852555850),(1509,113261912113209),(1510,65289853400915678606860438),(1511,11806735945873540644896),(1512,111829881506892948957519927),(1513,1053962166686457949),(1516,11843372698607375024160),(1518,927825092632322126),(1519,15200680130468276559932),(1520,837753100084912186),(1523,83571206004825),(1524,85769960824925),(1525,927827291655610446),(1526,10671595673),(1527,15771983918),(1528,113253993013279),(1530,284753715345052498618726211606),(1531,128656686399546),(1532,981886981669904411),(1535,127008291610831),(1539,129207784521915),(1540,113260301246494),(1541,126454440779806),(1542,450657930411919904025178538010),(1543,309521584070576445756839034909),(1544,126454038126616),(1545,113259362320415),(1546,123314123386405015691821122),(1549,1562782060006227994),(1551,79173159346207),(1552,15705358460),(1554,15436726368),(1555,15436726396),(1557,128658296766492),(1558,128658297274458),(1559,12765556771658043711519),(1560,34760011924706101771714630),(1561,8486484127351483146333),(1562,11584825526706189361181),(1563,284752808613717738307371589654),(1564,11141259310),(1565,11409866798),(1566,837748700830187551),(1567,927843787483856927),(1569,1425515),(1571,86871619936289),(1572,819738700904136727),(1573,1414190210337841178),(1575,12765664863547799822362),(1576,100615582834774),(1578,945838393240854617),(1579,12986944724889504055321),(1580,117269494288329120636485649),(1582,1035914782559707169),(1583,15705358432),(1585,284752808613717738307371589657),(1586,309519768837001462063827255318),(1590,1000285777286429109445917474850),(1592,8670956117323575574586),(1595,12618117935304398225478),(1596,10604445729),(1597,119857371389982),(1598,990894732963119137),(1599,12550627421),(1601,113259361861663),(1604,12618009843414642122777),(1605,8670902060383414247575),(1606,963884131993116827),(1608,4665493998454194643506903682244640),(1609,130870831952068450076327953)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568064 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6c40ddc0410eed 0x30ba0d8c0b50e22 0xa5a0eac2d505a6 0x190c2b1821303c2) (w 0x6c409380b50e22 0xc0c17c809c8517 0x258c21a86b907a2 0xce414580bf0182)) (q (w 0x1043bb81d50ef6 0x6c409386410bfe 0x2d438880330f02 0xcc24f8780824f) (w 0x5241ed81328363 0x115c28d8a4f0b3e 0x1ddc07181b08267 0x1d1c05a87110082))) (q (q (w 0x10fc3be4127824e 0xb44044866f0f0e 0x49c3bd82d505a6 0x31e421f8a828363) (w 0xb4c0be87870efa 0x107459083ff05aa 0x1e040d8877905fa 0x49c3bd81050066)) (q (w 0x2d605a87110376 0x1484364861b0795 0x192c5e3853d0952 0xf9c2fb889d0b6a) (w 0x1e143be8271080e 0x115c16a82d10ebe 0x49e3bc80330f02 0x13c43bb85790839)))) (q (q (q (w 0x1b6409380290e22 0xa60198781016a 0x66c4f186910529 0xc4c04785cf0ac6) (w 0x108c26b86990c02 0xab421f85650096 0x1d7c3c2877d0f0e 0x2d436c82d505a6)) (q (w 0x1e0422b85530ef6 0xa43a3824b0066 0x4b42a84029824e 0x10743bb84f10e22) (w 0x14f41ff84070ef2 0x190c48685cf0c96 0x1e1c13884f70a46 0xa43af87850efa))) (q (q (w 0xcc3c080b50db2 0x1c4427e87768053 0x2f22019c4ef09da 0xc0a05ac2d505a6) (w 0xec419c882912e6 0x4b62738780824f 0xa4019c77f0066 0x67c03983dc8053)) (q (w 0x135405f85aa833f 0x13ca0d8c3390662 0xb4463b428b88ae 0x115c55a43db85aa) (w 0x146e62187808973 0x67e21c837b033d 0x2fc06f897d0db2 0x23642428495178a))))) (q (q (q (q (w 0x1d7c4c686050676 0x1c42242c3b10efa 0xe433b804114da 0x12143bb85d30db2) (w 0x15960498638890b 0x1216014872d090a 0x1e1408b89931539 0xa4396877d1886)) (q (w 0x29b433b45798f02 0x120428d80270702 0x102409d8777086a 0x23434c885701be) (w 0xb54168857900e6 0xa4396877d0ebe 0x120651784850ef2 0x1ae434c808d0c75))) (q (q (w 0x1cb43af81350276 0x22ac11145798052 0x169e3c2859f87b6 0x1df424084390af2) (w 0x1e1a240c4850ef2 0x167c203875f0a02 0x297c3bb457987b6 0x4b43bf84ed0b3f)) (q (w 0x15e413380650efe 0x181c40d837b0256 0x1de420383db113a 0x1df424086d9090a) (w 0x4b6014872d0ebe 0x1c4428d80410b3d 0x181c40d837b025a 0x1de420383db113a)))) (q (q (q (w 0x1d7c24086d9090a 0x58a096c7850efa 0x1e1a0b1c2d505a6 0x4f40b18481887e) (w 0x1d7c1c8877d0cee 0x12161bd812d0ef6 0x167e09684810ef5 0x117c39184070ef1)) (q (w 0x63430386d9011a 0x108c0b188790256 0x1d7c16a82d30b3e 0x4b43bd80290e5a) (w 0x15ec10f816682c7 0x115c03281a713a6 0x13a427887810e22 0x6363bb80290e5a))) (q (q (w 0x1df405a88d107b5 0x1e14096877b0f0e 0x6360c6841d0ef2 0x63418f84e10455) (w 0x12d400f81488457 0x72c28385310962 0x274c09683f30a66 0xa4396818d0a6e)) (q (w 0x229c13181b6803f 0x7c0b0821f0af6 0x1cb429b84c71502 0x8ac0c6812d0052) (w 0x19441218262803f 0x87c0b088a7036e 0x19432881b68397 0x109c1ec860d0492)))))) (q (q (q (q (q (w 0x58410f81cb1502 0x2bcc0d28b6282c3 0x7c0b08c4300ca 0x63409680290e5a) (w 0x163200fc22b0f02 0x2d43be4161831e 0x1d1c42985c710f2 0x99c0f8820102c2)) (q (w 0x1d7c0bc806503ce 0x4b43bd80290e5a 0x1e0400f8c430f0e 0x58c3be401f8456) (w 0x1e1400f848506f6 0xa400c872c803f 0x7e3be801f0f0a 0xa439680d1109d))) (q (q (w 0x7c27b8786825b 0xf9c2f8863d0f0a 0x195c09f86990812 0x4b43bc82d505a2) (w 0x24c18e412d8efa 0x58e014872d02c3 0x1c44278831d0eed 0xa43968093114e)) (q (w 0x1e1c22685a6831b 0x6343bc875f026a 0x6363be812d0d72 0x29e12e8285014d) (w 0x1df405389930f09 0x1e046458115025a 0x1cb4277871109ce 0x29e27687770052)))) (q (q (q (w 0x1c4405389c707d1 0x1cb427384ef0f02 0x6343bf40a78052 0xf6c3c240a7814e) (w 0x99c2a8418d8ef2 0x1e043888aa90f0e 0x58c3bb84e909e2 0x1cb43af818d0126)) (q (w 0x6c43a341638052 0x1dec0708b4f14be 0x322c08b80bf0852 0x13bc3c087770e22) (w 0x1dfc23984e709da 0x158c2fa85ff02c6 0x144c32186410b9e 0x1ae409a80a7041a))) (q (q (w 0xb5416b82d3025a 0x7c014872d0ebe 0xaac61a40a78efa 0x225c18e818c825b) (w 0x57c0ea80730bfa 0x1b6409582d505a6 0xcc3be875f014e 0x297c1c7867682bf)) (q (w 0x1dec05386d9006e 0x1b640dd874702be 0x29c28a415f814e 0x1074175888482c7) (w 0x7c21a8647031f 0x58c3bb80e30672 0x2a0a0afc15f0066 0xb4c20e83ff0902))))) (q (q (q (q (w 0x29c36c812b05aa 0x1dec019877d0ebe 0x2d4468818c834b 0x58c3bb81a50f0e) (w 0x146c3be815f0ef6 0xe7c5b840b583a6 0x15e42f882670c7a 0x2acc3c28779031a)) (q (w 0x12dc23784e90eee 0x4ac00f82d505ae 0x1df43af80a70db2 0xcc05a871102f2) (w 0x1cb200fc0290e5a 0x2d438880290df6 0x7e00f87810066 0xa617083b30391))) (q (q (w 0xbe4019c32f0291 0x14f429385a4814f 0xce424a40b58a7e 0x11541e8831682bf) (w 0xb3c49a869482c7 0xd1c30885cf11fa 0x10fc4ef8346831b 0x10f421d865c834b)) (q (w 0x115c0d641b1803e 0x4de09b8904835b 0x6de0a4831f13ad 0xc7c0db83ad07f1) (w 0x9c270852c836f 0x6de22b81b7159e 0x6ee3b38b0f0ec9 0x54c0e4c0730639)))) (q (q (q (w 0x83429083ca8397 0x944450810883ab 0x87e18c8a3883cf 0x3162115c3891419) (w 0x109a121c01f051e 0x160410688ad135a 0xacc04489a710fe 0x97640e82228493)) (q (w 0x18ba147c19b14ed 0x9bc09b42b386ae 0x10fc4398a36826f 0xb4e11f858085a3) (w 0x11841a382310361 0xc1c40586070a7a 0x269410d85830afe 0x86e04489d91136))) (q (q (w 0xd1c118830d0361 0x181c29e853f08c2 0x79c2c1857f1016 0x100a16ac109134a) (w 0x7c2ac42d7803e 0xc5e00f855a85c3 0x176a16ec01f05b9 0x7c4594319803e)) (q (w 0xd5e00f85dc865f 0x15321cfc01f0b1d 0x7c4f343b3803e 0xb6600f82d887b3) (w 0x18ca033c01f00cd 0x7c4d943db803e 0x100e00f8ba287d3 0x1a22ac01f1761))))))) (q (q (q (q (q (q (w 0x7c3984007803e 0x120600f861c88bf 0x26ea242c01f0ae9 0x7c02f4495803e) (w 0x33600f80cc80bf 0x30521dfc01f077d 0x7c38c44b5803e 0x51e00f8146898f)) (q (w 0x1222227c01f089d 0x374261401f803e 0x130e10682508913 0x181c05180eb08c1) (w 0x46c2c1857f0ade 0x4ac13780771686 0x46e483801681d7 0x2d7a073c0e71221))) (q (q (w 0x37422d44f7820a 0x486090895888b7 0x1ba0f2c1e50ca1 0x1744d4406f8496) (w 0x8421b405d883a 0x10de19d80df1676 0x145619d83b906e9 0xcec1b8451b875e)) (q (w 0x26641ad897c8a5b 0x297a1adc52d0a36 0x52428e8471156e 0x18d419d802306b6) (w 0xd6e296851b1332 0x5c30284eb1721 0xd6c2fc88dd0a37 0xcec21b852d0046)))) (q (q (q (w 0x180c5ab81ec86b7 0x310c3ab451d82f2 0xcec1ad846f0a3a 0xcec28e8c428a67) (w 0x119420387ea8a6f 0x54c46b85cd10de 0x25b458c87c506f6 0x14dc3f6876f06ea)) (q (w 0x11bc28e80170c0a 0x14ce299833b06b6 0x18142998c430d09 0xcec1ad846f0a3a) (w 0x14761ad8bff0c8e 0xe3619d83e10719 0x10c458b80c1033d 0x7c44ba81ed109e))) (q (q (w 0x5c62f844d1106 0x261c5bf8c211856 0xeac15c81310f5a 0x18141ba837b0772) (w 0x14741c6815312e6 0x38c1b842b98676 0x19aa15cc33b0572 0x1aba1c6c67312be)) (q (w 0xe3401b86d512be 0x5c26b8955126e 0x323423a811d06f6 0x191c1da80d912fa) (w 0x13cc21b847317fe 0xd6c19d86050572 0x22444c89d88573 0xe36226891686b7))))) (q (q (q (q (w 0xdc619d8a7506e1 0x1dbc3ab89e30fd5 0x254a218c7ed0e7a 0x181408e84df033e) (w 0x2d4c23986490762 0x5c19d84f314be 0x37c06c80bf06e2 0xdc400b8b7f0a5a)) (q (w 0x10de10a8254833f 0x37c06c86050239 0x257c370411d8a5a 0x1ba426984d70dde) (w 0x8c1b8801709d6 0xcec08e837506f6 0x37c36a80d90d5e 0x1b1a23ac52d01c6))) (q (q (w 0x13ac39e87ed0492 0x92427587568493 0x14541d789990872 0x38c06c8371002e) (w 0x47415c896d02a6 0x8c19d85f908ea 0x146a124c19f0a5a 0xdc629680df06e2)) (q (w 0x1d3c3e5821310fd 0x20a421c83dd0d82 0x2fc044835b072e 0xde417680e301b2) (w 0x11d408e837506f6 0xdc44b681530492 0x67e0cf852d0676 0x1ca439a895f0e85)))) (q (q (q (w 0x134c26b819f0d66 0xdd41bd811d06e2 0x14b401180d901c6 0x202208ec33b0572) (w 0xda4232419f82f2 0xae61d884328493 0x149410a83b3065d 0x4ac3ba421584a2)) (q (w 0x96a19dc6ef0f96 0x30821adc0dd01a2 0xdc601188dd06d6 0x1dd41ad87a90d15) (w 0x25d438d81f1040e 0x3743ae80bf14f2 0xdc43a180d10d9a 0x1f2c481888286b7))) (q (q (w 0x25f40f8837b0eea 0x1d7406f86f112ea 0xd6c06886cd01ba 0x2a1c09e884286b7) (w 0x264461e43718086 0x11d62ca82cc86f3 0x14561588c4b0a91 0x21bc1f58ad708c1)) (q (w 0xfae2e385cd113a 0xc3c001843d077d 0x294051846108ca 0x79c2d9857110de) (w 0xefe03b812504a2 0x11842328003003d 0x158443780a50212 0xe03b81250ae2)))))) (q (q (q (q (q (w 0xf3403483b30acd 0x294051800500aa 0x17a002c231024a 0x2421e830d042a) (w 0x1844084846108ca 0x142b685730afe 0x249429f82530462 0xefc00186530b66)) (q (w 0xe209812500ee 0x31e4097867502e5 0x2fb442540058136 0x2600282470262) (w 0x1aea00fc54b11e5 0x152c00b84f10282 0x2400f81350232 0x115c2e2401f8232))) (q (q (w 0x241d3801e80ab 0x1a61d38008803f 0x5c00482071661 0x7c0348aff09e2) (w 0x1d1409586d480d3 0x464015804c8137 0x2b22092c84b104e 0x13b457f412f96c6)) (q (w 0x212c009804f071e 0x31741028119188e 0xe44092417582ea 0x6cc5d041259096) (w 0x148c53086f0840b 0x192c29f853d0952 0x143a10ac46f110e 0x1dc0f342318916)))) (q (q (q (w 0x309c2768c32848f 0x9d412343bf81fa 0xf364768aa8848f 0x91a245c94b10a1) (w 0x21843ea42478426 0x12040a3451b92ba 0x1c243ee886f13aa 0x21a434a4147887e)) (q (w 0x231228ec75b17c2 0x169429d452590de 0x14942e68653059e 0x14b62ef832e8a4b) (w 0x14ce3b280cb0e89 0x49229bcad3002d 0x5a455f4125840e 0x8ec213454d84a6))) (q (q (w 0x2c14089423b848a 0xfd405c42458512 0x5ac390850e8173 0x154617d814882d7) (w 0x156621289fd0a9d 0x1d3a2adcc5d0f85 0x6541f9409b8136 0xe420f7c1ed03de)) (q (w 0x294419443f3882e 0xbec1c883248acf 0x31e400a8c250962 0x49400b43259096) (w 0x2bfc425832509e2 0xc0c229817d08a2 0xca42b3811d18f2 0x3fc03581cc824b))))) (q (q (q (q (w 0xfda0e6c02b05d2 0x11c18a81cd0856 0x5f40a480150092 0x4640158335177e) (w 0x364425832918f2 0x4060808329024a 0x49608c88670215 0x46408741cd8282)) (q (w 0x4940e68139011e 0x4965368016821f 0xba20e6c2e5076d 0x7340a4816300da) (w 0x31e4048884b0652 0x8c46e84e482c7 0x13a459481b702c6 0xc541808aff0202))) (q (q (w 0x58e0878c790122 0x2bfa0e6c4e91651 0xc9608782e589d2 0x6dc1f2849d0aed) (w 0x5f41ae83251652 0x31e4048816307f2 0x58e18a8301021e 0xc9642583f318f1)) (q (w 0x196c13d8c7b0c4d 0x1444321890d0ac6 0x6dc1cb82130a46 0x9ea19ac2ad07f2) (w 0x1a42d786e10b7a 0x154138821316ee 0x26c19a807307ea 0xcec08f81011626)))) (q (q (q (w 0xc54180815b021e 0x7340878163064a 0xc920b1c10f15fe 0xa9434941cd821e) (w 0x7a400e81690b0a 0x81c08f83ad07a2 0x237403a80cb0722 0x6cc1fd83f70dc2)) (q (w 0x156c594801700d2 0x46427684e909e2 0x404589809b18f2 0xac0e6816315fe) (w 0x76087884b0652 0x1a63b380690fbd 0xe3c425401d803a 0x161200ec01d021e))) (q (q (w 0x2ca2080c26716b6 0x156c00e84e7141a 0x13b42ad4163821e 0x58e0b1810f15fe) (w 0x13a423384cd1651 0x14e4325890d0a1e 0x81c1ff85070952 0x2bfc554811f0426)) (q (w 0x56c19d8523031e 0x1384594418f89ca 0x81c27241b389d2 0x2bfc00e8119009a) (w 0xca40158163083a 0x5a0e6c10f1096 0x2ca427581e9840e 0xd82180c84b036e)))))))) (q (q (q (q (q (q (q (w 0x212c194802b01f6 0x3ec1e9818e81f7 0x2bc05883010366 0x1240268aff015a) (w 0x26c0a4802b10b6 0x105c20c83291096 0x740878119039a 0x43c63c8163090e)) (q (w 0x5418d8bc2803b 0x46406d82b90606 0x74425832918f2 0xac07880fe802b) (w 0x7408c80d70456 0x59c50f84e4809b 0x8ac15f82bd15fe 0xca44258015009a))) (q (q (w 0xe9c078404d803a 0x31e4026806d18fa 0x212c194801d002a 0xac416801c809b) (w 0x3e2056c84b0652 0x242a057c06b057a 0x59c00980b18416 0x212c01580af0352)) (q (w 0x7463c832901ae 0x1b405e40fb8232 0x11c1aa81950712 0x522023c0130092) (w 0x1b40c0804985ee 0x3fc07c802d01e2 0x2b40238167057e 0xac02680af01f6)))) (q (q (q (w 0x7408c801501ae 0x56425832918f2 0x7415f80d71771 0x82c018402d8652) (w 0x59c009811902fa 0xca44258c79005a 0x35c1cc80148063 0x2ea00ac01d0652)) (q (w 0xb40b380150122 0xc408c8c791096 0x31e419480d7015e 0x4c0588119003a) (w 0x46406b80af02ce 0x212c1948c79003a 0xca4425802b005a 0x91422d81108027))) (q (q (w 0x4c08c810b011e 0x50409c4015803a 0x7400980150346 0xfec1d083fc8027) (w 0x4d40a086c6802b 0x763b78b291632 0x11741bb82ed186d 0xc1c232402d86f6)) (q (w 0x112c22a84b507da 0x11e4378c568063 0x942026c4c3084d 0x148c3f640ad8b6a) (w 0x172c405853d015f 0x192c10685408163 0x2c7429e829f072e 0x23bc218852301b6))))) (q (q (q (q (w 0x1f5415287ed17a6 0x7421c824b0162 0x80400b40b18ede 0x2f657b80168177) (w 0x36e41f8b831571 0x193a029c0530ecd 0x11c2d940f9855a 0x11e6318b7706ce)) (q (w 0x6c207dc68d068d 0x2ebc4bd8239061e 0x28c0528461068e 0x22742b986070c96) (w 0x1f4644899f0bee 0xb6424886368147 0x227421f839d0a46 0x3fe1a38607121a))) (q (q (w 0x1d32087c0350491 0x90447941359586 0x179c1974163802e 0x4d43a741819476) (w 0x2aa41e681ee826b 0x203c3d7418f82f2 0x68e1628286832b 0x6a63a5810f0e91)) (q (w 0xd601a83690931 0x1bda09ac74b0269 0x148c07f82db055a 0x2245fa41b3880e) (w 0x1d2c0d2875c839b 0x20fa0f7c74f0e9a 0x82e21f820184ba 0x182115c2710435)))) (q (q (q (w 0x94c2328307001e 0x221c43783ed15aa 0x171c2e685010896 0xab44f187e31002) (w 0x1e3c37c800f84e2 0x21f45fb8089021e 0x64c3dc87df05e6 0x64e044801a821f)) (q (w 0x5c2007c407001d 0x1cc0c74239869e 0x6dc12c857a8483 0x5e41bc424588ae) (w 0xc1412282fe8493 0x115c0bc8065094e 0x1fcc156895c848b 0x247a12cc7730e82))) (q (q (w 0x8f4489425d80e6 0x2442bb42878f92 0x1ffc2c8827a853f 0xaf640385810b7a) (w 0x16c15e8b97183d 0x90427880170492 0x244a120c4f1002e 0x1492124c41f17a6)) (q (w 0x12fc15a82b70822 0x1d74291843f122e 0x1bd43a2875b1306 0x8e2162c4870e9e) (w 0x16cc1678abb030a 0xaa415381470b9a 0x84c138851b03ce 0x10fc38487dd0e86)))))) (q (q (q (q (q (w 0x51e06584f11226 0x1cd417fc2ad0a35 0x51e06581470f96 0x1dd4180c43f1225) (w 0xa1c0a383078ece 0x121c12082c50196 0x2c6c1b68428828f 0xe740658b97023e)) (q (w 0x54c425809b02b6 0x5c08281470026 0x97415e414789e2 0x1bc4120c0cb055a) (w 0x5c01d824517ee 0x1d3c0d4815284bb 0xba401580748353 0x3c40db80390ce6))) (q (q (w 0x13dc00186950352 0x10fc4898121017e 0x1d5c39489830eba 0x1d3c3a886f50eb6) (w 0x13c40a3825d09d2 0xc043a1403986c6 0x2e42e240758e6a 0x1b440948169036e)) (q (w 0x1f743e5845705aa 0x2240db815281e3 0x1ffc078412180e6 0x3c613880cb0242) (w 0x4a627483630491 0x1d409480f1060d 0x97401c80cb050e 0xe61b184f1028e)))) (q (q (q (w 0x7fc20d8099016d 0x12cc0b3800100d6 0x115c0d380290b36 0x4c08c8c791652) (w 0xe44258b970652 0x13a41b18105028e 0x193a01cc4f1002e 0x1eec34f8b0904fe)) (q (w 0x19c22a844e80d7 0xc441e188ad01ce 0x245c2e480850a36 0x319415680f71116) (w 0x9c43de852313c6 0x1ec437e86fb0e66 0x2c4a03ac7bb0e9a 0x2e402a4099820a))) (q (q (w 0x54c12981b702d2 0x4842e3800f110e 0xab439987d504e2 0x1d43d787bd048a) (w 0x1d944e087bb0132 0xe437e87b10e9a 0xe61b184f1002e 0x1e6439789e30f35)) (q (w 0x2f7203ac7610e92 0x3a417140b7853e 0xe1c0be86948173 0xffc54788d500ee) (w 0x1ca43ad841d05fa 0x84c1388c0c81cf 0xdda094c8a9080e 0xaa46364147950a))))) (q (q (q (q (w 0xecc170889102a2 0x126433886110b9e 0x21c0a3837b071e 0x1cd439b86f30102) (w 0x41409481cd17ea 0x1cba043c39d0196 0x58c15682410a36 0x1d2408187990f36)) (q (w 0x11aa094c1050ec2 0x39413e817d0686 0xb6c0e184bf056a 0xffc3a781a5087e) (w 0x12dc3ad86f5083a 0x1d2c21f82d881cb 0x3940a986f50e9e 0x1d6c2918487096e))) (q (q (w 0x10fc25d8c3081cb 0x1d2c0f782ed02a6 0x5e42538ab30e9e 0x39423787571886) (w 0x1d143ad875d0a46 0x5a0a8c0390252 0x1fcc0b1cbad0482 0xe3c4fd41a58ee6)) (q (w 0x1cc0a3818f002e 0x32c20381b317ea 0x58c3e54147873a 0x165c0a981470ece) (w 0x58c3f64147896e 0x2eec62141a78ede 0x6940a3846f034e 0x51e01c812902a2)))) (q (q (q (w 0x39c0a980890269 0x260c3ae80e508de 0xe409487450e52 0x20fc0e540e5828e) (w 0x9642e08561100e 0x29a2073c0cb0e82 0x4d620b817d0772 0x4d434b41518d5a)) (q (w 0x6c123815105fe 0x1dd209ac41d05fa 0x54c043872b01b6 0x9c410a8850810f) (w 0x36c2be869681b7 0x84c1238ab302d2 0x4d41ff801b08de 0x32c0738087083a))) (q (q (w 0xe4094814701ca 0x1f14203889a810f 0x1e6a06dc7eb0e7a 0x1e32072c76102c6) (w 0x4843ca823f01fa 0x2f2c03a87ff0b92 0x1e6c15680e50e5e 0x4143b087490206)) (q (w 0x4ba072c0870072 0x115c19e870f0c62 0x274c2c3831f083a 0x253c46e40e788ae) (w 0x5c0748ba68207 0x48607282fd0206 0x4a63a7874b068d 0x194133819f0c22))))))) (q (q (q (q (q (q (w 0x1d5c0908c430eba 0x21c07280e70e8a 0x1cc4d289548243 0xe3c1dc83ad1352) (w 0x32c08288d506f6 0x40c00b841d07fe 0x48404380e505fa 0xe7c0ab89ca825f)) (q (w 0x10ec21e83850362 0x14f429f84610932 0x1f743f981650f96 0x67c34586110caa) (w 0x19401d82670482 0x54c24381d3172e 0x4d462181a6826b 0x3940738121025e))) (q (q (w 0xd642834121810e 0x7c425483b9013a 0xb3c29f841702fa 0xc2e7880b0d2a) (w 0xd1c0df86110c16 0x1d3c37a875107fe 0x1d6c3ae87291306 0x1ffc3e5409d8e8a)) (q (w 0xf1c4d48073134a 0xe1c1dc817d075a 0x10741ff88d506f6 0x259c1ee412f8196) (w 0x235421f839706f6 0x10741ff87670376 0x27409787750196 0x394043841d05fa)))) (q (q (q (w 0x6242ab409d8242 0xadc1678805178e 0x14ac2e785b51016 0x184430587e30192) (w 0x4a421f821b0d3a 0x1d440a9874f0e96 0x260c097c75b0dea 0x21c3a2875d0e52)) (q (w 0x3c43a141358242 0x115c17840f18fe6 0x1f2c1158742828f 0x55e3f987dd02ca) (w 0x1d0411e82d3107d 0x8fc30441638196 0x22a439a843f068e 0x2243ff41a58196))) (q (q (w 0xab40b181a504e2 0xddc17680db02ae 0x82c3b340db8196 0x58e39587750ee6) (w 0x210438640db81b6 0x48406d8152834f 0x39404e8147026a 0x69439e41b1810e)) (q (w 0x1ffc0778584834b 0x55c15681a50112 0x101c4d241578196 0x1cac3b987670112) (w 0x51c0d8837b02ae 0x2740a981350196 0x51e09080e5010e 0x3c60b18bad01e1))))) (q (q (q (q (w 0x36c1bd815715cd 0x2740a9813501e2 0x3940438147002e 0x11bc5dd40878242) (w 0x15f4035409d8df6 0x324c30840db8f5e 0xdec1c784990cfa 0x5c3dd87af141a)) (q (w 0x1d3415680db02a6 0x36c62187b681b7 0x40a04ec7bd013a 0xea400640db85fa) (w 0x90c2ef85e70102 0xe0c1c28449065e 0x1ebc22384990446 0x54c3dd87b10dfa))) (q (q (w 0x18442e3857f01b6 0x99c0cf82cb0bee 0x121c5cb80650cfa 0x2743a687bd055a) (w 0x39c3db8c430f16 0x1d9401c878b013a 0x16843d74081810e 0x1eba04ec41d07fe)) (q (w 0x2740a9879d001e 0x1ef44f185cd10de 0x1d943dd80810e66 0x1bf43d8878b0e9a) (w 0x2bfa007c039010e 0xe9c4804081820a 0x414425812b172e 0x21e00780390102)))) (q (q (q (w 0x14f429c85150501 0x192c32d82110ac6 0x313c42f85590c02 0xf3c3b3843f080e) (w 0x1bdc0098153073a 0x1dcc3ba85230ed2 0x26404385330e8a 0x92c082884b071e)) (q (w 0x26600780390102 0x26404380e715cd 0x4144258b97002e 0x21e01c800f0102) (w 0x2661038209042d 0xe3c08c83a71202 0x204043812b0652 0x3c082884b0072))) (q (q (w 0x2661c78098813b 0x1d9c1d3801d1886 0x2040438329013a 0xe400781191096) (w 0x10743a5400f820a 0x10740a9403987fe 0x29a043c3ff080e 0x63c00b409d8776)) (q (w 0x3965d28016814f 0x133a078c55d0969 0x8c015809504be 0x7b446e818f01da) (w 0x112c231402b82f2 0x2efc1c840ed86fa 0xbe0a2802f0412 0x30fa081cb97135d)))))) (q (q (q (q (q (w 0x1d242788017172e 0x7b427d82048243 0x3c0828adf02f2 0x11a45254135972e) (w 0x18642f68031028f 0x78414a810700ce 0x21bc2a38449007a 0x16ec44e890d115a)) (q (w 0xb342e385c90b9a 0x77415684b70842 0x1be43c682df0f36 0x4d400b84f10f1e) (w 0xc600784870242 0xf625784030c45 0x486063808505c1 0x4d60d082e10b39))) (q (q (w 0x246c0b84157810a 0x31920b1c5990e4e 0x2a3413882ff020e 0x30fc609810514aa) (w 0x4842ec41078062 0x2f2c3cd82ff18ca 0x304c08386f90e5e 0x30fc01884b7090e)) (q (w 0xc44456844e820f 0x41a090c5c90786 0x179c0a34107963e 0x103c18c832f0c2e) (w 0x21bc29e80ed13aa 0x17341f0890d1016 0xb3c0d485c70b96 0x1d440078421090e)))) (q (q (q (w 0x1d6c291874f0e92 0x10440c4803c831f 0x148c327891701ee 0x67e22a8462807b) (w 0x2144ea8369062e 0x202c444860b00fe 0x7f40c481850a76 0xad437a87510086)) (q (w 0xf4278875d056e 0x1d3c3ae8523031e 0x1d243ad87291306 0xc425b84870ea2) (w 0xfc170403d820e 0xe5c28984690c2e 0x63e25b84390866 0xf140de837f07d1))) (q (q (w 0x23042a389c308c6 0x21bc14880ed031e 0x31c2dd890d115a 0x171c2e485cd017e) (w 0x84c25b8a3d08ea 0x63c2a441a1855a 0x7f431f865b0382 0x68c13485bf0b76)) (q (w 0xab410984b7030e 0x55a0c7c0c7017e 0x63c4318c650372 0x68410984b7018e) (w 0x112423483a482af 0xc5c23186190bda 0x276401f836900fe 0x1584437863f0212))))) (q (q (q (q (w 0x55c12c85c10b7e 0x1c1c3ec84b70842 0x1043a082130fe6 0x17a40a341578f32) (w 0x100c16e84070c2e 0x3b44ea84490f06 0x22b4405886f0c4e 0x17242e585cd121a)) (q (w 0x51e29187370b8e 0xfc1b48067033d 0x21bc14a89d5031f 0x151433286630ac6) (w 0x61c0fe81c10372 0x51c0508a3d146e 0x1bcc3a182ad0a46 0x12dc21084870e6e))) (q (q (w 0x87c1818a42828f 0x5a403981530d9a 0x21445bb8805025a 0xb3c2e388870b76) (w 0x1eaa096c2710426 0xbc23188b50872 0x2d45f3814506d2 0x221c437864b13aa)) (q (w 0x60c0c28abb0b66 0xa9415482a703fa 0x1c241388043090e 0x30436680bf0fba) (w 0x6e41708162805f 0x2ddc148800b030a 0x171c44385bb10a2 0x121c063802f0faa)))) (q (q (q (w 0x1c241388213096e 0x4d427f402f8fba 0x61455d85af0b7a 0xa9c03f808503fa) (w 0xbc28d81e70552 0x12dc38487dd025a 0xbe13882130086 0x11e405ac31708a9)) (q (w 0x31c0a780850822 0x319432780f7122e 0xab429182ff10c6 0x84c138802f025b) (w 0xf40ab8041028e 0x3c01881070086 0x112c030402f890e 0x245c042854f0822))) (q (q (w 0xbfc632890d0c9e 0x1e6c2e38213055a 0x1d43978bcb05be 0x55c017878f0df2) (w 0x41c01e8043090e 0x482017c00f0062 0x193c07b89170182 0xab429182ff13c6)) (q (w 0x1f243e587350b0a 0xc401e802f0f7e 0x54a017c00f0842 0xc63cc8407016e) (w 0xf6082824501c9 0x4cc01e81a90e51 0x26ba01ec02f001e 0x2762021c02f048a))))))))) (q (q (q (q (q (q (q (q (w 0x17342bf886f031e 0x2de1778a3d0b8e 0x9a425a83d90c41 0x181c16580ed030e) (w 0x16042bf88ad0b8e 0x22741de40c18802 0x19c30380e58bda 0xfc1b780c7031e)) (q (w 0x2dc14d80c113b2 0x1c1c3a087f3055a 0xa6a05bc2ef0fb2 0x10c0c980b7080e) (w 0x3c210813302a6 0x392021c03d005e 0xfc1b780c700ce 0x64c4f188010b8e))) (q (q (w 0x5c12287350b0a 0x1f2c0a982ad0082 0xbc00784210266 0x10c3e486ff007a) (w 0x1aec21c8a42807b 0xab40ee82351182 0xfe3cc879b080e 0xc341a5852d0019)) (q (w 0x14fc24c8223072e 0x2274405886f0a32 0x172c2e685210a52 0x121c51b888b0b8e) (w 0x5a006c407055a 0x2f2c01f8043848a 0x4cc3cd8153001a 0x1e643a4878f001e)))) (q (q (q (w 0x474017803d0f1a 0x16d43cb400d801e 0x143c03981690c86 0xbec23383fb094a) (w 0xc0c2588419146a 0x1dd429180070d6e 0x1cac10987690dee 0x290c35b402f8e8a)) (q (w 0x3c0178775000e 0x84c3b987690dee 0x2692003c7450e56 0x22419b80bf0ad6) (w 0x14c0038153080e 0x4145f8805b0e56 0x1d843b38773001e 0x1e007833f001a))) (q (q (w 0x2fc401d80350e55 0x1c0998153080e 0x1d843b38773001e 0x1e007811d001a) (w 0x212a006c3af00a9 0x1c0828aff0206 0x58c1a882d6805f 0xa442a2853d0372)) (q (w 0x148c42981890c4e 0x192c19d80f5055a 0x221c2de88ad0b8e 0x84c40284f10b5e) (w 0x2bfc017811f0b0a 0x26c0a984b7090e 0x1efc37f801302b6 0x47400381050256))))) (q (q (q (q (w 0x2ecc00b402f801e 0x3c57f845709e2 0x4740178007020a 0x4740038069001e) (w 0x7041f44007801e 0x151407689d50892 0x22b44378a3d0c4e 0x195432686530b9e)) (q (w 0x1a9a017c523055a 0x9fc2038aa918a2 0xbc29d853904ce 0x11bc30184a909d2) (w 0x8344f5402f8a46 0x14e4133864d16e2 0xbc3ca803101f2 0x12a437882ad0a46))) (q (q (w 0xbcc237860302f2 0xbe316801717ee 0xc63e887030169 0x84c138812d0de1) (w 0x107c5fb802f10fa 0x2ca2017c00705e6 0x414017803585ca 0x103c263402f800e)) (q (w 0xf607689d506ae 0xbe003802f0fbd 0x15241a684db01e1 0xfe332861108c6) (w 0xbe007811d005d 0x3c08e800705e5 0x19e0038bf680b7 0x2bcc11d8af502cd)))) (q (q (q (w 0x18b400b806502f2 0xbc00783b1000e 0x2d65cb801680d3 0x14ba05bc1bf02e5) (w 0x12a421c88db14ae 0x227443787590446 0x17342e785210b76 0xab451b888b0b8e)) (q (w 0x5c03282670de2 0x1c00784070c5a 0x1a40a98067005e 0x1a6003841f00b6) (w 0x212c095802b0a6d 0x1a408c80130652 0x1fc18b402b820a 0xf40c78801010a))) (q (q (w 0x13a44ea87d10e06 0x173443782ad04e2 0x12f4497403d93c6 0x1aec56c8beb136a) (w 0x2a2c1294069820a 0x3641ea80730ba6 0x22b401e879500d2 0x278c2e385c9110e)) (q (w 0xf600d82710de2 0xf40a9810f0de1 0x1c007810500ce 0x2e64015805b005e) (w 0xd4003841f000e 0x3c08e8007020a 0x1cc290804c8057 0xec41ff89a90a7a)))))) (q (q (q (q (q (w 0x1c3ef402f883a 0x3e007811d0056 0x214414b816d0a09 0x122a015c8870b76) (w 0x5a01ac8870b76 0x81c4c4403d8906 0x9342a2404d802e 0x644e6807480b7)) (q (w 0x245c33282710b9e 0xab450185230c4e 0xefa033c7cd184e 0x309400b80671766) (w 0x1a600784731466 0x7c40f5802309a1 0x142c54940c1947a 0x16ec43c88ad04f6))) (q (q (w 0x36615685c70b92 0x25bc18583450781 0x196c507834708c6 0x17042dd85ff10de) (w 0x32c06c80c104b2 0xd8c00787bb0b52 0x4743ad87f3055a 0x3c3f284ef002e)) (q (w 0x1d2c07f40c1896e 0x3152072c6f502a6 0xe5c247825300e6 0x21e440584230a76) (w 0x1844303860b0b6a 0x12541f484630692 0x12fc208840f0a86 0xe0c0fe40ed887e)))) (q (q (q (w 0x118c29d84ad07b6 0x198c330886f1016 0x12fc20784ef01da 0x125423140ed887e) (w 0x17242e688ad10de 0x103c20880ed059e 0x245c25f82b5056e 0x10fc00c87291306)) (q (w 0x1d5429186f50ea2 0x3c608e874c81db 0x12dc007875d01da 0x2142076c0690182) (w 0x13fc2df855f03b2 0x3d610984d50336 0x214427f81850a09 0xa9c10985b50ac6))) (q (q (w 0x3d2081c51b0552 0x40c3008a0f064e 0xac2e340f5896e 0x2e12015c271059e) (w 0x104418c81590306 0x10f421d83db0a7e 0x7c408180f50caa 0x146c15382a90056)) (q (w 0x643a1821304e2 0x1f7438484ef002e 0x11cc3de87e717f2 0x1a406084b7001e) (w 0x9f4282402b81da 0x245c39b81b90142 0x21d417f80cf01b2 0xab429180cb087e))))) (q (q (q (q (w 0x171c247881081b3 0x1ccc13889e301ee 0x3d615685230f6a 0x6407a8bad01b1) (w 0x30425b800f0056 0x1a408e80ed00d2 0x66c55280108057 0x5c1568523019e)) (q (w 0x16ec32d805a8023 0x404106839304f6 0x9e413382ad0dfe 0x1f2413f86a104fa) (w 0x1114291806916a6 0x65417f87350022 0x3c3e184ef0f5e 0xac3a787c90f96))) (q (q (w 0x12ac1f4405b896e 0x202c2a2853b1896 0x17242e585bb115a 0x110c02d8a370b8e) (w 0x1ebc0ca8011088a 0xab43e48523096e 0x1f0c277874f0f96 0x1a408e800f0056)) (q (w 0xae0078c210023 0x16e0078011046d 0xc4404289eb0061 0x319448b85c9018e) (w 0x278c17f80f701f2 0x643b8821304e2 0xac156805b0a46 0x317c00780110f5a)))) (q (q (q (w 0xb2a008c00f0022 0x443ba402b8b12 0x2fc24f85328063 0x440078987152e) (w 0x150c04289f880b7 0x17fc32d81091356 0x190c320890d106e 0x9cc2824069887e)) (q (w 0x158c14782968183 0x31e21f85430cca 0x118c230830b0929 0x2aec060829681b3) (w 0xabc30885b50ac6 0x10fc10983d70562 0xd3418583e88183 0x31c060846308c2))) (q (q (w 0xe6c034850f0926 0xf5c2ac82b10746 0x10fc00c872b0426 0x148c3a287690dee) (w 0x13bc00b84ed09ce 0x16ec4f640698eda 0x84c48482970872 0x66c26b80190e56)) (q (w 0x1d9419c84d5099a 0x1d14239805b00d2 0x2a5c3b980310a46 0x1d9c0078011130e) (w 0x5b442840118022 0x2f8407580028063 0x1d6c37a87510d2a 0x16e16384988007))))))) (q (q (q (q (q (q (w 0x1a6523822f04a1 0x120402f80310aa9 0xc60648069010a 0x17e23e847b0a89) (w 0x168a042c0190e9d 0xc2060c43f10de 0x16cc16580a1056e 0x3043d640318b9a)) (q (w 0x1d34018874f0f9a 0x21439486f50ea2 0x2fc24f875b0eaa 0x1a2018c7ad0f9a) (w 0x160c15b80630abe 0x42440081e7158e 0xdd417b803280c7 0x1cc39183b9002a))) (q (q (w 0x1d44001843f00c6 0x4bc3a7875b0dea 0x2144c180310e52 0x1d6c3e687ad0eaa) (w 0x3c400780110eba 0x2f2a001c00f0f9a 0x122018c271139a 0x3082019c0150e46)) (q (w 0x13bc00b8c2709fa 0xfaa024c00f0fce 0x172403a4063817e 0x441568019039e) (w 0x2e5406589131406 0x12400783bf0006 0x522034c00f184a 0x13bc64840858cce)))) (q (q (q (w 0x30627e80168143 0x212063c1050142 0x21639182f70772 0x3c00180c70091) (w 0x73c2e4406980d2 0x317c00c877113c6 0x3c0348237185a 0xc02482ad0022)) (q (w 0x31e08e8a0280d3 0x26b2064c0191849 0x83415c84270872 0xec44008251017e) (w 0x32c0398a9e8197 0x221c15683b10036 0x28dc2e488ad0b8e 0x101c03188008197))) (q (q (w 0x28dc06581530326 0xab461280c90062 0xc0248069018e 0x1a408e800f0022) (w 0x2682018c7750007 0x12621f80ef0bf6 0x1dc00a80850d2d 0x54a00ac04900e6)) (q (w 0x6439580150402 0x1d943a2843f152e 0x3c3b980310ece 0xc4c380110006) (w 0x47454b4011801e 0xe008800f0006 0xe3c027851706ed 0x13bc6128017040e))))) (q (q (q (q (w 0x4142ad8c791096 0x4ac0098119001e 0x6443b340118006 0x5c1038991009e) (w 0x2a5c277884b071e 0x46400887730eda 0xe082800f0006 0xfe41fd83ab0aa1)) (q (w 0x148c3dd400f82fa 0xc7a008c50f0f7a 0x8402a40158bd6 0x310c00e89008043) (w 0x7600e87c48063 0x115c0068a4f0291 0x22c32c8bd0801b 0x1d34094875c8093))) (q (q (w 0x44c0118a76809f 0x15620380fe8047 0x18e06f833f0769 0x362034c407181d) (w 0x2f440084085881e 0x28a44a140118426 0xcfc2178435072e 0x1e6407e8222818f)) (q (w 0xffc20e88028197 0x11e13a804681b3 0x3ae35687c70f79 0x1fcc3cd807d008d) (w 0x36459540478d5a 0x2aec118853a81b3 0x5a076c2130a46 0x5e400b40ef835e)))) (q (q (q (w 0x3d6470801681e3 0x5a07bc97f002d 0x74c4f0410192b6 0x41655680168207) (w 0x2ad2083c1d302f5 0x29d400b410f83a6 0x4a646e80168243 0x5a096c36b002d)) (q (w 0x21ac00b412f938e 0x51653f8016826b 0x5a0a3c6ab002d 0x11fc00b4045808a) (w 0x55e6458016829f 0x5a0adc6fb002d 0x74c30941638b5a 0x5e645d801682db))) (q (q (w 0x5a0bdc54b002d 0x122400b417d9482 0x2a605480168307 0x5a032c065002d) (w 0xb0c00b41858406 0x6264518016830f 0x5a037c06f002d 0x2a7400b418f94f2)) (q (w 0x64e0e984de8323 0x12e20cac2a1002d 0xd6c00b419f83a6 0x5d60ba80168343) (w 0x5a018c1d30061 0x74c05c41a591be 0x8e01180168173 0x5a06dc0db002d)))))) (q (q (q (q (q (w 0xd400b40998132 0x4e0098152802f 0xd605486550a79 0x2a62338bd108ad) (w 0x6a6386885508d9 0x5620d0c1a10225 0x135c26040cd819a 0xce426a84cd0336)) (q (w 0x245c3d1801282b3 0x1bbc15686df18f6 0x152426b8162835f 0x28dc05085c9115a) (w 0x28636b82ad1302 0x13bc0ba817f1871 0x47463d80a11096 0x1b5437786e70dc2))) (q (q (w 0xc12588e30006 0x2ddc28680168143 0x58e437805a802f 0x63a0bac0d5093d) (w 0x6c6125817f89de 0x143428d41b98eda 0x9c436688e90566 0x17340b189028377)) (q (w 0x1b34474862f0fc6 0x25bc3da416384e2 0x84c29180ed02b2 0x92c0c740ed88e6) (w 0x2fc21c8a4c82b3 0x49c0af86490d8a 0x23c01941278672 0x49c3da83471006)))) (q (q (q (w 0x1ed2019c1531432 0xcc203805b01f6 0x202c43784ef01da 0x221c2dd890d115a) (w 0x171c2e485cb0b9a 0x18ac1a989e3055a 0x6e413880a102b2 0xcc51981588067)) (q (w 0xf2444e81808067 0x1f543f1888b0b8e 0x5fc3e140a184e2 0x28ca019c24b0066) (w 0xcc0c780090bc2 0x6c43e140338496 0x6c43f240338066 0x11dc28740338066))) (q (q (w 0x277408b40ed88fa 0x31942e380730b76 0x19ca093c2ad146e 0x1d1424d813d0282) (w 0xbd41f7413d8e9e 0x566303889d10f2 0x17dc137807d0159 0x2052056c0eb0d5a)) (q (w 0x2fb434b8c490812 0x50c0bd40eb8d6e 0x2ae05586d682bf 0xb220bdc0970ff5) (w 0x66c0f8829110c2 0x6ba0bfcc3b128e 0x3da0c0c6ed124e 0x960128bef0e7e))))) (q (q (q (q (w 0x1e4c04380f90ddd 0x1b5c36a824b0dda 0x31a07bc033000e 0x171c48b890d0872) (w 0x249c0c089e3055a 0x92c37687930dde 0xd2063c2130dae 0x7a43778927055a)) (q (w 0x31c009884b080e 0x92c37687930dc2 0x5545cd40358dae 0xb842cc859d02e2) (w 0x1c01a86d4818f 0x31c43a640358066 0x206421f837b0702 0x19cc5b78be10a3a))) (q (q (w 0x260c3ad874f0282 0x24fc53541558496 0x1d3452f80d50e92 0x1a7440c843f06f6) (w 0x1d3c0aa81530e96 0x55612589830eb6 0x55412d838d0d69 0x1d144c1875d0a46)) (q (w 0x556125874f0eb6 0x1a7421f80630ec9 0x1bc3ba81530a46 0x5c45f683c682e3) (w 0x54a0b8c7730496 0x1adc037877500d2 0xcc3b9876702e2 0xd020b8c03502aa)))) (q (q (q (w 0x63e06a892117de 0x7e40fd85b50471 0x1c2452d83710c22 0x6be5f3868b0fba) (w 0x2a1c0d785271031 0x9c42438be70b2e 0x9c4109818f024e 0x1842a7418f97da)) (q (w 0x105403d890d06a2 0x31942e3802b122e 0x148c15682ff01f2 0x1bfc3df87cb13c6) (w 0x5045f6818f0d42 0x2b203dc2710426 0x3e45f6804702ea 0x11e1388213080e))) (q (q (w 0x1f2c4f185b101f1 0x84c03d8153008e 0x164063404784e2 0x2aec5bb814d0016) (w 0x146c2e388870b76 0x9c4023825b0faa 0x84c0198487096e 0x2e0b8803502aa)) (q (w 0x221c55d816902fd 0xab41098a370b8e 0x2fb449640478fe6 0x20840d14047808e) (w 0xe7a02cc88308c6 0x17541ba8377013a 0xe0c1c083850f32 0x57c344805906f6)))))))) (q (q (q (q (q (w 0x1fcc5f48127125a 0x1f643e480470d96 0x12dc0aa81710016 0x2e01a8033090e) (w 0x42a023c01f0ecd 0x2c33a813102be 0x5a4251400b806a 0x21441f380a9178e)) (q (w 0x221c44e890d1016 0x1e8201ac5c70b96 0xc8c2e8846903b6 0xd43ea82cf054e) (w 0x84c24384b7073a 0x65c429403584e2 0xab42e785b50ac6 0x1ee23384f280b3))) (q (q (w 0x181c2da890d02d5 0xd1c15782b10c22 0x1dd43b2852305b6 0x1bdc24384b714ca) (w 0xf7a04ec2130ed2 0x2a619c80d500a2 0x6cc60787650d6e 0x21c04e81530eea)) (q (w 0x12dc3b384f111e2 0x1b5c3b987450016 0x1d3204ec033000e 0x206421f837b14be) (w 0xe43ae8523097e 0x1d6c4c1874f0e92 0x1b8407b86da815b 0x2142063c033000e)))) (q (q (q (w 0x221c2dd829103be 0x1d43cd85c7055a 0x15a203ac4f10496 0x3a434540f78a6a) (w 0x3e43e5815101ee 0x9c420e82fd07fe 0xd405487bc81d3 0x1c243ee816502c6)) (q (w 0x153a01ac1530f96 0x319402c83e30c86 0x3a40a9803501f2 0x84c019827100ea) (w 0xd600584f1018e 0x23f41a381d714e5 0x107453283ff0f76 0x1d615684f10f32))) (q (q (w 0x16404186430091 0x13744e1404998ca 0x174418c855d0646 0x118a041c6170c32) (w 0x196c51e80a9890a 0x190448685cf10de 0x20c23480110c86 0x1014024826d04d2)) (q (w 0x1eec11e82d90802 0x1fcc03a8153023a 0x1c1c3ec87c90f32 0x92c0568213006a) (w 0x2740198487096e 0x1d3a008c00b09e2 0x95201ac09b003e 0x1b5a024c08b02de))))) (q (q (q (q (w 0x83c57f4047808e 0x1eba03ac84b0302 0x190c55c850f00f6 0x1e343e5852300b2) (w 0x4c1388075003e 0xd402384f10426 0xcc00380110016 0x1bb400f87c88017)) (q (w 0x4401980070016 0x460a180968017 0xd622b816d036d 0x1cc1f682ed020d) (w 0x16622b8134808f 0x40c0ae82250359 0x16422b800d0962 0x1d62628102801b))) (q (q (w 0x14fc29084a90796 0x1ee20384570d3a 0x185435b813f1799 0x41a041c51f041a) (w 0x20c04ec14905f2 0x1ec13383c7008e 0x182c2b1889d1016 0x10fc1a386110c0e)) (q (w 0x1dd43b284070b0e 0x115c3a2876711e2 0x16401a801502a6 0x5600680071666) (w 0x10fc305880b00f5 0x1d3c3ae874d009e 0x3402c803502a6 0x2f1c2548074808f)))) (q (q (q (w 0x147c125803502a6 0x13e005803308ae 0x16d416781db049d 0x83402786550b9e) (w 0x2c02c84570a3e 0x272027c2710066 0x1a7407e80758b0e 0x115c02785310a42)) (q (w 0x13c4006803502a6 0xcc005824b00b2 0x77c127404f84e2 0x83444385bb0522) (w 0xab44f1851f0b8e 0x13c3c687cb00ea 0x13c400a8271008e 0xcc005805908ae))) (q (q (w 0x14d416840158496 0x196c05482cc808f 0x332027c5c70c0e 0x1241488293033a) (w 0xd1a024c8870b76 0x124303804f080a 0x834023826d04d2 0x1e6403a83bb0a3e)) (q (w 0x1f243f982ad09e2 0x1d6c3b987070fb2 0x3400a87bb047a 0x16401a815308ae) (w 0x3612580330016 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1058472920119418994),(1,1523743),(2,6509830169),(3,129208119935007),(4,9664471073),(5,129205099454519),(6,129205098962976),(7,8523382168583398432918),(8,7896026207201227104401),(9,704545),(11,562197980963429750360708189828344537563182),(12,126456119107681),(13,1490998),(14,15704342561),(15,129203287367713),(16,71032915230468907488960626),(17,1035927980592062510),(18,1058459722288357422),(20,8671010166018542215282),(21,37783211994006760236449824),(22,34396107108227596510252867912024383510),(23,62480003920862672815812206777862651959),(24,15703859233),(25,129208052826167),(28,1040445325859037242),(29,127005874454574),(30,113812742389806),(31,39461938150166757315176349699717342854711643226144),(33,71032915225965307928395822),(34,932333643954790446),(37,4464548965583463874585),(38,824238454522781742),(40,127007486197961),(41,8670789456647290773568),(42,20771641890459601515178759533948583968),(43,12215115830),(44,129208119345198),(45,871580820129416288927610495008),(46,8523377664983972364403),(47,208915598712892),(48,247616118444883924500303011846),(49,1058466323317907571),(50,1040432681274196014),(51,569514684613691842565683814432),(52,309521584070576445207083221021),(53,4421941665151181959016831261311008),(55,69823398898804058761838624),(56,15705358542),(60,777500097263769103972054827067),(64,113254932422687),(66,517287686287241817771462964808039732551712),(67,1040445321497026649),(76,70729798219245426123612206),(77,102265185058849),(79,10671489057),(80,90553363750259384712343385261445972170757882067214368),(81,164715609056293214608402239853931062886425),(83,127005875159086),(85,120410415300638),(87,1053908841110855786),(88,4746383463504526401794694638403639),(89,55616786528941771532173456),(90,127005875118126),(91,5755947154283021475896),(92,1053956125546111007),(93,11879686190),(94,102815948292142),(96,15772278830),(98,981870488727281691),(100,126457663119481),(101,106393515834298360130027552),(103,37783211921946417352228890),(108,113809654857817),(109,1040449725315604526),(114,291312613170826140725188003059089172545568),(115,8671010166018072305778),(117,30243162091989345605532921180316762140),(118,203417369485362),(119,12550758446),(120,127005875298350),(121,940939013525403961419945697309),(122,7896143326083057901614),(124,309521584070535900715809177632),(125,309514329630174497402702463008),(126,981897974974750798),(127,170161290366645055612344402610657182367776),(128,11409891374),(130,968388282986971182),(131,1040455772025569327),(133,10470228001),(134,716157013416132753),(135,8523413693780991590447),(141,11140472878),(142,1794255),(143,12214255649),(144,13892804654),(145,50475051293364720217825302),(146,11409694766),(147,393702715667657787947958591520),(148,127005875322926),(150,15771852846),(151,12282306606),(152,10470162465),(153,1058472920723677298),(155,11806208971389616201745),(156,10201727009),(158,102265252167713),(160,10671595665),(162,127005002899502),(163,120409074057262),(167,824257699667869742),(169,1753174),(171,8670902060382340440110),(172,106695340947418739758481430),(173,129208119910446),(175,87421443252270),(176,1040449725315604639),(179,12081004712),(185,1277980),(188,8523413693231168675886),(189,963870386487009432),(190,126456388042798),(193,12550660142),(194,1967621539120206919593305221365786),(195,4685796232326922408824597243158574),(196,11812577326),(198,30908242676918713102727459530913218592),(200,11141341230),(201,86869069389854),(202,1040449725315547182),(204,102816619053134),(207,71032915266509249379713071),(208,87971601547310),(210,127007217606702),(211,103370832354897106768945177),(212,846844687145160997130964754457),(217,20771641890459601515178759533948788768),(219,1058472920454709362),(221,3225289401754037674122418844000288),(223,4612122915974116999197),(226,128655074705455),(227,126457662865432),(228,127008023109655),(232,129206173802669),(234,124252666609715),(242,986391685038006431),(244,11879456814),(263,129207314800785),(268,124258908258418),(272,102816485367922),(273,12987052816778924843040),(275,8670811987840037240947),(276,8523233532751855820915),(278,71946777714159531832689697108019986472),(282,4612122915974116933661),(283,15705358456),(286,14630715485),(299,15435825199),(301,12483526717),(305,8523238036351483216022),(309,123617129618052973334986786),(315,11806208973589042167833),(321,119854821253149),(325,1058472920723611762),(326,8633913962000344662043),(348,990912328974418034),(352,9664659489),(360,309514329630138468605683499040),(364,156547503123621811077211596800599508926496),(367,113257550340174),(371,128658296987802),(373,14832836817),(377,15705161848),(386,127008761258150),(393,1062978720179241074),(398,127008023109782),(400,12765849526525684760635),(404,10604478497),(405,1486246156383649867),(406,128658296782878),(407,1747451636638908488),(408,986403230916870298),(409,711652310518538270),(411,542278793642921171429886263318),(413,10604216353),(419,12987070831177367224352),(431,126457662898204),(441,130869429999517199419834399),(458,8523382168583801094294),(467,15772278929),(471,120410819158130),(472,120410953375858),(476,14228791503),(483,12215058489),(492,36272091640008665385730100),(498,15839617250),(501,794823699591872109683300106262),(504,8670956116774760177821),(526,127008090284239),(527,15705161824),(531,134154512908402),(534,12987489691780497276944),(539,11437499269896189689875),(555,129208120270962),(556,100616052662425),(557,102814739865633),(559,1823983689890258962),(564,194620672491619),(565,32947139636544433371283490),(566,11437526309087280939033),(567,15705333875),(568,15705358563),(569,15436898419),(587,129207784399021),(588,12987052816778589241376),(591,129207314800794),(602,15052993577442018517068),(607,36574286124867380446691360),(612,1666447868389384290),(613,129208053096635),(634,529884280459922632698105167897),(640,849264650346164774728439889952),(644,309521584070553915114050027549),(652,1099007517198532722),(663,777500097263769101223275757627),(678,767592950577837568706499502102),(679,13651153631026661179442),(681,8338914727845095194738),(686,15089887040847405711394),(689,3547451),(690,986406528176349298),(692,36573585072016539659739153),(696,3514649),(699,837770147146154099),(702,127008023109785),(703,3383583),(706,12214599737),(709,1017933376915914866),(713,13873000950870357991480),(715,129208120172751),(717,71032952232058840738758770),(722,31738066224962816346259490),(724,119854821285981),(730,3547447),(731,824246153520562329),(733,3383611),(734,3416379),(743,3547457),(747,113652309244507546731610189),(753,3187019),(759,963220717485135060304172531784),(767,3514715),(775,299616249703454172813558284317),(783,129205234262173),(787,14020088512500852293692),(788,968374537346556018),(790,15705161775),(796,986406526565662834),(797,986375740105891990),(802,8486484176836486152307),(811,10738720925),(815,309521584070576447957808676896),(823,27808651550416138681237526),(829,15385102504420222361626),(835,842273747041992818),(839,711652308370792478),(846,36574286124867380379582496),(868,1058473471284396146),(888,15705161852),(903,8338910223695510675570),(905,981863890114289680),(907,15436021807),(909,129208119681138),(911,981871586695684126),(913,968391028141899890),(914,1059731987518848873676346228762),(940,15939040835254534996024),(975,963870386419859479),(978,12987543773460409483296),(982,128658297012282),(988,128656685604951),(998,126457663143994),(1002,11806461178467179749408),(1003,12986944725439192760337),(1007,15705161792),(1009,299610809352780439751368302624),(1012,299610809168213914324107051039),(1015,1062978719843835950),(1018,259998238514953939953316651042),(1021,10671595670),(1029,3449209),(1036,36574286124865180886564896),(1039,4464580488031405129753),(1041,819740898450939932),(1042,36574286084320138245832736),(1045,13892149319),(1054,8523418198480667705551),(1056,13960339527),(1061,10604380193),(1063,118209782210714),(1071,1022601344229814078840305811543),(1074,120410953146527),(1079,3514721),(1080,2892097),(1082,309520072249192106574746091552),(1084,3383643),(1086,128656686366774),(1088,386275075653531635507761176635),(1091,3383607),(1093,36574286084320138514333728),(1094,2629943),(1095,19647073926779507122053142),(1102,3383639),(1110,3416445),(1111,12550668447),(1116,1860035030454681622),(1123,1044962122311065646),(1131,96718677547955175890878481),(1139,128656686170142),(1144,13824950319),(1146,96718529974000387191210001),(1149,309521584070549411513952895005),(1150,309514329630174497402702397472),(1151,15704260655),(1153,14631010397),(1158,3383667),(1162,995399433578709153),(1163,37783211921949166198521888),(1166,102816753819802),(1168,14698152095),(1171,86869271273502),(1172,128649974456375),(1173,986400482137440410),(1174,83567246254135),(1182,11812552750),(1183,87421711761553),(1185,15772434587),(1186,11474271174598773309472),(1187,11812519982),(1188,309521583664748077784295014425),(1198,11585073225236054728730),(1199,37782916796570231252451357),(1200,927808051544481870),(1202,1396207697464320022),(1206,127008023109834),(1216,100066161795102),(1217,102266795671609),(1219,15705358400),(1221,927827290380312637),(1233,134702725243050),(1240,15435563055),(1243,118208171548817),(1244,126458200187035),(1248,128657491869786),(1252,13825212463),(1257,127008761110697),(1265,96718677800160054364004384),(1271,2535600816706162261670369016897568),(1272,10671570977),(1281,15436726392),(1286,15772287183),(1288,15906726095),(1290,927841589400092719),(1291,102816485294234),(1299,972895731106177177),(1302,11806713413031996907552),(1303,129207382007967),(1305,15436726319),(1307,11806479192865622130720),(1310,11806479192865622065184),(1319,129207784661197),(1329,1103511116020621519),(1330,1058472920723677391),(1345,29319845736440270149992480),(1351,571996609764109550677930729494),(1355,15436726336),(1369,1040455773166624934),(1373,11437499272096421175334),(1378,113259362123823),(1382,11585118260682304167978),(1384,113260302041135),(1385,113260301647919),(1392,113260301385775),(1395,15703998511),(1396,129205234262175),(1410,87421577068602),(1413,981886983817895994),(1429,14362542169),(1433,1058472916629209118),(1437,14698143894),(1439,571996609764109550677863374870),(1445,215421213946507966182341214239),(1450,128653061644312),(1462,129207314825403),(1471,15705358383),(1472,927827290380279867),(1487,819734301381173264),(1493,8043708243427744768027),(1499,240186664156269352916145717279),(1507,113643491624268673533354039),(1509,113261912113209),(1511,11806735945873540644896),(1513,1053962166686457949),(1516,11843372698607375024160),(1518,927825092632322126),(1519,15200680130468276559932),(1524,85769960824925),(1526,10671595673),(1527,15771983918),(1531,128656686399546),(1539,129207784521915),(1540,113260301246494),(1541,126454440779806),(1543,309521584070576445756839034909),(1544,126454038126616),(1549,1562782060006227994),(1552,15705358460),(1554,15436726368),(1555,15436726396),(1557,128658296766492),(1558,128658297274458),(1565,11409866798),(1575,12765664863547799822362),(1582,1035914782559707169),(1583,15705358432),(1586,309519768837001462063827255318),(1596,10604445729),(1599,12550627421),(1601,113259361861663),(1604,12618009843414642122777)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2568064 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x202c12781d50a79 0x56308860b0b6a 0xd60b484a90d91 0x13c43c680210229) (w 0x2ccc02c8119003e 0xcc005800d000e 0x4f404d40078496 0x3600189268017)) (q (w 0x107200fcbed02f5 0x6343a64021907a 0x1cc4b281908067 0x11e08c81150226) (w 0x2a0a024c191022d 0x2c2c1ce860f1056 0x1ad40a9811d0e9a 0x2c3a78bed0afa))) (q (q (w 0x1660c3831c809f 0x5a03ac2a90b49 0x5e1388213110e 0x3141558c1b189d) (w 0x47436582830f76 0x9c4093407b97da 0x30840018237065a 0x20e00387ad130e)) (q (w 0x2462e815f0d49 0x317c4c384e70276 0x1c041801d0062 0x24b40af82c0803b) (w 0x282023c04704e2 0x101c225848d0956 0x154c0a987e3178e 0x317c00e84710842)))) (q (q (q (w 0x22b402f85cb1016 0x8c08c89e30b92 0x92c5bf8003065a 0x261c3d682ad046e) (w 0x54a041c0071842 0xb44111837b020a 0x1f840418c2d17a6 0x17344378c5f04e2)) (q (w 0xcb4011811913c6 0x92c0388b7f0006 0x8dc3d689871842 0x21040504083800e) (w 0xdec225809b861a 0x1e943f18bc7080e 0x11c4210855302a6 0x172c4058c5f003a))) (q (q (w 0x22b402f85cd10de 0x8c08c89e30b92 0x1c45bf8003065a 0x1eb415682370496) (w 0x139c0038c21130e 0x4fc615401d8106 0x30b41a380f301b2 0x21bc04184e7003a)) (q (w 0x17342dd8879115a 0x317c4f185c70b92 0x8dc19680230232 0x261c610824b0006) (w 0x1c03887ad16fe 0x54c21f80ea803b 0x2ac0378c0f0eca 0x1b5c3b384eb010e))))) (q (q (q (q (w 0x1dbc3ef87750ee6 0x74003824b0e8a 0xdec0d340238006 0x20640a986950a02) (w 0x1640278523097e 0x1d3c36a84eb0072 0x2fdc3ae875b1306 0xc00e824b0eae)) (q (w 0x13e011800708de 0x88c356807d0059 0x54c5f686070932 0x1640dd8271002e) (w 0x1f2c37887f30dde 0x164c250401788de 0x25741488169051a 0x221c2dd880b1576))) (q (q (w 0x7451b85c70b96 0x84c003846f0006 0x164179402d855a 0x92c016898104e2) (w 0x1c2378003003a 0xd442058060805b 0x189c07c854f0056 0x3b40a6828d0a46)) (q (w 0x22b455d895d0522 0x22c44385bb121a 0x28dc63285c70b92 0xab41098003000e) (w 0x24b403d82f28057 0x54c015898104e2 0x1c1258017005a 0x84c0118003003a)))) (q (q (q (w 0x21c07c4017809e 0x23fc3f687eb1252 0x13c00b84eb0c5a 0x5e00e80070046) (w 0x14004815f0d2d 0xcea002c6d70ece 0x1c01881190342 0xca404c88e68013)) (q (w 0x8e01881191096 0x44c2d780bf0cf5 0x241568023008e 0x464018800b000a) (w 0xc003824b002e 0x3cc00f86b6802f 0x18242b18879115a 0x1d941a386110c0e))) (q (q (w 0x1d9c04380ab00de 0x1f7c3ba87730dae 0x1c12587450ede 0xca015c003003a) (w 0xbac06881f10572 0xbf420e819506ee 0x2fb43ae801d0496 0x1ad400f800717ee)) (q (w 0x1d3c36a8039037e 0x92c5fb875d1306 0x5c001801d000e 0x48c61d401f8056) (w 0x9c03981f10d5a 0xc740ca896d0afa 0x1f8c08e8902804f 0x1bc43e58bed04b6)))))) (q (q (q (q (q (w 0xc3c03a402d800e 0x29424c87d504ee 0x221c2b8886f0b8e 0x11b440f888f0b66) (w 0x122019c07d04e2 0x1ab40198169012e 0x21c0138153005a 0x1f2c37887f30dde)) (q (w 0x121c003824b0e12 0x7c0158003003a 0xdec1a5809a804f 0xbc232846102a6) (w 0x202c43786df0a7e 0x172c2e680fb110e 0x239c51b80870b8e 0x260437686e30dc2))) (q (q (w 0xc00e80070496 0x7c01382ad002e 0x25142a6402d8056 0x7c41e3837b0a06) (w 0x15f4039837707fe 0xc7417e841d032a 0xd94195402f8496 0xe5c2f184230976)) (q (w 0x10441a68a27065e 0xb442a483ff081e 0x18e44e0843f068e 0xce156805f011e) (w 0xbcc2098b5517b9 0x148421c80788073 0x3ec44584611382 0x22b443780330072)))) (q (q (q (w 0x17242e685bb10f2 0xbcc13889e30b8e 0xbe156802f083e 0xe0c1ec84bd1599) (w 0x2fa423189170a92 0x100420287eb0d12 0x171c2dd82ad080e 0x173443785c9115a)) (q (w 0x257a019c0b7146e 0x28f2027c4d90706 0x12d42e7855d03f2 0x31201fc2ad007e) (w 0x13c01f8185023a 0x2e7c3ec870717d2 0x9a413689291046 0x2fb40af803304e2))) (q (q (w 0x1a7a019c2ad0496 0xfb464480731676 0x11941bd837705da 0x171c2e6889d10de) (w 0xf1c5958a3701f6 0x9c01781530066 0x7400b802b003e 0xce016824b000e)) (q (w 0x1b04079811d0f5d 0x14fa01fc7c517da 0xfc59586a10352 0x227443c88ad1016) (w 0x17242e588870b76 0x16143e48a370b8e 0xb401781530066 0x5c015801f004e))))) (q (q (q (q (w 0xce1258007003a 0xf9c19783670bdd 0x14bc24c8397061a 0x14842dd886f0eb2) (w 0x112422589c108fa 0x17342e784390a02 0x1f8c07d888b0b8e 0xbcc3dc827113c6)) (q (w 0xbc0a98033083e 0x7c01382ad005a 0x5c24380070056 0x4743db4017803a) (w 0x1fac494808701f6 0x23fc3b787570fda 0x1c00b84eb0c5a 0x4940984017803a))) (q (q (w 0x2fc14a819b0cae 0x11c2d781130b7a 0x8c0058005055a 0x5c08c80310012) (w 0x1600180070496 0x1b4c37680190dc1 0x15a003c003000a 0x6240a74009800a)) (q (w 0x5e0c881128017 0x15c00280030da5 0x26e4173401d800a 0x1d34072875c803f) (w 0x1eba011c75b0e9e 0x9e3e487cb1102 0x1c0ab8025022d 0x4844274025803a)))) (q (q (q (w 0x1c00e8025003e 0x59c05d800a803f 0x1140a5400b825e 0x213c31481150ff6) (w 0x474005870f0126 0x7c00380c108e2 0x740ad801f803a 0x251c28180f4804b)) (q (w 0x11bc4638ab3060a 0x7400f80f1004a 0x29c1428094804b 0x9406d80650016) (w 0x171a005c01f003a 0xbb459582cf1172 0xf4039808d03e2 0x54c0058049128e))) (q (q (w 0x99c078803b01b6 0x7400f802500ca 0x3c400b800a804b 0x9408f8119003e) (w 0xc605800b800a 0x643e140178012 0x5c00584ef0fca 0x1bbc38f89ee802f)) (q (w 0x1b7a00fcb3314ca 0x54c37780ff023a 0xd8c3708087003e 0x1b3c36b84b71666) (w 0xc00b86ed0daa 0x9627586e8803f 0x7e001800b003e 0x34156885f17bd))))))) (q (q (q (q (q (q (w 0x21c36f86ef0e3e 0x212c370838f041e 0x4c36b86d50dda 0xc00b8b33003e) (w 0x36001800b004a 0x172009c00500ae 0x1d9407f81530126 0xd8c37b8775023a)) (q (w 0x5c043800d096e 0x340b08016803f 0x1b411480b28057 0x1ab4133808d027e) (w 0x7dc2b485cf059e 0xee424c87130c22 0x5c005837b071e 0xb644818a0d001a))) (q (q (w 0x121c1b187090f7a 0xac0a9811d096e 0x4c00f8017010e 0x1ac5f686be805b) (w 0xb41568c0f0366 0x34015802302a6 0x21c1b1811d096e 0x7e009801f002e)) (q (w 0x1a82016c13f08b1 0xab4291802d09ea 0x7c3b380270f96 0x34015802302a6) (w 0xd8c009811d096e 0x3142ff8724803f 0x364046802d0642 0x16a41ce82ad05b2)))) (q (q (q (w 0x1dcc38387c90fe6 0x54c011801f0f76 0x121c1b1811d0056 0x5c009800d096e) (w 0x5c14580e6803f 0x2a009c013003e 0x27bc3f6401f95ce 0x7c043875717a6)) (q (w 0x13ac00b8013023a 0x13ac3f5401f8016 0x4c005801f0047 0x7e009800b11fe) (w 0x7cc0fa81d70459 0xab447e80fb0c22 0x1edc5e987ed08c2 0x2b9c00287d10eae))) (q (q (w 0x2c275800b010e 0x47400f80170026 0x4c00588ff0046 0x4e22c810a8017) (w 0x47c08c86570232 0x2e002800d0016 0x15dc07888650c89 0x23c2006c00b0126)) (q (w 0x116409c40178016 0xc05a86d2803f 0x2c36d84f1000a 0x29a011c003000e) (w 0x9e00286d30122 0x173c4a38a2d0ddd 0x9c0a984990c22 0x1b5437686e10702))))) (q (q (q (q (w 0x19b400586db0dae 0xc36980f10046 0xb3a013c007000a 0x1b4c07886d70236) (w 0xccc3eb402b800a 0xac2e6886f0dc2 0x1b6c36b80270d1e 0x1c011866d0016)) (q (w 0x2c0118ad10006 0x212c02686e0800f 0x1400186d30dda 0x2c6044007800e) (w 0x202001c003000e 0x19c61240078082 0xd7a011c903152e 0x280c6128c2700d2))) (q (q (w 0x3431d81530f9a 0x9e004808d0016 0x2c013802d0045 0x148c27a40238012) (w 0x1f2c3508027855a 0xae3a787670f92 0x280c6138027038d 0x340058a970f9a)) (q (w 0x28cc00180230012 0x340bc40238016 0x2c004815b08de 0x1d22004c0230006) (w 0x432006c00b09e2 0x303c5ee808d01be 0x3400584f10f36 0x36004801d0006)))) (q (q (q (w 0x1e62011c08d1675 0x2194015800d09e2 0x504004800b02e6 0x36001801d0046) (w 0x22b43138439145d 0x19e415688d70b92 0x13c43a487990f36 0xc00580170c5a)) (q (w 0x21d2006c009001a 0x3f45c080cf03ae 0xb7c3cd878b1756 0x2c00b84f10e92) (w 0xc0a0800d0012 0x5e004800b1392 0x19e415681f710e9 0x1d2416f879b0f16))) (q (q (w 0x2400588f109e2 0x5c5628017001a 0x7a004c00b0012 0x1408f81410232) (w 0x5e004800d8006 0x47c08c80130005 0x2600b8009000a 0x2c00e80c91405)) (q (w 0x69419b841e802f 0x2c02180a700e6 0x3542db8b2b02a6 0x2400b801d0aca) (w 0xcdc4e4401f8006 0x2c19f811700e6 0x3542db8b2b02a6 0xc004801d0aca)))))) (q (q (q (q (q (w 0x7c005862d003e 0x2340a58920803f 0x8e00180b5014e 0x293c4a1833f1255) (w 0x5c004801f08ae 0x7c011800b0c5a 0x3ea00fc01d002e 0x1bc45fb808d0072)) (q (w 0x29c13389c1083e 0x2c032803b0086 0xc00e80170012 0x1c3c0b34023803e) (w 0x274c1f2884f09c6 0xc00484570e36 0x2c00f80230c5a 0x34004c01d002e))) (q (q (w 0x47c00181190026 0xa24001c0050012 0x2610e8002800b 0xa005c2210005) (w 0x6d4001400d8356 0x5e07180028027 0xa00ec0e10005 0xa64001401f81ba)) (q (w 0x9e06b80028047 0xa015c0d30005 0xa8c001402d853a 0xce0778002805f) (w 0xa01cc2bf0005 0x187c001403b9346 0x160028b04807b 0xa01fc0bd0005)))) (q (q (q (w 0x2db40014043923a 0x11e2658002808b 0xa024c2630005 0x1a1c001404d980e) (w 0x1661f88002809f 0xa02ec7ef0005 0x2ba4001405f844e 0x1960cc800280c3)) (q (w 0xa033c1470005 0x125c001406998fe 0x1b60be800280d7 0xa037c1830005) (w 0x7940014071942e 0x1e622d800280eb 0x59a001c8af0005 0xfe038803f0202))) (q (q (w 0x17602e84fb1279 0x212a038c03308e6 0x6462f407b824a 0x4b40274019846e) (w 0x640368bef00e2 0x1e4002401980da 0x1f7c28486f0800b 0x5cc48182f310fa)) (q (w 0xfe019803e809f 0x5c01f406d825a 0x1e6019893c80e3 0x13a03ec121007d) (w 0x1b403e8071004e 0x13e019807b007e 0x17600c845700b9 0x171c43c84251381))))) (q (q (q (q (w 0x19c0348c83059a 0xb421382a5072e 0x59c005803b11ce 0x1e40f881e90176) (w 0x6402e8145017e 0x1f401f8033009e 0xb40138328805b 0xcc0944027807e)) (q (w 0x660378019004e 0x2dfc00c402795c2 0xdec1c7842c805b 0xee27780188067) (w 0xfe01b83a70d05 0x13e00c8a330dce 0x13a02ec07f086d 0xb6016801909de))) (q (q (w 0x22b421f8085068d 0x13e2bf86070b02 0x19e19f801309a5 0x774129888d179d) (w 0x1322034c92d03c6 0xffc30b83f908d2 0x94c29e845f00e6 0x221c486880b00ba)) (q (w 0x2f2c16785c70b96 0x1be425b84870ec2 0x2d2a02ec0410f32 0x1740a987611796) (w 0x10416f81e303ba 0x646048019005a 0x14a02ec0190c5a 0x17400c857d00d2)))) (q (q (q (w 0x17401681c9005a 0x1a608e805c80a7 0x1dd43e587e90fe5 0x1d9c02a877280db) (w 0x1eea037c6f70eca 0x19ba038c7af0fd2 0xdd41bb832705da 0xce01b81590066)) (q (w 0xcc11e82711695 0x1b40378071073a 0x54c034808906c6 0x640f181dd00a6) (w 0x2eda019c05d096e 0x77447f876f1252 0xde0a984eb03c6 0xcc00c846f021e))) (q (q (w 0x175a019c02d00ba 0x62c135846b0c4a 0x150c29c82330576 0x22b4405865f097e) (w 0x1abc304860b089a 0x1bb402c840700b6 0x14436e86e1124e 0x174243833914ca)) (q (w 0xb437786e30d9e 0x1bb2016c4b70066 0x1741b186e100aa 0x1b7425b86ef0d9e) (w 0xcc01686df00a6 0x6c00c8033004a 0xb602080188037 0xce152803d1315)))))))) (q (q (q (q (q (q (w 0x10c0bb800d02cd 0x361308265005e 0x8342a783970729 0x2445ee402f801a) (w 0x2434405802f0a7a 0x1d8416785c70b96 0x1384033402f8f32 0x9fc34d8091001e)) (q (w 0x1e644b08761005e 0xa9401e400f8f36 0x8d4166802f82e6 0x3c3c4840707d6) (w 0x10e3cd87990ec2 0x30c017c02f10e9 0x77405f80430f16 0x1d843cc89610f36))) (q (q (w 0x5c02140518032 0x144084804f0f16 0x25843c7801903ba 0x12dc016879b0f32) (w 0x77400c40438036 0x3e00b800e809f 0x99c02480390079 0x101c11a882502e6)) (q (w 0x25843b0800f0f12 0xba007c79b0f32 0x13c007878b11f6 0x25843b0804300e6) (w 0x6c016879b0f32 0xb43c680190c5a 0x62007c0191466 0x132007c00f1812)))) (q (q (q (w 0x6e2398017867a 0x3c00d8597001d 0xbe17e80b88037 0x64007801b16fe) (w 0x4c50884d28037 0xf60078039867a 0x4743db805511fd 0x1fac38187a70fda)) (q (w 0x13ac00d803d0087 0x3e00783630032 0x64007803d0049 0x3c0038018801f) (w 0x6e5198018800f 0x64012c3a70061 0x1e00780071096 0x1c00c80251811))) (q (q (w 0x44a003c00f1096 0x1a007c1170022 0x74448a401180be 0x2403a833f145e) (w 0x11c0498111001a 0x17a004c00700c6 0x1c00f8007109e 0x64008862c801b)) (q (w 0x1e6c02a878a804b 0x1be427580250012 0x1e3400687890f32 0x2600c84f10c5a) (w 0x1e2c35d844105b1 0x101c004801d0056 0x1e343cc800d0f12 0x13bc003862d0df2))))) (q (q (q (q (w 0x2600c84f109d6 0x44237810f16fd 0x1a72006c0090032 0x1fac20380b1015e) (w 0x4447f873d1252 0x64275800d02a6 0x10c01c8008801b 0x13ac003800d109e)) (q (w 0x7c004801909e2 0x144f84009800e 0x1e0038009000b 0x1c004c4f100c9) (w 0x195c085400d8032 0xd429f40118232 0x22742da864b04a6 0x2cfc1768c890bee))) (q (q (w 0x62012c40908ae 0xec4022403191e2 0x3f4019804a806b 0x64278869b0f32) (w 0x644e48007006a 0xc600c80310c5a 0x1c22b833f0099 0x12cc014859a8067)) (q (w 0xcc2c5800b02ce 0x2e003845700d6 0xa600c80311466 0xa4018c62d0031) (w 0xce57380188053 0xe60ee81e3111d 0x19400c819f0065 0xf6014800706c6)))) (q (q (q (w 0x13ac3b780250ecd 0xf1c00c803d02a6 0x19439580770ee6 0x1a5c003802906c6) (w 0x9600c89b10dae 0xd8c032819f005d 0x1cf2017c019000e 0xf627586a70072)) (q (w 0xf4021c457002d 0x19400c802f0f3e 0x1c012802906c6 0xbe00380190326) (w 0x1cec35280770071 0xbc012801909de 0x1c014836300ca 0x1c0c98018804b))) (q (q (w 0x9663c8025005f 0x2f4a01cc0070085 0x17344378461023a 0xac49f8685026e) (w 0x36447f81bf0d8e 0x13ac3b786a70fda 0x121c02b83c70072 0xa41b180650032)) (q (w 0x127a015c025000e 0xac4d8401d803a 0x1c5c00c403d8032 0x12c15280608087) (w 0x13bc3f387b5087e 0xd600380350032 0x10a022c2570031 0xf40128045006a)))))) (q (q (q (q (q (w 0xac00c8c110056 0x173c3fa8bce806b 0x1a7430883090a56 0x10fc4a483470146) (w 0x6438087e70f6a 0x13bc3e1840d000e 0xd400e81530032 0xf1c01e8043004a)) (q (w 0xa41b180650056 0xac00c8c11000e 0xd8c032802500ae 0xac5bf80070052) (w 0x4601280110032 0x4ca012c02d0f31 0x17dc1f64029800e 0x101c547837305da))) (q (q (w 0x115c012808904e2 0x640138ad3000e 0xa40a980071666 0x9600d8019142a) (w 0x298c2698023084d 0xee427c8331075e 0x9419c83750716 0x1c00c8009000e)) (q (w 0x9601d876c8047 0x1e343cd80fd0a85 0x9542d788ad0082 0x135c25986c902d2) (w 0xc4c2908167041a 0x4c28c80010432 0x6dc039810707ea 0x1c22b806b0032)))) (q (q (q (w 0x32c0f180148003 0x1e345e58799080e 0x6400081530082 0x285400384570046) (w 0x1c22b80170032 0xfa009c01b0003 0x4c000801909de 0x1c00c8009005e)) (q (w 0x641d388f08003 0x1e32009c0011096 0x212c00c84f1074e 0x64c00080130256) (w 0x18b4000c0070032 0xdc008857d0032 0x640e280010032 0x400c8b7f0002))) (q (q (w 0x6da000c00d005e 0x1c01c800b011e 0x23d2005c0010022 0x84087400d90e2) (w 0x5600580328027 0x23c39180130061 0x4e00880070032 0xe00881430005)) (q (w 0x2f4c342800d0445 0x47427588ff0fd6 0x4c0a980310006 0x6402b800b002a) (w 0xe00080050002 0x3a002c9b70021 0x160008005003e 0x92005c0030035))))) (q (q (w 0x7c08b400d8006 0x23d2007c011011e 0x1a0c3da840717b2 0x1cec3f287c30fce) (w 0x3c0a9801d09de 0xc0008019001a 0x645bf800b000a 0x4002809f0006)) (w 0x380190012 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H4 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h7 h55 h59 h61 h69 h95 h120 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u56 := (R u120 Z2859 120)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u126 := (R u128 (R u127 (R u120 Z3292 120) 127) 128)
  have u124 := (R u128 (R u127 (R u120 Z3295 120) 127) 128)
  have u112 := (R u128 (R u127 (R u120 Z3298 120) 127) 128)
  have u96 := (R u128 (R u127 (R u120 Z3299 120) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568064 := ⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R u120 Z1212 120),Z2224,Z3741⟩,⟨Z525,Z1415,(R u98 (R u82 Z2583 82) 98),Z3911⟩,⟨Z722,(R (R Z1795 u67 67) u97 97),(R u128 (R u120 Z2903 120) 128),Z4005⟩,⟨(R (R Z969 u67 67) u81 81),Z2020,Z3462,Z4093⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),Z1268,Z2276,Z3795⟩,⟨Z581,(R (R Z1497 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z781,(R u98 Z1840 98),Z2965,Z4029⟩,⟨(R Z1046 u5 5),Z2080,Z3546,Z4116⟩⟩,⟨⟨(R u7 Z320 7),(R u82 Z1323 82),Z2333,Z3840⟩,⟨Z621,(R (R Z1548 u96 96) u126 126),Z2710,(R Z3952 u112 112)⟩,⟨Z805,(R Z1899 u97 97),Z3196,(R Z4048 u124 124)⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3595,(R Z4134 u112 112)⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z1390 u95 95) u123 123),(R (R Z2458 u47 47) u64 64),Z3876⟩,⟨Z660,(R u98 Z1736 98),(R u120 Z2782 120),(R Z3972 u112 112)⟩,⟨(R u82 Z910 82),Z1955,Z3337,(R Z4067 u96 96)⟩,⟨(R u55 (R u7 Z1145 7) 55),Z2170,Z3651,Z4153⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u120 Z1224 120),Z2230,Z3759⟩,⟨Z531,Z1447,(R u55 Z2595 55),(R Z3916 u124 124)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1802 34),Z2912,(R Z4015 u126 126)⟩,⟨(R u18 Z983 18),Z2041,Z3488,Z4103⟩⟩,⟨⟨(R (R u69 Z244 69) u71 71),(R (R Z1286 u73 73) u81 81),(R (R Z2302 u47 47) u61 61),Z3813⟩,⟨Z593,Z1502,Z2647,Z3937⟩,⟨Z786,Z1866,Z2977,Z4034⟩,⟨(R u69 Z1057 69),Z2089,Z3560,Z4121⟩⟩,⟨⟨(R Z401 u71 71),(R u82 Z1332 82),Z2341,Z3854⟩,⟨Z631,(R (R Z1628 u31 31) u64 64),Z2736,Z3958⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1911 34),(R (R Z3201 u61 61) u64 64),Z4053⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3615,(R (R Z4139 u112 112) u124 124)⟩⟩,⟨⟨(R Z484 u2 2),Z1395,Z2511,Z3895⟩,⟨Z674,(R u98 Z1742 98),(R u63 (R u55 Z2820 55) 63),Z3976⟩,⟨Z917,(R u55 (R u7 Z1968 7) 55),Z3417,(R Z4071 u96 96)⟩,⟨(R (R Z1178 u71 71) u119 119),(R Z2192 u47 47),Z3703,Z4159⟩⟩⟩,⟨⟨⟨Z158,Z1242,Z2240,Z3764⟩,⟨Z548,(R (R Z1469 u31 31) u61 61),(R u55 Z2606 55),Z3922⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 Z1813 34),(R (R Z2935 u59 59) u61 61),Z4020⟩,⟨(R u82 Z999 82),(R u120 Z2053 120),Z3495,Z4107⟩⟩,⟨⟨Z288,(R u18 Z1297 18),(R Z2324 u111 111),Z3820⟩,⟨Z611,Z1509,(R u120 Z2679 120),Z3943⟩,⟨Z791,(R u69 Z1882 69),Z3001,Z4039⟩,⟨Z1064,Z2102,Z3575,Z4125⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1364 u31 31) u59 59),Z2362,Z3861⟩,⟨(R u69 Z646 69),(R u34 (R u1 Z1663 1) 34),(R Z2749 u119 119),Z3963⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),Z3319,Z4057⟩,⟨(R u82 Z1120 82),(R u98 Z2148 98),Z3620,Z4143⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z1401,(R (R Z2537 u81 81) u97 97),Z3901⟩,⟨Z701,Z1754,(R u63 (R u55 Z2826 55) 63),Z3981⟩,⟨Z940,Z1985,Z3437,(R Z4076 u96 96)⟩,⟨Z1182,Z2198,Z3718,(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z1259,Z2258,Z3774⟩,⟨(R (R Z564 u67 67) u73 73),Z1490,Z2623,Z3926⟩,⟨Z777,(R u98 Z1828 98),(R (R Z2959 u123 123) u125 125),(R Z4025 u112 112)⟩,⟨(R u82 Z1011 82),Z2067,Z3505,(R Z4112 u124 124)⟩⟩,⟨⟨(R u7 Z309 7),(R u18 Z1308 18),Z2329,Z3825⟩,⟨Z615,Z1516,(R u55 Z2701 55),Z3947⟩,⟨Z795,Z1892,(R (R Z3092 u59 59) u64 64),Z4043⟩,⟨(R u18 Z1077 18),(R (R Z2116 u73 73) u97 97),Z3585,Z4130⟩⟩,⟨⟨(R u1 Z417 1),Z1370,(R (R Z2379 u112 112) u126 126),Z3868⟩,⟨(R u69 Z653 69),(R u34 Z1719 34),Z2761,Z3967⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1937 98),Z3325,Z4062⟩,⟨(R u7 Z1135 7),(R u98 Z2157 98),Z3637,(R Z4149 u124 124)⟩⟩,⟨⟨Z519,Z1407,(R u34 (R u18 Z2557 18) 34),Z3906⟩,⟨Z718,Z1778,(R u128 (R u120 Z2899 120) 128),Z3993⟩,⟨Z961,(R (R (R Z2010 u71 71) u111 111) u119 119),Z3452,Z4081⟩,⟨Z1196,(R (R Z2219 u111 111) u123 123),Z3733,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z1214,Z2226,Z3745⟩,⟨Z528,Z1418,(R u98 (R u82 Z2586 82) 98),Z3912⟩,⟨Z723,(R (R Z1796 u67 67) u97 97),(R u120 Z2904 120),Z4007⟩,⟨Z970,Z2026,Z3463,Z4097⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1274,(R (R Z2297 u47 47) u61 61),Z3799⟩,⟨Z588,(R (R Z1499 u95 95) u125 125),(R Z2643 u119 119),Z3933⟩,⟨Z783,(R u98 Z1841 98),Z2966,Z4031⟩,⟨Z1051,Z2083,Z3553,Z4117⟩⟩,⟨⟨Z353,(R u82 Z1325 82),Z2335,Z3841⟩,⟨Z622,(R (R Z1552 u96 96) u126 126),(R u55 Z2712 55),Z3954⟩,⟨Z808,Z1905,(R (R Z3198 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3596,(R Z4135 u112 112)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z1392 u95 95) u123 123),(R (R Z2459 u47 47) u64 64),Z3878⟩,⟨(R u69 Z664 69),(R u98 Z1737 98),(R u120 Z2783 120),Z3973⟩,⟨(R u82 Z912 82),Z1958,Z3339,(R Z4068 u96 96)⟩,⟨(R u55 (R u7 Z1148 7) 55),Z2174,Z3661,Z4155⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u120 Z1227 120),Z2231,Z3760⟩,⟨Z532,Z1453,Z2598,(R Z3917 u126 126)⟩,⟨Z751,(R u34 Z1810 34),Z2922,Z4017⟩,⟨(R u18 Z985 18),(R u120 Z2043 120),Z3489,Z4104⟩⟩,⟨⟨(R u69 Z275 69),Z1288,Z2307,Z3816⟩,⟨Z598,Z1503,Z2655,(R Z3938 u124 124)⟩,⟨Z787,(R Z1875 u5 5),Z2978,(R Z4035 u96 96)⟩,⟨Z1058,Z2091,Z3561,(R Z4122 u124 124)⟩⟩,⟨⟨(R Z402 u71 71),Z1341,Z2343,Z3858⟩,⟨Z634,(R (R Z1629 u31 31) u64 64),Z2745,(R Z3959 u124 124)⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1916 34),(R Z3202 u61 61),Z4054⟩,⟨(R u82 Z1109 82),(R u34 Z2135 34),Z3616,(R (R Z4140 u112 112) u126 126)⟩⟩,⟨⟨Z497,Z1398,Z2512,Z3896⟩,⟨Z690,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2821 55) 63),Z3978⟩,⟨Z922,(R u55 Z1970 55),Z3420,(R Z4072 u96 96)⟩,⟨(R (R (R Z1179 u71 71) u95 95) u119 119),(R (R Z2193 u47 47) u59 59),Z3704,(R Z4160 u124 124)⟩⟩⟩,⟨⟨⟨Z184,Z1248,Z2242,Z3765⟩,⟨Z557,(R (R Z1470 u31 31) u61 61),(R u55 Z2607 55),Z3923⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u34 Z1815 34),(R (R Z2938 u59 59) u61 61),Z4022⟩,⟨(R u82 Z1000 82),(R u120 Z2056 120),Z3496,Z4108⟩⟩,⟨⟨(R Z299 u66 66),(R u18 Z1299 18),(R (R Z2325 u111 111) u125 125),Z3821⟩,⟨Z612,Z1510,(R u120 Z2680 120),Z3944⟩,⟨Z792,Z1886,(R (R Z3017 u124 124) u126 126),Z4040⟩,⟨(R u69 Z1065 69),(R (R Z2112 u73 73) u97 97),Z3578,Z4126⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z1366 u31 31) u59 59),Z2364,Z3863⟩,⟨Z647,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z3964⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1924 34),Z3321,Z4058⟩,⟨Z1129,(R u98 Z2151 98),Z3632,Z4144⟩⟩,⟨⟨Z512,Z1403,(R (R Z2538 u81 81) u97 97),Z3902⟩,⟨Z711,Z1763,(R (R u55 Z2829 55) u56 56),Z3983⟩,⟨Z948,(R (R Z2005 u111 111) u119 119),Z3439,(R (R Z4077 u96 96) u124 124)⟩,⟨Z1184,Z2200,Z3719,(R (R Z4167 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z1260,(R (R Z2270 u112 112) u124 124),Z3784⟩,⟨Z565,(R Z1494 u95 95),Z2630,Z3928⟩,⟨Z778,(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),Z4026⟩,⟨Z1023,Z2070,Z3521,(R Z4113 u126 126)⟩⟩,⟨⟨(R u7 Z310 7),(R u82 Z1316 82),Z2330,Z3833⟩,⟨Z616,Z1520,(R u55 Z2703 55),Z3949⟩,⟨Z796,(R u69 Z1893 69),(R (R Z3093 u59 59) u64 64),Z4044⟩,⟨(R u18 Z1081 18),Z2117,Z3589,(R Z4131 u124 124)⟩⟩,⟨⟨(R u1 Z420 1),Z1381,(R (R Z2381 u112 112) u126 126),Z3873⟩,⟨Z654,(R u34 Z1723 34),Z2762,Z3969⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3327,(R Z4063 u124 124)⟩,⟨(R u55 Z1136 55),(R u98 Z2160 98),Z3639,(R Z4150 u124 124)⟩⟩,⟨⟨Z520,Z1411,(R u34 (R u18 Z2560 18) 34),Z3907⟩,⟨Z719,Z1780,(R u128 (R u120 Z2900 120) 128),Z3995⟩,⟨(R (R Z964 u67 67) u81 81),Z2011,Z3456,Z4083⟩,⟨Z1199,(R (R Z2221 u111 111) u123 123),Z3735,Z1199⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R u120 Z1215 120),Z2228,Z3756⟩,⟨Z529,Z1423,(R u98 (R u82 Z2587 82) 98),Z3913⟩,⟨Z724,Z1799,(R u128 (R u120 Z2905 120) 128),Z4011⟩,⟨(R u18 Z971 18),Z2029,Z3465,(R Z4099 u124 124)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1282 u73 73) u81 81),(R (R Z2299 u47 47) u61 61),Z3800⟩,⟨Z590,Z1500,(R (R Z2645 u119 119) u123 123),Z3934⟩,⟨Z784,Z1850,Z2968,(R Z4032 u124 124)⟩,⟨(R u69 Z1052 69),Z2086,Z3555,Z4118⟩⟩,⟨⟨Z399,(R u82 Z1329 82),Z2337,Z3848⟩,⟨Z628,Z1617,(R u55 Z2713 55),Z3955⟩,⟨Z814,(R u34 Z1906 34),(R (R Z3199 u61 61) u64 64),(R Z4050 u96 96)⟩,⟨(R u18 Z1095 18),(R u34 Z2131 34),Z3613,(R Z4136 u112 112)⟩⟩,⟨⟨Z459,(R (R Z1393 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3879⟩,⟨(R Z667 u73 73),(R u98 Z1739 98),(R Z2804 u126 126),Z3974⟩,⟨(R u82 Z914 82),(R u55 Z1961 55),Z3341,(R Z4069 u96 96)⟩,⟨(R (R Z1176 u71 71) u95 95),Z2179,Z3670,(R Z4156 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1235,Z2233,Z3762⟩,⟨Z544,Z1455,(R u55 Z2600 55),Z3918⟩,⟨(R (R Z771 u71 71) u95 95),(R u34 Z1811 34),(R (R Z2933 u59 59) u61 61),Z4018⟩,⟨(R u82 Z997 82),Z2044,Z3491,(R Z4105 u112 112)⟩⟩,⟨⟨(R u69 Z282 69),(R u18 Z1290 18),Z2309,Z3817⟩,⟨Z600,Z1504,Z2656,(R Z3939 u126 126)⟩,⟨Z789,Z1880,Z2989,Z4036⟩,⟨(R u69 Z1059 69),Z2093,Z3572,(R Z4123 u126 126)⟩⟩,⟨⟨(R Z403 u71 71),Z1344,Z2345,Z3859⟩,⟨Z637,(R (R Z1630 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),(R Z3960 u126 126)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1917 34),Z3317,Z4055⟩,⟨(R u82 Z1113 82),(R u34 Z2137 34),Z3618,Z4141⟩⟩,⟨⟨Z498,Z1399,Z2513,Z3897⟩,⟨Z694,Z1746,(R u63 (R u55 Z2823 55) 63),(R Z3979 u124 124)⟩,⟨Z926,(R u55 (R u7 Z1974 7) 55),Z3432,(R Z4073 u96 96)⟩,⟨(R (R (R Z1180 u71 71) u95 95) u119 119),(R (R Z2195 u47 47) u59 59),Z3706,(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨Z185,Z1251,Z2243,Z3769⟩,⟨(R (R Z560 u67 67) u73 73),(R (R Z1471 u31 31) u61 61),(R u55 Z2613 55),Z3924⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1826 98),Z2947,Z4023⟩,⟨(R u82 Z1007 82),(R Z2059 u112 112),Z3498,Z4109⟩⟩,⟨⟨(R u7 Z305 7),(R u18 Z1302 18),(R (R Z2326 u111 111) u125 125),Z3823⟩,⟨Z613,Z1513,(R Z2697 u124 124),Z3945⟩,⟨Z793,(R u69 Z1887 69),Z3085,(R Z4041 u112 112)⟩,⟨(R u69 Z1069 69),(R (R Z2114 u73 73) u97 97),Z3579,Z4127⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z1367 u31 31) u59 59),(R (R Z2376 u112 112) u126 126),Z3864⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),Z3965⟩,⟨(R u18 Z890 18),(R u98 Z1932 98),Z3323,Z4059⟩,⟨Z1130,(R u98 Z2152 98),Z3633,Z4147⟩⟩,⟨⟨Z513,Z1404,(R (R Z2539 u81 81) u97 97),(R Z3903 u96 96)⟩,⟨Z712,Z1769,(R u128 (R u120 Z2896 120) 128),Z3985⟩,⟨Z950,(R (R (R Z2008 u71 71) u111 111) u119 119),Z3445,(R (R Z4078 u96 96) u126 126)⟩,⟨Z1187,Z2211,Z3722,Z1187⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1262,(R (R Z2274 u112 112) u124 124),Z3793⟩,⟨Z571,(R (R Z1495 u95 95) u125 125),Z2636,Z3929⟩,⟨Z779,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),Z4027⟩,⟨Z1025,Z2076,Z3524,Z4114⟩⟩,⟨⟨(R u7 Z317 7),(R u82 Z1319 82),Z2331,Z3835⟩,⟨Z617,Z1532,(R u55 Z2704 55),Z3950⟩,⟨Z797,(R u69 Z1894 69),(R (R Z3094 u59 59) u64 64),Z4045⟩,⟨(R u18 Z1083 18),(R u34 Z2119 34),Z3591,(R Z4132 u126 126)⟩⟩,⟨⟨(R u1 Z421 1),(R Z1388 u95 95),Z2446,Z3874⟩,⟨(R u69 Z658 69),(R u34 (R Z1729 u2 2) 34),Z2773,Z3970⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3328,(R Z4064 u126 126)⟩,⟨(R u55 (R u7 Z1139 7) 55),(R u98 Z2163 98),Z3641,(R Z4151 u126 126)⟩⟩,⟨⟨Z522,Z1412,(R u34 (R u18 Z2561 18) 34),Z3908⟩,⟨Z720,Z1789,(R u120 Z2901 120),Z3997⟩,⟨(R (R Z966 u67 67) u81 81),Z2013,Z3458,(R Z4085 u112 112)⟩,⟨(R Z1205 u56 56),(R (R Z2222 u111 111) u123 123),Z3737,(R Z1205 u56 56)⟩⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z1218 120),Z2229,Z3758⟩,⟨Z530,Z1428,Z2594,Z3915⟩,⟨(R u7 Z735 7),(R u34 Z1800 34),(R u120 (R Z2908 u119 119) 120),(R Z4013 u124 124)⟩,⟨(R u18 Z981 18),(R u120 Z2040 120),Z3467,(R Z4101 u126 126)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R (R Z1285 u73 73) u81 81),(R (R Z2300 u47 47) u61 61),Z3810⟩,⟨Z591,Z1501,(R (R Z2646 u119 119) u123 123),Z3935⟩,⟨Z785,Z1852,Z2969,(R Z4033 u126 126)⟩,⟨Z1053,Z2088,Z3559,Z4119⟩⟩,⟨⟨(R Z400 u71 71),(R u82 Z1331 82),Z2339,Z3849⟩,⟨Z630,Z1618,Z2732,Z3956⟩,⟨(R (R Z827 u96 96) u112 112),(R u34 Z1910 34),(R (R Z3200 u61 61) u64 64),Z4051⟩,⟨(R u82 Z1103 82),(R u34 Z2132 34),Z3614,(R Z4138 u112 112)⟩⟩,⟨⟨(R Z483 u2 2),Z1394,Z2488,Z3881⟩,⟨Z671,(R u98 Z1740 98),(R u63 (R u55 Z2817 55) 63),Z3975⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u55 Z1964 55),Z3412,(R (R Z4070 u96 96) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2191 u47 47) u59 59),Z3697,(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1236,Z2235,Z3763⟩,⟨Z545,Z1464,(R u55 Z2601 55),Z3919⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1812 34),(R (R Z2934 u59 59) u61 61),(R Z4019 u96 96)⟩,⟨(R u82 Z998 82),(R u120 Z2047 120),Z3493,Z4106⟩⟩,⟨⟨Z287,(R u18 Z1293 18),(R (R Z2323 u111 111) u125 125),Z3818⟩,⟨Z606,Z1507,(R Z2670 u56 56),Z3940⟩,⟨Z790,Z1881,Z2990,Z4038⟩,⟨(R u69 Z1063 69),Z2096,Z3574,(R Z4124 u112 112)⟩⟩,⟨⟨(R Z404 u71 71),(R (R Z1363 u31 31) u59 59),Z2351,Z3860⟩,⟨(R Z643 u5 5),(R (R Z1631 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3961⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),Z3318,(R Z4056 u112 112)⟩,⟨(R u82 Z1115 82),(R u98 Z2145 98),Z3619,Z4142⟩⟩,⟨⟨Z501,Z1400,Z2525,Z3900⟩,⟨Z695,Z1751,(R u63 (R u55 Z2824 55) 63),(R Z3980 u126 126)⟩,⟨Z934,(R u55 (R u7 Z1977 7) 55),Z3434,(R Z4074 u96 96)⟩,⟨(R (R (R Z1181 u71 71) u95 95) u119 119),(R (R Z2196 u47 47) u59 59),Z3716,(R Z4165 u124 124)⟩⟩⟩,⟨⟨⟨Z187,Z1256,Z2253,Z3773⟩,⟨(R (R Z562 u67 67) u73 73),(R (R Z1473 u31 31) u61 61),(R Z2618 u59 59),(R Z3925 u96 96)⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1827 98),Z2958,Z4024⟩,⟨(R u82 Z1009 82),Z2064,Z3500,Z4111⟩⟩,⟨⟨(R u7 Z308 7),(R u18 Z1303 18),(R (R Z2328 u111 111) u125 125),Z3824⟩,⟨Z614,Z1515,Z2700,(R Z3946 u96 96)⟩,⟨Z794,(R u69 Z1888 69),Z3087,Z4042⟩,⟨(R Z1071 u81 81),(R (R Z2115 u73 73) u97 97),Z3582,Z4128⟩⟩,⟨⟨(R u1 Z415 1),Z1369,(R (R Z2378 u112 112) u126 126),Z3866⟩,⟨(R u69 Z652 69),(R u34 (R u1 Z1669 1) 34),Z2753,(R Z3966 u96 96)⟩,⟨(R u18 Z891 18),(R u98 Z1936 98),Z3324,Z4060⟩,⟨(R u55 Z1133 55),(R u98 Z2154 98),Z3635,Z4148⟩⟩,⟨⟨Z518,Z1406,(R u34 (R u18 Z2551 18) 34),Z3904⟩,⟨Z713,Z1777,(R u120 Z2897 120),(R Z3987 u96 96)⟩,⟨Z952,(R (R (R Z2009 u71 71) u111 111) u119 119),Z3451,Z4079⟩,⟨Z1190,(R (R Z2217 u111 111) u123 123),Z3724,Z1190⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1265,(R (R Z2275 u112 112) u124 124),Z3794⟩,⟨Z575,(R (R Z1496 u95 95) u125 125),(R (R Z2641 u119 119) u123 123),Z3930⟩,⟨Z780,(R u98 Z1839 98),(R (R Z2964 u123 123) u125 125),Z4028⟩,⟨Z1038,Z2077,Z3525,(R Z4115 u112 112)⟩⟩,⟨⟨(R u7 Z318 7),(R u82 Z1322 82),Z2332,Z3837⟩,⟨Z618,Z1534,Z2706,Z3951⟩,⟨Z804,(R u69 Z1898 69),(R (R Z3096 u59 59) u64 64),Z4047⟩,⟨(R u18 Z1088 18),(R u34 Z2122 34),Z3593,(R Z4133 u112 112)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z1389 u95 95) u123 123),(R (R Z2456 u47 47) u64 64),Z3875⟩,⟨(R u69 Z659 69),(R u98 Z1735 98),(R Z2776 u56 56),Z3971⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3333,(R Z4065 u96 96)⟩,⟨(R u55 Z1142 55),Z2166,Z3642,(R Z4152 u126 126)⟩⟩,⟨⟨Z524,Z1413,(R u98 (R u82 Z2577 82) 98),(R Z3909 u112 112)⟩,⟨Z721,(R (R Z1794 u67 67) u97 97),(R u128 (R u120 Z2902 120) 128),(R Z3999 u112 112)⟩,⟨(R (R Z967 u67 67) u81 81),Z2016,Z3460,Z4091⟩,⟨Z1211,Z2223,Z3739,Z1211⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
