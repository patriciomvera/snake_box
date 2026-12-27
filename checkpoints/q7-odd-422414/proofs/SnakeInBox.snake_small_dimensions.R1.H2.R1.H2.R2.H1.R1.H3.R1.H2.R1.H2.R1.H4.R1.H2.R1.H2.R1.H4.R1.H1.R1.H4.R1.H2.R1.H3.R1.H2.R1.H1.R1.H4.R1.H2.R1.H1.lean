import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s2546962 : Store4 := (node (node (node (node (node (lf 155655) (lf 62126769446957) (lf 53332287348809) (lf 3359063)) (node (lf 5570256915) (lf 4362543157) (lf 133606435250403) (lf 113260167282716)) (node (lf 1288047087694594062) (lf 118211393167559) (lf 16175177905) (lf 131955757547606)) (node (lf 7046766601) (lf 53331750412361) (lf 3383707) (lf 7046766601))) (node (node (lf 1400987) (lf 132503030800529) (lf 990912328639266970) (lf 3342691)) (node (lf 12215107735) (lf 103366643761306) (lf 1908841) (lf 123155906297886)) (node (lf 35736342749201) (lf 15638012103) (lf 134156727894194) (lf 133056342933606)) (node (lf 1342130966965354539) (lf 132505178595473) (lf 3522847) (lf 1342130966965354539))) (node (node (lf 43433863553039) (lf 4094074931) (lf 139103322218715) (lf 3309941)) (node (lf 10404224882845128286226) (lf 103916399665309) (lf 1630361895557480490) (lf 133053121708086)) (node (lf 123705863954577) (lf 14698520779) (lf 1684408939645157430) (lf 123705863954577)) (node (lf 3288702989) (lf 1744981) (lf 3506479) (lf 3288702989))) (node (node (lf 82209907429036952849072140) (lf 3825655859) (lf 9298154428528259072156) (lf 100065222246416)) (node (lf 85837127663781805736280076) (lf 11806208974138999439392) (lf 139104396091627) (lf 126456722931776)) (node (lf 56628003282983) (lf 14027432077) (lf 2072769) (lf 56628003282983)) (node (lf 1360113478899384334) (lf 1761367) (lf 3178821) (lf 1360113478899384334)))) (node (node (node (lf 4764852231) (lf 97318524526737) (lf 123709622509781) (lf 3473755)) (node (lf 117110136348821) (lf 105565532881064) (lf 1892455) (lf 126454307012636)) (node (lf 87971601793174) (lf 117661570236615) (lf 16174948529) (lf 126458467762266)) (node (lf 15637749927) (lf 62127843434513) (lf 3457297) (lf 15637749927))) (node (node (lf 1207006484530069517) (lf 8855301943827363070096) (lf 1810525) (lf 3359083)) (node (lf 5973155861) (lf 35738222026797) (lf 1621353597059530792) (lf 1294366)) (node (lf 4362346525) (lf 14027399305) (lf 68727329415253) (lf 1917034)) (node (lf 12550774955) (lf 8855378520966094717072) (lf 3309861) (lf 12550774955))) (node (node (lf 9961593105863934074886) (lf 7852204085) (lf 139103053766861) (lf 3342711)) (node (lf 120407194837147) (lf 139100906021021) (lf 129758144512170) (lf 117660227125306)) (node (lf 1008894837821505680) (lf 15772278987) (lf 1711436585126035516) (lf 1008894837821505680)) (node (lf 11879686315) (lf 7852466261) (lf 3359035) (lf 11879686315))) (node (node (lf 6493974569610265067656) (lf 3691405335) (lf 1585320401323098192) (lf 117657408552976)) (node (lf 121506840682637) (lf 12953526449) (lf 139104127639725) (lf 138551351017536)) (node (lf 127005875314855) (lf 1504246261309063182) (lf 138554573062336) (lf 127005875314855)) (node (lf 792729753094504590) (lf 5839151127) (lf 3293509) (lf 792729753094504590)))) (node (node (node (lf 13423149193) (lf 132503030849705) (lf 51133398212635) (lf 3318163)) (node (lf 2080563207) (lf 1414163272303001626) (lf 6912794663) (lf 138548935098396)) (node (lf 1318945) (lf 5973286983) (lf 7852679219) (lf 138553095848026)) (node (lf 15637881001) (lf 123709085573325) (lf 3244315) (lf 15637881001))) (node (node (lf 11611119757) (lf 133602945179827) (lf 53332555816989) (lf 3244397)) (node (lf 32437673631771) (lf 68723570860077) (lf 1080992019110232232) (lf 131953073193006)) (node (lf 4362346513) (lf 1663051) (lf 139104664576181) (lf 1982578)) (node (lf 129205167055019) (lf 120410953392339) (lf 3309863) (lf 129205167055019))) (node (node (lf 96217938927759) (lf 16443154611) (lf 123709890863261) (lf 3391869)) (node (lf 12550660251) (lf 9298023808194401697964) (lf 68727060930667) (lf 128655343566906)) (node (lf 368681) (lf 7315529805) (lf 16980484317) (lf 368681)) (node (lf 15906250925) (lf 14832804051) (lf 3522875) (lf 15906250925))) (node (node (lf 7674638256168252850312) (lf 101717107859607) (lf 12986944727638820388896) (lf 128652524994576)) (node (lf 8117288054694580748428) (lf 178126521466952) (lf 1080994218401956012) (lf 126457662455886)) (node (lf 126456052383911) (lf 114363102478534) (lf 3227907) (lf 126456052383911)) (node (lf 96218677297294) (lf 119311441649815) (lf 3162443) (lf 96218677297294)))) (node (node (node (lf 1663117) (lf 106114751766673) (lf 1558295504352788506) (lf 3490145)) (node (lf 47830836371475) (lf 103916399583387) (lf 127558852821190) (lf 105563719991326)) (node (lf 53328528793629) (lf 7047159881) (lf 134706483716275) (lf 1835104)) (node (lf 32438747504683) (lf 132505178595529) (lf 3359007) (lf 32438747504683))) (node (node (lf 1171471) (lf 133053122248883) (lf 68725987057693) (lf 3457393)) (node (lf 32437673615379) (lf 68723839311901) (lf 59930564976683) (lf 123157516910646)) (node (lf 88521357631633) (lf 120410416455883) (lf 942135) (lf 88521357631633)) (node (lf 3288703019) (lf 119861130461395) (lf 3309867) (lf 3288703019))) (node (node (lf 13892837519) (lf 12685058197) (lf 9298167940976811344076) (lf 3383707)) (node (lf 981886983952629915) (lf 1441187618913452080) (lf 68726792478765) (lf 113262583201856)) (node (lf 1482921) (lf 14832738507) (lf 139104127525053) (lf 1482921)) (node (lf 1433647) (lf 16443449557) (lf 3473729) (lf 1433647))) (node (node (lf 1812127763) (lf 101167352037526) (lf 15101206689) (lf 86871887822876)) (node (lf 8117414157133615890572) (lf 14228750536) (lf 1657386792527921232) (lf 138552290541646)) (node (lf 7046766631) (lf 113813011087502) (lf 3350935) (lf 7046766631)) (node (lf 62125695688745) (lf 118761685827734) (lf 3490127) (lf 62125695688745))))) (node (node (node (node (lf 17314234374) (lf 62126769446953) (lf 6510288983) (lf 3539287)) (node (lf 1220629) (lf 4362543145) (lf 15705358563) (lf 117658213859356)) (node (lf 1288047087694561294) (lf 127007486189767) (lf 132507057660081) (lf 1753174)) (node (lf 11879653543) (lf 62127843434569) (lf 3244301) (lf 11879653543))) (node (node (lf 1663131) (lf 132504104607889) (lf 120960977617050) (lf 3211625)) (node (lf 14362591383) (lf 102816283967642) (lf 62129454243913) (lf 126454441230366)) (node (lf 53328528793617) (lf 13490512009) (lf 134156727763122) (lf 1884262)) (node (lf 102816082665643) (lf 132506252353741) (lf 3178789) (lf 102816082665643))) (node (node (lf 25840603750407) (lf 7852171315) (lf 123709890977949) (lf 3252619)) (node (lf 10404369013426366930962) (lf 139100906021045) (lf 130307900334251) (lf 1490998)) (node (lf 123708011454623) (lf 15772262603) (lf 2072701) (lf 123708011454623)) (node (lf 7315267629) (lf 5973385299) (lf 3522863) (lf 7315267629))) (node (node (lf 82209907429036952849072136) (lf 3825655847) (lf 9298167940976408625308) (lf 102264245534736)) (node (lf 85837127663781805736230924) (lf 12953559225) (lf 132507057873101) (lf 128655746220096)) (node (lf 10847144912192706764806) (lf 15906611405) (lf 1974497) (lf 10847144912192706764806)) (node (lf 1360112928808026126) (lf 5973401683) (lf 3195205) (lf 1360112928808026126)))) (node (node (node (lf 2617434119) (lf 132503030849709) (lf 123709622509769) (lf 3490139)) (node (lf 14228553877) (lf 1531963) (lf 7047274567) (lf 128653330300956)) (node (lf 87971601793166) (lf 126457663258823) (lf 1085497268139327664) (lf 128657491050586)) (node (lf 12416589993) (lf 62128917192781) (lf 3490065) (lf 12416589993))) (node (node (lf 1207006484530167821) (lf 1466419) (lf 53332555817045) (lf 3391851)) (node (lf 10330573028833030750228) (lf 35738222026781) (lf 132506789404873) (lf 138549069316126)) (node (lf 6509830173) (lf 15638143177) (lf 68727329415221) (lf 138554169589866)) (node (lf 129205167038635) (lf 8855446076609772716176) (lf 3326245) (lf 129205167038635))) (node (node (lf 10671497359) (lf 12416622771) (lf 121510733389981) (lf 3187075)) (node (lf 12550643867) (lf 106115557138589) (lf 129758144315562) (lf 119859250413626)) (node (lf 1008911880453079196) (lf 15772377291) (lf 16980549869) (lf 1008911880453079196)) (node (lf 12684992683) (lf 5973385237) (lf 3391803) (lf 12684992683))) (node (node (lf 7674566190327676371080) (lf 3691307031) (lf 1585320401323098144) (lf 119856431841296)) (node (lf 121508719763613) (lf 12953526433) (lf 130307900154029) (lf 117661569302606)) (node (lf 127005875364007) (lf 1504246261309030414) (lf 3162371) (lf 127005875364007)) (node (lf 96768768688294) (lf 5839052823) (lf 3342661) (lf 96768768688294)))) (node (node (node (lf 1171597) (lf 106114751783057) (lf 1558296054712647754) (lf 3375457)) (node (lf 3691241495) (lf 1414163272302936090) (lf 128108608643271) (lf 95668115193886)) (node (lf 2214846493) (lf 7047028807) (lf 64329148424243) (lf 126458870415456)) (node (lf 15637749897) (lf 132505178595533) (lf 3391773) (lf 15637749897))) (node (node (lf 13758603405) (lf 133603213615283) (lf 68725718605853) (lf 3309933)) (node (lf 50029859676187) (lf 68723570860061) (lf 131957033337000) (lf 1425454)) (node (lf 6509830161) (lf 50033081294923) (lf 138554908508340) (lf 2064508)) (node (lf 15772016811) (lf 133605092925651) (lf 3326247) (lf 15772016811))) (node (node (lf 113810124972175) (lf 12685090997) (lf 139103322218653) (lf 3416479)) (node (lf 14698143899) (lf 9298010295745849426076) (lf 62129722712141) (lf 131953878499386)) (node (lf 434221) (lf 5436448781) (lf 16980484285) (lf 434221)) (node (lf 15906349229) (lf 16443416787) (lf 3350935) (lf 15906349229))) (node (node (lf 7674638256168252833928) (lf 100617327796375) (lf 15101305049) (lf 131951059927056)) (node (lf 8117414157133615939732) (lf 1679561) (lf 1135037413930401964) (lf 128656685744206)) (node (lf 3288670247) (lf 936862535504150670) (lf 3260675) (lf 3288670247)) (node (lf 1450033) (lf 118211661586583) (lf 3359055) (lf 1450033)))) (node (node (node (lf 1269903) (lf 132504104607917) (lf 121510733439179) (lf 3514795)) (node (lf 30238650327047) (lf 846779546229620890) (lf 127558852821158) (lf 113260301500446)) (node (lf 2214846481) (lf 5973286921) (lf 134706483585203) (lf 138553498501216)) (node (lf 58827026571307) (lf 114912858284177) (lf 3408159) (lf 58827026571307))) (node (node (lf 43431850270727) (lf 133053390684339) (lf 105181121517887267174711324) (lf 3482023)) (node (lf 50029859659795) (lf 106115557187765) (lf 1630362445917470794) (lf 126456051843126)) (node (lf 106113677910173) (lf 129206509478091) (lf 843863) (lf 106113677910173)) (node (lf 4094009387) (lf 133055269994707) (lf 3359023) (lf 4094009387))) (node (node (lf 13892968591) (lf 16443220149) (lf 8265136760400524181660) (lf 85771570872336)) (node (lf 1286173) (lf 1441187618913452064) (lf 68727060930605) (lf 117660629778496)) (node (lf 1482925) (lf 15906480331) (lf 1139544861982818492) (lf 1482925)) (node (lf 26941189349391) (lf 14564368533) (lf 3506497) (lf 26941189349391))) (node (node (lf 3422740499) (lf 100617260679318) (lf 1013430876934635680) (lf 100066027552796)) (node (lf 1302559) (lf 1630279) (lf 1657386792527921200) (lf 119861129461846)) (node (lf 3825606697) (lf 1712209) (lf 3482023) (lf 3825606697)) (node (lf 35737416622097) (lf 118211594469526) (lf 3539279) (lf 35737416622097))))) (node (node (node (node (lf 1543626759) (lf 62126769446929) (lf 6510288981) (lf 3359067)) (node (lf 1946329107) (lf 106115288719541) (lf 16242229475) (lf 119857237147676)) (node (lf 88521357615255) (lf 127008023060679) (lf 16175145137) (lf 138552827412566)) (node (lf 12416524455) (lf 62128917192783) (lf 3326221) (lf 12416524455))) (node (node (lf 1663147) (lf 8855301943827497320616) (lf 120960977551514) (lf 3309929)) (node (lf 3825393685) (lf 1548349) (lf 62129454243881) (lf 128653464518686)) (node (lf 53330676293663) (lf 14564335817) (lf 133605831098546) (lf 138553901154406)) (node (lf 11745468587) (lf 132506252353737) (lf 3195173) (lf 11745468587))) (node (node (lf 43432789794823) (lf 4094107701) (lf 139103053766869) (lf 3277175)) (node (lf 10671595675) (lf 103916399599773) (lf 130307900137643) (lf 105565599039546)) (node (lf 106113677893777) (lf 129207314800843) (lf 1711436585663037500) (lf 106113677893777)) (node (lf 4094009357) (lf 5704933397) (lf 3162419) (lf 4094009357))) (node (node (lf 82209907429036952849055752) (lf 3825655831) (lf 1843297) (lf 105562780467216)) (node (lf 121506840682651) (lf 12953559217) (lf 132507057873069) (lf 131954281152576)) (node (lf 100617059377319) (lf 1695823) (lf 1974465) (lf 100617059377319)) (node (lf 97318524510375) (lf 5973401671) (lf 3227973) (lf 97318524510375)))) (node (node (node (lf 4764917767) (lf 106114751783081) (lf 123159866671304) (lf 3539291)) (node (lf 1237015) (lf 33539064422427) (lf 7047274535) (lf 131951865233436)) (node (lf 87971601760398) (lf 126458200129735) (lf 1990771) (lf 131956025983066)) (node (lf 15637815465) (lf 62128917192777) (lf 3522833) (lf 15637815465))) (node (node (lf 10537279629) (lf 11289920813158069854226) (lf 53332555817037) (lf 3457387)) (node (lf 1269787) (lf 68723839311931) (lf 132506789404841) (lf 100067235512366)) (node (lf 35736342732817) (lf 14564270217) (lf 1675403390463148084) (lf 1966192)) (node (lf 15772000427) (lf 1728595) (lf 3162407) (lf 15772000427))) (node (node (lf 11745239183) (lf 12685058227) (lf 139103053766813) (lf 3219847)) (node (lf 14698127515) (lf 106115557073053) (lf 129207784521898) (lf 123157785346106)) (node (lf 1008911880453079184) (lf 1053962173398221003) (lf 16980549853) (lf 1008911880453079184)) (node (lf 15906218155) (lf 7852433429) (lf 3473723) (lf 15906218155))) (node (node (lf 7674638247921714299016) (lf 101717107957927) (lf 1585320401323032608) (lf 123154966773776)) (node (lf 121508719730829) (lf 12953460897) (lf 1135039063399416012) (lf 119860592590926)) (node (lf 100067236446375) (lf 1504245711217672206) (lf 3187075) (lf 100067236446375)) (node (lf 96768768688270) (lf 12617969311018801217558) (lf 3211591) (lf 96768768688270)))) (node (node (node (lf 1269901) (lf 132504104607919) (lf 1558296054712647706) (lf 3408225)) (node (lf 5838725143) (lf 1414162721943142426) (lf 128108608413863) (lf 100066161770526)) (node (lf 18144022470673) (lf 5973352521) (lf 7718199347) (lf 128657893703776)) (node (lf 8560118009301034123400) (lf 114912858316945) (lf 3490077) (lf 8560118009301034123400))) (node (node (lf 95118293082253) (lf 133603213631667) (lf 68725987057749) (lf 3285391)) (node (lf 50029725442067) (lf 68723839311925) (lf 1925227) (lf 105565330604086)) (node (lf 6510092321) (lf 58829979639883) (lf 942183) (lf 6510092321)) (node (lf 15772115115) (lf 133605361361107) (lf 3162411) (lf 15772115115))) (node (node (lf 113811198713999) (lf 12416622741) (lf 139103053717661) (lf 3506557)) (node (lf 120409073901723) (lf 9298023808193998979228) (lf 62129722712109) (lf 1523770)) (node (lf 160532187676712) (lf 7315628109) (lf 16980353213) (lf 160532187676712)) (node (lf 15906218125) (lf 14295916693) (lf 3375425) (lf 15906218125))) (node (node (lf 1543675923) (lf 101167352135846) (lf 15101305041) (lf 1179664)) (node (lf 8117414157133615939724) (lf 1745097) (lf 1135039063399170220) (lf 131955220676686)) (node (lf 3825541159) (lf 114363102478478) (lf 3293443) (lf 3825541159)) (node (lf 35737416622125) (lf 118761685926086) (lf 3408207) (lf 35737416622125)))) (node (node (node (lf 1400975) (lf 106114751733905) (lf 121510733439131) (lf 3539297)) (node (lf 47832447049751) (lf 103366643826858) (lf 127558852591782) (lf 117658348077086)) (node (lf 4362346527) (lf 14027399367) (lf 133605898215603) (lf 128658296356966)) (node (lf 58827831894059) (lf 132506252353743) (lf 3473695) (lf 58827831894059))) (node (node (lf 25840603766799) (lf 1482805) (lf 123709890978005) (lf 3506545)) (node (lf 50031738740763) (lf 106115557187757) (lf 1630362445917470762) (lf 128655075131446)) (node (lf 123705863954589) (lf 13893214411) (lf 843831) (lf 123705863954589)) (node (lf 7315234859) (lf 133055538430163) (lf 3408175) (lf 7315234859))) (node (node (lf 113811198828687) (lf 16443154581) (lf 9298167940976811344028) (lf 86871082516496)) (node (lf 51129237069837) (lf 1441187618913386528) (lf 13429734148749316948012) (lf 119859653066816)) (node (lf 12081004712) (lf 14832771277) (lf 2072817) (lf 12081004712)) (node (lf 1360113478899417126) (lf 16443482325) (lf 3522881) (lf 1360113478899417126))) (node (node (lf 5570224147) (lf 1515577) (lf 1859683) (lf 102265050841116)) (node (lf 17044242358287) (lf 12027736546106405347334) (lf 1657386792527724592) (lf 126458199326806)) (node (lf 7046832169) (lf 53331750412365) (lf 3514795) (lf 7046832169)) (node (lf 62126769446959) (lf 1777753) (lf 3162451) (lf 62126769446959))))) (node (node (node (node (lf 2617368583) (lf 106114751783085) (lf 6510288969) (lf 3391835)) (node (lf 3557007381) (lf 106115288719529) (lf 16242262243) (lf 123155772080156)) (node (lf 88521357615247) (lf 127008023109831) (lf 132506789224625) (lf 123159932829786)) (node (lf 11342766217) (lf 53331750412305) (lf 3162383) (lf 11342766217))) (node (node (lf 909820593553129612) (lf 8855234388183685070992) (lf 120410617757850) (lf 3342697)) (node (lf 5972877321) (lf 35738222026805) (lf 62129453998121) (lf 131951999451166)) (node (lf 2214830097) (lf 15638077641) (lf 2007157) (lf 131957099724906)) (node (lf 129204361732267) (lf 8855446076609906966728) (lf 3227941) (lf 129204361732267))) (node (node (lf 43433863667727) (lf 3825639445) (lf 121510733455517) (lf 3309943)) (node (lf 102815008792731) (lf 139100906021037) (lf 129758144512202) (lf 113262180548666)) (node (lf 123705863938193) (lf 14698537163) (lf 1711436585662906428) (lf 123705863938193)) (node (lf 7315365933) (lf 6241853525) (lf 3277107) (lf 7315365933))) (node (node (lf 114910844690577) (lf 3691405351) (lf 53332555800657) (lf 113259361976336)) (node (lf 121508719730843) (lf 12953559201) (lf 139104127639757) (lf 1572928)) (node (lf 127005338443943) (lf 1504246261309063238) (lf 1843393) (lf 127005338443943)) (node (lf 97318524477583) (lf 5973401623) (lf 3260741) (lf 97318524477583)))) (node (node (node (lf 13422952585) (lf 97318524493969) (lf 1794139) (lf 3244381)) (node (lf 2080563219) (lf 1414163272303001642) (lf 6913024039) (lf 1277980)) (node (lf 87421510402190) (lf 1646665) (lf 7852679251) (lf 1785946)) (node (lf 12416524425) (lf 62128917192721) (lf 3522841) (lf 12416524425))) (node (node (lf 11611021453) (lf 102816619602099) (lf 68725987057755) (lf 3506539)) (node (lf 17044376608787) (lf 68723570860085) (lf 131957033582792) (lf 105564793733166)) (node (lf 53330676293661) (lf 15638012041) (lf 139104664576213) (lf 138554572243056)) (node (lf 12550791339) (lf 12470512451469814947858) (lf 3211559) (lf 12550791339))) (node (node (lf 13892722831) (lf 12148170901) (lf 123709890928797) (lf 3375485)) (node (lf 120409073885339) (lf 139100905906333) (lf 1941613) (lf 126456320278586)) (node (lf 1008911880453062800) (lf 6241755211) (lf 16980549821) (lf 1008911880453062800)) (node (lf 12685025453) (lf 14564368595) (lf 3506491) (lf 12685025453))) (node (node (lf 7674638256168252850316) (lf 101717107957911) (lf 1585320401054597152) (lf 126453501706256)) (node (lf 6936696433977169445004) (lf 869298094524989600) (lf 1135039063399415980) (lf 123159127523406)) (node (lf 126455515512999) (lf 114912858300615) (lf 3195139) (lf 126455515512999)) (node (lf 96768768655502) (lf 119311441748119) (lf 3342663) (lf 96768768655502)))) (node (node (node (lf 1400973) (lf 132503030849681) (lf 1558296054712582170) (lf 3473761)) (node (lf 30238650327059) (lf 103916399648923) (lf 127008828350631) (lf 102265185058846)) (node (lf 35736342749213) (lf 7047094345) (lf 134706483716307) (lf 131956428636256)) (node (lf 1400875) (lf 123709085573321) (lf 3522845) (lf 1400875))) (node (node (lf 112710479126669) (lf 102266796671155) (lf 68725987057741) (lf 3375473)) (node (lf 50031738724379) (lf 68723839311917) (lf 59930565173291) (lf 117659958689846)) (node (lf 53330676293649) (lf 1486237360290627659) (lf 942167) (lf 53330676293649)) (node (lf 1053944579064430763) (lf 133605361377491) (lf 3244331) (lf 1053944579064430763))) (node (node (lf 11745353871) (lf 16443187381) (lf 139103053652125) (lf 3539325)) (node (lf 14698373275) (lf 1581121) (lf 68726792478797) (lf 138550948364346)) (node (lf 1417385) (lf 14027432139) (lf 139104664395965) (lf 1417385)) (node (lf 8707709976289488486540) (lf 14832836821) (lf 3408193) (lf 8707709976289488486540))) (node (node (lf 5570207763) (lf 101167352135830) (lf 15101304993) (lf 138548129792016)) (node (lf 8117414155484147122316) (lf 1745101) (lf 1974385) (lf 1687630)) (node (lf 2751782921) (lf 114363102445710) (lf 3326211) (lf 2751782921)) (node (lf 35737416622121) (lf 118761685926038) (lf 3457359) (lf 35737416622121)))) (node (node (node (lf 1663119) (lf 132504104607913) (lf 120960977617098) (lf 3162467)) (node (lf 118209782210711) (lf 103366643826842) (lf 127008761233574) (lf 119857371365406)) (node (lf 6509830175) (lf 14564270279) (lf 134156727894226) (lf 131956831289446)) (node (lf 1342130966160048171) (lf 123709085573265) (lf 3490079) (lf 1342130966160048171))) (node (node (lf 43432789811215) (lf 3825639475) (lf 123709890977997) (lf 3539313)) (node (lf 50031738707987) (lf 106115557187741) (lf 1630362445917274154) (lf 131953610063926)) (node (lf 106113677910161) (lf 129207314784459) (lf 712759) (lf 106113677910161)) (node (lf 4094042157) (lf 133055538446547) (lf 3457327) (lf 4094042157))) (node (node (lf 1187857) (lf 1499191) (lf 9298167940976811278492) (lf 95667175669776)) (node (lf 85837127663781805736280084) (lf 1441187618644951072) (lf 13429788191944845393964) (lf 123158187999296)) (node (lf 1368103) (lf 15906513101) (lf 2072801) (lf 1368103)) (node (lf 1360113478899417102) (lf 14832803989) (lf 3547567) (lf 1360113478899417102))) (node (node (lf 3422773267) (lf 4362543159) (lf 194621209362531) (lf 105563585773596)) (node (lf 1288047087694594070) (lf 12027736550504451858438) (lf 1657386792259289136) (lf 128657222615126)) (node (lf 7046897705) (lf 62127843434573) (lf 3547567) (lf 7046897705)) (node (lf 62125695688721) (lf 53332287348821) (lf 3342675) (lf 62125695688721))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1aba39ac3b707e9 0x1992357c1ff040a 0x197e357865f03fa 0xfda357c38506cd) (w 0xbe228dc2770a36 0xc741ba4737864a 0x14ec381473986f2 0x1cf629e86c28e77)) (q (w 0x175439fc6590b31 0x53a3a1c0ff0e83 0xdd408580f7072a 0x8400b80a10116) (w 0x19642ea4745803a 0x1d263a082dc8e8f 0x49405e82ab01fe 0x1c3c35486d50d1e))) (q (q (w 0x3dc1ca865f0e32 0x840da801706ea 0x1d1404f808b003a 0x1cb4046833b0996) (w 0x1d3605e80fe8e97 0x1c3c35486d5024a 0x1d1604f87448e9f 0x1d2a3a8c01d06e9)) (q (w 0x1d2e2af85610aba 0x1543a9c39506e9 0x17762bf85dc8eab 0x167c16f857d0bb5) (w 0x107c0d9874a8eaf 0x132c263851707ee 0x152c18082f90676 0x14c4297854f0a9a)))) (q (q (q (w 0xd24263474b87fa 0xff43a583f50a2e 0xc94206474b8a96 0xdc428b83f50eb3) (w 0x14bc2a5855f098e 0x1d7624084988eb7 0x11ba3afc6590b75 0x1cfc3094761824a)) (q (w 0x1c8a3b2c1030ec7 0xd243ad473d8e7a 0x1d3c3b187608eb7 0x19642e447618d52) (w 0x19ba3b3c6130b93 0x1cf23b4c71f071e 0x61413b476b860e 0x5740d3816e8edb))) (q (q (w 0x1dbe13d8277030a 0x741ba837b0ec1 0x6d43b7808d0e8a 0x153c2b0855f0ed6) (w 0x107c2a584cb060e 0xc0417c833b0a9a 0x131c28b85190e32 0x1d6c18082f90676)) (q (w 0x14bc2a5855f0e96 0x1d1c2dd45178a62 0x1d161a2841e8a33 0x9da28bc5170e05) (w 0x624259474b84fa 0x1d861ab87368eb7 0xcf417c476f86ee 0x1dce32c86368ee3))))) (q (q (q (q (w 0xdda28bc5170e51 0xe6c17c4775803e 0x1ce41864777872a 0x74240877986f2) (w 0x1dee1a484cb098e 0x4042d0c57f0b41 0x190c318477d817a 0x137e17884df0bca)) (q (w 0x18f42c5c61b0b15 0x1dfe3af86368c63 0x145c1f0877b0e51 0x7f416f45178a96) (w 0x1c34218868c8ef7 0x1e0e14482768f03 0x1e162df863b0b39 0x9da3c3c2ab0d19))) (q (q (w 0x14ec3674789811a 0x158428b86e68f17 0x1cee39d87228a2f 0x4943c6c0bd0201) (w 0x1e4629f86c28f1f 0x1dbc1bc47938e06 0x1e560ce81de8edf 0x19b2349c6930d2e)) (q (w 0x4323cbc1250242 0x192c2e247998282 0x17160aa822d0b46 0x147a3cdc09f021d) (w 0x1e761d983f707b2 0x14ca16cc2ad05b1 0xc941fc479f84ae 0x7c26547a1863a)))) (q (q (q (w 0x4023d2c1ed0f47 0x24c08147a78f0a 0x92c11b47a9823e 0x1eb62e485d48f57) (w 0x1ebe2bd85bf03c1 0x1d823d8c1030b3a 0x5ac24d4761879e 0xb743a081028f67)) (q (w 0x1ede3b2846c8f6b 0x1ee632886530c29 0x18623ddc05d0215 0x1efe2ed87bd8c36) (w 0x1f0e16e87c188da 0x17e22fbc63b0bed 0x1f162e085f98c36 0x1f260f087c786d6))) (q (q (w 0x175a3e5c76308d9 0x11b23e6c6510ca6 0x18123e7c57d0c32 0x1f4e30987d18cb2) (w 0x172a3eac57d0b9d 0x1f662cd87d78ca6 0x1b2a3eac7d50c15 0x193a3edc0cb019a)) (q (w 0x15e42f547dd8fa2 0xbe23efc5ab05e2 0xc1c1b847e1872e 0x1f8621f87e08fc7) (w 0x1f9622483390849 0x16fa3f3c7bf05b9 0x1ebc2ec45bf8af6 0x16042dd81e08f5f)))))) (q (q (q (q (q (w 0x1fa61c882f88b77 0x18023f5c22b0521 0x1dcc2cc46018cb2 0x170e2bf85c28b33) (w 0x9ea3f6c1a503d9 0x112417c47ef82d6 0x1fc630086128893 0x167a328c6530ca1)) (q (w 0x164085457d8afa 0x7b23f9c0d10b3f 0x178417847f580ba 0x5542bc85aa8fef) (w 0xbc412385eb0af3 0x9b400d81f0848f 0x16ae0d182a1053a 0x42a3fcc3470849))) (q (q (w 0x8414e47fb80ae 0x7415147fd853e 0x20063af86128fff 0x1b62401c057021d) (w 0x6c4265480580b2 0x11c63dc8470900f 0xb72404c4810991 0x19642f9480b8f5e)) (q (w 0xdac407c613101b 0x204e32986069023 0xdac40ac5f70b39 0xddc00f8370902f) (w 0x206e1a3841e9033 0x7c240ec16b0939 0x2086012881f82d6 0x16c1bb8375061a)))) (q (q (q (w 0xab415586909047 0x1b3c1558688904b 0x20a63ab8102904f 0x20ae02d81af03d9) (w 0x1b3c35180b10d11 0xaec117829c905b 0xc941ab83aa905f 0x18e2418c37706f2)) (q (w 0x132c24348338af6 0x10cc38348358046 0x13d241bc6870e36 0xbdc1d5483986be) (w 0x1964314483b85ea 0xacc0ce82928cb3 0x20fe3d782de907b 0x210600b801d00d1))) (q (q (w 0xb6a314c7470c51 0x196432748438f9a 0x92c129829e908b 0xb6c3d68290908f) (w 0x212e325856a9093 0x21360aa80030b46 0x146416e419b8336 0x15ac001484f83be)) (q (w 0x194c2de456b8ada 0x118a2dec5cb0adb 0x1eb414945cb87a2 0x1b540ce86b28f5b) (w 0x214e1cc82f890a3 0x15222bfc57f0ba1 0x172432745d1899e 0x8401184cc90ab))))) (q (q (q (q (w 0x65c26784c890af 0x7400f84cc90b3 0x17ce3b985f290b7 0x15ee31c857b0bb1) (w 0x42a31cc1ff03b9 0x21760108773803a 0x107c222c4450891 0x217e31d862c8893)) (q (w 0x21860e581cf03d9 0x12fa431c18303d9 0x194c3154865833a 0x21a61d0814e90cf) (w 0x77a435c50309e1 0x15b4315477f8efe 0x178432585fc8adb 0x178432585f08bfb))) (q (q (w 0x1f8219bc2f1066e 0x7ec33945f1887a 0x7640fe862b8d62 0x18ae32f862a8d63) (w 0xbe23f0c4d10a91 0xfec1fb83010812 0xfdc18f830a90db 0xedc213486f87f6)) (q (w 0x21ce26884fc90e3 0xde23b6c76d02dd 0x10fc17c4875860e 0x21e621e841e90ef) (w 0x42a43dc2b30cfd 0xbe243ec1ed0042 0x1e841fb887f87ae 0x1741ba488186ba)))) (q (q (q (w 0x221618083709107 0xfe2443c15b0451 0xcb417c47618ec2 0x102c17c488987b2) (w 0x8ac13d488b8812 0x223e0ab8288911b 0x21da448c3d105f1 0x11dc0854893887a)) (q (w 0x225e0d981f0912b 0x13f23f4c3970fd1 0xe741b848998efe 0x22760c2816e9137) (w 0x152244fc76d04f5 0x17822c0c5810c9e 0x178617880031096 0x155c425c25b0a65))) (q (q (w 0xe961d282f89143 0x9ea451c04b0215 0x8d415148a5846a 0x22a615e82a0914f) (w 0x42a3efc7df02a9 0xb52455c04b0282 0x11aa456c55704b6 0xbdc22f47e78fce)) (q (w 0xe3c237445d88ba 0x22be30d863c88bf 0x147a458c3b707ed 0xed421188b387ba) (w 0x22de1a28370916b 0x22e61fd831f07ed 0x22ee0f981ed0c55 0x3fc45ec76308d5))))))) (q (q (q (q (q (q (w 0x109c1ac8422917f 0x230e04a80fe9183 0x1212462c2350a49 0x194c2cd48c7892e) (w 0xc9c18e849c9193 0x23363ec82929197 0x233e2118023083d 0x13ca468c2b905b5)) (q (w 0x35414f44f386c6 0x104c2c0860491a7 0xda440784688b03 0x134425d48d5870a) (w 0x2366191801091af 0x232430348db831e 0x2f420b874d0c0f 0xe8e1d183a49193))) (q (q (w 0xe9619a80b3082d 0x18b6316863b0c11 0x237619a84c10826 0x237e128825b0539) (w 0x404470c76308dd 0x239601f838711c7 0x1ca473c0b101fd 0xc1c1fd48e98022)) (q (w 0x218e43181f091d7 0x23b62b3855f05a9 0x23be011801b06e9 0x23c620a87d308d5) (w 0x148230cc8af0c31 0x32408548af846a 0x23d62d088c291e7 0x13e247bc8e101fd)))) (q (q (q (w 0x6d445348f9870a 0x5a4256849a91f7 0x17ae2f582f0895b 0x152247ec059021d) (w 0xdec23648ff8f9a 0x240e1ba86131203 0x2342482c76301fd 0x42a483c61d0bba)) (q (w 0x7c08549098222 0x241e483846a9217 0xfd2486c2b30521 0xe1427e490f8616) (w 0x244e0b782749223 0x245613a815902dd 0x147c29282510a65 0x11b248cc481122f))) (q (q (w 0x62c13c491b8fa6 0x247e1438274923b 0x1092490c1690935 0xbc2491c4cd0042) (w 0xc2424c45e58bca 0x12643ad849e924b 0x249e12d829e8eb7 0x24a60cb83310995)) (q (w 0x107a495c0bd0529 0x12c2496c33f087e 0x2f420b44b18312 0x24c620683f6925f) (w 0x11b22f4c5e905e1 0xfc499c369101e 0x17f62fe82f0926b 0x182a49bc81108dd))))) (q (q (q (q (w 0x35c213460b8c36 0x18163a386049273 0x131a3a3c409121d 0x24f6264893b804a) (w 0x151a49fc30707e9 0x120449d494190aa 0xfc080493b9012 0x251613f82de9287)) (q (w 0x205e01f88170201 0x18aa4a3c1870021 0xf74450462b85ae 0x252602b88969143) (w 0xa16bc2d71175 0x15dc00145758aea 0x15be2b780028aef 0xa2b8c5710005))) (q (q (w 0x168c0aa40038ae6 0x168e2d281548ae7 0x5522d2c5a702a9 0x178c17841558b52) (w 0xbc62f382f08b4f 0x15022d4c6450a81 0x19242a045e38c8e 0x164e32985928a83)) (q (w 0x16522c4c63b0b11 0x177c2c645958c36 0x163e2ef858e8b1b 0x187a2cbc5df0b2d) (w 0x192c2c345df8c96 0x16b632585ac8b0f 0x15ba2dac64b0b69 0x19342d1456f8c9a)))) (q (q (q (w 0x169e32685a68b47 0x16922b8c6430ae1 0x190c2f245a58c86 0xe31a80028bcb) (w 0x15d2178c63505e1 0x18442f445758c22 0x16162e985848bcf 0x15da2d9c5d30b65)) (q (w 0xd7c43545778ba6 0x17a61d888788ba7 0x2392308c0211069 0x93c045461b8246) (w 0x18d640985f48c3f 0x1eaa31dc0b71219 0xaac16d464384de 0x12e625c85488c8b))) (q (q (w 0x13f2323c28d097d 0x1092324c2dd0af6 0xf44459464b8682 0x14841e985248c9b) (w 0x1eae40a81008ca7 0x181c20c481586da 0x21ae15b8578906b 0x2dc2a487dd082d)) (q (w 0x3c243cc2b30866 0x22ce062810b0026 0x206245dc4330749 0x14cc29148e5860e) (w 0x252e23e8524921b 0x96607a82590115 0x8d43fe494d81e2 0x25461d68522929f)))))) (q (q (q (q (q (w 0x1eac1b449538456 0x255601f83890f57 0x252e11583ad1295 0x21e23a5c22b0e95) (w 0x177416d495789a2 0x256e3ee841492b3 0x16024aec60b0829 0x10524afc4d1066a)) (q (w 0x256c2a349618c0e 0xdb24adc2b3016e 0x177417049638bee 0x144c20a42e18cae) (w 0xb6a4b2c5470c76 0xd9a4b3c0ff0e82 0x13d24b4c4f90be6 0x25b6266896b839a))) (q (q (w 0x2341fc496f898e 0x1e26115878892e3 0x137626e85e70c65 0x256a319c0230845) (w 0x134427c495b8866 0x143c4a0863a92e7 0x18ea287c4330a2a 0x109228ac60d0afe)) (q (w 0x25ba4bac331015a 0xeb41fb496f868a 0x10cc05b896492ef 0xb7c2bd84fe92cb) (w 0x2cc219841492f3 0x25f609787e692f7 0xbfa2fec5fd075d 0x115c17c497f8012)))) (q (q (q (w 0x17742fd445588aa 0x260e17b840c9303 0xb6a4c2c1971011 0xeb41fa4987826a) (w 0x1abc209898985f6 0x26361de83f49317 0x263e18284ab0931 0x263a4c8c3ad0829)) (q (w 0x25fc1b349938902 0x1204263497f86d2 0x14bc1d9851e932b 0x8c429885208a5f) (w 0x1794307843a8a63 0x138c19f84c68877 0x183e18f840c867f 0x12ea4cbc3b7119d))) (q (q (w 0x189a1a7c355069e 0xc141fa49998af2 0x151c3dc846a9337 0xb6c3df846a933b) (w 0xab44ac861c933f 0x26861a5842492b3 0xcc41b449a381ae 0x127c190849a934b)) (q (w 0x14cc3cf8914934f 0x26a6155897c922b 0x8e6150824d0471 0xa824d5c7cb01fd) (w 0x26be0da89ad8196 0xa824d8c0ad0fd5 0x26324d9c2bd0356 0x233a4dac2f5060a))))) (q (q (q (q (w 0x8d413a49b78776 0x25864b080fe9373 0x112c4ddc44705f1 0x13341b1896a8897) (w 0x16dc0cf496b898e 0x17cc27e419f8b4a 0x1ee42a445a586d2 0x10e4159846d0b6f)) (q (w 0x1ee60b6849a8be7 0x9ec13c824b0475 0x26fe13e82de937b 0x17ca4e0c4e3098d) (w 0xd7439b49c3899e 0x29c081473787ae 0xab416d40a780c6 0x271e15682dc938b))) (q (q (w 0x1f3a4e4c7d50829 0xab43f347cf86f6 0x210e42185469397 0x6ae11a81ab0539) (w 0x262a4e6c28d0981 0x262e309880d0fa2 0xbe24e7c7bd0c5d 0x8d414f49d186ba)) (q (w 0x25ce1c2897293a7 0xdaa4eac2351225 0x3f420a49d78bf6 0x2596159896493b3) (w 0x276e02981390215 0x1d124eec3070931 0x1f8a1e9c3dd07a6 0x186427e49df8eea)))) (q (q (q (w 0x278e225842493c3 0x27961a487510999 0x116a4e0c33b1381 0x80c2bc49e785ea) (w 0x27408149e98402 0x27b611f85c493d7 0x14b24f7c33106e9 0x21fa296c5e70c82)) (q (w 0xd241ba464186b2 0x8d43b688a493e3 0x1d4e19d87528edb 0x214a19dc33b06e1) (w 0xe6444243938726 0xde4011810a90a7 0x23941d98392910b 0xc0440c48a5927e))) (q (q (w 0x120c29782f893e7 0x22461ac889093eb 0xef24fbc22b0a41 0xcac3ad49f9879e) (w 0x60c0b649fb8932 0x186630c84fe93fb 0xa4a4ffc1d509e1 0x8ac13a47d58faa)) (q (w 0x17e62fc862e9403 0x27861c789e108bd 0x105230cc61908dd 0x128427f4a03816e) (w 0x281e240875a940b 0x152c299815b09e9 0x282e062810a9413 0x1e4a4e5c42f1395)))))))) (q (q (q (q (q (q (q (w 0xe84472476b8ed6 0x283e2148546941b 0x165c16d80a901bd 0x2a6155861d0bba) (w 0x7041a983cb048d 0x70607080df02f6 0x91e1b583e508dd 0x1aea1e5c439120d)) (q (w 0xbec49b43e58a6a 0x241e1fb83fb07fa 0x284621787c1138d 0x271a509c4810999) (w 0x6d415148ff91fe 0x15ee2bd8872942b 0x77a50bc05b06e9 0xb040ae4a198a32))) (q (q (w 0x2e42bb4a1b858a 0x287e15a82da943b 0xad416d82490a8d 0x7d40fb85728493) (w 0xab43d689c69443 0x114422782f89447 0x289e21889a8944b 0x28a6153828105b5)) (q (w 0x28ae0fa81f702a9 0xa84516c24d0545 0x27f60f389fc945f 0x147a518c43111e1) (w 0x19ea519c3d9079e 0x85c0f6467b8232 0x4dc0fd8a10946b 0x28e62408a32946f)))) (q (q (q (w 0x7c251dc05b06f1 0x21da0b8c86302e2 0x85c0f7487787ae 0x28fe09e810a947b) (w 0x1f4c2094a41818e 0x8cc14e4a4388d6 0x203e4078368948b 0x1cc0c9832f11d1)) (q (w 0x2654240896c948f 0x29260b381ea92db 0x20f2525c61308d5 0x2cc0804a4d816e) (w 0x294618182f8949f 0x21543f04a538fca 0x108a41ec2b3107a 0x6c2104855888a))) (q (q (w 0xd1c1b883790e6e 0xe3c23887e094ab 0x21cc0ce877e88e3 0x295e3d682dc8eff) (w 0x29660e7824d05a9 0x274252dc9f907f1 0x2746213842507a2 0x8da52ec215029d)) (q (w 0x297e292851f04a2 0xdda530c02103e1 0xedc29247618ec2 0x147c128852494c7) (w 0x6ec4264a65876e 0x299411b85248377 0x15ec4e3484d876e 0x5ac13c457b840a))))) (q (q (q (q (w 0xc1c012817094cf 0x2212534c37706ea 0x6240b6488580b2 0xa4a535c499093e) (w 0x4b416e4a6d8b7a 0xe843364a6f8556 0x29c60fe81fb0e2e 0xa3a539c36309e9)) (q (w 0x15b425f45bd8b7a 0x29d6183849e8adb 0xde41ba831d13a1 0x29e6069810a94ef) (w 0x29aa53dc30505f1 0x8ec13b4a7d860e 0x26f40b78159030a 0x20f621c883c94ff))) (q (q (w 0xeaa540c5b50ae5 0x170c0ee4a8386ba 0x25160fe8944950b 0xc1c43a876111d5) (w 0x146628c81dc8ec3 0x1272543c33d06e9 0xacc3464a89860e 0x7340ea80269517)) (q (w 0x2a3e0e984f4951b 0x213a548c30507f1 0x1e844f94a93854a 0x3242268424952b) (w 0xeec1e88424952f 0xdec4f74a999272 0xa3c0af8a009537 0x28062e1857f03ba)))) (q (q (q (w 0x21521ddc3d10775 0x223254ec2f9076a 0x75c0ae488d82be 0x2d404280de953f) (w 0x13241ad84cc810b 0x2a8629d86e0816b 0x2a8e02080470cb9 0x2a8c34d803d0ccd)) (q (w 0x2a961c484fe9547 0x203e1c2880f08dd 0x1b7c34c81230cc9 0x14ec29e86b6954f) (w 0x1bf429f86ba8d6f 0x2c434046b78d6e 0x11aa37ec6c70d36 0x13942644aa98872))) (q (q (w 0x2ab629d871e9557 0x1c02557c38506d1 0x2a3c1504aad955a 0x1a62547c0b50992) (w 0x572558c6d9008e 0xa8a559c20d040e 0x6c0f64ab581aa 0x2ae606882a0956f)) (q (w 0xef255dcab70541 0x1f8220ec41d07a2 0xae4096843305c2 0x1484329879e85c3) (w 0x2afe4d38308957b 0x126a560c481093d 0x6140f54ac38902 0xf441dc4ac58316)))))) (q (q (q (q (q (w 0x68c43082a0958f 0x62c0c281e89593 0xe1c1c786f483d3 0x10bc21886909597) (w 0x2b3e4068368959b 0xda2568c33506cd 0x258c3044ad3866a 0x23c24b1c41305f6)) (q (w 0x3541504ad5885e 0xbdc1de893095af 0x10e4388493185e6 0xa82388cacd0d0a) (w 0x2b36068810b003a 0x254256cc01f10e1 0xbd423049518a4e 0x1c4441b4adb85e6))) (q (q (w 0x2b7626886a4906f 0x7b256fc0a107ed 0x1092570c1af009a 0x2b961a58ae3819a) (w 0x11b2573c021053d 0x740f74ae9870a 0x2b160c58185158a 0x7b24e4c0b71391)) (q (w 0x14ec34e4aeb8072 0x2bbe19a841695db 0x644578c32b0965 0x12f60ce84bc95e7) (w 0x2bd6195831f0eb9 0x1ee257bc169046d 0x2af413b4af98966 0x2bf613c823695f7)))) (q (q (q (w 0x2bfe27184ab05f1 0x2c0629086530a65 0x2c0e1cf805506e9 0x1c62193c3270965) (w 0xbdc1d44b058806 0x2c1438143a985ea 0xfd4190890e960f 0x2c2e02b879a9613)) (q (w 0x9d2586c01d03d5 0x16c5344b0f8476 0x1e960d987a494d3 0x7ba586cb0d03dd) (w 0x1e6a588c18d0312 0x6bc1504b1381a2 0x12a42d38622962b 0x1a8258cc179162f))) (q (q (w 0x1e5e3cb865d026e 0x1f0a58dc38508dd 0x21da3e1c2ab025e 0x7442e9440b8816) (w 0x1e5e3cb8aa68ba7 0xb82287c2b30a1d 0x2dc05442e1840a 0x21de0e684f08153)) (q (w 0x1d72553c2b91085 0xd1453b4b1d8612 0x2c863de846a963f 0x2c8e143828502b9) (w 0x1de2592c30b07f1 0x8455b4b27804a 0x126c4d384b29653 0x2cb602b8a0a9657))))) (q (q (q (q (w 0x192a43ec05710f9 0x1212325ca9d088a 0x26642544a9d8a3a 0x19b41c486ee9333) (w 0x1e660288798965f 0x2cc626480b509e9 0x1de255fcabf093d 0x13444f04b338692)) (q (w 0x2cde19a8418966b 0x53a59cc3350981 0x10bc3744b3b818a 0xcbe1978010967b) (w 0x2cfe15e82bb02b9 0x20be15d8ae7105d 0x1302573c2351579 0x5a4241462d8c5a))) (q (q (w 0x8d44dc8b419602 0x2d16228888a9687 0x2d1e4ea81831371 0x572318c63100c5) (w 0x10cc3874b49845e 0x8c1504b4b8d1e 0x2d3e1db851e969b 0x15da057c0af0aed)) (q (w 0x2d4e2f58b518122 0x2d225aac0cf0849 0x2d5e15182a1058a 0xa72014c02901c5) (w 0x27a42f540e3846a 0xfec18f887e96b3 0x6c430487f87ee 0x13225adc29d0546)))) (q (q (q (w 0x19725aecb3103a2 0x6345954b5f83fe 0x2d8e0b5827496c3 0x9dc13c81691691) (w 0x10544a8854696cb 0x1a7629b869c92a3 0xa7a5b3c09f14cd 0x249c4574b698586)) (q (w 0x840128870924f 0x2db6143815c96d7 0x1a121f2c3e50d81 0x1b06080878d0162) (w 0x1e525b7c5350d9d 0xdaa2b6c19d0ada 0x14d438e4b718922 0x2dd619a88c896e7))) (q (q (w 0xf9429c853d0e41 0x14d429c86ba87cb 0x1c8604683f68d77 0x1b0a5bbc43108d9) (w 0x2dee3988b798a72 0x2df605b80bd0cf1 0x2dfe34b80950d91 0x2e060ef87850f19)) (q (w 0xda2400c80103bd 0x12fa3e2c1df0f8a 0xf45c04b838662 0x230443f8422970b) (w 0xcac39a4b87876e 0xc9439a4b898642 0xd1c5844b8b863a 0x190432687350926))))))) (q (q (q (q (q (q (w 0x23044388b8905f2 0x1d92249c3b70846 0xb72320cae9008e 0x11c1b64b0983f6) (w 0x132c2a8841e86db 0x2e261db8b6b0696 0x6c26585510849 0xa8a5c6c34b003a)) (q (w 0x35c0da84cd153a 0x7f416e4a9d9272 0x9fc08e82da971f 0x13242808b5c9723) (w 0x12340bc84a88a03 0x2e4e02387b096bb 0x3cc077803708b1 0x7ec01e8828806f))) (q (q (w 0x740098a9e972b 0x1ac432f86e4953f 0xa7413681ea972f 0xaf40d480e2853b) (w 0x2e6e11a85229733 0x223a5cec0511469 0x1f5420b488f82b6 0x7540e8806e973f)) (q (w 0x2e8e01e81009743 0x50c0854ba5817a 0x2ea60ce8b84974f 0x21aa5d5c4350bcd) (w 0x74c55d486b856a 0x6c42648b310a02 0x2eb62a787fc8993 0x17aa5d7c02111bd)))) (q (q (q (w 0x27da5d8c437086a 0x6d446f49f78a4e 0x2ece45782351602 0x7725d5c4371755) (w 0x5ac58645bd8b7a 0x1ecc0b58b60976b 0x1c0b147b3976a 0x11ba003c1dd03be)) (q (w 0x2d861c684f90632 0x10dc21a8385066d 0x6bc5ad4337885e 0x21cc5b0833696b7) (w 0x194441987bd0fc2 0xb742eb85d90bb6 0xf24235433789a2 0x15cc2d68006976f))) (q (q (w 0x2eee04680fe9773 0x26125dec0510215 0xd5426f4985899e 0x2efe0d981ec89bf) (w 0x1343f64bc190b6 0x2f16217846c9787 0x6cc5e3c05b03d9 0x2f2e2f782fe9793)) (q (w 0x2a725e6c8d900d9 0x3144514a9d8696 0x13c1a38374979f 0xafc09d8acc97a3) (w 0x2f561028aa497a7 0x2f5e29286530771 0x2546328881312a1 0x15aa5e2c38f1789))))) (q (q (q (q (w 0xc542f04bd98136 0xd4c1e68075000a 0x3fc235846d0a8e 0x193c07080df0202) (w 0x17242ca857d0f7a 0x2c421c82910b9e 0x10bc4d540758566 0xf142fe40e1817a)) (q (w 0xf1630383a486a7 0x10c450143cd9286 0x2bae575878c8bc3 0xa425edc38f09f9) (w 0xdd25eec2db04c2 0xa3a541c7391506 0x1d7c2e481dd04ce 0x98413185bc84cf))) (q (q (w 0xab413385d505b2 0x99e04b8bd884c3 0x21ca16cc42f0a8d 0x1e140ef45bd83fe) (w 0x10bc05e895097b3 0x2f8619a8b9e97bf 0x133442d802114ed 0x2f43f58bde97c7)) (q (w 0x7240e884ca97bf 0x134419b84be97cb 0xb742ea8659033a 0xa3a19bc2ad03fa) (w 0x90c26e84bf833a 0xd441e4852d02a6 0x172432885490a8e 0x272c2ea85d7062a)))) (q (q (q (w 0x10bc15682dd1422 0xa3c03f89ec82a7 0x2343a6407f8526 0x1d343c4829086a3) (w 0xb742ea873f0b92 0x64449043c9817a 0x934129827489bb 0x2486023878c8f13)) (q (w 0x2192508c43312a1 0x12340f04865866a 0x674536879497cf 0x10bc45e8ba494db) (w 0x2fae29b873097d3 0x2fb6399842f0e1d 0x26b25f7c76508dd 0xbec24e49ad835e))) (q (q (w 0xa8c0e582d497e3 0x16440614bf3853e 0x1e140f140c38ae2 0x7bc3594bf58206) (w 0x11ac1f4890497ef 0xf9c4b043e991e2 0x218a1f4c3e907c6 0x5c07b490580b6)) (q (w 0x2fe601e87b492c3 0x2fe2275c4eb0995 0xe143394bf983f6 0x22fa565cacb0cce) (w 0x8240f648bf8166 0x1b0a5fec1a317f7 0x9fc3734bff84fe 0x30060af8bf084ff)))))) (q (q (q (q (q (w 0x254601c0470205 0x83c0b281ee980b 0x1cb42708728980f 0x22fe21888be9813) (w 0x302e0fd8041109d 0x132a488c1fd1221 0x1043324c0d8696 0x10bc3354c0f8db2)) (q (w 0x2cc3864c118cee 0x1efc3bd4c138d1a 0x10a42364c1595d2 0xfa605e83e8982f) (w 0x2c3a51bc387146d 0x9f413c4b0f82d2 0x78416f815f1833 0xb740ed82929837))) (q (q (w 0x26e20edc5db0b9e 0xdec4d54c1d82d2 0x1f3e3e785da983f 0x2d260ae8b4916d1) (w 0xfa2128c25102b9 0x2da63878733085e 0x2ec2610c8510e51 0x9945c94c23943a)) (q (w 0x9ac2dd426384c6 0x17545ee45bb8baa 0x2f762cd873f0fae 0x2042b885910181) (w 0x3065f587028103 0x15c637984d10de9 0x19fa2c8c6590981 0x6744954beb8232)))) (q (q (q (w 0xe9621883a49257 0x18b60ce862d125d 0x402612c1c902b9 0x4643604c278162) (w 0x1bb434f8685008e 0x67439446cb8d96 0x1f2c5274c298daa 0x5b459547cb8862)) (q (w 0x4045af86a682db 0x2d7e2e185a103c2 0x1ccc3478a4d0e1d 0x1b2a526c6d50e52) (w 0x6743934c2b949e 0x11c34b47278da6 0x7fc3334c2d8d8e 0xe143e546678dea))) (q (q (w 0x30c608c88e6985f 0x1b04615cc2b0cf9 0x65c26788989867 0x2fa60918be89133) (w 0x30d6602838511c1 0x1cb2617c047185d 0x11945838703186a 0x198c490866a986b)) (q (w 0x1b4c490870c986f 0x30ee05e86d49873 0x248436a4c3d8e1e 0x19d261fc70f0dee) (w 0x310623686f7070e 0x29e2d0858d014d 0x196a621c5350dc1 0x2652622c12b0266))))) (q (q (q (q (w 0x1b52623ca13039a 0x30b46154c4996d2 0x30143544c2b8d2e 0x1a3a616c61d0b42) (w 0x1be2625c7330872 0x40a626c6810872 0x10bc3994c4f807a 0x11c5274c519882)) (q (w 0x1cea527c6910df2 0x1cb260ec0c1183a 0x11b437b8c53870a 0x4cc08f865c98ab) (w 0x1cb4238872898af 0x14ec3924c598cea 0x9b45954c5b8e0a 0x1a06095868084db))) (q (q (w 0x11a262ec1330ce9 0x29342e787bd18a6 0x119441b873b1012 0x317e06382a098a7) (w 0x15c637c85710a91 0x3186080860715dd 0x3bc07a83df0115 0x318e47d848287bf)) (q (w 0x1bdc35485651869 0x9da632c3e1186b 0x8641774c678146 0xe3c33a8c69828a) (w 0x8c40ae82cd0e5a 0x312c1f080c118ce 0x169c2f64c6b8aca 0xbe418782fd18db)))) (q (q (q (w 0xce41d683b507da 0x14ec1b284250846 0x40c05680430182 0x1aa41f080951186) (w 0x187430985a10c02 0x10d42148c6b08de 0x3d217ecc65086e 0xe3c33a803511de)) (q (w 0x20c055443586f6 0x1874056858f01e6 0x1cb421a846f11ee 0x574166856505d6) (w 0x10a435480951896 0xbf4041c28504fa 0x47c35440ab98ca 0x1bda055c0ab05fb))) (q (q (w 0x30b434d4435980a 0x11ac30e85a1086a 0x235c39444358156 0x1884198834508fe) (w 0x1b543968a1d14ee 0x14dc29d8565015a 0x230c08180390086 0x196430e85a1012a)) (q (w 0x10d4055846b0c26 0x312439982fd0d52 0x2b2c5f74043823e 0x7fc59a40ab9546) (w 0x5a4051827885fb 0x10c14383e10e76 0x19aa021c4030a86 0x15843994435807a))))))))) (q (q (q (q (q (q (q (q (w 0x30d2021c0430b1f 0x319a310c3e1023e 0x2b447a48c3846a 0xb8c235829f0c3a) (w 0x100c08f88c30106 0x10c1f080c1046a 0x3072041c5610c42 0xf840218083050e)) (q (w 0x20e2408bb28087 0x25aa310c2bd0355 0x230e21284270a3a 0x24643ce827314c5) (w 0x23d61db84811656 0x10a407f876318a9 0x230c59ac41f015a 0x244c437808d0696))) (q (q (w 0x159438183b711ea 0x2ece0ec811f0086 0x118a59acb35084d 0xff4055814507ae) (w 0x2ac3ac806b08ca 0xff41ec88cf1112 0x1cd41a0801f0032 0x148c0468497166a)) (q (w 0x119413b82750a4a 0x11c37e406b876e 0x112c2d0810301fe 0x127462a83050c3a) (w 0x2e1c249842904e6 0xedc59a8023119e 0x125c51989168dfb 0x23413c88b107f6)))) (q (q (q (w 0x1ae1db806b0dfa 0x1bf617a83d9121d 0x1ac2418b4f122e 0x2ecc38183b700d7) (w 0x222608f80430aca 0x1e7a5d9ca330819 0x9bc43746fd8dfa 0x233a37ec6fd0a46)) (q (w 0x21fa60ec79f07ba 0x5420f81d706c6 0x9bc5c38b6b0046 0xedc60e852302ba) (w 0xa1438182e905c6 0x1c0a444c0431112 0x2dac5984c1d8086 0x2cd2616c1570902))) (q (q (w 0x21bc0468b358696 0xedc03583b7185a 0x22241438565183a 0x7fc3bf406b823e) (w 0x23ba444c03d071e 0x5bc13c808d183e 0xf4c3cf4c1d815a 0x9bc44088ee983f)) (q (w 0x10a460e8c1f0a46 0xd143a2887111ea 0x24fa3a2c3b70aca 0x206a47ac30714aa) (w 0x206e24189170c9a 0x1d161db874511ea 0x23bc60ec8390995 0x206c1a2887116d6))))) (q (q (q (q (w 0xedc3a2815711ea 0x76403585650e06 0x1c02035c043023e 0x1cfc3098ae90aca) (w 0x1b24375842f1242 0x1b2a364c6fb0e0a 0x18742d08c2b0e9a 0x1bae232883718aa)) (q (w 0x1bee61b81ff1871 0x1f4461989d90d95 0x315430e86130b42 0x1b2e23288370dd6) (w 0x184c380cc510e1d 0x51455181010e7e 0x1c1607b80f9015a 0x1b5439980e10e1d))) (q (q (w 0x166c3eb8a4c8e8b 0x23d61b586669037 0x23a610c814511d1 0x1d9655187650e01) (w 0xb2e16682cb02b9 0x1bdc5c981f305de 0x2340af8765028a 0x7824ecc27704ea)) (q (w 0x23a45518acb11ea 0x1d6c2e1880d05f6 0x3154179861d0c26 0x1c14214845906ba) (w 0x2cac166815f0062 0x8c428e815d0116 0x1b241d9846513b2 0x15941d686cb0086)))) (q (q (q (w 0x291a474c11f00d6 0x1d9424e8035064e 0x23d613d808d07e6 0x103438282f308b1) (w 0x9c424b83f90062 0x22c2328abd11ea 0x9b2018c3b3050a 0xb8c0ae80310a3a)) (q (w 0x23a414282eb05d2 0x1ac36483ad0d96 0xc62b2811f0086 0x9dc04689d90dd5) (w 0x1e741398b2a8e0b 0x31a2474c9190902 0x125c1fd48f5859a 0x23d43b249d984f2))) (q (q (w 0x2eca60fc5650dd6 0xfec1fb89d9060a 0x8c40ae8c1f011a 0x1c162b284650e0a) (w 0x23454f80710ec9 0x4427683a707ee 0x1e7c17a82f707b2 0x119455e85230902)) (q (w 0x1b1c3be86ec8f3f 0x2b2c38089070c3a 0xe9c54f80711546 0x236420682f709da) (w 0x23a41fd83f7060a 0xba4171879f04de 0xc4382828505d6 0x10c03586c908ca)))))) (q (q (q (q (q (w 0x30fa018c565023e 0x1c6380861d0b42 0x47c365815d11ea 0x23460f43a78aca) (w 0xe9c1d6886f02ba 0x1b240ec89130462 0xc408f804300d6 0x1c608f8070874f)) (q (w 0x11641ae8ba103ad 0xdc07c80210036 0x5740458071006a 0x11941d683b30d96) (w 0x47c021806b0d92 0xba417582850aca 0xe9c37e83a705c6 0x10c03586c90062))) (q (q (w 0xfcc24f4031823e 0xdec52340358a3a 0xff41f8846f093a 0x1c345ef86d2806f) (w 0xbec1b583850e5e 0x184c01a803707ea 0x1cfc15287d70bee 0x40c177859b0b3a)) (q (w 0x8740168047028a 0x15943b286f70dd6 0x5a413c808d123e 0x20e43d14037850e) (w 0x514016807300d2 0x78c2b281970dd6 0x2c040af81870906 0x8740ab8159123e)))) (q (q (q (w 0x40c2ce85bf0eca 0x1f6a038c6f7008e 0x2b414886d7085e 0xecc1ed890e874f) (w 0xe9c078808b05ea 0x51401682ef054a 0x159462a86eb0852 0x1f5c30980710456)) (q (w 0x11c081859b0e7e 0x2343b286f7043a 0x1c601b828702b2 0x16840f086fb0ccd) (w 0x2a8c380861d0b86 0x1e843ac8b24874f 0xe9c0a2802d00e6 0xeb41d985650d96))) (q (q (w 0x21bc0af81870306 0xa1c232807104f2 0x47c3648031006e 0x19d2018c06b0086) (w 0x1ccc39687291112 0x30c434740378daa 0x1ce40d80718daa 0x1b4438580e10e55)) (q (w 0x11b401e8c10874f 0x1cfc2df861303c6 0x1d3421a43f18b3a 0x1b540ce83f10206) (w 0xdec193875d074e 0x9d4183815f1032 0x20621d3c1d91226 0xfc6183849d064e))))) (q (q (q (q (w 0x216c3ac851d07e9 0xd2440c83791076 0x1cb45e28674886b 0x184c333c7330e1e) (w 0xe408186c98e7e 0xeac375c9f10d97 0xc040ae81ad09d6 0x8c401b8349086a)) (q (w 0x23408f8465074e 0x10c03580310e06 0xf6449f43a78aca 0xe6c17c83b30a46) (w 0x13c43a837706ae 0x2bc449f46fb860e 0x1bec1398035093a 0xb9c0344035860e))) (q (q (w 0x13b4008821903ae 0x9400c839b02ba 0xde41bb834906ae 0x293200cc04f0aca) (w 0x18740d6849d8afe 0xdec1b7846d004e 0xbc41b80d900da 0x23640ae821911ea)) (q (w 0x244c118804f0032 0x7642b283a7006a 0xc4381811f08ca 0xfe201ac04300d6) (w 0xc1c28e83a793f6 0x15940b786fb91d6 0x1c0c01a827704f2 0xd6018804303b2)))) (q (q (q (w 0x4446d832d07f1 0x23408f86ea865b 0xe441b87b68dd7 0x22c22c873901f2) (w 0x1bac1bd883b0756 0x6b427584cb03aa 0x11941f884830692 0x1a21f8c08d023e)) (q (w 0x64027802f11b2 0x9c455e8b6d07e2 0xbac2b2828504de 0x227a00cc2e305d2) (w 0x1b52138cafb0902 0x18742d083f18d82 0x3e401c883708d6 0x21fc1ed89f107fa))) (q (q (w 0x75417c83ab07ee 0x133426583010a3a 0xd240d6843509d6 0x47c0ae827108ca) (w 0xbac2b28285006e 0x10c381801905c6 0x7640358031006a 0x13c017806884e3)) (q (w 0x64138815d065a 0xa1438182eb05d2 0xc40358043006a 0x19ac05e86628033) (w 0xd608180ff007a 0xde441d83f31219 0x1b2c138c34913e2 0x15940ac811f08ca))))))) (q (q (q (q (q (q (w 0x12340ee432d811a 0x20b42e1883309fe 0x26ac30e86171826 0x3e40cb883708da) (w 0x20e404583610996 0x2a0c1bd883b0756 0x1b2c1a4846513e2 0x6540f982ed05ca)) (q (w 0xc04183800f095e 0x11941968273086a 0x564018806b023e 0x2342b2828702ae) (w 0x3e02187030032 0x11b430e85a100e1 0x1d12038c465106e 0x13c4f8819586f6))) (q (q (w 0x1ac08f808d001e 0x14741fb400f8062 0x20ec41c840d127a 0xfdc4c184f4865b) (w 0x279400e851d0996 0x10d4180832d13e2 0xa5436a432d8692 0x170c2bf81e301fa)) (q (w 0xff4038846f0c3a 0x65c42083f7028a 0x20e417c84cb0766 0x27c43a9873906f6) (w 0x60c1a4832d009e 0x9e4115815f030e 0x47c232800f04ee 0xa1c0ab803100d6)))) (q (q (q (w 0x10c38185650032 0x5645a0891e801f 0xb40ca806e80e3 0x8740278073028a) (w 0x1ac08f808d006e 0x6400785650062 0xbe41ca8a8680d7 0x120c01b879d009e)) (q (w 0x1c403586fb152a 0x642b28703001e 0x2b2a007c0430062 0x20dc4d5806904e2) (w 0x2b406b80150036 0x5640c382e7057e 0x244c5a387fd11f6 0x9dc04687030106))) (q (q (w 0x15943108b231372 0x57200cc23508ca 0xc611a882f1732 0x20bc01882871685) (w 0x3c11a80190063 0x3e021811f03b2 0x19d200cc04f10e9 0x1ae0818037807a)) (q (w 0x1aa039c0cd0841 0x1a3a035c61d0b42 0x3f636a873300ea 0x11ac23783851899) (w 0x9c6023880e832b 0x1caa14ac307074d 0x312a196c6d7033a 0x11b41a5842915c6))))) (q (q (q (q (w 0x19d4035838f0cce 0x1c3a035c11f0e5a 0x10a42178c4b15ca 0xd2400c43618e66) (w 0x1cb41b086410dee 0xdda00cc11f00d6 0x1bdc18389dd064e 0x30845fa8039008e)) (q (w 0xd1c3f1406b83b2 0x27ec3ad8327136a 0x1aa1cac30713ba 0x642438b2b02be) (w 0x1c8a00cc08d023e 0xe9e398806b8a6a 0x1c0c2b2800f0032 0xc3c17f40198086))) (q (q (w 0x109434785ef0896 0x1c3c05680b1143a 0x2484080836b0122 0x184c2d0880d0206) (w 0x9c423783310c3a 0x108608f8047070a 0x22dc38780bd15a9 0xeb41fc83cf0eb2)) (q (w 0x108437b88eb060e 0x10d6244811f08ca 0x40462a80911845 0x20342d086130206) (w 0x11c1c2836b0bf6 0xfe417d83070dee 0x1cb421a83fd080e 0x6408f86d50e66)))) (q (q (q (w 0x10d602185650e06 0x1b5439684210ded 0x10862b284890086 0xe1417d87c703c5) (w 0x1bdc1fc8c21008e 0xa5421083fd0e5a 0x10d42438b2b02be 0x1c0c2b2800f03b2)) (q (w 0xe9a00cc0190086 0x2c3a00cc019001e 0xa1c1d3842182b2 0x2fba00cc00f0032) (w 0x20ba21ac047070a 0x6a415044af845e 0x3fc41b88bc89d7 0x23d44d980ad01ae))) (q (q (w 0x12bc046846502ba 0x57415e87fc8bdf 0x121c2578b2b04e6 0x17be04680ab0bde) (w 0x17bc171826f0ff9 0x17be4d9815c84df 0x13344638a5b13b1 0x6d42f780d70046)) (q (w 0x188613b8279045e 0x2b40cb88a916c9 0x18742e18b5f03c6 0x57c5518acb08de) (w 0x24c427646c184f2 0xbc45481d701ae 0x57415e82190352 0x9dc11786210d82)))))) (q (q (q (q (q (w 0x2b4275402f88ca 0x11bc30e85a10202 0x1bdc023872d070a 0xbc14282e302ba) (w 0x642b2870304de 0xbe08f8043001e 0xd2443a801b0bdd 0x1c0c1ca8487095e)) (q (w 0x3c021802f03af 0x3c1d385650032 0x1bdc2d08c02805f 0x65639681950c3a) (w 0xbba137c5350e3d 0x8740ca82bf028a 0x30743f140ab8156 0x29d42438349036a))) (q (q (w 0x2d9404680ab032b 0xe9c143815702d2 0xbc2b280430e06 0xbe007811f0032) (w 0x2ae3098387159d 0x1f6c2fb89a50849 0x10bc625859d0e1e 0xa2c32081030852)) (q (w 0xaf61c280470e66 0x315421c842f0185 0x20342d086130202 0xfe417d836b0bf6) (w 0xaf4046808f0122 0x1cb437b8047070a 0x47c2328733160e 0xbc1fe80190516)))) (q (q (q (w 0xc1c1fc40c38aca 0x3c0eb80c2895f 0xe9c2b280430032 0x65437b4043801e) (w 0x2c1c396808d057a 0x55c232816916ca 0x14d439240c3850e 0x75e0da84cc832b)) (q (w 0x10c2b280c3074d 0x47c0078019005e 0x1c3c617868e801f 0xfea00cc6f70e5a) (w 0x173a017c3f70c1e 0x158400740439642 0x13fc245836a801f 0x9b61368abc8187))) (q (q (w 0x2b9a007c00f0d51 0xbba0d5c1ab0906 0xb340ae42bd85a6 0x20345b881e0859b) (w 0x2a9431f86370b86 0x2f940ae42d383fe 0x244c165823105de 0x89c0e4850089d7)) (q (w 0x3f2113c2cb05de 0xaf2165c68f0232 0x8760ac8157043a 0xaf6473874d0d09) (w 0xc611a80830061 0x17be0b4818d0935 0x1cb2307c7a703bd 0x10a310c67517b6))))) (q (q (q (q (w 0x119441b8a4d160e 0x1c7429d86fe8087 0xd1c02c83748d83 0x28044398a8a8d97) (w 0xe3c34646eb833a 0x3142cf46fd8cb6 0x1a2429d86828b3f 0x14ec23886688d07)) (q (w 0x10e415986c1155a 0x17ca238c7690dfa 0x2ab4341866989a2 0x1b4a238c4710d82) (w 0x11c433186d105fa 0x31142328b0718b6 0x11c61598c5885fb 0x1a2c34681ff0dd5))) (q (q (w 0x14542f0468b8cb6 0x1bf434545158e1e 0x185c41984710d17 0x1b54625846b0c3a) (w 0x2cc2346c733188a 0x1594113815710ba 0x31408442278276 0xbdc1b1894c8dd7)) (q (w 0x13ac265815709ea 0x4c2b282270902 0x314085801d003e 0x20cc2de42278276) (w 0x185c33a872d0e52 0x3174275c46f0e66 0x42c02c8acb044e 0x1bac04f8b07018a)))) (q (q (q (w 0x159423281d90276 0x26145004227801e 0x7fc15985f30c3a 0x1a3c396846b071e) (w 0x16f636a8c4b0cea 0x1e6c0ae8023188d 0x9e4118816910b6 0x17ce240809f04ee)) (q (w 0x17cc58385bd0e65 0x3114007856508ca 0x1644f845bd844e 0x21bc017883b0e0b) (w 0x21640ee4745813e 0x19aa3acc1ff13c2 0x1d64331865b1406 0x187430985c30fa2))) (q (q (w 0xedc28e883708d6 0x9e40af8745075a 0x1cec396809f04ee 0x89c622800f08ca) (w 0x14523adc5650b7a 0x9dc45883ad0456 0x1b54583809f0e8a 0x1d6c1fe87330d1e)) (q (w 0x3c2b284650b7a 0x1b2c5654515844e 0x3c02184eb06f6 0x2e1a2dec565188a) (w 0xa4425f870b015a 0x1b5434582b30c76 0x1a2e2bf82770456 0x19dc19686390e5d)))))))) (q (q (q (q (q (q (q (w 0x185c2e188330d16 0x57c565846f0c3a 0x27c13b82790df6 0x89c622800f0b7a) (w 0x18ea2dec5650a2a 0x1bec38787010ece 0x27c13b88b10456 0x1ccc34786d5160e)) (q (w 0x3c23285bd07fa 0x16f61138c450aca 0x1c3c31cc9c90c75 0x1ccc41b86d50d1e) (w 0x245c11583ad076e 0x120c04f879d04ee 0x89c28a85bd05fa 0x89e2b2800f08ca))) (q (q (w 0x4ec060809f0dd5 0x1e6a17ec227001e 0x78426780390c22 0x19d43ac81ff13c2) (w 0x9e430e815f0b86 0x304625809f08d6 0x14562b2800f0e5a 0xc1c49e8acb1385)) (q (w 0x27c13c83f9092e 0x1ccc34786d5160e 0x1594232851507fa 0xbf4622800f044e) (w 0x19d402088108a2b 0xbec56586f718aa 0x10e404f83f9052a 0xff4399868f160e)))) (q (q (q (w 0x311428a84870d1a 0x1594007846505fa 0x89e11383a7044e 0x187214ac13f179d) (w 0x23bc1bd8469093a 0x314c34080530216 0x119441b8b070086 0x9cc0698bd68087)) (q (w 0x2cac025810d0216 0x29e217ec4810be6 0xd7c5d044398096 0x8402184ef09da) (w 0x10e4086810b013e 0xa5410e82fd0096 0x1594113800f027e 0x9e404f873a8087))) (q (q (w 0xa5410e804302de 0x3c113813f03b2 0x12c04f810c8087 0x4fc02180c102df) (w 0xf7a021c227001e 0x3140858013059a 0x87609d8287050a 0x3a113c48104d9)) (q (w 0x1d8210ec043043a 0x34c5c3426d80b2 0xb361758042852b 0x1bf43998c4b08e1) (w 0x2c1c11386d509d6 0x874622828708ca 0x43210ec5650086 0x89e04f81090036))))) (q (q (q (q (w 0x876166800f043a 0xb3410e82270e75 0xca4008421d801e 0x864037c06900de) (w 0x12c08580151646 0x87409f8043050e 0x25943874043801e 0x3c11380c08433)) (q (w 0x1bda021c2cd0086 0xcba10ec6750082 0x7645cb42cd8326 0x8261048bc285fb) (w 0x249a194c139179d 0x4845fc432f845e 0x12760908b9488e3 0x2d0a03ac11900e9))) (q (q (w 0x46c05344eb82b2 0x13b6240851e814f 0xf2a277c119117d 0x4643e543cb825e) (w 0x145606881088233 0x275406888fb00e1 0x76406082350062 0x2c8a018c043001e)) (q (w 0x10c01880c11732 0x7417382a08063 0x41c58940718f36 0xc4021800f00e2) (w 0xc404f80430a2a 0x10c432d400f801e 0x7340ae40318cd6 0x1c605b8a308087)))) (q (q (q (w 0x1c52007c561001d 0x3c38c410789a2 0x10f41d1400f8ace 0xe8e1c4877e839b) (w 0x145634480b70e11 0x1aa22dec16b1655 0x2ed435942cb8596 0x184602d8b328be7)) (q (w 0x19ba31dc42f08d5 0x25c2340c71f03fe 0x128c3ef468b85f6 0x5843ef44a3894a) (w 0x3f607e871882c3 0x18f453287bd0ccd 0x81c106887302ba 0x19d41c7873303e6))) (q (q (w 0x254c501463d8e5a 0x199e2e487d10522 0xedc496888b121d 0x29d40c483948d1b) (w 0x7fc1d1439593ba 0x1bee1db841e8747 0x1bf615980b10521 0x25da384c99b05f1)) (q (w 0x193448b470b87fa 0x58a397c3b7119e 0x168c2e285af0002 0x78c0df824102e6) (w 0x6743ca892b0526 0x166c2ce87d70b7e 0x1a4c3524001817a 0x2ba43e98aee82e7)))))) (q (q (q (q (q (w 0x24820dfc0b70862 0x1aca000c0470002 0x68c0ae400f801e 0x59459f87fc8483) (w 0x2c8a2d1c2351372 0x15842d182e30356 0x2aca0d5c00f074e 0x5ac13a8bb5045e)) (q (w 0x2c8c0d1829c8b47 0x6ac2d182e905c6 0x4cc31e41a3801e 0x120c39d87290cea) (w 0x159400782130ac2 0x8c40ae41ab874e 0x2b2a14ec20d040e 0x27c2171c37b13e2))) (q (q (w 0x2cd22d1c349183a 0x1aa4070870f076e 0x315c2d186d50e66 0x2340f381e505c6) (w 0x89c14e827704ea 0x84c1d381ab0e76 0x15942b082ed040e 0x7b20d5c1a3001e)) (q (w 0x16c1ba81e5804a 0x1e32103c37b1596 0x1aa43878bc50ec6 0x2adc01c8057170e) (w 0x19d40ae81a503da 0x1cec399872d0daa 0x8c4586816504e6 0x44400781a30aca)))) (q (q (q (w 0x15841d381ab05de 0x120c1a58870853b 0x3843878a63019a 0x81c39986d50d52) (w 0x23439d809f0292 0x159c2b2829d04ee 0xbbc088800f0346 0x3862b083a70356)) (q (w 0x526118820902b9 0x4fc586816518ce 0x6ac17783a701c2 0xaf43544207801e) (w 0x315430e85a10daa 0x1c4429283f306f2 0x6cc5b580250906 0x234103804d03da))) (q (q (w 0x2c340b2814904ee 0xe9c0708145027e 0x15840d582ef0222 0x3860d1800f0aca) (w 0x2b620a2c1651619 0x5265b581ed156e 0x187430a857f17bd 0x1b5433a86a9178a)) (q (w 0x52438787330e5a 0x68c2b28561074e 0x89c00782e5054a 0x315c07082e70e76) (w 0x384173873b044e 0x81e0268bbe8357 0x1340f6801700dd 0xb941738b0d02ca))))) (q (q (q (q (w 0x1c640d5800f01c2 0x3bc16540e18ace 0x225c4a480130036 0xbb411581a30ac2) (w 0x8c4243824f05ca 0x1ecc13a8bb51566 0x3842b2800f02d6 0x1aa2070c5670e32)) (q (w 0x21f40d2870f15d6 0x57417582e90292 0x4cc3648287050a 0x158439d81490cea) (w 0xe9c10482e90aca 0x68c00786d502ba 0x2ed40708287050a 0x1c6407082e9001e))) (q (q (w 0x4d434c400f8ace 0x4cc33240e1823e 0x68e1978b0081df 0x6ae11a88fb0906) (w 0x132c1ba81d11071 0x6cc1a4805b03da 0x93e06689e28413 0x22bc5eb85570849)) (q (w 0xa7c1518483004a 0xb1c5a4427591f6 0x7a44dc42858542 0xb1c00d815d02ca) (w 0x6bc07182a30586 0x8d413a41e9846a 0xa140d48b4884eb 0xc043f282f88353)))) (q (q (q (w 0xa7c0cb8a92850b 0x30643bd42878546 0x32c33c429d82be 0x146416e42cb81a2) (w 0xba602789f085c7 0xbae08888a301dd 0x1cea177cbeb0d31 0x155e02b85198f36)) (q (w 0xe9a2d1c43115d1 0x6bc31ec2a3046a 0xebc1e0802e8d27 0x1403e85770bfe) (w 0xeb42d0874d0f1a 0x119423588f10c3a 0x161c2b9402f817a 0x80415380050092))) (q (q (w 0x1e3457482050406 0x184c16f82db0e9a 0x18343e885dd0b42 0x2ada024c0bd082a) (w 0x49433c43c183e6 0x108a177c2ef025e 0x6ac1d34587889a 0xdcc21889008d93)) (q (w 0x21c4347870f0032 0xfcc16e85db0f7a 0xe401282a50592 0xa8c14f86a9118a) (w 0x8d404f8483050e 0x1cec1d3876d11f6 0x1cb435981fd0d92 0xe3c17486748033))))))) (q (q (q (q (q (q (w 0x2ba423686f706f6 0x176c39487bd06c2 0x7f439989c7066e 0x1b26610829286c3) (w 0x19d437b85c905d2 0xdec1c783850baa 0x10c405b87c305ba 0x1b5435981fd0556)) (q (w 0x122c24687c88e23 0x1641c786f705a6 0xca43cd86750072 0x122e00786e703fa) (w 0x105c2478a850c19 0xe6c1b983310c5a 0x3dc21484550602 0x19d401c802d0116))) (q (q (w 0x14bc2988ba91702 0x1c8c24187291842 0x1b9c39686b303fa 0x1b5405e83a70e76) (w 0x132c26786208737 0x2e142ce81971066 0x14ba247c675174a 0x115417c855b0986)) (q (w 0x13c3a980270e72 0xd2428b848f005a 0xe9c0fe839b096a 0x1c44347848b0d52) (w 0x1b9c36a83610e76 0x1cb439186b3001e 0x20cc2fb80c286c3 0xe1449080470b3a)))) (q (q (q (w 0x234115889e8187 0x1cfc2e4874f0522 0xd8415282dd0baa 0x1aa405e80c30dee) (w 0x1b5439d81fd0916 0x1c4434787230d66 0x3c37380190e1e 0x11c3e240c38e5a)) (q (w 0x1bdc61086a9070a 0xcc41a3834b013e 0xe9c0618871170e 0x1cb435981fd0e76) (w 0x6600786e70032 0x1f42fe40c38d26 0x1cfc024874f0786 0x175413e838b071a))) (q (q (w 0xb7451383c90f86 0x10c436a82ab0d52 0x52c03740498e1e 0x7b433a8165002e) (w 0x1240f98205161a 0x76437384650d1e 0x18742d0874e8093 0x1b54017846b011a)) (q (w 0x240a017c6a90e1e 0x105417c87d1067a 0xfe41d683b30602 0x2a6c4d5407d87ee) (w 0xff403e808d1192 0x1b5435480bd005e 0xa9c251402f8e1e 0x20cc16e84ff0552))))) (q (q (q (q (w 0x187430b85dd00fb 0xcf44fa436188de 0xddc1ba89f10602 0x59456282788717) (w 0x6cc241853102ba 0xbe40198027034a 0xfdc1fc83b306de 0xe6e02d838b0f42)) (q (w 0x28a425282a90af1 0x17542f584ff05ba 0x167439f84071066 0xff41cd808d0e9e) (w 0x1c8c00786e706c2 0xe2c1bd879b0daa 0x14c40ae438b80b6 0x2f240b281a50906))) (q (q (w 0xe2c0f98b0d03da 0x10bc216842b0e66 0x16c3cd8049005e 0x6400786e70e5a) (w 0x14ec1d3873b0186 0x12638787230a6a 0x2343e8899110dd 0xe1457489ab0c26)) (q (w 0x9c0d987288717 0xeb420c8331066a 0x19d43e8886f005a 0x23dc30d8613011a) (w 0x16721cdc6f708de 0x1f639f85d500fa 0x1f42038a2916b1 0xe14391873f0baa)))) (q (q (q (w 0x23c2bb44558dee 0xc2c18785eb0917 0x1e34046804507f2 0xe6c1fe84550e9e) (w 0x10b41c2800f0dce 0xe2c218868f0856 0x1aa402486f7017a 0x1b5439d80191616)) (q (w 0x116387872d0186 0x1e3433a820500f9 0x10ac0228039009a 0xe1405e838b085a) (w 0x1cb438780490dee 0x1b5400786e70e46 0x1cec58586a90186 0x113434740458032))) (q (q (w 0x22d44d585330162 0x120c1c28a65169e 0xd1c1a584290dee 0x2e1c4388423011a) (w 0x2c2c3548045076e 0x64396873b074e 0x6aa00cc0c30daa 0x17745c7404584ea)) (q (w 0x10540f4860d0d66 0x231446f83ad1602 0x38c1528235115e 0x132c2a985688093) (w 0x9d61c586f68187 0x38c02480c30905 0x1a3c3878431074e 0x1b9c23280cb01ae)))))) (q (q (q (q (q (w 0x8c056872d001e 0x1f0a024c0190042 0x220c1bd81ed03e6 0x1a3c38881bf0dee) (w 0x8c00786e7018a 0x30e36a80210036 0x1aa413a83e1005d 0x6c39480c304eb)) (q (w 0x1cec3878535074e 0x2b4024800f0dce 0x30e391872d0032 0x152c16e86670ba9) (w 0x7b4265856903e6 0x31434782ab0e22 0x3c373872d08ca 0x8400d8023015a))) (q (q (w 0x14d406182750daa 0x6c0568723074e 0x1b9c00c80490e76 0x30e387872d001e) (w 0x77415482a702c1 0x1f42df81db071a 0x5860fe859d0afa 0x16fc2ea829d03b9)) (q (w 0x8ac49585cd0b92 0x1d3c04681fd113e 0x30840fe8b8102c2 0x1b5405687230d66) (w 0x314354842d0856 0x30c39484310d1e 0x1b9c00c80490e1e 0x146a0b0c72d001e)))) (q (q (q (w 0x1d3c1fe808d111e 0xb3c2ad807d06c2 0x5740f985d306f6 0x1b9c48281ed11de) (w 0x1b54010801b001e 0x18d45684275818a 0xfe41d682fb0832 0x1d3c1fe808d07ee)) (q (w 0xe1436a807d06c2 0x23da14ec70f066a 0x1aa436a874f08aa 0xa72167c6f7070a) (w 0x58413a86f70782 0x1c8c24187290a62 0x12439d8021015a 0x10a4396800f0dce))) (q (q (w 0x1a3c062842d0856 0x1ccc1d380190862 0x58638780c3085e 0xecc3a783fd0e41) (w 0xdec17c807d06c2 0x132c477873909ce 0x1b54010801b0046 0xe1403e892084eb)) (q (w 0x1b540fe82750dee 0x2d4a03ec6a90e1e 0xe141b08407011e 0x7cc13a86f7059e) (w 0x58403e86b303da 0x1ccc06286a9074e 0x10c4216842f0d1e 0x1c8c38780c30856))))) (q (q (q (q (w 0x1b54010801b015a 0x1b9c00c80490e76 0x233a024c72d001e 0xedc5a7872f0a9a) (w 0x15a203ec483074e 0x1f426684851712 0x8c010873b0092 0x6600c800f08ca)) (q (w 0x1a3c33a83290d51 0x1260978137024a 0x6600786e70032 0xef417a83cf1649) (w 0x27c02c876d10de 0x1d4203ec79b1616 0x13451a40c3804a 0x120c2ae81a282c3))) (q (q (w 0x68e11a82a30362 0x132a13ac55d0031 0xd245e48a170a06 0x8440a2429d8366) (w 0x6cc2808bc0859f 0x8440b281ea86c3 0xe6e02387948717 0xef656b80251531)) (q (w 0xdc21e0c0eb029d 0x6c3bc44558726 0x4d4175448f8046 0x128e06582ee85d7) (w 0x132a252c3a105d1 0x120c48b44c389c2 0x108c213844d0696 0x140e326845889c3)))) (q (q (w 0x1cca022c07d0089 0x1b540a9807d8aba 0x7ec1d3850d008a 0xbac00c84f70cea) (w 0x3c37386b30e1e 0x1140258518808b 0x743cd40458aae 0x6aa175c3bd15ae)) (w 0x27c5c343bd8aba 0x11602283a70e76 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,26910801926),(3,747804643539490373091471999016),(7,1581239),(12,131956831871073),(20,47193029763942231168648881861938020368),(23,22198987190866961007458322319581585320379547131936),(24,8043483056850581823504),(26,708167595791243854139286085654),(27,79167991570447),(33,130304208887976),(34,1035928530280726625),(36,6510092321),(53,1884275),(55,6494010606653822582924),(56,29319808829438023770046493),(57,990912328639266973),(58,4612122900030191558685),(62,1974396),(63,6368958884011645846577117779017768),(64,3062420741508726743046),(65,9298253517067184988343),(66,85837127803408787548905491),(83,130869503854043089011351566),(84,874013476387037888069861900317),(85,13023838208638473871374),(87,1841989291971141638),(90,129207784546474),(96,1982678),(97,13960339627),(112,105563720261665),(113,1094478076094898346),(119,864770299802419233),(126,76170591614821955839197215),(131,8634085101539662078048),(140,3579078221848289452046),(162,100617126535337),(164,1094495120404119727),(169,20771499906162015413201339468149547040),(170,222104838832168),(176,132502896590993),(182,8855477611151536537768),(183,968374535937319057),(184,1035927981598785678),(185,747786512751789650465547075598),(202,138553901154419),(205,32340684347767820887670790),(207,3910943956098768789544),(209,73451135908162981282046106),(212,1139513522344231066),(213,9298253514315453096090),(221,2250736987815373062150),(223,279806791223248854758038175773),(224,386576056749472643801173466243810168381466),(230,1085491220087267537),(235,129207784521915),(237,1059696320886729280101571313679),(242,111612242813070),(244,1139544308938367151),(259,129204428857489),(260,1135039063264977071),(268,940939013525822806082506416157),(270,113259361722383),(275,118209782218911),(284,8929066404873313271962),(288,842272098110234792),(291,871610736541905742518072639502),(292,114859759342597481028821024),(295,120410080870557),(296,134702188298408),(300,66498742218954119836770444),(304,37781330205429361757511722),(305,23878388113937700028153887),(307,213858702843927),(310,1040449725315408022),(311,131956831314032),(312,279803768576604378913216659487),(314,139103657451617),(319,12885368887),(322,76472638732920062094139546),(323,463043377573595008880301309966),(330,1094495120403980438),(334,132506923425967),(350,86446239585456102966550550),(357,102814739316764),(358,1908873),(359,132503433502889),(361,279805884750195533073965260814),(363,8855202846491604951089),(364,14020088509750865256508),(368,309519165923762277076787503121),(369,19647258394225192691089440),(372,129206576603281),(373,73148092607368896418406554),(375,864778000343506977),(376,220457719136328),(382,1080969473349263407),(403,131957033410728),(404,10671595665),(406,9298212957725321977899),(407,8966135536155247419546),(411,309519165923789298674753200160),(413,1058460275534569670),(415,1085496717980950733),(423,1630361895557636173),(424,10552217703737335218207),(425,34457559072838164867620882),(432,138554237534383),(438,12322780866295170981919),(453,1085468127255675049),(457,132505379938511),(458,8929305122594753274063),(461,91277847339953085911261215),(465,309519165923708230582120095758),(466,104576031436796394391986205),(467,1982694),(468,1080981022584717456),(477,133055739773139),(478,8966203113789426426010),(480,8265136746105329164432),(482,86744375574962615928217629),(484,3732416480631746550397719739105311),(485,4612122915974116999197),(486,2170445636063934371261629612638225),(489,1103511116020621519),(495,6936786507619185672332),(498,16242229430),(500,29319845736439718850330655),(504,86446239720617418101612558),(517,1013431426891849943),(526,133055739748507),(528,8929264565456276480169),(538,279803768576604364068803043350),(540,120407261962385),(541,37480131907821365445066780),(546,139103053766856),(548,1139531116342493384),(549,121510733349021),(554,1085484072322023622),(558,1135030266232520860),(559,12987016787981636993041),(568,2398346971400487747601),(581,224852208443398),(583,126458200187035),(585,1094502817254269082),(590,2398328957001978265617),(593,7084391984306607366177),(594,132506923425937),(598,1085494518957400233),(599,1040450275608486038),(600,1080992019110232231),(604,114852565031343941682167851),(606,13355929156955920621615),(607,11585037196439035723823),(609,1139543212648120490),(612,9298240006267967332527),(622,1040455771153162409),(623,37480722275694266527842348),(624,73450730030267509477974170),(629,76171292807286590339997865),(630,1099011915513651410),(631,3579078226246335963158),(633,1135037413930541228),(640,1135036313881682090),(641,76171292771278136769462476),(647,4612203982417885093917),(650,8486484144393913065499),(651,1139545412208287850),(662,4317051569790144544820),(663,1139544311555875029),(664,1139544311555612853),(672,1837531326975754294),(693,26105495558),(694,32644945066125572801159182),(695,26373931014),(696,940910601039015841510602686524),(697,213308745809960),(698,27179237382),(699,27447672838),(700,224853617901608),(701,309519165923712737481087778833),(702,3514655),(703,3547451),(704,37782916774058281973399612),(706,3350797),(707,1139531116342124698),(708,3481873),(709,3514641),(710,3547409),(711,1581180),(712,1860045476553375786),(713,3416349),(714,3514653),(715,3547421),(716,3023135),(719,113810192195741),(720,3547423),(721,106389641527147222668673053),(722,34156139261164601313984526),(723,216059672625224),(724,1801502529956790326),(725,6936818046562217615533),(726,3186983),(729,3350823),(730,3186987),(731,1589839395187032124),(733,11843057419692470886414),(734,8855477611151603654824),(735,3481903),(737,3547439),(738,34456378341592113233592338),(740,3383611),(741,9298167940976341516444),(744,1711498158918041660),(750,3547457),(751,3187043),(752,12765583798204147130397),(753,1819516928466272310),(754,218258695880776),(755,222656742391880),(756,1013430327111753930),(757,224306009833544),(759,1040455771018895529),(760,1013431426891784399),(761,127005875372078),(763,3481935),(764,2974031),(766,34457559077345613054541842),(768,3383639),(770,2842945),(771,2842911),(773,3514715),(775,14508844018487257410519054),(776,1058472370632253615),(780,34155991763778153507848224),(783,14228545685),(788,2974017),(789,1080959577744744497),(792,111526358554691710335696904),(793,120960977617099),(796,37782326473739374294351901),(797,12987070831177367224352),(798,1035930730914726042),(800,279803768724178316658479456278),(801,102266997989527),(802,11806208973589243494429),(803,109411771653769707727052827),(804,34156139261156903793066016),(805,1139544311085990042),(806,133605831188693),(808,3416445),(809,133605831123122),(812,3383659),(815,864786795631353905),(820,309519165923789306921090285597),(829,6715317457702084681759),(832,8855473062466562695215),(833,126458199769116),(837,118761684787223),(838,601709891971112877298493800648),(846,117658348314654),(855,12322934001327489499206),(856,1080943079768596527),(859,15436791990),(861,15436529779),(864,128658297241706),(868,94909310753740078514135066),(869,120410483581087),(885,87971601817750),(893,1094495670428688586),(894,11585118260681968443421),(896,106394770266998495117058080),(898,129206576603295),(900,8523368657785053659340),(901,118207567044691),(915,8855491099955487432747),(922,1094495120471548102),(923,14832836817),(924,113813011112078),(925,1884374),(926,1884342),(927,3383583),(928,2629919),(929,1445673074652561430),(931,69521536631065378811396296),(932,1292568831210160160),(933,100615380738099),(934,10551947470165694996502),(935,86446239720618521975595030),(938,932357836364963985),(939,1292568830941724704),(942,1094503917638443206),(943,3383599),(944,1040449725315334286),(949,13893165238),(950,8966153550553756844182),(951,977397681265098894),(952,116562125742280),(953,94018982895770),(954,114363102486726),(955,116562259992721),(956,1035945575932575886),(957,11806425149669892284448),(960,8855419025868775497821),(961,7084373982004269875350),(962,2482463),(963,8855139778499468304443),(964,103916131229862),(965,126456320155706),(966,10551947470165694996494),(967,86441775180659589822799886),(968,1491031),(969,1753270),(970,11142315338119512449038),(971,1008911880251637793),(972,1013406134097330321),(973,968374535870169230),(976,118211527385238),(978,129758144102575),(980,1288082823433150478),(981,24181431311140196295327758),(982,1445688469694529562),(983,1445681871819423758),(984,14508844000472858901004302),(985,1080990919330029743),(986,19647258394216945615552526),(988,8560329705972183711912),(989,932341340871843994),(990,3514721),(991,2892097),(992,1445708812874547232),(994,24181431311148993462222862),(998,3121473),(999,1445770385861345312),(1000,3383643),(1002,1562782060006162458),(1003,3416379),(1004,2580767),(1006,3121499),(1008,14020088508102268911676),(1009,1040449725382910154),(1011,29319845722916825407553568),(1012,123709286916303),(1013,1414228693312036890),(1014,96768768712846),(1015,1040432131183337622),(1016,2892119),(1017,113812004143263),(1018,932341891634380959),(1019,213310893555784),(1020,120960977592474),(1021,96218006151322),(1022,12617998514),(1023,102816283836559),(1024,1589797059895312398),(1025,96217939001494),(1026,864778549226750016),(1027,1062978718233223343),(1028,1094504467595583658),(1029,19647258394225192422604814),(1030,3383631),(1033,3416411),(1034,23879015370781403396653070),(1035,24181431293125797785845777),(1036,13960339654),(1038,1044962120432017583),(1039,1040432130981970062),(1040,1040443126635159694),(1041,7896143326083057901743),(1042,1134992872366907451),(1043,8486340029205837258813),(1044,19647110820264355939139598),(1045,113812004274351),(1048,72543814295617704243101838),(1049,3481969),(1050,1292583126337929242),(1051,1135030266030686301),(1053,1080987070167130256),(1054,309519165923789295375412863002),(1055,19647110820272602746191886),(1057,37783211921949166198521888),(1058,3121515),(1059,102816753819802),(1060,19647258443769736931311642),(1061,138554908508349),(1062,8966135553749580988598),(1063,19647258394225192691040270),(1064,102266259202091),(1065,1085485721589465289),(1066,1139531116342476954),(1067,15772434587),(1069,15772434575),(1071,3481963),(1072,103915594293390),(1073,96218677321870),(1074,109411771653779054783848495),(1075,3416427),(1076,72846045714492564115300508),(1077,1842040971433844776),(1078,8302003222551797006486),(1079,1035946125889749142),(1080,1094495120404332698),(1081,13577366650333239574576),(1082,1040449725315760270),(1083,1080994218401956011),(1084,4612172457219889520669),(1085,7084252354570109820987),(1087,995413729243398294),(1088,995413729243439254),(1090,113812742340767),(1091,8855301946026721869968),(1093,123709622509772),(1094,100615380688935),(1096,121510196502728),(1097,123709890977992),(1098,1013431422864801934),(1100,71635164107590728847581198),(1101,1085491219147604166),(1102,126456253759655),(1103,1035928531555958934),(1104,16443482301),(1106,8966203114341128659151),(1107,1094477526070542490),(1109,123705729695889),(1110,9039899997201130422428),(1111,1099011914909311159),(1112,1094495120471548054),(1113,990879889623326868),(1114,1094498968963555482),(1116,118211594494102),(1117,104576695564619044209549341),(1120,120410617782426),(1121,623995230898868868974619549850),(1122,1094498968359362743),(1124,27808651491856696322809878),(1125,127007620407462),(1126,1292566082363932698),(1127,14765744338),(1128,11806479192865420607517),(1129,986391685037965471),(1130,34155733486843123370377230),(1131,13356005721448725102666),(1134,32342381650910976496230442),(1136,1292586425275514912),(1137,29319698112917294823981070),(1138,127008023118031),(1139,10551803340134145040406),(1141,1040449725517127830),(1142,1013413832088191132),(1143,13960339611),(1144,29319845736440270149648410),(1145,986376289995956366),(1147,29319698112917294823981078),(1148,13577312604388730871887),(1149,1094503914618151066),(1150,113810125045910),(1151,309517654212968340240143351840),(1154,113811198918825),(1156,87421510336545),(1157,111611168940186),(1159,8486475169637500305608),(1160,111225344855148633803726895),(1162,76171366576262230496919726),(1163,1135040711928479954),(1164,9298253517067185193170),(1165,1562802403186180128),(1166,824256049930616982),(1168,86441553765684210439553055),(1169,1058470172011749578),(1170,8560329705974331457736),(1172,129758143275051),(1173,94904624852840169098043423),(1175,12765561280205473407007),(1177,29319845686895725909377038),(1178,240188175867049786649616834577),(1179,29319698112943135964528654),(1180,120410617757883),(1181,133606502392039),(1182,15839617250),(1183,1040450275608510671),(1184,1418702609883824188),(1185,10551893412126692425745),(1186,11806425149669825175584),(1187,13423141001),(1188,129204361674911),(1189,133597307232307),(1190,8117522243524672831628),(1191,133603280773303),(1192,1032515441575152628765896966170),(1194,34155069322960886986653713),(1195,37783101309053012942479389),(1196,13023964301730452537376),(1197,4612208486017445355549),(1198,1932094823784398874),(1199,309519165923766794971811274812),(1200,8117414163180929892500),(1201,60147454136610015368790030),(1203,19647258430245742634549270),(1204,34156139369251542462447686),(1205,9298240006267967611082),(1206,76171292834334579537576138),(1207,76171182131347190535807180),(1209,111225787599529900205940815),(1210,120960976511003),(1212,34155991687204313848217632),(1213,12765709898993713274909),(1214,29319845722916825407553565),(1215,827042477460455760500823244872),(1216,2744641),(1219,1441205211435073592),(1220,118761684885575),(1221,7160225445169943149278860122120266),(1222,8929206035155875692742),(1223,1085494518957662409),(1225,8966203116541158547657),(1226,1094504467595583690),(1227,133605428519127),(1228,3874275662226906251304),(1230,37783211944482009621430304),(1231,29319845722916825407619104),(1232,129207382007962),(1233,129207382007995),(1235,127008761258150),(1236,29319845722916825340444701),(1237,29319845686869884500394006),(1238,103366643802269),(1239,129205234262173),(1240,1414228699687387195),(1242,8929264583050610270409),(1243,1089992070801309908),(1244,1094477526137757862),(1245,995415927863967901),(1246,1089973376687325334),(1247,1441253589946597408),(1248,1085496717980852429),(1250,11806479192865622130720),(1251,11806479192865622065184),(1253,309514329630174497402702397472),(1254,109411734719749163661615131),(1255,2974049),(1256,986403230916870298),(1257,1094478076094898330),(1258,73450729886136926427529384),(1259,1945599024791339022),(1261,932332544577454225),(1262,1044962122311327951),(1263,1040449725382910150),(1264,34156139337730741036646417),(1265,986399382491603098),(1266,129207784571087),(1267,8265136760399987286172),(1268,1842034374364004401),(1269,10551929453568162258958),(1270,34456489031063754745643026),(1271,114363101986891),(1272,129206576603278),(1273,118211460325577),(1275,133605830336563),(1276,133055538471123),(1277,1080990919330308294),(1278,100067437764751),(1279,1080994218401955981),(1281,12765561280206010277917),(1282,1657452763560935472),(1283,8966198612941531054278),(1284,1103513866007642316),(1285,87971601817742),(1286,1085494518219399313),(1287,1711489362825216060),(1288,1032515441575152628214060523546),(1289,1094503917571096746),(1290,129205167079578),(1292,1445681871819456526),(1293,103916399558813),(1295,11806479192865420779552),(1296,1747432393037717551),(1297,37781330205425513064038426),(1298,123709890822301),(1299,29319808829428677921341469),(1300,1441187618846318624),(1301,1819489987075645487),(1302,851283146058317978),(1303,102816485294234),(1305,133605831155925),(1307,309514329630133965006056054801),(1308,1094503917571219669),(1309,113813011087535),(1310,1085463728604979342),(1311,1013397337870123150),(1312,1013412731167154318),(1313,29319845736440270149992480),(1314,1094478076094881962),(1316,1040428282691272873),(1317,1855536378965327904),(1319,5801393130689613225708247631265823),(1320,1040448076048335047),(1321,76473081472792229632860314),(1322,986407629500309702),(1323,19647258443765338347929626),(1324,9298023808193931911324),(1326,72846045570359781772984464),(1327,1094498968359354550),(1328,96218408771726),(1329,1094498968963571890),(1330,1094498968963571893),(1331,1040432681274695830),(1332,968388282986971311),(1333,1040455772025569454),(1334,32340979549718945017839630),(1335,11806208973588706598929),(1336,67707557569739948162424879),(1337,1135039063399309484),(1338,1040455773166624934),(1339,986402131404865678),(1341,1040449725651321031),(1342,8523413693780991590574),(1343,8929260061856581927062),(1344,164380478373928),(1345,72543814313632103021019278),(1347,114363102503054),(1348,1044962121573064870),(1350,1067464173972308110),(1351,76171182131347188388020378),(1352,1040450275608436886),(1355,1139531115805270173),(1356,8929210537655118815386),(1358,129208053096635),(1360,126456722808896),(1361,927828394320977935),(1362,13577312602188029493265),(1363,37783211921949165929889821),(1364,12987070831177165439005),(1365,1085496717980573866),(1366,131956832125040),(1367,12322934001327489499150),(1368,7600923336362504347663),(1369,106114953126063),(1370,986391134678106271),(1371,96768768688283),(1372,103366643761311),(1373,846779546095444138),(1374,1135040711928258738),(1375,1040455773099507878),(1376,1094503917571063974),(1377,1094503917638443174),(1378,12416573609),(1379,121510666354899),(1380,842269349196808334),(1381,1080977169931051089),(1382,103366643679391),(1384,12322906976431257542726),(1385,12322906976431257542670),(1389,1135028616763613340),(1390,8633787863964255625246),(1391,972895731106365598),(1392,102816149790865),(1394,129207382007965),(1395,9298253512116429856951),(1396,12987016787981905813536),(1398,117658348216350),(1399,12765628834750780792858),(1401,131957033476281),(1402,1094503917571219657),(1403,8523233530552564129959),(1404,72544072590563283458965672),(1405,9298253512116161364118),(1406,6863017556719449718934),(1407,8892398125847945208020),(1408,1135040711928217778),(1409,1013423729169260689),(1410,15033114711),(1411,15034138713),(1412,11806208974138395328529),(1413,968374536943952026),(1414,11812593830),(1416,128104850071694),(1417,968376736504078478),(1418,103366643802266),(1419,3874275668825586860072),(1420,3874275668825586860071),(1421,12987016787981637378080),(1422,73450914556265487358607560),(1423,1058466322848104590),(1426,8486475169637231820950),(1427,1035945575932321934),(1428,11812593819),(1429,1080990919329906854),(1430,96218006151325),(1431,8265069165717538734161),(1433,1058472370632253582),(1435,12765628834200420999194),(1436,13355924648408021327914),(1437,8265006124671691874448),(1438,9298023757610624966720),(1439,106115557187752),(1442,1013431426757615773),(1445,119857237434461),(1446,111613048217770),(1447,1099011914909573335),(1448,224852208443410),(1450,990912328102273181),(1451,6899906535768945041562),(1453,102816284008621),(1454,197919140020263),(1456,111234162421339913628229664),(1457,1040432681274720431),(1458,8523238036351483216022),(1459,8523364137141049614495),(1460,76170369853034771941425183),(1461,133605361377451),(1463,126456320385082),(1465,128658296430698),(1466,264946977058585753522872246294),(1467,12986944727088527310877),(1468,1491059),(1469,1982646),(1470,711654509138894875),(1471,963872585442344983),(1472,225322920576877649162462814222),(1473,1630414672786972714),(1474,225322920576877649162462814225),(1475,1094495120403939478),(1477,1094495120404390089),(1478,139103993290895),(1479,11806425149670160719904),(1480,1441187618913443871),(1481,23878056036510077672480790),(1485,1099011913835569335),(1486,1085463728873529489),(1487,27808651491857247890653210),(1489,10551749296938616569873),(1491,1013416029702013070),(1492,264946673646399610962649014289),(1493,1824026575072108616),(1494,139104664117426),(1495,134702725243035),(1496,1837537373954220104),(1498,127005875372207),(1499,12987034802380415344672),(1500,6125540256393235927987932551790632),(1501,1288112508703596570),(1502,788217906391629969),(1504,129207784308911),(1506,106390084321065885076029457),(1507,113811266068650),(1509,15053002578592818323462),(1510,62871485216827956612153484),(1512,120410483581073),(1513,106115422740637),(1514,13577312602188029632529),(1515,1094498968896454834),(1516,1292559484488859662),(1518,86742825904327642453377050),(1519,8458542304514273450104985848602655),(1520,264946977058585754074440089626),(1521,1058470171944542410),(1523,11142306355109513519118),(1524,309514329630174494103362068497),(1526,138553095626845),(1528,127558852329543),(1529,76169411027718040785748122),(1530,14206428078128464511811598),(1531,96768164479022),(1533,788225053955334286),(1534,842269349196734606),(1535,12214345785),(1536,127558851551271),(1537,10551893420373096783894),(1538,10551929466763308433439),(1539,824254950418817166),(1540,139104126632042),(1541,23878683284360327426474001),(1542,129758144454826),(1543,7600923328665922953231),(1544,9298140877039728304144),(1546,279803768724178326555694850080),(1547,1585388571379499040),(1549,6491118844266153468700924303376398),(1552,128655344123947),(1554,98967926169768),(1555,10551803340134145040398),(1556,128655343083563),(1560,10551974491763392094230),(1565,102260688543771),(1566,119859249930267),(1568,12987435648586110173216),(1569,126456723038272),(1570,85771571437601),(1571,1094503917571096749),(1573,138548934877277),(1575,10551749296938616537105),(1576,106394770212921211573985312),(1578,12987588805058301231136),(1583,846779545692659869),(1584,264946977058585738679398121486),(1585,8966153572544257908890),(1590,179775788908616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546962,get4 s2546962 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546962 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x130a28cc3a117a1 0x1ca40cb87330692 0x7ec5d4860f02a6 0x2f409284f7007a) (w 0x14bc39944c38d52 0xcf4180842f05f2 0xdd41bb802f0906 0x19d41d0804f094a)) (q (w 0x143435481250986 0x2f7a19ec6d50e1e 0x1f4252c7d7055a 0xcf437b89210b36) (w 0x1cec29d83bd0daa 0x49439180190e1e 0x3c37380450d52 0x205219ec3a70d66))) (q (q (w 0x2fd434784910162 0x1bdc45a804709c2 0xd1c04684831842 0x21c45c383310696) (w 0x1c8c359873b076e 0xe9c19e83bd0daa 0x11435481250032 0xba19ec00f0dce)) (q (w 0x1434354812500b6 0x250c0b08674805f 0x18345cf85a1032e 0xef605e8aef066a) (w 0x12940b086150e01 0x1bdc1de87290366 0x10bc5b4873b005e 0xab435481250e1e)))) (q (q (q (w 0x1b9c36a855d0e66 0x572017c019001e 0xd2c105848314ca 0xbc39d88710292) (w 0xcf416783a70346 0xa42017c0450032 0x176c2e782db0e96 0x6743d68a6e808b)) (q (w 0xcf606988fc82c3 0x2c321dec1af0545 0x1fb40ae449183e6 0xecc43644c39566) (w 0x1e6a270c3910fd2 0x2a6228dc85b10ae 0x34c3fc453381ae 0x15362c885d48a97))) (q (q (w 0x155e1a388ef0849 0x16463bd81fd0f5d 0x23b22e6c1fd09f5 0x3443ff45d383a6) (w 0x1fa230dcb13046a 0xecc49f46218762 0x108626e84208c5b 0x14ca26ec3391115)) (q (w 0x22444b54533868e 0x15ea31ac64d122e 0x1041d146678712 0x4a4098865a8747) (w 0x1c0606989a08d27 0x1cd2388c2b90fc1 0x1c4436b472194f6 0x1cbe33e86d10da6))))) (q (q (q (q (w 0x1aca0b8c1af02e1 0x4a433e4745903e 0x1a3c15987328e97 0x1ad613f86b48567) (w 0x1f121a6c3590699 0x196a3a8c335033a 0x105232dc121022e 0x1d343038753817a)) (q (w 0x1d6619a87288c0f 0x9823adc09f1649 0x1ec2e24763833a 0x134415685b68b8b) (w 0x18163028aee8b6f 0x1a62342c1290d09 0x782089c67f0226 0x191c57747659802))) (q (q (w 0x191e32c87d1066a 0x11823b3c20b0d65 0x24ec24083630c9a 0x2e4404987428ed3) (w 0x1dfe3f589508efb 0x1e7617982f508b1 0x12fc260894b0825 0x1f442e48335033a)) (q (w 0x54c38a44bf8cb2 0x14344e385d5097e 0x2ac2364153855a 0x1e7e1c380410157) (w 0x176c3de8c510e31 0x2c2c3d1cbff138a 0x89c3d147a781ca 0x1174194845d0f4e)))) (q (q (q (w 0x2ffc4e247a78ac6 0x1ca415684bf0baa 0x7ec33a813902de 0x10a43d386b302a6) (w 0x1bdc2b1845d09ee 0x4c433641538e1e 0x13de19484bf826a 0x1e9e3948c2117c1)) (q (w 0x158c22e84f702a5 0x24ec18541538dce 0xfe41e8845906c6 0xc2e3ce809f07ee) (w 0xca418587a30e1d 0x13dc0a9856308ba 0x1594373856308ba 0xd8c28141538e66))) (q (q (w 0x1dfa185c93b0902 0x140e2ea85d70b92 0x99430580450d85 0x2dd457789c5011a) (w 0x1c6425287290bae 0xab435480bd0dee 0x1e8e10b8bb48eff 0x49438c47ad8d66)) (q (w 0x10a43bf87af8d52 0x1f543a9477f8dce 0x1b9c15686a9017a 0xd8c1ac84cb032e) (w 0x243c1d683d108b2 0x1e74214877f0616 0x1594387856302a6 0x199c33a41538e66)))))) (q (q (q (q (q (w 0x113c2288a7a8ccf 0x21e41d6868f07ea 0x1ca419a84d112be 0x10a4373872d055a) (w 0x1ede0a082268eff 0x1dfe0a9877f0ded 0x1baa3e1cadb0eb5 0x27c3e186eb827a)) (q (w 0xa444fb85468f87 0x1f1c15686e68f8f 0x18343e8857f0c9e 0x1f0c35480bd0ea6) (w 0x193448b83ad0e7a 0x1c3c214877f0906 0x203417d8ad08eff 0x1f841d6864f07ea))) (q (q (w 0x1cb4394838512be 0x1dfc2b447c78e32 0x1f262b3877f82a6 0x21cc18c817d1331) (w 0x184c31b846909f2 0xe1424484d10c8e 0x1cb439482af0562 0x3c3e387190e7a)) (q (w 0x54c21487c90dee 0x16020bec70f0efe 0x25b426783ad0662 0xabe214893b0e12) (w 0xaf44e280a501bd 0x1aa42d08597022e 0x140c50187c30c1a 0x243c39e80b7075a)))) (q (q (q (w 0x10a456d87690d1e 0x29637382ad02fa 0x4742e7857d0e99 0x148c046822b0522) (w 0x1712158c0bd07ee 0x27144e3874d02f6 0x15fc1488243023a 0xeb43a9860d0b42)) (q (w 0x97c28685270562 0x10a415680bd0a06 0xa4c49484168487 0x195c327857f0fa2) (w 0x133c26d82430a8e 0x90e05e82ad0852 0xfdc046811d0e99 0x16843e88415075a))) (q (q (w 0x90c2a486570c9e 0x1cf43e186a9017a 0x2942278451055e 0x10a439686e7055a) (w 0x2ba2052c17d02a6 0x1aa425281250c2a 0x1cb4373873d0eb6 0x1e7418587190dee)) (q (w 0x5f40a98429014a 0x1cf20a9c567014b 0x54c1858243801e 0x296387817d014a) (w 0xf0c1be83810bf9 0x1f843ee8aee82a7 0xabe3eb8bde82fb 0x9a449542b18b36))))) (q (q (q (q (w 0x47c0498640894b 0x13e656e86a689b7 0x1cca281c0470d65 0x246c49740a5814a) (w 0x11cc0524581824a 0xf5c3ce840c8b2f 0x2962cb80a50b8b 0x432083c1070e2d)) (q (w 0x165e04f879b01ca 0x235a320c4d110c9 0xaac3474647866a 0x1f0e39e80450eff) (w 0x1054303860b011a 0x1f262af80a48f8f 0x1c64373812f0d1d 0x1d6e3ad873c8f97))) (q (q (w 0x1c623e9c55d0149 0x1cb43478729037e 0xcd44c58ae8837f 0x1f5639687290e32) (w 0x4d438c47db8852 0x1c3c37b87db0dce 0x1a823e4c7d30f92 0xbbc36f8687022e)) (q (w 0x1f6e08e86a08d0f 0x24ea3eec0e10dbe 0x23430347df8aa2 0x1c2418283ad07f2) (w 0x25743e146078d52 0x1f0c05b868e8f87 0x1b9c04f83f7075a 0x29421487df0e7a)))) (q (q (q (w 0x181c17c47c38f92 0x24ec24083630a5e 0xd4a303c0a50852 0xccc2c980df010a) (w 0x23415e88c90b36 0xaac3e383ad07ee 0xc3c28683e10d1e 0x1bdc3e383ad121e)) (q (w 0x2df430386a90dce 0x2163e484290f86 0x21405284530e31 0xd8c297845a810b) (w 0x1c1a15ec93b0902 0x21605280850abe 0x1d6c1a9c2f313cd 0x1f7c052445b857a))) (q (q (w 0x181c13a873c8c0f 0x21604287c9014a 0x1c6213ac1b30d65 0x1c1e05286078abe) (w 0x1f24042845b05dd 0xbbe3838465014a 0x1c1c177846509ed 0x1c1c07086e7010a)) (q (w 0x3bc36f4085810a 0x6fc38742ef897e 0x116e1828a6a837f 0x1584042475b8902) (w 0xd4c2064085814a 0x1e1e3c386e48f87 0x2141eb84730f85 0x17b405f856e8f87))))))) (q (q (q (q (q (q (w 0x1abc4bf8aef0012 0x11a4309880d0fa2 0x122419a838511aa 0x1cf439486f70e5a) (w 0x2fe40e80188013 0x11a43f3828d1001 0xbf456584bf11e2 0x21fc01c804b075a)) (q (w 0x17b6214809f0b2e 0x18742d089210d51 0x10a42f6813508d6 0xe42cb8ab08bdb) (w 0x1b8c372833511aa 0x1bdc05f86b30bda 0xc3c195831f0012 0xff421483e1081a))) (q (q (w 0x114c3e9808507ae 0x1c1c05287c308ae 0x2fe00c873c8013 0x241eb840d15ea) (w 0x114c3e980850e0e 0x2638780a50f86 0xb7a042c81d0d65 0x1584004431f97fe)) (q (w 0x8d448a4009814a 0xf32052c73d115e 0x158c22e432b8166 0x245c23e8646879b) (w 0x257c32783ad0cb2 0x1b1436982b90e5e 0x1b1c36886d70cfa 0x1cb4388868e88af)))) (q (q (q (w 0x175c32887330e52 0x165e3738bff05b6 0xa1a2f6c9510bad 0x152405684f9008e) (w 0x175c32889510ae2 0xa1e39681fd05ba 0x1cac35583c5149d 0x5f21e2c6f90d22)) (q (w 0x1b8c33f86990166 0xf1414386d90dca 0xb2c45586928167 0x19e20bec0fb0252) (w 0x5f437342878252 0x44c08e828682fb 0x165c1528acc8227 0xae43994287844e))) (q (q (w 0x10a437385970d1e 0x2d6c3c488ec878b 0x1aca27cc7fd02d6 0x1ff415284f90166) (w 0x115c14383c5046a 0x11dc2148009079a 0x2ebc58040b388ba 0xf1411a81ab115e)) (q (w 0xf3422b80b30906 0x44a059c4290012 0x1174059817d82fa 0x10a400483cd08ae) (w 0x191c42287108167 0x1b5c33e86c50da6 0x11721e2c6c70da2 0xa1c56f445788ee))))) (q (q (q (q (w 0xf145cd845702fa 0xf74326840908fa 0x10a41e680b307a2 0x1d1a059c45d0012) (w 0x2436a417d87a2 0xf160da84ca850f 0x11841b18359050e 0x2b6c22e876902fa)) (q (w 0x7cc5da40b38166 0x159c059870e82fb 0x1f345c740b388ba 0x115e02b8026879b) (w 0x115e22b81af0da9 0xcd438c879f0ce9 0x117635986f70e52 0xf5c206445788ae))) (q (q (w 0x4e422b870e88c3 0x4441a680090852 0x2cc2b180e901ca 0x906119824081d3) (w 0x1b521a6c3871269 0x3ac0048457935a 0x92451044f98166 0x177c2ee864f05be)) (q (w 0x104c23f860d0fa2 0x2ffc394833511ba 0x2b7c37386f7075a 0xa8414f8197046a) (w 0x2428684290daa 0x39407581110912 0x13e407486b30166 0x1ccc2b185c50e1e)))) (q (q (q (w 0x2bbc01d808081cb 0x20343e883690826 0xcd41c3846d0c26 0x20606387fa8077) (w 0xee352803b0cb9 0xec33a87590699 0xa7a01dc7190dee 0xea074c2a10482)) (q (w 0xa1c04080db0852 0x24059856301ca 0x5740b38b0c8077 0x85c4d682c50582) (w 0x2cc143803b0483 0xec12087968077 0x158c07282870102 0x117201dc70f0166))) (q (q (w 0x90601d84290ac6 0x104c1b4815308d5 0x1cfc40985f70c26 0x258a0a9c59b0b3a) (w 0xd361fb83f9075a 0x2ec36181530f51 0x11c394833518c2 0x14341f086f70d52)) (q (w 0x90419486b30e32 0x10a4059803b0ac6 0x8840c780688077 0xa8c0ae801d09d6) (w 0x39c16080ed058a 0x2cc01d8235129e 0x1c3c143824101ca 0x1b7c27b87da8077)))))) (q (q (q (q (q (w 0x13dc07740698ac6 0x2cc01d85630652 0x2cc01d806901c2 0x68a034c73d0077) (w 0x2cc36a80690196 0x1b52034c03b0012 0x19340048069014a 0xee2b2803b0906)) (q (w 0x113c2288b450e11 0x182442f864680d3 0x1ca419a84130e5a 0x10a423e86f70e66) (w 0x286c4d640bb875a 0x2ec51289a702ce 0x114422784730e12 0x1a605d806881c3))) (q (q (w 0x1a4070845b1449 0x22bc450894e8177 0x1b542b480690176 0x1a600480b30076) (w 0x251205dc1070e35 0x4e40888acb0f82 0x1f82070c6f5159a 0x1a438740e5879a)) (q (w 0x14742308ade80d3 0x1f52076c2bf053e 0x5c1ef40ef8222 0x32c14f82330542) (w 0x10340774107857e 0x3b432686f7020e 0x253c5e980cb0852 0x159c3ce86d5057e)))) (q (q (q (w 0x2cc03480090076 0x115c059403b8e1e 0x22bc39e40698012 0x292076c4831142) (w 0x193436a80ed00d2 0x26004803b0906 0x8d44a780e70779 0x7cc1528aba8077)) (q (w 0x147456f406985b6 0x39c54782a30076 0x222c23b8081135a 0x6c405984510ac6) (w 0xd64403403b8012 0x2e6c39e408186c6 0x20422c83d107ba 0xa1c004803b0616))) (q (q (w 0x12043ad86348077 0x158c01d80090e7a 0x20c06581aa8077 0xa1c00480b30076) (w 0xf441eb890e8077 0xd8c1ac83c48103 0xc2c3ce808108b2 0x26143803b0012)) (q (w 0x1574004403b8abe 0x1f2c23087d48103 0xd4c21486f70e1e 0xaf201dc0810076) (w 0xec39e80090abe 0x19e4096865c8077 0x1a603482de8103 0x1aa40fe82631829))))) (q (q (q (q (w 0x2b343d740838e5a 0x305439640a58222 0x1bda059c0e104fe 0x1acc38c80b30106) (w 0x114c1648429135a 0xa1c36180090aba 0xb2405240838076 0xec2298083050e)) (q (w 0x242b086e70012 0x8d42aa87fc8077 0x2601d8009050e 0x20201dc2a50f69) (w 0x3f435440818cb6 0x9f411588488107 0x2960b58a6704f6 0x1992059c1ed0d65))) (q (q (w 0x16ec41440e18236 0x7f413181fd0ef6 0x99442440e7808e 0x1a2c1b540ed84d2) (w 0x101420385ea81df 0x1e343a089c481fb 0x2e3c0f985f2820f 0x2fc41b5412d85ba)) (q (w 0x63e01c882882a7 0x2c453787410201 0x3be07781028347 0x17f20d5cb0d0d65) (w 0xdaa0d8c3c307c6 0x10b42364221808e 0x33c5ab423386fa 0x9065ec8102819f)))) (q (q (q (w 0x5d40ee4269807a 0x2c0ba81ba850f 0x4040f081df00f2 0x9142d085c30206) (w 0xaf60bf89988377 0xb72185c2871771 0x6ee2ee82df0376 0xd4e2ee85c31835)) (q (w 0x12ca1acc0d11429 0xf6c30f43bd82b2 0xa8414f801701ee 0xe1449b429f8196) (w 0xf1606a84248787 0x2ff21e6c9510c29 0x11bc36f43df809a 0x2b24431815c87c7))) (q (q (w 0xe1c0554413835e 0x113e0b5849e8157 0x19b438a8ba90d41 0x6dc02d8b2688a7) (w 0x30c02d802688af 0xa4a22cc34711de 0x1ad222dc1c7037a 0x20d43c6445d97fe)) (q (w 0x3440d44461817a 0x311425f86de8353 0x11fe08e877c88ef 0x126224fc1fd12f1) (w 0x13f218ec925063a 0x69c5fd44bf840a 0xea61d4894c834f 0x98c414826b107d)))))))) (q (q (q (q (q (q (q (w 0x56c1124263808e 0x2b4074422582b2 0xb7413282a501fe 0x3a62ee85a105be) (w 0x7f43bd80471431 0x13e639f810089ef 0x7c40c6803902a5 0x29422b8c1671492)) (q (w 0x1ddc1ba83770672 0x165e1c7846c8673 0xdda2ddc431082d 0x14c1bb45c593fa) (w 0x17f629b87028bbf 0x14c223867b0d29 0x1ae409986610eee 0x57c465461f8be2))) (q (q (w 0x11b430e85c303c2 0x1afc35c81ff0c6b 0xe641cb84290c3e 0x1ab433089d1084a) (w 0xdec02d804f0036 0xe661bc803906e2 0xe64438853f0e05 0x17aa1ccc3790036)) (q (w 0x16ea30fc3ff0802 0x4843da45bb816e 0x1b9c08b868e8c8f 0x1c3405e86d28c9b) (w 0xf961db83e48cb7 0x277443a850703c9 0x79602b809f14d2 0x8e61ac81b50471)))) (q (q (q (w 0x13ce0e9855909e5 0x29220eec1fd03b9 0xc941d545598422 0x19e629a87308cc3) (w 0x19ee1a481b30999 0x317a1a2c34517c5 0x6d455c468b8592 0x1a5601e87b08d23)) (q (w 0x2fda352c121189d 0x109a356c1f303fa 0x250a2e5c4250b96 0x572357c2050e92) (w 0xe2c0f586b58416 0xe24169438b845e 0xb743e682d885a7 0x1afe0fe88728d73))) (q (q (w 0xe2a368c5370db5 0x32c5ab438b835e 0x1c1e0f886b28db7 0x1b6437681fd0d71) (w 0x1ae637a86f90dde 0x1bbe5658b2f0e2d 0x1bd606b80cb106d 0x29d443a8349090d)) (q (w 0x1dec07f86a68e13 0x2eea386c5dd0b42 0xe241b547118e7e 0x13ec18b82bc8e2f) (w 0x614423815c862f 0x196419888d689f7 0x1cbe0d9881e8e57 0x184602e809f0c22))))) (q (q (q (q (w 0x123e010881f091d 0x1d1e594806711dd 0xdda0a2c14502b9 0x1a521abc37906ae) (w 0x1d66331869716fe 0xa443a9851305b1 0x166c3eb88130ca2 0xb66217878d017a)) (q (w 0x11b224ac4950961 0x128c1bd870f079a 0x23bc06886f501ae 0xa8a1e6c733015a) (w 0x2e6a251c0c311de 0x22941c983d9079e 0x2c22258c2350946 0x20ac30e86b30bba))) (q (q (w 0xe84284846f0cea 0x253c25182a506f6 0x2c1c3738235026a 0x194a258c7190962) (w 0xa941c983cd18c6 0x1c64258894f0946 0x158c37b855d046a 0x2eb457343cd801e)) (q (w 0xf8a258c2350a42 0x18042ee8613025a 0x2e6c1d683ed0c06 0xa9458285690a9e) (w 0xf8c52088ec87c7 0x120c43a87030146 0x253c3c4808d0962 0x142639683e39372)))) (q (q (q (w 0x21d428489090145 0xde417d84b10906 0x72c0da801d004a 0x8d4251837b0532) (w 0x26aa14cc94f1372 0x1ba42af86df0862 0x19fc07f859b1422 0xf8a258c6990dba)) (q (w 0x132c50886ab058e 0x3fc26782cb0d3e 0x17542eb873f09fa 0xbec011877b03fa) (w 0x35c258870d0c7e 0x2b44a782a50196 0x7c435980d1011a 0x9f411a82a30036))) (q (q (w 0x1d0c35343e39372 0x44c25883e305b6 0x35c011801b06f2 0xa8c05680cb01a2) (w 0xa944dc827d0532 0x8d4251837b129e 0x1e042364299811a 0xe7c3598a71171e)) (q (w 0xb740f982d71652 0x175400d802106f6 0x2ddc35042d78c26 0x28443de86ab0abe) (w 0x1aca1f1c5d70bb6 0xb745c781f31652 0x1a9c165869f07c6 0x44c16b873f01fe)))))) (q (q (q (q (q (w 0xdec4a782a5046a 0x35c06880cb015a 0x1a1c1cf86648597 0x1a6433f84b1022a) (w 0x32c06880d70596 0xdec4a782a5015a 0xb2e04682350946 0x1de424183f31189)) (q (w 0xcbc0ae42d786f2 0xde416b8169092e 0x23ec0e5801d004a 0x253c14c82cb114e) (w 0x229c0e584fa8533 0x14842a78ae68597 0x2d6c44e42d7846a 0xde416b849702ba))) (q (q (w 0x94c16580230036 0xa6413d8277030a 0x3c37b8235129e 0xb2c4e94185879a) (w 0xa6611a827704f6 0xb2e17a83b110a9 0x19fc34c81150cc9 0x45c0d140818102)) (q (w 0x68e00d848e822f 0x104a16bc0d105d5 0x10416942eb81a2 0xbae02b82ea85a7) (w 0xf40fd87490201 0x9a60fd8268865f 0xb0e16382c302b9 0x1a3c38788bb0e51)))) (q (q (q (w 0xcac39443cd8e66 0x1a3c33a870f1696 0x234081432b8e66 0xc86190849487c7) (w 0x1a8a209c5350e25 0x17b416e448f95da 0xab4158878e892b 0x12560f984948563)) (q (w 0x36606c801501f1 0x1a6c37680bd0d8d 0x12c605e8b368947 0x11227dc1831239) (w 0x3d434345098afa 0x166448845138222 0xbf430745999242 0xcd425d45ed9546))) (q (q (w 0x180e38786f70e52 0x12ee25d85f906d1 0x18742ee82df0dcd 0x184c32c86028bf3) (w 0x18a4301460f88da 0x1cf4373848105b6 0x10c4347468788fa 0x19f415c86d68d37)) (q (w 0x364079467d904a 0x3ce10886b481b3 0x1dec0f98ae10d65 0x18742ee85610bf2) (w 0xc7a34fc23517fe 0x177434f8675040a 0x109a34fc2350c3a 0x23fa1ddc4250776))))) (q (q (q (q (w 0x10c26646a1855a 0xd1c1274043898e 0x1ad61ce80c2849f 0x1b5e37283850db1) (w 0x2ec2376c34b0df5 0x1bd6235846f0702 0x10a42a484cf0a15 0x1c361db84930846)) (q (w 0x214a0e0c3150381 0xc5618083930eea 0x1aba3a1c1971671 0x1c442ea46af8242) (w 0x12fe1c484be8e23 0x26d23a4c1fd09f9 0x70423547539116 0x184c16e82db08da))) (q (q (w 0x166c39f85930baa 0x21c400441c18556 0x1a3c09c86748eb7 0xc6c31884fe8ed3) (w 0x123415e431b8632 0x1dd624088568c63 0x27fa060c0c10e76 0x1df62ad80f70aba)) (q (w 0x1b9c22e8135133d 0x1e0615283fd0ac2 0x1e7623587bf0259 0x4bc33a83290d1d) (w 0x1cb43ce81370f5e 0x1e7600786e708ca 0x12600780490dcd 0x15fc1478bb51841)))) (q (q (q (w 0x11ac3f3861d03e6 0x8d437386d50092 0xff41528781001e 0x12f2024c22b1472) (w 0x444359846b139e 0x1a3c3be80f9156e 0x8d436a879d0556 0x11f439483db07fa)) (q (w 0x1b9c43b84cf1466 0x13c40ea81d10ac2 0x156c17b8a390aba 0x8da07cc3d907ae) (w 0x3e409a846b0d3e 0x13c4373872d02b6 0x1242ad85610aba 0xf641eb83fd05ee))) (q (q (w 0xb2434d40499472 0xa5c211870f0092 0x180a024c3cf07ae 0x11a41bd865911ca) (w 0x134432786550f7a 0x1243998bed0fc2 0xa5c519842308fa 0xf3c1eb83fd046e)) (q (w 0x9341528a390e52 0x1efc31d40498f26 0x1b9c13f8135130e 0xa94024872d0aca) (w 0x261a024c6c307fa 0xa4a07cc6e704fe 0x23bc47e41359282 0x1f74221811282b7))))))) (q (q (q (q (q (q (w 0xe7c1ce82fc83a3 0x9fe15d8a4483ab 0xa5e26388990999 0xaee51c8af505f1) (w 0x6ea12cc02d04b1 0x1aa21ebc1fb007a 0xcdc39243d9823a 0x1b0429d87130d9e)) (q (w 0x1d321edc703155a 0x19ba234c9c50e82 0xdc35444bd8a76 0x131e0fe8618806f) (w 0x132a266c23517ad 0x5c2278c3490186 0x7f4059417180b6 0x14d4344455b83e6))) (q (q (w 0x18660ac88868c07 0x202450985531699 0xa94150867c8aa7 0x126c0c88b2a8c9f) (w 0x1dec3df8b1a8323 0x2f7407680fe8cab 0xa82076c2ad0d86 0x108c52f8b4f1142)) (q (w 0x1f3c285469b876e 0x29642b4871905b6 0x155444a86e708ba 0xa8c214849305ce) (w 0x4441a584f3054a 0x109c00f810b01d6 0x34c2118b6b0542 0x97c29f8703076e)))) (q (q (q (w 0x1b9a279c5390e62 0x5240f982ed063e 0x177432c84c110a2 0x1ca4198861d0c26) (w 0x2dac34d847d0696 0x7c085811109e6 0x1cc41db80d3084e 0x97c29f87030a72)) (q (w 0x30842a689c485db 0x2e7439986e708ba 0x3154620855d0aca 0x108c21488950e32) (w 0xd2c39483470662 0x1b545b5869b08fa 0x7c085811109e6 0x1cc41db80d3084e))) (q (q (w 0x97c29f87030a72 0x1e9c36a42ed85da 0x142e1f98a5e89e7 0x120442d454d94d6) (w 0x97c39e85390e62 0x120442b810e8aab 0x1c641c289788d37 0x1284373845d0222)) (q (w 0x157c0f98c090dee 0x19ec3ae85610ff6 0x215c1b08bc1127a 0x297c34d83f30a9a) (w 0x1cf42408555096a 0x14fc38185390e62 0x1e7c3b4454d84be 0x1c6406d8bed0cf7))))) (q (q (q (q (w 0x1bdc2b186b305aa 0xd840e982e70222 0x9341988349151e 0x24f42a986910216) (w 0x3441ac81d7036a 0x14e4398848105da 0x15342aa825f0e7a 0x1556068810e8a9b)) (q (w 0x4fc37382ab01f1 0x184c23683870cea 0x16ec30687d10bba 0x1ca419a81110862) (w 0x1a6e176870f0a9a 0x11745a586050c89 0x157c0a187330dce 0x314347869b0e32))) (q (q (w 0x43408880d10daa 0x1d8437b810f015a 0x1ca439e853f0e06 0x97c176870f0a9a) (w 0x128428584988c8b 0x14fc381820512f2 0x97c39e85390e62 0x1ccc4ac8c508933)) (q (w 0xe1c24c872d0aba 0x4e4373845d0e32 0x1a3c3b4813b027a 0x1b5408882ed0e1e) (w 0x234224cc25f06ca 0x1b9c22e8b4b0c0a 0x1c642af8ba70e66 0x126406d80b70d36)))) (q (q (q (w 0x153439482ed0e1e 0x1914082811104be 0x79419344998daa 0x277453e8a691622) (w 0xbac0d78a2c83cb 0x4f42b442eb962a 0x564173854f05aa 0x1b433a42e782ae)) (q (w 0x1b9a193c37b0712 0x1ccc2ee8561128a 0x25a41b384d10bf6 0xb9c1508017064e) (w 0x128416684b3031a 0x1c3c2a68729066a 0xbec359811105da 0x29ac1f9851f060a))) (q (q (w 0x1bdc24c810505d6 0x1c0c39e864503ca 0x14e4398825f0a7e 0x4fc10e418d8e5a) (w 0x170c4a281e30dce 0xc9c1b385fb0bba 0x57c1508197002e 0x126c0c1818705ce)) (q (w 0xcd4396818d0f72 0xbb4387854d0e52 0x147c17d86b30222 0x4141758a6b07e6) (w 0x19140f286f70932 0x97c29f87030e7a 0x19ea0c1c5390e62 0x1b9c22e8bed154e)))))) (q (q (q (q (q (w 0x15742b287190e66 0x147c29381830ac6 0xbac3598a6b07e6 0x1c3c2a68729066a) (w 0x1264082811105da 0x1cf432281e50dee 0x1cc412f853f0e06 0x10456941838a72)) (q (w 0x4ac0df41878712 0x1cca0c6c68f0e32 0x1cb40c6855f12ae 0x1c3c39486f7066a) (w 0x31020dfc6d50d1e 0x1f445ce82cd8c26 0xacc09585bb09e6 0x158c2ae8719106e))) (q (q (w 0x34401086d5037e 0x282c085868f015a 0x79437b83350306 0x1cf429f87030c8a) (w 0x1ca412f82ed0e1e 0x11dc16641838a9a 0x2e743e88719042a 0x13cc57785631652)) (q (w 0x2d2c43a82b30dee 0x31401180210daa 0x1c3c08580ad01a2 0x1ccc2a6872905da) (w 0x14fc381873d0aba 0x256462041bf84be 0x4ec09c86e708ba 0x97c37b869b0d1e)))) (q (q (q (w 0x4ec07c41e58222 0x16ec260828d0d1e 0x17743e88659082e 0xdec236861d0c26) (w 0xc1c43a83770662 0x1534394870f03ca 0x444399818308fa 0x1cf42ae8bed037e)) (q (w 0xbb412f853f0e06 0xa8402482a281f3 0x4140128393114a 0xc1c3b0887506ee) (w 0x157439982ed0e1e 0x97c29f87030e7a 0x1cc407c86d5037e 0x160c01440498a72))) (q (q (w 0x14b42f28593010e 0x101c2eb84d709b2 0x23445538687080a 0x1e7c3b482b90796) (w 0x41422e82eb0d66 0x1b9c29c87310222 0x153439486f7066a 0x155412f82ed0e1e)) (q (w 0x3e436a85650092 0x1ccc0c182ed17da 0x1c62014c1bf0aba 0xa601480498ac6) (w 0xb84043c55f0e65 0x1b9c22e868f0cea 0x1c3c0a1813d0282 0x1534394825f05da))))) (q (q (q (q (w 0x156a07cc0290e5a 0x184c2fc86590e86 0x1b9c39686f718aa 0x11b2082c25f08ba) (w 0x941bd855b0bf2 0x41418388750bbe 0x1c0c06d8431029e 0xbb4387873d0a7e)) (q (w 0x60c23e854d0e52 0x1c6408880290e5a 0x97c22e86e701f2 0xac0c0806481b7) (w 0x135431185830952 0xd3c27e85a70bca 0x20cc2c483c7080e 0x176423785970cb2))) (q (q (w 0x25e418f85f90baa 0x36c3b4838f040a 0x1534394853d08ba 0xa4396818308fa) (w 0x97c07c87190222 0x36e2b080658dce 0x183c309872b10e9 0x14fc381838f178a)) (q (w 0x134412f870f0e7a 0x4fc03241058e52 0x1ccc5f681050cea 0x44407c871901b6) (w 0x60c23e854d05da 0x21a032c0290e5a 0x21a06dc33511ae 0x18bc3058aef1696)))) (q (q (q (w 0x21d437b818d01b6 0x31406880230daa 0x1cb4032810b015a 0x1c0c0c1847d0052) (w 0xbb4387873d0a7e 0xa62a6872904be 0x1a2c347812f0b45 0x158459c86e7032e)) (q (w 0x17d440688670c26 0x1c3c37b8335155e 0xe42a6872905da 0x1642af87190052) (w 0x15c42840658052 0x2abc2fa88671672 0xe42af871900ca 0xa402c86f7066a))) (q (q (w 0xbb4387854d0e52 0x169425b87c480cb 0x19d4359838903fe 0x36e01c804b00ae) (w 0x16437b833500ca 0x1c3c2a687290052 0x1574396406585da 0x2aa032c06501f3)) (q (w 0xcd401c804917da 0x1ca401480590dee 0x194176870f0a9a 0x158c09987188157) (w 0x12c33a40ab8156 0xa2055c0290156 0x36c25d41058096 0x134408286750712))))))))) (q (q (q (q (q (q (q (q (w 0x19439980ab0e5a 0xe402c86f7066a 0x1c3c2a687290052 0x36e354806585da) (w 0x10a4097c46b0e31 0x1c3c46084231116 0x176c05680bd0f7a 0x14fc38189c701da)) (q (w 0x1f409083fd04be 0x85c10a86750dce 0x4ce0f980ab0d52 0x4ee3b185650dcd) (w 0x1ca40f9855d0e66 0x14e439884810d66 0x2f4076807c827f 0x1b9c1db81210e1e))) (q (q (w 0x85c10a81330cea 0x97c29f8703027e 0x14e439880ab0d52 0x108c18289ba8267) (w 0x1c3c1db87351182 0x2b405880bd0d1e 0x19d4373812101da 0x14fc3818217042a)) (q (w 0x14e439880ab0d52 0x97c2ae87330266 0x3b409d86b281db 0x1204394855d0e66) (w 0x3b60f985390e62 0x3082099c1230091 0x1c3a09dc1970a02 0x5740998b8514ca)))) (q (q (q (w 0x88c10f821b0cea 0x1ccc09d82610dce 0x1cc429f87030aba 0x2ac354828b0a72) (w 0x4ce35980ed03e6 0x277453a85070b89 0xab4399413b860e 0x1bdc4a1855d17ba)) (q (w 0x48438780bd0276 0x19d40ae86e714ca 0x85c108820b042a 0x14fc38180ed0266) (w 0x1aa429c873104be 0xab45ee40ed8156 0x1b9c156847e8267 0x2f42ae87330aca))) (q (q (w 0xbe209dc6a90e1e 0x265c381413f86ae 0x4ec29c87310a7e 0x2394004413b8156) (w 0xe4c39b862c8287 0x1c320a1c0090286 0x15fc32885231362 0x267430e86150a4e)) (q (w 0x1c6439982ad08d6 0x15942b1855d0dce 0xedc21480ed07fa 0x14fc381813b0286) (w 0x30c2076c5390e62 0x1c6437380b10382 0x112c44985650d1e 0x22c439a808d060a))))) (q (q (q (q (w 0x10a405586a901da 0x14fc381813b0286 0x26aa076c5390e62 0x1c64046868f0162) (w 0x2e2c0e688810896 0x2ac35480ed06f6 0x4ec0a183b70852 0x14e4398853f0e06)) (q (w 0x158c2b287dc81db 0x97c39e80ab01da 0x3b6049874c8157 0x24fc1d98307027d) (w 0x4fe0b58abe8277 0x2ef20a1c4031485 0x8c45eb41818282 0xe40f381528307))) (q (q (w 0x6362b1872c82a7 0x2f419a871912aa 0x48436a870f005e 0x1bdc33a88a710e2) (w 0x16c00f804d0036 0x3c35487290dce 0x7cc0f680570e62 0xa4c16e819710a2)) (q (w 0x166c39f87d70baa 0xa2c00786e70e52 0xedc258870e837f 0x114437860b075a) (w 0x3c35486e70dee 0xe8447741cd8e52 0x1acc5c780370e5a 0xb740f98021178e)))) (q (q (q (w 0x222a01bc00f0dce 0xbc38c84e1150e 0xa442e485d5006e 0x79604683f70072) (w 0x7960f2822b0a49 0x65c42889050f05 0x28a42ea85c90526 0xc2e3822d047a)) (q (w 0x1b9c12f822b00f6 0xe046828b001e 0x1c6420c84e113dd 0x1c3c0f2802f075a) (w 0x182c2ea8037170e 0xc14885cf0b92 0x23400280390a1a 0x40407f808d039a))) (q (q (w 0x1aa4241850d037e 0x1c62001c3a70e52 0x157c2ae80378032 0x1b9c1568733037f) (w 0x161c48b41cd801e 0x1a3c38783b7116a 0x79605680b1017a 0x3c0f3c3d90dcd)) (q (w 0x7940e680028417 0x2d52001c6a90906 0x10a449941cd889a 0x79621384230662) (w 0xcc43098c17083d 0x2b408087ab0e7e 0x28f452e41e583ca 0x1f64613421183de)))))) (q (q (q (q (q (w 0x92c3f742158dfa 0x87e01283788437 0xcea111c48b01f9 0x3c373422d8722) (w 0x2a942508152847b 0x986125828882a7 0x2d8c5da823101e5 0xace220842481e7)) (q (w 0x2d8a166c2f50629 0x2b0439842e18456 0x10ac21687f685cf 0xbb6531873085d7) (w 0x1bda157c2af0e61 0x1e4a18ac675007e 0x187422f431f801e 0x4544668c26864f))) (q (q (w 0x1cc208ac03d0162 0x34c3fd433b8a4a 0xc1c0118a3a869f 0xf2e0c283a686cf) (w 0xd9e1b381a30f25 0x5c41ecc1850cf1 0xd9e1b3872306ca 0x105e453881f074d)) (q (w 0xa420cc0a10ec1 0x105c36181710f26 0x130a014c36700b6 0xe94303417184fe) (w 0x1ca4347870f079a 0x1934074860c84ff 0x284c0b886e704fe 0x1b0c5bd81f302ce)))) (q (q (q (w 0x1bdc40f8b2903e2 0x32c06b801b0052 0x3a606886a90046 0xa945a584951651) (w 0x8d410586e70e66 0xe9c00781e901c6 0x34438780e90e7a 0x38e05680d70196)) (q (w 0x299c0ae81cf0b55 0x17dc0a940e989f6 0x234081859d1066 0x8bc396838901d2) (w 0x7cc01c816b0716 0x1aa402686750242 0x7ac151823d00ae 0xa437b841702d6))) (q (q (w 0x191c37340e981c6 0x1340f982e50cea 0xa940f881eb0072 0x19343d2832a82a7) (w 0xb1c0e983df0292 0x2cfc0ae81cf058a 0x15c44c0806882e3 0x19d41c482650242)) (q (w 0x83c39681530dce 0x29242ac8167041a 0x36c51782a102e2 0x3a43618b7b0f26) (w 0xa607180290dee 0x38c014863d0e79 0x47432e4029835e 0x15ec39440698262))))) (q (q (q (q (w 0x2f4156829081c7 0x47615682d881d3 0x1de41d884490411 0x1ca0a9c3470e72) (w 0x19a2039c3470896 0x1c7403986890256 0x1124367872502a6 0xdec3bb83b11272)) (q (w 0x1c4c3bc83750e72 0x1c7c1a3804f1606 0x8ac03a412b8a32 0x34c24285230d46) (w 0x1c7458f896f07a6 0x1b3c17b871f107a 0xec422487251272 0x1c4a03ac34705ea))) (q (q (w 0xd1c02780750bd2 0xd1c02787790a32 0xdd203ac12b0d66 0xd1c34480750eee) (w 0x107a095c6f1009e 0x54e1a385570c42 0x54c44985f113e5 0x59e404873082a7)) (q (w 0x1cc20b8c5670e31 0x143411d41af876e 0x74e1188730839f 0x1cc20f4c5210e61) (w 0x148c39841eb8a3e 0x83624087308417 0x1cc2107c50d090d 0x145c398422f8a3a)))) (q (q (q (w 0x8ee1d987308463 0xefa132c3b50e61 0x8d4398427f8a1a 0xb1e4388730846b) (w 0x1cc2172c50d0909 0x245c398432b916a 0xe2e47d873086cf 0x26321d2c9190e61)) (q (w 0x14bc39843a78a1a 0xed64c987308767 0x1cc21dbc75d0e61 0x265439843bf8ca6) (w 0xf4e39a8730879b 0x1cc21efc50d136d 0x281c398441793aa 0x1206426873088ef))) (q (q (w 0x26f2242c50d14fd 0x25b439844878a1a 0x1076286841c8917 0x1cc224acabd0e61) (w 0x2c7439844999602 0x12de5a787308937 0x1cc225dc64b0e61 0x26e439844c1915e)) (q (w 0x135e27587308987 0x1cc226ccb9b0e61 0x2dac39844eb94be 0x1406458873089f7) (w 0x1cc2249c4930e61 0x14c4398450b970e 0x147650987308a2f 0x1cc228fcafb0e61))))))) (q (q (q (q (q (q (w 0x14341ca4521988e 0x13b62768730872b 0x1cc2291c68d0e61 0xa5439845259186) (w 0x13862708730852b 0xb5a0a4c1490e61 0x143421042d78a1a 0x14b630d87308843)) (q (w 0x1cc2297c50d0a65 0x1bec39840098012 0x14ce4a787308a63 0x1cc229ec7210e61) (w 0x2b0c398453f914e 0xe661cc87308a9b 0x8e22a7c9d30e61 0x61439842398a1a))) (q (q (w 0x15565088730830b 0x27e214cc2990e61 0x143438445578a1a 0xeee28683ba8ab3) (w 0x1cc22b8c6ed0e61 0x14343a945838eb6 0x161e3b687308a1b 0x1cc2158c2b10e61)) (q (w 0x60c39845538aa6 0xaee15d87308307 0x1cc22c9c7750e61 0x4ec39840038006) (w 0x133626687308277 0x1b4a079c0f30e61 0x36c36145a38f0e 0x16ae06288028b4b)))) (q (q (q (w 0x3da2ddc02112c1 0x2a423640898112 0x1b9c347843100e2 0x17f2054c6d50e32) (w 0xc5c27e45c590ea 0x171e2678544862f 0x173e602840311c1 0xfd44ef823b0fd1)) (q (w 0x132626487b88bbf 0x1a3a2f2c0ab0da9 0x2f1a094c6e70252 0x2dc38741a5834a) (w 0x157c1b340b78d1e 0x6bc31985308bd3 0x20343b2836a8be3 0x17e64df8a668beb))) (q (q (w 0x1ba2302cbed0e31 0x682303c67d10f6 0x13c3cb460d837a 0xc1c1f785de8c1f) (w 0x614297827e8bbf 0x1dc422a461b86ca 0x1ddc1b942cd859a 0x13c1bc4373809e)) (q (w 0x133c1bd84fc8c43 0x1e5439484cb06e2 0x20cc358801d0daa 0xe4081859d0b7e) (w 0x18b400c86de8c5b 0x3c04687e90fba 0xdc41b2818508aa 0x18b622a872d0d66))))) (q (q (q (q (w 0x20cc317ca051511 0x9042ce815f0e4e 0x1f741bd81030f62 0x18b42ef88e50a3a) (w 0x7401c808d030a 0xd9402d86b305fa 0x11543548621001e 0x239446589d08bbf)) (q (w 0xd140ce8b728c5b 0x18ce17285350d9e 0x1ec40af862d00d5 0x18b40a987968c5b) (w 0xbf42ef801b074e 0x23422a805b0d66 0x1aa431083ef001e 0x157432743a78072))) (q (q (w 0x157c4bd87328bbf 0xa9407b868f0e1e 0x166c40983ad0f6a 0x18b604686a90206) (w 0x18b4372862f0dc1 0x1674419800f1136 0x1acc3d8815f0206 0x28ec00d80130a6a)) (q (w 0x1aa41d883d507a2 0xe9c11d808d0072 0x1b7c08c867e8c5b 0x177c3da462f8dba) (w 0x5341d580f10c5e 0x4c007837b0c5a 0xf541e8801b003a 0xe9c17a82f70762)))) (q (q (q (w 0xe4354808d0c42 0x3c404043ab86e2 0xc423640818222 0x3c43178a7103f6) (w 0x226c1b8814d06f6 0xeac39f82fd0c26 0x4c35980810206 0x3c0468a3b0036)) (q (w 0xec401c86a90c42 0xc61d383d107aa 0xde2040c3d90d89 0x2f441a40318062) (w 0x19ac3318035074f 0x19bc1a383d9006b 0x1b3a1d5c33106ca 0xf665b985350f2a))) (q (q (w 0xc3c393863109fd 0xf6411d82f90726 0x1a541e5834906f6 0x1274122836504d2) (w 0x1840e285bf1066 0xf4352859d0b12 0xeac23881fb06f6 0x118404041c5875a)) (q (w 0x1b841a3803d0dba 0xeb41b281c50cca 0x382040c331001e 0x232c09d40e180d2) (w 0x7ec34a413b8ab2 0x7141518034838b 0x8f409d815f04e6 0x2041a380250046)))))) (q (q (q (q (q (w 0x3c0708331075a 0xfbc018835706ee 0x1d3201ac08d0d52 0xeb436a8081874e) (w 0x122070c00f01c2 0xa6c4308229005e 0x9cc482870f01c2 0x8c40f81ed03e2)) (q (w 0xd43598347004a 0x1aa40188331001e 0xd6018801f011a 0x83c1ca802f0825) (w 0xe7c3bb83a10476 0xd2401a804f06ee 0x8e05180310046 0xb72018c6c90da9))) (q (q (w 0xfcc05140358c56 0x19f436240238046 0x1d3c37340e18c0e 0x71601180a08277) (w 0x288a0f6c6c300ca 0x1b543998c21016e 0x1acc17e86e70453 0x28fc17a81111046)) (q (w 0x23bc1dc810b1156 0x1c1436580590c36 0x27c007855f0ac6 0x8a2134c1c503da) (w 0x1acc0ea86e70d26 0x42c13f848b0346 0x1642a5836f061a 0x11e43f988851166)))) (q (q (q (w 0xe7c1cb800f0abe 0xf441ea8391073a 0x27c38141d58fd2 0x5ac22b4229838a) (w 0x9a213fc1ef034a 0x7140f6809f03aa 0x17413f87f483ab 0x9fe1a38a7684d3)) (q (w 0x2a4387429b8772 0x27c30d837b075a 0x3c0ea83290f96 0x14dc3bb8265038a) (w 0x34c14d40a98452 0x754054883b0772 0x71402c81c5013e 0x11bc3f883ec8153))) (q (q (w 0x1c641abcb07061b 0x23bc17d810b0222 0x7541d6808d06ee 0x2a404f80590452) (w 0x1c43b4436f838a 0x1cb436a870f071e 0x23bc0858111160a 0x8a40ea83ad0d96)) (q (w 0x2a404f861b00b2 0x75438c836f038a 0xdec583846e80e3 0x2c1c1f640a9826e) (w 0x1ef4054837705f6 0xeb42ea85db0c02 0x271c39940a980b2 0x7ec054855d0daa))))) (q (q (q (q (w 0x19d2054c61b026e 0x276c608436f8742 0x1804309846b106e 0x15740888b0507da) (w 0x23bc1bb810b05f6 0xeb4046836f0d96 0x164038822903aa 0x2074017436f838a)) (q (w 0xbec1ab43918346 0x208c1bd85070722 0x68c134829b05ea 0x4dc05486b30c22) (w 0x8a40ea83ad011a 0x27c30d805900e2 0x50a054c36f038a 0xd1c36e855d167a))) (q (q (w 0x4de00783ad0662 0xdec0a1c2fb0619 0x100c09b837506f2 0xdbc02f80a905de) (w 0x7541d6808d00b2 0x1c411481c5001e 0x2b1a02fc1d50e32 0x17c0f640718836)) (q (w 0x2a61f286b680bf 0x1af209bc86b05b5 0xf5c4f586e3001e 0x10a42cb861d0b42) (w 0x109c0d784250dfe 0x37401541238246 0x162c2be80610202 0x17045ae81e08057)))) (q (q (q (w 0x169c2c286230056 0x13fc26a84d30bd6 0x7fc18d83c709fa 0xac053863e8057) (w 0xae0ff845f08da 0x16c4246826b02c5 0x2c03c81770aea 0x40c080806309fe)) (q (w 0x16842c6883303c2 0xac30e86170b86 0x17c257402b83fe 0xf742b84061927e) (w 0xed419f84b705f2 0x8341a24063841a 0x3761068a7c814f 0x233a0bbc22d1115))) (q (q (w 0x6bc1e983051126 0x71423988ce838b 0xd2c49141c5835e 0x7b604f829483ab) (w 0xa22114c4e51279 0x87c40f4269958a 0x18439b87e2843f 0x184204876e84d7)) (q (w 0x157c1b04295860e 0xe9214dc20d14d6 0x2aac274847705ea 0x8340f5833b04a2) (w 0x59c17383b70312 0x574555847683d7 0x83417a823b0306 0x7ac17383b70312)))))))) (q (q (q (q (q (q (w 0x28240f442518536 0xee457f83f904e6 0x2d415d81eb04a2 0xedc173820d02ce) (w 0xbcc24541eb8536 0x145c1df8aff0966 0x941e6804303a6 0xedc0c4820d03d6)) (q (w 0xe920c4c29b05ce 0xbe418283b90abe 0x7ae0c4820d016a 0x55c25983490935) (w 0x8ec2b1825189ea 0xbd405a851d02ce 0x13aa14dc20d03d6 0x2cac25982730992))) (q (q (w 0x13d4128815707ee 0xaec28e81670ac6 0x7ac1df82f5016a 0x7ae2af829b041a) (w 0x9460f580250799 0xbdc14dc5630915 0x7ac12884c50abe 0x5640e987b885cf)) (q (w 0x2bdc021430d841a 0x10e106854d061a 0x12cc0c8815915f9 0x64610680430642) (w 0x126428f815915f1 0xfcc1b081b50322 0xbe427183a50612 0x13142af8189041a)))) (q (q (q (w 0x62617381eb04a2 0x13142af82f30535 0x27920c8c1eb04a2 0x62410682f906be) (w 0x62617382510322 0x402047c08f16a1 0x1ab42fc41918eae 0x187401c808d0bba)) (q (w 0x8f458d88e311ee 0xbe20f5c38502d6 0x4e40b742518762 0xa6e46680fe8273) (w 0x1a4332811b0d31 0x46e05e829a80d3 0xb9e17c82bb1521 0xb9c27383430799))) (q (q (w 0x10a186c20d0766 0x5b211bc237077a 0x6cc11b849902b2 0xb9c17980b506b6) (w 0x5b610684eb0476 0xaec173823b07ed 0xd6c0eb816c846f 0x5b611b820d09c6)) (q (w 0x17b455182970cb5 0x144c03686ef05fa 0xb4402185ef0326 0x216c0c4849902ba) (w 0x1aa400786b3041a 0x78c3c283f08087 0x16ec07086b9008e 0x149c425825d0a26))))) (q (q (q (q (w 0x74c59581e902be 0x1e6c354804302b2 0x1acc271816d001e 0x279442d80170b06) (w 0x6b40da83cd06be 0xbdc01080250366 0x83411b80b5032e 0x2d427d830d0312)) (q (w 0x2ce2021c20d046e 0x98413d40b58cb2 0x17ec123416d84f2 0x6b63bb82e88327) (w 0xfd4027888b0cc1 0x27ea0e9c37906e2 0x5ec03f41d7860e 0x17742bf82dd05b6))) (q (q (w 0x10bc3e089c480ff 0x8de5b186b283d3 0x14fa123c32f0d65 0x6d42a940cb8196) (w 0x98616b853284bb 0x23aa13dc11f0b9d 0x109a168c0610aae 0xd1c069833d00be)) (q (w 0x19cc3bb88ee85af 0x1b9435385a3065e 0x68c35980ad001e 0x19bc0b0871c85cf) (w 0x4ac5998681104e 0xd9436786e10d12 0x6c06680ad001e 0xc2095c1a30d66)))) (q (q (q (w 0x1acc5c785d50b92 0x1a3c15586d48063 0xf401540318062 0x199437186990dbe) (w 0xdec3f480310057 0x4ac28e83750672 0x2b438183470a76 0x44c173801b0042)) (q (w 0xb5c13280cd001e 0x68c3598365030a 0xe4c1ba4031835e 0x9941a3801b0062) (w 0x1b54058832e8063 0x1acc34786a90cea 0x19fc0ce81148257 0x199437186990d8a))) (q (q (w 0x93c08980e10256 0x3c28e8a530606 0x146416b8365030a 0x99422a83930186) (w 0x29dc02d86b3084e 0xcbc25e412b868e 0x1a0c3c580b10556 0x44c550848f0e06)) (q (w 0x77a0b0c6b30e06 0x1cea0d1c2dd051a 0x4ae1a382c70256 0x116403681c9036d) (w 0xdcc0168323004e 0xd1c0278777035a 0xdc41bd8634835b 0xd940c283db0606)))))) (q (q (q (q (q (w 0x1b34350871a836f 0xd940c281b70176 0x227a05dc62b0d66 0x16c05d848b0a4a) (w 0x11340d6827f0072 0x8c1638365030a 0x8f40e8812b0852 0xd1c212842704ca)) (q (w 0x8e179800f05ae 0x57c3ac877f1015 0x18ac18183711196 0xe402d86b302c2) (w 0x13c1b28185001e 0x4ac163802304fe 0xd1c212823d03a2 0x1c52011c00f05ae))) (q (q (w 0x3940b986710246 0x1754393832d0ebe 0x13c3158035109e 0xd1c21284290072) (w 0xd8c2788a770d66 0x93c17c882301c2 0x61401184bb13a2 0x74409582c706ca)) (q (w 0x10942138265047a 0x8e00782d7068e 0x16c0b083031031 0x1fa4449827f009e) (w 0xb1c13280230886 0x3c1a38427084a 0x8e16b8365030a 0x8c00d83470e71)))) (q (q (q (w 0x82c1158082806b 0xdd41ae82f907ba 0x44c01a84491126 0x33400d8031119e) (w 0xd940c282d70046 0x2952011c00f068e 0xc1c03082cd079e 0x8a018c0230bfa)) (q (w 0x1aaa018c03100d6 0xd63748677065e 0x295c34e88750c65 0x3c1a386990d2e) (w 0x34c00d80ad0046 0x295c2e286328177 0x8c1a3832f0cc6 0xbf405d801b015a))) (q (q (w 0x171c2654123801e 0x85437186510a22 0x2e8c01e819d0b36 0x1b14332867f022a) (w 0xd417e80bb0246 0x3840188023068e 0x34c01080ad001e 0x19bc2bd8724806b)) (q (w 0x2dbc137853516e6 0x1164104837b1886 0x8c01a86b3103e 0x6c010800f0062) (w 0x14d403a4035802a 0x207c39c82f90c06 0x2b401183470eaa 0x288a01ec01b0042))))) (q (q (q (w 0x18cc367872503fa 0x14d4381887504de 0x6c05683470a6e 0xf435980310046) (w 0x21d43704035806a 0xd1c01a85350da2 0x44c00d800f0046 0x1a3a01ac00f01a6)) (q (w 0x1b9c33a86d5022e 0x1acc17e86a9001e 0xe4027805900b6 0xd413f800f0062) (w 0xf61a38778806b 0x29da03ac05f0909 0x3341a380bb80b6 0xc040e94115806a))) (w 0x1ce1a3807305e6 0x8bc7a106e1 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,18943669410329915909079727572120764447),(1,579425459553110007126321225760),(3,747804643539490373091471999016),(4,995415378846400626),(7,1581239),(12,131956831871073),(17,120410416275570),(20,1532079),(21,38884462611876740225243368082156937248),(23,126456119378017),(24,132505849684151),(26,9298145415279945375900),(27,131956832207031),(29,57124143269711187126960142),(30,1035948325181448334),(33,1058472920454709362),(34,1059731987518848873676346228762),(36,1974368),(47,14161666199),(48,127008090284239),(49,8892389116448727556210),(50,1302583),(52,105563720646689),(53,1884275),(55,6494010606653822582924),(56,121510397894859),(57,8855423561910573457565),(58,69521020086187672705810547),(62,1974396),(63,8782565628357388804040473824280608),(64,27506087995559712257204246),(65,76170591614823062464512032),(66,1044962120432017454),(67,1843324),(68,66498779238556251163148428),(71,27447779351),(82,4685689757393953241241532473016346),(83,1058472920723611762),(84,126458535764150),(85,16173719607),(87,1841989291971141638),(89,96768432914478),(90,15237492543926395592746),(91,119857236893723),(93,986402131405037722),(95,16108011617),(96,15772336283),(97,13960339627),(101,842273747042017394),(103,8080516178031825715357),(108,544759510679549847462653173908),(109,450590),(110,71032915266509249380204658),(112,1135012671697158205),(113,579393721486745410181135597585),(114,309519165923766780676683456544),(115,34155069282441135797829663),(116,94905288935630121780789279),(118,10551947470167238508575),(119,6775032974612055878588697816588302),(121,8892371076209278574706),(124,2072688),(126,224306882355276),(130,10671497271),(131,309512515282083774287235506190),(137,105563720744993),(138,9298145415279945375919),(139,7933032307882137796758),(140,3579078221848289452046),(141,27505276271257128777539606),(142,2535585955985303166299219354181646),(148,12886179873),(150,96722588789153246367678496),(151,1585390220311461920),(153,86745039536134485736423450),(154,37783211921946417352228890),(155,123624471534788698534379552),(156,968374535870193809),(157,86446239747655516996509718),(159,8523413693231168676015),(161,492729455333725819393146093590),(162,824257699667894444),(164,986406527706718322),(169,123709756727503),(170,222104838832168),(173,114363102126230),(179,1062978720179241074),(182,864791745044725910),(183,968374535937319057),(184,1581152),(187,8670983143871089336518),(190,127005875363889),(192,1013406134097363089),(193,8338910223695510675570),(194,102816619053134),(195,100949475383917387656323089),(196,1058472921126355058),(198,1843312),(199,43221496380180544797007894),(200,19647110820264355939172366),(201,1069686582993754852333218693134),(202,138553901154419),(205,32340684347767820887670790),(207,3910943956098768789544),(209,6491118808599484406086204083363854),(210,113811266068653),(211,1058442131310518414),(212,1139513522344231071),(213,11812519982),(215,120410953375858),(216,4206258514807447158802),(221,130868618266211813188427790),(223,16980426935),(224,710606902395427608525661249562),(226,1040455223679311986),(230,1139531115805499549),(231,102266662445171),(234,129207784669403),(235,8855477611153885683919),(237,1059696320886729280101571313679),(238,11142342363015744405542),(242,542281209391555010140188172302),(243,12886196257),(244,309514329630138468605683499040),(245,38385170492560083569136931201177870362),(246,986406528176349298),(259,129204428857489),(261,134154512908402),(262,129208120270962),(263,15705333875),(264,72846045561347634715918478),(268,940939013525822806082506416157),(269,8523229028602338467990),(270,113259361722383),(271,8523328116040612044942),(272,12322785372643577421855),(273,3579069212450011406342),(274,1080969475833340078),(275,118209782218911),(276,132506923581613),(278,1058469621383405766),(279,124808731189362),(280,1139545409791606890),(281,12986944727088460570656),(282,102816619585650),(283,1040432681274720302),(284,8670811987840037240947),(285,118211795902578),(286,1499200),(288,14508844018487257410486286),(289,1884353),(291,52590671500199523250290705),(292,114859759342597481028821024),(296,986406530055766216),(300,66498742218954119836770449),(302,1139539913844678770),(304,986391685038006431),(305,23878683261842879380979743),(306,120410819158130),(307,213858702843927),(308,105565532881071),(309,1040453024387555530),(310,1040449725315408022),(311,131956831314032),(312,279803768576604378913216659487),(314,15771983918),(317,3579060207453001343007),(322,76472638732920062094139546),(323,11142090152090762821673),(330,1040455223410811022),(331,581900130225930512271197724686),(332,842273745968218226),(333,18136064199188913963876374),(334,132506923425967),(335,990911227651121309),(343,1032479775902164654429017956383),(344,309519467786282299260091490318),(345,1139534415481356442),(349,1058472920589369458),(350,3874275662227241861164),(353,139100906021032),(355,986406529451376754),(357,1139531116678127770),(359,132503433502889),(360,8523377664983972364403),(361,4169432591649756012561),(363,14698537119),(364,2535585955985303143781221217329166),(368,1040432681274695731),(369,19647258394225192691089440),(370,15436898419),(373,1747449987975569480),(374,1017933926738837618),(375,123158188392481),(376,220457719136328),(382,1080969473349263407),(389,6125540257300004097690147737665578),(394,113259361591311),(395,911158025053400114022767263788),(398,8560329705974331482318),(399,1753281),(403,15938495839775165251601),(404,10671595665),(405,1017933926604423282),(411,309519165923789298674753200160),(415,1085496717980950733),(422,534855082268526168386226962446),(423,120408268603551),(424,10552217703737335218207),(425,1072111387911702669827462397966),(428,129205167079583),(432,138554237534383),(435,1135031365140103282),(438,12322780866295170981919),(453,1058448729051447410),(457,132505379938511),(458,8855477611153751400563),(460,69823546689005306452033650),(461,91277847339953085911261215),(465,37783101309046414865981457),(466,9298217486069867888754),(468,4868323061667661323153301014970508),(475,1058473471284658290),(477,986405979695562867),(479,124259109585010),(480,8265136746105329164432),(481,34155733468823776454246414),(482,990912328102273183),(484,3732416480631746550397719739105311),(489,986407080079966322),(491,15975173127648921772049),(495,990912328907784307),(497,1288112508703596558),(500,29319845736439718850330655),(517,1013431426891849943),(523,69520134538887693346340978),(524,8523364149785366085774),(526,121510196109427),(528,8523413677836462268531),(538,279803768576604364068803043350),(540,120407261962385),(541,37480131907821365445066780),(546,139103053766856),(549,121510733349021),(551,1040455772025577647),(553,38884462527692584542482336373040078880),(557,1414190210337841178),(558,12886392889),(559,12987016787981636993041),(564,309512515282083774287235506198),(575,292766964819157018),(576,8338914727845095194738),(578,8486340044054076768371),(579,837770147146154099),(584,11745411121),(585,1049459124130234482),(586,1135031363327901810),(590,2398328957001978265617),(591,34155991687204313848209440),(593,8043708259925788049435),(594,777458686794466667999950790679),(598,1085494518957400233),(600,104576031409769848825667615),(604,114852565031343941682167851),(607,13577312604387052888081),(608,1099002566443196530),(609,842274297670320242),(611,279805884528870633537433624608),(614,8338910223695779127410),(619,76170960554222431746990194),(620,1098993770350174322),(621,34155733486838173957218335),(622,8302021240799134081227),(623,37480722275694266527842348),(624,8302003222002040750194),(629,1017928976990388338),(630,1099007517198532722),(631,3579078226246335963158),(633,579412159856051367759137177626),(635,279798327561762288056119066655),(636,1860004240370647054),(640,986407080079573106),(641,95662813470735),(644,710632896440371636154793197594),(645,986406526230118514),(646,69823768099480934096117875),(647,4612203982417885093917),(650,8486484144393913065499),(653,1058470171675910303),(656,1058472919582482546),(657,581901340000777810079152406642),(662,968376736504078450),(663,986405980031377523),(664,990912328974811250),(665,103366643867762),(670,69823546729544850863652978),(671,842273747041992818),(672,1837531326975754294),(678,1058473471284396146),(679,846779546565034098),(682,1032495794575179479080858001434),(683,119861331779699),(685,765690009562390577),(693,26105495558),(694,32644945066125572801159182),(695,26373931014),(696,1058466873409724530),(697,213308745809960),(698,27179237382),(699,27447672838),(700,224853617901608),(703,3547451),(704,240188176272882659873069162527),(707,8486344547653704138866),(711,1581180),(712,34154552733070276633559054),(713,129208119681138),(714,3514653),(716,18777536180887004683810397234389057567),(719,113810192195741),(720,3547423),(722,1490974),(723,216059672625224),(724,1801502529956790326),(725,96217939026070),(726,3186983),(729,3350823),(730,3186987),(731,106692315775975039995224123),(734,8855477611151603654824),(735,3481903),(737,3547439),(740,3383611),(741,76170591763467142023053466),(742,13577312604388730609711),(744,1711498158918041660),(745,1067476819429982364),(750,3547457),(752,12765583798204147130397),(753,1819516928466272310),(754,16174759991),(755,222656742391880),(756,1017937225072656498),(760,120960977657970),(761,127005875372078),(762,8377382952218088548518203918508046),(763,3481935),(766,1753203),(770,138553499271261),(773,3514715),(774,1342132619454136363),(775,8265073695708465455137),(776,8670902060383414247575),(780,1080969475833340048),(783,1837521980254511180),(788,2974017),(796,37782326473739374294351901),(797,12987070831177367224352),(800,896306371543924372040243961903),(801,102266997989527),(804,34156139261156903793066016),(808,3416445),(810,279803768576604373966018437152),(812,3383659),(815,864786795631353905),(819,356564514415498565586216509472),(820,309519165923789306921090285597),(834,981870486714064929),(840,129205234262175),(841,85771571175457),(854,747675611052908593),(855,34155069282443883503108113),(858,132506252337323),(861,15436529779),(863,111225787599529898595065903),(875,8855365002463449587776),(877,842273747042107549),(885,123705729720470),(887,1080987069696835665),(890,123323420671523352985853984),(896,129207382007967),(899,93469629595694),(901,118207567044691),(904,1445738495661563930),(907,12322933991431280402446),(919,1058472918307430542),(923,14832836817),(925,1884374),(926,1884342),(927,3383583),(928,2629919),(930,1040432130646196270),(931,932341340938920081),(932,13577312604387119996975),(933,837755296960430113),(934,10551947470165694996502),(936,264946674421302480245042307086),(943,3383599),(944,1040449725315334286),(947,132503030833198),(949,13893165238),(953,94018982895770),(957,11806425149669892284448),(959,85766269542459),(964,103916131229862),(966,10551947470165694996494),(967,86441775180659589822799886),(968,1491031),(969,1753270),(971,1008911880251637793),(972,1013406134097330321),(973,968374535870169230),(977,1085494516071653521),(980,1288082823433150478),(981,24181431311140196295327758),(982,1085494516071407662),(985,1080990919330029743),(986,19647258394216945615552526),(987,1013428125940572305),(989,932341340871843994),(990,3514721),(997,123158188490785),(1000,3383643),(1003,3416379),(1006,123158188507169),(1009,1040449725382910154),(1012,123709286916303),(1026,864778549226750016),(1029,19647258394225192422604814),(1030,3383631),(1033,3416411),(1035,24181431293125797785845777),(1036,13960339654),(1038,1044962120432017583),(1039,1040432130981970062),(1040,1040443126635159694),(1044,19647110820264355939139598),(1048,72543814295617704243101838),(1049,3481969),(1051,1135030266030686301),(1053,1080987070167130256),(1055,19647110820272602746191886),(1057,37783211921949166198521888),(1061,138554908508349),(1063,19647258394225192691040270),(1067,15772434587),(1069,15772434575),(1076,72846045714492564115300508),(1077,1842040971433844776),(1079,1035946125889749142),(1082,1040449725315760270),(1093,123709622509772),(1094,100615380688935),(1097,123709890977992),(1109,123705729695889),(1110,9039899997201130422428),(1116,118211594494102),(1127,14765744338),(1129,986391685037965471),(1134,32342381650910976496230442),(1137,29319698112917294823981070),(1138,127008023118031),(1139,10551803340134145040406),(1141,1040449725517127830),(1143,13960339611),(1145,986376289995956366),(1147,29319698112917294823981078),(1148,13577312604388730871887),(1150,113810125045910),(1157,111611168940186),(1160,111225344855148633803726895),(1168,86441553765684210439553055),(1179,29319698112943135964528654),(1182,15839617250),(1187,13423141001),(1188,129204361674911),(1190,8117522243524672831628),(1197,4612208486017445355549),(1203,19647258430245742634549270),(1205,9298240006267967611082),(1209,111225787599529900205940815),(1210,120960976511003),(1213,12765709898993713274909),(1214,29319845722916825407553565),(1220,118761684885575),(1223,1085494518957662409),(1230,37783211944482009621430304),(1233,129207382007995),(1235,127008761258150),(1236,29319845722916825340444701),(1237,29319845686869884500394006),(1239,129205234262173),(1248,1085496717980852429),(1250,11806479192865622130720),(1251,11806479192865622065184),(1253,309514329630174497402702397472),(1254,109411734719749163661615131),(1259,1945599024791339022),(1261,932332544577454225),(1262,1044962122311327951),(1264,34156139337730741036646417),(1265,986399382491603098),(1268,1842034374364004401),(1270,34456489031063754745643026),(1272,129206576603278),(1285,87971601817742),(1286,1085494518219399313),(1287,1711489362825216060),(1295,11806479192865420779552),(1296,1747432393037717551),(1298,123709890822301),(1299,29319808829428677921341469),(1300,1441187618846318624),(1301,1819489987075645487),(1303,102816485294234),(1307,309514329630133965006056054801),(1310,1085463728604979342),(1317,1855536378965327904),(1323,19647258443765338347929626),(1328,96218408771726),(1331,1040432681274695830),(1334,32340979549718945017839630),(1336,67707557569739948162424879),(1337,1135039063399309484),(1338,1040455773166624934),(1339,986402131404865678),(1342,8523413693780991590574),(1344,164380478373928),(1345,72543814313632103021019278),(1350,1067464173972308110),(1355,1139531115805270173),(1358,129208053096635),(1362,13577312602188029493265),(1364,12987070831177165439005),(1367,12322934001327489499150),(1370,986391134678106271),(1378,12416573609),(1384,12322906976431257542726),(1385,12322906976431257542670),(1394,129207382007965),(1396,12987016787981905813536),(1401,131957033476281),(1410,15033114711),(1411,15034138713),(1419,3874275668825586860072),(1420,3874275668825586860071),(1421,12987016787981637378080),(1430,96218006151325),(1433,1058472370632253582),(1437,8265006124671691874448),(1442,1013431426757615773),(1445,119857237434461),(1454,197919140020263),(1456,111234162421339913628229664),(1458,8523238036351483216022),(1459,8523364137141049614495),(1465,128658296430698),(1466,264946977058585753522872246294),(1468,1491059),(1472,225322920576877649162462814222),(1473,1630414672786972714),(1478,139103993290895),(1479,11806425149670160719904),(1481,23878056036510077672480790),(1493,1824026575072108616),(1499,12987034802380415344672),(1509,15053002578592818323462),(1510,62871485216827956612153484),(1514,13577312602188029632529),(1523,11142306355109513519118),(1524,309514329630174494103362068497),(1528,127558852329543),(1529,76169411027718040785748122),(1531,96768164479022),(1537,10551893420373096783894),(1538,10551929466763308433439),(1539,824254950418817166),(1541,23878683284360327426474001),(1542,129758144454826),(1543,7600923328665922953231),(1544,9298140877039728304144),(1552,128655344123947),(1554,98967926169768),(1555,10551803340134145040398),(1556,128655343083563),(1565,102260688543771),(1566,119859249930267),(1573,138548934877277),(1590,179775788908616)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546962 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48e011807500e5 0xf402c80a30909 0x8a01ec0230246 0x9340e741238bfa) (w 0x2bcc0a6827701ea 0x1fa402f820f13ba 0x4c02c83cf15ca 0x9ac3f18073009e)) (q (w 0xf4091887500c2 0xd1c01a80cd022a 0xd60188023001e 0x1994015838f0dbd) (w 0xac07281948057 0xa945b9826f0d66 0x13c00e860f0542 0xb5c0078a7702a6))) (q (q (w 0x9ac54e80310852 0xd1c21280230a5e 0x35c05d803501ae 0x1aa015c347006a) (w 0x14bc06b842504d6 0x45a018c023068e 0xb2c02f8445050a 0xd1c1dd8427084a)) (q (w 0xfd201ac02b0046 0x11141808377064a 0x1d420f403d883a 0x8c1a38875007a) (w 0xd400d80310056 0x1aa015c0230bfa 0x16c53b8021103e 0x8e1a380230056)))) (q (q (q (w 0xb1c212826b0d75 0x2a2015c023068e 0xc61a384270046 0x8c018876b0731) (w 0xae1a3802b0776 0x1e4a018c0230e79 0xd1c011801b10ea 0x108a011c0310056)) (q (w 0x134c58b402b835e 0xc627f84fd02fe 0xd60bd81b913d9 0x303201ec38503c9) (w 0x154453940738366 0xd2c0698057151a 0xaf2039c70100e6 0xb7c58d82450632))) (q (q (w 0x1d62ea861305ba 0xea054c21b14cd 0x10b4111403b811a 0xccc63640bb8122) (w 0x20341b5836905fe 0x24405d846d0c26 0x101c20285a10206 0x137c47c40bb870a)) (q (w 0x39610182010952 0x13fc27e81c700e9 0x1cfc2ea80e505ba 0x10bc20886230202) (w 0x2b4c119846d0b4e 0x17ec30e863f06d2 0xe1420384050176 0x1ed40e185488177))))) (q (q (q (q (w 0x1754124886b02aa 0x40c2cd86510e7e 0x3d60078b7881cb 0x3c361811f01b5) (w 0x95c125820a822b 0x45608a8718822f 0x47e2048b451299 0x278a08ac5670229)) (q (w 0x155c1fd41238682 0x3044336412b87f2 0x1b8c1c48750829b 0x1b1433286e50dba) (w 0x54e17e8039100a 0x1a4c33281270cfd 0x586241836682ab 0x30920b9c1150fb9))) (q (q (w 0x62e0f781f10316 0x3c412c83d5119d 0x110c0668069005a 0x44c0b981150222) (w 0x10e43494069822a 0x10e433240f18222 0x454078867f024e 0x242c21240f18222)) (q (w 0x44406980f10886 0x44421c82ee81e3 0x1a603480f1022a 0xbbc19481150f95) (w 0x552093c11501e3 0x4c433a4173822a 0xb941c482968263 0x303c00f81530a1a)))) (q (q (q (w 0x1acc32f80090db2 0x1b94596859f1416 0x289408881150cca 0x158c23d81730262) (w 0x47a0a9c1111116 0x114423d80c50066 0xce0b981530222 0x4c23a85630751)) (q (w 0x444062859f1416 0x49c03481730066 0x5bc08286c28027 0x1a603286c28067) (w 0x4e00981110065 0x4c019c11503cd 0x42404f80688027 0xcc088801301a2))) (q (q (w 0xce0bd82868027 0x1bd2034c2a905b9 0x17543098a290af2 0x1ed439f81f503ee) (w 0xab404a8047180a 0x45621085bc820b 0x24da08fc18b14cd 0x1fa093c3e707d6)) (q (w 0x294359415383ea 0x5ac054811e82df 0xe451e8314823f 0x157408e873282e7) (w 0xd940b58173023b 0x1acc023811c832b 0x1c643ee86d5032a 0x3ec3738b790e1e)))))) (q (q (q (q (q (w 0x65601c811e823b 0x83402186430929 0x3cc22789a70612 0x6420d6c20d02d6) (w 0x2dd20dbc27d0922 0x28f40468671029a 0x6dc01c803f023e 0x5ac11e80f3035a)) (q (w 0x157461d86d50d86 0xfe2f2811d06ca 0x53637382b10e65 0x6de02386d50e32) (w 0x6da0e1c0010e51 0x47401f86b30aba 0xfe38780fb0fba 0x5cc04684910f69))) (q (q (w 0x17f208ec16b014a 0x23405241738026 0xfe2b1803e836f 0x11a4074827d05c1) (w 0x6dc3a6859b0fae 0x1c0a0dbc0bd055a 0x276046809d0086 0x17f201fc03f0ded)) (q (w 0x1ef40ed41c794ea 0xff435982d90c76 0x18405e81b7055a 0x1b9c38c86d50e66) (w 0x157401f81c98bfa 0x23da0e7cb790ac6 0x7461fe87190126 0x57208dc0950235)))) (q (q (q (w 0x8341a481830a42 0x12b44e082bb00c2 0x16c10f41d3841a 0x23dc538845280b7) (w 0xe4c11d88eb011a 0x3ec472837b0742 0x76e03083fd017a 0x1ba43328be90dbd)) (q (w 0x158c47281db0742 0xc1c1fe805b0d66 0x157401f81d300c2 0x1cca0edc6d5039e) (w 0x7c611e81ef836e 0x67439982ad0235 0x7c435987290dce 0x74c36a81db0e06))) (q (q (w 0x46e0e7855d007e 0x23447b84690e35 0xe4c11d845d11d6 0x1841fe88e506f6) (w 0x1b543738563017a 0x46c01f855d039e 0xfc08d8792807f 0x16e183805a807f)) (q (w 0x12201fc03f0e1d 0xfe373803f024a 0xc5439680bb11c5 0x2f424485fd07c2) (w 0x12638c86f70dde 0x454107804d0e5d 0x77c0de80748177 0x166441985bf09fe))))) (q (q (q (q (w 0x167439f838503fa 0x1acc02389210e5a 0x1c6437b84890176 0xfc36a870f0092) (w 0xc4c15e404996f2 0xaa4153883317aa 0x205c357859d0322 0x19d43c682050712)) (q (w 0x4b208dc0bd062a 0x1acc15689210e82 0x1cb42af81ef0e66 0x12401f86d50dee) (w 0x238a024c70f16f2 0x19d4418838f0072 0x1cba092c3fd0e32 0x10ac26f41cf80aa))) (q (q (w 0x187431f846b062e 0x7f447181bb071a 0x7be1a4887483b7 0x17540ed82a70259) (w 0x2e040c8873f0332 0x7f40f780390f1a 0x12d409281cf0d66 0x7241fe820f0a86)) (q (w 0x1841838395017a 0x17f4396870f0e32 0x1b54024803f0912 0x1cfc1a8811e8333) (w 0xb7c0c885d50072 0x8b410741c9817a 0x18418383951116 0xfc0cc81cf8bfa)))) (q (q (q (w 0xc1c0bb40498092 0x1245bc417780c2 0x9a2024c6e702e6 0x6663598a670152) (w 0x13fa0edc03f0e59 0x150203ac38500ea 0xa9c03a89e90c3e 0x20cc2ea812d0552)) (q (w 0x23dc2ce873f085a 0x97c244874d1356 0x1aca0f8c385017a 0xcd400087ab032a) (w 0x605e825f0912 0x11c0cac11f0d65 0x10c38181270072 0x7c404680010e52))) (q (q (w 0x1b5437b8719070a 0x6cc42d80268003 0x20442b8331005a 0x9e10684eb075a) (w 0x1ca4258898915a1 0x204c2fb868f004e 0x166c2ce843107fa 0x1c643a689ab11ee)) (q (w 0x9e36a80bd0f26 0x184c56883111635 0x12c430487d10bee 0x15dc17585ff075e) (w 0xcd42c0842b04ce 0x27404d80970e52 0x46c07386b3004e 0xe143c884890d86))))))) (q (q (q (q (q (q (w 0x436a86f70e32 0x9e10687b28003 0x1aca000c0010e1d 0x1240004081804e) (w 0x6dc043400183b6 0x1aca04bc6d50002 0x62424480970386 0x1b5412f80490002)) (q (w 0xab42af86f8812f 0x2340ce81988137 0x1cfc2e4874d0526 0x1bcc04d812d0baa) (w 0x3ec04b86c70946 0x124000818903b6 0x4cc04340978e1e 0x1b0c076809b8d86))) (q (q (w 0x25c38786d5017a 0xdec40c40018002 0x65c2678166812f 0xaa4153830b062e) (w 0x16fc2ea812d0ef6 0x12242ce873f1066 0x1c0a04ec1fd04be 0x4ec0468043012a)) (q (w 0x1c6401386b3013a 0xfc024872d0daa 0x75c030409581f6 0x7242008030813b) (w 0x1224102838f08be 0x1cfc309859d1066 0x47a018c3e90856 0x3b602a80a38146)))) (q (q (q (w 0x16c38180310cea 0x1dea018c72901f6 0x1acc61081fd0616 0x4b415482a70062) (w 0x167439f85bf0baa 0x131a018c25f0912 0xbac2b9838d094e 0x295c2b582a9054e)) (q (w 0xf9c1f4809903fa 0x47c38186b31842 0x23401c80050ec2 0x1c64018813b0f1e) (w 0x439686d5017a 0x1604a80fb007e 0x3082018c2ad010d 0xa4c01c808d023e))) (q (q (w 0x17243c6874d012b 0xc409685d50e7e 0x62439686d5017a 0x1c3c024803f000a) (w 0xfe02a8418800b 0x23941bd81d10d85 0x1c3c05e879300c2 0x117408380868093)) (q (w 0x1b5402482950072 0x14000870f0f26 0x3ec0f340018dce 0x7f41cd40018002) (w 0x4c3c940058d66 0xaac08e82468093 0xf5c35940558162 0x12ac182861d103a))))) (q (q (q (q (w 0x2b94214844b08da 0x1c641c380550d1e 0x17f437b86750daa 0x174426540558002) (w 0xdf421b846c8133 0x3f607e86f4820f 0x46e08382810af2 0x7dc0fa8733138a)) (q (w 0x175430981a30aba 0x1acc2ce873f0b7e 0x58c515880a823f 0x1bd2099c2830502) (w 0x176c3de81070446 0x15d42d78133138a 0xab4048808f0ade 0x47c081855d0e66))) (q (q (w 0x1bdc12f84890172 0x46a05cc7a30d66 0x271c4e281f703ea 0x1754309855d0e66) (w 0x1bdc05c81010e7e 0x1acc02387a30d66 0x1bdc36a87190f46 0x5f43da405580aa)) (q (w 0x2e618a8733055a 0x1d202ac05516f1 0x113457240758c6e 0x116a08fc2ab0d1e) (w 0xd5426f843b0162 0x2ba458d8319078e 0x172441987bd09fe 0x19242ea85d90bb6)))) (q (q (q (w 0x12d4207811f025a 0x47e39683850a86 0x81435980bb0ce9 0x4396811f03fa) (w 0x1bdc5bc86d500aa 0x2ec02a85688177 0x2ee08a86b280ab 0x2aba02ac0550e31)) (q (w 0xa5c0dd83310bf6 0xb45e6411f83fa 0xd2c42d86750b96 0x57c40581f303f6) (w 0x12ac4d383b7063a 0x12b419f832b05f2 0xb62ae8063041a 0x1acc15680470182))) (q (q (w 0x18c2ae81ad0e66 0x1e4c02a80010daa 0x18e02a800100c6 0x11c3968385023d) (w 0x15410680270d66 0x1a403a402780c6 0x12043c940638baa 0x834000802700d3)) (q (w 0x124a013c71900aa 0xbb4139854d10ae 0x1bda02ac20d0086 0x1b9c0008023004e) (w 0x2c4388812c804f 0xc1434780e107f2 0x444984430882 0x1cfc61340758daa)))))) (q (q (q (q (q (w 0x1acc09680470baa 0x6c347881f0556 0x1d42128ae50042 0x4013834b0daa) (w 0x175402384f88043 0xab4052812d0d66 0x107c39980ad07de 0x84205855f084a)) (q (w 0x1b541a585630e5a 0x17f400080270dee 0x158c013402196f2 0x25ac03883a480eb) (w 0x157c0ea820d087a 0x4013805500ea 0x8340348021041a 0x401180010042))) (q (q (w 0x3ec3ee80218dce 0x44c2218ae4804f 0x407d8021004e 0x9e4c785fc8043) (w 0x4d202ac20f088a 0x2c4288811d1842 0x3ec399868f0106 0x1b5402a80e100d3)) (q (w 0x15621480210002 0x704613844f0a05 0x1c6434783050162 0x1cca038c5fd0dee) (w 0x1a3c1c284450cd2 0x1cb403887190e52 0x83c02a86d50dee 0x2de400084290042)))) (q (q (q (w 0x84107802680ab 0xcdc22786b2804f 0x1c643948733060a 0x1b5410785fd0e5a) (w 0x1134225802716f2 0x1f74010800100aa 0x312c38c402781f6 0x1b542ae80e100d2)) (q (w 0x263c1ef40558042 0x48c128406985ea 0x1542fe80cd0846 0x40348001004e) (w 0x2de40138021041e 0x309c04a88e6804f 0x4b42ea873f0b92 0x15636a80b10556))) (q (q (w 0x7f4031875f03bd 0x1c643968c21008e 0x1a635986f70daa 0x841078489022a) (w 0x3ec3ee8b79004e 0x8c00040278dce 0x17f2013c02700e3 0xe1c0f24075872a)) (q (w 0x20e37b8675062a 0x2eac2a38bb705e1 0x187432b85a90bc6 0xe041be81f500fe) (w 0x308402381e5109e 0xab404187a30d66 0x1c0c0d7855d0e66 0x97c38c86d50912))))) (q (q (q (q (w 0xe1c09340958dee 0x1e8c33a83150172 0x392052c6f70daa 0xffc233861f0bce) (w 0x41c1c0810507ce 0x7dc03f861d0326 0x3084023884f03ea 0x1ccc05282ad0d66)) (q (w 0x1bdc12f86d50aba 0x1f740008027012a 0x1fe010871901f6 0x109409683311399) (w 0x184c05685dd0cb2 0x2c1c58d81eb0c3a 0x1ecc226847d0be2 0x1a402a868f0ad2))) (q (q (w 0x122437b807f0e5a 0x3ec3ee80270002 0x8439487190daa 0x1b0a02ac0010046) (w 0x11fa034c0550bca 0x1b5434780b10556 0x16dc399407f8d86 0x17c4214844d15d2)) (q (w 0x1c6436a879300fe 0x1a439686f70e52 0x3ec3ee80270002 0x401180550042) (w 0x13602680a2804f 0x213a013c0270dcd 0x308402381fd0062 0x158c39681150d66)))) (q (q (q (w 0x9c10786f70daa 0x9a018c6e70042 0x157c01340558ac6 0x10fc205853c80d3) (w 0x134002407f887a 0x1d7c41984bf0cea 0x4b426885d50bb2 0x1cb439982ad0e52)) (q (w 0x1a40e286f70daa 0xc4013802100aa 0x1637380fb0002 0x7f42b6897514d9) (w 0x13426886b3008e 0x1cb433a8729055a 0x3ec39986f70daa 0x158c00981210886))) (q (q (w 0x9c00281130abe 0x1b9c01080fb0002 0x865bc800580e2 0x2b404d809301fd) (w 0x1b54361807f0056 0x8400280270f26 0x14c2000c6e70002 0x124000402189ba)) (q (w 0x160358001800a 0x439981bf0e79 0xe07d8002804f 0xc6396803d0e31) (w 0xc543598217040d 0x158c38c814d008e 0x1361b2870f0a86 0x8fc1008203033d)))))))) (q (q (q (q (q (q (q (w 0x175407489c7171e 0xa6c2cd873f0fae 0x2f415684690e9a 0x9540a380d880ab) (w 0x25ec1e4868f04a6 0x6cc0ae83ad0ab6 0x114603886f0c16 0x248401c86b3034e)) (q (w 0x15404685090202 0x1cb401b86af0cea 0x12d400080fb009a 0x1c3c05e8027055a) (w 0x141b280090daa 0x271c03d80348013 0x17540748293138a 0xab42cd873f0fae))) (q (q (w 0xdec4774035817a 0xabc017861508da 0x1c3c2a187190c0a 0x1b541568563005f) (w 0x1a627089f0809b 0xd40808039005e 0x1343968055011a 0x1425a80090dee)) (q (w 0x1c3c05e873d04be 0x401386d5055a 0x1b52004c0010e76 0x1400480010006) (w 0x1cf2001c0010e76 0x582001c0030002 0xac34784470696 0x1cec05681af058e)))) (q (q (q (w 0x142a180010162 0x2601386d50006 0x271c0bd81b90235 0xa6c39f85d50c26) (w 0xae15680ff12ce 0xd94015808d10dd 0x8c37b402b835e 0x283c2b8402b8056)) (q (w 0xbb410584830a4e 0x1f5c32882910456 0xd94437402f835e 0xd401086f6806b) (w 0x3fc04685010816 0xac38c802f0b36 0x2439d81af055a 0x9c00280010daa))) (q (q (w 0x1c2c31d40038006 0x1cfc4098613082a 0x148a002c42f0b36 0x1b9a004c1af1172) (w 0x4c39d40038006 0x600080030043 0x203430e85a101dd 0x25ac21240038c26)) (q (w 0x10cc2888638804f 0x1584302402b92b6 0x24c38c83851356 0x179437b872d187a) (w 0x10bc2c7402f8ace 0x13600786c2806b 0x84c0a4402f805e 0x3c3c981af0106))))) (q (q (q (q (w 0x1562b3802f0e32 0x2ac3c981af0061 0x15435980470daa 0xbc29c8567001e) (w 0xbe00786c30dee 0x1841fe803508d5 0xd6011802e8063 0x15fc35984a50e99)) (q (w 0x49430e803f0b42 0x18407d84650062 0x1ca4396870f060e 0x5c4007809d041a) (w 0xc7c02685e5187a 0x1b5401780f5006a 0x57c2508bf0805f 0xc60f08aa50e2e))) (q (q (w 0x1cf40078049005d 0x3c36180db001e 0x7fc0208be6805f 0x184391403585a6) (w 0x174108403f87fa 0xfc58340558d66 0x1b5410c8732807f 0x1ee0b286b280e3)) (q (w 0x1aca03fc16b0d65 0x144359405780ae 0x17602e86b280a3 0x105a041c9490d65) (w 0x76453e409583b2 0x27656286b28137 0x1aca051c7990d65 0x1ecc35940a596ce)))) (q (q (q (w 0x2c614e86b28157 0x1aca05cc2cf0d65 0x1eec35940bd86c2 0x3360ec82248183) (w 0x1aca06cc7470d65 0x184435940e5828a 0x3be0ec858681d3 0x1aca07fc1d909e5)) (q (w 0x2cb43594105827e 0x4560c086b28227 0x1aca014c0290d65 0x69435940f381e6) (w 0x47e2d586b2823b 0x372090ca610d65 0x1cc35940dd83b2 0x48e0c586b280e7))) (q (q (w 0x1aca054c0a90d65 0x16c35941259042 0x49e1a786b280b7 0x2cca076c0ed0d65) (w 0x143c015412d80b2 0xd2c06980268057 0x4ce02882ee804f 0x4d626882b7062d)) (q (w 0x36e017800101b5 0x601780010d51 0x65201bc0370e79 0x402e8b7901d2) (w 0x4ee06d86c281d3 0x1ef4147846f0d99 0xb742ea85db0b92 0x8dc07b822b054a)))))) (q (q (q (q (q (w 0x186441d81230116 0xdec033814f1506 0x30c06081f3160e 0x2fdc04f8197002e) (w 0x6543a28121024a 0x17409d807f047a 0x19e01780370002 0x1e5a045c11d01c9)) (q (w 0x36c361801301da 0x4840604013805e 0x1fc009813301cb 0x19c08886c3006e) (w 0x56a009c0db005e 0x439d809f09c2 0xde009813b00d6 0x302033c20f0175))) (q (q (w 0x1c1c09080c308f2 0x4ec03f800100ba 0x392009c0370026 0x36459d403780ba) (w 0x17404f810d0f36 0x5743b3808a8177 0x60a045c0130172 0x158c011808b0176)) (q (w 0x4c01780b10906 0x22e09d806b0002 0x83c0e340b181d2 0x22c09d807f0162) (w 0x10a43de812e8163 0x15416f80890bb6 0x7cc1c98789160e 0x48c35a80170182)))) (q (q (q (w 0x4845fb812506ea 0x16c000805d0e0e 0x3cc13e807f047a 0x4ec009808b0162) (w 0x1fc01b80008027 0x4c36181110116 0xbc373401381b6 0x4b404f8068806f)) (q (w 0x1cf400080190e32 0x156000805900d6 0x2b4062877f14ad 0x7f40ce809f11fa) (w 0x439686d50e76 0x15439e80370e52 0x43202ac0210026 0x56c062856310d2))) (q (q (w 0x1cec04f88fd00b2 0x439e8055005e 0x2de406e879280ab 0x23f202cc0550026) (w 0x8c4276805f10ae 0x12d4017820d0ad2 0x19d202dc00100aa 0x14c1fe8353064e)) (q (w 0x7bc030809f0072 0x1cb42fe81fd0e32 0xbc02c805b0dce 0x14e00080550026) (w 0x402a809f04d9 0x15405381d280b7 0x17402d85fc80bb 0xb42029c05300b2))))) (q (q (q (q (w 0x1542fe809f0046 0xfa02cc0010276 0xc2a02dc0550912 0x17742e1877b1452) (w 0x117c4f0861d09aa 0x7f406289db0cea 0x1c3c02d8a270d1e 0x36c39681fd0046)) (q (w 0x1b9c36a87190912 0x1ca40098c29005e 0x17602980550002 0x272c02fc1530c39) (w 0x1c3c156805b0c76 0x1742ae80230e66 0x1c6436a86e71852 0x36c017805300b2))) (q (q (w 0x29c0c440538026 0x14c02a81770bfa 0x19645c1837480ab 0x19242ea803906f6) (w 0xab426889c7109e 0x1cb40fe855f0e66 0x15461485630e52 0xbc02986d50dce)) (q (w 0x5cc0c440138026 0xbc2cf812880a7 0x4e00981110002 0x121a02ac2450269) (w 0x17f400c809f00fe 0x16638c800116f2 0x16e0698b8d0f35 0x121c09584970a35)))) (q (q (q (w 0xbc2b4805b013e 0x121a02dc0010276 0x16c61481dd02be 0x1b540fe80630ebe) (w 0x1bdc373806b0a6a 0x27c0098059005e 0x275a02cc13b0002 0x1642fe405b86a6)) (q (w 0x12c17e835280b3 0x1cb202ec09f0072 0x47a02cc71900b2 0x15c0ca4069813e) (w 0x4ec04f80190113 0x22e39d80198002 0x1a3c21489a90da9 0x184a053ca97084a))) (q (q (w 0x1c3c58d8729016a 0x65c58280a70dee 0x1d1409281210d5a 0xdc055847d00ae) (w 0x403f80190e06 0x164045813b0102 0x6601785690026 0x127a045c0130ded)) (q (w 0x1c0ee803302f2 0x30a403185b30ebe 0x22c1c286d50a82 0x7f409d809f0086) (w 0x16400080db006e 0xf8405f84890032 0xce025810e800f 0x65c0ce81670e51))))))) (q (q (q (q (q (q (w 0x91415484cf0616 0x170c4198b8f1222 0x1b5430e86170bba 0x22c58286551636) (w 0x2fc244805901b6 0xdc0fe80070e06 0xca003c72d0032 0x1c38c401981a6)) (q (w 0x271c3148640800f 0x27c437403383fa 0x4c06d86c3035e 0x166000806b0e76) (w 0xa22031c13d0225 0x1ec05982770c32 0x20c13a80bd045e 0xbc2af886f00ae))) (q (q (w 0x15e04f80a30026 0x1ee3948667010d 0x1b5404f80a300ae 0x1bdc39d86e70e5a) (w 0x1c009802f0e7a 0x10e202bc00100d6 0x120c2f440a38282 0x27c28080090812)) (q (w 0x7c2124009835e 0x4f422180c911e6 0x1c09e8226814f 0x2ae000873d0e76) (w 0x202a01ac0350ce9 0x14540208291111a 0x1d7c2e480350cde 0x2ac3bf8b8f0baa)))) (q (q (q (w 0x27c00481fd0f6e 0x1bdc373872d0daa 0x1c017806b0e76 0x1cf400080570026) (w 0xd602881208013 0x2403f8007022a 0x6242af802680a3 0x9e0048007041a)) (q (w 0x27c15580b702dd 0x17f436a868f00e6 0x18c004823d00ce 0x38a02bc0070002) (w 0x1b5433a87330712 0x15c040855f0dee 0x4c09d823d00a2 0x1cb40008009000e))) (q (q (w 0x4e4038868e80a3 0x87401840578146 0x194441980570cea 0x1d7c2e4880d0fa2) (w 0x271c2ea85d70bb2 0x1bdc0fe813b0e66 0x157c36a85fd0026 0x1440008037004e)) (q (w 0x21a004c0070012 0x1bdc38787290066 0xdc36a80130146 0x2400380510002) (w 0x9c03d86f6804f 0x4c01b86d50012 0x1ba2003c72d000e 0x1b6433286e30746))))) (q (q (q (q (w 0x26009802f0d8a 0x9e003802f05dd 0x1f2a018c021000d 0x1c0008329005e) (w 0x45403f80348067 0xcc0518052806b 0x14600380010062 0x3fa029c173000d)) (q (w 0x1bdc39980b71696 0x1d2c342855f01c2 0x28c01a8051006e 0x4c01783290066) (w 0x1c36180310002 0x9e013803381b6 0xd611e80630d25 0x22028c0a70311))) (q (q (w 0xbc0aa80510abe 0xd40298131000e 0x40188033004e 0x1cb406d80070d86) (w 0x3f2004c563000f 0x15740034027820e 0x1fc04180008063 0x29405482888067)) (q (w 0x83c2568105013e 0x4c0178b790066 0xce003806b0002 0x2de42fe809f0031) (w 0x27c24340358002 0x7ec40585fd02be 0x1ccc33a821d055a 0x157401b80130daa)))) (q (q (q (w 0xd40008b79000e 0xac03e40358066 0x1c36a870f0d1e 0xae0008329006a) (w 0x1040fd838700b5 0x4ac17d805a8083 0x87404f81fb070e 0xdc2fe86f70cea)) (q (w 0x2de401a80330026 0x158c38c802b0002 0xbba015c173000e 0x4194802f0012) (w 0xce04f850a8013 0x201ac3290001 0x28dc387405180d2 0x1bdc01886750e66))) (q (q (w 0x1b5401786e70026 0x16439d80510652 0x6c2028c73d0002 0x11b431d80770702) (w 0x1ef406f85e10466 0x2dc02285950c16 0x20dc399868f0e1e 0x1c64028877f0062)) (q (w 0x1b9c36a873b013e 0x4c01780590dee 0x158c000873d0056 0x53c0934031800e) (w 0x4003802f0f5a 0x215c1a585ca808b 0x13940c1815c80a3 0x12b442d893d0f36)))))) (q (q (q (q (q (w 0xac003820d0b26 0xeb40a140538002 0x141408b8387010a 0x2741448675011a) (w 0x3cc3d680890be6 0x1c018802b005e 0xb461440578002 0xca433a821d1816)) (q (w 0x1c640648b0700ae 0x1b9c15680130dee 0x1ccc36a802f0e06 0xc4015855d03da) (w 0xb6000813b000e 0x1574106833f00a1 0x2aa402f897c80a3 0x312c0288c29160e))) (q (q (w 0xab401680450d1e 0x1c6439986d50dce 0x157406d802f03da 0x4ec00380310056) (w 0xe1c0f4402d8002 0x1ccc38786d50cea 0x8f413e87190dee 0xac2ae801301e6)) (q (w 0xb401a80070062 0x28dc36a402b8276 0x1ccc38786750e32 0xac01b80130dee) (w 0xb4003855d006a 0x2c1c513868e8027 0x27c0f9870f0daa 0x1fc04481ab0e32)))) (q (q (q (w 0x3fa000c001047a 0x22c36a870f016e 0x38441b800100a6 0x4ec2ae802d0026) (w 0x158c0038031005e 0x1f2c0048001800e 0x1c2b18001005e 0x2003c28b0003)) (q (w 0x6d400040098582 0xae06b80008027 0x2016c0d50001 0x31c000402f81a2) (w 0xd615f80008063 0x201bc2a10001 0xa8c00040458592 0x14e00381a080a3))) (q (q (w 0x202bc2350001 0xe2c0004059858a 0x17e4d1800080b7 0x2031c9af0001) (w 0x13040004067812a 0x1c6261800080d3 0x2039c4d70001 0x2d94000407789b2)) (q (w 0x1f6299800080f7 0x203fcbf30001 0xd6400040818a7e 0x21614f80008107) (w 0x2043c0cf0001 0x6a40004089878a 0x2562a780008117 0x204ec2390001))))) (q (q (q (q (w 0x1a4400040a38db6 0x29e0c28000814b 0x2054c2c30001 0x234c00040ab8532) (w 0x2ce07780008163 0x205ac25d0001 0x14b400040b7899a 0x2ee51780008173)) (q (w 0x2014c0290001 0x98400040bd956a 0x1e003860c817f 0x2060c0cb0001) (w 0x240ae4001839a 0x10bc525400980b2 0x6f4540800680b3 0x12843af85f4800f))) (q (q (w 0x7f43bd849f0baa 0x1e00383168187 0x14a062c6d704f5 0x16c42dc816302a2) (w 0x31e27b85910aea 0x17a064c19b03c5 0xe140018ae90852 0x2bc1878bca8007)) (q (w 0xcc4000868f081a 0xf0c13888e3001a 0xec400183fd086a 0x12240148385007a) (w 0x1c6401480470e06 0x629b872d0dee 0x464347804500c5 0x1bdc02383850e1e)))) (q (q (q (w 0x1cb400087190052 0x65bc800f0ad2 0x1a001c23d16f1 0x20a415a82b702ea) (w 0x18fc3da8b930482 0x1e02381fd0376 0x20fc03c800b018d 0x360fe80470322)) (q (w 0x202c05182b90d1d 0x9f413c815f02d2 0x1ccc003808d001a 0x122425a825f03fa) (w 0x1bdc39680470026 0x42af80290006 0x603586a916f2 0x134c0bf8319162d))) (q (q (w 0x11b43a484ff078e 0x187431f80c308de 0x1ca438c81bb070a 0x1bdc24481fd008e) (w 0xa45bc823d00d6 0x1642003c72d0002 0x360fe880b00aa 0xf62d083e306a5)) (q (w 0x189c294886b0a89 0xdfc5ae81791632 0x1afc00685cd0706 0x1ca42af873309a2) (w 0x11c01e863f0cae 0x122400186f703fa 0x1c000802916f2 0x6354872d00d6))))))))) (q (q (q (q (q (q (q (w 0x7d40fb811b026d 0xe2ea8613004e 0x28842d681630191 0xa0450f400783ee) (w 0x9c30e85dd000e 0x300c03c8091011e 0x11c001873f0202 0x28aa003c0030ebe)) (q (w 0xc373400d8aea 0x1cfc2ae8733001e 0xadc0ba811a804f 0xb7c16e81e1008b) (w 0x16fc2ea8613004e 0x3c373859d0e7e 0x78a013c55d0e66 0x342da800b00a6))) (q (q (w 0x2e0fa80791442 0x36214805f0c09 0x1ec13c84970451 0x210c1fe827d07f2) (w 0x14e29582b5133a 0x2e005875f0005 0xdc19882a50131 0xfe417d801306da)) (q (w 0x187432b846b07fa 0x14c005803d0bf6 0x40404680ad001a 0x11c25a80271806) (w 0x3c37385fd0052 0x2e2ae87330e32 0x1e244825f000d 0x1ccc38c800f0dce)))) (q (q (q (w 0x400587290aba 0x20a2006c02916f2 0x345c987b5008a 0x11c081873f0c26) (w 0x1c6400786e70052 0x2de4000855d0e66 0x20341fe8058801b 0x11c19a836d069a)) (q (w 0x10940128086804f 0x1c642148c4b0c0a 0x1c640038028806f 0x213a003c7290e66) (w 0x278c34782b90972 0x9c1b6870f0662 0x11ac1fe83f905f6 0x17ec3998719006e))) (q (q (w 0x11c01e86570c3a 0x404002870e804f 0x1c01380ad0056 0x12b44c7800d011a) (w 0x1ccc005820f0e52 0x3c2fe86e70e32 0x11c5bc80010aba 0x1bdc00085630052)) (q (w 0x142000c6a900d6 0x19d2002c427004a 0xff430e845f009e 0x7f40f78061007a) (w 0x73c2fe86e70e32 0x400780290e5a 0x7bc2fe400796f2 0x1e00080070072))))) (q (q (q (q (w 0x4003820f00e9 0x18ec399400780d6 0x19d2005c7190e1e 0x18741eb800d941a) (w 0x3c373855d0016 0x158c2fe806107fa 0x1c5bc80290046 0x5cc354806b0002)) (q (w 0x222003c09d0003 0x6400f80bf0782 0x17f404f879b0212 0x19d2005cb790002) (w 0xbec38c86f70082 0x8f404f812b0096 0x2c00080290f36 0x17f2005c5fd16f2))) (q (q (w 0x2de40008019813e 0xbc005800111fa 0x2e07a81730002 0x132a013c09b0d75) (w 0x29400f80bb0ba6 0x4003879b0026 0x1a009c5fd0016 0x400986eb0032)) (q (w 0x61c38740078016 0x19d437b872d0e52 0xacc2ae805d0bf6 0x1e6c00f804b047a) (w 0x1cb426884be8027 0x1ca439986f70cea 0x5b200cc05d0c7e 0x202c035815f095a)))) (q (q (q (w 0x1ccc34781fb0572 0x12c00980190cea 0x1e6c11e86eb0072 0x2de42fe820f013e) (w 0xa4000800b000e 0x83c01380288017 0x1e2fe800b000e 0x17f4000809f11f9)) (q (w 0x3d40b9800b000e 0x10a000c001005e 0x439e80078142 0x405a400b8f26) (w 0x1f4023803a8027 0xa40fe86a90166 0x1b9c3968001014e 0x2b405540198fba))) (q (q (w 0xa46018101011a 0xa40238001014e 0x6200fc001014e 0x2c2ae80130abe) (w 0x1b7c06286d88027 0x400387928033 0xefc425807c800f 0x402b820d00d2)) (q (w 0x78c0cb80c0804f 0x5640ab815f05aa 0x4033807100fa 0xa9403e40378052) (w 0x175401b827d05b6 0x7c2ce873f0b7e 0xa400080a7008e 0x1f7437386a9004e)))))) (q (q (q (q (q (w 0x1cb201cc0130016 0x175401b827d0ef6 0x7c2ce873f0b7e 0x40538029008e) (w 0x4c01386e70d52 0x8400580390ac6 0x2e009800b004e 0xbec1fe83d30db9)) (q (w 0x4e110846f15a6 0x66381855d0031 0x4e00080130051 0x1cb401480e70d85) (w 0x1b9c3ee855d0dee 0xc39f87a88043 0x1ccc361804704c6 0x1f7437b80290e32))) (q (q (w 0xe35480210dce 0x1b0c01480e70319 0x12400186e70dee 0x157436b40038d52) (w 0x29c01480470026 0x184c2ce85f70002 0x1b8c00c801f0e7e 0xc00580290dbe)) (q (w 0x57c03840138fba 0x7f43bd81e104fa 0x3e400cc0010052 0x1cfc2df85d50026) (w 0xa400f80470b3a 0x1f740008003014e 0x1bc33540138d52 0xac00a801b0aaa)))) (q (q (q (w 0x1a3c0cb8081015a 0x57c00481e30296 0x7cc0fd807100e6 0xa9416d82dd04fa) (w 0x166c399805700fa 0x16742df873f0baa 0x29c0148047003e 0x2c37387dd0002)) (q (w 0x2635480030026 0x1cfc2df85d50031 0xa400f80470b3a 0x79c0c68001014e) (w 0x1aa437380030012 0x2636180650007 0x2e38c86550e59 0x2c1c0b4807104fa))) (q (q (w 0xa400080a70116 0x334008806c8027 0xb54179835d02b2 0x1a4241801308c6) (w 0x994075814f115a 0x5c00280890216 0x16c0e58025003a 0x2f405880f10066)) (q (w 0x1b9c0018029005a 0x46000800900ae 0x2402b80830005 0x2e400140138002) (w 0x2a00ac0010012 0x5a4054400b960e 0x2c13e807100fa 0x4c00a80b70906))))) (q (q (q (q (w 0x2405386e70052 0x3c42b480110002 0x15c041400b8006 0x405c40118002) (w 0x57c0f982e28027 0xd743c4894700da 0x118c0a7807f05e6 0x994044810b01d6)) (q (w 0x9400e8017054a 0x2f40588005032e 0xa40008057005a 0x1b9c004800b0aba) (w 0x237439440058006 0x96c03b83ad0e1e 0x20404a807f032e 0x2dc23e80a700ae))) (q (q (w 0x4c0008837005e 0x5660586748027 0xca404a8197054a 0x1400980310182) (w 0x29c37380030022 0x24005855d0052 0x1600180f10002 0x65c15288ab0029)) (q (w 0x40538081012a 0x1b9c001802f0052 0x202002c0050012 0x44401780010ee6) (w 0xe0018009000a 0x176c3de809708dd 0x1cb4373877b0e32 0x1841fe83070052)))) (q (q (q (w 0xc1b280a708ba 0x63c14a40058002 0x1174396800503fa 0x41b280a70dce) (w 0x127400680030052 0x1e4c01486e708ba 0xc0008365014e 0x1404986c2800b)) (q (w 0xc0008365014e 0xd94053873d0d52 0x29c02480010006 0x16000800306ca) (w 0xc1b280a70b49 0x600280fb0002 0x3c00340038ac2 0x90c00040058002))) (q (q (w 0x7e42544005800a 0x2d845d584fd0c4a 0x20cc26d838512e6 0x300c39f86130b3a) (w 0x1c6439984d10126 0x1ca42b284890e5a 0x1400180290002 0x159c00040038dee)) (q (w 0x400786c30006 0x4007873d0d52 0x1a3c01a80848007 0x24c47284ef0e6e) (w 0x1e4c01180610e1e 0x122401f800f0e32 0x1aa400080030ace 0x1cf4000800f0d86))))))) (q (w 0x1340328001001e 0x400780490002 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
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
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h60 h69 h76 h95 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3938 u60 60) u76 76) u124 124)
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2546962 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1197,Z2228,Z3716⟩,⟨(R u1 Z424 1),(R u12 Z1406 12),Z2525,Z3949⟩,⟨(R (R Z748 u31 31) u47 47),Z1777,(R u128 Z2900 128),Z4120⟩,⟨(R u18 Z986 18),Z2016,Z3341,(R u18 Z986 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),Z1227,(R Z2324 u111 111),Z3774⟩,⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R (R Z1497 u95 95) u125 125),Z2647,Z3972⟩,⟨Z785,(R u98 Z1828 98),(R (R Z2960 u123 123) u125 125),Z4155⟩,⟨(R (R Z1048 u5 5) u17 17),Z2047,Z3467,(R (R Z1048 u5 5) u17 17)⟩⟩,⟨⟨Z310,(R u18 Z1293 18),Z2358,Z3848⟩,⟨(R Z639 u5 5),Z1532,(R (R Z2726 u55 55) u61 61),Z4047⟩,⟨Z812,(R u69 Z1887 69),(R (R u59 Z3042 59) u60 60),Z812⟩,⟨(R u18 Z1088 18),Z2117,Z3542,(R u18 Z1088 18)⟩⟩,⟨⟨Z377,(R u59 Z1345 59),Z2380,Z3901⟩,⟨Z695,(R Z1632 u64 64),Z2781,Z4073⟩,⟨Z924,(R u98 Z1944 98),(R u128 (R u127 Z3294 127) 128),Z924⟩,⟨(R (R Z1154 u31 31) u55 55),Z2170,Z3632,(R (R Z1154 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1211,Z2250,Z3738⟩,⟨Z504,(R (R Z1446 u76 76) u124 124),Z2594,Z3955⟩,⟨(R (R Z773 u95 95) u111 111),(R (R Z1794 u67 67) u97 97),(R u128 Z2905 128),Z4127⟩,⟨(R u82 Z1000 82),Z2021,Z3395,(R u82 Z1000 82)⟩⟩,⟨⟨(R (R Z270 u2 2) u5 5),Z1234,Z2329,Z3801⟩,⟨(R u12 Z581 12),Z1502,(R (R Z2671 u50 50) u60 60),(R (R Z3979 u60 60) u124 124)⟩,⟨(R u12 Z789 12),(R u98 Z1838 98),Z2971,(R (R Z4160 u60 60) u124 124)⟩,⟨(R u69 Z1057 69),Z2060,Z3495,(R u69 Z1057 69)⟩⟩,⟨⟨(R Z323 u5 5),(R u18 Z1303 18),Z2363,Z3857⟩,⟨Z648,Z1536,(R (R Z2748 u119 119) u125 125),Z4054⟩,⟨(R Z825 u76 76),(R u69 Z1894 69),(R (R Z3201 u61 61) u64 64),(R Z825 u76 76)⟩,⟨(R u82 Z1103 82),(R u34 Z2131 34),Z3589,(R u82 Z1103 82)⟩⟩,⟨⟨Z400,(R u59 Z1357 59),(R (R Z2456 u47 47) u64 64),Z3907⟩,⟨Z712,(R u128 Z1650 128),Z2788,Z4078⟩,⟨Z952,(R (R Z1982 u47 47) u55 55),(R u128 (R Z3316 u124 124) 128),Z952⟩,⟨(R Z1176 u95 95),(R u59 Z2186 59),Z3639,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1215,Z2285,Z3756⟩,⟨(R u12 Z517 12),(R (R Z1470 u31 31) u61 61),(R u59 Z2614 59),Z3960⟩,⟨Z777,(R u34 Z1801 34),(R u59 Z2916 59),Z4132⟩,⟨(R u82 Z1011 82),Z2039,Z3445,(R u82 Z1011 82)⟩⟩,⟨⟨(R u69 Z281 69),Z1265,Z2333,Z3813⟩,⟨Z621,Z1509,(R Z2696 u114 114),Z4030⟩,⟨(R u12 Z794 12),Z1852,Z2998,(R (R Z4165 u60 60) u124 124)⟩,⟨Z1064,Z2091,Z3505,Z1064⟩⟩,⟨⟨Z334,(R u82 Z1323 82),Z2370,Z3874⟩,⟨(R u69 Z658 69),Z1548,Z2755,Z4060⟩,⟨(R u18 Z890 18),(R u34 Z1917 34),(R u128 Z3217 128),(R u18 Z890 18)⟩,⟨(R u82 Z1115 82),(R u98 Z2148 98),Z3596,(R u82 Z1115 82)⟩⟩,⟨⟨Z404,Z1375,(R Z2461 u64 64),Z3913⟩,⟨Z719,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2802 u114 114),Z4108⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3321,(R (R Z967 u67 67) u81 81)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2205,Z3661,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z1222,(R (R Z2302 u47 47) u61 61),Z3762⟩,⟨Z525,Z1481,(R (R Z2641 u119 119) u123 123),Z3966⟩,⟨Z781,(R u34 Z1813 34),Z2947,(R (R Z4139 u60 60) u124 124)⟩,⟨Z1025,Z2043,Z3460,Z1025⟩⟩,⟨⟨Z300,(R (R Z1285 u73 73) u81 81),Z2345,Z3829⟩,⟨Z630,Z1516,Z2710,Z4041⟩,⟨Z805,Z1880,(R u63 (R u59 Z3031 59) 63),Z805⟩,⟨(R u18 Z1077 18),(R (R Z2112 u73 73) u97 97),Z3524,(R u18 Z1077 18)⟩⟩,⟨⟨(R u69 Z341 69),(R u82 Z1331 82),Z2376,Z3881⟩,⟨(R Z667 u73 73),(R (R Z1628 u31 31) u64 64),Z2762,Z4067⟩,⟨(R u82 Z907 82),(R u98 Z1936 98),Z3223,(R u82 Z907 82)⟩,⟨Z1129,(R u98 Z2157 98),Z3617,Z1129⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z1392 u95 95) u123 123),(R u128 Z2481 128),Z3940⟩,⟨Z723,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2880 u55 55) u64 64),Z4113⟩,⟨(R u18 Z974 18),(R (R Z2010 u111 111) u119 119),Z3328,(R u18 Z974 18)⟩,⟨Z1189,(R (R Z2221 u111 111) u123 123),Z3686,Z1189⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),Z1200,(R u12 Z2230 12),Z3724⟩,⟨Z459,(R u12 Z1411 12),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3950⟩,⟨(R (R Z749 u31 31) u47 47),Z1778,Z2901,(R (R Z4122 u60 60) u124 124)⟩,⟨(R u82 Z997 82),Z2017,Z3375,(R u82 Z997 82)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),Z1228,(R (R Z2325 u111 111) u125 125),Z3794⟩,⟨(R (R (R Z560 u67 67) u73 73) u76 76),(R (R Z1499 u95 95) u125 125),Z2653,Z3975⟩,⟨Z786,(R u98 Z1829 98),(R (R Z2961 u123 123) u125 125),(R (R Z4156 u60 60) u124 124)⟩,⟨Z1051,Z2051,Z3488,Z1051⟩⟩,⟨⟨Z317,(R u18 Z1297 18),Z2359,Z3854⟩,⟨(R Z643 u5 5),Z1533,Z2733,(R (R Z4048 u60 60) u124 124)⟩,⟨Z813,(R u69 Z1888 69),Z3177,Z813⟩,⟨(R u18 Z1089 18),(R u34 Z2119 34),Z3543,(R u18 Z1089 18)⟩⟩,⟨⟨Z378,(R u59 Z1350 59),Z2381,Z3902⟩,⟨Z697,(R u128 Z1645 128),Z2782,Z4074⟩,⟨(R Z941 u17 17),(R u98 Z1948 98),(R u128 (R u127 Z3298 127) 128),(R Z941 u17 17)⟩,⟨(R (R Z1155 u31 31) u55 55),(R u59 Z2173 59),Z3633,(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1212,Z2254,Z3739⟩,⟨(R (R (R Z509 u66 66) u73 73) u76 76),Z1447,(R u59 Z2602 59),Z3956⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1795 u67 67) u97 97),(R Z2908 u119 119),Z4128⟩,⟨(R u82 Z1007 82),Z2025,Z3397,(R u82 Z1007 82)⟩⟩,⟨⟨(R (R Z272 u2 2) u5 5),Z1235,Z2330,Z3803⟩,⟨(R u12 Z588 12),Z1503,Z2679,Z3980⟩,⟨(R u12 Z790 12),(R u98 Z1839 98),Z2972,Z4161⟩,⟨Z1058,Z2063,Z3496,Z1058⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1316 82),Z2364,Z3866⟩,⟨(R u69 Z652 69),Z1538,(R (R Z2750 u119 119) u125 125),Z4055⟩,⟨(R Z826 u76 76),(R u69 Z1898 69),(R u128 Z3214 128),(R Z826 u76 76)⟩,⟨(R u82 Z1107 82),(R u34 Z2132 34),Z3591,(R u82 Z1107 82)⟩⟩,⟨⟨Z401,(R u59 Z1361 59),(R (R Z2458 u47 47) u64 64),Z3908⟩,⟨Z713,(R u128 Z1651 128),Z2789,Z4103⟩,⟨Z961,(R (R Z1983 u47 47) u55 55),Z3317,Z961⟩,⟨(R (R Z1177 u95 95) u119 119),(R u59 Z2190 59),Z3641,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1216,(R (R Z2297 u47 47) u61 61),Z3758⟩,⟨(R u12 Z518 12),(R (R Z1471 u31 31) u61 61),Z2623,Z3963⟩,⟨(R u12 Z778 12),(R u34 Z1802 34),Z2922,Z4135⟩,⟨(R u82 Z1012 82),Z2040,Z3452,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 Z282 69),Z1268,Z2339,Z3816⟩,⟨Z622,Z1510,(R (R Z2699 u114 114) u124 124),(R (R Z4032 u60 60) u124 124)⟩,⟨(R u12 Z795 12),Z1854,(R (R Z3017 u114 114) u124 124),(R (R Z4167 u60 60) u124 124)⟩,⟨(R u69 Z1065 69),Z2093,Z3506,(R u69 Z1065 69)⟩⟩,⟨⟨Z335,(R u82 Z1325 82),Z2371,Z3875⟩,⟨(R u69 Z659 69),Z1551,Z2756,Z4061⟩,⟨(R u18 Z894 18),(R u34 Z1918 34),(R u128 Z3218 128),(R u18 Z894 18)⟩,⟨(R u82 Z1120 82),(R u98 Z2151 98),Z3613,(R u82 Z1120 82)⟩⟩,⟨⟨Z405,Z1381,(R u128 Z2473 128),Z3914⟩,⟨Z720,(R u98 Z1735 98),(R Z2804 u114 114),Z4109⟩,⟨(R u18 Z971 18),(R Z2006 u111 111),Z3323,(R u18 Z971 18)⟩,⟨Z1182,Z2211,Z3680,Z1182⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z1223,Z2307,Z3763⟩,⟨Z529,(R Z1494 u95 95),(R (R Z2642 u119 119) u123 123),Z3969⟩,⟨(R u12 Z782 12),(R u34 Z1814 34),Z2948,Z4140⟩,⟨Z1027,Z2044,Z3462,Z1027⟩⟩,⟨⟨Z307,(R (R Z1286 u73 73) u81 81),Z2354,Z3830⟩,⟨Z631,Z1527,(R (R Z2721 u55 55) u61 61),Z4044⟩,⟨Z806,Z1881,(R u63 (R u59 Z3035 59) 63),Z806⟩,⟨(R u18 Z1081 18),(R (R Z2114 u73 73) u97 97),Z3536,(R u18 Z1081 18)⟩⟩,⟨⟨(R u69 Z342 69),(R u82 Z1332 82),Z2377,Z3896⟩,⟨Z671,(R (R Z1629 u31 31) u64 64),Z2768,Z4068⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),(R Z3228 u125 125),(R u82 Z910 82)⟩,⟨Z1132,(R u98 Z2158 98),Z3618,Z1132⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z1393 u95 95) u123 123),(R Z2483 u111 111),Z3944⟩,⟨Z724,Z1746,(R (R Z2881 u55 55) u64 64),Z4114⟩,⟨(R u18 Z981 18),Z2011,Z3335,(R u18 Z981 18)⟩,⟨Z1190,(R (R Z2222 u111 111) u123 123),Z3688,Z1190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z1202,(R u12 Z2236 12),Z3733⟩,⟨(R u12 Z460 12),Z1421,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3951⟩,⟨Z751,Z1780,(R u128 Z2903 128),Z4123⟩,⟨(R u82 Z998 82),Z2019,Z3380,(R u82 Z998 82)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1230,(R (R Z2326 u111 111) u125 125),Z3799⟩,⟨(R u12 Z568 12),Z1500,Z2654,Z3976⟩,⟨Z787,(R u98 Z1836 98),(R (R Z2964 u123 123) u125 125),Z4157⟩,⟨(R u69 Z1052 69),Z2054,Z3489,(R u69 Z1052 69)⟩⟩,⟨⟨Z318,(R u18 Z1299 18),Z2361,Z3855⟩,⟨(R u69 Z646 69),Z1534,Z2736,Z4050⟩,⟨Z817,Z1892,(R (R Z3199 u61 61) u64 64),Z817⟩,⟨(R u18 Z1093 18),(R u34 Z2126 34),Z3553,(R u18 Z1093 18)⟩⟩,⟨⟨Z379,(R u59 Z1351 59),Z2435,Z3903⟩,⟨Z701,(R u128 Z1647 128),Z2783,Z4075⟩,⟨Z948,Z1958,(R u128 (R u127 Z3299 127) 128),Z948⟩,⟨Z1156,(R u59 Z2178 59),Z3635,Z1156⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1213,(R (R Z2275 u76 76) u124 124),Z3741⟩,⟨Z512,Z1455,(R u59 Z2603 59),Z3957⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z1796 u67 67) u97 97),Z2912,Z4129⟩,⟨(R u82 Z1009 82),Z2028,Z3399,(R u82 Z1009 82)⟩⟩,⟨⟨(R u69 Z275 69),(R Z1259 u17 17),Z2331,Z3806⟩,⟨Z618,Z1504,Z2680,Z4017⟩,⟨Z791,(R u98 Z1840 98),(R (R Z2989 u50 50) u60 60),(R (R Z4163 u60 60) u124 124)⟩,⟨(R u69 Z1059 69),Z2064,Z3498,(R u69 Z1059 69)⟩⟩,⟨⟨(R u69 Z329 69),(R u82 Z1319 82),Z2365,Z3868⟩,⟨(R u69 Z653 69),Z1540,(R (R Z2752 u119 119) u125 125),Z4056⟩,⟨(R Z828 u76 76),(R Z1899 u97 97),(R u128 Z3215 128),(R Z828 u76 76)⟩,⟨(R u82 Z1109 82),(R u34 Z2137 34),Z3594,(R u82 Z1109 82)⟩⟩,⟨⟨Z402,Z1369,(R (R Z2459 u47 47) u64 64),Z3909⟩,⟨Z717,(R u128 Z1652 128),(R Z2800 u114 114),Z4104⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z1984 u47 47) u55 55),Z3318,(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1179 u95 95) u119 119),(R Z2192 u47 47),Z3644,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1217,(R (R Z2299 u47 47) u61 61),Z3759⟩,⟨(R u12 Z519 12),(R (R Z1473 u31 31) u61 61),Z2630,Z3964⟩,⟨Z779,(R u34 Z1810 34),(R u59 Z2928 59),Z4136⟩,⟨Z1021,Z2041,Z3456,Z1021⟩⟩,⟨⟨Z287,Z1274,Z2341,Z3823⟩,⟨Z625,Z1513,Z2700,Z4035⟩,⟨(R u12 Z796 12),Z1866,(R u63 (R u59 Z3029 59) 63),(R u12 Z796 12)⟩,⟨(R u69 Z1069 69),Z2096,Z3517,(R u69 Z1069 69)⟩⟩,⟨⟨Z336,(R u82 Z1328 82),Z2374,Z3878⟩,⟨Z660,Z1552,Z2757,(R (R Z4063 u60 60) u124 124)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1922 34),(R u128 Z3219 128),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u82 Z1121 82),(R u98 Z2152 98),Z3614,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1389 u95 95) u123 123),(R u128 Z2475 128),(R (R Z3916 u60 60) u124 124)⟩,⟨Z721,(R u98 Z1736 98),(R Z2805 u114 114),Z4110⟩,⟨(R u18 Z972 18),(R (R Z2008 u111 111) u119 119),Z3325,(R u18 Z972 18)⟩,⟨Z1184,(R (R Z2217 u111 111) u123 123),Z3682,Z1184⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),Z1225,Z2309,Z3764⟩,⟨Z531,(R (R Z1495 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),Z3970⟩,⟨(R u12 Z783 12),(R u98 Z1826 98),Z2958,Z4153⟩,⟨Z1038,Z2045,Z3464,Z1038⟩⟩,⟨⟨Z308,Z1288,Z2356,Z3831⟩,⟨Z634,Z1528,(R (R Z2722 u55 55) u61 61),Z4045⟩,⟨Z807,(R u69 Z1882 69),(R u63 (R u59 Z3036 59) 63),Z807⟩,⟨(R u18 Z1083 18),(R (R Z2115 u73 73) u97 97),Z3538,(R u18 Z1083 18)⟩⟩,⟨⟨Z346,(R u82 Z1334 82),Z2378,Z3897⟩,⟨Z680,(R (R Z1630 u31 31) u64 64),(R Z2776 u50 50),Z4069⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1942 98),(R u128 (R u127 Z3292 127) 128),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R (R Z1151 u31 31) u55 55),(R u98 Z2160 98),Z3619,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z421 1),Z1394,Z2488,Z3945⟩,⟨Z735,(R Z1769 u33 33),(R (R Z2883 u55 55) u64 64),Z4118⟩,⟨(R u18 Z983 18),Z2013,Z3337,(R u18 Z983 18)⟩,⟨Z1191,Z2223,Z3697,Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z1210,(R u12 Z2241 12),Z3735⟩,⟨(R u12 Z471 12),Z1425,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3952⟩,⟨Z752,Z1789,Z2904,Z4124⟩,⟨(R u82 Z999 82),Z2020,Z3382,(R u82 Z999 82)⟩⟩,⟨⟨(R u69 Z244 69),Z1231,(R (R Z2328 u111 111) u125 125),Z3800⟩,⟨(R u12 Z574 12),Z1501,Z2666,Z3977⟩,⟨(R u12 Z788 12),(R u98 Z1837 98),Z2965,Z4158⟩,⟨Z1053,Z2058,Z3491,Z1053⟩⟩,⟨⟨Z320,(R u18 Z1302 18),Z2362,Z3856⟩,⟨Z647,Z1535,(R (R Z2747 u119 119) u125 125),Z4053⟩,⟨Z818,(R u69 Z1893 69),(R (R Z3200 u61 61) u64 64),Z818⟩,⟨(R u18 Z1094 18),(R u34 Z2128 34),Z3559,(R u18 Z1094 18)⟩⟩,⟨⟨Z399,(R u59 Z1356 59),Z2446,Z3906⟩,⟨Z707,(R u128 Z1648 128),Z2787,(R (R Z4077 u60 60) u124 124)⟩,⟨Z950,(R (R Z1979 u47 47) u55 55),(R u128 (R u127 Z3300 127) 128),Z950⟩,⟨Z1161,(R u59 Z2180 59),Z3637,Z1161⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),Z1214,Z2276,Z3745⟩,⟨(R u12 Z513 12),(R (R Z1469 u31 31) u61 61),(R u59 Z2609 59),(R (R Z3959 u60 60) u124 124)⟩,⟨(R (R Z776 u95 95) u111 111),Z1799,(R u59 Z2915 59),(R (R Z4131 u60 60) u124 124)⟩,⟨(R u82 Z1010 82),Z2031,Z3439,(R u82 Z1010 82)⟩⟩,⟨⟨(R u69 Z276 69),Z1262,Z2332,Z3808⟩,⟨Z619,Z1507,(R (R Z2694 u114 114) u124 124),Z4019⟩,⟨Z793,(R u98 Z1841 98),Z2997,Z4164⟩,⟨(R u69 Z1063 69),(R Z2088 u33 33),Z3500,(R u69 Z1063 69)⟩⟩,⟨⟨(R u69 Z330 69),(R u82 Z1322 82),Z2368,Z3873⟩,⟨Z654,Z1546,Z2753,Z4059⟩,⟨(R Z829 u76 76),(R u34 Z1910 34),(R u128 Z3216 128),(R Z829 u76 76)⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3595,(R u82 Z1113 82)⟩⟩,⟨⟨Z403,Z1370,(R (R Z2460 u47 47) u64 64),Z3912⟩,⟨Z718,(R Z1653 u95 95),(R Z2801 u114 114),Z4105⟩,⟨(R (R Z966 u67 67) u81 81),Z1985,Z3319,(R (R Z966 u67 67) u81 81)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2200,Z3651,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z1218,(R (R Z2300 u47 47) u61 61),Z3761⟩,⟨Z524,Z1479,Z2636,Z3965⟩,⟨Z780,(R u34 Z1811 34),Z2946,Z4137⟩,⟨Z1023,Z2042,Z3458,Z1023⟩⟩,⟨⟨Z288,(R (R Z1282 u73 73) u81 81),Z2343,Z3826⟩,⟨Z628,Z1515,Z2707,Z4039⟩,⟨Z797,(R (R Z1874 u5 5) u33 33),(R u63 (R u59 Z3030 59) 63),Z797⟩,⟨(R Z1071 u81 81),Z2102,Z3521,(R Z1071 u81 81)⟩⟩,⟨⟨(R u69 Z340 69),(R u82 Z1329 82),Z2375,Z3879⟩,⟨(R u69 Z664 69),Z1606,Z2761,Z4064⟩,⟨(R u82 Z906 82),(R u98 Z1932 98),Z3222,(R u82 Z906 82)⟩,⟨Z1126,(R u98 Z2154 98),Z3615,Z1126⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1390 u95 95) u123 123),(R u128 Z2477 128),Z3917⟩,⟨Z722,(R u98 Z1739 98),Z2859,(R (R Z4112 u60 60) u124 124)⟩,⟨(R u18 Z973 18),(R (R Z2009 u111 111) u119 119),Z3327,(R u18 Z973 18)⟩,⟨Z1187,(R (R Z2219 u111 111) u123 123),Z3684,Z1187⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z1226,(R (R Z2323 u111 111) u125 125),Z3765⟩,⟨Z557,(R (R Z1496 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3971⟩,⟨(R u12 Z784 12),(R u98 Z1827 98),(R (R Z2959 u123 123) u125 125),Z4154⟩,⟨(R (R Z1046 u5 5) u17 17),Z2046,Z3465,(R (R Z1046 u5 5) u17 17)⟩⟩,⟨⟨Z309,(R u18 Z1290 18),Z2357,Z3832⟩,⟨Z637,Z1529,(R (R Z2724 u55 55) u61 61),Z4046⟩,⟨Z811,Z1886,(R u63 (R u59 Z3037 59) 63),Z811⟩,⟨(R u18 Z1087 18),(R (R Z2116 u73 73) u97 97),Z3540,(R u18 Z1087 18)⟩⟩,⟨⟨Z353,Z1341,Z2379,Z3900⟩,⟨Z694,(R (R Z1631 u31 31) u64 64),(R Z2778 u50 50),Z4070⟩,⟨Z917,(R u98 Z1943 98),(R u128 (R u127 Z3293 127) 128),Z917⟩,⟨(R (R Z1153 u31 31) u55 55),(R u98 Z2161 98),Z3620,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨(R u1 Z423 1),(R u12 Z1400 12),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3946⟩,⟨(R (R Z747 u31 31) u47 47),(R Z1770 u33 33),(R (R Z2884 u55 55) u64 64),Z4119⟩,⟨(R u18 Z985 18),Z2014,Z3339,(R u18 Z985 18)⟩,⟨Z1192,Z2224,Z3706,Z1192⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
