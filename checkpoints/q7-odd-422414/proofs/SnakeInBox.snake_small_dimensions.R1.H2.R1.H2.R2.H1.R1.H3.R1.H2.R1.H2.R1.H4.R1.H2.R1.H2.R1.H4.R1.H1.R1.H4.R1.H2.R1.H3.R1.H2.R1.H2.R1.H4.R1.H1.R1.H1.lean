import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1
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
private def s2387281 : Store4 := (node (node (node (node (node (lf 90119) (lf 4094107701) (lf 123709823778976) (lf 3490145)) (node (lf 113809185431691) (lf 98531217785703672605851654) (lf 130307900154029) (lf 475160)) (node (lf 1288047087694594070) (lf 114363102445710) (lf 2039929) (lf 16643981347)) (node (lf 15637749897) (lf 66526963769431) (lf 3227941) (lf 827478))) (node (node (lf 2617368583) (lf 35737953542169) (lf 6913024039) (lf 3309933)) (node (lf 3422740499) (lf 15638012103) (lf 132506990739664) (lf 10469531676)) (node (lf 35736342732817) (lf 114912858316945) (lf 1711436585663037500) (lf 16643981358)) (node (lf 3288703019) (lf 120410684874907) (lf 3195187) (lf 126458870415456))) (node (node (lf 109962438189190) (lf 35738222026781) (lf 132506789404841) (lf 3342711)) (node (lf 47830836371475) (lf 129207314800843) (lf 134706483585203) (lf 13825064990)) (node (lf 368681) (lf 1728595) (lf 3260675) (lf 13825065024)) (node (lf 15906218125) (lf 53332555702301) (lf 3522881) (lf 138553901154406))) (node (node (lf 9887797121271134789642) (lf 1441187618644951072) (lf 129758144512202) (lf 9664200720)) (node (lf 32437673615371) (lf 13758980237) (lf 134706483601589) (lf 1335363)) (node (lf 1384489) (lf 7852499029) (lf 3522833) (lf 16107044931)) (node (lf 62126769446929) (lf 139103322218653) (lf 3539279) (lf 62126769446929)))) (node (node (node (lf 9518817198302440800262) (lf 12685058227) (lf 106994141352965631956762658) (lf 3309923)) (node (lf 82208726765350394861289480) (lf 127007486173319) (lf 139104127393965) (lf 704536)) (node (lf 1318945) (lf 62127843434573) (lf 8121032793) (lf 475182)) (node (lf 58827026571307) (lf 66526963769429) (lf 3162407) (lf 16241279062))) (node (node (lf 13355786375) (lf 66524816023577) (lf 127558852821190) (lf 3408241)) (node (lf 5570453523) (lf 1044949476249747592) (lf 132506722107568) (lf 123155772080156)) (node (lf 53330676293649) (lf 132506252353743) (lf 139104664527069) (lf 13825065018)) (node (lf 3288702989) (lf 120410617757850) (lf 3359035) (lf 136354475212896))) (node (node (lf 2885804043) (lf 68723839311917) (lf 136905372803241) (lf 3219847)) (node (lf 48929945346057) (lf 981897982156300426) (lf 134156727763122) (lf 827422)) (node (lf 1482915) (lf 102158438002440724053245970) (lf 3482023) (lf 15435874368)) (node (lf 1360113478899417102) (lf 123709890977997) (lf 3227973) (lf 138554169589866))) (node (node (lf 112711552966797) (lf 811075) (lf 1941613) (lf 119856431841296)) (node (lf 120407060603027) (lf 14832738445) (lf 139104664330421) (lf 14630469667)) (node (lf 7046766631) (lf 14295916693) (lf 3277083) (lf 13825130574)) (node (lf 131953275011216) (lf 9298154428528259072156) (lf 3473751) (lf 131953275011216)))) (node (node (node (lf 1204363) (lf 16443220149) (lf 133056612294818) (lf 3309929)) (node (lf 97317584773263) (lf 5973286983) (lf 1135039063399170220) (lf 16107044888)) (node (lf 53328528793629) (lf 53331750412305) (lf 13872496542763149099064) (lf 704558)) (node (lf 58827026554891) (lf 66526963769369) (lf 3195179) (lf 14630559834))) (node (node (lf 11208417415) (lf 33539064422427) (lf 1908841) (lf 3539313)) (node (lf 14161207443) (lf 99739700883462732043010058) (lf 7852679219) (lf 133051376877596)) (node (lf 319523) (lf 123709085556881) (lf 139104597409980) (lf 827450)) (node (lf 11879686315) (lf 68725987057755) (lf 3522875) (lf 16107044965))) (node (node (lf 11476770955) (lf 139100905906333) (lf 1925227) (lf 3473789)) (node (lf 1269787) (lf 5436448843) (lf 68727597867123) (lf 16241279006)) (node (lf 98967590600866) (lf 119860996235410) (lf 3211529) (lf 16643981376)) (node (lf 35737416622125) (lf 121510733455517) (lf 3162443) (lf 136355683172466))) (node (node (lf 43432789811215) (lf 11953940565911115726914) (lf 68726792478765) (lf 128652524994576)) (node (lf 1286173) (lf 1504246261309063238) (lf 1135043461982617780) (lf 15435874339)) (node (lf 7046897705) (lf 5973401623) (lf 3359007) (lf 126457662455886)) (node (lf 16308936883) (lf 53332287299617) (lf 3473755) (lf 16308936883)))) (node (node (node (lf 1105927) (lf 1466535) (lf 958565) (lf 3457387)) (node (lf 1204243) (lf 7047094345) (lf 1657386792527724592) (lf 10469228572)) (node (lf 35736342749201) (lf 62128917192777) (lf 16712106168) (lf 15435874350)) (node (lf 94569476931722) (lf 1558296054712582170) (lf 3457327) (lf 133055537627226))) (node (node (lf 9740205152083120300038) (lf 1414162721943142426) (lf 108807456308923179341512744) (lf 3211639)) (node (lf 1237015) (lf 129206509478091) (lf 7718199347) (lf 376862)) (node (lf 1368227) (lf 132505178546321) (lf 3162371) (lf 16241279034)) (node (lf 12685025453) (lf 68725718605853) (lf 3408193) (lf 128658296356966))) (node (node (lf 11476885643) (lf 35738222010417) (lf 1630362445917274154) (lf 9663873040)) (node (lf 32437539397651) (lf 7315628109) (lf 136905641320661) (lf 1335342)) (node (lf 10847144904496058220550) (lf 6241820755) (lf 3326221) (lf 14630469699)) (node (lf 62126769446959) (lf 139103322218709) (lf 3359055) (lf 62126769446959))) (node (node (lf 25840603750407) (lf 14228750536) (lf 132507057873101) (lf 138548129792016)) (node (lf 85837127663781805736280076) (lf 114912858300615) (lf 942183) (lf 16107044899)) (node (lf 15637749927) (lf 12617969311018801217558) (lf 3490079) (lf 136353267253326)) (node (lf 1482805) (lf 1585320401054597152) (lf 3318163) (lf 1482805))))) (node (node (node (node (lf 155655) (lf 3825639445) (lf 15101198496) (lf 3514795)) (node (lf 113809185431687) (lf 127007486189767) (lf 139104396091597) (lf 524312)) (node (lf 1288047087694594062) (lf 113813011087502) (lf 8121131113) (lf 16644333688)) (node (lf 8560118009301034123400) (lf 53332287348761) (lf 3260709) (lf 15435874390))) (node (node (lf 2617434119) (lf 66524816023605) (lf 6912794663) (lf 3342701)) (node (lf 5570224147) (lf 13490512009) (lf 132506990739632) (lf 113260167282716)) (node (lf 53330676293661) (lf 123709085573321) (lf 1711436585662906428) (lf 16912449582)) (node (lf 4094009387) (lf 120960977617098) (lf 3309875) (lf 128657893703776))) (node (node (lf 1138699) (lf 68723839311931) (lf 136904835915977) (lf 3424633)) (node (lf 47830836371463) (lf 120410416439435) (lf 133605898215603) (lf 704542)) (node (lf 434217) (lf 50033618231379) (lf 3293443) (lf 704576)) (node (lf 8707709976289488486540) (lf 68725987057693) (lf 3547567) (lf 131957099724906))) (node (node (lf 86321394720907) (lf 581699) (lf 129758144512170) (lf 9664225296)) (node (lf 50029859659787) (lf 14832771277) (lf 139104933028053) (lf 13825761358)) (node (lf 3288670247) (lf 7852433429) (lf 3277079) (lf 16241279043)) (node (lf 132503030833297) (lf 139103053717661) (lf 3342675) (lf 132503030833297)))) (node (node (node (lf 1138823) (lf 16443154611) (lf 133606435250403) (lf 3342691)) (node (lf 82209907429036952849072140) (lf 113263121064070) (lf 1135039063399416012) (lf 14630469656)) (node (lf 18144022470681) (lf 53331750412361) (lf 8121032761) (lf 524334)) (node (lf 58827831877675) (lf 53332287332377) (lf 3211559) (lf 16643981398))) (node (node (lf 10134610055) (lf 11511308765289616048152) (lf 127558852821158) (lf 3457393)) (node (lf 14161191059) (lf 1663051) (lf 1085497268139327664) (lf 126454307012636)) (node (lf 123705863938193) (lf 123709085573265) (lf 139104664527037) (lf 704570)) (node (lf 7315267629) (lf 1810525) (lf 3391803) (lf 138553498501216))) (node (node (lf 5033287691) (lf 68723839311901) (lf 132506789159081) (lf 3375485)) (node (lf 84628054252200188107210772) (lf 1053955576194228362) (lf 1099011914909499570) (lf 15435874334)) (node (lf 1417385) (lf 133605361361107) (lf 3514795) (lf 15704342592)) (node (lf 1360113478899384334) (lf 139103322218715) (lf 3293509) (lf 133057014022256))) (node (node (lf 918820095555379338) (lf 598083) (lf 68727060930667) (lf 123154966773776)) (node (lf 120407060603019) (lf 8707854109071898132620) (lf 1135043461982863540) (lf 15033172003)) (node (lf 3825606697) (lf 16443482325) (lf 3375389) (lf 119860592590926)) (node (lf 131953274978448) (lf 9298167940976408625308) (lf 3539287) (lf 131953274978448)))) (node (node (node (lf 1335435) (lf 1515699) (lf 827491) (lf 3342697)) (node (lf 6493974569610265067656) (lf 7047028807) (lf 1974385) (lf 16241279000)) (node (lf 18144022437905) (lf 62127843434513) (lf 136905641238713) (lf 14630469678)) (node (lf 58827831861259) (lf 1794139) (lf 3244331) (lf 126458467762266))) (node (node (lf 13355901063) (lf 1414163272303001642) (lf 66528037642313) (lf 3277173)) (node (lf 12013756563) (lf 99740291179273090748661770) (lf 64329148424243) (lf 136349911810076)) (node (lf 352291) (lf 132505178579089) (lf 139104597278908) (lf 15435874362)) (node (lf 12684992683) (lf 53332555816989) (lf 3277117) (lf 16241279077))) (node (node (lf 10403045515) (lf 103915929829532) (lf 59930564976683) (lf 3506557)) (node (lf 17044376608779) (lf 6241755211) (lf 68727597867061) (lf 16643981342)) (node (lf 1368103) (lf 133055135768722) (lf 3227913) (lf 16912449600)) (node (lf 35737416622121) (lf 139103053766861) (lf 3195211) (lf 138554706460786))) (node (node (lf 43433863553039) (lf 1679561) (lf 110016824868412175078228012) (lf 131951059927056)) (node (lf 51129237069837) (lf 1504246261309063182) (lf 991347) (lf 15436374118)) (node (lf 7046766601) (lf 5839151175) (lf 3408159) (lf 128656685744206)) (node (lf 133602810945683) (lf 1585320401323098192) (lf 3490139) (lf 133602810945683)))) (node (node (node (lf 1006706695) (lf 1466519) (lf 1892455) (lf 3506539)) (node (lf 1543675923) (lf 7047159881) (lf 1657386792259289136) (lf 10469359644)) (node (lf 53328528793617) (lf 62128917192721) (lf 16712007864) (lf 15704342574)) (node (lf 128654404575394) (lf 1558295504352788506) (lf 3506479) (lf 136354072559706))) (node (node (lf 9740205152083657170950) (lf 1548349) (lf 108807751456828358694338600) (lf 3252619)) (node (lf 17044108140563) (lf 113813212455051) (lf 63228563054643) (lf 475166)) (node (lf 1400995) (lf 132506252353681) (lf 3187075) (lf 16643981370)) (node (lf 11879686285) (lf 68725987057749) (lf 3440961) (lf 131956831289446))) (node (node (lf 13624369291) (lf 1441187618913452080) (lf 1630361895557480490) (lf 9663922192)) (node (lf 50031738724379) (lf 14027432139) (lf 136905641320629) (lf 475171)) (node (lf 15503532199) (lf 7852433491) (lf 3244303) (lf 15033172035)) (node (lf 62125695688721) (lf 123709890928797) (lf 3408207) (lf 62125695688721))) (node (node (lf 43432789794823) (lf 1630279) (lf 132507057873069) (lf 10469212184)) (node (lf 8117414157133615939724) (lf 114363102478534) (lf 942167) (lf 16107462768)) (node (lf 12416589993) (lf 53332287348821) (lf 3522847) (lf 138552290541646)) (node (lf 3825639475) (lf 12986944727638820388896) (lf 3375457) (lf 3825639475))))) (node (node (node (node (lf 548871) (lf 7852204085) (lf 1859683) (lf 3539297)) (node (lf 79174434898054) (lf 113812943986823) (lf 139104396091565) (lf 548888)) (node (lf 1288047087694561294) (lf 1712209) (lf 8121131097) (lf 16912449571)) (node (lf 1400875) (lf 48934106505241) (lf 3309861) (lf 15704342614))) (node (node (lf 4764917767) (lf 35737953443865) (lf 128108608643271) (lf 3285391)) (node (lf 3422773267) (lf 15638077641) (lf 1085497268139327664) (lf 10469687324)) (node (lf 35736342700049) (lf 132505178595529) (lf 1711436585126035516) (lf 524346)) (node (lf 7315234859) (lf 120960977617050) (lf 3326259) (lf 131956428636256))) (node (node (lf 1006739467) (lf 68723570860061) (lf 136904835915945) (lf 3449251)) (node (lf 10256777027746147745798) (lf 129206509461643) (lf 134156727894226) (lf 14630469662)) (node (lf 10773348927599370633250) (lf 47834460741651) (lf 3326211) (lf 14630469696)) (node (lf 26941189349391) (lf 105180088500219139439820828) (lf 3178821) (lf 133056611369066))) (node (node (lf 112709673787531) (lf 614467) (lf 129758144315562) (lf 113259361976336)) (node (lf 50031738740763) (lf 15906513101) (lf 139104933028021) (lf 704547)) (node (lf 3825541159) (lf 14832804051) (lf 3522841) (lf 16643981379)) (node (lf 132503030800529) (lf 139103053652125) (lf 3359063) (lf 132503030800529)))) (node (node (node (lf 1204359) (lf 12685090997) (lf 128658297348258) (lf 3178857)) (node (lf 82209907429036952849072136) (lf 126457260597382) (lf 1080994218401956012) (lf 15033171992)) (node (lf 18144022470673) (lf 62127843434569) (lf 8120901689) (lf 548910)) (node (lf 32438747488267) (lf 66526963769417) (lf 3309863) (lf 16912449622))) (node (node (lf 11208351879) (lf 16711622837) (lf 127558852591782) (lf 3482023)) (node (lf 10403111059) (lf 58829979639883) (lf 1990771) (lf 128653330300956)) (node (lf 10805805200) (lf 132505178595473) (lf 139104127525053) (lf 14630469690)) (node (lf 7315365933) (lf 53332555817045) (lf 3473723) (lf 15435874405))) (node (node (lf 2885902347) (lf 95509714816837451367415836) (lf 1080992019110232232) (lf 3391869)) (node (lf 84628054252200188107210760) (lf 1053962173263995018) (lf 133605831098546) (lf 15704342558)) (node (lf 1482921) (lf 133604958691475) (lf 3547567) (lf 16107044928)) (node (lf 1360112928808026126) (lf 123709890977949) (lf 3342661) (lf 136355548954736))) (node (node (lf 1171471) (lf 630851) (lf 62129722712141) (lf 9664503824)) (node (lf 85772310036618) (lf 1695823) (lf 1117027414004367540) (lf 15033720928)) (node (lf 3288670217) (lf 5973401683) (lf 3391773) (lf 123159127523406)) (node (lf 1466419) (lf 1843297) (lf 3359067) (lf 1466419)))) (node (node (node (lf 1335443) (lf 12416606375) (lf 860261) (lf 3359083)) (node (lf 7674638247921714299016) (lf 4899528713) (lf 1657386792527921232) (lf 16643981336)) (node (lf 35736342749209) (lf 62128917192781) (lf 16712106216) (lf 15033172014)) (node (lf 90068884532266470469812234) (lf 1558296054712647754) (lf 3359023) (lf 128657491050586))) (node (node (lf 13356032135) (lf 1414163272303001626) (lf 66528037642281) (lf 3309941)) (node (lf 14161240211) (lf 99740291233316286277107722) (lf 7718330451) (lf 138548935098396)) (node (lf 417827) (lf 132506252353737) (lf 139104060407996) (lf 15704342586)) (node (lf 11611234445) (lf 68725718605909) (lf 3350935) (lf 16643981413))) (node (node (lf 11476787339) (lf 138551150149788) (lf 1630362445917470794) (lf 3539325)) (node (lf 32437673631771) (lf 7315497035) (lf 112434528969722038816768052) (lf 16912449566)) (node (lf 56628003282983) (lf 133055538421906) (lf 3244301) (lf 13825065027)) (node (lf 62125695688745) (lf 121510733389981) (lf 3244363) (lf 138555109113976))) (node (node (lf 25840603750411) (lf 1745097) (lf 110016824881924623227781164) (lf 133050571571216)) (node (lf 51131384569883) (lf 1504246261309030414) (lf 991335) (lf 15704342563)) (node (lf 11879653543) (lf 5839151127) (lf 3440927) (lf 131955220676686)) (node (lf 16308920467) (lf 1585320401323098144) (lf 3539291) (lf 16308920467)))) (node (node (node (lf 2617319431) (lf 101167016493206) (lf 7047274567) (lf 3539307)) (node (lf 1812111379) (lf 5973286921) (lf 132507057856721) (lf 10469457948)) (node (lf 53330676293663) (lf 123709085573325) (lf 2072701) (lf 16107044910)) (node (lf 128654337392778) (lf 121510733439179) (lf 3522863) (lf 138553095848026))) (node (node (lf 92918464454791) (lf 35738222026805) (lf 136905372803303) (lf 3277175)) (node (lf 17044108140551) (lf 129207314784459) (lf 134706483716307) (lf 524318)) (node (lf 1466531) (lf 8265082710607389065360) (lf 3195139) (lf 16912449594)) (node (lf 15906250925) (lf 53332555767837) (lf 3473729) (lf 133056342933606))) (node (node (lf 13624500363) (lf 1441187618913452064) (lf 130307900334283) (lf 9664053264)) (node (lf 32437673615379) (lf 14832738507) (lf 139104664576213) (lf 1335354)) (node (lf 15503515783) (lf 6241853525) (lf 3457297) (lf 15435874371)) (node (lf 62126769446957) (lf 139103322218701) (lf 3457359) (lf 62126769446957))) (node (node (lf 43433863667727) (lf 47834058006599) (lf 139104127639757) (lf 245784)) (node (lf 8117414155484147122316) (lf 936862535504150670) (lf 843863) (lf 16241279011)) (node (lf 15637815465) (lf 48934106603545) (lf 3178789) (lf 14630469718)) (node (lf 4094074931) (lf 15101296848) (lf 3408225) (lf 4094074931))))) (node (node (node (node (lf 155659) (lf 4094074901) (lf 63229100089443) (lf 3195235)) (node (lf 26940249612303) (lf 127007083520135) (lf 132507057627309) (lf 13825064984)) (node (lf 1288046537603203086) (lf 53331750412365) (lf 8121131065) (lf 16912769148)) (node (lf 32438747504683) (lf 66526426882073) (lf 3326245) (lf 16107044950))) (node (node (lf 9597689991) (lf 66524816023593) (lf 127008828350631) (lf 3375473)) (node (lf 5570256915) (lf 15638012041) (lf 132506990543024) (lf 119857237147676)) (node (lf 53330676293657) (lf 114912858284177) (lf 14020088509751603462204) (lf 548922)) (node (lf 4094042157) (lf 120960977551514) (lf 3211577) (lf 133055940280416))) (node (node (lf 1812062219) (lf 68723839311925) (lf 136905372803273) (lf 3187075)) (node (lf 10134634630) (lf 129207314768011) (lf 134156727894194) (lf 15033171998)) (node (lf 1417379) (lf 50033618214931) (lf 3350935) (lf 15033172032)) (node (lf 1360113478899417126) (lf 123709890978005) (lf 3195205) (lf 136355146301546))) (node (node (lf 112710479126669) (lf 680003) (lf 129207784521898) (lf 9664380944)) (node (lf 85232590957988797898440714) (lf 15906611405) (lf 136905641074869) (lf 1335382)) (node (lf 2751782921) (lf 16443416787) (lf 3244315) (lf 16912449603)) (node (lf 97318323159184) (lf 8265136760400524181660) (lf 3424599) (lf 97318323159184)))) (node (node (node (lf 1335431) (lf 16443187381) (lf 133056343859362) (lf 3211625)) (node (lf 88520417992841) (lf 1646665) (lf 1135037413930401964) (lf 15435874328)) (node (lf 35736342749213) (lf 62128917192783) (lf 66527500640313) (lf 13825065006)) (node (lf 58827831894059) (lf 53332287234073) (lf 3326247) (lf 123159932829786))) (node (node (lf 13355835527) (lf 16711622825) (lf 127008761233574) (lf 3506545)) (node (lf 12013723795) (lf 58829174300683) (lf 7852679251) (lf 131951865233436)) (node (lf 15033704592) (lf 132506252353741) (lf 139104597410012) (lf 15033172026)) (node (lf 7315234829) (lf 53332555817037) (lf 3506491) (lf 15704342629))) (node (node (lf 5033385995) (lf 139100905971869) (lf 1117024664621220008) (lf 3416479)) (node (lf 84628054252200188107194376) (lf 1679437) (lf 2007157) (lf 16107044894)) (node (lf 1482925) (lf 133605361344659) (lf 3178761) (lf 16241279040)) (node (lf 1450033) (lf 139103053766869) (lf 3293511) (lf 138554572243056))) (node (node (lf 25840603766799) (lf 630857) (lf 62129722712109) (lf 126453501706256)) (node (lf 119857170497674) (lf 44535523139599) (lf 1135041812513849524) (lf 1335397)) (node (lf 7046832169) (lf 5973401671) (lf 3490077) (lf 13825253454)) (node (lf 11289920812058490978322) (lf 53332555800657) (lf 3391835) (lf 11289920812058490978322)))) (node (node (node (lf 89070240874630) (lf 1515687) (lf 893029) (lf 3391851)) (node (lf 7674638256168252850316) (lf 5973352521) (lf 1657386792527921200) (lf 16912449560)) (node (lf 53328528793625) (lf 62127843418129) (lf 136905574121656) (lf 827438)) (node (lf 129204227498123) (lf 1558296054712647706) (lf 3408175) (lf 131956025983066))) (node (node (lf 13745036271623) (lf 1414163272302936090) (lf 62129453998121) (lf 3342709)) (node (lf 14161436819) (lf 120410416455883) (lf 7718330419) (lf 1335326)) (node (lf 811043) (lf 123709085524113) (lf 1139544861982818492) (lf 16107044922)) (node (lf 15906218155) (lf 68725718605901) (lf 3375425) (lf 16912449637))) (node (node (lf 13624270987) (lf 138551150084252) (lf 1630362445917470762) (lf 3383707)) (node (lf 50029859676187) (lf 5436448781) (lf 139104933028083) (lf 376867)) (node (lf 56628003266567) (lf 1744981) (lf 3293453) (lf 704579)) (node (lf 35737416622097) (lf 139103053766813) (lf 3342667) (lf 35737416622097))) (node (node (lf 43432789794827) (lf 1745101) (lf 139104396091627) (lf 136349106503696)) (node (lf 85837127663781805736280084) (lf 1504245711217672206) (lf 991319) (lf 15704809578)) (node (lf 12416524455) (lf 5839052823) (lf 3473695) (lf 133054732320846)) (node (lf 1089970077883973778) (lf 1585320401323032608) (lf 3244381) (lf 1089970077883973778)))) (node (node (node (lf 1543626759) (lf 1515577) (lf 7047274535) (lf 3244397)) (node (lf 1812127763) (lf 14027399367) (lf 132506789224625) (lf 10469507100)) (node (lf 35736342732825) (lf 132505178595533) (lf 1711436585663037532) (lf 16241279022)) (node (lf 1417261) (lf 121510733439131) (lf 3162419) (lf 15033213024))) (node (node (lf 92368641532038) (lf 35738222026797) (lf 132506789404873) (lf 3309943)) (node (lf 47830836387863) (lf 120410282221707) (lf 134706483716275) (lf 548894)) (node (lf 1859747) (lf 8855378520966094717072) (lf 3227907) (lf 548928)) (node (lf 15906349229) (lf 68725987057741) (lf 3506497) (lf 136354877866086))) (node (node (lf 7453250302387237781643) (lf 1441187618913386528) (lf 130307900137643) (lf 9664151568)) (node (lf 50029859659795) (lf 15906480331) (lf 139104664576181) (lf 1335360)) (node (lf 1035920284480454790) (lf 5973385237) (lf 3490065) (lf 15704342595)) (node (lf 62126769446953) (lf 123709890863261) (lf 3490127) (lf 62126769446953))) (node (node (lf 81605370651179753903570950) (lf 47834057990151) (lf 139104127639725) (lf 376856)) (node (lf 17044242358287) (lf 114363102478478) (lf 1684412238985478230) (lf 16241680498)) (node (lf 15637881001) (lf 53332287348809) (lf 3195173) (lf 15033172054)) (node (lf 7852171315) (lf 15101296800) (lf 3473761) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c2a3ebc41708e5 0x19823ecc1db03c2 0x1f6e3ec865d03b2 0xbfa3eec30f05e1) (w 0x1e2a3efc303053e 0x195c2b847e189fa 0x16da3f1c5b70ae3 0x1f8c12f47e58cae)) (q (w 0x1fa607281008fcf 0x1e6c369873b023a 0x17062a685c08fd7 0x152c2df47ed84c2) (w 0x190a3f7c57904c2 0x39439746438c8a 0x1fce20584288fe3 0xfe23fac6570b29))) (q (q (w 0x15c42fd47f7823a 0x16a23fdc1050ff3 0xc6c33745a98cae 0x1f942ca47fd8f76) (w 0x1f961c886888b2b 0x113a3ffc2c10745 0x195c313480182f2 0xc8419382789007)) (q (w 0xc9e2a6857a8643 0x11cc2e4863b0c3d 0x180c2af447384e2 0x189a2bdc62f0abf) (w 0xe1c34648058fea 0x201e0ec8260870f 0x20262cc862d0aed 0x1a2a405c2410d5d)))) (q (q (q (w 0x9ec180480d817e 0x97412086a6901f 0x13d427b87829023 0x204c3f087be9027) (w 0x204e07281028fc3 0x13dc3884815823a 0x72240cc721102f 0x1ae435d881b831e)) (q (w 0x47408c866a903b 0xfe4287849a903f 0x16dc2fd862704c2 0x15f4323859e8a1f) (w 0x96a2cfc14503de 0x10d424b48218486 0x202408141d583aa 0x6cc0db85309047))) (q (q (w 0x209e2d485b6904b 0x90c414c25d0466 0xf2c3a9482b823a 0x1282416c7450e8e) (w 0x18ec2e4482f88ee 0xf161e282710bee 0x4122fbc4d70991 0x1452418c25f0fc6)) (q (w 0x1b9c00b4833888e 0x20de3018600906b 0x20ee1fb88398b7e 0x18b42ee483d84be) (w 0x20fe19a84028bbb 0x166c2efc6030bbd 0x210e3fc83f69083 0x2116326864f0b71))))) (q (q (q (q (w 0x211e07480eb002d 0x17ec2f6c6570bd9 0x212e2a585ae9093 0x15cc426c64f0b55) (w 0x212e42585f2909f 0x211e36e88470e59 0x5a428c5ed0c95 0x1b7c00b47078e0e)) (q (w 0x1bb637680168dbf 0x9e236ec6dd002d 0xf741ec88538646 0x214a42ac3ff0806) (w 0xf6413c48538792 0xadc1d3485787ba 0x20e412f485987a6 0x16662a4859890b7))) (q (q (w 0x9e242ec5bd0396 0x21863a0885f863a 0x179a431c1ed0469 0x195c2f245e78c8a) (w 0x1e3427b87d48bcb 0x16762a6859c8c8b 0x17ea1e9c3d304f1 0x193c32648658bca)) (q (w 0x152e2a585788c9b 0x15e63bf84f70f51 0x9c2373c6e702a1 0x13dc39d48678b8a) (w 0x13dc36948698e56 0x151c2c3486b8d86 0x80c2e68547828a 0x135c28c420384e2)))) (q (q (q (w 0x1d44279874e8b0f 0x1d0c27d874e90db 0x21c626b84c690df 0x97a439c40b08c5) (w 0x195c2ec487590ba 0x17ba43cc5fb10ef 0xcbc1fe487b8c9e 0x138c223885704f2)) (q (w 0x145243ec5190a36 0x17742bb487f89ae 0x1e1c21e87829103 0x221624184a69107) (w 0x212443c4410859 0x222618082fb00ae 0x1ad2445c2c30745 0x1aaa446c2430482))) (q (q (w 0x1ce2447c7330482 0x1c8a448c6b10482 0x412449c69b0496 0x1b6400b48958fde) (w 0x1b8e3718016912f 0x22660e588090209 0x12a20afc13902bd 0x1e2244dc17502f2)) (q (w 0x1aaa44ec4fd09f2 0x227e39986cb01aa 0x1e3a450c5490c55 0x228e35487ab0772) (w 0x22960d981bf08c9 0xc0230ac6570c29 0x63c11b46578512 0x75c13048a7848a)))))) (q (q (q (q (q (w 0x22ae40284969153 0x24e02880550125 0x972456c17b03cd 0x185432548af908a) (w 0x22ce18283009163 0x14e245ac1270d11 0x242be88b78c8e 0x6240c888b9828a)) (q (w 0x22ee0c781cc8323 0x22f60e4859504bd 0x2245fc1d70486 0xa3229cc53b0a72) (w 0x1934314453b853e 0x230e01983009183 0x14ee181853b05fd 0x16ac462c64f0b2d))) (q (q (w 0x23261148688918f 0x8da465c36507d5 0x63c3904827904e 0xc9413c48cd8e76) (w 0x15362a685b0919f 0x103a2d8c4690a49 0x16a4325440f827e 0x16402d846691a3)) (q (w 0x2356160830291a7 0x235e02a805708cd 0x176246cc47708c5 0x15242de45d99006) (w 0x18ae13085498c56 0xf4a401c4770a5d 0x236e1d183d3879e 0x186246ec8ab0391)))) (q (q (q (w 0x84429748df8c5a 0x193c30b48e18a6a 0x2396192830091c7 0x1282473c4690a69) (w 0x20140e448e9887e 0x185e4628616900b 0x14d2462c4690941 0x191c2e848eb86d6)) (q (w 0x9c415885c50ba3 0x214e1e3885291db 0xea2477c32907f9 0x138c29948f18582) (w 0x1c740eb867291e7 0x23d247bc1d911eb 0x11ac29248f58fb6 0x23ee141830091f3))) (q (q (w 0x72a47ec46b0931 0xc8c43048ab9156 0x14c17f48618e82 0x24061e4827891ff) (w 0x1a7a481c3c90745 0xf1c1fe4905848a 0x242615283fc920f 0x1c92485c29f04f1)) (q (w 0xd9413c490d831e 0x146c10784ee921f 0xf1c48044ef8a2a 0x7ac0a581e89203) (w 0x16ac32785da83d3 0x16ae218851a83d7 0x5fc2264911843e 0x217a489c5150a32))))) (q (q (q (q (w 0x201424c485f8646 0x245e19482fa922b 0x9c400488b70b89 0x22de19a82788b8b) (w 0x246620182e307fd 0x1a9248dc4310a2d 0xfd248ec77d01b6 0xc6c1fc485b90b6)) (q (w 0x2486301862e923f 0xe94491c36b0989 0xb0417d49258696 0x24a61e58532924f) (w 0x5fe28a817f0a31 0xba617182e90129 0xb7c0df845d0919 0x24ae299852f098a))) (q (q (w 0x15ca496c0bf0201 0x213c081492f8c9e 0x24c61218119046a 0x24ce152829f0859) (w 0x8da49ac40b0989 0x3544968937909e 0xe8c02d82ca9273 0x92c12e42cb874a)) (q (w 0xffc095833e9277 0x24f613b827507fa 0x115249fc2e7091d 0xa8c020494188d6) (w 0x10f425440298052 0x17be49785ee8083 0x24be1a383430b89 0xe6245bc32f116d)))) (q (q (q (w 0x24fa4a1c2ad01ae 0x24fe25484a1037a 0x186630c862d0be1 0x40c4a2c7f907f1) (w 0x252606a8100928f 0x252e28a84250995 0x253628982170855 0x22224a7c3b10731)) (q (w 0x23fa4a8c301005a 0x21241fa48ff80b6 0x1f6c1304849872e 0x15142da85d692a7) (w 0x11824aac0090566 0x2484300495788fa 0x248608b867e8c03 0x10aa4acc9450201))) (q (q (w 0xfe24adc15b0882 0x5d40af495d8616 0x248649086b882bf 0xff22e6c5cd04e1) (w 0x2114292495f860a 0x258e24e851492c3 0x1c2c4b2c2430e11 0x1c6427e871092cf)) (q (w 0x25ae27e871892d3 0x4024b6c3830cfd 0xc1417d47f98ff2 0xbfc01782fa92df) (w 0x25ce4b6871092e3 0x25c24bac2450469 0x136440c49778652 0x25a420584c512f3))))))) (q (q (q (q (q (q (w 0x73c04b865c92f7 0x21e03680870212 0x25e17d89710519 0x146a4bec92107e9) (w 0xc3c24c497f845e 0xb9417383fc9303 0x56c215498384f2 0x5442788985888a)) (q (w 0x102c26284cd0416 0x9e423e848112d2 0xff24c3c6d912f6 0x474424498985ca) (w 0x1c2435c870b01ca 0xe9c02c81989317 0xb7c173848108ce 0x2636205834b04f2))) (q (q (w 0x131c4c7c2130a31 0x9e424081509323 0x261428c836709b6 0x1b644c649938816) (w 0x119a4c6c969130e 0xb7c24080110332 0x131a4cac27906a2 0xd9c4c989978426)) (q (w 0x261c36c898d132a 0x131a4c3c9690816 0xa2a4c6c4db03e2 0x9c24c9c2c90016) (w 0x2dc1a845c98b92 0x230428f4995898e 0xd41454999892a 0x2676214899b8856)))) (q (q (q (w 0x10ba4c3c9871031 0x1452400c4291002 0xb4180499f887a 0x268e07286b89343) (w 0x135c29749a58472 0x6141558464934f 0x26ae07282389353 0x217c4d6c2b9012d)) (q (w 0xaf448149af84f2 0x136c0f884c89207 0x26ce07283989363 0x13c22e5c5cb04e1) (w 0x26d626284cd0416 0xfda4dbc54904bd 0x26ee17989b990f2 0x39438449bd80e2))) (q (q (w 0x6144d28708937f 0x180c2f949a583da 0x270e06d87089383 0xb224e2c3cf0a5d) (w 0x271e231846100ba 0x13744e4c3d90a5d 0x27360f682329397 0x26724e7c8570a5d)) (q (w 0x1740cc814b089e 0xa240fa801693a3 0x131426c880113a2 0x6624e8c05d099a) (w 0x24c438549d38366 0x1c2432e86b900e2 0xe941fe80d10676 0x7b402e870f0592))))) (q (q (q (q (w 0xdac4e8872311de 0x133436c827709ba 0xb6c1fe4931898a 0x9e44eac2dd13a3) (w 0x21cc20584611262 0x253a498c98712d2 0x16bc30185f31346 0x17ce39189a50e12)) (q (w 0x17ca468c8d10a45 0xaf416e87130a6a 0x24c438a897b04f2 0x118402e89d30556) (w 0x25a4439840b099a 0x12822f9c6d9130e 0x1c408146d9887a 0x103609f840c9263))) (q (q (w 0x10420fbc13d03ed 0x4ec0cc4411827e 0x66e09d819a8333 0x10e20cec13b0339) (w 0x99415a4439882a 0xace13282b2856b 0x652158c2650561 0x105421d41958266)) (q (w 0x135620c84d48877 0x11d20f7c13503dd 0x99c1a44475882e 0x56609881588693) (w 0x1022140c2630501 0x4d42cf4137826e 0x167e1ed893c8813 0x64249ec26512a9)))) (q (q (q (w 0x99c49741918266 0x150e2a18008925f 0x222a2c5450011 0x14fc004453d8a7a) (w 0x262a080088a7f 0x5122a0c57d0289 0x16040a2457d8afe 0x16062c181448aff)) (q (w 0x9c20a2c5850289 0x18f427f42718b8e 0x161631c84fe8b07 0x13fa2e3c63f09fd) (w 0x193c2b644ff8c82 0x1576316855c8adb 0x15822b7c6030add 0x170c2b245618b86))) (q (q (w 0x162632385888acb 0x16822e1c6490c0d 0x19242c845a18c92 0x174e32485d28b23) (w 0x15f229ec6490a79 0x1924138457d8c92 0x154e31d855284e3 0x15fa29fc63b0a7d)) (q (w 0x18ec2e4457f8c76 0x2631280088b93 0x155a2c0c6250b01 0x17e42e745578bf2) (w 0x150e2fc85428b9f 0x15622e5c5f90b95 0x16d42c745598b6a 0x16962da85a48b1f)))))) (q (q (q (q (q (w 0x5a2a2c5b50a89 0x52400b41398272 0x4fe09f80168293 0x5a09dc13b002d) (w 0x51c00b413d827a 0x16d63708016828f 0x5a2fcc6ef002d 0x1bcc00b46038d6e)) (q (w 0x189637f80168c0f 0x5a316c6fb002d 0x1bdc00b46398e06 0x3e0078150802f) (w 0x542009c01302a1 0x9a409b4015802a 0x42c49c41378826 0xa240ae842e82a3))) (q (q (w 0xd34164813b0c77 0x275402e82790696 0x102c23085f310e6 0x25d231ec969130e) (w 0x1034262463f81b6 0x4c007813c8c83 0x1926120825c8c8f 0x92c385464f8452)) (q (w 0x1b862e0825e8d6f 0x1bbe12f85490931 0x168a379c5ef0205 0xe9a37bc1ef0a86) (w 0xadc04b42bf857e 0x1bfe1b289228df7 0x1c0e26383670999 0xbdc440c8810205)))) (q (q (q (w 0x24e64c788189247 0xb324aac1030d71 0x25d618082fb00ae 0xdac49cc9390991) (w 0x25e449c497b86ca 0x6f4247493984f2 0xe6a4bcc4a10952 0x2fc4a489a38bde)) (q (w 0x19fc35c89c30e12 0x20644cf859f0d36 0xd9c1a0870f055a 0x1c6c1a587130e22) (w 0x25ec49c83ff0212 0x269631e896904f2 0x274e29981bf0919 0x18ac24a49c99392))) (q (q (w 0x10c410f870b0fb6 0x11ac40c85150a32 0xcac38e89c90e46 0xd9c38d89a511de) (w 0xffc08483fd060a 0x18f413c897b1272 0x30c06085448c57 0x9242a34939820a)) (q (w 0x1494428839892f7 0x269612283b901b6 0x26da4eac4d9133d 0x228424c49b78486) (w 0x192c35b852493af 0x11ac35c89430bda 0x1ade1ef869b0756 0xe6444986e10be9))))) (q (q (q (q (w 0x129c0e789c30e16 0xb8c34d86b70e3a 0x14741d582e707be 0x1ade48c8109055a) (w 0x21dc31387d90931 0x11ac35c807105e6 0xcc4197865d0e3a 0xab435b83fd060a)) (q (w 0x1ade31e871b0c56 0x1b8628c82131295 0x11ac28f8819099e 0x26d23ecc71b0e3a) (w 0x1f64250843d084a 0x21ec32683970682 0x270c35c81030ae6 0xbfc17d869b00da))) (q (q (w 0xeac17382dd07be 0x9dc48c83fd0212 0x97a3ecc31d0a3a 0x1f64387491992c2) (w 0x18f431589690d6e 0x1f6609584008d6f 0x225a3f3c2430fcd 0x252e0098015001e)) (q (w 0x7b44e1c3410991 0x220644082f293b3 0x1ae44df89db80e2 0xab433f870b024a) (w 0xcc418e865d0e1e 0x18ac31e871b060a 0x1adc39183dd07fa 0x26244d346b78c56)))) (q (q (q (w 0x26fe21e893e9313 0x12a423481cf1231 0x79a48cc43d0942 0x129c29a84410372) (w 0x9724eec4830942 0x24b435c49df92ca 0xc9c33f80d1024a 0x23d423584990c62)) (q (w 0xcbc32e83a70e3a 0x1c6c182833105b6 0x1c2c1fe87230792 0x206438889890792) (w 0x18f435b87130792 0x1934291462b8c56 0x1ade2e0825c8c7b 0x1c42428c851072d))) (q (q (w 0x278638f898989f6 0x17bc1cb49e38c56 0x36c428852293cb 0xa341804851848a) (w 0x97202bc0570016 0x176417849e78fc6 0x6dc24845d9892a 0x271a4f5c46713d3)) (q (w 0x25c444b49ed88ee 0x21421d0c3a111fe 0x11ac24a48518772 0x12bc468863e93df) (w 0x14ba257c3b90972 0x27c627189d393a6 0x27ce15580d1074d 0x26724fac4e30a5d)))))))) (q (q (q (q (q (q (q (w 0x152424d49f7887a 0xee41cb49f984c2 0x84429a49fb81ae 0x14d410884ec93fb) (w 0xb7423042118a5e 0x11540d2847493ff 0x280e091885a9403 0x129c34d81cf0e16)) (q (w 0x14c417183e50476 0x9e2502c4830a5e 0x14d41f2c3e307ca 0x11841558394940f) (w 0x28262f9840b0682 0x10a2505c46b0a3d 0xa7c2504a0d887e 0xa942514a0f8542))) (q (q (w 0x102c4da4a11894e 0x284e2058460936b 0x131a50ac15b0859 0x17ca50bc1f109be) (w 0x118250cc2790696 0xad250dc479057a 0x12e17a82f10096 0x286250ec5470c25)) (q (w 0x20e41fa4a1f857a 0x1adc3024a2184ba 0x6dc13984908d6f 0x102c5098467130e) (w 0x2896143842e9447 0x119a513c4cf098d 0x28a616383a700b2 0x225c512c15d1449)))) (q (q (q (w 0x28b620581f51457 0x28be21782a10855 0x271a501c2411405 0x28c62058a1305ba) (w 0xd4a519c8430201 0x240c1a9c3a7016a 0x28d613b83c9057a 0xd4251bc8b70801)) (q (w 0x278a51cc2c90022 0x25e219ac3fd066a 0xe9a51dc273087e 0x10145134a3d8556) (w 0x27964f28100944f 0x97251fc5470c6d 0xf4413c4a41843e 0xb9c4f443d587aa))) (q (q (w 0x145a4f4c46108ce 0x974291821f099e 0x18142fe85c10c9a 0x10f448c830507ee) (w 0x10ac10b851a9233 0x291610f85169487 0x9e2523c47908c1 0x110c2144a49888e)) (q (w 0x293605f89589497 0x267c527c36b09dd 0x111c2774a51887a 0x11e42504a5384ea) (w 0x295e0bd894a94ab 0x4121a9c3530745 0x97252cc08d0192 0x3a41d24a5b8486))))) (q (q (q (q (w 0x297e121825e94bb 0x145a530c43d1485 0x1632531c4e5045a 0xaf44ab4a658a86) (w 0x9d415284ee92af 0x299e116851889df 0x94429a44e789ce 0x25fa535c47f14d3)) (q (w 0x5ec28d4a6d888a 0x29be23b84490946 0x126a4f1c27513c5 0x254c38549b7936e) (w 0x93c128894a92a7 0x29ce121885a94e3 0xecc34d8a710a65 0x22dc52a4a718756))) (q (q (w 0x126c04383f694ab 0x177445085fd05e6 0x17c443d82e105b6 0x282418782ab138e) (w 0x110c38e8a23130e 0xe4c176840b087a 0x21e21887230762 0x25a2170c4db14cd)) (q (w 0x21e4f08819010e 0x2594457c8af0a45 0x87c385867f024e 0x259628a851b099e) (w 0x1c8c40c83b1010e 0x110c50f8a22810f 0x1c4427e8719087a 0x287e1a784cc9413)))) (q (q (q (w 0x1c64521c40b1485 0x282453ac71109fa 0x1c5440c80870e26 0x28c44d3408793c2) (w 0x14544b48443130e 0x282626b82ed0726 0x261c53bc3d3134d 0x29e62218968930f)) (q (w 0x1c4c4c38a7b8a2a 0x278404384d71412 0x78c25540879032 0x90c48c44ab890e) (w 0x1f741b98394930f 0xfcc2fd88770bda 0x1c7453883f3861e 0x13f438c843d088a))) (q (q (w 0x29f60df85329413 0xc444bc84ab0cb9 0x259440c44ab860a 0xdbc2ec4a7f8762) (w 0x1c74187846b07e6 0xec41568431087a 0x1c4453f84fd0e32 0xfce38d88190e46)) (q (w 0x1454388896d1411 0x278415683f309ae 0x21c38d87151032 0x176610984c887e7) (w 0x282617382df0745 0xfe253fc8370c35 0xb8c13c4a81824e 0x1c2c1c18a809507)))))) (q (q (q (q (q (w 0x18bc41b8a818cfe 0xc3c218846b092a 0x1c6440c843d0e3a 0x49c2e089de950b) (w 0x2a0433f870b0c0a 0xc3c28d867f843e 0x206438884fd150a 0x252a4efc71b0e46)) (q (w 0x29b4170867f0956 0x2a144ef871d0a36 0x1c8c38884fd0e32 0x12ae38d881913c2) (w 0x252c1e98a7d134d 0x13f438c82e10886 0x135c28a817f0e22 0x21c1f987130956))) (q (q (w 0x21e38a881913c2 0x295a1f9c3051189 0x12ae25084a908f6 0x269a33fc4850a61) (w 0xf4c462c2790906 0x265426249df8696 0x21c53c862a932b 0x278252bc81913c2)) (q (w 0x22ba53cc81914ea 0x22ba449c70b1126 0x15f420182470212 0x1c2c3ed819f066e) (w 0x10ec3078a6d1296 0x5bc38884fd0e32 0x147c32888a10932 0x29d438d846b1332)))) (q (q (q (w 0xa3c28086d70e2e 0x145426d84cf0e46 0x18ac52b851b043e 0x5be043881913c2) (w 0x100c084812b1125 0x5bc18283130cba 0x87c28a84cf0e46 0x20640438a570a36)) (q (w 0x1976084895282df 0x146c26d84ab12f1 0x1c7445b84470a2a 0x18ac13989e302de) (w 0x5be40c808713c2 0x21c4f089090c55 0xffc19b865c8957 0x12ac53c465d87fa))) (q (q (w 0x275a255c16f0756 0x197419b85bd0fb6 0x12ac38d846b07fa 0xc14152851b043e) (w 0xeac19a871d07fa 0x2784315872302de 0x29ea0b7c819010e 0x20644f0862b09ae)) (q (w 0x9e2043c16f010e 0x1b44aa416f88f2 0x12ae15c8278866b 0x244a32ec1b70331) (w 0xaca36bc27509c6 0x9e22e8c8670ba2 0x27d413c471793e2 0xf541d3489387a6))))) (q (q (q (q (w 0x254e02a82fe9213 0x291a4aac28305f5 0x2d41d049998572 0x7740ef85468743) (w 0x77e0fd840883bb 0xd042f98a2d0999 0xb041628713072a 0x1c642058a230556)) (q (w 0x21c387871109fa 0x25f42fd85ed13c2 0xd3413c49d78e2a 0x19344b3852493e3) (w 0x1c8c38d846b0bfa 0x172c31a84d48bfb 0x275c2fe897c8c6b 0x1fa22fec71d0e2a))) (q (q (w 0x1ae4384898b06ea 0xf4c49583a28e13 0x132410985170886 0x85c28b492b89ae) (w 0x259e2218283085a 0x21644c5c2e50741 0x259c1e98279134e 0x1c24389892b0696)) (q (w 0x1c3c302832709ae 0x25f44b58921010e 0x1c5439085fd0e22 0xb0451145fd93c2) (w 0x1fcc15282fa8e13 0xb044ab8a190506 0x205c2fe497d8816 0x275e03682fe8bfb)))) (q (q (q (w 0x17f24faca3f09a9 0xbea2fec71512e6 0xb1417f4a198542 0x28b626c84c49447) (w 0x233a51fc2df0941 0x111c4bc48cf863e 0x2592523c279064a 0x1c8c27e8719087a)) (q (w 0x290e21e8a4292cb 0x13124d6c2731359 0x25943884a578696 0x259639085fd0e2a) (w 0x12a23f6c7ed0c09 0xd942f9417b82f6 0x277c26245f39006 0x15c2f9840d059a))) (q (q (w 0x135c502809704f2 0x17cc20686fe80af 0xc7c4b18279134e 0x135c28a8447133e) (w 0x111c4cf80568be7 0x1c3c2f984d70a2a 0x1c844b28973010e 0x15e2fe89e10e2a)) (q (w 0xc0a2f9ca3f12f1 0x205c02b45fd8556 0x137c0f984c880af 0x226c016894b112e) (w 0x10fc250842d090a 0x205e16e890e83e7 0x115244dc60107f1 0x64c22d49658562))))))) (q (q (q (q (q (q (w 0x1c3c384896a8327 0xec438989e1010e 0x1c4438a80570e46 0xd3c51582788e13) (w 0xe9449282c3056e 0x18ec44b4973874e 0x25ce4b980eb01d2 0x110c142815d0859)) (q (w 0xd2c1a78279112e 0xe9c1d282c3056e 0xcd445983f893bf 0x187430d8327106e) (w 0xcd2459c0870e1e 0x25c41818305128a 0xa2445989410556 0x34407580e9112e))) (q (q (w 0x1c644b9840513be 0x1a6c1d5881909fa 0x1c8c1d887130786 0x21c387871500ae) (w 0x1c6c38e871113c2 0xd3c52e43358e12 0x574144842c8e13 0x277c07588970e37)) (q (w 0x1c2440c8335087a 0xec438983c30d36 0x15c1d587150e46 0xcd64f080870e1e) (w 0xc9421f89a10859 0xd2c44b82790512 0xe9c1d282c3056e 0x1c4419a896a8d37)))) (q (q (q (w 0xcd638a871112da 0x292a38ec2c50331 0xb9413c47238506 0x111411785169167) (w 0x206426b8a7112d7 0xcd44f080570e2a 0x5fc538496d8e26 0x1c6427a872109ae)) (q (w 0x15c19a89e112da 0x1c5a389c7130e2a 0x277c4b3892b1316 0x25f440c84d7134e) (w 0x21641d083a29257 0xeac4954967856e 0x1c4c4f0833500ae 0x221a495c0870e1e))) (q (q (w 0x252c443c28902ba 0x13240598209112e 0xe8244bc88b074a 0xd3c13c869b064a) (w 0x121424188970696 0x7ca1d0c52f0a66 0xc0421482c3097a 0x9e4141843f05f6)) (q (w 0x137446784dd12ce 0x15c1d5892b0742 0x21c3878713066a 0xc0202bc96913c2) (w 0x248402b41f3850a 0x217c1fe40578e2a 0xe864258236866b 0x146c34dc2170859))))) (q (q (q (q (w 0x206438c84430506 0x1c7c315871109fa 0x15c043870f1312 0x21e1b5827880af) (w 0x2002315c0db072d 0x2c409c47138816 0xec453940318062 0x8a43f683f88e2b)) (q (w 0xb5c1af82028e33 0x3e407b816b0352 0x80e43b82f48353 0xd7e1d8883b14bd) (w 0x1492400c40b08cd 0x258452f4819848a 0x10e621c8510912f 0x144606e80e10a89))) (q (q (w 0x2486111824704b9 0x91c12e82050a45 0x7440e985409257 0x90c4138a5e9297) (w 0x37c071854292cf 0xf7c1ed827892d3 0x280a4b6c3fd07bf 0x88412e49738766)) (q (w 0xf8c479497d847a 0x221619988849313 0x262e0e881d30289 0x14ca4d0c2270a8d) (w 0x2d41d142098412 0x93c29949df874e 0x280e1d583f493c3 0x27aa502c32b0801)))) (q (q (q (w 0x129a4f5ca130816 0x35c0814a2b8372 0x292e1418278947f 0x21417f485990b2) (w 0x29761e983a4810b 0xbea527ca4f0a29 0x63c4024a71864a 0x209c12f480591fa)) (q (w 0x2be057813c94e7 0xea41d383651505 0x29e60d188b894eb 0x486120812104bd) (w 0x29ee233865d08c1 0x29d2540c61708b1 0x2a0e18182ff053e 0x22e2542c1531265))) (q (q (w 0xfea0aac15702aa 0x145a0abc8fd0c02 0x11921fdc1f70416 0x230424d4a8788d2) (w 0x2a262ca81c69183 0x672545c2ab08b5 0x10c424b419d80aa 0x2a3e0eb8a5e951b)) (q (w 0x2a1e24c8185150d 0x2972472c28511c9 0xc0252ec2790696 0x2a4619289790542) (w 0x217a549c43d0855 0x215a54ac40307b6 0xa841464a978506 0x2a6622384a0851b)))))) (q (q (q (q (q (w 0x2a6e23182df08cd 0x196a46ec1d911b9 0x199254ec07300fa 0x2a7654e86c100de) (w 0x1d1c35e811b0cc1 0x1b0406a86a2953f 0x3543574aa18e52 0x118a551c7370d9e)) (q (w 0xc3c1794aa588f6 0x1d0403e86bc954f 0x4c00786249553 0x4c00786dc9557) (w 0x4c3014aad802a 0x1b7a557c015001e 0x2ac60078013002a 0x128c25482e5091d))) (q (q (w 0x2ace517828a891f 0x10aa55ac40b085d 0xd941a84ab78816 0x13b647584ec9573) (w 0x13aa475ca7d0a5d 0xecc35a44eb89da 0x22dc25444ed8762 0x1cbc1d9869c8d6b)) (q (w 0x2aee23b84a294fb 0x2af62a3860b026d 0xbca178c2ad05e1 0xf0c3ce4abf855a) (w 0x14c2276c4ed0d4e 0x136442f4ac189ae 0x18362c4860c9587 0x270a246c2e70919)))) (q (q (q (w 0x13b445149c3899e 0x228e23586cc89db 0x1236298848d0a65 0x9e2562c1250cf9) (w 0x2aba198c331066e 0xf4c1f34337836e 0xdac1f282e310ae 0x4241828402958f)) (q (w 0x1704450825f0936 0x76429186550ca2 0xea564c6b90d7a 0xfda00ec29d003a) (w 0x1bfc1fe4acb861e 0x78c0f28aae959b 0x9d445b8a3a959f 0x11dc4fe88029477))) (q (q (w 0x14c456385349007 0x2b1e21e84a293fb 0x3b2515c4851455 0x11240bd4ad180b6) (w 0x2b4e093867c82f7 0x25fa56ac8b707f9 0x138c0bf497f8892 0x2b6623b853095af)) (q (w 0x1b0a533c4e514cd 0xab43624adb89fa 0x2b7e156839895bb 0x2642570c33904f1) (w 0x102c4cb4ae388ba 0x5640a181ee932f 0x2942a1858d0b46 0x72411982370042))))) (q (q (q (q (w 0x16dc3fa85a9038e 0x8da572c18f04b6 0x1fd42d481c9008e 0x96c57285b715cf) (w 0x63c5734ae5831e 0x2ba60c7845695cf 0x2bae263840b1225 0x4a402a82e90cb5)) (q (w 0x1b1c0cc883707ea 0x148c56484650ca6 0x1af412183ab05ba 0x2b1432d42e98d76) (w 0xc144db81090126 0x5f40cc805105d6 0x1194226814b0302 0x1ae40ec86bb1426))) (q (q (w 0x14621886cf0d7a 0xec418788c10a45 0x1b0436283fd0d8e 0x14415c82bd05b6) (w 0x10c436786b903b2 0x14635d86bd0486 0x126c17483f114bd 0x22840a5818102fa)) (q (w 0x1944363844d0b82 0x148c5648a130caa 0x90c02883ab05ba 0x135c26c86d504f2) (w 0x1aec2188aeb099e 0x1b3c35e86b903b2 0x136c0ad8aae8127 0x2aba0c0c40b098a)))) (q (q (q (w 0x102c26d82e9930a 0x131c0f882e887e3 0x27c21f8c40b07e2 0x65c50986030572) (w 0xa0c14483f1036e 0x9e41a6860287e3 0xfc42338a9b058a 0xfc614182890816)) (q (w 0x60455784450855 0xae450984810303 0x131426c84db04f2 0xfc6141840b07e2) (w 0x7040df80fd0d31 0x1b542348491134a 0xfc61f8886a8903 0xaf4145800d06a1))) (q (q (w 0xb1c301465184f2 0xba2460ca39069e 0x23045098467036e 0xfc42058273050e) (w 0x27c643584db09b2 0x2a6c5098445066d 0x27c413c8651133a 0x136c26c83f10816)) (q (w 0x6dc0c0433790d6 0x606435840b1426 0xd4328c1f50c05 0xb7c36c80510856) (w 0x2a6c0c082db05ba 0x136c26c84cf04f2 0x14620584cd10d6 0x133402882870ca1))))))))) (q (q (q (q (q (q (q (q (w 0x14636a840b066e 0x21ac028840b1321 0x11fc412887280a3 0x131c0f88985155e) (w 0x119a0c0c40b09ae 0x1440cb846315c6 0xa1e205886b0302 0x110c51782150a35)) (q (w 0x2a6c14384d904f2 0x7c44c28aaf032e 0x102c435818100a2 0x119c54d88c0850f) (w 0x604028800b07e2 0xa1c38184cd10d6 0x65c17443378816 0xa1c26384db066e))) (q (q (w 0x102c435818100a2 0x11e421f827880a3 0x113c13989ea8303 0x1c0c26d84df0302) (w 0x284c55781f1098e 0x10bc0bc805d032e 0x65e02887f30816 0x53c0cc42878cba)) (q (w 0x24a19bc19705d3 0x13042788443087a 0x1fcc19b828706ce 0x574301409380a2) (w 0x131a19bc0b7050f 0x14740cb83370126 0x24e028840b085e 0xa1e21781f5050d)))) (q (q (q (w 0x21aa19bc3ab0a69 0x131c04986d509ae 0x102c0cb8287099a 0x285c557409380a2) (w 0x1fcc217817908fe 0x102c049846300a2 0x2a740ed88aa832f 0x235c16280950cb6)) (q (w 0x54c3f98431050e 0x11a42338051085e 0x1ae4205809308c6 0xa9415384f1098e) (w 0x10bc0bc844f04ea 0x53c36780510fe6 0x2a6c24881c1037a 0x102c0498463032e))) (q (q (w 0xa1c02d8480854f 0xd2c1b486c50d76 0x136437f8703098a 0x1fcc153844304f2) (w 0xaac54d846300a2 0x65c205809308ce 0x2abc0f88702832f 0x5e40cb8aa50302)) (q (w 0x118c02887f3085e 0x3ba028c40b0126 0xb0417f405b80b6 0x9540a782568127) (w 0xf941288536832f 0x95e152844e84ab 0x1ea2143c381070d 0xa1e14386950706))))) (q (q (q (q (w 0x7da153c7e50efd 0x2de10584c1016e 0xa1e14382a70f15 0xa9e34383830ed1) (w 0xd9e34983830f4d 0x2a721c0c85f05fd 0x1b421c3c3290676 0x4a445f43f180a2)) (q (w 0x13061398a908903 0x194613982cd0fbd 0x1b1a247c449091d 0x197640f865b0252) (w 0xfe235cc47d0a69 0x13a413c47e5861e 0x904091883c89d3 0x197632e8a9e903f))) (q (q (w 0x271200ec1670039 0x54323482589ba 0x20f61928a988c8f 0x174231ac4190c69) (w 0x52c24745d184ca 0x1bee13986fa891f 0x12ba0aac13102a9 0x13c426344af848a)) (q (w 0x3407644f18e06 0x13f439948ab8016 0x1fcc205899a917f 0x26461608a829183) (w 0x113a4cdc83707e9 0xafa4e2c42b145e 0x66215fca5d07a6 0x27c6231846100ba)))) (q (q (q (w 0x284c02e81b10331 0x287421d4a3990e6 0x118c54d8490943b 0x2a7e12985329523) (w 0x3c00980150c71 0x2ace559842e955f 0x2b1600582c50a75 0x116a564c2ad0735)) (q (w 0x13842654ae3855a 0x186630c845a8997 0x2bae24284eb0cfd 0x70a019c033018d) (w 0x232035c48b00d6 0x5409f41c38af6 0x4e2245c00f0026 0x16042d9457b802a))) (q (q (w 0x11341528a1895db 0x286605e8544889b 0x125a577c2a50a35 0x76c32d4af188d2) (w 0x2ace0ad8ab295e7 0x270e1cb89c30a45 0x1b3257ac2c1012d 0x2be63688af780a2)) (q (w 0x2bee116822f0915 0x96a57ec3770209 0x4ea12dc1c90b2a 0x1b8a57fc015001e) (w 0x1b8e00a8013001e 0x204c580c0d50d4d 0x2a0440d4b038206 0x135c28b4a81831e)))))) (q (q (q (q (q (w 0x1db4156878e960b 0x2c060728b00960f 0x1dda584c5130cfd 0x3c3764b0b80e6) (w 0x1caa586c013002a 0x2c3e34086bb017e 0x2c460e488091025 0x4c00a800f0c0d)) (q (w 0x2aae00a8aaa9627 0x2c560e4884105e5 0x2c4258bc2ab08b1 0xcb42544b1180de) (w 0x1fee03e87fa9633 0x76412f4b1b9596 0x2c7e08a868c963b 0x2c8620f81690875))) (q (q (w 0x2262591c07d0ed9 0x1bc44a4b2580fa 0x1c8c13c4b2783ae 0x13542d286369653) (w 0x1d322d2c1ff03de 0x2082595c8f70fb6 0x11ac574496192c2 0xe861d08398965b)) (q (w 0x13d411e822315c9 0x54c4e24b2f89e6 0x6140cc81c70296 0x102c509887300ba) (w 0x1e2c14387189663 0x1e3238cc6890efe 0x1a942e083e514be 0xeac1fb881f0c0a)))) (q (q (q (w 0x2cce0378102903f 0x297c3a14b3581ca 0x100c0e78109166f 0x2ce648b82a10952) (w 0x16dc36185711025 0x1b41e68b390efa 0x2ce6201810905fe 0x149432a85c1166d)) (q (w 0x11a459c86a5048a 0x2b541d581cf141e 0xa8425484030212 0x245e45b891704f2) (w 0x172a588c18f1621 0x91c4bd4b378776 0xefc1dd85cc92f7 0xe361c6895c9673))) (q (q (w 0x2af24aec3bf166d 0x134629084d109a6 0x98255ec1711439 0x840ac4b379192) (w 0xfe259dc1c70392 0x125618c84950536 0x26820d2c1a50fad 0x97c403823f047a)) (q (w 0xc3c47649a183b2 0x12541d883bf0776 0x228441b88f911fa 0x16e42de85bf0c9a) (w 0x1a22476c46b04be 0x28bc13c4b3d822a 0x15042c48b3a967f 0x18840d28b3a9683))))) (q (q (q (q (w 0xb642e685cb0b1e 0xfdc21a84330712 0x20dc24d849907f2 0x6962de85bf1142) (w 0x1f84279840b0f11 0x20c32b44338f16 0xb6616c8472886b 0xf0c3be87090d49)) (q (w 0x277a239c3ab0762 0xa404a458f8582 0x18864b888348053 0x266a5a1c2c112e1) (w 0x148c45786530a1a 0x141c2828a208ca7 0x27cc22d45058ca6 0x141e2d48615046e))) (q (q (w 0x194e04082c305fd 0x145a4cdc0e10a71 0xcec2534a21887a 0x3944a74b458cce) (w 0x253e15582c10efa 0x11cc1d380eb0c41 0x18861d8877d0756 0x1df4352834b119e)) (q (w 0x133c1d883c30992 0x119423485210a4a 0x16e42f6864d129e 0x90c08e825d0b6e) (w 0x25c13a8916968f 0x73c41049178652 0x195414f85c10952 0x9e40c085210fe6)))) (q (q (q (w 0x11e42638703099e 0x90c439840b08d2 0xffc1ed83308303 0xb7c4bc48218806) (w 0x10f428e86210db2 0x233a310c3c30d4a 0x2464310897993aa 0x207c3ff4621823a)) (q (w 0x13343818350903f 0x2d264ea88b69233 0x270e326887b1385 0x41e11b884f020d) (w 0x1712198c3310805 0xd8c04d801f052e 0xfdc29182d7008a 0x3dc081810107ea))) (q (q (w 0x152c41b864b01f2 0x8d42d785a90ade 0x11612280d50786 0x26e12782510dcd) (w 0xcda16bc4411575 0x20dc24c83f708d2 0x15be2de85bf1142 0x250a1c4c3890b99)) (q (w 0x28441e945ef8bde 0x3941d3877c9287 0xecc3154b4b81a2 0x2d3e26b8532969b) (w 0x267a5a8c8830a35 0x2b1c2348521099e 0x1da25a9c7830f0e 0x275435a4b5580fa))))))) (q (q (q (q (q (q (w 0x2d5e3c187871106 0x1f43b4894f1505 0x3943be80d100da 0x2ba45138520929f) (w 0x2d665458a82944f 0x15044cdc0dd1335 0x2d76241827896b7 0x14525afc4e3119d)) (q (w 0x135c5a783e50886 0x16453d4b618f06 0x1da416088011506 0x102c388806d00fa) (w 0xb04553876896c7 0x1bfc38b4b658556 0x14ca5b3c27504ee 0x11a45464b6987a6))) (q (q (w 0x1e403a8542951b 0x2db626e853296d7 0x126424b82990875 0x129a5b7c1a7035a) (w 0x199c19d8b7188ee 0x73c0ec81d70f0e 0x199c0958a3696e7 0x28de0ec81d70f0e)) (q (w 0x2cfe20584dd167d 0x9045a783e10d49 0x20240e44b758476 0xec407289c29013) (w 0x41403d851096ef 0x289441a4b798202 0x249415e82c704f2 0x2d8c08180d11696)))) (q (q (q (w 0x20d63f0872b0866 0x101427881f90811 0x74c0e881ed01ba 0x2b9441582370a0e) (w 0x1df441a8785031e 0x14141d583b108e6 0x1b943c0875709ea 0x15c438884ad0f16)) (q (w 0x47412e85b70b52 0x1dfc395878d0486 0x289615683a088e7 0x1e2a239c4730d85) (w 0x11cc5bdc78909e6 0x235c02c8a8288e7 0xb0453d8b7d88ce 0x2e064ae898a96ff))) (q (q (w 0x11ce3c588c908e5 0x218e072886316ed 0x23262db85b90b52 0x2dde116822f0dcd) (w 0x2ce45bc80bd0a21 0xd2c4d8438f871e 0x112422382790dce 0x129c254847b08f2)) (q (w 0x2e0e26c851896f3 0xaac32585ed1365 0x111c23480970a4a 0x199c1968b19094e) (w 0x261c52f8a8f039e 0x47412183b11192 0x6c45a340978efe 0x2d1e395821316ee))))) (q (q (q (q (w 0x2bd657a84470a35 0x106c57a849f0a35 0x2d1a24fc49316a2 0x2d6224fc49f043e) (w 0x71c03680d10842 0x63c40d878312ce 0x185424f87850c42 0x73c12f85b70fea)) (q (w 0x1df43bf811d0486 0x11cc3618711012e 0x207a24fc72b0f1a 0xc94333834b03ae) (w 0x2de4182832d119e 0x233a40fc77f0e56 0x34420684a7124a 0x289c11b862108d2))) (q (q (w 0x7b42d486150c9a 0x97441585b70b72 0x1df43bf811d0486 0x18863c2818f012e) (w 0x10240aa81d3038d 0x8dc0fd80e101ba 0x90c3fa85a90466 0x136452b482b831e)) (q (w 0x1bec223827914af 0x2a3c333832d1632 0x1b9c0cf882b0b6e 0x2d4420d840d131a) (w 0x1e142478621043e 0x25c3be849f103e 0x1cac3c087570926 0x47425684730f1a)))) (q (q (q (w 0x25e388877f0d86 0x127e0d881bd08c9 0x11ac57388ed08b1 0x97c2db8615031e) (w 0x2582310c24303b2 0x2d2c23283ab08d2 0x15c412d8103030a 0x474121825f0b6e)) (q (w 0xc14543425b8efe 0x1b44a7809312ce 0x16f445085b70bda 0x47412181d904be) (w 0x130c478481f8582 0x34410f8467043a 0x96c0a981850172 0x72c45e81050206))) (q (q (w 0x18843c282c1103e 0x23242b887f50efa 0x1e1c0ec825f0b6e 0x90c3c08757012e) (w 0x1b0c08e872b0f1a 0x169204bc7110efe 0xe5c291835b0152 0x213443d864d046a)) (q (w 0xec407288130ae6 0xbdc155825a8153 0x3140aa84230442 0x8c00485630b06) (w 0x21dc08181cb01ba 0x6340c385710fea 0x97c45e88310b6e 0x1f437287810eae)))))) (q (q (q (q (q (w 0x47438880970ed2 0x11cc28084ad0d86 0x1cac3bf878d0486 0xd2c4c784c881bb) (w 0x160e13c815589b2 0x2de433383330672 0x1df406e81cf03ae 0x25c3b4807d0152)) (q (w 0x12b4361811d0e22 0x1e3412184730a02 0x141a06ec72b0efe 0x10843528a1107aa) (w 0x289c5a980d508d2 0x18543268103039a 0x16dc2dc85710fea 0x124c10f821304ba))) (q (q (w 0x1e140c788bd039e 0x1f4054877d01ba 0x47438880970ed2 0x11cc28084ad0d86) (w 0x1cac3bf878d0486 0x12a42438a488b4b 0xccc5704487894e 0x2e0c243c4871057)) (q (w 0x106c206898d0dce 0x11cc24785a516a2 0x90c45e81cf0926 0x63c2408667023a) (w 0x1dfc3c680dd0f0a 0x25c3b4807d0e56 0x2d2a06ec7110d86 0x2d9456584818756)))) (q (q (q (w 0x15c443b88370206 0x20142db85bf0f0a 0x1e1c0ec830f04be 0x1f4054877d01ba) (w 0x47438880970ed2 0x11cc28084ad0d86 0x1cac3bf878d0486 0x2a60c78232812f)) (q (w 0x8dc11980a503bd 0x193427c8b5281bb 0x261a0efc2430b72 0x2a9407d840f0756) (w 0x40c06880d50d4a 0x6ec333812f00de 0x2ddc0f181b10372 0x1b0c388809708e6))) (q (q (w 0x73c12f85b70ae2 0x1dfc395878d0486 0x13e45a840fb8e86 0x25c3c4847301f6) (w 0x1e0a07dc7870e86 0x2ddc23d8ac709f2 0x4be04b878908e6 0x4bc2d2c89d16a1)) (q (w 0x25c239878701f6 0xc5449e40fb8e86 0x8d403c80750142 0x1fa41af89b31596) (w 0x15c41d880e51026 0x20dc2db85ed0b52 0x90c0ec825f0b7e 0xb045aa8b64825f))))) (q (q (q (q (w 0x40c1c783f89193 0xe3e03e830f1596 0xe3c3b4881f04b5 0x1e043ab821f0d12) (w 0x23242df88370ae2 0x1b94228812f0efa 0x76412f85b710ee 0x1c44395878d0486)) (q (w 0x2dc28c425b8efe 0x3440a9821d11e2 0x41408181cb0172 0x1fd42b88473103e) (w 0x1df4121825f0b6e 0x1dfc3c68451025e 0x2de0ec86e50e56 0x1f456584810205))) (q (q (w 0x232412d80b70ed2 0x21dc41b812f0efa 0x97c2db85bf0ae2 0x1b9422880fb03b2) (w 0x1cac3c682430efe 0x2de36187430e22 0x78c40d806f0ccd 0x16dc0ef87f5039e)) (q (w 0x90c10f8b7704ba 0x1e24239872b0f1a 0x2d2a07dc787012e 0x3ec2d2412f8556) (w 0x1c443c2809708e6 0x1b0c05b87850c42 0x1dfc39587810eae 0x22d43a187110f1a)))) (q (q (q (w 0x1e2204bc77f0e86 0x102c50b40b789e6 0x8dc4d4839881f7 0x97c2db85a90bda) (w 0x1df448e86a50482 0x77e1d583d307ca 0x2da12dc33911d1 0x27f21c7c09701f6)) (q (w 0xb5c50886e70366 0x11dc51c887316e2 0x1206182871888e7 0x1f841c78473016d) (w 0x284a1c7c0970f16 0x11a43b488730e3a 0x22840d28497061e 0x1d5c2db85bd0fea))) (q (q (w 0x69620d84510f02 0x14d4299847d167d 0x8ec12086a507ca 0x28bc21881a504be) (w 0x1cac373815b0856 0x3ec20581d90a3a 0xc5418c8388834b 0x16dc28783f51342)) (q (w 0x166c3fa83ab106e 0x6140d981c70a6a 0x11fc4e2887302a6 0x1d5c20581a50296) (w 0x1e2c39586e50f02 0x1f8405b878703b2 0x25c3a1877f071e 0xac20d2c78b0e22)))))))) (q (q (q (q (q (q (q (w 0x162c16882ef0ba6 0x2cec1fc897308b6 0x1fd430a8ae7106e 0x16dc2df82270a1a) (w 0x97c45e8ae50d4a 0x1b943ab823b0136 0xfd2168c72b031e 0x170441b82610a1a)) (q (w 0xeac574861d0c36 0xb44298853308d2 0x53426f8a17080a 0x2ba2168c4ad0e56) (w 0x185441b83f907e6 0x2b942db85bf0a1a 0xb5423a42ef84be 0x238c16acae908b6))) (q (q (w 0x188c2c58b3b0b2e 0xbbc11f85470afa 0x11040ad842b080a 0x2cbc16886e702c2) (w 0x1dfc37287810eae 0x1cac0c7878b0a3a 0xb4625684930836 0x16dc11385a901b9)) (q (w 0xbbe0c7825f15ca 0x1a941f2848111d1 0xbbc11d82410a6a 0x12b4168819f090a) (w 0x1e2c37287810eae 0x1e2c05b841b0e56 0x8dc06c840885a3 0x237c16a40d98466)))) (q (q (q (w 0x1a9431180d90b5a 0x285c1278547080a 0x1474372878103f2 0x366256872b031e) (w 0x18740c185c11481 0xa2c2028ae9007a 0x10ac21684691266 0x56c25184a91632)) (q (w 0xce4254403d8882 0x120c4874183887e 0x36426485310a66 0xf437381f109be) (w 0x3660c184930e56 0x14cc24184dd04f1 0x90435283e50a6a 0xeac512428b8476))) (q (q (w 0x2094297877d123a 0x9443b4827909ba 0x129c4fe832d0666 0x63c14580d9090a) (w 0x2dc06cc1830e56 0x75c0e981d10cce 0x1e143c582d1039e 0x142c24b428b8fc2)) (q (w 0x22841778ae508de 0x76412f85bd09e6 0x1434501853485a3 0x16dc574826108d2) (w 0x166c3fa88e3106e 0x162c09b8b3b0b2e 0x63c2a3857d0c16 0xaac17e42d5895a))))) (q (q (q (q (w 0x10141f2845b0506 0x54c23489c50a6a 0x71c0ea876900da 0x2284182830f1036) (w 0x16f42b787f50c2a 0x58411382610b6e 0x8ec0ec818f05aa 0x904352823d047e)) (q (w 0x1e2c3c3841b05a2 0x1d5c3c086e50e56 0x1e143f0828b016e 0x1dfc3a1878b034a) (w 0x2dc20d2c711012e 0xfdc5bb83050372 0x97c2df88370b0e 0x2b044d3823b0756))) (q (q (w 0x7563c1889d08ee 0x14641fb821f0d6d 0x1df427186a50766 0x224c13c809b0476) (w 0xc14199844913fa 0x2dc455d8a110cce 0x11dc0ea81cf03ae 0x16a44e6887083ab)) (q (w 0x89e12f85b7113a 0x135c2c3867f16ed 0x20a2145c23b113a 0x21c42c381ed043e) (w 0x1cac0c7889d0e56 0x1e14206828b05ab 0x146a0eac78303aa 0xcce0dc828b96ee)))) (q (q (q (w 0x2bbc1fb821f0fd9 0xccc29a89fd0756 0x20bc55d8305039e 0xcce0ea843d08ee) (w 0x151420884ad09fd 0x54c01080a50856 0x2b9c0e382370466 0x22f42db87f50b52)) (q (w 0xce60c7841b04be 0x199c242803d0dcd 0xce40e781d7158e 0x140439586e50eae) (w 0xf63c2843d14c6 0x283c4ce8b5f04a9 0x10a437384850db2 0x1a945b08411130a))) (q (q (w 0xccc01e823b0482 0x75420d843d14c6 0xf9a0eac77f0e56 0x2b2c3b482c10dae) (w 0x22944d382dd0756 0x8bc5bb809b08fe 0x1e0c27c87890b0e 0x97c2df88370f0e)) (q (w 0x21ca199c77f0476 0x161c5bb847f0366 0x110c0ef852e8713 0x29b43738a6309ca) (w 0x7543c381d90666 0x1cac3a180970e22 0x246c24b438f834a 0x2ddc1c784690a56)))))) (q (q (q (q (q (w 0x8ec12f85bd1142 0x6940ea878703b2 0xe3e3a18711012e 0x1a9439580d50d85) (w 0x1df446486c287cf 0xf9c11a84b9169a 0xe3c12888a50d4a 0x17b419983890f12)) (q (w 0x97c2db85a910ee 0x7643bf872b0476 0x1d0c0d281d50f0e 0x1e22199c0970e22) (w 0x1e0c5bb84f90b0e 0x11fc560889c8713 0x1b9a1c4c7830712 0xe3e29884e514da))) (q (q (w 0xe3c23485ab092d 0xfce5bb85bd1142 0x11ce13c83e511e5 0xe3c23e828b0886) (w 0xfcc12f82410d4a 0xa0c34d428b8e56 0x15bc187851b0ed2 0xfce22181d904be)) (q (w 0x63411885d10731 0xa0c2168153038e 0xc541fa87690716 0x1fd42f68837061e) (w 0x1a242db85bf0ade 0x1cac3c0821f04c2 0x146c221828f03b2 0x90435283d70efa)))) (q (q (q (w 0xeac0ef844307e6 0xe24145847f0a6a 0x1dfc39584510666 0x6940ea878703b2) (w 0x6363888743012e 0x77e3c1840d044d 0xc3c35280db0561 0x126c04d845b08da)) (q (w 0x10c422284b7092e 0x77c20d83390b8e 0x2942a1853f0baa 0x71c11b82330042) (w 0x16a430a8ae71142 0x22f42db85bd0fea 0x1b943ab823b04be 0x1e140c781d90a02))) (q (q (w 0xf5c4ca42278e56 0x227426b8b67169e 0x10340ef82410d4a 0x63c3c381d90f06) (w 0x11a41c741df8f0a 0x16f421888a1092e 0x1b943ab825f0672 0x1cac3c281d90a02)) (q (w 0x1394246428b844e 0x2d8420889850dce 0x106c14582410d4a 0x7543c3822703be) (w 0xac2145c72b0efe 0x12dc03f845b01ca 0x14fc2e3855b0baa 0x11b4187831b0a86))))) (q (q (q (q (w 0x125c24d8021014a 0x22840e382370466 0x1fd42d4861515ce 0xce42db85bd0862) (w 0x63c0ec825f117a 0x87c28d407f8836 0x71c3fa85b704c2 0x1e1c0ec842b02a6)) (q (w 0x110c503433383aa 0x125455e43338666 0x16dc3138261092e 0xe262cd87f5106e) (w 0x71c0a98a2f08e5 0xccc23484890712 0x8f43528b610822 0xa2c0cf807f0482))) (q (q (w 0x63c11381df0836 0x1e1c0ec818d0f0a 0x1c440d2850103aa 0x1cac37287810eae) (w 0x1fe04b87430efe 0x1fa04bc25b140d 0x1fe3a1877f116a 0x168c0c0822303dd)) (q (w 0x2845b5818503da 0x1fa44098237046a 0x15c4256824301ca 0xf341fe41818b52) (w 0x35449286a5116e 0x1df45b1810301a2 0x1b943ab85710302 0x102c03f87430e56)))) (q (q (q (w 0x5bc25341818d86 0x199c19d8183159a 0x16dc52f8a8f039e 0x1fc3a1872b0302) (w 0x140c24b416f8816 0x228459884690a42 0x16e42de87f50c9a 0x1e1c0ec8a5f0b6e)) (q (w 0x1d0c395824302de 0x2d120b7c7e10f16 0x11c417781cf03ae 0x1b943c0875708d2) (w 0x1d0c395824300fe 0x192c2688ae88303 0x16a40e981d111be 0x90c11b89670b5a))) (q (q (w 0xd2c56a418d831e 0x1df435283d5074a 0x34436180e501aa 0x1e1c51d8181031a) (w 0x12b40b7878505a2 0x1fc37287810eae 0x1e2c3a1872b0486 0x1e3438887e10836)) (q (w 0x1f6205bc78b016e 0x1f4409416f879a 0xcac09584028303 0x1f43338769031b) (w 0x6960728103166a 0xc9c52f81c50205 0x26cc1d085f50b82 0xb041d5877d01ca))))))) (q (q (q (q (q (w 0x26b448b88ef0556 0xff20eac2430652 0x199c4e1833b0756 0x8d4547889d03da) (w 0x15cc2b8884d0b6e 0x1e0c12180e51026 0x77e0ea876900fa 0x108c1e6812f05ed)) (q (w 0x21dc08181cb07ce 0x297c2db85710fea 0x1e3403f87430e56 0x4be38886c300fa) (w 0x111c23c890704f1 0x199c19d84a9094e 0x1df409781cf03ae 0x1e0c0ea876903be))) (q (q (w 0x1e3403f87430e56 0x7563618711016e 0x1da418283870405 0x23bc1fe85b704f6) (w 0x85c528825d085a 0x10f428d8a43043e 0x1e34121807f03aa 0x1c4405b87430e56)) (q (w 0x7b41dc89c283ab 0x3940d282350d4a 0xf341f3810283bf 0x89e04983fd00da) (w 0x214c42f834b0ffd 0x1da2145c22704b7 0x77c3be828b025e 0x90c03f8783113a)))) (q (q (q (w 0x16a42b885b90d86 0x1e1c0ec8a5f0b6e 0x1cac3c6871103aa 0xee4315412f8e86) (w 0x8d435287890972 0x77e07281a503be 0x40c0e580230a21 0x12b45b184ff1062)) (q (w 0x1c4439586e50eae 0x2ccc333428b8836 0x89c429832b1696 0x9e2113c72b0582) (w 0xf342cf83fd09de 0x1da403e810307ce 0x1df41458a35044e 0x16a42f6812f03be))) (q (q (w 0x16dc2dc85710fea 0x7543c381d914be 0x1e34121807f0d86 0x2dc28087430e56) (w 0xf345a5412f8e22 0x16c20eac72b07ce 0xcec35284a70772 0x192c3c38667034a)) (q (w 0x73c0ec81d70a96 0x8dc4b385af0b52 0x63c361824301ca 0x1d0c395877d0e22) (w 0x4bc3c2878d00fe 0x28dc037881a83bf 0xe94095834b0cce 0x35435283cd07fe))))) (q (q (q (q (w 0x1fd42d4823701a2 0x121c373428b831e 0x123c206898d159a 0x2d5c3c3833b0836) (w 0x2a3c0e781d90cce 0x1fc14585b714be 0x1d0c395878d0486 0xb460978785016e)) (q (w 0x220c56381cf0671 0x148459684690f0e 0x8cc3c184b1096e 0x16a430a84f90c9a) (w 0x1b943ab85b70b72 0x1cac0c785010486 0x87c2d242ef8f0a 0xbbc52f825d03b2))) (q (q (w 0x1cac3c682430f12 0x2de09780b70e86 0x1c4405b82d10d85 0x13cc1a440b783be) (w 0xd6405185450bc6 0xbfc155839b1366 0x1e433387690656 0x2cd4036807500fa)) (q (w 0x1d5c07288130fd2 0x1b0c2f685710dca 0x1fc5b98b370b6e 0x1c443a1878b016e) (w 0x28437b40a38e56 0x8e403a8079047a 0x39440987e9046e 0x15c42d484f30d86)))) (q (q (q (w 0x1cac0c786e50eae 0x1b9c22582788143 0x12142068a17159a 0x129c254888501b2) (w 0x7443c386670676 0x73c0ec81d703a6 0x1fc2798789166e 0x28c3c280a10b6e)) (q (w 0x1d0c05b878b0e22 0x28e0fa8a1e8143 0x13cc2198789106a 0x15c403f83cb0f16) (w 0x2dc050877d0b6e 0x1f41c0876881b3 0x116440d82ab00da 0x1a9426e8469146e))) (q (w 0x8ec12089290a6a 0x63c27987890516 0x1e2c39580d90f0a 0x1df41e587110e86) (w 0x1fd405b807f0142 0x36636185b70c2a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(4,14794586003383372562438),(7,98967590600839),(9,98967590600843),(10,98967590600851),(11,1053922586415644778),(14,1188999232510689289),(20,62871485216827956612153484),(24,116009685147786),(25,13355901074),(30,42041886283447103365302316814955831328),(32,1121528813870252208),(34,20771215915279992755492794126762762269),(37,827043686533867342118183862342),(40,133606435250206),(43,46),(45,119860391796882),(53,343044507442768502263795587876567878074506),(63,1835094),(66,7674777890846378377350),(67,134705007132872),(73,1058466322915647630),(75,76473450484245341574242449),(77,1139514620849135702),(80,136345549455392),(81,133605831172243),(84,11585037196439035723823),(87,98416425255046),(91,16912138272),(108,176488259960864),(110,6368958896100940945220405467365416),(125,1139544312159985845),(131,18136064199188363872485390),(144,11806208973588706598929),(155,194621209362531),(156,91819019944070),(157,94018043199622),(158,98416089710726),(159,124804368777350),(162,14905419600110310195234),(163,95117554827398),(164,99515601338502),(168,26296350451642499535708185),(170,136905506906325),(171,2535581007247682056356713288040480),(172,1324114368224616454),(175,126455716831366),(183,1013430326641533073),(189,1121528812326559913),(191,16712106153),(192,86441553765684210439553055),(193,1085494517279621265),(198,123708950945937),(200,2170465435547780508135207559380998),(201,13355924648406880313355),(202,10994736881380184383498),(203,16912982172),(204,11544125578),(205,15704883371),(206,15704875151),(210,5801326267115752277010235420573727),(212,212523165492200682788326650029407069528578917757329434),(225,111526358554691710335696904),(234,8302021232544138387483),(238,123616834470152191827386402),(244,16107577488),(245,2744635),(247,1378164161628233746),(249,936862535436583047),(251,133052988022930),(257,1860030631871299598),(260,1139544860908757171),(264,9335169527061367455956),(275,5801351046472999829497697337081887),(298,9335151509361906786461),(299,1117024664621293736),(301,8966176089445030830287),(312,14499591248083033849922),(320,12027736546106405347334),(323,16644833369),(325,562186850017846719361905954004248010547231),(326,128108541304966),(339,113256207949902),(344,12175256455500821782538),(345,12175328513094859710474),(346,12175328519691929477130),(351,9335146996416430424203),(357,8634067138824709456076),(362,42041886246270514069601661222039969824),(363,9335137998015349260457),(364,2515288693821595332952751874785324),(368,16712097973),(372,12148105354),(376,12322906976431257542726),(400,116562259992721),(403,3547423),(408,123709286514833),(410,123709823811791),(411,139104060145757),(425,1089992070801293514),(431,309514329630138468605683433504),(435,1089994262777110615),(454,12987052816778052313120),(464,27808651491857247890653210),(482,2028478672963555933725056765018140),(489,139103053766856),(490,121510733349021),(495,123709890822301),(498,139103053611165),(504,129208119345182),(509,9187568547372878684306),(516,34458075442046894512341010),(518,15705358563),(519,16242229475),(520,16242262243),(538,1040445877024596103),(540,62481017768964913116192491671568973864),(541,13282196222757367775272),(550,8855486620551492485288),(579,9187564032777598115985),(581,124806650757288),(586,111234162421339913628229664),(591,129206173704365),(597,1058462474557808840),(599,4612203982417885093917),(608,9298244509316563935374),(613,8966135550450710519986),(618,13724918087124272185396),(627,16711852213),(628,1139545409590984885),(629,9150688575525389566132),(630,1135030266030686301),(632,9298276039463032750258),(639,1837534626316075094),(642,37783396411922745173442592),(643,1022604971449958754996294475818),(648,123615100291544634567647238),(668,14351864145614343323654),(669,1035941727305842822),(670,14499438098204019736582),(671,14647012050793696149510),(672,14315123789751604543522),(673,14942159955973048975366),(674,15089733908562725388294),(675,15089887040847405711394),(676,3023169),(677,3514655),(678,3547451),(681,3252489),(683,3318029),(684,3350797),(686,3481873),(687,3514641),(688,3547409),(690,3547417),(694,3416349),(696,3383583),(700,16644833376),(701,6641602578041531351174),(702,14499591230488700059682),(703,14647165183078376472610),(704,14794739135668052885538),(705,1121529912576540872),(706,1765477032278147158),(707,139104933011640),(708,3186983),(711,1058466873409659027),(712,3219755),(714,2629935),(716,3481903),(718,3547439),(719,1080987619922919581),(720,3219763),(724,3383611),(730,80273610948675),(736,3547457),(737,3219811),(738,2028448957264014187361744988487686),(740,14647165200672710262850),(741,14942313105852063088706),(742,15052993570294320398402),(743,3318087),(744,262473514573395310948597170186),(745,3219787),(748,134156727763129),(750,3481935),(751,3514703),(754,3383639),(755,3449175),(758,3383643),(759,86744375574962615928217629),(761,9298244509318241714379),(763,1139547611231568050),(764,80273610948709),(766,113812742193227),(768,3023201),(769,80273610948638),(771,1035908187906162790),(774,2957607),(778,3383659),(779,2973999),(780,1562807901146923050),(784,20771479611373918284407259527203119136),(786,1089951383434608754),(789,12765561280206010277917),(790,1080944184179867760),(794,297140974714950986839901093940),(796,1116972981198831736),(797,127008761307271),(798,1878069771875614780),(799,11585118278274758623261),(800,1099011915446534354),(801,3449209),(802,16913465468),(803,98968060395688),(804,11806208973589243494429),(806,3416445),(807,96718529974002585207808025),(808,8634058125027780444298),(809,986402681496150155),(811,1040445877024571527),(814,15033565217),(831,1139544862318100653),(858,1085495068646342832),(860,1139539913106628796),(875,1139547611030405333),(876,1121528814205984976),(878,80273610948666),(879,80273610948672),(880,9187577560622601748679),(881,927840490828922958),(883,98967590600790),(886,1008886590141939808),(887,34156139261156903793066016),(889,1562766664964194318),(891,282270278151781429998077952006),(893,1035948324778795213),(895,133605831188693),(897,133605831123122),(899,1134987379708313724),(900,1094495670428213395),(905,74962367014719950362837190),(906,309514329630174497402702397472),(907,76473745650166570851860680),(909,127558852665479),(913,1121523315976560841),(1003,13429788191944845393964),(1005,9664602161),(1006,12322934001327489499206),(1007,113813011112078),(1008,2031846),(1009,2629919),(1010,12987016787981637378080),(1011,10588994084000791658528),(1012,10551947470165694996502),(1013,86447346669357241903620118),(1015,1292568830941724704),(1016,1008859099196284955),(1017,1094503917638443206),(1018,3383599),(1019,12986944725439260139551),(1020,1589788262728417302),(1021,13023757126250176700438),(1022,8855473062466563088465),(1023,1058466873409683663),(1024,1094503917571096746),(1025,1139543212648267957),(1026,309519165923712734181814820878),(1027,11806425149669892284448),(1028,1292559484488859662),(1029,8855139778499468304443),(1030,981834202628743191),(1031,114363101986887),(1032,792347517355601883927392223264),(1033,10551947470165694996494),(1034,86441775180659589822799886),(1035,121510196502728),(1036,14020088505352482938909),(1037,11142315338119512449038),(1038,1360145914559447054),(1040,123705796829329),(1041,1364608281359892494),(1042,1139544312226996437),(1043,1445688469694529562),(1045,132505379938449),(1046,995363693812990016),(1048,19647258394216945615552526),(1049,136905574195401),(1051,3514721),(1052,2892097),(1053,1445708812874547232),(1054,1121528814205788361),(1055,132506252288160),(1056,2744623),(1057,1292586425543950368),(1058,3121473),(1059,707150362641645626),(1060,29319845736440270149648410),(1061,2842939),(1062,3416379),(1063,2580767),(1064,4612208486017445355549),(1065,1013431426891784399),(1066,139103322103968),(1067,139103322218696),(1068,76473081472792229632860314),(1069,29319845722916825407553568),(1070,1445681871819423758),(1071,123709286916303),(1072,1013426478417297472),(1073,8458542304514273450104985848602655),(1074,2892119),(1075,14315123807345938333762),(1076,2031674),(1077,2031646),(1078,16644980800),(1079,1982528),(1080,1139547611231699122),(1081,1094504467595583658),(1082,19647258394225192422604814),(1083,3383631),(1084,2892111),(1085,3416411),(1086,1139547611097473208),(1087,139104933011688),(1088,24181431311140196295327758),(1091,1085494517682217095),(1092,936862535235272838),(1093,990912328639307915),(1094,1134992872366907451),(1095,1035913683047817277),(1096,1089956879381569597),(1097,9335174027361318961352),(1098,19647110820264355939139598),(1099,309517654212968340240143351840),(1100,14508844000472858901004302),(1101,1661881594719895584),(1102,1982567),(1103,126454307012635),(1104,3481969),(1105,1053911039865626654),(1106,129206173802669),(1107,94905289007684416478355482),(1108,11806208971939372072977),(1109,10470252679),(1110,101716705247376),(1111,37783211921949166198521888),(1112,3121515),(1113,130306356682952),(1115,132506252378321),(1116,2028404384168011861222355525255174),(1117,11142315338119445266446),(1118,19647258394225192691040270),(1119,15435751482),(1120,8966176093294126809288),(1121,936862532081139847),(1122,76473745663681218024734920),(1123,2580783),(1125,9298167940976341516444),(1126,136347495784491),(1127,132505379938511),(1128,1418702609883824188),(1129,129207784136843),(1130,1058466322848465038),(1131,129207784038539),(1132,1139543212648317098),(1133,1139531116342493384),(1134,34156139369243293977493518),(1135,3481963),(1136,139104060407989),(1137,3416427),(1138,1085481323139809415),(1139,139102986403949),(1141,139104597278893),(1143,132506252443855),(1144,1058466323049865370),(1146,131951059542065),(1147,1080943079768596527),(1148,14020088508102268911676),(1149,1040445877025054862),(1150,13577366650333239574576),(1151,114363102093451),(1152,123709890977992),(1153,1058469622188753101),(1154,702630265642000443),(1156,986399382491603098),(1157,116562259968199),(1158,58828167438379),(1160,16710967353),(1161,1121530463741853896),(1162,34156139261147557071765518),(1164,1094498968896159890),(1167,12987016787981636993041),(1168,11806479223652350337056),(1169,23879015370781403396653070),(1170,1094498968963555482),(1171,1058466322915647686),(1172,1139544861244612796),(1173,114859759342597481028821024),(1174,10551929440923711389721),(1175,2028466291749516060052333485178886),(1176,10551893412126692425745),(1177,127007620407462),(1178,1099011915513651410),(1179,1292566082363932698),(1180,8296213655892576140887563882840074),(1181,11806479192865420607517),(1183,9298244509318241820880),(1184,13356005721448725102666),(1185,9335137998564434337968),(1186,1292586425275514912),(1187,29319698112917294823981070),(1188,10551803340134145040406),(1189,117269494144196338226946082),(1190,1121531012893655225),(1192,936862535235461264),(1193,936862535503929483),(1194,1040445877025063113),(1195,1139539913509396685),(1196,29319698112917294823981078),(1197,132506655146153),(1198,122408351372412926619615298),(1199,15101296721),(1201,1121530463809020113),(1202,7343049349592778218679346689310730),(1203,37781330205425513064038426),(1204,122407096840658888262115334),(1205,136905574113449),(1206,123709018407069),(1207,113813011087441),(1208,114363102478471),(1209,29319808829428677921341469),(1210,8634058125577939419334),(1211,1085491219147604103),(1212,9187573055923462742223),(1213,123617277192009961460531234),(1214,11806208973589042167833),(1215,16712081577),(1216,13577312604388260962352),(1217,130307229122760),(1218,136904701657257),(1219,5050916748228279694518374927654944),(1220,1139547609218121885),(1221,122105197422654854925770786),(1222,136905506963637),(1224,1058466322848104590),(1225,8043708269824413597895),(1226,1099011914909565140),(1227,1099011915513651385),(1228,1085496717980852429),(1229,117570471193471488694116358),(1230,1044962122311254216),(1231,136905574195431),(1233,1292583126337929242),(1234,4612172457219889520669),(1235,1139547611231781084),(1237,11584965138294637936671),(1239,8671005666267071373512),(1240,136905506832565),(1241,12765561280205473407007),(1242,76171477315286115515269330),(1243,309519165813032273038830600224),(1244,1508759207657734176),(1245,29319845686895725909377038),(1246,240188175867049786649616834577),(1247,76171514199766513923891408),(1248,3514715),(1250,9150666051479267508390),(1251,8707921672962785788108),(1252,626471413208890032881827225804),(1253,1139544312227045589),(1255,1139544861982859464),(1256,123709823754443),(1257,9335151511563212128460),(1258,1121529914053157077),(1259,114363102478351),(1260,134156726722611),(1261,24181431311140196295327761),(1262,76473450461721297466007696),(1263,120960977551507),(1264,1139544860908757149),(1265,15101239342),(1266,27808651527870649867649046),(1267,1292568831210225696),(1268,9298240006267967611082),(1269,76171292834334579537576138),(1270,76473450479738995181469900),(1271,13577366650333239771216),(1272,129758144512172),(1273,120960976511003),(1274,2434178864865468816020628893401122),(1275,9187564043226314293448),(1276,34155991687204313848217632),(1277,12765709898993713274909),(1278,1139540462124204220),(1279,1062978719844114637),(1280,7383693401798483610300883088785451),(1282,1013430876330262673),(1284,130306826453197),(1285,14020088509751939129436),(1286,1085494518957547718),(1287,132506990485703),(1288,132506990485680),(1289,1094504467595583690),(1290,127558852591785),(1291,139104530219189),(1292,1012654900665982928595003260938),(1293,1085496717980950733),(1294,2434149150677748454006948261855266),(1296,1121530463808970936),(1297,1058460275534053515),(1300,1058470172011749515),(1301,1139543210836074669),(1302,1121529913046376658),(1303,127008761258150),(1304,73450951463264434129682638),(1305,29319845686869884500394006),(1307,557139516420626527986924265519),(1309,9298244509318174744777),(1310,120960977158219),(1311,10551947455322220896270),(1313,1121529914053189863),(1314,136905574121529),(1315,76171514199766512648708300),(1317,1040448076048335047),(1318,240186967199489069562191888409),(1319,1135044011537268957),(1320,9298280542513911357661),(1321,1135044011537342665),(1322,8892389116998885998797),(1323,1121529913046425813),(1324,47525417885100442990887960881211252750),(1325,11806479192865622130720),(1326,9335146996416699236506),(1327,11806479192865622065184),(1328,136905372786914),(1329,139104932921525),(1330,10883876259756947619846),(1331,16980582581),(1332,1139540462862180509),(1333,1139539913106366621),(1334,16711999657),(1335,1139547611097555113),(1336,1085481323207401670),(1337,19647258443765338347929626),(1338,986403230916870298),(1339,9335174031210750632136),(1340,16616688737389691836617105506075492358),(1341,129207784521866),(1342,1008892084679827514),(1343,2974049),(1344,32644945066125572801159182),(1345,986402131404865678),(1346,127007620407335),(1348,1445681871819456550),(1349,1630414672719790122),(1350,1657454970637525040),(1351,96718677547955175890878481),(1352,9298240006267967209642),(1353,1121528813870399654),(1354,1013431426086076573),(1355,9335092956520846581959),(1356,1121528814205796553),(1357,129207784546474),(1358,113259361722383),(1359,9335151500564471578780),(1360,113260167282715),(1361,131951865233435),(1362,1085496717980573866),(1363,12322934001327489499150),(1364,113253993013263),(1365,1089970077414260850),(1366,98967590600762),(1367,1116991675178483832),(1368,98967590600768),(1369,1040455772562333830),(1370,1094503917571063974),(1371,1094503917638443174),(1372,121510666330258),(1375,12322906976431257542670),(1376,1139547611231781052),(1377,9187582064221826457807),(1378,1058472370161959051),(1379,1121528814205984944),(1380,12765628834200420999194),(1381,12987016787981905813536),(1382,1094498969366208720),(1383,1085466478122246174),(1384,111610900471954),(1385,53330676293662),(1386,132506252443860),(1387,139104932765865),(1388,1139544862318485692),(1389,843806),(1390,981843547941068830),(1391,12765628834750780792858),(1393,13355924648408021327914),(1394,155186539809360769894013406616960666820642),(1396,13355929156955920621615),(1397,76473708765689468830515373),(1398,11695686131284848214050),(1399,136903225057464),(1400,1657454962584387632),(1401,648580472037040158),(1403,133606165790750),(1404,127001244287006),(1405,136904432885932),(1406,10551929462364255281166),(1407,810742502403670154),(1408,981870484633411611),(1409,86446239585456102966550542),(1410,1139547611231748280),(1411,8265123242997524987979),(1412,76473745654669618575777965),(1413,8929151935873978343439),(1414,1008905284121591904),(1415,475159),(1416,264946673646399610962649014289),(1417,1035926881885814886),(1418,24181431311148993462222862),(1419,1630414672786972714),(1420,1085495067438088337),(1421,279803768724178316658479456278),(1422,11806425149670160719904),(1423,1008859097451470879),(1424,1621361843598065703),(1425,8265069139324829949967),(1426,23878056036510077672480790),(1427,19647110815760756311769105),(1428,9187519004480322003148),(1429,131951059410991),(1430,109412398870107956040917039),(1434,86441553675605619815735313),(1435,11806461190012387328032),(1436,123315045737123898500644930),(1437,91284746525813397331984424),(1438,47283362340895),(1440,50180425894263872336332128754988285986),(1441,1058466322915647623),(1444,9187573055923462873297),(1447,1139547611231649980),(1451,75264598402037169666179158),(1453,16616688732437931716369072554770653190),(1454,1139543212782420168),(1455,9335174032310597722319),(1460,1139544860841803964),(1461,122406174417886809864421391),(1462,1139544311153205436),(1463,911232676665532739478851264552),(1464,1139543212648169648),(1465,76473229073697138310258735),(1466,626472924476804406787445334075),(1467,136901614207062),(1469,16644980822),(1470,8670987648569691422859),(1471,129207784661199),(1472,170157800778040553344717729201773397532706),(1473,136905506857144)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2387281,get4 s2387281 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2387281 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4ac344864f0d49 0x1e1c333833b0802 0x36459b81d903ae 0x1c44050877d0796) (w 0x1fc3a1872b0f16 0xeac4d940a1816e 0xcac17f82ab07fa 0x1f403787690cce)) (q (w 0x1b0c409871100da 0x1df42f685710e56 0xaac0ea40d980fe 0xc1403e82f30206) (w 0xf2c11383fd0ed2 0xa2a097c7110d86 0x2c5c1a941d596ea 0x24a429a84e308d2))) (q (q (w 0x261404d41df8796 0x35420386a50f06 0x77c11d82370a0e 0x63c0ea87890822) (w 0x1b0c388812f0f0a 0x21dc30a80d90796 0x1d0c39585710b52 0x26e05080b700fe)) (q (w 0x1ae413c8aef07f9 0x87c35283e11312 0x97c130823b0482 0x1d0c395871116e6) (w 0x1e0a06cc0b700fe 0x7643c382d5007a 0xbaa01ec78504be 0x9e442f86e700d2)))) (q (q (q (w 0xf8429b84e309ca 0xab423487690e46 0xe6c57489850556 0x227425c84b70f06) (w 0x213443d88e30472 0x1b0c0d280e50ae6 0xf411d82410d4a 0x1fc3a187890822)) (q (w 0x1c440c780b70efa 0x16dc06c87850e56 0x1e1a034c0a10136 0x76410f840d1442) (w 0x2dd412f825d007a 0x1d0c395806909ae 0x16dc06c80b700fe 0x1a638880a10136))) (q (q (w 0x4be2428b7710f9 0x1044206841b16ad 0x97c01e81cf03b2 0x16dc06c807f0e86) (w 0x28405b87110136 0x59414c8a1c807b 0x22740e384970932 0x28dc2ce878704c2)) (q (w 0x138c30e8469025e 0x24a40ef85350d4a 0x8fc120823d16ea 0x1b943c0803d0476) (w 0xf2c31385010e86 0x1a4388818f00fe 0x3643c2872b016e 0xf6050809b0b6e))))) (q (q (q (q (w 0x1d0c01e8b3d0d85 0xf6c45b8402807b 0x206c463823680d3 0x1cc0e4407f831e) (w 0x13dc27d87d08137 0x2de13d842c8143 0x18d206cc4411631 0x159c073412f862a)) (q (w 0xdd43fc41a58a7e 0x27920eac84907ea 0x7560ea836d06e2 0x148a0efcaed0499) (w 0x1bc41842278762 0x6fc0dc8ac68517 0xa2e0eb828a85a3 0x41205bc153016d))) (q (q (w 0xbbe05f82d580fa 0x2652199c01315fd 0x152424b433989ae 0xdb64b4898a8693) (w 0xe060eb80731179 0x2b2a1c3c1d91301 0x19a21c4c3870c02 0x1e5a1c5c6790762)) (q (w 0x146a1c7c6af01ae 0x17bc51f43e7915a 0xf041de85cc87e7 0x75607281d48803) (w 0x8da203c5530aa9 0x16fc2d7825f038a 0x10ce21e851a838b 0x1462225c20b0c8d)))) (q (q (q (w 0x75c588445189c6 0x11ce46687c688e3 0x36223ac4410951 0x7e44c540d983ca) (w 0x816102852083f3 0x1dd2050c0a116f5 0x2ab2240c77308d6 0x1ef2244c251049e)) (q (w 0x123644e878309f6 0x123e3e483b10f29 0x26aa25bc1110d3d 0xecc34f44b9831e) (w 0x13be0d8833289a3 0x5448c450382fa 0x2cd4338450f8c8e 0x28fa29bc7350d9a))) (q (q (w 0x1b3a29fc3b31086 0x191c48c455395e6 0x1ca440d87728aab 0x1cdc0c787c28ab7) (w 0x1ca403e86ba8acf 0x168e27c87b88adf 0x16960c284691229 0x1e522d5c4f70ef1)) (q (w 0x45c34145378a6e 0x4745694117823a 0x5424585548b63 0x13dc05f8694802b) (w 0xe461c8873a8aab 0x171e193856114b1 0x178e40081b71425 0x24b21c8c3910d01)))))) (q (q (q (q (q (w 0x1e322f7c6871542 0x1b9a300c6970706 0x16ac3b4460b89ee 0x1df427e87928b57) (w 0x1e3427e87c08c9f 0x1a6e1c1868e8d13 0x1ade3cd84f70ef9 0x1ae635984f70d49)) (q (w 0x1b963c384f70f99 0x1b9e3bd84810a49 0x21c2388c2c114f5 0x11dc4f847198c8e) (w 0x1cf4072879c8e3b 0x19a4072865e8ed3 0x19a6082810100de 0x13d627984f50f79))) (q (q (w 0x19d23bec4f90fa1 0x1aca3c0c7770622 0x1c043da87d5008a 0x1f22022c73b0eca) (w 0x1efa3c5c73d031e 0x1eea3bec4f50efa 0x13e43bb478d89f2 0x3c2bd47bf8ee2)) (q (w 0x3943b540138026 0x414080807d0ade 0x1f6653e872c8af7 0x1fb634e80d70e59) (w 0x21dc0e5842305e9 0x1fe631886270b3a 0x5f60ad817d0855 0x722215c13b08cd)))) (q (q (q (w 0x13ec361481f9046 0x1ee427e87849047 0x1a441c187868f0b 0x1eec27e87869053) (w 0x1aac27e86a4905f 0x1a041c1872a8d4b 0x20d658586748e57 0x28721ecc3d91391)) (q (w 0x53c5754843882a 0xb6620b82d890fb 0x2c9a145c1190515 0x5045b748838232) (w 0x171e08985c6910b 0x121a1ecc4dd07b1 0x44429f448783c6 0xcce0db83328223))) (q (q (w 0x14fe33384f70ced 0x1e8a305c60b155d 0x2fc4a4466788d6 0x231e1e388b6916b) (w 0x2326367810b0d5d 0x1aba402c3131009 0x233634886cf116a 0x1a3c35588b50d95)) (q (w 0x1cda3c1c7830e66 0x1a42466c787119a 0x175c15848c99192 0x1eec0ed866e8563) (w 0x11602287a891d3 0x17b411a89d90c55 0x76c40248ed8b52 0x23ce06a8234900b))))) (q (q (q (q (w 0xc0ac4907848a 0x4d42be84090b16 0x104c20b8ae88007 0x69c0fe81630006) (w 0x206c25c8237039a 0x238c2cc8003831e 0x3942b98577109a 0x58e40e86cc826b)) (q (w 0x6020fec5ef0d81 0x2a42209c07d026a 0x16c435e45ef8276 0x3ac48445b1822e) (w 0x2426544825e903b 0x201a487c2290d25 0x226c24d49158b82 0x245e0408a229137))) (q (q (w 0x226c302850b1229 0x201a285c1d907f2 0x1424286849b0a92 0x12dc35e450d83b2) (w 0xe5c1ad85d0896f 0x2fc347435b8732 0x134626887448ba3 0x12dc091811d0d31)) (q (w 0x1b7c08e8602896f 0x245623982368c07 0x1c82102c20504b9 0x474369472183b2) (w 0x17602e89529237 0x52409e88d909e1 0x25ba0a4c13f0276 0x6cc38e491d8556)))) (q (q (q (w 0x14b44a1471d91b2 0x24864908b808a5b 0xbea104c20b0411 0x2d4266420b919e) (w 0xcb432949298166 0x1ae0cb806a8ca7 0x4820cbc8eb153d 0x132a090c18f104e)) (q (w 0x23fc1d344cb83e2 0x76442e48eb8586 0xb1c1d1485d900e 0x7844fc493d8596) (w 0xc741ec885e9287 0x20124a7c3291293 0xd2c165480580e6 0x494348495384ee))) (q (q (w 0x51c2f749618ce6 0x133c45745ef827e 0x22be28d8515043e 0xc0a1a9c2c106a5) (w 0x24044a9496f859a 0x262607283969303 0x1db43a081290cc9 0x1b1408786a68253)) (q (w 0x1a0c08586bc931f 0x45433d410b8d3e 0x36c12283a09343 0x136e26d899e8743) (w 0xc9c4d4c18100ad 0x17d60728adf0bea 0x15c2db85710301 0x196608a86589357))))))) (q (q (q (q (q (q (w 0x1f402b49ad8232 0x218e42688629367 0x228c36749c38ae6 0x27260ec80569147) (w 0x1e924d0c10f1341 0xc3c3cb46678cce 0xab44a049cd8ed6 0x1aa408786c693b3)) (q (w 0x1b1a25bc4b70e8e 0x16c62d88747163e 0x1d324f2c4771421 0x36c476480b9016) (w 0x19f408f869881b7 0x2c72085c10b1342 0xc444de49a1908a 0x78c0f28aac937b))) (q (q (w 0x22c645888f89407 0x23e2333c6670f55 0x46c4de49a19342 0x24c608c8930937b) (w 0x281e0ec856f0391 0x284634f83f30e95 0x1b3248dc91b0f51 0x122c38c4a1d95ba)) (q (w 0x11602286d28e33 0xe8250fc9630a5d 0x127c25343a18772 0x111c42b449f88f6) (w 0x1a72511c4d70a2a 0x1cb4394873507e6 0x289648083fc87e7 0x1ccc36581510d55)))) (q (q (q (w 0xcbc24e89c6944f 0x289e513868e865f 0x210a315c84b0c55 0x212e24d8499035a) (w 0xbd251ac24b0a45 0x1fd443b81cb016e 0x20d409282610b6e 0x78c182871f0cea)) (q (w 0x11ec56386d9039e 0x1a4c3bb899d0822 0x87c1078aab11de 0x25fc5298a510e9e) (w 0x2de21e851b133e 0x1b62107c09103cd 0x138c55588b7090a 0x2dc531899f12fe))) (q (q (w 0x1f8c52d40b7887a 0x2dc24648359026 0x28de2db8a5e816f 0x4343a7821f1285) (w 0x293c35885190862 0x215433a83db06d6 0xc14195885f07fe 0x15a4a1c0b70f96)) (q (w 0x250c2014a39963a 0x1a4c45a87389287 0x250c08485b70ae2 0x28e435886d10f12) (w 0x2dc3e5874f1122 0x22d636889430212 0x18251fc28b00ad 0xdc0468089062e))))) (q (q (q (q (w 0x16242ab81590002 0x7240d18541028a 0x8942bb855d0b32 0x220c08288990402) (w 0x78451f871f00de 0x1d3c3498675017e 0x42445a80f10256 0x1ecc3c4889d1286)) (q (w 0x1b4405b87cb0dfa 0x22657e82f4806f 0x114c1bc83430569 0x10ec2e6849706fa) (w 0xbd417b830d0612 0x16240ac800104fe 0x151c2a085d70c26 0x16642ee81c90346))) (q (q (w 0x59410085e71142 0x20c444a85750aee 0x1f405f82ef164a 0x1ecc34980f183b2) (w 0x1f2c28086fd0ec6 0x1b4401b8777016e 0x1a4a01bc41b0f12 0x15c3688037022a)) (q (w 0x40a01bc48d0e9e 0x210417a40b78fc6 0xc5e0408300856b 0x9e201bc0370141) (w 0x7643a742df85be 0x195c161862486fb 0xdc1b3455785fe 0x157603e82f486cf)))) (q (q (q (w 0x40a309c3670f11 0x2024082462581aa 0x31a420c06f1013 0x1a4a45ac00b0022) (w 0xdc3d38943824e 0x1fec1fc4a3f8e9e 0x12a458c83050eee 0x2e438f80370f4e)) (q (w 0x10ca3fdc6d1147e 0x78c0f28aab045a 0x284246843d0ff6 0x25123fdc78906ce) (w 0xde24a2c2d5061e 0x5141498b6b014e 0x12640b881ad1096 0xde2149c2011136))) (q (q (w 0x172c5b58281068a 0x1a4a140c0790b9e 0x22140a28345844a 0xc54140c2810c22) (w 0x41410082930632 0x2284130825f0202 0x17fc2e083270bca 0x1d8c3d986050bf6)) (q (w 0xdf427b874f0dfa 0x28fc3688367128a 0xdc3d3871f0172 0xd6405385c48b9f) (w 0xd664078776814f 0x26406f85570f31 0x155e0b281c681bf 0x221412681450462)))))) (q (q (q (q (q (w 0x2dac2d9860f1672 0x37c004853d0a8a 0x98412f820101ea 0x17a42e0859d1142) (w 0x29c1ac83790bd6 0x414036807900ea 0x1bf43b187b30202 0x1ddc1be84f70e9e)) (q (w 0xfd438f80b9128a 0x173c1fc83150632 0x1e9c51f86d106ce 0x1ecc14040a7806e) (w 0x251427b86fd0ec6 0xfe418a83190172 0x1e9c36883670b9e 0x22842ba85e7006e))) (q (q (w 0x97c13082010aee 0xdf405385710b6e 0x37e3a78a3f0e3e 0x10043eb818f0499) (w 0x16cc30f849712ba 0x15fc42181450a8e 0x20240b281a30b02 0x97c10080df1132)) (q (w 0x15c445085b704c2 0xc6418a80a70aee 0x1ecc2e783f907ea 0xdc3d386fd0ec6) (w 0x13dc51f80b90e9e 0x1c7c1be86d106ce 0x97c1498104814f 0xc9c2f288a104c2)))) (q (q (q (w 0x18142fd85ff0b82 0x29c18283f912b2 0xd9c3fd87cb06fa 0x1e2444e848d09ee) (w 0x1e9c37e87630f66 0x2e438f874f006e 0x1ce2053c6d1147e 0x10cc05040df847e)) (q (w 0x19d4441821f091a 0x2e43a786d1014e 0x184c48f40f58e3e 0x15c42fd80370f4e) (w 0x29c33a806f020a 0x1b4451f80b90e3e 0x29c07a87ca814f 0x8c0b28a78814f))) (q (q (w 0x72c0e4809f009a 0xc9c2ce81050206 0x3043c440f58402 0x1d8c3d985410a72) (w 0x37c3a742318dfa 0x17041a2826081bf 0x266c39c424d8e9e 0x8c42a089590503)) (q (w 0x1e403a80df049a 0x98412f820101ea 0x1d3c37e87630f66 0xfe430285c10e3e) (w 0x2c62149c0370f4e 0x73c24680a1087a 0x1d3c38f81d70cea 0x33c14a803886b3))))) (q (q (q (q (w 0x314110825d040e 0x242a7894b0ac6 0x2bf4012804f0a72 0x15741798103013e) (w 0xd643bb807d05aa 0x21dc14981d703a6 0x17ec2e083270aca 0x1d8c3d983f90c0a)) (q (w 0x1d3c01b87a70dfa 0x8f439c40258e3e 0x21e417b40398e9e 0x56459c842307ea) (w 0x34c02781cd03be 0x1f44cd8543009a 0xc9c16a809f0b3a 0x1a4a027c5890a8e))) (q (q (w 0x262c4a5804f017a 0x1d8c3d9825d0072 0x1e9c012830b0dfa 0x1d3c0e881d3006e) (w 0x1ddc38f832705aa 0x13e59c85048073 0x1f4c253818316b9 0x1d8c3d984f5009e)) (q (w 0x13e3a780370f4e 0x13c11580bd0501 0x15f42e585a706ae 0x1ecc4c5894b0a8e) (w 0x74c0e786fd0ec6 0x1d3c12c871f03a2 0x13c1108692809f 0x1d3c19382d50072)))) (q (q (q (w 0xc2c38f8781060a 0x1e9c0128777060e 0x1042464039806e 0x172c0fc404f839e) (w 0x9e422083571556 0x60c25484850906 0x24843e980c5894e 0xfd4027877d0fa2)) (q (w 0x1d8c3d980390c0a 0xc1438f874f0dfa 0x1ddc183830b0f02 0x73c01b87a7004a) (w 0x1d8c3d980c48073 0x73c38f874f0dfa 0x88c2698438818b 0x2ce44ae85470c22))) (q (q (w 0x1f4420d80c50fa6 0x1bf43b187b30efa 0x74c24980370f4e 0x3163a7871f03a2) (w 0x120c55584e704f1 0x13c06240cf890a 0x16fc321883707ea 0x1e0418280390b76)) (q (w 0x943bb83070616 0x33a01cc0370f4e 0x812027c449088e 0x1f4c59c854712f6) (w 0x1d8c3d98469009e 0x1d3c01b87a70dfa 0x1c7c0e881d3094e 0xdc3d383f50e9e)))))))) (q (q (q (q (q (q (q (w 0xfd406284a9039e 0x193432185b70bf6 0x40c2b985750ae2 0x1e0418281cf0072) (w 0xc1c185871f00fa 0xdc3d380250eee 0x2a044f9881e8073 0xeb40ef8799031e)) (q (w 0x1e9c2a385cd0802 0x80428e83ab006e 0x1c7c3a7826104be 0x3163d987630dfa) (w 0x1e62067c3450e9d 0x34415582ad074e 0x3140d1881f08b2 0x97c07a861d019e))) (q (q (w 0x1bf43b187b304c2 0xeac38f807d0e9e 0x10041d680e6818b 0x242a285690b9a) (w 0x206c04f8023009a 0xb5408181cb0392 0x3142db85710fea 0x1d8c3d984770f8a)) (q (w 0x1f401b87a70dfa 0x1512004c4690e3e 0x72404f8023009a 0x1fd416a81030396) (w 0x25ea062c07d0ae2 0x98412f80cf868a 0x1f4c59c80c50b6e 0x1bf43b187b30012)))) (q (q (q (w 0xc1c185871f0e9e 0xdc3d380250eee 0x1ecc06740098072 0x1d3c130825f0dfa) (w 0x8ec29a87d31672 0x1e9c3b187b304be 0x33e1d5874f006e 0x84446c86d9081d)) (q (w 0x1f4c0d2881b0f8a 0x6140268357075a 0x100459c809f0046 0x40c0e581c90b9a) (w 0x15c43fa80c505aa 0xeac00480cf0b6e 0xc1437e87630f66 0xc1c185871f00fa))) (q (q (w 0xdc3d380250eee 0x3d413040098072 0xfd442d86050b82 0x1ddc03e80390012) (w 0x1e9c37e87630f66 0x2638f874f006e 0x8c42a082810201 0x37c03c8075049a)) (q (w 0x216c130820101ea 0x18142e0832706b2 0x1bf43b187b307ea 0x1c7c3a780370f4e) (w 0x87c21940398012 0x1f42062c74f04c2 0x1d3c13080c5121e 0x14d4027851a818b))))) (q (q (q (q (w 0x297c39c40cf8efa 0x8ec06280cf0fa6 0x1d3c130825f043e 0x31636880390756) (w 0x63c2838421038d 0x1c7c47587110f8a 0x1ce43de840f0fea 0xec43cc87390486)) (q (w 0xeac3a780370f4e 0x8bc2428aaa81a7 0x1df40678535045a 0x11244708aaa819f) (w 0x145206fca2b0942 0x37c02780e78a56 0x1df406987d3019e 0x2614555404f8756))) (q (q (w 0x11dc2428a630822 0x2aaa067c6d9087a 0x133c510822d045e 0x1f4c39c82430a42) (w 0x1040678469037a 0x193402780a10db2 0x1d3c06285b70b72 0xe40048025060a)) (q (w 0x1b4400483590da2 0x9622384a88013 0x2201cc4e3133d 0x6f402040098c26) (w 0x297c3eb404f8db2 0x143428540c5831e 0x188c0628738819f 0x2d04425854704de)))) (q (q (q (w 0x12641008171035a 0x1674450826104be 0xfe430285ff0b82 0x1e9c37e87b31136) (w 0x1f2c1be874f006e 0x210a069c71f0012 0x239c24b40df82e2 0x16dc13080df02e3)) (q (w 0xdf43a786fd0fea 0x106c38f80090f96 0x125c0b088428347 0x14d427284691556) (w 0x1c7c1be86fd0a66 0x5c20d2c7d10836 0x63c5a081c702d2 0x1ecc0d28a6b0f8a))) (q (q (w 0x106c38f837d0dfa 0x34c18c81a30e72 0x1f2c01b87a70836 0x8fc448823b0012) (w 0x1ce412187d3047a 0x2d020b8c3ab0e9e 0x29b455541a38aae 0x1f14535853309ca)) (q (w 0x167413081a3031e 0xeac0b886310b82 0x1c7c1be86fd0f66 0x8ec00487cb0836) (w 0x1f4c11e823f1122 0x1f443a787390486 0x1a4c112857e82e3 0x68c24b80c50c3e)))))) (q (q (q (q (q (w 0x1674450826101be 0xfd430285ff0b82 0x1ce411f823d02e2 0xdf43a786fd0f66) (w 0x34c18a83190e3e 0x1f2c01b87a70836 0xb043cc40c58012 0x147416c8465075a)) (q (w 0x5c623487c50ec6 0x1c543cc82c108c9 0x1e9c23481710fa6 0x1f2c1be874f006e) (w 0x63c3e281850012 0x29ac55541718e3e 0x25cc3e986b114c6 0x1b404987990e2a))) (q (q (w 0x210c0b481610396 0x1f140b884970862 0xdf43a786fd031e 0xc6418287d10e3e) (w 0x1e9c069830f0eee 0xeac00487cb006e 0x29401086f682c3 0x8cc48488bd008e)) (q (w 0x1bf43b18161046e 0xdf401b87a710b6 0x22842db85a90fea 0x1f2c3a78b1d0b7a) (w 0x29920b0c71f0012 0x2cec02380a50042 0x8dc1198909117a 0xeb41a98798808f)))) (q (q (q (w 0x10ec307827106ae 0x63c0b887c5092e 0x1ecc0b08143008e 0xc5418c86fd0ec6) (w 0xeac069830f0eee 0xdf401b87a710b6 0x22842db85a90fea 0x1f2c3a78b1d0b7a)) (q (w 0x11a052c71f0012 0x1d8c0528141030e 0x16a43fa837d0dfa 0x1f2c3a78b1d0b6e) (w 0x31439c871f0012 0x140405040098836 0x2624686130012 0x170413080f504bd))) (q (q (w 0x32c04e8100808f 0x250c004409d8176 0x2601b87a70e9e 0xbd201bc07d1245) (w 0x2c72052c3f910f2 0x11c31840c58496 0x3d6089868281a7 0x1c920a0c329009d)) (q (w 0x2a5c4ba414381ca 0x5c60bd851a82c3 0xffa0d2c11505dd 0x77e1f081ad8256) (w 0x258a0fcc8b70db1 0x1214534420589c6 0x261453784108423 0x204a111c44910fe))))) (q (q (q (q (w 0x7e2118c0e51346 0xcdc1fb41f98072 0x1c3c45485bf106e 0xc14332876d0252) (w 0x13c24382d103f2 0xe43a086e3090a 0x87c4cf84e50446 0x120c59441298866)) (q (w 0x233c02786d90916 0xe411184e50252 0x13e45894039933e 0x12140bd84e51556) (w 0x21fc250851b0a2a 0x21c427c8aaa8253 0x5ee24586471626 0x7e60948449090a))) (q (q (w 0x5ee094844902f5 0x13e4365888f1061 0x7dc10e80b9014e 0x197447f805f00da) (w 0xaec17583e510ae 0x2b04271851304f2 0x29c5848518814f 0x57c0dd81e3039e)) (q (w 0x28ac0a384a70362 0x4a422381f902f6 0x51e27c874e814f 0x28ac56080a70e92) (w 0x212053c1f902f6 0x14d4271827905ba 0x29c00884470a62 0x5ec515812903c6)))) (q (q (q (w 0x25c2042c1f9094e 0x138c13c80a785ba 0x4a422385310a6a 0x7e40bd8a2b010a) (w 0x51a042c03914ce 0xfdc39285fb11da 0x1d1434f87470286 0x8ec32e86bd0e92)) (q (w 0x36c27c87a68253 0x1e3c3d086a90e5e 0x16dc2df883707ee 0x8ec32e812904ba) (w 0xc14467889309c6 0xcb4194831f064a 0x39a06dc039010a 0x20ec12e40e7893a))) (q (q (w 0x36c1288ab1161a 0x1974073823b060a 0x36e0428329065a 0x36c10f8451119d) (w 0x81446740db810a 0x21406d832513fa 0x36c56b88ce81b7 0x287a06dca67010a)) (q (w 0x21406d83ab16be 0x36e23b89fc810b 0x39e23082db138d 0x16fc41b82a707e9) (w 0xeac42b876d04ba 0x47c33f852f0476 0x87c12a86870d46 0x121428a8519088e))))))) (q (q (q (q (q (q (w 0x4a64bf8a670dc6 0x1d0409484d70f7d 0xfda01cc039010a 0xa7c21441298756) (w 0x78424c4143933a 0x45608a892c828f 0xfd20afc3750201 0xab44de417b8762)) (q (w 0x7863ec83f28377 0x292a0fbc2991085 0xc8417f8301056e 0x81618d83f683f3) (w 0x72a111c2dd05f5 0xfdc302859d150a 0x9564088744849b 0x9661bd837f0b99))) (q (q (w 0x6c0d382071171 0x98404e80cb02da 0xe9200dc105019a 0xfa04ec3a315a2) (w 0xc040bb808f004e 0x100c28d82a9085a 0x1922013c4430506 0x6c12e403f821e)) (q (w 0x9544c787448037 0x39439b408f8e5a 0x7640e340cb8f2e 0x5b62a48386819b) (w 0x97a0bbc28314e1 0xb045be40b7816e 0x5b60b68b1c834f 0x36a0e3c3090b95)))) (q (q (q (w 0xb5a103cb7113ca 0xc1432b4255839e 0xa0619088fa84df 0x2262149c07d05ed) (w 0x232c1d4429580de 0x2a640f442a7874e 0x211411341bd837a 0x76447e42a984be)) (q (w 0xb5e27d800885a3 0x217a0d6c3df0359 0x20a43d242d98dae 0x1b2c145866e85bb) (w 0xdbc17a428b8e92 0x6ee1d881ba85eb 0x6b217bc12b0661 0x27ea17bc2f704ea))) (q (q (w 0x17b42b880d702be 0x57c02888a282bf 0x16dc2dc864d0a4a 0x133c4cf83b905ae) (w 0x1af43658a350496 0x16e40af864d0da6 0xee427b84fd0b6e 0x28e421986ce80a3)) (q (w 0x160451c86f88663 0x133c26a8a210c66 0x14940d783630832 0x3e407b8a351256) (w 0x35c0af856b0c96 0xee427b84fb0662 0x92c12f816b043e 0xd8c4fa43319276))))) (q (q (q (q (w 0x28d449581d1066f 0x15ac325805701ee 0x1ed438080d702be 0x13dc27d83310da6) (w 0x92c12f816b0772 0x6bc19b43319276 0x3dc51a892b0a4a 0x57c2b5864b01f2)) (q (w 0x1bc436587ad01ae 0x24ec12f816b0662 0x13dc27e84fb0496 0xe8439240d78772) (w 0x21cc50981850556 0x11ac4cf874c81ef 0x11a426780f70e96 0x1d441dc85250a46))) (q (q (w 0x3dc122872481ef 0x1af43a4815f0c96 0x13f416b805101ae 0x6ec3a3405189ee) (w 0x233c45b86610e82 0x1d3436c89d51056 0x3f206bc46908d6 0xda41a6836500b6)) (q (w 0x3de2058935132a 0x2aa407e8723102d 0xd4411880b50156 0xaac35e83930682) (w 0x4041ba839a8157 0x16bc2a580b59382 0x2ac26681ed0472 0x1c9407280f709b2)))) (q (q (q (w 0x2ae0da81b300ae 0xaac4c2898d0a1e 0x21cc509840b030a 0xb5c23480d70e96) (w 0x1a7c27b87510726 0x13f43a486bd00a2 0x1af40c280aa81af 0x261428785e30556)) (q (w 0x13dc3a8840b131a 0xb5c27e87490726 0x9ec01b80568157 0x110c39187f30e82) (w 0x1c9426c80e504f2 0x2a6c0e081bf01ee 0x178c15580ab08c6 0x102c4c2898d0a1e))) (q (q (w 0x13dc3a8839305ae 0xde27e87490d7a 0x187430d83270169 0xec40ea40ab88b2) (w 0x39409a8102816b 0x1f7c0d6866081f3 0xaac07c806d00de 0x104c0c787410156)) (q (w 0x1c2c27d84fd01ca 0x1c943a580b50e8e 0x1a7c35e80d7006e 0x2d24027403780a2) (w 0x125c14c80de8157 0x65423582d101af 0x162c2c981590002 0x91c0b2857d0afe)))))) (q (q (q (q (q (w 0x201c58e88091132 0x16dc2bb88a103b2 0x402000c1050ae2 0x5140c889690182) (w 0x97c12382491682 0x57e2e0859d064e 0xb4424b818903ed 0x57c30e863108ae)) (q (w 0x76423584f709fa 0x87425f851682bf 0xb84536801482cb 0xc04190865e8313) (w 0x4036856f00de 0x10cc21284d90e6e 0x2e402b851b0a32 0x13f439982d7043a))) (q (q (w 0x13dc39d86db0d76 0x17f44a040b98e62 0x11c30a806d0ade 0x76424b86310c4e) (w 0x59402b8431084a 0x288439b846b0436 0x1b6c35d80b9097e 0x1cc439384f70e76)) (q (w 0xb5c2058735080a 0x2e60cf84fd0e66 0x41400d804908ad 0x170419385650c2a) (w 0x1cac1fa86050bf6 0x1cc439386db0762 0x220c32f40498d02 0x1cbc10f805705ee)))) (q (q (q (w 0x2c3c10f846b0092 0x1cd41c981890172 0x1cec20282d70816 0x14434e86bb09ee) (w 0x59601b84fd0e66 0x170419385650035 0xfdc519860501c6 0xc1439783b10e56)) (q (w 0x1c9c36d804f0156 0x1cda00dc6810e62 0x87c587801b02ca 0x62435d80370172) (w 0x13f439984f70e76 0x6e10b82d70726 0x124110822502bd 0x1cc439386db0d02))) (q (q (w 0x197c0c6872f08d6 0x13f4000806f00f2 0x15c39884f70db6 0x1cd420286bb161e) (w 0x13f439982d70816 0x2764023861c8093 0x1b6c35d87290ade 0x1240ec87310e4e)) (q (w 0xb5c2058735080a 0x12602b84fd0e66 0x6c02484330e6d 0xe4c16b8189033e) (w 0x1a7427e8733006e 0x6e27b873b00a2 0x50c170804f1559 0x13a024c95b087a))))) (q (q (q (q (w 0x12426d8aad12f2 0x11a4231404992b6 0x22840ab84990e6a 0x2122055c3f50bfe) (w 0xc64497837901fe 0x1d40c280ab062a 0x179413081a300f2 0x91c2e0859d008e)) (q (w 0xfd442d86050bf6 0x1cc439386db0762 0x15c0ec842904f6 0x13dc39d80490e6e) (w 0x2ae16b84fd0e66 0x2e628a8ac312d9 0x2e4397872b0155 0x1cec39182d70d76))) (q (q (w 0x2ae27e873309ee 0x1aec39480f10d01 0x2e639887270db6 0x2ac4c2819f1559) (w 0x12439b80570172 0x1cec4c684fd0e66 0x125a055c2d709ee 0x1aec0ec856f01a6)) (q (w 0x2e639887270db6 0x147c1bd837f025d 0x1cbc1d8817b07ee 0x1bc123865f031a) (w 0x11c41b864d1472 0x18c431786290b82 0x13dc36d84fb092e 0x1cdc0ec87310e4e)))) (q (q (q (w 0x9e426c80f681a7 0x118c15c81b50366 0x11a423587350bc6 0x3c4069805681e3) (w 0x10c402487370d76 0x2ac2228aad0886 0x1cec4c684fd0e66 0x34e16b839309ee)) (q (w 0x1cd414982ab0bc5 0x423585e106ee 0x7642b780b9008e 0x67c069872900ae) (w 0x2ac2188445155a 0x6c0248737131a 0x1b6c39d87270e62 0xb5c399869d0d76))) (q (q (w 0xdc02884f709fa 0xde413e82b28003 0x1734290838508a6 0xe6c1da83b709aa) (w 0x18dc00383471312 0x6842a384090bae 0x296c52f897d02d6 0x21ec32685e70b6e)) (q (w 0x24b42b985750ae2 0x39427b84fb017e 0x1bc411b868f0486 0x90c07287ad0eba) (w 0x169a003c4fd0e92 0x7ec11581ef0b42 0x296c52f80c102d6 0x152c2db87e9125a))))))))) (q (q (q (q (q (q (q (q (w 0x13ec00385af0b52 0x13f43a480e509ee 0x152c496868e800f 0x39400382350b5e) (w 0x1b2c27e87490486 0x7cc4d7400789fa 0x1c3e0401b90be 0xc02003c4fd0c9e)) (q (w 0x1b5201bc30305b6 0x1263c586791082 0x197c35d8b0f0529 0x262425982268157) (w 0x213443d864d046a 0xec440980e50ae6 0x34e04188e48173 0x2952078c3171111))) (q (q (w 0xc8c01340f784ee 0x3fe13b83d8804f 0x2332097c88b1279 0x9d414041579192) (w 0x3c600580f082bf 0xcba0b2c41906b5 0x39400141898652 0x1bc0eb80b68007)) (q (w 0x6460eb8840816f 0x67e477894907f9 0x6863ef88b305fd 0x6b61cd84bb15c5) (w 0x276a0daca810d75 0xbb43c78b0701ca 0xe9c423869c8377 0x7061c983ab0786)))) (q (q (q (w 0xa2a0f7cadb0d95 0x19aa0f9c68f017e 0x1c39941bb8376 0x89e08481f789fa) (w 0xe0c30083b10d15 0x1b82115c3f907ee 0x1344508423189b2 0x9163a287470e82)) (q (w 0x205213ec6f3072d 0x1282140c2431386 0x11e407384a70a06 0x104c39e42959536) (w 0x1dec36a87c90f3a 0xb6e0728ac88567 0xc5e58187ed0205 0x1cba077c8d301dd))) (q (q (w 0x1b1c3b687a30376 0x269c0df86468377 0x1d42197c871169e 0xa544f643319236) (w 0x20ac14f833c866f 0xd1625184a90906 0xd1e54e8b2b103d 0x6fe5a781bf134d)) (q (w 0x2f4081836d008d 0x91c193857b00fa 0xec40bd85050c0a 0x1c9c39886810722) (w 0x140439687290db6 0x91e59186c6817b 0xd4e367807d0ee9 0x223434e824b0e79))))) (q (q (q (q (w 0xd6626f89e086af 0x249a1adc243112d 0xccc233425b84b6 0xb0c40e433388c2) (w 0x9c04383fc86c7 0x10f419480f7133e 0x1d341878740810f 0x11fc4528ac081ef)) (q (w 0xd9e187873686cb 0xcca1b6c1fb0a8d 0xc2c59c436f931a 0x22ba1bac3f507f2) (w 0xa5c0d4437d8486 0x1a64085893a8353 0x71c17842978d7a 0x4dc1b983430c12))) (q (q (w 0x1b1415689d9072a 0x17b430a8297079a 0x195432585c110ee 0x1b5410f84cf1416) (w 0x110c43f851b0a2a 0x12b436486bf051e 0x71e57b84fd0756 0xab423589a50d75)) (q (w 0xf7c36286d50d32 0x2bdc0e3890110ae 0x1a640858050838f 0x215c1ef86c50daa) (w 0x71c36080271202 0x1b3c36181ef10d6 0xa5e58087ec838f 0x5fa178c44310ad)))) (q (q (q (w 0x63c3b9417f89ae 0xdce4ad87e08687 0x43e367810f0d5d 0x1a7a0a3c313028d) (w 0x6a41fa43858452 0x17ec12f825d07ee 0x15cc2b8856d0b6e 0xe1433d41a98482)) (q (w 0xe1e2568a52870b 0xb9656382e50081 0x9613c88cf0049 0x2c820aac155119d) (w 0x70c24d43918a12 0x1c620e1c29b053a 0x2d3c2c3817f041a 0x836390875082ff))) (q (q (w 0x11cc4398a8d156d 0x11c40f8631030a 0x2843f0805700fa 0x1c043a887650f6a) (w 0x24a214ec03d09ee 0xffc48d43958816 0x1f34106829d0212 0xa242d5875101a2)) (q (w 0x28bc07683d510d6 0x18e40ae842f01de 0x2841ca840b11a6 0x7ac11c40ed8fc2) (w 0xaac02b81850526 0x7b43238333154a 0x9e41a587030996 0x3bc07683731436)))))) (q (q (q (q (q (w 0xa2443485ab10d6 0x574517842f04f6 0x102c46983950c72 0x3b606880a10fc2) (w 0xfe1208827007d 0xa52077c3e316d9 0x94c5a741eb9436 0x8da106ca17037e)) (q (w 0x13f43a4429591a2 0x2ad41b9c743053b 0x42a016c02d005e 0x28c36f43a1879a) (w 0x13f43a4840b11ae 0xe842d8402d805a 0xb601687428743 0x27b20bfc1bf02fd))) (q (q (w 0x2caa1dac47713fe 0x1a3a1dbc32b0652 0x1f4365411f823e 0x15c444f810287b3) (w 0x1aac3e080c50b6e 0xf7e36584030212 0x12a423d809107cd 0x291c223883d0126)) (q (w 0x217c20183df0f76 0x13044d087ba8123 0xf8e3e080930f72 0x4241f1806d0121) (w 0xf1c1d5885f0806 0x1f0412583c91202 0x2461e686ab0796 0x18f21e4c3d907bd)))) (q (q (q (w 0x31428a85b9099e 0xeac1e4811f054a 0x1aac1e587c10496 0x24040488771079a) (w 0x149c2348a988123 0x133c12e85b90c9a 0x42428d8515043e 0x1eec463883f088e)) (q (w 0x1f04355824b0122 0xeac1e583cd1202 0x11842d284668123 0x47e4b0874c818b) (w 0x3d64d680f50cc1 0x189c22d891d0935 0x206c2cb87f511c6 0x15c3ed806f031e))) (q (q (w 0x1d2c21886610e4a 0x5742178405156a 0x1c6c21e874d0512 0x13dc3a884fd0e92) (w 0xe0c53f83f88497 0x63c3a385b108b6 0x15c182832b0556 0x101421a83030e4a)) (q (w 0x20c144815d085e 0x1d2c35e824b0d06 0x1d240ae8289156a 0x1b7c3a1886f09fa) (w 0x22ac1ea87fe8497 0xf2613a89910696 0x11a1cdc0e50735 0x1eb41ecc1d700de))))) (q (q (q (q (w 0xf7e337875d0de2 0x29a1f1c2b914f5 0x18843e040a785c6 0x1d743d687a10e66) (w 0xf4417878509fa 0x32c08a869087cf 0x266c49643f38d9e 0x25f45ad892c8803)) (q (w 0x1ec437c87370d9e 0x1c6a20cc6910ec2 0x10044a54421887a 0x1c1436a86970ece) (w 0x100652d823d0f6e 0x22fa042c2ed0109 0x106421080850802 0x98412e81d303a2))) (q (q (w 0x341258019100e 0x100602b803d0016 0x76420c8421117d 0x226a20cc01903a2) (w 0x10c439b842384de 0x13f4399871b0842 0x894082806d0832 0x1cbc3958b0f0d76)) (q (w 0x2c006824b0d02 0x10662008057007a 0x76438d84310845 0x15c005800d0496) (w 0x14bc4508af08847 0x2c141d585770862 0x1c0ea87e909ae 0xa2a214c2d70c9e)))) (q (q (q (w 0x24c1e482430642 0x10a42c383e70f82 0x92c24981d90846 0x13f416b800b001a) (w 0x2fc1c183ed00ae 0x8ec5a74423807a 0x152c09a83ab038a 0x15c1f985b103aa)) (q (w 0x2c006824b0f4a 0x1f0c39b84fd09f6 0xb5c0ae8289156a 0x10840658797007a) (w 0x217c16f82fa826b 0x135c09a80ff139e 0xa2455a84210886 0x1c6c01e82d702ba))) (q (q (w 0x23d403f8056826b 0xc7401b843500da 0x87c41a407f8512 0xcac28c806d023e) (w 0xb344ba84d90606 0xa24005807f04f2 0x1fe12187970f86 0x1fc3d285b10169)) (q (w 0x92c06581350f9e 0x2ad4221800b001a 0xf416b815d0512 0x10843cb87370e36) (w 0x132203fc4210d9e 0xdc13c834b09b2 0x110c144802b0436 0x2934348411f8e36))))))) (q (q (q (q (q (q (w 0x160a09ac6cf0f4a 0xa2438d8443006e 0x27e416e8134838b 0x130c2d8821d043e) (w 0xe8c182831d01a2 0x29c15b8971074e 0x2cac125803d0b06 0x15c08f81c50106)) (q (w 0x110c31d800d0016 0x1c6c0ae84310842 0x47c16b803c823f 0x297c11587aa823f) (w 0x170419388370832 0x76424d86310c5e 0x34125871b0862 0x16c402b803d0016))) (q (q (w 0x32c09a41c5823e 0x16c40e286cf05ba 0x108408f803d0b0e 0x4d410f89f8826b) (w 0x7642d8871b0862 0x15c005800d0496 0xac25f821c826b 0x18ec0ae86570a32)) (q (w 0x86e1378134838b 0x41429b818f161d 0x1b404181c902c6 0x16dc2b887f50436) (w 0xc140e2821f100e 0x3412581d9026a 0xa240ae8ab50016 0x1fc08f85b100ae)))) (q (q (q (w 0x29c4ba4135823e 0x27e403f40a787fa 0x1ac1ed83ff0212 0x87c0ce81e911ea) (w 0x3fc16685190606 0xcac42f831d09b2 0xb8400780a7060a 0xa240ae8ab5026a)) (q (w 0x92c38d8431088a 0x108408f800b001a 0x100a007c03d05ae 0x1ae42f803d044e) (w 0x1aa03fc1f70079 0x1ae26c84d7001e 0x1ac007801b0c81 0x7da00dc00d06a2))) (q (q (w 0xff4084812d07c2 0x217c00d80830806 0x176200dc03d001e 0x14644bb88ef102e) (w 0x3c00d82751226 0x3c246401b80d6 0x64200dc01b00d7 0x29e27e81190ba2)) (q (w 0x19bc0c6888f144d 0x1ccc02b818f014e 0xf427e81ef0f0a 0x3c4b882c1014f) (w 0x2c006824b0036 0x26bc01783c8823f 0xc8c16b80a704b6 0x34125800f023e))))) (q (q (q (q (w 0x6e00d803d0016 0x22b410e858707f5 0x34c0de89510056 0x94142844711ca) (w 0x1bec0068a4704f2 0x9600789710582 0x1aa017c02b1185 0xb04012840d14ae)) (q (w 0x1fa012c00f12e2 0x3c2d88025010a 0x13f43d040258036 0x17041938400814f) (w 0x34e00d85b10c0a 0xfe41c184fd0d1d 0xc1400780a701a6 0x6c2d8803d004a))) (q (q (w 0x87c5c182d6814f 0x9401e88cf014e 0x18141ef86ca804b 0x3c01287fd07f2) (w 0x3c34d803c814f 0xf2053c0a701a7 0x29e053811f89fa 0xf9c0bd80930c9d)) (q (w 0xc141d581bf0f82 0x34c41b83f907ea 0x201c27e85bf1626 0x9400d882f007a) (w 0x8b40538083001e 0x1ae10f806b045e 0x1a3c39984230d95 0x3c417803d09fa)))) (q (q (q (w 0x29c0358083004a 0x1e8427e877e804b 0x15c00d802500d7 0x2c006824b001e) (w 0x1b32006c01b0b62 0x76444d400f836a 0xb1402e84648037 0x19402e805e804b)) (q (w 0x19604088ff0576 0x2a4a041c3850d65 0x5c2053c0130916 0x188436f40d38892) (w 0x18b42fc85b5002e 0x7c448c41358e0e 0x64629e855082e3 0x6761ff883f1201))) (q (q (w 0xe9415583ab1375 0x4a41d141b58752 0x22042b882ab0bf6 0x4a60da80d10206) (w 0x21fa0dac84f0c49 0x1a5a0dec17f05e2 0x2ad400441c58486 0xeb41d7886683d3)) (q (w 0x7de431800883e3 0x18920b0c3cb02c1 0x1bc06a810d126e 0x86e19482fe821b) (w 0x22113c4cd0011 0x28c4004422d9302 0x9be2fb800884b7 0x29a0b0c3dd02c1)))))) (q (q (q (q (q (w 0x196a142c04f09b6 0x46433e42b78cb2 0x2302092c2b7024a 0x24d215bc40b0312) (w 0x2e215dc9b509c2 0x2c29d42cd8486 0xb5e3b882c30102 0x263216fc8730011)) (q (w 0x137c00442f18816 0xe0e2638008863b 0x221c2c4c50011 0x102c00443db8992) (w 0xf7e256841087bb 0x221f9c4bd0011 0x137400443fb89ae 0xd2e1a580088803))) (q (q (w 0xd521a6c34d0011 0xd3c0044355895a 0x102e26c8008869f 0x21ba0fac1f50011) (w 0x12b44364411895a 0x103e256840e8833 0x22210c9250011 0x26c40044423934e)) (q (w 0x10e64e580088853 0x2207fc0ff0011 0x2754004443b936a 0x11263f98008888b) (w 0x22228c6ff0011 0x209400444618e06 0x119e521800888c7 0x2223cca130011)))) (q (q (q (w 0xb840044497932a 0x1276389800885c3 0x22250c7090011 0x297400444b393d6) (w 0x12f625684ea8977 0x2225fc9970011 0x21c400444c1959a 0x131627880088987)) (q (w 0x22263c8c10011 0x12b443e42bf857e 0x132e56080088993 0x22266cb050011) (w 0x2d3c00444d394ee 0x135e2c3800889ab 0x2207dc0fb0011 0x263400444d9942e))) (q (q (w 0x137e48c800889bb 0x282270c8010011 0x12b424640a1895a 0x138e2f18008891b) (w 0x22256c4ad0f7d 0x28c00444e5926a 0x5260a480088147 0x22273c9290011)) (q (w 0x5400444eb92a6 0xce619c8008802b 0x22278c87f0011 0x231400444f59446) (w 0x141655b80088a07 0x2226dc4db0011 0x8c4004419f833e 0x142651680088463))))) (q (q (q (q (w 0x220e3c1c70011 0xd9400441bf837e 0x142e38c800886cb 0x221acc3590011) (w 0x554004432f865e 0xa06140800882ab 0x221b7c36f0011 0x5c400440ef81de)) (q (w 0xe561ca800882e3 0x22016c02d0011 0x253c004417f82fe 0x83610680088a1b) (w 0x221e4c3c90011 0xa1400441bd837a 0xade15b8008850b 0x2215dc2bb0011))) (q (q (w 0x202c39b400985e2 0x6b615681ac85e3 0x13a2287c62b0c7d 0x13a629a85330906) (w 0xffa06bc0d70931 0x11a41ad4513952a 0x6e42964517839e 0x6e624281bf0996)) (q (w 0xd2228fca0f1419 0x9e21a4cb1d03b2 0x286c23b84630a3e 0xfec419446387ba) (w 0x1d4a269c47709a6 0x2b2a293c357120a 0x180c376452b8756 0xbf2296c65d0102)))) (q (q (q (w 0x1f3a17ec0810642 0x13e4399452f89ae 0x31c00687e08a63 0x7a44b740c78162) (w 0xd561a8835504ee 0xf7c499834b04f1 0x10bc46a802f006e 0x4fc01583550056)) (q (w 0xc405880c7085e 0x2454434402b916a 0xc647a825e805f 0xae05880330055) (w 0x1c92019c4f70ea1 0x1d42058c52706ae 0xa5c1cb40c78fd6 0xfec489435589da))) (q (q (w 0xfe44328378872f 0xe7455c427b84f6 0x7ae4cc81ea873b 0x81430283d90e95) (w 0x1bd43af83a70756 0x18208dc11b0f5e 0x152c045810301e6 0xe440e540618abe)) (q (w 0x156430780610b36 0x11bc23685cd04e2 0xd7424c849b082e 0x72079c1db0386) (w 0x4c4011809f0322 0x72c0828103011a 0x167419385610b8e 0x247c1fb80f30c62)))))))) (q (q (q (q (q (q (w 0x107c0ac401d83b6 0x27c0b385430b1a 0x23424d81310046 0x22840e581050206) (w 0x17fc2ce83270ac2 0x760ed801d0c0a 0x32403084070075 0x126424d81af02e6)) (q (w 0x234082891f07ee 0x152c41b86270116 0x76c2cd87f50abe 0xee40d87268047) (w 0x9b4002826b0046 0x1c9a002c1db003a 0x165c471845b031e 0x7601d826904ca))) (q (q (w 0x8e13382650735 0x2dfa01dc1270d09 0x48c4dc406187ba 0x1d6c35087dd061e) (w 0x98c1d583cb07ae 0x13dc3b2408b84ca 0x28bc13c840b011b 0x240c09785b502ba)) (q (w 0xf74051875709ca 0x9e415e8a7a813f 0x28c2da815d145e 0xd2c51480c987ba) (w 0x23204fc3dd013e 0x56c163833309ba 0x24041e38a2f0192 0x2363ab83dd013e)))) (q (q (q (w 0xd5c3b088b11281 0xf2c1e68a3b0ece 0x9a413283ab1202 0x297a04fc75f0e7e) (w 0x6f41ff87670212 0x13dc30e87650b82 0x9a4132818f08b6 0x764393870d0e7e)) (q (w 0x1d7c38687570e7e 0x9d411640c9811a 0x3243b08ad511de 0x236046809f011a) (w 0x2343ae84fd0ead 0x28c0d3813a811b 0x27e1ee82c109c2 0x18742e0803b1471))) (q (q (w 0x9a413282431282 0x1c5a01dc7610e7e 0x7e40af8277079e 0x74036806f0cc6) (w 0x1d9c35f870d03b2 0x1c9c04f875f0076 0x1d6c39f8755001a 0x1d7427b8765011a)) (q (w 0x763ab876109fa 0x1d9c234808b0845 0x1cfc134894108aa 0x1d6c3ee85db11c6) (w 0xee1318265011a 0x9e4045c34b0a11 0xb1c2da815d145e 0x261426e8333057a))))) (q (q (q (q (w 0xec3af83dd0146 0x13f43b2875d003a 0x763b0875709ee 0x122a01dc4f70ead) (w 0x23624f897f05c2 0x11144bf88cf0509 0x186c2ef82930eaa 0x119c3af818f08b6)) (q (w 0x1c3439384fd0eba 0x1d5c35f803b0eca 0x9a41328263003a 0x23642778b70803b) (w 0xee1ee895b01f6 0x8a04fc15d03d1 0x1c9c35f818f0c32 0x743ac826904ca))) (q (q (w 0x9e40fa84608193 0xccc16282b90b6a 0xf7426e8723130a 0x1d7438680c90ebe) (w 0x13dc3b2800d09fa 0x1c32064c7550eae 0x8c2f885dd0526 0x324393801d0eb2)) (q (w 0x7635f826504c6 0x1d5a011c24111e5 0x225200ec01d09f6 0x87c2d8868d017e) (w 0xd3428440c98d8e 0x217c0c4825701e7 0x5e409c82c90602 0xf7410c822681f7)))) (q (q (q (w 0x864230412383d2 0x48c1a881e907ba 0x9f435b41238022 0xeac1f083f1052e) (w 0xd0442a85350212 0x6cc113806d098a 0xb2407d845f029e 0x4e453d819903ea)) (q (w 0x5e41ee844f04e6 0x48c0f4809f0892 0x9e440b89d081f7 0x110c1b78219044e) (w 0x1312093c17907ba 0x62410c803b05d2 0x7a41ee812701f6 0x4e207dc1230892))) (q (q (w 0x2222093c46103ea 0xcd429483e905ee 0x2a6c164885f092e 0x49c07d82df09c2) (w 0xf740f4809f0246 0x146c23f843a813f 0xb7c0ad82150896 0xf7454d8279145e)) (q (w 0x48e29483fc81f7 0x4426f835101f5 0xa0c15082c9092e 0xf7454d84e104f2) (w 0x12fc28c40fb813e 0x131a093c0fb0816 0x113c01a8139058a 0xf74248814b138a)))))) (q (q (q (q (q (w 0xd44778992806b 0x2a6c27082df069a 0x3ec2288275013e 0x112a097c12707ba) (w 0x3ec2308aa512b6 0xd409783dd070a 0x27c54d84e105be 0x49c1ee80fb04ea)) (q (w 0xb2417c84c0824f 0x2a6c27081270022 0x49e1ee80fb013e 0xff417c859f04a5) (w 0x11fc20085330412 0x1184228812711b2 0xf7416f84e101f6 0x10040cb40fb813e))) (q (q (w 0xa7c19f827903be 0x125a093c3fd0412 0x49e09384510a52 0x16dc119825f0e49) (w 0x4be2b98571109a 0xedc09785550cd1 0xcac11d89e307e2 0x42420084c10a66)) (q (w 0x215413c8857007a 0xf740f681270506 0x6f423b80fb030a 0x48a093c09f08fa) (w 0x49c1c184611216 0x48e04f83dd08fa 0xff2073c85f01cd 0x10e4073812784b6)))) (q (q (q (w 0x12aa097c3dd0246 0x11e4097813b8506 0x48e04f81230872 0xf74073813b024d) (w 0xff2073c479013e 0x9dc22889c705f2 0x27c1ee847901ce 0xadc1ee84c081cf)) (q (w 0x9dc22884b311de 0x117c09183dd04ea 0x39a093c0fb01ce 0x662097c1271306) (w 0x5d422584df0022 0xa8425986b5092e 0x27c1ee8273145e 0x39c0db845f0246))) (q (q (w 0x27e097812701f6 0x1de03b80e30205 0x2ee00e80bb1431 0x40a071c9e70201) (w 0x24dc08040e78fde 0x198408986bc81f7 0x3ea089c1250d06 0xed440140fb81ca)) (q (w 0xaec18e84e48247 0x178417a83f8824b 0x48e0918336824f 0xe52097c321122d) (w 0x4ee3c3882f09f6 0xd4a0a7c56708b5 0x109c155806d0606 0x152c10e845b0c4a))))) (q (q (q (w 0x16b42d7821f11be 0x159c2028237007e 0x3441ca84e70f86 0x1cdc36780b3015a) (w 0x1d3408782f10d5e 0x1e1a056c05701d2 0x2b605680b389f6 0x13e4051813b0819)) (q (w 0x15a056c0ad0f76 0x1f3c12182950ace 0xf741d584cf07f6 0x28c1d283db0dca) (w 0x1cdc056834f03ea 0x15a09dc0b30e9a 0x148c3258615029e 0x12841d483ab0556))) (q (q (w 0xf743e184cf080a 0x1f3c121882f0146 0xd3c0fa83db07f6 0x1cdc3a680ad0dca) (w 0x9740b580dc815b 0x53e2e0854d04be 0x2b20adc1cf1179 0x20bc09d8aa30166)) (q (w 0x1dd455f87c2815b 0x20bc201809f060a 0x24c42bb85dd0f2e 0x32c410867300e2) (w 0x1b3c05685130eea 0x718e9a 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,562999987039322144),(1,492781045625923436017268661065435272437774),(2,18777515898474075305395778156616597514),(3,9298194960916515610656),(4,1121525515335147634),(6,16711803015),(7,70726145277468491842306062),(9,98967590600871),(10,981883686357368946),(11,1053922586415644778),(13,279805884528870633537433624608),(14,67),(17,11584848044704326213661),(18,1062978718636040331),(19,1121523315909451977),(20,62871485216827956612153484),(21,14161666199),(22,1058466318552809536),(23,11585672299648100302874),(24,11806997150253881720864),(25,16643711040),(26,2810231495004491473314439260366349970583994482),(27,113813212414094),(28,139104932995150),(29,9335137998015349522546),(30,86),(31,19647221536763092773609498),(32,1121528813870252208),(34,76171477229674284435521568),(35,71946493676246668789299004826024402958),(36,623992507273499880329457172502),(37,827043686533867342118183862342),(39,1121528813870252205),(40,562999987039109149),(43,46),(45,119860391796882),(46,114363102224523),(48,1058472920723611762),(50,936862535705043083),(52,1085491220086784157),(53,15436873824),(56,72543850932373181688594544),(59,10551947481160811274251),(63,138553901924384),(65,136349911293980),(66,139104932995279),(67,9187564045425673248975),(68,827030387648830269847115128846),(69,1121520566727778418),(70,75264524660124915091456114),(71,1441271737995706424),(72,616563661100777467167625453615),(73,1058466322915647630),(75,76473450484245341574242449),(77,11142189231282564972561),(78,990912328638890130),(79,1058472921126355058),(80,2031731),(81,124259511984242),(82,29319698112943135964528654),(83,9187564043223227007144),(84,11585037196439035723823),(85,5312923528398171848736),(86,131956093378672),(87,98416425255046),(88,16912711741),(89,16107069552),(90,37782510941182860168790047),(91,19647258389713345988214801),(92,2535585955985303143781221217329166),(93,15089589791725851959306),(94,36225641371038893187085602948143906847),(98,581900130225930512271197724686),(99,10552654622724272693270),(100,67706671626119903663489038),(101,1080983764852793371),(102,11142342363015744405542),(103,36574175444396339576037408),(105,136905372598441),(107,61146921975065661993044060364001869858),(108,1085494517682217105),(109,9335137998013873062076),(110,6368958896100940945220405467365416),(111,297137347494716231541116469282),(113,19647258430245742634549270),(115,19647110820264355939172366),(118,136355213697144),(119,1139527816330846322),(120,114363102445707),(121,1121520566324584562),(122,9663946783),(123,1080977166776803392),(124,2312459644815663473041492838440974),(125,27505276271257128777539606),(127,9335133493865563725938),(131,18136064199188363872485390),(133,1277985),(134,18136064221712409658892305),(135,1080949679992610849),(136,3579078221848289452046),(137,1179681),(138,10551929459065653248025),(139,6509830175),(141,38884361224586312683049590792032346129),(143,103),(144,2170378777931900061016850704842769),(145,9335137998015014060238),(146,9150643533480057020530),(147,1069686582993754852333218693134),(148,542281209391555010140188172302),(151,1058462474557333643),(154,41875550224929795667250472380984057888),(155,194621209362531),(156,91819019944070),(158,98416089710726),(159,124804368777350),(160,9187564043226247192749),(161,1044962122311278798),(162,14905419600110310195234),(163,13577312604387052888081),(164,74962293205176722878677106),(167,8782565638935674197615564604915744),(168,26296350451642499535708185),(170,9187564036628103684210),(171,157246270177392),(172,1324114368224616454),(173,53497365864918742206775310),(176,76473192207307015183794383),(177,1360215733547810830),(178,57491484122092335728539755907505143818),(182,279807093454649707523289243680),(183,1013430326641533073),(184,1017933374701060210),(187,1085494517682487497),(189,12987070831177367224352),(190,127008761061545),(191,139104932823154),(192,86441553765684210439553055),(193,1085494517279621265),(198,123708950945937),(201,13355924648406880313355),(202,10994736881380184383498),(205,15704883371),(206,132506252435616),(207,9335106467319661584498),(208,1067469673812541582),(209,50180425894265383641185104880162127906),(210,86441406191734919298015257),(212,390660774542806199975480254115423709274138),(214,7343088965789655503642497999257626),(218,11621714496409299034126),(220,9335174030110097776754),(221,579423646275164624718456815648),(222,1139547610426384498),(223,1139547609687761010),(224,66196141712057802028720186),(226,1134942844319391768),(227,1080987620459036702),(234,29319845736439718850330655),(238,123616834470152191827386402),(239,139103321694353),(240,4746638510286148659715899820072974),(244,1058472919313989746),(245,1085496717980836020),(247,1884190),(248,117269494288334069109948482),(249,69518547749549400670986271),(250,12013690994),(251,1032479775902164654429017956383),(252,8523382166934332252302),(254,10552465437452847923232),(257,1860030631871299598),(259,1139543212648005808),(261,1085484072322023622),(262,9335174021863827538034),(263,797231703320174735),(264,1139543211641249949),(269,1085491219147604110),(273,995409880751382726),(275,124258908258418),(277,106394770266938567907999776),(278,70730462468694406227099762),(280,9187518997333362139250),(290,4746638510286148659719198354956302),(291,1008919572671488015),(293,113809252499520),(294,38385697899577824667625783032228872206),(298,9335137998015349202993),(299,1117024664621293736),(300,123314123386405015691821122),(311,1139547609016713330),(312,14499591248083033849922),(317,492729455333725819393146093590),(318,27808651527870649867649038),(320,309519467786282299260091490318),(322,9187564043225106022514),(323,16644833369),(325,8486150848331855028246),(326,128108541304966),(331,119857236664347),(334,15435751488),(339,76170591763467142023053466),(340,309520072249192106574746091552),(344,15052948530999511834634),(345,5111746641952664290868051273179168),(346,1364634672860545038),(351,9335038899576925937778),(357,8634067138824709456076),(358,2535585955985303166299219354181646),(360,111225787599529898595065903),(362,10551893420373096783894),(363,8486488641948709863502),(364,76473745650164372164190415),(365,104576031409769848825667615),(366,131956428636249),(367,1062978720179241074),(370,1121528813870227632),(375,86441406191725022686732313),(376,131951865233469),(378,12322825909438941618190),(379,15100780689),(382,7822351843439678726283),(395,10552519480644684996622),(400,116562259992721),(403,3547423),(407,76473745587108476802629746),(408,136354475212833),(409,1058470170803470504),(410,123709823811791),(412,9335174021863693779058),(417,8634004010904221769771),(418,626470506219332373586554446000),(419,594273483849566670856806195226),(420,34156139369243294849949728),(421,120410819158130),(422,117112149532786),(423,120410684416114),(425,1080977167783157775),(426,856730677777242087376860889119),(427,138548934615101),(428,1139531664151781490),(429,37782916774043986778521632),(431,309514329630138468605683433504),(433,986402131270672523),(434,9335174026810422042738),(435,1080917242319331386),(438,123616354661143794283773986),(441,1884224),(442,8276094665860160089353458796740640),(446,75264192123261402676158496),(448,23878683284360327426474001),(449,134155586650226),(451,1135044011469906035),(452,279807093454708262015361998880),(453,9298140877039728304144),(454,12987052816778052313120),(455,8855419025868774957083),(459,9335174029561080381554),(462,121510196502674),(464,14832853025),(482,2028478672963555933725056765018140),(484,71032472535644278411550834),(489,139103053766856),(490,121510733349021),(492,8782530966338704681682979587874833),(493,134154512908402),(494,129208120270962),(495,15705333875),(497,1058470171139219594),(498,139103053611165),(499,623994323983120713859671121952),(504,129208119345182),(505,134705409843314),(509,139104933027954),(512,139104664330354),(516,34458075442046894512341010),(517,136905641074802),(518,15705358563),(519,15436898419),(520,942144),(521,2312459644815663563120083462258719),(524,16643940416),(528,1017933926604423282),(529,1139547610761887858),(532,136903292002418),(533,8670987639219748421766),(537,136905372786872),(538,1040445877024596103),(541,76171477279255118197964914),(546,1121528813870293106),(548,1058473471284658290),(550,8855486620551492485288),(552,124259646742642),(560,124259109585010),(561,9335137998015349612658),(563,1121528814138876018),(568,264946673867810079443064709137),(569,136355146301483),(570,1085494517749383337),(576,8855491110951476633678),(579,1121528812594897041),(580,1139514620849135674),(581,124806650757288),(582,1884275),(583,9298212975316300472413),(586,111234162421339913628229664),(587,1099002568523808882),(590,74962256311735308865028210),(592,990912325082046578),(598,126457662562382),(599,4612203982417885093917),(601,76171182131349938308202610),(603,15033663521),(604,94904624852840169098043423),(605,9335038901779036323954),(606,9150688572223633391731),(609,1139547610090455154),(612,9335169526508390031475),(613,1139547610761625714),(614,1139547610493157490),(616,981870487184056384),(617,9335174030111171895410),(618,1139547609687883890),(619,139104932528242),(620,139103388999794),(621,1121528813870030962),(622,136904365744242),(623,1017933374499733618),(624,1058472919582457970),(625,1058472919582482546),(628,9335137989766931775669),(629,8634067138824910782578),(630,1135030266030686301),(632,139104932921458),(634,9335174030110500823154),(639,1837534626316075094),(641,76473745654662473360932978),(642,1058473471284396146),(643,1022604971449958754996294475818),(645,9335173996571838972018),(646,9335106467318923386994),(647,37782326473739374294351901),(648,123615100291544634567647238),(651,71635385522569407101362208),(655,1085497268072366281),(661,12987503185538090393632),(662,8265073670418691309601),(663,9187559513781317812336),(664,15435980858),(667,86446830160536372779540512),(668,14351864145614343323654),(669,1035941727305842822),(671,16644177936),(672,14315123789751604543522),(674,15089733908562725388294),(675,15089887040847405711394),(681,1080943078694838302),(682,136345280569367),(685,91282533384915406173888526),(691,1080992560945946667),(695,113253590360079),(696,3383583),(700,16644833376),(706,1765477032278147158),(711,1058466873409659027),(712,3219755),(714,2629935),(716,3481903),(718,3547439),(721,128658296430698),(724,3383611),(725,16644685902),(728,1835041),(736,3547457),(737,3219811),(740,14647165200672710262850),(741,14942313105852063088706),(742,15052993570294320398402),(745,3219787),(750,3481935),(758,3383643),(759,9298240006262598221958),(761,9298244509318241714379),(762,32342160285471893740584991),(768,138546787393625),(771,1035908187906162790),(773,136351522848936),(774,2957607),(778,3383659),(779,2973999),(784,20771479611373918284407259527203119136),(786,10551803340134145040398),(790,1080944184179867760),(794,297140974714950986839901093940),(796,1116972981198831736),(797,127008761307271),(802,16913465468),(806,3416445),(807,15436824666),(808,8634058125027780444298),(809,1085487920612253835),(811,1040445877024571527),(819,9298240005718076661856),(836,16913318012),(850,15436316700),(858,1085495068646342832),(859,16644784218),(860,16644276252),(875,1139547611030405333),(876,1121528814205984976),(878,80273610948666),(879,80273610948672),(882,16644964464),(883,940910601039015841510602686524),(886,1008886590141939808),(887,34156139261156903793066016),(893,1035948324778795213),(909,127558852665479),(910,1139543212648317117),(913,1121523315976560841),(948,1135026961186545691),(961,1288155947734974496),(965,1135035757279698987),(966,131956831314032),(1007,113813011112078),(1008,2031846),(1009,2629919),(1010,12987016787981637378080),(1011,10588994084000791658528),(1012,10551947470165694996502),(1016,1008859099196284955),(1018,3383599),(1019,12986944725439260139551),(1020,111527207249060129654824974),(1026,37783101309046414865981457),(1027,11806425149669892284448),(1028,14508844018487257410486286),(1029,1080949679992578107),(1030,981834202628743191),(1033,10551947470165694996494),(1034,86441775180659589822799886),(1036,14020088505352482938909),(1039,14508844018487257410519054),(1041,942110),(1045,132505379938449),(1046,995363693812990016),(1047,16108011632),(1048,19647258394216945615552526),(1051,3514721),(1052,2892097),(1056,14508844018487257410486289),(1062,3416379),(1063,2580767),(1064,4612208486017445355549),(1065,1013431426891784399),(1068,76473081472792229632860314),(1070,34154552733070276633559054),(1071,123709286916303),(1072,1013426478417297472),(1075,14315123807345938333762),(1076,2031674),(1077,2031646),(1082,19647258394225192422604814),(1083,3383631),(1085,3416411),(1088,24181431311140196295327758),(1091,1085494517682217095),(1095,1035913683047817277),(1098,19647110820264355939139598),(1103,126454307012635),(1104,3481969),(1105,1080992561818869790),(1107,94905289007684416478355482),(1109,10470252679),(1115,132506252378321),(1117,11142315338119445266446),(1118,19647258394225192691040270),(1119,15435751482),(1124,131951865233441),(1127,132505379938511),(1131,129207784038539),(1133,1139531116342493384),(1134,34156139369243293977493518),(1135,3481963),(1136,139104060407989),(1137,3416427),(1140,8855473062466562695215),(1144,1058466323049865370),(1146,131951059542065),(1147,1080943079768596527),(1148,14020088508102268911676),(1150,13577366650333239574576),(1151,114363102093451),(1152,123709890977992),(1155,11585118260681968443421),(1156,19647258394225192691089440),(1158,58828167438379),(1160,16710967353),(1162,94909827478717237681414170),(1169,23879015370781403396653070),(1173,114859759342597481028821024),(1177,127007620407462),(1179,1292566082363932698),(1180,8296213655892576140887563882840074),(1183,9298244509318241820880),(1184,13356005721448725102666),(1186,279803768576604364068803043350),(1187,29319698112917294823981070),(1190,1121531012893655225),(1194,1040445877025063113),(1195,1139539913509396685),(1196,29319698112917294823981078),(1197,132506655146153),(1198,122408351372412926619615298),(1199,15101296721),(1202,7343049349592778218679346689310730),(1203,37781330205425513064038426),(1205,136905574113449),(1206,123709018407069),(1210,8634058125577939419334),(1213,123617277192009961460531234),(1214,11806208973589042167833),(1218,136904701657257),(1219,5050916748228279694518374927654944),(1221,122105197422654854925770786),(1228,1085496717980852429),(1229,117570471193471488694116358),(1231,136905574195431),(1232,309519165923766780676683456544),(1236,10551947481162623221791),(1237,11843219566322291834911),(1241,5301854223),(1243,309519165813032273038830600224),(1247,76171514199766513923891408),(1250,9150666051479267508390),(1251,8707921672962785788108),(1252,7583834161),(1254,8855419053355559501905),(1257,9335151511563212128460),(1259,114363102478351),(1260,109412398870107956041179215),(1262,76473450461721297466007696),(1263,120960977551507),(1268,9298240006267967611082),(1271,13577366650333239771216),(1272,129758144512172),(1275,9187564043226314293448),(1280,7383693401798483610300883088785451),(1281,1085466478122246202),(1282,1013430876330262673),(1283,91281499948405366939050026),(1284,130306826453197),(1285,14020088509751939129436),(1290,127558852591785),(1293,1085496717980950733),(1294,1053962164874338334),(1298,123709756670152),(1300,1058470172011749515),(1303,127008761258150),(1305,29319845686869884500394006),(1307,15200680102428179562528),(1308,1441214007528095776),(1309,9298244509318174744777),(1310,120960977158219),(1314,136905574121529),(1315,76171514199766512648708300),(1317,1040448076048335047),(1327,11806479192865622065184),(1328,136905372786914),(1337,19647258443765338347929626),(1338,986403230916870298),(1341,129207784521866),(1345,986402131404865678),(1349,1630414672719790122),(1351,96718677547955175890878481),(1353,1121528813870399654),(1354,1013431426086076573),(1356,1121528814205796553),(1358,113259361722383),(1361,131951865233435),(1363,12322934001327489499150),(1364,113253993013263),(1367,1116991675178483832),(1368,98967590600768),(1369,1040455772562333830),(1372,121510666330258),(1378,1058472370161959051),(1381,12987016787981905813536),(1383,1085466478122246174),(1386,132506252443860),(1388,1139544862318485692),(1393,13355924648408021327914),(1394,155186539809360769894013406616960666820642),(1396,13355929156955920621615),(1404,127001244287006),(1405,136904432885932),(1415,475159),(1417,1035926881885814886),(1418,24181431311148993462222862),(1421,279803768724178316658479456278),(1422,11806425149670160719904),(1424,1621361843598065703),(1429,131951059410991),(1430,109412398870107956040917039),(1436,123315045737123898500644930),(1441,1058466322915647623),(1460,1139544860841803964),(1461,122406174417886809864421391),(1471,129207784661199)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2387281 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x39a09dc0b700ad 0x39e02b88f500de 0x1b3c056821f0196 0x4ac339874d0212) (w 0x8a4073415f80e2 0x32c33986910f9a 0x14ba073c0ad0d9e 0x32c073813b0486)) (q (w 0x42436780ad0e6e 0x1c409586730e9a 0x2b8a038c0b302be 0x2ea073c2ad1402) (w 0x8a05dc10100ee 0x213411282210812 0x5442b980e30316 0xbc43c38157017e))) (q (q (w 0x20bc04f87c30e6e 0x26434888c90e9a 0x1c41c786af0f62 0x1c605980ad0d9e) (w 0x135a059c11d0169 0x6fc261812b95f6 0x5ec1d587cf0dca 0x4542b885fb07ea)) (q (w 0x474348878705ba 0x2b43cb81f50e9a 0x1c603887a50d9e 0x24e208ac01d0a89) (w 0x742e4411d803a 0x55e00e85ca8277 0x17320afc01d10cd 0x741384167803a)))) (q (q (q (w 0x5d600e853882e7 0xf120bcc01d0c69 0x74288417b803a 0x62e00e8ae48313) (w 0x2ce20c8c01d12b9 0x743104197803a 0x69e00e8b6a8333 0x11a0d7c01d1335)) (q (w 0x7412c4047803a 0x6de00e83748367 0xf620d4c01d0351 0x740f841c3803a) (w 0x1a603483fe803b 0xb62003c0070079 0x109452241db8652 0x159c1b58451007e))) (q (q (w 0x19cc27081f90606 0xbc405b882f0dca 0x3ac029810f0d5e 0xe8c1d480d100b2) (w 0x1b3c39b874d0586 0x19cc19088fe807f 0x1d3436782f1016e 0x1ee2087c05701a2)) (q (w 0x23a4447866f0242 0x1d2435582d7158a 0x3ac06882ed0e66 0x122090c05700a6) (w 0xfe41b881011146 0x20dc01784230cce 0x16dc2df85710b52 0x13dc02b8b1d0dde))))) (q (q (q (q (w 0x14d41ab4049807a 0x12024c0490476 0x1d2c35e874700de 0x2cac02480058cc2) (w 0x6840fc830510be 0x13f409084e105fe 0x34401e82c30086 0x43c1cf805300b2)) (q (w 0x15c1a580eb0216 0x12446782fe8093 0x1261a582c300a6 0x14fc43480d5016d) (w 0x15c087c6b910d6 0x1a7c0c7810c8243 0x19843a586bd0e4a 0xd8c08580b10242))) (q (q (w 0x138442c89bf0506 0x233c02e8653074e 0x15c1d4834b0416 0x13f4337405d8586) (w 0x22fc06a8241016e 0xa740f7803d0d4a 0x15c086c03d0216 0x1f841be87c08243)) (q (w 0xa3401e88bf09fa 0x24fa0d0c00b0416 0xf5c29681a1005a 0x1741468121079a) (w 0x194c467820b1506 0xea41a580110016 0x2e16183a70756 0xb4330831b0009)))) (q (q (q (w 0x1d1c3858a830102 0x2c3a682c30086 0x1d440138748800b 0xe9c48084f709fa) (w 0x1202ec2c3007a 0x1af402e8747022e 0x2540d8819a800b 0xbf403182a300be)) (q (w 0xb0c0408321025e 0x17e1618a8280bb 0xa0c17d83050499 0xd6c3d5409587ce) (w 0x15c04a86670e5e 0x14543f0409591ea 0xfcc248814b089a 0x2545bf84650966))) (q (q (w 0x17402f806d00aa 0xe8400583ab07ae 0xe9c1d4834b000a 0x217202ac2730586) (w 0x21d440582410106 0x24cc27881530156 0x23d414182fb054a 0x20403680570242)) (q (w 0x9cc02a83eb00be 0xd2c00283a10016 0x15616183a70752 0x58c338811b0f45) (w 0x159c3c587f51342 0x23d401888bd0b6e 0xe9c1d5806d0102 0x9454180570586)))))) (q (q (q (q (q (w 0xd8c13c80b105ce 0x2c02a82bf14ea 0xea41a580050742 0x3c2002c2c3074e) (w 0x17c04081210506 0x141e6885f1202 0xb0c1d483a70696 0x14c16187de800b)) (q (w 0x268439a400b800a 0x9639287370e7a 0x4404e82e311fd 0xc600280eb0092) (w 0x9e42288ac50819 0x27400580530062 0x14024801101d6 0xfdc51c87468063))) (q (q (w 0x16bc2d488370b6e 0x34401f8025046a 0x2c448083ab0216 0x16402b84e111b6) (w 0xdac1ed81ed060a 0xc417f82e304f2 0x27400582c300a6 0x14024801101d6)) (q (w 0x19c405b874a804b 0x13dc022403f8d9a 0xf6c0f68025133e 0xf4171827906d6) (w 0x236c480803105fe 0x12404e810b0016 0x4400280eb00a6 0x13ec01e40058586)))) (q (q (q (w 0x10aa002c0050017 0x1409f80050b1e 0x75c04d402593be 0x107415a81ca8063) (w 0x1163fc849b083e 0x1ca435d81a50d01 0x2874451800e8093 0x14e1578192801f)) (q (w 0x136119804d0469 0x9202ac90d0e95 0xcca02ccb430582 0xa6c06f405d8916) (w 0x97c13087e50402 0x13a202fc5b70bf6 0x11d2040c24f07ca 0x6ac292408383ca))) (q (q (w 0x24ac4bd81451062 0x15cc32685710b6e 0x262c02b4095820a 0x44c17b810a8137) (w 0x102c1ed409d8b62 0x13c422183d28157 0x8fc12f40df82fe 0x25f42a381b681d7)) (q (w 0x7440e985b70bf6 0x1f417788310ae2 0x28e2078c243017e 0xf7409141179072) (w 0x1be43d880f08237 0x48605f89450e6e 0x1e3a097c0b50001 0x259c3d541938fe2))))) (q (q (q (q (w 0x2b431641938326 0x1e5424781d4815b 0x4cc09881cc8337 0x1acc1d981d48343) (w 0x13dc2bc873b0f36 0x17ec09341ab807a 0x2920d8c571064e 0x26a2052c37106ee)) (q (w 0x1cec35983b30352 0x1ed4380879b0f52 0xa5c25b84f30832 0x1e8c1d981a88397) (w 0x91400187af0d5a 0x238c426829703c2 0x15dc2cc81a10ae6 0xcca001c4b7062e))) (q (q (w 0xd044ad82ab024a 0x46c27683550732 0xa5c20d800307ba 0xc5c2b9887b00ae) (w 0x26c12f4003896e 0x8c0fd83c102ae 0x6a41c683bd0482 0x1d143cd86a7011e)) (q (w 0xc3c8878f0e5a 0x16642db85fb0342 0x15cc2bb8571109a 0xbb402b807d062e) (w 0xe0e58297096e 0x79a011c2cd0fa9 0x2b6404b84bd029a 0x23e23b84c9040e)))) (q (q (q (w 0x94412f8255155d 0x23e047823b049e 0x1f1c23981ad0971 0x25e02b873b01ca) (w 0x16dc04b808f0045 0x15c4426887b11c6 0x15c03e81810ae6 0x1e6c3d483310e76)) (q (w 0xe00184f30832 0x1f1c011c4f70079 0x46c434808f8826 0x15c00182ed0836) (w 0x1cec05e873c812f 0x1f5204dc72f0e4a 0x15e401187510502 0x25c03e82ed0136))) (q (q (w 0xe04e800300ae 0x14d4251823b02b5 0xe00186b6812f 0x106c434808f00ad) (w 0x23e00180a1013e 0x42407a833b0805 0xe35b8003011e 0x23e10883590915)) (q (w 0x2852001c0030b55 0x1c7406d409b8882 0xee01d83dd064a 0x6aa05ec22312e9) (w 0x2f414180db87ca 0x78c00a40bd82c2 0x120c4ee84a711c2 0x3ea07ac09b12ea))))))) (q (q (q (q (q (q (w 0x11cc12080fb8aaa 0xec01e84f70d72 0x46e050800310d2 0x8ec539818f007d) (w 0x27740e7827901de 0x84400a80d908ea 0x3d4141811b0102 0x21a402b80e5017a)) (q (w 0x5605080030076 0x14cc11d80b70a7d 0xcb4467840101b6 0x39400a8329064a) (w 0x284001886900ae 0x17200ac03d0066 0x44162817109c6 0x10fc224403b87ba))) (q (q (w 0x7d423082790506 0x18ec4cc803b0292 0x1f1a01dc3dd12b6 0x90c07d403f89ee) (w 0xfc019818f0c8a 0xec434803d00ae 0x1adc05080150006 0x26ac51c4003813a)) (q (w 0xc3c02f849a802b 0x7740d984fe8077 0x28e411f823d0076 0x15c41d788a10b6e) (w 0x1fa451989590aee 0xfe18780e50836 0xfc01e89b30149 0x1762388056807f)))) (q (q (q (w 0x35c0c2846905bd 0x201c11f823d0346 0x22842cc85b71472 0x76420d85770ae2) (w 0x31c2aa803c80bf 0x1c043d4805700be 0x28437288690f6a 0x201a040c0230006)) (q (w 0x11cc0ec80bd8346 0x28e411f823d00ae 0x15dc2b885990b6e 0x35e38087b50836) (w 0x36618c84370035 0x8fc11e801d0a82 0x76403a8a7302ea 0x11cc1b881d50182))) (q (q (w 0x205400f803d00ae 0x1c043d480d7018e 0x1b9443480e50f6a 0x7601180810006) (w 0x1acc0ef805d0ced 0x7e12182410faa 0x28e42db85a91229 0x3943e3801f00bb)) (q (w 0x27c37288690046 0x1adc0508003003a 0x7601187508007 0xfda001c09d0006) (w 0x70200fc307077e 0x189c01d40818556 0xaac2f08aa68077 0x3060ec80c5008e))))) (q (q (q (q (w 0xc3c36d87310ade 0x18c01440c580ae 0xb1c46b8677054e 0x21d40a481cf03ae) (w 0x11240a1815302ba 0x108413c843f145e 0xf744ad80a31436 0x90c03e80ed08c6)) (q (w 0x13dc23187d500ae 0x284001803d10d2 0x1f3418780c08053 0x8c03e87b50e02) (w 0xa405083dd00ae 0x16dc075803a8053 0x16ac01485788077 0xa405080608053))) (q (q (w 0x21d2014c01d0006 0x2c435a8153039e 0xf1c1e6843f145e 0xaac44040c19202) (w 0xd2c18280d10746 0x30456a83fd0842 0x16ac23183dd00fa 0xc01480a100ae)) (q (w 0x2acc0ef88aa8183 0xa9412b84bb067e 0xf2c4ab83fd0286 0xe7421d40c787ba) (w 0x35e1ee83c713d2 0x271401a814b13e1 0xaf40ae81e9145e 0xf740518a7b0bde)))) (q (q (q (w 0x30406380d71452 0xf7400180290146 0x214c4aa40358142 0x28424e40c19202) (w 0x9419182890652 0xd416080c100b2 0x27400e80030052 0xd60d981b68053)) (q (w 0x1cec06a824100b9 0xec3fa81c880b3 0x1f34239807d03b2 0x1c043bc873b0f52) (w 0x213c017405d80ae 0x1cec06a82410c4a 0x115c023861c818f 0x25c1a28469039e))) (q (q (w 0x13ac04784410136 0x1f406386b307ae 0x1c043da805708e6 0x25e20287790f8e) (w 0x13ac13c806705d5 0xaac252843f07aa 0x2ba422d830508d2 0x53c302861d024e)) (q (w 0x14fc35981cf03a2 0x1f41c080c7117a 0x1f54121805708e6 0x1ea439d87b5012e) (w 0x101401e87790f8e 0xc01480a10662 0xf4c10886b280cf 0x121403e851f018e)))))) (q (q (q (q (q (w 0x256c26c860b00ae 0x6cc0ab8094812f 0x2561b8837b07de 0xc2c04a80f10d29) (w 0x53c3028127003e 0x1f445e81d103a6 0x1f54121805708e6 0x1cec38087b5012e)) (q (w 0x28401e80670ef2 0xa43d483310006 0xa4198841b00ba 0xbfc46f8a8a80bb) (w 0x43c03685ad065a 0x35412080c7005e 0x15c3e3873b0d66 0x221c31c402f88e6))) (q (q (w 0xbc1eb84a1011e 0x22ea033c405000a 0x54c22d806d0c2e 0xc9421682ab0602) (w 0x23e141843f02ee 0x2a3c29f832d0869 0x128428386390b6e 0x90c017808f07aa)) (q (w 0x1f1c39d80670faa 0x15c2398405000a 0x18e2047c0290006 0x25e00280a30c76) (w 0x3840c482b108b5 0x26e023881f0c3a 0x195c18282870035 0x26a00dc71b0862)))) (q (q (q (w 0x6c03688dd08da 0x18e400c871b0862 0x6643ea83d70942 0x1acc02b847303b2) (w 0x101404787cd00b2 0x1741768005012e 0x1ed405080030726 0x1ea439d83310e02)) (q (w 0x229a00cc0290f8e 0x35402b8247036a 0x8c00c401b8d52 0x8e0ec8a728033) (w 0x17609880cd0df1 0x2b5200cc0190039 0x6401483cb09d6 0x2b52047c0030142))) (q (q (w 0x23c51d822d1202 0xc05080190052 0x11cc2aa8808811f 0x1b9427b807d03b2) (w 0xa402b803d0b56 0xffa00ec01d011e 0x64001810b079a 0x25a00ec01d0212)) (q (w 0xa401e84f700ce 0x19e001801d0142 0x16dc0b78a8f0a7d 0x90c2028507005e) (w 0x21a43e3809708e6 0xca401e84f70c8a 0x19c51d890100ae 0x6400180a10052))))) (q (q (q (q (w 0xbe01e8033003a 0x6401483cb033d 0x19e00180a1003a 0x13dc37280590d71) (w 0x6401483cd007a 0x141a02cc02f0006 0x28e420285b708e6 0x1b943e380970486)) (q (w 0xf427b864510d2 0x28400e802900b2 0xcc033802f0006 0xcac21a4029807a) (w 0xf427b853f0c72 0x46400283cd0942 0x42c1e684a10496 0x7400280a10052))) (q (q (w 0x44a001c0190006 0x1f8200cc109140a 0x1f402240038006 0x1f8c58e401d83b2) (w 0xbe0d481028053 0x14ea019c1f70b71 0x218401682c10792 0x16601682ed0126)) (q (w 0x4a033c3df14c1 0x7ac4e3898508f6 0x10f400483dd0a0a 0x4e21e84f08013) (w 0xc047c0d30509 0x16fc41b822a8127 0x10cc10f81cf04c2 0xcf410b8932812f)))) (q (q (q (w 0x10cc01e809705ca 0x24c18281bb0026 0x24e001800b0012 0x13c04184db014d) (w 0x13e04980030016 0x13c041c4451055 0x13e001800b0126 0x24e2ce81a1008d)) (q (w 0x1eac3d282430029 0x56397876d0f1e 0x5fa04bc3670e51 0xf404dc1d50756) (w 0x1a8c1ac850a8143 0x7541d583b3037e 0x27340508096818f 0x104c02f87a2819b))) (q (q (w 0x1db43c787a50302 0x106c39786eb0f3e 0xfdc1d584d480bf 0x24c34e86050912) (w 0x1cdc2b781d90222 0x1e5a069c7310e5a 0x177417a40a18142 0x1f42bb8947007a)) (q (w 0x31c07280570302 0xb52063c3fb12d6 0xec03e8571014a 0xf406386e90ed6) (w 0x33406980a103b2 0x14044b5805700be 0xa0202fc3fb0836 0x2863e7805706a6)))))))) (q (q (q (q (q (q (q (w 0x1dec12180331471 0x273404b80a1061e 0x65450380568067 0x28e403b89d90492) (w 0x17042ce83270c2a 0x164430285fb026e 0x42c283f70b86 0x1cf439487370762)) (q (w 0x1de20d80030a02 0xfa063c9c906bd 0x31c3bd87b70e0a 0xc28080770142) (w 0xa6c4f7804a807f 0x12e2e981730522 0x1ec0af81af0201 0x1614093837f06e2))) (q (q (w 0xfdc00f83bb0096 0x21dc45088370fee 0x16f42df85c10ae2 0x1e5c1218a390b6e) (w 0x1ba43c8876b0f3a 0x54019803f0e5a 0x2c02f841b0a02 0x39a00ac003009e)) (q (w 0x21ec47182db096a 0x15cc05d868e8067 0x4ec0b3861f0066 0x1eb437885f5075a) (w 0x39424984f90b46 0x2202019c3070616 0x3942d182ad1366 0x48c29884ad0066)))) (q (q (q (w 0x1f02019c40f0a3a 0x26cc256403f89f2 0x14c401f82430172 0x26c45f40338066) (w 0x54019807f007a 0x13e43c940338006 0x54019864e807f 0x1bc40ec803a8067)) (q (w 0x6042b884f90f1a 0x12b4298850100ae 0xfc0198003002a 0x764022403b802a) (w 0xfe39b87290ade 0x116399809700ae 0xeac0bf80b50d11 0xc022803d03aa))) (q (q (w 0xee01d8033002a 0x1dac3cb801d00ad 0xcc01d8793139a 0x54035401d802a) (w 0x2c2334015803a 0x19c001401d8006 0x25ac053401d803a 0xce26d83fb0372)) (q (w 0x4a401dc3f3133d 0x4a2022c3050286 0x267c04783f3060a 0x181418881268097) (w 0x73c50180470cbe 0x102027c6db0e62 0x15bc01e804f008a 0x10f400e84db00ae))))) (q (q (q (q (w 0x18c200ec7290006 0x1160ec82d1008e 0x11e39483dd0189 0x1cf402b856f0089) (w 0x2c023873501be 0x1b6c00e8737012e 0x7600a80030e62 0x116551802f0d5d)) (q (w 0xf5456580b1022d 0x24c31840478756 0x7644db849b0f6e 0xf54022404f80fa) (w 0x1163d886f90756 0x28bc13c834b0461 0x119c2f7815d03d2 0xccc15e82c701be))) (q (q (w 0xf744c280a309ba 0x1f40258a6080bf 0x37c001404b80ae 0x116023804480cf) (w 0xc2c04a81210d21 0x7440a78605024e 0x159c12188bd03a6 0x1f437c87b10f9e)) (q (w 0x49a023c2cf00ae 0x13c20a80930c0a 0x11c027c30f03b2 0x1f402284eb04f2) (w 0x19c02f803d00ae 0x7400580030096 0x2541fa4045802a 0x53c3028127003e)))) (q (q (q (w 0x90c45e81d303a2 0x1be43d887cf0ace 0x29458d401f80fa 0x7e03e801f061e) (w 0x97408e884f01b9 0x141c30e85b700a6 0x74c0e88137029e 0x90c0c888bd0c12)) (q (w 0x1f0c3e78567032e 0xeac03e86f90f62 0x15c03e804f003e 0x12c0338045051e) (w 0xf420d800300be 0x7e00a801d0016 0xb9428381cf146d 0x90c4fb8279080a))) (q (q (w 0xb2c01d8a60808b 0xeac275804504e6 0x1dec02b8987031e 0xee02f87730066) (w 0x7fc09b804d12c9 0x4ec0bc86090baa 0x12541df83bb0322 0x228441b86e70a42)) (q (w 0x16fc2d486150c9a 0x28e42db85b90b7a 0x37c3bd82430902 0x1dcc3b7803b0eea) (w 0x74005805f003e 0xe4c00185010836 0x227c017401d802a 0x7e3d686f10d56)))))) (q (q (q (q (q (w 0xbe00f83c30d55 0x1f0201dc9370205 0x123201ac7ad006a 0xf5c00f4045803a) (w 0x6c4082401f8756 0x47c3994047814a 0xcbc11784cc809b 0x834281824f088e)) (q (w 0x7c299840d09d6 0x2c4a00fc3fb09a6 0x13e254848703ca 0x13f41e883d5088e) (w 0xdb401a4053860a 0x17ec0c3816b046a 0x41c0718831109a 0x40c1bb85730ae2))) (q (q (w 0xe9415580d11246 0x1eb421480530746 0xc4433783070de2 0x90c27e807d008e) (w 0x2a6428b84a880a7 0x19e1d583d5088e 0x2a64027845d09b9 0xe9c15e8279088e)) (q (w 0x30c1bc404f80ce 0x181401a818904fe 0x74404a814f0bd6 0x1ee40c788bd03a6) (w 0x1bc43d680d1009e 0x19bc1858307060a 0x13f403e80470622 0x74c1b6404f8486)))) (q (q (q (w 0x97c12e8035030e 0x16dc2fd8235046e 0x40c2b98571109a 0x14c1a0834b009e) (w 0x7c3448243005e 0x1bc41878307105e 0x1f427e80470f5a 0xc02b803d009a)) (q (w 0x7e00a8045003a 0x7400f811f0ee1 0x20ac1ea84ea803b 0x73c33580410306) (w 0x91c0c788bd0702 0x1eac02b82430036 0x17c3d1876d0066 0x8ec2218b688037))) (q (q (w 0x63c06488bd099a 0xfec02b824703b2 0x241a00fc05f0f46 0xc240bc817b03fe) (w 0x15a017c361061a 0x23e4290802f05a2 0x16f42d4864d1142 0x90c51c85b70b72)) (q (w 0xf400f87ab0cce 0x17c3d1801b0f4a 0x1e7c39783930a02 0x54005806b0eda) (w 0x143a00ac01d0006 0x6e42883b90962 0x7601580af044d 0x274a00fc3c31031))))) (q (q (q (q (w 0x11ac00f402b8756 0x154c54e8162803f 0x12bc00d402f80ae 0x42454a80188037) (w 0x30401240198216 0x1161d88986806b 0x4407983e304f1 0x14e099805c809f)) (q (w 0x11a441b852b0845 0x17658e816d0b7e 0x132c1d584690711 0x17602e823b09aa) (w 0x1cc189845305e5 0x2ac2018c031028e 0x1b02033c1bf06b2 0x1af436386cf00ba))) (q (q (w 0x233c37d8a4680bb 0x4e4549406b8116 0x43964073827e 0x204c40640018e7a) (w 0x189433d4077820a 0x22e1a680aa80f7 0x4aa001c00310d5 0xc5bf82c106ca)) (q (w 0x13f404d87a0812b 0x25401e81ef0c9e 0x25e026848d0006 0xbfc0c280230059) (w 0xfac50482e308ca 0x23c406880e90162 0x17bc0fa834f0116 0x141608025015a)))) (q (q (q (w 0x1c001800d00ae 0x8e04b804d091a 0xb63cb80b30079 0xccc162813d09bd) (w 0x261439184dd009e 0x8c00583dd00c2 0x1a7a011c003001a 0x9f2027c661031a)) (q (w 0xd040f7864f052e 0x84c180826f00da 0xe5c15083ab07c2 0x76c278817f09ae) (w 0x12340018023012a 0x9408f809080c3 0x3402b82c100b2 0x9624680230006))) (q (q (w 0x1fa027c06f009d 0xd2012c02500c2 0xd6001800d0582 0x9401a800b013d) (w 0x642d880238046 0x47c30340238046 0xc00680050146 0x962468023081a)) (q (w 0x103400186d70671 0xd6011848d004a 0xc6418a85ed02c9 0x10c07285b70552) (w 0x1e5452f824306be 0x1e8c3e48017091e 0x9401a807e802f 0x1a7c1d584a0804b))))))) (q (q (q (q (q (q (w 0x1854325801f1416 0xf6c3a984cf165a 0x28c1a7840504de 0x3400286df03ea) (w 0xfec4b58066803f 0x4bc1d584d10ea6 0x7c3a2803d03aa 0x1d343a587470822)) (q (w 0x15c01180030e4a 0x204505401f804a 0xd630e86551282 0x70c03681f90cbd) (w 0x133c20580350126 0x101413783db0e7a 0x1b740fa80a3069e 0x764001800d000a))) (q (q (w 0xd639886db00ae 0x9e401b842509e1 0x225201bc4c30ca2 0x135c036821f161e) (w 0x7d4137834d006e 0x2c001800d0dba 0x10e012801f0046 0x135a02ccab902fd)) (q (w 0x164030c26f0426 0xc021801100cf 0x401e40438016 0x1cd439780350086) (w 0x76400580250046 0x9ba01ac057003e 0xe0a021c1f5069e 0x10c040c13f027a)))) (q (q (q (w 0x10e1fd800d000a 0x19e001800b00ce 0x1b440387e300ed 0xd3426b8037043e) (w 0x440fa803d04de 0xc02b804300ce 0x2c00f80250046 0x4d43764067806a)) (q (w 0xf0c25086ac8117 0x16e432685230756 0x1e8c3e4824314be 0x22f405f81c4812b) (w 0x66433540979012 0x1bc0fc866d0cf2 0x2540c7809700da 0xf41ed84cf0816))) (q (q (w 0x1404581f5069e 0x15c0ec8003001a 0x1da43c88198812b 0x2fc13d409781ca) (w 0x180434b8303060a 0xda407e805b11fe 0x18c01e834106a2 0xc040328a4a80b7)) (q (w 0xc05580638642 0x16642db80bc80cb 0x7b411c85ad0b52 0x19e41d5805b00ca) (w 0x2c411e823f03aa 0xf4036806f0476 0x29cc38287b70f3a 0x64c04b8967103e))))) (q (q (q (q (w 0xbb400b808b031e 0x76420d8003001a 0xd4033809500ae 0x8c012801f0016) (w 0x16e0cd87a2802f 0xeb40d980d902cd 0x75408a8145075e 0x1d40d3823d047e)) (q (w 0x1c143db879d00f2 0x25c4b3881f14e6 0xf402d818f0326 0x19c04a80170132) (w 0x15c01181d9006a 0x5e005801f004a 0xf413b802b03a9 0x18b4339806d00c6))) (q (q (w 0x1e5c038847101f2 0x341fd80430196 0x1cdc20d80570006 0xb2015c0230f86) (w 0x1c2016c737000a 0xb431680ad0196 0x5c3d2802b0f9e 0xc006801f0016)) (q (w 0x16540b14017804a 0xdc10f806d100e 0x440fa834d09ae 0x208c021806100b2) (w 0x1b340cc81d90daa 0x1b2435e86cf0d8e 0xc01280170d76 0x1ab2008c0570046)))) (q (q (q (w 0x8c02b8537031a 0x103424b40178022 0x4aa00fc3fb01fe 0x7c0b08339037e) (w 0x7e07f80430a1a 0xd3c1ed840b0669 0x872015c00303ea 0x4f409c801d129a)) (q (w 0x2404015813f0102 0xc013800d000a 0x8c00f8000803b 0x9400e8003007a) (w 0x13a000c0110016 0x1d4c3a280f900a2 0x8c00f80570e96 0x74001803d0836))) (q (q (w 0x4008800b004a 0x2c40c68678804f 0x1e2c3e48a7308e2 0xae02b87690f3a) (w 0x8c3ca8051002d 0x2c012801d007a 0xd840bc40178022 0x148416981fb0532)) (q (w 0xb440c5834908b2 0x63c23589a10152 0x19344508053002e 0x15c43fa85a90c2a) (w 0x297c2db85b90b7a 0x7c280802b0486 0x7420d80030046 0x4008800b004a)))))) (q (q (q (q (q (w 0x5e02b802703b2 0x14447b818d0d5d 0x32c3cb87cf12ce 0x401380170ace) (w 0x7c012803d003a 0x15c01180030016 0x5e41180018022 0x107c0ac860d1641)) (q (w 0x24240b482990042 0x90c1a486ef117a 0x5c00f86d51146 0x1b3c36681d9031e) (w 0x4400086bb0d7a 0x15c01180030a02 0x400c85b10003 0x4600180850003))) (q (q (w 0x5545bf82c10119 0x1fa00bc0010006 0x5e00580170022 0x4403f840d00d5) (w 0x400180170016 0x233c50486d88023 0xd3c1ed840b148e 0x14039803303ea)) (q (w 0x4bc3964005801a 0xbfa006c72f0e7a 0x1b41c5832d0be6 0x1e7407c81d508e2) (w 0x16c02b87530f56 0x2d43a24017801a 0x1114523401d8e8e 0xc0058467010a)))) (q (q (q (w 0x22f200fc0110002 0xc7c0e785f313ae 0x90c00f843d05ca 0x16c0c78017003a) (w 0x119c0028085001a 0x4420d843d007a 0xc00080570016 0x1b5200bc1ef001b)) (q (w 0x1404286c5008a 0x1b1c00b882307e2 0xc00686bb0d7a 0xe41c340058002) (w 0x3619482ed144a 0xe1c00d896d0d55 0x14c427c87930f82 0x140068329010a))) (q (q (w 0xffa006c0030002 0xf7c0be821b041e 0x10404285f3127e 0x3421e8141010e) (w 0x400283290006 0x340478010801b 0x400283290006 0x400c85b10003)) (q (w 0x104400a88228003 0x11c01e40058002 0x1d043a380f71552 0x402b86bd001b) (w 0x541f881ee8023 0x4600080050022 0x15c00080150019 0x1b5402e86d2801b))))) (q (q (q (q (w 0x1b341878199019e 0x1af436086cf0d8e 0x15c00686bb0d92 0x160008011000a) (w 0x3600083430e51 0x1ccc32f8313007d 0x15c00087370e52 0x8ec27e81f28023)) (q (w 0xbdc1e684d5007a 0xddc10140178fc2 0x90c52f828b0b6e 0x5c3e0401989fa) (w 0x19bc189801903de 0xf441784fd0ee2 0xbdc5958a9d0022 0x402b848d06e6))) (q (q (w 0xa43c14011800a 0xf435284fd0482 0x4402b8373105e 0x1f44184011809a) (w 0x1a3c1208771017e 0x20bc35284fd03b2 0x1400082f7007a 0x661b9804d00ae)) (q (w 0x19bc299823b016d 0x13f407283fb07c2 0x1f8401e864f000e 0x12340268019021a) (w 0xdcc0088057000a 0x244424d400783de 0x462db8627100e 0x1a7a00cc05f013d)))) (q (q (q (w 0x1af4341805502a2 0x1f403d401b8e4a 0x257c47e401d85de 0x7436681c70daa) (w 0x15c445081fd0092 0x76458e85b70b7a 0x40de80b10036 0x15c0058019007a)) (q (w 0xbdc00280070006 0x20b451e401b800a 0xd1c4028b1501a2 0x198402a874b0626) (w 0xfb439286bd0e82 0x2a745958393000a 0x2242ad401d8002 0x15c43fa8877005e))) (q (q (w 0x2a74595803d0022 0x6400d801d0002 0x1400380030016 0xf34096401180ae) (w 0x44182840307fa 0x2102008c01b000a 0x343438665017e 0x1664018400d8002)) (q (w 0x24c2bb85e10c62 0x1cc4024865f0e6a 0x360068001153a 0x2aa43a280f90e95) (w 0x7600087250d7a 0x76400687e700ed 0x1b02006c001153a 0x6f4159800d001e))))))))) (q (q (q (q (w 0x4400e81d9007a 0x2c00280030032 0x6c54e80070836 0x2a8a006c00100ae) (w 0xe0401d867305ee 0x6f42b387cf0486 0x1c002800b0032 0x1dd439b874d0006)) (q (w 0x3402b83530d9e 0x52002c09d0002 0x361b980078002 0x5c3378a8f0d11) (w 0x16dc399848d05ee 0x1dc434781a50ae2 0x400684fd0e92 0xff2007c03d00ae))) (q (q (w 0x244007812d0676 0x1d240028003033a 0xf402b800d09fa 0x1fc27a817e801f) (w 0x14006848d001e 0x1042006c1ef0006 0x2400e400f800e 0x12c20d80050002)) (q (w 0x15c00387410e8e 0xc0028001001e 0x22dc0474007801a 0xc003800b088a) (w 0x208c003c005001a 0x2b3c04180408013 0x1b5412183810cb6 0x136c02b818f0026)))) (q (w 0x1af4360800915f2 0x400680070d76 0x16c2000c003000a 0x4084810b00d2) (w 0xa 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h59 h76 h91 h95 h97 h107 h108 h114
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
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
  have u96 := (R u127 (R u95 (R u91 Z1586 91) 95) 127)
  have u93 := (R u127 (R u95 (R u91 Z1592 91) 95) 127)
  have u87 := (R u127 (R u95 (R u91 Z1597 91) 95) 127)
  have u79 := (R u127 (R u95 (R u91 Z1598 91) 95) 127)
  have good : Claims4 f s2387281 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z1299 18),(R (R Z2485 u111 111) u128 128),Z3762⟩,⟨Z330,Z1769,Z2789,(R (R Z3924 u76 76) u93 93)⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2009 u111 111) u119 119),Z3071,Z4013⟩,⟨(R u82 Z1012 82),Z2229,Z3491,(R Z4116 u107 107)⟩⟩,⟨⟨(R u1 Z100 1),Z1406,(R u59 Z2609 59),Z3816⟩,⟨(R u1 Z420 1),(R u98 Z1828 98),(R (R Z2906 u119 119) u128 128),Z3947⟩,⟨Z791,Z2041,(R (R Z3199 u61 61) u64 64),(R Z4032 u87 87)⟩,⟨(R u18 Z1077 18),Z2320,Z3555,Z4135⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),Z1503,Z2680,Z3857⟩,⟨Z525,Z1892,Z2948,(R Z3969 u79 79)⟩,⟨(R u18 Z890 18),Z2064,Z3323,(R Z4067 u96 96)⟩,⟨(R u82 Z1121 82),Z2344,Z3619,Z4157⟩⟩,⟨⟨(R Z272 u2 2),(R (R Z1631 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),(R Z3903 u96 96)⟩,⟨Z632,(R u98 Z1938 98),Z3001,Z3991⟩,⟨Z970,(R u34 Z2134 34),Z3399,Z4095⟩,⟨Z1202,Z2371,Z3688,Z1202⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1319 82),Z2512,Z3773⟩,⟨Z374,Z1791,Z2799,(R (R Z3929 u76 76) u107 107)⟩,⟨Z777,Z2014,(R u59 Z3079 59),(R (R Z4018 u87 87) u93 93)⟩,⟨Z1027,Z2235,Z3498,(R Z4121 u107 107)⟩⟩,⟨⟨(R u65 Z118 65),Z1413,(R (R Z2641 u119 119) u123 123),Z3827⟩,⟨(R u1 Z426 1),(R Z1850 u108 108),(R (R Z2910 u119 119) u128 128),Z3952⟩,⟨Z797,Z2045,Z3220,(R Z4053 u93 93)⟩,⟨(R u18 Z1088 18),(R (R Z2328 u111 111) u125 125),Z3589,Z4139⟩⟩,⟨⟨(R u1 Z206 1),Z1515,Z2691,Z3868⟩,⟨Z574,(R Z1900 u97 97),(R (R Z2961 u123 123) u125 125),(R Z3973 u79 79)⟩,⟨(R u82 Z903 82),Z2088,Z3335,(R Z4073 u96 96)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2357,Z3635,Z4161⟩⟩,⟨⟨Z293,(R u34 (R u1 Z1669 1) 34),Z2753,Z3908⟩,⟨Z651,(R u98 Z1949 98),Z3010,Z3997⟩,⟨(R u18 Z974 18),(R u98 Z2152 98),Z3446,(R Z4103 u107 107)⟩,⟨(R (R Z1232 u87 87) u96 96),Z2380,Z3721,(R (R Z1232 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z1332 82),(R (R Z2539 u97 97) u114 114),Z3799⟩,⟨Z387,(R u34 Z1801 34),(R Z2805 u114 114),(R Z3936 u76 76)⟩,⟨Z781,Z2020,(R Z3097 u64 64),(R (R Z4023 u87 87) u107 107)⟩,⟨Z1039,Z2242,Z3519,Z4125⟩⟩,⟨⟨(R u65 Z128 65),Z1455,Z2647,Z3832⟩,⟨(R u65 Z447 65),Z1874,(R u59 Z2916 59),Z3958⟩,⟨(R u18 (R u1 Z833 1) 18),Z2052,(R (R Z3225 u125 125) u128 128),(R Z4057 u93 93)⟩,⟨(R u82 Z1103 82),Z2332,Z3596,Z4145⟩⟩,⟨⟨(R u65 Z226 65),Z1546,Z2700,Z3877⟩,⟨Z618,(R u34 Z1906 34),Z2966,(R Z3978 u79 79)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R (R Z2112 u97 97) u107 107),Z3352,(R Z4077 u96 96)⟩,⟨Z1184,Z2362,Z3661,Z4165⟩⟩,⟨⟨Z309,(R u34 (R Z1729 u2 2) 34),Z2762,Z3913⟩,⟨Z671,(R (R Z1979 u47 47) u55 55),(R Z3017 u114 114),Z4005⟩,⟨(R u18 Z985 18),(R u59 Z2180 59),Z3460,Z4108⟩,⟨(R u91 Z1265 91),Z2453,Z3738,(R u91 Z1265 91)⟩⟩⟩,⟨⟨⟨Z88,(R u95 (R u91 Z1378 91) 95),(R u34 (R u18 Z2561 18) 34),Z3806⟩,⟨Z406,(R u34 Z1811 34),(R (R Z2883 u55 55) u64 64),(R Z3940 u79 79)⟩,⟨Z785,Z2028,(R (R (R Z3120 u108 108) u123 123) u128 128),(R Z4028 u87 87)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z2300 u47 47) u61 61),Z3540,Z4130⟩⟩,⟨⟨(R Z164 u2 2),(R (R Z1473 u31 31) u61 61),Z2670,Z3852⟩,⟨Z512,Z1881,(R u59 Z2928 59),(R (R Z3963 u79 79) u87 87)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2056,Z3317,(R Z4062 u93 93)⟩,⟨(R u82 Z1113 82),Z2339,Z3615,Z4153⟩⟩,⟨⟨(R u65 Z237 65),Z1617,(R (R Z2724 u55 55) u61 61),(R Z3895 u76 76)⟩,⟨Z624,(R u34 Z1922 34),Z2994,(R Z3982 u87 87)⟩,⟨(R Z941 u27 27),(R u34 Z2122 34),Z3380,Z4083⟩,⟨Z1191,Z2367,Z3680,Z1191⟩⟩,⟨⟨Z317,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,Z3917⟩,⟨Z695,Z1985,(R u63 (R u59 Z3029 59) 63),Z4009⟩,⟨(R u82 Z1000 82),(R Z2192 u47 47),Z3465,Z4112⟩,⟨Z1288,(R (R Z2460 u47 47) u64 64),Z3756,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z1302 18),(R (R (R Z2486 u108 108) u111 111) u128 128),Z3763⟩,⟨Z333,Z1778,Z2793,(R (R Z3925 u76 76) u96 96)⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2010 u111 111) u119 119),(R u59 Z3073 59),Z4014⟩,⟨Z1021,Z2230,Z3493,(R Z4118 u107 107)⟩⟩,⟨⟨(R u1 Z102 1),Z1407,(R u59 Z2614 59),Z3817⟩,⟨(R u1 Z421 1),(R u98 Z1829 98),(R (R Z2907 u119 119) u128 128),Z3949⟩,⟨Z793,Z2042,(R (R Z3200 u61 61) u64 64),(R Z4033 u87 87)⟩,⟨(R u18 Z1081 18),(R (R Z2323 u111 111) u125 125),Z3560,Z4136⟩⟩,⟨⟨Z194,Z1504,Z2681,Z3860⟩,⟨Z530,Z1893,Z2958,(R (R Z3970 u79 79) u107 107)⟩,⟨(R u18 Z891 18),Z2065,Z3325,(R (R Z4068 u96 96) u107 107)⟩,⟨Z1126,Z2345,Z3620,Z4158⟩⟩,⟨⟨Z275,(R u34 (R u1 Z1663 1) 34),(R (R Z2748 u119 119) u125 125),Z3904⟩,⟨Z633,(R u98 Z1942 98),Z3003,Z3994⟩,⟨(R u18 Z971 18),(R u34 Z2137 34),Z3427,Z4097⟩,⟨Z1224,Z2374,Z3706,Z1224⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u82 Z1323 82),Z2525,Z3774⟩,⟨Z377,(R (R Z1794 u97 97) u107 107),(R Z2800 u114 114),(R Z3930 u76 76)⟩,⟨Z778,Z2016,(R u59 Z3080 59),(R (R Z4019 u87 87) u96 96)⟩,⟨Z1032,Z2236,Z3500,(R Z4122 u107 107)⟩⟩,⟨⟨(R u65 Z125 65),(R Z1418 u27 27),(R (R Z2642 u119 119) u123 123),Z3829⟩,⟨(R u65 Z441 65),Z1852,(R Z2911 u128 128),Z3955⟩,⟨Z818,Z2046,Z3221,(R (R Z4054 u93 93) u107 107)⟩,⟨(R u18 Z1089 18),Z2329,Z3591,Z4140⟩⟩,⟨⟨(R u1 Z207 1),Z1516,Z2692,Z3873⟩,⟨Z588,(R Z1901 u97 97),(R Z2962 u123 123),(R Z3975 u79 79)⟩,⟨(R u82 Z906 82),Z2096,Z3337,(R Z4074 u96 96)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2358,Z3639,Z4162⟩⟩,⟨⟨(R Z295 u66 66),(R u34 Z1714 34),Z2755,Z3909⟩,⟨Z653,Z1955,(R Z3013 u114 114),Z3999⟩,⟨(R u18 Z981 18),(R u98 Z2160 98),Z3451,Z4104⟩,⟨(R (R Z1233 u87 87) u96 96),Z2381,Z3724,(R (R Z1233 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u95 (R u91 Z1368 91) 95),(R u34 (R u18 Z2551 18) 34),Z3800⟩,⟨Z400,(R u34 Z1802 34),Z2859,(R Z3937 u76 76)⟩,⟨Z782,Z2021,Z3112,(R Z4024 u87 87)⟩,⟨Z1043,Z2276,Z3521,Z4127⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1469 u31 31) u61 61),Z2664,Z3847⟩,⟨(R u65 Z449 65),Z1875,Z2922,Z3959⟩,⟨(R u18 (R u1 Z836 1) 18),Z2053,(R (R Z3226 u125 125) u128 128),(R Z4059 u93 93)⟩,⟨(R u82 Z1107 82),Z2333,Z3602,Z4147⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1547 u93 93) u96 96),Z2710,Z3878⟩,⟨Z620,(R u34 Z1910 34),Z2978,(R Z3979 u79 79)⟩,⟨Z917,(R (R Z2114 u97 97) u107 107),Z3353,(R Z4078 u96 96)⟩,⟨Z1187,Z2363,Z3663,Z4166⟩⟩,⟨⟨Z310,(R u98 Z1735 98),Z2778,Z3914⟩,⟨Z680,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3019 59) 63),Z4006⟩,⟨(R u18 Z986 18),(R u59 Z2184 59),Z3462,Z4109⟩,⟨Z1271,(R (R Z2456 u47 47) u64 64),Z3739,Z1271⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u95 (R u91 Z1379 91) 95),Z2594,Z3808⟩,⟨(R u1 Z408 1),(R u34 Z1813 34),(R (R Z2884 u55 55) u64 64),(R Z3943 u87 87)⟩,⟨Z786,Z2031,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4029 u87 87)⟩,⟨(R (R Z1071 u87 87) u93 93),(R (R Z2302 u47 47) u61 61),Z3542,Z4131⟩⟩,⟨⟨(R Z165 u2 2),Z1500,Z2671,Z3854⟩,⟨Z513,Z1882,Z2932,(R (R Z3965 u79 79) u93 93)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2057,Z3318,(R Z4063 u93 93)⟩,⟨(R u82 Z1114 82),Z2341,Z3616,Z4154⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1628 u31 31) u64 64),(R (R Z2726 u55 55) u61 61),(R Z3897 u79 79)⟩,⟨Z628,(R u98 Z1932 98),Z2995,(R Z3985 u93 93)⟩,⟨(R u91 Z952 91),(R u34 Z2125 34),Z3385,Z4085⟩,⟨Z1192,Z2368,Z3682,Z1192⟩⟩,⟨⟨Z318,Z1746,Z2783,(R Z3918 u76 76)⟩,⟨Z721,(R (R Z2005 u111 111) u119 119),(R u63 (R u59 Z3030 59) 63),Z4010⟩,⟨(R u82 Z1007 82),Z2224,Z3467,Z4113⟩,⟨(R u18 Z1290 18),(R Z2461 u64 64),Z3758,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u18 Z1303 18),Z2488,Z3764⟩,⟨(R (R Z347 u79 79) u87 87),Z1779,Z2794,(R Z3926 u76 76)⟩,⟨(R (R Z749 u31 31) u47 47),Z2011,(R u59 Z3074 59),Z4015⟩,⟨Z1023,Z2232,Z3495,(R Z4119 u107 107)⟩⟩,⟨⟨(R u1 Z103 1),Z1411,Z2623,Z3823⟩,⟨(R u1 Z423 1),(R u98 Z1837 98),(R Z2908 u119 119),(R Z3950 u107 107)⟩,⟨Z794,Z2043,(R (R Z3201 u61 61) u64 64),(R (R Z4050 u93 93) u96 96)⟩,⟨(R u18 Z1083 18),(R (R Z2325 u111 111) u125 125),Z3561,Z4137⟩⟩,⟨⟨(R u1 Z195 1),Z1510,Z2682,Z3861⟩,⟨(R Z536 u27 27),Z1894,(R (R Z2959 u123 123) u125 125),(R Z3971 u79 79)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2068,Z3327,(R Z4069 u96 96)⟩,⟨Z1132,Z2351,Z3632,Z4159⟩⟩,⟨⟨Z277,(R u34 (R u1 Z1666 1) 34),(R (R Z2750 u119 119) u125 125),Z3906⟩,⟨Z634,(R u98 Z1943 98),Z3004,(R Z3995 u107 107)⟩,⟨(R u18 Z972 18),(R u98 Z2148 98),Z3439,Z4099⟩,⟨Z1227,Z2375,Z3716,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z1325 82),(R (R Z2537 u97 97) u114 114),Z3793⟩,⟨Z378,(R (R Z1796 u97 97) u107 107),(R Z2802 u114 114),(R Z3931 u76 76)⟩,⟨Z779,Z2017,(R u59 Z3081 59),(R Z4020 u87 87)⟩,⟨Z1037,Z2240,Z3505,(R Z4123 u107 107)⟩⟩,⟨⟨(R u65 Z126 65),(R u91 Z1424 91),(R (R Z2645 u119 119) u123 123),Z3830⟩,⟨(R u65 Z443 65),Z1866,Z2912,Z3956⟩,⟨(R (R (R Z824 u76 76) u79 79) u96 96),Z2047,Z3223,(R Z4055 u93 93)⟩,⟨(R u18 Z1094 18),Z2330,Z3594,Z4141⟩⟩,⟨⟨(R u1 Z211 1),Z1525,(R Z2696 u114 114),Z3874⟩,⟨Z590,(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125),(R Z3976 u79 79)⟩,⟨(R u82 Z907 82),Z2100,Z3339,(R Z4075 u96 96)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2359,Z3641,Z4163⟩⟩,⟨⟨Z300,(R u34 Z1715 34),Z2756,Z3910⟩,⟨(R (R Z665 u79 79) u93 93),Z1958,(R Z3015 u114 114),Z4000⟩,⟨(R u18 Z982 18),(R u59 Z2173 59),Z3452,Z4105⟩,⟨Z1235,Z2435,Z3733,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u91 Z1369 91),(R u34 (R u18 Z2557 18) 34),Z3801⟩,⟨Z402,(R u34 Z1803 34),(R (R Z2880 u55 55) u64 64),(R Z3938 u76 76)⟩,⟨Z783,Z2025,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4025 u87 87)⟩,⟨Z1048,(R (R Z2297 u47 47) u61 61),Z3536,Z4128⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1470 u31 31) u61 61),Z2665,Z3848⟩,⟨(R u65 Z450 65),Z1877,(R u59 Z2926 59),Z3960⟩,⟨(R u18 (R u1 Z838 1) 18),Z2054,(R (R Z3227 u125 125) u128 128),(R Z4060 u93 93)⟩,⟨(R u82 Z1108 82),Z2335,Z3613,Z4149⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z1549 u93 93) u96 96),(R (R Z2721 u55 55) u61 61),Z3879⟩,⟨Z621,(R u34 Z1911 34),Z2989,(R Z3980 u79 79)⟩,⟨Z924,(R (R Z2116 u97 97) u107 107),Z3375,Z4079⟩,⟨Z1189,Z2364,Z3665,Z4167⟩⟩,⟨⟨Z314,(R u98 Z1736 98),Z2779,Z3915⟩,⟨Z681,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3023 59) 63),Z4007⟩,⟨(R u82 Z997 82),(R u59 Z2186 59),Z3463,Z4110⟩,⟨(R u91 Z1277 91),(R (R Z2458 u47 47) u64 64),Z3741,(R u91 Z1277 91)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R u91 Z1391 91) u123 123),(R u59 Z2602 59),Z3809⟩,⟨(R u1 Z411 1),(R u34 Z1814 34),Z2897,(R Z3945 u93 93)⟩,⟨Z787,Z2039,Z3177,(R Z4030 u87 87)⟩,⟨(R (R Z1075 u87 87) u93 93),Z2307,Z3543,Z4132⟩⟩,⟨⟨Z173,Z1501,Z2678,Z3855⟩,⟨Z517,Z1886,Z2946,(R (R Z3966 u79 79) u96 96)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2059,Z3319,(R Z4064 u93 93)⟩,⟨(R u82 Z1115 82),Z2342,Z3617,Z4155⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1629 u31 31) u64 64),Z2732,(R Z3900 u87 87)⟩,⟨Z630,(R u98 Z1936 98),Z2997,(R Z3986 u93 93)⟩,⟨(R u91 Z963 91),(R u34 Z2128 34),Z3395,Z4091⟩,⟨Z1197,Z2369,Z3684,Z1197⟩⟩,⟨⟨Z320,Z1751,Z2787,(R (R Z3919 u76 76) u79 79)⟩,⟨Z722,(R Z2006 u111 111),(R u63 (R u59 Z3035 59) 63),Z4011⟩,⟨(R u82 Z1009 82),Z2227,Z3488,(R Z4114 u107 107)⟩,⟨(R u18 Z1293 18),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3759,(R u18 Z1293 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1305 18),Z2499,Z3767⟩,⟨Z361,Z1782,Z2795,(R Z3928 u76 76)⟩,⟨(R (R Z750 u31 31) u47 47),Z2013,(R u59 Z3075 59),Z4016⟩,⟨Z1025,Z2233,Z3496,(R Z4120 u107 107)⟩⟩,⟨⟨(R u65 Z115 65),Z1412,Z2636,Z3826⟩,⟨(R u1 Z424 1),(R u98 Z1841 98),(R (R Z2909 u119 119) u128 128),Z3951⟩,⟨Z796,Z2044,(R Z3203 u64 64),(R Z4051 u93 93)⟩,⟨(R u18 Z1087 18),(R (R Z2326 u111 111) u125 125),Z3582,Z4138⟩⟩,⟨⟨(R u1 Z205 1),Z1513,Z2690,Z3866⟩,⟨(R (R (R Z560 u76 76) u79 79) u107 107),Z1898,(R (R Z2960 u123 123) u125 125),(R Z3972 u79 79)⟩,⟨(R u82 Z902 82),Z2077,Z3328,(R Z4070 u96 96)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2356,Z3633,Z4160⟩⟩,⟨⟨Z288,(R u34 (R u1 Z1668 1) 34),(R (R Z2752 u119 119) u125 125),(R Z3907 u107 107)⟩,⟨Z643,(R u98 Z1948 98),Z3007,(R Z3996 u107 107)⟩,⟨(R u18 Z973 18),(R u98 Z2151 98),Z3445,Z4101⟩,⟨(R (R Z1229 u87 87) u96 96),Z2377,Z3719,(R (R Z1229 u87 87) u96 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1329 82),(R (R Z2538 u97 97) u114 114),Z3794⟩,⟨Z384,Z1799,(R Z2804 u114 114),(R Z3934 u76 76)⟩,⟨Z780,Z2019,Z3091,(R Z4022 u87 87)⟩,⟨Z1038,Z2241,Z3506,Z4124⟩⟩,⟨⟨(R u65 Z127 65),(R u91 Z1429 91),(R (R Z2646 u119 119) u123 123),Z3831⟩,⟨(R u65 Z446 65),Z1868,(R u59 Z2915 59),Z3957⟩,⟨(R (R (R Z828 u76 76) u79 79) u96 96),Z2051,(R (R Z3224 u125 125) u128 128),(R Z4056 u93 93)⟩,⟨(R u18 Z1095 18),Z2331,Z3595,Z4143⟩⟩,⟨⟨(R u1 Z212 1),Z1545,(R Z2699 u114 114),Z3875⟩,⟨Z591,Z1905,Z2965,(R Z3977 u79 79)⟩,⟨(R u82 Z910 82),Z2109,Z3351,(R Z4076 u96 96)⟩,⟨Z1182,Z2361,Z3649,Z4164⟩⟩,⟨⟨Z308,(R u34 Z1719 34),Z2757,Z3912⟩,⟨(R (R Z670 u79 79) u93 93),Z1962,(R Z3016 u114 114),Z4003⟩,⟨(R u18 Z983 18),(R u59 Z2178 59),Z3456,Z4106⟩,⟨(R Z1259 u27 27),Z2446,Z3735,(R Z1259 u27 27)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u95 (R u91 Z1372 91) 95),(R u34 (R u18 Z2560 18) 34),Z3803⟩,⟨Z403,(R u34 Z1810 34),(R (R Z2881 u55 55) u64 64),(R Z3939 u76 76)⟩,⟨Z784,Z2027,(R (R Z3119 u123 123) u128 128),(R Z4026 u87 87)⟩,⟨Z1059,(R (R Z2299 u47 47) u61 61),Z3538,Z4129⟩⟩,⟨⟨Z146,(R (R Z1471 u31 31) u61 61),Z2666,Z3849⟩,⟨(R u65 Z452 65),Z1880,(R u59 Z2927 59),(R Z3962 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z2055,(R Z3229 u128 128),(R Z4061 u93 93)⟩,⟨(R u82 Z1109 82),Z2337,Z3614,Z4151⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1550 u93 93) u96 96),(R (R Z2722 u55 55) u61 61),Z3881⟩,⟨Z622,(R u34 Z1918 34),Z2992,(R Z3981 u87 87)⟩,⟨Z936,Z2117,Z3378,(R Z4081 u107 107)⟩,⟨Z1190,Z2365,Z3670,Z1190⟩⟩,⟨⟨Z315,(R u98 Z1739 98),Z2781,Z3916⟩,⟨Z694,(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3024 59) 63),Z4008⟩,⟨(R u82 Z998 82),(R u59 Z2190 59),Z3464,Z4111⟩,⟨(R Z1286 u93 93),(R (R Z2459 u47 47) u64 64),Z3745,(R Z1286 u93 93)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1394,(R u59 Z2603 59),Z3813⟩,⟨(R u1 Z417 1),(R u98 Z1826 98),Z2904,(R Z3946 u96 96)⟩,⟨Z789,Z2040,(R (R Z3198 u61 61) u64 64),(R Z4031 u87 87)⟩,⟨Z1076,Z2309,Z3553,Z4133⟩⟩,⟨⟨(R (R Z188 u66 66) u76 76),Z1502,Z2679,Z3856⟩,⟨Z519,Z1887,Z2947,(R Z3967 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2060,Z3321,(R Z4065 u96 96)⟩,⟨(R u82 Z1120 82),Z2343,Z3618,Z4156⟩⟩,⟨⟨Z244,(R (R Z1630 u31 31) u64 64),Z2736,(R Z3902 u93 93)⟩,⟨Z631,(R u98 Z1937 98),Z2998,(R Z3988 u96 96)⟩,⟨(R Z966 u87 87),(R u34 Z2132 34),Z3397,Z4093⟩,⟨Z1200,Z2370,Z3686,Z1200⟩⟩,⟨⟨Z322,Z1764,Z2788,(R (R Z3922 u76 76) u87 87)⟩,⟨Z735,(R (R Z2008 u111 111) u119 119),(R u59 (R Z3042 u27 27) 59),Z4012⟩,⟨(R u82 Z1011 82),Z2228,Z3489,(R Z4115 u107 107)⟩,⟨(R u18 Z1297 18),(R (R (R Z2484 u108 108) u111 111) u128 128),Z3761,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
