import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1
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
private def s2546780 : Store4 := (node (node (node (node (node (node (lf 141838208024582) (lf 128658296356966) (lf 141838208024582) (lf 141838208024582)) (lf 1053937981860438154) (lf 132505178579089) (lf 13724936101522781667380)) (node (lf 113809185431687) (lf 32439284424723) (lf 136904298930391) (lf 3178789)) (node (lf 32437673631771) (lf 102816283967642) (lf 123709622460577) (lf 3457393)) (node (lf 123708011454621) (lf 15638012041) (lf 1071986469458493610) (lf 123155906297886))) (node (node (lf 13355835527) (lf 1360113478899417102) (lf 133605092925651) (lf 1693419988130136120)) (node (lf 1187857) (lf 3825639445) (lf 122060556353690) (lf 3424567)) (node (lf 12550627467) (lf 864793395117523100) (lf 1612345848116068390) (lf 3383707)) (node (lf 10846928735012546469894) (lf 7315497035) (lf 1135039063399415980) (lf 117659958689846))) (node (node (lf 2885902347) (lf 35737416622121) (lf 14832804051) (lf 1702428836518248506)) (node (lf 3422773267) (lf 100617327796375) (lf 14832738461) (lf 3211591)) (node (lf 1288047087694594062) (lf 1745097) (lf 66528037642343) (lf 138548129792016)) (node (lf 1035927981128999046) (lf 1504246261309063238) (lf 1657386792527921232) (lf 136351925076026))) (node (node (lf 1171471) (lf 106114751783057) (lf 122610110881943) (lf 3350935)) (node (lf 47832447049751) (lf 136902151184567) (lf 1826975) (lf 3318163)) (node (lf 53328528793629) (lf 1035945575865450695) (lf 1925227) (lf 86871887822876)) (node (lf 1400875) (lf 53331750412305) (lf 7852679219) (lf 133054732320846)))) (node (node (node (node (lf 9799024774) (lf 138553901154406) (lf 9799024774) (lf 9799024774)) (lf 11879686315) (lf 132506252353681) (lf 139104664576213)) (node (lf 96217938911371) (lf 133602945179827) (lf 1008925627905638600) (lf 3326245)) (node (lf 87421711769739) (lf 16980123835) (lf 1013431976446263456) (lf 3277173)) (node (lf 1008911880453079196) (lf 129206509478091) (lf 68727060930667) (lf 133051511095326))) (node (node (lf 7305658333200028598407) (lf 97318524477583) (lf 14430134419) (lf 136905574121688)) (node (lf 97317584773263) (lf 16443154611) (lf 1810525) (lf 3350935)) (node (lf 10478164982626875817996) (lf 1581121) (lf 128108608643239) (lf 95667175669776)) (node (lf 96218610196615) (lf 14027432139) (lf 16175194347) (lf 131953610063926))) (node (node (lf 10403045515) (lf 62125695688721) (lf 16443449557) (lf 16980549869)) (node (lf 14161207443) (lf 101167352037526) (lf 139103322218701) (lf 3359055)) (node (lf 88521357582479) (lf 56630687948871) (lf 132506789404873) (lf 1490998)) (node (lf 3825606697) (lf 131405666967751) (lf 132507192107217) (lf 123158187999296))) (node (node (lf 43433863553039) (lf 132504104607917) (lf 999917878962176150) (lf 3547567)) (node (lf 100615985488007) (lf 864792845495992488) (lf 1843297) (lf 3490145)) (node (lf 35736342732817) (lf 1646665) (lf 7181459531) (lf 113260167282716)) (node (lf 102816082665643) (lf 62128917192721) (lf 63228563054643) (lf 126458199326806)))) (node (node (node (node (lf 2617368583) (lf 138554169589866) (lf 2617368583) (lf 2617368583)) (lf 11879686285) (lf 8855446076609906966672) (lf 139104664330421)) (node (lf 113810124955783) (lf 133603213631667) (lf 14967087307) (lf 3359023)) (node (lf 10537361547) (lf 16980074669) (lf 133606435250403) (lf 3449251)) (node (lf 1417385) (lf 129206375243915) (lf 132507057873101) (lf 105564793733166))) (node (node (lf 110512261177481) (lf 792729753094504590) (lf 5973385299) (lf 136904768684216)) (node (lf 7674638247921714299016) (lf 2007221) (lf 68725987057693) (lf 3506497)) (node (lf 10805813389) (lf 1441187618644951072) (lf 131407143297191) (lf 113259361976336)) (node (lf 127004935774343) (lf 14832771277) (lf 16040943847) (lf 105565599039546))) (node (node (lf 13624369291) (lf 62126769446953) (lf 48934106488855) (lf 1958111)) (node (lf 7748434236364146507923) (lf 66524279136309) (lf 139103053652125) (lf 3539279)) (node (lf 8191075032088930599054) (lf 118211393167559) (lf 136905372803273) (lf 1753174)) (node (lf 11342766217) (lf 8191291231262545068174) (lf 1085498367919587536) (lf 133053792796736))) (node (node (lf 43432789794823) (lf 132503030800529) (lf 1777753) (lf 3522833)) (node (lf 819742003734659206) (lf 1531963) (lf 1585320401323098144) (lf 3359079)) (node (lf 88521357631633) (lf 5973286921) (lf 130307900334251) (lf 131951865233436)) (node (lf 129205167038635) (lf 123709085573321) (lf 133605898215603) (lf 136353804124246)))) (node (node (node (node (lf 4765048839) (lf 136355683172466) (lf 4765048839) (lf 4765048839)) (lf 15906218125) (lf 47834460741651) (lf 2039929)) (node (lf 7600770206283894702214) (lf 1089971177462849682) (lf 14966939803) (lf 3522863)) (node (lf 102815008776331) (lf 12953428125) (lf 1892455) (lf 3187075)) (node (lf 1368103) (lf 15772246155) (lf 130307900154029) (lf 138550143057966))) (node (node (lf 1812045835) (lf 1071952929991475342) (lf 7852466261) (lf 1024059)) (node (lf 1204243) (lf 1396146674501730326) (lf 15101304989) (lf 3195205)) (node (lf 18144022454295) (lf 106115221553312) (lf 1044962122311188646) (lf 128652524994576)) (node (lf 127005875298439) (lf 14832738445) (lf 16040911023) (lf 126456320278586))) (node (node (lf 86321394720907) (lf 132503030849709) (lf 1540278906820018198) (lf 3195139)) (node (lf 47830836371475) (lf 66524816023593) (lf 15101321423) (lf 3424599)) (node (lf 999886538786652302) (lf 118210990497927) (lf 1117024664621465800) (lf 1966192)) (node (lf 12416524425) (lf 8781650092016033906830) (lf 1085497268139327664) (lf 123159127523406))) (node (node (lf 96216999387275) (lf 8855301943827497287824) (lf 66526426882121) (lf 3440927)) (node (lf 963870386419851398) (lf 12550824107) (lf 123710025179345) (lf 3539303)) (node (lf 123705863954577) (lf 14564335817) (lf 131407411765419) (lf 102265185058846)) (node (lf 129204361715851) (lf 123709085573265) (lf 1099011914909499570) (lf 131956428636256))))) (node (node (node (node (node (lf 1138823) (lf 131956831289446) (lf 1138823) (lf 1138823)) (lf 1053944578930204810) (lf 132506252353737) (lf 139104933028083)) (node (lf 96217938927759) (lf 63225878470707) (lf 136903762043081) (lf 3195173)) (node (lf 32437673615379) (lf 12953542837) (lf 1013431976714764496) (lf 3482023)) (node (lf 123708011454609) (lf 1663051) (lf 1062978719843958954) (lf 126454441230366))) (node (node (lf 11208417415) (lf 1360113478899384334) (lf 16309199059) (lf 1693419987324829752)) (node (lf 82209907429036952849072140) (lf 7852204085) (lf 122060556288154) (lf 3473719)) (node (lf 6862900449933387776138) (lf 1135012671697354924) (lf 1612345298024710182) (lf 1179664)) (node (lf 10847144907794660253702) (lf 6241787981) (lf 1080994218401956012) (lf 123157516910646))) (node (node (lf 5033385995) (lf 62125695688745) (lf 16443416787) (lf 2072701)) (node (lf 10134659219) (lf 828762948696850582) (lf 16980353181) (lf 3162443)) (node (lf 1288047087694561294) (lf 1745101) (lf 66528037642281) (lf 1277980)) (node (lf 1035927981531652230) (lf 1504246261309063182) (lf 1657386792527921200) (lf 138550948364346))) (node (node (lf 17043571204107) (lf 132504104607919) (lf 119311441649815) (lf 3449251)) (node (lf 100615985488019) (lf 136901614297257) (lf 14967038159) (lf 3375457)) (node (lf 35736342749201) (lf 963883583378350214) (lf 7315742819) (lf 100066027552796)) (node (lf 32438747488267) (lf 62127843434513) (lf 64329148424243) (lf 136353267253326)))) (node (node (node (node (lf 1105927) (lf 131957099724906) (lf 1105927) (lf 1105927)) (lf 1417387) (lf 8855446076609906966728) (lf 139104664576181)) (node (lf 113810124955787) (lf 102816485367955) (lf 1117012018962530504) (lf 3211559)) (node (lf 10671595675) (lf 12550840477) (lf 1013430876934635680) (lf 3309941)) (node (lf 1008911880453062800) (lf 113813212455051) (lf 62129722712141) (lf 136350046027806))) (node (node (lf 1188989886728839174) (lf 131403519221927) (lf 133605092909203) (lf 136905574121656)) (node (lf 114909770817679) (lf 1515701) (lf 68725987057749) (lf 3375425)) (node (lf 10805813403) (lf 35737953509409) (lf 131407277777063) (lf 100065222246416)) (node (lf 127005338443943) (lf 14832738507) (lf 16175194343) (lf 133053121708086))) (node (node (lf 11476787339) (lf 35737416605713) (lf 14564368533) (lf 16980549853)) (node (lf 12013756563) (lf 100617260679318) (lf 123709890863261) (lf 3440975)) (node (lf 122606352326807) (lf 47834057990151) (lf 132506789404841) (lf 1523770)) (node (lf 7046832169) (lf 122609439662223) (lf 132507057856721) (lf 126456722931776))) (node (node (lf 25840603750411) (lf 132503030833297) (lf 972895731106496662) (lf 3211529)) (node (lf 118208171532423) (lf 1116998273120780468) (lf 53332555800657) (lf 3514795)) (node (lf 53328528777233) (lf 5973352521) (lf 131407546245347) (lf 117658213859356)) (node (lf 96218878664843) (lf 123709085573325) (lf 134706483716307) (lf 128657222615126)))) (node (node (node (node (lf 4764852231) (lf 133057014022256) (lf 4764852231) (lf 4764852231)) (lf 15906250925) (lf 8855446076609906933904) (lf 1117027414004367540)) (node (lf 113811198697607) (lf 133602945163411) (lf 14832787659) (lf 3440943)) (node (lf 12550643867) (lf 16980074653) (lf 15705358563) (lf 3473785)) (node (lf 1482921) (lf 15772278987) (lf 132507057873069) (lf 117659421818926))) (node (node (lf 109960827576454) (lf 1071953480082866342) (lf 6241820755) (lf 1121530463204868280)) (node (lf 7674638256168252850316) (lf 1499191) (lf 15101305045) (lf 3522881)) (node (lf 14832378013) (lf 12953526449) (lf 1071984270166999238) (lf 117657408552976)) (node (lf 100617059360903) (lf 15906513101) (lf 16040943823) (lf 113262180548666))) (node (node (lf 13624500363) (lf 62126769446929) (lf 1540279456911474758) (lf 1949918)) (node (lf 116560313360530) (lf 66524816023607) (lf 9298167940976408625308) (lf 3162451)) (node (lf 999887088878043286) (lf 127007486189767) (lf 136905372803241) (lf 1835104)) (node (lf 15637749927) (lf 8781587041621250719886) (lf 1085498367919587504) (lf 136352327729216))) (node (node (lf 43433863536647) (lf 8855301943827497320616) (lf 53332287348821) (lf 3391773)) (node (lf 963857191810515078) (lf 3959840811) (lf 1585320401323032608) (lf 3424615)) (node (lf 106113677910173) (lf 14027399367) (lf 130307900137643) (lf 136349911810076)) (node (lf 129204227498123) (lf 132505178595529) (lf 134156727894226) (lf 138552827412566)))) (node (node (node (node (lf 10134560903) (lf 138554706460786) (lf 10134560903) (lf 10134560903)) (lf 1433647) (lf 63227757748243) (lf 66527500640313)) (node (lf 7600842263877932630150) (lf 1089973376486105234) (lf 14161633435) (lf 3277107)) (node (lf 10671579275) (lf 16980123821) (lf 57731273252903) (lf 3219847)) (node (lf 30239724216359) (lf 1053955576194228362) (lf 139104396091597) (lf 102266795671606))) (node (node (lf 1812062219) (lf 1450033) (lf 5973385237) (lf 942187)) (node (lf 1812127763) (lf 1396146124410372118) (lf 16980353237) (lf 3293509)) (node (lf 18144022454287) (lf 696397) (lf 1071984270166769830) (lf 131951059927056)) (node (lf 819750800968704134) (lf 15906480269) (lf 16040714415) (lf 128655343566906))) (node (node (lf 95117487743115) (lf 106114751783081) (lf 122610110882003) (lf 3285391)) (node (lf 47832446984211) (lf 106115288719541) (lf 15101321375) (lf 3473751)) (node (lf 1318945) (lf 127008023109831) (lf 1080992019110232232) (lf 1982578)) (node (lf 15637881001) (lf 1712209) (lf 1990771) (lf 126457662455886))) (node (node (lf 113809185431691) (lf 8855301943827363070096) (lf 123709622509781) (lf 3473695)) (node (lf 1269787) (lf 12550824091) (lf 123710025179297) (lf 3211625)) (node (lf 123708011454623) (lf 15638077641) (lf 129207851638955) (lf 105563719991326)) (node (lf 129205167022219) (lf 132505178595473) (lf 133605831098546) (lf 133055940280416))))) (node (node (node (node (node (lf 1204359) (lf 133056342933606) (lf 1204359) (lf 1204359)) (lf 3288702989) (lf 123709085524113) (lf 136905641320661)) (node (lf 113810124972175) (lf 11289920815357093109778) (lf 136904298930389) (lf 3260709)) (node (lf 32437673615371) (lf 12953542829) (lf 1013431976714764448) (lf 3506545)) (node (lf 864779649745649808) (lf 1486246156249423882) (lf 1071985919098699946) (lf 128653464518686))) (node (node (lf 13355901063) (lf 1360112928808026126) (lf 14295916691) (lf 136905641238745)) (node (lf 82209907429036952849072136) (lf 12416622771) (lf 120960373571738) (lf 3506487)) (node (lf 51129237069837) (lf 1135009372759752860) (lf 131407277777123) (lf 85771570872336)) (node (lf 10847144912192706764806) (lf 5436448781) (lf 1135037413930401964) (lf 126456051843126))) (node (node (lf 9597722763) (lf 35737416622097) (lf 14295916693) (lf 8389566557)) (node (lf 10403111059) (lf 101167352135846) (lf 139103322218709) (lf 3195211)) (node (lf 1288046537603203086) (lf 14228750536) (lf 13282160193960348811304) (lf 1294366)) (node (lf 3288670247) (lf 1504246261309030414) (lf 1657386792527724592) (lf 113262583201856))) (node (node (lf 25840603766799) (lf 132503030849681) (lf 118211661586583) (lf 3482023)) (node (lf 118208171532435) (lf 136902151184565) (lf 14967038111) (lf 3440993)) (node (lf 53328528793617) (lf 1035941177416278150) (lf 7315742795) (lf 102265050841116)) (node (lf 58827831894059) (lf 62128917192781) (lf 7718330451) (lf 138552290541646)))) (node (node (node (node (lf 2617319431) (lf 133056611369066) (lf 2617319431) (lf 2617319431)) (lf 15906218155) (lf 8265082710607389065360) (lf 139104933028053)) (node (lf 113811198697611) (lf 133603213615283) (lf 1117015867454554312) (lf 3309863)) (node (lf 10537361555) (lf 16980074677) (lf 1859683) (lf 3375481)) (node (lf 434217) (lf 15772262603) (lf 62129722712109) (lf 138549069316126))) (node (node (lf 92918464454791) (lf 96218744414351) (lf 16309182611) (lf 136905573990584)) (node (lf 6493974569610265067656) (lf 16443187381) (lf 53332555767837) (lf 3440961)) (node (lf 10537361549) (lf 175926222979104) (lf 131407143526599) (lf 102264245534736)) (node (lf 100616656707719) (lf 15906480331) (lf 16175194319) (lf 136351656640566))) (node (node (lf 13624270987) (lf 62126769446957) (lf 16443482325) (lf 16980484317)) (node (lf 14161240211) (lf 1515577) (lf 139103322218653) (lf 3457359)) (node (lf 122606352326799) (lf 12027736546106405347334) (lf 136904835915977) (lf 1572928)) (node (lf 11879653543) (lf 131405532684431) (lf 132507057660081) (lf 128655746220096))) (node (node (lf 43432789794827) (lf 106114751733905) (lf 999917878962077846) (lf 3326221)) (node (lf 118209782210711) (lf 1116998273120780456) (lf 53332555800609) (lf 3539297)) (node (lf 53330676293661) (lf 7047094345) (lf 131407546245323) (lf 123155772080156)) (node (lf 129204361732267) (lf 132505178595533) (lf 134706483716275) (lf 131955757547606)))) (node (node (node (node (lf 2617434119) (lf 136355548954736) (lf 2617434119) (lf 2617434119)) (lf 1417357) (lf 8855446076609772716176) (lf 1135041812513849524)) (node (lf 113811198828687) (lf 133603213598867) (lf 14832787611) (lf 3457327)) (node (lf 102815008776339) (lf 12953493661) (lf 16242229475) (lf 3506553)) (node (lf 1482925) (lf 13893197963) (lf 139104127639757) (lf 123156980039726))) (node (node (lf 109962438189190) (lf 1071953480082866318) (lf 7852433491) (lf 1024115)) (node (lf 7674638256168252850312) (lf 1396146674501828646) (lf 15101305037) (lf 3547567)) (node (lf 8117288054694580748428) (lf 12953526433) (lf 1071984270166999206) (lf 123154966773776)) (node (lf 127005875364007) (lf 14027432077) (lf 16040943791) (lf 117660227125306))) (node (node (lf 7453250302387237781643) (lf 106114751783085) (lf 1540279456911474710) (lf 3162371)) (node (lf 116560313417877) (lf 66524279136297) (lf 1843423) (lf 3342675)) (node (lf 999887088878043278) (lf 113812943986823) (lf 132506789159081) (lf 1884262)) (node (lf 12416589993) (lf 8781650092566125297806) (lf 1085498367919390896) (lf 138551351017536))) (node (node (lf 43433863667727) (lf 8855234388183685070992) (lf 66526426882133) (lf 3359007)) (node (lf 963870386419851410) (lf 3959840795) (lf 1585320401054597152) (lf 3457383)) (node (lf 123705863954589) (lf 14564270279) (lf 131407411962059) (lf 138548935098396)) (node (lf 102816082649227) (lf 114912858284177) (lf 134156727894194) (lf 126458870415456)))) (node (node (node (node (lf 10134610055) (lf 138555109113976) (lf 10134610055) (lf 10134610055)) (lf 26941189316623) (lf 1522279351851835410) (lf 1693419988130267224)) (node (lf 7600842271574581174410) (lf 3825639475) (lf 122060556353738) (lf 3309875)) (node (lf 12550660251) (lf 16980123805) (lf 1612345848116297798) (lf 3342715)) (node (lf 56628540203047) (lf 1679437) (lf 139104396091565) (lf 105565330604086))) (node (node (lf 2885804043) (lf 35737416622125) (lf 7852499029) (lf 942139)) (node (lf 3422740499) (lf 101717107957911) (lf 14832803997) (lf 3342661)) (node (lf 17044242358287) (lf 178126521466952) (lf 1071983720075411622) (lf 133050571571216)) (node (lf 1035927981531660455) (lf 8707854109071898132620) (lf 8855513644349823500462) (lf 131953878499386))) (node (node (lf 918828892453707914) (lf 97318524493969) (lf 119311441748167) (lf 3293443)) (node (lf 30238650327047) (lf 136901614297269) (lf 1827031) (lf 3490135)) (node (lf 18144022470673) (lf 118211393151111) (lf 1117020816129196200) (lf 2031736)) (node (lf 15637749897) (lf 62127843434573) (lf 7852679267) (lf 128656685744206))) (node (node (lf 87420906365063) (lf 1466419) (lf 136903762043093) (lf 3490079)) (node (lf 17044376608787) (lf 12550758555) (lf 123709890961617) (lf 3375473)) (node (lf 106113677893777) (lf 15638143177) (lf 1071986469458690250) (lf 113260301500446)) (node (lf 837765199746654346) (lf 132506252353741) (lf 2007157) (lf 136354475212896))))) (node (node (node (node (node (lf 1204363) (lf 136354877866086) (lf 1204363) (lf 1204363)) (lf 7315267629) (lf 132505178546321) (lf 136905641320629)) (node (lf 113811198713999) (lf 102816619602099) (lf 136904298930377) (lf 3309861)) (node (lf 87421711769747) (lf 12953542813) (lf 1013431976714698912) (lf 3539313)) (node (lf 1008894837821505680) (lf 13893214411) (lf 1941613) (lf 131951999451166))) (node (node (lf 13356032135) (lf 131403519221931) (lf 16309215443) (lf 136904835801273)) (node (lf 88520417992841) (lf 1482931) (lf 122059885199514) (lf 3522871)) (node (lf 10478164982626875818004) (lf 1135012671294636188) (lf 128108608643271) (lf 86871082516496)) (node (lf 100617059377319) (lf 7315628109) (lf 1135039063399170220) (lf 128655075131446))) (node (node (lf 10403029131) (lf 62126769446959) (lf 14832836821) (lf 8389501021)) (node (lf 12013723795) (lf 101167352135830) (lf 123709890928797) (lf 3342667)) (node (lf 88521357615255) (lf 1630279) (lf 136905372803303) (lf 1425454)) (node (lf 2751782921) (lf 1504245711217672206) (lf 1657386792259289136) (lf 117660629778496))) (node (node (lf 43432789811215) (lf 106114751766673) (lf 999917878962176198) (lf 3514795)) (node (lf 118209782145171) (lf 136902151184553) (lf 14966972575) (lf 3473761)) (node (lf 53330676293663) (lf 1035945575462789254) (lf 7315742763) (lf 105563585773596)) (node (lf 58827026554891) (lf 62128917192777) (lf 7718330419) (lf 123159664394326)))) (node (node (node (node (lf 1543626759) (lf 136355146301546) (lf 1543626759) (lf 1543626759)) (lf 1450157) (lf 8855378520966094717072) (lf 139104933028021)) (node (lf 96217938911367) (lf 102816619585683) (lf 14967087315) (lf 3326247)) (node (lf 102814874558603) (lf 12550774941) (lf 194621209395299) (lf 3424633)) (node (lf 160532187676712) (lf 13758980235) (lf 139104396091627) (lf 100067235512366))) (node (node (lf 110510650499207) (lf 131403384971431) (lf 1089988771796639890) (lf 1121530463204868280)) (node (lf 7674566190327676371080) (lf 1482901) (lf 68725987057741) (lf 3473729)) (node (lf 10805813397) (lf 175926222913568) (lf 131407143526567) (lf 105562780467216)) (node (lf 127005875314855) (lf 13758980237) (lf 16175194287) (lf 138550679928886))) (node (node (lf 11476885643) (lf 35737416572945) (lf 1761367) (lf 139104597410012)) (node (lf 14161436819) (lf 35737953558581) (lf 139103053717661) (lf 3490127)) (node (lf 87421577519247) (lf 12027736550504451858438) (lf 136904835915945) (lf 1687630)) (node (lf 12416524455) (lf 8781650092566125297862) (lf 132506789224625) (lf 131954281152576))) (node (node (lf 25840603750407) (lf 132504104607913) (lf 999917328870719638) (lf 3490065)) (node (lf 118209782145159) (lf 1116998273120764072) (lf 1585320401323098192) (lf 3342691)) (node (lf 53330676293649) (lf 7047159881) (lf 130307900334283) (lf 128653330300956)) (node (lf 102815948431499) (lf 114912858316945) (lf 134706483585203) (lf 133055269191766)))) (node (node (node (node (lf 4764917767) (lf 138554572243056) (lf 4764917767) (lf 4764917767)) (lf 1941677) (lf 1728595) (lf 1135043461982617780)) (node (lf 6420178585566483398790) (lf 837769598330101906) (lf 14967005387) (lf 3506479)) (node (lf 10671579283) (lf 16980123829) (lf 16242262243) (lf 3539321)) (node (lf 12081004712) (lf 129206509461643) (lf 139104127639725) (lf 131953073193006))) (node (node (lf 1138699) (lf 1071953480082833550) (lf 6241853525) (lf 1024107)) (node (lf 7674638256168252833928) (lf 1396146674501828630) (lf 16980386013) (lf 3178821)) (node (lf 1302559) (lf 12953460897) (lf 8781695141208057757862) (lf 126453501706256)) (node (lf 127005338427527) (lf 15906611405) (lf 16040911055) (lf 123157785346106))) (node (node (lf 9887797121271134789642) (lf 97318524526737) (lf 1540279456911376406) (lf 3187075)) (node (lf 1237015) (lf 66524816023605) (lf 15101321431) (lf 3359063)) (node (lf 999887088878010510) (lf 127008023060679) (lf 136904835670185) (lf 1917034)) (node (lf 15637815465) (lf 8781650092566125265038) (lf 1085498367650955440) (lf 117661569302606))) (node (node (lf 87420906365067) (lf 8855301943827497320592) (lf 66526963769431) (lf 3408159)) (node (lf 963870385950048390) (lf 3959775259) (lf 123710025212121) (lf 3506535)) (node (lf 106113677910161) (lf 15638012103) (lf 131407411962027) (lf 100066161770526)) (node (lf 129205167055019) (lf 132506252353743) (lf 134156727763122) (lf 128657893703776)))) (node (node (node (lf 11208351879) (lf 1360113478899417126) (lf 14430150867) (lf 1693419988130267192)) (node (lf 7600842271574581174406) (lf 7852171315) (lf 999920077649821850) (lf 3359031)) (node (lf 12550627475) (lf 16979959965) (lf 1612345848116297766) (lf 3416479)) (node (lf 56628540137479) (lf 5436448843) (lf 132507057627309) (lf 113261912113206))) (node (node (lf 5033287691) (lf 62125695688749) (lf 14564368595) (lf 876603)) (node (lf 5570224147) (lf 101717107859607) (lf 16980353229) (lf 3162439)) (node (lf 1288047087694594070) (lf 1679561) (lf 1908841) (lf 136349106503696)) (node (lf 1035923583082487942) (lf 1695823) (lf 1974385) (lf 133053390143546))) (node (node (lf 918828892453732493) (lf 132503030849705) (lf 119311441748119) (lf 3326211)) (node (lf 47830836371463) (lf 106115288719529) (lf 1827023) (lf 3539287)) (node (lf 35736342749213) (lf 127008023044231) (lf 1117024664621220008) (lf 2064508)) (node (lf 8560118009301034123400) (lf 62128917192783) (lf 7852679251) (lf 131955220676686))) (node (node (lf 96216999387271) (lf 32439284441139) (lf 123709622509769) (lf 3522847)) (node (lf 17044376608779) (lf 102816351084699) (lf 123709890961569) (lf 3441009)) (node (lf 123705863938193) (lf 14564270217) (lf 1071986469458690218) (lf 117658348077086)) (node (lf 1053944579064430763) (lf 123709085556881) (lf 68727597867123) (lf 138553498501216))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1e5639a82490f29 0x1e4612482530f21 0x1e4439482470e5d 0x1e461ef83c08e53) (w 0xf5240fc3790689 0x171a410c3d906e6 0x19411048238e52 0x209e39086f0904b)) (q (w 0x1aac33ac7210ce9 0x1a4a415c13f1053 0x15043fe482d8e22 0x1c84355482f8fea) (w 0x20ce1f783d49063 0x1bd430f86650e25 0x1ace33486b28e27 0x19f419886670d61))) (q (q (w 0x20de388870e906b 0xde424648398d5a 0x20f628885329077 0x1b9241fc7210d21) (w 0x13d4420c70f0e22 0x150430e48438c42 0x211e33a86e2908b 0x1c8438648498286)) (q (w 0x198c38786209097 0x2136413870c8e1f 0x213e2a088450a3a 0xb1a428c6650de9) (w 0x1a42429c2cb039e 0x212c34f46919062 0x212e1c9849c9063 0x207a389c7130a3d)))) (q (q (q (w 0x215e1eb88558752 0xd1242cc7210df9 0x13d21f7c3ef07ea 0x19a433f485b8dc6) (w 0x19be375866e90bb 0x7dc11c485f8e0a 0x218e0ce821e90c3 0x19ea432c2470661)) (q (w 0x702433c6950e06 0x21a611a8239039a 0x208a42bc85707b1 0x58c39a48238a82) (w 0x186c2e3486b82ce 0x1b8c37e833109ea 0xa54004486d8d56 0x21c60bc815690df))) (q (q (w 0xad2439c0ed02b1 0xab430b487585a6 0xdcc1bc846c90ef 0x1bc642c86f090f3) (w 0xa5a43dc8670281 0x1a140c7487d854a 0x12dc3ea487f8cb6 0x163c2e848818f92)) (q (w 0x1da41c9876e9107 0x141c21f8854910b 0x135425184a10a0a 0x222630185f6910f) (w 0xcbc445c8290285 0x223e0fa8008911b 0x22448c09502a9 0x1ba23ccc7990112))))) (q (q (q (q (w 0x225635888938dd6 0xce2381c7030d99 0x100c284489784de 0x1b3e37586ce9133) (w 0xc5c0cb489b8d2e 0xce4107826f113b 0x228633186a0913f 0x1af2451c84709e5)) (q (w 0xfc41a248a58cc2 0x142426484c5114f 0xd6c1e748a98a0a 0x229e25a88a69157) (w 0x22b626484c50689 0x22be25f83870945 0x22458c42708cd 0x12dc44348b3885a))) (q (q (w 0x1a563328694916b 0x2245bc6af0446 0xfac1a248b98116 0x22f608d80089177) (w 0xae234fc7210d3d 0x20e431048319062 0x230634f86aa917f 0xae4461c6670d49)) (q (w 0x215424e48c58cfa 0x231e26a84b70a0e 0x19e4464c7110db1 0x1b5a466c4571197) (w 0x228433c46d78e42 0x171c3348706919f 0x19f446182ba91a3 0x19a6334869891a7)))) (q (q (q (w 0xf1422b88c90d95 0x235e0da82ca91ab 0x1eb246cc4bf0689 0x236e3d187a108ee) (w 0x19f246ec6d70dc5 0x74c0cb46678cce 0x1f2416987fc8cfb 0x9540cb48df8f46)) (q (w 0xa1432d869a91c3 0x1adc19e465b8d0a 0x63c33086888d0b 0xcf415086bd0cc3) (w 0x1a261ca84a28543 0x18b234dc08902a9 0x96c47046b78c06 0x18c4303867c91c3))) (q (q (w 0x1a0c0c7467d8c5a 0x88c41f86e28d07 0x239644a832e91c7 0x11a2473c11d02b1) (w 0x45400448e98852 0x7dc11948eb8232 0x23be044815891db 0x7dc2c048f18232)) (q (w 0x254273815891e7 0x23de2dd865291eb 0x1d6a47cc0cb0011 0x180c2fa48fb8522) (w 0x23fe147800891fb 0xcba480c5110afd 0x13643294903916e 0x241e08b8152920b)))))) (q (q (q (q (q (w 0x1b22484c1170011 0x242e37187218e42 0xff4281490d878a 0x18342a888ad068a) (w 0x1482487c62d0c62 0x180c31449118de6 0x2456381867a9227 0x198c4884917878a)) (q (w 0x24662cd85d49223 0x246e0d5854b0a75 0x1a8248ec31b032d 0xb6c48e46a1905a) (w 0x227e44f882d85be 0xf5c1e7804d012d 0x248615382c4923f 0x23563bf88d50ef9))) (q (q (w 0x24860da892111c1 0x14ea491c3950939 0x8e2492c1b50b72 0x15042904927836a) (w 0x24ae41a81429253 0x1b3422b83c50fad 0x19ec33186650db2 0x198e46a81430cf2)) (q (w 0x50a366c1f50469 0x157236cc22310ce 0x23562ea85d306f6 0x24b60d3825b046d) (w 0x24be1bc837d0bad 0x1602498c6650e01 0x169a499c20b042e 0x64c17549358766)))) (q (q (q (w 0x91419842eb85da 0x174c1d985a485db 0xeac1cd49378bae 0x6f249cc4a1094e) (w 0x24400441bd839e 0x24f61ae83d89277 0xc9249fc0911171 0x39400449418556)) (q (w 0x65a4a2c0eb1287 0x7540cb49478412 0x252611b823903d2 0x802350c6a10449) (w 0x2536180894b8416 0x434087190ca9 0x2543a3494f831e 0x884348832e92a3))) (q (q (w 0x195c32a800092a7 0x195e1b983668cab 0x255607480e30011 0xf524abc02507ad) (w 0x80a32bc3d90cae 0x82611c82370412 0x12824acc2d30eb9 0xa9c14c495b823a)) (q (w 0x257e1f9834492bb 0x148a4b0c0c50011 0x19943514963833a 0x259e1c983d892cb) (w 0x25a6025804d0b09 0x1b224b5c58f0afd 0x199435746c990b2 0x216618681968ccb))))) (q (q (q (q (w 0x193a332c6650e01 0xb4c3bd47018b1e 0x25be0e681be92db 0x23624b8c08f0011) (w 0x25ce24e88d98976 0x25d608f8429094d 0x9400449778012 0x25ee064815292f3)) (q (w 0xada4bec4490c25 0x65a4bfc32d1182 0x260e18689818622 0x26163c080650e69) (w 0x193a4c3c11f0941 0x83c11a49898562 0x73411a498b8416 0x1bd64b286f4931b))) (q (q (w 0x259632782b10c25 0x10ba4c7c2a7052d 0xfcc1eb49918886 0x17362e685a29327) (w 0x17424cac25d046d 0x47418049978a92 0x266e0ce82b49333 0x1b0a369c7190da5)) (q (w 0x5ec0a946c38e32 0x17fe2ff87e4933b 0x1424453c4b3114d 0x26861fb8502933f) (w 0x91c3cb82450e75 0x185c2fa47978436 0x11a41ba83649347 0x33400449a588de)))) (q (q (q (w 0x11fc1a8846c934f 0x26ae21384a69353 0xc9a2c4c5890b89 0x1c4437949ad8322) (w 0x1c4614d82c68de7 0x26be2db835b07b1 0xd12455c5b71155 0x20c430f49b1896a)) (q (w 0x26ce22383449063 0x21e61d8887908d2 0x15724dac5170a65 0x15762e885d503ae) (w 0x26de224837f0689 0x26e623d847f0689 0x11ba4ddc20f0641 0x121c1a249bd86ba))) (q (q (w 0x27060c882ee937f 0x18a431882ad0c29 0x271625989b09387 0x9de13c819104ed) (w 0x18a431681db0ab5 0x271e0eb863084f3 0x168a4e4c1f90471 0x273632789cb842e)) (q (w 0xf3a45dc3f11175 0x1a624e7c5ad07ee 0x73c0df469991a2 0xb2c4e8c2c711a3) (w 0xf261e4846693a7 0x144a4eac2ab0671 0x253a4ebc5b90b6a 0x185a13fc27f0502))))))) (q (q (q (q (q (q (w 0x2766325894f8562 0xd124edc9d70be9 0x1dc0aa49dd8806 0x278628685f493bf) (w 0x14124f1c2910595 0x122c4f2c5090762 0xd124f3c33f0686 0x215428249e9880a)) (q (w 0xa4418049eb8a0e 0x16a42d5851293db 0x141c1bc850493df 0x27ce224864e93e3) (w 0x17261fe85c9068a 0x18a24fac19d0ea9 0x5e40aa49f78aae 0xac419349f980ee))) (q (q (w 0xc41a249fb8c96 0x27fe06480f693fb 0x13c2500c37506c5 0xfa427a4a0391ca) (w 0x1c163758704940b 0x11a2503c1cf032d 0xe342514a09884e 0x11342f94a0b897e)) (q (w 0x283e21184a1141b 0x124508c01f0011 0x16cc1c983ce9427 0x18a40ed862c942b) (w 0x11bc1ba8468942f 0x286e46083309433 0x1e3e3c780650e55 0xa7c2f0865b031d)))) (q (q (q (w 0x18f421388128bc3 0x24062d889008cb7 0x4fc50ec8cb08a9 0x39c0778008943f) (w 0x288e22486169443 0x1282512c84709e1 0x48a513c4a70756 0x17ea514c0cb05f6)) (q (w 0xffc2834a2b8522 0xdcc29d4a2d8306 0x1441cd4a2f86f6 0x50a518c4a1093a) (w 0x65a519c2b7119e 0x17bc3094a35842e 0x22fc1964a378552 0x14140bf840e917f))) (q (q (w 0x28e61a183410a06 0x474253857b0601 0x28f613785d29477 0x13d24e7c4d9139d) (w 0x290622b8a3f91ba 0x26fa4f5c65113d5 0xff44ee49bf890a 0x290e029839a93bb)) (q (w 0x13d2522c1eb032d 0x29260a08a47908e 0x292e391815d0e85 0x2936271835b08dd) (w 0x16ec4c6c98d0471 0x14402483d4949f 0x294e2ca857c94a3 0x17d2374c7050dd1))))) (q (q (q (q (w 0x42c0aa47058522 0x13d448583c094ab 0x230e46186dc94af 0x65a52cc8cf056d) (w 0x291c09f4a5b85ce 0x29761ef85c0948f 0x384466c8cd027d 0x29860fd89ec94bf)) (q (w 0x22fa531c20d03f9 0x1af419e4a65859a 0x299e16f81968d7b 0x1612534c5cb0c51) (w 0x1b72535c5a7041a 0x1acc19646dd8dd6 0x552536c6ed0dd7 0x1ad43534a6f82b6))) (q (q (w 0x119c01284688d4f 0xf5401083ce94e3 0xd7400e83d894e7 0x1ba4277435d937a) (w 0xb405849bd8b82 0x29c41b2846694eb 0xf3c539836694ef 0x29ee1ef85c494f3)) (q (w 0x6fa53ec4810a05 0x29fe16282c70046 0x1802540c48b0a05 0x38409f42a38546) (w 0x2a1622182789507 0xb22543c5410a39 0x232422a4a8983aa 0xb7c1624a8b8dca)))) (q (q (q (w 0x2a3e06482c6951b 0x153c29a81cf0c61 0x2a4e0d785349523 0x2a5630382890be9) (w 0x14cc29a802706c5 0x2a6617c8296952f 0x193a54dc5470c51 0x12d424e4a9d8c06)) (q (w 0x74c2ad4a9f871a 0x181c14485f69543 0x2a9601f83849547 0x2a9e22b88dd09dd) (w 0x185a35dc6bb0679 0x2aa62f985fb0552 0x1a3e19e88a50d1d 0x1872452c17b13c9))) (q (q (w 0x120453b49e59082 0x2ab62a981969557 0x1ad406b867f0285 0xf0c48584f28cff) (w 0x2ac6223849c955f 0xada559c121094d 0x16a42ae4ab581c2 0x2ae625d864e956f)) (q (w 0xcb255dca6d09e1 0x2afe3118abd9072 0x1824262c4c50c9d 0x2b0e13481969583) (w 0x2b16138826b032d 0x2b1e28384470a11 0x54a564c4b31095 0x22b43274acb818e)))))) (q (q (q (q (q (w 0x2a061d48a80959b 0x2682567c3490f21 0x31c00449a189b2 0x2b4e1ad846695a3) (w 0xb1256ac3470789 0x50256bc2c70046 0x18b248bc067122e 0x137c4574ad985c2)) (q (w 0x26ae26e89aa915f 0x2762455c4e31155 0x136c45249d9889a 0x29f626b8a7c914b) (w 0x26a2491c4df1245 0x136c4fc49a989ae 0x272604489c893f3 0x22a2425c4df1095))) (q (q (w 0x13940ac48a989b2 0x2486199892095b7 0x172251cc4c71471 0x197400045c989fa) (w 0x197e32f80008cbb 0x63a000c6590001 0x1a1c0c746598d02 0xcf635c833c831f)) (q (w 0x19ca320c71d0c81 0x1ad433846738e3e 0x1a0638c86be8ce3 0x2343c71b0d89) (w 0x1c6c34140018e36 0xcf638d833c8d07 0x1aea32ec6e10cb9 0x1aa433646b58dc2)))) (q (q (q (w 0x197e354865e8cdb 0x1732354c443146d 0x16d44e445cd8766 0x100e20185c88d73) (w 0x274a2e4c01d01ed 0x253235dc0050192 0x171235fc007019a 0x1a72362c32f0cca)) (q (w 0xe1c53c469d8cba 0x1c662cd855c8dc3 0x17ea38dc4411419 0x50238ec5f50886) (w 0x16ac329471f922a 0x175c10985a49393 0x272c2624a0d8ba2 0x272e08c8008898b))) (q (q (w 0x34a51bc1b90011 0x54c09a80c3055e 0x34e32f86ee8187 0xffc56ec17f0a0d) (w 0x12c1004adf8996 0x2b8e11d832e95c3 0x20e619888390c45 0x17542e8823b0a7e)) (q (w 0x1c7e38f83c295cb 0xb1a4f0c27d13c1 0x22573c29301c6 0x7341624ae981d2) (w 0x252e4a589ec95d7 0x2bb62e086c90781 0x169a577c5870af9 0x29ac2be4af1841a))))) (q (q (q (q (w 0x2bd606b846c95e7 0x151257bc6eb0dbd 0x55a2a2c6830df6 0x29c44b0468380fa) (w 0x29cc00446fb88d2 0x9d257cc49b14a2 0x194a13ac339041e 0x2bf626c8afb8b66)) (q (w 0x273257fc2ab032d 0x18343274b018c1a 0x105c1c1849c9607 0x2bce1c98af2960b) (w 0x2c1e19886650b8d 0x11ba35dc0cf0d75 0x5b45014b098042 0x2c3646e84529617))) (q (q (w 0xd12009c013069d 0x27ca1a7c4cf09a2 0x13464b284cf888e 0x17424f9c5490a65) (w 0x174a587c37706e6 0xf02588c5d506f6 0x20f2009c3c30026 0x14442be483d8b62)) (q (w 0xa8e15186229627 0x2c5630484210be5 0x17d2151c2a30c39 0x3c32f461d8c16) (w 0x2c5e1e283c1007e 0x114c22b80bf0839 0x107458b86d49633 0x2fe2298457017e)))) (q (q (q (w 0x65a58dc3ad0735 0x3240044b1d8512 0x2c860868008963f 0x2c8e2c8838d0af9) (w 0x2a961e28aa50781 0x1232441c5a91105 0x11bc2248b2586ea 0x128a593c0e70bee)) (q (w 0x2cae0908b298732 0x2cb629e83770a69 0x2cbe18083110401 0x13c2598c64b0bed) (w 0x25741804a8b9516 0x2cd658784669667 0x220a59bc8a3027d 0x2cd459cc37906fa))) (q (q (w 0x10ba59ac5a90b1e 0x2a7c59dc4a3019a 0x13541a184b5071a 0x2cfe06582c6967b) (w 0x114a5a0c9dd0a0d 0x33c35f4b438692 0x15f40f885a68d7f 0x11ec2824b458b0a)) (q (w 0x225a0c4d71682 0xe6c2514b4786b2 0x10bc00380cd1693 0xaac5034b4b9462) (w 0x2d3614882c4940f 0x225a7ca430601 0x12f41a24b5181d6 0xedc57844bd8982)))))))) (q (q (q (q (q (q (q (w 0x1a12260c57d0b0a 0x11b2361caa50d86 0x166c327435986b2 0xb24152829a95e3) (w 0x3a40dc8b538596 0x2d5e2d8865296ab 0x564236806115a9 0x106c06c845895ab)) (q (w 0x2d662a883448837 0x2d6e241847d0689 0x13ba5aec04f03f9 0x2a5a239c4ab08e6) (w 0x194a255c53306ea 0xec440f4a978b52 0x16442e8481f888e 0x2d8630a862c96bf))) (q (q (w 0x128259dcb3b0939 0xb743154b63821a 0xe345294b658c1e 0x2d9e08f800894a7) (w 0x282c2ca82fd0b05 0x2da65298651071a 0x194c5b5c5b10a29 0xdec4e14b6d96d2)) (q (w 0x197c3634b6f8682 0x2bbe1c18aee96e3 0x18b25b9c28f0595 0xac430a4b7585ba) (w 0x2de6024800896ef 0x153c5bdc2e30c61 0x2dfe0ea863096fb 0x163c2d485530ba6)))) (q (q (q (w 0x2e0e30781969703 0x2e162ad81930c29 0x65a5c3c9dd1105 0x2e2e0d78b89850e) (w 0x2dd25afc9dd16bd 0x285c0cb4b758c0e 0x2e3e21685fa971b 0x12725c8c8d91539)) (q (w 0x2a725c9c3b7075a 0xcfc2444b95897e 0x2e661cd84a4972f 0x2e6e19f83430911) (w 0x109c26e8b9316b5 0x2e7e1d88344973b 0x2e86303828d0bed 0x2e565ad8b9d1729))) (q (q (w 0x10645cecb710709 0x114c01f800f0676 0x1b5c3c883c5017e 0x13bc55386e30e42) (w 0xa4453f479187be 0x2140b881549747 0x13041a18b3a810b 0x75c2ad4ba595e6)) (q (w 0x16462c88344974f 0x2cea5d4c43f1095 0x183413c4bab870e 0x110c1a24bad8682) (w 0x20403d8008975f 0x154c2a381be9763 0x1134221884a9767 0x2c065808344976b))))) (q (q (q (q (w 0xd125dbc37b0c51 0x18ba581c8d91606 0xe4c5d24bb9859a 0x2eee37485c4974b) (w 0x115422980170699 0xd142ca8964802f 0x2ea62238ba8869b 0x212c25180cd15f1)) (q (w 0x13c257cc3930b66 0xc6c44e48419082 0x2efe0708142977b 0x47c5e0c1210011) (w 0x2f161aa80089787 0x29825e3c3ab1365 0x39c2344bc98242 0x18142f94bcb8856))) (q (q (w 0x10b408f84a6979b 0xe261c48832979f 0x11a2419c3ed12bd 0x133c1a2495f8856) (w 0x5525e8c58f1672 0xc025e9c3d900a2 0x1ad43854bd5852a 0x2f6637484f497af)) (q (w 0x11dc27a4bdb8b82 0x109621284a097bb 0x2b4a5b1c42d16c5 0xd6c271846d0192) (w 0x3340628a4c97bf 0x27964f284f4949b 0x2f861a1859b12c9 0x171a5f1c3b30689)))) (q (q (q (w 0x1ba61f48a050dd2 0x54a5e2c3951789 0xd442334be581c6 0x22b41a64be7884e) (w 0x193c40f8628869b 0x141c24388ac97d3 0xfac4df4beb8a12 0x193c31285d097db)) (q (w 0x11345bb4bef8b36 0xc0c0cb4bf18c5a 0x2fd6224861497e7 0x2eec5024bf78c56) (w 0x8c58f4bf987d2 0x8dc0db851297f7 0x158c2874bfd83ee 0x5c439545638bba))) (q (q (w 0x30060fc858097ff 0x8141d2843b0541 0x49e09481270392 0x4a61c9842d094d) (w 0xc02102c4b11575 0x14442c242a183ee 0x10ee0fd8300874b 0x882601c6390f35)) (q (w 0x41432f4c058d22 0x15ec11c4c078206 0x132c26383449813 0x246620089189817) (w 0x63e11e8241031d 0xc02120c11d094d 0x10fc2f94c0d854e 0x1fc11b4c0f8892)))))) (q (q (q (q (q (w 0x304e0d5853a9823 0x305618a8319032d 0x8d260bc511181d 0x70411c4c1984b2) (w 0x9c11c4c1b949e 0x26c622389b0983b 0x307e25180cd0939 0x30862428b5f137d)) (q (w 0x122a611c9f10915 0x242c1e14c258892 0xa8e5eb82a2984f 0x20e25ebc3f90a0d) (w 0x148241cc2470a82 0x2112426c623109a 0x14445354c29906e 0xdf41a24a6b9626))) (q (q (w 0xa3430385f49627 0x30b60bb83389857 0x2fca617c1ab0465 0x83c2ea4c31860a) (w 0x22bc1a983449867 0xf041d085c0986b 0x1bf437b86cf07ba 0xa443fd45c1904e)) (q (w 0x30de31c86350f6e 0x128261cc16b0ec1 0x2e1413c4c3b91b2 0xfcc1e749c39386) (w 0x30f6378851e970b 0x30fe06389230011 0x103234cc6990445 0x111c2504c418752)))) (q (q (q (w 0x45c0ac4c43868a 0xa9c1934c4581ca 0xc02624c20f188f 0x11045cf4c4b8582) (w 0xa5a5cfc4a70946 0x31362fd85f30552 0x822106c20d032d 0x3944834c4f809e)) (q (w 0x314621385fa920f 0x109c2f982a90bf5 0x314c14b85fa98a7 0x7d45994c53884e) (w 0x310e5138c4298ab 0xb2262bc5af0469 0x22c5e94c59836a 0x14f40e981ba97a7))) (q (q (w 0x34c28741bb8a66 0x143e57d87f681a7 0x169a62dc169065d 0x298c2be4c5d876e) (w 0x3940a94a638b0a 0xf541b98b9e98bf 0x46c0aa4c6187b2 0x31961ab834498c7)) (q (w 0x1c42633c3930b09 0x2d4c0df8193039e 0x31ae124872c98d3 0xad2348c691043d) (w 0x2ac2636c6ab0d3e 0x192c5bb4ab18aea 0x31be196874c96ef 0xe3425183b70b05))))) (q (q (q (q (w 0x31ce10b85a698e3 0x31d6634801f16a5 0x31de00f80210a79 0x11bc23483571885) (w 0x31ee1ab846c98f3 0x56263ec8af0689 0x128a63fc1170192 0x3da640c10b0986)) (q (w 0x1712641c003000e 0x128a642c58707b6 0x321e559842f0882 0x25540ac4c89872a) (w 0x32362fe88449917 0xb2416280e915a1 0x3246220842e991f 0x1fd2649c5ad0ca5))) (q (q (w 0xd544c94c95833a 0x108c61d49938b5a 0x131c45d4c97868a 0x24bc2c84c998a12) (w 0x326e1bb83668b23 0x1c1264ec37506cd 0x2c4c3154c9f8c06 0x2a642c14b1390fa)) (q (w 0x165432783ab054e 0x124c17c85829943 0x19442514ca38c9e 0x125c3294ca58b0a) (w 0xbec6524ca78ada 0x328c65382f90c9a 0xd141be862b10fa 0x17d42f980cf1942)))) (q (q (q (w 0x2602650cc0f0c06 0x18b450b887d054a 0x17d42f980cf1942 0xeb42c24ca18c06) (w 0xf8c48b4ca38afe 0x1a403a8726922f 0x1df40328730994b 0xd241e24ca5994a)) (q (w 0x3d41b08028994f 0xf8c2e34ca98902 0x156c0c98a989957 0x17d42f980cf06fa) (w 0x2f6e1ef8bda9533 0x13d264acc950f45 0x31c2613c3df184e 0xdf41a28ca30ca2))) (q (q (w 0x38422a4cad981e 0x19e44648751195f 0x1843a487450282 0xbec14b4ca99952) (w 0x32b42fa80cf0326 0xdf42f9855b1532 0x1dec0b2872e9533 0x12d42514cad8f92)) (q (w 0x32a2658c4d5071a 0x160c2cc819703b2 0xbfc08e815b0012 0x32c42838b2b01f6) (w 0x6f44df89b1071a 0x2bf426a86530b6a 0xa942388417090e 0x33c54c862b10fa))))))) (q (q (q (q (q (q (w 0x16662f984270bea 0xadc193806917fd 0xcd417481910e8e 0xa406b80f502aa) (w 0x1a9c38183c700c2 0xd2422986df0db6 0x1dfa4d8c2cd08e2 0x18403a815b02aa)) (q (w 0x1c0c44983c309ea 0xf7c15a86a30d4a 0x1e4c3f687e7033a 0xb3423889b10f42) (w 0x16d40de87550e9e 0xe641c986530012 0x9f41c184970936 0x1e4e15280cf082e))) (q (q (w 0x1d1a3d0cafb0e9d 0x12bc361499b9336 0x1ebc1ef879108e6 0x1b8c4cd87a90f46) (w 0x1b6c36b86a70e06 0x11c41a484530dbe 0x16d43aa87a10ea2 0xdfc3c98b450ca2)) (q (w 0x2e5c244836906ea 0x176c2b084270b32 0x303c20b827d1942 0x2a64315887d059a) (w 0x11ce2fa85f3019e 0x12be152830514b5 0x29aa2ccc4b109e1 0x116c24b84d5172e)))) (q (q (q (w 0x17cc6508b570b62 0xecc205445b981e 0x13e424b84df0afa 0x1b0e1bc85f30ca2) (w 0x7f23c9c3790911 0x13c17f8297032a 0x21541d984a30b06 0x109c3c984fd137e)) (q (w 0x303c2fa85f3019e 0x11cc36186530b6a 0x754315445b88b6 0x65c1a28557125e) (w 0x2c4c2c28c2b03e2 0x2a5c2d48b23092e 0x17cc0678c0f08b6 0x164c2bf445b8bea))) (q (q (w 0xfa439144738b52 0x1b0e211834489fb 0x17ca3c9c0e11465 0xf7c1e1492f884e) (w 0x200c1a483c69337 0x12bc17449b18fbe 0x12be067887d054a 0x12ba52dc2470f89)) (q (w 0x17cc22d862d142e 0x31cc2bf445b8bea 0x244436544af9946 0x29ae1a48acf1223) (w 0x2a663e280750ef5 0x209c22985e50a39 0x80a28ec3490dae 0x16e40e045e58416))))) (q (q (q (q (w 0x8ca589c2350462 0x65a509c2351426 0x7a40cb4b45860a 0x17d438e8876972f) (w 0x2ffe2d7823290ef 0x18824b8c08912e1 0x82c18048419082 0x32ce59683629953)) (q (w 0x1f1a65ac5110a79 0x14d265bc7cb0692 0x73c1194cb98a22 0x209c28f4cbb83aa) (w 0x313e6278238997b 0x193a485c90b09e9 0x32c1654cbf842e 0x330e2cb857e9983))) (q (q (w 0x8c2662c5b503da 0x1f7a663c1d5039e 0x65a664c3e107d2 0x27742eb4ccb85b6) (w 0x333e2dc89a4999b 0x317a668c58f0ba5 0x10ac4d24cd3820e 0x139408a8c5e99ab)) (q (w 0x3ac047815898bf 0x33660d982ca99af 0x336e272894302b1 0x14ea66ec3ad1371) (w 0x840ac4cdf8b62 0x2b4404d815899c3 0x13940758ce099c7 0x332e16f8cca99c3)))) (q (q (q (w 0x1f82672c5770a25 0x7544a345ff8bfe 0x339e1a4879e928f 0x2b405a83b500b9) (w 0x21862da886099d3 0x65a675c1f70b09 0x25ec49c4ced9976 0x32ea4bdc00709c2)) (q (w 0xb9c19c4cbb83ee 0x11a453880f099df 0x33ce0d48c1099e3 0x6a467ac07f0461) (w 0xffc4f44cf784ba 0xdec2e5840a99f3 0x8c11b4cfb8766 0x33fe3288cfd803a))) (q (q (w 0x340616482c515a2 0x2a82681c259032d 0x18ac3168d0586fa 0xd0455086309a0f) (w 0x342668386150892 0x342e1cc81110945 0x361b8800d0055 0xae208833f0825)) (q (w 0x13ca208c3430819 0x15042e1441387be 0x343e15887009a1b 0x174a4cbc5ab132d) (w 0x28c2688c5470b56 0x1440914d1389aa 0x345e4ee85029a2b 0x2aaa68cc4070689)))))) (q (q (q (q (q (w 0x44c2504aab89ae 0xdf41ba883c9a37 0x34762a78534907b 0x88a68fc3990011) (w 0xe4c1ea489b9136 0x348e2db86529a43 0x34963bc86390f19 0xf4a693c303062e)) (q (w 0x175a1e8c3d10ca2 0xb8431843d38b5a 0x34ae23b87529a53 0xb7c19c4d2d8eba) (w 0x2f92698c25b1a5f 0xa6a660c0e31982 0xaa42f78d33819e 0x156c2e78c569a6b))) (q (q (w 0x24c465545cf86f6 0xd041a1840e98af 0x34e669687509a6f 0x249a69dc2a90589) (w 0xddc53b49278b72 0x12c1194d3d88ce 0xb14063829a9a7f 0x69c0cb4d418592)) (q (w 0x35162da86529a87 0x164269fcd3f046d 0x18c449b862b0892 0x75c0e982368b23) (w 0x351e4758872926f 0x352623383770c61 0x352e23886311a71 0x1e026a6c5b90ca5)))) (q (q (q (w 0x21ae435872702de 0x22ea6a7c4b9110d 0x14226a8c50708f6 0x1d43cf4d539372) (w 0x355e1ef84f49aab 0x2dda2e6c2130b99 0x13744584b77889a 0x2c8e2d48b229163)) (q (w 0x21ca479c5b511e5 0x138c4d7487389ca 0x21ae4358cac935f 0x32640c4e11901) (w 0x138c569400d838e 0x2ae63048ab8838f 0x21248dc5ab1235 0x138452a408589ce))) (q (q (w 0x2b4e2728c4494ab 0x31fa483c4e5120d 0x137c57d4c4589c2 0x30be2dc8c2e98ff) (w 0x3362656c5a919a1 0x138451d4cd181de 0xd76271835c9477 0x2f4a5f3c4e317cd)) (q (w 0x19446674bd389ce 0x33662418d48999f 0x2be25aac00516a9 0x16a46104af989be) (w 0x306e2dd8c1a9843 0x1b824bdc11712f5 0x16a45af46e1867e 0x2ff64eb8bfc96bf))))) (q (q (q (q (w 0x31825d2c5b31749 0x139456a4c6189be 0x274001809e95ab 0x3d400280f8813b) (w 0x3d626a8a9e813f 0x2b2207cc4df1429 0x16ec6674a1589b2 0x2b262d98af2953f)) (q (w 0x351a579c00718a9 0x137c3704c5589ca 0x2e9626f8ba48dc3 0xf1263cc4dd18f1) (w 0x333e1a483e100d2 0x185e18483030c2d 0x2c224d1c71d1345 0x140914b09803a))) (q (q (w 0x17941184d478006 0x352625484a08bcb 0x1d026acc39318c1 0x1da26adc7e507c2) (w 0x2b626aec72507c2 0xd242904d5f937e 0xa6c00281be9ac3 0x1f941a488089ac7)) (q (w 0x359e00e82c89acb 0xb2a083c10717c9 0x157a6b4c0e30526 0x26722afc535165a) (w 0x60c393499d89b6 0x150440e4d6b8f02 0x2cfc5f24d6d9012 0x2de40ab4d6f81c6)))) (q (q (q (w 0x26cc2844b7982a6 0x194a6b8c9e70a0e 0x103c2814d7389c2 0x35d61a083430882) (w 0x7f26bbc3db15f1 0x7f62bf857d00a6 0x226bcc52f0be9 0x18aa6bdcc8f0366)) (q (w 0xf8c3ec4d7d8562 0x20c4384d7f8e6a 0x16ec049895690e3 0x18ac15482c69b03) (w 0x15fc65185a69b07 0x20042a0880e9b0b 0x32ce659853c9b0f 0x195a59fc0e3167d))) (q (q (w 0x129a6c4c003072e 0x17a6c5c5170be2 0x17e02a849f0772 0x11a21dcc087030d) (w 0x7b45ff4d8d8886 0x36461c080349b1f 0x1726c9c4d50945 0x15c42e943bb8776)) (q (w 0x365e26b86529b2b 0x144a6ccc29110ed 0x194a6cdc9a3035e 0x132c4dc4d9d89ba) (w 0x2e8c0e68b4c9b3f 0x368e1828cca9b43 0x217c0524da58672 0x369e221861490bf))))))))) (q (q (q (q (q (q (q (q (w 0x36a639e83e30fc1 0x24126d5c44d1385 0x137c2534dad8b76 0x36c62138a709b5f) (w 0x16226d9c3991565 0xc3c5c44db59262 0x2dac2c14db78602 0x9b45c44b6b8b02)) (q (w 0x94164426784ce 0x2d3401182c69b73 0x2e241634dbb8522 0x3ca6dec023035a) (w 0x118c0794dbf8902 0x31c67e80089b83 0x11bc1ba89b29b87 0x7c6b349b388d2))) (q (q (w 0xdec1bc86309acf 0xa4414386149b8b 0x371e2da85848c2b 0x372643085b512d1) (w 0x1c9a6e5cd670011 0x39c1634dcd8492 0x37460da82c49b9f 0xb226a4c4171a91)) (q (w 0x32ca5c5c2c71716 0x11840794dd3835e 0x375622f8a2a88c3 0x34a26ebc5410a3d) (w 0x37662a98bf797ee 0x30ba6edc0ef0591 0x47c5094ddd84b6 0x37861a4877c9bbf)))) (q (q (q (w 0x194a05fc349017d 0x2fd43184de389c6 0xb9c2a78de58c56 0x37760fb8ddc9bcf) (w 0x33b2482c5b71209 0xac43824ced8556 0x13c02989aa9bd3 0x37b64eb87469bd7)) (q (w 0xb1a35fc6bf0bed 0x1e7a6f7c2cb140e 0x1efa6f8c7db033a 0x37ce3ab863f0c76) (w 0x18aa6fac0e10e91 0x18fc3ab4df78c06 0xc246fdc74b1bf3 0x9bc2a98cad1bfb))) (q (q (w 0x16a44b54dff977a 0x38062d7874692d7 0x380e31e863b0f75 0x1d42702c63d1009) (w 0x5ac3914e0781c2 0x3826703874882d7 0x201a705c19d0db1 0x1282706c7ad033a)) (q (w 0x13742138a271366 0xddc1be88b09c1f 0xdcc1bc88b09c23 0x241ca8d3c9c27) (w 0x22c42fb8527018e 0x2f1c226871b1b62 0x383c4d58e11068a 0x109c26e84a1144e))))) (q (q (q (q (w 0x104c03a88488a4f 0x29462dd8a508e37 0xd24708c075078d 0x385e07082b89c2b) (w 0x177630f85dd0a3d 0x21d428f85fd13c1 0x20dc45086f30c3e 0x3866146861c93c3)) (q (w 0x147a661c1f11985 0x740a946f58dea 0x3876123832e9c37 0xb1270fc2810575) (w 0x1d43ec4e2185c2 0x1e5c39487ce9c47 0x9ce0ea82728f2f 0x160c5b485b516b9))) (q (q (w 0xa442fb4b5d8afa 0x3896063846896d3 0x389e4eb85770401 0x34824e0c1951381) (w 0x1d1a690c5b309be 0x6a411b4e29949e 0x38b603281409c57 0x38be26d817b02a9)) (q (w 0x157a718c3990b09 0x1982719c535126e 0x3482168c2d505a2 0x67428f42d580c2) (w 0x38d621689868cc3 0x8d271bc08302a9 0x2a3c2fd4e3983f2 0x1e43664a8f8526)))) (q (q (q (w 0x38ee63b8cb28d9b 0x2271ec4b10ed5 0x4244ef46898d12 0x29ce1c98a729c7f) (w 0x390603d839507a9 0x18aa721c42d0bed 0x6ac68e4e458a8e 0x1dae080876a9a3b)) (q (w 0x142428284c719f1 0x392626f86529c8f 0x15762ae83770ba1 0xaea725c2531955) (w 0x6044434e4d8332 0x16bc3294e4f8972 0x1b861f586e09ca3 0x2eaa4a0c98b1281))) (q (q (w 0x2eae26a8343096a 0x18b2729c1990461 0x32b272ac60705ca 0xbd409f4e578a96) (w 0x13542504e598cea 0x39762a88ccc9cb7 0x1faa72fc5fd0e01 0x12d44df4e618c7e)) (q (w 0x399616682b69cc7 0x141c28484cb137d 0x39a630688329ccf 0x265a735c5111941) (w 0x19724cbc5ab145e 0x1752736c06f00d6 0x2b72737c58f0b52 0x60c5eb4add8812)))))) (q (q (q (q (q (w 0x39ce45685049ce3 0x39d62f9842d052d 0x337e66f85170a71 0x26fa73bc8670441) (w 0x14446594e798b2a 0x25a40278c609cf7 0x167c5ac49698b0a 0x34622cfc5d50bae)) (q (w 0x167e2cf8b598802 0x34660cb828914fd 0x370a522ca450469 0x6d462c82c51a7e) (w 0x341c1548d089b87 0x340669f8d009cfb 0x2e9a73fcb231605 0x2e9e35b8df706fa))) (q (q (w 0x183c2ad837d0c59 0x76c5494b6596ca 0x1876144861c9527 0x10e43004e818a22) (w 0x175a21cc61f0c46 0xb12741c549080e 0x63a742c2a70556 0x15541a2418f9cda)) (q (w 0x2e3e1498b8e9cdb 0x174a743c1a71a81 0x98c53f45918b22 0x1d8a744c2e10a8e) (w 0x1a741424e8b85a6 0x1a761f0885a850b 0x1f8a424c84909e9 0x13c4279847707c2)))) (q (q (q (w 0xc04105832690b7 0x219e43382249d1b 0x3a460f08e8f8286 0xb1c180819901ae) (w 0x3041424e93858a 0x3a562a985d6850b 0x29660708a591505 0x2232527c08d149d)) (q (w 0x21745414e9780ca 0x18dc31a880c9d33 0x258e1a48962901b 0x196274dc5530b21) (w 0x17c422d4e9d859e 0x155c3184e9f8bde 0x83c6884ea1868a 0x22847264d11842e))) (q (q (w 0x11dc39f4ea38cf2 0x2f7242dc85b09e2 0x2f726aec7731aba 0x3574258881d1ab6) (w 0x9bc74d485b90b6 0x1cc41ef873a9ab7 0x11dc40a4cc99992 0x357627984f107d2)) (q (w 0x14ea74dc6370fed 0x18dc3d74ea58a9e 0x3aa622686149d4f 0x1222755cb770c59) (w 0x18ac2238ead86fa 0x9c42eb44478c5a 0x95c11a4eaf8aa6 0x35543bb4eb183d2))))) (q (q (q (q (w 0x1f74613880a9aab 0x3ad64ac87489d67 0x1d124acc9590e99 0x3ae62278eb79c12) (w 0x2e3275dc0750285 0x32f43714b8d8c06 0x20542c7880e997b 0x3afe14f82849d7b)) (q (w 0x3b063ee863b0fc1 0x916122806912a5 0x152c28986c30be5 0x15cc58d45558aaa) (w 0x91c53d457380a6 0x1f14034872e8d87 0x2c6e03a8e9294f7 0x1bb2749c2471531))) (q (q (w 0x2254432467f8cfe 0x12a42794ec38826 0x67444d8ca69d8b 0x3b1e0d78d409137) (w 0xcc40cc82cd0591 0x151c3184ec98446 0x191632288be9d97 0x15fa766cb8914fd)) (q (w 0x3b3e328821703e2 0x3b4640b86390f79 0x3502769c63d0fc1 0x3b5631886b703a6) (w 0xaea48cc6511231 0x14446e946a18d42 0x18543164dd38ca2 0x137c270877c9daf)))) (q (q (q (w 0x38ee3288e3a9db3 0x201a76dc63b0f11 0x28dc2894edd999e 0x1c8436b80be9dbf) (w 0x35860ce8d609dc3 0x3b8e40b86371015 0x1f8a745ce8b0ee5 0x114a772c79f05a6)) (q (w 0x1bf436b8ee10866 0xf7c2a087910b8e 0x7f23c8c34908ee 0x3b9e328857f0416) (w 0x151c2c78be91105 0x3bae5d68ea09dd3 0x1d9a776c6070c55 0x329c3c14eef82c2))) (q (q (w 0x18ec3f54ef18efa 0x18ec40847eb8fde 0x3bd60b087689de7 0x58477bc1010281) (w 0x1f743c2876f00ea 0x333c39c4ef98f76 0x333c3964efb9002 0x3bec31f8efd8f72)) (q (w 0x1ecc31f87dc9df7 0x1f0431f880e9dff 0x1e1431f87789e03 0x5840b287249e07) (w 0x504778877e9e0b 0x1bb4371885d0e42 0x5046e687869de3 0x3736334885d0446))))))) (q (q (q (q (q (q (w 0xa9c783c2b10be9 0x1f0431c881c9e13 0x3c3631c87ba9e17 0x3c3e31f86370f85) (w 0x3c463cd863f0f4d 0x3c4e3de81e51015 0x3c563c286370f19 0x12922c4c7070b11)) (q (w 0x30e43934f178706 0x1d43bc4c399e0a 0x31ac3de4f058f66 0x1f7c124873098d7) (w 0x18f431c881a9e33 0x1f0c31a87be9e37 0x12c420947bf9e36 0x5760ae876c9e37))) (q (q (w 0x1ffa3b5c76b0f69 0x1d3278ec7b70c72 0x59c3a24f1f82ce 0x153c6fb8d409e43) (w 0x5843a14f23835e 0x1d2a793c7451e4b 0x4045244f298c7e 0x1d3c3a5807507be)) (q (w 0x34e4524c7430eb2 0x15546a04f2b89d2 0x175c737864903a6 0xc5c18486510baa) (w 0x1824380455584de 0x3b9c46c83450a2a 0x3be2773ce570b1e 0x1bb442e8ee71e52)))) (q (q (q (w 0x15541ed840709ea 0x9bc19c81871232 0x13a410d8d391e56 0xc6c18b81970612) (w 0x15561a48802880f 0x2ef476a84711491 0x101c6ff8309062e 0x1e12203c4dd105a)) (q (w 0x87429049199db6 0x3c9c2038744843b 0x101e26f874d063a 0x1d0a76dccc909e9) (w 0x15043e5416b82d6 0x101e27084069dcf 0x3be63f986390f69 0x1d7c794c6390e95))) (q (q (w 0x13a426e8d389e57 0x137471e87f29e5b 0x1d7c25887429c7b 0x1da425887e49e5f) (w 0x3cbe79784f09e63 0x1dc640b84b10ee1 0x1d2c799c63d0eb5 0x3cde03a874e9e6b)) (q (w 0x1dfe3998e2d0efd 0x1d7c716c6370ead 0x3cee79b81409e73 0x1d7c3a18f1b0eb1) (w 0x3cf66188f2a9e37 0x3a56328826f1d29 0x3cfe136817d19dd 0x3d06136817d0671))))) (q (q (q (q (w 0x2fda7a1c3071e55 0x64c0e681d7169a 0x3a543b84f4585be 0x13c427a83df07b6) (w 0x39f416447718e9e 0x50c14880d71bce 0x356c3a780751636 0x1bb442e8f3b01f6)) (q (w 0x1d1416f86510ee2 0x6440c98f43064a 0x19fc16447719e7a 0x74c2a98f1b00ea) (w 0x13743b88d4b0e9e 0x3cf47a1874505be 0x19446ad467f89d2 0x19fa3b8c2df0322))) (q (q (w 0x3d0c797467f89be 0x28f26a5c67f1e5a 0x74c18089a30ae2 0x1f843ee8b4d0522) (w 0x2c6a51ec2df0326 0x18d451e8b1b91f6 0x19fc16f86510c6e 0x217479d80fb0ebe)) (q (w 0xc943a28d4b0dda 0x3cf40c881931e86 0x1f6c2868dd6947b 0xa440cc81af1346) (w 0x1f8c3ef87e1169a 0x28f431a8b1b0326 0x209c79d875f01f6 0x352c37686e310ba)))) (q (q (q (w 0x3d0c192874505be 0x19fc79e81910326 0x1d3c1ef87588cff 0x19fa58dc4f3147b) (w 0x5943a2467f89be 0x3c9c7a08d4b8e46 0x19fe79e82df0cfe 0x2e2a44bc2df112d)) (q (w 0x34226adc14b060a 0x356c16482c70522 0x1dc47a28cef0296 0x19fa3b8c2df0326) (w 0x3a146a0467f89c2 0x1cfc76e87f09ab7 0x101c33f874c9bcf 0x19fe54a8196880f))) (q (q (w 0x122274acf0f1e19 0x37dc35b8c0f0aae 0xc14297867e9dbb 0x194c1708b4d1746) (w 0x28ac2bb894a8cff 0x1c35d80c517aa 0xb1c0d780f31e1b 0xa445a68dbb0ca6)) (q (w 0x202c31f87bc9e37 0x16a42c781fc9e5b 0x272418d85151e5f 0x2e8c4f78d989e77) (w 0x278a79ec9c90ca6 0x3bcc40d4f41803a 0x3a54408481b901a 0x18fc40048119e1e)))))) (q (q (q (q (q (w 0x9c4d24e958f72 0x2c6a779c2c908de 0x3ec254813f108e 0x14c42374f47893a) (w 0x3d1e7a384a68a63 0x3d1a7a4c5750939 0x35c07780e71a3e 0x3d2e2138b571de6)) (q (w 0x366c5464f4d85be 0x3d3478d4d9b8326 0x2a5c57d8b571746 0x144a7a6c3051996) (w 0x278c1708d990a5e 0x2fda6ccc291058e 0x204a6c1c2e11b06 0x309a7a7c8170c6a))) (q (q (w 0x18d43f24f5180ea 0x9c6344f538fc2 0x11b45a9c6bb16a6 0x3b1a7aac47108d2) (w 0xeb42514ec78326 0xb841828ecc9eaf 0x3d6654b881a9d9b 0x212603a83df1091)) (q (w 0x2d827adc7ed0fae 0x2fdc2ad834106fa 0x2d861708a7f050e 0x376616f81931bb1) (w 0x3d4e7a983df1e9d 0x16127aec35b08d9 0x39843da4f5f83f6 0x37dc2a78bbc9cc3)))) (q (q (q (w 0x14b458a848c9ec3 0x3d8e234846f06ea 0x3d2e3298f4b0b79 0xca4203821b1eb6) (w 0x276461f4f5b81ae 0x109c628892f0c06 0x2bec2898e6101de 0x30fe19484071eb6)) (q (w 0x11ba32dc65b0f79 0x341a592c469164a 0x18f43da4f5b8c06 0x1414d4f658fde) (w 0x35040e981bf14fe 0x3d9e694862d0c1e 0x184e4be8d8d0c25 0x3b324bec2e11ec1))) (q (q (w 0x14743714d8d9bb2 0x280228ec3df09ea 0x1dfa7b4c02508c6 0x151c694476b8ed6) (w 0x3dae6848d408eff 0x15041f482490b8d 0x29fc6b18d409edb 0x1d2c54b8df89ac7)) (q (w 0x3caa7b7c329080e 0x113c76e4f71863a 0xb2457d8c3f0a26 0xdf46838a490ab6) (w 0x1adc301897d08e2 0xca420384e91bee 0x3dc43a28f251e56 0x3d2c69c497d9ede))))) (q (q (q (q (w 0x86c5ab8afb1492 0x3c94194840709d2 0x25f47b78f710e8a 0x1d2c799874b1bf2) (w 0x242a4becf2b105a 0x1ba2485cefb08ee 0x2d5c7164a498492 0x30fe3af8329080e)) (q (w 0x3c6c2898dd50cf9 0x2e8c7a68305058e 0x37561708291169a 0x375477dc6350eb5) (w 0x86c3af875d187e 0x30fe4be8329080e 0x2d346eac1af1861 0x30fc1838f249e67))) (q (q (w 0x366c0cb4c3f92fa 0x366e1488303060a 0x101c10d8efb1e9a 0x1d7c30c897d0652) (w 0xc1c4be4c3f987e 0x268a61fcc3f1e4a 0x2d3432983030a5e 0x32446d94efb8522)) (q (w 0x882792c81b1656 0x18d43f9487b90f6 0xe342608b3a9e97 0x18ec3ab4f4d8686) (w 0x30fc184897c9edf 0x30fe31d875a92fb 0x20424bec97d0e89 0x3bf43d94f71952e)))) (q (q (q (w 0x35f45fb4efd8f6a 0x1d0452488169ee7 0x318a7bac8171ada 0x3a43414c6380ee) (w 0x41c71f80089eef 0x16f43294f799eee 0x2c945588c0e9ef7 0x22558c4271b62)) (q (w 0x2936024809b149a 0x3df600281bf1981 0x55a7bfc11717c9 0x3e060768f7d18ea) (w 0xcfc6e285a50bb1 0x36842a9867d0912 0xb8476683051c42 0x36644d1871d01da))) (q (q (w 0x272454b830313de 0x1f8a2d2c2910ca6 0x5626ccc73f00d2 0x7746c84ecd8116) (w 0x86610c83ba9b23 0x1e5a1ddc4dd1b61 0x16c41d247978436 0x36c61598eb8874b)) (q (w 0x3a0a4b3c4df12cd 0x13647384e838b56 0xe262d983889ce3 0x318a71fc1711c7d) (w 0x16cc6c44c6389c2 0x33b64eb8cec9b13 0x3a226e1c5b91b85 0x19446804e898aa6)))))))) (q (q (q (q (q (q (q (w 0x37666ff8dd89a03 0x35d275cc0071e49 0x82c6f74d75887e 0x1afe14a86be9bdf) (w 0x3b5272ec3411cb9 0xb8c7914ed585c6 0x2fde1708bf69e47 0x259a792c4e51f01)) (q (w 0x136c43849678b66 0x3ae675c87be90e3 0x2dba262c6090989 0x64c76a4b6f86f2) (w 0x3c8e0c98f229dab 0x8122cfc26b0b3d 0x16545ae420582da 0x3d365918f4c96bb))) (q (q (w 0x1f8a7c0ceb90011 0xf841e14de79bce 0x3e160268c869f07 0x3d62208c3410821) (w 0x101c4be8f2b0b4a 0x169610d84e90652 0x16f27c3c11d02a5 0x24530805307a2)) (q (w 0x181424483751b8a 0x36ec33e8f331a0e 0xa441828301169a 0x33944d14f898ca6) (w 0xc0c3298f891df6 0x2b9c0a481470602 0x339619a8291058e 0x339407480e31f01)))) (q (q (q (w 0x101c27485a50436 0x3e264be8f2b0652 0x5646b38eb90135 0x33940bb8afb1f12) (w 0x13a44be8329080e 0x3e26795821b0b4a 0x1f7c3ed85ff1089 0x33947c4881a8bff)) (q (w 0x86c2748329080e 0x33964be8f2b0b4a 0x359c2de828f1171 0x2d2245cc653058e) (w 0x24e421784410686 0x3cac08e8ce49f13 0x22672c33512fa 0x54c5f2801d1f0a))) (q (q (w 0x65a7c5c11d02aa 0x3e2a7a2c3031e8a 0x101c4be8f2b19ca 0x368419c4f8d8652) (w 0x3cac10d8f8d1e66 0x33967958da319ca 0xc140cb81af1171 0x3b416382870592)) (q (w 0xedc25148b990e6 0x22e41828b6b0b4e 0x359c004804b009a 0xb1c147811d10e6) (w 0x101c10d833501da 0x1694795897d0652 0xca42038f8719ca 0x25f467280ed1e56))))) (q (q (q (q (w 0xa446d182c68b4b 0x3cac67280ed0b4a 0x22e618485a592fa 0x33963de8bf90e59) (w 0x924374c5410dd1 0x1ee43e0872d1e67 0x3db44024f878f7a 0x24c439e88131032)) (q (w 0x13c440cc6e70c7a 0x332440c84f49f1b 0x3e3425484a30726 0x86c79d8b571f0e) (w 0x20662d28329080e 0x5dc0ad88b91be6 0x3e36274897d1a72 0x1c427c7c8b91be5))) (q (q (w 0x22e408b889d0326 0xc6c4be8f8d028e 0x3e362d2882d0b4a 0x3bf43d987210d39) (w 0x3cee79d8df28d3b 0xc6c0cb81cd1a81 0xc5c19c88b91f23 0xc6c66585a51f1a)) (q (w 0x333c3f04f8d8b4a 0x3d9431e873d100a 0x13d437187211dfa 0x2bec7b38cc908e2) (w 0x86c0bb8f8f16ae 0x22e44be8329080e 0x16947c68dff05c2 0xce418b8f909dfb)))) (q (q (q (w 0x56c77e4f6585c2 0x169445c8f8d1eca 0x202c79988009173 0x3e1c31f8f010e72) (w 0xc240bb815b1dfb 0x13a44be8d390b4a 0x1ecc0348f829e67 0x1a47594f658e5a)) (q (w 0x3d9431f87390fba 0x2420b805f0706 0x1c8436b8e6108aa 0x51c07484f50dc6) (w 0xb2466480d70292 0x7fc79981af1a46 0x5cc0ad821b0322 0xca4203830902ee))) (q (q (w 0x2b9c2748d390b4a 0x16945de88b912fa 0x1ef41248ce480bf 0xcd402f41ff8e5a) (w 0x1a7634e872c80bf 0x1ce43ee83e11215 0x1a7431f8f011cc2 0x5dc0ad89c91926)) (q (w 0x169419484070612 0x17c274897d1a72 0xd2410e879080bf 0x1cdc3988541194e) (w 0x87666487330e76 0x1b9c4988f6d0ea9 0x333c3ef469d89ea 0x1c8434e873b9006)))))) (q (q (q (q (q (w 0x1fa234ec4f50dc6 0x1a74485c7ed1eda 0x209c4988de7043a 0x13d437186e70e42) (w 0x2d5c57d8a971992 0x13a469c805f0ac2 0x101c0bb815b0bb6 0x17e4be88b90652)) (q (w 0x3b7454e856b0a25 0x3d843018bbd088e 0x194c274805f05c2 0xca420385a51172) (w 0x16941848efc80bf 0x7fc2b28f648d3b 0x1a1c34541ff8f76 0xd2c0d281e3070a))) (q (q (w 0xf1411182210742 0x2fe40d2c0690786 0x1f7452482490a86 0x7fc31f87391016) (w 0x19a43908f011cc2 0x332427a86ed0dc6 0xacc34e85191a46 0xca420385a50612)) (q (w 0x7fe1368d2e83c7 0x78c1a5c31d02d5 0x78e2d284e91a72 0xe8618d8897032d) (w 0x169402f831703c6 0xc6c0ff819683c7 0x17c18b81e30d0f 0x150c0d241e38b4a)))) (q (q (q (w 0x3db45248bf90fb6 0x874485873b0492 0x1c8441389311bce 0x1bb437186e70cd2) (w 0xd2c6648f8709ea 0xc242b085db0566 0x2a5c69c8b5715f6 0x101c2d288b903c6)) (q (w 0xc5c34384e90652 0x2e9a0d2c5a500be 0xb846ff83391ec2 0x169445c805f034a) (w 0x2c542138b2480bf 0x13a44be80ed0a26 0x17c19484071f1e 0x109c7b141a58b4a))) (q (q (w 0x13a44be80ed034a 0xca42038f8f0ca6 0x1c420d2c5a500be 0x65c40c82df167e) (w 0x5dc18b830902b6 0x69418d897d01da 0xc247aa85a500be 0x694194840716ae)) (q (w 0x169402f897d01da 0x2ac44d241e38436 0x194c0f1821d884e 0x13a40d28afb16ae) (w 0x17c0768329080e 0x34cc77941a592fa 0x194a0f1ca67058e 0x21cc671846f079a))))) (q (q (q (q (w 0x1400380cb019e 0xb8416383090536 0xd2e0bb831701da 0xb241a58f611eb5) (w 0x86c0d282e11bfe 0x3b42d28329080e 0x35ba0d2c97d00be 0x55c7928c7505be)) (q (w 0x1a1c526434b81da 0xc5c184834b16aa 0xd2e076815302ae 0x55c0248d6f1b95) (w 0x2c222a1c0ed02a6 0x55c0248009084e 0x3df2343c0ed02a6 0x194c343842b1ec6))) (q (q (w 0x150c16f80ed0696 0x17c0d2854305c2 0x13a4203897d0b4a 0x1d4a02fc3290436) (w 0x329a0d2c05f02f6 0x1a42e3834b8d92 0x1c4602f87528d3b 0x1d6c39dc6350ebd)) (q (w 0x20661a380f88f77 0x2e8a45ccde10f05 0x16c41828ccb1e36 0xd243d9490b8ca6) (w 0x242c3a54a4d8f72 0x1d7c31b86390eae 0x2b9e31b87389563 0x366c4084b098e82)))) (q (q (q (w 0x2cfc4858f2a967f 0x242e0d287bb0436 0x32aa59fc1a50e89 0xd1c4b3434b8696) (w 0x1cf431e872c96ab 0x31d631e874a97f3 0x338e3fb8b570fe9 0x128424e82931a29)) (q (w 0xd2448b4ce58bf6 0x1d2c3ac874f0202 0x34563a187230eaa 0x19ec2a0824918ad) (w 0x1dac3f687e90fae 0xc2468a87f10e66 0x37f454b8b5715fa 0x2cfc38881810306))) (q (q (w 0x69648581a502b6 0x357c2078ea90a05 0x206c59e8c7f137e 0x2d840e985571c42) (w 0xb8410d8d8d1ee6 0x1efc38881a50306 0x1dae5ab881a8e67 0x30843bf47338e66)) (q (w 0x242e18487328faf 0x19246f98b3d1605 0x35047b38d07090e 0x37fc18b82e11216) (w 0x86c3998711034a 0x2d5c4858df28e67 0x3c6c33f47338e66 0x86c558467f85c2))))))) (q (q (q (q (q (q (w 0x242e399871102f6 0x13fc3278e791bf5 0x19fc48586b70c06 0x694170821b0e66) (w 0x1ce20d2c71102f6 0x19fe0f28f130492 0x1cce4f3840f1ae1 0x2cea485ca4b0e89)) (q (w 0x3d12525c50710aa 0x3a243154ab1841e 0x2cfe17082a70562 0x2d863fd863d0f6d) (w 0x2ea42e64c2180be 0x27c452584d10e66 0x308425b85070a0a 0x694184833903fe))) (q (q (w 0x20b43dd8bbd0f76 0x1eec18b83a10f76 0xc247c84bbd834a 0xc5c5de82e10672) (w 0x1eda5dec1a50f76 0xf8c6534c218c72 0x345677d8da098af 0x34be3fb863f0f6d)) (q (w 0x2ef41998d151021 0xf8c1a54d338436 0x1ecc2a0834b80d2 0x1f043de872d0f72) (w 0xd2c3f24d8d8f6a 0x1fcc3a08d6d1012 0x6940ff8d8d0c72 0x34546998b5715f6)))) (q (q (q (w 0x8ec10d8bbd0666 0xd2c31c88168697 0x8ec0d281ff1b1a 0x2bec10d83331a2a) (w 0x34645de8d3316ae 0xccc1078d3316ae 0x3caa199cbbd0436 0x69419983391b46)) (q (w 0x225c79e8f708667 0x86c5de8333034a 0xd2e25b89f08667 0x22a44f38c0f068a) (w 0x345610d85130b7a 0x34dc56685ef118d 0x141c28289f10b9a 0x194c68a8d23096e))) (q (q (w 0x7345468d2f03fe 0xb7c1848bbd0672 0x247402f81a50666 0x1cd2546c333062e) (w 0x20bc3ec8d7f0d3a 0x1a763f387f919c6 0x8ec34e834b0e65 0x17c16f81ff0672)) (q (w 0x2d5c57d8561034a 0x315a1a5c333151a 0x141a34ec73f1b32 0xd2c48e47e7896e) (w 0xc5c1d08333062e 0x1d1a0d2c1a50666 0x16e43a3433384b6 0x69c2da88ec8697))))) (q (q (q (q (w 0x1ed423b87b68743 0x30c41d0881a91db 0x1efc19b81a50e8e 0x369412d8c30951b) (w 0x30a623b8c28977b 0x6945468bbd0e8d 0x1cd40ae8780951b 0x2a343df415d9872)) (q (w 0x15fe2da857e951b 0x1d1c13189d5032d 0xc0c4d149d5912e 0xa443a389d7177b) (w 0x23843a34c398ca6 0x34566a2881099c7 0x34663ff84770fe5 0x30e4699cd150e8d))) (q (q (w 0x205a546ca8d034a 0x144c5de4c398c6a 0x2f240044bbd8522 0xc146658dbb1b9e) (w 0x2a343dd8291177a 0x2ef61438d42951b 0x358a57ac34715e9 0x1d1a665cd41039a)) (q (w 0x108453b4d638e22 0x11fc70985089b1b 0x3d44dc8a769b33 0x2a347944da1884e) (w 0x36960c98e86951b 0x1dac546ca8d0ebd 0x372e16f8ec68ed7 0x12726cdcb571b35)))) (q (q (q (w 0x366c4084dcf884e 0x1dae546876b16ae 0x1ce2546ce9b0ffd 0xb7c6d24d9b8c7e) (w 0x3786184876a9b4b 0x1c1c6424de79be6 0x37344b282490a06 0x3ec6ba865b08be)) (q (w 0x12dc68f84a3093a 0x2d840c18ca517f2 0x3b407780e70332 0x56c19a81e31ab6) (w 0x379c57d831b00be 0xc5c6f08747034a 0x332c19c41e38ed6 0xc6c18b81e314ce))) (q (q (w 0x1fda0f1cde10ed6 0x12dc672465b8c7e 0x2bae5758a7e94cf 0x34ba533c42714cd) (w 0x34ba642c05f02f6 0x17c2898c8514ce 0x872642c747034a 0x332e0d280ed02f6)) (q (w 0x11c70980310161 0x347c4d589730092 0x3bc07381870012 0xc60cb84271de6) (w 0x109c25b8f4914cd 0x332c0188ce58ca6 0xcdc19a8c8515f6 0x69418e83170636)))))) (q (q (q (q (q (w 0x78c3298de10e8e 0x22b428340318ed6 0x2c5445488bb08fe 0x17c28985bd1a5e) (w 0x194c6f08747034a 0x32163b5803103c6 0x17c18e8ce50ea5 0xc40f18c850a86)) (q (w 0x37843a381a50ed6 0x1eca018c76b105a 0x35146fd41e39da6 0x20b631e87bc8a87) (w 0x20543f684770ff1 0xd241ef8a40990b 0x33963db87b31997 0x18fc3ee8ccb0fed))) (q (q (w 0x23b43e04ccb99ca 0xc46f0854299cb 0x29164708a448063 0x34ba151c8370545) (w 0x1d1c02f8031152e 0x299c79d4de79bc2 0x2a5c289817b0302 0x1d1c018876b034a)) (q (w 0x1dac44f8de71bc2 0xc60188e510062 0x37840188b571be5 0x144510846e913f) (w 0x299c250849d0a5a 0x194c296c427096e 0x37843a381a5113e 0x1dac018817b0302)))) (q (q (q (w 0x14c46604a219ac6 0x14b407686870856 0xc243a381a50ca6 0x227c6b180311442) (w 0x35343b5831d0ed6 0xe647a340318062 0xe644d541a5884e 0x14c603c8e388a5b)) (q (w 0x10ac5e58293164d 0x1dae07388e88d0f 0x1dea44fc3df194d 0x6fa474cf1f1e42) (w 0x1e443f741d183a2 0x3d3c31a87e1100a 0x82c1008561174a 0x3dd43cb811f0602))) (q (q (w 0x1e463a380070a2a 0x5c40df81931359 0x38c08a8be50586 0x1c6c3c449ad851e) (w 0x20dc3af85ff0c6a 0x261c25484f10dca 0x2e947a780d70192 0x892510c5151036)) (q (w 0x17fa533c21f1d26 0x1a5c41b88931aae 0xb0c0cc8a670d26 0x2e9418081e11442) (w 0x26b440d8f4f023e 0xa3c28a80310f22 0x13a469c8f810e8e 0x23a408a8be48bff))))) (q (q (q (q (w 0xc47c085ff02b6 0x219477386228bff 0x1bb437286b3106e 0x3e2c474479189ea) (w 0x2e947a9879102b6 0xb343a38f4f1036 0x34e401887bf0bfe 0x206a2ffc51509d2)) (q (w 0xa3c08f830103ee 0x17fe3df85ff1f02 0x275c4ed82b11345 0x37a44d147918522) (w 0x26b61488a610a26 0x274614889d113c5 0x2407981191359 0x194c3c889d11e1a))) (q (q (w 0xe542de45ff8bfe 0x17fc7954a218732 0x299e2dd874e8bff 0x23466b788d11981) (w 0x20c0b54b278012 0x31ca5d2c10702ae 0x28840fd8b6b18e2 0x274a638c5150242)) (q (w 0x194a660c28f01ce 0x3304004881b18e2 0x31c640d8d450bfe 0x1a1c00481211359) (w 0x31c62ff84e918e2 0x35c0768f470e89 0x2bec004821d0732 0x20446ce84270d0e)))) (q (q (q (w 0x31c42ff87bf09d2 0x23440768b78843b 0xc410e815b11d2 0x8766388d150bfe) (w 0x36222ffc393183d 0x192c251468780f6 0xc0428980530e0a 0xc345cb470594c2)) (q (w 0xc43a64b798602 0x69c6638b4c98e3 0xc341888049032e 0x35be14881f50602) (w 0xf42382c2910e09 0x128c23288d907ea 0x378603d83951b5e 0x1d542a08a490e45))) (q (q (w 0x1474644874e9bcf 0x15043a880070eb6 0x147607687050eaa 0x14740ac80771bcd) (w 0x50a28ec747043a 0x1d44368c898cea 0x1d3a6fec24707be 0x1d146f0cdfd1bc2)) (q (w 0x1c0798de701ae 0x12a459587569bfb 0x1d6c1238a030c76 0x1d1c28e8dfd13a2) (w 0x261a28ecc71043a 0x2d26fec4a90192 0x62413982ef03b2 0xf6c6fe81590586)))))))))) (q (q (q (q (q (q (w 0x224c10f84f50332 0x1aac3588061107e 0x379c1978a0312a6 0xc340f881e10626) (w 0x241478b2f0602 0x87427480310a3a 0x2f0c3a38c71048e 0x21b40328c88843f)) (q (w 0x378412384fd0e46 0x34e407682738e8a 0x13f609080d709d2 0x1dc28ec3130315) (w 0x31f2644c15902a6 0x1c844364c7d86a2 0x1d3c1ef8075078a 0x32243a2841f18fa))) (q (q (w 0x11b41a38469048e 0x48423884e91a72 0x34e4660800909fa 0x8742748031043e) (w 0x1d0a10fcc710e8e 0x87410f816d0626 0x7844a9421f98e2 0x3872436c30109fb)) (q (w 0x4fc63ec6750d56 0x321c1cc87ea9913 0x87c3ac47eb800e 0x1a46348832e843f) (w 0x1f141ef8cb71481 0x1dc31f87cd1b12 0x1ec42a08a490e5e 0x1d4406b87470f96)))) (q (q (q (w 0x12a45944de181da 0x91c3a18b0b1bf6 0x34e46f08de71c7e 0x1d1c274803101da) (w 0x35c1394de1843e 0xc46f080f30e9a 0x9ce0038747043a 0x12a42618b0b0e49)) (q (w 0x1c9639883950946 0x128c20b84a91515 0xcbc3e54a8b894e 0x1b9c35989311046) (w 0x128c25484f30dda 0x22c02687291992 0x1ca6018815900ee 0xf52411cbd90b8d))) (q (q (w 0xe5e03d83970b66 0x1d9c1ef81011de1 0x130c54c87c509e2 0x383c25186870952) (w 0x18f43e687d10732 0x1dec524872f0c7e 0x383c31e87d08d0f 0x150434384770ea2)) (q (w 0x1d42343c7cb0f62 0xd1c4d584f1161a 0xf446f984170952 0x1ec1cb8daf0946) (w 0x2c2c3b44397872a 0xe6425184a90986 0xe5c3d9863f0fba 0x208c1ed83df0e4a))))) (q (q (q (q (w 0xe5e2a082471492 0x11a4236842716a5 0x11c423b87510e4b 0x280a1cbc747072e) (w 0x3d443ed47678952 0x128c1c1839516a7 0x38125ecc2470ece 0x11dc3a88469084e)) (q (w 0x1ee43c18bd908e2 0x9cc3948687072e 0x87c3a3821d0062 0x23a44ef872284e7) (w 0x9cc0ad874d02de 0x2f9447442738062 0x22343c15b072f 0x11c423b87511796))) (q (q (w 0x4a46fd47299e6a 0x4a6004874f1e6a 0x2f661c985b314c5 0x4a26f0c5151be6) (w 0x1504123882307be 0x87c3aa87290e8e 0x22094cc7104e6 0x9cc094815b072e)) (q (w 0x3bbc3bd41298062 0x35c644874484e7 0x18fc6908738872f 0x2c2394cf870e62) (w 0x1ca4164896f03a2 0xb341ed83df072e 0x150441c8a491046 0x46c023824701f6)))) (q (q (q (w 0x1d1c10f874d0092 0x1f6a023c1290062 0x19d46c4814100ea 0x127440286ab084e) (w 0x1e0c3b3863d065e 0x3ec02387b91d2a 0x12408d8051048e 0xc43a3821f0e9a)) (q (w 0x2f9c4b940478252 0x3cd46fd81a5084e 0x1d4439280d70e8a 0x46c023847108ee) (w 0x87410f812900a2 0x11dc2348750808f 0x206442741a588e2 0x17dc28685130bfa))) (q (q (w 0x1ab20e8cde10bf6 0x2c2c19784ad0546 0x7443d987690c7a 0x150409180cb019a) (w 0xf941f389091642 0x150441183db07be 0x2d4a0e8c2470c86 0x307c42587830706)) (q (w 0x3a543b380cd022e 0x1d1c12381d10012 0x25844d381a483a3 0x4a43a6804703a2) (w 0x11e018821d043e 0x1d820e8c1090e85 0x1d820e8c1d10222 0x7445938009021a)))))) (q (q (q (q (w 0x11c0ad816d02ce 0x1d6401881290e9a 0x372431d87cc808f 0x14540cb87d1034e) (w 0x4360fa83010522 0x4a66e481a71305 0x94c11880790e45 0x7460fa832f0476)) (q (w 0xe3c20f85a312c9 0x12a43f584a30942 0x224c27a841308ee 0x3b041ef81d10d62) (w 0x4a44c181a7149e 0xc441488515021a 0xc40fa8301061a 0x18fc6a287cc821b))) (q (q (w 0x158c68641298f62 0x1bbc0d0824d0a3e 0xb6416b86590d16 0x188c32a80010cbe) (w 0x209c4988837108a 0x150437186e70dca 0x7460fc8e308343 0x11c10e810d0a85)) (q (w 0xf7c52887da821b 0x16ec1ec421f87b6 0xb6621085f68547 0x332a094c1210251) (w 0x3bfa1cbc5bb0b6a 0x3640d084f507be 0x16d41cb8f0301be 0xe5e10d84e90b76)))) (q (q (q (w 0x65c0d082571db5 0x332c30e80df01b2 0xacc2898f031be6 0x170a0d0c21b09d2) (w 0x371c2c3850d187a 0x6640d381a10b02 0x284c11c86570476 0x15041598751072e)) (q (w 0x2a7c06b8f468343 0x16d47818df3084e 0x46c02886530b76 0xe5e08680470242) (w 0xe5c3a884770341 0x1c01881290236 0x13c0248051006e 0x874023810d0242))) (q (q (w 0x161c11d86c48253 0x87c2da85811426 0x48409487cb1d2a 0x1c0868051009e) (w 0xc02086c0470062 0x2dca094c1f7051e 0x68651580c91a86 0x87e3e6863b0fa1)) (w 0x6841cbcc3f0ead 0x4a418685130622 0x7cb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216055242899462),(6,145141507874825),(9,827042477460455760500823244872),(11,846849518089030855946956030024),(21,1080987069898670224),(24,136354341593271),(35,5030631862445897054135172799078497),(47,106115153797167),(66,932332544577454225),(78,927837191354318991),(79,117659959279767),(95,6937411062853300203674309803769935),(97,549711876184927797274760921228),(105,4206335084793312657414),(122,129207717478605),(124,129206576603334),(131,8191178615430451536019),(134,337599989490948412762666676904699586420768),(147,47189460052425859838996917693020610586),(148,8670811988390866796691),(174,1008893188419747873),(181,85771571437601),(199,19646963250823612227272719),(208,601707170301409581416318337171),(210,8191300207120281772121),(221,71939609680754869359984774),(222,1035929631336022183),(227,1040450275608510671),(232,1071985919098478731),(241,133054732910670),(254,71939794188743396533059756),(255,869295344739156113),(258,4612122915974116999197),(260,71939720181062681064751242),(262,130304208887976),(268,130302598029450),(270,5111781310923742174502445749575777),(271,133056612008000),(288,999914579554689183),(290,2914878323463230324753),(307,7121285486199533084817),(313,7084261378814009409569),(314,72542670448848202592682128),(315,1080969475564880016),(316,9187577558973267247304),(319,17833685210871661313736710),(322,34456525915544701768908806),(336,1058448728716075162),(337,8191286724913870004366),(360,1842038771873669164),(362,129206576603151),(364,1099011914171326642),(373,136352328261814),(374,11806208971939372072977),(409,106114751733806),(414,216059672625224),(421,16040910894),(422,76473708765686172778922184),(423,139103053611165),(428,8191327264457543041159),(430,8781618568468245332103),(452,8670969627573977489550),(459,1982698),(464,8670811988390934077609),(466,1094503917571096746),(476,67707483638684205618266255),(477,133605160050823),(484,72241509049238551336198351),(488,936862535504150670),(489,1085495067505451184),(498,76473044435172949071446163),(503,116562259992721),(513,9335138000213970198737),(515,1004403328727646255),(520,1008923428546789520),(521,12987016787981905813536),(525,12618090908207934595091),(530,999920077850755219),(540,931043344219167655751412285492),(541,1058448728715903115),(547,9187577550176570228920),(557,9187577560622870315190),(560,8228225224865152647302),(569,1085496717980573866),(597,71939646596776410427867342),(599,9298240007917839073450),(606,14832697501),(608,76171182144862937690120394),(610,76473524289237686672859340),(615,139104060383445),(616,9335169527061367455961),(638,6309079233575879180302),(647,1008928376214077536),(654,9335061413179231051920),(659,133606300901530),(662,1094503916496961675),(664,8781708621766947119243),(673,14899691695),(674,33853797224871843798024232),(682,8855473044873370263623),(686,74962293218737005958660295),(687,74962256325246109491724454),(697,130305953980587),(703,1062978719843737770),(708,15938549891768062181424),(712,623997044324505297010300420268),(716,12987070831177165439005),(719,9187564047073665196177),(722,1135013221251162159),(736,13245271208861257801798),(740,963870385950048399),(742,130307833077937),(743,70428415436174596618125454),(750,931039112868091513011654033446),(752,4316799350066922192914),(754,70729023428980979499384970),(767,1058467972988395667),(777,74962440810696296556298390),(778,9298262511619103187123),(779,1117027411990945979),(800,1837536825339363386),(802,37783396393906147640672288),(810,213856219643910),(811,589328980125787104889837568134),(812,213308745809960),(813,128657893621819),(814,222652312666118),(815,224851335921670),(816,13208337187768711438383),(817,4340945734233459909459250740641806),(818,3023169),(819,3514655),(820,3547439),(822,3350797),(823,3514641),(824,3547409),(825,3416349),(826,3383583),(830,9187573042176412975271),(831,594281947880267333963476230187),(832,3187015),(833,8191075032088662122631),(834,213310893555784),(835,67102467362579627733950497),(836,8191345274454851862662),(839,162183602864200),(840,2398292928205697630240),(842,3481903),(844,34155991687194967395319822),(845,8191142586633432547467),(846,55500299371676765250809424672625123375),(847,3383607),(848,16624574905800796888285198),(851,3547447),(852,136355885244595),(857,3547457),(858,222656742391880),(859,1139547611231617208),(860,1058442130840871051),(861,1035943925054292115),(862,224306009833544),(863,9003105611335123452051),(865,111225344855148633803726895),(866,4169450593402942259232),(868,3023183),(870,8781492448984833335435),(871,3514703),(873,3187027),(875,3383639),(876,14508844000472858901004302),(878,3514711),(880,8781686130709462900941),(884,299615645461932316529529192465),(885,238048629948448),(888,3023207),(889,3449191),(890,1400676665629884454),(893,8191327264458147061898),(896,1139544862318485724),(897,3481935),(898,626471110608446183661609631883),(903,1896081971361808440),(904,123158255820847),(905,36574286156398625823326246),(908,626472622171621152804904214728),(909,279803768724178316658479456278),(910,133605831123122),(911,24181431311140196295327758),(912,3383631),(921,5030631860934739919246071394730128),(925,2064499),(949,999917878961954963),(952,623997043660219823634446098591),(959,9187564043225643098295),(967,6715398548333900587023),(968,76171477315288311585497263),(969,26296202859679909463449614),(970,8264925050529462878257),(971,1080969473349263407),(972,76168193357941247314985006),(976,15772401742),(989,2064626),(991,16913416378),(1003,616566986015765835073273209015),(1011,1139534415682732192),(1030,16242262141),(1032,16913350842),(1037,16913416426),(1039,14832836817),(1040,8781650092016033931406),(1041,34155991763778153507848224),(1042,11142049619144025038865),(1043,3383655),(1044,2629919),(1045,1445673074652561430),(1046,131953878524016),(1047,9150621011627119288416),(1048,36574286156372784414244886),(1049,132505379938511),(1050,1292568830941724704),(1051,3449209),(1052,299615645461891771489036132384),(1053,1117015867454554321),(1054,1094503917571219657),(1055,3383599),(1056,36574286124867380446691360),(1057,36574286124865180886564896),(1058,13872496542763753201752),(1059,2892063),(1060,279803768576604364068803043350),(1061,129207381934287),(1062,36573843430029008950460454),(1063,36574286196931022469922886),(1064,3481959),(1065,100617260703894),(1066,119311240405195),(1067,71939277598836844201033870),(1068,139100771680424),(1069,7140032177226189398194071995605024),(1070,3547423),(1071,111526358554691710335696904),(1072,1058448728514674830),(1073,11142297321521979711530),(1074,11806425149669892284448),(1075,1292558934397468686),(1076,71939572589095693147291782),(1077,1008911880251637793),(1078,463043377573595008880301309966),(1079,1094477525801844870),(1080,1013406134097330321),(1081,968374535870169230),(1082,11437526296992653131814),(1083,9298276039463032791218),(1084,8191349782456284356758),(1085,14508844018487257410519054),(1086,837771247731761298),(1087,220455571390504),(1088,995401079087431744),(1089,1139543212648366288),(1090,914316493377355804),(1091,123709823385754),(1092,1139547611231568050),(1093,1445673074652528654),(1094,2398292919958622093326),(1095,842269349062525062),(1096,8191286710067912761498),(1097,3514721),(1098,2892097),(1099,1085473625350676640),(1100,8892344075504450085024),(1101,255041945181199821217651351566),(1102,139101174333608),(1103,100949475365906288218857486),(1104,3449143),(1105,1292586425543950368),(1106,1013428677173059743),(1107,123709890896079),(1108,1139534415280070816),(1109,1040449725382910154),(1110,139103322218696),(1111,139102114128026),(1112,133605160050886),(1113,133604823875718),(1114,139103321718938),(1115,1445681871819423758),(1116,8486430102296889712670),(1117,123709286916303),(1118,87421577478278),(1119,4464634531777360625696),(1120,2629943),(1121,2810167),(1122,1292563883072208918),(1123,9335065930524431892640),(1124,3449175),(1125,2810143),(1126,26599578080260235488083990),(1127,2547999),(1128,569519520206555583657253429382),(1129,1292563332980850710),(1130,74962293218737005958398120),(1131,1040432131183337622),(1132,16980353224),(1133,9150593984536427307062),(1134,2892119),(1135,9150593972441799458873),(1136,106114953126063),(1137,1589797059895279630),(1138,194068164771872),(1139,999901932284985486),(1140,105563720261665),(1141,102815008776326),(1142,8265105217604838694970),(1143,8191142586083341156491),(1144,8191196638075298168971),(1145,1062978718233223343),(1146,932341340804694166),(1147,14899863727),(1148,98416693690502),(1149,102816619585650),(1150,1139547611231699122),(1151,842273747645841542),(1152,1094504467595583658),(1153,2398292928205429145614),(1154,15503990991),(1155,118208238706835),(1157,86871888756769),(1158,1589814654229069838),(1159,76473745654665222811222200),(1160,1508763056686546982),(1161,1139547611231748312),(1162,2744607),(1163,34155069304946488477171729),(1164,133056611729438),(1165,1085494517078286505),(1166,139101174399144),(1167,4827763193918320733557128191672454),(1168,1040437629077037231),(1169,120960373612683),(1170,1044962120432017583),(1171,1040432130981970062),(1172,13208413754460270542886),(1173,19647110820264355939139598),(1174,8781519474430888452238),(1175,134156727894231),(1176,3481969),(1177,130857655943341),(1178,1135039063399211180),(1179,1071984816164249742),(1180,8634076141075893010570),(1181,932332543839166602),(1182,71939277589826895831220359),(1183,113810124980367),(1184,76171108123671971014869134),(1185,968361341193633926),(1186,118208171532426),(1187,101716906614955),(1188,71937986182618902122774670),(1189,73450877460088965743984778),(1190,8633918497494601515146),(1191,138555110105300),(1192,113810124955694),(1193,2398292928205697581070),(1194,100615985488010),(1195,71939277558301695017074823),(1196,136352327213111),(1197,999920077649698975),(1198,133053122240658),(1199,8966117537701803770003),(1200,85222285721734),(1201,108202661326189092844003375),(1202,9335169527061367455956),(1203,129206509420686),(1204,8781708649256885764235),(1205,1139543212648317098),(1206,7084261359569871495198),(1207,1035925232752582790),(1208,96217938935951),(1209,1139532765609935048),(1210,999917328333758611),(1211,8191322753710150467718),(1212,109411541598346),(1213,1053955573241077907),(1214,869295344000442415),(1215,2398328961401299927062),(1216,139100771745960),(1217,16980074664),(1218,8264852992934283698191),(1219,999920077649698963),(1220,139104060407989),(1221,130853629173902),(1222,1071952929991499918),(1223,102266796662930),(1224,1103514963975757970),(1225,8892330556458223648903),(1226,8781438401940410212494),(1227,1085497268072161446),(1228,102816283967647),(1229,12322934001327489499150),(1230,1013416029702013078),(1231,8302034753797106557088),(1232,1085491220020134095),(1233,9298276039463032750258),(1234,69521425950599287017750662),(1236,1013428127551529110),(1237,133605092835482),(1238,623996742166801316111747072139),(1239,1040449725315760270),(1240,827016490278240978391219650574),(1241,8191349782456284315798),(1242,8929296117045168758982),(1243,134704738697353),(1244,123709622509772),(1245,864793395117564060),(1246,34156139369260889183813712),(1247,136904298930380),(1248,136352328261805),(1249,623997044361407791259610415304),(1250,15101305032),(1251,1121515066820534441),(1252,16175128798),(1253,842260551895761030),(1254,9335151511563212128460),(1255,1085491219147604166),(1256,73450729886136376067539078),(1257,8486326530506415587462),(1258,8892199938872944361518),(1259,16040878255),(1260,16645005533),(1261,1099011915781652655),(1262,132506252378321),(1263,8191075032088930558091),(1264,8539496118570289373311757392994342),(1265,1094477526070509718),(1266,36574286156395326617550880),(1267,9150598492536249622688),(1268,1013426478418329745),(1269,8818557098109831831712),(1270,1094477526070542490),(1271,16175194339),(1272,1013431976714641568),(1273,8892402627248079315142),(1274,126447528566823),(1275,1121530462131003561),(1276,1013397337668722827),(1277,1103503417626951836),(1278,954875282531164297),(1279,963886330949066886),(1280,977398780709625990),(1281,3579082729848245190688),(1282,12987016787981636993041),(1283,12416549031),(1284,1094496769738989718),(1285,1139539913240846490),(1286,76171219038350535755956428),(1287,1094498969164882074),(1288,91819019985034),(1290,1058469621786099919),(1291,136905573990569),(1292,999917328870744214),(1293,1400655221998616608),(1294,1292581477406097430),(1295,26599578134303431016529942),(1296,8855513642148988043403),(1297,1135043461982658740),(1298,1292586425544015904),(1299,122059885224090),(1300,806231205188165770),(1301,1094498968359362743),(1302,8302034753246612430993),(1303,1071983718934585510),(1304,8634076146573720010956),(1305,16926990841650492131688462),(1306,15906275496),(1307,1040432130444902538),(1308,72543851211628798608523421),(1309,8670992147220174094495),(1310,131955220553809),(1311,1544788004408262688),(1312,29319698144468883111936022),(1313,1053955576194228395),(1314,71938207521027039251513483),(1315,29319698112917294823981078),(1317,599230989282822655898690420896),(1318,8486430117690052501562),(1321,1139541563380875469),(1322,87971601817742),(1323,29319698112943136233275424),(1324,26296202859679909463449626),(1325,7600923311624432263215),(1326,13577312604388730871887),(1327,26599578080272879938953242),(1328,8966176068551893532811),(1329,71939757254709658328088714),(1330,6825840306605026451488),(1331,16040452174),(1332,9187577559523492823249),(1333,279805884750272098667825020966),(1334,194068164837408),(1335,999886538786586657),(1336,999917878962176135),(1337,8781708647057929658503),(1338,62870636635062723996123271),(1339,69521425955105635693084872),(1340,589328980125787105439929417928),(1341,7600923328665922953231),(1342,1121520017039089872),(1343,8486331036855090659496),(1344,5030594721826793206153856572547272),(1345,10551929453568162258970),(1346,75264487744112722557165768),(1347,13208413754460270772294),(1348,824256049930616982),(1349,549706433878633453079281008662),(1350,138554170409056),(1351,1094498966614499475),(1352,9187550532427432263849),(1353,8781690634856899731625),(1354,1121529913046130869),(1355,16175161566),(1356,7600923336362504347663),(1357,1121530463808970968),(1358,1139547611231781084),(1360,1080992019110232231),(1361,1121529911972389045),(1362,100957481266335730660638790),(1363,29319845722928921377816598),(1364,9298276039463033012434),(1365,75264118786712700272099528),(1366,1121528814004240556),(1367,29319845686895725909377038),(1368,9298280515572252205233),(1369,999914579554689163),(1370,11437373169657520209951),(1371,74962293209729256948105416),(1372,139104530301141),(1373,3579082729848245256224),(1374,207262304370720),(1375,4464580488581832179744),(1376,1139544312227045589),(1377,1085473625149415592),(1378,132503232192657),(1379,1013431976244936864),(1380,9298240006267967496396),(1381,8191160601031942029459),(1382,1139544861982859464),(1383,100949475365906288218857546),(1384,98416425255046),(1385,118208171499662),(1386,827009236169709322316370542671),(1387,101167352135815),(1388,1121530462130938039),(1389,968361341395058830),(1390,8892344075504718160017),(1391,1013431975707648145),(1392,1053937981860438159),(1393,175933739245600),(1394,4888650045273050160963861810184224),(1395,128652525150224),(1396,824246153117843594),(1397,8486331036855090684078),(1398,34156139369251542462447686),(1399,1071985919097937995),(1400,1139544862318362829),(1401,8929066404873044705419),(1402,999917878961037335),(1403,188570606698528),(1404,129207381917903),(1405,15772401871),(1406,15772426447),(1407,12416549032),(1408,76473745650166570851860680),(1409,1139547610761756872),(1410,122060555313227),(1411,34155991687204313848217632),(1412,138554169753616),(1414,1589819052812550214),(1415,1085498367919333575),(1416,1085498367919333552),(1417,55012618834602977764950150),(1418,1139544311555875029),(1419,123624987840968476690931730),(1420,103375628089503363965288518),(1421,12987588805058301231136),(1422,1094475326778867880),(1423,116008611299462),(1425,132506923581645),(1426,74961665957369359715942550),(1427,569519520206555583657253355654),(1428,1058467972987961483),(1429,1058467972988231819),(1430,1071983720075436198),(1431,76473192009122789901680778),(1432,1139544311220289714),(1433,8929066404872709161106),(1434,76473450479736795956920521),(1435,29319845686869884500394006),(1436,1139543212648243401),(1437,8929224051753341321418),(1438,1090000317541171405),(1439,9187564022332707479729),(1440,1085491220020125856),(1441,12618036865563303231567),(1442,106115422912680),(1443,968384434159108234),(1444,70730351792729715171868810),(1445,599233709365916787164931801292),(1446,1094477526137757862),(1447,70729761424860112020193434),(1448,968361341193699466),(1450,129206508961863),(1451,15772475614),(1452,132505379938449),(1453,136903762043084),(1454,76473229078266168074403995),(1455,8892389116998885998797),(1456,133055940870240),(1457,1094496770006950035),(1458,626472924366146514227314466984),(1459,102814740201606),(1460,1099011913835569335),(1461,1090000867967975594),(1462,9335142501614372888763),(1463,1135044011537080521),(1464,181970382438406),(1466,1121529912375042229),(1467,16443654365),(1468,9334894772295631700122),(1469,1121523865061089449),(1470,1121523315305275561),(1471,1121523865061040297),(1472,9335174030111171870889),(1473,1139547611365474472),(1474,72846562281873423809978566),(1475,9335137998015416770772),(1476,842273747646120104),(1477,8523238036351483216022),(1478,9335174031209408135340),(1479,133605830877331),(1480,1139547611231781064),(1481,130307027779789),(1482,1139547611231625431),(1483,842272098110234792),(1484,70730277960717424059957386),(1485,123159866687693),(1486,3911052058430999183366),(1487,999914029798981786),(1488,1121529911972421813),(1489,73450729886136926427529384),(1490,4503148070961457565695330304663585),(1491,76473745663680668939780273),(1492,129207180632271),(1493,1089994819244777677),(1494,9335174029561080512725),(1495,134704336044232),(1496,113809252556943),(1497,9187564044322335940742),(1498,134705946730703),(1499,1121530462131069129),(1500,1121530463204868153),(1501,1589832798117167152),(1502,6899906540717217251495),(1503,10551929453568162258958),(1504,102814740267142),(1505,12550627462),(1506,932356736786423954),(1507,121510599155912),(1508,1094503914618151051),(1509,8966117537701804040339),(1510,1121529913046376658),(1511,1094496768799236243),(1512,1139543212648243404),(1513,8781582533071002132619),(1514,1094477525197996179),(1515,8302034753246746378385),(1516,8670987641971212140682),(1517,34156139369260888915304480),(1518,12987052816778589241376),(1519,1040450275608486035),(1520,9335169527061703000269),(1521,130306356682952),(1522,8191178615430451511443),(1523,1094493471136932041),(1524,9335174031760506552529),(1525,9335174021314206367904),(1526,1121520016837714127),(1527,626472924403076050965243756749),(1528,9298280542512569057464),(1529,106115422847144),(1530,1135041812513890484),(1531,76171514204269011489185972),(1532,133053390389264),(1533,116009685147786),(1534,68613440138143526198296711),(1535,1085464278964977830),(1536,8781713157803979694219),(1537,102266796220470),(1538,1445681871819456526),(1539,1842004685268148230),(1540,71939757259213806973010062),(1541,123709890822301),(1542,102816485294234),(1543,133605831155925),(1544,8781442908838572466311),(1545,8781695141206178521257),(1546,12953387165),(1547,1094503917571219669),(1548,8892402596458196713614),(1549,69520872399639044158505094),(1550,8781546491630270398599),(1551,122060556288147),(1552,123157785583712),(1553,614086269754247219197479911584),(1554,1117027412326662344),(1555,34155733468823776722681870),(1556,127243907148985244444270679),(1557,1121529913046163637),(1558,869295894964723857),(1559,1040428282691272873),(1560,12953542824),(1561,1085498367919390893),(1562,9335092949373081411738),(1563,1008906933858443360),(1564,138554572169328),(1565,1139532765609918618),(1568,8265082710607321956496),(1569,999918428382363802),(1570,116009148244110),(1571,1135012671227527324),(1572,1135012671227568284),(1573,6899906535768877908119),(1574,8966135548799832473746),(1575,71939720181062681064857742),(1576,133605831139506),(1577,8966135551548611543186),(1578,7932942225441410891910),(1579,100949475365900790123339790),(1580,1040432681274695830),(1581,1441187618107924497),(1582,1135039063399309484),(1583,968376734960574611),(1584,1071970524324905102),(1585,87971601719435),(1586,1040449725651321031),(1587,1071985919098740906),(1588,599232499111764944048062873734),(1589,8855274904080005603375),(1590,1445686270402904102),(1591,175934745804832),(1593,138554573168844),(1594,1523827),(1595,1071983720074961031),(1596,1040449725516693654),(1597,8523395679932774949014),(1598,1292595219824762912),(1599,1925327),(1600,139101778206877),(1601,117659959222411),(1602,9150666047630171045977),(1603,599230082293228958457462407307),(1604,34154552692529633180205078),(1605,8191178614880360054922),(1606,13873054991866326212696),(1607,828762947891486858),(1608,1089992620221554834),(1609,16175055055),(1610,8486511180284925698087),(1611,9335146998065966678170),(1612,68010268703105896915665053),(1613,1049465171377447046),(1614,1035947225669755014),(1615,9335174031210079281335),(1616,9335174031210683580598),(1617,1071985919098724522),(1618,927828394320977935),(1619,12322888959833724805134),(1620,102816283992218),(1621,13577312602188029493265),(1622,1139543212648366256),(1623,12617969311018801094687),(1624,129207717437594),(1625,71939609680763667063554182),(1626,8966189605742276296870),(1627,8486466149785069477952),(1628,8966189605742343676070),(1629,8781708627814932406441),(1630,1589827849979445286),(1631,139104597278893),(1632,69521167570066619963170950),(1633,9335124487216131694765),(1634,1139539913509036205),(1635,833262149740863630),(1636,1080977169931051089),(1638,8892402627797768110256),(1639,100949106403997718168330257),(1640,968374537145409671),(1641,8191322730618527391891),(1642,601708380518645410685210747014),(1643,8191322738864864575623),(1644,9187478466036227449016),(1645,7932816108707785031814),(1646,1067476821309317323),(1647,1089998668676251814),(1648,968383331963191431),(1649,106114953125934),(1650,9150593984536695742522),(1651,7600878270131204579382),(1652,435806883542358030672054009992),(1653,8781708649256550097071),(1654,1022418831984132266),(1655,1121502421899878560),(1656,67103352950441142543171730),(1657,8781442908838773792903),(1658,6494042137350181625991),(1659,788223404620783751),(1660,123709286916241),(1661,1067481219825541326),(1662,1071953480082710663),(1663,1004399485672153223),(1664,8228076619823022727334),(1665,1085466478122492072),(1666,1080992019110371495),(1667,9187577558973266985127),(1668,623997044361407791257462669479),(1669,1058467972987986059),(1670,13577348635934797389872),(1671,1139543212648267957),(1672,136905372786861),(1673,8634089657372602122444),(1674,138553364791471),(1675,8892344075504718643412),(1676,9298167937122211668057),(1677,999920077649698973),(1678,9187550532427431927977),(1679,129206240559238),(1680,129206576603278),(1681,15503966415),(1682,138550948642846),(1683,106115020079134),(1684,1121523865061171383),(1685,123153423212631),(1686,136354474958935),(1687,128657894359136),(1688,869295345141883040),(1689,138553364791342),(1690,134704335896755),(1691,1080981022584717456),(1692,136354475982937),(1693,1103483076057931942),(1694,70428415494743934782554318),(1695,1071953480082833547),(1696,8929061902373466046630),(1697,824257699600760999),(1698,15772401839),(1699,837756402579759239),(1700,122056126210131),(1701,86871083065377),(1702,15503966383),(1703,123705796829338),(1704,68010268698602847581364384),(1705,8302034750498034778272),(1706,7600878300365559554063),(1707,12987016787981637378080),(1708,1071985917823238286),(1709,1089973376754573478),(1710,871584749912597875665628561425),(1711,9187577550725185020087),(1712,108202698242195238399959087),(1713,123158255820974),(1714,9298194954321929101383),(1715,101167351849095),(1716,1094475325906346131),(1717,7121168378859754864656),(1718,9298276032309361516649),(1719,9335146978823103701131),(1720,74961702850856957110714528),(1721,1949855),(1722,72543851211627149206864016),(1723,129207381909585),(1724,9003105614086855344295),(1725,6789226074074862731402),(1726,136904768422069),(1727,8265069165717538734161),(1728,8191291231260732743815),(1729,76171514204269011489185942),(1730,76171182144862937689718954),(1731,9150639029324163661929),(1732,71032878404550149320851595),(1733,8634098665670831399066),(1734,601708380518649919236868784328),(1735,8892389086209204658342),(1736,15637487750),(1737,123709823729818),(1738,72846562340433964538658987),(1739,15973753047),(1740,8966131051799221182624),(1741,128652524609552),(1742,1949911),(1743,1013431426757615773),(1744,601709891971112878947761242312),(1745,106115422953655),(1746,8929093428670369226921),(1747,1135041812513841332),(1748,8929151952371149840465),(1749,5111783788315420822729688700616904),(1750,15101190319),(1751,115462614106266),(1752,86867257516055),(1753,1058467972317143179),(1754,15680295474736128458800),(1755,6899906535768945041562),(1756,896317493198766215),(1757,1094477526137757831),(1758,6899911046515666509959),(1759,75263934283211826116313222),(1760,8006783231187345358982),(1761,1040432681274704047),(1762,136903225057464),(1764,8670987630975357599883),(1765,8929264569304701395113),(1766,8782877617357913024862267493269518),(1767,1094496770007425226),(1768,1040432681274720431),(1769,4929207435329514336233676187443334),(1770,1040437629345521831),(1771,13208413754460270772262),(1772,9187568552321285021865),(1773,968375087236694151),(1774,8671010152272834715817),(1775,8781492448984833540251),(1777,15973671119),(1778,9298280542513306992820),(1780,1094498966815826101),(1781,133605092581515),(1782,16040878126),(1783,100617260720278),(1784,8486430115490425069607),(1785,16242262202),(1786,100061396852759),(1787,1139547611231748280),(1788,1916987),(1789,1917114),(1791,139104932995265),(1792,16175194158),(1793,15704998003),(1795,117651435413527),(1796,117659958239255),(1797,255032272593907155633241767950),(1798,9150620988537844391975),(1799,133605092442262),(1800,12322780866295170981919),(1801,133605092892873),(1802,100949106358957323512569887),(1803,11437373169657520111647),(1804,1139544311555645621),(1805,8191075032088930541703),(1806,1441214007527989280),(1807,11437247068317056942099),(1808,1121502422369714342),(1809,8265069139324829949967),(1810,8191327264458147258515),(1811,1076485117055426698),(1812,932338592696614958),(1813,8781442908838773768327),(1814,1917053),(1815,1013416029702013070),(1817,614090803816416128956676489358),(1818,1094496770007195795),(1819,8191142586633432547473),(1821,69823805015486530030190735),(1822,9298163401634934923350),(1823,999886538987937931),(1824,8781650092566124830859),(1825,134156727500947),(1826,1121530463808970936),(1827,8302034751044568981649),(1828,1949903),(1829,13577312602188029632529),(1830,1396207697397170198),(1831,123708011421850),(1832,16175055023),(1833,792729753094307879),(1834,1121529912375124149),(1835,9335137998015349260457),(1836,15237276345301798739990),(1837,123709823795354),(1838,9187564047074537840816),(1839,1139543212648267893),(1841,136904298963161),(1842,1396217593001820182),(1843,9187491980683265704093),(1844,9335174032310597722319),(1845,9335174031210683621558),(1846,1085495617529675945),(1847,1139543212648169648),(1848,1013430876330533009),(1849,9335065933273479315616),(1850,73753441132027985081565363),(1851,1292559484488859662),(1853,601710798849972047855851192454),(1854,623997044361407791257462661287),(1855,76473745654671270997672136),(1856,9335147005214604058805),(1857,1085494517279621265),(1858,12282405030),(1860,75264524651099022461124785),(1861,9150404801458388541468),(1862,76169411027718040785748122),(1863,14206428078128464511811598),(1864,51683312953622706023219214),(1866,128658297012326),(1867,19646815667855576958943249),(1868,15975272211238770434074),(1869,128657893859424),(1870,14314966166514163875880),(1871,9187573052623585460403),(1872,9187451442788792991913),(1873,1292624905967648790),(1874,9187550532425552830630),(1875,138550679789622),(1876,9298262516566905512115),(1877,1121529362955043000),(1878,1049461873044013268),(1879,9187564047073396727953),(1880,8781492448434943303822),(1882,136351656190009),(1883,117659959279639),(1884,1135040161904246923),(1885,10551893420373096783894),(1886,9335169524304802873450),(1887,35365286342613526883942406),(1889,279803768724178326555694850080),(1890,1585388571379499040),(1892,6491118844266153468700924303376398),(1893,1121528813870317752),(1894,8191286701271417012363),(1895,1058470172212813997),(1896,138554572750960),(1898,9335174016363987919017),(1899,623997043402050974995499638963),(1900,14965915678),(1902,626472924476808986263375249577),(1903,8634098644228005576842),(1904,1022572930636008767783925579855),(1905,138554573144176),(1906,9150512902143969075257),(1908,9335174031760842121447),(1909,626472924366146531820909822121),(1910,1121529913448792245),(1913,569519521387309359251695526038),(1914,7600761173241753772063),(1915,10551803340134145040398),(1916,138552827920470),(1919,128656686399566),(1920,136355146842232),(1921,128655343992862),(1922,7600896314764337471503),(1923,133605830860978),(1924,16309305525),(1925,138555109621880),(1927,16912957547),(1928,128655344189494),(1930,138554169868318),(1931,120960373178443),(1932,8855364976073895190575),(1934,138553499009120),(1935,105559626096671),(1936,86867928686625),(1937,9335174024610325127337),(1939,86871888371745),(1940,1523837),(1941,2064570),(1942,131957100331120),(1943,76473450479738993033724076),(1944,9298086840441269624910),(1946,1982650),(1947,113252852031503),(1948,2064618),(1951,1121502421430018193),(1952,8965959893569615552647),(1953,16913014941),(1957,138552827338838),(1958,623994928593626992872120828109),(1959,138554707411056),(1963,1067475172243120282),(1964,138554707419358),(1965,76473745663680668939780263),(1966,8523395679932774998166),(1967,8781708649256550097035),(1972,119310837670039),(1973,5111783787408652625982233968566452),(1974,111225640025575111036100625),(1975,1917043),(1976,138554640154810),(1979,8191178615430451437703),(1980,8191178615430451536017),(1981,8855491124152126521518),(1983,999899733328912531),(1986,599230082293161386320573096075),(1988,599233709365889761165228261514)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2546780,get4 s2546780 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2546780 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf9e2898b8f1be5 0x161c5fc83e91379 0x195c2be84a9010e 0x14542da8393183e) (w 0x2f6c5778a56895b 0x12b40f183df0692 0xf9a0f1c5b50a2a 0x87400483e51a8a)) (q (w 0x1c4a10ec10d008e 0x17f40cc82cd0a1a 0x17dc16582c70bf6 0x37cc0f1875087cb) (w 0x78c63f89a483c7 0x6942a083e51be6 0xb1c2fe8a6483c7 0x1ee431e88050bee))) (q (q (w 0x47c0d281e30f96 0x2406580c5019a 0x11c018810d043a 0x5b40b38760821b) (w 0x130c25041a584e6 0x56c34d88e883c7 0xc4343421d8012 0x4340238031043a)) (q (w 0x4240b68742843b 0xf9647482738e9a 0x56c00480c51749 0x43410e83e587ca) (w 0xc44748031008e 0x11e3ae8759021a 0x1dca086c08910e5 0x4a4004421d8986)))) (q (q (q (w 0x12b638c83448253 0x8ca2aec58f0ab9 0x16bc12f8563834e 0x25ac1058f2e8b47) (w 0x1c1cc8c868c3b 0x1a2e4c581968d0f 0x22377c6bb18d1 0x32dc3e24713935a)) (q (w 0x2a5c3828b2e8e33 0x2a5c1cb47258522 0x10b43894729808e 0x1c4e28988111552) (w 0x1c4c02387251bf5 0x39442898729141e 0x20cc1e74713808e 0x359431c8a4c8e4b))) (q (q (w 0x11c54b87128e63 0x32c06685fa8e27 0x1d9e5e087128ec3 0x13c420b84a90939) (w 0x19d446486e308a6 0x3c0c03a81410cf2 0x2407d80510236 0x16b474a8eff0692)) (q (w 0x194c23b8713008e 0x1d9e3b387470ea2 0x1d9c2138a2b1bf5 0x1c4c39485130ec2) (w 0x11a389c0471ca2 0x1f92389c713152e 0x349478280750c72 0x5be0b787228e53))))) (q (q (q (q (w 0x240ad874d13be 0xc4474815b17ca 0x9cc59347678e26 0x1d9c474815b0062) (w 0x23a2139c7130062 0x1c4c018876707ca 0xfec720427384e6 0x5d40ab43e58b5a)) (q (w 0x1d9e1c389be8e27 0xc823e8c8af1601 0x2b323f5cc8f1382 0x3b3240cc33f0b2a) (w 0x7d418049098236 0x26b62ab8b7a934f 0x273216cc60905b1 0x48464349bd9322))) (q (q (w 0xe3c24e49df800e 0x109608b84249427 0x128a524cb6f081d 0x612526c38f0242) (w 0xd92527c5d904e2 0x91c45b436586ee 0x10a44c348b790ca 0x284e5098a3094a3)) (q (w 0x299651883990939 0x12044dc83b309a1 0x2bbe67c8184953f 0x1d1a585c41f1175) (w 0xe1c4dc4b2183ee 0x2d4e1ca89de964f 0xfae1f584c51175 0x36ac13c4b6f87ee)))) (q (q (q (w 0x2e960b4872296e7 0x26e2341c0eb0d05 0x109c07a4be59962 0x2fe623d834d1372) (w 0x30f61a184231461 0x257a61fcc5f0011 0x2e943a1495f81ca 0x31c66418158974b)) (q (w 0x172594c11b1651 0x124c28142118422 0x319663288b0991f 0x119a665c1f51835) (w 0xea41cd446786e6 0x3ac0488ada9b57 0x371e1d9857c95b7 0x1e726f0c20b0b05))) (q (q (w 0x742364de792b2 0x91c3ac4dfd8042 0x38c603387409c0b 0x1f326a5cd4b0ea5) (w 0x1d4a71cc7f702ce 0x38e43c248e991d2 0x390612c87468f0b 0x2dea0b7c16f0ea5)) (q (w 0x58c3914e618aa6 0x3a1e0c08e669cf3 0x271e17389c719dd 0x1d1a299c5b90a65) (w 0x33443a34e938b6a 0x3b060af87429d67 0x25f4763cd450e8d 0x3b6e20285089da7)))))) (q (q (q (q (q (w 0x1f243b6815f0f01 0x16a458841a5834a 0x16a42564ee78b1e 0x1df41ef8786895b) (w 0xb5e16b86589ddf 0xc821acc0ef06b1 0x5bc3a646598326 0x2d1e5a3846c9de3)) (q (w 0x1e0a76dc1831db5 0x11fc4564efb950e 0x3c1675a83309dfb 0x9b46774f0d8e9a) (w 0x1d34760874499df 0x1dd40af87d49d83 0x1cdc0ce872a9e27 0x38967128cf09e37))) (q (q (w 0x2532608c1b71821 0x6ac7524f2590de 0x16e468e4ea58b72 0x3cbe44984129a3b) (w 0x2782799c1d70465 0x1d43a249e185a6 0x200c0ce87a89e77 0x1d4a7a2c2471e7b)) (q (w 0x231475d4f478826 0x10140bc8508918b 0x19c129892a9e93 0x32f62868cbc9ea3) (w 0x1f7a5d3c1d5174d 0x32263e2877d1912 0x1d525f7cbef137d 0x9c6dc4f538692)))) (q (q (q (w 0x3d560ce86a09b73 0x11627b0c605142d 0xd2422c48cb9196 0x3d9648a81429ec7) (w 0x18b20e0c01f0381 0x3aac2814f6789f6 0x19c7b28ca69d57 0x204c3f088051b52)) (q (w 0x1e263c4873d0fde 0x50a3f7c0670285 0x2bd41e2480580ca 0x19c129888c9027) (w 0xba40ea8ccc95eb 0x33361568dff0c1a 0x18b26d4c0d70fdd 0xb2269dc2dd1a76))) (q (q (w 0x1c1c0cc885d1b52 0x36a603a8cab0d32 0x153c5be8a010a71 0x20a641481409403) (w 0x2eba7b2c07b07ad 0x2ebe318862d0aa2 0x7d40908c4b0461 0x3dce48a899a9897)) (q (w 0x30627bac89309e1 0x44c6db4c198b5e 0x39de73b81429efb 0x1c0794f8180ca) (w 0x10432f4f838006 0x88c11080bb002a 0x19d441f8ebb0282 0x1674619465f80ea))))) (q (q (q (q (w 0x3d762718f5c9867 0x3b227c3c6b3065d 0xc2764c6b30cd2 0x46421d4f8b9a52) (w 0x1b7c42e81428877 0x3e3e355832c9f1b 0xdfc01a4f918cea 0x1846308864e806b)) (q (w 0x24361ef890d09e9 0xf7c12388e509e9 0x19e44508e169f27 0xde41ba80f89f2b) (w 0x209612488249f2f 0x1a1a7ccc11d0945 0x314180468789c2 0xa3c1638f9b851e))) (q (q (w 0x3e7e06489389f3b 0x16e429e4fa1823e 0x262c4c681969f47 0x4cc2514fa583ea) (w 0x284a382c705064e 0x5d419384b7137a 0x3e9e17182c6937b 0x281a7d4c1af1401)) (q (w 0x278c4f682c70416 0x101c3e44a078522 0x15fc2c984ae9f57 0x31240c88b128b27) (w 0x2e5435b4b13988e 0x3ebe46581449f5b 0x7543188dc50911 0x3ec632885530ba6)))) (q (q (q (w 0x2dec3148ccd0c61 0x13e45f74ccd8aa6 0x13de3288ccd09ee 0xff45af854b0959) (w 0x2e1a5afc33f0686 0xf6c1e04b879cda 0x3336155862c97df 0x85405b4e6d8c1e)) (q (w 0x13e45bf4fb3841e 0x19442a985d10ba6 0x154c0ea83d289f3 0x2dfe75b813e87a7) (w 0x379a7dac37d0c55 0x12dc5a54de79d6a 0x3ede09583209697 0x3ee60bc8cf90a0d))) (q (q (w 0x128c20b80fb143d 0x1d1a5c9c3ad1726 0x3d2473945338a66 0x5d42824e7382f2) (w 0x34f43144fbb899a 0x82254dca9b1a7b 0x3ec38f4fbd92e2 0x3efe24e8c3b0706)) (q (w 0x1c0c22c8b05078d 0x38433c867b1192 0x163c73f4b05977e 0x183c15586329cff) (w 0x5622e5c5cb032e 0x1404d89d30196 0x2e0a7e0c0e3000e 0x18c4314859d07a6))))))) (q (q (q (q (q (q (w 0x30cc55685ad0ba2 0x10921e9ce6d0b5a 0x2c0a212c34511b2 0xfb61e983ed07e6) (w 0xf4c1f6859d0b95 0x1fec31d87f687db 0xcb4358889309e6 0xb340ea8cad043e)) (q (w 0x20cc489860d0c66 0x21ac1ed83ed0aa6 0x7561e983fb07ee 0x12a47348a690c9d) (w 0x194a0eac3d303aa 0x1f221e9c5ad09ce 0x7521f6c16b02de 0xd120eac74f07a6))) (q (q (w 0x136c73943d3935a 0xfee26c874e87ef 0x172e17181a71a01 0xce22e8c8c11c2d) (w 0x3b943e246338306 0x26b612985c48ff7 0x157c71d89370a69 0x57c3b445358ca2)) (q (w 0x17da49bc30f065a 0x262534c2b1054e 0x24b649681a71a7e 0x5a4556cf870da1) (w 0x2e0e1c98dae82d3 0x32b62a585ab0bad 0x31c26bec2ab1af9 0x3bb2638c20115c2)))) (q (q (q (w 0x841b14daf85ca 0x38ee2db8e488043 0x3ac419680611115 0x303e6078f609117) (w 0x1714724c5671049 0x19ec49886951cd3 0x1d46024e738492 0x8ca602c24710ca)) (q (w 0x22d20e0c2350382 0x33c14c48b5823a 0x3d861f484f29ddb 0x178455ecabd0c3d) (w 0x23ca128c251049a 0xd122f0c595071a 0x60c5168c3d13e2 0xbec7ab48f39ce2))) (q (q (w 0x39c63018a9d139a 0x820e5c1cb0a89 0x32b411b853706e6 0x862d7854b0356) (w 0xdce7228bf51d95 0x14de14689ef1e0d 0x129c517842d1421 0x11341f74545973e)) (q (w 0x45c06580970bee 0xf642a284950012 0x25e26f85b7079e 0x229c51789c90829) (w 0xf6404b8081003e 0x16dc26f83cf0762 0x199c5df8f02812f 0x19fc63544158d2e))))) (q (q (q (q (w 0x10522a2c223044a 0x66418085451a96 0x1d1c3a883f3145e 0xe944d58b9f1b16) (w 0x1243a481bb114e 0xc025808b00f6 0xf6403083cf012e 0x134204bc4df0b6e)) (q (w 0x109c14c43cf9dfa 0x2c5c36344158852 0x114c19d8419154a 0x18fc39086d71dc2) (w 0xcee1a484f50dc6 0xcb4125824f05ad 0x11fc5fc424b865e 0xb5e4e28a7c849f))) (q (q (w 0x34fc11c807904f5 0x20ac196441983ea 0x1f0416987b08a8b 0x284678f87c88cff) (w 0x12824aec95d0875 0x167446a4b1793b2 0x2ac419c4bf58322 0x97c6174ab185c2)) (q (w 0x30be1be855a97f3 0x115c22c84310839 0x10c633286c2883b 0x20cc46c8bb50e01) (w 0x20a419743f387e6 0x20a603a895305ee 0x2d405b804500b9 0x2ce0c480b2816b)))) (q (q (q (w 0x25a2414c2471051 0x31f40a049698726 0x10c62188e1c976b 0x102a562cac51cdd) (w 0x75c4414a399472 0x16cc4104c6b9cde 0x5d44f84c7d8726 0x91c4728412995b)) (q (w 0x8d40e6886091cb 0x21d269fc1f70b6a 0xe1250dc2d31436 0x3ec5da438587ba) (w 0x1b621eec24710da 0x58c402486d80ca 0x1be438b85dc900b 0x3844658bbe8bbb))) (q (q (w 0x1741c68b6a9b17 0x173c05842198432 0x2d6c1e945cf9b22 0xac079804d077a) (w 0x7404c85a1181e 0x8c46a289d70b76 0x60409985cb0466 0x34c4470813102e6)) (q (w 0xc941918d411e7e 0x69c16480c70b46 0x58c57a402b832e 0x129c22f8b728263) (w 0x2fdc2ab8c870946 0x1343a081310faa 0x1e64568878d00f2 0x31c06b821b003a)))))) (q (q (q (q (q (w 0x194417d8291102e 0x8cc11885bb0fca 0xac1488de503ae 0x65c0d382c90b46) (w 0x75c1d0880c8057 0x2dac40d41319bca 0xd0c56885a7009a 0x155c18489c305f2)) (q (w 0xa440c88dd916fa 0xa1c5a28d29003a 0xe861438b448647 0xef62a78dc119bd) (w 0x16941e9cc370ffd 0xc246df85a18e8e 0x172e147801d0646 0xc2417c81310055))) (q (q (w 0xe840c883bd0b96 0xa1c14782910646 0xae00e82c1057a 0xa4428a8dc91035) (w 0xd0c2d341318582 0x3da43178b6b0c2a 0x3474752854f0a2e 0xa440c885a30262)) (q (w 0x23402681f5057a 0xdcc10784188263 0x3b5a191c5b91b86 0x37942ad834106fa) (w 0xaf41dec2870522 0x169e6818bfe8833 0xa4409883230832 0x7d416082bd050e)))) (q (q (q (w 0x169a098c0890056 0x33aa191c2870b46 0x21841cb44198b6a 0x359c16085a78522) (w 0x8422e5c2bd11fe 0x622057c0af0626 0x2be13680af0626 0x1d4c441805f04ed)) (q (w 0x77c0578747072e 0xdf46e2833f1ace 0xa441be8de51302 0x172c00d80e90582) (w 0x2be14388ff057a 0x18c430a85571301 0xd0415e80af0c5a 0xce2057c4d5050e))) (q (q (w 0x56c6a588e904ce 0x11c47c987588423 0x1d7c5298345175a 0x39fc3288753080e) (w 0x1d1c31a83970ebe 0x84405785cb0eb6 0x145415e80e909aa 0x1d3a057c29111fe)) (q (w 0x2be057826789be 0x1eea13bcea9088d 0x337c2a781970622 0xb041438291015e) (w 0x206a057c8ff004a 0x10fc31644078b62 0x171a2e5cda7085e 0x24c405687971992))))) (q (q (q (q (w 0x3d3c33d8afb0432 0x6243a2813f1036 0x101c1de819103ae 0x6c6b380d700be) (w 0x14fc32980e90422 0xbfc07d8d1b1bca 0xa3c14385cb0942 0x23fc07782770522)) (q (w 0xa447ac80af057a 0x15b43274211815e 0x86625084a31322 0xbec10c864b088d) (w 0xa443298211072e 0x2bc07782bd051e 0x1d1a108c75311fe 0x359c16082110b4e))) (q (q (w 0x8c2108c2bd11fe 0x128210cc8e105f2 0x172c17d8557138a 0xc14184819717ee) (w 0xa3c14382bd01de 0xa4447f80af0422 0x101e148881a877b 0x169e45d8bed1759)) (q (w 0x12dc2818bab137d 0x26022d3c5bd0b4e 0x24e230accdf0a9e 0x18be1a1842f05f6) (w 0x18bc4df8bad1695 0x194c30a85a71b5a 0xa1c1478291080e 0x2bc01280ef0582)))) (q (q (q (w 0x140a2d3c8ff0422 0x2eb41a28dc5096e 0x2d5c3dd8b3d137e 0x2bc07782910b4e) (w 0x169e47f82bd0422 0x2bc2d38a97080d 0x65c1898a4e880f 0x2bc41888beb0c4a)) (q (w 0x26fc20188ad0b36 0x101c4878653090e 0x2bc10883bd0b4e 0xaf414388ff01d2) (w 0x8460c88982815f 0x19d410f86ab065d 0x13dc5f5421f8286 0x37fc0ad886b13ba))) (q (q (w 0x1ce431d873c877b 0x9c41de821f00ca 0x1762138cdff0476 0x26dc019859b0802) (w 0x1d1a019c1df06fe 0x1124019825f04e2 0x65c2a98e610c56 0x35c14382910422)) (q (w 0xaf405780030582 0x2f4476540338e8a 0x163c5b585150722 0xa4401981fb12d6) (w 0x3ca019c2bd015e 0x11cc40d421196b6 0x37942a9819703de 0xcc0f7c3730a2a)))))))) (q (q (q (q (q (q (q (w 0x2bc15e8291050e 0xa1c14881ee8067 0x256a0f7c0af057a 0xc4c4fd827189c2) (w 0x154c31589911bfe 0x3b40f789830322 0xaf414782910066 0x52410c8f7a8067)) (q (w 0xcc16082871562 0x2bc00183a11f52 0xc2407682910a2e 0x7bc184877083df) (w 0x14746f241ef8742 0x7ba1b9c1d704ba 0x13845a981190d0e 0x7be057829101da))) (q (q (w 0x153413889c504ed 0x28044c18de50b96 0xa1c14786531442 0xcc00182c1057a) (w 0x277c08c86870a2e 0xa4407684e116a6 0x26f41b94277815e 0x9dc625820f032e)) (q (w 0x5545a9838f03de 0x1a1c2708f8513be 0xa3c14880ed0232 0xcc05782bd050e) (w 0x192c22f89f683df 0x128c559898311b2 0x48426e804d0262 0x2ddc5264131815e)))) (q (q (q (w 0x75c318862b0422 0x4c4625820f032e 0xa1c147829109ba 0xaf40f780af0006) (w 0x7bc057800301e6 0x3ca098c747051e 0x117c559427789ba 0x205c12387d486e7)) (q (w 0xe8652d87de8723 0xeac230837313bd 0xc5bb862d0422 0x18b44c18da686e7) (w 0x12842de821116fa 0x9dc3298a4d1656 0x86c17d83730006 0x2bc01981ef0262))) (q (q (w 0xaf4148828f050e 0xdce6df862c8263 0xeae75d89151c21 0x1640ee81d70159) (w 0x694435810f1b6e 0x35fc3fc405982b6 0x3aa428240ad9992 0xa3c26c83731b7e)) (q (w 0x7bc0578003057a 0x1ec02c43bd8262 0xa446f283bd10d6 0x7bc05782bd050e) (w 0x16617c815b0262 0x1641dec3131d81 0xc24558405983de 0x1660ad80590803))))) (q (q (q (q (w 0x194c6d383c901e5 0x13641b98dbf1d56 0x1d1c4be83d28793 0x86409880030792) (w 0xb0405781ef0056 0xa1c15e8291051e 0x138c079402b8612 0xc09086888433)) (q (w 0xf4e23183668793 0xf4c02a83b507a1 0xc108833f0716 0x18b45bb83c880ab) (w 0xbec10c8d2300aa 0x7bc098800305f2 0xa4414782bd015e 0x2bec10f891880ab))) (q (q (w 0x2343a387970432 0xa4402a806100f6 0x2bc00180d7051e 0xac02c81310066) (w 0x154c6f2402b83de 0x2e2c73e403385c6 0x65c17180330592 0xce01582870522)) (q (w 0x1563a385a50ea5 0x19440cb825b0ac5 0xc1417c8055050e 0x7dc2bf40558612) (w 0x2be1818d4280b3 0x3a3c03a84df0fb1 0x169413b8f9d03c2 0x56c0a587470e8a)))) (q (q (q (w 0xc0c0cb81cd0672 0x2b5c18280af0612 0xb1c06b82c50332 0x17ca02acda300aa) (w 0xb7c6804131891e 0x65c0f7c25b034e 0x86618d83170423 0x98404189411859)) (q (w 0x87e328816b1e4e 0x194419c814d1315 0x35b4535414d84aa 0x1f941c188171012) (w 0x204431c89330fe6 0x1ef41a4890c850f 0x1ee43da87b319ca 0x262c46a8061050e))) (q (q (w 0x194418c821f042e 0x95402a821903de 0x87a0f7c4dd09be 0x7b440842878632) (w 0xb7e32882bd8466 0x95416f819903dd 0xaf20f7c0550432 0x95432881ef036a)) (q (w 0xee20f7c0550432 0x262c0a683390632 0xaf612a865105c2 0x2ac62089331021) (w 0x85c3288b110baa 0x3cc44cd89b08157 0x24cc1c18b1b1c7a 0x19ec38180ab1022)))))) (q (q (q (q (q (w 0xce418c86750dc6 0x154170831b050e 0x8cc0da898b00c2 0xaf412a86510416) (w 0x3bdc3c640ab83de 0x18479487c30eea 0xc640a686511316 0xb8418d82870636)) (q (w 0x1d4c0f780ab00aa 0x125c6008bfa8157 0x19447848a690a26 0xa2410c87be829b) (w 0x7be16d8055058e 0x1ee412ac6391011 0x205c3748740850f 0x339437442bd9a32))) (q (q (w 0xaf431c87bd0e5a 0x8643ae84dd050e 0x98c11d875300aa 0x108c756421984c2) (w 0x2a8c5ba8daf09ba 0x3be215ec0550f7e 0x50c33a86e310b6 0x2fec11a853100c2)) (q (w 0x29a40a684df0ae2 0x349c3df88111e12 0x3a143a980550ca2 0x52c19b8317062a) (w 0xaf40ad81ef01ae 0x370a0a5c4dd062e 0x52e16d814b1242 0xac44908d070431)))) (q (q (q (w 0x275419c821f1d0a 0xb6c0a58317062a 0x1d4c055821b00aa 0x52c05582108297) (w 0x7345d38d408157 0x5360558d628297 0x399a0f7cca50db1 0x846263817f19f2)) (q (w 0x1414283848513d1 0x1e1a108cadf0422 0x1acc42e8865027e 0x87e1f183c48433) (w 0xaf616e86071c89 0xb6e0c182610671 0xb7e029870502a9 0x1d1a18ac81f07a1))) (q (q (w 0x2ac3294319836a 0x2ef219bc5bb1b5a 0xe2e16482c7060a 0xf5a19bc3370e9d) (w 0x36fa1dcc3d90752 0x3e2c697817b07ce 0x25bc53f833903a6 0xc417085b30b6e)) (q (w 0xb04011874700be 0x1e5436c87808583 0xb0432943c98ff2 0x356c1078b1c8583) (w 0x388417081ff0672 0x1edc31f850e83ff 0x17c0ff818307a7 0x351c25141ff8062))))) (q (q (q (q (w 0x1adc1b984ff0ece 0x6040bd88110c06 0x2bec063803105c2 0x17c1708d5b07a6) (w 0x1d1c16080311c42 0x2bec6fb881087a7 0xce413a8d5b03ae 0xb8416081ff07a6)) (q (w 0x3d6a0ffc7470062 0xb241708df31a46 0xc440882e103fe 0x20646af41ff95f6) (w 0x18e43f087e50c06 0x1ecc31f87dd0c7a 0x7fc02f87d90062 0x1df20ffc3370e8e))) (q (q (w 0x1f6478c817b03de 0x5ec6df41ef82b6 0x36bc6828e2084eb 0x7fa160c2891caa) (w 0x2b0a0ffc74f1926 0xb8444b8339167e 0xf9e1fd814c87a7 0x100e18481ff83fe)) (q (w 0x1ffc02a8afb1d35 0x17c3ec874700be 0x101e0ff84030e8e 0xcc057c0af0589) (w 0xc41708407060a 0x100e0ff80550806 0xc141c5802b015d 0xfec01840af85c2)))) (q (q (q (w 0xfec329438b8806 0xac16444078806 0x118e1708e2108c3 0xb8473e852b1b05) (w 0x118c203802b0612 0x3422239c1ff0716 0x7bc2db83030612 0x101c23982c701ae)) (q (w 0xb8419b874709d2 0x66420184010306 0x101e0ff838b08c6 0x3e0c0628afb1299) (w 0x35c240827503de 0x36ec18282c70cfa 0x118c0cc84070522 0xb84200818302f6))) (q (q (w 0xfec19b87470716 0x7be0ff840309d2 0xcde3f286370fb9 0x7bc6ff85ad0b52) (w 0x194c27d80548717 0x1004170867d0716 0xe2e0ff830508c6 0xc141c58dd917e5)) (q (w 0xf9c01881ef03fe 0x194c2d6874e83df 0xe2e20b845283ff 0xd6c21580e708dd) (w 0x9c01289e286b7 0x7e00f8f4087cf 0x1d4a1fdc20b1f35 0x1aac63744039e3e))))))) (q (q (q (q (q (q (w 0x389c51544078cea 0x1c7cd80c907f6 0x275c29789d088e7 0x11cc1658a070ec2) (w 0x144a239c291000a 0xb2c329852f0f42 0x19478a44978522 0x16243ea44c78e46)) (q (w 0x240c6e687cf0f9a 0xf6c1f78797098e 0x160c76085bd07a2 0xc3c10b849b023a) (w 0x3ec0cc82fd0622 0x1d1c515871d140e 0x65c0dc801f07ce 0xb1c0e785f5055a))) (q (q (w 0x2f0432982910596 0x194c23981ff03de 0x2f0a156c497140e 0xb2c50382ad0366) (w 0xb346dd42ad8522 0x19d435589371786 0x1da43be815f027e 0xc3c74680fb0f8a)) (q (w 0x7bc0ca83110522 0x1f3c6da87cc82bf 0x1d1409f892b0cf6 0x24ac3c644979d82) (w 0x1e5c26384970faa 0x126c1e883db07de 0x3ec06b83e7003e 0x144c51582910e3a)))) (q (q (q (w 0x29fc1668bc11d82 0x16ec2d985b70e8e 0x64406b847302be 0xc44148830f1d1a) (w 0x2ba20afc1ef032a 0xc3c746815f0232 0xa440f781950622 0x35e40df415f88e6)) (q (w 0x64c1588e8513b6 0x27b402582de892f 0x131e2db874e85bf 0xb7c00444f78ca6) (w 0x3a424b84f71396 0x57c239829103de 0xb7e0ff8653055a 0xb7c156847301e5))) (q (q (w 0x2bec64444f78ca6 0x143e4eb85130e8e 0x1cd43c08e970f91 0xf441f788bb0f2e) (w 0x35bc2c187470b7a 0x327c2328649008e 0xb642878a2b0bea 0x14402483271d82)) (q (w 0x57c06b81ef021e 0x194c24b82df03fe 0x13dc17e80fb0522 0x194c2398009055a) (w 0xb8c0238984821f 0x254c3488199169a 0x1dec7c0872e89ef 0x22ec3cb8d4b09ee))))) (q (q (q (q (w 0x3cc23283d107de 0x28ac38e819701ae 0x7d428987470b7a 0x24025805314c2) (w 0x7bc08789ed03c2 0x7fc156815f08e6 0xa44329849705be 0x1fc2087c653098e)) (q (w 0x86445f86df08aa 0xb8c45d8d390e9a 0x126c0cb8ec107a2 0x3ec20b85fd0226) (w 0x252c51585f50e3a 0x1d3c2d985b70a26 0xc14881ef0e8e 0x36ec166801f07ce))) (q (q (w 0x36ec07782ab14ce 0x7fc0af82df021e 0x43e15680d70ca6 0x1d620afc13f0ef5) (w 0x3e4454141ff90ca 0xab60c480b68433 0xf7216fc4771089 0x31b443243e780ea)) (q (w 0x131e2d785d6892f 0xb1227bc47709e1 0x2440ac446188c2 0xd0420f8c3a8a1f) (w 0x14ae1a48b048a3b 0x562263c553098d 0x14be08e808f01d2 0xd661a28b5b06b1)))) (q (q (q (w 0x14c60d682e308c1 0x1f9c2248a9f1495 0x16b439244498a0a 0x9de27082768a9b) (w 0x13847cc813314a9 0xe5c193842701e6 0x15fe13b84a28ac7 0x6d47cd83fb0401)) (q (w 0x2fec51585130012 0x260c3af43fb872e 0x2d343ab8637035e 0x13fc2bf4583872e) (w 0xce430b87ff0c62 0xfec003830900be 0x1d1c1cb8dbb169a 0x82c003856289ff))) (q (q (w 0x13fc6f48a2b0096 0x17d438e8ba303a6 0x14c2c18aeb0a26 0xbf45a683fb03ea) (w 0x18dc1cb82c71b76 0x192c2bf44ff8eae 0x144c2fa84ff0ac7 0x1c17e80530b06)) (q (w 0x36ec5a682c707f6 0x4844f644ff872e 0x2d3416383fb09fe 0x4fa1fdc3971b76) (w 0x3b043a282cd080e 0x1d5c31b875f0612 0x2f04074811307f6 0xe5c4f68f9b01f6)))))) (q (q (q (q (q (w 0xb8c3c844ff81ae 0xc10081971c56 0x18dc3af4583803e 0x169611389488b13) (w 0x1cfa2d3c2fd09fd 0xf7c613884300ce 0x1f2445f87fc8b97 0x2cc69c87450b96)) (q (w 0xebc1d4848b0a06 0x1d641c1839b067e 0x3b042fe864b0946 0x23f42dd85af021e) (w 0xc2418985f50e3a 0x160c5fe823719fe 0xaac4a6820b0b4a 0x7c07780e90b4e))) (q (q (w 0xafc16683970006 0x194a00fc4ff07f6 0x7d400480b388e6 0xd8c19f8b98875f) (w 0x25240ed89250796 0x39c28981971662 0x2432881a10192 0xaac15f81f5075e)) (q (w 0x7c10582fd07f6 0x3e0a073c4ff072e 0xbf4073894d1bd6 0x17d2073c39709fe) (w 0x192c13841a18ac6 0x1d420edc3970bd6 0xafe35586d708aa 0xcb43e38a8b0f91)))) (q (q (q (w 0x12dc0ad8d39057e 0x105c270857f02aa 0x14c0d081db16d2 0x3b407180090096) (w 0x35c166830901ce 0x82c0cb82e305fa 0xe5c27f801f0556 0x109c079401f87f6)) (q (w 0x7c3af40e7885a 0x260200fc7570c6e 0x48408f8edf1c32 0x7c4f181cf140e) (w 0x7e79c83fb072e 0x6863d8863f0f99 0x339200fc01f1bf5 0x18643a884770cb6))) (q (q (w 0xafe7b2891e83b7 0x1cb21d7c1e30349 0x18fc3b743cb9b36 0x22444bd43fb8eca) (w 0x12c00e8ae10012 0x474180815302aa 0x56c1848311034a 0xc4c18481a489ff)) (q (w 0x3b020d2c4e109aa 0x56c18484ff116a 0x3ce46fd81a50626 0x1f540b387fe834b) (w 0x3dfa27fce390c6e 0x16d40e8456389c2 0xf9626f83e483a3 0x373a2c1c4dd0ed5))))) (q (q (q (q (w 0x13944af45a589ba 0x172e30185f28b4f 0x3e620eacdff03a9 0x139c44845f389c2) (w 0x18962d88cb88c2b 0x1312317c4dd14a1 0x1466044c58686 0x19262d68b848c77)) (q (w 0x242232dc4bf17c1 0x136c7a4468789be 0x1ba62dc8c108d13 0x1f9a382c4e71d99) (w 0x136c656471d89aa 0x90627082408e4b 0x284a287c4e70a1d 0x248c532473d9246))) (q (q (w 0x1da60038fa08ecb 0x36623b5c38d16b9 0x294c7a6477189ae 0x1e4600288d08eeb) (w 0x354a3cac4db1f71 0x16cc4b4479989ae 0xafe00182be8f43 0x8227cc4f91f61)) (q (w 0xd0451c402184be 0x1f0e003895c8f6b 0x36822c9c5b50b25 0x59c47247e189ae) (w 0x20361db8b928fcf 0x8d240dc8d91f7d 0x3eea422c1f70b6a 0x1864139485b89b6)))) (q (q (q (w 0x147626e851c84e7 0x2d92435c1631ea1 0x1204127489185ba 0x225e0448fa4849f) (w 0x1ed2212c4e10849 0x7dc2c947b58686 0x234626a88f28b27 0x3b0212dc25b1259)) (q (w 0xd7c28948e59a9e 0x13742138c5108de 0x2a0c09f875101ae 0x1e9a479c1a5072e) (w 0x137c52149099d4e 0x185c25084a50686 0x3afa487c30113b2 0x385c55a86210022))) (q (q (w 0x151c2c840118076 0xd240338d8a8b23 0x16ec0498e2a922b 0x15046a687ca9233) (w 0x1f4c12f86230f9e 0x1acc386832d172e 0x247e22a86df0dae 0x12dc32785cd0a05)) (q (w 0x8dc48f84711a72 0x113c0d2839713b6 0x7c6f38301061a 0x15622e6cf390612) (w 0x89c1cd81df067e 0x39442f98d730b76 0xc4432581971a9a 0x105c2e6455983ea))))))))) (q (q (q (q (q (q (q (q (w 0xe5c17585590bee 0xc24180830d003e 0x6c01180d71e72 0x389c6b942eb82b2) (w 0xc441cb82eb11fa 0x3dc18081f51e72 0xbae0ac801f089e 0x3242fb864b0941)) (q (w 0x3ce41cb815905d6 0x23c459893885d7 0x7d41cb82eb012a 0x25608e84e10602) (w 0x474180831118e1 0x3ce400f809509c2 0x11dc5454095889e 0x144a175c7d31102))) (q (q (w 0x2546fd45598a9e 0x173657b8454812b 0x3ce2459c4771081 0x24866fd891f8612) (w 0xe5c3018a171305 0x2652491cdfb1e72 0x24546c5873f00c2 0x248c3ae49158692)) (q (w 0x4844d3492588e2 0x201c0108534925b 0x194c4c181a9122a 0x6a61df8417089e) (w 0xcb40e4824d1d39 0x2a0c07e8655065e 0x1b7c03686b310ba 0x201c1a484591b16)))) (q (q (q (w 0x6a42d785b9102a 0xc4c3b980e1082e 0x10b449680090016 0x6a626f88f680db) (w 0x1b62f5806d0fc6 0x205439f8e731009 0x7261ed883307de 0x31841eb8bc50689)) (q (w 0x1f8c26f81c9115e 0x2b8c71541c99d76 0x262c1868009032e 0x7260e48747125a) (w 0x1d1a036c06d13b5 0xcb4167806d031e 0xc4c3b980fd065e 0x21745df80610392))) (q (q (w 0x287c36f80fb0d66 0x384657842d0846 0x1e2c3d687d3101e 0x3ce40d2801f072e) (w 0x105c6fd8921012a 0x2bdc657406d924a 0x1ea41f3879e81fb 0x3847c6418f81fa)) (q (w 0x63c3ce8a99195e 0x1b5c6d88454831f 0x1dec3c388650d56 0x37dc166818f0eee) (w 0x27bc29285b70e8e 0x1d120c7c8fd13ae 0x153c4c141c9812a 0x2b341d68d92849b))))) (q (q (q (q (w 0xd1424480fb0992 0x14ec75b8375143e 0x9346fb8983039e 0x144c21f818f0392) (w 0x1b447e86031246 0x7c1cb8417124a 0x2542278f39034a 0x1d72036cdfb1242)) (q (w 0xe5c0368f391112 0x63e7b9814280db 0x12720e4cb4f0949 0x344c26a833f1502) (w 0x101c45f815e849b 0x113c75b8d2d1bce 0x194451380fb0c32 0x17f449081a5003e))) (q (q (w 0xd1404a83bf049a 0x113c2fb8f390c12 0x57e1cb806d0c32 0x65c2a5825f0ba5) (w 0x2de2167c59b0622 0x14fc07d83471826 0xf7c4f28a471482 0x101e23b82cf0f9e)) (q (w 0x379a264c96d0eed 0x18644908525803e 0x217475d480f80da 0x101c31087470e2e) (w 0x1e743e480e108ee 0x23de7c88eba880f 0x14fc128491581c2 0x24ac3c9853b0172)))) (q (q (q (w 0x1ba403083630012 0x65c0d5825d046e 0x321443587351116 0x1864178844f08ee) (w 0xb3c45f80e1077e 0x2e648a8747125a 0x1ea40d5c59b15c9 0x1e8c42183db07be)) (q (w 0x113c20380b911b6 0x6ac77740b98c32 0x1e0423b884307b6 0x57c40780b90ef6) (w 0x24840d2801f068a 0x17ec12685130bfa 0xefc2fb860b0c12 0x2546fd806d0c32))) (q (q (w 0x2e61cb8f39089e 0x1dec3c08477117d 0x1b44908095034a 0x17f40d288be82bf) (w 0x6ae03683970bee 0x6ac38b8e990f39 0x7c0af8d2b0c42 0x9342fe8921034a)) (q (w 0x1b430c85f70c12 0x3ce40e480fb089e 0xe5c6fd833f077e 0x248400f8de70172) (w 0xe5c598806d0c32 0x24543d140b99e72 0x3a0c395415f9166 0x1acc7c382ed0476)))))) (q (q (q (q (q (w 0x1f9c27b87a90dda 0x1c2421c41ab8f46 0x91c41b887f0396 0x19e414f819b047a) (w 0x2efc3c988c51256 0x190c0af81ab01c2 0x57e03a851906d2 0x66e3ce80e105d5)) (q (w 0x12a430c864302be 0x29b427b415f896e 0x7263bd87810357 0x57e25b84a902be) (w 0x176c0af8d4d0e8d 0x1fd40708f6282bf 0x1b5c44984f70f46 0x66a0e5c6ab0d62))) (q (q (w 0x18640e481cb065a 0x7c1cb815f0952 0x248404a8643034a 0x12dc24a841700da) (w 0x2e424784931e72 0x1864490801f1bce 0x3ce425f834500da 0x57e1cb80b90846)) (q (w 0x1a9c3868011177d 0x287c36f86d710ba 0xd240d1401188aa 0x63470b84590d1a) (w 0xa1434f86d70cba 0xcb44bf86ab0182 0x2efc541803b00e2 0x30607082f11d76)))) (q (q (q (w 0xe7448a868f0345 0x641a481c5068a 0x1aac70b84590662 0x19e433a88a11192) (w 0x11e423a80e10182 0x6942ed874d01fa 0x105c0368dfb1242 0x1d241cb80b90846)) (q (w 0x7c3a44019803e 0x14d44178c8481fb 0x3ec0cc84a31b26 0x2a0c70b861f0736) (w 0x2174353870d125a 0x1d436f86d70e8e 0x113c0d28d8b08b2 0x105c1df86191bf6))) (q (q (w 0x6419f815f0172 0x1b423b80fd01c2 0x20bc48a8532831b 0x186422787c9190a) (w 0x1d1a0cdc53f08ee 0x14e46a68199118a 0x1cdc43588028347 0x140c20281a3196e)) (q (w 0x113c29f819b09aa 0xd241a3847101c2 0x3e8c0608cb68337 0x66442e8ebb0e8e) (w 0x66c30f88310e2e 0x17f42f5818d068e 0x6941cb85db139a 0x37ec490844f1e72))))) (q (q (q (q (w 0x57c05c841700da 0x3f40708019067e 0x66e26a8d16831b 0x23144c1891b0e8d) (w 0x16ac2a4853b0332 0x3841a383490fea 0x1b7c42e80c08347 0x66c3e481a308b2)) (q (w 0x3ce40d285db031a 0x108c20b8dfb1242 0x640af83970172 0x11dc23880fd01c2) (w 0x3f4070801100da 0xbc40d283970bb6 0x2e420b806d1bf6 0x666ab87808023))) (q (q (w 0x379c04a80110e89 0x1b430c8921003e 0x26841f585028023 0x306490874c8173) (w 0xd541eb85bb165d 0x2c1c6a6882e81fb 0x1cd440282530e8e 0x321407e83db07de)) (q (w 0x6945df80611326 0x248446f8dfb1e72 0x7c46d80e108ee 0x3e44227806d0c32) (w 0x325c21183950012 0x69445784a10946 0x237c6fd8e350182 0x3ce426f84710172)))) (q (q (q (w 0x7c23b8921072e 0x86207ec06d0c32 0x236c46f80fd01f6 0x3ce40d2801f0172) (w 0x30430c8921089e 0x137c036847708e2 0x3f6008874f072e 0x105c2fb85fd117d)) (q (w 0x1b40d283970b9a 0x7c3cf8ee501c2 0x304008806d0c32 0x32342fa415f81fa) (w 0x182421185f6831b 0x2dfa0d1cf39072e 0x71626f84a101f6 0x71420b8e0908a9))) (q (q (w 0x379c2278af71f22 0x69400f80fd02be 0x1b430c8921012a 0x6343d440fd8182) (w 0x16dc2d685130f4a 0x2cc20afc01f072e 0x3f41cb818d8926 0x195412541c59e72)) (q (w 0x37c06c80ff0393 0x2ec40a181410e56 0x137c4108bcf00c2 0x217441b815f038a) (w 0x13dc37686e50d66 0x236c3d1876311b2 0x69400f83970f3e 0x1b430c8dfb089e))))))) (q (q (q (q (q (q (w 0x12dc25480c10022 0x3fe79c80fd0986 0x2efc030818d1041 0x236407f81a5072e) (w 0x57e07e8f3909be 0x17d20c6c2d31f21 0x57c2db85130c96 0x3f40d28397031a)) (q (w 0x1b406080ff1e72 0x57c0d587d882bf 0x12a425b80ff05a6 0x3ce40d280c101fa) (w 0x21d2060c01100da 0xa7c28d832d1182 0x105c58c8601002e 0x17dc34086d30e16))) (q (q (w 0xdb42fe86850d6a 0x188c31083a3087a 0x1bb438b84f709ea 0x6941cb85db0dbe) (w 0x1ddc0088f390c86 0x248406084c90ef6 0x1b423b801f012a 0x304264877b0dd6)) (q (w 0x7c04a892100da 0x2ec442b4017834a 0x1b841a2818506ea 0x1d1c41c878681fb) (w 0x1e0c07e85bb0b5a 0x38d4238871d120a 0x1e0425b80b91176 0x1df476c8313002e)))) (q (q (q (w 0x68c060877b0992 0x69400f83970022 0x248404a844f1e72 0x17da008c06d1bf6) (w 0x5e31085fd084e 0x5a036c1a50659 0x1d4403686ad106e 0x258200bc3970022)) (q (w 0x319461d8973071e 0x22c4234851306ae 0x13742138c510776 0x443a88f3905b2) (w 0x5c238806d872e 0xca430c8524802f 0x207c4554017802e 0x2e62dd8de2812b))) (q (q (w 0x109c2fb82d90c2d 0x3ce41cb80110ea2 0x19e46f3870e8183 0x18bc3bd800911e6) (w 0x3ce432582710e7a 0x17f4036847109ba 0x443a884270bee 0x1864060879d072e)) (q (w 0x5e6fd8017003e 0x1e2c3f183e71029 0x9c471d89c90e8e 0x3043e9864b1a9a) (w 0x22242fb85131e02 0x69426e842718a2 0xe5c00887511e72 0xf5200bc0170183))))) (q (q (q (q (w 0x1d4a07ec82117c6 0x11c406081a51082 0x3ce425084b70952 0x1b400b80fb09ba) (w 0x1d4421385f70bfa 0x37ea036c3970022 0x17dc0368de7121e 0x5c07d84271112)) (q (w 0x7c79c80110ea2 0x33746c94017872e 0x141200fc4b7079e 0xe0c5f7406d8302) (w 0x3fe0a680308183 0x57e08e817b110d 0xc20c6cf5308a5 0x65a018c0ff09aa))) (q (q (w 0x19c39140ff98d6 0x69677b874a8347 0x64c01882e10295 0x6ae0d387468297) (w 0xb842a78df71b95 0x52e0a581c58062 0x206410182310b79 0x357c0018d670ca6)) (q (w 0x31c30183731ece 0xefc71082c91a82 0x7140bd82e103de 0xc418d8317032e) (w 0x866718878c8397 0x7142898edd1b49 0x36947d6803105c2 0xb8418d8d45032e)))) (q (q (q (w 0x3eb476e423d8062 0x92c2b58b908497 0x37dc329837d0b7a 0x7bc1df8d410d6e) (w 0x65c0e2803105c2 0x92e01884630636 0x341c2948a950f7d 0x65c74282b11afa)) (q (w 0xb8419c820f0802 0x3d44df42518062 0xa7e3158d351022 0xce40e68e2103ae) (w 0x100412889c705c2 0x64419242518062 0xb3e12881810326 0xb3c2ad829f14fd))) (q (q (w 0xc424382e10436 0xa7e12884fb1a66 0x1d0412483e31b51 0x7bc68a86390e8e) (w 0x56c692803105c2 0x18c429f818302f6 0xa7c128803105c2 0xa7e768874b09aa)) (q (w 0x2044167c4d516ad 0x118214fc29f05b3 0xc4170829f1baa 0x13ec059827485d7) (w 0x34240e98b7b058e 0xc0c6188dbd0066 0xa7c23082eb060a 0x2ce01882e104a2)))))) (q (q (q (q (q (w 0x1d2c06b863d0f11 0x12040ad817b0306 0x65c0e98b7b1eb6 0xce40e583170636) (w 0xc417080b30612 0x310a128c1ef077e 0xb1c63486ef0196 0x6b424384fb04a2)) (q (w 0x3d6c0e981a716f6 0xc2418d81cb032e 0x2cc1708339062e 0x224448e41cb8062) (w 0x72c18480310296 0x7140cb414b8166 0x52c18b83090636 0x3d6c5b040b38166))) (q (q (w 0x5343a3824b00be 0xc6c0cb81c50166 0xc41708309062e 0xc5c184814d047a) (w 0x2cc6b1414b8166 0x2cc0558d44838b 0x30bc31541cb838a 0x3dac6d282a91a76)) (q (w 0x2ac6a6814b05c2 0x118c71081c50166 0x23842f2423d8062 0x118c1708d670396) (w 0x2ac6a6823d0582 0x2401881c50166 0xb8471082c9018e 0xb8454741cb8062)))) (q (q (q (w 0x72c0d980090062 0x2cc0558d4d0a26 0x2ac6a28397038a 0x34ca0e2c1c50166) (w 0x3c74270814b00be 0x3c720e5c14b0166 0x2cc408814d1da6 0x27420e5c1cb0296)) (q (w 0x329468483c901ae 0xefc3a382b100be 0xc0a580b303de 0x11846838199038a) (w 0x8f601882e10396 0x69c0cb830b030d 0x2cc200823d060a 0xc417081cb08c2))) (q (q (w 0x8f60d38c30830f 0x16f2057c0af0061 0xac4684865314c2 0x341c0c38119015e) (w 0xefc0e5846100aa 0x2cc01882e103de 0x16f20c3c1c50296 0x64c68486531792)) (q (w 0x52c0f783bf037e 0xb8423081c50006 0x8f401880b300aa 0x15601882e108c2) (w 0x207c42a85a50911 0x34a401a80b106f2 0x1814117805b0b9e 0xac47b58a45032e))))) (q (q (q (q (w 0x52c0598d07034e 0x71403c80550006 0x61c01882e104c2 0x8c40f58324806b) (w 0xce40be80351d0a 0xc4170826100f2 0x1540c381c50296 0x1d1c02f8f1c806b)) (q (w 0x52c0598055006a 0x7341588a44806b 0x341c4b7822b0452 0x23842d040558006) (w 0xce402a8e211d0a 0xc4170803502b6 0xd60e2814b0166 0x1ffc01884631841))) (q (q (w 0x2cc0a5874700be 0x1540558d4c80ab 0xd46ea80350166 0x34442c840358396) (w 0xaf47b489b480ab 0x2bac74485ab0efe 0xb840f783bf058e 0x9a413781970062)) (q (w 0x9bc58e405b806a 0x329a02fc03504d2 0x1d1a055c3491222 0xd40a687111ca2) (w 0x27743028ad88167 0x65c10b85d50a02 0x16bc05982a70536 0xd41318339015e)))) (q (q (q (w 0x2eba057c03105c2 0x3cc16b8aab07fa 0x1c05782c704ea 0x370c0bd825b0132) (w 0x98c16d8e5d0672 0xd40f783bf0b5e 0xc41708d670166 0xd41e980308133)) (q (w 0x3a243eb805a815f 0x2cc01882e115d6 0x1efa02dc03504c6 0x9a402d805f0066) (w 0x16e01a80311bfe 0x82c01a80991831 0x204426a8a9680bf 0x37fc18280328297))) (q (q (w 0x37fc0a58031006a 0xce01880350166 0x175a02ac5ab00a9 0x140413a832508e6) (w 0x37fc6948d7d17ee 0x2cc0578181006a 0xb1c162802300b6 0x52e01882e10066)) (q (w 0xdcc0038a970405 0x26415882351ece 0x2ecc61881970b5e 0x5ec01a814b0aa6) (w 0x8c02d80b3015e 0xb8401982c7058a 0x17c53f40998062 0xcc02a80990322)))))))) (q (q (q (q (q (q (w 0xb8401a8dff00b6 0xce3a680318062 0x3fa01acf270ea5 0x18e43d940559a1e) (w 0x17e0f681c080b7 0x17ea04cc531032d 0x2a22057c42b052a 0xa7414240b3839a)) (q (w 0x52e15d82b901ff 0x1e2a0a6ca351539 0x19fc3cd417d8992 0x1f3c1698814830f) (w 0x30143fc41a78f52 0x1d320dfc7810fb2 0x85c54e41c19c0a 0x16e02d87e4838b))) (q (q (w 0x1f7a0e5ce230f01 0x390a0e6c78700ea 0xb4c4bf41eb852a 0x7be2dd874683db) (w 0x21d4169869f1f1d 0x128c64884a68453 0x15f410685848457 0xaec4618458841b)) (q (w 0x8f62aa87de845f 0x92e3d280e10f05 0x9463cd863d0f55 0x3cd44898bd11bf5) (w 0x1eba12dc551067e 0x96c7b842639806 0x96c46c8f7084b7 0x156c7408e6a84b7)))) (q (q (q (w 0xc82134c1931afa 0xaac0cb82e70986 0x56c7d983ec84df 0x1d3455d875284eb) (w 0x9bc18f831b04ea 0x11c41bc848706fe 0xa1616688d90952 0x35143a78ec30e8d)) (q (w 0x1d343a98dfb01f2 0x96c25482750eb2 0xe041bb837b059a 0x285c0cb831b063e) (w 0x236425b82ab0c06 0x96e79a82851226 0x3cd400b85131ce9 0xa161be86b684eb))) (q (q (w 0x3cd446c825b1bee 0xf7c3e2425b9e56 0x9bc223429b8f9e 0x180c26e86511266) (w 0x3cd412d8491096e 0x83212dcf2b1bf6 0x131a106c5111522 0x18e43a0426f84be)) (q (w 0x2584250429d8e5a 0x109c538839908d2 0x9a214fc4dd0b4a 0x35f400b837d0b1e) (w 0xaa654e8e6d054e 0xa5c158c0cb0949 0x1b1411e8662857b 0x2c40568797194a))))) (q (q (q (q (w 0x33ec474812d003a 0x137c27084a504ee 0x3eac164832101ae 0x1d1c15e80310526) (w 0x15bc2b888890466 0x7742448edd087e 0x189c0eb854f03a6 0x1d44328858706fa)) (q (w 0x26fc2c7847109ba 0x65c50b8a9d0b2a 0x180c12d81c50552 0x21f2096cf351e56) (w 0x32842b788890562 0x4b46fb8a9d05c6 0x96c0e282a9032e 0x31ba0ebcf351e56))) (q (q (w 0x3adc22a86df0d66 0x75c20b84e111d2 0x37dc16682e705c6 0x2a742ca89bf025a) (w 0x285c23884dd0ea2 0x96c0e282a9032e 0x37ec79a8f2b0c06 0x128c7db871c825b)) (q (w 0xeb41d98edd0062 0x153c580851304ea 0x2a746fb837d0aa6 0x65c50b8b95025a) (w 0x96c0e28017054e 0x75e79a8f2b0c06 0xb8c43e8b630641 0xa9c0cb81d705ce)))) (q (q (q (w 0x96c79a81c5002e 0x1d120ebc12d1e56 0x3adc07d8417143e 0x3204251849d11d2) (w 0x3340658888847b 0x32842b7823c819b 0x71417382e30642 0x26fc2388193025a)) (q (w 0x165450b8b5b0ea2 0x3cd43018a9d03ae 0x127211ecf2b04b6 0xdf42b78345087e) (w 0x26fc11e8df71dba 0x4b43018a1716b6 0x3cac54e81d70b2a 0x9a2096c25b1e6a))) (q (q (w 0x65c1558d7d050a 0x2a740eb858f025a 0x3cd412d8f2b038a 0x32bc673824a825b) (w 0x114c45c845508a6 0x355c46e8b4283af 0x34343788a86847b 0x49e1b581268497)) (q (w 0x11c423b83bb0ea1 0x9a618483bc84b7 0x1ed213ac1131a9d 0x26e41fc8cf90812) (w 0x17ea13bcadf0f32 0xa4c215835b0a26 0xc43a4428589ba 0x1a4124889a8553)))))) (q (q (q (q (q (w 0x1cac0348c568563 0x2d215ec7a50f52 0x285a05ac26d13fa 0x2b045c342c18c06) (w 0x6bc23042c58b1e 0x1e2c45c8efa835f 0x49c27842d78f0e 0x1b8c197832d09e6)) (q (w 0x19dc33a86730d56 0x1426e8cd4824f 0x36e06d8e1e85b7 0xb861cb828d002d) (w 0x171a175c5b31ab1 0xbb61b7837110be 0xc2e35b82c115fd 0x157a192c5110ec1))) (q (q (w 0x13744e443579526 0x1d4c0b6874c86b7 0x3e5c1a2416d8e86 0x2bc45a443639752) (w 0x21bc51d85fa86d3 0xdb62d88cb486d7 0xa821b8c0930e8d 0xe7c5ce437390de)) (q (w 0x71418540438086 0x1adc4df84468617 0x39e43a643758c06 0x305c41e83448703) (w 0x31041d8849c873b 0xe7e7098427081a 0x21ba1d1c0270cad 0xe5c170819719e6)))) (q (q (q (w 0x1b344228eb1002e 0x138470d8a548763 0x12f442543bd8216 0xd0417584231a8e) (w 0x201c5ee87f4879f 0xe043a243d38fd2 0x100600e895687d7 0x37ea203c427072d)) (q (w 0x10361cb80170522 0x29ca21cc2471045 0xc8221ec5b309be 0x138c57d4463997e) (w 0x11e663f840c88eb 0xbba247c5b318cd 0x3145c144918556 0x2cdc78e44bd8192))) (q (q (w 0xc0468cca898f 0x13ee62382a0811b 0x14061a380611b15 0x146e63b81b71c65) (w 0xd5e0dc83570591 0x355a292c0f51371 0x17da294c865112a 0x542298c98f13b2)) (q (w 0x303203bc10900ee 0x1f320a8c89703ea 0x3632299c73904a6 0x11f626e834108fa) (w 0x1da233c46714ed 0x136c083407782e2 0x136c0aa410782ea 0x5e471b417182ea))))) (q (q (q (q (w 0x15262728cd28a73 0x9da2a9c6c91955 0x1524004427782fe 0x12ba2a4c6831c7e) (w 0xe5a257c1f70b6a 0x11dc2cc45559706 0x9244718f608abf 0x141451689be8ae3)) (q (w 0x6000866a8afb 0x115a2c2c7a117b1 0x2aba2c8c34908ee 0x129c25083830952) (w 0x1b8c762849c8b33 0x50438f86750706 0x1a6a2ccc59901f6 0x7443041098212))) (q (q (w 0x3a8c0a1459b8046 0xa84030823304fa 0x8ce1cb83b103ee 0x36521d8c4510789) (w 0x19440108bf90a96 0xa9446b402184be 0x87e2a9821e84bf 0x39ea152c4b71b25)) (q (w 0x2bf43a744518b62 0x22b459385a48a97 0x1d5c2c4874f08fe 0x1f822a5c54b072e) (w 0x152e2a583bf08fe 0x11fc2a5834d0f75 0x2d5a1a6c48108f6 0x38b41a6c34d09ae)))) (q (q (q (w 0x7c2138c3a8a97 0xbec23f848109ae 0x1d7c1a680171bf6 0x24bc3ad401f8a96) (w 0x3ce42d48d96869b 0x113422085f68a97 0x154e20f881a889b 0x107c28e87650df5)) (q (w 0x12dc2818d1707fa 0xff62a5801f09ae 0x135c478852f0011 0xe5a2a5c74901da) (w 0x1d246a2854b1796 0x9c22a5c4d7003e 0xc045898427096e 0x4640fa817115e6))) (q (w 0x18ba2c4c0030112 0x1d6c31a875f096e 0x135c66b80090b4e 0x152c1598589003e) (w 0x54b823a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,145686498721798),(6,145141507874825),(8,15704932439),(9,827042477460455760500823244872),(11,1917106),(12,871577493332486215196691660830),(15,15101272279),(16,596758131850855834397678362793),(21,1121499123834839191),(24,1581239),(25,1499200),(26,123155906789409),(33,3911074576429740081158),(35,74962256289212361784475745),(42,9335137998014611325100),(44,1062978719843836079),(45,138552291049550),(47,589330491578065396123341004968),(54,8302034753247350628509),(59,8191070527389523124363),(66,932332544577454225),(70,8486434621845811880075),(74,8523391176882903441610),(75,601708682713170795202264613038),(76,9187320822455069933703),(78,927837191354318991),(79,117659959279767),(85,31435871731116696058249230),(86,1080987069696835665),(87,1094498968694907027),(89,100617193595030),(90,4300385880692834866341770484220049),(92,14430101679),(95,6937411062853300203674309803769935),(96,1504317188130594886),(97,549711876184927797274760921228),(102,1139547611231117459),(105,4206335084793312657414),(109,11437373171306787553299),(115,1094490718532198534),(122,129207717478605),(124,129206576603334),(126,71939831023677053624467598),(127,34456525938062699905761286),(131,1013410532143898771),(132,8191142586633432572043),(134,7932924206644854997131),(135,1094496767792570446),(147,86744006640066844931891226),(148,71031291808897980798419078),(150,2039994),(152,1099011914909606109),(165,6287829244992428595538186706436102),(166,9335174031209676570792),(168,8781492448434003853451),(174,1008893188419747873),(175,1013430875390959775),(180,1508741612518481937),(181,85771571437601),(182,123158188490785),(183,123154966519841),(184,1013397337870123150),(190,9150449851754554531870),(195,9150449853955188408377),(198,12618608822715979284559),(199,279803768244540444497489870862),(205,1085491220020134100),(208,128655746875456),(209,79170139054095),(210,10552375297286821093390),(211,9150666030035837517881),(212,1695919),(213,100616656707630),(215,9187518983037966016681),(221,71939609680754869359984774),(222,1035929631336022183),(223,39881383643377746458808254021031510048),(224,131954280636463),(226,1139547611231649965),(227,1040450275608510671),(228,792318197546907573135037513734),(229,8265069173412978876431),(230,8855364983772758269967),(232,129207784300683),(234,1139547611097399374),(235,846820507706706249576388157522),(237,8634085150472828559449),(241,1139532765609566362),(245,134156727574675),(246,4464404830053416042518),(247,16040714286),(254,71939794188743396533059756),(255,11806997106822568337440),(258,4612122915974116999197),(260,71939720181062681064751242),(262,616567590589369617628396077236),(264,9187491980680044454033),(268,9297870661063897899023),(270,1139547059998621724),(271,34155991682703462462791694),(276,4464404830053416091680),(277,8929224048454000656530),(279,26297162157928486757777430),(281,329432879505589437552643189755809072668694),(286,279805582297415733729571758112),(288,115462278439071),(290,2914878323463230324753),(293,36574175493948582075613232),(294,614088989948021814905978634446),(295,1139539913442271447),(296,133053390700598),(298,138553900974139),(301,1094448934606872665),(303,8523229028602338467990),(305,138550948839478),(307,1826894),(308,139100771565601),(311,1121528812326477993),(312,120960373448863),(313,8486502173637977514081),(314,123707608793245),(315,1013431976378736785),(316,9187577558973267247304),(319,17833685210871661313736710),(322,8966171580347039801491),(323,138553901662310),(333,8855365002463449587776),(334,138550948528144),(335,1094503916833013975),(336,1058448728716075162),(337,8191286724913870004366),(338,139103322063002),(340,1581110),(342,4543774792309250200229201235247240),(344,279805581928444819058503049233),(350,6774919088358464795380521730752559),(351,589326561757607511420547874955),(352,1139547611231617193),(354,76473524293741836055969961),(359,15772475617),(360,1842038771873669164),(362,129206576603151),(363,7261716728910819167369514036420638),(364,138553969090746),(365,8966153565948462940307),(367,113643491678320666228826199),(368,15705006261),(373,129206509060238),(374,279801350429790208583092281358),(389,1139547611231650008),(394,8154438275511772299406),(396,127005875298350),(401,72844680538322124993282214),(402,1094503917570711699),(409,106114751733806),(411,138554170261582),(413,18943588268311194510422012578471608343),(414,216059672625224),(421,16040910894),(422,134155586953330),(423,139103053611165),(427,614090803816416128957213229191),(428,75263823593769874975285383),(429,16175128791),(430,8781618568468245332103),(433,129207180583116),(434,1049465170840576134),(436,5132053817309458590760786575179914),(437,73450914457162102609100934),(438,1094503917571063974),(440,113809051148334),(441,73450914353572713774268550),(442,76473745663670222505738424),(448,105562780213279),(450,99740549559793661296336906),(452,8670969627573977489550),(453,1540347076943732806),(456,9298239982621621100591),(459,1982698),(462,1094503917571219660),(463,73450508682851073046200464),(464,8855365002462174257199),(465,4827783005190447963257553183629454),(466,1094503917571096746),(469,23879015370789649801011222),(471,626465367915601068545249853473),(472,100948589850123809736286222),(476,8781650092016235233422),(477,133605160050823),(478,87971601817735),(484,326708294157513406181957256344753058005006),(485,128655343878160),(487,601709891343842495853308788871),(488,936862535504150670),(489,871584749544235018415329902624),(494,463043376060961994285355622414),(498,132505043869835),(499,463043376061025054576750100511),(501,105563720646689),(502,1008911880117420065),(503,116562259992721),(505,1139543212648177871),(507,1139534415279677585),(509,128655343976476),(510,16175079639),(512,8781650092566124880007),(513,123158187483167),(515,15705235667),(518,1917111),(520,1008923428546789520),(521,12987016787981905813536),(522,968389930576674995),(524,1058470170803527855),(525,12618090908207934595091),(526,103375628089502813068115986),(530,1139522869333844115),(536,34156139337725794375295008),(540,279805884528870633537433624608),(541,1058448728715944075),(542,129206576603271),(547,9187577550176570228920),(548,76473598085216232762212512),(550,133605495578802),(552,73450914551752541345202310),(557,9187577560622870315190),(560,1121499123901980838),(561,76473561092630749182853276),(563,69521425955105635693109454),(569,1094506113641406611),(570,15772344527),(572,1695927),(574,9187573049875075080398),(583,129207784562858),(584,136352328261800),(587,279794095989347741577211330592),(597,71939646596776410427867342),(598,626472622171607642006290563272),(599,9298240006267967332527),(606,129206509035667),(608,76171182144862937690120394),(610,9335147007963584798933),(611,5111721873476265970493245769334806),(612,7084369466306188484638),(615,139104060383445),(616,9335169527061367455961),(635,12987052816778924843040),(636,616566986052618781477324857513),(637,623992811276126011666770133146),(638,6309079233575879180302),(639,9298212978620606193695),(640,60149335686491133622616095),(647,932332544376094855),(653,74962256325246109491781767),(654,139102651064474),(658,1058469622054576338),(659,133606300901530),(660,279803768576604373966018437152),(661,4503239656761006345797381390589966),(662,1094503916496961675),(663,8191196642474418495623),(664,74962366929137810527404178),(665,8633940996796946661425),(666,5030631862748276263157399928823974),(667,1094507216642728117),(668,8302034728504513478801),(673,14899691695),(674,2398328948755641090070),(676,8191322730618527391889),(677,8302003212654849941663),(678,8892330559207405863110),(681,42041338594008574723082972668195233806),(682,133055001518234),(684,1121524965713928361),(686,626472622171621155555159703751),(687,106390084357094681826557981),(689,100616052662419),(696,279803768724034196522601160718),(697,130305953980587),(702,75263934305763911932313745),(703,8117477204229461524614),(705,118761685704851),(706,1058470171139063982),(712,103367622153040725921095702),(713,9298217483319410811053),(716,549708849627267291789582917646),(717,1058448728514551943),(719,9187564047073665196177),(721,1085468127255675049),(722,133605428486346),(723,1094493471136538771),(736,13245271208861257801798),(740,963870385950048399),(741,1139547611231699154),(744,11843201539279130247199),(750,130568453148416927244681254),(752,1139539912099848367),(761,120959836577951),(767,1058467972988395667),(776,1139540462862508213),(777,74962440810696296556298390),(778,932341340871843994),(782,9335137998015013798062),(786,1094503917638443174),(791,120960708993171),(793,1013416031379914897),(797,8486470650642897944723),(800,1837536825339363386),(802,37783396393906147640672288),(804,8892330556458291241158),(811,589328980125787104889837568134),(812,864793394580627612),(813,1139547061408899277),(815,124836680667673518697349151),(816,13208337187768711438383),(818,3023169),(819,3514655),(820,3547439),(822,3350797),(823,3514641),(824,3547409),(826,3383583),(830,9187573042176412975271),(833,8191322730618527293575),(835,113810125013131),(836,1013428676904345745),(837,1071955679106105486),(840,2398292928205697630240),(842,3481903),(844,34155991687194967395319822),(845,8191142586633432547467),(846,55500299371676765250809424672625123375),(847,3383607),(848,16624574905800796888285198),(851,3547447),(852,136355885244595),(857,3547457),(859,1139547611231617208),(860,1058442130840871051),(861,1035943925054292115),(862,224306009833544),(863,9003105611335123452051),(865,111225344855148633803726895),(866,4169450593402942259232),(871,3514703),(875,3383639),(876,14508844000472858901004302),(878,3514711),(880,8781686130709462900941),(889,3449191),(890,1400676665629884454),(896,1139544862318485724),(897,3481935),(898,932332544376094859),(905,8302034719708286206094),(908,8486466157489234174016),(909,279803768724178316658479456278),(910,139103322112160),(912,3383631),(914,1013430875927601309),(916,9298086856938037305359),(920,9298194954326089850951),(921,5030631860934739919246071394730128),(925,2064499),(926,1053964373361049739),(944,133605830647955),(946,999920077649838219),(947,1121520016837697739),(948,8634076138875594662035),(949,9335110971468037849243),(952,1094498418939207840),(954,73148793795334322962219213),(962,8634085138376321482785),(967,6715398548333900587023),(968,69521425806464304645660819),(970,1013430876665798801),(971,1080969473349263407),(972,1013428127618662560),(976,129207784562827),(989,2064626),(993,8929282580404407361675),(1000,626472924366164548418644017306),(1008,73450914547254989636092104),(1013,5030513006902502782314916965744778),(1015,10551893412126692392977),(1021,9150512907648506642489),(1030,586850681567820297040409387030),(1032,16913350842),(1033,827011049595584393299989028878),(1036,1139544861915750605),(1037,5131999338577299913829628325912590),(1039,14832836817),(1040,8781650092016033931406),(1042,11142342353119804121105),(1043,3383655),(1044,34155069282443334821085215),(1045,1445673074652561430),(1046,131953878524016),(1047,9150621011627119288416),(1049,132505379938511),(1050,1292568830941724704),(1051,3449209),(1053,1117015867454554321),(1055,3383599),(1057,36574286124865180886564896),(1059,2892063),(1060,279803768576604364068803043350),(1061,129207381934287),(1062,36573843430029008950460454),(1063,36574286196931022469922886),(1064,3481959),(1065,100617260703894),(1068,139100771680424),(1069,1139534415279677597),(1070,3547423),(1072,1058448728514674830),(1073,11142297321521979711530),(1074,11806425149669892284448),(1075,1292558934397468686),(1076,71939572589095693147291782),(1078,14508844000472858901004305),(1079,1094477525801844870),(1080,1013406134097330321),(1081,968374535870169230),(1082,11437526296992653131814),(1083,9298276039463032791218),(1084,8191349782456284356758),(1085,14508844018487257410519054),(1088,995401079087431744),(1089,1139543212648366288),(1090,914316493377355804),(1091,123709823385754),(1094,2398292919958622093326),(1095,842269349062525062),(1096,76473745650164369345388712),(1097,3514721),(1099,8781492451183856705675),(1100,8892344075504450085024),(1102,139101174333608),(1103,100949475365906288218857486),(1104,3449143),(1105,1292586425543950368),(1106,1013428677173059743),(1107,123709890896079),(1108,1139534415280070816),(1111,139102114128026),(1112,133605160050886),(1114,1139534413333528735),(1115,34154552733070276633559054),(1117,123709286916303),(1118,87421577478278),(1122,195611453197918226425913270294),(1123,9335065930524431892640),(1124,3449175),(1125,1292580927314640918),(1126,26599578080260235488083990),(1127,2547999),(1128,8966171585845470437521),(1129,1292563332980850710),(1130,74962293218737005958398120),(1132,16980353224),(1133,9150593984536427307062),(1134,2892119),(1135,9150593972441799458873),(1138,8301899612269288046625),(1139,999901932284985486),(1140,123158188507169),(1141,102815008776326),(1142,8265105217604838694970),(1143,8191142586083341156491),(1144,8191196638075298168971),(1146,932341340804694166),(1147,23878683266345928245895190),(1148,98416693690502),(1149,102816619585650),(1150,1139547611231699122),(1151,842273747645841542),(1152,1094504467595583658),(1153,2398292928205429145614),(1155,118208238706835),(1156,138554170064950),(1157,86871888756769),(1158,34155733468823776454246414),(1161,1139547611231748312),(1163,34155069304946488477171729),(1164,932341891634372743),(1167,15705055419),(1168,1917121),(1171,1040432130981970062),(1172,13208413754460270542886),(1173,19647110820264355939139598),(1174,102816284008587),(1175,134156727894231),(1176,3481969),(1177,130857655943341),(1178,1135039063399211180),(1180,8634076141075893010570),(1181,932332543839166602),(1182,71939277589826895831220359),(1183,113810124980367),(1185,968361341193633926),(1186,118208171532426),(1187,101716906614955),(1190,8633918497494601515146),(1191,138555110105300),(1192,113810124955694),(1193,2398292928205697581070),(1194,100615985488010),(1196,136352327213111),(1201,108202661326189092844003375),(1202,9335169527061367455956),(1203,129206509420686),(1205,1139543212648317098),(1208,96217938935951),(1209,1139532765609935048),(1210,999917328333758611),(1211,8191322753710150467718),(1212,109411541598346),(1213,1053955573241077907),(1215,2398328961401299927062),(1217,16980074664),(1219,999920077649698963),(1220,139104060407989),(1221,130853629173902),(1222,1071952929991499918),(1223,102266796662930),(1224,1103514963975757970),(1227,1085497268072161446),(1228,102816283967647),(1230,1013416029702013078),(1231,8302034753797106557088),(1233,9298276039463032750258),(1234,69521425950599287017750662),(1236,1013428127551529110),(1237,133605092835482),(1238,13577312604387119996945),(1239,1040449725315760270),(1241,8191349782456284315798),(1244,123709622509772),(1245,864793395117564060),(1247,136904298930380),(1248,136352328261805),(1250,15101305032),(1251,1121515067424448672),(1252,16175128798),(1253,842260551895761030),(1254,9335151511563212128460),(1255,1085491219147604166),(1256,73450729886136376067539078),(1257,8486326530506415587462),(1259,16040878255),(1260,16645005533),(1262,132506252378321),(1264,1042418959786412277015595376678),(1266,36574286156395326617550880),(1267,9150598492536249622688),(1269,8818557098109831831712),(1270,1094477526070542490),(1271,16175194339),(1272,1013431976714641568),(1273,8892402627248079315142),(1274,126447528566823),(1276,1013397337668722827),(1279,963886330949066886),(1281,3579082729848245190688),(1282,12987016787981636993041),(1283,1094477526070411414),(1284,1094496769738989718),(1285,1139539913240846490),(1286,76171219038350535755956428),(1287,1094498969164882074),(1288,1008911873942495263),(1290,1058469621786099919),(1291,136905573990569),(1292,999917328870744214),(1293,36572404367797585294180384),(1294,1292581477406097430),(1295,26599578134303431016529942),(1297,1135043461982658740),(1298,1292586425544015904),(1299,122059885224090),(1300,806231205188165770),(1301,1094498968359362743),(1302,8302034753246612430993),(1303,1071983718934585510),(1304,8634076146573720010956),(1305,16926990841650492131688462),(1307,1040432130444902538),(1309,8670992147220174094495),(1310,131955220553809),(1311,1544788004408262688),(1312,29319698144468883111936022),(1316,623997044361407779714067169424),(1318,999920077314154635),(1321,1139541563380875469),(1322,87971601817742),(1323,29319698112943136233275424),(1324,26296202859679909463449626),(1326,13577312604388730871887),(1327,26599578080272879938953242),(1328,8966176068551893532811),(1329,71939757254709658328088714),(1333,279805884750272098667825020966),(1335,999886538786586657),(1338,62870636635062723996123271),(1340,589328980125787105439929417928),(1341,7600923328665922953231),(1342,1121520017039089872),(1345,10551929453568162258970),(1346,75264487744112722557165768),(1349,549706433878633453079281008662),(1350,138554170409056),(1352,9187550532427432263849),(1355,16175161566),(1356,7600923336362504347663),(1357,616567892931446430686386995406),(1358,1139547611231781084),(1360,1080992019110232231),(1362,100957481266335730660638790),(1363,29319845722928921377816598),(1364,9298276039463033012434),(1365,75264118786712700272099528),(1366,184172560121888),(1370,11437373169657520209951),(1371,74962293209729256948105416),(1372,139104530301141),(1374,4464634540573453647904),(1375,4464580488581832179744),(1376,1139544312227045589),(1378,9335137998013805789329),(1379,1013431976244936864),(1380,9298240006267967496396),(1381,8191160601031942029459),(1382,1139544861982859464),(1383,100949475365906288218857546),(1384,98416425255046),(1385,118208171499662),(1386,827009236169709322316370542671),(1389,968387730009702535),(1390,8892344075504718160017),(1391,1013431975707648145),(1393,175933739245600),(1394,4888650045273050160963861810184224),(1395,128652525150224),(1398,34156139369251542462447686),(1399,68009899714168029969629340),(1400,1139544862318362829),(1401,8929066404873044705419),(1403,188570606698528),(1404,129207381917903),(1405,15772401871),(1406,15772426447),(1409,1139547610761756872),(1411,34155991687204313848217632),(1412,138554169753616),(1413,1013428127820030159),(1414,1589819052812550214),(1415,1085498367919333575),(1416,1085498367919333552),(1417,5111642644108036047927687804731526),(1418,1139544311555875029),(1419,1117027412662173850),(1423,116008611299462),(1424,129205167022126),(1425,132506923581645),(1426,74961665957369359715942550),(1428,1058467972988002443),(1429,1058467972988231819),(1430,1071983720075436198),(1433,8929066404872709161106),(1434,76473450479736795956920521),(1435,29319845686869884500394006),(1436,1139543212648243401),(1437,8929224051753341321418),(1438,1090000317541171405),(1440,1085491220020125856),(1441,12618036865563303231567),(1442,106115422912680),(1443,67103352950436192593264778),(1446,1094477526137757862),(1448,968361341193699466),(1450,129206508961863),(1451,15772475614),(1452,132505379938449),(1453,136903762043084),(1455,76473708761182573151494313),(1457,1094496770006950035),(1459,102814740201606),(1460,1099011913835569335),(1461,1090000867967975594),(1462,9335142501614372888763),(1463,9335147004664445804751),(1464,181970382438406),(1466,1121529912375042229),(1467,16443654365),(1469,1121523865061089449),(1472,9335174030111171870889),(1476,842273747646120104),(1477,8523238036351483216022),(1478,9335174031209408135340),(1479,133605830877331),(1482,1139547611231625431),(1485,123159866687693),(1487,999914029798981786),(1488,1121529911972421813),(1489,73450729886136926427529384),(1490,85771571175457),(1491,76473745663680668939722921),(1494,9335174029561080512725),(1498,34154552692529633180205070),(1499,1121530462131069129),(1500,1121530463204868153),(1501,1589832798117167152),(1503,10551929453568162258958),(1505,12550627462),(1507,121510599155912),(1508,1094503914618151051),(1509,8966117537701804040339),(1510,1121529913046376658),(1511,1094496768799236243),(1512,1139543212648243404),(1513,8781582533071002132619),(1514,1094477525197996179),(1515,8302034753246746378385),(1517,34156139369260888915304480),(1518,12987052816778589241376),(1519,1040450275608486035),(1522,1058469622054576282),(1523,1094493471136932041),(1524,9335174031760506552529),(1526,1121520016837714127),(1528,9298280542512569057464),(1530,76473708761184222754242733),(1533,116009685147786),(1538,279798327561762288056119066655),(1539,1842004685268148230),(1540,71939757259213806973010062),(1541,123709890822301),(1542,102816485294234),(1546,12953387165),(1549,69520872399639044158505094),(1550,8781546491630270398599),(1551,122060556288147),(1553,614086269754247219197479911584),(1554,1117027412326662344),(1556,127243907148985244444270679),(1557,1121529913046163637),(1558,869295894964723857),(1561,1139543212849496237),(1562,9335092949373081411738),(1564,138554572169328),(1566,8966171584196203159758),(1567,7932942212797027139718),(1568,8265082710607321956496),(1569,999918428382363802),(1570,116009148244110),(1572,1135012671227568284),(1574,8966135548799832473746),(1575,71939720181062681064857742),(1576,133605831139506),(1577,8966135551548611543186),(1578,7932942225441410891910),(1580,1040432681274695830),(1581,1441187618107924497),(1582,1135039063399309484),(1583,968376734960574611),(1584,1071970524324905102),(1585,87971601719435),(1586,8966158070098450612428),(1593,138554573168844),(1594,1523827),(1596,1040449725516693654),(1597,8523395679932774949014),(1598,1058467972115931278),(1599,1925327),(1601,117659959222411),(1605,8191178614880360054922),(1607,8302034751047991951563),(1610,8486511180284925698087),(1611,9335146998065966678170),(1612,68010268703105896915665053),(1613,1049465171377447046),(1614,1035947225669755014),(1616,9335174031210683580598),(1617,1071985919098724522),(1618,927828394320977935),(1619,12322888959833724805134),(1620,102816283992218),(1623,12617969311018801094687),(1624,129207717437594),(1625,71939609680763667063554182),(1629,8781708627814932406441),(1630,1589895470011703334),(1631,139104597278893),(1633,9335124487216131694765),(1634,1139539913509036205),(1635,833262149740863630),(1638,136905573990581),(1639,100949106403997718168330257),(1640,968374537145409671),(1643,8191322738864864575623),(1644,9187478466036227449016),(1645,7932816108707785031814),(1648,968383331963191431),(1649,106114953125934),(1652,435806883542358030672054009992),(1654,1022418831984132266),(1655,1121502421430042769),(1656,67103352950441142543171730),(1658,6494042137350181625991),(1659,788223404620783751),(1660,123709286916241),(1662,1071953480082710663),(1669,1058467972987986059),(1671,1139543212648267957),(1675,8892344075504718643412),(1676,9298167937122211668057),(1679,129206240559238),(1680,129206576603278),(1681,15503966415),(1682,138550948642846),(1686,136354474958935),(1687,128657894359136),(1691,1080981022584717456),(1692,136354475982937),(1694,616567892525618061064776859854),(1695,1058448728514699406),(1697,824257699600760999),(1698,15772401839),(1699,837756402579759239),(1700,122056126210131),(1701,123155906691105),(1702,15503966383),(1703,123705796829338),(1704,68010268698602847581364384),(1706,7600878300365559554063),(1707,12987016787981637378080),(1710,871584749912597875665628561425),(1712,108202698242195238399959087),(1714,9298194954321929101383),(1716,1094475325906346131),(1717,7121168378859754864656),(1718,9298276032309361516649),(1720,74961702850856957110714528),(1722,72543851211627149206864016),(1723,129207381909585),(1725,6789226074074862731402),(1728,8191291231260732743815),(1730,76171182144862937689718954),(1731,9150639029324163661929),(1732,71032878404550149320851595),(1733,26297162157928485549760526),(1735,8892389086209204658342),(1737,123709823729818),(1739,15973753047),(1742,1949911),(1743,1013431426757615773),(1749,1053957225595887754),(1750,15101190319),(1753,1058467972317143179),(1756,109413756493959),(1757,1094477526137757831),(1758,6899911046515666509959),(1763,8781708649257020006602),(1768,1040432681274720431),(1769,4929207435329514336233676187443334),(1771,13208413754460270772262),(1773,968375087236694151),(1774,8671010152272834715817),(1775,8781492448984833540251),(1776,1062978719843958957),(1779,136352328237113),(1781,133605092581515),(1782,16040878126),(1783,100617260720278),(1784,8486430115490425069607),(1786,100061396852759),(1787,1139547611231748280),(1788,1916987),(1789,1917114),(1790,999917878961627271),(1792,16175194158),(1793,15704998003),(1794,131945757810735),(1795,117651435413527),(1796,117659958239255),(1797,255032272593907155633241767950),(1798,9150620988537844391975),(1799,133605092442262),(1800,12322780866295170981919),(1801,133605092892873),(1802,100949106358957323512569887),(1803,11437373169657520111647),(1804,1139544311555645621),(1806,1441214007527989280),(1810,67103352950441142543343774),(1812,932338592696614958),(1815,1013416029702013070),(1818,1094496770007195795),(1821,1892559),(1824,132503030833198),(1827,8302034751044568981649),(1828,91278068836016347458822161),(1829,13577312602188029632529),(1830,1396207697397170198),(1831,123708011421850),(1832,16175055023),(1833,792729753094307879),(1835,9335137998015349260457),(1836,15237276345301798739990),(1837,123709823795354),(1839,1139543212648267893),(1841,136904298963161),(1842,1396217593001820182),(1844,7464674484083645453358037196857361),(1845,9335174031210683621558),(1847,1139543212648169648),(1848,5132066197314535769344030648262835),(1851,14508844018487257410486286),(1854,623997044361407791257462661287),(1856,9335147005214604058805),(1859,9187491980683265974429),(1861,9150404801458388541468),(1862,76169411027718040785748122),(1864,51683312953622706023219214),(1865,16040943662),(1866,128658297012326),(1871,9187573052623585460403),(1872,9187451442788792991913),(1879,9187564047073396727953),(1881,968374537145081902),(1882,136351656190009),(1883,117659959279639),(1884,1135040161904246923),(1885,10551893420373096783894),(1886,9335169524304802873450),(1888,105563720744993),(1889,279803768724178326555694850080),(1891,15772401710),(1892,1072111387911702669827462397966),(1895,1058470172212813997),(1896,138554572750960),(1898,9335174016363987919017),(1901,8302034751047320739985),(1902,626472924476808986263375249577),(1904,1022572930636008767783925579855),(1905,138554573144176),(1907,1139543212648112304),(1908,9335174031760842121447),(1909,626472924366146531820909822121),(1910,1089987120515678387),(1911,8855364983771751915550),(1912,123158188392481),(1913,569519521387309359251695526038),(1914,7600761173241753772063),(1919,128656686399566),(1920,136355146842232),(1921,128655343992862),(1922,11807033199941621514272),(1925,138555109621880),(1926,11807033205447031390240),(1927,16912957547),(1928,128655344189494),(1929,9298023790048297885727),(1930,138554169868318),(1931,120960373178443),(1932,8855364976073895190575),(1933,8486322008206566809616),(1934,138553499009120),(1936,86867928686625),(1937,9335174024610325127337),(1938,73450877460084016599351430),(1939,86871888371745),(1940,1523837),(1941,2064570),(1942,131957100331120),(1943,15827815375333176762400),(1945,8781699614017601216678),(1946,1982650),(1947,113252852031503),(1948,2064618),(1949,86866720579599),(1950,8855473083357954695207),(1951,1121502421430018193),(1953,16913014941),(1954,72544035498842526474166311),(1955,12987516696336636960800),(1957,138552827338838),(1962,31131869222130632009891854),(1966,1040450275608486038),(1967,8781708649256550097035),(1968,12987016787981905428497),(1974,111225640025575111036100625),(1975,1917043),(1978,1932097572630626336),(1979,8191178615430451437703),(1980,8191178615430451536017),(1982,842273747042107549),(1985,117658348609675),(1987,238048629882912),(1988,599233709365889761165228261514),(1992,157784281120800),(1993,34155733468823776118824992),(1994,10588822942266880737311),(1995,129207180583113),(1998,842274297670353043),(1999,70730351729650729529532554),(2003,1121496924475957398),(2007,26297162157915291007500302),(2010,1121530462198112440),(2014,589330187723265483283583090826),(2016,569519521055146351141120532624)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2546780 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2404d8bdf0c75 0x12dc2f945899bfa 0x18d43af83970726 0x142d3809b0eb6) (w 0x2514050811d02b2 0x28626b801f0a96 0x5640508dfd0011 0x251400f84d7023a)) (q (w 0x5e43418c3e8143 0x28626b80a10e46 0x3b42d0c9ab1665 0x5540a9804d0096) (w 0x28408c800709ae 0x3b243688ad48b4f 0x12c3a783e30b42 0x18402681490116))) (q (q (w 0x464003874d048e 0x1c2d045cd82b6 0x1a40b483c28b43 0xe0c1ca874f07c6) (w 0x1d643a682470b42 0xe5a0b4c74307fa 0x31540b481fb1bd6 0x1c8c2d381750b9a)) (q (w 0x284001811913f2 0x1d6400f854b0e8e 0xbac3a740a187fa 0x18fc12287570233) (w 0x18e43af83f70e46 0x2843a5874d003e 0x1d1c0fc8dfa82d3 0xfde05081e102d2)))) (q (q (q (w 0xa0c2a5c9010eb5 0x66413d82bb0426 0x1ae411a8869131a 0x1a7c31f87570b6a) (w 0x1d0c1298c5b0d56 0x23bc0b8872301ae 0xff43ac84d70a72 0xc050874b0e9a)) (q (w 0x3cd20b8c3f70e92 0x5a40f287570a5a 0x2843a581710e8e 0x5c670989c482d3) (w 0x46c26b8a6f02d1 0x5a408d887282d3 0x1244d58f3482d3 0x5a60508169009a))) (q (q (w 0x5a44a28a091e69 0x28600f84d70142 0x3b040b4c4cd0a09 0xcac2e341e582b6) (w 0x12dc14f42138c3e 0x3cd400f8dfb1e56 0x16d46ef8372846b 0x1d1c11d81f71b66)) (q (w 0x18dc70e832f0eae 0x3b0409f86750d56 0x109c50484b901ae 0x1d6400f84d70776) (w 0x2843a2874d07fa 0x1d1a129c75f046a 0x94c3dd427b8b36 0xa44496800884a7))))) (q (q (q (q (w 0x1da2141c3bb1796 0xa0c6788e250542 0xe0c3a783ab0e8e 0x26ac1a3835101ae) (w 0x22c42138a09138a 0x8d405087451d82 0x12e426b801f01f6 0x94e25b82530f76)) (q (w 0x2732141c3130309 0x35346a284670886 0x1d3c2a980750e8e 0xfe467c840507fe) (w 0xf6c0f2874507fa 0x7c26b82530a06 0xa0c28241e58142 0x8d412980a103ca))) (q (q (w 0x1d5a050c4d7003e 0x1d7c31b87bb053e 0x7c12980a103cb 0x94e4eb892e8143) (w 0x19c1f182490d31 0x1d3c3a3819d0a82 0x2d5c57e8d450eaa 0x284018874909ae)) (q (w 0x1d7a141c3fd0eb2 0x28431b832b8612 0xa0e3ae82830eae 0x60c76d89c50a09) (w 0x28400f84d706a3 0x14140b887ba8757 0xa0c3a2817b0a12 0x28400f83ab0e46)))) (q (q (q (w 0xa0e050830909ae 0x1eec1d5c3090141 0x109c19a8cd887ef 0x28414184d7138a) (w 0xb945a2433587ee 0x14244e3817117e2 0x28400f84d7066a 0xeac0f283ab0506)) (q (w 0x122a00fc235003e 0x7962c78b39099e 0x3c8211ac36d0eb5 0x1da141c75309c2) (w 0x33dc3a340779906 0xcd6650875a85cb 0xca40b6810b0109 0x2160b787531e42))) (q (q (w 0x3caa1b6cf9f0011 0x18d41b6875b06d6 0x3240f1875f010a 0x3de403b83bd0012) (w 0x42c0ad815302de 0x5b414187531e42 0x5b414185490652 0x56c194816f1e42)) (q (w 0x31443ad40778ea6 0x5b618e8f42810b 0x220b7c0770e9a 0x5ac6318683120e) (w 0x56c26e816f1e4e 0x3cfc60a416f8ea6 0xdae26a86528507 0xdb639580670f3d)))))) (q (q (q (q (q (w 0xeae39f80670fc5 0xfde39f8d5d0ff9 0x29021fec9f50db1 0xf221ffc34907c2) (w 0x325439a80e100ca 0x1bb450243c98f46 0x2efc42e8d2f08ee 0x4b478083cb00ca)) (q (w 0x33c72d44439e5a 0x12dc15382970196 0x7404d452d802e 0xc44ce8e2f1906) (w 0x20241248e0a8a93 0x1d422a9c065102e 0x3d543aa45a1803e 0x173625b8e5a8b4f))) (q (q (w 0x17a42e7c5fb0eb5 0x16822ebc4170a1a 0x2d6c77545e581c2 0x17ee08d869a8bd3) (w 0x2c5a158c3e30561 0x1a2a300c92f082a 0x7dc60685b51a7e 0x5c43783968c13)) (q (w 0x1d6a1cbc007000a 0xb6c3ad460b97aa 0x185e150874685b7 0xc2c0a6854f0955) (w 0x137432886030262 0x4b417084df1e72 0xd1c57b84568c33 0x23a40e7874d0a76)))) (q (q (q (w 0x1d443288eb705d2 0xb3423884d509c2 0x137479c83090c56 0x17b4096829105c2) (w 0x3ce20e7c0170c32 0x73c2a7853b9306 0x285c29d41cf825a 0x18642f6812d039e)) (q (w 0xb3476e41cf802e 0x75c36f86b3065a 0xc4c238874d1d82 0x4c420b830b029a) (w 0x1d4418486030b96 0x135427084dd0522 0x18dc400413189be 0xa4619b83491aca))) (q (q (w 0x144c17081311e71 0x4c600b812d039e 0x352a0e7c0770e99 0xa0e2748f270506) (w 0x1fba12cc2591b1d 0x1d3a29dc3e11146 0x109c3ad45ed9e76 0xa26144875a884f)) (q (w 0x1d6a146c28d0eb5 0x17d43ad46078c0e 0x17de2fb875a8beb 0x1d6a2fcc5f90eb5) (w 0x21bc3ad45118a22 0x145e2ed85168c33 0x1d6a2f8c5f10eb5 0x176c14c45eb8bd6))))) (q (q (q (q (w 0x180e301875a8533 0x1d6a210c4210eb5 0x176c21744238846 0x10b6216875a885f) (w 0x1d6a215c42b0eb5 0x18143ad45ef8bde 0xa5614a875a8c0b 0x1d6a149c2930eb5)) (q (w 0x26ac3ad46278cfa 0x19762ed89908cab 0x1d6a28ac5db0a29 0x283c3ad46639456) (w 0x19ce554875a8cd7 0x1d6a33bca610eb5 0x2b043ad467d953a 0x1316262875a8cff))) (q (q (w 0x1d6a340c5db12c9 0x2ae43ad4683962a 0x1a2e458875a8d0b 0x2cea346cb950eb5) (w 0x176c5b6468f8bb6 0x1ad65ba875a8d33 0x1d6a35ccba30eb5 0x176c59e46c9979e)) (q (w 0x13462ed84d08d9b 0x1d6a369cbe70eb5 0x314c3ad46e996c6 0x116e22d875a8dd7) (w 0x1d6a377cc2b0eb5 0x176c57946f1992e 0x1c262ed8b768df7 0x1d6a385c8770eb5)))) (q (q (q (w 0x268c3ad470f91fa 0xeee1dd875a8e23 0x1d6a38bcdbb0eb5 0x2da43ad471f969a) (w 0x1cfe6fb875a8e5b 0x1d6a3b4cba10eb5 0x37ac3ad477f989a 0x149e293875a8f13)) (q (w 0x1d6a3c9ce130eb5 0x38643ad479b9c1e 0x1afe35f875a8f3b 0x1d6a3d5c5db16d5) (w 0x3a043ad46b78d6e 0x1ece735875a8f5f 0x1d6a3dac5db1cf9 0x38d43ad43a5874a))) (q (q (w 0x1efe6e9875a8f77 0x1d6a309c5db0c25 0x1dc43ad47cd8fc2 0x1f5e76e875a8ee3) (w 0x1dd23f0c5db1d71 0x27443ad47758bb6 0x1fbe5c7875a8fcf 0x196a402c5db1491)) (q (w 0x1d843ad465b8bb6 0x203e61e875a8ec3 0x1d6a2d2c5a50eb5 0x27843ad482398ca) (w 0x20e674f875a9063 0x1d6a41ecf250eb5 0x27b43ad4841974e 0x21562ed8f88908b))))))) (q (q (q (q (q (q (w 0x1d6a2e5c5cb0eb5 0x39c43ad48579226 0x21ae468875a90bf 0x1d6a312c6250eb5) (w 0x14dc3ad4097812e 0x1f0e2ed87c28a6f 0x1d6a087c10f0eb5 0x176c599486f940e)) (q (w 0x11262ed844890e7 0x1d6a239c4730eb5 0x2f343ad40e781ce 0x8ae2ed822a90ef) (w 0x1d6a0e2c1c50eb5 0x2e343ad40cd819a 0xa7e14f875a90fb 0x1d6a162c2c50eb5))) (q (q (w 0x5343ad420d841a 0x9462ed8250829b 0x1d6a160c2c10eb5 0xa143ad425b84b6) (w 0x2be057875a850b 0x1d6a0f5c1eb0eb5 0xc943ad437586ea 0xe761ce875a864b)) (q (w 0x1d6a298c5310eb5 0xdcc3ad430b8616 0x21fe5e4875a86e7 0x1d6a444ca090eb5) (w 0x176c776439f873e 0x22565b7875a9117 0x1d6a2aac5db0aa9 0xf3c3ad447d88fa)))) (q (q (q (w 0x226e6b4875a879f 0x1d6a119c5db0465 0x11343ad445188a2 0x94e129875a889b) (w 0x1d6a0b8c1710eb5 0x4c43ad45db8c02 0x180626a85048263 0x1d6e272811d19ad)) (q (w 0x123422e837f0051 0x14541b9437f964a 0xc140cb88971bba 0x7dc4758c0d0b6a) (w 0x117454b84ae88bb 0x11763ad84e50612 0x1c42246c5af1b39 0xc0c6a685130bb6))) (q (q (w 0xc2422e803109ca 0x30fa2edc45d1ede 0x20140b847118d36 0x120445285050a12) (w 0x5c6272817b0a72 0x1c463ad84e50e21 0x9c2402c45d1edd 0x109c004838f09a6)) (q (w 0x144c057875b0caa 0x20146a6817308fa 0x176c0b8871109ca 0x2e4184845d091a) (w 0x4543ad89ca815f 0x24e2057c0af0173 0xabc06a4115884e 0x11a4068844b025e))))) (q (q (q (q (w 0x39462f82950856 0x85c27d40d189ca 0x4cc28a80590c9a 0xe5c1b9862f1a9a) (w 0x2bc3ad84e518be 0x3563ad80090172 0x544589864b04a5 0x1d6c21382710266)) (q (w 0x139434d8089015e 0x7d4180810d0df6 0x31e2057c0b901aa 0x21a205cc1170852) (w 0x16d4001808903f2 0x436469814481ab 0x295a097c1931121 0x1a647b7415187be))) (q (q (w 0x10fc347417189ba 0x267475b4173893a 0xed406141f981ae 0x2f4420540c3868a) (w 0x28c41a2829f08f6 0x16943c984270752 0xabe06585f684a7 0x391a1c7c10b1a9d)) (q (w 0x354403643b582fe 0xfc43cc440b8302 0x6042058c0b0996 0xe3e0ba838e87e3) (w 0x3a1c5f68c990c01 0x12ba205c4d90302 0x83c588444b8a22 0x117646c859d13de)))) (q (q (q (w 0x14fc1e083db0bb1 0x21444b185210ad2 0x9f415a86a30e06 0x32543fa83490022) (w 0xacc46f87f70fb2 0x17641ed84ee856b 0x2134352853f1126 0x68223dc2d310ea)) (q (w 0x4413e847b0622 0x67423b8ee70952 0x167458885af0e8e 0x3bfa23dc34911b2) (w 0xc4474a448d8622 0x1d1c15a848d08f6 0x16bc2d5875d0636 0x83c5888ee70b5a))) (q (q (w 0x236425b859d0ea2 0xad44ec834c856b 0x1d8425042b588ba 0x443a8445d8efe) (w 0x27bc22e86a9084e 0x32fc5fa86510b52 0xad410782b30622 0x34bc0ed89e488bb)) (q (w 0x14fc1f685a51e02 0x20cc5ac89dd1882 0x2c4461985d307b6 0x17f422e85ab0a96) (w 0x32fc18d820f0416 0x1a1415a831f0622 0x2fa42ec41db8b3a 0x12fc1078b030aa2)))))) (q (q (q (q (q (w 0x16740ed81c50c06 0x76e188812c838b 0x31d2105c5fd0c3d 0x27ca0e2c1c50622) (w 0xb4c55e42b5961e 0x5ae0b5875287db 0x50a1d7c5cd075d 0x10d45a1445d943a)) (q (w 0x10d636b83df1dc2 0x2143b080c70f35 0xad41a2447b8dd6 0x1444591858f0d0a) (w 0x1236169832c856b 0x239a257c3e109e9 0x12a420944bf89c2 0x13961f489ac8997))) (q (q (w 0xf4227dc0c9127d 0xd12290c07b07de 0xee428b8a2f0846 0x14f426f89670802) (w 0xa621dcc01d0b6e 0x21cc4a68201032a 0x15a631b87408aa3 0x242431b85530e81)) (q (w 0x16ae68c881c8b3b 0x15a2058c2150161 0x8561f4873907d2 0x20040ce824910d9) (w 0x15a640587a70e72 0x11d42d7c479013d 0x176420385ae8bb3 0x1bc78d814a8b5f)))) (q (q (q (w 0x2343a3878f00ca 0x100201bc2f1006e 0xf422ecc5ad1066 0x107c45d85db991e) (w 0x108c45d44e389c6 0x139c57d8f6e8c3f 0x2f4a30fc61f0b5e 0x524271468f88ca)) (q (w 0x139c22f84650a12 0x3c320a4c61f0b5e 0x38bc0ad86b30f2e 0x126c3ca89eb0dbe) (w 0x10fc3b384550926 0x1d1c2d685db08e2 0x946c0840107a2 0x5243a889ff0122))) (q (q (w 0x16bc273841701ae 0x2a120a4c4790c3e 0x10fc0ea44e38682 0x16bc27383bf0bb2) (w 0x176e0a4875283ab 0x100422a83db147d 0x35c3a880f71a72 0x16bc27380c9082e)) (q (w 0x3ce2200c4790292 0x32407b840103aa 0x1a2a0eac5ad08f2 0x3dbc0ea845f08ca) (w 0x3dbc21141d58bb6 0x7561c981d48803 0xe542d780eb163d 0x9401183b888bf))))) (q (q (q (q (w 0x117c064847901ee 0x10bc1858f388047 0x399448443b989c6 0x9f42f7885f0c56) (w 0x1b7c00b812d0d4e 0x122422a842f06fa 0x105c1dc8471087e 0x2734484437d8ea2)) (q (w 0x1a9c13e85ef056e 0x115436f8f6f002e 0x35c1be8de71a72 0x5242d784e7082e) (w 0x8c06484930ea2 0xe4c23c845f03aa 0x8547714023870e 0x1d4c2f784f5139a))) (q (q (w 0x115436b86e3002e 0x52420b80d71a72 0x247c09641d58ea2 0x100421785d903aa) (w 0xe4c24d815502ee 0x3dc24983870122 0x8c23c84e70192 0x37ea011c45f0b5e)) (q (w 0x2a2c3a941d585d6 0x207c1bd86291a72 0x1d4401283d1173e 0x2534213883d0bde) (w 0x32406b81d50aa2 0x16bc27384a30292 0x8c63085bb05d6 0x11e44ff402388f2)))) (q (q (q (w 0xbac20380230006 0x8e2d780c9127e 0x259c0a4c98f002d 0x4740a784790192) (w 0x46c4bc80230b5e 0x8e2d780c90046 0x941ec849b02a9 0x16bc2738b1f0122)) (q (w 0x320a048c02302b6 0x8c0ad84790d1e 0x16ba048c5af0122 0x4740a4414f89f6) (w 0x139c064814f02aa 0x16cc011815b0b5e 0x3dba011c4790122 0x276425240919646))) (q (q (w 0xb746de8460829f 0x49402b41d5832a 0x19bc33380a30282 0x15c34b8e4880af) (w 0x16342c586bd0cda 0x92417684370b8a 0x2ec000800c80af 0x50c0a080a5002a)) (q (w 0x19a442e86710446 0x281427980570e0e 0x24c473440018492 0x437686e70cd2) (w 0x19bc05140018492 0x21ec41280390d2e 0x184000824903ce 0x71c0118f5c8003)))))))) (q (q (q (q (q (q (q (w 0x564ec85f6801b 0x14fc1a78e5f07d9 0xe62c785d31dce 0x15e43c80d7166d) (w 0x1b4a051c53f0415 0x109c1c989731f2e 0x3dbc1c98418814b 0x4961c68a628177)) (q (w 0x135425b8b391a2d 0xf6c02b41c78682 0x138459440578952 0x3604a800c83cf) (w 0x6cc0e88b670251 0x8f42ef89e4812b 0x74626e8d448253 0x4a61ef85410251))) (q (q (w 0x28c204cc1d50131 0x2d642ea41d589a6 0x85612b8cf48417 0x65a11ec8350281) (w 0x841a288d90c22 0x196c4e4899703a2 0x6d423c82590b1e 0x395c4c140219ede)) (q (w 0x95e7b7873b03a3 0x10f212cc4b90a15 0x16cc56483931b8e 0xd3e2d9893c85db) (w 0x3ac1bec07d02b1 0x239c63a4387823a 0x48a1dcc4dd00c2 0x26ca1f6c4a3183e)))) (q (q (q (w 0x2d1c58144018926 0xc34327861316b6 0x194c200856d0c5e 0xe3463a873b09ba) (w 0x6dc28a44019ede 0x6de43080090832 0x1d1c1dc834f0bd9 0x100426e8975036e)) (q (w 0x247b7806118ea 0x137463a840112ea 0xd3e2f68746836f 0xe4c004811f0542) (w 0x13747b78ad112ee 0x31d40db8943036e 0x3ac2cd834e8543 0x6dc150802512ce))) (q (q (w 0x9663a80611ede 0x7ec595864d0f55 0x3dbc012839918ea 0x1952012c73b09ba) (w 0x64402f41b78726 0x385c01d80fe80bf 0x1a9c5418bbf0576 0x194465d40ff90ba)) (q (w 0x35c1648eb68543 0xee612e8746869f 0x10063eb85590e7d 0x18c2203c5111521) (w 0xa840fb86271e66 0xa7a22fc1910ca2 0x17d2232c4270a4a 0x5c28886250146))))) (q (q (q (q (w 0xadc15c827d0332 0x2042051c8a1106e 0x24090805112e6 0x286423780cb06be) (w 0x137400b84270f36 0xd141ce8c7a80a3 0x109c237449b89ba 0x11a21afc4dd06be)) (q (w 0x13741ce849b0842 0x1e6c47c8084873b 0xd7c1ce8ca30f12 0x1d1a1afc5110b62) (w 0x15cc34040af815e 0x1944107805e873b 0x83e22f819680bf 0x1d0c3a280670349))) (q (q (w 0x137c376885d0e9e 0x19e26a84e102ba 0x19c3a984af0e9d 0x137426f812d1a72) (w 0x1c8c26a84e102ba 0x2dec0e9846080cf 0x3ec30441a585c6 0x74e5df8a8300c2)) (q (w 0x108615b88cf027d 0x3dbc00b88fb1e59 0xbac28080f888bf 0x12960da889a8937) (w 0xa162738afb0509 0x2f5a239c4730ca5 0x44c42244af89b2 0x139e26a89f089c7)))) (q (q (q (w 0x222227ac4df18f9 0x136c29c44fb89ba 0x9de26b82768a03 0x7e226bc1650a75) (w 0xc44c741f98062 0x149626e87be8a17 0x146a29cccc50b25 0x13741cf451b8b72)) (q (w 0x45626e8114873f 0xafa05ac1910169 0x26a44e242bf86a6 0x14ee14b801086a7) (w 0x154607088cb1505 0x1ea43d18f610e55 0x1d4c6968a8a8ab3 0x327464d88571d6e))) (q (q (w 0x3dba2c5c22b0ea2 0x327418a458d85d6 0x1d1c1e48780862b 0x9e41bb86288793) (w 0x13dc1ed83f707a2 0x3843c5427989e6 0x116431488db08ee 0x1d441a38c9b08a6)) (q (w 0x1e0c7b6878a87ef 0x2efa2c9c7870e4e 0x110c01bca83006e 0xdec314859301c2) (w 0xfdc1e88b9f0e92 0x217435386d71262 0x9e437686e30dce 0xc541e480110bde)))))) (q (q (q (q (q (w 0xc2c684270ea2 0x16b417581a90e8e 0x16dc25184a9082e 0x8c343847918c2) (w 0x352c1ca84df094e 0x137c25380230d0e 0x1a9c01b4279872a 0x3c54408890910ba)) (q (w 0xd1c75b84590dbe 0xf4448587510456 0x12dc45384b906a6 0x105c011868704f2) (w 0x318425384a30b6e 0x11e41ca800709be 0xbac79c403785d6 0x12dc32a858a84f3))) (q (q (w 0x12dc26180350946 0x108c343852104f2 0x129c25185b70046 0x137c01b858d18c2) (w 0x11e41ca80070006 0x34940b28f1c806f 0x1ec6a54279853a 0x308a18ac0370116)) (q (w 0x4d4036840b088a 0x137c25c83eb093e 0x22c022807b072a 0x242c18a815b006e) (w 0x11601b808b00f6 0x137c4e288a7057d 0x242a036c5b70352 0x2c2c28341358972)))) (q (q (q (w 0x11418a8135093e 0x1ec1ca84df02b6 0x128a022c0370116 0x1d1209ac39509be) (w 0x1d442388eb708ba 0x16742b442bf882e 0xc540708908862b 0xf463a88747062b)) (q (w 0xe544e780f91e2a 0x11403d81a908f2 0x4d403684b7114e 0x16021fbc0370116) (w 0x1eb2205cf1518e6 0x161c12486290496 0x1cac3d4850d0bd6 0x362c3d085810f4a))) (q (q (w 0x12c03d840b07a2 0x105c3a884b7096a 0xd1c00384b3085e 0xafc1fb8377079a) (w 0x184045804500da 0x11e40d48747006e 0x1b609a89c5072a 0xddc0368afd1419)) (q (w 0x229c4e283f7079a 0xdc09a84b7096a 0x1b61ca84df094e 0x1b4253802306a5) (w 0x1b61ca84df026a 0x3428a87a11edd 0x137c1ca86550946 0x1e9c1f48000801b))))) (q (q (q (q (w 0x1922000c72b0f52 0x23642218d8b068e 0x1d1c4088f111e06 0x22c03d80610352) (w 0x1d440368045006e 0x105c2518479001a 0x4d61ca84df094e 0x34b4545845d0f01)) (q (w 0x326c64e88571d6e 0x1b40228061186a 0x22c23c80030ea2 0x34003822b006e) (w 0x128c2538441082e 0x15c2125c4df072a 0x1e1c3938783033a 0x24c427242bf8eee))) (q (q (w 0x159c3a68f1b1e7a 0x15a473b86d90cf6 0x1e5c03080e1177e 0x25c1e482bf0002) (w 0x1d1c184824b0a9a 0x22c03d80610352 0x1d440368045006e 0x34003822b08f2)) (q (w 0x129c25184410952 0x609a839509be 0x4d61a38d8b1211 0x1ec03083150a9a) (w 0x343a88045006e 0x42518441082e 0x11e41ca84df094e 0x25a125c1a90e8e)))) (q (q (q (w 0x1840d4824b026a 0x11e43a88045006e 0x105c00680070456 0xe5426f84a70946) (w 0xdc04587450002 0x236c58684f68003 0xd1c64d86290f5a 0x1d44419854d0936)) (q (w 0x17ac1db83630e8a 0x12c2c083a50f42 0x12a422080010b66 0x8ac25384170946) (w 0x114036800d000e 0xe5423c80370116 0x228a04bc4df0006 0x4d624d8bbf07b6))) (q (q (w 0x15641f482491775 0x25c09a872b0f52 0x1d142c387510e8e 0x42d9804b0b02) (w 0x129c20b84a30952 0x22c022806d001a 0x6a401b806100f6 0x25e26f839508f2)) (q (w 0x1e8c1e488330935 0x41d28745012e 0x128c11584170882 0x1b40068751094e) (w 0x1ec025808b008a 0xe5400384df006e 0x432000c1a908f2 0x15c39a8c9500ca))))))) (q (q (q (q (q (q (w 0x24d41f2815d0e8a 0x9f414b80d7032a 0x285425d844d1366 0xecc3a485a5084e) (w 0x34846c4851501fa 0x137c2d987a10b02 0x1d1c23c8395000e 0x44402780fb0352)) (q (w 0x408d81210092 0x340038148801b 0x3623c80010242 0x408d81110069) (w 0xdc1fc890a806f 0x16dc1ea811b0222 0x402484df001a 0x46c3a24037872a))) (q (q (w 0x11dc69740458002 0x4b4780889514be 0x3ec1d288111e22 0x1d441ea8121009e) (w 0xf641a38479135e 0xe5426f800d0b6e 0x11401b80010092 0x12c0908e028097)) (q (w 0x12a426340578002 0x105c4b9884b142a 0x48407d80e10aa2 0xf6c1ec83471042) (w 0x1d44022803707aa 0x13c2c080fd135e 0x4024839500ae 0x94426f800d0b6e)))) (q (q (q (w 0x11e400081210096 0x137c2ff80088003 0xa0c474400d8002 0x1167b78130806f) (w 0x1412024c4270941 0xada025c4d9133e 0x13e16986210bc6 0xb6a02bc64914f1)) (q (w 0x14f2032c0e3050a 0x31646dc859b0a2e 0x16d41b5406d8372 0x22e6ba842e80f7) (w 0x13c204bc4b71a1d 0x1b5c44984551a92 0x141a071c6ab0d62 0x144438540fd89aa))) (q (q (w 0x4d6288877e8223 0x5263d881670ef1 0x59e3c681670fa9 0xaea0d4c3df0b31) (w 0x136c38941b981ae 0x2e607280b88493 0x3aba125c25f18b1 0xb8c0d742518ca2)) (q (w 0x69476a41af9e46 0xa160ce82b884bf 0x1d4a0b7c4e902dd 0x11fc76d42bf803e) (w 0x5bc15f42db89ba 0xabe21582ae82df 0x1eda028c35f00a1 0x251c11c41498292))))) (q (q (q (q (w 0x59c3ff4239846e 0xc56789878c82cf 0x1d1a118c2310e8d 0x45c565435f84ca) (w 0x39423443778a16 0x35c02840e58852 0xe9635382b6872b 0x34e40edc1db0ebd)) (q (w 0x1c2430143b389ba 0x8ca1dbc4dd1a72 0x2cdc3a380fb04ba 0x2e043ac8a3d0e36) (w 0x4b418481cf008a 0x1d4c32884d70e46 0x137469c825f0e92 0x3a82119c74f08e2))) (q (q (w 0x3c5a12ec5e10542 0x63c44582990196 0x9743a3807507ce 0x1d340228b810eb2) (w 0x8cc276812d0612 0x13843a787451d6e 0x65c12f83b709be 0x180c306860f0766)) (q (w 0x13743af8d3908e2 0x4b469c40cb8ea6 0x285c4c1818f89ba 0x34e43af80cb08e2) (w 0x7a43a340cb89ba 0x32c321873a83d3 0xde01b87528467 0x32a424c89330261)))) (q (q (q (w 0x65a12ec8fb0ca2 0x11c435a825d034a 0x63c11984dd1a72 0x9763038ccc834b) (w 0x1d1c3ab844b00bd 0x167c3ac871b0c6e 0x1d4c32884d70e46 0x137c3a780cb0c86)) (q (w 0x8cc69c80370e8a 0x6942708eb7031e 0xba4316860509ba 0x65c18787430962) (w 0x63c0d2847104ba 0x32c26e8d390466 0x9740cb83050ea6 0x137469c8233031e))) (q (q (w 0xf6c128405f88e2 0x1c6c27987230eb2 0x19d4371875309ae 0x4c410787471d76) (w 0x63c12e805f0322 0x137c3a784710466 0xdc3a281a51d6e 0x32e26e8d3909c2)) (q (w 0xf0c3aa83830419 0x1c0c06584eb194e 0x1d1c75d80750cf6 0x17c0c88131041e) (w 0x63c0d28eb704ba 0x1d4c3a884710ca2 0xdc3a284df0e9e 0x8cc26e8d3909c2)))))) (q (q (q (q (q (w 0x17e4c58746806f 0x175a065c651080d 0x6744b182bb04fa 0xde26a8036831f) (w 0x2b920d2cebb0e8d 0x7cc2a5420d87b6 0x1ebc29281970b2e 0xcec52041f38006)) (q (w 0x212428d8746841f 0x17f426187008467 0xf6c5ac884300ce 0x19442c7868515ca) (w 0x946261876c80cf 0x1d1a12fc3a50dbd 0x74c0d242a18c12 0x37440368ad0834b))) (q (q (w 0x2b8c12b406d8ca2 0x212433a87590d56 0x3e0c03687471d76 0x1d1401b84dd1716) (w 0x1dc3a984df0e9e 0x2b12036cc7509aa 0x290439183db061a 0x4a41a483ff0eb2)) (q (w 0x1d443ae80370eaa 0x14d20e9cc7509ba 0x840da81f719da 0x1d1a010c31109ba) (w 0x1b4166802111ee 0x1d1463a831103a6 0x1dc3a984df0e9e 0x13c22a406d89aa)))) (q (q (q (w 0x13e41b88a11192 0x74e63a81a50cf2 0x74c3a4806d0e75 0x1d7426e8751006e) (w 0x1dc26f874f0e8a 0xd7c737406d89aa 0xf7c42e87591d76 0x290436f872307b6)) (q (w 0x74e1a4859107fe 0x1fbc3ac82330011 0x1d5428882b503e6 0x1d4401b865103a6) (w 0x137c3a7875d09ba 0x53a0fbc4d50ea6 0x1cb40628f9d0af6 0xb1c07380090cc6))) (q (q (w 0x31643f88fb0e2e 0x1d5427888dd0b21 0x31416681110c8a 0x7dc3af8f2b11f6) (w 0x13743a8875d006e 0x1d4c26f874f0e8a 0x39e03684d500ee 0xad43728d570eb1)) (q (w 0x4460e987550146 0x3cac3228a250349 0x1d246f381110ebe 0xdc328806d01ce) (w 0x1d1426e87510eba 0x1dc3a984df0e9e 0x3d7a036c74d09aa 0xa3c28a88ff1a3e))))) (q (q (q (q (w 0xd3c1638b8b1b7a 0x137475b80d70ca2 0xaac05982ee81cf 0x1d1c294875903a2) (w 0x137c3a780370042 0x1d3426a80770ea6 0xb3426e8eb701ae 0x1b463a831101ce)) (q (w 0x25ac17c8dee8043 0x1d5428a81290eb2 0x1d4401b8c750042 0x1d4c26f874f0eba) (w 0x35c3a684d500ee 0x8626e806d1d6e 0x1d62073c1f3146d 0xf841ef8723158a))) (q (q (w 0x39c3aa833b07b6 0xb1c3a582890526 0xdc166834f018a 0x1d4c26f874f0ea2) (w 0x35c3a684d500ee 0x8426e806d1d6e 0x1fbc1ab800881cf 0x194428882b503e6)) (q (w 0x214c248411189be 0xdc03388fb018a 0x135403b87530eba 0x1b475b80d70e9a) (w 0x19e073802109ba 0xf7c37184351085 0x1d5403387591aae 0xdc01080e70222)))) (q (q (q (w 0x137c3a787510eba 0x1d3426a80770ea6 0x13740368eb701ae 0xb340628f2a8043) (w 0x19e26e8eb70e76 0x1d0c795811310dd 0x1d7c39d8067040a 0x1b406b8eb70042)) (q (w 0x137401b84d50ea6 0x14d2010c4e10e9a 0x1d1c3538e591c9a 0x355c42486ed0dc6) (w 0x31d428882b50eb2 0x1d1475b81d30eaa 0xdc32883bf09c2 0xc43a487510eba))) (q (q (w 0xc243a584d50ea6 0x19e13384dd0042 0x1384036c31d0069 0x19e010806709aa) (w 0x1b8c2af83070e85 0x1d7479581a50cea 0x1d143af80310e92 0x3147a18034818b)) (q (w 0x135427087531d6e 0x8401884dd0ea2 0x3dbc010c26700ce 0x379c75b897e80cf) (w 0x5c13e88fb0e92 0x19c01084dd1bf6 0x13843a684d500ee 0x2162010c0211242))))))))) (q (q (q (q (q (q (q (q (w 0x108c43b4067835e 0x12241558fb4818b 0x181c12e8769087e 0x39e26a802109ba) (w 0x153c28884ab0195 0x1182065c4dd0ca2 0x18d40ed41119a86 0x18d4186875e829f)) (q (w 0x24ca0d7c021025a 0x18d419541d18932 0x1d1a0e9c021025a 0x183427c41db84de) (w 0x3ba4441858f032e 0x1374022873b029e 0x6920f9c0210a8e 0x19c42e87491d6e))) (q (q (w 0x4b439d86ed029e 0x7cc3ac8d57008a 0xdc26f874f035e 0x1d440e787530042) (w 0x19e270874509ba 0x2445e88b8110b1 0x1cec010812d008a 0x6be20c87468123)) (q (w 0x544486838300ea 0x4b40a780910eb2 0x137c3a78349008a 0x1d1403387550a2a) (w 0x1d44010803709c2 0x19e0e7875309ba 0x24601080e70259 0x32c2888ecf032d)))) (q (q (q (w 0x137c0108131025a 0x39e03380cb8122 0x3e7406b80751d21 0x247d387470332) (w 0x23ec08880990e3e 0x65c171812d10fe 0x24427087450042 0x32a2048c4df0e9e)) (q (w 0x24409688fb03a2 0x19c0e780210ca2 0x116022802080cf 0x4b436f885d0349) (w 0x1d2475b809188ae 0x1d541a4804500ce 0x13843a7874501ce 0x8401b81cf09be))) (q (q (w 0x74c033c4dd0ea2 0xd2404840cb8196 0x3adc0658755008a 0x13843a787450506) (w 0x19c018874909be 0x1d4401080370ea6 0x3162010c4d509ba 0x99410540378472)) (q (w 0x104c27b87e2808b 0x2467ca8bbe80cf 0xde0da824b006d 0x1d22065c0211a89) (w 0x8454b40e78bca 0x4c62dc80368223 0x2d5a01bc0370e8d 0x1ab4246414f8042))))) (q (q (q (q (w 0x74616981b58146 0x74e3a388290eb1 0x2be20f9c3db05a9 0x4d20fbc3f311b2) (w 0x14443358423064a 0x844e441358042 0x364c09583ec840b 0x41c984b71152)) (q (w 0x102407e412b8042 0x822119c15b0702 0x3dba029c92700a6 0x846a64209829e) (w 0x3bfc414845e8497 0x1d2c0a7824b0e8e 0x4dc4748257840a 0x37606e814284bb))) (q (q (w 0x1d420e8c0e103a1 0x35c0da42678f36 0x6d63a482d300a2 0x6d43a881d10e91) (w 0x6d612e875d0412 0x6d40a4863f0f09 0x84691814f026e 0x5240a781a08293)) (q (w 0x6d670287468293 0x5a20e8c2570065 0x5bc0ad84e70916 0x20440108ec10972) (w 0x82476084b9101e 0x53c09b814903a2 0x5220e8c4790042 0x20440a781d10a5a)))) (q (q (q (w 0x12bc1f54149829e 0x87425141d182b6 0x87601080fb0202 0x2b7212bce530e8d) (w 0xd8c095425d8042 0x26ec5fa83208257 0xb1204bc0970b52 0x139c6b8426f96be)) (q (w 0x133413b817f19f2 0x84728417f8042 0xa0e246874884ef 0x842e681e30ed9) (w 0x94625b8250851f 0xa4e01080ef04e5 0x193c15ac3ad1399 0x17ac0fe42c58bde))) (q (q (w 0x130c0f1831f0c9e 0x3c043b98ebd0b52 0x1e6a0fec0210b7e 0x4f407142938526) (w 0x8407d832f12a6 0x282c77386f0827b 0x17bc1b442c78042 0x1dbc00b89390986)) (q (w 0x1d4409e823b058e 0x9cc001825b0526 0xbdc080863f01f6 0x8413b874708f2) (w 0x1c042f5861c827b 0x97412283ca8527 0xa4c697876f0fba 0x7f409e828f04a2)))))) (q (q (q (q (q (w 0x18fc07d82770e8e 0x4f623c82f70202 0x1d7a0fec2450e81 0x842a1413d827a) (w 0x4f423c874f03a6 0x4f63a58c750292 0x74e06b80e104cd 0x3a2c3b1824592fe)) (q (w 0x98c169824484a3 0x7b43a44245903a 0x1243a8875d1bea 0x4f412882450986) (w 0x3ec3a5810105ea 0x8e209ec02118ea 0x6cc66882c90512 0x722122c0ef0b6a))) (q (q (w 0xe432c406380c6 0x7142c7826511aa 0x2cd455b40398b6a 0x206a0e4c0210b1e) (w 0x8459a81c907b6 0x97625b846484a3 0x5420d4c0210351 0x12720a8cbdb0aca)) (q (w 0x23644ee8c410526 0x16a47738e6f0416 0x82e010858f0d0a 0x1aac197823b1bf6) (w 0x9dc23c81410cea 0x96c139426398ea 0x71c25481cb1406 0x9ac5ac84ad00aa)))) (q (q (q (w 0x163c10586850476 0x1d465287e31dfe 0x11e413b874704c6 0x52463a813d026e) (w 0x6d419740558042 0x50433a86ab0196 0x8403a8ec6836b 0x1d5c23c81b50e9e)) (q (w 0x4f43a5863f00aa 0x109c12840558ebe 0x49e0938772836b 0x12a425b84c311be) (w 0x1d44070852b0a8a 0x31d409e8141036a 0x1eb47808149100e 0x1d1a0dac02100aa))) (q (q (w 0x6d403a83ab008a 0x3c042c785a90d0a 0xa0a022c3bf18ea 0x71e33a81b58d56) (w 0x974128c39f0391 0x1d243a88039084e 0xefc63a81491bea 0x3c4423d8e068073)) (q (w 0x1d1c01c82638a26 0x71c09f814100ea 0x4f463a8149008a 0x16a42ae403980aa) (w 0x3c043f183f301f2 0x94a022c1490506 0x28640e488d903ee 0x35c7048021084e))))) (q (q (q (q (w 0x1aac33a813f04c6 0x31d40a48039008a 0x1ff201cc055027a 0x1aac14188150352) (w 0x11621381410cea 0x104c23884a9053d 0x9c60440f99aae 0x286423789a512e6)) (q (w 0x6d433a813f01ae 0x1d43a385b50eba 0x11ec12e804500c2 0x9e01083bf084e) (w 0x1543d689590a89 0x355c4014045827a 0x1120dac4770b22 0x4fc33a86ab0506))) (q (q (w 0x52401387511bea 0xe463a8055027a 0x11601080a4804f 0x29625484c3024d) (w 0x1d1c0498b551f5d 0x212c20b800d176a 0x49e0308b548127 0x212c20b809308b2)) (q (w 0x12dc05287fc8127 0x2a0c33c88c90126 0x1f8c022875101c2 0x1d3a052c8150f5a) (w 0x37d42a241c7808a 0x13dc3d142538ff6 0x1ea404984a9096e 0x19d437186791192)))) (q (q (q (w 0xb4c2a24093827e 0x12a46bb40938126 0x4aa131c4f717ba 0xfba095c5b30dc2) (w 0x348432b872b079e 0x21740a0806100c6 0x1e8c13186ed0d66 0x37c07080d90256)) (q (w 0x94c1c985b30126 0x9c05281c70ea2 0x31d402a813d0292 0x9e0108039026e) (w 0x9f41698a590ea1 0x3c0400b8f1108f6 0x9c3af40398a26 0x52409e80550072))) (q (q (w 0x1fc3a3402798ea 0x329c02183c68073 0x9e79480268087 0x94202ac67f1a2d) (w 0x2c3c02b4063884e 0x1142c781f707e6 0x2a2a02bc0210726 0x1fe010813f01f6)) (q (w 0x1f32013c0270e99 0x24e01084271432 0x742052c403004d 0x56c47240d9826e) (w 0x964060849c81bf 0x115c22c8471082e 0x1072060c0210972 0x10c36a86cb1192))))))) (q (q (q (q (q (q (w 0x4e409d8103180e 0x4e60b787510692 0x1bf432785fd0425 0x1b2c3908587106e) (w 0x1daa09ec3c115da 0x231c0e3c8190bd6 0x5a418f8d37068a 0xa7438e84e701be)) (q (w 0x3b0425c815b0796 0x4f206fc02118ea 0x15041a4849d0706 0xf6c3ae874f0846) (w 0x56c38e817f0eb2 0x3b0425c816f0ea2 0x8cc06f8f2b0042 0x1d5463a8ec10972))) (q (q (w 0x9c0b18137014a 0x29425c80d90292 0x9e01381371d82 0x1bf437f84351851) (w 0x71c07a40a588ee 0x9e013874c81b3 0x37206fc0210ca5 0x4b4013407180e2)) (q (w 0x2174409814281bb 0x8437187210dda 0x526238830a827b 0xcfc1a084831045) (w 0x180c3468a9a82ff 0x34f20e3c021084e 0x8421386030d1a 0x7de296881083a3)))) (q (q (q (w 0x142109c02106a1 0x35c070875118ea 0x89417982ba8467 0xd14001812484a3) (w 0x9440cc8b2d1966 0x16c4288813508f6 0x1d1c018863f0eae 0x228434a874b024b)) (q (w 0x3aec03a86790cf6 0x8cc63a824b0e8e 0x240d881968467 0xc7c3748d0b062e) (w 0x1d3a128c0210986 0x1fa119c2a90466 0x348c119407f908e 0x11dc03f42338042))) (q (q (w 0x15f203fc39304c6 0x94e01082131cc6 0x8428389f1081d 0x19a4353812484b3) (w 0x19cc20b8caf0dbe 0x38409b87290b56 0x5bc3a880310e92 0x4b43a38c750466)) (q (w 0xbdc35041258c72 0x1d44070813b05ea 0xbcc433426582de 0x3bd2133c10d028a) (w 0x99c03a81cb04a2 0xd14596819904ca 0x4dc09a812514a6 0x5bc3a8874901c2))))) (q (q (q (q (w 0x14443a38e3b0466 0xc463a8df90b62 0x4946a28df8824b 0x7da092c74b0042) (w 0x49416781250062 0x90c11f827e824b 0xa8c60e8c1a826b 0x1d52119c0210b76)) (q (w 0x3e43ed423f824a 0x32c6fc4243836e 0x9962548f7484a3 0x74a09ac13510c5) (w 0x1b8c121426b81f6 0x50c7aa86751006 0x1ca426188848487 0x19540db824300ea))) (q (q (w 0x842b081370092 0x232437181b48487 0x19e433a88070fb6 0x1bd2139cbbf1eaa) (w 0x1f8c06982bb0a82 0x1bc0e687db1be2 0x9ce09b827300ea 0xe4c03f821d1e15)) (q (w 0x4b4121875104e6 0x9ac17a810101f6 0x18f4082810305ee 0xbac0e541018ac2) (w 0x4043fa8f5500c2 0x3ec17a82f704d6 0x1d7a080c63d026e 0x17f44274103863a)))) (q (q (q (w 0xa1c7688f0b055e 0x269400080450246 0x11c41a381031a8e 0x109c27d850d08de) (w 0x4dc01881d308f6 0x1d4406b812d024a 0x18e431e802101c2 0x3e46f841039bf2)) (q (w 0x4d43ed41059e7a 0x1bc03581cd05e6 0x4d613382bb00ea 0x228431e8137020a) (w 0x1b8c33d86950cf2 0x1982082c13f0cea 0x1141438ed11ada 0x18f423d850d020a))) (q (q (w 0x19e43798639025a 0x6d46f84105827e 0x228409b81351c1a 0x19ec34a86791192) (w 0x4d609f86750dc6 0x3834291812704cd 0x161403f850d100e 0x1d1c0828751026a)) (q (w 0x4fc33c86f3025a 0x1ac14080d280ff 0x99c15d851f00de 0x1fd43fc8c95105e) (w 0x2284379807f0c7a 0x404081813f0cf2 0x1d1c6fc85610062 0x1d24096812504a2)))))) (q (q (q (q (q (w 0xe8c11b406b8062 0x1fe043839312ce 0x4b4785831d0ee5 0xf7c0cf80aa8203) (w 0x5bc3a8805b0272 0xbaa081c13b0c7a 0x3b446b68103010e 0x4dc11f872300da)) (q (w 0xc43a48df90ac2 0x3ec31c812d024a 0x1d1a043c06b02ca 0x38409280870b4e) (w 0xc43a4816f0ea2 0xbdc17a806b0276 0xb4436340878ea6 0x1c341038aa50c46))) (q (q (w 0x171c55383a70e06 0xf7c52e86db0dae 0x1cc402d8457014a 0x35b403f828708ee) (w 0x984080806d1da2 0x4dc0b281610e46 0x5bc3a880e10ac2 0x16d409680310e92)) (q (w 0x3c7202dc021024a 0x16e09b805b00da 0x4dc0ae831d04f1 0xf3c1b3406d80d6) (w 0xe2427a8967068a 0x99c03080750e9e 0x4dc036823f033a 0x5bc3a880e1024a)))) (q (q (q (w 0x1d1c04380310e92 0x1ac31e863900b6 0x37e202dc0211bf2 0x16e3a5805b0222) (w 0xec0ce806f0295 0x2174353813f0286 0x1d242f2805a8077 0x12f41a9406b8062)) (q (w 0x6dc23283f10246 0x84000813700b6 0x1b40958f2a80db 0x16c3a5863d024a) (w 0x154c14e406d826e 0x9746a282db0e8e 0x1ac31c81250f9a 0x1b402d874b0c7a))) (q (q (w 0xc74398406b8042 0x141407d847114be 0x4940c084b91c9e 0x17e2037c02100b6) (w 0x1274514807f8ade 0x122c56684230eca 0x221c28289f1184a 0x21e01084b713ce)) (q (w 0x60c3aa81a30a55 0x1d3c09b84b7010e 0x1d440378f2b0042 0x18f4096812500d6) (w 0x1d24036805b0e96 0x16a46ce406b8062 0x163c0f2805480db 0x1b47958021096e))))) (q (q (q (q (w 0x31d4096806b00b6 0x12c370836280ab 0xc74043404b8b66 0x4dc3a586390ebe) (w 0x56c0b78c75025a 0x16a02ac05b00aa 0x1d14018805503ee 0x31fc1bb801680ab)) (q (w 0x1ae02a805b8042 0x17ea037c3bd0011 0xe6411540878042 0x1e01080070236) (w 0x29607c8cbd08f5 0x36742ba85310b49 0xc423d8427120e 0x11dc21a82de8203))) (q (q (w 0x1b8c37288370eaa 0x1d443ac84771aae 0x31d402a874f0202 0x34e4107410380d6) (w 0x4043a881058692 0x1f04403881507be 0x31d402a874f0206 0x2d5c096875300d6)) (q (w 0x5a081c1110042 0x1ac02a897b0a16 0x51c50c406b8206 0x36742ba84a712e6) (w 0x40e010847b084e 0x1d5408dc349041d 0x48e3a88d390e9e 0x2b4018874b0206)))) (q (q (q (w 0x31fc035805502ee 0x3cac0a7812d18ea 0x8454b8dfb0ea6 0x84236406b9bf6) (w 0x40e0108508815b 0xf5a092c0210a05 0x8425141278042 0x4d601084a68257)) (q (w 0x55a09bc0210939 0x840ac41398042 0x4fe01081528277 0x12820a3c02102a9) (w 0x844f3414b8042 0x5560108a2682a7 0x28b20abc0211415 0x8433541598042))) (q (q (w 0x5860108ade82bb 0x22620b2c0211655 0x8436441818042 0x68e0108986833f) (w 0x322a0dbc0210dd1 0x845cf41cb8042 0x81e01086f083a7 0x25ca107c0211885)) (q (w 0x84678421d8042 0x8fe0108938846f 0x3362121c0211b65 0x8456342518042) (w 0x98601087ba84bb 0x1cca133c0211649 0x84779426b8042 0x9e601087e084e7)))))))) (q (q (q (q (q (q (q (w 0x3dda13fc0210ee9 0x8402342818042 0xa0e0108790808f 0x78a143c0211515) (w 0x8439e41e38042 0xa4e0108a4c851f 0x389214ec02111e1 0x846fe429f8042)) (q (w 0xaa601088548547 0x2032157c0211f81 0x8408742c78042 0xb26010852e821f) (w 0x14aa168c0210891 0x841ac42d58042 0x8ae010822a85b7 0x119a108c0210421))) (q (q (w 0x8408442df8042 0xbd601085988213 0x5ca17bc0210b11 0x8406141738042) (w 0xc1e010837e8187 0xed2187c021075d 0x840ea431f8042 0xc86010838683ab)) (q (w 0x11ca192c02106f9 0x84024432b8042 0x22e010808a8093 0x5a2071c02101c5) (w 0x8407241698042 0x3960c6874e8043 0xb44327856d02e5 0x7c06f84b70c02)))) (q (q (q (w 0x40200fc05502f6 0x40600f805502f6 0x133c21f807f026d 0x36414b8345184a) (w 0x139c443831b022e 0xc425b83170c02 0x7c02a810102f6 0x2d605a8196803f)) (q (w 0x2d046cf81811815 0x60610d81c28203 0x1d1a0d9c1b30e8d 0x86c04d408f811e) (w 0x70e10d82008137 0x1d1a0fac1f50e8d 0x20c3a340898112 0x80611687468107))) (q (q (w 0x16f203cc0790e8d 0x89c3a3422d8436 0x6f610d81bc844f 0x1ae214bc21b0d75) (w 0x1bec3a342d18436 0x6ee10d81ba8677 0x1d1a1a7c9710e8d 0x23d43a34351998e)) (q (w 0xd5e6bd874686a7 0x1d1a04ec21b0139 0x33f43a3424b8496 0xd7e438874686b3) (w 0x1d1a1b1c21b0d7d 0x32c3a343679bbe 0xda66d687468197 0x274a1bbc21b0fcd))))) (q (q (q (q (w 0x86c31d437d8436 0xa0e10d828286ff 0x18721c0c5a30e8d 0xa743a343878436) (w 0x9de13b8746853b 0x1d1a1c4c21b1299 0x86c157439f9626 0xe8e29c8746855f)) (q (w 0x1d1a1d2c6150e8d 0x24b43a3405980b2 0xb2616487468757 0x1d1a191c3230e8d) (w 0x3ef43a343ad9232 0xdce1b98746875f 0x1d1a046c08d0e8d 0x14043a341098212))) (q (q (w 0xed610d85488767 0x1d1a17bc21b05ed 0x3543a343b7911e 0xf06627874681ab) (w 0x1d1a05dc0bb0e8d 0x8543a34095812a 0xf0e2528746842b 0x1d1a1e3c21b0791)) (q (w 0x1ec3a342398472 0x82e10d820a80f7 0x1d1a029c0530e8d 0x8cc3a341318262) (w 0x21e04387468437 0x1d42119c2450e8d 0xc740b5424582de 0x35c2548aa682d7)))) (q (q (q (w 0x10b408b813f0296 0x33a4136889c822f 0x2403e81390036 0x1d641a483df022e) (w 0x318c122831d0e9e 0x1d4c63a831b02b6 0x154035816f1a72 0x1d5463f806b02d6)) (q (w 0x6e09681111e56 0x16c4bd850b0021 0x91400d805502b6 0x16e0a7801b80d6) (w 0x9140ad897b0a75 0xc5c0188e3b00d6 0x6e02d80550036 0x51a02ac0f7027d))) (q (q (w 0x5bc0ad813f0b92 0x1d5c00d8f0e80d7 0x3cac00f801b80b6 0x6c01881f7025a) (w 0x33e40a980b48037 0x6c0138744803f 0x2fc2198b42804f 0x224c6ab84ef048a)) (q (w 0x1c3438a87210dae 0x1d3202dc5410c46 0x20c435640b58036 0xacc0c387b110ca) (w 0x6743e085410036 0xd1c36b838a817f 0x13d44b386e3043a 0x1d4423b839304c6)))))) (q (q (q (q (q (w 0x1d4c013895108ea 0x20c208bc0b500ee 0x98c3a841398a82 0x21943588893008a) (w 0x2d463a875905a6 0x7cc5834045822e 0x32544178247116e 0xb4c15980450ff2)) (q (w 0x2d403b8117016a 0x11dc55f40458eba 0x15041698d9d0ea2 0x48c7498d9c822f) (w 0x1143ed83df18ea 0x3a4c05a874b022e 0x73a08bc7590ea6 0x1d7408b81238036))) (q (q (w 0x46e23b811a822f 0x15040ce80a50f8e 0x1f243e7829b0f8a 0xacc00d87b10f96) (w 0x218c1798496814b 0x20fc123819d017e 0xf4a05fc8650d56 0x2fc3ed83df01f2)) (q (w 0x31d443286b11126 0xb4c3ac8117008a 0x45c0228c75014a 0x1fd405f87f881f3) (w 0x31d405282d301f2 0x2dc2052c117008a 0x1a9c3678aa501b6 0x1cc37c86f70b82)))) (q (q (q (w 0x29ac0558929007e 0x1f1438c8541033a 0x1f2c3e487cf0536 0x91403b801b0f62) (w 0x11408b80a502de 0x2f7201fc75d0ac2 0x1d4c022c477041a 0x1ce24686b11126)) (q (w 0xfa052c5a900ad 0x2d640e440ab84ee 0x15a031c063084e 0x15e01f85a918ea) (w 0x18e2c7868500c5 0x1f6205fc03f18ea 0x1d4402287f512c6 0x209c4498057017e))) (q (q (w 0x123416986ab0d62 0xe1c286858f0b52 0x11605a803f0156 0x1d447c386f912c5) (w 0x1f8c10580630476 0x2d40228807014a 0x2ac1c3850d18ea 0x3cac05a8077007e)) (q (w 0x56c0b48ec0807f 0x5d408081e4808b 0x34c6eb405790b6 0x3c01e80bd0f7a) (w 0x286c11182b905e6 0x1a7c41f819d10c6 0xb4c19886ab104e 0x219435985dc801f))))) (q (q (q (q (w 0x18e416803d8a82 0x6740318e05001d 0x1d5405a82d30ac2 0x15c04b400f8196) (w 0x9c01f801b001e 0x17ac6f0400f9e56 0x165407a838d01b2 0xa9c03f40579032)) (q (w 0x10fc33f8463026e 0x139c02b8345184a 0x12dc1c788870c02 0x31d40b7815b0036) (w 0x3cac01f8027001e 0xdc4004400f8eba 0xfac0b08ec0807f 0x3a022c045137e))) (q (q (w 0x1304006400f825a 0x22006c39305da 0x105c09b40218042 0x18e1c9822a80af) (w 0x170a007c14f001d 0x392c3914077848e 0x58c108874080ff 0x25e0ad878d062a)) (q (w 0x19f2052c8d90fa1 0x1ac42c388930996 0x37ea055ce1d0862 0x2ac3be400f801e) (w 0x2f63bd87810f0e 0x2e9413584cd0e49 0x2205fc16f02b6 0x11e43a440d3836e)))) (q (q (q (w 0x3c3a440d9801e 0x3d6023875281b7 0x37600d80dd0e89 0xd4207cc0d90e9d) (w 0xa244e082ef0406 0x23c1198eb306ae 0x6c03280470006 0x4c404483ae80cb)) (q (w 0xd2c0a783190786 0x36c09680ed00ca 0x37ea032c0dd18ea 0xb2c14482391d26) (w 0x6cc074808f06ae 0x3740238003000a 0x1d42080cc7501b6 0xf0406b8d2d050e))) (q (q (w 0xebc044803700a6 0xf0c18c80650ea2 0xd2c06d814f01ba 0x53201bcc750202) (w 0xda029c401088e 0xb341394037825a 0x1f1412d842700b6 0x1f4c00d87cb01b2)) (q (w 0x3b406c801b0536 0x14a43a74047808e 0x9cc23882cd00cb 0x11c076842709f6) (w 0xdc06e8c7501b6 0x1f4a023c12d01b2 0x1f1414d87cb0236 0x22606c801b0f62))))))) (q (q (q (w 0x23b43dc85410871 0xf7c08241018f82 0x45e3598e1c820b 0x40408283d30dda) (w 0x31d4044874f07be 0x11c3a880d9006e 0x3b40284047825a 0x31d406e80db0113)) (q (w 0x36477f4101808e 0x34b47c94105829e 0x4043a88047020a 0x1d640968037016a) (w 0x150403f40378ea6 0x3f41a180c2808f 0x12e408582590e4a 0x32c0d0407f82ea))) (q (w 0x3a445e40c38036 0x316a07ec35f0766 0x361c2998e4b0cca 0x18fc1e58eff07f6) (w 0x80c0d90036 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1695883),(3,1058463570847686771),(6,9298240007917839073487),(7,1523767),(8,15704932439),(9,827042477460455760500823244872),(10,1117014217717071986),(11,1917106),(12,871577493332486215196691660830),(13,1581242),(15,41210631941395630689699694956866928785),(16,972895727683453062),(17,14161666199),(18,14429347855),(19,16644522142),(21,1121499123834839191),(24,1581239),(25,1499200),(26,123155906789409),(27,131956429242400),(28,79724190687278),(29,8782565639842110285384908540207126),(30,2454456322406842484918067816349728),(31,932325396812218414),(33,55497419014480169915064668453750292486),(34,9335174021312192692257),(35,111226488611836796655493185),(36,120960708722802),(37,8671005666267205591200),(39,1042382087327481035551121268758),(40,127008022642802),(41,5132066197616545818278406691127410),(42,64684246684888853013217414),(43,14765604947),(44,1062978719843835950),(45,2454453846526764058290300494929976),(47,130853494702126),(49,8670933598773535981683),(50,510065451919045489337372631072),(51,871584748658291338996532043808),(53,819742553691799585),(54,16175161559),(55,720663362090975370),(56,10551893424771143294983),(57,40047821170881662621889910866100805664),(59,13577312604388730609711),(60,79724190720046),(61,15772426286),(63,8855450578557112393872),(65,87420906364974),(66,124259243802738),(67,87971601670190),(68,1040449723704795250),(69,594279228830492691171216851059),(70,8486434621845811585070),(71,87420772081710),(72,26296202859673312393682958),(73,71032878418061497891733618),(74,8670987630975894478894),(75,623997043734002280382778056737),(76,1121499123834781831),(77,7600707155339020124207),(78,927828394321764399),(79,117659959279767),(80,15101255872),(81,127247965455200005283831830),(82,76473745650166569979412634),(85,5132066158321991996705743103713312),(86,118761685827734),(87,118210050646062),(88,7674638263315078430856),(89,100617193595030),(90,1523776),(92,127008022716563),(93,1017927327789506606),(94,344407132413691494812243957335319178903582),(95,5132063720527209305414868398514209),(96,6937411096403094937553046243688470),(97,12482773038),(98,136904366006386),(101,1925166),(102,1139547605325471858),(104,7932942212246935855218),(105,990878238946410610),(106,8671005642624014049326),(108,1695930),(109,1523894),(110,1523870),(111,238),(113,97021979058146242017361942),(114,12618608887587232473170),(115,123707272192023),(122,9150666050929377599622),(124,1523790),(126,8301859079322080518190),(127,71946777681972486200700469567958466566),(128,5030617007164097342384882898706491),(129,123709555343520),(131,1013410532143898771),(132,720663362090917934),(134,16624574865262352122691598),(135,102816619053134),(136,1974507),(138,8634044613675988369522),(139,1950120765420855328),(140,129202952192078),(145,15033909281),(146,123709823844560),(147,1071971074416623758),(148,2454456322406842629050850762940448),(149,14765605018),(150,2039994),(151,9335174029561080242357),(154,14094516378),(156,1042382087290700146190479450150),(157,87421510402190),(158,874050957662197947152369704974),(159,87971601793174),(163,87971601793166),(164,1139547609687277657),(165,14765670554),(167,1925351),(168,279806791481530298336880934944),(169,1117016417008984224),(170,14094540954),(171,139103993176218),(172,1013430876196315281),(174,124259109388402),(175,1013430875390959775),(178,129207381745803),(179,9298167925029865488417),(182,1581213),(183,1761313),(184,1139528916983570547),(185,990911229396074611),(190,9150449851754554531870),(191,1121523315238314098),(192,1035927981061619759),(198,12618608822715979284559),(199,7261870192064704909931283600498710),(205,1085491220020134100),(207,111063224967282),(208,128655746875456),(209,120960373448851),(210,5801351034983334026245465115451414),(211,9150666030035837517881),(212,63472774930821286742712334),(213,100616656707630),(215,1058470170803527726),(217,100616522227758),(218,58492968992901483835211836577024311318),(220,1396198901304148006),(221,71939609680754869359657007),(222,1035929631335964719),(223,39881383643377746458808254021031510048),(224,131954280636463),(225,1053936882281431087),(226,139104395567159),(227,9335174030109829611634),(229,824246153319137418),(230,8855364983772758269967),(231,15033958433),(232,9335174024062515658866),(233,114912522731674),(234,623992510225375337961307603100),(235,846820507706706249576388157522),(237,1121528812326428718),(241,139102315061402),(243,129207381516427),(244,102815948431406),(245,134152969150578),(246,4464404830053416042518),(247,16040714286),(250,102815813951534),(252,1013427576855805975),(254,623965305704486135587261464608),(255,11806997106822568337440),(256,94019452526638),(258,1974503),(259,1139522869333803122),(260,1892467),(263,119311106113690),(264,1121520013012082833),(265,123709555220625),(266,6383339152709354840110),(268,9297870661063897899023),(269,69520872489714884996612142),(271,34155991682703462462791694),(275,131403519189038),(276,4464404830053416091680),(277,963881381267652723),(278,8855513644349823500335),(279,26297162157928486757777430),(280,792727004046802990),(282,1058472919313989746),(283,7969961829223346978962),(286,19647110820264355939172366),(287,1053957775351300234),(288,115462278439071),(289,129206710657163),(290,704545),(292,1013397337870090382),(293,1892398),(294,614088989948021814905978634446),(295,1139539913442271447),(296,1121514518809747640),(297,1121520015226699921),(298,138553900974139),(299,792727002435403815),(302,123709354016928),(303,1544765462205054998),(304,120958829617266),(306,1932165742687092768),(307,9150593985088197378198),(308,139100771565601),(311,76473708761182573151199346),(312,120960373448863),(314,123707608793245),(315,1974318),(316,138552827535475),(317,1058448726903808046),(319,8781708649257355550835),(320,824246703410520199),(321,8486326520609804279855),(322,11437445227251558113302),(323,61056435924611024069853206),(324,100617462112370),(326,102816485367922),(327,128657626120331),(328,9298212981920081043527),(329,120960037904523),(330,102816350888050),(331,1035943925054070831),(332,819754100241612915),(333,8855365002463449587776),(334,842260551560159278),(335,7969961829223347151006),(336,1058448727105191982),(337,118761685377159),(338,139103322063002),(340,70730056581745549841088627),(342,4543774792309250200229201235247240),(343,69520835510645698730262575),(344,34155954825249060334985233),(346,76473561182727483963441355),(350,6774919088358464795380521730752559),(351,1761376),(352,1139547609419292786),(354,626470204061646431275632189554),(355,71636418373601597629653014),(356,842273746303639598),(359,15772475617),(360,69520134538887692943245359),(362,544724750335511681091605094414),(363,7261716728910819167369514036420638),(364,138553969090746),(365,9187446939189165613191),(367,8486475169637500330190),(368,15705006261),(370,765704855117422638),(373,129206509060238),(378,63472184558449734371762190),(379,534855083633995086548178124847),(387,5030592244435372884401791496732807),(389,1139547609688113266),(391,9334998362782501650465),(399,123709554925713),(400,968376734893351047),(401,72844680538322124657705006),(402,716157013214765191),(405,102816619323506),(409,106114751733806),(410,9335174026812032729202),(411,138554170261582),(413,6899902023371278147630),(414,216059672625224),(422,134155586953330),(423,87420973473838),(425,932332544376094766),(428,1071953478471966766),(429,16175128791),(430,8781618568468245332103),(433,9003065053097269018671),(434,1049465170840576134),(435,8781492448984497872942),(436,15101190190),(437,1949921),(438,7600878292668978028559),(440,113809051148334),(441,71031291678273249297186862),(442,76473745564587181741637746),(443,69520134534365949092315183),(446,8486326530504804843567),(447,8486470650642897723439),(448,1085468126920122414),(450,99740549559793661296336906),(452,8633918497493259206703),(455,15100797085),(456,9298239982621621100591),(458,127008022347799),(459,15705006227),(462,626472621396740794924316057715),(463,5111642644108036025401992146894894),(464,8855365002462174257199),(465,1058470169796780078),(466,932333094467485742),(469,102816283713582),(470,932341891231440942),(472,100948589850123809736286222),(474,557137702810698346883380805679),(475,842267148361449518),(476,97318121644078),(477,118761685311602),(478,87971601817735),(483,39881505382408465625774246879419555872),(494,463043376060961994285355622414),(499,463043376061025054576750100511),(501,105563720646689),(510,569469042572393745457619320846),(518,1917111),(520,1008923428546789520),(521,12987016787981905813536),(522,968389930576674995),(525,12618090908207934595091),(528,16926990841650492131721238),(529,14295916658),(530,1139522869333844115),(531,14430134386),(534,14161174642),(535,963886882650996851),(536,34156139337725794375295008),(541,1058448728715944075),(542,129206576603271),(552,71032915262005098922950770),(557,9187577556224219463794),(558,26599578134303431016497166),(560,1121499123901980838),(561,76473561092630749182853276),(562,1058469622255902834),(572,1695927),(574,9187514494833447780466),(582,1441218405574565920),(583,129207784562858),(607,102815008735374),(610,9335133493865563725938),(612,7084369466306188484638),(616,9335169523761758806131),(625,842273747042017394),(634,129206509445262),(637,118761685434482),(638,6309079233575879180302),(639,9298212978620606193695),(647,932332544376094855),(648,129208120270962),(650,15436898419),(654,139102651064474),(659,128107534303346),(660,279803768576604373966018437152),(667,1085498914386649202),(680,26297162157928485549760538),(682,115462613713011),(687,106390084357094681826557981),(689,100616052662419),(697,130305953980587),(703,8117477204229461524614),(705,118761685704851),(720,1843286),(741,1139547610090717298),(742,139103322128538),(743,124258908258418),(744,11843201539279130247199),(756,626472924366146531271154008233),(759,134704335839346),(760,124808731189362),(761,120959836577951),(764,1099002567986659442),(768,123709823844512),(769,139104933027954),(770,136905641074802),(773,842266599142613106),(779,1058448728715903022),(780,842271545871089778),(786,1058473471284396146),(787,9187451427393482580082),(791,120960708993171),(793,1013416031379914897),(800,1837536825339363386),(810,118211057238130),(814,1103499570611110003),(815,124836680667673518697349151),(819,3514655),(825,9298276030116244635762),(826,3383583),(827,8670811988389457387634),(830,1139547610761887858),(833,1139534964968824946),(836,1013428676904345745),(838,1139547609486778482),(840,2398292928205697630240),(842,3481903),(846,55500299371676765250809424672625123375),(847,3383607),(851,3547447),(852,136355885244595),(859,1139547609419415666),(865,111225344855148633803726895),(866,4169450593402942259232),(870,1058469621853167731),(871,3514703),(875,3383639),(876,14508844000472858901004302),(878,3514711),(880,8781686130709462900941),(887,1121520564580032626),(889,3449191),(897,3481935),(898,932332544376094859),(900,16443482227),(903,1139547610090455154),(908,8486466157489234174016),(909,279803768724178316658479456278),(911,842274297670320242),(912,3383631),(925,2064499),(948,1121511768487010418),(952,1013428127148540018),(970,1013430876665798801),(971,1080969473349263407),(973,118207835979890),(974,1139534963089514610),(981,1062978718233084019),(985,9335174026812368273522),(986,623997044287575753677247668339),(993,8670811987840037118067),(1013,5030513006902502782314916965744778),(1015,124257096065138),(1021,9150512907648506642489),(1032,16913350842),(1036,1139544861915750605),(1039,14832836817),(1045,1445673074652561430),(1047,9150621011627119288416),(1048,1042382087290659613793833115686),(1052,9187537010630480781426),(1053,1117015867454554321),(1055,3383599),(1056,76473745650164368942637170),(1058,842273747041992818),(1064,3481959),(1070,3547423),(1073,11142297321521979711530),(1074,11806425149669892284448),(1077,8634089657371460771954),(1079,842273745968218226),(1081,6899902032168378056819),(1086,9335174016363585175666),(1088,995401079087431744),(1093,950359589014364275),(1094,2398292919958622093326),(1097,3514721),(1103,100949475365906288218857486),(1104,3449143),(1111,139102114128026),(1114,1139534413333528735),(1115,34154552733070276633559054),(1117,123709286916303),(1122,195611453197918226425913270294),(1124,3449175),(1126,26599578080260235488083990),(1127,2547999),(1133,9150593984536427307062),(1135,9150593972441799458873),(1140,123158188507169),(1147,23878683266345928245895190),(1149,102816619585650),(1151,842273747645841542),(1153,2398292928205429145614),(1155,118208238706835),(1156,138554170064950),(1157,86871888756769),(1163,34155069304946488477171729),(1168,1917121),(1173,19647110820264355939139598),(1176,3481969),(1181,932332543839166602),(1191,138555110105300),(1192,113810124955694),(1194,100615985488010),(1201,108202661326189092844003375),(1205,1139543212648317098),(1213,1053955573241077907),(1215,2398328961401299927062),(1217,16980074664),(1220,139104060407989),(1228,102816283967647),(1230,1013416029702013078),(1244,123709622509772),(1247,136904298930380),(1250,15101305032),(1254,9335151511563212128460),(1260,16645005533),(1271,16175194339),(1274,126447528566823),(1276,1013397337668722827),(1288,1008911873942495263),(1291,136905573990569),(1295,26599578134303431016529942),(1297,1135043461982658740),(1300,806231205188165770),(1305,16926990841650492131688462),(1309,8670992147220174094495),(1322,87971601817742),(1323,29319698112943136233275424),(1324,26296202859679909463449626),(1338,62870636635062723996123271),(1341,7600923328665922953231),(1342,1121520017039089872),(1345,10551929453568162258970),(1350,138554170409056),(1356,7600923336362504347663),(1360,1080992019110232231),(1365,75264118786712700272099528),(1366,184172560121888),(1370,11437373169657520209951),(1383,100949475365906288218857546),(1384,98416425255046),(1385,118208171499662),(1389,968387730009702535),(1395,128652525150224),(1399,68009899714168029969629340),(1400,1139544862318362829),(1403,188570606698528),(1406,15772426447),(1409,1139547610761756872),(1411,34155991687204313848217632),(1412,138554169753616),(1424,129205167022126),(1448,968361341193699466),(1453,136903762043084),(1469,1121523865061089449),(1476,842273747646120104),(1485,123159866687693),(1490,85771571175457),(1494,9335174029561080512725),(1499,1121530462131069129),(1500,1121530463204868153),(1503,10551929453568162258958),(1505,12550627462),(1507,121510599155912),(1512,1139543212648243404),(1522,1058469622054576282),(1533,116009685147786),(1538,279798327561762288056119066655),(1542,102816485294234),(1558,869295894964723857),(1564,138554572169328),(1570,116009148244110),(1572,1135012671227568284),(1582,1135039063399309484),(1585,87971601719435),(1594,1523827),(1599,1925327),(1601,117659959222411),(1610,8486511180284925698087),(1618,927828394320977935),(1619,12322888959833724805134),(1624,129207717437594),(1633,9335124487216131694765),(1639,100949106403997718168330257),(1645,7932816108707785031814),(1648,968383331963191431),(1649,106114953125934),(1652,435806883542358030672054009992),(1655,1121502421430042769),(1660,123709286916241),(1686,136354474958935),(1692,136354475982937),(1706,7600878300365559554063),(1707,12987016787981637378080),(1712,108202698242195238399959087),(1714,9298194954321929101383),(1717,7121168378859754864656),(1730,76171182144862937689718954),(1737,123709823729818),(1739,15973753047),(1742,1949911),(1749,1053957225595887754),(1773,968375087236694151),(1779,136352328237113),(1782,16040878126),(1784,8486430115490425069607),(1789,1917114),(1792,16175194158),(1793,15704998003),(1794,131945757810735),(1798,9150620988537844391975),(1800,12322780866295170981919),(1802,100949106358957323512569887),(1803,11437373169657520111647),(1806,1441214007527989280),(1812,932338592696614958),(1815,1013416029702013070),(1821,1892559),(1824,132503030833198),(1837,123709823795354),(1862,76169411027718040785748122),(1865,16040943662),(1882,136351656190009),(1883,117659959279639),(1885,10551893420373096783894),(1888,105563720744993),(1889,279803768724178326555694850080),(1892,1072111387911702669827462397966),(1905,138554573144176),(1911,8855364983771751915550),(1912,123158188392481),(1922,11807033199941621514272),(1930,138554169868318),(1932,8855364976073895190575),(1939,86871888371745),(1943,15827815375333176762400),(1947,113252852031503),(1948,2064618),(1950,8855473083357954695207),(1954,72544035498842526474166311),(1955,12987516696336636960800),(1957,138552827338838),(1975,1917043),(1982,842273747042107549),(1987,238048629882912),(1992,157784281120800),(1993,34155733468823776118824992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2546780 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1be0ba808700dd 0x3f406181010e95 0x32c28987ef00de 0xdc06e8c7501b6) (w 0x922037c12d0eb2 0x4241a7800901d2 0x29f2043c175020e 0x30e240842705be)) (q (w 0x158c63182810011 0x220423240fd82f2 0x18f431c81a10e32 0x1e5c3978a7b043e) (w 0x1f2c3e9854101fa 0x6c3d887cf0f8a 0x37a080c4e901b2 0x3b40498105845a))) (q (q (w 0x15fc026809a8127 0x42c52a83bd027e 0x1a72076c1750972 0x1abc3908931008e) (w 0x1bc70e80d90d56 0x6644c487ea808f 0x1b1448181e70b0e 0x37c1f18069045a)) (q (w 0x11c12a8737096e 0x1d2c00d879701f2 0x3b404987510202 0x36c63a80fd055e) (w 0x36401b806f01ba 0x380a023c12d0eb2 0xb3c01b4069829e 0x17bc126406f808e)))) (q (q (q (w 0x3f4144807f08c6 0x5c26284b70112 0x9c034806f1022 0x36c06c80370036) (w 0x180201bc12d008e 0x11e0bc8689138a 0x121424389c50f29 0xa0407a4047808e)) (q (w 0xdc00d8ef080d3 0x1d240ad80690037 0x1a601b8027001e 0x1a400780fd0e91) (w 0x2e9405a406f804e 0x9c0078749010e 0x1fe0378069006e 0x56c14180ed1749))) (q (q (w 0xdc06c800f0e92 0x1a403f80b500de 0x48c01b4069804e 0x3c3a4802701fa) (w 0xb6200dc01b001f 0x3c00d80b5017e 0xdc06c802700d2 0x2e943a6400f825a)) (q (w 0x4d414b822a8037 0x3c0888dfa804f 0x3a01bc2f1001f 0x67c01f40698612) (w 0x2c8404683930436 0x6bc28a810f001e 0xfe00783bf0726 0x3a037c2e5032d))))) (q (q (q (q (w 0x222c11f407f8626 0x3c60683010676 0x226145800e810f 0x3a046c28d001d) (w 0xc3400740938606 0x2fe0f8800e816b 0x3a06cc1fb001d 0x186400740db9642)) (q (w 0x3b6090800e81bb 0x3a07cc11f001d 0x47400740fd8226 0x41e17f800e8203) (w 0x3a084c2fb001d 0x23ec007410b8602 0x46e0f4800e8227 0x3a08ec1f5001d))) (q (q (w 0xa54007411f860a 0x48e17c800e8243 0x3a096c311001d 0x28ec007413185fa) (w 0x53633b800e826f 0x19020b0c165001d 0xb440074163806e 0x5a60cf800e82cb)) (q (w 0x3a0b5c1a3001d 0x1bbc00741758c16 0x67e5c4800e830f 0x3a0d0c243001d) (w 0x1da400741a38e3e 0x6de3ce800e835f 0x3a0e4c363001d 0x98400741e586ce)))) (q (q (q (w 0x7a65e1800e83cf 0x3a0f8c983001d 0xdfc00741f386ee 0x7de149800e83eb) (w 0x3a0fdc29d001d 0xe2400742039d1a 0x836422800e8417 0x3a10dc43b001d)) (q (w 0x9c4007421d8c2e 0x8ce1d1800e843f 0x3a11ccf7d001d 0x22d400742438be6) (w 0x16602c800e8493 0x3a126c537001d 0x18bc00742558f86 0x906120800e84b3))) (q (q (w 0x3a087c10f001d 0x330c007425b8756 0x98e164800e84c3 0x3a135c461001d) (w 0xc8c007402b8056 0x9ce437800e84e3 0x3a140c873001d 0xf74007415f82be)) (q (w 0xa261f3800e8507 0x3a145c2e1001d 0x9a4007427584ea 0x7ae0f5800e84d3) (w 0x3a146c373001d 0xe5c007427b84f6 0xa56606800e8527 0x3a14bc999001d)))))) (q (q (q (q (q (w 0xedc007429d85ee 0x5c60b8800e854f 0x3a068c0d1001d 0x2ec00740af815e) (w 0x25604a800e8177 0x3a157c8ff001d 0x138c00740998132 0xb26190800e8567)) (q (w 0x3a165c4bf001d 0xdc07f42a18542 0xb46195800e81ff 0xea007c1a5001d) (w 0x38a40cb4037806e 0x32c7b7403b80be 0x37421685ce834b 0xccc1d682a7854e))) (q (q (w 0x47408d8093032e 0xb860f780de85b3 0xb960658123002d 0x452091c1230e1d) (w 0x192c14742ed8212 0x144c213834d05da 0x32c00b82e1034a 0x15441c18056851f)) (q (w 0x12a44038349159e 0x1c0c3718067036a 0x19d40d387fb1192 0x2a0c52c86790cf6) (w 0xd240a8405781c2 0x1e7c3d388db0a82 0x1d443d487ad0f4a 0x5f423b805a80cf)))) (q (q (q (w 0x1df43c1878b1dde 0x1c6452b405b8f0e 0x7b41c187c50536 0x3ec3ae8477050e) (w 0x19c02d805701c2 0x15e3a8801704fa 0x1ff43e480e103d9 0x9f402b87a30f02)) (q (w 0x4aa02bc751002e 0x13c4254867d056a 0x11c40eb86d70dc6 0x105c301812d10fa) (w 0x95a02dc5130b96 0x1174117815180c2 0x2104070834908e2 0x1e043fa87d910fa))) (q (q (w 0x16c09681f10f46 0x15c2e584170212 0x9f4147875100d2 0x32c289828b002e) (w 0x15e17082e5034a 0x3845df81510575 0x3ce202dc6a710ba 0x3b0202bc0cb00ae)) (q (w 0x5b4793415180fe 0x9a45468f1509fe 0x32c20680cb00ae 0xb8c0d5826a80af) (w 0x6ae06d8f6e82fb 0x21744848bbf1e29 0x9dc02b41b58dbe 0x9c428a809480af))))) (q (q (q (q (w 0x25606d821d041a 0x2413d81b30585 0x67c0f883270556 0x3b407c81e51c82) (w 0x36c1c08239012a 0x25620680311c02 0xa5400483710075 0x5a01dc1ef02ea)) (q (w 0xb7413540f98212 0x5f408d8201032e 0xa3404782a082fb 0x38c54640d581aa) (w 0x34e40c58f0503c6 0x65c1ac83b90476 0x1d342e7808d01ba 0x17c16c80d70046))) (q (q (w 0x401d83a506a6 0x2bc3a881ef12a2 0x69408080d50a26 0x2bc69c405f80ae) (w 0x39406b825e811b 0x105c04782cb1bce 0x2bc3a8823f01ba 0x38e13e810101aa)) (q (w 0x38c072cc8303f5 0x17c034827700ce 0x40406a808d002e 0x19e02b80af034a) (w 0x1b8c6ab82771dc5 0xa4420b84530dae 0x23403383370ce6 0x144c057875102ba)))) (q (q (q (w 0x15c0d2810101aa 0xd3a02fc75300be 0x56c1d2814712f6 0x15c08080d500be) (w 0x25407a405f834a 0x17e02f805704c6 0x134c6c2841103b5 0x65c09f864d0266)) (q (w 0x8cc02c80c70296 0x9fc14080831116 0xa8410e82950a2a 0x2bc74980db01aa) (w 0x16602b810100be 0x5c7b780e501b9 0xb8402c8057015e 0x48c10a806e80cf))) (q (q (w 0x51c034807f0316 0x23c165823f17f6 0x2bc00282a9030e 0x19c79c81010006) (w 0x17c17080590a26 0x2554165405980ae 0xaba033c11d02fa 0x19c14b802b03f6)) (q (w 0x15c02f805904c6 0x16628a80ba80af 0x1640d580cb010d 0x12dc1ce8d9280b3) (w 0xd141aa812680bf 0x108c72d40679176 0xdc4033406f8966 0x144c6cb82a70dc2))))))) (q (q (q (q (q (q (w 0x7bc000803f0076 0xa9a01dc05700de 0x38044e6403f823a 0x17341b581f70d52) (w 0x5d40048f39096e 0x32c289803f0216 0x492033c05700b2 0x364a041cd931b56)) (q (w 0x9dc043c64f056a 0x1aa479c808d896e 0xc11f82e50216 0x16401d80cb00ce) (w 0xa540cb403b80ae 0x379c55a874880b3 0x3fc03887fa80cf 0x1c607086a71c2e))) (q (q (w 0x23e0a08a8306d9 0x5c07680fd1451 0x7e201dc03b0196 0x2aaa04ac0d70f36) (w 0x8c2057c42704a2 0x189c09a823f009a 0x115c22c8471082e 0x242402d82910dbe)) (q (w 0xb9c13e80cb1e2a 0x42c049811f032e 0xda404a80af0ea2 0x24c08f819705ce) (w 0x24c03482e519c6 0x16e02b803b034a 0x13ea04ac1090e1d 0x2be06b8eb70902)))) (q (q (q (w 0x3e205dc4810775 0x156a02dc05b0196 0x75c3a840d583ba 0x23206dc4710902) (w 0x37b47498603012a 0xa7c04240e381be 0x2eda072c481084e 0xea412d840f0bde)) (q (w 0x9dc72d8d930106 0x20e06f8e9306d2 0xc08e804d073d 0x18a42f78135047e) (w 0x12e44e2820306f6 0x3a4c1b48cf90106 0x37c6f680c5030e 0x17453a408381c6))) (q (q (w 0x47401f8227032e 0x2c201fcded0236 0xe7c1938c49005e 0x37201fc203007e) (w 0x80c01f80790072 0x12e425a89c5030a 0x16c04181250206 0x37c6f680e3030e)) (q (w 0xe602b803b034a 0x66431580d50051 0x17bc55a82bb059a 0x5c484800904fa) (w 0x6d435380611e2a 0x79c20b80db0dbe 0x2bc04f815503ee 0x121c4df89c506c2))))) (q (q (q (q (w 0x9dc07287510072 0x37c6f68e9306d2 0x15c01d81a501c6 0x86448b8ae68073) (w 0x3b8c1488703078a 0x3c54047867b066e 0x4943a883db19f2 0x854584403f8186)) (q (w 0xaec2ab8199032e 0x19e416688a10c62 0x3845418421122e 0xcdc77189090522) (w 0x41c13e89c5030e 0x173c06e80bb0ea2 0x38c07d803f092a 0x9dc1b48e93018a))) (q (q (w 0xe407680df1bda 0x3c5402b803b034a 0x69407180df1d26 0x233201fc0570076) (w 0x2bc78a87510522 0x3ec01f84710902 0x3a4c1b480e30072 0xec02b81a501be)) (q (w 0x2714202890a8073 0x56c13a81030c02 0x3b040ac890a807f 0xfc24389bf138a) (w 0x15c01fc15b04ea 0x23201cc03b0072 0x5c79c85cd0bde 0x4040d280cb00ae)))) (q (q (q (w 0x1ec02b40398072 0xec20680388077 0xee13a8ec08073 0x205202bc7b504d5) (w 0x16e3d487cf091a 0x52a01cc24b0071 0x4b402c4079938a 0x1ee2e8832c80b3)) (q (w 0x56216801503cd 0x1cea041c0b5032d 0x155c107408d80d2 0x5ac384862b142e) (w 0x6fc761874e811f 0x4ac2548de70e9a 0x54406f8c7f0af2 0x4aa057c03903c2))) (q (q (w 0x2bc25b80df0af2 0x1d440128224815f 0x69c355807b107e 0x1ea479e805b0f9e) (w 0xe40a880af0f0e 0x16e7b7808d03c2 0x1cea006c5b30019 0x2343a6405b80b6)) (q (w 0xb4c4fa88b680f7 0x383448140af8072 0x3cdc01c8247015e 0x1ec28a805b091e) (w 0xf2057c7490072 0x1ddc3c584c9033a 0x23403d80af0f06 0xf67b787590072)))))) (q (q (q (q (q (w 0xf4187888b0215 0xf639d805b011a 0x2efc03080750231 0x219416685e90ea2) (w 0x1a5c41f86670d56 0xe4123815710c6 0x78405f81970eaa 0x16e03d8f6f007a)) (q (w 0x91c79b89030071 0x16c24789f50072 0xe403d8f6f0a2a 0xe14708405b8e92) (w 0x2b43638347078a 0x1aac06b80410cbe 0x91c432892b047a 0x1d6402d87448083))) (q (q (w 0x114474405b8e76 0x1f5404b8166808b 0xf402d8635008a 0x4447b7403d811a) (w 0x1cea01ec03d008b 0x65a01ec03d016a 0x116202dccef023e 0x4c44b5407b831e)) (q (w 0x73470e8a98812f 0x6740e08222815f 0xe842f389628163 0x1d540ce8223021a) (w 0x25c0348c7f0072 0x1bcc07085150e76 0x2a0c33d86950cf2 0x1aac057803d01f6)))) (q (q (q (w 0x3ec01c8a830cea 0x1cec04b806918fe 0x1d52057c515007a 0x50433d86950162) (w 0x25c0578751004a 0x3ec28a803900d2 0x1d243a2873b007a 0x26e400c403d9ede)) (q (w 0x3643d5401988e2 0x53c01e40978732 0x24c02d403d9ede 0x104c254816080b7) (w 0x85c62e40af8012 0xf2058c161012e 0xb6c05740bb8066 0xbd45ad841f027a))) (q (q (w 0x2a643e4829b02e2 0x7d401887cf0f8a 0x2be01e8039029e 0xb6c1b28b7b03e1) (w 0x2d6c0158bad015a 0x943ac81710506 0xf40a780af0072 0x2dc04e402b8e76)) (q (w 0x10428e883b060e 0x76411e8c0501f6 0x376c0c486d1059a 0x3bc0d68ec90166) (w 0x7d4018800900ba 0x10601c824700fe 0x25e0b0864d012d 0xa0c0cf80410e9d))))) (q (q (q (q (w 0x158409681710066 0xac01c8097004a 0x1cec3ac814f007a 0x9ac2ab8aa08057) (w 0x2bba020c2e316f6 0x49430082df083e 0xc403f824f096e 0x1cec0a7803d0056)) (q (w 0x324171808e8057 0x264004819703d2 0x264157837d007a 0x4bc01c8097025a) (w 0x227a047c14f007a 0x1fcc03a8f870da2 0x1f943ea83910ffe 0x18d40478809102e))) (q (q (w 0x53c01e80310072 0x11dc094408f8056 0x1f143e987c90f8e 0x1d4a04ec7cb0f9e) (w 0x1d3c01c8d391f26 0xf43ac8031013a 0x23e047802b029e 0x1b344df8041032d)) (q (w 0xac01e812d025e 0x8f2020c08f029e 0x2c166841b0086 0xabc02b86d10dbe) (w 0x359403a82891f0e 0x20243f287d50722 0x18d461c8f4b04f2 0xf402080390062)))) (q (q (q (w 0x2e0a7802b0ac2 0xe0c1ed81730249 0x492020ce15194e 0x171c2c383db09a2) (w 0x15047c3870700ee 0x10e12387f10fd2 0x10c3aa8aad0081 0xe412384b700ea)) (q (w 0xac0a780bb0e9e 0x3e1a005c08f0016 0x200c02086d11c0a 0x7343ef87cf0fda) (w 0xf401884b70016 0x23c015814f0072 0x1147b787450e76 0xc7a005c03d08f2))) (q (q (w 0x1a4508402b88e2 0xf631a800b0ebe 0x2c0ad80690075 0x18d401e875f0077) (w 0x2c01d88e8807b 0x1d1401e83290e76 0xb245ad80208017 0x26a010c00b0ea2)) (q (w 0xee0a3813f003a 0x55c04b80210316 0xe47b7810100fe 0x3ac19240218016) (w 0x26c568813a807b 0xb340ff40418072 0x32547978df08087 0x1a4425480578d62)))))))) (q (q (q (q (q (q (q (w 0xa5c10f81e1065e 0xe41238ad10192 0x23e27e829680ef 0x27664a8ec31be1) (w 0x155c0ef8903059a 0x37a02cc24700b2 0x12a402c80ad8af2 0x23c445821f0482)) (q (w 0x2a40478089048e 0x4ec09f8061014e 0x10943a6824700ee 0xe40c080090eb2) (w 0x55c00582550412 0x387402b869080b3 0x12a43ac8057848e 0x2c0c1a0842f043e))) (q (q (w 0x8ac3a681e10ae6 0x55c02c80050502 0x84227800b0072 0x2c7b781010412) (w 0x1de03f818a80b3 0x2c01c82550076 0x2c08080591ede 0xabc2bc810a8077)) (q (w 0x8b401c8097004e 0x4b404c40278072 0xec06f8101004e 0x2c010844f0412) (w 0x6540e140218e76 0x9e10582810532 0x95401c809b19b5 0x320c382403b8016)))) (q (q (q (w 0x33c030808e80b3 0x8463f8f6e8113 0x29e70e87588043 0x2a628780230aa9) (w 0x82057c2550011 0x9547b74021839e 0x22da059c00b0012 0x1843a68de7013a)) (q (w 0x2e412c8ad30952 0x19204ec00b0072 0x1d4c05ccd2d1bce 0xe43ac80210e9a) (w 0x2ec04e87508177 0x27601080b30eb2 0x1de39d8077027d 0xf600580eb007a))) (q (q (w 0x13a059c0b90e99 0x18409d80d71a5a 0x1aac356883f0442 0x1ff446f87a310ca) (w 0x91c01e87510166 0x784010874d0072 0x2c04e80050502 0x22417540218eb2)) (q (w 0x2c01c8f6f0aaa 0x40048759048e 0x2a4010874d0072 0x2c080800b0042) (w 0x23a019c0330043 0x1cec0128097055e 0x967b7800b0072 0xabc04780610395))))) (q (q (q (q (w 0x2c01c8025000e 0xcc01c8e051ede 0xc9403b40258042 0x84005802501d2) (w 0x860e7800b0202 0x963a482850ea9 0x82019c0af0015 0xd2403d4021808a)) (q (w 0x860468020807b 0x5dc022c07d028d 0x1660188058809f 0x1de12c81610011) (w 0xcc01d8179120d 0x2201dc0210016 0xec2c181110162 0x32c44dc8077096e))) (q (q (w 0x5e409f403b8042 0x311406480778136 0x2b44056810a80f7 0x1ec1208179027e) (w 0x8401d80070066 0x1f9203ec00b0072 0x78431a87d503fa 0x173403e80410216)) (q (w 0x8401c803300f6 0x106005803b000e 0x1044aa80770275 0x2c01c803b000e) (w 0x1e7b78c7f0042 0x1cea01dc4810545 0x26e4235841f00be 0x9c6708adb1962)))) (q (q (q (w 0x1414080390006 0x2c075813b0076 0x112013c0070042 0x22c2e6403b82f2) (w 0x193c32e85cc8083 0x106020858f096e 0x1c01d8005004e 0x18c39d800b0042)) (q (w 0x3dbc0138007000a 0xe45f2829c804f 0x116005813b0042 0xc02280410e75) (w 0x3a4287803b000a 0x2c0108007004e 0x101403c40059ede 0x54c0ec805d016e))) (q (q (w 0x9541368cef185a 0x24c0cb80c902da 0x740198907023e 0x840bd899d1c5e) (w 0xed2003c0310016 0x241c06480070aaa 0x5ec01880390066 0x2c4ce8e2f003a)) (q (w 0x82003cf6f0042 0x1c002815b0492 0x2c080873b0016 0x6842f8810a800b) (w 0xcd40f5800901b2 0x2232003c0050c06 0x23a405e8ca50f2e 0x22005c0050072)))))) (q (q (q (q (q (w 0x1400380cd01da 0x21041bc82ac800f 0x1fc0f8887d00ba 0x81c01780b5025a) (w 0x86001800502ae 0x17433e881f0559 0xb406f8b9b0ad6 0x1fc0f8887d1082)) (q (w 0x2c19a81af025a 0x1ecc0e88eb70e9a 0xe0038003000a 0x3ec24a8149143d) (w 0x1c00184170042 0x1d4475b874d0016 0x23a405e87b303a2 0x7ca001c0050072))) (q (q (w 0xb440e8809901e6 0x1401c814f025a 0x2e16081f0800f 0x2c0018b9b17a1) (w 0x1400387b303a2 0xc40c89be8007 0xe00286030016 0x6840788ad10029)) (q (w 0xc00284270f36 0x1d3c32f8018800f 0x109c0aa83bb02c6 0x224c01c8247000a) (w 0x1d3443286ab0d62 0x190c2b08039000e 0x1d6447480031bce 0x1d1403a823c800f)))) (q (q (q (w 0xe43a682470e9e 0x1d6447480031bce 0x50a003c00701f6 0x1b7c42e80711aaa) (w 0x6ec0cc834708ae 0x16c4288874508a2 0x2e3a880050072 0x7343d48f3d0121)) (q (w 0x1d4c3a785290f0e 0x564748de70e9a 0x1c3475d86230fc5 0x115c36f86d710ba) (w 0x189411a853f068e 0x6dc13081970362 0x16c428887450016 0x1d4475b8d39002a))) (q (q (w 0x379c0028039000e 0x1d3a003c8e90006 0x3adc3a6874511ee 0xe4474800700da) (w 0x284003c0031bce 0x23147a2892a8017 0x1d143a7874900ea 0x7c200acde70e9a)) (q (w 0x3adc134801504de 0xe400382cf0016 0x9ca001c003000a 0x3aec0a080d701f6) (w 0x1d4002810f0072 0x1e002810f0072 0x44c03a82830eb1 0x1d1401c8005021e))))) (q (q (q (q (w 0xc08882690e9a 0x205405187a88007 0x3aec4958679048e 0x2e002803900ea) (w 0x1421381a90ea5 0x1d3c3ac803900ea 0x5608888e90e8a 0x228401c803d0ea9)) (q (w 0x1d2400cc6f31192 0x8601c8ebb0cf2 0x1d4475b874f0e8a 0x560a788e9002a) (w 0x19e43a480190b41 0x1d3c07380391d76 0x9e3a28015029e 0x1a9436e802b08ad))) (q (q (w 0x1d540ce83490572 0x1d3c75b82111bce 0x914760874907d6 0x54013815b02de) (w 0x1a00ac039029e 0x78415940279f22 0x6440cc8327044a 0x140b281a30326)) (q (w 0xb34013402b8072 0x1c33d86950056 0xe4002810f00ea 0x23a43a68745029e) (w 0xaa013c003002a 0x19d434a86ab0086 0xe403a80070cf6 0x1d343a28005021e)))) (q (q (q (w 0x540888003029e 0x9cc06b80c08007 0x1a5c07e88c90d9e 0x1d6412382210d26) (w 0x56c01c810f00ea 0x1415981e1048a 0x1d343aa83490e8a 0x44400182451d82)) (q (w 0x54087814f004e 0x1a346f34003800a 0x9f420a82b7046e 0x1400b828b0526) (w 0x1d640558752800f 0x5601c8005038e 0xd6c00283950015 0x2e3a780151bce))) (q (q (w 0x9e55a88650f51 0x9a015c60300a5 0xe401582cd040a 0x1aac0338751000a) (w 0x19e433a827d1142 0xe475d80110516 0x2c75b874f0ea2 0x2e3a688e90006)) (q (w 0x2e00580031e71 0xe475d88cf000d 0x35c2138266800f 0x2c2898683000e) (w 0x1d3400a80050006 0x3ce43a7874911d2 0x843a840078006 0x2c003874f1d6e))))))) (q (q (q (q (q (q (w 0x284003c74511d2 0x11c416389be8017 0x3ad425b86b70cfa 0x1d40028a33059a) (w 0x1d2401c801104fa 0xc3a6874f1e72 0x2c75b8751000e 0x1c1348f38800f)) (q (w 0xc20687450006 0x1e6c13e81b88007 0xc2a003c101010a 0x180c25b8af1137e) (w 0x109c2e6400b800a 0x255413940158202 0x2d42010c0050202 0x109c068879b0342))) (q (q (w 0x1400180278202 0x4d441c8296805f 0xcd42ba85770202 0x191c3af403381be) (w 0x73c01c80570862 0xc14b81e10e9a 0x1ab4053403d8ea6 0x1d4401c87490032)) (q (w 0xf4063806b0083 0x35c00181010e9a 0xec46ab403d8eb2 0x1b443a883df0082) (w 0xe40ad81170dda 0x4fc16580610ea6 0x1d3401e87590202 0xcc0a7874f0006)))) (q (q (q (w 0xce0028003005e 0x1fd43fe882f1061 0x1401c87a3192a 0x1060028026807b) (w 0x1d4c0e780650eb1 0x379c01780439a72 0xbe01c874d0066 0x2f1c3028bb91d85)) (q (w 0x149c0aa83450952 0x109c32a817f0092 0x5bc00280390202 0xc3a687530eb2) (w 0x4cc0a340338e9e 0x4540aa804d03aa 0x40421386550092 0xe40198104808b))) (q (q (w 0x3d1c3ac4033805e 0x12a4358874f1126 0xb045cd89cd065a 0x2d401582cd05d2) (w 0x73c002874d0c06 0xbc79c802f0066 0x4c1c182428067 0x10dc1b7833d0d82)) (q (w 0x355c58384a9074e 0x113c1ef8ec30d86 0x224c3558721048e 0x219435789310d62) (w 0x1d4c3a7801382de 0xe43a680030a32 0x1263ac80331bce 0x1d24003819d0025))))) (q (q (q (q (w 0x124289803d0e9e 0x219435586ad0d3e 0xc002816f0eb2 0x379c01780390e9a) (w 0xcc6f380430066 0x112003c74d0072 0x4440e3820508fa 0x2bdc0c64013800a)) (q (w 0xba420b82c108e2 0x1d4401585cb059a 0x37c12689ef1e72 0x1d340098111039e) (w 0xc0038005040a 0x35c4bf40138e9e 0x1400b805104fa 0x379c036874902de))) (q (q (w 0xae3a680070026 0x10541a689d9043d 0x1b428980170516 0x1c001802b000a) (w 0x444003402b8026 0x1d540ce8228805f 0x4413e80390eba 0xbc0e782050ea2)) (q (w 0x1d3400380130056 0xac439140078e92 0x4e3ac874f0eaa 0xbe023802b8072) (w 0x1c8401782bd0f3d 0x6c3a880a70d56 0xe4023838f004e 0x444003814f0e9a)))) (q (q (q (w 0x7aa00dc003000a 0xec1248009129e 0x1bc015817913f2 0x1401387510202) (w 0xc003801b029e 0x5e401d80548037 0x6e088801a8057 0x1413781c50105)) (q (w 0x6e00d8748805f 0x1430184b7010d 0xc080801b1e72 0x2c79c4033800e) (w 0x2e003801b0066 0x17343a882c50021 0x1400a84b7054a 0xc080801b000e))) (q (q (w 0xb2a008c01b1e72 0xcfc1cd8c83009a 0x12dc152819b0916 0x14080806f002a) (w 0xc00580111e72 0x1032003c01b000e 0xc0808021029a 0x31fc001c005000e)) (q (w 0x1aac34f8024800f 0x379c3a68eb710ca 0x38ec001400b8eb2 0x144c301834c8023) (w 0x5600280070022 0x1a7c13380d7056d 0x1aac13e8749084e 0xe43a68865002e)))))) (q (q (q (q (q (w 0xc1df810f1bce 0x1a0c00a80a1000a 0x1c3ac80110a26 0x16b46ce4015800a) (w 0xf1a00ac003002a 0xa42388081050e 0x6f417481d90582 0x273425b83750926)) (q (w 0x37445780a506aa 0x1c3c2e58001012a 0x1d4401c80b50c06 0x1c289809f1d6e) (w 0xc1df810f0022 0x440058015000a 0xefc08780150072 0x37a005c0050006))) (q (q (w 0x2c00180158b5a 0x1444006400b84d2 0xc00580051e72 0x109c1ae400d840a) (w 0x29c07d882a8037 0x2421e803903a6 0x4002839302d2 0x1843cb83fc8043)) (q (w 0xe401084f507ea 0xe4c0b48009087a 0x1d240018001000a 0x2400d8eb70e9a) (w 0x16cc1c9800102d2 0x3400283bf021e 0x2c79c87450006 0x34a006c003002a)))) (q (q (q (w 0x10f400280010972 0xfe4760800b1e72 0xc00688e907d6 0xbac0b4893a8017) (w 0x143c004400d8726 0x8c00ac1010002 0xe430185cb0392 0x1c79c80050a26)) (q (w 0x6e001800b0022 0x4040008adb01b9 0x4e2000c005002e 0x1ab43ae8755033a) (w 0x4401c875910ca 0xefc087801b1bce 0x46001874d000a 0x163c3a880730eb9))) (q (q (w 0x6c6f38d9d005e 0x1d3400283bf021e 0x1d2400880030b66 0x1400183bf021e) (w 0x34e413287528023 0xadc2e6821f0d4a 0x40400a80d70046 0x400b829304fa)) (q (w 0x43c00d8de70016 0x440028003077e 0xc1df810f0e92 0x4040064001800a) (w 0x479c400d800a 0x4040354001800e 0xefc08780070526 0x400580050006))))) (q (q (q (q (w 0xe03a81a88003 0x1d3a003c0690001 0x109c3a282bf0006 0x1408887590072) (w 0x1c6c25482d48007 0x1d643aa875300ea 0x1d243a880390e9e 0xc75b81110e8a)) (q (w 0x2e0a780010062 0x8ec78c82cd0c65 0x16a008c6d90122 0x37c40088ca50306) (w 0x6433c40118062 0x2c01c8011001e 0xc40018eb70ea2 0x3e0008111029e))) (q (q (w 0xac43938d6b04a5 0x3c3be87830f0e 0x2c274814f0072 0x408880030ea2) (w 0x2e00080310e92 0x1be422b861b1ac1 0xd2401b80910dbe 0x1d743aa8075033a)) (q (w 0x1d4400280390e9e 0x401880031d6e 0x1d243a2800b029e 0x3ce2001c0010062) (w 0xe0018007800e 0xe0018c7f000d 0x406f85b11241 0x1401380028017)))) (q (q (q (w 0xa5c2f7821e801f 0x15e4062845b09a6 0x4a008c575071a 0x20e410d8009009e) (w 0x404008824102d2 0x16cc001816d0072 0x1a4002811101be 0x3c00080310ea2)) (q (w 0x2e00089210016 0x1c8c06b8177027d 0x1c8436b8ccf08ae 0x1d0c1a4855f0dc6) (w 0x1d3c3af875d0eaa 0x1a40a7816d0072 0x3c69c80010ea2 0x1d4c00181010016))) (q (q (w 0x2c02c800c8017 0x3c00180010202 0xed2005c0011242 0x31fc01382530202) (w 0x4002817b0072 0x27640f5802a801b 0x4040af804b076a 0x53c0bd80310072)) (q (w 0x340208001000a 0x743b880f6801b 0x57c4ce8e2f138a 0x5ec00682930202) (w 0x1400180310016 0x401887490002 0xc0b680348007 0xfc001400b8002))))))))) (q (q (q (w 0x5bc00f800d8016 0x56c0b6890b023e 0x3e000800b0006 0x2144333814505ad) (w 0xb3415c86a30d4a 0x9b4674833900c2 0x14340048197005a 0x68407d81090bf2)) (q (w 0x3c0f5842300de 0x3475b82451446 0x84c0b7806915fa 0x1d540ce890b023e) (w 0x140a7815b02da 0xc400187490016 0x2004c0390002 0x102412e400d8126))) (q (q (w 0x242c006800f0012 0x2c001815b02da 0x24c00740098002 0x5b4485886b0966) (w 0x40058003000a 0x4dc2e740098012 0x1ac09f81210192 0xc004815b0202)) (q (w 0x1c00280010062 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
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
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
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
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h12 h61 h76 h94 h95 h109 h123 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u59 := (R u63 (R u61 Z3237 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3920 u12 12) u76 76)
  have u81 := (R (R Z3921 u12 12) u76 76)
  have u33 := (R (R Z3926 u12 12) u76 76)
  have u97 := (R (R Z3927 u12 12) u76 76)
  have u50 := (R (R Z3932 u12 12) u76 76)
  have u114 := (R (R Z3933 u12 12) u76 76)
  have good : Claims4 f s2546780 := ⟨⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z4153,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R Z1072 u81 81),Z2053,(R Z2990 u50 50)⟩,⟨Z333,Z1247,Z2255,Z3488⟩,⟨Z621,(R (R Z1499 u95 95) u125 125),Z2479,Z3829⟩,⟨Z819,(R u98 Z1841 98),(R Z2750 u125 125),Z3972⟩⟩,⟨⟨(R u65 Z127 65),(R (R Z1153 u31 31) u55 55),Z2093,(R (R Z3094 u59 59) u64 64)⟩,⟨Z353,(R u18 Z1302 18),(R (R u109 Z2325 109) u125 125),Z3575⟩,⟨(R u109 Z664 109),(R u94 Z1547 94),(R (R Z2619 u55 55) u59 59),Z3881⟩,⟨(R Z938 u17 17),(R u34 Z1911 34),(R Z2801 u114 114),Z4039⟩⟩,⟨⟨(R u1 Z211 1),Z1187,(R u98 Z2148 98),(R u61 (R Z3149 u45 45) 61)⟩,⟨(R u1 Z423 1),Z1381,(R u109 Z2364 109),Z3644⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1736 98),Z2652,Z3917⟩,⟨(R Z967 u81 81),(R (R Z1979 u47 47) u55 55),(R (R Z2880 u55 55) u64 64),Z4063⟩⟩,⟨⟨Z300,Z1216,Z2203,Z3328⟩,⟨Z531,Z1427,(R u127 (R u109 Z2424 109) 127),Z3756⟩,⟨Z781,(R Z1793 u97 97),Z2700,Z3940⟩,⟨Z1023,Z2020,(R u61 Z2919 61),Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z4157,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1103 82),Z2057,Z2997⟩,⟨Z340,Z1265,(R Z2271 u76 76),Z3496⟩,⟨Z646,(R u94 Z1530 94),(R Z2486 u128 128),Z3847⟩,⟨(R Z826 u76 76),Z1881,Z2755,Z3978⟩⟩,⟨⟨Z139,Z1161,(R u109 Z2103 109),(R (R Z3118 u123 123) u128 128)⟩,⟨Z387,(R u82 Z1323 82),Z2329,Z3613⟩,⟨(R Z695 u30 30),Z1606,Z2624,Z3900⟩,⟨Z949,(R u98 Z1932 98),(R u127 Z2834 127),Z4046⟩⟩,⟨⟨(R u65 Z231 65),Z1192,(R u98 Z2157 98),(R u94 Z3221 94)⟩,⟨(R u65 Z447 65),(R (R Z1392 u95 95) u123 123),Z2369,Z3680⟩,⟨Z755,Z1763,Z2679,(R (R Z3923 u12 12) u76 76)⟩,⟨(R u18 Z981 18),Z1990,Z2888,Z4070⟩⟩,⟨⟨Z310,Z1223,(R Z2219 u123 123),Z3339⟩,⟨Z555,(R Z1441 u76 76),Z2435,Z3762⟩,⟨Z791,Z1799,(R u61 Z2717 61),Z3949⟩,⟨Z1051,Z2031,Z2932,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4161,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1114 82),Z2061,Z3010⟩,⟨Z344,Z1274,(R u109 Z2304 109),Z3536⟩,⟨(R u109 Z653 109),(R u94 Z1535 94),Z2525,Z3861⟩,⟨(R u82 Z906 82),Z1888,Z2782,Z4019⟩⟩,⟨⟨Z186,(R Z1176 u95 95),(R u34 Z2119 34),(R (R Z3122 u123 123) u128 128)⟩,⟨Z402,(R u94 (R u82 Z1332 82) 94),Z2345,Z3618⟩,⟨(R u94 Z711 94),(R (R Z1631 u31 31) u64 64),Z2639,Z3906⟩,⟨Z953,(R u98 Z1942 98),(R u127 Z2843 127),Z4050⟩⟩,⟨⟨(R u65 Z238 65),Z1200,Z2179,(R u127 Z3260 127)⟩,⟨Z455,Z1398,Z2375,Z3688⟩,⟨Z772,Z1777,Z2690,(R (R Z3929 u12 12) u76 76)⟩,⟨(R u82 Z999 82),Z2006,(R Z2906 u128 128),Z4076⟩⟩,⟨⟨Z318,Z1227,Z2223,Z3399⟩,⟨(R Z559 u76 76),Z1447,(R (R Z2458 u47 47) u64 64),Z3784⟩,⟨Z805,(R u34 Z1814 34),Z2733,Z3957⟩,⟨Z1058,Z2042,Z2958,Z4122⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4165,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1121 82),Z2068,Z3071⟩,⟨Z348,(R Z1285 u81 81),(R u109 Z2317 109),Z3543⟩,⟨Z658,(R u94 Z1540 94),Z2594,Z3866⟩,⟨Z917,(R u109 Z1898 109),Z2789,Z4033⟩⟩,⟨⟨(R u1 Z199 1),(R Z1181 u95 95),(R u34 Z2131 34),(R u63 (R u61 Z3128 61) 63)⟩,⟨Z406,(R (R Z1366 u31 31) u59 59),(R u109 Z2359 109),Z3633⟩,⟨Z725,(R (R Z1657 u95 95) u128 128),(R Z2644 u123 123),Z3913⟩,⟨Z963,(R u98 Z1949 98),(R u127 Z2850 127),Z4059⟩⟩,⟨⟨Z275,Z1212,(R (R Z2196 u47 47) u59 59),Z3319⟩,⟨Z525,Z1412,(R u127 Z2416 127),Z3719⟩,⟨(R Z776 u95 95),Z1781,(R Z2694 u114 114),(R (R Z3936 u12 12) u76 76)⟩,⟨(R u82 Z1010 82),Z2010,(R Z2911 u128 128),Z4105⟩⟩,⟨⟨Z329,Z1233,Z2231,Z3463⟩,⟨(R Z563 u76 76),(R u94 Z1478 94),Z2466,Z3792⟩,⟨Z812,(R u98 Z1836 98),Z2742,Z3965⟩,⟨Z1065,Z2046,(R Z2963 u125 125),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4154,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1074 u81 81),Z2054,Z2992⟩,⟨Z334,Z1248,Z2257,Z3489⟩,⟨Z630,(R u94 Z1527 94),(R Z2482 u128 128),Z3830⟩,⟨Z823,Z1852,(R Z2751 u125 125),Z3975⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1154 u31 31) u55 55),(R u109 Z2096 109),(R (R Z3096 u59 59) u64 64)⟩,⟨Z377,(R u18 Z1303 18),(R (R u109 Z2326 109) u125 125),Z3577⟩,⟨Z665,(R u94 Z1548 94),(R (R Z2620 u55 55) u59 59),(R (R Z3895 u12 12) u76 76)⟩,⟨(R Z940 u17 17),(R u34 Z1916 34),(R Z2802 u114 114),Z4041⟩⟩,⟨⟨(R u1 Z212 1),Z1189,(R u98 Z2151 98),Z3177⟩,⟨(R u65 Z434 65),(R Z1388 u95 95),(R u109 Z2365 109),Z3661⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1739 98),Z2665,(R (R Z3918 u12 12) u76 76)⟩,⟨(R Z969 u81 81),(R (R Z1982 u47 47) u55 55),(R (R Z2881 u55 55) u64 64),Z4064⟩⟩,⟨⟨Z302,Z1217,Z2205,Z3333⟩,⟨Z550,Z1429,(R u127 Z2425 127),Z3758⟩,⟨Z785,(R Z1794 u97 97),(R u61 Z2705 61),Z3944⟩,⟨Z1037,Z2021,Z2922,Z4112⟩⟩⟩,⟨⟨⟨⟨Z88,Z4158,Z88,Z88⟩,(R u94 (R u82 Z1107 82) 94),Z2058,Z2998⟩,⟨Z341,Z1267,(R Z2273 u76 76),Z3500⟩,⟨(R u109 Z648 109),(R u94 Z1532 94),(R Z2487 u128 128),Z3848⟩,⟨(R Z829 u76 76),Z1882,Z2756,Z3979⟩⟩,⟨⟨(R (R Z165 u2 2) u12 12),Z1162,Z2106,(R (R Z3119 u123 123) u128 128)⟩,⟨Z388,(R u94 (R u82 Z1325 82) 94),Z2341,Z3614⟩,⟨(R u94 Z700 94),Z1623,Z2627,Z3901⟩,⟨Z950,(R u98 Z1936 98),(R u127 Z2837 127),Z4047⟩⟩,⟨⟨(R u65 Z232 65),Z1196,(R u98 Z2158 98),(R u94 Z3222 94)⟩,⟨(R u65 Z449 65),(R (R Z1393 u95 95) u123 123),Z2370,Z3683⟩,⟨Z757,Z1764,Z2680,(R (R Z3924 u12 12) u76 76)⟩,⟨(R u18 Z983 18),Z2002,Z2897,Z4073⟩⟩,⟨⟨Z314,Z1224,(R Z2220 u123 123),Z3352⟩,⟨Z556,(R Z1443 u76 76),Z2446,Z3763⟩,⟨Z792,(R u34 Z1810 34),Z2727,Z3950⟩,⟨Z1052,Z2039,Z2946,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4162,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1115 82),Z2062,(R Z3015 u114 114)⟩,⟨Z345,Z1277,(R u109 Z2307 109),Z3539⟩,⟨(R u109 Z654 109),(R u94 Z1536 94),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3862⟩,⟨(R u82 Z907 82),(R u109 Z1892 109),Z2783,Z4023⟩⟩,⟨⟨(R (R Z189 u66 66) u76 76),(R Z1177 u95 95),(R u34 Z2122 34),(R Z3123 u128 128)⟩,⟨Z403,Z1341,(R u109 Z2356 109),Z3619⟩,⟨(R u94 Z713 94),(R u94 Z1643 94),(R Z2641 u123 123),Z3907⟩,⟨Z960,(R u98 Z1943 98),(R u127 Z2846 127),Z4053⟩⟩,⟨⟨(R u65 Z239 65),Z1202,(R (R Z2191 u47 47) u59 59),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨(R (R Z509 u66 66) u76 76),Z1401,Z2381,Z3697⟩,⟨(R Z773 u95 95),Z1778,Z2691,(R (R Z3931 u12 12) u76 76)⟩,⟨(R u82 Z1000 82),Z2007,(R Z2907 u128 128),Z4077⟩⟩,⟨⟨Z319,Z1230,Z2224,Z3452⟩,⟨(R Z560 u76 76),(R u61 Z1465 61),(R (R Z2459 u47 47) u64 64),Z3787⟩,⟨Z806,(R u98 Z1826 98),Z2736,Z3959⟩,⟨Z1059,Z2043,(R (R Z2959 u123 123) u125 125),Z4123⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4166,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1129,Z2080,Z3091⟩,⟨Z349,(R Z1286 u81 81),(R u109 Z2320 109),Z3559⟩,⟨(R u109 Z659 109),(R u94 Z1541 94),Z2604,Z3868⟩,⟨Z922,(R Z1901 u97 97),Z2793,Z4034⟩⟩,⟨⟨(R u1 Z205 1),Z1182,(R u34 Z2132 34),(R u63 (R u61 Z3135 61) 63)⟩,⟨(R u1 Z417 1),(R (R Z1367 u31 31) u59 59),(R u109 Z2361 109),Z3639⟩,⟨Z726,(R u34 Z1723 34),(R Z2645 u123 123),Z3914⟩,⟨(R Z964 u81 81),(R u98 Z1950 98),(R u127 Z2852 127),Z4060⟩⟩,⟨⟨Z276,Z1213,Z2197,Z3324⟩,⟨Z528,Z1421,(R u127 Z2418 127),Z3721⟩,⟨Z777,Z1789,(R Z2696 u114 114),(R (R Z3937 u12 12) u76 76)⟩,⟨(R u82 Z1011 82),Z2011,Z2912,Z4108⟩⟩,⟨⟨Z330,Z1234,Z2250,Z3464⟩,⟨Z618,(R u94 Z1479 94),Z2468,Z3794⟩,⟨Z813,(R u98 Z1837 98),Z2745,Z3966⟩,⟨Z1069,Z2047,(R (R Z2964 u123 123) u125 125),Z4138⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4155,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1088 18),Z2055,Z2994⟩,⟨Z335,(R Z1260 u17 17),Z2261,Z3493⟩,⟨Z632,(R u94 Z1528 94),(R Z2484 u128 128),Z3831⟩,⟨(R Z824 u76 76),(R (R Z1877 u33 33) u45 45),(R Z2752 u125 125),Z3976⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1155 u31 31) u55 55),(R u109 Z2097 109),Z3111⟩,⟨Z378,(R u82 Z1316 82),(R (R u109 Z2327 109) u125 125),Z3578⟩,⟨Z680,(R u94 Z1551 94),Z2621,Z3896⟩,⟨(R Z941 u17 17),(R u34 Z1918 34),(R Z2804 u114 114),Z4044⟩⟩,⟨⟨(R u65 Z221 65),Z1190,(R u98 Z2152 98),(R u61 Z3183 61)⟩,⟨(R u65 Z443 65),(R (R Z1389 u95 95) u123 123),Z2367,Z3663⟩,⟨(R (R Z750 u31 31) u47 47),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2670 u50 50),(R (R Z3919 u12 12) u76 76)⟩,⟨(R u18 Z971 18),(R (R Z1983 u47 47) u55 55),(R (R Z2883 u55 55) u64 64),Z4067⟩⟩,⟨⟨Z308,Z1218,Z2211,Z3335⟩,⟨Z551,Z1433,(R u127 Z2427 127),Z3760⟩,⟨Z786,(R Z1795 u97 97),(R u61 Z2708 61),Z3945⟩,⟨Z1038,Z2025,(R u61 Z2929 61),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4159,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1109 82),Z2059,Z3003⟩,⟨Z342,Z1268,(R Z2275 u76 76),Z3505⟩,⟨(R u109 Z651 109),(R u94 Z1533 94),Z2488,Z3858⟩,⟨(R u18 Z891 18),(R u109 Z1886 109),Z2757,Z3980⟩⟩,⟨⟨Z173,Z1167,(R u109 Z2109 109),(R (R Z3120 u123 123) u128 128)⟩,⟨Z400,(R u82 Z1329 82),Z2342,Z3616⟩,⟨(R u94 Z705 94),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2632,Z3902⟩,⟨Z951,(R u98 Z1937 98),(R u127 Z2840 127),Z4048⟩⟩,⟨⟨(R u65 Z233 65),Z1197,(R u98 Z2160 98),(R u94 Z3223 94)⟩,⟨(R u65 Z450 65),Z1394,Z2371,Z3684⟩,⟨Z759,(R Z1769 u33 33),Z2681,(R (R Z3925 u12 12) u76 76)⟩,⟨(R u82 Z997 82),Z2003,Z2901,Z4074⟩⟩,⟨⟨Z315,Z1225,(R Z2221 u123 123),Z3380⟩,⟨Z557,(R Z1445 u76 76),Z2448,Z3764⟩,⟨Z793,(R u34 Z1811 34),Z2729,Z3952⟩,⟨Z1053,Z2040,Z2947,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4163,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u94 (R u82 Z1119 82) 94),Z2063,(R Z3016 u114 114)⟩,⟨Z346,Z1280,(R u109 Z2309 109),Z3540⟩,⟨Z656,(R u94 Z1538 94),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3863⟩,⟨(R u82 Z910 82),(R u109 Z1893 109),Z2787,Z4025⟩⟩,⟨⟨(R (R Z191 u66 66) u76 76),(R Z1179 u95 95),(R u34 Z2125 34),(R u63 (R u61 Z3125 61) 63)⟩,⟨Z404,(R (R Z1363 u31 31) u59 59),(R u109 Z2357 109),Z3620⟩,⟨Z719,(R u94 Z1644 94),(R Z2642 u123 123),Z3909⟩,⟨Z961,(R u98 Z1944 98),(R u127 Z2847 127),Z4054⟩⟩,⟨⟨Z244,Z1210,(R (R Z2193 u47 47) u59 59),Z3317⟩,⟨(R (R Z511 u66 66) u76 76),Z1403,(R u127 (R u109 Z2411 109) 127),Z3706⟩,⟨(R Z774 u95 95),Z1779,Z2692,(R (R Z3934 u12 12) u76 76)⟩,⟨(R u82 Z1007 82),Z2008,(R Z2909 u128 128),Z4078⟩⟩,⟨⟨Z320,Z1231,Z2226,Z3460⟩,⟨(R Z561 u76 76),(R u61 Z1466 61),(R (R Z2460 u47 47) u64 64),Z3789⟩,⟨Z807,(R u98 Z1827 98),Z2738,Z3960⟩,⟨Z1063,Z2044,(R (R Z2960 u123 123) u125 125),Z4135⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4167,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1135,(R (R Z2089 u33 33) u45 45),(R (R Z3092 u59 59) u64 64)⟩,⟨Z350,(R u18 Z1290 18),(R (R u109 Z2323 109) u125 125),Z3560⟩,⟨(R u109 Z660 109),(R u94 Z1542 94),(R (R Z2615 u55 55) u59 59),Z3872⟩,⟨Z935,Z1905,Z2794,Z4035⟩⟩,⟨⟨(R u1 Z206 1),Z1184,(R u34 Z2134 34),(R u63 (R u61 Z3137 61) 63)⟩,⟨(R u1 Z420 1),Z1370,(R u109 Z2362 109),Z3641⟩,⟨Z735,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R Z2646 u123 123),Z3915⟩,⟨(R Z965 u81 81),Z1955,Z2855,Z4061⟩⟩,⟨⟨(R Z298 u66 66),Z1214,Z2198,Z3325⟩,⟨Z529,Z1424,(R u127 (R u109 Z2420 109) 127),Z3722⟩,⟨Z779,Z1790,(R Z2697 u114 114),(R (R Z3938 u12 12) u76 76)⟩,⟨(R u82 Z1012 82),Z2014,(R u61 Z2917 61),Z4109⟩⟩,⟨⟨Z331,Z1235,Z2252,Z3465⟩,⟨Z619,(R u94 Z1481 94),Z2472,Z3826⟩,⟨Z817,(R u98 Z1839 98),(R Z2747 u125 125),Z3969⟩,⟨(R Z1070 u81 81),Z2051,Z2965,Z4139⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4156,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1089 18),Z2056,Z2995⟩,⟨Z336,Z1262,Z2266,Z3495⟩,⟨Z645,(R u94 Z1529 94),(R Z2485 u128 128),Z3832⟩,⟨(R Z825 u76 76),(R u109 Z1880 109),Z2753,Z3977⟩⟩,⟨⟨(R u65 Z130 65),Z1159,(R u109 Z2102 109),Z3117⟩,⟨Z384,(R u94 (R u82 Z1319 82) 94),(R (R u109 Z2328 109) u125 125),Z3579⟩,⟨(R Z694 u30 30),(R u94 Z1552 94),Z2623,Z3897⟩,⟨Z948,(R u34 Z1922 34),(R Z2805 u114 114),Z4045⟩⟩,⟨⟨(R u65 Z225 65),Z1191,(R u98 Z2154 98),(R u61 Z3185 61)⟩,⟨(R u65 Z446 65),(R (R Z1390 u95 95) u123 123),Z2368,Z3670⟩,⟨Z751,Z1746,Z2678,(R (R Z3922 u12 12) u76 76)⟩,⟨(R u18 Z973 18),(R (R Z1984 u47 47) u55 55),(R (R Z2884 u55 55) u64 64),Z4068⟩⟩,⟨⟨Z309,Z1222,(R Z2217 u123 123),Z3337⟩,⟨Z554,Z1438,(R u127 Z2428 127),Z3761⟩,⟨Z787,(R Z1796 u97 97),(R u61 Z2709 61),Z3946⟩,⟨Z1039,Z2028,(R u61 Z2930 61),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4160,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u94 (R u82 Z1113 82) 94),Z2060,Z3004⟩,⟨Z343,Z1273,(R u109 Z2303 109),Z3506⟩,⟨Z652,(R u94 Z1534 94),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3860⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u109 Z1887 109),Z2781,Z4017⟩⟩,⟨⟨Z174,Z1168,(R Z2114 u97 97),(R Z3121 u123 123)⟩,⟨Z401,(R u94 (R u82 Z1331 82) 94),Z2343,Z3617⟩,⟨(R u94 Z709 94),(R (R (R Z1630 u30 30) u31 31) u64 64),Z2633,Z3903⟩,⟨Z952,(R u98 Z1938 98),(R u127 Z2841 127),Z4049⟩⟩,⟨⟨(R u65 Z237 65),Z1199,Z2170,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z452 65),Z1395,Z2374,Z3686⟩,⟨Z761,(R Z1770 u33 33),Z2682,(R (R Z3928 u12 12) u76 76)⟩,⟨(R u82 Z998 82),Z2005,Z2904,Z4075⟩⟩,⟨⟨Z317,Z1226,(R Z2222 u123 123),Z3397⟩,⟨Z558,(R Z1446 u76 76),(R (R Z2456 u47 47) u64 64),Z3774⟩,⟨Z797,(R u34 Z1813 34),Z2732,Z3956⟩,⟨Z1057,Z2041,Z2948,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4164,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u94 (R u82 Z1120 82) 94),Z2064,(R Z3017 u114 114)⟩,⟨Z347,(R Z1282 u81 81),(R u109 Z2313 109),Z3542⟩,⟨(R u109 Z657 109),(R u94 Z1539 94),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3864⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z1894,Z2788,Z4030⟩⟩,⟨⟨Z194,(R Z1180 u95 95),(R u34 Z2128 34),(R u63 (R u61 Z3126 61) 63)⟩,⟨Z405,(R (R Z1364 u31 31) u59 59),(R u109 Z2358 109),Z3632⟩,⟨Z724,(R u94 Z1646 94),Z2643,Z3912⟩,⟨Z962,(R u98 Z1948 98),(R u127 Z2849 127),Z4056⟩⟩,⟨⟨(R Z272 u2 2),Z1211,(R (R Z2195 u47 47) u59 59),Z3318⟩,⟨Z512,Z1407,(R u127 Z2414 127),Z3716⟩,⟨(R Z775 u95 95),Z1780,Z2693,(R (R Z3935 u12 12) u76 76)⟩,⟨(R u82 Z1009 82),Z2009,(R Z2910 u128 128),Z4103⟩⟩,⟨⟨Z328,Z1232,Z2229,Z3462⟩,⟨(R Z562 u76 76),(R u61 Z1467 61),Z2462,Z3791⟩,⟨Z811,(R u98 Z1828 98),Z2739,Z3964⟩,⟨Z1064,Z2045,(R (R Z2961 u123 123) u125 125),Z4136⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1151 u31 31) u55 55),(R u109 Z2091 109),(R (R Z3093 u59 59) u64 64)⟩,⟨Z351,(R u18 Z1297 18),(R u109 Z2324 109),Z3572⟩,⟨(R u109 Z663 109),(R u94 Z1546 94),(R (R Z2616 u55 55) u59 59),Z3875⟩,⟨Z937,(R u34 Z1906 34),Z2795,Z4038⟩⟩,⟨⟨(R u1 Z207 1),Z1186,(R u98 Z2145 98),(R u63 (R u61 Z3139 61) 63)⟩,⟨(R u1 Z421 1),Z1375,(R u109 Z2363 109),Z3642⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1735 98),Z2647,Z3916⟩,⟨(R Z966 u81 81),Z1958,Z2859,Z4062⟩⟩,⟨⟨(R Z299 u66 66),Z1215,Z2200,Z3327⟩,⟨Z530,Z1425,(R u127 (R u109 Z2422 109) 127),Z3724⟩,⟨Z780,Z1792,(R Z2699 u114 114),(R (R Z3939 u12 12) u76 76)⟩,⟨Z1021,Z2019,(R u61 Z2918 61),Z4110⟩⟩,⟨⟨Z332,Z1236,Z2254,Z3467⟩,⟨Z620,Z1490,Z2474,Z3828⟩,⟨Z818,(R u98 Z1840 98),(R Z2748 u125 125),Z3970⟩,⟨(R Z1071 u81 81),Z2052,Z2966,Z4140⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
