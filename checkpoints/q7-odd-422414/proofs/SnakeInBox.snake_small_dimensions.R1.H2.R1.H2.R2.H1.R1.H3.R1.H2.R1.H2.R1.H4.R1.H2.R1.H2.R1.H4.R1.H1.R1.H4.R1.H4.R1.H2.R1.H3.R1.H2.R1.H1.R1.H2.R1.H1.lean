import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3318163) (lf 90119) (lf 90119)) (lf 18143888220177) (lf 35738221912093) (lf 1585320401323098144)) (node (node (lf 918820095555379338) (lf 86871619387416) (lf 918820095555379338) (lf 918820095555379338)) (lf 1384489) (lf 15503794375) (lf 129207851638955)) (node (node (lf 12013756563) (lf 15704342563) (lf 12013756563) (lf 12013756563)) (lf 792729753094504590) (lf 114363102478534) (lf 1693419987324829752)) (node (node (lf 32437539397651) (lf 15704342595) (lf 32437539397651) (lf 32437539397651)) (lf 1396146674501730326) (lf 14564253847) (lf 3490073))) (node (node (node (lf 4764852231) (lf 3211625) (lf 4764852231) (lf 4764852231)) (lf 106113677893785) (lf 139100905971869) (lf 133056612294818)) (node (node (lf 87420906365067) (lf 136349643374616) (lf 87420906365067) (lf 87420906365067)) (lf 15637749897) (lf 14564270279) (lf 139104396091565)) (node (node (lf 30238650343447) (lf 11677769774) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849705) (lf 132505178595533) (lf 942187)) (node (node (lf 711654513434574986) (lf 15435874394) (lf 711654513434574986) (lf 711654513434574986)) (lf 35737953558553) (lf 15101272265) (lf 3326245))) (node (node (node (lf 110511187370119) (lf 3309941) (lf 110511187370119) (lf 110511187370119)) (lf 1368227) (lf 35738222010417) (lf 1908841)) (node (node (lf 44532435656719) (lf 10603487262) (lf 44532435656719) (lf 44532435656719)) (lf 1417261) (lf 129206375243915) (lf 1085497268139327664)) (node (node (lf 12282224791) (lf 131953610063926) (lf 12282224791) (lf 12282224791)) (lf 63225610002451) (lf 8265082710607389065360) (lf 139104664527037)) (node (node (lf 103914386137229) (lf 16643981413) (lf 103914386137229) (lf 103914386137229)) (lf 106115288703129) (lf 6241869851) (lf 3424567))) (node (node (node (lf 11476770955) (lf 10939924496) (lf 11476770955) (lf 11476770955)) (lf 56628540153895) (lf 811075) (lf 136905372803273)) (node (node (lf 7674638256168252850316) (lf 138549069316126) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 15906349229) (lf 14027432077) (lf 136905641320661)) (node (node (lf 119307817394325) (lf 12885450816) (lf 119307817394325) (lf 119307817394325)) (lf 7852204085) (lf 7852499029) (lf 3326211)) (node (node (lf 1288046537603203086) (lf 138555109113976) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 3959840811) (lf 123709890928797) (lf 3293509)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (lf 53328528777233) (lf 95509714816837451367415836) (lf 123709890896033)) (node (node (lf 25839664226315) (lf 100065759117336) (lf 25839664226315) (lf 25839664226315)) (lf 7046832169) (lf 127007486173319) (lf 1062978719843958954)) (node (node (lf 15944596496403) (lf 16241279011) (lf 15944596496403) (lf 15944596496403)) (lf 35737416622121) (lf 113813011087502) (lf 136905641107641)) (node (node (lf 50031738724379) (lf 16912449603) (lf 50031738724379) (lf 50031738724379)) (lf 101717107957911) (lf 118761350283414) (lf 3522845))) (node (node (node (lf 10134560903) (lf 3244397) (lf 10134560903) (lf 10134560903)) (lf 123708011454621) (lf 1581243) (lf 958565)) (node (node (lf 113809185431687) (lf 100066027552796) (lf 113809185431687) (lf 113809185431687)) (lf 32438747488267) (lf 15638077641) (lf 1974385)) (node (node (lf 87421443301523) (lf 133052584837166) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833297) (lf 114912858284177) (lf 876603)) (node (node (lf 837756402512576650) (lf 16643981402) (lf 837756402512576650) (lf 837756402512576650)) (lf 66524279136281) (lf 14564270233) (lf 3244331))) (node (node (node (lf 756688309946753158) (lf 3424633) (lf 756688309946753158) (lf 756688309946753158)) (lf 434221) (lf 1441187618913386528) (lf 66527500755017)) (node (node (lf 88520417992845) (lf 102265185058846) (lf 88520417992845) (lf 88520417992845)) (lf 4094042157) (lf 1679437) (lf 134706483716307)) (node (node (lf 48929945346069) (lf 105565599039546) (lf 48929945346069) (lf 48929945346069)) (lf 133602810945683) (lf 8855446076609772716176) (lf 139104597409980)) (node (node (lf 8117288054694580748428) (lf 133056342933606) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 136902151184553) (lf 53332555817045) (lf 3244349))) (node (node (node (lf 13624270987) (lf 105562780467216) (lf 13624270987) (lf 13624270987)) (lf 56628540137479) (lf 1679561) (lf 1117024664621465768)) (node (node (lf 1812111379) (lf 12215148598) (lf 1812111379) (lf 1812111379)) (lf 26941189316623) (lf 8707854109071898132620) (lf 134706483601589)) (node (node (lf 119309428007049) (lf 12885729344) (lf 119309428007049) (lf 119309428007049)) (lf 12685058227) (lf 14832804051) (lf 3514795)) (node (lf 720663361889681550) (lf 12685107371) (lf 139103053717661) (lf 3342663)))) (node (node (node (node (lf 1335431) (lf 3228003) (lf 1335431) (lf 1335431)) (lf 53330676293657) (lf 103916399599773) (lf 123709823844512)) (node (node (lf 43433863553039) (lf 113259898847256) (lf 43433863553039) (lf 43433863553039)) (lf 12416524455) (lf 5436416071) (lf 110016824868412175078228012)) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (lf 62125695688721) (lf 53331750412361) (lf 136905573990584)) (node (node (lf 50029859659787) (lf 126457662455886) (lf 50029859659787) (lf 50029859659787)) (lf 100617327796375) (lf 66526963769429) (lf 3473695))) (node (node (node (lf 11208351879) (lf 3375473) (lf 11208351879) (lf 11208351879)) (lf 123708011454609) (lf 1532087) (lf 1612345848116068390)) (node (node (lf 113811198697611) (lf 10469720092) (lf 113811198697611) (lf 113811198697611)) (lf 129205167038635) (lf 15638012041) (lf 1657386792527724592)) (node (node (lf 100615985504407) (lf 105565330604086) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607889) (lf 132506252353741) (lf 8389566573)) (node (node (lf 85837127663781805736280084) (lf 131956428636256) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 66524816023593) (lf 136903762026649) (lf 3457327))) (node (node (node (lf 2885787659) (lf 3187075) (lf 2885787659) (lf 2885787659)) (lf 1482915) (lf 12953526449) (lf 108807751456828358694338600)) (node (node (lf 97316511015049) (lf 10603937822) (lf 97316511015049) (lf 97316511015049)) (lf 7315234829) (lf 5436448781) (lf 134156727894226)) (node (node (lf 84628054252200188107210772) (lf 123157785346106) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 6863008549520194945170) (lf 133604958691475) (lf 1139544861982818492)) (node (node (lf 8117414157133615890572) (lf 133056611369066) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 9150449853405433594024) (lf 68725718605853) (lf 3408193))) (node (node (node (lf 15944059559947) (lf 123154966773776) (lf 15944059559947) (lf 15944059559947)) (lf 127004935774343) (lf 1630279) (lf 1925227)) (node (node (lf 3422773267) (lf 12886237248) (lf 3422773267) (lf 3422773267)) (lf 1360113478899384334) (lf 1504246261309063238) (lf 1135043461982863540)) (node (node (lf 7969822186296669536392) (lf 133053792796736) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12416622741) (lf 16443449557) (lf 3293453)) (node (lf 35736342749213) (lf 1548349) (lf 1135030266232471708) (lf 3359055)))) (node (node (node (node (lf 89070240874630) (lf 3424615) (lf 89070240874630) (lf 89070240874630)) (lf 88521357598865) (lf 139101174472885) (lf 106994141370980030466244642)) (node (node (lf 25840603750407) (lf 126454038577176) (lf 25840603750407) (lf 25840603750407)) (lf 11879653513) (lf 7047094345) (lf 139104127639757)) (node (node (lf 954862087519248530) (lf 11677491246) (lf 954862087519248530) (lf 954862087519248530)) (lf 62126769446929) (lf 62128917192781) (lf 1024115)) (node (node (lf 87421711769739) (lf 136353267253326) (lf 87421711769739) (lf 87421711769739)) (lf 35737953558581) (lf 66526963769369) (lf 3195173))) (node (node (node (lf 13356032135) (lf 3506545) (lf 13356032135) (lf 13356032135)) (lf 319523) (lf 1499295) (lf 127558852821158)) (node (node (lf 6420178585566483398790) (lf 131951865233436) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 129205167022219) (lf 58829979639883) (lf 132506990739664)) (node (node (lf 12282175639) (lf 123157516910646) (lf 12282175639) (lf 12282175639)) (lf 8855301943827497320592) (lf 123709085524113) (lf 8389369917)) (node (node (lf 103914386186389) (lf 15435874405) (lf 103914386186389) (lf 103914386186389)) (lf 136902151184567) (lf 136903761928345) (lf 3162419))) (node (node (node (lf 2885902347) (lf 3383707) (lf 2885902347) (lf 2885902347)) (lf 98967590600866) (lf 106115288670369) (lf 132506789404841)) (node (node (lf 114910844690577) (lf 128653464518686) (lf 114910844690577) (lf 114910844690577)) (lf 15906218155) (lf 15906480331) (lf 2007157)) (node (node (lf 101715094462613) (lf 131953878499386) (lf 101715094462613) (lf 101715094462613)) (lf 4094074931) (lf 5704933397) (lf 3227907)) (node (node (lf 10551681742394114621454) (lf 136355548954736) (lf 10551681742394114621454) (lf 10551681742394114621454)) (lf 1531963) (lf 53332555702301) (lf 3522881))) (node (node (node (lf 95118293049483) (lf 133050571571216) (lf 95118293049483) (lf 95118293049483)) (lf 6715398561535624495238) (lf 12027736542807803314182) (lf 7181262891)) (node (node (lf 14161191059) (lf 737315) (lf 14161191059) (lf 14161191059)) (lf 11879702695) (lf 114912858300615) (lf 66527500640313)) (node (node (lf 17044376608787) (lf 737347) (lf 17044376608787) (lf 17044376608787)) (lf 1499191) (lf 16443416725) (lf 3293461)) (node (lf 53328528793625) (lf 68723839311931) (lf 53332555800657) (lf 3539279))))) (node (node (node (node (node (lf 155655) (lf 3375457) (lf 155655) (lf 155655)) (lf 35736342732825) (lf 68723839311917) (lf 1585320401323032608)) (node (node (lf 918828891648401546) (lf 10200834072) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288670247) (lf 13490512007) (lf 129758144512202)) (node (node (lf 14161240211) (lf 15704809578) (lf 14161240211) (lf 14161240211)) (lf 1450033) (lf 936862535504150670) (lf 13872496542763149099064)) (node (node (lf 50029725442067) (lf 16107044931) (lf 50029725442067) (lf 50029725442067)) (lf 1396146124410372118) (lf 14161600663) (lf 3522841))) (node (node (node (lf 2617434119) (lf 3228009) (lf 2617434119) (lf 2617434119)) (lf 123705863938201) (lf 139100905906333) (lf 827491)) (node (node (lf 113809185431691) (lf 138548666662936) (lf 113809185431691) (lf 113809185431691)) (lf 8560118009301034123400) (lf 15638012103) (lf 132507057627309)) (node (node (lf 30238650327059) (lf 126455514972206) (lf 30238650327059) (lf 30238650327059)) (lf 132503030849681) (lf 114912858316945) (lf 942171)) (node (node (lf 837756402579759250) (lf 15704342618) (lf 837756402579759250) (lf 837756402579759250)) (lf 66524816023607) (lf 16711950553) (lf 3211559))) (node (node (node (lf 92919001391241) (lf 3342709) (lf 92919001391241) (lf 92919001391241)) (lf 1400995) (lf 35737953509409) (lf 66528037642343)) (node (node (lf 82208726765350394861289480) (lf 10940039198) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 3288703019) (lf 129206509461643) (lf 1990771)) (node (node (lf 12282159239) (lf 133053121708086) (lf 12282159239) (lf 12282159239)) (lf 92487031319405306755432466) (lf 8855378520966094717072) (lf 139104664395965)) (node (node (lf 121506572181645) (lf 16912449637) (lf 121506572181645) (lf 121506572181645)) (lf 136902151184565) (lf 6107521051) (lf 3473719))) (node (node (node (lf 13624254603) (lf 95667175669776) (lf 13624254603) (lf 13624254603)) (lf 30239724199943) (lf 696393) (lf 136905372803241)) (node (node (lf 7674638256168252850312) (lf 11677319203) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 15906218125) (lf 15906611405) (lf 136905641320629)) (node (node (lf 101715094446217) (lf 113262583201856) (lf 101715094446217) (lf 101715094446217)) (lf 7852236853) (lf 6241820693) (lf 3350935)) (node (lf 88521357582479) (lf 3959840795) (lf 139103322218701) (lf 3342661)))) (node (node (node (node (lf 9518817198302440800262) (lf 3514795) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 53330676293661) (lf 106115557187741) (lf 123709622460577)) (node (node (lf 25839664226311) (lf 102264782405656) (lf 25839664226311) (lf 25839664226311)) (lf 3825541129) (lf 15503777927) (lf 129207784521898)) (node (node (lf 29139004497941) (lf 16241680498) (lf 29139004497941) (lf 29139004497941)) (lf 62125695688745) (lf 1712209) (lf 136904835801273)) (node (node (lf 32437673615379) (lf 13825163342) (lf 32437673615379) (lf 32437673615379)) (lf 12416639143) (lf 14497136790) (lf 3359007))) (node (node (node (lf 11208302727) (lf 3309933) (lf 11208302727) (lf 11208302727)) (lf 106113677861009) (lf 1581239) (lf 1892455)) (node (node (lf 113810124972175) (lf 102265050841116) (lf 113810124972175) (lf 113810124972175)) (lf 90068884532266470469812234) (lf 14027399305) (lf 62129454063665)) (node (node (lf 100615582834835) (lf 136351119769646) (lf 100615582834835) (lf 100615582834835)) (lf 106114751733905) (lf 132506252353743) (lf 745531)) (node (node (lf 1286173) (lf 16912449626) (lf 1286173) (lf 1286173)) (lf 35737953542169) (lf 16711884953) (lf 3309867))) (node (node (node (lf 900812294115631238) (lf 3449251) (lf 900812294115631238) (lf 900812294115631238)) (lf 10773348927599370633250) (lf 1441187618644951072) (lf 66528037642313)) (node (node (lf 97316511015053) (lf 105563719991326) (lf 97316511015053) (lf 97316511015053)) (lf 3288702989) (lf 6241755211) (lf 134706483716275)) (node (node (lf 48930482233367) (lf 12482797626) (lf 48930482233367) (lf 48930482233367)) (lf 133603213631667) (lf 1728595) (lf 139104597278908)) (node (node (lf 8117414157133615939732) (lf 136354877866086) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 136902151184537) (lf 53332555817037) (lf 3277117))) (node (node (node (lf 11476885643) (lf 9664225296) (lf 11476885643) (lf 11476885643)) (lf 88859811084653856798556166) (lf 1745097) (lf 1080992019110232232)) (node (node (lf 3422724115) (lf 12482723875) (lf 3422724115) (lf 3422724115)) (lf 25841409253391) (lf 1695823) (lf 139104933028053)) (node (node (lf 6789122479188201341064) (lf 126456722931776) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170901) (lf 16443416787) (lf 3547567)) (node (lf 1318945) (lf 103916399648939) (lf 139103053652125) (lf 3162443)))) (node (node (node (node (lf 1204363) (lf 3309923) (lf 1204363) (lf 1204363)) (lf 53330676293649) (lf 139100906021037) (lf 123709823778976)) (node (node (lf 25840603750411) (lf 10201284632) (lf 25840603750411) (lf 25840603750411)) (lf 11342766217) (lf 5973286983) (lf 139104396091627)) (node (node (lf 99516339658901) (lf 100067235512366) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446957) (lf 62128917192783) (lf 1121530463204868280)) (node (node (lf 50031738740763) (lf 128656685744206) (lf 50031738740763) (lf 50031738740763)) (lf 12282290327) (lf 53332287332377) (lf 3490079))) (node (node (node (lf 13355835527) (lf 3441009) (lf 13355835527) (lf 13355835527)) (lf 7084274890716363292816) (lf 1532079) (lf 1612345298024710182)) (node (node (lf 113810124955783) (lf 123155772080156) (lf 113810124955783) (lf 113810124955783)) (lf 129204227498123) (lf 8560262142083443769480) (lf 1657386792259289136)) (node (node (lf 10671562903) (lf 12214362166) (lf 10671562903) (lf 10671562903)) (lf 7084346957107568115856) (lf 123709085556881) (lf 8389566557)) (node (node (lf 85837127663781805736280076) (lf 133055940280416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 66524816023577) (lf 136904298930377) (lf 3506479))) (node (node (node (lf 1812062219) (lf 3219847) (lf 1812062219) (lf 1812062219)) (lf 1417385) (lf 12953460897) (lf 108807751488355205353373736)) (node (node (lf 97317584773263) (lf 123155906297886) (lf 97317584773263) (lf 97317584773263)) (lf 11879686315) (lf 7315628109) (lf 134156727894194)) (node (node (lf 84628054252200188107210760) (lf 12483076154) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 8929043885775664726162) (lf 16309182611) (lf 3162371)) (node (node (lf 1302559) (lf 136355146301546) (lf 1302559) (lf 1302559)) (lf 9150449853405433594008) (lf 68725987057749) (lf 3440961))) (node (node (node (lf 42333143965709) (lf 126453501706256) (lf 42333143965709) (lf 42333143965709)) (lf 127005875364007) (lf 56630151028807) (lf 7315742819)) (node (node (lf 10134659219) (lf 548899) (lf 10134659219) (lf 10134659219)) (lf 1360112928808026126) (lf 1504246261309063182) (lf 1117027414004367540)) (node (node (lf 7969822190145161576584) (lf 136352327729216) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 16443187381) (lf 14564368533) (lf 3457297)) (node (lf 53328528793629) (lf 35738222026805) (lf 1135030266232406172) (lf 3440975)))) (node (node (node (node (lf 1105927) (lf 3457383) (lf 1105927) (lf 1105927)) (lf 123705863954585) (lf 106115557073053) (lf 133606435250403)) (node (node (lf 43432789794823) (lf 128653061865496) (lf 43432789794823) (lf 43432789794823)) (lf 15637815465) (lf 5436416009) (lf 139104127639725)) (node (node (lf 1237015) (lf 113261375242286) (lf 1237015) (lf 1237015)) (lf 91882494582086001678942224) (lf 62128917192777) (lf 1024107)) (node (node (lf 102815008792731) (lf 138552290541646) (lf 102815008792731) (lf 102815008792731)) (lf 31339772813337) (lf 15101272277) (lf 3227941))) (node (node (node (lf 9740205152083120300038) (lf 3539313) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 352291) (lf 1433759) (lf 1044962122311188646)) (node (node (lf 7600842271574581174410) (lf 133051376877596) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 6862972516324592599178) (lf 50033081278475) (lf 132506990739632)) (node (node (lf 10671546515) (lf 12214640694) (lf 10671546515) (lf 10671546515)) (lf 8855301943827497287824) (lf 132505178546321) (lf 68727329366077)) (node (node (lf 121506572230805) (lf 15704342629) (lf 121506572230805) (lf 121506572230805)) (lf 101717107875993) (lf 9150593986187708924056) (lf 3277107))) (node (node (node (lf 5033517067) (lf 83572547584016) (lf 5033517067) (lf 5033517067)) (lf 1368103) (lf 869298094524989600) (lf 136904835915977)) (node (node (lf 6493974569610265067656) (lf 131951999451166) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12685025453) (lf 13758980237) (lf 66528306159701)) (node (node (lf 119307280507029) (lf 133053390143546) (lf 119307280507029) (lf 119307280507029)) (lf 7852171315) (lf 6241853525) (lf 3260675)) (node (node (lf 1288047087694594070) (lf 138554572243056) (lf 1288047087694594070) (lf 1288047087694594070)) (lf 4094124083) (lf 68725987057693) (lf 3547567))) (node (node (node (lf 112710479093899) (lf 136349106503696) (lf 112710479093899) (lf 112710479093899)) (lf 8486322024707362447522) (lf 13893181639) (lf 130307900334283)) (node (node (lf 10403111059) (lf 1335386) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 114912858300559) (lf 1693419988130267224)) (node (node (lf 17044376608779) (lf 15033172035) (lf 17044376608779) (lf 17044376608779)) (lf 31339772698647) (lf 9003002018649834406036) (lf 3211543)) (node (lf 35736342749201) (lf 68723570860061) (lf 53332555800609) (lf 3391835))))) (node (node (node (node (node (lf 155659) (lf 3440993) (lf 155659) (lf 155659)) (lf 53328528777241) (lf 68723839311901) (lf 1585320401054597152)) (node (node (lf 918828892453707914) (lf 10939990040) (lf 918828892453707914) (lf 918828892453707914)) (lf 3825541159) (lf 15503843527) (lf 129758144512170)) (node (node (lf 14161436819) (lf 16107044899) (lf 14161436819) (lf 14161436819)) (lf 35737416622125) (lf 114363102478478) (lf 136905641238745)) (node (node (lf 32437539397643) (lf 16241279043) (lf 32437539397643) (lf 32437539397643)) (lf 12416639155) (lf 14497235142) (lf 3244315))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (lf 106113677893777) (lf 7084401006900703232156) (lf 860261)) (node (node (lf 87420906365063) (lf 86871887822876) (lf 87420906365063) (lf 87420906365063)) (lf 1400875) (lf 13490512009) (lf 1080994218401956012)) (node (node (lf 30238650327047) (lf 128654538260526) (lf 30238650327047) (lf 30238650327047)) (lf 106114751766673) (lf 123709085573321) (lf 942139)) (node (node (lf 837756402579759242) (lf 16107044954) (lf 837756402579759242) (lf 837756402579759242)) (lf 31339772715033) (lf 15101272217) (lf 3162411))) (node (node (node (lf 110511187435657) (lf 3252619) (lf 110511187435657) (lf 110511187435657)) (lf 1466531) (lf 1441187618913452080) (lf 62129454243913)) (node (node (lf 82209907429036952849072140) (lf 95668115193886) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 4094009387) (lf 113263389532298) (lf 7852679219)) (node (node (lf 6715326495144419672198) (lf 136351656640566) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 133602945179827) (lf 8855446076609906966672) (lf 139104127525053)) (node (node (lf 121508719730837) (lf 128658296356966) (lf 121508719730837) (lf 121508719730837)) (lf 136901614280857) (lf 12765561280206010400794) (lf 3506487))) (node (node (node (lf 10403045515) (lf 100065222246416) (lf 10403045515) (lf 10403045515)) (lf 56628540203047) (lf 696397) (lf 132506789159081)) (node (node (lf 7674638256168252833928) (lf 11678277678) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 8707709976289488486540) (lf 14832738445) (lf 139104664576213)) (node (node (lf 119309428007061) (lf 12885639232) (lf 119309428007061) (lf 119309428007061)) (lf 7852171285) (lf 7852433429) (lf 3449251)) (node (lf 10805829783) (lf 3959775259) (lf 123709890863261) (lf 3162439)))) (node (node (node (node (lf 1138823) (lf 3539297) (lf 1138823) (lf 1138823)) (lf 35736342700049) (lf 139101174472891) (lf 123709823844560)) (node (node (lf 25840603766799) (lf 105563317338136) (lf 25840603766799) (lf 25840603766799)) (lf 7046897705) (lf 1035941177416278150) (lf 1941613)) (node (node (lf 10182981059645284720658) (lf 16643981347) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 35737416622097) (lf 53331750412365) (lf 136905574121688)) (node (node (lf 50029859659795) (lf 123159127523406) (lf 50029859659795) (lf 50029859659795)) (lf 12282388647) (lf 14094483606) (lf 3408159))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (lf 123705863905425) (lf 1581231) (lf 1612345848116297798)) (node (node (lf 113811198713999) (lf 105563585773596) (lf 113811198713999) (lf 113811198713999)) (lf 129204361732267) (lf 15638143177) (lf 1657386792527921232)) (node (node (lf 10268893331) (lf 138550143057966) (lf 10268893331) (lf 10268893331)) (lf 132504104607913) (lf 123709085573265) (lf 13946297028757492023354)) (node (node (lf 51131384569877) (lf 126458870415456) (lf 51131384569877) (lf 51131384569877)) (lf 66524816023605) (lf 136904298930389) (lf 3359023))) (node (node (node (lf 900812294652502150) (lf 3506553) (lf 900812294652502150) (lf 900812294652502150)) (lf 1384611) (lf 12953559217) (lf 66528037642281)) (node (node (lf 114908697059469) (lf 10603749406) (lf 114908697059469) (lf 114908697059469)) (lf 7315267629) (lf 6241787981) (lf 134706483585203)) (node (node (lf 48932092846103) (lf 113262180548666) (lf 48932092846103) (lf 48932092846103)) (lf 133602945163411) (lf 16309199059) (lf 139104060407996)) (node (node (lf 8117414157133615939724) (lf 138553901154406) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 136901614182553) (lf 68725987057755) (lf 3350935))) (node (node (node (lf 13624369291) (lf 113259361976336) (lf 13624369291) (lf 13624369291)) (lf 127005338443943) (lf 1745101) (lf 1117020816129196200)) (node (node (lf 1812127763) (lf 12483584058) (lf 1812127763) (lf 1812127763)) (lf 1360113478899417126) (lf 44535523139655) (lf 139104933028021)) (node (node (lf 7969714099905612644488) (lf 128655746220096) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16443154611) (lf 14295916693) (lf 3178761)) (node (lf 18144022470681) (lf 12550824107) (lf 1135030266232471756) (lf 3244363)))) (node (node (node (node (lf 1335435) (lf 3342691) (lf 1335435) (lf 1335435)) (lf 88521357631633) (lf 139100906021021) (lf 123709555343520)) (node (node (lf 43432789794827) (lf 123155503644696) (lf 43432789794827) (lf 43432789794827)) (lf 15637749927) (lf 7047028807) (lf 132507057873101)) (node (node (lf 117108525703317) (lf 102266258800686) (lf 117108525703317) (lf 117108525703317)) (lf 35737416572945) (lf 53331750412305) (lf 136904768684216)) (node (node (lf 85232590957988797898440714) (lf 131955220676686) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 828762948696850582) (lf 66526963769417) (lf 3522847))) (node (node (node (lf 11208417415) (lf 3457393) (lf 11208417415) (lf 11208417415)) (lf 8265006124671624773784) (lf 1532063) (lf 128108608643271)) (node (node (lf 113811198697607) (lf 126454307012636) (lf 113811198697607) (lf 113811198697607)) (lf 129205167055019) (lf 1663051) (lf 132507057856721)) (node (node (lf 100615582834823) (lf 113261912113206) (lf 100615582834823) (lf 100615582834823)) (lf 8855301943827497320616) (lf 132505178579089) (lf 8389566525)) (node (node (lf 121506840682651) (lf 136354475212896) (lf 121506840682651) (lf 121506840682651)) (lf 101717107974297) (lf 123709622395033) (lf 3522863))) (node (node (node (lf 2885804043) (lf 3342715) (lf 2885804043) (lf 2885804043)) (lf 1482921) (lf 106115557171361) (lf 136905372803303)) (node (node (lf 97316510998665) (lf 10604027934) (lf 97316510998665) (lf 97316510998665)) (lf 12684992683) (lf 14027432139) (lf 134156727763122)) (node (node (lf 88520954929301) (lf 126456320278586) (lf 88520954929301) (lf 88520954929301)) (lf 1482805) (lf 133055135768722) (lf 3187075)) (node (node (lf 18144022421519) (lf 138554169589866) (lf 18144022421519) (lf 18144022421519)) (lf 9150449853405433495704) (lf 53332555767837) (lf 3473729))) (node (node (node (lf 9887797121271134789642) (lf 128652524994576) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 127005338427527) (lf 56630151012359) (lf 7315742795)) (node (node (lf 10403094675) (lf 13825064995) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 1504246261309030414) (lf 1135043461982617780)) (node (node (lf 7969822190145161560200) (lf 138551351017536) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 16443220149) (lf 16443482325) (lf 3490065)) (node (lf 18144022437905) (lf 35738222026797) (lf 1135028616360984732) (lf 3457359)))) (node (node (node (node (lf 1006706695) (lf 3506535) (lf 1006706695) (lf 1006706695)) (lf 123705863954577) (lf 139101174472877) (lf 128658297348258)) (node (node (lf 43433863536647) (lf 131951596797976) (lf 43433863536647) (lf 43433863536647)) (lf 12416524425) (lf 7047159881) (lf 130307900154029)) (node (node (lf 17044108140563) (lf 11677679662) (lf 17044108140563) (lf 17044108140563)) (lf 132503030849709) (lf 62128917192721) (lf 1024091)) (node (node (lf 102814874558611) (lf 15033172058) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136309) (lf 16711885013) (lf 3260709))) (node (node (node (lf 9740205152083657170950) (lf 3178869) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 417827) (lf 864793395251757214) (lf 127558852591782)) (node (node (lf 7600842271574581174406) (lf 136349911810076) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 8633859947400709554314) (lf 99740291233316286277107722) (lf 132506990543024)) (node (node (lf 12282159251) (lf 126456051843126) (lf 12282159251) (lf 12282159251)) (lf 1466419) (lf 132506252353681) (lf 68727329235005)) (node (node (lf 103914386186381) (lf 16107044965) (lf 103914386186381) (lf 103914386186381)) (lf 136901614297257) (lf 6241869899) (lf 3309875))) (node (node (node (lf 9597722763) (lf 85771570872336) (lf 9597722763) (lf 9597722763)) (lf 30239724216359) (lf 581699) (lf 136904835915945)) (node (node (lf 7674566190327676371080) (lf 133051511095326) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 11879686285) (lf 14832771277) (lf 112434676543674628493180980)) (node (node (lf 101715631349911) (lf 136351925076026) (lf 101715631349911) (lf 101715631349911)) (lf 4094107701) (lf 7852466261) (lf 3285391)) (node (node (lf 1288047087694594062) (lf 136355683172466) (lf 1288047087694594062) (lf 1288047087694594062)) (lf 4094124075) (lf 105181121517887267174711324) (lf 3178821))) (node (node (node (lf 95118293082253) (lf 138548129792016) (lf 95118293082253) (lf 95118293082253)) (lf 8486285992611741450374) (lf 127007486189767) (lf 130307900334251)) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (lf 11745452175) (lf 114912858267791) (lf 1693419988130267192)) (node (node (lf 32437673631771) (lf 827459) (lf 32437673631771) (lf 32437673631771)) (lf 1396146674501828646) (lf 14564352199) (lf 3375385)) (node (lf 53328528793617) (lf 35738221977629) (lf 53332287299617) (lf 3539291))))) (node (node (node (node (node (lf 548875) (lf 3473761) (lf 548875) (lf 548875)) (lf 35736342732817) (lf 95509714830349899919687724) (lf 123709890961569)) (node (node (lf 1171471) (lf 95667712540696) (lf 1171471) (lf 1171471)) (lf 3825606697) (lf 13893165191) (lf 129758144315562)) (node (node (lf 7748434236364146507923) (lf 16107462768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 62125695688749) (lf 114363102445710) (lf 136905641238713)) (node (node (lf 50029725442059) (lf 16643981379) (lf 50029725442059) (lf 50029725442059)) (lf 101717107957927) (lf 14497235094) (lf 3391773))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (lf 123705863938193) (lf 9298023808193998979228) (lf 893029)) (node (node (lf 96216999387271) (lf 95667980976156) (lf 96216999387271) (lf 96216999387271)) (lf 32438747504683) (lf 14564335817) (lf 1135039063399170220)) (node (node (lf 10256632912558071889926) (lf 131953073193006) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 132504104607917) (lf 132505178595529) (lf 876635)) (node (node (lf 837755303000948874) (lf 16241279066) (lf 837755303000948874) (lf 837755303000948874)) (lf 66524279136297) (lf 16711885001) (lf 3195179))) (node (node (node (lf 110512261177481) (lf 3375481) (lf 110512261177481) (lf 110512261177481)) (lf 1859747) (lf 1441187618913452064) (lf 62129454243881)) (node (node (lf 82209907429036952849072136) (lf 100066161770526) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 7315234859) (lf 128656552321162) (lf 7718330419)) (node (node (lf 1253401) (lf 138550679928886) (lf 1253401) (lf 1253401)) (lf 133603213615283) (lf 8855446076609906933904) (lf 139104597410012)) (node (node (lf 6936696433977169445004) (lf 131956831289446) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 106115288604825) (lf 1810525) (lf 3522871))) (node (node (node (lf 11476787339) (lf 102264245534736) (lf 11476787339) (lf 11476787339)) (lf 56628003266567) (lf 11953940565911115726914) (lf 136904835670185)) (node (node (lf 1204243) (lf 12214255651) (lf 1204243) (lf 1204243)) (lf 1433647) (lf 15906480269) (lf 139104664576181)) (node (node (lf 101715631349897) (lf 123158187999296) (lf 101715631349897) (lf 101715631349897)) (lf 12416622771) (lf 14564368595) (lf 3482023)) (node (lf 10671546511) (lf 12685107379) (lf 139103322218653) (lf 3211591)))) (node (node (node (node (lf 1204359) (lf 3162467) (lf 1204359) (lf 1204359)) (lf 53328528744465) (lf 139100906021045) (lf 1013430876934635680)) (node (node (lf 43432789811215) (lf 10201096216) (lf 43432789811215) (lf 43432789811215)) (lf 11879653543) (lf 1646665) (lf 68727060930667)) (node (node (lf 10182981059645553156114) (lf 16912449571) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446959) (lf 62127843434573) (lf 136905574121656)) (node (node (lf 32437673615371) (lf 13825253454) (lf 32437673615371) (lf 32437673615371)) (lf 12282388631) (lf 1777753) (lf 3440927))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (lf 123708011454617) (lf 1581215) (lf 1612345848116297766)) (node (node (lf 113810124955787) (lf 113260167282716) (lf 113810124955787) (lf 113810124955787)) (lf 102815948431499) (lf 14564270217) (lf 1657386792527921200)) (node (node (lf 87421443301511) (lf 102266795671606) (lf 87421443301511) (lf 87421443301511)) (lf 132503030800529) (lf 132505178595473) (lf 2072701)) (node (node (lf 85837127537679366701088780) (lf 128657893703776) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (lf 35737953443865) (lf 123709622493337) (lf 3440943))) (node (node (node (lf 1138699) (lf 3539321) (lf 1138699) (lf 1138699)) (lf 1417379) (lf 12953559201) (lf 108807456308923179341512744)) (node (node (lf 88520417992841) (lf 113260301500446) (lf 88520417992841) (lf 88520417992841)) (lf 7315365933) (lf 7315529805) (lf 133605898215603)) (node (node (lf 84626873552489231146975240) (lf 12482986042) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 133603213598867) (lf 14295916691) (lf 1139544861982818492)) (node (node (lf 8117414155484147122316) (lf 131957099724906) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 7084382990303170461848) (lf 53332555816989) (lf 3375425))) (node (node (node (lf 13624500363) (lf 9664413712) (lf 13624500363) (lf 13624500363)) (lf 127005875314855) (lf 14228750536) (lf 1117024664621220008)) (node (node (lf 3422740499) (lf 12885426211) (lf 3422740499) (lf 3422740499)) (lf 1360113478899417102) (lf 44535523106831) (lf 139104664330421)) (node (node (lf 7969822190145161576596) (lf 131954281152576) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12685090997) (lf 14832836821) (lf 3293449)) (node (lf 18144022470673) (lf 846779546229620890) (lf 1008927826794610844) (lf 3342667)))) (node (node (node (node (lf 1335443) (lf 3359079) (lf 1335443) (lf 1335443)) (lf 123705863954589) (lf 106115557138589) (lf 1859683)) (node (node (lf 43433863536651) (lf 10201374744) (lf 43433863536651) (lf 43433863536651)) (lf 12416589993) (lf 5973352521) (lf 132507057873069)) (node (node (lf 954862087250813074) (lf 105564793733166) (lf 954862087250813074) (lf 954862087250813074)) (lf 62126769446953) (lf 62127843434513) (lf 1121530463204868280)) (node (node (lf 87421711769747) (lf 133054732320846) (lf 87421711769747) (lf 87421711769747)) (lf 1515577) (lf 53332287234073) (lf 3178789))) (node (node (node (lf 13355901063) (lf 3482023) (lf 13355901063) (lf 13355901063)) (lf 8265006124671624773776) (lf 1499311) (lf 127558852821190)) (node (node (lf 113811198828687) (lf 128653330300956) (lf 113811198828687) (lf 113811198828687)) (lf 129204361715851) (lf 50033081294923) (lf 132507057856689)) (node (node (lf 10268893319) (lf 12214550582) (lf 10268893319) (lf 10268893319)) (lf 8855234388183685070992) (lf 132506252353737) (lf 8389500989)) (node (node (lf 86322065875085) (lf 138553498501216) (lf 86322065875085) (lf 86322065875085)) (lf 136901614297269) (lf 136904298930329) (lf 3244337))) (node (node (node (lf 5033287691) (lf 3416479) (lf 5033287691) (lf 5033287691)) (lf 1482925) (lf 106115557105825) (lf 132506789404873)) (node (node (lf 114910844559497) (lf 126454441230366) (lf 114910844559497) (lf 114910844559497)) (lf 11611234445) (lf 14832738507) (lf 133605831098546)) (node (node (lf 84122774184073) (lf 128655343566906) (lf 84122774184073) (lf 84122774184073)) (lf 3825639475) (lf 1744981) (lf 3195139)) (node (node (lf 17044242358287) (lf 133057014022256) (lf 17044242358287) (lf 17044242358287)) (lf 9150449853405299277976) (lf 68725987057741) (lf 3506497))) (node (node (node (lf 86321394720907) (lf 131951059927056) (lf 86321394720907) (lf 86321394720907)) (lf 127005875298439) (lf 12027628456416746422278) (lf 7315742763)) (node (node (lf 12013707411) (lf 13825761358) (lf 12013707411) (lf 12013707411)) (lf 97318524510351) (lf 1504245711217672206) (lf 2039929)) (node (node (lf 1269787) (lf 13825065027) (lf 1269787) (lf 1269787)) (lf 16443154581) (lf 14832803989) (lf 3522833)) (node (lf 35736342749209) (lf 35738222026781) (lf 1843297) (lf 3490127)))) (node (node (node (node (lf 2617368583) (lf 3539303) (lf 2617368583) (lf 2617368583)) (lf 88521223381137) (lf 139101174472861) (lf 133056343859362)) (node (node (lf 43433863667727) (lf 133051108442136) (lf 43433863667727) (lf 43433863667727)) (lf 15637881001) (lf 14027399367) (lf 139104396091597)) (node (node (lf 17044108140551) (lf 123156980039726) (lf 17044108140551) (lf 17044108140551)) (lf 106114751783081) (lf 123709085573325) (lf 1024059)) (node (node (lf 102814874558603) (lf 827482) (lf 102814874558603) (lf 102814874558603)) (lf 35737953558569) (lf 14564368537) (lf 3309861))) (node (node (node (lf 84122371432583) (lf 3277173) (lf 84122371432583) (lf 84122371432583)) (lf 811043) (lf 1581121) (lf 127008761233574)) (node (node (lf 7600842271574514024582) (lf 138548935098396) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 8633913990596238000266) (lf 129206509478091) (lf 132506722107568)) (node (node (lf 10671546503) (lf 128655075131446) (lf 10671546503) (lf 10671546503)) (lf 32439284424723) (lf 8855446076609906966728) (lf 139104664527069)) (node (node (lf 121506572230797) (lf 16241279077) (lf 121506572230797) (lf 121506572230797)) (lf 136901614297241) (lf 51133398212635) (lf 3359031))) (node (node (node (lf 10403029131) (lf 86871082516496) (lf 10403029131) (lf 10403029131)) (lf 56628003282983) (lf 614467) (lf 128108608430249)) (node (node (lf 7674638247921714299016) (lf 136350046027806) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 15906250925) (lf 15906513101) (lf 139104933028083)) (node (node (lf 101715094462601) (lf 138550948364346) (lf 101715094462601) (lf 101715094462601)) (lf 3825639445) (lf 5973385237) (lf 3293443)) (node (node (lf 1288047087694561294) (lf 138554706460786) (lf 1288047087694561294) (lf 1288047087694561294)) (lf 4094124059) (lf 139103322218709) (lf 3227973))) (node (node (node (lf 112710479126669) (lf 85772107743256) (lf 112710479126669) (lf 112710479126669)) (lf 8486322024707295297670) (lf 113812943986823) (lf 130307900137643)) (node (node (lf 14161207443) (lf 15436374118) (lf 14161207443) (lf 14161207443)) (lf 11745419407) (lf 113813078204559) (lf 1693419988130136120)) (node (node (lf 50029859676187) (lf 15435874371) (lf 50029859676187) (lf 50029859676187)) (lf 1396146674501828630) (lf 14564352151) (lf 3424537)) (node (lf 53330676293663) (lf 68723839311925) (lf 1585320401323098192) (lf 3244381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x278e4388311123d 0x245a4f2c6270d21 0x21a24f3c3110632 0x27a64f38863061e) (w 0x11ba4f5c51309e1 0x127c28249ed894e 0x27a435949ef8a12 0x27ce04682ee93e3)) (q (w 0x1e2a4fac859102d 0x27e63e789f790b2 0x212c3d749fb83b6 0x26d24ffc81913fb) (w 0x2262500c9ad0c86 0x28163218a038b32 0x1122503c8590f9d 0x166444e4a0993f2))) (q (q (w 0x76a505c9d91362 0x19c05c4a0d8326 0x28462918504941f 0x1dac3ec4a13815a) (w 0x26b250ac44b0fb3 0x1f5a501c9cb1406 0x285e3c9844b0ed2 0x1f4c50cc84b1091)) (q (w 0x112c50ec6fd1437 0x21244258832943f 0x288e25385ba9443 0x11ba512c61b0c6d) (w 0x21643d64a278b52 0x212442588049453 0x1bfc516c6051457 0x28c60ff8604945f)))) (q (q (q (w 0x200a519c6430df5 0x28de0ef8a3593ee 0x200a51cc859108d 0x27d44234a3b90b2) (w 0x190c519862d147b 0x1f84400879e947f 0x290e2338a418496 0x1eb2522c7671035)) (q (w 0x28e43df47ad940e 0x28e614a866e940f 0x27b2523c02f0a0d 0x292e2838a4989aa) (w 0x11ba526c8591061 0x1b5a527c5230a52 0x1dac3ca4a518202 0x294e42288288f2b))) (q (q (w 0x1f7a52ac6910f36 0x294e233869114a6 0xbb23bac80b0ee9 0x1b243414a5784ca) (w 0x296e514883094b3 0x22e252ec30f0895 0x1e4252fc9a50b9e 0x162a530c7b1106e)) (q (w 0x1ca44a74a63826e 0x64c0ee4a658e4e 0x292e525850894cf 0x21c24f8c64313e1) (w 0x1aca534c1ff03f6 0x20c422586050df2 0x62535c7cf1006 0x2682536c245069e))))) (q (q (q (q (w 0x14b42834a6f890a 0x1ee642887b894e3 0x1bd2539c3a306f9 0x19343574a7586e6) (w 0x129c2c5430b8616 0x293440b464d893e 0x11ba53cc6ad14ef 0x127c2468a7b8a42)) (q (w 0x29fe53081dc94fb 0x2a060fc812103bd 0x1d22541c36706a1 0xbc2542c2d505b2) (w 0x1a4c35c4a878f5e 0x2a2e34986869513 0x1c52546c5671491 0x1b7c36a4a8f8b56))) (q (q (w 0x11244fc81de9523 0x25d4205895e9527 0x2a5e1e08258952b 0x252254cc5b50c29) (w 0x2a5654a841f082a 0x1c3254dc52b0c29 0x10b44624a9d8cc2 0x168430a4a9f885e)) (q (w 0x2a8e40588089543 0x2a9e3018aa58fae 0x20dc3fa4aa98892 0x2aae29b86148feb) (w 0x1ecc3fbc80b0fed 0x1d963b287c0955b 0x28d43014aaf8702 0x257a0ecc1d91563)))) (q (q (q (w 0x62559c94f0e3a 0x6740cf88fb91f6 0x244400c4ab5929e 0x23c64788018956f) (w 0x6247ec8fd0031 0x149423748ed91da 0x184430a85e30bbe 0x2aee24285009573)) (q (w 0x184a55ec5a50c21 0x16bc23785e30a3e 0x11ba55fcab90b6a 0x2a5a560c5e30bbe) (w 0x167c5134a97878e 0x2b0e5528448944f 0x1ec2562cabf1315 0x1f5417887b18ece))) (q (q (w 0x69400981a2958f 0x69628f846e8347 0xe02564c8590f7d 0x286c37f4a07940e) (w 0x2b3656487ce9597 0x1da43e24acf8702 0x2b4e3c9838115a3 0x1e3a3c5ca4d0f15)) (q (w 0x137c3a34ad58eca 0x20ea56bc46f0de6 0xe0a56cc6b30ed6 0x62568c79315a2) (w 0x1dac3da48e991d2 0x2b6e3b487928ed7 0x2b764658aa911a5 0x24e44b383a31369)))))) (q (q (q (q (q (w 0x1da4404860295bf 0xbc43b487b295c3 0x1d743dd47698f26 0x119a3aec79d0686) (w 0x244412c4ae38fba 0x92c3b187a09223 0x119c1af8a408ec7 0x1e8636f871086bf)) (q (w 0x29061788a291005 0x2b964b180af11e1 0x92a573c2b50d0d 0x1b7c3694a5594aa) (w 0x2bae30d868495d3 0x1fc2576cac70891 0x2bc64018aef90b2 0x141a3fdc8570ff5))) (q (q (w 0x1b7c3864af388f6 0x2bde3fa879095eb 0x1a7c35e4af989ea 0x1f064fe87c095f7) (w 0x141c28080690171 0x255c39589a293fb 0x212c3f94afd94ca 0x2c06321863095ff)) (q (w 0x62581ca1703bd 0x23dc00c4b0591ca 0xbc453081de91ef 0x2c2653e86be960f) (w 0x2c2e2cf854f0b0d 0x1afa13ec24104f9 0x19b2586c28f052a 0x2c3e35e86bb0952)))) (q (q (q (w 0x2c4625384ad0d7d 0x1882589c7671069 0x267258ac06d0d0e 0x174645989b70ba2) (w 0x2c5e16a82e10d0d 0x1c0258cc4df0d4d 0x141a58dc6ad1442 0x9541e94b1d8912)) (q (w 0xc3422543d387aa 0x2c7e52d86ae87ab 0xf42590c4870a0d 0xcca591c25304ae) (w 0xa4413d4b25852e 0x24dc13289a084f7 0x2ca614f84b2964f 0x1d4a3e0c7c105e5))) (q (q (w 0x2c3cb8b2b90a2 0x1b6c37f4b2d8496 0x2cbe2cc86fe8db7 0x2cc617787ad0891) (w 0x1d4e3aa87530015 0x2aba3aac0370a0d 0xe8c4504aaf8752 0xe8c48b4b338742)) (q (w 0x149c2374b359226 0x2ce61d486fe966f 0x18ca597c3a9165d 0x91c30f4b3b84ca) (w 0x2cf63b387c28c3f 0x2cfe03380690d15 0x112a5a0ca5b05e1 0xc443594b438746))))) (q (q (q (q (w 0x190c3804b458a3a 0x2d263498684968f 0x1f523f8ca4d0fe1 0x1b643a347678ece) (w 0x1d9e3b38834949b 0xfc43a548358896 0x1d1a5a6c6d91697 0xe8c4654b4f8d26)) (q (w 0x2d4e58f82ee96a3 0x2d562238acd06fd 0x2d5e3a683750e8d 0x1d2259ecb3d1035) (w 0x2d6e3468b598db2 0x1d325aec5270a0d 0x195c35c4b5f8d1a 0x2d8e132837c96c3))) (q (q (w 0x1bfa5b2c5750e99 0x21443f54b678db2 0x2da6295860c8fd7 0x2de05980b71609) (w 0x1d2a5b5c40d0e95 0x128c1514b6d8dd6 0xc3443b4b6f894a 0xb9c1878b71924e)) (q (w 0x2dc64f48b7096e7 0x25ca5bac6410e19 0x11f42834b778752 0x11ec2cd846e96f3) (w 0x162a5bdc58d0b0e 0x2dfe2d08b7d88f6 0x15a430684f90b15 0x2dfc5bd846f0ace)))) (q (q (q (w 0x1a3e34786b09703 0xbc25c1c84b1031 0x12142844b1f963e 0x2e1e2be860c970b) (w 0x1bf25c4c0650a09 0xe42c64a07940e 0x15bc2374b8b806a 0x13743268587171b)) (q (w 0x2e4623d8500971f 0x2b964b180b315c9 0x12345c9c4a10b0d 0x2e5e254860c972b) (w 0x19b2546ca8d0b15 0x2e6635c86bd0536 0x11ba5cdc57108dd 0x16325cec59b0b42))) (q (q (w 0x127c2374b9f890e 0x2e8e2d9846e9743 0xf5a5d2c4a108dd 0x28f431743d784a6) (w 0x2ea62b4846e974f 0xce619d82530671 0x184219dc1e50c29 0x2b244184bab83ca)) (q (w 0x18c459e8380975b 0xe5c3208714975f 0x2ece1b383ce9763 0x1c34388829f0cd5) (w 0x69629281a4976b 0x1ed25dbc52b0a01 0x221400c47b595b2 0x2b6641986b2910b))))))) (q (q (q (q (q (q (w 0x119c0058b2b0fb9 0x2ee61ba86f49657 0x106c0e34bbb8e86 0x93400c4bbd80f2) (w 0x2efe29b846e849b 0x18425e0c6170da5 0x18425e1c61509ba 0x1d1a5e2c613094e)) (q (w 0xe844434bc78ae2 0xdd42134bc99226 0x11c23744278e86 0x2f2e5618600808f) (w 0x17c62f8846d0be5 0x20e22f9c51d0c09 0x289c5314bcd9016 0x2f3e2ba86d094c7))) (q (q (w 0x2f4633385a70e19 0x1c425e9c56908de 0x16325eac70d053e 0x2b342254b939726) (w 0x2f5e0468864959b 0x1d2c4964bd99226 0x171c36c873d17b7 0x1d763ae824a8e7b)) (q (w 0x26925eec35b0d8a 0x139406f4bdf8e56 0xfa43a44be189ba 0x76c51a860097c7) (w 0x8c4299861297cb 0x12a424f863c97cf 0x2fae30d86d097d3 0x77a5f6c2e10e8d)))) (q (q (q (w 0x111a5f7c37f15aa 0x1b343794bf1880a 0x2b2c2234bf386da 0x1844113854297eb) (w 0x2fde236846b0c1a 0x2fe601684a50099 0x11ba5fdc6550d7d 0x2e8a5fec5b50b5e)) (q (w 0x14c45df4ba38b5a 0x2ffe51a8604977f 0x23c28a8c0183ba 0x30160be81da9807) (w 0x190c2cc8a2d0e01 0x216c0f7887e945b 0x384013804c980f 0x12142c6404d81ca))) (q (q (w 0x141c01889fc9813 0x2e260368b889817 0x1a0a606c29d0095 0x141a607c4bf0d32) (w 0x2f344044c118156 0x2f3638e891c9013 0x304e3028af109e1 0x96260ac6931259)) (q (w 0x30544934c178d2e 0x306628986ac982b 0x18b438e86431829 0x196431c4c15903a) (w 0x14443024c1b84de 0x307e147827c983b 0x229a610c72b1229 0x173c4968c23882a))))) (q (q (q (q (w 0x17345ed8c258b9a 0x1c744964bdb8b8e 0x119a614c6e5184f 0xfc0b547e38fc6) (w 0x30b62188c209857 0x3082617c139110d 0x305c5da4c318696 0x2a0c3884c1797aa)) (q (w 0x30cc1a38c169867 0x167436a858701fa 0x142c3064c178dc2 0x18b451e87009867) (w 0x28f649189270c86 0x180461aca3b0f7d 0x2a7c48b4c3786fe 0x30e63498c26953f))) (q (q (w 0x16342388c3b947a 0x2bc2844c3d8752 0x3f42c08019028a 0x163c2cf8887187a) (w 0x185c36a891311ca 0x2cd261ecc290da2 0x30da51eca3d0852 0x244c48b8b3503fe)) (q (w 0x1a4c49685cd0852 0xcf44628c21147a 0x221c1d48c3a947b 0x11c44898a3d0266) (w 0x28f62c3811b0b0a 0x17f4282808703bd 0x216441886ad0a16 0x18b440588170f26)))) (q (q (q (w 0x1a344938643182a 0x142c30147939246 0x21642828803182b 0xdfc5f787bf010e) (w 0x244c48b8b3503fe 0x116c198804a8f7f 0x15ec2f8822102ea 0xd4412a836b06d2)) (q (w 0x17343df8a970852 0x1e4c3498697125a 0x16644438133118a 0x11c408d80fd147a) (w 0x17dc61e85850b0e 0x1b5419e86d10c2e 0x239460b892b1852 0x2afa3c9c91d185a))) (q (q (w 0x2cd449687bf845e 0x20dc3e1837f0e3a 0x249c321862d1036 0x2fba40dc9231226) (w 0x7ac1178087166a 0x206c29586150a0a 0x46c48988c5028a 0x28f653c862c9037)) (q (w 0x142c29589270c86 0x6440d80af0a0a 0x2dec2c280fd08e2 0xcf43c9891f173a) (w 0x30a436886d50c2e 0x23946168c171256 0x2474491846d0d1a 0x206e35a870c8f27)))))) (q (q (q (q (q (w 0x29e632185131635 0xea453c8c39124d 0x30c4443868d1226 0x167448f86d51256) (w 0x163c5ce85710b3e 0x2a5e491846d0b0a 0x28f632185131479 0x2a5a58dc2b914d9)) (q (w 0x24743c9891b091a 0x3f426180188f27 0x2a5e2c28587091a 0x239436886d70ae2) (w 0x1ab23c9c7930cf6 0x249c3218a331442 0x1f6c3e34c179246 0x161401b85868f8f))) (q (q (w 0x14140198500806f 0x121c0178508985b 0x50c2c64c31973e 0x28f41d484711226) (w 0x247c443892b14f2 0x2e742cf859d1236 0x11b401b8c310b1e 0x1b9449386d10c2e)) (q (w 0x1a345e6892d0d26 0xda53cc7931246 0x29e433d86d10ae2 0x144c60b47938f26) (w 0x20242ff4a79924e 0x30a43684c378d5a 0xe0a3c9c7930c36 0x1e4c48e4c398f8e)))) (q (q (q (w 0xdc24685848f27 0x218c05588c49877 0x11c42c78584987b 0x31061de8714987f) (w 0x11bc621c699184d 0x144c35847938f26 0x311e2d18bb4988b 0x1bf2624c5a30c19)) (q (w 0x1e4c48e4c4b966a 0x31360ff88c48f27 0x310c627c54d08dd 0x18323c9c91d0f26) (w 0x1f72621c4e309be 0x1f76233880f10a2 0x1b743f088011081 0x190c3164c5188ce))) (q (q (w 0x18e4148871498a7 0xe143694c558cba 0x1974137863898af 0x1b8c1a286d298b3) (w 0x1f7e3ef846698b7 0x28e631b8a390c7d 0x1d1a62ec6550e19 0xae46104c5f8dbe)) (q (w 0x84c54f4c618d0e 0xf9c6104c6383fa 0x24b436f87490daa 0x319648e87930e3a) (w 0x2452633c03f01b9 0xa543354c69886a 0x163409c85ba98d7 0x1f842334c6d8b0a))))) (q (q (q (q (w 0x1f862e6891c88cf 0x1b4436b836d0de9 0x1b642148c4a98df 0x308458d86d50862) (w 0x312e40b8859108e 0x148c03381330171 0x163428085090b76 0x312c31684710b0a)) (q (w 0x30c434386830c2e 0x24ac2378793097e 0x17fc2de89ea9863 0x216442588030fe6) (w 0x216628988171032 0x212c56cc2cd15b1 0x29e441388490d22 0x203c36c88510df6))) (q (q (w 0x246430b86190da2 0x19c4361892111c6 0x249c28989230c86 0x190c42c862c8d23) (w 0x293242cc9271246 0x211c2ff8a330b8e 0x13046304a4d9006 0x163409b812d0032)) (q (w 0x16ec348885908e2 0x30c448d8c3b0b1e 0x13243c988e5123e 0x3194495864308de) (w 0x1a465e68923124e 0x14141f4805d0575 0x147c3438b1709d2 0x80c22344e9897e)))) (q (q (q (w 0x103445389170766 0x1f4c3958915082a 0x1bec44388491096 0x13a461d858f0b4a) (w 0x1d1c3a686d907e2 0x1e4c47286911582 0x3194495864308de 0x2f344968923124e)) (q (w 0xb3452944e9923a 0x1acc2ca85910d23 0x24644188a4d0d5a 0x212649686431242) (w 0x21660fc8211153d 0x30f2526c5a31875 0x221a529c1ff0426 0x163c2cc8587025a))) (q (q (w 0x1ae4331825894f3 0x135c26e8369162e 0x1b7c62f86d50e92 0x1d341f48c209863) (w 0x2e6426a84dd0d0e 0x239438e892d1862 0x13a6274846f0f26 0x23c2798af10c05)) (q (w 0x5fc61189149863 0x13a448e4c238326 0x30a648e8c2909d3 0x1d1c5e6cbcd1259) (w 0x1e4c61484e90ade 0x30f608a857a89d3 0x3f454b8c610031 0x1e4c4728587006e)))))))) (q (q (q (q (q (q (q (w 0x24742748c290daa 0x2a5e2cd8c3a89d3 0x1a0c614c06f0989 0x314c4934c4b8d0a) (w 0xecc6174c619246 0x2062617c917166a 0x31844f5881995fe 0x177c3a349eb924e)) (q (w 0x28ec40b4aff8dca 0x28ee32086ba902f 0xaea632cac10e8d 0x30a2638c3eb05aa) (w 0x12142c24c2988da 0x2bac2b88c2918e7 0x1e4c30d86830da2 0x1d346134c2989d2))) (q (q (w 0x30a423784d7123a 0x1b5c341806f18e2 0x1e4c2748aeb0c36 0x195435c44e991ca) (w 0x30a604781dc91cb 0x112a63ac47109e9 0x2be40ee4c778742 0xee43884af9811e)) (q (w 0x1876123861c8773 0x9fa13cc24104f1 0x91c310427f8482 0xd4e12283528c43) (w 0xafa15dc2430575 0x90c15e42bf8486 0xd461228350857b 0x2dc2541c2451505)))) (q (q (q (w 0x2bc05b4b71887e 0x9ee120827a816f 0x31c25ddc5751775 0x18943274c71848a) (w 0x1b7631486dc8c9f 0x12f223cc45d08f1 0x8ec15544bd88be 0x194631286508557)) (q (w 0xd0a329c6250ca5 0x8e41354343847a 0x11de22e847684d7 0x2c2a30cc23f0c31) (w 0xfc439e4b0b825a 0x2fde2f08bf68e7b 0x2c525eec62917b9 0x1d7c0054b15848e))) (q (q (w 0x1d863b0800a8ebf 0x2a3abc7570015 0x1d6c00547598eb2 0x1d6e3cb824a8017) (w 0x92a3cbc7990495 0x1e7412547998f36 0x92e3cf824a8f37 0x1e1a396c8550e59)) (q (w 0x212c3bf478790ae 0x1dce41b87728eff 0x1dda3c0c80b0f01 0x1f6c3c147778fb6) (w 0x1e263ed87888f07 0x1f923cec851101d 0x21443d2479f90a2 0x1e9e42987a68f4b))))) (q (q (q (q (w 0x1e5a3abc8530ead 0x2114408479790a6 0x1f9642288228fb7 0x1e623acc8450eb1) (w 0x21143ef4799908a 0x2e417800a8fbf 0x1dba3cdc82f0f35 0x20043b8476f9002)) (q (w 0x1de640087788ee3 0x119a3afc8010ebd 0x1f343b044679002 0x90612080188ec3) (w 0x62128c2510031 0x90c00c4247848e 0x91612280188487 0x62127c24f0031))) (q (q (w 0x23fc00c47cd9186 0x202e48580189003 0x62407c9070031 0x218400c48119206) (w 0x4600882588033 0x96200ac01504b1 0x118430c4017802e 0x15ac5f942598c46)) (q (w 0x208e11e8bdc8c33 0x300a417c06b1629 0x313c274483783fa 0x212e1f4874c908b) (w 0x1cac38e8915125a 0x1e4c6328c2690a3 0x1a1426b885090a7 0x21143c986c90d06)))) (q (q (q (w 0x19c582485189d2 0x214442948558a0a 0x142c29989f090a3 0x2146428891c90a7) (w 0x95c42bc27706a1 0xfb424582bb0c7e 0x912430c105048a 0x2a0a461c1050916)) (q (w 0x3f42c348ff8712 0x2494393891c9207 0x540088244920f 0x2c5639389249217) (w 0x1af25eec0b70a0d 0x1a7c5cc4bf389c6 0x309e08d85869807 0x2f3a627c75f0f79))) (q (q (w 0x15ac36b4bcf8ad2 0x2bdc0ee4c798da6 0x31f60ee88c498f7 0x140463fc069098d) (w 0x21444834c818a0e 0x1d2c17086a490a3 0x100e20187629907 0x31ca642c6e118b9)) (q (w 0x2c4c3584c878a9a 0x14cc11386129913 0x19c15e4c8b8bca 0x286e50d8700991b) (w 0xc0c3208c8f8896 0x2c12648c6bd0d72 0x324e00a80170022 0x69a63dcc7b09e5)))))) (q (q (q (q (q (w 0x145c63d4c95801e 0xcf45e04c97811e 0x3266206874c9783 0x2fd264dc48b1609) (w 0x16b46424c9d87e2 0x32163ec84468b5b 0x327e1e183c91925 0x13c2650c9f9088d)) (q (w 0x23123f8c6ad0fe2 0x10543a54ca383b6 0x329e3918928994b 0xb643534ca990a2) (w 0x162a656c68b1957 0x1a343564caf8236 0x111c5a686fe9963 0x193a659c847169b))) (q (q (w 0x2c12410c7971042 0x32a448e4cb580d2 0x32de2cd86109953 0x247265cc36f1925) (w 0x320c3a34ca7994e 0x112c3b386b29907 0x32f61ba874c9977 0x163265fc3750de5)) (q (w 0x32fc3a64cc18066 0x330e26f8cbf8e8e 0x2f2a662c4d70d05 0x13745a74cc78416) (w 0x332630d86c91732 0x30962e38c250e99 0x186c15c8c9b1471 0x13a42a9879315d6)))) (q (q (q (w 0x19643738c929937 0xac45cc86b9169e 0x1a0c34284d509ae 0x2d3a665c7931896) (w 0x332c3648cc91752 0x333601084789993 0x11ba667c1330b0d 0x1d34668c5e90bd6)) (q (w 0x5fc61188a719a7 0x1b942a68c3c9847 0xd841438a54987b 0x30dc38086b3059a) (w 0x2f1a66aca330c86 0x335e65f8bc78ade 0x111a66cc211110d 0x3fc2aa4cdb8422))) (q (q (w 0x120466ec58b0b0a 0x120432b863699bf 0x337e2358cde99c3 0x162a671c4810c6d) (w 0x11a46254ce58902 0x33a630d8ce099cf 0x33ae251849f0d71 0x33b635e84a90d75)) (q (w 0x13c2677c1330b15 0x112a666c4f3199a 0x186c6374cf18606 0x33d609981e899e7) (w 0x1b7267bc61b0d05 0x1b4267cc70106c2 0x33f62b88cfb8a9a 0x1bea67fc6e519f5))))) (q (q (q (q (w 0x1b9c3694cf999f2 0x2a7a681c3451a03 0x177254fc1f30416 0x522eec7df0ffe) (w 0x15c25e47ff882e 0x37202bc4f509e2 0x4cc6514d0589b6 0x134c3484ca38236)) (q (w 0x134e32186ad0d66 0x2092348c4710b15 0x1cfc35c4d078ec6 0x342e24085849a13) (w 0x111c686caa50c01 0x3216642880c9a1f 0x3446679846b09d1 0x120451284ad0b09))) (q (q (w 0xb5415d4d1389d2 0x345e25a84f29a2b 0x346631f84a30c71 0x346e16c806f0579) (w 0x1ae2663c3f7198d 0x29645a74d1d8a16 0x2545954d1f8d26 0x1b246738cca9a43)) (q (w 0x312a665c693169e 0x339e30d8cf709ae 0x348e238811b0b19 0xd4a692c48b0b15) (w 0x120c2c54d2786d2 0x298c241846e9a53 0x34b667585849a57 0x210c4f2846519f1)))) (q (q (q (w 0xa1c1b08763105a 0x1acc5198701059a 0x201c4028b131432 0xd8632185ff186e) (w 0x2a22232cab103b5 0x245a416c4a7095a 0x20b46964d2f8852 0xea41bf4d2d8d26)) (q (w 0x1cfc6754d319226 0x19d433989ea9a67 0x238c4908361186e 0x249c49186430a26) (w 0x210450c8cf893d7 0x172426984671066 0x33e632183610b96 0x1fc412c84b70fb9))) (q (q (w 0x1f762898643147a 0x7cc3f8ca1d088d 0x10344538917166a 0x1d3436c83f1082a) (w 0x1f743468a3d8e8e 0x11c46678139118a 0x16642c28587110e 0x144c67c858f0b22)) (q (w 0x34b449189270c86 0x24842748d13091e 0x24b448e88e31232 0xd8269ac929124a) (w 0x1c8c4718921184a 0x24b439589150e4e 0x231269bc5130e3a 0x34e60998139147a))))))) (q (q (q (q (q (q (w 0x31844f28b8315b1 0x162c23887dd15b3 0x204c41582591a72 0x16442cc8467110e) (w 0x190c69b858f0b2a 0x1e4c23789230992 0x153448c89211936 0x34d466589270a26)) (q (w 0x24b439389251256 0x245439189290e3a 0x34de275891d0e56 0x1b9c69cc3470da5) (w 0x197c34d8c931a77 0x186c2408a251896 0x1cf43014d3d88d2 0x30bc0ff84470dfa))) (q (q (w 0x20ec3ec8429122e 0x20cc50c88391546 0x17042fd8ca28e7b 0x1dc20a81cc8bf7) (w 0x7f44538863033e 0x17ec30181eb153e 0x20ec41c87951546 0x1cac48a868d0d5a)) (q (w 0x4cc462871d125a 0x4e458288c5147a 0x24542c58a630266 0x154c38e892d0e56) (w 0x163c48e87231252 0x312a2fdc599110e 0x1f7434687470d92 0x33e42c885fb08e2)))) (q (q (q (w 0x123c69e89230c86 0x249c2898d3708d2 0x24644908d351996 0x245449584eb11c6) (w 0x24b439189290e56 0x247439389250e3a 0x1a4c66484e88bf7 0x2a7e3648748947b)) (q (w 0x34b42f78c4b082a 0x1a4c51e846908d6 0x7cc4fb8ca2947b 0x4cc462884902fe) (w 0x1664453858b110e 0xd8426485eb0b1e 0x1e4c2a6892308de 0x238c49084e91936))) (q (q (w 0x24a4492892d1256 0x32c2424c9270b8e 0xfbc3678c4b0e7a 0x231458282b9033e) (w 0x221c2a9813314c6 0x163c2cc85850b16 0x248c20a864306c2 0x11a42358d3d0bde)) (q (w 0x24ac47189211092 0x28f449385c7123a 0x17dc494892d124a 0x20ac12c8ad886c3) (w 0x13243ee84671026 0x11bc32185950b22 0x326c2a6892313d6 0x24ac48c892109d2))))) (q (q (q (q (w 0x249439589150e3a 0x144c39189290e4e 0x1b2c625473d924e 0xae40cf83ef0e92) (w 0x154c53c4849882a 0x1f743468849160a 0x17bc49189eb0b22 0x11ac2478d3d0906)) (q (w 0xd84238873d08d2 0x248451e89270a26 0x17dc49584eb1232 0x1c74496872b122a) (w 0x1c8c4948727124a 0xd862fd85c7123a 0x2c122fdc7cf0895 0x312a39ec137025a))) (q (q (w 0x2efc30947dd953e 0x32a24f5ccb71093 0x2aaa51ec60d0a6e 0x2aaa53ccca90b42) (w 0x195c30f4a9f905a 0x1a4c5448c4b15b3 0xd8453c891e9937 0x112c617864c94f3)) (q (w 0x27a4103883b0fb2 0x248c214891713e2 0x14e424f8a2510c6 0x179c453850b0952) (w 0x2a844938851178a 0x1cac3938915124a 0x329c428891d1256 0x29e45e68361123e)))) (q (q (q (w 0x5d4079811894f3 0x104c64940f382e6 0x21442d08a3c9543 0x28f61b0891f194e) (w 0x2d7a617c72b18d1 0x2c4c4f886ad081a 0x231404781df0f22 0x28944918643185e)) (q (w 0x218c08d8925122a 0x127c32687270e56 0x247428584a90a72 0x247c428892b0c1a) (w 0x7ac5e68ca706c2 0x168451e892714f2 0xd8448f8ca710a2 0x31a62d08850947b))) (q (q (w 0xcca617cc2f1239 0x19943ee86bd0826 0x11a43498a891a5a 0x249c28b89f09947) (w 0x30a43c88b131946 0x7ac117822d10c6 0x13ac4288d3d1246 0x1f742078aa09947)) (q (w 0x1a4c5448d2d0cca 0x1d8c4214cb188d2 0xd642ae86dd0592 0x1c04223844b04c2) (w 0x1f3c1c0837f0dfa 0x1e3c4fb87651432 0x32de1d9812103b6 0x47408f80951659)))))) (q (q (q (q (q (w 0x77416483fd062e 0x1e54223844b03b6 0xb344f2411f8fb2 0x119c35986ad1056) (w 0x171463084b709da 0x1b54369854b0c2e 0x1bf438086d90aba 0x1ff440f883b109e)) (q (w 0x32dc489834b023e 0x238c48c89210766 0x7ac24786c30e5e 0x5fc65188870b8e) (w 0x30bc46285e7114e 0x182465889270c86 0x249469e892314f2 0x1cac48a88510e4e))) (q (q (w 0xd8448f8a3d123a 0x24ac2758bcd194e 0x247439589151a5e 0x1a2c2718caa823f) (w 0x4fc69243618d06 0x15c3f58ae29057 0x28f601c827891c7 0x18da53cc69f0e8d)) (q (w 0xe2c51ec639147a 0xe2e31c8c550e2a 0x30be34a85350d71 0x11ba630c6950d05) (w 0x14346904ca38cc2 0x169c2ce846e9957 0x32de32d86369963 0x11ba664c65b19c5)))) (q (q (q (w 0x27b22dcc5b90b62 0x30ea4f6c56f09ba 0x1a5435c4ccb9752 0x33e614b8c9299c7) (w 0x348634d8b170e99 0x1d34697c69908dd 0x34de1fc84469a6b 0x1d3269ec3f90891)) (q (w 0x104c3a64d3f883e 0x103c3a54d418d36 0x1e8c1354d438dda 0x198435689269a8b) (w 0x19043184d478c82 0x352e1db87109a93 0x1a6c6a6c4230e99 0x3546375870c9a9f))) (q (q (w 0x198c35d82970e29 0x336448b4d538d26 0x3556169833299b3 0x31226abc46b1951) (w 0x324a6acc4d509ae 0x32a634d8ca90cce 0x2b826adcbbf1511 0x108c6494d5d8a16)) (q (w 0x308c4624d5f8842 0x229c6af874a9847 0x229a6b0c5c70b9e 0x353e2e385cf1a9e) (w 0x352a671cbbf19c5 0x339c62f4d4b8dc6 0x180a6b1c65b0f26 0x82c48b4d659012))))) (q (q (q (q (w 0x357c64988a7083a 0x4840ed4d6786de 0x1b8c1a386d49ad3 0x111c2188bc89ad7) (w 0x1cac48a840d122e 0x814300880d0fb2 0x171c2f583f1114e 0x221c62f8749123a)) (q (w 0x247c65885ab0d32 0x2f3408f86df0b1e 0x2f2648e8b15194e 0x324c64f83c519b1) (w 0x1afc34b8cf8993f 0x10542f74cd98d72 0x33e636f8c5f0e92 0x1a6c3568c9f1ac9))) (q (q (w 0x11a42358cf90d1a 0x249448a8d63176a 0x247c48e87270e56 0x1c34320871117aa) (w 0x13ac28986a90dbe 0x2f346538bc9123e 0x1a843a44d63823e 0x2a861b78aa09adb)) (q (w 0x249448a86930e92 0x2f5448e87270e56 0x329c5e486df0e22 0x317a492c11f179a) (w 0x249a6b7c46f0d3e 0x32e2492cd63124a 0x171c62f874b05c2 0x1b7c5ea8711124a)))) (q (q (q (w 0x47c6538bc9179a 0x2f2630d8cc8924b 0x5121c5c61b0715 0x40c0d0858b001a) (w 0x1b5433e83ef086a 0x352c1b386d3078a 0x245455087491952 0x128c5ea87110e56)) (q (w 0x12a4306891d0bce 0x21442d986df0e1a 0x2f34492811f194e 0x19aa08fc91d162a) (w 0x121431b49258536 0x32a61f482ba9543 0x31f604380b718f9 0xaea65cc4bf08dd))) (q (q (w 0x291c2c54d6385b2 0x1bac5da4a47890e 0x35c26b9c46f1ae3 0x28c5824d7188d6) (w 0x13e43414d758152 0x35e634d87489aef 0x141a64fcc9f1ace 0x121455d8a47196a)) (q (w 0x359e0ef88c4996b 0x162a6bdc8090d61 0x31cc2428cb501fe 0x46c0f38d66996b) (w 0x1a6465f4d67810e 0x11ec66e4cbf88de 0x19c2824d7d88d6 0x3606261868b1aff))))))))) (q (q (q (q (q (q (q (q (w 0x16642c5873d110d 0x12fc630473d8b1e 0x36045238b0498c3 0x28ae51586009b07) (w 0x1d8a6c2c46b0bdd 0x13a26c3c313062e 0x15442374d8988f6 0x122423e8b0509d2)) (q (w 0x313662689169b17 0x33da6c6c03104f1 0x33fc3c9846f097e 0x1c326c7c61b1792) (w 0x1a343c985a71a8e 0x1b5425f8bd29a8f 0x104c1f386871926 0x317c3a48be3081e))) (q (q (w 0x359c2834bd38dbe 0x169c23d850b0b16 0x7fc5e987931a8e 0x10a421a8917118a) (w 0x1b7c48e872b122a 0x1e54589811f1236 0x327a5e9c80d100e 0x221c2d5871117aa)) (q (w 0x1b7c5e9860110b2 0x2f8e6b38a4a97a7 0x24ac5e68bd3120d 0x31325e9c91f194e) (w 0x2e32626c429086a 0x12b46c14c9f89ae 0x289451c85530952 0x344e242861b1a26)))) (q (q (q (w 0x2f4c6a3c6f7120e 0x360e08f891b194e 0x245421484311669 0x201450c872b0e02) (w 0x30866268c20966b 0x248c3218b350c02 0x2f4c6c1891d124e 0x21c2824b35923e)) (q (w 0x3136251850097a7 0x2c146c1c4c30a09 0x4f42c34d919aea 0x36444314d938aa6) (w 0x3656285851d148e 0x365e2a686e10da1 0x36426c4cd890b09 0x35d4294850708fe))) (q (q (w 0x19ec69c8c929b33 0x1cac48a8cf90d36 0x128c2548501123a 0x363c6b88bb508d2) (w 0x1c345ea811f1236 0x163c6538bcd0dbe 0x34e6483892b166a 0x351e08f8d471235)) (q (w 0x11bc508c4bf1421 0x35926cccd991aea 0x366443189f10426 0x1cac48a8429122e) (w 0x15342a9891d1b2a 0x27c608f891b1b12 0x96317802508ed 0x351c49189f1120d))))) (q (q (q (q (w 0x249c59a858f1a72 0x1ae2483cca7123e 0x148432a8abb09b2 0x2cd625f850093e3) (w 0x215259bc521166d 0x11bc3438521148e 0x36242a9854d0f26 0x2e462938b9090ab)) (q (w 0x33621c5c6550715 0x336638687150dc6 0x2c1433084c310a9 0x36242a98a4719b2) (w 0x21566c4854d166e 0xfc42268bcb122d 0x216435e87490606 0x32c444385210d3e))) (q (q (w 0x11ba66cc58f0b56 0x2f1e349882d178e 0x1afa69cca151019 0x1b7c66c4d47852e) (w 0x13a266cc11f1236 0x2f3a6b2cb4f0ad2 0x11bc62f8d650c3a 0x198462e85211036)) (q (w 0x1d226b2c6df0e1a 0x1a7c64986bd05b6 0x33fc369846f06ce 0x2f5438888550c3a) (w 0x1b7c386866118ba 0x24ac5e68cd91aca 0x246c4838ca7123e 0xc431f4855823e)))) (q (q (q (w 0x31fc2834b05960a 0x2cda63fc4851576 0x324e6398cb50a9a 0x11a465ac47b1901) (w 0x1544582850699b3 0x31846c0846f1b16 0xd422a8c4e90c36 0x1a7c6114b0586d2)) (q (w 0x11bc48e80b718fa 0x359c2c6854d0aa6 0x1cf4300880d0f2a 0x246c283850100d2) (w 0x33fc23740b7823e 0x1e4c611c69f0c3a 0x246c05b84851732 0x221a05bc6f7023e))) (q (q (w 0x289c08d838f1a62 0x187419e8c731812 0x153467f87c70daa 0x11bc422880d0dca) (w 0x2dc28585210c06 0x2e6205bc11f1236 0x16322a8c6930aa2 0x141c6ba8553025a)) (q (w 0x12146118b988f27 0x218c29785510f26 0x2dc42c8c63110e 0x2de08f891b0dee) (w 0x359c2c58bc71901 0x1cf4300880d0f2a 0x11ec283850100d2 0x246c05b852708d2)))))) (q (q (q (q (q (w 0x1a4c6764551823e 0x245c64083310e7b 0x149c234850714a6 0x1544631886308f6) (w 0x241c42a8bcd016e 0x329c48f811f1236 0x154626b8ba8816f 0x1ab43c9c8090c09)) (q (w 0x2dc3f0892c908b 0x122431e47e1923e 0x159c2aa485584ee 0x162c07f8c7290b3) (w 0x35d45904907890a 0x130c15d49179b22 0x353c61286830d0a 0x1654269492d8d26))) (q (q (w 0x12b451c4a538bf2 0xf3438a4b218c6e 0x11f465b4ba98cba 0x308e26f846e979b) (w 0x24b4631cd8f1a25 0x2dc08f891b0c36 0x1f84653891f123a 0x11ec5f18b9298fb)) (q (w 0x2f8e2748d8908d6 0x249c49686c9169d 0x154c48b88630a3a 0x1e5428585c717c6) (w 0x249c5198c17109e 0x1b7c34686931256 0x24545ed8c250db2 0x247c08f891b0e56)))) (q (q (q (w 0x248c3f08ca7016e 0x19942938a8890c7 0x1d343648d5f09d2 0x171c4968693169e) (w 0x218a274c5cf114e 0x2e62431c91d18fa 0x3364237869f18be 0x2c5248ac61d19fe)) (q (w 0x2c52431c91d10c6 0x246c3f08ca718c6 0x3582496c91d023e 0x24b258ac6df17aa) (w 0x218c653858f1926 0x18b2496c11f1236 0x20c44fa8025804a 0x190c2ca8a5304b2))) (q (q (w 0x1cbc08f89270e4e 0x248c3f08ca70d86 0x1654571879f0f3a 0x172c2e489211232) (w 0x2452316c0b7123e 0x30f431684e9166e 0x24ac2cc892d110e 0x171c08f891b162a)) (q (w 0x173c4538ca70fc2 0x163c48f80b7123a 0x202435940b790c6 0x18b628e85f309d3) (w 0x33ba3f0c47f0a0d 0x308405b4863944e 0x161205bc91d123e 0x5b2443c47b0aa6))))) (q (q (q (q (w 0x105c0e348a7825a 0x247e5ce8614922b 0x248623d8a4713f9 0x248e23d888717ba) (w 0x1612495c5a10c19 0x2b0465f492d88f6 0x320258ac5a114a7 0x2f6e23484a1105a)) (q (w 0x2f7605b8c69194d 0x214444389171245 0x355c0d28bdd194e 0x32d405b811f1236) (w 0x694653885108d2 0x2dc08f891b1aae 0x47e3768710816f 0x2b0248bc69f1961))) (q (q (w 0x248e30a86130b66 0x1d225eec12117dd 0x16845604be38dce 0x11bc27186b8982f) (w 0x309628f8ba29843 0x1a7c3a387050d71 0x14746bd85f298c7 0x31f630b862e98d3)) (q (w 0x28e2649c16503a1 0x2b7c37e4a398c36 0xd407f8240994f 0x32fe243858a996f) (w 0x33663ad87a50555 0xd7a677c727127d 0xa1c16584d10abe 0x23a2143c1b30362)))) (q (q (q (w 0x16942c54197832e 0xd7e1d989448597 0x13465778c750b15 0x292a63ac61b0d15) (w 0x2e7c243858b0ace 0x65e0cc81969a27 0x343a347c7670d1d 0xbba687c5990766)) (q (w 0x63c3b04d318f5a 0xc243ad4d4f8316 0x6443af4d57860a 0x17842374d5f831a) (w 0x35963068d618bca 0x284a57dc53515f5 0x544744d67897e 0x177c3a64d75802e))) (q (q (w 0x35d60088d749af7 0x33f26c4c59b0349 0x2c42844d8b8c36 0x36461b4874a9b1f) (w 0x1af26cac26d0c71 0x1a545ce4d998d2a 0x367626a84c69b37 0x72a578caf109e5)) (q (w 0x323a6cfc415033a 0x742647c30f0c86 0x1326d0c1cd01ea 0x13607282a10962) (w 0x368e16d82df0e99 0x32b667b861b1959 0x1b4a6d2c4ad08dd 0x1af26d3c3470dc6))))))) (q (q (q (q (q (q (w 0x5fc0ee4da985b6 0xd0c38f86dc9b57 0x1ef61ad87bd1082 0xe8456f85ab1129) (w 0x121c054850295bf 0x121c05485068a07 0x36be5c1862e9b5b 0xd4a6d8c5270a01)) (q (w 0x32dc2c54db386da 0x2cf43194cb78b0a 0x94c18e8b0e967b 0x1ed63da82f09b6b) (w 0x29ee2808b9114f5 0x112a2a0c4d50a81 0x21642c54acf959e 0x36de07e824490b3))) (q (q (w 0x1b446dcc36d06a1 0x154c5284dbb8dae 0x36766ce850694a3 0x1232546ca8d0a0d) (w 0x2e542c64dbd8942 0x36fe50c86fc972b 0x34f26e0c2c51659 0x2b3a347c3190d1e)) (q (w 0x4ec47d4acf8742 0xa5413c4dc3827e 0x224a6e2c6370c7e 0x2b7c49c4dc78422) (w 0x2e7c2b3858a95bf 0x15b40b74dc9890e 0x2cc58e4dcb999e 0x373e2408dc49b9b)))) (q (q (q (w 0x1a0a6e8c4e30d4d 0x18f26b1c68b1ac6 0x4ec4424dd3895a 0x375e242863e9bab) (w 0x11ba6ecc4710c65 0x12146e24ddb8902 0x99c12f8b2c9bbb 0x1d2427185ee84bf)) (q (w 0xc444334ddf8e96 0x378e3d2875a9bc3 0x31da6f2c30f159d 0x2a346044c77861e) (w 0x292a546c485170a 0xbb26f3c5670afa 0x188c59647ad8f5a 0x29bc31e462388c2))) (q (q (w 0x12b4251858a965b 0x1f3c564837c9bd3 0x37b604882f09bd7 0x2f541b78455079d) (w 0xcc6de44558e22 0x1a426dec58d0b0e 0xcc31f46918b1e 0x4142c34def8062)) (q (w 0x11a43268cb49be3 0x37d613289ac9be7 0x6925aec47f16b9 0x374a6fbc6150bc2) (w 0x4240d84dd388fa 0x198435c41098306 0x2a0c6d2870e8307 0x1a241f583509b4b))))) (q (q (q (q (w 0x1d1c3a484d706d2 0x1b440828cb10d32 0x1d226fcc6df0da6 0xd9c485869b0826) (w 0x37e43888bd51506 0x1b7c36986d1020a 0xa5c35f86a69bf3 0x12b438783cf04a6)) (q (w 0x1a2c2dc846f1492 0xfb46d384290d0a 0x1b440828df91b4a 0x1a2a6d2ccfd0da6) (w 0x37126fdc68509b2 0x37f600682b70afa 0x90c13a88c30c7d 0xfb41a882570576))) (q (q (w 0x1a543358dfd020a 0xfb41a8825508d2 0x19aa6fec1051bf6 0xbd417d86bd0c7e) (w 0x130426a82bb0afa 0x95c3878dfd0d06 0xfb41a88a8304aa 0x4146d284691bf6)) (q (w 0x2d4a6d2c6d30da2 0x27c42f4b53861e 0x2344364dfd8122 0x21b26ffcdfd119e) (w 0x3806359851d0a26 0x2112701c5170d65 0x37d449c48458a26 0x144c57886049beb)))) (q (q (q (w 0x38161878b0295e3 0x21a2703c07f01c9 0x38264b388cb03fa 0x1a12705c1211605) (w 0x365c2374e0d8d2e 0x2a0c1588dfb1b2f 0x2f5438883671216 0x1b4c36881051b4a)) (q (w 0x3945348e089c1f 0x27a47004e1183d6 0x2c0a700c96f12ce 0x1e445898e0116e2) (w 0x2342700ce1103be 0x3804709c8e10e3a 0x39449080b71bfe 0xf3c08d815d0c2a))) (q (q (w 0x10d421984291bd2 0x12a42588641072e 0x1a1417182df1c1e 0x2a0c1588e0d1bf2) (w 0x2f5438883671216 0x1b440828da50e1a 0x144c27949218da6 0x144c18789629b4b)) (q (w 0x1c4a700c6ad0d5e 0x232a389c4a70952 0x202a707c963013e 0x23b270ac0150022) (w 0x200a70bc0150022 0x5c70b44d189a2 0x38662b485549c2f 0x5c00880150f99)))))) (q (q (q (q (q (w 0x1d242ba86f29c37 0x5400b88f09c3b 0x31e453a4e1f8022 0x28ac37f4a758da6) (w 0xd9c1c383d09c43 0x186c31f4e238522 0x389e30d86389c4b 0x104c34d8e1d1a81)) (q (w 0x38a64fa862e9c3b 0x5b25b2cb650de5 0x1a846da40418082 0x38ae34d86849b6b) (w 0x2d943784e2d855a 0x145428e89948de3 0x17342e788be96cb 0x38c634b8b0e9c5f))) (q (q (w 0x38ce4d485991125 0x1afa336cde90cd9 0x14745164e35977e 0x173c4554e37841e) (w 0x2bbc2794e3992a2 0x38f634986ba9c77 0x4271fc5531729 0x11ba720c3c30792)) (q (w 0x176c4d5454f8a9e 0x17d22edce2f1162 0x1d22717c6111786 0x138c3524e438dbe) (w 0x11a423585f48d4b 0x17462ed85d09c8b 0x1b522edce451789 0x1a943a54e478aa6)))) (q (q (q (w 0x83c63446a58e92 0xdc0a24e498b32 0x1a1c46c4e4b8b0e 0xbbc27982a50972) (w 0x11ba726c8c50122 0x14fa727c5330a72 0x394626f84a90d6a 0x334426e8ac10bdd)) (q (w 0x12b46354e538aea 0x151a635c70f0e22 0x1aea2a2c54508d2 0x144c3014547852e) (w 0x395e5608e129cab 0x396667e8bcf0c19 0xc3c72dc6430d5d 0x18dc24f8b0c9cbb))) (q (q (w 0x187a31bc6650c72 0x1140b64e5f8d96 0x237439188d09cc3 0x399663c846e9cc7) (w 0x32f63498cbd169d 0x394e3a48e530e99 0x36a2733c6550d75 0x345c7264e698d42)) (q (w 0x2034401876b15de 0x232c6ff82130c06 0xc0c18e8327118a 0x233c29b88d30a16) (w 0x33b429d885f0a4e 0x2344350874d0b8e 0x393416d8cec9c9b 0x1cac4684e4d8d42))))) (q (q (q (q (w 0x394c2098e6b9192 0x1d22726c6a11c9a 0x2362736c6ed081e 0x1a4c737c8d10e4e) (w 0xa5c3604e719cda 0x1c5439f85469ce7 0x1b0273ac66317aa 0x27b43318297122e)) (q (w 0x1b04684870e8d83 0x1b063318e7513da 0x1832684c4150465 0x34743024e75977e) (w 0x1aea68ec7d71546 0x82c68e84490606 0x1d341f88415114a 0x1b04331858f122e))) (q (q (w 0x245c21488ca922f 0x2e8c2988c62922f 0x1b06360891711a6 0x236436f872111b9) (w 0x386c3608d5317aa 0x1bac5ea46c19ce2 0x318e3498748922f 0x11ba360c6c11cd5)) (q (w 0x3c2464d1d8a76 0x1d2a2aac55519ba 0x315c4904e718842 0x12b43374c578c36) (w 0x2342385c70b053e 0x12845124e778b9a 0x4c6b14e79895a 0x18e4137826d06a2)))) (q (q (q (w 0xb6458d8e1b0cb2 0x186c67b868b195a 0xab43378a3c84db 0x122c5364b1b84a6) (w 0x1f3273dc06f1cd6 0x39fe2458e7d8aa6 0x186c0378e7b0dae 0x33fc38e88e09cf7)) (q (w 0x37ec240846f11a2 0x9b273dc61b1cf6 0x153467f86d10dd2 0x9b630d846d18f2) (w 0x144c187820b15b9 0x234c2e888cb07f6 0x73c621842b114a 0xd14369837506ee))) (q (q (w 0x231412a866f147a 0xfee46d88e109c6 0x10ac6fe8b531195 0x190414d82a101be) (w 0x1b4c1a8826f0c72 0x15f41fd86f51c36 0x137c34c88db18de 0x2324136846f0d2a)) (q (w 0x1ac15c8061118a 0x340098b3f056e 0xb643468485119e 0x39ec34582a519ee) (w 0x34bc63743fb8c36 0x186c2458e7f04da 0x12041fd8e7b19ee 0x1a6c5428aea84db)))))))) (q (q (q (q (q (q (q (w 0x1b4c1a28c591c36 0x384c30d86df1bf2 0x37ec6ed426d84da 0x1a5432b846e87f7) (w 0x19bc2348cac8ba3 0x1b8c56ec6e70ba2 0x386c1a286d318f2 0xadc1598cf71b8a)) (q (w 0x18fc14a800d00de 0xace1368a250c36 0xaec08282750f99 0x1b8c6d386d10da6) (w 0x1f3413a82ba856f 0x1b443698105068e 0x2d4c3748adc96a7 0xb6433f8e1b056e))) (q (q (w 0x289430d863f052a 0xaea56ec2b304da 0xbb262cc2730862 0x3bc1a187b91aae) (w 0x1dac3e3838106fa 0x232c1d186fd109e 0xf6446a88c10852 0x190436188c50576)) (q (w 0xd54152825b144a 0x316446388df0db2 0xacc12b82b716a6 0x37f630d826d0c7e) (w 0x31bc6fe82751cf9 0xadc5a986e90dce 0x9b430d863f04ae 0x215c3e642b78566)))) (q (q (q (w 0x32da5a9c10510af 0x1b4c63c86f50e0a 0x1cbc15882b316a6 0x18fc14a82b71c36) (w 0x2d4e1368a250c36 0x215c007834d1b89 0x171c3a648578c7e 0x39ee2a986d69bfb)) (q (w 0xac415982ad10ae 0x18fc14a82b71c36 0x39f61368a250c36 0x234a726ce4d0d79) (w 0x233c44088cb0f7e 0x380c1d483a30a3a 0x286441886fd0d66 0xc4417687af1452))) (q (q (w 0x9dc06f88c710be 0x12a425887cd1bde 0x393446d866f1cfa 0x2d4c47086df11be) (w 0x215c36986d70db2 0xb5c15682b1118a 0x2b7415b8e1b05a6 0x96c32082a50566)) (q (w 0x289430d863f052a 0xd1c73542ad84da 0x1a6c70d86e70da6 0x9b4512863f052a) (w 0xace30d82ad0d0a 0x95c139843306a1 0x37fc1888b1e84e7 0x2cfc26180df10be))))) (q (q (q (q (w 0x96c512864110ae 0x1a34345826d0c7e 0x231430d82ad0d0a 0xe741d38de2856f) (w 0xbc41be80550556 0x20ec3b587c705da 0x37c42f83110d5e 0xd2c4638dc51bde)) (q (w 0x9cc46282b707b2 0x12c437a86d3067a 0x237c337846b0952 0x190433888d51182) (w 0x289431f829504b6 0x95c46d868d04da 0x1a9c17182df0582 0xab434282b31bf6))) (q (q (w 0x196c6cb42738c36 0x37ec1368a2504e6 0x33ea139c61b055a 0x38342e88e1b0dd2) (w 0x289431f829504e6 0x186c156868504da 0x386c1a48c7884e7 0x18fc14a8e0d0ba2)) (q (w 0xab4342826d144a 0x28e2159c2730c36 0x11ba15bc46b0dc2 0xadc63782d78cb6) (w 0xd243688e1b0d36 0x289431f8295020a 0xab46fd868504da 0x9ce15982730c36)))) (q (q (q (w 0xade70d869b0de9 0xadc12b86e70d4d 0x1b4c63c846f0cb6 0x1a146fd82b304e6) (w 0x289431f8295055a 0x162a136c61b04da 0x12a433742738726 0x11ac2368542855b)) (q (w 0x16142518c3a8567 0x215e522862e856f 0x2aaa462c4ab0095 0x37fa46ac46917fa) (w 0x36e256ec52b0a7a 0x161c36880fd071e 0x2c7e63c8cfd0a9a 0x27ba136c26d11b9))) (q (q (w 0x35a25a9c469098e 0x5c4084cfb83da 0xf241e18e41002a 0x10c421c88c89ad3) (w 0x217c10988d29b2f 0x1a643a64a6994d2 0x386e38e89469b73 0x144c49a4e41926e)) (q (w 0x148c49a4e4d9282 0x148e489809f17b2 0x2f66497872b126d 0x36243094e7d8852) (w 0x39fe08981749b13 0x24da740c09f1269 0x1cac4974e838326 0x27c5784e858852)))))) (q (q (q (q (q (w 0x1d2c26f8b9a95e3 0x2e6e25389ed1ca6 0x23a2554c20b1551 0x3862094c129025e) (w 0x10ac73e412f8206 0x29a65348e089c33 0x242a094c1310251 0x1b143de4131802e)) (q (w 0x1ef62cf8c3c8d8b 0x2b7a485c4a717b5 0x8fc3114adf887e 0x2f6e12b8e1c8c47) (w 0x38c261ec1d31c21 0x8e412f4e0984a6 0x316662c839484bf 0x2ee05d800d0179))) (q (q (w 0x326a05ec5e90f79 0x84468747bd88d2 0x26dc0f988be9937 0x31e437a86d29a1f) (w 0x33060178cc09c23 0x21f264ac00d1929 0xafa70ec99b0a2a 0xafe33f806f05b2)) (q (w 0x22b2718c4d50989 0x206427a4e7d840a 0x18e468c866e9d0f 0x273432189e09d13) (w 0x1a0c03782ba9d17 0xb4c15d4e8d8d0a 0x3a3e5758cf700de 0x1c3a328cd070ca1)))) (q (q (q (w 0x145c4c6437586ea 0x37ec3534d0790e2 0x190c4ee4e918d0a 0x28ac3804e939392) (w 0x3a5607d81a09457 0x35b274bc4e70109 0x2e7274cc6a10de2 0x190c7014e9b8bca)) (q (w 0x5400b82469d3b 0x5c1204e9f8022 0x21e428b89969d43 0x1f2e3cd87ca9d47) (w 0x313633584a91899 0x1d82752c6430df9 0x1a1a753c17b02f2 0x1bc43a44dd19ba2))) (q (q (w 0x16342508b8c8de3 0x15bc3884ea98b0e 0x129c38a4eab8dd6 0xf0c74f4ead8952) (w 0xedc1de8e9e9d5f 0x3ac61e78710877b 0x22126eac13f1ba9 0x3ace0088015002e)) (q (w 0x20425f6cbed0e95 0x3ad600b80150022 0x3ade00b80110485 0x5c00a801111ed) (w 0x2644132893491ef 0x1c3c3a086ba9d73 0x1c545cd86be9d77 0x3afe19686631d7b))))) (q (q (q (q (w 0x11bc34f8e530d79 0x3aac2374ec18dd6 0x3b043a4874b0d3e 0x1c3a75ecebd0cc2) (w 0xbc235bc7490d6e 0x27fc3174ec193fe 0x5f60be88b093ff 0x3af2761c1dd14ce)) (q (w 0x1c8475a46b78d6e 0x4470a82431692 0x1bb474f8017002a 0xc9c75f86b70dbe) (w 0x1c9470b46b79d7a 0x4c45748e15081a 0x106420e80171d3e 0x1b7c3874ebd8d6e))) (q (q (w 0x5f60c9817c9d7f 0x3af419686631d75 0x2b0430846b78d6e 0x1ca42148e169d77) (w 0xf0c34986a11d6a 0x35a275ec6b70792 0x2ba470a87211692 0xf2474f82450486)) (q (w 0xf0c00886b70786 0xf2400a86b70792 0xf0c00b86b70786 0xda6b4c6b70792) (w 0x35b2762c46f0ad2 0xc9c35b86bb0e0e 0x1ade75e8d69083a 0x255a6b4c091132d)))) (q (q (q (w 0x2eba75ec7250e42 0x4447e4baf84ca 0x216a763c015002e 0x20a764c209040a) (w 0x3b2e0e881cb00be 0x6260c481931149 0x21c2766c17f1155 0x3852767c1f503f2)) (q (w 0x9945834e15802e 0x2324090808d1da3 0x3b4e445886712aa 0x2ab61778aad09e5) (w 0x272a3b4c7691b55 0x1afa76ac94504ca 0x27c51b4ed78a5e 0x20d472e4a379caa))) (q (q (w 0x1b645e04835861e 0x2e0c37e8a730c5e 0x38aa5e0ca190eca 0xa941764e2b8562) (w 0x3b6e18784489db3 0x3b761d081f7088d 0x90a273c4e70d4d 0x51276fc12d026e)) (q (w 0x4c00683c5076e 0x3b8e04f8b069dc3 0x72c0e3807f0bd9 0x38160f88e049dcb) (w 0x3b9e186808d1605 0x2dce5b989e912dd 0xcd2774c2970669 0x3bae07080dd0532))))))) (q (q (q (q (q (q (w 0x3bb61e283cd11ed 0xf5a54cc21b1531 0x2340ee43d784ae 0x3bc63ec8cda9ddf) (w 0x210a1ffc3ff0805 0xaaa201c6dd1b0e 0x174c3f1405580aa 0x15417845d38bae)) (q (w 0x165460e405585da 0x1bf439d86ae983b 0x361e68c846e8e77 0x2c72518c58f1461) (w 0x63c3a94ef38152 0x3bde33f85049deb 0x1a5477cc4bf0d0d 0x3bf629686149df7))) (q (q (w 0x185430885e11c9d 0x1ae277fcc8b17fa 0x380a780cb990946 0x4943a94f038632) (w 0x3c1e28f8bfc9e0b 0x37f2784c6591c79 0x2a8c35886030d1a 0x3c2e3ea87d71626)) (q (w 0x3c364fb83e303b5 0x184a787c1a50c19 0x1c52788c6111736 0x198471a4f138b72) (w 0x3c5e36c8b4e9e2b 0x184430985af1c9d 0x3c6e36f874a9e33 0x18bc31984950ca5)))) (q (q (q (w 0x194e271846e892b 0x3b5a78ec6bd1622 0x62c77a4f1f8662 0x3c160918f049deb) (w 0x17fa790c2590929 0x2e8c30a4f238b2a 0x3c962f085e5034a 0x2e8a6f6c2651bd9)) (q (w 0x3c9e30986150bca 0x2cda794c69f08dd 0x186c6fc4f2b8dd6 0x39745d68a729e5b) (w 0xc0c1784bad84ca 0x264049875e9e5f 0x3cce372874a9e63 0x361a79ac6930d79))) (q (q (w 0x3c726c3c61b0dca 0x29841774f1d8ade 0xb4c16f86869e6f 0x1afc3518ca29e73) (w 0x14d468e46a38d7a 0x1d22351c6a31947 0x249268ec37306de 0x24963d08ebf095a)) (q (w 0x3afc78d84ad19a1 0x186c6814f3b8f42 0x361e34c8d869e7b 0x1bf4380855d0db9) (w 0x195c29d86be9e7f 0x32161cb8c849e83 0x18427a1c66508dd 0x8b478c4f459746))))) (q (q (q (q (w 0x1c6c38e89a29e33 0x25d438e89649e8f 0x3d2e1d188a89e93 0xd0a7a6c719134d) (w 0x17344d44c4f989e 0xc345a14f4f93c2 0x1d643c281949687 0x1e1653082f2832b)) (q (w 0x3c46274f5183be 0xc5422540f1847a 0x2f2a18ac39f047b 0x1f2c2044c4f8b1e) (w 0x1f2e0468a928813 0x3d3234ec69d0d0d 0x10c0b84f4d8e3a 0x1b3436789209ea7))) (q (q (w 0xb8416d8e669eab 0x1a76158869c9eaf 0x12a3e5c30d0f95 0x144c43b4f598962) (w 0x277a5b2cb6510da 0x3d6e7a689ab0e46 0x357a7aec17f17c9 0x3a044634f5f8132)) (q (w 0x2ccc1af88889d03 0x2ccc5bb888c86bf 0x2dde04f81de9667 0x1c4275bc0151d6d) (w 0x3be27b0c6ed078a 0xc3c4eb4ef98d32 0x1c8c39389d09ec7 0x3d9e65c86829ecb)))) (q (q (q (w 0x3b1e209840f1d8d 0x3da60498f0515c5 0xec41d684010495 0x3dae1878a5d0892) (w 0x3db6194832f0261 0x26ba7aec5cf1eb9 0x1c844cb4f6f8e4e 0x1c9c4c94f719326)) (q (w 0x24459849939316 0x142c79a4f73861a 0x21ec1d188649eeb 0x1124223830d1eef) (w 0x3dee64487909ef3 0x3952622c30f1889 0x30627becc451012 0x3952404ce551012))) (q (q (w 0x21ba274c51309d2 0x23827bfc87d0b9a 0x5fc4d24e779cee 0x2a9452e4f819172) (w 0xa142044aa59caa 0x3dea7c1c35d058a 0x17543f14f858d1a 0x1c9c4c04f878bb2)) (q (w 0xff43b14f8992f2 0x36aa7c5c4470fc6 0x3b043184f8d8f2a 0x3e3e38f89aa9d83) (w 0x1c527c8c28f0d75 0x14bc79a4f938caa 0x3e5e2e788ba9f2b 0x3d944d18721134d)))))) (q (q (q (q (q (w 0x3e6603e81cc9ecb 0x3e6e006800f0341 0x4c27cec04301b5 0x3c0d44f9f86da) (w 0x64c4974fa1801a 0x3e9603f81c89f47 0x3e627d3c6eb0e21 0x44c0b54fa98846)) (q (w 0x44c21081ca9f57 0x3e3e3958f8e9f5b 0x11ba248c49108f1 0x1dec0934faf817a) (w 0x1a6c2118e42824f 0x3ec63e78cf08ef7 0xe0a7d9c6990d0d 0x46c54947c18f82))) (q (q (w 0x3ede021816a9f6b 0x3ee6105821310b9 0x1d2a7ddc6170c65 0x3c8a7dec74909c6) (w 0x1b8c3884f238a22 0x27527e0c3c51f7f 0x3d1e7a389ab0e4e 0x3f0e2b7857702d9)) (q (w 0x3f164e787271349 0x3f1e4ed871d1349 0x26627a5cf4b1179 0x2bf27e4c9350746) (w 0x3f2e5fa86d9169e 0x3f3621184211c2d 0x540088017101d 0x22be10588ae9f9f)))) (q (q (q (w 0x267c47c89791485 0x26f44c18a429fa3 0x190463e4a43920a 0x3f4e149817298fb) (w 0x3d9a7eaca951159 0x4c27b3c46f0d32 0x7cc4564fd78826 0x3f6e1698eb69fb3)) (q (w 0x1ca44e84fdd8536 0x325a75ecebd12b6 0x3b0a64bc4b902fe 0x2344458809f03e6) (w 0x25727efc94f1316 0x3f864aa89591d4a 0x3f8e20e84191d3d 0x3f962e78ab11b55))) (q (q (w 0x274e4e987271351 0x3f9e4e287271341 0x257a7f4c71f12ad 0x23827f5c7290e36) (w 0x27c4644d0f9a1e 0x37844ac4fed929a 0x2ace7c78ab29bc3 0x24427f7c5131fc9)) (q (w 0x277a7f8ce170e3e 0x3fce39289df8e3e 0x3fcc4af871912b5 0x3fd638e886e9fe7) (w 0x21f27fbc71d1341 0x8444b74ff59fea 0x1cac4ad4ff9913a 0x7e44464ffb8e46))))) (q (q (q (q (w 0x1c944d34ffd83fe 0x22027ffcffb129e 0x222a800c1ff0422 0x227a801c8930e56) (w 0x23ea802c8930e46 0x401e00b80150022 0x40260fc81f310fd 0x402444082051149)) (q (w 0x3fbe04f8feea013 0x47a805c59912b9 0x83c42e411f876e 0x222a764cec910fe) (w 0x27c6d5500ba016 0x403e45f899b201b 0x40460fe820f1101 0x404442f81f910b5))) (q (q (w 0x262c048886ea023 0x404c18882f0a027 0x116a809c9a510de 0x385280ac225064a) (w 0x3fac7f45017882e 0x106c20b90069fd3 0x406e0988ae8a033 0x275280ec6931d19)) (q (w 0x7424eacfeb1fd2 0x106c03c82e508b2 0x3fae20d90149fd3 0x1ac20d8079039d) (w 0x11b42dd4fe99fd2 0x1ffe20d87fea02b 0x407e4cb851510f1 0x4086205822508b5)))) (q (q (q (w 0x38ee40185151c75 0x1214639856b19b9 0x4096242858aa047 0x394a813c2b90d15) (w 0x4475050298c9a 0x10746bc4ea1802a 0x2534395898a9af3 0x26a47f788bca057)) (q (w 0x25627f7c99913b2 0x12842dd502d97be 0x31aa2ddc5870b1a 0x12145254c6b8dbe) (w 0x38e671c894ea05f 0xcda818c4b308dd 0x1ffc22d503385be 0x5fc4a750358442))) (q (q (w 0x2d1281cc8ab206f 0x20c43594b458c86 0x18b6188862ca077 0x40f66028a0d1161) (w 0x116a53fca7f05dd 0x266281fc40b0442 0x21e2820c87b0122 0xb8c74b4d699ad2)) (q (w 0x139e17184e69d2f 0x37525b9c2e716e5 0x10547e64dd58266 0x194631286509f9b) (w 0x3c5274cc2571d31 0x87c77f4f1588d6 0x1f2e0fd87ca9dff 0x325a773c1fb1dcd)))))))))) (q (q (q (q (q (w 0xca43514c9783de 0x3d760f98f5c8d47 0x13ca7f2c1f31fc9 0xcc42c50438a2a) (w 0x396c4d248599982 0x411e16c8eb6a08b 0x21bc4d48b451349 0x1cac43750499342)) (q (w 0x7d4449504b90ce 0x2172826c8d110de 0x7bc6d5504f83ea 0x269c45d808d20a3) (w 0x2202829c8dd10f2 0x7b445f4c07980e 0x105c22d505591c2 0x301c0f6904ea0af))) (q (q (w 0x18442d78848a09f 0x2b0456b86129093 0x416607f86d695af 0x416e72d8a211465) (w 0x231630a88c502e9 0x28ae4ae8a2b12a1 0x32ba82ec1ed1165 0xbdc282505f88e2)) (q (w 0x7b445d42f78d0e 0x342c2375061913e 0x411682289a89a17 0x2682831cac10e99) (w 0x1b4a832c9550e56 0x419e6bc8e9f0262 0x26944c583111d39 0x2c4c395904b1352)))) (q (q (q (w 0x30a274ecec30f22 0x80442f478b8f16 0x301e8278c07114a 0x413e4a88729135d) (w 0x116a2f9c1fd0be5 0x11c462950698656 0x3a461218e90a0d7 0x232a836c3b3191d)) (q (w 0x9f2837cffd2002 0x83c43450718526 0x2524108888a841f 0x41d62ba86d4a0e7) (w 0x2f2a83bc4311565 0x3d4a399c7350e66 0x1a343a743bb8776 0x13d45778a6a9ea7))) (q (q (w 0x262a83cc513013e 0x112283dc9970e46 0xecc80147ad8f5a 0x1cac4b2507d991e) (w 0x1cac719507f9292 0x41fc832907d2016 0x4e421880b70856 0x1e4e3c986b2a103)) (q (w 0x40ac6c1c0a31b05 0x2bf43c9850b0a26 0x190c187862d2096 0x14746c1904aa107) (w 0x1a0a842cafd0a16 0x27d462986171a5e 0x130c23d908514d6 0x40aa535cafd08e2))))) (q (q (q (q (w 0x39ac2a68a6b20f2 0x161c2c584711ffe 0x419418790830b1e 0x10e405b842b20fe) (w 0x29ae83b84312102 0x34be0ff84391cd5 0x83c4465079a0fe 0x10ac83c8a6a841f)) (q (w 0x10ac83f4a6b8862 0x1cac47d50818862 0x3cc4178508391da 0x1004406824b0ed6) (w 0x38e445586011796 0x23ac4a589530bee 0x44410f816aa10b 0x17541538fd0a10f))) (q (q (w 0x22c41fb8cc70f5a 0x41c484390850e56 0xd34095839504b6 0x412c801908301ce) (w 0x146c05b8e6b1ffe 0xecc1d883ad0a32 0x323c3168793072e 0x2dc21c8643061e)) (q (w 0x3ffc6c9908281cf 0x10c483280e70b1e 0x4204697908114d6 0x163c2c340e78862) (w 0xa9e7ec88ca8257 0x39c2eac4312059 0x18b62a686d481cf 0x39a535c21f038d)))) (q (q (q (w 0x7fc45240e7886e 0x233a153c2a70416 0x235a697c96303fe 0x1f326c9c96b03fe) (w 0x41fa7ecc8f103fe 0x10c44ae507183fe 0x26a2840c9a90e56 0x4202842c95d0e56)) (q (w 0x1bc6bf40e781ce 0x420602180de9aff 0x11ba11ec3b10479 0x422e6f990899806) (w 0x384273dc34d1cf5 0x90c12882451692 0x13645cc508d848e 0x423e640850108d2))) (q (q (w 0x424623685212111 0xe52849c4311ff5 0x38f45878295053e 0x4e481450958d26) (w 0xecc32090031512 0x201450c86ff0df6 0x1d3436c85c70c02 0x2acc57e86930e92)) (w 0x2053 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,657604719695413264),(18,108210888601076362436526152),(27,14497235079),(32,65289410570967669760229511),(35,954875282531164297),(38,70427603630808318149271692),(42,747805852612901954708832616486),(43,827043686533867342118183862342),(91,1425454),(93,927837191354318991),(94,1139544310682984601),(115,9150666050926625734753),(120,282270278373146871828672757766),(121,534854176828936409132123234440),(132,703177750965524787600633831443),(143,1139547609419407541),(147,14462490561363849658374),(148,716156463526002742),(149,14094090329),(151,133055739748507),(152,98968060395688),(190,85765866643483),(193,1121528814205796553),(196,711654509138894875),(202,1825580289944514897476308764278790),(203,6715331001493094449206),(209,102265185861787),(210,123709286916303),(236,240188175866838093827227697166),(263,7084234350619175419937),(286,11806461178465904492561),(288,91819019944070),(289,94018043199622),(290,98416089710726),(291,124804368777350),(293,14905419600110310195234),(294,92918531571846),(295,95117554827398),(296,99515601338502),(300,194621209395299),(303,2089335797133173826439968242941962),(309,10847144907794660253702),(310,1058472916629209118),(313,118760544854183),(316,819750800968704134),(317,1035929631336022183),(318,1035923583082487942),(319,1035927981531652230),(323,212523165492200682788326650029407069528578917757329434),(339,864778000343506977),(341,10994736881380184383498),(342,1117024664621293736),(345,1080981022584717456),(347,1049465171511754958),(349,837765199746654346),(350,1053937981860438154),(351,130305752514731),(357,123708346933398),(363,1121524415823773900),(379,71335294263840300300902575),(389,13577348635934796931113),(394,11806208971389213605905),(412,1080969475564880016),(413,1013428677374107799),(417,11289920815357093109778),(424,837769598330101906),(425,1089971177462849682),(431,1116992773347090489),(432,9298240006267967611082),(442,1121523863249158325),(453,75264598474127207284015278),(476,1121530462130938039),(477,65288746528713412862705809),(478,1121521114201645228),(489,1116998273120780440),(490,11806208971939372072977),(491,1116998273120706712),(509,8671010170416454492330),(511,123617277192009961460531234),(513,20605407258874308076646580062158987298),(516,2515266397298923014271456770277404),(531,9039899997201130422428),(554,75264635255000071962632344),(562,29319845686869884500394006),(563,14942313105852063088706),(571,1468216364308684806),(572,1468229558448218118),(584,1468229559052197894),(586,891425031574052344718489354278),(606,12175328519691929477130),(616,13024374176027196907534),(617,4103505916690493054526937070523963172245274690),(627,138554573168781),(628,34155991763780352463994912),(641,936862535503716487),(657,63173938059685388611739663),(672,8265082710607321956496),(674,1080987069898670224),(675,1085497268139139241),(679,116012168577171),(680,121510196502728),(682,73148498561853053369696456),(726,9187573055923462873301),(732,136903761952921),(733,9150593983438795243670),(744,8892398125847945208020),(745,123315045737123898500644930),(746,16107626608),(749,1135030814645682332),(750,2515266406971510306941989988876316),(760,138553499295900),(761,12987016787981636984849),(765,1855518784363036704),(780,136355885244595),(782,15705358563),(783,16242229475),(784,16242262243),(785,29922832695026112912244742),(790,134156727787698),(795,1085494518957547689),(806,14027399318),(807,13282160193960348811304),(808,297137347494716228791800496162),(809,130306960687304),(822,1117020816128934038),(839,309519165923712737481087778833),(840,10067058759),(846,1058458625931436205),(849,1121528812594897041),(850,9335151511563211866284),(859,139104932995265),(864,9335174030106943537182),(866,1819518576525467666),(877,13872496542212319518776),(878,13724936101522781667380),(888,9335169527061367193780),(901,131957033476281),(905,1121530461661241528),(918,15053101673180065120314),(921,37783248837967956473675808),(925,7627097172625338603273428251639856),(926,1139543212648112304),(937,14351864145614343323654),(938,936862532081139847),(939,14499438098204019736582),(940,14647012050793696149510),(941,14315123789751604543522),(942,2312442300355490579888528234397714),(943,14942159955973048975366),(944,15089733908562725388294),(945,15089887040847405711394),(946,3449143),(947,3023169),(948,225319595993939682890541670414),(949,3547439),(951,3318025),(952,3318029),(953,3481873),(954,3514641),(955,3547409),(956,3318037),(957,9335174031210683146397),(959,3449113),(960,3514649),(961,3547417),(962,1292558934397468686),(963,3416349),(964,3547421),(965,13614052928362477994001),(969,34155991763778153507848224),(970,3547423),(971,14499591230488700059682),(972,14647165183078376472610),(973,14794739135668052885538),(974,3187043),(975,3187015),(976,1139547611231617208),(978,3186987),(979,3219755),(982,19647258394225192691089440),(984,3481903),(986,34155991687194967395319822),(988,3186995),(990,76473487400253687496032457),(991,1139534414675976345),(992,16624574905800796888285198),(995,3547447),(997,2398346971400487747601),(998,711649014735487006),(1004,3547457),(1005,3252579),(1006,626471110829865672536963514556),(1007,14647165200672710262850),(1008,936862535436583047),(1009,15052993570294320398402),(1010,3252585),(1013,3187019),(1016,36574286156377732552261664),(1018,3481935),(1019,3514703),(1021,3416411),(1023,869298643206905995),(1024,1035908187906162790),(1028,34156139369260889183739936),(1029,1089951383434608754),(1031,1080944184179867760),(1032,1053922586415644778),(1035,2941281),(1036,2941263),(1037,9187577559523492823249),(1040,2271889873848535090615370251567138),(1041,4316799350066922192914),(1045,127008089825415),(1046,1139543212648243401),(1047,1090000867430719627),(1050,299615645646426766220542205984),(1051,3579064710499651502097),(1058,34156139369260888915304480),(1060,1085491220019675289),(1061,1139540462862295211),(1064,1094498417932353582),(1065,7464483870335431241857682461565031),(1066,1044962121035997319),(1067,1914087023150120998),(1068,1089953582994808967),(1072,69823804961424090900816010),(1073,112163474890905),(1090,684627416971264024),(1091,1094493470600011923),(1107,7969714099905478418568),(1111,7600761173241754034209),(1121,1040447525755445386),(1122,4564077006535383658608659358941318),(1130,1085491218744606873),(1137,454634856505781752285016908601761049657410),(1138,1121528814205984976),(1140,819735405792378934),(1142,837749804301860922),(1144,864771402066083904),(1147,927840490828922958),(1149,80273610948698),(1150,1008886590141939808),(1151,837771247530205330),(1153,118761350127763),(1155,127008090218643),(1157,1139543211440201929),(1160,1135006073687965820),(1162,58337349238422802915295372),(1163,1139547609419653289),(1167,123709018439840),(1168,9187577560622870315190),(1169,1139547610023592096),(1170,76473745663680668939780273),(1173,123709823779017),(1174,118761350357193),(1225,15705161806),(1257,16644915320),(1258,16913350842),(1263,138554706378811),(1265,8264925050529462878257),(1266,13429788191944845393964),(1267,864786793550454801),(1268,864786795631353905),(1269,132506252443808),(1270,14832836817),(1271,113813011112078),(1272,1121528813870244045),(1273,11142049619144025038865),(1274,3383655),(1275,3383583),(1276,2629919),(1277,1445673074652561430),(1278,62871780463815627174445190),(1279,1364647868610920486),(1280,9150621011627119288416),(1281,9150621011629736509529),(1282,69518842983037269615321177),(1283,36574286156372784414244886),(1284,1292568831210160160),(1285,9150666047626010296409),(1286,10551947470165694996502),(1287,6420237140058287759494),(1288,1058459725644046478),(1289,932357836364963985),(1290,1950094376537817120),(1291,1292568830941724704),(1292,3449209),(1293,1445722007819452472),(1294,1445722008624889912),(1295,36574286156377732283760672),(1296,3088753),(1297,9150593986187708997784),(1298,1094503917638443206),(1299,14564294809),(1300,3383599),(1301,5030592235062102064729209459638304),(1302,299615645461932312132019552281),(1303,36574286124865180886564896),(1304,12987485162342346924063),(1305,13872496542763753201752),(1306,2892063),(1307,279803768724178316658479456278),(1308,74962367014719950362837190),(1309,132506990280809),(1310,8560329705972183711912),(1311,36574286196931022469922886),(1312,1589797059895279630),(1313,594245071879327059109264850984),(1314,3481959),(1315,118761216139399),(1316,119311240405195),(1317,977397681265098894),(1318,9187514500330804592840),(1319,116562259992721),(1320,133605830647955),(1321,76473708765686172778922184),(1322,2515288693821595256373964144181282),(1323,11142297321521979711530),(1324,9039999100585275711690),(1325,3023151),(1326,11806425149669892284448),(1327,1080949679992873053),(1328,2482463),(1329,112163474841735),(1330,1523819),(1331,10551947470165694996494),(1332,1008911880251637793),(1333,56825306493165181198278796),(1334,1094477525801844870),(1335,113812808974426),(1336,1013423728900579470),(1337,11437526296992653131814),(1338,9298276039463032791218),(1339,3023207),(1340,1139544862318362829),(1341,1085484072322023622),(1342,8892366588004559020166),(1343,14508844018487257410519054),(1344,10551974489564368805902),(1345,837771247731761298),(1346,139104596893867),(1347,1891538234929102862),(1348,1139543212648366288),(1349,1139543212648120490),(1350,127007485771918),(1351,136904768422041),(1352,1139547611231568050),(1353,19647258394216945615552526),(1354,851266649557827642),(1355,8486515700934635012296),(1356,1013424278857834649),(1357,1085491219751624864),(1358,1121530463808848073),(1359,9335137998014946812064),(1360,127558852821199),(1361,3514721),(1362,279803768724178326555694850080),(1363,1445708812874547232),(1364,29319845686888028388589597),(1365,1085491219751575712),(1366,24181431311148993462222862),(1367,15532703475857474396182),(1368,1292586425543950368),(1369,2064570),(1370,707150362641645626),(1371,1134987379708313724),(1372,1139534415280070816),(1373,127007553347786),(1374,123709823385753),(1375,1139534414675706009),(1376,139103322218696),(1377,1589806406616612896),(1378,9335065899184390094926),(1379,1445681871819423758),(1380,3383607),(1381,1445722008624758840),(1382,1400655221998616608),(1383,19647073926779507122053142),(1384,1292563332980850710),(1385,1292563883072208918),(1386,2547999),(1387,626472622208456084261025775776),(1388,1090003616613032137),(1389,3514655),(1390,8892344068353730928655),(1391,8265118726203019632697),(1392,1932097572630560800),(1393,14315123807345938333762),(1394,7084265876919165763648),(1395,1062978718233223343),(1396,1139547611231699122),(1397,1094504467595583658),(1398,19647258394225192422604814),(1399,3383631),(1400,279803768576604378913216659487),(1401,114363102470286),(1402,1139547611231748312),(1403,2744607),(1404,24181431293125797785845777),(1405,1139543210634641553),(1406,1917114),(1407,1139544312227045589),(1408,13208413754460270542886),(1409,19647110820264355939139598),(1410,851282596369686674),(1411,14508844000472858901004302),(1412,72846340956976084891861126),(1413,14295441555),(1414,132505111175335),(1415,9150670557827942449320),(1416,132505715417264),(1417,3481969),(1418,76473708765686172778963156),(1419,129206173802669),(1420,1135039063399211180),(1421,5030631863957386563715866889134251),(1422,1040445877024571527),(1423,133605831123130),(1424,9150666051479267909830),(1425,1116998273120780461),(1426,7084382987553988771984),(1427,1035927975893524519),(1428,65289669010057027776749704),(1429,2028448957264014187361744988487686),(1430,8560329695525748916314),(1431,13872496542762679066649),(1432,19647258394225192691040270),(1433,1116998270905163831),(1434,1058460275534569670),(1435,132505379938511),(1436,13872496542762075086873),(1437,13208332681418425950255),(1438,1400676115538296870),(1439,129207784038539),(1440,1661854653933207566),(1441,96718529974000387191210001),(1442,111225640025575111036100625),(1443,13872496541113814548536),(1444,1139543212648317098),(1445,139104597278781),(1446,7626978369070845925781767211909152),(1447,1139544862318485724),(1448,7084261359569871495198),(1449,1053956125748215946),(1450,19647258430258388293386262),(1451,139104060407989),(1452,139104060145781),(1453,139100838338669),(1454,1085481323139809415),(1455,139102986403949),(1456,1085497268072218825),(1457,11437445227251558137903),(1458,1080977169931051089),(1459,1693488158186602552),(1460,1085491220020134095),(1461,1139544860908855483),(1462,1139547609688088764),(1463,7416487435123968778406),(1464,1080959577744744497),(1465,1080969473349263407),(1466,136905573990505),(1467,10551893420373096783894),(1468,1040445877025054862),(1469,1013425378772484246),(1470,118761148981398),(1471,123708951306390),(1472,1013423729303707798),(1473,3449191),(1474,127007486197902),(1475,1013430876599091399),(1476,114363102093451),(1477,14094229639),(1478,121510599164104),(1479,121510129442966),(1480,132505044336841),(1481,14094508182),(1482,1035943376841785478),(1483,1049462423001170121),(1484,9150670557827942711496),(1485,139102785249468),(1486,15101272268),(1487,115462613680263),(1488,116562259968199),(1489,136904298930380),(1490,119311240364231),(1491,1697914241036337190),(1492,1121523315305160857),(1493,1013430876934234263),(1494,299615645646426766220475121711),(1495,31435871654542306642878486),(1496,136903694032953),(1497,7084382990303103352984),(1498,9187577558973267247304),(1499,1085491219147604166),(1500,1135043461982617789),(1501,136355885326525),(1502,58337054090517623562469515),(1503,132506252378321),(1504,8539496118570289373311757392994342),(1505,123709555318944),(1506,123709823721632),(1507,1139543212648243404),(1508,1121529913650503881),(1509,29319845722916825407553568),(1510,1121523315976560841),(1511,133605831188693),(1512,136905573867689),(1513,114363102478351),(1514,136905573990569),(1515,6715263390866586460175),(1516,12483739702),(1517,9335169527061300076717),(1518,16926990841650492131713038),(1519,16107044923),(1520,8154384215269987958920),(1521,1139544312226742453),(1522,29319845722898681519357974),(1523,1013430876196315281),(1524,127007620407462),(1525,1099011915513651410),(1526,139104597278893),(1527,16926990841650492131688462),(1528,11806479192865420607517),(1529,1085489020191482032),(1530,36574286084320138514333728),(1531,8855450584058294812829),(1532,109412682498185),(1533,1121528813870252208),(1534,123709622419609),(1535,1292586425275514912),(1536,29319698112917294823981070),(1537,76473708761179823231574216),(1538,10551803340134145040406),(1539,711654513233231905),(1540,127007687565462),(1541,62871780463815627778539664),(1542,900821639964467334),(1543,1139539913509298381),(1544,936862535235395729),(1545,29319698112943136233275424),(1546,1585381974309830688),(1547,139103322218713),(1548,13577312604388730871887),(1549,1085494518957400233),(1550,12987052816778052313120),(1551,1035925232752582790),(1552,8892375600151817486536),(1553,130306356682952),(1554,1121520016837714127),(1555,14497234967),(1556,10551893412126692425745),(1557,55616491349509745386070151),(1558,114363102478471),(1559,1085496718383489169),(1560,240188175867049786649616834577),(1561,123709823844433),(1562,2892087),(1563,34156139369260889183813712),(1564,1950088878576943126),(1565,1035946675645563080),(1566,554660008826812758685718421535),(1567,14093590599),(1568,1121523865061089449),(1569,130307229155533),(1570,111225344855148633803726895),(1571,9187577558973267321032),(1572,136904298954960),(1573,1062978719843991756),(1574,8855486620551492485288),(1575,65587804796810836253736992),(1576,2515308503280075497729613917339700),(1577,13208413754460270772294),(1578,1121523315976634537),(1579,9187577560622870356153),(1580,571983915489858026226276548746),(1581,1121529913046130869),(1582,1121530463808970968),(1583,1139547611231781084),(1584,1085496717980852429),(1585,1139544862318485692),(1586,1139544861982859464),(1587,62870046267194771252543623),(1588,34156139337730741036646417),(1589,76473745663680668939780263),(1590,74961665912330613857763511),(1591,9298276039463033012434),(1592,851278747542053002),(1593,127008090243279),(1594,1094503917571096746),(1595,96718234826095207838384153),(1596,133605831123122),(1597,24181431311140196295327758),(1598,1612416774937829414),(1599,1053969320358043852),(1600,1053956675907190982),(1601,9335151511563212128460),(1602,1589872377649922080),(1603,1094501717541298383),(1604,1914091971287842864),(1605,123708816728209),(1606,1053937981860438159),(1607,299615645461891771489036132384),(1608,596758433233301074223644999712),(1609,544759208448090440205664985228),(1610,102265051635847),(1611,34156102417216046910119953),(1612,1139540462862344379),(1613,4464548965583463874585),(1614,57126209611323005865492512),(1615,121510599155912),(1616,1292568831210225696),(1617,132505379938449),(1618,1139544860908806301),(1619,7626800096939443895885715120914528),(1620,851275998628765834),(1621,1115169303443433507736411460740919381498912774),(1622,76171292834334579537576138),(1623,14497136663),(1624,16711885004),(1625,8357145114802306061043868258205728),(1626,1053956675907190985),(1627,118760544723082),(1628,1058462474557808840),(1629,34155991687204313848217632),(1630,1139543212648267957),(1631,118761148563591),(1632,14094033031),(1633,76473708765677925569274061),(1634,1062978719844114637),(1635,29319845722916825340444701),(1636,136904701657289),(1637,8486497688185124520136),(1638,100957333674368742474727496),(1639,118761349963929),(1640,139103053611165),(1641,1139540461520126109),(1642,281390219126316311108330459184358956596295704282497058),(1643,9335169527061367455961),(1644,2150183023526277184971203076702218),(1645,11806353092076122865689),(1646,133055404212422),(1647,133056410878153),(1648,132506655146185),(1649,8892389116998885998797),(1650,127008090169494),(1651,8966180598543021744334),(1652,1094507216374653129),(1653,132506990485703),(1654,132506990485680),(1655,128655075008566),(1656,1441249191900151840),(1657,76171477315286115515269330),(1658,720663361889706126),(1659,1094504467595583690),(1660,626472924476854022259514900667),(1661,10551785325185745502233),(1662,133605831155925),(1663,139104530219221),(1664,1139544311555596466),(1665,1139544311555612853),(1666,62871706699349633019265160),(1667,8265069165717538734161),(1668,626455695291455442813162029200),(1669,1040450275407184076),(1670,1445708812874612768),(1671,9298167906338033598497),(1672,623996742166823858300951838766),(1673,113809520967815),(1674,851282595832750218),(1675,1504313881341321230),(1676,127008761258150),(1677,1067481768171782315),(1678,139104060121269),(1679,76473524293741835720483018),(1680,1139539913106604205),(1681,14093443095),(1682,127008089751687),(1683,1089975025887764626),(1684,118760745910407),(1685,116561924006023),(1686,1139543212648186057),(1687,7600923336364719194145),(1688,1445681871819456526),(1689,9335156015711722741959),(1690,9335110968169972957372),(1691,11806479192865622130720),(1692,1589806406348177440),(1693,1139544311555645621),(1694,11806479192865622065184),(1695,1139540462862344349),(1696,1139539913106481325),(1697,1139547609687875765),(1698,14462706746241732370438),(1699,1085495067505270953),(1700,1612416766616059942),(1701,1121529912375042229),(1702,1139540462862180509),(1703,123615100291544634567647238),(1704,1139547610493419733),(1705,9335174030111171870889),(1706,7084346957107501006992),(1707,117269494144196338226946082),(1708,136904298832075),(1709,9335137998015416770772),(1710,1932159145617358880),(1711,122407096840658888262115334),(1712,123709890822301),(1713,8670987639222433071242),(1714,1013428677374443677),(1715,1058459725644292241),(1716,8929151952371149299727),(1717,1121529911972421813),(1718,1139544862318100653),(1719,76473745663681218024734920),(1720,9335174029561080512725),(1721,76473745650164371560169672),(1722,819754099772031030),(1723,8707921672962181816519),(1724,1139544861915488429),(1725,1139540463198052540),(1726,133055404171465),(1727,114363102224523),(1728,1058470171206344843),(1729,1058460275534078091),(1730,1008927826257715356),(1731,76473598089726430331855014),(1732,1013430877001736352),(1733,1094503917571219669),(1734,819750800968704143),(1735,932356186829086859),(1736,1139544860908757171),(1737,8486367051903113371681),(1738,1044962122311000233),(1739,12281397278),(1740,1085496716772876464),(1741,1085497818096607449),(1742,8634008583232654786698),(1743,76472675500278829288685715),(1744,8117414157133615882380),(1745,139102986313901),(1746,12322934001327489499150),(1747,1121529913046163637),(1748,1085497266528559277),(1749,10551947455322220896270),(1750,114363102011527),(1751,1896072624640639014),(1752,1085481323207401670),(1753,1103514961828012178),(1754,9335169526511208620205),(1755,98416425255046),(1756,1139539913106628796),(1757,8966135548799832473746),(1758,1035943376841785487),(1759,1896081971361939512),(1760,16616688737389691836617105506075492358),(1761,87421308977242),(1762,8523413684433464967302),(1763,684600475714592801),(1764,117111881121927),(1765,65289853400915678741078166),(1766,1040445877024710791),(1767,8523413686082732408966),(1768,76171182131344440615600298),(1769,1040450824827379878),(1770,87421308977176),(1771,127008761307302),(1772,1612398074918617126),(1773,127007821758663),(1774,8523413689381267292294),(1775,9335151502765642449052),(1776,8855274904080005603375),(1777,11031603344631304355874),(1778,279794095952418218034696757270),(1779,119311173279886),(1780,15638012054),(1781,1445686270402904102),(1782,91277699765998297211592721),(1783,127008760782983),(1784,118759269515411),(1785,128656753631382),(1786,8486511180284925698087),(1787,8302030247448095752349),(1788,9335174031210683580598),(1789,129207784546474),(1790,139104060145757),(1791,927828394320977935),(1792,911186135677808726171221499951),(1793,13577312602188029493265),(1794,279794095989311702333623812110),(1795,62871706577752443885592712),(1796,9150670557278186635437),(1797,160949132097932079029763121166),(1798,1085496717980573866),(1799,7600923336362504347663),(1800,9298276039463032750258),(1801,16912728094),(1802,1089970077414260850),(1803,837768498281513018),(1804,1581110),(1805,138550679658550),(1806,9298086833846011830353),(1807,864790096045736000),(1808,36574286124867380446691360),(1809,1116998273120755879),(1810,1094503917571063974),(1811,1094503917638443174),(1812,1860043827621675046),(1813,1139539913509134509),(1814,1139539913509036205),(1815,9298172441827256565916),(1816,114912791191690),(1817,1116976276981891161),(1818,1085495068646342832),(1819,36574175471427282584936465),(1820,1008908581582118970),(1821,13023838208638473871374),(1822,1139543212648366256),(1823,8966153560996902494342),(1824,16912924726),(1825,1139547611231781052),(1826,138553297805468),(1827,134156727500947),(1828,36574175493945280184918033),(1829,7969939295830436675730),(1830,8855364996965891448886),(1831,123709286916241),(1832,1067481219825541326),(1833,1139540462124204220),(1834,12987016787981905813536),(1835,1013431425616298014),(1836,1094498969366208720),(1837,13577348635934797389872),(1838,111225640025577860217970735),(1839,134705611301043),(1840,65289410570967669760229521),(1841,16241639454),(1842,1094498967956816050),(1843,1121528814205984944),(1844,1139543210836074669),(1845,12483543070),(1846,1139547610761617589),(1847,15704768542),(1848,1139544860908757149),(1849,8892393620597372297385),(1850,1085491220020134100),(1851,1134993974026280990),(1852,1094503917571219657),(1853,133605830877331),(1854,7084252339176946802713),(1855,65288783476248604570755208),(1856,7600878300365559554063),(1857,819687571398582299),(1858,106115086639158),(1859,1616836251993292814),(1860,9150666051479267508390),(1861,9298276032309361516649),(1862,8707921672960638042284),(1863,73450951463264431780536494),(1864,623994324019996159026714984582),(1865,9150675058121249792105),(1866,711654513434615946),(1867,130302598029450),(1868,9335169527061702738093),(1869,123709890961565),(1870,2765619109921435176404034230243207136852303886),(1871,124806650757288),(1872,98967590600871),(1873,8929151952371149840465),(1874,13872496542763753201720),(1875,123615100178952994481725446),(1876,121510129402006),(1877,1139547609755197624),(1878,136903225057464),(1879,9187500971938058436776),(1880,616567892008974100318041473176),(1881,810742502202212376),(1882,1053941280395296874),(1883,98967590625448),(1884,8486430115490425069607),(1885,1139534415280013472),(1886,16242262202),(1887,1139547611231748280),(1888,31435871654537908059422734),(1889,10552240204141474078734),(1890,995414278596526215),(1891,9335061411529963667552),(1892,702645114417979425),(1893,544755279439118145865691332752),(1894,6862891406993494630427),(1895,1008885483583037465),(1896,255032272593907155633241767950),(1897,38219077798237607464932362195090923552),(1898,9150620988537844391975),(1899,1085495067438088337),(1900,1360181098931675174),(1901,11806425149670160719904),(1902,11806208974138932191257),(1903,94018513068170),(1904,9187311814154826997899),(1905,23878056036510077672480790),(1906,5111721881337825933207185560600721),(1907,2398328957001978265617),(1908,8855301948225745174700),(1909,4868293345967603203088656224075916),(1910,9187406391946964574286),(1911,10551749296938616569873),(1912,15975317252734481530905),(1913,1040445877024596103),(1914,117570471193471488694116358),(1915,8744815151213861757070),(1916,1139539912234213546),(1917,1085496716705767594),(1918,1013428677307007121),(1919,123705595469969),(1920,9150670557827942711495),(1921,13577312602188029632529),(1922,117570471175457090184601610),(1923,1013429227197423769),(1924,9335137998015349260457),(1925,794833976715789493584905240608),(1926,15237276345301798739990),(1927,1013430876934668495),(1928,1139534415548350624),(1929,1121523864255791257),(1930,1121528813467541680),(1931,1139543212648267893),(1932,123709823328401),(1933,1139547611231649980),(1934,1085489020795486384),(1935,1085495067438227601),(1936,59822521789457141373682874577469112358),(1937,12987052816778924777545),(1938,9187491980133442781341),(1939,1121520016233332893),(1940,1139543212782420168),(1941,9335174032310597722319),(1942,9335174031210683621558),(1943,1360184397399375886),(1944,122406174417886809864421391),(1945,1139544311153205436),(1946,1139543212648169648),(1947,1292559484488859662),(1948,129206173704365),(1949,9335174031207529119901),(1950,9335147005214604058805),(1951,931043344219167655751412285492),(1952,1085494517279621265),(1953,1085495617529675945),(1954,1121520017038999712),(1955,2064618),(1956,16913006656),(1957,9150404801458388541468),(1958,1982589),(1959,1135043453593067613),(1960,14206428078128464511811598),(1961,1139544860908814445),(1962,9187573052623585460403),(1963,1121528813870096557),(1964,1049431081818857606),(1965,2064626),(1966,3579078226246335963158),(1967,1002758937318736161087940681743),(1968,1139547609419391129),(1969,8929305058262517162031),(1970,1982698),(1971,9335110971468507898056),(1972,136126905203972540194504757103782497804303),(1973,67132504457827065467285634022837059613),(1974,1085466478256726161),(1975,128657893621851),(1976,133056612122702),(1977,23878683284360327426474001),(1978,1139543212647907409),(1979,9150404794861318774800),(1980,792356585258722879859044245536),(1981,1292595222710714416),(1982,279807093454708262015361998880),(1983,1134986277444886544),(1984,1080949679992332315),(1985,2515266397298923036788905084207132),(1986,1292663392767180848),(1987,123314123386407213708361757),(1988,1916995),(1989,29231147898225489307122973059942490050185186770973),(1990,15975290212992829071374),(1991,2064443),(1992,1085497268139008167),(1993,1121528813870317752),(1994,9335137998013738647697),(1995,8928926755895965884507),(1996,66497856833787026402918545),(1997,86871888846983),(1998,53198971783200660266270860),(1999,134702188298408),(2000,102265185853575),(2001,6863008500583537827867),(2002,66498483964537087903039633),(2003,1139547609419653304),(2004,76472675437228434505547921),(2005,55617266144289887205113992),(2006,76472675473257231524511897),(2007,9335146988170093240473),(2008,1855580357618237472),(2009,1139539912099971242),(2010,45639348037424201655902222),(2011,55616823422429918951276689),(2012,702640713217089569),(2013,1612413468081176614),(2014,139104597156028),(2015,1121529912375050421),(2016,1121529912375025817),(2017,8154420235271450837128),(2018,16108044400),(2019,16913399920),(2020,9150512902143969075257),(2021,42041723972162281333842889124239310880),(2022,1139514620849135674),(2023,1080962878159519856),(2024,27203930336646697224339496),(2025,65288783422209257534333078),(2026,7084400972808057208860),(2027,9334903784443024400552),(2028,58034269170230913495998497),(2029,98967926169768),(2030,128105185681579),(2031,708163969013848120574291427375),(2032,931005871798895159290219675704),(2033,1139535513248047272),(2034,3579078221848289452046),(2035,15705358438),(2036,584374196584054767858239045771),(2037,869295894763380881),(2038,7600896314764337471503),(2039,5030631855189906882460554528817183),(2040,1135009372759752872),(2041,16913416378),(2042,16912613392),(2043,15436062822),(2044,8855301930079440609313),(2045,16241868891),(2046,864774697848676383),(2047,1982650),(2048,711652310518341665),(2049,12483493912),(2050,16241590296),(2051,98967590600794),(2052,711654513232846881),(2053,9150422813660022513722),(2054,86441553765677612363145245),(2055,5801393130689613225708247631265823),(2056,711652313672720417),(2057,91282754745880577390796838),(2058,9150593986187239162008),(2059,73147133381172415805235314),(2060,869298643206905946),(2061,76473745663672969002844328),(2062,76473450479738993033724076),(2063,8929151952371149709393),(2064,7121285486749087408273),(2065,1103514965116649679),(2066,127008090218646),(2067,1058470170803527819),(2068,4888526236156626540554771082256416),(2069,13825949774),(2070,16107651184),(2071,1040450825162973326),(2072,70125667485965818562920584),(2073,8855504605810728960144),(2074,58337459990950886725853323),(2075,837701418608730139),(2076,837755296490446875),(2077,1855545175863590960),(2078,10552240204141474078742),(2079,7121285486749087408281),(2080,9150512881256066572303),(2081,12322861933837510909966),(2082,111230326070529735120338992),(2083,130304208887976),(2084,911198831170329051800814698543),(2085,12483428368),(2086,711652313672663073),(2087,128657894359136),(2088,10551947454772330766350),(2089,86447125038232174110588975),(2090,9297870667660967288857),(2091,7121271974300937879709),(2092,1094498966211584147),(2093,36574286196933771584536624),(2094,8264843959342521901081),(2095,14496096279),(2096,8928926776787827171359),(2097,1139540463197946044),(2098,15436562534),(2099,76473561196237180582133928),(2100,7121289990348245041297),(2101,13208765039629923311714),(2102,299615645461891771488432029721),(2103,864778000075071521),(2104,864793389546348575),(2105,7084387477404552478753),(2106,1094496219781808306),(2107,2064567),(2108,864793395318235169),(2109,16242032718),(2110,3772904556625328925880093459734560),(2111,12886425664),(2112,62870636635067122243977356),(2113,102264380407942),(2114,16644522104),(2115,55616380669045303061651592),(2116,76473708761179823500034248),(2117,5132063720829772909827384875278486),(2118,74962367019223544285446278),(2119,74962293200719307437891782),(2120,76473708761179823164465352),(2121,16241844315),(2122,5132063720829809803299587362259094)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x94c29a8faf0849 0x2c3c676904b04aa 0x400c181830d0d7a 0x1a4c83f8c9b1796) (w 0x3ebe1f88ab315fa 0x4e41ca8c1f2129 0x40748018e5f183f 0x3f2c21183970766)) (q (w 0x3ebc2e38e39169e 0x41fc2fb902907e2 0x10dc05b872b0856 0x38e60738ab315fa) (w 0x162c2a68a7d1e01 0x402c095c1390256 0x2bf43498e390b1e 0x1cac84984311566))) (q (q (w 0x10c47ff4e3981ce 0x326c2e38fca9e03 0xb5480e50938766 0xe5c60f50959692) (w 0x2d3c7e590031cbe 0xfc484a85c72126 0x10ac4b290291f5e 0x2acc57e8437016e)) (q (w 0x4ac7194c1f81ce 0x2bf43498c1f0b1e 0x38e478084311566 0xdb46c8412b81ce) (w 0x12842528170983f 0x199402384b2894b 0x38e62188afc9b23 0x216a72fc4fb0989)))) (q (q (q (w 0x25d27e5c2130422 0x41c473550298e3a 0x424e2978d82a0e3 0x425e8448de91511) (w 0x10c421590790255 0x41e65e785ec8257 0x21a284cc56708dd 0x3ee67dc88ad0412)) (q (w 0x2fb65f684250e95 0xaea5afcb5f1cb5 0x216284dc6871e72 0x1a646324859801e) (w 0x1b94316509d88d2 0x427e03485068c5b 0x2dea623c6e1188d 0x428628f81a50a9a))) (q (q (w 0x168c6b881a51891 0x2dfc2a78b7aa147 0x2dee2b6816c8a9f 0x2b1a852c2b50665) (w 0x375a853ca5d061e 0x12144838cb7048e 0x42ae25f8b9ca153 0x42ac55d8d9b1731)) (q (w 0x335a6cdcb690b42 0x130c85450ab89b2 0x20d2856ca471576 0xac13c50af8d1a) (w 0x18f42598b0d05f2 0x31fa17cc6570d7e 0xd82858cabb09ae 0x42ce5e78c6f0aa2))))) (q (q (q (q (w 0x391285acd7f0575 0x42de111815d0f42 0x1d4a85cc26514e5 0x21720c0c181030a) (w 0x271a0c2c203041a 0x227285cc9412172 0x3a4285dc877041a 0x9347444e91849e)) (q (w 0x91c6e690bd8482 0x7946f44dcd9b9a 0x3a461238e90a17f 0x37407182dd0109) (w 0xb7685c8926810b 0x1c445ea8bb30da5 0x430633d8500924f 0x219c4a68f0312b1))) (q (q (w 0x21947818940a187 0xb4c85250c5926a 0x1af434286b90536 0x431e10d8610a14b) (w 0x2e7455c50c98b4a 0x433624f8584a197 0x90a867c5a30c21 0x139c34350d18572)) (q (w 0x434e2b48cce89cf 0x5b40b983710231 0x435e3498c4aa1ab 0x436644582031155) (w 0x24c286dcb331261 0x232c707896b1da2 0xcc017858aa1bb 0x7ec0f8885ca1bf)))) (q (q (q (w 0x225476788d290bb 0x34bc4c64ecfa022 0x26bc0ff896c9a5f 0x43860ff8964a023) (w 0x26344b1821310d9 0x21bc1098964a1c7 0x438687088d0a1cb 0x22c2808d01111b1)) (q (w 0x232a873c8d103e2 0x43a6456888d03da 0x259243fc1f710fd 0x4fc6db4dc79b8e) (w 0x358410b8aaaa1d7 0x138c5e785f4a1db 0x3552877cce70c36 0x2e6434386bd0cc6))) (q (q (w 0x87462184d719c6 0x15a471785f50c12 0x10ec72290ef1876 0x4844fd50f1885e) (w 0x11ac2f649fb9dba 0x38ec30150f388d2 0x21c271dc5150122 0x3f2e7e58895041a)) (q (w 0x41e287ad0e11339 0x41e6673861b09c6 0x43de28a8ab11851 0x401a87cc437126d) (w 0x2fca87dc32f0652 0x138c5cc4bf389ba 0x3ce45f950fd89ba 0x3efc74f50ff89ae)))))) (q (q (q (q (q (w 0x1a0c196832708b2 0x17b222cc4e317e6 0x198c6204fbfa1fa 0x440630b8c529883) (w 0xd42881c5390c29 0xb5c38651058aa6 0x23fa16bc5e10bca 0x18d436848ff81fa)) (q (w 0x48451b51078e1a 0xf0c882510983f2 0xee438886d10da6 0x44161148f268773) (w 0x319a883d1070b09 0x89c8814c67a1be 0x21fe0f8887ea217 0x1a1a886c43b016d))) (q (q (w 0x144c4d2510f8576 0x127c43151119316 0x9cc17c51139532 0xbe632b84810c7a) (w 0x445629c822d0c29 0x234a88bc48314c5 0xa9c4b388b303e2 0x36ec07e86d6854f)) (q (w 0xf6457e51198b0e 0x447656981daa237 0x23ea453c111114d 0x10e46e7511f80ee) (w 0x138c67f843b08de 0x373e673861b1056 0x42fe54f90bf1ab5 0x17ba890c8431e7d)))) (q (q (q (w 0x339c30d84e319fe 0x185410e904aa247 0xecc65d850b0a2e 0x2dc4498643061e) (w 0x10ec88989a1134a 0x262c1ec8dcf217e 0x3e3c2ef85e31582 0x24dc1d1911ca24b)) (q (w 0x162c12d82730236 0x26a430d84811a32 0x27dc614904aa24f 0x111c80187cf222a) (w 0x44a61ec83a313f6 0xc0c08d809f1525 0x10dc39e8de9016e 0x4454801512b9ab6))) (q (q (w 0x6c4380904b0292 0x1e1c50c8c29207a 0x1f3c3e887d313ee 0x5f41fb83d9088e) (w 0x145c2388af88293 0x445409c904b0b16 0x190c0a483b32006 0x44a449b912b134a)) (q (w 0x23440be91271342 0x179c45883f7224a 0x25944ce8ac10bbe 0x171c395898b1352) (w 0x52688d8f8f07b2 0x269257cc4691b09 0x4cc55190971caa 0x326c22388930fae))))) (q (q (q (q (w 0x22c449b83f70746 0x1cac4c589a912ca 0x17bc26e85c70872 0x448c57c8c3b0ad2) (w 0x5242fb8f8f2236 0x21c01f8be09b0b 0x1e542c58ec3091a 0x119440683030236)) (q (w 0x144c72a864309d2 0x412c4499089134a 0xfdc0be90f71936 0x259445889a111a2) (w 0x3614395898b1352 0x30ec2b485ef09ba 0xf642e3912315f2 0x5242fb911b1f1e))) (q (q (w 0x2c8c77480e49937 0x3eba6c2c1730386 0x1f7405b88631c66 0x1a4c21d8d2d19d6) (w 0x2a948864faf9352 0x26a41d18faf134a 0x41fc395902b17b2 0x171c6e78cd10872)) (q (w 0x17ac0a4911b07b2 0x24da7d7cf8f1936 0x9cc406811b1872 0x395419e858b04b6) (w 0x269436984811a32 0x1a4c39f898b19a2 0x171c673861b0e56 0x144c46d4c399f1e)))) (q (q (q (w 0x23c8255125919e 0x108408d90fb1526 0x1f74181858b07e2 0x1a4c696873d19d6) (w 0xeb43ad51279316 0x11941ef8ef5088e 0x11c423a858b0236 0x1a34625861718a6)) (q (w 0x2c4c18b83130d5a 0x201c27487d913ea 0x3954321880d1006 0x234489389a50a26) (w 0x262c4d489651342 0x1cac4bc899f11f2 0x17ac1ec85c719a2 0x326c7d78c391f1e))) (q (q (w 0x34a20a4d11b0292 0x9542124c398286 0x43f42b485ee9937 0x21ba694cac11876) (w 0x18544588e4f040e 0x25944ce85df0bce 0x3e3c0a481eb0e56 0x259410588b09deb)) (q (w 0x3bd40a4872b1f5f 0x5d47e5820ea24f 0x3a7c14b8299065e 0x1f7421081c50846) (w 0x312c2378d2d0e7a 0x17ac2fb81eb0d26 0x11473f41c58bd2 0x289414a8e230262))))))) (q (q (q (q (q (q (w 0x1cfc3698a6920de 0x373c240863f0d36 0x17dc0f58ce70c36 0x19346c2816c9b9f) (w 0x4cc022843b0872 0x1cac6e390e521c2 0x3bd489381c519a2 0x5240f5911b1f1e)) (q (w 0x13b627691008293 0x42dc3698389124d 0x12a46f4861d1246 0x1c343d08ac10cb6) (w 0x1b7c62b43898dbe 0xfdc6508c049b0b 0x1cac4b288b111a2 0x248c08d81eb03ca))) (q (q (w 0x1c3456084a91bd2 0x30163d083970dbe 0x15441b78b170849 0xf646028af91bbe) (w 0x30162b487a10dbe 0x259c4d88d071975 0x41fc65d8bde9c47 0x2f7e1ec8e2316ca)) (q (w 0x83e7e5820f12cd 0x71c03b8b7317be 0x91c21083710332 0x2dc0f28df9079e) (w 0x10ec4318141027e 0x26725efc553072e 0xf7c2234ef58e56 0x3954232880d0fb2)))) (q (q (q (w 0x25944d288d10a26 0xe5c77a872b1316 0x1dec74f50e58236 0x41bc1e283bf1bf2) (w 0x37a45ef90e51dea 0x17ac66886610946 0x361415b8c050bce 0x2f543d085c72236)) (q (w 0x52436f870d0c82 0x1d9c70041499f1e 0x10bc0a4476794ba 0x2a7c229873c97bf) (w 0x30163498ce71a52 0x339c6028af91a51 0xd46e24c058d26 0x186c2408d190b16))) (q (q (w 0x21bc0f78e9c9a53 0x262c04f88b107b2 0x380611891029b0b 0x1cac4688d851341) (w 0x2b045ef8d291c02 0x446c602842d016e 0x404a5efcf8f0292 0x2ac252dd04914b6)) (q (w 0x10bc4688fdf03e6 0x267445889a50a26 0x30145ef872b1316 0x446c21680b70b8e) (w 0x2ac61ec8f8f0292 0x1a4c3ee8d2d08dd 0x144c7438c5297bf 0x269446889a1013e))))) (q (q (q (q (w 0x1cac4c589a9133a 0x44642388617085e 0x2f7c1ec80b70b0a 0x107c2378d290bce) (w 0x10b455885eb0bd2 0x361688d8f8f0292 0x27d434688311831 0x185c364862f0e92)) (q (w 0xd445418e7e9d0f 0x1b4c39f87dc9d3b 0x8840228e871d3a 0x994321889314b6) (w 0x234449b89a12212 0x262c4d4899d134a 0x36142a9842f0e56 0x107c5ef846f1a52))) (q (q (w 0x2ac42f385eb0bd2 0x446c21680b70b8e 0x10ac1ec8f8f0292 0x48488e47dd8292) (w 0x2ac67298b9894b7 0x18d423785690b09 0x390c30e84e30cb6 0xf0c74f8fe31af2)) (q (w 0x1e843868bd50772 0xf640a487dd0dbe 0x22bc4b141499f1e 0x2be489190fc8773) (w 0x305c2f78afd0fbb 0x3e3c0a4856f07b2 0x17ac5e38afc915f 0x5247c783d9115e)))) (q (q (q (w 0x111c1d190f8915f 0xc3c40680b70fb2 0x82c1fb8cc70c02 0x25944ce88b1134a) (w 0x171c60b872b1352 0x22bc0a4858f1f1e 0x268473c8afc87ef 0x371c44983b3145a)) (q (w 0x26946688a270a26 0x262c4d48965133a 0xfdc2f385eb0e56 0x5247c783d9115e) (w 0x22be1af844a87ef 0x331e5e385eb0fb9 0x17bc4d084c919a9 0x23e44cf872f2246))) (q (q (w 0x28644038b130ce2 0x262c28985ff100a 0x30da66ac99d0b8e 0x26843218a3316b6) (w 0x335420f8cd11cf2 0x144c2ff88051432 0x267488d8cc7134a 0x1cac4c589a9182e)) (q (w 0x163c7c785c707ee 0x3fe21fbc1490ade 0x18042ff83b90a26 0x17bc26e8f1c8773) (w 0x22c41028bcb0606 0xfc44ce85c70b1e 0x3e3c36f856f1bbe 0xfdc2d588930b46)))))) (q (q (q (q (q (w 0x43e2519c9650292 0x1f6405b8cdb0742 0x2f2c4d2880d061e 0x163c4b28a330772) (w 0x224c458820507e2 0x377c395899d0b56 0x171c7c786df0ade 0x28ce0a483f70b46)) (q (w 0x42c23a81810361 0x20a43f5879900ae 0x13a416689e5104e 0x2bbc58986411832) (w 0x200c4038ebf0f12 0x395414083c9101a 0x10644d290070a26 0x81451986b71af2))) (q (q (w 0x267444988b11342 0x25e44cf88f91316 0x377c26483f10e56 0x1cbc2e391230bde) (w 0x3e3c36f85a30ade 0x19c40a483f70b56 0xfdc2d38cd12236 0x229202bcf8f0292)) (q (w 0x43a443f88810406 0x43f45ce8cca8293 0xfde2b48a968303 0xecc23ac5171975) (w 0x86c10e88a31fea 0x13b4359487f83d6 0x2e0c58986890b8a 0x1e3c3c882a50ff6)))) (q (q (q (w 0x27c8078a7f0f1a 0xc3c43f8e5702fe 0x27844ba89cd1d16 0x1c747e3899b117e) (w 0x7ac3038c3b0a96 0x2b9c42881810b8e 0x17d427184d71566 0x17c47a390ef07ee)) (q (w 0xfdc71784ed9c8a 0x3d1c72285f121de 0x169483688a28a97 0x25d44e68e2f0b1e) (w 0x60438e8fc713c2 0x135c5598ae710a2 0x43bc1fb85f509c6 0x13b472285f11e8e))) (q (q (w 0x5242d2854a89db 0x17c455984ed086a 0x7c421a88d089db 0x8b41d988928a97) (w 0x3c0c398886f0dfa 0x1f5450c8b131cb6 0x190c0f58edb0fa6 0x163c7174689861e)) (q (w 0x2c4c72d87310df6 0x3b6c3e987d51432 0x214418786890a96 0x190c27184d715ce) (w 0xfdc4d089a50bea 0x10147a390ef0302 0x253c4d488b112ca 0x15c276898b1356))))) (q (q (q (q (w 0x2aca276c5f11c8a 0x13b6276854b8852 0x237c4a2817f19f5 0x40ea344c8a1117a) (w 0x21bc51485170622 0x1fee4d2898b2026 0x27c43fc17f14fd 0x1c744cd88bf11c2)) (q (w 0x28ce1328aec917f 0x234449b8405013e 0x26ac45889651342 0x21441de88bf1316) (w 0xc0c79c82f50e22 0x1a0c5f982a50d92 0x154487884590d0e 0x7ac2fa84e3149a))) (q (q (w 0x3d1c87783f71c5e 0x17c427685a31c8a 0x21cc1328864877b 0xef452c8bb488b3) (w 0xfdc2a885f509c6 0x168c7a390ef149a 0xef672285f109da 0x30c21fbc4b91c75)) (q (w 0x240c72544b98a2a 0x17c62b4907489db 0x258c4b683f710d1 0x11bc2b48ea887ef) (w 0xe5c08d8ee68beb 0x240e0ce8246917f 0x342c3648cc91ac1 0x17842f285a305ae)))) (q (q (q (w 0x259c56f8e2285af 0x122c13a863e949b 0x2a5e15e83ee94b3 0x84456fcd0d18ed) (w 0x258c4ca89351122 0x67c4814b5b931a 0x30c6148863c9207 0xfda61bc30f09d1)) (q (w 0x216a1fbc6031586 0x12e2561c8650242 0xf1c81f44b983fa 0x15a42b78c3a9993) (w 0x138c26b8ae69997 0x33562198ab295cf 0xc3413281211dc5 0x27344a388e11146))) (q (q (w 0x1c747fa899b12ea 0x2dc0f58223044e 0x10a421a8d291556 0x3d1c2188e9b1ac2) (w 0x336e1de8cd51566 0x186c8598e9b1a51 0x2f061d18bc09a17 0xbc404f843511c1)) (q (w 0xc3c1328bc10f5e 0x27344a389e11d16 0x1c747e3899b12ea 0x336c6858ab3016e) (w 0x10a41de8f4719aa 0x336e55984311566 0x41e48798ccb1f7d 0x13a2685cf4719b6)))))))) (q (q (q (q (q (q (q (w 0x23841878e8b03fe 0x3f1c4cd8975136e 0x2acc2e384350e3a 0x336c6858f4720f2) (w 0x2acc2148cd5016e 0x89c34b8b2499ab 0x2aac0c18f150e2a 0x30a20c1cbbf0cc2)) (q (w 0x13cc7fa85c303f6 0x228a592c50b1c9e 0x3c9c0f5822318ee 0x2b6c3fb87cf164a) (w 0x27c17887b31452 0x251c470830f04ca 0x3f1c4cd8975139a 0x2dc0c184350e3a))) (q (q (w 0x358416b85e11e8e 0x2acc21983bd0b46 0x41dc559842919aa 0x1a1c1818ed8964b) (w 0x336e26b84e317e6 0x27344a3826513fe 0x1a0c32086170e3a 0x135c27184dd0d72)) (q (w 0x342e2f68ae7016e 0x34364e382651281 0x361661d86c91769 0x371e10883a11549) (w 0x228c2d58d8506c1 0x25d44db89471b8e 0x342c38e8fc71336 0x2dc26b8cd50b8e)))) (q (q (q (w 0x332c2f68ab315ce 0x3d1c59290f320f2 0x2f5475843618a96 0x152e2b485751ad6) (w 0xd82592c5751769 0x4847734361a0ee 0x89c468889310de 0x358455590ed0446)) (q (w 0x190c88587fa99ab 0x26841328cd5134a 0x35842198d29123a 0x253c7a383bd1d36) (w 0x24dc4b283a300ae 0x438455247fb86c2 0x43f421a891d134a 0x171c66585ed15ce))) (q (q (w 0x259402b894f1316 0x26747a3907921e6 0x25941d187fb06c2 0x10a41b089a9126e) (w 0x1fee1b08057129e 0x3ab432688bf10dd 0x31dc44948bf9c9e 0x22fc79381eb0446)) (q (w 0x27c1788a290f9e 0x10d44d288d1061e 0x268448e818304ca 0x168c16b8d610866) (w 0x262c7a383bd0bc2 0x1fec49b8057129e 0x36ba0c1c36112ca 0x1ae43d786170c82))))) (q (q (q (q (w 0x138c26e8cdb0d06 0x1cdc57642d789ae 0x2344870809f1efa 0xef64b2830f086a) (w 0x9941de82d71349 0x253c2e38ae7123a 0xb5c66585ec85af 0x43cc83c899d1342)) (q (w 0x26ac4c58f470306 0x10a41b0893700ae 0x10c402b8361129e 0x60e1b08057129e) (w 0x162c12d811b2239 0xb5e30d84811a32 0x46c549808f10cd 0x425c1f883030646))) (q (q (w 0x25345df8bdf0e7a 0x44821b0c43b1192 0xff450c82610ec6 0x9863c7911d0802) (w 0xe8c67d812113f6 0x1e2c86143bd83e2 0xef4445911510ce 0x25541b089590c86)) (q (w 0x23240bf81f105ae 0x23ac39786c30876 0xe8c4a9894d129e 0x42fc21e42d792ba) (w 0x430c88a90d886c3 0x2f043e988330896 0xd844ac8643061e 0x2dc694895504ca)))) (q (q (q (w 0x24bc4ae83a305ae 0x3ec216bc9491156 0x33ec74b80df13ee 0x390c77090df02fe) (w 0xf3c0a282331192 0x42dc44581e508aa 0xadc491855303d6 0xe5c6f484b10952)) (q (w 0x2f243d08bd10e1a 0x253c4a482d70dbe 0x2b042ef85e3125e 0x2bf42f388ab182e) (w 0x380a16bc0570306 0x25646f086431682 0x219c048895d180a 0x10b405b8057129a))) (q (q (w 0x35e475743618306 0x1b7c6fc87a117a2 0x34a44aa826506c2 0xb5c2168e01016e) (w 0x179c5608c1715fa 0xb5e02b892f0306 0x20341f883a11de1 0x16ac3008ddf1116)) (q (w 0x82c2e3858f0ade 0x253a1b0c9511156 0x178602b89570e4e 0x16442ca87d91f15) (w 0x28ac4068313062e 0x25643218e5509d2 0x23ac2e384c90fba 0x25744a58953129a)))))) (q (q (q (q (q (w 0x25544a888ab0416 0x17b602b81832246 0x448c2f68ccb0bdd 0x2bf416b818315f2) (w 0x257449789490746 0x190440445ed80ae 0x1a346e78a2512b2 0x339c73c848119d2)) (q (w 0x15c668894d0b8e 0x402c5e547378306 0x7141f8830310c6 0x1a4c5ef873d19d6) (w 0x17a42f589490b8e 0x1e2e0c1805719a2 0xc3c3598bc11065 0x256428987fb8c86))) (q (q (w 0x10ec05b82650f16 0x25544a4895d129a 0x3f323c5c0570e6e 0x2f7c39e843d0642) (w 0x3f841b1840890c7 0x1f6450c8447117f 0x20344028313062e 0x25643218e5509d2)) (q (w 0x1cbc46481ff10c6 0xe8c4a9894d11d6 0x6ac4ae892f1292 0x41cc83e486392aa) (w 0x163c6638a2712b2 0x218c21d878b016e 0x25244ae892f0b8e 0x60c2f58cd10bd2)))) (q (q (q (w 0x2bf42f6873712aa 0x17b602b82d712a2 0x10bc4648fed1fc9 0x2dc3ee89590a26) (w 0x253c665842d0bde 0x22ac57c8951129a 0x2bf402b81832246 0x34a23c5c5ed05ae)) (q (w 0x46c26848639cf2 0x13462898a371caa 0x1944abc159038d 0x116c07280db0c9a) (w 0x23b403b87b50606 0x7f44338045114e 0x8842d4911709a2 0x23247f691091116))) (q (q (w 0x25541328643085e 0x2dc4ac851310c6 0x25342e3842d17be 0x25444ae8afd125e) (w 0x33442f485eb05ae 0x17b43c5841f00ae 0x357479a45ed8306 0x109422382db0fae)) (q (w 0x1a4c7218d1d07e2 0x82c3d08bb5072e 0x171c57c88ab06c2 0xd864a486df12a2) (w 0x1a34839880912b1 0x34741e286410cc2 0x2f4474f87a10e1a 0x17ac668877b1962))))) (q (q (q (q (w 0x254449785c706c2 0xd867968df90dbe 0x1e640c3810b0361 0x9a441388290ea6) (w 0x211431782cd13ca 0xf2475f864109d2 0x1e244fa81090502 0x200c1f88fe3040a)) (q (w 0x377c44584c9101a 0x15bc2d58cb10bfe 0x2be44558bb50b1e 0x253c475872f0b8e) (w 0x185c36f894b12a6 0x1adc4ac851312aa 0xf0c833410992a2 0x334420f8bd11e76))) (q (q (w 0x37e479683610212 0x2bf433885ed0dbe 0x15c4a6892f05ae 0x2efc17c41098306) (w 0x61e2ef8ac1182e 0x21d2134c7271389 0xb363e98b430e4e 0xb5e1868ac71685)) (q (w 0x236444d817f14b5 0x9a41328727116e 0x1b4c69982ca85f3 0x29cc1c0833d0236) (w 0x9a416682650eca 0x10cc05b82f9222a 0xe8c55581eb0c3a 0xbe65698b76859b)))) (q (q (q (w 0x224c88a82d710dd 0x27c13282f90242 0xe8c16688d11342 0x2aac0f58433016e) (w 0xb5e393896c859b 0xb344e9436192ca 0x2b044c9843506c2 0x60c0848187182e)) (q (w 0xb366778936830f 0x38144e74187830e 0x38144d243c3916e 0x27c1e187271162) (w 0x10d41b08e6f0746 0x162c08d8433016e 0x2b0460b89d30902 0x60c08481871326))) (q (q (w 0x87430a43c3859a 0xc6423a45ed8a72 0x226c88a88750bff 0x7c40bf8643077a) (w 0x22dc46c89c5139e 0xe8c39389011376 0x1e264e982d70d86 0x1e2e04783191605)) (q (w 0x2c4c62986731cb5 0x1f3c3ea84ef13ea 0xe8c4578cbb1606 0x36fc3c744ef8c86) (w 0x4845ee81df1046 0x20263bf87d28ce7 0xff40858447029e 0x1d4c3b6875b0076))))))) (q (q (q (q (q (q (w 0xc4c18b86730136 0x5e40bd878b09de 0x267c4498121077a 0x190c0f883a311f2) (w 0x17fc437403b9352 0x7c4321803b222a 0x23444d089a50746 0x22c44d189a912ca)) (q (w 0x15c36184350f12 0x61c7c481090e5e 0x2b042478c171326 0xee16681830786) (w 0x1d82085c4331235 0x1f8c04a809b0246 0x16442ca8dab03b6 0x23644d789f702fe))) (q (q (w 0x1c9c3e789011376 0x2fcc64883030896 0xe8c26484dd09c6 0x4940918caa8137) (w 0x76c6d58f230c06 0x1f3c3eb89f71546 0x27c7f2414f82fe 0x1afc3db850b0636)) (q (w 0x3ad414086590f32 0xfc420083fd1ada 0x3db40a7844b088e 0x26bc0bf90f710ea) (w 0x1c9c48089bb11b2 0x155c2ba862d068e 0x10d4354809b0bde 0x26e1d185c71f12)))) (q (q (q (w 0x274c04d8727116d 0x60c21a82a705ae 0x26e4c9803b0212 0xd5428a90fb10dd) (w 0x28645518f3f0c06 0x119c3e987d71082 0x19042ca85910896 0x2fcc35c8c910606)) (q (w 0x171c26484dd09c6 0xdfa0a7c99f12f2 0xe8c3e78ac9184e 0x3cfa0bcc33d1352) (w 0x20142ca8a190c9e 0x142c36e8603145e 0x1d8c35f88251086 0x35b480382810cb2))) (q (q (w 0xc0c1f8840107fa 0xd1c0bc844b088e 0x15a42ba862d0ade 0xe8c0a785ef0aae) (w 0x22c44d48965133a 0x264c04d899f11f2 0x171c3548435054e 0x4240c1872f0d86)) (q (w 0x42204dc62b0076 0xff43ad414f886a 0x112c2238313062e 0x203404a87d91e0a) (w 0x144c72a84651fca 0x22dc46c89cf02fe 0x3dbc39389011376 0xa9c16b89d30746))))) (q (q (q (q (w 0x10cc48e41799f12 0x26944ce83a3154a 0x5e415389a912ca 0x171c04d814f1326) (w 0x26e166803b0212 0x25c07785911655 0xe043248601013a 0x2f0455182f114e6)) (q (w 0x1f4c3eb8a291592 0xe8c132844b0f9e 0x22dc105896c812f 0x137457c9088813b) (w 0x26c30e8cff0bde 0x5e20bdc03b0306 0x16447e84179886a 0x111c38083fd0b2a))) (q (q (w 0xc4c18b87d91432 0x3954274880d100a 0x26944ce86430746 0x22c44d489651342) (w 0x10d4153417982f2 0x17bc2648179030f 0x264c0c1861d19fe 0x42401d809b02f6)) (q (w 0x11ba01dc2cd0b8e 0x33fc2f1843310c6 0x4240c1861b2246 0x356c3328e9e8137) (w 0x2f7c625840f0826 0x177c2f186930302 0x2f043e941798306 0x190c49a8eb914ba)))) (q (q (q (w 0x142c359417b9322 0x2f040f588330c2a 0x190c1878eb902f6 0x24d44ca8991182e) (w 0x6064b189991f92 0xc6e4e38ded10ed 0x11e415587a70fcd 0xbbc16382630976)) (q (w 0x1ac417884f309ea 0xd5643985170122 0xbc21dec6431781 0xd5413283bd2082) (w 0x28a45778b130636 0x112c3e787d30faa 0x444c2f68b3316e2 0xd562d0848f016e))) (q (q (w 0x1ec488a8b710635 0x36ac0908791113a 0xe8c132809f05f2 0x276445c89c711b6) (w 0x403446b431b816e 0x9941de43c3916a 0x1f3c3e989f70786 0x1da21e1c3a314ba)) (q (w 0x22f446f8ed5013e 0xd5418d830f0786 0x1f4a18dc5a1016e 0xe8c1328a5d077a) (w 0xc6c4d489a1134a 0x178c33880571582 0x5e421980b70302 0x60c01d809b0212)))))) (q (q (q (q (q (w 0x145c04887b48637 0x25bc4348b7306ab 0x13be09082f88787 0x17b4599888d1196) (w 0x99432183c3222a 0x25cc4b78ac1182e 0x2dc0c0831b12d6 0x26c08481790866)) (q (w 0x219218dc1830076 0x444c2f6835f08ea 0x431488a88ae88eb 0x1e444fb8b130f9e) (w 0x11d4463809f1b56 0x2b0460b8643061e 0x22a449e89311282 0x178c18d8937128a))) (q (q (w 0x5e421980b70302 0x60c01d809b0212 0x2294103885e8637 0x393c42e843508eb) (w 0x60c2ef8c170c2a 0x9941e145ff83d6 0x190c30a8e4f1262 0x25ac4b9896f182e)) (q (w 0x60418d81eb0bfe 0x26c0bc85df016e 0x60c084803b0866 0x3f240bd899482f3) (w 0x1644521417b9332 0x111c3008f2307fa 0x2f820c0c7d3100a 0x162c246802d21be)))) (q (q (q (w 0x163c41186fe805b 0xe0408d80ef005a 0x60450c87652172 0xc0c5b98309060a) (w 0x26c41d18265012e 0x24144c188b9138e 0x13242e389d9137a 0x9945e0402d82f6)) (q (w 0x29744d68a010fa6 0x237a04bc3a3154a 0x25c4da84351fde 0x2be402b85c7005a) (w 0x190c61b402d82f6 0x24e449e89410303 0x5ec01689450637 0x10cc2f780b70fba))) (q (q (w 0x4240c185c71996 0x5e457c803b0136 0x22e410589b0805b 0x4240c3802c8bff) (w 0x1f6c414402d82f2 0x18bc60c825913ca 0x201c18389f51626 0x190c72a84e91006)) (q (w 0x13243ee826512de 0x332c21985ef016e 0x60c39786c30b8e 0x25ac4b18af90ce2) (w 0x24c40c3896712e6 0xec04d8109005a 0x3dbc4ce402d82f2 0xbc404f8e6e8077))))) (q (q (q (q (w 0xe8c22587cf1452 0x162c08d82f882f3 0xc347a08b1110be 0x96c1d181790606) (w 0x274c24086570c7a 0x10cc05b8993086a 0xe8c5528fc4830f 0x264c0c3803b13a6)) (q (w 0xb466885e70b8e 0x42421980b70306 0x37a435f4187859a 0xbe4181811b0c9a) (w 0x23644e2826502f2 0xc1e1d18433016e 0x154c88b911f01c9 0x3aa4449821f008a))) (q (q (w 0x46c090886f0c9a 0x5e417c8303061a 0x1c9c4d088d104ca 0x17ac1d18435060e) (w 0x10cc05b818319a2 0x61c016899313a6 0x5ec08541798212 0x171c04b8fc48217)) (q (w 0x42c21980b713a6 0xb408485e702f2 0x42e16681870306 0xcf412c8b3d2171) (w 0x67c3af83ef1026 0x203c238804f0572 0x154c2d491170b16 0x4940918ea9113a)))) (q (q (q (w 0x99417c811b0242 0x24144c189c711b6 0x1b0c2e383a3012e 0x27c52040978ce2) (w 0x3b5446f830f1caa 0xc6a0bcc9d9136a 0x5ec21a8179012e 0x2f7c21980b710c6)) (q (w 0x17a42f585c70216 0x42420a8cd10bce 0x39ba04bc183005a 0x237a085c03b03fe) (w 0x231a0bcc9b503fe 0x42a0bdc93903fe 0x179c04b8109086a 0x2a1a085c183005a))) (q (q (w 0x994187809f077a 0x61e4d689b111a6 0x449446d82650ff5 0x218c0c381ff1b26) (w 0x42c5ef8433016e 0x10d4697817902f6 0x17a42f58cd1012e 0xb42f38109082a)) (q (w 0x16a444640978306 0x232c707910909a2 0x171c5ef843512de 0x258c20a85e90bd6) (w 0x60c66885e712ce 0x42416b8433016e 0xb404b893112ca 0x61e69482d68217))))))))) (q (q (q (q (q (q (q (q (w 0x2cfc24f8e870b09 0x1ed418180db187a 0x7144b785130c86 0x25ac132872712da) (w 0x23c47078077030e 0x11421988a7016e 0x232c83785a9222e 0x42c0f5843514d2)) (q (w 0x25cc498896719a2 0x17ac04b896512c6 0xb42f38109082a 0x994277402d8306) (w 0x226c3938892812f 0x424214802c8217 0x61e3498ab0805b 0x24920e2c5a30711))) (q (q (w 0x325c46942d7852e 0x22cc4d789b110e2 0x10cc0844307933a 0xe262b7854a8637) (w 0x2d945e583f712c9 0x3afa1decb731d92 0x2ba409886631ce6 0xc1a1fbc8e50c3a)) (q (w 0xa745ad80e5077a 0x2f5475f858f1dd2 0x8d405b86df0cba 0x23dc6e38eb2860f) (w 0x387c7638d751f9e 0x2ba21dec413081e 0xef4183861d07ce 0x1374272814f07ee)))) (q (q (q (w 0xfc43a2840f0826 0x171c1c48ddf0bde 0xb40e286df0212 0xc1e18d80b70306) (w 0x332c5748fd71bbd 0xb436f81090c3a 0x406a18dcaf90306 0x377c20983899d3e)) (q (w 0xf1418d91070ad2 0xc1c2d587a117aa 0xb436f8109038a 0x3e6c1f741c58306) (w 0x79472181450cfa 0x3d5449190b708aa 0xadc2548de90aa6 0x4242d18ac10e1a))) (q (q (w 0x7146fc809b0dbe 0x29320f2c183005a 0x25ba15bc9671f96 0xadc7648bcb09d2) (w 0xade2c78b5b16e6 0x26b41328fcb15d9 0xc1e5b9893912ce 0xada18dc6630d71)) (q (w 0x232a15bc641009a 0x20344b288ad1f1a 0x37fc18383b91796 0x3afc14e80e516e6) (w 0x8d418d82d7056e 0x163c2d5814f054e 0x13742728e9f17aa 0xfc43a2840f0826))))) (q (q (q (q (w 0x2be46658ddf0bde 0x171c21980b703ca 0x37e404d86df0212 0x10a40c1802d038a) (w 0x67c0e3409b8212 0x445c0ac815d048a 0x2ba4493834f1bd2 0x3cec352861d05c6)) (q (w 0x32c4386865b0cc2 0x236a0a7c6df082a 0x388c5b2876703b2 0x29a45b98dff21ba) (w 0x6fc6f4804d0236 0xfbc21a8177036a 0xd1c1e28ee9016e 0x1a6c33e8e9f0866))) (q (q (w 0x1a342e3814f1bf2 0x190479d839717a2 0x198432d85e71ca2 0x1b7c2f58cb10e1a) (w 0x33e4214841519a2 0x26c2f585e90bce 0xb60c18109005a 0x18fa026cafd0862)) (q (w 0x26e240861b04e6 0x3fb40f583f11f69 0x2f7c1818d971bd2 0x1cf46ad90bf153e) (w 0x222a084c437016e 0x430c22591150766 0x1e444fb8b130f9e 0x3fb40f8817f03ba)))) (q (q (q (w 0xc3c32184391192 0x26c4aa810912b2 0x178c2ef8c171582 0x25744a4894f0306) (w 0x13421b80b71156 0x256204dc057005a 0x332c2f787dd0302 0x2be4891820b12aa)) (q (w 0x10dc05b809b12a2 0x13401681830b8e 0x22ac4a4895d129a 0x190c515409b80ae) (w 0x222c83989590766 0x30e488b858f198e 0x254439b812b12aa 0x26c2f585e719a2))) (q (q (w 0x13401681830b8e 0x10c402b895d1292 0x136016842b005a 0xc3c4648fed1605) (w 0x43644ac811b0282 0xe5c1df86611bd2 0x305c56087a10e1a 0x2cc204dc9490dbe)) (q (w 0x1a1c1818fed054a 0x42626b8bf30872 0x25645da830f189d 0x17bc1f887450212) (w 0x448c1058ccb1bbe 0x22ac04d895115f2 0x15c4a486df0b8e 0xb42f08437016e)))))) (q (q (q (q (q (w 0x385a04dc183009a 0x33446588bd11a96 0x26c36f85eb0ef6 0x13401680570bc2) (w 0xb4218842b0306 0x13642e8474805b 0xb461d8ccb0aa9 0x26e21b80b680af)) (q (w 0x2a0a084c81b0e8d 0x3b4c497414f870a 0x60613287c082bb 0x60e36f8a9d1add) (w 0x6d634b8f390d79 0x15a43888bb30da9 0x198456041bf8dc2 0x71636f85a30e1a))) (q (q (w 0x76629886b51895 0x7960ed8a0d1d99 0x194214ec08f03bd 0xade35986b1059e) (w 0x2162171c08d03bd 0x437c8544307805e 0xee682f84f4870b 0x2da1dec0770391)) (q (w 0x165c3f143bf8866 0xdcc1e743f78b26 0x1326217897088eb 0x141a268c9f903b9) (w 0xee40ef454b8146 0x27ac78e86148aab 0x165e0a18cbe8b27 0x13d22f0c4311285)))) (q (q (q (w 0x2bdc6d2463f813e 0x193e6f4866a8c93 0x77a328cf0b0895 0x144c5ff46739e6e) (w 0x3a4595473796ee 0x20240a845638ac6 0xa146e0476794ba 0xbbc07680590046)) (q (w 0x1dac0ef81dd05e2 0x1d823b4c35d0f2a 0xbbc076802300b2 0x28a45bb81dd05e2) (w 0x1afa3b6c09f13ee 0x1bac62e477b8cc2 0x239416f8bfa8f13 0x112c3b4844885bf))) (q (q (w 0x3a40ed47698fb2 0x3ffa074c11d02a2 0x1e9e46e811d886a 0x1fc51347b783fe) (w 0x13263db84c88f83 0x36c7f5832b1c29 0x1f760ab81590226 0x38523fdc19f1ffd)) (q (w 0x10a40d448098782 0x20261e388089047 0x25c407d87fb1045 0x4b440547fb9176) (w 0x208e45d8077026e 0x105c70a832b1f39 0x208c3ee81c70836 0x107c4ef47dd9176))))) (q (q (q (q (w 0x2024810845b12b6 0x385408989149047 0x208e41180cb0656 0x1f420d89571fd5) (w 0x22ec3fd87dd1046 0x7f40f9889f10f2 0x7ac26488dd03f2 0x11ba264c7b712e2)) (q (w 0x39426e87dd8c9a 0x7340e3857702c6 0xc9403e841b1fd6 0x116c20f8ff28ff7) (w 0x44c70a832b1992 0x405a411c7fb1012 0x208c0b581c70086 0x3852411c7fb1012))) (q (q (w 0x202408981c120d2 0x35482b8e148383 0x208c0e0816b0086 0x21e445d87fb1012) (w 0x10bc46e81fd03e6 0x13243db897103d6 0x116c06a816a8383 0x202a3fdc1bd036e)) (q (w 0x59406d806521be 0x392411c1630222 0x161a413c16d13da 0x4bc413884182d2) (w 0x106c7f5882303a2 0x3852097c32500fa 0x202420b81b91f6e 0x1146688f5a9047)))) (q (q (q (w 0x3854089816b03a2 0x1fec411845b0656 0x21e445d812f1012 0x25c40f581fd03e6) (w 0x4be0e084c90f6e 0x4bc0e0c42f11b9 0x702097c7b712e2 0x25c4097889f03f2)) (q (w 0x38046b0412f8f6e 0x64407844c98c22 0x322c5ce84c88f6f 0x132609789b303d6) (w 0x132443c81f50381 0x41840e044c9913e 0x7bc0e044c98992 0x3c7419888790383))) (q (q (w 0x18543098d611176 0x4bc4d981eb11aa 0x70445d47fb8992 0x21e42d786111ac2) (w 0x23543fd853d177e 0x132409789b303d6 0x1fee2f38f108383 0x3fca404c5b51c01)) (q (w 0x330c5fe48238852 0x184c30882b30b6e 0x208c55f81c11e32 0x132409789b303d6) (w 0x20240f788788383 0x7042f38ac11176 0x132421788dd1046 0x21e20e0c12f1366))))))) (q (q (q (q (q (q (w 0x22ec2da8207222a 0x4bc4d985e71582 0x13267ad81c112e2 0x26ca404c3a31285) (w 0x208e264812f1e32 0x44c21a8ad71fe5 0x7ec46e84e10392 0x208c43c82071176)) (q (w 0x16dc2d78bfd178a 0x26cc26481eb0c22 0x184c0e08971025e 0x132409789b303d6) (w 0x13240cd8ffe8993 0x7ec46e82071176 0x7044b8882310f2 0x13261f88f528337))) (q (q (w 0x16be30885ed1ac1 0x80c45d85e71eb5 0x7044b8819b113e 0x722411c12f1366) (w 0x3ffa422c0770332 0x3d6c3a5885d882a 0x184c72788638ae2 0x21e445d85af1046)) (q (w 0x7dc106820311ba 0x7044b8819b113e 0x66e0f5812f1366 0x42aa0e0c43511b9) (w 0x13122d7cb9d0b46 0x66c0ef80870a0e 0x136423784a11492 0x28643e78b4c9047)))) (q (q (q (w 0x32ca452c78f13ee 0x3d8c49448bd8f9e 0x112c18184371622 0x10547fd49158336) (w 0x13342b0874b0bba 0x1bfc30286010db2 0x1f4c3eb8a191546 0x208c0908943122a)) (q (w 0x26144df83b3114a 0x23742c781ab0336 0x16bc4d9872f023a 0x218c237848f13ba) (w 0x335c26c8a27113e 0x7402985628bbb 0x2a040ed815102a6 0x213c26687950f06))) (q (q (w 0x48437f8a2f1c42 0x1d2c4a186d90752 0x17744b8841f0856 0x11bc513848f113e) (w 0x26fc4ee8cd709b2 0x163c0cd8909130a 0x26cc08e88dd10c6 0x21743a645af8b5e)) (q (w 0x16be2d78cb109b2 0x3d6a2eec42912e1 0x144c4cb45af8b5e 0x27245518abb0c0a) (w 0xecc52e906d0fae 0x2f1c253889f13ae 0x17742c7846f144e 0x2e7465889b313ba))))) (q (q (q (q (w 0x66c6dc84331252 0x112c7c184488bbb 0x27dc3d887cf05e2 0x27c0ee8a7f0f22) (w 0x17747b24823861e 0x218c2d78f5b082a 0x36cc3a545af9ffe 0x105415c83ef0862)) (q (w 0x4c7ff819f1eb6 0x16be2d78f650bbb 0x15841b2851918a1 0x1814300864b0e66) (w 0x286455187010dfe 0x29743b387d30fae 0x269a1b2c30f0766 0x1a1c1528a7f0b86))) (q (q (w 0x12d40cd867513a2 0xf9439645618d1a 0xbbc0ee86790b86 0x20c43b587950eda) (w 0x26142b086b11076 0x1586279819b1212 0x192e2cd85a31629 0x2c4c22484c91889)) (q (w 0x181440688070fb2 0x13260978513061e 0x163c5e585af1f2d 0x302408d83648ceb) (w 0x26fc4ee906d1392 0x32c44d9858f130a 0x146c28c846686cb 0x1f645898f6b0d62)))) (q (q (q (w 0x1a34300880d100e 0xfc445d874f0b9e 0x16e433a85af13ba 0x26144df8365113e) (w 0x159c2ab846d1212 0x13244cb85f7061e 0x269c2c785710ade 0x2e744d9412f825e)) (q (w 0x3d92097c46d025e 0x15bc09789d7169e 0x101476d412f8ae2 0x119e26a8e5e86cb) (w 0x312c70a8f090c3d 0x394c297840f0826 0x1a4c79a873d0a6a 0xc34187887913ae))) (q (q (w 0x3ffc7b28f5b0606 0x155e20a88ba8993 0x14ec3018e530b9e 0x163c85646758a16) (w 0x18f421a8c0a8e5b 0x17bc23e865b00fa 0x1d246a086eb08de 0x17dc5ed869b0826)) (q (w 0x136c342861f098a 0x3ffc158868700c6 0x1cce7b28f5b0d36 0x20423e80c90a0d) (w 0x1bc42f38ac11246 0x10cc39989b30e9a 0x136c26286850c3e 0x1a6c34382e500c6)))))) (q (q (q (q (q (w 0x3ffc12b82b10826 0x24a2040cf5b1eca 0x2dac15a8971025e 0x129c2378fff0ae2) (w 0x163c30040c993da 0x1cce18889f285cb 0x96c1328d191391 0x250c4b8830f05da)) (q (w 0x20343b584310852 0x1d3e15a8929054a 0x35f23b3cbc71af9 0x1d9c4eb874f05ca) (w 0x179c4d985eb0b8e 0x1cca3a7c19b19a2 0x180c43c880d0ed6 0x14044eb850b0a52))) (q (q (w 0x187c340847d1b62 0xa942e3819b0e9e 0x24a42f389b319a2 0x3674284474f856a) (w 0x4fc09d88f08ecf 0x1a4c39e906290bb 0x338c32c908890c7 0x2456234846d0a62)) (q (w 0x3f5248ecf431ab5 0x13124abc19302fe 0x3e42c3495b89ae 0xf341e28eb681f3) (w 0x27163318d46935f 0x141a4e7c4351a11 0x277e35e8ceb01a6 0x18421afc35f21b5)))) (q (q (q (w 0x3aea4f9c5e7044e 0x184210ec21d0bda 0x1c5a10bc5e7042e 0x2aac75d4a2b8dd6) (w 0x29065df88e4945f 0x290e56086090f79 0x3532524c6eb1035 0xf345474a4d8d42)) (q (w 0x1882543c66314b7 0x198c57a8c551aa6 0x29063c48a408c43 0x1f5c5518dfd0c05) (w 0x438c18e891b07aa 0x399c285886d131a 0xb7c3518f571482 0x1e244b188f70d42))) (q (q (w 0xe5c62e86ed0c42 0x2f34237486d9f26 0xb7c4728e9f0d3e 0x1884376886d166e) (w 0x385216fcc5d0f12 0x1bb475a86218e42 0x1c5438686a1138a 0x1c8657a8a890d72)) (q (w 0x3ad4310cae90c41 0x1a843498e9f0262 0x20423c4c7210cc6 0x4c475b8b490c42) (w 0x3a7c00b80150022 0x21b639086630c43 0x390c30f8b491ec9 0x21b473486bd05a6))))) (q (q (q (q (w 0x2d2475e47898f12 0x3a5454b486d8c3e 0x10cc75484351dc2 0x1a7c3498ddf0ad2) (w 0x350c7368cd11582 0xd9c12b87210cc2 0x1e24376871106de 0x23943498ebc91cb)) (q (w 0x1e2437687111a3a 0x33445608dde91cb 0xedc4728f1b037e 0x1bb47b0871106de) (w 0x1c8433086630f12 0x104c83f41bf85be 0x1cac4a847219c3e 0x180c7638789933a))) (q (q (w 0x1c8422387d71546 0x14ac28583f114d2 0x2cda390c1bf0a5e 0x6fc39083971f4e) (w 0x394c5248b368e43 0x390a48dc52711cb 0x2db235acaf50d6a 0x27162938b3719a2)) (q (w 0x1c860df87211235 0x6fc3908917166d 0x7960f2894e8e43 0x1bb448bc36f0e21) (w 0x79681e81e49237 0x1bb40f2881b1cd9 0x142c301880d0f2a 0x206e08d8b8e83cb)))) (q (q (q (w 0x7944d987231339 0x27143a585691036 0x1b0459b891b0d6a 0x29a439082570dda) (w 0x7960df852f0a56 0x171c084cf2b0211 0x1c5a0f2c1bf03ca 0x18822a3c6630a8e)) (q (w 0x1d143a18547122e 0xf3c8698b368c43 0x95c3a285470f42 0x21b421c87430c42) (w 0xf3e310841305aa 0x23922a3c6931ca5 0x7940848527079e 0x312a084c2df037e))) (q (q (w 0x1d1a0dfc68309aa 0x1a84386866100ae 0x47e620811f11ee 0x265c39284311299) (w 0x1d3208fc11f0dbe 0x1a845a490ff05aa 0xb7c084811e83cb 0x35b42098350823f)) (q (w 0x1b4c7b08eed020a 0x1e8436f89270da2 0x41ea1e7c109023e 0x104c81546219bf2) (w 0x1e847218d1d1d3e 0x1a4c310861f1aa6 0x47e16f8109023e 0x47c30e83cf1ee1)))))))) (q (q (q (q (q (w 0x2b3a16fc2df0212 0x76a1e7c12103ee 0x18860f880931e0a 0x273235ac1f713f5) (w 0x3f244b146c19fee 0x1d0e18c86b08e43 0x1004142807314a9 0xbc406286b106ba)) (q (w 0x20c41b28a5d0892 0x2bbc3ec876b0eee 0x2792039c2070ff2 0x1dc4414807506ca) (w 0x112c1ae824b0f32 0x14bc35e407585a2 0xd96774817485a3 0x1dc646a8d611091))) (q (q (w 0xf422e6c5cd0c01 0x5b21b9c70906e6 0x39407181b7005e 0x14d40724709807e) (w 0x1aac302477780fe 0x1f3c40187010896 0x1aae3c789f71432 0x46240dc1110391)) (q (w 0xdbc1ba41198aee 0x95412b833486eb 0x1c3423a87149053 0x212633b873288eb) (w 0xc3c52e809f1a61 0x13dc24884f290db 0x2ddc33c87e9024a 0xc3c04f886d0eda)))) (q (q (q (w 0xf3a248caef13ee 0x86c55f4679861e 0x239628e860291ab 0x2b0447bc5b52229) (w 0xd643ae49179e32 0x249e28986049237 0x2b042ef86571c69 0x208614488208caf)) (q (w 0x1dc24e2c5b90e2d 0x190450f47718446 0x279635e86b90606 0x7740ef81251d4d) (w 0x1aec5888f2893f7 0x2bd436a82970ace 0x287e36f86631d7e 0x29063e786171c51))) (q (q (w 0x289430d849f1cc9 0x2a5e86289309493 0x1541cf823b1bc5 0x156132844b14ae) (w 0x2a764b8872312c9 0x2a964a28b471279 0x24c2555caff0349 0x128464f468f8d1e)) (q (w 0x122558c5050a0e 0xa44067802702ce 0x1c54259863d0a0e 0x16cc32d847d0c2a) (w 0x6740cf880e8093 0x16ce873896482cf 0x2b4e4ae83a31291 0x2b5e4d2819312b1))))) (q (q (q (q (w 0x25c44ee83a314b9 0x3ff44b34ae79286 0x94c3508b0e962b 0x2cf618782ec9657) (w 0x152208fcbc7023d 0x3a4c0124549894e 0x274412c872d1392 0x1644571879f0f3a)) (q (w 0x146424b89bf130a 0x142c4ee8513132e 0x1804285872c804b 0x18f23cec19b0c06) (w 0x345c34349d184f2 0x3dcc3e782a515de 0x1d341f88edb1683 0x1d3416a8684969b))) (q (q (w 0x2db608d8a8c96b7 0x2ece20f82290ff5 0x290e5608a43153d 0x34fa54fca471015) (w 0xf7c5984bcd8d26 0x13442244bd194fe 0x2f441ee83e517bf 0x3dec0ee43dd813e)) (q (w 0x15825e8c08d0a3a 0x27c28981dd15ee 0xc3c1ee4be18336 0x2fce26a8d0487bb) (w 0x27f25fdcdb307dd 0x187c0518be908fa 0x265c261902713de 0x1a3434989d71efa)))) (q (w 0x36cc12a874904f2 0x179c1f789b306a6 0x177415c85c719a2 0x47421889711eca) (w 0x67c21989290852 0x4c006819b082a 0x5dd9ffe 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,657604719695413264),(18,7261716729511002013688375292928081),(22,16309264590),(27,14497235079),(29,15705309280),(32,65289410570967669760229511),(35,954875282531164297),(36,9187519003930297753801),(38,711654512695713825),(42,29233400303439875901493617949847202666942040473632),(43,1035949424827285704),(57,3735528645998027023593271840337698645522653198),(58,1961678858904729135355793793274191221388332295640783626250),(64,1089985470845526130),(66,515044717463179285298995609736),(75,255039526444008785631066185753),(77,1499182),(78,8633941003393546592289),(91,1425454),(93,927837191354318991),(94,1139544310682984601),(100,626470808561436214839311949938),(115,9150666050926625734753),(116,708186330525489717430808944659),(120,282270278373146871828672757766),(121,534854176828936409132123234440),(124,118757323350163),(132,76473745654660274002067534),(133,15704719384),(140,995394484165582994),(142,1982623),(143,76473745654670719161204814),(147,14462490561363849658374),(148,716156463526002742),(149,9150620989088540336225),(151,76473487292155195501846575),(152,98968060395688),(164,864778000343957537),(167,102266997989522),(174,38219077857660543034895253730585075744),(179,8855279414832968810608),(188,9150593953745940783137),(189,8264961087019841667105),(190,85765866643483),(192,31131869222130632009891854),(193,76473745663681218024767700),(194,702640711069343769),(195,76473708761182573486997692),(196,711654509138894875),(202,1825580289944514897476308764278790),(203,6715331001493094449206),(205,16241279009),(209,102265185861787),(210,123709286916303),(218,1085496716772851885),(223,1062978719844016334),(224,133053457252382),(226,9335174031211086225629),(236,72846451650959024357777614),(242,9335137998015013953709),(263,1008911879848984609),(267,1139534415279677597),(270,1139534415279677585),(286,11806461178465904492561),(288,91819019944070),(289,94018043199622),(290,98416089710726),(291,124804368777350),(293,14905419600110310195234),(294,92918531571846),(295,95117554827398),(296,99515601338502),(300,194621209395299),(303,2089335797133173826439968242941962),(304,118071179614531193319503968690908673177191760875039581545097805846),(308,128658296324187),(309,10847144907794660253702),(310,1058472916629209118),(313,118760544854183),(316,819750800968704134),(317,1035929631336022183),(318,1035923583082487942),(319,1035927981531652230),(323,212523165492200682788326650029407069528578917757329434),(334,10551893412126692392977),(339,1008911880251736097),(341,10994736881380184383498),(342,1117024664621293736),(345,1080981022584717456),(347,500915584819723041118006952914951292125218),(349,837765199746654346),(350,1053937981860438154),(351,130305752514731),(357,123708346933398),(358,15704965174),(360,1085497266461343889),(363,76473745663680668939722921),(366,6288141257870824840332470433357874),(367,9335174030109896605774),(369,10551749296938616537105),(370,1585386372356341792),(379,71335294263840300300902575),(380,195611453197918226425913270294),(387,16241516679),(389,13577348635934796931113),(394,11806208971389213605905),(397,1121528814205796521),(412,1080969475564880016),(413,1013428677374107799),(417,11289920815357093109778),(424,837769598330101906),(425,1089971177462849682),(426,34155991682691367767949329),(431,1116998272919207993),(432,15705047104),(434,39881221349444341421271402074963345544),(441,9039881982802352586920),(442,136904768463029),(450,1040450275071090826),(452,9335174031206992150696),(453,75264598474127207284015278),(476,12323397862743259406350),(477,65288746528713412862705809),(478,66496823744058005491163275),(479,1531950),(481,594269252609454745176567570470),(487,2398324453952576544793),(489,1116998273120780440),(490,11806208971939372072977),(491,1116998273120706712),(494,34155069282443334821085215),(507,123314123386405014953541657),(509,8671010170416454492330),(511,123617277192009961460531234),(513,20605407258874308076646580062158987298),(516,2515266397298923014271456770277404),(531,9039899997201130422428),(554,75264635255000071962632344),(556,8486322008206566809616),(562,29319845686869884500394006),(563,114912589373578),(570,75264192533143952200892568),(571,1468216364308684806),(572,1468229558448218118),(584,37726271151365450857921817973053801084028620898335),(586,891425031574052344718489354278),(594,7416487435122425118868),(604,3579082724901046706193),(606,12175328519691929477130),(612,1089933786348920879),(616,1445673074652561422),(617,4103505916690493054526937070523963172245274690),(627,9298240006266356580493),(628,34155991763780352463994912),(630,7969939295831846011032),(631,195611453197918226425913270297),(641,936862535503716487),(657,63173938059685388611739663),(672,8265082710607321956496),(674,1080987069898670224),(675,9335137998013873062076),(676,8855446081008154804368),(677,936862535235281035),(679,1013423729303273619),(680,121510196502728),(682,827030392408090240864179445774),(683,9335142476323255894044),(688,454657453868547356229094253940381680132110),(689,16617236399593237087901235419493253126),(713,1085491219214500000),(715,118761148833927),(726,9187573055923462873301),(727,1089992070666625138),(729,864778000343449633),(732,136903761952921),(733,9150593983438795243670),(742,12987070831177367224352),(744,8892398125847945208020),(745,123315045737123898500644930),(746,16107626608),(749,1135030814645682332),(750,1139543757168926834),(752,133053457252406),(758,1013428676904345745),(760,133605495578802),(761,12987016787981636984849),(762,121509726716054),(765,1855518784363036704),(767,8855446047466539458593),(780,136355885244595),(782,15705358563),(783,16242229475),(784,529526884168629542562048714466003387629583),(785,29922832695026112912244742),(790,139104530112690),(795,1085494518957547689),(799,12322785372643577421855),(804,10588940058398791647246),(805,1139543762404122841),(806,14027399318),(807,1080992019109970070),(808,5131915129334377353029298560565280),(809,130306960687304),(811,9335137995815923720368),(822,1117020816128934038),(825,14508844018487257410486286),(826,3925275560910749180214368375510889754302046240),(828,34154552728566677006180377),(836,708176662587380121594640662619),(839,31905163606905011477421262028679675921),(840,10067058759),(846,1058458625931436205),(849,1121528812594897041),(850,9335151511563211866284),(853,710614156725252678529719926816),(858,2398346975798534291481),(859,139104932995265),(864,16913317990),(866,1819518576525467666),(877,13872496542212319518776),(878,13724936101522781667380),(888,9335169527061367193780),(900,4381515510643743258064598974210183),(901,131957033476281),(905,1121530461661241528),(912,9150512907648506642489),(918,1058472919985414233),(921,11142342353119804121105),(923,279803768576604364068803043350),(925,7627097172625338603273428251639856),(926,1139543212648112304),(929,13577312604387119996945),(935,42041744291720667438282244645521866783),(937,14351864145614343323654),(938,936862532081139847),(939,14499438098204019736582),(940,14647012050793696149510),(941,14315123789751604543522),(942,2312442300355490579888528234397714),(943,14942159955973048975366),(944,15089733908562725388294),(945,15089887040847405711394),(946,3449143),(947,1053956125546889354),(948,71946493676246668789299004826024402958),(949,3547439),(950,8377647825138995449960361045000223),(951,3318025),(952,132506251927705),(953,3481873),(954,3514641),(955,72845344589573134576918664),(956,3318037),(957,1121528812326690992),(959,3449113),(960,3514649),(961,3547417),(962,1292558934397468686),(963,3416349),(964,15033909344),(965,279798327561762279809043578897),(969,34155991763778153507848224),(970,3547423),(971,14499591230488700059682),(972,14647165183078376472610),(973,14794739135668052885538),(974,871582936340004558558569701468),(975,3187015),(976,1139547611231617208),(978,3186987),(979,16241279006),(982,19647258394225192691089440),(984,3481903),(986,34155991687194967395319822),(987,2312420019852856447709170228224006),(988,3186995),(990,76473487400253687496032457),(991,1139534414675976345),(992,977367441071022221),(995,3547447),(997,2398346971400487747601),(998,711649014735487006),(1004,3547457),(1005,3252579),(1006,116562259968150),(1007,14647165200672710262850),(1008,936862535436583047),(1009,15052993570294320398402),(1010,3252585),(1013,3187019),(1016,36574286156377732552261664),(1018,3481935),(1019,3514703),(1021,1139534413400637597),(1023,869298643206905995),(1024,1035908187906162790),(1028,8929043853335708835897),(1029,1089951383434608754),(1031,1080944184179867760),(1032,1053922586415644778),(1035,2941281),(1036,2941263),(1037,66496823744058005826723980),(1040,2271889873848535090615370587144226),(1041,1382800026555699317580573137118768429172752410),(1043,4482848325663525781442146834940040),(1044,1080969475833340078),(1045,127008089825415),(1046,1139543212648243401),(1047,1090000867430719627),(1050,299615645646426766220542205984),(1051,3579064710499651502097),(1056,945857636842258569),(1058,66496823753066854013345931),(1060,91278068836016347458822161),(1061,1139540462862295211),(1064,1094498417932353582),(1065,7464483870335431241857682461565031),(1066,1044962121035997319),(1067,1914087023150120998),(1068,133050974462087),(1070,864778549764112448),(1072,69823804961424090900816010),(1073,9335137998014946705584),(1078,279798327561762288056119066655),(1087,225319595993957697289051152398),(1090,684627416971264024),(1091,1094493470600011923),(1106,710654055225011279457386168352),(1107,7969714102104837218440),(1111,96723215973969593341706272),(1118,1020139065046356348182167224352),(1119,281379259157627926092768140398049644469248166937772060),(1121,1040447525755445386),(1122,4564077006535383658608659358941318),(1130,1139534414675697817),(1137,454634856505781752285016908601761049657410),(1138,12987016787981905428497),(1140,819735405792378934),(1142,837749804301860922),(1144,864771402066083904),(1147,123708548259985),(1149,80273610948698),(1150,1008886590141939808),(1151,102266997989527),(1153,1022419930287661190),(1155,127008090218643),(1157,1139543211440201929),(1160,1135006073687965820),(1162,76473708761182573151494313),(1163,139103321661585),(1165,2312442301262406305528384630046738),(1166,76473450479738445022986409),(1167,123709018439840),(1168,9187577560622870315190),(1169,1139547610023592096),(1170,76473745663680668939780273),(1171,12987016787981637378080),(1173,123709823779017),(1174,118761350357193),(1195,58035412769258448464633883),(1197,121509860958346),(1225,15705161806),(1239,1121498023584948377),(1250,9187577554573475643545),(1255,76471642491632744483979408),(1256,70126220825223339401609350),(1257,16644915320),(1258,16913350842),(1263,72846488431846734121148561),(1265,8264925050529462878257),(1266,596758433233301089616807788576),(1267,864786793550454801),(1268,864786795631353905),(1269,132506252443808),(1270,14832836817),(1271,113813011112078),(1272,1121528813870244045),(1273,1139534415279661201),(1274,3383655),(1275,3383583),(1276,2629919),(1277,8296213649545309759541139105619982),(1278,62871780463815627174445190),(1279,1364647868610920486),(1280,9150621011627119288416),(1281,9150621011629736509529),(1282,69518842983037269615321177),(1283,36574286156372784414244886),(1284,1292568831210160160),(1285,9150666047626010296409),(1286,10551947470165694996502),(1287,6420237140058287759494),(1288,1058459725644046478),(1289,932357836364963985),(1290,1950094376537817120),(1291,1292568830941724704),(1292,3449209),(1293,1445722007819452472),(1294,1445722008624889912),(1295,9335174031211085840553),(1296,3088753),(1297,9150593986187708997784),(1298,1094503917638443206),(1299,14564294809),(1300,3383599),(1301,9335174025162094452920),(1302,299615645461932312132019552281),(1303,1139543211977146528),(1304,12987485162342346924063),(1305,255035295351214087569393582094),(1306,2892063),(1307,279803768724178316658479456278),(1308,74962367014719950362837190),(1309,132506990280809),(1310,8560329705972183711912),(1311,36574286196931022469922886),(1312,1445780281935847462),(1313,76473487400253688637006030),(1314,3481959),(1315,118761216139399),(1316,73450914556265487023046834),(1317,977397681265098894),(1318,1139543211641249949),(1319,116562259992721),(1320,133605830647955),(1321,76473708765686172778922184),(1322,2515288693821595256373964144181282),(1323,11142297321521979711530),(1324,127008761045127),(1325,136904768299161),(1326,11806425149669892284448),(1327,1080949679992873053),(1328,2482463),(1329,112163474841735),(1330,1523819),(1331,10551947470165694996494),(1332,1008911880251637793),(1333,56825306493165181198278796),(1334,1094477525801844870),(1335,113812808974426),(1336,1013423728900579470),(1337,11437526296992653131814),(1338,9298276039463032791218),(1339,3023207),(1340,1139544862318362829),(1341,1085484072322023622),(1342,8892366588004559020166),(1343,14508844018487257410519054),(1344,10551974489564368805902),(1345,837771247731761298),(1346,139104596893867),(1347,136905372278937),(1348,1139543212648366288),(1349,1139543212648120490),(1350,127007485771918),(1351,136904768422041),(1352,1139547611231568050),(1353,19647258394216945615552526),(1354,851266649557827642),(1355,911196412064140109638250856502),(1356,1013424278857834649),(1357,1085491219751624864),(1358,16241918016),(1359,73147982016987439341584498),(1360,127558852821199),(1361,3514721),(1362,931005871429744064899861381174),(1363,1445708812874547232),(1364,29319845686888028388589597),(1365,9335147005763957432527),(1366,24181431311148993462222862),(1367,15532703475857474396182),(1368,995414828620832910),(1369,2064570),(1370,707150362641645626),(1371,1134987379708313724),(1372,1139534415280070816),(1373,127007553347786),(1374,123709823385753),(1375,1139534414675706009),(1376,139103322218696),(1377,6715299469140554866704),(1378,9335065899184390094926),(1379,1445681871819423758),(1380,3383607),(1381,1445722008624758840),(1382,1400655221998616608),(1383,19647073926779507122053142),(1384,1292563332980850710),(1385,9150449853946866901047),(1386,2547999),(1387,1080966172666748955),(1388,1090003616613032137),(1389,3514655),(1390,8892344068353730928655),(1391,2292152473388800892537029227970585),(1392,1932097572630560800),(1393,14315123807345938333762),(1394,7084265876919165763648),(1395,6490985164575116540406651842584608),(1396,1139547611231699122),(1397,1094504467595583658),(1398,19647258394225192422604814),(1399,3383631),(1400,279803768576604378913216659487),(1401,114363102470286),(1402,1139547611231748312),(1403,2744607),(1404,123160135016604),(1405,1139543210634641553),(1406,1917114),(1407,1139544312227045589),(1408,13208413754460270542886),(1409,19647110820264355939139598),(1410,851282596369686674),(1411,14508844000472858901004302),(1412,72846340956976084891861126),(1413,14295441555),(1414,132505111175335),(1415,9150670557827942449320),(1416,132505715417264),(1417,3481969),(1418,8265006119717513207839),(1419,129206173802669),(1420,1135039063399211180),(1421,5030631863957386563715866889134251),(1422,1040445877024571527),(1423,133605831123130),(1424,9150666051479267909830),(1425,1116998273120780461),(1426,75264487744115471537578184),(1427,1035927975893524519),(1428,65289669010057027776749704),(1429,9335169526511208628397),(1430,8560329695525748916314),(1431,13872496542762679066649),(1432,19647258394225192691040270),(1433,1116998270905163831),(1434,1058460275534569670),(1435,132505379938511),(1436,13872496542762075086873),(1437,13208332681418425950255),(1438,11142342363015744405542),(1439,129207784038539),(1440,436961776118924993248335153082583321026574),(1441,96718529974000387191210001),(1442,111225640025575111036100625),(1443,13872496541113814548536),(1444,1139543212648317098),(1445,139104597278781),(1446,2821365533219031979407115230928592283971493902),(1447,1139544862318485724),(1448,7084261359569871495198),(1449,1053956125748215946),(1450,19647258430258388293386262),(1451,139104060407989),(1452,139104060145781),(1453,9335115480016877224109),(1454,1085481323139809415),(1455,911200341589544643311241584688),(1456,1085497268072218825),(1457,11437445227251558137903),(1458,1080977169931051089),(1459,1693488158186602552),(1460,1085491220020134095),(1461,1139544860908855483),(1462,127007485706263),(1463,7416487435123968778406),(1464,1080959577744744497),(1465,1080969473349263407),(1466,136905573990505),(1467,10551893420373096783894),(1468,1040445877025054862),(1469,65289853522512868277403784),(1470,118761148981398),(1471,123708951306390),(1472,1013423729303707798),(1473,3449191),(1474,127007486197902),(1475,1013430876599091399),(1476,114363102093451),(1477,14094229639),(1478,121510599164104),(1479,121510129442966),(1480,132505044336841),(1481,14094508182),(1482,1035943376841785478),(1483,1049462423001170121),(1484,9150670557827942711496),(1485,139102785249468),(1486,15101272268),(1487,115462613680263),(1488,116562259968199),(1489,136904298930380),(1490,119311240364231),(1491,1697914241036337190),(1492,1121523315305160857),(1493,1013430876934234263),(1494,299615645646426766220475121711),(1495,31435871654542306642878486),(1496,136903694032953),(1497,139103321989277),(1498,9187577558973267247304),(1499,1085491219147604166),(1500,1135043461982617789),(1501,136355885326525),(1502,58337054090517623562469515),(1503,132506252378321),(1504,1042418959786412277015595376678),(1505,123709555318944),(1506,123709823721632),(1507,1139543212648243404),(1508,1121529913650503881),(1509,29319845722916825407553568),(1510,9335137998014611202205),(1511,133605831188693),(1512,2292179709579346624818027962777617),(1513,114363102478351),(1514,136905573990569),(1515,6715263390866586460175),(1516,12483739702),(1517,9335169527061300076717),(1518,16926990841650492131713038),(1519,19647258394216945615585294),(1520,40211662173569042652967710045474381850),(1521,1139544312226742453),(1522,29319845722898681519357974),(1523,1013430876196315281),(1525,1099011915513651410),(1526,76473561092630749182853276),(1527,16926990841650492131688462),(1528,11806479192865420607517),(1529,7564079388915934544008),(1530,36574286084320138514333728),(1531,8855450584058294812829),(1532,109412682498185),(1533,606663766198741064677718179986),(1534,123709622419609),(1536,29319698112917294823981070),(1537,76473708761179823231574216),(1539,711654513233231905),(1540,127007687565462),(1542,900821639964467334),(1543,1139539913509298381),(1544,936862535235395729),(1545,29319698112943136233275424),(1546,1585381974309830688),(1547,139103322218713),(1548,13577312604388730871887),(1549,1085494518957400233),(1550,12987052816778052313120),(1551,139102986346675),(1552,8892375600151817486536),(1553,130306356682952),(1554,1121520016837714127),(1556,10551893412126692425745),(1557,55616491349509745386070151),(1558,114363102478471),(1559,1085496718383489169),(1560,1044962120432033961),(1561,123709823844433),(1562,2892087),(1565,1035946675645563080),(1567,14093590599),(1569,130307229155533),(1570,111225344855148633803726895),(1571,75264598469620858474897608),(1572,136904298954960),(1573,1062978719843991756),(1574,8855486620551492485288),(1577,13208413754460270772294),(1578,1121523315976634537),(1579,9187577560622870356153),(1580,571983915489858026226276548746),(1581,1121529913046130869),(1583,1139547611231781084),(1584,1085496717980852429),(1585,1139544862318485692),(1586,1139544861982859464),(1587,65289668825384701358342279),(1588,34156139337730741036646417),(1589,76473745663680668939780263),(1590,74961665912330613857763511),(1591,9298276039463033012434),(1592,851278747542053002),(1593,127008090243279),(1594,1094503917571096746),(1595,96718234826095207838384153),(1596,133605831123122),(1597,24181431311140196295327758),(1598,1612416774937829414),(1599,1053969320358043852),(1600,1053956675907190982),(1601,9335151511563212128460),(1602,1589872377649922080),(1603,1094501717541298383),(1604,1914091971287842864),(1605,123708816728209),(1606,1053937981860438159),(1607,299615645461891771489036132384),(1609,544759208448090440205664985228),(1610,102265051635847),(1612,1139540462862344379),(1613,7084401006900166336668),(1614,57126209611323005865492512),(1615,121510599155912),(1616,1292568831210225696),(1617,132505379938449),(1618,1139544860908806301),(1619,7626800096939443895885715120914528),(1620,851275998628765834),(1622,76171292834334579537576138),(1623,14497136663),(1624,16711885004),(1626,1053956675907190985),(1627,118760544723082),(1628,1058462474557808840),(1629,34155991687204313848217632),(1630,1139543212648267957),(1632,14094033031),(1634,1062978719844114637),(1636,7121285482350571135129),(1638,100957333674368742474727496),(1639,118761349963929),(1640,139103053611165),(1641,1139540461520126109),(1644,2150183023526277184971203076702218),(1646,133055404212422),(1647,133056410878153),(1648,132506655146185),(1649,8892389116998885998797),(1650,127008090169494),(1651,8966180598543021744334),(1653,132506990485703),(1654,132506990485680),(1656,1441249191900151840),(1657,76171477315286115515269330),(1658,720663361889706126),(1659,1094504467595583690),(1661,10551785325185745502233),(1662,133605831155925),(1663,139104530219221),(1664,1139544311555596466),(1665,1139544311555612853),(1667,8265069165717538734161),(1670,8855473083357954695207),(1671,9298167906338033598497),(1672,623996742166823858300951838766),(1673,113809520967815),(1674,851282595832750218),(1676,127008761258150),(1677,1067481768171782315),(1678,139104060121269),(1679,76473524293741835720483018),(1680,1139539913106604205),(1681,14093443095),(1682,127008089751687),(1683,1089975025887764626),(1685,116561924006023),(1686,1139543212648186057),(1690,9335110968169972957372),(1691,11806479192865622130720),(1692,1589806406348177440),(1693,1139544311555645621),(1694,11806479192865622065184),(1696,1139539913106481325),(1697,1139547609687875765),(1698,14462706746241732370438),(1699,1085495067505270953),(1700,1612416766616059942),(1703,123615100291544634567647238),(1704,1139547610493419733),(1706,7084346957107501006992),(1707,117269494144196338226946082),(1708,136904298832075),(1709,9335137998015416770772),(1710,1932159145617358880),(1711,122407096840658888262115334),(1712,123709890822301),(1713,8670987639222433071242),(1714,1013428677374443677),(1715,1058459725644292241),(1716,8929151952371149299727),(1718,1139544862318100653),(1720,9335174029561080512725),(1721,76473745650164371560169672),(1722,819754099772031030),(1723,8707921672962181816519),(1724,1139544861915488429),(1725,1139540463198052540),(1727,114363102224523),(1728,1058470171206344843),(1729,1058460275534078091),(1731,76473598089726430331855014),(1732,1013430877001736352),(1733,1094503917571219669),(1734,819750800968704143),(1735,932356186829086859),(1736,4888595568657767060404891605606545),(1737,8486367051903113371681),(1738,1044962122311000233),(1740,1085496716772876464),(1741,74962293205220159091507407),(1743,76472675500278829288685715),(1744,8117414157133615882380),(1745,139102986313901),(1746,12322934001327489499150),(1747,1121529913046163637),(1748,1085497266528559277),(1749,10551947455322220896270),(1750,114363102011527),(1753,1103514961828012178),(1754,9335169526511208620205),(1755,98416425255046),(1756,1139539913106628796),(1757,8966135548799832473746),(1758,1035943376841785487),(1761,87421308977242),(1762,8523413684433464967302),(1764,117111881121927),(1765,65289853400915678741078166),(1766,614090803558058118686878875786),(1768,76171182131344440615600298),(1769,1040450824827379878),(1770,87421308977176),(1771,127008761307302),(1772,1612398074918617126),(1773,127007821758663),(1774,8523413689381267292294),(1775,9335151502765642449052),(1776,8855274904080005603375),(1778,279794095952418218034696757270),(1779,119311173279886),(1780,15638012054),(1781,1445686270402904102),(1783,127008760782983),(1784,118759269515411),(1785,128656753631382),(1786,8486511180284925698087),(1787,8302030247448095752349),(1788,9335174031210683580598),(1789,129207784546474),(1791,927828394320977935),(1792,1013428676904624273),(1795,62871706577752443885592712),(1796,9150670557278186635437),(1797,160949132097932079029763121166),(1798,1085496717980573866),(1799,7600923336362504347663),(1800,9298276039463032750258),(1801,16912728094),(1802,1089970077414260850),(1803,837768498281513018),(1804,1581110),(1805,138550679658550),(1806,9298086833846011830353),(1808,36574286124867380446691360),(1810,1094503917571063974),(1811,1094503917638443174),(1813,1139539913509134509),(1814,1139539913509036205),(1815,9298172441827256565916),(1816,114912791191690),(1817,1116976276981891161),(1819,36574175471427282584936465),(1820,1917111),(1821,29319845682389375690997777),(1822,1139543212648366256),(1823,8966153560996902494342),(1824,16912924726),(1825,1139547611231781052),(1827,134156727500947),(1828,36574175493945280184918033),(1829,7969939295830436675730),(1830,8855364996965891448886),(1831,123709286916241),(1833,1139540462124204220),(1834,12987016787981905813536),(1835,1013431425616298014),(1836,1094498969366208720),(1837,13577348635934797389872),(1838,111225640025577860217970735),(1840,65289410570967669760229521),(1841,16241639454),(1844,1139543210836074669),(1845,12483543070),(1846,1139547610761617589),(1847,15704768542),(1848,1139544860908757149),(1850,1085491220020134100),(1851,1134993974026280990),(1852,1094503917571219657),(1853,133605830877331),(1854,7084252339176946802713),(1855,65288783476248604570755208),(1856,7600878300365559554063),(1857,819687571398582299),(1858,106115086639158),(1860,9150666051479267508390),(1861,9298276032309361516649),(1862,8707921672960638042284),(1863,73450951463264431780536494),(1864,9298240006262598221958),(1865,9150675058121249792105),(1868,9335169527061702738093),(1870,4381461043096104420541146531512456),(1871,124806650757288),(1872,98967590600871),(1873,8929151952371149840465),(1874,13872496542763753201720),(1875,123615100178952994481725446),(1877,1139547609755197624),(1883,98967590625448),(1884,8486430115490425069607),(1887,1139547611231748280),(1888,31435871654537908059422734),(1889,10552240204141474078734),(1890,995414278596526215),(1893,544755279439118145865691332752),(1895,1008893188151312417),(1896,255032272593907155633241767950),(1898,9150620988537844391975),(1899,1085495067438088337),(1901,11806425149670160719904),(1902,11806208974138932191257),(1903,94018513068170),(1905,23878056036510077672480790),(1906,5111721881337825933207185560600721),(1907,2398328957001978265617),(1908,8855301948225745174700),(1909,4868293345967603203088656224075916),(1911,10551749296938616569873),(1913,1040445877024596103),(1914,15033172027),(1915,8744815151213861757070),(1916,1139539912234213546),(1917,1085496716705767594),(1918,1013428677307007121),(1919,123705595469969),(1920,1982647),(1921,13577312602188029632529),(1922,117570471175457090184601610),(1923,1013429227197423769),(1924,9335137998015349260457),(1925,794833976715789493584905240608),(1926,15237276345301798739990),(1927,1013430876934668495),(1929,1121523864255791257),(1931,1139543212648267893),(1932,123709823328401),(1933,1139547611231649980),(1934,1085489020795486384),(1935,1085495067438227601),(1936,59822521789457141373682874577469112358),(1938,9187491980133442781341),(1939,1121520016233332893),(1942,9335174031210683621558),(1943,1360184397399375886),(1944,122406174417886809864421391),(1945,1139544311153205436),(1946,1139543212648169648),(1948,129206173704365),(1949,9335174031207529119901),(1950,9335147005214604058805),(1953,1085495617529675945),(1954,1121520017038999712),(1955,2064618),(1956,16913006656),(1957,9150404801458388541468),(1958,1982589),(1959,1135043453593067613),(1960,14206428078128464511811598),(1962,9187573052623585460403),(1964,1049431081818857606),(1965,2064626),(1966,3579078226246335963158),(1967,1002758937318736161087940681743),(1968,1139547609419391129),(1970,1982698),(1971,9335110971468507898056),(1972,136126905203972540194504757103782497804303),(1977,23878683284360327426474001),(1978,1139543212647907409),(1979,9150404794861318774800),(1980,792356585258722879859044245536),(1981,1292595222710714416),(1982,279807093454708262015361998880),(1983,1134986277444886544),(1984,1080949679992332315),(1986,1292663392767180848),(1987,123314123386407213708361757),(1988,1916995),(1992,1085497268139008167),(1994,9335137998013738647697),(1996,66497856833787026402918545),(1999,134702188298408),(2000,102265185853575),(2001,6863008500583537827867),(2002,66498483964537087903039633),(2004,76472675437228434505547921),(2005,55617266144289887205113992),(2006,76472675473257231524511897),(2007,864776896872398881),(2009,1139539912099971242),(2012,864776900026572833),(2013,1612413468081176614),(2014,139104597156028),(2016,1121529912375025817),(2017,8154420235271450837128),(2018,16108044400),(2019,16913399920),(2025,65288783422209257534333078),(2028,58034269170230913495998497),(2029,98967926169768),(2030,128105185681579),(2032,931005871798895159290219675704),(2033,1139535513248047272),(2034,3579078221848289452046),(2035,15705358438),(2036,584374196584054767858239045771),(2037,869295894763380881),(2038,7600896314764337471503),(2040,1135009372759752872),(2042,16912613392),(2047,1982650),(2048,711652310518341665),(2049,12483493912),(2050,16241590296),(2051,98967590600794),(2052,711654513232846881),(2053,9150422813660022513722),(2056,8634085138376321482785),(2058,9150593986187239162008),(2060,869298643206905946),(2062,76473450479738993033724076),(2063,8929151952371149709393),(2064,7121285486749087408273),(2065,1103514965116649679),(2066,127008090218646),(2067,1058470170803527819),(2068,138551350747200),(2069,13825949774),(2070,16107651184),(2071,1040450825162973326),(2072,70125667485965818562920584),(2073,8855504605810728960144),(2074,58337459990950886725853323),(2075,837701418608730139),(2076,837755296490446875),(2079,7121285486749087408281),(2081,12322861933837510909966),(2082,111230326070529735120338992),(2083,130304208887976),(2085,12483428368),(2086,711652313672663073),(2087,128657894359136),(2088,10551947454772330766350),(2089,86447125038232174110588975),(2090,9297870667660967288857),(2092,1094498966211584147),(2093,36574286196933771584536624),(2094,8264843959342521901081),(2095,14496096279),(2098,15436562534),(2101,13208765039629923311714),(2103,864778000075071521),(2104,864793393640513569),(2105,7084387477404552478753),(2107,2064567),(2109,16242032718),(2111,12886425664),(2112,62870636635067122243977356),(2113,102264380407942),(2114,16644522104),(2115,55616380669045303061651592),(2116,76473708761179823500034248),(2117,5132063720829772909827384875278486),(2118,74962367019223544285446278),(2119,74962293200719307437891782),(2120,76473708761179823164465352),(2121,1085496716705276043),(2122,76473450479738993235148974),(2124,119311173255368),(2125,71335294236807155986841738),(2126,1139544861915750605),(2127,936862535571259531),(2128,1094498418536603798),(2129,76473745650164372164280527),(2130,596758434229898198144056254608),(2131,34154552733070276633559054),(2132,1040450275071049862),(2134,1058472920522293455),(2135,586820152796741659992583954464),(2136,1053969321230467279),(2138,7674777882052298899627),(2139,5050921698178590417467968480026775),(2141,8855121781696299016225),(2142,74962256293718157952106630),(2144,8744815161659289624774),(2147,1013430876934234265),(2148,123709823377561),(2149,1139534414676066464),(2150,118761350373577),(2151,136904298954912),(2152,1058448728246075526),(2154,534854175943384603354314457224),(2155,9335137998015013961932),(2158,38219483530618670629929661365341126678),(2159,14496686215),(2160,864777996384026657),(2163,711654509071835169),(2165,98416962232458),(2170,1008911880251195425),(2173,1085466478122246234),(2174,9150670554528803823816),(2175,1085496717645291693),(2178,1121520016233603229),(2182,1302574),(2183,71335294236807155785498762),(2184,1080977166776877137),(2187,112163676168327),(2188,8966135552099978002614),(2189,1916987),(2190,16926990787607296603275286)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14fa4b8c21f1cc1 0xa6c544453f97ee 0x199c52d49979e6a 0x2f161118bc497d3) (w 0x401a5ffc469222d 0x13ca602ce150e46 0x309e3018c0b8b7a 0x30de391907b203e)) (q (w 0xc3c72a87691019 0x20244f24c39813e 0x1d244ee86d90862 0xca470a840f1cda) (w 0x30dc33a89971e6a 0x13243b487f9101a 0x26fc4c289091ffe 0x1a4c83d809f0e46))) (q (q (w 0x2a7233acf5b1eca 0x3ffc33a88098852 0x7742e18da48ceb 0x2034401879515de) (w 0x1c8c33a89d71caa 0x3ffa33ad07b013e 0x31dc2f04c378852 0x6bc2ac810d187b)) (q (w 0x1402d80510b8a 0x92c3d287790556 0xff416282850eb6 0x1e1c3e784490896) (w 0xbc43c689f70ffa 0x3ffc1ec8dab0ed2 0x26144848f650ce2 0x7c40bf84c9137e)))) (q (q (q (w 0x1782086c7231176 0x21e448b9005079e 0x3d6c7ff808d05d6 0x298408641af8992) (w 0x171c4eb81af1b56 0x3d6c2f388bb03e2 0x2b645a4410d8e46 0x6be56085df1ab6)) (q (w 0x295c0438b791391 0xbac0ef428585de 0x47473181210cf2 0x27dc26481a5050a) (w 0x250c63b87cf1452 0x3d942358d5b13ae 0xe8470542859eb6 0x3d6c3258f6485d7))) (q (q (w 0x171643f88ba8ab3 0x179c1178e6316e6 0x183430a8a990f7a 0x11a45fe819b134e) (w 0xad405b8d69054a 0x3d6c47b8fff1eca 0x1ac414580748c97 0x20c406280c70896)) (q (w 0x12dc25d87750f9e 0x2ab47b987b31452 0x10ac4f48a9d05de 0x192c285853713ae) (w 0x2424338907b1ad2 0x21e40cd89a7137e 0xad405b82a511ee 0x29fa063cfff1eca))))) (q (q (q (q (w 0x22ec0bf828b811a 0x2a741118e630992 0x31c3df8abf11aa 0x3ffc15282b5016e) (w 0x21e40cd89a71eca 0x1d2063cf5b11ee 0x31435884b70976 0x26fc4848ea3155a)) (q (w 0x1ecc3ba88791ee6 0xbbc51488310f9e 0x1cc27940759ad2 0x21e44df89091ad2) (w 0x10cc49440739d46 0x1a1c25a8073018b 0x41ec7b286711ffe 0x12de2198ffe80e7))) (q (q (w 0x12dc05b843520a5 0x1a34358883b0f2a 0x22ec7ff8a9d00e6 0x23dc4eb8ea30bce) (w 0x43414544bb9eb6 0x179c11186128c97 0x5fc0868a7e8eeb 0x28a41d785fa821b)) (q (w 0x30f21d7c2ef00ea 0x355479a45fb8336 0xa120d7c1af132e 0x141c80284a30862) (w 0x27c43c907b122e 0x5fc086864b010e 0x13240cd89a71ffe 0x18342f388bb1582)))) (q (q (q (w 0x2a743d38f5b0ab2 0xecc38a89dc821b 0x20ec3ec8a5d072e 0xa94039868d0d62) (w 0x269c7b28671075e 0x35a483d84c90336 0x28a43e7831480e7 0x31c17780751286)) (q (w 0x1cc44f84bb054a 0x12a443c907b1ad2 0x27b445d8e4f034a 0x19c42f385df1582) (w 0x66c7ad89a71eca 0x142c4eb8a9d0992 0x86c8294075821a 0x20ec3088bc50f2a))) (q (q (w 0x1a643588bfd08de 0xacc6b48b4d0d1a 0x3d6c7b2891710f2 0x142c4eb84c90336) (w 0xbac4a140c7a0f6 0x22ec10b84311cc6 0x12a429c8d6900e6 0x66c7ad8fff094e)) (q (w 0x2d32039c50b0992 0x21e46b485430d32 0x142c4eb8f651eb6 0x1fe42b0421ba0f6) (w 0x2614484809f0ed2 0x2372142c19b137e 0x393c142812f043a 0x31c80280730436)))))) (q (q (q (q (q (w 0x66c7ad8f4d20f6 0x1ce28589d70992 0x35443a390231d25 0x1acc35886410d1a) (w 0x398c04687691076 0x14b40978879023a 0x142c03a8073034a 0x261448489d7021a)) (q (w 0x13240cd8f5b137e 0x2d042244073953a 0x41ec43c8d6907e2 0x14dc295853d0a8e) (w 0x3d9434984c90a16 0x277c0d740759eb6 0x183430a8ac11486 0x1cc34980750ab2))) (q (q (w 0x66c7ad8f65153a 0x1ce7ff842905ce 0x31203ac3a10bc1 0x29ca039cfff00e6) (w 0x2aa2063c3a3159a 0x265c45d850b0b9e 0x1d3470a83f1082a 0x3d6c7ff86931a82)) (q (w 0x1cc4d989a71eca 0x43625b80b70992 0x1a3434986b113ad 0x11241f8874d025f) (w 0x203440387d91626 0x13247b28f5b0c06 0x269c25b80b70b9e 0x1cc4d987a703fe)))) (q (q (q (w 0xe5c789889e835f 0x10fc2258c7715ce 0x191c4e4421b9286 0x21c3108b6d0eb6) (w 0x1f3c4fb8dab03b6 0x261448486410436 0xff44a1817f137e 0x2db44e4421b8802)) (q (w 0x1da402a81db010e 0x20ec3ec876b0f2a 0xff4200821b0d5e 0x2614484867107b2) (w 0x19d40bf84c9137e 0x26cc4d381ff0b9e 0x3ffc218894300e6 0x3d9434989d70d1a))) (q (q (w 0x157c57140559eb6 0x1e1c6d581b10c42 0x2f2c3e787d113ee 0x146428d80551db6) (w 0x3d947ad869313ae 0x13244df89851212 0x1cc4d985cf03fe 0x10c44a189a702fe)) (q (w 0x1cb45e540559ffe 0x1d3434283f10c3e 0x19d477c84c900aa 0x1e9c4d381ff0b9e) (w 0x12dc05b80731366 0x6bc2858f651eb6 0x7fc54f867480ab 0x177403989b3134e))))) (q (q (q (q (w 0x37c20d7cf5b1176 0x3c0ce83ef1b6e 0x3ffc20a850b035e 0x2dc2d78f5b0bba) (w 0x15445d87a7096e 0x3d940978f5a835f 0x201c589874d025f 0x2dc26481af0c06)) (q (w 0x26cc3d381ff096e 0x15445d841500e6 0x30120d7cfff1eb6 0x5cc0b780430226) (w 0x46c0a6889f043e 0xe5c43c81db0c0a 0x2f443ca8aa30b5e 0x275c41d88390ca2))) (q (q (w 0x1d343468693025e 0x2dc2648f651a82 0x26cc3d381ff096e 0x15445d841500e6) (w 0x12ca0a6cfff1eb6 0x202c333804508fe 0x444379846f1c2a 0xd920d8c1150226)) (q (w 0x744405870901aa 0x87c0d88d9f0396 0x2643a941b1882a 0x1dfc0ee80e90126) (w 0x17ec3e787d313ee 0x2b8c0d8900500ea 0x17742d7907b10f2 0x275c5f0851d0a36)))) (q (q (q (w 0x1d343a586990d26 0x24247b28f4d1a82 0x132421f89bf130a 0x1e9c0ff84b7016e) (w 0x3d6c20a80731366 0x17e403ac50b1ffe 0x17042e585c9029a 0x22ec03989b3134e)) (q (w 0x2dba02ac1af00aa 0x11bc079827f01a6 0x1bac61685050a02 0x1d2c34c867f0362) (w 0xfc44d780430e9a 0x99433c87ad113e 0x38544a1872d1392 0x10fc7ad8d430862))) (q (q (w 0xae415280b70992 0x275c7ff80550562 0x1e9c0ff84b71eca 0x3a62c780731366) (w 0x1f646d680e715cd 0x3a4012872d103e 0x142c05b843f0ce2 0x41ec7b2851d10f2)) (q (w 0x7fc25b89d70a26 0x39e03989b30f4e 0x1da43a680871ded 0x18045e5880d07e2) (w 0x1d445d40e983fe 0x3a42e085c90b9e 0x1464289907b01ce 0x24247b28f5b13ae))))))) (q (q (q (q (q (q (w 0x13244d389bf130a 0x26cc3d384b7016e 0x1d6285805500e6 0x3d947ad8cbd0219) (w 0x1d3203ac07501cf 0x180c09785cf0aae 0x3d6c7ff880d1076 0x12dc05b84c9134e)) (q (w 0x1cc4d987a703fe 0x4e41dd407580ea 0x1bac2bc8e1515ce 0x227c0648a4f0dde) (w 0x1a6433f85fb0a0a 0x21e483d874d0e96 0x1ccc043809f07e2 0x1f643b587690892))) (q (q (w 0xac407389d700ea 0x1e9c0ff8055054a 0x10fc25b80b70992 0x24247b28f5b1ffe) (w 0x1cc4d989bf130a 0x31202acfff1012 0x3ffc61b8a9d0992 0x201c589812e80eb)) (q (w 0x171c03989b30c06 0x1712062c07500aa 0x21c0558e630e9e 0x142c28e88790a0a) (w 0x275c7be907b018a 0x3ffc34686930cfe 0x26cc4d38f651eb6 0x1d402a85c700e6)))) (q (q (q (w 0x29fa064c2a5016e 0x5fc72984d717a6 0x1d3c45d8af90bde 0x269c7b28fff0cea) (w 0x1d42e380731366 0x1d242ba82a5016e 0x3ffc0e080551eb6 0x2a74064c0c901cf)) (q (w 0x3a67ff8433186e 0x92079c43115cd 0x142c79a89d717aa 0x163c4fa8aa30c06) (w 0x11245e587cf0fae 0x109c54e810d9c2a 0xfc420a840d081e 0x26cc33882b101d2))) (q (q (w 0x15403a85c700e6 0x3a67ff8f5b1eca 0x105420984270219 0x19c47ad8fff07e2) (w 0x171c03989b31eca 0x43621f807500aa 0x187c23e865f0965 0x15d4342846f008e)) (q (w 0x1546588bd50e7e 0x11e7b28f5b1df2 0x27d455180250c01 0x3cc012c7cf0fae) (w 0x144c43c907b008e 0x2044eb8e150a3a 0x26cc338850b1e6a 0x10cc05b85c700e6))))) (q (q (q (q (w 0x3ffc7ad8f6500aa 0x1022040c43f01d2 0x1ac435982cf051a 0xd740d5873d13ae) (w 0x112422585ef08de 0x1f6458984d70aea 0x203440386870e92 0x4340408603018a)) (q (w 0xf647b28f5b1e9a 0x26cc4df89091ffe 0x1d402a85c700e6 0x39b4079408181d2) (w 0x26cc0628f0b021b 0x10cc05b807500e6 0x3167ff8f5b081e 0x227c39f85b90e21))) (q (q (w 0x17ec0868ae7072e 0x10c405b80750896 0x3be47ff80550866 0x204062851320f6) (w 0x3d6c03989b3087e 0x1aba074c0e91eca 0x39b4172868d16ea 0x945898aa30dda)) (q (w 0x31407487d50fae 0x1cc4d98f650ce2 0x10fc03a80550b8e 0x3167ff8f5b0102) (w 0x3a679a873d0a8d 0x20420780c513ae 0x20247b28f5b1ffe 0x20247ff40819ffe)))) (q (q (q (w 0x1f5c6ae8996818b 0xfc420784491d6e 0x1cc4d98fff01ce 0x31403a80550b8e) (w 0x39e7ad8f650d26 0x250c3ce83a31a71 0x13ac084843113ba 0x26cc4d38fff0cea)) (q (w 0x10fc03a85c700e6 0x2d2430f80b7018a 0x1a4c34384d7178e 0x7047b28f5b00aa) (w 0x38ea073cfff01ce 0x3ce443c811f096a 0x104c1948e9921fe 0x3d947ad8fff01ce))) (q (q (w 0x1542e380731366 0x2dc062843f0102 0x11f477989d081cf 0x10c4342861f0cb6) (w 0x10d47318675149e 0x1a1c2ba84d708de 0xac45ed869b0e92 0x3d6c7ff82530826)) (q (w 0x1cc4d989a71eca 0xce405b80550b8e 0x204062843f01ce 0x11c4f68714821b) (w 0x1cc4d989a70cea 0xce405b80550b8e 0xcd4064829b1dd2 0x20421f80e7021a)))))) (q (q (q (q (q (w 0x11e7ff81c1018a 0x109c5e5858f0e2d 0x3ffc02383f1082a 0x171c03989b31eb6) (w 0xa6c774807500aa 0x10fc073810d066a 0x2b82023c081018a 0x11c07987d7004a)) (q (w 0x3ffc05b80e713ae 0x1cc4d98f650ce2 0x31421f80550b8e 0x960cd8fff0866) (w 0x11e3a089c52089 0x3ffc20784131809 0xe1c13c40559eb6 0x187a039c0310522))) (q (q (w 0x256c27f86850c7a 0x1d343a486870e0e 0x30141e882b10d36 0x3d947ad8fff00aa) (w 0x7dc5ee4075986e 0x2eb459689a08103 0xf344d486f10d1a 0x398c05f8081200a)) (q (w 0x2dc7ff843507ce 0xcf461b8a9d010e 0x26940078937072e 0x1d414b829f1c7a) (w 0x12dc03983530026 0x1c8c7b28f5b06ce 0x30244d04073804a 0x1d649b90a704ca)))) (q (q (q (w 0x7ac8708ac51339 0x204275900500ea 0x2dc7ad8e63017e 0x30dc54e8087096e) (w 0x1d60128723126e 0x1ca062ce3d1349 0x2bb2039cfff0862 0x2672064ca9306f6)) (q (w 0x87c111886f0be6 0x15bc3038dde81cf 0x5c42c780e7183e 0x1da4802880d02d6) (w 0x25e44cf8f5b05d6 0x24dc039808711f2 0x349c73180250e46 0x3c041a9836b1b66))) (q (q (w 0x2a741878027005e 0x39e25b80b7186e 0x2e32040c3a10101 0x3ce0b5816f095e) (w 0x187c31e84a50be9 0x20ec3578641167e 0x39c3b488fb04f2 0x25e44cf80f303d6)) (q (w 0x204802807311f2 0x21c19e89371cc6 0x2694187836b04aa 0x2a74012872318c6) (w 0x307c25b80b7186e 0x1d2434c868d06a6 0x3d947808d271b66 0x71c2d940e79eb6))))) (q (q (q (q (w 0x26a41d18bef03d6 0x289c032805d0e22 0x39c08d802f11f6 0x3d947ad87490d32) (w 0x398c040900500e6 0xcf40128723126e 0x349c0438c37153a 0x3c041a9836b1b66)) (q (w 0x5c4067816e81cf 0x26a41d18074819f 0x33c5e385b9134a 0x3dc05c80bf1df2) (w 0x3c009810501fa 0x398c040900501ce 0x21c25b8f651eb6 0x1cc19e8c37153a))) (q (q (w 0x943918f01126e 0x3ffc1f68fff086a 0xae442c824280e7 0x19cc0bb811b07de) (w 0x12dc05b8f6514fe 0x267203ac073010e 0x4014073c86f122e 0x3d6c0fb81fb21c2)) (q (w 0x2a74012872301e7 0x3ffa086ce63186e 0xc1c55a407580ea 0xa941f780650342) (w 0x3ffc1ec807580ea 0x398c03980250e46 0x2dc61b8a9d061e 0x12f2097c10d096e)))) (q (q (q (w 0x41ec27b81398a1e 0x142c24c8abb08f2 0x23ec35886af00d2 0x99442c82c71342) (w 0x10c43d589370556 0x3a9c3af87e90fde 0x27dc0ee80ed00b2 0x22c43e7811b0046)) (q (w 0x3b6c5498aed1662 0x20ec09783f1082a 0xc3c08687690ff2 0x19c47ff83d91eb6) (w 0x23e44bc899f1eca 0x12dc05b80250e46 0x398c61b8a9d010e 0x3b603484668047))) (q (q (w 0x187c59883031e11 0x3b43438683054a 0x2dc1f88055132e 0x30dc54e8087096e) (w 0x4be7ad8f650d26 0x5366518b370175 0x53479a830300e9 0x4bc3a68c630aea)) (q (w 0x1cc25b8fff07b2 0x8c4d286931cc6 0x3d6c7b280250e46 0x6740e34023821a) (w 0x10c41d1893680eb 0xddc03a90e713ca 0x39b463189a90db2 0x32c87d80d300aa)))))))) (q (q (q (q (q (q (q (w 0x1a4c168852f065e 0x943918f5b1ffe 0x2fc05c8c37153a 0x12dc011800f0026) (w 0xa9477c40759eca 0x28a448382ef144e 0x297413287cf1342 0x2fc7b28f5b214e)) (q (w 0x4014011800f0026 0xc3c731893705d6 0x943918075134a 0x2a7404384b7016e) (w 0x16ac067410d986e 0x16ac07c412f8236 0x33a07cc11b025e 0x3be407a80fb0b72))) (q (q (w 0x3e433982a507de 0x40144d480c907e2 0x43417583970746 0x3d6c7ff8431126e) (w 0x398c03980871eca 0x3c00980bf0172 0x1d44d2830f0046 0x30dc54e80250e46)) (q (w 0x2672039c4b7016e 0x43848028075957e 0x2fc03981eb03ee 0x398c011800f0026) (w 0x12dc01287231eb6 0x3ffc21a8c37153a 0x1a4c35889a48047 0x13cc25a86870d1a)))) (q (q (q (w 0x943918f651eb6 0x144c187865080e7 0x3d62898a2c819f 0x3e60fc8e3317c9) (w 0x2792086c643175d 0x39b44d4812f8746 0x43842f3899c829b 0x394c28241718b66)) (q (w 0x18f433e868108fa 0x27c4d0907b0c72 0x3d947ad82ef14ae 0x12dc05b80250e46) (w 0xa9408e8e630046 0x18042e38db88337 0x1c544ce858f0b72 0xe8c80289a9122e))) (q (q (w 0x3d947ad844b18ee 0x12dc05b80250e46 0x1ecc5518c37153a 0x26720d7ca290f9e) (w 0x7ac2d990e10ff6 0x3bac2728db88363 0x26a438a8b9b0b72 0x112c63b83a3200a)) (q (w 0x8c25b80b71eca 0x47461b81b1153a 0x9439189a51eb6 0x1bac5d287148383) (w 0x18e44d0421b8e1e 0xe8c346867b106a 0x141c10d89a90de2 0x1ca10dcef90a0a))))) (q (q (q (q (w 0x144c3b487f91076 0x23e44bc899f013e 0x12dc05b80250e46 0x30dc54e811d1cc6) (w 0x36478581c0850b 0xa1483d821b0a16 0x2a7401180b71eca 0x6c40d7819b1052)) (q (w 0xce47748f5b023a 0xa3c0128723134a 0x30dc25b83350536 0x14b410d40d98606) (w 0x4014175809f20f6 0x66c06c899d122e 0xcd414d828f035e 0x8c05b8f651dd2))) (q (q (w 0x6c41818a9d1cc6 0x1c8c4d28f5b023a 0x30dc19c8829004a 0x293c5bc40d9896e) (w 0x4c4178bfa8337 0x187c237819b12b6 0x1d24342857509ae 0xac434d8da31e72)) (q (w 0x3d6c7ff833901b2 0x30dc01184b71eca 0x3660128723126e 0x53687d8ca30299) (w 0x1ef419990ff08dd 0x180c4ce419b932e 0x20340cd850b177e 0x3d6c83d809f0ed2)))) (q (q (q (w 0x23e44bc899f1eca 0x12dc05b80250e46 0x30dc54e811d1cc6 0x187a0cdc5c70606) (w 0x2a2485285070c6a 0x1b640a6819b166e 0x1a4c3a68c630aea 0x3d6c7ff81b101b2)) (q (w 0x2a7408e80231eca 0x943918937186e 0x13cc27c907a81b3 0x187c25a808d0c7a) (w 0x2d24343886f0a16 0x3d6c34990fb132e 0x2dc01287231eca 0xa6c08e8e63096e))) (q (q (w 0x27c27b414d851e 0x1fbc02d84bc8337 0x1db40cd850f10da 0x269409c819a835f) (w 0x1cc31e814d08e2 0x99415280591342 0x2bb459881dd0fde 0x3d94338809f0eda)) (q (w 0x12dc05b88f912f2 0xa6c20789371cc6 0x2bbc4fb8055051e 0x11243ea8b130f9e) (w 0x3ffc7ad841521ce 0xc0c08e80250e46 0x30dc54e80d907e2 0x1a34547904480e7)))))) (q (q (q (q (q (w 0xa945a48685200a 0x99452b861f079e 0x398c25b80b70c56 0x15414d8297126e) (w 0x1f5458987cf1452 0x3d6c20a90e70892 0x47401287231ffe 0x2a7406c83f10606)) (q (w 0x1c8c5378f65186e 0x4e6039907b004a 0x2d24342868d008d 0xf3c15290051df2) (w 0x187c4d0826514ae 0x1cc83d81390c7a 0x1f3c3ea8a291626 0xa5c14d828f0892))) (q (q (w 0xfc420a805521ce 0x3d6c7ff830301b2 0x398c25b80b71eca 0x24dc61b8a9d023a) (w 0x2c1a023c0250e46 0xf145474073811a 0x3667158723200e 0x39b437686991389)) (q (w 0x187c06c4139878a 0x269433c90050c56 0x47473180471c7a 0x2a7425b80b704ca) (w 0x943918937186e 0x3667ff8f5b1eca 0x1d60f590e100e9 0x284452785b91455)))) (q (q (q (w 0x296c06c414d8a0e 0x38f44d28679200a 0x2a7408e8e631eca 0x2dc1328047186e) (w 0x943918937096e 0x16e46b940d99eb6 0x141c25f84a9023e 0x706275862b0a12)) (q (w 0x48410dc3a10701 0xbc422181de850b 0x18bc40f876b0f2a 0x9941c183810d8e) (w 0xace2d5858a851b 0x41ec04f828d0236 0x190414290050382 0x8c7b28f5b01b2))) (q (q (w 0x30dc54e811d1cc6 0x24dc25b80b704ca 0x401206cc0250e46 0x398c08d81210566) (w 0x943918937023a 0x5341e69006850b 0x7044378e2b0272 0x2ddc0ef907b011a)) (q (w 0x3d6c7ff899d21c2 0x2dc01287231eca 0x4747318023096e 0x2b6c315861f186e) (w 0x4e614280d90f8a 0x4e20e0c1fb05c5 0x7044378f5b122e 0x3643e28adb050a))))) (q (q (q (q (w 0x4747318c37153a 0x9439184b7016e 0x26947ca907a8273 0x7dc33c8b77051b) (w 0x7044378139200a 0x3643e28adb050a 0x4747318f651eb6 0x9940238c37153a)) (q (w 0x1c8c49b84b7016e 0x297414640d9804a 0x21bc7b28f5b16ee 0x398c25b80b71dce) (w 0x1c8c61b8a9d023a 0x39744d24139804a 0x26743a688630d1a 0x16cc8708171082a))) (q (q (w 0x2c4c56d87cf0272 0xe043e187c51592 0x4747b28f5b1ffe 0x12dc05b8265008e) (w 0x24dc61b8a9d0746 0x39a09cc0250e46 0xf520b8c1fb21c2 0xa16186808d158e)) (q (w 0x31632086430189 0x3cd429a82d11895 0x133c7b4428d8d26 0x429c65d85950b22) (w 0x26941878c8f106a 0x267c165899d051a 0x21bc08d88f912f2 0x31413283a3050a)))) (q (q (q (w 0x4e4090900502e2 0x18ac30f80d91352 0x12dc05b8f651eb6 0x30dc54e811d1cc6) (w 0x11c0128723126e 0x2b8c753862081b3 0x3e1c4fd85d90132 0x105424e89f71162)) (q (w 0x29743288cbb0f9e 0xc3c47c8979133e 0x350c60241398ab6 0xe8c80289a91752) (w 0x171c6a081390742 0x2dc7b28f5b1ffe 0x438454e8e63096e 0x943918c37023a))) (q (q (w 0x127415b41398b1e 0x1acc1cc83a3073e 0x1f64589844b1db6 0x4e4301880d100e) (w 0x2a7418789a111f2 0x47487084b7016e 0x4e60128723186e 0x144c146c50720f5)) (q (w 0x26a2159c0230a16 0x4014437907b029a 0x23404f83970746 0x1f643b4844b18ee) (w 0x18143c9880d0c82 0x3d6c87082b30272 0x23e44bc899f1eca 0xc3c08e8e630046))))))) (q (q (q (q (q (q (w 0x12dc05b8c37153a 0x94391893701b2 0x1b640648bf48273 0x35443a383f11352) (w 0x182c0d286091af6 0x21bc0468abf0a0e 0x16a466f414d922e 0x53483d8b4d1582)) (q (w 0x1ac4359868d0c82 0x21bc04687691076 0x25e44cf8f5b122e 0x474731802311f2) (w 0x30dc54e830f1eca 0x3644d084b7016e 0x1c8c09c899d126e 0x29c483d414d804a))) (q (q (w 0xbac773809f10de 0x53480281210742 0x24dc08e8e630046 0x2dc61b8a9d061e) (w 0x1c8c09c899d096e 0x8c146414d804a 0x21bc48b90048047 0x8c04f851705d6)) (q (w 0x398c7ad814d0a16 0x30dc54e830f023a 0x267449b84b7016e 0x53601287230272) (w 0x2a7408e80f31cc5 0x3ce0128723186e 0x21bc83d852d0045 0x94391808d013e)))) (q (q (q (w 0x47473184b7016e 0x15ac5a587ca8047 0x3374437811b1582 0x245c2c58cdf0b0a) (w 0x163c01182eb200a 0x4e44ce80f3029a 0x12dc05b8f5b061e 0x30dc54e811d1cc6)) (q (w 0x1c8c06c89a1126e 0x1547294023804a 0x1a4c79a873d1e12 0x3644d08023134a) (w 0x943918f651eb6 0x35dc0df4023808e 0x394c02a8f090c3e 0x3d6c3498f350e7a))) (q (q (w 0x11e01180471eca 0x11bc37583cd0e2d 0x3be432089a90b72 0x27d483d86311602) (w 0x1eb43e7809f054a 0x1548738edb15da 0x3d6c7ff83f1082a 0xc3c01184711eca)) (q (w 0x2dc1328679200a 0x269408e8e63096e 0x24dc61b8a9d008e 0x42ba02ac0250e46) (w 0x3664d486f10746 0x3647b385b11ae1 0x268430f89a500ea 0x207c6a4407584aa))))) (q (q (q (q (w 0x5c43b480d914b6 0x95403a907b013e 0x25e44cf8f651eb6 0xc3c011847111f2) (w 0x2dc1328679200a 0x269408e8e63096e 0x24dc61b8a9d008e 0x9439189a100aa)) (q (w 0x1d6715900680ab 0x2c0440f81711429 0x8c2388f5b0746 0x99433c9005061e) (w 0x47473184b7016e 0x30dc54e8047134a 0x3660128723126e 0x3d8403a8be900a9))) (q (q (w 0x3d947ad8fff0b56 0x99433c90050c3e 0x47473184b7016e 0x30dc54e8047134a) (w 0x268406c89a9126e 0x18fa02ac0250e46 0x112c3e78aef035e 0x121483d4075861e)) (q (w 0x3d94338807501b3 0x47473188f912f2 0x11c4d2802308e2 0x30dc54e80250e46) (w 0x1d602a84b7016e 0x39a09cc91710dd 0x1fe431f85130a2e 0x267c7ad809f0ed2)))) (q (q (q (w 0x47473188f912f2 0x2694187802308e2 0x401425b80b7008e 0x2a7407980750742) (w 0x943918937186e 0x10c4011805501b2 0x282461440239ffe 0x27b478e40258632)) (q (w 0x234c0fb8b14808f 0x227a02ad06f112a 0x36645180758e32 0x358464582271e89) (w 0x3ce73b88d281cf 0x4765bb8af70335 0xa9c534819f0779 0x27c46b414d83d6))) (q (q (w 0x2d9468389b082e3 0x278c7678072835f 0x141a146c1d310e2 0x2b02159c50909aa) (w 0x14ac55c86131216 0x2cdc84f8a7a856f 0x154c09e858c85c7 0x287452e42e5890a)) (q (w 0xd4e6f58a5c866b 0xabe20982af07dd 0xc3c72e867714ad 0xd9e04f876886cb) (w 0xdee186808d1465 0x4221c3c91710e9 0x8d2084c4eb1962 0xebe07080df007e)))))) (q (q (q (q (q (w 0xeee18c8f7b1851 0xef61f784331a35 0x116a1e2c54b13f9 0x21a2213c32b078e) (w 0x13445688cb03de 0x3ebc393809c809b 0x43843939010813b 0x110e57e85f7086a)) (q (w 0x7dc0fd83871135 0x25b457e843511b2 0x42a1c3c4430076 0x22c410182070272) (w 0x10d40d8413992ca 0xe1c3938139082a 0x10a457e84430076 0x11b4671413995fa))) (q (q (w 0xb7e35b82de8363 0x3832024c5250091 0x8ac21343878562 0x109e10a88448457) (w 0xbaa233c429139d 0x7ec14242eb83ee 0x11fe2358c46850b 0x43f2252c52b1b35)) (q (w 0x189441044af88d2 0x47e35b811e896f 0xf121bdc1fb06f5 0x11ac6c843c5801a) (w 0x13262db90b68977 0x14fa287c69f0e99 0x145c1dd451988d6 0x3e60a380f88777)))) (q (q (q (w 0x2f4228dc1ff1871 0xf74411453f8622 0x4ae37b812a8aaf 0x12ea2acc1fb0f15) (w 0x14ac0ec44bb8a76 0x1466236851883b3 0x3d1a1ddc1fb0775 0xc345ef41398272)) (q (w 0xf04008453b811a 0x1354306455f878e 0x16be710803a8ac3 0x16c6209840f1d3d) (w 0x16ce3a584e31c85 0x197432d85b108de 0x19240ef45b98dbe 0x17765a888c68b8b))) (q (q (w 0xd6416482830811 0x29741df42c98896 0x2bf43158463096e 0x1b4c421861d0dba) (w 0x1bfc14486d90ec6 0x1cbc36188470e02 0x4e42258f651e8e 0x17862198afc88c7)) (q (w 0xdf417485f3816e 0x17d67b286c30eba 0x48c2fa83090be5 0x27dc56481db03ba) (w 0x112c1fe840108c6 0xefa231c139088e 0x17ee4c985f9813e 0x187457e861f951a))))) (q (q (q (q (w 0x46c04386d90da6 0x28640ed81dd0dfe 0x118c3e787d313ee 0x267a231cf650272) (w 0xb3423189bb0e4e 0x9aa231ce392236 0x1d743d18a5d0006 0xff42008797096e)) (q (w 0x112c312849d0512 0x1f3c37e837f088e 0x1e3c4fb8a190eca 0x187a001c1db223a) (w 0x76c0ee811b010e 0xdf2135cafd0272 0x1d743cb8a5d1a8a 0x189424e8289096e))) (q (q (w 0xc37e8123024a 0x111c20083fd0896 0x29cc09183428007 0x1ee43cd8283223a) (w 0x157436e883d107e 0xff420080030c52 0x1d943e784470896 0x9ac3c789f71432)) (q (w 0x4e47b286c30c56 0x38e41668f470e5e 0xe2318afd07b2 0x21aa135c265077d) (w 0x18841ea89931dae 0x2b6c0ee85f3013e 0x3f141358a730f8a 0xa24321875b0eba)))) (q (q (q (w 0x100418186250c82 0x111c22586fd07fa 0x4e436187cf108e 0x3f9c57e83d9059a) (w 0xc30e86d30db2 0x18ba141cf651c72 0x24c2fa86230c4a 0x10041df82e90612)) (q (w 0xf6471c82cd07fa 0x2cdc35f428995fa 0x10cc05b809f1326 0x1bf432086431f8a) (w 0xa2422387d31432 0x2bf431681390606 0x1b4c36c8f471fce 0x422a144cf650c3a))) (q (q (w 0x190c7e285fb166e 0x112c3e98a190dfa 0x2b244fa81dd0512 0x48c092828313ee) (w 0x1bdc31681390236 0x3d1c7f382cd15fa 0xc30e86d30db2 0x4472141cf651c72)) (q (w 0xc7f3828304d6 0x38e409c8afd059a 0x240439388f88007 0xe8c16640038006) (w 0x10d4737426b9c72 0x9ac0018afd0507 0x22dc39388b08007 0xba621a8afc8513))))))))) (q (q (q (q (q (q (q (w 0x45c0aa81610b0d 0x2e1401681cd039e 0x91c037806100ce 0x33446e98c7282ab) (w 0xb6413c874d005a 0x55400982bd04a6 0x1b9c30e890307de 0x38e431686d50dae)) (q (w 0x3d947a384150866 0xb43a5415595fa 0x58630e86c9170a 0x118e01689ef19a1) (w 0x21d4145c30d0515 0x7340e78117043e 0x1840b08d0108c6 0xfbc64682a500de))) (q (q (w 0x154c408819f055e 0x4e421980b702aa 0x2bf420a8f650c5a 0x12ec43a41179e8e) (w 0x4423783d50906 0x293434f87cf0b1e 0x7747e289f7114a 0x2404397809f0aae)) (q (w 0x1d2c373874d1376 0x3d9457e8289082a 0x73e5278dac82c3 0x21d45a1808d09a1) (w 0x2dc0b08993039e 0x3d9431681390866 0x2bf471c82cd04d6 0xa2439381171e8e)))) (q (q (q (w 0x58600182e91cde 0x16647e286ab03b5 0x131c0858a7b0242 0x17ac2438bff0076) (w 0x5840168cd10bce 0x4e43938117001a 0x9ac7b28f470c5a 0xba47378e39059a)) (q (w 0x3e208bc0030512 0x2ffc01d810b0242 0x3e62e38cd10bce 0x1d943e782c906fd) (w 0x76c88e878f13ee 0x344a0b0c1210d6a 0x22940ee82af810e 0x121c07c858b0b1e))) (q (q (w 0x42c09b82890dee 0x45c47c899f02c2 0xba47378afd07b2 0x1cbc1358003059a) (w 0x3e671c81391e8e 0xb2603f8a2702d9 0x34aa24ec5f903b9 0xf547e2886f15f6)) (q (w 0xc0c2f080b70aae 0x12744fb87cf0896 0x3d9431680f91326 0x23e44cf81610216) (w 0x39bc57e83d9022e 0xc71c82cd05d2 0x4e47a3872f04d6 0x87c145886e81f3))))) (q (q (q (q (w 0x1840338463039a 0x154c15288fb00de 0x2ad40aa80b707de 0x58408580f90866) (w 0x105408b88f9133e 0xb3473783d90512 0x9ac00182e915fa 0x38e47a3872f0272)) (q (w 0x1b645b540039eca 0x45e214836081f3 0x16c2001c00315fa 0x55630e8afd1862) (w 0x55478d85eb1bbd 0x3afc2be8cb10b46 0x2a4430e85b915ea 0x2bf44e98ae90dbe))) (q (q (w 0x3d947a3862d0006 0x138c08486a48007 0x3c6c7218a85005a 0xfbc7b28f470dbe) (w 0x2bf400181770852 0xef46468b8482ab 0x1d24542861d005a 0x3d947a386d30e96)) (q (w 0xc0bb843307de 0x305c2d7416195fa 0x1b24639828b8b1e 0xb42e386d90c3a) (w 0x40bc65b42e99eca 0x375c6f78485001a 0x171c145449d9bba 0x19c86f824e8517)))) (q (q (q (w 0x27bc72944b7991a 0x291a25dc06f1afe 0x12ec1218b531ca6 0x1b5c2a9828b096e) (w 0x4e4016873f05d2 0x10cc1f78f651e8e 0xd840aa89d304d6 0x2bf400181770852)) (q (w 0x1412145c1610db2 0x2c22174c9ef1846 0x28a42c587cf19e2 0x99417c82f30236) (w 0x3d9431681391fce 0x161225bc09f1e8e 0x12dc31b84810d92 0x42a25bc6651eca))) (q (q (w 0x2c44513830305d6 0x3f1434f846f096e 0xba44c9809f10da 0x411c64682bd001a) (w 0xa2c3a683bd05b2 0x274c13581610dce 0x2dc1b08e6f02aa 0x10cc2148435054a)) (q (w 0x3d1c316813907de 0x2bf400181771eca 0x31ca0aace39059a 0x3f9c2c78ddd0d92) (w 0x274c13583650dfe 0xb347b286d90dbe 0x28643e78a291c72 0x3b6c3ea8b130fa6)))))) (q (q (q (q (q (w 0x3d1c57e840d06c2 0x4e40aa83f1016e 0x1ac4424886e82c3 0x12141e2850b149e) (w 0x2c4c0b086d30c3a 0x3b6c3e787d51452 0x3d943168139061e 0x2dc206836107e2)) (q (w 0x39bc0bf89a3001a 0x55420a8289086a 0x5860018f4715fa 0x1214145c47b2111) (w 0x3f1450f8b37078a 0x3d9400a862d02c2 0x3d1c0aa8413081e 0x27920b0cafd086a))) (q (q (w 0x1b643a0886f1946 0x18747f386d306f6 0xb347b2862d0272 0xa240bf83f11c72) (w 0xd841358003082a 0x3d1c57e8155081a 0xec60e8478857b 0xb662858bbf0c7e)) (q (w 0x1ae431e869f1bb5 0x18ac32c82d9161a 0x27ec09287e9057a 0x27dc5778aa316ee) (w 0x9ac22387cf0fae 0x18b409c8a1f13a6 0xfc471c82cd1eca 0x25e447c840d06c2)))) (q (q (q (w 0x55420a828902fe 0x39bc04f80031e8e 0x1242135cafd086a 0x32457687cf04ca) (w 0x9ac7e2830f1db6 0x268c0b08993013e 0x39bc0bf88f912f2 0xc09c8015086a)) (q (w 0x104c1f88e39059a 0xd8420a8289081e 0x3d1c57e8155081a 0x3242484161816e) (w 0x3b6c3e7830f013e 0x274c2dc8ebe8193 0x2bf47b283970746 0x16e46188ebe85b3))) (q (q (w 0x429c043902e877b 0xaca248c25b196e 0x1c04237858f070a 0x124431e86410cbe) (w 0x127416c83bd13a6 0x3f9c064899314de 0x38e41668f650c5a 0x401c4d1897911f2)) (q (w 0x58421a8e6f02fe 0x104c00184150512 0x3b6c3e98a19081e 0x3d1c57e840d06c2) (w 0x4e40aa83f1016e 0x187457489d28193 0x2c4c064862b06ca 0x3b6c3e787d51452))))) (q (q (q (q (w 0x38e416681391eca 0x2dc206836107e2 0x10d4737817f1346 0x2bf40aa84150512) (w 0x18f2064c0031e8e 0x121459b8659161a 0x9ac4e98993057a 0x401c0648fc5143e)) (q (w 0x18b421a8e6f02fe 0x103c20980031eca 0x2bf40aa84150512 0x2bf421980b71e8e) (w 0x32611486108007 0x40da09cc26f1b0d 0x23fc36a415582fa 0x9ae839895082c3))) (q (q (w 0xaf6804905d1129 0x6fc35e8fdd0d71 0x24da16ccdfb0d2a 0x7421b2c8930242) (w 0x68e0d481a300be 0xe1632c8f910c71 0x253207cc0f906c1 0xef6467898b0326)) (q (w 0x103e761903903b9 0x12462a9834f0dad 0xa9a25bc0650351 0x329a25dc1eb039a) (w 0x131e4d889b51402 0x237a0bcc17912e5 0x2b4c49744d18bba 0x25bc1d189d88aaf)))) (q (q (q (w 0x3a9446f45af9282 0xb6486b45b991ae 0x223407a896e8bbb 0x259c4b1896b12e6) (w 0x217c1d48e3681eb 0x231c46f888111b6 0x317a2f9c8d311ae 0x421a170cf1b05c2)) (q (w 0x87c45345f5825a 0x17ee51388a68bf3 0x187e46d809f1329 0x18864ce871d136d) (w 0x2c9a311c12d020d 0x18a636082651c36 0x72a315c6e71ce1 0x29e45ce41a38346))) (q (q (w 0x18ec7f341cb9cea 0x1c0412d86410c86 0x1f4c5648a1906fa 0x274c0f58447117a) (w 0x15f42d2861306be 0x137c1f8858f0b46 0x1d1c3a583611886 0xc19e8b6b1906)) (q (w 0x18c67a38fc5059a 0x96c1328dd71fcd 0x22f407c8b388c6b 0xb341d48f47108e) (w 0x2bf401180030696 0x1b340e5863081f3 0x2bf40018f470696 0x48414141cb8046))))))) (q (q (q (q (q (q (w 0x7ac07c8ac906fe 0x42c1d4858f067a 0xc1a582cd0b4a 0x168c4e98afd0046) (w 0x2fd207ccf47182e 0xd841f88415030a 0x1d1c64c874d0db2 0x3e43098e4f09be)) (q (w 0x163c7a38c17173a 0x169408583a90b36 0x8c001834b059a 0x3e62d189d315fa) (w 0x177c56081a51969 0x3d1c011802d0bc6 0xe8c08d8b54830b 0xd844e983f10b0e))) (q (q (w 0x326462f874d0d9a 0xd2c166833d0e8e 0xc0c2861103d6 0x3e47a3802315fa) (w 0x1b941f3874a8507 0x161424f863188de 0x1b3c0e546378c1a 0xa0c26f86370a9a)) (q (w 0x3d1c07c81850c1a 0x3e60118afd0006 0xdf41328269164d 0xe8c22387cf1592) (w 0x10cc0c180b713a6 0x33841b083f1013a 0x2dac3a58ca51906 0x153436686cf08de)))) (q (q (q (w 0xd2c1668f47067a 0xec57e80230006 0x2ddc1df409d81f2 0x2cbc0858ccf1cde) (w 0x1f145648adb108e 0x11ec4c9834b059a 0x120430e86d10db2 0x16142518af513a6)) (q (w 0xc7a385870236 0x3e401d802315fa 0x6161d181168307 0x8c001834b059a) (w 0x18fc1df41cb95fa 0x1bfc21a85fd1cde 0x2b240c187f5108e 0x1b640e5837f0f86))) (q (q (w 0x264c57a86d113a6 0x120423d84a30c3a 0xec1a582cd067a 0x11c42c3811b01f2) (w 0xc7a3809d0b0a 0x3d1c318802315fa 0x2760118afd0006 0x60e57e83e70005)) (q (w 0x1f0c5228b011fcd 0x10cc05b86350706 0xd2c166833d1876 0x161423885870236) (w 0x72e0118afd0006 0x1f0c5898c45022d 0x3d1c3a6868d15fa 0x45c0c2837e822f))))) (q (q (q (q (w 0x10cc55d80b71326 0x161c7e2811b0396 0x1b2c26c84df0d3e 0x1d2c3a689d30d9a) (w 0x27423481831e36 0xd2c1668f47067a 0xec57e80230006 0x1b3c639409d81f2)) (q (w 0x137476241178c3a 0x3486f8a4716a6 0x60e011809d005a 0x142c1c18c350c05) (w 0x11ec6f98c810236 0xd2c166833d08de 0xb408b8cff0b8e 0xec2148443013a))) (q (q (w 0x2bf40018f4701f2 0xc3443741858046 0x1ec456d82f11b56 0x5ba0e5c7c30f8a) (w 0xe0c1be811b072e 0x8dc040810b0396 0x21c05780a31cde 0x17ac28282890232)) (q (w 0x9140c284dd09ae 0x10a41b084430306 0xd1c7a3834f067a 0x2bf4001834b059a) (w 0x8c01680f90076 0x46604e85e1016e 0x45c08c8635077d 0xd2c166809d005a)))) (q (q (q (w 0x27657e80230006 0x18743658fbd18fd 0x10cc5cd80b70c6a 0xd2c1668f4707ce) (w 0x27457e80230006 0x289c34f8fc4822f 0x2041d1810b019e 0x1d3405b809f13a6)) (q (w 0xf9c2198e6f1e36 0xb3419e8f47086a 0x2bf401180030696 0xb404e80f90076) (w 0x110c08b80cf9326 0x2bf4011842906c2 0x42a08bc0f90076 0xe8c1d089d30b56))) (q (q (w 0xcf41b0844306a6 0x8c001834b059a 0x27407c803b15fa 0x2b2445e410b822e) (w 0xd8208cca730746 0xec2148443019e 0x33e0118afd01f2 0x3d1c08c8f1b13a5)) (q (w 0xc1a582cd067a 0x422208ccafd0046 0x334455d8ddf0dbe 0x242c08c856f193e) (w 0x2dc0858fc5019e 0x163c1f384331736 0x110c1b08117013a 0x3d1c07c803b0852)))))) (q (q (q (q (q (w 0xee0118afd0006 0x279c0ef8f850d0d 0x21a45348d8f00ce 0x69452788f11196) (w 0x21c86f8ae50a16 0x15344b785090a02 0x162c08d85850aa6 0x411c34540cf92c6)) (q (w 0x87c5fc410b8d06 0x2e62070c0e101be 0x206458041179256 0x10e4534411989ea) (w 0x61668a86868307 0x198401185a715e9 0x27b461041cb9566 0xbdc85a42378ade))) (q (q (w 0x42464f89ed1df6 0x318c16d86930d6e 0xb7c36f802d008e 0x72c0168afd09d6) (w 0x412a023c0231566 0x18040f5820901ca 0x1394317881d1546 0x72e23786410542)) (q (w 0x163c2b789ed1d7e 0x185c13282d70792 0x2dc74f8bb520ca 0x10647968df917b2) (w 0x11c2e3842b085a 0x22c4560899d15fa 0x9a601186df19a2 0xdd43358f3d1e59)))) (q (q (q (w 0x9a4212428384aa 0x11c57e828319a2 0x327c58b42698046 0x9a45428aeb176a) (w 0x1b7c57e80470e56 0x1802134c7450046 0x82c2c78ebf190a 0x2bac83f8bb50cd6)) (q (w 0x1b7c1298a851af2 0x72a144cafd0046 0x27b4832861704ca 0x3afc4928eab0b1e) (w 0x3cb46fc8bd9016e 0x10ac21683c917aa 0x254414484251c2e 0x1d1414182691156))) (q (q (w 0x2bf402385c707e2 0x8c36f8ac119a2 0x15a45f58d708397 0x2b040e58ddf0ade) (w 0x1b7c0238afd19a2 0x313401641cb8046 0x11c1db8df90cf6 0x8c57e81cb0cb6)) (q (w 0x1e84023cbd50712 0x2be434d8ba315ea 0x11a401186df15fa 0x9a60118e430396) (w 0x1b7c79d804715e9 0x390c1348afd0d36 0x11e0e585a70046 0x21c2134c5a70395))))) (q (q (q (q (w 0x3ee44598967040e 0x115426482ca8513 0x8a166caf90046 0x103c73542d7805a) (w 0xb5c2838439010e 0x111c3e789f7059a 0x2be483f892303d6 0x128c1c48423083a)) (q (w 0x9a457a8bd50952 0x8c36f83971a3a 0x11c3a283f10396 0x9a625687a0808f) (w 0x8c0e580471d7e 0x25bc2898962808f 0xb362b78b248397 0x2562023c0471565))) (q (q (w 0x316c490434b8a26 0x8640b643538dc6 0xd4c0854219807e 0x40c0808a90876f) (w 0x84477a826a8793 0x2f52135d07f2006 0x2bf434c86df1962 0x11c0118ab318be)) (q (w 0xdd413482828833 0x1a4c20c838906de 0xb8462f8f1b15fa 0x11e01180471566) (w 0x1b9c60f90990da9 0x264472d899884d3 0x4212141c6b10a26 0x5c8414375808e)))) (q (q (w 0x314a20cc0150022 0x174a221ce5b14ee 0x115630086050a22 0x2e42143c497050d) (w 0x125e23d8b37213e 0x12b6668850f08dd 0x39e793853901cd 0x2e74727853d0a31)) (q (w 0x247a264cc8b123e 0x13262648c8b0a5a 0x15a40d2909f1575 0x216a26cc48518e6) (w 0xdc40b644e59c9e 0x624455437182e6 0x5f60be894f02fe 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1917106),(5,14794586003383372562438),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,657604719695413264),(17,242),(18,279798327561780294207553093649),(22,16309264590),(27,14497235079),(29,234),(32,65289410570967669760229511),(35,2039994),(36,1121523315909451977),(38,864778000343892001),(42,1008911880251703329),(43,1035949424827285704),(57,14508844000472858901004305),(58,133051108532248),(64,2398324455051618361358),(66,515044717463179285298995609736),(75,255039526444008785631066185753),(77,1499182),(78,1917144),(91,1425454),(93,927837191354318991),(94,1139544310682984601),(98,76473228853040000707387482),(99,36572404367797585294180384),(100,1013430876934512797),(103,4929219815938574701186429447946304),(108,138554706690072),(112,515043206896254627164032450700),(115,1121520013012082833),(116,1139543212648005808),(118,14027415695),(120,282270278373146871828672757766),(121,1135030262003638302),(122,41210936217157393979016444960349552672),(124,1917153),(132,9335174030109292724416),(133,1058470170803470504),(134,299615645461810701747874029590),(139,74962293209726507833589968),(140,299615645461855750389538013198),(142,23879015370789649801011222),(143,9335174030111171772494),(147,14462490561363849658374),(148,716156463526002742),(149,1035928528602734689),(151,596758433233301089616807780384),(152,98968060395688),(156,626471715551038917278556414121),(164,864778000343957537),(166,554663635604321152065554440225),(167,102266997989522),(170,837755294678491163),(174,38219077857660543034895253730585075744),(176,9003105598140916899991),(179,8855279414832968810608),(184,8486213898727913283599),(188,9150593972440189042721),(189,8264961087019841667105),(190,837756402578743323),(192,31131869222130632009891854),(193,1008911881929359393),(194,71335294236808805858263178),(195,76473708761182573486997692),(202,1825580289944514897476308764278790),(203,6715331001493094449206),(205,12322780866295170981919),(209,544750443661998666759114227858),(210,123709286916303),(215,1080987069696835665),(216,1085496718383653069),(218,1085496716772851885),(223,1062978719844016334),(224,10551830369978246414353),(226,9335174031211086225629),(229,8855365002463449587776),(231,116562125267079),(236,8892389117548709028049),(242,9335137998015013953709),(263,1008911879848984609),(267,1139534415279677597),(268,65287861012938631364616327),(269,11437274089914821189654),(270,1139534415279677585),(277,869298093518168209),(283,1085495068377948360),(286,11806461178465904492561),(288,91819019944070),(289,94018043199622),(290,98416089710726),(291,124804368777350),(293,14905419600110310195234),(294,92918531571846),(295,95117554827398),(296,99515601338502),(300,194621209395299),(303,2089335797133173826439968242941962),(304,118071179614531193319503968690908673177191760875039581545097805846),(308,76473524199156346867220661),(309,1008911882130751521),(310,1058472916629209118),(313,118760544854183),(316,819750800968704134),(317,1035929631336022183),(318,1035923583082487942),(319,1035927981531652230),(321,911198830801286066893874798640),(322,2398328957002448101393),(323,25942769225122153660669548427196984680334556897306),(324,1008911880117420065),(325,626472622171585114112280617159),(326,37221913397625977273618626792856477718),(334,10551893412126692392977),(339,1008911880251736097),(341,10994736881380184383498),(342,1117024664621293736),(343,113809520910351),(345,113813212414094),(347,1139543211977072800),(349,837765199746654346),(350,8264852999535111446559),(351,130305752514731),(356,396188268555120870035647733896),(357,123708346933398),(358,9187559539076595622088),(360,1085497266461343889),(363,1810638),(364,8892389113699075989684),(366,6288141257870824840332470433357874),(367,1139547611097399374),(368,1139547611231649965),(369,1085484072321990795),(370,1094501716937072787),(372,1067469673812541582),(373,2398324453952106733582),(379,71335294263840300300902575),(380,195611453197918226425913270294),(387,16241516679),(389,13577348635934796931113),(394,11806208971389213605905),(397,1121528814205796521),(410,299616552525263421529146122272),(412,1080969475564880016),(413,1013428677374107799),(417,11289920815357093109778),(421,8855274878243026100282),(424,837769598330101906),(425,1121529913650462901),(426,34155991682691367767949329),(431,1116998272919207993),(432,15705047104),(434,819738701105192983),(435,71946493708433412669367604883407241247),(440,7969808679346279465096),(441,9039881982802352586920),(442,1523832),(445,31132238202052500856758289),(450,1085497268072366249),(451,1085496717980688557),(452,9335174031206992150696),(453,75264598474127207284015278),(471,37222603098597377640277616519279640711),(475,9187573052624592257192),(476,12323397862743259406350),(477,34156139256653302219358225),(478,927843788423544859),(479,1531950),(481,594269252609454745176567570470),(482,7674777888649368551563),(484,1139547611231117459),(487,2398324453952576544793),(489,1116998273120780440),(490,11806208971939372072977),(491,1116998273120706712),(494,34155069282443334821085215),(507,123314123386405014953541657),(509,8671010170416454492330),(511,123617277192009961460531234),(513,20605407258874308076646580062158987298),(516,2515266397298923014271456770277404),(519,10552375365456609140750),(524,102266662387880),(531,8117283551094550700171),(545,36574175493948582075613232),(554,8276094665860160089353458796740640),(556,8486322008206566809616),(561,9335146997516076294286),(562,29319845686869884500394006),(563,9334903784441749110928),(570,75264192533143952200892568),(571,1468216364308684806),(572,1468229558448218118),(575,9187573055373639950549),(584,133605830910099),(586,891425031574052344718489354278),(587,1085484072322015371),(590,8523413692131724148910),(594,9150670557277851451599),(598,9335137985368885264541),(599,1117025214175879373),(603,837756402512576655),(604,3579082724901046706193),(605,554663635604325655665584472097),(606,12175328519691929477130),(611,7626800101776549316084055187292256),(612,123705796829329),(616,9150449851754554531870),(617,4103505916690493054526937070523963172245274690),(620,8523409193480503287947),(626,8301989711199466618896),(627,9298240006266356580493),(628,34155991763780352463994912),(630,7969939295831846011032),(631,195611453197918226425913270297),(641,936862535503716487),(653,18777373921610477701906416211834716191),(657,63173938059685388611739663),(669,19647258389713345988214801),(671,279807093454505574191325200401),(672,8265082710607321956496),(674,1080987069898670224),(675,9335137998013873062076),(676,8855446081008154804368),(677,936862535235281035),(679,1013423729303273619),(680,121510196502728),(682,827030392408090240864179445774),(683,9150449853955188408377),(684,34155069282441684479819793),(687,869296444452053127),(688,1013430876934611147),(689,16617236399593237087901235419493253126),(713,1085491219214500000),(715,118761148833927),(726,9187573055923462873301),(727,9150666030035837517881),(728,1139535512979595432),(729,9335174031760976093372),(732,931005871429635980159749652510),(733,9150593983438795243670),(738,279803768244540444497489870862),(742,12987070831177367224352),(744,8892398125847945208020),(746,16107626608),(749,1135030814645682332),(750,9335137998015013961908),(758,1013428676904345745),(760,133605495578802),(761,5030631862445970836599073125040158),(762,6789108968389117878408),(764,7969700589106529181832),(765,7526992244335807979656),(767,8855446047466539458593),(780,136355885244595),(782,15705358563),(783,8855364983772758269967),(784,16913268832),(785,7748434236364347834515),(788,1135033562148757543),(789,1139544311152943261),(790,139104530112690),(795,5132051336593160205680560754352307),(806,14027399318),(807,1080992019109970070),(809,130306960687304),(811,9335137995815923720368),(822,1117020816128934038),(828,34154552728566677006180377),(836,708176662587380121594640662619),(839,31905163606905011477421262028679675921),(840,10067058759),(846,1058458625931436205),(849,1121528812594897041),(858,2398346975798534291481),(859,139104932995265),(864,16913317990),(866,1819518576525467666),(877,13872496542212319518776),(901,131957033476281),(905,1121530461661241528),(912,9150512907648506642489),(921,11142342353119804121105),(923,279803768576604364068803043350),(925,7627097172625338603273428251639856),(926,1139543212648112304),(929,13577312604387119996945),(937,14351864145614343323654),(938,936862532081139847),(939,14499438098204019736582),(940,14647012050793696149510),(941,14315123789751604543522),(942,2312442300355490579888528234397714),(943,14942159955973048975366),(944,15089733908562725388294),(945,15089887040847405711394),(946,3449143),(947,1053956125546889354),(948,71946493676246668789299004826024402958),(949,3547439),(951,3318025),(952,132506251927705),(953,3481873),(954,1139534414742790297),(955,72845344589573134576918664),(956,3318037),(957,1121528812326690992),(959,3449113),(960,3514649),(961,3547417),(962,1292558934397468686),(963,3416349),(964,15033909344),(969,34155991763778153507848224),(970,3547423),(972,14647165183078376472610),(975,3187015),(976,1139547611231617208),(978,3186987),(984,3481903),(986,34155991687194967395319822),(987,2312420019852856447709170228224006),(991,1139534414675976345),(992,977367441071022221),(995,3547447),(998,711649014735487006),(1004,3547457),(1005,3252579),(1006,116562259968150),(1007,14647165200672710262850),(1008,936862535436583047),(1009,15052993570294320398402),(1010,3252585),(1013,3187019),(1016,36574286156377732552261664),(1018,3481935),(1019,3514703),(1021,1139534413400637597),(1023,869298643206905995),(1024,1035908187906162790),(1031,1080944184179867760),(1035,2941281),(1037,66496823744058005826723980),(1043,4482848325663525781442146834940040),(1044,1080969475833340078),(1045,127008089825415),(1046,1139543212648243401),(1051,3579064710499651502097),(1056,945857636842258569),(1061,1139540462862295211),(1064,1094498417932353582),(1065,7464483870335431241857682461565031),(1066,1044962121035997319),(1067,1914087023150120998),(1070,864778549764112448),(1072,69823804961424090900816010),(1090,684627416971264024),(1091,1094493470600011923),(1111,96723215973969593341706272),(1119,281379259157627926092768140398049644469248166937772060),(1121,1040447525755445386),(1122,4564077006535383658608659358941318),(1137,454634856505781752285016908601761049657410),(1138,12987016787981905428497),(1140,819735405792378934),(1142,837749804301860922),(1144,864771402066083904),(1149,80273610948698),(1150,1008886590141939808),(1153,1022419930287661190),(1160,1135006073687965820),(1162,76473708761182573151494313),(1163,139103321661585),(1165,2312442301262406305528384630046738),(1166,76473450479738445022986409),(1167,123709018439840),(1168,9187577560622870315190),(1171,12987016787981637378080),(1174,118761350357193),(1195,58035412769258448464633883),(1197,121509860958346),(1208,65289410557456870878118033),(1227,1139543212648169641),(1257,16644915320),(1258,16913350842),(1265,8264925050529462878257),(1266,596758433233301089616807788576),(1269,132506252443808),(1270,14832836817),(1272,1121528813870244045),(1273,1139534415279661201),(1274,3383655),(1275,3383583),(1276,2629919),(1278,62871780463815627174445190),(1279,1364647868610920486),(1280,9150621011627119288416),(1281,9150621011629736509529),(1282,69518842983037269615321177),(1283,36574286156372784414244886),(1285,9150666047626010296409),(1286,10551947470165694996502),(1287,6420237140058287759494),(1288,1058459725644046478),(1289,932357836364963985),(1291,1292568830941724704),(1292,3449209),(1293,1445722007819452472),(1296,3088753),(1297,9150593986187708997784),(1298,1094503917638443206),(1299,14564294809),(1300,3383599),(1303,1139543211977146528),(1304,12987485162342346924063),(1306,2892063),(1307,279803768724178316658479456278),(1308,74962367014719950362837190),(1309,132506990280809),(1310,8560329705972183711912),(1311,36574286196931022469922886),(1312,1445780281935847462),(1314,3481959),(1315,118761216139399),(1316,73450914556265487023046834),(1317,977397681265098894),(1318,1139543211641249949),(1319,116562259992721),(1320,133605830647955),(1321,76473708765686172778922184),(1322,2515288693821595256373964144181282),(1323,11142297321521979711530),(1324,127008761045127),(1326,11806425149669892284448),(1327,1080949679992873053),(1328,2482463),(1329,112163474841735),(1330,1523819),(1331,10551947470165694996494),(1332,1008911880251637793),(1333,56825306493165181198278796),(1334,1094477525801844870),(1338,9298276039463032791218),(1342,8892366588004559020166),(1343,14508844018487257410519054),(1344,10551974489564368805902),(1345,837771247731761298),(1346,139104596893867),(1347,136905372278937),(1348,1139543212648366288),(1349,1139543212648120490),(1351,136904768422041),(1352,1139547611231568050),(1353,19647258394216945615552526),(1354,851266649557827642),(1355,911196412064140109638250856502),(1356,1013424278857834649),(1357,1085491219751624864),(1360,127558852821199),(1361,3514721),(1362,931005871429744064899861381174),(1363,1445708812874547232),(1365,9335147005763957432527),(1367,15532703475857474396182),(1368,995414828620832910),(1369,2064570),(1371,1134987379708313724),(1372,1139534415280070816),(1373,127007553347786),(1374,123709823385753),(1375,1139534414675706009),(1376,139103322218696),(1377,6715299469140554866704),(1380,3383607),(1381,1445722008624758840),(1383,19647073926779507122053142),(1384,1292563332980850710),(1386,2547999),(1387,1080966172666748955),(1389,3514655),(1390,8892344068353730928655),(1391,2292152473388800892537029227970585),(1393,14315123807345938333762),(1397,1094504467595583658),(1398,19647258394225192422604814),(1399,3383631),(1400,279803768576604378913216659487),(1401,114363102470286),(1402,1139547611231748312),(1404,123160135016604),(1406,1917114),(1407,1139544312227045589),(1409,19647110820264355939139598),(1410,851282596369686674),(1411,14508844000472858901004302),(1413,14295441555),(1415,9150670557827942449320),(1417,3481969),(1419,129206173802669),(1420,1135039063399211180),(1421,5030631863957386563715866889134251),(1422,1040445877024571527),(1423,133605831123130),(1424,9150666051479267909830),(1425,1116998273120780461),(1427,1035927975893524519),(1428,65289669010057027776749704),(1429,9335169526511208628397),(1431,13872496542762679066649),(1433,1116998270905163831),(1434,1058460275534569670),(1435,132505379938511),(1437,13208332681418425950255),(1438,11142342363015744405542),(1439,129207784038539),(1442,111225640025575111036100625),(1443,13872496541113814548536),(1444,1139543212648317098),(1447,1139544862318485724),(1450,19647258430258388293386262),(1451,139104060407989),(1452,139104060145781),(1453,9335115480016877224109),(1454,1085481323139809415),(1455,911200341589544643311241584688),(1456,1085497268072218825),(1457,11437445227251558137903),(1459,1693488158186602552),(1460,1085491220020134095),(1464,1080959577744744497),(1465,1080969473349263407),(1467,10551893420373096783894),(1469,65289853522512868277403784),(1470,118761148981398),(1471,123708951306390),(1472,1013423729303707798),(1473,3449191),(1475,1013430876599091399),(1476,114363102093451),(1477,14094229639),(1479,121510129442966),(1480,132505044336841),(1481,14094508182),(1482,1035943376841785478),(1483,1049462423001170121),(1484,9150670557827942711496),(1485,139102785249468),(1486,15101272268),(1487,115462613680263),(1488,116562259968199),(1489,136904298930380),(1491,1697914241036337190),(1492,1121523315305160857),(1493,1013430876934234263),(1496,136903694032953),(1497,139103321989277),(1498,9187577558973267247304),(1499,1085491219147604166),(1500,1135043461982617789),(1501,136355885326525),(1502,58337054090517623562469515),(1503,132506252378321),(1504,1042418959786412277015595376678),(1505,123709555318944),(1507,1139543212648243404),(1508,1121529913650503881),(1510,9335137998014611202205),(1511,133605831188693),(1514,136905573990569),(1515,6715263390866586460175),(1516,12483739702),(1518,16926990841650492131713038),(1521,1139544312226742453),(1523,1013430876196315281),(1525,1099011915513651410),(1526,76473561092630749182853276),(1527,16926990841650492131688462),(1528,11806479192865420607517),(1529,7564079388915934544008),(1530,36574286084320138514333728),(1531,8855450584058294812829),(1535,13490135175),(1536,29319698112917294823981070),(1537,76473708761179823231574216),(1539,711654513233231905),(1540,127007687565462),(1541,12322843926036474355726),(1542,900821639964467334),(1543,1139539913509298381),(1544,936862535235395729),(1545,29319698112943136233275424),(1546,1585381974309830688),(1547,139103322218713),(1548,13577312604388730871887),(1549,1085494518957400233),(1550,12987052816778052313120),(1551,139102986346675),(1553,130306356682952),(1554,1121520016837714127),(1555,871610736541923756916582121486),(1556,10551893412126692425745),(1557,55616491349509745386070151),(1558,114363102478471),(1559,1085496718383489169),(1561,123709823844433),(1565,1035946675645563080),(1567,14093590599),(1569,130307229155533),(1572,136904298954960),(1573,1062978719843991756),(1577,13208413754460270772294),(1578,1121523315976634537),(1579,9187577560622870356153),(1580,571983915489858026226276548746),(1581,1121529913046130869),(1583,1139547611231781084),(1584,1085496717980852429),(1585,1139544862318485692),(1586,1139544861982859464),(1587,65289668825384701358342279),(1588,34156139337730741036646417),(1589,76473745663680668939780263),(1590,74961665912330613857763511),(1591,9298276039463033012434),(1592,851278747542053002),(1593,127008090243279),(1594,1094503917571096746),(1596,133605831123122),(1597,24181431311140196295327758),(1598,1612416774937829414),(1603,1094501717541298383),(1604,1914091971287842864),(1607,299615645461891771489036132384),(1609,544759208448090440205664985228),(1610,102265051635847),(1613,7084401006900166336668),(1614,57126209611323005865492512),(1615,121510599155912),(1616,1292568831210225696),(1617,132505379938449),(1618,1139544860908806301),(1620,851275998628765834),(1622,76171292834334579537576138),(1623,14497136663),(1624,16711885004),(1627,118760544723082),(1628,1058462474557808840),(1629,34155991687204313848217632),(1630,1139543212648267957),(1632,14094033031),(1634,1062978719844114637),(1636,7121285482350571135129),(1638,100957333674368742474727496),(1639,118761349963929),(1640,139103053611165),(1641,1139540461520126109),(1644,2150183023526277184971203076702218),(1650,127008090169494),(1651,8966180598543021744334),(1653,132506990485703),(1654,132506990485680),(1657,76171477315286115515269330),(1658,720663361889706126),(1659,1094504467595583690),(1661,10551785325185745502233),(1662,133605831155925),(1663,139104530219221),(1664,1139544311555596466),(1665,1139544311555612853),(1670,8855473083357954695207),(1671,9298167906338033598497),(1672,623996742166823858300951838766),(1673,113809520967815),(1676,127008761258150),(1679,76473524293741835720483018),(1680,1139539913106604205),(1681,14093443095),(1682,127008089751687),(1686,1139543212648186057),(1690,9335110968169972957372),(1691,11806479192865622130720),(1692,1589806406348177440),(1693,1139544311555645621),(1694,11806479192865622065184),(1699,1085495067505270953),(1703,123615100291544634567647238),(1706,7084346957107501006992),(1707,117269494144196338226946082),(1708,136904298832075),(1711,122407096840658888262115334),(1712,123709890822301),(1713,8670987639222433071242),(1714,1013428677374443677),(1715,1058459725644292241),(1718,1139544862318100653),(1720,9335174029561080512725),(1722,819754099772031030),(1727,114363102224523),(1728,1058470171206344843),(1729,1058460275534078091),(1732,1013430877001736352),(1733,1094503917571219669),(1734,819750800968704143),(1735,932356186829086859),(1737,8486367051903113371681),(1738,1044962122311000233),(1740,1085496716772876464),(1744,8117414157133615882380),(1745,139102986313901),(1747,1121529913046163637),(1748,1085497266528559277),(1749,10551947455322220896270),(1750,114363102011527),(1754,9335169526511208620205),(1755,98416425255046),(1756,1139539913106628796),(1757,8966135548799832473746),(1758,1035943376841785487),(1761,87421308977242),(1762,8523413684433464967302),(1764,117111881121927),(1765,65289853400915678741078166),(1766,614090803558058118686878875786),(1768,76171182131344440615600298),(1770,87421308977176),(1771,127008761307302),(1772,1612398074918617126),(1773,127007821758663),(1774,8523413689381267292294),(1775,9335151502765642449052),(1776,8855274904080005603375),(1778,279794095952418218034696757270),(1779,119311173279886),(1780,15638012054),(1783,127008760782983),(1786,8486511180284925698087),(1787,8302030247448095752349),(1788,9335174031210683580598),(1789,129207784546474),(1791,927828394320977935),(1792,1013428676904624273),(1795,62871706577752443885592712),(1796,9150670557278186635437),(1798,1085496717980573866),(1799,7600923336362504347663),(1800,9298276039463032750258),(1801,16912728094),(1803,837768498281513018),(1804,1581110),(1805,138550679658550),(1806,9298086833846011830353),(1808,36574286124867380446691360),(1810,1094503917571063974),(1811,1094503917638443174),(1813,1139539913509134509),(1814,1139539913509036205),(1815,9298172441827256565916),(1816,114912791191690),(1817,1116976276981891161),(1819,36574175471427282584936465),(1820,1917111),(1821,29319845682389375690997777),(1822,1139543212648366256),(1823,8966153560996902494342),(1824,16912924726),(1825,1139547611231781052),(1827,134156727500947),(1828,36574175493945280184918033),(1829,7969939295830436675730),(1830,8855364996965891448886),(1831,123709286916241),(1833,1139540462124204220),(1834,12987016787981905813536),(1835,1013431425616298014),(1836,1094498969366208720),(1837,13577348635934797389872),(1838,111225640025577860217970735),(1844,1139543210836074669),(1845,12483543070),(1850,1085491220020134100),(1852,1094503917571219657),(1853,133605830877331),(1854,7084252339176946802713),(1855,65288783476248604570755208),(1856,7600878300365559554063),(1857,819687571398582299),(1858,106115086639158),(1860,9150666051479267508390),(1861,9298276032309361516649),(1862,8707921672960638042284),(1863,73450951463264431780536494),(1864,9298240006262598221958),(1870,4381461043096104420541146531512456),(1871,124806650757288),(1872,98967590600871),(1874,13872496542763753201720),(1883,98967590625448),(1884,8486430115490425069607),(1887,1139547611231748280),(1888,31435871654537908059422734),(1890,995414278596526215),(1893,544755279439118145865691332752),(1895,1008893188151312417),(1896,255032272593907155633241767950),(1898,9150620988537844391975),(1901,11806425149670160719904),(1902,11806208974138932191257),(1903,94018513068170),(1905,23878056036510077672480790),(1906,5111721881337825933207185560600721),(1907,2398328957001978265617),(1908,8855301948225745174700),(1911,10551749296938616569873),(1914,15033172027),(1916,1139539912234213546),(1917,1085496716705767594),(1918,1013428677307007121),(1919,123705595469969),(1921,13577312602188029632529),(1922,117570471175457090184601610),(1923,1013429227197423769),(1926,15237276345301798739990),(1927,1013430876934668495),(1931,1139543212648267893),(1932,123709823328401),(1933,1139547611231649980),(1935,1085495067438227601),(1936,59822521789457141373682874577469112358),(1938,9187491980133442781341),(1942,9335174031210683621558),(1943,1360184397399375886),(1944,122406174417886809864421391),(1945,1139544311153205436),(1946,1139543212648169648),(1948,129206173704365),(1950,9335147005214604058805),(1953,1085495617529675945),(1955,2064618),(1956,16913006656),(1957,9150404801458388541468),(1959,1135043453593067613),(1960,14206428078128464511811598),(1962,9187573052623585460403),(1964,1049431081818857606),(1966,3579078226246335963158),(1967,1002758937318736161087940681743),(1971,9335110971468507898056),(1977,23878683284360327426474001),(1978,1139543212647907409),(1979,9150404794861318774800),(1980,792356585258722879859044245536),(1983,1134986277444886544),(1984,1080949679992332315),(1988,1916995),(1996,66497856833787026402918545),(1999,134702188298408),(2000,102265185853575),(2001,6863008500583537827867),(2002,66498483964537087903039633),(2004,76472675437228434505547921),(2005,55617266144289887205113992),(2006,76472675473257231524511897),(2009,1139539912099971242),(2013,1612413468081176614),(2016,1121529912375025817),(2017,8154420235271450837128),(2018,16108044400),(2019,16913399920),(2025,65288783422209257534333078),(2028,58034269170230913495998497),(2029,98967926169768),(2032,931005871798895159290219675704),(2033,1139535513248047272),(2034,3579078221848289452046),(2036,584374196584054767858239045771),(2037,869295894763380881),(2038,7600896314764337471503),(2040,1135009372759752872),(2042,16912613392),(2048,711652310518341665),(2049,12483493912),(2051,98967590600794),(2052,711654513232846881),(2053,9150422813660022513722),(2056,8634085138376321482785),(2058,9150593986187239162008),(2060,869298643206905946),(2062,76473450479738993033724076),(2064,7121285486749087408273),(2066,127008090218646),(2067,1058470170803527819),(2068,138551350747200),(2069,13825949774),(2070,16107651184),(2071,1040450825162973326),(2072,70125667485965818562920584),(2073,8855504605810728960144),(2074,58337459990950886725853323),(2079,7121285486749087408281),(2081,12322861933837510909966),(2085,12483428368),(2086,711652313672663073),(2087,128657894359136),(2088,10551947454772330766350),(2090,9297870667660967288857),(2092,1094498966211584147),(2093,36574286196933771584536624),(2095,14496096279),(2098,15436562534),(2101,13208765039629923311714),(2104,864793393640513569),(2107,2064567),(2111,12886425664),(2112,62870636635067122243977356),(2113,102264380407942),(2116,76473708761179823500034248),(2118,74962367019223544285446278),(2119,74962293200719307437891782),(2120,76473708761179823164465352),(2121,1085496716705276043),(2122,76473450479738993235148974),(2125,71335294236807155986841738),(2126,1139544861915750605),(2128,1094498418536603798),(2129,76473745650164372164280527),(2131,34154552733070276633559054),(2132,1040450275071049862),(2134,1058472920522293455),(2136,1053969321230467279),(2141,8855121781696299016225),(2142,74962256293718157952106630),(2144,8744815161659289624774),(2147,1013430876934234265),(2148,123709823377561),(2149,1139534414676066464),(2150,118761350373577),(2151,136904298954912),(2152,1058448728246075526),(2154,534854175943384603354314457224),(2155,9335137998015013961932),(2158,38219483530618670629929661365341126678),(2159,14496686215),(2165,98416962232458),(2170,1008911880251195425),(2175,1085496717645291693),(2178,1121520016233603229),(2182,1302574),(2183,71335294236807155785498762),(2184,1080977166776877137),(2188,8966135552099978002614)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2f520c4c65b1581 0x3b74450450f8dbe 0x2bfc48e451192e6 0x7ec01245198d26) (w 0x24c40fd8864804b 0x21ec32188728b4f 0x17867d189368ba7 0x22e22f5c50f0711)) (q (w 0x1d0a0f8c8db03e2 0xc3c35846318a2e 0x141c03490a88c6b 0x32e231dca471576) (w 0x14146b8863d88f6 0x13ac16f90ad0a0e 0xa1e143860085bf 0x2d6a31fc00f1c7d))) (q (q (w 0x2cdc3bd46478d36 0xdbc1c4464988de 0x192e78d87a10a1e 0x19462a6859f0b0d) (w 0x120473c8cb71a31 0x17a4799465d8c36 0x197e10188b28bd3 0x25ba332c4331291)) (q (w 0x126c2b146679512 0x19ce2908b348cd7 0x19d6096813711e1 0x2dc33bc6171675) (w 0x10c4219868b1262 0x1e3c5c1871f1292 0x161c0f188cb1b56 0x7ac2b488ad12ca)))) (q (q (q (w 0x247c4ba8b691aca 0x1a543498b9d08de 0x21c5db84710d0e 0x14ac55d896b0a0a) (w 0x35540698a9a83c7 0x1af417e85a30636 0xc6e295867d1732 0xc6c34186931e91)) (q (w 0x78c2958abb0a0a 0x2e0c33b893083c7 0xaec3d784310d06 0x1af418182d305de) (w 0x41fa18dc0b7054a 0x3b479a4677886a 0xd5c3db40ed9a3e 0x1d9456d838103c2))) (q (q (w 0xbcc0c087af0f66 0x7ac583467f84ca 0x1eac15587fb0586 0x6446af8957115a) (w 0x25d4477896102fe 0x1a96219907e8d3f 0x2b6c33f869f03c1 0xe043e2872b0e3a)) (q (w 0x25841328b330242 0x41fa33fc88d12ca 0x2dc33f89310862 0x19c436180870d4a) (w 0x19dc465896b0036 0xbc2c585a30596 0x19fe01880331c4a 0x258c41b81930cc9))))) (q (q (q (q (w 0x232c05380b510d2 0x162c2c789650cee 0xcc33f8967005e 0x22b420a8f48816b) (w 0x12ea332c96502fe 0x3d225dc0550f82 0x1fc0768a6306be 0x19dc05d8cc10196)) (q (w 0x19fc7a4802d016a 0x32e01880331c4a 0x34c1af80ed01e9 0x3c6c06581cd043e) (w 0x22b433284bb1e92 0x2594465817702fe 0x19fc017858b1982 0xb405a86770176))) (q (q (w 0xc40198e250862 0x1ec479780ec8177 0x77460087910396 0x19dc46580871e92) (w 0xbc2c5858f1982 0x994016867f12ce 0x38944b584311262 0x2d405b80310066)) (q (w 0x10546dc40bb8176 0x15451390290197 0x162c4b280bb054e 0x19dc019867f005e) (w 0x25ba05dd07f005a 0x142c28e8b35178e 0xbc416182aa81a7 0x20343d5876b05e6)))) (q (q (q (w 0x300430281911abe 0x24c41328f4901a6 0x29a439589490862 0x2dc05d80a910d2) (w 0x163c33f8967016a 0x19c404389650b16 0xbc00d88ef12c2 0x389433b88cb12d6)) (q (w 0x199a00dc0310066 0x281c05ac6410c86 0x994527897306be 0x2e405f86e50dbe) (w 0x1c742198975016e 0x24c44b2801b20fe 0x36dc09e86d50db2 0x25ac08d813b0cea))) (q (q (w 0x2ee00d88f10aa6 0xbcc7a482a51f65 0x18cc237881f0ed6 0x1b5430b82650af2) (w 0x124449880b7020e 0x41fc218843314da 0x36f4238847b09fe 0x23c42a980bb0b1a)) (q (w 0x2ee4b5801b010e 0x19c0518a8b16e5 0x5240ee40d380d2 0x259c46584151e32) (w 0x72c5b9843507de 0x232a076cd1f0d9e 0x2dcc08d80a103c2 0x142c0768f351b7a)))))) (q (q (q (q (q (w 0xb427b84f50b86 0xc0c4ba80d312c6 0x1e543fb82f10e3a 0x18cc40f881d0ed6) (w 0x19c4b280870c2e 0x2cfc4b580bb00d2 0x25ac49880bb04ca 0x1a6481440d3877e)) (q (w 0xb3432940ed973a 0x13f422189731892 0x25bc5b980cf08e2 0x1a34275896b03c6) (w 0x259435280b701da 0x2e4423d80ce820f 0x13ac4b280ed020e 0x10c423880d281db))) (q (q (w 0x64c2c78949019e 0x25bc5b9853f18d2 0x21a435280b712ca 0x33c3499028819f) (w 0x1a34076896714d2 0x19459f86870c2e 0x6c05c8a0f00d2 0x13ac46586a512ca)) (q (w 0x3bec34a831a80d3 0x15c4237847112d6 0x11ec08086d50b0e 0x23c408180fb0b1a) (w 0x25cc1e49028819f 0x13fc067896f147e 0x1b642c7847109fa 0x1b542c3858d0c2e)))) (q (q (q (w 0x40408180fb14a2 0x1a405188f10176 0x1a944b2801b010e 0xb84325406992d6) (w 0x1a4c66290d68177 0x14b42958b72819f 0x3b61508f5881a7 0x25bc43b81fb11b5)) (q (w 0x64e2d388c6820f 0x12140f1c4c31b1d 0x39e423742cda152 0x2343b4431b9b16) (w 0x159c0b643c9861a 0x273420288b48977 0x21dc04688da880b 0x15c636f85b289ff))) (q (q (w 0x1522bcc4bf1ac5 0x1d522d3c42b0872 0x163c2cb45b3805e 0x194e21880468c97) (w 0x140a332c01b1a25 0x121c5318a4f17e6 0x37240f5803f0152 0x10ac0c14503826a)) (q (w 0xed61da8faa8307 0x423a0c1c5030305 0x15b425d4503966e 0x199e25f8e388977) (w 0x149c2a386930309 0x10c421b8c2d1566 0x2f1c2cb4547801a 0x10c455985470cce))))) (q (q (q (q (w 0x2afc0c145479c72 0x10ac332467583d6 0x26c18787928ccb 0xdd483286430cef) (w 0x19947838789205a 0x142c71c81350cea 0x94c15688550b1e 0x2e7a33fc6530a8e)) (q (w 0x194c51185670286 0x1a6c33f8aab0ca7 0x724212467f9c72 0x2e6c2b980831f42) (w 0x147c30582690872 0x34215852d034a 0x4192041c4a713da 0x9a6320864310aa))) (q (q (w 0x40b41ba87890cee 0x194c09a86750cca 0x151c2c7867f0106 0x40b2041c50b1c72) (w 0x4d61ba854704d2 0x165a0c1c1830b4d 0x19da041c0230106 0x40b40c187890c96)) (q (w 0x4d4215907f0a8e 0x103c046904a8307 0x400c55f8223122e 0xc3c1ba8cbb0766) (w 0x7dc33a900284d3 0x1acc41d879504d2 0x10e405b8e6b061e 0x151c8168183086e)))) (q (q (q (w 0x4d609a842b20fe 0x30b433385b31701 0x36b482541838106 0x4d40c187890a3a) (w 0x10c40418547205a 0x1c744514083a0ee 0x7ac55f41359126 0xe5c1eb8643066a)) (q (w 0x2cac3c48395205a 0xb94832812b04fa 0x94c1698a850db2 0x2acc21b80b70576) (w 0x10ac1a6837520fe 0x8c21880470106 0x11ba0c1c0830486 0x1a6437286c91726))) (q (q (w 0xd3400184311566 0xd3400186871c8e 0x10c404181832106 0x4ac2a7878884d3) (w 0xc30d83750106 0x9a43338431069a 0x9a621880832106 0x163c18d905b20c9)) (q (w 0x4e4095427d86ea 0xc3c13e8f0f0f12 0x40b400b8437016e 0x1b6439f868d0d36) (w 0x1a146fd8d031692 0x2acc13486d318f2 0xd34001837520fe 0x10c40c190830856))))))) (q (q (q (q (q (q (w 0xba209cc0230106 0x2acc59f868319fe 0x38e426180230862 0x110c81641838272) (w 0x1a34252837516e2 0xf14560868708e2 0x42845bf8d831afe 0x4ac3c484370872)) (q (w 0x41fc1ba80470106 0x4e42618ab30856 0x60c30d90650c2e 0x4e62188e390046) (w 0x3cf420c826f1bad 0x38e434d80230c36 0x420a0c1c4311566 0x14b46c1813d827a))) (q (q (w 0x20ec3ca81c12096 0x10e405b8e6b1cba 0x41940958789086e 0x1a34349902d0306) (w 0xdd409c811b0106 0x10c4559842b20fe 0x35fc34341839c72 0x69409e81c18986)) (q (w 0x20c095878915fe 0x10c455983750272 0x4f671c81830046 0x130c8418db720b1) (w 0x60c09e861b19ee 0x10c404180231c72 0xc6465d40838272 0x18e414f8e888273)))) (q (q (q (w 0x12c4150866e827b 0x9a639588b08307 0x9be3098f070c21 0x9f65828bbb0da9) (w 0xa7e0cc80a103d1 0xb966e285831b75 0xece2858c49035d 0x37746c680351a25)) (q (w 0x39e464f43d79bae 0x1214280863b2162 0x27b4643440f805a 0x103e016840f166e) (w 0x1b842c381610e21 0x2e440b0c46f0a9a 0xaea221ccb10986 0x1a540da86bd05ee))) (q (q (w 0x6d62908efb097e 0xbde3318d470e29 0x14dc252c54d1875 0x1292253c5a3177e) (w 0x30ea252c46b0b3a 0x4ec60444b1a19a 0x2cc05782470aa6 0x85414f4537a05e)) (q (w 0x151e11384c8842b 0x3bba277c3a909dd 0x4845bb454f83de 0x104c350874c8ae7) (w 0xf601e80c28b2f 0x9ba061c4cf14a9 0x149448f44cf845e 0x333400084bc8b3b))))) (q (q (q (q (w 0x238c3cf87eb08f2 0x16442ec84d315c6 0x2a8c3028603183a 0x1f543eb8aef1626) (w 0x300a000c5130f9e 0xbf4654447988d2 0x1d3469086870382 0x1c744518ac10d32)) (q (w 0x168425f85051126 0x69401d8891173a 0x4d217ec59b1122 0x10cc80145a78d32) (w 0x20cc42986128bb3 0x9946478bc103d6 0x2284321888906be 0x1b6484e460b911a))) (q (q (w 0x18e642786fb026a 0x192e1f8874d0269 0x393c44081fb10b5 0x11240f586130872) (w 0x182c31c87d90c96 0x169c2ec80b7061e 0x190c2cd8b9d0b1e 0x13ac01685a31142)) (q (w 0xd522d3c88d05fa 0x214442d82650622 0x10ac2168be71112 0x2e742d0802d0b4e) (w 0x228432182fd09d6 0x3621aac8990b46 0x166c2d0835514a6 0x1a5408b40d98b46)))) (q (q (q (w 0x36444e8bbf095e 0x3662cd8b9d0b46 0xb4c75b8b570269 0x6c432c869515d6) (w 0x2e7434a86bd0046 0x45e06c859b177e 0x168408b8ac10269 0x6c66738022822f)) (q (w 0x15f4679435589c6 0x168c39780751472 0x45c06c859b0b42 0x22341af8bf480eb) (w 0x184c21b842d03d6 0x191c26083e90576 0x1a0c57583f1037e 0x1a643a6861b0db2))) (q (q (w 0x1d44518a53213a 0x3641aa859b0b1e 0x168c45082fd09d6 0x1d601d85a1173a) (w 0x183473a854d0961 0x125c44240d996d2 0x121431d4117910e 0xd421aac52b05fb)) (q (w 0x161c31b80fd071e 0x14c4316854d183e 0x3f6207860d1cea 0x18240168a47022d) (w 0x3f406c8ac10bbe 0x8c03a8135145e 0x45e21a900281fb 0x62605d818915e9)))))) (q (q (q (q (q (w 0x18421c7c4d90059 0x7ac0a484978bce 0x51486f87e0895f 0x221c5bf843109b3) (w 0x2b04011802d0a4a 0x400c08b8075026a 0x18b42a684ec8a4b 0x400c08b81a50862)) (q (w 0x169e03a85250c1a 0x46c316855909c9 0x3f444e858709da 0x183408b8881111a) (w 0x2ec1af85a71122 0x2262272c0750a4a 0x190432186991492 0x32ec3a686190006))) (q (q (w 0x8cc18c8415194a 0x13942a68e4f10b6 0x12bc801888d06be 0x18342858611022e) (w 0x2ec45080fd113a 0x400c21880750a4a 0xa7203ac1350046 0x1d207ec08f0772)) (q (w 0x8a08bd0030852 0x172c571429d9c4a 0x10d413543b98b92 0x12be21f88952002) (w 0x582272c5710045 0x11ec60841619962 0x8a292ca4f08de 0x45c44a45599bf2)))) (q (q (q (w 0x219404789348ae3 0x21ec04789988b4f 0x28bc60b89ea8b93 0x27341888ed08bb3) (w 0x45a2efc08d13b6 0x1b5c011460b8242 0x1af46768e528c33 0x18e65df86bc8c6f)) (q (w 0x231a325c5a30191 0x29842a74653885e 0x199620f87fa8cc7 0x2e720aecde102b9) (w 0x1f24203466797ce 0x10a474644078f32 0x19de54880228ceb 0x8a33fc02d18bd))) (q (q (w 0xb478c463f8c7e 0x8c016c5a51dfa 0x1340f5802c8d07 0x2232016c2a70292) (w 0x7dc42d44af895e 0x7ec440469f90be 0x2faa34fc69f041a 0x8a352ccf30dd2)) (q (w 0x1c744cd46ab95d6 0xd4e30d83528d8f 0x8a1a2c3450045 0xd240114347868e) (w 0x1b3637380228693 0x8a369c6d30045 0x1b5401146d18da2 0x186e30d80228dab))))) (q (q (q (q (w 0x8a36bca6d0045 0x1b3c01146cb8d96 0x1b2636480228d9f 0x8a36ec6e50045) (w 0x154c011454d8a9a 0x1b7e37080228aa7 0x8a1a7c34f0045 0x31bc011434d869a)) (q (w 0x1b8e62f80228dc3 0x8a372caff0045 0x16b401146e799e6 0x1ba667f80228b5b) (w 0x8a375ca250045 0x344401140bd817a 0x1bbe5e780228ddb 0x8a378cc790045))) (q (q (w 0xe2c01146f39792 0x1bde67b80228717 0x8a383ca390045 0x221c011470999fa) (w 0x1c566c580228e1f 0x8a38bc9210045 0x369c0114719995a 0x1cb662b80228e47)) (q (w 0x8a3a2ce590045 0x29d4011474f9cf2 0x1db670880228eab 0x8a3bdce430045) (w 0x3404011478b963e 0x1e5e75f80228f27 0x8a3cdcdbb0045 0x1e84011479d9a76)))) (q (q (q (w 0x1e8674780228f3f 0x8a3d1cf3d0045 0x316c01147a79a06 0x1ede79680228f5b) (w 0x8a3dccc750045 0x31ac01147bd97d6 0x11fe23f80228f83 0x8a3e4ce7b0045)) (q (w 0x1b0c183462d8c5a 0x1f2e8468022860f 0x8a3e8d0a10045 0x2f0401147e1a232) (w 0x1fae7aa80228fd3 0x8a3f7caf50045 0x389c01141c5838a 0x1b0e36180228ff7))) (q (q (w 0x8a231c4630045 0xe2401142e185c2 0x17ae2f580228713 0x8a28cc5190045) (w 0x143c011462b8c56 0x124624880228a1f 0x8a1dbc3b70045 0x17a4011440f881e)) (q (w 0x197632e80228bd3 0x8a18dc31b0045 0x9f401145378a6e 0x110e221802284fb) (w 0x8a00dc01b0045 0x129c01142e585ca 0x2ee05d8022894f 0x8a328c6510045)))))))) (q (q (q (q (q (q (q (w 0x1a401144a5894a 0x36606c802280d3 0x8a2f8c5f10045 0x624011438f871e) (w 0x5860b080228313 0x8a3fecbe30045 0xb4011467f8cfe 0x201e7e08022805b)) (q (w 0x8a352c6a50045 0x3ddc434402386a6 0x2f641d1837486a7 0xc3c39e89d89013) (w 0x6a40e6480b8606 0x2b440f048119b42 0x2086117860a9033 0x24c2411c5131825))) (q (q (w 0x4052417c8c7085e 0x245c432483588d2 0x20e670c8930906f 0x2b0445482051271) (w 0x844417483d99a2 0x305c2f6483f83f2 0x8040f68865118e 0x20fc49c85e71152)) (q (w 0x24e22f6c889107a 0x82c1038837906e 0x7cc0f78836840f 0x81e10389310ca6) (w 0x84c41746538bda 0x22a42f3893903fa 0x2ffc474482f8ca6 0x4cc2d485f9053e)))) (q (q (q (w 0x1dc094429f808a 0x33422fcc1e901ba 0x5ec41c429f853e 0x20bc432829f02f7) (w 0x17b432988a90bce 0x245c0bd429f83d6 0x65c40d88e882f7 0x33606680a1014a)) (q (w 0x3ba40b945ed99ea 0x4a421d8b9b1b46 0x328c2f681990372 0x5aa0ccc42f022a) (w 0x108c0948d75052e 0x6640e884270842 0x8620ccc0cd01b6 0x65c0db81bd1736))) (q (q (w 0x66403b812903d2 0xa5c1b940cd819a 0x4a410c816b0e96 0x1dc0cb81b7037a) (w 0x10bc07180dd0bf2 0xb240e440cd819a 0x4a40cb88e90222 0x28606680a1014a)) (q (w 0x65c7d48fad1ae9 0x5ec050803f0086 0x22a2050c29f03d6 0x872050c0a1040e) (w 0x24c446389390cce 0x22a410181ed040a 0x3360508889053e 0x24c2094c43517b1))))) (q (q (q (q (w 0x7e40fb89390cca 0x22240668129118e 0x64a050c1eb0142 0x10bc066c0a11c32) (w 0x22242d2821682f7 0x24c4109820d1272 0x28443280cd02f6 0x231c8648938819b)) (q (w 0x8040f782091112 0x28443280cd1152 0x3ba2050ce41053e 0x33606d80dd1946) (w 0xf42080c1010da9 0x3c9416b417b86de 0x24c41af8d368327 0x362406441978142))) (q (q (w 0x17942ce41998452 0x66611481991ac2 0x1c744a384671b71 0x2e7428f861301f2) (w 0x31cc49e41b9926e 0xc6465d86430a9a 0x2da4787850b1282 0x219405081b90c1a)) (q (w 0x6e42f38e1a8373 0x664498835f17b2 0x6664a28547126e 0x18ec0dcc54d0349) (w 0x10cc49741bd8b0a 0x2d9c65241ef8e56 0x1f4c4a38a190bce 0x244c1ea871d17b2)))) (q (q (q (w 0x3a140f7893106be 0x163c4a280a1126e 0x16940f7c54710ca 0x80e6fb86108403) (w 0xc641cb86411975 0x15ac4a087110e1a 0x28463983551e1e 0x3f2102cc490a16)) (q (w 0x42a07ec9f715de 0x36042bc84bf1b2a 0x3c3c0d2846f0e0a 0x8c30d87170dbe) (w 0x142c34742078092 0x6246b280c9128e 0x3584103893f0b46 0x219449780a10092))) (q (q (w 0x2832024c9410a8e 0x358423d8937195e 0x168c23f89f71e1e 0x28418c8d3d0f9e) (w 0x151c4328129118e 0x309410141899282 0x428a103c229220a 0x24c40c489470bce)) (q (w 0x1264978049040e 0x920c4c5e71891 0x4a446383f91d06 0x62426f8ba2804b) (w 0x251c2f380bb0dc6 0x962a38865004a 0x24d4012864b1261 0x24bc4a0804905ae)))))) (q (q (q (q (q (w 0x39d42d680d8804b 0x94024c5a305ae 0xbdc33084748313 0x14ac2d187711aca) (w 0x940c482070413 0x80c2da8d60804b 0x6640c4c22304de 0x169a103c0250333)) (q (w 0x231c0508a670a8e 0x24dc103892f0252 0x87616b8abc842f 0x27dc3e781970446) (w 0x24bc1038025042e 0xb5c10080c8832f 0x3260cb8207004a 0xc0c18c80e91281))) (q (q (w 0x1f3c22388af07e2 0x299c39389f7127e 0x24bc050835f126e 0x81c2a385a710ca) (w 0x2ecc4988129118e 0x9601280c9128e 0x179c01282231579 0xb5a012c0c9128e)) (q (w 0x2af40c980c98332 0x80616b8610832f 0x65e0cb819903de 0x433a103c4331479) (w 0x1f3a0c9c1970326 0x244c28583d501fa 0x32405084330c1a 0x6640f7835f126a)))) (q (q (q (w 0x21940128129118e 0x88c11489310a8e 0x82402480c98326 0x1260c982290192) (w 0x168c102847f1e1d 0x64c114893110ca 0x65e2a381990092 0x18245bf870f09b1)) (q (w 0x4a40cb8d610c0e 0x2a5a0cbc1930446 0x1f3c418844b1762 0x28406485a301fa) (w 0x24c418c8129118e 0x24d428b81930452 0x21940248941032e 0x2d2457e40498a8e))) (q (q (w 0x3263a6859705aa 0x3f61b0812f13a5 0xe14098840f0191 0x2caa064c6190d9a) (w 0x1b6437e412985b6 0x1e24109904a8327 0x289c6e54197a0fe 0x9ac651813303d6)) (q (w 0xa241538da90a6a 0xf4421184130d42 0x17641298257083a 0x17620ccc1eb06f2) (w 0xc9c31b41ef83d6 0x141a104c6a1040b 0x1ae46f48ceb03ce 0xca459b8b9914d2))))) (q (q (q (q (w 0x18dc16b840f0dba 0x824350874d0e92 0x25420ccc19903de 0x7be4a488ab0416) (w 0x66410bc413008d 0x6660cc86a10ef6 0x88e21186a10ef5 0x180c03683ef0f11)) (q (w 0x142c59b8e311546 0xe8c22589e50fae 0x258c00d8b5c8453 0x21a41f78e3b1206) (w 0x12d4114907f12ce 0x1cac1cc84088453 0x1f647bc83150896 0x1ae4320862f103e))) (q (q (w 0x3b5471d8999166e 0x26a44e589b510f6 0x8a44e0890d12e6 0x2d2435586170d96) (w 0x3f6c25684b5016e 0x3ce41818329063a 0xde4397803b01d2 0x664160825304ae)) (q (w 0x171c2f482230356 0x1d2436c874d0bce 0x108c10286a10846 0x107410442058d42) (w 0x88e1d187f08413 0x2bf483f8e3d0c82 0xf64104819906ea 0x9be2078b988453)))) (q (q (q (w 0x17bc57c877b09ba 0xb6c3a687490aea 0x8a610286a10452 0x257416d8a3b0445) (w 0x66435085970e9a 0x17bc26e80fc8513 0x2bf420987490aea 0x82410281990d42)) (q (w 0x4a207ec2290512 0x1b742b48c630f7a 0xa2407e90ff0bde 0x9ba07ec229040a) (w 0x104c3a68af91ca6 0x81435080fd1292 0x1dea07ec2290412 0x3f635080fd042e))) (q (q (w 0x1d1c16d840f1655 0x3f436c8d6d0d42 0x1b646b68413008e 0x71417040fd81fa) (w 0x4a432b8b2a8253 0x20244f241c581fa 0x6641bc837520fe 0x1d2436c83d90412)) (q (w 0x71635081c505b6 0x3f40e2852b05ad 0x1d3416d8638838b 0x3f435086e5038a) (w 0x39d42c78bf4838b 0x25742ab89490db2 0x1a8437285970e8e 0x2d644f242178252))))))) (q (q (q (q (q (q (w 0x25742ab89491cd2 0x2e9c37e42298d42 0xd8471580b50c2e 0x4bc05ac96b04ca) (w 0x8a420987490db2 0x2b045b08db5016e 0x2efc0cc81c5042e 0x3f409486a10dca)) (q (w 0xaaa137c20906f2 0x6cc179872700e2 0x1e343c887870f62 0x1e940bf808d0a9e) (w 0x2a643ad886909a2 0x2ccc1d3839d122e 0x22b44b5826504de 0x4bc4b488ef12ca))) (q (q (w 0x2dc2e382050582 0x104c3a486d91b6a 0x85c5608b610452 0x4a40e286e5177e) (w 0xde40cc820901fa 0xdec26840718d42 0x2ccc48b8a9906a6 0x31f4544412f86f2)) (q (w 0x1f3c4e989f51c56 0x272c76a812f088e 0x2dc114807112e6 0x2b045df8b611b6a) (w 0x85c09486a10dca 0x66410480fd038a 0x2d483f407186f2 0x36d405b86d912e6)))) (q (q (q (w 0x15d45df8ac116c2 0xfc43bd874d0e92 0x2d610486a100e2 0x3b542258a411691) (w 0xc0c7ed86411396 0x95c7048a8913ca 0x2d401d86a104a6 0x36d405b86d90332)) (q (w 0x15d45df8ac116c2 0xfc43bd874d0e92 0x2d61bc86a100e2 0x3b54178817f0cc5) (w 0xe8c2208f4b1352 0x101a07ec08d06f2 0x25944b9872b074e 0x134407e896911de))) (q (q (w 0x2ccc48b8a9906a6 0x36d405b80b506ba 0x1cbc5608bbf16c2 0x82410282c106f2) (w 0x1d343a485750ef6 0x2d6350807107e2 0x15d42f7909105ad 0x1d3405a8af90e92)) (q (w 0x1c41f8877b040a 0xfc43a6840f0d42 0x1d72038c6a100e2 0xdf41c080ef06b6) (w 0x26d4553844a816b 0x30347e140fd92e6 0x392094c57702de 0x52097c32900fa))))) (q (q (q (q (w 0x620ccc3c1078e 0x39aa0d9c8fd03fa 0x376c6e241c58852 0x84432f4205801a) (w 0x82473e89668413 0x40244694209895e 0x22c40f9899c8423 0x6e00d8360842f)) (q (w 0xc3c3ea8b130d5d 0x3d3c4da42299db6 0xa261d1844684df 0x1d9437e83811289) (w 0xb1c155429f9432 0xb2628586ac8583 0x19d216ac51d0e85 0x3f6447e42e1885a))) (q (q (w 0xc5653480a305ef 0xc76031806d0391 0x1ca1a9c5df10f9 0xd4c4a343118622) (w 0x21c47bf860286a7 0x2d241c4866886ab 0x1c7402284b3156e 0x91c127825108de)) (q (w 0x51447d8243049a 0x73c17e854b166a 0x15fc04180ff149e 0x40c217ec54d0b06) (w 0x1a2c6fd866909f6 0x90c12682470f96 0x1a6c1f78ab286bb 0xc421b0c687162e)))) (q (q (q (w 0x21bc4d28b2703fa 0x3224686431191a2 0xdbe0ef8b070f22 0xdce0fe84292095) (w 0xc56043836f062a 0xe1613286430f69 0x231c46b88db11be 0xa8a18ac087062a)) (q (w 0xc541818b730332 0x11bc2548361002a 0x9fc285868d09be 0x140434386cf016e) (w 0xb8c058806500ce 0x15341ae84c3167e 0xb3430d8dc486bb 0x12ac6118686859b))) (q (q (w 0x2e44fe8a0f0986 0x10cc39588ec86c3 0xe7607f80b111f6 0x28046fa89e30f69) (w 0xb8c285835d1362 0x2dc05c89fd06c2 0x153407f811b073a 0x160c09b82cd05fa)) (q (w 0xd7604380830afe 0x2dcc0348b031c25 0xe5c1e587ef14d2 0x137c23787130952) (w 0x2cfc17186870d92 0x2e44fe8a0f0986 0x21c166854d016e 0xe7638e8ab686c3)))))) (q (q (q (q (q (w 0x93412788fb0712 0x46c1ae83610162 0x160c2bf808301fe 0x377a126c13705fa) (w 0xd767f18199206a 0x2dcc1b7831511a5 0x2c64346835d14d2 0x40cc05b83610a16)) (q (w 0x19c28086870d92 0x130c59f82e30162 0x93412a825704a2 0x153407f811b010e) (w 0x160c09b82cd05fa 0x14fa058c0830afe 0x10cc1f780b702ee 0x1d04346872b11da))) (q (q (w 0x203c74886850da6 0x23f447d80190366 0x1f3412182471b6e 0x142428384c3166e) (w 0x160c07f81370162 0xc4200cc2fd0a9a 0x3b3c0ae87890e56 0xa8c71580108163)) (q (w 0x10a43ce833907a6 0xa320aec5590162 0xd4a0d9c9b11bea 0x384c0d983110e3a) (w 0x6ce05b8ecf0236 0xf4c15185b10e91 0x1b2433d84290672 0x6cc3f7815d0162)))) (q (q (q (w 0xa417e811b016e 0x2cdc2848035053a 0xbc159846f0952 0x514523854d0b06) (w 0x15fc07f80830032 0x40b471b90648163 0x171c07e90032096 0x19ec18083030e8e)) (q (w 0x40b207ec6810d92 0x400c82583751c92 0x1a14180868d0606 0x1e4c1b487fc82bb) (w 0xafc17a82a31d6e 0xf4c07e8e2d02ba 0x142c3f7842d06be 0x2acc2a68a47166e))) (q (q (w 0xa417e8ecf0f12 0x12a42848035053a 0x160c01782b308de 0x10cc2bf8a470a9a) (w 0x20c00c81450162 0x8840e4401981fe 0x6600c803a8053 0x1d9c0178db70005)) (q (w 0x10cc47640b18b06 0x247c116872b0172 0x5142c18b3511f6 0x64058802f0106) (w 0x13ec34540b981fe 0xbc12182470172 0x141a058c0b101fe 0x642c180b10372))))) (q (q (q (q (w 0x18542b481a48163 0xf1205cc22f099e 0x6405885830372 0x3f40f180f881fb) (w 0x662c180190162 0x15a400c85671755 0x15fc19d40b1834a 0x62058c0b10032)) (q (w 0x130c01d40f98282 0x2762bf809c81fb 0x90c1238b490739 0x274261813f1b86) (w 0x379204ec01901fe 0x23a440080b704ca 0x21748548dd50876 0x3e407f811b101e))) (q (q (w 0x3f42bf8019027e 0x27600c842f013a 0xc4ea8c1f06a1 0x160c0f3850881f3) (w 0x420a04ec019013a 0x4fc00c80ff086a 0x15b418e40fd8032 0x82429485250aa2)) (q (w 0x141c159842f041e 0x7ac05885830a12 0x6407e80af013a 0x292a00cc0190266) (w 0x24b204ec5810b3e 0x642c240af8032 0xa413e81c68163 0x3bec2378443022a)))) (q (q (q (w 0x19402e87e10c3a 0x31cc110842b00ce 0x2f4559405d8852 0x1742828b370852) (w 0x1bd474e86d480bb 0x71c2bb81570226 0x107c5594067839a 0x18603084e681fb)) (q (w 0x17c207fc42901f9 0x45412b81d106a2 0x1ac34382e91632 0x50603080651712) (w 0x58427184dd0381 0x1840a08067039a 0x6463987e10c3a 0x334405e8d3480c3))) (q (q (w 0x1f8430e80ff00c2 0x31cc110805d0852 0x340a28019015e 0x10a43f0405d8856) (w 0x31cc02e84c30c3a 0x9f202ec42b0032 0x10ac0e380290816 0x272030c07b0442)) (q (w 0x16ac513806100ca 0x51400c805d02b6 0x1b5202ec42b001a 0x68c20f8b051772) (w 0x8840cf842b05ae 0x71a030c59f0b56 0x289c03d822101fe 0x5142bf815b00c2))))))))) (q (q (q (q (q (q (q (q (w 0x18602e842b001a 0x40fc033c0fd08b5 0x5140af82210532 0xcda04ec42b001a) (w 0x71c03c8077085a 0x57c04e90350ffe 0x10ac00681450442 0x5d45de8198813b)) (q (w 0x340a28221013a 0x73204ec0610856 0x88403c814185ae 0x40ac132811880f3) (w 0x2f64832902d06ea 0x11bc25984710902 0x1ec2a281af0852 0x37fc16b81cd0c22))) (q (q (w 0x8ac14d831f016e 0x88422d8079002a 0x55c0ac806100ba 0x51404e81150226) (w 0x1e607f842b001a 0x40b204ec19f01f9 0x3fe1ba9065070a 0x2f6407f87b90075)) (q (w 0x2dc6ff81af0856 0x18440abc45b0606 0xa6418f81750376 0x8841e3822b08b6) (w 0x56416b8fe882bb 0x55c1c7861082c3 0xcdc81980ff02c2 0x57405b82210606)))) (q (q (q (w 0x3fe036819f00d6 0x55e0ac82d70345 0x55c22d842d01fd 0x1e40cf809d0442) (w 0x340a2805d00c2 0x1e40cf8bd90856 0x10b405b8dff0856 0x18540d740ff80ba)) (q (w 0x18411080ff0a16 0x10ac006814500ba 0x35c73f801481ff 0x586110845b1fd6) (w 0x57e0af845101b5 0x1140d18cd11565 0x58400a80dd0226 0x88407f815f1fd6))) (q (q (w 0x2740ae805f00ca 0x1e4036819f00d6 0x340a2805d00c2 0x10a403340458856) (w 0x17e11083c7065a 0x289c03d82d703a1 0x44c00680ed1cfe 0x8dc03d81d080c3)) (q (w 0x340258e7f144e 0xb5c765404b8226 0x44c030804b08d2 0x40d41988327002a) (w 0x55a025c7ff0442 0x17c3ff804b0852 0x514110805d008a 0x420a022c42b001a))))) (q (q (q (q (w 0xf0402280110852 0x12c09b824e8097 0xcc43bb404b808a 0x318416c405d844a) (w 0x544335815280bf 0xffc2234061899a 0x19e3208a8e80cb 0x4092035c4311265)) (q (w 0x233203ccc730032 0x2760cd807b886a 0x1e2076c72712f1 0x55e4f880ff9962) (w 0x5764a5872b12f1 0x1c744bc415f8866 0xfc407441619312 0xe8c22582890606))) (q (q (w 0x334478b822282eb 0x3a439e864107e2 0xc6a0ccc6930d76 0x1e40d7c61b18c2) (w 0x2624038901c8367 0x3b44c0861b0e3e 0x17720dcc3d902be 0x25e438e89890f3a)) (q (w 0x6e44a581b30c36 0x11920dcc0ed1302 0x252a0ddcb8f0236 0x19040c941c98e56) (w 0x27604e89768327 0x2a6c4bd81ff00f5 0x2f1c4c3817503d6 0x1f642758efb023e)))) (q (q (q (w 0x1c744c4842912c2 0x18cc40f815d12f2 0x2464132845d08c2 0x2740dc897f02be) (w 0x57440e87f708be 0x117423082650c66 0x6e44bf815f1232 0xc34168886a813b)) (q (w 0x1034278896112ee 0xc0c79a80e90a16 0x1a4c04e82a505da 0x5744bc871d1312) (w 0x207c40e876b0fee 0x57c48c82650c66 0x25fc230845f08ba 0x2cea04ecf890372))) (q (q (w 0x1ea08fc46108ba 0xc3c178838103aa 0x6e61d1809d1306 0x7fc43580e712f5) (w 0x2584466802d03f6 0x1e44bb40e783d6 0x2bbc22f845d0336 0x7564fa811f12fe)) (q (w 0x1edc0b0407b80f6 0x586076898106f2 0xe641cf82c519b1 0x295c073844b0892) (w 0x47c40f87d90ed6 0x25f421a816112fe 0xc3c1ec800711e6 0x3b404e898312c2)))))) (q (q (q (q (q (w 0x6e452e40e79232 0x207c3ec876b0f8e 0x118422e826518a6 0x47e1d1809d1306) (w 0xd8c3578a210df9 0x9743fd875b0c82 0x260c479897d04b6 0xa4c0714161813a)) (q (w 0x21ac3fd8a3d051e 0x1abc28580c10c82 0x1f0c0438b130d62 0xc3c1bc81b905e2) (w 0x7ac30d809d1306 0x47c4bf86ab0d1a 0xc2c48d41b99232 0x28a43b2883106fa))) (q (q (w 0x1e940b081b90f5e 0xb1435582ab0d1a 0x1c479897d054a 0x260c18783d90012) (w 0x47c4bf83a3013a 0x3f4a003c9191302 0x1fec51e888f0522 0x1bfc320858f0296)) (q (w 0xcf436986d90dfa 0xde41c0837d0236 0x1d9450c81eb0c36 0x1b64632897a8013) (w 0x1c0434689890bfa 0x1abc39d86b30dfa 0x96c3fd8d190c82 0x28a450c88310012)))) (q (q (q (w 0x186c04e89830f5e 0xdfc0a5888e82c3 0x1b4c2c1833d02e6 0x1c0436c858f0f7a) (w 0x186c50c87650dfa 0x38c435414b83d6 0x20cc359850b0182 0x19040c1829b0296)) (q (w 0xa743fd8e89027a 0xbb4177825b010e 0x260c187800702c2 0x25fc30d83a3013a) (w 0x260448c8987023e 0x60c0a5400783d6 0xa743fd813d0c82 0x11143e9800904b6))) (q (q (w 0x2744c1830f000e 0x47c4bf861b0746 0x1e4c08919130e 0x233415c8dcd12b5) (w 0x1bdc08283eb0ea2 0x1b4c4c481d50d56 0x163c346850b0f7a 0x1abc35986d90e62)) (q (w 0x2744c186fd0e02 0x1ea004c61b130e 0x2cf41528dfb0636 0x2432087fb04b6) (w 0x1f545148a191626 0x1c22587cf0fa6 0xe8c08f897f0c36 0x258418780e7130e))))) (q (q (q (q (w 0x3b44c0809d1306 0xa72003c6c31232 0x10a4003400984e2 0x168c03c400782ba) (w 0x1e4384849c80f7 0x57c003409d8c36 0x171c28581ba800f 0x1e003806a8183)) (q (w 0x1e8c5a48fdb1e69 0x3162035c61b1836 0x39e12b83450eaa 0x1e4bc80070391) (w 0x292a076c2d71891 0x41624280790b36 0x2c740d286df0559 0x1aac6fd8697098a))) (q (q (w 0xdb41f681310216 0xa5436886190f36 0x37bc007800d0dd6 0x47e14e82770c36) (w 0x1d143f581d90e0d 0x1bac30d846b0de2 0x1bfc3448364827b 0x1ecc50c829f15b6)) (q (w 0x1b6413682ed0f5e 0x1b4c1af8435044e 0xc0c22987a10666 0x1af4152886105a6) (w 0x37ec29889eb0ba2 0x349423787070b1e 0x41416582d70cba 0x190412d811f027a)))) (q (q (q (w 0x186c6f786eb052a 0x9d405b800d006a 0x11ba08fc29d04ee 0x196c1db86df1ab2) (w 0xa5430d811f0e2e 0x47e14e82770dd6 0x2e5a09eccbd1d41 0x41418d846f05ae)) (q (w 0xbec17f878b1bf6 0x3714375829d0866 0x9ca082c11f0c36 0xa7430d8dfb0636) (w 0x11a438c414b820a 0x1e9c37885d10cde 0x1bdc08583450f5a 0xa5430d814b00de))) (q (q (w 0x52e082829d0dd6 0xa7430d8b21196d 0x15442b0415d8296 0x1b4c30c846f0e0a) (w 0x186c32d83b7071a 0x39c3b6415f852a 0x7641c9838d00d6 0xa7430d815f02ba)) (q (w 0x1ae0a581050dd6 0x39e378834d0481 0x37ec262831b0379 0x52c073806b0f72) (w 0x186c14e811f020a 0x39e39f860c80d7 0x416035861b07f5 0xc6c36f872d0e21))))))) (q (q (q (q (q (q (w 0x47e30d81051bf6 0x24d20a5c54d0209 0x1fd40cd872117de 0x9b456e81df0f22) (w 0x10d4306811b03d6 0x1bb42c389eb0852 0x306c32c8d950f36 0x11c47068b691f3e)) (q (w 0x37ec18d87b9096a 0x1bc419e86ef00d6 0x52c30d86d1020a 0x81c3cd415d823e) (w 0x161c744866f0722 0x1aac0ae86a704a6 0x1bc42358dfb0636 0x52c08f861b020a))) (q (q (w 0x131427c8744823f 0x37ec3dc811f0026 0x47e30d810500d6 0xf9c27c8bf70849) (w 0x307c3068611089e 0x2d2434d86dd0e96 0x41437886ef023e 0x1aac3dc8dfb0636)) (q (w 0x2fb2082c06b0c36 0x11bc4f982310dba 0x184460f849f0a86 0xfb424282d70c1a) (w 0x1a6418d8693020a 0x2e84073411f80d6 0xc6c08f86d30de2 0x39e035861b0d32)))) (q (q (q (w 0x2e1a08fc1a5037d 0x39c372811f0362 0x32e20a5c61b00d6 0x2fd483f415d88fa) (w 0x14420afc1df0b92 0x27dc50c87cf0e06 0x9b4305815f0f1e 0x1dd4113835f0c82)) (q (w 0x10dc6ca843b004a 0x31c42c781eb084a 0x3e7c1f883e9089e 0x2d5c30986190db2) (w 0x1d34371860d0c8e 0x312c0d8814b213a 0x1bdc037811f02ba 0x1ac30d80e70dca))) (q (q (w 0x31243734025820a 0x39e012806b0afa 0x1db4245855304a1 0x6c462486e71186) (w 0x1ac30d811f02ba 0x41437b806f004a 0x312c27c860c804b 0x9423687090dde)) (q (w 0x96035861b0dee 0x186c37883ed0f15 0x39c3064105820a 0x9423784e309be) (w 0x12040354025820a 0x6440ee4025804a 0x1732073c09500d7 0x393c6244105946a))))) (q (q (q (q (w 0x52e65186bc823f 0x7720aecca103b5 0xe8417c415f942e 0x27e476e416183ee) (w 0x3ae20c1c1f70ae6 0x8d4042417182e2 0x11ba042ca631446 0x6c634c867d0dd2)) (q (w 0x18fc2c584830485 0xe0437f811b0b1e 0x26f44a085af016a 0x1ebc50c8765120a) (w 0x187c33f880b05e6 0x3434361843f054a 0x140205ac3050612 0x2dcc05a847b149e))) (q (q (w 0x2d623586f7087e 0x161c0dcc5530485 0x11a45138edf17fe 0x163423d863e8377) (w 0x2d41e741bd8aa6 0x25bc0de813b11b6 0x19f44a08d0d0852 0xf6424884310d02)) (q (w 0x19747e382b5016e 0x2d615c81bb113a 0x6f60b0842912dd 0x72646d889d132a) (w 0x72400c8a4b1c95 0x4fc01789411a1a 0xad405b811b0286 0x120c0dd865d08d6)))) (q (q (q (w 0xbe15c80b50486 0x7e40e482af1ea1 0x227415288db0242 0x162c5ce89b10376) (w 0x2d41218483005e 0x2dc686894108d2 0xbe15c865d056a 0xba059c0b31a25)) (q (w 0x212a017c431086a 0xbc7e381b105ae 0x50e20a8cd2816b 0x282c3648edf0b0d) (w 0x1b747108f670b1e 0x26c44ec82b90db2 0x171c56085ff0e92 0x20c3bd85af0e9a))) (q (q (w 0x6c40a1842912de 0x3f1c01780b507d2 0x2d62978dac805f 0x50e2c3856f0b75) (w 0x223443481f51195 0x34e447241b18d3e 0x151c43e41bb8426 0x41540fc81f5136e)) (q (w 0x8341ea41c991c2 0x1fec0c986d283ab 0xcf412d80030c36 0x1d9450c837f0702) (w 0x11bc18d8ce48007 0x161c69281b88327 0xa84385816a8373 0x3a3409881eb1b2a)))))) (q (q (q (q (q (w 0x3248168b1b1046 0x40ac1a480f708e2 0x18642c687bd0f12 0x11a42a984910f92) (w 0x6e441a858f096a 0x12fc33f8dfb00de 0x64c01286990dee 0x32601d861b0dd2)) (q (w 0xa7432c81e50279 0x90c24586eb0e0e 0x12fc26b867f0192 0x1a646fd86f700de) (w 0x186c374819308d2 0x9bc300406f8076 0x1ecc50c8aa30df6 0xc347fa40c98f5e))) (q (q (w 0x324176830301be 0x7ac26d86211e92 0xddc0b586f7037e 0x1d5434a84290db2) (w 0xd1c41a87070da6 0x2acc1588eb70e46 0x197452c806f016e 0x1c54817858f001a)) (q (w 0x96c37586411bde 0xa9414e82710056 0x186c692831b1bf6 0x161a064c48b004a) (w 0xc6c0c980df8a9a 0x2acc24890d081ef 0x32407b8dfb00de 0x3d7c0ed406f8c36)))) (q (q (q (w 0x32f207bc00703be 0x1b343de40cf819e 0x33c2ee413d8d4a 0x5ae2a98586819f) (w 0x3f1a0c9c12d0b56 0x2b540ed41b98f3e 0x1b2465241d986fe 0x13145ce80850d16)) (q (w 0x159c0068429086a 0x1b243a3408585ae 0x21dc04286991bf6 0xb5c3e085af050a) (w 0x32413d8fc7005e 0xc42c58d130d86 0xd40158b8b0072 0x10d446d825b0baa))) (q (q (w 0x10a44b78433016e 0x1bac2c186188057 0xa54361806f0c36 0x10cc015827f04f2) (w 0x293c6c1402b8baa 0x112414384468073 0x27dc3c387cf1006 0x187c6d58fe50f1a)) (q (w 0x245c4d88a5f0072 0x1ad429d889d10ee 0x105401688b91f02 0x10cc1f780b707e2) (w 0x236c4d289bd120a 0x1c214896f086a 0x12541fe8288810b 0x1f6c3f2879904b2))))) (q (q (q (q (w 0xc2418282ab0f52 0x1ec43e782f105e6 0x1e3c3c889f71706 0xe427f41e39b56) (w 0x271c68681e30c3e 0xb421987b9016e 0x2140b3806d1172 0x10d421488db12de)) (q (w 0x3f1c4d2802f009e 0x24142a9854d101e 0x19c42ea8941137a 0xe430f406d87b2) (w 0x343414281e310ee 0x22e40168433016e 0x2142d7896f02ce 0x269431686770852))) (q (q (w 0x10d415c88db1f8e 0x25044de8905009e 0x1b41ec86710baa 0x15464e4085938e) (w 0x4b42c78b9d07de 0x11bc5c9870f01f6 0x16bc4b784351df2 0x18b433b842913b2)) (q (w 0x1b642ea8fc7005e 0x186c042880f0daa 0x3ee361806d0c32 0x227405b8d0d0379) (w 0x4ec09688db0866 0x3ec4ca863f0236 0x186430d8085101e 0x17544a086c300da)))) (q (q (q (w 0x2bb418183ae80db 0x245c3438e3109b6 0x271c686837b10ee 0x60c44e861f001a) (w 0x265446d894112de 0x33040378fc70d32 0x10543a3802d0d92 0x3f1c16b86991bf6)) (q (w 0x4dc5ff865108de 0x236c4b78183113a 0xfbc21a842907e2 0x250421980b7005e) (w 0x2164ca806d0baa 0x58207dc48b0539 0x298c686889d0242 0x10542198db9016e))) (q (q (w 0x17544a088db0342 0x25bc036800f001a 0x3ec21a8fc70852 0x2144ca802b00da) (w 0x32c0d0416185ae 0x584241846f086a 0x347e382d70c5a 0x216042806d001e)) (q (w 0x2b3c46d811b0165 0x343444e90bb079e 0x3be405b8b7114c6 0x3ec2198487039e) (w 0x2504015806d0c5a 0xae214896f0baa 0xdc4d88a3111b5 0x1534285852d21d6)))))))) (q (q (q (q (q (q (w 0x21dc0e78dad1b92 0x2b2455187cf03aa 0x22741d0837d0f8a 0x2746868ef914c6) (w 0x342198487016e 0xcf4214896f1282 0x28c5ce8548806f 0x1b628485010b0a)) (q (w 0xe5c2d78cb10371 0x18cc40f87c706fa 0x2dc686806d08e2 0x3be421986170d9e) (w 0x130c3dc9027138e 0xcf41a78037048a 0x25047e384290056 0xae7e2802f0baa))) (q (q (w 0x12d421a819b11b5 0x34343198617204e 0x1fd45228433016e 0x2e5408d837f0f86) (w 0xcf44ca85d51282 0xac042834f048a 0xde4e38fc50d86 0x1fd427b84350c3d)) (q (w 0x12d405b82dd0f86 0xdc36790270866 0x1754214896f0b5e 0xd3c122833d132a) (w 0x27642388fc5010a 0x3f1c24684a10176 0xde361802b05ae 0x186c34c86e90409)))) (q (q (q (w 0x4202036c4330d56 0x21dc181889d0a16 0xa14178808109e6 0x10d44ca88db0c3e) (w 0xb743e187b10fea 0x27642d784b500c6 0x156459f9027002a 0x34344b789411c56)) (q (w 0x18e2ea806d016e 0x2fbc2d2815b0299 0x10d446d861f028a 0x16ba051c9410236) (w 0x190405183970f2e 0xe0c3e18a450c5e 0x1b3c5ca85850236 0x2dc68680630c2e))) (q (q (w 0x271c1a3833d1282 0x2141a7824500da 0xb5c21984290baa 0xd3c122806d006e) (w 0x1b0c017802b010a 0xbe2ea8fc71f8a 0x4dc5ff86511a69 0x2dc30f8081113a)) (q (w 0x21419e85d51282 0x3f1c214896f11b6 0xac017843305ae 0xf9c21a8fc50d86) (w 0x3f14361802b010a 0x32401a80fa8057 0xd62428b20805f 0x40b201bc13b00dd))))) (q (q (q (q (w 0x154c311402b8056 0x1b6003875880c7 0x1d7a005c0070015 0x1c3b04081800e) (w 0x28e00384d2810b 0x2b8a059c0070fbd 0x1c3f140c9800e 0x3ee00387528197)) (q (w 0x353a09dc0070ead 0x1c12f415b800e 0x59e0038f3082c3 0x6520c1c0071e09) (w 0x1c0784195800e 0x686003876881e3 0x158a0dcc00707ed 0x1c28d41bd800e))) (q (q (w 0x78e003836683ab 0xf220f2c00708a9 0x1c00041e7800e 0x7d600383b88003) (w 0x1802003c00700c1 0x1dfc4018151035a 0x1ad467d878f13ee 0x1860ff83a10242)) (q (w 0xaf20d6c4711f75 0x6ac0aa41fb83a6 0x5f60e9817c82ab 0x842022c0130089) (w 0x1adc08441ab83f6 0x7ee29584a68213 0x1b6c1a080fb0191 0x157c7d540c986fe)))) (q (q (q (w 0x36c19583251222 0x21f44ba803f00fe 0x26dc68781fd03fe 0x2f0a102c8e103d6) (w 0x2ffc23782050b4a 0x228c32881eb156e 0x2ee408042058392 0xa608881d10052)) (q (w 0xa416b84dd1561 0x7fc43e897500fe 0x16ac4db8d0f03fa 0x2e4c2c3846f0b4a) (w 0x23840f582050aa6 0x4060e488a30ca2 0x207c152876b05e5 0x185c30e86330d0e))) (q (q (w 0x2dc13286e1040b 0x138c6048a13139a 0xa44a382d709ae 0x21f44ba807f0856) (w 0x26dc68781fd03fe 0x11bc23885a50b56 0x154c5c9858d0b0e 0x228c32888e103d6)) (q (w 0x4082014c0870392 0x1cac5598a951926 0x3a2c13287b50606 0x144c7a3802f139a) (w 0x266c16b894713b6 0x2a4215805d016e 0x21f44ba80a700fe 0x26dc68781fd03fe)))))) (w 0x9c51385a50b56 0x21c0148ab721be 0x72445189ab0202 0x9e36188e103d6))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,436943164614871021813957627692631556620317),(1,15533198908101577072662),(3,25577393817150391245278141298661327990851740188678),(4,1058472919314014343),(5,1805962143481282566),(8,98967590600839),(10,98967590600843),(11,98967590600851),(12,14161666199),(13,105562713940032),(17,136904970133685),(18,129208120254578),(19,9297870664363372675105),(21,1966192),(22,105563720744993),(23,129208119517298),(26,9150666051479267909839),(27,1058472916696588402),(28,1058462474557333643),(29,234),(30,370271081194294296269087961412092477669382),(32,65289410570967669760229511),(34,869281600038428811),(35,2039994),(36,123707273224246),(37,477900774182131626539857666194),(38,864778000343892001),(42,1008911880251703329),(43,1035949424827285704),(47,1085496717980836020),(48,240186966387719739778397323289),(49,801725406336155795),(50,8296297847301297351307029624668192),(51,136901546942569),(52,71032878336984056994062400),(53,10551947455322220773387),(54,1787947744971800582),(55,129208119640178),(56,139104395567159),(57,14508844000472858901004305),(58,123707944271896),(60,15503917263),(61,136904701649103),(64,1823976541990764550),(65,1695927),(66,1841990940500246534),(75,255039526444008785631066185753),(77,1499182),(78,1058472919918100654),(80,12214255649),(81,500916249596007452945182747866694723174472),(87,118761148981399),(88,118761148956823),(89,1787984033285242952),(90,132505043869831),(91,1425454),(92,8302007726701180100761),(93,139104932823256),(94,139102516387993),(96,66800900107524870496313370),(97,2515288693821595278891962281033762),(98,76473228853040000707387482),(99,36572404367797585294180384),(100,281384921149421699850289290210833523186966853473878022),(101,1837523629186318408),(102,35228436569034580907816840072040382600),(103,1139543212648317134),(105,8301976199303757439023),(108,1085493969134780632),(111,14497259670),(112,515043206896254627164032450700),(115,10551947481160811274251),(116,1139543212648005808),(118,136904298856654),(120,34456525915544701768908806),(121,1135030262003638302),(122,41210936217157393979016444960349552672),(123,1002817873374779577945752330262),(124,1053963271567491218),(125,1751918947952836614),(126,106115557179549),(127,136904701501644),(130,10588994101595125514272),(131,8855301933380123099169),(132,1139547611097325772),(133,1058470170803470504),(134,299615645461810701747874029590),(139,15100739608),(140,299615645461855750389538013198),(142,23879015370789649801011222),(143,1121520017039065233),(147,14462490561363849658374),(148,4482947376886669760739649415938182),(149,1035928528602734689),(151,72845455256526777952116872),(152,98968060395688),(154,16912678936),(156,34155991687204313848086545),(157,1769933346462318598),(158,1117021915708014773),(160,7600905323069748494476),(161,9150593988386597568662),(164,864778000343957537),(165,1085497266796888209),(166,554663635604321152065554440225),(167,102266997989522),(170,102256661995547),(171,136905372786895),(173,15089702383366206349318),(174,19647258430245742634549270),(175,19647110820264355939172366),(176,255045873156951779398740230154),(179,14942074387581001416719),(181,14496743571),(184,569514684466311547505743290383),(186,792358098593123057195991621664),(188,9150593972440189042721),(189,9150449855604658192552),(190,102265050619931),(192,31131869222130632009891854),(193,14351814606019314769930),(194,71335294236808805858263178),(195,76473708761182573486997692),(196,123708950945945),(201,16711360659),(202,222846737750257574251306500102),(203,1008911882130685985),(204,5132046387853694033956232042569760),(205,12322780866295170981919),(208,8782530966035846037480816169443342),(209,544750443661998666759114227858),(210,123709286916303),(213,1008893188419813409),(214,1612413474523897894),(215,1085496718316478671),(216,864778000075456545),(217,132506923622607),(218,8892389103253648261258),(220,15052993577442018426905),(221,34155733486830477442940945),(222,2028471240184721180087657007497222),(223,1062978719844016334),(224,1062978718636040331),(226,12953305118),(228,1134993975837728793),(229,8855365002463449587776),(231,116562125267079),(234,2292159902540341516345447108853791),(236,16926990841650492131721238),(241,8782530970267713599941270992846879),(242,1010265462141132823407404638240),(243,1072086299564918101250582765585),(247,8265006138415385100321),(248,8855148809891133005857),(250,14315123814493904920648),(253,1121528813803282641),(256,123709555327136),(257,1013428677307007133),(258,4787218187493858706623236904632334),(263,1008911879848984609),(266,716158662482206859),(267,1008892084478025759),(268,65287861012938631364616327),(269,11437274089914821189654),(270,123708883861657),(276,34156139369243294849949728),(277,869298093518168209),(286,11806461178465904492561),(290,98416089710726),(291,124804368777350),(293,14905419600110310195234),(296,99515601338502),(300,194621209395299),(304,118071179614531193319503968690908673177191760875039581545097805846),(308,10469466140),(309,1008911882130751521),(310,1058472916629209118),(321,911198830801286066893874798640),(322,2398328957002448101393),(324,11806461178467179749408),(325,626472622171585114112280617159),(339,1008911880251736097),(341,10994736881380184383498),(345,113813212414094),(347,1139543211977072800),(349,837765199746654346),(352,10994750418568285085706),(356,1657439569421631592),(357,123708346933398),(362,13577312604388260847633),(363,1810638),(367,76473745627638676305076366),(368,1062978719843885228),(370,571996609321662459771547172998),(373,2398324453952106733582),(379,67706930159792552986853409),(380,195611453197918226425913270294),(387,9597673587),(397,129208120189132),(410,299616552525263421529146122272),(417,11289920815357093109778),(421,8855274878243026100282),(423,12550824083),(424,837769598330101906),(426,106394770293986003725320208),(431,1116998272919207993),(434,819738701105192983),(440,7969808679346279465096),(441,869273899429535775),(442,1523832),(451,1085496717980688557),(453,9187564045425673175214),(473,9187559533578030284881),(474,55315034689386229911437448),(475,1121525514999775400),(477,34156139256653302219358225),(478,927843788423544859),(479,1531950),(481,594269252609454745176567570470),(487,2398324453952576544793),(490,11806208971939372072977),(491,8523413689381267292328),(494,34155069282443334821085215),(511,123617277192009961460531234),(513,20605407258874308076646580062158987298),(514,9298194926832661831741),(524,102266662387880),(556,8486322008206566809616),(561,1139532215316881550),(562,29319845686869884500394006),(571,1468216364308684806),(572,9335169526511208890573),(575,1121528264047468757),(584,15168135315),(587,1139534415279685789),(590,8523413692131724148910),(594,136904634441934),(600,1035946675645587662),(603,837756402512576655),(604,3579082724901046706193),(605,7859263322892843270280),(606,12175328519691929477130),(611,7626800101776549316084055187292256),(612,123705796829329),(615,1013430876330533017),(616,9150449851754554531870),(626,139104932700348),(628,34155991763780352463994912),(630,7969939295831846011032),(631,299605367821352953635194265625),(641,74962293200719307706327238),(647,139104932790441),(652,9335137998014946836649),(657,63173938059685388611739663),(658,954876934147530897),(667,8523418198480466337951),(669,19647258389713345988214801),(672,8265082710607321956496),(675,15100780689),(678,1745107),(682,827030392408090240864179445774),(683,9150449853955188408377),(684,1139547610694828214),(696,10201333784),(697,86441110935733452277014553),(713,1085491219214500000),(715,1139543211641364653),(728,1139535512979595432),(729,114363102060679),(732,931005871429635980159749652510),(738,279803768244540444497489870862),(742,12987070831177367224352),(745,9150620967646654177296),(746,16107626608),(749,1135030814645682332),(752,837769589873172507),(757,1139547609419382956),(760,14832804018),(761,5030631862445970836599073125040158),(762,6789108968389117878408),(765,7526992244335807979656),(773,1013393482733314071),(780,15168323762),(781,15772475619),(782,15705358563),(784,16913268832),(788,1135033562148757543),(789,139102986346653),(790,16980287666),(792,13577312604387052888081),(794,13577312604387119996975),(798,1058462474557808839),(799,126457662849171),(803,1139539913509404845),(804,9187564032779678744752),(806,14027399318),(807,1080992019109970070),(808,14295441558),(819,1013430877001621649),(822,1117020816128934038),(825,1085496716705767622),(827,139104932741298),(828,34154552728566677006180377),(833,123705796796561),(836,708176662587380121594640662619),(840,10067058759),(846,1058458625931436205),(849,1121528812594897041),(858,2398346975798534291481),(864,16913317990),(865,115),(866,1819518576525467666),(867,138552290271310),(868,16443531475),(869,16443531443),(870,16980549813),(871,15235440819),(873,16376414386),(874,16376283314),(875,102816350814342),(878,16980549845),(879,16712114389),(881,139104932954332),(882,139104060448981),(884,16980394197),(888,15168348338),(889,136904970133705),(899,9150666053678626570438),(903,118761148981395),(907,1121530463406276790),(921,11142342353119804121105),(923,279803768576604364068803043350),(935,129208120189129),(941,14315123789751604543522),(942,2312442300355490579888528234397714),(945,15089887040847405711394),(946,3449143),(949,3547439),(950,1135043460707287218),(951,3318025),(953,3481873),(956,3318037),(957,139104932954300),(960,3514649),(961,3547417),(962,1292558934397468686),(964,15033909344),(969,139103388999858),(970,3547423),(972,14647165183078376472610),(974,139103389049013),(978,3186987),(984,3481903),(986,34155991687194967395319822),(987,1139547610694869174),(991,1139534414675976345),(995,3547447),(997,9150670557272549179526),(1000,123709085573270),(1004,3547457),(1006,116562259968150),(1012,127243907094936548807204902),(1015,139104932921560),(1018,3481935),(1021,129208187412646),(1022,139104060145845),(1027,136903694655641),(1028,102266795728953),(1032,544750443661998666759114162314),(1035,2941281),(1036,16624574865262352122691598),(1040,8301904116411758010391),(1043,4482848325663525781442146834940040),(1044,1080969475833340078),(1045,127008089825415),(1046,1139543212648243401),(1056,945857636842258569),(1067,1914087023150120998),(1111,96723215973969593341706272),(1119,281379259157627926092768140398049644469248166937772060),(1122,4564077006535383658608659358941318),(1142,837749804301860922),(1149,80273610948698),(1153,1022419930287661190),(1160,1135006073687965820),(1162,76473708761182573151494313),(1163,139103321661585),(1171,12987016787981637378080),(1197,121509860958346),(1208,65289410557456870878118033),(1227,1139543212648169641),(1270,14832836817),(1274,3383655),(1275,3383583),(1279,1364647868610920486),(1280,9150621011627119288416),(1281,9150621011629736509529),(1282,69518842983037269615321177),(1288,1058459725644046478),(1292,3449209),(1293,1445722007819452472),(1296,3088753),(1299,14564294809),(1300,3383599),(1307,279803768724178316658479456278),(1315,118761216139399),(1318,1139543211641249949),(1319,116562259992721),(1323,11142297321521979711530),(1326,11806425149669892284448),(1329,112163474841735),(1330,1523819),(1332,1008911880251637793),(1333,56825306493165181198278796),(1342,8892366588004559020166),(1343,14508844018487257410519054),(1344,10551974489564368805902),(1345,837771247731761298),(1347,136905372278937),(1348,1139543212648366288),(1351,136904768422041),(1353,19647258394216945615552526),(1360,127558852821199),(1361,3514721),(1362,931005871429744064899861381174),(1367,15532703475857474396182),(1368,995414828620832910),(1369,2064570),(1371,1134987379708313724),(1372,1139534415280070816),(1375,1139534414675706009),(1376,139103322218696),(1377,6715299469140554866704),(1380,3383607),(1381,1445722008624758840),(1387,1080966172666748955),(1389,3514655),(1390,8892344068353730928655),(1391,2292152473388800892537029227970585),(1398,19647258394225192422604814),(1399,3383631),(1400,279803768576604378913216659487),(1401,114363102470286),(1404,123160135016604),(1406,1917114),(1409,19647110820264355939139598),(1411,14508844000472858901004302),(1413,14295441555),(1415,9150670557827942449320),(1417,3481969),(1425,1116998273120780461),(1427,1035927975893524519),(1428,65289669010057027776749704),(1431,13872496542762679066649),(1434,1058460275534569670),(1435,132505379938511),(1437,13208332681418425950255),(1438,11142342363015744405542),(1442,111225640025575111036100625),(1443,13872496541113814548536),(1444,1139543212648317098),(1447,1139544862318485724),(1450,19647258430258388293386262),(1455,911200341589544643311241584688),(1457,11437445227251558137903),(1465,1080969473349263407),(1467,10551893420373096783894),(1469,65289853522512868277403784),(1470,118761148981398),(1471,123708951306390),(1472,1013423729303707798),(1473,3449191),(1476,114363102093451),(1484,9150670557827942711496),(1486,15101272268),(1492,1121523315305160857),(1497,139103321989277),(1498,9187577558973267247304),(1503,132506252378321),(1507,1139543212648243404),(1510,9335137998014611202205),(1515,6715263390866586460175),(1516,12483739702),(1518,16926990841650492131713038),(1523,1013430876196315281),(1528,11806479192865420607517),(1529,7564079388915934544008),(1535,13490135175),(1536,29319698112917294823981070),(1539,711654513233231905),(1541,12322843926036474355726),(1543,1139539913509298381),(1546,1585381974309830688),(1548,13577312604388730871887),(1550,12987052816778052313120),(1555,871610736541923756916582121486),(1556,10551893412126692425745),(1557,55616491349509745386070151),(1559,1085496718383489169),(1561,123709823844433),(1567,14093590599),(1569,130307229155533),(1573,1062978719843991756),(1578,1121523315976634537),(1584,1085496717980852429),(1585,1139544862318485692),(1587,65289668825384701358342279),(1590,74961665912330613857763511),(1597,24181431311140196295327758),(1610,102265051635847),(1613,7084401006900166336668),(1617,132505379938449),(1624,16711885004),(1629,34155991687204313848217632),(1630,1139543212648267957),(1632,14094033031),(1636,7121285482350571135129),(1639,118761349963929),(1640,139103053611165),(1661,10551785325185745502233),(1670,8855473083357954695207),(1673,113809520967815),(1676,127008761258150),(1681,14093443095),(1686,1139543212648186057),(1707,117269494144196338226946082),(1712,123709890822301),(1715,1058459725644292241),(1729,1058460275534078091),(1737,8486367051903113371681),(1740,1085496716772876464),(1744,8117414157133615882380),(1749,10551947455322220896270),(1750,114363102011527),(1762,8523413684433464967302),(1768,76171182131344440615600298),(1771,127008761307302),(1772,1612398074918617126),(1773,127007821758663),(1775,9335151502765642449052),(1776,8855274904080005603375),(1779,119311173279886),(1780,15638012054),(1786,8486511180284925698087),(1789,129207784546474),(1792,1013428676904624273),(1795,62871706577752443885592712),(1799,7600923336362504347663),(1801,16912728094),(1803,837768498281513018),(1805,138550679658550),(1806,9298086833846011830353),(1813,1139539913509134509),(1815,9298172441827256565916),(1817,1116976276981891161),(1824,16912924726),(1829,7969939295830436675730),(1830,8855364996965891448886),(1831,123709286916241),(1834,12987016787981905813536),(1835,1013431425616298014),(1837,13577348635934797389872),(1845,12483543070),(1850,1085491220020134100),(1856,7600878300365559554063),(1864,9298240006262598221958),(1871,124806650757288),(1872,98967590600871),(1874,13872496542763753201720),(1884,8486430115490425069607),(1888,31435871654537908059422734),(1890,995414278596526215),(1895,1008893188151312417),(1898,9150620988537844391975),(1905,23878056036510077672480790),(1906,5111721881337825933207185560600721),(1907,2398328957001978265617),(1911,10551749296938616569873),(1914,15033172027),(1916,1139539912234213546),(1917,1085496716705767594),(1919,123705595469969),(1921,13577312602188029632529),(1926,15237276345301798739990),(1927,1013430876934668495),(1935,1085495067438227601),(1936,59822521789457141373682874577469112358),(1946,1139543212648169648),(1953,1085495617529675945),(1955,2064618),(1956,16913006656),(1960,14206428078128464511811598),(1966,3579078226246335963158),(1971,9335110971468507898056),(1977,23878683284360327426474001),(1978,1139543212647907409),(1980,792356585258722879859044245536),(1996,66497856833787026402918545),(2002,66498483964537087903039633),(2004,76472675437228434505547921),(2006,76472675473257231524511897),(2019,16913399920),(2029,98967926169768),(2032,931005871798895159290219675704),(2033,1139535513248047272),(2038,7600896314764337471503),(2040,1135009372759752872),(2042,16912613392),(2049,12483493912),(2051,98967590600794),(2053,9150422813660022513722),(2056,8634085138376321482785),(2060,869298643206905946),(2062,76473450479738993033724076),(2067,1058470170803527819),(2069,13825949774),(2070,16107651184),(2081,12322861933837510909966),(2085,12483428368),(2086,711652313672663073),(2087,128657894359136),(2088,10551947454772330766350),(2095,14496096279),(2098,15436562534),(2101,13208765039629923311714),(2104,864793393640513569),(2111,12886425664),(2113,102264380407942),(2116,76473708761179823500034248),(2121,1085496716705276043),(2122,76473450479738993235148974),(2125,71335294236807155986841738),(2126,1139544861915750605),(2131,34154552733070276633559054),(2142,74962256293718157952106630),(2144,8744815161659289624774),(2147,1013430876934234265),(2149,1139534414676066464),(2154,534854175943384603354314457224),(2158,38219483530618670629929661365341126678),(2159,14496686215),(2170,1008911880251195425),(2182,1302574),(2183,71335294236807155785498762),(2184,1080977166776877137)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2573325 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa6186809105dd 0x148434a81c10369 0x26c477f889c80bb 0x7c408381ff03ee) (w 0x6f2048c96f11b6 0x181424d801d0b96 0x2a8c0a981510c02 0x76402987c50f02)) (q (w 0x4840fc8bdd06fe 0x740c880068203 0x76c54086010c0a 0x1e0456d8aa302a6) (w 0x1b12003c12103f2 0x3ac2b2810f0ef2 0x761ad81f902a2 0x172c24c80c901e1))) (q (q (w 0x18043028191003e 0x27dc40681db1502 0xd6c00e877d0f06 0x1f1459787010702) (w 0x4840808007109a 0x193a003c59903f2 0x232200ec7ef0a1e 0x25d200fc94903fe)) (q (w 0x742064c8e103fe 0x42a075c07d0846 0x3d7400341019d3e 0x42e41d86b2820f) (w 0x7d2087c1a11019 0x13cc010849301f6 0x39c0c685bf09e2 0x39e09d81268043)))) (q (q (q (w 0x3ee09b803f06e1 0x49e21781f90389 0x49e09384292005 0x54677a842912a1) (w 0x2f9a0a9c547024e 0x6d62d08b9d1cae 0x6d43088e011cad 0x6f62d08e00836b)) (q (w 0x22c20f8c6670c21 0x7c456081c90e3a 0x6f40f581b503da 0x49c2b881530356) (w 0x4ec3f34153885e 0x72438e904c8277 0x54c6038ecf1766 0x49e0938571085e))) (q (q (w 0x53c1a882551189 0x15dc2f8842b0852 0x1f440d2812d026e 0x169430a861105ae) (w 0x1a0c0f58127029f 0x3f20a9c1eb024e 0x49c195822b1992 0x38c03f87dc81fb)) (q (w 0x4540b1815901b6 0x5a0d5c45b0346 0x2fa075c11101d6 0x1fc03b846f08f6) (w 0x437c25b858b039a 0x6ac08a816502b2 0x116c1e080eb0346 0x210205fc41f085a))))) (q (q (q (q (w 0x204453588270206 0x4b4088801700fa 0x12dc07040138026 0x3344527807f1dca) (w 0x25c42b482d708de 0x5e0d185870b16 0x289c0b489ed1c0d 0x39200bc1a3002e)) (q (w 0x3860e182d7149e 0x1db425b8f991d3d 0x58c07080bf0356 0x2a0c1e58017022a) (w 0x10ac22d83c10026 0x116c1e080130096 0x3f40f5812702a6 0x40643958e168027))) (q (q (w 0x3f400984170836 0x4dc61540138852 0x368455882d6802f 0x5bc06880d501ae) (w 0x12e089812d0bea 0x7444f68b8905ad 0x11403b816f038e 0x44c00b804b04a2)) (q (w 0x49c21484190782 0x4c19280fd03d6 0x107c20b8ff0808b 0x4c19280450816) (w 0x2dec2c3401381fa 0x7cc3c44045a1aa 0x85a025c1530852 0x54c21488ab0e56)))) (q (q (q (w 0x4e0e2804b0026 0x12e34c861b05c1 0x10205fc15302a1 0x712020c5a9026e) (w 0x10bc00980bf06e6 0xb2c05fc1970027 0x4fc0528033086a 0x2fe21a80be8067)) (q (w 0x1694863882b00ad 0x11c591405797fe 0x11425d81b7019a 0x4c667821902e6) (w 0x2fc01f81e9001e 0x10d4689843b00ae 0x7ac09f80330872 0x38c27080da819b))) (q (q (w 0x137484d80f881a3 0x356007800d09be 0x35406e807f1929 0x3345138bf301a2) (w 0x7a421a84390876 0x344c02b80bf007e 0xce0f5813f0066 0x32c202bc06f0075)) (q (w 0x151c0d340bf89ca 0x7a4135800f001a 0x4c0f580a5086a 0x41fa052c033027e) (w 0x10d4066d04b041a 0x4c019820f022e 0xb6c0084033814a 0x29607281cd052e)))))) (q (q (q (q (q (w 0x11bc00884831651 0x319a03ec07f00fa 0x185453440d583d6 0xcc00981eb01aa) (w 0x35e30a805481ab 0xcc00981eb01aa 0x4c0f580d681ab 0x70c02040d78066)) (q (w 0x1f2020c60f1ac2 0x3ec0b9816d022a 0x4dc0208a69007e 0x4c0f580d501ae) (w 0x185415340418066 0xcc00981eb0082 0x1f66c989ac8083 0xed400b817b03a1))) (q (q (w 0x4bc19780110226 0xfc07285ab026e 0xa9c513807f03d6 0xcc02085a514d2) (w 0x1ca400f40178026 0x1b3c6fd9011209e 0x29416d83950576 0x3421881a91022)) (q (w 0x3944148031001e 0x1fc0f580dd014e 0x1eba00fca69054e 0x99400d82f10fd2) (w 0x1f200dc0870c86 0x7c050801b00ae 0xc1c16b80170122 0x16ac0bc81371982)))) (q (q (q (w 0x29c05b80e50606 0x7ac01f80dd0152 0x29a41538a2700fe 0xcc02085a50026) (w 0x5242a381b0802f 0x5c00fc0550037 0x184200bc0330026 0x29a402685a51ac2)) (q (w 0xcc00981eb0362 0x522018c0170956 0xc401f80550a8e 0x6a018c0330026) (w 0x80201fc0330026 0x5b400b8115034a 0x7ac01f85a5026e 0x4dc2d280450062))) (q (q (w 0xc400781eb007e 0x1c6c3439010801f 0x2fcc006874d004e 0x4416d8fdb09be) (w 0x34407d8173052e 0x45486f8bff08de 0x154018813702da 0x4c5348017054e)) (q (w 0xb5c019800f03d6 0x4dc0b68115149e 0xa9c02a803103d6 0x4c019800f14d2) (w 0x41c43c44011802e 0x4c019800f0063 0x9c38e90f4807f 0x3401f8415004f))))) (q (q (q (q (w 0x3c02a8137054e 0x9a01fc0130066 0x137c09b800d0e9a 0x5c51389ed007e) (w 0xcc00780550022 0x3244db400f8026 0x5e52785048023 0x1322013c2030401)) (q (w 0x15342c2403383d6 0x153436f86d4807f 0x1160578b7e8083 0x5aa03ec12d0c7d) (w 0x14cc5ce407f825a 0xb5a048c6130c22 0x33404885e32196 0x4c0f581171566))) (q (q (w 0x1492048c01304d6 0x7ba050c0ab1422 0x1f4841821504d2 0x1e2410581970142) (w 0x194402b803b20fe 0x244099800f0026 0xb5c86340578d86 0x15c2d28ab3157e)) (q (w 0x2aca02bc09103d6 0x4c0f5802d092e 0xc404885a500ae 0x502018c01300ae) (w 0x7ac0cf803900ee 0x44403140578062 0x3c17b86d7033a 0x4c15380550062)))) (q (q (q (w 0x105438e8010801f 0xa9c007805721ea 0x460098a690062 0x104426190931ba1) (w 0x2f40a681c705ae 0x7ac15c8011022a 0x1dc018819f00aa 0x4c53482a7001e)) (q (w 0x11ec237400f8076 0x3c0a3801a8023 0xcc007401b8026 0x9a016c013005a) (w 0x1d4016804d0b4a 0x4c0f5800f0036 0x1b8a007c031086a 0x293c16b40138d32))) (q (q (w 0x162c6f3858c8037 0xb60518e54804f 0x211c3e38f0d06fd 0x186c0674031909e) (w 0x8ec11c82f28067 0x15e2858464809b 0x18e366842118c5 0x205203bc3230295)) (q (w 0x262a048c259010a 0x46c03740a18d8e 0x2bf40198ab28147 0x2960128afc8067) (w 0x3a7a053c11b0ca1 0x385a054ca4d0c56 0x2bf2055ca4d0c56 0xce0198079035e))))))) (q (q (q (q (q (q (w 0x40b2057c1830eb5 0x16f463d40c98066 0x2dc7f681d50b82 0x23ac4a88513086e) (w 0x40ac39581d312a6 0x3461ee809a819b 0x336066898b129e 0x76c72a8021124d)) (q (w 0xc3c788050fe6 0x25442898afd0146 0x23ac4ae892f0aae 0x33439586c312a6) (w 0x76a010d02b0192 0x1f4c3c7828907be 0xe8c57e80a30006 0x844a789a9126e))) (q (q (w 0x29406486c3019a 0xd403c40038d86 0x2bf400180330c36 0x180a001c00f20fe) (w 0x792010c50d0bae 0xeac3b180338372 0x75404d40358042 0x18943138c188137)) (q (w 0x32c2c881e48147 0x2412052c021183a 0xd42064c239167a 0x6ea065c57b06d6) (w 0x12fc5c040cd8632 0x1acc16780c281ab 0xeb41d884411cb6 0x1a3416440c38c86)))) (q (q (q (w 0x1b642c787470c1a 0x28645898ea50e02 0x190c22387d30faa 0x36e48a851881af) (w 0x412c4cb86dd1945 0x12e405480dd969e 0x2bf44a680cf05ae 0xc8420c40e19566)) (q (w 0x38e21e80710332 0x74c0708083125e 0x2acc57e806306ea 0x179c06d80aa81c3) (w 0x2acc57e80e112a2 0x20c04d894c8157 0x420a04dc8eb12a6 0x36b401c85a90e1e))) (q (q (w 0x2bf416b8cd10036 0xa2200dcab3017a 0xc4c3ec8a19117e 0x3954274880d100a) (w 0x17ea070c8eb12a6 0xe447681111f4a 0x10c070894d039e 0x3eb47d484190502)) (q (w 0x412c05e821f0036 0x155c00380cd1116 0x2bf40bb809b125e 0x23ac4a981551566) (w 0x170c0558ad70c86 0xdd40be894f0b82 0x20ea01cc00320ca 0x253405b8f0303ce))))) (q (q (q (q (w 0x23ac4a98083086e 0xfc45898b5e8087 0x155c22580d70faa 0x151c43383190086) (w 0xc83283750c86 0x2544021cab30bce 0x170c0558ad70072 0xe60be894f0b82)) (q (w 0x2dc0548f7301b9 0x10dc06783bd05ae 0x26e5598afd0106 0x18c04d80e30bc1) (w 0x5f45598afd03a6 0x3441de406386ea 0x18c4d281d30106 0x26e39583df07ca))) (q (q (w 0x163c12c906b0b15 0x28640ad8701102a 0x1f4c08d812513ea 0x20241448b550f9e) (w 0x2694321809b0bc2 0xdd453286c300c6 0xf7c1f1800320ca 0xe439588f907ca)) (q (w 0x18e0f387f88073 0x2d3c3a686c92129 0x286c223409b8d26 0x1314194910e8153) (w 0x145423c86bd2096 0x4ac613800d0a16 0x2ae57e86930106 0x422441682d71ce9)))) (q (q (q (w 0x2ac4a886e5177e 0x1e444fb87f51006 0x10dc05b8fed03ba 0x253c4ae81d30d26) (w 0x2ae041894d15fa 0x20ec3e780c30891 0x7740d0815f13ee 0x10dc05b8fed061e)) (q (w 0x74c04180ab12b2 0x257c4ae88eb12a6 0x9a055ca6512aa 0x30a44a6805d0022) (w 0x194421e807710ce 0x46c09080871116 0x1f3c4fb81db03ba 0x24bc0e9869302ea))) (q (q (w 0x3f845108c188023 0x1d2c3a686d90d1a 0x25544ae89590c86 0x2c4c551802c80ef) (w 0x1f543eb85910b2a 0x144c32182890152 0x253416b8076805b 0x257c4a9802d07e2)) (q (w 0x2564055892f14ca 0x1de4a6895512ba 0x11bc82585390c19 0x1a6436e83bb173a) (w 0xfc43a6874b0d1a 0x2a657e82d701ae 0x25744a6807712a2 0x1de4ac895512be)))))) (q (q (q (q (q (w 0x222c8058061000d 0x1e4ae88eb12a6 0x91a030c51d0271 0x2c2c76280c11b06) (w 0x17bc57c86e90a9a 0x289c2fb8afd0036 0x293c579846e8037 0x18b458580ca8183)) (q (w 0x6c060854d0dba 0x2bf46b380ad144e 0x2b63f487d28037 0x2dc13280cb94ba) (w 0x190c030904b0036 0x253c4ae80070037 0x98467d4007925e 0x254c445860b0d6a))) (q (q (w 0x30cc65d406191d6 0x219c02283191582 0x22ac03089170b4a 0x2544321892f0086) (w 0x444ac8077000e 0x2ac2ab895d15fa 0x257c361803912aa 0xa2c28140078006)) (q (w 0x4630e86e9166e 0x31b40c2800d14f9 0x2e642378bbf09aa 0x2d3c3a68d2d0dba) (w 0xb5c21b86930136 0x226448b8872801b 0x128c5cc4043935a 0x2f1c06f846e80c3)))) (q (q (q (w 0x44013805d08f6 0x1a4c0308a888023 0x3406885d480c3 0x20c8158ab315fa) (w 0xfcc201902c801b 0xa240ba86fd0aba 0x28643e780c50e02 0x57c3c789f70606)) (q (w 0xdd45598afd03ba 0x1de395899f11f2 0x3a458781991935 0x20e03886930646) (w 0xfd418b80af03b1 0xb465d83db07e6 0x1cac4cf88f92222 0x2a43c4402d8c86))) (q (q (w 0x412c041902d005a 0x27c0478095016e 0x29945598afd2056 0x2f64404807706ea) (w 0x1c0019065001a 0x42016c6c30072 0x1f3c4fb81db0236 0xc4380408382ea)) (q (w 0x6c1b28e33011f 0x20245ec872b1566 0x76200dc3750c86 0x3c3a04ac15d07b6) (w 0x19445bf85a51582 0x4194559801b0f12 0x202404a83650236 0x40b4006872b17b2))))) (q (q (q (q (w 0x1dc043802d0106 0x41940068bd91012 0x1c57e8ab306ea 0x1e01c86c30006) (w 0x363498d2d1731 0x1e003872f1565 0x6e3e880d50a09 0xb65138b7d08dd)) (q (w 0x1c83f40398ca2 0x1a5c7504007801e 0x17c18d8c4b18aa 0x1954011861b0ff6) (w 0x17e1a5894c8047 0x2bbc40687950aa9 0x32c405d40779006 0x11cc05940138026))) (q (q (w 0x12f43fa87ed09ea 0x20e0ef85c50f22 0x2d2480e82d301d1 0x12c6ed4095a12a) (w 0x10b43748dc50c8e 0xec559802f0c36 0x12e36182d70856 0x1c1a054c2711d41)) (q (w 0x1e401d81b30e9e 0x12e023804b090a 0x20640f083e10f09 0x24611f80908157) (w 0x302057c2651bb1 0x27fc17940b39422 0x40b41ba8b270c86 0x4940eb809120ca)))) (q (q (q (w 0x1f0c04888568177 0x60432183830132 0x41948168375164e 0x62c1f183e50176) (w 0x1cac3928671031e 0x4643488c008177 0x3064c59111013e 0x18bc17982a90121)) (q (w 0x1e3c3c88b830f62 0x2cc82540cd83ba 0x3040668087011a 0xd9459386430ca2) (w 0x4194816878906ea 0x19c408d8123024a 0x2dc05d872b0e4a 0x10ac025803b085a))) (q (q (w 0x24c19f80908167 0x2ac1c1862f0132 0x40b41ba8b270c86 0x1e3c3b28b8320ca) (w 0x10ac05d80b303b6 0x10b405b803b0ce2 0x2f6439587250096 0x182059c00f0856)) (q (w 0x46008858b09fa 0x2acc0be82d71799 0x2acc5e3801080c3 0x30602e80bb808e) (w 0x346025811b00c2 0x2f64815809f0301 0x2dc025842b20ca 0x107c696818681ab)))))))) (q (q (q (q (q (q (q (w 0x2ec559817d0032 0x354025805d008e 0x2ee1f183e501a2 0x1d34066844d0189) (w 0x4940918693013e 0xdd481582d7164e 0x10ac8328bd91566 0x1c94394872b0096)) (q (w 0x316025811b0182 0x40ac593809f0155 0x10ac055c72b17b2 0x2ec05b80c50096) (w 0x336059803b085a 0x2545e381ad0b09 0x41945598b270032 0x33402e80b70182))) (q (q (w 0x3140ed878f1706 0x10ac21680b70176 0x2cc01d872b0096 0x4ec23b40b3801e) (w 0x3c205dc1250246 0x2641c1838106ae 0x3782029c05304ca 0xbcc52b8087002e)) (q (w 0x185c317881f0ed6 0x12fc77c8c0f054a 0x25643218ab3005a 0x2dc132804712ba) (w 0x19440258955085a 0x2cc49781211116 0x253a04cc11b0856 0x163c5788c010b86)))) (q (q (q (w 0x3fb408c84710b16 0x46c04c894d00be 0x11c4ae895103a6 0x10b405b826512b2) (w 0x2cc4aa842b125e 0x2c401640998096 0xb6237847b144e 0x222c80583a9020d)) (q (w 0x2c64ae88eb12a6 0x31660786e90059 0x1f1c0ed805303bd 0x185c06240538f2a) (w 0x2c4029881f0c5e 0x2544361894f1566 0x255405b8265008e 0x16c2de80828163))) (q (q (w 0x3d442e2855b0996 0x17c7f68a370e6e 0x19c404c80b1129a 0x190c4a8895303a6) (w 0x994023895d12b2 0x10ac497842d016e 0xec02580b312aa 0x46c060405b801e)) (q (w 0x181202fc04b00b6 0x1d9428583810df2 0x77c181878f0d7e 0x3c7c433808d00e6) (w 0x2c40298641101a 0x2dc361826500be 0x24bc0258955085a 0x11c4ae89510856))))) (q (q (q (q (w 0x309a02fc05b0166 0xc0c4a78ab31eea 0x1ec43fa880305e2 0x3fb40ee879113ee) (w 0x18421680b704ca 0x24bc025895503a6 0x253402d89510856 0xec00780b300be)) (q (w 0x176c243812880b7 0x169471780b90b12 0x1efc0c484cf0d06 0x16c08d860b1042) (w 0x208410e842b125e 0x10ac497805b0c16 0x1e3c557888a80bf 0x253c55980f70f7e))) (q (q (w 0x207c31782591026 0x10b405b826500a6 0x23ac338805b0d86 0x2574321842b125e) (w 0x256402f8955008e 0x245c55940618096 0x3b8c2778de11116 0x253421680b704ca)) (q (w 0x11c4ae805f00c2 0x12c2158955125e 0x1a0c0a7405f80b6 0x10ac5ec83651042) (w 0xea4047406180b6 0x114560874a8107 0x163c36c8ab9089e 0xea404180311d4a)))) (q (q (q (w 0x18402d87bf2006 0x1cac559842b17b2 0x41941ba864300be 0x2aa018d02d0096) (w 0x10b405b8bb302fa 0x18402d804b0856 0x17c018872b1566 0x12e0fd80ec8063)) (q (w 0x3cd420c84570ff9 0x1a4c03880db056e 0x10ac2958bd91566 0x17e023803100b6) (w 0x36c7f187fd0831 0x2acc3498071019e 0x16c215805f17b2 0x2bf400780470062))) (q (q (w 0xc42178e6a8063 0x163c03c8a028063 0x17e12390bc80b7 0xe2a030c2e70665) (w 0xb9c6e2408385ce 0x2661738522811f 0x127204ac2e70129 0xb9c1eb40ab85ce)) (q (w 0x2ce17382e48163 0x26a04ec2e70139 0x1c735409b85ce 0x2de88680078062) (w 0xde42ab80cb1291 0x9944ae86430062 0x25544ac80b7001e 0x306018907e8173)))))) (q (q (q (q (q (w 0x2c9c83286430fd1 0xe8c52e87d306f2 0x30405c872b205a 0x2e61ba800f016e) (w 0x3419e862d166d 0x4408d801906fe 0x2b241d1805d178e 0x2e406081750f9e)) (q (w 0x26c69183808023 0x419416b82651676 0x2dc05c80950c2e 0x1f3c56489f50022) (w 0x30405c81750746 0x46559800f06ea 0xc342c9853d10e5 0xb5c009405d8606))) (q (q (w 0x460238010812b 0x9b204dc48714c5 0x440188003221a 0xdc05940b78d86) (w 0x2dc30d802f00de 0x44018800304da 0xe02386c306f2 0x3fa008c30f0d5d)) (q (w 0x2aa018c4850566 0x3fc03c846d0a6e 0xe001803a806f 0xbaa055c5ab00f1) (w 0x228c47082b3010e 0x2ac01b80ff090a 0x2ac416f403786f2 0xe0018bd88157)))) (q (q (q (w 0x2ce12382450da5 0x47a041c1af0105 0x1a05bc47f05ae 0xe0018439008e) (w 0xa003c0210065 0x10a4001402187b2 0x11e1df80028067 0xa05cc2b10005)) (q (w 0x1b5c00140c18572 0x3361f780028197 0xaaa068c4150005 0x841a140d58042) (w 0x376218800281af 0xa06fc4350005 0xf9c00140e187da 0x3961f4800281c7))) (q (q (w 0xa074c34f0005 0x1a7400140eb8f3a 0x3c6010819481db 0xa07bc9030005) (w 0x16c400140f9a04e 0x3f6715800281f7 0xa07fc0210eb9 0x12440014103870e)) (q (w 0xe2cb8002820f 0x14a088c0210581 0x28c4c740218042 0x26a438e89e080a7) (w 0x44e36f8bb48147 0x26a208ac52d1b59 0x2d8c4e6411f8d12 0x295c0b84127928e))))) (q (q (q (q (w 0x4a61878b3d05de 0x18c2095c83b0185 0x43d580430222 0x3c458989b90102) (w 0x994131812300b2 0x2c0c0af87d51d72 0x1cbc1d18a5d214e 0x11c18782eb0476)) (q (w 0x2b7429783548003 0x21c02385070a16 0x8ec06488ee8087 0x2063d580d480b3) (w 0x375c55082950161 0xeb41fe84468163 0xc2401a80648193 0xbca01ac007060a))) (q (q (w 0x2b2c225406581aa 0x5843d2806481e3 0x1340d083051aae 0x130c07c40658ed6) (w 0x3ae410d88908223 0x186c240808e825b 0xa0c263412f808e 0x1f5450c8b130267)) (q (w 0x3d41878a5d0fa6 0x1a3434c846f025e 0x1d2c3a686d90dba 0x4de015835f008e) (w 0x186c03781070289 0x8a41418a008273 0x2814078413b861e 0x1d1c36c84c7066a)))) (q (q (q (w 0x34408f813b0d1a 0xb5c09b80f187e2 0x28643e789f7061e 0x29743ea8b130fa6) (w 0x1b0c015813901ea 0x11c02a809506be 0x1b643468132826f 0xc3c078874b0e9a)) (q (w 0x1f4c50c87cf13ee 0x3d452e87d51626 0xb5c023805506be 0xac04a8137005e) (w 0x328c2a040f18d86 0x3944cb8d2d0d0e 0x1d3474f86dd0d92 0xb5c65e8003169e))) (q (q (w 0x4e2001c693019e 0xc07840f5805e 0x4ce361802481e3 0x24c44b1809712d5) (w 0x3ae433c40979196 0x1b642dc81378ae6 0x163c5ce8aa5213a 0x28643e789f70266)) (q (w 0x11c0078a5d0fa6 0x1d3406882328273 0x18d42a6868d1c9e 0x1834308850b0962) (w 0x29743ea8b130272 0x3c03a809705ae 0x2541af80f10266 0x3ec3a64139808e))))))) (q (q (q (q (q (q (w 0xac34980db019e 0x3c404a82d70272 0x25e04b888c812b 0x2b24740809f0259) (w 0x297418787cf1606 0x25606e8094819f 0x3c644883a11269 0x429a07ac6c301e9)) (q (w 0x24d2096c09f0c52 0x27dc0968891026e 0x25c7098a5d0f9e 0x15402380f5012a) (w 0x18a4771412d8056 0xe8470d4137808e 0xc3c09b813506ca 0x3c6078802b008e))) (q (q (w 0x3c444083a1118d 0x3d404a812d1e92 0x1d8c00340f180aa 0x43747a888030586) (w 0xe6c090826513ee 0x25ac04b8a81074a 0x258c44689751c1e 0x23bc4b489671262)) (q (w 0x2732003c0551196 0x99444c89b9006a 0x27c58182f91bea 0x2ddc4fb88030f9e) (w 0x222401a8946825b 0x134096893b1272 0x27dc3d887cf1006 0x27c5818b770f22)))) (q (q (q (w 0x1360908134806b 0x1344a3871d06c9 0xd60238035025b 0x20544128b2f1e41) (w 0x1f3c22383ff0e6a 0x2b24184881f109e 0x4841c083cf0042 0x24d475c89911336)) (q (w 0x263c47a898d1122 0x11c33886c3006a 0x4d201ace130d52 0x3c401a8e410742) (w 0x25407a800700aa 0x1406a4007808e 0x1e641c187a901fe 0x1e3c7a882c30eca))) (q (q (w 0xe6c2b9826521ba 0x25ac04b83a50c16 0x24c44b1888d1c1e 0x1b0c46588ef12d2) (w 0x2fc44544005808e 0x17201ac9470092 0x99422c8405044e 0x111c01a82f91a1a)) (q (w 0x3b9c58189f70f9e 0xd604f8b77019e 0x11c01a860b1c81 0x1c00280950142) (w 0x254709867101ea 0x39041d08116806b 0x3d40028035012a 0x37400780070ce2))))) (q (q (q (q (w 0x1fa2002c0df0076 0x37d44d689b51402 0x2aa003c0471272 0xd600985c7182a) (w 0xd7c4b98599168d 0x84406884f006a 0x24c44b589670242 0x274465888d00d2)) (q (w 0x1402386c301ba 0x15f459a8cb0806b 0x27400c801d13da 0x4e009804701ba) (w 0x19dc07180bf09d9 0x16a009c0dd0026 0x430200ec6ff1d4a 0x11bc3a3864d08f6))) (q (q (w 0x640728ef90bde 0x7436c86d51bbe 0x15631680dd023e 0xbbc3a6808708c5) (w 0x334152867d0d02 0x16e023805501a2 0x21c4508a811289 0x6401385b9003a)) (q (w 0x1b4c30c847b0db2 0x374023809d1ece 0x2b0c0ed401d8c5a 0x3dc0e785f31dde) (w 0x7402a805b02ee 0x37404e802b0c5a 0x16ca00ec013008e 0x50c725814513da)))) (q (q (q (w 0x37436586cf0e96 0x174c008402781d2 0x32c34681cf05aa 0x9c37481110d0a) (w 0x27dc00e80e301c2 0x1c50c87cf1452 0x1f54589809d0fa6 0xc3c06e8013115e)) (q (w 0xac01a80470056 0x1406e801306be 0x213c61f87008023 0x84321810d0032) (w 0x25ac4b981210036 0x27446580691262 0x6e36180dd008e 0x76282863d0a0d))) (q (q (w 0x3be45ce804508dd 0x7404382ef054a 0x13b2013c047034a 0x9c2a6862d0b36) (w 0xc3c52e87cf1452 0xd7c00880750036 0x374023802b0026 0x2a40474011800a)) (q (w 0x3f47b3847d1a32 0x11c30d87930de2 0x1224004401381ba 0x44407e80cb0262) (w 0x2630d801301d6 0x4243bd80e51df5 0x646f440138d26 0x1a4c5cc8a89001a)))))) (q (q (q (q (q (w 0x61c071862c801b 0x4c0068527166e 0x1400880098012 0x77a006c01f0076) (w 0x25944ba8121020a 0x232c446893112ce 0x4e08785cc8023 0x225444b88831126)) (q (w 0x1ec023803705d6 0x1e42c78031010e 0x24e400989468033 0x64473893b126e) (w 0x21c03d80dd008e 0x4e03c858f0062 0x231c0798adf11a5 0x4418780131102))) (q (q (w 0x1e401580870b1e 0x374023807b0062 0x140ab800d000a 0x4e0068f488023) (w 0x4d41878629079d 0x37400cce41008e 0x44009802b001a 0x192200dc00d1c26)) (q (w 0xc0c0658d990082 0xf3c05a852f2126 0x37402386291fea 0x4d402383a11dce) (w 0x3747208f47009a 0x44009801b001a 0x460068e13000a 0x374023809d1e8d)))) (q (q (q (w 0x10a00dc005001a 0x41c0ef8617015e 0x207c3e287cb15b6 0xe0484980b5101a) (w 0x1b043148ff50042 0x3b9c36180dd008e 0xac720801f808e 0x4c1af800d0032)) (q (w 0x1406e80110036 0x3d1c06e800d025a 0x3c0068e13001a 0x170c600400581be) (w 0xcc002400d95e2 0x3ec34d877a800b 0x14403850f0bd6 0x4e23581128023))) (q (q (w 0x11bc74884c1076d 0x1bcc01781071752 0x1b0c30d80050b56 0x186c3db87170dbe) (w 0x15642d580108033 0x1fe4613401b800a 0x27c28981e300ee 0x270c48789ab1336)) (q (w 0x1ce45764027861e 0x144c03b86291caa 0x9c050830f013e 0x3d2400285ab008e) (w 0x6470986210056 0x5c7fa40278036 0xc60238087011a 0xc4583905f1d81))))) (q (q (q (q (w 0x11c31486c1008e 0xac0238f49061e 0x6c002802d097e 0x4041e68a8f0c82) (w 0xb425f880701da 0x1401385ab0026 0x6600d8e130032 0x186c01781071d21)) (q (w 0x360c748401b8d86 0x28dc2de85c4804f 0x11bc0608dfa8063 0x41c374812f00be) (w 0x64361861b005e 0x28425a811c806b 0x46c04780f908e2 0x1bc04e802f0036))) (q (q (w 0xd4361861b008e 0x3200dc6c304da 0xc408d858b0b1e 0x258c0e5811908e2) (w 0x2844434400d9c1e 0x20c408d8b450072 0x18bc40f89f50042 0x3406280690c2e)) (q (w 0x25ac1328643000a 0x25cc4b280470d86 0x6400d893112ce 0x3b547718998801b) (w 0x2b2475c83808063 0x297458187cf013e 0xc618780310746 0x11c4513803f0059)))) (q (q (q (w 0x21ec04386331422 0x840398b07103e 0x1402389cb1daa 0x18b401640218d86) (w 0xdfc22c833d1422 0x1f3c0438ac90702 0xe8c52e8ee71606 0xc406286170042)) (q (w 0x86023830f000a 0x78c0ea87f91815 0x26a44cc809f0a26 0xc3c4e0890d136a) (w 0x262c04f8000806b 0x17040ea4001808e 0xc3c853815f1d72 0x29743ea8b1300a6))) (q (q (w 0x24c0b38080806f 0xa0c1638001006e 0x1c58980590252 0x1f3c3e987d51452) (w 0xc3c01a83a314ba 0x21c0354001808e 0x11c432282b30176 0x2e0c56d86330c5e)) (q (w 0x26a452b87af0f66 0x13ac4e5890d1daa 0x21c00b8458800f 0x28a459e82ef0e66) (w 0x1c1d18a5d0f9e 0x185c77c84bf054a 0x194400080c50072 0x14010811b0246))))))))) (q (q (q (q (q (q (w 0xc3c00d80190ce2 0x42a000c047001a 0xc3c49a8e4d03c6 0x2a4a003c93b11ce) (w 0xc3c0d08b030256 0x5fc2e78056802f 0x2c2c05988a91b06 0x26c01686dd017a)) (q (w 0x21c5eb8a11000a 0x11c3978671002e 0x251449c893b11ce 0x18bc13380e6802f) (w 0x29fc40f8191031a 0x140a380470342 0x21c04c801c806b 0x185c77c82a5006a))) (q (q (w 0x11c06286510072 0x24f449d88e7000a 0x190c00380170236 0x24e449b893d128a) (w 0x11c006830f0002 0x2b2000c0190036 0x297413280078c86 0x231c26888d711be)) (q (w 0x6c00c80011196 0x1c3604001808e 0x28c1d18a5d0c52 0x47208f49008e) (w 0x37400c801b0056 0x400480030003 0x11c04180228007 0x79c3fc9042800f)))) (q (q (q (w 0x1a8c3438ff5096a 0x267c80380b90d2e 0x36023809f11f2 0x3fd425a806309e5) (w 0x1a5c35186871c3a 0x270c48789110172 0x28404f800d0e3a 0x129454380470c42)) (q (w 0x142d58807000e 0x1e00180011e92 0x1a1c04d84c311f5 0x401c05c86971df6) (w 0x130c55b400d800a 0x1a5c77d86870136 0x3438e89110172 0x16ac4038a870326))) (q (q (w 0x1c000800d800a 0x1e0018e130006 0x1f0c3fa819b0141 0x19643fd825b0706) (w 0x186425a8015067a 0x11c42c180f9027a 0x41c08d808f0f96 0x40c023806f005e)) (q (w 0xc00086c30c36 0x2c40018e41000e 0x3d0a00ac0470c36 0x29200bc6bf1b32) (w 0x2440428633102e 0x2ffc23887cb009e 0x19c4513846f0b16 0x6636180050ca2))))) (q (q (q (q (w 0x1941448359024d 0x18cc40f87d90f8e 0x11c43e5804f0122 0x289c237858b17fe) (w 0x19441d18671008e 0x6e4e186c3000a 0x1944651832f002d 0x3fd400282f90236)) (q (w 0x11c31483a3050a 0x23e44cf8018802f 0x19b4617801b0e3a 0x46c0918125002e) (w 0xa1404f82f91fea 0x188431486c10142 0x28c1d1800500fa 0x47a48e41008e))) (q (q (w 0x5e00380150006 0x12fc04384710409 0x1a546308a110ce6 0xa1408d8ff50072) (w 0x1402383a3003e 0x18a472086c10146 0x47a48019808e 0x5c00380150006)) (q (w 0x606e80031c26 0x19a001c0110ab1 0xecc85387b5072e 0x28405b82d7013e) (w 0x11c7e3830f000a 0x138c0e08e90800f 0x6947878a47005a 0x16dc0098193000e)))) (q (q (q (w 0xc3148133000a 0x4cc02380050b6e 0x4cc006804a800f 0x142db8003000e) (w 0x142db80031e92 0x18458740078002 0x245c023869301b6 0xf0a006c133000a)) (q (w 0x32008c96f0c86 0x258c48b801100e2 0x1c4b980051e92 0x1b0c012896b04ca) (w 0x3602389310002 0xc0c5b980d31e69 0x36ac3c887b105e2 0x21a40c4808d115a))) (q (q (w 0x3d240028047122e 0x25ac4b28265001a 0x1b0c01280471262 0x1b240df400d8002) (w 0x19342a18c43213a 0xac25880310236 0x169416b80d90c1a 0x245c3618025008e)) (q (w 0x340038001000a 0xe8c04f90a68023 0xac31480a30142 0x11c2d282d701b2) (w 0x1b0c0128011000a 0x4600680070002 0x1d34343804f12b5 0x25043d2869301aa)))))) (q (q (q (q (w 0x8f415280c30eb6 0xfc4200802907aa 0x245c7bc80c910ca 0x251c58987b10f9e) (w 0x36ac38e879113ee 0x24f474089351152 0x24ec49b89450092 0x14023801111ce)) (q (w 0x436180250ce2 0x3c3a008c00d000e 0xac5608021014e 0x142d28009008a) (w 0x12004c6c3004a 0x454013401380fe 0x142d280130a5a 0x18a41d190a68027))) (q (q (w 0x4c7fa808d0146 0x1b0c01280470056 0x2436180250032 0x4003800d0022) (w 0x123c028803c8013 0x1e940c3826701aa 0x1d6c4a082f10ede 0x30c3b987b10496)) (q (w 0xfc420083fd0762 0x57c53f883b0f22 0xc340f390510a76 0x1cbc48b886517ae) (w 0x239c3388005028e 0x11c49e89451276 0x390402488a902fe 0x940068009126e)))) (q (q (w 0x1e00086c3000e 0xe00285b70005 0x1ea406b824901a9 0x3bc005806d0f76) (w 0x295c1c0808b0112 0x1f3c5148ac905e2 0x134446f83d5018e 0x245c42f830d0006)) (q (w 0x23040008671000a 0x9b446b82651196 0x11c00388c70d86 0x3c06e80071c26) (w 0x1980df0076 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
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
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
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
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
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
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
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
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h55 h59 h61 h95 h97 h107 h109 h114
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u125 := (R u61 Z3124 61)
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
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3756,(R u1 Z8 1),(R u1 Z8 1)⟩,Z788,Z1514,(R (R Z2458 u47 47) u64 64)⟩,⟨⟨(R Z295 u66 66),Z3919,(R Z295 u66 66),(R Z295 u66 66)⟩,Z970,(R u107 Z1780 107),Z2745⟩,⟨⟨(R u65 Z449 65),Z4007,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1178 u119 119),(R (R Z2005 u111 111) u119 119),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z624,Z4093,Z624,Z624⟩,(R (R Z1366 u31 31) u59 59),(R u107 Z2205 107),Z3437⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3794,(R u1 Z101 1),(R u1 Z101 1)⟩,Z815,Z1545,(R (R Z2539 u97 97) u114 114)⟩,⟨⟨Z328,Z3938,Z328,Z328⟩,(R u82 Z1012 82),(R u98 Z1827 98),Z2794⟩,⟨⟨Z518,Z4026,Z518,Z518⟩,Z1215,Z2040,(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨(R Z666 u109 109),(R Z4127 u109 109),(R Z666 u109 109),(R Z666 u109 109)⟩,Z1400,(R u107 Z2254 107),Z3496⟩⟩,⟨⟨⟨Z176,Z3848,Z176,Z176⟩,(R u82 (R u65 Z859 65) 82),Z1617,Z2647⟩,⟨⟨Z362,Z3961,Z362,Z362⟩,Z1076,Z1888,(R Z2911 u128 128)⟩,⟨⟨(R u107 Z557 107),Z4046,(R u107 Z557 107),(R u107 Z557 107)⟩,Z1251,Z2059,Z3221⟩,⟨⟨Z714,Z4149,Z714,Z714⟩,Z1432,(R u61 Z2286 61),Z3575⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3899,(R u65 Z226 65),(R u65 Z226 65)⟩,Z926,(R u34 (R u1 Z1669 1) 34),Z2690⟩,⟨⟨Z403,Z3980,Z403,Z403⟩,(R u82 Z1120 82),(R u98 Z1944 98),Z2994⟩,⟨⟨Z604,Z4065,Z604,Z604⟩,(R u18 Z1303 18),(R u34 Z2134 34),Z3327⟩,⟨⟨(R (R Z750 u31 31) u47 47),Z4167,(R (R Z750 u31 31) u47 47),(R (R Z750 u31 31) u47 47)⟩,(R u61 Z1465 61),Z2368,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,Z792,Z1525,Z2476⟩,⟨⟨Z303,Z3923,Z303,Z303⟩,(R u18 Z983 18),Z1791,(R Z2751 u125 125)⟩,⟨⟨Z460,Z4011,Z460,Z460⟩,Z1187,(R (R Z2010 u111 111) u119 119),Z3113⟩,⟨⟨Z628,Z4101,Z628,Z628⟩,Z1370,(R (R u107 Z2220 107) u123 123),Z3458⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3813,(R u65 Z116 65),(R u65 Z116 65)⟩,Z819,(R u127 (R u95 Z1583 95) 127),(R u34 (R u18 Z2561 18) 34)⟩,⟨⟨Z333,Z3944,Z333,Z333⟩,Z1037,(R u98 Z1837 98),Z2859⟩,⟨⟨Z539,Z4031,Z539,Z539⟩,Z1224,Z2044,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨(R Z670 u109 109),(R Z4131 u109 109),(R Z670 u109 109),(R Z670 u109 109)⟩,Z1404,(R u107 Z2258 107),Z3521⟩⟩,⟨⟨⟨(R Z188 u66 66),Z3860,(R Z188 u66 66),(R Z188 u66 66)⟩,(R u18 Z894 18),(R (R Z1630 u31 31) u64 64),Z2655⟩,⟨⟨Z381,Z3965,Z381,Z381⟩,(R u18 Z1087 18),Z1905,Z2946⟩,⟨⟨Z569,Z4050,Z569,Z569⟩,Z1271,Z2063,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z719,Z4155,Z719,Z719⟩,Z1438,Z2330,Z3601⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3903,(R u65 Z233 65),(R u65 Z233 65)⟩,Z937,(R u98 Z1735 98),(R Z2695 u114 114)⟩,⟨⟨(R u1 Z411 1),Z3984,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1135,Z1955,Z3001⟩,⟨⟨Z611,Z4071,Z611,Z611⟩,(R u82 Z1319 82),(R u98 Z2148 98),Z3337⟩,⟨(R Z772 u111 111),(R u95 Z1475 95),Z2374,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3769,(R u65 Z26 65),(R u65 Z26 65)⟩,Z796,Z1534,(R (R Z2484 u111 111) u128 128)⟩,⟨⟨Z310,Z3928,Z310,Z310⟩,(R u82 Z998 82),(R u34 Z1800 34),Z2778⟩,⟨⟨Z486,Z4016,Z486,Z486⟩,Z1192,Z2016,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z633,Z4108,Z633,Z633⟩,Z1381,Z2235,Z3464⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3826,(R u65 Z126 65),(R u65 Z126 65)⟩,Z823,(R u127 (R u95 Z1592 95) 127),(R (R Z2619 u55 55) u59 59)⟩,⟨⟨Z342,(R Z3951 u109 109),Z342,Z342⟩,Z1058,(R u98 Z1841 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z544,Z4035,Z544,Z544⟩,Z1228,Z2051,(R u61 Z3182 61)⟩,⟨⟨Z694,Z4137,Z694,Z694⟩,Z1412,Z2265,Z3540⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3866,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z903 82),(R u95 Z1637 95),Z2671⟩,⟨⟨Z385,(R Z3971 u109 109),Z385,Z385⟩,(R u18 Z1095 18),(R u34 Z1918 34),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨Z588,Z4056,Z588,Z588⟩,Z1282,Z2100,(R Z3229 u128 128)⟩,⟨⟨Z723,Z4159,Z723,Z723⟩,Z1442,Z2339,Z3615⟩⟩,⟨⟨⟨Z249,Z3909,Z249,Z249⟩,Z953,Z1746,Z2700⟩,⟨⟨(R u1 Z423 1),Z3988,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1154 u31 31) u55 55),(R (R Z1979 u47 47) u55 55),(R Z3013 u114 114)⟩,⟨⟨Z615,Z4076,Z615,Z615⟩,(R u82 Z1328 82),(R u98 Z2157 98),Z3378⟩,⟨Z780,Z1500,(R Z2378 u109 109),Z3680⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3787,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z808,Z1539,Z2513⟩,⟨⟨Z317,Z3934,Z317,Z317⟩,(R u82 Z1008 82),(R u34 Z1811 34),Z2787⟩,⟨⟨(R Z510 u66 66),Z4020,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1202,Z2025,(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨Z646,Z4112,Z646,Z646⟩,Z1395,Z2242,Z3489⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3831,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 (R u1 Z833 1) 18),(R u127 (R u95 Z1598 95) 127),(R (R Z2642 u119 119) u123 123)⟩,⟨⟨Z347,Z3957,Z347,Z347⟩,Z1069,Z1866,(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u107 Z548 107),Z4041,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1232,Z2055,(R u61 Z3187 61)⟩,⟨⟨Z703,Z4141,Z703,Z703⟩,Z1427,Z2269,Z3553⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3881,(R u1 Z211 1),(R u1 Z211 1)⟩,(R (R u82 (R Z916 u66 66) 82) u114 114),Z1649,Z2680⟩,⟨⟨Z399,Z3976,Z399,Z399⟩,(R u82 Z1109 82),(R u98 Z1937 98),Z2965⟩,⟨⟨Z594,Z4061,Z594,Z594⟩,(R u18 Z1293 18),(R u34 Z2126 34),Z3321⟩,⟨⟨(R Z746 u47 47),Z4163,(R Z746 u47 47),(R Z746 u47 47)⟩,Z1447,Z2344,Z3619⟩⟩,⟨⟨⟨Z281,Z3915,Z281,Z281⟩,Z964,(R Z1770 u43 43),(R u61 Z2720 61)⟩,⟨⟨(R u65 Z441 65),(R Z3997 u109 109),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u95 Z1160 95),Z1985,Z3091⟩,⟨⟨Z619,(R Z4083 u109 109),Z619,Z619⟩,Z1341,(R u98 Z2163 98),Z3418⟩,⟨Z784,Z1504,Z2446,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3758,(R u1 Z9 1),(R u1 Z9 1)⟩,Z789,Z1515,(R (R Z2459 u47 47) u64 64)⟩,⟨⟨(R Z296 u66 66),Z3920,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z971 18),(R u107 Z1781 107),(R (R Z2747 u119 119) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4008,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1182,(R Z2006 u111 111),(R Z3097 u64 64)⟩,⟨⟨Z625,Z4095,Z625,Z625⟩,(R (R Z1367 u31 31) u59 59),(R u107 Z2211 107),Z3439⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3795,(R u1 Z102 1),(R u1 Z102 1)⟩,Z816,Z1546,(R u34 (R u18 Z2551 18) 34)⟩,⟨⟨Z330,Z3939,Z330,Z330⟩,Z1021,(R u98 Z1828 98),Z2795⟩,⟨⟨Z524,Z4028,Z524,Z524⟩,Z1218,Z2041,(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨(R Z667 u109 109),(R Z4128 u109 109),(R Z667 u109 109),(R Z667 u109 109)⟩,Z1401,(R u107 Z2255 107),Z3500⟩⟩,⟨⟨⟨Z184,Z3849,Z184,Z184⟩,(R u82 (R u65 Z862 65) 82),Z1623,Z2652⟩,⟨⟨Z374,Z3962,Z374,Z374⟩,(R u18 Z1077 18),Z1894,Z2912⟩,⟨⟨(R u107 Z558 107),Z4047,(R u107 Z558 107),(R u107 Z558 107)⟩,Z1260,Z2060,Z3222⟩,⟨⟨Z715,Z4151,Z715,Z715⟩,Z1433,(R u61 Z2296 61),Z3577⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3900,(R u65 Z227 65),(R u65 Z227 65)⟩,Z934,(R u34 Z1720 34),Z2691⟩,⟨⟨Z404,Z3981,Z404,Z404⟩,(R u82 Z1121 82),(R u98 Z1948 98),Z2995⟩,⟨⟨Z605,Z4067,Z605,Z605⟩,(R u18 Z1306 18),(R u34 Z2135 34),Z3328⟩,⟨Z755,(R u61 Z1466 61),Z2369,Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3763,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z793,Z1529,Z2479⟩,⟨⟨Z306,Z3924,Z306,Z306⟩,(R u18 Z984 18),(R u107 Z1792 107),(R (R Z2752 u119 119) u125 125)⟩,⟨⟨Z471,Z4012,Z471,Z471⟩,Z1189,Z2011,Z3117⟩,⟨⟨Z630,(R Z4104 u109 109),Z630,Z630⟩,(R u95 Z1372 95),(R (R (R u107 Z2221 107) u111 111) u123 123),Z3460⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3816,(R u65 Z117 65),(R u65 Z117 65)⟩,Z820,(R u127 (R u95 Z1586 95) 127),Z2594⟩,⟨⟨Z335,Z3945,Z335,Z335⟩,Z1048,(R u98 Z1838 98),Z2878⟩,⟨⟨Z541,Z4032,Z541,Z541⟩,Z1225,Z2045,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z671,(R Z4132 u109 109),Z671,Z671⟩,Z1406,(R u107 Z2259 107),Z3524⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3861,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 (R Z900 u2 2) 18),(R (R Z1631 u31 31) u64 64),Z2664⟩,⟨⟨Z382,Z3966,Z382,Z382⟩,(R u18 Z1088 18),(R u34 Z1910 34),Z2947⟩,⟨⟨Z572,Z4051,Z572,Z572⟩,Z1274,Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z720,Z4156,Z720,Z720⟩,Z1439,Z2331,Z3602⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3904,(R u65 Z237 65),(R u65 Z237 65)⟩,Z940,(R u98 Z1736 98),(R Z2696 u114 114)⟩,⟨⟨(R u1 Z414 1),Z3985,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1141,Z1958,Z3003⟩,⟨⟨Z612,Z4073,Z612,Z612⟩,(R u82 Z1322 82),(R u98 Z2151 98),Z3339⟩,⟨Z777,Z1478,Z2375,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3773,(R u65 Z28 65),(R u65 Z28 65)⟩,Z797,Z1535,(R (R Z2485 u111 111) u128 128)⟩,⟨⟨Z314,(R Z3930 u109 109),Z314,Z314⟩,(R u82 Z999 82),(R u34 Z1801 34),Z2781⟩,⟨⟨Z497,Z4017,Z497,Z497⟩,Z1197,Z2019,(R Z3121 u123 123)⟩,⟨⟨Z634,Z4109,Z634,Z634⟩,(R u95 Z1384 95),Z2236,Z3465⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3828,(R u65 Z127 65),(R u65 Z127 65)⟩,Z824,(R u127 (R u95 Z1594 95) 127),(R (R Z2620 u55 55) u59 59)⟩,⟨⟨Z344,Z3952,Z344,Z344⟩,Z1059,Z1850,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨(R u107 Z545 107),Z4036,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1229,Z2052,(R u61 Z3183 61)⟩,⟨⟨Z695,Z4138,Z695,Z695⟩,Z1413,Z2266,Z3542⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3868,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z906 82),(R u95 Z1640 95),Z2673⟩,⟨⟨Z387,Z3972,Z387,Z387⟩,(R u82 Z1103 82),(R u34 Z1922 34),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨Z590,Z4057,Z590,Z590⟩,Z1285,(R u107 Z2106 107),Z3317⟩,⟨⟨Z724,Z4160,Z724,Z724⟩,Z1443,Z2341,Z3616⟩⟩,⟨⟨⟨Z262,Z3912,Z262,Z262⟩,Z961,Z1752,(R u61 Z2705 61)⟩,⟨⟨(R u65 Z434 65),Z3989,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1155 u31 31) u55 55),(R (R Z1982 u47 47) u55 55),(R Z3015 u114 114)⟩,⟨⟨Z616,Z4077,Z616,Z616⟩,(R u82 Z1329 82),(R u98 Z2158 98),Z3395⟩,⟨Z781,Z1501,(R Z2379 u109 109),Z3683⟩⟩⟩,⟨⟨⟨⟨Z88,Z3789,Z88,Z88⟩,Z810,Z1540,Z2525⟩,⟨⟨Z318,Z3935,Z318,Z318⟩,(R u82 Z1009 82),(R u34 Z1812 34),Z2788⟩,⟨⟨Z512,Z4022,Z512,Z512⟩,Z1205,Z2028,(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z647,Z4113,Z647,Z647⟩,Z1397,(R u107 Z2250 107),Z3491⟩⟩,⟨⟨⟨(R Z164 u2 2),Z3832,(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 (R u1 Z836 1) 18),(R u127 (R u95 Z1599 95) 127),(R Z2644 u123 123)⟩,⟨⟨Z350,Z3958,Z350,Z350⟩,Z1070,Z1867,(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u107 Z551 107),Z4042,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1233,Z2056,Z3195⟩,⟨⟨Z704,Z4143,Z704,Z704⟩,Z1428,Z2275,Z3559⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3895,(R u1 Z213 1),(R u1 Z213 1)⟩,Z917,(R Z1658 u128 128),Z2681⟩,⟨⟨Z400,Z3977,Z400,Z400⟩,(R u82 Z1113 82),(R u98 Z1938 98),Z2968⟩,⟨⟨Z595,Z4062,Z595,Z595⟩,(R u18 Z1297 18),(R u34 Z2128 34),Z3323⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z4164,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,(R u61 Z1454 61),Z2345,Z3620⟩⟩,⟨⟨⟨Z282,Z3916,Z282,Z282⟩,Z965,(R u107 Z1777 107),Z2732⟩,⟨⟨(R u65 Z443 65),(R Z3998 u109 109),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u95 Z1166 95),Z1988,(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z620,Z4085,Z620,Z620⟩,Z1349,Z2166,Z3424⟩,⟨Z785,Z1510,Z2448,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3760,(R u1 Z12 1),(R u1 Z12 1)⟩,Z790,Z1516,(R (R Z2460 u47 47) u64 64)⟩,⟨⟨(R Z298 u66 66),Z3921,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u18 Z972 18),(R u107 Z1789 107),(R (R Z2748 u119 119) u125 125)⟩,⟨⟨(R u65 Z452 65),Z4009,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1184,(R (R Z2008 u111 111) u119 119),Z3111⟩,⟨⟨Z626,Z4097,Z626,Z626⟩,(R u95 Z1368 95),(R (R (R u107 Z2217 107) u111 111) u123 123),Z3445⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,Z817,Z1547,(R u34 (R u18 Z2557 18) 34)⟩,⟨⟨Z331,Z3940,Z331,Z331⟩,Z1023,(R u98 Z1829 98),(R Z2802 u114 114)⟩,⟨⟨Z529,Z4029,Z529,Z529⟩,Z1222,Z2042,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R Z668 u109 109),(R Z4129 u109 109),(R Z668 u109 109),(R Z668 u109 109)⟩,Z1402,(R u107 Z2256 107),Z3517⟩⟩,⟨⟨⟨Z185,Z3854,Z185,Z185⟩,(R u82 (R u65 Z864 65) 82),(R (R Z1628 u31 31) u64 64),Z2653⟩,⟨⟨Z377,Z3963,Z377,Z377⟩,(R u18 Z1081 18),(R (R Z1900 u97 97) u109 109),(R u61 Z2919 61)⟩,⟨⟨Z559,Z4048,Z559,Z559⟩,Z1265,Z2061,Z3223⟩,⟨⟨Z716,Z4153,Z716,Z716⟩,Z1436,(R Z2298 u47 47),Z3578⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3901,(R u65 Z231 65),(R u65 Z231 65)⟩,Z935,(R u34 Z1723 34),Z2692⟩,⟨⟨Z405,Z3982,Z405,Z405⟩,Z1126,(R u98 Z1949 98),Z2997⟩,⟨⟨Z607,(R Z4069 u109 109),Z607,Z607⟩,(R u18 Z1308 18),(R u34 Z2137 34),Z3333⟩,⟨(R u95 Z756 95),(R u61 Z1467 61),Z2370,Z3642⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3764,(R u65 Z24 65),(R u65 Z24 65)⟩,Z794,Z1530,(R (R Z2482 u111 111) u128 128)⟩,⟨⟨Z308,Z3925,Z308,Z308⟩,(R u18 Z985 18),(R Z1795 u97 97),Z2753⟩,⟨⟨(R Z483 u2 2),Z4013,(R Z483 u2 2),(R Z483 u2 2)⟩,Z1190,Z2013,(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z631,Z4105,Z631,Z631⟩,(R u95 Z1378 95),(R (R (R u107 Z2222 107) u111 111) u123 123),Z3462⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,Z821,(R u127 (R u95 Z1588 95) 127),(R (R Z2615 u55 55) u59 59)⟩,⟨⟨Z336,Z3946,Z336,Z336⟩,Z1053,(R u98 Z1839 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨(R u107 Z542 107),Z4033,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1226,Z2046,(R u61 Z3149 61)⟩,⟨⟨Z690,Z4135,Z690,Z690⟩,Z1407,Z2261,Z3536⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3863,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z901 82),(R u95 Z1634 95),Z2665⟩,⟨⟨Z383,Z3967,Z383,Z383⟩,(R u18 Z1089 18),(R u34 Z1916 34),Z2948⟩,⟨⟨Z575,Z4053,Z575,Z575⟩,Z1277,(R u107 Z2093 107),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z721,Z4157,Z721,Z721⟩,Z1440,Z2332,Z3613⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3906,(R u65 Z238 65),(R u65 Z238 65)⟩,Z950,(R u98 Z1739 98),(R Z2697 u114 114)⟩,⟨⟨(R u1 Z417 1),Z3986,(R u1 Z417 1),(R u1 Z417 1)⟩,(R (R Z1151 u31 31) u55 55),Z1959,Z3004⟩,⟨⟨Z613,Z4074,Z613,Z613⟩,(R u82 Z1323 82),(R u98 Z2152 98),Z3351⟩,⟨Z778,(R u95 Z1484 95),(R Z2376 u109 109),Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3774,(R u65 Z29 65),(R u65 Z29 65)⟩,Z805,Z1536,(R (R Z2486 u111 111) u128 128)⟩,⟨⟨Z315,Z3931,Z315,Z315⟩,(R u82 Z1000 82),(R u34 Z1802 34),Z2782⟩,⟨⟨Z498,Z4018,Z498,Z498⟩,Z1199,Z2020,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z643,Z4110,Z643,Z643⟩,(R Z1391 u123 123),Z2240,Z3467⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3829,(R u65 Z128 65),(R u65 Z128 65)⟩,Z826,(R u127 (R u95 Z1595 95) 127),Z2623⟩,⟨⟨Z345,Z3955,Z345,Z345⟩,Z1064,Z1852,Z2897⟩,⟨⟨Z546,Z4038,Z546,Z546⟩,Z1230,Z2053,(R u61 Z3184 61)⟩,⟨⟨Z701,Z4139,Z701,Z701⟩,Z1423,Z2267,Z3543⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3872,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z907 82),Z1644,Z2678⟩,⟨⟨Z391,Z3973,Z391,Z391⟩,(R u82 Z1107 82),(R u98 Z1932 98),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨Z592,Z4059,Z592,Z592⟩,Z1288,(R (R Z2115 u97 97) u109 109),Z3318⟩,⟨⟨Z729,Z4161,Z729,Z729⟩,Z1445,Z2342,Z3617⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3913,(R Z272 u2 2),(R Z272 u2 2)⟩,Z962,Z1765,(R u61 Z2708 61)⟩,⟨⟨(R u65 Z437 65),Z3993,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u95 Z1157 95),(R (R Z1983 u47 47) u55 55),(R Z3017 u114 114)⟩,⟨⟨Z617,Z4078,Z617,Z617⟩,(R u82 Z1332 82),(R u98 Z2160 98),Z3397⟩,⟨Z782,Z1502,(R Z2380 u109 109),Z3684⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3791,(R u1 Z89 1),(R u1 Z89 1)⟩,Z812,Z1541,(R (R Z2537 u97 97) u114 114)⟩,⟨⟨Z319,Z3936,Z319,Z319⟩,(R u82 Z1010 82),(R u34 Z1813 34),Z2789⟩,⟨⟨Z513,(R Z4024 u109 109),Z513,Z513⟩,Z1212,Z2031,(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z650,(R Z4124 u109 109),Z650,Z650⟩,Z1398,(R u107 Z2252 107),Z3493⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3842,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 (R u1 Z838 1) 18),(R u95 Z1600 95),(R (R Z2645 u119 119) u123 123)⟩,⟨⟨Z351,Z3959,Z351,Z351⟩,Z1072,Z1877,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u107 Z554 107),Z4044,(R u107 Z554 107),(R u107 Z554 107)⟩,Z1235,Z2057,Z3196⟩,⟨⟨Z705,Z4145,Z705,Z705⟩,Z1429,(R u61 Z2284 61),Z3560⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3896,(R u65 Z221 65),(R u65 Z221 65)⟩,Z922,(R u34 (R u1 Z1663 1) 34),Z2682⟩,⟨⟨Z401,Z3978,Z401,Z401⟩,(R u82 Z1114 82),(R u98 Z1942 98),Z2990⟩,⟨⟨Z597,Z4063,Z597,Z597⟩,(R u18 Z1299 18),(R u34 Z2131 34),Z3324⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z4165,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,(R u61 Z1456 61),Z2354,Z3632⟩⟩,⟨⟨⟨Z287,Z3917,Z287,Z287⟩,Z966,Z1778,Z2733⟩,⟨⟨(R u65 Z446 65),Z4000,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u95 Z1169 95),Z1991,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z621,Z4087,Z621,Z621⟩,(R (R Z1363 u31 31) u59 59),(R u107 Z2198 107),Z3432⟩,⟨Z786,Z1512,Z2453,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3761,(R u1 Z14 1),(R u1 Z14 1)⟩,Z791,Z1522,Z2474⟩,⟨⟨Z300,Z3922,Z300,Z300⟩,(R u18 Z981 18),(R u107 Z1790 107),(R (R Z2750 u119 119) u125 125)⟩,⟨⟨Z455,Z4010,Z455,Z455⟩,Z1186,(R (R Z2009 u111 111) u119 119),Z3112⟩,⟨⟨Z627,Z4099,Z627,Z627⟩,Z1369,(R (R (R u107 Z2219 107) u111 111) u123 123),Z3452⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,Z818,Z1552,(R u34 (R u18 Z2560 18) 34)⟩,⟨⟨Z332,Z3943,Z332,Z332⟩,Z1025,(R u98 Z1836 98),(R Z2805 u114 114)⟩,⟨⟨(R Z536 u43 43),Z4030,(R Z536 u43 43),(R Z536 u43 43)⟩,Z1223,Z2043,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R Z669 u109 109),(R Z4130 u109 109),(R Z669 u109 109),(R Z669 u109 109)⟩,Z1403,(R u107 Z2257 107),Z3519⟩⟩,⟨⟨⟨Z186,Z3858,Z186,Z186⟩,(R u82 (R u65 Z866 65) 82),(R (R Z1629 u31 31) u64 64),Z2654⟩,⟨⟨Z378,Z3964,Z378,Z378⟩,(R u18 Z1083 18),(R (R Z1903 u97 97) u109 109),(R u61 Z2930 61)⟩,⟨⟨Z565,Z4049,Z565,Z565⟩,Z1268,Z2062,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z718,Z4154,Z718,Z718⟩,Z1437,Z2329,Z3579⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3902,(R u65 Z232 65),(R u65 Z232 65)⟩,Z936,(R u34 (R Z1729 u2 2) 34),Z2693⟩,⟨⟨Z406,Z3983,Z406,Z406⟩,Z1129,(R u98 Z1950 98),Z2998⟩,⟨⟨Z608,Z4070,Z608,Z608⟩,(R u82 Z1316 82),(R u98 Z2145 98),Z3335⟩,⟨(R u95 Z767 95),(R u95 Z1474 95),Z2371,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3765,(R u65 Z25 65),(R u65 Z25 65)⟩,Z795,Z1533,(R Z2483 u111 111)⟩,⟨⟨Z309,Z3926,Z309,Z309⟩,(R u82 Z997 82),Z1799,Z2755⟩,⟨⟨(R Z484 u2 2),Z4015,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1191,Z2014,(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z632,Z4106,Z632,Z632⟩,(R u95 Z1379 95),Z2223,Z3463⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,Z822,(R u127 (R u95 Z1589 95) 127),(R (R Z2616 u55 55) u59 59)⟩,⟨⟨Z341,Z3949,Z341,Z341⟩,Z1057,(R u98 Z1840 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z543,Z4034,Z543,Z543⟩,Z1227,Z2047,Z3177⟩,⟨⟨Z693,Z4136,Z693,Z693⟩,Z1411,Z2262,Z3539⟩⟩,⟨⟨⟨Z194,Z3864,Z194,Z194⟩,(R u82 Z902 82),(R u95 Z1635 95),Z2670⟩,⟨⟨Z384,Z3969,Z384,Z384⟩,(R u18 Z1094 18),(R u34 Z1917 34),Z2958⟩,⟨⟨Z586,(R Z4055 u109 109),Z586,Z586⟩,Z1280,(R u107 Z2094 107),(R Z3228 u125 125)⟩,⟨⟨Z722,Z4158,Z722,Z722⟩,Z1441,Z2333,Z3614⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z3908 u109 109),(R u65 Z239 65),(R u65 Z239 65)⟩,Z952,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z420 1),Z3987,(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1153 u31 31) u55 55),Z1965,Z3010⟩,⟨⟨Z614,Z4075,Z614,Z614⟩,(R u82 Z1325 82),(R u98 Z2154 98),Z3357⟩,⟨Z779,(R Z1498 u125 125),(R Z2377 u109 109),Z3670⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3784,(R u65 Z31 65),(R u65 Z31 65)⟩,Z807,Z1538,Z2488⟩,⟨⟨Z316,Z3932,Z316,Z316⟩,(R u82 Z1007 82),(R u34 Z1810 34),Z2783⟩,⟨⟨(R Z509 u66 66),Z4019,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1200,Z2021,(R Z3123 u128 128)⟩,⟨⟨Z645,Z4111,Z645,Z645⟩,Z1394,Z2241,Z3488⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3830,(R u65 Z129 65),(R u65 Z129 65)⟩,Z827,(R u127 (R u95 Z1597 95) 127),(R (R Z2641 u119 119) u123 123)⟩,⟨⟨Z346,Z3956,Z346,Z346⟩,Z1065,Z1854,Z2898⟩,⟨⟨(R u107 Z547 107),(R Z4040 u109 109),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1231,Z2054,(R u61 Z3186 61)⟩,⟨⟨Z702,Z4140,Z702,Z702⟩,Z1424,Z2268,Z3547⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3875,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z910 82),Z1646,Z2679⟩,⟨⟨Z398,Z3975,Z398,Z398⟩,(R u82 Z1108 82),(R u98 Z1936 98),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z593,Z4060,Z593,Z593⟩,(R u18 Z1290 18),Z2117,Z3319⟩,⟨⟨Z735,Z4162,Z735,Z735⟩,Z1446,Z2343,Z3618⟩⟩,⟨⟨⟨Z275,Z3914,Z275,Z275⟩,Z963,(R Z1768 u43 43),(R u61 Z2709 61)⟩,⟨⟨(R u65 Z440 65),Z3994,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1158,(R (R Z1984 u47 47) u55 55),Z3071⟩,⟨⟨Z618,Z4079,Z618,Z618⟩,(R u82 Z1334 82),(R u98 Z2161 98),Z3399⟩,⟨Z783,Z1503,Z2435,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3792,(R u1 Z100 1),(R u1 Z100 1)⟩,Z814,Z1542,(R (R Z2538 u97 97) u114 114)⟩,⟨⟨Z320,Z3937,Z320,Z320⟩,(R u82 Z1011 82),(R u98 Z1826 98),Z2793⟩,⟨⟨Z517,Z4025,Z517,Z517⟩,Z1213,Z2039,(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z652,(R Z4125 u109 109),Z652,Z652⟩,Z1399,(R u107 Z2253 107),Z3495⟩⟩,⟨⟨⟨Z172,Z3847,Z172,Z172⟩,(R u18 (R u1 Z840 1) 18),Z1606,(R (R Z2646 u119 119) u123 123)⟩,⟨⟨Z352,Z3960,Z352,Z352⟩,Z1074,Z1881,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u107 Z556 107),Z4045,(R u107 Z556 107),(R u107 Z556 107)⟩,Z1247,Z2058,Z3220⟩,⟨⟨Z706,Z4147,Z706,Z706⟩,Z1430,Z2285,Z3572⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3897,(R u65 Z225 65),(R u65 Z225 65)⟩,Z924,(R u34 (R u1 Z1666 1) 34),Z2683⟩,⟨⟨Z402,Z3979,Z402,Z402⟩,(R u82 Z1115 82),(R u98 Z1943 98),Z2992⟩,⟨⟨Z599,Z4064,Z599,Z599⟩,(R u18 Z1302 18),(R u34 Z2132 34),Z3325⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z4166,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,(R u61 Z1457 61),Z2367,Z3635⟩⟩,⟨⟨⟨Z288,Z3918,Z288,Z288⟩,Z969,Z1779,Z2736⟩,⟨⟨(R u65 Z447 65),Z4006,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u95 Z1172 95),Z1997,(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z622,Z4091,Z622,Z622⟩,(R (R Z1364 u31 31) u59 59),(R u107 Z2200 107),Z3434⟩,⟨Z787,Z1513,(R (R Z2456 u47 47) u64 64),Z3745⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
