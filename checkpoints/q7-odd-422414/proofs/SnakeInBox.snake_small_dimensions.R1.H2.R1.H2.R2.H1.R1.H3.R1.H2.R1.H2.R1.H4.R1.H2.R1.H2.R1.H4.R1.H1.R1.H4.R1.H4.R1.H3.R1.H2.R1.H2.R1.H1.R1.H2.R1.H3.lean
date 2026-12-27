import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (lf 90119) (lf 1035920284480454790) (lf 43985767284750) (lf 3260675)) (node (lf 113810124972175) (lf 26941189365777) (lf 47834259308566) (lf 15369175064)) (node (lf 963857191810515078) (lf 35737953443865) (lf 6510313552) (lf 102266258800686)) (node (lf 53328528793629) (lf 1876173) (lf 68727060930605) (lf 117661569302606))) (node (node (lf 10134610055) (lf 1400875) (lf 132505178595533) (lf 3178821)) (node (lf 114908697059465) (lf 132504104607919) (lf 15101239449) (lf 119857237147676)) (node (lf 50031738724379) (lf 32438948806682) (lf 860261) (lf 12885426230)) (node (lf 53330676293649) (lf 1035941177416278150) (lf 132506990739664) (lf 131955757547606))) (node (node (lf 10403045515) (lf 8633913990596238000266) (lf 8265082710607389065360) (lf 3187075)) (node (lf 12013707411) (lf 92487031301390908245950482) (lf 50583642390554) (lf 113260301500446)) (node (lf 120409073868947) (lf 103916399665309) (lf 1908841) (lf 113262180548666)) (node (lf 123708011454617) (lf 99740291233316286277107722) (lf 2007157) (lf 131956428636256))) (node (node (lf 918828891648401546) (lf 8707709976289488486540) (lf 1089988771796639890) (lf 131951059927056)) (node (lf 954862087250813074) (lf 12148170901) (lf 68725987057741) (lf 12483584058)) (node (lf 6936696433977169445004) (lf 35738154827808) (lf 9150666052578913616040) (lf 123158187999296)) (node (lf 1417385) (lf 6241755149) (lf 843863) (lf 133056342933606)))) (node (node (node (lf 1138823) (lf 3825606697) (lf 936862535504150670) (lf 3195173)) (node (lf 113810124955783) (lf 62125695688745) (lf 118211661586583) (lf 133051108442136)) (node (lf 10268893333) (lf 136902151184565) (lf 6510215200) (lf 117659421818926)) (node (lf 35736342749201) (lf 56630687948871) (lf 132507057627309) (lf 126457662455886))) (node (node (lf 13355901063) (lf 58827831861259) (lf 114912858284177) (lf 3162443)) (node (lf 114910844559497) (lf 132503030833297) (lf 16711950489) (lf 128653330300956)) (node (lf 87421711769747) (lf 846779546229620890) (lf 1908965) (lf 14630469686)) (node (lf 88521357598865) (lf 1646791) (lf 132506722107568) (lf 123159932829786))) (node (node (lf 13624369291) (lf 4094042157) (lf 63228026216531) (lf 86871082516496)) (node (lf 14161207443) (lf 133603213598867) (lf 120960977617098) (lf 10604027934)) (node (lf 8043618172539944263818) (lf 864795044787683500) (lf 66528037642313) (lf 12483076154)) (node (lf 319523) (lf 129207314784459) (lf 136905641320629) (lf 15435874405))) (node (node (lf 43433863553039) (lf 26391433494542) (lf 1745107) (lf 85772107743256)) (node (lf 47830836387863) (lf 12685058197) (lf 123709890977949) (lf 14362632278)) (node (lf 8117414155484147122316) (lf 12953526449) (lf 59380809351210) (lf 133053792796736)) (node (lf 1876141) (lf 15906480331) (lf 2039929) (lf 136355146301546)))) (node (node (node (lf 1335435) (lf 11342766217) (lf 1712209) (lf 3326245)) (node (lf 7600842263877932630150) (lf 62126769446957) (lf 14430150809) (lf 10940022812)) (node (lf 101715094446217) (lf 136902151184537) (lf 1859683) (lf 15369355310)) (node (lf 35736342732825) (lf 113812943986823) (lf 1080994217999302828) (lf 136353267253326))) (node (node (lf 110511187435657) (lf 102815948431499) (lf 132506252353741) (lf 3342691)) (node (lf 7674638247921714299016) (lf 132504104607889) (lf 1117015867253227672) (lf 10469998620)) (node (lf 102814874558611) (lf 68723570860085) (lf 6912794663) (lf 15435874358)) (node (lf 88521223381137) (lf 15638077641) (lf 134706483716275) (lf 128657491050586))) (node (node (lf 9887797121270329483274) (lf 11611234445) (lf 133605361361107) (lf 102264245534736)) (node (lf 7748434236364146507923) (lf 1089973376418857106) (lf 120410617757850) (lf 131951999451166)) (node (lf 2213753419977885646860) (lf 1581215) (lf 132506789404873) (lf 131953878499386)) (node (lf 1368227) (lf 120410416439435) (lf 1117027413064843444) (lf 16108003440))) (node (node (lf 43432789794823) (lf 97318524510351) (lf 1810645) (lf 10200989720)) (node (lf 118207768879251) (lf 3825655847) (lf 123709890863261) (lf 15436374118)) (node (lf 10671579287) (lf 614467) (lf 129758144512202) (lf 14362001475)) (node (lf 30239724216359) (lf 14027432077) (lf 136905574121656) (lf 16107143280)))) (node (node (node (lf 9597689991) (lf 15637815465) (lf 62127843434513) (lf 3162419)) (node (lf 79724190736521) (lf 91880723694654925561987088) (lf 16711868617) (lf 105563585773596)) (node (lf 6789122479188201341064) (lf 1531963) (lf 1053968771944571042) (lf 133052584837166)) (node (lf 53330676293661) (lf 118211393151111) (lf 62129655382064) (lf 14362124374))) (node (node (lf 9597722763) (lf 129204361715851) (lf 123709085524113) (lf 3162487)) (node (lf 1204243) (lf 1466419) (lf 1794139) (lf 10603642910)) (node (lf 120409073885339) (lf 68723839311917) (lf 127558852821190) (lf 16643981366)) (node (lf 123705863938193) (lf 15638012041) (lf 134156727894194) (lf 14630748250))) (node (node (lf 112710479093899) (lf 15906250925) (lf 133605092909203) (lf 119856431841296)) (node (lf 117108525670547) (lf 4094107701) (lf 68725987057755) (lf 11678277678)) (node (lf 103914386186389) (lf 105565599940766) (lf 136905372803273) (lf 12885450816)) (node (lf 10773348927599370633250) (lf 1053955576194228362) (lf 991287) (lf 1015909))) (node (node (lf 87420906365063) (lf 96218744414351) (lf 14832803989) (lf 113259898847256)) (node (lf 118208171532435) (lf 35737953558553) (lf 995415378645057692) (lf 16643981347)) (node (lf 1318945) (lf 1679561) (lf 129207784521898) (lf 15704342595)) (node (lf 127005338443943) (lf 8707854109071898132620) (lf 68726725247036) (lf 127005338443943))))) (node (node (node (node (lf 155655) (lf 1384489) (lf 43435675926542) (lf 3350935)) (node (lf 113811198713999) (lf 62125695688749) (lf 14430134471) (lf 126454038577176)) (node (lf 1253401) (lf 66524816023577) (lf 53332488618016) (lf 105564793733166)) (node (lf 18144022437905) (lf 125358554317000) (lf 132507057873101) (lf 119860592590926))) (node (node (lf 11208351879) (lf 58827026571307) (lf 114912858316945) (lf 3195205)) (node (lf 114910844559503) (lf 132503030849681) (lf 16711852185) (lf 123155772080156)) (node (lf 32437673615379) (lf 12550824107) (lf 893029) (lf 548918)) (node (lf 88521357631641) (lf 1035945575462789254) (lf 132506990739632) (lf 133055269191766))) (node (node (lf 11476787339) (lf 1417261) (lf 8855446076609906966672) (lf 3219847)) (node (lf 14161191059) (lf 102816485367955) (lf 50033282596890) (lf 117658348077086)) (node (lf 120409073868939) (lf 103916399599773) (lf 66528037642343) (lf 117660227125306)) (node (lf 123708011454609) (lf 120410416455883) (lf 68727597867123) (lf 133055940280416))) (node (node (lf 1171471) (lf 1433647) (lf 1089990970819895442) (lf 133050571571216)) (node (lf 954862087519248530) (lf 16443154611) (lf 68725987057693) (lf 12886237248)) (node (lf 8117288054694580748428) (lf 35737886392352) (lf 1925227) (lf 126456722931776)) (node (lf 1482921) (lf 7315496973) (lf 843831) (lf 136354877866086)))) (node (node (node (lf 1204359) (lf 7046897705) (lf 114363102478478) (lf 3227941)) (node (lf 113811198697607) (lf 35737416622097) (lf 118211594469526) (lf 136349643374616)) (node (lf 101715094462601) (lf 136901614280857) (lf 15101305041) (lf 119858445107246)) (node (lf 53328528793617) (lf 47834057990151) (lf 1080994218402152652) (lf 128656685744206))) (node (node (lf 13356032135) (lf 90068884478223274941366282) (lf 132506252353743) (lf 3162451)) (node (lf 114910844690577) (lf 106114751733905) (lf 16711753881) (lf 131951865233436)) (node (lf 87421711769739) (lf 1548349) (lf 1941733) (lf 15033172022)) (node (lf 123705863954585) (lf 15638012103) (lf 1085497268139327664) (lf 14630559834))) (node (node (lf 13624500363) (lf 7315234829) (lf 102158438002440724053245970) (lf 10939924496)) (node (lf 12013756563) (lf 837768498751226002) (lf 990912328639266970) (lf 15369224222)) (node (lf 8043618171440365453450) (lf 851282596235411612) (lf 66528037642281) (lf 15369453626)) (node (lf 352291) (lf 120410282221707) (lf 134706483601589) (lf 15436914790))) (node (node (lf 25840603750411) (lf 25841342136334) (lf 14832804051) (lf 86871619387416)) (node (lf 47832447000599) (lf 16443220149) (lf 121510733455517) (lf 14631067738)) (node (lf 8117414157133615890572) (lf 12953460897) (lf 59380809154602) (lf 136352327729216)) (node (lf 1876149) (lf 13758980237) (lf 8121131065) (lf 15704490090)))) (node (node (node (lf 1335443) (lf 15637749927) (lf 53331750412361) (lf 3211559)) (node (lf 44533509398537) (lf 35737416572945) (lf 15101255881) (lf 95667980976156)) (node (lf 10268876937) (lf 136901614182553) (lf 63229100089443) (lf 126455514972206)) (node (lf 53328528777241) (lf 127008023060679) (lf 1974385) (lf 13825441870))) (node (node (lf 900812294652502150) (lf 129205167038635) (lf 123709085556881) (lf 3342697)) (node (lf 7674638256168252850316) (lf 7084346957107568115856) (lf 1117010369560772760) (lf 10603487262)) (node (lf 120407060603027) (lf 68723570860077) (lf 128108608643271) (lf 15704342582)) (node (lf 106113677893785) (lf 14027399305) (lf 134706483585203) (lf 131956025983066))) (node (node (lf 86321394720907) (lf 15906218155) (lf 133604958691475) (lf 105562780467216)) (node (lf 1220629) (lf 1482805) (lf 1810525) (lf 133051511095326)) (node (lf 3394471143134332141588) (lf 1532079) (lf 132506789404841) (lf 133053390143546)) (node (lf 1400995) (lf 129206509461643) (lf 991347) (lf 16242221170))) (node (node (lf 43433863667727) (lf 11879702695) (lf 2007253) (lf 102264782405656)) (node (lf 87421443301511) (lf 3691405351) (lf 1008927827197329612) (lf 15704809578)) (node (lf 10671579279) (lf 680003) (lf 129758144512170) (lf 14630469699)) (node (lf 30239724199943) (lf 15906611405) (lf 68727262249052) (lf 136355683172466)))) (node (node (node (lf 10134560903) (lf 15637881001) (lf 62128917192777) (lf 3211577)) (node (lf 97316511015053) (lf 132503030849709) (lf 14430052505) (lf 10469531676)) (node (lf 1269787) (lf 32989308665898) (lf 1089997568963535010) (lf 136351119769646)) (node (lf 35736342700049) (lf 127007486173319) (lf 62129386946608) (lf 15369683030))) (node (node (lf 10403029131) (lf 129205167022219) (lf 132505178546321) (lf 3211639)) (node (lf 3422724115) (lf 32439284441139) (lf 51133398278219) (lf 102265185058846)) (node (lf 120407194820755) (lf 68723839311901) (lf 127558852821158) (lf 1015862)) (node (lf 123708011454621) (lf 1663051) (lf 134156727763122) (lf 15369764960))) (node (node (lf 95118293082253) (lf 12684992653) (lf 133605361344659) (lf 123154966773776)) (node (lf 99516339658901) (lf 7852204085) (lf 53332555816989) (lf 442403)) (node (lf 103914386137229) (lf 1581121) (lf 136905372803241) (lf 113262583201856)) (node (lf 1384611) (lf 1053962173263995018) (lf 942183) (lf 1876092))) (node (node (lf 96216999387271) (lf 792729753094504590) (lf 16443416725) (lf 117657945423896)) (node (lf 118208171532423) (lf 66524816023607) (lf 1008927826794610844) (lf 16644333688)) (node (lf 18144022470681) (lf 1745097) (lf 1941613) (lf 16107044931)) (node (lf 127004935774343) (lf 1695823) (lf 3162371) (lf 127004935774343))))) (node (node (node (node (lf 155659) (lf 3288670247) (lf 114912858300615) (lf 3293453)) (node (lf 113810124955787) (lf 35737416622121) (lf 14430134423) (lf 128653061865496)) (node (lf 252219172996694024) (lf 94300641405253634983526424) (lf 6510313504) (lf 11677491246)) (node (lf 35736342749209) (lf 1630279) (lf 132507057873069) (lf 123159127523406))) (node (node (lf 13355835527) (lf 58827831877675) (lf 123709085573321) (lf 3293509)) (node (lf 97316510998665) (lf 106114751766673) (lf 16711950537) (lf 15369207836)) (node (lf 32437673615371) (lf 12550824091) (lf 958565) (lf 13825065014)) (node (lf 88521357631633) (lf 7047094345) (lf 1085497268139327664) (lf 136353804124246))) (node (node (lf 13624270987) (lf 3288703019) (lf 8855446076609906933904) (lf 83572547584016)) (node (lf 10403111059) (lf 133603213615283) (lf 121510733439131) (lf 119857371365406)) (node (lf 6862900449933387776138) (lf 106115557138589) (lf 62129454243913) (lf 119859250413626)) (node (lf 7084274890716363292816) (lf 129206509478091) (lf 112434528969722038816768052) (lf 136354475212896))) (node (node (lf 25840603766799) (lf 26391433527334) (lf 1744981) (lf 136349106503696)) (node (lf 1237015) (lf 12685090997) (lf 123709890978005) (lf 13825761358)) (node (lf 8117414157133615939732) (lf 12953559225) (lf 59930564976683) (lf 128655746220096)) (node (lf 1876137) (lf 14027432139) (lf 712759) (lf 15436054630)))) (node (node (node (lf 1335431) (lf 11879653543) (lf 114363102445710) (lf 3260709)) (node (lf 113811198828687) (lf 62126769446959) (lf 15101255893) (lf 10201563160)) (node (lf 10268893321) (lf 106115288604825) (lf 15101304993) (lf 123156980039726)) (node (lf 53330676293663) (lf 118211393167559) (lf 1080994218402152620) (lf 131955220676686))) (node (node (lf 84122371432583) (lf 90068884532266470469812234) (lf 123709085573265) (lf 3318163)) (node (lf 6493974569610265067656) (lf 132504104607913) (lf 1117015867253227720) (lf 133051376877596)) (node (lf 102815008792731) (lf 35738222026781) (lf 2007269) (lf 827446)) (node (lf 123705863954577) (lf 13490512009) (lf 1990771) (lf 15369715802))) (node (node (lf 7453250302387237781643) (lf 11879686315) (lf 120410953392339) (lf 95667175669776)) (node (lf 14161240211) (lf 1089973376486105250) (lf 120960977617050) (lf 126454441230366)) (node (lf 8043618172539877081226) (lf 1581243) (lf 108807751456828358694338600) (lf 126456320278586)) (node (lf 417827) (lf 129206375243915) (lf 1117027414004498644) (lf 15705350250))) (node (node (lf 43432789794827) (lf 97318524510375) (lf 16443416787) (lf 10939990040)) (node (lf 47832447049751) (lf 9002857885867424759956) (lf 121510733389981) (lf 15033720928)) (node (lf 1302559) (lf 869298094524989600) (lf 58830449360938) (lf 12885917760)) (node (lf 1026919682631073954) (lf 14832771277) (lf 16712114409) (lf 133057014022256)))) (node (node (node (lf 89070240874630) (lf 12416589993) (lf 62128917192783) (lf 3244331)) (node (lf 2951695242168969052172) (lf 62126769446953) (lf 16711950551) (lf 10469425180)) (node (lf 12416393365) (lf 864792845361676440) (lf 106994141352965631956762658) (lf 128654538260526)) (node (lf 35736342732817) (lf 127007083520135) (lf 62129655578704) (lf 119861129461846))) (node (node (lf 1138699) (lf 129204227498123) (lf 132505178579089) (lf 3285391)) (node (lf 7674638256168252850312) (lf 8855301943827497320616) (lf 1117015867253129368) (lf 10940039198)) (node (lf 102814874558603) (lf 68723570860061) (lf 128108608413863) (lf 16107044918)) (node (lf 123705863938201) (lf 1908937) (lf 133605898215603) (lf 133055537627226))) (node (node (lf 95117487743115) (lf 12685025453) (lf 133605361377491) (lf 113259361976336)) (node (lf 86321931657363) (lf 3825639475) (lf 53332555817045) (lf 136350046027806)) (node (lf 3394471143134332141580) (lf 1532063) (lf 136904835915977) (lf 136351925076026)) (node (lf 1466531) (lf 129207314768011) (lf 991335) (lf 16643981413))) (node (node (lf 87420906365067) (lf 11879702671) (lf 1745045) (lf 105563317338136)) (node (lf 118208171548823) (lf 252231819058266134) (lf 1008927827197329564) (lf 16107044899)) (node (lf 10671546511) (lf 811075) (lf 1062978719843958954) (lf 15033172035)) (node (lf 56628540203047) (lf 14832738445) (lf 68727262249020) (lf 16241361010)))) (node (node (node (lf 11208302727) (lf 15637749897) (lf 62128917192721) (lf 3277117)) (node (lf 114908697059469) (lf 132503030849705) (lf 16711868569) (lf 113260167282716)) (node (lf 32437673631771) (lf 32989308665882) (lf 1089999767986790562) (lf 11677958190)) (node (lf 53328528744465) (lf 127008023044231) (lf 132507057660081) (lf 126458199326806))) (node (node (lf 11476770955) (lf 6862972516324592599178) (lf 132506252353681) (lf 3252619)) (node (lf 5570453523) (lf 32439284424723) (lf 50583642456138) (lf 105563719991326)) (node (lf 120407194820747) (lf 95509714816837451367415836) (lf 127558852591782) (lf 105565599039546)) (node (lf 106113677861009) (lf 58829979639883) (lf 1099011914909499570) (lf 126458870415456))) (node (node (lf 112710479126669) (lf 15906349229) (lf 1089990970954121427) (lf 126453501706256)) (node (lf 117108525703317) (lf 12416622771) (lf 68725718605853) (lf 1335350)) (node (lf 121508719730837) (lf 35738154893360) (lf 9150666052579048063176) (lf 117660629778496)) (node (lf 1417379) (lf 1053962173398212746) (lf 942167) (lf 128658296356966))) (node (node (lf 113809185431687) (lf 1450033) (lf 1761367) (lf 119856968712216)) (node (lf 711652314142883974) (lf 66524279136281) (lf 1843297) (lf 1335420)) (node (lf 18144022470673) (lf 1876169) (lf 68727060930667) (lf 16643981379)) (node (lf 127005338427527) (lf 43985767317574) (lf 3187075) (lf 127005338427527))))) (node (node (node (node (lf 9518817198302440800262) (lf 3825541159) (lf 114363102478534) (lf 3178789)) (node (lf 113811198697611) (lf 26941189333009) (lf 14430036119) (lf 131951596797976)) (node (lf 84122774184073) (lf 106115288703129) (lf 53332488618016) (lf 113261375242286)) (node (lf 53328528793625) (lf 47834058006599) (lf 130307900154029) (lf 15369617486))) (node (node (lf 11208417415) (lf 58827831894059) (lf 132505178595529) (lf 3342661)) (node (lf 114910844559501) (lf 132504104607917) (lf 15101141145) (lf 126454307012636)) (node (lf 50031738740763) (lf 102816351084699) (lf 1876195) (lf 14362001462)) (node (lf 123705863954589) (lf 14027399367) (lf 132506990543024) (lf 14362312790))) (node (node (lf 11476885643) (lf 4094009387) (lf 1728595) (lf 85771570872336)) (node (lf 12013723795) (lf 133602810945683) (lf 120410684874907) (lf 123155906297886)) (node (lf 8043618172539944263826) (lf 106115557073053) (lf 62129454243881) (lf 123157785346106)) (node (lf 8265006124671624741008) (lf 113813212455051) (lf 136905641320661) (lf 15033401440))) (node (node (lf 43432789811215) (lf 26391433527310) (lf 7852433429) (lf 9664692240)) (node (lf 30238650343447) (lf 16443187381) (lf 123709890977997) (lf 14362001443)) (node (lf 8117414157133615939724) (lf 12953559217) (lf 59380809351242) (lf 131954281152576)) (node (lf 1482925) (lf 14832738507) (lf 13798705061769037660214) (lf 131957099724906)))) (node (node (node (lf 1204363) (lf 12416524455) (lf 113813011087502) (lf 3309861)) (node (lf 6420178585566483398790) (lf 62125695688721) (lf 16711868629) (lf 86871887822876)) (node (lf 12416393367) (lf 136902151184553) (lf 123709823778976) (lf 11677769774)) (node (lf 18143888220177) (lf 127007486189767) (lf 1067481769849749676) (lf 133054732320846))) (node (node (lf 92919001391241) (lf 129204361732267) (lf 132505178595473) (lf 3309923)) (node (lf 7674566190327676371080) (lf 132503030800529) (lf 1008923978503880856) (lf 136349911810076)) (node (lf 120407194837147) (lf 68723839311931) (lf 1892455) (lf 1876022)) (node (lf 123708011454623) (lf 1712329) (lf 134706483716307) (lf 126458467762266))) (node (node (lf 1155085) (lf 12684992683) (lf 133605092925651) (lf 9664118800)) (node (lf 14161436819) (lf 8929061900174174208146) (lf 120960977551514) (lf 128653464518686)) (node (lf 1286173) (lf 1581231) (lf 136905372803303) (lf 128655343566906)) (node (lf 811043) (lf 129207314800843) (lf 1103514964915290292) (lf 16107044965))) (node (node (lf 25840603750407) (lf 11879702699) (lf 14295916693) (lf 95667712540696)) (node (lf 87421443301523) (lf 3825655859) (lf 123709890928797) (lf 1876131)) (node (lf 10805829775) (lf 581699) (lf 130307900137643) (lf 13825065027)) (node (lf 1368103) (lf 15906513101) (lf 16712114361) (lf 136355548954736)))) (node (node (node (lf 2617319431) (lf 11879653513) (lf 53331750412305) (lf 3326257)) (node (lf 2951695242168969052168) (lf 62126769446929) (lf 15101255833) (lf 102265050841116)) (node (lf 12416393353) (lf 1116998273120764072) (lf 133606435250403) (lf 131953073193006)) (node (lf 53328528777233) (lf 127008023109831) (lf 62129655578672) (lf 123159664394326))) (node (node (lf 5033517067) (lf 129205167055019) (lf 132506252353737) (lf 3277173)) (node (lf 7674638256168252833928) (lf 8855234388183685070992) (lf 1117015867118911640) (lf 95668115193886)) (node (lf 120407060603019) (lf 68723839311925) (lf 127008828350631) (lf 16241279030)) (node (lf 106113677893777) (lf 1646729) (lf 134156727894226) (lf 136354072559706))) (node (node (lf 112709673787531) (lf 11879686285) (lf 120410953375891) (lf 117657408552976)) (node (lf 99516339626131) (lf 4094074931) (lf 53332555817037) (lf 10604216350)) (node (lf 86322065875085) (lf 1433759) (lf 136904835915945) (lf 12483264570)) (node (lf 1859747) (lf 981897982156300426) (lf 991319) (lf 16644874360))) (node (node (lf 113809185431691) (lf 11745452199) (lf 16443482325) (lf 10201096216)) (node (lf 118207768879239) (lf 1515577) (lf 1008927827197264028) (lf 16107462768)) (node (lf 720663361889681550) (lf 11953940565911115726914) (lf 129758144315562) (lf 15435874371)) (node (lf 88859811120682653817520134) (lf 15906480269) (lf 68727262117948) (lf 16644014200)))) (node (node (node (lf 13355786375) (lf 8560118009301034123400) (lf 123709085573325) (lf 3350935)) (node (lf 97316511015049) (lf 106114751783057) (lf 16711950549) (lf 117658213859356)) (node (lf 50029859676187) (lf 32989308600346) (lf 827491) (lf 12482723894)) (node (lf 53330676293657) (lf 963883583378350214) (lf 132506789224625) (lf 128657222615126))) (node (node (lf 13624254603) (lf 8633859947400709554314) (lf 8855446076609906966728) (lf 3277175)) (node (lf 10403094675) (lf 63225878470707) (lf 50583642456090) (lf 10603749406)) (node (lf 120409073901723) (lf 106115557187741) (lf 127008761233574) (lf 12482797626)) (node (lf 123705863905425) (lf 99739700883462732043010058) (lf 133605831098546) (lf 128657893703776))) (node (node (lf 112711552966797) (lf 15906218125) (lf 981902380739747986) (lf 128652524994576)) (node (lf 117110136348821) (lf 12685058227) (lf 68725987057749) (lf 12482723875)) (node (lf 121508719730829) (lf 35738154893344) (lf 8855486620552901755048) (lf 119859653066816)) (node (lf 1482915) (lf 1679437) (lf 942135) (lf 131956831289446))) (node (node (lf 96217938927759) (lf 35737416622125) (lf 5839151175) (lf 123155503644696)) (node (lf 963853893275631750) (lf 35737953542169) (lf 53332555735073) (lf 11677384750)) (node (lf 35736342749213) (lf 1745101) (lf 68727060930637) (lf 1015875)) (node (lf 783718705347707014) (lf 43985767317518) (lf 3195139) (lf 783718705347707014))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fe614782970e05 0x1fe4326828d0ca5 0xff620a83fc8ff3 0x102a3fdc3af0705) (w 0x99a3fec40f074e 0xa2c1b147ff80ca 0x200e211840a9003 0x1d1a402c29706c5)) (q (w 0x145c29c4807824e 0x202e24d83829013 0x1322406c18d0a11 0x84c2b0480f879e) (w 0x1fee1f287fa9023 0x10a41c14813881a 0xf1c1c148158846 0x20662088508902f))) (q (q (w 0x142240dc28d06c5 0x207e20e881d833a 0x208638d85d70e11 0x208e2eb85e50e71) (w 0x208c3d285d90e4d 0x204e409840e904b 0x209e2ea85d90e61 0x209c39c85e30fc5)) (q (w 0x209e11382668fc7 0x20a60c681890cb5 0x20ae0ea82c90029 0x181c30cc6410c31) (w 0xd72416c1d90582 0xb9c2e8482f865e 0x20c6146826485cf 0xe0a419c01d0065)))) (q (q (q (w 0x20d61d383a10842 0xd7a41bc2dd0595 0x11a43fd4839865e 0x133c266850f1077) (w 0xd441a786b6907b 0x21063748014907f 0x52375c6eb0029 0x1b8c00a48438dfa)) (q (w 0x1bb637680148dc7 0x189a370c6e10029 0x211630883770c06 0x101a423c4250705) (w 0x139c4234849872e 0x202e248880a908f 0x51e0a4800f028d 0x520a4c41f0705))) (q (q (w 0xc72377c3830dde 0x1764392484b8572 0x314080484d8f22 0x21462f28720909f) (w 0x179436148538eba 0x1b7400a48558d72 0x1c9c17d87a48dbb 0x179439d47a58eba)) (q (w 0x1d8417d87c490af 0x1ba40f648598e56 0x18841bb46e98f36 0x1f6c37e81ec90b7) (w 0x125c25488248dfb 0x1ae42ec86d490bb 0x764301861090bf 0x18461e884ce8c07))))) (q (q (q (q (w 0x2186293852d0b71 0x15da431c3550e3d 0x17643b54237846e 0x17643e248658e42) (w 0x145c2b948678e56 0x112622484be90d3 0x21ae3d0854f0f39 0xba423c815d01c5)) (q (w 0x101c022808e81c7 0xf44264486d881a 0xcbc19686b090df 0x21ce36c801490e3) (w 0x58a372c6e50029 0x14b42db487589da 0x161c2ba48778a4e 0x168243cc3c5045e))) (q (q (w 0x20d61c188350b12 0x21ee10682130b51 0x21f6294852d0be1 0x21fe1d783b50b51) (w 0x1a8c3e384dd0f51 0x93c12e85769103 0x14ac1f785909107 0x221e1cd840c910b)) (q (w 0xc7a444c33b06bd 0xc72445c335044e 0x15f42b4488d857e 0x7840f38316911f) (w 0x3ec07c80149123 0x2256208840c9127 0x17e244bc52b0b1d 0x89c1354899866a)))) (q (q (q (w 0x181c32085fa9137 0x46244ec1d9000e 0x17ec003489f813e 0xe9c1d145fb8bfa) (w 0x22862be85f88bfb 0x17d2451c0290819 0xafc18d48a58b82 0x229e09d86ec857f)) (q (w 0x17f620785fd0815 0xd8a454c27d06c1 0xbec34548ab84fa 0x89c38d48ad85f2) (w 0x109c1c148af8eaa 0x22ce0fa826a9163 0x146e0eb85270a35 0x22d602380490af1))) (q (q (w 0x103a45bc57b0be9 0x1142bc48b9879e 0xbec1b148bb8086 0x22fe196835e917b) (w 0x99a460c06304cd 0x7d413448c3851e 0x231e0a084cc918b 0x18ae31086410c55)) (q (w 0x1884314c6410c51 0x211a1dfc377077e 0x234439462189ca 0xa2c33048478112) (w 0x98c14688c98e2e 0x23263fc88c89197 0xe0a466c7f90b31 0xbf43b548cf8752)))))) (q (q (q (q (q (w 0x2346234838285fb 0x1662469c45509a1 0xe5c20748d58afa 0x2366020840a91af) (w 0x1a6246dc4e70705 0xac24548dd866a 0x11c41c148df804e 0x238e1f683af11c3)) (q (w 0x101a472c08d0815 0x124c1c148e7871a 0x23ae1d483a091d3 0x23a2476c3c30705) (w 0xe6424548e9891a 0xe0c23884cc91df 0x23ce252838291e3 0xe0a47ac3e70999))) (q (q (w 0x139c47448f788d6 0x139627288da91f3 0x52246dc06904cd 0x10ac2034149884a) (w 0x19b63368014884b 0xaf615d82bd1139 0x5244ec2eb0ba1 0x10dc1c141db83b6)) (q (w 0x211642281d8886f 0x19ba47dc3af0a1d 0x17e247ec6ff05f2 0x149c28c48ff89ba) (w 0x24061d4839e8a33 0x13d627a837f09ed 0x16da27bc41d0a11 0x1144266890388ee)))) (q (q (q (w 0x241e1e78406920b 0x122a484c4e90999 0x194327490b8752 0x1412487c6ff121b) (w 0x23d4268491189a6 0x146e29b851a91eb 0x143a29bc32f0639 0x14f2489c1c30866)) (q (w 0x16da48ac3b1074e 0x47418f49178a2e 0x132402483d89233 0xfcc2c743d9899a) (w 0x246e20a83fe8b1f 0xca48ec57d0acd 0x16a21d6c01f075a 0x49c260491f8a9e))) (q (q (w 0x129c25083829243 0x23ce24f88f29247 0x130221bc431086d 0x163a492c3bd023e) (w 0x163e2d485a104b2 0xe0a493c3bd0ad9 0x24a643f85a30b12 0xca495c4170a11)) (q (w 0x6605b80b30032 0x2362496c3970915 0x20420648d98092 0x151420d8594925f) (w 0x24c620a85948a8b 0x19c499c41707fd 0x24de2a9853a926b 0x19ba49cc4d90a09))))) (q (q (q (q (w 0x5a4349493b830e 0x17cc2fa84dd0656 0x24fe2718504927b 0x462313c62706ed) (w 0x7ec49b4941805a 0x14ea49bc1ed0b22 0x20fc38149438056 0x1bfc2f18712928b)) (q (w 0x25262088506928f 0x252e381832f0e01 0x1c6a4a6c18b0a11 0x1c4c247894f8baa) (w 0x254e11d882a92a3 0x254438485e10e25 0xb2c007823c92a3 0x255e1aa86b692ab))) (q (q (w 0x1c4a4acc4730b6d 0x48418e495b8baa 0x10442ca495d866a 0x25862f186fe92bf) (w 0x1c224b1c19f0a09 0x49c29b49658bc2 0x102c012840692cf 0x25ae208850092d3)) (q (w 0x23bc1cc8021081d 0x20fc1aa894a92db 0x10ac4b4494b8d6e 0x25c6193823c92df) (w 0x25464a8851712b1 0x256620389690745 0x16524b9c4150b31 0x12544b249758a82)))) (q (q (q (w 0x253e389894f0e26 0x25524b8c04712e1 0x14e429d802b12a6 0xb8c0f685d10aae) (w 0x145c2db85bf0af2 0xe0c1f48587128e 0x255638886d912a2 0x23424bbc127097d)) (q (w 0x62c35b49798b06 0x10642ca497b8c9a 0x25fe1dd84bc92fb 0x1c1c4c0c4150a01) (w 0xfbc38e884909b2 0x11541c1870b07d2 0x251c4aa8711089e 0x1c242f286fe9307))) (q (q (w 0x260e38b8983130b 0x1c344c3c4951309 0x25c426749839306 0xfa41f985870af2) (w 0x161e28b84510706 0x14e24b8c46908bd 0xf4c1cf497592ea 0x14e429d802b002a)) (q (w 0x78412985610af2 0x14ec015839e9313 0x14fa4c6c5391317 0x204429f498f8736) (w 0x170449e48118a72 0x33c061871d0b72 0x117c1f983f7019a 0x25542bd87110706))))))) (q (q (q (q (q (q (w 0x24f625c89470a2e 0x24f44c8c48312a9 0x251c38885171022 0x26242c8493d9306) (w 0x1b6449e837f08a6 0x145c408899112aa 0x24f64c189470e22 0x78c00a85611285)) (q (w 0x15e426785d1008e 0x161c1f483f30b72 0x1c2c228845b0706 0x1b644c18811127a) (w 0x251c28b89550e22 0x161e4aa871112f2 0x1ada49ec4d90a0d 0x224c078893b9276))) (q (q (w 0x251236cc6d9002a 0xc82449c18b0342 0x25563808943824e 0x19324bcc4d30a01) (w 0xf144ac49839126 0x143c0dc864c9313 0xdda4c8c4110832 0xf2426446258c4a)) (q (w 0x16fc17185d09327 0x61c28249958b6e 0x61c0cf8944932f 0x266603383fe928b) (w 0xdda4cdc0670801 0xac4326462b8c56 0x26760c6818b0e06 0x1c024cfc14309a1)))) (q (q (q (w 0x484260495792ae 0x88419189549343 0x252c18d49558572 0x88419189550e02) (w 0x4844ab494b8572 0x12c1eb4955823e 0x143a4abc5730ae2 0x17b44c649a388e2)) (q (w 0x252c38e49a5892a 0x25441c183c90e16 0x145c2df85710e22 0x252e2c3894710d2) (w 0xd8a4a8c54f0b41 0x84441949a785f2 0x14660eb85189067 0x7fa167c1d5059d))) (q (q (w 0x14b42e641ff83a2 0x173e29685ce8b9b 0x8f228ec1d70a39 0x74c120423d83a6) (w 0x8fe0e9823e8483 0xb42100c1d10401 0x75416642d183aa 0xb2e0ea82ca859b)) (q (w 0x1742173c52d05cd 0x14a42ae45d18a5a 0x157e294855e8abb 0x16422b0c5290ac1) (w 0x14ac2c545918a56 0x1636295858c8b17 0x232241bc1d5106d 0x21442348c986b6))))) (q (q (q (q (w 0x227623b889c908f 0xf02115c1cb0455 0x72c11643c186e2 0x1536290854c845b) (w 0xb022e2c5250b89 0xdcc22542c1839a 0x7de0e481f68897 0x20b20e7c1cf0a29)) (q (w 0x7a441a4515839a 0x20d60068936905b 0x1a2ffc5ff000d 0x181c0ec40078c02) (w 0x181e30481d88c03 0x762304c60b03b1 0x183c0ec460b8c1a 0xdde311837683b3))) (q (q (w 0x179a306c63f0bcd 0x18e42f3460f8c76 0x190c2ff45e78c82 0x181e32186068bff) (w 0x18221bbc64306ed 0x18d400346098c7a 0x182e31a860a800f 0x1892302c62d0c09)) (q (w 0x187c30b46238c5a 0x7460e880148c2f 0x520efc1df0029 0x74c00a41d783ae) (w 0x7560ea801483a7 0x520eec1dd0029 0x1bc400a461f8d6a 0x18b637b80148c4b)))) (q (q (q (w 0x5231ac6910029 0x1bcc00a46398df6 0x5632580148c77 0x7b2006c00d03d9) (w 0x4c0f640118022 0x147c1ba81ce8027 0x7b6293851c839f 0x24aa28ec52d1139)) (q (w 0x14ac41a452d8316 0x8f40f382ca8c7b 0x1bfa31fc0cf0646 0x2694320c71b0bb2) (w 0xf14025863f0b72 0x1c444a5886911a2 0x253c2c385170ae2 0x7541ce845e8c7f))) (q (q (w 0x340ea4643819e 0xf9c205464b8022 0x1ad618188888d23 0x169a378c3bd0979) (w 0x33c2dc46f387e6 0xcbc1b046f788be 0x20d61de84c28df7 0x240a44ec3c312b1)) (q (w 0x11b42df48d188d6 0xef448e446d8b72 0x24de02283da9207 0x1c4424688f31041) (w 0x225a4d2c7110706 0x26a62d085a904b2 0x1c5a4d5c30306bd 0x24724d6c715123a)))))) (q (q (q (q (q (w 0xce430149af8a22 0x23fe19a88fe9363 0x26aa4d9c39b10e5 0x137449249ab865e) (w 0x13024dbc693136b 0x32422f495592aa 0x26ee20c89989373 0x13c421981b90a1d)) (q (w 0xd544db86b6937b 0x1c060a788ff0e02 0xffc033883f1199 0x13c44c889bd0c9a) (w 0x26941de87010d26 0x18fc38a87170afa 0x107c42489848e03 0x255626e8954919b))) (q (q (w 0x23f638188fd06c5 0x26f40dd81b50ff2 0x143c0bc89550d26 0x107c46683bb07ce) (w 0x26944a787010e0e 0x22ac2d347018e2e 0x5e41b588fc919b 0x16a42c7827d0a1e)) (q (w 0x1c44410854f0952 0x2694218894f0c7e 0x253e1b585a691fb 0x1c0447e84950c81) (w 0x4c00688728e03 0x111c2dd48fd8022 0x52e005814a92ab 0x163a380c7010e39)))) (q (q (q (w 0x22a42d449918a9e 0x115441049b78a9e 0x1c2c27383e50992 0x1c5a4dfc9a50e02) (w 0xfa438389bb129e 0x115426483bb0786 0x70432686b70966 0x143c1bf8913035e)) (q (w 0x23344d644b389ce 0x1c4438e89950a22 0xeec1f4870302f2 0x115433784c90606) (w 0x12cc3818821092e 0x139c1bf863f0a1e 0x1c6c4d287010e16 0x1bfa259c987137e))) (q (q (w 0x15ec2d3463f8bbe 0x253e19d85f68e03 0x15e44d2c2530b21 0x133a4e0c571137f) (w 0xbdc1b149c3879e 0x23644b48872938b 0x15f42fa44c7898e 0x16042bf8844938f)) (q (w 0x21162ee87088b03 0x12fa4e0c3cf1381 0x3824e4c11f09ba 0x272e0b58167017e) (w 0x23f24e6c0250915 0x66428248fd8e22 0x112e315844a939f 0x1c5a315c97f0ae1))))) (q (q (q (q (w 0x111c315497f9302 0x14e2315c94b0a2e 0x274e1c989d18aa2 0x16824eac3930a71) (w 0x16a24ebc3ab074e 0x145c4ca49d98562 0x277628b857093b7 0x1c441c184511295)) (q (w 0x1adc09784cc93bf 0x160c1e4857093c3 0x27961f580ae93c7 0x1b6407d80f71275) (w 0x24ee158836c8db3 0xd7a319c6030c65 0x93c11e49e7831a 0x27ae09b88d293d3))) (q (q (w 0x10544f6c1870a11 0x94c1bc859093df 0x145c4ee85790b0e 0x27ce17182ca93e3) (w 0x27d629f83ab0a75 0x17424fbc4150a11 0xf9c4ab49f985d6 0x11824fdc51713ba)) (q (w 0x143a230c4cf019a 0x46c42549fd886e 0x20224ffc4cd0b76 0x3c22f4a018752) (w 0x12344fe4a0387ae 0xde42a889a8940b 0x28261de83fe940f 0xf24505c4a30705)))) (q (q (q (w 0xe0a506c4ab099e 0x2692275c4ed09d6 0x26962b8857907e6 0x8aa4dbc949136d) (w 0x1c62115c6090c2a 0x27dc38b4a0f8c7e 0x251424e866e9423 0x285620a85069427)) (q (w 0x14ec29c802b03fd 0x28662c18570942f 0xe0a50dc5590705 0x14e250ec499091e) (w 0x15544ea4a1f8aaa 0x288626f850093ab 0x288e29c83a91319 0x1682505c4ab1415))) (q (q (w 0x10544bc4a258b06 0x118623084c8944f 0xaca514c1330999 0x153c4bf4a2b849a) (w 0x27644b1870292ff 0x1c5c326849d0cde 0x14042088415082e 0x289621b8a248e07)) (q (w 0x13644a385870c55 0x2774389462b876a 0x11541e487090bc2 0x11a41c1862b0e16) (w 0x1c441da894b0b0e 0x288c241894a8b0f 0x251c40485170752 0x161e1fd8a0f0b0e)))))))) (q (q (q (q (q (q (q (w 0x1c72315c45b0b7d 0x1c4a2c3c70d0b0e 0x15f42ca494792fe 0x25844a3494b882a) (w 0x19024a3c64109b2 0x16aa381c4d90e06 0x1c0a4b0c5890552 0xcbc4db4703928e)) (q (w 0x25fe1d78a06928f 0x1c3438e87031309 0x1c5c2a785188e07 0x15042f6894b0b6e) (w 0xc941654a2d8e2a 0x17c42dd82dd0196 0xfcc1f484c8945f 0xabc4b088fc9463))) (q (q (w 0x104420b85ab0c9a 0x28bc2e4850111fb 0x23d451689810e2e 0x1c443208a1d1462) (w 0x261438e8a0f08aa 0x1c342c387030e16 0x14642a78a1092c3 0x19bc0c385ed0b6e)) (q (w 0x172447e4a11893a 0x142420a8717145e 0x4bc35b81871422 0x12742668a310cde) (w 0x26143888455143a 0x283c38e84e30d26 0x1c2c2c3870d0c82 0x161e4b084d30e06)))) (q (q (q (w 0x16ea381c3ed0705 0x2b247ec5c9058a 0x1bdc2db496180b6 0x275628b89d48def) (w 0x161e32089870b0d 0x14e2320c5830705 0xdc1df4987872e 0x101c1d48958877f)) (q (w 0x2846234880e941f 0x8f2516c3c50705 0x1dc4394a2f84a6 0x13ac2674a3380fa) (w 0x28de021840a946b 0x284251cc3d30af2 0xe3c2034a1188e2 0x28661e28a189477))) (q (q (w 0x203c26780cd098d 0x8c0ff44c7879e 0x84c1cb840d147b 0x29062e185f6947f) (w 0x12f436c84470915 0x101c20683bb008a 0x101c1e1880a897b 0x1b664a2866f0e22)) (q (w 0x251614882950c05 0x1c342828a131309 0xf9c4704a438e36 0x140420884bc948b) (w 0x161c38383970a0a 0x25ac36c44bd8e1a 0xe5c25e870b0a0a 0x12f62c387070e1a))))) (q (q (q (q (w 0x208236cc3cf13e1 0x256c52185e9097a 0xf4c20544bd9486 0x25ae519887312b7) (w 0x113c4f8c5c70b6d 0x10341c8896a9487 0x277a4b5ca330852 0x28cc4b5840b0846)) (q (w 0x504268496b879e 0xf1440149df88b6 0x291e1f485a09007 0x2926210854f1092) (w 0x22c2525c3c5080d 0x15644d448b18842 0x239a526c383084e 0xde44c44a4f884e))) (q (q (w 0x212449b840c9313 0xdfc2564937872e 0xed42564a5186f2 0x295616f82ca94a7) (w 0x23da523ca471351 0x257c51f48f787ce 0xe5c4c3853f0a82 0x15a42a283be92bf)) (q (w 0x1c143878513135a 0x1c5438b857d0b0e 0x1c4c2a78986877f 0x144e2e985db0e36) (w 0x1c2c2698819098d 0x1c1c38684bd09b2 0x257c3894a3f8b0e 0x1c540f683bf0afa)))) (q (q (q (w 0x137c2c38707147e 0x1c3425e84d909c2 0x211438e87170e32 0x28441c143bf8e32) (w 0x131c422c421084e 0x136438584d30e22 0x161c383870d097a 0x1c1c2898708898f)) (q (w 0x131c0f685dd0b0e 0xefe38c83bf0e3a 0x84263c8950a11 0x4cc439839911de) (w 0x134c22a886f099a 0x161c38384e30d26 0x1c7426c870b077e 0xefe4c2870d097a))) (q (q (w 0x14f2289c45b1451 0x31449648958736 0xed4408495f819a 0xe3c50f49858a72) (w 0x28a610681fe943f 0x1c2251fc3ef0705 0x174c2ee871b1426 0x1c6e38c870d077e)) (q (w 0x102c20683d11365 0x26b428889749367 0x114426483bb080a 0x26cc21184290706) (w 0x1c44449864d1466 0x1a4c28983bf09fe 0x1c542be84d309c6 0x12f426c870b0db2)))))) (q (q (q (q (q (w 0x161c383871b0e1a 0x25ea202c71d0e2e 0x260a36cca33108e 0x1b644d98405085e) (w 0x138c349871b0a26 0x134c38e84d90e16 0x1c1c38683bf097a 0xe644b244058b0e)) (q (w 0x102c20683d110e6 0x1a4c38d85130db2 0x1c7426c870b09c6 0x1c341df84bd09a6) (w 0x101438985870e0e 0x91430b8298908f 0x15142b585470c4e 0x1adc0c685950b32))) (q (q (w 0x132426683bb025e 0x1c541c1857d08a2 0x19344b584230852 0x13fc382870f0e22) (w 0x144c1df84e109be 0x1c1c27186930e36 0x1c7426c870b0b0e 0x211c25e84d30e1a)) (q (w 0x1c341df88930e2e 0x2782122c4050e26 0xe0c05a8451133a 0xf0c4398391003e) (w 0x10bc205840d07a2 0x19340bc8711048a 0x1c6c28986d91126 0x1a4c2c3870709a6)))) (q (q (q (w 0x1c7426c870b09c6 0x91638683bf097a 0x208214cc12902ed 0x1c6425984a50926) (w 0x140a122c2450c7e 0x11cc2f8439189a6 0x101624f8436877f 0x12f61c183f30b41)) (q (w 0xfcc27fc951141d 0x151620f88f28a07 0x17c42a3c4730b9d 0x16561f580608b0f) (w 0x16422e7c5171021 0x1f8a30bc5d103ce 0x1b7231fc825072e 0x13dc39a464d8252))) (q (q (w 0x1b662dd87368d27 0x15e2383c3030e71 0xcec39d470d8a2e 0x103c21183da8e1f) (w 0xe6423488128e23 0x152c2c0471391de 0x4ac32645818a92 0x17042e186d88c9b)) (q (w 0x1b6614b83608b87 0xd8238ac9f70e69 0xb6c2fb4717851a 0xe0a16dc33706be) (w 0x273a38dc4f109de 0x4436e471d89b6 0x1a52410c72f0026 0x14f2387c4f10e1e))))) (q (q (q (q (w 0x34410427384e6 0x11cc23485b69043 0x1ae2439c383108f 0xa2c37d489386ae) (w 0x253432749658342 0x25ae28b8846929b 0x146a4bac087081d 0x24fc39d451b8b5a)) (q (w 0x13224c1c18112f7 0x23ca4cec4cf019a 0x20324d6c49f144a 0x11a44dc49b38822) (w 0xf6e1f283da9373 0x12c6258837b0969 0x143a25ac72f1041 0x26f44914821885a))) (q (q (w 0x2cc10b83ac939f 0xd1425a49e1815e 0x2fc0b54a13868e 0xee400c40bf82ce) (w 0x80200cc0b7043a 0x1dc36e4a258426 0x145c4df4a3380fa 0xed41c149bf93ba)) (q (w 0x145c4b58a2314af 0x1b74415862a94b3 0xb142e485b88c57 0x29761de84c094b7) (w 0x297e06288d90db9 0x2986183830d0969 0x15da531c38f0705 0x127433f4a6587e6)))) (q (q (q (w 0x102a42cc2f910b2 0x89c2b4408f811e 0xe6403e840c94cf 0x29ae14b859a94d3) (w 0x1102536c2270ad9 0x3ec3764a6f87ca 0x29ce06381d494e3 0x1344267846b0e05)) (q (w 0x16fc4f985b68e07 0xf6e1ed840c93e7 0x122a41dc83b0819 0x11542df4a7591d6) (w 0x16dc17185be94ef 0xb2c2df4a7988aa 0x23c253dc45514f2 0xa5c37d48f191ea))) (q (q (w 0x3ec07c86ea94fb 0x14fc10981fe94ff 0x67c33e4a818a72 0x216642c872a9507) (w 0x229a542c46911dd 0x242c47848a7827a 0x15e45178570950f 0x19ec07c866c945f)) (q (w 0x2a2e1cb853e9513 0x1c0a546c7a506c5 0xe9e207840b074e 0x269a547c3971501) (w 0x261c3e54a91851a 0x24b2549c5270a52 0x20ee1cb88d71076 0x2a5623484831025))))))) (q (q (q (q (q (q (w 0xc6a54bc3970a79 0x944754a99844e 0x9429f48eb8916 0xe4c4784a9b8046) (w 0x3c07f48f18916 0x7d43de4a9d8012 0x2a862a7853a953f 0x14ec50b820f077d)) (q (w 0xaec198831a841f 0xefe278850e8577 0x2a8e25089230292 0xd82552ca450a1d) (w 0x16042cc4aa78516 0x190643f86408b03 0xeac1d14aa98b4e 0x2ab62ac85a09557))) (q (q (w 0x20dc0f58a570be1 0x16a42c84a578596 0x17c418a81e1042a 0x282c1c187fb076a) (w 0xd342b985790a56 0x33c52b832314b6 0x295e42385b90b6e 0x2abe2b983e90af1)) (q (w 0x1d443b385370fe1 0x29ae20c8a6a9563 0x2ace53585e50cad 0x2acc32a8a7d0f25) (w 0x1aec20c899a9567 0x193a55ac7410ca2 0x214c559872514d6 0x29ae0bc8ab1156a)))) (q (q (q (w 0x133c058850f0236 0xe7432183ad095e 0x7f41ab853f070a 0x74c11e89691536) (w 0xb2c0f381e30572 0xe7a558c0cf0646 0x8e451c8a810906 0x29ac08c4a398012)) (q (w 0xb8441b82b91562 0x25a41ce8029070a 0x2a6c137801f0162 0x14fc32184cf0236) (w 0x8f41ab81d303fa 0x33c19182cb03ce 0x157c51c823d069e 0xfbc1f483f70b06))) (q (q (w 0x79c0f1837907e6 0x33c55783230596 0x14fc2af4a398a82 0x120c13782770b4e) (w 0xf341f286f7047a 0x17c451c85710792 0xb2c41b81e303ce 0x295c1bc8aaf0646)) (q (w 0x211c2dc85b7019e 0x1a40398648879b 0x1b0403286549473 0x24e43af4a579472) (w 0x2a7e54f872a94d7 0x2da558c33b0e2d 0x62c3294ab380ba 0x15ca55ac7610d7a))))) (q (q (q (q (w 0x17943ca4ab78b0a 0x1cc35e4ab98e52 0x343704abb8eb6 0x2af6009874b0022) (w 0x1b2c00680110c3d 0xb9a55fc6cb0026 0x225a173c5b908da 0x168c2d4889787de)) (q (w 0x2b0e28b853e9583 0x1e32562c5170a75 0x1ac2563c417083a 0x16a2564c4d909b6) (w 0xfc40b54acb886e 0x29d2566c4f10a1e 0x138c3dc4a7588b2 0x2552564cac90d42))) (q (q (w 0xdec27c49558b82 0x2b244404acf86f2 0x2b262be86ce9103 0x10ce21984390705) (w 0x133a21cc253157d 0xde42224ad1826e 0xdfc22044438886 0x11162f286b88883)) (q (w 0x2b4e03b807d0c3d 0x2b561bd8437140d 0x51256bc54f0b45 0x10ec1c14ad98092) (w 0x2b7609c84cc95b7 0x280256fc4d90d89 0x1b2c4ca4a01876a 0x28ba570c51712d6)))) (q (q (q (w 0x2b8e0fc82cb001e 0x16fc2e48953157e 0x2152572c5170b6e 0x155c29d4ae7872e) (w 0x1a3c195816895d3 0x154c571853a95d7 0x26fc1298953157e 0x2b8e28b89dd0af2)) (q (w 0x2b82576c561142d 0x190c4ca4ae1819e 0x1b2c321c3d706fe 0x2bbe28b8ae70096) (w 0x11442db85cb0595 0xe5457783c90706 0x145c3658ae10c3e 0x24141c14ae18096))) (q (q (w 0x190c28b86cb0792 0x2b844158327072a 0x12c57385170d96 0xe7c005845e864f) (w 0xe7422c861e8c87 0xe0c1e4864295c3 0x255c22d861e95df 0x2b845778379072a)) (q (w 0x12c19385bf08da 0x2b9c28b86cb0ade 0x116c1ea861e864f 0xe544ca8a039406) (w 0x2b9c365837b0726 0xe5628b8327155e 0x32c06388f1073d 0x2adc2b04af18016)))))) (q (q (q (q (q (w 0xe7431e898d03c2 0x16dc2e58af10c3e 0x15cc57383d508a2 0x2abc1ca838308da) (w 0x2bc628b86cb064e 0x17cc2fa84dd15d5 0x16dc36b85c108f6 0xfc024839f089e)) (q (w 0x2bc436283d70012 0x15ec1ca838311a2 0x1b2c1938573155e 0x2b8a193cae70a2e) (w 0x11b422785b70b96 0x2bb21cac51706fe 0xb2c2dc447b83c6 0xe0c2c1847b0ba2))) (q (q (w 0x8e411d839f072a 0x2b9c3658009001e 0x145c193857913ba 0x2b841ca899488f7) (w 0xc9c28b86cb073a 0x145c3218994872b 0x1b2c23d839512d6 0x172c31e447b95ce)) (q (w 0x172e1bf84510b6e 0x864058897d0c91 0xfdc1f786d10ac2 0x7c2e5838313c6) (w 0x26341cf85411536 0x15ec57386c10d96 0xc9c2bc89dd04a6 0xe522e5c47b0a2e)))) (q (q (q (w 0x11ec2e588d3008e 0xc9e28b83270af2 0x100420c85a90da1 0xe5605886491472) (w 0x10e2193c3a9064d 0x263455789dd0aae 0x2b841d4838315de 0x171c57385170d96)) (q (w 0x2b9221cc3270b92 0x2afc2ab853b0056 0xc9c28b89dd04a6 0x7e44a9823c88f7) (w 0x2afc2ab853b0056 0x1b1a2e5c3270a2e 0xe141cf849507fa 0x2c165439f8d82))) (q (q (w 0x1b442e58233073e 0xeec1f283e912a2 0x1b2c1c18aaf08f6 0xc9c2e485c715ce) (w 0x10e41d485170b7e 0x10e606782ca873f 0xc9c28b839f0799 0x254c55788ce873f)) (q (w 0x1b2c2e385c90596 0xe7c00780090a2e 0xc9c28b83cd064e 0x834108839488f7) (w 0xf455f88850d6e 0xf636082530472 0x2abc1c183931405 0x2457386cb0af2))))) (q (q (q (q (w 0x11ec23685bf073e 0xe1401e43938a2e 0x12c4ee88bb15ce 0x8d455f85570a76) (w 0x16e42e4839f0726 0x190428b832708f6 0x2afc2ab853b041a 0xe4c025823513ba)) (q (w 0x11ec2dc846d0b92 0x145c3658327073e 0x160c2a88382807b 0x2411c8a80846b) (w 0x187a193c03d0a2e 0x16e411e80cf03fa 0x217c2e48a5b0b6e 0xf428b853f03ce))) (q (q (w 0x2c5404327864e 0x11b42f685d08727 0x2afc11984390b72 0x145c29f8213064e) (w 0xb2a1cac03d1012 0xe542df43938726 0x2afc11782330726 0x145c29f8213064e)) (q (w 0xb2a193c03d1012 0x165a1c9c1e706a6 0x2a6c0588649051e 0x16e41c986b71502) (w 0xdec1d883b90ba2 0x14fc10985410ac2 0x1b442bd803d1012 0x164412f825903ce)))) (q (q (q (w 0x145c1938573155e 0xe0c2e383cc8163 0x2abc01e88090aaa 0x2c43658517064e) (w 0x2c44b582348163 0x15cc01e88090d96 0x11b2058c517064e 0x2adc11a8abf058e)) (q (w 0x202429f82130d96 0x145c1938573007a 0x171c2e743938162 0x15541c1439586f6) (w 0x33c2db8395132a 0x2abc01e88090d96 0xe4c0588517064e 0xe0c2aa86168163))) (q (q (w 0xe4c05885b908da 0x20241938573155e 0xf63658517007a 0x102a058c0490299) (w 0x269a193c42d0106 0xec42b04393833e 0x16cc06782ce872b 0xef43f540cf85c6)) (q (w 0x139c1e584ca859f 0xd1c1a28abe873f 0x16062c0859a88f7 0x2afa2e5c3791245) (w 0x1b4a30bc30f0612 0x1ade366863d807a 0x2b042f884730c81 0x1b2e2ad8ac08c83))))))))) (q (q (q (q (q (q (q (q (w 0x99a442c2970b31 0x136431483c1006e 0xdc4510850110b6 0x166c2cc85210afe) (w 0x10541ff8401070e 0x19240d086c6806f 0x17440543879052 0x105446a80368783)) (q (w 0x59201bc0730e76 0xea40148a45109e 0xdc392840d0816 0x248c39583510d72) (w 0x1cd437f81190e4e 0x26c05380a50782 0x1cbc13e82b1053e 0x8442743c180ba))) (q (q (w 0x12b41db8119015e 0x297c44f840a8aff 0x238c4058a6907ce 0x2b3449146298e5e) (w 0x238c23886290afe 0xf040b0816b0e5e 0x227a2bfc35106da 0xf9c0a6840b018a)) (q (w 0x15fc46c8a0b09da 0x5840b5872f11c6 0xd341a8836d0782 0x15fc01b87248aff) (w 0xaac39a84b501b6 0xdac13e82b1054a 0xd3c37f836706d2 0x25201bc3510d72)))) (q (q (q (w 0x62c1c8816b009e 0xfac1fb84fe809f 0x5ac522850289ff 0x105c39a872509fe) (w 0x1274255804f083a 0x12a4395872f1416 0xab415384b4809f 0x13c06d869309ff)) (q (w 0xdc487864f0316 0xd9c1a7836b04fa 0x127439383510d72 0x102a027c4a90e56) (w 0x243c057872507d6 0x140e37f806300e6 0x1cac02789830d29 0x13e1a886b90952))) (q (q (w 0x1c9415583ad0819 0x18c039890f0a06 0x1ae41a786ff06d6 0x291453243ad86a2) (w 0x1ccc4c1872b0a1e 0x1cbc1338221044e 0xd3c37f836b04fa 0xd3438f83510d72)) (q (w 0x140e02783ad06f2 0x18a639a84150e49 0x4dc0eb858312d2 0xf24267899d0aee) (w 0x13643944693955e 0x1cec28485050d26 0x99c11082270e66 0xefc39581871222))))) (q (q (q (q (w 0x9f41d685030d2a 0x1ae41a786ff06d6 0x19c41a6871f06a2 0x21a439b43ad809e) (w 0x17742c8855f0a07 0xec12b80610562 0x17c40b2816b0432 0xdac1c1847308ea)) (q (w 0x2874393836706d2 0x89c39982210e5e 0xd3438f834f0dfe 0x1a4e2f0873084af) (w 0x95c1da83a90a7a 0x9f413481ef04ce 0x2874393834f0dfe 0x75212bc72f075a))) (q (q (w 0xbb42af80cb110e 0x11cc23a85f102ca 0xea44f0803f0706 0xaac206840b096a) (w 0x243c39282b1054a 0x1cbc12b806300e6 0x1bfc1b3836906d6 0x13c1a886b9069e)) (q (w 0x61c4bd4257875a 0x1ae439788f30e56 0x244412b869506a2 0xeb4479872b030e) (w 0x19c41a886b90e5e 0x8842bb404f809e 0x235413382578e66 0xf941f787350e76)))) (q (q (q (w 0x23cc4898a570862 0xd441a786ff0a8a 0xeb639788e30822 0x260c34a80371299) (w 0xd4435c837f095e 0x1cac39383af0822 0x167c2cd8734806f 0xe0c23985f10a82)) (q (w 0x1cbc2088369006e 0x9f402783ad075e 0x243c2118724806f 0x1caa1d6c6ff00e6) (w 0x127424a867113da 0x1ae40278411006e 0x10742cd403786a2 0x1cd413e804f8c9e))) (q (q (w 0x20a627f84b5054a 0x9f441482ab009d 0x1cda027c4ff0e6a 0x15ec39988690ba6) (w 0x99c2cc8221044e 0x1bfc487864f083a 0xa9415584b49053 0x20a42a18730909f)) (q (w 0x13fc39a827d009e 0x13a441e404f909e 0x1f8c2bd85029053 0x1a5419a85f91482) (w 0x134c39c84e90e76 0xeec38687e28a07 0x49c2e984c10e6e 0x1ce426985030e52)))))) (q (q (q (q (q (w 0x1fec23283768a07 0x15ec0fb85770c26 0x152c2a183e3002e 0x25404b85990a92) (w 0x140c28784110b36 0x9a411082270e66 0x1cbc027872b04ce 0xdac13e872d0e46)) (q (w 0x1cd437f834d0e3e 0x243c01b873909fe 0x193c1a783510d72 0xfbc2bb4017909e) (w 0x13e287892307ca 0x13c04ac4f11245 0x99c11082270e66 0x1cac33886950e5e))) (q (q (w 0x5c0c5818302fa 0xd3438f836b04fa 0xd4435c890f0dfe 0x5e427864f069e) (w 0x13e287848d0291 0x1cbc27388e91049 0xae422385c2812f 0xcd44ae84bf0bee)) (q (w 0x23a41df873b0d2a 0x1ce439788230e4e 0x25c394812709a6 0xdde42e8670812f) (w 0xdc1a680970e3d 0x25e1b583510d72 0xefe21b8433056d 0xcd41f1c11d0639)))) (q (q (q (w 0x1cec34a82b909cf 0x11dc23c84ef05da 0xd3c3978097077e 0xd3438f836706d2) (w 0x1ae400b81e703c6 0x1cc392409786a2 0xae42e082ec877f 0x54c18e85f701a6)) (q (w 0x244439540d3866a 0x289c3924503812e 0xac406d87350afe 0x60432786710d2a) (w 0x1cac281818b030e 0x5c1b38369012e 0x25e1b583510d72 0xd441a78969011d))) (q (q (w 0x37c47680b0811f 0x23c2ca816b017e 0x193c296872511b2 0xd4435c834d0e5e) (w 0x23e287872b03ce 0x2c623a80db096d 0x29a41ec896b0fc5 0x32c0ea814d05a2)) (q (w 0x12dc239846905da 0xf0401d805d0962 0x2c40b2816b011e 0x5c1a6836706d2) (w 0xdac04b850f06a2 0x138c069408f806e 0xd9c1b4873b0163 0xd3438f811d002e))))) (q (q (q (q (w 0x1cac1a886b90302 0x34e1b580970a1e 0x1cec0c0811d0161 0xd9c1b4808f0d2a) (w 0x1ae400b834d0e3e 0x25c287872b06a2 0x18fc206408f86d6 0x37e4fb87248163)) (q (w 0x1cd433881870162 0x184158809b0782 0x1a540b2816b0076 0x79c1b3836901a6) (w 0x1cac1a886b9002e 0xdc1b580970a1e 0x1c52030c08f06f2 0xd9e296864f0562))) (q (q (w 0x1cdc2a88809140d 0xadc2e987e30c7e 0xd9c39280b11466 0x23c0f381e3069e) (w 0x61c01b873901ae 0x34c34a80db0ce2 0x143c3958061002e 0xd4435c836b012e)) (q (w 0x89c1dd825680c3 0x166413383ff0af6 0x1c7c13e82b10e6a 0x1cc0308411069a) (w 0xd4435c834f0dfe 0x1f8c4048736811f 0x1ce44cd83850ba6 0x1cca04bc64f0822)))) (q (q (q (w 0xadc2cf8097104e 0x1bfc13e8073011e 0xdc1a6871f069e 0x1ae400b81e703c6) (w 0x14f2047c06106a2 0x9a40f787e30c7e 0x1bfc13e82b70b3e 0x79c0f18037069e)) (q (w 0x23c3928061002e 0x11942c0873a812f 0x108c058c7350706 0x1cbc04b82b10852) (w 0x9f439686db0e46 0x5c16980370e72 0x23c39280610822 0xac421480b0812f))) (q (q (w 0x1c9404b890f075a 0xb4c0308411011e 0x1ae401b8739002e 0x1c8c397834f06a2) (w 0x5e13e872d0db6 0xde196819906c1 0x18607780f30db9 0x26e2047c1ad0a1d)) (q (w 0xe1c55a4097890a 0x34e0408ad28163 0x2ab212bc0130c95 0xd6c42c42b7884e) (w 0x8d6295823485a7 0x112a1b3c8771329 0x66449f436986e6 0xf060f086ca870f))))))) (q (q (q (q (q (q (w 0x24a2225c1eb1415 0xde444e446583d2 0x1f1c0c086b08963 0x15263a58abc8a07) (w 0x152e23685d10b71 0x5122bfc0211399 0x2b2a2c0c0090016 0x145c4c545958546)) (q (w 0x240a5459f9012 0x170e1e783a68297 0xae01585351449 0x255a29ac3e507ad) (w 0x14ac2d1464b8a56 0x64c34c45a38a52 0x14ec4fa85608d97 0x216626e88a0907b))) (q (q (w 0x15cc2b8804b0479 0x12c126823c913b 0x153244fc86913ba 0xbac2f8454d8c66) (w 0x196c20c87848c67 0x15cc557859091db 0x4400986389253 0x26a24a6c7d7001a)) (q (w 0x3f24a9c5a107ee 0xee4019497d818a 0x260e27888e88773 0x112608f84dd0891) (w 0x75a4c5c41911a9 0x149c00680110026 0x265600981d0931b 0x26e635784dd0f6d)))) (q (q (q (w 0x228230ec60b0c39 0x11542db49cd89b2 0x288609c84ce9407 0x267a512c33b1141) (w 0x16242d3499f87aa 0x12fc4aa85f6944f 0x25661e7895892ab 0xf6369803d0d9d)) (q (w 0x161e18785570b0d 0x83e2a7820f119d 0x233e23e80fb1511 0x1a0400880130cd9) (w 0x18ea519c681001a 0x1f340098011001a 0x4c00681d29473 0x4400686e494af))) (q (q (w 0x285a52fc7870026 0x89c2b54a658a9e 0x1e141de87a88ad7 0x2ab61de89209513) (w 0x19ea3f0c5e30fc1 0x1cca073c0ed01ce 0x1bb2076c71f044e 0x2ad60088013001a)) (q (w 0x2af609081270d1d 0x39c33880e90e4d 0x1ccc504872481cf 0x60c0c3865a81d3) (w 0x2ad63dd8ab49413 0x44009800d0c49 0x89c3ff4acd8f96 0x2b8621785a895a7))))) (q (q (q (q (w 0xd7a571c455150d 0x9a2572c2f9030a 0x11cc2e64ae780e6 0x177c2f287a28b9b) (w 0x232c3fc876695d7 0x232e10a82b48ff3 0x1002576c00f0595 0x9640594aef8712)) (q (w 0x194361425f84be 0x188e26f862295e3 0x189a4d8c3371361 0x188a26fc4e109be) (w 0x18bc0e744e189c2 0x189e0fe898e8c47 0x2482317c1311081 0x14c0b0498f8776))) (q (q (w 0x270e09c89c295e7 0x178c57585170f39 0x116e22d88c695eb 0x1a7a463c07d110d) (w 0x136427187950a26 0xf3c4ce4af789a6 0x2bee1068a1695f3 0xd7a57ec3cf12d1)) (q (w 0x17ea57fc5f70bd6 0x9f437d45fb824a 0x2c0e2a785f09603 0x1e8a582c27d105d) (w 0x2bd42dc42bf857e 0xd7a3d1c7270f3e 0x1d740c6832f0f4a 0x145c0fc8ae8960f)))) (q (q (q (w 0x2c262f1879c95d3 0x2c2e2e486e915d2 0x2c363938ae50cf5 0x1c9c3d18b0b1049) (w 0x1c9c15f879f045e 0x8be110875d065e 0x21ac56b82531581 0x1ba23d1c52f0f42)) (q (w 0x25fc23484af0616 0x1e8c581829d0536 0x13f4583888f0f42 0x1032583c5630442) (w 0x2c2e21585a90a66 0x195c587c43d0b4d 0xd7c2b481890af6 0x1e84288822104de))) (q (q (w 0x1444110832f111e 0xbdc58187a49623 0x1e5c4478b110f42 0x884361875d160e) (w 0x16ec2b185190a22 0x2c1e3a1822f0b72 0x1e8c14e829b0dd1 0x17243ce89c70f42)) (q (w 0x2c1c2e088250bc6 0x158c3ae832f0e4e 0x88415f8743045e 0x1d0c3ae832f0e4e) (w 0x160c1e28576845f 0x1e8e254867a857f 0xf342b985c1116d 0xcbc393882515ea)))))) (q (q (q (q (q (w 0x1c9a2b9c79f0eba 0x1ba22b9c57315d6 0x25442d48589053a 0x271e14b8656916f) (w 0x2c1e32b89cf0d3d 0x2c4633d818902fe 0x1e5a589cb090e4d 0x62453e49e793ce)) (q (w 0x20e40c28b10962b 0xef42b34b118f36 0xcbc58889e6962f 0x153c45b49e78d86) (w 0x2c0c2e48a0b1032 0xd8245bc18d0f36 0x1e044098083138e 0x150429984a31262))) (q (q (w 0x6343cd85b90be2 0x22dc3d0857d114a 0x19ec17b832f0f2e 0xbe433d84a905f2) (w 0x1c9c58989e70f4a 0x2bac2b986c30eba 0x8be3a18727045e 0x6240bf8b070f2d)) (q (w 0xc722b9c79b031a 0x15cc33d42ef85de 0x11b422f4573830a 0xbec41c48b78b7e) (w 0x17e42b284c09263 0x8be1ab822e938f 0x1a7a4f3c42b123d 0xcd442c43e387c6)))) (q (q (q (w 0x8be1a7822e90b3 0x2962213c427140d 0x1e82503c51713c6 0x33c5814b078db2) (w 0x134c57b84cd106e 0x1e745838743128e 0x49c3ca88250bc6 0x1e5c32b85370236)) (q (w 0xae439381b50362 0x5e43a1832f045e 0x2bde1978b0c819f 0xae457b80cf07c5) (w 0x1b0c3ae832f045e 0x2c043a140cf8e86 0x16a41f78a0a9603 0x2c1e3cd854f15ae))) (q (q (w 0xb2a586ca7d0e85 0x144c0b3816305d2 0x12ac50584eb00ba 0x20943cd8b0d0cae) (w 0xae436189670f2a 0x14da255c743045e 0x8bc15c87430236 0x12ac58387a08a6f)) (q (w 0x20942f1879d0a6e 0x1d740678b010e4e 0xcbc11782b907c6 0x15cc3a186c30eba) (w 0x1d0c57b86c30eba 0x1c9c57586c30eba 0x1e02067c34f06ae 0x33c3d3422f942a))))) (q (q (q (q (w 0xf8e24f89fc819f 0x10ca255c47502d5 0xd7a29bc50f0942 0xa3437d42ef85de) (w 0x2c06179831a95ef 0x11cc2324b0784ca 0x21ac56b8b030c82 0x11963ce879b0f42)) (q (w 0x15f42b5c3bd0ad5 0x2c3606783588c83 0x145c4048a19041d 0x2c4619785f6841f) (w 0x13643ca812f1419 0x1a7c33d8b1109a6 0x1e6c37d8199033e 0xa342f78464941b))) (q (q (w 0xf342e08a0d04fa 0x2bac584852f15ea 0x17be39387090f4e 0x283641782f104c9) (w 0xfbc0f38a0b0629 0x2b5c1e08ac10b52 0xa3423287a110d6 0x1e7c1138a0d04fa)) (q (w 0x2094584852f0bde 0x1c9c3a1879b0f2e 0x1d743d380cf0e12 0x268c5544465961a) (w 0x1e8432b81ad087a 0x1e6c13e828d0516 0x2aa62a08a168bdf 0x119438485ef105d)))) (q (q (q (w 0x33c3d3875d161a 0xe0a2f7c7a50e86 0x169c43f8b0987e6 0x10f44d189fd1623) (w 0x9f41458657035a 0x7d441887a1105e 0x1e7c11387a70f36 0x268c58489fc9063)) (q (w 0x2b540d6843d0b4e 0xa3414587a10cae 0x20c43ce882f04fa 0x1c9c3cd87a50bde) (w 0x1d7458684650e12 0x17be3a180cf0f4e 0x1e8e41782f90f45 0xfcc1fa80190b55))) (q (q (w 0x10f428788f30952 0xa2c3d08657035a 0x1e8c3cd827d051a 0x1d7458684650bde) (w 0x1e9c06787090e4e 0x2c0413544658e86 0x1e844358ae08b57 0xa2415e831a8bdf)) (q (w 0x1dc413e85ef0506 0x2c1c3c086e70f32 0x1bc03980650cae 0x33c38485ab00d6) (w 0xc6e39385e30e86 0xc842d5c1230bf5 0x17ee17981f10c02 0x1e643b8826b03e6)))))))) (q (q (q (q (q (q (q (w 0xccc39387090dce 0xaf417a47a38662 0xbdc188828901ce 0x99413e836d0bde) (w 0x1c9c37387990ee2 0x1e643b885fa84cb 0x6dc132806f0dce 0x1cc03287810cae)) (q (w 0x1a7c3d1806b00de 0xcac19a83330662 0x1c2439385e30636 0x11943a187a7019e) (w 0x1be500838280d7 0x1e741e685c7155e 0x89c3cf85e315ea 0x1d0c3cd806b0442))) (q (q (w 0x2bac06787090e4e 0x1ae3618727104a 0x23ca067c9bd11e5 0x1aa132c50f09e2) (w 0x143a035c46506a2 0x1b0a17ac1ad087a 0x70c410431b81ce 0x11962388b108663)) (q (w 0x230a2fdc42b0b51 0x49c4aa474380ca 0x11c1d3479989b2 0x1e623cec5791176) (w 0x15da3ccc1271096 0x286a3d1c24d04b2 0x16262d385a90b12 0x1624410c43515b5)))) (q (q (q (w 0xabc15486e89063 0x154421d85a89097 0xa342f786568877 0x15ae2bd856a8aa3) (w 0x99229bc1bf0a6d 0xd7a45dc4ef086e 0x29ac3b648c385f6 0x1fdc26c87b69347)) (q (w 0x2b6e49c87289437 0xcf257ac55315c1 0xa2c3ff433d8c3a 0x2c0626c85f68c3b) (w 0x2c1e12e825515ad 0x2c26398854f0e69 0x2b1c32a84150cc1 0x19862ab853c8cab))) (q (q (w 0x16a2349c5e50d25 0x2b1e217855b055e 0x19c21dfc3bf0d71 0x19d2383c8ad0e0e) (w 0x19aa17ec8ad05fa 0x3ae23e80e701d6 0x83a456c233156d 0x4452b420f8a9e)) (q (w 0x28b6516857094af 0x2ade40082f104d1 0x2c3615482af04ad 0x1f4a588c2fb1035) (w 0xa343e04b1990ee 0x25ce14689729637 0x196246dc28b11b5 0x1b5a58ec66709b2))))) (q (q (q (q (w 0xcec3f84adf95be 0x230c36a4b1f8d56 0x176435748c38d72 0x13644214b218d2a) (w 0x18be09a862e9647 0x1fda592c9b3016d 0x1c7a593c6af0676 0x1740b14b29824e)) (q (w 0x22be45787e89657 0xd8c178c2f115cd 0x7d60fa8ae6965b 0x2bd2597c5530b51) (w 0x14c0574af5855e 0x6640d086469663 0x178c2ef86b69667 0x1e2c2be878c8d6f))) (q (q (w 0x2cde4718162966b 0x1e9a1a0c3410dd1 0x1a4c589485790ae 0x3400986349627) (w 0x17543664b398022 0x34009862c9677 0x13643d84b3d8022 0x96c0b14b3f8fd6)) (q (w 0x29bc4a84b418692 0x2d0e2e485f094df 0x250a5a2c1810d31 0x93452b4943844e) (w 0x177c35c42198432 0x176c39846d38da6 0x1f8439b4b478bbe 0x60434b47e1968e)))) (q (q (q (w 0x95c00988b69693 0x2d36153898c9697 0xc3453085d91299 0x17643944b4f860e) (w 0x7fc41e4b518f6e 0x2d5612b88b696a7 0x1f9a281c5030dad 0x1fda5abc751044e)) (q (w 0x23525acc73b0bb2 0x1cc35d4b5b882a 0x1adc35c4b5d8e82 0x2d7e295889c8d6f) (w 0x2d8638f85d90ea9 0x24e25b1cad30cc9 0x67c3b34b658316 0x61c33a4b678d0e))) (q (q (w 0x67c3354b69831a 0x17643f74b6b831a 0x178c3414b6d8e6a 0x26345aa4b6f8ce2) (w 0x343754b558026 0x19a25b8c0130022 0x1a3a5b9c1870302 0x2dce5b9866b0326)) (q (w 0x2dc23e8c7d11679 0xac43e84b3d8f5a 0x67433547d1854a 0x61c3224b718316) (w 0x17e25b8cb710c92 0xdb25bac793166a 0x2cf25bbc1b7054a 0x157a5bcc347068a)))))) (q (q (q (q (q (w 0x136450a4b7b8932 0x2dde1a38b7696fb 0x265a5bfc55b043d 0xfa42d34b8189b2) (w 0x13ca5c1c9371092 0xdfc25b4b8587da 0x1e3c20b8662970f 0xe5c54989849713)) (q (w 0x14a429c4b8b8a5e 0xcfc0db836c971b 0x2e3e11d8578836f 0x26525c8c7ff0cc9) (w 0x12da4cac011001a 0x204a5c9c48b0752 0x154c5604b95872e 0x24022a9c1e1055a))) (q (q (w 0x15e2480c029090e 0x1a9459c4b9783a6 0x162c1f7825e8d4b 0x21dc571425f8b1a) (w 0xca2c5c455027a 0xece05680b30766 0x1fe210ec21d0771 0x3d446743b984c6)) (q (w 0x1fe61888b4e8b1b 0x2b523e8c2ab0fa1 0x78c2c348cf86fa 0x1486290854c8b0f) (w 0x20022a6c189154d 0x73415e4ad58312 0x16260f48588857b 0x172a418c1e91061)))) (q (q (q (w 0x168c23245cb86fa 0x20c6154883088cb 0x295a220c37b0881 0x1a44994b3984a6) (w 0x1efa499c6510e82 0xa3c4c54b4f8afa 0x2e6609086b09317 0x1ac25cdc4ef0955)) (q (w 0x2ad2358c6d702f6 0x12844fe4b9d868a 0x2e8620c8aee973f 0x19925d1c17b0d45) (w 0x107458e4ba58306 0x15dc138840a963b 0x2e9e22a84c884e3 0x7da5d4c8d106cd))) (q (q (w 0x181c28a86130006 0x148c5334003839a 0xb5c10280030a3e 0x250c18f826b0492) (w 0x7360938227104e 0x209a102c12114b9 0x1cc0e6406980d2 0x147e0e989288493)) (q (w 0x148e5b48b6b0d79 0x19ca0cec19d0ca5 0x16ea494c73d033e 0x4dc51a4bab88ee) (w 0x17562ea87e4975b 0x256a579c1b115e5 0x67433a495b80ee 0x3540d88118833b))))) (q (q (q (q (w 0x2d165a286bc975f 0x1a3a5d8c1b102c1 0x2d165a28199031a 0x2ece3b1818d0d99) (w 0x1d943af88350eb5 0x1b8c0c6861e976b 0xb8617081688c3f 0x152a51bc04b146d)) (q (w 0x2ede0eb81df03aa 0x101a5dcc9390ead 0x3342df4bbb9162 0x67c3224bbd8196) (w 0x10bc4ad4bbf8342 0x2f060cc863492b7 0x194a5e1c8d109e5 0x65e5998699032e))) (q (q (w 0x23ca599c32f0f31 0x1e8c11e4bc58786 0x118c4774bc78aee 0x2d7a231c00b150a) (w 0x1032477c52703d2 0xf2c2644a85808a 0x14a429585a096bf 0x26165c689849793)) (q (w 0x23a25afcb5f07b1 0x3ac18d4b8d8786 0xc6e1dd89ae81d7 0x2f2e42483e7126d) (w 0x1c7a5e6ca370479 0x1cec5e7c64f14fa 0x2f4e0ca864497a3 0xf625eac1911111)))) (q (q (q (w 0x191a5ebc37f08a2 0x5da5ecc1910336 0x2f4c3344bdb810a 0x147e0ee851e97a7) (w 0x147a5eec35500d5 0x28943d3451f83ae 0x2f86383836297bf 0x7ac0f2831510f9)) (q (w 0x1a54445871e90fb 0x153c5114be38e66 0x2f9e5e48a4c97cb 0x1d3c3a88a250ead) (w 0x2f7c3d04be98d2e 0xf025efc69f0f3e 0x29942a7853b041a 0x2fb614b865097d7))) (q (q (w 0x248a5f7c3550ea1 0xcbc4504bf1883e 0x2fd61f7857097e7 0x1a5a5e9cbd917a5) (w 0x1cca5ecc6730322 0xbf43904bf78bb2 0x1ccc445869485fb 0x29743dc4bf98e76)) (q (w 0x1ee25fdc7eb0f26 0x8143ad4b999732 0x1cf43af86990eca 0x1d5c4da869697fb) (w 0x1aec3a287410e9e 0x2e665cc8bfa97ff 0x1d7c3b288590ed9 0x297242cc7670d32))))))) (q (q (q (q (q (q (w 0x5fc3234abd957a 0x178c3b146478312 0x11045c24bfb8e42 0x2e1649086c68883) (w 0x1b1a600c6fb0d79 0x28265b8867f1412 0x230e35e832f1185 0x2dc63ad832f16e9)) (q (w 0x1d843e08bf30f7d 0x300e49086d696eb 0x125c3c889ab0cf1 0x1e143c9875b092a) (w 0x19e40c8869c9357 0x1d6c24b84930e36 0x209a34ec7850f0e 0x5ec35e4c05851a))) (q (q (w 0x19a2603c6990cea 0x67c5fd4c09830a 0x2a0c3af4c0b96de 0x1d940cf86849507) (w 0x2fde5fb87e8981b 0x145c1f988d109f1 0x2af45fb4c0f93f6 0x192e293864a957b)) (q (w 0x30461bc837b09e5 0x2efc33f819b0cb5 0x2d445998866977f 0x230e05888c310ca) (w 0x2fea609c5e30e41 0x169c13e80b10df6 0x146446884f307e6 0x11045e488c31322)))) (q (q (q (w 0x1b342f186b88883 0x305615183589187 0x27ec28b83f31785 0x1ef42f1872a9787) (w 0x1bce1f686f2982f 0x2fda5d4c5111751 0x213460cc12714ba 0x1e8c3794c1b89a6)) (q (w 0xac43794c1d87ce 0x30862f18728983f 0x217a611c5e30e75 0x149c2a54c199832) (w 0x8143554c2583d6 0x26043b04c278fce 0x30a6197875b0ece 0x30ae3c485e30e49))) (q (q (w 0x30b63ee85e30e65 0x1b42617c1871429 0x6ec1324ac99592 0x1f7c2f187349863) (w 0x30ce2f1864e8fbf 0x2c1234ec69d1355 0x134c2328bfd0e0e 0xd724d5cc0f0632)) (q (w 0x309c197828d0e0e 0xd5c12289ab10b2 0x125424b850b09a6 0x306427e8c0f0d3a) (w 0x303c34e849509a6 0xc0c5ea435d89fa 0x1edc33e875f0d42 0xc0e24b849506ba))))) (q (q (q (q (w 0x111c1aec6f10f99 0x1eb43c3887713f6 0x134c18189830a56 0x142e0bf8c088607) (w 0xc0e18184950fc5 0x21345a883511579 0xc0c24a84d3181e 0x309422c82ca8607)) (q (w 0x1f8a34ec1eb10ee 0x125434e89830606 0x17ac39c43038632 0x89c506882f1602) (w 0x219c4328bf7065e 0x110234ec357048a 0x2f0c34e8319182a 0x13cc1f6846504fa))) (q (q (w 0x2fda220c4710606 0x11045b6886517e6 0x2d441818bc309a6 0x1a765a787c08883) (w 0x1eb628288a116cd 0x2dd43d689810fcd 0x12744c88b711852 0xe042698bc30882)) (q (w 0xc0c23884f307da 0x14123d6c7e30883 0x67c5b747cd8a46 0x26ae24e84d30a0a) (w 0x305c4d58c0b1345 0xc0c22087ad093a 0x134c1a88b848883 0x1ea43c287bf077a)))) (q (q (q (w 0xd4460d885e8f5b 0x1b024d1cb510882 0x134c4d5c679132e 0x307c504850493f7) (w 0x2e043684abd89a6 0x27ec55e89810d0e 0x11c427984d306a2 0x1b124c0c49d0f5a)) (q (w 0x260433e8351132e 0x134c3d689a3093a 0x1eca3d6c4410606 0x305a4c0c783082a) (w 0x265e18187ad1786 0x1adc3ef8c2f16dd 0x134c24e89ab157a 0x2f0c3f1899706a2))) (q (q (w 0x1eb4238830309e6 0x30843d743038882 0x2e6460785d48883 0x134c24a89830fee) (w 0x2d622eac3030fb6 0x258c34647ad8606 0x134c3b687ad093a 0x1eb62ea83030f8e)) (q (w 0xef426983511805 0x1ebe3c987b90fd6 0x2f0c4b1cc230fc9 0xc0c2ea87ad0f5e) (w 0x7942948a168607 0x30343df41e58a4e 0x81610286a28a53 0x17565b68a1510cd)))))) (q (q (q (q (q (w 0x1d84351817f0d8d 0xa8c21d417f968a 0x1b0420a86d08877 0x1ebe22389768f5b) (w 0x1efc3d482050f09 0x2efc0ce8760840b 0x249e1138926833b 0x1af24cbcb6b0a09)) (q (w 0x1d6c3b28699124a 0x1c3c45e8b268ecb 0x1bcc13e876506c2 0x2f6435a470f89a6) (w 0x1a5c3aa873d0ce6 0x64433546b58eae 0x1c3c603850b1642 0x125c27c86b506aa))) (q (q (w 0x13e627a830308e2 0x2f8235acbe90e79 0x1c1c1af8b1f051a 0x12cc26983550eca) (w 0x134c18186b506a6 0x12ce27a84f9159e 0x1c3e33581910d1d 0x1d96432850b06aa)) (q (w 0x142e603850b0e1d 0x13e435a87650965 0x13d424b84d30606 0x13e660787e28967) (w 0x2ffa259cb510966 0xd34259830306a2 0x1cd2259c4f90966 0x1c8227cc68705f2)))) (q (q (q (w 0x1ad655d87631166 0x12ce27a84950965 0x12dc27983811321 0x1d121c0cc1108e2) (w 0x11ac5d544f586a6 0xe0c1a9874a8e1f 0x1d9627784f1119e 0x17643aa86f31439)) (q (w 0x24d432882a30e3e 0x1d1c3a583570d76 0x1d043a783bd0eca 0x26423a5c3030966) (w 0xd4c3a547659792 0xe0a27ac30309ea 0x13bc27888cf03ca 0x22ce2ec871e8e97))) (q (q (w 0xaa615482af0a91 0x13d43a5850510cd 0xe02467c4d30966 0x11c424e84f307da) (w 0x12cc3a588cf0703 0x1d2c43348cf89ea 0x24d60c6885e924b 0x2d84492835510ca)) (q (w 0x12cc27a88cf0606 0x12cc27a874b0702 0x1c7a467c7e309eb 0xc0c3a6c74d0bc6) (w 0x26461aa84f5124b 0x19e24d1c505182d 0x1e143ad87250726 0x1cac0fa86c69357))))) (q (q (q (q (w 0x134c4d141f58f7a 0x268e27a88cf092a 0x2ecc461818d1825 0x12544d189fb982e) (w 0x13d64c884f5119e 0xc0c3aa83031165 0x233e27a88b3869a 0x24ca1c0c74b0701)) (q (w 0x12543a384f3183e 0x1d043a78245077a 0xe0428c88d1069a 0x12cc4678303069e) (w 0xd343a2438189ea 0x13d418183810e97 0x111c5d489028703 0x1d3c3ab87510de2))) (q (q (w 0x260a27ac4d30e82 0x1e1c4c148cf8a4e 0x24cc1ae89829267 0x233c1b3844709a6) (w 0x4c40eb435d89de 0x219449a85d48263 0x134c1aa884d10ce 0x12cc1c084f506ba)) (q (w 0x251446a435d8606 0xcdc48e81cf0c62 0x1d1c1de88a1082a 0x1d243ab873d0ea2) (w 0x14bc36f87410e9e 0x1e2c59a8568839f 0x7e433044ef8f26 0xe740fe853e83f3)))) (q (q (q (w 0x134c1a981ce89eb 0x12541c083030b5a 0xbdc40d41cf86ba 0x4c609a81308bab) (w 0x2d6a318c69d0f8d 0x1d443a38245051a 0x1d043a787570e7a 0x1f04169881a8cc3)) (q (w 0x1b1c33f81850ec2 0xd54169c7cd0ec2 0x73c330849d048a 0xc0c269835d092a) (w 0x25cc38541cf8702 0x2d4424a87a906a6 0x1d7c3d887b30afa 0x73c3c187b90e8a))) (q (q (w 0x22cc0e7c3810606 0x1d045ae891a86bb 0xef41a7824506a2 0x1d043a787510e8e) (w 0xd743a58495069a 0x73e1c08303039e 0x14121aec4950fc6 0x134c60b835513f6)) (q (w 0x73c1ae83030e9a 0x73c181874d069a 0xfcc1f38236839f 0x73c3258982846f) (w 0x1f8a181c4b309e2 0xd7618181cf1786 0xc0c0e78bc31249 0x26ac4cb81f48703)))))))))) (q (q (q (w 0xd5411086b5093a 0x134c379857704fa 0x8dc12283e707e6 0x127416941f589e6) (w 0x7d412284d306aa 0x13cc1c0823706ba 0x73c1818bc308e2 0x73c1a68380839f)) (q (w 0x1a3c0ca8648839f 0x1f140c686d483eb 0x1cac0c686b8846f 0x7d632381f485a7) (w 0xc0e2ec85df0fe5 0x1cdc1aec5d30e71 0x151c58143818606 0x39c07586b88967))) (w 0x1cf 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312447264809442618846977190068263),(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,657604719695413264),(11,12953460790),(12,70427603630808318149271692),(21,15637995687),(27,436884901942657053),(30,1040418382992457758),(39,8412728728488423055520),(48,716156463526002742),(52,3947959048583220944913),(53,14362820694),(55,8966176092744169717964),(71,1013430876397363345),(74,1026944424930943129),(75,14631461015),(88,1008911880251637793),(95,8117414157133615882380),(103,1121521666641600657),(105,932325396946477086),(111,927803652155293728),(113,121508719665298),(115,117658348617751),(116,8634004018052456693774),(118,1053944571010342955),(152,1022419930287661190),(163,981886983952629915),(164,1026944424327389391),(165,981886983818403975),(191,1008911880251736097),(203,864776900026572833),(206,1008911879848984609),(219,7121285486749087408273),(230,2312459644815663473045342135771150),(231,1094496220117393614),(232,91819019944070),(233,94018043199622),(234,98416089710726),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(242,15504023726),(246,16242262243),(250,711654512695713825),(251,10847144912192706764806),(252,1121523314097250473),(255,95668787273862),(256,126455112851590),(258,579423646275164631315526680635),(263,616567590700050082071458734254),(268,1049464069583937707),(270,128103306305670),(277,2150183021712667094620374800023562),(278,10994736881380184383498),(279,64685131916901119563579424),(282,8892398125847945208020),(283,9150593953745940783137),(286,837765199746654346),(287,1053937981860438154),(288,1053944578930204810),(290,1425454),(292,2312459644815663563120083932143647),(299,1026919683100868776),(303,8855504637145870639246),(306,9187505493131415257245),(312,71335294263840300300902575),(313,1044962120431968431),(332,5903674262249538740366),(340,8892168412026620747834),(347,1121528814205788361),(349,562982392705753130),(350,2028404386284037923462673126735878),(351,1085496716705767594),(352,11289920813158069854226),(357,102266662445202),(358,133053390684339),(359,1053910488633172043),(360,133053390676114),(361,1008893182312103969),(365,563000535318700064),(368,66497856869826268782346380),(371,1117026313418776754),(375,2398346977999168208922),(376,2914842299064660647967),(378,1085491220019667089),(382,1116998270905221177),(385,16644980791),(397,1022428724232855659),(403,1013423729169260689),(408,1013430876330533009),(414,2515266397298923014271456770277404),(416,64684505060910222651138134),(430,16643940406),(435,1117026313418997970),(436,282280555275775397087943393298),(443,15099936792),(448,2031858),(451,68725986828317),(456,121502545084448),(457,436884901674221593),(458,1117024664621293736),(463,8302021236950171861131),(467,8412701699742960402574),(470,7711662356395339276303),(473,435805674616520401644369838214),(476,1080969473349263407),(479,927828388281180175),(480,1121528814071316649),(486,1121530463943221474),(492,8634067138824709456076),(493,70730204160228680669446282),(497,9187564041576979857568),(510,508960089509019718),(514,1121528813669064913),(530,1085491219147604166),(531,1085496168560582857),(537,1026944424327389329),(539,1085492869623087313),(540,116010960453811),(541,1085494517279613073),(544,15436824666),(545,1080987069898670224),(546,10603913246),(548,4612203982418153299997),(549,136902889349273),(557,1094495670428459155),(560,8929215044004330766538),(561,8929206034605582499975),(562,132505983910064),(566,133605831123122),(573,7121294485151041167390),(597,8117526762517664342156),(600,8486488679886492393677),(601,9187568552323835166900),(602,98967590600758),(606,72846340947973834312122568),(611,932353984047095840),(623,123315045737123898500644930),(624,122408351372412926619615298),(626,1026944424931451080),(627,562982392370028573),(629,1026942225773822109),(631,8855491110949664440362),(634,1040455773166362759),(635,62128916791313),(636,1080947480969355321),(639,1085473625149415478),(641,1008893188419584033),(645,864778000343957537),(649,1094495670428213395),(650,282280554095039643588122443794),(652,15705358563),(653,124807925784691),(654,136355885326525),(655,1080993112984207494),(656,297137347494716228791800496162),(657,864778000075071521),(660,8634085138375918829601),(662,53331615801361),(666,981899631557959818),(667,1026944424863801489),(674,1121521666642026703),(676,837768498281513018),(677,1117026313418735794),(678,292766964282286097),(680,41376562317021060765335333297044447248),(681,1085496168560468137),(686,1117024664621465800),(687,1080992019110232232),(688,1117024664621220008),(693,8744238626131537256495),(697,963817603619627039),(703,118211594018951),(704,837756402579759239),(707,1121529363625943209),(708,9187564032779745624237),(709,8966104026349407748235),(710,968361341193633816),(711,8892384613399460028624),(712,131957301805228),(714,72846340947976033335107729),(719,73450914556265487358607560),(721,16175112368),(725,117570471193471488694116358),(737,8670996655768945770638),(738,13724918087124272185396),(741,15101141145),(742,16645005554),(743,614091710584585833374241325254),(744,136355885252788),(746,833228057832972320),(755,14352107383980324208694),(759,616558824733213519332892262486),(765,1085495068646301872),(766,8486466158039661658246),(767,14499438098204019736582),(768,14315123789751604543522),(769,15089887040847405711394),(770,3318029),(771,14499591230488700059682),(772,14647165183078376472610),(773,14794739135668052885538),(774,14757935753601934344246),(775,14462787848422581518390),(776,990912328437547147),(779,9187347845151808798750),(780,3186995),(782,292759817121161233),(783,58034269170230913495998497),(784,8412728729038447321295),(785,222109000056931),(786,1035908187906162790),(787,1040455772629491847),(788,1080977166776803382),(789,73450582456301171074187318),(790,1080944184179867760),(791,7896048723000072126550),(792,1080992568462647392),(793,1121523863249158325),(794,702641815480746012),(796,1116972981198831736),(797,1053922586415644778),(798,1058472916629209118),(799,16644694215),(800,37783101309053013278023727),(801,65894353330339971014918343),(806,716158662817660982),(810,1080977169931051089),(822,684627416971264024),(840,995409880751382670),(841,1884247),(846,8855491120847081283680),(850,810742502202245148),(856,711654511353274393),(859,15771877406),(869,7084252339176946802713),(873,16241639454),(876,508942496047562769),(878,80273610948662),(880,837749804301860922),(881,864771402066083904),(882,927821796849270862),(884,963869287847886934),(885,981864992377716826),(886,1008886590141939808),(887,7822338331537795268742),(888,481935743771099215),(889,132505983885488),(891,9003105606939157643476),(893,562985691509030944),(894,98967590600828),(896,132505111232621),(897,8412701700842472407194),(899,136349642924089),(902,1094503917571096746),(903,133605495578802),(904,579421832554398342737652990090),(905,8412683685340961161351),(906,1080917242184908832),(907,508942496047685664),(909,1026944424931295389),(910,53332421386269),(929,508932599234945041),(934,15436562490),(946,9187564044875917402320),(972,73446855664506345412321311),(974,71032804635591001771688075),(977,129206173704365),(978,1117010368217661497),(982,8855364983771751915550),(983,950310105017442335),(1000,869293696008462448),(1007,16108011632),(1008,1982694),(1009,2031846),(1020,106115288629401),(1021,125358554357963),(1022,113813011112078),(1023,216198623455862801),(1024,292764765259038737),(1025,1058459725644046478),(1026,508942495779127313),(1027,8264979067335235330075),(1028,1094503917638443206),(1029,125358755643545),(1030,53331683188767),(1031,1058466873409683663),(1032,74962256293719262832951494),(1033,1026937277166174350),(1034,1026937277300465809),(1035,8412670174545636294795),(1036,14026547232),(1037,508942495779250208),(1038,53331682861073),(1039,62128916733969),(1040,1085492868750647441),(1041,2031703),(1042,2031830),(1043,481917598943272974),(1044,8412728727934975844506),(1045,1094477525801844870),(1046,596757225119548087985425981574),(1047,562985691509096496),(1048,1121528812594897041),(1049,109962371203209),(1050,481935193411280922),(1051,102266997989522),(1052,562985691509096480),(1053,8523422700980246069390),(1054,9150666051479267508390),(1055,12952387614),(1056,963850593868234838),(1057,80273610948732),(1058,8892389114799460065487),(1059,16309305557),(1060,1040449725382910154),(1061,8892294512816187121750),(1062,16644685902),(1063,869293696008462390),(1064,12885614656),(1065,14362869824),(1066,14362591262),(1067,1753212),(1068,72544183234994528905068603),(1069,14315123807345938333762),(1070,1843353),(1071,16644292638),(1072,16309330098),(1073,10670784566),(1074,16644571200),(1075,16644833376),(1076,1094504467595583658),(1077,9187528005075795230806),(1078,62871780463815627174445190),(1079,990912328639307915),(1080,85766269542459),(1081,1094500068944871624),(1082,66196252509633430609363084),(1083,16309330130),(1084,8670987641972487217325),(1085,132505111175335),(1086,136904567160984),(1087,16174882992),(1088,123159933321309),(1089,129206173802669),(1090,508966136890007569),(1091,1040445877024571527),(1092,562985691307573277),(1093,4612167936026263920666),(1094,517946946456313882),(1095,563012083009732650),(1096,136352328261805),(1097,11744493598),(1098,1044962121035858055),(1099,130307833077932),(1100,563009333223710749),(1101,481917598876090382),(1102,8707921672960638042284),(1103,73450951463264431780536494),(1104,563012083009683516),(1105,936862532081139847),(1106,134698563895356),(1107,8265127720761850642528),(1108,97311141625888),(1109,97311141593120),(1110,1085496717980688557),(1111,9150639005139001606187),(1112,1085492868750647503),(1114,129207784136843),(1115,8966135553199758000274),(1116,1058466322848465038),(1117,75264524628598619060306077),(1118,544971292731113504),(1119,292766415130460189),(1120,78618302996522),(1121,15436333086),(1122,463901001410535438),(1123,1040445877024596103),(1124,1080959577744744497),(1125,8855301948225745174700),(1126,8892393607393635139616),(1128,133605831188693),(1129,1094495120404332698),(1130,563012083009585200),(1131,1040449725315760270),(1132,114363102093451),(1133,355820107844632593),(1134,7084252354570109820987),(1135,118211594215559),(1136,125359158296776),(1137,15302631633),(1138,936862535503962271),(1139,968388282987135177),(1140,125359426822348),(1141,8486470663288824971407),(1142,8265069165717538734161),(1143,129207985717422),(1144,69823878784448976383066262),(1145,136904500322508),(1146,120410617782426),(1147,1026942225236975816),(1148,1026944424931451095),(1149,123709823721632),(1150,1121529911972421813),(1151,563009333156601885),(1152,13826056343),(1153,4612194984015730270287),(1154,1094498968963555482),(1155,1058466322915647686),(1156,1013430326775750810),(1157,118211594494102),(1158,648548036309671951),(1159,783705503623798799),(1160,14831853600),(1161,1013430876196315281),(1162,127007620407462),(1163,1099011915513651410),(1164,270248416054075421),(1165,508960089509019662),(1166,563012083009732682),(1167,1121528813870252208),(1168,414381198463688735),(1169,125359426732185),(1171,3948044634570407501871),(1172,7084387477404552478753),(1173,53331615809553),(1174,1040449725517127830),(1175,936862535235395729),(1176,4612230989720387510304),(1179,70730683825120790760251596),(1180,68725987041312),(1181,8892199941622528737425),(1182,563003285842821152),(1183,68725986557981),(1184,55616491349509745386070151),(1185,3948013091778883608607),(1187,5050916748228279694518374927654944),(1188,114905475416096),(1189,4612194984016132972623),(1190,1116991675178483832),(1191,563013731270271005),(1192,1121528814205984976),(1193,1085496168627699853),(1194,73448811145479500027363354),(1195,8707921672962785788108),(1196,71032878391039350506381512),(1197,1085496716705276043),(1198,562999985160208413),(1199,1040449725315375251),(1200,53199119357155448965939336),(1201,1884284),(1202,4612122903329330552849),(1203,4612095881731566354463),(1204,114363102478471),(1205,133606435250389),(1206,968389382498762887),(1207,1085491219147604103),(1208,119861130453138),(1209,4169450602749730758703),(1210,932356186829086859),(1211,414381199000559647),(1212,14831853648),(1213,53329938087965),(1214,711653963477475462),(1215,132506856513737),(1216,8855419053355559501905),(1217,1026944424931418269),(1218,1117024664487215302),(1219,1044962122311327951),(1220,8671005660219488985293),(1221,4612194984014454841361),(1222,124806650757288),(1223,914281307998478367),(1225,1058466873409683661),(1226,1026919682631073959),(1228,360331405865246737),(1229,360331405596811281),(1230,120960977551507),(1231,1058466323049701515),(1232,414381198463688733),(1234,1080993118353596618),(1235,292764215570333721),(1236,1085496168627699916),(1238,9187564045425740382433),(1239,1022385842474016842),(1240,123617277192009961460531234),(1241,114905475194911),(1242,4612167953620597465117),(1243,616566985867583820107105140768),(1244,9150566931049000927325),(1245,508950193568473105),(1246,123708816728209),(1247,8966198612941531087050),(1248,8855495625552529318092),(1249,8670960626971927077021),(1250,101709188038688),(1251,37782879880570133077647386),(1252,562999986703556637),(1253,544757697290793403921059741836),(1254,4612194984015663161404),(1255,1026944420635943057),(1256,1085494518957547718),(1257,1085494518957662409),(1258,9187573052624927908041),(1259,132506990485703),(1260,1085495067505336465),(1261,74962366992199753001500882),(1262,1094504467595583690),(1263,1094495119531794579),(1264,62871485144761566481203340),(1265,1085496717980950733),(1266,62871706699349633019265160),(1267,9187564043226247192752),(1268,851282595832750218),(1269,8966104026352293486731),(1270,53331682910233),(1271,508960089508667417),(1272,1121529913046376658),(1273,1094498968359354514),(1274,127008761258150),(1275,62128917176352),(1276,136355885252797),(1278,8892357587952868163744),(1279,73753441105024531137265723),(1280,133606435250377),(1281,1099011914909573335),(1282,8892357587952868188320),(1283,601711705544336766525186425038),(1284,1008893188151312417),(1285,136904500150425),(1286,37781330205429361757511722),(1287,1035945575999725770),(1288,129207314849999),(1289,869298643206905910),(1290,508960090381475872),(1291,1044962122310992040),(1292,1085496717980852429),(1293,1117012562409168989),(1294,136904500240588),(1295,1121523315976560841),(1296,990912328102273181),(1297,1044962122311319758),(1298,4612194984015327404061),(1299,1085481873164337325),(1300,97318457368710),(1301,7084346957107501006992),(1302,71335294353922738880110792),(1303,8670987639222433071242),(1304,130306826453197),(1305,810742502202212376),(1306,8412701696994047139994),(1307,114363102224523),(1308,1053941280395296874),(1309,1040445877025063113),(1310,95668787273871),(1311,1067478470241165512),(1312,563016481593065532),(1313,1121529913046393045),(1314,125359158288584),(1315,1085496168627699915),(1316,9187564043225576104141),(1317,1058460275534569670),(1318,75264524655621865488376012),(1319,1085485721589465289),(1320,136354475983053),(1321,1117020815726657748),(1322,103916332540050),(1323,1026919682631098536),(1324,73450914551760238463795404),(1325,1121529913046163637),(1326,481935743771074586),(1327,927840490828922958),(1328,869296444452053046),(1329,8523422699330979070151),(1330,9187564043226314031272),(1331,486447590205251631),(1332,968388282986668167),(1333,8043645175991806459936),(1334,481939041164943407),(1335,5050916749743348250800121921994896),(1336,67707778714526292569571424),(1337,98416425255046),(1338,73450730012249808406995078),(1339,1094498968963571890),(1340,1094498968963571893),(1341,8966135553749580988562),(1342,4612194960923368357905),(1343,8043748777478558138458),(1344,1040455772025503878),(1345,8043645190835213647905),(1346,936862535571259531),(1347,8412701704141543784598),(1348,8265123242997524987979),(1349,1040455773166624934),(1350,74961296887308968337473568),(1351,8523413693780991524998),(1352,4169256924873861890073),(1353,125908511481958),(1354,1026938926702125198),(1355,1044962121573064870),(1356,481918149437308975),(1357,127008760782983),(1358,117657945956491),(1359,1035951066040360999),(1360,1121528813870399654),(1361,8412728721337906077849),(1362,8412728721890547925152),(1363,292766964282294289),(1364,1040455770414841961),(1365,1049465171377447046),(1366,3948017612972643278879),(1367,129207784546474),(1368,4612194960922563051549),(1369,62871706577752443885592712),(1370,1008905284121591904),(1371,19647073926784454924312590),(1372,14631485530),(1375,810742502202261534),(1376,1085496168627437740),(1377,1094503917571063974),(1378,1094503917638443174),(1379,1121528812259319953),(1380,8855491084563197567006),(1381,8892375604000980631728),(1382,1035926881885814886),(1384,990912328102027403),(1385,3947868970543292342289),(1386,292764765259030545),(1387,1121528814205984944),(1388,7490215850328657715346),(1389,981853444753506336),(1390,990912328639144093),(1391,981871586695684126),(1392,1085495067438088337),(1393,8966144560948835467414),(1394,292766964819157017),(1395,355810761995763743),(1396,9187573052624927580329),(1397,16242098231),(1398,102266662445195),(1399,463918595744325646),(1400,7895918079570966880271),(1401,56825306493165181198278795),(1402,1085494517682217105),(1403,4612194960923368480800),(1404,1058466873409659027),(1405,8560329705971848167591),(1406,1058466322915647623),(1407,4612231004564197179424),(1409,1121530463808970936),(1411,1121528813870096557),(1412,1121524407836917814),(1413,72846304049984285953097870),(1414,8892357563211104788625),(1415,1085497267669303441),(1416,4464621008333423632416),(1417,1884374),(1418,4612194960923368349713),(1419,486447590205513807),(1420,15369650290),(1421,8855446014478036377647),(1422,8043428996612623147089),(1424,16644276252),(1425,5387070839945555583067),(1426,435803256211424802028382593055),(1428,837719562094108699),(1429,66498483964537087903039633),(1430,23878683261842879380979743),(1431,1085494517749383337),(1432,62870046285209169762017416),(1433,73446855664506345747865631),(1435,68916483177718935928864908),(1436,1067478468093370536),(1437,126454441386014),(1438,981883686357368922),(1439,1053962166686457949),(1440,4462605538907061055616509398958228),(1441,1121529913448792245),(1443,1884275),(1444,6862891410292029530143),(1445,601707776203323071159241900200),(1446,8892353066758370107560),(1448,16644784218),(1449,74962256293718159831400582),(1450,73450656238788712510881960),(1451,8855491099955487432747),(1452,2031740),(1455,8634067138824709456011),(1456,16644522042),(1457,614061785242755238289490698271),(1458,563003285842419729),(1459,8855301930079440609313),(1460,864774697848676383),(1461,711652310518341665),(1462,16644964464),(1463,15436283928),(1465,711654513232846881),(1467,869295894763380881),(1468,8043649714780571410522),(1469,9187559540726467059880),(1470,4612194978517702271008),(1471,75264524430413293931511944),(1473,596757829619378413292138127536),(1475,1117015866649149592),(1476,8929151952371149709393),(1477,9150666051479267893455),(1478,8412728727938667241675),(1479,1058470170803527819),(1480,74958714018858583900635167),(1481,74961665925842512922214550),(1482,8523422700980582080654),(1483,8670987639219748421766),(1485,8301994203254759858316),(1486,67706967192906584519057504),(1487,8892357587952867737753),(1488,4169428079254035374094),(1489,8264843959342521901081),(1490,9150233644879191466009),(1491,1094495670428688586),(1494,8412701696994047139979),(1495,55616380669045303061651592),(1496,56825306493165181198278796),(1498,70730204155719025942855706),(1499,1117026308049682566),(1500,837722863112241184),(1501,8892357580805170086086),(1502,133605830647955),(1503,1008889889078911009),(1504,47153494035810483368894497),(1506,9187505493132153839819),(1507,71335294236807155986841738),(1508,16175112400),(1509,70730683838633239379574991),(1510,7674777882052298899627),(1511,56220363837385565165502496),(1512,6862837375893064040480),(1513,702645114417717281),(1515,8966171583096624423118),(1517,7637672709877644050571),(1518,14362599510),(1519,72544183216960334891499585),(1521,70729023338881491644309530),(1522,9187564043226314358990),(1523,75264524655613069126918348),(1525,9187564044875917443246),(1526,6862837375893064073265),(1527,131952066560058),(1528,1026944424126046361),(1530,1058470171273437386),(1531,16644915306),(1532,8633778820477157236762),(1533,15436611648),(1536,58034269075611884840026142),(1538,4169446081556575019022),(1541,1035933477612822561),(1544,123160135155913),(1547,15436873824),(1550,1085496717645291693),(1557,15436726350),(1558,15705358442),(1560,9187505493131415527581),(1561,9664520208)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ac5078bc91789 0x13744d040eb892a 0x1bdc2e48b4a8a8f 0x16143d185a68c8f) (w 0x198637983828c97 0x3aa35ac3bb07fd 0x125403540eb93ce 0x1c2e1a782448dbf)) (q (w 0x21223a4caf10cad 0xf9450e474b8786 0x1f4c2318021081a 0xc0c3f08aeb072e) (w 0x1f4c1e18a1c88c7 0x118e575830308c6 0x2a0404188050cc5 0x67c17c87ed03da))) (q (q (w 0x2e543448a49078a 0x123c24e8a1d0f86 0xe5c18187d3092a 0x1ec623187e115d6) (w 0xf140f6834f1501 0x1da41cb87d3143a 0x2bac18184630f62 0x207c33144638fc2)) (q (w 0x2eec34484230fda 0x123c24e8a1d0f86 0xe5c18187d3092a 0x2bac3f084631092) (w 0xa34178881a88c7 0xc0c24e8aea85e3 0x1f361ab82448f63 0x1c5a3f9c3530489)))) (q (q (q (w 0x1254181481f8656 0x26cc2d448b395d6 0x1fb41b1854f04fa 0x1e3c3f0830305e2) (w 0x1a240c282f908c6 0x233e45987c30f62 0x2b5c2d483ef1439 0xc0c3e9854f0546)) (q (w 0x1b4c467824515d6 0x61428448cf8fc2 0x1fb2492c7b10d12 0x118c3c788cf13ee) (w 0x1f0c3d88689030a 0x2492467c6d31166 0x22cc3e188cf1712 0x1e3a459c6d308c6))) (q (q (w 0x1f0a467c4631256 0x60c4678925892a 0x1ec43448aeb0606 0x276421a8a1c919f) (w 0x1f4c2a788cf0cc6 0x198e3f08aeb0606 0xc0c24a89ef0f85 0x1a24231878f15d6)) (q (w 0x1da433187ed0f62 0x1c62231c6d31166 0xd441ab87691522 0x198e23187b10d12) (w 0x1da2369c19f1249 0xc0c33186d306a2 0x2bac23187b10d12 0x28741e48a468cc7))))) (q (q (q (q (w 0x1334267844d0ff6 0x138c3da86ad025e 0x1fd44a384d309b2 0x1d4c0cf854f0fa6) (w 0x2bac1a883550ed2 0x1fb423187b10d12 0x24943f083030cc6 0x1032181c30315d6)) (q (w 0xf9421f466380ee 0x1a262ac85a8887f 0x9664a88259123d 0x1cda105c20b0a41) (w 0x238c05b43038606 0x29e053816a8d5b 0x2da369c0771661 0x174089c1630226))) (q (q (w 0x14c09581628e33 0x15860f185608e6f 0x250c13581f30579 0x1945698281050e) (w 0xedc0194065844e 0xa1e03984028503 0xea448342bd8776 0x18c2014753875e)) (q (w 0x100620c84008ed3 0x1b8a3c7c4dd12a9 0x2da3d8c0fb01f2 0x26b212dc25504b6) (w 0xf9c1eb47b58a9e 0xe0c4a889888f87 0xbf215bc2b71162 0xcb444642fd8e0e)))) (q (q (q (w 0x6b4219850e8fa7 0x5dc1ab8090835b 0x1fb609384c28fc3 0x1fd62b883e512ad) (w 0x169a459c185134d 0x63428348cf885e 0x241e20883550d86 0x15cc03583550d85)) (q (w 0x1d741a6806a8ae7 0x13c459545738ae6 0x172c38d8b9e924b 0x1c6e5058a8c8b97) (w 0x195c3d087a51009 0x1e5c4e785cb0952 0x1d742b9879b1272 0x1e8442580b69267))) (q (q (w 0x1e5449987a6926b 0x1ac1a6806b0272 0xd061a183408f2b 0x1e52499c79b139d) (w 0x27459b49458362 0x212c38c871a813b 0x104420a84d30f42 0x15cc3cd85090a0a)) (q (w 0x78c49987970362 0x2514035834d0eba 0x46406e84ac8e33 0x16a210dc21b076a) (w 0x86c10f8115013a 0x2dfa10dc02f0362 0xa343d0821b0626 0x1c243c0871904fa)))))) (q (q (q (q (q (w 0x1ec03e80210046 0x1d7401789330f36 0x1ee4a2806b069a 0x86e02e8435016d) (w 0x174189ca0b1049 0x6c4592879b0e13 0x1d7401789330f2e 0x2626361806b069a)) (q (w 0x76c4c8c0d502c5 0x1e0428286d309a6 0x9f404d80a30e32 0x6c42b9807b1312) (w 0x251401789330f2e 0x2bc02e871a80f7 0x15cc3cd85090822 0xbc49987970362))) (q (q (w 0x1ec035834d0eba 0x26cc05a46d384fa 0x24cc3cb81b10da6 0x1ac1a6875d005e) (w 0x1ee5ee807b0d86 0x208440a822f0f41 0xe0c01880af045f 0x2104118804d07ce)) (q (w 0x59c06e80d509a6 0x15cc3cd805b02c2 0x1ac03d83410f2e 0x8c60d889330f2a) (w 0xd8c13e89070169 0x1e5c2b9844b0f4a 0x1d740b283f509a6 0x1ba406d8161069a)))) (q (q (q (w 0xd040d889330f2a 0x112e118806b00f6 0x11ac176810b01a1 0x112c018838308ee) (w 0xfd402988410586 0x1ba406d816502c2 0x1ec1a0879b0462 0x8c60d8879500d6)) (q (w 0x59c05784d3045d 0x37406d86e900b6 0x8be0d885730f36 0x8bc161c91102c9) (w 0x1e5c2b98231005a 0x1e54035807b0682 0xb0a117c1b11266 0x24cc3cb81b10ae6))) (q (q (w 0x8c6035807b0682 0xb0e20884151269 0xb403e87810a0e 0x15cc283407d8ae6) (w 0x27c018866087eb 0xfd420a82c30f42 0x1f442080770f02 0x1ba402d816709a6)) (q (w 0x8c406e80d501b6 0x1ec1a0822f128a 0x1e6c0d889330f2e 0x1794399407b80d6) (w 0x16c429d407d8f3e 0x2b0410a820d0be2 0xc542f8422f8dd2 0x299445885b10946))))) (q (q (q (q (w 0xb1411781e104b2 0x1e84589879b0652 0x209439385e310d6 0x8be0358353069a) (w 0x195a118c2e50c65 0x8c43748af50a9a 0x21ac3d0832b160e 0x2ada161c6c30bc6)) (q (w 0x15cc32b87490516 0x23f406681de8683 0x10bc46c88c71096 0x1e842f183410bde) (w 0x9141a6875d06aa 0x11a42dd43f586a6 0xc8c51b88150b8e 0x165c2888aa88897))) (q (q (w 0x1e842be828d0ad2 0x9341298ad710ae 0x1d744128b1303c2 0x8841a98245069a) (w 0x187432b45ef80d6 0x8842f7823f0896 0x1c9c57588250f36 0xd343ae83550d86)) (q (w 0x1f40358353048a 0x1a7c19d87a6847f 0x19ec3ff865700f6 0x15cc1b1836105f2) (w 0x1d741aa86c30e4e 0x1ac1a98245069a 0x9f4145855080f7 0x2c4c161822e8897)))) (q (q (q (w 0xd543938aeb104a 0xd4c122834d0eba 0x1482117c23f00d6 0x23542fa83a5066e) (w 0x215c101857d0b2e 0x1b9c2e085ed142e 0x178c2ec88251626 0xd343ae83530e4e)) (q (w 0x134c51242c380d6 0x215c51a84cf0d3e 0xe0c16186f70786 0x2c4c3cd8847143e) (w 0x8bc575807b0446 0xd4c122844b00fa 0x178c035834d0eba 0x17c203dc8250e4e))) (q (q (w 0x15f42cb85410baa 0xd4c122844b0ae6 0x178c035834d0eba 0x16c43d388250e4e) (w 0x1ac575832900f6 0x8bc11f807d0e4e 0x9142b9822f103e 0x1ac1a6875d06a6)) (q (w 0xce41d2852080f7 0x165c2cc8203066e 0x2abc2bd8b390bea 0x17042e38383145a) (w 0x296c1e68a1f0f42 0x1b9c28b820f10ae 0x2bac2ec8b130f36 0x1d741a982450896))))))) (q (q (q (q (q (q (w 0x1c9c2f1806b069a 0x137455c4203904a 0x18bc0a0869f17be 0x104446c88c71082) (w 0x1f42f1844b11aa 0x1d741a982450682 0xfd42c98355069a 0x2c4c412820300f6)) (q (w 0x1e9c035872715d6 0x10f4284879680f7 0xa2c48f86570822 0x1e84596857304fa) (w 0x91403d878105e2 0xd341a986c30eba 0x2c4c2b9806b06aa 0xad203dc727104a))) (q (q (w 0x2d0a0a0c1e303ce 0xf0c53142038612 0x8be40a840b081a 0x244c5eb88fb0705) (w 0x172a0e1c3310386 0x13ac4e1423f836a 0x16cc19284cc856b 0x1314066845e8587)) (q (w 0xea452240cd88d6 0x13321a0c40b081a 0x26621fac4c915b2 0xbec39e444b877a) (w 0x129c55242fb8eaa 0x129c272442d885a 0x2da43b0446b8a6e 0x148603188c4898b)))) (q (q (q (w 0xdc41ba85670ef1 0x94c2b782408a6f 0xada120c27b146e 0xac12042b78b06) (w 0x2b84467840b081a 0xae21782a30106 0x9061e982390af1 0x27922a8c3cf0f39)) (q (w 0x6d447d45b187ca 0x172e1e787fc8b67 0x102a2eac3791015 0xedc47045ef9182) (w 0x2ac053462f8232 0x2ae0de80b6814f 0x18ce3e3891b0f25 0x1b62232c8e308c9))) (q (q (w 0x61c34146578312 0x1312330c6cd0f7a 0x148c33f86c7030a 0x148e14688d4898b) (w 0x1b1a341c5dd0605 0x23b43e0469f95be 0xec421f46558caa 0x2402a83b2887f)) (q (w 0x2204102874680ab 0x18dc36d860a840b 0x92c23385250b8a 0x54c4a782db0bf2) (w 0x1794222811f02aa 0x82426e85d70bba 0x1c84444833b06c2 0x128c18a411f8bca))))) (q (q (q (q (w 0x79c41885c71606 0x24e4395415583c2 0x962125c5e50413 0x99216dc1e9080a) (w 0x1fca18ac7250292 0x2e6c18a43b380e6 0xd4c487805b0372 0x7a61a181e90766)) (q (w 0x82e2cb83a50415 0x4116857d0a46 0x1824309861503ee 0x9a419b82070c0e) (w 0xa3440d871704ce 0x1cd40f487f30003 0x2c4c396824b05b6 0x1ae439c86db0d2a))) (q (q (w 0x17842f2847d0486 0x7a6428811f0bae 0x81e2e489c51605 0x12ec25480e70901) (w 0x25442bd85670be6 0x24e41c1872b0862 0x17042e3897f070a 0x8541068b030a7a)) (q (w 0x2b0413e820716aa 0x175c39c84b90a9e 0x145c39985110e5e 0x179423e8b130d06) (w 0x223c111800081cf 0x145c39980e70e6a 0x175c2f086830a22 0x1cb423e8b130db6)))) (q (q (q (w 0xce41b040e78bca 0x175c2f0828d0002 0x62f2872d0db6 0x2fac500820f0b3d) (w 0x2d542ab80010e6a 0xd4c12280e714b6 0x175c39c86830972 0x1794397847d1626)) (q (w 0x24e4067872a8003 0x179439785d70e72 0x42f28353121e 0x7a42f286b90d2a) (w 0x179438f8851023e 0x21fc21b84ae8003 0x168c581891f08e6 0x14120f4c73501cf))) (q (q (w 0xf9420642079102 0xa9c52f420f881e 0xe641e1840e845b 0x156c2d442438116) (w 0x9a62958b388497 0xdb219bc66310d9 0x194a1a1c2ab061a 0x7d434c86bd02fa)) (q (w 0x7d62ef846282fb 0x1cda0dec1bd0685 0x6e44924343834a 0xece4378b5e874b) (w 0x152202c5a308c9 0x2f242c7405583c2 0x8ae0e5822a888b 0xc5219bc009066d)))))) (q (q (q (q (q (w 0xdf42ea43158e5e 0x118e0c4880486fb 0x32232c1e70965 0x225a006c30d060e) (w 0x55656b891f02aa 0x75a233c81b0f99 0x2b8c245813b073a 0x2e52240c4550b16)) (q (w 0x102a259ca8f1536 0x266225cc7fd147e 0x1d8225dc3fb1512 0x14963b6875f1272) (w 0x1e1436384bb0cb5 0x24a43a344bb8f7e 0x2dcc5d1867e8a57 0x169c10c85a08acf))) (q (q (w 0x86655785830fea 0x5340a3803b02d5 0x51e5a081648077 0x162e35d8c010dad) (w 0x19722c7ca890985 0x2bb411e45c59866 0x116416485be8bab 0x17ce07487288593)) (q (w 0x1fc431982cf0f71 0x8dc3b542cf8f26 0xbee17d871e846f 0x2d64426890317ed) (w 0xfe2304cb6d16a2 0x2c5c5fb460b9032 0x2b9230acb51109a 0xa5c3244633865e)))) (q (q (q (w 0x162e2c586bd0da2 0x1d8231bc0f1175d 0x145c30446638c66 0x342304c5110fc6) (w 0xcec3ab468381e2 0x592361c8710d2e 0x9a42bc403b8076 0xf445d642698ae2)) (q (w 0x4f409d86e28ae3 0x1b4e4f485768af3 0x12f623888e30979 0x196a36cc2711799) (w 0x65c3518761032a 0x1d9c20a875a832b 0x1b9e1ea89ea832f 0x92a374c4150ea1))) (q (q (w 0x17241e6424b853a 0x142238dc2690e33 0x104c26f46558caa 0x8aa209c5050a12) (w 0x293a002c515000a 0x8ae1c688b1150a 0xc9a26fc1391051 0x26f4474442d885a)) (q (w 0x215424a885e8e4f 0x1d262a784bc8e6f 0x58a3aec2750489 0x2ca439447818182) (w 0x1e5e20c88848f2b 0x29d23cdc8d3039d 0x23d450e479d8016 0x2b5c1f7891e8f4b))))) (q (q (q (q (w 0xade1bf82b68f4f 0x1a261c188b10d11 0x14240fc5171779 0xcbc3fb405187c2) (w 0x278c10c43e18ed6 0x2d32420cbeb0433 0x20bc295484b8aa6 0x89c506482f86c6)) (q (w 0x19fc0cc867490a3 0x64435146698cd2 0x28443a9838290d7 0x21b622a857e8ea7) (w 0x2a8456b820d14c9 0x1be4b5806e90df 0x5da438c4d90de1 0x59a442c07901e6))) (q (q (w 0x3c02980e105d2 0x207620b881c912f 0x11442c084eb101d 0x1a9a2c0c37b0b86) (w 0x25a22e1c7e50676 0x96c1a443e787ce 0xf9e1f683e684b7 0x1d1c3e08af70f8d)) (q (w 0x12c62588be6901f 0x1aa460c0211145 0xfcc0b348e18d26 0x15da130c05f04c2) (w 0x132476c3d3146e 0x23641e38057146e 0x174c357404d80ee 0x23ee5f8850e80af)))) (q (q (q (w 0xe042a784651581 0x183a232c5ad168e 0x17a429780e708fa 0x17042b285f481cf) (w 0x29ec22085b90986 0x40c07385191626 0xc0c30d85e9060a 0x39e2b182f708ca)) (q (w 0x1b740fe857f04f5 0x130c39484550766 0x17d42fb856509a6 0x1ce441287e30bd6) (w 0xb0405c80bd01ce 0x1cd430c84650606 0xa5c17b86010c0e 0xae416a827d0526))) (q (q (w 0x1bec1af8221044a 0x1cb436d831f063a 0x2a9c12285630632 0x2f619782ef065e) (w 0x39e07d80f90c71 0x120409d813f14f5 0xd544f9413f95c6 0x14742dd429388aa)) (q (w 0xf841af42c194aa 0x15b2182c5d90ed6 0x14441aa8357115e 0xeec1ea87e90526) (w 0x3e4073813d09a2 0x179403d8455027e 0x1f5c3f185df0606 0x1c9c33240e78bb2)))))))) (q (q (q (q (q (q (q (w 0x6440cd88670d5e 0x1f5c2f2807b033e 0x1d40bb42938bb2 0x2cac40543e18256) (w 0x1f5c442863901aa 0x2042232c0f507c2 0x17405788210c12 0xe74016837d1016)) (q (w 0x11940b981290c72 0xf8424887d7039e 0x66435781a10cca 0x1f8c073885d10ce) (w 0x1dac149868b01ea 0x1ec0bc85d906a2 0x12062ef83030bca 0x1204261c0811075))) (q (q (w 0x217443381a10cca 0x1ec149868b01ea 0x1dac3eb87e30bca 0x2c82149c5d906a2) (w 0x2d440b984650e3a 0x217443383510ed6 0x1f5c07a84c3039e 0x1ec07387e30bb2)) (q (w 0x11962ef83030bca 0x18e2240ca5d0fd1 0x120440f8517116a 0xc0c590814b09b6) (w 0x17645a887e30bbe 0x286c25f414b8236 0x18e41ce848b088e 0x46c0a583e10252)))) (q (q (q (w 0x130c3c8846502ee 0x17641aa8b510fae 0x1ec07a885d10ce 0x39e3f180e70bca) (w 0xd543aa896516b1 0x1dac1ab82450cca 0x219c07385d906a2 0xa2c01b40e790ba)) (q (w 0x68c43386651642 0x1d5407381ab0352 0x1dac1ab824506aa 0x27ca01bc5d906a2) (w 0xc12073ca810912 0x1d54149803705fa 0xde2ec835506a2 0x1b520a5c2fd1111))) (q (q (w 0x1e920d1c5d9006e 0x6a622a813f02e2 0xd5c1228511124d 0xa4c1ab8bea8527) (w 0x2102149c0370ac6 0x145c50e83570e32 0x28a2182c7eb0fb6 0x20245628357073a)) (q (w 0x1efc294893888cb 0x80c1538a388903 0xa4c18284810aa6 0x153c232849d092a) (w 0x1ec2ef8303006e 0x6a2149c3fb0bca 0x1bea0d4c45510ee 0xc1613e875f1506))))) (q (q (q (q (w 0x154c10182a71679 0x6a43d487b9060a 0x119424e84950526 0x177c18180370a9e) (w 0x8b2149c5e500f6 0x8b62a785530406 0x8b43ad819f1271 0x19e40d487830f26)) (q (w 0x119424e84950f0a 0x2a4c50e41a98a9e 0x1e9c50e422d9492 0x6a60d48787060b) (w 0xa4c182c5a30609 0x1ec2f1822d0352 0xdc2ef83030bca 0x26544c68aa08353))) (q (q (w 0xa4e18c8358845b 0x145c14982031095 0xc0c0d483050a9e 0xa4e2f2807b0bbe) (w 0x153c1498afb0a75 0xa4e2f2807b060a 0xb742dd848304e5 0x21f411685c91606)) (q (w 0xa4c14e829b0542 0x1ec2a78305093a 0x9ce2ef83030bca 0x1dac5ac81890df5) (w 0x1b5415182a10cca 0x9f40d485d904e6 0x21941588b628527 0x6a436a8b5910a2)))) (q (q (q (w 0x9cc12287e904fa 0x17642ef83030a2e 0x21941588b9085bb 0xa4e14982dc87f7) (w 0x22bc16ecaaf10e5 0x11964e987d70442 0x2d642328a0d07f5 0x177c18185e500f6)) (q (w 0x176413986d50632 0x914149827d0352 0xbbc1978b5887f7 0x6245a8812708cb) (w 0x19944a6876b14f2 0xa8c14e829b0542 0x179403d829307f6 0x9cc36a85df0606))) (q (q (w 0xbba149c1a90bb2 0xd3c432429d865e 0x1b545a88127053a 0x9cc5ac81a90bb2) (w 0x28141a7823685df 0x1f5c2f2807b02f2 0x6a413982ef0bb2 0x27e452a85b885df)) (q (w 0x26e40dd886687f7 0x2d442ec84bf1436 0x20dc173448196b2 0x11641fd848106da) (w 0x1ec4238367088e 0xc642ef83030bca 0x1b545a881270526 0xb9e13985d90352)))))) (q (q (q (q (q (w 0x1b5409382370539 0x28121fdc5d90ed6 0x199434583fb037e 0x1dac197854d15ca) (w 0xbbc1228b5905ce 0x2d443eb85e500f6 0x6a42ec82730daa 0x28f40138712837f)) (q (w 0xe0a173ca8b151e 0x2ef426642ef841e 0x1ec0df845514f6 0xc642ef83030bca) (w 0x1fec51885a4837f 0x122c5eb83d90a66 0x133428b80c512be 0x169a1fdc4550992))) (q (q (w 0x2f5c1ec87fb1462 0x282428444818992 0x2c2c208842f10ce 0x122c07b84811182) (w 0xfec31c857f073a 0x179403d84550766 0xc0c28b85d90fae 0x286c28343fb8bbe)) (q (w 0x10bc40588671412 0x1ec20884210856 0x2e0c2ec87d70bca 0xfec2ef83030a2e) (w 0x6a41398293037e 0x2ab2240c5e500f6 0x199421e88671436 0xef436a84111332)))) (q (q (q (w 0x145c3f484810f22 0x2d442ec85df0606 0x6a414981bf07f6 0x1c0430a443d84e6) (w 0x145c2888481087a 0x6fc1fd85df0606 0x6a613981a90526 0x101c5e58a011489)) (q (w 0x10120dfc1cf072e 0x2dba0d4c1a90526 0x179403d8193093a 0x126427542738fc6) (w 0x1ef21fdc7cb0527 0x1ec2f18273092a 0x1ef221ec7e30bca 0x1a9c21e84950a0a))) (q (q (w 0x6a43f185e307f6 0xfee2f2807b09a6 0x91421ec8510ec5 0x6a42f1829b054e) (w 0x2d942e2429b84fa 0x75404280770d9a 0x1f9414d8acd058e 0x110461685190b7a)) (q (w 0x1ef420288e30682 0x156c50e83e7092a 0xfec0e784bd0bda 0x178c3e585df0606) (w 0x1f8c2f2807b0932 0x307436c41d58352 0x10141f981d5057e 0x238c24c8a1d148a))))) (q (q (q (q (w 0x1f8c2f187cb0632 0x1ec1fd81cf0352 0x7562ef83030bca 0x1b321f3c3e71439) (w 0x23dc205808512ee 0x22c41f386250456 0x7542238459089e 0x134c1fd8441039e)) (q (w 0x177c18185e500f6 0x6a43f185e30f96 0x1b34032824483ab 0x11040428087185a) (w 0x2e9c20585c5057e 0x10841e3804d146e 0x177c18185e500f6 0x178c0d487c90eee))) (q (q (w 0x1ec50e803503aa 0x1f8c2f187cb0bca 0x1f2c50e40358352 0x169c138823c80cb) (w 0xafc1e285830c96 0xab421e43e78842 0x9f413a8013048a 0xb1c2f685a9105a)) (q (w 0x189422c85bf0b6e 0x1f2c20389690816 0xde41bf87e50842 0x1941f38519185a) (w 0x1ec18c80350bc6 0x1f8c2ef83030bca 0x22433042758352 0x2a5422c85050c4a)))) (q (q (q (w 0x2b342e485b7093a 0x156c2d384d90536 0xf0c52383e90882 0x1ef43f287cb04ea) (w 0x14646168421092a 0xd42f1806507ce 0x179403d83190fc6 0xd60d485df0606)) (q (w 0x27cc2df80c70f39 0x19841a88c0a80cb 0x178c14dc7bd04eb 0xfee49c87bc855b) (w 0x10f60d485e30fca 0x146421e89930881 0x177c18182ad00ca 0x287424e80350632))) (q (q (w 0x179403d84950f96 0x178c0d487e303aa 0x115449c8440806b 0x177c18187e5006a) (w 0x179403d84950f7a 0x9d42f181a90fc6 0x1ec24a87bd093a 0x178c0d487e30bca)) (q (w 0xf244bc8ba6806b 0x1e2420a87cb143a 0x146401a87df0bc6 0xc643f1845500ca) (w 0x179403d85df0606 0x24fa032c5e30f7a 0x2e9c27586a704e6 0x126450e83c30fca))))))) (q (q (q (q (q (q (w 0x1ec3e587e300ca 0x1ef42ef83030bca 0x179403d84950bc6 0x125414d40658fc6) (w 0x1ec3f1849d0bc6 0x1f9424a83fb0bca 0x178c3f180650882 0x24b2032c5e500f6)) (q (w 0x125410341a981f2 0x179403d816d0346 0x75c22c81a883ab 0x149c5ca8089010a) (w 0x3e409e81d68353 0x115409f88f501f6 0x2954170413f8a4e 0xd0c32a42738596))) (q (q (w 0xd42dd85c901c2 0x9cc242849d092a 0x3ec0eb80590256 0x4fc0ea81cf01f2) (w 0x123c0d48527143a 0xc0c032816d0346 0xc642f2807b0bbe 0x9ce01a865481c3)) (q (w 0x9cc13ac1a507c1 0x287409f81d5092a 0x68c24781a90a4e 0x179403d806502da) (w 0x38607085df0606 0x17403c825f0c15 0xd40eb8273034a 0xf740e781d5092a)))) (q (q (q (w 0x145c24781a901c2 0x68c2938a1d027e 0x177c181806502da 0x182a12fc5e500f6) (w 0x59c06b834904ba 0x9cc0d2805d02c6 0x73c1a884950632 0x4a428b80e107ba)) (q (w 0x149c50e813f03aa 0x5b40d1848f0352 0x179403d825f00ca 0x16fa070c5df0606) (w 0x75622c81290f02 0x16e405681410595 0x2a042f688330046 0x27cc24185390a7e))) (q (q (w 0x79450e805d03aa 0x69424e84990632 0x177c18181cf040e 0x68c24a8065006a) (w 0xd442f2807b02da 0x23c20a0c35701c2 0x29ec09d887701f2 0x17b41e641d588aa)) (q (w 0x81e4f984830a72 0x50412fca930965 0x7542f1848f06ae 0x5b40d180e100ca) (w 0x1ec2ef83030632 0x17b450b41418bca 0x2abc11e891703c2 0x81c50e800f08b2))))) (q (q (q (q (w 0x50432a420791de 0x178c070835704be 0x123c24a8065006a 0x179403d816d0346) (w 0x1e1432087c681c3 0x123c2f1824504be 0x1ea43df80350f82 0xc0c18c806503aa)) (q (w 0x68c24a80e10bbe 0xd5c2f2807b02da 0x75653682448283 0x6a409f8a8906ae) (w 0xc0c3df81410a22 0x287424780650bbe 0x1ec24a80e10f76 0x3860b681a30bca))) (q (q (w 0x38428b8357040d 0x177c18185e500f6 0x5b40d180650632 0xe5c54982ee81c3) (w 0xd141a380128283 0x14cc063848a840f 0x17b411ec5b70b76 0x44e0d8811284e7)) (q (w 0xffc1dd83910991 0x7060e088fa8537 0xa156c41f1495 0x209c13582d70512) (w 0xe113831f0642 0x184c09281230bfd 0xa2414181f70006 0xe113826704d6)))) (q (q (q (w 0x19c2091cb070691 0x49624a868b0bb2 0x7120fbc37b0455 0x2b82115c2a111ca) (w 0x2b0c18142838546 0x135426b885a8513 0xb5e44b83428543 0x4ac1a18475112d)) (q (w 0x275428b82dc85c3 0x273450686850442 0x177c3438303051a 0x19ec5b78037006a) (w 0x14ac337832f0bca 0x1a04346835506ae 0x19fc5b5835b0ce2 0x83c02e89e085bb))) (q (q (w 0xe3449742ef8846 0x19ea1c6c8150706 0x19b21c8c6710bca 0x2a1c0bb845700f2) (w 0xc0a1f0c6810b1a 0x2b021fdc6e70bbe 0x1540568687043a 0x1a34428827d051a)) (q (w 0x14c1fd86850012 0xd5429583e100ea 0x4bc1ab866f0722 0x19a433882dd0cfa) (w 0x5e41ad8bbf16d6 0x2b8c0fa40558cfe 0x24007813701fa 0x8761a886710d02)))))) (q (q (q (q (q (w 0x2874245801b0b61 0x144c336886d073a 0x115434082930992 0x19c42ec868b03ea) (w 0x6e1a8821d16de 0x28220faca770605 0xd4433585670036 0x6e0bc80550cea)) (q (w 0x1c9210ec7990605 0x193a1adc64f00ce 0x62c3e2439189ee 0x1c7a1f0c6d50cca) (w 0x1ec2f2807d044e 0x2fac10181ec87f7 0x16fc181443d8a9e 0x12061a886b888eb))) (q (q (w 0x22720f2c1e50f95 0x2822268c34d0a2e 0xc0a26bc1791276 0x217428544db8f3a) (w 0x15433a451d82fe 0x1b8c0d0801480ab 0x154e42c873c8a4f 0x61632481850c89)) (q (w 0x6140cd81890cd5 0x6261798320830b 0x1b022adc8690605 0x159633c818706a2) (w 0xc0a2c6c5170e31 0xb14181445588aa 0xb1e1638302858b 0xc0a2d1c5c90605)))) (q (q (q (w 0x16ec18145a58b6e 0x145e28b83028b6f 0x7b22dcc82b0605 0x16d418141ed8b5a) (w 0x16be2d783028b6b 0xc0a227c44f0605 0x114c181445188a2 0x11762d6845c88a7)) (q (w 0xb4222cc4590605 0x16b416642d18b5a 0x16ee2e38302859b 0xc0a2dec8d30605) (w 0xd9c18145bf920a 0x171e4ed830286cf 0xc0a2e4c8090605 0x11b418145eb91a2))) (q (q (w 0x17de521830288db 0xc0a2ffc9d50605 0x27fc181460793ba 0x11862d684608c13) (w 0xc0a305c6f70605 0x173c181460f93be 0x184e42383028b9f 0xc0a30ac96b0605)) (q (w 0x29ec18145138a26 0xf361e683028c33 0xc0a30dc9bf0605 0x18ac181463994b6) (w 0x191652c83028c57 0xc0a324ca010605 0x167c181454b8a96 0x195650183028b3f))))) (q (q (q (q (w 0xc0a2c3c5ad0b0d 0x2b8c181466193e6 0x19b644f83028cd3 0xc0a337c8b70605) (w 0x1c34181467b92aa 0x116e22d83028d03 0xc0a353cae90605 0x2ef418146af976e)) (q (w 0xe062d683808d9b 0xc0a0e7c1cf0605 0x2e9c18146d997ae 0x191e32383028dcf) (w 0xc0a0e1c1c30605 0x80c18146f7958a 0xb0e16183028407 0x17320aac1550605))) (q (q (w 0x1e3c18145ad8b5a 0x1c0643083028b9b 0xc0a386c9f10605 0xb2418147198f36) (w 0x1c7659983028593 0xc0a38dc71b0605 0x207c18141bf837e 0x8f611e83028ed7)) (q (w 0xc0a037c06f0605 0xb0418141a98352 0x39e07383028583 0xc0a09fc13f0605) (w 0x9cc18145818b02 0x1e06436830284e7 0xc0a387c70f0605 0x13441814787940e)))) (q (q (q (w 0xc0e2c6830289a3 0x21d22c6c80f0ec1 0x15ec2fc47898362 0xcd44e3831e8bf3) (w 0x59a3c7c12109ba 0x16620a6c0bf029a 0x67c16e420b8416 0x16662ef873485bb)) (q (w 0x1aa635481810d9d 0x25ea3ccc5050e55 0x1254338872b0326 0x64e1ae8695093a) (w 0x12023cdc379170d 0x2bbc398479d8302 0x1eee1a887208f4b 0x11a423047cb8d72))) (q (q (w 0x6ac17e44618992 0x177403d41af835e 0xdb20c9c1930faf 0x12543eb47db802e) (w 0x1e643f2c5d30e72 0xc443ed47e989a6 0x61c0c686710e42 0x213c01780aa8fd7)) (q (w 0x193c0af83451426 0x62c3f586710e42 0x64c3f48187031a 0x238c35c87e50e56) (w 0x1e923f4c3810e5e 0x1ca23d2c07b0b0e 0x288c4e685af0992 0x181c2ab87330be2))))))))) (q (q (q (q (q (q (q (q (w 0xeb439287a50d26 0x238c1f7881507ca 0x1ec05587350822 0x1274251805d0436) (w 0xd3c195872f1416 0xbc39d83510d72 0x1a54188836d1426 0x5e41a886b90302)) (q (w 0x61c0cf87ca8157 0x2bc02980608437 0x1e7439543ad82ee 0x181c39844a38d2a) (w 0x1ae40bd83768f3b 0x128e251869506a2 0x11e61bf84790c5d 0x664395819106ed))) (q (q (w 0x66634a84a30e42 0x18416980170e41 0x1c821bbc1790232 0x55c42783ad05a6) (w 0x14c491837701b6 0x1cbc05780b500ba 0xb4a1bbc19902f2 0xdb436e8721110a)) (q (w 0x5e40ad815701aa 0x1ce20abc19900a6 0x202c505807b0bae 0x213a1d6c3f10e5e) (w 0xd0c03044a3868a 0x29c251872105a6 0x5e4397811911c6 0xd541a443438332)))) (q (q (q (w 0x238c0b347a584aa 0x20260cc81790e5e 0xe0c39983ef178d 0xd5c26c83af1142) (w 0x4ac09787290a6a 0xd5438f832f1012 0x1cd439082d30f4a 0x36c40a8821109e)) (q (w 0x273c395834301ba 0x1cbc1bb83ad015a 0xd0e0cc873b02f2 0xdde03a80790db9) (w 0x1ca422388710e65 0x1574373848b0b9e 0xec421f8a5306ba 0x8c0128021043e))) (q (q (w 0x1c94395873b0e5e 0x1c841b681991426 0x1f8a012c17905a6 0x228452087330d02) (w 0x114267872909b2 0x1ce401286dd0086 0x2ac195815d02b2 0xddc169872106da)) (q (w 0x35440a88210e6a 0xd0c051873b01ba 0x5e40cc89cf0e56 0x8436e40258e5e) (w 0x2cdc08c8041018a 0x5e439783ad004a 0x248a012c3430332 0x128c5d840a3874a))))) (q (q (q (q (w 0x5760cc8179016e 0x1ae439d835d0439 0x1c7c26687290156 0xdb40db832b02be) (w 0xb4c390815d0136 0x32406280a30e56 0x66439780610dba 0x5e408c8021004a)) (q (w 0x1fa438c40a38686 0x114020810102c6 0x3c03a805300ee 0x5e408c80210146) (w 0xb4a03bc3430332 0x213c39080a3939e 0x55a0aec1990e5e 0x1cbc05b805d1246))) (q (q (w 0x1dc012819902f2 0x66406d815c804b 0x1dc06a8377004a 0x5aa012c1990686) (w 0xc344278a130d5a 0x6640bc872f060e 0x20844654077822a 0x136a0abc0ad015e)) (q (w 0x1e240b181bf0102 0x55c1bb8129013a 0x1c8444882d306ae 0x1ce402e85d300ee) (w 0x125c248849d1016 0x43c0cc81790e5e 0x96a0aec025022a 0x5dc5d8809d05ca)))) (q (q (q (w 0x45408783550252 0x6640bc872f0146 0x12d2051c721004a 0x2dc0b5821505ca) (w 0x33c21984f11122 0xdfc0cc81790e5e 0x238c12a80a6821f 0xddc05680af02ae)) (q (w 0x28c08782d306ae 0x6640bc872f06fe 0xc4c3908025022a 0x1cbc384815d0e5e) (w 0x1da051c15d0332 0x6640518a6100b6 0x9541a44025804a 0x1b741e583f880ef))) (q (q (w 0x37406a825d0706 0x13640b181670e52 0x1cec0bc872f09a6 0x73c0b140a38332) (w 0x3d41bb866901aa 0x284c520872105a6 0x1cec0bc872f0656 0x10c13040a78332)) (q (w 0x37406a83830dba 0x6640bc872f02c2 0x18bc0538a508087 0x3540408163014f) (w 0xc5c169837701de 0x28c0218a130e42 0x6640bc872f03ce 0x29a021c7390e56)))))) (q (q (q (q (q (w 0xb4c1bb808101de 0xb941a284d30e42 0x12d406d8bb102c6 0x6640bc872f0086) (w 0x45c1b640438e72 0x193416987211426 0xc40cc81790086 0x27c050802f005a)) (q (w 0x1cd2021c0250132 0x220c2d38733180a 0x1bc439940a384ba 0x1174223855f0c0e) (w 0x1274068840507e6 0x8c416f862f08f2 0x1ca405184b50616 0x58c26984eb0f86))) (q (q (w 0x1bfc43187251762 0x20432680ef01aa 0xb4c1bb807f00ea 0x1cac02180ab0e42) (w 0xc40cc81790e5e 0x284031802f005a 0x273c0128099013e 0x662021c1990e5e)) (q (w 0x5da03fc72f139e 0x1c84169864d021a 0xb40cc81791426 0x1fc0218025005e) (w 0x41c57980608133 0x6640bc864d02ee 0x2640218025005a 0x1c8408587da80c3)))) (q (q (q (w 0x5e403f806105a6 0x1fa2050c0250132 0x20da051c17900c2 0x17ac2db81310196) (w 0x2cc1f6838308ee 0x5e43978a61054a 0x11e425640a78332 0x58439780cd014e)) (q (w 0x1a42053c1790332 0x73c2488383102a 0x10c01680a3014e 0x5e439586b90fd6) (w 0x18416987210132 0x1cbc0cc84eb00fe 0xb605080250062 0x17402d8a610c5d))) (q (q (w 0x6640bc872f005a 0x1fc03082d30e42 0x213c1b6402d8142 0x6640bc80db0222) (w 0x294530836c8087 0x10c016816b00b6 0x26403082d30e42 0x6640bc802500fe)) (q (w 0x1ccc2a0859e804b 0x2bbc4c5859b0e62 0x1c94208828f00f6 0x16cc39a87e5092e) (w 0x1cac11f81c10a1e 0xd4435c818b121e 0x5e4397834f0dfe 0x9432781990e76))))) (q (q (q (q (w 0x1ccc2a1879c805b 0xfbc39c88d50b36 0x1fec2548411052e 0x1cd43f289230942) (w 0x684395823f0a1e 0x5e4397802d0e42 0x9432781990e76 0x68404a872a805b)) (q (w 0x193c0cc872f0e42 0x1202021c02d004a 0x10c04a872b0316 0x193c0cc872f005a) (w 0x33c4124025804a 0x664016c72f0e4e 0x60c0cd87ca8087 0x9433880430c9e))) (q (q (w 0x10c10d872a8087 0x13a021c0250ce2 0x1bfa027c9830376 0x1cd2030c3531002) (w 0xd8c13e82971706 0x107c5258849171a 0x13c39082fd11d2 0x1cbc41287e30c7e)) (q (w 0x13e016864f0086 0xd5c39a881b0dfd 0x10c39781a7140a 0x24c37385f280ff) (w 0x169c08283e90b06 0xd8c39a827d0862 0x1fc35c835b08c6 0x193c021872105fa)))) (q (q (q (w 0x1f940278671005a 0x2094397898311d2 0x112c240407f81ca 0x173c37387330e52) (w 0x143c50284110ff6 0x193c245807f0376 0x1f940278725005a 0x124c39789830fc6)) (q (w 0x1cca03fc825091a 0x173c37f88c900d2 0x281438f872106ae 0x1cbc0d3835506a2) (w 0x173c07440698c9e 0x1f8c3f284110862 0x2094249872f11d2 0x173c20c80e88127))) (q (q (w 0x256392872f0e6a 0xef43f680610e3d 0x18639280430e66 0x21ec2d3826f1455) (w 0x145c1448583155e 0x1c8417e809500c2 0xd6c049850f0376 0x1f8c027802d0c9e)) (q (w 0x124c397898311d2 0x1fc22a8729088e 0x1ae2030c8250fca 0x1c94016806100d2) (w 0x260c3f187e5009e 0x18641284930e5e 0xef403083850805 0x5da034c04f0e4a))))))) (q (q (q (q (q (q (w 0x19c35c81a70c9a 0xecc36e407f80c6 0x1ccc03487290a26 0x120c39789830fca) (w 0x1841ce848700fe 0x13c39288250fc6 0x120c2e3802d0c9e 0x20943f1848d00c2)) (q (w 0x1bfa030c7e50e5e 0xe040e740699126 0x2174030407f904a 0x1c7c53e87ba8127) (w 0xfea04ac043025a 0xd2437f88db1106 0xd541ab82e90e42 0x2540b1816706a2))) (q (q (w 0xfc418a87350e76 0x127c47187fb0862 0xb4327849511e6 0x1cbc0d3809304ca) (w 0x25458a86b8812b 0x26639a802d0c9e 0x1cea050c5451861 0x1cbc05087210132)) (q (w 0x10c37d40998e3e 0xb4327873b052e 0x1bfc00187328147 0x1cb42ab81f90b3e) (w 0xe39887230db6 0xc2425a805f1395 0xe2c0018a130fb6 0x1ec5d08401070a)))) (q (q (q (w 0x129424a88f3093e 0x193c3f2872f0952 0xd6c05187210376 0x1c9404a86b9005a) (w 0x12fc23f899a8007 0x1ca40e7812700f6 0x106400184d309d2 0x1ae439a80990e4a)) (q (w 0x193c38f87e5012a 0x27143904003805a 0x12d42d182031606 0x14f4565827d041a) (w 0x1cc4584849f05b6 0x10c39783850712 0x1e9a02fc07b0b26 0x1cec589832f1152))) (q (q (w 0x1c84021872f11e6 0x13fa04cc0030e3e 0x127c2a78acb0406 0x1f94397809911c2) (w 0x2a8a001c4950006 0x13e397804f036a 0x2094001849700c1 0x155c38d40038006)) (q (w 0x1cc41dd85c90a2e 0x10045d083ff070a 0x19c20c844b0e66 0x125424f807b062a) (w 0x25435c87350126 0x137c394802d0c9e 0x19e3f280030e5e 0x1cbc45d872f07c5))))) (q (q (q (q (w 0x18642e806100ce 0x288419e80010e51 0xc0417f83bb048e 0x200430e82870a9a) (w 0x1b6c39683530dfe 0x1c840018319029e 0x193c02186710376 0x17c03d8061036a)) (q (w 0xb43f28093092a 0x143439280950d72 0x16bc518405f80c2 0x25445f58b030e52) (w 0x1cec17b8b130002 0xa2c03d82b706c6 0xd4c37f849511e6 0x1cbc049805f0856))) (q (q (w 0xc18c80950086 0x1c84016864f0fca 0x1cca02fc0610376 0x82c394857d056a) (w 0x1d0c39d82470002 0xb6425283530dfe 0x1b6c1b083630bc2 0x25435c80430e5e)) (q (w 0x1cd414b80030632 0x193c03081bb0e42 0x17c02785e9005a 0x13e027849500f6) (w 0x24a033c6b51441 0x439d4093892a 0xc6402180670e52 0x1ae41ad81bb0006)))) (q (q (q (w 0x1cd402787250832 0x1ec016864f00be 0x143403080950126 0x1254589402d80c2) (w 0x2d8202fc7e3009f 0x275c4e84061806a 0xc1c186801080cf 0x24e07b86ec8023)) (q (w 0x29c204ac3b7015d 0x67c435409981f2 0x28c36587608147 0x2dcc36340a380aa) (w 0x1a840c087a8814f 0x1b3406386688157 0xd9a063c61903ea 0x3363098455092a))) (q (q (w 0x31c0fa82c30ca9 0x3343cc40e58e5e 0x33607284d30086 0x1cec39a84e31429) (w 0x10c27e84b712a2 0xd340a5872081cb 0x1cac24a873b0086 0xe7424580f701ca)) (q (w 0xf241f287250a32 0xde41bf8a310786 0x2b7434a86e7019a 0x206444340e588aa) (w 0x25ea074c51707b2 0x115456e86950086 0x1cbc07288e90e56 0xf2450e87e281cb)))))) (q (q (q (q (q (w 0x122c1ce851901df 0x1b9c06684550e5e 0x1cbc14480ee820b 0x41401488df0dce) (w 0x254438a40ef88aa 0x221c518879b0e4a 0x1044077851901d2 0xfd4016872b0a12)) (q (w 0x39408280f701f6 0x334021800b0f02 0x17a430640e588aa 0xbf445f40e988fa) (w 0x3a44fb872b092e 0xd3c2d087210e6a 0x1b403886ff000e 0x100c2978533077e))) (q (q (w 0x28c41e187250742 0xea423987fb0706 0x122c34a85b7070a 0x144c065871f0d72) (w 0x2e422d813b018a 0xeec02480e50dba 0x1c8c36d86e7099a 0x33422a872f0086)) (q (w 0x1cbc47c8798800f 0x1e00384d30086 0x1cbc2b8899d0db9 0x64c276837912d2) (w 0x2fac1c0406d8786 0x1ea038c1ed0e6a 0x1cbc2ee8381143a 0x31403680de818b)))) (q (q (q (w 0x104439d89390e52 0x20644a8406d8a12 0x10c39a80710b06 0xd7406287e50e56) (w 0x1cac021806d168e 0x10c49c406d8fca 0xa8c3d340718e52 0x105c39a864f019b)) (q (w 0x1cea06fc725082a 0x1cac072c0431272 0x1d2c06f40e98fca 0x1b43eb85090822) (w 0x1f943958043018a 0xd740748729168e 0x31616f82cc80db 0x1e0c3c289390f25))) (q (q (w 0x3a649c87f081bf 0x1b8a077cbc10dc5 0x5600a86ed0342 0x1b82082ca1b0f89) (w 0x1db2083c13b027a 0x2232085c6c311ba 0x177c397410d824e 0x1c0421c8b18821f)) (q (w 0x792087c10f03d6 0x43c1a9872f0bc6 0x4b630f86ec821f 0x43c0fb88171775) (w 0x52e19687168263 0x7b448a84510705 0x14fc45c88c1041e 0x58a010c10f0042))))) (q (q (q (q (w 0x1cf201fc03f0092 0x2c4a024c10b0d86 0x40401480270042 0x8606489710192) (w 0x19ca085c1b302c5 0x1d320a7c6bb030e 0x1214010415780ca 0x43c23481488043)) (q (w 0x143c272897082bb 0x32407f81ab094e 0x224451415f821e 0x574010848502be) (w 0x57e2f2872a82bb 0x177c395418b82ba 0x119c3e08131089e 0x62c03d84890132))) (q (q (w 0x1cac3b0867f05f2 0x224263815d0042 0x32407f80290042 0x3fe0108351090a) (w 0x25c1e885e50db9 0x3fc07a80f300f6 0xe9a04bc0210192 0x43c010817102ea)) (q (w 0x252420540f3812e 0x1cec36e84d9010a 0x1ec55c85e50e56 0x8406484890052) (w 0xa6079809702ba 0x25c0148175081d 0x113c25940298042 0x17942f185730c4a)))) (q (q (q (w 0x3241ab81d70bbe 0x43c01480430042 0x3262f2807a812f 0x3ec01480f38086) (w 0xfa04bc0970042 0x10a41c688f708de 0x83c1a8819d0146 0x2a74244840f081a)) (q (w 0x214014817902ba 0xfe0878021012e 0x8401f80f50191 0x204a010c0290086) (w 0xa608784870922 0x1cac394893d0e75 0x2d1c160403f8086 0x42c59b833f1092))) (q (q (w 0x1641e381b302c2 0x1040144097821e 0x42424e880b012e 0x2407e81010042) (w 0x27e42db4097821e 0xe040e7803b14aa 0x12740d98135026e 0x127403f40ff8922)) (q (w 0x1640d988750216 0x42407f810f1016 0x2407e8101090a 0x43c3934059812e) (w 0x3fe087880a812f 0x40650c810f0431 0x1cea084c2a7144d 0x4c6395810b95b6)))))))) (q (q (q (q (q (q (w 0x52209ac10f0705 0x43c4744149821e 0x5c6087843682bb 0x23ca0c5c10f1025) (w 0x43c2e34193821e 0x4e08780128333 0x28720cdc10f1499 0x43c50241ab821e)) (q (w 0x6d608789fc8367 0x13aa0dbc10f11c5 0x43c50541bb821e 0x79608785ce8383) (w 0x1c4a0f5c10f150d 0x43c41d41f7821e 0x856087870283f3 0x95a10cc10f074d))) (q (q (w 0x43c322421b821e 0x8c60878432843f 0x22c211fc10f0c41 0x43c5654255821e) (w 0x96e087866884af 0x2e52130c10f14ad 0x43c51a4265821e 0xa3e0878bba84df)) (q (w 0x2e3214bc10f1789 0x43c58642a7821e 0xb060878594856b 0x2082161c10f09c9) (w 0x43c35642cd821e 0x6b608781ac85a7 0xd0216dc10f0c8d 0x43c0e142e5821e)))) (q (q (q (w 0xc4e08788148387 0x272117c10f045d 0x43c2a8409d821e 0x33e08780ce862b) (w 0x20a218bc10f0965 0x43c25c433d821e 0x36087800c8683 0x12f21a1c10f0d11)) (q (w 0x43c3da435b821e 0xd9e087842c86bb 0x211215bc10f056d 0x43c0df4377821e) (w 0xe0e0878748837f 0xb9a037c10f00dd 0x43c11642e7821e 0x81e0878206845b))) (q (q (w 0x16021c4c10f0985 0x43c3a9438b821e 0xe9608783e28743 0xa4a1d3c10f08d5) (w 0x43c45d4293821e 0xeb608787868753 0x42050c10f0141 0x43c1c64011821e)) (q (w 0x31e08780c6871b 0x1112087c10f11f1 0x24743bf43b187da 0x19da1dbc37506e2) (w 0x22f4459877d093a 0x212a1ecc5e50ee2 0xf8e5f58ad7087a 0x1d641f185d90ef9))))) (q (q (q (q (w 0x98c462877707b2 0x14dc1db877b0af6 0xdc40ea43b78ac6 0xd341a7873f06ea) (w 0xd4c01a873e83ab 0xfd624a877487b3 0x9f403983b7031a 0x1dc41aa83050d7e)) (q (w 0x17642f2873f0efa 0xf641228759006a 0x6aa0eac1d50ede 0x1df43b883b79492) (w 0x7541ffc5d90bca 0x6ec099816483ab 0x100e2f287708803 0x101628b8a1900dd))) (q (q (w 0x1fb2147ca11051d 0xa1a1b9c37306e2 0xa3a207c37106de 0x1dba147c3cf072e) (w 0xf6438283ff081e 0xf641aa86be87b3 0x1dcc2a3869a87ff 0x32c2f585bf02d2)) (q (w 0x1dfc09a82cb0182 0x93c12881010a96 0x19c437889d03ce 0x1cfc28b83710ab6) (w 0x7543bc835707fe 0x1ba033c3d90d7e 0x7543bc80670b06 0xdcc35f40678bbe)))) (q (q (q (w 0x178c3bb40c18e7e 0x7562dd813482d3 0x2472033c06702d1 0x19c3bd837506e2) (w 0x7ec14442518efe 0x8cc0e98261073a 0xb2409a8aaf0476 0x1dc431c85ff0bee)) (q (w 0x145c2ec85e50efa 0x9442ef81690ef2 0x8ce536877882d3 0x1c1420783510d7d) (w 0x1cfc428877e84a3 0x1dec382828d02d2 0x884557426180ce 0x1dfc2fb8a0d026a))) (q (q (w 0x9843bc85ff0a2e 0x1df41288759051a 0x1dec0ab85df0bb2 0x5a439f870500ce) (w 0x145c11942518806 0x1df43b8848f04be 0x178c2ef85d90bca 0x1c141ba837102ae)) (q (w 0x9443b781690e7e 0x145c309831682d3 0x946156815c8467 0x5a41a983570181) (w 0x97e4be88f48183 0x24b40d5849d0486 0x90c1fe876e8487 0x1dec1b8836f06ae)))))) (q (q (q (q (q (w 0x178c3bb816900ce 0x1dcc22a85d90efa 0x177c2f287710182 0x145c1a980c680cf) (w 0x1dc403383f48183 0x19e2ec85e50efa 0x21220b4c4050759 0x12340c54243836e)) (q (w 0x19c3914261872e 0x5242dd839480cf 0x2abc2c283d7110e 0xc8c10d82690ab6) (w 0x169423a866105c6 0x2c00485c90426 0x52614485171536 0x2d645a889c91641))) (q (q (w 0xacc1aa81b90c7a 0x169c126836b0cda 0x2abc21881b3046a 0x73c324813503ca) (w 0x111c30a845f04c2 0x2a6c2e482130292 0xa240fe800b0a2e 0x6e62f683cc8293)) (q (w 0x5262e485170292 0x9dc11acaaf00dd 0x52428b8a810512 0x936229870c8293) (w 0x190a11ac5170469 0xf1409a42ad8906 0x17b42cf42b3871e 0xab42d28199092a)))) (q (q (q (w 0xde4156c1490a2e 0x52428b82b312ae 0xace28b86130c0e 0xb2c28b81e3142d) (w 0xab630a82ac85c7 0x95c106826d142d 0xde44fa83ab0c36 0xacc2b781490a2e)) (q (w 0x912106c615046a 0x8840f7827904d6 0x834156834100c6 0x185411a82b30ade) (w 0x78c2ab85d083df 0x95c16d883c84af 0xe5c0f7860b0a76 0x83409a82ad1432))) (q (q (w 0x8d415982530c2a 0x169a0a4c5170292 0x2fd457e41ef859a 0x4d2106c9c1079e) (w 0x115c0f542358792 0x133c4ce814484a7 0x95e2178a68828b 0x19d432981830d79)) (q (w 0x16ec2574185830a 0x9e6489815c84db 0x60c3e380970ccd 0x60e36b86b1030e) (w 0x2d4428284d916b1 0x42426842ad90ce 0x28ac2d341098b06 0x42415681790b62))))) (q (q (w 0x7942c186070fea 0x6e40a48517155e 0x122c00e81fb08aa 0x1bc13285c90512) (w 0x2a6c27a86490c2a 0x66200ec517073a 0x42628b84590c26 0x666165856105c5)) (q (w 0x6642a581e316a5 0x1bc1bc8aaf0472 0x74084851f0a2e 0x160c28f83e9171e) (w 0x74084806f0a2e 0x4240e9804b0c0e 0x145c0378aaf003a 0x97)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,58034269075629479643529248),(1,123707541659702),(2,18943649122957368540276134029824450600),(3,120410952581174),(6,869296444452053127),(8,869296444452053131),(9,98967590600851),(10,67706930105748257946779681),(11,12953460790),(12,70427603630808318149271692),(13,8265127751547974066200),(14,8671010164364979265650),(16,14161666199),(18,10268098593),(20,968387729607024782),(21,1085481322133446801),(22,15100780598),(26,16173719607),(27,16644300855),(29,4462669911486872350414054800654482),(30,1040418382992457758),(31,123159932698678),(33,442401),(36,105565599793213),(37,9150643533480392310898),(38,936862535705043083),(39,16711991521),(40,9887873682463994781706),(42,1008911879848075288),(43,136349911769116),(44,7121154867514808877195),(47,1884385),(48,136355616604215),(50,15435522103),(51,67),(52,3624255518),(53,14362820694),(54,942134),(55,129208120082546),(56,119855156830262),(59,864795044787683505),(61,1753174),(62,15705227370),(63,136354274689230),(71,1013430876397363345),(73,67707778687504694805348448),(74,7674750846158937112716),(75,123709487816849),(76,8265109706363072757856),(78,63172277740117775260721295),(80,1121520016166494365),(81,1008911880117485601),(83,8264852999535111446558),(85,8265123215508592926751),(88,1008911880251637793),(94,37782879758955349073412113),(95,8117414157133615882380),(96,8671010166568364925042),(98,103916332540019),(99,1017933926738903154),(100,1753143),(102,9187564043224904753297),(103,136904298438801),(105,932325396946477086),(111,1008926177123483680),(112,87415134281760),(113,121508719665298),(114,6510305334),(115,4685796232327918636607165634232434),(116,1080925489730379808),(117,9187564039927309656240),(118,1053944571010342955),(119,58034195383254618657792033),(121,1753121),(127,14430077081),(128,1085496717980836020),(130,1117015867520909405),(131,8080511661237051899962),(133,119853277429792),(134,4243160997508596293663),(135,123709890978007),(137,544756487922148345432622899340),(143,58034269075629479643316253),(145,75264524642091273853288628),(146,123709487775768),(150,67706930159792552986853409),(152,123159932485664),(154,14228750536),(159,69823841890960828628459634),(160,69823399137573463825432678),(162,66499000662538279307149450),(163,544751652587908354480348020884),(164,1058472921126355058),(165,4169256927072885145629),(166,4462669911486872350414054800588938),(167,6862900447730471485473),(170,616566985978867821882461266034),(171,15436562487),(174,15101255884),(175,15033172055),(180,8892389116448727548018),(184,132506252378321),(190,864778000343892001),(191,1008911880251736097),(193,968360789625020441),(194,864778000075456545),(196,265742617403514906),(197,116562125701262),(201,16711950540),(202,1008911880117420065),(203,8855365002463449587776),(205,9187564044874642219212),(206,1008911879848984609),(209,16643448862),(212,69823841872944780985753714),(213,16711868620),(214,1013430876665798801),(215,1117016413451837497),(217,1085491220020125856),(218,1085491220020101280),(219,1810641),(220,1121525515469734002),(221,121510733349021),(222,869298093518168209),(223,8523391177432659263602),(224,16711778457),(225,70730462473201303516487794),(230,2312459644815663473045342135771150),(231,995415378846400626),(232,91819019944070),(233,94018043199622),(234,1121531011081502834),(235,124804368777350),(236,14905419600110310195234),(237,92918531571846),(238,95117554827398),(239,99515601338502),(244,616563962926237344380952117302),(245,986406529988247702),(246,15705333875),(247,1085497266796888209),(250,1017933926738837618),(251,968387729405624455),(252,1040449725315334286),(255,95668787273862),(256,126455112851590),(257,1121523863517569138),(258,70730425570698809547391072),(259,869298643206906003),(260,1008875042115076128),(261,2434168959531839468935591106019362),(262,8855495625552529318023),(263,113813212414094),(266,986403230916870298),(268,986402131404865678),(269,98968060395688),(270,37783138157505163148353567),(271,8671010163818982113394),(277,40047212626786383767648961849900335248),(278,9187564043223227007144),(279,8523382166934332252302),(280,123709286916241),(281,8671010164368804790386),(282,1058466323184050376),(283,9150593972440189042721),(286,73753072219680453824766066),(287,1013431426891784399),(288,1058470171138973835),(289,1040453024387555530),(290,1425454),(292,2312459644815663563120083932143647),(293,1121528812326477993),(294,1121520566324584562),(296,1058469621920293062),(297,986406526230118547),(298,132505379938511),(299,1085485721588998279),(300,1121528813870252205),(301,986406526230118514),(303,66196437179736700558172294),(304,1040455223410811022),(308,1058470170803470504),(310,75264672184530761503932530),(311,986399382491603098),(312,71335294263840300300902575),(313,75264229494198740293148786),(314,716158662482206859),(316,1013430876867403921),(320,92369178402950),(321,1085495067438080145),(323,355825057190502431),(324,1058472919313989746),(327,8892389116448727556303),(329,1121517817948725405),(331,1121520016971915467),(332,5903674262249538740366),(333,66196436693305054948753422),(334,4611978784842451255322),(336,117269494288334069109948482),(339,1013430327111704779),(340,8892168412026620747834),(342,136354476015648),(346,1085466478256726161),(347,9187564045424532250829),(349,562982392705753130),(350,914274159763513375),(351,1085496716705767594),(352,8892375602350840471697),(353,123709890977992),(354,102816485367922),(355,99517816004722),(356,1017931725836279922),(357,102266662445202),(358,132505379938449),(359,72544183262030423676387342),(360,102266595065971),(361,8154253602084701175944),(363,4462655047742924050855373231497355),(365,616562451916671906465533198450),(366,8264825945497660825633),(368,66496823753066854281781387),(370,121509995208846),(371,8523413693780991525032),(375,62569475050789542951002254),(376,34155069282441135797829663),(378,1085491220019667089),(381,1116998273186873401),(382,136352327991353),(385,1121525515335147634),(386,1121528813870309552),(393,116562259992721),(394,1058470171944542347),(395,8523413693781327339694),(397,1022428724232855659),(403,1013423729169260689),(408,1013430876330533009),(411,7674777888649368551563),(414,1013430323420307610),(416,1067469673812541582),(417,9187564032779678744752),(429,132506722214088),(430,1121528814138876129),(435,8301967174510170022033),(436,282280555275775397087943393298),(443,1085496717511106767),(446,14430052505),(448,2031731),(449,1121528813870358728),(451,68725986828317),(452,8523364149783822516369),(453,4766908538978287230469930816168050),(454,7933054828629254725777),(456,648580475258322976),(457,436884901674221593),(463,8302021236950171861131),(464,129207314800844),(466,1121528813467697312),(467,123709756219537),(468,9187564039927443488925),(472,1085496168627806413),(473,1053963273782313099),(475,1121528813870309583),(476,1080969473349263407),(479,927828388281180175),(480,1121528814071316649),(486,1121530463406276722),(493,70730204160228680669446282),(496,9150593953747551846433),(497,75264524664632364552954030),(499,8892389103253648261258),(509,1053959973031501867),(512,66196068168295132548989075),(514,1085496718316396658),(521,123315045737123897561071648),(530,1085491219147604166),(531,1085496168560582857),(541,1085494517279613073),(542,75264524655623513480536238),(544,15436824666),(545,1080987069898670224),(548,4612203982418153299997),(551,118211795902578),(552,120410819158130),(553,117112149532786),(554,120410953375858),(556,118211661160562),(557,990912327095312498),(560,990912328907702387),(562,9149877826975000952858),(566,124259109585010),(570,124258908258418),(573,7121294485151041167390),(576,12952453150),(597,8117526762517664342156),(600,5050916749138848424991060429242575),(602,98967590600758),(605,579423646275164632418259566672),(610,1008911880251703329),(619,596754805902741702082668199969),(621,8486470661086043594866),(624,122408351372412926619615298),(627,562982392370028573),(631,8855491110949664440362),(635,62128916791313),(636,1080947480969355321),(641,1008893188419584033),(645,864778000343957537),(649,990912325082046578),(650,282280554095039643588122443794),(651,129208120270962),(652,15705358563),(653,124807925784691),(654,105563720744993),(655,1080993112984207494),(656,644071375254192175),(657,4612194984014522097711),(658,1008926176183844896),(659,58033826439365945212018721),(660,8634085138375918829601),(661,8265006138415116664865),(662,53331615801361),(675,562999986166915101),(676,837768498281513018),(678,292766964282286097),(681,72544183234994530919088192),(685,1062978720179241074),(687,1080992019110232232),(690,7600927836665811681313),(691,8264852999535111446559),(693,8744238626131537256495),(697,14362001441),(700,8080538682834816122944),(703,118211594018951),(707,1121523313761656947),(708,9187564032779745624237),(709,72542633564358456723636254),(710,72543814183016161840848928),(711,554663031657559856755958759450),(712,131957301805228),(716,16107069552),(719,71032952232058840738758770),(721,136905640812658),(725,117570471193471488694116358),(726,16645005427),(730,124808731189362),(731,134154512908402),(732,842271545871089778),(733,136905641074802),(734,986406529451376754),(735,1017933926604423282),(737,1035913683047817277),(738,15436218384),(740,1058473471284658290),(741,1058466322848489614),(742,53801811172329814988398618),(746,6862999541770848927915),(755,14352107383980324208694),(759,7674777890839935180842),(763,1121520566459342962),(764,130300517253180),(765,1085495068646301872),(766,8486466158039661658246),(768,14315123789751604543522),(769,15089887040847405711394),(770,3318029),(772,73752592550288586625744955),(775,986399381619105906),(776,990912328437547147),(779,9187347845151808798750),(785,222109000056931),(786,1035908187906162790),(787,1040455772629491847),(788,1080977166776803382),(789,68312389324379838768627766),(790,1080944184179867760),(792,1080992568462647392),(793,4611978784842451247129),(794,702641815480746012),(795,64986551913254707258335368),(796,1121520564580032626),(797,1053922586415644778),(798,1058472916629209118),(799,16644694215),(800,37783101309053013278023727),(805,1085496716772851885),(811,508942496047554577),(816,1017928976990093426),(817,554655170651310261786093281305),(823,8338910223695174844530),(829,53801811172330366824841242),(832,1058472919582457970),(833,64987511238522682488291475),(841,1884247),(846,8855491120847081283680),(847,1008926173902381086),(850,810742502202245148),(851,9187537021625127215218),(852,8633787881006215995425),(855,1116972981198831730),(859,15771877406),(873,71335294236808805858263178),(876,8634067138824910782578),(878,80273610948662),(879,136904298676310),(880,837749804301860922),(881,864771402066083904),(882,927821796849270862),(883,990912328974811250),(884,8855274878243026100282),(885,981864992377716826),(886,1008886590141939808),(887,7822338331537795268742),(889,132505983885488),(891,1058473471284396146),(893,562985691509030944),(894,98967590600828),(899,136349642924089),(901,1581102),(902,1121520566325100658),(903,121510330515570),(904,579421832554398342737652990090),(907,508942496047685664),(909,9187537018878160076914),(910,37783138157505163483897887),(923,15100788766),(929,508932599234945041),(933,8523382168583667310797),(934,15436562490),(942,11879440430),(946,9187564044875917402320),(948,78620383592518),(949,1058472916428152946),(960,986406525491798130),(967,563008783400787997),(970,981886976972283931),(971,508966136822898705),(972,123151476768800),(973,136354475909272),(977,129206173704365),(979,1121528813870227632),(982,8855364983771751915550),(983,950310105017442335),(984,7932964730244871307328),(998,1302574),(1000,869293696008462448),(1001,4243043903368260198426),(1007,16108011632),(1008,510079659085119510680716787846),(1009,2031846),(1010,15100436534),(1014,409872651033993247),(1017,1531950),(1020,106115288629401),(1022,113813011112078),(1023,216198623455862801),(1025,1058459725644046478),(1026,508942495779127313),(1027,8264979067335235330075),(1030,53331683188767),(1036,14026547232),(1037,508942495779250208),(1038,53331615752209),(1041,2031703),(1042,2031830),(1047,554655172902065276642346336304),(1048,1121528812594897041),(1050,481935193411280922),(1052,562985691509096480),(1055,12952387614),(1057,80273610948732),(1060,1040449725382910154),(1062,16644685902),(1064,37782879758955350617096239),(1065,14362869824),(1066,14362591262),(1067,1753212),(1070,1843353),(1071,16644292638),(1074,16644571200),(1075,16644833376),(1084,8670987641972487217325),(1087,16174882992),(1088,123159933321309),(1092,562985691307573277),(1093,4612167936026263920666),(1094,517946946456313882),(1095,563012083009732650),(1098,1044962121035858055),(1100,563009333223710749),(1101,481917598876090382),(1102,8707921672960638042284),(1104,563012083009683516),(1106,134698563895356),(1107,8265127720761850642528),(1109,97311141593120),(1110,1085496717980688557),(1111,9150639005139001606187),(1113,292764215570325529),(1116,1058466322848465038),(1120,114363102060679),(1121,15436333086),(1122,463901001410535438),(1123,1040445877024596103),(1126,8892393607393635139616),(1127,1085497266461343889),(1130,563012083009585200),(1131,1040449725315760270),(1132,114363102093451),(1133,355820107844632593),(1139,968388282987135177),(1141,8486470663288824971407),(1142,1062978718636040331),(1146,120410617782426),(1151,563009333156601885),(1152,13826056343),(1156,1013430326775750810),(1157,118211594494102),(1158,648548036309671951),(1160,14831853600),(1164,270248416054075421),(1166,563012083009732682),(1167,1121528813870252208),(1168,414381198463688735),(1173,53331615809553),(1174,1040449725517127830),(1175,936862535235395729),(1176,4612230989720387510304),(1179,70730683825120790760251596),(1180,68725987041312),(1182,563003285842821152),(1183,68725986557981),(1184,55616491349509745386070151),(1185,3948013091778883608607),(1187,5050916748228279694518374927654944),(1189,4612194984016132972623),(1190,1116991675178483832),(1192,1121528814205984976),(1193,1085496168627699853),(1196,71032878391039350506381512),(1197,1085496716705276043),(1198,562999985160208413),(1199,1040449725315375251),(1200,53199119357155448965939336),(1201,1884284),(1203,4612095881731566354463),(1206,968389382498762887),(1207,1085491219147604103),(1209,4169450602749730758703),(1210,932356186829086859),(1211,414381199000559647),(1213,53329938087965),(1216,8855419053355559501905),(1218,1117024664487215302),(1219,1044962122311327951),(1222,124806650757288),(1223,914281307998478367),(1224,66496823744058005826723980),(1230,120960977551507),(1231,1058466323049701515),(1234,1080993118353596618),(1235,292764215570333721),(1236,1085496168627699916),(1239,1022385842474016842),(1240,123617277192009961460531234),(1242,4612167953620597465117),(1243,616566985867583820107105140768),(1245,508950193568473105),(1250,101709188038688),(1253,544757697290793403921059741836),(1254,4612194984015663161404),(1260,1085495067505336465),(1270,53331682910233),(1275,62128917176352),(1284,1008893188151312417),(1288,129207314849999),(1290,508960090381475872),(1291,1044962122310992040),(1292,1085496717980852429),(1293,1117012562409168989),(1295,1121523315976560841),(1297,1044962122311319758),(1303,8670987639222433071242),(1304,130306826453197),(1305,810742502202212376),(1308,1053941280395296874),(1309,1040445877025063113),(1312,563016481593065532),(1315,1085496168627699915),(1316,9187564043225576104141),(1317,1058460275534569670),(1320,136354475983053),(1322,103916332540050),(1331,486447590205251631),(1332,968388282986668167),(1333,8043645175991806459936),(1335,5050916749743348250800121921994896),(1337,98416425255046),(1343,8043748777478558138458),(1344,1040455772025503878),(1345,8043645190835213647905),(1349,1040455773166624934),(1351,8523413693780991524998),(1352,4169256924873861890073),(1355,1044962121573064870),(1356,481918149437308975),(1359,1035951066040360999),(1360,1121528813870399654),(1365,1049465171377447046),(1366,3948017612972643278879),(1367,129207784546474),(1368,4612194960922563051549),(1369,62871706577752443885592712),(1370,1008905284121591904),(1372,14631485530),(1375,810742502202261534),(1379,1121528812259319953),(1380,8855491084563197567006),(1382,1035926881885814886),(1384,990912328102027403),(1386,292764765259030545),(1387,1121528814205984944),(1389,981853444753506336),(1392,1085495067438088337),(1394,292766964819157017),(1395,355810761995763743),(1403,4612194960923368480800),(1404,1058466873409659027),(1406,1058466322915647623),(1407,4612231004564197179424),(1409,1121530463808970936),(1411,1121528813870096557),(1412,1121524407836917814),(1415,1085497267669303441),(1416,4464621008333423632416),(1417,1884374),(1421,8855446014478036377647),(1422,8043428996612623147089),(1424,16644276252),(1425,5387070839945555583067),(1430,23878683261842879380979743),(1431,1085494517749383337),(1437,126454441386014),(1438,981883686357368922),(1439,1053962166686457949),(1443,1884275),(1444,6862891410292029530143),(1448,16644784218),(1451,8855491099955487432747),(1452,2031740),(1456,16644522042),(1459,8855301930079440609313),(1462,16644964464),(1463,15436283928),(1465,711654513232846881),(1467,869295894763380881),(1468,8043649714780571410522),(1469,9187559540726467059880),(1470,4612194978517702271008),(1473,596757829619378413292138127536),(1477,9150666051479267893455),(1479,1058470170803527819),(1481,74961665925842512922214550),(1483,8670987639219748421766),(1486,67706967192906584519057504),(1490,9150233644879191466009),(1498,70730204155719025942855706),(1500,837722863112241184),(1511,56220363837385565165502496),(1512,6862837375893064040480),(1513,702645114417717281),(1517,7637672709877644050571),(1521,70729023338881491644309530),(1522,9187564043226314358990),(1525,9187564044875917443246),(1526,6862837375893064073265),(1527,131952066560058),(1531,16644915306),(1532,8633778820477157236762),(1533,15436611648),(1544,123160135155913),(1547,15436873824),(1557,15436726350),(1558,15705358442)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ec54084830cc1 0x2abc00e800f0472 0x1752084c51700de 0xb1c13b81ff03c2) (w 0xb2413984750dee 0x12c08481d308b2 0x145c0378aaf003a 0x4260d282988097)) (q (w 0x11d20ccc3bb0ed1 0x12c28b85c90912 0x9c1ce828883cb 0xf6c46b401d803a) (w 0x7ee24a8b6c804f 0xd54368818d01d1 0x3a63b387c10f66 0x1b420ffc8f50381))) (q (q (w 0xee44d3423986aa 0x17943d0423b8ece 0x68a139c73504cb 0x9cc0b68277893a) (w 0x3e402542998e6a 0x116449687de8567 0x99639a82650b32 0x99613280f904e5)) (q (w 0x5dc08481790475 0x1a1c094827301f2 0x91439a83510532 0x644070423b86ae) (w 0x1cd41a887670d56 0x1f020c8c2990d0e 0xdc07080cf16ce 0x24439a83510532)))) (q (q (q (w 0x3c005835704ca 0x6465f781910476 0x138211dc6330ea1 0x19c2d5426580ce) (w 0xa66033841284e7 0x1332033c0670541 0x634150c4551222 0x1aac1c387f0831b)) (q (w 0xd343b3818d0272 0x3a40fd82390f82 0xaa074c34d03f6 0x5b42b3402b86a6) (w 0x1660078058831b 0xb72053c18d014d 0xea41d2418d89fa 0xb761e882188473))) (q (q (w 0x142a171c38f066d 0x5e40bf817d06ce 0xf4446b8b468647 0x167413d4367810e) (w 0x78c0f382010b22 0x13ec2bb870f0596 0x31c16183ed0a32 0x11c09b83670dce)) (q (w 0x102c3fe800f0012 0x21c1e888d706a6 0x80604383d10432 0xb2e22881b70765) (w 0x1cd21a9c07b0bba 0x17944298857179e 0x2f44390436780f6 0xc4c1b3436b8e6a))))) (q (q (q (q (w 0x21c100840b06a6 0x4dc09e832307a2 0x1182191c34f0286 0xc8c12a82cb0706) (w 0x8042fe840b0ffa 0x208c1e88009010e 0x1642165c20100f6 0xfbc13d859d0f46)) (q (w 0xc542bb86810a36 0x17f420589750596 0x2402383d1010e 0xf4404382190402) (w 0x8062ef8042810f 0x21c161823f05c5 0x3cc2ef85bc8433 0x2c4a13dc04307a2))) (q (q (w 0xb7404286110432 0x1844161823f11ce 0x90c5a3408587a2 0x8661e885bd099e) (w 0x21413d85e50f31 0x133c269821900f6 0x28441a0408587a2 0x10402383d10aee)) (q (w 0x31c5894219810a 0x864121c519168e 0x1c7a10cc0850286 0x21c12285e517f2) (w 0x1ec0a181370236 0xf44340804111ae 0x177410c8085008e 0xf4410c88d700f6)))) (q (q (q (w 0x2e5a023c0850082 0x11c0eb804715f2 0x11542664085933a 0x1a3424e8b58810f) (w 0x23b41f341438306 0x292a0c1c4210b06 0x1c439d4219836e 0x9ee28b866080e3)) (q (w 0x4d2165c98d04d1 0x105414d42dd90fe 0xc561578b2e85c7 0x24a191c5830269) (w 0x2d2435d409381e2 0x1a2c0c386d48683 0xd4e1a880430bb2 0xa065348281016d))) (q (q (w 0xa06140848f0625 0xc3c30b805b054a 0x16da1b3c1791412 0x192163c2c70b46) (w 0x2dc00c8211152e 0x11641638abf0556 0x108c02e82ef01a6 0xd9c5bb85df0356)) (q (w 0x28245b9834d029e 0x61c27e804302f2 0x166a00cc35106a6 0x9f455f82030a82) (w 0x135c3d685df0da2 0x64021847b06da 0x185c0bc84fd16e6 0x2de1a88353030e)))))) (q (q (q (q (q (w 0x34e2ab88a50be1 0x1adc0ab80351592 0xaac1b6832b0dae 0x53c0218617016e) (w 0xd4427e8a09069a 0x2de0c3817906a6 0x123c4e58293039d 0xd1c02d85df029f)) (q (w 0x28245b980b703ce 0x5e41a9801906a2 0xdb200cc4fd0086 0xb9a05bc2ab061e) (w 0x252c2b485650a22 0xc0c342857d044e 0x126434686870abe 0x80c33984d70a82))) (q (q (w 0x78c1a68309068a 0x13f400c8b730402 0x8743464187848a 0x2dc1a6832b0ce6) (w 0x5e41a781871466 0x8043358a090cfa 0x2de27e80190036 0x272c18981bf16dd)) (q (w 0xd1c02d848f029e 0x5e410080b703ce 0x2dcc27e8a090036 0x1764345401b8032) (w 0x6600c80430036 0x6200dc5d90085 0x49433f401986a2 0x61e2ef81ce816f)))) (q (q (q (w 0x6fe1b68b771739 0x16c2ef8281029d 0x6fc1848365156a 0x10c00c817910ce) (w 0x79e1878866829f 0xf0431880d3182d 0x1f1c0bc836d0656 0x53c00c81e710ce)) (q (w 0x7962ab81e481a7 0x12c0f2805914e5 0x219c60b8587003a 0x34c0a7801906a2) (w 0xc0c5bd40d3812e 0x18c42cb414f8406 0x1f04101814f0a82 0x25c55a85df10ce))) (q (q (w 0x9f415882ab054a 0x34e00c804301a6 0x2c820f2c517142d 0x34c00c80b702f6) (w 0xd4406980a70e6e 0xd4406980a7092a 0x17645d286d4814f 0xd440538a09092a)) (q (w 0x660218019016e 0x1640ed40a7892e 0x286c280405981ee 0xf9410a85d90f8a) (w 0x127424d80ff0822 0x564071815b0226 0xc3431b80590232 0x29c15581bd005e))))) (q (q (q (q (w 0xbe0bc80430032 0x3402e83af0ddd 0x258405680b50022 0xdb401d80dd0222) (w 0xd141a386fc801b 0x2fc020800c8023 0x3602d8167029a 0x2de41b68307167a)) (q (w 0x2ad41a3800c8083 0x10426c81bf060e 0x5e400c80a70286 0x5aa006c4d3005e) (w 0x1fe4020c05b022a 0x640bc84d306da 0x12742e9894c80b3 0xd141a3898d018e))) (q (q (w 0xbc00c800d00b2 0x1274520894c801b 0xd1c008898d018e 0xbc00c832b068a) (w 0x1fe41b64059801a 0x2b600c817900b2 0x2b41be81bb0081 0x5e402c836d0032)) (q (w 0x53408b82d28083 0x4e007801300b6 0x3fc08b81b71565 0xc1c00981150076) (w 0xbc0bc801906da 0x43433d40138082 0x152201dc549024e 0xec008405992ee)))) (q (q (q (w 0x11ec1038b7914aa 0x4c1958345068e 0xbc021800d0082 0x3dc4a0400d869a) (w 0x16b417281ce8027 0x2fc0b080cb05da 0x294054849d0802 0x36c31b8031013e)) (q (w 0x6dc46c81ce8063 0xb442d682ec8077 0x5ac24e81370076 0xc40ef805302c2) (w 0x4e18380db0026 0xc602185df018d 0x1ebc23a403b931a 0x86c4c686fd09b2))) (q (q (w 0x2ad401d8b3d0402 0xd340098549157e 0xbc0bc8019014e 0x11d2009c00d054a) (w 0x13641008059088e 0x263455a803b167a 0x11ec1038a550022 0xa94009833f068a)) (q (w 0x36053802f001a 0x1a9455f81811569 0xc440c088668023 0x6f400882a506da) (w 0x640bc80a7001a 0xdb41888b208027 0x6f40088179054a 0x4c00680a70032))))))) (q (q (q (q (q (q (w 0x228401e8b3a8027 0xbe27185d3066a 0xdb418880130345 0x5e40de8011054a) (w 0x3405380190086 0x4e13b80428023 0x1aa43df403b8032 0x44006834a8083)) (q (w 0x1a8c445804080b3 0x156c60b40418a06 0x164127825d0082 0x1d1c08e834f048a) (w 0x44053800d0d46 0x2c82008c2010076 0x1660c08019093a 0xd3401d800d0022))) (q (q (w 0xb342fc85a68023 0x16dc22a844f1102 0xbac16f85030402 0xdb4053800d0656) (w 0x5e400c83070562 0x874055403b8022 0xd0402b85b708aa 0x1ea202bc5030302)) (q (w 0x22342e685b708aa 0x15c3518747023a 0x140c19580430346 0x6043554057814e) (w 0x127402b409f8da2 0x5e41b682eb05be 0x640088307001a 0x27e04f87c080af)))) (q (q (q (w 0x219a02cc00d00b1 0xcd44468041029e 0x1a8c3a3811d0a06 0x440f1804300b2) (w 0x914053800d0076 0x1b52008c057053e 0x1b1c00c849d005e 0x1a3c35d8503014e)) (q (w 0x3401d809f0022 0x7e2006c34d014e 0x17641f040118052 0x29c0068043093a) (w 0x126c0dd400d8032 0x2443c081ce8033 0x361a8800c8053 0x1db433381a10f8d))) (q (q (w 0x4e0b68012805f 0x1d8c32e81a10f79 0xd540ab80428077 0x15e24a80368083) (w 0x163c3d440598086 0x14a40068bb5033e 0x5cc0fb805900aa 0x111c009800d0236)) (q (w 0xe7424584550096 0x7ea02cc20101f6 0x15041dc84110b36 0x67429e81b30a1e) (w 0x8c0448029048a 0x1640bb835700f2 0x2400681790402 0x1041ce801301f6))))) (q (q (q (q (w 0x6ec24d84c48047 0x6e00d82368053 0x8c24b800d093a 0x16604b81848083) (w 0x10426280918a16 0x132a011c023001a 0x4b2020c4570266 0x5fc011804115a2)) (q (w 0x340bf8029001a 0x13141e580fe8053 0xb7c0a34041801a 0x115c341801902ca) (w 0x5e4020812d01aa 0x340bf84c50046 0x4dc099812c8033 0x340bf80290032))) (q (q (w 0x16424b80198046 0x5f2014c019001a 0xa4006850b074e 0x4ec12940198032) (w 0x2f4c371402981f2 0x57408781ad073e 0x24240148023091a 0x10600681eb01ea)) (q (w 0x18d402187d3018d 0x4bc2bc810703ae 0x34020811b027a 0x10a020c0290046) (w 0x15e408386350fa6 0x3408d813d025e 0x10422a80290046 0x8c4087808e80b3)))) (q (q (q (w 0x27e24b8bd3011f 0x4940c7808f0ca5 0x3404f8699092e 0x1042268059067a) (w 0x75c018404182f2 0xc600c80290046 0x16607a820104b5 0x21c0dd83af0129)) (q (w 0x1d402980430bbe 0x340188059033a 0xc600c804102f2 0x5dc03a80ef0dd9) (w 0xc4051819501ea 0x5e40148023001a 0x229a018c0190082 0xc409e812f01de))) (q (q (w 0x3400c80290082 0x4c05140198046 0x123c01b4013801a 0x6343d840298086) (w 0xc600680f514fe 0x106021838902ad 0xc4189804d0719 0xca026c0190082)) (q (w 0xce05780b3042e 0xca02cc12b05ad 0x1642798c1107da 0x3d4018807500a6) (w 0xd22018c02302f2 0x6641fc808f84ba 0xba4061848b070a 0x5cc0c3816702c6)))))) (q (q (q (q (q (w 0x63401986e30eb6 0x8c00681791506 0x13401882750086 0x1741bc80190052) (w 0x4a44c8409f8026 0x18ec2b583f88147 0x1b843728aaf07ba 0x28c37581d703a6)) (q (w 0x13400c802302f2 0xd5c122805d04ea 0xc4021809f030e 0x4c00c8029009a) (w 0x1b84051852a809b 0x2144421409f82f2 0x28e41ab8245051a 0x7740ed862d0aea))) (q (q (w 0x1b8c0eb81d303be 0x9d40218023001a 0x14a44e6876c814b 0xcac3698a83031a) (w 0x2fc051819106ae 0xb341f7809f014a 0x17402683ed07ca 0x9d4011800d02f2)) (q (w 0x4c00c80290062 0x242c2ef8458809b 0x4d204fc043026a 0x3fc0c640a59216) (w 0x3404f86eb0dc6 0xc413a80190046 0x13400980190052 0x1bb4014809e8063)))) (q (q (q (w 0x4c018802304ea 0x48c58d8850809b 0x12c17487bf0f8e 0x28c05f81630f36) (w 0x1742ef81cf09b6 0x1043768129009a 0x10c00c802304ea 0x91400687610e8e)) (q (w 0x5e4009803106ae 0x61c177838c8083 0x3d404c817500b2 0x10c01480310082) (w 0xa6009801902f2 0x3fa018c12b17b5 0xe5c22c81ed0432 0x231401d892d151e))) (q (q (w 0x914006819d0046 0x5dc03180250083 0x196c14586ed0252 0xd5c12280230ec2) (w 0x340ce80f50062 0x1bcc16e402582f2 0x18c020827d0772 0x149c09481770922)) (q (w 0x91401880250086 0x3d4011817906ae 0x1f82012c00d033a 0x5401181790252) (w 0x340ce80f50046 0x9410081ce8083 0x59c174808e804b 0x3d40bb803902c6))))) (q (q (q (q (w 0x64012800d033a 0x5e401480410256 0x2b5c0ab404d8026 0xba40218077006e) (w 0xfe4221816302ce 0x5dc01c8045009a 0x67407a81790256 0x4c0128041001a)) (q (w 0x67407f80290032 0xee201bc029001a 0x102a01cc27d0b4e 0x212401d80390a42) (w 0x28c1f583f707e2 0x91402180ff002a 0x9401b83570062 0x4c014819d01ea))) (q (q (w 0x64011800d02f2 0x1472009c04300ae 0x5604b8013001a 0x4c00a84970309) (w 0x176411b4015801a 0x10c00684c5093a 0x4e00980150033 0x91200ac5bb0b6d)) (q (w 0xac12240238106 0x640818090804b 0x125c092400d801a 0x4c1aa8019001a) (w 0xa3437d8842801b 0x1b7400680350c5a 0x1b8c1ab82450dc2 0x305a009c35506a2)))) (q (q (q (w 0x5dc097806500e2 0x6603c81a501f6 0x7422388350e65 0x1b424587290e4a) (w 0x3400c839d01c2 0x5dc097811b03ee 0x4c03c81a501f6 0x1d140068bb88033)) (q (w 0x69407d8177025e 0x4c00c874700f2 0xfcc0b1401386aa 0x16a41da813500ba) (w 0x58200cc2cd03de 0x6402e82b505be 0xabc1164019814a 0x2e4c166891f1062))) (q (q (w 0xa606a80d701b2 0x31404d823d0b51 0x11c4239816502c6 0xa4068809d0032) (w 0x4a40848355034a 0x384392401981f2 0x38439540298e82 0x3401489f70e8e)) (q (w 0xae37d873a8053 0x42404083550051 0x1b2014c01301f2 0xde22c80318bbe) (w 0x64401b801911d5 0x3e408480810052 0x25401940138026 0x6940db82e08033)))))))) (q (q (q (q (q (q (q (w 0x1d400481a50032 0x4c13a80f500a6 0x231c1cd87108027 0x3403e40098012) (w 0x1f424e8bf68033 0xce1a6874e8053 0x75a01bc0730535 0x1d2c59f403981e2)) (q (w 0x6ac28285090822 0xee03e8c2d0032 0x104421e87d1123d 0x14243ee865f0fce) (w 0x1e7c2f0881d13ee 0x1e2c01486850032 0x1b3a014c34f0076 0x1f9c20a80e1006e))) (q (q (w 0x1d3c2ef803508aa 0x1ccc00c8029069a 0xd3c122803b0f16 0x1ccc01a80328053) (w 0x105459f85068067 0x1e2c00c80330fce 0x2fdc014c0290076 0xde22486948067)) (q (w 0x22ca01dc4510e19 0xf140ea404184fa 0x14e49c86d6809b 0x15e208827d123d) (w 0x20c458384710955 0x26d434a405980b6 0xa601487be80b7 0x1ea202ec2f71155)))) (q (q (q (w 0x153c1414065900e 0x1d65dc874480e3 0xde01680370e51 0x1de0e581c904d5) (w 0x173203ac0750e8d 0x179403540798572 0x1794495864e811f 0x2562f285728123)) (q (w 0xcbc43384d915fd 0x266432873916b2 0x5b400d806116c2 0x151c590401b96a2) (w 0x2d645fb802d077a 0xe040308b610292 0x1ee200dcb510036 0x1e4a04dc7291262))) (q (q (w 0x1d043c887251262 0x744545409d8eb6 0x6e00d809c813f 0x57421283e91199) (w 0xbec49c87470856 0x248204ec73d0eae 0x24b407880931646 0xeec04587ed088e)) (q (w 0x2124206879b078e 0x1f1a045c397126e 0x3fc17e85091072 0x101404584110842) (w 0x2e0c17e88aa8117 0x1014045842b092e 0xe041cb809d10ca 0xe200dc8250036))))) (q (q (q (q (w 0x1fb4223892d0afe 0xdfc3cd83bb062e 0x24dc4248337081a 0xd6201cc39702da) (w 0x1eda00dc16d0036 0x6c3a2875f0136 0x22e00688248037 0x13dc332401b8036)) (q (w 0xe5c12840938f8a 0x27600680f28137 0x219a051c01b16d9 0x213443384150a12) (w 0x119439c40a38146 0x2d62053c127014b 0xb434a8aad09ba 0x21345b080a70bb2))) (q (q (w 0x28c0a48bf716a2 0x15ec2ad40a38702 0x9c00780fc814f 0x20c00481f90022) (w 0x24c2ec83908013 0xe2007c86716da 0x219c00780091032 0x2d44412863f02da)) (q (w 0xbf441c8b58801f 0x261428b800f10ba 0xe0400d8b610c7e 0x3e04588650146) (w 0x4617f86030531 0x209200dc52d0ccd 0xe040078517018e 0x24e2ef87e4804f)))) (q (q (q (w 0x16fc228876b04f5 0x8fc51d40a38a2e 0x10a420340a98586 0x46c14e40ab871e) (w 0x20943fb8911010e 0x8dc3aa87c50e72 0x2b6007838102da 0x2be41285d9000d)) (q (w 0x2b60568381001e 0x2302059c0071049 0x257c28481d70822 0x2b443240b78542) (w 0x21c08d80a4815b 0x20945b080af021e 0x21940078381015a 0x20e041822e801f))) (q (q (w 0x29608782a70dcd 0x1802007c08b001d 0x22e09382730f56 0x2b63f782e30f89) (w 0xb5414882950009 0xc7c4b386fb0e2e 0x16093832f1072 0x1ca2007c00f0fc5)) (q (w 0x6c3c940bf8e3a 0x1414102401b8f8e 0x40403740c39102 0x32e1818517018b) (w 0x168c2f882f7105d 0x48c4e580c281a3 0x254c3b281c701a2 0x26a41bf891f04fa)))))) (q (q (q (q (q (w 0x17c2061c54f0196 0xd62068c5a30616 0x30c068822d0496 0x153c0b682590036) (w 0x22ac182401b801e 0x104440684ba8187 0xc4065816d0036 0x27142f8401b801e)) (q (w 0xc5413e822d0b46 0xc42a78259123e 0x552069c01b001e 0xb342dd85f100ba) (w 0xc4065801b01a6 0x141200dc00f0a9e 0x1ba43a0405d80ce 0x32e572867880cf))) (q (q (w 0x49c20a829d0fe1 0x1e4c093829c81a7 0x18a44c0806701a6 0x1caa00dc01b0a12) (w 0x1d1c03287c7053a 0x1965a3801b8036 0x11043a6871d12c5 0x6c60b801b00ca)) (q (w 0x34e4d284ce80cb 0x28c437380cd14dd 0x153c0d583b106b2 0x31c28b849908aa) (w 0x19e0338508819b 0xcbc24e8ae50d0d 0x32a06ac9f70fe2 0x3543c9832f093a)))) (q (q (q (w 0x5b400380cd00ce 0x32e007803100ca 0xa8c21d859f02a9 0x24439240cd8a9e) (w 0x5b41ac80cd0bca 0x32c035800f0062 0x179431485088123 0x246065806b0122)) (q (w 0x1992065c0071625 0x2d441de89bb04f2 0x2fdc2ec884d16da 0xe040a481cf00c2) (w 0x26d439d40d5904a 0x1ccc124870a81af 0x35439487250e3e 0x35629783810292))) (q (q (w 0xeec0e189bb0cc9 0x31c08784c90a2e 0x21344128b6d08aa 0x3541c08061015e) (w 0x35606a83810166 0x170411080a70be9 0xcd428b83cd063e 0x1c7c34a811d17c6)) (q (w 0x1ac2f280030e76 0x3541a78245092a 0xccc04540038126 0xb3c1908a990576) (w 0x72417981f303e2 0xd4039822704d6 0x22e00180290e16 0x145c0dc89010a71))))) (q (q (q (q (w 0xc06f808b0096 0x24e49c87448117 0x23c045800300e9 0x105408285068117) (w 0x17644268b6d10ce 0x4c4045800300c2 0x29e2ef808b8006 0x105c2a789d90c9d)) (q (w 0x35639284110c52 0x29c3958381007e 0x2b201fc0030116 0x2d8401a882508aa) (w 0xd3c1228073015e 0x213401f85df0006 0x1f1c34e8a668117 0x62444d40a78e8e))) (q (q (w 0x29c171806716ae 0x28c4014811b07c6 0x6ac288851711ea 0x17940358455018e) (w 0xd3c122800300e6 0x19e2ef808b007e 0xa41f1822709dd 0x6ac28885171462)) (q (w 0xd3c1228455018e 0x177c033808f0e82 0x19e01f80030116 0xfc03380b300da) (w 0xfc06a8508807f 0xe00180670e56 0x50201fc1d7013d 0xe2033c52f091e)))) (q (q (q (w 0x1424208834f0466 0x734385403989fa 0x98404d80630e66 0x1c394803910ce) (w 0xc4001852f104a 0x231c327408b8e3e 0x144c39a86dd083a 0x141420884d3123e)) (q (w 0x1a5204fc0470a12 0xc400b809f12f6 0x1d0a04fc0030116 0x51432783cf07f6) (w 0x3ac16187350662 0x27c39580a1094a 0x11c1a78017048a 0x5e045800302da))) (q (q (w 0x1a54399878f0e75 0x42c39580a10292 0xc400180170e52 0x17200bc08b0e3e) (w 0x1cd428485e70836 0x12543948a490e56 0x5c23e80070356 0x14bc396808b0bd2)) (q (w 0x2da00bc0310006 0x219c22a892d008e 0x2094063805d814a 0x2d42045c0310006) (w 0xd3c45740398072 0x107c42483bb0ada 0x2fdc01c886702ba 0x1845c585110a2e))))))) (q (q (q (q (q (q (w 0x22c41280170bb2 0xe65b080030062 0x97a030c5e5002d 0x1274033892d0afe) (w 0x1ac24c81ab08aa 0xc4001816d00c2 0x23c00b40618072 0x247413286228117)) (q (w 0x1eac3d987b90836 0xda405c803e811f 0x1fc4223841b0afe 0x24e426a87ed0fb2) (w 0xeec0228029011e 0x141420888491496 0x184018852f0a12 0x29241ef849508fa))) (q (q (w 0xe5c01c81ab041e 0x226a01fc0030116 0xd3c122894305e6 0xd3c11940298052) (w 0xfc01487a8808b 0x6ac1078063092a 0x11400b8061072e 0xc01880390116)) (q (w 0x184045849500ea 0x294403740038072 0x845398474802f 0xa3c15b83a08043) (w 0xe600680948053 0x87a001c09d0005 0xcc3df403f8792 0x1160068b128067)))) (q (q (q (w 0x55a030c003168d 0x1c098406f8006 0x1bc0308b1300eb 0xc02240618006) (w 0xe2c1d1404580c2 0x1862e588b9026a 0x17a037c5590645 0x1b9a001c0450006)) (q (w 0x1163a583c307da 0xc36380530d89 0x1ac0d5804506a2 0x55c0d185e50bbe) (w 0x14e00184810006 0x1ada045c0030345 0x223a047c00306a2 0x1b5c42a80c70a22))) (q (q (w 0xc36886bb044e 0x1b1432086d6812b 0xcc36086d1012a 0x23c01a80030d76) (w 0x177c1a8883f0d76 0xc24080530006 0x14e24c80668067 0x512033c4e31131)) (q (w 0xf3c05483cf008e 0x2560fe8244811f 0x91204fc26306b1 0x21e4122408d811a) (w 0x2961318a2e8143 0x2a3a053c2631501 0xc9c12240a984c6 0x2de131889c815b))))) (q (q (q (q (w 0x91205cc6a70489 0x98c5f540d584e2 0x36e160824481b3 0xc5a06ec2410489) (w 0x98c17340df84c6 0x39e13180e681c7 0x912075c22b0489 0x98c11940ef8c4e)) (q (w 0x306060824481e3 0x792038c0710489 0x2412240f384c6 0x33606682448013) (w 0x2aaa041c0830489 0xca00fc0b5003e 0x10c01940b58072 0x12540644033816a))) (q (q (w 0x1204019808b016b 0x269404240038006 0x169a019c3cf041a 0x160c21083c501aa) (w 0x1d741bd8342810b 0x60c1bb806112b2 0x1f3405840618f9a 0x7bc03785a88117)) (q (w 0x1f3435d406f859a 0x55c01381a28163 0xacc07340278006 0x35628b801d0096) (w 0x1d02073c5571445 0xc2c540f592e6 0x3e626c894681ef 0x3ee33e89390cfd)))) (q (q (q (w 0x32207fc57b0415 0x13438d410181e2 0x28409a404d879a 0x84025824d05b6) (w 0x2e407780dd0a3e 0x40428b8a1f0066 0x860ab85df004e 0xc39e80910e8d)) (q (w 0x1d7c06088528143 0x1d843b68197127a 0x177c06080c881bb 0xc06e801b02ae) (w 0x177c2b1803d0042 0x31c3af401b82ae 0x1db40cb893d10a6 0x1e12060c0030ec2))) (q (q (w 0x30404887c105e2 0xc01e80210036 0x55c2ef85170ac6 0x8606a80c88037) (w 0x6c01087cd0035 0x1c6a00dc1570bbe 0xcc010c0e7007e 0x145c00d8149092a)) (q (w 0x6e2ef8157004e 0x6a01fc591016d 0x4f4069401b8072 0x78401f40b787aa) (w 0xf2409a855501e6 0x145c05180b7014a 0x6c18180c4807f 0x55c01385df0a2e)))))) (q (q (q (q (q (w 0x15f419c820a8037 0x28e3cb8650804f 0x19cc0118bed1165 0xe5c24e848f0316) (w 0x1d44001873d0142 0x1d342f2807b16c2 0x14e04680528047 0x1d1434b812f010d)) (q (w 0x28544e684d309c6 0x12400980a2810f 0x1aec0298741010e 0x1cf42ef87470046) (w 0x1d443ab857d0006 0x1ec5b0801b0e9e 0x1ec24a874d0bca 0x27a009c5e516c2))) (q (q (w 0x11404940238006 0x2842f2807b0356 0x1d5c3a385df02ae 0x1d440098b110eaa) (w 0x37a029c0030e7a 0x21e0d5837f0352 0x17943a6807b01ea 0x15f43aa80530d76)) (q (w 0x177c3a387571622 0xc39e801b0e9e 0x1d52029c0130ea2 0x4c0298b11016a) (w 0xe43a880030e7a 0xc00781a28027 0x236001809080a7 0x214a04fc1970a11)))) (q (q (q (w 0x11453540a1801a 0x55c429809f0356 0x177c029876d0ec2 0x27e00180a10006) (w 0x199a050c23b0d0d 0x11400482f9100a 0x12740d583970d1a 0x6c00186d70122)) (q (w 0x21244c786588147 0x1424208841d163a 0x6ac1cb80450012 0x177c00d80030122) (w 0x179403d8157013e 0x29600987cd00a6 0xe5c022800901ed 0x55c2ef801b0356))) (q (q (w 0x1f3402985e500f6 0x31c18d86e68013 0x1b0450a84d30d3e 0x28c052803d0012) (w 0x55c04f80530bbe 0x262f2807b0f9a 0x1fc4368849d0141 0x1f342f2807b0012)) (q (w 0x19fa004c09f00a6 0x1f34363849d0cc6 0x243e3815f00f6 0x2602980130006) (w 0x21c34688b30dad 0x27dc3c9403d893a 0x55c02985df007a 0x1ec004809f051a))))) (q (q (q (q (w 0x4c14686fb0bca 0x1b42050c009013e 0x127404386870476 0x1fc404f80530bbe) (w 0x23407086d0810f 0x2842f2807b010e 0x2404f801302ae 0xe400180090b1a)) (q (w 0x4e05a80528013 0x7c49740098012 0x4d200fcae1085e 0x20400f4039871e) (w 0x142402b8362803f 0x2060d3823880af 0x332043c2550961 0xd439e408d80e2))) (q (q (w 0x2c204fc0090006 0x1ec3a383b70122 0x55c00185e5006a 0x28604f800900a6) (w 0x284006808d0115 0x240ab80030bbe 0x4fc049408b80a6 0xedc04886bb0356)) (q (w 0xd403d87570e8e 0x7b404f80030bca 0x55c004808b01b2 0x55201ac01b00a6) (w 0x68406886510552 0x153c00187470a56 0x22c06c81ed013e 0x6c02981570012)))) (q (q (q (w 0x70402a408d806a 0x1f1c017819f086a 0x254456b827d10a2 0x640468a670af6) (w 0x22c06c8511006a 0x55c00d80090006 0x26009809f00a6 0x251a009c0951129)) (q (w 0x744550401989c6 0x6ec289801b83ae 0x153c0098047084e 0xbe22884cc8027) (w 0x3c01ac0090d71 0x1563e680538006 0x2d1c5898007017d 0x1c7c39d86b90e56))) (q (q (w 0x1f3400480030e42 0x236004806c8117 0x139c34a81bb0c11 0x16ec22885b70572) (w 0xc1b5409386f6 0x24c04140958012 0xcbc04a89390e52 0x1c7c00187210e76)) (q (w 0x154045808d0e56 0x10c00480690012 0x1439d40838012 0x1cb42b180070e52) (w 0x1c842ed8b130e6a 0x24398871f0006 0x24021800900d2 0x90c47f8440800b))))))))) (q (q (q (q (q (q (q (w 0xb434a873b0afa 0x1438f87350e66 0x1cea002c0090106 0x1ae40478149006e) (w 0x1404d806b005a 0x163e680090106 0x193c39482970159 0x1ac39d80bd023e)) (q (w 0x1ae4007811d092a 0x1c84041802d0d2a 0x14399871f0006 0x2402187cd0012) (w 0x6ac03080be800b 0x1c7c390872b011a 0x1ae400780850e76 0x64c00480050006))) (q (q (w 0xc35c800f010a 0xde3e68009000a 0x145c05c8a1f0099 0xde01b800900da) (w 0xc01b800f00d1 0x1c04340378012 0x2f408d87950b7e 0x943278b470e76)) (q (w 0xc3908005001e 0x2428c87330e3e 0x960048069006e 0x1ca427180130d29) (w 0x1439d80f9128e 0x9401b871f0e42 0x2435c800f011a 0x12a407540138006)))) (q (q (q (w 0x17ec3b28a47036a 0x1cac215802d093e 0x3c58480710026 0x142c980030d72) (w 0x9429780370012 0x114c00a40058f9a 0x2402180048027 0x1cd457b873a800b)) (q (w 0x2bc04c8728802b 0xc38f8739011a 0x6a405440258012 0x1ac130848d0112) (w 0x1f8c00285d30bae 0x2439c802500a6 0x36201bc0090086 0x8c002404d83da))) (q (q (w 0x9e16c802680c3 0x17ba034ca470815 0x1e9c210827d148e 0x5438f406b8a9e) (w 0x1c622c82c6802b 0x2400180150e41 0x1a52041c005002b 0x7c2bd81a500ce)) (q (w 0x9f4145864f119e 0xa4394401f8df6 0x6aa014c73b01f2 0x1cec014801f0306) (w 0x1c8401b8061000a 0xa6004871f0006 0x1b4033c00715b5 0x4bc017406d8e76))))) (q (q (q (q (w 0x138c394819b0d2a 0x251c07c806b09a6 0x1cec036801f009a 0x1c7c395802901da) (w 0x1400480030e42 0x1601b808300c2 0x1200fc26d1605 0x52c34a402980be)) (q (w 0x5bc034402f805a 0x153c1ae835b074a 0xa425280830856 0x10c0308037000a) (w 0x24406540058012 0x1c8435c872b00ca 0xc400280090006 0x2400187208053))) (q (q (w 0xa63e68028806f 0xa34004802b0e3d 0x2439a8029006e 0x1ae4027800e8053) (w 0x1f3401480090006 0xbc38f400f802a 0x5600480030e42 0x2439a802900aa)) (q (w 0x9a41e481928057 0x145c05c81490606 0x5440288152805f 0xc7430285150176) (w 0x8a418082ff03b2 0x19c448c835f044a 0xcb439686db074e 0x1a5408e80030e42)))) (q (q (q (w 0x24327871f005a 0xb406b8694809b 0xbc399804d0e52 0x1a541968657011a) (w 0x1c7c01687250d72 0x1400480030e42 0xbe00780290056 0xba024c0030091)) (q (w 0x1cd200ac029002a 0x1b7a00ac0150012 0xbe014802b0bba 0x127c25282c30359) (w 0x12438b8552809b 0x33c3e6804d0292 0xa4015800f0006 0x236a024c02f002a))) (q (q (w 0x193c01f805181da 0x2400187210e4a 0x3c3e68049000a 0xae015802f002a) (w 0x1c8439280510c9d 0xfe00280090006 0x12401581490f9a 0x540078029005e)) (q (w 0x2402180090e6a 0x19401880ca801f 0xdc00280090006 0x5424a8052802b) (w 0x1caa00ac0351626 0x1400480030122 0x712014c015006e 0x2400180db005a)))))) (q (q (q (q (q (w 0xfcc1d284a90a9e 0x127c0b8819312a2 0xa40118053001e 0x10c00486b9002a) (w 0x8e3e680158012 0xa6004808d0165 0x20940d981af06bd 0x1a54196802900fe)) (q (w 0xc390871f005a 0x5400780050012 0x960048043004a 0x1c014c1691625) (w 0xae007808d0012 0x133c32782cd148d 0x251c26988db0db2 0x3b4589854f0e76))) (q (q (w 0x1c09787cd0056 0x234012800f002a 0x10c38f80030e42 0x2439580050e4a) (w 0x1ca400480e4805f 0xbe004872b005e 0xac12180190e75 0xc3908025001e)) (q (w 0x1a5439580430e3e 0x257200cc009005e 0xcb4046873b00f2 0x1ca409080030e42) (w 0xbc34a871f0032 0xa401f40038012 0x234003804d0f9a 0x3c01280150006)))) (q (q (q (w 0x52402740198012 0x640128003011a 0xbd426984c08053 0x1ccc1de8023007e) (w 0x6439481210052 0x1c9400180810d2a 0x3c00280090e3e 0xc64001c025002a)) (q (w 0x261a68002800b 0xa007c2c50005 0x4e400140158b72 0x8e19480028033) (w 0xa012c7f30005 0xc94001402986aa 0xbe30780028057 0xa01ac6390005))) (q (q (w 0x267c00140378c56 0x10e22d8002807f 0x2024cb8f0005 0x22b40014001800a) (w 0x1361648002800b 0xd82001c0e90005 0xb434a873b0676 0x33c0c2404f8e42)) (q (w 0x455c40518a16 0x8a000c07b10ae 0x84c07140238442 0xd7a029ca8b130e) (w 0x9fc14280111362 0xf4c02440558532 0x64055826e80c3 0x1a606c802480cb))))) (q (q (q (q (w 0x145c025804d01f9 0x65c4f6404b803a 0xd8a035c7610cea 0x1f3c37a87f100aa) (w 0x206c3e0878d0d0e 0xb6407f855a80db 0xd840e48221048e 0xc40398ae704ce)) (q (w 0x1e6012828d0a5e 0x1fe33c82f90e49 0x1b403f807909f1 0xc431e802500d6) (w 0x145c2f48be5098a 0x12c41280310096 0x155411a406b8062 0x1b607380f30e36))) (q (q (w 0xc40a485170041 0xc4025806b104a 0x8440d8bfa8043 0xc400184c5004a) (w 0x2b9c4fb8a9e8097 0xc012828d004a 0x1ae2035c07f0062 0x2fec035866b05f2)) (q (w 0x12e26280210096 0x1cac33880550e75 0x1f2402a406b8e5a 0x178c4b18c1716de) (w 0x1cc1b1807700d6 0xa2c037864e80d7 0x92037c02504fa 0x152039cc2b00d6)))) (q (q (q (w 0x9436b86c90d66 0x19ac36086c706c6 0x26c41b0407380e6 0x1b6c396806f0532) (w 0x305c5b782f90602 0x1fc247870712c6 0x131402580730e0e 0x84589802117f6)) (q (w 0xb444486948097 0x17c02540738e76 0x206c00140218042 0x24e4373875e8097) (w 0x65c2a78765148e 0x219442985090822 0x843b080310eda 0x235202fcbfb098a))) (q (q (w 0x1ccc39d872b0c52 0xc4001828d05e2 0x2cb403a4077804a 0x94018830504fa) (w 0x1a2c37c805480eb 0x19c2ec8b2d0faa 0x1dc03a886716b2 0xa033c0250062)) (q (w 0x131401880251522 0x30c392867900be 0x84033884d00fe 0x42033c05f098a) (w 0xd8c13383010446 0x1c94338872b00aa 0x179436d872d077e 0x19c03d885700fa))))))) (q (q (q (q (q (q (w 0x17c26280250042 0x19e17c806a8023 0xa1c298805515cd 0x1c3988441077a) (w 0x2dbc03386db0e5a 0x946168963182e 0x13140108c2b0062 0x44589801100be)) (q (w 0x1b5c02a83928023 0x131401286c90d66 0x17c35c86c70d82 0x2192008c0110cd6) (w 0x25c5904055892a 0x17e5ac86650676 0xc142e280970b85 0x2b54001827d00be))) (q (q (w 0xbc42f18b2d15ca 0xc401282f90bb2 0xb402d872880bf 0x17c399873b000e) (w 0x1254426405b8062 0x84092805500b6 0x9f40f440218022 0x1cc0278ab105ee)) (q (w 0x1794016869510ae 0x1ec3498853104a 0x27400880250042 0x4601480110e6e) (w 0x9401e88b301f5 0xc40d58045092a 0x6ac02284950262 0x2a4435c40218062)))) (q (q (q (w 0x149414680210cd6 0x12540d58003008a 0x860188011004a 0xda019c5170065) (w 0x148c20888c7135e 0x1a5432780650776 0x1ccc39d838709ee 0x11c06487350e56)) (q (w 0x214c01280310066 0x1a5201bc0110042 0x1cd4016873b1562 0xdc42980250bca) (w 0x84000802100f6 0x10bc52380648043 0x2b541c3864f0d2a 0x1ec2f288570e56))) (q (q (w 0x153c1db801f05ee 0xc40128405084e 0x10c4b7801a805b 0x153c21582c3148e) (w 0x11c0188405084e 0xbdc02b86c68037 0x214c00d801f005a 0x842028427076e)) (q (w 0xedc00080310022 0x25b200dc0110042 0xbc28f8b1308aa 0x440238031079e) (w 0x6dc373401f8036 0xe643c083c30812 0xc40fa80150356 0x14645898021808e))))) (q (q (q (q (w 0x7e00d8011003e 0x2bf40ef81db0595 0xf3c1bb864b005e 0x21a016c031008e) (w 0xb428c803b0042 0x6c0088031003e 0x8600d8bfa803f 0x2dba016c8030355)) (q (w 0xb4486402f9166 0x92016c02500c6 0x13c10440379522 0xdc012828d007b) (w 0xc4b18b6f0882 0x6c01880211626 0x20c45664003803e 0x17dc41884b4806f))) (q (q (w 0x2632021c031006a 0x13403880130b12 0xbc312801504fa 0x2b1c12b85e312b6) (w 0xbe456a85c5085e 0x4e018802516de 0x146401a85f7006d 0x2b542e28ac70026)) (q (w 0x2dbc01285e305f2 0xafc0d540138062 0xb401282670442 0x84009848f00de) (w 0xb6008801b0006 0xf2017cac70085 0x146401785c50516 0x258c2208013005a)))) (q (q (q (w 0x84001801f004a 0x6c46180110036 0x2194001c01b1626 0x29c23680388027) (w 0x6e0188025002a 0xa2400782130435 0x2c1cd866f0b92 0x174029400b8036)) (q (w 0x3e0128031104a 0x4c00182fd0095 0x2c3a00dc0250062 0x24dc1f4879b0082) (w 0x1a2c332842f1092 0x22ac587401f8bb2 0x212449b83e90f36 0x6c00f864f085e))) (q (q (w 0x3c400982fd15aa 0x3c0188825004a 0xc42f80110006 0x2092001c0030fc6) (w 0xc00684c500a2 0x1274001c0090052 0x5a4019806c801b 0x145c012803b001a)) (q (w 0xfc00a400f8062 0x145c22a81f5003a 0x3c00b80118062 0x34589400f8062) (w 0x3c3f14013801e 0x1794098400f8026 0x4e007800d00f6 0x2d62000c00d0001)))))) (q (q (q (q (w 0x2d44078884d16fa 0x94412886716da 0x1f8c009800f0062 0xaf402440158026) (w 0x13405386af070a 0x94412884d003a 0x5e01885170026 0x14c50c80610015)) (q (w 0x9428b8005002e 0x1f8c00a800f0062 0xa002c6b70026 0x3e002800b8952) (w 0x4600780111049 0x46008800f0fc5 0x1f8a009c4970005 0xc400780110292))) (q (q (w 0x322002c09d000a 0xac0ff400d801a 0x3e01880030b6a 0x17a41b0802706c5) (w 0x94146852f0db6 0x4639987350e76 0x56271833b136d 0x6c402c82af1319)) (q (w 0x153c068806902aa 0x8a00bc0030062 0xa2c2a687ff0656 0x6400b864f004a) (w 0x3c39d80150d2a 0x2c4c390801100d2 0xc4006872b000e 0x2152000c001000a)))) (q (q (w 0x60008003093a 0xa8400c893f1641 0xc4000886716b2 0xab2001c001104a) (w 0x604e80030002 0x4c41240038016 0x2401480030002 0x0)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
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
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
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
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h91 h95 h97 h108 h126 h143
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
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
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u209 := (R u210 Z3861 210)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z967 u91 91),(R (R (R Z1983 u47 47) u55 55) u167 167),Z3323⟩,⟨Z335,Z1185,(R (R (R Z2192 u44 44) u47 47) u171 171),Z3933⟩,⟨(R Z564 u91 91),Z1411,(R (R (R (R Z2456 u44 44) u47 47) u64 64) u176 176),Z4018⟩,⟨Z781,(R u98 Z1740 98),Z2768,Z4103⟩⟩,⟨⟨(R u65 Z125 65),Z1023,Z2040,Z3632⟩,⟨Z386,Z1217,(R u108 Z2262 108),Z3951⟩,⟨Z628,(R (R (R Z1473 u31 31) u61 61) u157 157),(R u34 (R u18 Z2557 18) 34),(R Z4035 u91 91)⟩,⟨Z797,(R Z1795 u97 97),(R (R Z2906 u119 119) u128 128),Z4120⟩⟩,⟨⟨(R u65 Z231 65),Z1074,Z2059,Z3866⟩,⟨(R u65 Z440 65),Z1259,(R (R (R Z2300 u47 47) u61 61) u173 173),Z3969⟩,⟨Z663,Z1532,Z2647,Z4053⟩,⟨Z822,Z1877,Z2965,Z4137⟩⟩,⟨⟨(R Z296 u66 66),Z1126,(R Z2114 u97 97),Z3914⟩,⟨(R Z509 u66 66),(R u82 Z1322 82),Z2343,Z3986⟩,⟨Z718,(R (R (R Z1630 u31 31) u64 64) u160 160),Z2699,Z4070⟩,⟨(R u82 Z906 82),(R u34 Z1923 34),(R u63 (R u59 Z3035 59) 63),Z4155⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u18 Z981 18),(R Z2006 u111 111),Z3489⟩,⟨Z344,Z1189,Z2211,Z3937⟩,⟨(R u108 Z595 108),Z1433,(R (R (R (R Z2460 u44 44) u47 47) u64 64) u176 176),Z4023⟩,⟨Z785,Z1763,Z2795,Z4108⟩⟩,⟨⟨(R u65 Z129 65),Z1043,Z2044,Z3661⟩,⟨Z398,Z1224,(R u108 Z2268 108),Z3956⟩,⟨Z645,(R Z1498 u125 125),(R u98 (R u82 Z2583 82) 98),(R Z4040 u91 91)⟩,⟨Z808,(R u108 (R u98 Z1827 98) 108),(R (R Z2910 u119 119) u128 128),Z4124⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1087 18),Z2076,Z3897⟩,⟨(R u65 Z447 65),Z1280,(R (R Z2323 u111 111) u125 125),Z3973⟩,⟨Z668,(R Z1548 u126 126),Z2664,Z4057⟩,⟨(R u18 (R u1 Z833 1) 18),Z1886,Z2995,Z4141⟩⟩,⟨⟨Z310,(R (R (R Z1154 u31 31) u55 55) u151 151),(R u108 (R u98 Z2145 98) 108),Z3918⟩,⟨Z519,(R u82 Z1331 82),Z2359,Z3996⟩,⟨Z722,(R u95 Z1637 95),(R (R (R Z2722 u55 55) u61 61) u181 181),Z4076⟩,⟨(R u82 Z912 82),(R u98 Z1937 98),Z3071,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z999 82),Z2011,Z3496⟩,⟨Z349,Z1197,(R u108 Z2253 108),Z3942⟩,⟨Z605,Z1439,Z2488,Z4027⟩,⟨Z789,Z1779,(R Z2805 u126 126),Z4112⟩⟩,⟨⟨Z185,Z1057,Z2051,Z3774⟩,⟨Z402,Z1228,(R u108 Z2272 108),(R Z3960 u126 126)⟩,⟨Z650,Z1507,(R u59 Z2614 59),(R Z4044 u91 91)⟩,⟨Z814,(R u98 Z1837 98),Z2947,Z4128⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1108 82),Z2096,Z3902⟩,⟨Z455,(R Z1287 u91 91),(R (R Z2328 u111 111) u125 125),Z3977⟩,⟨(R Z692 u142 142),(R u127 (R u95 Z1589 95) 127),Z2679,Z4061⟩,⟨(R u82 (R u65 Z859 65) 82),Z1893,(R Z3017 u126 126),Z4146⟩⟩,⟨⟨Z318,Z1158,(R u108 (R u98 Z2154 98) 108),(R Z3923 u91 91)⟩,⟨Z542,(R u59 Z1350 59),Z2370,Z4006⟩,⟨(R u95 Z762 95),(R u34 (R u1 Z1666 1) 34),(R (R Z2747 u119 119) u125 125),Z4081⟩,⟨Z922,(R u98 Z1944 98),(R (R Z3119 u123 123) u128 128),(R Z4164 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1009 82),Z2021,Z3553⟩,⟨Z380,Z1203,(R u108 Z2257 108),Z3946⟩,⟨Z612,Z1447,(R Z2537 u97 97),Z4031⟩,⟨Z793,Z1790,(R (R (R Z2883 u55 55) u64 64) u184 184),Z4116⟩⟩,⟨⟨(R u65 Z221 65),Z1065,Z2055,Z3850⟩,⟨Z406,Z1235,Z2276,(R Z3964 u91 91)⟩,⟨Z654,Z1515,(R (R Z2641 u119 119) u123 123),(R Z4048 u91 91)⟩,⟨Z818,(R u98 Z1841 98),(R (R Z2960 u123 123) u125 125),(R Z4132 u126 126)⟩⟩,⟨⟨Z282,(R u82 Z1115 82),Z2106,Z3908⟩,⟨Z492,(R u18 Z1299 18),Z2332,Z3982⟩,⟨Z703,(R u95 (R Z1600 u91 91) 95),Z2690,Z4065⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1901 u97 97),(R u63 (R u59 Z3025 59) 63),(R Z4151 u126 126)⟩⟩,⟨⟨Z331,Z1167,(R u98 Z2161 98),Z3928⟩,⟨Z551,Z1400,(R Z2380 u126 126),Z4013⟩,⟨Z777,(R u98 Z1735 98),(R (R Z2752 u119 119) u125 125),Z4093⟩,⟨Z950,Z1955,(R (R (R Z3201 u61 61) u64 64) u190 190),Z950⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z970,(R (R (R Z1984 u47 47) u55 55) u167 167),Z3328⟩,⟨Z336,Z1186,(R u108 Z2198 108),Z3934⟩,⟨Z565,Z1413,(R (R (R Z2457 u44 44) u47 47) u176 176),Z4019⟩,⟨Z782,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2782,Z4104⟩⟩,⟨⟨(R u65 Z126 65),Z1027,Z2041,Z3633⟩,⟨Z389,Z1218,(R u108 Z2265 108),Z3952⟩,⟨Z630,(R u95 Z1484 95),(R u34 (R u18 Z2560 18) 34),(R Z4036 u91 91)⟩,⟨Z804,(R Z1796 u97 97),(R (R Z2907 u119 119) u128 128),Z4121⟩⟩,⟨⟨(R u65 Z232 65),Z1076,Z2061,Z3868⟩,⟨(R u65 Z441 65),Z1267,(R (R (R Z2302 u47 47) u61 61) u173 173),Z3970⟩,⟨Z664,Z1534,Z2652,Z4054⟩,⟨Z823,Z1880,Z2966,Z4138⟩⟩,⟨⟨Z300,Z1129,(R Z2115 u97 97),Z3915⟩,⟨(R Z510 u66 66),(R u82 Z1323 82),Z2345,Z3988⟩,⟨Z719,(R (R (R Z1631 u31 31) u64 64) u160 160),Z2700,Z4073⟩,⟨(R u82 Z907 82),(R u34 Z1924 34),(R u63 (R u59 Z3036 59) 63),Z4156⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u18 Z985 18),(R (R Z2008 u111 111) u119 119),Z3491⟩,⟨Z345,Z1190,(R (R Z2222 u111 111) u123 123),Z3938⟩,⟨Z599,Z1436,(R u108 Z2472 108),Z4024⟩,⟨Z786,Z1764,(R Z2800 u126 126),Z4109⟩⟩,⟨⟨(R u65 Z130 65),Z1046,Z2045,Z3697⟩,⟨Z399,Z1225,(R u108 Z2269 108),Z3957⟩,⟨Z646,Z1500,(R u98 (R u82 Z2586 82) 98),(R Z4041 u91 91)⟩,⟨Z810,(R u98 Z1828 98),(R Z2911 u128 128),Z4125⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1095 18),Z2088,Z3899⟩,⟨(R u65 Z449 65),(R Z1282 u91 91),(R Z2324 u111 111),Z3974⟩,⟨Z669,(R Z1551 u126 126),Z2665,Z4058⟩,⟨(R u18 (R u1 Z836 1) 18),Z1887,Z3001,Z4142⟩⟩,⟨⟨Z314,(R (R (R Z1155 u31 31) u55 55) u151 151),(R u98 Z2148 98),Z3919⟩,⟨Z522,(R u82 Z1332 82),Z2362,Z3998⟩,⟨Z723,(R u95 Z1640 95),(R (R (R Z2724 u55 55) u61 61) u181 181),Z4077⟩,⟨(R u82 Z914 82),(R u98 Z1938 98),(R u59 Z3075 59),(R Z4161 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u82 Z1000 82),Z2016,Z3500⟩,⟨Z372,Z1199,(R u108 Z2254 108),Z3943⟩,⟨(R u108 Z606 108),Z1440,Z2499,Z4028⟩,⟨Z790,Z1780,Z2859,(R Z4113 u126 126)⟩⟩,⟨⟨(R Z191 u66 66),Z1058,Z2052,Z3800⟩,⟨Z403,Z1229,(R u108 Z2273 108),Z3961⟩,⟨Z651,Z1509,Z2623,(R Z4045 u91 91)⟩,⟨Z815,(R u98 Z1838 98),Z2948,Z4129⟩⟩,⟨⟨Z275,(R u82 Z1109 82),Z2100,Z3903⟩,⟨Z459,Z1288,Z2329,Z3978⟩,⟨(R Z694 u142 142),(R u127 (R u95 Z1594 95) 127),Z2680,Z4062⟩,⟨(R u82 (R u65 Z862 65) 82),Z1894,(R u63 (R u59 Z3019 59) 63),Z4148⟩⟩,⟨⟨Z320,(R u95 Z1160 95),(R u108 (R u98 Z2157 98) 108),Z3924⟩,⟨Z543,(R u59 Z1356 59),(R Z2376 u126 126),Z4008⟩,⟨(R u95 Z764 95),(R u34 (R u1 Z1668 1) 34),(R (R Z2748 u119 119) u125 125),Z4083⟩,⟨Z934,(R u98 Z1948 98),(R (R (R Z3198 u61 61) u64 64) u190 190),Z4165⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u82 Z1011 82),Z2028,Z3582⟩,⟨Z382,Z1212,(R u108 Z2258 108),Z3947⟩,⟨Z618,(R (R (R Z1469 u31 31) u61 61) u157 157),(R Z2538 u97 97),Z4032⟩,⟨Z794,Z1791,(R (R (R Z2884 u55 55) u64 64) u184 184),Z4117⟩⟩,⟨⟨(R u65 Z225 65),Z1069,Z2056,Z3852⟩,⟨(R u1 Z414 1),Z1236,Z2281,Z3965⟩,⟨Z657,Z1516,(R (R Z2642 u119 119) u123 123),(R (R Z4049 u91 91) u126 126)⟩,⟨Z819,Z1852,(R (R Z2961 u123 123) u125 125),Z4134⟩⟩,⟨⟨Z287,(R u82 Z1119 82),Z2109,Z3909⟩,⟨Z497,(R u18 Z1303 18),Z2333,(R Z3983 u91 91)⟩,⟨Z714,Z1606,Z2691,Z4067⟩,⟨(R u82 Z901 82),(R Z1903 u97 97),(R u63 (R u59 Z3029 59) 63),(R Z4152 u126 126)⟩⟩,⟨⟨Z332,(R Z1178 u119 119),(R u98 Z2163 98),Z3929⟩,⟨Z556,Z1401,(R Z2381 u126 126),Z4014⟩,⟨Z778,(R u98 Z1736 98),Z2753,Z4095⟩,⟨Z953,Z1958,Z3317,Z953⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z971 18),Z1985,Z3378⟩,⟨Z341,Z1187,(R u108 Z2200 108),Z3935⟩,⟨(R (R Z590 u44 44) u140 140),Z1418,(R (R (R (R Z2458 u44 44) u47 47) u64 64) u176 176),Z4020⟩,⟨Z783,Z1746,Z2783,Z4105⟩⟩,⟨⟨(R u65 Z127 65),Z1032,Z2042,Z3639⟩,⟨Z391,Z1222,(R u108 Z2266 108),Z3954⟩,⟨Z632,(R u95 Z1485 95),(R u34 (R u18 Z2561 18) 34),(R Z4038 u91 91)⟩,⟨Z805,(R u34 Z1811 34),(R Z2908 u119 119),Z4122⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1077 18),Z2062,Z3895⟩,⟨(R u65 Z443 65),Z1268,Z2309,Z3971⟩,⟨Z665,Z1538,Z2653,Z4055⟩,⟨Z824,Z1881,Z2989,Z4139⟩⟩,⟨⟨Z308,(R (R (R Z1151 u31 31) u55 55) u151 151),Z2117,Z3916⟩,⟨Z512,(R u82 Z1325 82),Z2356,Z3994⟩,⟨Z720,(R u95 Z1633 95),Z2710,Z4074⟩,⟨(R u82 Z909 82),(R u98 Z1932 98),(R u63 (R u59 Z3037 59) 63),(R Z4157 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z997 82),(R (R Z2009 u111 111) u119 119),Z3493⟩,⟨Z346,Z1191,(R u108 Z2250 108),(R Z3939 u126 126)⟩,⟨(R u108 Z600 108),Z1437,(R u108 Z2474 108),Z4025⟩,⟨Z787,Z1777,(R Z2801 u126 126),Z4110⟩⟩,⟨⟨Z172,Z1048,Z2046,Z3756⟩,⟨Z400,Z1226,(R u108 Z2270 108),Z3958⟩,⟨Z647,Z1503,(R u98 (R u82 Z2587 82) 98),(R Z4042 u91 91)⟩,⟨Z812,(R u98 Z1829 98),Z2912,Z4126⟩⟩,⟨⟨Z244,(R u82 Z1103 82),Z2091,Z3900⟩,⟨(R u65 Z450 65),(R Z1283 u91 91),(R (R Z2325 u111 111) u125 125),Z3975⟩,⟨Z670,(R u127 (R u95 Z1583 95) 127),Z2671,Z4059⟩,⟨(R u18 (R u1 Z838 1) 18),Z1888,(R Z3012 u126 126),Z4144⟩⟩,⟨⟨Z315,Z1156,(R u98 Z2151 98),Z3921⟩,⟨Z531,Z1337,Z2364,Z4000⟩,⟨Z724,(R Z1658 u128 128),(R (R (R Z2726 u55 55) u61 61) u181 181),(R Z4078 u126 126)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1942 98),(R u108 Z3111 108),Z4162⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1007 82),Z2019,Z3521⟩,⟨(R Z377 u136 136),Z1200,(R u108 Z2255 108),(R Z3944 u91 91)⟩,⟨(R u108 Z607 108),(R Z1441 u91 91),Z2512,Z4029⟩,⟨Z791,Z1782,(R (R (R Z2880 u55 55) u64 64) u184 184),Z4114⟩⟩,⟨⟨Z194,Z1059,Z2053,Z3823⟩,⟨Z404,Z1230,(R u108 Z2274 108),Z3962⟩,⟨Z652,Z1510,Z2630,(R Z4046 u91 91)⟩,⟨Z816,(R u108 (R u98 Z1839 98) 108),Z2958,Z4130⟩⟩,⟨⟨Z276,(R u82 Z1113 82),Z2102,Z3906⟩,⟨Z486,(R u18 Z1290 18),Z2330,Z3979⟩,⟨(R Z695 u142 142),(R u127 (R u95 Z1595 95) 127),Z2681,Z4063⟩,⟨(R u82 (R u65 Z864 65) 82),Z1898,(R u63 (R u59 Z3023 59) 63),Z4149⟩⟩,⟨⟨Z328,(R u95 Z1163 95),(R u108 (R u98 Z2158 98) 108),Z3925⟩,⟨Z545,(R (R Z1362 u31 31) u155 155),(R Z2378 u126 126),Z4009⟩,⟨(R u95 Z767 95),(R u34 (R u1 Z1669 1) 34),(R Z2749 u119 119),Z4085⟩,⟨Z935,(R u98 Z1949 98),(R (R (R Z3199 u61 61) u64 64) u190 190),(R Z4166 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1012 82),Z2031,Z3602⟩,⟨Z383,Z1215,(R u108 Z2259 108),Z3949⟩,⟨Z621,(R (R (R Z1470 u31 31) u61 61) u157 157),(R Z2539 u97 97),(R Z4033 u126 126)⟩,⟨Z795,Z1792,Z2901,Z4118⟩⟩,⟨⟨(R u65 Z226 65),Z1070,Z2057,Z3854⟩,⟨(R u1 Z426 1),Z1247,(R (R (R Z2297 u47 47) u61 61) u173 173),Z3966⟩,⟨Z659,Z1525,(R (R Z2645 u119 119) u123 123),Z4050⟩,⟨Z820,Z1866,(R Z2962 u123 123),Z4135⟩⟩,⟨⟨Z288,(R u82 Z1120 82),(R Z2111 u97 97),Z3912⟩,⟨Z498,(R u82 Z1316 82),Z2339,(R Z3984 u91 91)⟩,⟨Z716,(R (R (R Z1628 u31 31) u64 64) u160 160),Z2694,Z4068⟩,⟨(R u82 Z902 82),(R Z1904 u97 97),(R u63 (R u59 Z3030 59) 63),Z4153⟩⟩,⟨⟨Z333,Z1182,Z2170,Z3930⟩,⟨(R Z559 u91 91),Z1404,Z2435,(R Z4016 u126 126)⟩,⟨Z779,(R u98 Z1737 98),Z2755,Z4099⟩,⟨Z962,(R (R (R Z1979 u47 47) u55 55) u167 167),Z3318,Z962⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z972 18),(R (R Z2005 u111 111) u119 119),Z3488⟩,⟨Z342,Z1188,(R u108 Z2205 108),Z3936⟩,⟨Z593,Z1432,(R (R (R Z2459 u47 47) u64 64) u176 176),Z4022⟩,⟨Z784,Z1751,Z2789,Z4107⟩⟩,⟨⟨(R u65 Z128 65),Z1038,Z2043,Z3641⟩,⟨Z395,Z1223,(R u108 Z2267 108),Z3955⟩,⟨Z634,Z1490,(R u98 (R u82 Z2577 82) 98),(R Z4039 u91 91)⟩,⟨Z807,(R u98 Z1826 98),(R (R Z2909 u119 119) u128 128),(R Z4123 u126 126)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1081 18),Z2064,Z3896⟩,⟨(R u65 Z446 65),Z1271,Z2320,Z3972⟩,⟨Z667,Z1540,Z2654,Z4056⟩,⟨Z828,Z1882,Z2994,(R Z4140 u126 126)⟩⟩,⟨⟨Z309,(R (R (R Z1153 u31 31) u55 55) u151 151),(R u34 Z2137 34),(R Z3917 u126 126)⟩,⟨Z518,(R u82 Z1329 82),Z2357,Z3995⟩,⟨Z721,(R u95 Z1634 95),(R (R (R Z2721 u55 55) u61 61) u181 181),Z4075⟩,⟨(R u82 Z910 82),(R u98 Z1936 98),(R u59 Z3042 59),Z4158⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z998 82),(R (R Z2010 u111 111) u119 119),Z3495⟩,⟨Z347,Z1192,(R u108 Z2252 108),Z3940⟩,⟨(R u108 Z601 108),Z1438,(R (R Z2485 u111 111) u128 128),Z4026⟩,⟨Z788,Z1778,(R Z2804 u126 126),Z4111⟩⟩,⟨⟨Z184,Z1053,Z2047,Z3773⟩,⟨Z401,Z1227,(R u108 Z2271 108),Z3959⟩,⟨Z648,Z1504,Z2594,(R Z4043 u91 91)⟩,⟨Z813,(R u108 (R u98 Z1836 98) 108),Z2946,Z4127⟩⟩,⟨⟨Z247,(R u82 Z1107 82),Z2093,(R Z3901 u91 91)⟩,⟨(R u65 Z452 65),Z1286,(R (R Z2326 u111 111) u125 125),Z3976⟩,⟨Z671,(R u127 (R u95 Z1588 95) 127),Z2678,Z4060⟩,⟨(R u18 (R u1 Z840 1) 18),Z1892,(R Z3016 u126 126),Z4145⟩⟩,⟨⟨Z317,(R u95 Z1157 95),(R u98 Z2152 98),Z3922⟩,⟨Z539,(R u59 Z1345 59),Z2368,Z4004⟩,⟨(R u95 Z758 95),(R u34 (R u1 Z1663 1) 34),Z2736,Z4079⟩,⟨Z917,(R u98 Z1943 98),(R u108 Z3113 108),Z4163⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1008 82),Z2020,Z3551⟩,⟨(R Z378 u136 136),Z1202,(R u108 Z2256 108),Z3945⟩,⟨(R u108 Z611 108),(R Z1442 u91 91),Z2525,Z4030⟩,⟨Z792,Z1789,(R (R (R Z2881 u55 55) u64 64) u184 184),Z4115⟩⟩,⟨⟨(R u1 Z213 1),Z1064,Z2054,Z3847⟩,⟨Z405,Z1231,(R u108 Z2275 108),Z3963⟩,⟨Z653,Z1513,Z2636,(R Z4047 u91 91)⟩,⟨Z817,(R u108 (R u98 Z1840 98) 108),(R (R Z2959 u123 123) u125 125),Z4131⟩⟩,⟨⟨Z277,(R u82 Z1114 82),Z2103,Z3907⟩,⟨Z491,(R u18 Z1293 18),Z2331,(R Z3980 u126 126)⟩,⟨Z702,(R u127 (R u95 Z1599 95) 127),Z2682,(R Z4064 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1900 u97 97),(R u63 (R u59 Z3024 59) 63),Z4150⟩⟩,⟨⟨Z330,(R u95 Z1166 95),(R u98 Z2160 98),Z3926⟩,⟨Z547,Z1394,(R Z2379 u126 126),Z4010⟩,⟨(R Z772 u111 111),(R u34 (R Z1729 u2 2) 34),(R (R Z2750 u119 119) u125 125),Z4091⟩,⟨Z941,(R u98 Z1950 98),(R (R (R Z3200 u61 61) u64 64) u190 190),(R Z4167 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1021,Z2039,Z3613⟩,⟨Z385,Z1216,(R u108 Z2261 108),Z3950⟩,⟨Z622,(R (R (R Z1471 u31 31) u61 61) u157 157),(R u34 (R u18 Z2551 18) 34),(R Z4034 u91 91)⟩,⟨Z796,(R Z1794 u97 97),Z2904,Z4119⟩⟩,⟨⟨(R u65 Z227 65),Z1072,Z2058,Z3855⟩,⟨(R u65 Z437 65),Z1248,(R (R (R Z2299 u47 47) u61 61) u173 173),Z3967⟩,⟨Z660,Z1529,(R (R Z2646 u119 119) u123 123),Z4051⟩,⟨Z821,Z1874,(R (R Z2964 u123 123) u125 125),Z4136⟩⟩,⟨⟨Z293,(R u82 Z1121 82),(R Z2112 u97 97),Z3913⟩,⟨Z504,(R u82 Z1319 82),Z2341,Z3985⟩,⟨Z717,(R (R (R Z1629 u31 31) u64 64) u160 160),Z2696,Z4069⟩,⟨(R u82 Z903 82),Z1905,(R u63 (R u59 Z3031 59) 63),Z4154⟩⟩,⟨⟨Z334,Z1184,(R u59 Z2184 59),Z3931⟩,⟨(R Z562 u91 91),Z1406,Z2450,(R Z4017 u91 91)⟩,⟨Z780,(R u98 Z1739 98),Z2767,(R Z4101 u126 126)⟩,⟨(R Z964 u91 91),(R (R (R Z1982 u47 47) u55 55) u167 167),Z3319,(R Z964 u91 91)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
