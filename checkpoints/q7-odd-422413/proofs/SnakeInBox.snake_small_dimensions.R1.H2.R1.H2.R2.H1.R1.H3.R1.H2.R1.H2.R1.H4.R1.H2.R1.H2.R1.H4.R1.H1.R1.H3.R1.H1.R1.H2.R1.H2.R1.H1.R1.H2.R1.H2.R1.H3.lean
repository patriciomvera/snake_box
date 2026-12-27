import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s2577122 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 128655343566906) (lf 548871) (lf 548871)) (lf 8633913990596238000266) (lf 7584096335) (lf 139104664330421)) (node (node (lf 14161436819) (lf 16913309820) (lf 14161436819) (lf 14161436819)) (lf 12148170901) (lf 136904298930329) (lf 3309861)) (node (lf 120409073885339) (lf 102816351084699) (lf 193520556802136) (lf 3506539)) (node (lf 417827) (lf 696387) (lf 1071985919098699946) (lf 123155906297886))) (node (node (node (lf 11208351879) (lf 13825065027) (lf 11208351879) (lf 11208351879)) (lf 1433647) (lf 8929206032956583854226) (lf 136905641238713)) (node (lf 10268893331) (lf 3691307031) (lf 999920078253801626) (lf 3391803)) (node (lf 1279072875734867994) (lf 68723839311917) (lf 958565) (lf 3375485)) (node (lf 1876149) (lf 1646791) (lf 8855504637150434525356) (lf 13825064995))) (node (node (node (lf 13624369291) (lf 16913031292) (lf 13624369291) (lf 13624369291)) (lf 132503030849705) (lf 14967054547) (lf 139104127525053)) (node (lf 31337759301653) (lf 66524816023593) (lf 123709890978005) (lf 3342661)) (node (lf 8117414157133615890572) (lf 139101174472861) (lf 130857454813350) (lf 123155503644696)) (node (lf 1384489) (lf 113813212455051) (lf 132507124990184) (lf 100067235512366))) (node (node (node (lf 927828394254614662) (lf 136354072559706) (lf 927828394254614662) (lf 927828394254614662)) (lf 133602945179827) (lf 66526963769429) (lf 3547567)) (node (lf 1269787) (lf 136902151184553) (lf 9298167940976811344076) (lf 3539291)) (node (lf 106113677910173) (lf 106115557105825) (lf 136904835670185) (lf 123155772080156)) (node (lf 58827831894059) (lf 15906480331) (lf 134156727763122) (lf 123157516910646)))) (node (node (node (node (lf 1204359) (lf 138550948364346) (lf 1204359) (lf 1204359)) (lf 7315365933) (lf 794701) (lf 9298276040562678857908)) (node (node (lf 954862087250813074) (lf 138554169589866) (lf 954862087250813074) (lf 954862087250813074)) (lf 16443187381) (lf 1558296054712647754) (lf 3309863)) (node (lf 120407194820747) (lf 103366643761306) (lf 123709958095064) (lf 3285391)) (node (lf 1466531) (lf 1745091) (lf 110016382146554406048989228) (lf 131951999451166))) (node (node (node (lf 13356032135) (lf 15033172035) (lf 13356032135) (lf 13356032135)) (lf 166029410254886) (lf 7852466261) (lf 136905574121656)) (node (lf 100615582834823) (lf 100617327796375) (lf 53332555817037) (lf 3277117)) (node (lf 103914386186389) (lf 106115557187757) (lf 2007269) (lf 3506557)) (node (lf 30239724199943) (lf 13893165191) (lf 1974511) (lf 15033172003))) (node (node (node (lf 112711552835723) (lf 15369617486) (lf 112711552835723) (lf 112711552835723)) (lf 864788446912544936) (lf 14967054487) (lf 139104060407996)) (node (lf 101715631349911) (lf 101717107974297) (lf 139103053766869) (lf 3359055)) (node (lf 157232243359766) (lf 9298023808194401697964) (lf 1908841) (lf 133051108442136)) (node (lf 11879653543) (lf 129207314800843) (lf 132507124957360) (lf 113261375242286))) (node (node (node (lf 7600842271574514024582) (lf 128657893703776) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 133603213631667) (lf 15101272277) (lf 3424537)) (node (lf 50029859659795) (lf 9150449853405433594024) (lf 9298154428528259072156) (lf 3490145)) (node (lf 123708011454623) (lf 106115489988768) (lf 1630362445917470794) (lf 133051376877596)) (node (lf 96218878664843) (lf 15906480269) (lf 68727597867123) (lf 131953610063926)))) (node (node (node (node (lf 1335435) (lf 119859653066816) (lf 1335435) (lf 1335435)) (lf 15906218155) (lf 14698586323) (lf 205616728391734)) (node (node (lf 17044108140563) (lf 136355683172466) (lf 17044108140563) (lf 17044108140563)) (lf 9002857885867424759956) (lf 122610379350219) (lf 3408175)) (node (lf 6862900449933387776138) (lf 35738222026797) (lf 123709823844512) (lf 3539313)) (node (lf 1384611) (lf 1745101) (lf 132507057873069) (lf 11678277678))) (node (node (node (lf 9597722763) (lf 15705071722) (lf 9597722763) (lf 9597722763)) (lf 792729753094504590) (lf 14295916693) (lf 68727329366109)) (node (lf 10671546515) (lf 101167352037526) (lf 51133398294557) (lf 3473729)) (node (lf 121508719763613) (lf 139100906021045) (lf 16040927431) (lf 86871619387416)) (node (lf 100616656707719) (lf 15638143177) (lf 16040943823) (lf 15704809578))) (node (node (node (lf 96217938911371) (lf 136353267253326) (lf 96217938911371) (lf 96217938911371)) (lf 1080969475564863656) (lf 14161600663) (lf 3162371)) (node (lf 119309428007061) (lf 136902151184567) (lf 139103053766813) (lf 3162451)) (node (lf 88521357582479) (lf 9298023808193998979228) (lf 16175145161) (lf 10940022812)) (node (lf 15637815465) (lf 8043708269824413548682) (lf 7852679219) (lf 133052584837166))) (node (node (node (lf 5570256915) (lf 138553498501216) (lf 5570256915) (lf 5570256915)) (lf 8929043885775664726162) (lf 16711950553) (lf 3408159)) (node (lf 87421711769747) (lf 9150449853405299277976) (lf 15101321375) (lf 3260771)) (node (lf 123708011454617) (lf 614467) (lf 130307900334251) (lf 95668115193886)) (node (lf 129204227498123) (lf 1071978770998051014) (lf 139104933028083) (lf 105565599039546)))) (node (node (node (node (lf 873787397950750854) (lf 131954281152576) (lf 873787397950750854) (lf 873787397950750854)) (lf 12684992653) (lf 16309248211) (lf 8121032761)) (node (lf 30238650327047) (lf 3825655847) (lf 121510733373595) (lf 3162419)) (node (lf 8043618171440365453450) (lf 68723570860061) (lf 8929278099347788546210) (lf 3449251)) (node (lf 1482921) (lf 1630279) (lf 139104396091597) (lf 12483584058))) (node (node (node (lf 10403045515) (lf 16241942642) (lf 10403045515) (lf 10403045515)) (lf 1071952929991475342) (lf 16443482325) (lf 1711436585126035516)) (node (lf 12282224791) (lf 66524816023607) (lf 53332555767837) (lf 3178821)) (node (lf 8117288054694580748428) (lf 106115557138589) (lf 16040878247) (lf 105563317338136)) (node (lf 12282355879) (lf 58829979639883) (lf 16040714415) (lf 16241680498))) (node (node (node (lf 113810124955783) (lf 15369715802) (lf 113810124955783) (lf 113810124955783)) (lf 63225878470707) (lf 118761350283414) (lf 3326211)) (node (lf 7969822190145161576596) (lf 106115288703129) (lf 123709890863261) (lf 3359067)) (node (lf 999887088878043278) (lf 21475369020) (lf 15638012073) (lf 10469531676)) (node (lf 32438747504683) (lf 1679437) (lf 134706483585203) (lf 12214362166))) (node (node (node (lf 12013723795) (lf 16241279077) (lf 12013723795) (lf 12013723795)) (lf 4094107701) (lf 16711884953) (lf 3522847)) (node (lf 102814874558611) (lf 1414163272302936090) (lf 1827023) (lf 3342697)) (node (lf 1008911880453079192) (lf 1663171) (lf 1071986469458690250) (lf 10603749406)) (node (lf 129205167022219) (lf 1071978770998018190) (lf 139104664576181) (lf 119859250413626))))) (node (node (node (node (node (lf 155659) (lf 131953878499386) (lf 155659) (lf 155659)) (lf 1417261) (lf 794703) (lf 9298276040563618513076)) (node (node (lf 7748434236364146507923) (lf 131957099724906) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 16443154611) (lf 136903761928345) (lf 3326245)) (node (lf 102815008776339) (lf 846779546229620890) (lf 123710025212121) (lf 3539307)) (node (lf 811043) (lf 1459221260487196738) (lf 1941613) (lf 10604027934))) (node (node (node (lf 13355835527) (lf 13826023502) (lf 13355835527) (lf 13355835527)) (lf 166029410254886) (lf 1744981) (lf 136905641107641)) (node (lf 87421443301511) (lf 101717107957927) (lf 999919527894007962) (lf 3473723)) (node (lf 88521223397525) (lf 68723839311901) (lf 1876195) (lf 3391869)) (node (lf 1026919682631073954) (lf 13490512007) (lf 9298226494919463764140) (lf 13825761358))) (node (node (node (lf 13624500363) (lf 119860592590926) (lf 13624500363) (lf 13624500363)) (lf 132504104607919) (lf 14564352199) (lf 139104597410012)) (node (lf 5973155865) (lf 66524816023577) (lf 123709890977997) (lf 3211591)) (node (lf 1302559) (lf 139100905971869) (lf 127558517047462) (lf 15369175064)) (node (lf 3825541159) (lf 129207314784459) (lf 1085498367919587504) (lf 105564793733166))) (node (node (node (lf 927837190347636870) (lf 138553095848026) (lf 927837190347636870) (lf 927837190347636870)) (lf 133603213615283) (lf 53332287332377) (lf 3383707)) (node (lf 32437673631771) (lf 136902151184537) (lf 8265136760400524181660) (lf 3318163)) (node (lf 123705863954589) (lf 869298094524989600) (lf 9150666052578913616040) (lf 15369207836)) (node (lf 58827026554891) (lf 13758980237) (lf 1099011914909499570) (lf 12214640694)))) (node (node (node (node (lf 1335431) (lf 12885450816) (lf 1335431) (lf 1335431)) (lf 11879686315) (lf 925793) (lf 991347)) (node (node (lf 954862087519248530) (lf 133057014022256) (lf 954862087519248530) (lf 954862087519248530)) (lf 12685058197) (lf 1558296054712647706) (lf 3162411)) (node (lf 120409073901723) (lf 102816283967642) (lf 1013431976714764448) (lf 3375473)) (node (lf 1859747) (lf 1679561) (lf 110016824881924623227781164) (lf 133051511095326))) (node (node (node (lf 891803995751956615) (lf 15033983072) (lf 891803995751956615) (lf 891803995751956615)) (lf 97318524510375) (lf 14564368595) (lf 136905573990584)) (node (lf 10268893319) (lf 101167352135846) (lf 68725987057755) (lf 3350935)) (node (lf 121506572230805) (lf 106115557187741) (lf 16040927459) (lf 3539325)) (node (lf 10846928731713944436742) (lf 1630343) (lf 16175194319) (lf 15033720928))) (node (node (node (lf 112711552966797) (lf 128656685744206) (lf 112711552966797) (lf 112711552966797)) (lf 1080961229026328744) (lf 14564253847) (lf 1139544861982818492)) (node (lf 119307817394327) (lf 136901614297269) (lf 121510733455517) (lf 3408207)) (node (lf 19193389082) (lf 9298023808194401697948) (lf 66528037642281) (lf 136349643374616)) (node (lf 12416524455) (lf 120410416439435) (lf 132506990739632) (lf 123156980039726))) (node (node (node (lf 1204243) (lf 131956428636256) (lf 1204243) (lf 1204243)) (lf 133602945163411) (lf 16711885013) (lf 3490077)) (node (lf 50029859659787) (lf 9150449853405433594008) (lf 15101321435) (lf 3514795)) (node (lf 106113677893785) (lf 106115221553312) (lf 1630362445917470762) (lf 136349911810076)) (node (lf 129204361732267) (lf 1062970472097464460) (lf 68727329415253) (lf 133053121708086)))) (node (node (node (node (lf 1597579) (lf 123158187999296) (lf 1597579) (lf 1597579)) (lf 12685025453) (lf 16309199059) (lf 2039929)) (node (node (lf 17044108140551) (lf 138554706460786) (lf 17044108140551) (lf 17044108140551)) (lf 1499191) (lf 122610379350171) (lf 3457327)) (node (lf 8043492070650799079562) (lf 35738222026781) (lf 1859683) (lf 3309941)) (node (lf 1417379) (lf 1876173) (lf 139104127639757) (lf 12214255651))) (node (node (node (lf 10403029131) (lf 16107044931) (lf 10403029131) (lf 10403029131)) (lf 1071953480082866342) (lf 14832836821) (lf 1711436585663037532)) (node (lf 12282159251) (lf 100617260679318) (lf 51133398229021) (lf 3506497)) (node (lf 121506572181645) (lf 103916399599773) (lf 16040927399) (lf 10939990040)) (node (lf 12282306727) (lf 127557845983430) (lf 16040943791) (lf 16107044899))) (node (node (node (lf 113810124955787) (lf 138552290541646) (lf 113810124955787) (lf 113810124955787)) (lf 1466419) (lf 14966907031) (lf 3187075)) (node (lf 119309428072601) (lf 101717107875993) (lf 139103322218709) (lf 3277139)) (node (lf 122606352326807) (lf 1581121) (lf 16175145129) (lf 100066027552796)) (node (lf 15637881001) (lf 8634004080183119200394) (lf 64329148424243) (lf 136351119769646))) (node (node (node (lf 5570453523) (lf 15705350250) (lf 5570453523) (lf 5570453523)) (lf 8929061900174174208146) (lf 15101272217) (lf 3440927)) (node (lf 87421711769739) (lf 1531963) (lf 1827035) (lf 3342691)) (node (lf 864779649745649816) (lf 680003) (lf 130307900137643) (lf 100066161770526)) (node (lf 102816082649227) (lf 999912930287337614) (lf 136905641320661) (lf 12482797626)))) (node (node (node (node (lf 1105927) (lf 133053792796736) (lf 1105927) (lf 1105927)) (lf 15906349229) (lf 14698569875) (lf 8120901689)) (node (lf 10256632912558071889926) (lf 3825655831) (lf 999920078253867210) (lf 3326259)) (node (lf 8043618172539877081226) (lf 35738221977629) (lf 827491) (lf 3539321)) (node (lf 1876137) (lf 179225160597510) (lf 139104396091565) (lf 12886237248))) (node (node (node (lf 11476787339) (lf 16643981379) (lf 11476787339) (lf 11476787339)) (lf 106114751783085) (lf 14832803989) (lf 139104664527069)) (node (lf 12282159239) (lf 66524279136281) (lf 68725987057741) (lf 3195205)) (node (lf 8117414157133615939732) (lf 139101174472885) (lf 15235342503) (lf 13087473688)) (node (lf 11745419399) (lf 99740291179273090748661770) (lf 1974385) (lf 16643981347))) (node (node (node (lf 113811198697607) (lf 128657491050586) (lf 113811198697607) (lf 113811198697607)) (lf 92487031301390908245950482) (lf 122060287819926) (lf 3350935)) (node (lf 972878684850667668) (lf 136902151184565) (lf 139103322218653) (lf 3391835)) (node (lf 999887088878010510) (lf 21475369016) (lf 136905372803273) (lf 13087506460)) (node (lf 58827026571307) (lf 630859) (lf 133605898215603) (lf 13087719478))) (node (node (node (lf 14161207443) (lf 16242221170) (lf 14161207443) (lf 14161207443)) (lf 7852236853) (lf 136904298930389) (lf 3178789)) (node (lf 120407060603027) (lf 1414162721943142426) (lf 1826975) (lf 3359083)) (node (lf 1008911880453062808) (lf 1728707) (lf 1071986469458690218) (lf 13087522846)) (node (lf 6862972516324592599178) (lf 8781650092016033906830) (lf 134706483601589) (lf 123157785346106))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133053390143546) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 925775) (lf 9150688575524852891828)) (node (node (lf 99516339658901) (lf 133056611369066) (lf 99516339658901) (lf 99516339658901)) (lf 12685090997) (lf 9150593986187708924056) (lf 3162407)) (node (lf 120407194820755) (lf 103366643826858) (lf 123710025212065) (lf 3260781)) (node (lf 1368227) (lf 1646787) (lf 68727060930667) (lf 15369224222))) (node (node (node (lf 11208417415) (lf 14630469699) (lf 11208417415) (lf 11208417415)) (lf 20267261994) (lf 5973385299) (lf 136904835801273)) (node (lf 100615985504407) (lf 101717107957911) (lf 1810525) (lf 3506491)) (node (lf 103914654638235) (lf 95509714816837451367415836) (lf 1908965) (lf 3416479)) (node (lf 1368103) (lf 1695943) (lf 9298240007367613317292) (lf 14630469667))) (node (node (node (lf 7453250302387237781643) (lf 123159127523406) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132504104607917) (lf 14564352151) (lf 139104597409980)) (node (lf 10330573028832560988180) (lf 94300641405253634983526424) (lf 139103322218715) (lf 3342663)) (node (lf 157232243359766) (lf 139100905906333) (lf 130857454583974) (lf 128653061865496)) (node (lf 7046766631) (lf 120410282221707) (lf 1085498367919587504) (lf 11677491246))) (node (node (node (lf 927837191354310794) (lf 15033213024) (lf 927837191354310794) (lf 927837191354310794)) (lf 133602810945683) (lf 66526963769369) (lf 3162391)) (node (lf 50029859676187) (lf 136901614182553) (lf 9298167940976811344028) (lf 3375457)) (node (lf 106113677910169) (lf 106115490054320) (lf 1925227) (lf 128653330300956)) (node (lf 90068884532266470469812234) (lf 15906611405) (lf 133605831098546) (lf 15369420854)))) (node (node (node (node (lf 1597575) (lf 13087801408) (lf 1597575) (lf 1597575)) (lf 12684992683) (lf 1728595) (lf 991287)) (node (node (lf 954862087519273109) (lf 136355548954736) (lf 954862087519273109) (lf 954862087519273109)) (lf 16443220149) (lf 1558296054712582170) (lf 3309867)) (node (lf 120409073868947) (lf 1548349) (lf 123709958095008) (lf 3457393)) (node (lf 368681) (lf 1745097) (lf 139104396091627) (lf 136350046027806))) (node (node (node (lf 1138699) (lf 1876163) (lf 1138699) (lf 1138699)) (lf 97318524510351) (lf 14832804051) (lf 136904768684216)) (node (lf 12282175639) (lf 101167352135830) (lf 53332555816989) (lf 3375425)) (node (lf 121508719730843) (lf 139101174472891) (lf 15638225095) (lf 3383707)) (node (lf 100617059377319) (lf 14564270279) (lf 16175194287) (lf 1876131))) (node (node (node (lf 112161729912970) (lf 131955220676686) (lf 112161729912970) (lf 112161729912970)) (lf 1080969475564880044) (lf 14967005383) (lf 1958111)) (node (lf 101715631349909) (lf 106115288719529) (lf 139103053766861) (lf 3457359)) (node (lf 19193389078) (lf 9298023808194401632412) (lf 1621361843598295080) (lf 138548666662936)) (node (lf 15637749927) (lf 129207314768011) (lf 1990771) (lf 15369355310))) (node (node (node (lf 1812127763) (lf 133055940280416) (lf 1812127763) (lf 1812127763)) (lf 133603213598867) (lf 14564368537) (lf 3522845)) (node (lf 50031738740763) (lf 9150418326558640242840) (lf 1843423) (lf 3539297)) (node (lf 123705863938201) (lf 1597507) (lf 1630362445917274154) (lf 138548935098396)) (node (lf 102815948431499) (lf 1695823) (lf 68727597867061) (lf 136351656640566)))) (node (node (node (node (lf 1335443) (lf 15369502784) (lf 1335443) (lf 1335443)) (lf 11879686285) (lf 14295916691) (lf 8121131097)) (node (node (lf 30238650343447) (lf 138555109113976) (lf 30238650343447) (lf 30238650343447)) (lf 3825655859) (lf 121510733439179) (lf 3506479)) (node (lf 8043618172539944263826) (lf 68723839311931) (lf 13060808269526108487714) (lf 3342709)) (node (lf 1482915) (lf 1876181) (lf 139104127639725) (lf 12215148598))) (node (node (node (lf 11476770955) (lf 16107724912) (lf 11476770955) (lf 11476770955)) (lf 1071953480082866318) (lf 16443449557) (lf 1711436585663037500)) (node (lf 100615985488007) (lf 1515577) (lf 68725718605853) (lf 3522881)) (node (lf 121508719730837) (lf 139100906021037) (lf 15637995687) (lf 100065759117336)) (node (lf 11342766215) (lf 1663051) (lf 1958095) (lf 16107462768))) (node (node (node (lf 113811198697611) (lf 123159932829786) (lf 113811198697611) (lf 113811198697611)) (lf 32439284441139) (lf 122060287918278) (lf 3195139)) (node (lf 828750302635278484) (lf 136901614297257) (lf 123709890928797) (lf 3342675)) (node (lf 122606352326799) (lf 175926223011896) (lf 16712016073) (lf 102265050841116)) (node (lf 1044936280432255142) (lf 8634058123378647646346) (lf 134706483716307) (lf 102266795671606))) (node (node (node (lf 12013707411) (lf 16107044965) (lf 12013707411) (lf 12013707411)) (lf 1482805) (lf 16711885001) (lf 3473695)) (node (lf 102815008792731) (lf 1414163272303001642) (lf 14967070927) (lf 3178857)) (node (lf 1008894837821505688) (lf 811075) (lf 131407411962027) (lf 102265185058846)) (node (lf 129205167055019) (lf 1071970524325265550) (lf 136905641320629) (lf 13087752250)))) (node (node (node (node (lf 2617434119) (lf 136352327729216) (lf 2617434119) (lf 2617434119)) (lf 15906218125) (lf 16309182611) (lf 13872496542763149099064)) (node (lf 87421443301523) (lf 3691405351) (lf 8191345281055680184474) (lf 3211577)) (node (lf 51131384569877) (lf 68723839311925) (lf 860261) (lf 3187075)) (node (lf 1482925) (lf 13893181639) (lf 132507057627309) (lf 1335363))) (node (node (node (lf 13624270987) (lf 16644595832) (lf 13624270987) (lf 13624270987)) (lf 132503030849709) (lf 16443416725) (lf 139104664527037)) (node (lf 6715326495144419672198) (lf 35737953542169) (lf 53332555702301) (lf 3260741)) (node (lf 8117414157133615939724) (lf 106115557073053) (lf 16040648871) (lf 113259898847256)) (node (lf 12282290311) (lf 120410416455883) (lf 202317723697256) (lf 16644333688))) (node (node (node (lf 113811198828687) (lf 131956025983066) (lf 113811198828687) (lf 113811198828687)) (lf 102816619602099) (lf 122059885166742) (lf 3482023)) (node (lf 972878685320454294) (lf 136901614280857) (lf 139103053717661) (lf 3473755)) (node (lf 999886538786652302) (lf 175926223011896) (lf 136905372803241) (lf 113260167282716)) (node (lf 58827831877675) (lf 893005) (lf 134156727894226) (lf 113261912113206))) (node (node (node (lf 12013756563) (lf 16643981413) (lf 12013756563) (lf 12013756563)) (lf 12416622771) (lf 136904298930377) (lf 3195173)) (node (lf 102814874558603) (lf 103916399648939) (lf 14966972575) (lf 3391851)) (node (lf 319523) (lf 1859779) (lf 1071986469458493610) (lf 113260301500446)) (node (lf 8633913991695816810658) (lf 6510207053) (lf 139104933028053) (lf 12483076154))))) (node (node (node (node (node (lf 1138823) (lf 136351925076026) (lf 1138823) (lf 1138823)) (lf 7315234859) (lf 7584096333) (lf 9298262528114529304756)) (node (node (lf 117108525703317) (lf 136355146301546) (lf 117108525703317) (lf 117108525703317)) (lf 12416622741) (lf 1794139) (lf 3211559)) (node (lf 102815008776331) (lf 103366643826842) (lf 123709890961569) (lf 3309933)) (node (lf 1400995) (lf 1679555) (lf 68726792478797) (lf 128653464518686))) (node (node (node (lf 13355901063) (lf 14631329882) (lf 13355901063) (lf 13355901063)) (lf 20267261990) (lf 7852433491) (lf 136905574121688)) (node (lf 10671562903) (lf 101717107859607) (lf 53332555817045) (lf 3522875)) (node (lf 121506840682651) (lf 106115557187765) (lf 1941733) (lf 3473789)) (node (lf 30239724216359) (lf 13893165191) (lf 16175194347) (lf 14631067738))) (node (node (node (lf 95118293049483) (lf 13825253454) (lf 95118293049483) (lf 95118293049483)) (lf 132504104607913) (lf 14967054535) (lf 139104597278908)) (node (lf 101715094462613) (lf 106115288719541) (lf 123709890977949) (lf 3162443)) (node (lf 157232243359766) (lf 7084401006900703232156) (lf 130857051930790) (lf 131951596797976)) (node (lf 7046897705) (lf 129206375243915) (lf 132507124990128) (lf 13087653934))) (node (node (node (lf 927837191354310790) (lf 15369764960) (lf 927837191354310790) (lf 927837191354310790)) (lf 102816619585683) (lf 1549304248486494232) (lf 3211543)) (node (lf 50031738724379) (lf 7084382990303170461848) (lf 9298167940976811278492) (lf 3408225)) (node (lf 123705863954585) (lf 106115490054304) (lf 59930564976683) (lf 131951865233436)) (node (lf 102816082665643) (lf 14832738445) (lf 2007157) (lf 128655075131446)))) (node (node (node (node (lf 1204363) (lf 113262583201856) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 12470512450370236071954) (lf 942135)) (node (node (lf 1237015) (lf 138554572243056) (lf 1237015) (lf 1237015)) (lf 16443154581) (lf 1558295504352788506) (lf 3359023)) (node (lf 120409073868939) (lf 35738222026805) (lf 123709958062240) (lf 3482023)) (node (lf 10773348927599370633250) (lf 1876169) (lf 132507057873101) (lf 138549069316126))) (node (node (node (lf 2885902347) (lf 15704342595) (lf 2885902347) (lf 2885902347)) (lf 96218744414351) (lf 16443416787) (lf 2072701)) (node (lf 100615985488019) (lf 828762948696850582) (lf 68725718605909) (lf 3408193)) (node (lf 103914654638229) (lf 103916399665309) (lf 15638225063) (lf 85772107743256)) (node (lf 11745435815) (lf 15638012103) (lf 1958123) (lf 15704342563))) (node (node (node (lf 112161730035853) (lf 133054732320846) (lf 112161730035853) (lf 112161730035853)) (lf 1080969475564880040) (lf 14967005335) (lf 1949918)) (node (lf 119307817394325) (lf 106115288719513) (lf 121510733389981) (lf 3539279)) (node (lf 122606352326811) (lf 9298010295745849426076) (lf 16712081641) (lf 86871887822876)) (node (lf 12416589993) (lf 8634058124478226456770) (lf 7852679251) (lf 131953073193006))) (node (node (node (lf 3422740499) (lf 136354475212896) (lf 3422740499) (lf 3422740499)) (lf 6863008549520194945170) (lf 15101272265) (lf 3359007)) (node (lf 50031738707987) (lf 9150449853405433495704) (lf 15101321423) (lf 3162467)) (node (lf 123708011454621) (lf 581699) (lf 1630361895557480490) (lf 10940039198)) (node (lf 129205167038635) (lf 183623744045126) (lf 112434528969722038816768052) (lf 138550679928886)))) (node (node (node (node (lf 1597587) (lf 128655746220096) (lf 1597587) (lf 1597587)) (lf 15906250925) (lf 133605361361107) (lf 8121131065)) (node (lf 30238650327059) (lf 31339772698647) (lf 121510733439131) (lf 3522863)) (node (lf 8043618172539944263818) (lf 68723570860077) (lf 16309379299) (lf 3309943)) (node (lf 1417385) (lf 1026937276964864194) (lf 130307900154029) (lf 12482723875))) (node (node (node (lf 13624254603) (lf 16241279043) (lf 13624254603) (lf 13624254603)) (lf 1071953480082833550) (lf 14564368533) (lf 1711436585662906428)) (node (lf 10671546503) (lf 35737953558553) (lf 68725987057749) (lf 3547567)) (node (lf 6936696433977169445004) (lf 139100906021021) (lf 16040878279) (lf 102264782405656)) (node (lf 100617059360903) (lf 50033081294923) (lf 1958063) (lf 16241279011))) (node (node (node (lf 96217938911367) (lf 14630559834) (lf 96217938911367) (lf 96217938911367)) (lf 32439284424723) (lf 122060287918230) (lf 3293443)) (node (lf 972865490711134356) (lf 136901614297241) (lf 139103322218701) (lf 3277145)) (node (lf 999887088878043286) (lf 175926223011896) (lf 16712016041) (lf 105563585773596)) (node (lf 1400875) (lf 8634058124478159274122) (lf 134706483716275) (lf 105565330604086))) (node (node (node (lf 10403111059) (lf 16108003440) (lf 10403111059) (lf 10403111059)) (lf 7852171315) (lf 14564270233) (lf 3490079)) (node (lf 120407194837147) (lf 1414163272303001626) (lf 14967070879) (lf 3211625)) (node (lf 1008911880453079196) (lf 1630403) (lf 129207851638955) (lf 105563719991326)) (node (lf 129204361715851) (lf 1071978770998050958) (lf 139104664576213) (lf 113262180548666)))) (node (node (node (node (lf 10134610055) (lf 138551351017536) (lf 10134610055) (lf 10134610055)) (lf 8707709976289488486540) (lf 133605361344659) (lf 136905641238745)) (node (lf 100615582834835) (lf 3691405335) (lf 999920078253867162) (lf 3359035)) (node (lf 10478164998020038606868) (lf 35738221912093) (lf 893029) (lf 3219847)) (node (lf 1876141) (lf 13893181639) (lf 139104127393965) (lf 1597603))) (node (node (node (lf 11476885643) (lf 16912449603) (lf 11476885643) (lf 11476885643)) (lf 106114751783081) (lf 9003002018649834406036) (lf 139104664395965)) (node (lf 1253401) (lf 35737953443865) (lf 68725987057693) (lf 3293509)) (node (lf 8117414155484147122316) (lf 139101174472877) (lf 130857454813382) (lf 119856968712216)) (node (lf 6715398561535624495238) (lf 129206509478091) (lf 132507057856689) (lf 16912769148))) (node (node (node (lf 783713206178758790) (lf 133055537627226) (lf 783713206178758790) (lf 783713206178758790)) (lf 100617462112403) (lf 1777753) (lf 3514795)) (node (lf 972878685320454292) (lf 106115288604825) (lf 139103053652125) (lf 3490139)) (node (lf 88521357631641) (lf 106115557171377) (lf 132506789159081) (lf 119857237147676)) (node (lf 32438747488267) (lf 14832738507) (lf 134156727894194) (lf 119858981978166))) (node (node (node (lf 14161240211) (lf 16644874360) (lf 14161240211) (lf 14161240211)) (lf 12685058227) (lf 123709622395033) (lf 3260709)) (node (lf 120407060603019) (lf 103916399648923) (lf 1843297) (lf 3457387)) (node (lf 352291) (lf 630851) (lf 1062978719843958954) (lf 119857371365406)) (node (lf 8633859947400709554314) (lf 7583948877) (lf 139104933028021) (lf 15369453626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1ab444bc72d0cdd 0xfda44dc1491133 0x83c1f5489d8076 0x228639686ac913f) (w 0x1d1a451c89906b1 0x2296446886b08ca 0x1ad2453c0ed0291 0x22a61ad86b58cc2)) (q (w 0x19dc1ad865f0d65 0x22b607083069157 0x14fa457c01f07f1 0x11dc1cb48b18a2e) (w 0x22ce396868e88ef 0x53445ac8970dc9 0x1a7e396869e916f 0x1a3a45cc40b0f11))) (q (q (w 0xdf42bc48bb9142 0xad415648bd86f2 0x23061d283f0917f 0x1c2a461c1cd0ac5) (w 0xf41fc48c58e5a 0x23261f58396918f 0x19e2465c03907ed 0x7d411c46798cc2)) (q (w 0x3840eb8308919b 0x19bc347814b044a 0x102c43748cf8cc6 0x234e459870a91a3) (w 0x235642e84ad0ecd 0x235e331868f0449 0x2366349870f0ce9 0x116a46dc3130ecd)))) (q (q (q (w 0x3b40a548dd8156 0x23860d987e891bf 0x1dd4471c1e10449 0x9b400c48e58ee2) (w 0x145c42f48e78312 0x1c7434c48e98c16 0x1a660c7825b0cf6 0xd52475c0b902b9)) (q (w 0xa2430448ed862a 0x152e2a585bc91df 0x15f2478c23d0b85 0x8f42c88235007a) (w 0xc3445648f383d6 0x1ab433a83570296 0x1a3c34986630cba 0x22b604a814c8d1f))) (q (q (w 0x191247ac27d04dd 0x1ab247bc20d0422 0xd5c17a88f98d3e 0x16342e048fb862a) (w 0x23fe275850c91fb 0x153c480c1b90a81 0x20643e187d70b52 0x11e43164903903a)) (q (w 0x241e2f885e0920b 0x22661ac88990299 0x143a484c2d90345 0x1c94373490b88fe) (w 0x29c0ad490d8e46 0x24463318720921f 0x1acc374c6eb0dd1 0x245638786cc9227))))) (q (q (q (q (w 0x19ba48bc24706d5 0x1c9435749119222 0x246e1ac89198e46 0x1b9448ec72d0db1) (w 0x248632f86a4923f 0x19c4491c7250d41 0x248649086de924b 0x1e9e41387a70031)) (q (w 0x62493c91d0e41 0x62420c7bf1082 0x623cdc80d0f36 0x623d5c7ab1056) (w 0xe5a3ccc7f50f32 0xda2494c4d709a6 0x24ae19f8649042e 0x1282484c2df1211))) (q (q (w 0x11da496c4cd077a 0x6e4119446d88da 0x24be20c845488ef 0x89c349c65d0d25) (w 0xd1c32249318d62 0x67c0d085270a52 0x45c00781149267 0x4c00b8110822b)) (q (w 0x1eb63d68018822f 0x24d61bc837b0935 0x190a49bc25305ed 0x19ba49cc5270a52) (w 0x18343ee466f918a 0x1e5400c48c590a2 0x198434b47958fb6 0x24ee11d83688d2f)))) (q (q (q (w 0x6e4159493d867e 0x25062668396927f 0x19da4a1c7250e45 0x11e431549458cbe) (w 0x25260e681a2928f 0x63c34e871f0cf9 0x41c02981588cfb 0x22043df89088d3b)) (q (w 0x68a4a5c329065a 0x197c34a494d8476 0xe0a32fc677044e 0x62418246778d72) (w 0x14a4322494f830e 0x253c48489518a4e 0x22043df81a29213 0xb6416f89090f7f))) (q (q (w 0x254e278864e929f 0x25563b9860d0f19 0x196e0c7865b0d05 0x55a341c0390471) (w 0x18aa4abc103013a 0x13b432749598be2 0x253611f894c92b7 0xca41b2820b0609)) (q (w 0x14a42fa894892bb 0x25260c2862b0c5a 0xc1a4afc5290bbd 0xfc1824961865a) (w 0xec1854963860e 0x259e489835892cb 0x25a63e581f30f55 0x1e6a4b5c41b08ad)))))) (q (q (q (q (q (w 0x1443e4496d80a6 0x624159496f80a6 0x7d41194971830a 0x25b64b6880e92e7) (w 0x25d61bb837b08b9 0x25de40e860b1035 0x25e63eb860d1039 0x1f844bdc60d10dd)) (q (w 0x25fe121836492fb 0x15ea4c0c5f10bbd 0x24c41ac49838a2e 0x261e277864e930b) (w 0x1b6a364c72d0d91 0x145c2f249898e4a 0x263649485089317 0xfe24c7c54f111d))) (q (q (w 0x17c43134991874a 0x265648a86749327 0x265e0d785530a89 0xda24ccc05507f1) (w 0x267619f899b848a 0x267e0c281890555 0xfe41f8803d00bd 0x253413f82aa9343)) (q (w 0x126a4a6c99f0372 0x16dc2a2499f8796 0x6e411c49a38372 0xc54189876c934b) (w 0x1da41898804934f 0x1d9419188889353 0xddc1be85469357 0x22ae455814c935b)))) (q (q (q (w 0xc22162c67d0589 0x19f632681f30d06 0x1a0e3c887c70031 0x1e464ba89710031) (w 0x1e8e41187a30031 0x2152045c2810115 0x17723e3c76101ca 0x5324b8c5230a52)) (q (w 0x115a4d7c22711b2 0x8fc11b4415882a 0x97418249b1835a 0x14a431449b3864e) (w 0x99c15649b58a4a 0xec42e449b7813e 0x26ee32e870c9373 0x1d8443884b510a9))) (q (q (w 0x26fe2a883b2937b 0x2706106821b0af9 0xfe2396c72d0df5 0x78417c49c38752) (w 0x66417549c58632 0x67417642eb85de 0x24c41ad42ef832e 0x234e46985bc938f)) (q (w 0xfc237dc8a10df5 0xd5a4e4c37706f2 0x149c2d149cb9232 0x9f41428306939b) (w 0x27463568356939f 0x274e1ab88f905ed 0x19ec4eac71d0ca1 0x5124ebc18f000a))))) (q (q (q (q (w 0x1ab41ac49d9928a 0x2776191835893b7 0x277e11288bb06b1 0x194632986510009) (w 0x802329c6930445 0x1c9434849e18416 0xd62350c6a113c7 0xc341ab49e5862a)) (q (w 0xadc15c874a93cf 0x27ae47c835693d3 0xd9247cc8f905f1 0x65c0cc8247069e) (w 0x201c0f087d293db 0x27c6085849e93df 0x18e2330c6610d4d 0xc6431b46a78b06))) (q (q (w 0x27d634f872093e7 0x18ca4fbc05902b5 0x1042c049f9897e 0x101443549fb807e) (w 0xec01e858093fb 0x280615c835a93ff 0x1ac2501c40b1099 0x10e4271465d8cba)) (q (w 0x197632e870c940b 0x2502386c58d0c85 0x281e24d89418992 0xfc2504ca031089) (w 0x10d43024a0b873a 0x283e38786fe941b 0x2846324828d0c85 0x284e10682130469)))) (q (q (q (w 0x1bf250ac1e10ad9 0xb341b24a178e4a 0x286e2a885c09433 0x222a37ec9e30df9) (w 0x10e432449e38816 0xde41bd84a2943b 0x1b4638e86d0943f 0x1c743634a218d72)) (q (w 0x288e0b481568d8f 0x1e22512c32d0c8d 0x161431c4a278b92 0xaee15d881c9453) (w 0x28ae215842d0a11 0x128a516c4051031 0x234c1134a2f8832 0x16d41d283fa91a7))) (q (q (w 0x23062da88c087f7 0x1172518c4c3072d 0xe5a519c0250052 0x1644b64a358866) (w 0x4140ae496d901e 0x11a42378396946f 0x28ee2d5864e9473 0x143251ec3a708b9)) (q (w 0x11f41cb4a3f82c6 0x290e0cb82f09483 0x181a522c42d072d 0x291e313862d0512) (w 0x932524c4c11461 0x18b2126c24f032e 0x7dc11c424f8a92 0x293634982249497))))))) (q (q (q (q (q (q (w 0x1cce39d87330031 0x293e1b5828506d1 0x29460cc819d0496 0x198e33187210c71) (w 0xe0c00289d50d71 0x9bc13f836693ab 0x95c4eb4a5391ea 0xa34304425784aa)) (q (w 0xcf409b4a558c7e 0x64400c4a57808e 0xd9c0e782ec8323 0x9a41854a5986d2) (w 0x2976194830894b7 0x297e1b5821306cd 0x190a530c30d0c91 0x259c2804a63886a))) (q (q (w 0x13941c884e692cf 0x139e13482b289cb 0x1f3a532c41908ad 0x2372533c7c9080a) (w 0x10e42ee48dd88da 0x13c40b3895694d3 0x158423a862692af 0x189c0e9862a8ac3)) (q (w 0x11741d6845694d7 0x260e2d7898294db 0x524537c8b50a01 0x128c1ef849e94e3) (w 0x1f417f811094e7 0x29de13485e494eb 0x52a53cc7250ce1 0x145c2ee4a7b924a)))) (q (q (q (w 0x249649282f894fb 0x190a53fc47108ad 0x1041e94a818436 0xd5a541c49f0936) (w 0x17643024a858646 0xf942d14a878506 0x122433186d88b47 0x2a2612385c28cc7)) (q (w 0x1722545c5850ad1 0x5ac1b34a8d8a9e 0x29e653c86da951f 0x2a46076848d114e) (w 0x2902549c2c306b5 0x394246447b88f6 0x85c2d14a418772 0x1b722d1c5c90b82))) (q (q (w 0x122437fc6ff0e1e 0xe5a54ac3b90ade 0x2a5e4dc85c30b3a 0x2a66141828d0609) (w 0xf4254dc0e30291 0x2a761bc83970822 0x2a7e27c83a508b9 0x232a550c4ab0919)) (q (w 0x247c28048cb8082 0x177a551c48b123f 0xc341844aa584d2 0x6cc2a98540954f) (w 0x1b0636083829553 0x14021fac64d07e9 0x1c8c3928aab8dce 0x6c416982b08e47))))) (q (q (q (q (w 0x2abe1958a8e955b 0x1402558c3fd0d81 0xd045474ab3894a 0x2ade2d8864e956b) (w 0x18e255cc05302b9 0x2aee18a83571232 0x52255ec1f911cd 0x1b341f74abf916a)) (q (w 0x1ad454246cd8e1e 0x9c22b470f8dda 0x9f43154ac188aa 0x2b1618c82f69587) (w 0x1402563c24706c9 0x11c42844ac988be 0x1f3c20587ca9597 0x2b361f285088f9f))) (q (q (w 0xe0c377871d0d71 0x1bbe0e782b08d73 0xab2567c2cd0555 0x16bc3274ad180f6) (w 0x15040e5862c95a7 0x6cc2a04ad58aae 0xe0a56cc55715af 0x2b6e38486bd080e)) (q (w 0x151a56ec91f0911 0x230c2a34adf8752 0x153c31348c38a7e 0x2b8e16882b095c3) (w 0xbea572c5f10c85 0xa422c42fb81da 0x2ba616b82b095cf 0x2bae1e184c30935)))) (q (q (q (w 0x2bb62fa82610bc1 0x1212577c0ed0919 0x2bc622a845d015a 0x182235fc6bf0705) (w 0x2bce2ee85e50506 0xd5a57ac1690a1d 0x169c3274af78586 0x2b0e56185e095f3)) (q (w 0xe0a57dc20b0b8d 0x1bac36f4a219442 0x2bf608784a28dbf 0x140236cc8a10db1) (w 0x10c1e8470f8e1e 0xc1a450c57b0af2 0x74c1b24aff8656 0x2b2e2768aca9603))) (q (q (w 0x1152581c4f30c9d 0x13e43274b05874a 0x2c262a785c0960f 0x19340ab803902b5) (w 0x2c36338814a9617 0xd6a36dc6db0e4a 0x941554725856e 0xb443154b0f855a)) (q (w 0x22e03a808a9623 0x6fa139c18904e5 0x14a430241bf830a 0x181e29486068c0b) (w 0x9c228cc18b0a31 0xdec21042718312 0x7ee0c381fa8843 0x8020fec18703f9)))))) (q (q (q (q (q (w 0x61c0ff4201830e 0xf461bc83d083ff 0x9ba301c5290c05 0x14a4477426f8312) (w 0x1826294860891df 0x16821eac37907a9 0xde41e945a18a4e 0xf3e1bc83ce87a7)) (q (w 0x158a1ebc37907ad 0x149c2d245638a4a 0x24b627a892c8b4b 0x28ba47ac18911e9) (w 0x13e44604a2f89e6 0x28362948a0c9183 0x2a1a4f0c18713c1 0x10e452a4a878a52))) (q (q (w 0x2c4e2788af494ab 0xeea1cdc36f0735 0x5fc0f243bb86e2 0x153628e854c83cb) (w 0x96a2f7c5210bdd 0x147c2c5425b8302 0x162628f85888b17 0x6aa207c373081d)) (q (w 0x60c28a41ab82fa 0x267e27a899e8a2b 0x2ab251ec4f91479 0x16b44794aad8152) (w 0x252e4a5894e91e7 0x294a4a7c4ef0a1d 0x60434c4a538312 0x1a661af894c8303)))) (q (q (q (w 0x124a6c4d50a11 0x196400246578cae 0x1632a80048cb3 0x63a32ac67b031d) (w 0x1a040c7467b8cfe 0x19fe35d8382831f 0x18421c1c6bd0705 0x1c6433446118e2e)) (q (w 0x19ae375866a8cd3 0x1992336c6b70cd9 0x1c7434246658e3a 0x1a1638e868a8d03) (w 0x19fa002c71f0009 0x1c24378467f8e3e 0x1ade38487048d17 0xe0a33dc7090cf5))) (q (q (w 0x1b8c32b43838e12 0x1aee37186be8caf 0x196234dc6ab0d35 0x61400c46598d56) (w 0x6560ca8018830b 0x620c5c18b0031 0x62400c4187830e 0x64e0c980188313)) (q (w 0x62355c79d0031 0x1ee400c46bd8ede 0x1b8e3da80188d7f 0x62375c7510031) (w 0x1ec400c46f18f7a 0x2e00581a28033 0x68a008c0110345 0x1e7c0d14015802a))))) (q (q (q (q (w 0x146c1ba85148347 0x146e41687ac8a2b 0x2a1a28cc5230a31 0x14a452a4705885e) (w 0x62e1be818a8e13 0x68a355c36d0d55 0x1dec35e41a3905a 0x1afe41c86be8d7b)) (q (w 0x1baa371c8350dc5 0x20f437846eb8eb6 0x6641880188de3 0xd6238bc32d1211) (w 0x6f413747198d6a 0x1c7e2768ad28e3b 0x2b123a8c92305ed 0xa9447a476f81ce))) (q (q (w 0x4400581888f3b 0x1eb626c850c8f3f 0x7fa3d8c3e50b8d 0xfc08947b5807e) (w 0x8340ff47b9860e 0x1fc3dec30b060e 0x1d44338482d801e 0x24262168a688ea3)) (q (w 0x29562ef842f0bc9 0x52a366c6cd0db9 0xf52534c3ef132a 0xf561fc83f1007a) (w 0x2732543c5b50c9d 0x27362e085c9042e 0x2b16323821b0b41 0x123258ac3210cb5)))) (q (q (q (w 0x12d40738639124e 0x17cc5704b178632 0x244648886389633 0x299a58dc4b51481) (w 0x299e32785b50b52 0x18e258ec5130ad1 0x144c2f24b1f9236 0x2c8e01d81fe9643)) (q (w 0x1ab4592c8970295 0x2ca635688ec964f 0x1a0a595c5a90c9d 0x2cb600880150016) (w 0x94c597c40d0bc1 0x299e2768a669663 0x139c15681b305e1 0x2cd600481189667))) (q (q (w 0x2c86129840d1641 0x2cde13580af0559 0x22fa59cc54f0b45 0x160c58f48bf84a6) (w 0x192258fc54f0b82 0x16a42e04b3b865a 0x2cfe2618aca967b 0x11725a0c41d08b9)) (q (w 0x250c31b4b438756 0x2d1e493848a968b 0x2d262c283b90cc5 0x18da5a5ca790915) (w 0x2d1e18c80e7168e 0x18dc3b785d30915 0x2d362c885c68ba7 0x16925a7c3370c8d)))))))) (q (q (q (q (q (q (q (w 0x2d4e2c08b518422 0x6125aac08f08b5 0x1aec3834b578042 0x1c1e10485898b12) (w 0x2a4a5acc4ed0a11 0x2d7644b8b5b8d5a 0x52a487c167121d 0x12d45a34b5f81c6)) (q (w 0xd9c109824a968f 0xca41b44b6186d6 0x2b143214b63848a 0x115a5b2c5fd158b) (w 0x39c2e94b67881a 0x12d424545d3896a 0xa343244b6981ca 0x2db6146860496d7))) (q (q (w 0x11725b7c2cf151d 0x2db43244b718046 0x81c2c54b6d8c86 0x160c58e458b8ad2) (w 0x1f363e68b2c963b 0x1222510ca21081d 0x29c22b4b2d8772 0x137c1cb4b7389f6)) (q (w 0x2dde3248b7589ba 0x171c5bcc2130c91 0x298e2198a6296f7 0x1c045bec6e90a01) (w 0x2e065318b6c96ff 0x116c22a807b0841 0x16a42a8853e9707 0xe8429f4b858742)))) (q (q (q (w 0x2e2628b8b84970f 0x15e2458c5af1161 0x2e362d78b8b8a2e 0x2e3e2fb84130bb9) (w 0x177a35cc6b90a29 0x6cc1584b918bf2 0x2e56160818e9727 0x2e5e2c783c30af1)) (q (w 0x23f25ccc3390021 0x2ec5a148fd8b4e 0x2e765c283969737 0x11525cfc65b0df1) (w 0x1c8c31b4ba18742 0x244e48985009747 0x23c0a64ba586ae 0x2ea60de82b2974f))) (q (q (w 0x2eae2a383af0a81 0x14025d6c32d0611 0xc4c4b34baf916e 0x2ece25f85009763) (w 0x145c5c583df1141 0x2ed61d5845a9143 0x2ede184827f04e1 0xec447e4bb98616)) (q (w 0x2eee07e830891fb 0x1f41564bbd83f2 0x2f060b7850c977f 0x20b25e1c2c111d9) (w 0x7bc2d2482d8102 0x14325e2c5810af2 0xe841d94bc789da 0xe845c14bc98aa2))))) (q (q (q (q (w 0x299c3e54bcb871a 0x13b42874bcd8806 0x16a42a889cc979f 0x9a41554bd18716) (w 0x2f565a5814897a7 0xe5a5ebc2b506ad 0x2d42265c4cf0996 0x2d462bc858107ca)) (q (w 0x116a5ecc0b71769 0xb441b24bdb8746 0x2f7e01481be97bb 0x14fa5f0c5990c85) (w 0x9ca5efc54117be 0x2f8e15982b104fa 0x2ce25f2c0b5037a 0x11d422d4b398b52))) (q (q (w 0x117c3154be78742 0x2fae15a835a97d3 0xe5a5f6c55b072d 0x14fa5f7c47508d6) (w 0x15545c34bf18aaa 0x2fce05d8bb4970f 0x291a5fac2e306d5 0x153c5708a478872)) (q (w 0x2fe62c785c097ef 0x27062ca89c10c91 0x18b25fdc593072d 0x14d41584bfd85c6) (w 0x3ec24f4bff88b6 0x72c15381be9803 0x300e22d8543004a 0x301e1d08c058c5a)))) (q (q (q (w 0x30262ca83350c91 0xc14184807d04e1 0x303626285089817 0xaca607c1cf0b91) (w 0xb2c3154c1184ce 0xcbc12e83069827 0x305e1468606982b 0x30662ca83450c91)) (q (w 0x155c60dc2d50c59 0x170c0e7862c983b 0x307e2c685a70aba 0xac2610c4a50a11) (w 0xc544b34c238a5e 0x308e3128c22984b 0x304a613c4470a7d 0x272c31b4c138bea))) (q (q (w 0x9a40f783049853 0x30b656a8bde9857 0x22c2617c41f0bc9 0x2c7a618c3ad0762) (w 0x2540a44c33862a 0xf941f0849a986b 0x30e62668ae4986f 0x2fba61dc0ff0271)) (q (w 0x30f620c84f3186e 0x178261fc269060d 0x30e2620c5f504c6 0x138a61ccbef187a) (w 0x17c45728645066e 0x310e2cd8644987b 0x1b82622c32906c9 0x311e24588a99152)))))) (q (q (q (q (q (w 0xfc2624c0070179 0xc642e94c4b877e 0x16d41d2853e8ba7 0x313e10881fa989b) (w 0x22be1d388af08b5 0xeea628c42f072d 0x19121ddc6770d8e 0xf2c1f846c78b2a)) (q (w 0x2d965b2839698a7 0xdaa62ac4cb0941 0x17a431b4c5782ea 0x316e1c684e298b3) (w 0xd9a62ec0e10295 0x1c4c2f74c5f85a2 0xf7c51a47138d76 0x9ec214871298c3))) (q (q (w 0x318e31c8633080e 0x319620e80b308ad 0x319e20985f30bb9 0x115a537ca6f11bd) (w 0x298c1cb4c69883a 0xf5247ec58d11fa 0x86c1b44a63874a 0xda2635c2450b8e)) (q (w 0x154c5444c6d82c2 0x31be13285e09513 0x3132522c3df1489 0x6f456f4c718a9e) (w 0x300620f8c0095bf 0x31ce0de83a90a89 0x2c1263ac42b0841 0xe9427c845b00f6)))) (q (q (q (w 0x1fc03b8a9e98ef 0x31ee2aa83b298f3 0x31f629f83b11185 0x31fe1c8859916d9) (w 0x32062ab82e50c59 0x2fc62da839f17e1 0x2a1a641c31306b1 0x13e43e44c8589ea)) (q (w 0x1682643c64f179a 0x16d46434c898722 0x11523e4cbcd0f92 0xc1a5e6c39d083a) (w 0x2d740a64c8791ce 0x322e057815696bb 0x1152646c92105f1 0x18aa647c419073a))) (q (q (w 0x17fc3234c918bfe 0x325604a8a909927 0x2f264bc6db1635 0xb843164c99804a) (w 0x327610b86449937 0x181a64fc2450b91 0x328e3148ca1886a 0x32960cc819d0495)) (q (w 0x122a653c5170bbd 0x145c4614ca981ce 0x9403d81849957 0x32be05b815c995b) (w 0x1f84658c4030fb9 0x32d620587e09967 0xc22612c4ab1849 0x10043ee4cb783e6))))) (q (q (q (q (w 0x32ee20287e89973 0x1f8265ec4050fb9 0x12fc3874cbf8806 0xc8c25f89668e1f) (w 0x330e65a87e89983 0x1fb2662c4010fd1 0x7d41854cc78586 0x332e01f81869993)) (q (w 0x1fba666c5170b01 0xc6431c4ccf8646 0x334e0fc830a99a3 0x335623282c31749) (w 0x52a66bc8bb0449 0x23e44f248a39146 0x13541cb4cd9862a 0x33762848cdb89b2))) (q (q (w 0x337e184827f0615 0x1f9400a80110f29 0x135c667875299c3 0xb0432d4ccf89b2) (w 0x33860058ce08583 0x1772671c4f91961 0xc22672c4350856 0x145c6724ce783ea)) (q (w 0x33ae11e823499d3 0x1702676c27f0c8d 0x10cc5184cef8a5a 0x8dc4f082389463) (w 0x2a4e35a8a9293c3 0x15025fccbf908f5 0x40c3ca4cf1835e 0xf841e84cf3820e)))) (q (q (q (w 0x338267ac5810af6 0xb7c1b54ce18fca 0x33e616c836699ef 0x9b41834cfb8672) (w 0x33fe19c836699fb 0x340610982170c91 0x2d4e5c5851716a5 0x1f6c3ca88e7185d)) (q (w 0x98c2fa85de9a07 0x341e0d782329a0b 0x3426184807d0609 0x132685c6970449) (w 0x13609c813b0432 0x3382686c0e71389 0x52a687c2d905be 0x27643524d1181ca))) (q (q (w 0x1e24205878093b3 0x27144fa8a289a27 0x250424f49f58632 0x345e0d282269a2b) (w 0x116a523ca470c4d 0x62268cc455195a 0x171a68dc079003e 0x1a5c1144d1d847a)) (q (w 0xe5c219849e9a3f 0x28de0588a369a43 0xd4247cc8f906b1 0x34961098d2384fe) (w 0x622693cc7508b5 0xa0c1374d2980f2 0x5ea695c5e50bba 0x10144224d2d81a6))))))) (q (q (q (q (q (q (w 0x1792698c86b1a5f 0xa0c2f24d338832 0x275a69ac4190bba 0x9bc2f249d7840a) (w 0x348269bc4191a6a 0x6e41584d2194e6 0x61c0c282389a73 0x151c0e681be9a77)) (q (w 0x10ac22d4d3d8a7e 0x270a69fc3a7147a 0xe8469e49c38b6a 0x193c2d389fc9a83) (w 0x351635082f49a87 0x313e2c08c4f0af1 0x55a37ec6fd0ad9 0xec42a24d478162))) (q (q (w 0x352e1d285469a93 0x34f26a6c3a1072d 0x19ac0904d4f874a 0x138a090c2f70d4a) (w 0x19ae323864507ca 0x19526a8c9b510fd 0x149462646858d0a 0x16d44c84d538a46)) (q (w 0x355e45d82229aab 0x15ba6acc2451889 0xe942a24d5b876a 0xec41d7845a9abb) (w 0x35862d38c4e9abf 0x169260bc63f182d 0x35141144d638436 0x8401185469a8b)))) (q (q (q (w 0x115c1d08d209acb 0x116a690c97508ba 0x102c3fd4d678742 0xaac05a8d289ad3) (w 0x335c1ad4d6b8562 0x35be2a785409adb 0x143a6b8c1a50445 0x1644e14d738902)) (q (w 0x16d41cf8d489aeb 0x35de2cf86489a93 0x2a926bcc39f1251 0x156c2e04d7b8be2) (w 0x15fc17e826e9afb 0x190c32283df04fe 0xbf42bf4d7f8b26 0x12563218645092a))) (q (q (w 0x2046bf837b17dd 0x15fe2f885df0bba 0xcb461e847305cd 0x35441378645092a) (w 0x15fc0d0819b0a4e 0x2046bf861319ca 0x12562f885df0bba 0x1e7c2ca83350c89)) (q (w 0x189c47a827d0a4a 0x20424a862b14d6 0x17c42ef85dd06f6 0x15ec1f08580892b) (w 0x30f620287f68aff 0x35fe4098401101d 0x204a6c0c40310d5 0x100440c4d838802))))) (q (q (q (q (w 0x361e04a88aa9b0b 0x13ac1e184c30941 0x1fa420087e09b13 0x363607a81569b17) (w 0x1d726c5cd8b0fb9 0x363e3fb877d01c6 0x200c3c480e30ecd 0x17742208ad29b23)) (q (w 0x169c2c8857a9b27 0x365e20087809b2b 0x20626ccc7890efa 0x102c4094d7f9afe) (w 0xf426cec8191b37 0x193c18484f90082 0x16042bd821b0832 0x1e7c47a81ef0afe))) (q (q (w 0x1494535862b04fa 0xdec0408d930c4e 0x1df26c9c5df0bba 0x364a6cfc7890802) (w 0x358c1844da18b5e 0x292a6b1c57f0af6 0x2c35f4a4b8b66 0x2a6d1c87b0022)) (q (w 0x1e7a6d2c23f0476 0x8026d3c23f0476 0x1e626d4c233041a 0x36ae3ff80110016) (w 0x8d26d6c10b0615 0x10144014daf8b6e 0x61c0c282329b63 0x36ce0d180110016)))) (q (q (q (w 0x36d63d184010dc5 0x2d5a6dbc40110ed 0x2d5e11a82330072 0x1fda6dcccc50fb9) (w 0x546d54dbb8806 0x36fe20588669b7b 0x2d5a4fbc4fd13ed 0x546d94dc19a12)) (q (w 0x37066e083089b67 0x1e146d98dc383ce 0x10143be4dc58ef6 0x125c21684209b8f) (w 0x2c00886bc9b93 0x372e3c280150f0a 0xc8c25a89cb1451 0x191421c86049b9b))) (q (q (w 0x37466e387889b9f 0x203a6e9c0150f35 0x446e94dd5880a 0x34726e9c8150016) (w 0x29544774d1d8b5a 0x16b41194dd78bbe 0x376e20188129bb3 0x204c6eec403101d)) (q (w 0x40c083879a9bbf 0xc2c10683069bc3 0x9f415182e89bc7 0x145c2a34de58396) (w 0x37a628b85409bcf 0x8ca6f5c2850609 0x30226f6c1cf0396 0x302619a85951b9e)))))) (q (q (q (q (q (w 0xf4a6e7c3351815 0x37be2518a7300ba 0xaca50eca1d0c09 0x36ec3fd4df180fa) (w 0x37d620588769be7 0x213a6fbc40310a5 0x10144464df98806 0x34726fec8511bf7)) (q (w 0x16542bd4dff8b36 0x380e2d981eb1c03 0x37aa702c4030ff5 0x72c1184deb84fa) (w 0x28743014231839e 0x280e2018a028c07 0x1db250ec40b0ecd 0x1e8a703c4ab095a))) (q (q (w 0x59c0ad4e098806 0x10143714e0b89e2 0x383e20c81189c1b 0x5ee0bd847105e1) (w 0x210c708c40110b9 0x1dac232872e9c27 0x2184232873e9c2b 0x386661e88029c2f)) (q (w 0x386e3fd84ad0ea9 0x145270ec58d0b85 0x143a70fc65b0de6 0x3c46a34e2189f6) (w 0x13ec0818d469c47 0x128c53983d29a8f 0x2dc02b815c9c4b 0x37bc51b4e2789f6)))) (q (q (q (w 0x287c71381870836 0x7d40f984fb0216 0x37be6fc886c946f 0x1b32713c40310d1) (w 0x2152366c4890732 0x37dc4384e298806 0x38b605c87909c57 0x27f2717c1b70565)) (q (w 0x38ce5048e319406 0x313271ac5b319e9 0x28e271bcc770c4a 0x42c1844e3987c2) (w 0x38f62d785449c77 0x57271fc6210b95 0x100c4214e4180c6 0x3916200873c9c87))) (q (q (w 0x100c4284e4788ca 0x218a723ce471c93 0x391c4524e4b897e 0x381c725875e9c8f) (w 0x3936205888c9c97 0x41c0ac803b0611 0x56468d83069c9f 0x39462f886449a37)) (q (w 0x1a9a68dce4f1a35 0x101439e46a79286 0x16861f285a09ca7 0x38d272ac4050e8d) (w 0x16cc4664e3583ea 0x2cbe2f38b2e919b 0x1d9a72bc4051105 0x390c42a4e59880a))))) (q (q (q (q (w 0x217420288429cb7 0x13c427e8e329cbb 0xe2c1c684e89cbf 0x26f672589bc9cc3) (w 0xdaa725c4031095 0x16143c34e6385c2 0x19142d086469ccb 0x115c56080bc8b43)) (q (w 0x35940dd82369ccf 0x7c01282369cd3 0x372a736c64d1cd7 0x1d3c32485ff068a) (w 0x39be25584ad0f1e 0xac41558e6d1a51 0x65c0ce8dc49cdb 0x371610d82170b66))) (q (q (w 0xc1a738c1eb1b29 0xa3454c8e73807e 0x85c1194e758506 0x80273bc64d0422) (w 0x37b473cc2370076 0x39ee0e781cb032e 0x1c3273ec32d06c9 0x286a386c58d16d6)) (q (w 0x16a42e14a1b8b52 0x13ac5414b6b8a9e 0x3a0602081109cff 0x1df2741c5a90b8d) (w 0x15742e44e858806 0x1dcc307878a9d0f 0x2a4e54986ec9d13 0xee43bf4e8b8a02)))) (q (q (q (w 0x3a3e1dc848c9d1b 0x191a748c101093d 0xec42b14e938686 0xd5274ac62503a6) (w 0x235a66bc1e119ae 0x7842b548d783c2 0x3a66255877e9d2f 0x6bc137800f189d)) (q (w 0x17d455e8dcb0366 0x16bc3bd85dd0bca 0x155c2a04c4f8a2e 0x9bc0078d609d37) (w 0x154c2a081b3035e 0x2d4c1088abd1b96 0x16bc3bd8b8d0b02 0x4fc3a74e9d8a2e))) (q (q (w 0x169458b821d0436 0x348274fc78f0b06 0x9ac4aa4ea189e6 0x3a961d586bc9d47) (w 0x1af2751c0431d46 0x1794753c3ab083a 0x3a8e28b80431d46 0x3a9403e80791d41)) (q (w 0xe5c52a83cd082e 0x16bc751857f0742 0x3a9628b877b0f0a 0x1dd46e2826917bd) (w 0x372c6ca85631d3e 0xe5c52a89090af6 0x1dec3c285af0afe 0x6cc4aa4ea98a2e))))))))) (q (q (q (q (q (q (q (q (w 0x65c2d285530a82 0x17742fd843d1d52 0xf440208413171e 0xe841cb8ea50efe) (w 0xed4751857b0afe 0x145c2d787850ef6 0x17ec74e4ea3874a 0x29542098b8f0bba)) (q (w 0x365a74ec5170722 0x11342218789159a 0xe5c2c7859315e6 0x1e143bd80071d3a) (w 0x3a8c5c683a50efa 0x2fec5794acd8a2e 0x1dec1d58ea71d3a 0x3a8c5c685170f0a))) (q (q (w 0x10143c44acd959a 0x289e2028a2697f7 0x313a566c3a11599 0x372c2ab85410052) (w 0x145c2d78b8d0422 0x2b2c6cb4c4f959a 0xf8458487890efa 0xe5c2bf8c4f07be)) (q (w 0xe942d787850ef6 0x145c56685f50be6 0x1772627cea70742 0x313e28b8c4f1d4e) (w 0x372c2ca88f71305 0x12542ef826115b2 0x365e28b85af0be2 0x145c2ee844d15a5)))) (q (q (q (w 0x2eac151862c9d3b 0x17cc1cb83ad0aaa 0x372c0f8857f1d3a 0x1e143bd826115b2) (w 0x145c2d78acd189e 0x30b46e28dca95b3 0xe5c1d6855515aa 0x9bc55e857b0afe)) (q (w 0x1e143bd85f30bea 0x3c00385170b5e 0x364c56c8acd189e 0x2b3428b85af15b2) (w 0x372c0e48a2695b3 0x3532513c77d0422 0x16bc3c2877b0afe 0x30b628b8ad914aa))) (q (q (w 0x10c5c683a5144d 0x7c46e585570a82 0x177c2fa8c4f185a 0x16bc28b8acd15b2) (w 0x163c2a88396944f 0x158c1c58b52959b 0x17d456cc5f9159a 0x372c13085df14aa)) (q (w 0x7dc0f88b8d1a7a 0x1e143bd80070086 0x145c2d78547039a 0x1af2616ca271162) (w 0x177c0fd80810376 0x313e2fa8d050bba 0x98c35e81bb03f5 0x3a762ee85df0102))))) (q (q (q (q (w 0x313c74e85fb15b1 0x1dec10885731b96 0x16bc2a381cd0f0a 0x30b451388b10a2e) (w 0x32b415689548ae7 0xa0c14485f915e6 0x6746278e9d0bf6 0x145c2a387850ef6)) (q (w 0x17ee2d78c2d144e 0x20438ec71d0d79 0x8a434b86e095b3 0x2b2c3c08e6f0912) (w 0xe5c52283c30efe 0x177c52a86090aaa 0x1e143bd840d15b2 0xed461681d7034a))) (q (q (w 0x7ac3b885731716 0x17ec6e5862f03de 0x145c2d78547039a 0x34f22b9ca271162) (w 0x151c38e800904d6 0x2b6620e85e48e3b 0x7bc61681eb0e3a 0x151c0e685fb1b96)) (q (w 0x289c45885170b5e 0x1af40de89549717 0x15cc3c785f11716 0x7bc38e85df0bca) (w 0x30b42fd8dcb03d6 0x145c2d78547039a 0x25522b9ca271162 0x17e42ef85fb84c2)))) (q (q (q (w 0x7346cb85951b96 0x15ec51388b10a8e 0x2e2e2d785170ae6 0x6740dc8dc504dd) (w 0x22c42a488d2985b 0x160c5138547034a 0x16bc28b85730af6 0x18242ef8c2d0ee2)) (q (w 0x151c0e68563071a 0x6743c48a271162 0x15ec5c5857f0b4a 0x1dc62d785170ae6) (w 0x15541cb85f31b25 0x15cc2bf8a271162 0x1dec3c285170b5e 0x1c740208e9e91a7))) (q (q (w 0x1dfc46982690eea 0x177461684170862 0xe5c2f9890914aa 0x16940ce87710aaa) (w 0x151c45887850ef6 0xed42bf857b144e 0x145c2d785730b02 0x17ec52a44319716)) (q (w 0x153c6ca8acd1b96 0x7343c2877b0862 0x15ec51388b10a8e 0x10c62d785170ae6) (w 0x2b346e5826514a9 0x7343c2877b1b2a 0x15ec51388b10a8e 0x10c42d785170ae6)))))) (q (q (q (q (q (w 0xe342f98caa8b03 0x15541cb45fb8b5e 0x16542fd8af30e3b 0x20413285dd1b96) (w 0x151c0e687850ef6 0x15fc2bd8a271162 0x10c428b85af0ae6 0x165430444318b02)) (q (w 0x17e42d245fb9b96 0xe5c2aa85fb033a 0x160421885df14aa 0x7342b9857b0afe) (w 0x145c51388b10a8e 0x10c63c2877b0b5e 0xfca2b9c0410235 0x6741a643f387ea))) (q (q (w 0xb44622434b8696 0xfd616882aa869b 0x18b22c0c21b0b8d 0x37c464545fb85a2) (w 0x2041394771815e 0x21ba469c2830bb2 0xa0c1554a279c92 0x26962db89a49717)) (q (w 0x30b611d833f06c9 0x1e22627c03b0465 0x1e41394d938802 0x193a6cbc2b10556) (w 0x16041a74dc58b66 0xcf419c8dca9be3 0x313e62782369cdf 0x3a7612382451b95)))) (q (q (q (w 0x1e2a74fc54f12a9 0x3a963058ea38862 0x3a9e0e881cd046d 0x23ac08381030f21) (w 0x7cc6944ea98172 0x193a755c3070612 0x40d54ead8b6e 0x1bd437b86810cfe)) (q (w 0x628e81c50a9a 0x1a06123824519c1 0x37a37ac4c711fd 0x11bc51846f7810a) (w 0x14661be851891ff 0x305a518c37b1959 0x1fc6e44c178872 0x24be279892e995b))) (q (q (w 0x2c225cbc5a7172d 0x13ec4754b098b52 0xfee27c83fa91d7 0x33ea687c2cf1a1d) (w 0x13f46ba4cfb82d6 0x31861bc8c609aeb 0x2a22522c37b1489 0x13e45824a898b52)) (q (w 0x243e27d890e960b 0x312a4cbc5a9132d 0x13e45054c4b8b62 0x1e7e00a879e9417) (w 0x341a69fc4f91a7d 0x169c70e4d078b6e 0x352e2da8d4a9b93 0x22ba70ec0bb1c5d))))) (q (q (q (q (w 0x13e464748af89f2 0x30260ce8c08991f 0x2372566c5271599 0x24d454148dd801a) (w 0x2bce4b88af29507 0x298a510c3731441 0x245f24a6389f2 0x1c4e290871297cb)) (q (w 0x2fe21ddc3710775 0x13e44c84bf98b4e 0x353e2da8d4e9323 0x193a54bc19f152d) (w 0x34c0bd4e2f8b5a 0x2c7e2d48b1e82f7 0x196032800700cd 0x15e42bd804307a1))) (q (q (w 0x2bae2758aea80cf 0x1e7a505c5ab1415 0x13e45e6479f8346 0x298e2da8a62979b) (w 0x2d4a4c8c5b51321 0x13ec7544b538b5e 0x22862d788a09d53 0x314a655c5af1955)) (q (w 0xbbc6224c5389ea 0x36f63ff8dbc9d5f 0x3ac652a86090bbd 0x30a25b8c01f16e1) (w 0x1c59a4eb38646 0x86c6d987cc966b 0x3ad62e485c70a4a 0x3ade163833b06c9)))) (q (q (q (w 0x80275cc4030eb9 0x3aee1198c4f0422 0x36cc75ec2c706c9 0x3b061dc8b169d7f) (w 0x3b0e00980170f35 0x19a762c27f0559 0x3b261c98ec78a4e 0xb1c3e64ecb8a46)) (q (w 0x149c2e14ecd859a 0x3aec2e34ecf8a4a 0x347610d8d1c9d77 0xac2768c5ad0b8d) (w 0x3c46454ed3803e 0x2bc13582b29dab 0x374c0f481929daf 0x3b0e761826104d6))) (q (q (w 0x158a76cc5850ad5 0x288a76dc5411756 0x10144284a2389e2 0x3b7e20588449dbb) (w 0x322a770ca031a5d 0x193a5dfc0af177e 0x2940ab4ee389ee 0x15e402181fa9dcb)) (q (w 0x82c0fd4ee78af6 0x3ba64c18b8d0086 0x14fa5cfcb9f0a99 0x14e42ef4eeb8a32) (w 0x33fe0b08cfe9ddb 0xab2777c28d0c51 0x1692778c6290506 0x34ea779c57b0afe))))))) (q (q (q (q (q (q (w 0x68c6d28011002a 0x1bc269dc23b047e 0x21fc0058011002a 0x2e427d89749b4b) (w 0x3bde1dc856e9deb 0x115a77cc59b0b8d 0x13ac7564efb885e 0x3bfe03b81129dfb)) (q (w 0x18da68ecd1d12fd 0x1282780cb69124e 0xc9c75a4f0389d6 0xc9c6d94eb58442) (w 0x9141a64f058652 0x3c1e03b8306869b 0x26cc3dac7b5060d 0x1e02784c327033a))) (q (q (w 0x91c50c4f0b9d0a 0x3c3605682ac9433 0x375a787c5a70b8d 0x1bfc2b74f1184d2) (w 0x3c4e2cd86488dff 0x172278ac1b317a5 0x180c621455f8abe 0x8441824c438b36)) (q (w 0x3c6626c8a389e2f 0x222c78dc405109d 0x3c7e0308d3a9e3b 0x2c00880150315) (w 0x9743cf4f218a46 0x3c9600a81849e47 0x3112793c1a30022 0x10bc3034f298476)))) (q (q (q (w 0x1dac25a88609e57 0x26cc11583649e5b 0x19ec3544f2f864e 0x1aa623d85088cf7) (w 0x44a798c23f06c9 0x3cce68483090082 0x2f1279ac5b9130d 0x2f161be8379070e)) (q (w 0x2b0279bc4190bb9 0x24c32c4f398832 0x3cf67918f089e77 0xc2c18483331e45) (w 0x3d062d7857c9e7f 0xc0a7a1c2690609 0xac27a2c32b01f2 0x941564f47804e))) (q (q (w 0xab27a4c26917a6 0x3d2e01281b11e46 0x191a7a6c6030c89 0x28d2382c705195a) (w 0x115c22e8975075a 0x7bc7a18c08946b 0x32243024f4f8652 0x1512644c5a11e9a)) (q (w 0x3cca7a8c5b70756 0x5d41b34f538932 0x3b4e0108ed29eab 0x3d5e134825d0c0d) (w 0x3d6618580391425 0xc127adc1b70471 0x84c6274f599eb2 0x322410b8f4c9ebb))))) (q (q (q (q (w 0x3bcc10b857a9ebf 0x3d8e03b86bc9ec3 0xaaa7b2c0b30559 0x6cc7914f678372) (w 0x372a7b4c2ad0562 0x3dae19483270366 0x2cbe2458b2f0c6d 0x2436280890d18b1)) (q (w 0x372c1668f6b0555 0x17ea7b5c329064e 0x2ec1584f6d9946 0x155c6518c1c9edf) (w 0x1e2c166860b0f1a 0x6cc2a981d49947 0xc9c6518dca83ab 0x3dac19682690652))) (q (q (w 0x328c74f85c89947 0xca41938dcb048e 0x1e1a651cd130b52 0x2b243164f6b8862) (w 0x18a4650862c9593 0xdaa7b9c5571ee3 0x16d44c34f7582e2 0x3dde05c8d38930f)) (q (w 0xa9c7908c9f05cd 0x14fc2a282890396 0x1124229862d15c2 0x3c8264fc54f0b52) (w 0x3c827bccdeb1bda 0xc1a7bdc2cb05aa 0x10c5174f7d8662 0xb9c3154f7f807e)))) (q (q (q (w 0x24c649883549f03 0x1d0c00880150e65 0x191a7c1c7430016 0x2c00c4a819502) (w 0x3e1643980150022 0x3e1e16981ad0561 0x3e2600a800b030d 0xb347c5cf211d61)) (q (w 0x13e44214f8d85a2 0x2c3d14f8f89e6 0x3e4642480150022 0x1eaa7c9c5bf0c51) (w 0x3e4c3224e099c12 0x3e5634b88e29f27 0xaaa7cbc69311c5 0x38c3af4f9984be))) (q (q (w 0x3e760a588df1f37 0x1bf60f086fd11c5 0x1a027c9cf9306c9 0x153c5ef4f9f8556) (w 0x6143078f9e9f43 0x2c6d182450346 0x17fc3cf80150022 0x2b1c7c985290be2)) (q (w 0x3512563c365048a 0x183c6d14d4583c2 0x54790879f1302 0xcec19f86131aa2) (w 0xaac6704f93958e 0x5400581851f26 0x184c6a880110f3e 0x2b1c19d833f0346)))))) (q (q (q (q (q (w 0x149429385c09f27 0x78407187649f3f 0x19c449182f505ee 0x18f42e54fa39f3a) (w 0x91c563855d0c52 0x17c431445cb9f26 0x21141dc8854958f 0x3e6e0768f9a9f27)) (q (w 0x1afc168860f19c1 0x260400880150016 0x166c79085270f3e 0x3e962e582e105b6) (w 0x2f7a548c3b91521 0xcb41824fa78b52 0x3eae19686449f53 0x8847d6c54f1f4d))) (q (q (w 0xb6c1708f2105a2 0x3b3c6d94faf8b96 0x3ebc3e682430b5a 0xb862e582e105b6) (w 0x9142e58e3f0c89 0xb867d282e1067e 0x172e3ea81e10fcd 0x1bac3d584ad0f4d)) (q (w 0x38fe00880150016 0x21b47d2c60f0fc1 0x5400587aa9f5f 0x3b43a74fb18022) (w 0x3943aa4fb381ce 0x89446c88de9f6b 0x3ec64338fb09f6f 0x21bc7dcc60b10d9)))) (q (q (q (w 0x3ef619d83669f77 0x21ba6d1c0151b45 0x2df434a4fbf8c16 0x182c4434fc18446) (w 0x182c4304fc3910a 0x7847db4fc590be 0x3f26442878b1f8f 0x34827e5c5a90a81)) (q (w 0x24ba690c4f30832 0x24ba1d7c3af0762 0xe5c63089090a5a 0x29cc50f8a2f075e) (w 0x3f3620c84f3093e 0x2e426abcd5706a9 0x7bc7004fcf84c6 0x3f4621a88ee9c03))) (q (q (w 0xd5a7e9c2130465 0xfa42d24fd5856e 0x15360e2854c87d3 0x61264dc5571935) (w 0x941468e751e0e 0xa0c14482ab055a 0x3f664d787809faf 0xaac0d287cb09f6)) (q (w 0xa2414182ad011e 0x21b42fa886e8f97 0x19d27edc60f0c1a 0x29e45b44a4d949a) (w 0x3f7e27c88449fbb 0x1f2e3e58fdb0fc1 0x1c525f8cbf1072d 0x9dc12d85ef0d36))))) (q (q (q (q (w 0x59c2408e2084b7 0x14a429286268bdf 0x1c56007826e8d37 0x388618282a30465) (w 0xdf41bd838915e5 0xca40f68f429fb7 0xc8c25a8f009fc3 0xb741728f909e03)) (q (w 0x3f9613485e09fc7 0x7fa7f3c07908ad 0x242a2bac5b70aea 0x6745214fe982ce) (w 0x3236646848c9487 0x5627f5c1b91ced 0x237a0acc4f102d2 0x12347f6c6e10cf2))) (q (q (w 0x3fc625b86ba9fdf 0x55a58ac31d1629 0x75c2b64d1b9a36 0x3fce35689e48adb) (w 0x3fd625d84b70d81 0x3fc27fbc4290e25 0x2a415844bb8976 0x17346cb4ff1837a)) (q (w 0x17a42f68e1e9ff3 0x387e23086ba8bdb 0xe5a7acc1f31eb1 0x23c0a44ffb9756) (w 0x3ffe0eb89de9ffb 0x18d2800c6170c69 0x1b141cd49cb9396 0x35c60eb8d708d8b)))) (q (q (q (w 0x28c2801ca210911 0x186c5be50058796 0x1ca631b8c290e52 0x1ca430b86151749) (w 0x1ca612988fa8c2f 0x3a6a5bec54f0c51 0xefc2be4ba5835e 0x1ad45eb4e9b8b1e)) (q (w 0x401e2c18b0897af 0x40264ed889711bd 0x251446f500b862a 0x159c246500d8d4a) (w 0x1a9c33845678c72 0x262459746a78b8e 0x19e40a54b2f9286 0x4046263850ca01f))) (q (q (w 0x18aa4ecc9d905f1 0x482809c5f505b6 0x48618c80e3097e 0x405613f827d12fd) (w 0x405e142828b01a9 0x406607183131145 0x143280dca791481 0x32a280ec4db02da)) (q (w 0x38c17b501f895a 0x408e2ab8ac6a043 0x2c9a812c55b0b91 0x13c451f502781da) (w 0x40ae21b8140a053 0xbda816c5f10c8d 0x39ea14ac357052a 0x37260e985ad1b92)))))))) (q (q (q (q (q (q (q (w 0xe5a67bc16519ed 0x39ee2e389b907ca 0x3e9a46bc8d70d59 0x145c7748fa78b7e) (w 0x40be5e883969dd3 0x276435182a10ca5 0x69c12b465385f2 0x89c0ec81df0352)) (q (w 0x77e16d83668353 0x143426c847b0a1d 0x11ee2cc839684af 0x9ba24ac5170929) (w 0x163478746a38102 0x145c2fb8ffa93b3 0x10cc73d4f0f8b5e 0x38f428c85429cf7))) (q (q (w 0x12ac0768b2e9c7b 0x40c625586169ff7 0xac2819cdd70559 0x40d60a6808f1a2e) (w 0x3fee07689371ff5 0x15f281bc3b915dd 0xd6281cc20b042e 0x40f618a903b91ae)) (q (w 0x171c2e4859d17d9 0x40fe0f082f497db 0x2262820c08f114d 0x39ac6945043811e) (w 0x6e469c82ab189e 0x411e1428644a08b 0x411a6e4c2411b91 0x2e541ad50478512)))) (q (q (q (w 0x41261308f66972b 0x2dd2736cc4f1cd9 0x2564563902d0762 0x2b5e0e98ad6a097) (w 0x3c3a826c2611721 0xc344ef4f0f8b26 0x186630c85bca09f 0x18b246bc8d706b5)) (q (w 0x120e16b85550906 0xaaa828ca170add 0x3362829c27f050a 0x1ad44f2505583c2) (w 0x1b8282cc72b20af 0x2c947f95057a0ae 0x3fce2528aee964b 0x784076900d05f1))) (q (q (w 0x28561dc8a14a01b 0x40a282dc1ad1b2d 0x2834284502989b6 0x238c35082f8a0bb) (w 0x12ac53746a183c2 0x1da42f4876ca0bf 0x418e6c2880ea0c3 0x419644a84ab10c1)) (q (w 0x23c1848d710561 0x52c0a6830d01c2 0x1ad434b867906b2 0x340db8e6ca0cf) (w 0x2eee0f98bbaa0d3 0x3e42835c0fd1e7d 0x614159506d8806 0x68c00a800b0022))))) (q (q (q (q (w 0x102c447506f9e46 0x41ce107813ea0e3 0x75c0a688d90451 0xab418581a5011e) (w 0x84418442298556 0x19c283ac21b11b3 0x6944d75077965e 0xab41558969011e)) (q (w 0x3ec41698aad136e 0xc2c183832f0666 0x2ab67fa850092d3 0xc927fad0730611) (w 0xc3444c43258cf6 0x41ce25586368cf7 0x1d7283cc5170afd 0xf641cb507b8646))) (q (q (w 0x41fe526814ca0fb 0x21325a2c5e71689 0x153c4265081963e 0x86c1098b6aa107) (w 0x421e02d8238a10b 0x140445ac8b51a21 0x422e33c8d10a113 0x3a1a846c54f0fd1)) (q (w 0x82c52e508f848e 0x3945385091988a 0x18ac067829094e3 0x424e2ab85448523) (w 0xc1a84ac40913a9 0x3d5a84bc131024e 0x157450150998872 0x14042558e42a137)))) (q (q (q (w 0x427e2008882a13b 0x331e4f48cc70e69 0xaee4f482bb0e71 0x27a60d180111f11) (w 0x3e262ff82dd0c55 0x428600a80110225 0x428e4b183350021 0x429619a83311f61)) (q (w 0x429e1ad8299044d 0x199e04d80050ccd 0x419e35a8beb20cd 0x42a6446858d110d) (w 0x42ae16982c920dd 0x191278bc3351e2d 0xab27ebc3311fae 0x12b453850aba156))) (q (q (w 0x42b64a28d1094e3 0x140407584612129 0x25c44b86e90296 0x22ac35686b30132) (w 0x101c4ea40979402 0x1ed63da83048133 0x124e3248493060d 0x15ea4eac87b1b45)) (q (w 0x368e3268f2113d2 0x280a46cc33511b1 0xc347ff50958b8e 0x42be183830b1fff) (w 0x2232858c3351e25 0xf342be50b38802 0x61415550b58c9a 0x42e60058011216f)))))) (q (q (q (q (q (w 0x1e7c13488d91e99 0x24e246cc951060e 0x42ee1c9839509c6 0x42f60cb833511b1) (w 0x36a85fca2d101d 0x2ac70450c188f2 0x3f407c81232182 0x213a091c14f02ee)) (q (w 0x48a704c7dd0c1e 0x102c841412389f2 0x223c255885ca107 0x430e3269094a183) (w 0x430c697854f10d5 0xc241058211120a 0x48e09184f90666 0x48c862c4fb02ed))) (q (q (w 0x431e21e808a8247 0x250c2f390070c65 0xd6c42686af15c2 0x214c40784ab0816) (w 0x3a643c750079f1e 0x432620190069d33 0x1ab445982a1044d 0x1f84865c35b1156)) (q (w 0x57c86487811026 0x34c15a87c909f2 0x223a091d0c50246 0x2172864c7670646) (w 0x420a866c76701ca 0x433e48290838806 0x27a418281250615 0x433c16e82e50f3e)))) (q (q (q (w 0x48c27c84790d36 0x1f2c1318290824b 0x21b47d8832f05ba 0x1f8423c860f1902) (w 0x48e8628123024a 0x211c25582b9012d 0x203c42888210f42 0x3e3c429877d0fba)) (q (w 0x48c4be840309f6 0x17c4570409789f2 0x280c307884f0247 0x11e420187dd024b) (w 0x2312148c09709f2 0x13e414882b98806 0x183c091886c8523 0x1f8427c84791a62))) (q (q (w 0x1ab2091c0970522 0x21bc50088cf919e 0x5dc3c083370246 0xa4440987e109f6) (w 0x406a04bc0970f92 0x2174441814b095a 0x48e3b38789219a 0x12b4148d01b1a21)) (q (w 0x27a4850830aa18b 0x233e467835aa19f 0x1b02868c64d0b8d 0x36a25cc4bd0972) (w 0xb5c0568479010e 0x12f63158f57010f 0x1084869c53508b1 0x5dc13482b1010e))))) (q (q (q (q (w 0x3c3423c80ad120a 0xb5c4db84fb09e6 0x186c46749b7812e 0x1bb484e8617061a) (w 0x1df442984ab20ce 0x13ec27988511f1e 0x139c3478d70a0cf 0x419a347c2691e86)) (q (w 0x6126b8c7c90806 0x25a40de80fd01f2 0x182c436826909ce 0x35c4415878110de) (w 0x3c324b4c4fb015a 0x182c15a884f04d2 0x21443be8d71919e 0x21ba833c7c909f6))) (q (q (w 0xad478650d58806 0x1a3e05682690d1e 0x435e19b840320cd 0x435c3c0868f1f71) (w 0x25a419b906721aa 0x13ec0bb89b7012e 0x13e46ef87c909f2 0x25a61918616812f)) (q (w 0x2114428875d10a6 0x42aa4dbc4f3137a 0x2b4134868f066a 0x3b45a588dea0cf) (w 0x12e42a78ac89697 0x22ac0d382b50cb6 0x1ff43f98797135e 0xc7c0e182c48973)))) (q (q (q (w 0xd641ad82270636 0x3c4a18dc6950d66 0x39c3ae4ac9868a 0x6cc6cb50d79086) (w 0x436e0e485c2a1b3 0x32c86ec54f0c59 0x36ea86fc2d7055a 0x1ab485350e189f2)) (q (w 0x237c33a88970d26 0x100c27c87dd1f1e 0xac446990d2a14f 0xb5c78689050c56) (w 0x1f2423c90a7015a 0x3e3c8138a0091a7 0x280627c87dd10a2 0xad415850278806))) (q (q (w 0x429e113835b034a 0x19d444b86930d5a 0x3e3c871c8df21a7 0x409c056840321cb) (w 0x25c3e490e111a6 0x439e307886ca04f 0x21a43f090e9892a 0x2b457450eb90e2)) (q (w 0x429a574c1a521d6 0x21bc30687e1015a 0x1ab411389e515d2 0x19d444b8fc70d26) (w 0x409c3fd885511be 0x25e27980970f92 0x81413c82970971 0x894113835b06b2))))))) (q (q (q (q (q (q (w 0x1b9435686750d26 0x184c18d8d11112e 0x25143fe8797017e 0x9e416042979a22) (w 0x8941ad8359040a 0xa5c40384610d82 0x140420083fd1006 0x225c34986ad0dca)) (q (w 0x1d5470d8d110cea 0x1fcc3fe87f70ff2 0x18343b542978f2e 0xedc70f42c18ea6) (w 0x1aea1dbcaef0a02 0xede1db84a9094e 0x118627d84f91d09 0x25c25cc4f91e15))) (q (q (w 0x13e46ef409789f6 0x1f8c1624097812e 0x1d4c856831a858b 0x1c1a18dc7e30f26) (w 0xf76319863707ba 0x1c1e1828f1713d1 0x2ba61be83770a7d 0xc2270fc2630f69)) (q (w 0x24089502783da 0x3c8c7be50ad800e 0x1e7c8674f7d8022 0x409e1999026a19f) (w 0x2252875c2830f3d 0x46a876c76b0646 0x3e82877c0070012 0x18b27d0c64d1e42)))) (q (q (q (w 0x137c6bb50f18aba 0x408c86c50f3868a 0x42e63cf90b8a047 0x3be285bc189216d) (w 0x43ac32350f58c9a 0x27be4f78886a1ef 0xa6614c829b135d 0x1f2480384f90fba)) (q (w 0x11e409284f908f2 0x372092c4f90fba 0x43e6056900785ae 0x49623c8097024a) (w 0xc22865c2992195 0x33842c180e115f6 0x251404286330296 0x1a543f480d91286))) (q (q (w 0x179c200808f0d22 0x18ac0e089af044e 0x233c15a82c50386 0x1934186831d0642) (w 0xb168658793017e 0xb142008b1f0fd1 0x432c3ef831b0956 0x4232162c7c9017e)) (q (w 0xad457dc9050802 0x1fbc18d8337119e 0x13cc05f90cb0fbe 0x1f2423c84f3058a) (w 0x11e487c8125012e 0x154c2e44125812e 0xc6e27c8e48858b 0x743334125824a))))) (q (q (q (q (w 0xcd419989b68ccf 0xad46ab81d71e86 0x139c78690ab034a 0x184c305884f04d2) (w 0x26de05684f91092 0x35c26abc60b109d 0x1f7427c89b7061a 0x49420184f90c1a)) (q (w 0x3a433341258f92 0x22cc0a5822701d6 0xd6444c86ad112e 0x35c63c987d9136f) (w 0x42aa724c4011115 0x234c3fc50ab84d2 0x43e6279886109e6 0x1f5287dd0cb0f91))) (q (q (w 0x234e09290fb11a6 0x1f2446990cb0fd9 0x248c356829491a7 0x394214ac671112e) (w 0x401a87dc595068a 0x3c32803c0ad08f2 0x201a87ec2c904c2 0x234c056900721c6)) (q (w 0x4943e4809721f2 0x438e30687de91a7 0x28043fb50f989e6 0x1f52500c61309f2) (w 0xedc5ca50ff8c1a 0x18343f187930fb2 0x225c4c486ad0dca 0x237c188830f0ce2)))) (q (q (q (w 0xede87c8a0121fe 0x43e41db860d1ae1 0x3e3a1dbc7c9017e 0x1ba45594a018806) (w 0x89c0238695027a 0x6940d987991b56 0x3c341588ff104d6 0x43f405682b50c36)) (q (w 0x89a3ccc60b100a 0xd6c35688b30cce 0x38407580e90f32 0x2fc869814b029a) (w 0x1e5c50080ad0526 0x13cc27c82970fe6 0x3a618687c9076e 0xa5e3e480ad21c9))) (q (q (w 0x199e1b7837114d1 0x25c0748403052d 0x3a609288d3076e 0x2fc3cb87f3136d) (w 0x1f241db8a010526 0x234c50080e92012 0xb4c5c940e9824a 0x258c5878186824b)) (q (w 0x1f2c3014297860a 0x1e66526814a876f 0x22ac18682a11261 0x1162469c299119e) (w 0x234c3e449318756 0x3a43fd80e90fc2 0x21bc23c84bc91a7 0xad443683070c16)))))) (q (q (q (q (q (w 0x233c347876101c2 0x434c18683230296 0x20a43d480bf136e 0xa4c3e484f310aa) (w 0x12f60748871015a 0x120c7b490f3072d 0x1d8443782b5010e 0xc34688860b119e)) (q (w 0x419c4db90d310da 0x219c41487a9017e 0x1f2427988551056 0x1fec25e80ad0526) (w 0x15f2043c0e911a6 0x43cc0f7859507a2 0x120e27984f90c9a 0x19340e981cb0a81))) (q (q (w 0x19342238c7c897b 0x21c80588708d1f 0x233e07484f310aa 0x21a42c18f930df9) (w 0x25f487384951ca2 0x234e3f084f309f2 0x21a43f090e912f9 0x3b4469830d0d42)) (q (w 0x1922469c4f310aa 0x1a442c189891fe6 0x21547c988e30dfa 0xe5c0d98baa949b) (w 0x19342ca85931f62 0x1922559c82b10ce 0x2e3c5598b959142 0x13cc41590fd0a2e)))) (q (q (q (w 0x29344348fb909f2 0x293643784f309f2 0x401c526830d136d 0x25c05f88d30526) (w 0x21c3e488290f52 0x233c07484f310aa 0x25e36c8488810f 0x200a074c64d19e9)) (q (w 0x30ac85546d98802 0x234e3078ea2919f 0x88c28990510d21 0xb9487849b7834a) (w 0xb742fa862a949b 0x30ae13183069567 0x33d642585851099 0x214a6b8cf2101d1))) (q (q (w 0x446b84dab8802 0x35c627b84fd13d2 0x4400580150dd5 0x3ee636c87f69d47) (w 0x1b8a2c7c58f1611 0x3fc6008800b002a 0x3fce44484ab10b5 0x8661a482190271)) (q (w 0x3b9a1a4c2131df1 0x401e326857b041a 0x17742ef808111e9 0x177435185de91eb) (w 0x4c1bc8d608d47 0x17d45be4d6186fa 0x11860438460a013 0x19c2bc83df0c91))))) (q (q (q (q (w 0xedc3225051a00e 0x21c27d8780876f 0x175c322408788c2 0x75c2c18461860a) (w 0x144c28c856f0ad2 0x20ac5ca83b6a0cf 0x2e563269050876f 0x377a828c64d1c01)) (q (w 0x18a2043c4f9010e 0x2af42bf50ab8bea 0x401c24886488aff 0x19d2248c64d0af2) (w 0x78417d4abd9f2e 0x3e5e256875685f7 0x2062332c6650ced 0x12b452050d39b06))) (q (q (w 0x78437f8aeea1cb 0x439e10d85c28dff 0x18ca248c4911729 0x82c4f44b95924e) (w 0x5430786bea1d3 0x43c6670800b0022 0x1e1a879c2471405 0x3e743bf50f99d1e)) (q (w 0x91c3cf51018ff2 0x440e19689511912 0x27a2621c33f1885 0x4416183830b0652) (w 0x32ea57dc2e315f5 0x100c704510785c2 0x3840a58e849c13 0x1fb457d87dca213)))) (q (q (q (w 0x2bee043860b0c1e 0x37e2845d08b0dc1 0x3ec257dcfaf15f6 0xb844fe4faf85be) (w 0x237c3c3510b908a 0x237c3be510d9002 0x1e1c5af8764a21f 0xcec79051119002)) (q (w 0x16fc5bb5113867e 0x9145ef81a30aa2 0x1a8c1b482df0a52 0x33ec0b58341156a) (w 0x18346d246a38c9a 0x91c340c68116ef 0xd9c1b5833f0676 0x2ddc687511585c2))) (q (q (w 0x26745bbc2d905be 0x343e04382e1222a 0x33840f080e30ca5 0x17242a98f851b7a) (w 0xc3419f833b06c2 0x19142fc86808ca7 0x91c1228bdf0b7e 0x2dda340c2e10c9a)) (q (w 0x1a0488ac3651df2 0x343c4aa82c10ca6 0x2bec3e4864d0d46 0x1a0604382e109f6) (w 0xd9c1b582472225 0x444c4cd8f208d47 0x1a8e35182df05b2 0x5ac160864d0ca5)))))))))) (q (q (q (q (q (q (w 0x194e04382e10d46 0x9940c580ab1261 0x11b402284130bc2 0xf9402784e3079e) (w 0x7f42fc86470c8a 0xdf412382451e42 0x13cc351816b0a46 0x13cc08a8653222a)) (q (w 0x1a8c0b5806512aa 0x21c32682e10d02 0x280c27d8afb0f92 0x194e871886084cb) (w 0x1a060ce833b0b41 0x1ed2498c0e30f31 0x343e12382450f3e 0x252a871c2451c3e))) (q (q (w 0x19348718e7d1df2 0x252e19689510c5e 0x21c1328afb1406 0x17d413f85de84cb) (w 0x445612282471f42 0x91488a90091e41 0xb8c5fa8367048e 0x9fc14685dea22b)) (q (w 0x1dac6868860a22f 0x34364038887112a 0x445c292879f1d61 0x36288bc64d17be) (w 0x178488cc44f0882 0x3c8413f828d0516 0xdac1098247222e 0x2bec88a826506ce)))) (q (q (q (w 0x14a43cf5117810e 0x23d67908dd711ea 0x1dac3c680e31389 0x23d288dc807112a) (w 0x445c16f82d918d6 0x2bec043864d222a 0xd8454648f584ca 0x91c7d04c6b8c9a)) (q (w 0x31ac1b28b7d0bea 0x16041b24c6b85c6 0x19341718c6b048a 0x31ae04388f515f6) (w 0x1f527d0cd112201 0x1404306861513e6 0x248c4a186e51a1a 0x13cc7d08671112e))) (q (q (w 0x37dc75c8955097e 0x23d40b5816518d6 0x280c13287c9010e 0x1fdc471884a8c2b) (w 0x200c0f0888291eb 0x202446f878e93e7 0xe4c29289cc98d7 0x438a686cd0f139b)) (q (w 0x41b4871c1a1064e 0x21c5b18bf5048e 0x44568718a4ea0db 0xb7c7c5c79f1f15) (w 0x445e3268ecf06d6 0x3c8475889cd0f3d 0x445e3269117048e 0x21c5b1911520da))))) (q (q (q (q (w 0xb648718364a0db 0x13cc86750e3864e 0xb8c7438c45222b 0x3e2a88ec64d1d9e) (w 0x193476785c90aa6 0x1fbc3068894a23f 0x179c21f902ea243 0x16745b489f9081a)) (q (w 0x171c4c489430b06 0x44843298d110ce2 0x13cc27289550582 0x447c62280d3019a) (w 0x5ac767911d1fb6 0x343221fc64d02ca 0x41b4871843f06c2 0x99457d80870c9a))) (q (q (w 0xc9c67c42658c2a 0x9961328a02887f 0xdac527833f1f5d 0xcec67c461586d2) (w 0x91c1228fb113f3 0x13dc42a46158c2a 0x293e07180e70f02 0x33e63f08bf512f5)) (q (w 0x1d841868a4f0d41 0x3ec416c8cfb06ce 0x1fec67c8247048a 0x1d844988780949f) (w 0x33e60f0816b02ca 0x1fec67c8a4f1a61 0x99443487c9010e 0x185630a8d30949f)))) (q (q (q (w 0x445c7d8824717e9 0x18544fe843f16c6 0x9944228afb010e 0x252c6984615949e) (w 0x21c1328a4f15f6 0x293e8458b1a9297 0x252c43884f310aa 0x5ac0b287610f02)) (q (w 0x99442288690c2a 0x42ec3cf4265810e 0x91c2798f0d0c2b 0xd9c19f89f9156a) (w 0x252e50182cf06d6 0x27e60d180152171 0xd9419f833b03aa 0x21c167864d1d9e))) (q (q (w 0x2b9c0ca41d584ca 0x1141c48433085a 0xf9402783cf09c6 0x97c14186470c8a) (w 0x2b478681150562 0x13cc786861509e6 0xd84122824703fa 0x1941678ab503aa)) (q (w 0x21c132894b02ca 0x9fc6f840459406 0x5ac32680451e1a 0x994167836b06ca) (w 0x19344e6404f810e 0x2944d78e8483ab 0x414c80b81a5011e 0x7544fc87c906c2)))))) (q (q (q (q (q (w 0x13c1238245008a 0x7f60438265059e 0x437c1e7c28316f9 0x182c7e488048c2b) (w 0x89c34889232236 0x43f41588fc5034a 0x392c30a84f3015a 0x7f41b381650f92)) (q (w 0x91c0ea89f919f6 0x994167804f048a 0x1165018045010e 0x914687825d0f69) (w 0x13e1968e7d12a2 0x7f60e680ad0561 0xd942e4832713f2 0xb3c0ea864d188a))) (q (q (w 0x3c8c78489f88c2b 0x75430a8245048e 0x21c13282cf009e 0x1e02022ca03008a) (w 0x5ac0b2876116be 0x2940718780809f 0x3ec467d90170ec2 0xc3410982470d42)) (q (w 0x2af4027836706d6 0x7f47d841d5859e 0x31141b285c9064e 0x3ec20fec2cf0c9a) (w 0x7f412282471e7a 0x21c3e481d50ff6 0x994698886910ce 0x149c8034045808a)))) (q (q (q (w 0x7f66b88f2103ab 0x9962c686a30921 0x33ec7908fa7200d 0x213a30ac2470426) (w 0x1d7409082591dd2 0x1fdc3ee88530efa 0xd9c30a82598806 0x99427d836b048e)) (q (w 0xbda132c087008a 0x1a4c0d4c2f90352 0x52c33886751246 0x1e0467d876101c6) (w 0x20a43f087fb1f62 0x13ec13288650f52 0x84c18687c9048e 0x996043836b06ce))) (q (q (w 0x9961328d311406 0xd843248a1b1281 0x12442918d6113b2 0x17e470446158b1a) (w 0x91c12286451e42 0x163424889d906c2 0x1a8e3268b4c8923 0x194c16086a71a21)) (q (w 0x13cc4de912112aa 0x1a8c1a7828d128e 0x5ac326830d06c2 0x91c12c46a782ca) (w 0x21c0b58165008a 0x234e469877284b3 0x1244353825906c9 0x966043804504ca))))) (q (q (q (q (w 0x3e74248cfa10ea9 0x96612c8a028d4f 0x18544ec8361076d 0x6a21b0c2e10b1a) (w 0x21941b088710632 0x1fec3f088290f52 0x248c3498d310ec2 0x13c07186710cea)) (q (w 0x9643fd87610f02 0x114132816b02ca 0x35c2027c0870f92 0x6a63268ecf0d46) (w 0x2d3412cc2e316ed 0x21c022804f0c9a 0x3c847d38ee684cb 0xb7c3268265048a))) (q (q (w 0x21c022804f05b2 0x1014447404f9c66 0xf7c502426590a6 0x183440343618c8a) (w 0x6a230ac7d5076f 0x6a60b28cf7087e 0x252e195816b06d1 0xc9c88a864d0589)) (q (w 0x31140d4894b06ca 0x433a4e6c64d1d9e 0x13cc3268ecf169a 0x252c4e682df05b2) (w 0x3c8476441a98352 0x59427b843f1ae2 0x153c482443f8c9a 0x342c37685009297)))) (q (q (q (w 0x44c78380db08be 0xa0c0eb83070926 0x1f2c54c8e75051e 0x19144a88da3094a) (w 0x10fc196858d0c92 0x2abc0d48247048a 0x21c02287c9009e 0x193476490ce8927)) (q (w 0x281627989cd9e42 0xc2f486d1081d 0x10941dd83dd0cee 0x1b94550848b0a02) (w 0x19c444b89891286 0x3e3c68880e50812 0x211c42888530eba 0x25f474284031042))) (q (q (w 0x252c24984f3137a 0x10fc2dd8565155e 0x13c0d48247048a 0x27a2001c087008a) (w 0x3c8432680e91d92 0x28145de84f30777 0x10fc00182d906be 0x1140d48247048a)) (q (w 0xd9a001c04f010e 0x13e0b2843f0652 0x7f2001c0031c65 0xd9c156821304fe) (w 0xb3c0b280a506d6 0x353 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,4427691501835755372583),(1,8265145761000695644313),(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(34,8634085155421973495961),(38,66498447071048940483936394),(39,4766918440382464824870360109539481),(50,113261375897743),(51,71939794188743398680805580),(67,1008928924963815577),(69,116560246309013),(75,1445706064028385354),(76,2292159902540046309876428223627270),(116,71032730835103358228185226),(138,981886983952629915),(139,878304192523108507),(144,4612122900030191558685),(145,594281949060922058406212935759),(146,100616656593046),(172,1013416029702013070),(189,65591310097082835581280412),(192,282280554095039643588122443794),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(201,873793445264703622),(202,873797843311214726),(209,107214464712872),(212,4766918436453197638685887290400921),(213,1324087979945549830),(223,819750800968704134),(234,71032841529081347005956270),(239,1121502422705283232),(242,10994736881380184383498),(253,837765199746654346),(255,1053937981860438154),(256,1053944578930204810),(268,41875144472763757057525538908229812372),(276,56524071293059637711331359),(280,833262149740863630),(294,131954281685166),(295,136903694680169),(299,75264044999740252650471581),(300,106115288629401),(301,36272091640008663909163026),(306,138554572914812),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(328,3948017612972643049501),(330,10588723865274370416666),(331,58639839069355527435075730),(332,31339772764191),(348,136353267761249),(349,1116998270905163831),(352,136351656935452),(354,132507124498601),(368,139104932995265),(373,1116998273120780440),(375,1116994424628682904),(381,94904624852840169098043423),(397,136354408104033),(402,2515266397298923014271456770277404),(420,1139543212849340589),(421,1135012671898730652),(422,9187564022332975931565),(432,626468994766896442620184592540),(449,1805998431794724930),(461,21878071302),(471,133606300934345),(475,136351924568119),(477,581899224122280501407271682186),(487,1121528810715914419),(488,981897982156300426),(489,1053955576194228362),(490,71939720343215909902057670),(491,1053962173398212746),(500,1135039063398908045),(505,113813011087502),(506,1121502422369714342),(509,13893189774),(519,1522279351851835410),(522,999917878827466899),(528,1089990970819895442),(536,133606434652190),(560,76473524271219437389439146),(566,1026940025743884441),(571,1071957328440713386),(573,76473450488747293545136322),(577,76473229064745471641362570),(584,86446239720618525934960671),(586,1139547611231772854),(604,123160268881950),(605,14942425704640249831490),(606,124259780731049),(613,8412710713539151020189),(626,1135030266232520860),(627,1094477526070509718),(650,23757471843),(652,16242262243),(653,125903880405126),(677,1657391190910009385),(678,197920146923559),(687,1085498365570318505),(688,136905573867689),(689,1117024664621220008),(691,7708172341677700124820318760296474),(694,1630397080600928330),(697,8043694749126906568850),(698,1076485117055426698),(703,4929214864178786508055403566620806),(704,1085498364765012141),(708,277331515939669829996165742636),(709,7383693401798483610300883088785451),(711,136905372819661),(720,9335151511563211866284),(721,76171219038350535756120285),(722,1135039063399170220),(741,8633913996085943459883),(745,940939013525403965817992208413),(758,309521584144376938896866738210),(759,136904298455193),(765,1121523865061171383),(769,9150688575525389566132),(770,1117027414004367540),(771,1135041812513849524),(772,1135043461982617780),(776,222109402808374),(778,136351925583930),(779,4612231007314788229180),(780,1657391190910009401),(808,14351864145614343323654),(809,136354073067610),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,3023169),(815,19260629030),(816,3547451),(817,37782916774058281973399612),(818,1256559277255524418),(819,43435205845018),(820,3449113),(821,76473561110659443088392348),(822,3547421),(823,3023135),(828,3547423),(829,103908211154966),(830,8228094636420488282251),(831,1769969634775760962),(832,9335151511563211907253),(833,783706608773414958),(834,11031603344631304355874),(837,3285347),(839,9150666049830000517337),(841,3481903),(843,3547439),(844,8412584596255769239727),(845,16711983320),(846,8191286716664982528139),(847,3383611),(848,481918149437284378),(849,1085496717779271853),(851,10552519497145816154143),(852,75264044999740254395662530),(853,80273610948675),(858,3547457),(859,3285357),(860,4206308063199978160194),(861,1824012830304206914),(862,711649014735487006),(863,1089951383434608754),(864,1837523629186318402),(866,27380998150),(867,1139544861915447469),(868,3383631),(870,7342218522535402266698),(876,1080966171660509242),(877,23287029786),(879,3514715),(881,1080944184179867760),(884,3514721),(885,702641815480746012),(887,824256049930616982),(888,1116972981198831736),(890,123709756276893),(891,7969822201690503487641),(893,2974017),(894,486447588594638895),(895,264948790484262715057731133471),(898,76473708765672976156090523),(899,626469297145776663035477639336),(900,136355885326525),(902,1139543212648267957),(903,4612122915974116999197),(905,36272091640008665385680948),(906,837769598330101899),(907,9334921798841869369497),(908,29058670652),(910,9187528012779088347330),(911,1925345),(913,209463475404888),(914,175926222970905),(916,6604497364079528575018),(918,3383659),(921,684627416971264024),(936,1292566082363998234),(951,11585118278274758623261),(952,8191178618729053544595),(968,8191178609932020826246),(970,819735405792378934),(972,25841342079002),(973,864771402066083904),(974,837771247530205330),(975,1026919683100868776),(977,927821796849270862),(979,981864992377716826),(981,1008886590141939808),(982,1013431975707672733),(984,1085498366912733360),(986,8633923006042299809964),(988,539798683541831705747122258066),(990,8633918497494601515146),(991,1135006073687965820),(995,8265123215508995563547),(996,1425454),(997,9039913525041905909856),(998,810743601982406702),(999,131956429144110),(1046,1053958323832209555),(1056,1134987379708313724),(1099,3383583),(1100,35738154688534),(1101,176473696845846),(1102,8781650092016033685643),(1103,8707854107422429126827),(1104,73450951463258936370118850),(1105,35738154688538),(1106,9150666047626010296409),(1107,1288079525166702614),(1108,23287308344),(1109,35737886253078),(1110,157233854013465),(1111,130856380915847),(1112,133606435258566),(1113,3383599),(1114,194069909463069),(1115,23689682966),(1116,131951999328286),(1117,2629935),(1118,130857723322563),(1119,100615380738099),(1120,1695946),(1121,74962256325244460224544966),(1122,136353267761230),(1123,8781650092016101015691),(1124,584376615431939790232647909516),(1125,1071978770997665931),(1126,1058448728514674830),(1127,601709891897159250223108923542),(1128,136354475212913),(1129,129204831371294),(1130,8855419025868775497821),(1131,481920898216427567),(1132,626472620216036571570293244058),(1133,8855139778499468304443),(1134,8412715208892306628743),(1135,157236270161951),(1136,1080956830509563958),(1137,166033436925999),(1138,11142671185719375781918),(1139,8965991420966902775942),(1140,1058470721632542810),(1141,100615985512590),(1142,1441220604597854264),(1143,1135043461982617785),(1144,8892402629997260824749),(1145,1085496714558021771),(1146,11142887376095554420783),(1147,139104596893867),(1148,292766965087682586),(1149,4611978784842518511658),(1150,76473450479740094625972418),(1151,8412728729038447386818),(1152,1071984269831102639),(1153,68311392898444385069744174),(1154,136904768422041),(1155,1139547611231568050),(1156,133605831188693),(1157,1013431975439237273),(1158,37783396492990289057349692),(1159,123705729687694),(1160,1292601819780579388),(1161,176478126571608),(1162,3481935),(1163,1085473625417785504),(1164,3121473),(1165,25569009724),(1166,3383643),(1167,190771777732696),(1168,2842939),(1169,3416379),(1170,1292566082363932698),(1171,3121499),(1172,9335079445721964413122),(1173,1139531664957218976),(1174,1139531116141191322),(1175,133605361385670),(1176,265738219356938269),(1177,1139536612692541596),(1178,122060556427459),(1179,1414228693312036890),(1180,16980418780),(1181,869298093920985248),(1182,1139516820342284448),(1183,100617260753046),(1184,9335079443522806939842),(1185,3416445),(1186,3514655),(1187,136905573728409),(1188,9187573042176412975271),(1190,1013431976446304413),(1191,123709555335328),(1192,16980418748),(1193,15973752991),(1194,136351656951838),(1195,1013412731167121555),(1196,1139547611231617208),(1197,1949921),(1198,869297544769192109),(1199,133606032556210),(1200,1139516821147631770),(1201,103366643826827),(1202,842270997189091467),(1203,436899747295928380),(1204,4612231007314788229149),(1205,999919528296235155),(1206,7084265876919165763648),(1207,716150965162065966),(1208,16309330130),(1209,8781708627814328426662),(1210,14899765398),(1211,136355683762240),(1212,136352328237120),(1213,136354475016247),(1214,136354475720800),(1215,1085473625686343855),(1216,1139547611231699122),(1217,133606502391978),(1218,35738154819622),(1219,1843407),(1220,3416411),(1221,133606435078322),(1222,76472970819354883301900482),(1223,1135044010932404336),(1224,1695886),(1225,1139547611231748312),(1226,2744607),(1227,132504440135849),(1228,8781650092015765282955),(1229,1085473625686253728),(1230,1139543209829310624),(1231,990912328639307915),(1232,71939277553793149131014278),(1233,127556637876399),(1234,100617059385486),(1235,1134992872366907451),(1236,8929061886975671803965),(1237,9298212941231439749181),(1238,15973507238),(1239,25841073643542),(1240,8781519474430888452238),(1241,869297544702107818),(1242,16711983288),(1243,8375573969430745833514),(1244,1085498366644265136),(1245,3481969),(1246,1135030266030686301),(1247,132505648308422),(1248,9335124487215729164461),(1249,122059683381383),(1250,94905289007684416478355482),(1251,35737886384166),(1252,130856783569091),(1253,4612208495362153349176),(1254,39050595893327641797082851960861999260),(1255,102816753819802),(1256,226503757889592),(1257,2398346977999235465242),(1258,1089970077414260850),(1259,16616688737389691836617105506075492358),(1260,139104396075184),(1261,27649384508),(1262,175930249584669),(1263,35738154819626),(1264,71939720181062681064751242),(1265,133057014022241),(1266,175930249584699),(1267,175934544551992),(1268,1026919682631098536),(1269,173177443942456),(1270,76171218835662161023672476),(1271,9150639005139001606187),(1272,8191345281055680061599),(1273,8855491099955487432747),(1274,309519165923766777377276010522),(1275,932333094467453063),(1276,8412544060560386654376),(1277,1071985919098314891),(1278,131956428505167),(1279,1071985919098216587),(1280,14966071386),(1281,16107815009),(1283,626466576841461225469628711106),(1284,131956429406286),(1285,132505044336841),(1286,1117027414004408500),(1287,3481963),(1288,139104060407989),(1289,1071960626908471438),(1290,109411771653779054783848495),(1291,3416427),(1292,1085473625686335657),(1293,16175169737),(1294,131951865110556),(1295,122060489121946),(1296,4206308054953573842962),(1297,1013416029702013078),(1298,1139544860908855483),(1299,136354475917432),(1300,14020088508102268911676),(1301,123709958037715),(1302,131954280882240),(1303,133605361270938),(1304,116009685147786),(1305,122059884912775),(1306,8412715218238961189014),(1307,986391134476787871),(1308,1026944424662892738),(1309,16175055055),(1310,115462613680263),(1311,1013431976714297501),(1312,104576031414278396255133725),(1313,1116998273120706712),(1314,1026942225236975816),(1315,76171514204269013838307544),(1316,8412728729038447247554),(1317,1058442130840731787),(1318,1121528812863299737),(1319,4612167953620597465117),(1320,1080970025589129376),(1321,7121280982050149761170),(1322,133605831123122),(1323,58337054090517623562469515),(1324,74960522106096258303393944),(1325,1094477526070542490),(1326,869297544030929050),(1327,106115221528736),(1328,139104060407869),(1329,128657491878092),(1330,1094496769940324502),(1331,15100919854),(1332,355825057190371354),(1333,136905573990569),(1334,122059885191318),(1335,3579082731499056226335),(1336,3579078226246335963158),(1337,999919527894032538),(1338,6973675491067398676618),(1339,1094498968359362743),(1340,2842911),(1341,21139546138),(1342,134156727967954),(1343,1121520017173266582),(1344,139104597278893),(1345,70730351792736862400528588),(1346,1441220604597829661),(1347,1818831),(1348,132506990420137),(1349,13356005721448725102666),(1350,136905372844208),(1351,869298094524833945),(1352,32342160285471893740576790),(1353,194071923007513),(1354,32342381650910976496230442),(1355,596759038582087010818897346733),(1357,1288061931101593622),(1358,68916557171886655438127242),(1359,14094557334),(1361,3579082731499056414746),(1362,1099011914909311159),(1363,102815746965565),(1364,1085498367248097449),(1365,228704928890968),(1366,123323420671525002857349186),(1367,869297544769020057),(1368,15052993577441682907202),(1369,1121529912375025817),(1371,15772401871),(1372,8191286701271417012363),(1373,4612172457769041354808),(1374,157787099717679),(1375,194065882890262),(1376,122060287918215),(1377,9187577560621595115701),(1378,9335151511563212128460),(1379,1139547611231748280),(1380,1139543211641249949),(1381,16711950556),(1382,8892398125847945052354),(1383,869295345343209638),(1384,950360688727310483),(1385,1925342),(1386,1121527164267331753),(1387,1071980968544755881),(1388,133605830836371),(1389,14794797708855044898882),(1390,3579082731499056414794),(1391,1071980970021150855),(1392,136905574195416),(1393,1121502422369616022),(1394,1139547611231781084),(1396,15973810371),(1397,1058469622188753101),(1398,1121529911972389045),(1399,12765561280205473407007),(1400,614085967522756282893936935095),(1401,9298276039463033012434),(1402,1013431976446140575),(1403,1441218405574606873),(1404,16175161566),(1406,8191340772507713495179),(1407,869297544366366874),(1408,1049444828667314345),(1409,1949915),(1410,14497235151),(1411,1949903),(1412,16712081644),(1413,1076448282543308939),(1414,27917541402),(1415,101167352135815),(1416,1121530462130938039),(1417,123709555220639),(1418,123617277192009961460531234),(1419,4612172457219889520669),(1420,1121529914053034197),(1421,104576695564619044209549341),(1422,1630433372470599754),(1423,9187563984943204278332),(1424,133597307232307),(1425,1053937981860438159),(1426,562985691508891674),(1427,21542199322),(1428,1855551770315939896),(1429,1974494),(1430,12765628834750780817487),(1431,1032515441575152628765896966170),(1432,134156726722611),(1433,5030639278600046207995986853429398),(1434,981886983818403975),(1435,1094475876803010707),(1436,9298280541963685757149),(1437,1139540462862344379),(1438,16175169768),(1439,136904298946765),(1440,1094496768530497683),(1441,122059884773511),(1442,1878135743177261116),(1443,4612208486017445355549),(1444,309519165923766794971811274812),(1445,414381199000559647),(1447,1139544860908806301),(1448,76171182144862937690120394),(1449,9298253519816232632522),(1450,122060287819799),(1451,71938244396500788295458962),(1452,15101296856),(1453,226507516026905),(1454,544971291120312342),(1455,157234122448925),(1456,8855306451275415355552),(1457,1085473625619144864),(1458,5132066196407620016681475903127746),(1459,122060287426643),(1460,12765709898993713274909),(1461,136905372827824),(1462,9335169527061367455956),(1463,869298094457725081),(1464,122059884716167),(1465,118761349963929),(1466,9335079443521531822237),(1468,1139540462862213293),(1469,9335137999664952606893),(1470,136905574195384),(1471,199567870754904),(1472,9335169527061367455961),(1473,8929224050653963911366),(1474,16175087817),(1475,136905171419337),(1476,133606837936329),(1477,1103483076057931942),(1478,133606502392010),(1479,139104530219221),(1480,1139544311555596466),(1481,101167352062102),(1482,1562817797959811164),(1483,1085496717980950733),(1484,68915893012521213693763723),(1485,122059885043847),(1486,8892357588502087041218),(1487,36271648855082907239514146),(1488,122060287918281),(1489,4612208489316651565116),(1490,1121527164266995881),(1491,19194372127),(1492,100617260548231),(1493,130857051955366),(1494,1139516821147566234),(1495,436899747295649814),(1496,3579082729848245280797),(1497,1585335794821431325),(1498,122060287426695),(1499,73146911988722182323912850),(1500,8929066404872709161106),(1501,846779546028187787),(1502,1058449279075721355),(1503,8191183131674529751187),(1504,1013431976714576029),(1505,11806479223652350386217),(1506,9298240007917838819515),(1507,15101296800),(1508,16175005897),(1509,1089993170245845193),(1510,1094493470600011923),(1511,15101264032),(1512,138554640253129),(1513,1094477526137757862),(1514,3394610782210705539094),(1515,238056683085884),(1516,122060287500423),(1517,999917878022160519),(1518,1121502422705299632),(1519,8781695138456325701800),(1520,1139544862318362829),(1521,8929061901822569136274),(1522,1089973376687267975),(1523,136904097472662),(1524,136905573728345),(1525,21476352065),(1526,616566986126428274669580058797),(1527,1121521666105114818),(1528,75264045004238355592478914),(1529,122060287697031),(1531,76171514204273961640632536),(1532,616566986015765833424005963970),(1533,131951999180830),(1534,1121523865061171353),(1535,8597182656225532633238),(1536,8966117539901095518355),(1537,70126036465887686671409326),(1538,75264192578196443430961326),(1539,75264192578196443430985902),(1540,9335169527061300076717),(1541,8929070911221921120426),(1542,1139534415682822360),(1543,1085498367650767017),(1544,842273746773524627),(1545,1121529912375042229),(1546,842273747780214938),(1547,134706416558269),(1548,1139539913106366621),(1549,1121523865061089449),(1550,136903694672041),(1551,9335174030111171870889),(1552,123709958062173),(1553,9187528012229667905686),(1554,4612122917624928018491),(1555,1071984269831430361),(1556,4612208486566060326968),(1557,1094478076094881946),(1558,1139516820946280621),(1559,1094498968963268755),(1560,133606435135689),(1561,75264524673579631094800443),(1562,1288059732078313497),(1563,1067475172176052429),(1564,76473745663674071132086466),(1565,66499000473371151367766155),(1566,113262180835386),(1567,1094478076094898330),(1568,1121529911972421813),(1569,76473708765689469166059693),(1570,869297544769175725),(1571,3394610782212987486234),(1572,6715326495144419672203),(1573,1058467972115964102),(1574,15571108047),(1575,1071953480082833547),(1576,9039931532844889342146),(1577,1071977121730576523),(1578,564567761377705758646892470426),(1579,67706967170390784734363800),(1580,14020088512500852293692),(1581,8265136760399987286172),(1582,19194404895),(1583,1121502422705299616),(1584,1026942225639629000),(1585,517249969341432040698140394104442390782018),(1586,1094496769738727571),(1587,136905506963669),(1588,1094496769738457235),(1589,10552672619533146488923),(1590,869298093987979421),(1591,1099011913835520147),(1592,136905372745935),(1593,1071984268556034183),(1594,1089990971155439762),(1595,14497210515),(1596,13892804755),(1597,136903694819526),(1598,74962256325244460224684230),(1599,9335169527061703000269),(1600,136903694557337),(1601,175926223003677),(1602,1794255),(1603,73449401725068866288173190),(1604,626472622208523650349258932396),(1605,8191178615430451511443),(1606,27808651491857247890653210),(1607,1094495120471482569),(1608,1139547609419415733),(1609,1139547609687883957),(1610,27808651491856697866313753),(1611,37782879876059934434238490),(1612,6715367030839668039826),(1613,136903694753961),(1614,1139544858761240749),(1615,1121528813332922519),(1616,1135041812513890484),(1617,8265010643666361106462),(1618,131953543487662),(1619,134156727967922),(1620,12765561280206010277917),(1621,74962367014719950161510598),(1622,133055739748507),(1623,999886538786586759),(1624,113261912268854),(1625,123159128227894),(1626,123157517049910),(1627,846779546028163211),(1628,927841586380546102),(1629,131953609793590),(1630,113261912399926),(1631,123157516771382),(1632,563003285641371677),(1633,131956429209654),(1634,1080963972637253686),(1635,1116992773347090489),(1636,1058448728716075162),(1637,873792346357121158),(1638,1094505567106973866),(1639,68010231737541454230691894),(1640,14020088505352482938909),(1641,1058448728715903115),(1642,4464548965583463874585),(1643,3947895998738931843119),(1644,562985691508981786),(1645,8412728729037172129949),(1646,68917073752784910211891357),(1647,102816485294234),(1648,819754099772031030),(1649,122607761104950),(1650,133605831155925),(1651,1058449279075868826),(1652,133606435135701),(1653,8892402596458196713614),(1654,1139544860908757171),(1655,1085498367919546567),(1656,1071984269831037097),(1657,6899902026121131114550),(1658,8855491110951476633678),(1661,106115020071065),(1662,1094478076094660755),(1663,869295895300268189),(1664,139102986313901),(1665,601707171482019217629267410998),(1666,1121529913046163637),(1667,96768768688297),(1668,103366643761299),(1669,29058523178),(1672,157236269932573),(1673,131956429013022),(1674,626466576841461225469494444186),(1675,20268245039),(1676,8191327255111224582282),(1677,67102541172092063523791002),(1678,1085473625417834669),(1679,238047421874214),(1680,1094500068474699926),(1681,9298023808193931870364),(1682,9298023808193931911324),(1683,73148203422954522642923666),(1684,873796744135131270),(1685,8966135548799832473746),(1686,8265118731706551247004),(1687,123159127662688),(1688,131956429406304),(1689,133605831172274),(1690,133605831172277),(1691,8966135553747634798738),(1692,101167352111254),(1693,71939498851661743459262606),(1694,8781668101465398689926),(1695,117111881121927),(1696,8781668103114666131590),(1697,1058469072633331791),(1698,3947873480190435123238),(1699,102815075917971),(1700,119310904795302),(1701,15168299174),(1702,1026937276964856002),(1703,1017927327454445702),(1704,15369437304),(1705,1876175),(1706,14899863694),(1707,133054732378190),(1708,1085473625619234989),(1709,1630414672719790122),(1710,130857454657702),(1711,128108004450454),(1713,623994324130717185555184304282),(1714,130857051480199),(1715,122060287844502),(1716,123157785485370),(1717,7158165463547197513866),(1718,35737886384170),(1719,1121528814340161702),(1721,1121520017172856985),(1722,13892837511),(1723,1139531665762648237),(1724,76472970819354332942098626),(1725,9335174031210079281335),(1726,1121528814340243657),(1727,1080987069697228864),(1728,131956428636239),(1729,1008911877231206464),(1730,1080969470195392576),(1731,292764765795901465),(1732,1058469622188712090),(1733,1080987069697146934),(1734,8191196629828961018006),(1735,7600896314770914394139),(1736,8855274911783164182555),(1737,1080950778497720350),(1738,1085496717980573866),(1739,8929061902373466046630),(1740,1080987069696950302),(1741,123158188138560),(1742,131956429291584),(1743,1080977170870575134),(1744,9187577560622870315190),(1746,1116991675178483832),(1747,564559297937638673671957897362),(1748,589330187833995492820373520522),(1749,1135020364117450849),(1750,986391134678106271),(1751,96768768688270),(1752,131953878229050),(1753,71939498793112749145948328),(1754,8855364977177434046561),(1755,131956764057679),(1756,1080977172481187894),(1757,113262180704314),(1758,837768498281513018),(1759,15369764977),(1760,71938244450550581296488618),(1761,71938244450550581296488621),(1762,15772401839),(1763,113260301787166),(1764,9335137971074227364009),(1765,810742502202261534),(1766,37783101309053012338475037),(1767,76473487157030168680571050),(1768,131955221053470),(1769,864790096045736000),(1770,113262583488576),(1771,9298276039463032791218),(1772,1085464278964977830),(1773,123158187860032),(1774,113262583357504),(1775,123159128309824),(1776,7084391984856363483200),(1777,102816283992218),(1778,1116998273120755879),(1779,1094505567106941094),(1780,1094505567107219622),(1781,102816753819818),(1782,1071958427885191337),(1783,133055941034098),(1785,123159128260666),(1786,16108003425),(1787,138552290541665),(1788,133054732320865),(1789,136355548954703),(1790,136355549659256),(1791,139104395583661),(1792,9335124487216131694765),(1793,1139539913509036205),(1794,123157785206842),(1795,1134992874514653275),(1797,1013397337601654926),(1798,1080944184179867727),(1799,73450028905343130795131018),(1800,1080983763846643791),(1801,1080983771161567322),(1802,9150287705671201398812),(1803,9150566928848098377817),(1804,131955221282874),(1805,8264979100320718872634),(1806,100617260753031),(1807,73450877464594764864536748),(1808,589316285113278448538756702378),(1809,999887088878067859),(1810,70730351788228314701971594),(1811,128657893703759),(1812,123159932780623),(1813,138553499172988),(1814,8191178614879823151238),(1815,16175055023),(1816,131956429406287),(1817,16107962574),(1818,71032730812578761746538634),(1819,1121520565922242707),(1820,8744783635362990350530),(1821,986391685037899935),(1822,133056477839526),(1823,564568365803622983227350941789),(1824,549707643542602090121847193734),(1825,119860592648282),(1826,927825093706129432),(1827,74962256262181965846552665),(1828,1090003058870198351),(1829,128656685744225),(1830,136355548954721),(1831,8191201148272062488715),(1832,1139547611231781052),(1833,113259899133976),(1834,131951596527640),(1835,131957099675727),(1836,131951864963100),(1837,123159933730906),(1838,131956026753114),(1839,16107954335),(1840,1135028616763613340),(1841,1121502421899878560),(1842,8633787863964255625246),(1843,67103352927907749632868498),(1844,1071980967940710535),(1845,1071953480082710663),(1846,589326863472449989976341733542),(1847,7121294485151041167390),(1848,1085496717980590253),(1849,846779546229629067),(1851,1067475718978773158),(1852,589330187723269991831885406374),(1853,72846562308902719162171568),(1854,1139516821147680944),(1855,579423948580465087757011222722),(1856,7490215850328657715346),(1857,16175169712),(1858,113260301656094),(1859,1121528814339752105),(1860,133053122068510),(1861,4464548965585007419417),(1862,8043492043707663343646),(1863,12765628834750780792858),(1864,8191345281055680061597),(1865,1139544860908757149),(1866,131957033476281),(1867,13355929156955920621615),(1868,9298140884736309698590),(1869,8892402629445827535018),(1870,8892199937224012447774),(1871,1085495615516033054),(1872,1026941125657837718),(1873,8412526040113757782044),(1874,129203220455454),(1875,1071984816164249742),(1876,842273746303697030),(1877,58639839069350577686372486),(1878,1818799),(1879,74960522101592658407694488),(1880,9298276039463032750258),(1881,4612208486566060294173),(1882,596759037143114858534882631848),(1883,1139516820879220912),(1884,113260167438364),(1885,72846562335905072721289382),(1886,869298094457921712),(1887,4827778044664619290737872855204008),(1888,37782916841612276182507549),(1889,4929100957977402469016370397888576),(1890,851281496925184150),(1891,71939757268233653497479372),(1893,1071985919300157646),(1894,7121276478999942758446),(1895,132507124932784),(1896,132506990280879),(1897,101167351849095),(1898,8191178615430451536019),(1899,1094475325906346131),(1900,13356005721448725102634),(1901,9150666055327558205606),(1902,136353267253361),(1903,123159127662670),(1904,131956429406321),(1905,15973703839),(1906,8191178615430451511449),(1907,71939794188743396533059756),(1909,1090001967412740294),(1910,1099011915781652647),(1911,1121523863249158325),(1912,9187523484988258820246),(1913,76171182144862937689718954),(1914,13087727775),(1915,13355924648408021327914),(1916,1139543212849234093),(1917,1103503968993714326),(1918,15101288623),(1919,8043492070650799120522),(1920,37783211917454912755327005),(1921,1013430877135913114),(1922,589328374592853540312551121064),(1923,846779546229465235),(1924,70729281732942006387622062),(1925,123159128031262),(1926,101167352135833),(1927,626471715551038917278355177638),(1928,76171477315281164759933111),(1929,1139543211641372845),(1930,1094477526137757865),(1931,1139541010403442861),(1932,8412728729038312980637),(1933,133054732320881),(1934,133057014775922),(1935,39549157774080513297743099020107137158),(1936,124806650757288),(1937,8412557571359201657000),(1938,564559297457987292910505246854),(1939,8412526040113757872262),(1940,869297544769167533),(1941,1135041812513841332),(1942,9150566931049000927325),(1943,58337570707452373950128295),(1944,869298094524981417),(1945,65893947393870761792094364),(1946,15101190319),(1947,134156727894235),(1948,1094496769940324487),(1949,1012654900665982928595003260938),(1951,68915671624569631903293594),(1952,129758144315562),(1953,1094478076094898346),(1954,7121285483450149871763),(1955,896317493198766215),(1956,1094477526137757831),(1957,68915671629080378624761991),(1958,9335169527061367193780),(1959,76473708734137883092770989),(1960,127555094233223),(1961,547230857286301562250231775387),(1962,67706967188409581290356888),(1963,9298262511619103187123),(1964,8781492450084345192587),(1965,8781474434036232470663),(1966,8781501455634198216843),(1967,626472622208523650349258932401),(1968,76171182144862937689759914),(1969,5829869268256850755614),(1970,101167352135827),(1971,101167352135855),(1972,8412557571909225906326),(1973,133601266843678),(1974,623997044361371742119478616244),(1975,101167352037511),(1976,9298280542513306992820),(1977,9298280542510085734569),(1978,1013416031379914905),(1979,101167352111263),(1980,71939461931154746920763562),(1981,1121521114201645228),(1982,626466575550026989830371754123),(1983,133605361016971),(1984,616567892008974100318041473176),(1985,810742502202212376),(1986,1053941280395296874),(1987,824254950418882710),(1988,1139547609419391129),(1989,76171477315282263801692328),(1990,623995229164649726271867469996),(1991,14966014030),(1992,927840490828922958),(1993,8265123242997524987979),(1994,238051448545327),(1995,7084252339178893434944),(1996,828762948898177171),(1997,981870484633411611),(1998,1288149350664855583),(1999,16175186149),(2000,86446239720618525934739485),(2001,579421830598381365356782805023),(2002,123157517066336),(2004,1139516821147631786),(2005,1139544861982597307),(2006,9187564040474582171816),(2008,1008905284121591904),(2009,711654509138894875),(2010,6862891406993494630427),(2011,409860004838195231),(2012,1080977172749623354),(2013,136355684024416),(2014,1139516820946329760),(2015,136354475171936),(2016,3579082729847037181990),(2017,136355684106346),(2019,481935191867514911),(2021,132506722255014),(2022,1094502817858281626),(2023,1139544311555645621),(2024,1135043461982658745),(2025,8781501455634198249638),(2026,1441187618913443865),(2027,9335115457474271305909),(2028,8264852966542716223510),(2029,138555110088899),(2030,10588994098295986184221),(2031,123160268374094),(2032,8965986917367544127627),(2033,9187406391946964574286),(2034,1099011913835569335),(2035,999917878626377875),(2036,1013431975439229081),(2037,1067475719515660461),(2038,190771374809119),(2039,3394610777814538117146),(2040,8855464075063215849584),(2041,9298212975316300472413),(2042,66497856896844568011686036),(2043,36272091640011414164750388),(2044,6863017558368784269427),(2045,8458542304514273450104985848602655),(2046,157240296464410),(2047,103915324973103),(2048,14020088512500382269497),(2049,7017996003418975134537468550397970),(2050,8080624277619236724887),(2051,71335294344913888814252206),(2052,1121529914052772021),(2053,562999985562935327),(2054,3948013092329243402271),(2055,29058392090),(2056,1013431976647196829),(2057,1121529912375124149),(2058,1085473625216540847),(2060,35738087579677),(2061,86744375574962615928217629),(2062,1139534415682314393),(2063,12765583798204147130397),(2064,11584825526706189361181),(2065,76473745406944700699934889),(2066,1121528814339956912),(2067,842268248611438731),(2068,139103321710749),(2069,66498926925102680015872140),(2070,1139547611231649980),(2072,4612231007314721120316),(2073,76171477315281164491440278),(2074,11143121551181348200479),(2075,104576031414278396255363103),(2076,1071985917487882413),(2077,481920898283561007),(2078,563008781655957551),(2079,11585037196439035723823),(2080,1288112512663248927),(2081,83017490464799),(2082,8781523978580808564911),(2083,139104060121269),(2084,1094475876803190959),(2085,626472924476817976968210743453),(2086,1139544311555612853),(2087,103908211286058),(2088,9335110971469245931693),(2089,103916131229862),(2090,4612167939325604257818),(2091,190773656559675),(2092,209465354231867),(2093,73146875104243433854066857),(2094,74962440810697946293829812),(2095,4612122917624927969311),(2096,9298248970029465772060),(2097,1080977173152276544),(2098,9298276025712023183453),(2099,896345061634804591300392607818),(2100,71939314343690258917744775),(2101,68915671624569631903293579),(2103,68915671624575129729958038),(2104,138554572243041),(2105,14020088509750865256508),(2106,130304678666394),(2107,710651031360953757292124667930),(2108,1094505567106998442),(2109,7600761188634916823101),(2110,1026937276696379469),(2111,25841342078998),(2112,616556403856020002470684532796),(2113,136904835711073),(2114,136905372442797),(2115,8781582520427289559175),(2116,3579082731499055996957),(2117,190771374579741),(2118,1121524412534620214),(2119,1121528814339891369),(2120,869297544769151130),(2121,1121527162387898534),(2122,1071986467512123489),(2123,995398333932773533),(2124,9298262516566905512115),(2125,1121524414145699937),(2126,12987489725868378169432),(2127,1080992560543703119),(2128,564566551012904980684949651611),(2129,76472970648195005167239307),(2130,9335061411529963667552),(2131,11807276394876959727663),(2132,9335169524304802873450),(2133,1121529913448792245),(2134,981871590655615111),(2135,842270997188452399),(2136,1139543211641364653),(2137,1117024657037074511),(2138,8707921671313585160331),(2139,7158165463545855164550),(2141,1139536614840287388),(2142,76473708517959602951004314),(2143,131955221332032),(2144,9298239996914467348573),(2145,1062972121431801953),(2146,3948040130970779901981),(2147,134702188167317),(2148,9298239962829606625341),(2149,35737819275295),(2150,8855419025868774957083),(2151,564566551271195428713596698780),(2152,132506990665904),(2153,1080987068756779072),(2154,136354475212879),(2155,8043708243427744768027),(2156,8929061902373466046633),(2157,8892402629997260775591),(2158,136905372663992),(2160,122608029540410),(2162,104576031436796394391986205),(2163,8892402627795351896237),(2164,1026919682966642856),(2165,1103507265045233832),(2166,9298275991627162460221),(2167,981886983952621703),(2168,8929251052458102587560),(2169,927847637990056033),(2170,1139543211842601133),(2171,76472970796818190984118440),(2172,856725235175516114527931580442),(2173,9335174031210683146397),(2174,133602945179801),(2175,102266796187706),(2176,10552519497145816154202),(2177,42041866003513378390705030607846908076),(2178,68915893003518413156712602),(2179,9335174003719334912054),(2180,1288142753730093153),(2181,9335174020763376689248),(2182,10552591554739853672539),(2183,10552465438552627986491),(2184,10552591554739854082154),(2185,1139535513248047272),(2186,564568062428469947000065081500),(2188,8228198217561643622548),(2192,138555109589116)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577122,get4 s2577122 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577122 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x193476786a313f1 0x3c840ea879e83fb 0x3c3413f81fd0426 0x21c0228003059e) (w 0x7546988a0303ab 0x42ec875864483ab 0x1dbc3ba41fd8b1a 0x44046358eb91f42)) (q (w 0x1a4434a8923128a 0x1d447ce43dd844e 0x1f1c43887610632 0xf761ee87fb0f02) (w 0x19220fec24503f9 0x92c10b903906c2 0x94c0d283dd03fa 0x19340568f0d0562))) (q (q (w 0x2a3c02281a90f92 0xc16781d506ca 0x38c3a841a9810e 0x6a20eac319029a) (w 0x2c0c4e641a989e6 0x7f632683270652 0x27340f78f332071 0x2c0c3268f0d04ba)) (q (w 0x2abc02781fd06ca 0xb3c022864d0352 0x492022c0870006 0xe0018045015a) (w 0x1fec3c08fc710a9 0x3edc42e404590d2 0x6742fc85a0809f 0xe27c8002810f)))) (q (q (q (w 0x6a619f833b13f1 0x7f618389630225 0x3fea1b0cabd1f39 0x19c446f43dd9246) (w 0x254485890f6887f 0x180428c8b9c8927 0x28547c845e98bf2 0x16642f48f851b7a)) (q (w 0x191c2c1858d0b36 0x22322f4c9390c92 0x19de3f486018c1a 0x1a8e3268c2715a9) (w 0x54008800b0f4d 0x252e0ba8e628da3 0x6a4196833b2045 0x27361688f5505a2))) (q (q (w 0x4222502cb930351 0x25444fc4a99895a 0x2ad643b8ff09543 0x43d2573ce450e8d) (w 0x69468f4afb848a 0x3d0c27386ed03ae 0x12b4427808f0a02 0x21447c7860b14e2)) (q (w 0x10040914b4d8eba 0x2d8a091c4f3169a 0x11944284b4d82ea 0x391c0914b778e7a) (w 0xc8678f4f169a 0x13fc27990bb0442 0x3e3a091c2cd058e 0x235254cc75d1532))))) (q (q (q (q (w 0x225c37285010802 0x2d362798a990d4e 0x14042528f131c7d 0x2d3435388970dca) (w 0x2d3627f84f32176 0x2d345c9c40316ed 0x13fc11080030246 0x1e9a091c2cd058e)) (q (w 0x2c1dd8019218a 0x3e4475180150022 0xb1c1668123067e 0x48e27f84f32176) (w 0x8845a6c0031ea9 0x28125cec12309fe 0x1d747c78a71011e 0x281627f84f32176))) (q (q (w 0x23545fac2470589 0x225c37285010802 0xcb43268a050d4e 0x42ec0918b9d0352) (w 0x1d12353c4ff09e6 0x171c4ec90a908ca 0x431420088a5048e 0x1a9c70a8b771c2e)) (q (w 0x19340918b9d0352 0x13cc85d82210006 0x13cc85d89cd09fe 0x48e27f82210006) (w 0x23647a780e121f1 0x43e20d4cdcb067e 0x6a43ba80e71d4a 0x12b428086e5123a)))) (q (q (q (w 0x1e3423284f30efe 0x1df416382d1059a 0x13fc5a641a98e62 0x367c74e8c568d4f) (w 0x1d3c0d486a70676 0x13fc11080030246 0x1c1c2498a028247 0x1b9428084a50c92)) (q (w 0x3844a8814b112e 0x2d8a0d4c34111b2 0xc12249d0b1024e 0x2294249879f13d2) (w 0x23640d48b770802 0x13fc110800312a2 0xb3416882c70682 0x124e42c86d08353))) (q (q (w 0x1b9428084a50bd1 0x237c3388897142e 0x2bec0d18dbd0926 0x17a627983411406) (w 0x221a353c465100d 0x280a368c74508ca 0x11946d2470795f6 0x6a42f487071f06)) (q (w 0xc16382d1059a 0x6a609184ff0442 0x40d22f4c1270c91 0x2a8246cc6970cf2) (w 0x114c29f49cd8682 0xa0c2fc82ad0a32 0x1924323870d0b7e 0x2e4c280470d8c9a)))))) (q (q (q (q (q (w 0x2814252870c940b 0xc12582e1139a 0x1bb438384ff0442 0x2364879834106ca) (w 0x48c1a081a906ca 0x48e27c8ddd1d0a 0x3ea20d4c2cb1921 0x1c1e4a88f2313d2)) (q (w 0x2e32091c4fb0245 0x443a386cccd0422 0x13e43fb49cd89f2 0x2bee27c8f909543) (w 0x140425584f910a5 0x2a844e688970dca 0x119444a49cd8806 0x13e45c94aa18e9a))) (q (q (w 0x13fc1108003139a 0x3a9488849cd85a2 0x3ecc46f8e8f0f1a 0x1b9448e86ed0cf2) (w 0x12462488774969b 0x12445a68a990ef9 0x14043768679090e 0x121c27f89bd09f2)) (q (w 0x2d3433c84909533 0x1cda5a6c4870dda 0x2d3450246a78d4e 0x88400184f916ee) (w 0x121c27f89bd09fe 0x27364e68a00971b 0x44025c9c4f31c2d 0x13cc4de4b9d89e6)))) (q (q (q (w 0x19e45ce4c2789fe 0x2e4c61385010dda 0x2e7627f82210006 0x1e344728ea52219) (w 0x19e434b822111b2 0x13e46fb48e58dda 0x309e47285010956 0x13e447284ab1409)) (q (w 0x8840018c271542 0x236474248e589fe 0x33de27c8c278dda 0x33e628084ab1bed) (w 0x280c686c54f0bf5 0x13e4687ccf908be 0x1dfa67bc8e519ee 0x347e37688d909e6))) (q (q (w 0x27364e68cf71401 0x33de44784bf0ecd 0x280c27a840b2181 0x12ac5504d618a02) (w 0x33e46878d71940a 0x280427f82210006 0x35c467c4d0f89f2 0x26cc0eb8d0a99f3)) (q (w 0x35c646c8e9c9a17 0x1dec0d28f6f0311 0x2364113826701fa 0x35c4125895d2122) (w 0x88400181751a16 0x13fc1b283670d2e 0x342e279849291b3 0x41ba6b8c60b10bd))))) (q (q (q (q (w 0x3c44047860b10f6 0x372c7908da5029a 0x355e6ab88509b47 0xc2483a820b2185) (w 0xb1c33c8da32212 0x343c37688d905a2 0x182c3c548d9939a 0x13e446c49cd8f1a)) (q (w 0x91c27c8a0291b3 0x236646c82cd06ca 0xa3415684491621 0xc62b4d0f84fe) (w 0x84c19e84ff0442 0x26d468789f911b2 0x2e342804d0f91b2 0x1df26d1cb9d1c0e))) (q (q (w 0x381c24888a7169a 0x1bb45ce8679090e 0x9fc156808f1b46 0x342a5a6c8d90672) (w 0x401c7c28abd11be 0x372c7908dbd0a4e 0x2a6255ec22113f2 0x84c62b4a99971a)) (q (w 0x343c5a68abd067a 0x236427f82210006 0x243443d4abd89f2 0x354455284bf08ca) (w 0x3e0c79085290ec6 0xcac19489f90f7e 0x8840018abd064e 0x243646c830d09fe)))) (q (q (q (w 0x3694232905f1a15 0x39bc3df8f831b7a 0x13fc1108003067a 0x2af454c8b9c957b) (w 0x2af630589d49533 0xca47908da51e22 0x243416382d11532 0x423c6b0490d91b2)) (q (w 0x24341668c270c9a 0x117c84d85fa9533 0x2fd22fdc90d1532 0x358454cc90d0c9a) (w 0x88400185fb1726 0x24341668d1f09fe 0x236419585fb11ca 0x17ee27c890d059a))) (q (q (w 0x7240e88bd31ed9 0x1db2472c2cd0332 0x23944a54b4d9a22 0x17ec1a782210006) (w 0x13fc48681970332 0x9a4114494b91b2 0x52c62c80e110be 0x2292114c86110c6)) (q (w 0x391c2804b8d8802 0x9a48304b9d89fe 0x3444047876b055a 0x8a45a68637029a) (w 0x1bb437386791286 0x13cc4de8a99173a 0xb3418682210006 0x6642fd834f1946))))))) (q (q (q (q (q (q (w 0x236427f890d032e 0x245a114c4f91296 0x10047c845fb859a 0x33d442948d9956a) (w 0x252e2de8401121b 0x365a114c4fb0451 0x33d431c4a99a0a6 0x13e46ee4c2790a6)) (q (w 0x222091c1230452 0x8a609b813d0876 0x1e7a21dcb2b1405 0x2a1c21d4c579aa2) (w 0x328e6d5888e98b3 0x342e19e83390925 0x31661a9812318b1 0x4362687c79f1301))) (q (q (w 0x6746214d1f8332 0x358600f84e69887 0x17926d1c24b1d79 0x14f422e4dab8a72) (w 0xaaa703c2b11be3 0x33945794dab9b56 0x23bc21a892e9c13 0x10646eb85e10a6e)) (q (w 0xe4421c8a829c7f 0x62c63e4e4591de 0xe9458280b318a6 0x280a629cb9b153e) (w 0x85409f45a78b4e 0x193a737c33d06ca 0x385c84e45a78b4e 0x368a67cccf910c6)))) (q (q (q (w 0x3ac42ef819d051a 0x368e2d482ab0a72 0x3e32635cc6b10c5 0x117270bc2c70f3e) (w 0x3b44314e758a76 0x31f422d4e859012 0x3ae60d98ace9d4b 0x3c42764c3910909)) (q (w 0xab427382d10a72 0x2ec0c54ee984d2 0xce475e4f138166 0x3cf64fa875c9e67) (w 0x2e626d2cabd1b49 0x3bc47b64b99867a 0x182c4454ef185a2 0xe946a98ea49e9f))) (q (q (w 0x20240f088889d4b 0x2f2c80288c09f07 0x354c63e88c3160a 0x3c226a9cedb074a) (w 0x149429f4f0984ba 0x3d3e7a7888c9f1b 0x116a7d0c60b1119 0x125c8564fa7874a)) (q (w 0x2c7924497824e 0x1212792c0110346 0x11741d68537171e 0x32742d04faf88ae) (w 0x1b1e19f86c6993b 0x115c22e83ad0909 0x3f262da83f89f8b 0x1fe25aac3a116a9))))) (q (q (q (q (w 0x3bec3024e1b9c36 0x125c0c34605941a 0x191a24bcb3b06d2 0x3c8a302c605146a) (w 0x39f415682b10392 0x314a506c32d12a2 0x125a629c5b50832 0xc1c105821100fe)) (q (w 0x9a47f08f4314ee 0xc643504497865a 0x200c4418d910ece 0xfd27f8c88f1df7) (w 0x92a00ac015030a 0x102c55a5005842e 0x1d5407287f8a00f 0x40be305874aa02f))) (q (q (w 0x2ffe0568bff1209 0x40d654d88a70ebd 0x3c246d580111461 0x2b4c6a8864f12ba) (w 0x2f4c0d98269055a 0x193c75c8da29463 0x7442a04da384d2 0x3843cc505f8366)) (q (w 0x1d8c751506183ae 0x9142c88e829d47 0x41b6514885c9d07 0x35ae85b81bd1ad5) (w 0x1d7c3b28a150eb9 0x423e0298990a113 0x426e15985391bad 0xda284ec5db0a85)))) (q (q (q (w 0x1e42854c24521ce 0x42e601c806318f2 0x385a860c41916e1 0xb341688fdb0326) (w 0xcf44cd451b8a36 0x55c85c815a9337 0x42e65f28e178172 0x2bc15389ad0325)) (q (w 0xfa610e83e8a187 0x3f3279cc4f31e71 0x16a45544fcd8a4a 0x33362d78ccc9553) (w 0x1c32813c0fd204d 0x16dc480470d8b5e 0x3fa62788fe89203 0x421a2d8c5b11d35))) (q (q (w 0x19348344e9b8b72 0x1a8e2ab86a2a0d3 0x3c1a621c2e11885 0x16dc7bc4f0780f2) (w 0x41162db90449ef3 0x42f2736c64d1cd9 0x409c2415087833a 0x3b161428ec48907)) (q (w 0x16225cfc51d173d 0x60c2f645898a3e 0x3c3e2948f0e8bdb 0x3152811c2d52045) (w 0x2d48614c55943e 0x2fb60cf8beca17b 0x381a7b6c2d11ed9 0x13e47524e078c9a)))))) (q (q (q (q (q (w 0x3d4e7a983089d4b 0x354a833c56520cd 0x14842f64d5389f2 0x17b60cc90228a43) (w 0x39ea797c2c71e5d 0x16a46194e7b9d9e 0x2dc40118d269867 0x408e10889e89a4f)) (q (w 0x3af619d8ca51d79 0x3ef2861c4031099 0x39c3b24fbd858e 0x2efc7698790a1b3) (w 0x2e40ab815b0072 0x19148028368977f 0xacc08c85d90682 0x1e445b880210832))) (q (q (w 0x2e40ab815b0072 0x21a286fcbbf059a 0xb3473e50e38b0a 0xc1c81182112206) (w 0xcb47a68951175a 0x125c29c82b2a1cf 0x1314089801700ee 0xfc0ff82111676)) (q (w 0xcb41348f43060e 0x126c1358e80892f 0x34ba875c5e5093e 0x1422879c86b150e) (w 0x2fe468650f5a132 0x177287bc54f17f3 0x19bc2de50f986f6 0x4406073876c8cdf)))) (q (q (q (w 0x142a7a2c2671e89 0x52815c4d52056 0x68c62b800b0022 0x26d4309832711ca) (w 0x3db200ac21305a2 0x2df20d1c19903a2 0x3e72472c2d1051a 0x2a1c61e5103928a)) (q (w 0x27d607389f4a213 0x1c1a779c21b1de5 0xcb47a183690416 0x16cc4b947079f7a) (w 0x99c0c44973835a 0x6e42db8edaa21b 0x7d45e28dc0a21f 0x26b482251118b66))) (q (q (w 0x369288bc1b90b6e 0xb1c1b34da5859a 0x443c2918f210d32 0x140288dc23b047e) (w 0xcf449d511d8956 0xda46278da89277 0x36a688d81b90b6e 0x90c75dc1b91d75)) (q (w 0x2bc288fc7c92237 0x212a891c3770712 0x7245b05125880a 0x44a60b7850ea24f) (w 0x52a895ce150ec1 0xd3a896c7891b22 0x44be1b38a5f14a2 0x247417b8b311951))))) (q (q (q (q (w 0x5a48964b318d3e 0x416e0cc905aa263 0x44ce19e823b06c9 0x46289ac7ad1471) (w 0x34ba08cc1571616 0x7346a94b0ba11e 0x16d46268d4b1d4a 0x354c2028d569aa7)) (q (w 0x347a752cad30a32 0x3a947a75137859a 0x3c847f0851a9d4b 0x368c05d80b31d62) (w 0x16dc7748eb91e12 0x146e569864f04d2 0x5a46b58b0b10d5 0x126a585cb371dea))) (q (q (w 0x12d45974b378832 0x3e8c4e2825310b6 0x19c4491831901c6 0x16148444d6b9f3a) (w 0x19c450b8d6b0eca 0xc648104d6b9f3a 0x368c47187649b47 0x19c433a89230d26)) (q (w 0x36ac0478253029a 0x30f46b584191c0e 0x2b4c3278a871b8e 0x1dfc25a89f49b57) (w 0x381e3ba87870e9e 0x1f2462c8b0b1b55 0x2c2c77d8ea50a36 0x2b4c28d87c918b2)))) (q (q (q (w 0x24c43c74dab9d4a 0x20243b68f831d73 0x31645698b0b1b56 0x2c2e752851b0f92) (w 0x371a6d5c16921e5 0x371e3c28e0718a6 0x1774774c53708b9 0x106471f8e45054a)) (q (w 0x193c5438d6b1c7f 0x2b4c6e3910915a6 0x1f2462c8dab1616 0x36ac77d8ea50a36) (w 0x146c3e48c5915a6 0x5a475c4b0b9d4a 0x20243b68f8310e2 0x2b4c3e48c591616))) (q (q (w 0x2c2e7568ea50a36 0x2dc26d5ce070f11 0x371e01c80091c1e 0x117429d8fd10bc5) (w 0x10743b88c6504d6 0x56c01c8dc70f22 0x30f22f1c0b902ae 0x9946d58ff11ad6)) (q (w 0x2b4c71f8b029ad7 0x178c5438d6b1b8f 0x2b4c28d87c9225e 0x2c2e7568b0b1d4a) (w 0x5bc3e78c591a61 0x2e6c70687a29ad7 0x3f4698902b0842 0x82c7a282290202)))))))) (q (q (q (q (q (q (q (w 0xb1c5b7824b042a 0x1f2462c8369059a 0x354c1958d6b06ce 0x2c2c569851b0a32) (w 0x3f1c62988549ad7 0x21b456988691a5e 0x1e04433886b0c16 0x2c2c0b781610ff6)) (q (w 0x314e6b587c918b2 0x3b540ab80f30f21 0x35c25f2cbe50172 0x22126b8c1e11f6e) (w 0x404461e8d710c16 0x3d3c3e48c591a62 0x2f9428c8d531ba2 0x2b4c6b58c531616))) (q (q (w 0x3a5484e82b2910b 0x2dc45da81bd0756 0x55c079815b0f22 0x2f9605c8bbf1daa) (w 0x112c228894d15e5 0x44d422a494d8a86 0x34bc4a685370bb6 0x27cc027494d9fb6)) (q (w 0x25364a6804f9006 0x3fc24f84c71a61 0x42dc6e8894d0832 0x2ec7ed864f150e) (w 0x2b3c0e882b104d6 0xdac5b0819b0366 0x3fe3e48be515a6 0x1eb451c8d67072d)))) (q (q (q (w 0x1eb67ed8dd7054a 0xa942f084450a1d 0x11742ed909a929b 0x23bc3d68537129a) (w 0x92c10a819f2056 0x85632782cd06be 0xcf4685900d1f09 0x2e841cb424b861a)) (q (w 0x92c10a83688f5b 0x371c1638d2f187a 0x3fc1668a871ba2 0x1f245698be518b2) (w 0x2a1c6e38dd1009e 0x2b4c3e48c5901fe 0x35ac629888517ca 0x8fc82240ff9616))) (q (q (w 0x313c7894215859a 0x3fe75680fe8497 0x10141da88c110a1 0x178a37ec5850dfa) (w 0x201a442cbbf17ca 0x2b4c28d88870dfa 0x223444a87d31d4a 0x2d9a07fcead01fe)) (q (w 0x19e482046fd88be 0x1fe468887548fa7 0x29ee0718a7a929b 0x181207fcb2b01fd) (w 0x408c7d482a50e0a 0x3d7c0cb8c450b3e 0x3c248738c891e9a 0x1e8a302c32d12a2))))) (q (q (q (q (w 0x1c1637187ab0802 0x1daa567c4c521d5 0x2c2e3e489ef1262 0x2b3a17dc25305f5) (w 0x1e7c2ef4acf8832 0x1b1c3228f210a4e 0x2d9e26d850c8d8f 0x36ca5d0ce790465)) (q (w 0x8fc1b54be5859a 0x30b6616879e987b 0x44c2629c0e71d1d 0x31648794d0b82de) (w 0xb343834d6b8f92 0xcb41b483671ebe 0x125c3024d719f7a 0x5a407f8ad30c9e))) (q (q (w 0x1da224bcd6b02de 0x2734585860b1262 0x18167e187c903c2 0x2b4c28c8d531c32) (w 0x125c6b5816902de 0x27360b48dd09263 0x1172585cf9b0f31 0x126c29b80411e26)) (q (w 0x10642628acf093e 0x78458589cc959f 0x449444149cd82de 0x386456789cd1b8f) (w 0x1f24498864f130e 0x2b4c0b4816f092e 0x181224bcd6b01fe 0x354c85c8e1916ce)))) (q (q (q (w 0x125c6b88d6b0a32 0x1dc2302c0ff15a6 0x2e486f841d1be2 0x24c64c38e188ee3) (w 0x371c0f08b0b1ba1 0x193c3b88931159e 0x2b4c24b8d710f92 0x3fc3028d6b130e)) (q (w 0x3fc6b5849716ce 0x237c3c044979d5a 0x125e59584968c0b 0xc123b8c2671ec9) (w 0x448a115c2ab0456 0x8aa498c38506f6 0x6b4627422b9e46 0x2b3e1358f64939b))) (q (q (w 0x1e424b5c0b312d5 0x3c4485b4b0b815a 0x41ca5b3cfdb0316 0x2f8a6b5c4ab0e46) (w 0x3df26e3c2b30102 0x2f4a6ebc309066a 0xe485081ad0462 0xc2c1988335021e)) (q (w 0x37c613481f31e86 0x375e6eb81ed1ef9 0x24b61ce892d072d 0x61a703c0f51a35) (w 0x383e184830704ce 0x38fe08180f50dd5 0x115a722c30d1309 0x4147164e7988be)))))) (q (q (q (q (q (w 0x311e0768c469d4b 0x304275cc4130bc1 0x2c2c3994ed58166 0x65405f82f09617) (w 0x24c458590b70322 0x2c2e7cb88109263 0x335277dc3371c1d 0x1444754f458626)) (q (w 0x30be1358c2e9ebf 0x3b927bec43d027d 0x5dc06b4f8382be 0x2276021889c9f2f) (w 0x3ede25583150c2d 0x27327e1cc25101d 0x6b411949cd8482 0x3f862d682411fa3))) (q (q (w 0x2b4265bccb71c1d 0xa0c6764ad18102 0x9261248ece99db 0x1792752c1091d49) (w 0x1df27f8c07d00fe 0x1382806c7871d1e 0xec47550119212 0xc547fd4e3b9c76)) (q (w 0xed453450219246 0x410636d8e8ea057 0x2cc690509d81da 0xd5c45f82f6a143) (w 0x56a45fc6b30d4a 0x16e44f050b982c6 0x28f286fc1b700b6 0x34fe0048d3f0842)))) (q (q (q (w 0xaba693c0091a4d 0x16d42ed85451d2a 0xf1478150e79a96 0x3ae62fb8eb8a1d7) (w 0x2b62879c8c707e1 0x11442514ad984d6 0x448e238869aa213 0x1152892c3c50935)) (q (w 0xbc2897c37b06ee 0x62485b82b3014a 0x44c60ca8191030a 0x43aa89ac13f02e5) (w 0x43c25041098212 0x3e3463e50eb878a 0xe141bb88c298fb 0x34640c58d4a9f1b))) (q (q (w 0x2d0289cc3a518ee 0x2d0628c818b1e26 0x2592892d1251505 0x25967548269020e) (w 0x28e2754cad71a3d 0x1d1289dc379077a 0x20f41cb513d812a 0x44fe238846f10fe)) (q (w 0x27a28a0c471225d 0xe7c63d5143848a 0x23041ef8a62873f 0x2bcc5228b5098f7) (w 0x32f43f44a459212 0x451618986a096a3 0x105e1c884171505 0x27da634c0b118d1))))) (q (q (q (q (w 0xc8c51440a38146 0x24bc8978d4c93ef 0x66c17389b4a28f 0x27dc40451498342) (w 0x452e3aa88011006 0x153c7e581c91d0d 0x5a42854e879f5a 0x40c08386e29f5b)) (q (w 0x21dc41a8396a29b 0xdec00b8d2aa29f 0x6944e3515186fa 0x18343f35153856a) (w 0x455e4d389d2a2ab 0x456616083192241 0x218a15dc2bb0fad 0x456e44488531d1e))) (q (q (w 0x218a8aec25313a5 0x27ac17c5101a202 0x41b6836885a93d7 0x116a8afc06113c1) (w 0x216a8b0c023003e 0x1ab40f0889711be 0x3b0266cc35919b2 0x203c40f8ec18b0a)) (q (w 0x20643ab8811102e 0x1d3c7608788a2c7 0x3b063bf877d0f0e 0x1e9a8b2c6711f39) (w 0x1af400c87a31522 0xd6235ec08f0176 0x1e9e44b86ad134e 0x122a8b3c2b71575)))) (q (q (q (w 0xadc455516981da 0x45a28b6c09522d7 0x2aea8b7c8a714f2 0x2144407873d0586) (w 0x3e54370517199ea 0x45ce1dc84891f2b 0x2ca27f7c0ed1fdd 0x32543c04b29912e)) (q (w 0x1f8443487411f26 0x212c7e38842992b 0x280c42a51758efa 0xc5482c8c26a2ef) (w 0x249c5145179901e 0x3e4c3c0831515de 0x204c435885510d2 0x23c36f88bea2f7))) (q (q (w 0x45fe6518870a2fb 0x159a0efc33903bd 0x1ab4357891d1286 0xb0c86b89eb11da) (w 0xc54428873d19b6 0x203c238847308de 0x212c42988491086 0x2efa8c0c4a5108a)) (q (w 0x247474745e38bc6 0x27940a58776a307 0x320c40f51859f66 0x1ad433c91850eda) (w 0x46167d98e8f0dc2 0x3e6c3d3c7a70295 0x46263bf8811230f 0x46143c387a7102d))))))) (q (q (q (q (q (q (w 0x3e7c66d91891f66 0x336a3d3c4a508de 0x32328c2d163102a 0x32328c4c3b91f66) (w 0xee48c5c0e70632 0x45568aa8886a31b 0x1e028c7c4972241 0x3f0c42151919fde)) (q (w 0x309a7e1c45f10a6 0x1c8e40783150e46 0x41b2612cc251b09 0x214a8c9c811062a) (w 0x30947085179a2f2 0x33fe16d8cfea32b 0x1e228cbc49722a9 0x2c6a81bc85d206e))) (q (q (w 0x10043fd48a99152 0x466e3068794a333 0x2caa641c6b51905 0x2424274519d89da) (w 0x467e450851707ca 0x468632785ad0f91 0x40f43b290571951 0x468e0f0918ca0af)) (q (w 0x469642d903d1021 0x46228d3c69b1671 0x94c83b518983c2 0x1e1c7d1cfa311be) (w 0x41de18a8fb32312 0x465c7d98f951d1d 0x203c07690549f2b 0x214c421877d1096)))) (q (q (q (w 0x3fbc3bb50558f92 0x33627f7c3b9207a 0x1e1c40b80ed062a 0x226a66cd1a51fde) (w 0x3b1a44dcfd5012a 0x24dc5974ec78a46 0xe2c1c684e0926f 0x15bc59084889fdf)) (q (w 0x1a7c1dc81e1207e 0x2b82590c72d123a 0x91c731503d8bea 0x40fe27d8b2a9cc7) (w 0x1f228d2d19d1c55 0x33662d6905519b2 0x4156422861710a1 0x3b44be90211619))) (q (q (w 0x2ce44aa8ddf0ca6 0x2c362528cd91f3e 0x279266cd09d102d 0x404284ed0210d5e) (w 0x4046450851707ca 0x1ab4357869f126d 0x3b48d4c9e5126f 0x40fc18a84a51e16)) (q (w 0x46746ef51aba33a 0x467472d51aba356 0x45f474751aba356 0x3b4434897d1522) (w 0x90c2d48ebaa2fb 0x1e044aa8c590f92 0x46743c28b3905e6 0x3a3a75dd1ab207e))))) (q (q (q (q (w 0x3b442288691fda 0x1f7462c911e9fdb 0x3fb42d488510c1a 0x3fb420184a505e6) (w 0x41044344fed894a 0x45d43e4511f908a 0x10345a551758486 0x3aec8d38fec9697)) (q (w 0x1f2275dd1ab233a 0x404475d4fed91c6 0x77c7d84ebba33a 0x396a0efce631336) (w 0x306a75dd19d1d76 0x3aec8d251ab8aba 0x203c18a8c269d77 0x22140b39170a34b))) (q (q (w 0x1df4428860d0fba 0x19da8b8c4ed05e6 0x415c3e451ad880a 0x58c20691631d5a) (w 0x46b405c888508ae 0x415e27682f3094a 0x45c23d6c9710f59 0x415e2528ebb20ae)) (q (w 0x115426a84d91a99 0x2c5c20682c112e2 0x45541dc85851692 0x12944bc8677062a) (w 0x10343d651ad89da 0x135426c83151692 0x3b043c487770f0e 0x3aec252917120ae)))) (q (q (q (w 0x9d4304505789da 0x10342f081810872 0x45a40ee825300e6 0x24745e182f905ee) (w 0x1cac39086b50cc2 0x21448d283150c1a 0x1294423884b101e 0x443a039c0ed0b9a)) (q (w 0x144c29087c90382 0x15a450a8633062e 0x103450787211692 0x3a3c3d686dd123a) (w 0x135426c83b90b0a 0x458c40c881d102e 0x3b403991ad2016 0x13b475d84a520ae))) (q (q (w 0x204482c919280e7 0x1ce75d84a500e6 0x25f40c0c4010ced 0x37f47db8d3083bb) (w 0x3aec03991771afe 0x2c5c89482c080e7 0x19dc2c288c50772 0x3aec2768497232e)) (q (w 0x427c434427580e6 0x2c5e24b81dc862f 0x1b946d4816b1739 0x40dc62c891d0f92) (w 0x28525e1c2f310d6 0x10044fe4a15941e 0x2f0e50481dd1786 0x389a6d4d0b310dd)))))) (q (q (q (q (q (w 0x282458b84fb1786 0x3aec252827509ca 0x125c329427580e6 0x21525e1c4ed162f) (w 0x210c42e8bc30802 0x1ce75d807304ea 0x9d620683b50cc5 0x9d2331d19f00e5)) (q (w 0x22843d68b530b06 0x135426c84ed094a 0x9d675d80730cc6 0x116c0ce82a91d61) (w 0x145c1d085a51756 0x25e466d85af1142 0x136413a8315102a 0x3aec03984ed0cc6))) (q (q (w 0x198e18a8d7e84eb 0x9d603982752021 0x3ac25e1c16f179d 0x9ba6fec1a10a46) (w 0x2f0c8cf4e27883a 0x9d613a80731787 0x40427dbcb9d1089 0x1f2213ac07304ea)) (q (w 0x1cac34b9057844e 0x160c0d281b90c72 0x16bc4508a451756 0x129418a88e90ca6) (w 0x4042522c86110b2 0x5c42874bc39786 0x29145e18810a0b3 0x1ce75d807304ea)))) (q (q (q (w 0x136434d871d0c4d 0x3cf4425427589aa 0x27cc8c64a45909a 0x2f0e17988830ece) (w 0x1c8279ec3152351 0x1d943b38a291642 0xc5479e80e721ae 0x1294730919f230a)) (q (w 0xe842ea8c049cc3 0x9d466d87ad0aaa 0x1f2473084d509b2 0x1a6c2768ebb1d5a) (w 0x3ab43e44c0580e6 0x309279ed0771cc3 0x161c43588331fee 0x18e431b8a2904ee))) (q (q (w 0x2474330872105ee 0xc5c2e68e8f0dc2 0x1ab448e900284ef 0xee4612842913ca) (w 0x161e31c86370b0e 0x122421283fd1441 0x30942c38721123a 0x21ac43a85878772)) (q (w 0x2e42898d2a9fef 0x103439684571516 0x3fdc5148b490e42 0x31a417985cd0772) (w 0x9dc077831709f6 0x184c3318a0921a6 0x198403782f684ef 0x1b8433888a70b0e))))) (q (q (q (q (w 0x1e2481b80ed2042 0x100440c85cd10ea 0x9dc8bd9179213e 0x129460290110cc6) (w 0x1e72037c0731d76 0x2e54747427780f2 0x249c74745878b0a 0x14ac31346639452)) (q (w 0x1ba3cec4391212 0x14ac2ef4b959626 0x294e588862714a6 0x18dc3908b21062d) (w 0x2c8627d8bd8862f 0x2c8400c85870dc5 0xb8c11480e101e6 0x179c18b830d06ce))) (q (q (w 0x282427083e714a6 0x3ab4569879d0f92 0x193c63482f3094a 0x139467f816109f6) (w 0x1cc0378ebb172a 0x3ab47d187c880e7 0x3b047d984ed094a 0x161450a86dc81e7)) (q (w 0xc645e187651d1e 0x467c7d980f3148a 0x1f240398ebb094a 0x13b489484ed1d5a) (w 0x14b42ee406f80de 0xbec2ef40738c4e 0x1bfc37085130cc2 0x3ce07683b91d1e)))) (q (q (q (w 0x1e2217dca031929 0x1bc71943179cca 0xb6c713406f9d76 0x2c4431585dd0bbe) (w 0x1e760b782568dff 0x397250ac07308a9 0x2e1a037c06f1d76 0x29163168c030b6e)) (q (w 0x1be75d806f04c9 0x2aec49b858521b1 0x2f0c18a8cc706aa 0x1f245959163110a) (w 0x141c23984a51d5a 0x13fc8cf918108e2 0x1e9a49bc2f300de 0x1e9e27f91810b52))) (q (q (w 0x24dc3d38f3d22c5 0x13fc8cf9181094a 0x2cac8c947a780de 0xb0c54286af1286) (w 0x218439f88110ebe 0x11c4252919f0f4e 0x21da3d3c06f08e6 0x21cc5a4853f0b52)) (q (w 0x22842068443062a 0x21644248971102a 0x3c6429185250a4e 0x1e9e03784a50f4e) (w 0x465a49bc4971189 0x2cac5e182c113ea 0x3ab43e48f950bc6 0x467c49b8b1705e6))))))))) (q (q (q (q (q (q (q (q (w 0x1bc2838471094a 0x125c13745e38f4e 0x25c46fe8937883a 0x3c642f149f58342) (w 0xbcc23887a713ea 0x3f0c42245e380de 0x7723d3c5e300de 0x57e179815f110a)) (q (w 0x57c442d19522f5 0x117c25287a71656 0x10cc242901109ca 0x57e03785e31fde) (w 0x21123d3d0211555 0x438c43547238e46 0x294e708885493eb 0x1c8c5298c251a61))) (q (q (w 0x1294808815f1672 0x10cc270839308be 0x1df20afc5e300de 0x100443747238f4e) (w 0x210c391880e8f4f 0x2cb43c34723908a 0x2aae24b897c950b 0x58455581df1a61)) (q (w 0x21a41dc84a52322 0x77e2728855108a 0x23142008b2b0ced 0x178c0af81df092e) (w 0x2cb61c98b389577 0x45d45014b959406 0xc3404a87dd17ba 0x19e43308ffb0292)))) (q (q (q (w 0x3b428086ed0dce 0x117c252873d0efa 0x10cc5ca84e09787 0x1bc2f18abb03be) (w 0x350c422415f82be 0x57c2d385e302be 0x3c8487e8b0c82bf 0x221473d8997047a)) (q (w 0x193422f84a50e46 0x121400184fb088e 0x110457985031fde 0x77e037843302be) (w 0x24ec79082df1879 0x77a2d3c16b19f6 0x2bcc00185a72022 0x3fbc22084e5090a))) (q (q (w 0x1bc219815f0a06 0x169e4b88b3883bf 0x210a2f1c8850e45 0x220a391c8451786) (w 0xee45454885a06e 0x178c7188722932f 0x129422f84410b4e 0x140c27d81df08f2)) (q (w 0x21520efc06f02be 0x40440ef45a78c0a 0x57e037815f0a06 0x1ab448e919f22b5) (w 0x12944d382c306ae 0x463c40f41dfa202 0x3c6444a874d03be 0x1bc276847108e6))))) (q (q (q (q (w 0x2bba037c15f1102 0x1bc71541df923e 0x7844f5406f82be 0x1cf442583130586) (w 0x203c42890d70eba 0x45522f1ce6102bf 0x116c05c865322e6 0x3ab41d0840d0f92)) (q (w 0x12947f485e30f5a 0x24cc49484d309ae 0x178e03782f309b6 0x1df2302c15f2341) (w 0x2552391c84322de 0x247e32991551522 0x1b843a78c830eed 0x27ae7d9848b22de))) (q (q (w 0x1cfc4088b5d0efd 0x116c04789eb10c2 0x27ae3d683a1081a 0x23c056891f0e45) (w 0x1eb41d0840d08b6 0x135c25285e313d6 0x136c499892909a6 0x23722f1c06f05e6)) (q (w 0x1b7c80f48dd8746 0x2dcc17c840d0d4a 0x212c0af831303c2 0x210c40790d70eba) (w 0x314c8aa415f908a 0x1a9648e86530582 0x2f7a48fccc706b5 0x27ae291819b0a4a)))) (q (q (q (w 0x23147af803f1349 0x57c3d187c912de 0xc4c646415f9642 0x3e4c0f080e712df) (w 0x280c55dc8690ec2 0x57c75687c921a6 0x31a40af8a5318d2 0x57e59585e3094a)) (q (w 0xe8422d80b91189 0x219a529c84916ea 0xe845ba914f0802 0x13740ee80b908b6) (w 0x2cac2f18a5309be 0x115a0afc06f02be 0x181446280ad1696 0x2aec8d046058efa))) (q (q (w 0x129430284031026 0x18160af85e31cb6 0x1034537861b188d 0x231439e80ad08ae) (w 0x1d743be831319aa 0x294e422880f10a2 0x1d843c0831322f9 0x3d143a24a6f9026)) (q (w 0x24747478765110e 0xd5a586cb9d0dca 0x1d9c44683130c36 0x2a8c37086b50802) (w 0x2b422b840d0916 0x7745378d85161a 0x18148bb8a531f66 0x18160af85e3094a)))))) (q (q (q (q (q (w 0x16a45e48f9f16e9 0x2dd45aa8a9094a7 0x219c42288690f02 0x2d545ba4b0d894a) (w 0x1c8e25288490e46 0x453a542d1691509 0x2e7420080ad1ace 0x774542891d0dca)) (q (w 0x1eb42068b0d0e46 0x129403784df09ba 0x18140af85e30e47 0x178c59591771656) (w 0x178e537884482bf 0x1cf40569103117d 0x1df4462831319aa 0x13ec40788510eba))) (q (q (w 0x13b425285e30806 0x19122f1c4fb1f66 0x175c7f588f71fa6 0x6e48878f210566) (w 0xc87e80ad1f0e 0x1162302c4ed0c9a 0x140420686ed0fa6 0x268a3e9c0ed1546)) (q (w 0x2ddc00186050aa2 0x23145ba83a10fa6 0x129442288490efa 0x151a47bc4fb09da) (w 0x11640dc82b30bb6 0x3f1c04787c90742 0x21a43c08b751522 0x29be252886712fa)))) (q (q (q (w 0x1cc42b7846516fd 0x144c3e4800303c2 0xe842a88b851346 0x1e1c4aa8b750772) (w 0x13b425287850f1a 0x2c7450d478589f6 0x283c7cf8b75170a 0x45541dc8e8f0dba)) (q (w 0x1b4250dc0ed094a 0x268c3e480031f8e 0x13b41d085510fa6 0x25c4226853e8da3) (w 0x2a4632685230a4a 0x12943c286d11435 0x193427684fb14de 0x1e1627d8d928da3))) (q (q (w 0x1f4c0c086051719 0x2dd41d086d10f0a 0x23dc53784a51522 0x178c32684ed09f6) (w 0x38a22f1c15f00de 0x2e4c7e046d189da 0x1f2400181a503c2 0x1e1632689a30a8a)) (q (w 0x178c368c6d11085 0x178e569815f82be 0x145c1f28b8f09c5 0x286e03787d39142) (w 0x7347d8904d12f9 0xe842ca8bab1162 0x2dd403788a10a2e 0x13b44338a1b161b))))) (q (q (q (q (w 0x57c03785e30c9a 0x2d2e1c58c5a963b 0x286a5aac0bb17b5 0x45a47094a1b89fe) (w 0x36c5ce86e5123a 0x1034227879f0502 0x29f42ef81cd1bca 0x165431d8bab1162)) (q (w 0x145c2188b890742 0xe5c27d84a51142 0x137c3268ec709ba 0x57c58e85e31436) (w 0x17e4790415f80de 0xc4c59889d08bc7 0x2154409876101ce 0x155449449d18be2))) (q (q (w 0x17c4313869b163b 0xad484189d096ef 0x12942f8862712b2 0x2746037815f16ee) (w 0x1a6c4e8855516e9 0x1bc0af85f10c4e 0x113c13b890682bf 0x2dfe039845893a3)) (q (w 0x215442280f30f01 0x19742de40f390d2 0x24dc2ef465d86b6 0x24a40d0852312e2) (w 0x2e36501897c926f 0x2841374b93892e 0x2e4a5cac4570bc2 0x57c59582f3126e)))) (q (q (q (w 0x78454a4bc380de 0x2f25edd19717b3 0x2b042f08b9500f2 0x2f6c4624b9588ae) (w 0x9bc2ef85130ca6 0x1f245ca840d083a 0x125c34082f31d5a 0x2cac5e18b4b15ea)) (q (w 0x2bd60af806f094a 0x294e57a8a5300dd 0xd0464e8c6d0e45 0x57c5298af509b6) (w 0x57c24b865300de 0x3e148628fb08e47 0x91474e8ea30926 0x16a454487b122ea))) (q (q (w 0x4640538a5894a7 0x14a44948b9295eb 0x1bc0af8b2b0e46 0x46405c8af49727) (w 0x193c5c98b4b02d2 0x1c240af82f318d2 0x2bd603787230bf2 0x1a5c8cb8ead1fd9)) (q (w 0x194c7d9848b0dc2 0x125c1c587ad081a 0x57c2528af51726 0x2bd603787230bee) (w 0x2e1446281811555 0x17dc0af87ad0baa 0x2bd45ba84df09b6 0x125c391852900de))))))) (q (q (q (q (q (q (w 0x14a41cb472382be 0x24de26984d7126e 0x2eac22d80251a79 0x2bd62d785170742) (w 0x1c8c1798dc5126e 0x1c8c3e9806f02be 0x14a43634b9380de 0xe5a5cac1a10336)) (q (w 0x13741a08b9515ea 0x57c6e28b9309be 0x57c24b872300de 0x1c8e862895489bb) (w 0x25f48aa82c1118a 0x17e452984e29727 0x194a529c5f70c76 0x137427d84ed1726))) (q (q (w 0x1374276806f0fa6 0x2f6e5c991769787 0x103448e8a8511ed 0x325450285e10dca) (w 0x36cc0b585f9202a 0x3b3c77c83691b92 0x1934252824312fe 0xd0426e84fb09da)) (q (w 0xbcc037815f1786 0x2a2431d85e0940b 0x9405e81bf00f2 0x15441d084590a8a) (w 0x13b400184fb0c9a 0x4552544c97116ea 0x2a14370869711c6 0x1f24544840d118a)))) (q (q (q (w 0x57c03784a5140a 0x1b445e184dd09f6 0x24f412c46d189ba 0x1b945ce816b151e) (w 0x25541dc8aef123a 0xd044be9155118a 0x96400182fa84b3 0x13b425286d122ee)) (q (w 0x57c5e184dd09f6 0x9142f1425980de 0x27640338645048e 0x60446242fb8b1a) (w 0xbec2768b8c8bc7 0x1bc32684df0682 0x24f665283648da3 0x57c5e186d104b1))) (q (q (w 0x193488d425989ba 0x294c62c80f28da3 0xbcc25286d10f92 0x3ce276806f09f6) (w 0x3ca368cc5910a9 0x3ce276806f0fa6 0x19e448e8f9d2019 0x34c45ce86ed0dca)) (q (w 0x129427684fb1f66 0x3e1c61682ac93b3 0x281605682cf21fa 0x42ec50289d91cb5) (w 0xd843c049d989da 0x27643e4812310d2 0x1f4c27684fb06a6 0x13b40af825901e6))))) (q (q (q (q (w 0x36ca079c06f09ba 0x90c75b8ecf1df2 0x21121b0c3411432 0x13b41a9812314de) (w 0x9641b087c909f6 0x13740af80f30c9a 0x137c17d49d980de 0x276436842fb8682)) (q (w 0x1bc1b087c905f6 0x1374276864d02be 0x221217dc0f304b2 0x1b9448e83618802) (w 0x129447b8a6f173a 0x9645b784fb0c9a 0x57c079834109da 0x96603784dd05f6))) (q (q (w 0x1bc26f8ec71619 0x3cc32682591406 0x45dc26e84ed05f6 0x3ce26e84ed05f6) (w 0x10b422a89d108b1 0xf942aa852d072e 0x29ac37f91131ca2 0x17c44ac869b0c4e)) (q (w 0x1bc179815f01e6 0x57e237892881e7 0x1b9212ccabb1025 0xbee46285010d4a) (w 0xeb45c289b70a89 0xee44f58b750762 0x455446285a903c2 0x2f5c37044dd8f92)))) (q (q (q (w 0x1f240568e8f1a72 0x25f424280e70626 0x2114409876104b2 0x10cc2528b4b10d2) (w 0x14b6499815e84b3 0xbcc03780f304b2 0x140437488be84b3 0x435c3ae83130d4b)) (q (w 0x236c40c46d1901e 0x2b420186d08dff 0x117c252825905f6 0x14b42198b4b090a) (w 0x1f4c07982f300de 0x3cc179806f0a5a 0x21545d8875e84b3 0x129429682591022))) (q (q (w 0x3cc22f806f05e6 0xbee5958d3084b3 0x1b46037825909b6 0x203c4288e8b0e79) (w 0x10ee21d86d0910b 0x3f1c368c9a30f91 0x236e3c0886912fa 0x25e247bc3b11862)) (q (w 0x7247908261123e 0x85c2ee85e10a8a 0x24ce73d85c10c76 0x193449983611109) (w 0x247437686b50762 0x23dc22f85010dca 0x9645ba84df08da 0x140c27d844112e2)))))) (q (q (q (q (q (w 0x1bc079843b088e 0x9645ba8c31094a 0x10ec220897100de 0x3a2c39f436181e6) (w 0xd84430881110aa 0x25c412c84df08da 0x129421d84410a06 0x966079845f00de)) (q (w 0xd86276846f126d 0x2aac4be8a050005 0x219c2198b4b090a 0x1bc079825906c2) (w 0x13ec46d443b85e6 0x2dd41d883ad1556 0xbcc1b088670876 0x10ee037825901e6))) (q (q (w 0x140e47e84df0fa5 0x96421d83610fa5 0x2216179806f01e6 0x221446dcc3116e9) (w 0xbcc21d836110ce 0xd86037825901e6 0x193400182431cf5 0x2d2c24282591656)) (q (w 0xd8427f80f30866 0x10747748ff08877 0x29c327811902ae 0x125c1798b9302ca) (w 0x28145ed411989fe 0x10ec08c84fb0006 0x2d2c27184850726 0x964079843300de)))) (q (q (q (w 0x137208cc36109fe 0x4640798e2f092e 0x137221dc25900de 0x26e412187c90246) (w 0xd841a9843b0c9a 0x9641a0895116ea 0x10ee079811900de 0x178c24b81230da1)) (q (w 0x2dd41d883ad0876 0x3cc08c834112a2 0xd84037825906a6 0x46450d83608233) (w 0xd045ca88da86c3 0x3cc037811906c2 0x2c5c12c411984b2 0x281432943618232))) (q (q (w 0x2d2c24283610006 0x21640af82590866 0xd8608c806f01e6 0xeb458b87850ca5) (w 0x216c1b08b750762 0x57c42a8259094a 0x46403780f310b2 0x9642818e1084b3)) (q (w 0x2164421815f10aa 0x466079806f0232 0x204212cc0e71661 0xb84708436192ce) (w 0x39c59889da8877 0x17c423887611026 0x259c3ab44dd861a 0x137428086e504b2))))) (q (q (q (q (w 0x96618685f108be 0x9641708a032215 0x117c1b0425988e2 0x19ac12c8855061a) (w 0x129403785f10866 0x10ec079811908e2 0x19ac12c884310aa 0x17c42388433094a)) (q (w 0x966079811900de 0xc341a089671029 0x9645ba886712a2 0x117c08c847108ea) (w 0x1be252806f01e6 0x2034491831305ed 0xa9454d83670ce2 0x44bc4ba8507011e))) (q (q (w 0x138c375863f09da 0x4c1c3838909d2 0x3b41298017001a 0x3ce4138ef50ef6) (w 0x138408cc4ed2281 0x9661c383891fb6 0x1af422c845f03bd 0x5c009837706f6)) (q (w 0xee44158ef50ef6 0x15e441188271062 0x17c426d8af10c9a 0x177407982590c76) (w 0xe241bc91510bca 0xdf41c2837b06ee 0x1be25282f300de 0x394356918322a9)))) (q (q (q (w 0x2314160895506b2 0xd868ce84e481e7 0x20043aa82910ee9 0x144c4cb443b8fee) (w 0x1c84206872d15e6 0x200c191914b1692 0x200440487550fe2 0x27dc16044dd8fee)) (q (w 0x250c89091550cee 0x25e466383570d5e 0x333c30690ec8a07 0x129428190bf0d7b) (w 0x2cbc07090ae8da3 0x2d32375c3590d5e 0x1db4444878f2036 0x394331477b90a6))) (q (q (w 0x206440b87570eee 0x1bae3bd86eb101e 0x1bac1868e731e85 0x2fcc1348b6712ca) (w 0x299c27486d118ca 0x129403784dd1d5a 0x25e2368c4e509da 0x140e25285030d7a)) (q (w 0x1e1670b80b91751 0x61c0ff8a430ee1 0x3d0c18390ad007e 0x9a43c286eb061a) (w 0x3ab453384e90a06 0x13b4252806f09ba 0x13941b086d10a0e 0x1b4683d88528a07)))))))) (q (q (q (q (q (q (q (w 0x1e8c6f083230cc5 0x453471f88410032 0x55c8b080e1020e 0x59c0538957121e) (w 0x3ca375c47309da 0x3ce25289790d7a 0x9a4056909b1e19 0x1bac27680f30c9e)) (q (w 0x137428184e9094a 0x1294272836100de 0x14dc4ad84e481e7 0x10b4484846908aa) (w 0x467c27284ed01e6 0x218c4ee875e81e7 0x41b439586b51022 0x1d7c19184a506c2))) (q (q (w 0x467c079881110c6 0x201c07f90fe81e7 0x139407984ed00de 0x137620288c481ff) (w 0x13b428d84e98cee 0x29043c7450389ca 0x146e429876d1112 0x3cc07f83610a05)) (q (w 0x3fe0728c3481e7 0x1d543ba8fdd0921 0x1df21b0c7f91012 0x1e1a248c75d16d2) (w 0x12441dc876516d2 0x34443be45038912 0x11c48d346bd8eba 0x30a2375c0f309ca)))) (q (q (q (w 0x4322413c80f0da2 0x209c5168c29080a 0x179c298862d056a 0x209e3278a1508aa) (w 0x1cf43ee82b71b99 0x203c3ae884b109a 0x12241dc8e569063 0xc8c1ac86ad123a)) (q (w 0xd6a46dca2d110b 0x1cbc1dc82b7012e 0x236c3b287570ea6 0x9944138831081a) (w 0x2e44b28790812f 0x31a45908e19012e 0x25e276847102ce 0x33d436889110d79))) (q (q (w 0x2d143574265901e 0xc8c2068359142a 0x99472c8a2d110a 0x1bc25280970ef6) (w 0x3cc23886eb09da 0x246c4fb409789ca 0x204442d885d0646 0x129404b88630ebe)) (q (w 0x9ec5cf40978dd6 0x69c2b386330b7a 0x76c4c489431376 0x1e643388675135e) (w 0x1f7435e80e5012a 0x33d4426873d0efa 0x69e3d0875d1096 0x220c3c490cd192d))))) (q (q (q (q (w 0x69c72c840503b7 0x69c1688a30834f 0x3974309877b1c32 0x5c42768ead14ce) (w 0x99667a8632834f 0x143c04b8b13034d 0x13b403784a50dd6 0x467c27280f308e2)) (q (w 0x121459684e0812f 0x1e7a079cfef0866 0x425c184826303ce 0x154c6f981270262) (w 0x69e2d48f9f0b46 0xb1213dcfe71ccd 0x2eec64342c58b52 0x168e0558bb48acf))) (q (q (w 0x3814357c4ed1c5d 0x25f2375c06f0fee 0x1abe357877b8572 0x2d9c52181f31ef1) (w 0x2f4c05980ad1e22 0x9a40dc8e1d0566 0x1abe37586af104f 0x1abc375cf9f1671)) (q (w 0x2f4466d46af8b52 0x22163ff8df31063 0x9a485780e12081 0x21a440987810ef6) (w 0x41847a148db908a 0x1df482a830d215e 0x37746fb840304d2 0x40fc3e488db0ef6)))) (q (q (q (w 0x1294442919d0dd6 0x1abc2d4809700de 0x1bae47387bc8d5f 0x115c22d840d0d99) (w 0x6f405d84e68d9b 0xfc07c8186910b 0x3ca47bcf43187e 0x185a079d1a708f2)) (q (w 0x194c44288f7061a 0x215459c87f910c2 0x216443188111062 0x25c03784a50d5e) (w 0x20c604788aa8d5f 0x2fd47c581a71275 0x10cc2f08b19202a 0x1ec4270842d0872))) (q (q (w 0x90c2d684ed1d9e 0x37ca0d3c06f1c5e 0x3e2a270c06f233a 0xbba487c7b504c6) (w 0x266c6228127187e 0xc548890f048a 0x16a45fa919d1656 0x11cc287490f8656)) (q (w 0xcac0b08e069223 0x69c48784e09267 0x3ca0d3c0970d5e 0x1482079c1a7233a) (w 0x1c844cb86330a96 0x1b7448e89bb141e 0xee45a484890642 0x3c643d641a78b0a)))))) (q (q (q (q (q (w 0x138627684d509b2 0x201c0d3840d2332 0x200440487f11006 0x148625287ff0fee) (w 0x19dc36e8a0f132d 0x44848aa83b90912 0x10342528513118a 0x21dc0d3887e8a97)) (q (w 0x3ab20d3c873102a 0xd5451646af89da 0x22cc4a186ad184e 0x3c5415a82250d22) (w 0x1f24185801103ae 0x3f4186832f0666 0x152c4428b4111ee 0x336c27083a10bb6))) (q (q (w 0x1abc27684a50a46 0x89445d891e89c3 0x5b418481d712f2 0x1f242878131024e) (w 0x152e2768f190d5e 0x22ee69e80251755 0x231489081a70a95 0x1384579840d094a)) (q (w 0x1c2447b41a789aa 0x69c2a5c885154a 0x3e40c541a789c2 0x1484413877a89c3) (w 0x14840d3877a904f 0x243e037809701e6 0x1f2446d89df1bb9 0x4c452d878503ae)))) (q (q (q (w 0x221447b830d025a 0x209c252890f04d2 0x25c0798521034e 0x113c273412d80de) (w 0x3e2c098cfe50366 0x23dc19783330e12 0x148c0968b8d110a 0x25c0798521034e)) (q (w 0x152c5c6412d80de 0x1bc29081a7025a 0x2912096c0f3012e 0x175466d85550742) (w 0x11c413a87ad0d36 0x69e27684d509b2 0x9d63fb91991005 0x15aa26ac3b9213d))) (q (q (w 0x1366429884b19ea 0x14862db81af2125 0x16dc1d581bb0a8d 0x3e40c383048a97) (w 0x159e5dd856711ce 0x239a3c2c5b71749 0x209e182830901fa 0x1f7439e89130e49)) (q (w 0x138246dc845101e 0x13541f744e181fa 0x243e4fa887089ab 0x9a47bd81b30555) (w 0x24de48d8a289227 0x28224b2c88511ed 0x69e0d38e31034e 0x1d024b8d0270021))))) (q (q (q (q (w 0x22b43a349759b0e 0x26de20087e90f12 0x4b24e8c6ed0cf2 0x39740798097034e) (w 0x3c64287412d81e6 0x183443f49d989da 0x27644f5c7e513bb 0x27de276816f092e)) (q (w 0x15142b1823f1601 0xcac2b383ab0376 0x9d64fb85b704ea 0x1fec3e48c590c29) (w 0xcac47b8b8c940b 0x27dc7f78275140a 0x25c096806f01e6 0x28144428b8c9437))) (q (q (w 0x27dc7f7827500de 0x1bc079812d012e 0x13ec499412d9436 0x25c0d3812c84eb) (w 0x2544d7409781e6 0x4b638f809681e7 0x69e21684391fc9 0x25e04b812d2021)) (q (w 0x10e46208a6b1f01 0x2ddc1db412d885a 0xede3ff815f0faa 0x24ce3fb8af91b61) (w 0x381403783b7012d 0x2bd21dbc06f0fee 0x31c09b49f79862 0x1d5c1488816940b)))) (q (q (q (w 0x28a614888869437 0x22aa518cfe9123d 0x1ad4518878d0532 0x20741dc84890dc2) (w 0x23c3068861110e 0xe843d6845b081a 0x12944ee892902be 0x1f2446284d309ae)) (q (w 0xa6604b84ed1d5a 0x28c44eec14d0ee5 0x122437086b50cf2 0x1eb422d840d011e) (w 0xee4494815f0742 0x1f7c3f287e70fae 0x135c27684a50532 0xa66462809709a6))) (q (q (w 0x25f48aa87230581 0x134e4628299207e 0x38a2391cc4f11cd 0x134e14c88c509a6) (w 0x2824518c60d1b51 0x1dca269c4d30532 0x1f843a9903f218a 0x1f843f38cc50fbe)) (q (w 0xa6614c84d30fba 0x149c75689f7072d 0x22845c784ed09ae 0x134e04b85170fa6) (w 0x2cac51842998532 0x25c14c84db118a 0x1f7426d8cbe9143 0x228604b82991142))))))) (q (q (w 0x2c0f38e7708c1 0x3d442a88559010e 0x25442b381bb0a96 0x19e438141bb866e) (w 0x1d2c83388ad08c3 0x455430689550772 0x154627d8b850ca6 0x15444bd89d11739)) (q (w 0x1cb4833455189f6 0x1fa42808b850dca 0x1cd420083b908ca 0x1f7c3f687e10fce) (w 0x6ec00188c50aa2 0xcdc4a88b75066e 0xedc14c84db1142 0x2a8c4a5012e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,4427691501835755372583),(1,123160269013145),(2,14499438098204019736582),(5,1026919682631073927),(8,1026919682631073931),(10,76171513983568989845381297),(12,1053922586415644778),(34,70730425570687812551573551),(38,66498447071048940483936394),(39,72544183234991227417255967),(50,113261375897743),(51,71939794188743398680805580),(55,1094496220117319739),(57,9187577560621595115719),(67,9335147007963584495797),(69,116560246309013),(75,9298253509369731334338),(76,2292159902540046309876428223627270),(81,932333094467477639),(116,71032730835103358228185226),(121,247723820579020825),(127,10551947467966604615705),(132,8302025745497601597579),(138,981886983952629915),(139,878304192523108507),(140,16711950531),(144,4612122900030191558685),(145,1004403328727646255),(146,100616656593046),(150,5050921696969480116896857270435992),(152,9003105605287809573033),(172,1013416029702013070),(175,9335079445721964552386),(189,65591310097082835581280412),(192,1117024661197824079),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,14905419600110310195234),(200,873791246241448070),(201,873793445264703622),(202,873797843311214726),(209,76171514204247570341306537),(211,1094496219781619895),(212,1139547609419407541),(213,1324087979945549830),(221,5132051339313353912715127010222237),(223,819750800968704134),(234,4611951758295274070038),(237,39881586497184346132241155703190446109),(238,1117024664017092687),(239,29319845736440269612998687),(242,10994736881380184383498),(253,837765199746654346),(254,65893393987040002270527634),(255,1053937981860438154),(256,1053944578930204810),(266,873804442864312489),(268,41875144472763757057525538908229812372),(276,465519862336850895076083253388),(277,4624854911611423452702424729747624),(280,833262149740863630),(292,72846562313390372985077928),(293,71939461913135400608907415),(294,131954281685166),(295,136903694680169),(299,75264044999740252650471581),(300,1135040711592984771),(301,36272091640008663909163026),(306,940906974040069923420387377230),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(314,873804443132616861),(315,102266997989527),(317,67103352927907751042203800),(328,3948017612972643049501),(330,10588723865274370416666),(331,58639839069355527435075730),(332,5030639287365902201925107312935068),(348,136353267761249),(349,9150449851754151936057),(352,136351656935452),(354,16174678185),(368,139104932995265),(373,1116998273120780440),(375,1116994424628682904),(381,123160202166368),(395,8855491084563197567006),(397,136354408104033),(402,2515266397298923014271456770277404),(420,1139543212849340589),(421,1135012671898730652),(422,9187564022332975931565),(432,76170370253894177950154810),(449,1805998431794724930),(461,21878071302),(463,136903694868681),(471,133606300934345),(475,73450397984367283470287030),(477,581899224122280501407271682186),(487,1121528810715914419),(488,981897982156300426),(489,1053955576194228362),(490,71939720343215909902057670),(491,1053962173398212746),(494,1032515439619671655611281924127),(500,138554573168781),(505,113813011087502),(506,1121502422369714342),(509,13893189774),(519,1522279351851835410),(522,999917878827466899),(523,73450877617735296687448270),(528,1089990970819895442),(536,133606434652190),(541,579418204928168571984446971962),(543,228704525967391),(560,2973983),(566,1026940025743884441),(571,1071957328440713386),(573,76473450488747293545136322),(577,9335110969817562456221),(584,856716772695067061192363753550),(585,981883686357368922),(586,1139547611231772854),(587,136354341593271),(604,123160268881950),(605,14942425704640249831490),(606,124259780731049),(613,8412710713539151020189),(617,601709891639039951626095214748),(618,100954161428872561898938438),(620,896344759624742151614636867626),(622,136353267761265),(624,1022419930287661190),(626,1135030266232520860),(627,1094477526070509718),(628,136355549659318),(641,7018293141067373108565363972071506),(650,23757471843),(652,16242262243),(653,7018337715373039016012984512905307),(656,136902486646953),(662,626465670110194010354309611676),(677,15168036999),(678,197920146923559),(680,5030639291295021850186887120552118),(687,1085498365570318505),(688,136905573867689),(689,1117024664621220008),(691,73449401725068867697614982),(694,1630397080600928330),(697,8043694749126906568850),(698,1076485117055426698),(703,4929214864178786508055403566620806),(704,1085498364765012141),(707,309520072839559989372977274906),(708,33853944816845430664478764),(709,7383693401798483610300883088785451),(711,136905372819661),(720,9335151511563211866284),(721,122060287451271),(722,1135039063399170220),(723,10552546536335765930043),(728,1085496716705767594),(741,8633913996085943459883),(745,940939013525403965817992208413),(753,1117024662809133153),(756,9335115454173991379099),(758,1139547607406141609),(759,136904298455193),(765,1085473625350676640),(768,136355548889143),(769,9150688575525389566132),(770,76473708770192521050906777),(771,1135041812513849524),(772,1135043461982617780),(776,222109402808374),(778,136351925583930),(779,4612231007314788229180),(780,1657391190910009401),(808,14351864145614343323654),(809,136354073067610),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,15089887040847405711394),(814,508966138500620344),(815,19260629030),(816,3547451),(817,309519165923766794971609792538),(818,1256559277255524418),(819,43435205845018),(820,3449113),(821,76473561110659443088392348),(822,3547421),(823,157787502772328),(827,136355549462640),(828,3547423),(829,103908211154966),(830,8228094636420488282251),(831,1769969634775760962),(832,9335151511563211907253),(833,783706608773414958),(834,11031603344631304355874),(837,3285347),(839,9150666049830000517337),(841,3481903),(843,3547439),(844,8412584596255769239727),(845,16711983320),(846,8191286716664982528139),(847,3383611),(848,481918149437284378),(849,136904366088361),(850,3712052368799887024581642130251802),(851,9150422813660022513722),(852,75264044999740254395662530),(853,80273610948675),(855,1843375),(858,3547457),(859,3285357),(860,4206308063199978160194),(861,1824012830304206914),(862,10552465438556990169166),(863,1089951383434608754),(864,1837523629186318402),(866,27380998150),(867,626471413319574983329378107560),(868,3383631),(870,67103352657642289470496842),(872,9298086840439994327101),(876,1080966171660509242),(877,23287029786),(879,3514715),(881,1080944184179867760),(884,3514721),(885,601709588411321238805166506118),(887,824256049930616982),(888,1116972981198831736),(890,123709756276893),(891,7969822201690503487641),(893,2974017),(894,122055857741907),(895,8855301932278463569979),(898,8855446074956612452486),(899,76473524077542662844252320),(900,136355885326525),(902,133606435012781),(903,4612122915974116999197),(905,36272091640008665385680948),(906,837769598330101899),(907,9334921798841869369497),(908,29058670652),(910,9187528012779088347330),(911,1925345),(913,4929214851785857893864218459160710),(914,175926222970905),(916,6604497364079528575018),(918,3383659),(921,684627416971264024),(936,1292566082363998234),(951,11585118278274758623261),(952,102816686727315),(957,136354475917494),(962,136904365695145),(968,8191178609932020826246),(970,819735405792378934),(972,25841342079002),(973,864771402066083904),(974,75264044999740252650741917),(975,1026919683100868776),(977,927821796849270862),(979,1117015860944183375),(981,1008886590141939808),(982,73450434868851531243421890),(984,1085498366912733360),(986,8633923006042299809964),(988,539798683541831705747122258066),(990,8633918497494601515146),(991,1135006073687965820),(995,8265123215508995563547),(996,1425454),(997,9039913525041905909856),(998,810743601982406702),(999,131956429144110),(1001,5132051339615622351192119685169308),(1043,73449401725068867362070662),(1046,1053958323832209555),(1048,83017490432031),(1056,1134987379708313724),(1090,133603213631623),(1099,3383583),(1100,35738154688534),(1101,2398346975798534291481),(1102,1071978770997797003),(1103,8707854107422429126827),(1104,5030639287668244391342999596433590),(1105,35738154688538),(1106,9150666047626010296409),(1107,1288079525166702614),(1108,309517351944683001578791362589),(1109,35737886253078),(1110,157233854013465),(1111,130856380915847),(1112,133606435258566),(1113,3383599),(1114,194069909463069),(1115,23689682966),(1116,131951999328286),(1117,71939425100724141580206231),(1118,130857723322563),(1119,129361814882671981649944602),(1120,1695946),(1121,74962256325244460224544966),(1122,136353267761230),(1123,8781650092016101015691),(1124,584376615431939790232647909516),(1125,1071978770997665931),(1126,1058448728514674830),(1127,601709891897159250223108923542),(1128,136354475212913),(1129,129204831371294),(1130,8855419025868775497821),(1131,481920898216427567),(1132,8855364995871413698657),(1133,554659404363929979563012718670),(1134,8412715208892507955335),(1135,157236270161951),(1136,1080956830509563958),(1137,166033436925999),(1138,9187564022333110149301),(1139,8965991420966902775942),(1140,1058470721632542810),(1141,100615985512590),(1142,1441220604597854264),(1143,1135043461982617785),(1144,8892402629997260824749),(1145,1085496714558021771),(1146,11142887376095554420783),(1147,73449401725068868234485894),(1148,292766965087682586),(1149,4611978784842518511658),(1150,76473450479740094625972418),(1151,8412728729038447386818),(1152,127558516924591),(1153,68311392898444385069744174),(1154,136904768422041),(1155,1139547611231568050),(1156,133605831188693),(1157,1013431975439237273),(1158,9298240005716868702286),(1159,9298240005718076661856),(1160,123709957603481),(1161,75264598411050421000175785),(1162,3481935),(1163,1085473625417785504),(1164,3121473),(1165,25569009724),(1166,3383643),(1167,1441288232415461441),(1168,2842939),(1169,3416379),(1170,1292566082363932698),(1171,3121499),(1172,9335079445721964413122),(1173,1139531664957218976),(1174,626466576730749234180510990490),(1175,133605361385670),(1176,614085967522666196054358179974),(1177,1058467972048699450),(1178,122060556427459),(1179,4612194984015327404092),(1180,16980418780),(1181,869290946961080477),(1182,8855306453475109806254),(1183,100617260753046),(1184,9335079443522806939842),(1185,3416445),(1186,3514655),(1187,136905573728409),(1188,9187573042176412975271),(1189,911200040096166714914433204321),(1190,10552519497145681133599),(1191,123709555335328),(1192,16980418748),(1193,15973752991),(1194,136351656951838),(1195,1013412731167121555),(1196,1139547611231617208),(1197,1949921),(1198,869297544769192109),(1199,133606032556210),(1200,1139516821147631770),(1201,103366643826827),(1202,8965991421517195829405),(1203,436899747295928380),(1204,4612231007314788229149),(1205,999919528296505491),(1206,7084265876919165763648),(1207,227808473021317092718367973402),(1208,8412557569709195894923),(1209,8670811988390934077609),(1210,67705454140998943601254431),(1211,136355683762240),(1212,136352328237120),(1214,136354475720800),(1215,1085473625686343855),(1216,1139547611231699122),(1217,133606502391978),(1218,35738154819622),(1219,1843407),(1220,3416411),(1221,133606435078322),(1222,76472970819354883301900482),(1223,1135044010932404336),(1224,1695886),(1225,1139547611231748312),(1226,2744607),(1227,109412398870107956041179215),(1228,8781650092015765282955),(1229,1085473624679514269),(1230,1139543209829310624),(1231,990912328639307915),(1232,71939277553793149131014278),(1233,127556637876399),(1234,100617059385486),(1235,1134992872366907451),(1236,8929061886975671803965),(1237,9298212941231439749181),(1238,15973507238),(1239,25841073643542),(1240,8781519474430888452238),(1241,869297544702107818),(1242,16711983288),(1243,86447051359343370377633871),(1244,1085498366644265136),(1245,3481969),(1246,1135030266030686301),(1247,132505648308422),(1248,9335124487215729164461),(1249,122059683381383),(1250,94905289007684416478355482),(1251,35737886384166),(1252,130856783569091),(1253,4612208495362153349176),(1254,8892402600856377434251),(1255,102816753819802),(1257,2398346977999235465242),(1258,1089970077414260850),(1259,16616688737389691836617105506075492358),(1260,8412728729036769198237),(1261,27649384508),(1262,1288129559589732374),(1263,35738154819626),(1264,71939720181062681064751242),(1265,133057014022241),(1266,175930249584699),(1267,175934544551992),(1268,1026919682631098536),(1269,16644874422),(1270,76171218835662161023672476),(1271,9150639005139001606187),(1272,8191345281055680061599),(1273,8855491099955487432747),(1274,8855491120847081283680),(1276,8412544060560386654376),(1277,1071985919098314891),(1278,131956428505167),(1279,1071985919098216587),(1280,14966071386),(1281,16107815009),(1282,465521373494125413362618785932),(1283,626466576841461225469628711106),(1284,131956429406286),(1285,132505044336841),(1286,76471679376112044857458838),(1287,3481963),(1288,139104060407989),(1289,1071960626908471438),(1290,9187577560621997818066),(1291,3416427),(1292,1085473625686335657),(1293,579413972580698003049355411487),(1294,131951865110556),(1295,122060489121946),(1296,4206308054953573842962),(1297,1013416029702013078),(1298,1139544860908855483),(1299,136354475917432),(1300,614088986073629031045777317917),(1301,123709958037715),(1302,131954280882240),(1303,133605361270938),(1305,122059884912775),(1306,8412715218238961189014),(1307,986391134476787871),(1308,1026944424662892738),(1309,16175055055),(1310,115462613680263),(1311,1013431976714297501),(1312,104576031414278396255133725),(1313,1116998273120706712),(1315,76171514204269013838307544),(1316,8412728729038447247554),(1317,1058442130840731787),(1318,1121528812863299737),(1319,4612167953620597465117),(1320,1080970025589129376),(1322,133605831123122),(1323,58337054090517623562469515),(1324,74960522106096258303393944),(1325,1094477526070542490),(1326,869297544030929050),(1327,106115221528736),(1328,139104060407869),(1329,128657491878092),(1330,1094496769940324502),(1332,355825057190371354),(1333,136905573990569),(1334,122059885191318),(1336,3579078226246335963158),(1337,999919527894032538),(1338,6973675491067398676618),(1339,1094498968359362743),(1340,2842911),(1341,173177041051677),(1342,134156727967954),(1343,1121520017173266582),(1344,139104597278893),(1345,70730351792736862400528588),(1347,1818831),(1349,13356005721448725102666),(1350,136905372844208),(1351,869298094524833945),(1352,16309330143),(1353,194071923007513),(1354,32342381650910976496230442),(1355,596759038582087010818897346733),(1356,8929075414271926919334),(1357,1288061931101593622),(1358,68916557171886655438127242),(1359,14094557334),(1360,9298275989428407902297),(1361,3579082731499056414746),(1362,1099011914909311159),(1363,102815746965565),(1364,132506319249577),(1366,123323420671525002857349186),(1367,869297544769020057),(1368,15052993577441682907202),(1369,1121529912375025817),(1370,1080962878159519856),(1371,15772401871),(1372,8191286701271417012363),(1374,1089970077414260857),(1375,194065882890262),(1376,122060287918215),(1377,9187577560621595115701),(1378,9335151511563212128460),(1379,1139547611231748280),(1380,1139543211641249949),(1381,16711950556),(1382,8892398125847945052354),(1383,133603012305043),(1384,116010826260627),(1385,1925342),(1386,1121527164267331753),(1387,1071980968544755881),(1388,133605830877331),(1389,14794797708855044898882),(1390,3579082731499056414794),(1391,1071980970021150855),(1392,136905574195416),(1393,1121502422369616022),(1394,1139547611231781084),(1395,1080977170467921944),(1396,15973810371),(1397,1058469622188753101),(1398,1121529911972389045),(1399,12765561280205473407007),(1400,614085967522756282893936935095),(1401,9298276039463033012434),(1403,1441218405574606873),(1404,16175161566),(1405,1004401684494221390),(1406,8191340772507713495179),(1407,869297544366366874),(1409,1949915),(1410,14497235151),(1411,1949903),(1412,16712081644),(1413,8043645193034236928064),(1415,101167352135815),(1416,1121530462130938039),(1418,123617277192009961460531234),(1421,104576695564619044209549341),(1422,76473745618638075261067458),(1423,9187563984943204278332),(1424,14496817287),(1425,1053937981860438159),(1426,562985691508891674),(1427,21542199322),(1428,1292601816894627896),(1429,1974494),(1431,1032515441575152628765896966170),(1433,5030639278600046207995986853429398),(1434,981886983818403975),(1435,1094496770007457994),(1437,1139540462862344379),(1438,16175169768),(1439,136904298946765),(1440,70730536269173252066197638),(1441,122059884773511),(1443,4612208486017445355549),(1445,1008927827197239452),(1447,1139544860908806301),(1448,131955221250102),(1449,9298253519816232632522),(1450,999917878022430855),(1451,71938244396500788295458962),(1452,15101296856),(1453,226507516026905),(1454,544971291120312342),(1455,157234122448925),(1456,8855306451275415355552),(1457,1085473625619144864),(1458,5132066196407620016681475903127746),(1461,136905372827824),(1462,9335169527061367455956),(1464,122059884716167),(1465,118761349963929),(1466,9335079443521531822237),(1467,76473745663672421998854338),(1468,1139540462862213293),(1469,9335137999664952606893),(1470,136905574195384),(1471,9187577560621595115670),(1472,9335169527061367455961),(1473,8929224050653963911366),(1474,16175087817),(1475,136905171419337),(1476,133606837936329),(1477,1103483076057931942),(1478,1117024664017289398),(1479,139104530219221),(1480,1139544311555596466),(1483,1085496717980950733),(1484,8412584596254762442891),(1485,122059885043847),(1486,106394622792125097779667036),(1487,4427691484241421729826),(1488,71939720181063231424790694),(1489,4612208489316651565116),(1491,19194372127),(1492,100617260548231),(1493,130857051955366),(1494,1139516821147566234),(1495,436899747295649814),(1496,3579082729848245280797),(1497,1585335794821431325),(1498,122060287426695),(1499,73146911988722182323912850),(1500,8929066404872709161106),(1502,1058449279075721355),(1503,999900284628238495),(1504,1013431976714576029),(1506,9298240007917838819515),(1507,15101296800),(1508,16175005897),(1509,1089993170245845193),(1510,1094493470600011923),(1511,15101264032),(1513,1094477526137757862),(1514,3394610782210705539094),(1516,264948790484262719457119920175),(1518,1121502422705299632),(1519,8781695138456325701800),(1520,1139544862318362829),(1521,8929061901822569136274),(1522,4827778044664508610275629688283308),(1523,136904097472662),(1524,136905573728345),(1525,21476352065),(1526,75264524673627466696622253),(1527,1121521666105114818),(1528,75264045004238355592478914),(1529,122060287697031),(1530,132507124637865),(1531,76171514204273961640632536),(1532,5050916749441153707409455313330359),(1533,131951999180830),(1534,1121523865061171353),(1535,9187478466584238284953),(1536,8966117539901095518355),(1539,75264192578196443430985902),(1540,9335169527061300076717),(1541,8929070911221921120426),(1542,1139534415682822360),(1543,1085498367650767017),(1544,842273746773524627),(1545,1121529912375042229),(1546,842273747780214938),(1547,134706416558269),(1548,1139539913106366621),(1549,1121523865061089449),(1550,136903694672041),(1551,9335174030111171870889),(1552,123709958062173),(1553,9187528012229667905686),(1556,4612208486566060326968),(1557,1094478076094881946),(1559,1094498968963309715),(1560,133606435135689),(1561,9187563984943204278331),(1562,1288059732078313497),(1563,1067475172176052429),(1564,76473745663674071132086466),(1565,66499000473371151367766155),(1567,1094478076094898330),(1568,1121529911972421813),(1569,1139543762806513837),(1570,869297544769175725),(1572,6715326495144419672203),(1573,1058467972115964102),(1574,15571108047),(1575,1071953480082833547),(1576,9039931532844889342146),(1578,68916963058801972490772634),(1579,6789212565475876470904),(1580,106115153797167),(1582,19194404895),(1583,1121502422705299616),(1584,1026942225639629000),(1585,517249969341432040698140394104442390782018),(1586,1094496769738727571),(1587,136905506963669),(1588,1094496769738530963),(1589,10552672637127211860092),(1591,1099011913835520147),(1592,136905372745935),(1593,1071984268556034183),(1594,1089990971155439762),(1595,14497210515),(1596,13892804755),(1597,128657693294799),(1598,9150666055327558607046),(1599,9335169527061703000269),(1600,136903694557337),(1602,1794255),(1604,626472622208523650349258932396),(1605,8191178615430451511443),(1607,1094495120471482569),(1608,1139547609419415733),(1609,1139547609687883957),(1610,318541518243955759350364316440427875754043),(1612,6715367030839668039826),(1613,136903694753961),(1614,9335151511563211866289),(1615,1121528813332922519),(1616,1135041812513890484),(1617,1135039061318140001),(1618,131953543487662),(1619,134156727967922),(1620,12765561280206010277917),(1621,74962367014719950161510598),(1622,133055739748507),(1623,999886538786586759),(1624,113261912268854),(1625,123159128227894),(1626,123157517049910),(1627,58639839069354977142194310),(1628,927841586380546102),(1629,131953609793590),(1630,113261912399926),(1631,123157516771382),(1632,563003285641371677),(1633,131956429209654),(1634,1080963972637253686),(1635,1116992773347090489),(1636,1058448728716075162),(1637,873792346357121158),(1638,133606435012778),(1640,14020088505352482938909),(1641,1058448728715903115),(1642,4464548965583463874585),(1643,3947895998738931843119),(1644,579413970219510251416828993567),(1645,8412728729037172129949),(1646,68917073752784910211891357),(1647,102816485294234),(1648,819754099772031030),(1649,122607761104950),(1650,133605831155925),(1651,1058449279075868826),(1652,133606435135701),(1653,8892402596458196713614),(1654,139102986346675),(1655,1085498367919546567),(1656,1071984269831037097),(1657,6899902026121131114550),(1658,8855491110951476633678),(1659,9298239962829606887517),(1660,106394770402113085169139809),(1662,1094478076094660755),(1664,139102986313901),(1665,601707171482019217629267410998),(1666,1121529913046163637),(1667,96768768688297),(1668,103366643761299),(1669,86447051553017398090276976),(1670,1121528812863496375),(1671,626472924476817994559859818664),(1672,157236269932573),(1673,131956429013022),(1674,626466576841461225469494444186),(1675,20268245039),(1676,8191327255111224582282),(1677,67102541172092063523791002),(1678,1085473625417834669),(1679,1089973376754573481),(1680,1094500068474699926),(1681,9298023808193931870364),(1682,9298023808193931911324),(1683,8929224050649534161031),(1684,873796744135131270),(1685,8966135548799832473746),(1686,8265118731706551247004),(1687,123159127662688),(1688,131956429406304),(1689,133605831172274),(1690,133605831172277),(1691,8966135553747634798738),(1692,101167352111254),(1693,71939498851661743459262606),(1694,8781668101465398689926),(1695,1089990970483851399),(1696,8781668103114666131590),(1698,3947873480190435123238),(1699,102815075917971),(1700,119310904795302),(1701,15168299174),(1702,1026937276964856002),(1703,1017927327454445702),(1704,15369437304),(1705,1117025764602822863),(1706,14899863694),(1707,136355683876942),(1708,1085473625619234989),(1709,1630414672719790122),(1710,130857454657702),(1711,128108004450454),(1712,8965959893569615552647),(1713,623994324130717185555184304282),(1714,130857051480199),(1716,123157785485370),(1717,4612208489316584456252),(1718,35737886384170),(1719,1121528814340161702),(1720,626472622134709629916601049248),(1721,1121520017172856985),(1722,13892837511),(1723,1139531665762648237),(1724,76472970819354332942098626),(1725,9335174031210079281335),(1726,1121528814340243657),(1727,1080987069697228864),(1728,131956428636239),(1729,1008911877231206464),(1731,292764765795901465),(1732,1058469622188712090),(1733,1080987069697146934),(1734,8191196629828961018006),(1735,7600896314770914394139),(1736,8855274911783164182555),(1737,1080950778497720350),(1738,1085496717980573866),(1739,8929061902373466046630),(1740,1080987069696950302),(1741,123158188138560),(1742,131956429291584),(1743,1080977170870575134),(1744,9187577560622870315190),(1745,11585118260681968443421),(1746,74962329909535129445236908),(1747,564559297937638673671957897362),(1749,4868357726708106529163214493966366),(1750,986391134678106271),(1751,96768768688270),(1753,71939498793112749145948328),(1754,8855364977177434046561),(1755,131956764057679),(1756,1080977172481187894),(1757,113262180704314),(1758,837768498281513018),(1759,15369764977),(1760,71938244450550581296488618),(1761,71938244450550581296488621),(1763,8929174493463661822102),(1764,9335137971074227364009),(1765,810742502202261534),(1767,76473487157030168680571050),(1768,131955221053470),(1769,864790096045736000),(1770,113262583488576),(1771,76472970648196653763477643),(1772,1085464278964977830),(1773,123158187860032),(1775,123159128309824),(1776,7084391984856363483200),(1777,102816283992218),(1778,1116998273120755879),(1779,1094505567106941094),(1780,1094505567107219622),(1781,102816753819818),(1782,1071958427885191337),(1783,133055941034098),(1784,5132051337498636936644635561001099),(1785,123159128260666),(1786,16108003425),(1788,133054732320865),(1789,136355548954703),(1791,139104395583661),(1792,9335124487216131694765),(1793,1139539913509036205),(1794,123157785206842),(1796,9298276039463033053394),(1797,1013397337601654926),(1798,1080944184179867727),(1799,58639839069354975732777094),(1800,1080983763846643791),(1801,1080983771161567322),(1802,9150287705671201398812),(1803,8191178623127100055686),(1804,131955221282874),(1805,8265123232005697019962),(1806,100617260753031),(1807,73450877464594764864536748),(1808,589316285113278448538756702378),(1809,999887088878067859),(1810,70730351788228314701971594),(1814,8191178614879823151238),(1815,16175055023),(1816,131956429406287),(1817,16107962574),(1818,71032730812578761746538634),(1819,1121520565922242707),(1820,8744783635362990350530),(1821,66195625441946408410366091),(1822,133056477839526),(1824,549707643542602090121847193734),(1825,119860592648282),(1826,103908211286054),(1827,74962256262181965846552665),(1828,1090003058870198351),(1829,128656685744225),(1830,136355548954721),(1831,8191201148272062488715),(1832,1139547611231781052),(1833,113259899133976),(1834,131951596527640),(1838,131956026753114),(1839,16107954335),(1841,1121528811319795872),(1843,67103352927907749632868498),(1844,1071980967940710535),(1845,1071953480082710663),(1846,67404772608979124358602918),(1847,66498041350774506225090708),(1848,1085496717980590253),(1850,1022439175298015382),(1851,1067475718978773158),(1852,122059884773465),(1854,1139516821147680944),(1855,579423948580465087757011222722),(1856,7490215850328657715346),(1857,132506923311277),(1858,9298140900131283918875),(1859,9187564047074604794030),(1860,133053122068510),(1862,8043492043707663343646),(1863,12765628834750780792858),(1864,8191345281055680061597),(1865,1139544860908757149),(1866,131957033476281),(1867,13355929156955920621615),(1868,9298140884736309698590),(1869,932341341542989959),(1871,1085495615516033054),(1872,1026941125657837718),(1874,8191340757661420576902),(1875,1071984816164249742),(1876,8929296112644034846889),(1877,58639839069350577686372486),(1878,1818799),(1879,74960522101592658407694488),(1880,9298276039463032750258),(1881,4612208486566060294173),(1882,596759037143114858534882631848),(1883,1139516820879220912),(1884,139104530112690),(1886,9335133471322756522158),(1887,4827778044664619290737872855204008),(1889,4929100957977402469016370397888576),(1890,103916131229846),(1891,8781708650906891436236),(1892,9150593986187239162008),(1893,1071985919300157646),(1894,7121276478999942758446),(1895,132507124932784),(1896,132506990280879),(1897,101167351849095),(1898,102816619479187),(1899,1094475325906346131),(1900,13356005721448725102634),(1901,9150666055327558205606),(1902,136353267253361),(1903,123159127662670),(1904,131956429406321),(1905,15973703839),(1906,8191178615430451511449),(1907,71939794188743396533059756),(1909,1090001967412740294),(1910,1099011915781652647),(1911,1121523863249158325),(1912,76171514204269011489185942),(1913,623994324130726197704858771626),(1915,13355924648408021327914),(1916,1139543212849234093),(1917,626456299680560257235109888134),(1918,15101288623),(1919,8043492070650799120522),(1920,37783211917454912755327005),(1921,1013430877135913114),(1922,589328374592853540312551121064),(1923,103366643605651),(1924,8633945524040772264110),(1925,123159128031262),(1927,76473598089726430331551910),(1929,124806851911818),(1930,1094477526137757865),(1931,1139541010403442861),(1932,8412728729038312980637),(1933,133054732320881),(1934,133057014775922),(1935,39549157774080513297743099020107137158),(1936,124806650757288),(1937,8412557571359201657000),(1938,1026919682631073959),(1939,8412526040113757872262),(1940,869297544769167533),(1941,1135041812513841332),(1942,9150566931049000927325),(1943,7121285486199667286183),(1944,869298094524981417),(1945,869295345544593565),(1946,15101190319),(1947,134156727894235),(1948,133605361385607),(1949,1012654900665982928595003260938),(1951,68915671624569631903293594),(1952,129758144315562),(1953,1094478076094898346),(1955,896317493198766215),(1956,1094477526137757831),(1957,68915671629080378624761991),(1958,9335169527061367193780),(1959,136355684155504),(1961,66800641758581733673123996),(1962,67706967188409581290356888),(1963,9298262511619103187123),(1964,8781492450084345192587),(1965,8781474434036232470663),(1966,8781501455634198216843),(1968,76171182144862937689759914),(1969,5829869268256850755614),(1970,101167352135827),(1971,101167352135855),(1972,8412557571909225906326),(1973,133601266843678),(1974,76171514204269011489185972),(1975,101167352037511),(1976,9298280542513306992820),(1977,9298280542510085734569),(1978,1013416031379914905),(1979,101167352111263),(1980,8375664084311025746090),(1981,1121521114201645228),(1982,74054823978158554413744268),(1983,133605361016971),(1985,8191178614880561479833),(1987,824254950418882710),(1988,1139547609419391129),(1989,76171477315282263801692328),(1990,9150666055327692898499),(1991,14966014030),(1992,927840490828922958),(1993,8265123242997524987979),(1995,554662426678370931948009996436),(1996,828762948898177171),(1997,981870484633411611),(1998,1288149350664855583),(1999,16175186149),(2000,136355548913776),(2002,123157517066336),(2003,122060287893654),(2004,1139516821147631786),(2005,1139544861982597307),(2006,8302034753247350628511),(2007,5132063721434420260059336485830806),(2008,1008905284121591904),(2009,711654509138894875),(2010,6862891406993494630427),(2011,871584749913169895494829965390),(2012,1080977172749623354),(2013,136355684024416),(2014,1139516820879220896),(2015,136354475171936),(2018,74961665957367710313808022),(2019,481935191867514911),(2020,122059683840142),(2021,132506722255014),(2022,133606300934298),(2023,1139544311555645621),(2024,8781474434586324058281),(2026,1441187618913443865),(2027,9335115457474271305909),(2028,8264852966542716223510),(2029,138555110088899),(2030,10588994098295986184221),(2031,123160268374094),(2032,1085468127255675049),(2033,9187406391946964574286),(2034,1099011913835569335),(2036,123708548309145),(2037,1067475719515660461),(2039,1135030266232520905),(2040,133605830647955),(2041,9298212975316300472413),(2042,66497856896844568011686036),(2044,6863017558368784269427),(2046,157240296464410),(2047,103915324973103),(2048,14020088512500382269497),(2050,1080994214576505000),(2051,1080962878159519841),(2052,1121529914052772021),(2053,562999985562935327),(2054,856725236946700783730016108570),(2055,29058392090),(2057,1121529912375124149),(2058,1085473625216540847),(2059,8043618171433854951451),(2060,35738087579677),(2062,1139534415682314393),(2063,12765583798204147130397),(2065,1067478468093370536),(2066,1121528814339956912),(2067,102815948316811),(2068,139103321710749),(2069,914274159763382298),(2070,1139547611231649980),(2071,136349643333656),(2072,4612231007314721120316),(2073,76171477315281164491440278),(2074,10552519480646496935958),(2076,1071985917487882413),(2077,481920898283561007),(2078,1121529914053034165),(2080,3948017612972643049498),(2081,83017490464799),(2082,873799495061995695),(2083,139104060121269),(2084,1094475876803190959),(2085,626472924476817976968210743453),(2086,1139544311555612853),(2087,103908211286058),(2088,9335110971469245931693),(2089,103916131229862),(2091,20268302374),(2092,1013431976446140569),(2093,8929061902373466005673),(2094,74962440810697946293829812),(2095,1071980968410489001),(2097,1080977173152276544),(2098,9298276025712023183453),(2100,8228076619823022727303),(2101,68915671624569631903293579),(2102,940906974040123966614305194044),(2103,68915671624575129729958038),(2104,138554572243041),(2105,14020088509750865256508),(2106,130304678666394),(2108,1094505567106998442),(2110,1026937276696379469),(2111,25841342078998),(2112,616556403856020002470684532796),(2113,136904835711073),(2114,136905372442797),(2115,9335169496821240537242),(2116,7342811698354348181614135569932316),(2117,190771374579741),(2118,1121524412534620214),(2119,13892837515),(2120,869297544769151130),(2122,1071986467512123489),(2123,995398333932773533),(2124,9298262516566905512115),(2126,73446855664506345747865631),(2127,1080992560543703119),(2128,8966144560946687983763),(2129,76472970648195005167239307),(2130,9335061411529963667552),(2131,11807276394876959727663),(2132,8892402627795620307104),(2133,1121529913448792245),(2134,981871590655615111),(2135,842270997188452399),(2136,1139543211641364653),(2138,8707921671313585160331),(2139,7158165463545855164550),(2140,8302034719708286206094),(2141,1139536614840287388),(2142,71937912386631558665265290),(2143,131955221332032),(2144,1094496769939726471),(2145,131955220676705),(2146,3948040130970779901981),(2147,134702188167317),(2148,9298239962829606625341),(2149,35737819275295),(2150,8855419025868774957083),(2151,564566551271195428713596698780),(2152,132506990665904),(2154,136354475212879),(2155,8043708243427744768027),(2157,8892402629997260775591),(2158,136905372663992),(2159,70729798237272470224715911),(2160,122608029540410),(2162,104576031436796394391986205),(2163,4929219810498224067997858599846038),(2164,1026919682966642856),(2165,8191345281055344517259),(2167,981886983952621703),(2168,8929251052458102587560),(2169,1071978770998018187),(2170,623995834808317805632490496179),(2171,616566986015747817374148468919),(2172,134156727894211),(2173,9335174031210683146397),(2174,133602945179801),(2178,68915893003518413156712602),(2179,9335174003719334912054),(2180,8191340768109465387159),(2182,7158178974346951868550),(2183,9150666048727602815144),(2184,76171182131326297667141807),(2186,564568062428469947000065081500),(2187,101167352119471),(2188,8228198217561643622548),(2190,1585335794821455960),(2191,579423645831947342402778554394),(2192,138555109589116),(2193,16711983329),(2194,70730351792736862400528523),(2195,72542670448849852262834336),(2197,9150593952648576835612),(2198,10552618576337618305136),(2199,14899937475),(2200,614076899472173896322188918918),(2201,869295894897729693),(2202,4462605538603907164426675955073164),(2203,1089977225179488425),(2204,8191327260059026669702),(2205,8412728727938801459403),(2206,8633760831917237985303),(2207,1013429227398725752),(2209,72846193216372715340259496),(2210,3947895998188370501658),(2211,73450656256805862215680204),(2212,1121522214183026840),(2214,8855279415932480438384),(2216,133603750527158),(2217,101716033282095),(2218,136355146809450),(2219,76168082312639050517200922),(2220,9298276005923229507643),(2221,856730678146176996341057290266),(2222,6604227145353107275802),(2223,4827792903874025806038125906051206),(2224,122060287369351),(2225,5111761502069282085085689812615227),(2226,1873617302223020063),(2227,37782916774043986778578969),(2229,292764214429425686),(2230,35737819144217),(2239,1135039062526771324),(2243,9298140883634650308639),(2244,3205006987011381251101328037863471),(2245,37782326473734976247775261),(2249,7707909931336695836263705259753531),(2252,1008908578696323130),(2253,819735405792379001),(2257,309517351981630540618521763869),(2261,1121528812863414441)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577122 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22c47e785590775 0x2ef424183a10a2e 0x22844a88b750aa2 0x25c14c83b7066e) (w 0x168464e8eae8533 0x280c17d4551865a 0xcb44a889291656 0xbee04b83b70532)) (q (w 0x5a47f48a5114b1 0x176485683068ab3 0x41641968551017a 0x1eb422d841d0ab2) (w 0xe341d08ead1656 0xcb44a8838b1472 0xcb43dc8fa88ab3 0xbec2ac8b4a8f5b))) (q (q (w 0x134c04b8299076e 0x10742ec87ac85f7 0xec451985428ab3 0x17647d7827b017a) (w 0x49c67e83070bae 0xcb42a885f914b2 0x2cac1d084db0c9e 0x1c5c105882684f7)) (q (w 0x5ac55788dd06d2 0x2dd413a84df04f6 0xa6417d832d12a2 0x193c2d783b7012e) (w 0x9ee746878684eb 0xda452c82431c3d 0xcb47aa82ef02ea 0x2962177c4fb09da)))) (q (q (q (w 0xcb4177808702ea 0x13b404b83b70532 0x1c5a177c27509f6 0x25fc12182fb9b86) (w 0x8fc88a43b1865a 0xbec73e47b98476 0xc1d880870f72 0xa64196895105de)) (q (w 0x13b43268097076e 0x9d2177c27509f6 0x25441778b750376 0x25c1db8299065a) (w 0x29645b18e1e85f7 0x1ee612391428763 0x1ee473e855f05d9 0x49c84b8bad04c6))) (q (q (w 0x9d432682fb0762 0xcb44a882ef16ea 0xbee04b83b70532 0xe8434788bb08b1) (w 0x17642eb81bb0c9a 0x21c2a88a59212e 0xbbc5ba827505f6 0xedc14c832d12a2)) (q (w 0x24ec38b4087812e 0x21c0b58aaf0006 0x25c14c83b705de 0x3eaa043c27509da) (w 0x21a0ddc5d70ae2 0x8fc3cf42ef89a6 0x7d47d48dc104c6 0x411a17dc32d12a2))))) (q (q (q (q (w 0x29641d8cfcf0ae2 0xcb47d4909706ce 0xecc0e6802a89a7 0x18ec2ee8441089e) (w 0x2eb403281bb00ce 0x1e7c52c83a3024e 0x13ec269826311ce 0x2ef44a88b7509be)) (q (w 0xbbc24182fb065a 0xa6413a864d010e 0xbec0018097076e 0x13b404382ef0906) (w 0xedc04b82750c9a 0x11c45bb402b8532 0x21e50d881080cb 0x236a093c4330259))) (q (q (w 0x17c4535845f1c62 0xcc446c90a4825b 0x1904584812d066a 0xedc25281270cd6) (w 0x25c01580650be2 0x9d67908d0e8377 0x2854216866b066a 0x1a6c4ac8a6b05ba)) (q (w 0xedc03281bb08f2 0x19604b802b0be2 0xcd488a8b090259 0x49c33586410662) (w 0x42ec27d85f1094a 0x85c6e0412789da 0x433c19a81e71ca2 0x11e47c4800314d6)))) (q (q (q (w 0x13b427d90bb024e 0x17c41db80650c9a 0x241a032c0970056 0x2f46af41278882) (w 0x13b40b48929215a 0x13ec85680bc825b 0x19ac2168a1516fe 0x2eb46848369025a)) (q (w 0xb8c3639023193a 0x25643138a6b05b6 0x3eac4a883e517de 0xedc03282e1065a) (w 0x19604b802b0be2 0x38ca096c0fd026d 0x2fbc313855b09b6 0x25445ba85f109be))) (q (q (w 0xedc0158065066e 0x2f2470c402b812e 0x1963ff852d1252 0x1fec3fb8b2b0db1) (w 0x1294032843b09f6 0x19603787f9012e 0x1fdc03284db1c09 0x332a032c09700de)) (q (w 0x57c61f8f4316aa 0x2a9429487091252 0x14ac1d9413795b2 0x148c494815f0742) (w 0xac3278097026e 0x2a4c7db413780ca 0x6ee40788510e7a 0xa6661f803f1e85)))))) (q (q (q (q (q (w 0x2f4c1698e310375 0xcc419a8eed0022 0x221449882990c7e 0x193c1348097094a) (w 0x2cac0d384e30726 0x4de0158065026e 0x3c56c85371681 0xac32781370012)) (q (w 0x3d9c8239114826f 0x2b3c0c941bb847a 0x3f5c88a90a305e2 0x22142a981bb0006) (w 0x193413487b10b82 0x6ee1f284fb09da 0x139c2298f131185 0x13ec32681b91be2))) (q (q (w 0x428c31f813085df 0x2cca098c26912c6 0x2cc08942fb84d2 0x3f5c09886eb05f6) (w 0x13ec442860505de 0x138c1f28b4b2176 0x138c0dd81a709da 0x25c09b84ed2176)) (q (w 0x4c60158065034e 0x7fc521800311b9 0xa6470e8f49072e 0xcdc47b8f4312a2) (w 0x69c09884df09b6 0xac04b806504d2 0x4de03789330263 0x1bc09b84ed1be5)))) (q (q (q (w 0x6ee5698130826f 0xbbe27687d3012d 0x233c0d883b105e1 0x3d0c05d8f4909ce) (w 0x137c19b8ec711ee 0x4dc0dd864d05de 0x4c601580970262 0x125c09bc4ed1c09)) (q (w 0x1bc01581310fee 0x4c424b802a8377 0xe8e242845885f7 0x2b6460882cf0a76) (w 0x1eb42ac87710166 0x69c134866b1696 0x17ec38341a7865a 0x13ec0d390971ae2))) (q (q (w 0x25c09882fb09da 0x69e01581bb04d2 0x69c569896505dd 0x25c09881bb065a) (w 0x22ac3ba41318056 0xad46af808f0172 0x14b449489590c4e 0x1f4c3f887ff0be2)) (q (w 0x4c4015806500de 0x304c6de41a7812e 0x43ec5ba8bef0ac2 0x6ee3ff85f109be) (w 0x1940dd8137034d 0x4c4015806f0fee 0x244c7904065812e 0x62c14c8331066a))))) (q (q (q (q (w 0x3f9420e8d7b110a 0x8546de41378be2 0x316419d833f0f92 0x2fbc3fd83e51ca2) (w 0x1ffc0328b1102be 0xac09885f1026e 0x466a015c06f012e 0x34009801714ee)) (q (w 0x17c441e837d06f6 0xdec3fa82590bba 0xae037802b06fa 0x196306860f1121) (w 0x1943f5860b0fd9 0x336c78c8bca80df 0x38740598186812f 0xad48ae41318566))) (q (q (w 0x4de0dc8d390566 0x41bc7918deb0559 0x6b46f682b0834f 0x3d6a0d3c64d034e) (w 0x3d7433e41bb803e 0x73c4ea42158c9a 0x11c45fb8aca84b3 0xdf487c42ef90f6)) (q (w 0x17c42cc839705f7 0x1d5a1d8c93915ca 0x98462b43b782c6 0x10ee25a918a8867) (w 0x29aa014c0291e8d 0x46243ba44838be6 0x134e3be877f0f0e 0x1fdc40082910ea9)))) (q (q (q (w 0x45c50f42918ff2 0x14ae4d7877c89c7 0x3ed2296c9211951 0x217229bc149114e) (w 0x7c69341db83b6 0x15662da8b068aa3 0x1586445855f9e36 0x43742b045c18b52)) (q (w 0x19423c82e30c0b 0x19423c86048c7f 0xa7c14d89d28c0b 0x26a407182951536) (w 0x37ba14ac8050ed2 0x21b214dc55902da 0x302c27690851c92 0x213c14a81e71d5a))) (q (q (w 0x43c431f881b0ab2 0x19423c82931902 0x100c436429f90f6 0x1e2c347c1670c83) (w 0x181416e829b053e 0xa6e0328559109e 0xa7e2ac868f109d 0xa7c302d0cb1d11)) (q (w 0x206c149829b0fa2 0x10f4303429b8c7e 0x11e406c8947051e 0x181c21e80d681b3) (w 0x19423c82dd0c5e 0x35c5708e4881af 0x11e42ac884f01b2 0x35e317829b00ca))))))) (q (q (q (q (q (q (w 0x213c0328b1f1c91 0x11c61d40d98ab2 0x12fc255876910be 0x11c096429f894a) (w 0xc8c18a8769100a 0x43c414f80d9061a 0x21ec16e82e5018e 0x18fc40d80650526)) (q (w 0x2ac05086bf0536 0x437472440d781ae 0x213c032847901ae 0x2f3c43640d78ab2) (w 0xa6c032847901ae 0x2e1c569851881af 0x392206cc5c100ca 0x7ac7a083d111e6))) (q (q (w 0x43c406c84f30006 0x18b431382dd0c76 0xe2c5c385550a32 0x17042ac884f10f6) (w 0x2f3c43682931902 0x11e414d80d71126 0x79c6e740d980ca 0x3e2474490f1052a)) (q (w 0x206c43d84fb0006 0x2f3c1498c810c7e 0x11e414d80d71126 0x3645ba8ead00ca) (w 0x20e443d80d71126 0xf945848e48825b 0x213c5b9842d072e 0xa6c5e7886d0ab2)))) (q (q (q (w 0x21ec06c806508f2 0x4b43e886051072 0x36631f881b0526 0xe5c2cf90850c91) (w 0x2b842ff85fd21e2 0xa4c032883910f6 0xd1419a8294825b 0x1924321828d21e2)) (q (w 0x392214ac29310f6 0x320406c812d825a 0x35c4498bcf10da 0x213c03284790536) (w 0x165414a429f8ab2 0x170414f8b870a32 0x43c406c863f1036 0x35c4498c811f12))) (q (q (w 0x21ec03284790526 0x116c1d0812c852b 0xa543c584fb014e 0x32045e7886d01b2) (w 0x156442780d71126 0x35e14d806508f2 0x1d2204bc4c7012d 0x1b0206bc0d722da)) (q (w 0xa2417340d988c6 0xa4c06b8e88825b 0xa562ac8df881af 0x19414a82ef10d9) (w 0x222a032c06505c2 0x35c40d8065080a 0x222a032c559109e 0x19427d855f1656))))) (q (q (q (q (w 0x35e59488de80cb 0x18aa14ac471179d 0x3c7214dc2cb1716 0xa7e4c384ed1656) (w 0x73c56b89730a31 0x34e41598a431e46 0x2442172c1b90b6e 0x2cc20a42ef89da)) (q (w 0x17062128a20882b 0x52c00e806d0135 0x1b5a04dc14d044e 0x21e405f846715b6) (w 0x184c14f886d106e 0x82412785bc8c0b 0xad415e82bf031e 0x101c1ad83590d76))) (q (q (w 0x20dc43c86ad0e16 0x1fac62c881b0f6e 0x82614f886d00ca 0x244049802f0131) (w 0x22cc0a6814b044a 0x18143a48209112e 0x117c3db883710f2 0x26614f886d0f16)) (q (w 0x213c05680031f4d 0x224423284010e92 0x1fac110845f0132 0x26614f886d00ca) (w 0xfbc04d83db0cc9 0x1b241cc83a5109e 0x1ab422d88971166 0x1d241ad80ad0006)))) (q (q (q (w 0x21e444884650c36 0x206c110845f106e 0x1e2c03287eb18b2 0xe0a04dc29f10da) (w 0x156c36b842f20fa 0x2414233862b08ae 0x2fc16b80ad0006 0x3142104c61308be)) (q (w 0x93e316862b0ab6 0xe0e25483db0911 0xe5c1ce83fd109d 0x24741c1885f0822) (w 0x93c15a835b0d5a 0x206c41c887b07b2 0x21b403287eb18b2 0x115c206845b053e))) (q (q (w 0x17fc10189d4849f 0x2c54315865b1126 0xd6415a82bd057e 0xe0e3db887906b6) (w 0x184c12786bb0c21 0x264445809b08be 0x93e43c883700ca 0x93c04780c31155)) (q (w 0x21b43c58c591036 0x222c04d82090e92 0x1fac14f82210132 0x20e443c883700ca) (w 0x75c79f40c390f6 0x8943b4880501c2 0x22cc68888df0296 0x1943f5887b112e)))))) (q (q (q (q (q (w 0x1ab41c18ab0849f 0x13cc427885f049e 0x8243a480c309f2 0x264445809b2356) (w 0x21ec1108c591036 0x1fac41b88791072 0x117c14f886d00ca 0xa7c32040998f16)) (q (w 0x125c27c809b909e 0x30e03287eb1036 0x30c104c2d12089 0x1f242af888b0486) (w 0x1fac41c881b18b2 0x30e14f886d00ca 0x1afa127c0551bf1 0x41143f543838166))) (q (q (w 0x942233c83900ca 0x347c139828316fa 0x2694155820b03e6 0x1943f583530372) (w 0x15400780c308ce 0xe0e05d838288cf 0x151c28c857707e5 0x34a476983a90376)) (q (w 0x16e423381b90556 0x26c03287eb1072 0xea603287eb1a72 0xb2c4ea8dff0ac1) (w 0x1943f583a905aa 0x119e455878a87e7 0xacc04785b7217a 0xb5416589d5056a)))) (q (q (q (w 0x30c03287eb0752 0x15de11e89e28953 0x37e444585b919d5 0xa7c43686058816) (w 0xb5416589d503d2 0x93c03287eb0752 0x37e2127c29f10da 0x181e14f886d00b6)) (q (w 0x8f45f6846b0829 0x16e427c840b1116 0xb2c4ea883900c2 0x1943f583a905aa) (w 0x105635f829f10da 0x181c20a805d1bf1 0x1056127829f10da 0xb54165860513a9))) (q (q (w 0x1fac14f886d0752 0x12a220ac41500ca 0x1a7c17a82530372 0x201418a88ed0d5a) (w 0x93c20a81d703ce 0x275415a83f31126 0x1fac1d482d50596 0x416a127c0c300ca)) (q (w 0x2d743a443a9839e 0x23c1f9c0ad0f16 0x22440618d391eee 0x105603287eb049e) (w 0x1fac04780b908cd 0x2752233c0c300ca 0xacc0e7827d0aee 0x8cc20a82b508ce))))) (q (q (q (q (w 0x6e42db829f10da 0x96220ac0650fd6 0x2dd444942598416 0x26a418a8467827e) (w 0xbd403a807d1756 0x8344028be30a32 0x21ec0f381eb041e 0x75c2db80c31072)) (q (w 0x6e41598253082a 0x222a17ac0650fd6 0xe9442784010b8a 0x74c28c89a30ae2) (w 0x1a7c17a89d515ae 0x16dc14f886d0d5a 0xac4159827d04b2 0x105403287eb0372))) (q (q (w 0x224c6e48e4884b3 0x20141d288ed109e 0xb4c0e982e51346 0xd4c14f886d10f6) (w 0x6e415882b504b2 0x30c03287eb049e 0x1f45d5846685a7 0x26a428c88ed00ea)) (q (w 0x7ac107880517c6 0xc3416989d503ce 0x20e443d825906ae 0xad420a85b70186) (w 0x6e415882b304fa 0xfca12cc0650fd6 0x224412c808f0172 0x30c03287eb049e)))) (q (q (q (w 0xb2c5c58b7c849f 0x1fac05c878a84b3 0x118c04c42d380ca 0x93c3e8829f10da) (w 0x129c496885e8133 0x224c4d088cb0846 0x12ec27c85ab0d82 0x1d2404c85011bf2)) (q (w 0x21ec1c180bb015a 0x1943f588371072 0x196c0a1829f10da 0x26bc0e18279031e) (w 0x41fc10287b71156 0x1b9443c80c31132 0x93c3e8814d112e 0x222c20482d3011e))) (q (q (w 0x26614f886d0abe 0xbc00e81c313ad 0x52c113822500da 0x9e433c8697029a) (w 0x81620d8a9e831f 0x196214fc5a91519 0x894036801d005e 0x22cc0a6814b044e)) (q (w 0x63c1ad42d3912e 0x14044b386ed0d6a 0x166428c8bf085cb 0x20144f288930b1a) (w 0xa7c21a82171ed2 0x21ec5848b7d21ba 0x26403287eb1072 0x196061835b056a)))))))) (q (q (q (q (q (q (q (w 0x11b41de8d3f1341 0xe94161845b0e92 0x19444884f91182 0x264127883910f6) (w 0x30c1ad809b0b56 0x14642d8839680cb 0x75c2158d4b1a92 0x89c112845b034a)) (q (w 0x21ec27c8a9f074a 0x26412787d11072 0x26c03286ad1166 0x2c2410b829e80cb) (w 0x193c2d5809a8133 0x3e9a032c06509f6 0x1942b0409b89f2 0x16f40e38b9e80cb))) (q (q (w 0xd6c0c78358838f 0x1a5c853418f8d6a 0x41c66942f58d6a 0xa0406780888707) (w 0xd409f813d086e 0x3f40078309060e 0x5960b2815687e7 0x3d0220ac4ad12cd)) (q (w 0x58c6c644239ea6 0x129e0308a1288cf 0x12a674d80550311 0x12ee13380770615) (w 0x157e086807b1c49 0xeda2b0c0bb0f35 0xede2558813096a 0x151a2b8c5b70a8d)))) (q (q (q (w 0x48c40945778372 0x1716607862c8b63 0x17fc31582850c8d 0x181e53c848e8c0b) (w 0xf521a4c3490f3d 0x45121eac9c91af2 0x16a4574461181ce 0x331c15d461b8a9e)) (q (w 0xed40708a688577 0x18fe49a849b1a2a 0x16a456a8c1f0a31 0xfba320c55d1326) (w 0xee432dc14d132a 0x181c46f4665812a 0x3084820460781da 0x1aee0838dd68d1f))) (q (q (w 0x14de81a85370ff1 0x1afe2d6823d1b85 0x1b0616a81ad1cd9 0x1b1e3268d3b046d) (w 0x35da36bc64d20f1 0x9fc2f046d9866a 0xb34798427f851a 0x1bac11583648dd7)) (q (w 0x313c030422b9e52 0x41a4383c9b1035a 0xc9c1154717847e 0x336c28647498342) (w 0x386c14847699216 0x210c308884a8f17 0x18463ae87f7101e 0x3f2a195c32b0611))))) (q (q (q (q (w 0x73c0e486290bae 0x1ec61428eee8f5b 0x1ede19184b5126d 0x37023dcc45f1981) (w 0x1f460f383290476 0x265a3e9c2db2155 0x4b4316446188c2 0x421435f412d8c4e)) (q (w 0x1fd60b880028fd7 0x86c82882172221 0x6742ff85a0900b 0x17fe0b687688b43) (w 0x1da65be8ca121b9 0x10ac2e189b908f5 0x2b1c4c985e1039e 0x2e0223dc5f10aba))) (q (q (w 0x73c874415f82be 0x3182413c36906ce 0xfde1fb83f9075a 0x127a074c51701d1) (w 0xe7a24dc49b1d02 0xcd455a439f88fa 0x16cc2bd48378662 0x3e407e86e2909f)) (q (w 0x37b41098ab490bf 0x16dc43cc2850466 0x34e40f981b91117 0x8e401c8cb69123) (w 0x224400388350b6e 0x2f92448c1b903e6 0x125c3268e6d0fa2 0x6e412e82671b4e)))) (q (q (q (w 0x6e4571883510ee 0x6e42738f4e9127 0x16dc6b289a49143 0x79c2738519114f) (w 0x34e445082d5156a 0x224413386e304ba 0x2c9c1ad48bb8372 0x339c3c480e1119f)) (q (w 0x23342d9805710f2 0xb5455a81e71176 0x206469c82b51142 0x99c12e86e31126) (w 0x6e415988910372 0x8c401c830a90f3 0x4c46f6423183e6 0xa9411888350b6e))) (q (q (w 0x8c655a8879054e 0x37aa448c251189d 0x4c46f5489383e6 0xa9c41a82311126) (w 0xc12118c879054a 0xa9411881e71116 0xaac118c879054e 0x222e4ae8ab4854f)) (q (w 0x3d3a153c1b9054d 0x1b8a153c2a704d2 0x21e4449c0b30176 0x307422585209143) (w 0x21e615388791177 0x21e479182132089 0x8c41558877106a 0x19f633e8eac8463)))))) (q (q (q (q (q (w 0x8c60dc88a10462 0x1d5243ccdab0f1d 0x22863a7875f15de 0x236642e80ed1005) (w 0xe0e1c181f9176d 0xb4462f801506d5 0x236e7ee80fe802b 0x3afa46ec2411a0d)) (q (w 0x1d22476c64d1e0a 0xca47104749858e 0x1934794823b03ce 0x8d40e488cc91e7) (w 0x38f2466c1f50b66 0xa947b949138896 0x24b6134892184ba 0x1543b48ee10461))) (q (q (w 0x24c6152825d04d2 0x3764499c23d0f3d 0x18aa49cc25d1fc2 0x1e7c10a847121ea) (w 0xaa415289b504ba 0x1a2496c931125a 0xaa44d685b50b6e 0x1a605c82670312)) (q (w 0x624154864d1359 0x44fc382493184ce 0x24c4897861b07f6 0xe1c1bc83890c26) (w 0x1a603482670312 0x2d8480285e902e9 0xcd417090911cfa 0x1c162aa862c8bd3)))) (q (q (q (w 0x76e44781db0ecd 0x24661ac891920e5 0x1b62034c0bb00d1 0x16a46b746d989ae) (w 0xaa413485191263 0xf1c47e90dc92a3 0x25440fc858d1e82 0xa944da80690026)) (q (w 0xa94134825d0ed2 0x42647be8f56878f 0x13de27b89f08b1b 0x1da6435890f0b79) (w 0x10bc21048fd8802 0x1a4154867c885f 0x24b44d2467d8f92 0x375a496c06903e6))) (q (q (w 0x26d433e82ff1176 0x1f244968069054a 0x4fc00180888cfb 0x2fbc26f83f29177) (w 0x4c07e8dd7183a 0x187c71e43f3936a 0xe44266866b125b 0x19ac49686468cd7)) (q (w 0x19ae0098bef0896 0x9742cf8c1d0f3d 0x4c38e82a5136a 0x19ac316862b0bfa) (w 0xaa403489b507e6 0x17f632482a504d2 0x2172211c1f90845 0x1c763c488832082))))) (q (q (q (q (w 0x1e04434904110a9 0x932496c71d0802 0x87c496884518b2 0x43c0198c1d0f3e) (w 0x108c252830901c2 0x26d4335862b0c76 0x8841f985fd0552 0x97415283c70cfa)) (q (w 0x108e13480690172 0xc042fecc1d1bad 0x9a41f9866b0846 0xa944da80690552) (w 0x108e2228afc87e7 0x26d40e890e91e7d 0x97415282691ee2 0x87a31dc06901fa))) (q (q (w 0x155c3cf421f83da 0x139431d821f0cd7 0xf9c1f284490846 0x42643158bef07be) (w 0x3dc44da80690026 0x9a41f9825d054a 0x33c21b808887cb 0x163409f813d0c56)) (q (w 0x24821f3c25d04ce 0x151a2c6c26907e6 0x2486326863b88a6 0x1df440786d11131) (w 0x433420087c692a3 0x52467a866e92e7 0x24b43be884d10a6 0xc24070810f137a)))) (q (q (q (w 0x3dc40f68549011e 0x3f402383e68cdf 0xf942c6879f0cde 0xf1c034825d04d2) (w 0xfcc15289b50172 0x18cc2de888e87cb 0x19c433a89431376 0xf9c0a28d9887cf)) (q (w 0x2b4c224862b0bce 0x160c4de8549011e 0x384020810f1e82 0xf940fc8bbd0612) (w 0x97413483f31ee2 0xf1c05c82a500d2 0x20648648358828b 0x18ac84c8aca87cb))) (q (q (w 0xfce152814508e2 0x1c122c6cacb0289 0xfcc2c6892908fa 0x26d40348013028a) (w 0x108c2724145854a 0x11242ab8dd720d6 0x18a45f7847107be 0x26d40098c170c56)) (q (w 0x18ac6eb8f2a87bf 0x43ac24f8bef183a 0xfce4da801309e6 0x108e63a842f0c55) (w 0x18b4211853108a9 0xbf41ef83f30c9e 0x974034814505fe 0x11f6152826904ce))))))) (q (q (q (q (q (q (w 0x25442d8889917f5 0x17f460e879f0652 0xc344da808f08fa 0x2e433e814505fe) (w 0x9741528069078e 0x1d9c538885c88fb 0x21c407458d90d6 0x23c5698d991132)) (q (w 0x26f423e8449061a 0xbfc17e83df07e6 0x1a41e380b9028a 0x21e12e82a504d2) (w 0x3dc40438a5d0cd5 0x51417f82fd136a 0x21e134825d054a 0x100444b89db1025))) (q (q (w 0x29c442145fd829a 0x16342fe875d108a 0x1d3c20a877e8b1b 0xcb42c687810eee) (w 0x23c23e845f010e 0xbf41ef83f3061a 0xf1c05c814505fe 0x9a412e82a500d2)) (q (w 0xcdc7b98f3e810f 0xbfc4da825d010e 0x9a4152814505fa 0xbfc1ef8aca810f) (w 0xa94034814505fa 0x18aa034c08704d2 0x3a643c0408788e2 0x203c48c8842828b)))) (q (q (q (w 0x34ba152c853108a 0x156403443c78802 0x7e44fd8d6280d3 0x2643cf43df8c9a) (w 0xb542ae8f7087e7 0xfcc3268f9e882b 0xfce134825d082a 0x224220ac1b90429)) (q (w 0x14944da8f6d0546 0x7cc20a81a70336 0x1934034825d04d2 0x1e7c2928540834f) (w 0x97415882d51ef6 0x26d47b4441580d2 0x105603484150546 0x1b4223ec4ed0b61))) (q (q (w 0xbd44c2871111fa 0x2134866871c8b1b 0x13b427989bd0b1a 0x152423e84ed1b32) (w 0x9a47b880690f92 0x13b40ba458d84ba 0xf7c2c680150fea 0x6941518f710a5e)) (q (w 0x409c27c825d04d2 0x19341f981a7082a 0x26ec50187688b1b 0x13b423e835b0d62) (w 0x193428c85410a92 0xd6c23e45fd856a 0x43c83a90b48cd7 0x173c248466f83da))))) (q (q (q (q (w 0x214c3688f8f054a 0x25cc0a5449189da 0x11f424884ed1b32 0x225c48e866f00ca) (w 0x1f242fe866b0d5a 0x163415882b505a2 0xfcc0d38415204e 0x1934034826909f2)) (q (w 0x1e7c16a8f68834f 0x69a1f9c06904ba 0x53c84841a789f6 0x6f462c87aa882b) (w 0xd340d382b10f9e 0x23cc13382d100d2 0x163662c8fba8923 0x23cc13484910f92))) (q (q (w 0x302428c8eda8923 0x65c32682a305a2 0x3d322e7c2691886 0x173c62282170bd2) (w 0xca40cb825d04d2 0x35c22e7c8f30006 0x310c6049087029e 0xb4420a8c5e8bd3)) (q (w 0xca424885cf0bd2 0x9a42c6441584d2 0x8ac6df82a68923 0x1f32115c4910f9e) (w 0x28641218fb118b2 0x105412e83650456 0xa9e24887c88457 0xa9c1218fe11d69)))) (q (q (q (w 0x315a153c2fd0c9a 0x3f42248c9d50c16 0x9a43268491047e 0x16343e7449184ba) (w 0x8ac17e82a70922 0x213a115c41504d2 0x369411542a783ea 0x8ae20a825d04d2)) (q (w 0x184c1688d5107e5 0x27e2115c4150456 0x2f1220ac749035a 0x7e478381950c36) (w 0x27e44d983271e12 0x184c6a884150c9a 0xab458781b305a2 0xb4411583f512ba))) (q (q (w 0x1eac62c86828923 0xcb42c6c9631e0e 0xab458784150922 0xb441fa8d5112ba) (w 0xab2248c22b0c26 0x16361158b0f0b1a 0x163419381b313f1 0x8ac155895d082a)) (q (w 0x148c5528abc882b 0x21fc0cd81a10a52 0x1244115841512ba 0x19341218ece882b) (w 0x31647668df50b1b 0x173e20a819f10ce 0x23b44f4835f0609 0x17a616682c711e6)))))) (q (q (q (q (q (w 0xb1c7d88c591d99 0x403c38145fd859a 0x21b475885130ad6 0x75c070890f0c16) (w 0x53c62c88690f02 0xb341639105104e 0x17f4194830503de 0x105411585cf0bd2)) (q (w 0x425c0ba456b8922 0x53c16782110c92 0xb341639105104e 0x17a42fe8329060a) (w 0x53e20a822b0b9e 0x19340a785c70ad5 0xca4182820b0422 0x8ac2e785e90bfa))) (q (q (w 0x3164437414f882a 0x17a43e48491029e 0x53e11584150b9e 0x191482382831ecd) (w 0x2c0c583802a8457 0x8ac30184158c9a 0x39b2115c6450c92 0x124611f81ad059a)) (q (w 0x8cc73688bd0401 0x8fc0d682cd189e 0xd7c4fc456b8c9a 0x36da1afc64d1b66) (w 0xcfc19d835f0b1a 0xd7c85d84f51092 0xcfc1a0833b0ad6 0x39b2115c14f0456)))) (q (q (q (w 0x6b4166905b05f6 0x18f419d835f047e 0x401a1afc527067e 0x15ae3268db30486) (w 0x280a2c6c2c71edd 0x163485b8a4b00aa 0x25fc14186811f32 0xaac0a7822b06be)) (q (w 0x6e432689ad058e 0xd7c29386eb0ad6 0x1e221afc22b029e 0x3fac1af456b829a) (w 0x100c57d422b8456 0x416c7ed8e6c86bf 0xb3611f81ad059a 0x4124061435f86be))) (q (q (w 0xb1c18d83530c16 0x53c3e4822b06be 0x6740dc86c68187 0x53c870435f833e) (w 0x86c7688a028b1b 0x173e27e823b06d2 0xd7e2e7815506bd 0x171a2e7c4f91b3d)) (q (w 0x17a611d864d1fd6 0x2a843a281d71db1 0xb3c1198513114a 0x41140dc910f0e1a) (w 0x2bbc28083b508ca 0x225c4c48a170dca 0xb3432688df0ce2 0x182c1278fdb0476))))) (q (q (q (q (w 0x8ac18d814f0bd2 0x93e1af85e90b9e 0x225c37284f919f1 0x12ac4de8c6b02d6) (w 0xd7c115814f049e 0x83423b424f890e 0x16341278369059f 0x1f2432680c30476)) (q (w 0x93e1108a010187 0x2f7218dc6371945 0x93c11d864d059e 0x20ac11d8208849f) (w 0x19341674209849e 0x3bdc7ef42cf8476 0xd7e46f8671142e 0x21a41af84f310a9))) (q (q (w 0x5540eb81eb0f02 0x443c36382330a26 0x193416783690372 0x8ec0cf8197033a) (w 0x8240a7824f0ff6 0x55411d90d082ab 0xed421d41559fd6 0x19342bd857903ae)) (q (w 0x27347998fb08413 0x34c40aa864d0486 0x2b405d81750f56 0x443a127c1530166) (w 0xa6c52582610a32 0xb3e16381b91ece 0xd9a127c4f9049d 0x219c1afc36b0d32)))) (q (q (q (w 0x20ac2488fb1058e 0x93c69c436982aa 0x12447d882c706d2 0x34e2127c1551056) (w 0x32c0ba4369858e 0x2b41b440cb9622 0x3fbc018813e8877 0x8ac2b182cf0072)) (q (w 0x2ec4d1829b032a 0x5d427984530892 0x3e6412182810876 0x26b48228f670d32) (w 0x19341b481530372 0xb1c0d08199049e 0xc60d082c706be 0x184c1688d5113f1))) (q (q (w 0x354438b89f882a7 0x13ec326861305a2 0xb34249417589f2 0x13cc0ba822b0186) (w 0x93c0aa8221029e 0x35143fd40318062 0x31643c040c390d2 0x21ac27c8d2e82ab)) (q (w 0x5d601887c918b2 0x8ae89b85171551 0x21a41158e831f61 0x1fec27988551f8e) (w 0xc43e484fb02aa 0x1f2462c8175029e 0x31643e441758062 0x1163e480450457))))))))) (q (q (q (q (q (q (q (q (w 0x1d82115c0310455 0x21a443888452346 0x93e4de87fb10aa 0xc40a784fb0089) (w 0xb3662c87ca808b 0x1f2c7dd82c716f9 0xb3e01881750456 0x1f2c1678261194d)) (q (w 0x1140ba80310456 0x76c426404589e6 0x203c50d877683b7 0xb3e20686068457) (w 0x3c521afcfc70f91 0x3d6477f436985aa 0x1dca21dc5b7127e 0x13b412b44918296))) (q (q (w 0x16a474344938fb6 0x72c4e789e88af3 0x173e16590088b1b 0x52172c4ab05c9) (w 0x2e8200acc5f065a 0xdaa2f4cdb3035a 0x2b4c42545fda24e 0x1df46c7879903c2)) (q (w 0x21143fb816f02d2 0x3ab43e48a8718b2 0x2b1c3ce834e8c07 0x17f454c821303a2) (w 0x26d43018c5f16c2 0x2a1c422882305a2 0x125c75687c918b2 0x363c3a88b5e8c07)))) (q (q (q (w 0x5a4186875d0efa 0xb441b5836502de 0x3294301463d8fee 0x211424b82530c7a) (w 0x3ab43e48a8718b2 0x14ae0b4852a8c07 0xfd404781a50bfa 0x125c1688603055a)) (q (w 0x1f2462c8a87108a 0x14ac42245fd9d5a 0x94c04781d48a57 0x75616883f50562) (w 0x180e5b081b920a5 0x3c9a31eca3b0bf9 0x19161568025210a 0x1234450831910c5))) (q (q (w 0x19c4491898905ee 0x23d2335cf9b1f3a 0x1df45af86750d26 0x2be40b781690eba) (w 0x18f43fb87c90bfa 0x26747de8f908cdf 0x18f42fe866f0bf6 0x23941228f908cdf)) (q (w 0xb442fd8c5f06d6 0x271487b884a8bf7 0x363c5af86711246 0x5bc0b4875d0efa) (w 0x19bc42984970bf6 0x212441187c90bfa 0x21122fdc63d0fee 0x1f2431e85fb18b2))))) (q (q (q (q (w 0x24f22fdc5fd1c5e 0x3f7a163c2c70672 0x13b401887c918b2 0x2a1c42245fb8bf6) (w 0x1f242fd814f18b2 0x6dc7978f268bfb 0x3ca41f982ab035a 0xb444da85fd035b)) (q (w 0x6de2fd814f092e 0x6b616889b50359 0x6dc27685fb092e 0x18f627684968bfb) (w 0x256c0db466f836e 0x1a0603482b08cfb 0x3bc2341c2d107ea 0x32b451a46998a66))) (q (q (w 0x1b6410b90910c92 0x1a641968a0d1cfa 0xb444da84ed00d2 0x19bc341867d036e) (w 0x16d429546b18bf6 0x19f435882ad011e 0xb442fe87c909fe 0x1a0c0d281b7002a)) (q (w 0x2522295c5fb0cde 0x14ac134895d08e2 0x6dc33782d10d06 0x22643be41b78bf6) (w 0x17ee1d290f28a57 0xe9420e80b308b9 0x19be0108d608bfb 0x19f625d820d1e0d)))) (q (q (q (w 0x8342c68f2112bd 0xa140e5826914b6 0x62c1bd8a768d07 0x3d0c78386b1830e) (w 0x19f42ba8a768dd7 0x1ee00784bb00f6 0xab41598683187d 0x14e47f844bb84d2)) (q (w 0x9a403d82b30976 0xacc29c864e80f7 0x9a45d4457584d2 0x1d74780877c8cfb) (w 0xcd4421880f10a6 0x3f4083810f0b6a 0x19f40c28f270532 0x12ec327807b036e))) (q (q (w 0x10341bd82b30396 0xa2429485e714ee 0x9a415685750bbe 0x203a2bac0b901fb) (w 0x23c0db85b50a56 0x15d432780fd061a 0xa6405d86ea8a57 0x1aa207ec0fd0a56)) (q (w 0xb12295c64d098a 0x244c7b445758482 0x65c60e85570366 0x1a04155467d85aa) (w 0x1a0e02c815c8d03 0x1aa61c684111a29 0x1c161cb8bef16a9 0x6c60d882d50d01)))))) (q (q (q (q (q (w 0x408a250c4f30941 0x106473a47178a4e 0x11a489f471d9a66 0x1d26279896a88d3) (w 0x31a23a8c4f3166d 0x17c42ee476989f6 0x1f362d78de88f3b 0x2fd23fac1ef1b29)) (q (w 0x13ec5df48278b52 0x213e2668c7e9093 0x3a92084c4c30211 0x13ec756486d89f6) (w 0x22f627e8ab8914b 0x1a0a375c2990dd5 0x16dc678468389fa 0x23b68978d1891cb))) (q (q (w 0x157a479c99f2249 0x2014153455f801e 0x1fae30d87ea854f 0x291a354c3950d51) (w 0x13e489c48058d36 0x244e27d8e1691fb 0x38ea48cc0071341 0x154c3d6492d820e)) (q (w 0xe0e00783828f5b 0x2a7a249c7e50925 0xda433e493da1ce 0x19f664a885486d3) (w 0xac42a1844b1835 0x25262ab81b305aa 0x1aa2153c7f5054d 0x13cc8a346a989e6)))) (q (q (q (w 0x24f61d2893c8feb 0x11ea383c23f0e0d 0xcc4790447b8336 0x5dc06f4951866a) (w 0x25464a8864692b7 0x26424afc1d70f31 0x64a4b5cd4f1aca 0x25ce591803b22c2)) (q (w 0x13140af8e391e05 0x1f24166864682bf 0x125c0ba80310676 0xcee2798496859b) (w 0x3eec1308b2f22c9 0x39c18c84fb02aa 0x1d8443887fb10aa 0x1f3c1638c59137a))) (q (q (w 0x1140a781750062 0x53e19d82cd092e 0x5d20aac403036d 0xb3624b80311d7a) (w 0xb1c16684f309c9 0x53c24b81750062 0xc402284968063 0x2d7c07189248063)) (q (w 0x218458d8886829f 0x28a20bac8950ed6 0x22543b588611e5a 0x21ec0158642858f) (w 0x6da166c5290a4e 0x18f4018433b880a 0xeec76580108063 0x2b1c89b43bb8c9a))))) (q (q (q (q (w 0x125e01882d10aae 0x125c0a9c1530061 0x365c299864e892f 0x11c431681a912b2) (w 0x139601882d109da 0x55619d815510d5 0x12ec27586990c9d 0x1a0404780e1219a)) (q (w 0xb44685814d0296 0xcee0b487890062 0xdac109860302a5 0x180e0188c5f05a2) (w 0x74431485d71291 0xdac0e481a307ea 0x68e018860305a2 0x1f2417c871f13e5))) (q (q (w 0x75433881b91246 0x223c3c48d910632 0xc43b388031a16 0x10140d1816f02d2) (w 0x101419d41d5836e 0x5bc1138695128a 0x1a040dc87c9034a 0x68c01882d103aa)) (q (w 0x14cc31641a3836e 0x192428285070c9e 0xcb40e481b9200a 0xc41688681002a) (w 0x13940d140158346 0xcfc24b4015802a 0x545ee8eb71cfa 0x5601882d10346)))) (q (q (q (w 0x5520d1c3ed1c61 0x2e47ec4015802a 0xab40478681034a 0x354400a834d07e6) (w 0x55601882d10c26 0x5520d6c1ad0061 0x5560d687c918b2 0x19120d6caf90029)) (q (w 0x35442a787b1058a 0xb445ee80150c26 0x94c06141d58062 0xc45ee830d03aa) (w 0x6b40aa81a518b2 0x2be2061c015008a 0x3baa022c015008a 0x16a468685cf0896))) (q (q (w 0xc416882ad0a9e 0x54122824702a6 0xb4402283cf035b 0x54122824702a6) (w 0x10ca022c0310186 0xb443098245048e 0xfd414f80150062 0x30e0228031002a)) (q (w 0xb4406182591b2d 0x114018801502aa 0x30e2c08152808b 0xb440228d1d0f91) (w 0xab20eac0150062 0x4054065c28d0196 0xdac4bf82e1069e 0x55402287c90486))))))) (q (q (q (q (q (q (w 0x75400a803105a2 0xce43838152851b 0x6dc1f68ed3051a 0x1143e4897f0b5a) (w 0x75401882d1002a 0x405419c80ca836f 0x6dc11a89b113d2 0x16b43098d5103aa)) (q (w 0x1f24121836b12fe 0xc41688015008a 0x405405c82ac8197 0x354411a8a1313d2) (w 0x27b44bf85ad0c26 0x90c1b580cb02c2 0xb840aa80450f92 0x6de00a803105a2))) (q (q (w 0x54415690150185 0x32c0b089ed036e 0x16b4121897f06d6 0xb440aa80450f92) (w 0x116018801505c2 0x153c0d6861b17f1 0xc416886131aa2 0x54c1e78015008a)) (q (w 0xc41688245048e 0xc400a829f002a 0x216c81d8810802b 0x1162f980728063) (w 0x1a1c1f783710009 0x5f400e81ab11ea 0x5340a5806d138e 0x1644b88b30d92)))) (q (q (q (w 0x1ce127840103b5 0x167c324830d06b1 0x3e7444b86ad00e6 0x30e6cc86110f16) (w 0x27ba065c2910ee9 0xbe48ad8c9f0c2e 0x25144918989117e 0x134c7cd8f9d0ce2)) (q (w 0x26f412780cb134e 0x1f2423e84f309da 0x54627c84fb002a 0x256444382c30e89) (w 0xd5c22481e1056a 0x5423e88bf05f2 0x19242c1908882a7 0x54e0a9830d0626))) (q (q (w 0x25144918a170d5a 0x3e6c7ce8671112e 0x105427984f90f16 0x55600a847d09da) (w 0x7841dc84ad12dd 0x1e1c3a787751f66 0x6b63be877f0f02 0x11f40d6815502a1)) (q (w 0x13ec27680150f92 0x1ca0a8c4f909e6 0x1ab40a8861102a6 0x225c4a28923142e) (w 0x1e2c7cd8f9d0ce2 0x13e43e4847d035a 0x5427d841509e6 0x2c2c50d407389da))))) (q (q (q (q (w 0x2044409880f02a3 0x5568c380ca82a7 0xc6412a87130c6d 0xff423284630242) (w 0x210c39f875f0fbe 0x41043ae41ad904a 0x6b41ee83190eca 0x250c372915b0a02)) (q (w 0x19c444b867d1312 0x17340a98f9d002a 0x32e0658f9b137a 0x55678589bd02aa) (w 0x6b627d84ed0971 0x2904538913d0fcd 0x1cfc45687de836f 0x24743768679036e))) (q (q (w 0x41b20eac5010dca 0x250c4088323163e 0x47a123c4f30dce 0x205c191870f0182) (w 0x29040728a710e8a 0x13cc0ea8015048e 0x1b9448e86ed0cda 0x3842060c1ad0a02)) (q (w 0xad43158bef17c2 0x2044816830d06ae 0x5445a885910c6 0xbec0d6841509e6) (w 0x204208fc6ed0d6a 0xc3429b8fd5144a 0x1cfc3ef902d012a 0x30408f81b710c6)))) (q (q (q (w 0x19e435a841509e6 0x1404372891d0dda 0x22b43a940c1835a 0x228456e840d1fca) (w 0x1d94397875f0772 0x1bb433c84f30182 0x6b428086e5123a 0x1af442140c189f6)) (q (w 0x19e427984f90182 0x30627d85010dda 0x1e7a08fc9ff1199 0x2b3410b8f6119da) (w 0x7dc4ff89831b5e 0x22c42b88189035e 0x113420985df0a96 0x105453e8517083a))) (q (q (w 0x13e432684f31d96 0x47c71a41b785f6 0xeec2a988e4823f 0x1c5475841d59ce2) (w 0x7ac1538e0301d2 0x145c0ea83bb221e 0x91e36d848a83ab 0x8f441185811b85)) (q (w 0x9561ee843e849f 0x1f34146c1c90589 0x19c2c883bb0aa6 0x19341c884f909e6) (w 0x1b448cc90c88523 0x542d889850cd6 0x9bc0d287c9137a 0xf7c76d81d5027e)))))) (q (q (q (q (q (w 0x65c10d800f13f6 0x16941f483b507a2 0x13ec218829116a6 0x319c52a8253082a) (w 0x177421e84ed171e 0x13e427980670826 0x3e2a0eac64d0722 0x4946278edb047a)) (q (w 0x2b6405681b90312 0x2e3c1c483950c9a 0xc2a58c6714aa 0x379406d412589da) (w 0x34ac007807922be 0x1934001854b024a 0x295467284fb09f2 0x177421e84ed18ce))) (q (q (w 0x4482148c1d50826 0xb02153c6530956 0x1344bc91211d66 0x3c7f882a702f2) (w 0xe4420a8d2b0576 0x10f42f384ed18ce 0x2e3c27984130bba 0x552026c4fb0522)) (q (w 0xb4631b830d0276 0xce63c78e8522b5 0x5e421e841505a1 0x754372891d0672) (w 0x13b467c86e71286 0x13e42798c67171e 0x17742f384fb0522 0xcc0a042d18826)))) (q (q (q (w 0xb4408ac11b022a 0x250c19c8637061a 0x33e437286e7123a 0x319c20a84f902f2) (w 0x177421e85e709da 0x2e3c27981d50826 0x13456c84fb0522 0x86610c813a85a3)) (q (w 0x22244318fc71011 0xb0c403433b8f1e 0x78447d434d8e6e 0x12ac39f87f90586) (w 0xd3e7f985b10676 0x313c69c81d105e1 0x24040dc81891242 0x41941a787c90a96))) (q (q (w 0xa440268ad905a2 0x13b427d84f30c9a 0x94c6338b8f0712 0x6b2026c1d514aa) (w 0x13cc27684f90196 0x178a065c4fb06a6 0x552148c015104e 0xa447c582ed1cde)) (q (w 0x319c1ca841509f2 0x7542ee843d09da 0x3fc427d8b8f09e6 0x104c02680151a56) (w 0x1c5c2e18a0282ab 0x18436382350a6a 0x65c32680031e3e 0xdae0b5893a85a3))))) (q (q (q (q (w 0xb447c582011a0d 0x11640aa80031e3e 0x34ac004800f00f2 0x13e4326804d002a) (w 0x33941ca84ed09f6 0x104c52a8c67171e 0x544be404d83aa 0x1ab457b874082ab)) (q (w 0xbdc4be869f024a 0x3b40aa8813062a 0x21c442a87fb10de 0x94c27d804d0f02) (w 0x13cc2768c6714aa 0x319c4be404d971e 0x2954026826909da 0x2c6c4b882c0824b))) (q (q (w 0x1c8433b891d0aea 0x13e446290730802 0x5568aa84fb12aa 0xb04168c32312f1) (w 0xc346e085671b4e 0x9a4326912102aa 0x390c47381f304da 0xe241ca84f90a96)) (q (w 0x104c2ee85e718ce 0x295402684f303aa 0x1ce20aac125171e 0xf3e3a6874b0c2e) (w 0x20721e8ccd512f1 0xf3c1e888951852 0xa447c543d18576 0xbf417f83d114ba)))) (q (q (q (w 0xf7613482a7061a 0xbb45ef8d590ac5 0xc32682911f16 0x38482089aa8523) (w 0x7b411583090da2 0x9422c422b92e2 0x6fa1efc3ab0a8e 0x8ac1e8428d851a)) (q (w 0x9a4153865307ba 0x15042a981ad1f16 0xf7c47385e3051a 0x4940aa80030522) (w 0x179c0ea804d04d2 0x2e3c52a8c670bba 0xe541c4841319ca 0x13cc27c864d071a))) (q (q (w 0x286a026c4ed09f6 0xc3416383cf19aa 0x4963e886bf049e 0x1b9448e85030a35) (w 0x6b43298125173a 0x6dc7c58971137a 0x11342a38d3d035e 0x2bcc30488e7081a)) (q (w 0x13cc27c864d1fb6 0x9a4548804d09da 0x26b4391412589f6 0x5560d788e503a2) (w 0x15020dbc64d0afd 0x16643cf855321b6 0x35020eac64d2162 0x6dc1dd8397023e)))))))) (q (q (q (q (q (q (w 0x13cc27c864d1c02 0x47e1348a91009a 0x17641d08c7d08b1 0x10543268ac5072e) (w 0x18346dc422b9522 0x21843328886849f 0x93c3f6878d10a2 0x230c1cc824f95ce)) (q (w 0x13e4326822b0716 0x9a405e8a9109e6 0xe5a146c4fb04da 0x47c1468b8503aa) (w 0x494548804d082a 0xdec1bb83a2823f 0x134276811f070a 0x13ec1368269017a))) (q (q (w 0x49630f8458823f 0xdec1bb8ae905f6 0x4942ee41d58c9a 0x11042ec862a824b) (w 0x34f43e882e7024a 0x1a8c3cf864d0a7e 0x9a405e81d51522 0x52a146c4fb04da)) (q (w 0x38410f858307ce 0x26f40f68309049a 0xc3420082a4843f 0x3d5210fc1db043e) (w 0x188410a821f0652 0x179c2a4854f0a6a 0x2f7c3e8812c843f 0x11342ee879d043e)))) (q (q (q (w 0x1240d6828d088e 0x239c1cb8971036e 0x1a8c5c3879f03aa 0x13e432680bd023e) (w 0x13427684fb09e6 0x12613682691522 0x114c4b890c71f2d 0x2ba429f8bfd11ce)) (q (w 0x11e432684ed09f6 0x256a08fca910d46 0xc7948971218e 0x47c3108db50f3e) (w 0x9b427d84f90bba 0x1a8c3cf87eb08f2 0x13b402480031522 0x25c40458f96823f))) (q (q (w 0xdec22788e70fa2 0x1a8c23c879f023e 0x2a4402684fb0c9a 0x47e27680490006) (w 0xcd432482171b85 0x5dc6f2911915e6 0x25c410a87d10116 0x105427d864d0026)) (q (w 0x1e7c2768003009a 0x3f6c85888c28117 0x22c473838506ee 0x2a4420a864d0f3e) (w 0xc0aa811f0092 0x126276864d0092 0x47e47281d11a0d 0x1e7c04587eb13f9))))) (q (q (q (q (w 0x2a4400181f3023e 0x1243d584f9108a 0x204a045c26d09da 0x55641587d10e4a) (w 0xe5c7c981b710d1 0x34f41cc83a107de 0x225c48a86ad02aa 0x25c43e381490cea)) (q (w 0x134279864d0f3e 0x13e4422882b1522 0x1d0404a826d0f56 0x1e0413487e10116) (w 0x22e27684fb0092 0x12404586a312f9 0x1d02024c26909da 0x3ca045c781115a))) (q (q (w 0x3ce3268547034a 0x1d4c07083331fe9 0x1f7c32f8d110296 0x9a420a84f301e6) (w 0x3ce3268547034a 0xccc1078c5d0611 0x55462e813e82ab 0x344439741558666)) (q (w 0x3cc39f865f02aa 0x9b40268089082a 0x69454881b50f3e 0x1f2432683ab0a8e) (w 0x13b4024854b0006 0x263a024c1ad09e6 0xf5c1f540f38802 0x43242c189630096)))) (q (q (q (w 0x41cc3198819061a 0x1c8407984ab0802 0x3841dc848f123a 0x55684f8e111bc6) (w 0x12ac245892704c9 0x5560aa884310a6 0x6d619a8f170c91 0x2e1c1cb85e702a9)) (q (w 0x18844ae8a9106f6 0x10346f180e10bbe 0x14fc2a784f909e6 0x6d432685e5089a) (w 0x7bc0744155882a 0xc120dbc64d13f6 0x1b741998a0f0ada 0xee42c3848f137a))) (q (q (w 0x21c443589f510d2 0x6dc0aa8855108a 0x3840da86090a9e 0x151c0e68f251bc6) (w 0x103422685e70a7e 0x193402485e50bbe 0x105427684f309f2 0xfaa024ca91009a)) (q (w 0x7a40198b57042e 0x43bc2b9811b1a7a 0x210c07687f68067 0x420c29f41558efa) (w 0x193427c85e5089a 0x83445d8760836f 0x165c10483e303d6 0x265a0eac70d0dae)))))) (q (q (w 0x12bc36e8a0f0d72 0x21a47c98587091e 0x21c443580ed03aa 0x20a442a88450ff6) (w 0xcc0db878110ca 0x18841cb82ad07b2 0x17345c389810a9e 0x13b427d84f309f2)) (q (w 0xdec024804d082a 0x179c20e844f081a 0x14fc0e68f250bbe 0x179422685471522) (w 0x338c9a 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,4427691501835755372583),(1,123160269013145),(2,4605422422023405270108043090706861463510966282),(5,1026919682631073927),(8,1026919682631073931),(10,1581239),(12,1053922586415644778),(20,109413756493959),(21,133605495619790),(24,70730204092612554590216239),(25,9187573047676588425394),(34,9187573042178359443655),(36,1094498969231777972),(38,1094498969231990964),(39,72544183234991227417255967),(50,1982578),(51,71939794188743398680805580),(52,1121499123834839191),(55,16644980918),(57,601709589481227896429837779096),(61,1094506113641406611),(67,136905574064312),(69,10552546503350014443575),(75,73148424815414653406953629),(76,16712081581),(77,14497210518),(81,932333094467477639),(96,41377170878458387032807209273958039640),(97,179610698154650261988009307965464739337135366397763631),(101,5111768929709702206257982612897884),(107,4612095881731566403615),(108,123314123386405014953541657),(116,73450914515725943349526666),(121,9298280537558256197711),(126,1094496767792570446),(127,10551947467966604615705),(132,1013430326440222859),(138,4462669911486872350414054666436754),(139,878304192523108507),(140,16711950531),(143,124256559382697),(144,4612122900030191558685),(145,1004403328727646255),(146,75264598438093461053292694),(147,9335174031209878200498),(150,75264192533143952200892568),(152,58639654561377445085495434),(155,55314813283370765346365466),(162,9298167939323516395550),(167,270248416054075421),(168,4746623647145814467555907521216543),(169,579423646275164651110762283039),(170,8043708259925788049435),(172,1013416029702013070),(175,5132063721131782981288008412053658),(178,8191223650876633850006),(186,7018337719605312672548291732955167),(189,65591310097082835581280412),(192,1117024661197824079),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,130869909619371662761017375),(200,873791246241448070),(201,873793445264703622),(202,873797843311214726),(209,16107962447),(211,76171514118675878886400139),(212,1139547609419407541),(213,1324087979945549830),(214,1826846),(216,1121499123834757255),(218,1139531664554606765),(221,8781474434036232544391),(223,819750800968704134),(227,911160140858078901958682705954),(237,623994323983066660774780043376),(238,1117024664017092687),(239,29319845736440269612998687),(242,10994736881380184383498),(253,837765199746654346),(254,65893393987040002270527634),(255,1053937981860438154),(256,1053944578930204810),(258,120410416005267),(268,5111711971772808855189187672096916),(276,465519862336850895076083253388),(277,2821381868102278128055970992024404200726618262),(280,1080966727188471920),(291,414381199000330266),(292,72846562313390372985077928),(293,71939461913135400608907415),(295,41210936227059100904525032523947581510),(298,73446855664506345412321311),(299,75264044999740252650471581),(300,1121528810648805542),(301,36272091640008663909163026),(311,837769598330101906),(312,1089971177462849682),(313,1089973376486105234),(314,76473745663674068514472104),(315,102266997989527),(317,8634058098081557733406),(319,133604757184693),(330,16711950496),(331,58639839069355527435075730),(332,1094478076094898315),(333,1121515066753458342),(335,16712081584),(348,136353267761249),(349,1116998272919207993),(352,136351656935452),(354,16174678185),(358,1139536614437535858),(359,950309554120777759),(360,9150449851752339972125),(361,15238852613418722279455),(368,139104932995265),(370,20771215915287549611848616471733485599),(373,1116998273120780440),(375,15100805273),(378,1950159254032228399),(395,8855491084563197567006),(397,940910601038889691243348721724),(402,2515266397298923014271456770277404),(405,869297543829495962),(412,7018337715373481954060030612308060),(413,76170960693835118029013039),(420,626470506440711304223449833640),(421,1135012671898730652),(422,9150422813657874776121),(423,1544930625244491062522444169710316832918797590516151500847),(431,783685165141942303),(432,76170370253894177950154810),(436,1121521664091676841),(437,869290946961055897),(449,73148682898672905106964619),(461,21878071302),(463,136904298848457),(468,8929061901823307538601),(471,133606300934345),(472,76473745663681218024734920),(475,58034379909235001332031552),(483,123159127662671),(488,5111781296414861136407009497415740),(489,1053955576194228362),(490,42041663159608489037454554040161132748),(491,1053962173398212746),(498,11807051246234491912304),(507,71939498982288675325993102),(509,13893189774),(519,1522279351851835410),(522,16309280989),(523,73450877617735296687448270),(528,1089990970819895442),(529,9187568539678109270162),(535,1103514964244193426),(536,133606434652190),(541,4422028338485680961127891546112155),(560,86745039752333659015438415),(563,8302034735101583270038),(564,123709622419576),(566,1026940025743884441),(571,1071957328440713386),(573,626472924476876547953024975017),(577,1121529912375287977),(584,1288129559589732378),(585,9187491958689811898422),(586,1139547611231772854),(589,549711876443407409131537268882),(592,120960977551514),(595,589321725353208649169840980102),(596,512565815771121345115649622159),(605,1094477526070411414),(606,124259780731049),(613,8412710713539151020189),(618,100954161428872561898938438),(620,896344759624742151614636867626),(622,136353267761265),(624,1022419930287661190),(625,8191340764260302307484),(627,1094477526070509718),(628,136355549659318),(635,990912328639144095),(650,23757471843),(652,16242262243),(656,136902486646953),(661,626472924329244041423045099714),(662,11621863147636018077725),(667,10552519497145680912406),(678,197920146923559),(680,1089993170245247111),(684,207),(687,70730351788226114403623059),(688,7084373966059203543104),(693,1288161445427413014),(698,16174669993),(699,1071980969417171119),(700,1121528813534494894),(707,309520072839559989372977274906),(708,33853944816845430664478764),(709,7383693401798483610300883088785451),(710,68915671633577930871070874),(711,136905372819661),(720,9335174029561348718773),(721,122060287451271),(723,10552546536335765930043),(728,8265145753304180457519),(736,4206308057702352912402),(738,9187564047075007725737),(741,8633913996085943459883),(745,940939013525403965817992208413),(756,4827792910523117849955081175556268),(758,1139547607406141609),(759,136904298455193),(765,130856783569035),(766,1094496769134747795),(767,8412728729586524987545),(768,136355548889143),(770,1139547609688113333),(771,409872651033993247),(772,1135043461982617780),(778,136351925583930),(779,4612231007314788229180),(780,1657391190910009401),(781,16712081603),(797,1071980971094753431),(799,42041460305799473504846975077475467295),(800,1139547611097399465),(808,14351864145614343323654),(809,136354073067610),(810,14315123789751604543522),(811,14942159955973048975366),(812,15089733908562725388294),(813,355825057190371350),(814,508966138500620344),(816,3547451),(817,309519165923766794971609792538),(819,43435205845018),(820,3449113),(821,41875103893079899000457105863474561055),(823,1094477526070321287),(827,136355549462640),(828,3547423),(829,103908211154966),(830,38884462676264130780073769096731918395),(831,1769969634775760962),(832,1121499123901980838),(833,932332544376094855),(834,11031603344631304355874),(837,3285347),(839,557140121030885110659537952794),(841,3481903),(843,3547439),(845,16711983320),(846,8191286716664982528139),(848,481918149437284378),(849,136904366088361),(850,3712052368799887024581642130251802),(851,9150422813660022513722),(852,1139531116543754394),(853,80273610948675),(855,1843375),(856,73449143448125039587704966),(858,3547457),(859,3285357),(861,76472970648196653763518603),(862,10552465438556990169166),(863,8892204445222357557421),(864,75263860392666485421891753),(866,27380998150),(870,67103352657642289470496842),(872,9298086840439994327101),(876,1139534414541709485),(877,23287029786),(879,3514715),(881,1080944184179867760),(884,3514721),(885,8965964399369407094918),(887,824256049930616982),(888,1116972981198831736),(890,123709756276893),(891,7969822201690503487641),(893,2974017),(894,122055857741907),(895,8855301932278463569979),(898,616563056527146654773972230279),(900,136355885326525),(902,133606435012781),(907,130304208887976),(908,29058670652),(910,8966117539348588322966),(916,6604497364079528575018),(918,3383659),(921,684627416971264024),(932,120411020255379),(936,133605428519114),(948,133605159592083),(951,11585118278274758623261),(952,102816686727315),(957,136354475917494),(962,136904365695145),(965,579423646275164647812227350559),(968,8191178609932020826246),(970,819735405792378934),(972,25841342079002),(973,864771402066083904),(974,1139547611231699154),(975,1026919683100868776),(977,927821796849270862),(979,1117015860944183375),(981,1008886590141939808),(982,9187573055919972819113),(984,136904768463029),(986,8633923006042299809964),(987,4612194984015260295197),(988,977349845126225949),(990,8633918497494601515146),(991,1135006073687965820),(995,8265123215508995563547),(996,1425454),(997,9039913525041905909856),(998,133606435258534),(1000,8781523983528879317165),(1001,1121529913448865973),(1013,1121528810917191853),(1018,8966144560948903051468),(1026,9298280542513307295960),(1043,16174817449),(1046,1053958323832209555),(1048,83017490432031),(1051,9335133469124001595504),(1056,1134987379708313724),(1060,101167351988383),(1063,9335169527061702992077),(1071,8855279414832968810608),(1078,986388934379659398),(1084,5111761502069281994995005567393822),(1090,133603213631623),(1093,594269556427689982676060930160),(1096,594283157027587551196007940235),(1097,1080964526017429616),(1099,3383583),(1100,35738154688534),(1101,2398346975798534291481),(1102,1071978770997797003),(1103,8707854107422429126827),(1105,35738154688538),(1106,1433759),(1107,1017914132845117575),(1108,309517351944683001578791362589),(1109,35737886253078),(1110,157233854013465),(1111,130856380915847),(1112,133606435258566),(1113,3383599),(1115,23689682966),(1116,131951999328286),(1118,932332544376094859),(1119,129361814882671981649944602),(1120,1695946),(1122,136353267761230),(1123,8781650092016101015691),(1124,584376615431939790232647909516),(1125,1071978770997665931),(1127,35737886253082),(1128,136354475212913),(1129,129204831371294),(1130,8855419025868775497821),(1131,481920898216427567),(1132,8855419042361449373723),(1133,37782289539703984942719001),(1134,132502896591017),(1135,157236270161951),(1136,1080956830509563958),(1137,166033436925999),(1139,8965991420966902775942),(1140,1058470721632542810),(1141,100615985512590),(1142,999917877820973194),(1143,1135043461982617785),(1144,8892402629997260824749),(1145,8634076146574324023435),(1147,73449401725068868234485894),(1148,292766965087682586),(1150,972891331985752198),(1151,8412728729038447386818),(1152,127558516924591),(1153,68311392898444385069744174),(1154,136904768422041),(1155,1139547611231568050),(1156,133605831188693),(1157,1013431975439237273),(1158,9298240005716868702286),(1159,9298240005718076661856),(1160,123709957603481),(1161,824254400059138182),(1162,3481935),(1163,1085473625417785504),(1164,71939277553793149131014283),(1165,25569009724),(1166,3383643),(1167,1441288232415461441),(1169,3416379),(1170,1292566082363932698),(1171,3121499),(1172,9335079445721964413122),(1173,1139531664957218976),(1174,8080520683831348682891),(1175,133605361385670),(1176,136905372745894),(1177,72846193157825370428661928),(1178,122060556427459),(1179,4612194984015327404092),(1180,596756014607177867081553363110),(1182,73451098956139033823330454),(1183,100617260753046),(1184,9335079443522806939842),(1185,3416445),(1186,3514655),(1187,136905573728409),(1189,911200040096166714914433204321),(1190,10552519497145681133599),(1191,123709555335328),(1192,9335151504415446753448),(1193,15973752991),(1194,136351656951838),(1195,1013412731167121555),(1196,1139547611231617208),(1198,869297544769192109),(1199,94011398545434),(1200,1139516821147631770),(1201,103366643826827),(1202,8965991421517195829405),(1203,436899747295928380),(1204,4612231007314788229149),(1205,1071980970021142702),(1206,7084265876919165763648),(1208,8412557569709195894923),(1209,579423041738413814411210932367),(1210,67705454140998943601254431),(1211,136355683762240),(1212,136352328237120),(1214,136354475720800),(1217,133606502391978),(1218,35738154819622),(1219,1843407),(1220,3416411),(1221,133606435078322),(1222,76472970819354883301900482),(1224,1695886),(1225,1139547611231748312),(1227,109412398870107956041179215),(1228,8781650092015765282955),(1229,1085473624679514269),(1233,127556637876399),(1234,100617059385486),(1235,1134992872366907451),(1239,25841073643542),(1243,86447051359343370377633871),(1244,1085498366644265136),(1245,3481969),(1246,1135030266030686301),(1247,132505648308422),(1248,9335124487215729164461),(1249,122059683381383),(1250,94905289007684416478355482),(1251,35737886384166),(1252,130856783569091),(1253,4612208495362153349176),(1255,102816753819802),(1260,8412728729036769198237),(1262,1288129559589732374),(1263,35738154819626),(1264,71939720181062681064751242),(1266,175930249584699),(1267,175934544551992),(1269,16644874422),(1271,9150639005139001606187),(1273,8855491099955487432747),(1277,1071985919098314891),(1278,131956428505167),(1281,16107815009),(1282,465521373494125413362618785932),(1283,626466576841461225469628711106),(1284,131956429406286),(1285,132505044336841),(1287,3481963),(1288,139104060407989),(1291,3416427),(1294,131951865110556),(1295,122060489121946),(1296,4206308054953573842962),(1297,1013416029702013078),(1299,136354475917432),(1301,123709958037715),(1302,131954280882240),(1303,133605361270938),(1305,122059884912775),(1306,8412715218238961189014),(1307,986391134476787871),(1308,1026944424662892738),(1310,115462613680263),(1311,1013431976714297501),(1312,104576031414278396255133725),(1313,1116998273120706712),(1316,8412728729038447247554),(1318,1121528812863299737),(1319,4612167953620597465117),(1323,58337054090517623562469515),(1325,1094477526070542490),(1327,106115221528736),(1328,139104060407869),(1329,128657491878092),(1330,1094496769940324502),(1332,355825057190371354),(1333,136905573990569),(1334,122059885191318),(1336,3579078226246335963158),(1337,999919527894032538),(1338,6973675491067398676618),(1339,1094498968359362743),(1341,173177041051677),(1342,134156727967954),(1343,1121520017173266582),(1344,139104597278893),(1345,70730351792736862400528588),(1347,1818831),(1349,13356005721448725102666),(1351,869298094524833945),(1352,16309330143),(1354,32342381650910976496230442),(1355,596759038582087010818897346733),(1357,1288061931101593622),(1358,68916557171886655438127242),(1359,14094557334),(1360,9298275989428407902297),(1361,3579082731499056414746),(1362,1099011914909311159),(1363,102815746965565),(1364,132506319249577),(1366,123323420671525002857349186),(1369,1121529912375025817),(1370,1080962878159519856),(1371,15772401871),(1375,194065882890262),(1376,122060287918215),(1377,9187577560621595115701),(1379,1139547611231748280),(1380,1139543211641249949),(1381,16711950556),(1383,133603012305043),(1384,116010826260627),(1385,1925342),(1387,1071980968544755881),(1388,133605830877331),(1390,3579082731499056414794),(1391,1071980970021150855),(1392,136905574195416),(1394,1139547611231781084),(1397,1058469622188753101),(1398,1121529911972389045),(1400,614085967522756282893936935095),(1401,9298276039463033012434),(1403,1441218405574606873),(1404,16175161566),(1406,8191340772507713495179),(1407,869297544366366874),(1410,14497235151),(1412,16712081644),(1418,123617277192009961460531234),(1421,104576695564619044209549341),(1422,76473745618638075261067458),(1424,14496817287),(1425,1053937981860438159),(1426,562985691508891674),(1429,1974494),(1434,981886983818403975),(1437,1139540462862344379),(1438,16175169768),(1439,136904298946765),(1441,122059884773511),(1443,4612208486017445355549),(1447,1139544860908806301),(1448,131955221250102),(1451,71938244396500788295458962),(1452,15101296856),(1453,226507516026905),(1455,157234122448925),(1458,5132066196407620016681475903127746),(1461,136905372827824),(1462,9335169527061367455956),(1464,122059884716167),(1465,118761349963929),(1466,9335079443521531822237),(1468,1139540462862213293),(1469,9335137999664952606893),(1470,136905574195384),(1473,8929224050653963911366),(1474,16175087817),(1475,136905171419337),(1476,133606837936329),(1478,1117024664017289398),(1479,139104530219221),(1480,1139544311555596466),(1483,1085496717980950733),(1484,8412584596254762442891),(1485,122059885043847),(1486,106394622792125097779667036),(1489,4612208489316651565116),(1491,19194372127),(1493,130857051955366),(1494,1139516821147566234),(1495,436899747295649814),(1496,3579082729848245280797),(1497,1585335794821431325),(1498,122060287426695),(1500,8929066404872709161106),(1504,1013431976714576029),(1507,15101296800),(1509,1089993170245845193),(1510,1094493470600011923),(1513,1094477526137757862),(1514,3394610782210705539094),(1516,264948790484262719457119920175),(1520,1139544862318362829),(1521,8929061901822569136274),(1523,136904097472662),(1524,136905573728345),(1525,21476352065),(1527,1121521666105114818),(1529,122060287697031),(1531,76171514204273961640632536),(1533,131951999180830),(1534,1121523865061171353),(1535,9187478466584238284953),(1536,8966117539901095518355),(1539,75264192578196443430985902),(1542,1139534415682822360),(1544,842273746773524627),(1545,1121529912375042229),(1546,842273747780214938),(1548,1139539913106366621),(1550,136903694672041),(1553,9187528012229667905686),(1557,1094478076094881946),(1559,1094498968963309715),(1560,133606435135689),(1561,9187563984943204278331),(1562,1288059732078313497),(1563,1067475172176052429),(1564,76473745663674071132086466),(1567,1094478076094898330),(1568,1121529911972421813),(1572,6715326495144419672203),(1573,1058467972115964102),(1574,15571108047),(1575,1071953480082833547),(1578,68916963058801972490772634),(1582,19194404895),(1584,1026942225639629000),(1585,517249969341432040698140394104442390782018),(1586,1094496769738727571),(1591,1099011913835520147),(1592,136905372745935),(1593,1071984268556034183),(1594,1089990971155439762),(1595,14497210515),(1596,13892804755),(1597,128657693294799),(1598,9150666055327558607046),(1602,1794255),(1604,626472622208523650349258932396),(1605,8191178615430451511443),(1607,1094495120471482569),(1608,1139547609419415733),(1609,1139547609687883957),(1612,6715367030839668039826),(1613,136903694753961),(1617,1135039061318140001),(1621,74962367014719950161510598),(1623,999886538786586759),(1624,113261912268854),(1625,123159128227894),(1626,123157517049910),(1628,927841586380546102),(1629,131953609793590),(1630,113261912399926),(1631,123157516771382),(1633,131956429209654),(1634,1080963972637253686),(1636,1058448728716075162),(1638,133606435012778),(1640,14020088505352482938909),(1642,4464548965583463874585),(1643,3947895998738931843119),(1644,579413970219510251416828993567),(1645,8412728729037172129949),(1646,68917073752784910211891357),(1647,102816485294234),(1648,819754099772031030),(1649,122607761104950),(1650,133605831155925),(1652,133606435135701),(1654,139102986346675),(1655,1085498367919546567),(1657,6899902026121131114550),(1658,8855491110951476633678),(1659,9298239962829606887517),(1660,106394770402113085169139809),(1662,1094478076094660755),(1664,139102986313901),(1665,601707171482019217629267410998),(1666,1121529913046163637),(1668,103366643761299),(1672,157236269932573),(1673,131956429013022),(1675,20268245039),(1677,67102541172092063523791002),(1680,1094500068474699926),(1681,9298023808193931870364),(1682,9298023808193931911324),(1684,873796744135131270),(1685,8966135548799832473746),(1686,8265118731706551247004),(1687,123159127662688),(1688,131956429406304),(1689,133605831172274),(1690,133605831172277),(1691,8966135553747634798738),(1692,101167352111254),(1694,8781668101465398689926),(1695,1089990970483851399),(1699,102815075917971),(1701,15168299174),(1702,1026937276964856002),(1703,1017927327454445702),(1705,1117025764602822863),(1706,14899863694),(1707,136355683876942),(1709,1630414672719790122),(1710,130857454657702),(1713,623994324130717185555184304282),(1714,130857051480199),(1716,123157785485370),(1717,4612208489316584456252),(1718,35737886384170),(1721,1121520017172856985),(1722,13892837511),(1723,1139531665762648237),(1726,1121528814340243657),(1727,1080987069697228864),(1728,131956428636239),(1729,1008911877231206464),(1731,292764765795901465),(1732,1058469622188712090),(1733,1080987069697146934),(1735,7600896314770914394139),(1737,1080950778497720350),(1739,8929061902373466046630),(1740,1080987069696950302),(1741,123158188138560),(1742,131956429291584),(1744,9187577560622870315190),(1745,11585118260681968443421),(1750,986391134678106271),(1751,96768768688270),(1756,1080977172481187894),(1757,113262180704314),(1763,8929174493463661822102),(1765,810742502202261534),(1768,131955221053470),(1769,864790096045736000),(1770,113262583488576),(1771,76472970648196653763477643),(1773,123158187860032),(1775,123159128309824),(1776,7084391984856363483200),(1777,102816283992218),(1779,1094505567106941094),(1781,102816753819818),(1782,1071958427885191337),(1785,123159128260666),(1786,16108003425),(1789,136355548954703),(1792,9335124487216131694765),(1793,1139539913509036205),(1796,9298276039463033053394),(1797,1013397337601654926),(1798,1080944184179867727),(1799,58639839069354975732777094),(1800,1080983763846643791),(1801,1080983771161567322),(1802,9150287705671201398812),(1806,100617260753031),(1809,999887088878067859),(1810,70730351788228314701971594),(1814,8191178614879823151238),(1815,16175055023),(1817,16107962574),(1819,1121520565922242707),(1824,549707643542602090121847193734),(1826,103908211286054),(1827,74962256262181965846552665),(1829,128656685744225),(1830,136355548954721),(1831,8191201148272062488715),(1832,1139547611231781052),(1833,113259899133976),(1834,131951596527640),(1838,131956026753114),(1839,16107954335),(1841,1121528811319795872),(1843,67103352927907749632868498),(1844,1071980967940710535),(1845,1071953480082710663),(1846,67404772608979124358602918),(1847,66498041350774506225090708),(1851,1067475718978773158),(1852,122059884773465),(1855,579423948580465087757011222722),(1863,12765628834750780792858),(1864,8191345281055680061597),(1865,1139544860908757149),(1866,131957033476281),(1867,13355929156955920621615),(1871,1085495615516033054),(1872,1026941125657837718),(1875,1071984816164249742),(1876,8929296112644034846889),(1877,58639839069350577686372486),(1878,1818799),(1880,9298276039463032750258),(1884,139104530112690),(1889,4929100957977402469016370397888576),(1890,103916131229846),(1892,9150593986187239162008),(1897,101167351849095),(1898,102816619479187),(1899,1094475325906346131),(1901,9150666055327558205606),(1902,136353267253361),(1903,123159127662670),(1905,15973703839),(1906,8191178615430451511449),(1907,71939794188743396533059756),(1913,623994324130726197704858771626),(1915,13355924648408021327914),(1916,1139543212849234093),(1917,626456299680560257235109888134),(1918,15101288623),(1923,103366643605651),(1925,123159128031262),(1927,76473598089726430331551910),(1929,124806851911818),(1932,8412728729038312980637),(1936,124806650757288),(1937,8412557571359201657000),(1938,1026919682631073959),(1946,15101190319),(1947,134156727894235),(1948,133605361385607),(1949,1012654900665982928595003260938),(1951,68915671624569631903293594),(1953,1094478076094898346),(1956,1094477526137757831),(1957,68915671629080378624761991),(1964,8781492450084345192587),(1968,76171182144862937689759914),(1969,5829869268256850755614),(1970,101167352135827),(1971,101167352135855),(1972,8412557571909225906326),(1973,133601266843678),(1975,101167352037511),(1976,9298280542513306992820),(1978,1013416031379914905),(1980,8375664084311025746090),(1983,133605361016971),(1985,8191178614880561479833),(1987,824254950418882710),(1990,9150666055327692898499),(1991,14966014030),(1992,927840490828922958),(1993,8265123242997524987979),(1997,981870484633411611),(1998,1288149350664855583),(2000,136355548913776),(2002,123157517066336),(2006,8302034753247350628511),(2008,1008905284121591904),(2012,1080977172749623354),(2015,136354475171936),(2018,74961665957367710313808022),(2019,481935191867514911),(2020,122059683840142),(2022,133606300934298),(2023,1139544311555645621),(2029,138555110088899),(2033,9187406391946964574286),(2037,1067475719515660461),(2040,133605830647955),(2041,9298212975316300472413),(2044,6863017558368784269427),(2046,157240296464410),(2047,103915324973103),(2048,14020088512500382269497),(2053,562999985562935327),(2054,856725236946700783730016108570),(2057,1121529912375124149),(2059,8043618171433854951451),(2060,35738087579677),(2062,1139534415682314393),(2063,12765583798204147130397),(2066,1121528814339956912),(2067,102815948316811),(2068,139103321710749),(2069,914274159763382298),(2070,1139547611231649980),(2071,136349643333656),(2072,4612231007314721120316),(2073,76171477315281164491440278),(2076,1071985917487882413),(2078,1121529914053034165),(2080,3948017612972643049498),(2081,83017490464799),(2085,626472924476817976968210743453),(2086,1139544311555612853),(2087,103908211286058),(2089,103916131229862),(2091,20268302374),(2094,74962440810697946293829812),(2095,1071980968410489001),(2097,1080977173152276544),(2104,138554572243041),(2105,14020088509750865256508),(2111,25841342078998),(2112,616556403856020002470684532796),(2117,190771374579741),(2118,1121524412534620214),(2119,13892837515),(2122,1071986467512123489),(2126,73446855664506345747865631),(2127,1080992560543703119),(2128,8966144560946687983763),(2130,9335061411529963667552),(2132,8892402627795620307104),(2134,981871590655615111),(2135,842270997188452399),(2139,7158165463545855164550),(2140,8302034719708286206094),(2143,131955221332032),(2144,1094496769939726471),(2145,131955220676705),(2146,3948040130970779901981),(2148,9298239962829606625341),(2149,35737819275295),(2150,8855419025868774957083),(2152,132506990665904),(2154,136354475212879),(2155,8043708243427744768027),(2157,8892402629997260775591),(2158,136905372663992),(2159,70729798237272470224715911),(2162,104576031436796394391986205),(2164,1026919682966642856),(2165,8191345281055344517259),(2174,133602945179801),(2179,9335174003719334912054),(2180,8191340768109465387159),(2182,7158178974346951868550),(2183,9150666048727602815144),(2184,76171182131326297667141807),(2187,101167352119471),(2188,8228198217561643622548),(2190,1585335794821455960),(2191,579423645831947342402778554394),(2192,138555109589116),(2193,16711983329),(2197,9150593952648576835612),(2198,10552618576337618305136),(2199,14899937475),(2200,614076899472173896322188918918),(2201,869295894897729693),(2202,4462605538603907164426675955073164),(2205,8412728727938801459403),(2212,1121522214183026840),(2214,8855279415932480438384),(2216,133603750527158),(2217,101716033282095),(2218,136355146809450),(2219,76168082312639050517200922),(2220,9298276005923229507643),(2221,856730678146176996341057290266),(2223,4827792903874025806038125906051206),(2224,122060287369351),(2225,5111761502069282085085689812615227),(2227,37782916774043986778578969),(2229,292764214429425686),(2230,35737819144217),(2239,1135039062526771324),(2249,7707909931336695836263705259753531)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577122 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24fc156800305e1 0x166c5bd41b7802a 0x13e44be88c50302 0x151c0e681b71e4a) (w 0x113c326844d0a7e 0x17940198eb109da 0xd82019ca91082a 0x86c09f89bd0cd6)) (q (w 0xed401b89830b2a 0x10c438689fb03e2 0x5060bc81408303 0x6de276800300e5) (w 0x210c422909d0fed 0x105427d814083ab 0x11c00a84ed0006 0x16c40d28e45036e))) (q (q (w 0x42dc02680890302 0x1e7c1bd81bd0546 0xc3e48a910366 0x9bc00a85470372) (w 0x94c206844d083a 0x13b420a80490066 0x11e32684f309f6 0x3b6c1548f8d0455)) (q (w 0x19342cd859f0b2a 0x6da0a0c1971522 0x834109898308ee 0x17c40a08649068a) (w 0xac20a0c4150c9a 0x15042a3862108a6 0x14d431641818c9a 0x49429f41f1888e)))) (q (q (q (w 0xaa415181f1024b 0x6062ee864d0302 0x12f40d9863b0561 0x60430481410f3e) (w 0x124548804d0c9a 0x50602385dd0066 0x3e720c0c24f12f9 0x3a9a0f9cf9b124a)) (q (w 0x6047878ee700c2 0x45443cf855301b6 0x151c1cc85410be2 0x167c5bd8eda81b7) (w 0xe5c2f880db032e 0x192206dd1511756 0x1e7c174859f067e 0xe5c22380db03a6))) (q (q (w 0x19345d585410a8e 0x13b427d84f309f2 0x4544548804d082a 0x1e403a800f0012) (w 0xcc02481411a56 0x36e02385dd0be2 0x19241a4855321b5 0x8265c283970b32)) (q (w 0x7ec1cc80e90301 0x7340d7853f0006 0x19220c0c64d032e 0x380c115859f094e) (w 0x8240c0879f037e 0x13e432685f101b6 0x13420a84ed09e6 0x13ec8a885dd1522))))) (q (q (q (q (w 0x34ac03c800f0012 0xcc02480470282 0x496326812481b7 0xcf40c0c9bd0195) (w 0x161a0d7c4ed09e6 0x2004401875501ca 0x7363fb87f91012 0x1934030889f0469)) (q (w 0x13e41eb841509f6 0x4fc0c041fb89e6 0x8ec0d781fb043a 0x105427684f305ce) (w 0x455c8b14181837e 0x26f46cc81cd1f36 0x12c253813e835f 0x19340c08bfd035e))) (q (q (w 0x105427684f309f2 0x60615a81bf09f6 0x23c20d7c1eb01d1 0x7c40d781810b3a) (w 0x13e432681bf0a6a 0x457a0c0c44709e6 0x6fe27c84fb0c9a 0x21e40e680c322c5)) (q (w 0x13e44de80cb137a 0x13ec20a84ed09e6 0x4e473781788187 0xc3e480c30096) (w 0x13ec20a84ed037e 0x1e6433590168097 0x8343e4813f137a 0x6bc1da83e303ae)))) (q (q (q (w 0x12c218870d01d2 0x6042a0854f0c42 0x2e1c3cf8397024a 0x1e406d8af30d46) (w 0x240078ff100ea 0x179c0a091511a56 0xcc12980470bba 0x13e43268a910092)) (q (w 0x105427684fb09e6 0x427440c4033809a 0x11e447885d1006 0x19c44a1863322fd) (w 0x12e7ce894c8093 0x1792026c6ad112e 0x7ca03ac41d04da 0x72437740c3934e))) (q (q (w 0x11e023886a81b7 0x8e2074c0390235 0x181a08dc9e103d2 0x218c40488890772) (w 0x38ca092c8530f1e 0x1afc09cc4f909da 0x46e326811a8283 0x1244a1831b121d)) (q (w 0x8341b240498ce2 0xc171823b0466 0x3c03041818c9a 0x2b47c340618012) (w 0x41020d7c4ed0006 0x448446291550956 0x25f40dfc9550ca6 0x145c18480e104d2)))))) (q (q (q (q (q (w 0x13ec27684f309f2 0x105401985d712a2 0x3c841be8140839b 0x145c01941418066) (w 0x21ac230808a83d3 0x211443887e110d2 0x91454b41f190aa 0x2df42a7846b05ce)) (q (w 0x504001813915c2 0xdf4276864d039a 0xcc2eb82691e42 0x7364a289b68283) (w 0x100442e8ef71105 0x13ec0e6870109e6 0x1c84631911c839b 0x12ac380872d0dd2))) (q (q (w 0x214c4268cf509b2 0x7344108843108e 0x184c27984f90b9a 0xc8688b8d03e2) (w 0x7bc0f3821121d2 0x13cc27c814103ae 0x3c84291851309da 0x175c4a884fb04d2)) (q (w 0x3020a0c4150066 0x171c09c40c197d2 0x254410d8d250c9a 0xca419984150bae) (w 0x5060198f210282 0xc120e6c0490295 0x179c0e6830d12be 0x1f2417381ad0182)))) (q (q (q (w 0x7a407084f90006 0x13b420a81b5137a 0x3c840a08de309e6 0x52c0d641cd8066) (w 0x10742f085e70092 0x3d64182818b061a 0x13e432681cd03ce 0x6d44de81e901c2)) (q (w 0x13cc85684ed082a 0x3c840a08de309f6 0x17cc46440498066 0x1054096862b0aaa) (w 0x2fba0e6c52306fa 0xc17381cd07d6 0xc140f38211041e 0x124813833307ae))) (q (q (w 0xdf427684f90132 0x3c840a084f30a46 0x12601981e9082a 0x73631184410bc1) (w 0x189c20985551191 0xdf429184150bc2 0x13cc27c896307ae 0xca4182820f0422)) (q (w 0x32620f8c95d039a 0x193422c85451e0e 0xe8446441fb89f6 0x17542f9862103f6) (w 0x84410781cd03e2 0xc4b1830507ae 0x1243e8895d0652 0xdf427684f90c9a))))) (q (q (q (q (w 0x3c840a084f30a46 0x6fc01981e9082a 0x378c07084fb09f2 0x3c840a081b509e6) (w 0x12601981e9082a 0x21aa0dfc4ed12f9 0x19c450b89970132 0x211442a80030116)) (q (w 0x26f4331408b90d2 0xc14435830d0666 0x6fc04581e70fd6 0x378c070851309f6) (w 0x211427988550066 0x10540da887109f2 0x12427688690fc2 0x7a40a080331e42))) (q (q (w 0x22e88f88548093 0x2640ba89692255 0x456c200850103b6 0x19c444b89890dca) (w 0x5d64de808b0296 0x335449b908110a1 0x212c429873d0da2 0x6b42d8808b02ea)) (q (w 0x26f421d80030f92 0x12400a888509c2 0x38427684fb09f2 0x5040da84f31bc6) (w 0xcc0f484151e42 0x13cc4de80cb0093 0x14bc316408b89da 0x13b423c818105c6)))) (q (q (q (w 0x14bc2e481dc8197 0x32c11d80150c9a 0x50627680331e42 0x75c3c5915903e5) (w 0x50446241758466 0x5427c864d02ea 0x32c279823b0092 0x255427680331e42)) (q (w 0x3c8427d808b0196 0x280a045c033002a 0x44cc17681418132 0x5427c808b06d6) (w 0xbb2045c0331e42 0xdac8998d310132 0x32c4be4175802a 0x1fec0ba89bd0cfa))) (q (q (w 0x13b427c85170116 0x5427d80331e42 0x3bda045c04909e6 0x169c0f08671142e) (w 0x215442287fb10d2 0x9145b588c48197 0x3a5c77b858309b2 0x1cf20bac1e1002a)) (q (w 0x6063be87dd115a 0x2f641fe80ef0b81 0x1e3c0a2900d223a 0x1ba40c088df0f06) (w 0x1c0c38086790dbe 0x392c065801502ea 0x3be06585cd1b76 0x32c07781410ca5))))))) (q (q (q (q (q (q (w 0x1f2428b80150a26 0x13cc27c808b0006 0xcc79084ed09f6 0x32422c408b8092) (w 0xe5c17680d30742 0x85c2ea85f706ca 0x1924323902d0b3e 0x54045833f1256)) (q (w 0x3c84291837d082a 0x86c572408b8066 0x170c5c640efa05a 0x83410d82330a5e) (w 0x14bc29d83b28283 0x39dc2fb846d072e 0x50432486470b3e 0x148c1be84f90c9a))) (q (q (w 0x3c8407784ed0006 0x105468084150066 0x203a0a0c0331e42 0x5d63be885303aa) (w 0x34c20c0c23d1c65 0x6040dad0950b8e 0x250c31c8338839b 0x1e2c4d386711312)) (q (w 0x12e4de81530096 0x23148aa83b90ad1 0x18b43bd41d58ca6 0x4fc09e80cd019e) (w 0x3c2c0308b570096 0x87473b82350a5e 0x19340e685830e2e 0x5040c0837d082a)))) (q (q (q (w 0x3c84024808b0006 0x13cc27d84ed0066 0x2d5c10c40cd89f2 0x116405080c9018e) (w 0x11e448286270baa 0xcc1be84150c9a 0x13b4001808b0092 0x14bc29d85c3171a)) (q (w 0x83410d834b0466 0x19340a08181019a 0x1240198f2109f2 0x145c27680030116) (w 0x60479040c98066 0x12c5ab8228819b 0x1c5c10e823500c2 0x6d478585830436))) (q (q (w 0xdf432680cd0a2e 0x32a025c1791e42 0x1f2428b85130806 0x13cc27c81750096) (w 0x22c06480490066 0x1cc2025c4fb09da 0x5143ba877722ce 0x1d02064c7730f1e)) (q (w 0x1f8440980cda2da 0x1e3c18b80c88283 0x1cf418a889a8193 0x1f740aa87f7101e) (w 0x18344f78ef682ab 0x19c450b865322aa 0x18343a541b5915a 0x13e415c41b5836a))))) (q (q (q (q (w 0x12c0198f2101de 0x12c077897d082a 0xcc790841509da 0x445c7f58b788097) (w 0x145c06587c9039b 0x7760778a430a26 0x1cc7e38ac9213d 0x3bc52181cd0f92)) (q (w 0x13ec276841503ba 0x2d6a0f8c4f909e6 0x19242c18e970e5a 0x203c3e481b7068a) (w 0x145c0f881cd1096 0x10540778a430a26 0x7341af41f389f2 0x3be472341fb910e))) (q (q (w 0x1924256821303be 0x30642ca83b50ed6 0x19340f981fb1382 0x10540ee80ef1486) (w 0x13e427984fb09da 0x1cc5648fb883bf 0x290c0ef8517039a 0x13b420a81dd01de)) (q (w 0x1ce27c84f309f6 0x73442d88d70f91 0x204443082c311d2 0x290c27980730ff2) (w 0x1ce0d6841501de 0x1dd47b581e11ded 0x7c20e6c77d0efe 0x1cf439f87370a2e)))) (q (q (q (w 0x13cc27c80730e62 0x30cc3c6407389f6 0xc542008cd50f12 0x5143ba87770e62) (w 0x7763be87810f1e 0xc54619825510c1 0x427448d919283bf 0x203a0efc31503be)) (q (w 0x77e0ef881119b2 0x75c09882b50e51 0x60462782331cda 0x13b427c864d0372) (w 0x7c401887c883e3 0x77c2558811062a 0x13e46dd84f309f2 0x328a018c51706fa))) (q (q (w 0x1f247f5818116d6 0x13e4018833b112a 0x145c27d84ed09e6 0x77e0c091168063) (w 0x11e023840102e9 0x1ab41568897174d 0x1cfc1a78af704a6 0x16c418a8fc70c2e)) (q (w 0x1a9c17241f18676 0x1fe43cb87f30ffa 0x7c47f941f38c26 0xcec0f983150c2e) (w 0x290c0ef87c90b62 0x77428b80310c26 0x13e427984fb09da 0x6e40c0824a8063)))))) (q (q (q (q (q (w 0x3b418a87c9026e 0x21c43fd88130196 0x145c0ee803110aa 0x13cc27c864d00e6) (w 0xc627d851309da 0x4fc0a980c30f15 0xeac22c8f0b01a2 0x6240eb820f041a)) (q (w 0x190c0c08c4f0466 0x175c2ed826b01d2 0x6e449f8d390236 0x13e432685171fd6) (w 0x13ec1be841509e6 0xc405684ed0006 0x3c84024808b0096 0x11ac24140318066))) (q (q (w 0x12e06687e08093 0x11e06580471b31 0x1ab439680050399 0x11c323830d06ae) (w 0xeac0c8802d058a 0x74c2d885450732 0x9ac2f487c9056a 0xacc27382b10bae)) (q (w 0x13cc27c864d01b6 0x148c289837d082a 0x6cc14981c1032e 0x13b4018803303d2) (w 0x13c3c4400589f6 0x1cf41618850809f 0x160c02784010cba 0x32c2d880470c86)))) (q (q (q (w 0xaac5e987c90bae 0x154c0e881d3189e 0x3c4c60e85450a92 0x6cc002844908a6) (w 0x13cc27c864d035e 0xc4289841509da 0x1601981e909f6 0x1f7c3f38fc70fa9)) (q (w 0x111c31640478ee6 0x544408404f8a42 0x194a039c7771026 0x23148aa82c1218a) (w 0x203c8b6873c8117 0x214a061c77d0fba 0x175c3da40cb8956 0x25e2066c337169e))) (q (q (w 0x34637686b506b6 0xaec0688cf90281 0x7242a2844721ba 0x13e432682c5039e) (w 0x3a6276855309e6 0x73c0258ac70115 0x3a4066855309e6 0x65c00284ed0006)) (q (w 0x4e42ba84f9082a 0x172401881e90066 0xc409c85530c9a 0x6b407480cd00e6) (w 0x140cb841509e6 0xcc09c85750006 0x13ec276803103d2 0x22e0da895480e7))))) (q (q (q (q (w 0x19041d887ad1371 0x1934045804908f6 0x1cc0238513082a 0x15d43e484ed0006) (w 0x14018837d0272 0x13cc27d81e90066 0xcc07481dc8067 0x1427984f900e6)) (q (w 0x4e42ba84ed0006 0xc06184fb0062 0x13e400281390aea 0x1601884ed09f6) (w 0x38cc00288270061 0x1782002c4f909da 0x3d9c49f8289089e 0x1ed2018c00504c2))) (q (q (w 0x113c3fd82ad050a 0x177c2f080d70a2e 0x1d0416180310f96 0x5413090fd1026) (w 0x140ce8871037e 0x13cc42a84fb0f02 0x25f2019c4ed10de 0x1784142844f055a)) (q (w 0xcc2fc8ced0c8e 0xce2768005082a 0x105467681270c09 0x25d43f04047800a) (w 0x304c40982b505ba 0x178422090130c56 0x13ec00285f50f02 0x27f2024c4ed0066)))) (q (q (q (w 0x12413e86290a9e 0x13e442280330bea 0xae2019c00509da 0x1401984f90bea) (w 0xb6c5be8e328093 0x13b401980490572 0x4462024c00509f2 0x191c2f082850516)) (q (w 0x1ce002841519da 0x22e06a844901bd 0x1784220844f01b9 0x14045828f0502) (w 0x13e420181748117 0x13cc02484fb0066 0x5dc04540c389da 0x22e02484fb09da))) (q (q (w 0x1784061841d03f9 0xa24142827d00e6 0x13ec27981770116 0x1ce2768049000a) (w 0x25e416083231745 0x1074637408ba242 0xb4470a40c3800a 0x22e1e8808b1542)) (q (w 0x29f4072840d048d 0x194c04585e70582 0x1cc0d680490066 0x22e27684f3137a) (w 0x25e416088a922a9 0x22c32988c52242 0xaec0d684f309f2 0x752045c0730092)))))))) (q (q (q (q (q (q (q (w 0x25e428b83570df6 0x160c18682bb0a26 0x33b450886471722 0x13cc27c808b0bf2) (w 0x1cc0248005082a 0xd5c0fe804c8117 0x110431582b5050a 0x30c0d684fb0bc2)) (q (w 0x13cc04580050bea 0x3042208a7c809b 0xcc026827d0c56 0x26f400285f500e6) (w 0x13b4279808b008e 0x1d541918808809b 0x98c0fe40c1934e 0x13cc026830d0182))) (q (q (w 0x17d4061804709f6 0x2b0a026c0050116 0x236c538840d08be 0x1ce43ab881f012a) (w 0x1342fa87d71022 0x1cc0d6808b008e 0x124019800509e6 0x1362fc8e92808f)) (q (w 0x2312039c4030065 0x13e44298155128e 0x13402484fb09e6 0x98c1418415008e) (w 0x4ea045c00504fa 0x1cc04540c1822a 0x3a7c46980c880e7 0x1cc4aa89470c52)))) (q (q (q (w 0x13cc141826304fa 0x13427d804909da 0x1ce20a8005008e 0x1dd44aa8c331b31) (w 0x1e1a045c1450f1e 0x144c2068a9511a6 0x75c4aa8d051882 0x514045832f060a)) (q (w 0x22e3be877f0eee 0x4552061c0cb1085 0x122c747840d1316 0x448425586db0193) (w 0x13404588c50ca6 0x13b40198049082a 0x38427c84f309f6 0x11c002832f060e))) (q (q (w 0x40f470940cb80e6 0x336620840d048e 0x12ac06ad03d1c21 0x38406680c301e6) (w 0x11042fa8627060e 0x22c19780cb1882 0x11c20a804d00e6 0x13b400280330092)) (q (w 0x32e27c84f309f6 0x23140aa8fe30c55 0x1784220840310a6 0x134039808b033a) (w 0xcc0248047082a 0x13cc27d84ed000a 0x41ca066c0cb09f2 0x3b418a80c9124e))))) (q (q (q (q (w 0x231489089790c2a 0x22c06685e70bea 0x11c20a804d00e6 0x13b400280330092) (w 0x32c27c84f309f6 0x194c6198e108117 0x210c40888630ff2 0xcc27984f90116)) (q (w 0x14023804d0092 0x352024c0cb082a 0x194c2fa85e10882 0x13402480c300e6) (w 0xcc20a8005008e 0x492045c4f909e6 0x177c2f08517081a 0x22c25591210bea))) (q (q (w 0x13cc27c80cb0092 0x11c02684fb0066 0x11e0398415000a 0xab4142837b12c9) (w 0x140238261089e 0x1240bc80c08093 0x5427684fb09e6 0xa14143841d21fa)) (q (w 0x11c130844f055a 0x6da024c415000a 0xa242ef80310a2e 0xab4142804903fa) (w 0x140238261089e 0xc627984fb083a 0x30437686790a6d 0x23c0ee817919f2)))) (q (q (q (w 0x3f6c56782ad052e 0x2bb4144828f0bf2 0x43f4018827f0bc2 0xcc023801504c2) (w 0x13ec2768415000a 0x24ca002c4f909e6 0x1471740318482 0x11e25482388067)) (q (w 0x34a403b818b0bc9 0x2b041e68457093e 0x12600287510832 0x13603f807d120d) (w 0x1ce5608f6308ad 0x16ac1ce88c71415 0x26ec30c83548117 0x30639587270d6a))) (q (q (w 0x17ea061c0050bf9 0x13b489740c98b6a 0x1d8c3ad89288197 0x17c453540cd89b6) (w 0x1d74189880e81ab 0x3a60f0884a81bb 0x3424540842f14fd 0x1924108830500d2)) (q (w 0x14aa079c4ed066a 0x13b432780f3126a 0x13b482e86d9033e 0x2f2a079ca81033a) (w 0x182c23441159472 0x24a208dd12f1072 0x67c276811b022a 0x3ce07984c50db2)))))) (q (q (q (q (q (w 0x290c08980a91c15 0x3d2433784db098a 0x84435886491ca2 0x3d0c14c8c3f00f6) (w 0x13b419a80f30c9e 0x117c88e40a9802a 0xfe401e88fc81e7 0xaa08ac8af1182)) (q (w 0xa743f0411b945e 0x1a4c00a8da3044e 0x19c433a88131246 0x1d843c08b5f2032) (w 0x2ecc447412590e2 0x2d7c44b840b0dca 0x49e0928a1d1172 0x20cc21484090b11))) (q (q (w 0x102c668863703b2 0xc6425f89c505f2 0x19c44a1892301c6 0x287445c907116be) (w 0x9d2092c125024e 0x256406a869b050a 0x1dc49f40d5a05a 0x145c7f8412784d6)) (q (w 0x30c44768baa8273 0x16bc28b80050742 0x506002864e8277 0x336c51f41518b52) (w 0x55630787d682a7 0x290a0bac1ef0b19 0x5de47e80d31c6e 0x5d428c81ff1c82)))) (q (q (q (w 0x61c3b88ed5045e 0x55c40688150076 0x121c2e681550aa2 0x18a0aac4fb02ba) (w 0x6e4007880d02ee 0x72c18182851ba6 0x13ec0ab877104ce 0x8405c84bb0a32)) (q (w 0x182c40e417591d6 0x1b34409847102ef 0x20441dc83b70806 0x5e640b881b09f6) (w 0x182c40e829f1459 0x207c0bc892d0426 0x55c40a81971bae 0x2e425d881b09f6))) (q (q (w 0x5d44b680210f36 0xa8c7b4417591d6 0x5d405c88150616 0x13ec5958a2c82eb) (w 0x23ac0ba8c1112da 0x13ec56941758172 0x1c14267813e82f3 0x5ec2158a430112)) (q (w 0x25cc5b88ed301a6 0xbf40cb820f0f36 0x1ef4591826704ba 0xec0aa8811146e) (w 0x55c40d817902ea 0x205405c88eb0976 0x379a044c4fb101a 0x13cc860413f8b5e))))) (q (q (q (q (w 0x35607780d482ab 0xe5a0bac3271855 0x31ca0bccce91862 0x16d456f417b8b6a) (w 0xacc0e98f228303 0x5ea0c8c5250562 0x24f469f417b8a9e 0x1c27c8f13176a)) (q (w 0x5ec6428181037a 0x65e00390de82f7 0x40020d7c0bb1479 0x382456040c18182) (w 0x6de779857a836b 0x34ac79b87090611 0x6fe20c8005093e 0x183c0a8c15100c9))) (q (q (w 0x22344c38edc8393 0x39320e6c60d0392 0xa4c0e6897d0392 0x2b2c71941cd8c1a) (w 0x7662d48ee283ab 0x7767928f211261 0x45463d8c3118c1 0xac1d2800507e2)) (q (w 0x17120f4c5a903bf 0x2c454f41f18aba 0x164029818b083a 0x72471941f39322) (w 0x7340f9847103f7 0x26420fec60f00ca 0x11c40fd805d80ba 0x16d44b541fb839a)))) (q (q (q (w 0x7240fe81fb1c66 0x7ee14981cd08e2 0x2fbc1cb804508a9 0x16dc2bb4045800a) (w 0x8260b38ee483fb 0x2cd2106c4fb1c45 0x2dc0ad815d02c2 0x3bdc3d7416189f6)) (q (w 0x44420c1c17f0306 0x7d42d981b71ec2 0x13c40b48d1a836f 0x58602c8160841f) (w 0xab210aca7b1b45 0x9f449f421985ae 0x8761098f788437 0x22600a8de10111))) (q (q (w 0x8f47b38deb1ba5 0x5440a893911ba 0x87e2db81b90466 0x8cc7b3821d0609) (w 0x375210ec5b70372 0x99c40685b7008e 0x7d410f88190372 0x27ec3cd4047802a)) (q (w 0x332410e80770376 0x540fa8047127e 0x114c71740478b6e 0x40e412885bf1346) (w 0x8cc49f80150afa 0x16dc7b38ded0372 0x543cd89a5007a 0x4c201ec93f0166))))))) (q (q (q (q (q (q (w 0xf40fb880d0372 0x3b0a01ece1d002a 0x445c1198e6903a6 0x6ee2db81b9002a) (w 0x43a46e982171305 0x145c13081bb03a2 0x6e400a88150f9a 0x9644bb41bb807a)) (q (w 0x2f8c7698d291122 0x20343cf825f04fa 0xf42db81b9102a 0x74e00a80470376) (w 0x9dc0408a9f1ba9 0x8f46cb82731032 0x6e44d281d3033a 0x6ec1d48015007a))) (q (q (w 0x15845f141d3808e 0x74c0fb90e904be 0x6e400a88150752 0x11e0dd803d008e) (w 0x7ac3cf82d512ed 0x11c88b823304fa 0x6e440a803d0376 0xf600a87c30b6e)) (q (w 0x240c40784ed1b05 0x182c3128d4b08ae 0x64c694808112ee 0xec6b291170402) (w 0x6e44068293045a 0xf428c890100ca 0x11e00a87c30b6e 0x5440780871b05)))) (q (q (q (w 0xa4c30989031a96 0x1f0c0dc803d0a32 0xa0c13e8977002a 0x3aa4023823721d2) (w 0x14642db81b9102a 0x11e00a87c3007a 0x644755905f1cd5 0x79c17e83011e46)) (q (w 0x6e440a880d008e 0xf428c89010b6e 0x25da023c0150f86 0x313c0984087802a) (w 0x205440682cb21d2 0x11c7b38ad70372 0x1f0c2db803d0a32 0x3752023c087002a))) (q (q (w 0x240c059879b00aa 0x229c14980870c26 0x11c4d2803d0a32 0x203a043c0150f86) (w 0xc440c84051a96 0x21c69c893f04fa 0x205428c80470466 0xf43e185b70372)) (q (w 0x30c3cd403d802a 0x543e1805b00aa 0xcc01e4047807a 0xc2019c0150f86) (w 0xc67b3911704c2 0x11c40780331459 0x546cd4033802a 0x11c276889c808f))))) (q (q (q (q (w 0xa46948405101e 0x7440e789a31ece 0x203440c825101b6 0xcc11b89a50416) (w 0x543e185b70372 0x21e02183fa808f 0x23ac08d9135178d 0x203c2018813002a)) (q (w 0xfc01a8043010e 0xc4164828720a6 0x11c1208dd3102a 0xcc11b89a50416) (w 0x1f0c01e85b70372 0x374c1308131002a 0x8dc10580470482 0x6e44068033134a))) (q (q (w 0x5401e87c30b6e 0xce2da8d5c8063 0x1cec51c83bf1181 0x40ba01ac73d0e86) (w 0x3f1c398403d88e2 0x1ccc0cb8d750f92 0x1d1407e85fd0e6e 0x1cd2021c73f0e7a)) (q (w 0xf403280430c1a 0x13b446083c1077a 0x1cf4238874b1472 0xd601a87430e76) (w 0xd432785a91ca9 0xbfc324403589da 0x2f340458732807b 0x11e1d281148087)))) (q (q (q (w 0x2922043c92f03d1 0x10b40438b83137e 0x21e276850908aa 0x77c0328bf7205d) (w 0x142404383a11492 0xd42d484ed0e86 0x13140f440878e76 0x10a045c4ed0a12)) (q (w 0x131401585ab115e 0x1d0c0438b591252 0x10e01a84ed0e76 0x21c01a84ed1819) (w 0x13b45e5898c81b7 0xd4043873b0e86 0x18a01ac04301b6 0x10e8b0879118ee))) (q (q (w 0xd43a389871ca5 0x35458e8992806b 0xac26087f4810f 0x11a064c4ed0192) (w 0x4fc03240478b6a 0x46e699806481b7 0xf52098c1790091 0xd209fc4c509da)) (q (w 0x5c401a4179812a 0x6ee2f280648323 0x74e27684c51269 0x32420efc90700c9) (w 0x135c09f41e997de 0x7ae4c18064827f 0x192100c41900c9 0x1784032421d84c6)))))) (q (q (q (q (q (w 0x8a628b8064843f 0x1462115c8e700c9 0x176c032422d8b9a 0x8ce2ea8064845f) (w 0x108211ac5cd04e1 0x17c403242458b9a 0x92e20f8064848f 0x192126c41d00c9)) (q (w 0x9a4032424f8bb2 0x956136806484a3 0x19212cc26b00c9 0x29dc032425d945e) (w 0x986579806484bf 0x2db2131c4e700c9 0x17345c142658b9a 0x9ae5c7806484d3))) (q (q (w 0x192136cb8900c9 0x2424032426f9162 0x9ce2e68bca84e3 0x19213ac92f00c9) (w 0x319403242779872 0x9fe655806484fb 0x192140cce500c9 0x30040324283991e)) (q (w 0xa1e69b8064850b 0x2f8a146cd3500c9 0x3684032428f8b9a 0xa7668180648523) (w 0x192151c5cd1009 0x3ac403242a599fa 0xaa679c8064854f 0x192155cf3700c9)))) (q (q (q (w 0x2f4c03242b9954a 0xb167ed80648583 0x192163c5cd1911 0x3f3403242c99efe) (w 0xb76690806485a3 0x192172cfcf00c9 0x40b403242e7875e 0xbb6825806485d3)) (q (w 0x19217dd04d00c9 0x333403242fd892a 0xc06819806485ff 0x355a181c5cd1aa5) (w 0x2b6403243178b9a 0xc9e61780648637 0x213a197ceb900c9 0x17346e343338b9a))) (q (q (w 0xcee2e68d3e8673 0x19219fc93d00c9 0x17347544349a142 0xd3e7f880648697) (w 0x192037c5cd00dd 0x2214032402b8056 0xd5e20b806486ab 0x1921b0c75100c9)) (q (w 0x23dc03242998532 0xdae3fa806486cb 0x1921c2c76900c9 0x1e74032438994b6) (w 0xe768098064872b 0x1921d1c7d300c9 0x17341c143a9987e 0x3f607e80648707))))) (q (q (q (q (w 0x108a1d7c5cd1ee1 0x17340af43b18b9a 0xede25d806482bf 0x2ee21ddc6eb00c9) (w 0x173463a43bf8b9a 0xf4638e8064879f 0x10ba03dc07b00c9 0x17f403243d58b9a)) (q (w 0x3be077806487af 0x192026c04d00c9 0x1403240498092 0x30e0618064800b) (w 0x19203ac07500c9 0x4ec03241418282 0x5d60ba80648277 0x19209cc13900c9))) (q (q (w 0x11403241f383e6 0x35606a8064808b 0x1921ecca6500c9 0x6d40324127824e) (w 0x6fe0df8064836b 0x1921eeced700c9 0x173404b415582aa 0x22e0458064812f)) (q (w 0x192064c0c900c9 0x4c40324087810e 0x19655980648263 0x116a1efc6ff1005) (w 0x2fbc47e43e389f6 0xf9e00780170012 0x38b2122ca2b0489 0x80471243e989f6)))) (q (q (q (w 0x4bc145808c87d7 0x115c04180cf086e 0x351c12a82a5049a 0x1e52041c4fb0162) (w 0x1294565408d87d2 0x4be296876e819f 0x36e2145c57900dd 0x11c403742a59612)) (q (w 0x1f945f7806e87e3 0xe2c76443f38fb6 0xa7c121857887eb 0xfe6075814a8487) (w 0x54a1fdc07d043d 0x10263ed87e509e2 0x104e0b789d91781 0x4562da84ef0229))) (q (q (w 0x12242b486310c39 0x1b84381871b0fde 0x8cc0c78549169e 0x35943e085450a26) (w 0x1e543ea805b0042 0x1f8c206824d0c0e 0x16e2da87d90f26 0x1f7c02d883108b9)) (q (w 0x1dcc1da913b0782 0x312c0a988c10fce 0x28e478c846f1322 0x1f5c15d811508be) (w 0x13bc03783a50826 0x16e3f687db0fca 0xaec20488ab0ee5 0x2f04047846f0fae))))))))) (q (q (q (q (q (q (q (q (w 0x1f6c78c84ed08ba 0x1b141f741158fca 0x1ab404986cf05a6 0x1f041ad88ab031e) (w 0x1f8c3f383b91d5a 0x2b4c3ee87d90f26 0x14340b787d70576 0x3c64276805b0e6a)) (q (w 0x8043ef87e50fb6 0x1dca08ac3f1022a 0x45623781150812 0x54e3eb82bb13cd) (w 0x15bc3eb81d70655 0x1bcc3e08515031e 0x24c3ea86591d5a 0x237c070806d01d6))) (q (q (w 0x10243b98a69029a 0x1b3c3658679142e 0x1f643c987e307de 0x11bc27683f10e6a) (w 0x1f741dc81150732 0x23cc3ca40eb80b6 0x1f9c07587df050a 0x1f943ed8f1907e2)) (q (w 0x13b408a83ab0886 0xaa075c4ed15a6 0x153c5a8411580de 0x13b404b8aca8467) (w 0xcae3ed87e500de 0x1f941cf847119b9 0x4b21cfc4ef0fb6 0x102686e85c9039e)))) (q (q (q (w 0x1424209c4c70055 0x4b220ac4ed08e2 0x17fc66e81f10ab6 0x1f942ff805a83e3) (w 0x407202dc4ef0fb6 0x11cc288441789da 0x35f410b8ce08833 0x4540328a4d204a)) (q (w 0x1bd42ff894f0c9a 0x106466d847f0656 0x32f2032c7e50fb6 0x1943f4849300b6) (w 0x3ac08a851080cb 0x1bd4032849300b6 0x16c195841280cb 0x1940b680eb16b2))) (q (q (w 0x456195841501d7 0x13bc2d5847103e1 0x1f6c3f280eb022a 0x16a032c06502de) (w 0x1943f48cbd073e 0x19611481b680b7 0x192a075c4f308a9 0xb7c00840cd819a)) (q (w 0x353469e411585b2 0xb720dbc0070026 0xa1c08d834f00f2 0x30dc01e8a7283e3) (w 0x11c451c82610986 0xa0408d8201000a 0x12141738542807b 0x9d401e8281072a))))) (q (q (q (q (w 0xa7405580250fb6 0x1f940f8849f021e 0x85e100800508ba 0x85c3f78abf1765) (w 0x13dc3a980e10ee6 0x11740478e91093e 0x1f8422f8201000a 0x1f940f88275007a)) (q (w 0x2fbc1b542178fb6 0x80400287db14e6 0x225c24842818fca 0x117c28086e50216) (w 0x384087829d0552 0x7c410082610502 0xa1e13884a50fca 0x1bb451a86791ff9))) (q (q (w 0x1f841438501099a 0x1dcc154845f007a 0x1f6c087810b053a 0x1f940f88201000a) (w 0x9c2a14287894a 0xb7416880051466 0x6fa013c2010fca 0xa0401387950592)) (q (w 0x1f940f8811b04aa 0x384143402784e2 0xf46594027804e 0x43c14e82a9074e) (w 0x7c4013849f042e 0x80400287e50fb6 0x12145848cc4804f 0x2cac3f4403d89fe)))) (q (q (q (w 0x54c32441bf9516 0x1ab40df87ef1676 0x5243388897142e 0x2ac01e87e108e2) (w 0x1f9c1d5845d011e 0x30dc1de83c30fba 0x9c289838b0722 0x127c0708361076a)) (q (w 0x13dc3b980050552 0x270c541403d8402 0x55401381538452 0xf601e8201000a) (w 0x2d0a0dfca690fb9 0xfd210bc201000a 0x54c4e18c37054a 0x2dc24d805b0fc2))) (q (q (w 0xaa401e82170156 0x804013800902aa 0xef40df403d800a 0xe641d68435072e) (w 0x1dcc22e83d9043e 0x1e54082807700fa 0xed40708041007a 0x1f943ed8361093e)) (q (w 0x32fa01ec201000a 0xf43ed87e511fe 0x2c44ee41538fba 0xf2c16e818b011e) (w 0x1bb433c80270932 0x1f9447f87e10a02 0xf4252845f0fb6 0x1dca0dfc15502a6)))))) (q (q (q (q (q (w 0x232c0a5818b020a 0x5540df825d01c2 0x19e4013800507ee 0x23fc3f085010dda) (w 0x129422f87db0fca 0x54c2da8153007a 0x54c1008b0482a7 0x9e1148026837f)) (q (w 0x10043b981d90fd1 0x18dc39586791536 0x141ec808f094a 0x29243f081bf0fba) (w 0x1fbc26587530632 0x54c13a83a11282 0x7663ed803d0fca 0x94c0908ee30ee5))) (q (q (w 0x1f540ec85e7043e 0x1f8426587530402 0xe844a087ef1492 0xf43f2815304ea) (w 0xed432d403d8fb6 0x157c3b9879515fa 0x804013803d1dc6 0x23c13a83990552)) (q (w 0x1f74002815307b2 0x16a465d4027837e 0x9e0df87dd004e 0xf6116828b0fd1) (w 0xf2090c3f11969 0x1bc1f987e90b1e 0x16e465c403d8242 0x1f84717864f0fd2)))) (q (q (q (w 0xf41f887e119c6 0x48637b8010807b 0x7720a9c08f05e9 0x8f486e8ae10512) (w 0x13c423341bf8482 0x148c30582b883b3 0x11a434d423d8a52 0x8f61c9823d10fe)) (q (w 0xc5418980cd1101 0x149c294838f061a 0x24042d48248819b 0x14940cf819b0a46) (w 0x16140608cd68483 0xb3456987bf10e6 0x13c4891887f0c16 0x66c6e987ff019a))) (q (q (w 0x21dc11e819f0342 0x24043e48c4d0482 0x19a060c5230a4a 0x3b435088730b5e) (w 0x313415c87ff019a 0x14a4291887f0c16 0x216429385250726 0x148c48087c92246)) (q (w 0x3046e58dd30a4a 0x19e0d0819f0336 0x1a6a060c20703c9 0x19c4f591490902) (w 0x3362398b7280cf 0x19c294860b0555 0x19e891887f0a46 0x66e29385251679))))) (q (q (q (q (w 0x24120cfc0bb0675 0x66c6fa41a185ae 0x19e03388670337 0x1f94306912310fd) (w 0x66c4338067002a 0x45c263893480cf 0x13e41bd8046822f 0xec20cdc445008f)) (q (w 0x16e44cc423d856a 0x92627e869c8483 0x2c12129c4fd150d 0x2814547419b8336) (w 0x45406f428182d6 0x11b41e088c0850f 0x1c05e80130336 0x38ca0cdc067002a))) (q (q (w 0x5400380bd08e6 0x19c5cc428b8336 0x37c52b8114853b 0x5400380bd02d6) (w 0xa152c0670516 0x5ac52f42b989da 0xde01b82808593 0xeca099c1330941)) (q (w 0x4cc09e84cb2212 0xae40e88013006e 0xd8c0428011047e 0xde033816b018e) (w 0x4ce00a8bfd00dd 0xac09ec50b1c65 0x8fc15c80370266 0xd8c164801103a2)))) (q (q (q (w 0x31c145819b02d6 0x1c05e82a5010a 0x4f2008c067002a 0x38ca01bc16b0572) (w 0xa2c01b823f1eea 0x2f4063829d0336 0x541528135000e 0x4a414340118022)) (q (w 0xde033816b067a 0x37c15c812b0279 0x5ac16f8363047e 0x8ec08a8120810b) (w 0x31e033816b1b5e 0x31c15c850f1c65 0xdc042803902d6 0x66c1458011007e))) (q (q (w 0x4600a8007017a 0x245a01bc29d151d 0x45201fc16b05be 0x4401f80371336) (w 0x5400380bd02d6 0x2fbc733401180ce 0x19c1cb403780ce 0x2160338928807f)) (q (w 0x2502063c06708d9 0x19c51c40df80ce 0x4860338a9c822b 0x2fba005c0670015) (w 0x19c5b2412980ce 0x4ce03382768257 0x9fa09ac0670995 0x19c66e413d80ce))))))) (q (q (q (q (q (q (w 0x66e0338b7482d7 0x281a11dc0670f3d 0x19c750423f80ce 0x9fe0338f2284ef) (w 0x3d2a140c0671e7d 0x19c51a428780ce 0xa7603382dc8517 0x95a152c06705d9)) (q (w 0x19c62a425780ce 0xb260338dd68573 0x25c2166c0670691 0x19c1b542d180ce) (w 0xb760338a4885b3 0x18fa16fc0671e31 0x19c35d42e780ce 0xcf603390e885db))) (q (q (w 0x3c921a4c06706d1 0x19c0af434f80ce 0xd8e033870482bf 0x772022c0670089) (w 0x19c04341dd80ce 0x22e033808a810f 0x4c2064c0670191 0x19c04b413180ce)) (q (w 0x4fe033813e812f 0xf9a0f4c06703d1 0x19c0db436980ce 0x7c603381f0836f) (w 0x6fa1b5c06711fd 0xa1c340406780ce 0xd620dfc19d0596 0x1fcc5d6880b154e)))) (q (q (q (w 0x3842b781d703c2 0x1ab4545814b107e 0x1a544598a17128a 0xa1e1ba83710d22) (w 0x182c15882d51075 0xc2c66f83350476 0xa843ec83b70612 0x22621c7c1a5011e)) (q (w 0x2eb4405838f154e 0xe4e305883a871f 0xe5641080fd02f6 0x183415481331075) (w 0x1aac1ca87d90c1e 0x209408684f5021e 0xdcc1b68371091e 0x19c44c486671042))) (q (q (w 0x238c3f980e10296 0x1fcc113838f050e 0xa1c11281d711c6 0x1f6430583b6871f) (w 0x23c15080e10002 0x1c2c0a6814b0b7a 0x2a2c381872d0cf2 0x1fcc1c7883f0b0a)) (q (w 0xdc414388e3044e 0xa1e1c0837f06ea 0x2082023c0471609 0x10e409842a18806) (w 0x9b45cb82ab007e 0x12ac56e41318452 0xdfe1f7882084db 0x20821c0c4031051))))) (q (q (q (q (w 0x1014419438f8802 0xa1c3bc43958392 0xe5e2008828850f 0x7341cfc471008d) (w 0xe561ca8821074f 0x20a40e4840b1065 0xd3c76d4395872a 0xbf41728e01023e)) (q (w 0x8a42db806503ea 0x47e303877880cb 0x11c0fac02b1595 0x199c41042e588e2) (w 0x38443683bd0ef2 0x4541b58a7306c2 0x1f6410084eb06da 0x12447942fd872a))) (q (q (w 0x1d241d086ab05ba 0x8045cd82fd04ea 0x13ac1ca87d906da 0xbf632d87788093) (w 0x2082095c4c90255 0x1241cb43ad990a 0x9721d8c833075a 0xec42d583cb1196)) (q (w 0x1241c043b3800a 0x4c21c0c3b31042 0xa82098c3b106da 0x20a41ca87d9035e) (w 0x33ba0d7c2010092 0x16a41e9845d186e 0x1aac06180b3064e 0x1f641b08131035e)))) (q (q (q (w 0x80400283b1072a 0x2ec43ac41318702 0x43407d845f0fe6 0x54405827d059a) (w 0x12441483950fb2 0x4420d7c4a5000a 0xa74131828b099e 0x1f643558a330176)) (q (w 0xe041008005072a 0x44609881af0262 0x8c0148d2d02b5 0xf6422e886d01ee) (w 0x80408880b9053a 0xe543ec8015000a 0x2f8409440298092 0x7d2024c24701aa))) (q (q (w 0x20cc1cb802907da 0x1f6432680fd02a2 0x2e417e40d5872a 0x35606a814081ef) (w 0x283c5458229105d 0xc04070848f0dba 0xdcc1ba8371076e 0x1f6412881511066)) (q (w 0x209441f80d5072a 0x19ec3bc40d58052 0x23c05d80b90776 0x1f6400a880b01aa) (w 0xdbc07b40d5872a 0x23c1ca87d906e2 0x208427c80fc81ef 0x3de07b83950fb2)))))) (q (q (q (q (q (w 0x44613185390281 0x1aac1a783350531 0x6f4088807505f6 0x94415681cb01aa) (w 0xe543ec80f704c6 0x14e029811e81ab 0x14c07bc9911041 0xa4412837306e2)) (q (w 0x14e41080d50fe6 0x4461b983710c0d 0x3543f98029104a 0x1641eb86aa8053) (w 0xe543ec80290ef2 0x3dc02980051042 0xa60a88833080a 0x1b3a029c45f04d9))) (q (q (w 0x2cac41940d585ea 0x20a441084fb0802 0x423c04086aa81ef 0x20ec07b817b153e) (w 0x1f6405c80290c16 0x271c3e24081872a 0xad400a880b127e 0x2e415981a5055a)) (q (w 0x20604083950fb2 0x3de04081110ef1 0x3dc41283c91181 0x48424f40f78fe6) (w 0xae409a83cd0786 0x2094279875917ce 0x181c41d80e101c6 0x196c305808f14d2)))) (q (q (q (w 0xdbc3f980f71042 0xa41b9836d06e2 0xfba07bc0810ef2 0x202c1b8836f01aa) (w 0x3561ca87d9002a 0xd141a74111875a 0x6cc4e78759107e 0x31e425684ab1c1e)) (q (w 0x3c60882671eca 0xcec22f83cf15ba 0xdb41b88047153e 0x1f64414802906e6) (w 0x3544108825072a 0x246206ac0f70222 0x16bc04083a509f2 0xdc41b7865a81ef))) (q (q (w 0x1aaa088c0810ef2 0x1f6405d80b301ee 0x4444108221072a 0xa1a06ac0d5011e) (w 0x31c41c940f78102 0x8b441780f71066 0x24c2088c0d50052 0x20ec34b88331a2e)) (q (w 0xfbc30586cf01ee 0x20bc11681111042 0xa41b8836f01aa 0xe941c7883281ab) (w 0x20a4305883b1262 0x159411681fd0372 0x1f141ca87d90052 0x2e9c69c40f781aa))))) (q (q (q (q (w 0xe543ec80810ef2 0x1f6400a880b17d6 0x20606a87c5072a 0x202088cf131845) (w 0xdfa040c6b50cf2 0xdbc0fb89a500aa 0x1561ca87d906e2 0x352c02381110065)) (q (w 0x20ec02a837f0372 0xdc41b786cf0c16 0x1f141ca87d90052 0x20407b882f01aa) (w 0x5417a880a8067 0x23c02ac3950fb2 0xdbc1f786cf0cb6 0x2e402a408186e2))) (q (q (w 0xfbc36780810ef2 0xe543ec837106de 0x2062778d5480ab 0x208402384710725) (w 0x1f14019802900aa 0xa601984ed1d5a 0x1422019c5af0281 0xe8401f40558056)) (q (w 0xa40488f3a81ab 0x126015804881ef 0x4462ab82d5075d 0x2612005c1b10015) (w 0x24c3288655063e 0x24e01482bf057a 0x32ba01fc411007d 0x3ffc3e4411f8216)))) (q (q (q (w 0x4c605982048243 0x4f20a0c61f0521 0x36c0de814115f2 0x2ed41d5813b04de) (w 0x4ee1148005000e 0x1d1a09ec2a5111d 0x6fc005414188f2 0x36e1d580da8017)) (q (w 0x8a42c9826b036d 0x1962d7806503d6 0x9609d802501b5 0xcdc40c90cd1135) (w 0x19da06dc30d065a 0x1fa406d813b85d2 0x1e24055874706aa 0x7c7e4802b016e))) (q (q (w 0x122206dc0050756 0x12ac33f911d084a 0xe6c43586c307fa 0x1b9433b83ef1596) (w 0x19d444b8989122a 0x36c447856b0ce2 0x3f24426802b0772 0x21d4047801f016e)) (q (w 0xd5400d800510ba 0xa401288830756 0x2d3c46a8adc8037 0x19dc22f885d048e) (w 0x2ed41aa8053111e 0x1400d845d081a 0x220c42e83b90756 0x961f6802b004a)))))))) (q (q (q (q (q (q (w 0x21ac029c4710ced 0x6c5da8355004a 0x2a1c426401b800a 0x2a1a00dc0050036) (w 0xe9463e4025800a 0x8a40208d6281b7 0x1060fc85af05fe 0x56e086810f0dc5)) (q (w 0x52c44b86ad07c9 0x8fa0d7c78906a6 0x1bb42808cf72056 0x5440c83df0e32) (w 0x38400b80950fd2 0x1e2407d810d00fe 0xb9c67b41b1820a 0x225c3728501094a))) (q (q (w 0x31e442681b10292 0x115c536839908be 0x1fc03b80e108ba 0x4143c480fb09e6) (w 0xed44f9856e8363 0x49c1b085130f92 0x220c30586770636 0x29fc08a888d15d6)) (q (w 0x29b40d8886b05ba 0x1fc00b84f308ae 0x4148968671142e 0x226a093c0fb021a) (w 0x1fa20d8c81907be 0x29ec17c41b78c1e 0x1e24070813913e6 0x4341ef87671006)))) (q (q (q (w 0x6fe3e480fb020a 0x13cc093814108ad 0x6fc03f80771f42 0x223c0268676824f) (w 0x1f244f9814f0632 0x1e2430781391dfa 0x3ec3b3810d1006 0x4e600a87e9020a)) (q (w 0x13475681250f91 0x200c30780150cee 0x1fa408280fb021a 0xf62026c139002a) (w 0x6c43a3867708f2 0x49c49f81b70fd2 0x1f403b80e1009a 0x41407d8789021a))) (q (q (w 0x224c13b404d89e6 0x3c03ec7e90836 0xda41e940fb809a 0x7c412e8a730452) (w 0x183c33b824b09e6 0x13400780fb0526 0x3c307807c81f7 0x8c43de407d809a)) (q (w 0xfac5398368820b 0x8a4082867709e6 0x1f4115824b0376 0x13400780170012) (w 0x1f60fd8384809b 0x1d9a026c04d01f5 0x58c71940fba032 0x183c23c8384820b))))) (q (q (q (q (w 0xf7a086c7e9039a 0x117c06989670ee2 0x26c02688d51032 0x322c04e816510d6) (w 0x38cc08682091f06 0x1a9204dc10d0412 0x206440188d51cf2 0x21aa069c01507be)) (q (w 0x453407880d3019a 0x13404d80e100fe 0x26e086809d0012 0x1f63f4860f00f9) (w 0x26a04ec1b907b9 0x2354280409b9cbe 0x8341298104819b 0x407c27d86fc81a7))) (q (q (w 0x1d9c42e886b019a 0x4dc03188ea819b 0x3c004845700fe 0x1ba406684f104a6) (w 0xbcc1ef88bf0dbe 0x1d9c00a881901ce 0x13406980af10ba 0x220c66b87c881e3)) (q (w 0x3e841618033013a 0x3340788471111a 0xf7c45f86df0dd2 0x5440c80e705e6) (w 0x2bc42e87470ece 0x1f4026809b01a6 0x40c307808280fb 0x222041c07d1006)))) (q (q (q (w 0x1fa43b88ed522a6 0x2445287c90106 0x115a03ec07d1006 0x20e050824d08e6) (w 0x5c04dc2df0a19 0x1ec327409d8a1e 0x2ad4144821e80f7 0xacc0e58a43049a)) (q (w 0x96400a808f055a 0x1f45928788815f 0x223c26d80ee819b 0x2ad440188d9019a) (w 0x13416582d500f6 0x5bc40c807d0f12 0x5e445540cd813a 0x1e2406687e901a7))) (q (q (w 0x5bc40c816d00fa 0x22aa066c2b5013a 0xbac03e8789015e 0x20640b682b5019a) (w 0x233a057c09d02de 0x1d1c44680cd8586 0x13403e878911b2 0xc3418a813c81df)) (q (w 0x200c46c80ef1146 0x1f43c4804d002e 0x2740b7881902da 0x8c409040af815e) (w 0x2bc07c83a90712 0x2be04e816f1032 0x5bc40c916b0e8d 0x5b405787e902f2)))))) (q (q (q (w 0x27603e8789013a 0xc3418a83651005 0x5440c80170012 0x276276809c815f) (w 0x217403e900b0f11 0x5440c8803009a 0x3b548a9877081df 0x206407782310f92)) (q (w 0x3e477d40ef802a 0x3c600780170012 0xad407cc8cf0f11 0x1e2446c80151032) (w 0x2232082c04d00fa 0x3e404082c303aa 0x240828d3900be 0x1e2446c80151032))) (q (q (w 0x224c3a3804d00fa 0x223c07884db001e 0x223c276901d01de 0x17e04e81b701de) (w 0x13b428784ed0135 0x26e2398b588103 0x1343c490cd035d 0x1fa403e80151032)) (q (w 0x3e8204ec05f0c1e 0x9cc04240ef88e2 0x274276804d002e 0x3bc0b9850b013b) (w 0x1fa400a805f00fa 0x77c4ed0c1e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,4427691501835755372583),(1,123160269013145),(2,1826930),(5,1121499123834781831),(8,7121154867514808877195),(10,1581239),(12,1053922586415644778),(13,8855419042912749371504),(18,1695858),(19,120408737988662),(20,67),(21,121510666289266),(24,12281446446),(25,1925234),(26,15100739608),(27,5050869700162841319553419822956690),(30,119309226369078),(31,986404330562715842),(32,9298240006265349693554),(33,67103352806306161110409354),(34,9187424416792713904242),(35,1769679),(36,76473745654661373446602866),(37,8264961083723387248671),(38,131956093378672),(39,9187523506428802621609),(41,1080987620191158384),(42,8302034752147839107186),(45,123707273224246),(46,13892968607),(47,1080987616164339824),(48,113260302065807),(50,626470204098391284690214543474),(51,1121528812863365295),(52,1121499123834839191),(55,16644489331),(57,67103352927894555291893790),(58,124257364500594),(61,999901933895573618),(62,131952066846832),(64,123708078555293),(65,1013431972217905266),(66,1139534415615557826),(67,9335174021313803599986),(68,842273746303631424),(69,9335137992516784636018),(70,716152614362857526),(73,1115125742813633438389903612964277105285283850),(75,8302034753795629752435),(76,16712081581),(77,15101296793),(78,72543851207125194551222384),(81,932333094467477639),(84,1139534413333717165),(87,594266533006169638253473169469),(96,10994750418568285085706),(97,113811735601266),(99,119310703411353),(100,8302030247447894253682),(101,15101264067),(102,544971291120320537),(103,16711950429),(104,1589907020790022200),(105,8301719416050544992287),(106,116561924382914),(107,4612095881731566403615),(108,123314123386405014953541657),(109,9150666055327558607055),(110,7600923335263932358715),(111,1139532216458084546),(116,8634004010904221769771),(117,120411020476614),(119,8855450548869492793456),(121,1585386374235431003),(123,15089589791725851959306),(124,8855148785698723004442),(125,8855139778499468288031),(126,999901933895303246),(127,10551947467966604615705),(132,1013430326440222859),(136,9298280510074224189555),(138,123709622419650),(139,68010268694087151379529883),(140,16711950531),(141,124259512238194),(143,8191340759860443725959),(145,1004403328727646255),(148,136903761952962),(149,5132066196407619976145230966096066),(150,75264192533143952200892568),(151,37782326473739374294351901),(152,120410416275603),(153,9335174018015335825522),(154,995415927595483293),(155,55314813283370765346365466),(157,76473413518675960214208624),(159,9335124486666309050575),(162,9298167939323516395550),(168,1974386),(169,1950159248327827479),(170,120406120915058),(172,1013416029702013070),(173,8855423546513719083120),(175,626472621581239766905513001075),(176,8043712767375585828999),(181,8302034751047253639325),(186,869297544567668850),(187,136352327688256),(189,136903090692231),(192,124258706972807),(193,1630431714076123171),(194,873790146729820294),(195,873792345753075846),(196,873796743799586950),(197,124804368777350),(199,130869909619371662761017375),(200,123708011454488),(201,873793445264703622),(202,873797843311214726),(203,8634008573885799587975),(205,1139532215182966941),(207,981898530502271091),(208,136904768413849),(209,16107962447),(211,76171514118675878886400139),(212,1139547609419407541),(213,1324087979945549830),(214,1826846),(218,76171477238717773614473330),(227,911160140858078901958682705954),(228,1974327),(230,2031671),(233,139103322202307),(234,136905305587918),(236,1013412731167154326),(237,623994323983066660774780043376),(238,1121528810447405224),(239,1139547609016713330),(242,10994736881380184383498),(244,9335174009767455031477),(248,1017933924792713330),(249,124808462590066),(250,1121520016904798322),(253,14563926071),(254,124258102993071),(255,1053937981860438154),(256,14698569842),(263,68009235559321585109426330),(266,562982392370028573),(267,120406590677106),(268,1121496924475826326),(269,833266548525621398),(270,102816485367922),(276,15772442738),(277,7158178972145177116786),(278,15705333875),(279,124808731189362),(281,1121524414145806390),(282,819754100241612915),(285,98968060395688),(286,9187460449434399039545),(288,999912930018713739),(289,1121528813534585014),(290,8302034752147503071347),(291,139104933027954),(292,932347937941610635),(294,14161174642),(295,134704335839346),(296,102816619585650),(298,102816350888050),(299,9187491980682326179997),(300,100617327632498),(301,36272091640008663909163026),(303,1017928977057505394),(304,9298276030116244635762),(305,842273746773524594),(306,9335169523761758765171),(308,8191336272207292186739),(312,124259646742642),(313,999918978540839027),(314,120411020378226),(317,8634058098081557733406),(318,999917876814176370),(319,842273747646120104),(320,6899906535768945041562),(321,986407079543119986),(322,8191345281052122964082),(326,124259512262770),(327,6863013045421294633075),(330,16711950496),(331,58639839069355527435075730),(332,846779546564911218),(333,1121515066753458342),(334,120406859235442),(335,16712081584),(337,9298280537015010918515),(339,9298276030114096889970),(340,120411019862130),(341,134155586986098),(349,1116998272919207993),(352,842274297670320242),(354,138555109695602),(355,626472622134709627167352127603),(356,9334894775043940892811),(359,950309554120777759),(360,842272097640358027),(361,15238852613418722279455),(364,986407079878688882),(366,1013431426891710658),(368,139104932995265),(370,136904298938482),(372,1139547609687883890),(374,9334894775043940933771),(375,15100805273),(385,1117024664151515251),(395,136353267212366),(402,2515266397298923014271456770277404),(405,1013409982253522998),(407,139102516559986),(409,9335169526510470668403),(412,7785363769252576936051),(414,98967926169768),(415,72543555996151479748706418),(420,136901748514985),(421,8781668094868395991155),(422,9150422813657874776121),(423,98967590600871),(427,70730351792736862601855090),(431,783685165141942303),(433,75263823580254677375574151),(437,1013431426891849922),(449,71031291804385585078034547),(462,1121515067424546930),(463,16711950543),(465,1121523863517569138),(467,15101190199),(475,842273745968218226),(477,6936818045460558168178),(479,6899902032168378056819),(483,123159127662671),(487,981904029939548275),(488,8191340754913178337394),(490,1103501769634365555),(491,999912929011851378),(495,8855301948774091194429),(497,118760544657558),(500,824246152782233734),(501,70730351788226112188924018),(504,123709622239347),(508,157236269932555),(509,1098993768202395762),(516,616566986126446291266978627736),(519,1522279351851835410),(523,139103321694361),(564,123709622419576),(589,549711876443407409131537268882),(618,100954161428872561898938438),(622,136353267761265),(625,8191340764260302307484),(628,136355549659318),(635,990912328639144095),(650,23757471843),(667,10552519497145680912406),(678,197920146923559),(684,207),(687,70730351788226114403623059),(700,1121528813534494894),(709,7383693401798483610300883088785451),(711,136905372819661),(720,9335174029561348718773),(721,122060287451271),(723,10552546536335765930043),(728,8265145753304180457519),(736,4206308057702352912402),(741,8633913996085943459883),(745,940939013525403965817992208413),(758,1139547607406141609),(759,136904298455193),(768,136355548889143),(772,1135043461982617780),(778,136351925583930),(781,16712081603),(809,136354073067610),(811,14942159955973048975366),(813,355825057190371350),(816,3547451),(820,3449113),(827,136355549462640),(828,3547423),(829,103908211154966),(832,1121499123901980838),(833,932332544376094855),(834,11031603344631304355874),(837,3285347),(839,557140121030885110659537952794),(841,3481903),(843,3547439),(852,1139531116543754394),(855,1843375),(859,3285357),(862,10552465438556990169166),(864,75263860392666485421891753),(881,1080944184179867760),(884,3514721),(888,1116972981198831736),(952,102816686727315),(962,136904365695145),(968,8191178609932020826246),(972,25841342079002),(977,927821796849270862),(979,1117015860944183375),(981,1008886590141939808),(984,136904768463029),(986,8633923006042299809964),(987,4612194984015260295197),(988,977349845126225949),(990,8633918497494601515146),(995,8265123215508995563547),(996,1425454),(1043,16174817449),(1046,1053958323832209555),(1051,9335133469124001595504),(1056,1134987379708313724),(1060,101167351988383),(1071,8855279414832968810608),(1078,986388934379659398),(1093,594269556427689982676060930160),(1099,3383583),(1100,35738154688534),(1101,2398346975798534291481),(1106,1433759),(1109,35737886253078),(1113,3383599),(1115,23689682966),(1116,131951999328286),(1118,932332544376094859),(1120,1695946),(1122,136353267761230),(1127,35737886253082),(1128,136354475212913),(1135,157236270161951),(1136,1080956830509563958),(1141,100615985512590),(1143,1135043461982617785),(1145,8634076146574324023435),(1148,292766965087682586),(1157,1013431975439237273),(1158,9298240005716868702286),(1159,9298240005718076661856),(1160,123709957603481),(1161,824254400059138182),(1166,3383643),(1167,1441288232415461441),(1169,3416379),(1176,136905372745894),(1178,122060556427459),(1183,100617260753046),(1185,3416445),(1189,911200040096166714914433204321),(1193,15973752991),(1194,136351656951838),(1195,1013412731167121555),(1200,1139516821147631770),(1205,1071980970021142702),(1212,136352328237120),(1214,136354475720800),(1218,35738154819622),(1219,1843407),(1220,3416411),(1224,1695886),(1239,25841073643542),(1251,35737886384166),(1252,130856783569091),(1253,4612208495362153349176),(1255,102816753819802),(1263,35738154819626),(1266,175930249584699),(1271,9150639005139001606187),(1273,8855491099955487432747),(1284,131956429406286),(1288,139104060407989),(1295,122060489121946),(1296,4206308054953573842962),(1297,1013416029702013078),(1299,136354475917432),(1302,131954280882240),(1305,122059884912775),(1310,115462613680263),(1312,104576031414278396255133725),(1313,1116998273120706712),(1319,4612167953620597465117),(1328,139104060407869),(1329,128657491878092),(1334,122059885191318),(1336,3579078226246335963158),(1337,999919527894032538),(1338,6973675491067398676618),(1343,1121520017173266582),(1345,70730351792736862400528588),(1347,1818831),(1359,14094557334),(1361,3579082731499056414746),(1364,132506319249577),(1366,123323420671525002857349186),(1370,1080962878159519856),(1371,15772401871),(1381,16711950556),(1384,116010826260627),(1392,136905574195416),(1400,614085967522756282893936935095),(1406,8191340772507713495179),(1407,869297544366366874),(1418,123617277192009961460531234),(1421,104576695564619044209549341),(1424,14496817287),(1429,1974494),(1439,136904298946765),(1441,122059884773511),(1443,4612208486017445355549),(1448,131955221250102),(1452,15101296856),(1474,16175087817),(1485,122059885043847),(1486,106394622792125097779667036),(1495,436899747295649814),(1497,1585335794821431325),(1507,15101296800),(1514,3394610782210705539094),(1529,122060287697031),(1533,131951999180830),(1535,9187478466584238284953),(1539,75264192578196443430985902),(1544,842273746773524627),(1546,842273747780214938),(1562,1288059732078313497),(1563,1067475172176052429),(1572,6715326495144419672203),(1573,1058467972115964102),(1582,19194404895),(1597,128657693294799),(1598,9150666055327558607046),(1602,1794255),(1609,1139547609687883957),(1613,136903694753961),(1624,113261912268854),(1630,113261912399926),(1633,131956429209654),(1657,6899902026121131114550),(1672,157236269932573),(1673,131956429013022),(1675,20268245039),(1681,9298023808193931870364),(1684,873796744135131270),(1687,123159127662688),(1692,101167352111254),(1694,8781668101465398689926),(1699,102815075917971),(1701,15168299174),(1703,1017927327454445702),(1709,1630414672719790122),(1716,123157785485370),(1717,4612208489316584456252),(1718,35737886384170),(1721,1121520017172856985),(1723,1139531665762648237),(1727,1080987069697228864),(1728,131956428636239),(1731,292764765795901465),(1732,1058469622188712090),(1733,1080987069697146934),(1735,7600896314770914394139),(1737,1080950778497720350),(1740,1080987069696950302),(1742,131956429291584),(1750,986391134678106271),(1756,1080977172481187894),(1768,131955221053470),(1769,864790096045736000),(1770,113262583488576),(1773,123158187860032),(1775,123159128309824),(1785,123159128260666),(1789,136355548954703),(1798,1080944184179867727),(1801,1080983771161567322),(1817,16107962574),(1819,1121520565922242707),(1831,8191201148272062488715),(1838,131956026753114),(1841,1121528811319795872),(1843,67103352927907749632868498),(1855,579423948580465087757011222722),(1866,131957033476281),(1878,1818799),(1890,103916131229846),(1898,102816619479187),(1903,123159127662670),(1905,15973703839),(1915,13355924648408021327914),(1929,124806851911818),(1946,15101190319),(1975,101167352037511),(1991,14966014030),(1992,927840490828922958),(1993,8265123242997524987979),(2000,136355548913776),(2002,123157517066336),(2006,8302034753247350628511),(2008,1008905284121591904),(2015,136354475171936),(2018,74961665957367710313808022),(2019,481935191867514911),(2044,6863017558368784269427),(2047,103915324973103),(2054,856725236946700783730016108570),(2060,35738087579677),(2068,139103321710749),(2072,4612231007314721120316),(2081,83017490464799),(2087,103908211286058),(2091,20268302374),(2097,1080977173152276544),(2111,25841342078998),(2117,190771374579741),(2118,1121524412534620214),(2119,13892837515),(2130,9335061411529963667552),(2132,8892402627795620307104),(2135,842270997188452399),(2140,8302034719708286206094),(2143,131955221332032),(2145,131955220676705),(2146,3948040130970779901981),(2148,9298239962829606625341),(2149,35737819275295),(2150,8855419025868774957083),(2154,136354475212879),(2155,8043708243427744768027),(2162,104576031436796394391986205),(2165,8191345281055344517259),(2179,9335174003719334912054),(2182,7158178974346951868550),(2183,9150666048727602815144),(2187,101167352119471),(2190,1585335794821455960),(2192,138555109589116),(2199,14899937475),(2200,614076899472173896322188918918),(2214,8855279415932480438384),(2217,101716033282095),(2224,122060287369351)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577122 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x3bc239809d0a11 0x5c46b9409d89da 0x13b404e808281df 0x213458d888e8107) (w 0xcc02380871106 0x19c44c4867708e2 0x217400a87e901fe 0x162c77b40f18e8e)) (q (w 0xfe407b40ff8772 0x3fc38186790292 0x1b5434586b70a2a 0x12c4259840f0da6) (w 0x1ac58d8a41091e 0x1e2486687670f66 0xee403e805f0e8e 0x217404e80331106))) (q (q (w 0x2174845884d009a 0x17c02687890ece 0x4ea07bc08300fa 0x226c18690c9027e) (w 0x16d440c90cd0fd2 0x1407b83d70066 0x5c041874701e2 0x1f43c4805f0ece)) (q (w 0x432202fc09d009a 0x5440c888f015e 0x27c12c82ac8107 0x5407c8818813f) (w 0x27e04f82b500fa 0x109c330825b05ed 0x44746b58aa30dda 0x77c44780830956)))) (q (q (q (w 0x1ac309807b1006 0x964149804d10ba 0x117c126805f10d6 0x40c203dc00504fa) (w 0x3f14197888f0106 0x934059807b111a 0x964026885d000a 0x17c43580151032)) (q (w 0x20e33b807b813e 0x123204fc0a108ad 0x19c4510898907b6 0x118c255814917aa) (w 0x2840ef8747111e 0x117c22b808f00f2 0x1e2442e887500d6 0x1402f886b00fa))) (q (q (w 0x1ae041804d049a 0xc341a0889b1031 0x4474252888f05d2 0x225c3b386e50a02) (w 0x1e604a814914e2 0x1e43a38479013d 0x14126808300d6 0x13442e807b0fd2)) (q (w 0x17c435807d0f12 0x1e6014865680d7 0x36203dc029031d 0xa4169407d8052) (w 0xa60148aac8107 0x1432785b52185 0x14c41278454813f 0x2be002862d0c56))))) (q (q (q (q (w 0x2f443581691c9d 0x116c00d8d29013e 0x954002883504ea 0x87464d823b0652) (w 0xc248a68e6681b3 0x64c31381ed049e 0xca406c83ab0a62 0x20d43278c9b0476)) (q (w 0x36612a821d000a 0x453441a820f1b01 0x11c407780d881ef 0x2bf206cc015000a) (w 0x27c43540ef878a 0x19206cc0d901f3 0x10600a804103f2 0x19600a80d90ced))) (q (q (w 0x21ac53880ef10b9 0x117c23980c7088a 0x4332063c08f106a 0x13403580d995fe) (w 0x20d4371822b00ee 0x326c057888a80ef 0x19dc327839d05c6 0x2f40088767018e)) (q (w 0x1e2403b8015001e 0x11c46c04011800a 0x3dc1948ab51936 0x19dc32785b5109a) (w 0x45340ba8015000a 0x56c14e40118022 0x140c8891080ef 0x38406c40af817e)))) (q (q (q (w 0x20d4371822b00d6 0x31e0328afe817f 0x258401d899103b5 0x10406380650616) (w 0x4403b8143017e 0x1e2451180f88083 0x21aa020c0110082 0x1d9c41a809f01e2)) (q (w 0x2bc0d140658f12 0xe44c8884d00ca 0x217c8a6806b0226 0x4403b804101c2) (w 0x14a01cc2170023 0x10600882a9002a 0x2ecc44781330c01 0x225c372804110d6))) (q (q (w 0x117c01c808f028e 0x20d43b381130552 0x2400380150fd2 0xe60a180e10022) (w 0x4401c81010035 0x1e24085801a8073 0x4201cc0110072 0xdc33b40418036)) (q (w 0xa7453980ab016e 0x2401c80410402 0x1441a80150022 0x23c2528bae8023) (w 0x804002829d093e 0x140201bc2a908be 0x19a437280c5023a 0x226c61a8673112e)))))) (q (q (q (q (q (w 0xaca01cc2b7012a 0x430a020c2510176 0xe43a380ab147a 0xdc07081010ece) (w 0x117c43580111032 0x28cc02087e90552 0x1e2201bc0050402 0x140aa8037023e)) (q (w 0x128c1e590c2806f 0x21ac01b815b0dc6 0xde0268201000a 0xa0c1cc865b1099) (w 0xed41b582dd01d6 0x1441a84a3093e 0x14a01cc201006e 0xe40ad82a90176))) (q (q (w 0x32201cc08f006e 0x13dc3718a7306d6 0xe43c480b7229a 0x1341008005106a) (w 0x2d0c03b4037806e 0xde0028201006e 0xab44708ec505e1 0x183412882b30532)) (q (w 0x1b8c44680110cee 0x11c402f80370036 0xdc02a401b88e6 0x6c02380050036) (w 0x7d46c0401b81f2 0xdc012884d0cee 0xeec33d8788804b 0x23c01280bb0172)))) (q (q (q (w 0x4600888190036 0x16c200dc4ed14fd 0x13c47d64025802a 0xe62768096806f) (w 0x57a020c0152261 0x13cc1e8405383a6 0x19627983ea80ab 0x127a035c3cb1181)) (q (w 0x1d40f840778402 0x2560d2905680eb 0x42e204bc4730179 0x45c50f409f89e2) (w 0x134427140ab89d6 0x137c0f440af926a 0x13a05dc3431926 0xc22027c1cf03a2))) (q (q (w 0x8b205ec20b0426 0x111c094853f0b1e 0x186c002864d00ce 0x34e2033c29f0a9e) (w 0x19c18b40bf8436 0x3b7a033c4f9000a 0x19c42684ed09f2 0x2ec7fc406789f2)) (q (w 0x69406e8853056a 0x89c1ac89e506b6 0x19d444b86930d5a 0x1f7400a812311be) (w 0x143fb860f062e 0x21147c78823035a 0x13e427680670f92 0x18bc04983248177))))) (q (q (q (q (w 0xb40d380910406 0x1e8c14b89af04fe 0x1dc40d281bd0366 0xad415e82bf0d02) (w 0x6b41ac835b061a 0x1cf43d088471046 0x48c05d82f30006 0x13e442280670f92)) (q (w 0xb54140400389da 0x3840d281d70d02 0x52c35e8227044a 0xc35688971166) (w 0x13e47c781ad09f6 0xc5c05d80670f92 0x1f72001c4f9000a 0x13e400280030c1e))) (q (q (w 0x19e224829a8007 0x100c00140919ff2 0x4441a485ec8007 0x1fa484684088127) (w 0x34e434080908177 0xac2048c0050372 0x1354709406780ce 0xad4048886e818b)) (q (w 0x3b4467860b018f 0x183c3f080151026 0x140d688550ff6 0x326276800309e6) (w 0x69415a80671ff1 0x544098227119e 0x19d4349860f0fc2 0x1f24305886f0b4e)))) (q (q (q (w 0x21543fd80ed0192 0x13ec2798005035a 0xa02033c4ed0006 0x151a064cfb103ce) (w 0x1eac11681bd0756 0x3ec414082d103de 0x182c133886f0126 0x204c002864d215e)) (q (w 0x13b43e38c15002a 0x3842798003035a 0x1b047df409380ce 0x305404987c90192) (w 0x13cc00280e10f8e 0xc033882b035a 0x445c04a40c989da 0x1a4c305886f0d02))) (q (q (w 0x52c4678675056a 0x19c0d680050192 0x13b400180151026 0xc27680051f4a) (w 0x1a4c68b8680812b 0x182c33a82b510de 0x94049814b119e 0x143e4860f0fc2)) (q (w 0x19c2768003035a 0x182c063835a804b 0x9400288970d5a 0x13b400180151026) (w 0x3ec462e80bc8127 0x6b4048804f0596 0xc012809500ce 0x147df809309da))))))) (q (q (q (q (q (q (w 0xc7d284ed0006 0x32a001c4ed000a 0xfea002c38708d2 0x6241534025849a) (w 0xf3c22e404f8316 0xcf2033c00307c6 0x24611b8239039e 0x24e00182d717fd)) (q (w 0x25620d80b108ad 0x4a4022838d05b1 0x2f608782c8808b 0x1a22063c0151961) (w 0xd2c88740c980f2 0x13602686e28197 0x88a06cc1530299 0x34e2075c17f02fa))) (q (q (w 0x102c33b40918122 0x6e405f809081df 0x2fe0018b2a8123 0xa3a078d043026d) (w 0xc4e4406180c2 0x7f4120818a81ef 0x2bc207cc003032e 0xe2c1c883b5059e)) (q (w 0xc1d28a631182 0x4160018ab681ff 0x3e61d280c301f1 0x37ea086c0bf1c65) (w 0x2fc088c3170c16 0x182c4688fa08227 0x312c1164117817e 0x11c1d2830308d2)))) (q (q (q (w 0x2fc08b80030c16 0x40643a941138226 0x3f1c35787c8822f 0x217408680331106) (w 0x47608980bf1006 0x472048c5b70121 0x3ab41af411d880a 0x1fdc4258003023f)) (q (w 0x39740898033023a 0x8a407f411d817e 0x200c02383a518fa 0x36c02341218b6a) (w 0x16d408980bf0452 0x4846b480ff023a 0x36e08e8113017e 0x22ac0d2808f067d))) (q (q (w 0x11cc3e4834d138e 0x3fe019804701f2 0x4864438f3506bd 0x11c23980cd0069) (w 0xcc07f80ed0242 0x47408980bf01b6 0x23043818d5a806b 0x3e43e481e100f6)) (q (w 0x31f4289822910b6 0x215c3fc8047074a 0x44c05f80350f4a 0x16f201ac11d0b6a) (w 0x25f2066c51d0a3e 0x29841ae40db81de 0x225c89083e10d5a 0x237c06b88c118f6))))) (q (q (q (q (w 0x36c23981150576 0x11c63e837d0452 0x2fc3298615074a 0xd408e85b50226) (w 0x3f1c0198816806b 0x25e43f888110062 0xc5a018c0350226 0x24201ac60b21aa)) (q (w 0x193a030c1b900c2 0x36e2d780d78006 0xce2076c1fd0f91 0x23c03040ef88a2) (w 0xfbc3678679029a 0xe64077849d076a 0x3c40fe81b901c2 0x277a030c0030286))) (q (q (w 0x18603087c913de 0x2bc199803f1505 0x406440340ef8006 0x32e2db80ca81e3) (w 0x8b40c081310de1 0x1bc06d803100d6 0x352c098818481f3 0x3e207fc18100d6)) (q (w 0x2a7a01ac0350c16 0x1ac10080ff1e26 0x44e642803081f3 0x289a08ec0031d59) (w 0x78447c41218226 0x23cc0c582608247 0x4960018357050a 0x48a07dc40101f5)))) (q (q (q (w 0x3ec4258d8f01ba 0x62c08d40fb8286 0x134414288f30312 0x3ec08dc0030402) (w 0x50c05782011736 0xc408e87c90006 0x22dc5ce412381b6 0x4d4536808f015a)) (q (w 0x2e6c07d8125094a 0xb1408e87c90402 0xd401880db0246 0x3ee00180bf1be6) (w 0x1e6404780e10539 0x1f22091c1e120fe 0x21a4091811d823a 0x36c0188df301f6))) (q (q (w 0x183401340fb806a 0x3ec01880350242 0x2bc16240fb8226 0x3ec6ef40af8006) (w 0xc401a80af01f2 0xd607d89790286 0x3bc44a831500c1 0x8b40a18b8505ba)) (q (w 0x182c403883d062e 0x1aa42c1826480c3 0xc3c07081c7112a 0x1e643888311062a) (w 0x35b401c807b13be 0x3c43e489ef0ed6 0x201c030888d0196 0x182c43e87bb107a)))))) (q (q (q (q (q (w 0x36c0188035045a 0x290c157406182ee 0x29d41a380b300aa 0x284432484730936) (w 0x23cc61b85090236 0x80403b8e7f1736 0x36c00184c5015e 0x50c0188061006a)) (q (w 0x130c1b582d88197 0x23bc15740ef8982 0x3c4c12c802500aa 0x23cc09282610936) (w 0x2e6c077835700ee 0x32c00180af0402 0xc4030803501b6 0x3dc07f40258286))) (q (q (w 0x36c11685b50062 0x2bc07c4035804a 0xc401a80250286 0x9608980bf09d2) (w 0x1c42018c0dd11f1 0x3ac03d403580f6 0x11d460340558d2e 0x167c7c840618006)) (q (w 0x2b82057c5a10c92 0x1ba065c2470266 0x72427440dd802a 0x47c3f340eb802a) (w 0xcc07587df0faa 0x3c6001801501ba 0x3c406e80eb004d 0x174409740dd802a)))) (q (q (q (w 0x752075cb47096a 0x3c63f782e1010a 0xfc422b840d01d6 0xcac3a987df0fb6) (w 0x3ae00180150faa 0x26244a185d301e1 0x23c29b86711246 0x1f543a9827301d6)) (q (w 0xcac1f887db0fbe 0xc06e80150c1e 0x112075c0dd03ea 0x2ac022c201167e) (w 0x2ae07580dd0286 0x33c31b40eb8c1e 0x1d4c10a83190ba2 0x5488340cf8656))) (q (q (w 0x3c406787ee81e3 0x38c0a586711286 0xcac3ee87d50ea6 0x5406e80ab01d6) (w 0x33e0e48e330157 0x33c00a80c70fc1 0x104406a40ab8156 0x31e001845708b6)) (q (w 0x2ae0018a870155 0x33e00a822d0485 0x353a06ac5b51dc5 0x17400a816103e6) (w 0xb6c3d8836680bb 0x398c2a790a903ba 0x38e00185a281bb 0x22e206ec5a901b9))))) (q (q (q (q (w 0x11c86140eb8156 0x3ae075840b03f6 0x21ac69781fb008d 0x3ae05580eb0f02) (w 0x1172078c00308b5 0xc22a40f78006 0x3ee001850a81f3 0x115a07fc00302b9)) (q (w 0xc0ab41138006 0x47e00187908237 0x2e6a090c00304d1 0xc5f941238006) (w 0x49e001816a824b 0x95a097c0031215 0xc89741318006 0x4d600188f28267))) (q (q (w 0x458209bc00321d5 0xc34741398006 0x4f6001855e8277 0xd8a07ec00301f9) (w 0xc039413f8006 0x50600181b480e7 0x912021c0030085 0xc03b41438006)) (q (w 0xe001809480ef 0x153c1d1809903b9 0x209c0e68095819e 0x2f1a04cc0db01d6) (w 0xac5e34085810a 0x11c40158036819f 0x15e02b87c8806f 0x7fa031c22100c5)))) (q (q (q (w 0x6e43e440eb8442 0x14602887c8828f 0x34f20a4c2211059 0x884489414f8442) (w 0x556110857882a7 0x1ef20abc7850f91 0x8843da415b8442 0x57e49f87c882bb)) (q (w 0x10a0b0c22112d5 0x22943e440438442 0x186110806082cb 0x32c2048c0910f91) (w 0x5404c87e10ab2 0x2fea0b5c3a70133 0x2ac0b5877d0156 0x5be307804482db))) (q (q (w 0xda0bac099039a 0x5ac0b681750c1e 0x25201bc1cd0132 0x73406d8037104e) (w 0x2640e68613000a 0x182c06a805c806f 0x5405587730fda 0x1fa465e805d806e)) (q (w 0x33a04ac015006e 0x16a43058ee300ba 0x1dcc0b487ed012a 0x26400a80ab006e) (w 0x32f404c839f00bb 0x5a402e80dd0fd2 0x2ac04c80370ee6 0x58c0984037802a)))))))) (q (q (q (q (q (q (q (w 0x25601580fa80bb 0x71a04cc38d0255 0xb92055c5850642 0x11e402340cf808a) (w 0x35c2da810c81ab 0x3ee238808681bb 0x33a015c02b16b1 0x183c0e68613000a)) (q (w 0x4ec407412b81ba 0x12606580488263 0x32e0c581851261 0x47a04cc3910131) (w 0x30c847899100b2 0x9e405540598172 0x30e05c8a9e8157 0x30c1168e3715a1))) (q (q (w 0x186c065405980b2 0x1862aa80608197 0x1fda0b5c5591c65 0x435c018855901d2) (w 0xc62ac80370fee 0x57c02b80510311 0x48c43640518122 0x15e05c8201053a)) (q (w 0xdc01285591ba1 0x156401b8dd4804b 0x3a6814888e8123 0x1f7c2e580e711f1) (w 0x1d4c01380330626 0x1f5c3ea805b00de 0xc5a073c12b006e 0xc20afc559080a)))) (q (q (q (w 0x8bc2a14031880a 0x840918e950566 0x54c42481390046 0x2e40188163013e) (w 0x57c06d816b00ae 0x4740b580e70122 0xc540744057804a 0xcc4f989df07be)) (q (w 0x15c40c88031f42 0x5ac01b811d004a 0x16c08b8772804b 0x4ac01b87d70faa) (w 0xe601c81d480af 0x11c4049829502e6 0x15c0128559006e 0x1140fa405782d6))) (q (q (w 0x5ac06780248127 0xb74565405780ae 0x55c119812c813f 0x4ac01b80db045a) (w 0xce400d40cf8ab2 0x59c06780b9028e 0x942388057052a 0x4ac65e40cf82d6)) (q (w 0x42406340e78ab2 0xc07380b907d2 0x5ac01284711642 0x18c475400380ae) (w 0x6c0a1800f00fe 0x33c00180e70172 0x942ac84711642 0x15a03fc05702d6))))) (q (q (q (q (w 0xc40b5802500ba 0xc019811d0122 0x2e4028400380fe 0xc3f4816b00be) (w 0xf7a018c0570256 0x36c4f989df00ba 0x15c00188190062 0xe0b58037004a)) (q (w 0x5ac00181190049 0x961798003817e 0xa018c3310005 0x8ac001403383de) (w 0x1460878002806f 0xa02bc1010005 0x41c001405d8216 0x1fe07a800280bf))) (q (q (w 0xa048c1030005 0xc2400140c7860a 0x39e1838002819f 0xa074c3370005) (w 0x940f240f58616 0x40e12880028203 0xa083c2670005 0xcd4001410983da)) (q (w 0x43e12f80028217 0xa08bc9570005 0x524001411984c6 0x4b667980028257) (w 0xa0a3cc110005 0x273c00141499a8e 0x55e13f800282a7 0xa0afc2c10005)))) (q (q (q (w 0xb24001416ba14a 0x5ce3b8800282db 0xa09bc1370005 0x56c0014175a29a) (w 0x5e676a800282b7 0xa09ec13d0005 0x574001417d85da 0x5fe1c1800282bb)) (q (w 0xa07ec0fd0005 0x1a0400141818692 0x1a60348002830b 0xa0c4c3b70005) (w 0x2a4001418f877e 0x22604480028153 0x3020c8cdad0005 0x9240014025804a))) (q (q (w 0x65e0ec80028183 0xa0d1d10d0005 0x20dc001400b8016 0x460088002834f) (w 0x13a001c0bd0005 0x80403a828d0282 0x18241388134809f 0xa341558201009e)) (q (w 0x81c3428024809f 0x1d62da8160804b 0x71a05ec15500dd 0x6340804025804a) (w 0x1e4344868d0356 0x35b44e388cf005e 0x1e603680c8805f 0x36c11680bd16a1)))))) (q (q (q (q (q (w 0xf4023860f023a 0xcc1a740bd8c1e 0xacc07a81530366 0x454c0b94033855a) (w 0x92064c0b3028e 0x22ac18e83210386 0x1c4444c89af20fe 0x74017402580f6)) (q (w 0xbe46789c700da 0x4fa036c0151afd 0x37c3d5807b9aee 0x16847d880030132) (w 0x10b4323410182d6 0x3e607c812107aa 0x64c0348109018d 0x3e41e7812301ee))) (q (q (w 0x4047c983ef0732 0x21a40b585a11f62 0x1840c086cf0802 0x1a608e80c9045a) (w 0x1a406cc67901b1 0x42c0574069823a 0x37c3d1813f0016 0x18b2005c0030132)) (q (w 0x3e44678531056a 0x3e440b6810b01c2 0x35c09281a90f46 0x2bc074875c8203) (w 0x4a428084a5095a 0x2c421810108be 0x60402a80c90dda 0x211c08e822d00c2)))) (q (q (q (w 0x5e429e80f68017 0x2112057c0b30256 0x2f403680690016 0x182c3d3400b81b6) (w 0x2e0058069862e 0x26406f807b0099 0x69c2d08ab50006 0x66c6bb81288007)) (q (w 0x43941cc876701f2 0x213436786e1018a 0x33a026c85d1106 0x66c07086490422) (w 0x431433c87670296 0x184001885d009a 0x2ad4441884d015e 0x35c0c081a70b42))) (q (q (w 0x36c05e822d023a 0x2c7d0800b10d6 0x261405589c68007 0xad458a89ca8017) (w 0x7140c285eb0df2 0x2c0d280010a9a 0x15438885bd07fe 0x2194487886910e2)) (q (w 0xa4c03684010f52 0x12dc319404d8c26 0x2c20380010bd6 0x154388872b1296) (w 0xa4c4238845121a 0x214c00a880f1096 0x13408e86130f42 0xc06d811d017a))))) (q (q (q (q (w 0x14d40c2404d80d2 0x1d1c07882d70342 0x21d4014807d08be 0x2b43a3406d90d6) (w 0x21d4014807d00da 0x3c2014c86b07fa 0x11e40d080ad0a6a 0xad415f81850e8e)) (q (w 0x1ab41ac835b162a 0x15437680290106 0x21343d98875023a 0x3e8400a8819111e) (w 0xe05e8003009a 0x374c1a790430565 0x55c0ae830d0062 0x28b2014c0150152))) (q (q (w 0xfa026c0bd002a 0xfe16e8135026e 0x4ec07281270ed9 0x2224420803f10c6) (w 0xbc11e801a80db 0x640168025011e 0xa8c56540198c26 0xb62de8549004b)) (q (w 0x1c4404f80190b0a 0x474238806d00aa 0x640c187a48033 0x1840648125013e) (w 0x1c0c116829308e2 0x47406c8711019a 0x17ac58a86348033 0x15340e280010df2)))) (q (q (q (w 0x161400585bd07fe 0xa400c804c8003 0x2f406d80030302 0x11c4016400b823a) (w 0x1e84407890d006a 0x604014800b108e 0xc06d811d002a 0x540bb400b817a)) (q (w 0x52a00cc0bd0016 0x7444b81ab00f2 0x261444c86ad03c6 0xb1c186835913be) (w 0x2a401481990382 0x182c3dd88870526 0x740008894803b 0x1cac44387bb10fa))) (q (q (w 0xa4c06c860b0e22 0x47405e8019062e 0x6005800301b6 0x2a40d385a11569) (w 0x293c01c87668017 0x494371803f10ba 0x2c447847100c2 0x2134116811d0302)) (q (w 0x47d08883013a 0x606d80bd0006 0x3742001c0310b41 0x62ac80bf0002) (w 0x19a005c187031d 0x3ffc07340198756 0x674075401d8322 0xa60ad818f046a))))))) (q (q (q (q (q (q (w 0x18c00580b101fd 0xb6000817f023a 0x38cc307803d008d 0xc6307812c805f) (w 0xfa40d1803300b1 0x40bd80b9117a 0xfa201ac02f1c66 0x5ec01a805f0122)) (q (w 0xbe0008e33005e 0xbc0bb403580de 0x760d1801c8073 0xbc7d0802f00d1) (w 0x474035801c807b 0xf3c0838032803b 0xc0c02380b9045a 0xe401e801d0186))) (q (q (w 0x7601a802f0002 0x7405a86831c65 0x38ca00ec0350002 0x1740488041033e) (w 0x401a801d00be 0x55408e401d805e 0x2c403180fe805f 0x16a40a7400f801e)) (q (w 0x40bf800a8067 0x7605f801c8017 0x6201ac0eb019d 0xe605b809100ba) (w 0x232017c02f00dd 0x17402f80b90032 0x63a00cc2930122 0x54016403b8076)))) (q (q (q (w 0xbc719402d803a 0x74016822d002a 0x47406d8028805b 0x24003801d002a) (w 0x54018402d805a 0xbe000802d003a 0xbc00080390059 0x1d2017c105005b)) (q (w 0x5408e802f045a 0xa200ec02d003a 0x413c3eb402d8076 0xc11a860f01ce) (w 0x16a40c781d7023a 0xe06d806f01ae 0x4740148061007d 0x92014c01d045a))) (q (q (w 0x1edc846402588e2 0x1d4c3ef87e70fde 0xa4012860f0fae 0x1bc00180db003a) (w 0xc0b180808007 0x4007801d0002 0x6040884003823a 0x2e408f817d017e)) (q (w 0x14c406b400f801e 0x2e423880f1004a 0xac45218156804b 0x26140d28aa90566) (w 0x182c44a876b0646 0x65c00780250222 0xc11680b90112 0x474000801d01b6))))) (q (q (q (q (w 0x3e4c3801c8007 0x11c409c40038006 0x2dc07f806f004b 0xa6001801d0002) (w 0x9605a802501fd 0x10c0338d890229 0x407f801d023a 0x3fc0118009000e)) (q (w 0x40018029016a 0x290c6918034805f 0x19c7b782b300a6 0x65c00480070086) (w 0x2d407f80210046 0xc0148025005e 0xe00e8001023a 0xc0b380a70235))) (q (q (w 0x2a001c01d0002 0x7c0b480150292 0x740008a2302b2 0x288c058802c800f) (w 0x408e801502b2 0xe0018007003a 0x17c3d1840502e9 0x2d400d40078122)) (q (w 0x1740488143000e 0x1e00e80010006 0x1c048805f0195 0x260008003017a) (w 0x1c00481bd1261 0x1e06d822d017a 0xc003801900dd 0x622000c00f0002)))) (q (q (q (w 0x5340a5808f01c2 0xadc3ee40038002 0x101407e40078e7a 0x44200804a8013) (w 0x361a005c0010092 0x3e39e87dd000e 0x2c8658db912f9 0x40a8800f023a)) (q (w 0x432c6c5400b9bbe 0x3cc05d400f823a 0x9c02a87df0dda 0x432c3f187ef0fc2) (w 0x16a42dd811d0002 0x1194068911c8033 0x1cd401387ed0fbe 0xaec4be91212196))) (q (q (w 0x474000800f0032 0x19409e8c48801f 0x3c6ef4019853a 0x1246cc400b8016) (w 0x1ee43a7400f8002 0x64028805700e6 0x1c42e040198402 0x9ec88e900d0912)) (q (w 0xff400c877f028a 0x1ab4359891d0dd2 0x2554007878f06b6 0x1df43c180db0002) (w 0x377c3b982b70f02 0x25e2005c00b0e62 0x3e005800101f6 0x1e3ee800701a5)))))) (q (q (q (q (q (w 0x247a00cd0cb0239 0x4ec44b84710d5a 0x1f7c3a980e51a22 0x643f3802700b6) (w 0x3ec462401b8002 0x36c000800f0036 0x24c4bc400f8016 0x293c3a9401b8002)) (q (w 0x1fbc013805b0fbe 0x1c00080190fce 0x2c06d800f0036 0x40498954800f) (w 0x57a003c00b000e 0xd6c11382b5034a 0x225c3568001023a 0xe00186750d26))) (q (q (w 0x42005c0bf1b25 0x2600080bf0012 0x40494007800e 0x254c2d490be801f) (w 0x4200dc0071bbe 0x2824000801d880a 0x40fa801f817e 0x7e0b7801e8043)) (q (w 0x7e00f80bf16a1 0x8e00080ef00ed 0x7c00081cd004d 0x1374008401f8042) (w 0x7e05f801f0002 0x2e408c91530559 0x1c0008103023a 0x1e2ac801f0036)))) (q (q (q (w 0x35c2d483c70021 0x3b7a008c00f0002 0x16a4008884d001e 0x2fc00e400f81ae) (w 0x3c00a88c50002 0x44a003c559000e 0x4003824d0142 0x1c06a9062801f)) (q (w 0x72408e90cb1026 0x100c06a87dc8023 0x344c00887e1000e 0x432c6ce4011817e) (w 0x255405f8cc3023a 0x376c07e40118022 0xe00880030002 0x1e04000800b01f9))) (q (q (w 0x21a001c0110006 0x2e00380010902 0x46262809b000d 0xa00ac417000d) (w 0x39409840118022 0x1d5c4088473008e 0x5400380db102e 0x4600c80110006)) (q (w 0x11cc045804716a1 0xc00380010022 0x4400589548023 0x4022400b8006) (w 0x3540fa40118006 0x4400180070002 0x8c028818a8023 0x11cc02780e3001e))))) (q (q (q (q (w 0x36c007c0070002 0xac008800b0006 0x1c23980470002 0x252001c0090006) (w 0x26003800108e6 0x3740b3812f0109 0x1a005c0070006 0x4600180dd0bde)) (q (w 0x4406d800b001d 0x3740b3800901ba 0xd42004c0070006 0x65407a80c700fe) (w 0x30401b81870326 0x400580090146 0xc06e8167022e 0x6f40204009800e))) (q (q (w 0x62410c805f0122 0x2408180a50232 0x600380010006 0x374003817105dd) (w 0xe1be80018002 0x2003c00d0001 0xddc000400986f6 0x3600980008017)) (q (w 0x2007c0170001 0x25c099401186f2 0x4003800f01ee 0x208a009c00b0012) (w 0x4003800f1c1a 0x43c019400d801a 0x43400680050c16 0x2c00380090006)))) (q (w 0x3b400940018002 0xc0058001021a 0xc00081648007 0x111182) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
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
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h95 h107 h115 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u43 := (R u107 Z2170 107)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577122 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4060,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1074,(R u40 Z2019 40),Z3010⟩,⟨⟨(R u65 Z452 65),Z4152,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u82 Z1322 82),Z2268,Z3495⟩,⟨Z654,Z1490,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3808⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1716 34),(R Z2752 u125 125),Z3972⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4079,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1129,Z2115,Z3112⟩,⟨(R u107 Z542 107),(R u59 Z1361 59),(R Z2326 u125 125),Z3591⟩,⟨(R (R Z695 u6 6) u16 16),Z1515,(R u34 (R u18 Z2561 18) 34),Z3873⟩,⟨(R u82 Z914 82),(R u115 (R u107 Z1780 107) 115),Z2802,Z3993⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4102,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1215,(R u107 Z2197 107),Z3223⟩,⟨Z568,Z1412,Z2356,Z3641⟩,⟨Z723,Z1542,(R (R u115 Z2642 115) u123 123),Z3931⟩,⟨Z970,Z1882,(R (R Z2906 u104 104) u128 128),Z4017⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4131,(R Z348 u72 72),(R Z348 u72 72)⟩,Z1265,Z2235,Z3339⟩,⟨Z618,Z1438,Z2376,Z3741⟩,⟨Z806,Z1646,Z2693,Z3952⟩,⟨Z1038,(R u98 Z1937 98),(R (R Z2961 u123 123) u125 125),Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4064,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1094 18),(R u40 (R u8 Z2026 8) 40),Z3017⟩,⟨⟨(R Z509 u66 66),Z4161,(R Z509 u66 66),(R Z509 u66 66)⟩,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3505⟩,⟨Z659,(R (R Z1497 u95 95) u125 125),(R (R Z2482 u104 104) u128 128),Z3823⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1732 98),Z2776,Z3977⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4085,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R u34 Z2131 34),(R (R Z3119 u123 123) u128 128)⟩,⟨Z546,Z1381,Z2331,Z3602⟩,⟨Z703,Z1528,(R u98 (R u82 Z2587 82) 98),Z3878⟩,⟨Z934,(R u115 Z1791 115),(R u127 (R u115 Z2837 115) 127),Z3999⟩⟩,⟨⟨⟨Z283,Z4107,Z283,Z283⟩,(R Z1229 u72 72),(R u107 Z2203 107),(R (R Z3227 u125 125) u128 128)⟩,⟨Z597,Z1423,Z2361,Z3680⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1548,Z2647,Z3937⟩,⟨(R u82 Z997 82),Z1892,(R (R Z2910 u104 104) u128 128),Z4022⟩⟩,⟨⟨⟨Z352,Z4136,Z352,Z352⟩,Z1274,(R u107 Z2250 107),Z3434⟩,⟨Z631,Z1442,Z2380,Z3762⟩,⟨Z813,(R (R Z1656 u95 95) u128 128),(R (R Z2721 u55 55) u61 61),Z3958⟩,⟨Z1052,(R u98 Z1950 98),Z2966,Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4069,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1109 82),(R u107 Z2091 107),(R u59 (R (R Z3042 u43 43) u51 51) 59)⟩,⟨⟨Z513,Z4165,Z513,Z513⟩,Z1337,Z2304,Z3538⟩,⟨Z665,Z1502,(R (R Z2487 u104 104) u128 128),Z3832⟩,⟨(R u82 Z901 82),(R u98 Z1739 98),Z2783,Z3982⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4094,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1176 u95 95),(R u98 Z2152 98),Z3194⟩,⟨(R u107 Z551 107),(R (R Z1392 u95 95) u123 123),Z2336,Z3617⟩,⟨Z713,Z1533,(R u115 Z2626 115),Z3919⟩,⟨Z951,(R u98 Z1839 98),(R u127 Z2846 127),Z4008⟩⟩,⟨⟨⟨Z340,Z4112,Z340,Z340⟩,(R Z1234 u72 72),(R u107 Z2211 107),Z3317⟩,⟨Z607,Z1427,Z2365,Z3697⟩,⟨Z755,Z1552,(R u115 Z2679 115),Z3942⟩,⟨(R u82 Z1009 82),Z1900,(R u59 Z2916 59),Z4031⟩⟩,⟨⟨⟨(R u1 Z424 1),Z4140,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1285,(R u107 Z2255 107),Z3462⟩,⟨Z645,Z1446,(R u127 Z2418 127),Z3771⟩,⟨Z822,(R u34 (R u1 Z1666 1) 34),Z2733,Z3963⟩,⟨Z1059,(R Z2005 u104 104),Z2992,Z4050⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4075,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1119 82),(R u107 Z2102 107),(R u59 Z3080 59)⟩,⟨Z529,(R u59 Z1350 59),Z2311,Z3553⟩,⟨Z669,Z1510,Z2539,Z3861⟩,⟨(R u82 Z907 82),Z1746,Z2793,Z3986⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4098,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1181 u95 95),(R u98 Z2160 98),(R (R Z3201 u61 61) u64 64)⟩,⟨(R u107 Z557 107),Z1401,Z2342,Z3632⟩,⟨Z719,Z1538,(R u115 Z2633 115),Z3925⟩,⟨(R u115 Z961 115),Z1866,(R u127 Z2852 127),Z4012⟩⟩,⟨⟨⟨Z344,Z4126,Z344,Z344⟩,Z1248,(R (R u107 Z2220 107) u123 123),Z3327⟩,⟨Z614,Z1432,Z2370,Z3733⟩,⟨(R Z774 u95 95),(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),(R u115 Z2683 115),Z3947⟩,⟨Z1025,Z1905,Z2948,Z4036⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4147,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1299 18),(R u107 Z2259 107),Z3467⟩,⟨Z650,(R (R Z1471 u31 31) u61 61),(R u127 (R u107 Z2425 107) 127),Z3800⟩,⟨(R Z828 u72 72),(R u98 (R u65 Z1692 65) 98),(R Z2747 u125 125),Z3967⟩,⟨Z1069,(R Z2009 u104 104),Z2998,Z4055⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4061,(R u1 Z12 1),(R u1 Z12 1)⟩,Z1076,(R u40 (R u8 Z2020 8) 40),Z3013⟩,⟨⟨Z455,Z4158,Z455,Z455⟩,(R u82 Z1323 82),Z2269,Z3496⟩,⟨Z656,(R Z1494 u95 95),Z2462,Z3809⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2753,Z3973⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4080,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2117,Z3113⟩,⟨Z543,Z1369,(R Z2328 u125 125),Z3594⟩,⟨Z698,Z1516,(R u98 (R u82 Z2577 82) 98),Z3874⟩,⟨(R u82 (R Z916 u66 66) 82),(R u107 Z1781 107),Z2804,Z3994⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4104,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1217,(R u107 Z2198 107),(R (R Z3224 u125 125) u128 128)⟩,⟨(R u4 Z585 4),Z1413,Z2357,Z3644⟩,⟨Z724,Z1545,(R (R u115 Z2644 115) u123 123),Z3933⟩,⟨(R u18 Z972 18),Z1886,(R Z2907 u128 128),Z4019⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4132,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1268,Z2236,Z3341⟩,⟨Z621,Z1439,Z2377,Z3756⟩,⟨Z807,(R Z1653 u95 95),Z2699,Z3954⟩,⟨Z1039,(R u98 Z1938 98),(R Z2962 u123 123),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4065,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1103 82),(R u40 (R u8 Z2031 8) 40),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨(R Z510 u66 66),Z4162,(R Z510 u66 66),(R Z510 u66 66)⟩,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3517⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),(R Z2484 u128 128),Z3826⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1735 98),Z2779,Z3978⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4086,(R Z139 u68 68),(R Z139 u68 68)⟩,Z1156,(R u98 Z2145 98),(R (R Z3120 u123 123) u128 128)⟩,⟨(R u107 Z547 107),(R (R Z1389 u95 95) u123 123),Z2332,Z3613⟩,⟨Z704,Z1529,(R u115 Z2621 115),Z3879⟩,⟨(R Z941 u51 51),(R u115 (R u107 Z1792 107) 115),(R u127 Z2840 127),Z4000⟩⟩,⟨⟨⟨Z293,Z4109,Z293,Z293⟩,(R Z1231 u72 72),(R u107 Z2205 107),(R Z3229 u128 128)⟩,⟨Z598,Z1424,Z2362,Z3682⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),Z1549,Z2665,Z3938⟩,⟨(R u82 Z998 82),Z1893,(R (R Z2911 u104 104) u128 128),Z4025⟩⟩,⟨⟨⟨Z406,Z4137,Z406,Z406⟩,Z1277,(R u107 Z2252 107),Z3456⟩,⟨Z633,Z1443,(R u127 Z2411 127),Z3763⟩,⟨Z815,(R (R Z1657 u95 95) u128 128),(R (R Z2722 u55 55) u61 61),Z3959⟩,⟨Z1053,(R Z1955 u104 104),Z2971,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4070,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1113 82),(R u107 Z2093 107),Z3071⟩,⟨⟨Z517,Z4166,Z517,Z517⟩,Z1341,Z2306,Z3540⟩,⟨Z666,Z1503,Z2488,Z3848⟩,⟨(R u82 Z902 82),(R u98 Z1740 98),Z2787,Z3983⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4095,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1177 u95 95),(R u98 Z2154 98),(R (R Z3198 u61 61) u64 64)⟩,⟨(R u107 Z554 107),(R (R Z1393 u95 95) u123 123),Z2338,Z3618⟩,⟨Z715,Z1534,(R u115 Z2627 115),Z3921⟩,⟨(R u115 Z952 115),(R (R Z1850 u68 68) u104 104),(R u127 Z2847 127),Z4009⟩⟩,⟨⟨⟨Z341,Z4113,Z341,Z341⟩,Z1235,(R u107 Z2214 107),Z3318⟩,⟨Z610,Z1428,Z2367,Z3703⟩,⟨Z757,Z1606,(R u115 Z2680 115),Z3944⟩,⟨(R u82 Z1011 82),Z1901,Z2922,Z4032⟩⟩,⟨⟨⟨(R u1 Z426 1),Z4144,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1286,(R u107 Z2256 107),Z3463⟩,⟨Z646,Z1447,(R u127 (R u107 Z2420 107) 127),Z3774⟩,⟨(R Z824 u72 72),(R u34 (R u1 Z1668 1) 34),Z2736,Z3964⟩,⟨Z1063,(R Z2006 u104 104),Z2994,Z4051⟩⟩⟩,⟨⟨⟨⟨Z88,Z4076,Z88,Z88⟩,(R u82 Z1120 82),(R u107 Z2103 107),(R u59 Z3081 59)⟩,⟨(R Z536 u43 43),(R u59 Z1351 59),(R Z2323 u125 125),Z3561⟩,⟨Z670,Z1512,(R u34 (R u18 Z2551 18) 34),Z3864⟩,⟨(R u82 Z909 82),(R (R (R Z1770 u36 36) u43 43) u51 51),Z2794,Z3988⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4099,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1210,(R u98 Z2161 98),Z3220⟩,⟨(R u107 Z558 107),Z1404,Z2343,Z3633⟩,⟨Z720,Z1539,(R u115 Z2636 115),Z3927⟩,⟨(R u115 Z962 115),Z1875,Z2859,Z4013⟩⟩,⟨⟨⟨Z345,Z4128,Z345,Z345⟩,Z1259,(R (R u107 Z2221 107) u123 123),Z3328⟩,⟨(R Z615 u68 68),Z1433,Z2371,Z3735⟩,⟨(R Z775 u95 95),(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2690,Z3948⟩,⟨Z1027,(R u40 (R u34 Z1906 34) 40),Z2958,Z4037⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4148,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1306 18),Z2261,Z3488⟩,⟨Z651,(R (R Z1473 u31 31) u61 61),(R u127 (R u107 Z2427 107) 127),Z3801⟩,⟨(R Z829 u72 72),(R u98 (R u65 Z1694 65) 98),(R Z2748 u125 125),Z3968⟩,⟨Z1070,Z2010,Z3001,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4062,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),(R u40 (R u8 Z2021 8) 40),Z3015⟩,⟨⟨Z497,Z4159,Z497,Z497⟩,(R u82 Z1325 82),Z2275,Z3498⟩,⟨Z657,(R (R Z1495 u95 95) u125 125),Z2465,Z3814⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1730 98),Z2755,Z3974⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4083,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),(R u34 Z2119 34),Z3117⟩,⟨Z544,Z1370,Z2329,Z3595⟩,⟨Z700,Z1525,(R u98 (R u82 Z2583 82) 98),Z3875⟩,⟨Z917,(R u115 (R u107 Z1789 107) 115),Z2805,Z3997⟩⟩,⟨⟨⟨Z244,Z4105,Z244,Z244⟩,Z1223,(R u107 Z2200 107),(R (R Z3225 u125 125) u128 128)⟩,⟨(R Z588 u16 16),Z1418,Z2358,Z3651⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),Z1546,(R (R u115 Z2645 115) u123 123),Z3935⟩,⟨(R u18 Z974 18),Z1887,(R Z2908 u104 104),Z4020⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4133,(R Z350 u72 72),(R Z350 u72 72)⟩,Z1271,Z2242,Z3422⟩,⟨Z622,Z1440,Z2378,Z3758⟩,⟨Z809,(R (R Z1654 u95 95) u128 128),Z2700,Z3956⟩,⟨Z1048,(R u98 Z1948 98),(R (R Z2964 u123 123) u125 125),Z4043⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4066,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u82 Z1107 82),Z2064,(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨(R Z511 u66 66),Z4163,(R Z511 u66 66),(R Z511 u66 66)⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3524⟩,⟨Z663,Z1500,(R (R Z2485 u104 104) u128 128),Z3829⟩,⟨(R u18 Z890 18),(R u98 Z1736 98),Z2781,Z3979⟩⟩,⟨⟨⟨Z194,Z4090,Z194,Z194⟩,Z1158,(R u98 Z2148 98),(R (R Z3122 u123 123) u128 128)⟩,⟨(R u107 Z548 107),(R (R Z1390 u95 95) u123 123),Z2333,Z3614⟩,⟨Z707,Z1530,(R u115 Z2623 115),Z3881⟩,⟨Z948,(R u98 Z1827 98),(R u127 Z2841 127),Z4004⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),Z4110,(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,(R Z1232 u72 72),(R u107 Z2207 107),(R u127 Z3260 127)⟩,⟨Z603,Z1425,Z2363,Z3684⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),Z1550,(R (R Z2671 u36 36) u51 51),Z3939⟩,⟨(R u82 Z1000 82),Z1898,Z2912,Z4027⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4138,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1280,(R u107 Z2253 107),Z3458⟩,⟨Z634,Z1444,(R u127 (R u107 Z2414 107) 127),Z3764⟩,⟨Z816,Z1659,(R (R Z2724 u55 55) u61 61),Z3960⟩,⟨Z1057,Z1958,Z2978,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4072,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1114 82),(R u107 Z2094 107),(R u59 Z3074 59)⟩,⟨⟨Z518,Z4167,Z518,Z518⟩,(R u59 Z1345 59),Z2307,Z3542⟩,⟨Z667,Z1504,(R Z2512 u51 51),Z3849⟩,⟨(R u82 Z903 82),(R u98 Z1742 98),Z2788,Z3984⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4096,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1179 u95 95),(R u98 Z2157 98),(R (R Z3199 u61 61) u64 64)⟩,⟨Z555,Z1394,Z2339,Z3619⟩,⟨Z716,Z1535,(R u115 Z2630 115),Z3923⟩,⟨(R u115 Z953 115),Z1852,(R u127 (R u115 Z2849 115) 127),Z4010⟩⟩,⟨⟨⟨Z342,Z4124,Z342,Z342⟩,Z1236,(R (R u107 Z2217 107) u123 123),Z3319⟩,⟨(R Z612 u68 68),Z1429,Z2368,Z3706⟩,⟨Z759,(R (R (R Z1628 u24 24) u31 31) u64 64),(R u115 Z2681 115),Z3945⟩,⟨(R Z1021 u68 68),Z1903,Z2946,Z4034⟩⟩,⟨⟨⟨(R u65 Z440 65),Z4145,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1288,(R u107 Z2257 107),Z3464⟩,⟨Z647,(R (R Z1469 u31 31) u61 61),(R u127 Z2422 127),Z3793⟩,⟨(R Z825 u72 72),(R u34 (R u1 Z1669 1) 34),Z2739,Z3965⟩,⟨Z1064,(R Z2007 u104 104),Z2995,Z4052⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4077,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1121 82),(R u107 Z2106 107),(R Z3097 u64 64)⟩,⟨Z539,(R u59 Z1356 59),Z2324,Z3582⟩,⟨Z690,Z1513,(R u34 (R u18 Z2557 18) 34),Z3866⟩,⟨(R u82 Z910 82),(R u107 Z1777 107),Z2795,Z3991⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4100,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1212,(R u98 Z2163 98),Z3221⟩,⟨Z559,Z1406,Z2344,Z3637⟩,⟨Z721,Z1540,(R u115 Z2639 115),Z3928⟩,⟨(R u115 Z963 115),Z1880,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4014⟩⟩,⟨⟨⟨Z346,Z4129,Z346,Z346⟩,Z1262,(R (R u107 Z2222 107) u123 123),Z3335⟩,⟨(R Z616 u68 68),Z1436,Z2374,Z3738⟩,⟨(R Z776 u95 95),(R (R (R Z1632 u16 16) u24 24) u64 64),Z2691,Z3949⟩,⟨Z1032,(R u40 (R u34 Z1917 34) 40),(R (R Z2959 u123 123) u125 125),Z4038⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4149,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u82 Z1316 82),Z2266,Z3489⟩,⟨Z652,Z1478,(R u127 Z2428 127),Z3803⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R u65 Z1695 65) 98),(R Z2750 u125 125),Z3969⟩,⟨Z1071,(R u40 Z2013 40),Z3003,Z4057⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4063,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1083 18),(R u40 Z2025 40),Z3016⟩,⟨⟨Z498,Z4160,Z498,Z498⟩,(R u82 Z1328 82),Z2276,Z3500⟩,⟨Z658,(R (R Z1496 u95 95) u125 125),Z2474,Z3816⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1731 98),Z2761,Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4084,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),(R u34 Z2125 34),(R (R Z3118 u123 123) u128 128)⟩,⟨(R u107 Z545 107),Z1375,Z2330,Z3596⟩,⟨Z701,Z1527,(R u98 (R u82 Z2586 82) 98),Z3877⟩,⟨Z922,(R u107 Z1790 107),(R u127 Z2834 127),Z3998⟩⟩,⟨⟨⟨Z281,Z4106,Z281,Z281⟩,Z1226,(R u107 Z2201 107),(R (R Z3226 u125 125) u128 128)⟩,⟨Z594,Z1421,Z2359,Z3661⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),Z1547,(R (R u115 Z2646 115) u123 123),Z3936⟩,⟨(R u18 Z985 18),Z1888,(R (R Z2909 u104 104) u128 128),Z4021⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4134,(R Z351 u72 72),(R Z351 u72 72)⟩,Z1273,(R (R Z2247 u36 36) u43 43),Z3424⟩,⟨Z628,Z1441,Z2379,Z3759⟩,⟨Z810,(R (R Z1655 u95 95) u128 128),Z2710,Z3957⟩,⟨Z1051,(R u98 Z1949 98),Z2965,Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4067,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),(R Z2088 u43 43),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z512,Z4164,Z512,Z512⟩,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3536⟩,⟨Z664,Z1501,(R (R Z2486 u104 104) u128 128),Z3830⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1737 98),Z2782,Z3980⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4093,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1167,(R u98 Z2151 98),Z3177⟩,⟨Z550,(R Z1391 u123 123),Z2335,Z3615⟩,⟨Z709,Z1532,(R u115 Z2624 115),Z3918⟩,⟨(R u115 Z950 115),(R u98 Z1828 98),(R u127 (R u115 Z2843 115) 127),Z4007⟩⟩,⟨⟨⟨(R (R Z299 u66 66) u72 72),Z4111,(R (R Z299 u66 66) u72 72),(R (R Z299 u66 66) u72 72)⟩,(R Z1233 u72 72),(R u107 Z2209 107),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨Z604,Z1426,Z2364,Z3688⟩,⟨Z754,Z1551,(R u115 Z2678 115),Z3940⟩,⟨(R u82 Z1007 82),Z1899,(R u59 Z2915 59),Z4030⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4139,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1282,(R u107 Z2254 107),Z3460⟩,⟨Z637,Z1445,(R u127 Z2416 127),Z3765⟩,⟨Z819,(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3962⟩,⟨Z1058,(R (R (R Z1984 u7 7) u47 47) u55 55),Z2989,Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4074,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1115 82),Z2096,(R u59 Z3075 59)⟩,⟨Z524,Z1349,Z2309,Z3543⟩,⟨Z668,Z1509,(R u115 Z2525 115),Z3856⟩,⟨(R u82 Z906 82),(R u98 (R Z1745 u66 66) 98),Z2789,Z3985⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4097,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1180 u95 95),(R u98 Z2158 98),(R (R Z3200 u61 61) u64 64)⟩,⟨(R u107 Z556 107),Z1400,Z2341,Z3620⟩,⟨Z718,Z1536,(R u115 Z2632 115),Z3924⟩,⟨Z960,Z1854,(R u127 (R u115 Z2850 115) 127),Z4011⟩⟩,⟨⟨⟨Z343,Z4125,Z343,Z343⟩,Z1247,(R (R u107 Z2219 107) u123 123),Z3325⟩,⟨(R Z613 u68 68),Z1430,Z2369,Z3729⟩,⟨(R Z773 u95 95),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u115 Z2682 115),Z3946⟩,⟨Z1023,Z1904,Z2947,Z4035⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4146,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u18 Z1297 18),(R u107 Z2258 107),Z3465⟩,⟨Z648,(R (R Z1470 u31 31) u61 61),(R u127 Z2424 127),Z3794⟩,⟨(R Z827 u72 72),(R u98 (R u65 Z1689 65) 98),Z2745,Z3966⟩,⟨Z1065,(R Z2008 u104 104),Z2997,Z4053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4078,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1126,Z2109,Z3111⟩,⟨Z541,(R u59 Z1357 59),(R Z2325 u125 125),Z3589⟩,⟨(R Z694 u16 16),Z1514,(R u34 (R u18 Z2560 18) 34),Z3868⟩,⟨(R u82 Z912 82),(R u115 Z1778 115),Z2799,Z3992⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4101,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1213,Z2166,Z3222⟩,⟨Z565,Z1411,Z2345,Z3639⟩,⟨Z722,Z1541,(R (R u115 Z2641 115) u123 123),Z3930⟩,⟨Z964,Z1881,Z2898,Z4016⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4130,(R Z347 u72 72),(R Z347 u72 72)⟩,Z1264,Z2223,Z3337⟩,⟨(R Z617 u68 68),Z1437,Z2375,Z3739⟩,⟨Z804,Z1643,Z2692,Z3951⟩,⟨Z1037,(R u98 Z1936 98),(R (R Z2960 u123 123) u125 125),Z4040⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4150,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u82 Z1319 82),Z2267,Z3493⟩,⟨Z653,Z1479,Z2435,Z3806⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1715 34),(R Z2751 u125 125),Z3971⟩,⟨Z1072,(R u40 Z2014 40),Z3004,Z4058⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
