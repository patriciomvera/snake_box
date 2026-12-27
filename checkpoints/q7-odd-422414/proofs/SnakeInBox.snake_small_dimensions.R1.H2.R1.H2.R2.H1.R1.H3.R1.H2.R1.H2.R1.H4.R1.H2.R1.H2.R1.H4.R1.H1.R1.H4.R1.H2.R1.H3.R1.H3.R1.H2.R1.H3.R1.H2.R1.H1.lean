import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 6913024039) (lf 141838208024582) (lf 141838208024582)) (node (lf 2214846481) (lf 3522847) (lf 2214846481) (lf 2214846481)) (node (lf 1531963) (lf 3219847) (lf 1531963) (lf 1531963)) (lf 1712209)) (node (node (lf 113810124972175) (lf 1925322) (lf 113810124972175) (lf 113810124972175)) (node (lf 58827026571307) (lf 3391803) (lf 58827026571307) (lf 58827026571307)) (node (lf 175925618933792) (lf 117657945423896) (lf 175925618933792) (lf 175925618933792)) (lf 16443416787)) (node (node (lf 47832447049751) (lf 7852679221) (lf 47832447049751) (lf 47832447049751)) (node (lf 1450033) (lf 3244363) (lf 1450033) (lf 1450033)) (node (lf 7047159881) (lf 128653464518686) (lf 7047159881) (lf 7047159881)) (lf 5973401685)) (node (node (lf 102815008792731) (lf 208914994790460) (lf 102815008792731) (lf 102815008792731)) (node (lf 1499191) (lf 3309929) (lf 1499191) (lf 1499191)) (node (lf 7315628109) (lf 113262180548666) (lf 7315628109) (lf 7315628109)) (lf 120410617757850))) (node (node (node (lf 5033287691) (lf 15571148998) (lf 5033287691) (lf 5033287691)) (node (lf 270353) (lf 3162407) (lf 270353) (lf 270353)) (node (lf 1540283) (lf 3473789) (lf 1540283) (lf 1540283)) (lf 5436465169)) (node (node (lf 7674638256168252850312) (lf 1941708) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 10994736881380184383498) (lf 3408193) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 14228750536) (lf 86871887822876) (lf 14228750536) (lf 14228750536)) (lf 1761367)) (node (node (lf 118209782210711) (lf 942167) (lf 118209782210711) (lf 118209782210711)) (node (lf 401455) (lf 3539279) (lf 401455) (lf 401455)) (node (lf 13490512009) (lf 1687630) (lf 13490512009) (lf 13490512009)) (lf 5973286937)) (node (node (lf 103914386186381) (lf 3187075) (lf 103914386186381) (lf 103914386186381)) (node (lf 3691405351) (lf 3506539) (lf 3691405351) (lf 3691405351)) (node (lf 13758980237) (lf 119860592590926) (lf 13758980237) (lf 13758980237)) (lf 761933))) (node (node (node (lf 25840603766799) (lf 7047274537) (lf 25840603766799) (lf 25840603766799)) (node (lf 368681) (lf 3408175) (lf 368681) (lf 368681)) (node (lf 499771) (lf 100065222246416) (lf 499771) (lf 499771)) (lf 114912858316945)) (node (node (lf 1237015) (lf 202317119488048) (lf 1237015) (lf 1237015)) (node (lf 7315267629) (lf 3547567) (lf 7315267629) (lf 7315267629)) (node (lf 118211393167559) (lf 119857237147676) (lf 118211393167559) (lf 118211393167559)) (lf 12617969311018801217558)) (node (node (lf 117659959279767) (lf 712759) (lf 117659959279767) (lf 117659959279767)) (node (lf 1450158) (lf 3318163) (lf 1450158) (lf 1450158)) (node (lf 58829979639883) (lf 1917034) (lf 58829979639883) (lf 58829979639883)) (lf 119311441666201)) (node (node (lf 1288047087694594070) (lf 3482023) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 12349530262) (lf 3482023) (lf 12349530262) (lf 12349530262)) (node (lf 1504246261309030414) (lf 119861129461846) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 193520221224992))) (node (node (node (lf 25840603750407) (lf 1630362445917470794) (lf 25840603750407) (lf 25840603750407)) (node (lf 3825541159) (lf 3162419) (lf 3825541159) (lf 3825541159)) (node (lf 1548444) (lf 86871619387416) (lf 1548444) (lf 1548444)) (lf 133605361377491)) (node (node (lf 47830836387863) (lf 1999091) (lf 47830836387863) (lf 47830836387863)) (node (lf 1360113478899384334) (lf 3293509) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 126457663258823) (lf 113260301500446) (lf 126457663258823) (lf 126457663258823)) (lf 118761685926038)) (node (node (lf 50029859659795) (lf 1908953) (lf 50029859659795) (lf 50029859659795)) (node (lf 7852171315) (lf 3490145) (lf 7852171315) (lf 7852171315)) (node (lf 128656686547147) (lf 117659958689846) (lf 128656686547147) (lf 128656686547147)) (lf 1558296054712647706)) (node (node (lf 87971601793166) (lf 3359007) (lf 87971601793166) (lf 87971601793166)) (node (lf 3825655833) (lf 3211639) (lf 3825655833) (lf 3825655833)) (node (lf 114363102478534) (lf 126458467762266) (lf 114363102478534) (lf 114363102478534)) (lf 1892455)))) (node (node (node (node (lf 2617434119) (lf 6912794663) (lf 2617434119) (lf 2617434119)) (node (lf 270367) (lf 3178789) (lf 270367) (lf 270367)) (node (lf 1414163272303001642) (lf 3375485) (lf 1414163272303001642) (lf 1414163272303001642)) (lf 5436465229)) (node (node (lf 113811198713999) (lf 1941613) (lf 113811198713999) (lf 113811198713999)) (node (lf 58827831894059) (lf 3522875) (lf 58827831894059) (lf 58827831894059)) (node (lf 178126521466952) (lf 119856968712216) (lf 178126521466952) (lf 178126521466952)) (lf 14832836821)) (node (node (lf 100615985504407) (lf 1675403390463148084) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719405) (lf 3359055) (lf 3288719405) (lf 3288719405)) (node (lf 14027399367) (lf 1425454) (lf 14027399367) (lf 14027399367)) (lf 5973401673)) (node (node (lf 120409073885339) (lf 208914994659388) (lf 120409073885339) (lf 120409073885339)) (node (lf 3825655859) (lf 3342697) (lf 3825655859) (lf 3825655859)) (node (lf 14027432139) (lf 119859250413626) (lf 14027432139) (lf 14027432139)) (lf 1810525))) (node (node (node (lf 2885902347) (lf 1892550) (lf 2885902347) (lf 2885902347)) (node (lf 88521357631641) (lf 3326247) (lf 88521357631641) (lf 88521357631641)) (node (lf 12617998490) (lf 3539325) (lf 12617998490) (lf 12617998490)) (lf 663629)) (node (node (lf 1812127763) (lf 202317388120144) (lf 1812127763) (lf 1812127763)) (node (lf 4094009387) (lf 3473729) (lf 4094009387) (lf 4094009387)) (node (lf 1630279) (lf 1277980) (lf 1630279) (lf 1630279)) (lf 5973401671)) (node (node (lf 100066162573463) (lf 942135) (lf 100066162573463) (lf 100066162573463)) (node (lf 401453) (lf 3359063) (lf 401453) (lf 401453)) (node (lf 14564335817) (lf 1753174) (lf 14564335817) (lf 14564335817)) (lf 14564384981)) (node (node (lf 121508719730843) (lf 3293443) (lf 121508719730843) (lf 121508719730843)) (node (lf 3691307031) (lf 3375473) (lf 3691307031) (lf 3691307031)) (node (lf 8707854109071898132620) (lf 126457662455886) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 761885))) (node (node (node (lf 43433863553039) (lf 1621353597059530792) (lf 43433863553039) (lf 43433863553039)) (node (lf 434217) (lf 3457327) (lf 434217) (lf 434217)) (node (lf 499765) (lf 113259361976336) (lf 499765) (lf 499765)) (lf 114912858284177)) (node (node (lf 17044108140563) (lf 1990771) (lf 17044108140563) (lf 17044108140563)) (node (lf 7315365933) (lf 3178821) (lf 7315365933) (lf 7315365933)) (node (lf 127008023060679) (lf 126454307012636) (lf 127008023060679) (lf 127008023060679)) (lf 119311441748167)) (node (node (lf 48932092846103) (lf 1684408939645157430) (lf 48932092846103) (lf 48932092846103)) (node (lf 11289920813158069854226) (lf 3375457) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 12175256455500821782538) (lf 1982578) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 14564384921)) (node (node (lf 1288047087694594062) (lf 3514795) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 1499286) (lf 3506545) (lf 1499286) (lf 1499286)) (node (lf 1504245711217672206) (lf 126458199326806) (lf 1504245711217672206) (lf 1504245711217672206)) (lf 193520221159456))) (node (node (node (lf 43432789794823) (lf 1630362445917470762) (lf 43432789794823) (lf 43432789794823)) (node (lf 7046766631) (lf 3309875) (lf 7046766631) (lf 7046766631)) (node (lf 175925887434800) (lf 1245208) (lf 175925887434800) (lf 175925887434800)) (lf 119861130461395)) (node (node (lf 47832447000599) (lf 1990866) (lf 47832447000599) (lf 47832447000599)) (node (lf 1360112928808026126) (lf 3342661) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 1646665) (lf 117658348077086) (lf 1646665) (lf 1646665)) (lf 118761685827734)) (node (node (lf 32437673615371) (lf 1908921) (lf 32437673615371) (lf 32437673615371)) (node (lf 4094107701) (lf 3514795) (lf 4094107701) (lf 4094107701)) (node (lf 128657491853515) (lf 119858981978166) (lf 128657491853515) (lf 128657491853515)) (lf 1558296054712582170)) (node (node (lf 87971601760398) (lf 3408159) (lf 87971601760398) (lf 87971601760398)) (node (lf 3825639449) (lf 3252619) (lf 3825639449) (lf 3825639449)) (node (lf 114363102478478) (lf 128657491050586) (lf 114363102478478) (lf 114363102478478)) (lf 7047274595)))) (node (node (node (node (lf 13423018121) (lf 15571148998) (lf 13423018121) (lf 13423018121)) (node (lf 270365) (lf 3309861) (lf 270365) (lf 270365)) (node (lf 1414163272303001626) (lf 3391869) (lf 1414163272303001626) (lf 1414163272303001626)) (lf 5436465225)) (node (node (lf 113811198828687) (lf 893035) (lf 113811198828687) (lf 113811198828687)) (node (lf 58827026554891) (lf 3350935) (lf 58827026554891) (lf 58827026554891)) (node (lf 1679561) (lf 126454038577176) (lf 1679561) (lf 1679561)) (lf 16443449557)) (node (node (lf 118208171548823) (lf 16443662549) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719401) (lf 3457359) (lf 3288719401) (lf 3288719401)) (node (lf 14564270279) (lf 1490998) (lf 14564270279) (lf 14564270279)) (lf 5973401625)) (node (node (lf 120409073901723) (lf 208914457788476) (lf 120409073901723) (lf 120409073901723)) (node (lf 3825655847) (lf 3359083) (lf 3825655847) (lf 3825655847)) (node (lf 14832738507) (lf 126456320278586) (lf 14832738507) (lf 14832738507)) (lf 761947))) (node (node (node (lf 13691486349) (lf 1908841) (lf 13691486349) (lf 13691486349)) (node (lf 88521357631633) (lf 3309867) (lf 88521357631633) (lf 88521357631633)) (node (lf 1532058) (lf 3383707) (lf 1532058) (lf 1532058)) (lf 663625)) (node (node (lf 3422740499) (lf 202317388120112) (lf 3422740499) (lf 3422740499)) (node (lf 7315234859) (lf 3506497) (lf 7315234859) (lf 7315234859)) (node (lf 47834058006599) (lf 100066027552796) (lf 47834058006599) (lf 47834058006599)) (lf 5973401623)) (node (node (lf 117658348617879) (lf 843863) (lf 117658348617879) (lf 117658348617879)) (node (lf 401449) (lf 3359067) (lf 401449) (lf 401449)) (node (lf 15638143177) (lf 1785946) (lf 15638143177) (lf 15638143177)) (lf 119311441764505)) (node (node (lf 1302559) (lf 3326211) (lf 1302559) (lf 1302559)) (node (lf 11437233557518980268054) (lf 3408241) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 1504246261309063238) (lf 128656685744206) (lf 1504246261309063238) (lf 1504246261309063238)) (lf 121510733455517))) (node (node (node (lf 25840603750411) (lf 1925227) (lf 25840603750411) (lf 25840603750411)) (node (lf 160532187676712) (lf 3506479) (lf 160532187676712) (lf 160532187676712)) (node (lf 499757) (lf 119856431841296) (lf 499757) (lf 499757)) (lf 1728595)) (node (node (lf 17044108140551) (lf 64329148424243) (lf 17044108140551) (lf 17044108140551)) (node (lf 1360113478899417126) (lf 3195205) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 127008023109831) (lf 1294366) (lf 127008023109831) (lf 127008023109831)) (lf 118211661586583)) (node (node (lf 1269787) (lf 2007257) (lf 1269787) (lf 1269787)) (node (lf 11289920815357093109778) (lf 3408225) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 12175328519691929477130) (lf 102266795671606) (lf 12175328519691929477130) (lf 12175328519691929477130)) (lf 1794139)) (node (node (lf 1288047087694561294) (lf 3547567) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 1515577) (lf 3539313) (lf 1515577) (lf 1515577)) (node (lf 114912858267791) (lf 128657222615126) (lf 114912858267791) (lf 114912858267791)) (lf 193519952724000))) (node (node (node (lf 43433863667727) (lf 1630362445917274154) (lf 43433863667727) (lf 43433863667727)) (node (lf 3825606697) (lf 3359031) (lf 3825606697) (lf 3825606697)) (node (lf 175925887434784) (lf 100065759117336) (lf 175925887434784) (lf 175925887434784)) (lf 7852466261)) (node (node (lf 47830836371475) (lf 2007157) (lf 47830836371475) (lf 47830836371475)) (node (lf 1441967) (lf 3162443) (lf 1441967) (lf 1441967)) (node (lf 5973286983) (lf 119857371365406) (lf 5973286983) (lf 5973286983)) (lf 118211594469526)) (node (node (lf 50029859659787) (lf 134155989614776) (lf 50029859659787) (lf 50029859659787)) (node (lf 7852204085) (lf 3539297) (lf 7852204085) (lf 7852204085)) (node (lf 5436448843) (lf 126456051843126) (lf 5436448843) (lf 5436448843)) (lf 120960977617098)) (node (node (lf 1318945) (lf 3473695) (lf 1318945) (lf 1318945)) (node (lf 3825541145) (lf 3342711) (lf 3825541145) (lf 3825541145)) (node (lf 114363102445710) (lf 128658296356966) (lf 114363102445710) (lf 114363102445710)) (lf 7047274567)))) (node (node (node (node (lf 1812062219) (lf 1900775) (lf 1812062219) (lf 1812062219)) (node (lf 270361) (lf 3326245) (lf 270361) (lf 270361)) (node (lf 1414163272302936090) (lf 3416479) (lf 1414163272302936090) (lf 1414163272302936090)) (lf 663631)) (node (node (lf 7674638247921714299016) (lf 1941738) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 10994520702001000833034) (lf 3375425) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1745097) (lf 128653061865496) (lf 1745097) (lf 1745097)) (lf 16443482325)) (node (node (lf 118209782161559) (lf 942183) (lf 118209782161559) (lf 118209782161559)) (node (lf 3288719377) (lf 3490127) (lf 3288719377) (lf 3288719377)) (node (lf 15638012103) (lf 1523770) (lf 15638012103) (lf 15638012103)) (lf 5973385241)) (node (node (lf 119857371906203) (lf 3162371) (lf 119857371906203) (lf 119857371906203)) (node (lf 3825655831) (lf 3391851) (lf 3825655831) (lf 3825655831)) (node (lf 15906480331) (lf 128655343566906) (lf 15906480331) (lf 15906480331)) (lf 761941))) (node (node (node (lf 1171471) (lf 7047274569) (lf 1171471) (lf 1171471)) (node (lf 88521357598865) (lf 3359023) (lf 88521357598865) (lf 88521357598865)) (node (lf 1548349) (lf 1179664) (lf 1548349) (lf 1548349)) (lf 663569)) (node (node (lf 5570224147) (lf 202317387923504) (lf 5570224147) (lf 5570224147)) (node (lf 4094042157) (lf 3522881) (lf 4094042157) (lf 4094042157)) (node (lf 47834057990151) (lf 113260167282716) (lf 47834057990151) (lf 47834057990151)) (lf 5839052823)) (node (node (lf 117659959230615) (lf 843831) (lf 117659959230615) (lf 117659959230615)) (node (lf 401425) (lf 3391835) (lf 401425) (lf 401425)) (node (lf 1663051) (lf 1884262) (lf 1663051) (lf 1663051)) (lf 14564384969)) (node (node (lf 17044242358287) (lf 3350935) (lf 17044242358287) (lf 17044242358287)) (node (lf 1507511) (lf 3457393) (lf 1507511) (lf 1507511)) (node (lf 1504246261309063182) (lf 133054732320846) (lf 1504246261309063182) (lf 1504246261309063182)) (lf 121510733389981))) (node (node (node (lf 43432789794827) (lf 59930564976683) (lf 43432789794827) (lf 43432789794827)) (node (lf 10847144912192706764806) (lf 3522863) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 499741) (lf 126453501706256) (lf 499741) (lf 499741)) (lf 133605092925651)) (node (node (lf 30238650343447) (lf 16376553682) (lf 30238650343447) (lf 30238650343447)) (node (lf 1360113478899417102) (lf 3227973) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 117661570236615) (lf 100066161770526) (lf 117661570236615) (lf 117661570236615)) (lf 118761685926086)) (node (node (lf 32437673615379) (lf 2007225) (lf 32437673615379) (lf 32437673615379)) (node (lf 3825639475) (lf 3473761) (lf 3825639475) (lf 3825639475)) (node (lf 129206509478091) (lf 113261912113206) (lf 129206509478091) (lf 129206509478091)) (lf 51133398212635)) (node (node (lf 87971601793174) (lf 3383707) (lf 87971601793174) (lf 87971601793174)) (node (lf 3825655849) (lf 3309941) (lf 3825655849) (lf 3825655849)) (node (lf 113813078204559) (lf 133055269191766) (lf 113813078204559) (lf 113813078204559)) (lf 194621209362531))) (node (node (node (lf 96217938927759) (lf 1933547) (lf 96217938927759) (lf 96217938927759)) (node (lf 7046897705) (lf 3359035) (lf 7046897705) (lf 7046897705)) (node (lf 175925887369248) (lf 113259898847256) (lf 175925887369248) (lf 175925887369248)) (lf 14564368595)) (node (node (lf 30238650327047) (lf 7852679253) (lf 30238650327047) (lf 30238650327047)) (node (lf 1433742) (lf 3195211) (lf 1433742) (lf 1433742)) (node (lf 7047094345) (lf 126454441230366) (lf 7047094345) (lf 7047094345)) (lf 1777753)) (node (node (lf 50031738740763) (lf 208914994790492) (lf 50031738740763) (lf 50031738740763)) (node (lf 7852236853) (lf 3309923) (lf 7852236853) (lf 7852236853)) (node (lf 7315529805) (lf 128655075131446) (lf 7315529805) (lf 7315529805)) (lf 120960977617050)) (node (node (lf 2214846489) (lf 3490079) (lf 2214846489) (lf 2214846489)) (node (lf 12416639129) (lf 3187075) (lf 12416639129) (lf 12416639129)) (node (lf 113813011087502) (lf 133056342933606) (lf 113813011087502) (lf 113813011087502)) (lf 7047274535)))))
set_option maxRecDepth 65536 in
private def p2568065 : Prog := (q (q (q (q (q (q (q (q (w 0x4a20dbc199036d 0xc3413c43818296 0x1c21c1c2a704f3 0x6440bd438580be) (w 0xe2613a82ae870f 0x9fc09082730559 0x7460e8812884e7 0x7d213fc30d051d)) (q (w 0x9e4169438b8106 0xa7e186829e871b 0xbaa0b1c1630701 0x64c0944381861a) (w 0x9d414041918322 0xe3e06481208327 0xe4614982f104f9 0x34c14182ff0531))) (q (q (w 0x44408d40d3812a 0x50c0a581ba8237 0x9c414980b88287 0x58a0a5c07504fa) (w 0xe0c03a4163833e 0xb6c16c4293823e 0x7cc1c9c2ad0533 0xb1617882c4872b)) (q (w 0xa9c13b828f0171 0x5c2178c11f051f 0x9de16982770586 0x5c414a82db058d) (w 0xe340f942958172 0xc1418382a8858f 0xb3618682cc872f 0xd321ccc3070541)))) (q (q (q (w 0xd6a1cdc34700c6 0x7421b8c37104a2 0xc3414e41d1839a 0xb2e18682ca853b) (w 0xabc118827505e9 0xcdc128833a855f 0xa5e13a8296873b 0xc12165c2cb05a5)) (q (w 0x3fc0784305860e 0x48a1d0c043073f 0x9bc14343a38566 0xc34161426f812a) (w 0xb3a1d2c2d3050f 0x4c40be42cf860e 0xb16162827c874f 0x1d21d4c07502e2))) (q (q (w 0x91c1bb43ab84e6 0x9c41774377849a 0xc3618682e4875b 0xb921d7c28f0241) (w 0xb9610d822d0702 0x22e022808b00ed 0x77c0f0816502b1 0xec617f826682b3)) (q (w 0xece04a80010506 0x21dac0a1014a 0xa42133c26904ce 0xa8a134c2a1060e) (w 0xa7c181427584ea 0xa8e1c082c28543 0x9c617782710555 0xc1c17342c38242))))) (q (q (q (q (w 0xaf617f82bc85cf 0xbbe09181530566 0x782183c22504c9 0x89411743818332) (w 0x5fe09a817e876f 0x6ea0d1c1a30251 0xec4159416382c6 0xbca159c1230002)) (q (w 0x69c11b42db85b6 0xec60088310834f 0xee60f0816503bd 0x121ddc2250431) (w 0xe340fa40058292 0x6f609a81bc8293 0x1ea1c6c1e503b5 0xb6c16c408f811e))) (q (q (w 0x5260a4807085b3 0x48a16dc1870455 0xe5c13242bb8576 0xefe1228236877b) (w 0x48a1e0c187045d 0x4dc10242b7856e 0xae615c81228787 0xac4018828100e9)) (q (w 0x5bc1d281f28503 0x9de13b81f48563 0x482150c2a104c5 0x9ac00043a581f2) (w 0x6136800084d7 0x252136c2830129 0xad40914095850a 0xa0e17c82528247)))) (q (q (q (w 0xa22129c2fd04a5 0xc0415f428585fe 0x48e18081228513 0x9aa15ac2fb056d) (w 0xb4415c426b85a2 0xa2e152828a856f 0x8ba000c2a50001 0x8ea152c11f04e2)) (q (w 0x1ca0d0c2390342 0x5ce0b982b9858a 0x9ba0adc15b02f1 0x4b41594179822a) (w 0x9c408f412d825e 0x65411b412f8222 0xafe10682088567 0x47215cc2b902dd))) (q (q (w 0xb82162c0710706 0x89411542d1856e 0xabe157812085f3 0x6ea17dc0450375) (w 0x240aa42fd8266 0xb8a004c17102da 0x51c103415584de 0xb1c03842e38416)) (q (w 0xbfe07a811c858f 0xaf600482bd0745 0x4a2168c2d10425 0x4720e5c1cf0396) (w 0x44408f43018222 0xe7e023839e878b 0x3c2097c12f0461 0xa6417440f185fe)))))) (q (q (q (q (q (w 0xbfe0c382f885d3 0x1e6010808d00f1 0x9ba12ec0f504b9 0x90a1e3c0cb019a) (w 0x68a121c2b705ee 0x674121416582ca 0x37e132825f01be 0x56a0abc157070d)) (q (w 0xb640fa41318262 0x54c10c415b8456 0x67616c823082a7 0x7d20d1c1d105f5) (w 0x6ac0fa41d1833a 0xb2416e82f782e2 0xcb608b832c85f7 0xf121c3c24706b9))) (q (q (w 0xf121e4c1e5072a 0x9c41db43bd877a 0x15c02d80008797 0xf3e089811c879b) (w 0x44c08e80dd04c5 0x30c062826c81bb 0x16402e826a87a3 0x6940cf823687a7)) (q (w 0x58e0b1817c833f 0xeca0d2c1990475 0xf2c1e243b38156 0x9a408143cb819e) (w 0xf5609a820a84d3 0xe921ebc1330251 0x58c0de43a58192 0x4c209ac13502fe)))) (q (q (q (w 0x882098c1250286 0xdaa0a1c21f02ce 0x56a0b1c357049e 0x93c1ac415b830e) (w 0x9441ae4167849a 0xeaa0b3c16706e6 0x324161417f806e 0x886127833e837b)) (q (w 0x8a410f42c3866e 0x9ac14642298286 0x19408640a7814e 0xa8e151816e867f) (w 0x82a09bc2e3026d 0x5440b643d98256 0xf6e0a8816e82db 0xcc21eec04901e5))) (q (q (w 0x81a198c1e503d6 0x8f415943df841a 0xf8611283408567 0x41a1f1c18703e5) (w 0x9fc14f80b7000e 0x79419e40078146 0x5340a28204867b 0xb4604d82d0828b)) (q (w 0xd5a1f2c18706ad 0x61c0fa43e7803a 0x8e011834287d3 0xc1a024c0490695) (w 0x84a1f5c2d5060a 0x4dc105415582aa 0xfae1f583e2826f 0xaea1f6c0350001))))) (q (q (q (q (w 0xacc13143ef878e 0x6bc03a42b383b2 0x10401b8320835f 0xc7401c83588643) (w 0x5340db40398642 0x69c0944147828e 0x6640ef83b9028e 0x536064811e828f)) (q (w 0x26e0ff809b0425 0xeaa0a5c01d0295 0x3ba008c0c70022 0xada0d3c23904ae) (w 0x44c0bc425783ce 0xade07a80ee82f3 0xc860f481e70575 0x2d212bc1e904ad))) (q (q (w 0x27c0aa426984d2 0x7d204fc22d031a 0x5560c6822b0282 0x3ba03cc06100f1) (w 0x61c177422b84b6 0x5540f281e903ce 0xeb414c8307076e 0xaa415582ad060a)) (q (w 0x1c212dc225023e 0x30405e42ef8062 0xfc60f281f286b3 0x66a1f9c05b04cd) (w 0x76a0cdc23b0342 0xaca0edc265042e 0xfc2159c305059e 0x79416342cf831e)))) (q (q (q (w 0x62c1f743f180be 0x474071810487df 0x2d4074810287eb 0x9a2074c27f053e) (w 0xa9c08d80e301ca 0xfca071c11101d2 0x5413540e980ae 0x4fc10940158032)) (q (w 0x2bc059822f045a 0x2ce01c833a815f 0xaca08dc391016d 0x872134c1e500be) (w 0x28c112800704b6 0x32408f82a7061a 0x4c05b40078222 0x4ac10440c7818e))) (q (q (w 0xa1c0d781708413 0x6be16e82d30326 0x7d40d681ab0751 0x79413141ab835e) (w 0x96e08b832e835f 0x98e0c781870625 0xc72135c01907a5 0xf9c19b42b384a2)) (q (w 0xe401d83188627 0x7403a403b8352 0xe4606483c08677 0xea61c882d907c5) (w 0xb6e1f182d905b5 0xf060c3819d07c5 0xc521f3c1510719 0x3ac05c43f383ca))))))) (q (q (q (q (q (q (w 0xe3a075c2a704fe 0xc5a1fbc3e30726 0x7ca1fcc311049e 0x35c08243fb83c6) (w 0xffe127836487fb 0x52a200c25106ad 0xeaa072c0e501ce 0x3ae072812101d6)) (q (w 0x9e41cc82a707e9 0x8941b6414b84f6 0xdcc124837e87eb 0x7941bd437386ee) (w 0xd14125835286ef 0xdfe125838686f7 0xc621c3c24706f9 0xc92201c083010e))) (q (q (w 0xcba192c31d049e 0xfd4132432f83d6 0xdac123836e880b 0x2e4101817086d7) (w 0xbd41758297050e 0xdbe021831a8407 0x4201dc0e10075 0x24405740118102)) (q (w 0x23e00f808e8103 0xcaa023c0470695 0x124079409180c2 0x20e0418334815f) (w 0x7f60fe81ff0529 0x1ea042c0850121 0xab4078407b8042 0x9601280be8123)))) (q (q (q (w 0x3c61c780c9051d 0x2ca147c0c90459 0xf5c0db403b8076 0xa5605f83428167) (w 0x7621ebc3ff06a9 0xa8c1db43ff80be 0xd6c12783788547 0x38e05180e2880f)) (q (w 0xdf61af824f06f9 0xc02016c02d01a5 0x741a140d3872e 0x102e16a83e28813) (w 0x5b417f812b057d 0xc0c1848287075a 0xda20b6c307030e 0x5441dd42bf830e))) (q (q (w 0xc260c3833885ff 0x22a1cbc3970299 0xe5c183408b80c2 0x103607c83f6872f) (w 0xe601c803b066d 0xee00e80c901d5 0x71e0e381c90575 0x5c20e4c2b70239)) (q (w 0x3fc07742098412 0x7cc0b0822e881f 0x5860c582d305d6 0x1d2208c0630219) (w 0x2641d9411b8236 0x2dc015800b0006 0xa5c03a80730172 0x204cc0db0326))))) (q (q (q (q (w 0x2dc01580030016 0x9fc19d80730172 0x47a001c01d04f2 0x2661c481210132) (w 0x53213bc18704ed 0x32404c4297822e 0xba617482fe8767 0xaba17fc24706c9)) (q (w 0x33c11742af8192 0xa8e0a882a2819f 0x1ca209c1e503e1 0x9441af427384e6) (w 0x74075437586ea 0x10560f283e281d7 0xd2a20bc2490695 0x70c15d441984a2))) (q (q (w 0x7140fa41c18382 0x2d606480b48837 0xe4220ec24706a5 0x5fa0a6c14d04e2) (w 0x9241a9417f81f2 0x360b4800c84e3 0x9c20b4c117072d 0x9c60d481d50336)) (q (w 0x6be1ff8235035d 0x5b203fc07f02fd 0x9341a7416d83ca 0xc8c01b835a82ff) (w 0xd3c1278344846b 0x107e0f2836887ff 0x8c4116818707e9 0xef608883bc8843)))) (q (q (q (w 0x7c40fa81850641 0x374058826c830b 0x47c08e809d04ca 0x2c620e8378813b) (w 0x8ba067c189019d 0x57c10c42658192 0x7340dc415d82ba 0xa84083415f832e)) (q (w 0x73612c8204820f 0x5160cf81450251 0xe120cfc1170665 0x742102c3010706) (w 0xe4c1f441d18192 0x8409a4219871e 0x8de12a8236826b 0x52a12cc05500ed))) (q (q (w 0x6941a9414b8222 0xd3a150c24b04db 0x6cc0e64333849e 0xccc1258353046e) (w 0xd420d9c2510696 0x7c05f4007800e 0x61c0b683cb062a 0xd441a481110666)) (q (w 0xccc0d2822907aa 0x9441a5824b06a6 0x6760ce81f2803f 0x77c0a781e30561) (w 0xfec0ee41a583c2 0xae413c814f05a6 0x53e0d2805500e6 0x7bc0f681cb0165)))))) (q (q (q (q (q (w 0x72e1348352834b 0x10120e6c23b06a5 0x44408241dd84b6 0x6641a941e180be) (w 0x7b611c83528333 0xd4a0cbc19706a5 0xe041a941ef848a 0x6860d08352846f)) (q (w 0xd4a0dbc1b706a5 0x66c1a94147828e 0x8e6119837a8337 0xdaa11dc23306e5) (w 0x2cc1a942458466 0x69e0d383528167 0x2c2134c3bf06a5 0x5141a940b18466))) (q (q (w 0x57e0af8352828b 0x4620d2c1a506a5 0x562030c10900c2 0x5b41a641598332) (w 0x8a4087835102b2 0x941a783490216 0x186030824f0496 0x18603083dd0689)) (q (w 0xfba04fc09f045d 0x21c18d410b831a 0x5b61438208821f 0x2a2044c089061d) (w 0x8941d440a9815a 0x91c0d340ad83ca 0x1341ea8209869e 0x8bc0bf8046845f)))) (q (q (q (w 0x103c02640478416 0x144023c047036a 0x1461f981f2809b 0x11c117c3d507fd) (w 0x9441a24047809a 0x1260248046809b 0xd3a119c025008d 0x744106824d040e)) (q (w 0x11c1b781c5010e 0x12611983430092 0xb2c0d841818302 0x23400641b183ea) (w 0x5ec00280270052 0x63c187802102fa 0x8cc0c080d10092 0x8bc002c0470086))) (q (q (w 0xedc16c82ce801b 0x14006804e8043 0x9e026834a801b 0x11c0068045000a) (w 0x360c78020800b 0x861be840707f2 0x1ca014c1790239 0xfb2023c01700ba)) (q (w 0x2fc20440498066 0x3c1a48335009f 0x4a40a282fc811b 0x3440cb81b881a3) (w 0x1c2068c143028a 0xbda08ec07504d6 0x9b41a541438592 0xc020a2c24d048e))))) (q (q (q (q (w 0x20a0bdc1e5072a 0x9b40b34085810a 0x77a0c0c37f02fb 0x7f411841d18332) (w 0x2c08241df8406 0x71c209400b8206 0x4160c3814e8207 0xd320a7c22505b5)) (q (w 0x5d40b541fd83ca 0xa841a2416b82ee 0x57a0bac08307ba 0xd14043831b0496) (w 0x114087408787ba 0xcca043c08702bf 0x57c1ee8345026a 0x3440518350826b))) (q (q (w 0x4e40f28111020e 0x23c1a181d30376 0x23c11e81ec811f 0x5d4125834d024a) (w 0x4d41a383dd068a 0x57c087807d04b2 0x4a40998332811f 0xf741a2810f0346)) (q (w 0x20c044808f010e 0x23e0cb8268810f 0x43c022808500ed 0x116043808300fa) (w 0xc6c0308343081a 0xd241ee83450116 0x1de19f81fd00f2 0x3240c383c90699)))) (q (q (q (w 0xd14022824b04da 0x8bc1a18349068e 0xd141a3801f07ba 0x1de03b83dd008a) (w 0x2e2042c0310121 0xf9c1b340878192 0x28e01880f28123 0x28e05182b70409)) (q (w 0xc402080d10695 0x1061ea834a8063 0x2e60c181e903e5 0x9bc083c1c70309) (w 0x3ca099c0b901f6 0x741d94135836a 0xfc03a41398686 0xc140d781e0807f))) (q (q (w 0xa9c154829f059a 0xe9c094415f8222 0x57c0e441758322 0x57e1b0841f0222) (w 0x4820bbc2bf030e 0xd641184183819a 0xeb409c8207041a 0x7940f982dd05ae)) (q (w 0x6c03a413986c6 0x16e02d83cd0092 0x71c02d82ef01e5 0xe2c05c839f0646) (w 0xa9c15682790532 0x4e405181110392 0x3ce0af836880b7 0x5dc079805b082d)))))))) (q (q (q (q (q (q (q (w 0x61c1b0405b8472 0x7240e582a881e7 0x4e615f80f30222 0x3741e383df0781) (w 0xb7416a8389060a 0x794138825303e6 0x28c07081f906c2 0x50417c80088147)) (q (w 0x261448123027a 0x6c1d180e900e1 0xa0c0a181c3035a 0x7cc05c81e70012) (w 0xa1c1d682990716 0xaac156838904f2 0xda408881c9054e 0x38409c80a306c6))) (q (q (w 0x1012004c05b03f2 0xe1401880e701a6 0x107c088805f0296 0xf9415f80f3030e) (w 0x28e07b818280bf 0xb8404a80810139 0x16406e83d304ce 0xfe00d803e8103)) (q (w 0x2040488031058d 0xc1402380a3007e 0xe240c982cd075a 0xb7416982d705aa) (w 0xd841aa81e503e6 0x39c1f8403183f2 0x17c018834502f6 0x26004805b069a)))) (q (q (q (w 0xf8c1f882990109 0xc608881e5030e 0x2c4004824505fe 0x7ec174403f8012) (w 0xd9c0f2814f03e6 0x16e1b2836101e6 0x35c01640318062 0x9d4180838503c2)) (q (w 0x33406583890326 0xfd418383bd0616 0xc41b6841f0222 0x24114805b01c2) (w 0xdfa016c34d007e 0x102a018c02d0012 0x58c08881e50396 0x24018840707ae))) (q (q (w 0x3c05f4009805a 0xc6064812e805b 0x6fc16482810371 0xb40c3827702e2) (w 0xfe105812b026a 0xfc1a181870061 0x105c1038347041a 0x79c120810a8063)) (q (w 0x101413082f90842 0x81c18283ad041a 0x8940e482a90556 0xc4114836d0222) (w 0x73c0594031868e 0x13a01fc125024e 0x664027c105001e 0x17e11583c280b7))))) (q (q (q (q (w 0x61c064809905f5 0x16c02f4081803a 0x16e17180090062 0x3640fb800b02a5) (w 0xad412182df0582 0x5540f481e704ae 0xeb414c840504c2 0xab414f830d060a)) (q (w 0x72415382a90556 0x16c1b6811107ea 0x7e41a380310452 0xd3a005c00903aa) (w 0x2e0058031848e 0x2402dc1990209 0x17e036808d0016 0xf3409681c10361))) (q (q (w 0x5c00d805700de 0xf1c1cc83fc80af 0x1c416281c104f6 0xb40d5406d8292) (w 0xb602f834b030e 0x16a02fc12b036d 0x2041a5405b803a 0x2c016834300b6)) (q (w 0xd14005c3490012 0x9b4004402d8496 0x4ec1e1405b805a 0x40ad8321041a) (w 0x15c036803d035a 0x79c0f481cd032a 0xdd411283eb054a 0x6c1aa81110452)))) (q (q (q (w 0xf941a581ab002e 0x16c1a5825106ae 0xafa000c02d0016 0x10200bc1f50826) (w 0x2f41a1403d8492 0x9601283428083 0xd0a00fc01f0685 0x1141a5405780c2)) (q (w 0x18603b831680b7 0x27a036c25100b5 0x45404f40818446 0xf540004085844a) (w 0x24619982510696 0x4c0c4821702dd 0xcd2009c0c7019e 0x7e1a3801f0122))) (q (q (w 0x79c1bb805f0579 0x2e40d983c90282 0x10840c383e907c6 0xeb414c83d506da) (w 0xa9c15582ad050e 0x9441a583c501c6 0x7c1a3824b0192 0x7e03683330452)) (q (w 0x63c1e5405f868a 0x8a41a88347061e 0x20a011c2950046 0x16a011c023004a) (w 0x10c03d40258492 0xf540cd4043821e 0x1ee0a2834e80db 0x2d40ff820105c9)))))) (q (q (q (q (q (w 0x37c0f840918192 0x62c14c8305013b 0x67417982ed031a 0xbc0ec409f845a) (w 0x5413c82cd023a 0x27200ac01907a6 0x66169830302c2 0x6413f8015010d)) (q (w 0x7fc108820f012a 0xbe08a8113013e 0x212003c0070045 0x1c1a3402381b6) (w 0x20e04180078452 0xd1403e80430111 0x1e0418007003e 0x1c00f802d066d))) (q (q (w 0x24000817c805b 0x6003801f066e 0xb4004c00b0669 0x24000400b800e) (w 0x17c1ee80070016 0x40bf834a8003 0x60038001026e 0x7c1a2840f021d)) (q (w 0x2e408340018002 0x260808000800f 0x2005c10d0001 0x194000401f80c6) (w 0x10e0848000805b 0xe6a02fc00901a9 0x2405340638012 0x1f6045800080cb)))) (q (q (q (w 0x2041c4110001 0x240544085867e 0x1e603c80008013 0x59a000c0570001) (w 0x4640214057808a 0x192044c083010f 0x5ac09440658156 0x89c14a81bb0262)) (q (w 0x1ac0348255000a 0x7b40e6819b0342 0x16005804300ce 0x19e044837f0452) (w 0x87400d805900c9 0xc3402383db071a 0xb4c0c98287059a 0x7940f983eb05ba))) (q (q (w 0x101c0c3822502a2 0xb0c114816306fa 0x82402b808900ce 0x411d819a8037) (w 0x5ca00dc01b010a 0xd44046815107b2 0x6c0318349066a 0x9c41b8401b80aa)) (q (w 0x46400f8004808f 0x2c11c82290086 0x8a400d8086800b 0x16a002c0050016) (w 0x16002801b809a 0xcd2021c0470695 0x3d4201800f04e6 0x15402080c101fe))))) (q (q (q (q (w 0x1407782950016 0x140008416800b 0x1400080268017 0x400581a68003) (w 0xa9c106816c8003 0x2ea002c38f055e 0x45c152400b876a 0xadc00240418192)) (q (w 0x3c2002c01d030e 0x8e06482f10046 0xb4411f81e704bd 0x9940aa80230316) (w 0xb7417a830b0842 0x141a440238132 0x8a002c0010472 0x741c38247044a))) (q (q (w 0x400282450192 0x20c19440058452 0x8941d48041067a 0x8a41a083390612) (w 0xa2002c001000a 0x1c06180c50266 0x2ea011c2a705a6 0xa2c0248097014a)) (q (w 0x25c0054029806a 0x2e06283d1050a 0xe2400580fb079d 0x314014800705ba) (w 0x1cc19d802b006a 0x9fc00e802304f2 0xf4002400b8046 0xcaa002c0250062)))) (q (q (q (w 0x7ac0b44023852e 0xd3420a8348804b 0x1412480ae8053 0x12c06840058472) (w 0xc600281a68057 0x3241d582510625 0x87a01ec0390696 0x2ac06d83ad0102)) (q (w 0xcec08d829304fa 0x406481f9003a 0xc7c07c83568083 0x401e8041008f) (w 0x140158039066a 0xc003402b8806 0xa9c0648163064a 0xb0c1c782ad0532))) (q (q (w 0xe20180010056 0x3941ae83e503bd 0x11c00080c9003a 0xc6407c8336800f) (w 0x100c0158003000e 0xa8c1ad40038062 0xec1af826d07ca 0x400e80050192)) (q (w 0x107c06f8016800f 0x55402a818b02b2 0xeb414c8071076e 0xaac1568279060a) (w 0xfd41d282a70552 0x100c00280010192 0xc7c01b800306da 0x100c001800706ae))))))) (q (q (q (q (q (q (w 0x3f40508132800f 0x9e41d5811b05a6 0xd5c18e80750016 0xe41ba82510626) (w 0xc0fc80070696 0x59a005c4030002 0xe42003c00b000e 0xc00083e1037a)) (q (w 0xcdc07c83390806 0xe01880070632 0xfda003c02d02b1 0x78c0b281ef04ba) (w 0x7440a383b90252 0xb40cc8237007e 0x2e02280050002 0xa6403b801300a1))) (q (q (w 0xcc413f8287075a 0xa9c15582ad06ee 0x61c022838f07ee 0x8940bc814c8027) (w 0x3e407e835f04a6 0x1402281a90002 0xc9c0568322802f 0x40058013002e)) (q (w 0xc11481f9008a 0x1dc19781dc8017 0xc141d683b704c6 0xdb41d282a90556) (w 0xc005831f06ae 0x406480450452 0x4c07c83248017 0x2c1a2800702c6)))) (q (q (q (w 0x1411480010006 0xeb41db835e800f 0x106c10c82d701f2 0xacc0c380c9038a) (w 0x1c1a5810f0802 0x67a003c2290002 0xf740cd400b80c2 0x1c0018005010a)) (q (w 0x9a003c3d50007 0x1e0038005034e 0x23c0ba401380f6 0x3c18b801782ae) (w 0x93c07c807f0022 0x140d383250002 0xc440078016803b 0x69c00080110756))) (q (q (w 0x5840814011800a 0x26413c817905ba 0xae06480750526 0x400780170761) (w 0xac007c005034e 0x101c00e801101fa 0x32400281a7064a 0x2405b40118002)) (q (w 0xf4c13f828f051a 0x9cc15381ff00ba 0x26064812101e2 0xbd400480530825) (w 0xd74007809905ba 0x8d41928035006e 0x85400981a70022 0x1c00280c90006))))) (q (q (q (q (w 0x17a004c3350002 0x26c10980ed0126 0x16414d82e1027e 0x1c408e83b7051e) (w 0xaac13c829d075a 0x93c07c83a5054e 0x40648005006e 0x75c1cb400f844a)) (q (w 0x84404a83bb0226 0x24414780a103f6 0xc341d68071023a 0xa9c155827904fe) (w 0x83c00c4011844a 0x794015809f002a 0x3f407d8115012a 0x140088121023e))) (q (q (w 0x4611280010192 0x1bc08981e703b5 0x5741d783b50576 0x7ec0ff82110092) (w 0xedc14780a5041e 0xc3418283ad0122 0xaa4155827f059a 0x8940648121054e)) (q (w 0xa3a00ac033006a 0xb9c175821b03f6 0xed4048829104fe 0xcc00a80fd01f6) (w 0x3c1ae8011006a 0xdf41928407044a 0xb0c0008005034e 0x140d381670012)))) (q (q (q (w 0x262018013000e 0x340f2800b072d 0x101c114837d02ce 0x240d380c90026) (w 0x93c0008007000a 0x1e419683968017 0x8a41be802103ca 0x69c0648013080e)) (q (w 0x1c00280030012 0x69c00d800b0002 0x6940e84003800a 0xe5a003c01f000a) (w 0x13c1b6825b065e 0x400283d50332 0x1c20c40098832 0xd1411481810012))) (q (q (w 0x32407583488013 0x24021800107aa 0x3ac11781628017 0x2c02180010192) (w 0xf541ab400b8012 0x79411283a90086 0x4114835f06b6 0x8940178396801b)) (q (w 0xd6c00280c903ca 0xd7c006835d0002 0x2611480090016 0x1c19c833d0751) (w 0x941ce832907aa 0x241a0800107c2 0x2419b82210452 0x1e018801b0062)))))) (q (w 0x1f401483930045 0x9c00380030002 0x224002806d0112 0x1c1d083ff0036) (w 0x6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2568065 : (runProg 5 (evenMask 217) (s2568065,get4 s2568065 0) p2568065).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h59 h67 h69 h73 h96 h97 h124 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u60 := (R u124 Z3071 124)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u81 := (R (R (R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69) u73 73) u97 97)
  have u17 := (R u81 Z830 81)
  have u83 := (R u82 (R u81 (R u65 Z859 65) 81) 82)
  have u85 := (R u82 (R u81 (R u65 Z862 65) 81) 82)
  have u89 := (R u82 (R u81 (R u65 Z864 65) 81) 82)
  have u113 := (R u82 (R u81 (R u65 Z866 65) 81) 82)
  have u84 := (R u82 (R u81 Z901 81) 82)
  have u86 := (R u82 (R u81 Z902 81) 82)
  have u90 := (R u82 (R u81 Z903 81) 82)
  have u32 := (R (R u81 Z3988 81) u96 96)
  have u33 := (R u81 Z3991 81)
  have u48 := (R (R u81 Z4000 81) u112 112)
  have u50 := (R u81 Z4003 81)
  have u114 := (R u81 Z4004 81)
  have u56 := (R (R u81 Z4010 81) u120 120)
  have u62 := (R (R u81 Z4016 81) u126 126)
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u59 Z2609 59),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u32 Z785 32),Z3467,(R u32 Z785 32),(R u32 Z785 32)⟩,⟨Z1447,Z3868,Z1447,Z1447⟩,Z2011⟩,⟨⟨Z335,(R (R (R (R Z2752 u85 85) u113 113) u119 119) u125 125),Z335,Z335⟩,⟨Z1027,Z3591,Z1027,Z1027⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3929,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,(R u98 Z2151 98)⟩,⟨⟨Z531,(R u62 Z2972 62),Z531,Z531⟩,⟨Z1182,Z3665,Z1182,Z1182⟩,⟨(R u34 Z1813 34),Z3976,(R u34 Z1813 34),(R u34 Z1813 34)⟩,(R u48 Z2224 48)⟩,⟨⟨Z647,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z647,Z647⟩,⟨Z1341,Z3799,Z1341,Z1341⟩,⟨(R u34 Z1922 34),Z4053,(R u34 Z1922 34),(R u34 Z1922 34)⟩,(R (R Z2328 u111 111) u125 125)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R (R Z2645 u83 83) u119 119) u123 123),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u48 (R u32 Z797 32) 48),Z3498,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),Z3877,(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1495 u85 85) u89 89) u95 95) u125 125)⟩,(R u56 Z2021 56)⟩,⟨⟨Z404,(R (R (R (R Z2805 u86 86) u114 114) u120 120) u126 126),Z404,Z404⟩,⟨(R Z1048 u17 17),Z3615,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3940,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩,Z2170⟩,⟨⟨Z557,(R u63 (R u59 Z3030 59) 63),Z557,Z557⟩,⟨(R u56 (R u32 Z1191 32) 56),Z3688,(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u98 Z1829 98),(R u81 Z3994 81),(R u98 Z1829 98),(R u98 Z1829 98)⟩,(R u48 Z2241 48)⟩,⟨⟨Z705,Z3318,Z705,Z705⟩,⟨(R u59 Z1356 59),Z3808,(R u59 Z1356 59),(R u59 Z1356 59)⟩,⟨(R u98 Z1938 98),Z4104,(R u98 Z1938 98),(R u98 Z1938 98)⟩,(R u62 (R u48 Z2343 48) 62)⟩⟩,⟨⟨⟨Z308,(R u56 Z2654 56),Z308,Z308⟩,⟨(R u18 Z890 18),Z3538,(R u18 Z890 18),(R u18 Z890 18)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z3901,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,Z2041⟩,⟨⟨Z512,(R (R u56 (R Z2884 u55 55) 56) u64 64),Z512,Z512⟩,⟨(R u18 Z1089 18),Z3620,(R u18 Z1089 18),(R u18 Z1089 18)⟩,⟨Z1777,Z3951,Z1777,Z1777⟩,(R Z2192 u47 47)⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R u63 (R u59 Z3037 59) 63),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),Z3756,(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120),(R (R (R (R Z1230 u84 84) u86 86) u96 96) u120 120)⟩,⟨Z1866,(R u81 Z4008 81),Z1866,Z1866⟩,Z2258⟩,⟨⟨(R (R Z747 u31 31) u47 47),Z3335,(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),Z3830,(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩,⟨(R (R Z1983 u47 47) u55 55),Z4114,(R (R Z1983 u47 47) u55 55),(R (R Z1983 u47 47) u55 55)⟩,(R (R u48 (R Z2458 u47 47) 48) u64 64)⟩⟩,⟨⟨⟨Z317,(R (R Z2721 u55 55) u61 61),Z317,Z317⟩,⟨(R u18 Z972 18),Z3553,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),Z3919,(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126),(R (R (R (R Z1552 u86 86) u90 90) u96 96) u126 126)⟩,Z2102⟩,⟨⟨Z519,(R (R (R (R Z2960 u89 89) u113 113) u123 123) u125 125),Z519,Z519⟩,⟨(R (R Z1154 u31 31) u55 55),Z3639,(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1795 u67 67) u97 97),Z3969,(R (R Z1795 u67 67) u97 97),(R (R Z1795 u67 67) u97 97)⟩,(R (R Z2219 u111 111) u123 123)⟩,⟨⟨Z631,(R u128 (R u124 Z3114 124) 128),Z631,Z631⟩,⟨(R u18 Z1297 18),Z3762,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R (R Z1901 u69 69) u97 97),Z4039,(R (R Z1901 u69 69) u97 97),(R (R Z1901 u69 69) u97 97)⟩,(R (R Z2299 u47 47) u61 61)⟩,⟨⟨(R (R Z774 u95 95) u111 111),Z3460,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u32 Z1400 32),Z3852,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R (R Z2005 u111 111) u119 119),Z4127,(R (R Z2005 u111 111) u119 119),(R (R Z2005 u111 111) u119 119)⟩,Z2594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R u59 Z2614 59),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u48 (R u32 Z787 32) 48),Z3488,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3873,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,(R u48 Z2013 48)⟩,⟨⟨Z336,Z2753,Z336,Z336⟩,⟨Z1038,Z3596,Z1038,Z1038⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3930,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩,(R u98 Z2154 98)⟩,⟨⟨Z544,(R (R Z2989 u50 50) u60 60),Z544,Z544⟩,⟨(R u32 Z1184 32),Z3680,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u98 Z1826 98),(R u81 Z3982 81),(R u98 Z1826 98),(R u98 Z1826 98)⟩,(R u48 Z2228 48)⟩,⟨⟨Z654,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z654,Z654⟩,⟨(R u59 Z1345 59),Z3800,(R u59 Z1345 59),(R u59 Z1345 59)⟩,⟨(R u98 Z1932 98),Z4055,(R u98 Z1932 98),(R u98 Z1932 98)⟩,Z2329⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R (R (R Z2646 u83 83) u113 113) u119 119) u123 123),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z804,Z3506,Z804,Z804⟩,⟨(R (R (R Z1497 u85 85) u95 95) u125 125),Z3879,(R (R (R Z1497 u85 85) u95 95) u125 125),(R (R (R Z1497 u85 85) u95 95) u125 125)⟩,(R u56 (R u48 Z2025 48) 56)⟩,⟨⟨(R u1 Z417 1),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u18 Z1081 18),Z3617,(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1746,(R u81 Z3942 81),Z1746,Z1746⟩,(R u59 Z2178 59)⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R u63 (R u59 Z3031 59) 63),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u56 (R u32 Z1197 32) 56),Z3716,(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u98 Z1836 98),(R u81 Z3996 81),(R u98 Z1836 98),(R u98 Z1836 98)⟩,(R u124 Z2252 124)⟩,⟨⟨Z707,Z3325,Z707,Z707⟩,⟨(R u59 Z1361 59),Z3826,(R u59 Z1361 59),(R u59 Z1361 59)⟩,⟨Z1955,Z4108,Z1955,Z1955⟩,(R u62 (R u48 Z2345 48) 62)⟩⟩,⟨⟨⟨Z310,(R (R Z2671 u50 50) u60 60),Z310,Z310⟩,⟨(R u18 Z891 18),Z3540,(R u18 Z891 18),(R u18 Z891 18)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3906,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,Z2044⟩,⟨⟨Z513,Z2912,Z513,Z513⟩,⟨(R u18 Z1094 18),Z3632,(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨Z1780,Z3955,Z1780,Z1780⟩,Z2198⟩,⟨⟨Z575,(R (R u59 Z3042 59) u60 60),Z575,Z575⟩,⟨(R Z1259 u17 17),Z3758,(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R Z1874 u33 33),(R u81 Z4012 81),(R Z1874 u33 33),(R Z1874 u33 33)⟩,(R u124 Z2259 124)⟩,⟨⟨(R (R Z748 u31 31) u47 47),Z3337,(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),Z3831,(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1393 u83 83) u89 89) u95 95) u123 123)⟩,⟨(R (R Z1984 u47 47) u55 55),Z4118,(R (R Z1984 u47 47) u55 55),(R (R Z1984 u47 47) u55 55)⟩,(R (R u48 (R Z2459 u47 47) 48) u64 64)⟩⟩,⟨⟨⟨Z318,(R (R Z2722 u55 55) u61 61),Z318,Z318⟩,⟨(R u18 Z974 18),Z3560,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),(R u81 Z3921 81),(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R (R Z2112 u73 73) u97 97)⟩,⟨⟨Z522,(R (R (R (R Z2964 u89 89) u113 113) u123 123) u125 125),Z522,Z522⟩,⟨(R (R Z1155 u31 31) u55 55),Z3641,(R (R Z1155 u31 31) u55 55),(R (R Z1155 u31 31) u55 55)⟩,⟨Z1799,Z3970,Z1799,Z1799⟩,(R (R Z2221 u111 111) u123 123)⟩,⟨⟨Z632,(R u128 (R u124 Z3115 124) 128),Z632,Z632⟩,⟨(R u18 Z1299 18),Z3763,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨(R (R Z1903 u69 69) u97 97),Z4040,(R (R Z1903 u69 69) u97 97),(R (R Z1903 u69 69) u97 97)⟩,(R (R Z2300 u47 47) u61 61)⟩,⟨⟨(R (R Z775 u95 95) u111 111),Z3462,(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u32 Z1406 32),Z3854,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2008 u111 111) u119 119),Z4128,(R (R Z2008 u111 111) u119 119),(R (R Z2008 u111 111) u119 119)⟩,(R u59 Z2596 59)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z2641 u113 113) u119 119) u123 123),(R (R (R Z191 u66 66) u67 67) u84 84),(R (R (R Z191 u66 66) u67 67) u84 84)⟩,⟨(R u48 (R u32 Z793 32) 48),Z3495,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3874,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,(R u48 Z2016 48)⟩,⟨⟨Z346,(R u62 (R u56 Z2755 56) 62),Z346,Z346⟩,⟨Z1039,Z3613,Z1039,Z1039⟩,⟨(R u98 Z1735 98),Z3934,(R u98 Z1735 98),(R u98 Z1735 98)⟩,(R u98 Z2157 98)⟩,⟨⟨Z545,(R u124 Z2994 124),Z545,Z545⟩,⟨(R u32 Z1187 32),Z3684,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u98 Z1827 98),(R u81 Z3984 81),(R u98 Z1827 98),(R u98 Z1827 98)⟩,(R u48 Z2230 48)⟩,⟨⟨Z660,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z660,Z660⟩,⟨(R u59 Z1350 59),Z3801,(R u59 Z1350 59),(R u59 Z1350 59)⟩,⟨(R u98 Z1936 98),Z4059,(R u98 Z1936 98),(R u98 Z1936 98)⟩,(R u62 (R u48 Z2332 48) 62)⟩⟩,⟨⟨⟨(R (R (R Z298 u66 66) u69 69) u86 86),Z2647,(R (R (R Z298 u66 66) u69 69) u86 86),(R (R (R Z298 u66 66) u69 69) u86 86)⟩,⟨Z805,Z3524,Z805,Z805⟩,⟨(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),Z3881,(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125),(R (R (R (R Z1499 u85 85) u89 89) u95 95) u125 125)⟩,(R u56 (R u48 Z2028 48) 56)⟩,⟨⟨(R u1 Z420 1),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u18 Z1083 18),Z3618,(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z1751,Z3944,Z1751,Z1751⟩,(R u59 Z2180 59)⟩,⟨⟨(R (R Z560 u67 67) u73 73),(R u63 (R u59 Z3035 59) 63),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨(R u56 (R u32 Z1200 32) 56),Z3733,(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u98 Z1839 98),(R u81 Z3998 81),(R u98 Z1839 98),(R u98 Z1839 98)⟩,Z2253⟩,⟨⟨Z724,Z3327,Z724,Z724⟩,⟨(R Z1362 u31 31),Z3827,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R (R Z1979 u47 47) u55 55),Z4109,(R (R Z1979 u47 47) u55 55),(R (R Z1979 u47 47) u55 55)⟩,Z2362⟩⟩,⟨⟨⟨Z314,Z2700,Z314,Z314⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z3542,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3908,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,Z2064⟩,⟨⟨Z517,Z2922,Z517,Z517⟩,⟨(R (R Z1151 u31 31) u55 55),Z3633,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨Z1789,(R u81 Z3962 81),Z1789,Z1789⟩,Z2211⟩,⟨⟨Z618,(R u128 (R u124 Z3109 124) 128),Z618,Z618⟩,⟨(R Z1260 u17 17),Z3759,(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R Z1877 u33 33),Z4034,(R Z1877 u33 33),(R Z1877 u33 33)⟩,Z2276⟩,⟨⟨(R (R Z749 u31 31) u47 47),Z3339,(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨Z1394,Z3832,Z1394,Z1394⟩,⟨Z1991,Z4119,Z1991,Z1991⟩,(R (R u48 (R Z2460 u47 47) 48) u64 64)⟩⟩,⟨⟨⟨Z320,(R (R Z2724 u55 55) u61 61),Z320,Z320⟩,⟨(R u18 Z981 18),Z3572,(R u18 Z981 18),(R u18 Z981 18)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3923,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u34 Z2131 34)⟩,⟨⟨Z525,Z2965,Z525,Z525⟩,⟨(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),Z3661,(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119),(R (R (R (R Z1177 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R u34 Z1801 34),Z3971,(R u34 Z1801 34),(R u34 Z1801 34)⟩,(R (R Z2222 u111 111) u123 123)⟩,⟨⟨Z633,(R u124 (R Z3121 u123 123) 124),Z633,Z633⟩,⟨(R u18 Z1303 18),Z3764,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨(R u34 Z1906 34),Z4044,(R u34 Z1906 34),(R u34 Z1906 34)⟩,(R (R Z2323 u111 111) u125 125)⟩,⟨⟨Z777,Z3464,Z777,Z777⟩,⟨(R u32 Z1411 32),Z3857,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R (R Z2009 u111 111) u119 119),Z4153,(R (R Z2009 u111 111) u119 119),(R (R Z2009 u111 111) u119 119)⟩,(R u59 Z2602 59)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z205 1),(R (R (R (R Z2642 u83 83) u113 113) u119 119) u123 123),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u48 (R u32 Z796 32) 48),Z3496,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3875,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,(R u56 (R u48 Z2019 48) 56)⟩,⟨⟨Z402,(R (R (R (R Z2801 u86 86) u114 114) u120 120) u126 126),Z402,Z402⟩,⟨(R Z1044 u17 17),Z3614,(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R u98 Z1736 98),Z3935,(R u98 Z1736 98),(R u98 Z1736 98)⟩,(R u98 Z2160 98)⟩,⟨⟨Z548,(R u63 (R u59 Z3029 59) 63),Z548,Z548⟩,⟨(R u32 Z1190 32),Z3686,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u98 Z1828 98),(R u81 Z3986 81),(R u98 Z1828 98),(R u98 Z1828 98)⟩,(R u48 Z2236 48)⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3317,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u59 Z1351 59),Z3803,(R u59 Z1351 59),(R u59 Z1351 59)⟩,⟨(R u98 Z1937 98),Z4060,(R u98 Z1937 98),(R u98 Z1937 98)⟩,(R u62 (R u48 Z2341 48) 62)⟩⟩,⟨⟨⟨Z300,(R u56 Z2653 56),Z300,Z300⟩,⟨Z808,Z3536,Z808,Z808⟩,⟨Z1500,(R u81 Z3899 81),Z1500,Z1500⟩,(R u56 (R u48 Z2031 48) 56)⟩,⟨⟨(R u1 Z421 1),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u18 Z1087 18),Z3619,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1764,Z3949,Z1764,Z1764⟩,(R u59 Z2190 59)⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R u63 (R u59 Z3036 59) 63),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u56 (R u32 Z1202 32) 56),Z3735,(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨Z1852,(R u81 Z4006 81),Z1852,Z1852⟩,(R u124 Z2257 124)⟩,⟨⟨Z735,Z3328,Z735,Z735⟩,⟨(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),Z3829,(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123),(R (R (R (R Z1389 u83 83) u89 89) u95 95) u123 123)⟩,⟨(R (R Z1982 u47 47) u55 55),Z4111,(R (R Z1982 u47 47) u55 55),(R (R Z1982 u47 47) u55 55)⟩,Z2364⟩⟩,⟨⟨⟨Z315,Z2710,Z315,Z315⟩,⟨(R Z941 u17 17),Z3543,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3912,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2093⟩,⟨⟨Z518,(R (R (R Z2959 u113 113) u123 123) u125 125),Z518,Z518⟩,⟨(R (R Z1153 u31 31) u55 55),Z3635,(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3964,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩,(R (R Z2217 u111 111) u123 123)⟩,⟨⟨Z630,(R u128 (R u124 Z3110 124) 128),Z630,Z630⟩,⟨(R u18 Z1290 18),Z3761,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1881,Z4038,Z1881,Z1881⟩,Z2285⟩,⟨⟨(R (R Z773 u95 95) u111 111),Z3341,(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u32 Z1399 32),Z3848,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z1997,Z4121,Z1997,Z1997⟩,(R (R (R Z2512 u17 17) u33 33) u50 50)⟩⟩,⟨⟨⟨Z334,(R (R (R (R Z2748 u85 85) u113 113) u119 119) u125 125),Z334,Z334⟩,⟨(R u18 Z985 18),Z3589,(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3928,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u98 Z2145 98)⟩,⟨⟨Z529,(R u62 Z2971 62),Z529,Z529⟩,⟨(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),Z3663,(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119),(R (R (R (R Z1181 u83 83) u85 85) u95 95) u119 119)⟩,⟨(R u34 Z1811 34),Z3975,(R u34 Z1811 34),(R u34 Z1811 34)⟩,Z2223⟩,⟨⟨Z634,(R (R u62 (R Z3198 u61 61) 62) u64 64),Z634,Z634⟩,⟨(R u18 Z1306 18),Z3773,(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨(R u34 Z1917 34),Z4045,(R u34 Z1917 34),(R u34 Z1917 34)⟩,(R (R Z2325 u111 111) u125 125)⟩,⟨⟨(R u32 Z783 32),Z3465,(R u32 Z783 32),(R u32 Z783 32)⟩,⟨(R u124 Z1430 124),Z3866,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R (R Z2010 u111 111) u119 119),Z4155,(R (R Z2010 u111 111) u119 119),(R (R Z2010 u111 111) u119 119)⟩,(R u59 Z2603 59)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2568065 ok2568065)
