import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2573631 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 117659958689846) (lf 548883) (lf 548883)) (lf 15637815465) (lf 14832771277) (lf 66528306077785)) (node (node (lf 6493974569610265067656) (lf 126458870415456) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 132503030849709) (lf 118761685926038) (lf 3178789)) (node (lf 17044376608787) (lf 35737953558553) (lf 123709890977949) (lf 3309923)) (node (lf 88521357631641) (lf 35738222010417) (lf 136904835670185) (lf 133051108442136))) (node (node (node (lf 109962438246537) (lf 12483076154) (lf 109962438246537) (lf 109962438246537)) (lf 15772115115) (lf 7583965201) (lf 942171)) (node (node (lf 117108525703317) (lf 1876092) (lf 117108525703317) (lf 117108525703317)) (lf 63225610018867) (lf 66526963769369) (lf 3359031)) (node (lf 1286173) (lf 136901614297257) (lf 1585320401054597152) (lf 3506545)) (node (lf 106113677861009) (lf 811075) (lf 1062978719843958954) (lf 133051376877596))) (node (node (node (lf 13758603405) (lf 131954281152576) (lf 13758603405) (lf 13758603405)) (lf 15906349229) (lf 133605092925651) (lf 2040033)) (node (lf 47832446984199) (lf 4094074901) (lf 9150593986187843240136) (lf 3227973)) (node (lf 17044242358287) (lf 103916399648939) (lf 958565) (lf 3383707)) (node (lf 1482925) (lf 5436416071) (lf 1657386792527724592) (lf 131951999451166))) (node (node (node (lf 11745353871) (lf 15369683030) (lf 11745353871) (lf 11745353871)) (lf 96768768688270) (lf 16443449557) (lf 3514795)) (node (lf 119307280507029) (lf 1396146674501828630) (lf 120960977551514) (lf 3342675)) (node (lf 18144022437905) (lf 68723839311925) (lf 127558852591782) (lf 136349106503696)) (node (lf 1035927981531660455) (lf 1663051) (lf 134156727763122) (lf 105564793733166)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 1400875) (lf 15906480269) (lf 1693419988130136120)) (node (node (lf 7674638256168252850312) (lf 136354475212896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 106114751783057) (lf 53332287348821) (lf 3326245)) (node (lf 10404369013426366930962) (lf 66524279136281) (lf 123709890863261) (lf 3457383)) (node (lf 88521357598865) (lf 1441187618644951072) (lf 9150666052578913616040) (lf 95667980976156))) (node (node (node (lf 1400973) (lf 131953878499386) (lf 1400973) (lf 1400973)) (lf 3020251149) (lf 132505178579089) (lf 745531)) (node (node (lf 17044108140563) (lf 136354877866086) (lf 17044108140563) (lf 17044108140563)) (lf 133602945179827) (lf 119311441764505) (lf 3522871)) (node (lf 103914386186381) (lf 106115288604825) (lf 15101304993) (lf 3309941)) (node (lf 8265006124671624773784) (lf 1745097) (lf 68727060930637) (lf 95668115193886))) (node (node (node (lf 1171471) (lf 14362001475) (lf 1171471) (lf 1171471)) (lf 26941189316623) (lf 133055269994707) (lf 1843393)) (node (lf 118209782210711) (lf 12685058227) (lf 1794139) (lf 3211591)) (node (lf 1288046537603203086) (lf 103366643826858) (lf 2007269) (lf 95667175669776)) (node (lf 1368103) (lf 5973286921) (lf 1085497268139327664) (lf 11677319203))) (node (node (node (lf 82209907429036952849072140) (lf 136353804124246) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 35737416622125) (lf 9003002018649834406036) (lf 3293455)) (node (lf 119309428007063) (lf 101717107957911) (lf 53332555817045) (lf 3490135)) (node (lf 53328528793617) (lf 95509714816837451367415836) (lf 62129454243913) (lf 95667712540696)) (node (lf 3825541159) (lf 14698520779) (lf 68727597867093) (lf 123156980039726)))) (node (node (node (node (lf 1122313) (lf 133053121708086) (lf 1122313) (lf 1122313)) (lf 102816082665643) (lf 183623811121166) (lf 16712016089)) (node (node (lf 3422740499) (lf 15705350250) (lf 3422740499) (lf 3422740499)) (lf 132503030833297) (lf 53332287348761) (lf 3359023)) (node (lf 12550643867) (lf 66524816023577) (lf 995415378645057692) (lf 3211625)) (node (lf 123705863954577) (lf 12953559201) (lf 59930564976683) (lf 10469531676))) (node (node (node (lf 1663119) (lf 12885450816) (lf 1663119) (lf 1663119)) (lf 7315365933) (lf 1080987069898653896) (lf 8389566525)) (node (node (lf 30238247673863) (lf 136355146301546) (lf 30238247673863) (lf 30238247673863)) (lf 133053122248883) (lf 119311441666201) (lf 3408193)) (node (lf 103914386137229) (lf 9150418326558640242840) (lf 106994141370980030466244642) (lf 3449251)) (node (lf 352291) (lf 1630279) (lf 130307900154029) (lf 10603749406))) (node (node (node (lf 25840603750407) (lf 15435874371) (lf 25840603750407) (lf 25840603750407)) (lf 1360112928808026126) (lf 7852433491) (lf 3227907)) (node (lf 117659959279767) (lf 12416622741) (lf 6107586635) (lf 3359055)) (node (lf 87971601793166) (lf 102816283967642) (lf 1612345848116068390) (lf 9664225296)) (node (lf 56628540203047) (lf 15638012103) (lf 64329148424243) (lf 548899))) (node (node (node (lf 97316511015049) (lf 15369715802) (lf 97316511015049) (lf 97316511015049)) (lf 35737416622097) (lf 1540279456911474710) (lf 3522841)) (node (lf 119309428007049) (lf 101167352135830) (lf 68725718605853) (lf 3408225)) (node (lf 53328528777241) (lf 103916399665309) (lf 66528037642313) (lf 10201096216)) (node (lf 7046832169) (lf 6241755211) (lf 136905641320661) (lf 128654538260526)))) (node (node (node (node (lf 92919001391241) (lf 12482797626) (lf 92919001391241) (lf 92919001391241)) (lf 129205167038635) (lf 7583965261) (lf 1024107)) (node (node (lf 15944596496403) (lf 16242221170) (lf 15944596496403) (lf 15944596496403)) (lf 8855301943827497320616) (lf 53332287332377) (lf 3522863)) (node (lf 14698143899) (lf 106115288719529) (lf 53332555800609) (lf 3375473)) (node (lf 123705863938201) (lf 869298094524989600) (lf 129207851638955) (lf 15369207836))) (node (node (node (lf 909820593553129612) (lf 12885729344) (lf 909820593553129612) (lf 909820593553129612)) (lf 15906218155) (lf 1728595) (lf 68727329366077)) (node (node (lf 47832446984211) (lf 16107143280) (lf 47832446984211) (lf 47832446984211)) (lf 4094074931) (lf 136904298930377) (lf 3522881)) (node (lf 8117414157133615939732) (lf 4094124059) (lf 133056612303075) (lf 3219847)) (node (lf 10773348927599370633250) (lf 127008023060679) (lf 1080994217999302828) (lf 10604027934))) (node (node (node (lf 9961448981879765196806) (lf 16643981379) (lf 9961448981879765196806) (lf 9961448981879765196806)) (lf 96218744414351) (lf 14832804051) (lf 3326211)) (node (lf 84628054252200188107210772) (lf 9002857885867424759956) (lf 121510733439131) (lf 3539279)) (node (lf 18144022470681) (lf 35738222026781) (lf 128108608413863) (lf 126453501706256)) (node (lf 127005338443943) (lf 15638143177) (lf 134706483716275) (lf 16241279011))) (node (node (node (lf 114908697043081) (lf 133055537627226) (lf 114908697043081) (lf 114908697043081)) (lf 62126769446953) (lf 119311441748119) (lf 3440927)) (node (lf 7969822186296669536392) (lf 35737953558581) (lf 53332555702301) (lf 3514795)) (node (lf 35736342700049) (lf 864795044787683500) (lf 132506789404873) (lf 15369175064)) (node (lf 11342766217) (lf 7315628109) (lf 1117027414004498612) (lf 11677958190))))) (node (node (node (node (node (lf 1161964990027153414) (lf 119858981978166) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 15637881001) (lf 15906513101) (lf 66527500640313)) (node (node (lf 7674566190327676371080) (lf 128657893703776) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 106114751783081) (lf 118761685827734) (lf 3195173)) (node (lf 32437673631771) (lf 66524816023607) (lf 121510733455517) (lf 3342691)) (node (lf 88521357631633) (lf 1441187618913452080) (lf 9150666052579048063144) (lf 136349643374616))) (node (node (node (lf 109962438312073) (lf 15369453626) (lf 109962438312073) (lf 109962438312073)) (lf 1417261) (lf 62128917192777) (lf 942139)) (node (node (lf 116560313385109) (lf 128658296356966) (lf 116560313385109) (lf 116560313385109)) (lf 32439150206995) (lf 66526426767385) (lf 3424567)) (node (lf 86322065875085) (lf 136901614297241) (lf 12986944727638820388896) (lf 3539313)) (node (lf 123705863905425) (lf 696397) (lf 129207784521898) (lf 136349911810076))) (node (node (node (lf 95118293082253) (lf 133053792796736) (lf 95118293082253) (lf 95118293082253)) (lf 15906218125) (lf 133605361361107) (lf 2040001)) (node (lf 100615985504407) (lf 7852236853) (lf 9150593986187843240088) (lf 3260741)) (node (lf 1288047087694594070) (lf 103916399648923) (lf 1876195) (lf 83572547584016)) (node (lf 1876141) (lf 4899528713) (lf 1657386792259289136) (lf 133051511095326))) (node (node (node (lf 95668115996815) (lf 128657222615126) (lf 95668115996815) (lf 95668115996815)) (lf 96768768655502) (lf 14564368533) (lf 3547567)) (node (lf 88520954929289) (lf 1396146674501730326) (lf 990912328639266970) (lf 3359063)) (node (lf 35736342749209) (lf 35738221912093) (lf 127008761233574) (lf 9664692240)) (node (lf 126455515512999) (lf 7181393995) (lf 133605831098546) (lf 11677491246)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 58827026571307) (lf 8707854109071898132620) (lf 1693419987324829752)) (node (node (lf 7674638256168252833928) (lf 15033401440) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 132504104607919) (lf 66526426882133) (lf 3162411)) (node (lf 10671595675) (lf 35737953542169) (lf 1008927827197329612) (lf 3506535)) (node (lf 106113677910169) (lf 11806208974138999439392) (lf 1925227) (lf 100066027552796))) (node (node (node (lf 1663117) (lf 133053390143546) (lf 1663117) (lf 1663117)) (lf 7315234859) (lf 123709085524113) (lf 13946297028757492023354)) (node (node (lf 30238247673875) (lf 15436054630) (lf 30238247673875) (lf 30238247673875)) (lf 133603213615283) (lf 123709622509769) (lf 3277117)) (node (lf 121508719730843) (lf 136902151184537) (lf 15101272273) (lf 3252619)) (node (lf 8265006124671624773776) (lf 1876169) (lf 68727060930605) (lf 100066161770526))) (node (node (node (lf 25840603766799) (lf 14630469699) (lf 25840603766799) (lf 25840603766799)) (lf 1360113478899417126) (lf 133055538430163) (lf 136355549806784)) (node (lf 100066162573463) (lf 12148170901) (lf 51133398278219) (lf 3162443)) (node (lf 88521357615255) (lf 103366643826842) (lf 1892455) (lf 100065222246416)) (node (lf 30239724216359) (lf 7047028745) (lf 1990771) (lf 12214255651))) (node (node (node (lf 82209907429036952849072136) (lf 14362312790) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 62125695688749) (lf 1761367) (lf 3457297)) (node (lf 101715094446217) (lf 101717107859607) (lf 53332555817037) (lf 3539287)) (node (lf 53330676293663) (lf 106115557187765) (lf 62129454243881) (lf 100065759117336)) (node (lf 2751782921) (lf 15772377291) (lf 68727597867061) (lf 11677769774)))) (node (node (node (node (lf 13745036271623) (lf 136351656640566) (lf 13745036271623) (lf 13745036271623)) (lf 11745468587) (lf 183623408467982) (lf 16712016057)) (node (node (lf 5570224147) (lf 16107044965) (lf 5570224147) (lf 5570224147)) (lf 106114751733905) (lf 66526426882121) (lf 3440943)) (node (lf 14698127515) (lf 106115288719541) (lf 1008927826794610844) (lf 3309929)) (node (lf 123708011454623) (lf 12953526449) (lf 7181262891) (lf 119857237147676))) (node (node (node (lf 1400987) (lf 117660629778496) (lf 1400987) (lf 1400987)) (lf 11879686315) (lf 1080978823225868432) (lf 8389501021)) (node (node (lf 47832447000599) (lf 15704490090) (lf 47832447000599) (lf 47832447000599)) (lf 133053390700723) (lf 136903762043033) (lf 3440961)) (node (lf 121508719730837) (lf 1531963) (lf 133606435250403) (lf 3539321)) (node (lf 417827) (lf 5839069255) (lf 1080994218402152652) (lf 117658348077086))) (node (node (node (lf 2080497671) (lf 15704342595) (lf 2080497671) (lf 2080497671)) (lf 97318524510375) (lf 6241853525) (lf 3260675)) (node (lf 1253401) (lf 16443187381) (lf 6107586587) (lf 3440975)) (node (lf 87971601760398) (lf 1548349) (lf 1612345298024710182) (lf 119856431841296)) (node (lf 56628003266567) (lf 13490512009) (lf 7718199347) (lf 14630469667))) (node (node (node (lf 114908697059465) (lf 126458467762266) (lf 114908697059465) (lf 114908697059465)) (lf 62126769446959) (lf 1540279456911376406) (lf 3244315)) (node (lf 6789122479188201341064) (lf 101167352037526) (lf 68725987057749) (lf 3440993)) (node (lf 35736342732817) (lf 103916399599773) (lf 66528037642281) (lf 117657945423896)) (node (lf 7046897705) (lf 7315497035) (lf 136905641320629) (lf 131953073193006)))) (node (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 12550791339) (lf 6510223433) (lf 1024091)) (node (node (lf 29139004497941) (lf 16643981413) (lf 29139004497941) (lf 29139004497941)) (lf 8855234388183685070992) (lf 66526426865689) (lf 3277107)) (node (lf 120409073901723) (lf 106115288719513) (lf 1585320401323098192) (lf 3441009)) (node (lf 106113677893777) (lf 581699) (lf 129758144512202) (lf 126454307012636))) (node (node (node (lf 10537279629) (lf 15369502784) (lf 10537279629) (lf 10537279629)) (lf 12685025453) (lf 47834460741651) (lf 68726792364093)) (node (node (lf 30238650327047) (lf 136355683172466) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 123709622395033) (lf 3547567)) (node (lf 8117414157133615939724) (lf 3959840811) (lf 827491) (lf 3342715)) (node (lf 1417385) (lf 14362935495) (lf 1974385) (lf 15369224222))) (node (node (node (lf 10671497359) (lf 1015875) (lf 10671497359) (lf 10671497359)) (lf 792729753094504590) (lf 16443416787) (lf 3350935)) (node (lf 84628054252200188107210760) (lf 1499191) (lf 120410684874907) (lf 3162451)) (node (lf 18144022470673) (lf 68723839311931) (lf 127008828350631) (lf 128652524994576)) (node (lf 127005875314855) (lf 14564270217) (lf 133605898215603) (lf 1015843))) (node (node (node (lf 114910844559501) (lf 136354072559706) (lf 114910844559501) (lf 114910844559501)) (lf 62126769446929) (lf 119311441649815) (lf 3473695)) (node (lf 7969822190145161576584) (lf 31339772813337) (lf 68725987057693) (lf 3539297)) (node (lf 53328528744465) (lf 851282596235411612) (lf 132506789404841) (lf 126454038577176)) (node (lf 15637749927) (lf 14027432139) (lf 1103514964915290292) (lf 102266795671606))))) (node (node (node (node (node (lf 1006706695) (lf 123157516910646) (lf 1006706695) (lf 1006706695)) (lf 15637749897) (lf 15906611405) (lf 1693419988130267224)) (node (node (lf 7674638247921714299016) (lf 131956428636256) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 97318524493969) (lf 118211594469526) (lf 3260709)) (node (lf 50029859676187) (lf 31339772715033) (lf 121510733389981) (lf 3359079)) (node (lf 106113677910173) (lf 1441187618913452064) (lf 8855486620552901755048) (lf 10201563160))) (node (node (node (lf 1171597) (lf 126456320278586) (lf 1171597) (lf 1171597)) (lf 3288703019) (lf 62128917192721) (lf 876635)) (node (node (lf 116560313417877) (lf 131956831289446) (lf 116560313417877) (lf 116560313417877)) (lf 92487031319405306755432466) (lf 123709622509781) (lf 3473719)) (node (lf 103914386186389) (lf 106115288703129) (lf 15101305049) (lf 3178869)) (node (lf 123708011454617) (lf 11953940565911115726914) (lf 1941613) (lf 10469998620))) (node (node (node (lf 112710479126669) (lf 136352327729216) (lf 112710479126669) (lf 112710479126669)) (lf 8707709976289488486540) (lf 133605361377491) (lf 1974497)) (node (lf 118208171548823) (lf 93091568025198314593337364) (lf 9150593986187843141784) (lf 3293509)) (node (lf 1288047087694594062) (lf 103916399583387) (lf 1908965) (lf 85771570872336)) (node (lf 1876149) (lf 7047094345) (lf 16175177905) (lf 136350046027806))) (node (node (node (lf 1187857) (lf 131955757547606) (lf 1187857) (lf 1187857)) (lf 96218677297294) (lf 16443482325) (lf 3383707)) (node (lf 119307817394327) (lf 1396146124410372118) (lf 120410617757850) (lf 3424599)) (node (lf 53328528793625) (lf 68723839311917) (lf 1908841) (lf 85772107743256)) (node (lf 126456052383911) (lf 12175328519691929477186) (lf 2007157) (lf 117659421818926)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 58827831894059) (lf 183623811153990) (lf 16712114409)) (node (node (lf 1812111379) (lf 15435874405) (lf 1812111379) (lf 1812111379)) (lf 132503030849681) (lf 53332287348809) (lf 3309867)) (node (lf 102815008792731) (lf 66524816023605) (lf 1008927827197329564) (lf 3539303)) (node (lf 123705863954585) (lf 12953559225) (lf 7315742795) (lf 102265050841116))) (node (node (node (lf 1269903) (lf 136351925076026) (lf 1269903) (lf 1269903)) (lf 4094042157) (lf 132505178546321) (lf 8389566573)) (node (node (lf 30238650343447) (lf 131957099724906) (lf 30238650343447) (lf 30238650343447)) (lf 133603213631667) (lf 123709622509721) (lf 3350935)) (node (lf 121506840682645) (lf 136901614182553) (lf 1013430876934635680) (lf 3375481)) (node (lf 8265006124671490523280) (lf 1745101) (lf 132507057873101) (lf 102265185058846))) (node (node (node (lf 2080514063) (lf 15033172035) (lf 2080514063) (lf 2080514063)) (lf 1360113478899417102) (lf 1744981) (lf 3162371)) (node (lf 117658348617879) (lf 16443154611) (lf 6241869899) (lf 3244363)) (node (lf 720663361889681550) (lf 103366643761306) (lf 1612345848116297798) (lf 102264245534736)) (node (lf 56628003282983) (lf 14027399367) (lf 7852679251) (lf 12482723875))) (node (node (node (lf 79724190736521) (lf 123159932829786) (lf 79724190736521) (lf 79724190736521)) (lf 35737416622121) (lf 48934106488855) (lf 3424537)) (node (lf 119307280490633) (lf 100617327796375) (lf 68725987057755) (lf 3318163)) (node (lf 18143888220177) (lf 106115557187757) (lf 66527500755017) (lf 102264782405656)) (node (lf 3825606697) (lf 1679437) (lf 66528305913909) (lf 15369355310)))) (node (node (node (node (lf 40133852274697) (lf 12214829110) (lf 40133852274697) (lf 40133852274697)) (lf 129204361732267) (lf 1712209) (lf 1121530463204868280)) (node (node (lf 3422773267) (lf 16108003440) (lf 3422773267) (lf 3422773267)) (lf 132503030800529) (lf 66526426882073) (lf 3457327)) (node (lf 120409073885339) (lf 101717107974297) (lf 1843297) (lf 3342697)) (node (lf 88521223381137) (lf 12953526433) (lf 130307900334251) (lf 123155772080156))) (node (node (node (lf 1663131) (lf 119859653066816) (lf 1663131) (lf 1663131)) (lf 12684992683) (lf 1080987069898653840) (lf 8389500989)) (node (node (lf 30238650327059) (lf 133057014022256) (lf 30238650327059) (lf 30238650327059)) (lf 1482805) (lf 123709622493337) (lf 3473729)) (node (lf 6936696433977169445004) (lf 4094124083) (lf 128658297356515) (lf 3162491)) (node (lf 811043) (lf 6912925767) (lf 1080994218402152620) (lf 119857371365406))) (node (node (node (lf 3154239495) (lf 16107044931) (lf 3154239495) (lf 3154239495)) (lf 97318524510351) (lf 7852499029) (lf 3285391)) (node (lf 48930482233367) (lf 12685058197) (lf 6107521051) (lf 3457359)) (node (lf 87421510402190) (lf 35738222026805) (lf 128108608643271) (lf 123154966773776)) (node (lf 56628540137479) (lf 14564335817) (lf 63228563054643) (lf 15704342563))) (node (node (node (lf 114910844559503) (lf 128657491050586) (lf 114910844559503) (lf 114910844559503)) (lf 62125695688721) (lf 1540278906820018198) (lf 3326235)) (node (lf 7969714099905612644488) (lf 100617260679318) (lf 53332555767837) (lf 3473761)) (node (lf 53328528777233) (lf 106115557138589) (lf 108807456308923179341512744) (lf 119856968712216)) (node (lf 11879653543) (lf 5167996941) (lf 134706483601589) (lf 133052584837166)))) (node (node (node (node (lf 110512261177481) (lf 119859250413626) (lf 110512261177481) (lf 110512261177481)) (lf 129205167055019) (lf 7584096337) (lf 1024059)) (node (node (lf 46731190542357) (lf 16644874360) (lf 46731190542357) (lf 46731190542357)) (lf 8855301943827363070096) (lf 66526963769417) (lf 3309875)) (node (lf 14698373275) (lf 136902151184567) (lf 1585320401323098144) (lf 3457393)) (node (lf 123705863938193) (lf 614467) (lf 129758144512170) (lf 128653330300956))) (node (node (node (lf 11611021453) (lf 126456722931776) (lf 11611021453) (lf 11611021453)) (lf 15906250925) (lf 102158438020455122562727954) (lf 14020088509751603462204)) (node (node (lf 47830836371463) (lf 16241361010) (lf 47830836371463) (lf 47830836371463)) (lf 4094107701) (lf 136904298930329) (lf 3178821)) (node (lf 8117414157133615890572) (lf 3959840795) (lf 860261) (lf 3391869)) (node (lf 1482921) (lf 15436677319) (lf 1657386792527921232) (lf 126454441230366))) (node (node (node (lf 11745239183) (lf 119861129461846) (lf 11745239183) (lf 11745239183)) (lf 96768768688294) (lf 14295916693) (lf 3449251)) (node (lf 84122774184073) (lf 31339772698647) (lf 120960977617098) (lf 3277139)) (node (lf 35736342749213) (lf 68723570860061) (lf 127558852821190) (lf 131951059927056)) (node (lf 127005875364007) (lf 15638012041) (lf 134156727894226) (lf 100067235512366))) (node (node (node (lf 114910844559497) (lf 14630748250) (lf 114910844559497) (lf 114910844559497)) (lf 106114751783085) (lf 118211661586583) (lf 3490079)) (node (lf 7969822190145161560200) (lf 66524279136309) (lf 123709890978005) (lf 3162467)) (node (lf 53330676293657) (lf 864795044384964764) (lf 136904835915977) (lf 128653061865496)) (node (lf 12416589993) (lf 14832738507) (lf 1117027413064843444) (lf 105565330604086))))) (node (node (node (node (node (lf 2617319431) (lf 12214640694) (lf 2617319431) (lf 2617319431)) (lf 8560118009301034123400) (lf 14832738445) (lf 1693419988130267192)) (node (node (lf 7674638256168252850316) (lf 133055940280416) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 132503030849705) (lf 1777753) (lf 3309861)) (node (lf 32437673615379) (lf 66524279136297) (lf 123709890928797) (lf 3424615)) (node (lf 123705863954589) (lf 1441187618913386528) (lf 9150634525732254580904) (lf 86871887822876))) (node (node (node (lf 1269901) (lf 128655343566906) (lf 1269901) (lf 1269901)) (lf 4094009387) (lf 123709085556881) (lf 876603)) (node (node (lf 1237015) (lf 133056342933606) (lf 1237015) (lf 1237015)) (lf 102816619602099) (lf 136903762043093) (lf 3506487)) (node (lf 121506572230805) (lf 136901614280857) (lf 15101305041) (lf 3277173)) (node (lf 123708011454609) (lf 1679561) (lf 68727060930667) (lf 10603487262))) (node (node (node (lf 112711552966797) (lf 12885917760) (lf 112711552966797) (lf 112711552966797)) (lf 1433647) (lf 119861130461395) (lf 1974465)) (node (lf 118209782161559) (lf 12416622771) (lf 9150593986187708924056) (lf 3342661)) (node (lf 1288047087694561294) (lf 102816351084699) (lf 1941733) (lf 86871082516496)) (node (lf 125356406571176) (lf 7047159881) (lf 16175145137) (lf 10604216350))) (node (node (node (lf 44532435656719) (lf 133055269191766) (lf 44532435656719) (lf 44532435656719)) (lf 1450033) (lf 14832803989) (lf 3326217)) (node (lf 101715094462601) (lf 101717107957927) (lf 1810525) (lf 3473751)) (node (lf 35736342749201) (lf 68723839311901) (lf 66528037642343) (lf 86871619387416)) (node (lf 1384489) (lf 129207314784459) (lf 68727597867123) (lf 119858445107246)))) (node (node (node (node (lf 2617434119) (lf 131953610063926) (lf 2617434119) (lf 2617434119)) (lf 10994736881380184383522) (lf 183623811153934) (lf 16712114361)) (node (node (lf 1812127763) (lf 15436914790) (lf 1812127763) (lf 1812127763)) (lf 106114751766673) (lf 66526963769431) (lf 3326251)) (node (lf 120407194837147) (lf 35737953443865) (lf 1008927827197264028) (lf 3178857)) (node (lf 106113677910161) (lf 12953559217) (lf 7315742763) (lf 105563585773596))) (node (node (node (lf 1400975) (lf 12483264570) (lf 1400975) (lf 1400975)) (lf 7315267629) (lf 132506252353681) (lf 8389566557)) (node (node (lf 47830836387863) (lf 133056611369066) (lf 47830836387863) (lf 47830836387863)) (lf 102266796671155) (lf 136903762043081) (lf 3375425)) (node (lf 121508719763613) (lf 9150449853405433594024) (lf 1859683) (lf 3424633)) (node (lf 319523) (lf 125358554317000) (lf 132507057873069) (lf 105563719991326))) (node (node (node (lf 3154255887) (lf 827459) (lf 3154255887) (lf 3154255887)) (lf 1360113478899384334) (lf 5973385299) (lf 3187075)) (node (lf 117659959230615) (lf 12685090997) (lf 6241869851) (lf 3342667)) (node (lf 87971601793174) (lf 846779546229620890) (lf 1612345848116297766) (lf 105562780467216)) (node (lf 56628540153895) (lf 14564270279) (lf 7852679219) (lf 12885426211))) (node (node (node (lf 97316511015053) (lf 14630559834) (lf 97316511015053) (lf 97316511015053)) (lf 62125695688745) (lf 1540279456911474758) (lf 3490073)) (node (lf 119309428007061) (lf 101167352135846) (lf 53332555816989) (lf 3375457)) (node (lf 35736342732825) (lf 106115557187741) (lf 66527500754985) (lf 105563317338136)) (node (lf 3288670217) (lf 5436448843) (lf 112434676543674628493180980) (lf 126455514972206)))) (node (node (node (node (lf 9740205152083657170950) (lf 105565599039546) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 12550774955) (lf 6510223437) (lf 1024115)) (node (node (lf 5570256915) (lf 16241279077) (lf 5570256915) (lf 5570256915)) (lf 132504104607889) (lf 66526963769429) (lf 3506479)) (node (lf 12550660251) (lf 136901614297269) (lf 53332555800657) (lf 3285391)) (node (lf 106113677893785) (lf 12953460897) (lf 130307900137643) (lf 10469810204))) (node (node (node (lf 1663147) (lf 123158187999296) (lf 1663147) (lf 1663147)) (lf 11611234445) (lf 1080987069898621072) (lf 8389369917)) (node (node (lf 47830836371475) (lf 136355548954736) (lf 47830836371475) (lf 47830836371475)) (lf 3825639475) (lf 136903762026649) (lf 3506497)) (node (lf 8117288054694580748428) (lf 4094124075) (lf 133056343867619) (lf 3187075)) (node (lf 827437) (lf 98531217821732469624815622) (lf 1067481769849749676) (lf 123155906297886))) (node (node (node (lf 3154370575) (lf 16241279043) (lf 3154370575) (lf 3154370575)) (lf 97318524477583) (lf 14564368595) (lf 3293443)) (node (lf 84626873552489231146975240) (lf 16443220149) (lf 121510733439179) (lf 3490127)) (node (lf 1318945) (lf 35738222026797) (lf 128108608643239) (lf 15369109520)) (node (lf 100617059377319) (lf 15638077641) (lf 134706483716307) (lf 16107044899))) (node (node (node (lf 97316510998665) (lf 131956025983066) (lf 97316510998665) (lf 97316510998665)) (lf 62126769446957) (lf 119311441748167) (lf 3359007)) (node (lf 7969822190145161576596) (lf 1515577) (lf 68725987057741) (lf 3490145)) (node (lf 53330676293661) (lf 106115557073053) (lf 108807751456828358694338600) (lf 123155503644696)) (node (lf 12416524455) (lf 6241787981) (lf 1117027414004498644) (lf 136351119769646)))) (node (node (node (node (lf 110512261243017) (lf 123157785346106) (lf 110512261243017) (lf 110512261243017)) (lf 15772016811) (lf 6510223377) (lf 942187)) (node (node (lf 99516339658901) (lf 1015909) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 53332287234073) (lf 3391797)) (node (lf 981886983952629915) (lf 101717107875993) (lf 1585320401323032608) (lf 3482023)) (node (lf 123708011454621) (lf 680003) (lf 129758144315562) (lf 131951865233436))) (node (node (node (lf 11611119757) (lf 128655746220096) (lf 11611119757) (lf 11611119757)) (lf 12684992653) (lf 120410953392339) (lf 2040049)) (node (node (lf 47832447049751) (lf 16644014200) (lf 47832447049751) (lf 47832447049751)) (lf 7852204085) (lf 136903761928345) (lf 3195205)) (node (lf 1302559) (lf 3959775259) (lf 893029) (lf 3416479)) (node (lf 1876137) (lf 1646665) (lf 1657386792527921200) (lf 128653464518686))) (node (node (node (lf 96217938927759) (lf 123159664394326) (lf 96217938927759) (lf 96217938927759)) (lf 792729753094504590) (lf 14832836821) (lf 3482023)) (node (lf 101715094462613) (lf 1396146674501828646) (lf 120960977617050) (lf 3293523)) (node (lf 53328528793629) (lf 35738221977629) (lf 127558852821158) (lf 133050571571216)) (node (lf 100067236446375) (lf 8560262142083443769480) (lf 134156727894194) (lf 102266258800686))) (node (node (node (lf 114910844690577) (lf 15369764960) (lf 114910844690577) (lf 114910844690577)) (lf 97318524526737) (lf 118761685926086) (lf 3522847)) (node (lf 1269787) (lf 35737953558569) (lf 123709890977997) (lf 3228003)) (node (lf 53330676293649) (lf 1581121) (lf 136904835915945) (lf 131951596797976)) (node (lf 11879653513) (lf 15906480331) (lf 2039929) (lf 12214362166))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f82460c44508fd 0x1d3a461c27504f6 0x230e461874904e6 0xeba462c41d0819) (w 0x12c12648c787aa 0x232e3a087049193 0x1abc33bc7410ced 0x1a4a467c143119b)) (q (w 0x234e38388d18e62 0x235644085671111 0x1dfa46bc7410d5d 0x236645b88850942) (w 0xe2435cc6630d71 0x1c1c398867891b7 0xe2433086b691bb 0x3fc1a548df8cfa))) (q (q (w 0x238e398872e91c3 0x1cc438d48e58d66 0x14cc2ae48e78e5e 0x23ae25883ae91d3) (w 0x1cb2476c7410d21 0x1cc437948ef8cee 0x23c6290872f8e5e 0x1812479c16b0a41)) (q (w 0x19dc37748f58ace 0x1cb247cc14711ef 0x1d0437748fb8e82 0x23fe39886b291fb) (w 0x1a42480c65f0e11 0x23ec35048d791ae 0x24160fd85889207 0x19fa483c7410e31)))) (q (q (q (w 0x874132467f8cc6 0x242e0e8824a9213 0x1c62486c2ad05e1 0xab41a4490f91da) (w 0x244e13983889223 0x245634a871f0cf5 0x245e212817b0a41 0x246631286271039)) (q (w 0x246e0b581670ea9 0xe2429086030b85 0x180e35786ef0e32 0x55248ec19102a5) (w 0xc0c16f491f8192 0x120423085dc9243 0xd6c1c149238882 0xb4e16985fc924b))) (q (q (w 0x9be13785730b7d 0x249e1e683d50905 0x16fa494c9070e09 0x24ae30588e791ce) (w 0x984496c0310b3d 0x24c648a8144925f 0xe140a2835311c1 0x199432f86af0cf6)) (q (w 0x51a332c6910d2a 0xaba348c165015a 0x7742af48e1858e 0xe1c46681469267) (w 0x211c1b7882e926b 0x24e60628152926f 0x200249dc0c5029d 0x24f60a780c3018a))))) (q (q (q (q (w 0x1bda49fc0610fb9 0x250e35b89418df2 0x1c7c36a49458a3e 0x252625f80fc928f) (w 0x1a5c4a5c6f90dad 0x253e32e86a2929b 0x20ba4a8c8f70a3d 0x20724a9c81d0c36)) (q (w 0xe1a4aac1110226 0x196c3634957928a 0x23aa4acc689074a 0x197c34a48eb8952) (w 0x256e35a824f0d2b 0x18224aec7410d41 0x2574357495f91ca 0x1a9a4b1c2e312c3))) (q (q (w 0x19f417189658cc2 0x1b9639886e492cf 0x25ae23989698cf2 0x1cb4371c7410dc5) (w 0x25be4a7867892db 0x25c62e186630e45 0x25ce33e896505c9 0x1b4a331c6630d31)) (q (w 0x84c13049758dca 0x25e60ee82f492ef 0x2014400848f1025 0x25f637186ee92f7) (w 0x19f239ec73f0e79 0xc0c44446618cc2 0x71a33ec805106e 0x22843fc897f84fa)))) (q (q (q (w 0xa9432a869a9303 0xa0c3fc46558d0a 0x21840e3469b9302 0x260635e83a490c3) (w 0x1a224c1c8a1038d 0x54232dc1b90cb6 0x15242ef468980c2 0xd224c3c543130b)) (q (w 0x262e1a589898066 0x45c0a8802f06a1 0x93c47686ee931b 0x26464a18386931f) (w 0x9724c9c11b02a9 0x1840aa4995843a 0x8742cf4997822e 0x266e299859c9333))) (q (q (w 0x1b424cec95b070d 0x2686377899f8e82 0x1c1c2a849a38822 0x269e4a3867a934b) (w 0x19744d249a98822 0x269648086e68cbb 0x292468c8d10d45 0x26ae16a84670266)) (q (w 0x26b63d489a9028d 0x21d24d7c96b028d 0x246648c88270c52 0x9924d8c7310da5) (w 0xd643d249b383ba 0xd9c3fc49b586b6 0xd9c45949b78f12 0x159c2a849b98f3a)))))) (q (q (q (q (q (w 0x26f646f81469377 0x4da4dfc2cb0149 0x15242ee49c18a0a 0x24540a349c38a86) (w 0x197c38e49c5849e 0x14e24e4c5c3138f 0x1fda4e5c0350b3e 0x21b24e6c7e5091e)) (q (w 0x13c63ca888b09e2 0x273e11a82410b3d 0x27462a384030b71 0x274e0dd81c10661) (w 0x13924eac2710711 0x27661f089d78872 0x276e014802f0101 0x3144eec181029d))) (q (q (w 0x6ec0e0832e93bf 0x200c0e8887293c3 0x279614f834893c7 0x1cb430549e78412) (w 0xb1c167834a93d3 0x27b6468825093d7 0x1a044f7c7370c99 0x18224f8c1b90006)) (q (w 0x7242a949f38942 0x118e23180a493eb 0x20fa4fbc3db0041 0xe1a4fcc8b10606) (w 0xa4fdc24d11ae 0x182a326c64f0c9a 0x144a327c2e31206 0xd4c1c2490388b2)))) (q (q (q (w 0xc04181878293fb 0x1f7418187e093ff 0x280e08d84de9403 0x27ca502c3090c11) (w 0x7442a949f38612 0x14de2a18536940f 0x168a504c65f0d49 0x28360198a0b806a)) (q (w 0x283e01780310b45 0x1b42508c3030711 0x197c35a4907920e 0x1c761c4865f8e3a) (w 0x542509c3030f5d 0xb8250ac033005e 0x28661c28a1792c2 0x286e11a823b04c1))) (q (q (w 0x1c2250ec1f504c1 0x243c12647099412 0x1a8c47f83849413 0x23fe0e882de8d47) (w 0x1b2a36dc7370db5 0x2cc3bb46cb8e6e 0x27f64fe834a943f 0x9cc3f982710eb9)) (q (w 0xc244224a21848e 0x289622284e49447 0x1c1a513c5a70b81 0x13fc1d74a298e62) (w 0xd761ae878e9457 0x28b6130803302a1 0x1202517c45f075d 0x23ec3684a31879e))))) (q (q (q (q (w 0x28ce1fe84de91f7 0x28d625284ab075d 0x28aa51bc459075d 0x14a40a84a3989fa) (w 0x154438482e29477 0x28fe2f28606947b 0x1a62520ca090b81 0x7dc0f1469992e2)) (q (w 0x1af24b8c2f505e2 0x4c1d2800313de 0x36c04e8099002a 0x17f200ac16d01b2) (w 0xddc09a409985ae 0x16c0a849ef807e 0x291629785de9487 0xd32523c2ad06a1))) (q (q (w 0x25640dc4a4986da 0x16c0c8815092b3 0x293616b837c9497 0xeea29ac5430a69) (w 0xeb42874a4f879e 0x1094290450d8a1a 0x294637c87208a1f 0x1772529c4450901)) (q (w 0x110c26f8a5588ca 0x296628084de94af 0x121252dc4910a39 0x25841c44a319462) (w 0x6e252fc2e114bb 0x23dc28e46558caa 0x28ce51984e494c3 0x178a531c0af0285)))) (q (q (q (w 0x156c29b4a65855a 0x137c01a84dc94cf 0xb844b7814694d3 0x29b61b3838494d7) (w 0x16da4afc95f0709 0x46c1a545b7880a 0x13942cc835094df 0x268428d4a718236)) (q (w 0x29d61e9802294e7 0x11cc53bc97d0a41 0x12ec25a83ae94f3 0xb3416b8348896b) (w 0x29f647b852094f7 0x23c43054a7f828a 0x22a478c5670942 0x287413240238046))) (q (q (w 0x2a06324837c943b 0x1bda541c18902a5 0xab42ef46f794a2 0x15a421185bc94a3) (w 0x2a1620e85c08847 0x147a543c10f02a1 0x26842064a89883a 0x25943744a8b8a42)) (q (w 0x2a364b782e092cb 0x2a3e2388969028d 0x16f2548ca7d0285 0x25ac0a14a93883a) (w 0x884523496b817e 0x2a5e20d8520952b 0x1fe254cc41f0e91 0x1b1c1d24a9b8c36))))))) (q (q (q (q (q (q (w 0x2a7630e87f88d8f 0x1a8254fc52f0b45 0xb8428e86a191fa 0x1f743f08a0102d6) (w 0x2cc0be8a789543 0x2a960ab814e9547 0x24a62de89290a99 0x1f9a374c6f90dd1)) (q (w 0xef423f4aa79536 0x2aae30e87de9553 0x13943fc8aad823a 0x186c3f34aaf954e) (w 0x2abc1f58aa69563 0x1bec35c8a6c955f 0x55407281509567 0x2ad60ab815081cb))) (q (q (w 0x542354c6bb0d51 0x2a8c3b44ab78062 0x2ace559851c9547 0x146a54eca9d0fbd) (w 0x1f8255cc5bd0dee 0x78c1774abb8c86 0xbbc0de81e2957b 0x2b0605f8142957f)) (q (w 0x10141ff8aad09c1 0x1f9c22183af0ff2 0x2abe3f68aaf1536 0x1af2561c1a30ed1) (w 0x1af61d286fd0e6e 0x2b161d78443154d 0x17bc36286ed0e51 0x159c2a64ac7874a)))) (q (q (q (w 0x68e0d187489593 0x2b2e37986e508e1 0x177a566c31905dd 0x13822f9c5f30552) (w 0x2b462d18acf8066 0x1572360c6c10749 0x24142b14ad38776 0xb5c1a549058aba)) (q (w 0xf9c27f84dc95ab 0x2b660fd858495af 0x1fb41d78aad1465 0x2ab63fc861b0fce) (w 0x2b6e239897d0a35 0x1372362c6c50749 0xb342fe4add87ce 0xe1256fc5dd0bc6))) (q (q (w 0x1812570c31102de 0x268428f4ae38e5e 0x2b9e0268ae5881e 0x1482574c4cd081d) (w 0x129c55449a39346 0x1d0436888c495d7 0x2bbe22f84dc95db 0x2aaa578c11d09c9)) (q (w 0x2bce2cf84e5068e 0x2a8e24384b71545 0x53c27381570a3d 0x2fc3d4811b09be) (w 0x185417b82e1014e 0x1f7c15687dd1546 0x1c2c2a6861d0aca 0x1c7c37c86ef0d4a))))) (q (q (q (q (w 0x1b4436a86d70e82 0xf841da841d118a 0xa7c2ee852f15e6 0x1f942f885e10ff2) (w 0x1fa43f987e115d6 0x1f9c320863f0c86 0x2ab43f78aaf1536 0x29ce53988c48dab)) (q (w 0x23d2551c0bf05c1 0x11a247dc8c511f6 0x129455444698142 0x2bd601b859a95d7) (w 0x7241774af78b3a 0x1fbc56487f295f3 0x2bf62308aa895f7 0x239630588e50709))) (q (q (w 0x2bce3f383eb15e5 0x2abc57fc5e10ff2 0x68c2964b019536 0x2aaa0d1c4150842) (w 0x2bec500852f14ca 0x1be4396870b0c0e 0x103436886d70e82 0x1b463f787f30ace)) (q (w 0x125418889b712bd 0x1d243b48157033a 0x105421081a30a5a 0x19243f987e10da2) (w 0x1fbc1da87f90c8a 0x172420a8a8a8347 0x6ec11d816b0b0e 0x29c408a837d0f52)))) (q (q (q (w 0x18742cc87df0692 0x2abc3f68af30bc6 0xed41f087f90daa 0x1f9c32387e10fde) (w 0x273447d87f31536 0xf841da81a30fd2 0x17d423284dd09be 0x1fdc5568b010bca)) (q (w 0x2a6c3f387ef0daa 0x26c438341a38fca 0x68c2308afe8da3 0x68e54d8aad155e) (w 0x2aa422f83eb09b9 0x2ab454d87e70346 0x1b5647e87048347 0x29ca36bc36f0695))) (q (q (w 0xf8427383b5083a 0x2312382c4e509be 0x14cc57a4707876a 0x2abc0d187419336) (w 0x23ee02681448347 0xe2247ec3b10821 0x26a40a249b18602 0x15242fb49a9809a)) (q (w 0x17ee2a485fa8bef 0xb4a2fcc5490bf1 0x15242fe42d38a92 0x160e2a285828bfb) (w 0x16222c2c5450b09 0x151c2dc45898a8a 0x16ce2a385b28b73 0x161a2dac5470b69)))))) (q (q (q (q (q (w 0x119404c45878a8a 0x15d629e85748133 0xeda2a0c5410bdd 0xe741f243b78736) (w 0x83e0d8820e87cb 0xa922bbc53d0aed 0xe7c21e42a58366 0x14c60da8530887b)) (q (w 0xa2f7c6570005 0x194400146578cb2 0xe32980028ca3 0x6e2329c6810371) (w 0x1a140dc46598d06 0x6e634381b88d03 0xe92162c69f0589 0x1b0c1d246838d7e))) (q (q (w 0x1a1639d862a874b 0xb12315c7350c55 0x1cc433642c58e7e 0x19ae38f866a8cdb) (w 0x19c2337c6f90cdd 0x1cdc37e46718d76 0x1a2e39b868a8d0f 0x1962315c7370c55)) (q (w 0x1ce434146598e72 0x1a7e39586fe8d07 0x1b02328c72b0ca1 0x1c5c00146bb8e56) (w 0x1a0638b86808007 0x19a21d2c7170749 0x1bb436f46698dda 0x17be37685ee8d7f)))) (q (q (q (w 0x199a360c6ed0d89 0x1ab433a46678d5a 0x1a3e356868e8ceb 0x14c232bc6ad0cad) (w 0x14e2298c53b0742 0x152404c45398a86 0x14ee01989ca8133 0x68a356c9a50a99)) (q (w 0x1b02361c7ed158a 0x14c2362c4930916 0x13fc56746df8e02 0x2abc55383e70b3e) (w 0xba447046c38d86 0x1be61ac83848ddb 0xe1a37ec3110711 0x197c2e046ff8d72))) (q (q (w 0x1a7238fc3870e2f 0x18643fc472b8bde 0x1b0e36187318fe2 0x12423989750825) (w 0x116452a4735814e 0x177c22d85e28e6f 0x1cee4d381448e73 0x2dc32b473f8826)) (q (w 0x196a4d2c147017a 0x26dc1c349cb86ca 0xc441c24a559186 0x4ec16a80a294e3) (w 0x1702539c13705ab 0x1cec2074aab8842 0x291614f8a448e77 0x1e241ad81150fbd))))) (q (q (q (q (w 0x137a556ca6d070a 0x16e2562c0ff0872 0x2bce2d18acf8472 0x1c4a57ac0a70905) (w 0x5845474aff8d82 0x15d2580c495015e 0x1382581c6590e22 0x1345804b058236)) (q (w 0x6940c987690f52 0x16ac2d489589603 0x2c1e053814e92b3 0x2c2621c83e109b9) (w 0x2c2e1c4865f0b85 0x1f8446186fd0ed1 0x6740ab819f0332 0x2c363f681c68dfb))) (q (q (w 0x15d21dbc00d076d 0x5f41c24b0f83e6 0xee42bc855c9623 0x2c561dc855c9627) (w 0x1c02589c5331625 0xedc20646bf8d7e 0x14cc56f43b7881e 0x2c66299859a962f)) (q (w 0x181430582bf0a81 0x2c6e0638482857f 0x2c761fb83f10819 0x2c7e20880090cad) (w 0x11bc23980930879 0x10f458f86e09643 0x24e23784730126 0x44c591c3eb09c1)))) (q (q (q (w 0x68c1df83a4964b 0x11bc59084390dba 0x2c9e3fa87e30fd6 0x1fb41d784430345) (w 0x181458786089653 0x16b41f3859a961f 0x2cb61ba81c69657 0x29a2597c3e50819)) (q (w 0x196c38a4b31888a 0x2cce1f38b288e2b 0x2cd651281130a25 0x2cde1c289430a39) (w 0x1fb458b83a90345 0xe9c1d48b349673 0x2cd622281a307d6 0x1fe259dc1131449))) (q (q (w 0x4745914b3d8c2e 0x2cf659e87f4967f 0x1b3a103c019040d 0x26fc07c4b1f963e) (w 0x2d0e1f0840e9683 0x46c0aa84e10092 0x2d1e11085a2968b 0x18743ef83eb0a66)) (q (w 0xe9c2dc4b498ff2 0x2c642d18aaf0472 0x2d2459e4b4b8a66 0x2b461f58ad09693) (w 0x2d362b183d10abd 0x1cc2565cacb0a39 0xea42fe47319692 0x14d42cc8a7b0346)))))))) (q (q (q (q (q (q (q (w 0x2d261568a650bc2 0x57c5a4896b0fb9 0x45408d87890f52 0xed426f84dd01fe) (w 0x2cf43988a9d0fde 0x2afa54ec7e5139a 0x23d255fc5fd05a6 0x238c049846f08a2)) (q (w 0x1bbc379899f0dc6 0x2d261da841d0a36 0x144c04c81150695 0xab41d383a90bc2) (w 0x18743f887df0346 0x2d3e28a87f90c32 0x1cd60a88735029d 0x55c0c18a991515))) (q (q (w 0xa7c55047358e6a 0x16643d48351017e 0xf843238adf0e6a 0xea4289811509ca) (w 0x1fc43ef81a3074e 0x1fb43fc86190c3a 0x2d3c3ee83b50a2a 0x1fbc2738b490fe6)) (q (w 0x1fdc3f284c90b96 0x1cc454e87e30f92 0x17f239ac9cd167a 0x2cfc3f84a9985ae) (w 0x2a7630e87df0c32 0x290c3d44aa18ff2 0x55c32387e102d6 0x1b9437984e70a3a)))) (q (q (q (w 0x146c3f9841f0e92 0x2a8427384d91692 0x10e423786e50de6 0x1cc43f783b50e6a) (w 0x1f8c2648b3d0b96 0x27343f287f70f92 0x29c2424731954e 0xac24e6c3b10e6b)) (q (w 0x2a861a8834d0592 0x2d263988b311679 0xb825a7c9510285 0x2cd43f84b518b9e) (w 0x2d4e28a87f90c32 0x2cf25aac30911e1 0x2a9c3988b4916a6 0x2a9e088834c8e63))) (q (q (w 0x112456b4b498442 0x19143f44b53875a 0xec42ae4b578e62 0x295652a87e096b3) (w 0x2b863c489b715c1 0x1e243f0817314a9 0x2b845614a558e92 0x1fba561c7e114aa)) (q (w 0x8642dc4b5b91d2 0x1bf637e8ac296bb 0x1fb45a584d7162d 0x186c54e87e69587) (w 0x26ac4c54a9d8ff2 0xbdc50080fd055a 0x1ea408d8a4a9403 0x6c5008a6d02ba))))) (q (q (q (q (w 0x1fe45708a550ed2 0x14043c485250d86 0x2d742cd4a018fc2 0x2b7c26b8a558b46) (w 0x1abc4658afb0a5e 0x2b0c3f783b51402 0x1f943fb87ed153a 0x18643f8861b0fce)) (q (w 0xea41d3861d0fbe 0x1fe430b87f50d86 0x2d5c3f987310fd2 0xdb410c834c95c3) (w 0x1fa43248ae096bb 0x16a42de4ae18e62 0x17a447a4b5f8832 0x1c045af86c5164e))) (q (q (w 0xed42b38afb0a62 0x271c54e8ac30fde 0x1ad437188cb11c6 0x1fac37e86af0d66) (w 0x1f9c3f287f70fc6 0xea430c87f10c36 0x1fe430b87f50d86 0x2d5c3f987310fd2)) (q (w 0x2ce43f745e995c2 0x2c044d68439076a 0x1d24057804d0842 0x6940d387a90ed2) (w 0x2b840ab85e90326 0x1fd43f88b570fe6 0x1fdc3f286170c32 0x6963fc87310fd2)))) (q (q (q (w 0x2cf43fc8b311561 0x1ae450041a7834a 0x2bec30e870d0fbe 0x2b7c1d883b90a5e) (w 0x1fdc3f684451182 0x19143f983a90ff2 0x69c55886c30956 0x1cc43f481a5167a)) (q (w 0x1fa40d385290ff2 0xf8427041a58e62 0x1fa432481a4834f 0xab417741a58e62) (w 0x141428183ae8bd3 0x168c2028ace8d87 0x1b2c4c046fd8b36 0xfc4398cb2f0d97))) (q (q (w 0x1074383848d076a 0x2bfc2bb47ed88a6 0x26b631f87f28fef 0x157a500c04902a1) (w 0x12447e4a9d83be 0x1d22558c1550906 0x129c1d747499486 0x15f458a4ac3895e)) (q (w 0x13cc244851a959f 0x15741e78ad295c3 0x12fc25b83ae95f7 0x2c0636783e495ff) (w 0x231e22f8401118d 0xe1258ac13301f9 0x7c43fb4b3986b6 0x1fde2de85c1078e)))))) (q (q (q (q (q (w 0x29e25abc35b070d 0x1b3a5b0c165015e 0x1344de4b638cae 0x1d263a487a896cb) (w 0xcb45b3c01901f5 0x2bec23b81a296d3 0x11de4748533079e 0x11140d183d108fd)) (q (w 0x15f45998b4a95f7 0x10141ff84dc9667 0x2db620083ae96d7 0x1fc25b7c2ad0695) (w 0x12bc0d18b718c32 0x186c3f381a5088a 0x14bc2cd4b73967a 0x11bc37389010a9a))) (q (q (w 0xf9c58c87ef076a 0x68c5578b290872 0x15941ec8b710fce 0x1f9459e861b090e) (w 0x46c3824aaf96e6 0x12fc3b48b610f52 0x1b2a0d1c4870346 0xfc43198b2f0846)) (q (w 0x1bcc383851b15c2 0x1b9c3728947138e 0x1f7c0d1843908de 0x1f8c3f5841d0c3a) (w 0x186c3f384870fd2 0x11dc3f783b50b16 0x1f9459e81a5155e 0x68e0d289ad16e6)))) (q (q (q (w 0x2dc223bcae10125 0x290a0d1c7f90346 0x5ac3c487a9021e 0x190c3f088c302ee) (w 0x4543a446cb82ae 0x5fc0b587df0e0b 0x1f841c18925136e 0x185432186cb05ee)) (q (w 0x2d6a3a4c1570ff2 0x1aea492c3b1076a 0x2cbc59386cd091a 0x1f8c3f5858b124a) (w 0x145c59349b78b96 0x145e2e58925136e 0x2cbc237843b163d 0x16a44cf86e3164e))) (q (q (w 0x146c56d8ab90dde 0x10743f887c90fc6 0x5fc0b58058936f 0x154428f86690016) (w 0x14c446589410e02 0x2d7c49487190e42 0x1fac20887310b52 0x1224246841d0fc6)) (q (w 0x14c202cc3b5136e 0x1c642a68b5f0d7a 0x19a6369899f1452 0x122433480591575) (w 0x1fbc1da89b7091a 0x1f8c3f585bb1666 0x1f942b287f90b96 0x1663f887e715f6))))) (q (q (q (q (w 0x1b8c4a087ed08ed 0x16f438c8721133e 0x1643f78633076a 0x18fc3f98b33083a) (w 0x1fac2b28afb0fca 0x1f9c2e587c90fc6 0x1663fc86190fe2 0xf9223bcb351661)) (q (w 0x241d1843b16c6 0x2314208809308de 0x2b6c377899f0dc6 0xd32334c41d0a36) (w 0x2ab410c86bd939e 0xc9c19687e1161a 0x18543a4864305ee 0x10c04047498ff2))) (q (q (w 0x13942eb86fc8fdb 0x1f841c08aad09c2 0x179431e86430d96 0x271c39e85c10e92) (w 0x1bec37a86f10d72 0x5421c0c5bb0ff2 0x5ac3c487a9022a 0x147a31ec15702ee)) (q (w 0x1242d4863d0702 0x2314208873107c2 0x1224246841d0fd6 0x12443b486430fc2) (w 0x1f242e589250cd2 0x1f7c23b87e50fc6 0x1fe430c87f10c3a 0x1fa454d80590fce)))) (q (q (q (w 0xe060d28b3d0346 0x5fc0b587050f11 0x1bd428f815702ee 0x190c3f08381128e) (w 0x1f9c30e87df083a 0x6943f48a9b0ff2 0x1fba1c0c1a5135a 0x1cc41f084231696)) (q (w 0x1fac4a389c7118a 0x10742dd87f10fc6 0xbe42f487dc8847 0xe140e4865b05ee) (w 0x1f842b5855304ee 0x16f42e087f70a62 0x28a438c87010c86 0x1b4c4cf86c70d82))) (q (q (w 0x2c9c28b848d0a32 0x107421186b50dce 0x17fc3e487e30fd6 0x18dc30e87df0b96) (w 0x249427b84f30c66 0xe042738b310fca 0x1fe430c87f10fce 0x1fa40d18a9b00b2)) (q (w 0x6944d68b3d034a 0x68e1568abc80b3 0x1660d2864100b1 0x17020d2c2f70c29) (w 0x1b0c27042778dee 0x108e397851c8703 0x73e2b781cf0a9d 0x51a23bc5d105c1))))))) (q (q (q (q (q (q (w 0xff45174517817e 0x15ae08e8a948a33 0x11042b7c5f10bb9 0x18f646d86fa8ba3) (w 0x19a61d383ad0981 0x28da365c2c9055d 0x1bdc29046f187fa 0x123c29047018b7a)) (q (w 0x1cbe22b844a8e0b 0x1cf62ae83d91209 0x170a3a4cae30a41 0x109428787698dee) (w 0x1ea61ba81348f13 0x143a3e4c0ad14d5 0x54a13bc42504ee 0x14cc48247df8186))) (q (q (w 0x17f40e085b88fcb 0x194c345820e8fd3 0x1fbe08581508fd7 0x1fc63fd86291005) (w 0x20523f9c1170232 0x1d2c0c1878b09f6 0x111440847f7883e 0x1b8c238861f1002)) (q (w 0x29c3fb85210dde 0xfac0aa8151101a 0x137c27084390062 0x205246dc7f309ce) (w 0x185c40a49058c32 0x20042228811124b 0xfac272843908e2 0x5540538905101a)))) (q (q (q (w 0x147437786e30fe6 0xd343fd492991b6 0xe1c19b89ad86a6 0xbc3a58271049a) (w 0x24a4024805b127e 0x147437d86b90cc6 0x98246dc7f311b6 0x99c13987dd127e)) (q (w 0x26de30d88149253 0x236e46d8a379006 0x2a6e2cf85c504c1 0xd3231ec63d0a41) (w 0x290c3a54aad8436 0x148428e841f0fee 0x2abe02d87ee8fef 0x5ac3a5878b0f56))) (q (q (w 0x2aee0ab817f02ee 0x16942d3859f1019 0xe1c5ab89ac95c7 0x11ac4bd88da935b) (w 0x26b257dcabb0a2a 0x203c40a8ae30e2e 0x2aec1388afb0c7e 0x139c26f88028e2f)) (q (w 0x11c428d84390996 0x267c3718941081e 0x2b8c2e087190e42 0x20544bd880f04ea) (w 0x1c5c3fe86430c8e 0x132e2358515083e 0x200c4068501167d 0x187430d86190ff6))))) (q (q (q (q (w 0x132c4028b0d902a 0x29c49f8031005e 0x124016893d029e 0xf845714b278302) (w 0x271c4a385c1081e 0x1fec08d88029653 0x932598c61d0c36 0x12b42414b338412)) (q (w 0xd9c37f86d8966b 0x61c294878b168a 0x1fec401814f02ae 0x108430e861b1662) (w 0x1ff440a880f1442 0x1d2c3ee86490c8a 0x198c59989ac8dff 0x191c3fe4b318d72))) (q (q (w 0x2cce13a8271101e 0x139c27684e11005 0x1c5e20f8716967b 0x1ad43c581731359) (w 0x33c2108b29164e 0x191437f8815101e 0xbc0168717100a 0x91c23580490062)) (q (w 0x2aca37fcb3300ca 0x16c3a5471789f6 0x1fea37fc93f0dfe 0x2a9413b49ad8c3a) (w 0x132c5718b33014e 0xc4017802d0e96 0x2054024893f00b6 0x203c235864312f6)))) (q (q (q (w 0x1ff432488050c8e 0xc4440944cb8dfe 0x204c250876a8dff 0x2aaa552c6430316) (w 0x1daa559c03115c6 0x55c0bc893d927a 0xbc55987231662 0x9cc3f98a4b0e96)) (q (w 0x19143fe8815101e 0x2ace26580490c92 0x2cc437d8b3d0a3d 0x3143b54b279576) (w 0x12459388149663 0x107c599802d0062 0x16c3a58ab3100a 0x1284552893c967b))) (q (q (w 0x24f2552c6431026 0x2a9413b891702ae 0x203c5718b290dea 0x2cf43fe8647102a) (w 0xb43a58b33083e 0x12402d8031005e 0x9de55988050996 0x24fa265c21d06a1)) (q (w 0x1284598427784ee 0x245e28a881312f6 0x1ff249ec5330b45 0x107c28f493f8c86) (w 0x15c42b98958954b 0x1f745998a268ae3 0xd34110821b101a 0x1bd44e38391135a)))))) (q (q (q (q (q (w 0x191c40784250a46 0x1e2c27d818f0e96 0x55448b8815030a 0x1fcc0a881570c86) (w 0x148e324880504ee 0x17022b9c0cf02a9 0x8841a849598b52 0x195c15187fb1567)) (q (w 0x35c1628013053e 0x170c30085710136 0x128c24d86c70b82 0x289c4068959002a) (w 0x29c40387cb0ffe 0x271c359866d0d62 0x204c188838b0d6a 0x9ec0c6876b0c82))) (q (q (w 0x6443a58645101e 0x1ff440a836702ae 0x5440c3878b0a46 0x108413b87f302aa) (w 0x19140c8880f0e96 0x4e13b87f302a2 0x24a43ee821b1359 0x1bec35c838704e6)) (q (w 0x4c40281570a3e 0x1fcc0a885230ffa 0x245c31f880f04ee 0x9dc0aa8013100a) (w 0x29c43b540158fe6 0x200437d80c50d72 0x204c48b8afb0fee 0x9dc0a8815702aa)))) (q (q (q (w 0x1ff43f98013100a 0x197c51340d78a46 0xfac13d880d070e 0x200c0c184e10e96) (w 0x139c27d84ed0f16 0x5440ab88db002a 0x148c3fe82770fe6 0x35c31f880f083a)) (q (w 0x5640a8013100a 0x1f74599804f164d 0x1d2c01b821b083e 0x1e2c3fd8183069a) (w 0xd4c40a836706b6 0x1ff40098805002a 0x9dc3f981510a46 0x12841888b368027))) (q (q (w 0xc341b08384802b 0x9a4136865281af 0x142428383ae84ef 0x9a413681b88547) (w 0xe2e08d84e4858b 0xd3424dc2c906a1 0x148e40481c68947 0x17722b8c1150699)) (q (w 0x29e2300c46108ae 0xa34130466d8282 0x1fce10e834c8d63 0x111a3fbc5330c01) (w 0x117c515445788ae 0x245e05789ae91b7 0x1eaa494c1d90abd 0x61c0a849598026))))) (q (q (q (q (w 0x139c28e49af821a 0x27a637189e89457 0x103a538c2ab0691 0xea426249a19342) (w 0x7fc53a44c38986 0x148a262c083010e 0x79253ac37706ea 0x238c47a4ae383f6)) (q (w 0x2ae4379862d15f7 0x2bca55cc5670a36 0x972579cb190a66 0xca42914b2783b2) (w 0x4140a24b29864a 0x10341f985bc820b 0x1c64385894b0832 0x12cc3bb43f39196))) (q (q (w 0x1e1a598c3010cfa 0x16942e04b3382ea 0x15940e4864e967b 0x93a5a2c55d0ac6) (w 0x83450446998d32 0xb241be420d944e 0x13825a5c23b1413 0xbb41a84b57806e)) (q (w 0x258e4b1838896b7 0x2db2397c72f0905 0x2d8e27284e108b2 0x178c2ee82cd055d) (w 0x12041e783bc96db 0x11142f14b71890a 0x177416685e296e7 0x89c4f84b75888a)))) (q (q (q (w 0x2dd415785e296ef 0x86c5504b79888a 0x2df60ee82f296f7 0x77a4b1c30112c5) (w 0x2dfe2ae856303f6 0x2e061ac8173070d 0xac2598cb311009 0x2e0e1a6835106d6)) (q (w 0xeba5c2c4050b71 0x7344f84b878772 0x1a2c32941cd83a6 0x26c613989b083a7) (w 0x120a46bc8d70495 0xb7a5c4c3d907a2 0xe25c5c6af12ba 0x13825c6c2390486))) (q (q (w 0x9042dc4b8f8dfa 0x2e4e1dc84829723 0x13825cac4c70901 0x2e5e578844908b2) (w 0x2202224c4590891 0xffc2d14b9983a2 0x15c3a343ff8b3a 0xed42084b9b809e)) (q (w 0x2e7e21085c2973b 0x20d2380c41d0e01 0x2e644024ba18c36 0x2e8e21087549733) (w 0x10744d0c9a10a41 0x2e9e05f8470974b 0x1d3a5d4c0450115 0x2eae41b87af02d2))))))))) (q (q (q (q (q (q (q (q (w 0x2eb61f384ff09c1 0x20a43e081030f3d 0x2ec627d851c975f 0x2eaa5d9c5af0b39) (w 0x2ed60ab808b1236 0x103a5dbc0bf14d5 0x2e441a64bb9883a 0x1b4a5c8c3ff0b3a)) (q (w 0xed4383865d8cba 0x2ef602b87ae9777 0x210a5dfc5ef0d19 0x71a5e0c75f0512) (w 0xa0c4bf4bc39132 0x2f1641181c692ff 0x9825e3c11b06a1 0x45c1a64bc9805a))) (q (q (w 0x2f365e4834c9797 0x2f3e3dd81c70422 0x71a5e8c3b50f79 0x20ec0e34bd38f76) (w 0x177c39c82d297ab 0x2f66211860897af 0x158a5edcb4d0775 0xed44194bdd8a66)) (q (w 0x14cc2af4bdf907a 0x2f8e167834897c3 0x2f960fe81f704b9 0xd325f3c459088d) (w 0x2f8a5f4c2111436 0x13bc3d24be3858e 0x45c40f4beb89da 0x2fbe20e852097db)))) (q (q (q (w 0x2fc620e86471051 0x2fce43d84a10ee9 0x14822c3cb890b0d 0x46c1a64b89883e) (w 0x2fde5d68a3497eb 0xe9c1d6844b1729 0x1e4c27d887c972b 0xbc1a64beb97d6)) (q (w 0x29e25fcc11702a2 0xed44054bfb876a 0x2ffe0188a2497fb 0x2b6a600c0cf029d) (w 0xea42884c038922 0x2fac2784c05874e 0x301e065848089e3 0x302610d805d04c1))) (q (q (w 0x302e213842b075d 0x1e1e48007002d 0x5e21a83a7086d 0x9cc1e4c5670b7d) (w 0x11bc4ba840c886b 0x1f0c31087b4886f 0x303633186ea92eb 0x137a216c42d075d)) (q (w 0xf3c4744c0f822a 0x76c1574c1187b2 0x30562bf855e9827 0x2a7260bc61b0f8d) (w 0x25341274c198b12 0x305e60b87b49837 0x2f5c1784c1d87d6 0x1eb430e87c6983f))))) (q (q (q (q (w 0x30742d182211843 0xbcc1574c1d8a66 0x309630e87ac9847 0x309e2d68579075d) (w 0x1dda614c6290f69 0x2222615c48f092a 0x30ae61587830922 0x217e42f84a10ee5)) (q (w 0x10ca616c3b50aa1 0x21a2219c3a9075a 0x22ca42fcc2b10be 0xf445544c2b87c6) (w 0xbc12e4c2f88fe 0xddc1ba8bd29863 0x24be10f892e9867 0x1f0a618cc3104c5))) (q (q (w 0x18cc2e04c35983a 0x267c37787190a36 0x30e6319851a986f 0xf94107868f0d9d) (w 0x198c126861b0c3a 0x16a42d58c390df6 0x6dc10745a98b82 0x1b3436786bb0d1e)) (q (w 0x2b8428d84f707ca 0x2504126861b0c3a 0x16a439187210cc6 0x103c208839d0766) (w 0x1eda0dbc41d186e 0x16a648d874702fe 0x52235dc41d101d 0xa4c291472180ae)))) (q (q (q (w 0x27c07e491b851e 0x30de02b814695c3 0xd661ac817712ad 0x16da255c4ab11b5) (w 0x151456c45b78a8e 0x255e18d8b2891b7 0x1a2d4c5a91755 0x150c29d400783d6)) (q (w 0x14ee1bf8b3083d7 0x2b7a56cc547184d 0x12445b04adf9386 0x2cc609f8bb49653) (w 0x520e6c1af0399 0x13c208401582fa 0x1e925b0c3b5083e 0x177a5d5c88b02be))) (q (q (w 0x137a5dac7390bfa 0xeec4744c2789ce 0x30ee20f87629873 0x71a61ec41f0e89) (w 0x2bda61fc3190626 0xed421b4c418a8e 0x31161da88aa9887 0x2f22623c1710f1d)) (q (w 0x2d342c44c498066 0xf845dc4c4b8abe 0x313e20e8bfa989b 0x31464558567117d) (w 0x28b2629c0610fdd 0x176c29b4a2d80c2 0x315e018826098ab 0x15da62cc0c3029d)))))) (q (q (q (q (q (w 0x17c48e45778e2a 0x16741ff85b88e2b 0x228c2b388b098b7 0x317e44e81c698bb) (w 0x2cf25edcbdb0ac5 0x176c2724b3d938e 0x107c5fd4c618a72 0x108e211860a98c7)) (q (w 0x31961b6836b038d 0xbc2633c36b1315 0xab45eb4c69818e 0x2ed40ed853498d7) (w 0x31be15685e918db 0x289a638c5091469 0x7d42f44c738842 0x150c61f4c758346))) (q (q (w 0x31de2a181c6987f 0x17ea63cc2a7038d 0x10843af445b88b6 0x1a0634086aa98f7) (w 0x2f32355c5670c0d 0x11142ee4c7d843a 0x3206080865698ff 0x1382641c9411511)) (q (w 0xfac5784c85822a 0xd341b98c78990f 0xf3c5174c8986a2 0x2fba1e7c481090a) (w 0xed423a4c8b9282 0xab415385fa991b 0x323e1b68c5a8bf7 0x972648ca0f1211)))) (q (q (q (w 0x8f42ce4c938476 0x9d43a34c9598b6 0x32660ee82ee992f 0x31e2613c439184d) (w 0x326e17882f303b6 0x153a64ec1db17b5 0xa0c5934c9f8ace 0x24e1da80929943)) (q (w 0x123c3d98445190d 0x1efc30d8ab90f6a 0x185c3e1841d0c32 0x13ec3de86430f8a) (w 0xdbc3c387c70f6e 0x1efa651c6470f82 0x185c30c87c3183a 0x329e30b87c2994b))) (q (q (w 0x328e3e38ca51945 0x193a654c21d1941 0x193e18484950166 0x32ae5f18be518ed) (w 0x289256acad514a1 0xe0a656c033006e 0x1de40e34caf92b6 0x32ce44881c69963)) (q (w 0xc6465acc771769 0x234c1274cb7863a 0x32ee21483ae9973 0x1dce05f80ad0ee5) (w 0x1d0a51ec1d11479 0x206a65ec17502e2 0x32fe3b687ad015e 0x1dcc3b580af1001))))) (q (q (q (q (w 0x744056877a8ee7 0x5840b287549003 0x330e43f81c69983 0x2712447c88f038d) (w 0x25342074cc583a2 0x744454494d849a 0xf3c26f4cc79026 0x2302664c4451466)) (q (w 0x2302665c3d107b2 0x30ba666c3cd07aa 0x146439b88c10aaa 0x28cc5128ccb075e) (w 0x23e22aac44509be 0x333e5448c2f80ae 0xed4668c0570825 0x335605f82e299a7))) (q (q (w 0x222a66bcb770495 0x31541a84cd98c3a 0x2bc408e82210b46 0x220c30c888a98ab) (w 0x207c2a58c5519b7 0x186c4454cd999b2 0x336666c8cdd90da 0x21b466fc3eb1105)) (q (w 0x222c670c61b0c32 0x17945224cd999b2 0x28a430389210a9e 0x2e7a522c8e3129e) (w 0x183c528471d8e3a 0x864488460f98d6 0x1c26384854e99c7 0x2a7a672c0570f6d)))) (q (q (q (w 0x324c6554a9f87c2 0x339e13983869927 0x93a674c0b312c5 0xf9c2cf4ceb80ae) (w 0x16742e28c9499db 0x102620485b899df 0x17da678c0571389 0x230c4204cf388c2)) (q (w 0x7f414c48c39442 0x1dec0b187bc8533 0xd24173825c9443 0xdb410b891099eb) (w 0x33e615685e099ef 0x33ee1808a171361 0x290a67ec61710cd 0xfac2d14cff822e))) (q (q (w 0x340e27986c09a03 0x181a4e5c3611395 0x267c5dc48e791ce 0x33bc1208bcc9a0b) (w 0x341e10e859d18b6 0x92a684c61d10d5 0x13cc3634d0b841e 0x82462d4d0d89ee)) (q (w 0x34461108c5a9a1f 0xab45da822114f5 0x127454b4d1394a2 0x2a5e27b8d02893b) (w 0xbf618382fd0cb5 0x2bca183c1bb1a21 0x342440d4d0387d6 0x312c1008c309a13))))))) (q (q (q (q (q (q (w 0x2fe2688c93303ba 0xec09a4d15830e 0x181c31c85be9a2f 0x1704319851e8c73) (w 0x1adc4a086b5138e 0x346e02f81509a33 0x25da68ec21f04c1 0x13b428f497780ba)) (q (w 0x34861f088c49a3f 0x2b4a691c53317b5 0xfac62a4d258b12 0xd442ed85a298ab) (w 0x217408e8c8707d6 0x21ac43182210c36 0x33f443586191a12 0x6145fc485d90d6))) (q (q (w 0x76460a4cfd86de 0x33b62d68cec982b 0x111a693c27b173d 0x96a694c5e30e72) (w 0x109468f425b8392 0x34ae0e489209a3f 0x1ada696c0bb0c99 0x23c2641c3851906)) (q (w 0x41c3264d2f883a 0x34b605a8d2c820f 0x1eca2a0c7270a81 0x245412647278ee6) (w 0x34ce10a859e9a63 0x34d6119823d0b3d 0x30c2214c4290859 0xb3c177442d83ba)))) (q (q (q (w 0xc469a4d378592 0x186430d88749a73 0x34f65d088469a77 0xa9269fc61710f1) (w 0xdcc291472b8e56 0x9c45084d4186e2 0x23e647c85209423 0xdf2553c21b154d)) (q (w 0x350e1a58351046a 0x4226a2ca89116d 0x942339c6510ce6 0x1e8248ac147122a) (w 0x19d43704d478c2e 0x42604b843d0212 0x19d61cd839f08e9 0x724124826300b1))) (q (q (w 0x1caa124c2670092 0x2b02395c1b3012a 0xda2546c0bf151a 0x12c49a43698d02) (w 0x16c62d8859e8d03 0x22ba69fc61b1a7d 0x281a6a4c6190c2e 0x106c53c4d4b876a)) (q (w 0x16c21d9c3b3091a 0x9c434045b18432 0x147424787608d03 0x30f43824aa5954a) (w 0x30ec3824c3d8f46 0x2a9461e84fb117e 0x107c20e875c954b 0x21f431088bc987b))))) (q (q (q (q (w 0x18644414d3f9a7e 0x353e2bf85609a9b 0x35461a682411411 0x28626a9c4650bf5) (w 0x9826aac3010166 0x15c3d54d5784fe 0x27fc37f876a9ab3 0x27fc511876e8dff)) (q (w 0x1dcc059876693ff 0x2bc61b4a2388d6 0xa140eb82629ab7 0x357e15d872a9abb) (w 0x1d7a6b0c9c31131 0x13c4fd4d63809e 0xc0c3a54d6584e2 0x9cc5424d678ec2))) (q (q (w 0x35a61f5859e950b 0x2a226b5c41d1081 0x2a226b6ca850dee 0x35be20e87698ed2) (w 0x35c63b184ed0ea5 0x35ce3cf83671171 0x35d654489431225 0x1b1a574c6d915d1)) (q (w 0x248227cc4f909ea 0x147a468c25111a2 0x32e42a84ae995d2 0x74460d8b9c9973) (w 0x35de4cf8b609837 0x21f25dfcbbf041d 0xbdc1794d798c3a 0x93c1c481c91af7)))) (q (q (q (w 0x35fe0ed85e89afb 0x360631b862f12bd 0x2026c1c0430275 0x244c6b94d858032) (w 0x13ec3d04d87870a 0x362e16681c69b13 0x20a26c6c3530489 0x364645c8d8f8c3a)) (q (w 0x140c6c9c0a1026d 0x365e0fc82f29b2b 0x9426bcc6291af1 0xc7c5b348d391a6) (w 0xc541548c6896cf 0x366e04f80f69b33 0xb92515c9411455 0xec04149ed93da))) (q (q (w 0x32762998c9c9b3b 0x10c10c85af0489 0x368600c80f29b3f 0x368e0bb817f0e89) (w 0x24a4f3c9e71241 0x30b2049c99f0dc6 0x18644564c2d83a2 0x18944594da59172)) (q (w 0x34ee69d8da790fa 0x36a6181848f0c15 0x21da6d5c2ab0695 0x9da6d6c8b90c36) (w 0xc0c62f46878d0e 0x28407e4daf8a46 0x36ce1da88249b63 0x36d6193832d17a5)))))) (q (q (q (q (q (w 0x21d26dbc1f903c5 0x91243ac8b309da 0x365c07d44038806 0x36e60fc80fa9b2f) (w 0xb922c0c581075d 0x57c3c74dbb853e 0x36fe11981c69b7b 0x20b230fc61f1165)) (q (w 0x370641288290d56 0x41627789510209 0x370e41686271161 0x37163df86270f59) (w 0x371e0af81690e89 0x3726458862510f5 0x93c0a28c970f81 0x209a64bc6630cfe))) (q (q (w 0x18644174dcb8c3a 0x1f1a6e7c6271b9b 0x189c4064bab9756 0x18643e34dd18ff6) (w 0x2d046344dd38f7e 0x2ccc3a34b41818e 0x15c3d64b339b8e 0x375e31187c29bab)) (q (w 0x71a4a9cd7912a5 0x30a43d64dd98a8e 0x2f1430e89829853 0x188c30e88bc9bb7) (w 0x20bc30b882a9bbb 0x186c3a94ddf9bba 0x378e61d841f1bc3 0x21ca6f2c1690ead)))) (q (q (q (w 0x37843b14de78c36 0x8242d28a409bc3 0x37a60ad87949483 0x9d43a681030e89) (w 0x34407c4baf975e 0x1dfc0be88409bd7 0x1884314882a9bdb 0x5ac0b2876e9bdf)) (q (w 0x207431188789be3 0x5f43b34df39bde 0xa3c6584df582d6 0x37de0b481650e86) (w 0x37e60b2815f0ec9 0x37e43b381710f0d 0x37f644a81c69bf7 0x37fe6ad841d14f9))) (q (q (w 0x245c700c3b51149 0x20b2701c0571bfe 0x12843a14e058942 0x147428f841f0ec2) (w 0x1d5e3ab81c69c0f 0x32f43b2817b0e89 0x24f411c8b18997b 0x1e1425088be9c13)) (q (w 0x3816702876c9c17 0x38363c28d5b0f8d 0x18743d68d5b0ed9 0x383637d867f1c1a) (w 0x148428e84ed1875 0x381c2768e0a9c1f 0x1e14248886a9c23 0x383e7088e0e9c27))))) (q (q (q (q (w 0x147428f841d11b1 0x5ec3b348d98a2a 0x5943a14e1182d2 0x1d4a708ce110e8e) (w 0x9d41274e15809e 0x385e43b87531c2a 0x2f0a70cc2e71895 0x119c0514e1b8c2e)) (q (w 0x363a051c1350276 0x363e290841d0c8e 0x363e6c780d31c19 0x66c706c28f0731) (w 0x387e1ba8bc29c3b 0x30926e5cdcf1b95 0x22e2612cd8f02ca 0x5946ff8d8f8c8e))) (q (q (w 0x309661287c71c43 0x388e5cd8c3d11f1 0x12440b28dff1169 0x30962488c249c4b) (w 0x389e45686271051 0x380a714c3b5122d 0x344a701c49102ca 0xdb46714d138a66)) (q (w 0x191c6898e029c57 0x380c6ff8da49c07 0x190c323849102ca 0x185c7124c25984a) (w 0x380e02b8e289bff 0x124471086471bfd 0x352430f88bc9bff 0x30966128dfe8c3f)))) (q (q (q (w 0x138427285db0df9 0x373c6e588b29a93 0x248c1768b729bff 0x270c2998c4b162e) (w 0x23dc46c4923888a 0x137407f84e70286 0x29c1f58d4911ef 0x38864918abd16e2)) (q (w 0x236247bc8f709c9 0x111453484e7185e 0x156c3008ade91b3 0x29c1798a53090a) (w 0x1806321844511b2 0x236616983a915f9 0x23642f082e916e1 0x119453448d9888a))) (q (q (w 0x111471042d385a6 0x295c01a88f695fb 0x14d45b88adf014e 0x111457e86018c02) (w 0x91c323885d0c86 0x2bf6612816501a6 0x236618e892311b1 0xee401a8aef098d)) (q (w 0xba466484850902 0xb4c2ee85e10a6a 0x342422289c311b2 0x145457e831d0c8e) (w 0x2172169cc2501a6 0x32b462d44c7984a 0x23da46cc1bb0a66 0x2dc405388f787d6)))))))) (q (q (q (q (q (q (q (w 0x2366222864311b2 0x111446c86430c01 0xb4c18c8647098e 0x2e22169c16501a6) (w 0x381c7078d7117e6 0x2e6c61e8410898f 0xb4e16989528c03 0x121246cc3771c39)) (q (w 0x3642491c2f30ab6 0x27444964aef883a 0x24b601d808b0102 0x27460de8c6d1599) (w 0x30f2566c313196d 0xb42788b4f0102 0xdbc07f811d004e 0x262c54a81f90722))) (q (q (w 0x190c6898abd18ea 0x2b342f482f1014e 0xab428a86471c56 0x2ed467b8c7695fb) (w 0xab463386431713 0xc643218c6e985f 0xab457e8c67185e 0xb4e0b2824705a6)) (q (w 0x2cb2617ce1b1305 0x107445a4b2d86ee 0x32de20f875e98db 0x20b4684c61d117d) (w 0x22e430b88b49c0f 0x2e9602b8ba49c1f 0x260a70dc2d31bbd 0x107447c4e1d8c2e)))) (q (q (q (w 0xa9c63348f980ae 0x389610b834c9c43 0x4740a184f114c1 0x31dc46c8b5d01fe) (w 0x323a530c0a70a2a 0x312c176898b0442 0x262a530ce2114c2 0x312c1768c2f06da)) (q (w 0x388c53085391c42 0xba44c54a61814e 0x2e42530ca61071a 0x248a647cb5d18ee) (w 0xd42d18a670e5e 0xa9c1108c8f023a 0x1572397c2f105e6 0xec464d89238a8a))) (q (q (w 0x3fc30082091492 0x198c64b899f04a2 0x30f429086fb0dde 0x180617981c91736) (w 0x91408e8b950b65 0xa3c10b803d1492 0x14e43008c2f06da 0x145417882a70e5e)) (q (w 0x51407f8e248c03 0x107429086fb0cfe 0xe3461780571c1e 0x217453086010626) (w 0xb4c70d86470c86 0x18060698165184a 0x1cbe5ae82191415 0x3fc548841d1b49))))) (q (q (q (q (w 0x30bc1b6872f1c4a 0x262a397c0a7054e 0x5943978abd071a 0x180416985371c36) (w 0x2952397c2470c8e 0xbca26dcb5d09b6 0x282e12381e383c6 0xf8430f85b114a9)) (q (w 0xc4c6178e0f174a 0x386c0b2872f1416 0x191c30082d30a6e 0xdbc0cd83988b63) (w 0x180647c8e0e8337 0x6fc0dd8c9b014e 0x315430f472f8632 0x191c3978d3f1417))) (q (q (w 0xb4c0b28e1b0b62 0x1cbe30b88ba8b63 0xb4c06986431c16 0x2f5a169c5b10942) (w 0xb4c61045b19c32 0x298620e87c094ab 0x2e561568ca31315 0x1f1c28a8a55194e)) (q (w 0x185c3e342d385a6 0x2e54612c7c314ab 0x325e65287c6972b 0x3296671853518d5) (w 0x1e1223dc47b149d 0xb4c653c76d0c3a 0x65c59683989c33 0xe9c6cc8d249c37)))) (q (q (q (w 0x151c29985b9038e 0x38241f589529a4b 0x191c2998af71a4a 0x34963218e191bfe) (w 0x37fa712c37b0731 0x76c17980c7193a 0x2bda64ece191a4a 0xddc692cc771bb2)) (q (w 0x32746ef4dd986ea 0x7245d78cea993b 0x198c33f82f3028a 0x148471186fb014e) (w 0x33ae0638b70975f 0x1b8c512847110b9 0xbc428e80a70dde 0x13946a484e70872))) (q (q (w 0x254c1f5811309c2 0xe6469a81c69c47 0x38a655e8dd90552 0x38ae3b1861d0e99) (w 0x388e3238e2302d2 0x38b642e848f1c0d 0x8cc67785db19d6 0x2af46ec83990536)) (q (w 0x38b2717c197048e 0x121c7178d97018e 0x191c70c81971c46 0x2eba6cbc643193a) (w 0x191c5998b9b187a 0x31c0f14baf9b2e 0x78e703848f10ba 0xbcc22081f91681)))))) (q (q (q (q (q (w 0x78c71680c70902 0x91c6cb8baf090e 0x78e64e86431c32 0xe6414d823319dd) (w 0x78c6ef4b419bb2 0x2ebe5cd824c83c7 0x349655e82a91a49 0x6414989db1259)) (q (w 0x191c46c81a11a4a 0xa4c712492d848e 0x273a6cbc1bd0376 0xa3c1cc895307d6) (w 0x91c4968d971a4a 0x78c70c81a1193a 0x78e6108dff1bbe 0xb4c0f1831b194d))) (q (q (w 0x24b613a878883c7 0x327616986430f05 0x22747108cf7038d 0x34962f481db0c86) (w 0x190c6cbc72f117d 0x327418d81e31a4a 0x47430d887a9a4b 0xab40d189d1152a)) (q (w 0x1cbc32188bf0636 0x32746928643117e 0x262a397c1e3048e 0x185c3c04c9d855a) (w 0x78c1b78c9d1a4b 0x18643be4dd985a6 0x1cbc2ff81e31a26 0x1e1469282d30f0a)))) (q (q (q (w 0x2bf44e84e1985a6 0x386469282ad0346 0x1cbc2ff81e3048e 0x349257ec2d30f0a) (w 0x32c41b68e19194a 0x78c57e83130632 0xb4c3c2872f0bfe 0x2bf46ec8df895fb)) (q (w 0x2e22169c2d30f0a 0xab468989d118ce 0x85c0888a4895fb 0x76c100855e9713) (w 0xdbc5a4861e98cf 0x376608e8d3e9963 0x2bf47108221191e 0x78c39786470bfe))) (q (q (w 0x1cbc2ff8afd0c3e 0x11246434c8f83c6 0x37e669f861f167e 0x31c42e848f0c01) (w 0x6ec0df8c9b014e 0x78c3238afd191e 0xb4c18d872f0bfe 0x24c6498824c8c03)) (q (w 0x1bba647c799038d 0x13ec28e8c9b9aee 0x185c3d088a70ebe 0x1d8c64d8aa4914f) (w 0x17fc24788a71156 0x326e30b886a914f 0xe4454880811bc5 0x3fc013802d023a))))) (q (q (q (q (w 0x217454a898b091e 0x31a44e881f9014e 0x68c2f48c75121a 0x35de18d85ff055a) (w 0xa6e67782190535 0x378e1b781970731 0x136c4538ceb10b9 0x378c617821907fe)) (q (w 0xc6c55e829b054e 0x187c69f85370c8e 0x1cbc16986011aee 0x383214dc24703c6) (w 0xa9c0d08c2f06da 0x187c1838abd0536 0x18043238d770a6e 0xc6c39781e3048e))) (q (q (w 0xb4040429b85a6 0x2a546e38027060f 0x31d429a81f91bc6 0x388457e8bb50346) (w 0x55c18d82ad0bd2 0x32c46a38baa89b7 0x17fc26d815f0a2a 0xb4c14d82470e5e)) (q (w 0x23c339429b83c6 0x14545ca81e285a7 0x124440d41e38536 0x18a45f9429b8eda) (w 0x1d8c49688b889b7 0x6ec50a8c5a8c03 0x1cbe0c286471682 0x16e41d6840514e5)))) (q (q (q (w 0x14cc714859f0376 0x94323872f0a86 0x42c0a8802f0062 0x78c1238dff030a) (w 0x71c01a8e088e5f 0x2bdc5078547123e 0xbc417982a903b6 0x6da453c5330192)) (q (w 0x1d344148275009e 0x2d64208492d8c3a 0x1d8c3008565009e 0x2a94377899f125a) (w 0x217c299858b187a 0x191c28a88a710ba 0x1cbc65e864303c6 0x109427d8ab8914f))) (q (q (w 0x1e34414882d104a 0x1802496c61d0e9a 0x180649688b918a2 0x229c3978cbd0c86) (w 0x294c26d472f8c8e 0x121c702885f0192 0x190c0f185150e5e 0x54226dcddf1bfe)) (q (w 0x229e02d872f8232 0x136c50ac18f12a6 0x3240a944db83c6 0xb40a94a7380b6) (w 0x62c0618af7829e 0x2b3226dc1e309b6 0xba401280a306ee 0xc4c085814f02a2))))))) (q (q (q (q (q (q (w 0x16c25a0c1850636 0x43c4a945b18a66 0x136c5a081e296b3 0x4644e18cc89683) (w 0x217c30049c3888a 0x136a300ccbd0a2a 0x16c46ff4b95872a 0x191c26d8319063a)) (q (w 0x2bde0648af68b63 0x2e542d886470c02 0xc7418d81e31682 0x377c0f18a1509b6) (w 0x136e0278760863b 0x230a121c2430811 0x15142aa4409848e 0x16c613f89768aab))) (q (q (w 0x2aba300c2db1445 0xa9c56a48c38306 0x28561488d9e92ef 0x15da511cdf71be1) (w 0x59c34045778a7a 0x2abe0de8c6e8d03 0x24e256ac5330bb9 0x6145434b418316)) (q (w 0x28561b98a14830b 0x1c5a5cacdf91bbd 0x57c082471782ee 0x30be0188b96820b) (w 0xd2a637c117029d 0xab4178814b0722 0x88430f414b872a 0x52c1c8834d18eb)))) (q (q (q (w 0x34fa658c1e3063a 0xc740a58cb10236 0x30bc0a8414b83c6 0xc740a58d3f0236) (w 0x2a544e84c2f83c6 0xab457e81a3022e 0x78c1238c2f0c86 0x33dc56649d1863a)) (q (w 0xc744e88c2f055a 0xc740a58c6e93a3 0x52e0f189d10192 0x71a0f1c3c910ed) (w 0x159c3c442398472 0x1d340bd876c863b 0x27461d883de8793 0x52c4458617110d))) (q (q (w 0x30be30e881e95fb 0x1b5a57ec64915f9 0x33644404c6f822a 0x220c40f8d131963) (w 0x2bf444586190c3a 0x18643ad414b8296 0x19240a54afd8ec6 0x1d3431487528297)) (q (w 0x52e321814a99d7 0x222a67bc9471739 0xdac5e14d478c2e 0xdbc2b84d7786da) (w 0x367e1ba83988ae3 0x136c6e3c4211739 0x37de210820c89b7 0x316a33ac6751091))))) (q (q (q (q (w 0x136c3b04df98482 0x38260eb899489b7 0x207a706c1dd1895 0x316a40dc81b091e) (w 0x245a62dc36d043a 0x1d8c3c28c45009a 0x2bea70cc86b0f8e 0x37a43db4afb891e)) (q (w 0x21aa599cb330eaa 0x22e26f4c88b091e 0x185c45f4e218c2e 0x38960ac87949c47) (w 0x2bd2714c61b10d9 0x187434d4e2d8762 0x1343b1469b978a 0x28d45544e2f8f8e))) (q (q (w 0x37da718c44515ae 0x111426e4df784ea 0x30be617888a9c67 0x21ca0f1c1e310f5) (w 0x209271ac8250c52 0xc764168829063a 0x218462f848f1985 0x38e66ae8bc49c6f)) (q (w 0x22126ebcdd70f59 0x38ee45b8865091e 0x20b2627cc4f103d 0x189c4414e3d9036) (w 0x52c02c4e3f903e 0x390614983988297 0xe5c721cc7d0c3d 0x32541cc4e458722)))) (q (q (q (w 0x391430f8c5b043a 0x316e323814b0a6e 0x390a64ac211038d 0x52c62d8393071a) (w 0xdac1b68cb498b7 0xab42f481d71316 0xe346528acc996b 0x52c62d82ad196a)) (q (w 0x10b4153897e98b7 0x33d2652c1dd05de 0xe4c1c68c3f0422 0x316c6888543194a) (w 0x377c61fc14b0c8e 0x329661f8dfe98b7 0x1d3470283c90639 0x91c154869a863b))) (q (q (w 0x2a921e4c28304fa 0x10e4599847112fa 0x16e401c8b6b0226 0x1cbc1f5859f0486) (w 0xa241cb864912a6 0x94c12b82f1014e 0x30fc62d83c905de 0x52c13e8647194a)) (q (w 0x30fc703885d091e 0x382c628878884a7 0xc7430e88b90ec6 0xc7622288f684af) (w 0xf246348e1104ad 0xa2462d825315ee 0x52c3238267072e 0x2f246a44253987e)))))) (q (q (q (q (q (w 0x37fc4a9821f07d6 0x94c0a58c3f0c8e 0x313c412425798b6 0x29e21cbc85d014e) (w 0x18743b18425188a 0x21740ab848f072e 0xe6412b82f1014e 0x364461f864904a6)) (q (w 0x30fc7038c3f0c8e 0x187418e87c6872f 0x1eb21e4cdff12a6 0x37fc4a983c9063a) (w 0x29c1cb8c690192 0x30fc323825705e2 0x316c129839902ae 0x98410f8dfe84af))) (q (q (w 0x94c12b831d80ba 0x1d22129cc3f0296 0x159c2128ab90c5e 0x95e41788250e9a) (w 0x271c2de85a5125d 0x3144212850f0dea 0x37fc12b861d0ec6 0x52c323848f1b22)) (q (w 0x2174129838f187e 0xe5e0eb8c3084af 0x95e61f82571c0d 0x75c6198de5038d) (w 0x2ccc1bb83751862 0xe443248a2d04ae 0x95e0a58253071e 0x32b41308bc917fd)))) (q (q (q (w 0x1dd430d87848793 0xf2461f89528a1f 0x94c1c7825718b6 0x17468e42578296) (w 0xe3c61f831c8b7b 0x30bc12b814b04a6 0x377a129cc3f0c92 0x10b42a1897f0552)) (q (w 0x94c0ee82ef1a22 0x94e61f814b0c8e 0x90c051892d1c31 0x84c4978e111792) (w 0x2f5c56685350b62 0x191c6188a2d05ce 0xe341ca83930626 0x316c18d864910be))) (q (q (w 0x28e1298c3f0296 0x30fc0a583c912a5 0x316c05182530726 0x95e20e8b9c8147) (w 0x52c05183930859 0x192461f8c2f04a6 0x37c46fa87ae8147 0x94e0bd874e8297)) (q (w 0xb9e40b817d0ed9 0x2a5429a89771769 0x187440e438d855a 0x322c35b43938c36) (w 0xe34088878e872b 0xe322d8c7af02be 0x5ac3c3869b8222 0x2a0a2d8c5b102ee))))) (q (q (q (q (w 0x28c325472f80be 0x188441a47898a2a 0x24b602d815491ef 0x210a516c1951a2d) (w 0xd4c4fd48f791ee 0xd441a58aa58412 0x2bde59e859e959b 0x2b2a46bc8d7070d)) (q (w 0x1394270843909ce 0x205c31488349597 0x2dae3118842967b 0x290c129c2530edd) (w 0x20fa619c15718b2 0x120442e4c3f8c4e 0x1dba627c487091e 0x54c3c780c302e2))) (q (q (w 0x316e01681570216 0x1d92634cdbd0f5d 0x2a22645c10b0186 0x87c6804ca589de) (w 0x33d60ca8134996b 0x31a40bb816b0f0d 0x20f40b587bc98d3 0x3dc4fb80f29a03)) (q (w 0x345e0b58b3c93ef 0x3476414862910ed 0x22fa6dec061123d 0x22fa6f2c87b0c36) (w 0x3162702c8b10c32 0x1743584e198302 0x283c67782608d63 0xe5e14383969c87)))) (q (q (q (w 0x972721c21f1c85 0x254a722c28703ae 0x2e5a723cd3f071a 0xfac5cb4e49806e) (w 0x3926724834c9c97 0x1392726c3d30779 0x2cfc6ef4e4f87d6 0x321c30f4e518c3e)) (q (w 0x2d1a729ce471bbe 0x377c7288e5309ae 0x394629b8e470c3e 0x394e728838d1bfd) (w 0x36ca727ce471c9e 0x11bc6d9cc450c3a 0x139c28e86ef0dc6 0x21741f5848f09c2))) (q (q (w 0xe347278439088a 0xe367298e511c8e 0x391e42384fb0f1d 0x187c29b8a0d0719) (w 0xcc53d8bb49c9f 0x393c1c682ad14a2 0x139c26e4a7b8a6a 0x1bbc237851d0872)) (q (w 0x51433c86770dca 0x29ee53d8dfe9ca3 0xdf40de8be30345 0xcc088898b139e) (w 0x254c5f1c2ad006a 0x393c53d838d0146 0xb40198a9a9ca7 0xe347298a9b806a)))))))))) (q (q (q (q (q (w 0x3082729ca7b0f12 0x30847288e5580ae 0x394642e848f1b66 0xea422fc45f1551) (w 0x394422284dd0a26 0x464089859f0b5a 0x2f8c02c80350066 0xe3407f85150146)) (q (w 0x394c7278a7b0f12 0x1e241c68a7b1536 0x5fc0be8742871b 0x30cc0618a4314f7) (w 0x5ac47b4be382ae 0x2f8c0a748f792ea 0xe3447b897582ae 0x186c4234be38146))) (q (q (w 0x5dc0be8c8a9867 0x55c0168c5b02a6 0x2f8c08b8df298b7 0x322e0888c6897c7) (w 0xe340518be311ed 0x2f8e68b8c2891ef 0xe3405189750b62 0x28c62d48f791ee)) (q (w 0xe346458be29853 0xe3447b8c290146 0x25d662d897491ef 0xccc7248617126d) (w 0x23ac1f483809853 0x85c6444c5b8962 0xa9c62d8b67038e 0x210c61480c712e2)))) (q (q (q (w 0x5ac61249719076 0x52c28a85a912e2 0x25c64ba8c6902ae 0x25c45b3cb6b102d) (w 0x2dae051838d11ee 0x25c45b5816b1bad 0x28c1c688f712ea 0x2dae30e884692e3)) (q (w 0x5ac6104c25902e 0x25d44b885b1184a 0x31a408980a3071a 0xe3405188f712ea) (w 0x25c639b850a8b63 0x368c3c781750e9d 0x1eec0b5883a9853 0x21c00d8cba98b7))) (q (q (w 0xec02e89db1b2a 0x1e2465dc28d0d62 0x16a40a585b102ae 0x25d462d8c690a2a) (w 0x44c051838d11ee 0xe3447b897518d2 0x16c66f2838d8146 0xd423c4c5671a4d)) (q (w 0x18e41c148f78436 0x232c35c87190e5a 0x4745cb49758e1a 0xfa408e84e0972f) (w 0x244c139895a87d3 0x1cf6491873c98b7 0x16fa491cab709c1 0x18043934ab784e6))))) (q (q (q (q (w 0x2b7c37886fc8c03 0x13c6fb46f18e6e 0x345e0b987428e4f 0x36560b781790e89) (w 0x1dfa68bcd170ec9 0x2c8a6d1c75d02f2 0x9ec5554b238232 0x2e1e5c388c09557)) (q (w 0x1d326fbc3cd08fd 0x283c0a84e4984f6 0x3946121859e9c9f 0x3d407d82d10149) (w 0x345e6ca8d169ca7 0x36563b6816f0f19 0x1ff24ffc9ff0ff9 0x1ebc5de883d198a))) (q (q (w 0x59c0ae8744998b 0x2b41808b649caf 0x205c3b6874d04f6 0x55c0cf8199033a) (w 0x1ddc66087b6833b 0x5ac41f419f9c22 0x5ac41a4b659106 0x38460bf875a9983)) (q (w 0x1efa660ccc10f69 0x5bc3c94e5996ca 0x5743c94e5b8eea 0x5643d74e5d8f6a) (w 0x1d920acc78f0ede 0x60c7244e5f82c6 0x2d161848b449c93 0x14cc20287370a21)))) (q (q (q (w 0x150c6204e618e82 0xe9c1d4850a9883 0x384670888829cc7 0x29ec3bb81790ea9) (w 0x3996660886c94f7 0x1d04299840512e1 0x5940568cce8e83 0x397e0ae8e5e92e3)) (q (w 0x150c0df85451539 0x1e540ae87b69ccf 0xe0a634cc69106e 0x94c41b4e6984e6) (w 0xee45bf425394f6 0x23845704e6b8a66 0x1bfc1c44ae1855e 0x146c20e8dec9cdb))) (q (w 0x5bc3c34ded8a3a 0x5660ac8e5f0ece 0x167a575c45915d5 0x8244984e5f8442) (w 0xff472f89529cdf 0x39845758511080a 0x1446602850d1a76 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(3,1188999232510689289),(9,12215115830),(10,4464548965583463874585),(11,131956429430928),(17,515043509127709532471063355532),(44,1425454),(73,68623707732133950399835851584589807650),(76,136355885326525),(81,16644579511),(107,11806479223652350337056),(114,977368540649824398),(130,3579078221848289452046),(131,117570471193471488694116358),(132,34457706651298201522634779),(165,864778000075071521),(172,864778000343957537),(194,986394431937814670),(205,7121285486749087408273),(206,557129238669591922963502260255),(207,1008893188151312417),(209,73450729886136926427529384),(210,1121530463204868153),(211,120960977158219),(219,2535581006945450583438105581576206),(220,14905419600110310195234),(230,255045873673483133110347685906),(231,13208413748962376736809),(233,11031603344631304355874),(241,911198831170274988814479605808),(245,133056746512539),(259,70124486732194071539032209),(262,309519165923712734181814820878),(263,1342130966965354539),(284,1067478468093370536),(289,16108069005),(292,3288653839),(297,1008911879848984609),(299,12322934004627232448526),(301,792729753094307879),(311,13577348635934796931113),(315,117269494144196338226946082),(332,8855301948225745174700),(333,7896044216647773003834),(337,1026944424931295389),(338,11289920815357093109778),(351,931043344219167655751412547668),(354,122105197422654854925770786),(361,222849156487367541195838513158),(362,544757696257672149703024877708),(371,7084387477404552478753),(382,123617129618052973334986786),(387,6493974575108024533128),(398,102266393976977),(428,29319845686888028321480733),(430,7084252354570109820987),(436,2515266397298923014271456770277404),(448,8412701696994047139994),(453,986403780672577695),(454,1117019163706990689),(457,14631256189),(458,1445717609303179296),(459,132503433502889),(466,14794739153262386675778),(473,436896997509955606),(475,100957333674372041076719688),(484,1094495120404119727),(487,8412710711340798935190),(498,1486246157188956235),(500,120960977576123),(505,1616854395612930118),(511,129207784546474),(513,63173938086708093874684044),(516,1080969473349263407),(529,36573843403009611417452576),(532,1085492868750647441),(534,127005875372207),(537,131955691233424),(538,111225640025577860217970735),(539,3247018815225808371782),(542,12470512453668838203410),(548,133055739773139),(555,119861331804371),(557,134706416476340),(559,8486497687635838517448),(561,119309092487317),(564,73752592536779443454320793),(571,93696068076206599713513494),(573,14564253847),(589,851283146058317978),(590,1585333595798052896),(593,102816485294234),(597,8412728729038447386839),(602,1026944424662892697),(609,1117015867454570648),(610,62871485144761566481203340),(611,106394622693016218626695200),(613,1058448728716075162),(621,827018904956652917954401984559),(632,123159933321309),(636,123314123386407213708361757),(646,123160135155868),(647,14630977560),(648,1094496220117393564),(651,10551929453568162258958),(652,1026942225639629000),(657,819754099772031030),(664,194621209395299),(666,15705358563),(667,16242229475),(668,16242262243),(669,67707852753721205614714937),(672,14757953769650516557876),(682,1094502817254269082),(693,1094503916765667511),(695,1121529913046376658),(696,986394433816969373),(697,7896026206101379940494),(698,13282160193960348811304),(699,297137347494716228791800496162),(704,9187528012779088347305),(705,1117024664621465768),(706,1080992019110232232),(707,9150634525731381903510),(708,1117024664621220008),(724,1008911880251637793),(728,1117019166056308833),(729,131957302051020),(730,131957302050988),(731,130307833176236),(732,131957301805228),(734,129204428857489),(744,1121529913046393045),(756,1094477526137757862),(759,1823994135250616326),(761,1121529913046130869),(763,136355885498580),(764,136355885498548),(765,1103498469489172659),(766,136355885252788),(768,7896026205551489114135),(769,1020099166546597742856454406176),(775,1094498966815842487),(783,1982698),(789,14352125398379102158906),(796,7627097172625338603273428251639856),(798,29319698112935438443741216),(806,1751936541212688390),(807,4464580488031405129753),(808,1787965338231652358),(809,14315123789751604543522),(810,2312442300355490579888528234397714),(811,1842008533760098310),(812,14499591230488700059682),(813,15089887040847405711394),(814,1508763056686546982),(815,3023169),(816,3514655),(817,3547439),(818,750248187656341085507639566350),(819,3350793),(820,1117015867454570701),(821,3481873),(822,1967611635298214628990811881299983),(823,3514649),(824,3547417),(825,222849156487367541195838472198),(826,188030850195478),(827,3383583),(830,9150593972441799458873),(831,3547423),(832,2398346971400487747601),(833,14499591248083033849922),(834,15053101673180065120314),(835,107295856132375647535620130),(836,96218006151322),(837,3186987),(839,3350827),(840,10551974489564368805902),(842,3481903),(844,34155991687194967395319822),(845,9150679561725776683165),(847,3252579),(848,2892087),(849,1400655222267117600),(852,3547447),(853,13872496542763753201720),(854,1544791853705740358),(856,132502896590993),(860,3547457),(861,1080963972637270070),(862,8670879544584166523034),(863,2908499),(864,14942313105852063088706),(865,1026942225773822109),(866,122408203798455938494070850),(867,15052993570294320398402),(869,103916332564659),(872,2941263),(874,2941281),(875,869297544366366874),(877,3187027),(879,222109000089699),(881,3383639),(882,3449175),(884,3514711),(886,102266997989527),(888,614091710584585831724839837896),(891,3023201),(892,11806208973589243494429),(894,1080993118353596618),(895,1116992773347090489),(896,4169450606599229603872),(898,12987052816778589241376),(899,12322934004627232448586),(900,1400676665629884454),(906,1013406134097330321),(907,4612122915974116999197),(910,34155991619645371098333201),(911,34156139261156903793066016),(912,1288055334031802390),(915,4612194984013112664081),(917,34456821090472030252523526),(919,788217356233130129),(920,55497419007053436558229601451265015874),(922,118211594469399),(923,133605831188693),(924,133605831123122),(925,2951812335760220307470),(926,9150666051479267909830),(927,2730433392477196206094),(928,8966176092743901356250),(932,36574286156395326617550880),(939,810742502202146832),(948,34155991763780352531103776),(953,963870386016215063),(964,13577348635934461534225),(980,58337349238422802915295372),(996,16926990841650492131713038),(1007,824246703410585742),(1010,614091710584585833374241325254),(1012,9150688574425945243852),(1013,262473513614047507931055063074),(1014,53199119357155448965939336),(1015,87971601817742),(1016,119859251167286),(1017,1058449279075868826),(1019,1094503917571219669),(1024,69518842685763405895426071),(1037,8265105217604838694970),(1070,1753174),(1071,1117015867252736089),(1072,963869287847886934),(1082,1053962166686457949),(1095,1035926881885814886),(1107,120407261962385),(1120,1094495120471548102),(1121,10671595665),(1122,1504264404458881094),(1123,125359158403281),(1124,11142049619144025038865),(1125,3383655),(1126,2629919),(1127,1445673074652561430),(1128,299601136580997818180438376462),(1129,1616818107568144398),(1130,9150621011627119288416),(1131,19647258394225192691089440),(1132,869295894763380881),(1133,1080992019110232231),(1134,2941215),(1135,1292568830941724704),(1136,102266998014131),(1137,3449209),(1138,36573843362462369485094944),(1139,36574286196933771651383344),(1140,1094503917638443206),(1141,1026940026482163865),(1142,3383599),(1143,3088671),(1144,299615645461932312132019552281),(1145,12986944725439260139551),(1146,13872496542763753201752),(1147,102816284008602),(1148,34155733468806181718056982),(1149,1288047087694594065),(1150,183631797157902),(1151,11437445227251558137903),(1152,3481959),(1153,1008927826727501980),(1154,12214689846),(1155,3023183),(1156,1058448728514674830),(1157,11142297321521979711530),(1158,1094477526137757846),(1159,3023151),(1160,1094478076094898346),(1161,11806425149669892284448),(1162,14206428078128464511811598),(1163,26599578080260235488075790),(1164,15705260218),(1165,7121262966551994310710),(1166,1013397337400287374),(1167,968374535870169230),(1168,11437526296992653131814),(1169,990912325283471514),(1170,12214755382),(1171,118211527385238),(1172,1044962122311000233),(1173,36574175493949131160223792),(1174,87421510402193),(1175,129758144102575),(1176,14508844018487257410519054),(1177,1044962122311065775),(1178,19647258394216945615552526),(1179,851266649557827642),(1180,968361891486441614),(1181,968361891486449817),(1182,1094503917571096746),(1183,136901411995702),(1184,3514721),(1185,2892097),(1186,1445708812874547232),(1187,3481935),(1188,75263048690878600000471176),(1189,3514703),(1190,2951812344557387202574),(1191,3449143),(1192,1292586425543950368),(1193,1786042),(1194,86322065391674),(1195,869296444452053046),(1196,12214255646),(1197,1445681871819423758),(1198,3383607),(1199,36574286084320138514333728),(1200,2629943),(1201,19647073926779507122053142),(1202,2810167),(1203,1292563883072208918),(1204,2810143),(1205,26599578080272879938953242),(1206,3088727),(1207,2547999),(1208,34155733486824979280683033),(1209,1292563332980850710),(1210,888878731603387024313852297264),(1211,8966135536155247419546),(1212,1040432131183337622),(1213,9150593984536427307062),(1214,2892119),(1215,1026926829993599151),(1216,14315123807345938333762),(1217,98967590600828),(1218,133606032556210),(1219,16309330098),(1220,103366643826843),(1221,12617998514),(1222,102816283885727),(1223,1589797059895279630),(1224,1589806406616612896),(1225,986391133402873998),(1226,1058448728581857446),(1227,102816082550934),(1228,1062978718233223343),(1229,1094504467595583658),(1230,19647258394225192422604814),(1231,3383631),(1232,3579064711052293046286),(1233,3579064711052024610830),(1234,1012721393541574235948188950542),(1235,2744607),(1236,2951794321361710825489),(1237,14832607381),(1238,102266796220470),(1239,1013412731167154318),(1240,96718234826095207838384153),(1241,1040432130981970062),(1242,85766269542459),(1243,12214558774),(1244,1053928081825734717),(1245,13208413754460270542886),(1246,19647110820264355939139598),(1247,116560246309013),(1248,66196252509633430609363084),(1249,1094495120403980438),(1250,14508844000472858901004302),(1251,3481969),(1252,1914091971019407408),(1253,123617277192009961460531234),(1254,118211593429015),(1255,129206173802669),(1256,8560262142083443261511),(1257,1116994424628682904),(1258,11806208971939372072977),(1259,120410080493651),(1260,120406858686539),(1261,792727553399988360),(1262,716158662750707862),(1263,968361341596418201),(1264,1116998273120780461),(1265,8486484158686758821927),(1266,103366643761203),(1267,767579650770084912868771586086),(1268,1544801199621603384),(1269,102816753819802),(1270,16624574905800796888285198),(1271,7121222423158889595028),(1272,247607957051759260403119570950),(1273,13872496542762679066649),(1274,1612380482732572742),(1275,55616786528941771532173456),(1276,9150639008432972570679),(1277,19647258394225192691040270),(1278,96720965453179301778620448),(1279,9150449851754151936057),(1280,87971601793039),(1281,990912328639144095),(1282,13872496542762075086873),(1283,13208332681418425950255),(1284,864795044317855900),(1285,133056343793851),(1286,15772434587),(1287,15772434575),(1288,96718529974000387191210001),(1289,7084261359569871495198),(1290,8892389092256384262289),(1291,1445686270402904086),(1292,19647258430258388293386262),(1293,103915594293390),(1294,96218677321870),(1295,8264825944947636494359),(1296,8486213926217247629345),(1297,54408192786748712834834463),(1298,1094495120404332698),(1299,13577366650333239574576),(1300,3449191),(1301,1932165742687092768),(1302,6936682921528952782993),(1303,1026942225639637192),(1304,118211594494102),(1305,120410617782426),(1306,1026944424662982860),(1307,14631223350),(1308,1026944424931451080),(1309,1013431422864801934),(1310,31435871654542306642878486),(1311,1693488158186733624),(1312,71635164107590728847581198),(1313,87971601793169),(1314,8539496118570289373311757392994342),(1315,1094477526070542490),(1316,869297544030929050),(1317,123705729695889),(1318,1103487474507022492),(1319,14564376775),(1320,1099011914909311159),(1321,1094495120471548054),(1322,10604142622),(1323,1094498968963555482),(1324,1013430326775750810),(1325,12986944727638752886809),(1326,1400655221998616608),(1327,19647110851799450076315670),(1328,1080950778497736734),(1329,10551929440923711389721),(1330,1094498968359362743),(1331,133056142303399),(1332,14765744338),(1333,16926990841650492131688462),(1334,11806479192865420607517),(1335,986391685037965471),(1336,1094478076094881962),(1337,968374535937319057),(1338,7121294492848293650486),(1339,1544788004408262688),(1340,29319698144468883111936022),(1341,1008889889078911009),(1342,1292586425275514912),(1343,29319698112917294823981070),(1344,1013413832088191132),(1345,716156463458951310),(1346,13577312604388260847663),(1347,986376289995956366),(1348,1585329197751697440),(1349,3579064711052293357600),(1350,26296202859679909463449626),(1351,26599578134303431016497166),(1352,29319698112917294823981078),(1353,1657386792527921249),(1354,1094503914618151066),(1355,122408351372412926619615298),(1356,136355885252797),(1357,132506923163803),(1358,8560329705972183711912),(1359,129204025581643),(1360,1089973926376063130),(1361,11437373169657520209951),(1362,57128054056024804384047118),(1363,103366643802269),(1364,1035946675981140168),(1365,1657386792527601681),(1366,103366643802266),(1367,74962366987671961165291689),(1368,100953275899622720009322576),(1369,129205167079578),(1370,87421510336545),(1371,13577312604388730609711),(1372,309521583996816496009782427728),(1373,819708462857895969),(1374,8486331036855090659496),(1375,74962440756647601322213550),(1376,10551929453568162258970),(1377,1121521666105204940),(1378,120960976576539),(1379,2515308503280075497729613917339700),(1380,13208413754460270772294),(1381,542278793642921171429886263318),(1382,463043377573595008880301309966),(1383,1121523315976626377),(1384,129207784669403),(1385,1044962122311319752),(1386,1099011915513651410),(1387,1058469622188753101),(1388,8892398125847945208020),(1389,29319845722928921377816598),(1390,1058466873409683661),(1391,1117026313418997970),(1392,534846318737317434148089176200),(1393,128108541165735),(1394,3579082725450802528270),(1395,29319845686892974311727121),(1396,130576975463107039395577870),(1398,1860048775021150278),(1399,131953878376529),(1400,120410617757883),(1401,8966198612941531087050),(1402,118761685827607),(1403,128457039213589584102948912),(1404,101167352135719),(1405,127243907148985244444270679),(1406,15704653840),(1407,1121521666105114777),(1408,1837526928123854923),(1409,2271889873848535090615370251567138),(1410,990912328102273183),(1411,87971601793047),(1412,120960976576587),(1413,34155991687204313848217632),(1414,123707273224246),(1415,931039717331005828323848421448),(1416,11806353092076122865689),(1417,8966203116541158547657),(1418,547234786332095281645961289864),(1419,74962366992199753001500882),(1420,1094504467595583690),(1421,972895730301067417),(1422,183624683593798),(1423,827043987806001474250431717394),(1424,846853145309220565352855535686),(1425,129207382007967),(1426,129207382007965),(1427,1040428282691272873),(1428,3579060207452397232153),(1429,1085496717980950733),(1430,1026926830597505181),(1431,100957481266341228285886534),(1432,554660008826812758685718421535),(1433,1008893188419747873),(1434,1013428126947156118),(1435,29319845722916825407619104),(1436,11806479192865622130720),(1437,1094495120404332701),(1438,119859653853248),(1439,129207382007995),(1440,968380033428299918),(1441,183632065593358),(1442,571996609764109550677863374870),(1443,129207784521915),(1444,129205234262173),(1445,864795044317896860),(1446,127008761258150),(1447,29319845686869884500394006),(1448,11437508310082001494038),(1449,8929282601297611768013),(1450,299615645461932312131952443417),(1451,120960977297562),(1452,102265252978843),(1453,6899906535768877908119),(1454,1058452027854921882),(1455,1657393389933232205),(1456,12322888965331752443921),(1457,8412701700842472407194),(1458,8634085138372831223839),(1459,133053793386560),(1460,75263602025646816876478609),(1461,12885426235),(1462,1094498968359354550),(1463,1094478076094898330),(1464,126458267320470),(1465,1094498968963571890),(1466,1094498968963571893),(1467,2028404386888390116774549011972102),(1468,8966135553749580988598),(1469,1089973926376104090),(1470,1040432681274695830),(1471,1040455772025569454),(1472,11806208973588706598929),(1473,8929093429220057890970),(1474,131957301944492),(1475,601708682971479263127449272524),(1476,106115422855325),(1477,1445686270402904102),(1478,1067464173972308110),(1479,8855495625552529277082),(1480,8855495625550381531290),(1481,1040450275608436886),(1482,1982678),(1483,1089991520709853371),(1484,8486511180284925698087),(1485,86871082655759),(1486,1504258906229702670),(1487,1657386792259026961),(1488,119859653353536),(1489,1008885488952279121),(1490,34155733468821026131673119),(1491,12617969311018801094687),(1492,62871706577752443885592712),(1493,1008893188419584033),(1494,1058469622188712090),(1495,11142545068429752524842),(1496,12987070831177165439005),(1497,1085496717980573866),(1498,1117026313418735794),(1499,26296202859679909463449614),(1500,1504264404458881038),(1501,34155991790804699544371238),(1502,864777994169081871),(1503,262463237744544754235691122694),(1504,8929021365024385925136),(1505,1089970077414260850),(1506,837768498281513018),(1507,986391134678106271),(1508,96768768688283),(1509,103366643761311),(1510,846779546095444138),(1511,465521978694990563564387024926),(1512,1035914781552861214),(1513,810742502202261534),(1514,864790096045736000),(1515,1117026313418776754),(1516,36574286124867380446691360),(1517,127008761364646),(1518,1094503917571063974),(1519,1035945574924869696),(1520,1094503917638443174),(1521,8043645209531005018145),(1522,101716571013289),(1523,121510666354899),(1524,842269349196808334),(1525,119857237205085),(1526,1008893738108059706),(1527,1585329197751664672),(1528,869296989174112314),(1529,9150566928848098377817),(1530,986391685037899935),(1531,71032804631087402815512730),(1532,103366643679391),(1533,31133418919791602235080726),(1534,1035927975692394550),(1535,1094495120403939471),(1536,7896026206651471315096),(1537,29319845718421472788291606),(1539,7969961829223346978968),(1540,102816149790865),(1541,1026944424327389329),(1542,2810159),(1543,990912328639144093),(1544,1094503917571219657),(1545,8523233530552564129959),(1546,1121523315976298665),(1547,14631026718),(1548,614090803558139179633424580776),(1549,31133049948863736691679246),(1550,1094503917570736158),(1551,9150679559526484951190),(1552,12483543070),(1553,6863017556719449718934),(1554,12886425664),(1555,120406858768467),(1556,864776900026572833),(1557,128651182694475),(1558,13208337187767973240879),(1559,15033909344),(1560,11812593830),(1561,12885647424),(1562,1058472916629209118),(1563,1288055334098952214),(1564,8966176093294126874824),(1565,79173159493713),(1566,131951059804241),(1567,128655745876027),(1568,1925349),(1569,3800425643785635627082),(1570,126452159406151),(1571,7084252339176946802713),(1572,11812593819),(1573,9150666051479267508390),(1574,1504313883556061198),(1575,945838393240854617),(1576,1117019159747502185),(1577,96218006151325),(1578,129208053096635),(1579,111612242813098),(1580,824246703410593945),(1581,34154552733070276633559054),(1582,9150639029324163661929),(1583,1116991675178483832),(1584,8634098664021563957402),(1585,31133418919791599013773329),(1586,1026926830597660840),(1587,1040455771018895529),(1588,1008911880251736097),(1589,9150679559526753444023),(1590,1090003058870198353),(1591,986394433817034909),(1592,8412728729038313152669),(1593,13577366650333239312401),(1594,16241877163),(1595,124806650757288),(1596,8412557571359201657000),(1597,1089950282312196177),(1598,1058449279075877039),(1599,1099011914909573335),(1600,123615100178952994481725446),(1601,34155733486830477711441952),(1602,990912328102273181),(1603,129207314825403),(1604,68915671624569631903293594),(1605,7084391984306607366177),(1606,1540287703248683030),(1607,810742502202245148),(1608,1058470169796796582),(1609,68613513974664914764382374),(1610,8412557569709665771688),(1611,15503441950),(1612,1040432681274720431),(1613,14362239062),(1614,133603280773303),(1615,13208413754460270772262),(1616,1040437628540108969),(1617,8265010643666361106462),(1618,12987016787981838319645),(1619,12483493912),(1620,8671010152272834715817),(1621,8375664084311025746090),(1622,133605361377451),(1623,19647258430254539801411598),(1624,15436873824),(1625,1053941280395296874),(1626,129207784661167),(1627,1089950282312065105),(1628,31435871654537908059422734),(1629,4888625281333112410565649596883089),(1630,702645114417979425),(1631,7896044219949998620695),(1632,8043645194133748531233),(1633,1008905284121591904),(1634,4665429632826924035383116312084502),(1635,9150620988537844391975),(1636,8966144560948835467414),(1637,1094502817254269129),(1638,1094495120404390089),(1639,34155733486820580227538966),(1640,1504242962169978911),(1641,12322888959833321889823),(1642,11437373169657520111647),(1643,3367548648892260790728930442054176270729756678),(1644,15033229408),(1645,15705309280),(1646,15034171488),(1647,1008926726678200416),(1648,123158926434400),(1649,8966176069101918019757),(1650,1008893184392421391),(1651,11806425149670160719904),(1652,26296534901072137126412313),(1653,119859250855952),(1654,1085496717511073962),(1655,129207784317098),(1656,1771099121151472033814),(1657,136355885498585),(1658,56825306493165181198278796),(1659,1914086472320417806),(1660,1099011913835569335),(1661,279794095952431733781381193750),(1662,106115422740637),(1663,102815075917969),(1664,8486367051903113371681),(1665,8966198612941531209932),(1666,1860048775021150222),(1667,1080993118353318063),(1668,16643981371),(1669,747805852612901954708832616486),(1670,123315045737123898500644930),(1671,1080993118353195051),(1672,9150666051479267631279),(1673,9150679564477508575415),(1674,1013413282802032797),(1675,702645114417717281),(1676,97020909219052508233990176),(1677,788217906391629969),(1678,131956026589296),(1679,106390084321065885076029457),(1680,1504313883556061254),(1681,1094503917571195046),(1682,133051108532248),(1683,1657386792259166225),(1684,1094498968896454834),(1685,11437733493362508881970),(1686,14351864157160289329175),(1687,36574175471427282584993817),(1688,1292559484488859662),(1689,1062978718233125037),(1690,129206173704365),(1691,103916131229862),(1692,129204495949967),(1693,1917146),(1694,14631305280),(1695,1982682),(1696,6973711533059362496566),(1697,7084391996402779259034),(1698,106394622792077815088644128),(1699,15033327712),(1700,73451099037210425460940954),(1701,13208332681419566800943),(1702,128657893859424),(1703,1121523314097201318),(1704,71635939204162631087915162),(1705,1103503417291497651),(1706,26296534923593984359268377),(1707,788225053955334286),(1708,819741997224288271),(1709,10551929449170115747865),(1710,824254950418817166),(1711,35365286378646173804355590),(1712,15369650290),(1713,1089950282311655439),(1714,2398346971401226027025),(1715,9150404794861318774800),(1716,129758144454826),(1717,1080969470195408960),(1718,34156139337732941200875552),(1719,4169432588352093552672),(1720,981863890114289680),(1721,1080949679992610877),(1722,34155733486830477442932768),(1723,8929093430319905046642),(1724,1785915),(1725,100616455241785),(1726,6491118844266153468700924303376398),(1727,8966158054153451397289),(1728,37783396393906147640672288),(1729,66497856833787026402918545),(1730,53198971783200660266270860),(1731,96722920708922994317451296),(1732,8928926761944420720733),(1733,1103507265045233832),(1734,8707655931444491026493),(1735,12953026672),(1736,16107651184),(1737,66498779112442267255906444),(1738,6862891440529069260833),(1739,16644980856),(1740,1094492919233421465),(1741,65288783476248604570755222),(1742,7674566196924947480712),(1743,7121271974300937879709),(1744,55616823422429918951276689),(1745,8855121781696299016225),(1746,16108044400),(1747,15705260156),(1748,113643491624268673533354039),(1749,1094478076094881946),(1750,16107913328),(1751,74960116241692341310070841),(1752,65289853400915678606860424),(1753,126456320155719),(1754,9187311809207024689182),(1755,126455515504777),(1756,65288783422209257534333078),(1757,1396214294466838550),(1758,968374536943952026),(1759,1026919682966642856),(1760,931005871798895159290219675704),(1761,136355146842232),(1762,128655343992862),(1763,12322934004626560786446),(1764,136355147104376),(1765,15704998013),(1766,12483125306),(1767,1523819),(1768,128655344189494),(1769,15704768542),(1770,837756396002205711),(1771,133053390503966),(1772,16241877147),(1773,102266662387880),(1774,1982523),(1775,1982650),(1776,14630912016),(1777,7121285486749087408281),(1778,16644784248),(1779,126458467950694),(1780,1008923972597653593),(1781,534854781291855222546252333192),(1782,106394327428017445808078936),(1783,16241868891),(1784,864774697848676383),(1785,16242131130),(1786,711652310518341665),(1787,972895731106586825),(1788,8855504637700055998634),(1789,711654513232846881),(1790,1080962878159519856),(1791,1917114),(1792,1080990361923018823),(1793,31133086873872682381991961),(1794,16644915320),(1795,16644522104),(1796,8670811988390934077609),(1797,1116976278793887833),(1798,74962256293718160435437736),(1799,16242311280),(1800,8634085111984552419361),(1801,963853891463290969),(1802,981863889644150799),(1803,91282754799923772919242790),(1804,824246153520562329),(1805,68915892990005414580166809),(1806,98967590600819),(1807,73147133381172415805235314),(1808,16107069552),(1809,16643981427),(1810,8264843959342521901081),(1811,131957100331120),(1812,123159933067360),(1813,12483428368),(1814,118761684787223),(1815,86871083286543),(1816,601709891971126391396179304648),(1817,1094495670428688586),(1818,126458468450406),(1819,74961665921321318558793817),(1820,460569009612024922585177374778),(1821,9150666047630171045977),(1822,9150593984536695742522),(1823,128657894359136),(1824,7121289990348245041297),(1825,15772434607),(1826,1085468127255675049),(1827,864776896872423488),(1828,460562359745172693794660237361),(1829,8929282597998741119130),(1830,15436669065),(1831,1058470167984726170),(1832,1080993116742566029),(1833,65289816399338940839149704),(1834,102265184968719),(1835,702640711069343775),(1836,8634085138376321482785),(1837,8043483061248158343201),(1838,8043492070646436339745),(1839,129758144315579),(1841,123160135155913),(1842,8265123235304366096417),(1843,127008962429102),(1844,11806425149670160793647),(1845,73450914551753090765602990),(1846,96723215973969593341706272),(1847,51683349887643250088689678)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573631,get4 s2573631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2bae3d2815d108d 0x30163bf8301101d 0x39863ac81d10e95 0x2b9a64ac2ab1929) (w 0x32541a54ae7883e 0x4344ef4c95869a 0xd4c104834e9ce3 0x353e0ec8d4e9ce7)) (q (w 0x378a573c16915cd 0x4ac47b4e758652 0x117a73bc2ad193a 0x434344445f88b2) (w 0x99c1a98bcc9cf3 0x7c07e4e7b870a 0x32ac73b85db180e 0xdcc5c8835118ee))) (q (q (w 0x2a9c09583710266 0x28d41d785291cf2 0x141c28486451882 0x4ae69d821d0a22) (w 0x2a9e20283fd1331 0x2a9c620c45f0a15 0x34ec0958e630e82 0x39ac3784e7792a6)) (q (w 0x2912733c5331cce 0x34543e34a458606 0xe0c127835300ae 0xc0c52286b30d26) (w 0x22fc628827303a2 0x36b442388ab102a 0x399c4a980590c36 0x144469d8e770c8a)))) (q (q (q (w 0x344c34d4d158c92 0x254c69d85111a2a 0x10141fe8e5e8d37 0x254c689c45f0a16) (w 0x1a6c68ac7411cc6 0x398c689469b9a76 0x190434d4d138e82 0x22940e8880e8d37)) (q (w 0x5f41808d749cbf 0x39de11089529ccf 0x1a6e69d869b1a29 0x1c6c1c1863503c5) (w 0x9cc2b38a450d66 0x1f9c43b887303a2 0xa8c09586451cd6 0x20744388d3b0a22))) (q (q (w 0x20d4181887d1af2 0x344c34d887b1006 0x1a6c6bc881d1a76 0x15c469854e8257) (w 0x167c3f3820903a2 0x142c20283fd154e 0x21cc22f85670a5e 0x1d0443b86f10f6a)) (q (w 0x19243238cfd1cc6 0x34ec288887b0256 0x200c6bc881d10e2 0x78e320812b8d36) (w 0x15c6b686351339 0x1dd473887b51982 0x117e41a82731cce 0x74422f863f10ed))))) (q (q (q (q (w 0x20742738aa70fce 0x1d0443688731882 0x34ec28881e31cc6 0x1a6c4018d7910fa) (w 0x190c09541e38256 0x255454a412b83c6 0x35e40958511103a 0x4d2095c69b1a76)) (q (w 0x259c61b41e381be 0x142e312883e88bf 0x1446026827b1379 0x2dc2285c50b1069) (w 0x13c34c4625818a 0x21043a784090842 0x1e1c0b987468d33 0x1bc60628a828d37))) (q (q (w 0x35ba3a0ce7b0711 0x23c43be47878ace 0x5ac3e247e79146 0x5ac3d548d39112) (w 0x233467348f1900a 0x1a6e72b869a92ab 0x1eaa4b3c26100b1 0x11ba300c7730c02)) (q (w 0x10e423a46ad8d5a 0x2a9e4b484749507 0x972620c1d119e1 0x1340a34ae395c6) (w 0x344e71684109983 0x24d268ac03b026d 0x22d26bcc04d04f6 0x127c3634e2d9512)))) (q (q (q (w 0x60c5434e578932 0x39e646681449cd7 0x104273dccb70a3d 0x13ac28f4e7d80ae) (w 0xfec2184e7f882e 0x3a064d38bb88863 0x3222741c1030289 0x34c40a34e85822a)) (q (w 0x2452743c04b1a63 0x7a45bb4e8980ae 0x93c126808f001e 0x19fc3318147028a) (w 0x3c32b4b77857a 0x30dc0a2824f011e 0x3a2e02b867711da 0x76c2bd831f040d))) (q (q (w 0x3a3631f88ba840f 0x22f20f9c1f30aed 0x2ddc1c345778c76 0x50a31dc6b90712) (w 0x23605480d9011a 0x2dde35c86631af9 0x1f0c3d088c30ebd 0x35f60b5817702fe)) (q (w 0x35f44218cfd1bbd 0x3a461a58dde9d1f 0x54443c81171bdd 0x5d43af805b114e) (w 0x37be0ab8e8f0f42 0x20446c82931785 0x3a3e06e80df013e 0x3a4e08881131be5)))))) (q (q (q (q (q (w 0x3a5619483251785 0x377a749ce930f41 0x1e8274bce950336 0xa4c6c24e998076) (w 0x4d41bb83751786 0x3a3e3d08e991d1e 0x3a6609b88c701f9 0xa4c5e1809f0f51)) (q (w 0x2362037ce9700de 0x1bc021837703c6 0x1d7c3d08e931d1e 0x5940b4815f0f02) (w 0x210c0ab8def0f86 0xac4748406f9afa 0x7041bb88d90636 0xa4c73a8dde83c7))) (q (q (w 0xc6e0f1809f1786 0x3cc09a80191c3d 0xc6e0f18e950636 0x4c43d4ce411785) (w 0x2f0a6f7ce95013e 0x3cc00c80771b3e 0x78c74a831b1bde 0x5a40af875f0f42)) (q (w 0x210c0ab814f0f86 0x3ca0f1c06f1afa 0x4a4091839900ee 0x4a63618d3e8247) (w 0x6c5e18375027a 0x3a5444c80f30032 0x49404f87a88637 0x48e74a81230636)))) (q (q (q (w 0x22a183c0eb060d 0x4a218dc0f5118e 0xc1c09e831b0036 0xa3c021837711b2) (w 0x1d7c3d088990246 0x210c0ab816902be 0x48e0f1806f1afa 0x4a6086810f1be5)) (q (w 0x1e840ba805b0ebd 0x48c3e181530252 0x48e037815703c6 0x1d7c0f1c05b02a5) (w 0x1e040b2817b0f86 0x1be0ab806f0246 0x221a03dc07b0279 0x2aca091c06f0c92))) (q (q (w 0x140469f4307822e 0x221c0b987a98f42 0x1d7c091884300de 0x2acc4538d3e9567) (w 0x5743d44ab382ae 0x1bc4438ab30f86 0x22d23d4c1231086 0x2d4c69f4ab38c8a)) (q (w 0x2d4e25684b50c3e 0x22643d481570a5a 0x34fa6bec06f110e 0x16cc30e882b167e) (w 0xec6c945b3917a 0x292c3e1815d0f42 0x18644574d9382ae 0x7ac01985a31b3f))))) (q (q (q (q (w 0x210c2d98d93006a 0x302c21388bd0246 0x22643d486451afa 0x4f20f5c06f110e) (w 0x90e2dc82430482 0x22a2d9cc4900b1 0x2e523d4c13701da 0x1e840b387c313be)) (q (w 0x210c0f5875f02e6 0x1f0c3d081290246 0x7ac3af816702e6 0x26ba094c1231086) (w 0x58c3e18ddf00b6 0x5bc3d081790ebe 0x48c42181290f02 0x4da037c06f110e))) (q (q (w 0x2872091c03b0216 0xe544894129843a 0x1354270887883d7 0x167c104893101fe) (w 0xf84037858d115e 0xcfc34243958b4a 0x9340a2859309aa 0x1c64331867f1d16)) (q (w 0x215c1ca85c10e46 0xe56207806f0fb2 0xafa2c6c41d1345 0x339a2c9c6c7078a) (w 0x135c37e487986ce 0x18ae3158980915f 0x33524d1c18b029d 0x23224d7c679129e)))) (q (q (q (w 0x34e413248c984ea 0x86c1768c7904ba 0x34e61c6884493bf 0x86c5f48a1d038d) (w 0x364e09784e09afb 0x167a2b1c1dd0ac5 0x16bc5c84d519aa2 0xc541784def8b3a)) (q (w 0x387e55381489be7 0x1032720c96508e5 0x303423a4e8f882a 0xcb419381c6981b) (w 0x3a4e0a786009d23 0x3a563b780b30ff9 0x356a4ffc6ff13fd 0x24cc02c4e9782c6))) (q (q (w 0x103c4d388fa9267 0x11d458484129d37 0x19e433d86e5128e 0x147a74ec517017e) (w 0x379c4554e9f89ce 0x1d0610e87409bcf 0x11c22c1c2010b05 0x355a750c495015e)) (q (w 0x13b428e4d57842a 0x13b41f18ae69d47 0x237e46f814495cf 0xd32752c0570c75) (w 0x304461c4ea786de 0x15ce01785729d53 0x1a542e0858f1191 0x163e13a867b138e))))))) (q (q (q (q (q (q (w 0x80402488fd0ac1 0x23260ec8b2704ca 0x147a47ec1e504b9 0x25046524eab884a) (w 0xae432a4ca58d6e 0x3abe4a08eaa9d5b 0x34aa0f8c1f11605 0x199c27c4b03853e)) (q (w 0x116426c844689f3 0xdcc1b881c68ccf 0x3ac6564883c9a57 0xac274dc04d1d35) (w 0xed42394eb3888a 0x99450e81e49d6b 0x10ec58f8b2e943b 0x1b8c049846f0746))) (q (q (w 0x1bbc3148627133e 0x27c21d1c3b50a42 0x7bc002822d0582 0x36c1c4808d01b2) (w 0xb3c1784005828e 0x75c44a8c791bfa 0x5140248a1a811b 0xbdc53686af0cee)) (q (w 0x45c3e0815d05e2 0x210445c80ff0686 0x2341b9879f06da 0x7bc5238e0e83df) (w 0x2ab4046c08d046a 0x2344888e0e83df 0x31e44c4422d8422 0x2340eb8895045a)))) (q (q (q (w 0x7be179808d83de 0x9745f2823b1bf9 0x86c046822d859e 0xb455641ef83de) (w 0x23410d81ef04ca 0x28e32180a2811b 0x23da002c0050709 0x7f461841ef822e)) (q (w 0xb066fe808d05d6 0x30c4132805d0539 0xc4c0de83438436 0xb0604682eb0582) (w 0xd22189c8cf0709 0xba41608211045a 0x8b6177808d05d6 0x21040ae88cf070d))) (q (q (w 0x2f240e3826706d6 0x1f041a988951436 0x444016879f01fe 0x7bc1a8822d03ae) (w 0x24d20f7c08d014e 0x1d7442087c102ce 0x174133897f00c2 0xbb4132825d0092)) (q (w 0x22541a981ef054e 0x9920f7c08d014e 0xd241a682ed005a 0x23610d808d03de) (w 0x14b20f7ce5d1069 0xc0c40b422d896a 0x1bc28b42c1905a 0x20da175c8110f86))))) (q (q (q (q (w 0x8846a6443b9be2 0xc1c6a648cf869a 0xe430c8cde9313 0x26241a08a09047e) (w 0x222c4678391025e 0x3384582434182a2 0x16da1a0c88b0682 0x9cc12543918482)) (q (w 0x26261438b26919f 0x11cc23a844f0879 0x27c632f8a84889f 0x24c6498833913f5) (w 0xcfc58fce79070d 0xcfe02b8931066e 0x190445d493184e6 0x27c64f88ce698f3))) (q (q (w 0x9cc544863b0df5 0x1b641ca4cdf80ae 0x215c3ec80570c76 0x24821cac06f112e) (w 0x147a52ec30314ba 0x58c3e44ce19282 0xf6c5174d4d8602 0x33ea1edc0f301ee)) (q (w 0x3fc7374a2f8166 0x5126f8cacd0692 0x37c407f835312aa 0x1a4aac273159a) (w 0x147c29083c309f2 0x2504127841100d6 0x1adc476899f0cd6 0x1e20f86af0d6a)))) (q (q (q (w 0x28f21e1c2211795 0x1fc03d44f98ace 0x334420c8b0080f7 0x30dc02c407f9d16) (w 0x12c4ad89d48833 0x15c02c4bcb84e2 0x267c03f8e7c9be3 0x1fe13983890d5e)) (q (w 0x37f618a82a705e1 0x383e05f8aa70a2d 0x240e270890309c9 0x187a6bcc1671af1) (w 0xab417685371922 0x17ec1d685b89923 0x14e423d86150b3e 0x324460a8d4f0afe))) (q (q (w 0xba415681bb1c8a 0xd0a2fdc0310436 0xbb45568c310476 0x28c01685fb0c7e) (w 0x17ee14081c68687 0x32461538e4504ba 0x10ea5d7c409175d 0x52c3bb87b702c6)) (q (w 0x10ee24887428297 0x34fa692cd250f09 0x392c30f4e5d855a 0x45c06482ad1cba) (w 0x21046b983869cbb 0x22e413988469ae7 0xe1c61b87ae9cdf 0x334273cc6b90cfe)))))) (q (q (q (q (q (w 0x34fa4d3cc37134e 0x354c153845b14d2 0xd0c13242a7855a 0x34fa1a1c2ed0436) (w 0x1604644445b89c2 0x140c23c86150a8a 0x34fc2828af1172e 0x140e016803108b6)) (q (w 0x100406381a90045 0x14344818b97074e 0x2d2c50481bb08b6 0xba415682a70a06) (w 0x9401886430c82 0xd3472e834300c6 0x2e4430f4023805a 0x15c3de445b8a6e))) (q (q (w 0x15846ec845a8a07 0x804040445b88f6 0x444644803b040a 0x15140ab8c690b52) (w 0x34fc2bf8a0a88f7 0x2212286c5451912 0x103c2c0cc3d1746 0x10245cd8e790db2)) (q (w 0x10c61eb84309417 0x21c04280e30351 0xe41f08a0b0862 0x14345a58a09047e) (w 0x29c156834d06a6 0x11ec1a180590c7e 0x397432186410046 0x1852011c2ad1bb2)))) (q (q (q (w 0xba4156802308b6 0x31d4153863f05da 0x4442784023855a 0x28345c84085823a) (w 0x6a610e859c81c7 0x2094153c61d1155 0xd0e314886c85d3 0x1042218c3211afd)) (q (w 0xf140f9445b8842 0x27ac0e343c58b7e 0x2cc239447b83ee 0x236a4f5c4910a1b) (w 0x8c17945598ab2 0x261663b898491b7 0xab4523823508f6 0xbd45b782cf03ee))) (q (q (w 0x1df217ac2ad05e2 0x5740b787bf18b2 0xd145e4447b82ae 0x1adc4a08e7a9417) (w 0x23d624788f4987b 0x244a6a9c05712a9 0x123c28e4b8b9716 0x236e46d82ee9aff)) (q (w 0x30da72ec3b51d39 0x118c07d4e79814e 0x39ee64e861e88c7 0x9cc45684290b91) (w 0x359446b875b04ce 0x2244270847b0b6e 0x291c10480371a76 0x7742ab811d00b2))))) (q (q (q (q (w 0x7243ce84430a6a 0x20fc69d8a5119f2 0xdac16b8d3706e2 0x187c0e08e7b06a6) (w 0x2c140978a868383 0x34ec1be8445019a 0x17a418f847b8c3e 0xbd411a8cb303b6)) (q (w 0x16de01b861f068a 0x11ec190801f1291 0x26409986c3025e 0x177c69d84e1149a) (w 0xbd444885b70a6a 0xbc0e08cb30c3e 0x16de1a28037046a 0x10c404c84e31a75))) (q (q (w 0x16dc67c8a650a6a 0x32cc1a280370c3e 0x70605181c1046a 0x187c0e0811d148d) (w 0x47469d41c19a76 0x187c0e08c9c8863 0x16de0ae8e888383 0x55c4458e131595)) (q (w 0x1f1c0a880c31476 0x32b4270886b0b6e 0xdc442387a51a76 0x29c0e48c7706d6) (w 0x327411a83450412 0x16401b802f0c3e 0x71a2dbc1db0436 0x16dc2ef89770a92)))) (q (q (q (w 0x17a40e0861903b6 0xbc464e8235068a 0x12fc58a41c18c3e 0x11ec270812f0d86) (w 0x8d469d837d157e 0x25dc5328db7005e 0x1ce40d180a3037e 0xdc0e085350bbe)) (q (w 0x32741a285e90436 0x291a0e0c61f05e2 0x187c0e083458862 0x20d40f783128383) (w 0xd1430f45b78f6a 0x8e62a38238868b 0x71a4a4c04d0ec1 0x11ec5784977930a))) (q (q (w 0x327411a802f006e 0x138a23dcd3b0c3e 0x11ea271c099006e 0x8d44bb831f0632) (w 0x187c1a28c9d059e 0x10c417a41c18382 0x205a0e0c61f0382 0x189c3ad4319987e)) (q (w 0x7046ff43458e9a 0x1e34313879c8383 0xa4c19483988863 0x1ebc0ad874e88f7) (w 0x220a34dc69b0f1e 0x2eac30c879d02be 0xd2c5fc81151ba6 0x19246ff8d3b02ae)))))))) (q (q (q (q (q (q (q (w 0x374c453875a92ef 0x220c0af8175130b 0x28ee69d81570f3a 0x5d4532c8a70ec5) (w 0x18643d2888b1756 0x19244bb836f1476 0x25de69d8dff02ae 0x5740b98a650f8d)) (q (w 0xbc5434a3b82ae 0x140401b8c84957f 0x374c0b5888b162b 0x1e9408a8351157e) (w 0x37fc0ab88471476 0x2d9251dc9771a76 0xd4455f8dd3162a 0x34ec6ff8157022a))) (q (q (w 0x2afe4bb8a3b0c32 0x1e740ae81731309 0x28ec30c883f157e 0x25de4bb8d3b02ae) (w 0x1864423816b1115 0x8645d9498596ca 0x11ee0d0847a9477 0x48a103c295040d)) (q (w 0x46c72541238306 0x2c560b38bca957f 0x35f20f8c53d03e1 0x65465d4b65822e) (w 0x30fe0b58cde9797 0x982003c04f000d 0x17fc1c64cb3843a 0x14460b38510871b)))) (q (q (q (w 0x2f2a5b2c06116c9 0x8746f74bcb8226 0x1e0ba80069977 0x2c7e0258271163d) (w 0x34ec66fc11d1bfd 0x34de324888a99f3 0x22c424786491105 0x2416482880c9afb)) (q (w 0x17841a584e306a1 0x138e69d8dff0c3e 0x1cac09082b51a85 0x145c04a800d0ce6) (w 0x286435786771582 0xc0c1a58353070a 0x216c05f8333108e 0x37a426486490fb6))) (q (q (w 0x2fc2358ba708ea 0x211c18189fc856b 0x11ac6f486738c92 0x1bac35c867293fb) (w 0x22fc2718439056a 0x187c2e58dff19f2 0x34ec4bb81c1120a 0x18240058d5e8ce7)) (q (w 0x1fe26afccd51546 0x1fe66ff80510436 0x17bc32b87290b25 0x1e9408084f50ff2) (w 0xc0c42386d706a2 0x147429083f71abe 0x145c4fe86731116 0x1aa4377872d1582))))) (q (q (q (q (w 0x1bac37186b90cfe 0x22fc2718439056a 0x34ec4bb861f0b96 0x241467c8dff0666) (w 0x227c3ed885b0382 0x138e3218846856b 0x34ec01b8d9313b5 0x164e6ff83510696)) (q (w 0x34ec2c9801d0701 0x766ff8351006e 0x260c00e86431a85 0xd441a582351142) (w 0x354c423401d9bfe 0x18fc6d2801d06d6 0xad44bb821b00b2 0x37fc67c83510696))) (q (q (w 0xad610d8dfe803b 0x3a1c42382751b1d 0x82415a80590d02 0x2fc4bb801d0ec6) (w 0x33e41a8834b06a6 0x766ff81c1120a 0x25dc02c80571a61 0x33e41a88209017e)) (q (w 0x99c6ff81c1120a 0x33e41a8821b003a 0x39cc698401d9bfe 0x37fc4bb8057126a) (w 0x70448280bf19f2 0xc0c31f88b08b27 0x30dc33b86af070a 0x37fc4bb834b06a6)))) (q (q (q (w 0x70448280bf19f2 0x9cc6d2801d0c32 0xed470745938b26 0x18642c9883e8ce7) (w 0x275c2384593803a 0x35f2340c6790dca 0x2fc0a386810c86 0x164c1a8803700ae)) (q (w 0x33e469d8dff12ee 0x7430c81c1120a 0x37fc67c88f6803b 0x22c200ec01d00b2) (w 0x1a0624785938c86 0x187c512803706a1 0x37fc08e8dff1a76 0x7442e87299a76))) (q (q (w 0xd440e08572803b 0x34ec00e8dd30236 0x3923fcc7291bfe 0x46c1a887f9005e) (w 0x37fc69d801d1ba6 0x36942048d6e81cb 0x185431f83410aca 0x6040c584e7149a)) (q (w 0x544270818d0312 0xad402c802f006e 0x261c74880e512ee 0xd4453782350c3e) (w 0x34ec00e8dd30236 0x46c1a885731bfe 0x37fc69d801d1ba6 0x542072c1c10e52)))))) (q (q (q (q (q (w 0x7040178573031a 0x746e9811b06a2 0xad63948dff1a76 0xdc0aa80a71595) (w 0x46c1a88977005e 0x37fc69d801d1ba6 0x21740728e05091e 0x7615a8cdb0e52)) (q (w 0x2f62072c10f13b9 0x3a040a342b5891e 0x15ce50987aa8683 0xc34394c26903e1) (w 0x23de4a18d7e8ff3 0x250e3d787b7070a 0x1caa4bbc0bf1919 0x3354551835f0016))) (q (q (w 0x1aa41c285171582 0x3352005c6b90cfe 0xf84747435f8492 0x704156891893bb) (w 0x1ef45e889ba8383 0x27f63d987c50f82 0x2e721e8c3d10ab1 0x269a2acc3b50cba)) (q (w 0x36cc2a6465d876a 0xb9c40f4a139196 0x37ec712877685cf 0x2a8e5078128949b) (w 0x32363ba80ad1005 0x47e08f80270279 0x357e3b683111059 0x3e407b81a10041)))) (q (q (q (w 0x24a41008b269adf 0x85610a88fc9253 0x1caa615cc2b10f9 0x234c4224d7d856e) (w 0x15ce2b987c491a7 0x22da160c2c10ff5 0x363e40788410606 0x1aae3de86ab0f89)) (q (w 0x22143aa8ba31d35 0x21b444183e30f6e 0x103c5dc8ba287c7 0x1f0413d87469747) (w 0x18cc7574d938f5e 0x9ec1c3871f0d6e 0x38240fe85e89b6f 0x15c3e04def83ae))) (q (q (w 0x34be1848d2e9c4b 0x26d43c68367105d 0x7444db89e29c97 0x47c09c4e739bce) (w 0x17ee14385fa823f 0x139273dc3b508dd 0x168a224c4e10892 0x20da11cc59b0472)) (q (w 0x1b444dd4e7d9a72 0x259423a46d18822 0x1bbc28f49bb85ca 0x202c05f87bc9d03) (w 0x300e0598c029d0f 0x3a2e352894719a1 0x1ab24d6c9ad1029 0x1dea356c2e91b66))))) (q (q (q (q (w 0x11c44058e8f8166 0x5cc3aa4e919cf6 0x30a66148795106e 0x3a4a457c8af0bb9) (w 0x1802749c0a701f6 0x147c07c85810306 0xbc47498157025a 0x13642ed8475014e)) (q (w 0xa6a07cc4e70872 0x16040ca87850c3a 0x55c28f8a5b0a3a 0xfac6a4412d90ba) (w 0x37b2093c0fd024e 0x4b40938ca70922 0x1bbc37480f90bc2 0x14bc2a68a130e16))) (q (q (w 0x190466c8513115e 0xe9c31f84e70c86 0xf741ec85650752 0x21746ff8db305d2) (w 0x15f44a98ddf1996 0x49e4eb847481f3 0x4b644f861d1041 0xba207cc60d01f1)) (q (w 0x37fc29785330a9a 0xb9c0be8b6a87b3 0x12bc46044d9994e 0xec44748db310ba) (w 0x18366ff89531bbe 0x3082457c3eb1675 0x55c0b5817f14ca 0x10444cf86ef0a3e)))) (q (q (q (w 0x254c45c8847083a 0x229c3a649d7985e 0x55c0b5817f1842 0x10444cf86ef0a3e) (w 0x18744148817083a 0x275e617895313ae 0x55c0b58a871841 0x18d42e04a1392a6)) (q (w 0x14bc2a98249070e 0x271c46283e10dfa 0x1bd435c899f1196 0x284c54486fb0dde) (w 0x20bc4148817083a 0x29960248dff09ce 0xe2461082dd0285 0x139412480ff021e))) (q (q (w 0x1bf429785d70aa6 0x267c46588c507c2 0x1bec37786b90cfe 0x22e44238a131512) (w 0x254c2738a650c3a 0xba259dc0491bfe 0x275c59d8ccb9a06 0x190c3208c2f0a26)) (q (w 0x18fc2738ddf0c2a 0xea41d38dff12a6 0x300a59dc0f90c1a 0x329c617885d15de) (w 0x2cec25f84b9095e 0x3e4306863f09ce 0xf8402484128973 0x308408784e502aa))))))) (q (q (q (q (q (q (w 0x11bc05380af0872 0x1bbc4cf86e308e6 0x12bc6f68ca710ba 0x28c4a98487097e) (w 0x176457c855295df 0x23141f086fd0a5e 0x147c377899f1196 0x22e4423841d1426)) (q (w 0x139c6ef8a650c3a 0x1240518dff0c7e 0x2bbc30a89d71996 0x139c6ef8c2f0a26) (w 0xe9c6ff89530c7e 0x28c07c860d0752 0x3e632084b9135a 0x12e628d897d08dd))) (q (q (w 0x146e4238e6f06b1 0x99c13d85bd0ec5 0x211c28d835900b2 0x228436187a50c86) (w 0x37fc4a984e70c3a 0x18fc6c8841d01f2 0x16f43a64359985e 0x21e46db826700b2)) (q (w 0x37fc3218817070e 0x170228dc82f1b22 0x146a135c5ab04d6 0x1bec35c878d083a) (w 0x205a28dcd911512 0x25f653685ab8c86 0x30bc28d8e4b0b55 0x146c0bb85aa8a37)))) (q (q (q (w 0xd6441186c30f1a 0x254c31f84e7185e 0x392c641435981f2 0x139c321884702ee) (w 0x1b0c3d2863f1b22 0x28e41ac82f7185e 0x329a28dc8a112a6 0x187428d45ab8656)) (q (w 0x275e06f80e48a37 0x8ec65780490fd9 0x7444eb813506a6 0x10c68d805904e6) (w 0x260c4d6810f0036 0xc8c1938c210ec6 0x13640b5817f065a 0x254c0ab8643108e))) (q (q (w 0x299661782f71b22 0x12402f81451841 0x2a41918ca680bf 0x14c69685ef135a) (w 0x3082054c145169e 0x1d8c02f80a91cd6 0x9ec13c81b90ca6 0x16419c835506ae)) (q (w 0x254c6ba83850712 0x18743ed885b025a 0x19fc35c841d05ee 0x29942718a890df6) (w 0x332c617861d1b22 0x254c2738ddf0a26 0xea41d3863f1bfe 0x217202fc51b01f2))))) (q (q (q (q (w 0x254c1d88db31182 0x17e320805e8153 0x104442e84af0151 0x2a24377899f173a) (w 0x36446ef8049083a 0x392454340f98a96 0x2a2437d86b90712 0x2bb20dcc185102e)) (q (w 0x2bcc377860d07c2 0x3e41748a890afa 0x377c28286c30372 0x36446ff895309ce) (w 0x30bc02f88230c7e 0x25f207cc35905ee 0x6e654486fb0d72 0x139c07c878d105e))) (q (q (w 0x30bc02f863f1b22 0x205a07cc35905ee 0x5dc0b883558b56 0x8ec02d87ec86af) (w 0x6c4eb8043026a 0xcb4193874d1bb6 0x190c40b84d902fe 0xd5c3c686c3021e)) (q (w 0x208c4a980f902ae 0x3e61ac8c2f00be 0xd560b5816506a9 0x254c6ff88af1bbd) (w 0x19fc338800486af 0xa6c52d86fb0d72 0x329c1ab885d197e 0xbdc40c87cd025a)))) (q (q (q (w 0x205c6178c2106aa 0x139c1ac80f90c86 0x25432a400580be 0xe24170836104f2) (w 0x50c35c86a9070a 0x2fc54486fb0cfe 0x377c2e5835710ba 0xbdc41787cd025a)) (q (w 0x205c6178c2106aa 0x18fc6c880f90c86 0xc8c4d6805f09ce 0xc9c1968ddb0446) (w 0x1e32002c359000a 0x30841aa80050372 0x30bc1ac82f701f2 0x20bc31f8d9109ce))) (q (q (w 0x20a2002c64100be 0x70c6ed405f883a 0x364204ac1c5037e 0x1e9207cc41d0c7e) (w 0x13d427988471426 0x14c435685690e62 0xe7402486cd0d3e 0x2fbc25c8b9d165e)) (q (w 0x18fc6c8841d0e0e 0x1b8c4a386ef0c86 0xba46d98e7b0dce 0x13240968dcf0b96) (w 0x137421c8ddf07da 0x254c0028dff07ce 0x6e43088c388373 0x377c25e8c2f097e)))))) (q (q (q (q (q (w 0x2bfc24384b310ba 0x39ea0dccdff012a 0xba214dc7071612 0x267c371829b1d52) (w 0x146ef8bef0dde 0x11ac2438dff12a6 0x136431f8d910c22 0x6e43208643185e)) (q (w 0xa6e0b28e028373 0x217471983e71585 0x254c0028ddf0372 0x38ca0dcc0951bfe) (w 0xfac6ff435587d6 0x18743d2435792a6 0x5c453b43598f1a 0x43c21c835908de))) (q (q (w 0x2ca461084e109ba 0x30bc07c849112a6 0x254c6ff835510ba 0x329c1ab8ddf000a) (w 0x14cc50640f98c82 0x2a627080a906c3 0x37fc0dc80f906ae 0x3e66ef800512a6)) (q (w 0x254c6ff81b90151 0x2a61ab8ddf000a 0x13846ff83611bbd 0xd86002835712a6) (w 0x308472a80bf1c3d 0x1cc41ce88c487db 0x1c2c1f984891296 0x10741ec86ad077e)))) (q (q (q (w 0x30bc2b285851b22 0x373c32086150c7e 0xd5442e84c9025a 0x10e40548dff0372) (w 0x13742eb852f06c2 0x377c4a9800506ae 0xfc41ce873087b3 0xf642d143f1881a)) (q (w 0xcc07c8dff064e 0xd5c4a9800509c2 0xcc2d18dfe8973 0x254c1ab800509c2) (w 0x16469a825e897b 0xc8c4d681e507da 0x12e40e384bd07b2 0x37fc1aa885d012a))) (q (q (w 0x3fc05480f91bbe 0x4641b084dd0872 0x14270802d0066 0x37aa054c35712a6) (w 0x18540fd820505de 0x168c19685d70bb6 0xcc05481bd014a 0x13742218b250232)) (q (w 0x37fc0dc835509c2 0xd5c6ef800512a6 0x1ba475a400581f2 0x3e660d88a48153) (w 0x11c423783b51d0d 0x20b4314887a8373 0x604543425f800a 0x148420d8d0c85df))))) (q (q (q (q (w 0xc443e243578a3a 0x19143e043618ece 0x186c62a87b487b3 0x1f1c30b87c3183a) (w 0x2fc51e43ed9ba6 0x306c3ac44b9876a 0x9d460d44bd8e96 0x444e844bf809e)) (q (w 0x349c035845b0aca 0x10844e3866b128e 0xb4407a401184f6 0xa7c00e406b81f6) (w 0x136624a8e0285a3 0x13ce3fe81670e95 0x13d641a81670ea5 0x1b9423a84d30291))) (q (q (w 0x134e36c86d30cfe 0x1d9a28dc2730b81 0x31ca2b4c7c5092a 0x1616420874f0812) (w 0x8de11f82371221 0x4aa11fcd190711 0xaac00e45ab944a 0x12a424045d78c3e)) (q (w 0x5dc3b7460d8882 0x1e5232ac7650eee 0x33dc33d467182de 0x1a7e660841f009a) (w 0x210c356c617108d 0x208e06482f50ea7 0x25f641f8619108d 0x24f24e8c1190b55)))) (q (q (q (w 0x27464e88bdf005e 0x10e44198b0708e9 0x30a408784e5144a 0x1b94377851f02ae) (w 0x274420886d3133e 0x1d3c20f84e70092 0x274602d8031106e 0x176c50482410b41)) (q (w 0x187440b83070786 0x13844e88501108e 0x1686017803109ca 0x16862d0811b1849) (w 0x2cc24e8c4d51c3d 0x12ec72949d784ce 0x13f42808a3902b2 0x139225dc1571076))) (q (q (w 0x296e0168a138062 0x74420a89d7049d 0x198c4a38059173a 0x1bac373805d0036) (w 0x383c23a85a90296 0x275e0128049017e 0x1ff469c8a950009 0x11ac3d78bdf13ae)) (q (w 0xe0428088370a96 0x296c21c8031164a 0xe062d0883b005a 0xf944a383ef1739) (w 0x40c741873f0cf6 0x12ec00d8a388e7f 0x1b3c39f869b18d2 0x2dc05e876f0cae))))))))) (q (q (q (q (q (q (q (q (w 0x40c70f80a7015e 0x13243e788311076 0x205a25dc78f0f5e 0x10e45ef84bb18aa) (w 0x12401884e509c2 0x152c23585a10b16 0x283a1c0c02d0702 0xe061c0883d0a66)) (q (w 0xe04419802d17fd 0x16e42ca86bc8703 0x36aa25dc6fd080a 0xdac538459586d6) (w 0x166c52085a28b43 0x1d740b387c08d7b 0x13cc3d5473f9082 0x1574308873c89e7))) (q (q (w 0x1fdc60883ae8abb 0x1cf630c883e8c23 0xb523fbc10d16b1 0x12c31d42d58076) (w 0x215c3e1875f13af 0x275e13889d69483 0x296e45583670f35 0x1ed2532c61311b5)) (q (w 0x70469f44f589ea 0x1e0c0b187c48383 0x29de2128db694e3 0xe241c282671b19) (w 0x914202813a952b 0xd0c40f4047808e 0xd0e1568d28848b 0x2bb620084050b91)))) (q (q (q (w 0x20ec3dd815d0f31 0x7bc310806e8f33 0x109c1d7843f0c1a 0x31c240869b0856) (w 0x1e640ac8c69095a 0x186c0f7442b8146 0x2bac3cc852d1472 0x55c0ac84ad0856)) (q (w 0x394a577c0a318d2 0x120422c8aef07a6 0x31c59a84ad0a5a 0x56463481570856) (w 0x18402c442b8146 0x2be6314879295df 0x3152583c6190f49 0x1e843c98221127a))) (q (q (w 0x1e9430b861b06b2 0x139c2708bea9613 0x1864584879c9653 0xfac3c94b098f4a) (w 0x1e94583879d0c36 0x99c1398966960f 0x2c1e5838b089663 0x167a584c5db1541)) (q (w 0x171c2af4b358b5e 0x265613389948b8f 0x312a59dc27b1615 0x16225acc55f0406) (w 0x145a102c3dd040a 0x19fc354838906be 0x121c55c435f8d72 0x2ae63758ba687bb))))) (q (q (q (q (w 0x1bec35c86310709 0x300e28e8bd917ff 0x5322cecdf90b39 0x2db2608c10b00b6) (w 0x126a60ecb7f08fa 0x126e5568b650436 0x20fa639c0c51345 0x2aa2641c75b04f6)) (q (w 0x129e1d484a70882 0x3042554cdf71551 0x64468d4c118306 0x31660c68c58995f) (w 0x20a2665c2a91a51 0x241c5cf4cd98c8a 0x164e2508592920f 0x20143bb864f1111))) (q (q (w 0xc2414f87c88c9f 0x8746ec834c973f 0x19ec1f08af699ef 0x56c63d88fb1d36) (w 0x2fd408a87c30f42 0x8741a680ff1a7e 0x31f413382891782 0x22d41bf8ca91aee)) (q (w 0x53a57bcd070a6e 0x123c5d84ca9831e 0x28c63a8aa09a07 0x45c0a84c759bb2) (w 0x9d44c78eaa9a1b 0x31d663a8dde931f 0x22f268ccd811179 0x2f6400a8d1b8c62)))) (q (q (q (w 0x5f418884a11a32 0x346663a88430f02 0x8c4342c65b0d09 0xc3c1858d6d0c6a) (w 0x225c3ec891319ce 0x31d4421817d0fea 0x22d2118c61f0b16 0x1ae41188d398c7e)) (q (w 0x117a118c0050666 0x18fc7164d7783a2 0x1e040be82310df6 0x22ec2648c751086) (w 0x346474642319a32 0x36ae31b88bc9b1b 0x27c4319822b0d09 0x236c0e48dab11ae))) (q (q (w 0x1f6417b830f0616 0x162c264817d112e 0x9cc00283330c3e 0xc3e3fa8c751086) (w 0x210c139823f1179 0xc3c20e87f518ea 0x34e463a884302fa 0x126424f862a861f)) (q (w 0x2a145f7823f07f2 0x5f444b8857083a 0x210c139861f0b16 0x271c4a087f518ea) (w 0x22d44d886b50d6e 0xc3c40883011b1a 0x22ec11880050666 0x5f43fa84c91a32)))))) (q (q (q (q (q (w 0x34fc63a88430f02 0x1a3c6ee820e8463 0xfd411483e50d9e 0x1324126840f00d2) (w 0x34fc476899f0cd6 0x162c4ea86af0d6a 0x1fd463a884304e2 0x1a41888c7880d3)) (q (w 0x1fd411888871ac6 0x210c3c0875f02f2 0x31ec559406998ea 0x1a6118888700d2) (w 0x8c4114c645110d 0x3fc5fb8af4847f 0x1fc0a288670762 0x1f6402b8e97186e))) (q (q (w 0x13242c5889910ae 0x244c35786771a7e 0x1bc3fa823f116a 0x210c3c08231110e) (w 0x46c6ef407f98ea 0x1f0c0c8805b02a2 0x221c69f806900fe 0x190444340698462)) (q (w 0x1a418888bb0462 0x187c63a88430f02 0x1fd41398ab280d3 0x2efa03fcc751086) (w 0x27ec4ce800f011e 0x146c31a8935163e 0x1c8c63d804b04d6 0x215c3ec875f1482)))) (q (q (q (w 0x31d442187f5112e 0x377445e806f0b16 0x187c03f8645116a 0x2cfc30f407f827e) (w 0x42118cddf1a7e 0x2d4c67f875f1ac6 0x14a42938ddf00d2 0x21e435a88991472)) (q (w 0x22f411885010f42 0x210c32288b50fea 0x4669f806f18ea 0x1fe008807f0f85) (w 0x30dc4df80a701e9 0x1f0c03f801b1aa6 0x21e435786770022 0x28e427e85010f42))) (q (q (w 0x377c45a82310a52 0x1bc5a98645117a 0x210c3fa88991a7e 0xe52008c06918ea) (w 0x107461f84e709f6 0x221c44b88570fb2 0x31d442182730022 0x69c5dc407f8fea)) (q (w 0x3a9461f86d909ce 0x1e846ef811500ae 0x215c3ec8d3f00fe 0x440378887112e) (w 0x1fd463a884304e6 0x69e0ca87a880ff 0x377c30f8537168d 0x8c669f861f07d6))))) (q (q (q (q (w 0x8fe1da848f08e5 0xae413481f10c0d 0x29ac1c283891a36 0x15c03f87d90606) (w 0x19e447182310a96 0x19dc377849d0d5e 0x1bc44387f5186e 0x9ae63a88430022)) (q (w 0x9ac40880c71729 0x29b2187c069014e 0x17243d085571af6 0x16bc1488a151476) (w 0x22f46ef8dfd1786 0x19dc40886af040e 0x1bc3fa8c3704d6 0x187c0348c751086))) (q (q (w 0xc3c118807f116a 0x16bc10c8d6884d7 0x81c6ef8dfd1786 0xe5630f8d3f00d2) (w 0xfd61818d811805 0xee41d7822119d9 0x121c2408483087e 0x226445e8ddf07ea)) (q (w 0x187c008806f110e 0x219c63a88431a7e 0xc3c1ca8811017e 0x8c4135807f116a) (w 0x267c5a184488463 0x148453f86ef01fe 0x221c21f8867091e 0x105469f801100de)))) (q (q (q (w 0x8c402b88990852 0x9ae3fa807f116a 0x137c1f084e715c9 0x13ec740430f89ca) (w 0x4540a287a10cee 0x377c135830f01fe 0x8c420a8057117a 0x4403788870fea)) (q (w 0x3a7c26e42319a7e 0x1cec33b83e10dde 0x9ae18780ff028a 0x1fc45a82311d19) (w 0x2c7c00782d280ff 0x13ec31b899d126a 0x9c44eb86fb0a3e 0x1f6445e8ddd0096))) (q (q (w 0x1bc03f875f0992 0x31d44218011110e 0x32dc42b88970fea 0x34fc03f8011110e) (w 0x12e0c488a6801f 0x1fe00787c300d2 0x20ac3d0818117f1 0x210c1a9835b06ce)) (q (w 0x3c3e1806918ea 0x31401884488463 0x34fc07282ef021e 0x3e00787c300d2) (w 0x1d7c1388c3d070d 0x210c03787f500fe 0x1e8427d823118ea 0x34fc0088887001e))))))) (q (q (q (q (q (q (w 0x15dc2e0400f917a 0x226424d40118e32 0x24d2034c117001e 0x3824421804904ce) (w 0xd4c4ef80a30252 0x22643f984cb1542 0x3764007821b014e 0x187c03487c300de)) (q (w 0x1fe1c3884280d3 0x20aa118c30905c5 0xd6e03482d39bba 0x1fa1cac4fb0a3d) (w 0x143203fc2670516 0x1fc007428b892a 0xfd6236841080ff 0x1bbc1c380110a3d))) (q (q (w 0xa3463640118d5e 0x9fc1428bc288db 0xb1c4bc4499801e 0x1d0459c882a893f) (w 0x1436181806f001e 0xb2415881dd18a9 0x8745e4825d0996 0x187c69f8ddf18fa)) (q (w 0xc0c351451b801e 0x11b465b45779242 0x18cc670446d801e 0xe1c38f88bd0d6e) (w 0x1941468bc1116a 0x146c133806f001e 0xdac14e428d86a6 0x2662315c23b037a)))) (q (q (q (w 0x442d2899f189a 0x4a442180490e3e 0x16ec3158bc30506 0x99c30f806f001e) (w 0x11b4146823b06a6 0x362428f40118a36 0x2f0c4a08371117a 0x22d403f82870d6e)) (q (w 0x1bc007846d0022 0x4628d823b06a6 0x3c008811d0fe5 0x466ef8d3f0c3e) (w 0x7d42b0407f8452 0x2bdc6cf42298402 0x128a146c8bd001e 0x3c10e8499023a))) (q (q (w 0x31ec464829c88db 0x34fc357899f08da 0x33dc1a9823b070e 0x1bc007861f043a) (w 0xa3442188b504ce 0x972037c07f05a6 0x120c683821d14ce 0x1494146c35b1bbe)) (q (w 0x219c0078011110e 0xb4e30f807f00de 0x1bc433828d001d 0x377a037c61f00fe) (w 0x28d41698d3f07d2 0x44443806f1132 0x184175406f90ce 0x1f0a03fc00f0092))))) (q (q (q (q (w 0x72414e8cd50e2a 0x32cc48481291436 0x1abc33b895d00fe 0x190445d850d0606) (w 0x1bc00888871022 0x2bdc42188bd00d2 0x32aa037cddf001e 0x324c5be407f8476)) (q (w 0x874034806f03ba 0x33dc0078ddf1a0e 0x221c322800f1bbe 0x341a034c61f0022) (w 0x3c30f8ddf0c8a 0x1a429b8011110e 0x28c08b8822801f 0x326403f83488023))) (q (q (w 0x1d4a034c1dd04ba 0x2832037c0a3055a 0x87403784cb00d2 0x34d42e2829c80d3) (w 0x77412e80a30b3e 0xc402e8c9917ca 0x266a037c21f1366 0x8046df8bd5047a)) (q (w 0x20ec5f082a9085a 0x2d9c03781dd0146 0x1a605187e100d2 0x241c22d406f8c3e) (w 0x334512850a80ff 0x71c154831512f2 0x30c4018802d0502 0x184034883b072e)))) (q (q (q (w 0x28c3f081dd00de 0x10b415485fa819b 0x20ec066823d9932 0x336051806f0fc2) (w 0xa36051842d0fc1 0xa7411d89110631 0x1bc034825503fa 0xa3405180cd0fc2)) (q (w 0x9562f48318819b 0x1a43f081dd019a 0x952066c0a300de 0x1bc034829d03fa) (w 0x33413189b30466 0x95605187e103ba 0x2f5415480690039 0x26cc1198255050e))) (q (q (w 0x1bc0ee80cd04c6 0x72066c0a30fc2 0x9fc1428bd50552 0x1bc05180690fc2) (w 0x1f840ee8c31019a 0x18643c240698146 0x11642f0406f8efa 0x253c6dd40cd88ca)) (q (w 0x956127869306a2 0x2a84512893d1a75 0x55c5bb86d8850f 0xa36064814f1562) (w 0x111430c8c870ef9 0x34943c2812b194e 0x143c1aa877c853b 0xa743c286191a4a)))))) (q (q (q (q (q (w 0xb4e5ee800e853b 0xbae27484eb1301 0x19521adc0cf1821 0x1ddc6fa837f1186) (w 0x2dcc007439794f6 0x288c198839888b7 0x329a198c0a302ae 0x301a166c2cd18de)) (q (w 0x17e42fe844508c2 0x230c0518643059a 0x329a166c3970ede 0x349422285e10556) (w 0x303c4704461859a 0x141406583ce88db 0x1de422285e108da 0xcc414983991a4a))) (q (q (w 0x1d9c05184610c86 0xe5c3b781571186 0x329a166c2cd0eee 0xe5c3b782cd06de) (w 0xc45128d24859b 0xb340cf8185021e 0x32f2166c3970ede 0xb346fd8331914e)) (q (w 0x2222166c77702ae 0x11863e2876102d2 0x22144408581097d 0x193a236c8050eaa) (w 0x2e6444088850ace 0x23e470044999112 0x1dfc059880e8a17 0x146e50f88048a1b)))) (q (q (q (w 0x93a054c0a90d4d 0x253c0e58cd503da 0x7b633d86950cf2 0x203c3ae804f01f1) (w 0x1804056829c81f3 0xe6c1ce8cd08a4b 0x15246c545c5928e 0x18ae02b8bb68bf3)) (q (w 0x30322f1c5e3001d 0x17542f146338872 0x371a2eac4390a5e 0x464344464f809a) (w 0x12fe21084be8cab 0x21a44cc8a251b91 0x35e438f80bf0b4a 0x211445b81670842))) (q (q (w 0x99c4bf85fb0ec2 0x99412e805d0062 0x2d943e2834d06a6 0x291c409889d0946) (w 0x176c5518dc88cd7 0x3302342c0a716e2 0x2894342468f92e6 0x59c34780bf10d2)) (q (w 0x2d943e28351053e 0x724409889d0946 0x30243b082610062 0x19ac52381e503ea) (w 0x37242ed8b908d0b 0x21a45128b710c8e 0x56c34780a7017e 0x1a14422836f0f46))))) (q (q (q (q (w 0x98460480310ec2 0x19ac0e481e503ea 0x128c44e8b650f8a 0xa7c5238813069a) (w 0x365a0adcd9706a2 0x32ec10e815b0a66 0x98610e84a318be 0x7641008be11b2d)) (q (w 0x874130815b164e 0x19ae702802d04c3 0xa41f58d4906a1 0x28e400d8083004e) (w 0x7bc1c08b3f0a4e 0x205c30c861b107e 0x55c0ae8aeb16d6 0x2c1c0ac869b0f32))) (q (q (w 0xfb4610402798d2 0x31a4322802703df 0x1a1630c88a2804f 0x1dba351c3b5188a) (w 0x59c41e4397872e 0x58c3a1471f8eb2 0x59c3b347538e8e 0x27b23a9c75302f2)) (q (w 0x6ce0d881b3035e 0x20923afceb11081 0x31da3bcc8291592 0x17d456a478186e2) (w 0x254466045f5962e 0x266c0074799883e 0x1116222800e8f43 0x3a154c2a9001d)))) (q (q (q (w 0x177c00742ab8556 0x17762ee800e8bbf 0x3a2f0c5e1001d 0x172c2fb45338a66) (w 0x14e62e585388bef 0x3a2ecc5d9001d 0x172c15845db8bb6 0x112e2e5844a8563)) (q (w 0x3a220c441001d 0x172c15944438886 0xab6156800e8567 0x3a2f8c5f1001d) (w 0x172c29b47a9944a 0x1f0e52b800e8a6f 0x3a3eccadf001d 0x2c4c00747f5962e))) (q (q (w 0x208e474800e9023 0x3a39bc737001d 0x174400747398e72 0x20ae58c800e8ba3) (w 0x3a41dc8c1001d 0x1f9400741a38346 0x210e5bc800e8fcb 0x3a42bcb75001d)) (q (w 0x172c5c1486795e6 0x221e2e58b7a90d3 0x3a44bcbd7001d 0x2ed4007489998d6) (w 0x22d661c800e9147 0x3a45dcc7f001d 0x244400748bd94a2 0x17a62f4800e9183)))))))) (q (q (q (q (q (q (q (w 0x3a464caaf001d 0x32b400748e996da 0x2436486800e920f 0x3a488cce3001d) (w 0x1554007495194a6 0x25e6666800e8aab 0x3a4cdccc9001d 0x17cc007460f8c1e)) (q (w 0x26c6694800e8be7 0x3a49ec93d001d 0x366400749b3983e 0x277e56a800e937f) (w 0x3a4f6c5cb1bbd 0x172c5ca49f19c62 0x270e4e1800e93f7 0x3a50ac5cb1bad))) (q (q (w 0x172c5cb43c98792 0x4ae095800e9437 0x3a50fce33001d 0x32540074a23993a) (w 0x28e65c3800e944b 0x2afa520ca45001d 0x291c0074a458b96 0x29465f0800e948f)) (q (w 0x33ca529cb6f001d 0xbd40074a578b96 0x299e2e58aa085eb 0x187a53dc5cb1a7d) (w 0x172c692461f8b96 0x261e4c3800e9543 0x11222b7c56f001d 0xd5400744498b96)))) (q (q (q (w 0x16ae2d5800e86ab 0x3a2e5c8af001d 0x37bc0074237846e 0x16562ca800e915f) (w 0x3a2d0c5a1001d 0x18440074aa39996 0xe061c0800e8c23 0x3a557cc1d001d)) (q (w 0x1834007456b8ad6 0x129e253800e8c1b 0x3a1a1c343001d 0x348c007423d847a) (w 0x336066800e9563 0x3a013c027001d 0x359c3a7400f8bea 0x2ace705888a8beb))) (q (q (w 0x221c2228d610935 0x390a55fc1171b7a 0x34ec0948be918ee 0x18410d84a3157e) (w 0x87c50e4abf822e 0x123c43d4a1d80c2 0x25cc0a44ad590da 0xf161e285c08293)) (q (w 0x1efa545c41d1515 0x1ff256fc79d02be 0x6344ff4ae58c92 0x5ac49f41938326) (w 0x2bce0b28958927f 0x2bd66ad849114f9 0x2bde402816912b1 0x4c402815f0f55))))) (q (q (q (q (w 0xf6a589c78b0c92 0x256258bc3ad08ce 0x1e2c58987fd02ba 0x6de30c81b692b3) (w 0x2c4e4ac81571b39 0x36c258cc03b12b1 0x246a295cc0b0a56 0x48c4784b1f86ea)) (q (w 0x231c03d8b1f0ffa 0x25640ab880901fa 0x23c40858ab48247 0x48c04f891b0ffa) (w 0x2c4c58c80810a56 0x48e4ac81571012 0x138455ac61b1005 0xe6409981250062))) (q (q (w 0x205402d88f10ffa 0x2564295812300ea 0x3a6203ac80902ae 0x202458c8075005a) (w 0x1d6091895902ae 0x34409b89250b55 0x16c01d8031005a 0x48c4ac815701e6)) (q (w 0x2c4e30b85aa8a57 0x246c3fe88f10a5a 0xec018802d0116 0x20540ab80e101a2) (w 0x14ac02d809f00ea 0x241258fc12312b2 0x23c425a8a37175a 0x2ce6404891b0ffa)))) (q (q (q (w 0x1d40ab8b190115 0x28dc08a89ac80eb 0x1d44ac809f1672 0x14ac02d8b1f01f6) (w 0x4f203ac1570246 0xca448d8a750636 0x25640ab8809064a 0xa62091c0ef01d2)) (q (w 0xa6604080830852 0x4f40fe82cf0a45 0x302c28489e10116 0x25640ab88090c82) (w 0x8ec03d431b875a 0x2040418299118e 0xc6c478872f00b6 0x25640ab8809075a))) (q (q (w 0x1ff403a80ef01d2 0x12d40f188f080f7 0x3a40ab880900f6 0x201203dc7fd00ea) (w 0x1ec02284b51576 0x1ee4ac88090ffa 0x1ec4ab80430245 0x14b203dc07512b2)) (q (w 0x4441bc40e99816 0x278409b813d059e 0x25640ab86410a0e 0x48c46188f08247) (w 0x37c58c895906fe 0xb409a412380ea 0xca448d8a750102 0x37c4ac8157064a)))))) (q (q (q (q (q (w 0x344589813683c7 0x55c02d8031005a 0x2c6406f8959102a 0x8ec14c431b80ea) (w 0x23c40858c5319ea 0xc6c04080831816 0x37c0f187fd0246 0x1d44ac81571012)) (q (w 0x54c47841239632 0x2c6440480831816 0x55c09180f50142 0x22a0a9c95900f6) (w 0x1904605832f03fa 0xdfc0a9805b11e2 0x1ac58c80751012 0x55c09180f50142))) (q (q (w 0x241203dc95900f6 0x200c4d6811516ba 0x1d44ab88150c36 0x1d64ac807b0ffa) (w 0x2841d7802f008d 0x25640ab8809026a 0x29d455d87fc808f 0x11e4028959008e)) (q (w 0xdd43fe805b11e1 0x11c291809f19ea 0x6400d802d12b2 0x11e03a806d00e2) (w 0xa8c296802d034d 0x1cc038806d008e 0x6c4ac81571012 0xb3c197404780ea)))) (q (q (q (w 0x3564106880c80db 0xd43ee8b310b3e 0x109c1218c490066 0x20540ab8087082a) (w 0x1ff4407801312b2 0x44c22b40338c92 0x12b416b82c90bc2 0x8ec2968523124a)) (q (w 0x35043fd803300fa 0x55c0238019024a 0x1d400d82a30c8a 0x3a2019c80912b2) (w 0x6c15180a101da 0x11403c822c80e3 0x4da039c01b0546 0x1c4039813d0066))) (q (q (w 0x25640ab88090546 0x23c2019c0750036 0x55c53a87fd0fde 0x11c03a801912b2) (w 0x37451640718066 0x25640ab810b029a 0x1ce038804700ea 0x1cc06886210255)) (q (w 0x20244ac86c31006 0x238203cc0750036 0xebc23285e10222 0x255c14780870802) (w 0x1ee4ac81571012 0x1ec6b78b170981 0x256409a88090cce 0x64492812b02ae))))) (q (q (q (q (w 0x20143d5893f008e 0x1cc47887fd00e2 0x20244ac86c30066 0x11e03c80750036) (w 0x114021895707b5 0x25640ab8809008e 0xcc03988f10ffa 0x246c1cc404580f2)) (q (w 0x25640ab809f01d6 0x1dc4ab8398808f 0x11c022813d0086 0x1c403988f10ffa) (w 0x25640ab80750066 0x1d2c3248af68067 0x4c27940458066 0x2b92019c033008a))) (q (q (w 0x1dac00987ab02c6 0x2bcc40240458066 0xce019876b008a 0x2a72022c3e7143d) (w 0xf9c64240479a0e 0x1ce2998d0680e3 0x33aa03ac2711835 0x1de59e824502fe)) (q (w 0x205c3c68177103d 0x6ec10888fc80f3 0xc9419481c680f7 0x21e0be867080fb) (w 0xe5c0438c47106d 0x3a66fd87b6810f 0x3b63ce81750eb5 0x3d63c9815f10d9)))) (q (q (q (w 0x445238a1b14f5 0x24f44be4011822e 0x45c017803114ce 0x48e018802f0022) (w 0x2dc42ed86bd12f9 0x954053835114ce 0x20f425f81d11066 0x108400887fd0246)) (q (w 0xc4017874f0812 0x1843f0811700b6 0x22ea008c0490b76 0x39ea091c52f0bca) (w 0x1b8c20e809308a2 0x111464389ac8127 0x54e1f587a8829b 0x2c3a0a6c14d1209))) (q (q (w 0x151456941e38e26 0x1a846bf420d8756 0x30ec0ba851e845b 0x832121c88b0ec6) (w 0x10ec3aa420d8a86 0xb2618183848533 0x45c067818b0d11 0xd7442342cf932e)) (q (w 0x2afc02c431b9c96 0xd7647b82c8865f 0x9c42e4842f0ead 0x70c0df81c504ce) (w 0x9cc44a85470a8a 0x1006115820e86f3 0x6fc0e286411b5d 0x186c4c144278386))))))) (q (q (w 0x21c40e281c3037e 0x10ee2808c0e885f 0x223c2b389751859 0xde43228895116a) (w 0x19040d4889d00b2 0x22444308809084e 0x25430c88bb117a 0x150c21789831c3a)) (w 0x151c2a285490756 0x70c0e281bf17aa 0x6f3 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1805979736741134342),(2,2039994),(3,6510901100098929594213157218484241),(5,589388002770738417019819339684221330645021),(7,74962071826278524663537778),(8,7084391984855558004800),(9,12215115830),(10,4464548965583463874585),(11,131956429430928),(14,1917106),(17,1121499123834839191),(19,864778000343646241),(25,12214255649),(34,8670960626972464095346),(35,594282251809214597388112937128),(37,120407194804369),(44,1425454),(47,1080966171660525626),(52,127005874454574),(53,7969808679346279465096),(54,9150449855604658192552),(55,15704719384),(56,8670960626971792859293),(57,8855495628299160641650),(58,255041945181136770822800809998),(59,8265123235306245586977),(60,8265006138415385100321),(61,8486344547104082747565),(62,1026926830329102489),(63,4169432573505733533710),(66,123157852938333),(67,1008911880117485601),(70,1080966727188471920),(73,562165912425303196434723922727003249721378),(74,1876154),(76,136355885326525),(81,1581239),(84,1400676114867347478),(102,121510330515570),(107,11806479223652350337056),(113,1080993118353318058),(114,986375740105891990),(116,8264852999535111446558),(118,8633778867209891487777),(122,8265123215508592926751),(124,4868347812305910135883642096189487),(130,3579078221848289452046),(131,117570471193471488694116358),(132,34457706651298201522634779),(143,544759510679549847462653173908),(145,986406523746795619),(147,103371238160766872184209430),(148,1058448728514699406),(149,121510666362994),(150,1523813),(164,16624574865262352122691598),(165,1008911880251703329),(166,986406528108871734),(169,1058466323384975474),(172,864778000343957537),(173,74961887160650264221007992),(194,986394431937814670),(201,9150598470542459920441),(205,7121285486749087408273),(206,557129238669591922963502260255),(207,1008893188151312417),(209,69520134538887693346340978),(210,1121530463204868153),(211,4462667441651053929332178511077516),(212,1062978719843836079),(217,247723820377620494),(219,309519165554813896897805541390),(220,103371643899066700337438802),(224,15705260215),(230,255045873673483133110347685906),(231,13208413748962376736809),(233,11031603344631304355874),(241,1000369195234265582234898202696),(245,34155733468816078933450784),(246,86743637538542289527496718),(247,1294366),(248,277330306866150144393750085666),(249,297137347494716231541116469282),(258,136355549880457),(259,8892371075658583056529),(262,15504023766),(263,1342130966965354539),(266,71032878224385271357874344),(276,127006882013353),(278,11474419802734741610528),(280,11437526291493953937430),(283,842273747243212914),(284,1058470170803470504),(286,72846304054465343981478002),(287,12618117938603604238358),(289,12987516713381214781469),(290,123159933567072),(292,3288653839),(297,1008911879848984609),(298,3793231542041892811781556156940302),(299,12322934004627232448526),(301,792729753094307879),(303,14631256184),(304,9150643509288452178040),(309,66196436693305051794628622),(311,13577348635934796931113),(315,117269494144196338226946082),(323,69823399092526471227719834),(325,12618117929805699014681),(326,35893517057391628539280299819450884110),(332,8264825971336050040848),(333,31133418919791600020480025),(334,14429650968),(337,1026944424931295389),(338,11289920815357093109778),(339,15435874363),(340,100617462112370),(341,102816485367922),(342,102816619585650),(344,100067639189619),(345,102266796662899),(346,36574286124867380379582496),(351,931043344219167655751412547668),(352,9150449853955188408377),(354,122105197422654854925770786),(356,11806461178467179749408),(358,8265127751547974066200),(359,7896075761092323041439),(360,1916979),(361,1058472919313989746),(362,544757696257672149703024877713),(371,8265006138415116664865),(372,15436562534),(373,117269494288334069109948482),(375,986375740105891982),(378,842273745968218226),(382,123617129618052973334986786),(387,129205167079583),(391,66196436950019579624816654),(393,19647258430245742634549270),(396,128655746875456),(397,864793393506000955),(398,102266393976977),(407,118210050646062),(408,66194592298162647231897633),(415,2398342468351690014751),(416,34155733405747540530479118),(417,8338910223695779127410),(418,128655343878160),(426,1058466873409724530),(427,1010265462141132823407404531744),(428,12483526684),(429,7896026206101581267089),(430,299610809352780439751368302624),(431,130869429999517199419834399),(432,9150296712868308394014),(436,2515266397298923014271456770277404),(444,15369773248),(448,8670956108524597166144),(453,986403780672577695),(454,126456119107681),(456,130307833176253),(457,14631256189),(458,12987070831176628568093),(459,1008911879848075288),(465,155185875094005305429377068496044394020887),(466,14794739153262386675778),(473,436896997509955606),(475,100957333674372041076719688),(481,129205234262175),(482,61146921975065661993044060364001869858),(484,986406527706718322),(487,8412710711340798935190),(488,131957033328807),(492,123705662242846),(493,564567458592767445992035500180),(494,537303760446339025694892982352),(497,4868357728522675850199276651282458),(498,1486246157188956235),(500,120960977576123),(502,12550651934),(504,6774587281134563412350251209130054),(505,1616854395612930118),(506,12322825909438941159438),(511,129207784546474),(512,1342132619454136363),(513,63173938086708093874684044),(516,1080969473349263407),(524,1288125153087315990),(529,36573843403009611417452576),(532,1085492868750647441),(533,7932924197298803843103),(534,127005875372207),(535,1876186),(536,128655343976476),(537,131955691233424),(538,111225640025577860217970735),(539,3247018815225808371782),(541,1013430326775996573),(542,12470512453668838203410),(544,118211795902578),(545,120410819158130),(546,120410953375858),(548,986405979695562867),(549,119860996235379),(551,846853145309220564801958363154),(557,1017933926738837618),(559,16926990828142991851642902),(560,9150593953747551846433),(561,455616342022563348727372882056),(564,73752592536779443454320793),(566,594280740356571452454466150447),(571,93696068076206599713513494),(573,869298093518168209),(588,5030631862445970836595770831593519),(589,1026923531123024026),(590,1585333595798052896),(591,8523229028602338467990),(593,102816485294234),(595,1121522765482598514),(597,8412728729038447386839),(602,1026944424662892697),(604,31435871731103500308176927),(605,72544293992036110834294938),(606,4665404862538723675837768451358734),(607,4169428079252425007121),(609,1117015867454570648),(610,62871485144761566481203340),(611,106394622693016218626695200),(613,1058448728716075162),(617,101250895091998261088796686),(620,36573806464460724954718233),(621,827018904956652917954401984559),(625,16711123008),(632,123159933321309),(634,8043645194136902647841),(636,299615645461810701747874029590),(641,1035914782559297551),(645,39881505067943283270760265088156033046),(646,8855256894083166822423),(647,14630977560),(648,4169256925422543880209),(651,10551929453568162258958),(652,1026942225639629000),(653,8264961083723387428887),(658,6715326495137976279063),(664,194621209395299),(665,129208120270962),(666,15705358563),(667,15436898419),(668,15705333875),(669,67707852753721205614714937),(672,14757953769650516557876),(682,1049459124130234482),(684,3837386685927330725902),(686,1080990919330308294),(689,1040455772025577647),(692,9150296712869919252510),(693,1058466321506164850),(695,1121520566325100658),(696,986394433816969373),(697,9150449851754554531870),(698,13282160193960348811304),(699,36572404390318332344320032),(704,131956428898385),(705,1117024664621465777),(706,911196411547415071453704880175),(707,9150634525731381903510),(708,1117024664621220008),(710,4169401058205423108110),(711,86744597003439445391958033),(713,8633945479504779223065),(714,869297544567668850),(718,1080993118353334442),(720,869297544567799922),(724,1008911880251637793),(725,995413728706117746),(728,1117019166056308833),(729,11812429870),(730,131957302050988),(731,4422040710329475402731867395538966),(732,131957301805228),(734,129204428857489),(738,233650717581343),(739,1085494518957351078),(741,1058466323385000050),(744,1121520566459342962),(746,97863179329587),(747,15705006261),(748,134705409581170),(749,124808731189362),(750,134155586912370),(751,134155586650226),(752,134154512908402),(753,124258908258418),(756,842274297670320242),(759,1823994135250616326),(760,136905641074802),(761,1121520564311597170),(762,9150449851753615007760),(763,136355885252723),(764,134702188298408),(765,1085492866602901679),(766,136355885252788),(768,963870386419859479),(769,1020099166546597742856454406176),(774,968391028141899890),(775,1017916332539568242),(776,8671010171516301705330),(783,1917043),(786,1035946125889364121),(789,26296202859679910470090783),(793,1364706691409035286),(796,7627097172625338603273428251639856),(797,71946493676246668789299004826024402958),(798,29319698112935438443741216),(806,1751936541212688390),(807,12322934004626560901137),(808,1787965338231652358),(809,14315123789751604543522),(810,120408268603551),(811,1842008533760098310),(812,14499591230488700059682),(813,15089887040847405711394),(814,31133049921837739807072278),(815,3023169),(816,3514655),(817,3547439),(818,750248187656341085507639566350),(820,1117015867454570701),(821,1116995523670302840),(822,1967611635298214628990811881299983),(823,3514649),(825,31133049957870934872547342),(826,188030850195478),(827,3383583),(830,9150593972441799458873),(831,3547423),(832,8633945479504779223127),(833,14499591248083033849922),(834,128658296512614),(835,107295856132375647535620130),(836,96218006151322),(837,3186987),(839,16624574865262902214049809),(840,10551974489564368805902),(842,3481903),(844,72542633375177580191539238),(845,864778000343892001),(847,31133418915257762749530129),(848,2892087),(849,128658296201287),(852,3547447),(853,931005871429635980159749652510),(854,12885844032),(856,132502896590993),(860,3547457),(861,1080963972637270070),(862,581900130225930512271197724686),(863,2908499),(864,14942313105852063088706),(865,1026942225773822109),(866,122408203798455938494070850),(867,15052993570294320398402),(869,103916332564659),(872,36574175471417937675730958),(874,2941281),(875,869297544366366874),(877,3187027),(879,222109000089699),(881,3383639),(882,3449175),(884,3514711),(886,102266997989527),(888,968361341327909006),(891,3023201),(892,11806208973589243494429),(894,1080993118353596618),(895,1116992773347090489),(896,4169450606599229603872),(898,12987052816778589241376),(899,12322934004627232448586),(900,1400676665629884454),(906,1013406134097330321),(907,4612122915974116999197),(910,34155991619645371098333201),(911,8486367044206531452959),(912,1288055334031802390),(915,4612194984013112664081),(916,2271889873847502041422045460684834),(917,34456821090472030252523526),(920,55497419007053436558229601451265015874),(922,118211594469399),(923,124259646742642),(924,124259109585010),(925,2951812335760220307470),(926,128655746375744),(927,8855301933380123099169),(928,96722736381154319414001696),(932,36574286156395326617550880),(937,711652313672458273),(943,886437612163876186140134916160),(948,34155991763780352531103776),(953,963870386016215063),(956,886437612163849164542370693178),(960,8375673092609590755485),(963,36574175471427285001044000),(964,13577348635934461534225),(972,3579082699059637698577),(976,1062978720179241074),(980,986406529451376754),(993,1017933926604423282),(996,16926990841650492131713038),(1004,1117016966630621298),(1007,824246703410585742),(1010,614090803705735665615608791154),(1011,38884584207287975284874406033407541280),(1012,9150688574425945243852),(1013,262473513614047507931055063074),(1014,53199119357155448965939336),(1016,119859251167286),(1017,1058449279075868826),(1018,74962071826278524797993074),(1019,10671595675),(1020,20106845326120700079711506580979965986),(1024,69518842685763405895426071),(1032,8892389116448459006066),(1037,8265105217604838694970),(1041,1058473471284658290),(1045,1062978720179503218),(1053,986407080079966322),(1057,8338914727845095194738),(1067,1017933926738862194),(1070,1753174),(1071,1117015867252736089),(1072,963869287847886934),(1075,8855495628300301713522),(1076,7121285485649173102707),(1082,1053962166686457949),(1084,96718677764131256539545629),(1091,842273197621723251),(1095,1035926881885814886),(1099,1117016964818419826),(1100,9150602976892477169778),(1105,1117016964482875506),(1107,120407261962385),(1111,8670811988390866919538),(1114,8671014676764995158130),(1117,1099002568590942322),(1118,1099002566443196530),(1120,846779546565165170),(1121,10671595665),(1122,1504264404458881094),(1123,125359158403281),(1124,74962034734607802572284018),(1125,3383655),(1126,2629919),(1127,11142342363015744405542),(1128,299601136580997818180438376462),(1129,9150593972440189042721),(1130,9150621011627119288416),(1131,19647258394225192691089440),(1132,869295894763380881),(1133,1121499123901980838),(1134,2941215),(1135,19647110820264355939172366),(1136,102266998014131),(1137,3449209),(1138,36573843362462369485094944),(1139,36574286196933771651383344),(1140,1017928976990388338),(1141,1026940026482163865),(1142,3383599),(1143,3088671),(1145,12986944725439260139551),(1146,113643491678320666228826199),(1148,34155733468806181718056982),(1149,1288047087694594065),(1150,8486322025807343861928),(1151,11437445227251558137903),(1152,3481959),(1153,8265127745504016564378),(1154,15704965174),(1155,120410953048178),(1156,1058448728514674830),(1157,11142297321521979711530),(1158,842274297670189170),(1159,3023151),(1160,8670816494190054449266),(1161,11806425149669892284448),(1162,14206428078128464511811598),(1163,26599578080260235488075790),(1164,15705260218),(1166,1013397337400287374),(1167,968374535870169230),(1168,11437526296992653131814),(1169,990912325283471514),(1170,12214755382),(1171,118211527385238),(1172,1040455770481967273),(1173,36574175493949131160223792),(1174,87421510402193),(1175,129758144102575),(1176,4169256927072885145631),(1177,1044962122311065646),(1178,19647258394216945615552526),(1179,851266649557827642),(1180,968361891486441614),(1181,968361891486449817),(1182,1058472919582457970),(1184,3514721),(1185,37222278495847171376844260680000602142),(1186,1445708812874547232),(1187,3481935),(1188,1116971880478400527),(1189,3514703),(1190,2951812344557387202574),(1191,3449143),(1192,986407080079573106),(1193,1786042),(1194,463043376060961994285355622414),(1197,1445681871819423758),(1198,3383607),(1199,36574286084320138514333728),(1200,2629943),(1201,19647073926779507122053142),(1202,2810167),(1203,96768432914478),(1204,2810143),(1205,26599578080272879938953242),(1206,3088727),(1207,2547999),(1208,34155733486824979280683033),(1209,1292563332980850710),(1210,888878731603387024313852297264),(1211,12618036865013211652127),(1212,986406529921523826),(1213,9150593984536427307062),(1214,15705047104),(1215,1026926829993599151),(1216,14315123807345938333762),(1217,98967590600828),(1218,1053965470992179231),(1219,15369388146),(1220,1085494515534741673),(1221,12617998514),(1222,102816283885727),(1223,279803768724034196522601160718),(1224,1589806406616612896),(1225,986391133402873998),(1226,1058448728514674737),(1227,102816082550934),(1228,1062978718233223343),(1229,8412701704137785655410),(1230,19647258394225192422604814),(1231,3383631),(1232,3579064711052293046286),(1233,869282149592932502),(1234,1012721393541574235948188950542),(1235,2730433400723600564246),(1236,2951794321361710825489),(1237,14832607381),(1238,12483739702),(1239,10588822942266880737311),(1240,1017933376915914866),(1241,9150602974692983881842),(1242,85766269542459),(1243,12214558774),(1244,1053928081825734717),(1245,26297162157928486757777430),(1246,19647110820264355939139598),(1247,968374537346556018),(1248,66196252509633430609363084),(1249,986406526565662834),(1250,14508844000472858901004302),(1251,3481969),(1252,1914091971019407408),(1253,123617277192009961460531234),(1254,118211593429015),(1255,129206173802669),(1256,225331384312119664761597247502),(1257,1116994424628682904),(1258,11806208971939372072977),(1259,8782530966338704681682979587874833),(1260,120406858686539),(1261,792727553399988360),(1262,183632469254214),(1263,1099007517198532722),(1264,1116998273120780461),(1265,8486484158686758821927),(1266,103366643761203),(1267,767579650770084912868771586086),(1268,1544801199621603384),(1269,12618009843414642122777),(1270,1523827),(1271,7121222423158889595028),(1272,581901340111485298318801174642),(1273,13872496542762679066649),(1274,1612380482732572742),(1275,55616786528941771532173456),(1276,9150639008432972570679),(1277,1753203),(1278,886440030384621484789832400926),(1279,1116998272919207993),(1280,87971601793039),(1281,990912328639144095),(1282,13872496542762075086873),(1283,13208332681418425950255),(1284,864795044317855900),(1285,851283145722814619),(1286,15772434587),(1287,15772434575),(1288,96718529974000387191210001),(1289,120410617364623),(1290,102265185525790),(1291,1445686270402904086),(1292,19647258430258388293386262),(1294,1058472368484507807),(1295,990912328974811250),(1296,8486213926217247629345),(1297,103366643867762),(1298,68915708536074926610923634),(1299,13577366650333239574576),(1300,3449191),(1301,1932165742687092768),(1303,279800745413397015364444094489),(1304,118211594494102),(1305,120410617782426),(1306,1026944424662982860),(1307,14631223350),(1308,571997215002210520882378014834),(1309,1085496717980688557),(1310,31435871654542306642878486),(1311,1693488158186733624),(1312,1042382087290659613793833115686),(1313,87971601793169),(1314,8670956120622178230387),(1315,842273747041992818),(1316,869297544030929050),(1317,123705729695889),(1318,8264852999535111446559),(1319,14564376775),(1320,1058473471284396146),(1321,846779546565034098),(1322,10604142622),(1323,136355885293683),(1324,1013430326775750810),(1325,1035913683047817277),(1326,36572404367797585294180384),(1327,19647110851799450076315670),(1328,1080950778497736734),(1329,10551929440923711389721),(1330,1121524412870746278),(1331,842273197286178931),(1332,14765744338),(1333,16926990841650492131688462),(1334,11806479192865420607517),(1335,986391685037965471),(1336,9150296712871999447073),(1337,968374535937319057),(1339,37783101264002722077868049),(1340,29319698144468883111936022),(1341,1785971),(1342,1292586425275514912),(1343,29319698112917294823981070),(1344,1013413832088191132),(1345,1540347076876484630),(1346,13577312604388260847663),(1347,986376289995956366),(1348,1585329197751697440),(1349,4169401058205691854880),(1350,26296202859679909463449626),(1351,26599578134303431016497166),(1352,29319698112917294823981078),(1353,1657386792527921249),(1354,792352958149339777467081490464),(1355,122408351372412926619615298),(1356,136355885252797),(1357,132506923163803),(1358,8560329705972183711912),(1359,129204025581643),(1360,10201489432),(1361,8338910223695510675570),(1362,57128054056024804384047118),(1363,1292580927314640918),(1364,1035946675981140177),(1365,1657386792527601681),(1366,103366643802266),(1367,571996610391591634844800704626),(1368,1058472920387731570),(1369,1117015863091757145),(1370,119858982264886),(1371,13577312604388730609711),(1372,15938383244286520385567),(1374,8486331036855090659496),(1375,118210050777247),(1376,10551929453568162258970),(1377,1121521666105204940),(1378,120960976576539),(1379,2515308503280075497729613917339700),(1380,13208413754460270772294),(1381,542278793642921171429886263318),(1382,463043377573595008880301309966),(1383,1121523315976626377),(1384,129207784669403),(1385,1044962122311319752),(1386,9150593986729276547159),(1387,1058469622188753101),(1388,8892398125847945208020),(1389,29319845722928921377816598),(1390,1058466873409683661),(1391,8633787881006215995425),(1392,534846318737317434148089176200),(1393,8597218666330316988586),(1395,4612167956919937654801),(1396,130576975463107039395577870),(1397,864776898683871263),(1398,1085495068377850032),(1399,10671480878),(1400,120410617757883),(1402,29319661219437393809235993),(1404,119857236893724),(1405,127243907148985244444270679),(1406,15704653840),(1407,1121521666105114777),(1408,1837526928123854923),(1409,11437787561850562945079),(1410,990912328102273183),(1411,1277980),(1412,68614325631402508985647258),(1413,34155991687204313848217632),(1414,123707273224246),(1415,931039717331005828323848421448),(1416,11806353092076122865689),(1418,2398328957002448101393),(1421,972895730301067417),(1422,183624683593798),(1424,846853145309220565352855535686),(1425,129207382007967),(1426,129207382007965),(1427,1040428282691272873),(1428,909812896971366493),(1429,1085496717980950733),(1430,1026926830597505181),(1431,100957481266341228285886534),(1432,765690009562390577),(1433,1008893188419747873),(1434,1085496716369961130),(1435,29319845722916825407619104),(1437,34155991687204313848086545),(1438,119859653853248),(1439,129207382007995),(1440,968380033428299918),(1442,571996609764109550677863374870),(1443,129207784521915),(1444,129205234262173),(1445,864795044317896860),(1446,127008761258150),(1447,29319845686869884500394006),(1448,11437508310082001494038),(1450,299615645461932312131952443417),(1451,120960977297562),(1452,9150666051479267647654),(1453,6899906535768877908119),(1455,1657393389933232205),(1456,12322888965331752443921),(1457,8412701700842472407194),(1458,1026923531458699423),(1460,75263602025646816876478609),(1464,126458267320470),(1467,1072111387911702669827462397966),(1470,1040432681274695830),(1471,1040455772025569454),(1472,11806208973588706598929),(1474,131957301944492),(1476,106115422855325),(1477,279794095989347741577211330592),(1478,1067464173972308110),(1479,8855495625552529277082),(1480,8855495625550381531290),(1481,1040450275608436886),(1484,8486511180284925698087),(1485,86871082655759),(1486,1504258906229702670),(1487,54103894787536067051593742),(1488,119859653353536),(1489,12323433926726932578318),(1490,34155733468821026131673119),(1491,12617969311018801094687),(1492,62871706577752443885592712),(1493,1008893188419584033),(1494,1058469622188712090),(1495,91282754682837882812882986),(1496,12987070831177165439005),(1497,1085496717980573866),(1499,26296202859679909463449614),(1500,1504264404458881038),(1501,34155991790804699544371238),(1502,864777994169081871),(1506,837768498281513018),(1507,986391134678106271),(1508,96768768688283),(1509,72846193333463555530498193),(1510,846779546095444138),(1511,465521978694990563564387024926),(1512,1035914781552861214),(1513,810742502202261534),(1514,864790096045736000),(1516,36574286124867380446691360),(1517,127008761364646),(1519,1035945574924869696),(1521,8043645209531005018145),(1522,101716571013289),(1523,121510666354899),(1524,842269349196808334),(1525,119857237205085),(1526,1008893738108059706),(1527,1585329197751664672),(1528,869296989174112314),(1529,9150566928848098377817),(1530,986391685037899935),(1532,103366643679391),(1533,31133418919791602235080726),(1534,1035927975692394550),(1535,13023964330318157512736),(1536,7896026206651471315096),(1538,8855256894083166642233),(1541,1026944424327389329),(1543,990912328639144093),(1544,87421711728785),(1545,8523233530552564129959),(1546,1121523315976298665),(1547,14631026718),(1548,614090803558139179633424580776),(1549,31133049948863736691679246),(1552,12483543070),(1553,6863017556719449718934),(1554,12886425664),(1555,120406858768467),(1556,1008911880117420065),(1557,128657491198027),(1558,13208337187767973240879),(1559,15033909344),(1560,11812593830),(1561,12885647424),(1562,1058472916629209118),(1563,1288055334098952214),(1565,79173159493713),(1568,31131869213123432084135958),(1569,3800425643785635627082),(1570,126452159406151),(1573,9150666051479267508390),(1575,945838393240854617),(1576,1117019159747502185),(1577,96218006151325),(1578,129208053096635),(1579,111612242813098),(1580,1013410532143874201),(1581,34154552733070276633559054),(1582,9150639029324163661929),(1584,8634098664021563957402),(1585,31133418919791599013773329),(1586,1026926830597660840),(1587,1040455771018895529),(1588,1008911880251736097),(1591,986394433817034909),(1592,8412728729038313152669),(1593,968380033428308121),(1595,124806650757288),(1600,123615100178952994481725446),(1601,8633940996796946661425),(1602,990912328102273181),(1603,129207314825403),(1604,68915671624569631903293594),(1605,7084391984306607366177),(1606,8043600154838469697559),(1607,810742502202245148),(1608,596756014607177867081553363110),(1611,15503441950),(1612,1040432681274720431),(1613,14362239062),(1615,13208413754460270772262),(1616,1040437628540108969),(1617,8265010643666361106462),(1618,11843318655411846119453),(1619,12483493912),(1620,869282149592907921),(1621,8375664084311025746090),(1623,1013406134097363089),(1624,15436873824),(1625,1058448728581857422),(1626,129207784661167),(1628,31435871654537908059422734),(1631,7896044219949998620695),(1632,1288047087694561297),(1633,1008905284121591904),(1634,4665429632826924035383116312084502),(1635,9150620988537844391975),(1639,34155733486820580227538966),(1640,1504242962169978911),(1641,12322888959833321889823),(1642,11437373169657520111647),(1643,3367548648892260790728930442054176270729756678),(1644,123707541291066),(1645,15705309280),(1646,15034171488),(1647,15705268379),(1650,1008893184392421391),(1651,11806425149670160719904),(1652,26296534901072137126412313),(1654,1085496717511073962),(1655,129207784317098),(1656,1771099121151472033814),(1660,1917083),(1661,279794095952431733781381193750),(1662,106115422740637),(1664,8486367051903113371681),(1665,106390084357094681826557981),(1666,1860048775021150222),(1667,1080993118353318063),(1668,16643981371),(1669,747805852612901954708832616486),(1670,102815075917966),(1671,1080993118353195051),(1672,9150666051479267631279),(1673,12323397936960361390094),(1674,8117288054694580748433),(1675,702645114417717281),(1678,131956026589296),(1679,106390084321065885076029457),(1680,1504313883556061254),(1683,1657386792259166225),(1685,1026924631440031901),(1686,14351864157160289329175),(1687,36574175471427282517884953),(1688,14508844018487257410486286),(1689,1062978718233125037),(1691,12953026656),(1693,1917146),(1694,14631305280),(1697,7084391996402779259034),(1698,106394622792077815088644128),(1699,15033327712),(1701,13208332681419566800943),(1702,2398324455051618361358),(1703,1121523314097250473),(1704,581892876302411263828397621402),(1706,26296534923593984359268377),(1707,1058442131310518414),(1708,819741997224288271),(1709,10551929449170115747865),(1710,824254950418817166),(1711,9150422813657874776121),(1712,15369650290),(1714,2398346971401226027025),(1716,129758144454826),(1717,1080969470195408960),(1718,34156139337732941200875552),(1720,981863890114289680),(1721,96722920871102612439957536),(1722,34155733486830477442932768),(1723,31131906138136776894832662),(1725,100616455241785),(1726,34456821090474779031592966),(1727,12987052816778924843040),(1728,37783396393906147640672288),(1729,66497856833787026402918545),(1730,53198971783200660266270860),(1731,96722920708922994317451296),(1735,9150666030035837517881),(1736,16107651184),(1737,8855301933380122583070),(1738,6862891440529069260833),(1741,65288783476248604570755222),(1742,7674566196924947480712),(1744,55616823422429918951276689),(1745,8855121781696299016225),(1746,16108044400),(1747,15705260156),(1748,113643491624268673533354039),(1750,16107913328),(1753,126456320155719),(1754,9187311809207024689182),(1756,65288783422209257534333078),(1759,1026919682966642856),(1760,931005871798895159290219675704),(1761,136355146842232),(1762,128655343992862),(1765,15704998013),(1766,12483125306),(1768,128655344189494),(1769,15704768542),(1770,837756396002205711),(1773,102266662387880),(1776,14630912016),(1777,7121285486749087408281),(1778,16644784248),(1779,15436824678),(1780,1008923972597653593),(1784,11677196303),(1785,824258249557745814),(1789,711654513232846881),(1790,842273747780182166),(1791,1917114),(1792,1080990361923018823),(1793,31133086873872682381991961),(1794,16644915320),(1795,16644522104),(1798,74962256293718160435437736),(1799,26297162157928485549760526),(1800,8634085111984552419361),(1801,963853891463290969),(1802,981863889644150799),(1803,91282754799923772919242790),(1804,824246153520562329),(1805,68915892990005414580166809),(1806,98967590600819),(1808,16107069552),(1809,16643981427),(1810,1080950779504091151),(1811,131957100331120),(1812,123159933067360),(1813,12483428368),(1815,86871083286543),(1818,126458468450406),(1819,74961665921321318558793817),(1820,460569009612024922585177374778),(1821,9150666047630171045977),(1822,9150593984536695742522),(1823,128657894359136),(1824,1400667868462891030),(1825,15772434607),(1826,1085468127255675049),(1827,864776896872423488),(1829,102265050898493),(1830,15436669065),(1831,1058470167984726170),(1832,1080993116742566029),(1833,65289816399338940839149704),(1834,102265184968719),(1835,123314123386405014953541657),(1836,8634085138376321482785),(1837,8043483061248158343201),(1838,544759809774612344493396189198),(1839,8855473083357954695207),(1840,8486322008206566809616),(1841,123160135155913),(1842,8265123235304366096417),(1843,34155733486830477375823897),(1844,11806425149670160793647),(1846,96723215973969593341706272),(1847,1080969472007086127),(1848,968376734893449369),(1849,1035947773276839975),(1850,7121285482350571135129),(1851,15772369067),(1852,1288112509710237727),(1854,9150621011632421527616),(1855,1585320401255899168),(1858,68916852234211894783967389),(1860,1734183115005916078102),(1861,1400660170740457503),(1863,8486186877130685997079),(1864,103371643899063401802555474),(1866,7084369463005371957271),(1869,2951812335760220307473),(1872,12618117929806504124441),(1873,12987070831177367224352),(1874,8782530966338704686193726175051807),(1875,869297543829495962),(1878,2312442301262406305528384630046738),(1881,8080642294215360282803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26ec3dd80a71325 0x7441da804900ae 0x107444782731836 0xa7c21c880900b2) (w 0x22f40d488b510c2 0x25445d89871ac2 0x15241d585431c3a 0x6fc5ea85470a8a)) (q (w 0xde443f81c3038a 0x22821d5c42f112a 0xeae1d588910c32 0x21c44488cb51539) (w 0x25430d8619117a 0x15240df81c51306 0x38742a185450386 0x109e0e181bf038a))) (q (q (w 0x70c0df81c51c39 0x24844b2846e885f 0x7441da889d1c6e 0x6a443080590c7e) (w 0x21c444888091176 0x25430d8619117a 0x358414f84391306 0x109c447842f130e)) (q (w 0x151c2a485430756 0x70c0e281bf17aa 0x169c6b6409586f2 0x310c44741a989da) (w 0x38dc10683e1083a 0x10e4759859b10c2 0x261c6b088711122 0x190c70e861b0c32)))) (q (q (q (w 0x25405185470a86 0x70c0df89830a2a 0x2543238895038a 0x6fc324887e837f) (w 0x29c38a4095812a 0x70e4f48470837f 0x21020cac1951a29 0x37a445f41c582d6)) (q (w 0xc6c7258816841b 0x1d546b8851e8637 0xeae26b8be686f3 0x109e51386f71a3d) (w 0xec423e847510b9 0x314a217c439014e 0x109421344578302 0x2040fc8e1a884f))) (q (q (w 0xa40cb82891862 0x84e04a821300fa 0x27c2fe8ae10bc1 0x4ec09a846701ba) (w 0x13060148e5088cf 0x47c3658a990bc1 0x44c53d80a30256 0x12a425981970222)) (q (w 0xdbc4e089528953 0x135e0208197026a 0x384254809511d6 0x28c06580d108f2) (w 0x10fc3618a6881c3 0x7fc1d78de312a6 0x39c06884d7003e 0x7e04a80a30196))))) (q (q (q (q (w 0xb6223cc0951659 0x12a641d82b30bee 0x12a226bc44b0255 0x398a254c0a310d2) (w 0x190c2d584a90c92 0x841d483d30056 0xec0cb8139026a 0x4d401f8029038e)) (q (w 0x344073801f08f2 0x38405180cb032e 0x27bc03e401f812a 0x32c0cb801f01fa) (w 0x7e04a80e10146 0x37fa09cca7b0255 0xe409c83eb1d4e 0x8cc46c80630276))) (q (q (w 0x65c1cc827d007e 0xac3218466807f 0x11143d489071d4e 0x27b2031c1970146) (w 0x27c03182b118de 0x74436840638146 0x1fc471a8d1d04be 0xebc1ef83b10772)) (q (w 0x10400b8581069a 0x4ac09d86490052 0x1645cd806314f6 0x71c23d82010506) (w 0x65c0688399007e 0x27c06e80df01c2 0x28c065801f0142 0x2c944a9403f812a)))) (q (q (q (w 0x7c099836f003a 0xfc1b780a30d96 0x44c0888952803f 0x7e323801f007f) (w 0x181c30585e70419 0x18e2eb8dfe8083 0x23aa06ec095075d 0x25451a40df812a)) (q (w 0x8ce04a84b481c3 0x71a12fc0950fe9 0x25456141c7812a 0xf7e04a88c6875f) (w 0x2bfa233c0950d85 0x2543f24479812a 0x12d604a8b628953 0x302a279c09512fd))) (q (q (w 0x25428c4509812a 0x148e04a8c888a33 0xf3a295c09518c9 0x2544cd43cf812a) (w 0x151604a89f08a87 0x28922a3c0951795 0x25451c4549812a 0x169e04a8c708b37)) (q (w 0x10a2151c0950545 0x2545b24429812a 0x179e04a8e848bc3 0x36fa2fbc0951a55) (w 0x2541ed45fd812a 0x188604a8c9087b7 0x18422fdc0950bf5 0x25424d4611812a)))))) (q (q (q (q (q (w 0x3e04a800e8937 0x1f211ec0950479 0x254255407d812a 0x8c60598230812b) (w 0x19d2255c61910b5 0xd52333c849017e 0x2cac45d80dd08ca 0x216a232c5331022)) (q (w 0x1194338c84b0c36 0x1bde30b885a8d87 0x17945288b030bbd 0x1cb46d486090aca) (w 0x11bc37586e30d52 0x21644268303091e 0x191c31f86451062 0x214c299839f0736))) (q (q (w 0x214c36188490956 0x2062361c6f70956 0x111464387138c3a 0x1c5642d861b1096) (w 0x11143ec873714d1 0x14d430d884b0e5f 0x1c5642d863f0e2a 0x20641c189950fc5)) (q (w 0x187431881c903a2 0x214c1d0839b0aa6 0x240439686090c32 0x1bac37386e30d72) (w 0x1c54424848f08de 0x213442d83030c2e 0x18fc322883110b2 0x21441cf839b0c8e)))) (q (q (q (w 0x187442d46c38d86 0x159451f47159032 0xe841cd8a068e6f 0x1d5e4f289208e97) (w 0x1ec40b586411099 0x231442647bb9062 0x17162e286b48fbb 0x1c2c4a586410fb9)) (q (w 0x1f8c1ce839b0e96 0x2e423eec6c310aa 0x186c425811b0442 0x1f74428853310b6) (w 0x10744a647dd8d86 0xe745c8820900ae 0x171443c47e190aa 0x21343f081150f22))) (q (q (w 0x1b0c42a82730c82 0x20c43dd853310b6 0x1f8c25588530f62 0x216c30d884b0dee) (w 0x12ac42986f70fba 0xbfc11387ea8b8b 0x1eec1c4838705f2 0x1c3435c86631216)) (q (w 0x1f742e288510e96 0x9cc19987d1109e 0x214c36188551062 0x171637b87e30956) (w 0x39a4485835313cd 0x1c3435c86630d52 0xe841cd81d11592 0xc0c361885504e6))))) (q (q (q (q (w 0x159416188e68e97 0x7240e58a510ca6 0x1b0c42a87d1109e 0x7d40fc80888397) (w 0x15943a88a51153a 0x17042df841500ce 0x93c3528049138e 0x215413982db0eae)) (q (w 0x16940ab85330d86 0x1f8c3a588510f42 0xb7c1378eac8b83 0x1a4c476894f0e32) (w 0x169434581cb0b82 0x82411387a1041e 0xccc00087d1109e 0xc0c361885504e6))) (q (q (w 0x1f8c429874b10a2 0x7dc6dc400186a6 0x3545288a9d0ee2 0x181c3048565090e) (w 0x29c14f85df0bca 0x14cc16d82e305be 0x72e4a788e302ae 0x29442b2863910b5)) (q (w 0x238c38c81cb0392 0x1b0c42a869311da 0xb8406a877084df 0x177c217829f01f6) (w 0x182c2f2848713be 0x238c4a786e50c0e 0x1d4206ac1570a66 0x170c20a80670112)))) (q (q (q (w 0x81410080d50e36 0x29446258b590aca 0x9340e4804905a6 0x9cc000826f0496) (w 0x14cc18186c310aa 0x1f8c42c874b10a2 0x352000c15710a6 0x29445ac8565040a)) (q (w 0x1acc0e581c905a6 0x215413980010706 0x214429983030d86 0x214c3f188590e96) (w 0x16fc316885a8003 0x216436188550c0e 0x6ec68788ce80cf 0x15945288a9d0392))) (q (q (w 0x23b447189c700ce 0xe2435786b30d6a 0x1d2c42885330002 0xb6c2e288590606) (w 0x1b0c42a883104e6 0x1bdc3f184ab10a6 0x123c32188588003 0xe741cd841d086e)) (q (w 0x19244264067873e 0x1b0c42a884900ce 0x321c42940018002 0x216c30b84450c32) (w 0x638a80010ce2 0x199c33a81bf0f61 0x9c3a040678002 0x1c34222843b0d72))))))) (q (q (q (q (q (q (w 0x186c1818ac91096 0x190442d883110b2 0x21541d0839b0c92 0x2260008abf0d86) (w 0x22406ac4ab10a5 0x341c30f408990a2 0x436180890a6e 0xd0416e87408113)) (q (w 0x190c02488310f76 0x1ae43d880011212 0x21541ce88c50db2 0x3540e4839b0d86) (w 0x28a4564855310b2 0x22442688c50da6 0xe841ce839b157e 0x1b0c42a88510002))) (q (q (w 0x19c3a840898e2a 0x2314206884d0842 0xe741cd894b0dd2 0x19e04486c310aa) (w 0x1b943338a1d0f61 0x242402484130da6 0x1c5400082db073a 0x1c2c2a981c90112)) (q (w 0x21441cd83a100ce 0x19e42d861910a6 0x436180730e29 0x603386f701aa) (w 0x19e29980731085 0x1ffc42d856b0e25 0x72000c0d50002 0x6444534089855a)))) (q (q (q (w 0x6fe06489c281ab 0x31da0e5c5af1a65 0x72e0e585a31c8a 0x19c2125ccab1131) (w 0x12454340018002 0x637b800084df 0xb761d4844704bd 0xe6e2998e4316fd)) (q (w 0x190425483a904bd 0x17742f185f91766 0xb4c41181fb0a66 0x19045d984a8873b) (w 0xea42208aa3038e 0xb4c41181fb0a66 0x177a1cfc39b073a 0x120c2be82ed0fd2))) (q (q (w 0xe7c22380dd15b2 0x1e841ff8611073a 0xe6c41182d30a66 0x16241d38866873b) (w 0xaa42f9873915b2 0xe7401b882b0472 0xb4c41181fb0a66 0x190412f41fb8736)) (q (w 0xffc06e83b9088e 0x22d21cdc1fb0a66 0xe762dc81bb0b12 0xea40fd84410775) (w 0x11c474439f8736 0x1204625858905da 0x19142dc839d0376 0xea41ff86110f42))))) (q (q (q (q (w 0x1904299839b0e72 0xdc4154047873e 0x1914433439b808e 0xe6c2cb83ad073b) (w 0xaa454e439f808e 0x8e21d0c533037a 0x14cc52883a11826 0x2d640de8c228473)) (q (w 0x14cc11c83d10b12 0x26cc0de8c188473 0x390c11082391146 0x190412f83bb08fa) (w 0x7ec29980dd0b5a 0xe7c023839b0b2e 0x165c1d3839c83f7 0x11e0fd80470736))) (q (q (w 0x15220fdc51314d1 0x2d4430342398f02 0x14b21cdc8e3129e 0x12ec4f6439d8a02) (w 0x299a1cfc61f0b3e 0x29ec4f6811d0442 0x15e42b08b5b0c3e 0x3741dc8483073e)) (q (w 0x2cfc2cf843f080a 0x88408e83eb190e 0x121c30f89ed14f6 0x19240b2888a873f) (w 0xeb608e8a668743 0x27b41cf8c550c3d 0x9b432d439f94f6 0x27b408e8a7a87a3)))) (q (q (q (w 0xd440118e22880b 0x31c55082210622 0x185c05188470c3e 0x35a2217c9ed080a) (w 0x28c53d8a090482 0x10bc110834d05e2 0x27b4202861f05ee 0x179c0ed8c54886f)) (q (w 0x10bc1798221086e 0x27b430f8a7b05ee 0xd4c59b888a885f 0x2cfc5a484e70a02) (w 0x187c53d80a3108e 0x10bc4f6839f0c2e 0x27b46a8861e873f 0xe7c11083eb06a2))) (q (q (w 0x27b4051861f14f6 0x14242964437880a 0x10ec280843f088f 0x1e143b1888b095a) (w 0x10ac0b1816702d6 0x29ec09f843702ae 0x185c051884713da 0x1d8c210828c8857)) (q (w 0x6447108e6f01c2 0x187c53d8645175a 0x3240a780a3108e 0x10ac3e3891f0092) (w 0x1a070c4050c2e 0x6b413889d501a6 0x28c423889f0ec6 0x444587a502ae)))))) (q (q (q (q (q (w 0x10bc1cf80e100b6 0x32448f814f02ae 0x101430b842b0f8e 0x72c4e78b8481c3) (w 0x128c3f9899909c2 0x38402c83eb043a 0x27b430f8a7b080a 0x6b6324884681c3)) (q (w 0x29ec4f680e10759 0x72e69b884681c3 0x59444581630359 0x27b411080e0835b) (w 0x4a40f240e18c3e 0x128c0e341e59212 0x4a610e812917d2 0x852146c18314e5))) (q (q (w 0x35f466a42158376 0x19fc3548ac105ca 0x5843d7439f8002 0x5863a9876f0e9e) (w 0x427584e9158d 0x10ae29988a2875b 0x134c20984d113a1 0x2fac121442f80ae)) (q (w 0x72a121c7a50a2a 0x72e3d2817102de 0x5440bc805b1bc1 0x55c67e810d108e) (w 0x6b43e3443792a6 0x72e0e58437035b 0x1e943b1835b0f8d 0x34c0b7817902c6)))) (q (q (q (w 0xb6c0878c0086b7 0xe843e3443781a6 0xd6c4238157086e 0x5c469b43a185b6) (w 0xd6c42383a10f4a 0x43c52c435b85b6 0x1924423816f0f4a 0x6120b7c1ad088a)) (q (w 0x1e943b1884700b6 0x222c0b8817b02fa 0xd6c07081ad02de 0x11c69d416f8396) (w 0x294439b85de82f7 0xa7c0e4801d0a66 0x253c47182e105c6 0x34ec66f854286b7))) (q (q (w 0x3743088b928743 0x10fe1388de0886f 0x184421b84410901 0xffc4838e76886f) (w 0x1fa1ffc533086e 0x29c54144378ace 0xa7c2f285de8953 0x12ee24885208957)) (q (w 0x4a2175cd2d05d5 0x145c560804901fe 0xb844b7814289a3 0x7c616181f089a7) (w 0x24f429980351721 0x88407142c38442 0x13a6299801c81c7 0x8c2275c5810a3d))))) (q (q (q (q (w 0x233428b423183a2 0xaec1d6457d8592 0x1bbc304851d1d46 0x19e433b83c111c6) (w 0x2b044b58a91151a 0x21046c7816b017e 0x162645b880f1126 0xbae24e800105d5)) (q (w 0x19422cbc0010d89 0x400145a38002 0x16fe00085ee8007 0x26922e0c0010cad) (w 0x41d245c58002 0x177600086c0874b 0x1b1a2efc0011301 0x434145e58002))) (q (q (w 0x17be000864c8bcf 0x7322f9c0010e61 0x464041cd8002 0x18e60008a968bf3) (w 0x34b2326c00119ad 0x408346518002 0x195e000872a820f 0x395a31dc0010c75)) (q (w 0x41d146678002 0x2e000800a8747 0x1a338c0011d49 0x41ab40078002) (w 0x19d600089d686af 0x126a000c0010125 0x4445234093822e 0x11146438da48937)))) (q (q (q (w 0x4fc52646839b5a 0x45c64540e981d2 0x1b0e0b487988d83 0x149226bc4d717cd) (w 0x59457a4525827e 0xb3e05182ce8d8b 0x2b0214dc4910535 0x1f12363c0bf154e)) (q (w 0x30ba37bc5731286 0x1c4e7158c2102d2 0x137a38ac3a318c5 0x13c4d0472b888a) (w 0x9c4027824c8e63 0x2b3407f88de8e6f 0x1d2e2a5838c8e73 0x22fc3a584e91155))) (q (q (w 0x183c39c8e6f0c7e 0x28c42382ad05ee 0x369a274c82f00ae 0xe3408e8035127a) (w 0x82431f8a47117e 0x7244e289151cde 0x13a448685e9014e 0xd641780570146)) (q (w 0x222c32289551171 0x28c42382ad006a 0x232201ac82f00ae 0xdcc1b889830c82) (w 0xdc624d8a230442 0xc7c4c182351445 0x222c24d8371062a 0x58c0b580270f0a)))))))) (q (q (q (q (q (q (q (w 0x8d60518847027e 0x37c21b8c03500b1 0x13a60a280491966 0x282a044c089105d) (w 0xd24265824b0476 0xab401a8059043a 0x1f1a01ac089105e 0xab40448035060e)) (q (w 0xab41834035905e 0x22427487c68113 0x3fc1c286af0cee 0x244452383530476) (w 0x22605188470432 0xdc210ec2091d11 0x32cc00e424b8666 0x19dc357838704ce))) (q (q (w 0x291c07f8143005a 0x288c053821b06a6 0x28c42382ad05e2 0x22400e424b8496) (w 0xd418b83211306 0xab4199824b05ee 0xdcc08b8d428113 0x260c15680a31446)) (q (w 0xccc01a83170642 0x5201ac0890f8e 0x222c31f88bf1652 0x39bc3b188c31496) (w 0xdc02c88d71aca 0x1e141a882090436 0x7240618353022e 0xd42f482f11446)))) (q (q (q (w 0x211c15680890f8e 0xab44c640358146 0xd411a87c702ae 0x21ac7098c62806b) (w 0x22643587850166 0x1bbc29086430419 0x14544358b9d133e 0x13c1678058846b)) (q (w 0x343211ac8ab046a 0x45c344424b8092 0xb3c03a8058859f 0x21ac11a88470496) (w 0x13c03a42359156 0x92e002820c80eb 0x14544cf86ef0a42 0x287408c8c2a859f))) (q (q (w 0x1245b0805902a2 0x8d41678b9d081a 0x21ac1da854b083e 0x7944a9423585b6) (w 0x16416d854b1856 0x107c0c5884700ea 0x101c10d803886e3 0xe608d8b051206)) (q (w 0x188c38a85150495 0xf841b88039105e 0xed428a87db081a 0x211c03a80590302) (w 0x107c04482350316 0x12a4501403990d6 0x147c12184e71326 0x267c16786e50dde))))) (q (q (q (q (w 0x107c03280390da6 0x8d40c0886b076a 0x1d402c80610112 0x107c11a818b108e) (w 0x1a7a01cc08910d6 0x21ac01c87c7017e 0x341c31f820c8073 0x14dc30f805911e6)) (q (w 0xb3c17a86750dde 0x29c07f86d9133e 0x38bc34f89a9173a 0x14543ed889f0f8e) (w 0xed42a5841f00ca 0x2054051884710d6 0x291430f40758072 0xe440a803514f6))) (q (q (w 0x4640aa403980ea 0x2e7402489530113 0x107c0538039059e 0x1203ac07510d6) (w 0x1d4631820d0072 0x182201cc51510d6 0x18f203ac30308ee 0x1960328c3b02fe)) (q (w 0x21043d7864f0e9d 0x99c1274235907a 0x14bc4fa82648487 0x1472125c21f1c86) (w 0x1b8c4a08471184e 0x1f02167c6af0d6e 0x23a21b8c75d02d2 0x7143e044078a66)))) (q (q (q (w 0x205c0b587ac838b 0x1f1c0b58846881b 0xcb423c80fc88ef 0x9ae20e826a865b) (w 0x29c17244a980ae 0xed4248891689d3 0x193e2478a7c8c7b 0xa2a33ac0d101f5)) (q (w 0x35a2344c77f1c02 0x2e345c2469f843e 0x1a7c1f5811900c2 0x127c5be40619646) (w 0x227c4a082ea893f 0x162175c4ed0fb6 0x99c162842d885a 0x13b624b85de858b))) (q (q (w 0x37ec6108b491ba5 0xdbc610471582ca 0x1c560b28dfb0e2a 0x11140878a130309) (w 0x1e4a0c2c1570662 0x72c4a9861b19fa 0x38438a8171030a 0x72e19989ec830b)) (q (w 0xcc605189d311b1 0x14540c282cd0a1d 0x4340878244830b 0x614617410d830a) (w 0x4340a8802f1d4e 0x2fb4521410d82ae 0x61412242cd8666 0xa242de8cda8e2b)))))) (q (q (q (q (q (w 0xb3445387148e73 0x1e540b6875502ae 0x19240c2829d021a 0x192439c819e821b) (w 0x38a238ac10d030a 0xb1c4458c2f18de 0xe640c283311986 0x190c1988cc306ea)) (q (w 0x336a163c18502ae 0x66c6174331830a 0x2944658419b830a 0x1ce23a5c1cb0e73) (w 0x7dc44587398c2e 0xb1c198819b0406 0x262a0cdc649030a 0xdd401d81350596))) (q (q (w 0xa4c66182038222 0x38fa163c649051e 0x28c2c181e10e96 0x11f416941e1903e) (w 0x78471f800f07fe 0x207c0ef81cb0c86 0xa3c3248cc3058e 0x55c0cd82970526)) (q (w 0x61638a81850146 0x4340c2864901d1 0x614324819e830b 0x12d44a9410d821a) (w 0x69c25880df07f6 0x49407d89ab0262 0xca473a801f01e6 0x434149847b0032)))) (q (q (q (w 0x1fb403e40f382ae 0x4961cc811f01d6 0x4c61ba83771305 0x28c63b89ed1085) (w 0x31dc30b8842830b 0x28c1ba83770262 0x3cc0c2413181e6 0x55c0988399064a)) (q (w 0x249c0454185821a 0x4ec09a846701d6 0x614021801f0226 0x55c0988399021a) (w 0x120422c84d68087 0xf7c5d440eb823e 0x47c07580df01e2 0xb46c18c7681d7))) (q (q (w 0x112c26b81251146 0x3ac05080ef0902 0xe6419288e10656 0x55c086801f0146) (w 0x228a021c04301e6 0x2f1463b86230c86 0x10c1ba83770d96 0x71a021c0f30146)) (q (w 0x10c6f183251712 0x71a021c0f3021a 0x3cc0ab8203051e 0x295c16c40eb8086) (w 0x12cc089812b0566 0xec07b8135027a 0x28c192809f003e 0x55c08680eb038e))))) (q (q (q (q (w 0x3ae021828f01e6 0x3ac1b783751bb5 0x10e0798043051e 0x323c5e9815f1985) (w 0x276c201808a81d7 0x22e01e80df01e2 0xb401887a919b9 0xf601e828f0102)) (q (w 0x2544040c61b01e9 0x4340ab803d01ce 0x4341cc808b01c2 0x2eac0af8157051e) (w 0x434021847b01d6 0x10c583403d8c92 0x2f3c610403d807a 0x1aac0918c168117))) (q (q (w 0x2574480872d0a9e 0xd2414f82df0d4a 0x159c30e87ad0432 0x1f1461a87bd03a2) (w 0x22c02c80e11ba6 0xbdc32387c11756 0xe6419580a30066 0x3ac0ab803d051e)) (q (w 0x1924021810d08f6 0xf41b68c20807b 0x1924651837a8117 0xf6045803d0086) (w 0x10c045c6171755 0x2b7c44140e78c92 0x3be0af8b0681d7 0x10c0778649185d)))) (q (q (q (w 0x111464340ef807a 0x2c1c0af8cdb0102 0x192402180ef1756 0x308201ec0e7007a) (w 0x10c1ac8c2f02be 0xaac4c540438c92 0xf4021836b01c2 0x6f400f89f6807b)) (q (w 0x4340ab809f064a 0x10e324803d1666 0x192401e801f1665 0x1d8c0b487c68103) (w 0x39d4389409f9116 0x120c1e9802103fe 0x4340ab808101f6 0x206324803d1666))) (q (q (w 0x2ccc073cb890e25 0x192401e8043038e 0x192401e871281df 0x116233804481e3) (w 0x3ce0708dd3182e 0x5a46f080450eb5 0x12c4070861901e6 0x2ccc086808101be)) (q (w 0x336a022c649007a 0x8040fa80450e72 0x43459980f11bc6 0x1160778649007a) (w 0x43419480e7038d 0xf432480431666 0x192401e809f008a 0x10e4f18e16807b))))))) (q (q (q (q (q (q (w 0x116639802d1271 0xf6086803d02ae 0x211c3b1817f1115 0x1d640bf88808103) (w 0xffc1d040e7907a 0x1d3c0b6878e81df 0x14d43ec40f19a2e 0x340444040f3894a)) (q (w 0x3de206881e81eb 0x98c13281fd0bf9 0x44e30d84f4821b 0x222a08fcbe30489) (w 0x229c68b412388ee 0x1d3a092c1571276 0x24ec14e816d114e 0x55c01e81250f1e))) (q (q (w 0x4942808922824b 0x1f1a092c1570232 0x714442413195d6 0x4f6220847e826b) (w 0x4da0b6ca711089 0x1ac402c418585aa 0x37fc28083548337 0x5644f6819f92a6)) (q (w 0x254a0d3c03d0296 0x72e0d38125824a 0xa3430e816f0065 0xe5c129808705ce) (w 0x69e01e81a70396 0x1dc6088af900f1 0x270c59e824502ee 0x27b40d380c5007a)))) (q (q (q (w 0x67c0134077824a 0x396203cc077007a 0x3dc08f86270b96 0x1dc4f6802700f2) (w 0xc46ce4077807a 0x1ea4233801b12f2 0x52c0ab81150e56 0x1dc01e85a918d2)) (q (w 0x399430d812280f3 0x38401e8079023f 0x12942d3818480f3 0x117428441258076) (w 0x135a09bc52d026e 0x4de09b85010a0e 0x49409b843b1741 0x584088803b035a))) (q (q (w 0x1dc0ab80d302b2 0x14220acc03d00f2 0x2860ca852d0142 0x20c095802f14cd) (w 0x28429382a30036 0x4dc21d8481018e 0x1dc0ab81110076 0x9a041c079095a)) (q (w 0x56414e808301c2 0x243c2c240a1807a 0x88402c883f175e 0x25f20c2c2090436) (w 0x2c2423f4195807a 0xb0a0cfc3511636 0x1b4c514875f01c2 0x14bc0cf83b10822))))) (q (q (q (q (w 0x1904422819501c6 0x10840268111095a 0x211c0c2873f0e9e 0x1ebc3228159053a) (w 0x1dc050869b00f2 0x20c3b1404d807a 0x1f1c0d68167053a 0x286026803d0262)) (q (w 0x38e2258b5714cd 0x11fc071872b0225 0x28403b83cd1636 0x149c01e8161095a) (w 0x38e03c86450866 0x38c06e83e90225 0x1e429386450866 0x444050803d00ee))) (q (q (w 0x4e429640e380ee 0x58425680e3073a 0x38e03c803d02ae 0x4dc0b1843b182d) (w 0x20c092803b053a 0x1dc0ab811101c6 0x9a01dc079009a 0xf4050803b0c2e)) (q (w 0x9541438e608077 0x5440248abf00b2 0x53c0648033014e 0x5e401d815700ee) (w 0x1340088840809b 0xc401780c5053a 0x292c0a8814f0812 0x1640ab803d022e)))) (q (q (q (w 0x191403b803b157e 0xb34360814e809b 0x55c0438c29018a 0x13403b803b007a) (w 0x39c4461825280f3 0x1dc01d804d00f2 0x229c708403b807a 0x145441f8d3b1cb2)) (q (w 0x229c076403d82ae 0x71a026c15719fa 0xdbc5c4875b08f6 0x1343df80eb02d2) (w 0x18c69d8dff0a2a 0x33f43ce404d807a 0x1df40b281710f7e 0xf601e8dff009a))) (q (q (w 0x218a026c68110c5 0x190c458848f008a 0xccc6ff40458316 0x218c5658d3a80ef) (w 0x54463980a70062 0x209c02281171346 0x1160c5803d00ee 0x1de2d186cd07c9)) (q (w 0xf469d84450951 0x2bc42798c5680f3 0x175c03c80590436 0x191c45680450f7e) (w 0x34ec30f84451bfe 0x4ea026c04d00f3 0xdbc08a834d0052 0x13ec3ce8dff032e)))))) (q (q (q (q (q (w 0xa645984e71a76 0x1b8c5608ac508e1 0x147437d86ef0cfe 0x218c05f803d009a) (w 0x1efc051880d00f2 0x20e0148d3b008a 0x1d6c6e582131d4d 0x28cc36188b30a26)) (q (w 0x3fc02480830a2a 0x1b7421e844d0872 0x145c00687d50006 0x2b0404b861f08e6) (w 0x34ec26486fb0cfe 0x147437786e308e2 0x203405f8029007a 0x218c02287bf0146))) (q (q (w 0x1bec33f841900f2 0x218c05f803d0a3a 0x1efc051880d00f2 0xe0268029008a) (w 0x3600185930ef9 0x22b417086a117dd 0xf400e8647053e 0xc3be88b10612)) (q (w 0x2cc014c0a3101a 0xc3be880d10c6 0x2542022c0a3001a 0x3430f8029014e) (w 0x3ba022c643008a 0x187c014804d814e 0x191c456841d0fce 0x145445884c30612)))) (q (q (q (w 0x1df4051880d007a 0x190c022800d0006 0x1aa417040039a76 0xfdc1d28540801b) (w 0x182c04e809b0796 0x148428e8bb1140a 0x250439680d901b6 0xb84353895d0cde)) (q (w 0xc2400e861f053e 0xa0402c40298942 0x1e61088058808b 0x162041cbe900b1) (w 0xa7c2ea40979a9e 0x26e0e88d4b05ca 0xad204ec3a314f1 0xc446c080150c62))) (q (q (w 0x3661ad86f28143 0x162006c00d0dd5 0x4a402c40db89a2 0x8e41b9854881c7) (w 0x3b6268841881d7 0x253c372807508e1 0x1cc02c407591c6 0x446221856e80e7)) (q (w 0x2a3a089c74100b1 0x1b6c2ef41258872 0x5f461941299642 0x28c13e82148263) (w 0x4e61938d9a826f 0x56626888cd0e81 0x94203dc28100f5 0x2df20b3c1b1035e))))) (q (q (q (q (w 0x1bcc6bf4185821a 0x65e13f8214832b 0x26b20cfc1ab13ed 0x1b8c0dc41a7817e) (w 0x107c3278cc0835b 0x77e4d785168397 0x78629885c10e05 0x6160ee849f0309)) (q (w 0x14cc1ff86ed112d 0x8f42b18b4d0776 0x21720fec53303ba 0x80605380bf07fe) (w 0x34420c2c18500b1 0xa2c3b742038a66 0x105c27b851e8423 0x8e633383568427))) (q (q (w 0x8f6109830b0cb6 0x35fc317863903c5 0x78e37d8733093a 0x9dc05e80b70bdd) (w 0x19fc33880d7186e 0x7f402c81e30d72 0x20b43e688210a96 0x65205bc82f0b76)) (q (w 0xb040d38d8106b6 0x38f441780b70ff6 0x27b44a9846510ba 0x2ee205bc81f105a) (w 0x1af431d83e10db2 0x208409f8dd504e6 0x1c120cac41d0f9a 0xb0442e820101b2)))) (q (q (q (w 0x16410180670ff6 0x2dc414841d032a 0x14cc4a9882d103e 0x49412f406793da) (w 0x3fc08387c3017a 0x11546bf40b78a66 0x238c37785dd161e 0x19e433b841b082e)) (q (w 0x1c4405b814514fe 0xc3416282770cb2 0x9b424780570a96 0x15d415f410784d2) (w 0x1acc2f683bf11c6 0x1c3c392865301ba 0x2dc3e1838512be 0x14cc2a580ff0672))) (q (q (w 0xe1205bc61d0fb6 0x1abc304860b03e2 0x19e433b841b11c6 0x41c05b814514fe) (w 0xcfc3ed826d04d2 0x15c247812d0c3a 0x152c68481fd00b2 0x14cc59585bb00ce)) (q (w 0x27b44a9846510ba 0xb2419c8ac0816f 0xc0c1ad86b30cf2 0x69c68489ad020f) (w 0x254c232885d016e 0x30bc325806713da 0x2de0fe805880cf 0xbb45288a0d0aa9))))))))) (q (q (q (q (q (q (q (q (w 0x49629983ff08b6 0x309203ac0bf00e9 0x656322806780ce 0x13f437e83ab04bd) (w 0x65456881e38a66 0x14cc4a98067024a 0x110c203412593da 0xb241ad86b2832b)) (q (w 0xd7c2438ab883fb 0x7f418d819d0a5a 0xb04288874d0a12 0x67641688290ff6) (w 0xc6c4d6830303f9 0x41c58641fd9a12 0x78c0ce8d0903fa 0x654322825f0872))) (q (q (w 0x14cc421885d034e 0x19c4a989ed024a 0x18740914067984a 0x3de033813f01ee) (w 0x2c1c083c5011649 0x254c033815d01ee 0x35fc6a24067984a 0x14f429f8a9281ef)) (q (w 0x179424b8356824b 0x51a0aec213093a 0x150c42e419d8176 0x6bc46787d6834f) (w 0x13fc04a859a83fb 0x19c6ff420189fa 0x91612d80588407 0x222a12ac0390ec5)))) (q (q (q (w 0x1bbc6bf425b8c8a 0x1074336858c84bf 0xe3412d4263891e 0x192a13ec8bf04b7) (w 0x9f43d28dff020e 0x20bc08189530406 0x29c05f81a6820f 0x26b41818a19034f)) (q (w 0xcf419c8107117e 0x27b407f8953105e 0xa061548df2820f 0xa1e189833509a5) (w 0x17426084c51075 0x14a429380c707d6 0x11141aa8b71012a 0xa362978cb4812b))) (q (q (w 0x25442e83b51592 0x28a44e38d271c56 0x37fc0a286790cf6 0x29c1408784851f) (w 0x1c3433f814314c6 0x376c42e83b50496 0x38bc6ab8d5d012a 0x164325828f0092)) (q (w 0x96c45c8c511262 0x20bc45588bf1bfe 0x41c4f68203027e 0x2fc11f409592a6) (w 0x2a2427383548497 0x8fc5f788a484b7 0x2a3442e428f891e 0x3744421829f0606))))) (q (q (q (q (w 0xa4e29a8dc3003a 0xd6437d86b90df1 0x287c27385050a3a 0x12b406f888b07ce) (w 0x21743c28951090e 0xa1c05380bf015a 0x20bc45f88150606 0x41c4a980950526)) (q (w 0xe4c04ac9ed0406 0xa1e1c68c2e820f 0x165c36f4293905a 0x271c239877916be) (w 0x19e433d86e51452 0xa5e41285671042 0x38ac6ab85b90d3d 0xa5c0a38cc10092))) (q (q (w 0x186441686451b22 0x2eb40a9885d1b66 0x49a151cdcb01fe 0x197433c83e10dca) (w 0x20941518059186e 0x3fc0a9885d1b66 0xa343bc41279b96 0x104c2e28b00851b)) (q (w 0x1c2c1f9867f1296 0x36442b3828d0e1a 0x20943e684c90c8a 0x3fc0a9885d1b66) (w 0x104c1f780768547 0x9cc66c4077973a 0x16403b86d90ce2 0x23c0a080bd0546)))) (q (q (q (w 0x21746d98293024e 0x208426480ff02a6 0x372c412882d0f9a 0xe3441640778c32) (w 0xc6c6af8312811f 0xf3c28080a7018e 0x23c617835515ae 0x41c03b8dcb088a)) (q (w 0x23e10189ed012a 0x50c32282971b21 0xa3205ecdb30c32 0x18d421a41278c8a) (w 0x1643228d9119ce 0x28a44e386af024e 0x209433c867b0cee 0x355c71c41279b96))) (q (q (w 0x395471580590502 0x49c0a288fb0092 0xa4c05e80a7197e 0x1dc047885d1b66) (w 0x254101882d1b96 0x187409f810713da 0xfac29a4077812a 0x41c10188430f52)) (q (w 0x23e07f807713da 0x36045ec863106b9 0x20b440f8e3d017b 0xd7c375412790ba) (w 0x137c21c8db308ea 0x1b820a0c0bf0a02 0x36cc0ea844f0bf2 0x1abc375895d19aa)))))) (q (q (q (q (q (w 0x1e3416481010016 0x2fc09381410636 0x25407f808f10ba 0x1f344f681070992) (w 0x1fec1018825105a 0xc6a005c0770582 0x2c16083130b96 0x1dc4f688430a6a)) (q (w 0x1e32047c203020e 0xf9c38b8a1f0a0a 0x121c25680df103e 0x29c05689510eda) (w 0x80c4218535011e 0x1fec083809513da 0x3702047c0770582 0x19e431888e30c8a))) (q (q (w 0x49c05f8ac10626 0xb04005808f10ba 0x80c03b80950ff6 0x71a005c0950c3a) (w 0xbc417982a903ae 0x2e0058c2480ef 0x23e24783a31521 0x2562228a310a89)) (q (w 0x10e41ce89dd09b9 0x14042398475090e 0x2c0b58cb0820f 0x2c946ff41278406) (w 0x49c4f680270a02 0x2e005813f12a6 0x1c6438d800115f5 0x2c6124127891e)))) (q (q (q (w 0xbfc13c83888017 0x14e029819c8283 0x1bec33f8d13028d 0x2a0a9c6ef133e) (w 0x12bc2cd419d800a 0x33420eac3a70752 0x27b4077420387c2 0x9e605380bf10ba)) (q (w 0xa066ff85331969 0xb92146c0031c7d 0x2f6a149c2510676 0x14cc42182930392) (w 0x1640518627051a 0x210c2998dfe8527 0x2fc438242978146 0x20b440f829710ba))) (q (q (w 0x253c34a86ef0526 0x15c33c867b0cee 0x19241408059186e 0x190c13c895313da) (w 0x184213cc0a3135a 0xf444142818cd2 0xa36313828c807b 0x1bac33186a90525)) (q (w 0x8343ec8439174e 0xcc05f813f1caa 0x9e401d885d0146 0x1874002805913da) (w 0x27b41468533032a 0x390a149c9530146 0x27b4149828d0a66 0x65459580dc8527))))) (q (q (q (q (w 0xfac5c741958a66 0x37fc2998a0d0a66 0xec45bf429793da 0x2fc14b881d085e) (w 0xec42e80a30066 0x14cc02c82790526 0xa5e32389ed1bfe 0x1d3414b82890639)) (q (w 0x9e4149881f02d2 0xc44141698c92 0x9e611f88b68007 0x4fc2a1801f160d) (w 0xf846228a8a803f 0x2174002820d1596 0x2fc45c80ff02d2 0x254c07f801f10ba))) (q (q (w 0x7e081861d0c46 0x26b2081c1691961 0x7e0518103003e 0x153456e8a2b0e15) (w 0x313c65383b101be 0x29c0568951090a 0x40e0028e07088a 0x19dc09fc6ef04b5)) (q (w 0x364462881030286 0x28c421852f05d2 0x17ca144c00502d2 0xecc5f78b1d08a6) (w 0x226c07b841d076a 0x21742c581691152 0x5a442e8005051e 0xa3c13c88a4851f)))) (q (q (q (w 0x19dc37289470dde 0x2fc56086790cf6 0x140b4828910ba 0x9e60b48cb112a6) (w 0x204c42e86bb011d 0x1f2c4028803029a 0x187400f82791016 0x28c31180050c52)) (q (w 0x78200fc28d02d2 0x14703408f836a 0x182c17e86ce836b 0x251c396822f165e) (w 0x1b8c2e18adb07f2 0x49c20e8a930dce 0xba42478db308e6 0x36443ed8c51025a))) (q (q (w 0x217405f858b036a 0x1405180330076 0x49e0b48cb102d2 0xa3431186290c3a) (w 0x195a00fc647003e 0x14417282e3056e 0x14bc08141b583a2 0x21744f689531086)) (q (w 0x207c05187fb017e 0x5a441288290ace 0x40e00f8005105a 0x271c2a782490b85) (w 0x1bd4297826b1196 0x96c42184450dde 0x159c40f80a312a6 0x144168169104a))))))) (q (q (q (q (q (q (w 0x38f45fd41e1803e 0x40c4f681e110ba 0x2094414881f00be 0x37fc00f800502d2) (w 0x50c0da81468207 0x49a0f0c67f0d52 0x1c1c47a862d099a 0x271c4a3872d1526)) (q (w 0xed437386e315b6 0x20a42b3805f047e 0x38f44168169104a 0xec42e80bf000a) (w 0x40c4f680a30ff6 0x191c6ff801f103e 0x327c43b401f8c92 0xfc202fc87310f6))) (q (q (w 0x107454483b5024a 0x393a081c48d0912 0x283472741258232 0x4641f58448824f) (w 0x8be00f8c2082d3 0x92637586a90461 0x213cc4450c49 0x1d24377862d0fb6)) (q (w 0x217424787050e02 0x159c6978ca704f2 0x364417484c9083a 0x8bc4f689531c0e) (w 0x49a000c6431962 0x8bc4f680010a66 0x28c4d68dff0c8e 0x49e05189ac8003)))) (q (q (q (w 0x13c13a81d1049d 0x9d63cf87450f36 0x329a04ec3b50139 0x9e61748e0716aa) (w 0x364413c84251c55 0x4117818b031e 0x148405980d884f3 0x1284184841f10ba)) (q (w 0x381c6538e2b1086 0x14cc0c5818f12a6 0x40518279186a 0x30bc321801f13da) (w 0x2cc01440019bfe 0x63238000803f 0x1dfa06cc65500b1 0x1620c7c2310ace))) (q (q (w 0x87c02c41d783ae 0x97612e8058843f 0x162132c26500b1 0x77402c421b8436) (w 0x9e6141805883bb 0x16212cc25900b1 0x76402c405d80ba 0xa0e142805883b3)) (q (w 0x2a7213fc27f00b1 0x91c0d14285848e 0xa264cc80588347 0x2dfa146c88700b1) (w 0x13cc02c428f848e 0xa5e59380588527 0x162151cbcd00b1 0x2f9402c42a99792))))) (q (q (q (q (w 0xade48480588567 0x2af215fc92f00b1 0x32ac02c42c1848e 0xb1e7068058858b) (w 0x162165c3c900b1 0x390c02c42cd9536 0xb562a3805885a7 0x16216cc5bd00b1)) (q (w 0x305402c42e7932e 0xbf6571805885e3 0x162185c7f300b1 0x178402c43138996) (w 0x2360468058863b 0x162192c8fd00b1 0x326402c43279312 0xcc631080588657))) (q (q (w 0x16219cc5fb00b1 0x22bc02c433d9252 0x91e1238aae867f 0x162049c09300b1) (w 0x341c02c434998a6 0xd7e657805886af 0x162130c26100b1 0x19ac02c415b82b6)) (q (w 0xdb622b805886d7 0x16203dc07b00b1 0x287402c4375955a 0xdee65a805886ef) (w 0x162075c0eb00b1 0x85402c41e583ca 0x1860308058842b 0x162086c10d00b1)))) (q (q (q (w 0x4dc02c43939942 0x5660ac8058826f 0x16203bc07700b1 0xec42e4059832e) (w 0xe660ab80d8832f 0xe866c884bf1c55 0x8bc0008157114d 0xe8c1d083988747)) (q (w 0xba41178001032e 0x30021ccc64712a6 0x4921d0c03b02ae 0x55c6ff89ed0a66) (w 0x254c000822f0732 0x3082000c649024e 0x1aca092c0010016 0x2cec3aa41279482))) (q (q (w 0x2594344422f8b02 0x30920c7c8a5031e 0x206c05e43998002 0x281a1d1c30310ba) (w 0x257446582e3139a 0xd941e843a583a2 0xb241c480d702ba 0xddc1d286af0dde)) (q (w 0xe8c42184450a5e 0x49416d87cd105e 0x4b44f683990606 0x38aa06bc95305d2) (w 0xb244ea831b1186 0x111429783a50d5e 0xc0c16d80011086 0x4a21b2c95313da)))))) (q (q (q (q (q (w 0x257c35784550dc6 0x4a618182c906ba 0xcdc0c1826f11a1 0x106c094831b066a) (w 0x311404e8e2b082e 0xd9442e820d0072 0x18743ed837703a2 0xba44a984c901ae)) (q (w 0xb6c00089ed025a 0xe66178399024a 0xc0c17180a71821 0x114435f843c813b) (w 0x11bc30485310172 0x1ba43968d4b08e6 0x1a94353895d1202 0x13246d9809d01af))) (q (q (w 0x254c1ac8e2b03a2 0x5fc1bb89ed05d2 0x123c1cc830302ee 0x65c092858b05b6) (w 0xe67038c2f0072 0x84204ec18d01b1 0x12544f4412997be 0x9ec38e412d8516)) (q (w 0x2094414874d0ace 0x20a40478c9e82ef 0xb8c19d80090122 0x7444858a5d049e) (w 0x1abc465895d11da 0x4b2004c3030712 0x14a41aa412d876a 0x329c096885d01b2)))) (q (q (q (w 0x27b46c8809d0ace 0x19141cc830312a6 0x36441398008813b 0x274322839913da) (w 0x49401c858b05d2 0x55c06c89528013 0x247204ec1250012 0x32e471580a70092)) (q (w 0x159c6d984bf09f2 0x36440e8830304e6 0x49401c82e90732 0x191404e8009032e) (w 0x2f4a004ce070072 0x2201cc13916d2 0x3342344009800a 0x2762f88443096e))) (q (q (w 0x3363d281730ec5 0xffa09cc189019d 0xa3a0bfc533048e 0x29c23982118762) (w 0x9be29982d2848f 0x217424781eb1b21 0x5fc1cc8303185e 0x244f682db04de)) (q (w 0xabc215427b9c0e 0x6542bc8285037a 0x254c0cac26f0a66 0x244f6827b055f) (w 0x78c591427b85b6 0x9ec0cac047032a 0x19c61a826f02fe 0x27b416d80090002))))) (q (q (q (q (w 0xb7c255860882ff 0x1bec37986a911c6 0x7242b28a5083c7 0x29440fc828484f7) (w 0x71a102c533040a 0x3ec03589e103ee 0x91c4b282e280d7 0xb6c0e4806b014e)) (q (w 0x36a44b6824683ef 0x29445ac856501f6 0x5f4247839703ee 0x8140cb81570a66) (w 0xa04617830305b6 0x9bc1cc817f0076 0x381c00489ed0002 0xb6c00489ed055e))) (q (q (w 0x30d40bf803b032a 0xb6c000806713da 0xf12004c0050012 0x4645c740678b4a) (w 0x1644207417f87d6 0x1cdc555804f0842 0x48c1b687a4832b 0x1d8c6158e9a83ef)) (q (w 0x5cc3ce42058f8e 0x5e43c242478eb6 0xdb406641798ec6 0x260048dfe84df) (w 0x3652140c0c316ed 0x1f7c04342858216 0x4002864a855f 0xc6e4a0825a85b7)))) (q (q (q (w 0x4a0cec19d1841 0x2bbc0c243358012 0xcde08c892c830b 0x20b441287890e99) (w 0x676000819c8677 0xc6600080610631 0x209a1aac11906bd 0xd660ce80611b9a)) (q (w 0x320c693865f1701 0x189c1a2843118ba 0x61c06c43458002 0xc641a2835886bb) (w 0x674030835d06aa 0x184713431985b6 0xb6c320819d0632 0xcd619a819c8633))) (q (q (w 0x254a1a2c1870691 0x13c14043198632 0x5dc3a687231abe 0x674414882d0676) (w 0x418c8409066a 0x254404a80f282ef 0x1382064c4450192 0x14040878a870062)) (q (w 0x349c3b140f3830e 0x267c4e384db0ace 0x339a0c3c6af0d6a 0xc6430e8187136a) (w 0x21741cc8177054e 0x27b406a80f30192 0x22e416d819d066a 0xe6406a81770c3a)))))))) (q (q (q (q (q (q (w 0xb6c320819d05b6 0x30d46e240c992a6 0x5de000800b142a 0xb6c299817f008d) (w 0x5dc4f68dff0192 0x32616d86410192 0x1d3c41f8727108d 0xaba0bbc001102e)) (q (w 0x55c000805b1186 0x240648033024a 0x94c0858e1882ff 0x32401980011852) (w 0x4940bf810b8012 0xa143148e5a830f 0x16c52588c30fbe 0x324019815701aa))) (q (q (w 0x4940c383990012 0x49403089528503 0x91c30c826e80c3 0x1841a283991a2e) (w 0xa040c380c9024a 0x36cc21b8e0680c3 0x1f7c02482e91c56 0x240198157032e)) (q (w 0x345c079895284df 0xa0420480c904de 0x61c03083990002 0xb43ef4061824a) (w 0x3544f68046830f 0x2464092806102fe 0x356092817f01aa 0x42e06a810b0249)))) (q (q (q (w 0xd1468b80c30309 0x61c62c406980d2 0xcc092810b02ae 0x11a0bfc0c90012) (w 0x3c40bb818581e6 0x3c606480010ede 0x345c0bc81851b95 0x1a40bf89ed01e2)) (q (w 0x49403080d50216 0x18600480c90066 0x1f040ab88a71a39 0x1a606480010016) (w 0x5cc3cf80e51a39 0x1a46d1875d0186 0x400587c11082 0x18400480c90066))) (q (q (w 0x19044424005800a 0x1914002400b838a 0x1a6109823880c3 0x94a064c0c3066d) (w 0x408c80611c32 0x67400480331186 0xcd41438e0680c3 0x37fa06ac0050c8a)) (q (w 0x35419a8005016e 0x9c403240b793da 0xc4405088c31c56 0xe646178ca71c0e) (w 0x43c70c885f016e 0x27b419a81bf10ba 0xfac4814065833a 0x37fc2998b2b141a))))) (q (q (q (q (w 0x1406a89ed00ca 0x196002864512a6 0x324043406180c2 0x67400080611852) (w 0x191400480650066 0x22aa000c953000a 0x18fc000400984aa 0x161998001800a)) (q (w 0x1f046c7815910c9 0x41bf880f0d06 0x19662a800080c3 0x205bc15f07d9) (w 0x2dc00040c98ae2 0x3561468000816f 0x2078c2ab0001 0x884000410b8432))) (q (q (w 0x46608e8000821f 0x208ac1150001 0x45c000411b8236 0x4761a38000822f) (w 0x2092c36f0001 0xd3c0004159869a 0x5ce1a5800082bf 0x83a0bbc3510001)) (q (w 0x141524179800a 0x616156800082ff 0x203cc0790001 0x85c00041878436) (w 0x6fe1b98000833b 0x24da0e2c6650001 0x2cfc000420f800a 0x85e5a480008427)))) (q (q (q (w 0x20d1c1a30001 0x2e4400042198512 0x88657880008437 0x211ccbf50001) (w 0x145f6425597f2 0xa06151800084df 0x2142ca490001 0x20c0004287856e)) (q (w 0xa2660780008107 0x2146c8990001 0x321c00042a38a46 0xa9e45e8000854b) (w 0x2155c8c10001 0x14ac00042ad8bd2 0xade0028d0a855f 0x216dcca30001))) (q (q (w 0x183c00042e99222 0xb1616280008633 0x422199c00506d1 0xb9c0004109800a) (w 0xcd673a800085cf 0x219bce710001 0x3214000433b99fa 0xd1e5a38000868b)) (q (w 0x21a4ca470001 0xc1c000430b8616 0xc4e1898000860f 0x21a5ca030001) (w 0x2c14000431d863a 0xd3e2fb8000869b 0x21a8cea70001 0x23400043558dae)))))) (q (q (q (q (q (w 0xd665298000811b 0x21aec3c30001 0x236c000435f8716 0x8e011800086cb) (w 0x2198c3310001 0x288c00042f585ea 0x216042800086d3 0x21b6ca3b0001)) (q (w 0x29bc000436f9bfa 0xe2e4aa800086e7 0x2089c1130001 0xcfc0004237846e) (w 0xe662ca8000867f 0x21d1c5a10001 0x24c00043a98ad6 0xd5e1ab80008127))) (q (q (w 0x21d5cc6f0001 0xd0c00043bf94ca 0x98613080008687 0x20adc15b0001) (w 0xdac00043c38946 0xf265e3800086d7 0x10021e5c6c10001 0x1ec00043cf800a)) (q (w 0xdd61ba800080f7 0x21e8c43b0001 0x1c4000432f865e 0x46008800080e3) (w 0x2039c0730001 0x126c00040eb81d6 0x7960f2800087bf 0xe7a071c0e30001)))) (q (q (q (w 0x36c000439f800a 0xb0e161800081b7 0x201ac0350001 0x3b400043e58d06) (w 0x3b600281b48003 0x7820dac0051d59 0x139c1a24005800a 0x19430f41e187c2)) (q (w 0x1864181884687cf 0x123c0d686ee87d3 0x252433941ad8e0a 0x6b62c081ad1152) (w 0x1a8c247826312d5 0x369466d8dd31c0a 0x912131c85d120a 0xf4c19642458092))) (q (q (w 0x6fc097883b038e 0x26ac0fd83af01ba 0x150c3958a330196 0x44408c844502b2) (w 0x19429a88570e5e 0xb92196c18707ce 0x19fc05f8517048a 0x1cf410742458d52)) (q (w 0xd4c1338b4b070e 0x83e14f86b9048a 0x1bac46289d908e9 0x2fc0ac820f0db2) (w 0x251c69084dc841f 0x2d3c33d843909ce 0x83c07f8ac10d8e 0x1a8c20e80bf0c86))))) (q (q (q (q (w 0x369466d8dd3003a 0xcb442e8263120a 0x2eaa107c065030e 0x98e01e80c90c32) (w 0x52c090861903ed 0xf9c0c38263004e 0x7de1078065007a 0x83e30f81850039)) (q (w 0xd920fbc06503ee 0x22a20ebc32103ae 0x25ec24787c512ee 0x374a0dcc85d0372) (w 0x1bac33f89050a2e 0xf54035877684c7 0x17240978ea10372 0x144c32386f704c6))) (q (q (w 0x139c576839101ba 0x88427084390886 0xb2c018885d01a2 0x7e40ad83530092) (w 0xaa4140896705fa 0x3c419c81c704ba 0x61c03283e7003a 0x16a2035c1f700f6)) (q (w 0x191c0a58c6905aa 0x222a035c1f700d6 0x18fc0fb407b8012 0x14dc1bd406b80d6) (w 0x83c08c821f0692 0x2c1a035c06b0373 0x1ac53d41f786a2 0x18603088408503)))) (q (q (q (w 0xb56035821f1a75 0x1c2c16c894109d5 0x97429781c90a9e 0x36b46f383570ace) (w 0xd441498beb1a76 0xb541e1815b00d6 0x7dc32542938c96 0x337416a8293016e)) (q (w 0x9e415440b780d6 0x87c1d1813718ee 0xa0405b864b141a 0x35205bc06b1a76) (w 0x34143774137941a 0x133c071851f0092 0x7de20e80ff09aa 0x2dc426680a7169d))) (q (w 0xc4c02485db0e76 0xb40f2427981c6 0x10740fb827903cb 0x7de1f2835710fa) (w 0xd4c53b805d1bc1 0x7941f280e30616 0x29ec3218d3d03ee 0xfbc0b700d6))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,86446866464004035779485718),(1,128657894416490),(2,1072090532207275337998464704534),(3,794787731945589051136841809937),(4,8486466123399810523168),(5,9187559518181646008353),(6,1544765462205054998),(7,9150643533480057020530),(8,864778549227036736),(9,12215115830),(10,4464548965583463874585),(11,131956429430928),(14,1917106),(15,4746383458970722491789617708376089),(17,136901480046743),(19,864778000343646241),(20,4746383458970722347661785047441430),(25,12214255649),(26,12281938034),(28,41376602795179631681776243646213005342),(29,1761313),(30,128657893703713),(31,1286299),(32,931005871208527255603281461304),(33,747788327764030722479936454703),(34,132503030833198),(35,1058472921126355058),(37,120407194804369),(38,127008022347799),(41,1288059732145463303),(44,8671005642624953622574),(46,9731956782),(47,886440030384621486984829550630),(48,41210936229527122079716471863054286880),(49,1917109),(50,15772467419),(51,61149295034321960945753504327458455586),(52,123323420671525002856890393),(53,1035951074295660590),(54,9150449855604658192552),(55,15704719384),(56,1058466873409642653),(57,1080993118688264238),(58,1042382087327481035551121268767),(59,6789226072424991047726),(60,11611234350),(61,8486511197880333598752),(62,106115288629401),(63,4169432573505733533710),(64,1008911879311949857),(65,95118091730990),(66,15033655389),(67,1008911880117485601),(68,120407194779790),(69,1008893188419510305),(70,131953677172782),(71,513468638280433670),(73,1302574),(74,71032878418063697518968946),(75,1121523314097201198),(76,136355885326525),(77,886458763679773548573985464342),(78,75263712904279538611200114),(79,1008893187614277665),(80,309521583406453126157295681561),(81,1581239),(84,1400676114867347478),(91,9150666050929377394734),(94,2535600811265664009480567834206240),(100,120409476645021),(102,702640715029028897),(106,100065893834798),(107,3467930593980750763121010901399480620403843119),(108,120407261962286),(109,86446866464004036719018015),(110,14228750536),(111,119311441690777),(112,1761395),(113,129202952192046),(114,986375740105891990),(115,8486511185785705512993),(116,1008893188419813409),(117,8375578500523533156398),(118,6287829258592844106737360927113231),(119,127008022642802),(120,12148170866),(121,123709756268701),(122,8486511185786645037089),(123,106394622792065170369339424),(124,4868347812305910135883642096189487),(129,500954136914040568625366293156229422964768),(130,3579078221848289452046),(131,6937411096405271666903026296733718),(132,4206263018957299744795),(133,15772000427),(134,833264898251276334),(135,1925291),(136,1121520566727778418),(137,11806974588824431476768),(138,14698127515),(139,1302683),(140,1794203),(141,14698143899),(142,12013887643),(143,1008926176184614945),(145,1008911880251473953),(146,12953559197),(147,794794079433583558814008270886),(148,6937153601551558143637048504352823),(149,121510666362994),(150,36573843430028458255114265),(152,864744460876259353),(154,8855446067260836151329),(155,1058470169460760622),(156,7896026207201227104401),(158,972895731307823218),(159,1020133624843697946865307492384),(160,11806425149669825126432),(164,16624574865262352122691598),(165,1008911880251703329),(166,986406528108871734),(169,106695673542748769691623438),(172,12617859226),(173,9150620981943056924718),(174,123323420671536547930841120),(175,103366039781530),(176,864778000075456545),(179,166029410197518),(180,1058466323317907571),(182,9150449838560012861473),(183,68173412179993),(185,12617924762),(187,11946770586),(188,163834346438699),(189,127008694288498),(191,1378164161628233746),(194,12282388594),(195,1400878),(199,4868347803238117938556428720988207),(201,9150598470542459920441),(202,911224825362320089968539983889),(203,704545),(205,132502560841774),(206,1417387),(207,37222278560234260733345524105107112080),(209,8486331036854419079215),(210,1121530463204868153),(211,8080367521303252688919),(212,309519165923789312968807014432),(214,22655951781149818549869243665967813703431325220895),(217,247723820377620494),(218,282280554353289553171869614098),(219,309519165554813896897805541390),(220,126458535534638),(223,12684992669),(224,15705260215),(225,36573843362474465589395478),(226,91582698169463164836765710),(227,12081004712),(229,36573585103523594035707921),(230,31133529438104465258635282),(231,13208413748962376736809),(233,11031603344631304355874),(234,9187519000632232583282),(235,136901479964718),(236,127004935774254),(238,127005875298350),(239,26296202859673312393682958),(240,120407060095051),(241,874053976508912225204654497830),(242,1058472368484343854),(245,34155733468816078933450784),(246,86743637538542289527496718),(247,1294366),(248,2373319253934111589751169952874530),(249,297137347494716231541116469282),(251,326710122981985977792568351089134764556319),(253,8265127749902600339612),(254,11142914320168420458531),(256,8523409193480704680050),(257,1504313880669970463),(258,579421830672546679756461178906),(259,8892371075658583056529),(262,1117015867252506713),(263,1917111),(264,1040455770950918191),(265,15772385499),(266,8671005642625155178542),(267,15772123293),(268,129758144315438),(269,1080993118353178778),(270,6308998163284021731350),(271,15771983918),(272,14698561738),(276,127006882013353),(278,11474419802734741610528),(279,4868332945539499690824945931583520),(280,93696215596118192817561625),(281,123709622419609),(282,827016490278177953289029214272),(283,100616924930162),(284,120409141100703),(286,479138343840596636246881671159805177495577),(287,12618117938603604238358),(289,1360184397399375886),(290,8782719164657559062241960068907039),(291,8633778867209891225633),(292,103669853607938883508887577),(293,103367622153040725920899103),(297,1008911879848984609),(298,12617777311),(299,12322934004627232448526),(300,94019452526638),(301,871580820129452313877412585504),(302,96768433111086),(303,15200662105624071036960),(304,1117021910539894830),(305,103674022927922947239968782),(306,93469629595694),(309,66196436765371991681392654),(311,123155973890144),(314,747788327763751478406345515036),(315,117269494144196338226946082),(317,1058472913676345383),(318,1117025214175567996),(319,97318390079534),(320,1035951070201667630),(321,97318121644078),(322,106114483306650),(323,129203757498414),(324,120960977617053),(325,12618117929805699014681),(326,1117016964818460786),(327,1040455772025569327),(331,1040428282355720238),(332,8264825971336050040848),(333,3800466176179932749849),(334,14429650968),(337,824252201572737178),(338,15772377298),(339,134155586691186),(340,96768433020974),(341,103366375325810),(342,101167352037490),(343,12953559208),(344,100067639189619),(345,101716235460654),(346,36574286124867380379582496),(347,91284894117780385517895718),(351,129758144102446),(352,8486331036855090610223),(353,131957167808626),(354,1022418831782789166),(355,74962256293718160435380270),(356,11806461178467179749408),(357,986406527706218542),(358,132506922999854),(359,794823699591872109683300106262),(360,1916979),(361,15772434478),(365,1008912432087941150),(366,74962071826273027373998194),(371,10671538222),(372,1058449278807416946),(373,8701453330775956303810168661205015),(375,986375740105891982),(376,1121523315976249390),(378,100615649935474),(387,15772041375),(389,129205233991726),(391,66196436950019579624816654),(393,129204562903086),(396,124257230577778),(397,1062223586179400876211877716000),(398,12080898094),(402,8486322025807008301102),(403,1085494515199189038),(405,1040432681274720302),(407,14429708334),(408,8892154900677513232430),(409,307039355139001662269479469084),(410,869291496448434329),(411,118208171581593),(412,132503232192558),(413,12953313437),(414,1040455770146414638),(415,1058446529088340014),(416,34155733405747540530479118),(417,1017933376915955826),(418,120960977551517),(419,15772434634),(420,100616723710066),(421,120960977617055),(422,120960977551519),(423,12684951709),(426,106114818744474),(427,131957167767598),(428,103366375194738),(429,127247965455200005283831830),(430,15772123295),(431,120410617757855),(432,9150296712868308394014),(434,136901547188390),(436,12617965682),(437,136349039394862),(438,132506923581613),(439,100617461899414),(440,8855148803294063501345),(441,120409141166239),(442,12617728046),(443,1058472368484376622),(444,106393737249296278226206736),(448,8670956108524597166144),(453,53801368229771473083162638),(454,126456119107681),(457,1040437628204556334),(458,12987070831176628568093),(459,1008911879848075288),(460,106115020046450),(461,127243907144476693860114454),(462,8302021240248908120221),(463,8782565635006296249892509514383366),(464,819742553691848737),(466,1022603459960624828984276213807),(468,129207314604146),(469,120409476710557),(470,2515308503280075556285756197109812),(471,136903762043084),(473,436896997509955606),(475,100957333674372041076719688),(479,136904835522726),(481,12148097178),(482,61146921975065661993044060364001869858),(484,120408470012063),(485,105563518935073),(487,163834548273195),(488,123709756686493),(492,123705662242846),(493,66800678634040638034854036),(494,537303760446339025694892982352),(495,100616723734642),(497,4868357728522675850199276651282458),(498,131955824672880),(500,864757656089731127),(506,12322825909438941159438),(511,1058472920454709362),(514,1269875),(516,1080969473349263407),(529,36573843403009611417452576),(531,309519165923789312967666040849),(532,132505379938449),(534,127005875372078),(543,981863887966445615),(545,120410819158130),(546,120410953375858),(547,8302025743848803926161),(557,1017933926738837618),(559,16926990828142991851642902),(560,9150593953747551846433),(561,455616342022563348727372882056),(566,594280740356571452454466150447),(572,136903761952921),(573,869298093518168209),(588,5030631862445970836595770831593519),(590,1585333595798052896),(595,1121522765482598514),(596,66196436765371992688033823),(604,31435871731103500308176927),(605,12986944724889504055321),(606,4665404862538723675837768451358734),(607,4169428079252425007121),(611,106394622693016218626695200),(620,36573806464460724954718233),(625,16711123008),(628,1396198901304148006),(630,117270269065098162682298440),(632,123159933321309),(636,299615645461810701747874029590),(641,1035914782559297551),(644,123709286916241),(645,39881505067943283270760265088156033046),(646,8855256894083166822423),(647,14630977560),(651,10551929453568162258958),(652,121510599155912),(653,8264961083723387428887),(658,819738698756382743),(664,194621209395299),(665,129208120270962),(666,15705358563),(667,15436898419),(668,15705333875),(669,67707852753721205614714937),(673,986406526230118514),(682,1049459124130234482),(684,3837386685927330725902),(686,1080990919330308294),(692,9150296712869919252510),(697,9150449851754554531870),(699,36572404390318332344320032),(702,299607786041985620508739362830),(704,131956428898385),(707,9150634525731381903510),(708,2765619107595204950145381918234197714673066010),(710,4169401058205423108110),(711,86744597003439445391958033),(718,1080993118353334442),(724,1008911880251637793),(725,995413728706117746),(728,1117019166056308833),(729,11812429870),(730,131957302050988),(731,4422040710329475402731867395538966),(732,131957301805228),(735,222653386473478),(736,224852409729030),(738,123623216985037856403873806),(739,1085494518957351078),(744,1121520566459342962),(748,134705409581170),(749,124808731189362),(753,124258908258418),(754,1837523629186318408),(755,1769969634775760968),(760,136905641074802),(762,9150449851753615007760),(768,963870386419859479),(769,1020099166546597742856454406176),(774,968391028141899890),(776,1058472920589369458),(783,1917043),(789,26296202859679910470090783),(793,1364706691409035286),(797,8782530966035846037480816169443342),(798,31133418915257762749554702),(806,411077715827796721407849408258558233034758),(808,1751930493898842135),(809,14315123789751604543522),(813,15089887040847405711394),(816,3514655),(817,3547439),(824,1072086299564922611997169942559),(826,534854781291855223646099546248),(827,3383583),(830,9150593972441799458873),(831,3547423),(834,128658296512614),(835,107295856132375647535620130),(837,3186987),(839,16624574865262902214049809),(840,10551974489564368805902),(842,3481903),(844,72542633375177580191539238),(849,128658296201287),(852,3547447),(854,12885844032),(860,3547457),(866,3579060207450853728281),(872,36574175471417937675730958),(874,2941281),(881,3383639),(882,3449175),(884,3514711),(888,968361341327909006),(895,1116992773347090489),(898,12987052816778589241376),(899,12322934004627232448586),(900,1400676665629884454),(907,4612122915974116999197),(911,8486367044206531452959),(912,1288055334031802390),(916,2271889873847502041422045460684834),(917,990912328974418034),(919,1117016967100424306),(920,29319698112940385641955345),(922,118211594469399),(923,1360122824748253201),(943,886437612163876186140134916160),(948,34155991763780352531103776),(953,963870386016215063),(963,36574175471427285001044000),(976,1062978720179241074),(980,986406529451376754),(993,1017933926604423282),(996,16926990841650492131713038),(1004,1117016966630621298),(1019,10671595675),(1020,20106845326120700079711506580979965986),(1024,69518842685763405895426071),(1041,1058473471284658290),(1053,986407080079966322),(1070,1753174),(1071,1117015867252736089),(1082,1053962166686457949),(1084,96718677764131256539545629),(1107,120407261962385),(1114,8671014676764995158130),(1117,1099002568590942322),(1121,10671595665),(1125,3383655),(1127,11142342363015744405542),(1129,9150593972440189042721),(1130,9150621011627119288416),(1131,19647258394225192691089440),(1134,2941215),(1137,3449209),(1138,36573843362462369485094944),(1142,3383599),(1143,3088671),(1148,34155733468806181718056982),(1151,11437445227251558137903),(1152,3481959),(1153,8265127745504016564378),(1154,15704965174),(1155,120410953048178),(1157,11142297321521979711530),(1161,11806425149669892284448),(1162,14206428078128464511811598),(1163,26599578080260235488075790),(1168,11437526296992653131814),(1170,12214755382),(1173,36574175493949131160223792),(1177,1044962122311065646),(1178,19647258394216945615552526),(1184,3514721),(1186,1445708812874547232),(1187,3481935),(1189,3514703),(1191,3449143),(1192,986407080079573106),(1197,1445681871819423758),(1198,3383607),(1199,36574286084320138514333728),(1200,2629943),(1201,19647073926779507122053142),(1203,96768432914478),(1204,2810143),(1208,34155733486824979280683033),(1209,1292563332980850710),(1210,888878731603387024313852297264),(1213,9150593984536427307062),(1214,15705047104),(1217,98967590600828),(1218,1053965470992179231),(1223,279803768724034196522601160718),(1224,1589806406616612896),(1230,19647258394225192422604814),(1231,3383631),(1232,3579064711052293046286),(1235,2730433400723600564246),(1237,14832607381),(1240,1017933376915914866),(1243,12214558774),(1244,1053928081825734717),(1245,26297162157928486757777430),(1246,19647110820264355939139598),(1247,968374537346556018),(1249,986406526565662834),(1250,14508844000472858901004302),(1251,3481969),(1252,1914091971019407408),(1253,123617277192009961460531234),(1264,1116998273120780461),(1269,12618009843414642122777),(1273,13872496542762679066649),(1276,9150639008432972570679),(1277,1753203),(1278,886440030384621484789832400926),(1279,1116998272919207993),(1280,87971601793039),(1283,13208332681418425950255),(1284,864795044317855900),(1286,15772434587),(1287,15772434575),(1288,96718529974000387191210001),(1291,1445686270402904086),(1292,19647258430258388293386262),(1296,8486213926217247629345),(1299,13577366650333239574576),(1300,3449191),(1303,279800745413397015364444094489),(1305,120410617782426),(1307,14631223350),(1310,31435871654542306642878486),(1312,1042382087290659613793833115686),(1317,123705729695889),(1319,14564376775),(1320,1058473471284396146),(1322,10604142622),(1325,1035913683047817277),(1326,36572404367797585294180384),(1327,19647110851799450076315670),(1328,1080950778497736734),(1332,14765744338),(1333,16926990841650492131688462),(1334,11806479192865420607517),(1339,37783101264002722077868049),(1340,29319698144468883111936022),(1341,1785971),(1344,1013413832088191132),(1346,13577312604388260847663),(1348,1585329197751697440),(1351,26599578134303431016497166),(1354,792352958149339777467081490464),(1359,129204025581643),(1360,10201489432),(1362,57128054056024804384047118),(1364,1035946675981140177),(1368,1058472920387731570),(1369,1117015863091757145),(1370,119858982264886),(1371,13577312604388730609711),(1376,10551929453568162258970),(1380,13208413754460270772294),(1381,542278793642921171429886263318),(1383,1121523315976626377),(1385,1044962122311319752),(1386,9150593986729276547159),(1395,4612167956919937654801),(1396,130576975463107039395577870),(1398,1085495068377850032),(1399,10671480878),(1406,15704653840),(1411,1277980),(1413,34155991687204313848217632),(1414,123707273224246),(1416,11806353092076122865689),(1418,2398328957002448101393),(1432,765690009562390577),(1433,1008893188419747873),(1434,1085496716369961130),(1440,968380033428299918),(1442,571996609764109550677863374870),(1445,864795044317896860),(1456,12322888965331752443921),(1464,126458267320470),(1467,1072111387911702669827462397966),(1474,131957301944492),(1477,279794095989347741577211330592),(1479,8855495625552529277082),(1484,8486511180284925698087),(1485,86871082655759),(1487,54103894787536067051593742),(1489,12323433926726932578318),(1490,34155733468821026131673119),(1491,12617969311018801094687),(1494,1058469622188712090),(1497,1085496717980573866),(1499,26296202859679909463449614),(1500,1504264404458881038),(1501,34155991790804699544371238),(1502,864777994169081871),(1512,1035914781552861214),(1516,36574286124867380446691360),(1519,1035945574924869696),(1525,119857237205085),(1527,1585329197751664672),(1529,9150566928848098377817),(1534,1035927975692394550),(1535,13023964330318157512736),(1536,7896026206651471315096),(1538,8855256894083166642233),(1547,14631026718),(1549,31133049948863736691679246),(1556,1008911880117420065),(1558,13208337187767973240879),(1562,1058472916629209118),(1563,1288055334098952214),(1565,79173159493713),(1568,31131869213123432084135958),(1570,126452159406151),(1576,1117019159747502185),(1581,34154552733070276633559054),(1584,8634098664021563957402),(1587,1040455771018895529),(1588,1008911880251736097),(1593,968380033428308121),(1595,124806650757288),(1606,8043600154838469697559),(1611,15503441950),(1613,14362239062),(1618,11843318655411846119453),(1620,869282149592907921),(1624,15436873824),(1634,4665429632826924035383116312084502),(1635,9150620988537844391975),(1639,34155733486820580227538966),(1641,12322888959833321889823),(1642,11437373169657520111647),(1645,15705309280),(1646,15034171488),(1650,1008893184392421391),(1651,11806425149670160719904),(1652,26296534901072137126412313),(1654,1085496717511073962),(1655,129207784317098),(1656,1771099121151472033814),(1660,1917083),(1661,279794095952431733781381193750),(1665,106390084357094681826557981),(1680,1504313883556061254),(1687,36574175471427282517884953),(1688,14508844018487257410486286),(1693,1917146),(1694,14631305280),(1699,15033327712),(1701,13208332681419566800943),(1702,2398324455051618361358),(1706,26296534923593984359268377),(1708,819741997224288271),(1709,10551929449170115747865),(1717,1080969470195408960),(1721,96722920871102612439957536),(1722,34155733486830477442932768),(1723,31131906138136776894832662),(1725,100616455241785),(1727,12987052816778924843040),(1728,37783396393906147640672288),(1730,53198971783200660266270860),(1731,96722920708922994317451296),(1735,9150666030035837517881),(1737,8855301933380122583070),(1744,55616823422429918951276689),(1746,16108044400),(1748,113643491624268673533354039),(1750,16107913328),(1754,9187311809207024689182),(1769,15704768542),(1776,14630912016),(1778,16644784248),(1779,15436824678),(1780,1008923972597653593),(1792,1080990361923018823),(1793,31133086873872682381991961),(1794,16644915320),(1799,26297162157928485549760526),(1802,981863889644150799),(1808,16107069552),(1809,16643981427),(1810,1080950779504091151),(1821,9150666047630171045977),(1824,1400667868462891030),(1827,864776896872423488),(1830,15436669065),(1833,65289816399338940839149704),(1838,544759809774612344493396189198),(1839,8855473083357954695207),(1840,8486322008206566809616),(1843,34155733486830477375823897),(1844,11806425149670160793647),(1846,96723215973969593341706272),(1847,1080969472007086127),(1849,1035947773276839975),(1852,1288112509710237727),(1854,9150621011632421527616),(1855,1585320401255899168),(1861,1400660170740457503),(1863,8486186877130685997079),(1864,103371643899063401802555474),(1866,7084369463005371957271),(1881,8080642294215360282803)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573631 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c1a081c10317dd 0x379c0818a89099a 0x271c4a386ef1b5a 0x217406d867b0cee) (w 0x162c0358a3703ee 0x3fc02480e283ef 0x34ea0a1c143028e 0x7de0358c1703ee)) (q (w 0x2dc0358643023d 0x2de0358cdd03ee 0x147208fc537026d 0x39fc175865109da) (w 0x19dc4a08143093a 0xc0c08986af0d6e 0x21f444f88bf108e 0x170209bc8150fb6))) (q (q (w 0x50c029815d016a 0x1abc35b86771282 0x21bc41a83030226 0x186c401887b0fa6) (w 0x2dc3238c17026e 0x1ac31f8cdd00d6 0x66c2d44113816e 0x2dc10f86470226)) (q (w 0x1ff4125883c816f 0x1ac69d4113908a 0x14dc16940b7816e 0xd24166864a826f) (w 0x2dc051821f026e 0x4de05b806b0382 0x9640e3831706c9 0x2cc203cc1d700f2)))) (q (q (q (w 0x7de0a283870092 0x19fc30d87b5106a 0x13c454486fb0d72 0xf7c01a80ff06a6) (w 0x28c10f83130556 0x34ec31f808d030a 0x2dc09b828100d6 0x21b430d80348497)) (q (w 0x2dc140806b0496 0xd0c01f80ea8497 0xa04125803b18d2 0x2dc051813703ae) (w 0x18c18e406b80d6 0x9ba05bc06b06ee 0x6e405b40eb8796 0x6e657780e2826f))) (q (q (w 0x4dc2d881c104de 0xb9a09bc0b700d6 0x8e0c383c90046 0x4dc01181b90381) (w 0x1ac08b80b700d6 0x13f422184de8047 0x9940fa81c680d7 0x20e1e1808312ce)) (q (w 0x2a045a581bb0649 0x20c01884e10a02 0x2de0bb83c30c92 0xdd209bc9470469) (w 0x2de0118187016e 0x29ea0dcc6490045 0x14c1cf41c1816e 0x2dc69d4053817e))))) (q (q (q (q (w 0x217211ac21f03eb 0x19fc12281430e6a 0x379c2b3854f0e1a 0xef460b825d0392) (w 0x2c3415f85b9074e 0xa7c0ad82151412 0x1842ed852f02b2 0x5dc05b83570c92)) (q (w 0x1860e08023046a 0x12b40cc8aa90a59 0x4ae0958b710196 0x36c2be81370cf5) (w 0xa0c095885d182e 0x8ec5a581c7161a 0xd5c2ed864900c2 0x2dc01180e30092))) (q (q (w 0xd4c0bb83c302b6 0x34ec0e0823502b2 0x1860118645016e 0x97205bccef0551) (w 0x71a06dc1ff03f2 0x25d202cc0590506 0x464030412b8ace 0x1860f28060826f)) (q (w 0x27e208ec11d0039 0x4dc69d414387d2 0x1c24172406180c2 0x37841da807e826f) (w 0x72412e826700b2 0x379c6d68567026e 0xa7c10f8033032e 0x16405f8c1680b3)))) (q (q (q (w 0x124507852f0c8a 0x98407183130786 0x18401981970046 0x9a02cc065043e) (w 0x47c02c8649007e 0x187c02cc0610046 0x47e02c81f480ff 0x6e401381151a75)) (q (w 0x18402c807f023e 0xd4c104815880b3 0x8c320805880c3 0x1fe05382e680b3) (w 0x1bc14f800d0515 0x1fc00e8e050d46 0x4c06c818d0326 0xcbc42e802300ca))) (q (q (w 0xddc02c400d80b2 0x1640068d3a80b3 0x1660948844801b 0x3203fc3130039) (w 0x283a006c0230c82 0x3407183490a6e 0x38e08c80d9843e 0x16cc4df823b038d)) (q (w 0x14dc19f821f0556 0x47e00680d9141a 0x1c3435c867f03ed 0xed441a887b1592) (w 0x217460b8de70c36 0xd415583530146 0x21ec18885b68253 0x1dc053861b106a)))))) (q (q (q (q (q (w 0x47c11d829d058a 0xd4c01a81290b66 0xfc1558641004e 0x38c506852f0a6e) (w 0x3401180a3011a 0x191406c80ff043e 0x8e006820f0046 0xb9c57782ed04c9)) (q (w 0x8c006818700fe 0x1ba006c023022e 0x27fc6e989050f92 0x294068852907b6) (w 0x1ac3d484e109fe 0x1cc14f8d3b0c96 0x2784024807f01e2 0x20c01881bf050a))) (q (q (w 0x3540c38159001a 0xc46308d3a8047 0x1cc01181c7067a 0x354041807f01e2) (w 0xaba011c00d030e 0x293c33a40778726 0x36c141822902c2 0x6fc0e382970566)) (q (w 0x55c01d8077004e 0x35407881590046 0x8e006807f030e 0x1d3c41a8ae7106d) (w 0x77a03bc83f108e 0x217c0e1407f8606 0x67c2b289ff0c02 0x34421c89ab15da)))) (q (q (q (w 0x1394270890310ba 0xc469d806d0596 0x9040df87a10336 0x20c0e3833906d6) (w 0x61c19381590786 0x8c06a86470c8a 0x87c08e8023801a 0x29ec08c802280db)) (q (w 0x1cc67c8022811b 0x2da052c08d001a 0xaa205bc00d0a66 0x71a06cc02300da) (w 0xc9c06c804500c6 0x23400680a5016e 0x10b2011c02300da 0x29ea036c2c718ce))) (q (q (w 0x86432585b9175a 0x9740ac823b0062 0x14e4143821f0146 0x3401181dd00da) (w 0x77429c8287005a 0x236006802300da 0x1b40468533041d 0x171a036c00d0046)) (q (w 0xcc4022832b058a 0x1b40ee818704ba 0x1d1a011c00d0046 0x1edc3df87b5084e) (w 0x1163e087c71b26 0x102a036c40501a9 0x185452783af0b56 0x25c2bf82b30bb2))))) (q (q (q (q (w 0x6fc1a785b505e2 0x5c012803102b2 0x20c0bb864100ba 0x176c567408d801a) (w 0x3409e847f01ba 0x174406e4097875e 0x102c04b855b0772 0xa6204bc00d0b56)) (q (w 0x374c5d386010d1e 0x1574309826301f6 0x24141dd8ad30042 0x8844818439074e) (w 0x34ec42e829f18c2 0x9740e4809701a2 0xdf45a581bb0482 0x9400b808d0356))) (q (q (w 0x190c320805d0062 0x5640bb80730046 0x340c380830092 0x1cc08e401780da) (w 0x8600b800d00da 0x71c01681d904c9 0xd9c4c84025801a 0xf8c10280770a3e)) (q (w 0x160408c8085008a 0xaa407f826704fe 0x190401f8b07004a 0x3403980230c86) (w 0x5e0368021002e 0x271c35785c31ae5 0x7ba010c67b0cee 0x190c3208017130a)))) (q (q (q (w 0x3403680730046 0x34036807300c6 0x2d2a00bc0230c7e 0x28c189830b0546) (w 0x14e41df8932804b 0xd240eb825d004a 0xd9418b810d00f2 0x5c006802303ba)) (q (w 0xd9418b810d005a 0x3400b81dd0046 0x123c5d2400d8126 0x326c30b8e211116) (w 0x5e1f080e11c46 0x22c00b8b8f14f5 0x34540853705b6 0xac40b983550216))) (q (q (w 0x86a00bc6430c3e 0x368200bc0170a6e 0x187a011c3290342 0x23fc4554017802e) (w 0xc0c25c4025902a 0x1f1c455884718a2 0x326c30b8e21102a 0x140a016c0e11c46)) (q (w 0x116139824d1216 0x3202ec41d0da1 0xada036c017005a 0xf3a039c22703a6) (w 0x310203bc22b03a6 0x39bc3e388ab017e 0x38464d8617102a 0x48a03cc017001a))))))) (q (q (q (q (q (q (w 0x1e430b80838c82 0x388a00bc01700da 0x38464d884700fe 0x18fc00680570c2e) (w 0x22ac00681d10c8e 0x185c49287c70c2e 0x1914091406d802e 0x1b403cc6470c2e)) (q (w 0x2fc10e4017802e 0x7440708c9b0786 0x3400b86171156 0x185c40a86170f8e) (w 0x2eea036c079002f 0x22ac62883e103a2 0x185c7108cb1171e 0x14dc321864914f6))) (q (q (w 0x185c041802c80f3 0x5c019819700f2 0x5e30f800d00da 0x15c70785d30291) (w 0x205462281d1017e 0x1b604d8474805b 0x326c455802d0f8d 0x3fc006861701c2)) (q (w 0x1cc6734017802e 0xb61398141119e 0x252c4a087190205 0x6c40fe87ce80e7) (w 0xfac087859e80f3 0x181c24987288107 0x173c15088b70c12 0x2fc5db89bd1226)))) (q (q (q (w 0x19dc357867911c6 0x1a2c0bc40858a2e 0xc34113808b8ca6 0x26f449a8d3103d2) (w 0x185c271408d99e2 0x89c03b83c48127 0x244c673824d05f2 0x1a54357889f1cde)) (q (w 0x7b430b8e21138e 0x145c0d9867b0cee 0x217203bc37f017e 0x17fc049807701c2) (w 0x1de006858b0a96 0x19246a3820d17dd 0x185c71086ef108e 0x38442e85170cee))) (q (q (w 0x212049c01700ee 0x388c3ed886b0606 0x1dc049861701c2 0x325c00b854b001a) (w 0x191c3564077802e 0xa84394408580ee 0x2edc4de839b0926 0x19e4711830300ea)) (q (w 0x217405f85170366 0x16ec2a5800d01c2 0x1dc00b80850c7e 0x3402b8017192e) (w 0x5e30f8017192e 0xf8427383450f15 0x1b645dc8a8909f6 0x5c49240758df6))))) (q (q (q (q (w 0x5641208b84802f 0x84c08c810f0106 0x1ab2041ca7b00ef 0x15c62d40858146) (w 0x19fc73c8b768127 0x20e041861e812f 0x272c1c2409b8c7e 0x1a4134826d047a)) (q (w 0x2de35786ef014b 0x238c30287f90c11 0x51c54786790b9a 0x171206ac0570766) (w 0xbdc2f2804111de 0x155c06e82f3089a 0x105c2e485650af2 0xf844d084150836))) (q (q (w 0xdb42d78b3519da 0x81c1b789830216 0x35405380af1542 0x152c13382710ec6) (w 0x21742dd808500ae 0x222c44f87db14f6 0x3407086171bd2 0x35ec02040d59c46)) (q (w 0xa442e485650aae 0xdbc4c1836d0b5e 0x2a8420a8c3b040e 0x1ccc05380af0e0a) (w 0x35404b808d0df6 0x388c3ed889f1116 0x2142c580570c2e 0x187c00680e110ba)))) (q (q (q (w 0x10600b80830136 0x102042c17904a1 0x8fa020c0830c8a 0x5a046cc3712d2) (w 0x10404d808304fa 0x7343458084802f 0x59c31d826904ee 0x185c00b40418cc6)) (q (w 0x2adc449401794aa 0x39f2041c53d0a7e 0xec4fd40858146 0x6fc0af4017802e) (w 0x124453c40978216 0x1dbc74a8d6b0137 0x2be235883717be 0x3561e48aa502e5))) (q (q (w 0x16c0aa813902a1 0x46008884081b3 0x1e143bf88790ec9 0x5a206dcd870602) (w 0x29ec30f801701c2 0xd4c1048238802f 0x1ae43318ce7049a 0x1d8c61d873081c3)) (q (w 0xed403640e3841a 0x38e071888a81f7 0x210203bc64500ed 0x1ff441e874f097e) (w 0x32c1ff410390ba 0x14c6ac81468197 0xec423986eb0cfe 0x30d4558828f0392)))))) (q (q (q (q (q (w 0x217400b800d0a66 0x20f40568d7680a7 0x4363b787af0ffa 0x9cc08ec0571379) (w 0x29c07f82f4823f 0x5c0068c37028a 0x2292094c00d00ae 0x22dc3bf886509b2)) (q (w 0x5c0c280570716 0x35ac3624137801a 0x47a09cc8370ede 0x19dc05b413d8c02) (w 0x22e44078517137a 0x22143bf88930fae 0x180442e813d1c4a 0x271c03387a0827b))) (q (q (w 0x6bc1048227057a 0x33c469889350cf6 0x152c00b8057186e 0x4f4602800d04e6) (w 0x217461a800d0272 0x52c00b80cb0c02 0x19e2033c5ff0c7e 0x1ff4422800106b6)) (q (w 0x14a09cc017186a 0x18040a5806710be 0x203a033c0170196 0x19e413988b706b6) (w 0x3402b8c37137a 0x5c61a8139002e 0x1f0c30884468273 0x58408a850100e2)))) (q (q (q (w 0x11c2998157004e 0x191409c413d802e 0x19c32089ff027a 0x5c065885d0c02) (w 0x2e6403a881480cf 0x15c62d88011ce6 0x1d608f89130d72 0x1d43db825b182d)) (q (w 0x43448986b71282 0xf940a5800d00ce 0x4543954075802e 0x25c42738e471a7a) (w 0x1ebc41b87fd0ede 0x4f600b83e5001a 0x19dc739813f1731 0x5c0068c3719e2))) (q (q (w 0x2544135853a827f 0xc044db4141888a 0x29c0a0850f191a 0x15c1398017027e) (w 0x4fe00b83e5001a 0x5063b383010f55 0x19c03a813d027e 0x196c03440758296)) (q (w 0x331448a86ef044a 0xbec05681d10cee 0x20f40868691060a 0x1ff43b78847177a) (w 0x1ebc3e78839106e 0x294455413d8296 0x2e640e8877b111a 0x1abc02b89bd08be))))) (q (q (q (q (w 0x4fe61b86770dde 0x20143b580a51029 0x1bbc0b3813f100e 0x19ec33b86950d5e) (w 0x29602b89bd186e 0x121c08a87170ec9 0x1e1428789510a86 0x29c00b80ad0eee)) (q (w 0x53430d8c8c827f 0x29400b813f102a 0x257405b413f801a 0x116a0a3c96305c6) (w 0x111414f83a50a5e 0x2dc4ae8c1705be 0x1f1c3dc87a7002e 0x1a20a4c00d03a2))) (q (q (w 0xe2435b89410b82 0x51c05580b10292 0x1eac3de87c703a2 0x1e9c3dc87670f6e) (w 0x1bfa034c00d027e 0x52c03a80690c7e 0x1a60068067027a 0x51a03ac0a50019)) (q (w 0x1eac3de87c703a2 0x1e9c3dc87670f6e 0x1dea03ac00d00ea 0x253c006830101f6) (w 0x202a052ca290dca 0x294402876b0536 0x5040068c370cf2 0x1a442e860100ea)))) (q (q (q (w 0x19c006814b027a 0x2454112808a80d3 0x149417d81d1198a 0x2ef441e810d060a) (w 0x1f3c41c87fd0ede 0x1e2a03ac00d0f5e 0x22e40a8b0d14da 0x22c22f86451cbd)) (q (w 0x30dc08f86770d5e 0x20540a68ab48117 0x22c2928773021b 0x1a403a8017001a) (w 0xf62045c58b00ce 0x47e006896304e6 0x29c3008095182d 0x1eac3de81d1023e))) (q (q (w 0x3400b808b0ece 0x162c033806900ea 0x22c32086fe8117 0x1a42c5806700ea) (w 0x20f4124805880eb 0x19140c740598ede 0x28841da8a3d09f2 0x19044ff816d00b2)) (q (w 0xec0cb80330c02 0x34033806900ea 0x16745d981c680cf 0xda408781db05ae) (w 0x14cc1538319055a 0xea441a4069802e 0x5c01a80170c36 0x1e5c05b407580ce)))))))) (q (q (q (q (q (q (q (w 0xd6401f87950eca 0x29b41c2838906a6 0x1a540b386770d5e 0x5c02b81290cf6) (w 0x8241ef408b801a 0x6ec0e4837d04a2 0x68c1568369037a 0x22a04ac00d002e)) (q (w 0x19ec34a809505ee 0x5c01a80570252 0x1ada045c069001a 0x344898c170636) (w 0xe343e240b7802e 0x1a405b87c10c7e 0x18fc3e240b78f6e 0x12440f580a10f82))) (q (q (w 0x2dc3d9411f801a 0x1d9c00b8035023e 0x82446b40b78f6e 0x1f041be827307be) (w 0x6f40dd81c906a6 0x68c15683690c7e 0x22c05b82f706c2 0x3400b814b00ea)) (q (w 0x4da045c06700d2 0xbdc48983e50c82 0x19dc34a86af012a 0x3402b81290cf6) (w 0xea460b40b7802e 0x1d405b811f802e 0x19c045864500d2 0xbd40538106816f)))) (q (q (q (w 0xfc28786e51296 0x9cc12686930d2e 0x3402b81630efe 0xf7c104819702ae) (w 0x1ae4734403f802e 0x182c49587330c6a 0xd842b482730ace 0x28841da803f0f82)) (q (w 0x9c320816d00ea 0x22c32280b7032e 0x34033803500d2 0x19e4be803f802e) (w 0x353203ac2d119f5 0x241400e806f053e 0x19c01f800d00ae 0x19c01f8dd280cf))) (q (q (w 0xb0a01fc03f041e 0xa92033c0170c7e 0x5c69e808b888a 0xa7c27440b792fa) (w 0x41e08d845b0a86 0x2bc53c85330421 0x21742488e95001a 0x18fc6b5876f016e)) (q (w 0x20d2057c837002e 0x1fdc0a881310702 0x5c0578157010e 0x2be3b78837007e) (w 0x21c12987f701b1 0x2be057897c810f 0x1cb4171827b0c15 0x27ac37586e30d52))))) (q (q (q (q (w 0x12442998b450762 0x211402c897d0263 0x217474a80af13fe 0x3400b8837016e) (w 0x1904057c7fd0ede 0x4408b8150826f 0x159c34c81910023 0x22c023883d03a2)) (q (w 0x4f64208017001a 0x4f442e82c300b1 0x1ff401f8017001a 0x191409b8845015e) (w 0xfa02cc97d015e 0x5c02c8185060e 0x4de273834c815f 0x2bc41f86190069))) (q (q (w 0x28da01ac059002e 0x166739850f12c6 0x2be139803b014e 0x5cc0bb80491549) (w 0x28da09ec00d02aa 0x13c42878cdd1cce 0x176c507413f8fee 0xec0aa8b71027a)) (q (w 0x3401a83e504e6 0x4fc00b803f00ce 0xf9401a800d015e 0x5c01f808b00ce) (w 0x50600b82c2815f 0x29e20a4c17d072d 0x10742488cfb17fa 0x29435980da8297)))) (q (q (q (w 0x7443a18b8b0306 0x52c3b5877b097e 0x51a052c85d001a 0xfd45f740db8602) (w 0x1b6442e841d014a 0x55c13980e10df6 0x28bc40240a5801a 0x4f414f80a50eee)) (q (w 0x12442e800d04e6 0x46c0a781570112 0x397c06d88b88113 0x1dfc44987d70a1a) (w 0x55c044880f110a 0xd400680cf029e 0x50401f811b10ba 0x9cc02c4089815e))) (q (q (w 0x337401a8149001a 0x28dc60d8e8e80b3 0x554024851b083a 0x341398059014e) (w 0x1666d68035007e 0xb0c02c813f1b59 0x5c057885d0112 0x1660068035007e)) (q (w 0x220444488d51481 0x5c00688051732 0x16602c864a8113 0x14642f881a51ae9) (w 0x155451980dd09ce 0x11143d481d50e56 0xec00b800d0236 0x230c0ca8378814b)))))) (q (q (q (q (q (w 0x23b44cf89c71282 0x1ad435b887517d6 0xec4898d750d5e 0xc0451b40af883a) (w 0x1df40d48774819f 0x29405780cf0f0a 0x5c1f2803b001a 0xfc01a805919b6)) (q (w 0x8e40978150814b 0x28cc01b803103f6 0x46c22287a90e56 0xfc05284a71a76) (w 0x1d201bc01700b2 0x2963bb88050166 0x271c4068a271029 0x12ec0f586f50602))) (q (q (w 0x1bc20e82730922 0xfc0438da519b6 0x2174006803500b2 0xd3469d4037806e) (w 0x179c36483b707c2 0x139c1fc8453078e 0x35d45428bef1616 0x267c139846b083a)) (q (w 0x20c35b89410d5e 0xec48986b5138e 0x20140268074815f 0x3401d80170eee) (w 0xd401f854b015e 0xdc4ff8059001a 0x2ba026c01707ca 0x34ec009810703a2)))) (q (q (q (w 0x257402685350112 0xf9448986af0d66 0xd401f80170076 0xdc4ff8059001a) (w 0x36940f580a4809b 0x13442e808710be 0x3402c803713fe 0x18fc01bc035007e)) (q (w 0xa7c1a98a18809b 0xffc053830706ba 0x13c202cc0170076 0x378428e80899186) (w 0x258c35382711282 0xeb2052c03b05c6 0x5447282bb0ada 0x5ca057c95f0aee))) (q (q (w 0x6d2067cb710bb6 0x1aa44658025039e 0x14741b186fb0dde 0x33c3fb8beb160e) (w 0xec00b800d0a5e 0xd4c3ed889f0026 0x147404484c6819f 0x2ac05780cf03c6)) (q (w 0x21f455980a5014e 0x5c01d88bf113e 0x347398de70026 0x18c45ec40898a1e) (w 0x21ec5f98d81002a 0xec28780890c36 0x5c009808b00b2 0x5600b808b19ba))))) (q (q (q (q (w 0x286448383530471 0x34ec077829f014e 0x16601d8017003a 0x4a044c9070471) (w 0x1344ff801500b2 0xd2a02cc03f006a 0x3acc45d80890132 0x18e00e80631a76)) (q (w 0x5c00a80590a6a 0x1344ff8035007e 0x1661f58346802b 0xb82044c0170a66) (w 0xb7445a40999c82 0x26c407881c70af6 0x5c299836d0112 0x1e1405e8782814b))) (q (q (w 0x10e43748e90815f 0x1f0c17087d90d4e 0x8e41b98599053e 0xb3c5658b1106a6) (w 0x2be08d80af0166 0x220411883b501ad 0x5c00687771112 0x2f40a480ae817b)) (q (w 0x21744ff8035002e 0x54052858b10be 0x132401f8037009a 0x204c0508814815f) (w 0x2bc019876b100a 0x5442f885d006a 0x2a417140af809a 0x39cc6f3850f0166)))) (q (q (q (w 0x217c42e89ff001a 0xdc0268015014a 0xde01f8013015e 0x9543d2818301c5) (w 0x2b2c1a9802907c2 0x2840598d55113e 0x336c702806f053e 0x46c006885f003a)) (q (w 0x21c026803510ba 0x4c01f8015006e 0x5601b8d3b007e 0xa7c730804f01a9) (w 0x46c00682e105c6 0x1dec25f8742806f 0x52026c50d0166 0x9cc67440878c82))) (q (q (w 0x2866d68e730a1e 0x1347368961006d 0xfc4ff80350812 0x217408d8a4b001a) (w 0x21c04480170116 0x300201bc03f002a 0x191401b404d8322 0x186c6284037802a)) (q (w 0x2c4047805f0a9e 0x39cc6f389630156 0x9cc48986af1196 0x34023858b07ca) (w 0xd414e8645002e 0xdc04389ff002a 0x1914050800c80bf 0xdc023805f10ba))))))) (q (q (q (q (q (q (w 0xde00a8035002e 0x4b202fc11b0741 0x379c30d887b0ace 0x143c0cb816f1b5a) (w 0x191400a40a193fe 0xdc02f80470142 0x21c00a803f002e 0x1cda01bc03f0026)) (q (w 0x1a9410487630d2a 0x26e417082390c32 0x1bc6aa80b306a6 0x5c100872a8143) (w 0xd416880a08153 0x217404389ff0742 0xdc08d804d01e6 0x241400a800d007e))) (q (q (w 0x29c03a404d806e 0xa740a683e50a86 0xe8401a8017009a 0xfc08d800d006e) (w 0x34ea00ac0150c8a 0xc1a00ac015006e 0xfc1078017030a 0x186c70a4015802a)) (q (w 0x22dc47c8888806b 0x1ddc47c877e806f 0x4c46728916807f 0x345a283090762) (w 0x13600b8533186a 0x13440788f91009 0x180442f8037007e 0x191c065864910ba)))) (q (q (q (w 0x5c0068643186a 0x5201bc0150146 0x5c045403f8c86 0x3794184845e809b) (w 0x143c00680ad1ce6 0x28c01b803f009a 0x34bc3db4075802a 0x1d43b387bd0f8a)) (q (w 0x5432383e5006e 0x5c086803f002e 0x27aa03ac0150146 0x19e437284910a16) (w 0x3ec44040879ab6 0x253c3728a29010e 0x21e0068d5b0cf2 0x139c72e40a190ba))) (q (q (w 0x1dec3bb8057199e 0x217400680a10efe 0x284043850e8143 0x298404d408790ba) (w 0x26e3b38bd10f6e 0x1dac405863d1009 0x26c04380a19ab2 0x180442e800d0c7e)) (q (w 0xdc00a80a300ea 0x35fc31789f2810f 0x220445488e30dde 0x380c33c86771156) (w 0x1dda04dc00d1ab6 0x26c3c1877b011a 0x9244f5409b801a 0x2f443de87c50f6e))))) (q (q (q (q (w 0x26e006809b0ece 0x217c04d80a10f55 0x1d442e8601010e 0xdc00a80a3001a) (w 0x5201bc0150c92 0x1a1445540758c92 0x745cf806e810f 0x241400680571c0a)) (q (w 0x54051803f006e 0x263a01bc0371ba6 0x191c161409b809e 0x2ae00a80170143) (w 0x159c18484a10845 0x379428784f119ba 0x22c3238dad1bce 0x2ac00a80170676))) (q (q (w 0x2b2a056c037007e 0xdc08d80b307d6 0xfc056885f10ba 0x1d0c0538ca8815f) (w 0x267c3718b6108e6 0x1d941da8d030dde 0x2bc3c287830ef6 0x2174055833b001a)) (q (w 0xfc056885f002a 0x2f2057c0370236 0x2bc3bb88890612 0x217c42e80ab0b16) (w 0x2be264803f015a 0x13c466e822d0461 0x2bc6f38de50a1e 0x3405580ad10ba)))) (q (q (q (w 0xfc00a80370676 0x227c01487a4815b 0x29c0378cdb1c0a 0x5c01b833b01de) (w 0x2b40018619007e 0x7c3d24029802a 0x1bc4458e05113e 0x7e001861910ba)) (q (w 0x7c03180290a69 0xcec051803f015a 0x192400a8017006e 0x3fc030401f802a) (w 0xfe0ce82848053 0x540518013006d 0x49410b401f803e 0x7c0748015006f))) (q (q (w 0x336c0b2806e80c3 0x192400f80611ba6 0x5c42874061802a 0x190c3238b070932) (w 0x17c19d8197001a 0x54051801f00c2 0x17a037c0750156 0x18400f80150146)) (q (w 0x271200ac06f1a76 0x2e64672888504e6 0x281a00fc7b7106e 0x3804452851711ba) (w 0x1a1a02fc7c11c4a 0x77c4e2853105f2 0x10744e4867a80c3 0x232c03940018002)))))) (q (q (q (q (q (w 0x2fc030406f8e16 0x1f5c72f889300be 0x5c3e088411c4a 0x1414038405f801a) (w 0x1c344a7806c80c3 0x145c00286790dd6 0x345de883d17be 0xad2038c0bf002e)) (q (w 0x1ce6c0851d17fe 0x306c03ac22703e5 0x40d989351a62 0x2fc02b841d0766) (w 0x2b02000c2f904e6 0x19dc4ae80ab81da 0x2b605f8017001a 0x7c13980010239))) (q (q (w 0x162c05f805f00e2 0x642e85ff001a 0x7e27d894510f1 0x1ca029c48f00a5) (w 0x2240324071891e 0x19c40a98ae880cb 0x1f6c43e8057083a 0x2672039c273113e)) (q (w 0x54c7398a890c6e 0x1cc1398057083a 0x34f400a84b3001a 0x305c66e801707ca) (w 0x60008a3680e7 0x1ce0a0806500e5 0x1cc0a080650001 0x253c33080aa8003)))) (q (q (q (w 0x5c00686930d2e 0x460b4073817e 0x13341a0400180ca 0x341ff80a7199e) (w 0x123c47c40ab802e 0x2ef4055885d017e 0x1ff400b8c35001a 0x20dc4208845106a)) (q (w 0x269a055c00100ca 0xd1c057c3b107c2 0x341ff80a7051e 0x3792058c0170a66) (w 0x217405f81390606 0x5c61a80ab0162 0x19451b80650002 0x2c62b381268157))) (q (q (w 0x77c26780ad04bd 0x229472f885d0b12 0x38ec43b88851b1e 0x1f041f2880f116e) (w 0x379a059c00d002e 0xc0c4898e730162 0x34f400b800d1bca 0x405580b3146e)) (q (w 0xf7c1be400180ca 0xb0408781bd0376 0x54006832306d2 0x2ae0348017030a) (w 0x18fc000c0010c96 0x72474582e48163 0x71c14f857b14a2 0xd1c00785e307c2))))) (q (q (q (q (w 0x29c14783b108fa 0x14cc1b6800d07fe 0x14c6f2400f802e 0x2174058806519ba) (w 0x4007885d017e 0x3e0328a370162 0x71c2d782910b91 0x1b540ae40538b0e)) (q (w 0xec404785c10aa6 0x542c580df0906 0x272c0ae40b3802e 0x290435986f30592) (w 0x2cc2d685c90aca 0x5c3e9886f10fa 0xb2415c8024817b 0x1c3435c86a90082))) (q (q (w 0x120c1d8808f0aa6 0xc0c2c5800d01be 0x9644f8017002a 0xb2412880290289) (w 0x290435986930cf2 0x942d685c90aca 0x79c14a80bd0c36 0x2ec05a80571bce)) (q (w 0x117c053860d0852 0x2c546f08017002a 0xa60068e730606 0x16b42e481c50485) (w 0x21bc0594041801a 0x104012861b0fa6 0xa42c3805301e2 0x2d405d860d0852)))) (q (q (q (w 0x15c22f8de1014e 0x33747398de7162a 0x37941818015002e 0x2346f34025801a) (w 0x217405f8cdd1bca 0x34f451b80250053 0x3c0008065001a 0x3e0328c170162)) (q (w 0x42c2d78a950109 0xc5418c8c77046e 0x1abc04a82f7063e 0x15c33d86770d2a) (w 0x18fc00a800d0252 0x3c000801700d2 0x1904000c065182e 0x21042b38698801f))) (q (q (w 0x1060328d3c804b 0x39cc6f283030125 0x5c006864507ca 0x379402b807e80a7) (w 0x34029885d1ce6 0x400b8065008e 0x19451b8041001e 0x1061818cc6801f)) (q (w 0x14e4fe82730255 0x13442e864500be 0x1f1c32085730f8a 0x7443d780010b16) (w 0x1eac00b8c350f7a 0x3c60b800d001e 0x12b40638950801f 0x21143af8bdf1a7a))))))))) (q (q (q (q (q (q (q (w 0x42c1748241152a 0xa3463b852f046e 0x25417b831f062a 0x19dc51486950d5e) (w 0x4a402b86790cf6 0x3400b8645002a 0x3c08f80ab00d2 0x22469e40018002)) (q (w 0x1b94514806c801f 0x1b6436986a900bf 0x345de8bdf04ae 0x3d441b81970076) (w 0xcc0078197017e 0x18fc09a40658002 0x196000806500d3 0x334c6a58209153d))) (q (q (w 0x198c4a3890104a2 0x44c5de86eb0dce 0x401981d1032e 0x3c07a8065001a) (w 0x3372007c001106e 0x4007816b0112 0x1a4c4a7805e80cb 0x65c67283b5049e)) (q (w 0x65c05f8273001a 0x3c0b58b990066 0x34000806501ea 0x42202fc00100d2) (w 0x1c8423984750916 0x1984374861b076a 0x234c33e8cd50d4e 0x19407a8b9900be)))) (q (q (q (w 0x3405f800f02d6 0xcc00b80270242 0x3e0008123032e 0x82414486330089) (w 0x3f40b981770266 0x3404e80dd0036 0x540308479022a 0x6e00b8c3517a2)) (q (w 0x10e44a38d2109c9 0x11617289bb0d4a 0xa7c04b8db50035 0x1ef40e88015008a) (w 0x30d45e88115001a 0x198c15b401b802e 0x88c6a5868d0e1a 0x2e401c808f0b7e))) (q (q (w 0x306c02a801b014e 0x162c0058a6104e6 0x1ebc3d3819702ae 0xcc61a87bd03a2) (w 0x9c0308479001a 0x18fc00a80170002 0x3c3db80010b52 0x1822005c00f182e)) (q (w 0x232c0bf872d0bd6 0x23c2df8d4b0d3a 0x2440608017001a 0x2f4406b892105c6) (w 0x1e9c091858b0992 0x30d43de81d10f5e 0x15cc0068033002e 0x65c00588d3091e))))) (q (q (q (q (w 0x305c00787b70002 0x43c1ef400b801e 0x1904005400f802e 0x5c0008027001e) (w 0x102460d871e8037 0x105428488231736 0x3741ce83d7079a 0x454030806b0466)) (q (w 0xcc0cb8157001a 0x54007800b0c8a 0xe600b8001004e 0x2c01c80471bcd) (w 0x400b8027001e 0x36b418184f8808b 0x65c05f83b51bca 0xe40068d3d008a))) (q (q (w 0xcc00586450036 0x400b8027001e 0x1f140e880528073 0x1ef43e385730f82) (w 0x6c01c87af186a 0x3c019800b0c8a 0x34000803b004e 0x2e4be8001802e)) (q (w 0x11141f284a90019 0xbe403a400f802e 0x2edc49a8d310042 0x15c20e8c370366) (w 0xa7c05f88f9091a 0x17fc6d28273003a 0x3c42e800d0a96 0xd02007c63f19b6)))) (q (q (q (w 0x369402b8ccf03c2 0x4540d38cdb001a 0x3e31f800f002e 0x29a411083fd0a25) (w 0x6e00b8111088a 0x186456081010665 0x1984673864d0416 0x1abc03c890b005a)) (q (w 0x2b403986a70106 0x2714172872300a2 0x6c42e80bf000a 0x9cc5c582ff05f2) (w 0x21c6d2829f03a2 0x3429a8017003a 0x2bc3d4401b801e 0x3400a84b31076))) (q (q (w 0x18641994021802e 0x242c0168ce70416 0x1cc04186af00f2 0x1c8c17f82f9015a) (w 0x141398b8b138a 0x21c6d2829f03a2 0x21740068017003a 0x48408a81a70042)) (q (w 0x18fc00780170036 0x448280010016 0x140008d3a800b 0x297a002c0011ba6) (w 0x3694181829f04e6 0x3182005ce05003a 0x15842af83b10406 0x253c4a382e50392)))))) (q (q (q (q (q (w 0xa7c61b86790cf6 0x3bc05381190aaa 0x3e00e8017001a 0x18ac00dc1431c09) (w 0x7414f800f10ba 0x24140008005001a 0x3e0008d3b0002 0x29aa010c973186d)) (q (w 0x8602b80210082 0x381466d808d010d 0x2174482800d017e 0x429a80170e5e) (w 0x469d8005001e 0x18241e081f0800b 0x1bcc39687051b52 0x2644ae827304d2))) (q (q (w 0xb8452f8a1906b6 0x123c2a58017001a 0x140008dd2801f 0xe6000820e800b) (w 0x44c24005800a 0x160008dd3000a 0x2a2010c0bf0041 0x2a020cd3b0232)) (q (w 0x10442e80bf0c8a 0x2414002800d0c82 0x12020c00112fa 0x8442e40458c82) (w 0x10429a80450e5e 0x3469d890512fa 0x400e829f002e 0x4ea010c0011ba6)))) (q (q (q (w 0x1acc73483530056 0x36944be8e0506b6 0xd1400b800d0036 0x55c0198501022a) (w 0x5c01080270c8a 0x1140bd8001000a 0x840198197017e 0x26ea020c005002e)) (q (w 0xf440e884390d46 0x7469d8087053e 0x5c0138001001a 0x65c01980bf000a) (w 0x46e980410042 0xf8409b40018072 0x1b6437d8ba30a3e 0x1094027827301c2))) (q (q (w 0x34ec66d8afd000b 0x34ec6d2804b0043 0x400a800d12fa 0xffa013c0670c7e) (w 0x5c32580a5018a 0x270a01cc001002a 0x10600a8017018a 0x2bf413880071421)) (q (w 0x3940a787a50312 0x227c3ed800f014e 0x46c020885d00e2 0x34ec4be8e050036) (w 0x7414f8cdb120a 0x34c00680270072 0x362003c001002a 0x364040400f822e))))) (q (q (q (q (w 0xec69d86190236 0x504013c001007a 0x9a01ec63f000e 0x1e003803d0072) (w 0x20f442281d10049 0x235411740258ffa 0x13bc04d40278cfa 0x331c3d1887b0ec2)) (q (w 0x244c65282748073 0xf630188ed0606 0x1e2c40584ef0f0d 0x180c4768043007a) (w 0x22c1f280270072 0x400a8017066e 0x1c01285810812 0xf940074027801a))) (q (q (w 0x12c00a4039802e 0x120c7268e52807b 0x31419b84b3094e 0x3c00a8189002e) (w 0x2dc08140418002 0x10e0038041001a 0xaf400981d10059 0x361c1c3807914b6)) (q (w 0x1bec29e86b90cc6 0xcdc006851f0ed2 0x13c466e80150002 0x400a83370116) (w 0x10420480170b16 0xb6021800d000e 0x12f2002c0050e89 0xbbc1a9804914ee)))) (q (q (q (w 0x54002818104aa 0x306a002c00d003e 0x1451b88731c2a 0x217403d846d0c36) (w 0x342048001005a 0x1c02085810086 0xf9407c885c803f 0x102400b8581003e)) (q (w 0x7e00680070082 0x10742b383031615 0x33746f38de5146e 0xe40088273007a) (w 0x3400080150312 0x38540db402d800e 0x3e430d800515aa 0x9c42e807b08da))) (q (q (w 0x1c0008581004a 0x3400f802d0812 0x7e01e8d3a800b 0x3692012c0050002) (w 0x14012897d0042 0x362002c001001a 0x4002803b01d6 0x306c3fb8a008043)) (q (w 0x39c2048c290b02 0x55c0cb80330042 0x1c000800d000a 0x5402d86f0800b) (w 0x96000800f0043 0x39cc508804f12b5 0x9e6f082711bca 0x162009c0131a7a))))))) (q (q (q (q (q (q (w 0x5c18382a50bb6 0x431f80130002 0x1c0068025000a 0x1631f80048027) (w 0x6c004807110b9 0x336c4be8063120a 0x4c00285351c0a 0x940038001002e)) (q (w 0x93c21f8d3c800b 0x1a9421c869506be 0x5dc14f82e51376 0x29c0248031005e) (w 0x7440a78151076a 0x55c0cb80330fee 0x9400280e71852 0x16000800d000e))) (q (q (w 0x1e45484bf116d 0x11a004c18d0021 0x12008c0170112 0xa7c18340138c82) (w 0x28dc7398de514ba 0x3401c8273007a 0x400280090022 0x1dc002401b802a)) (q (w 0x940138a36804b 0x3400a80090036 0x400280110026 0x241200dc0050c8a) (w 0x46c0a780a70016 0x4c00d818d001a 0x5400080050012 0x191400b800502f6)))) (q (q (q (w 0x9cc52e400b800a 0x241470281d1053e 0x1904043801d1b4a 0x400a800d0012) (w 0x1914005801b000a 0x285c1c1400b800a 0x53c1a9829f014e 0x4e08b835d060e)) (q (w 0x3cc0668619048d 0x4400f817b0037 0x14004800b002e 0x292a008c0150002) (w 0xc0c003401d822e 0x63432080130bea 0x540048033032e 0x2c00e84090022))) (q (q (w 0x1e0068001000a 0x24003801b1a75 0x14005801d002a 0x1600286450002) (w 0x14061811705e9 0x600a80170002 0x2002c0170142 0xe3c6c240078c86)) (q (w 0xa14018802b038e 0x241c110839902b2 0x68400b84450232 0x71a004c0150002) (w 0x400b81190732 0x8c09284628017 0x2c03e847b0032 0x34408c8399007e))))) (q (q (q (q (w 0x40d080a3002e 0x26004800b802a 0x2bf40d3858f186d 0x346e98da5120a) (w 0x46400080a3002e 0x160400280030076 0x4600086470012 0x381457e80bf0395)) (q (w 0x21746e98cdb120a 0x27a009c0010146 0x4400980198c32 0x140018009000e) (w 0x2fc04640098002 0x2e026800a8023 0x7442b3806f0aa1 0x1ef43e287c117a2))) (q (q (w 0x3426487ab0f6e 0x4e00080a30012 0x336c48280111c09 0x28c0068dd3010e) (w 0x1c397885d0002 0x4600b80090a6a 0x15c02e401b8016 0x369470286a303a2)) (q (w 0xcc6e9808719b6 0x1cbc42e800d0036 0x5c0048535000e 0x191c00080a30016) (w 0xe5413a400b8002 0x19ec33b86950dde 0x1ef425f87c08037 0x2e6c00d85170e8e)))) (q (q (q (w 0x45421c830e8037 0x16045cd801b035a 0x28c006800b08da 0x163200dc0090002) (w 0x203c405897b076a 0x2e6c03d80130036 0x217423680070b16 0x28c006800b009a)) (q (w 0xcd2009c0090002 0x3c408581c704ce 0x123c1d580c9036e 0x27c2308b3306e2) (w 0x13442e846d0026 0x2c5cd8015002e 0x28c0048007001a 0x2600086470002))) (q (q (w 0x2400180190022 0x21f2004c0010016 0x2a24082815307ba 0x379466e8de7083a) (w 0x342788b0700ae 0xf9401b8009000e 0x240028c17002e 0x305c51b80290002)) (q (w 0x140048007001a 0x1562005c0010146 0x379c7398de50ace 0x4600080a3001a) (w 0x15c6d68cdd083a 0x2c60b8197001a 0x191c0028009000e 0x263c6d6400b8002)))))) (q (q (q (q (w 0x13c466e8de11ce6 0x4e00680010146 0x26004800b1a75 0x4051828f0019) (w 0x2c30c807a8017 0x176c1dd8a0f0006 0xf24481835f074e 0x544453802f0062)) (q (w 0x5c19d811b18e6 0x2400a80010316 0xc0028d3a8007 0x159c36a8c2c800b) (w 0x33746f38de501ee 0x21740038a37000a 0x3405180390042 0x2419d800309e2))) (q (q (w 0x5c07740058002 0x4c0048015018a 0xcec00a8b410092 0x1400180010012) (w 0x6e0018d3a8033 0x50403d80350025 0xc00280190036 0x3400080090676)) (q (w 0x2c1c0ba8afc8007 0x283c1dd800b08da 0x240c1af85db074e 0x229c01780310792) (w 0x5c19d811b02a2 0x3400a80090316 0x65c00080a30076 0x28c00740058006)))) (q (w 0x34ea005c03b0002 0x42007c0050282 0x346f08dad009e 0x2c2c0800f000e) (w 0x240018197000a 0x432480010c8e 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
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
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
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
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h55 h59 h61 h69 h95 h126 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573631 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4039,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u82 Z1009 82),(R u98 Z1942 98),Z3085⟩,⟨⟨Z400,Z4135,Z400,Z400⟩,Z1212,(R (R Z2219 u111 111) u123 123),Z3488⟩,⟨Z619,Z1400,Z2359,Z3773⟩,⟨Z804,Z1617,Z2693,Z3937⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4057,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u69 Z1069 69),(R u39 Z2021 39),(R u63 (R u61 Z3136 61) 63)⟩,⟨⟨Z498,(R Z4152 u126 126),Z498,Z498⟩,Z1239,Z2242,Z3572⟩,⟨Z671,Z1429,(R (R Z2460 u47 47) u64 64),Z3831⟩,⟨Z820,(R u34 (R u1 Z1669 1) 34),(R Z2751 u125 125),Z3958⟩⟩,⟨⟨⟨(R u69 Z282 69),Z4075,(R u69 Z282 69),(R u69 Z282 69)⟩,(R u82 Z1120 82),Z2093,(R u128 (R u127 Z3296 127) 128)⟩,⟨Z532,(R u18 Z1305 18),Z2270,Z3635⟩,⟨Z735,Z1478,(R u34 (R u18 Z2561 18) 34),Z3881⟩,⟨(R u82 Z910 82),(R u34 Z1800 34),(R (R Z2883 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u69 Z340 69),Z4117,(R u69 Z340 69),(R u69 Z340 69)⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3337⟩,⟨Z595,(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3706⟩,⟨Z782,Z1513,(R (R Z2645 u119 119) u123 123),Z3916⟩,⟨(R Z965 u81 81),Z1852,(R (R Z2961 u123 123) u125 125),Z4019⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1023,(R u98 Z1950 98),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z404,Z4139,Z404,Z404⟩,Z1216,Z2224,Z3496⟩,⟨(R Z643 u5 5),Z1404,Z2370,Z3789⟩,⟨Z808,(R (R Z1631 u31 31) u64 64),Z2699,Z3943⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4061,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,(R u18 Z1082 18),Z2053,(R u63 (R u61 Z3140 61) 63)⟩,⟨⟨Z513,Z4156,Z513,Z513⟩,Z1265,Z2253,Z3579⟩,⟨Z705,Z1437,(R u128 Z2477 128),Z3848⟩,⟨Z826,(R u98 Z1736 98),Z2767,Z3963⟩⟩,⟨⟨⟨Z300,Z4081,Z300,Z300⟩,Z1135,(R (R Z2114 u73 73) u97 97),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z557,(R u82 Z1319 82),Z2276,Z3644⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),Z3900⟩,⟨Z917,(R u34 Z1814 34),(R Z2908 u119 119),Z3981⟩⟩,⟨⟨⟨Z377,Z4122,Z377,Z377⟩,Z1184,Z2166,Z3388⟩,⟨Z601,Z1370,Z2330,Z3722⟩,⟨Z786,Z1525,Z2653,Z3922⟩,⟨(R u18 Z972 18),(R u69 Z1887 69),Z2977,Z4025⟩⟩⟩,⟨⟨⟨⟨Z141,Z4047,Z141,Z141⟩,Z1051,(R (R (R u39 Z1983 39) u47 47) u55 55),(R u128 Z3114 128)⟩,⟨⟨(R u1 Z420 1),Z4144,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1224,Z2230,Z3536⟩,⟨(R u69 Z652 69),Z1413,(R Z2380 u126 126),Z3794⟩,⟨Z812,(R u128 Z1648 128),Z2710,Z3947⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),Z4065,(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,(R u18 Z1094 18),(R Z2058 u103 103),(R u61 Z3184 61)⟩,⟨⟨Z520,Z4160,Z520,Z520⟩,(R (R Z1285 u73 73) u81 81),Z2258,Z3615⟩,⟨Z714,Z1444,Z2513,Z3861⟩,⟨(R u18 (R u1 Z836 1) 18),Z1746,Z2789,Z3967⟩⟩,⟨⟨⟨Z317,Z4091,Z317,Z317⟩,(R (R Z1155 u31 31) u55 55),(R u34 Z2125 34),Z3321⟩,⟨(R (R Z564 u67 67) u73 73),(R u82 Z1328 82),(R u61 Z2293 61),Z3680⟩,⟨(R (R Z774 u95 95) u111 111),(R (R Z1499 u95 95) u125 125),(R (R Z2619 u55 55) u59 59),Z3904⟩,⟨Z935,(R u98 Z1828 98),Z2922,Z3989⟩⟩,⟨⟨⟨Z385,Z4126,Z385,Z385⟩,Z1190,(R (R Z2193 u47 47) u59 59),Z3439⟩,⟨Z611,(R (R Z1390 u95 95) u123 123),Z2339,Z3759⟩,⟨Z790,Z1532,Z2664,Z3926⟩,⟨(R u18 Z983 18),(R u34 Z1910 34),Z2994,Z4029⟩⟩⟩,⟨⟨⟨⟨Z184,Z4051,Z184,Z184⟩,Z1058,(R u39 Z2014 39),(R u63 (R u61 Z3126 61) 63)⟩,⟨⟨Z460,Z4148,Z460,Z460⟩,Z1230,Z2236,Z3543⟩,⟨(R u69 Z659 69),Z1425,Z2448,Z3826⟩,⟨Z816,(R Z1653 u95 95),Z2745,Z3954⟩⟩,⟨⟨⟨(R u69 Z244 69),Z4071,(R u69 Z244 69),(R u69 Z244 69)⟩,(R u82 Z1109 82),Z2064,Z3195⟩,⟨⟨Z528,(R Z4164 u126 126),Z528,Z528⟩,(R u18 Z1293 18),Z2266,Z3619⟩,⟨Z720,(R u61 Z1457 61),(R (R Z2539 u81 81) u97 97),Z3868⟩,⟨(R u18 (R Z900 u2 2) 18),Z1780,(R Z2805 u126 126),Z3973⟩⟩,⟨⟨⟨(R Z321 u5 5),Z4099,(R Z321 u5 5),(R Z321 u5 5)⟩,Z1167,(R u98 Z2148 98),Z3327⟩,⟨Z588,Z1337,Z2309,Z3688⟩,⟨Z778,Z1503,Z2630,Z3912⟩,⟨Z950,(R u98 Z1839 98),Z2947,Z4011⟩⟩,⟨⟨⟨Z392,Z4130,Z392,Z392⟩,Z1200,Z2200,Z3463⟩,⟨Z615,Z1395,Z2344,Z3763⟩,⟨Z794,(R Z1548 u126 126),Z2679,Z3933⟩,⟨(R u82 Z999 82),(R u34 Z1922 34),(R Z3013 u126 126),(R Z4033 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z4040,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1011 82),(R u98 Z1943 98),Z3091⟩,⟨⟨Z401,Z4136,Z401,Z401⟩,Z1213,(R (R Z2221 u111 111) u123 123),Z3489⟩,⟨Z621,Z1401,Z2362,Z3774⟩,⟨Z805,(R (R Z1628 u31 31) u64 64),Z2695,Z3938⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4058,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1076,Z2028,(R u63 (R u61 Z3137 61) 63)⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4153,(R (R Z509 u66 66) u73 73),(R (R Z509 u66 66) u73 73)⟩,Z1241,Z2243,Z3575⟩,⟨Z702,Z1430,(R Z2461 u64 64),Z3832⟩,⟨Z821,(R u34 Z1723 34),(R (R Z2752 u119 119) u125 125),Z3959⟩⟩,⟨⟨⟨Z287,Z4076,Z287,Z287⟩,(R u82 Z1121 82),Z2096,(R u128 (R u127 Z3297 127) 128)⟩,⟨Z544,(R u18 Z1306 18),Z2272,Z3637⟩,⟨(R (R Z747 u31 31) u47 47),Z1479,(R u98 (R u82 Z2577 82) 98),Z3895⟩,⟨(R u82 Z912 82),(R u34 Z1803 34),(R (R Z2884 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u103 103),Z4119,(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3339⟩,⟨Z596,(R (R Z1366 u31 31) u59 59),(R Z2327 u125 125),Z3716⟩,⟨Z783,Z1514,(R (R Z2646 u119 119) u123 123),(R Z3917 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),(R u39 Z1866 39),(R (R Z2964 u123 123) u125 125),Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1027,Z1955,(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z405,(R Z4140 u126 126),Z405,Z405⟩,Z1217,Z2226,Z3517⟩,⟨(R u69 Z646 69),Z1406,(R Z2376 u126 126),Z3791⟩,⟨Z809,(R Z1632 u64 64),Z2700,Z3944⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),Z4062,(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,(R u18 Z1083 18),Z2055,(R u61 Z3149 61)⟩,⟨⟨Z515,(R Z4157 u126 126),Z515,Z515⟩,Z1268,Z2254,Z3602⟩,⟨Z707,Z1439,(R u128 Z2478 128),Z3854⟩,⟨Z827,(R u98 Z1737 98),Z2768,Z3964⟩⟩,⟨⟨⟨Z308,Z4083,Z308,Z308⟩,(R (R Z1151 u31 31) u55 55),(R (R Z2115 u73 73) u97 97),(R u128 (R Z3316 u126 126) 128)⟩,⟨(R (R Z559 u67 67) u73 73),(R u82 Z1322 82),Z2281,Z3661⟩,⟨Z751,(R (R Z1496 u95 95) u125 125),Z2594,Z3901⟩,⟨Z922,(R u34 Z1815 34),Z2912,Z3983⟩⟩,⟨⟨⟨Z378,(R Z4123 u126 126),Z378,Z378⟩,Z1186,Z2170,Z3395⟩,⟨Z605,Z1375,Z2331,Z3724⟩,⟨Z787,Z1527,Z2654,Z3923⟩,⟨(R u18 Z973 18),(R u69 Z1898 69),Z2978,Z4026⟩⟩⟩,⟨⟨⟨⟨Z146,Z4048,Z146,Z146⟩,(R u69 Z1052 69),(R (R (R u39 Z1984 39) u47 47) u55 55),(R u128 Z3115 128)⟩,⟨⟨(R u1 Z421 1),Z4145,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1225,Z2231,Z3539⟩,⟨(R u69 Z653 69),Z1421,(R Z2381 u126 126),Z3799⟩,⟨Z813,(R u128 Z1650 128),(R u61 Z2720 61),Z3951⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),Z4068,(R u69 (R u65 Z237 65) 69),(R u69 (R u65 Z237 65) 69)⟩,(R u82 Z1103 82),(R Z2060 u103 103),(R u61 Z3185 61)⟩,⟨⟨Z522,(R Z4161 u126 126),Z522,Z522⟩,(R (R Z1287 u73 73) u81 81),Z2259,Z3616⟩,⟨Z716,Z1447,Z2525,Z3864⟩,⟨(R u18 (R u1 Z838 1) 18),(R u39 Z1751 39),(R Z2800 u126 126),Z3970⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4093,(R u39 Z318 39),(R u39 Z318 39)⟩,Z1156,(R u34 Z2128 34),Z3323⟩,⟨Z565,(R u82 Z1329 82),(R u61 Z2295 61),Z3683⟩,⟨(R (R Z775 u95 95) u111 111),Z1500,(R (R Z2620 u55 55) u59 59),Z3908⟩,⟨Z936,(R u98 Z1829 98),(R u61 Z2931 61),Z3997⟩⟩,⟨⟨⟨Z386,Z4127,Z386,Z386⟩,Z1191,(R (R Z2195 u47 47) u59 59),Z3445⟩,⟨Z612,(R (R Z1392 u95 95) u123 123),Z2341,Z3760⟩,⟨Z791,Z1534,Z2665,Z3929⟩,⟨(R u18 Z985 18),(R u34 Z1911 34),Z2995,Z4030⟩⟩⟩,⟨⟨⟨⟨Z185,Z4054,Z185,Z185⟩,(R u69 Z1063 69),(R u39 Z2016 39),(R u63 (R u61 Z3127 61) 63)⟩,⟨⟨Z471,Z4149,Z471,Z471⟩,Z1231,Z2239,Z3559⟩,⟨Z660,Z1426,(R (R Z2456 u47 47) u64 64),Z3828⟩,⟨Z817,(R u34 (R u1 Z1663 1) 34),(R (R Z2747 u119 119) u125 125),Z3955⟩⟩,⟨⟨⟨(R u69 Z275 69),Z4072,(R u69 Z275 69),(R u69 Z275 69)⟩,(R u82 Z1113 82),Z2068,Z3197⟩,⟨⟨Z529,Z4165,Z529,Z529⟩,(R u18 Z1297 18),Z2267,Z3620⟩,⟨Z721,(R u61 Z1465 61),(R u34 (R u18 Z2551 18) 34),Z3872⟩,⟨(R u82 Z906 82),(R (R (R Z1794 u67 67) u97 97) u103 103),Z2859,Z3974⟩⟩,⟨⟨⟨(R u69 Z328 69),(R Z4101 u126 126),(R u69 Z328 69),(R u69 Z328 69)⟩,(R Z1176 u95 95),(R u98 Z2151 98),Z3328⟩,⟨Z590,Z1341,Z2320,Z3697⟩,⟨Z779,Z1504,Z2636,Z3913⟩,⟨Z952,(R u98 Z1840 98),Z2958,(R Z4015 u126 126)⟩⟩,⟨⟨⟨Z395,Z4131,Z395,Z395⟩,Z1202,Z2205,Z3464⟩,⟨Z616,Z1397,Z2345,Z3764⟩,⟨Z795,(R Z1551 u126 126),Z2680,Z3934⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R Z3016 u126 126),Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4041,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1012 82),(R u98 Z1948 98),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z402,Z4137,Z402,Z402⟩,Z1214,(R (R Z2222 u111 111) u123 123),Z3493⟩,⟨Z622,Z1402,Z2364,Z3784⟩,⟨Z806,(R (R Z1629 u31 31) u64 64),Z2696,(R Z3939 u126 126)⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z4059,(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,(R u18 Z1077 18),Z2031,(R u63 (R u61 Z3138 61) 63)⟩,⟨⟨(R (R Z510 u66 66) u73 73),Z4154,(R (R Z510 u66 66) u73 73),(R (R Z510 u66 66) u73 73)⟩,Z1260,Z2250,Z3577⟩,⟨Z703,Z1432,(R u128 Z2473 128),Z3842⟩,⟨Z822,(R u34 (R Z1729 u2 2) 34),Z2753,(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z288,Z4077,Z288,Z288⟩,Z1126,Z2102,(R u128 (R u127 Z3298 127) 128)⟩,⟨Z545,Z1311,Z2274,Z3639⟩,⟨(R (R Z748 u31 31) u47 47),Z1481,(R u98 (R u82 Z2583 82) 98),Z3896⟩,⟨(R u82 Z914 82),(R u34 Z1811 34),(R u128 Z2900 128),Z3979⟩⟩,⟨⟨⟨Z353,Z4120,Z353,Z353⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3341⟩,⟨Z598,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3719⟩,⟨Z784,Z1515,Z2647,Z3918⟩,⟨(R (R Z967 u67 67) u81 81),(R Z1877 u5 5),Z2965,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1038,(R (R (R u39 Z1979 39) u47 47) u55 55),(R u128 Z3108 128)⟩,⟨⟨(R u1 Z411 1),Z4141,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1218,Z2228,Z3524⟩,⟨Z647,Z1407,(R Z2378 u126 126),Z3792⟩,⟨Z810,(R u128 Z1645 128),(R u61 Z2708 61),Z3945⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),Z4063,(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,(R u18 Z1087 18),Z2056,(R u61 Z3182 61)⟩,⟨⟨Z518,Z4158,Z518,Z518⟩,Z1274,Z2256,Z3613⟩,⟨Z710,Z1440,(R Z2483 u111 111),Z3858⟩,⟨Z829,(R u98 Z1739 98),Z2782,Z3965⟩⟩,⟨⟨⟨(R u39 Z309 39),Z4085,(R u39 Z309 39),(R u39 Z309 39)⟩,(R (R Z1153 u31 31) u55 55),Z2117,Z3317⟩,⟨(R (R Z560 u67 67) u73 73),(R u82 Z1323 82),(R u61 Z2284 61),Z3665⟩,⟨(R Z772 u111 111),(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3902⟩,⟨Z924,(R u98 Z1826 98),(R u61 Z2918 61),Z3985⟩⟩,⟨⟨⟨Z380,Z4124,Z380,Z380⟩,Z1187,Z2179,Z3434⟩,⟨Z606,Z1381,Z2332,Z3756⟩,⟨Z788,Z1528,Z2655,Z3924⟩,⟨(R u18 Z981 18),Z1905,Z2981,Z4027⟩⟩⟩,⟨⟨⟨⟨Z159,(R Z4049 u126 126),Z159,Z159⟩,Z1053,Z2011,(R Z3121 u123 123)⟩,⟨⟨(R u1 Z423 1),Z4146,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1227,Z2233,Z3540⟩,⟨Z654,Z1423,Z2435,Z3800⟩,⟨Z814,(R u128 Z1651 128),Z2733,Z3952⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),Z4069,(R u69 (R u65 Z238 65) 69),(R u69 (R u65 Z238 65) 69)⟩,(R u82 Z1107 82),(R Z2061 u103 103),(R u61 Z3186 61)⟩,⟨⟨Z524,Z4162,Z524,Z524⟩,Z1288,Z2262,Z3617⟩,⟨Z718,(R u61 Z1454 61),(R (R Z2537 u81 81) u97 97),Z3865⟩,⟨(R u18 (R u1 Z840 1) 18),(R u39 Z1763 39),(R Z2801 u126 126),Z3971⟩⟩,⟨⟨⟨(R u39 Z319 39),Z4095,(R u39 Z319 39),(R u39 Z319 39)⟩,Z1158,(R u34 Z2134 34),Z3324⟩,⟨Z572,(R u82 Z1331 82),(R u61 Z2296 61),Z3684⟩,⟨(R (R Z776 u95 95) u111 111),Z1501,Z2623,Z3909⟩,⟨Z937,(R u98 Z1836 98),Z2932,Z4007⟩⟩,⟨⟨⟨Z389,Z4128,Z389,Z389⟩,Z1192,(R (R Z2196 u47 47) u59 59),Z3449⟩,⟨Z613,(R (R Z1393 u95 95) u123 123),Z2342,Z3761⟩,⟨Z792,Z1538,Z2670,Z3930⟩,⟨(R u82 Z997 82),(R u34 Z1912 34),Z3001,Z4031⟩⟩⟩,⟨⟨⟨⟨Z186,Z4055,Z186,Z186⟩,Z1064,(R u39 Z2019 39),(R u63 (R u61 Z3128 61) 63)⟩,⟨⟨Z472,Z4150,Z472,Z472⟩,Z1234,Z2240,Z3560⟩,⟨(R u69 Z664 69),Z1427,(R (R Z2458 u47 47) u64 64),Z3829⟩,⟨Z818,(R u34 (R u1 Z1666 1) 34),(R (R Z2748 u119 119) u125 125),Z3956⟩⟩,⟨⟨⟨(R u69 Z276 69),Z4073,(R u69 Z276 69),(R u69 Z276 69)⟩,(R u82 Z1115 82),Z2089,(R Z3203 u64 64)⟩,⟨⟨Z530,(R Z4166 u126 126),Z530,Z530⟩,(R u18 Z1299 18),Z2268,Z3632⟩,⟨Z723,(R u61 Z1466 61),(R u34 (R u18 Z2557 18) 34),Z3874⟩,⟨(R u82 Z907 82),(R (R (R Z1795 u67 67) u97 97) u103 103),(R (R Z2880 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨(R u69 Z329 69),Z4114,(R u69 Z329 69),(R u69 Z329 69)⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3333⟩,⟨Z593,Z1349,(R (R Z2323 u111 111) u125 125),Z3703⟩,⟨Z780,Z1510,(R (R Z2641 u119 119) u123 123),Z3914⟩,⟨Z961,(R u98 Z1841 98),(R (R Z2959 u123 123) u125 125),Z4017⟩⟩,⟨⟨⟨Z398,(R Z4132 u126 126),Z398,Z398⟩,Z1210,Z2211,Z3465⟩,⟨Z617,Z1398,Z2356,Z3765⟩,⟨Z796,(R Z1552 u126 126),Z2681,Z3935⟩,⟨(R u82 Z1007 82),(R u98 Z1936 98),(R Z3017 u126 126),Z4035⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z91 1),Z4042,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1021,(R u98 Z1949 98),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z403,Z4138,Z403,Z403⟩,Z1215,Z2223,Z3495⟩,⟨Z630,Z1403,Z2368,Z3787⟩,⟨Z807,(R (R Z1630 u31 31) u64 64),Z2697,Z3940⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z4060,(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,(R u18 Z1081 18),Z2052,(R u63 (R u61 Z3139 61) 63)⟩,⟨⟨Z512,Z4155,Z512,Z512⟩,Z1262,Z2252,Z3578⟩,⟨Z704,Z1436,(R u128 Z2475 128),Z3847⟩,⟨Z823,(R u98 Z1735 98),Z2755,Z3961⟩⟩,⟨⟨⟨Z293,(R Z4078 u126 126),Z293,Z293⟩,Z1129,(R (R Z2112 u73 73) u97 97),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z548,(R u82 Z1316 82),Z2275,Z3641⟩,⟨(R (R Z749 u31 31) u47 47),Z1490,(R u98 (R u82 Z2586 82) 98),Z3897⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),(R u34 Z1813 34),(R u128 Z2903 128),(R Z3980 u126 126)⟩⟩,⟨⟨⟨Z362,Z4121,Z362,Z362⟩,Z1182,(R u98 Z2161 98),Z3359⟩,⟨Z599,Z1369,Z2329,Z3721⟩,⟨Z785,Z1516,Z2652,Z3919⟩,⟨Z970,Z1886,Z2966,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4046,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1048 u5 5),(R (R (R u39 Z1982 39) u47 47) u55 55),(R u128 Z3110 128)⟩,⟨⟨(R u1 Z417 1),Z4142,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1222,Z2229,Z3525⟩,⟨Z648,Z1411,(R Z2379 u126 126),Z3793⟩,⟨Z811,(R u128 Z1647 128),(R u61 Z2709 61),Z3946⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R Z4064 u126 126),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,(R u18 Z1089 18),Z2057,(R u61 Z3183 61)⟩,⟨⟨Z519,Z4159,Z519,Z519⟩,(R (R Z1282 u73 73) u81 81),Z2257,Z3614⟩,⟨Z713,Z1442,Z2488,Z3860⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2783,Z3966⟩⟩,⟨⟨⟨(R u39 Z310 39),Z4087,(R u39 Z310 39),(R u39 Z310 39)⟩,(R (R Z1154 u31 31) u55 55),(R u34 Z2119 34),Z3318⟩,⟨(R (R Z562 u67 67) u73 73),(R u82 Z1325 82),(R u61 Z2286 61),Z3670⟩,⟨(R (R Z773 u95 95) u111 111),(R Z1498 u125 125),(R (R Z2616 u55 55) u59 59),Z3903⟩,⟨Z926,(R u98 Z1827 98),(R u61 Z2919 61),Z3987⟩⟩,⟨⟨⟨Z382,Z4125,Z382,Z382⟩,Z1189,(R (R Z2191 u47 47) u59 59),Z3437⟩,⟨Z607,(R (R Z1389 u95 95) u123 123),Z2333,Z3758⟩,⟨Z789,Z1529,Z2656,Z3925⟩,⟨(R u18 Z982 18),(R u34 Z1906 34),Z2990,Z4028⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),Z4050,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u69 Z1057 69),(R u39 Z2013 39),(R u63 (R u61 Z3125 61) 63)⟩,⟨⟨(R u1 Z424 1),Z4147,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1228,Z2235,Z3542⟩,⟨(R u69 Z658 69),Z1424,Z2446,Z3823⟩,⟨Z815,(R u128 Z1652 128),Z2736,Z3953⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z4070,(R u69 (R u65 Z239 65) 69),(R u69 (R u65 Z239 65) 69)⟩,(R u82 Z1108 82),(R Z2062 u103 103),(R u61 Z3187 61)⟩,⟨⟨Z525,Z4163,Z525,Z525⟩,(R u18 Z1290 18),Z2265,Z3618⟩,⟨Z719,(R u61 Z1456 61),(R (R Z2538 u81 81) u97 97),Z3866⟩,⟨(R u18 Z896 18),Z1770,(R Z2804 u126 126),Z3972⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4097,(R u39 Z320 39),(R u39 Z320 39)⟩,Z1161,(R u98 Z2145 98),Z3325⟩,⟨Z586,(R u82 Z1332 82),Z2307,Z3686⟩,⟨Z777,Z1502,Z2624,Z3911⟩,⟨Z948,(R u98 Z1837 98),Z2946,Z4009⟩⟩,⟨⟨⟨Z391,Z4129,Z391,Z391⟩,Z1197,Z2198,Z3460⟩,⟨Z614,Z1394,Z2343,Z3762⟩,⟨Z793,Z1540,Z2671,Z3931⟩,⟨(R u82 Z998 82),(R u34 Z1916 34),(R Z3012 u126 126),Z4032⟩⟩⟩,⟨⟨⟨⟨Z187,Z4056,Z187,Z187⟩,(R u69 Z1065 69),(R u39 Z2020 39),(R u63 (R u61 Z3135 61) 63)⟩,⟨⟨Z497,(R Z4151 u126 126),Z497,Z497⟩,Z1235,Z2241,Z3564⟩,⟨(R Z667 u73 73),Z1428,(R (R Z2459 u47 47) u64 64),Z3830⟩,⟨Z819,(R u34 (R u1 Z1668 1) 34),(R (R Z2750 u119 119) u125 125),Z3957⟩⟩,⟨⟨⟨(R u69 Z281 69),Z4074,(R u69 Z281 69),(R u69 Z281 69)⟩,(R u82 Z1119 82),Z2091,(R u128 (R u127 Z3295 127) 128)⟩,⟨⟨Z531,(R Z4167 u126 126),Z531,Z531⟩,(R u18 Z1303 18),Z2269,Z3633⟩,⟨Z724,(R u61 Z1467 61),(R u34 (R u18 Z2560 18) 34),Z3875⟩,⟨(R u82 Z909 82),Z1799,(R (R Z2881 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨Z334,Z4115,Z334,Z334⟩,(R Z1178 u119 119),(R u98 Z2154 98),Z3335⟩,⟨Z594,(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3704⟩,⟨Z781,Z1512,(R (R Z2642 u119 119) u123 123),Z3915⟩,⟨(R (R Z964 u67 67) u81 81),Z1850,(R (R Z2960 u123 123) u125 125),Z4018⟩⟩,⟨⟨⟨Z399,Z4134,Z399,Z399⟩,Z1211,(R (R Z2217 u111 111) u123 123),Z3467⟩,⟨Z618,Z1399,Z2357,Z3769⟩,⟨Z797,Z1606,Z2682,Z3936⟩,⟨(R u82 Z1008 82),(R u98 Z1937 98),Z3071,Z4036⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
