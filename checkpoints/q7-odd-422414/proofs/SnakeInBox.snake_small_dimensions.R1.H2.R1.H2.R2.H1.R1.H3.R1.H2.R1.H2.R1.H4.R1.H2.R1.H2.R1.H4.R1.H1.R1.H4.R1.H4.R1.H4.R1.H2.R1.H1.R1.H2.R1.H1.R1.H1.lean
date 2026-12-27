import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2576238 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 119857237147676) (lf 155655) (lf 155655)) (lf 88521357631641) (lf 12953551024) (lf 1071986469458493610)) (node (node (lf 1171471) (lf 102266795671606) (lf 1171471) (lf 1171471)) (lf 11342766217) (lf 13758980237) (lf 991347)) (node (node (lf 1237015) (lf 123159127523406) (lf 1237015) (lf 1237015)) (lf 62126769446959) (lf 66526426882073) (lf 3309861)) (node (lf 8043492070650799079562) (lf 100617260679318) (lf 9298167940976811344076) (lf 3539313))) (node (node (node (lf 2617434119) (lf 119857371365406) (lf 2617434119) (lf 2617434119)) (lf 106113677861009) (lf 1679561) (lf 9298226494919463764140)) (node (node (lf 113811198713999) (lf 12482797626) (lf 113811198713999) (lf 113811198713999)) (lf 102816082649227) (lf 6510207053) (lf 136905574121688)) (node (node (lf 100615985488007) (lf 16241279062) (lf 100615985488007) (lf 100615985488007)) (lf 132503030833297) (lf 1558296054712647754) (lf 3391803)) (node (lf 121508719730837) (lf 103916399648923) (lf 1585320401323098144) (lf 86871082516496))) (node (node (node (lf 110511187435657) (lf 1597475) (lf 110511187435657) (lf 110511187435657)) (lf 1466531) (lf 14564270279) (lf 1085498367919587504)) (node (node (lf 79724190736521) (lf 12885606464) (lf 79724190736521) (lf 79724190736521)) (lf 7315365933) (lf 133605361361107) (lf 139104060407996)) (node (node (lf 972861642219094152) (lf 133055940280416) (lf 972861642219094152) (lf 972861642219094152)) (lf 133603213615283) (lf 990912328639266970) (lf 3162443)) (node (lf 122606352326807) (lf 35738221912093) (lf 893029) (lf 133050571571216))) (node (node (node (lf 13624270987) (lf 16107462768) (lf 13624270987) (lf 13624270987)) (lf 56628540203047) (lf 129206375243915) (lf 133605831098546)) (node (node (lf 10403094675) (lf 15033983072) (lf 10403094675) (lf 10403094675)) (lf 1360113478899417102) (lf 16443449557) (lf 3490065)) (node (node (lf 87421711769739) (lf 16241279078) (lf 87421711769739) (lf 87421711769739)) (lf 12685058227) (lf 123709890978005) (lf 3490145)) (node (lf 18144022437905) (lf 139101174472861) (lf 1080992018976014504) (lf 10201374744)))) (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 88521357598865) (lf 1597507) (lf 68727060930667)) (node (node (lf 25840603750411) (lf 113261912113206) (lf 25840603750411) (lf 25840603750411)) (lf 15637749897) (lf 1062970472097464460) (lf 942183)) (node (node (lf 30238650327059) (lf 128656685744206) (lf 30238650327059) (lf 30238650327059)) (lf 62126769446929) (lf 53332287234073) (lf 3326247)) (node (lf 33537051025421) (lf 66524816023607) (lf 9298154428528259072156) (lf 3277175))) (node (node (node (lf 10134610055) (lf 10604036126) (lf 10134610055) (lf 10134610055)) (lf 7084274890716363292816) (lf 1876173) (lf 16175194287)) (node (node (lf 96217938911367) (lf 119859250413626) (lf 96217938911367) (lf 96217938911367)) (lf 6862972516324592599178) (lf 6510206993) (lf 136905574121688)) (node (node (lf 48929945346069) (lf 14630559834) (lf 48929945346069) (lf 48929945346069)) (lf 132504104607889) (lf 122610379350227) (lf 3350935)) (node (lf 8117414157133615939732) (lf 103366643826858) (lf 123709958095064) (lf 102264245534736))) (node (node (node (lf 1138699) (lf 13825761358) (lf 1138699) (lf 1138699)) (lf 1384611) (lf 14564270217) (lf 1990771)) (node (node (lf 720655664502898824) (lf 12885737536) (lf 720655664502898824) (lf 720655664502898824)) (lf 11611234445) (lf 1744981) (lf 3187075)) (node (node (lf 17044376608787) (lf 1876070) (lf 17044376608787) (lf 17044376608787)) (lf 133603213598867) (lf 68725987057755) (lf 3539279)) (node (lf 122606218076303) (lf 106115557187757) (lf 1941733) (lf 86871619387416))) (node (node (node (lf 7453250302387237781643) (lf 16644333688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 96218610196615) (lf 129207314768011) (lf 139104933028083)) (node (node (lf 12013723795) (lf 1597542) (lf 12013723795) (lf 12013723795)) (lf 97318524510351) (lf 16443416725) (lf 3375389)) (node (node (lf 120407060603027) (lf 133056611369066) (lf 120407060603027) (lf 120407060603027)) (lf 16443220149) (lf 139103053766869) (lf 3178857)) (node (lf 53328528793617) (lf 9298023808194401697964) (lf 1630362445917470794) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 138548935098396) (lf 1204363) (lf 1204363)) (lf 123705863954577) (lf 1630403) (lf 132507057873069)) (node (node (lf 87420906365067) (lf 12214640694) (lf 87420906365067) (lf 87420906365067)) (lf 58827831877675) (lf 122609439694991) (lf 843831)) (node (node (lf 47832447049751) (lf 138552290541646) (lf 47832447049751) (lf 47832447049751)) (lf 106114751783081) (lf 136903762026649) (lf 3506479)) (node (lf 121506840682651) (lf 94300641405253634983526424) (lf 15101321375) (lf 3375485))) (node (node (node (lf 13355901063) (lf 136350046027806) (lf 13355901063) (lf 13355901063)) (lf 8265006124671624741008) (lf 47834058006599) (lf 1080995317913600174)) (node (node (lf 6420178585566483398790) (lf 12483084346) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 1417261) (lf 7584096329) (lf 1711436585662906428)) (node (node (lf 88520954929289) (lf 131956025983066) (lf 88520954929289) (lf 88520954929289)) (lf 8855301943827497320592) (lf 121510733373595) (lf 3506497)) (node (lf 1302559) (lf 1548349) (lf 123709823844512) (lf 9664380944))) (node (node (node (lf 2885902347) (lf 14631067738) (lf 2885902347) (lf 2885902347)) (lf 1482921) (lf 58829979639883) (lf 7718199347)) (node (node (lf 792721505079361672) (lf 136352327729216) (lf 792721505079361672) (lf 792721505079361672)) (lf 15906250925) (lf 7852466261) (lf 3326211)) (node (node (lf 50029725442067) (lf 16241279077) (lf 50029725442067) (lf 50029725442067)) (lf 3825639475) (lf 68725718605853) (lf 3359067)) (node (lf 999887088878043278) (lf 139100906021045) (lf 6913024039) (lf 102264782405656))) (node (node (node (lf 95117487743115) (lf 105564793733166) (lf 95117487743115) (lf 95117487743115)) (lf 819747502366670982) (lf 630859) (lf 139104664576181)) (node (node (lf 14161436819) (lf 16241279043) (lf 14161436819) (lf 14161436819)) (lf 1071953480082866342) (lf 5839052823) (lf 3359007)) (node (node (lf 102815008776339) (lf 136355548954736) (lf 102815008776339) (lf 102815008776339)) (lf 31339772698647) (lf 139103053766813) (lf 3457387)) (node (lf 53328528777241) (lf 9298023808193998979228) (lf 131407546245347) (lf 86871887822876)))) (node (node (node (node (lf 1597587) (lf 105563719991326) (lf 1597587) (lf 1597587)) (lf 123705863938201) (lf 11953940565911115726914) (lf 139104396091565)) (node (node (lf 96216999387271) (lf 131953610063926) (lf 96216999387271) (lf 96216999387271)) (lf 96218878664843) (lf 1071970524325265550) (lf 8121131097)) (node (node (lf 87421443301511) (lf 1876054) (lf 87421443301511) (lf 87421443301511)) (lf 132504104607919) (lf 136903761928345) (lf 3326259)) (node (lf 121506840682645) (lf 1414163272303001626) (lf 1008928926708908190) (lf 3539325))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 417827) (lf 113263121064130) (lf 132507192107241)) (node (node (lf 7600842271574581174406) (lf 136351925076026) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 7315234859) (lf 50033618231379) (lf 139104664395965)) (node (node (lf 119307280490633) (lf 15369764960) (lf 119307280490633) (lf 119307280490633)) (lf 102816619602099) (lf 999920078253867210) (lf 3195205)) (node (lf 1288046537603203086) (lf 68723839311931) (lf 1053967672365564066) (lf 15369109520))) (node (node (node (lf 11476770955) (lf 835619) (lf 11476770955) (lf 11476770955)) (lf 1876149) (lf 120410416455883) (lf 134156727894226)) (node (node (lf 3422740499) (lf 704579) (lf 3422740499) (lf 3422740499)) (lf 8707709976289488486540) (lf 14564368595) (lf 3547567)) (node (node (lf 50029859659787) (lf 16912449637) (lf 50029859659787) (lf 50029859659787)) (lf 4094107701) (lf 53332555702301) (lf 3244381)) (node (lf 18144022470681) (lf 106115557138589) (lf 136905372803273) (lf 113259898847256))) (node (node (node (lf 112710479126669) (lf 11677777966) (lf 112710479126669) (lf 112710479126669)) (lf 7046766631) (lf 630797) (lf 9298276040563618513076)) (node (node (lf 99516339658901) (lf 16912449603) (lf 99516339658901) (lf 99516339658901)) (lf 1450033) (lf 53332287348809) (lf 3490079)) (node (node (lf 120409073901723) (lf 138555109113976) (lf 120409073901723) (lf 120409073901723)) (lf 100617260679318) (lf 123709890863261) (lf 3375473)) (node (lf 35736342700049) (lf 1441187618913386528) (lf 130307900137643) (lf 105563585773596))))) (node (node (node (node (node (lf 548871) (lf 123155772080156) (lf 548871) (lf 548871)) (lf 88521357631633) (lf 12953551008) (lf 1062978719843958954)) (node (node (lf 25840603766799) (lf 105565330604086) (lf 25840603766799) (lf 25840603766799)) (lf 15637749927) (lf 15906611405) (lf 991335)) (node (node (lf 17044108140563) (lf 13825253454) (lf 17044108140563) (lf 17044108140563)) (lf 62125695688721) (lf 66526963769429) (lf 3326245)) (node (lf 8043618171440365453450) (lf 35737953558581) (lf 8265136760400524181660) (lf 3309941))) (node (node (node (lf 9597689991) (lf 123155906297886) (lf 9597689991) (lf 9597689991)) (lf 123705863905425) (lf 1745097) (lf 9298240007367613317292)) (node (node (lf 96217938911371) (lf 13087752250) (lf 96217938911371) (lf 96217938911371)) (lf 129205167055019) (lf 7583948877) (lf 16712106216)) (node (node (lf 711652314142883974) (lf 16643981398) (lf 711652314142883974) (lf 711652314142883974)) (lf 106114751733905) (lf 1558296054712647706) (lf 3473723)) (node (lf 121508719730829) (lf 103916399583387) (lf 123710025212121) (lf 10939924496))) (node (node (node (lf 110512261177481) (lf 1335363) (lf 110512261177481) (lf 110512261177481)) (lf 1859747) (lf 15638012103) (lf 132507124990128)) (node (node (lf 97316511015053) (lf 119859653066816) (lf 97316511015053) (lf 97316511015053)) (lf 7315234829) (lf 133605361344659) (lf 1958111)) (node (node (lf 972865490711134344) (lf 136354475212896) (lf 972865490711134344) (lf 972865490711134344)) (lf 102816619585683) (lf 999919527894007962) (lf 3342667)) (node (lf 122606352326799) (lf 68723839311917) (lf 958565) (lf 136349106503696))) (node (node (node (lf 11476885643) (lf 16241279011) (lf 11476885643) (lf 11476885643)) (lf 56628003266567) (lf 129207314800843) (lf 2007157)) (node (node (lf 12013707411) (lf 1597541) (lf 12013707411) (lf 12013707411)) (lf 1360113478899384334) (lf 14564368533) (lf 3277079)) (node (node (lf 102815008792731) (lf 16643981414) (lf 102815008792731) (lf 102815008792731)) (lf 12148170901) (lf 123709890977997) (lf 3514795)) (node (lf 35736342749209) (lf 139100905971869) (lf 1117020815994978472) (lf 15369175064)))) (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 106113677910169) (lf 614467) (lf 110016382146554406048989228)) (node (node (lf 25840603750407) (lf 12214517814) (lf 25840603750407) (lf 25840603750407)) (lf 1044931881915957384) (lf 1695823) (lf 942167)) (node (node (lf 47830836371475) (lf 131955220676686) (lf 47830836371475) (lf 47830836371475)) (lf 106114751783085) (lf 66526963769369) (lf 3359023)) (node (lf 85837127663781805736280084) (lf 35737953542169) (lf 9298167940976408625308) (lf 3449251))) (node (node (node (lf 11208351879) (lf 128653464518686) (lf 11208351879) (lf 11208351879)) (lf 8264866511433774596240) (lf 1876181) (lf 16040943823)) (node (node (lf 113810124955783) (lf 123157785346106) (lf 113810124955783) (lf 113810124955783)) (lf 8633859947400709554314) (lf 7583948817) (lf 2072701)) (node (node (lf 48932092846103) (lf 15369715802) (lf 48932092846103) (lf 48932092846103)) (lf 7084346957107568115856) (lf 122610379350219) (lf 3375425)) (node (lf 8117414157133615939724) (lf 103366643826842) (lf 1013431976714764448) (lf 105562780467216))) (node (node (node (lf 1006739467) (lf 704547) (lf 1006739467) (lf 1006739467)) (lf 1417379) (lf 15638012041) (lf 7852679267)) (node (node (lf 792713258540826760) (lf 128655746220096) (lf 792713258540826760) (lf 792713258540826760)) (lf 15906218155) (lf 5973385299) (lf 3195139)) (node (node (lf 17044376608779) (lf 15705350250) (lf 17044376608779) (lf 17044376608779)) (lf 6863008549520194945170) (lf 53332555816989) (lf 3162451)) (node (lf 122606218043535) (lf 106115557187741) (lf 2007269) (lf 10200834072))) (node (node (node (lf 1155085) (lf 16912449571) (lf 1155085) (lf 1155085)) (lf 100616656707719) (lf 8043708269824413548682) (lf 136905641320661)) (node (node (lf 14161207443) (lf 15705071722) (lf 14161207443) (lf 14161207443)) (lf 97318524477583) (lf 5973401683) (lf 3391773)) (node (node (lf 102814874558603) (lf 136355146301546) (lf 102814874558603) (lf 102814874558603)) (lf 16443154581) (lf 121510733455517) (lf 3211625)) (node (lf 53330676293663) (lf 9298023808194401697948) (lf 1630362445917470762) (lf 133051108442136)))) (node (node (node (node (lf 1335435) (lf 10940039198) (lf 1335435) (lf 1335435)) (lf 123708011454623) (lf 1663171) (lf 139104127639757)) (node (node (lf 96216999387275) (lf 15369420854) (lf 96216999387275) (lf 96216999387275)) (lf 32438747488267) (lf 131405532684431) (lf 712759)) (node (node (lf 84023517546404981246148614) (lf 14630469718) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 97318524493969) (lf 136904298930377) (lf 3522863)) (node (lf 86322065875085) (lf 1531963) (lf 14967070927) (lf 3391869))) (node (node (node (lf 13356032135) (lf 138549069316126) (lf 13356032135) (lf 13356032135)) (lf 8265006124671490523280) (lf 56630687948871) (lf 1974385)) (node (node (lf 7600770206283894702214) (lf 128655343566906) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 3288703019) (lf 6510157841) (lf 1711436585126035516)) (node (node (lf 119307817394327) (lf 133055537627226) (lf 119307817394327) (lf 119307817394327)) (lf 8855301943827497287824) (lf 122610245066955) (lf 3522881)) (node (lf 1288047087694594070) (lf 35738222026805) (lf 1859683) (lf 119856431841296))) (node (node (node (lf 5033385995) (lf 15033720928) (lf 5033385995) (lf 5033385995)) (lf 1876137) (lf 99739700883462732043010058) (lf 134706483716275)) (node (node (lf 1543675923) (lf 138551351017536) (lf 1543675923) (lf 1543675923)) (lf 12684992653) (lf 5973385237) (lf 3350935)) (node (node (lf 50031738724379) (lf 16242221170) (lf 50031738724379) (lf 50031738724379)) (lf 4094074931) (lf 68725987057749) (lf 3391835)) (node (lf 999887088878010510) (lf 103916399599773) (lf 6912794663) (lf 105563317338136))) (node (node (node (lf 112709673787531) (lf 13087653934) (lf 112709673787531) (lf 112709673787531)) (lf 1384489) (lf 7315497035) (lf 139104933028053)) (node (node (lf 1220629) (lf 16241942642) (lf 1220629) (lf 1220629)) (lf 1071953480082866318) (lf 12617969311018801217558) (lf 3408159)) (node (node (lf 120407194820755) (lf 138554572243056) (lf 120407194820755) (lf 120407194820755)) (lf 3825655847) (lf 139103322218709) (lf 3539307)) (node (lf 35736342732817) (lf 1581121) (lf 131407546245323) (lf 10940022812)))) (node (node (node (node (lf 873787397950750854) (lf 13087522846) (lf 873787397950750854) (lf 873787397950750854)) (lf 106113677893777) (lf 1646787) (lf 132507057627309)) (node (node (lf 113809185431687) (lf 136351656640566) (lf 113809185431687) (lf 113809185431687)) (lf 129204361732267) (lf 1071978770998050958) (lf 8121131065)) (node (node (lf 100615985504407) (lf 835670) (lf 100615985504407) (lf 100615985504407)) (lf 132503030849681) (lf 1117015867454554312) (lf 3178809)) (node (lf 103914654638221) (lf 1414163272302936090) (lf 1843297) (lf 3383707))) (node (node (node (lf 92918464454791) (lf 12482723875) (lf 92918464454791) (lf 92918464454791)) (lf 811043) (lf 109964519030918) (lf 132507192074417)) (node (node (lf 7600842271574514024582) (lf 138550948364346) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 4094042157) (lf 63228026216531) (lf 139104597410012)) (node (node (lf 720660063086346376) (lf 15033221216) (lf 720660063086346376) (lf 720660063086346376)) (lf 100617462112403) (lf 8191345281055680184474) (lf 3227973)) (node (lf 88521357615255) (lf 68723570860061) (lf 1089996469384528034) (lf 9664512016))) (node (node (node (lf 13624254603) (lf 1335398) (lf 13624254603) (lf 13624254603)) (lf 1026919682631073954) (lf 129206509478091) (lf 134156727894194)) (node (node (lf 3422773267) (lf 1597526) (lf 3422773267) (lf 3422773267)) (lf 1433647) (lf 14832804051) (lf 3383707)) (node (node (lf 50031738740763) (lf 16913309820) (lf 50031738740763) (lf 50031738740763)) (lf 3825639445) (lf 68725987057693) (lf 3318163)) (node (lf 18144022470673) (lf 139101174472885) (lf 136905372803241) (lf 10201251864))) (node (node (node (lf 112711552966797) (lf 131953073193006) (lf 112711552966797) (lf 112711552966797)) (lf 3825606697) (lf 7315496973) (lf 9150688575524852891828)) (node (node (lf 117108525703317) (lf 16913031292) (lf 117108525703317) (lf 117108525703317)) (lf 35737416622125) (lf 66526963769431) (lf 3522847)) (node (lf 120409073868947) (lf 12282380454) (lf 139103322218653) (lf 3408241)) (node (lf 53328528744465) (lf 1441187618644951072) (lf 131407411962027) (lf 13087506460))))) (node (node (node (node (node (lf 155659) (lf 15369207836) (lf 155659) (lf 155659)) (lf 106113677910173) (lf 106115489988768) (lf 1071985919098699946)) (node (node (lf 43432789811215) (lf 12214362166) (lf 43432789811215) (lf 43432789811215)) (lf 11879653513) (lf 14832738445) (lf 991319)) (node (node (lf 17044108140551) (lf 15369617486) (lf 17044108140551) (lf 17044108140551)) (lf 62126769446957) (lf 53332287332377) (lf 3162407)) (node (lf 8043618172539877081226) (lf 35737953558569) (lf 9298167940976811344028) (lf 3342709))) (node (node (node (lf 10134560903) (lf 10604027934) (lf 10134560903) (lf 10134560903)) (lf 123708011454617) (lf 1876169) (lf 16175194347)) (node (node (lf 113810124955787) (lf 113262180548666) (lf 113810124955787) (lf 113810124955787)) (lf 129204361715851) (lf 6510207049) (lf 16712106200)) (node (node (lf 819742003801809042) (lf 16912449622) (lf 819742003801809042) (lf 819742003801809042)) (lf 132504104607913) (lf 1558296054712582170) (lf 3506491)) (node (lf 6936696433977169445004) (lf 102816351084699) (lf 123710025179297) (lf 95667175669776))) (node (node (node (lf 900812294115631238) (lf 1597603) (lf 900812294115631238) (lf 900812294115631238)) (lf 434221) (lf 13490512009) (lf 132507124957360)) (node (node (lf 97316510998665) (lf 123158187999296) (lf 97316510998665) (lf 97316510998665)) (lf 11879686315) (lf 981901281160872082) (lf 1949918)) (node (node (lf 972865490711117960) (lf 138553498501216) (lf 972865490711117960) (lf 972865490711117960)) (lf 133603213631667) (lf 1810525) (lf 3359055)) (node (lf 87421577519247) (lf 68723839311901) (lf 1876195) (lf 138548129792016))) (node (node (node (lf 13624369291) (lf 16241680498) (lf 13624369291) (lf 13624369291)) (lf 88859811120682653817520134) (lf 120410416439435) (lf 68727597867123)) (node (node (lf 14161191059) (lf 1876163) (lf 14161191059) (lf 14161191059)) (lf 1360112928808026126) (lf 16443482325) (lf 3162395)) (node (node (lf 120407194837147) (lf 16912449638) (lf 120407194837147) (lf 120407194837147)) (lf 16443154611) (lf 139103322218715) (lf 3539297)) (node (lf 53328528793625) (lf 139100905906333) (lf 1925227) (lf 10201382936)))) (node (node (node (node (lf 1335431) (lf 133051376877596) (lf 1335431) (lf 1335431)) (lf 123705863954585) (lf 680003) (lf 139104396091627)) (node (node (lf 43432789794823) (lf 119858981978166) (lf 43432789794823) (lf 43432789794823)) (lf 1400875) (lf 5302214671) (lf 942135)) (node (node (lf 30238650327047) (lf 133054732320846) (lf 30238650327047) (lf 30238650327047)) (lf 97318524526737) (lf 136904298930389) (lf 3408175)) (node (lf 85837127663781805736280076) (lf 66524816023605) (lf 15101321435) (lf 3187075))) (node (node (node (lf 13355835527) (lf 131951999451166) (lf 13355835527) (lf 13355835527)) (lf 8265006124671624773784) (lf 1026937276964864194) (lf 16040943791)) (node (node (lf 113811198697607) (lf 12483076154) (lf 113811198697607) (lf 113811198697607)) (lf 8633913990596238000266) (lf 7584096333) (lf 1711436585663037532)) (node (node (lf 88520954929301) (lf 14630568026) (lf 88520954929301) (lf 88520954929301)) (lf 8855301943827497320616) (lf 122610379350171) (lf 3408193)) (node (lf 8117414155484147122316) (lf 103366643761306) (lf 123709958095008) (lf 13087408144))) (node (node (node (lf 2885787659) (lf 1335382) (lf 2885787659) (lf 2885787659)) (lf 1482915) (lf 1044953874296258696) (lf 7852679219)) (node (node (lf 792721505079378060) (lf 131954281152576) (lf 792721505079378060) (lf 792721505079378060)) (lf 12685025453) (lf 7852433491) (lf 3227907)) (node (node (lf 32437673631771) (lf 16107044965) (lf 32437673631771) (lf 32437673631771)) (lf 8929061900174174208146) (lf 68725718605909) (lf 3424599)) (node (lf 720663361889681550) (lf 139101174472891) (lf 7047274595) (lf 10939990040))) (node (node (node (lf 9887797121270329483274) (lf 16912769148) (lf 9887797121270329483274) (lf 9887797121270329483274)) (lf 100617059360903) (lf 8634004080183119200394) (lf 136905641320629)) (node (node (lf 12013756563) (lf 16107044931) (lf 12013756563) (lf 12013756563)) (lf 131403519221927) (lf 5973401623) (lf 3490077)) (node (node (lf 120407060603019) (lf 138554169589866) (lf 120407060603019) (lf 120407060603019)) (lf 1098981675319574676) (lf 139103053766861) (lf 3359083)) (node (lf 18143888220177) (lf 9298023808194401632412) (lf 1630362445917274154) (lf 136349643374616)))) (node (node (node (node (lf 1597579) (lf 100066161770526) (lf 1597579) (lf 1597579)) (lf 88521223381137) (lf 1728707) (lf 139104127639725)) (node (node (lf 113809185431691) (lf 12214648886) (lf 113809185431691) (lf 113809185431691)) (lf 58827831894059) (lf 1071978770998051014) (lf 13798705061769037660214)) (node (node (lf 87421443301523) (lf 15033172054) (lf 87421443301523) (lf 87421443301523)) (lf 132503030849705) (lf 123709622395033) (lf 3162419)) (node (lf 103914386186389) (lf 11584825526706189451290) (lf 14967070879) (lf 3416479))) (node (node (node (lf 7305658333200028598407) (lf 11678277678) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 1335331) (lf 47834057990151) (lf 7584194609)) (node (node (lf 7600842263877932630150) (lf 131953878499386) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 4094009387) (lf 7584096273) (lf 14020088509751603462204)) (node (node (lf 119307280507017) (lf 136354072559706) (lf 119307280507017) (lf 119307280507017)) (lf 1466419) (lf 122610245066907) (lf 3547567)) (node (lf 1288047087694594062) (lf 35738222026797) (lf 63229100089443) (lf 123154966773776))) (node (node (node (lf 9597722763) (lf 1335397) (lf 9597722763) (lf 9597722763)) (lf 1482925) (lf 99740291179273090748661770) (lf 134706483585203)) (node (node (lf 3422724115) (lf 13825065027) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 7852499029) (lf 3482023)) (node (node (lf 32437673615379) (lf 16643981413) (lf 32437673615379) (lf 32437673615379)) (lf 3557187605) (lf 53332555767837) (lf 3490139)) (node (lf 999886538786652302) (lf 139100906021037) (lf 1908841) (lf 10201096216))) (node (node (node (lf 112710479093899) (lf 11677646894) (lf 112710479093899) (lf 112710479093899)) (lf 3288670247) (lf 761933) (lf 139104933028021)) (node (node (lf 15944596496403) (lf 16643981379) (lf 15944596496403) (lf 15944596496403)) (lf 1071953480082833550) (lf 1777753) (lf 3440927)) (node (node (lf 102815008776331) (lf 136355683172466) (lf 102815008776331) (lf 102815008776331)) (lf 3825655831) (lf 123709890928797) (lf 3309933)) (node (lf 53328528777233) (lf 1441187618913452080) (lf 130307900334283) (lf 100066027552796)))) (node (node (node (node (lf 1105927) (lf 113260301500446) (lf 1105927) (lf 1105927)) (lf 123705863938193) (lf 1679555) (lf 139104127393965)) (node (node (lf 96217938927759) (lf 138550679928886) (lf 96217938927759) (lf 96217938927759)) (lf 102815948431499) (lf 1071978770998018190) (lf 8120901689)) (node (node (lf 100615582834823) (lf 15704342614) (lf 100615582834823) (lf 100615582834823)) (lf 106114751766673) (lf 1008925627771322520) (lf 3211577)) (node (lf 121508719763613) (lf 1414162721943142426) (lf 6510321753) (lf 83572547584016))) (node (node (node (lf 110511187370119) (lf 12483584058) (lf 110511187370119) (lf 110511187370119)) (lf 1368227) (lf 729161) (lf 132507057856689)) (node (node (lf 1187857) (lf 13087801408) (lf 1187857) (lf 1187857)) (lf 3288702989) (lf 50033618214931) (lf 139104597409980)) (node (node (lf 7969714099905612644488) (lf 128657893703776) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 133602945179827) (lf 999920078253867162) (lf 3293509)) (node (lf 122606352326811) (lf 35738221977629) (lf 827491) (lf 128652524994576))) (node (node (node (lf 10403045515) (lf 15704809578) (lf 10403045515) (lf 10403045515)) (lf 1368103) (lf 129207314784459) (lf 134156727763122)) (node (node (lf 5570453523) (lf 14630469699) (lf 5570453523) (lf 5570453523)) (lf 11142049619144025096206) (lf 16443416787) (lf 3211529)) (node (node (lf 85232590957988797898440714) (lf 15704342630) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (lf 7852204085) (lf 68725718556701) (lf 3375457)) (node (lf 35736342749213) (lf 106115557073053) (lf 132506789159081) (lf 119856968712216))) (node (node (node (lf 918828891648401546) (lf 136351119769646) (lf 918828891648401546) (lf 918828891648401546)) (lf 3825541129) (lf 14832738507) (lf 9298262528114529304756)) (node (node (lf 954862087250813074) (lf 13825130574) (lf 954862087250813074) (lf 954862087250813074)) (lf 35737416622121) (lf 53332287348761) (lf 3178789)) (node (lf 120409073868939) (lf 12282380438) (lf 139103053717661) (lf 3457393)) (node (lf 53330676293657) (lf 106115557105825) (lf 1071986469458690250) (lf 113260167282716))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 10469818396) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 123705863954589) (lf 12953452704) (lf 1941613)) (node (node (lf 43433863553039) (lf 13087719478) (lf 43433863553039) (lf 43433863553039)) (lf 15637815465) (lf 15906480269) (lf 991287)) (node (node (lf 47830836387863) (lf 13825261646) (lf 47830836387863) (lf 47830836387863)) (lf 62126769446953) (lf 66526963769417) (lf 3211559)) (node (lf 1286173) (lf 35737953558553) (lf 9298167940976811278492) (lf 3252619))) (node (node (node (lf 11208302727) (lf 15369224222) (lf 11208302727) (lf 11208302727)) (lf 123708011454609) (lf 1745101) (lf 16175194319)) (node (node (lf 113811198697611) (lf 12482953274) (lf 113811198697611) (lf 113811198697611)) (lf 129205167022219) (lf 7584096335) (lf 16712007896)) (node (node (lf 1253401) (lf 123159932829786) (lf 1253401) (lf 1253401)) (lf 132503030800529) (lf 1558295504352788506) (lf 3522875)) (node (lf 8117288054694580748428) (lf 846779546229620890) (lf 123709890961569) (lf 100065222246416))) (node (node (node (lf 900812294652502150) (lf 13825064995) (lf 900812294652502150) (lf 900812294652502150)) (lf 10773348927599370633250) (lf 15638143177) (lf 132506990739632)) (node (node (lf 6493974569610265067656) (lf 15369502784) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992683) (lf 1089987672217763986) (lf 3162371)) (node (node (lf 1269787) (lf 835685) (lf 1269787) (lf 1269787)) (lf 133602945163411) (lf 53332555817045) (lf 3457359)) (node (lf 122606218076311) (lf 106115557187765) (lf 1908965) (lf 85772107743256))) (node (node (node (lf 13624500363) (lf 16643981347) (lf 13624500363) (lf 13624500363)) (lf 100617059377319) (lf 129206509461643) (lf 112434528969722038816768052)) (node (node (lf 10403111059) (lf 835651) (lf 10403111059) (lf 10403111059)) (lf 97318524510375) (lf 14832803989) (lf 3244315)) (node (node (lf 102814874558611) (lf 131957099724906) (lf 102814874558611) (lf 102814874558611)) (lf 12685058197) (lf 123709890977949) (lf 3342691)) (node (lf 35736342749201) (lf 7084401006900703232156) (lf 59930564976683) (lf 128653061865496)))) (node (node (node (node (lf 1597575) (lf 136349911810076) (lf 1597575) (lf 1597575)) (lf 106113677910161) (lf 811075) (lf 132507057873101)) (node (node (lf 43433863667727) (lf 123157516910646) (lf 43433863667727) (lf 43433863667727)) (lf 32438747504683) (lf 1504245711217672206) (lf 843863)) (node (node (lf 47830836371463) (lf 136353267253326) (lf 47830836371463) (lf 47830836371463)) (lf 132503030849709) (lf 123709622493337) (lf 3457327)) (node (lf 88521223397525) (lf 66524816023593) (lf 15101321423) (lf 3219847))) (node (node (node (lf 11208417415) (lf 133051511095326) (lf 11208417415) (lf 11208417415)) (lf 8265006124671624773776) (lf 1630279) (lf 16040714415)) (node (node (lf 113811198828687) (lf 15369453626) (lf 113811198828687) (lf 113811198828687)) (lf 8633913991695749628042) (lf 6510190609) (lf 1711436585663037500)) (node (node (lf 119307280507029) (lf 128657491050586) (lf 119307280507029) (lf 119307280507029)) (lf 8855234388183685070992) (lf 121510733439131) (lf 3473729)) (node (lf 8117414157133615890572) (lf 102816283967642) (lf 123709958062240) (lf 113259361976336))) (node (node (node (lf 1812062219) (lf 14630469667) (lf 1812062219) (lf 1812062219)) (lf 1417385) (lf 1663051) (lf 64329148424243)) (node (node (lf 792721505079378056) (lf 133053792796736) (lf 792721505079378056) (lf 792721505079378056)) (lf 11879686285) (lf 5704933397) (lf 3260675)) (node (node (lf 50029859676187) (lf 16108003440) (lf 50029859676187) (lf 50029859676187)) (lf 1482805) (lf 68725718605901) (lf 3539287)) (node (lf 999887088878043286) (lf 103916399665309) (lf 7047274535) (lf 100065759117336))) (node (node (node (lf 86321394720907) (lf 100067235512366) (lf 86321394720907) (lf 86321394720907)) (lf 783718705347707014) (lf 8634058123378647646346) (lf 139104664576213)) (node (node (lf 14161240211) (lf 16107724912) (lf 14161240211) (lf 14161240211)) (lf 792729753094504590) (lf 5839151127) (lf 3522845)) (node (node (lf 120409073885339) (lf 133057014022256) (lf 120409073885339) (lf 120409073885339)) (lf 1499191) (lf 121510733389981) (lf 3391851)) (node (lf 35736342732825) (lf 9298010295745849426076) (lf 1630361895557480490) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 102265185058846) (lf 1335443) (lf 1335443)) (lf 106113677893785) (lf 1859779) (lf 139104396091597)) (node (node (lf 87420906365063) (lf 128655075131446) (lf 87420906365063) (lf 87420906365063)) (lf 102816082665643) (lf 999912930287337614) (lf 2039929)) (node (node (lf 100615582834835) (lf 827478) (lf 100615582834835) (lf 100615582834835)) (lf 106114751783057) (lf 136904298930329) (lf 3195187)) (node (lf 121506572230797) (lf 1414163272303001642) (lf 14966972575) (lf 3506557))) (node (node (node (lf 9740205152083657170950) (lf 12214255651) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 319523) (lf 113812943986823) (lf 1657386792527921200)) (node (node (lf 7600842271574581174410) (lf 133053390143546) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 3020251149) (lf 1728595) (lf 139104664527037)) (node (node (lf 119307817394325) (lf 138553095848026) (lf 119307817394325) (lf 119307817394325)) (lf 92487031301390908245950482) (lf 122610245001371) (lf 3178821)) (node (lf 1288047087694561294) (lf 35738222026781) (lf 106994141352965631956762658) (lf 9664503824))) (node (node (node (lf 10403029131) (lf 1876131) (lf 10403029131) (lf 10403029131)) (lf 1876141) (lf 99740291233316286277107722) (lf 133605898215603)) (node (node (lf 1812127763) (lf 13826023502) (lf 1812127763) (lf 1812127763)) (lf 15906218125) (lf 7852433429) (lf 3514795)) (node (node (lf 32437673615371) (lf 16644874360) (lf 32437673615371) (lf 32437673615371)) (lf 7852171315) (lf 68725987057741) (lf 3539291)) (node (lf 1318945) (lf 139100906021021) (lf 108807751456828358694338600) (lf 13087473688))) (node (node (node (lf 95118293082253) (lf 123156980039726) (lf 95118293082253) (lf 95118293082253)) (lf 3825541159) (lf 893005) (lf 136905641074869)) (node (node (lf 86321931657363) (lf 16644595832) (lf 86321931657363) (lf 86321931657363)) (lf 1071952929991475342) (lf 53332287348821) (lf 3473695)) (node (node (lf 120407194820747) (lf 138554706460786) (lf 120407194820747) (lf 120407194820747)) (lf 100617327796375) (lf 139103322218701) (lf 3285391)) (node (lf 53330676293661) (lf 1441187618913452064) (lf 130307900334251) (lf 102265050841116)))) (node (node (node (node (lf 1543626759) (lf 10603905054) (lf 1543626759) (lf 1543626759)) (lf 123708011454621) (lf 1745091) (lf 8855504637150434525356)) (node (node (lf 113810124972175) (lf 105565599039546) (lf 113810124972175) (lf 113810124972175)) (lf 129205167038635) (lf 8781650092016033906830) (lf 136905641238745)) (node (node (lf 100615985488019) (lf 16107044950) (lf 100615985488019) (lf 100615985488019)) (lf 132504104607917) (lf 1794139) (lf 3359035)) (node (lf 121506572181645) (lf 103916399648939) (lf 6510321697) (lf 85771570872336))) (node (node (node (lf 92919001391241) (lf 12886237248) (lf 92919001391241) (lf 92919001391241)) (lf 1400995) (lf 860233) (lf 132507124990184)) (node (node (lf 82208726765350394861289480) (lf 113262583201856) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 7315267629) (lf 102158438002440724053245970) (lf 139104597278908)) (node (node (lf 972865490711134356) (lf 131956428636256) (lf 972865490711134356) (lf 972865490711134356)) (lf 102816485367955) (lf 999920078253801626) (lf 3342661)) (node (lf 88521357582479) (lf 68723839311925) (lf 860261) (lf 131951059927056))) (node (node (node (lf 11476787339) (lf 16107044899) (lf 11476787339) (lf 11476787339)) (lf 56628003282983) (lf 120410282221707) (lf 1099011914909499570)) (node (node (lf 10134659219) (lf 14631329882) (lf 10134659219) (lf 10134659219)) (lf 1360113478899417126) (lf 14832836821) (lf 3244301)) (node (node (lf 87421711769747) (lf 16107044966) (lf 87421711769747) (lf 87421711769747)) (lf 7852236853) (lf 105180088500219139439820828) (lf 3408225)) (node (lf 53328528793629) (lf 139101174472877) (lf 136904835670185) (lf 123155503644696))) (node (node (node (lf 918828892453707914) (lf 138550143057966) (lf 918828892453707914) (lf 918828892453707914)) (lf 11879653543) (lf 15906480331) (lf 9298276040562678857908)) (node (node (lf 954862087519248530) (lf 119860592590926) (lf 954862087519248530) (lf 954862087519248530)) (lf 35737416622097) (lf 48934106505241) (lf 3195173)) (node (lf 6862900449933387776138) (lf 12282282134) (lf 139103053652125) (lf 3482023)) (node (lf 53330676293649) (lf 106115489988768) (lf 1071986469458690218) (lf 10469687324))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25ee3da830310ed 0x21c6181830910e1 0x21c43d283010f55 0x21c6253890e8f4b) (w 0x1cac4bec79b0de1 0x260602f849a92ff 0xfe24c1c79b0e55 0x261e0d9898592fe)) (q (w 0x1cca4c4c15b0365 0x1b5c39847338db2 0xeaa4c5c6f907f6 0x1e6c385498d828e) (w 0x26464be875c931f 0x1e6c38f4993836e 0x257c25a87ba8e3f 0x20b425a87a0932b))) (q (q (w 0x1cf43ad8700932f 0x266e20c8999848e 0x14e24c1c9830e15 0x105c2fe499d88c6) (w 0x17424d499f8826 0x1bee36c86fa9343 0xbda370c7630dc1 0xa341d649a38546)) (q (w 0x1c2c0da82e1028e 0x1f0a378c6db0de2 0x9b41bf49a5896a 0x263c3bc49a7823a) (w 0x26a6015849c8ef3 0x26ae387877f0ded 0xdf24d6c11706f9 0x9741c049af8202)))) (q (q (q (w 0x1a0c342891a9363 0x258c34789229367 0x56c0da49639366 0x226a4dbc1eb136b) (w 0x222a4dcc6850d26 0x1a1e4dc89230d0e 0x1ed24ddc29505c1 0x6a4dec1eb03ce)) (q (w 0x74a4dfc2410692 0x1e3438a49c18422 0x91c19b86fd0e2b 0x27161dc83f49387) (w 0x9ba4e3c027008d 0x18430049c98066 0x26ac0da49cb85e6 0x6d41d8898c939b))) (q (q (w 0x1b5439586f707ee 0x1b6e385870f0db6 0x1c2e16382cb0d79 0xe5c4e7c71f0e55) (w 0x27460f583b907ee 0x16b24e9c60d0c7d 0x1e1c39d49d58b1a 0x157e2af84190eb2)) (q (w 0x6da39dc6690cb9 0x16ba3acc3f912fe 0x1e543af49d78a2a 0x46c44549d98f26) (w 0x213400d49db839e 0x277e05189dd91b6 0x1cc43b0c7630ec1 0x1d1e3bf874693c3))))) (q (q (q (q (w 0x172c4ab85170d51 0xc9420346a98b8e 0x1e4c3ca872c93c7 0x5a40b6801a93cb) (w 0x1d463cd875093cf 0x1b5c39249e98eba 0x27b63ca872093d7 0x27ac3aa49ef8de6)) (q (w 0x20f44f388a893d7 0x214400d49e79146 0x59c0b5885191be 0x1e424f3c9e702de) (w 0x23ec00d49f18ea2 0x20fc00d49f390da 0x238400d483f917a 0x20f400d485390a6))) (q (q (w 0xb341f7483d9146 0x27de201840713eb 0x27e62bb85730859 0x27524fdc4590a7d) (w 0x1b5438749fd8aca 0x5400c817e8e1f 0x215e42b801a93ff 0x105429c4a01885a)) (q (w 0xcd41cc4a038826 0x17242e586ba940b 0x1d363c5874c940f 0x1e2e492868512f1) (w 0x207a441c6931105 0x205640a8a098d26 0x20e644388390035 0x1c4a505c11b0275)))) (q (q (q (w 0xa6417947138db2 0x283e1858404941b 0x10b2508c6931139 0x13ec44d4a138ada) (w 0x1e4a44dc88f1116 0x1b5c37c47938f2a 0x1be6141825a8daf 0x91c38e878f0dfd)) (q (w 0x24543428942942b 0x286605281d0942f 0x213648c884d04b5 0x286e2e485cb0d79) (w 0x21b64ad886d04b5 0x287645386851171 0x287e40f86851061 0x1c0a510c5170d0d))) (q (q (w 0x2662369c2470da6 0x73a381c41906b6 0x288e0b88999822a 0xea2512c6690d49) (w 0x289e1e48401058a 0x1a9c2e5866d0df1 0x196a37cc23d0d4a 0x28ae2e28a298b96)) (q (w 0xea2516c20b1415 0xfe2517c3ab00c6 0xa844294a3193c2 0x29441f487790ee) (w 0x28d615182f09467 0x1802519ca33117d 0x1a044674a378546 0x1a2c4674a3991a2)))))) (q (q (q (q (q (w 0x1a2c4a048cf9182 0x1b1251ec9151477 0xc642004a3f8c5e 0x290e334865a9483) (w 0x1d12522c58f0d89 0x1e543a947458f36 0x17644fc85a8948f 0xc644b94a498d4e)) (q (w 0x19a4350487f90fe 0x29363a386f69497 0x96a527c6170c85 0x1a943538369050e) (w 0xc7c2024a51859a 0x8f4120837a94a7 0x1a5c28b86a914a2 0x1aa61128403080e))) (q (q (w 0xd9c27381a101fd 0x125403080b094a3 0x104421d40b1893a 0x295e06f8a5094ab) (w 0x29660a281430b56 0x255c52dc6851231 0x3840ca80fe94bb 0x29640e784e306ce)) (q (w 0x100c2c8811b1416 0x10ec24e4a0b844a 0x204252cc0a70c5e 0x201a52fc3b9076e) (w 0x22da530c8b1076e 0x6da531c80d076e 0x28541c8498b9316 0x6a532c955142b)))) (q (q (q (w 0x6a41ac83510e6 0x3fa424c8d71092 0x53c493487386c6 0x172c32c4a679006) (w 0xa841794a698b8a 0x6da536c0a714d7 0x9ba537c2e31356 0xa0c3224a71847a)) (q (w 0x99c18882f494e7 0x1a3c344892094eb 0x20a40a6880694ef 0xce41d44a799162) (w 0x172c3514a7b878e 0xd0c1be4a7d8b8e 0x111c3224a7f822e 0x2a0e36a877c9503))) (q (q (w 0x200c4a28551124d 0xb1c16a8600950b 0x1db63cd876c950f 0xeec3cdc2950735) (w 0x2a2e17f83fa9513 0x31a3bcc7790c6d 0x1eca546c05900be 0x1252547c931096a)) (q (w 0xfda548c4110826 0x12d448f4a9393ca 0x2a5e321896e952b 0x1b1a310c5c90c41) (w 0x1c37e8a998f1a 0xbe43214a9b848e 0x2a7e2248044953b 0x2a86170898307f1))))) (q (q (q (q (w 0x1a551c2ff0772 0x126a363c6c90d8e 0x1e4c3bd46c988ca 0x2a9633186ae8ef7) (w 0x1c32553c2c50559 0x1c863908aa98f2a 0xe6a555c4db0b15 0xfbc20049cf939e)) (q (w 0x944557c325155b 0x1b643934ab1849e 0x90c2e285ba8db3 0x1c9e38f87908b77) (w 0x2ac0e94ab38732 0x2ade231849e956b 0x2ae602f80610c09 0x242a55dc38907f5))) (q (q (w 0x18342ff4abd896a 0x1b5636a872e957f 0x1df2560c4e50b05 0x183435d46d58daa) (w 0x2b0e25a87e88efb 0x1ec2562c4b51059 0x12d43d84a95952a 0x284e2b48a12958f)) (q (w 0x1dc23bcc77905c1 0x1dfe39187718efe 0x2b2616382cd05e5 0x17b2565c27f05e5) (w 0x1dfc1cd4acd852a 0x1e543b7477f8bda 0x2b4626e84c6959f 0x1dba569c6d9072d)))) (q (q (q (w 0x1394360476f9552 0x104c20a85429553 0x1cdc3c6874a95ab 0x1cdc3c687408e97) (w 0x2332229c41908a6 0xbfc3df47418c8a 0xb6c180887b90f6 0x21ee3d2887a95af)) (q (w 0x126a56cc6090d65 0x158c2164adb8c5e 0x2b7e1dd87f895bb 0x125a570c4df0859) (w 0x28ca571c02b0066 0x1eaa519c8bf0156 0x178a572c8cd0956 0x2b9e31f8643050e))) (q (q (w 0x10b2574c6270d89 0xd841f34aeb8a26 0x2b762b08adc95db 0xcc6199824f0661) (w 0x1a9a199c5d50d4d 0x3b41be4aef850e 0x2bce08f81cf15e3 0x1f363eb87cd0035)) (q (w 0x33419180470191 0x2a6439b4af58122 0x100a39bc419000e 0x18b42dc4a9986c2) (w 0x1ae41b4867e95ef 0x926124801a95f3 0xeba57dc09103a1 0x9bc1bd4afd868a))))))) (q (q (q (q (q (q (w 0xf241d6426f84a2 0x101c166840295ff 0x2c0e255891e9603 0xe62582c4e10d75) (w 0x54c3ff4b078db2 0x8440e84b099226 0xda41f84b0b8122 0x17142dc4b0d8d72)) (q (w 0x94c021842c8b73 0x28c651885a08087 0x16162c284270b0d 0x19622c3c3450701) (w 0x130429e8b0f89ca 0x16441068a229623 0x18ac23184949627 0x2c5e27e85a0962b))) (q (q (w 0x1e9a58cc5650d7d 0x32a437c86f0106 0x26442d04b1b890a 0x14f258fc1b3163b) (w 0x6ca590c54308fa 0xd143304b23820e 0xcee19d837c964b 0x6d2593c7950de5)) (q (w 0x27bc1cd4b2993de 0x1aea595c14d1646 0x1942364b2d85aa 0xfda597c53d0a72) (w 0x195433d4b31878a 0x5e41d54b3386ca 0x17a630485e8966b 0x100a59bc4ed0b41)))) (q (q (q (w 0x2c9c3a94b39842e 0x56c29289890ea7 0x2cee36185ac964f 0x2cf628a850f0859) (w 0x10b2575c50d15d5 0xda41d44b3f8c36 0x5340d94b4186ca 0x1e740ed87c69687)) (q (w 0x3340118046968b 0x15242924b4781a2 0x2b2e56582f69693 0xac0584b4b8c5e) (w 0x1944d040b1893a 0x148c4f485a09343 0x2d3610481d293d3 0x7425a7c3450cb5))) (q (q (w 0x8240e64b5182ca 0x10ec24c4b538122 0x2d5e1538afc96ab 0x3225acc323080d) (w 0x9fc5384b5b80de 0x2d7e1f0840296bb 0x21d224cc6c30931 0x39c1be4b618d1e)) (q (w 0x21e65b0887896c7 0x2ce25b0c26b06fd 0x1cfc20c4b658796 0x2ce25b3c4a10e7f) (w 0x18ac3624b6987c2 0x2db605281d496d7 0x126a5b7c9e50d65 0x2040db4b71812a))))) (q (q (q (q (w 0x2dd615389be96e7 0x6ca5bbc2230b5d 0x8842034b799322 0x126c016849496f7) (w 0x2dfe1dd839896fb 0x10025c0c1d70b59 0x2df421d4b83864a 0x1b0c5aa443b892a)) (q (w 0x2e160178a7096ab 0x2e125c3c37b06fa 0x2e161bd837d04a2 0xdf25c4c1110365) (w 0xcf432d4b8b81d6 0x19a435d4b8d8cda 0x26064c08600971f 0x10ea5c8c15b0739))) (q (q (w 0x2e4e216862b08b6 0xdf25cac2830bc1 0x198c3584b97823a 0x19b419e865c9733) (w 0x2e760ad85249737 0x19fa39ec73d0831 0x2e7e32c866106ca 0x1b1259dc1d71675)) (q (w 0x1d2c20c4ba18c4a 0x1d563b187548e97 0x1aea4c0c4671301 0xcd41cb4ba38ae6) (w 0x2e9e0a38522974b 0x2ea62d684df0b5d 0x2eae0b183cb0755 0x16a25d6c9f90d75)))) (q (q (q (w 0x1c9c3584baf8b1e 0x73c02e81d29763 0x2140da4bb38d86 0xe1e1c383fa976b) (w 0x2ede1be802f06f5 0x16ea4d8c1011361 0xa044e345bb882e 0x38e0718872938f)) (q (w 0xd322dcc2430b71 0x1054262434d8482 0x19ee2e5867a898b 0x10e233ec5cb0cf9) (w 0x8fc15444398822 0xab611f82ac8553 0x11aa155c23f0555 0x1054263446b8826))) (q (q (w 0x9c611e8270898f 0xd2a33cc5cb0cf1 0x172c33f434b8482 0xabe11f82ae8cff) (w 0x187a237c41308dd 0x104c236461f8b92 0x17862e385e088db 0x178a311c5c90c45)) (q (w 0xfcc43d45e38b8e 0x21ee20a8ad090e7 0x2bda553c23f154d 0x172c5994ad18486) (w 0x2be62728af895ef 0x115a4e4c23d1391 0x102c22a44578816 0x11562df85d68817)))))) (q (q (q (q (q (w 0xcda2ebc5c30ccd 0x170430543378472 0x12fe20684be8c17 0x16da132c23704c9) (w 0x18bc536423b8476 0x199e2c88b0a8b6f 0x2d82536c58f16f9 0x164c4ce4b0b823a)) (q (w 0x2cce2c785ae933b 0x29924e1c2391385 0x9341374a6590ce 0x296600a8a5884df) (w 0x1a524ca7d1491 0x1b2c00346d18da2 0x1b3636680068d97 0x91a003c6cf000d))) (q (q (w 0x1bfc12346cf8dfa 0x91e38082468dfb 0x1a5220cc7390831 0x1e5437546958f12) (w 0x1bb63b186ec8dd7 0x1b92377c7350ddd 0x1e3438246e58f1a 0x1c063c787168dff)) (q (w 0x1bf2365c78f0d95 0x1e3c20c46fd8f1e 0x1b363c386cc8833 0x1cf2003c777000d) (w 0x1ca438447058eb6 0x1c5e39487188e13 0x6a368c7290da1 0x93400d423d847a)))) (q (q (q (w 0x90e121801a849b 0x6a11ac2350035 0x90400d423f847e 0x92e125801a8483) (w 0x6a38cc8430035 0x204c00d472990aa 0x1ce642d801a8e6b 0x6a39ec8650035)) (q (w 0x1fcc00d475b90c2 0x1dde434801a8ec7 0x6a3c3c85d0035 0x3412d401b8f46) (w 0x4e009825a801b 0x96a00bc01704b5 0x103c11d425b908a 0x239442b423b8b7a))) (q (q (w 0x16e620b85b8881f 0x2bda3c4c5c515a1 0x172c57c478d89ba 0x90e20b82428f1f) (w 0x1c6211ac8410469 0x238c39444098812 0x96e472825a8e33 0x1cd2394c62714d9)) (q (w 0x23a439c47359036 0x1cf6479873c8e73 0x1d8a3adc8ef0eb5 0x23dc3bb47638ff6) (w 0x1e1e47587868eef 0x296200dc7ad0035 0x76459547958012 0x1fce4f683988f47))))) (q (q (q (q (w 0x1aba409c15316fd 0x9c53848418e4e 0x4c00682409087 0x21560ad8b22908b) (w 0xaaa42bc6270935 0xb1c155485b80c6 0x21861d7885d8756 0x100a432c01101de)) (q (w 0x9741bf486987de 0x239622f853e91c7 0x1bca477c4590875 0x53c5c447f38fe6) (w 0x296626d8b0e91e7 0x29b632d84dd0cc1 0x2b462478a4d0369 0x18fc32282d10c41))) (q (q (w 0x1afc16a861e95ef 0x1b42587cba315f3 0x2cae0db810f0216 0x14925b0c3c30da5) (w 0x15440a986b313e2 0x47c12149f18776 0x3ac2624b7d8242 0x2e2607884c496ff)) (q (w 0x15e45dcc21d0b59 0x2ef602f82aa9777 0x270a3bdc77b0d5d 0x2ca41cd4bbf84f6) (w 0x2f0625b865c9653 0x2c0c14bc3866a 0x2f1e0a78b22978b 0x2f261a3811f06f9)))) (q (q (q (w 0x1b025e5c33506f9 0x9fc1bd4bcd879a 0xd1442e8afc979f 0x2f463c986b090bb) (w 0x1bca5e9c7910d61 0x1d4c2914bd197a2 0x2452a849c97ab 0x193c2914bd780c2)) (q (w 0xfda5ecc6b11026 0x190a5edc1b312fe 0xb2c3114bdd8c22 0x2f86015823c97bf) (w 0x1dd25f1c335135d 0x74a305c60b0e0a 0xb341974775812e 0x10125f2c4070806))) (q (q (w 0x1aea5f3c31f0792 0x2f6257cc67315f2 0x148a5ecc55102a6 0x2e2a5f4c14f0aa2) (w 0xda43604beb81e2 0x2fbe1b4867a97db 0x6bc0d580e101f9 0x1aec5f786c081c3)) (q (w 0x2fc60fb8a3097df 0x10b225fc74b097d 0x2c122bec57d0afe 0xd941d5474b89be) (w 0x2fce19e837c960b 0x11b25fac6710cb5 0x86c2024bf788fe 0x183c22e85fc97f3)))))))) (q (q (q (q (q (q (q (w 0x2ff6194840697f7 0x18944e94bff8436 0x300602e80c893a7 0x1ac4601c9d90b41) (w 0xfdc4f085a0980b 0x5f4234853e93c3 0x3026331865a980f 0x302e1d783d50555)) (q (w 0x2fc2606c3cd0759 0x111c4e94c0f876e 0x304e0b583ac9823 0x3bc2634c15854e) (w 0x3c44324c178a7e 0x17f414f862290cb 0x295c0a24c198c0a 0xeb252bc4030286))) (q (q (w 0x14fa60dc3c9053e 0x131c00880ef08da 0xd141bd44c7965e 0x16ce2d98c08983b) (w 0x50c0a280df01fd 0x2f565ea81b29813 0x10b260fc6d30f09 0x2f7a610c56f0ad6)) (q (w 0x2f7e2fe86050906 0x1a924e9c5d913a5 0x183c31f4c2389ea 0x309e2ec842c984b) (w 0x30a628c85110859 0x1a9a22bc74308ad 0x19f43524c2b8bb2 0x305e60b8538985b)))) (q (q (q (w 0xfe2617c3b907ed 0x19d43514c318772 0x19d41e886be9867 0x30de03f80ca986b) (w 0x30e61e783390755 0x1b0261dc3690cf9 0x28c261ec61507ca 0x51c0e64c3f8772)) (q (w 0x310e33686a49883 0xea2549ca930d61 0x1982622c345053e 0x284c5c74c478986) (w 0x26361a2898c9893 0x1972625c3450755 0x31a626c66d0682 0x186435e4c4f80ee))) (q (q (w 0x10b430b8b8e98a3 0x196a629c4c11426 0x10025c4c6591712 0xd145c34c558792) (w 0x2f661dd8bd898af 0x316604f820303a1 0x10ea62dc2870bc1 0x267262ec4950882)) (q (w 0xb2c154499d89b2 0x318626e842c98bf 0x10b2631c5db14e1 0xc843214c658ce6) (w 0x2be42164c678c22 0x6d40a58b2a95f3 0x31ae610853e98d3 0x2fba636c15b0371))))) (q (q (q (q (w 0x26725f7c42d0c26 0x4040db499d89be 0x31c633286b098df 0x31ce18283070da5) (w 0x270a63ac111036d 0xbe431b4c7786a2 0x31e635184010baa 0x175a63dc21b0805)) (q (w 0x2b823c1c7050f06 0x307c2eb4ae188fa 0xd7c2688782983f 0x31f60be8b5686bf) (w 0x1962233c4670935 0xd7c3564c7f8cd6 0xd141be435f8d66 0x10b42ec8af69903))) (q (q (w 0x130432c4c838c4e 0x30443a5842c990b 0xd241d74c118c1a 0x3226213861e990f) (w 0xeaa645c4370939 0x47c0e74c8d937e 0x27ae4f5839a991f 0x1a92648c33506f5)) (q (w 0x144c4fc4c938cea 0x1aea64ac5af0b5a 0x19c435f4c978c26 0x326e16886bc9933) (w 0x19f264ec2f90801 0x32863518c9f89c2 0x328e2ad81f51809 0x74a652c11b03a5)))) (q (q (q (w 0x120403e4ca7813e 0x32ae0a985229953 0x32b601780eb0479 0x1e9a657c4a91111) (w 0x152461f4cb1896a 0x32ce2538888987f 0xaf423c84d30e05 0xaf60c6818b04f6)) (q (w 0x28c2269c28d05c1 0xeba381c3c50ab6 0xa341794cb58546 0x32e65b78c30996f) (w 0xeba658ccb11131 0x55c3684cbb854e 0xd743584cbd82aa 0x30c21aec3bf07ee))) (q (q (w 0x10b265fc3b9139e 0x303a660c5790aea 0xe2c1fb4cc38a96 0x4c41c4cc58766) (w 0xeb2663c893002e 0xf3c1d64cc982de 0x33362a589e89997 0x1962663c00d198d)) (q (w 0xbd2667c4e109b2 0xc3c1794cd18132 0x127e053849e99a7 0x131224dc5930935) (w 0x9c417b4cd589b2 0xd8435f4b4b9696 0x336606e89c299af 0x2a9e17a8aa705ed)))))) (q (q (q (q (q (w 0x742612cc2515d5 0x16440b18cdb840e 0x337e26c8b7e99bb 0x18142ff847f08d5) (w 0x224e4498cc699c3 0xeaa663c3d90805 0x59c0d44ce38692 0x112c5a34ce587ae)) (q (w 0x9c25a3c0d10512 0x111c2164ce78506 0x20e44df8c4699d3 0x19b432d4887910e) (w 0x83c2034ceb8682 0xeb407683a899db 0x33c6166864299df 0x1fc2679c14f0369))) (q (q (w 0xec41cd4cf583ea 0x1acc19a8ab299ef 0x2a243938ad89567 0x284c29e47278776) (w 0x33ee12e82e299f3 0x33f603586070911 0x33fe3d08ac51045 0x268267dc71319f5)) (q (w 0xa412049a18c5e 0xc3c3214d0181d2 0x341607482409a07 0x198432c83650695) (w 0x342625587b49a0f 0x342e11f823d05ed 0xfe2686cb6b1279 0xe5a687c3b703e6)))) (q (q (q (w 0x317c2fe4d118e42 0x1dbc2f64c5f8c0a 0x344e0bb81d08edf 0x2a6a67bccf70d81) (w 0x160a12fc26304be 0x156c3934a9b8906 0x345e1b286a29a2b 0x119a68cc3030f51)) (q (w 0x1dec31b4d1b8c56 0x1a9c35285d50cc6 0x347653e89568ef7 0xb7a1c3c301070d) (w 0xc7c62a4d1f9306 0x348e22785ee9a43 0x1b2692c6250b71 0x317a036c6cd0dbe))) (q (q (w 0x1ae461d46df8c4a 0xb2c16b80689877 0x14fc24186029a4f 0x34441724d2988ba) (w 0x34ae02f82ae9a23 0x30c2696c3011541 0x47c4ee4d2f85fe 0x302c1d54d318242)) (q (w 0x324612e8c909817 0x1c4c36c82df072e 0xdec0908d049a67 0x130467c4d3586fe) (w 0x110c24e4cf9885a 0x2ab224ec62715ee 0x29c4128824f04fe 0x34de1be837b0242))))) (q (q (q (q (w 0x2e2269cc61d0d81 0x29525d1c6691746 0x182435744438886 0x34f62208a549a77) (w 0x62a69fc16103a1 0x2d3a07ac15101ea 0x176431f41518cd2 0x1a8a6a1c6271a83)) (q (w 0xd2c12c8ce999d2 0x180c1cf834a9a8b 0x1aec35e847d06c2 0x10546744d478c26) (w 0x196c32c80f11a8e 0x1a5c68e8ccf0cd2 0x1812674c6690d4a 0x1ea26a3c5ff08fe))) (q (q (w 0x11745c44d498956 0xc043bc4d4b999e 0x231425388be8ef3 0x257a3bcc7791a9b) (w 0x354648f8d4f8d1e 0x354e06580810ef2 0x242c49f84a90f7d 0x21c04787a09aab)) (q (w 0x207404187ae9aaf 0x35543bc8d599aae 0x16342c985951aa6 0x181c24388791712) (w 0x10b42ea86c50bfa 0x171c32c8415199e 0x111c2f082870512 0x2c6c29f8b889aa7)))) (q (q (q (w 0x2c6e0408d59199e 0x200c46283c51a59 0x18d41704d2d928a 0x34b42d087650e26) (w 0x12143bc80d103ae 0x14fc2a285630ade 0x2c6c2ea84f51712 0x10b42f08289050e)) (q (w 0x196420a8ccf088e 0x129c3d747798b8e 0x10e401a4b1b896a 0x2402092c517024a) (w 0x2c6c0928d5b9a12 0x196c0788779016e 0x17841448879172a 0x1de62e38659088e))) (q (q (w 0x357644c869112bd 0x158c28e47798ef2 0x10b466f81190a7e 0x357e2e38415088e) (w 0x14fc2b1856f1a59 0x10b46ae8b1b1712 0x20422385c7082a 0x73c0eb81d5012e)) (q (w 0x21e432c8ccf1abe 0x354c361862b0ef2 0x2dd41cf84011a96 0xa3415182a7074a) (w 0x1054667842d19d2 0x9441a582870b8e 0x196407884470bc2 0x129c46647798cb6))))))) (q (q (q (q (q (q (w 0x1b0c6948b8896eb 0x333c223842d1a8e 0x34a62e38659082a 0x1d62696cccf1711) (w 0x24541e283010222 0x223c4a28803118a 0x29ba6a5c93f1046 0x23f413083010222)) (q (w 0x20744448907117e 0x352c6ae8261894e 0x354e11780cb0102 0x1a4c46083870fb5) (w 0x28240da897d0e56 0x28263478894870f 0x2046ae83871116 0x21e46a98517024a))) (q (q (w 0x5bc3018241090e 0x11742978c0702f2 0xd2c20a8ce91a5a 0x196c32c80f104a2) (w 0x351c315862d0d86 0x9846aa4125828e 0x21e40688d591a96 0x5bc30185ad090e)) (q (w 0x2e2422e852f02f2 0x18ac31686c319d2 0xe8420081251a8e 0x196c07882510696) (w 0xa2414387791a52 0x333c21685e1172a 0x111c2e38659082a 0x20b458d8d5a824b)))) (q (q (q (w 0x35344664261937a 0x1eaa130c261070f 0x2c6e462881903d2 0x301e40e84a71045) (w 0x16b424380d104c1 0x117429781790c06 0xa2409281d71a5a 0xe84200862b0d86)) (q (w 0x3c4128834b1a52 0x351c2f082870cb6 0x333c223842d0ef2 0x1a8c2e38659082a) (w 0x986253895e824b 0x1ff21a5ca830c6d 0x14be452881d029a 0x22d4416814d1015))) (q (q (w 0x33a62ad85a08ef3 0x211421685df0d45 0x1814675829f0b92 0x2fec2998d450bfa) (w 0x4945d086251712 0x19640788415199e 0x1a4c48941258cb6 0x28444924d29911a)) (q (w 0x301e603882c9423 0x34b641684a71039 0x23f46a2c68f120d 0x353625388fc9a97) (w 0x129c6a84d53923e 0x49609286a49aab 0x254c009800d0e79 0xc44185800c9abb))))) (q (q (q (q (w 0xc4418588449abf 0x358e16382ac9ac3 0x22bc009800d1079 0x359e0bc83ae9acb) (w 0x35a608c80a903a5 0xbc26b5c1731331 0x4c006823f047a 0x129c4a74d6d84b6)) (q (w 0x2f826b8c9051adf 0x2f8617982f100ba 0x1ea26b9c4bb13d1 0x35de4528d758952) (w 0x2ad26b2c0171ac9 0x96c11f4ab58b2e 0x35ee0ba83ac9af3 0x35b26beccef17c1))) (q (q (w 0x35f41d64d6d802e 0x1cd26bfc2971afb 0x5c413800d0026 0x12ac3d04d81904e) (w 0x4c00b883e9b07 0xe026c2c8c7001a 0x340a6c3c26d023a 0x2a441f4d898c52)) (q (w 0x363631482f09b17 0x22fa6c5c0a31b15 0x5d441f4d8f8952 0xb1c1d54d9182e2) (w 0x8243ba4d93875e 0x365e26d84c49b2b 0x2a9a554caa90cf5 0x36226ccc2f70536)))) (q (q (q (w 0x18542ff4d9b8c32 0xeb26cec62d0536 0x19e26cfc2971592 0x12a455e46799552) (w 0x15242a588109553 0x22d425a87a8957b 0x368e3c4865a9b43 0x1fda6d2c6270c89)) (q (w 0x19026d3c8ab0a96 0x28c00d4da98c1a 0x1efa6d5c0a9013a 0x2c8423647bf894e) (w 0x2d40ea446d8a86 0x36be25487bc9b5b 0x1f0a6d8c5fb0b71 0x36d64878db38952))) (q (q (w 0x2af4400855b126d 0x25bc25a87c09b6f 0x36ee4d289709b73 0x5d40e8805f0759) (w 0x74468083aa9b7b 0x36fe33486bc9a03 0x100a680cdbd1a01 0x120c30f4dbd878e)) (q (w 0x370e25487d89b83 0x33a6e2c3d10751 0x96a6e3c0a1007e 0x4540e64dc98622) (w 0x18b44d14dcb82e2 0x373615186049347 0x24fa6e7c6631781 0x374e4808dd19a12)))))) (q (q (q (q (q (w 0x23f46eac4a90f61 0x2aa43df87ae9baf 0x33a554cdd30f7f 0x16226ecc2f50502) (w 0x2a126edc4210846 0x376c2d64a859b6e 0x338c077865c9bb7 0x3776304882a99c7)) (q (w 0x370635e8dc10d7d 0xbd2668c26919a1 0x377e3618029005e 0x37861bf837b1a0a) (w 0x1a8c35284471729 0x108c5ca86a69bc7 0x37966f1867d09c2 0xda45a080630755))) (q (q (w 0xb441784de786ca 0xab26f4c6c30596 0x16ea6f5c2f500be 0x89c2d74ded8ca6) (w 0x33261eb8cc89bdf 0x1df26f8c3cd0801 0x5fa5f6c60d17da 0xf4435e4df380ca)) (q (w 0x12a43d04df58cea 0x19126fcc81d1bef 0x176c3514dfb8bb6 0x37fe18a86449bfb) (w 0x207a700c5db0d4d 0x38164148e038d1e 0x1492703c68b105d 0x1a3c4144e0988a2)))) (q (q (q (w 0xb84027839a9c17 0x13e14a898f0e3e 0x32a2f5c2950bd5 0x1940c24e0d85f2) (w 0x125e24c84969c1f 0xfae1f5825507d9 0x17821f6c2d519e1 0x16442d744998c4e)) (q (w 0x384e16a86429c23 0x385649c84fb1a39 0x140627d85010fbd 0x14043f684fd1285) (w 0x245428587da8a03 0x386618884069c2f 0xd9432a80f10699 0x140470b892281e3))) (q (q (w 0x1f6427e88fc8a03 0x386e1b2837a9c2f 0x1fa270ec44b0195 0xf7c2004e1f894e) (w 0x17c1784e218616 0x3896253882c9c47 0xdfc1bd80e90699 0x38a631686c49c4f)) (q (w 0x38ae1ee83d91b01 0xbd24e5c2a51395 0x121c03e4e239c46 0x6a40d786c100ae) (w 0x38b659e85ae80fb 0x38be192831f1b01 0xbd2551c1ff1545 0x1272718c2870506))))) (q (q (q (q (w 0x28c535449d8842 0x13d435385009c67 0x2b0e561879c9c6b 0x10ac2e3851d0d41) (w 0x3412212c4250b96 0x38de1d583ad0542 0x1bfc20c800304c9 0x9e422a87690ed6)) (q (w 0xf2c20140038b7e 0x1e840ff882284f3 0xc7c4494455937a 0x19dc21645bf864a) (w 0x1bfe2b389d48cef 0x5123b4c5791c59 0x198c1b6476b81f2 0xe6435880f3066a))) (q (q (w 0x1bac4f687930316 0x30a43b540f38776 0x38e610885ac937b 0x38ee21084270a39) (w 0x32b23c4c4170f11 0x139461d4cad882a 0x16e02d8ca89877 0x2fea5cac5c71729)) (q (w 0x18b451b4bfb8c4a 0x2c6e22a8b1a946f 0x2d62654c217198d 0x104c5704e3d8442) (w 0x31662cb8c5895c3 0x21125a8c59516a1 0x164c5b54845802e 0x365608c8d949c7f)))) (q (q (q (w 0x36a26b5c5951ad5 0x7645e34da98c4a 0x272e31689ca978f 0x2e7a597ca03165d) (w 0x103425f4a6994d2 0x12fe2e18782881b 0x30922e1c41518a5 0x18bc5a547838c4a)) (q (w 0x2e7e53e8de29697 0xdfa381c1f70e05 0x9644de4c258506 0x2bd60048af4937b) (w 0x23ba5c9c58f1725 0x8dc12f48ef8842 0x314e31486c484bf 0x2e2263ca03098d))) (q (q (w 0x11aa05bc0b70012 0x2e62fe85ff00ce 0x211258ac5931629 0xd24671484584b6) (w 0x2bd61078af499c7 0x3592477c59311dd 0x19fc32d48af915e 0x2c0bf467f94da)) (q (w 0x1a3c458417f8012 0xbba6f1c8a71acb 0x245e24d639ac6 0x3906231849a978b) (w 0x1002721c7610b41 0x12a43e24e4587b6 0x1ff2724c9111c8f 0xab2725c79f0952))))))))) (q (q (q (q (q (q (q (q (w 0x39361788e230596 0x1eea727caeb0d49 0xd841be4e518952 0x10a42e480b89ca7) (w 0xd340058a709cab 0x171c2e486409caf 0x396e31486429cb3 0x323a72ec02906fd)) (q (w 0x96c11e4e5f82be 0x208c1138d829cc3 0x39965cf837e9cc7 0x241a733c1f10ff1) (w 0x243a734c7bb0956 0x89c3d04e6b8952 0x2b842d64e6d9046 0x39c62ca86c49cdf))) (q (q (w 0x5467c8a1311c9 0x33e608d81ce91cb 0x17fc2fe80670551 0x39d61028b5e9ce7) (w 0x331a73bc27f1c4d 0x9b411e4e79840a 0xda43514e7b9a6a 0x270604e89c09cfb)) (q (w 0xdea73fc57b0d7d 0x351c3114e81867a 0x5c6854d478bfe 0x96c6af80131d07) (w 0x1ce2742c30b0622 0xc2c6af8013002e 0x5c3bb4e878622 0x3a264ab800d0026)))) (q (q (q (w 0x126a578c11f15e1 0x18643214e8b88ca 0x3a3e07381809d1b 0x14fa748c44b008d) (w 0x121c03f4e938b1a 0x3a5e00c883c9d2b 0xeaa74cc0e70755 0x95453d885b90b6)) (q (w 0x18943214e9b878e 0x3a7e30c86c09d3b 0xd14750c5b90cfd 0x3a9616583a89d47) (w 0x3072753c58f0b59 0x256a754cc5704fe 0x19964ab89530cca 0x3400980170485))) (q (q (w 0xce44224eab8b8a 0x3abe00b823c9d5b 0x3152758c25b0026 0xb9c2004eb38616) (w 0x100253dc3c714f6 0x1940c04eb58622 0x125275bccef075a 0x291224acc5d0822)) (q (w 0x18b46be4c5d8c5e 0x107460c4eb98546 0x1b4260cc4170826 0x3a6a75dc14b0292) (w 0x269c39a4ebd9d5a 0xc6c1794ebf94fe 0xf4c7564ec18c52 0xe9a761c3af075a))))) (q (q (q (q (w 0x180a1d3c3cf0672 0xc8c7564ec58b76 0xd141d44ec7863a 0x3b2e018837e9d93) (w 0xd1460e802f06f9 0x3b3e756837c9d9b 0x1af2768c02f04d6 0xec41d44ed38cf2)) (q (w 0x3b4c644867a9dab 0x14c475b4c899b82 0x3b5e08e81409d6f 0x125a72ec02b1cb9) (w 0x145c0914437886e 0xd1419c867c9db3 0xe9e0b583a69db7 0x17fa76ec6070c6d))) (q (q (w 0x1e8276fcd4705a2 0x38c47564ee18606 0x3b8e1368e5d06f6 0x1a9c1bf81330245) (w 0x100c756828704fe 0x48a772c3ab0802 0x373c3584ee78022 0x27646384dcf8a46)) (q (w 0x328435349d98b42 0x10ea775c5db1dd3 0x164c2318b150822 0x16ac1428a568823) (w 0x101a52bc225080e 0x81c2d74b15844a 0x47c09087cc9ddb 0x4c00b87cc9ddf)))) (q (q (q (w 0x3bc63f1800d0fc6 0x1e1a596cb2d0d7d 0x252c00b8013001a 0x3bce133837e9297) (w 0xfd2677c29719dd 0x8fa1fac2e11306 0x21224c1c017001a 0x241400b8013001a)) (q (w 0x1a8c35b86409deb 0x3be6746825a9def 0x19cc77c8a4f0859 0x18f43514ef98cea) (w 0x1a2439c4efb8d7a 0x4741154efd8e7a 0x200277fcd3506fe 0x3c060da89b5029a))) (q (q (w 0x1dbe14a876f1375 0x16fa77dcefb0801 0x96c11e868d06f6 0x4c0068d5d063e) (w 0x19a433a8845002e 0xc7c5c18efb0b96 0x1a346ae45bf8802 0x5c75588451486)) (q (w 0xf6c1ef86971a3a 0xdec449468d8b7e 0x5c006823d0d1a 0x1a5c68e8013108a) (w 0x16fc1ed83df04b6 0x171c2e4863e8d1b 0x3c0e0a688089df7 0x176c35186b70c8d)))))) (q (q (q (q (q (w 0x16fe34683250b7e 0x1dfa346c6690d45 0xa5444b477f852a 0x344294f059102) (w 0x1e72783c013002e 0x1fc2784c1f503e2 0x229a785c15302b6 0x3c363e88817020e)) (q (w 0x3c3e0f081e50f69 0x3c4617089ab1369 0x1ce2783c9391e0d 0x25240098017001a) (w 0x3c561ed84029e27 0x20aa78bc0171ab9 0x3c6614a87bd0106 0x7a478dc0831e21))) (q (q (w 0x25a43e0882f052a 0x5400c81849e3b 0x10cc047848e9e3f 0x3c8610784048867) (w 0xfe2791c029039d 0x3b441bf4f258602 0x3ca624386229e4f 0xbe417382df10f1)) (q (w 0x8f2795c25d051a 0xbc1b48de71d32 0x3cb61b2837b06fa 0x1602797c08f14dd) (w 0x3cc60d481a500f2 0x262e17f80831315 0xcdc2eb87170f09 0x145c708471786ae)))) (q (q (q (w 0x16843318c229c23 0x171c3504f338d62 0x1e9446646a18b96 0x2dbc4e247a595ae) (w 0x2b5e30485ea938b 0x1ffc2bc88db1679 0xa141964b6f9232 0x20a279ac0cd0192)) (q (w 0x101279bc7e503c6 0x107c5344f39862e 0x1972534c417082a 0x388c69a4f3b868a) (w 0x1e242fd82aa9a6b 0x3cfe18e84049e7b 0x1492106c20d13ad 0x18ac72049d793d6))) (q (q (w 0x249473f87fe93d7 0x332720c3b9076e 0x6d273fc2d705a2 0x3d0e0ad8f418106) (w 0x73278dc2951e35 0x3d1e0548f458232 0x2d827a4c083103d 0x5844ee4b61877e)) (q (w 0x34040e74f4b83a2 0x1aba680c81f02c6 0xc4c42646358c6a 0x154c39f4f4d861a) (w 0x134425f4f4f8aae 0x3d4e19e884c9ea3 0xdfa7aac4770d59 0x5f44ee4f57823a))))) (q (q (q (q (w 0x337604e8cdc9eb3 0x207a19fc33f0755 0x99c4264f5b811e 0x154c25384529ebb) (w 0x2b6425885490aae 0x114e1fc872d0f26 0x2662258c16713b9 0x1304216499982be)) (q (w 0x3d86348891a9ebf 0x4fa5b8c46516e1 0x2740e84f63823a 0x3d9e15282f29ecb) (w 0x2e2e1a38b8b0cc1 0x1ffa535c09314d5 0x56c40f4f698ab6 0x37527b6c9131ed7))) (q (q (w 0x23c0da4f6f8636 0xbd27b9c81f1ee3 0x58457d4f7584da 0x3de610a80ce9eef) (w 0x2a4c3cb869d1c85 0x1a644f047978d62 0x222a34cc7970d36 0x118c394469b9ec2)) (q (w 0x1e5e30786428e53 0x4fa4f0c5170d49 0x61c10c81a716de 0x390e0a687fe9527) (w 0x3dee18a830f1099 0x118c489815b1691 0x18446814463889e 0x151428b85b09693)))) (q (q (q (w 0x183c22e86009a07 0x38b65dd8e2c9efb 0x1ffa7bfc4a7123d 0x175a7c0c7b11c5a) (w 0x145c5994f838f0a 0x7747c089149f0b 0x24640eb81eb03ce 0x3e060f187db11b6)) (q (w 0x336e0a38cdb1611 0x7327c3c6631a75 0x13127c4c11502be 0x24527c5c66114da) (w 0x10f425f4f8d8952 0x12ac3d844cb8996 0x291c6e74f8f923e 0xf744264dcf8f26))) (q (q (w 0x247c7c3891c9f23 0x236c314862d1b46 0xe6c0408cb69f0f 0x85c2034cb7836a) (w 0x1bec36c8cb69f27 0xc44185884c9f2b 0x3e427c9cf931952 0x27bc0dc4f9187b2)) (q (w 0x2743d84f978736 0x1b1e08686c69f33 0x34c00f843d0e6d 0x1ac423c804b09ae) (w 0x62c0da81b30b42 0x1b5c3b08791031a 0xe64392871f0dda 0x7e1dd814d0ab6))))))) (q (q (q (q (q (q (w 0x1ec2025c31717f1 0x2902069c8fd1f1a 0xf9442646ed86c2 0x1c7c65b4bf987c6) (w 0x2cf42d84f8d92fa 0x3e76281873e9f37 0x4fc09d8027153d 0x111c2f04a9f86ce)) (q (w 0x339a7d0c6a51f3f 0x14a432e4ce78056 0xbc401582709f47 0x3e9e3178d4c9f4b) (w 0x51c0ad853f1225 0x2fe464c884c9f53 0xc541898a949933 0x3e41b64fab922a))) (q (q (w 0x3eb604082f286db 0x185c2ed8c290d4d 0x3ec60a683989f5f 0x1d92576c2d515d9) (w 0x17643224b07960e 0x19a46d186c49f67 0x74408a89de9f6b 0x35a47a54115839e)) (q (w 0x57c4ee49df9f12 0x35a44ef81150146 0x2bb45c741158402 0x19a435f49df9f6a) (w 0x35a6105840695db 0x2b1a7dac3df1099 0x11443bf4fb78436 0x2a927dcc6090eff)))) (q (q (q (w 0x120c2164fbb8c0e 0x191a7dec6431502 0x145c2418485168e 0x8442d785ad15d6) (w 0xc0417f891f0f62 0x164446d891905f2 0x3efe0ad8398968f 0x1aba1b8c371036d)) (q (w 0x126a2d9c5eb0b66 0x4243634d239a46 0x3f062a486b08d8f 0x158c7e1caeb0b5d) (w 0x15e47e14fc593aa 0x3a727e3c5ad1f87 0xc0448f8fc98c1a 0x1a444454fcb85f2))) (q (q (w 0x3ed61ed8fb49f9b 0x108c2138a5915f1 0xbfc5dc87b09f9f 0x3f4626f8fbc9773) (w 0xedc576857b0ffd 0x81c7e34fd38762 0x236c48c83b70ffe 0x26ac1704fd58b22)) (q (w 0x15240ad8dce9faf 0x6dc0468cbc9fb3 0x18bc6a9408d8366 0x11444eb4fdb8c52) (w 0x2d4c04b89dc9fbb 0x16544894097839a 0x3f7e340892096a7 0x1ffc0b2820113b5))))) (q (q (q (q (w 0x3f862a4855b1226 0x3f8e49086811245 0x2d4e2a48b531fc1 0x3f860ad8a051fb1) (w 0x3f96395872d0e3e 0x1acc1ae84730995 0x2e7429185a10d62 0x3e543ab87650f32)) (q (w 0x56c7f28c3105f2 0x28fc2c989130a92 0x24941dc88d90c5e 0x19244b18697114e) (w 0x3dfa239c91503d6 0x23f448a86c50c52 0xc6c32144cb88e6 0x247c25486070f62))) (q (q (w 0x1cb43c984a70d66 0x21341a784be947f 0x191430385db0d5e 0x1a5c46c84a50c86) (w 0x1a9c2ed884c869f 0x8543ed4fe79886 0x23465e81ab020a 0x3d3c3d8807705aa)) (q (w 0x1294254834f0c86 0x1514425891711b2 0x156c3ff85530aae 0x19247b78cb7028e) (w 0x1e4c395871f12fa 0x3dfc4538a3f0e5a 0x13045cd408d8d86 0x176c2ec842d109a)))) (q (q (q (w 0x190c32286110c1e 0x1a6c1a7c8db1232 0x30c417c86c30aa7 0x11cc47e84cb011a) (w 0x24540f589250772 0x2cfa2abc963114e 0x2cfe35286f90cd6 0x10b432d861b1ea5)) (q (w 0x176459f8ccf0d3e 0x246432186451c9a 0x1a9259fc69b11b6 0x2cfa65bc66b199e) (w 0x1b0c2ab8dfb0b72 0x132c0468c3105f2 0xee44b1847311fa 0x229c48a81eb124a))) (q (q (w 0x23f426585991efe 0x23648a881f08e6 0x113c3c887511739 0x1764303843b0d66) (w 0x30c417c8da50c86 0xee446d85491fca 0x11ce313891503d6 0x189c20884951855)) (q (w 0xfe4395875108c6 0x7ac45383b905f2 0x2042e88d228823 0xa544dd891b05be) (w 0x263c3b68411123a 0xee417c83f90e56 0x244c313891503d6 0x207c046887508e6)))))) (q (q (q (q (q (w 0x1046453892512c6 0xb7a231c6270aa5 0x5544e1825f05fa 0xe5c1cd835102ae) (w 0xa541dc898f0e3e 0x10b43358c8482af 0x16e46d288ef0bb2 0x11cc489841108c6)) (q (w 0x229c46d89190c4e 0x104640f8963124a 0x118e16282d10c01 0x182402784530bd9) (w 0xfe4395876d052a 0x2712027c3b90602 0x3ea430085450c0e 0x25f41fa81b5051a))) (q (q (w 0x7ac1dc83f90e56 0x2dac48e43f5922a 0x2364208891f009e 0x7ac4538925122e) (w 0x23443a8915103e 0x181c5598b868823 0x247c6d286430bb6 0x3f9461882f90602)) (q (w 0x164c489854902b6 0x24941dc84110d86 0x7ac34d8963114e 0x23443a8915103e) (w 0x133406e87168823 0x1e4c1cc85230d62 0x26d437989ed148e 0xfd2229c54902b6)))) (q (q (q (w 0x174c1c5848f089e 0x1b8c34a811304be 0xb8c0aa8021000e 0x25f44c78745036a) (w 0x1d643958293051e 0x245c46c83f91542 0x104447e808f1096 0x207c0f5808d10ea)) (q (w 0xee44b186970c92 0x1a6c1b78915124a 0xbe41a74007914e 0x114c4898625000e) (w 0x21d420888fd011e 0x192440f81eb011a 0x24941dc89630d2e 0x229c34d836f122a))) (q (q (w 0x191430d8c26800f 0x213465b81138c86 0xb920aac5b9171a 0x25f44c781b71362) (w 0xfdc4e8872b066a 0x191a12fc1eb0772 0x3de21c5c6a31f76 0x277428e8e5d0072)) (q (w 0x14fc078845f0d4a 0x10b461083471642 0xe2c2ed85d9170e 0xfd634d88db1232) (w 0x51c0a68b110ffe 0x55c3c88b29114e 0x1b14692891b04be 0x2a8c17c82fb0f62))))) (q (q (q (q (w 0x1c48e82951542 0x114c489891711b2 0x21d420888fd011e 0x192440f81eb011a) (w 0x24941dc89630d2e 0x229c34d836f122a 0x245420888fd1efe 0x55e47182e2800f)) (q (w 0x1d643958101131e 0x23c17c825f87f2 0x23443a841111fa 0x24941dc881f03d6) (w 0x11ce453869b122a 0x23c229834f1225 0x23443a841111fa 0x1a5c324881f03d6))) (q (q (w 0x245449283b912c6 0x1b0c453869b06de 0x552046c473000e 0x236c48c808d1bf6) (w 0x1c361869b12c6 0x104447e8f7f08e6 0x28c7b34007922a 0x30c417c8bc91cf6)) (q (w 0x2e842cb88fd147e 0x152445383b911b6 0x1a6c0038e711226 0x310a046c925122a) (w 0xc5461f884d09ea 0x55645382f9061e 0x2fcc1bb8cdf0cbd 0xa6442686f90cda)))) (q (q (q (w 0x55469a8dfb05e6 0x16e45e48e7b0146 0x39c448988db011a 0x249448a869b000e) (w 0xa541cb408d92c6 0x9141ab860b02ab 0x1ac423b84d1097e 0x10f438f87930d66)) (q (w 0xfe461f872b0e5a 0x2e1a122c5490772 0x176c426834f867a 0xd5e32186450c22) (w 0xa543cc833515a5 0x176c48e86b3170e 0x190c32283570c0e 0x23443a824505f2))) (q (q (w 0x236473889130a92 0x24941dc8915122e 0x19244b18697114e 0x236319869b000e) (w 0x104619383211099 0xbe455080870f62 0x174424685ee88a7 0x1cac4c7876d05be)) (q (w 0xa541dc83f91542 0x2e1c2ed838a88e7 0x1c7c3c98397066a 0x34c223bc72b0e5a) (w 0x80c0e781d10122 0x11444eb81471612 0x245445389130a92 0x36c63b448d8d36)))))))) (q (q (q (q (q (q (q (w 0x3d4206dc39b072e 0xd7435884a50942 0x2c441fa44bf8b42 0x12fc2ad87ff02ca) (w 0x1c9438f87610f22 0x11dc1fb848d01b6 0xbfc17e82fb0f62 0x247414a845308e6)) (q (w 0x2e3443a88fd1236 0x18a43138d250c4a 0x245c46c808d0d86 0x24941dc891506de) (w 0x19244b18697114e 0x44a046c69b000e 0x50c09d832109c6 0x365401c884d0d86))) (q (q (w 0xcf40b089dd1616 0x46c5e4837d012e 0x7fc3ff87db0f62 0x2340eb81f703fa) (w 0x258c48a88db1232 0x1b12046c69b000e 0x129c47e83f58b2e 0x23448f8007122a)) (q (w 0x11ce0b08e7a88a7 0x23448f8fa71229 0x18ac6a6447788a6 0x11dc43a804f123a) (w 0x245448b88d908a6 0x23448f88a7124a 0x1e445cc8b9e88a7 0xcd40a383990e3e)))) (q (q (q (w 0x2f241be837f012e 0x1f6c3d8811b16a6 0x114c0eb81fd03fe 0x24541b78007011a) (w 0x258c45389250772 0x1a2448d40078d36 0x1e003808d9242 0x2302229c0770199)) (q (w 0x3f6c48a4007800e 0x3e2423981cc88ef 0x3792239c11b013a 0x3102246cb9f06ca) (w 0x1c7c17183990102 0x2f8c1cc44bf931e 0x25f438f89890997 0x13460ad83f90e56))) (q (q (w 0xdf429484db16fd 0x136e19e86710cba 0xc544268bed1fbe 0x2e843068e5b1b12) (w 0x2fd22a9c9230d36 0x37822abc33d0b72 0x213413385ed9c46 0x155c7bd8d9b0c17)) (q (w 0x389a2abc8db0d8a 0x155c7ef461b9eba 0x247c491869b0aa6 0x303c3ff4553800e) (w 0x1a942a2857d09ea 0x30cc33a8bed0bb2 0x236c48c82f91ef6 0x29da2abcfc9114e))))) (q (q (q (q (w 0x3dec48d85b9171a 0x131234ac69b123e 0x333c1a38a810b86 0x19a432d8a250cb2) (w 0x16e453b85c39232 0x155c34a869b1236 0x230448a8553123e 0x45c4ee4553800e)) (q (w 0x1a567a68ac68aaf 0x2894346844718b5 0x2bb4223857c8dc7 0x17b2471ca250d1a) (w 0x19d47d049b1973e 0x3eac34a89c59866 0x1b1234ac633122a 0x2344d8c6691362))) (q (q (w 0x18cc34d88db0d2a 0x1c43a855312c6 0x1a5619e8bf48aa7 0x28c44e8c4f51449) (w 0x36fc5c783b10a8a 0xb147464a3f8c1a 0x2afc2fe80670552 0x28fe3068a3f0b76)) (q (w 0xb6c51f82f91f91 0x1c7c5d28a42947f 0x2a8e1fc872b14ee 0x29dc46d891911c5) (w 0x2a8c1d883b70ffe 0x1a6a559c8a7052a 0x2acc17c8a770b86 0x246c51f891d0b72)))) (q (q (q (w 0x181c5c745c3922a 0x175451886370a8a 0x28fe512868d09ea 0x246c3448ab39242) (w 0xfe43978a83123e 0x247c18089150762 0x154c46089630b86 0x2a0c5594abf800e)) (q (w 0x2ace1fc872f0d12 0xedc3ff88e314ed 0x229c46d89191566 0x247c180891b122a) (w 0x1c4b18abf0b86 0x2a8a2a9c5531182 0xec42e1c91b0b72 0x2bb42b88b889567))) (q (q (w 0x1ffc53b86691f9e 0x246c2dc85c3076e 0x247c18088db1232 0x25a55fc91d052a) (w 0xfc09d80f7032a 0x277204bc11b17f2 0x276c0e98d9500ba 0x2b4e08d836f1cbe)) (q (w 0x232590cacf0bdd 0x1ec404b896311c6 0x7fc40f87ff0fb6 0x75c0f581f703fa) (w 0x1a6c46d89190aa6 0x25e00388c1122a 0x154e312862b1aa5 0x25a59fc5d50d19)))))) (q (q (q (q (q (w 0x1a3453b447788ee 0x16825a9cbf90bb6 0x2e3c3b0854513a2 0xf9c1cb86190e4a) (w 0xec45218695066a 0xc0448f8b5314ee 0x1a6c48d85b90b86 0x11dc43a829512c6)) (q (w 0x25c2a9891d114e 0xec44608915000e 0x36fc31c868c8b87 0x229c48d8abf14ee) (w 0x258c23b88750b86 0x1c46089150aa6 0x2b4c3d84007812e 0x7fc40f87ff0fb6))) (q (q (w 0x75c0f581f703fa 0x245404b86c3000e 0xdea003c8c10d36 0x16347b6409786c2) (w 0x3ef42d744778b22 0x347c61845539752 0x229c1dc84d08b87 0x1e5c57546398d36)) (q (w 0x18e417c8b491fce 0x230449288db1232 0x244c2c8881f12c6 0x1e5e00386c50b1a) (w 0x17b45cf86630c69 0x236c17c8f950f32 0x1a6c36288a70772 0x244c3cb8639123e)))) (q (q (q (w 0x16442c68477103e 0x229c49280070d8a 0x18d604689631182 0xd5a31cc08f1369) (w 0x25f43958c3105f2 0x23f453b808f136a 0x16342c7881f1226 0x1a6c48d86c50b22)) (q (w 0x23044538925000e 0xd5e31a887512c6 0x1e5e23b8f7311f9 0x27463d8821d1f8d) (w 0x2b4e46d89191e86 0x1b142c8858f0f2d 0xc04618872b12fa 0x23044538357123e))) (q (q (w 0x18d443a8925000e 0x18d62a88dce86af 0x2b4c1cc87ff066a 0x1544655479782b6) (w 0xe643ff89210ca2 0x19460ad8ad30f2e 0x1cac7c682f909a1 0x229c0ad869b0772)) (q (w 0xa441a88cd88f2f 0x2742148c39b0732 0x20c4dd49d18612 0x275410e87b11772) (w 0xe6c0a687ff0ace 0x2b4e14a898f0e3e 0x27744da82991f59 0x198439283470dae))))) (q (q (q (q (w 0x213429384b70522 0x2e343ab826d04ce 0x9ec2dc8f950bda 0x1e5c61883f705f2) (w 0xdbc46d89170c92 0x247445383b90d36 0x23c5944291811a 0x11441488875052a)) (q (w 0x11dc40f891311fa 0x1b142c8858d0b1e 0x229c49283b9000e 0xd5c48e89631182) (w 0x1ac426b87168523 0x1e4c1cc80f50316 0x1cac396871f0dd6 0x2bac52443578aa2))) (q (q (w 0x1e5e46d89190c2e 0x2b32594c5b91745 0x274c5944acd88a2 0x236c48c8669175a) (w 0xa445a9c08d1653 0x258c00386c50b1a 0x236c37189b096ff 0xa445bf869b011a)) (q (w 0x19cc61349b192c6 0x185c57586a50d4e 0x182a5bfc8db1232 0x134435282f90cea) (w 0x246430a861315d6 0xa44460869b11b6 0x16344898591103e 0x258c45380070d8a)))) (q (q (q (w 0x3f3c5c444d19362 0x182e33488db1232 0x134448d85b914ee 0x163414889b116fe) (w 0x13464b180070d8a 0x1a6a4d8c2671c4d 0x3f4c046461b8c36 0xa4446088a709a2)) (q (w 0x2d4a268c963000e 0x19d47134b538b1a 0xec47e98e4104ba 0x247c18083f905c6) (w 0x1c3c460869b16a6 0x6d44be872b0dee 0x207c2c788fd011e 0x229c00384770b22))) (q (q (w 0x134443a829112c6 0x2bac1994b538d8a 0x247418086130c6e 0x181c5bf8acd123e) (w 0x1bdc5678a8316a6 0x21d404781b50de6 0x244c47e896309a2 0x16342c78477103e)) (q (w 0x236c48c86c50b22 0xa4400388c1114e 0x74410887b08523 0x2a840a38081010e) (w 0x32fa199c3b9197e 0x26d2268c3331ed6 0x56c047839b13de 0xa542688b47103e))))))) (q (q (q (q (q (q (w 0x189443a88fd123a 0xee436186290c4e 0x17a42e6863689a3 0x1cac397876d1506) (w 0x1ffc4e886091862 0x2474228860913e2 0x18bc316891b11fa 0x247c36188db1232)) (q (w 0x2c241ab45cd89a2 0x81c1abc7db0ffe 0x229c2d485ad0a2e 0x244c34b869b06de) (w 0x246c3448c310772 0x258c268891f0602 0x1c36189251226 0x17a614888a71182))) (q (q (w 0x2bac28b857906ad 0xdbc45388db1232 0x1a9448986970d36 0x17a42a286b10cc6) (w 0x194440f891b0d12 0x25f438f87510f26 0xc04618872b0e5a 0x134448f85cd10ea)) (q (w 0xa4436180071226 0x230445389250772 0x1db456b435792c6 0x30c42e1872b0ba2) (w 0x246c48e8301052a 0x189c3158875123e 0x3d6c55044d18c5e 0x2b4a199c3b90666)))) (q (q (q (w 0xdfa2e1c3b90d86 0x17360db825d0202 0x1c9438786d705ca 0x2e1c19a83970e46) (w 0x170c3c8838b0bb6 0xbe45a3881f011e 0x21d448e82950666 0x1c34d86290c4a)) (q (w 0xd5c4b183b90d86 0xa4449284d111fa 0x123a1c5c8a71182 0x174c36884a308ae) (w 0x6d417180d704c6 0x98e180808f0eb2 0x12ac3d882111f89 0x263c3a28263103e))) (q (q (w 0xccc395829312fa 0x21d448d83011862 0x246446c85e50c5a 0xee436188db1096) (w 0x98e26888fd0a3e 0xe6406c864d0e2d 0x84440f814d1686 0x12ac2d6855f0f62)) (q (w 0x151426a8475087e 0x2a0c56c86af0c6e 0x1cbc4be871f0f26 0x2364618872b0e5a) (w 0x166c34d836f122e 0x147c34b83b90d86 0x247430484d111fa 0xa444b1835704c6))))) (q (q (q (q (w 0x249445388c1000e 0x1ffa149c38b123e 0xe640a689d5043a 0x3e1c56c83350a8a) (w 0x1cb438f8a770f26 0xcda199c91b0e56 0x1b3c1cc80d90e2a 0x1ffc662814d1686)) (q (w 0x245c111821d0fb6 0x1c34d836f1096 0x25f446088a70772 0x13547c144578e3e) (w 0x331456c86af18e6 0xccc34484570f22 0x1a5c1dc884b122e 0x229c131891d0c12))) (q (q (w 0x246c1828307124a 0x88c3ed830110ea 0x1b0c4b183571f8a 0x1ec448c88db0522) (w 0x247c46082930612 0x207a131c0070716 0x1ec47e282630422 0xe2c48f82930612)) (q (w 0x230446d891906ae 0x258c14886c3000e 0x18b4305808c84c7 0xe6a149c6290f12) (w 0x23c40f8fd519b6 0x1c4c36c89bb0102 0x24842da85ef0ee6 0x24745948451052a)))) (q (q (q (w 0x18943cb88fd1236 0x1b0c00388c10c4e 0x229c48982630522 0x207c1088c94860b) (w 0x25f425587b10c72 0x236c48c83f90e56 0xc1c7e98a76860f 0x1b0c31588fd1236)) (q (w 0xa545598abe860f 0x247c1838333923a 0x258c1498875060a 0xa4400388c1114e) (w 0x2c82182c91304c6 0x18e449086f30b6a 0x23f448d8b2908a2 0x207c3138797052a))) (q (q (w 0x3f2c5a3891f123a 0x258c14988750602 0x23044538913060a 0x98c14886c3000e) (w 0xc1611185ac8527 0x113c69987730bdd 0x248433985b5182e 0x2e3c35d82950762)) (q (w 0x21d448d891d0d82 0x229c31486250f2e 0xc1e2b286c30d36 0x2a0c3038b3f0c6d) (w 0xfe453b872f171e 0x131c30e861a86af 0x2c6436086730cea 0x246c1ab83b11fa6)))))) (q (q (q (q (q (w 0x2304453862f0c5a 0xc1c48f85650d86 0xa44131829312c6 0x17cc60b438b800e) (w 0x3f4c58c86c10ce6 0xd5c2b286c30762 0x159446088a71236 0xa4c4b18307123e)) (q (w 0xccc003829104c6 0x229c183838b10ea 0x98c14880071182 0x16a2183c9630526) (w 0x1e5c32386bb0d3e 0x277c57643338d86 0x3f1410e891b14ee 0xc2418087b110ea))) (q (q (w 0xc1c17c8333123e 0x2464149856512c6 0x1b0c00388c111b6 0x1a131c2630522) (w 0xa242f14291948a 0xa4e18d864501a2 0xc1e48c860f15cd 0xa544dd87210735)) (q (w 0x23c183891d0667 0x145403c829310ea 0x236c48c8517167a 0x23f449283b903ae) (w 0x1ffc45384770522 0x1ec40f187db03ba 0x23042c8881f03ce 0x258a148c00704c6)))) (q (q (q (w 0x1dac20883079f66 0x15d42bc842d0082 0x1ec43ed82910b62 0x7740f381e30ffe) (w 0x24643628591103e 0x98c0eb800711b6 0x8343ed42919182 0x1ffc216835783de)) (q (w 0xe2e2b385610ac6 0x16347c08b81103e 0x2e0222bc8db1232 0x75c46d89190aa6) (w 0x1dfc43a44a385f2 0x1e43078293123a 0x246428b8a81167a 0x244c0eb88a711b6))) (q (q (w 0x181c460826308ae 0x10b2149c0070c86 0x16c42ba8579060e 0x1ffc3d887db0526) (w 0x23f40ee81e703c6 0x16442c78477103e 0xee414882f90946 0x229c46d8919124a)) (q (w 0x2304003826303ae 0x27e41ab87fe8523 0x3e045c0881f0af6 0x2fe2149c8db1232) (w 0x18fc3608643050e 0x15ec2d88b3d0c2e 0x7740f187ff0fb6 0xa441498591103e))))) (q (q (q (q (w 0x1c46088db1232 0x98a148c26303ae 0x16ba149c0071702 0x24641c5430796de) (w 0xd5e7c0881f11b6 0xbac1be81350191 0x3e40d7809706c2 0x3b44ee438b9e9a)) (q (w 0x4e4049837d1526 0x3440668039026a 0x16c459e80790716 0x1a6c1c5c8db1232) (w 0x1ec40ee87ff03ae 0x207c0f187db03ce 0x98c00386c50b22 0x3e41f444579182))) (q (q (w 0x69c0d584630947 0x397405d805d00c2 0xb3409c81ae898f 0x131e2638f350192) (w 0x4e405d805d1525 0x3440668039026a 0x16c459e8079098e 0x115c43a8fb9123a)) (q (w 0x75c34d88db1232 0x229c23b89250772 0x163c47e858d1226 0x7743ff8291123e) (w 0x78c3ed81e70f62 0x1c3628591103e 0x118a22bc8c104c6 0x277406880c900c2)))) (q (q (q (w 0x67c08e884d123a 0x50c2ef860901ee 0x258c353877b028a 0x247c45389250772) (w 0x10b4020876b0522 0x236c48c85790aea 0x115c2d181e70f62 0x7743ff81e30fb6)) (q (w 0x1c3628591103e 0x1a6c13181d71182 0x3440cf8144898f 0x10b402084c705f2) (w 0x115c2d185750af2 0x78c3ff87b10fb6 0x164440f81dd03ce 0x230446d89190d8a))) (q (q (w 0x115e13181d7000e 0x122458584610175 0x30f43098f351932 0x1e446d891917de) (w 0x27b43038cf688c3 0x26ec228870d0ede 0x23c230891d052a 0x14542878b3d10ea)) (q (w 0x236c48c85b10716 0x23f40eb80070d36 0x1ec40ee87ff114e 0x207c0f187db03ce) (w 0x21d418088c104c6 0x1f6c2d8838b0a2e 0x79c0f187ff0f62 0x11dc40f891303ba)))))))))) (q (q (q (q (w 0xa4c2c8858d0b1e 0x1c460869b114e 0xa4448f826303ae 0x1644106429188ae) (w 0x7740f7881f0fb6 0xa442bd89f90ffe 0x230446d891908ae 0x2cec106c263000e)) (q (w 0x60a148c00704c6 0x2ecc183818715e2 0x1a6c1b7811b13b6 0xd5c7c0881f03ae) (w 0x1c131820d0d86 0x3f1c4b142939182 0x1f6c0f783078ffe 0x236c48c82910526))) (q (q (w 0x83436181d7000e 0xde2003c2631182 0x8361b08251153e 0x98e2a48b1d1e85) (w 0x11ec02682c300d9 0xe6c3598103020a 0x1b643c98b43031a 0x1d943af86fb0dde)) (q (w 0x3e42026c14d0776 0x1c20184070646 0x40e18c8b8680db 0x100c20383231f69) (w 0x13ec7354105800e 0x1a1434589748523 0xdf41abc3450527 0xe2e17f8aba86f3)))) (q (q (w 0x115e4468593195d 0x103c76182971d59 0xdf41bf8ef304da 0x6d40db81470202) (w 0x37a4771440f94fe 0x2144321864504da 0x12d42a489311256 0x103c4be875d0b42)) (w 0x230ca7f0b6e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,12886425686),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(15,20771215915279992755492794126762762269),(33,7822338328240803946633),(37,869298093920854161),(38,480499473145944359174848778923432426545168),(39,20771479611373918284407259527203119136),(45,111611974123661),(54,837757502158413910),(62,626464157735231702525732356240),(70,1982550),(75,103916131229862),(88,589326561720673477681873141904),(91,927837191354318991),(92,71939794188743398680805580),(105,123159127916630),(109,52174511276858908223245567086349860904),(112,544757697290793403921059741836),(113,116560246309013),(120,134704335896755),(121,8458230324886023307713366859161626),(122,703177750965524787600633831443),(129,8892199938873347154088),(130,1139512971044724822),(137,616566986126428274669580058797),(138,8191142586083542507606),(146,9187577560622870315190),(168,9335174031210079281335),(170,11585037196439035723823),(171,11142657661718971670542),(191,837756402579759239),(262,57128497300361709953925264),(282,80273610948643),(285,194621209362531),(286,873790146729820294),(287,873792345753075846),(288,873796743799586950),(289,124804368777350),(290,11419319741546961422224856298497859665496098856992),(291,14905419600110310195234),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(301,107214464712872),(303,453105701636843405805099409422),(304,131948241231951),(305,2535541388330389455694742132350993),(306,10847144912192706764806),(311,824258249557917830),(312,100066833784966),(316,106115422748829),(328,9150512855415463272465),(329,16644980823),(340,837765199746654346),(341,1053937981860438154),(342,1053944578930204810),(343,1053944579064422538),(350,25942769225122153478127861994331950864809295323162),(386,1013431976714248337),(387,68917073752772812898746396),(408,1080969475564880016),(409,32340979549718945017839630),(411,11289920813158069854226),(413,100617461874835),(415,846779546430816403),(421,1914091971288039472),(422,1089973376486105234),(423,1094475326913101992),(427,1116995524207468631),(430,114859759342597481028821024),(431,517249969341432039186687935647780430217282),(438,9002857884217955819673),(440,86440299278989811010232334),(444,1116995524207231063),(451,1080987069697228864),(453,96718529974000387191210001),(467,6899906541816393212043),(501,1135012671898730652),(502,132507124605101),(506,15973605535),(516,80273610948675),(517,12175328513094859710474),(518,282280555275775397087943393298),(519,47523694113045575994704466936722612238),(520,1085466478122246230),(524,14499591248083033849922),(530,136904567423128),(537,100949106358957323512569887),(539,932356187030143111),(540,13826064583),(541,8781650092016033923266),(545,15637995654),(553,6494033124652764766350),(554,1008893187613794337),(555,8228067565338995638289),(560,97918720846598713854630456392314632520384842635916748980932976654),(561,1071985917487882413),(563,8781708647057862017163),(565,981897982156300426),(566,70730351788228314701971594),(567,1053962173263995018),(569,480376050056056005106037104785),(582,76171514204273411884474535),(586,1071978771669180618),(587,113813011087502),(588,1076488417939357864),(589,1071977121730609294),(590,76171219020329538498928782),(591,71939277553795349765021835),(593,623979815212880184710983262357),(600,6899789433930282745942),(607,68624640861643135630788375773324894246),(610,119860996235410),(613,11585379470010715684887),(617,1360181098931675150),(621,9335146998616863203509),(640,136354475475033),(663,7600896314770914394139),(683,6752197464743073595478),(702,9335079443521531822237),(706,1135030266232520860),(707,1094477526070509718),(729,63145672633752686771464434882573721647),(731,932347939015483531),(732,1917155),(733,1982691),(735,139104932995265),(742,10552361790336296804366),(747,13724918087124272185396),(752,131957033337000),(757,13355929156955920621615),(758,71939314388726255191449766),(783,1080994218401956012),(784,1135037413930401964),(785,1135039063399170220),(794,1032515441575152628214060523546),(796,86441553765684210439553055),(818,1135043461781430389),(819,1013397337668722827),(827,75264672202539662455619765),(828,9150688575525389566132),(829,1117027414004367540),(830,1135041812513849524),(831,9298276039463032750258),(835,2031798),(838,139104933011688),(842,1139544311555612853),(844,37783396411922745173442592),(845,1491030),(848,16711983320),(852,1121520015226888345),(867,117570471175457090184601610),(868,8781650098613438759051),(869,14499438098204019736582),(870,14647012050793696149510),(871,14315123789751604543522),(872,15089733908562725388294),(873,15089887040847405711394),(874,3023169),(875,3514655),(876,3547451),(877,750248187656341085507639566350),(879,72846451619420630209118346),(880,3514641),(881,1139547611231813809),(882,3186971),(885,3416349),(886,1085473625216540847),(887,3547421),(888,1022595298862544476828044877838),(892,1121529912374952103),(893,3547423),(894,14499591230488700059682),(895,123709756276893),(896,3219763),(897,4612122915974116933661),(898,14942313105852063088706),(900,3350823),(901,139104596893867),(903,3481903),(905,3547439),(907,36272091640008663909163026),(908,80273610948709),(911,3383611),(915,309519165923766777377276010522),(916,8892389113150192607367),(921,3547457),(922,711649014735487006),(923,2028448957264014187361744988487686),(924,80273610948710),(925,1139547611231568050),(926,1089951383434608754),(927,15052993570294320398402),(928,8781695119764224868416),(931,3481935),(933,139104060383445),(934,3449175),(936,3383643),(937,2842911),(938,3514715),(940,19647258394216945615552526),(941,1080944184179867760),(944,3514721),(945,702641815480746012),(948,564568668182836499153134264473),(949,7969808679346547925128),(950,3383659),(952,3481963),(954,8191075032088662122631),(955,1116972981198831736),(956,8855274911783164182555),(957,75263601827462591728287792),(958,1139544862318485724),(961,616566986015765833424005963970),(963,1053922586415644778),(964,16040878255),(965,16913465468),(966,136355885244595),(967,136355885326525),(969,3416445),(970,999912930152931467),(973,11585037196439035699226),(977,26296350451642499535708185),(978,8855301942176215605295),(991,131955220938849),(998,684627416971264024),(1017,1292566082363998234),(1033,11585118278274758623261),(1034,12215107614),(1050,783706608773414958),(1052,819735405792378934),(1054,837749804301860922),(1055,864771402066083904),(1056,1418702609883955260),(1057,95668787273865),(1058,1026919683100868776),(1060,927821796849270862),(1062,98967590600790),(1064,981864992377716826),(1065,1008886590141939808),(1066,86441553801713006451875865),(1067,1085489569880162446),(1069,70729097265498520043225259),(1070,73450877460088965743984778),(1072,8633918497494601515146),(1074,1053958323832209555),(1076,76169447916702588174860444),(1078,1135006073687965820),(1079,6715398548333900587023),(1080,1117005965339533409),(1081,1080959577744744497),(1083,67706745750898610778406958),(1084,1425454),(1085,134706416476306),(1087,9298028305192797995054),(1089,105565330792512),(1091,601707171482019217629267410998),(1097,819754099772031030),(1101,1117015865104736310),(1111,837768498281513018),(1127,16241918016),(1137,76473745663674069454127261),(1138,626471110534659224960098320523),(1143,1071977121730633922),(1145,86441553801710807428620317),(1189,1053941280395296874),(1201,248),(1213,8264925050529462878257),(1214,3383583),(1215,2629919),(1216,8781713157805322133643),(1217,68915929865476964667949194),(1218,1292568831210160160),(1219,19647258394216945615585302),(1220,10551947470165694996502),(1221,19647110815760756311769105),(1222,1094478076094898203),(1223,3383599),(1224,2892063),(1225,1589788262728384526),(1226,131951059845217),(1227,1080950781651984414),(1228,8191075032089131950227),(1229,2028448957264014187371642338213922),(1230,1058466323519676623),(1231,130857723322563),(1232,999912928475046027),(1233,1058448728514674830),(1234,1116971880479072353),(1235,100617059246215),(1236,8781650092015765217415),(1237,2482463),(1238,100617260572819),(1239,12282380311),(1240,8929061901823508865193),(1241,121),(1242,10551947470165694996494),(1243,86441775180659589822799886),(1244,16644489303),(1245,11142315338119512449038),(1246,616555801939071663091001532552),(1247,8965991420966902775942),(1248,8302034728504513446033),(1249,282280554095039643588122443794),(1250,1139547611030003880),(1251,109962371203209),(1252,109413085282471),(1253,1062978716488294539),(1254,1364608281359892494),(1255,1445688469694529562),(1257,1139547611097555145),(1259,27808651491857247890653210),(1260,309521584070576447957808676896),(1262,80273610948694),(1264,136905574064281),(1265,132504104542368),(1266,3121473),(1267,707150362641645626),(1268,29319845736440270149648410),(1269,129207314800782),(1270,3416379),(1271,2580767),(1273,1134987379708313724),(1274,9298010295745849467036),(1275,9298028310144358809756),(1276,9335079445721964413122),(1277,8191345281055478882458),(1278,139103322202272),(1279,878304192523108507),(1280,64080595611984007657504902),(1281,122060556427459),(1282,1414228693312036890),(1283,16980418780),(1284,12214526006),(1285,8301904128513366237320),(1286,8781442908839042203787),(1287,869298093920985248),(1288,16912924796),(1289,9335079443522806939842),(1290,2434136757675242939008448914014232),(1291,16644833376),(1292,8191286701821508403339),(1293,16980418748),(1294,16644522042),(1295,16644292638),(1296,123709622239385),(1297,8191196629828960985235),(1298,139104933011672),(1299,106115422896301),(1300,133606032556210),(1301,16309330098),(1302,7121267458605139001480),(1303,103366643826827),(1304,29319845722916825407553568),(1305,7084265876919165763648),(1306,8781708627814328426662),(1307,1062978718233223343),(1308,136355683762240),(1309,133055940132951),(1310,16242180192),(1311,61149619872303440003254394609966907424),(1312,132504104698031),(1313,1139547611231699122),(1315,3416411),(1316,76473745654665222811222210),(1317,1139547611231748312),(1318,2744607),(1319,1139543212849471664),(1320,121508719665298),(1321,1085473625686253728),(1322,13423403142),(1323,8302034751046783672473),(1324,133605831188693),(1325,1876089),(1326,2031845),(1327,1134992872366907451),(1328,837755299443515453),(1329,8929061886975671803965),(1330,614054529363309102598229131288),(1331,8265123215508995563547),(1332,138555110088899),(1333,8781492448984833335435),(1334,133605831123122),(1335,14508844000472858901004302),(1336,95668787273862),(1337,1085498363892539559),(1338,8781519474430888452238),(1339,1982567),(1340,837756402579324955),(1341,7121285486199667286183),(1342,2040037),(1343,102816619372691),(1344,1085498366644265136),(1345,3481969),(1346,1135030266030686301),(1347,1071985917487980717),(1348,94905289007684416478355482),(1349,11806208971939372072977),(1350,6494024117452704669832),(1351,1080983767000817754),(1352,130856783569091),(1354,131951059804246),(1355,8929296118140921331824),(1356,106115020251296),(1357,8744765618765524795548),(1358,132507124990001),(1360,19647258394225192691040270),(1361,42041886246269303741712400101287477280),(1362,1711502556964683836),(1363,71939720181062681064751242),(1364,131956429406352),(1365,9298167940976341516444),(1366,76169447916702588443394204),(1367,623994624701744420907103101084),(1368,9298244486775166017692),(1370,932333094467453063),(1371,71939757236704607076925582),(1372,1071985919098216587),(1374,1134992874514653275),(1376,9039913523944877555868),(1377,1080947483117101080),(1378,1080950778497318929),(1379,79172421296214),(1380,1071960626908471438),(1381,1071952929991499918),(1383,3416427),(1384,23879015370781403396653070),(1386,122060489121946),(1387,109412398870107956040917039),(1388,14020088508102268911676),(1389,999912930287149198),(1390,8412728729038447247554),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,999912930287083655),(1394,1080969473349509184),(1396,16175055055),(1397,9187505493132019597506),(1398,1139547611231649980),(1399,136903694622889),(1401,999899733328912531),(1402,60453412140099823989784715),(1403,9298244511517399384268),(1404,5132066196407620016681475903127746),(1405,8191075032088930558091),(1406,1094477526070542490),(1407,869297544030929050),(1408,12953428128),(1409,131947167342609),(1410,1103485275349622938),(1411,1589803657770450970),(1412,981870486445580315),(1413,100616656593031),(1414,9039899997201130422428),(1415,626471413208890032881827225804),(1416,8966135555399117086874),(1417,1013412731167121555),(1418,123708011577497),(1419,12986944727638752886809),(1421,1008911880251637793),(1422,1292586425544015904),(1423,29319845722898681519357974),(1425,10551929440923711389721),(1426,1094498968359362743),(1427,27808651491856696322809878),(1429,8296213655892576140887563882840074),(1430,139104597278893),(1431,70730351792736862400528588),(1432,11806479192865420607517),(1433,123709555335328),(1434,986391685037965471),(1435,12986944727638752886807),(1436,106115489833113),(1438,8412728726838417309849),(1440,134702725243050),(1441,10551803340134145040406),(1442,5756068777307792465944),(1444,1085498367852011693),(1445,7637771797866612899974),(1446,8191070525190499868814),(1447,1099011914909311159),(1448,986376289995956366),(1450,67405252305399181156139142),(1451,8966176068551893532811),(1452,106114214789265),(1453,5903665248452677296264),(1454,97318457368710),(1455,139101174235293),(1456,123617277192009961460531234),(1457,100617260589203),(1458,106115422724249),(1459,123314123386402266375848002),(1460,139101174210713),(1461,15772401871),(1462,8191286701271417012363),(1463,8302030247994227081244),(1464,8781650098613438783627),(1465,1288108110657085462),(1466,1080969470195392576),(1467,1013431976445812881),(1468,1589788262728417302),(1469,106114684493969),(1470,1022417731398590602),(1473,132504104698025),(1474,100617462104238),(1475,100617260744872),(1476,1099011914909565140),(1477,133605830877331),(1478,1121529913046130869),(1479,1139547611231781084),(1480,11584965138294637936671),(1481,71032804631083553853604034),(1482,131957033336999),(1483,100617260572807),(1485,1121529911972389045),(1487,136905574187175),(1488,16175161566),(1491,1558330689396105298),(1493,869297544366383261),(1494,76473561164708137047490754),(1495,123709823844559),(1496,1418702609883824188),(1498,10551893412126692425745),(1499,12282380423),(1501,1013431975707648145),(1502,1053937981860438159),(1503,2312442300053332916468614301057042),(1504,134156727500883),(1505,134156726722611),(1506,981886983818403975),(1507,10551947485558790660121),(1508,133602944999571),(1509,12282150963),(1510,1139540462862344379),(1511,100617260769449),(1512,1292601820317450300),(1513,1855551773738762300),(1514,27808651527870649867649046),(1515,8781650092016101032075),(1516,940939013525403965817992208413),(1517,19647258430245742634549270),(1518,1085498367852019885),(1519,76171182144862937690120394),(1520,71938244396500788295458962),(1521,12281339927),(1522,8855306445777454497936),(1523,1085473625619144864),(1524,12765709898993713274909),(1525,14161469587),(1526,1139543212648267957),(1528,29319845722916825407553565),(1531,1067481768373346442),(1533,1085496717980950733),(1534,132504104468625),(1535,132504104444049),(1536,5903656241253288337544),(1537,1715924790516842528),(1538,37783211944482009621430304),(1539,1080987069696950302),(1540,65289816489413132611166344),(1541,76473192009122789901680778),(1542,1139516821147566234),(1544,76473450479740094625972418),(1545,846779545692643467),(1546,1058449279075721355),(1548,9298240007917838819515),(1549,1058452027854921882),(1550,133603213631654),(1551,2434178864865468816020628893401122),(1552,8412710713539151020189),(1553,16712106073),(1554,128105386942614),(1556,9187505488733100589209),(1557,136905372664009),(1558,9298280542512233480372),(1559,11806479192865622130720),(1560,11806479192865622065184),(1561,139104932921525),(1562,1139547609687875765),(1563,505132735110880798464608911496),(1564,842273747780214938),(1565,134706416558269),(1566,1139539913106366621),(1567,309514329630174497402702397472),(1569,136905506881717),(1570,8966176069101918019757),(1571,1094498968963268755),(1572,626472924476854024459007885506),(1573,1094478076094898330),(1574,1121529911972421813),(1575,53199119357155448965939336),(1576,1139544862318100653),(1577,16175055023),(1578,106115422879917),(1579,1094477526070575272),(1580,932332544577454225),(1582,15101190319),(1583,71939757254709658328088714),(1584,9039931532844889342146),(1585,9187564044322335940742),(1586,76473745672681269380055234),(1587,1085498367851995281),(1588,8296213655892576140887563882962958),(1589,564567761377705758646892470426),(1590,10551947470165627813902),(1591,1288112508703596558),(1592,14020088512500852293692),(1594,10551929453568162258958),(1596,111230362982079015997546604),(1597,106115489833105),(1598,8966176086144348250251),(1599,1121529913046376658),(1600,133603213631638),(1601,5111783787106199801156788100366530),(1603,1094477525197996179),(1604,626472622208523650349258932396),(1605,8781650092015966339207),(1606,73449401725068866288173190),(1607,8191178615430451511443),(1608,12281339943),(1609,139104932790453),(1611,1139544861915709645),(1613,1139544858761240749),(1614,12953550897),(1615,1135041812513890484),(1616,9298280542513307263156),(1617,37783211944479808718872593),(1618,8191178615430451503246),(1619,8191286701821508370577),(1620,106115020071065),(1621,12765561280206010277917),(1622,116009685147786),(1624,1080963975791517750),(1625,927841586380546102),(1626,1058448728716075162),(1628,309517654212968340240143351840),(1629,1058448728715903115),(1630,123615100291544634567647238),(1632,8412728729037172129949),(1633,29319808829428677921341469),(1634,11806208973589042167833),(1635,106115020095645),(1636,1139531114798727325),(1637,842272647530389658),(1638,29319808829438021958082586),(1639,133605831155925),(1640,8781442908838773792903),(1641,8892402596458196713614),(1642,119861331779730),(1643,1139544860908757171),(1646,8301877102517555536017),(1647,119861331779735),(1648,71939757254718455763255434),(1649,1099011912359174291),(1650,76472675500278829288685715),(1651,128105319817359),(1652,12987070831177165439005),(1653,1121529913046163637),(1654,106114684543121),(1655,846779546028318867),(1656,1085498367919235245),(1657,10551947455322220896270),(1658,5829873742162616893457),(1660,8191178615430451511449),(1661,1950150451093954574),(1662,990904631520239629),(1663,1080987066475610142),(1664,549704017281778184386761113630),(1665,1121520013012050013),(1666,873796744135131270),(1667,8966135548799832473746),(1668,1008885488952279119),(1669,71938244391981243870298246),(1670,1008928376214077536),(1671,11806208973588706598929),(1672,18136064235225958058344462),(1673,8191340745017036750987),(1674,309519165923789295375412863002),(1675,136904768397491),(1676,6862837375892594237487),(1677,1058467972115447947),(1678,1876088),(1679,1445681871819456550),(1680,132504104689837),(1682,16175194339),(1683,8744666513181148037259),(1684,14631223386),(1685,1053944579064422543),(1686,1080977170870575134),(1687,96718677547955175890878481),(1688,824246153117778006),(1689,130872971751863002314694698),(1691,623980117333641116426813300892),(1692,1139531665762648237),(1693,14020088509751939129404),(1694,14564253830),(1695,8191075032089131860107),(1696,1121528814340243657),(1697,1121528814205788361),(1698,13825138766),(1699,76171182144862937689718954),(1700,837748703112060986),(1701,1687630),(1703,16107044951),(1704,1966192),(1705,131955220553814),(1706,16106922063),(1707,711647911263723535),(1708,927828394320977935),(1709,1008919575893254240),(1710,8929034874177625145458),(1711,8412584591307564245127),(1712,564559297937638673671957897362),(1713,579413066993516285054074077322),(1714,12482961466),(1715,986391134678106271),(1716,106114684543129),(1717,986376289995923603),(1718,71939498793112749145948328),(1719,131956764057679),(1720,131956764950625),(1721,284755528881373903497283764250),(1722,837748702038319162),(1723,927843787484176442),(1724,54408008332827574003646598),(1725,846779545692659851),(1726,71938244450550581296488618),(1727,71938244450550581296488621),(1728,810742502202261534),(1729,711647913545687070),(1730,864790096045736000),(1731,824256600088977543),(1732,132506990272685),(1733,7084337941660231131200),(1734,1085464278964977830),(1735,927847082864672785),(1736,7084391984856363483200),(1737,102816283992218),(1738,999886538719502471),(1739,121510666330258),(1740,71937949244090909535092874),(1742,1139539913509036205),(1743,8781492448434943377550),(1744,1080966174814773306),(1745,9003105614084372316335),(1747,8264979100320718872634),(1748,1139543212648366256),(1749,788217355763310608),(1750,4503205015900996322278172613755014),(1751,1053921484756230223),(1752,16040878251),(1753,1116971880478941263),(1754,1117005966950203489),(1755,1135026963334570077),(1756,1090003060883603553),(1757,1117024658647875681),(1758,106115422920864),(1759,1139547611231781052),(1760,9335151511563211866284),(1761,927825092631789585),(1762,1139513522210095274),(1763,62568405207193859814269073),(1764,7195099482442733838508),(1765,6899802946929194852494),(1766,8781708649256550097071),(1767,1032515441575152628765896966170),(1768,1080987065535692879),(1769,1080987069696835680),(1770,79171347464271),(1771,113259362132054),(1772,71937580309207235918176398),(1773,76170628670473784838586524),(1774,8633787863964255625246),(1775,1004399485672153223),(1777,1523770),(1778,76171514204273411884482727),(1779,134702725243019),(1781,589330187723269991831885406374),(1782,16443531443),(1783,1013431976446140561),(1784,139101174456496),(1785,7490215850328657715346),(1786,1139547610761617589),(1787,711647912471945246),(1788,927828394321387550),(1789,1121528814339752105),(1790,136905574195369),(1791,1085498367650685097),(1792,136905372663977),(1793,10604044318),(1794,1294366),(1795,133051510874142),(1796,12765628834750780792858),(1797,10603913246),(1798,653100020690649137),(1799,8043694749126906568850),(1800,1121520013012099225),(1801,1085498364765012141),(1802,125909114495063),(1803,927825092632322126),(1804,106114617516192),(1805,134702456807590),(1806,8597088058640507715724),(1807,1080947479962837016),(1808,139101174358189),(1809,1071953480082833547),(1810,1080950778497720350),(1811,1089973376687440038),(1812,15772401839),(1813,7121294485151041167390),(1814,564568668182714883271296229521),(1815,8892199937224012447774),(1816,1071984816164249742),(1817,8781492448984833450123),(1818,127558382452825),(1819,58639839069350577686372486),(1820,1013431976714297489),(1821,123159866613912),(1822,106114214731921),(1823,15772377295),(1825,702608824829468699),(1826,139101174407344),(1827,1134986279256858703),(1828,1135020365459718241),(1829,927827294809759772),(1831,9187577552375861838018),(1832,79171683098703),(1833,103916131229846),(1834,8781708650907428405454),(1835,73146875086226835918618791),(1836,132507124932784),(1837,132506990280879),(1838,12282093703),(1839,8191178615430451536019),(1840,54408008319316225365721222),(1841,58336611359628462129799198),(1842,1121530463741468822),(1843,7084252339176946802713),(1844,113259362263142),(1845,1117005965339402257),(1846,7121168378859754864656),(1847,68917073752785460169080992),(1848,15973703839),(1849,71939794188743396533059756),(1850,139101174227101),(1851,8929061901823508881577),(1852,106115020087453),(1853,7158160955549053763722),(1854,136904768463029),(1855,1067448230181216398),(1856,133602945179814),(1857,39549157744366023161490262293113553030),(1858,71939498851661743459262606),(1859,8412584591307564245094),(1860,1116991675178483832),(1861,1071977121730117771),(1862,1139543212849234093),(1863,8043492070650799120522),(1864,1049431082355728518),(1865,1013430877135913114),(1866,1067447680156934282),(1867,878304191180750906),(1868,846779546229465235),(1869,70729281732942006387622062),(1870,132506990764208),(1871,1139543211641372845),(1872,9298276039463569621170),(1873,76171477315285562806427828),(1874,1067456478330634413),(1875,123709823770784),(1876,1094477526070599854),(1877,124806650757288),(1878,8412557571359201657000),(1879,564559297457987292910505246854),(1880,8412526040113757872262),(1881,106115422871725),(1882,106115489980585),(1883,547230857286301562250231775387),(1884,8670843516337842946223),(1885,123615100178952994481725446),(1886,4746648406249975715556685142917288),(1887,56524034363531698090623006),(1888,1085463728873414798),(1889,68915671624569631903293594),(1890,1090000867967975594),(1891,68915893003520062491336849),(1892,1094478076094898346),(1893,109413689245831),(1894,133603213631623),(1895,8412557571358731862166),(1896,8412557571358731853959),(1897,9335169527061367193780),(1898,102816283967549),(1899,7969817682696907849863),(1900,75263934283211826116313222),(1901,9298262511619103187123),(1902,1657454962584387632),(1903,76171182144862937689759914),(1904,5829819707764255350814),(1906,338959124366105155195476912329339973025926),(1907,711652314142826630),(1908,1135044011537268916),(1909,9298280542513910939817),(1910,1013431976445862045),(1911,6752224486891466080280),(1912,810742502202212376),(1913,100617059377302),(1914,927840490828922958),(1915,76473745654672370307670192),(1916,5132066197919035590657188356817064),(1917,16175186149),(1918,133050705985670),(1919,4543740127267698194077913040633991),(1920,86446239585456102966550542),(1921,8633778846316015902747),(1922,8633913996085943459883),(1923,1008905284121591904),(1924,684626314707345437),(1925,711654509138894875),(1926,837756402310529047),(1927,1008885483583037465),(1928,225322920576877649162462814222),(1929,98967590600806),(1930,139101174407328),(1931,8929251051358054056050),(1932,70727990267133884027461647),(1933,264946673646399610962649014289),(1934,40213893347573537596200208750065614895),(1935,981891933634019483),(1936,869298093987979409),(1937,8191075032088930541703),(1938,11806425149670160719904),(1939,8412557571358731714695),(1940,1135039063398908045),(1941,166038135464103),(1942,1103488573884522677),(1943,23878056036510077672480790),(1944,41875225666782005104206695762565955729),(1945,940940824516056648283975024672),(1946,594269253716565678909459382412),(1947,711652310853885985),(1948,869298093920878737),(1949,1099011913835569335),(1950,1076485117055426698),(1951,869298093786661009),(1952,10551749296938616569873),(1953,86441553675605619815735313),(1954,5903674260600472584327),(1955,6457081089160232771719),(1956,711616023278788623),(1957,549693740342265188077213368406),(1958,810745251450986582),(1959,123315045737123898500644930),(1962,1711436585662906445),(1963,100616455266439),(1964,8080516162637052035158),(1967,73450656243290664481652930),(1968,704567),(1969,7969817686545534189703),(1970,8191142586633432547473),(1971,8781708621766947094667),(1972,702630267856855126),(1976,10551893420373096783898),(1978,8781474434586323828871),(1979,8191075032089131884683),(1982,8892402629446632841386),(1983,131947905597519),(1984,999846400638591007),(1986,1121520016166224025),(1988,5903674262249740066958),(1989,1094498968896159890),(1991,131951059714127),(1992,869298643206905942),(1993,869290945887281238),(1995,18136064199188363872485390),(1996,788217355561517072),(1997,68917073743771113484451993),(1998,1010195645752699359689353789506),(1999,131957033476264),(2001,9003105605290091569330),(2002,71937801674643019266326671),(2007,626472924403071551762119073945),(2008,11584825526706189361181),(2010,1139516821281767510),(2011,7121168378311140450390),(2015,11584965138844997795871),(2016,14020088509750865256508),(2017,616563056637872164558351892637),(2018,75264044999740254328471712),(2019,75264044999740252650471581),(2020,139104396075184),(2022,12214657110),(2024,72846562308902719162171568),(2027,1292559484488859662),(2028,8458366497383650357368226083987487),(2030,264946977058585754074440089626),(2031,16241336406),(2032,8458542304514273450104985848602655),(2033,16644980822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576238,get4 s2576238 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576238 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xdfc146825d05b9 0xec40a38101075a 0x1bec1fc81b5036e 0xbfc16ec7330e26) (w 0x1186230887908ef 0x16dc17a826d0eed 0x1184040808310fa 0x24d42a485a10eca)) (q (w 0x11864188a7f0b32 0x118423dc5931cd5 0x17b2230c68511a2 0x1e2a263c00f04da) (w 0xb9c761446188c2 0x3ab46c3837b13ce 0x24c4495830f062a 0xe4c2d084b50a92))) (q (q (w 0x13561508c1289a3 0xdfc08e868b0e79 0xeac1d6834505ce 0x9b439e450f94fe) (w 0x12ec1be837f068a 0x51c0d985230202 0x143e53f85490a1e 0xc5415083a71de9)) (q (w 0x164c4858849061e 0x29fc25a84d10952 0x164c42443a7934e 0x103c287808510a2) (w 0x269c53f84d51d7e 0x4045b982f6881f 0x20fc13f8ef30542 0xb341fc8d851032)))) (q (q (q (w 0x1d4420783b1079e 0x1d943ae87330df6 0x269c17c8a7f074e 0x4040408758874f) (w 0xec413f8ef305ee 0xa840b584d51d86 0x234c4ad8833081f 0x29fc4d383a713e6)) (q (w 0x1a1449a43a785f2 0x3b0a287c54909a3 0x243a2a9c32b058a 0x143c2c9855f8d0a) (w 0xb743b285a10952 0x287c43c82f90106 0xe9e3c58461074e 0xe9e1d3868511a1))) (q (q (w 0x99c150816b1d85 0x23dc26385ed0eee 0x181c345835e88c3 0x12d44b884af0c86) (w 0x23d427c89350a92 0x11ec3cc84fb12aa 0x21e417f808305ba 0x13ec4188e1508c2)) (q (w 0x269c207877686bf 0x2e9a207c2f914fe 0x2c2c4ba85530976 0xd741c844619d9a) (w 0x25f4139872b07f6 0x1240b58b2b0aa6 0x1cfc38e84610eee 0x24d428784af0832))))) (q (q (q (q (w 0x23d453f836f024e 0x1e643ab886712aa 0x21e404182f905ba 0x1f0a207c8d1081e) (w 0x8f41c044198d0a 0x96c00b800d0026 0xb240d644619d5a 0x168223dc3d31d86)) (q (w 0xb1c1f842918522 0x266a287c3ab075e 0x1b9c0ae447988f2 0xe9417945538d9a) (w 0x6d4080808106fa 0x32a2bac1470366 0xb922dac05900be 0xa342dbc1b71356))) (q (q (w 0xdf41d7825d0202 0xb2c1d645c386f6 0x29ba2e9c2d50ba3 0x40412e82ff0106) (w 0x29fc1be837b10ee 0xf3c1e98f071616 0x25022f1c3af0756 0x2a144938c711b9e)) (q (w 0x214c379817d0f26 0xdf4080811d0366 0x179653f8147128a 0x17a644985db1131) (w 0x3cca22bc4570f4d 0x25f43ae86f30f26 0x35642c987b28be7 0x12bc39f460b8106)))) (q (q (q (w 0x3d3a307c4f909ee 0x1cfa30dc5a10966 0x13e427b8f4f1eaa 0x16842778b788ca3) (w 0x13b45ea46cd93d2 0x115a373c6cd09d6 0x282222bc6930a3e 0xc3c75647158d26)) (q (w 0xdfc2ba8267091a 0x6cc041810110f2 0xd140a38a7d036a 0x1a3c34589608aeb) (w 0x1c823a2c3450e43 0x32b43b7c243164a 0x1d141be837b023a 0x3ab23bfca7f02d6))) (q (q (w 0x4dc1bf828308f6 0x29f435286a30266 0x2c2c23d800c826f 0xeb402c81ac8f2f) (w 0x182c3c98fc090eb 0x21cc1fc87590e5a 0xdfc08082f110f2 0x3ab414182870bb6)) (q (w 0x21d41d883d3073e 0x3ec35387970482 0x198c76d8c9f083e 0x75c1a28339026e) (w 0x29fc53e82150402 0xa0c0098d7890fb 0xf4c099811d0d4e 0xeac1be837b079e)))))) (q (q (q (q (q (w 0x29f43bf887d075e 0x1dfe38a896314fe 0x1cd443ececd0e41 0x381a449ca7f02d6) (w 0x1a9a47bc201068a 0x4cc6c089618506 0xdf41bd83cf07a6 0x1dfc44988f70756)) (q (w 0x1dfe4b187150402 0x29fc0b5887d13e5 0x23de04187589127 0xbc4439810110f2) (w 0xa0c14385db06fe 0xec41e9839f1d5a 0x1a9c3cb89f310ea 0x4dc76d8c9f01f6))) (q (q (w 0x29f40eb83450672 0x20cc10a87c514fe 0x258443641378402 0xdec1e783d30266) (w 0x224c09b83ab06fa 0x4de4b187150efe 0x1dfe48484a712cd 0xc0444c85e90c89)) (q (w 0xc9c6fd45e985f2 0x21d60778cd48f2f 0xac41ad827b08f1 0x62c1fc83f7031a) (w 0x25ca158c3b107e2 0x2f8408988790602 0xec41f883f9059a 0x1b4c328435b8752)))) (q (q (q (w 0x17cc35683c30b82 0x1a9433186f30f26 0x25f43ae85a109ea 0x198c27a8ca288f3) (w 0x2002328c6a30d4e 0x2af42ad87f10b2a 0x3b24345880c8d5b 0x24ca449c3b1078a)) (q (w 0xd1434584ed0d9a 0x17cc0d9810106fa 0x2a140c080631126 0x1d8a366c1470b26) (w 0xdf243eca7f10fa 0x17cc0d981010e8a 0x21f41e2855b028e 0x29fc366859902fa))) (q (q (w 0x75c0de8e0b0d9b 0xdf40998c4290fb 0x3b5a449c3450a1e 0x107c27482410072) (w 0x226653f86a51db6 0xdf41b481330d49 0x1c824b0c50f0756 0x25da43ec87d1126)) (q (w 0x27461a289ab8d16 0xea408e806313e5 0xac24eaca7f06fa 0x2a142d084c909f2) (w 0x1bac395875d06b6 0x25f45a0801502fa 0x6cc35289f30de6 0x404099811d0746))))) (q (q (q (q (w 0x29f40eb837d13aa 0x21ac4ac88f914fe 0x6f441981471022 0xac643e89d110fa) (w 0x21f415888931355 0x4de4b181370e2a 0x220a158c5971b1d 0xd14467435b826e)) (q (w 0x379c23d8d848993 0x1a9441f828302d6 0x4cc096811d0d4e 0x29fc463837d06f6) (w 0xd6c4b1822f0992 0x4dc3d582b1026e 0x18c76a85f2825b 0x4740a3883f0366))) (q (q (w 0x13241be89610202 0x82440c8a7f03ae 0x234c10a87f90ab6 0x258c09b835b025a) (w 0x4de17f88f6825b 0x4b4158c693111d 0x11ee1a28a3a86b7 0xdf40b5811d10a5)) (q (w 0x208c23d8a7f0bc6 0x4b446281d70402 0x224c51d44c986b6 0x258c264822f037a) (w 0x132609687b506b6 0x5f43c98a850d61 0x1a9442986f30cc6 0x4cc08e81470366)))) (q (q (q (w 0x11ec1be89610202 0x8244118a7f03ae 0x231410a8803078a 0x258c09684c9128a) (w 0x291c5f4412d86b6 0x2b121adc6f309d6 0x12ec4ba44c99c5e 0x16844c88cf289d7)) (q (w 0x226c3fa886f111a 0x168427d87c28bc7 0x156c724486f8522 0x37ea43ec86f1c96) (w 0x112c0224883864a 0x23de72889069137 0x3ab24d5c55b1c95 0x1a9c4e8cd210bb6))) (q (q (w 0x276e345896e93ab 0x276a4efc68b0f81 0x168425a84f513aa 0x276a4f3c34514fa) (w 0x29f435389d1096a 0xb1457f49f1868a 0xa0c7568a0998aa 0x4cc64f837f0d46)) (q (w 0x1d9437d857513e2 0xd1419c89df13ce 0x277e53e822103ae 0x96a4f3cde70025) (w 0x60411e83ab078e 0x1a9c352828313ce 0xdec5138133023a 0x29fc105821706fa))))))) (q (q (q (q (q (q (w 0x2a144ef89f194fa 0x27524efc715042e 0x27562d087bf09ea 0x1a9435181331849) (w 0x3b941d886b10cc6 0x82c5048ead1616 0x21e251dca7d14fe 0x100400d8d591abe)) (q (w 0xe842ba817d036a 0x1bec3c98a3b028e 0x75c4ea87650ebe 0x29f453f820b0442) (w 0x85c4d583390b26 0x88472485930442 0x1be439045758b26 0xdf41bd8a270266))) (q (q (w 0x15d638a89df0aea 0x26ae48684a90f81 0x35b22bac5750259 0x21e47598a751d0a) (w 0x35ca4eac0810106 0x1ecc3e084fb029e 0x6ca4efc7c30f3e 0x203c49a814f06b6)) (q (w 0x2d5c751435b89f6 0x28ee1bd8a69047a 0x28ec33289d513bd 0xeac1d883c70d62) (w 0x1e4c0db81b3028e 0x16843b2875f0df6 0xd6e1be810106b6 0x3982332c357150a)))) (q (q (q (w 0xebc53a8a7b0542 0x2046ac814710f2 0x1d9437d81b70366 0x404513837b10fa) (w 0x53c58f49df86fa 0x25e449b84fb148b 0x164c54286651022 0xdf4080811d13be)) (q (w 0x85c0eb857506ae 0x1c5453f820b0442 0xce42644575825a 0x82c2ba8e048993) (w 0x13ec4b84575825a 0xac2332c5a1096a 0xa0c4f34a698aea 0x21da4f3c6a70d4a))) (q (q (w 0x27541d788778b86 0xf1c1d889390bca 0xdf408e8853145e 0x214c4f3894314fe) (w 0xdec5138133023a 0x29a453f847b06fa 0x15d449c87b51046 0x4b410b82210416)) (q (w 0x1a4c3d3412d83ae 0x179625787368aeb 0xa4427d85931269 0x16542c242918b42) (w 0x6441d547378402 0x139476d4191833a 0x279e3a2871493ab 0x21ba534c4fb074d))))) (q (q (q (q (w 0xb7420787650b26 0x1f0c04182ff06be 0x13ec27c84f71c2a 0x1f14534897886bf) (w 0x14b44b08962881f 0x4b44f381910b0a 0x2e541bf486f8e2a 0x29f4099851913a2)) (q (w 0x27541ab86a50d46 0x27464378715025a 0x277c37c8c3b0d49 0xeac099811d1c0a) (w 0x28244e8837d06f6 0x16142c9852d14fe 0x21bc10b82210e2a 0x2746096873703ae))) (q (q (w 0x2756349847b111d 0xac453f8b0b10ed 0xeac1e383c91e0e 0x240404289d5075e) (w 0x16143da85930a5a 0x208c43782170442 0x75c096873713a2 0x16162ed87be825b)) (q (w 0x137c39bc4470a39 0xbca437c6a50d46 0x1f3a43bc297061a 0x129c48849d18d26) (w 0x387c3ec49d592e6 0x29a632287be93bf 0x41c53dc08f036d 0xc4c13382f49527)))) (q (q (q (w 0x2ace3458d5c953f 0x260e12d80131305 0x36fa55dc6691711 0x2c7254dcaed1536) (w 0x602479c8f30a96 0x96a55fc0170026 0x8fc35382cb0506 0x28bc0998c350d82)) (q (w 0xdec5db81910752 0x4b41eb89e706fa 0x279e38a8a7f0d86 0x1b9a566c3211d19) (w 0x2b9e2a58ad3829e 0x1a2c4a0880d1266 0xd144f3859303ae 0x165c1a28e070e2a))) (q (q (w 0xf540094af18e2a 0xa7c12d4aff945e 0x60411e83af1816 0x324c353828315fe) (w 0xdf41bd8bb70266 0x29f453f89e715e2 0x4b42cb85930e2a 0xf4478349e78d86)) (q (w 0xd140464af187aa 0x18da58fc69b1633 0x279c58f46d58daa 0x6cc0a38960963f) (w 0xec442685f307a6 0x1a9c5178f2d0506 0x40409989dd0d4a 0x29fc1be837b176e)))))) (q (q (q (q (q (w 0x24942a48f611116 0x164c48988db03ae 0x279c48a8597103e 0xa0c57f4961963e) (w 0x4cc4ee8c930d4e 0x29fc1be837b176e 0x246458f89610d36 0xf04123496193ce)) (q (w 0xe361fc838f071a 0x279e19083271089 0x26e258fc4fb11e5 0x18344b54b2192c2) (w 0x2c2c006496b92e2 0x25841ab8b209653 0x2cae1ea8ea49643 0x2cee4b0859309a1))) (q (q (w 0xaac2fb8f8b0525 0x28bc36081670596 0x6441eb83ab0752 0x20c4573880e967f) (w 0x29125a3c59703ae 0x1a145a34a458a96 0x164c5908b3b167e 0x2c86361812d12c2)) (q (w 0x285a59dc301127d 0x1792590c9611642 0x16840ac85030a0e 0x4244be8761036a) (w 0x262c3958731021a 0x3f7a0acc0830716 0x134c1d4438b868a 0x1a6434e83b10db6)))) (q (q (q (w 0x11dc3b285a10716 0x24942a482ff0106 0x17961e2869889a7 0x134c3d882150ffe) (w 0x75c49285490d0e 0x1a1a34ec9231182 0x3cb459446db92c2 0x1afc0b389dd1656)) (q (w 0x6441d58a2f0d82 0xf5c3408921068a 0x248c46d8919045e 0x164c489881f0d3a) (w 0x21e44b08b21122a 0x38320c8c6db0b2e 0xec40c683f900d6 0x28bc04a86eb0e56))) (q (q (w 0x6cc4ee86f312fa 0x404098811d022e 0x1ffc0a7854b03ae 0x207c2c98913042a) (w 0x24841a2837d0b2e 0x248c36d81910d02 0x258459089151182 0xfe41d88aec80d7)) (q (w 0x1e0446b87331426 0x175428c8637094e 0x181c2e486a3144a 0x30a20c8c3010cd2) (w 0xea231bc659082e 0x14b41d5469d90b6 0x3e8c5c746db8d82 0xc9c320485b8cd2))))) (q (q (q (q (w 0x3c5a320c6c30bb6 0x1904485496192a6 0x260c2ff4b219dea 0x2dd259fc6c31d56) (w 0x2d1e1ea8d850c82 0x2a822e8c3d50ba1 0x44a5a9c2ff010e 0xeb462882c50ce6)) (q (w 0x3a7a5b9c6c307aa 0x3ebc3204b7987aa 0x2dcc2968b7896ff 0x324c28c8a1296f3) (w 0x17e41554b81986a 0x1e342e8854100ce 0x5bc35f83ab0d82 0x1e36664857107ae))) (q (q (w 0x16e432c84151ebd 0x17e45fb45dd8bba 0x1b0443d854100ce 0xf5c0b786bf15da) (w 0x24325ccccc90ae2 0x75c0c88b9d8d16 0x1834756869c9747 0x2e8c4858b7f16f2)) (q (w 0x2e8e43c8a7d11ae 0x30d42538b290eb5 0x29fc53e852d02fa 0x15b443d85409653) (w 0xa9c033861f1b82 0x211458584a70eb6 0xeb41d583450672 0x21ee53f8a7d1652)))) (q (q (q (w 0x21ec1658ec90e41 0x2dfc00a8efc90f7 0xd1419c88451616 0x21ec30686190d3a) (w 0x2ca653f8a7d1746 0x4cc1bf828308c1 0xf4435b86a50d46 0x118653e8b2907aa)) (q (w 0x3ab408e829d1a09 0x1a9c02085df0282 0x2ca653e8c29085a 0x18025d1cdbf0e41) (w 0x28fc5ce4ba588d2 0xc041fc872f1506 0x1d6a397cdf51642 0x28fe0be83a1176e))) (q (q (w 0x276a590c6c31749 0x23c51f85c3068a 0xdea4edca7f105a 0x340098a3f847a) (w 0x1904756825b174b 0xf5439784a713b6 0x11846fa8ba30762 0x21e453f8a7d03ae)) (q (w 0x1cbe30c8b7488c3 0x2e9e53e811d1e4d 0x21145bacb7f16e9 0x2e9c41f8a2f0672) (w 0x22f453f8a7d0e5e 0xf445ba8d848e5f 0x22f453e872f07aa 0x37d45a38ba28e5f)))))))) (q (q (q (q (q (q (q (w 0x118623088bf0e5e 0x214c3538e5d1c39 0x14b40be8c2915f2 0x186416b861d05a2) (w 0x29fc53e85d10c2a 0x11ec517461d91c2 0x1cbe53f8ba710a6 0x13941d680ff1651)) (q (w 0x1af436d852d0ada 0x1cbc12a861d0d82 0x97a30ec8e114fe 0x2bc45bf893f0602) (w 0x2404047861d0762 0x11844708823118a 0x2e641178a7d03ae 0x21e42cc871514fe))) (q (q (w 0x118603586c3025a 0x187613f828314d1 0x2dcc3df46db8d86 0x1b043398583083a) (w 0x1b6c75685d10e16 0x211236dca7d075a 0x1b0c36d83d50c3a 0xdfc23d833914fa)) (q (w 0x6f40e0820906fa 0x1ac23082010b2a 0x118638a86c3025a 0x21141a285d11da5) (w 0x281a23dca1b0756 0x160e214842b0b06 0x1ac2cc81c106f1 0x32a1bcc4610e2a)))) (q (q (q (w 0x107c12080391cba 0xb5c1688ec90cf6 0x29fc12a82cb1656 0x92216bc6c10d7e) (w 0x2114768867b083e 0xdf41bf83450672 0x187634287768ba3 0x1afc16b85d1023a)) (q (w 0x286c53f852d02fa 0xb5c1ab83aa85af 0xe845db861c85af 0x9fc2da43a182fa) (w 0x16d677a88490a5b 0x36022e8c08f0b85 0x16d42e887350a5a 0x3b341be83af0262))) (q (q (w 0x29fc0eb8345183a 0xf541e883a10526 0x4b42ca887905ae 0x8bc0358a7f0d86) (w 0x1b0c09684610f1a 0x4c638a83790b2a 0xb5e1d682a71911 0x24c21bcc16f0b31)) (q (w 0x1eca1d0c9730a92 0x34a230c7c50a92 0x17ca069c13100d6 0x1a443dd452d878a) (w 0xf3c58245b58f4e 0x21144c183ae8c3b 0x2a2c1b882e28cf7 0xbfc39987130df6))))) (q (q (q (q (w 0x1b6e098869a86e3 0x1caa0acc38902b1 0x2de442646f18de2 0x246446d8b8116fe) (w 0x1b0c566472f9efe 0x260c55f83ae8eef 0x1bc637883fa8f4f 0x3aec534c4a11f39)) (q (w 0x1d840da84a50b42 0x2b36395873112fa 0x1cfa578c6c30c85 0x16822aac5590aaa) (w 0x1b0c746455994d2 0x2c16252855494d3 0x29dc4498ecd1eb1 0x1cbc10a8a7f1236))) (q (q (w 0x1ac48a88fd0b32 0x34c10486db0262 0x1d9467d837e8e5f 0xf142ad86989127) (w 0x156234cc923124a 0xb743698765094a 0xef41e086f1071e 0xb8a2acc08f0762)) (q (w 0x1cac566898f0042 0x23c2ac83f90eb2 0x18341c5869c8ab3 0x247c17c8af1159b) (w 0x170a578c8790602 0x29fc4ee817d0716 0x2ca61e8884d1616 0xc0448f877715e2)))) (q (q (q (w 0x245c46c81d70ab2 0x23c10a87ff1096 0x156643c8209103e 0x1bc41c786d31609) (w 0x23c1d883bd0782 0x84368855495e3 0xb8c25280d70296 0x1cac4be898f036a)) (q (w 0x23c57883f90eb2 0x248c56686c08043 0xc0448f87771652 0x1a642ac85450042) (w 0x1ffc2cc881f011e 0x248c06982150412 0x212c48a88c111fa 0x1ac0eb88d9122e))) (q (q (w 0x1cbc09888790db6 0x20042f289368043 0x34e539837e80d7 0x1a098c15b0dcd) (w 0x179601085598e2a 0x262a34cc6930fe9 0x1b6e49a87b30712 0x1cbe0ad854b0dcd)) (q (w 0x29bc1df827708f1 0xbfc09b898b036e 0x224c59b43bf8106 0xbfc2a483bf0202) (w 0x359400343bf8106 0x1fda449c02108f3 0x369c5694a7395a6 0x1b5c6348b66959b)))))) (q (q (q (q (q (w 0x13e404782e30e22 0x3c0894af189ee 0xbe418088b518c6 0x97414188af15e2) (w 0x289464986731c4e 0x1b0c27a86a70d4a 0x228441d8a7d10f2 0x2c142d04af1915a)) (q (w 0x2c1636b876118d2 0xef41e082771429 0x1cc41fc83fb05c6 0x11840984b298e22) (w 0x6c4041860b1657 0x2cae59587b2966f 0xee45a3c68f12c9 0x2cdc59582ff04be))) (q (q (w 0x3be25b3c59310f2 0x1a9c35285d90bb6 0x1eea5b9ca7d0d86 0x21e40418b758d1e) (w 0x144420b8b8896f3 0x29f4512866911c6 0x1b04306896e9753 0x4c478e8545096a)) (q (w 0x1a2c5d489330f82 0x1f060d8825f0762 0x1f045d9c2ff16e9 0x75c1178b6716f2) (w 0x1794010800710f2 0x1f062c981b11126 0x17cc19a89af1685 0x200449b801f16f3)))) (q (q (q (w 0x4c4494884f11ba 0x2d0a5dcca8514be 0x1cac4be871f0996 0x24b2265c3b707f2) (w 0x2f862c98bd58d1e 0x2fbe2a5868f100d 0x8545f0cbe10262 0x8400381d70f82)) (q (w 0xee472447c19126 0x6c46ac81d704be 0x17cc4b24bf39766 0x201c2ad896497eb) (w 0x2fd652f8bf517ef 0x2fd45fcca790369 0x351404781b10d1e 0x75c5f9821517eb))) (q (q (w 0x2bb44d54bf390f2 0x356412f868b0762 0xf8c4224c0b8362 0x176c34f86bf165a) (w 0x2dcc099837d0c8a 0x15c460582f910e6 0x29f40eb86c3045e 0x2fcc43c81b10b32)) (q (w 0x1c2f288930f82 0x14bc265469f8042 0x18da265c1b10ffa 0x289433485290ada) (w 0x1a2c1d88a6315da 0x29f4265808f04be 0x18de0478d448997 0xdec5db8c631b51))))) (q (q (q (q (w 0xe6414a833512ba 0x27b4403814d0736 0x1a3c5308bf90de6 0x18dc0d888791a9e) (w 0x132e26582f90602 0x16645f9869f042a 0x21e40eb81b10f82 0x224c2f28021000e)) (q (w 0x1a7e2cb8e0a8c6f 0x1ff23e0c3b71c95 0x1eca531c8ff02a6 0x298c043879f02a6) (w 0x263c38f82e30732 0x1f063e083f90e56 0xdf412e83351766 0x8042ca81c106fe))) (q (q (w 0x18dc34f81d71c0a 0x21e400385e51126 0x824702469f8042 0x24ea31bc6370d3e) (w 0x18dc003869f8d1e 0xd4450a46378042 0xcae143832a9127 0x263e31b80211439)) (q (w 0x16841c785471335 0x1d7425984af1516 0x13ec4da897d0e56 0x21ac4bc89370f8a) (w 0xecc1da88f912b2 0x13ec30d43b38772 0x213c46e8937197a 0x6d449a87b31252)))) (q (q (q (w 0x1cc44be8761136e 0x1d641fc810f0e56 0x2cac59b82ff0766 0x1ae03589348767) (w 0xecc10a8db70262 0x13ec66143b383ae 0x151e34289a4876b 0x1cac3e1897d1e85)) (q (w 0x25aa30dc3f90d0a 0x1b0434287c31e36 0x151430d83b10a8e 0x10622a3c4d10262) (w 0x203a2a3c54705fe 0x1cc62a5861b8d0a 0x151c10a84d10262 0x21e40eb898f0766))) (q (q (w 0x164c31b8021000e 0x16821d9c637142e 0xdfc2aa81011326 0xf041c7825d0da6) (w 0xfe41fd82e3077a 0x1c3428db4871f 0xfee01086370766 0x186a2a3c3b70c35)) (q (w 0x1cac4be81b5029a 0x23c2af486b87f2 0x21ae2a3886b11f3 0xfdc53283510731) (w 0x1bcc4be89ed0e56 0x1a14407814d036a 0xbec17e854711f2 0x28741fd821510d6))))))) (q (q (q (q (q (q (w 0x1c43c81d7024e 0x18dc2f2836f0042 0xece31b8a170766 0x18dc1fdc597143d) (w 0xbfc66145478766 0x8243fe88ff0f5e 0x229427d82010b2a 0x35d22f2c90f103a)) (q (w 0x21ae2f288170412 0x21e42f282011bed 0x1e7c1da87b291f3 0x8bc2ca84a90f86) (w 0x151c43585e511f2 0x21e400386370766 0x82450f422f8042 0x18dc1d9822f076b))) (q (q (w 0xbfc1da8418845f 0x840038879045e 0x18dc50b83b30c6e 0x4cc63186a6845f) (w 0xece1be837b176e 0x1c1dac68f1191 0x86010822f0a8f 0x30f45c785bb1ce5)) (q (w 0x55a117c6c30c1a 0x23222f2c6f70e1e 0x28bc12146378d06 0x21ae1a28ecd1f16) (w 0xdcc47cc8911429 0x8dc13b82b506b2 0xb8c1708a8b07f2 0x1bdc4be870f0e56)))) (q (q (q (w 0x20c17f869703d6 0x244c088888c846f 0xad63478fcc84ef 0x8dc0db81111129) (w 0xad404181eb024e 0x21e42da82b51236 0x97e0f5825e846f 0x246a15ac08305fe)) (q (w 0x21ac1b9ca770e42 0x256653f82b50762 0x25644b5cb750f61 0x8de2c98879046e) (w 0x7ac44682770db5 0x103c2a4835e8db7 0x6c43618a7f074e 0xa4a1afc4d103d6))) (q (q (w 0xd7c1eb8a7f10d6 0x21aa1afc8790d0e 0x1a041eb892114fe 0xd7c489892309a6) (w 0xd7e43c868703d6 0xd7c1d3c4190f61 0x170a11bc593046e 0x23f41afc1eb0e8a)) (q (w 0x356422b887902de 0x6c411b859911fa 0x25f4679423790f2 0x2a2c088872b0fea) (w 0x103e04181eb1316 0x155438284f70b41 0x1b4c12384af0966 0xef61de83c1070a))))) (q (q (q (q (w 0xdc409b898b0eca 0x2374400888d04ee 0x20c0f58929109e 0x2ca436b8cf284ef) (w 0x224441b87f506e3 0x20c13b869303d6 0x8dc43c812705fe 0x1a6c2ba85930d2e)) (q (w 0x262c3ae83bc84ef 0x31d4088897d026e 0x35643d787fd1112 0x23f446a88471206) (w 0x178a1dec1eb0362 0x183a268c7f50a96 0x203c1e088f30da6 0x4dc47a895510ce))) (q (q (w 0x4441c483850706 0x562088c1eb081e 0x212c49187ff0a96 0x7ac08888d9122e) (w 0x1f0c58f879e8223 0x1b6c26881110f62 0x21e41de859304ee 0xda088c23703d6)) (q (w 0x2fc36e84b304fa 0x6240a5810f0d96 0x6d40db86f10292 0xad437086d70762) (w 0x237440080379652 0x7ac0938929109e 0x20c17f859306de 0xdc205fc69710f2)))) (q (q (q (w 0x1a2c431880d12a2 0x2fc15a83b110d6 0xbfc2c9836f024e 0x1a5c0f588790106) (w 0xdc43ff40bf94fe 0x2fc48b884b1226 0x164c1b781270d2e 0x7ac43c808305fe)) (q (w 0x1c3c395838e817f 0x155463486f712fa 0x52614884fb0966 0x213c46e8801126a) (w 0x20c17f81eb1252 0x219c594414b90f2 0x168436b84fb12aa 0x52c30d854b19e6))) (q (q (w 0xbfc2c9836f024e 0x21e404184770eca 0xe34545414b83d6 0x140c257872b0e0a) (w 0x33cc2d0897d0a0e 0x244c49187ff0a96 0x52c46c89171096 0x20c23b8765017e)) (q (w 0x164c0f5887905fe 0x289466a8f3a817f 0x2b9c3cf414b8cd2 0x164c05f87b10f66) (w 0x1a5c01b40bf83d6 0x235447e836f024e 0x21e417f8903108e 0x524487403783d6)))))) (q (q (q (q (q (w 0xbfc23b8765006e 0x35643d787fd0a3e 0x23f446a88471206 0x8dc08880bf0b32) (w 0xde0f588790362 0x18347e48321167d 0x1a942428c28817f 0xf3c30e81a9034a)) (q (w 0x1c5434d411181f2 0x28942888a9a8293 0x1ddc5bf8ef482b3 0x62648288d71702) (w 0x3b3411bc2431f15 0x9fc0634277868a 0x3aac037827d807e 0x3e2c13b83cf07a6))) (q (q (w 0x29fc1a28c1d10d6 0x164c040872106e3 0xe2603b80c8870b 0x2321c6c039174e) (w 0x164c0408371070a 0x277404d838c86e3 0x164c0b582770e42 0xd7c046438594fe)) (q (w 0xdc41c285c3068a 0x261a1afc1eb10f2 0x21ac1be83b10202 0x24da1b8c1eb068a) (w 0x7ac0d886cd0dce 0x3321c2c1471b6e 0xe121c6c37105f2 0x2d5c2dc43858b26)))) (q (q (q (w 0xd147c58277071f 0x24cc569880c877b 0xe141de83c18d16 0xd7c6db8a7f03d6) (w 0x164c01080370292 0x40458c837c870b 0x24940a7852d0366 0x36dc1c289130ffe)) (q (w 0x5241af859303d6 0xf021c2c021006e 0x152c40643bd8b26 0x7ac1de868b1266) (w 0xa741d643bd8b26 0x52c1de808c881f 0x8453f835f070a 0x2362c98149006e))) (q (q (w 0x12c20a5cead170d 0x164c13b435f82d6 0x3b3a1c2c16702d6 0x474585809b0712) (w 0xa4c48c835f0072 0xa4c7f14385870a 0x2c2c08b8a3a8713 0xeac1e98eab06fa)) (q (w 0xef661c83450cfe 0x11de03780950191 0xef47f183bd0525 0xa4c4ee43bd870a) (w 0xd141a184770527 0x11ec1d5803f1616 0xe1461c83bd07ae 0x240058180870b))))) (q (q (q (q (w 0x2bfc01f80c6877b 0x21ac1b883d105f2 0xf445174371868a 0x32223dcabf1d5a) (w 0x36dc0354485807e 0x1ac3738fe280d7 0xe32035cdb703d6 0x29fc0c0809500ae)) (q (w 0x1ac0a385930362 0x3b4a035c593028e 0x11ec12a83d51cfe 0x2542c985830362) (w 0x25402b8371090a 0x51c0d88a7f0302 0xe142c9806b0b06 0x8401b8149011a))) (q (q (w 0x4ec27180e280d7 0x4745db83718286 0xe3c7c5438d8072 0x9dc149438f868a) (w 0xa4c1c783888527 0x164c1c28a7f071a 0xe1642287a68527 0x84046806b0525)) (q (w 0x31a035c149006e 0x2367618077058a 0xe45858e5d174e 0x260c02f827c8527) (w 0x30741d583af07a6 0x9f60378c39068a 0x2414761829d1de9 0xa1c068438f9872)))) (q (q (q (w 0x13a40a2447b8d46 0xfc23d8c9f0cfa 0x2124037827d071e 0x5bc61c89050526) (w 0x234006427d94fe 0x30e401c8b0b1cba 0x23f413e855e811b 0xeac1a18b9884fb)) (q (w 0x5bc13e83d70f1a 0x5f40bd884884fb 0x143c1a28b9c8527 0xce45c2438f91fa) (w 0xd140c8885a88f7 0xe3c0c4890b173a 0x9f41c6829308f6 0xdc0a4859911fa))) (q (q (w 0x840d8887903d6 0x1ac47e855f00d6 0x1ae24587be806f 0xf4c1d682c90349) (w 0x64622b8dd48313 0x166213ec3d3081d 0x6c401b848b0322 0xeb416280d08323)) (q (w 0xe400683d300ee 0x20e2164ca7d02de 0x9f407b838f8d26 0x5bc164867b0312) (w 0x641c7440f94fa 0x4441c7c00f002a 0x1b0c2f4445794fa 0xd641e188f888f7))))))))) (q (q (q (q (q (q (q (q (w 0xeb414686f11542 0x154a242c83703d6 0x1cac4be81b500a2 0x1212257c10b00a3) (w 0x121644e869708f6 0x1d641fc810f095d 0xec423d81eb1542 0x1a4c41b8885090a)) (q (w 0x115c207824f04e6 0x147c0478393024e 0x92a207c16f030e 0xb240c4827d01ee) (w 0x5bc46d8111109a 0xdd40db411194fa 0x1bc417087110dae 0x247a164c08f03d6))) (q (q (w 0x1b0c17c83011bf6 0xeb414682c886eb 0x42402842c990f2 0xec4550875907f2) (w 0xe4c0f5801d0592 0x277200ec879011e 0x1b1c09d804901ee 0x1b3c36b81b70202)) (q (w 0x2a8417083c30e22 0xeb4378828d0706 0x212c48b88d903d6 0x42408680508593) (w 0xec4550875907f2 0xfc1ba801d0592 0x222c492811104e6 0x7ac20788d91096)))) (q (q (q (w 0x147c43c808f0726 0x339200ec16f030e 0x742b88b9901ee 0x840c886870916) (w 0x6c401b848b0b32 0x1463a285d0803b 0x37540f5887902de 0x2ec09c80c68213)) (q (w 0x62413e82c51132 0x2347618ead00ee 0x1ce2086c6971a3a 0x57402480530866) (w 0x6d40db86e501ae 0xd641c886d70e36 0xb8437887490e22 0xe4c0f582dd1542))) (q (q (w 0x3282024c36f011e 0x2a343ad88990bb6 0xa3402482f90602 0x29fc34b8127075a) (w 0x9cc0f585d1068a 0x23c12f4049807e 0x1b0c6fd875a80a7 0x35c03780d081af)) (q (w 0xec4253805305f2 0x34740b7808d14fe 0x32206bc03f0d2e 0x1244ee806f00be) (w 0x43401f80d7075a 0x17445cc8109011a 0x6c434b8d1d14fe 0x147c43c848b03d6))))) (q (q (q (q (w 0x1260b78c39030e 0x21e40f583570ba1 0x174206bc16f011b 0x35c49181eb0716) (w 0x840b7801d0092 0xdc245859910f2 0xf5433d401d8362 0xbfc594404987a2)) (q (w 0x1d8c00d82350e32 0xdfc013837081af 0x35a084c11d176e 0x51c0be81b50dae) (w 0x14443c40d783d6 0x23c09380d703d6 0xdc245859910f2 0x29fc34b836f0362))) (q (q (w 0x8400e81490212 0x14d40be876e80a3 0x162c2a040d794fe 0x105420f8413083a) (w 0x4461438ee8821b 0xa74009803f151a 0x1a2c54b413994fa 0xfc425382d5059a)) (q (w 0x4341208139075a 0xce41a28a7f0d86 0x166408480d70ba2 0x4360f581b10916) (w 0x3ab4155801516fd 0x2e8c43d85d30c1a 0x21e42e88a7d075a 0x3a54320413983d6)))) (q (q (q (w 0x57605d875b018e 0x57400a8b7f13b5 0x14c253803f05f2 0x4e41d883d50092) (w 0x42402880d7021a 0x7ac0108a7f14fa 0xdc245859910f2 0x1260a4801d0362)) (q (w 0x234010810901ad 0x166400e81490092 0x1260d880370916 0x27740be8b190ba1) (w 0x1240f58a7f0212 0x122c2cc801d0292 0x21e40d88021006e 0x240058184803b))) (q (q (w 0x10433b86a4806f 0x92a024c9bd1852 0x160420e847d00d2 0xb340d281ab01f6) (w 0x3240668039058a 0x4c441e405180ee 0x26c2a2808d90a2 0x35e79a81ab012a)) (q (w 0x3cc403c841f0091 0x1afa086c0f9034a 0x19d41f180490afe 0x3c00a808c8273) (w 0x151430f86c0811b 0x104c20e808d18be 0x1b0c20b80150032 0x57603c81a6811b)))))) (q (q (q (q (q (w 0x10b20c8c01d0ab1 0x69a11acc291856 0x51212fc1ab0946 0x69c01f80791852) (w 0x3682139c0f7002e 0x51214ec1eb16ce 0x8d421180fb008a 0x3804155ca7d1852)) (q (w 0x26b2164ca7d1852 0x10845aa42dd81da 0xdc78f829d0592 0xb740c2805d1c1e) (w 0x160214ec1b10b26 0x1045aa435989ca 0x15c02e829d0192 0xdc16e81851c1e))) (q (q (w 0x1c0d880211e3e 0xa762c98191003a 0x8d415580fb1ec5 0x22a2155ca7d1852) (w 0x228445d87a9077e 0x7ac43c8b671076 0x152409843718b26 0x27cc428883d06eb)) (q (w 0x7ac00780150032 0xb2458582aa8707 0x190c195863e8557 0x10406842c98d86) (w 0x3ec166842d0657 0xd6403b81a70356 0x164c53e8c290d4a 0x144248848886b3)))) (q (q (q (w 0x69c0d580f705aa 0x92a1c5c0770b26 0x164c02880951cba 0x2544027896e80a3) (w 0x25a445b897711e2 0x44c0f588790d16 0xdf41668a87068e 0x14407b81171e62)) (q (w 0xd64213838b08fa 0x164c1c18a7d0d86 0x177c4228b8680a3 0x13940d4435994fa) (w 0x1a941ac842d01f6 0x12461483e90d4e 0x9341f4404994fa 0x35e79a809501ae))) (q (q (w 0x3cc41be836107d1 0x35a1c5c0f7022e 0xe0c0f58f351cba 0xd8408640d78b26) (w 0x35c3cb8b87108a 0x12421380790716 0xa741c1837100a2 0x1c01086c30b26)) (q (w 0x1460c88a7d003a 0x35e2b580fb034d 0x351207dc0f90275 0x14600e800700a2) (w 0x112c5c383770285 0x1a9c3528673085a 0x34e2086ca7d1852 0x3c6a14ec3e50afe))))) (q (q (q (q (w 0x20f442888eb05fe 0x642098c5f0036 0x1b0c20b800f002a 0x2ea40868e2686e3) (w 0x95412783e5053a 0x1a941ac8c648707 0x29f46148c930d4e 0x28941418e2686b3)) (q (w 0xdc5aa438b8d4e 0xb740c2805d1c1e 0x1f20c2c1b10b26 0x8f203ec0f907c6) (w 0xe2c7138013001a 0x2e9216eca7d144a 0xa0c34643bf908a 0x4bc1be837f069a))) (q (q (w 0x2c2c1248075034e 0x15fc53e82dd077e 0xdfc140813a85bb 0xb7407b8117002e) (w 0x15fc03e81850787 0xdc41c183590842 0xdc62c98a7d03d6 0x164c1f28ba90e41)) (q (w 0x9ce13982dc8707 0xd64210857f030a 0x2a8a0c2ca7d0272 0x1d6c39c83b10602) (w 0x164c0f58797011a 0x105c62f88eb052a 0x5441e86c30826 0x23643c800f0032)))) (q (q (q (w 0x96c07c83e30351 0x21440988545011a 0x5400c8f1f107a 0xdc41c18185001e) (w 0x7ac43c81b10b26 0x4344718e26811b 0x95412783e5053a 0xbfc605410d94fa)) (q (w 0x21220c2c1eb0f5e 0x2c2c139816d02d2 0xd640c281391dea 0x166446b8571021a) (w 0x6c40108051011a 0x29f400e800710f2 0x4742f240518322 0x5b40b481b50496))) (q (q (w 0x1efa046c1eb028e 0x2320c2c48b0556 0x2dd2139c08f1766 0xa7643c83b1056a) (w 0x9cc2b7807b0355 0x1ee14e8879030a 0x20f44f983b90569 0x3c00a80190036)) (q (w 0x31a03dc87900f6 0x92c17c80391cba 0x1dc0b68169011a 0x22d44dd8966811b) (w 0x6dc37b84a70e1e 0x2ec03081010c02 0xbe416882c51cba 0x10406880c90286))))))) (q (q (q (q (q (q (w 0x1b0c6148235085a 0x122c53e81eb0362 0x9ce03b8879011e 0xb3425381131a9d) (w 0x35c139856f0356 0x23c53e86c3011a 0x1ce2046c07710f2 0x5400c80d78d1e)) (q (w 0x23403d4273801e 0x9c07d407b84e6 0x474585837f001a 0x3ee1398184811b) (w 0x5a40c2c241147d 0x9241df416982da 0xec40d480f901ee 0x121c16487a500a6))) (q (q (w 0x3ec2b7825f00ea 0x1ec046816910f2 0x97a029c27314fa 0x14c02480790ade) (w 0x9cc03d808d02d2 0xa041bf404994fa 0x1d653e83c280a7 0x5a403a813900f9)) (q (w 0x29f40868359011a 0xcd452140758ae2 0x1bcc4f6839d0e42 0x150414a8147036a) (w 0x104c62f883d0f0e 0x3c20a80150032 0x1242b88075082e 0x144245808f0b32)))) (q (q (q (w 0x6c401086c30322 0x7400381eb10f2 0x7ac53988a88093 0x1460f58bb91b6e) (w 0x1442c98bf51ac9 0x1fda028c1eb10f2 0x2f840f588a9159a 0xf9a03ac1eb0b26)) (q (w 0x185c36086bb06d2 0x1ee53483590ada 0x22d403d80151d2d 0x2c1459482f90602) (w 0x22943fb808f15e2 0x49c41d88a1115a 0x21e41b7869703d6 0x14403a85990996))) (q (q (w 0x8402481910212 0x1c0f588790362 0xdd44bc401d803a 0x12650e8685126a) (w 0x258a028c33d017d 0xf54622401d803a 0x1ee2528f4e80eb 0x245203ec6c3149d)) (q (w 0x7600e80bf8d3e 0xea45178bb7047d 0x4363618c6681f7 0x4e61be81171f15) (w 0x5a61cb8c9105c9 0x20820c8cedb0d49 0x23fa12fc5930b2e 0xa7612f881d0b2a))))) (q (q (q (q (w 0x1e7a155c6c319c1 0x1cf215ac1f703fe 0x1cd2164c00f0032 0x16e47c542dd822e) (w 0x9c627808c86e3 0xdfc53881091cba 0x2363618e591bf6 0x8d435284e9027d)) (q (w 0x3aac15542359852 0x16542cb89830026 0xf0e3618e128707 0x103e36185db1ded) (w 0x4c00680170ec5 0x33c02a8e9488af 0xdca02ac64301a2 0x12161be847b868a))) (q (q (w 0x52400e8e050236 0x5c3ad447988f2 0x1ff2251c013001a 0x37b45cf44af83ee) (w 0x12ce0208b5a8963 0x3a32265c2811085 0xb1c73944d1859a 0x29c2269c6c30bfe)) (q (w 0xd8442283e50212 0x52408d837f06fa 0x103e361840f1cb2 0x2a6a271cdbf06e5) (w 0x107c00a82c91752 0x138c30c861706b2 0x1a3c4af840f0292 0x1eea164c5950d16)))) (q (q (q (w 0x1b7a046c11b011a 0xd6620b80150826 0x236347808d0291 0xc0417c868f12be) (w 0x11e41c9800705fe 0x20a44b1802110f2 0xe4c003868f003a 0x16e432c440f88f2)) (q (w 0x2f245128cd509cb 0x13a62ca83730cd2 0x9fc1b980510f75 0xdfc319868f0592) (w 0x46c53e84e906fa 0x1f042be822e80a3 0x108402880bd03fe 0xcd42748359046a))) (q (q (w 0x29f41bf837d04ba 0x165c1c981490236 0x1cc06340518b2a 0x32ca039c1351852) (w 0x2432117c5970d26 0x2e7a11ac597094e 0xdfc11a82c98cd2 0x1444af822f0236)) (q (w 0xefa028c68b0d1e 0x1eec190832704b6 0x239c12281ff011a 0x1a3c4b2892d128e) (w 0x29f42ca86850d16 0xdcc19e8bc90c66 0x2f4a046c11b06fa 0xee42a48663097e)))))) (q (q (q (q (q (w 0x16544b28b9f125a 0xdf419a808d04ba 0x1440a4811b06fe 0x8443c89630d1e) (w 0x103c23c8393000e 0x74003868f1052 0x1b0200ec4790726 0x134c05c85fd08fa)) (q (w 0x7600e80be8043 0x82028c0530285 0xc843d540218d86 0x186436184a90c86) (w 0x23633686a280a7 0x8be00e868f1181 0x17f4269852b0d81 0x8bc46442358d86))) (q (q (w 0x18dc468401d803a 0x9160ef87f8845f 0x2912207c2951721 0x14c466447983be) (w 0x8d40104053894e 0x12fe11087be8043 0x6d2274c2c51305 0x140e0ef84fb829a)) (q (w 0x3e2a283cdaf1211 0x1eba296c845002e 0x140a2a9c81d1e86 0x24244158809011e) (w 0x77c78045039166 0x23fc4108801011e 0xf6c75545559152 0x7a43cf455987be)))) (q (q (q (w 0xf6c744457583be 0x211434e457d87be 0x20b22bfc325063e 0x21147c545c39dc2) (w 0x14b62ca852c8ba3 0xd842f1c3690cb5 0x155667985548bcb 0x17a629784a70ef1)) (q (w 0x180645a829512cd 0x171e21485c715ed 0x3bd2296ceab0a59 0x4b448a460f9ade) (w 0x3a243428fb48c37 0xf7c78a85bf064a 0x201230ec4070806 0x45c6c083bf029a))) (q (q (w 0xe5c19a837d0236 0xdfa30fc25b0736 0x23c12e8d810236 0x1c8c38782e105be) (w 0x252c45782950c3e 0xec478a8b691dea 0x101c17c840307be 0x187c5ac87be8c3f)) (q (w 0x5c1df461d8c3a 0x16fc4b143bf84b6 0x1afa320c01d0c6f 0xe2426dc67109b6) (w 0x19dc52e83be8cef 0x88432087be8cef 0x7443c81490c3a 0x94412a832e8c3b))))) (q (q (q (q (w 0x1b1e1108bfc8cf7 0x37ec1b08e13077d 0x10043618e590766 0x258c00e8149080e) (w 0x171e36185c68d97 0x15d62ba8cf50f41 0x35642ba8a6f1bf1 0x83412e81010236)) (q (w 0xbe443c83fd012e 0x1b1c2e383bf1952 0x1b2c192831f0c3a 0xdca366c01d0292) (w 0xece1d986cf867a 0x1c441be86d718dd 0xe2450f89bb067a 0x75c28383b3143a))) (q (q (w 0x100c10588791ab2 0xc942e383bf0d9a 0x1b1c36582f9063e 0xece30e801d0292) (w 0x32a4283c60f077d 0x101c20182cd16b2 0x77c797460f8442 0x1b2e484882b1012)) (q (w 0x1b36452808f102d 0x1c344f685e90735 0x1b6e366829505be 0x17a419981b9102d) (w 0x1b6c17187110dae 0x394c080811b0d96 0x183c1f7809704ba 0x101c1d882cd05f2)))) (q (q (q (w 0x52443c82210806 0x17a61d9861d003a 0x2f94307c27f06fd 0x1876105811b080e) (w 0x1bcc4f6829502d1 0x34420b4c6f70e1e 0x346445a46cb852a 0xecc2f487be8db7)) (q (w 0x15fc19c869c8767 0xf346f88a1b063e 0x101c0968dd68aff 0xefa2f4c6c70d86) (w 0xc7c1928ead1d36 0x5242bf85c70bd2 0x141a2f4c3b3003a 0x2d646de84030792))) (q (q (w 0xc0c3d745078442 0x141c3df46dd9216 0x740a483b30bd2 0xec464e89ba8767) (w 0x141e37b81690e1e 0x200c411814d1769 0x17a60eb82170416 0x200c08d814d1045)) (q (w 0xccc7838ca9041a 0xec416682f9064a 0x141c2f48403080e 0xcce36387b5010e) (w 0x186e361861b080d 0xc7c1928ebd1e0d 0xccc455857f0c36 0x24f449c801d10f2)))))))) (q (q (q (q (q (q (w 0x35640b485e88667 0x88410583b10f6a 0x5a648084070802 0x16cc357864b1281) (w 0x18243b987990bd6 0xec41b089451a66 0xc742018f070c3e 0xbe414a822116b2)) (q (w 0x356c49e88ab02d2 0x2404199893f003a 0x5a61d988790292 0x7420382211ab5) (w 0xc746de8f068aff 0x15fc684822116b2 0x2404199893f02d2 0x5a600e81490766))) (q (q (w 0x3aac199c5c909a5 0x17244c143b38706 0x1b0c75584d31a8e 0x16ce0ef8b428aff) (w 0x1af475586710b75 0x187e3618bdc8c37 0x220a2aac5550fed 0x3aac72a464b8d86)) (q (w 0x82c2ca8dbd0706 0xf2420143838d86 0xe0e10583830dc3 0xdf416683610765) (w 0x82c08d84070806 0x396430f83be8dcb 0xccc422461f8d86 0xd8430f82cd1d56)))) (q (q (q (w 0x187e0ed88028667 0x5a40a48333170d 0x8d42e483be8667 0x2e1a11ac3db0ab2) (w 0x8d42bf86e786c2 0x5a40a486e50b32 0x15fe1668333003a 0x8f211ac3df0469)) (q (w 0xdf41bd8bb7022e 0xdfc77f8d048de3 0x1ea40a6879e8e37 0x1efa3a2c7790606) (w 0x15fc20382210666 0x8841998dd3003a 0xcce00e857f080e 0x5240b486e50b31))) (q (q (w 0x186c010457f803a 0x86200831f0c1a 0xe2230dcb870291 0x3aac31e833d0d4e) (w 0xb8414686051642 0x11a418f82f90d86 0x37e40db86f70e1e 0x18f61108d5903ae)) (q (w 0xeec0db814d0fe5 0x22ac41189451006 0x1c6c08081330c7a 0x8846ac81d706fe) (w 0x16ec5fd463d866a 0x229a2ddc6a51852 0xcf42dd47499c86 0x16ee53e884506ca))))) (q (q (q (q (w 0x1d840da887d0e91 0x1c4417147618dae 0x285c6ac8df90ec2 0x186c31e825d0b76) (w 0x2ce41ac831f0042 0x88420082f903ae 0x52437283330806 0x15fc43c801d02d2)) (q (w 0x22ac2f487b48043 0x1c4436b84bf1202 0x1bc438d825d05c6 0xb442318b210826) (w 0x15fc010832f058a 0x100411082f91ab2 0x1b9419984031672 0x5240b486c310f2))) (q (q (w 0xe7c5c34021803a 0xefc75585c90bfe 0xcce36183c70792 0xa4c41a8f2f0e69) (w 0xeac517810104ba 0xd661be837b176e 0x3ab44268a1b0259 0x118a1cfc3390d86)) (q (w 0xd641cf8c1b0a6e 0x10040eb82f90b32 0x29fc1c183330806 0x5240b486c30042) (w 0xc9430e4021803a 0x2aa2199ce3d1ad2 0x85c2038383864a 0x11a4124439f9c7a)))) (q (q (q (w 0x3f2455444698826 0x5a41cf83ef1c7a 0x84128824f003a 0x740108e3d0706) (w 0xe7c1c18400873f 0xe0e00e80211c7a 0x1a21cfc64b12c5 0x5f41538b211e52)) (q (w 0xf341cf8c190492 0x1664234824f0d86 0xb5a1cfcb0b14fe 0x16643df885302fa) (w 0x4b46a9891485af 0xdfc09986a705ae 0xc94143827f183a 0x29fc1cf84030802))) (q (q (w 0x38f419980b70706 0x84128824f1616 0x7436181690292 0x1af422d8ac08043) (w 0xcbc16884630d82 0x1b0c20184010442 0x4b454a40b78b26 0x2f9c1c241698442)) (q (w 0xb341c242d79b7a 0x29f46de84070806 0x5a636181688667 0x265a1c1c3c91e7d) (w 0x4b41f743858b2e 0x1b0c2038401042e 0xf7c1ed83be873f 0x100418f867688c7)))))) (q (q (q (w 0x164c5b4858308c6 0x7401081490b7e 0x5641e089968a6f 0xf060988a7282b3) (w 0x182c49785071e01 0x3b2450f83c11152 0x8840eb81590cf2 0x1b0435e85450806)) (q (w 0x21e45b4858308c6 0x2dc162867b0b2e 0x14dc200832f05a2 0x160c23184030442) (w 0x524010859316d2 0x14dc1108a95003a 0x2da42c184630806 0x842c9801d0292))) (q (w 0x5665f783c0816f 0x2a3a29bc9911e01 0xdfa0acc57502b2 0x9fc353857f8266) (w 0xf346f88403050e 0x56671e8b6902b2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,297137347494770285183347638311),(3,12886425686),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,1008928924963815577),(15,20771215915279992755492794126762762269),(16,1008928925903339673),(27,981886983952621703),(33,7822338328240803946633),(36,623996741244265904558198489119),(37,869298093920854161),(38,480499473145944359174848778923432426545168),(39,20771479611373918284407259527203119136),(40,7969817691493806317718),(41,76472786203268412481331264),(42,596759036515848983990343180424),(45,111611974123661),(53,131951059804239),(54,837757502158413910),(57,338959124852897837638193787327510108815499),(58,9335147005211651268781),(61,123315045737123898500702274),(62,1139543211842838704),(70,136905507012789),(75,103916131229862),(88,589326561720673477681873141904),(91,76472823236368702870069345),(92,71939794188743398680805580),(95,1835104),(105,8892402600856444543126),(107,80273610948695),(109,52174511276858908223245567086349860904),(112,544757697290793403921059741836),(113,116560246309013),(120,134704335896755),(121,8458230324886023307713366859161626),(122,703177750965524787600633831443),(125,7158183480145871257746),(129,8892199938873347154088),(130,1139512971044724822),(132,824246703209259143),(134,1085496717779247249),(136,9298280542509817274537),(137,616566986126428274669580058797),(138,8191142586083542507606),(146,9187577560622870315190),(150,623993719151244479538979348567),(152,29319845736439718850330655),(155,19647258389713345988182033),(156,8966135553197677625497),(164,182),(165,8412557571358866112680),(168,9335174031210079281335),(170,11585037196439035723823),(171,11142657661718971670542),(172,2821383228732838998855119889980957250743361567),(174,66498483964537087903039633),(180,5111761499047151944940310372753505),(191,837756402579759239),(194,873798942822842502),(196,6899861494274374975636),(200,76171514087164425658622131),(262,57128497300361709953925264),(279,16644571200),(282,42041602285142275954330524486066356392),(283,8966099502407942750342),(285,194621209362531),(286,873790146729820294),(287,873792345753075846),(288,873796743799586950),(289,124804368777350),(290,7084252339176946802719),(291,14905419600110310195234),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(301,107214464712872),(303,122609438769182),(304,131948241231951),(305,2535541388330389455694742132350993),(306,10847144912192706764806),(311,824258249557917830),(312,100066833784966),(313,1597527),(315,8966099507358228168842),(316,106115422748829),(318,842268248611438731),(328,7140022266146067064092308141244433),(329,8080601748622762098766),(334,122601586933790),(340,837765199746654346),(341,71032730835103358228185226),(342,1053944578930204810),(343,1053944579064422538),(344,123157516910679),(346,702640713217089569),(350,25942769225122153478127861994331950864809295323162),(356,1139547611231813799),(363,4888625281031545160051883502715036),(366,55314186107630342338822174),(386,1013431976714248337),(387,68917073752772812898746396),(405,7416383839136856023180),(408,1080969475564880016),(409,616560033142573852141706002588),(411,11289920813158069854226),(413,100617461874835),(415,846779546430816403),(421,1914091971288039472),(422,1089973376486105234),(423,1094475326913101992),(427,1116995524207468631),(428,298121584857189605953774273039658408869920),(429,849340353250737253031328948395568789125008712707043493471109863702559),(430,114859759342597481028821024),(431,842259452384034902),(438,9002857884217955819673),(440,1094503366942670994),(441,242),(442,37782510941182860168790047),(444,67708074074120446423572635),(449,869297544030847121),(450,8855441571906606342174),(451,1080987069697228864),(452,2031858),(453,76473745542053789032677545),(454,6752228992690250981511),(455,13087719511),(463,5111721884662556494670592002433111),(464,9298239996914467348573),(467,16644177936),(473,4766918435244271805560459502092447),(474,12885614656),(478,981871590655615111),(479,1026921332435419304),(480,460560846300209164299276648479),(481,1085490118427803821),(501,1135012671898730652),(502,132507124605101),(506,15973605535),(509,136354408816670),(516,80273610948675),(517,12175328513094859710474),(518,282280555275775397087943393298),(519,94904624852840169098043423),(520,1085466478122246230),(524,136349106233360),(530,136904567423128),(537,100949106358957323512569887),(539,932356187030143111),(540,13826064583),(541,8781650092016033923266),(545,15637995654),(553,6494033124652764766350),(554,1008893187613794337),(555,8412526040113757782044),(560,9298140877039728304144),(561,9335079428127630745768),(563,8781708647057862017163),(564,8670956114573656211590),(565,981897982156300426),(566,70730351788228314701971594),(567,1053962173263995018),(569,480376050056056005106037104785),(571,7637672708777528352904),(572,3579078226246335963158),(573,12550856883),(578,12550856854),(582,76171514204273411884474535),(586,1071978771669180618),(587,113813011087502),(588,1076488417939357864),(589,1071977121730609294),(590,76171219020329538498928782),(591,71939277553795349765021835),(593,8855464075063215849584),(599,7600761173241754034209),(600,1121528263845765287),(601,60754426100887966954143883),(607,8855365003017500958817),(610,119860996235410),(611,8781654582419776725127),(612,3914968098394426103016306505924625),(613,11678310537),(616,1139543212849340589),(617,71335294344913888814252206),(618,846779546028187787),(621,9335146998614648610997),(625,139104932954300),(626,134156727959762),(628,1026919682966642856),(629,9150674997646566547539),(637,10551803340134145040398),(640,136354475475033),(641,5801348564849305909820899254345775),(643,86747548824779654812786702),(647,76169411027718040785748122),(662,73450656261288018413158559),(663,7600896314770914394139),(667,106695747064001141642878990),(675,12886425664),(681,5801279225698446264863704062746656),(682,3189303323845227978463814813693004512841949198),(683,6752197464743073595478),(684,1139535513248047272),(687,136353266982990),(698,711654512695975969),(702,9335169500120178032760),(703,977381735594729625),(705,1139536614840287388),(706,9187528000681574269025),(707,1094477526070509718),(729,10551974491763392094230),(730,12214992912),(731,14206428078128464511811598),(732,1917155),(735,139104932995265),(737,8855148803289835233310),(739,1135039612953862367),(742,10552361790336296804366),(744,601707776203323052467007324306),(745,130304678666394),(747,13724918087124272185396),(750,4949509654996515035728706335768745),(752,131957033337000),(753,1094498966950027442),(754,133605830926517),(757,13355929156955920621615),(758,71939314388726255191449766),(761,86749614598901636551639072),(768,8855491099955487432747),(773,67403444263210696227151887),(775,100617193595030),(783,8264843959342521901073),(784,1135037413930401964),(785,1135039063399170220),(794,1032515441575152628214060523546),(795,16980517057),(796,86441553765684210439553055),(800,9335137991967498420377),(805,1121528813333258409),(808,75264192123264151119437841),(818,871584749912597875665628561425),(819,1013397337668722827),(827,76473708680091938516730024),(829,1080963428250927248),(830,1135041812513849524),(831,9298276039463032750258),(835,2031798),(838,139104933011688),(842,1139544311555612853),(844,100066027823132),(845,1491030),(846,8633923006042299809964),(847,15033172055),(848,16711983320),(852,1121520015226888345),(854,76170554586208780323364894),(867,132504104411281),(868,8781650098613438759051),(869,32340979549720044529565710),(870,7600896314764337471503),(871,12282405043),(872,15089733908562725388294),(873,15089887040847405711394),(874,1445717610041507888),(875,3514655),(876,3547451),(877,8855274904080005603375),(878,8855364976073895190575),(879,72846451619420630209118346),(880,106115422855328),(881,1139547611231813809),(883,851280947035095208),(885,3416349),(886,1085473625216540847),(887,3547421),(888,873798944970449034),(892,1121529912374952103),(893,3547423),(894,14499591230488700059682),(895,123709756276893),(896,3219763),(897,4612122915974116933661),(898,14942313105852063088706),(900,3350823),(901,139104596893867),(903,3481903),(905,3547439),(906,1491031),(907,36272091640008663909163026),(908,80273610948709),(911,3383611),(912,1982551),(915,309519165923766777377276010522),(916,8892389113150192607367),(919,29319808824921777947009053),(920,9150287675434363215959),(921,3547457),(922,711649014735487006),(923,1049461873043996824),(924,80273610948710),(925,1139547611231568050),(926,1089951383434608754),(927,15052993570294320398402),(928,8781695119764224868416),(930,4868238866329340970683740094455835),(931,3481935),(932,837755298369495067),(933,139104060383445),(934,3449175),(936,3383643),(937,2842911),(938,3514715),(940,19647258394216945615552526),(941,1080944184179867760),(945,702641815480746012),(948,564568668182836499153134264473),(949,7969808679346547925128),(950,3383659),(952,3481963),(954,8191075032088662122631),(956,8855274911783164182555),(957,75263601827462591728287792),(958,1139544862318485724),(959,1080992567254663265),(961,616566986015765833424005963970),(963,1053922586415644778),(964,16040878255),(965,16913465468),(967,136355885326525),(969,3416445),(970,999912930152931467),(971,1121528814339694737),(973,11585037196439035699226),(977,26296350451642499535708185),(978,8855301942176215605295),(991,131955220938849),(998,684627416971264024),(1017,1292566082363998234),(1033,11585118278274758623261),(1034,12215107614),(1050,783706608773414958),(1055,864771402066083904),(1056,1418702609883955260),(1058,1026919683100868776),(1062,98967590600790),(1064,981864992377716826),(1065,1008886590141939808),(1066,86441553801713006451875865),(1067,1085489569880162446),(1070,73450877460088965743984778),(1072,8633918497494601515146),(1074,1053958323832209555),(1076,76169447916702588174860444),(1077,8966099507908252721298),(1078,1135006073687965820),(1079,1121530462668038296),(1080,1117005965339533409),(1081,1080959577744744497),(1082,119861331779739),(1083,8781492448434943303822),(1084,1425454),(1087,9298028305192797995054),(1089,1121528814339891369),(1091,601707171482019217629267410998),(1097,2434136757675242934504849286643736),(1101,1049431081818857606),(1111,837768498281513018),(1127,16241918016),(1138,626471110534659224960098320523),(1143,1071977121730633922),(1147,113259362173025),(1189,1053941280395296874),(1200,1089970077414260850),(1201,248),(1205,1179664),(1213,8264925050529462878257),(1214,3383583),(1215,2629919),(1216,8781713157805322133643),(1217,1026919682631098536),(1218,1292568831210160160),(1220,10551947470165694996502),(1222,1094478076094898203),(1224,2892063),(1225,1589788262728384526),(1226,131951059845217),(1227,1080950781651984414),(1228,8191075032089131950227),(1230,1058466323519676623),(1231,130857723322563),(1232,999912928475046027),(1233,1058448728514674830),(1235,100617059246215),(1236,8781650092015765217415),(1237,1089984369185931361),(1239,12282380311),(1240,8929061901823508865193),(1241,121),(1242,10551947470165694996494),(1244,16644489303),(1245,11142315338119512449038),(1247,8965991420966902775942),(1248,8302034728504513446033),(1249,282280554095039643588122443794),(1250,1139547611030003880),(1251,109962371203209),(1252,109413085282471),(1253,1062978716488294539),(1254,1364608281359892494),(1255,1445688469694529562),(1256,100065759387672),(1257,1139547611097555145),(1258,1135039061318140001),(1259,27808651491857247890653210),(1260,309521584070576447957808676896),(1262,80273610948694),(1263,1080977170467921944),(1264,136905574064281),(1265,132504104542368),(1266,3121473),(1267,8892357563211104788625),(1268,29319845736440270149648410),(1269,129207314800782),(1270,3416379),(1271,2580767),(1272,616560033142573860389251195033),(1273,1134987379708313724),(1274,9298010295745849467036),(1275,9298028310144358809756),(1276,9335079445721964413122),(1277,8191345281055478882458),(1278,139103322202272),(1279,878304192523108507),(1280,64080595611984007657504902),(1281,122060556427459),(1282,1414228693312036890),(1283,16980418780),(1284,106115422855322),(1285,8301904128513366237320),(1286,8781442908839042203787),(1287,869298093920985248),(1288,16912924796),(1289,9335079443522806939842),(1291,16644833376),(1292,8191286701821508403339),(1293,16980418748),(1295,16644292638),(1296,123709622239385),(1297,8191196629828960985235),(1298,139104933011672),(1299,106115422896301),(1300,133606032556210),(1301,16309330098),(1302,7121267458605139001480),(1303,103366643826827),(1304,29319845722916825407553568),(1305,7084265876919165763648),(1306,8781708627814328426662),(1307,1062978718233223343),(1308,136355683762240),(1309,41875712506501938737815935609535086726),(1310,16242180192),(1311,7158160957197448724614),(1312,132504104698031),(1313,1139547611231699122),(1315,3416411),(1316,76473745654665222811222210),(1317,1139547611231748312),(1318,2744607),(1320,121508719665298),(1321,1085473625686253728),(1322,13423403142),(1323,8302034751046783672473),(1324,133605831188693),(1325,1876089),(1326,2031845),(1327,1134992872366907451),(1328,837755299443515453),(1331,8265123215508995563547),(1332,1139543211842601133),(1333,8781492448984833335435),(1334,133605831123122),(1335,14508844000472858901004302),(1336,95668787273862),(1338,8781519474430888452238),(1340,837756402579324955),(1341,10551893420373096783894),(1342,2040037),(1343,102816619372691),(1344,1085498366644265136),(1345,3481969),(1346,1135030266030686301),(1347,1071985917487980717),(1348,94905289007684416478355482),(1351,1080983767000817754),(1352,130856783569091),(1353,86441406191725022686732313),(1354,131951059804246),(1356,106115020251296),(1358,132507124990001),(1359,8781474434036165386382),(1360,19647258394225192691040270),(1362,1711502556964683836),(1363,71939720181062681064751242),(1364,131956429406352),(1365,9298167940976341516444),(1366,76169447916702588443394204),(1367,623994624701744420907103101084),(1368,9298244486775166017692),(1369,8929034874177625145431),(1370,932333094467453063),(1371,71939757236704607076925582),(1372,1071985919098216587),(1373,9335174031210079535316),(1374,1134992874514653275),(1377,1080947483117101080),(1378,1080950778497318929),(1379,79172421296214),(1380,1071960626908471438),(1381,1071952929991499918),(1383,3416427),(1384,23879015370781403396653070),(1386,122060489121946),(1387,109412398870107956040917039),(1388,14020088508102268911676),(1389,999912930287149198),(1390,8412728729038447247554),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,999912930287083655),(1394,1080969473349509184),(1396,16175055055),(1397,9187505493132019597506),(1398,1139547611231649980),(1399,136903694622889),(1401,999899733328912531),(1402,60453412140099823989784715),(1404,5132066196407620016681475903127746),(1405,8191075032088930558091),(1406,1094477526070542490),(1408,12953428128),(1409,131947167342609),(1411,1589803657770450970),(1412,981870486445580315),(1414,9039899997201130422428),(1415,626471413208890032881827225804),(1416,8966135555399117086874),(1417,1013412731167121555),(1418,123708011577497),(1419,12986944727638752886809),(1421,1008911880251637793),(1422,1292586425544015904),(1425,10551929440923711389721),(1426,1094498968359362743),(1427,27808651491856696322809878),(1429,5111707005502257938957118606663696),(1430,139104597278893),(1431,70730351792736862400528588),(1432,11806479192865420607517),(1433,123709555335328),(1434,986391685037965471),(1436,106115489833113),(1437,8855446014478036377647),(1438,8412728726838417309849),(1440,134702725243050),(1441,10551803340134145040406),(1442,5756068777307792465944),(1443,16912449623),(1444,1085498367852011693),(1445,7637771797866612899974),(1446,8191070525190499868814),(1447,1099011914909311159),(1448,986376289995956366),(1449,23878683284360327426474001),(1450,67405252305399181156139142),(1451,8966176068551893532811),(1452,106114214789265),(1454,97318457368710),(1455,139101174235293),(1456,123617277192009961460531234),(1457,100617260589203),(1458,106115422724249),(1460,139101174210713),(1461,15772401871),(1462,8191286701271417012363),(1463,8302030247994227081244),(1464,8781650098613438783627),(1466,9664389136),(1467,1013431976445812881),(1468,338951646079199678191701676521015765884957),(1469,106114684493969),(1470,1022417731398590602),(1473,132504104698025),(1475,100617260744872),(1476,1099011914909565140),(1477,133605830877331),(1478,1121529913046130869),(1479,1139547611231781084),(1481,71032804631083553853604034),(1482,131957033336999),(1483,100617260572807),(1485,1121529911972389045),(1487,136905574187175),(1488,16175161566),(1493,869297544366383261),(1494,76473561164708137047490754),(1495,123709823844559),(1496,1418702609883824188),(1499,12282380423),(1501,1013431975707648145),(1502,1053937981860438159),(1503,2312442300053332916468614301057042),(1504,134156727500883),(1505,134156726722611),(1506,981886983818403975),(1507,10551947485558790660121),(1508,133602944999571),(1509,12282150963),(1510,1139540462862344379),(1511,100617260769449),(1512,1292601820317450300),(1514,14630469719),(1515,8781650092016101032075),(1516,940939013525403965817992208413),(1517,19647258430245742634549270),(1519,76171182144862937690120394),(1521,12281339927),(1522,8855306445777454497936),(1524,12765709898993713274909),(1525,14161469587),(1526,1139543212648267957),(1528,29319845722916825407553565),(1531,1134992874850230365),(1534,132504104468625),(1535,132504104444049),(1536,5903656241253288337544),(1537,1715924790516842528),(1538,37783211944482009621430304),(1539,1080987069696950302),(1540,65289816489413132611166344),(1542,1139516821147566234),(1544,76473450479740094625972418),(1546,1058449279075721355),(1548,9298240007917838819515),(1550,133603213631654),(1551,2434178864865468816020628893401122),(1552,8412710713539151020189),(1553,16712106073),(1556,9187505488733100589209),(1557,136905372664009),(1558,9298280542512233480372),(1559,11806479192865622130720),(1560,11806479192865622065184),(1561,139104932921525),(1563,505132735110880798464608911496),(1564,842273747780214938),(1567,309514329630174497402702397472),(1569,136905506881717),(1570,8966176069101918019757),(1571,1094498968963268755),(1572,626472924476854024459007885506),(1573,1094478076094898330),(1574,1121529911972421813),(1575,53199119357155448965939336),(1577,16175055023),(1578,106115422879917),(1579,1094477526070575272),(1580,932332544577454225),(1582,15101190319),(1583,71939757254709658328088714),(1584,9039931532844889342146),(1585,9187564044322335940742),(1589,564567761377705758646892470426),(1590,10551947470165627813902),(1594,10551929453568162258958),(1596,111230362982079015997546604),(1597,106115489833105),(1598,8966176086144348250251),(1599,1121529913046376658),(1600,133603213631638),(1601,5111783787106199801156788100366530),(1603,1094477525197996179),(1605,8781650092015966339207),(1606,73449401725068866288173190),(1607,8191178615430451511443),(1609,139104932790453),(1611,1139544861915709645),(1613,1139544858761240749),(1615,1135041812513890484),(1617,37783211944479808718872593),(1618,8191178615430451503246),(1619,8191286701821508370577),(1620,106115020071065),(1621,12765561280206010277917),(1622,116009685147786),(1624,1080963975791517750),(1626,1058448728716075162),(1628,309517654212968340240143351840),(1629,1058448728715903115),(1630,123615100291544634567647238),(1632,8412728729037172129949),(1634,11806208973589042167833),(1635,106115020095645),(1637,842272647530389658),(1638,29319808829438021958082586),(1639,133605831155925),(1640,8781442908838773792903),(1641,8892402596458196713614),(1642,119861331779730),(1643,1139544860908757171),(1646,8301877102517555536017),(1647,119861331779735),(1649,1099011912359174291),(1651,128105319817359),(1652,12987070831177165439005),(1653,1121529913046163637),(1654,106114684543121),(1655,846779546028318867),(1656,1085498367919235245),(1657,10551947455322220896270),(1660,8191178615430451511449),(1662,990904631520239629),(1663,1080987066475610142),(1664,549704017281778184386761113630),(1665,1121520013012050013),(1666,873796744135131270),(1667,8966135548799832473746),(1669,71938244391981243870298246),(1670,1008928376214077536),(1671,11806208973588706598929),(1673,8191340745017036750987),(1674,309519165923789295375412863002),(1675,136904768397491),(1677,1058467972115447947),(1678,1876088),(1679,1445681871819456550),(1680,132504104689837),(1682,16175194339),(1683,8744666513181148037259),(1684,14631223386),(1685,1053944579064422543),(1686,1080977170870575134),(1687,96718677547955175890878481),(1688,824246153117778006),(1689,130872971751863002314694698),(1691,623980117333641116426813300892),(1693,14020088509751939129404),(1694,14564253830),(1695,8191075032089131860107),(1696,1121528814340243657),(1697,1121528814205788361),(1698,13825138766),(1699,76171182144862937689718954),(1700,837748703112060986),(1701,1687630),(1704,1966192),(1705,131955220553814),(1706,16106922063),(1707,711647911263723535),(1708,927828394320977935),(1711,8412584591307564245127),(1712,564559297937638673671957897362),(1713,579413066993516285054074077322),(1714,12482961466),(1715,986391134678106271),(1717,986376289995923603),(1718,71939498793112749145948328),(1719,131956764057679),(1720,131956764950625),(1722,837748702038319162),(1723,927843787484176442),(1725,846779545692659851),(1726,71938244450550581296488618),(1727,71938244450550581296488621),(1728,810742502202261534),(1729,711647913545687070),(1730,864790096045736000),(1731,824256600088977543),(1732,132506990272685),(1733,7084337941660231131200),(1734,1085464278964977830),(1736,7084391984856363483200),(1737,102816283992218),(1738,999886538719502471),(1739,121510666330258),(1740,71937949244090909535092874),(1742,1139539913509036205),(1743,8781492448434943377550),(1744,1080966174814773306),(1745,9003105614084372316335),(1749,788217355763310608),(1750,4503205015900996322278172613755014),(1752,16040878251),(1753,1116971880478941263),(1754,1117005966950203489),(1756,1090003060883603553),(1757,1117024658647875681),(1758,106115422920864),(1759,1139547611231781052),(1760,9335151511563211866284),(1761,927825092631789585),(1762,1139513522210095274),(1763,62568405207193859814269073),(1764,7195099482442733838508),(1765,6899802946929194852494),(1766,8781708649256550097071),(1767,1032515441575152628765896966170),(1768,1080987065535692879),(1769,1080987069696835680),(1771,113259362132054),(1772,71937580309207235918176398),(1773,76170628670473784838586524),(1774,8633787863964255625246),(1775,1004399485672153223),(1777,1523770),(1778,76171514204273411884482727),(1781,589330187723269991831885406374),(1782,16443531443),(1783,1013431976446140561),(1784,139101174456496),(1785,7490215850328657715346),(1787,711647912471945246),(1788,927828394321387550),(1789,1121528814339752105),(1790,136905574195369),(1791,1085498367650685097),(1792,136905372663977),(1793,10604044318),(1794,1294366),(1796,12765628834750780792858),(1797,10603913246),(1800,1121520013012099225),(1801,1085498364765012141),(1802,125909114495063),(1803,927825092632322126),(1804,106114617516192),(1805,134702456807590),(1807,1080947479962837016),(1808,139101174358189),(1809,1071953480082833547),(1810,1080950778497720350),(1811,1089973376687440038),(1812,15772401839),(1813,7121294485151041167390),(1814,564568668182714883271296229521),(1815,8892199937224012447774),(1816,1071984816164249742),(1817,8781492448984833450123),(1818,127558382452825),(1819,58639839069350577686372486),(1820,1013431976714297489),(1821,123159866613912),(1822,106114214731921),(1823,15772377295),(1826,139101174407344),(1827,1134986279256858703),(1828,1135020365459718241),(1829,927827294809759772),(1831,9187577552375861838018),(1832,79171683098703),(1833,103916131229846),(1835,73146875086226835918618791),(1836,132507124932784),(1837,132506990280879),(1838,12282093703),(1839,8191178615430451536019),(1841,58336611359628462129799198),(1842,1121530463741468822),(1843,7084252339176946802713),(1844,113259362263142),(1846,7121168378859754864656),(1847,68917073752785460169080992),(1848,15973703839),(1850,139101174227101),(1851,8929061901823508881577),(1852,106115020087453),(1853,7158160955549053763722),(1854,136904768463029),(1855,1067448230181216398),(1856,133602945179814),(1857,39549157744366023161490262293113553030),(1858,71939498851661743459262606),(1859,8412584591307564245094),(1860,1116991675178483832),(1861,1071977121730117771),(1863,8043492070650799120522),(1864,1049431082355728518),(1865,1013430877135913114),(1868,846779546229465235),(1869,70729281732942006387622062),(1870,132506990764208),(1872,9298276039463569621170),(1875,123709823770784),(1876,1094477526070599854),(1877,124806650757288),(1878,8412557571359201657000),(1879,564559297457987292910505246854),(1880,8412526040113757872262),(1881,106115422871725),(1882,106115489980585),(1883,547230857286301562250231775387),(1884,8670843516337842946223),(1888,1085463728873414798),(1890,1090000867967975594),(1891,68915893003520062491336849),(1892,1094478076094898346),(1893,109413689245831),(1894,133603213631623),(1895,8412557571358731862166),(1896,8412557571358731853959),(1900,75263934283211826116313222),(1902,1657454962584387632),(1903,76171182144862937689759914),(1907,711652314142826630),(1908,1135044011537268916),(1909,9298280542513910939817),(1910,1013431976445862045),(1911,6752224486891466080280),(1912,810742502202212376),(1914,927840490828922958),(1917,16175186149),(1918,133050705985670),(1920,86446239585456102966550542),(1921,8633778846316015902747),(1922,8633913996085943459883),(1923,1008905284121591904),(1924,684626314707345437),(1925,711654509138894875),(1926,837756402310529047),(1927,1008885483583037465),(1928,225322920576877649162462814222),(1929,98967590600806),(1930,139101174407328),(1932,70727990267133884027461647),(1933,264946673646399610962649014289),(1936,869298093987979409),(1937,8191075032088930541703),(1938,11806425149670160719904),(1941,166038135464103),(1946,594269253716565678909459382412),(1947,711652310853885985),(1948,869298093920878737),(1950,1076485117055426698),(1951,869298093786661009),(1952,10551749296938616569873),(1953,86441553675605619815735313),(1954,5903674260600472584327),(1955,6457081089160232771719),(1956,711616023278788623),(1957,549693740342265188077213368406),(1958,810745251450986582),(1963,100616455266439),(1970,8191142586633432547473),(1971,8781708621766947094667),(1972,702630267856855126),(1976,10551893420373096783898),(1978,8781474434586323828871),(1979,8191075032089131884683),(1982,8892402629446632841386),(1983,131947905597519),(1984,999846400638591007),(1986,1121520016166224025),(1988,5903674262249740066958),(1989,1094498968896159890),(1991,131951059714127),(1992,869298643206905942),(1993,869290945887281238),(1995,18136064199188363872485390),(1996,788217355561517072),(1997,68917073743771113484451993),(1999,131957033476264),(2002,71937801674643019266326671),(2008,11584825526706189361181),(2010,1139516821281767510),(2011,7121168378311140450390),(2015,11584965138844997795871),(2016,14020088509750865256508),(2017,616563056637872164558351892637),(2018,75264044999740254328471712),(2019,75264044999740252650471581),(2020,139104396075184),(2024,72846562308902719162171568),(2027,1292559484488859662),(2028,8458366497383650357368226083987487),(2030,264946977058585754074440089626),(2032,8458542304514273450104985848602655),(2033,16644980822)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576238 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x164c54787310781 0xe222ddc5970aea 0x16ec53f83cd10d6 0x38f42c9838502b2) (w 0x52405b859716d2 0x2a540108641003a 0x7405b8e3d0c82 0x38ac20140b7817e)) (q (w 0x1b0c09682d682b3 0x16ee2cb8e04870b 0x29c404b45e98042 0x187609683328c37) (w 0x10ac53e8b890711 0xf741df8eab0b96 0x17ca215cca91672 0x1ec44538f430776))) (q (q (w 0x15d41e087ff124a 0x3c0231ec5970d8e 0x24dc30583bb0be6 0x164c31e88a91002) (w 0x18f62cb86c70aea 0xb5c6908ead13e1 0x165c2158a7d0c7a 0x3f6437942d78b26)) (q (w 0x7c1dd8f43066a 0x245c3d888a71fc6 0x1ffc492884b11b2 0x14dc148463d8782) (w 0x22a448987b30c16 0xd6a148c5750c7a 0x4b41ab895b0212 0x15d454286c3070a)))) (q (q (q (w 0x373a096ca7f0d8e 0x3f8c1a2886b0762 0x1ffc0a781b50de6 0xd6e4898083124a) (w 0xa4453f812d0f62 0x17a4363857505ae 0x5242cb842b150a 0x842c980b7003a)) (q (w 0xc7430d83be825b 0x15d420384030212 0x29f42cb842b03ae 0x842c9801d0292) (w 0x7c1dd8b788213 0x23b440588b505af 0xe164b9885f129a 0x24a442788dd05ad))) (q (q (w 0x14de4548801126e 0x236448b82d7114d 0xf043ff89251096 0x2a142f481090a6e) (w 0x2dc00e81490856 0xcca084c0210b26 0x165c215810902d2 0x842c98149016e)) (q (w 0x4264b1812d003a 0x22c44b289ed1fc1 0x20c0db868f0de6 0x4b65ea8b7503d2) (w 0x1ec4131c1e904c5 0x4b44928913114e 0x164c35384f50b76 0x15247df88ba825b))))) (q (q (q (q (w 0x25f44f6875d0cca 0x7a404181b70de6 0x265c54a8a8f0832 0x389c0808335025a) (w 0xa1c13f837f06f6 0x2ce420383b1064a 0x165c2c9821716ca 0x100a096ce3d04a2)) (q (w 0x1a9c1bf83b10266 0xe7c143827f0ca2 0x20cc3d083fb0fe2 0x38f41278251103e) (w 0x307443442d78b2e 0x1a8c1bf8c9f0266 0x944143827f0d4e 0x192c0b44333849e))) (q (q (w 0xccc200840707de 0xa420b4c24f04a2 0xe7c13f837b06ae 0x38f4542824f04a2) (w 0x164c2cb816905ae 0xa4453f835a86af 0xb5c0b483570f62 0x38f40968a850aea)) (q (w 0x740a485930212 0x4260108597016e 0x101c1ee8325077d 0x4b665482171672) (w 0x40419a87f30371 0x1ed41bf837b0106 0x56c7838e3d04fe 0x101c45583b107ba)))) (q (q (q (w 0x32a410b8b651672 0x354267871682d3 0x204c5f48bd90d62 0x27b452387930316) (w 0x76c67986f30dd6 0x3c1a0dcc3bb0106 0x101c201831d0c36 0x6e43da8221071a)) (q (w 0x200c5338a8506de 0x164c493894502d2 0x21e408481491046 0x740108597016e) (w 0x187445541b98d2e 0x5a448a86c30372 0x4244118593124e 0x842cb80b710f2))) (q (q (w 0x42450b801d0292 0xccc50b41b990f2 0x6e4128824f073e 0x164c4938169122a) (w 0x21e408481491046 0x740108597016e 0x8643786be803b 0x7f446640b78cea)) (q (w 0x7943e941098fd2 0x7f43e4416983d6 0x1a443f241b983d6 0x21bc57642918f9e) (w 0xf8c6c242d78cd2 0xd5e1da88c08667 0x2a541adc68b1b71 0x166c16d801d05ae)))))) (q (q (q (q (q (w 0xe7e34587ea871b 0x16fc201821b0719 0x2e0c744438d87c2 0x1b0435f86190ce2) (w 0x168425a854512e2 0x20c0db86fb0eca 0x41c3428c7b0f86 0xf8463d441987c2)) (q (w 0x19c45c1884c8857 0x247c36086bf0c32 0x133e2d084b50a8a 0x26d40da898d114d) (w 0x20c26787650df6 0x1064489842b0f62 0x7428083e10712 0x174220cc59b05b6))) (q (q (w 0x2142215c0171d56 0x133e00b8013001a 0x17463ed86850fd9 0xb6c00e838d0832) (w 0x20ba1c6c5930b36 0x207c50f868b05ae 0x166c16d801d071a 0xc7477842d787c2)) (q (w 0xe360f481e50f3a 0xb5c20cc1d70805 0x1cbc49642d787c2 0x30da2f4c8b1100e) (w 0x48c21380090052 0xdfc28e822b068e 0x111c144840706f6 0x19a434686e3173e)))) (q (q (q (w 0xf7c1ed838b06e6 0x16fc2cd8463079a 0xc7405b83be8717 0x1004201822b0646) (w 0x258c05bc59b0716 0x166c2c182db003a 0x28bc747837c8717 0x100c1158ec70756)) (q (w 0xb5c1c544638802 0x77c3e342d78b26 0x7c43f8438b83ca 0x8aa30dc38b0f92) (w 0x187620184010652 0x128a31eca1b077d 0xb5c1ab44a3929e 0x1906253855e85af))) (q (q (w 0x1904328c68512e1 0x177471346419aa6 0x19147e486b70506 0xf6c1e686c30c86) (w 0x3dc22eec32504a6 0x1f42ee46658e92 0x166c2cc8641064a 0x252c2838a9280fb)) (q (w 0x8d44578ef1011e 0xf6c03e8ef51f6a 0xb6c00e83cd07be 0xd6203ec59b0b32) (w 0xbe4763837d1d32 0xc8c33b42358802 0x100c200822b063a 0x166c16d801d00fa))))) (q (q (q (q (w 0x1f421280b680fb 0x1f62cd82db003a 0x243a05bc31f14d1 0x287a1acc7d90a16) (w 0x16fc71245dd80fa 0x186c03e881d0bba 0x1f62cd82db003a 0x1efa2eec4a70945)) (q (w 0x24ac26746418436 0x2de05b87be899f 0x1c4c37d85cd05c5 0x18f61f0863c8b9b) (w 0x1afc33cc365170d 0x1f0c285879c8dcb 0xd662d083590952 0x18f41ac85450dc9))) (q (q (w 0xb6c00e832f0b7e 0x86c3b280b70b36 0x18f61f084010806 0x18f4372c3250f7d) (w 0x86c17c8d590b9a 0x1f41f084030802 0x18f603e83e10832 0xf84201821b1bed)) (q (w 0x1f631e881d00fa 0x18f636184a70e81 0xb5c03e8053117d 0x1cc654988c08e37) (w 0x1afc33a86711471 0x23423a0c5a10a8a 0x1d8627a850b1926 0x1cc44be875d0e82)))) (q (q (q (w 0x5a43e988bf07c6 0x7416b807d1032 0x8ba3b7c59b05b6 0x1eac193863d0bb6) (w 0x22fc25384a9119a 0x1f438d876f1b0a 0x5343cd422f85ae 0x23345f6889f1196)) (q (w 0x129c2a283b107a2 0x1bcc4f685a10e82 0x1fe4398897d0eba 0x743e98169045e) (w 0x206445f859b05b6 0x1f4c3b082d700fa 0xb6c00e82d700fa 0xa2402a471b8b36))) (q (q (w 0x23343d583270c7a 0x361436184a70952 0x8bc11680530e36 0x7416b807d117e) (w 0x3c8202ac59b05b6 0x165c05b407d863a 0x55a05bc3df00fa 0x100c20081c105f2)) (q (w 0x14b400b8ab282af 0x160c05b822d909a 0x2de2ca859b1cea 0x83c33d85bf0ced) (w 0x9541ed84010806 0x183a05bc2db016e 0x8be20184010382 0xb5e4538b090731))))))) (q (q (q (q (q (q (w 0x2d622c1c5970f7d 0x7040694677841e 0x1b0c2c18325080e 0x1ec205bc0b70cee) (w 0x1e7a069c7db03f6 0x160e78487c703f6 0x115e77881f108ad 0x233a199c3e50665)) (q (w 0x22fc0298d8509b6 0x2f0446743e58b2e 0x227c2a5815313d2 0xf441b083690ff2) (w 0x14e0298d8507c6 0x14c0f883330ff1 0x230c2cb88bf07ca 0x743e984fd0b2a))) (q (q (w 0x2dc460859b05b6 0x72c067405380aa 0xa0c144837f0382 0x23343d583270c7a) (w 0x165c45f84a70952 0x14e02a80b700a6 0xfec02acf430f61 0x20c3d440b78aa6)) (q (w 0x1241fd4333836e 0x142c4bc43e38b32 0x18e450f43e58fde 0x155226dc7650df6) (w 0x16622a5c8170d9a 0x1322a9c51f0b36 0x212c46c87ff1e86 0xfec45387db124a)))) (q (q (q (w 0x166c54282db003a 0x154c3b286fb0a3e 0x147c2cd8a850b42 0x136c37d854a8aa7) (w 0x140226dc51f0eca 0x15562cd82db003a 0x1a1450f8a930fd9 0x1fbc54988328c73)) (q (w 0x1d9437d86388c7b 0x1a1463d87c28c73 0x12448946cd8952 0x1cc62cd85008e37) (w 0x199647e8665103d 0x244a3a0cf691249 0x1bec332c6650b26 0x1d863a085a10eca))) (q (q (w 0x1dbe3ec852f1645 0x22a440081070b65 0xa743b785930fba 0x1d843b286fb0c72) (w 0x166c16d801d0e62 0x1ab454987c6853b 0xb6c00e863d0ab6 0x156c40746398b36)) (q (w 0x2442356c6850f16 0x16823b9c7fd0ab6 0x173450f46ad8d5a 0x229a3bbc7651aae) (w 0x1d9437d8777016e 0x16842a48924816f 0x2c8c3ce40b7816e 0x6da3bbc15b1e86))))) (q (q (q (q (w 0x3c34199478d8106 0xf8c05b43338eee 0x74280851f0b36 0x37e205bc59b05b6) (w 0x207a1f1cd590b9a 0x382a02ac8a700aa 0x1d9437d80550666 0x1dde2cd82db003a)) (q (w 0x1e6e2d085491c91 0xc7c0818365077d 0x247c3d3c6a514fa 0x1ec413184b509ea) (w 0x1ebe453881f124a 0x25dc18f834f10d9 0x118425a868b12e6 0x147c16d85a10a92))) (q (q (w 0x13f43d38ac28f83 0x1ddc3d787c109ea 0x166c16d801d016e 0x1b342af40b785f2) (w 0x157e201821b1bae 0x3a02366c4a916e9 0x1a2c537890d04ba 0xefc36687d9020e)) (q (w 0xbe453e87bf063e 0x37e42cd82db003a 0x86c6ac855f1bae 0x157e200840303ae) (w 0x164c3bbcbd51225 0x75c10d80b70abe 0x202a05bc4010806 0x129c2afc9730ab6)))) (q (q (q (w 0xe7a3d7c5a10ee6 0x1ebc27a84fd1886 0x3bc42cd82db003a 0x743d7850109fa) (w 0x202a1cfc59b05b6 0x1de445a84a301e6 0x23f425386f312e6 0xe7e1cf87410cca)) (q (w 0x1f745428b171225 0xb6c00e839f0b26 0x23c3b7439f8b36 0x7469686fb0b9a) (w 0x1de617c859b05b6 0x97c29bca850a6d 0x1bec33287790b26 0x166c1cf8765053a))) (q (q (w 0xf0427e87c8873f 0x1a9433c83be8ef3 0x168427a85550d42 0x213233ccabd05b6) (w 0x24943ff874901e6 0x1f0655e83c1114e 0x1fc46c08f0b01e5 0x1d7c3e08833102e)) (q (w 0xc741cf8abd0cf2 0x75c05b861d0456 0xb6c00e84030802 0x1a9c39840b78b36) (w 0x166c16d801d09ea 0x118425a83a081e7 0xe7e2d087bf0b26 0x3b7c210846f086d)))))) (q (q (q (q (q (w 0x1a9c27086530a3a 0x397415489630d46 0xf8c2c981230012 0x3a4079839f0eca) (w 0xa1c1bf837b1c4e 0xbe4191832504fe 0x93c201840103ae 0x7436180b704a2)) (q (w 0x1ee205bc59b05b6 0x30e41df8ef50952 0xc7c2cd859902de 0xcbc1bc8a0881e7) (w 0xb6c00e822b01e6 0x35bc11a40f38b36 0x166c2d08a850ee6 0x100419484030436))) (q (q (w 0x8d611a84628553 0xaa427a87310d42 0xb6c00e80f30436 0x100420180b70b36) (w 0xd642a483e481e7 0x30e40b380fa8553 0xc7c26780fb9d5a 0x118c27e821b073e)) (q (w 0x24ac46f87dd1226 0xd6620084030b36 0x256c47d80fb10d9 0x13d43d3850081f7) (w 0xc7c07d85490b42 0x249207dc4010b36 0x17821bcc7ef09fa 0xd14352867d0846)))) (q (q (q (w 0x289c27a8e350a02 0x3ec33d832f073e 0xd6420084030456 0x7405b80f30b26) (w 0x246207dc59b05b6 0x2af423185a11c2a 0x164c1ac80fb0436 0xb6c00e840301e6)) (q (w 0x128a079c0b70b36 0x3ee77a84a70652 0x1e2a154c2a90f35 0x30e41df43598a92) (w 0x1664413816f1412 0x746ac822b0b9a 0x7411a43a185b6 0x173211ac4030436))) (q (q (w 0x8d44138905011e 0x8d620082f905b6 0xe821f2c51f0b31 0x100417c8403046a) (w 0x86c30581b6846b 0x1f744898463020e 0xb6c00e825f1256 0x48a1d0c5930806)) (q (w 0xce40b3837d176e 0x41c3c644379872 0x38bc77887b90b9b 0x187618f884d077e) (w 0x194e59180830f39 0x3d0440f4679836a 0x13243d0467d8f62 0x28240a3867d0cf2))))) (q (q (q (q (w 0x10dc30e832f144e 0x166c16d801d0456 0x20145e38918886f 0x86c23188270fc6) (w 0x8d42c983a1086e 0xb6c00e84030802 0x213211ac6fb0b36 0x36047788ef51526)) (q (w 0x1f6408388fc8743 0x10de0da81b3011e 0x2dc07982350ec9 0x3074774838881e7) (w 0x944200827f050e 0x2de20c80b701e6 0x3ce70b87730b41 0x8d636186430f5d))) (q (q (w 0x118e70f84fd1efd 0x7436180f30c86 0x14da264c59b05b6 0x132411a45378b36) (w 0x13263218d2c846b 0x2a4c3e3814d0fa1 0x199470584370ede 0x7411a87650df6)) (q (w 0xb341ee859b05b6 0x1b4211ac0b705aa 0x1cfc044808b01b2 0x14144da801f0b66) (w 0x235445287fd0be6 0x244448187d9108e 0x34b41c284a7095a 0x1b0c2d0843d0c86)))) (q (q (q (w 0x2af42cd82db003a 0x113c54385028113 0x3c2c1cd8525052a 0x1bec36c87510a96) (w 0x2af404487650eba 0xb3416a82350a3e 0x29f437383bf07ba 0x2dc1d882db0d86)) (q (w 0x1cc435687608113 0x166c16d801d01b3 0x2af42aa85a0846b 0x136c40e4235846a) (w 0x1bec28f854b1312 0x40411a8765053a 0x2dc1ec836106fa 0x252c28383a0846b))) (q (q (w 0x3bd42e4808f09a6 0xefc6c08eab115e 0xa7406c438585b6 0xf942cd82db003a) (w 0x22411a838507ba 0x2dc2cd82db003a 0x164c29b825e8113 0x2dc16d86e681b3)) (q (w 0x2624094818a846b 0x1f6c45387ff0e92 0x166c16d801d0ef2 0x1f2427e881e8253) (w 0x1ac43cc86ef0252 0xde435285f30cc6 0xb6c00e85a109ea 0x4a605b83b10b36)))))))) (q (q (q (q (q (q (q (w 0x2364453804d0ffd 0xf043ed89251096 0x1362cd82db003a 0x204c07a84cd0e2d) (w 0x1fc43588bd91956 0x13441987c9102e 0x1bbc36c87510f26 0x4a43b2875d0ebe)) (q (w 0x364203822b017a 0xefc1ee82cd150a 0x741b7869714fa 0x2dc1d8859b05b6) (w 0x13611a80890b26 0xf74542829d0b41 0x3e4206cc59b099e 0xf042a940498092))) (q (q (w 0x140406c8049150a 0x164c11a804d07f6 0x166c16d801d0112 0x27644a94049816e) (w 0x34745a7855b0a16 0x3bc475585cb100a 0xf2c1e483bf10da 0xb6c00e8049078e)) (q (w 0x12605b83b10b36 0x3bc2026c68112c1 0xf6471583dd03ca 0xb6c00e80490c36) (w 0x101a024c0b70b36 0x36619180898436 0x4a63618883073d 0x11a454086cb0efd)))) (q (q (q (w 0x166c2a08f0d0a3a 0xd1c0ce85990d86 0x3ba420384e101e2 0x9fc19a86a70d46) (w 0xdf412e828304d6 0x6dc0a3810106fe 0x166c16d801d086e 0x35641e582510762)) (q (w 0x170c1f1423581b2 0x1d9437d82351106 0x36405b86c30252 0x161435342358092) (w 0x12406c823509ea 0x264c1cf423592c6 0x244c44184fd020e 0x1b0c12f860b0fba))) (q (q (w 0x164c2cd82db003a 0x156199805484bf 0x4a41bc85490be5 0x2b12094c97d0eba) (w 0x4a402a87a11106 0xb6c00e86c304be 0xd642d041298b36 0x1c6c02a897d0eba)) (q (w 0x164c09483fb0a02 0x741e580d9046a 0x2dc1d8859b05b6 0x307477440558092) (w 0x4a6128827f050e 0x1684253864b0abd 0x18e43b940f381e6 0x30741b942358e82))))) (q (q (q (q (w 0x244214ecb9f04bf 0xa721acc9250c7a 0xd6414ec6b10cc6 0x1bec3c98883046a) (w 0x1b0c07987650ebe 0xfbc1d882db003a 0x124127825100aa 0x118a079c0b70b36)) (q (w 0x3cc71a8e170bb6 0x166c02482db003a 0x1d7c3c9829c81e7 0x1f7448984fd0b42) (w 0x2a1416d801d126e 0xa0c12f42358b36 0xe162cd8e3506b3 0x1fbc4928bc71021))) (q (q (w 0x1d7c37d8793053a 0x8d41c285a10eca 0x192c0798593150a 0x38141d882db003a) (w 0x93c128805507de 0x258c05b859b0092 0x7a40fd87c880ab 0x1e840f2879c816f)) (q (w 0x186c06c80b7816e 0xb6c00e804900aa 0xf741df40498b36 0xecc2e383be80ab) (w 0x100c73c83cb07ba 0x12416d80f3840a 0x8d6024820513c6 0xa7625184a71de9)))) (q (q (q (w 0x165c2018e7907ba 0xe160248235040a 0x1efa1cfcb471249 0x165c11a83850cee) (w 0x1b3c1df42358092 0x10040e0831f06fa 0xfba1c2ca7d0806 0x181c69b836119e2)) (q (w 0x34da1d0c3b10d66 0x20440a98399066a 0xe141d883a11176 0x1d7c36c87930eee) (w 0xb6c36185a10eca 0x16542cd8235150a 0x13f43f243858092 0x1b6416b868f0767))) (q (q (w 0xec41d083350f32 0xde43d384011a6e 0x74361838509ea 0x166c11a8a8505b6) (w 0x100a16bc0490b2a 0xefc1be83c70382 0x29f416b8d211d5a 0xd8469b42d78092)) (q (w 0xb5e16b8962870b 0xe8647f80870f65 0xa544b688131011 0x12c476f43e39aee) (w 0xcd416f83a107c6 0xdfc1be825d1e56 0x55c0e0820f05f2 0x165436184030802)))))) (q (q (q (q (q (w 0x33545cd41578b2e 0xb8a1f2c5951886 0x24c43d983a10606 0x35dc1f183968743) (w 0xf8c25884d287c7 0xdf412e83350742 0x101c0e0820f06fe 0xf941df82cd05aa)) (q (w 0x165c2ca82db1792 0x55c1b983b114fa 0x16843b287130db2 0xb5c2cd8235150a) (w 0x385a0abc0490b2a 0xb6c00e815708c6 0x1242cb82d70b36 0xf1c1e483be82af))) (q (q (w 0x83c504832e8743 0xe842018401037a 0x12416d8a7d02ae 0x37920abc96305ae) (w 0x7041bf837d068a 0x9443258129080e 0x5d451d41bd84a6 0x2f241a28ecd04ee)) (q (w 0x8bc1f781bd0712 0x8d40ab8251049e 0xa720abc0490b2a 0x3ce2cb8e7901e6) (w 0xb340dec38507dd 0x55c0eb8403080e 0x1ff2117c04905b6 0x8ba11ac7d903e2)))) (q (q (q (w 0x100c20382cd01e6 0x12416d815703ae 0x8be328891e81e7 0x7c4402429d894e) (w 0xf1c1e484571de2 0x7407984190796 0x3ce0ab859b05b6 0x3cc33b86e5080d)) (q (w 0x1242cb815703ae 0x3ce04b8e268093 0x6940d584e701f9 0x14c024835682af) (w 0x2c041ec8ef48093 0x2112029c21b0806 0xb5e6928b87171a 0x1efc251821b198d))) (q (q (w 0x29f436282d70f5e 0xf7420042d785b6 0x1eba1c2c31f100e 0xb5c58083850c82) (w 0x1a3c48384a712c6 0x356216bc55b06e6 0x1dbc08381b700a6 0x382a029c127103a)) (q (w 0x1d9437d80531526 0x211216bc2d700a7 0xc744ca43859a3a 0xcf41c283dd0802) (w 0xf644b043a1970e 0xd6c10d840307ba 0x1a1434582db0742 0x1a3c57488070d1e))))) (q (q (q (q (w 0x2b5a16bc2d70ab6 0x38fc3b389690476 0x23c4431896f197a 0x167c16b435b916e) (w 0xb5c02985a085af 0xe8610d8b0080a7 0x29e43dd833d108a 0x2ba41ad8d1d170e)) (q (w 0xb6c34586850d1e 0x2c8c0db80830116 0x1db43b286fb020e 0x14c16b85a10eba) (w 0x7940ac40539c16 0x14c0eb861b0117 0xcca029cb47024e 0x16845ff87650df6))) (q (q (w 0x5663bb85490782 0xb5e1ee83d9099d 0x86c199c4b508c1 0x2a1449882d70806) (w 0x100a1adc59b0a92 0x2cac400821b05ae 0x20c45881310b66 0x16843b286fb036e)) (q (w 0x41c093815906b6 0x25940f280530d1e 0x2ffc47b40538d1e 0x1a3c192840107de) (w 0x2ab20acc24f04a2 0xd6e19182d781b2 0x93c12881590f7e 0xd6c347899482b3)))) (q (q (q (w 0x1aac574824f04a2 0x13f4355805302b2 0x290a0acc3f30092 0x2cb41ed8559108a) (w 0x19a4437866915da 0x166c4b183731292 0x13f4029868f024e 0x1262029c3f30092)) (q (w 0xd6e3468a25088e 0x98448343c18d8a 0x2d1c4b1868f0b7e 0x177c28e426182b2) (w 0xf8e3468a25199e 0xfee1b983e58b72 0xf842f444199c7e 0x1a3c3348b6b1b82))) (q (q (w 0xdcc57489630832 0x14c1278b4704c2 0xfcc024859b02b2 0x2172029c1e5024e) (w 0x39c6438b250bf6 0xdf4091801117d6 0x5661a28ecd0d8a 0x12416d805306e6)) (q (w 0x333a029c12707e6 0x111c576851d0ab2 0x19a43468a2510de 0x150c32b8bde84c3) (w 0x130c09143e18a7e 0xdec1be866104d6 0x10041ee87fe8833 0x245c453831f003e))))))) (q (q (q (q (q (q (w 0x2134492884b11b2 0x2e1c19a833d086f 0xb6c0f280531aa6 0xfbc5ff8dd688af) (w 0x93c12883250802 0x115e02984571aa6 0x7c5808fb70ffd 0x2e1c19a833d108a)) (q (w 0x245c46c884b05b6 0x86c03644619232 0x1ffc25a87b100db 0x118420c8335003e) (w 0x229c48f8e3f0b72 0x249442588d9122e 0x10661f9804915d2 0x100c20083230455))) (q (q (w 0x1186127825107de 0x794093841908ad 0x296c744441980a6 0x337c3524463908a) (w 0x3c4351446981e2 0xc8c04484608933 0x1414284840c8113 0x103c29185a101ba)) (q (w 0x11c44f68a470eba 0x262459386f312fa 0x10360ad854903ca 0x1ffc48f83a1158d) (w 0xcf4422801f086e 0x1034080837d066a 0x24644538b6b123a 0x249442588d9122e)))) (q (q (q (w 0x7941f980491226 0xb6c5c344618c92 0x1064029846088e3 0x103448e446188ae) (w 0x244c4928917114e 0x106432480530202 0x115c1f9804916d6 0x1ec471a8262881b)) (q (w 0x166c4898925114e 0x224206837f0506 0x106402981270b36 0x944750426388c2) (w 0xb6c0ac8262881b 0x98e09383f30092 0xdca20cc08f0b6d 0x134744426384c6))) (q (q (w 0x26ac34488f688af 0x1004194863b0162 0x2c019834d06c2 0xfcc02482db18c6) (w 0x25e400f880e8163 0x22e447a886712aa 0x22ec14a896c8653 0x128e438897088c3)) (q (w 0x52e53e8d210295 0x30b2256c3391d35 0x3ba42f08423088e 0x3baa258cb870672) (w 0x296c42244cf84a2 0x96c0068eae89b7 0x18dc13144e18026 0x140e64d8dc089cf))))) (q (q (q (q (w 0x19a45128cdf0cb1 0x139c0298d528a0b 0x258c1f183c080a7 0x166c0298b6b0b72) (w 0x98c1f98049024e 0x2e1c13f840080a7 0xd941a6412786f6 0x14e029837284c7)) (q (w 0x52a1e0cb6b07c9 0x14c70243e5899e 0x139e00b8a3e80a7 0x186a02acca900a9) (w 0x1e740448ef107b2 0x100c20382cd0b36 0xb44197450783ae 0xffe1f783fe8a13))) (q (q (w 0x32a459c83dd08ad 0x142e6638ef088af 0x14de53e80551671 0x2a2219dc1170675) (w 0x1faa2a0c6f313da 0xa1c203454b8d12 0x1efa2a9c2170a6e 0xfcc0248ba116d6)) (q (w 0x32a42a98ee88aab 0x29f46f28e268aa7 0xe8410d850a8ab3 0x2e1c19a801f0f8e) (w 0x1f443f785070112 0x166c3f087cb0faa 0x1b9c1f74507817a 0x100c191831d00aa)))) (q (q (q (w 0x15542838221080e 0x15602982db14fa 0x1742283c6830fc9 0x39dc203455f80a6) (w 0x7c5f185b28b0b 0x1f2c3f0838b0f8e 0x224285438b8faa 0x157a044c21b0742)) (q (w 0xc8c07d405580aa 0xe845b58ca9080e 0x3ee1f980490442 0x2c04191834f07dd) (w 0xffa1a7c403080e 0xffe128824f0646 0x88416d80fb069d 0x389a07dc55500aa))) (q (q (w 0x2d641a7cb871cae 0xd3a2afc2211952 0x167e1ff8b871532 0x15411080fb0abe) (w 0x370a02ac55505b6 0x124561879d15d2 0x166c044805307e6 0x5342a0408980a6)) (q (w 0x1f9c04487c70716 0x15402987d10fde 0x2ce41ee846280ab 0x14dc5c3833d0113) (w 0x1a3c54a40fb85b6 0x118e192838b932a 0x3ee07d8217080e 0xc8c29b8089170d)))))) (q (q (q (q (q (w 0x85c16d8ca9080e 0x136e26d83848113 0x150616d8b87067a 0x22602a808901f5) (w 0x239c4a3801f100d 0x7e458896510b2 0xcf434784371529 0xb6c5c38335003e)) (q (w 0x100200fc0890aea 0x94412783ef08c6 0x7e044801f01f7 0x100c20382cd0a81) (w 0x7c11083ff0442 0x115a00fc0550112 0x3dc09d40898aa6 0x224128858487ff))) (q (q (w 0x22600f8055042e 0x4cc19780b106fd 0x1a9435184010806 0xd3c1b2825506c2) (w 0x15416d80fb170e 0x7c1c48089003e 0x2c4110859e8163 0xb6c02a801f0112)) (q (w 0x16fc2e8401f9c0a 0x178202ac01f00a6 0x289422389df0782 0xfcc024859b0d1a) (w 0x174402a8053003e 0x1a243f2405580a6 0x15602980550fd6 0x1b8c164857f080d)))) (q (q (q (w 0x189c6da4089944a 0x2c636285bf0d8e 0x124058808912c5 0x7e00f805507e6) (w 0x7a02ac4a7120d 0x152a00fc3731366 0x12416d87e502b2 0x22600f805307e6)) (q (w 0x10345b586250945 0xa0c20381330d4e 0x315c75486c506fa 0x12416d8345183a) (w 0xdcc00f808907e6 0x22402985068113 0x2dac31284be80a7 0x3aa4362840d080e))) (q (q (w 0x12416d834518ae 0x14c044869707e6 0x22434b8389003e 0x2264e682e080a7) (w 0xb6c1b98ea91be1 0x2e1a00fc01f00a6 0x101c1ee832509b6 0xb6c1028e790806)) (q (w 0x2574347891c80a7 0x2cbc2ec84988163 0x1a422f858b085a 0x6ec5888ad50496) (w 0x29f45e48121037e 0x56604386ca81f7 0xcbe45887bb120e 0x229c3d8815911f9))))) (q (q (q (q (w 0x328a0acc32f0d1e 0x259440387bb09fa 0x3f72197c68f0fca 0x229c47e8b09052a) (w 0x1ddc32c8663065e 0xdfc07d8469150a 0x166c058815904ba 0x34dc19a8ba10b72)) (q (w 0xb4c1d8840705b6 0x2ba418f8401058e 0x34dc19e8697070a 0xb6c1f9804900a6) (w 0x2aba07dc963003e 0x34dc19e80fb049e 0x14e00f82db00a6 0x104c07dc4650309))) (q (q (w 0x101c192834e82b3 0x1b12197c2051cf2 0xfcc02486a30c76 0xd3c1b0840106ca) (w 0xb6c1978d371562 0x14e0298389003e 0xcbe3f484fd123d 0x1ffa1e0c1611431)) (q (w 0x229a206c8070d1e 0x1ffa21bc7d109fa 0xe2a22bc7c709fa 0x39740c2405380a6) (w 0xe2e0e781d302c2 0x2f241c581210309 0x39e4191825a8717 0xe847bb838b080e)))) (q (q (q (w 0xcf469b445f841e 0x100c203831d07de 0x14c22f820f05b6 0x118e1f98049003e) (w 0x1dd2234c0911a25 0x1a2c03644998242 0x397c24c8f770e7a 0x12400f8053041e)) (q (w 0x6f2231c46307e6 0x83c2018407063a 0xb6c00f805308c6 0x14dc13f840680a7) (w 0x50c0288044837b 0x101c0de89f4808b 0x107c022851b0806 0x39740c2833d0836))) (q (q (w 0x1745e4837d06fe 0x82c08d81cf03a6 0x107c28d813e80a3 0x6141a683630836) (w 0x74c02e837d1cba 0x154c72f811b039e 0x8344fa413f8416 0x14409f8403080e)) (q (w 0x14e2028c11b0416 0x107c209841d0b16 0x117c0c28183082a 0x2bcc77e413f9792) (w 0x4fc0e781d300ba 0x74c02e80511b2a 0x14c105811b039e 0x7c1f980490b36))))))))) (q (q (q (q (q (q (q (q (w 0x14e0b98c8e80a3 0x191a09fc3dd14a5 0x1be428e84210c42 0x34841bd8ea90bb6) (w 0x19fc536811b0296 0x2e842568d251902 0x3a420a5c3450d8a 0xb6c3d241738512)) (q (w 0x83608d8eee837b 0x1a13ec16b04f9 0x164c55b406d80da 0x117e4a48e86883f) (w 0x3e22231c5911c71 0x189c3cb44a38402 0x131e36184c6897f 0x11a2283c2031eed))) (q (q (w 0x107447744698b2a 0x14de0748e988a37 0x17b2081c5db0205 0xe340b445418d86) (w 0x133e2df84ce871b 0x38b22a5c573161d 0x79c09b4553842a 0x15563a285c2826f)) (q (w 0x3f0a2afcad518d5 0x824239457f8b1e 0x44e12b811288e7 0x37922c2ceb70759) (w 0x29f4246459f94fa 0x1ce00a8072891b 0x270220fc62b083d 0x19bc2a545b38b22)))) (q (q (q (w 0x171e72c8fd08a97 0x1ca190c3210225 0xf941c440738266 0x12400f80510296) (w 0x52e16d859b07e6 0x2d5c03384970c61 0x147420d8441030a 0x3b3437c8b9f0cd6)) (q (w 0xeac1e483af183a 0x19fa1f2c6c5068a 0xf1c36283e51b62 0x6fc0dd83ab075e) (w 0xd14105837d1792 0x7c028814b06e6 0xb6c2cd83f30092 0x48408f823e8377))) (q (q (w 0x101c09484b087cb 0x52c02882db0712 0x3aa4203414b8376 0x6ec02882db0296) (w 0x1f61e4807c80a3 0x33320a5c2cb1305 0x19ec20041bb82a6 0x56429f42cb87b6)) (q (w 0x2e3c2f885b882b3 0x19a4130886f07c6 0x7c2cd820b12c6 0x12402883730d8a) (w 0x1b8c203401f87e6 0xdcc00f89630b7e 0x182449e401f80a2 0xfce0838b4284c3))))) (q (q (q (q (w 0x1ef2220c4150cb1 0x12c614a86010606 0x1e7a2e8c1211569 0x2d143e445e983c2) (w 0x182e0ec8b428bdb 0x17a21ecc3d91d11 0x28f22f4c5ed03b2 0x4c273461d803e)) (q (w 0x4a412d8385001a 0xb3453e8697078e 0x44612881108253 0xd841b481030d45) (w 0x139e0a987268207 0x24b231cc2d51a8d 0x35f231dc80702a6 0x18f631682a31832))) (q (q (w 0x15d43da861f1045 0x21e418c84068c3f 0x201c1f988288c83 0x192e48d88b10fca) (w 0xf62328c5490b41 0x101c20183110616 0x195e1ee8a0e87b3 0x1eea332c1d91005)) (q (w 0x1eea337c95f0606 0x12d449e46798956 0xca44a1467d8f7a 0x1a0625a89448653) (w 0x1d441cc8bc31955 0x9444d846838e3e 0xf7418584008d43 0x1aae1dd8fb087bb)))) (q (q (q (w 0x1fc4410855109cd 0x222273c8171056 0x139c41640898106 0x1c1c000826489cf) (w 0x611c86fd1386 0x42de85c10bd5 0xb9415d835304ea 0xa544dd840f0736)) (q (w 0x1bdc4f68acf0e1e 0x2e1a000c15b0de6 0x7b43d04239979e 0x9d62f485ed0fe2) (w 0x35d215dcdeb05e1 0x3cfa1a9cf0d0442 0xb9c1d4440f87be 0x388a173cead06f6))) (q (q (w 0x24c7b345bd84ce 0x5a40dc88188b83 0x17a60fd87aa8373 0x66e067819b0195) (w 0x17ae6c581ff1b55 0x288a2f6c203191d 0x2745a646ad8412 0x15246018fc08d8f)) (q (w 0x157e0b6855e8da3 0x2d3c7c586b90a7d 0xeac1d785b900ce 0x99c60e46b996ae) (w 0x441a286b88dcb 0xb7608d82dc8d73 0x1b9e0b881630ec5 0x1f4a37dcd1f07f1)))))) (q (q (q (q (q (w 0x85409d45e98bd2 0x91440c421581ee 0x58408d87c6848b 0x7dc0f587f08dfb) (w 0x7ac4144245848a 0x7ac39a47079192 0xd1c6234713907e 0x170631685c08e37)) (q (w 0x3b02393c20119f1 0x8c40d4473d8126 0x16f618a85bc8e8b 0x335a3b0c6111b11) (w 0xd361a6876d86ca 0x1dbe07680ef0cc1 0x1dce0ff81fd0f39 0x1eaa3bac4d90859))) (q (q (w 0xad615a87f903ea 0xe623bcc62716e1 0x60a3bfc7251796 0x11645754183840e) (w 0xa544e78d0e8f17 0x10843098bac8f1b 0x1e5e0bb8b6c8c27 0x4a3cdc2a1075d)) (q (w 0x37023d2ce85141a 0x29436447a787ce 0x1e2e209878a8d93 0x2292233c0a508cd) (w 0x1ebe40e87fd0d56 0x2cba3dec1f30f39 0x1e7a3e0c4270982 0x1f1a3e5c1ef03f2)))) (q (q (q (w 0x3bec64147bd8f7a 0x1f561508b4a8fa3 0x105c20a80191a0d 0x1f760ba86668fb3) (w 0x1e7a3dec7cb0f79 0x20b23f0c1e703ba 0x56c29147e39b06 0x1d4e4c487530a47)) (q (w 0x2dc3ef8f0f1045 0x225c348895c816f 0x1fa60b980c88fcf 0x1fae3ad84a710a5) (w 0x2062400c7550efd 0x20163fc87d303b2 0x275a405c1e30f8d 0x1144406c1530776))) (q (q (w 0x20be0f188bc904f 0x2d4a41bc3b916a5 0x7e43da4839852a 0x214a3b9c7730fbe) (w 0x86c6d9483b83fa 0x210e4398c30907b 0x3f1a423cddd1059 0x2bbc2034849843e)) (q (w 0x202e0ee880a9097 0x1af2130c261127d 0x77441146bd85a6 0x213e12288c51006) (w 0x2312428c31b05e9 0xe722f4c7730bd2 0x3c2c1cc439d93de 0x12be25788be8ee7))))) (q (q (q (q (w 0x1fc2341c1530d05 0x201440587c903de 0x202e57288be900b 0x3c9242dccdf06f9) (w 0xa5c422485d93ca 0x1354646485f8682 0xeb442f83aa90c7 0x18c0b3823e90bf)) (q (w 0x90a433cec91896 0x8fc1d4486982ce 0x135443189bf02ce 0x21a60b5886890c7) (w 0x2b62130c2611289 0xa8411f485d90ba 0xb866ac82e090d7 0x1e82438c2110b5d))) (q (q (w 0x240243dc7f103e6 0x7ac41844af895e 0x18c764487d9286 0x25fc79248839896) (w 0x1f863f0887a910b 0x1102194c3291061 0x185c2168441882e 0x185e5038b8f0cd2)) (q (w 0x189c24a8efb0f15 0xcf41c244958b1a 0x197e42d865e90f7 0x3b2a406c5511019) (w 0xa5440640338066 0x2934219480d88a2 0x27e45758c2a8867 0x15dc2b28b890b8a)))) (q (q (q (w 0x15ce33484410ae6 0x15de40383bb1161 0x201a42dc9ff15a9 0x1f9445888290f46) (w 0x222e2d286a49113 0x22366c68ce705e5 0x229c40989ef19e5 0x249448987ff103e)) (q (w 0x225e7a487b09123 0x1d6244cc3c50d61 0x33f2184c0850612 0x14940c686b3089e) (w 0x291c375814f0aa2 0x386c35245258f26 0x22862c88870913b 0x2bd225cc4b90e2d))) (q (q (w 0x171c2d748a99bb6 0x22be26e86a4915b 0x1a9c35285d918c1 0x230e1b28b9e916f) (w 0x6da465c62919a5 0x3b9a466c0831fae 0xdac43748cf8012 0xdae0ab81ab034a)) (q (w 0x73a46ac5930d89 0x119a46ec1630406 0x28c46544678c56 0x23ae0ba8cba91c7) (w 0x69a3b4c7690b59 0x4be09781351802 0x34432380770c41 0x15ec6608449088e))))))) (q (q (q (q (q (q (w 0x2eec2318eed0c4a 0x4d6224804680ef 0x3c92476c2231f35 0x1aa44b148ef878a) (w 0x23ce10581ce91e3 0x14fa2c2c5851d89 0x24c43b48f582f2 0xd0c07383ae91ef)) (q (w 0xd0e1a1837d11f3 0xa846cf8acb0025 0xfc40ce853e91f7 0xd142dc86b91f16) (w 0x12446246b99896 0x5c40bd85988093 0x18fc14386429207 0x241623e846a8c7f))) (q (q (w 0x2426009800d1d05 0x1ed449e8f1b1045 0xb0415c839a9217 0xb060f18a928573) (w 0x243600a80190035 0x3c4c521868912c1 0x1864344ceab108a 0x1a9c2ed86271df6)) (q (w 0x176c77d8688922f 0x138a490c6270d4e 0x189c48b892109a2 0x9cc46d44d19926) (w 0x18a41878d7e89c7 0x24861338540922f 0x2baa494c58f1a95 0x24ae35285a3192e)))) (q (q (q (w 0x24be1a28b6304ed 0x1972499c4ef0365 0x100249bc36906c2 0xb9e7598eb505ce) (w 0x29d41338e230165 0x9641e382e69273 0x12e1e5804a85cf 0x7740f98f99103d)) (q (w 0x236c7c08d009283 0xe4067494383ae 0xd7c19f494b8132 0xc6c26a894b13ba) (w 0x260c01f8214867f 0xcfc48b8e3713ba 0x246446d84d51afa 0xc6c4a5835f0c52))) (q (q (w 0x2c4c11f421583ae 0x245440f8ec11c66 0x1ffc0fb81dd1282 0x236c79c88c1042a) (w 0x75c18d894b0c52 0x16441d181d0842b 0x250448a881f1d82 0xcfe0eb81f703ba)) (q (w 0x363424382a30c41 0x213401f828301a2 0xcfc3ff83cf07ae 0x85416a84071182) (w 0xc6c322864303ae 0x101c00342158c52 0xc6c0eb8215067f 0x1ffc66e881e842b))))) (q (q (q (q (w 0x7f40f781e3122a 0xe8c20388c08747 0x8543ed831b03ae 0x8543208006842b) (w 0x1a10ac1d705b6 0x2ff21d1c1d717fa 0x1dc45644d583ae 0x1ffc40f859108c6)) (q (w 0x7f40f781e3122a 0x23040eb891911b6 0x16442a9407789aa 0x141c35689dc8aa7) (w 0x236c2a9801d1b2a 0x1f744ee45539232 0x207c2c88b131b2a 0x7dc0ee8621922a))) (q (q (w 0x1ab626a88c10746 0xfc02f8ccb1099 0x1f7603780d1019a 0x121c0208cc111d9) (w 0x1f72456c0cd019e 0x154c1af80bb0ba6 0x246400e88ad0b1e 0x121c59e45d391b6)) (q (w 0xe401480d10286 0x7432188ad0ba6 0x154c40f8f810d86 0x1dc3ed86ad0ffe) (w 0x8540eb891911b6 0x1de26a88c10746 0xa40d785a30279 0x1daa061c0390186)))) (q (q (q (w 0x3242e9c079167a 0x3e41e780390186 0x69406285d28187 0x1f6c07c80c306be) (w 0x236c2c8881f03c6 0x135446081d71232 0xe8c03b8411079e 0xf3c26a88c11286)) (q (w 0x1de1d180770822 0x7ac3ed8553103d 0x85403b891503fa 0x1de26a88c10746) (w 0x1ffc0f786ad0fb5 0x1de26a88c100ee 0x2454061c8f10fb5 0x1ffc34d81df03b2))) (q (q (w 0x21e418b833e818b 0x7660eb869b003e 0x199c02b84691151 0x23c424c8af313ba) (w 0x207c0ec89150b22 0x1a6c0368105018a 0x36f4426406d83ae 0x75c036838316b2)) (q (w 0x77431087da80db 0x230400381ef03ee 0x2bac34340c580da 0x23745dd88711a62) (w 0x246446d85910cce 0x3143ff806d000e 0x694060813c820b 0xfc0a240c19c6e)))))) (q (q (q (q (q (w 0x236c06083cf109a 0x1ffc036800703ae 0x57459e40c1818a 0x30405d41d98b46) (w 0x1f6c4ee80f70312 0x3143ff81d703c6 0x1b400388c1103e 0x5762bc815c8183)) (q (w 0xf3c6608f4d0655 0x246446d81a5034e 0x10471b813c834b 0x6944768cc10346) (w 0x236c48c81d9000e 0x277407b815d1f02 0x41440f81e30fb6 0x3143ff806d1182))) (q (q (w 0x236c47641a583ae 0x85607b815d1232 0x68c02085370279 0x76400382151982) (w 0x78c3ed89dd01ee 0x24640eb80c50ffe 0x41440f8f8111b6 0x69479a806d1182)) (q (w 0x3dc0c481d90182 0x75c48c88db13ba 0x1dc06287ff000e 0x78c3ed8f810b1e) (w 0x1b44608105103e 0x3304020814480ef 0x246446d81d9034e 0x1bc0f187db03ae)))) (q (q (q (w 0x207c7c080c50ffe 0x10603688c1020a 0x4bc28b837f0d0d 0x17c1d681a10b62) (w 0x1f7413f82850192 0x9f402080f9109a 0x1c0eb807700de 0x78c3ed80c50ffe)) (q (w 0x1b44608105103e 0x32472e869a8083 0x78c3ed803900ef 0x1b44608105103e) (w 0x23b2060c04103ae 0x236c0608079033e 0x1f6c06287ff1232 0x2304082881f03c6))) (q (q (w 0x7640a240c180da 0x1f6c02080390182 0x41440f8f8103c6 0x23040eb891911b6) (w 0x10606287ff00da 0x1e406480290275 0x75c48c88db11da 0x207c0f187db0072)) (q (w 0x1041af88c102c6 0x1b400380c50ffe 0x4f401480c88183 0x75c0608b6f032e) (w 0x207c0f187db0072 0x1041af88c102c6 0x1b400380c50ffe 0x3040c980768183))))) (q (q (q (q (w 0x207c0f187db0072 0x75c020835f02c6 0x1ffc03688c1000e 0xf3c47d4041818a) (w 0x128c08c89dd1c6e 0x45404e86c3039a 0x1f6c40f855302c6 0x10448a81fd03d6)) (q (w 0x1c46080c50ffe 0x75c48c88db00da 0x75c2518f4a8083 0x3e4c00e81e9103e) (w 0x7fc46081f50ffe 0x10448a80d30f62 0x174393869a80db 0x744cc806d13ba))) (q (q (w 0x1ffc0f4881f1f26 0x1ec40ff88c103ea 0x75c020891501a6 0x28b40ca8b3880db) (w 0x23cc0e980230d36 0x3e4c00e806d0232 0x7a446087ff103e 0x24540ff81f501a6)) (q (w 0x8e02087b103ae 0x8c0eb8b6f0b59 0x7b4183406d830e 0x246446d8a0b0fb6) (w 0xa1401180410f62 0x295a03bc1d7080e 0x7843ff87db00da 0x1ec403b881f03b6)))) (q (q (q (w 0x30a036c0230082 0x1b47c887ff03da 0x100c01180410f62 0x2c0a036c69b03ae) (w 0x1ffc3ed869b025a 0x207c47e81db03c2 0x246403685910b1e 0x1b601180410f62)) (q (w 0x1ffc40f85910ed1 0x7e40f981e70fb6 0x1ec4011806d1182 0x246446d81d70082) (w 0x94412a832c8047 0xf241858d7c8083 0x14d4262406d852e 0xeac3308a6d01de))) (q (q (w 0xbca03bc3410bca 0x30a451240c19f4a 0x2be44ce86a48187 0x15a421384230ce6) (w 0x34e28a8b76818b 0x370207bc30513f2 0x16e207cc2550cea 0x1a72082c3a90546)) (q (w 0x9543128d250bc6 0x12c436d41158682 0x1cfa096c2e305ca 0x9c2097c4f709f2) (w 0x1f3a09dc2f71596 0x14f209ec7f503e2 0x2c920c4c5391be6 0xa8c60e8cad0b72)))))))) (q (q (q (q (q (q (w 0xda45cf41938542 0x2ccc28b8962832b 0x5a60b488c4832f 0x4a62018129080d) (w 0x32a0d0c9ef0d55 0x219423641a38086 0x5020d2c01102f6 0x9fc4d141a7807a)) (q (w 0x766151862d05e6 0x35ea10ac11d0aad 0x2aac2a14271854e 0x1a044b9427d8a7e) (w 0x88411287c51cb6 0x89616682d5080e 0xc220b9c1730195 0x278409142f783ce))) (q (q (w 0x108c2238190860f 0xce41a28ee90bc2 0xc263168dcc8323 0x5a2170c1bd05c1) (w 0x6e43ef882303c6 0x44608881908373 0x24fa0c8cc290245 0xa9c2c2432b865e)) (q (w 0xcbe00e8122865b 0x566004817d02b1 0x1eea19fca55092d 0x4de4648829026e) (w 0xb9e1738267077d 0xd7e34b8d1d14e2 0xa340d180810b6d 0x106c210834300fe)))) (q (q (q (w 0x147409188cf0456 0x49c33583cb1c0a 0x9fc77486a70d46 0x21e41af82510506) (w 0x2edc09481d70382 0x741be810104ba 0x1a5c68e8a2705ce 0x20d203fc47b06f6)) (q (w 0x28bc29b8853003e 0xb9c03f83cd0347 0x3474513837d176e 0x1fe23d869706f6) (w 0x11ec5db81a306f9 0x21e40288a168347 0x1fc17381a3079a 0x14623d837b144e))) (q (q (w 0x172c2e28b4f0099 0x289c4ab825304b2 0x13603f847b00a2 0x296432c85291711) (w 0x1fe188892080a3 0xbc42a0899f0559 0x1b0c18882671c46 0x1a8422085408347)) (q (w 0xf6c1df831104ce 0x94e2e483df0d6e 0x164c41888551269 0xc5c6dd42598b2e) (w 0x3ad47448e451482 0x68a1afce211366 0x38841af857d04a6 0x33a21afc9b3009a))))) (q (q (q (q (w 0x1fb439883f31322 0x165441881df1246 0x1f0c18b8b7b126a 0x24d42c9890f0952) (w 0x203c41e83d88707 0x24d42c9890f0706 0x140458e82588707 0x1fb4254890f1246)) (q (w 0x75c10d82170f86 0x22e41c1854907b2 0x9661af8979009a 0xe0c2a481311245) (w 0x13445c835f12f2 0x1a0c4ba43a383ae 0x328c3ae84bb0cc6 0x248c28082a90376))) (q (q (w 0xe8c41885970416 0xeec1c185490f86 0x13445c8259101e 0x82e0eb835f12f2) (w 0x374266864f0e2d 0xeec2a481bb180a 0x884194850101bb 0xdbc0eb820b041e)) (q (w 0x25e41c18259101e 0x6ee02688b906be 0x248a105c9af0ea5 0x100c4fb893709d6) (w 0xca419a820b096e 0x22e44bc85491062 0x394c4fb420b809a 0x82c280811b0806)))) (q (q (q (w 0x374583420b809a 0xeec1b7820b19d2 0x22e4407815312f2 0xc5c67640dd809a) (w 0x77c3e188310417 0x203c0dd80dd03ea 0x22e44bc838304b2 0x15d206ec35f009a)) (q (w 0xc5c1b0837d0236 0x75c201840713ee 0x160c105861a8377 0x70c56441bb8376) (w 0xc2c36184070802 0x75c32b81ba8387 0x3764d980dc8377 0x2a1411585f30449))) (q (q (w 0x101c1ee85930142 0x6ec56483b10386 0x1b0c200804d1c42 0x1ac44ea41df8616) (w 0x1d043478bf68417 0xf0c5cf86630416 0xec41ee86f30f26 0x100416382f11c42)) (q (w 0x3740ef830b0d86 0x204427d883283bf 0x1b0c264420b9176 0xb540e1830b09f6) (w 0x8963618ac90102 0x205c4528353036d 0x2041858407044a 0x8960e186c31592)))))) (q (q (q (q (q (w 0x41c3e382211c95 0x1fc40da81b70e92 0x2041858407044a 0xf740e186c31592) (w 0x50444d86a6844b 0x3014071837709ea 0x16e4331866b0272 0x190c5438b9f0b3e)) (q (w 0x2842488a850456 0x20410582250b26 0xb5456481bb05e2 0x131c0e183b1058e) (w 0x100471083dd080e 0x93c12a804d0d86 0x2fc06e81df0616 0xcf4732838881c7))) (q (q (w 0x5061be86ed06ca 0x1efa06ec0dd017d 0xc6418b80bf0b26 0x1ec409887a08377) (w 0x70e25a83330f66 0x247c25d85490ea5 0x21fc498882d12de 0x310a0e1cda10386)) (q (w 0x1340e18b9b19be 0x70408080bf05b6 0x75c0a083170632 0x820ddc0dd0376) (w 0x6ec64986750266 0x860a083fd01ba 0x147426c893706e5 0x2e7c35285d90266)))) (q (q (q (w 0x25c0a089631cfa 0x86010840106d2 0x25c1b48b9f01b9 0xb6c01086410806) (w 0x50653e83be8043 0x258c0ddc02101c6 0x85c09141c39c32 0x131c1bf81cb0032)) (q (w 0x68c03f825307de 0x3ad4188826714ea 0x840e180dd0376 0x8602686c301c6) (w 0x21e403fc01f017d 0x389a071c02101bb 0x1dca0d1c27f0dc6 0x208c49383f313de))) (q (q (w 0x22ac3ef89151006 0x70e164861c8377 0x249a0efc1071229 0x3564537420b9216) (w 0x53c4998be8844b 0x20a4115c75112fa 0x307a129c68f0e56 0xd7435982c309ae)) (q (w 0x1e440c6818b1132 0x251c0a7822b0dd2 0xfe413d88591052 0x1a3c34583c51662) (w 0x94c46485510d0a 0x24a47e3414f8d1e 0x2c945f58f8a8457 0x9b44344253868a))))) (q (q (q (w 0x16e44d18cb5081a 0x219a12cc721068a 0x3aa43dd82810336 0x20c60e8ecd18ae) (w 0x1c84347840d1052 0x96443c8081082e 0x21a4206419b8102 0x1c8412987211d9a)) (q (w 0x21e42db882884b3 0x9741be81930202 0x96457e828d183a 0x1c541a282530336) (w 0x53c28f868f0e42 0x122c10e822a8337 0x19b432f8c428457 0x145c3534259867a))) (q (w 0x1a3c0cd88b08503 0xaa618b84068337 0x178404642c3844e 0x101c70c831908be) (w 0x653 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,47688366808428672603897123629693132814),(1,297137347494770285183347638311),(3,12886425686),(6,1026919682631073927),(9,1026919682631073931),(11,1026919682631073939),(13,657604719695413264),(14,123160269013145),(15,106115153797167),(16,1008928925030998191),(17,704545),(25,13356163207),(27,981886983952621703),(32,1080969475833340078),(33,7822338328240803946633),(34,534850550014494001255939178630),(36,8265145753304180457519),(37,869297544165040273),(38,1008928925031030967),(39,20771479611373918284407259527203119136),(40,1099011914909606109),(41,8191340757661487718547),(42,113257281798241),(45,111611974123661),(53,131951059804239),(54,8781523983528879317165),(57,5050884557557899726109563908374667),(58,9335147005211651268781),(59,1094498969231777973),(61,123315045737123898500702274),(62,869297544030838929),(63,123158255820847),(68,14508844018487257410519057),(69,477895635952250359182753275929),(70,136905507012789),(75,103916131229862),(88,1917034),(91,1008893188151312417),(92,71939794188743398680805580),(95,1835104),(96,8781469930986696687784),(97,76473745663674070125265049),(98,626472924366137526271526691010),(105,1013431975439179921),(107,80273610948695),(108,106114214764689),(109,52174511276858908223245567086349860904),(110,123158255820974),(112,544757697290793403921059741836),(113,123160269168823),(120,134704335896755),(121,1089975026156232870),(122,703177750965524787600633831443),(123,76472970819354881825120401),(124,9335174029561348718773),(125,66196326490284852335755398),(129,75264524470952838343073969),(130,1022420482056929455),(132,8855301930079440609313),(134,1085496717779247249),(136,623997044361407767617895555249),(137,75264524673627466696622253),(138,8966203118737228734638),(146,9187577560622870315190),(147,869298094457897134),(148,9298280515572252205216),(150,747788327911460538984306098190),(151,123314123386405015691821122),(152,29319845736439718850330655),(154,977373488317800582),(155,58034269161203918065491990),(156,8966135553197677625497),(157,8781469930436605100166),(158,6715317487941540298785),(159,1085473624679514269),(160,1121496924610199720),(164,182),(165,1067478468093370536),(167,58034269075629479643316253),(168,9335174031210079281335),(170,11585037196439035723823),(171,465519862336850895076083253388),(172,549711876443393898884088610955),(174,68009641239055374371422353),(180,8265006119717513207839),(185,70426422931092962672738438),(191,837756402579759239),(193,557138910998504083376164716682),(194,873798942822842502),(196,549711876443407409131537268882),(200,5050884557558932928429125058838662),(201,8965959893570219761815),(202,1121528261295644839),(203,123708950970521),(205,58034269075629479643529248),(208,10588994080701652656157),(209,626472924365948355293752991913),(210,70730351788226114403811475),(211,7969898747490334834823),(220,1008911880251703329),(221,37222805907832693445564009224830599200),(222,1080969473349263407),(225,626472924366119497577352454191),(236,1058448728514699406),(239,1008859095169703959),(261,38884462676249622268006569637300264992),(262,824246153117777944),(266,824242854582894678),(274,4178567610927758892747803649630230),(277,75264044999732006313238673),(278,8412719699296049758367),(279,16644964464),(282,7600761203479598972961),(283,8966099502407942750342),(284,100617260769454),(285,194621209362531),(286,873790146729820294),(287,873792345753075846),(288,873796743799586950),(289,124804368777350),(290,864778000343506977),(291,14905419600110310195234),(292,873791246241448070),(293,873793445264703622),(294,873797843311214726),(297,1094498968896233655),(300,9187573047676252905653),(301,107214464712872),(303,12550856870),(304,9298240005718076661856),(305,1103514962096447634),(306,10847144912192706764806),(311,824258249557917830),(312,1058449279075737739),(313,1597527),(314,711654513233231905),(315,8966099507358228168842),(316,106115422748829),(318,623989487837070846992120512666),(320,136904768757913),(328,12215058456),(329,8080601748622762098766),(334,136355548766287),(340,106114617442449),(341,71032730835103358228185226),(342,1053944578930204810),(343,1053944579064422538),(344,123157516910679),(346,864776900026572833),(348,1414190210337841178),(349,71939720181063231424790694),(350,25942769225122153478127861994331950864809295323162),(352,86441406191734919298015257),(353,123708011569297),(356,1139547611231813799),(357,9335133471322622247056),(363,623980117333627604528285425809),(366,6752197464743073595422),(368,747788326878469900157426458666),(371,68915893003520062222860455),(379,34155069282443883503075345),(386,1013431976714248337),(387,75264635295515424098238598),(388,1058470170803527855),(400,75264524673627466696597649),(404,75264598289456529059086438),(405,1080987066072694873),(406,4908927502814793152104575720980619),(407,67708073929989314959261830),(408,1080969475564880016),(411,11289920813158069854226),(413,100617461899411),(415,932356186963034246),(417,102816619511955),(421,1914091971288039472),(422,9335142493365619548306),(423,8929061901823508857000),(427,1572928),(428,128105655492777),(429,9335174031210951860392),(430,114859759342597481028821024),(437,5050874645272282973066992739827852),(438,9002857884217955819673),(440,1094503366942670994),(441,242),(442,37782510941182860168790047),(444,1134990677303369817),(450,810746350761476216),(451,1080987069697228864),(453,601705961633844372822887211146),(454,54408192786748712834834463),(455,13087719511),(462,1292565532004139034),(463,2064508),(464,106114483200145),(467,16644177936),(473,684603224963620951),(474,12885614656),(478,981871590655615111),(480,8191286701821508427915),(496,41875611087041695966602178139214209178),(497,76473745663672971955609752),(498,7158160953350030549130),(501,1135012671898730652),(502,132507124605101),(505,86441406101644783734988825),(506,15973605535),(509,9335174026262142591128),(511,5903665252851260743816),(516,80273610948675),(517,12175328513094859710474),(518,1277980),(519,1139516820207960209),(524,23878019120503932116525078),(527,1058466322848465038),(530,136904567423128),(533,8966144560396730990760),(537,86744227978485430709772319),(539,837753100084912186),(540,13826064583),(541,8781650092016033923266),(544,16376553667),(545,15637995654),(553,6494033124652764766350),(554,1008893187613794337),(555,702645111263797276),(559,869293696008708198),(560,9298212957725321977899),(561,123709823377553),(563,1058467972115587211),(564,986376289995858059),(565,981897982156300426),(566,70730351788228314701971594),(567,1053962173263995018),(568,100617260695599),(569,58639654547857849170731153),(571,7637672708777528352904),(572,3579078226246335963158),(573,12550856883),(578,12550856854),(582,9298280542513843822759),(586,9187564039927309738191),(587,113813011087502),(588,8191178615430451437703),(589,1071977121730609294),(590,76171219020329538498928782),(591,71939277553795349765021835),(593,716158662683549838),(598,8633945524040772264110),(599,8265069192108703334433),(600,594281947880267333963476230187),(601,60754426100887966954143883),(604,2434178864865136788155144104992786),(607,1121528812259319953),(610,119860996235410),(613,11678310537),(615,1121529364297031849),(616,1139547611097399503),(617,71335294344913888814252206),(621,98968060395688),(624,1026919682631073959),(625,195),(626,134156727959762),(627,4868357726708106529163214493966366),(628,1026919682966642856),(637,10551803340134145040398),(640,136354475475033),(641,9335151511563211866289),(642,9335174031210079535255),(643,999886538987937931),(644,8855504605810728960144),(645,58337017233059922631131160),(647,76169411027718040785748122),(653,130856582242509),(657,12765561280206010277919),(658,8458309560302092485235685579808797),(662,73450656261288018413158559),(663,7600896314770914394139),(667,103366643605651),(675,12886425664),(677,76473524289237686672859340),(682,594267439737468380210417491995),(684,76171514204273409065935028),(687,68916963058801972490772619),(697,9335174031211086225629),(699,837755300987322429),(703,616563056637867653262143127709),(705,702645114417979425),(707,1094477526070509718),(719,9298280542513843830951),(729,1013406134097330321),(730,12214992912),(732,1917155),(733,14966972446),(734,8892402600856377434251),(735,139104932995265),(736,1058442681200550027),(737,8855148803289835233310),(739,8892402621749917139120),(742,86441406047601588206510097),(744,932345738918355079),(747,13724918087124272185396),(750,8855247897882786537551),(752,131957033337000),(754,133605830926517),(756,1008911879848984609),(757,58034896418080613427060769),(758,67102135213101559642742929),(768,8855491099955487432747),(773,10551803339584254976022),(775,100617193595030),(777,76473561160204537420161218),(779,76473745663681218024734920),(781,711654513232846881),(783,1008893188419747873),(785,1135039063399170220),(794,1032515441575152628214060523546),(795,16980517057),(796,623994324130726197704858771626),(797,981870487519322139),(798,76171182131326297667141807),(799,132507124990121),(805,86445059002895919177580576),(808,12987070831177367224352),(809,5801145523940859948134735706013711),(811,869290946961080477),(818,8264843959342521901081),(819,1013397337668722827),(823,1080943082251624495),(827,106114214781073),(828,79172421337167),(829,1080963428250927248),(830,1053965467771609194),(831,9298276039463032750258),(835,2031798),(836,9335174022960654942376),(838,139104933011688),(842,1139544311555612853),(844,100066027823132),(845,1491030),(846,8633923006042299809964),(847,15033172055),(848,1089973376687399081),(852,1121520015226888345),(853,11585118260681968443421),(860,22199165606355624880498636547995224311164556165259),(862,1139544861982433421),(867,8191142586083274047633),(868,8781650098613438898315),(869,32340979549720044529565710),(870,79171347472463),(871,12282405043),(872,37783211944481459865616416),(873,15089887040847405711394),(874,1445717610041507888),(875,3514655),(876,3547451),(877,8855274904080005603375),(878,8855364976073895190575),(879,72846451619420630209118346),(880,106115422855328),(881,1139547611231813809),(882,1094477526070583465),(883,6899798441129537486876),(885,3416349),(886,1085473625216540847),(887,3547421),(888,873798944970449034),(892,1121529912374952103),(893,19647258394225192691089440),(894,55314223010125689078906904),(895,123709756276893),(896,3219763),(897,4612122915974116933661),(898,14942313105852063088706),(899,864777996719628321),(900,3350823),(901,139104596893867),(903,3481903),(905,58034269170230913495998497),(906,1491031),(908,80273610948709),(909,1094498968963309715),(911,3383611),(912,1982551),(915,8191178614880561479833),(916,8892389113150192607367),(919,29319808824921777947009053),(921,3547457),(922,711649014735487006),(923,1049461873043996824),(924,80273610948710),(925,1139547611231568050),(926,1085463728873414795),(927,15052993570294320398402),(930,37222846487516248237786056321920041104),(931,3481935),(932,837755298369495067),(933,139104060383445),(934,3449175),(936,3383643),(938,3514715),(940,19647258394216945615552526),(941,1080944184179867760),(944,132506923163821),(945,702641815480746012),(950,139102986346675),(951,133605830647955),(952,3481963),(954,8412692694742863511746),(955,1785946),(956,8892330563055696093323),(957,75263601827462591728287792),(958,1139544862318485724),(959,15791237168294584082458),(961,616566986015765833424005963970),(963,1053922586415644778),(964,16040878255),(965,75264044999738604926918859),(966,2170378777931900061016850704842769),(967,136355885326525),(969,3416445),(970,999912930152931467),(971,8191340770855560069259),(973,842270998598467723),(977,26296350451642499535708185),(978,589328374592813001318297878667),(979,5132053817007227000730447018033308),(983,777488611213829415970521333810),(990,702645114417717281),(992,73450877617735296687448270),(997,702640711069343769),(998,684627416971264024),(1000,5111783787106347402130975541002434),(1002,62568811067091976142807174),(1004,133603750527158),(1008,711654512695713825),(1009,1080950781651836958),(1011,15704965226),(1012,70425832635282603967086726),(1013,8855446041970726715471),(1017,1292566082363998234),(1024,12802864628353636720666),(1026,864778000343957537),(1029,1080977173152661568),(1030,37782879876059936313434141),(1033,11585118278274758623261),(1034,12215107614),(1043,309517351981630540618521722909),(1047,878307482668359705),(1051,309508888504624925452580159505),(1052,264943047090355745753244368913),(1053,67705232969259177191153689),(1055,864771402066083904),(1056,1418702609883955260),(1057,792354167111935778407026483232),(1058,1026919683100868776),(1059,8855491084563197567006),(1060,75264044999740252650741917),(1061,1121515067424448672),(1062,98967590600790),(1063,1008911880251736097),(1064,8892402596457726746766),(1065,1008886590141939808),(1067,1085489569880162446),(1069,8191340764260302307484),(1070,309519165923766780676683456544),(1071,73450656103665879947215002),(1072,8633918497494601515146),(1073,73449401725068867697614982),(1075,73449401725068868234485894),(1076,1022419930287661190),(1077,7158178969948368552070),(1078,1135006073687965820),(1079,1121530462668038296),(1081,1080959577744744497),(1082,119861331779739),(1083,8781492448434943303822),(1084,1425454),(1085,8965941876972485673080),(1086,9150593953745940783137),(1089,1094478076094898315),(1090,10588940040805330313248),(1091,601707171482019217629267410998),(1092,460561452940104994336547504170),(1093,1121530462735163553),(1094,72846562331399274070663338),(1096,5111707018198229858450936409882638),(1097,2434136757675242934504849286643736),(1099,711647911733485583),(1102,1121515066753458342),(1104,123709554942097),(1111,136903694917843),(1115,75264524628593670587252930),(1121,1121528260758757543),(1125,1085463729074946190),(1126,14508844018487257410486289),(1127,86871620378763),(1130,15973703887),(1137,8892118868581959327883),(1138,626471110534659224960098320523),(1141,1058448728715944075),(1143,96718677764131256539545629),(1146,8191345281055143190687),(1147,8781492448434943303819),(1148,842273747041968275),(1149,589328374371452072432843735179),(1153,8265145761001031032979),(1154,995415378242396298),(1156,589328374629706489465985630350),(1158,107212048482320),(1168,8228121655819296432297),(1172,15101321294),(1173,626472924513743009007202459842),(1175,8966099507358228242570),(1180,39548711528879769477441885372798861446),(1201,248),(1205,1179664),(1213,8264925050529462878257),(1214,3383583),(1216,8781713157805322133643),(1217,1026919682631098536),(1218,1292568831210160160),(1220,10551947470165694996502),(1226,131951059845217),(1227,1080950781651984414),(1232,999912928475046027),(1235,100617059246215),(1236,8781650092015765217415),(1239,12282380311),(1244,16644489303),(1245,11142315338119512449038),(1247,8965991420966902775942),(1249,282280554095039643588122443794),(1250,1139547611030003880),(1251,109962371203209),(1252,109413085282471),(1253,1062978716488294539),(1256,100065759387672),(1257,1139547611097555145),(1262,80273610948694),(1264,136905574064281),(1265,132504104542368),(1267,8892357563211104788625),(1269,129207314800782),(1270,3416379),(1273,1134987379708313724),(1277,8191345281055478882458),(1278,139103322202272),(1279,878304192523108507),(1280,64080595611984007657504902),(1281,122060556427459),(1282,1414228693312036890),(1283,16980418780),(1286,8781442908839042203787),(1288,16912924796),(1289,9335079443522806939842),(1291,16644833376),(1295,16644292638),(1296,123709622239385),(1298,139104933011672),(1299,106115422896301),(1300,133606032556210),(1301,16309330098),(1304,29319845722916825407553568),(1305,7084265876919165763648),(1306,8781708627814328426662),(1307,1062978718233223343),(1310,16242180192),(1311,7158160957197448724614),(1312,132504104698031),(1313,1139547611231699122),(1315,3416411),(1316,76473745654665222811222210),(1317,1139547611231748312),(1320,121508719665298),(1322,13423403142),(1324,133605831188693),(1326,2031845),(1327,1134992872366907451),(1328,837755299443515453),(1333,8781492448984833335435),(1334,133605831123122),(1335,14508844000472858901004302),(1336,95668787273862),(1340,837756402579324955),(1341,10551893420373096783894),(1342,2040037),(1343,102816619372691),(1344,1085498366644265136),(1345,3481969),(1346,1135030266030686301),(1347,1071985917487980717),(1352,130856783569091),(1353,86441406191725022686732313),(1358,132507124990001),(1359,8781474434036165386382),(1360,19647258394225192691040270),(1362,1711502556964683836),(1363,71939720181062681064751242),(1364,131956429406352),(1366,76169447916702588443394204),(1368,9298244486775166017692),(1370,932333094467453063),(1372,1071985919098216587),(1373,9335174031210079535316),(1380,1071960626908471438),(1381,1071952929991499918),(1384,23879015370781403396653070),(1386,122060489121946),(1389,999912930287149198),(1390,8412728729038447247554),(1391,7084252354570109820987),(1392,1026942225639629000),(1393,999912930287083655),(1396,16175055055),(1397,9187505493132019597506),(1398,1139547611231649980),(1399,136903694622889),(1401,999899733328912531),(1405,8191075032088930558091),(1406,1094477526070542490),(1414,9039899997201130422428),(1418,123708011577497),(1421,1008911880251637793),(1425,10551929440923711389721),(1426,1094498968359362743),(1430,139104597278893),(1433,123709555335328),(1434,986391685037965471),(1437,8855446014478036377647),(1440,134702725243050),(1441,10551803340134145040406),(1443,16912449623),(1444,1085498367852011693),(1447,1099011914909311159),(1448,986376289995956366),(1449,23878683284360327426474001),(1450,67405252305399181156139142),(1451,8966176068551893532811),(1452,106114214789265),(1454,97318457368710),(1455,139101174235293),(1456,123617277192009961460531234),(1458,106115422724249),(1461,15772401871),(1466,9664389136),(1470,1022417731398590602),(1475,100617260744872),(1476,1099011914909565140),(1477,133605830877331),(1478,1121529913046130869),(1479,1139547611231781084),(1481,71032804631083553853604034),(1482,131957033336999),(1483,100617260572807),(1485,1121529911972389045),(1487,136905574187175),(1488,16175161566),(1493,869297544366383261),(1495,123709823844559),(1496,1418702609883824188),(1499,12282380423),(1502,1053937981860438159),(1503,2312442300053332916468614301057042),(1506,981886983818403975),(1508,133602944999571),(1510,1139540462862344379),(1512,1292601820317450300),(1515,8781650092016101032075),(1517,19647258430245742634549270),(1522,8855306445777454497936),(1524,12765709898993713274909),(1525,14161469587),(1528,29319845722916825407553565),(1534,132504104468625),(1538,37783211944482009621430304),(1539,1080987069696950302),(1540,65289816489413132611166344),(1542,1139516821147566234),(1544,76473450479740094625972418),(1546,1058449279075721355),(1550,133603213631654),(1552,8412710713539151020189),(1553,16712106073),(1556,9187505488733100589209),(1557,136905372664009),(1559,11806479192865622130720),(1560,11806479192865622065184),(1561,139104932921525),(1567,309514329630174497402702397472),(1569,136905506881717),(1570,8966176069101918019757),(1572,626472924476854024459007885506),(1573,1094478076094898330),(1574,1121529911972421813),(1575,53199119357155448965939336),(1577,16175055023),(1578,106115422879917),(1579,1094477526070575272),(1580,932332544577454225),(1582,15101190319),(1583,71939757254709658328088714),(1585,9187564044322335940742),(1590,10551947470165627813902),(1594,10551929453568162258958),(1596,111230362982079015997546604),(1598,8966176086144348250251),(1599,1121529913046376658),(1600,133603213631638),(1603,1094477525197996179),(1605,8781650092015966339207),(1618,8191178615430451503246),(1619,8191286701821508370577),(1620,106115020071065),(1624,1080963975791517750),(1626,1058448728716075162),(1628,309517654212968340240143351840),(1630,123615100291544634567647238),(1632,8412728729037172129949),(1634,11806208973589042167833),(1639,133605831155925),(1640,8781442908838773792903),(1642,119861331779730),(1647,119861331779735),(1649,1099011912359174291),(1652,12987070831177165439005),(1653,1121529913046163637),(1654,106114684543121),(1655,846779546028318867),(1657,10551947455322220896270),(1660,8191178615430451511449),(1663,1080987066475610142),(1665,1121520013012050013),(1666,873796744135131270),(1669,71938244391981243870298246),(1670,1008928376214077536),(1674,309519165923789295375412863002),(1675,136904768397491),(1677,1058467972115447947),(1678,1876088),(1680,132504104689837),(1682,16175194339),(1683,8744666513181148037259),(1684,14631223386),(1685,1053944579064422543),(1687,96718677547955175890878481),(1689,130872971751863002314694698),(1693,14020088509751939129404),(1694,14564253830),(1695,8191075032089131860107),(1696,1121528814340243657),(1697,1121528814205788361),(1698,13825138766),(1700,837748703112060986),(1701,1687630),(1704,1966192),(1706,16106922063),(1707,711647911263723535),(1708,927828394320977935),(1711,8412584591307564245127),(1712,564559297937638673671957897362),(1713,579413066993516285054074077322),(1714,12482961466),(1715,986391134678106271),(1717,986376289995923603),(1718,71939498793112749145948328),(1720,131956764950625),(1730,864790096045736000),(1731,824256600088977543),(1736,7084391984856363483200),(1737,102816283992218),(1738,999886538719502471),(1739,121510666330258),(1740,71937949244090909535092874),(1742,1139539913509036205),(1745,9003105614084372316335),(1749,788217355763310608),(1750,4503205015900996322278172613755014),(1758,106115422920864),(1759,1139547611231781052),(1762,1139513522210095274),(1763,62568405207193859814269073),(1764,7195099482442733838508),(1765,6899802946929194852494),(1767,1032515441575152628765896966170),(1768,1080987065535692879),(1769,1080987069696835680),(1772,71937580309207235918176398),(1773,76170628670473784838586524),(1775,1004399485672153223),(1777,1523770),(1782,16443531443),(1783,1013431976446140561),(1784,139101174456496),(1789,1121528814339752105),(1790,136905574195369),(1791,1085498367650685097),(1792,136905372663977),(1793,10604044318),(1794,1294366),(1796,12765628834750780792858),(1797,10603913246),(1800,1121520013012099225),(1801,1085498364765012141),(1804,106114617516192),(1808,139101174358189),(1809,1071953480082833547),(1811,1089973376687440038),(1812,15772401839),(1816,1071984816164249742),(1821,123159866613912),(1823,15772377295),(1826,139101174407344),(1827,1134986279256858703),(1831,9187577552375861838018),(1832,79171683098703),(1837,132506990280879),(1838,12282093703),(1839,8191178615430451536019),(1841,58336611359628462129799198),(1843,7084252339176946802713),(1844,113259362263142),(1846,7121168378859754864656),(1847,68917073752785460169080992),(1848,15973703839),(1852,106115020087453),(1853,7158160955549053763722),(1854,136904768463029),(1855,1067448230181216398),(1856,133602945179814),(1858,71939498851661743459262606),(1861,1071977121730117771),(1865,1013430877135913114),(1870,132506990764208),(1875,123709823770784),(1876,1094477526070599854),(1877,124806650757288),(1878,8412557571359201657000),(1880,8412526040113757872262),(1881,106115422871725),(1884,8670843516337842946223),(1890,1090000867967975594),(1892,1094478076094898346),(1894,133603213631623),(1895,8412557571358731862166),(1896,8412557571358731853959),(1900,75263934283211826116313222),(1902,1657454962584387632),(1903,76171182144862937689759914),(1908,1135044011537268916),(1914,927840490828922958),(1917,16175186149),(1921,8633778846316015902747),(1922,8633913996085943459883),(1926,837756402310529047),(1928,225322920576877649162462814222),(1929,98967590600806),(1930,139101174407328),(1932,70727990267133884027461647),(1937,8191075032088930541703),(1938,11806425149670160719904),(1947,711652310853885985),(1950,1076485117055426698),(1954,5903674260600472584327),(1955,6457081089160232771719),(1963,100616455266439),(1970,8191142586633432547473),(1978,8781474434586323828871),(1982,8892402629446632841386),(1986,1121520016166224025),(1989,1094498968896159890),(1991,131951059714127),(1995,18136064199188363872485390),(1999,131957033476264),(2008,11584825526706189361181),(2018,75264044999740254328471712),(2019,75264044999740252650471581)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576238 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x87c20685770a49 0x144c57583290b4e 0x1a3c4a488e90e42 0x1544206432992c6) (w 0x101c1d8821f0d62 0x1a9422f86630802 0x1a3c39083291886 0x1ac2194c79312c6)) (q (w 0x3d43558be90972 0xe4c20685770aa2 0x1a14347868b0d26 0x1e4c52389ed0dd6) (w 0x3d60ad8b230de6 0x101c1d88a050471 0xca407a821f0806 0x1f9459186f313da))) (q (q (w 0x56c0a483930d52 0x258c34783751276 0x13cc218840a81eb 0x1cfc35784ff0bce) (w 0x149c2a6854f0bae 0x1e1400284bd0a46 0xacc36989c30e86 0x30bc6188cc504f6)) (q (w 0x291c3c9874d0e56 0x2c8c37986f512fa 0x1a143458693020e 0x224a002c3b902b6) (w 0x30bc61882b904f6 0x25f43c9872b0d5e 0x216434286930de6 0xace1dc868f128e)))) (q (q (q (w 0x198c15989af1311 0xe6c00287e513c2 0x239c42c814912c6 0xdd449d815b128e) (w 0x1a3c07a88c90772 0x1c0438e42b3866a 0x9ec1a88391066e 0x2c8c6178c310216)) (q (w 0x1c7c36b872b1312 0x1a2c34982b30e4a 0x3d4464815b0d0a 0x340c291410b8d1e) (w 0x262459184ef0fca 0xe6439286d70eaa 0xdd449d815b0216 0x3d446483b912c6))) (q (q (w 0x141cc410b8d1e 0x2c8c37989ed0736 0x103408582190fca 0x3d4464814f0772) (w 0x21640ad83751276 0x1a3c4a3882911ce 0x18ac6458b92800b 0x19c35c81d081eb)) (q (w 0x100c1e681288217 0x317401086c48253 0xdca159cd4b0c5e 0x3e7c35142b98cda) (w 0xaea194c89d06ca 0x247215dcd6d04ce 0x2592199c9251a76 0x163478777000a))))) (q (q (q (q (w 0xfbc19bc2c906e5 0x101c12780bf043e 0x9bc0938b5d170e 0xbc43c801f12c6) (w 0x21ec079426f86ee 0x83c191831d0806 0xd4e1bd869719da 0x101c07982cd10f5)) (q (w 0xdec34b8b590806 0xec40aa8d0c86bf 0x21ec51e43759156 0xdd42008323063a) (w 0x200c5a186f313da 0x89c10d8e6d1156 0x2f41a9835f03ae 0xcd4080801f0d2e))) (q (q (w 0x140a191c96306f6 0x2a9463c43778cd2 0xeec69987810f32 0x814401894504c2) (w 0x24f414a88cd1046 0x7c45587b5127e 0xe0e20082f903ae 0x6241dd85a70ef5)) (q (w 0x20b427388470fe2 0x6860d08b428713 0x1e7c40482951199 0xe260eb83890342) (w 0x29bc37b85cf0695 0x205c3048083036e 0x22d445888b30f52 0x20ca1a5c1d70712)))) (q (q (q (w 0xe2623087c5119a 0x169c66f817f13f5 0x3c435283071c9e 0x258c53e834b082a) (w 0x87c07483350202 0x84c1a5c3890426 0x389c5b583770706 0x40420082f90cf6)) (q (w 0x9bc191896306f6 0x6ca1c1c1d710f2 0x1b6c2aa84b1073a 0xcd4080834b0b86) (w 0xd2e109821f03ae 0x169c3c5817f0a7d 0x19a45128505060e 0x87c10985b90696))) (q (q (w 0x2dac074896314fa 0x7c1c180f3017e 0x21e4137832306f6 0x2514130884082ff) (w 0xdec19a801f06ea 0x2c2130cb6b0762 0x1e443578d510c12 0x228c7e3434b8e3e)) (q (w 0xe7c1a580b102aa 0x1a3433183ef04c2 0xb341438b6b0d46 0x2f941d880f3012e) (w 0xc8c0bf8403080e 0x29f4137837b066a 0x225a0bfc87912c6 0x20c3cf879d07e6)))))) (q (q (q (q (q (w 0x1c9438786d705ca 0x1b6c25883970e46 0x3c6409642618b86 0x3c0c415412d85be) (w 0x1c344f681550732 0x3c34537426f825a 0xc8e3d488170106 0x87c109826104de)) (q (w 0xe12130c1d7044e 0x101c13f834b859a 0x97434b83b104c2 0x17343ff4261866a) (w 0xdd63f8879f0f8e 0x1fbc41983f31249 0x1b5c1ba826f0776 0x84c191812d0e22))) (q (q (w 0xbe40eb8227043e 0x4b635484010806 0x21e4096836104c1 0xdf419a837f04ba) (w 0x4b60bf89630d52 0x247c3d8830304dd 0x1b5c32982e484c3 0xe5439187250e1e)) (q (w 0x9bc2e184b10aaa 0x2d7a130c27504c2 0xddc1a7426f843e 0x9841d8840104fe) (w 0xcd412e88790596 0x5fc1bf86a906fa 0x9864b1812d04de 0x2d642078f150709)))) (q (q (q (w 0x9fc5f24275844e 0x1b6c19142cb880e 0xb2c0eb821304c2 0x21e434b812d04ea) (w 0x1aa41bf825d06fa 0x4b65b5817f12c6 0xb241cb83bb1289 0xb7c386837313da)) (q (w 0x200c686825d052a 0xdfc165897b040a 0x258c0bf837d066a 0x7c096893f1156) (w 0x83c653420590f2 0xd2a102c17f040a 0x100c2038b5906c2 0xc741c242618d2e))) (q (q (w 0x77c0d0427584fe 0xcd41c283df128a 0x22ac411880306fa 0xc0e346837285bf) (w 0xb7c127828307de 0xdfc34b82750802 0x1f7c10d81d7040a 0x5fc1be82610442)) (q (w 0x21e400f812d12c6 0x5fc1be837f1186 0x77c3ef427592c6 0x1b5c27d8803042e) (w 0x20c53782e30e22 0xb2c3da897b03ae 0x24fc102882304ea 0xdfc12e812d1156))))) (q (q (q (q (w 0x4b643c801f02fe 0x389c37187af1221 0x27b438782e304ba 0x356427d86f30dee) (w 0x87c10987fd103a 0x2404452896303ae 0x21e409686dd003e 0x21241f7417f8566)) (q (w 0x3cc16682870d1a 0x5fc2018be50596 0x4b448088d714fa 0x258c1598879003e) (w 0x1fcc27d40f3866a 0x1ff440e852f1ab2 0x75c10f82130762 0x5fe45284070802))) (q (q (w 0xcd40bf867b01e5 0x21e4096801f1202 0x89440e40f38566 0xb2c0eb817f8426) (w 0xdf41bd810104ba 0x4b448086dd01e6 0x3ce1598879003e 0x89c20382610471)) (q (w 0x7c096890101e6 0x3ce4b182b310f2 0x4b61ef831d0801 0x75c48086dd02fd) (w 0x77e1098ed882ff 0xb2c200821f07dd 0x93c128826704fe 0xcd408081a0840b)))) (q (q (q (w 0xd3a112c37b06fe 0x111c5ca426186b6 0xcf4621808d06f6 0x9d604b8402811b) (w 0xdd2165cae901e5 0x27244d442df89f6 0xb7c786431d94e2 0x5340444323836e)) (q (w 0xd2e31b80f28113 0x101c081831f1de9 0x2e1a1adc9e30806 0x1bcc4f687af066a) (w 0x2ac440e8d5909f6 0x89c10f82130ffa 0x24444b1835b03ae 0x229443c80f30696))) (q (q (w 0x7c480434b8596 0x314c43c82cb0696 0x24a407140f381e6 0xce411c40f381e6) (w 0x3aa408842cb9c8a 0xdea088c401024e 0x49e759847b05ce 0x3cc4b18a7d01ba)) (q (w 0x49e53e812685cf 0x167a19cc47b01e5 0x2dac256869d079a 0x289c1be810102fe) (w 0x21e4494859b0672 0xb9c09482270566 0x3cc4b1825f04ba 0x39c5b588608673))))))) (q (q (q (q (q (q (w 0x4040ef817f119e 0x3b34513837d0df2 0x97c12e8339068a 0x4a435482270426) (w 0x24a4159887912c6 0x5fe07982e70b36 0x5fc159c6271a95 0x1b142d2804c85cf)) (q (w 0x97c09486f905ce 0xb9e079817f1a42 0xf1c2008a410471 0x3b4417384cf1d62) (w 0x29f412f8d2108f6 0x3ce4b1817f01e6 0x2ad20bfc2b30d89 0x1eac58d81fb041a))) (q (q (w 0x14da159c1d70012 0x28a2173c8f9058e 0x105459243399d56 0x14dc1a5c23f0486) (w 0x3cf4592435b9d92 0x4447c80eb05ce 0x13f438142e79902 0x1eac3ce87c50f3e)) (q (w 0x3b3414943758f6a 0x6cc379863511fe 0x1ff4488881d03ba 0x143c0a383b1117e) (w 0x9541ea834507a6 0x18bc5c3429381e6 0xd1412781010526 0x5e409082368527)))) (q (q (q (w 0xf4c287829302ea 0xd14079825507aa 0x368c538429385ce 0x9441b480970882) (w 0x23ac02f810a86ef 0x2bf41a58afd068a 0x5d40bc82368217 0x3cc09083770216)) (q (w 0x320414982e7068a 0x10540c2410b8d8a 0xb9c1218b25046f 0x307416489628707) (w 0x3cc1c1816b07e2 0xddc0bf8c810526 0x512164c3450d8a 0x2c34528856f0322))) (q (q (w 0x30740ac84cb0f1e 0x172c09186b91f16 0xa842dc86310cb6 0xd2c033801516ae) (w 0xb9c07982c915fa 0x42c0bf8c810526 0x3b341a286c506ee 0x220c766835a8217)) (q (w 0x42e1b98c810216 0x2e1a0accc29034d 0x176c6ff417f8bbe 0x2ac0ea41a78c52) (w 0xa4e135825e83ab 0x3a4c29f8595065d 0x52e2e4814a8593 0x1eaa197c3391305))))) (q (q (q (q (w 0x1f843fc881903b6 0x14e2ca805283b7 0x16f216ec11d05b9 0x164c3bc43398c52) (w 0xe0e0ba86e686ef 0x23d21c4c6690cb1 0x18a408a43918b2a 0xe56213854a822b)) (q (w 0x1e5a1cbc62f093d 0x57c2f6439d8b26 0xefe37e820c8747 0x1b221e1c29911c5) (w 0x18947be43d98b26 0x57610e815c87b7 0x7521adc88306b5 0x10a430941d58b2e))) (q (q (w 0xfce2a8882687bb 0xd7a0cbc223032d 0x2a4421d435f8252 0x18a4446440b97ae) (w 0x104612d8908881f 0x23ea213c415116d 0x106c0ac442982ea 0x10c631387d082b3)) (q (w 0x3d2196cc150659 0x34f459940f5801e 0x165c10881d30062 0x34f221dc09f092e) (w 0x165c233445f8062 0xf7620e83dc88cf 0x56220ec0a30851 0xc4449c4159823a)))) (q (q (q (w 0x9c6138832c8853 0x6d207ac58f01e9 0x20e04182ff130a 0x2332196c2190dfd) (w 0x11fc23742ff85fe 0x12b62b283bc893f 0x12c61ea83d11d55 0x3fa25cc17d0f35)) (q (w 0x12c435f40ff831e 0x9440d18962831f 0x5060a089628347 0x12c62038f150346) (w 0xf7415682ef0c61 0x393c0048e5d0d8a 0x19a422083071116 0xdec1bf8e2701d2))) (q (q (w 0x1a5c68e80f30916 0x10041ef8e450426 0x4cc39b43dd92c6 0x28943468ccf06fe) (w 0x50435082670b72 0x12ee4b18e211c52 0xf8c2f8886f171d 0x389c33486c50c62)) (q (w 0x12f64b180f30916 0x389c20085091b7d 0x93c1ef8e21025a 0x4b64b1825f04aa) (w 0x50451281330979 0x4b4258837f1c4e 0x9d2096c96304be 0x101c1668141032a)))))) (q (q (q (q (q (w 0x19e2099c9630806 0x3e3c07981958d1e 0x3cc0998d5116b2 0x259411288288267) (w 0x624448868f100e 0x3a414386a301e2 0xdec1bf8401066a 0x944127820507de)) (q (w 0x87c113821303ae 0x4cc2d285a712c6 0x25940d08828840b 0x22443478225900e) (w 0xd942ac83470312 0x2e1c351833501e2 0xb6c6ac82050bc2 0x84c0eb80f30916))) (q (q (w 0x258c289821f044e 0x81609985a50b4e 0x1ffc49281a1103d 0xcca1efc2250d1e) (w 0x182c37987931c52 0x1f6c492881f0776 0x6545cf86630ffe 0x21e41ef833506f6)) (q (w 0x84c0eb86a9040a 0x258c079821f044e 0x22420cac1330b4a 0x2163d8881f010a) (w 0x41c102c68f0fc9 0x19540c480851c16 0xcd42468b9f068e 0x654080837d06fe)))) (q (q (q (w 0x258c35485a70b4a 0x87c113821303ae 0x2ab2042c0f30266 0x8920c4c24f050e) (w 0x192a0cac7e5020e 0xec4347896517a2 0x84c0eb89630d52 0x10cc0ca4225843e)) (q (w 0x398c2458d5905be 0xcd46f68603089e 0xc2c43c863102fe 0x89420082c505a2) (w 0x6242f081410d8a 0x75c354859b011a 0x198c079848b0426 0x15144b186a70d4a))) (q (q (w 0x4cc113821f0b52 0x16340024085810a 0x84c0eb8721010a 0x12ac07940858266) (w 0x4cc11380850f62 0x4cc11380f31a92 0xf1c0a040859aa2 0x4420c4cc550802)) (q (w 0x49e0428963024e 0x16940ef82e70d89 0x167c14186a706fa 0xf1c0c48ed108f6) (w 0x97c09383fd0792 0x1a5c68e8133010a 0xcdc1ee408592c6 0x258c04284071be2))))) (q (q (q (q (w 0x504710834e824f 0x258c37181a3138a 0x2d7425686c08267 0x13a471082d1181a) (w 0x9fc10986750282 0x97c09483cd173e 0x1a5c68e81270266 0x2164b1808504de)) (q (w 0x38c43c81c30259 0x12ec4b18e45010a 0x101c7228df101c6 0x4b60998127810a) (w 0x3b1413885311209 0x3b241688bcd0c62 0xb2c2748141181a 0x13413f86c505da))) (q (q (w 0x49c096825f079a 0x1a5c68e80f30916 0x372093c08512c6 0x8471440dd810a) (w 0xca2096c0dd010a 0x37409385590d42 0x4ce4b1825f06f6 0x4b46af8d630801)) (q (w 0x97c34b8d1d1cba 0x258c06e8133011a 0x4b61858dc8811b 0xdfc074808d0fd5) (w 0x23604280f306f6 0x9b40798b8b0fd5 0x37404285b9011a 0x3740108e2906e6)))) (q (q (q (w 0x1ac0794021810a 0x3cc24580851ba6 0x1bcc31a892680d7 0x2d5c53d814702fa) (w 0x1b1464086310202 0x39b4401859f08f6 0x7c12883b1128a 0x122c43c8a710222)) (q (w 0x84004812701e6 0x214026825f017a 0x258c094820f0436 0xc5c0c4404d80d6) (w 0x1ac12f804d04ce 0x1a9c09a80ca809b 0xda40a0807102e6 0x24c0048b9f04ce))) (q (q (w 0x101c11084010042 0x1c60358963062e 0x25c177829907dd 0x1004203821b00e2) (w 0x8409383170126 0x200a038c04d00d6 0x40410d8e6d0342 0xdfc1af8353066a)) (q (w 0x22ac05e896306f6 0x94412782d6811b 0x25140468a7116ba 0x1340388879003e) (w 0x24093808500d6 0xda43d2404d8042 0x2d7417682eb04fe 0x2434b8d1d173e)))))))) (q (q (q (q (q (q (q (w 0x21e400f8dd080d7 0xdec1af82751ac2 0x75c201840700d6 0x1a5c68e80f3009a) (w 0x4400a808512c6 0xc9443d401f8042 0x7c4b18697063e 0x7c0718ba08043)) (q (w 0x1ae5c68372809b 0x1364b1804d0b72 0x134038ce130281 0xc6452086291bf6) (w 0x258c00f807f10f2 0x18a43768070809b 0x1c600f83191482 0x44038812306f9))) (q (q (w 0x101c10984290166 0x122c31483190586 0x134354801f01e6 0x2ff2038c9631cba) (w 0x40c0a0407f844e 0x100c4f18407059a 0x8e2042c01f12c6 0xdca046c01f0632)) (q (w 0x232a010c08d0042 0x1004163801f00e2 0xc8c701408d8042 0x1d241cc40dd8c96) (w 0x65445840e3914e 0x27b470280e30d1e 0x122c6ac80dd0de6 0x3cc1f7808d10f2)))) (q (q (q (w 0x75c03f86a90b7e 0x1340428213043e 0xd8419a83b1003e 0x11ec4b180210802) (w 0xfbc173864480ff 0x1a9c73e8ee903be 0x21410f801f0b7e 0xbc0108401009a)) (q (w 0x258c03f837d06f6 0x445d082ac81bb 0xda4179888b060e 0x6240a0862900e2) (w 0x7c06e85db18c6 0x100402680850426 0xdf41bd802f0042 0x2e1a00fc96300fe))) (q (q (w 0x1fc00f824f011a 0x1f940838136803f 0x12243e0842c8043 0x113c228892d1842) (w 0x992017c90711d2 0x1b2c24782fd086a 0x1c8c3a3870f1376 0x80c1c5404d82aa)) (q (w 0x21c41487bb0a0e 0x1d9c384804d011e 0x1dc401785ef0476 0x241c0aa82950e46) (w 0x1a3c46488e91162 0x7c1b780070162 0x315c43c83eb0c92 0xb4c1d88257003e))))) (q (q (q (q (w 0x93c5c3833505aa 0x189c31286c30bb2 0xb34323837307da 0x34945c4402f85aa) (w 0x1d2c2ec85c71426 0x28943468b8f0882 0xbc1ea834f0cd2 0xb3412b824f04aa)) (q (w 0x14458402f85aa 0x396c017404d8d1e 0x1f7a017c2cd05aa 0x2e2038c61b0cca) (w 0x3b7c179407f8c46 0xc5449040859572 0x23610b8656810f 0x17f206ec3d710c5))) (q (q (w 0x38e36184870902 0x21636180850555 0x2112074c01d016d 0x290c5768b8f05aa) (w 0x40e43e88d081e7 0x6ba088c0cb1551 0x2aa2093c0fd0462 0x195c0744129861a)) (q (w 0x72074c1d70742 0x2e3a099c6c30182 0x6ca09acaed05aa 0x1702095c3f70256) (w 0x1b0c6684141861a 0x17dc20741558626 0x5ce3618e9d0c8a 0x22ea0c4c6c30c7d)))) (q (q (q (w 0x65652f87f7078a 0x187a0d1c2030931 0x32e20d7c0b71952 0x52c30241b38772) (w 0x34fc41f41c38bfa 0x165c2458e5f1466 0x10ec7378b3283bf 0x2e2101c5971bb6)) (q (w 0x1b0c2d885fd08fa 0x11942af40b98b5e 0x75c15981de841f 0x1eac0fa87f91636) (w 0x269c0c241df918a 0x7c34d42138676 0x7cc3da4007800e 0x7ce15a8803118a))) (q (q (w 0x86e30a8a871b7d 0x87e0eb8e191635 0x4963368b8d0249 0x50a112c3510da5) (w 0x56408e803d01fe 0x4640548034807b 0x3bc076873a806b 0x11043ba865c81db)) (q (w 0x280207fc6710eda 0x3aac00b825b14da 0x3fc0098845001a 0x1ee03d85a081ff) (w 0xdca113c43d0579 0xe4627423999d6 0x3e1440240398132 0x28944b1409983ae)))))) (q (q (q (q (q (w 0x95e2d1823b86e6 0x16e212dc68f000d 0x9962208b891256 0x992137ca2506e5) (w 0x95c503858d0cd2 0x258c137850d06e6 0x33cc63a87f484af 0x9c623d83a884cb)) (q (w 0xfe41fb82270b41 0x25f4375872b0eba 0x2efa113c3b70de6 0xfe415b80d506aa) (w 0x1ccc0c6818b07ee 0x7c2da40d58dde 0x7cc4f0879c8317 0x1edc1b780d503de))) (q (q (w 0xe9c2da87ab030e 0x204c35886630c9a 0x1d5c3a886d90f22 0x15441f981531c12) (w 0x3560c587ab078a 0xf9a0a9c1ef1005 0x1a5409a8aed02a2 0x6365d8839a8317)) (q (w 0x2b7213ac9bf1969 0x2bac43742ad81a6 0x30e33480c3144a 0x257424e885d12bd) (w 0x10c2159c96513d6 0x158c2b085651c7e 0x217471f895c856b 0x16bc0eb82b512be)))) (q (q (q (w 0x158c575858d0a8a 0x25941e2894911d2 0xade2b388070aca 0x1f9441482c11235) (w 0x12ac3dd82230422 0x75c477872b12fa 0x201c4b2858d0b5e 0x15944a488e915d6)) (q (w 0x158c15b89070ace 0x88c615895e8447 0x23a42b18add15d6 0x33444df42239292) (w 0x3f41b381aa856f 0x2d420d5c01100de 0xaf60b285951e46 0xd32161c01f06ad))) (q (q (w 0xb2e12f837b10de 0x7c0eb85d10371 0x75609081d485a3 0x201a169cae306fd) (w 0xb4a16ac965078a 0x3dd216bc4970062 0x174458d42df8c5e 0xb4a175c01f03ae)) (q (w 0xdca014c2d70052 0x8442e842d79d9a 0xc1e00e831c85db 0xb5c6cc8a7d0019) (w 0x18bc056826d0012 0x65451881ba8617 0x12d4195431d950a 0xdd40ca831d0376))))) (q (q (q (q (w 0x16c24b431f800e 0xfa401b831f02ae 0x1a341188335083e 0x2a7c73d837b0066) (w 0xc2c14383150d42 0x2c161800f003e 0x2416b8aa71b32 0x2b413682f505f2)) (q (w 0xdea0abc2d10c5e 0xc2e13681571a2e 0x9b41288f9f1139 0x21444378744863f) (w 0xd9404b801f063e 0x107c01b837b06c6 0x9b43178aa70066 0x3c0ab8e7b015a))) (q (q (w 0xc7e16b80090016 0x13f421b81a10f91 0xc740dd837908ae 0xb0c185831f032a) (w 0xb4417a82f9000e 0x404005800f1cf6 0x107c1bd833506fe 0x18bc16b8aa70066)) (q (w 0xb2c056800904da 0x55c1bd833d06ca 0x9b47ab826d0016 0x686026800682af) (w 0x190c4f38b1b0099 0x6640a141bb800e 0x10b42c5844b02b2 0x5660078c29023a)))) (q (q (q (w 0x3d5c1358157060d 0xfac10085d08333 0x7c19882d90342 0xabe16b8009055e) (w 0xb5c1578d950341 0x120423f8459003a 0x75c06482ea855f 0x9c0158481055e)) (q (w 0x29f427080290c56 0x189c5cf836504c2 0x9ac0cc811d06fa 0x55c00e82d71eae) (w 0xf40ac853c804f 0x30a4216846f0d4e 0x167c3358029004e 0x2e7c078836504c2))) (q (q (w 0x18ac313837d14fa 0x747ab826b0332 0x24005800f023a 0x2592013c15705ae) (w 0x251c49d88b1009e 0x3544058868f11ce 0x2a0c76e402b800e 0x151437b85d50d76)) (q (w 0x4c44c486690d1a 0x6c43908777000a 0x1a340628736807b 0x27ac01540c5944a) (w 0xc044a4803d018a 0x1c84161800f0c66 0x55c43c80270d1e 0xb5c00381070b36))))))) (q (q (q (q (q (q (w 0x86423e8588807b 0x31fc16985af0b52 0x37b407882630712 0x4744f08517172e) (w 0x132062c58f0016 0x1c2c785af03ae 0x16b40eb81a082b3 0xa40ac851315c2)) (q (w 0xa633485cb0b1e 0x131401480f509c9 0x2e4c27240f58016 0x2c26280290a26) (w 0x15ec0264159801e 0x16bc2d481d70452 0x7c07a809b02b2 0x13600380c50b1e))) (q (q (w 0xa4026850d0d49 0x752014c37314fa 0x2401485d10306 0x1e2c16940298016) (w 0xb5c01481210b1e 0x1343478948809b 0x21ca026c2d7000e 0x2eba062c2f905be)) (q (w 0x1e3445840f5856a 0x1eec5308c5d10f2 0x314347840d0162 0x38fc0a3804d01ea) (w 0x17440ea82ed040e 0x1c161800f0156 0x1f92026c2d70052 0x224083840d065a)))) (q (q (q (w 0x22634781e705fe 0xc141158a611111 0xc0411180890f76 0x252462e8879052a) (w 0x38146a880b11162 0x134003858f0d1e 0xa471f800f0586 0x1584218404d85ae)) (q (w 0x12545d784d10a36 0xa402686270e52 0x2352014c00f05ae 0x189c1fa404d8c4e) (w 0x3bec24f81ba8113 0x19ac611831c8157 0xbe4167842d06d6 0x43474e8d430462))) (q (q (w 0x3c055845b0c22 0xb0c3138efb003e 0x9c16880090016 0x13404480370052) (w 0x2edc19e833505ae 0x18646df4037805e 0xcf4006802f006e 0xbe5db86271df6)) (q (w 0x125c574826b06e6 0xc7201bc0331cba 0xbe41f48581024e 0xa2c346866b08fe) (w 0x37f40c4805b09ea 0x93c25f8e010bb6 0x941b98e81005e 0xcd424b803706fe))))) (q (q (q (q (w 0x7c5db80331cba 0xb4400582c305ae 0x2240268029004e 0xbe4ca802595d2) (w 0xbc34782d7000d 0xcc20f8bc4805f 0x20a42cb81d50346 0x1a3c3f288b1007a)) (q (w 0xa40138d51000e 0xce16b809b004a 0xf8c34a886f01e5 0x9c1b9802b0cd2) (w 0xcc2dc8a7d05ae 0x960128029005e 0x2fa017c02902ad 0xbc43c8029004a))) (q (q (w 0x9c16840258586 0xf9a012c029004a 0x2602013c6bf165a 0x29c3ea40298c56) (w 0x65c0ed402f8012 0xce00f8805109e 0xefa01bc25701ed 0x220c0ca403d83fa)) (q (w 0xeb40ca405b8762 0x18e42ff40898762 0xdbc349869a8137 0x3162a4893a8157) (w 0x10243c3804f107d 0x3d64f9875b0e32 0x3563d980d50f3d 0x3d9207bc3b31275)))) (q (q (q (w 0x3b7c31e410d8422 0x26e151862d0136 0x2d02093c58d1f89 0x159c2d541578546) (w 0x60008c6c82b3 0x10120c1c2050fb5 0x6260eb80d9071a 0x65e06c83a10a15)) (q (w 0xc220ccc01f0291 0x32a0ddc4170826 0x1a4c78241d5808e 0x19841b941db8d36) (w 0x8ae39d83728453 0x10320a5c14b0c85 0x381434788c903ba 0xed401141dd8046))) (q (q (w 0x9861898d848463 0x1c34d85b904a5 0x95c2c6839f029e 0x10340ee858d0eee) (w 0x143c1288c56829f 0x98e57e83450546 0x3b640328a870df1 0xdf449780e706b6)) (q (w 0xd142c686c3183a 0x258c0d08263077a 0x95c2c681dd0292 0xa6c0424065829e) (w 0x1a5c1888384810b 0x53c1308b1a829f 0x22f453582b684c3 0x9842038b1b1b0a)))))) (q (q (q (q (q (w 0x6c41a081d70d86 0x5a432b807084c3 0x1b2131c1b103ae 0x1b63618407025a) (w 0x23dc1868039137d 0x1b458d8245117a 0x75c361826104c6 0x7ac0d883410b36)) (q (w 0x1e741e581888073 0xe400e816900e2 0x6c40f581e503d2 0x8a01cc3410b36) (w 0x166c00e834513a2 0xd1434c802280e3 0x1c40f881d704f2 0x4b60fe835680e3))) (q (q (w 0x7403881698306 0x21dc29640718b36 0x7ec41f87ab02aa 0x60c20e85eb03fa) (w 0x5562cd86c30372 0x6263618e85080d 0x36ac05481fb0f99 0x5540c48e05083a)) (q (w 0x166c0eb86c3084a 0x28c5b2876282ab 0x53a0c4c5eb0152 0x26fa036c40700da) (w 0x22f420e81631e8a 0x7d40c488c703e6 0x166c36180bd03fe 0xd2401c815500da)))) (q (q (q (w 0x17720a7c1d70682 0x12bc0f9830d0636 0xe940b182f31596 0x75c2cd8119039a) (w 0xa8439e8d708233 0xd041c789bf083a 0x6263618597068a 0x6243dc841d0035)) (q (w 0x165c0a785eb0232 0x55403680230d86 0xd0403883490072 0xe601c8e0503ae) (w 0x1b670281eb06ad 0x274038cdfb1551 0x372c6c9832f05d2 0x165c0eb8903190e))) (q (q (w 0x1b473883710d86 0x1b601c859b0d86 0x338c04e83cf03e5 0x1b0c7388cd51b96) (w 0xf3c1b6411983ae 0x31346218119048a 0xe42cd806d0cda 0x14b418b861e80db)) (q (w 0x1b842038e1916ca 0x166c0eb806d1b7a 0x2da036c0391456 0x12e2cd861b0096) (w 0x12c5d582a90b05 0x37ec197404b83ae 0xeac1d7831b079e 0x58c04e88770212))))) (q (q (q (q (w 0x22fc3fc87ab094e 0x165c0fe81f103f6 0x1b402581b90306 0x12e01c859b0d86) (w 0x1b62cd801d02d1 0x1a741e386770a59 0x28ac5d5858300fa 0x1a7203ec59b003a)) (q (w 0x1f430d83cb01d2 0xe4025801d00da 0x22c0cb40398b36 0x75c30d80b701b2) (w 0x364554404b8b36 0x1b62cd81d713c6 0x14b41d0813f1551 0x75c2128e7900da))) (q (q (w 0x166c00e804b0b2e 0x1fd41f9888080fb 0x1f9c6948a1103b6 0x39c403e82350d26) (w 0x1b0c00f804b0b2e 0x7401c88790046 0x166c00e81690b36 0x195c036852c8073)) (q (w 0x166c21281d71cf2 0x4f2025c04b0b2e 0x5a400f804b0d26 0x32c2025c0390046) (w 0x7c2038319062e 0x1b6011869303ae 0x1eea03ec7150045 0x381420688e908e6)))) (q (q (q (w 0x7ac0ff81f700fa 0x8c347806d06ae 0x166201cc04b0072 0x1042025c01d0142) (w 0x1b63618313061a 0x1f63dd81e71191 0x22e3d081e30f39 0x22c0fc81e70f91)) (q (w 0x1c129869a8117 0x2542c98ada8143 0x292c39040b788ca 0x22c206cc91b12c6) (w 0x259413e8d1502fa 0x257c06c893b100e 0x257405b887906ee 0x34f4221859313d6))) (q (q (w 0x125c0048a550842 0x366483809508ca 0x15142b282d50565 0x37bc2d488051192) (w 0x34f406c843b01a6 0x2dc43c800914aa 0x164c04a8465092e 0xd041b940b7920e)) (q (w 0x36632d837281a7 0xdca074c65906e5 0x19a41b941098cba 0x4f626083728233) (w 0xdca09fc4c306e5 0x19ac1b9414f8caa 0x5a61a4837282ab 0xdca0c4c34706e5))))))))) (q (q (q (q (q (q (q (q (w 0x2c941b941978df2 0x76e5ab8372839b 0xdca0f2cb8f06e5 0x2e6c1b941eb8b0e) (w 0x7d61ca837283e3 0xdca0fbcbc906e5 0x2e241b941fb94b2 0x9166218372846b)) (q (w 0xdca130cc5706e5 0x5441b94263999e 0x9e6443837282a3 0xdca13eca4306e5) (w 0x23941b9428b8cfe 0xa865a783728537 0xdca157cc4d06e5 0x31141b942b59892))) (q (q (w 0xb0e5768372856f 0xdca165cdcf06e5 0x19241b9427784ee 0x4e609c8372859f) (w 0xdca168c5e506e5 0xf841b942d38716 0xb661f1837285ab 0xdca16fc71b06e5)) (q (w 0x1f041b942e98ede 0xbb6433837285d7 0xdca17fc85f06e5 0x1f641b9407580ea) (w 0xc2e3718372860f 0xdca18bcafd06e5 0x2aec1b9431d8856 0xc8e1c48372863f)))) (q (q (q (w 0xdca192c44106e5 0x185c1b943298ae6 0x1de03b83728657 0xdca0c9c19306e5) (w 0x4541b9432d9896 0x1460288372822b 0xdca197c63506e5 0xd6c1b943318696)) (q (w 0xb9e17383728667 0xdca12cc25906e5 0x4d41b9433b98fe 0x3b60768372826b) (w 0xdca06ec0dd06e5 0x4941b9421b8436 0x3ce0798372824b 0xdca07fc0ff06e5))) (q (q (w 0x16c1b9433d8dca 0x30e061837280b7 0xdca13ac27506e5 0x62c1b9434198fa) (w 0x94e12983728317 0xdca032c06506e5 0x2841b940398072 0xab615683048143)) (q (w 0x73c04f815f03e5 0xc162cb81d703a6 0xc36189830d0025 0x2405182a50275) (w 0x16e412c413b8c5a 0xd1e10386fe868b 0x3a21a4c5170489 0x181c0d9434b896e))))) (q (q (q (q (w 0x95c0d0434d85f2 0x6be0d78b1a869f 0x6a081c6850205 0x329a0f4c85303d2) (w 0x7f40a943518b2e 0x54c73388c482a7 0x39411441538306 0x3c9418086d481cb)) (q (w 0x18344e982b486a7 0x2a42f58852856b 0x7fc41f43558146 0x3ae21adc01b10a6) (w 0x2b7c469435f8376 0x29f452e4361832a 0x27fc2b38a0286c7 0x56610e815886cb))) (q (q (w 0xd9e00780190245 0x2c6c04a871310a5 0xdae245810a86d3 0x5fa1b6c095092d) (w 0x53e35286a7029e 0x3ac08e80d70429 0x48c012896282ff 0x258a0bfc0eb02fe)) (q (w 0x108c3ca42158d4a 0x2324530813686e3 0xe5c43c868f026f 0x131426e821486e7) (w 0xdca10ac0eb19aa 0xdce232836d0b26 0x258c28c8397029d 0x7c0808373041e)))) (q (q (q (w 0x11941b58007119e 0xd8c0bf82150b26 0x22c4213884282ff 0xd8c28d89651192) (w 0x13cc27a896304de 0x25f4347874d0e56 0x29c24981b70dea 0x7c25b8081012a)) (q (w 0x258a10ac007085e 0x18bc52a8d3d029e 0x53e23282150936 0x159c22284771635) (w 0x53c0eb8033041e 0x53e1b18593003e 0x21e434780b7026d 0x14fc0a389a102da))) (q (q (w 0x164c00f848b029e 0x164c1b5800708ca 0x5fc0188e050202 0x13142118a54826f) (w 0x5fc0758031026e 0x3ac0bf8031046e 0xd840ca889e8063 0x53e0188148826f)) (q (w 0xaca0bfc1e90e69 0xed40f4c8790d1e 0x42c62e8137000e 0x15146cb8add0aca) (w 0x16a40eb8207037e 0x3ac20a848b0b5e 0x53c0a4801f0b2e 0x2174436421586c6)))))) (q (q (q (q (q (w 0x27f404487cb0a8a 0x92412687870eb6 0x28cc164820d0496 0x71405281bf1a56) (w 0x21e407d84970876 0xd1c62e845f0c4e 0x33540858e7116d6 0x3ac20a848b042a)) (q (w 0x524090801f0b2e 0xdac0034089829e 0x131207dc14f0b2e 0x2bc68583711d16) (w 0x165c07584150c5e 0x2322057c14f0242 0x13120dfc68f0056 0x7160758cdf115e))) (q (q (w 0x117c0eb823b037d 0x11940bb849703a2 0x7c0448963038a 0xdac052887901f6) (w 0x2bc0a784670b2e 0x53c09080eb01ae 0x35c07d408981f6 0x296075814f0242)) (q (w 0xf6426284230815 0x224313859701d6 0x2260a4814f014a 0x2baa052c3630859) (w 0xd8c00b40af86c6 0x4e1b18012802f 0x3042006c3630019 0xd8c61040eb86c6)))) (q (q (q (w 0x53e1b18c2881f7 0x3ab20dfc3630f05 0xd8c14d421586c6 0x8ee1b18ed0846f) (w 0x3f1a126c3630afd 0xd8c767429b86c6 0xd861b189828567 0x8b2039c36300e5)) (q (w 0xd8c17f422d86c6 0xdae1b18adc85ff 0x10421b8c3631981 0xd8c18e437386c6) (w 0xdd61b1841c863b 0xaea01bc363006d 0xd8c0c842bb86c6 0xdde1b186888323))) (q (q (w 0x80a079c36301e5 0xd8c107420386c6 0x3fe1b180fe841f 0x49a061c3630185) (w 0xd8c156412786c6 0x1b61b1806c855b 0xad2186c3630619 0x8ec12f42b586c6)) (q (w 0x33521c2c25506c7 0x1a3c473438988ca 0x98c11a438b91b2 0xe3e43483f0871b) (w 0x3ec21cac5970781 0xa4c1b04397876e 0x3940d64361870a 0x38c269818905d2))))) (q (q (q (q (w 0x11ac48285f9047e 0x94c62f82ab0826 0x68c283883e81cb 0xa4c00641ad8746) (w 0x8a420a8a3e8527 0x11ec0b5816710d2 0x8ec11f416785ae 0x28d20b5c2a7053e)) (q (w 0x6fc700423b8d86 0x177c1b841bf8bb6 0x19428b86a70b62 0x274067423f8b22) (w 0x78440c42ab807e 0x22e04587d30f56 0x3841f4825f1029 0x78c40d80af00f2))) (q (q (w 0x1644045824f0462 0x2bbc28685a304fe 0x78612b81d704a2 0x3841f4825f0291) (w 0x7843eb80af00f2 0x9fc57785a30a1a 0x95c0eb824f04a2 0xa420f0c5910116)) (q (w 0x3844e383e904be 0x144c057807901a2 0x93c12885a30a1a 0x2ea070c7d704ae) (w 0x33c068802d00de 0xdc402185df089a 0x1a942d881550af2 0x163c3eb80e1005b)))) (q (q (q (w 0xb2021c59100ca 0xed2016c58f0b22 0x572037c02303c6 0xec05d805d0356) (w 0x2bc03c80d1019a 0x206c01685a30a1a 0x22c0f0804300de 0x75c2c8858f00ca)) (q (w 0x4b405f402d8332 0xb60cc802d0306 0x17a4189809d1bb1 0xee0eb86c30372) (w 0x10e40d882f0fad 0x1be1ab868f1e6d 0x664011803b0b22 0xda4059402d805a))) (q (q (w 0xbd46ef83550096 0xee361801d1c46 0x22f406881e70035 0x38140cf800f002a) (w 0xec2c885b1047e 0x514604814301be 0x1a9c0aa8289050e 0x944352884b032e)) (q (w 0x6e01681d7049e 0x166410f83131b8d 0xaac01dc01d03ae 0x6c28b81d7003a) (w 0x7fc3d64079805a 0xffa059c8e1117a 0x740eb83550396 0x34649081488177))))))) (q (q (q (q (q (q (w 0x7470c80790166 0xb400d851703ae 0x37e08d860e80f3 0xe601180390561) (w 0x4ec21c80350491 0xc0c25180df0072 0xa1c0f980b30176 0x1e413f8313050a)) (q (w 0x7470c803b0b2e 0xb400d85190a2e 0x72413a401b83ae 0xd61898aa8805b) (w 0xe600e8597062a 0xfc04e8209019d 0xe42cb86c300e2 0x16e411a4039803a))) (q (q (w 0x9bc08c85110077 0x6841298148807f 0xdec23d82ba80e3 0x93c12886c304ce) (w 0x2762dc807080f3 0xfe01c801b007e 0x14640a7845b16a9 0x1a9c1338269060e)) (q (w 0x1b0c71882f503b2 0x7401f80390b32 0xd7c1c782748167 0x93c12881bb0612) (w 0x251205dc01b0342 0x13d433186b50b42 0x2e7c30387930eba 0x28dc379897d032e)))) (q (q (q (w 0xfbc54282650476 0x33fc34d82170762 0x2ec00f84070802 0x6c3bb824f04a2) (w 0x29c0568081007e 0x2cc0d384910096 0x2ce00e80390b32 0x2cc08c832501a1)) (q (w 0xe3c1d440b3803a 0x2b40538ded04ea 0x6ec0ec82a30136 0xa1c18586a30342) (w 0xfc05983150622 0x94400e80390b32 0x1c201cc01b049e 0x19410c823f082e))) (q (q (w 0x145c3538287162a 0x6c01c859104ae 0x95c00d809c8073 0x66c5a3403f8b22) (w 0x6c2c88257000a 0xc043ac40718eee 0x247c04781010762 0x6fc43c837d0666)) (q (w 0x230419e847b0526 0x23f434d88db103e 0x93c1288071000e 0x163c2c8803f0036) (w 0x98c18f403f8332 0x9bc04dc5b900e3 0x1241a98d50813b 0x175417888790292))))) (q (q (q (q (w 0x17dc1d88303066e 0x137c3a582c30c0e 0x1c40cc801b0d86 0x38ec04e80eb0616) (w 0x4641928039007e 0x111c18140ad84de 0xe413780ad0a3a 0x2ce1cf80ad807e)) (q (w 0x11ec13b88eb0b71 0x11ec0d040bb84a6 0x3460a480ad0036 0xa343688b3b0df5) (w 0x6841d583430762 0x191407386630092 0xd9c0c886a310f2 0x974141827f04ce))) (q (q (w 0x94068837b06fa 0x6c3bb86c30b32 0x2cc27a80ad0332 0xe401f8e3b0292) (w 0x2ee0fb80ba81a3 0x2a04067c0cf1551 0xdf413f81cb0382 0x11242cb86c306f6)) (q (w 0x386015804881bf 0x38443c803500f1 0x165c12786c300fe 0x55428e80df1bda) (w 0xe471d80d10176 0xfc0cc80ad0292 0x6cc45540358036 0x6a45428195180a)))) (q (q (q (w 0x181c0e381c10092 0x350417c860f10f2 0x106c01a8645010e 0x55428e858101fa) (w 0x6c36186a30cc6 0xfa40fb80b309ea 0xfc71d80d10176 0x66405681490072)) (q (w 0x33a01ac24f04a2 0xa0c1bf81cb0382 0xd42ed8289050e 0xfc0a480d10b2e) (w 0x165c0e58110806b 0xdfc07081a101c6 0x9cc49080a510f2 0xdec12f8ded000e))) (q (q (w 0x65c2ef8289050e 0x6c1278e010d4e 0x5540568199007e 0x52400dc0350d4a) (w 0x36b201cc687006b 0x57c008800b0746 0x2a4016400b823e 0xf3c1e9831c805b)) (q (w 0x51c165404985da 0x11ec15b8d930762 0x1fe07b891a80f3 0xaa2054c6c31691) (w 0xd6435340ad8442 0x9e416f89dc8167 0x2ee3478691000e 0x33e00682151b89)))))) (q (q (q (q (q (w 0x36a068c58d0559 0x1b641fc83f704f6 0xb9c36240db8e66 0x3861c5870481bf) (w 0x13a071c38b1979 0xe2c097404f8716 0x1ee1c5807a81cf 0xc5a075c38b044d)) (q (w 0xe4c00340f782ce 0x4362c8810c81fb 0xca032c59100c9 0x7c0d640338362) (w 0x4b600f818a8223 0x3f2097c2571491 0x5cc2dc4005800a 0xe74044854281fb))) (q (q (w 0x4ee232859302ee 0x29843dd878d12b9 0x201c05b8d1b0cde 0x7c24588b11192) (w 0x21e402e816d028e 0x1c34785931342 0x215c2c9848b0216 0x2de232859300ba)) (q (w 0x5341db808316e9 0x3814003840d1aca 0x51600381dd076a 0x42c2a3415590f2) (w 0x57600f85930916 0x11540dc83690965 0x75c0ee820f0ace 0x4600880090b26)))) (q (q (q (w 0x27ac317802b10f1 0x574008804d0936 0x14fc2b8801f0276 0x164c245810b08ca) (w 0x122c085802a82bf 0xb541be402b90f2 0x57c053802b0c56 0x4402680310ae2)) (q (w 0x119429f854302ba 0xae00f813b0b26 0x7c053c0a702a9 0x1a20aac48b0216) (w 0x1e9c3858d270d7a 0x27ac1be80f10d9e 0xc4245810b003e 0x4ec23285930a86))) (q (q (w 0x2540aa4031809a 0x1084015858b0062 0x119429f8543027a 0x19f2015c13b0b26) (w 0x2a84300846110ba 0x1514040809510e6 0x21e42c984650a7e 0x4dc2418029067e)) (q (w 0x8dc10780a50f2a 0x42c00a80090056 0x574008804d0916 0x119429f8543027a) (w 0xa600f813b0b26 0x151424d862f03d1 0x44245810b000e 0x541b5801f0276))))) (q (q (q (q (w 0x15940ae856700b6 0x164c232853f0052 0x4404a80a68023 0x119429f80290ace) (w 0x164c245810b003e 0x460a480b70276 0x9140f88beb19a9 0xb5c199837c8053)) (q (w 0x8640a1402b88f6 0xdfc4d384cb00ca 0x258c00f811d0a2e 0x1a3c79b81a08063) (w 0x16442c68257000e 0xc600f85470062 0xd8a026c5b904a5 0x13403280f7053e))) (q (q (w 0xc6018858d003e 0x70a026c6630695 0x96c39c405b9d56 0x1ce434789dc80d3) (w 0x16341b28ad4812b 0x280c2b8885a814f 0xb1416683ac816f 0x2166ce808481e3)) (q (w 0x91c3ac82bf0d65 0x25f4395835d16c2 0x4ee0db86f30f26 0x36006801302fd) (w 0x1ef43d581ed0ff1 0x556383893a8287 0x3240668285008d 0x3261778878808f)))) (q (q (q (w 0x1f6c066c68f00fd 0x57e10d85b882bb 0x92a0b3c29710f1 0x11ec6c9817b02fa) (w 0x1cb4379812a82db 0x12422b83c5065e 0x8c2cc881f004a 0x51c00f88c111b6)) (q (w 0x2cc122884d1b26 0xde4003869b08f6 0x244c27a850104de 0xdf2095c15d09fa) (w 0x21346c9812b038e 0x1a6c23d80b3048a 0x14040ae84fd000e 0xb5c0b6412b89ea))) (q (q (w 0x2cc426812b02db 0x1a6c00388db048a 0x57428084f509fa 0x2cc06689148167) (w 0x336470816c8167 0x192095c1570d49 0x7c0aec0310092 0x163434d800711b6)) (q (w 0x16342c8834e82e7 0x364a0bfc0b302f7 0x94c032831d10d2 0x7c018824508f6) (w 0x5ca0c5c58d007e 0x62c2c6803f0e2a 0x13d44b1817f007f 0x7c1da417f8166)))))))) (q (q (q (q (q (q (w 0x5fc0f1818b8046 0x2cc2c88e050292 0x5fc10280228167 0x1b4c03d40b38166) (w 0xbf4395875d198a 0x2a4c3ac897d05f6 0x5fe1dc8107011e 0x8a0c8c3d305fd)) (q (w 0x1ffa037c59100de 0x166423c80250092 0x244c00d8173122a 0x1a6c0d889630166) (w 0x21e20b9c8db000e 0xd0c14681930832 0x97c1be825d0246 0x1c23d81b106c6))) (q (q (w 0x5cc2c988fd0d36 0x1c46d817302da 0x404242416d8d36 0x5b634d800702da) (w 0x4d20b9c02912c5 0x64e4b1811910de 0x6c40b9831d0342 0x6c41a789630036)) (q (w 0x8ac0768cd4832b 0x168449340ed84de 0x3b41cf8a850336 0x51c591897d0eba) (w 0x9418e80491b26 0x6c4059859902e6 0xe4c4b1801b02da 0x654129841708f6)))) (q (q (q (w 0x654129841702ba 0x3fa00dc9630036 0x30cc71d8529088e 0x258c1bb824503e2) (w 0xad46aa40498b1a 0x164c1fd893b120e 0x258c08c83250b1a 0x14ac0af805081db)) (q (w 0x4640768049026a 0x292024c9630d86 0x38ec351813d088e 0x23a412282b903e2) (w 0x1462c689631e26 0x354418982f716e9 0x5fc43c80871242 0x23a44a388590772))) (q (q (w 0x2cc49d88b1120e 0xcea043c68f020e 0xc3c2dc8113027a 0x258c47486c30152) (w 0x2164458817f10f2 0x5b44a38593120e 0x3554059858d1276 0x21c028893b120e)) (q (w 0xe7c2c683570b26 0x6c0b6868f0092 0xa0c3228d54810f 0x24ec483825f04fe) (w 0x16342c986c300a2 0x33a420640518d1e 0x5bc591897d0eba 0x1440668d93028e))))) (q (q (q (q (w 0x1241cf808708f6 0x1a3c059801b0b1a 0x4aa00dc14902da 0x8e42dc8cb510ea) (w 0x1ac2024c0d3055e 0x3812026c521009a 0x2a7461f40518036 0x1e4003868f1162)) (q (w 0xe7c2a486510ebe 0xc7430880b30d86 0x21e4b180350052 0xee43a887930099) (w 0x22c43ae875f08a2 0x1a3c2a48651120e 0x94c2dc80b1073e 0x21c026c5b90142))) (q (q (w 0x272c73d40878166 0xbe40fb860710f2 0xee461f86b31e4a 0x1c139868f1162) (w 0x1ccc2a48d5100f2 0x19443af87930eca 0x2cc02680b3073e 0x258c01a8029063a)) (q (w 0x64c1ab8777010e 0x258c01a8029063a 0x164405f80510b22 0x1654702404d80a2) (w 0x16ec0a4801b009a 0x7f434f401b8036 0x52400d80230316 0x60c0cc801b00de)))) (q (q (q (w 0x2a1c2488ac88037 0x23400b800c809b 0x75c70c81af0c3e 0x52c099400d8036) (w 0x7418c801f0d86 0x1cbc3fa40178036 0x1a4c694888f1102 0x4d40d04051800e)) (q (w 0xc7400381310a8a 0x258c6f18029006a 0x1be3bb80070d3e 0x52203cc9b9000d) (w 0x1b4229406f80de 0x40c003406d863a 0xc6c07e408780de 0x14641c686a30bc2))) (q (q (w 0x6c01482450572 0x21c01a806d006a 0x75c0ee8b1b0096 0x381400d801d00de) (w 0x75c154800c8097 0x1e2006c01b003a 0xc72036c04b003e 0x1be00d8ca9011a)) (q (w 0x1bc006801f00a1 0x74025806d006a 0x3f4168400d8036 0x265c18c8a41002e) (w 0x2b401a800d1046 0x74025801f00da 0xa40a4400d8036 0x7dc06b401792c6)))))) (q (q (q (q (w 0xa6003801b134e 0x5c11683c30292 0x6c00e800d006a 0x4a4179404b92c6) (w 0x1b0c01480a30532 0x5c116801b003a 0x165c0258963006a 0xba006c149001a)) (q (w 0x3bc04481810566 0x16e40ab8cb50212 0x94412a807701a6 0x9c402685b8802f) (w 0xa614b86c304a6 0x3c41668cef0301 0xa5c014802f0182 0x5e00b86c3063a))) (q (q (w 0x361c18b81710485 0xbe00d825308f6 0x105c2dc802d03b1 0x7400b8598805b) (w 0x52200bc00d0036 0xa5c00b8375005e 0x258c01a8049063a 0x3400d801d0d86)) (q (w 0x34c1e78104802f 0xa40a4402f80ee 0x3400b802f063a 0xa62cc801b003a) (w 0x34014833d0071 0xa2a014c01b003a 0xe600c816901ba 0x6a024c1910639)))) (q (q (w 0xe404a404b9e8e 0x12401a802d0096 0xa4100816306ea 0x743618017005e) (w 0x8a2006c00d0036 0x3aac26d805b0a66 0x1b346a240178d86 0xa600680070b26)) (q (w 0xa9435183db0bc1 0x84c15c8519029e 0x3400e8251048a 0x624378402d8036) (w 0x6c4d381410496 0x5c1898920805f 0x3400e802d005e 0x178036)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,18943669410329915171187442776237326350),(1,297137347494770285183347638311),(2,1135026963468476448),(3,1523798),(5,67102983871424687523471507),(6,15034212570),(8,14698537099),(9,98967590600843),(11,75264303249654234712826001),(13,1826968),(14,123160269013145),(15,1581239),(16,3894613878898029168628872134385695),(17,704545),(18,136903090692231),(19,76473561092630749182853276),(20,1008928924560916577),(21,12617998519),(23,71032620024015283243294865),(24,123710024900743),(25,932345738648887327),(26,136904164720809),(27,1139534413803233425),(29,134156123848916),(30,453134114898949621847144275996),(31,1121520017240424635),(32,1080969475833340078),(33,878307491057958945),(34,534850550014494001255939178630),(35,60452194623461913275760774),(39,2535581007247792759326507889188896),(41,986388934446801043),(42,113257281798241),(50,123710024974492),(52,102264380407942),(53,136904365760693),(56,1139547610090782937),(57,616559730283776518244101374091),(58,1139539910891856045),(61,1010265462141132823407404638240),(62,864770300137709599),(63,123155503693913),(65,19647258389713345988214801),(66,594282251587817635309807853741),(68,14161666199),(69,864778000075456545),(74,9799024774),(75,103916131229862),(76,75263934238194522010124321),(77,1139547610627653849),(78,139104932937946),(82,116561924391106),(83,1013430325769355422),(85,55),(87,1121520016837673154),(88,1917034),(91,9335052420823920361630),(92,584378731273543600310540943520),(93,1017933921571094631),(97,1139547609755123906),(98,1008875042853593179),(100,792727004046802990),(103,76471457997162163891142791),(104,1013430325701976209),(106,539789010548616072404778049552),(107,80273610948695),(108,16376414386),(109,71946777714161043026866710741162213408),(111,122058341539987),(112,1824012830304206920),(113,15089702383366206349318),(114,323987863965486356697756022832181086863494),(115,15052993577442018517068),(116,16376414418),(117,47688082829932397421023843468236267546),(121,9335174021863827734696),(122,343044507442738779007729504566237886537760),(123,102816619511965),(124,9335174029561348718773),(125,995415927595483293),(133,122058341539918),(134,1013406134097363089),(136,8191178614880561406016),(138,132507191697589),(140,16980582645),(146,136904970092725),(147,1121520016971808928),(150,9335174021863827759260),(151,9335174030110500782274),(152,29319845736439718850330655),(155,1135012671697158205),(156,1017933374835540121),(157,4561052310175672571901300630257953891300851726),(158,14698586323),(159,14698569875),(161,7084252369418885275673),(162,7084387480707047489583),(164,182),(168,1139547610090528951),(169,1008911880117485601),(170,1008911880251293729),(172,8302034752697594519697),(179,102815948431406),(181,71031550081333810429223058),(189,123710024925216),(193,1245208),(194,873798942822842502),(196,12282388627),(198,37783211921946417352228890),(199,9335151504415446753448),(203,136903694581927),(204,193),(205,58034269075629479643529248),(208,1135026965348335648),(209,8191178614880561406087),(210,70730351788226114403811475),(217,37782916774043986778521632),(220,1008911880251703329),(222,1080969473349263407),(226,136903829119127),(230,124258908332215),(234,495229214649005789277230039174),(237,1058448729051447435),(238,105563720744993),(239,67707483715257492971192353),(242,139104932954332),(245,102816619479190),(248,136903292018869),(249,1008911880117420065),(250,1139542662825386197),(251,12282224787),(253,15168413909),(257,623989789920897730672067838097),(261,38884462676249622268006569637300264992),(262,824246153117777944),(273,75263934301259756441444399),(274,123616354661143794283773986),(276,15168323762),(277,139104932741298),(279,16644964464),(280,12885426209),(284,136904365793461),(286,873790146729820294),(288,873796743799586950),(289,124804368777350),(293,873793445264703622),(294,75263934301253165546471581),(297,124259445203127),(300,1121520566660423861),(301,1523815),(303,12550856870),(304,102816619544744),(311,16980582616),(312,103366643867818),(318,139104932872370),(320,136904768757913),(333,9187491980682326179997),(334,136355548766287),(336,134155586724023),(346,9335174030111171895490),(350,986376289995956359),(352,86441406191734919298015257),(353,139104932823228),(356,544759813427459538689281114246),(359,115),(361,67102541149559221912838282),(364,9335174021864096080024),(366,824242854582894622),(367,124259512279187),(368,747788326878469900157426458666),(371,131404190376083),(372,15167873171),(373,8634076146574324048078),(385,16980582632),(386,67707483715244299234992161),(390,810745251450986635),(395,102816619511962),(398,119858848432296),(399,1139547610090782932),(400,75264524673627466696597649),(401,139104932872402),(402,1999043),(404,1139547611097473245),(405,9335174030110165205192),(406,103366643867802),(407,126037084298715317290639386),(408,6899906536317224304774),(409,846779546565009542),(412,1085468127255666827),(416,1058466321506164875),(418,1121524964706934965),(419,123709756268701),(420,136904298635417),(422,71635385522569407101362208),(424,932333094467453073),(425,34156139369243294849949728),(427,1572928),(429,67706930105748257946779681),(432,842273747176349831),(433,102816619528327),(437,1013431426891710658),(438,932356186828841099),(440,1013431425616593053),(441,8781460923237484789902),(449,842260551895662620),(451,1080987069697228864),(452,8006837301324398346379),(456,990912328102273183),(458,932333094467510411),(459,11584848044704326213661),(463,2064508),(465,8191178614880561422481),(481,1085463729074856075),(493,1085496717511073962),(498,7158160953350030549130),(509,9335174026262142591128),(518,1277980),(541,1013423729169129617),(561,123709823377553),(564,986376289995858059),(566,70730351788228314701971594),(568,100617260695599),(573,12550856883),(578,12550856854),(587,113813011087502),(588,8191178615430451437703),(604,986391134678147211),(625,195),(643,999886538987937931),(647,76169411027718040785748122),(675,12886425664),(729,1013406134097330321),(732,1917155),(744,932345738918355079),(752,131957033337000),(756,1008911879848984609),(797,981870487519322139),(805,86445059002895919177580576),(819,1013397337668722827),(828,79172421337167),(830,1053965467771609194),(835,2031798),(847,15033172055),(867,8191142586083274047633),(871,12282405043),(875,3514655),(879,72846451619420630209118346),(888,873798944970449034),(893,19647258394225192691089440),(903,3481903),(911,3383611),(915,8191178614880561479833),(924,80273610948710),(940,19647258394216945615552526),(944,132506923163821),(955,1785946),(958,1139544862318485724),(959,15791237168294584082458),(963,1053922586415644778),(964,16040878255),(967,136355885326525),(977,26296350451642499535708185),(990,702645114417717281),(998,684627416971264024),(1009,1080950781651836958),(1012,70425832635282603967086726),(1024,12802864628353636720666),(1026,864778000343957537),(1029,1080977173152661568),(1030,37782879876059936313434141),(1051,309508888504624925452580159505),(1052,264943047090355745753244368913),(1053,67705232969259177191153689),(1065,1008886590141939808),(1070,309519165923766780676683456544),(1077,7158178969948368552070),(1079,1121530462668038296),(1084,1425454),(1090,10588940040805330313248),(1104,123709554942097),(1141,1058448728715944075),(1158,107212048482320),(1172,15101321294),(1201,248),(1205,1179664),(1214,3383583),(1227,1080950781651984414),(1235,100617059246215),(1251,109962371203209),(1264,136905574064281),(1270,3416379),(1273,1134987379708313724),(1281,122060556427459),(1286,8781442908839042203787),(1291,16644833376),(1295,16644292638),(1296,123709622239385),(1328,837755299443515453),(1336,95668787273862),(1340,837756402579324955),(1341,10551893420373096783894),(1343,102816619372691),(1346,1135030266030686301),(1359,8781474434036165386382),(1360,19647258394225192691040270),(1372,1071985919098216587),(1384,23879015370781403396653070),(1386,122060489121946),(1396,16175055055),(1401,999899733328912531),(1405,8191075032088930558091),(1425,10551929440923711389721),(1434,986391685037965471),(1448,986376289995956366),(1449,23878683284360327426474001),(1461,15772401871),(1470,1022417731398590602),(1475,100617260744872),(1488,16175161566),(1502,1053937981860438159),(1517,19647258430245742634549270),(1528,29319845722916825407553565),(1538,37783211944482009621430304),(1539,1080987069696950302),(1577,16175055023),(1580,932332544577454225),(1585,9187564044322335940742),(1618,8191178615430451503246),(1642,119861331779730),(1652,12987070831177165439005),(1660,8191178615430451511449),(1666,873796744135131270),(1682,16175194339),(1687,96718677547955175890878481),(1694,14564253830),(1696,1121528814340243657),(1698,13825138766),(1704,1966192),(1706,16106922063),(1707,711647911263723535),(1714,12482961466),(1715,986391134678106271),(1717,986376289995923603),(1731,824256600088977543),(1736,7084391984856363483200),(1738,999886538719502471),(1773,76170628670473784838586524),(1777,1523770),(1782,16443531443),(1794,1294366),(1796,12765628834750780792858),(1800,1121520013012099225),(1812,15772401839),(1827,1134986279256858703),(1832,79171683098703),(1838,12282093703),(1839,8191178615430451536019),(1844,113259362263142),(1848,15973703839),(1853,7158160955549053763722),(1855,1067448230181216398),(1875,123709823770784),(1928,225322920576877649162462814222),(1929,98967590600806),(1938,11806425149670160719904),(1986,1121520016166224025),(1995,18136064199188363872485390)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576238 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c00b80290d3d 0x5e0a484e312c6 0xc3454f8a0d06e5 0x3944014c6c30126) (w 0x1c34789070e72 0x16e416f806b0b26 0x258c4d3800d002e 0x1c34f801b003a)) (q (w 0x1a3c0aa40178292 0x73429a8316805b 0x361c53f82430662 0x6c00e847b0972) (w 0x3600b8149001a 0x90200bc2fb01b5 0xc436781890052 0x5ec006401d801a))) (q (q (w 0x16e415386f08053 0x94c23d80f7082e 0x524006858d0036 0xa400680650073) (w 0x1a1c510803e8093 0x7c014800d0036 0x1a3c03e40298092 0x21420b802f007f)) (q (w 0x342c7858d0ec2 0xfa017c0290046 0x39405c8ab91cfe 0x1b0c0178b871bda) (w 0xa401181d70b1e 0xd418e851700ca 0x2784018858d0692 0x252017c01b001a)))) (q (q (q (w 0x16c42ec8371002a 0xc401481d70a2e 0xfe006801b0502 0x741ab81e712d5) (w 0x19401f85e10836 0x6241408029006a 0x163401785b90272 0x6e4b1801b001a)) (q (w 0x1a3c05880011161 0x342c682cf0eee 0xdfc08080290046 0x6c43c8a71011e) (w 0xdbc2c68035005e 0x24a44b1800d0062 0x19401c8149001a 0x342c88e05001a))) (q (q (w 0x3671480018332 0x1b1200dc00116d5 0x3443c401d8002 0xa6073807a801b) (w 0x167407380e10275 0x314a017c4ed09ee 0x42d440318002 0xe60eb8ea6806b)) (q (w 0x1eea01fc00115d1 0x12649d87e5006e 0x6d2025c0011741 0x1df404d404d81d6) (w 0x3594098854504de 0x6c40d08119000e 0x3512028c77712c6 0x14602880071aaa))))) (q (q (q (q (w 0x24ea02dc07104dd 0x146028806584b6 0x132036c60d03c9 0x251c42c880714f2) (w 0x156c403404d8362 0xa44b2406f809a 0x15c40264029928e 0xc46aa404d8a8a)) (q (w 0xcac2ec830280e3 0x415a804d05d6 0xc841938f12809b 0xbf401740778c8a) (w 0xa543318aa1180a 0x1894692895d01d2 0x15ac07d85d900ee 0x1a3c42c89470a8a))) (q (q (w 0x89401440798772 0x1d74147827b0732 0x3e5c5ed875913da 0x6d427886f312fa) (w 0x14f4227814715a2 0x251c0f880790a72 0x1eec25284a110b2 0xee4347808f0952)) (q (w 0xd3432240798002 0x151407d85d91a82 0x1dc2fa812480f7 0x117405285d91a82) (w 0x4312807b0a7e 0x10d408784f280ef 0x1d3c3b2802901c6 0xbf417d802f01b6)))) (q (q (q (w 0x1dc4ae82951542 0x128442c8947028e 0x23c25487bb094a 0x892017c3b90d1e) (w 0xfdc014828f05fa 0x1d741cc839b07f2 0x1bcc4be89ed0e56 0x12dc09e802f036a)) (q (w 0xe7c1dc806f00f2 0x129c2508d51009a 0xdbc347894710b2 0xa60038de3011e) (w 0x151414a83b90319 0x1e1c4f98663028e 0x2dc2538d510dbe 0x228c1928ad51406))) (q (q (w 0x3c00a80190826 0x1c443c8029082e 0x14416789630362 0x96c48340298002) (w 0xa60a480650052 0xbe0448d050451 0x237c3fd85670a75 0x10540a3815b029a)) (q (w 0x16ba026c0010826 0x42a140518002 0x1c600081d280df 0x74203bc001039d) (w 0x46ca40798002 0x1f60008dda80f7 0x2bca042c00108d9 0x472f40878002)))))) (q (q (q (q (q (w 0x236000829a8113 0x141a049c00105a5 0x424c40958002 0x2860008afa8137) (w 0xe8a052c00119f1 0x439340a98002 0x2ce00081a4815b 0x1b1a05bc0010215)) (q (w 0x40d140b98002 0x3060008ca4817f 0x442066c00102b1 0x400540d38002) (w 0x600080de8017 0x24b431d8e0912b9 0x14628b805081b7 0x2d206ec26d10f1))) (q (q (w 0x28c43c40b585b6 0x37e16d86308147 0x21e2070c62f10f1 0xb6c13040e38f12) (w 0x39e73d887881cb 0x21e2074c2db18c5 0xb6c5de40eb8b66 0xc6018887881db)) (q (w 0x21e2077c33910f1 0xb6c05940f18786 0x10616d80408167 0xb2207dc4b910f1) (w 0x2e443c40fd85b6 0x3fe08688788173 0x21e2081c86b10f1 0xb6c0054105861a)))) (q (q (q (w 0x35ac03d87388017 0x874046407b88d2 0x75c12680388213 0x42e103808c8073) (w 0x1ea036c32900d9 0x38400e407b8412 0x214c04a880281c3 0x47c182410d8bd2)) (q (w 0x43e0eb85d110a6 0x54a00bc0170ec9 0x77c04f80d30182 0x46c1a8409f83ae) (w 0x4460eb81f302a6 0x4416f80bb0e71 0x16e44b18149004a 0x6642a340bb8036))) (q (q (w 0x1ecc0408f108227 0xa5407084b5092e 0xdb410580e10cfa 0x9041378d3d0712) (w 0xc8c13e83250312 0x16e44b180250232 0x52400d80bb1bc6 0x68407081130602)) (q (w 0xe241b640818176 0x94191826f1a7a 0x2060408d50824b 0x6241208125132d) (w 0x20ac027883304fa 0x206440d882d1046 0x16e40408817104a 0x258c0a480250332))))) (q (q (q (q (w 0x9ba027c0e10036 0x4fc115408199aa 0x90406c41258312 0x9400881250486) (w 0x214a06cc119064a 0x7d401d40f581ea 0x49606c803b8232 0x52400d804f0342)) (q (w 0x16a027c0bb12c6 0xb4011405b81b2 0x13c06cc1990177 0xe47c280428253) (w 0x5240cc80330252 0xce02781d712c6 0x206c09480390131 0x258c0cc804f0066))) (q (q (w 0x16c4b14033807e 0xee4062885c8073 0x2c41cf87770d1e 0x3d400880071aa2) (w 0x9407081991bc6 0x16e40a4803912c6 0x5240fb81130036 0xa012c03f0066)) (q (w 0x201c21f84750aba 0xc041a981b30df6 0x18241dc82950216 0xe7c45888e91192) (w 0x1c0588d510d1e 0x66400d8149024a 0x258c34b80e10156 0xe01f80250066)))) (q (q (q (w 0x43c1a8803d18b1 0x61c044839506b6 0x75c2e88111013e 0x80c70887bc804b) (w 0xa01cc1d70216 0xe0201ec1990462 0x90c11e8241005e 0x174401c801100a6)) (q (w 0x145c022401183ae 0x24340fc87cd041a 0x5400c84130876 0x49401e80110836) (w 0x940eb85d10036 0x258c0cc80330292 0x2e2001c03f0006 0x1a3c02a40118236))) (q (q (w 0x7200dc003000e 0x6c6a8402581be 0x2c8c3eb401b80ca 0x23428b881b009a) (w 0x192a017c21d019a 0x23a4003802f01a2 0x5dc39c402f9162 0x3ac07f8121023e)) (q (w 0xe62b2812c8067 0xcd409180dd06f5 0x29844f683970efe 0x1bcc36b8a79081a) (w 0x2324017810901a2 0x258c05588951162 0xb7c33c81991052 0x2254483801d01c6))))))) (q (q (q (q (q (q (w 0x29c00180ab04b6 0xc7a017cd510036 0x342dc800503ea 0xbc12d88b112c6) (w 0xcc33c402f8036 0xc003868f120e 0xbc00d81491aa2 0xf625580d48067)) (q (w 0x32201dc00d0075 0x18c03e80c7138e 0x3fc108801100ae 0x39c01740118146) (w 0x414008403f8292 0x241c01e8d508023 0x1c058839f0d1e 0x378c2dc82590022))) (q (q (w 0xbc08580030076 0xcc4b18149001a 0xf448340118036 0x2c41cf80eb0d1e) (w 0xfc08f8d51000e 0x42c01d8de30022 0x34019802f0006 0x138c00d89630292)) (q (w 0xec434780208023 0x46416189e1000e 0x258c08485670332 0x35443478e688043) (w 0xc4b18109000e 0x2214325402f8036 0x1c206868f076e 0xcc06881448067)))) (q (q (q (w 0x4408981991aa2 0xce6f1802f0036 0x241c083808f0eb1 0x1a3c1808049076e) (w 0x1c6a88005081a 0x166c00180bd0212 0x44c6f180110036 0x20a01dc03312c6)) (q (w 0x15ec3dd86bf0762 0x14347815b0232 0x5144b180070eee 0x6c0cc8de30076) (w 0x381408980330022 0x18405a400589c6 0x2d4415e807701fa 0xce103856702ca))) (q (q (w 0xcd4197822b12c9 0x1c438f8399038a 0x1cac39687770c76 0x1ce479284690122) (w 0x1a3c46488b114c2 0x21c0038d51081a 0x66410881090136 0x258c0a480050022)) (q (w 0x96c48386790036 0x138c12d895f0006 0xec41618136800b 0xdac23140118332) (w 0x1200dc8a10a26 0x144402403b81b2 0x75c0cc803b011a 0x61201dc00512c6))))) (q (q (q (q (w 0x294060808700ba 0x34c0fe810c807b 0x60c0a981870152 0xfe0eb809b007a) (w 0x17a405681610125 0x75c0cc803f03e6 0x1fa4351403f8292 0x46403e80468087)) (q (w 0x24405080570086 0x23400d8087030a 0xfc0a4809b007a 0x140eb89630076) (w 0x1ef40a187d2807b 0xfc01e8e11005e 0x75c0cc89630076 0xc4002c4e3000a))) (q (q (w 0x151c0018028805f 0x88c01a40298332 0x4bc00381a10d1e 0xbc01485170226) (w 0xe7a01dc00512c6 0x42401087bb1a5e 0x25f439588b112c6 0x232448387e50582)) (q (w 0xbc00180290d1e 0x860cc80070076 0xd44ae83db015d 0x443d1828d052a) (w 0x258c1118021081a 0x22c40cc88c9000a 0xbc014868f0fca 0x272008c03b000e)))) (q (q (q (w 0xa400881a100da 0x467028963000a 0x8c0ee808d0059 0x6644b1801103ae) (w 0x26c04a883a8023 0x860eb85e90306 0x5e674801717e1 0x1ac2b882d901e5)) (q (w 0x2fc04a80d68047 0x391c41b87ba8053 0x59405680290046 0x8e49d890705be) (w 0xb6096856d0185 0x156c03d807f002d 0x2d4c3dd802d073e 0xa54011840d14c2))) (q (q (w 0x22c44a389071276 0x349400380b10d1e 0xc0558e710062 0x1416781490096) (w 0x44c4b18011007e 0x8e0408322802f 0x9c69281fb063d 0xd140cc8119003a)) (q (w 0x52400289630096 0x746928022804f 0x1eea011c963000a 0xee44838b530052) (w 0x2c41cf868f052a 0xfc002804b000e 0x2c0118de30226 0x5240088003005e)))))) (q (q (q (q (q (w 0x3bc009400b802e 0x47c400401381e2 0x22c431d80e701b6 0xc003868f120e) (w 0x2c0138137150a 0x5c1a280130332 0x440a489630096 0x20344584013800a)) (q (w 0xe7c206868f120e 0xc00387770162 0x9c00280078096 0x2e00980170016) (w 0x2c448388390f75 0x4dc6f1811304b6 0x39c40eb8d250072 0x12c0cc81270036))) (q (q (w 0x524017800b0216 0xc00289630022 0x9c003802e8007 0x44005810b0006) (w 0x1a2001c00512c6 0xc00780150032 0xa002c3930007 0xa9c001400787a2)) (q (w 0x3e0be80028017 0xa008c1790005 0x58c001401382ea 0x5e0b88002802b) (w 0xa00cc3af0005 0x59c001401b88f6 0x9e1ea80028047 0xa014c1db0005)))) (q (q (q (w 0x394001402d83d6 0xc60a88002805f 0xa01ac2390005 0xa8400140399b22) (w 0xf613880028077 0xa01fc25f0005 0xe0c0014043890a 0x11e2878002808b)) (q (w 0xa024c3170005 0xe44001404d91d6 0x1461968002809f 0xa029c0b30005) (w 0x140cd4055822a 0x15e05b8002800b 0xa02dc0fb0005 0xccc001405d8662))) (q (q (w 0x18e59a800280c3 0xa032c2e70005 0xd040014069831e 0x1b6129800280d7) (w 0xa03ac0750005 0x40c00140779ace 0x1f61b0800280f7 0xa03fc3630005)) (q (w 0x5ac001408181ee 0x24606780028107 0xa000c0010005 0x9c04840038056) (w 0x37472e80c8804f 0x1b2015c24b059a 0x1f403d40918b72 0x840a940238046))))) (q (q (q (q (w 0x2014084808a8043 0x524000802280f7 0x1f60a480490047 0x1b2015c02b0079) (w 0xba41f8802b00b6 0xf401a827d0102 0x1f400685b9003e 0x36011814912c6)) (q (w 0x36006801b0291 0x1c07c401f804a 0x1bc0338018800f 0x7bc3e64019810a) (w 0x5c00980450072 0x1fc09180428027 0x5e0a480750002 0x3453d81010085))) (q (q (w 0xa34040402380ae 0x93c12e83f105ca 0xbc01f800304a2 0x1bdc3878025801a) (w 0x3402b808f0046 0x129c025882c8057 0x6e4015882300ae 0x3812017c0170292)) (q (w 0x5e0a480170056 0x75c0ee808d12c5 0x3ca00bc02f002e 0x4641fd886f00d2) (w 0xd62dc8030805f 0xc04171825d007d 0xd44b14039801a 0x940a48017008b)))) (q (q (q (w 0x1c3c02b800d011e 0x5240dc80230dee 0x1c3c01c405b9c0a 0x34011808f0dee) (w 0xc4012403980ae 0x1bdc387801f1a4a 0x16c00e807b0046 0x15c006808f002e)) (q (w 0x5e70289630292 0x6c03b83e50085 0x1e003802e803f 0x15c003829d142d) (w 0x94402081d4800f 0x1c2c583f10842 0x1e409e819d0466 0x3b402c8019009e))) (q (q (w 0x2401482c700ce 0x4400f807700c6 0x52400d8017001a 0x1b45be837c800f) (w 0xa60218148804b 0xa45be804d0b71 0x52400d801700da 0x1e3c07e4007800e)) (q (w 0x18c021800900ce 0xc4008801f00ee 0x16e4032803b00da 0x5c006804b003a) (w 0x1bea004c1490036 0x271c065825d05f2 0x8cc0238421012e 0x13c03c819d0b16)))))))) (q (q (q (q (q (w 0x3b402c83b1027a 0x6414682c700ce 0x4400f807700c6 0x24025800d0036) (w 0x5c1ab8149000e 0x1b4692801c8033 0x1e0a480070032 0x75c0a980890041)) (q (w 0x5241ab8017000e 0xf41358026800f 0x1b409085fb005a 0x6c026801f030a) (w 0x5c00e80df00ca 0x9200cc00d0292 0x8600d804d003e 0xfc437d825d012d))) (q (q (w 0xb1c1d88033037a 0x18c0298667051a 0x6c008801f00ee 0x840488021001a) (w 0x5241ab80170032 0xd1c0234019800e 0x349402a806d0022 0x6c00b8009003a)) (q (w 0x1c2003c0070292 0x1b41218b7d1cba 0x6c026801f010e 0x1e416380ec8013) (w 0x46006804900a2 0x54009809b0f79 0x640eb80090022 0x5c1ab8149000e)))) (q (q (q (w 0x122c02b8148800f 0x612003c199000e 0xdf40358001023a 0x60a480070036) (w 0x6c1be81c50455 0x122c01c83868013 0x241178c0700ae 0x52402b848b0002)) (q (w 0x93c04083f08003 0x184238808304a2 0xdf401f8117023a 0x2600d8007001a) (w 0x122c000802b180d 0x6025814900ae 0xec408087591015 0xa3412e803d005a))) (q (q (w 0x1bdc38782e105c6 0x15c6ab848b0046 0xdc3f1800d037a 0x15c000804b000e) (w 0x60a480090292 0x1c08b811d00b9 0x6c040800b06fa 0x600081dd0292)) (q (w 0xac00080450291 0x1cc0cb40098292 0x2d4c37d87a105f2 0x1c146805f058e) (w 0x2e1d8825d001a 0x12400780051041 0xc40f839f0016 0xdf401f803505ba))))) (q (q (w 0x15c000801b000e 0x5240048a1f1032 0x3a406f40038176 0xfc140801d023a) (w 0x6c003800d06fa 0x5244b180570916 0x10a000c0010006 0x1c00081490236)) (w 0x4e30332 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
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
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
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
  intro h40 h59 h92 h95 h107 h115 h125 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2576238 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3951,(R u1 Z9 1),(R u1 Z9 1)⟩,Z804,(R (R (R Z1654 u92 92) u95 95) u128 128),(R Z2750 u125 125)⟩,⟨⟨Z300,Z4034,Z300,Z300⟩,(R u82 Z999 82),(R u98 Z1938 98),(R u63 (R u59 Z3019 59) 63)⟩,⟨⟨Z512,Z4105,Z512,Z512⟩,Z1191,Z2233,Z3495⟩,⟨Z666,(R (R Z1393 u95 95) u123 123),Z2376,Z3832⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3971,(R u1 Z102 1),(R u1 Z102 1)⟩,Z820,(R u98 Z1735 98),Z2804⟩,⟨⟨Z336,Z4051,Z336,Z336⟩,Z1063,(R u40 Z2013 40),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z555,(R Z4121 u107 107),Z555,Z555⟩,Z1224,(R (R Z2297 u47 47) u61 61),Z3591⟩,⟨Z716,Z1479,(R (R Z2458 u47 47) u64 64),Z3897⟩⟩,⟨⟨⟨Z185,Z3990,Z185,Z185⟩,(R u82 (R u65 Z864 65) 82),(R u98 Z1827 98),(R Z2907 u128 128)⟩,⟨⟨Z380,(R Z4068 u107 107),Z380,Z380⟩,(R u18 Z1094 18),Z2096,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z615 u92 92),Z4138,(R Z615 u92 92),(R Z615 u92 92)⟩,Z1268,(R Z2327 u125 125),Z3661⟩,⟨Z757,Z1514,(R u34 (R u18 Z2560 18) 34),Z3915⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4010,(R u65 Z233 65),(R u65 Z233 65)⟩,Z935,Z1888,(R (R Z2964 u123 123) u125 125)⟩,⟨⟨(R u65 Z437 65),Z4086,(R u65 Z437 65),(R u65 Z437 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3397⟩,⟨⟨Z646,(R Z4155 u115 115),Z646,Z646⟩,(R u82 Z1319 82),Z2356,Z3762⟩,⟨Z782,Z1542,(R Z2696 u115 115),Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,Z808,Z1659,Z2755⟩,⟨⟨Z314,Z4038,Z314,Z314⟩,(R u82 Z1012 82),(R Z1955 u104 104),(R u63 (R u59 Z3029 59) 63)⟩,⟨⟨Z524,Z4109,Z524,Z524⟩,Z1202,Z2241,Z3506⟩,⟨Z679,Z1401,Z2380,Z3855⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3975 u115 115),(R u65 Z125 65),(R u65 Z125 65)⟩,Z824,(R u98 Z1740 98),(R u127 Z2841 127)⟩,⟨⟨Z343,Z4055,Z343,Z343⟩,Z1070,(R u40 Z2020 40),(R (R Z3123 u92 92) u128 128)⟩,⟨⟨Z569,Z4125,Z569,Z569⟩,Z1228,Z2303,Z3613⟩,⟨Z720,(R (R Z1495 u95 95) u125 125),(R (R Z2482 u104 104) u128 128),Z3902⟩⟩,⟨⟨⟨Z194,Z3994,Z194,Z194⟩,(R u82 Z901 82),(R u98 Z1840 98),Z2912⟩,⟨⟨(R Z401 u104 104),(R Z4073 u115 115),(R Z401 u104 104),(R Z401 u104 104)⟩,(R u82 Z1108 82),Z2117,Z3318⟩,⟨⟨Z619,(R Z4142 u115 115),Z619,Z619⟩,Z1280,Z2332,Z3688⟩,⟨Z765,Z1528,(R u98 (R u82 Z2586 82) 98),Z3919⟩⟩,⟨⟨⟨Z244,Z4014,Z244,Z244⟩,Z949,Z1898,Z2992⟩,⟨⟨(R u65 Z446 65),(R Z4092 u115 115),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1158,(R u98 Z2163 98),Z3451⟩,⟨⟨Z651,Z4159,Z651,Z651⟩,(R u82 Z1332 82),Z2361,Z3793⟩,⟨Z786,Z1548,(R (R Z2721 u55 55) u61 61),Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3960,(R u65 Z28 65),(R u65 Z28 65)⟩,Z812,(R u98 (R u65 Z1689 65) 98),Z2783⟩,⟨⟨Z328,Z4042,Z328,Z328⟩,Z1032,Z1999,(R u63 (R u59 Z3036 59) 63)⟩,⟨⟨Z531,Z4113,Z531,Z531⟩,Z1213,Z2265,Z3542⟩,⟨Z701,Z1418,(R u127 Z2418 127),Z3873⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3979,(R u65 Z129 65),(R u65 Z129 65)⟩,Z828,Z1751,(R Z2855 u115 115)⟩,⟨⟨Z347,(R Z4059 u115 115),Z347,Z347⟩,Z1076,(R u40 Z2028 40),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z596,Z4129,Z596,Z596⟩,Z1232,Z2311,Z3618⟩,⟨Z724,Z1500,(R (R Z2487 u104 104) u128 128),(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3998,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z907 82),Z1866,(R u59 Z2928 59)⟩,⟨⟨(R Z405 u104 104),Z4077,(R Z405 u104 104),(R Z405 u104 104)⟩,(R u82 Z1115 82),(R u34 Z2131 34),Z3327⟩,⟨⟨Z625,Z4147,Z625,Z625⟩,(R u18 Z1290 18),Z2339,Z3733⟩,⟨(R Z774 u95 95),Z1533,(R u59 Z2609 59),Z3924⟩⟩,⟨⟨⟨Z276,Z4019,Z276,Z276⟩,(R Z967 u115 115),(R u40 (R u34 Z1906 34) 40),Z2998⟩,⟨⟨(R u65 Z452 65),Z4097,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1177 u95 95),(R u59 Z2190 59),Z3460⟩,⟨⟨Z656,Z4163,Z656,Z656⟩,Z1349,Z2365,Z3806⟩,⟨Z790,Z1552,Z2727,Z3940⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3966,(R u65 Z32 65),(R u65 Z32 65)⟩,Z816,(R u34 (R Z1729 u2 2) 34),Z2794⟩,⟨⟨Z332,Z4046,Z332,Z332⟩,Z1052,(R Z2007 u104 104),(R u59 Z3074 59)⟩,⟨⟨Z543,(R Z4117 u107 107),Z543,Z543⟩,Z1217,Z2269,Z3561⟩,⟨Z710,(R (R Z1470 u31 31) u61 61),(R Z2430 u107 107),Z3879⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,(R u18 (R u1 Z838 1) 18),(R (R Z1793 u107 107) u115 115),Z2886⟩,⟨⟨Z351,Z4063,Z351,Z351⟩,(R u18 Z1083 18),Z2065,Z3222⟩,⟨⟨Z606,Z4134,Z606,Z606⟩,Z1262,(R Z2323 u125 125),Z3633⟩,⟨(R (R Z750 u31 31) u47 47),Z1504,(R Z2537 u115 115),Z3911⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4005 u115 115),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z914 82),Z1880,(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u1 Z420 1),(R Z4081 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1126,(R u98 Z2145 98),Z3339⟩,⟨⟨Z633,Z4151,Z633,Z633⟩,(R u18 Z1299 18),Z2344,Z3745⟩,⟨Z778,Z1538,Z2690,Z3928⟩⟩,⟨⟨⟨Z288,(R Z4028 u115 115),Z288,Z288⟩,(R u18 Z974 18),(R u40 (R u34 Z1918 34) 40),Z3013⟩,⟨⟨Z497,Z4101,Z497,Z497⟩,Z1182,Z2228,Z3465⟩,⟨⟨Z660,Z4167,Z660,Z660⟩,(R (R Z1388 u92 92) u95 95),Z2370,Z3826⟩,⟨Z794,(R (R Z1630 u31 31) u64 64),Z2736,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3952,(R u1 Z11 1),(R u1 Z11 1)⟩,Z805,(R (R (R Z1655 u92 92) u95 95) u128 128),(R Z2751 u125 125)⟩,⟨⟨Z308,Z4035,Z308,Z308⟩,(R u82 Z1000 82),(R u98 Z1948 98),(R u63 (R u59 Z3023 59) 63)⟩,⟨⟨Z513,Z4106,Z513,Z513⟩,Z1192,Z2235,Z3496⟩,⟨Z669,Z1395,Z2377,Z3848⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3972,(R u65 Z115 65),(R u65 Z115 65)⟩,Z821,(R u98 Z1736 98),Z2805⟩,⟨⟨Z340,Z4052,Z340,Z340⟩,Z1064,(R u40 Z2014 40),(R (R (R Z3119 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z560 u107 107),(R Z4122 u107 107),(R Z560 u107 107),(R Z560 u107 107)⟩,Z1225,(R (R Z2299 u47 47) u61 61),Z3594⟩,⟨Z717,Z1481,Z2462,Z3899⟩⟩,⟨⟨⟨Z186,Z3991,Z186,Z186⟩,(R u82 (R u65 Z866 65) 82),(R u98 Z1828 98),(R (R Z2909 u104 104) u128 128)⟩,⟨⟨Z382,Z4069,Z382,Z382⟩,(R u18 Z1095 18),Z2109,(R u127 Z3260 127)⟩,⟨⟨(R Z616 u92 92),Z4139,(R Z616 u92 92),(R Z616 u92 92)⟩,Z1273,(R Z2328 u125 125),Z3670⟩,⟨Z759,Z1515,(R u34 (R u18 Z2561 18) 34),Z3916⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4011,(R u65 Z237 65),(R u65 Z237 65)⟩,Z936,Z1892,Z2965⟩,⟨⟨(R u65 Z440 65),Z4089,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2158 98),Z3427⟩,⟨⟨Z647,(R Z4156 u115 115),Z647,Z647⟩,(R u82 Z1322 82),Z2357,Z3763⟩,⟨Z783,Z1545,(R Z2697 u115 115),Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,Z809,(R u34 (R u1 Z1666 1) 34),Z2776⟩,⟨⟨Z317,(R Z4039 u107 107),Z317,Z317⟩,(R Z1021 u92 92),Z1958,(R u63 (R u59 Z3030 59) 63)⟩,⟨⟨Z525,Z4110,Z525,Z525⟩,Z1210,Z2242,Z3536⟩,⟨Z694,Z1406,Z2381,Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3976,(R u65 Z126 65),(R u65 Z126 65)⟩,Z825,(R u98 Z1742 98),(R u127 Z2846 127)⟩,⟨⟨Z344,Z4056,Z344,Z344⟩,Z1072,(R u40 Z2021 40),Z3177⟩,⟨⟨Z575,Z4126,Z575,Z575⟩,Z1229,Z2304,Z3614⟩,⟨Z721,(R (R Z1496 u95 95) u125 125),(R Z2484 u128 128),Z3903⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z3995 u107 107),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u82 Z902 82),(R u98 Z1841 98),(R u59 Z2914 59)⟩,⟨⟨(R Z402 u104 104),Z4074,(R Z402 u104 104),(R Z402 u104 104)⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3319⟩,⟨⟨Z620,Z4144,Z620,Z620⟩,Z1282,Z2333,Z3697⟩,⟨Z768,Z1529,(R u98 (R u82 Z2587 82) 98),Z3920⟩⟩,⟨⟨⟨Z247,Z4015,Z247,Z247⟩,Z951,Z1900,Z2994⟩,⟨⟨(R u65 Z447 65),Z4094,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1161,(R u59 Z2173 59),Z3452⟩,⟨⟨Z652,Z4160,Z652,Z652⟩,(R u82 Z1334 82),Z2362,Z3794⟩,⟨Z787,Z1549,(R (R Z2722 u55 55) u61 61),Z3937⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3962,(R u65 Z29 65),(R u65 Z29 65)⟩,Z813,(R u98 (R u65 Z1692 65) 98),Z2787⟩,⟨⟨Z329,Z4043,Z329,Z329⟩,Z1037,Z2003,(R u63 (R u59 Z3037 59) 63)⟩,⟨⟨Z536,(R Z4114 u107 107),Z536,Z536⟩,Z1214,Z2266,Z3543⟩,⟨Z702,Z1447,(R u127 Z2422 127),Z3874⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3980,(R u65 Z130 65),(R u65 Z130 65)⟩,Z829,Z1763,Z2859⟩,⟨⟨Z348,Z4060,Z348,Z348⟩,(R u18 Z1077 18),(R u40 Z2029 40),(R (R Z3201 u61 61) u64 64)⟩,⟨⟨Z598,Z4130,Z598,Z598⟩,Z1233,Z2313,Z3619⟩,⟨(R (R Z747 u31 31) u47 47),Z1501,Z2488,Z3908⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4000,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u82 Z909 82),Z1874,Z2947⟩,⟨⟨(R u1 Z408 1),Z4078,(R u1 Z408 1),(R u1 Z408 1)⟩,(R u82 Z1119 82),(R u34 Z2132 34),Z3328⟩,⟨⟨Z628,Z4148,Z628,Z628⟩,(R u18 Z1293 18),Z2341,Z3735⟩,⟨(R Z775 u95 95),Z1534,(R u59 Z2614 59),Z3925⟩⟩,⟨⟨⟨Z277,Z4021,Z277,Z277⟩,Z970,(R u34 Z1911 34),Z3003⟩,⟨⟨Z459,Z4098,Z459,Z459⟩,(R Z1179 u95 95),(R Z2192 u47 47),Z3462⟩,⟨⟨Z657,Z4164,Z657,Z657⟩,(R u59 Z1350 59),Z2367,Z3809⟩,⟨Z791,Z1606,Z2729,Z3942⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z3968,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z817,(R u98 Z1730 98),Z2795⟩,⟨⟨Z333,Z4048,Z333,Z333⟩,Z1053,(R Z2008 u104 104),(R u59 Z3075 59)⟩,⟨⟨Z544,(R (R Z4118 u107 107) u115 115),Z544,Z544⟩,Z1218,(R Z2270 u107 107),Z3581⟩,⟨Z711,(R (R Z1471 u31 31) u61 61),Z2435,Z3881⟩⟩,⟨⟨⟨Z173,Z3985,Z173,Z173⟩,(R u18 (R u1 Z840 1) 18),(R (R Z1796 u107 107) u115 115),Z2892⟩,⟨⟨Z352,Z4064,Z352,Z352⟩,(R u18 Z1087 18),Z2076,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R Z612 u92 92),(R Z4135 u115 115),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1264,Z2324,Z3635⟩,⟨Z751,Z1510,(R Z2538 u115 115),(R Z3912 u115 115)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4006 u115 115),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 (R Z916 u66 66) 82),Z1881,(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u1 Z423 1),(R Z4082 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1129,(R u98 Z2148 98),Z3341⟩,⟨⟨Z634,Z4152,Z634,Z634⟩,(R u18 Z1302 18),Z2345,Z3756⟩,⟨Z779,Z1539,Z2691,(R Z3929 u107 107)⟩⟩,⟨⟨⟨Z293,Z4030,Z293,Z293⟩,(R u18 Z981 18),(R u34 Z1924 34),Z3015⟩,⟨⟨Z498,Z4102,Z498,Z498⟩,Z1184,Z2229,Z3467⟩,⟨Z663,(R (R (R Z1389 u92 92) u95 95) u123 123),Z2371,Z3827⟩,⟨Z795,(R (R Z1631 u31 31) u64 64),Z2739,Z3948⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3954,(R u1 Z12 1),(R u1 Z12 1)⟩,Z806,(R (R Z1656 u95 95) u128 128),(R Z2752 u125 125)⟩,⟨⟨Z309,Z4036,Z309,Z309⟩,(R u82 Z1008 82),(R u98 Z1949 98),(R u63 (R u59 Z3024 59) 63)⟩,⟨⟨Z517,Z4107,Z517,Z517⟩,Z1197,Z2236,Z3498⟩,⟨Z670,Z1399,Z2378,Z3849⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3973,(R u65 Z116 65),(R u65 Z116 65)⟩,Z822,(R u98 Z1737 98),(R u127 Z2834 127)⟩,⟨⟨Z341,Z4053,Z341,Z341⟩,Z1065,(R u40 Z2016 40),(R (R (R Z3120 u92 92) u123 123) u128 128)⟩,⟨⟨(R Z561 u107 107),(R Z4123 u107 107),(R Z561 u107 107),(R Z561 u107 107)⟩,Z1226,(R (R Z2300 u47 47) u61 61),Z3595⟩,⟨Z718,Z1490,Z2468,Z3900⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3992,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z894 18),(R u98 Z1829 98),(R (R Z2910 u104 104) u128 128)⟩,⟨⟨Z391,Z4070,Z391,Z391⟩,(R u82 Z1103 82),(R Z2112 u107 107),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R Z617 u92 92),Z4140,(R Z617 u92 92),(R Z617 u92 92)⟩,Z1274,Z2329,Z3680⟩,⟨Z761,Z1516,(R u98 (R u82 Z2577 82) 98),Z3917⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4012,(R u65 Z238 65),(R u65 Z238 65)⟩,Z941,Z1893,Z2966⟩,⟨⟨(R u65 Z441 65),Z4090,(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3441⟩,⟨⟨Z648,(R Z4157 u115 115),Z648,Z648⟩,(R u82 Z1323 82),Z2358,Z3764⟩,⟨Z784,Z1546,Z2700,(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,Z810,(R u34 (R u1 Z1668 1) 34),Z2781⟩,⟨⟨Z318,Z4040,Z318,Z318⟩,Z1023,(R u40 Z1962 40),(R u63 (R u59 Z3031 59) 63)⟩,⟨⟨Z529,Z4111,Z529,Z529⟩,Z1211,Z2261,Z3538⟩,⟨Z695,Z1407,(R u127 Z2411 127),Z3866⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3977,(R u65 Z127 65),(R u65 Z127 65)⟩,Z826,(R u98 (R Z1745 u66 66) 98),(R u127 Z2847 127)⟩,⟨⟨Z345,Z4057,Z345,Z345⟩,Z1074,(R u40 Z2025 40),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨Z592,(R Z4127 u115 115),Z592,Z592⟩,Z1230,Z2306,Z3615⟩,⟨Z722,(R (R Z1497 u95 95) u125 125),(R (R Z2485 u104 104) u128 128),Z3905⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z3996 u107 107),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z903 82),(R Z1850 u104 104),(R u59 Z2916 59)⟩,⟨⟨(R Z403 u104 104),Z4075,(R Z403 u104 104),(R Z403 u104 104)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3321⟩,⟨⟨Z621,Z4145,Z621,Z621⟩,Z1286,Z2335,Z3719⟩,⟨(R Z771 u95 95),Z1530,(R u59 Z2596 59),Z3921⟩⟩,⟨⟨⟨(R Z270 u2 2),Z4016,(R Z270 u2 2),(R Z270 u2 2)⟩,Z960,Z1901,Z2995⟩,⟨⟨(R u65 Z449 65),Z4095,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1162,(R u59 Z2180 59),Z3456⟩,⟨⟨Z653,Z4161,Z653,Z653⟩,(R Z1337 u92 92),Z2363,Z3801⟩,⟨Z788,Z1550,(R (R Z2724 u55 55) u61 61),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3964,(R u65 Z30 65),(R u65 Z30 65)⟩,Z814,(R u98 (R u65 Z1694 65) 98),Z2788⟩,⟨⟨Z330,(R Z4044 u115 115),Z330,Z330⟩,Z1038,(R Z2005 u104 104),(R u59 Z3042 59)⟩,⟨⟨Z539,(R Z4115 u107 107),Z539,Z539⟩,Z1215,Z2267,Z3553⟩,⟨Z703,(R Z1468 u31 31),(R u127 Z2424 127),Z3875⟩⟩,⟨⟨⟨Z139,Z3982,Z139,Z139⟩,Z830,Z1764,(R u40 Z2875 40)⟩,⟨⟨Z349,Z4061,Z349,Z349⟩,(R u18 Z1081 18),(R u40 Z2031 40),(R Z3203 u64 64)⟩,⟨⟨Z600,Z4131,Z600,Z600⟩,Z1235,Z2315,Z3620⟩,⟨(R (R Z748 u31 31) u47 47),Z1502,Z2499,Z3909⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4003,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z910 82),Z1875,Z2948⟩,⟨⟨(R u1 Z414 1),Z4079,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u82 Z1120 82),(R u34 Z2134 34),Z3335⟩,⟨⟨Z630,Z4149,Z630,Z630⟩,(R u18 Z1296 18),Z2342,Z3739⟩,⟨(R Z776 u95 95),Z1535,Z2647,Z3926⟩⟩,⟨⟨⟨Z282,(R Z4023 u107 107),Z282,Z282⟩,(R u18 Z971 18),(R u40 (R u34 Z1916 34) 40),Z3004⟩,⟨⟨Z460,Z4099,Z460,Z460⟩,(R Z1180 u95 95),Z2223,Z3463⟩,⟨⟨Z658,Z4165,Z658,Z658⟩,(R u59 Z1351 59),Z2368,Z3816⟩,⟨Z792,(R (R Z1628 u31 31) u64 64),Z2732,Z3944⟩⟩⟩,⟨⟨⟨⟨Z88,Z3969,Z88,Z88⟩,Z818,(R u98 Z1731 98),Z2799⟩,⟨⟨Z334,Z4049,Z334,Z334⟩,Z1057,(R Z2009 u104 104),(R u59 Z3081 59)⟩,⟨⟨Z546,(R Z4119 u107 107),Z546,Z546⟩,Z1222,(R Z2271 u107 107),Z3582⟩,⟨Z713,(R (R Z1473 u31 31) u61 61),(R u40 Z2446 40),Z3895⟩⟩,⟨⟨⟨Z176,Z3986,Z176,Z176⟩,(R u82 (R u65 Z859 65) 82),(R u40 (R u34 Z1810 34) 40),Z2898⟩,⟨⟨Z353,Z4066,Z353,Z353⟩,(R u18 Z1088 18),Z2077,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z613,Z4136,Z613,Z613⟩,Z1265,(R Z2325 u125 125),Z3639⟩,⟨Z754,Z1512,(R u34 (R u18 Z2551 18) 34),Z3913⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4008,(R u65 Z231 65),(R u65 Z231 65)⟩,Z917,Z1886,(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u1 Z426 1),Z4083,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1150 u31 31),(R u98 Z2151 98),Z3352⟩,⟨⟨Z643,(R Z4153 u115 115),Z643,Z643⟩,(R u18 Z1303 18),Z2348,Z3758⟩,⟨Z780,Z1540,Z2692,Z3930⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4032,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z984 18),(R u98 Z1936 98),Z3016⟩,⟨⟨(R Z509 u66 66),(R Z4103 u107 107),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1187,Z2230,Z3488⟩,⟨Z664,(R (R (R Z1390 u92 92) u95 95) u123 123),Z2374,Z3829⟩,⟨Z796,Z1646,(R Z2747 u125 125),Z3949⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z3955 u115 115),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z807,(R (R (R Z1657 u92 92) u95 95) u128 128),Z2753⟩,⟨⟨Z310,Z4037,Z310,Z310⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R u63 (R u59 Z3025 59) 63)⟩,⟨⟨Z519,(R Z4108 u115 115),Z519,Z519⟩,Z1200,Z2240,Z3500⟩,⟨Z671,Z1400,Z2379,Z3854⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3974,(R u65 Z117 65),(R u65 Z117 65)⟩,Z823,(R u98 Z1739 98),(R u127 Z2840 127)⟩,⟨⟨Z342,(R Z4054 u107 107),Z342,Z342⟩,Z1069,(R u40 Z2019 40),(R (R (R Z3122 u92 92) u123 123) u128 128)⟩,⟨⟨Z565,Z4124,Z565,Z565⟩,Z1227,(R (R Z2302 u47 47) u61 61),Z3596⟩,⟨Z719,(R Z1494 u95 95),Z2474,Z3901⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3993,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u18 (R Z900 u2 2) 18),(R u98 Z1839 98),(R (R Z2911 u104 104) u128 128)⟩,⟨⟨Z400,Z4072,Z400,Z400⟩,(R u82 Z1107 82),(R Z2114 u107 107),Z3317⟩,⟨⟨Z618,(R Z4141 u115 115),Z618,Z618⟩,Z1277,Z2330,Z3684⟩,⟨Z763,Z1527,(R u98 (R u82 Z2583 82) 98),Z3918⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4013,(R u65 Z239 65),(R u65 Z239 65)⟩,Z948,Z1894,Z2989⟩,⟨⟨(R u65 Z443 65),(R Z4091 u115 115),(R u65 Z443 65),(R u65 Z443 65)⟩,Z1156,(R u98 Z2161 98),Z3445⟩,⟨⟨Z650,Z4158,Z650,Z650⟩,(R u82 Z1331 82),Z2359,Z3774⟩,⟨Z785,Z1547,Z2710,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3959,(R u65 Z27 65),(R u65 Z27 65)⟩,Z811,(R u34 (R u1 Z1669 1) 34),Z2782⟩,⟨⟨Z320,Z4041,Z320,Z320⟩,Z1025,(R (R Z1984 u47 47) u55 55),(R u63 (R u59 Z3035 59) 63)⟩,⟨⟨Z530,Z4112,Z530,Z530⟩,Z1212,Z2262,Z3540⟩,⟨Z698,Z1412,(R u127 Z2416 127),Z3868⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3978,(R u65 Z128 65),(R u65 Z128 65)⟩,Z827,Z1746,(R u127 Z2852 127)⟩,⟨⟨Z346,Z4058,Z346,Z346⟩,Z1075,(R u40 Z2026 40),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z595,Z4128,Z595,Z595⟩,Z1231,Z2309,Z3617⟩,⟨Z723,(R (R Z1499 u95 95) u125 125),(R (R Z2486 u104 104) u128 128),Z3906⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3997,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z906 82),Z1852,Z2922⟩,⟨⟨(R Z404 u104 104),Z4076,(R Z404 u104 104),(R Z404 u104 104)⟩,(R u82 Z1114 82),(R u34 Z2126 34),Z3323⟩,⟨⟨Z622,Z4146,Z622,Z622⟩,Z1288,Z2337,Z3724⟩,⟨(R Z773 u95 95),Z1532,(R u59 Z2603 59),Z3923⟩⟩,⟨⟨⟨Z275,Z4017,Z275,Z275⟩,(R Z966 u115 115),Z1903,Z2997⟩,⟨⟨(R u65 Z450 65),Z4096,(R u65 Z450 65),(R u65 Z450 65)⟩,(R Z1176 u95 95),(R u59 Z2186 59),Z3458⟩,⟨⟨Z654,Z4162,Z654,Z654⟩,Z1341,Z2364,Z3803⟩,⟨Z789,Z1551,(R (R Z2726 u55 55) u61 61),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3965,(R u65 Z31 65),(R u65 Z31 65)⟩,Z815,(R u98 (R u65 Z1695 65) 98),Z2793⟩,⟨⟨Z331,Z4045,Z331,Z331⟩,Z1051,(R Z2006 u104 104),Z3071⟩,⟨⟨Z541,(R Z4116 u107 107),Z541,Z541⟩,Z1216,Z2268,Z3555⟩,⟨Z706,(R (R Z1469 u31 31) u61 61),(R u127 Z2428 127),Z3878⟩⟩,⟨⟨⟨(R Z165 u2 2),Z3983,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 (R u1 Z833 1) 18),Z1779,(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z350,Z4062,Z350,Z350⟩,(R u18 Z1082 18),Z2064,Z3221⟩,⟨⟨Z604,Z4132,Z604,Z604⟩,Z1259,Z2317,Z3632⟩,⟨(R (R Z749 u31 31) u47 47),Z1503,Z2512,Z3910⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4004,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z912 82),Z1877,Z2958⟩,⟨⟨(R u1 Z417 1),Z4080,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1121 82),(R u34 Z2137 34),Z3337⟩,⟨⟨Z632,Z4150,Z632,Z632⟩,(R u18 Z1297 18),Z2343,Z3741⟩,⟨Z777,Z1536,Z2671,Z3927⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,(R u18 Z972 18),(R u40 (R u34 Z1917 34) 40),Z3007⟩,⟨⟨Z486,Z4100,Z486,Z486⟩,(R Z1181 u95 95),Z2224,Z3464⟩,⟨⟨Z659,Z4166,Z659,Z659⟩,Z1381,Z2369,Z3823⟩,⟨Z793,(R (R Z1629 u31 31) u64 64),Z2733,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z3970 u107 107),(R u1 Z99 1),(R u1 Z99 1)⟩,Z819,(R u98 Z1732 98),Z2802⟩,⟨⟨Z335,Z4050,Z335,Z335⟩,Z1058,Z2010,Z3111⟩,⟨⟨Z550,(R Z4120 u107 107),Z550,Z550⟩,Z1223,Z2276,Z3589⟩,⟨Z715,Z1478,(R u40 Z2450 40),Z3896⟩⟩,⟨⟨⟨Z184,Z3988,Z184,Z184⟩,(R u82 (R u65 Z862 65) 82),(R u40 (R u34 Z1811 34) 40),(R (R Z2906 u104 104) u128 128)⟩,⟨⟨Z374,Z4067,Z374,Z374⟩,(R u18 Z1089 18),Z2088,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z614 u92 92),Z4137,(R Z614 u92 92),(R Z614 u92 92)⟩,Z1267,(R Z2326 u125 125),Z3641⟩,⟨Z755,Z1513,(R u34 (R u18 Z2557 18) 34),Z3914⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4009,(R u65 Z232 65),(R u65 Z232 65)⟩,Z924,Z1887,(R Z2962 u123 123)⟩,⟨⟨(R u65 Z434 65),Z4084,(R u65 Z434 65),(R u65 Z434 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3375⟩,⟨⟨Z645,(R Z4154 u115 115),Z645,Z645⟩,(R u18 Z1306 18),Z2351,Z3759⟩,⟨Z781,Z1541,Z2693,Z3931⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4033,(R Z298 u66 66),(R Z298 u66 66)⟩,(R u82 Z997 82),(R u98 Z1937 98),Z3017⟩,⟨⟨(R Z510 u66 66),Z4104,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1190,Z2232,Z3489⟩,⟨Z665,(R (R (R Z1392 u92 92) u95 95) u123 123),Z2375,Z3830⟩,⟨Z797,(R (R Z1653 u92 92) u95 95),(R Z2748 u125 125),(R Z3950 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
