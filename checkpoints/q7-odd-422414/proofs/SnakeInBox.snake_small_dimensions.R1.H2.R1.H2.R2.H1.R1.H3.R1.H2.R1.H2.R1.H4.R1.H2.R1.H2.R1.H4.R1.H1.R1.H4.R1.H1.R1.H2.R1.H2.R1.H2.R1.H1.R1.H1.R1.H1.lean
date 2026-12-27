import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s2326049 : Store4 := (node (node (node (node (node (lf 155655) (lf 101716906541208) (lf 66528037642281) (lf 1982578)) (node (lf 7674638256168252833928) (lf 58829979623499) (lf 1675403390463148084) (lf 7674638256168252833928)) (node (lf 103914386186389) (lf 1728595) (lf 3244331) (lf 103914386186389)) (node (lf 15906218155) (lf 119311441666201) (lf 3178861) (lf 15906218155))) (node (node (lf 11208417415) (lf 103915929829532) (lf 1630362445917470762) (lf 11208417415)) (node (lf 117108525703317) (lf 981897982156300426) (lf 13872528070709319761976) (lf 117108525703317)) (node (lf 2214830097) (lf 120410953375891) (lf 3522881) (lf 2214830097)) (node (lf 7583703081) (lf 120960977617098) (lf 3309941) (lf 7583703081))) (node (node (lf 10403045515) (lf 56630151028807) (lf 15906726093) (lf 10403045515)) (node (lf 117657945956486) (lf 15906611405) (lf 1056863) (lf 117657945956486)) (node (lf 1324114368224616454) (lf 16443416787) (lf 3342675) (lf 1324114368224616454)) (node (lf 7717937171) (lf 6376087639) (lf 3539327) (lf 7717937171))) (node (node (lf 5301723143) (lf 1035945575462789254) (lf 132506990543024) (lf 5301723143)) (node (lf 6107144219) (lf 114363102445710) (lf 3244303) (lf 6107144219)) (node (lf 15637881001) (lf 119311441649815) (lf 3342685) (lf 15637881001)) (node (lf 3422871575) (lf 1612345848116297766) (lf 136349911810076) (lf 3422871575)))) (node (node (node (lf 1204363) (lf 3422904347) (lf 132506789404841) (lf 131957099724906)) (node (lf 10403094675) (lf 12175256455500821782538) (lf 136905641320629) (lf 10403094675)) (node (lf 8117288054694580748428) (lf 63228026216531) (lf 3408183) (lf 8117288054694580748428)) (node (lf 15906218125) (lf 977398781112287384) (lf 3375473) (lf 15906218125))) (node (node (lf 110511187370119) (lf 3825606689) (lf 129758144512202) (lf 110511187370119)) (node (lf 204823) (lf 1679437) (lf 136905574121656) (lf 204823)) (node (lf 270353) (lf 981902380739747986) (lf 3227973) (lf 270353)) (node (lf 16174686381) (lf 990912328639266970) (lf 3424633) (lf 16174686381))) (node (node (lf 13624369291) (lf 56630151012359) (lf 132507057627309) (lf 13624369291)) (node (lf 84122774184073) (lf 44535523106831) (lf 1056881) (lf 84122774184073)) (node (lf 126455112851590) (lf 14564368533) (lf 3490135) (lf 126455112851590)) (node (lf 7852171315) (lf 778327) (lf 113259898847256) (lf 7852171315))) (node (node (lf 9731956871) (lf 14027399367) (lf 1666395641519816786) (lf 9731956871)) (node (lf 6107127819) (lf 62127843434569) (lf 3440927) (lf 6107127819)) (node (lf 7181017131) (lf 118761685926038) (lf 3309923) (lf 7181017131)) (node (lf 170427658059798) (lf 128108608413863) (lf 131955220676686) (lf 170427658059798)))) (node (node (node (lf 4764852231) (lf 172627352436762) (lf 136905372803241) (lf 4764852231)) (node (lf 14161207443) (lf 113813212455051) (lf 16712114357) (lf 14161207443)) (node (lf 2214813719) (lf 12470512451469814947858) (lf 3522871) (lf 2214813719)) (node (lf 11879637135) (lf 51133398278171) (lf 3391859) (lf 11879637135))) (node (node (lf 900812294652502150) (lf 1441222253261226016) (lf 1941613) (lf 900812294652502150)) (node (lf 5838659603) (lf 7315628109) (lf 16443613405) (lf 5838659603)) (node (lf 160532187676712) (lf 1744981) (lf 3375433) (lf 160532187676712)) (node (lf 132503030833297) (lf 14832853205) (lf 3219847) (lf 132503030833297))) (node (node (lf 112709673787531) (lf 127008023060679) (lf 13577380161132188991536) (lf 112709673787531)) (node (lf 6789122479188201341064) (lf 12322848423588720590862) (lf 3293443) (lf 6789122479188201341064)) (node (lf 3825606697) (lf 48934106587207) (lf 3359067) (lf 3825606697)) (node (lf 16443154611) (lf 194621209362531) (lf 131951596797976) (lf 16443154611))) (node (node (lf 13892706439) (lf 14564335817) (lf 134706483716307) (lf 13892706439)) (node (lf 120407060603027) (lf 132505178595529) (lf 3178789) (lf 120407060603027)) (node (lf 15771984011) (lf 1777753) (lf 3506535) (lf 15771984011)) (node (lf 466969) (lf 1044962122311188646) (lf 1785946) (lf 466969)))) (node (node (node (lf 11208302727) (lf 499757) (lf 1117020816129196200) (lf 11208302727)) (node (lf 29139004497941) (lf 129207314800843) (lf 66527500640313) (lf 29139004497941)) (node (lf 1288081172622163982) (lf 118211795902611) (lf 3522875) (lf 1288081172622163982)) (node (lf 96768433111182) (lf 12765570287955624935450) (lf 3539315) (lf 96768433111182))) (node (node (lf 2885902347) (lf 1745097) (lf 1639371844329504812) (lf 2885902347)) (node (lf 118207768879251) (lf 13758980237) (lf 16376365244) (lf 118207768879251)) (node (lf 12081004712) (lf 7852466261) (lf 3440975) (lf 12081004712)) (node (lf 434227) (lf 14832853149) (lf 3408255) (lf 434227))) (node (node (lf 1171471) (lf 127007486173319) (lf 132507057660081) (lf 1171471)) (node (lf 7969822190145161560200) (lf 114912858267791) (lf 3482023) (lf 7969822190145161560200)) (node (lf 15637749927) (lf 12617996333166656798742) (lf 3490139) (lf 15637749927)) (node (lf 12685058197) (lf 16242229475) (lf 1277980) (lf 12685058197))) (node (node (lf 7674566190327676371080) (lf 15638012041) (lf 133605831098546) (lf 7674566190327676371080)) (node (lf 119857237680266) (lf 132505178546321) (lf 3309861) (lf 119857237680266)) (node (lf 4094009387) (lf 12691760790363645214744) (lf 3441003) (lf 4094009387)) (node (lf 8120639529) (lf 66528037642343) (lf 136354072559706) (lf 8120639529))))) (node (node (node (node (lf 141838208024582) (lf 136351858458792) (lf 13282196226605859799080) (lf 2031736)) (node (lf 1204243) (lf 58829979639883) (lf 1675405039931916340) (lf 1204243)) (node (lf 103914386186381) (lf 50033618231379) (lf 3326251) (lf 103914386186381)) (node (lf 12685025453) (lf 136903762043033) (lf 3244397) (lf 12685025453))) (node (node (lf 13355901063) (lf 4094107697) (lf 1630361895557480490) (lf 13355901063)) (node (lf 954862087519248530) (lf 1053955576194228362) (lf 136905641238745) (lf 954862087519248530)) (node (lf 270365) (lf 133605092909203) (lf 3547567) (lf 270365)) (node (lf 7583703057) (lf 990912328639266970) (lf 3342709) (lf 7583703057))) (node (node (lf 11476787339) (lf 56630687899719) (lf 15906726061) (lf 11476787339)) (node (lf 117657878806662) (lf 15906480269) (lf 25636634718) (lf 117657878806662)) (node (lf 15503532199) (lf 14295916693) (lf 3359063) (lf 15503532199)) (node (lf 133602810945683) (lf 6376087631) (lf 119856431841296) (lf 133602810945683))) (node (node (lf 9961593089371192508422) (lf 5973286983) (lf 132506722107568) (lf 9961593089371192508422)) (node (lf 221203) (lf 113813011087502) (lf 3375389) (lf 221203)) (node (lf 15637749897) (lf 118211661586583) (lf 3318163) (lf 15637749897)) (node (lf 170428060811302) (lf 1612345848116068390) (lf 119860592590926) (lf 170428060811302)))) (node (node (node (lf 9799024774) (lf 1414163271698956314) (lf 136904835915977) (lf 136355146301546)) (node (lf 12013707411) (lf 12175328513094859710474) (lf 16443662549) (lf 12013707411)) (node (lf 8117414157133615939732) (lf 50033618214931) (lf 3424567) (lf 8117414157133615939732)) (node (lf 1450155) (lf 1117012018828214424) (lf 3457393) (lf 1450155))) (node (node (lf 92919001391241) (lf 1441222253529727024) (lf 129758144512170) (lf 92919001391241)) (node (lf 5838675991) (lf 6241755211) (lf 136905573990584) (lf 5838675991)) (node (lf 2214830105) (lf 1089988771796639890) (lf 3260741) (lf 2214830105)) (node (lf 11879653521) (lf 120410617757850) (lf 3449251) (lf 11879653521))) (node (node (lf 13624500363) (lf 118211393167559) (lf 1080994218401956012) (lf 13624500363)) (node (lf 119307280507029) (lf 43435743043599) (lf 3162371) (lf 119307280507029)) (node (lf 3288670247) (lf 16443482325) (lf 3539287) (lf 3288670247)) (node (lf 7852204085) (lf 778319) (lf 117657945423896) (lf 7852204085))) (node (node (lf 113809185431687) (lf 14564270279) (lf 1666395641519816754) (lf 113809185431687)) (node (lf 745499) (lf 44535523123217) (lf 3473695) (lf 745499)) (node (lf 7181000715) (lf 972895731106496662) (lf 3408231) (lf 7181000715)) (node (lf 1515577) (lf 127008828350631) (lf 136353267253326) (lf 1515577)))) (node (node (node (lf 2617434119) (lf 172626681348122) (lf 132506789159081) (lf 2617434119)) (node (lf 12013756563) (lf 129207314784459) (lf 16443416757) (lf 12013756563)) (node (lf 2214780943) (lf 12470512453668838203410) (lf 3359035) (lf 2214780943)) (node (lf 1450127) (lf 50033349713947) (lf 3424627) (lf 1450127))) (node (node (lf 1138699) (lf 630857) (lf 62129722712141) (lf 1138699)) (node (lf 188423) (lf 14027432139) (lf 15906611389) (lf 188423)) (node (lf 1417385) (lf 5973385299) (lf 3244363) (lf 1417385)) (node (lf 132503030800529) (lf 121510733455517) (lf 3416479) (lf 132503030800529))) (node (node (lf 95118293082253) (lf 118210990497927) (lf 13577380161131920359472) (lf 95118293082253)) (node (lf 7969714099905612644488) (lf 12322848423038629232654) (lf 3326211) (lf 7969714099905612644488)) (node (lf 7046832169) (lf 48934106587159) (lf 3391835) (lf 7046832169)) (node (lf 12685090997) (lf 194621209395299) (lf 136349643374616) (lf 12685090997))) (node (node (lf 97316511015053) (lf 15638077641) (lf 134156727894226) (lf 97316511015053)) (node (lf 120407060603019) (lf 114912858284177) (lf 3195173) (lf 120407060603019)) (node (lf 128654404575370) (lf 66526426882133) (lf 3178857) (lf 128654404575370)) (node (lf 991289) (lf 127558852591782) (lf 126458467762266) (lf 991289)))) (node (node (node (lf 13355786375) (lf 499741) (lf 1117024664621220008) (lf 13355786375)) (node (lf 46731190542357) (lf 120410416439435) (lf 13872528070710125199448) (lf 46731190542357)) (node (lf 1288081172622131214) (lf 133605361361107) (lf 3350935) (lf 1288081172622131214)) (node (lf 1450033) (lf 12765570287405265141786) (lf 3178869) (lf 1450033))) (node (node (lf 5033517067) (lf 1745101) (lf 16175177963) (lf 5033517067)) (node (lf 118207768879239) (lf 14832771277) (lf 15839494332) (lf 118207768879239)) (node (lf 1368103) (lf 7852499029) (lf 3457359) (lf 1368103)) (node (lf 7717953587) (lf 14832803997) (lf 3441023) (lf 7717953587))) (node (node (lf 1140973579) (lf 127008023044231) (lf 132506789224625) (lf 1140973579)) (node (lf 1269787) (lf 114363102478534) (lf 3514795) (lf 1269787)) (node (lf 12416589993) (lf 12617996332616565440534) (lf 3539291) (lf 12416589993)) (node (lf 16443220149) (lf 16242262243) (lf 126454307012636) (lf 16443220149))) (node (node (lf 7674638247921714299016) (lf 8560262142083443769480) (lf 2007157) (lf 7674638247921714299016)) (node (lf 119857170497674) (lf 1080978823360118984) (lf 3326245) (lf 119857170497674)) (node (lf 7315267629) (lf 136903762043093) (lf 3457387) (lf 7315267629)) (node (lf 8120639513) (lf 62129454243913) (lf 1884262) (lf 8120639513))))) (node (node (node (node (lf 1138823) (lf 4094058539) (lf 136905372803303) (lf 131956831289446)) (node (lf 3422740499) (lf 58829174300683) (lf 16712114419) (lf 3422740499)) (node (lf 121506572181645) (lf 63227757764691) (lf 3211569) (lf 121506572181645)) (node (lf 15906250925) (lf 136903762026649) (lf 3342701) (lf 15906250925))) (node (node (lf 13356032135) (lf 4094107681) (lf 130307900334283) (lf 13356032135)) (node (lf 1237015) (lf 1053962173263995018) (lf 136905641238713) (lf 1237015)) (node (lf 2214797329) (lf 133605361344659) (lf 3178821) (lf 2214797329)) (node (lf 11216124826914660876304) (lf 120960977617050) (lf 3252619) (lf 11216124826914660876304))) (node (node (lf 13624270987) (lf 56630687948871) (lf 16175177933) (lf 13624270987)) (node (lf 1253401) (lf 8707854109071898132620) (lf 8658034801) (lf 1253401)) (node (lf 127004935774343) (lf 14832836821) (lf 3424599) (lf 127004935774343)) (node (lf 12081062034) (lf 778331) (lf 1179664) (lf 12081062034))) (node (node (lf 9731956875) (lf 7047028807) (lf 1990771) (lf 9731956875)) (node (lf 6107127827) (lf 1712209) (lf 3359007) (lf 6107127827)) (node (lf 8560118009301034123400) (lf 118761685926086) (lf 3514795) (lf 8560118009301034123400)) (node (lf 170428060811286) (lf 1612345298024710182) (lf 1687630) (lf 170428060811286)))) (node (node (node (lf 1543626759) (lf 172627352502314) (lf 136904835915945) (lf 136355548954736)) (node (lf 10403111059) (lf 120410416455883) (lf 16443662517) (lf 10403111059)) (node (lf 8117414157133615939724) (lf 63227757748243) (lf 3473719) (lf 8117414157133615939724)) (node (lf 11879669903) (lf 1794139) (lf 3482023) (lf 11879669903))) (node (node (lf 110511187435657) (lf 1441222253529727008) (lf 129758144315562) (lf 110511187435657)) (node (lf 5838675991) (lf 7315497035) (lf 136904768684216) (lf 5838675991)) (node (lf 88521223381137) (lf 1089990970819895442) (lf 3293509) (lf 88521223381137)) (node (lf 16174686377) (lf 1810525) (lf 3539321) (lf 16174686377))) (node (node (lf 7453250302387237781643) (lf 127007486189767) (lf 1974385) (lf 7453250302387237781643)) (node (lf 119307280507017) (lf 12322848423588720623686) (lf 3187075) (lf 119307280507017)) (node (lf 3825541159) (lf 9003002018649834406036) (lf 3211609) (lf 3825541159)) (node (lf 12416622771) (lf 1859683) (lf 119856968712216) (lf 12416622771))) (node (node (lf 13892722831) (lf 15638012103) (lf 1666395641519685682) (lf 13892722831)) (node (lf 6107127827) (lf 132505178595533) (lf 3490079) (lf 6107127827)) (node (lf 1342130966025822218) (lf 118761685827734) (lf 3424615) (lf 1342130966025822218)) (node (lf 466997) (lf 127558852821190) (lf 119861129461846) (lf 466997)))) (node (node (node (lf 4764917767) (lf 1548349) (lf 136904835670185) (lf 4764917767)) (node (lf 14161240211) (lf 120410282221707) (lf 1117027414004367540) (lf 14161240211)) (node (lf 1812127759) (lf 120410953392339) (lf 3391803) (lf 1812127759)) (node (lf 1400975) (lf 12765570287955625001034) (lf 3473779) (lf 1400975))) (node (node (lf 2885804043) (lf 178126521466952) (lf 62129722712109) (lf 2885804043)) (node (lf 5838659591) (lf 14832738507) (lf 16376496348) (lf 5838659591)) (node (lf 1482921) (lf 6241820755) (lf 3342667) (lf 1482921)) (node (lf 1080961228892078224) (lf 14832853197) (lf 3359103) (lf 1080961228892078224))) (node (node (lf 112710479126669) (lf 127008023109831) (lf 132507057856721) (lf 112710479126669)) (node (lf 7969822190145161576596) (lf 114912858300615) (lf 3350935) (lf 7969822190145161576596)) (node (lf 11879653543) (lf 12617996333166656897094) (lf 3440987) (lf 11879653543)) (node (lf 12416622741) (lf 133606435250403) (lf 113260167282716) (lf 12416622741))) (node (node (lf 114910844690577) (lf 15638143177) (lf 134156727894194) (lf 114910844690577)) (node (lf 85772310036618) (lf 132505178595473) (lf 3227941) (lf 85772310036618)) (node (lf 1417261) (lf 66526426882121) (lf 3342697) (lf 1417261)) (node (lf 8120639529) (lf 127008761233574) (lf 128657491050586) (lf 8120639529)))) (node (node (node (lf 10134610055) (lf 12685058205) (lf 1925227) (lf 10134610055)) (node (lf 86321931657363) (lf 129206509461643) (lf 13872528070710125199416) (lf 86321931657363)) (node (lf 1288081172219478030) (lf 120410819158163) (lf 3375425) (lf 1288081172219478030)) (node (lf 7583703085) (lf 121510733439179) (lf 3228021) (lf 7583703085))) (node (node (lf 10403029131) (lf 14228750536) (lf 132507057873101) (lf 10403029131)) (node (lf 83573018345606) (lf 15906513101) (lf 134156258083004) (lf 83573018345606)) (node (lf 6912548903) (lf 14564368595) (lf 3490127) (lf 6912548903)) (node (lf 417811) (lf 14832738461) (lf 3473791) (lf 417811))) (node (node (lf 5301739535) (lf 963883583378350214) (lf 132506990739664) (lf 5301739535)) (node (lf 237595) (lf 936862535504150670) (lf 3547567) (lf 237595)) (node (lf 15637815465) (lf 119311441748167) (lf 3244381) (lf 15637815465)) (node (lf 3825623079) (lf 1892455) (lf 128653330300956) (lf 3825623079))) (node (node (lf 7674638256168252850316) (lf 1663051) (lf 66528306159701) (lf 7674638256168252850316)) (node (lf 1286173) (lf 941365585509941392) (lf 3162407) (lf 1286173)) (node (lf 11879686315) (lf 119311441764505) (lf 3506539) (lf 11879686315)) (node (lf 136901614280857) (lf 66527500754985) (lf 1917034) (lf 136901614280857))))) (node (node (node (node (lf 1204359) (lf 4094058523) (lf 132506789404873) (lf 136354877866086)) (node (lf 5570224147) (lf 58829979607051) (lf 136905641320661) (lf 5570224147)) (node (lf 6936696433977169445004) (lf 63228026200147) (lf 3359031) (lf 6936696433977169445004)) (node (lf 15906349229) (lf 136903761928345) (lf 3285391) (lf 15906349229))) (node (node (lf 84122371432583) (lf 4094042145) (lf 130307900137643) (lf 84122371432583)) (node (lf 47830433718291) (lf 1053962173398212746) (lf 136905574121688) (lf 47830433718291)) (node (lf 270361) (lf 1089990970954121427) (lf 3195205) (lf 270361)) (node (lf 11879686289) (lf 120960977551514) (lf 3375481) (lf 11879686289))) (node (node (lf 11476885643) (lf 47834057990151) (lf 16175177901) (lf 11476885643)) (node (lf 31337759285257) (lf 1695823) (lf 1056889) (lf 31337759285257)) (node (lf 15503515783) (lf 16443449557) (lf 3473751) (lf 15503515783)) (node (lf 1482805) (lf 6376054863) (lf 85772107743256) (lf 1482805))) (node (node (lf 113809185431691) (lf 99135754527527676485877768) (lf 64329148555347) (lf 113809185431691)) (node (lf 221195) (lf 62127843434573) (lf 3408159) (lf 221195)) (node (lf 1400875) (lf 972895731106496662) (lf 3260771) (lf 1400875)) (node (lf 170428060712982) (lf 128108608643271) (lf 128656685744206) (lf 170428060712982)))) (node (node (node (lf 2617368583) (lf 172627352502298) (lf 136905372803273) (lf 2617368583)) (node (lf 12013723795) (lf 129206509478091) (lf 16712114389) (lf 12013723795)) (node (lf 8117414157133615890572) (lf 63228026183699) (lf 3506487) (lf 8117414157133615890572)) (node (lf 1450151) (lf 51133398278219) (lf 3506545) (lf 1450151))) (node (node (lf 900812294115631238) (lf 1441222253529661472) (lf 129207784521898) (lf 900812294115631238)) (node (lf 188435) (lf 6241787981) (lf 1121530463204868280) (lf 188435)) (node (lf 10805805200) (lf 1089990970954113170) (lf 3342661) (lf 10805805200)) (node (lf 16174686353) (lf 1567303803253391388) (lf 3187075) (lf 16174686353))) (node (node (lf 86321394720907) (lf 113812943986823) (lf 13577380161132188991568) (lf 86321394720907)) (node (lf 119307280490633) (lf 12322848423588720623630) (lf 3227907) (lf 119307280490633)) (node (lf 7046766631) (lf 1761367) (lf 3342681) (lf 7046766631)) (node (lf 12685058227) (lf 63229100089443) (lf 1245208) (lf 12685058227))) (node (node (lf 13892706443) (lf 13490512009) (lf 1666395090623021106) (lf 13892706443)) (node (lf 6107127819) (lf 114912858316945) (lf 3522847) (lf 6107127819)) (node (lf 15772000427) (lf 118211594469526) (lf 3457383) (lf 15772000427)) (node (lf 466985) (lf 127558852821158) (lf 1753174) (lf 466985)))) (node (node (node (lf 4765048839) (lf 499765) (lf 1080992019110232232) (lf 4765048839)) (node (lf 14161436819) (lf 129206375243915) (lf 2039929) (lf 14161436819)) (node (lf 1288081172622163990) (lf 133605092925651) (lf 3506491) (lf 1288081172622163990)) (node (lf 1368207) (lf 12765570287955625000986) (lf 3506547) (lf 1368207))) (node (node (lf 5033287691) (lf 1679561) (lf 1639370194860736556) (lf 5033287691)) (node (lf 712727) (lf 15906480331) (lf 16376496316) (lf 712727)) (node (lf 1482925) (lf 7852433491) (lf 3408207) (lf 1482925)) (node (lf 1466419) (lf 121510733389981) (lf 3383707) (lf 1466419))) (node (node (lf 918828892453707914) (lf 118211393151111) (lf 132507057856689) (lf 918828892453707914)) (node (lf 7969822190145161576584) (lf 114912858300559) (lf 3449251) (lf 7969822190145161576584)) (node (lf 12416524455) (lf 12617996333166656897046) (lf 3473755) (lf 12416524455)) (node (lf 16443187381) (lf 15705358563) (lf 119857237147676) (lf 16443187381))) (node (node (lf 6493974569610265067656) (lf 14564270217) (lf 134156727763122) (lf 6493974569610265067656)) (node (lf 119857237680274) (lf 132505178579089) (lf 3260709) (lf 119857237680274)) (node (lf 3288703019) (lf 66526426882073) (lf 3391851) (lf 3288703019)) (node (lf 8120639513) (lf 1908841) (lf 131956025983066) (lf 8120639513)))) (node (node (node (lf 13355835527) (lf 12684992669) (lf 1630362445917470794) (lf 13355835527)) (node (lf 99516339658901) (lf 129207314768011) (lf 13872528070710125068344) (lf 99516339658901)) (node (lf 1318945) (lf 133605361377491) (lf 3440961) (lf 1318945)) (node (lf 3288670225) (lf 121510733373595) (lf 3277173) (lf 3288670225))) (node (node (lf 13624254603) (lf 1630279) (lf 132507057873069) (lf 13624254603)) (node (lf 117657945956498) (lf 14027432077) (lf 134156258083004) (lf 117657945956498)) (node (lf 6912532487) (lf 14832804051) (lf 3293523) (lf 6912532487)) (node (lf 942131) (lf 995415378645057692) (lf 3506559) (lf 942131))) (node (node (lf 5301723147) (lf 1035941177416278150) (lf 132506990739632) (lf 5301723147)) (node (lf 6107144219) (lf 114363102478478) (lf 3383707) (lf 6107144219)) (node (lf 12416524425) (lf 119311441748119) (lf 3277149) (lf 12416524425)) (node (lf 3825623063) (lf 1612345848116297798) (lf 131951865233436) (lf 3825623063))) (node (node (lf 7674638256168252850312) (lf 50033081294923) (lf 66528306159669) (lf 7674638256168252850312)) (node (lf 85837127663781805736280084) (lf 1080978823225868432) (lf 3309863) (lf 85837127663781805736280084)) (node (lf 12684992683) (lf 136903762043081) (lf 3539307) (lf 12684992683)) (node (lf 136901614182553) (lf 66528037642313) (lf 1966192) (lf 136901614182553))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xb7a307c2710479 0x1392308c2e304d2 0x139608b851d0b6e 0x184e2fd83f90c05) (w 0x45a30ac5b70a39 0xbbc16f461781d6 0x148230dc06d0c33 0x16ac2d4452189ba)) (q (w 0xf541f6451f8a3e 0x18761c0823c8b53 0x130a30fc3f90935 0x169a26fc4df0b6a) (w 0x16dc2da46218b6e 0x144e2db85128c47 0xf94312c4d90add 0x188e31185a68c4f))) (q (q (w 0x141a314c61f0986 0xa641d046218c42 0x18b60ac841a8c57 0x183a317c01d05c1) (w 0x18ce17086318566 0x18d617782f30479 0x160a31bc4dd09dd 0x8d421b85290b4a)) (q (w 0x18e62df84c2886f 0x13bc26184dd0b81 0x177e10d85de89df 0x46231dc0bb06d9) (w 0x18cc171463d81d6 0x18fe02083a68c67 0x1712320c3c50be1 0x126422946438252)))) (q (q (q (w 0x19160f981e28933 0x12da323c1cd0389 0x1472324c17f0302 0x10ec22e464b8a26) (w 0x193e19e86308c9b 0x11da328c3830959 0x10ec2144653890a 0x195e20784a68cab)) (q (w 0x14f229dc58d0a75 0x135c285453d8aca 0x142e079800a89af 0x145a2a8c5b70aa1) (w 0x16cc28a465989b6 0x156232dc4e70a2b 0x95416d46598cb2 0x16ee2dd84c28cbb))) (q (q (w 0x197e1da828d074d 0x3da30ec37d0c39 0x141a07bc0f90012 0x18840f340f98b6e) (w 0x198626d850e8a0f 0x13a42a2c5ab0a89 0x16dc2a1466386b2 0x135c27445438b4e)) (q (w 0x19961da823c8b6f 0x180a26dc4db09d9 0x149411a44ed83e6 0x4c426a84fa8ccf) (w 0x13ee04883a489ab 0x11d2334c4850955 0x16cc2a9466b890a 0x19be24284a68cdb))))) (q (q (q (q (w 0x180a338c53b09d5 0x11142304673898a 0x19de26386028ceb 0x19e60a1840907e5) (w 0xe8233dc5ab0a71 0x18542da467d8536 0xf8a2dac4c3045e 0xf242f743e387f2)) (q (w 0x19fe1e785fc8c2b 0x37c2f846818c02 0xc641b440df8bb2 0x15942df431986fa) (w 0x1a0e277811a8b7f 0x118a339c6730bfd 0x162a342c27104ea 0x101c13d458b89b2))) (q (q (w 0x61c216468785e2 0x8ec17f468982fe 0x964170468b8472 0x1a3e2d585928d1b) (w 0x1a4609981370405 0x14262c885b30a11 0x1282349c16104f5 0x192c10746958b4e)) (q (w 0x16bc2654697845a 0x4c400184f10d33 0x16462d985908d37 0xba051c3490145) (w 0x7cc305434984ee 0x133426580028d3b 0x133613482608997 0x128234fc02305c1)))) (q (q (q (w 0xb7a350c1e70c42 0x174a266c2e3099a 0x8f2351c1f103e6 0x137428c46a585e2) (w 0x136626c850c89bb 0xbf228cc29905c5 0x1a9e22f846104e6 0x1aa60218045085d)) (q (w 0x10aa355c3f90941 0xf2c2f246ad8876 0x1ac632082990d5f 0x1a5e260821b0d2d) (w 0x1ace23d82150971 0x1a5a35ac43b0969 0xec43324697837e 0x12e235bc3a10ccb))) (q (q (w 0x16342bd46b983a2 0x12ec0ed84b48d77 0x136626c856e8d7b 0x15da2b7c1bf041d) (w 0xd0419545778b66 0x1b0617882e08d7f 0x15e2361c4590895 0x11a420f85930b56)) (q (w 0x1b16203845c8b27 0xeaa363c34b0975 0xfdc25046c98532 0x1aae26086aa8d97) (w 0xeaa366c24d05c1 0x16ac2b646cf863e 0x1b4612a82e28b57 0x1b4e010802506dd)))))) (q (q (q (q (q (w 0xb6a36ac3450479 0x4dc0da46d78496 0x193e327836c836b 0x1174230815d0831) (w 0x1b6e1a3823c8db3 0xe9236ec25706dd 0x8f236fc23d068a 0xcfc11e46e184d6)) (q (w 0x12ac0b084168dc7 0x1a6429246e5894e 0x1a6a292c2350006 0x12ea34cc1b9037a) (w 0xd1c25a46e7842a 0x1bae19e83a08dd3 0xda2376c26b04b9 0x187431d46ef863e))) (q (q (w 0x1bc61a584728c77 0x12aa379c29905b5 0xda237ac4a702c2 0xe9237bc36f04d6) (w 0xf6237cc3ab056a 0x16cc27346fb87d6 0x130c311849e8b67 0x1bf633685b88c47)) (q (w 0xfca37fc4c3072a 0x11ca380c27304d2 0x124151470387aa 0x46a382c3a50742) (w 0x11ba383c1e50b6e 0xc2384c4230412 0x57c00dc01b04de 0x1c2e202846282bf)))) (q (q (q (w 0x185c2a9c5b30aa5 0x14922d9c0eb0732 0x155a386c30b0606 0x108c1ca857b0b1a) (w 0x9541b745578506 0x12402082de8af7 0x11a42b285968b1b 0x1104214470f8ab2)) (q (w 0x11da389c28f0e23 0x19842a44715836e 0x1c5623d87148cc3 0x45a38bc5b703c9) (w 0x16fc2a446638cc6 0x185a2dfc3590986 0x16e426144ef89de 0x14be29782348b73))) (q (q (w 0x152238cc455094d 0x2dc2df45498aca 0x1c6e26e85c08b7f 0x144238ec4c30426) (w 0x7942e085118a46 0x8c1b445238986 0x7c16d471f86ca 0x74171472185be)) (q (w 0x1b7636e82570e47 0x1c9638f825f06c9 0x1c9e16d872104c1 0xf7a394c0b7022d) (w 0x55c256472b87f2 0x8d2396c40d07de 0x9412e45298a52 0xfd2397c3ed07de))))) (q (q (q (q (w 0x18b41fa473184b2 0x1014253462d87da 0x1cd624284728e67 0xf7a39bc4850969) (w 0x3ac1cc4739879a 0x14b629682348e77 0x10da2dec5bd0985 0x53c201417b82f6)) (q (w 0x15620a7c3df07ca 0x1c6c26144378aca 0x15961fb83de8ab3 0xd3238dc0b703c9) (w 0x1564107473d8142 0x1cfe1d884b48ab3 0x10ac214804b0541 0x15b633d856c8e83))) (q (q (w 0x19ee26186fd072d 0xd9237ec2450599 0x101422e474384aa 0x1d1e02e81188e8b) (w 0x187a3a4c4c90bfd 0x2e418c461f898a 0x1a1e12686868633 0xa30bc3c50c2d)) (q (w 0x134c00144d189a2 0xe267800289a7 0x4c2267c4f10261 0x13d409844f189e6) (w 0x13d627b813089e7 0x8d2098c4f90261 0x14ac11a44f78a4e 0x99e2988266846b)))) (q (q (q (w 0x13f2261c5c10985 0x16c427844f98b5e 0x13de2d884f689e3 0xa27ec5a50b39) (w 0x169427940038b4a 0x149e2d2852889e7 0x13d2294c5870acd 0x161c11a44f58b0e)) (q (w 0x14ae2b1853e846b 0x14b2268c56309a1 0x146c281452d8ac6 0x134e28d84d28a07) (w 0x1ca228dc2bd0d85 0xf142d945318792 0x158e1e485be8a7f 0x14b61ba83730a59))) (q (q (w 0x14da2b3c2830df9 0x86c11645878cda 0x169616084608b3b 0x1b622d7c4df0a39) (w 0xcfc37845b1888a 0x11d41a084788b67 0xb4c33881188b7f 0x1b0e02282a48b83)) (q (w 0x112a378c2e105b6 0x1cca37ec4b9030e 0xc5c3a14729890e 0x1d3633685b88e97) (w 0xca23a7c3cd083d 0x16bc1184751812e 0x8c428f84a08b5f 0x118422e819b07ee))))))) (q (q (q (q (q (q (w 0x6dc18084768ea7 0x1d5e2bb841e8eab 0x1d6606d83010749 0x1d6e31c84db022d) (w 0xe543aec4370ae1 0x1d7e141824507be 0x114002826105c1 0x1c9c3b1c2a50ec3)) (q (w 0x1d9e21d87408ecb 0xd5420f86bb0a8d 0xc241418245079e 0x1bf637e84b48ed3) (w 0x123c25a476b891e 0xc0413e83a08edb 0x1dc618083688edf 0x12523b9c1db0975))) (q (q (w 0x1a3c2aa477583b6 0x1c3e38783948aab 0x12ea3bbc3f708b9 0x10a23bac4b50eea) (w 0x10c43a74779856a 0x1bfe14186fe8e9f 0x1dee1dd83bd0479 0x1df624583170e79)) (q (w 0x1dd4374c3450dd1 0xd94048832c8eff 0x1e0e128878186da 0x9443c2c40707d9) (w 0x1e0e11c87828f0f 0xdb23c4c25107d9 0x9a422e478b84a2 0x9cc22f478d84da)))) (q (q (q (w 0x14ac2b4478f88c2 0x8f2188c3d10622 0xf54214452b888a 0x12840e584808f23) (w 0x122c18b84728397 0x72e0e5849a8f27 0x1c123cac48d08e9 0xb323cbc43b088a)) (q (w 0x10a23ccc2af0556 0x1e23cdc43d0526 0xac40bd42b98572 0x5ee1fc844f08a6) (w 0xac615882ab083d 0x1e761fa826d07dd 0x1d023bbc77707bd 0x1e7e1ea8791056a))) (q (q (w 0xd923d0c25b06d9 0x9d432647a38f1a 0x10ec3d187a584e2 0x1e9e28e82308f47) (w 0x1ea61d380950655 0x1dc23d5c24506a9 0xa8c1d34771814a 0x1c141958009012a)) (q (w 0x188c359822c8547 0x1eb626a85a28d67 0xece1db83b30479 0x13ce279850102d9) (w 0xdb2280c4450969 0x12aa3d7c25106fe 0x10a23d8c1eb06e2 0x103c11e47b3887a))))) (q (q (q (q (w 0xdfc1bd823c8f6b 0x1ee620583ec8f6f 0x1cba3c4c40b0f11 0x8f23ddc3ed04d6) (w 0x183a1c3c387070a 0xe82307c3450576 0x1a2425d47a98f52 0x3c41d247bd8886)) (q (w 0x1c4614987108f7f 0x110c3e0c21f0975 0x1f1624784a68f87 0x104422f815b0959) (w 0xc243d547c78876 0x1f2633287368f57 0x7123e5c1870971 0x12a423b81cd0126))) (q (q (w 0xb0415b83a08f9b 0x1f3c1da87368f9f 0x8f23e8c31f0f6e 0x14c03b47d38576) (w 0x1f5e22384b68fab 0x1f6611e84450e6d 0x11d23edc31b0cca 0xfb23a8c4730ea2)) (q (w 0x9ac39347dd84aa 0xcf431547df85b6 0x1f8e14687a88fc3 0x6960d284f10a09) (w 0x13c612b862f06d9 0x141611c848f0dc9 0x8f2317c06705c5 0x72424147e58682)))) (q (q (q (w 0x18aa3f3c46908de 0x8f23f4c34b0682 0x8ec3f1476b8ed6 0x1fae25884a68fc7) (w 0x1db6332876d0479 0x1ad21d9c3b3074d 0x183c176823d068e 0x92c3c047ed84e2)) (q (w 0x10c16f47ef8472 0x1fc614e842f0087 0x1eca3f0c3450fc1 0x8e41df47b3851e) (w 0x6740d084d48fe7 0xff409e83e08feb 0x1fde05b811a87fb 0xb7a3fcc2b50da9))) (q (q (w 0xa3c30c47fb853a 0x197415b845c8c33 0x1a923fec2ed080a 0xbc436b46a585da) (w 0x8dc14787268fff 0x1e94374823c9003 0x56c23148038876 0x11840c184b6900b)) (q (w 0x197436182e0900f 0x2dc30b46c384aa 0x202e0e781c49013 0x1b8a406c43b0f1d) (w 0x96417146e3856a 0x20460b58422901f 0xcb23dfc3250f7d 0x2443a14813867a)))))) (q (q (q (q (q (w 0x15ea40ac25506da 0x18b240bc095011a 0x1dd240cc3ed04ea 0x12b240dc23b088a) (w 0x1ee240ec40d03fe 0xaf411e47b9849a 0x20861848356903f 0xd92411c30906a9)) (q (w 0xd92412c24b0646 0x1bc2413c31f0496 0x20a611b826b0f4a 0x14fa415c4910955) (w 0x183c253453f8152 0x2a4383482d896a 0x20c624684b6905f 0x1172419c4dd0421))) (q (q (w 0xf7a41ac23d0582 0xcf438244d989b2 0x13442d04837847a 0x12d4251845c9073) (w 0x3841cb483b888a 0x20fe276849c907b 0x210601080910015 0xa92421c3d5085d)) (q (w 0x19d2422c2e305de 0x58c256467585ee 0x118200dc01b02be 0xcf4239415f8326) (w 0x85425f4847868e 0x212e1ea88469093 0xfb41ed87cd0749 0x1bc17147cd880a)))) (q (q (q (w 0x213e19e8328909b 0xe8237dc4650df5 0x12e2428c3a7012a 0x50c1f74853843a) (w 0x215e15982a490ab 0x2260868089021d 0x8f242cc1590291 0x60c230485b84ea)) (q (w 0x59c160842c90bb 0x84431586b1047a 0x11dc28983d7068e 0x8b4300851d08f2) (w 0x24c06d84c10d2e 0xdbc1258369102e 0x18543578321011a 0x3c42ec821b0246))) (q (q (w 0xe0c2e746978c82 0x1a5c42fc1f109da 0x1904190808d06d2 0x10c437446978c2a) (w 0xe8c046800a90c3 0x1dde312877690c7 0x219612b806b05c1 0x218a433c6650749)) (q (w 0x190435786150dba 0x183c02083a28dbb 0x218e14d82db05c6 0x2a36ec60f0db9) (w 0x21ae037886980e2 0x2c11e82bd0fe1 0x10a430a82570496 0xd923f8c6b10d5e))))) (q (q (q (q (w 0x21b631586f30c1e 0x7ac234850903cd 0x142625384ad08f6 0x60c437c1490331) (w 0xdb2438c2210266 0x1a82439c3651082 0xfb41fa83f70276 0xfcc2d386ca8d43)) (q (w 0x2c0f286d301f2 0xf6c23b81b7011e 0x173c30181f70d42 0x13041be834706f6) (w 0x218c1b880a510da 0x15ec32082550e86 0x141a350c6af0c2a 0xfcc0fb849f0276))) (q (q (w 0x8f43db82750c06 0x1b3c23b828d08f6 0x205c1b880a50982 0x2c05c85cf011e) (w 0x218c3508633003a 0x15ec32082550e86 0x197224fc6af0c2a 0x9d411e828d0dba)) (q (w 0x1a8424f83db07da 0x15ec3a1886d10c6 0x1904357861504aa 0xdbc36e82da893f) (w 0x190430a836510c6 0x6fc0f245078d5e 0x12842d685110d43 0x180c1b884c107ee)))) (q (q (q (w 0x7dc05286a08983 0x173c1b787b70c06 0x1abc283828d0c3a 0x16b630a83650c82) (w 0x1aec365c861083d 0x9f42fe85ad0a1a 0x1a0430083650a0e 0x1854357864110da)) (q (w 0x17fa2d6c49f0bf6 0x107c355843108ba 0x143407c86bb0b4e 0x13042d686310d42) (w 0x127c2fd86010d02 0x2941b8886d0bfa 0x1edc30181f704fa 0xa3430e85cf06de))) (q (q (w 0xd9432086af0a0e 0x7400540f98c2a 0x11e4319808f0983 0xf5c43180f9108e) (w 0x1854436836506de 0x3e624f86410d5e 0x1abc07c824b0cc9 0xe9224fc6150c82)) (q (w 0x2c320849f0d2e 0x1abc30a80f904ae 0x95c14d86b684af 0x1abc07c824b0c82) (w 0x21ac31940f98c2a 0x190418a83210d5e 0x95e07c861506ba 0x7400580410cbd)))))))) (q (q (q (q (q (q (q (w 0x3e4190836d05c6 0x1abc12b86150c82 0x166426e856e893f 0x12ec23d821508d2) (w 0xc7c3008301096a 0x36c30a864101f2 0xf643f88681074e 0xaf424f82550bf6)) (q (w 0x8f418f83210d5e 0x190430a80f9062a 0x141e31f800a893f 0x1abc24f84f105be) (w 0x185432080f90642 0x74283449f84ae 0x127c125836d05c6 0x185407c83210d5e))) (q (q (w 0x180a24fc2570c82 0x7940f581f7095a 0x6fc23785990a22 0x18ec2e786010602) (w 0xdb405283210016 0x1c042fd868104e6 0xa3411e824b10e6 0x95c357829b062a)) (q (w 0x185432080f9063e 0x2c278849f0d62 0x1abc12b849f0536 0x185432080f90642) (w 0x1abc36b866483ef 0x190407c81f7073a 0x21ac17142578c2a 0x95c15d823d0496)))) (q (q (q (w 0xc8418a81f7073a 0x1854357864101f2 0x7de15982fc81f3 0xeac1d3833f0fa5) (w 0x11cc0e881c484af 0x215c17043ab88f2 0x141e32782e0893f 0xdbc1b4826b04bd)) (q (w 0x180418f84788a1b 0x11cc0e884788b5b 0x71423c41d1863e 0x1b7a0e8c31f03a2) (w 0x18561b486f70df2 0xfca31fc3b90bb1 0x9541fa464184ea 0xb7c13482568c9f))) (q (q (w 0xb041df425785c6 0x11a232fc4b9096e 0x16442364681879e 0x1aae0df81e28d2f) (w 0x95436885070af5 0xcf41ae86328a0f 0x9d4136836c86bb 0x1ac60e786b88d5f)) (q (w 0x1b0235cc3b9074d 0x10141f746c1849e 0x1b4e2b284a68d9f 0x11aa36bc3cf0be9) (w 0x103c22e46dd879e 0x1be632384aa8dbf 0x1be4323885b0951 0x121423a8473012e))))) (q (q (q (q (w 0x110440584b68e03 0x1be442387008fe3 0x11d423980970fe2 0xadc21746f9890a) (w 0x3742ec47018856 0x202e21f842a8fe3 0x215e08f80810c85 0xfd242dc79d04b9)) (q (w 0xf541f7486187aa 0x21b619f832890c7 0x12d2363c6c70929 0x110c21547cb8f96) (w 0x10ec22f487582de 0x21e614182cc90ef 0x12da43dc3230a19 0x28c068487d890a))) (q (q (w 0xb0422540a381ae 0x2f2225c4b70972 0x1f4a43fc3690e3e 0x10fc21647d38696) (w 0x202e0b7880a887f 0x220614f80f3074d 0x1142441c23b05f9 0xb4069488587f2)) (q (w 0x10ec3b986b4910f 0x12dc3e984ba8ee7 0x2226202845e8fa7 0x3d242ec44710b9) (w 0x1044402488b8092 0x223624884b4900b 0x8f2447c2830731 0x15b41ef489185f2)))) (q (q (q (w 0x1e04003825e8adb 0xf5437c4893865a 0x9d413585a8912b 0x225e20683ee8b53) (w 0xb7a44cc04901f5 0x189c2de489b8532 0x9cc20d4627879e 0x180c1bb85ce913b)) (q (w 0xd94136872486ef 0xc0421b883c913f 0x228e24881389143 0x214a281c5030a69) (w 0xaf425d4535891a 0x229e04f80d8914b 0x1b6a249c4930479 0x183c3e984b9057a))) (q (q (w 0x7f445346db84e2 0x9e406c48a9870e 0x146a455c41904ea 0x122c39f451b830a) (w 0x1cee1e2873a8e7f 0x2082456c2f10dbd 0x5bc21f48218782 0x1df61be877c887f)) (q (w 0x1d1a2b3c3c30acd 0xf1431e47478796 0x1eae1e187aa8c7b 0x1fda414c2711051) (w 0x131431443c98792 0x155e1e185568c53 0x1d4a3afc3c70ebd 0x1c0604753898e)))))) (q (q (q (q (q (w 0xeec3be40bf817e 0xf061e088228183 0x1bfa3bec37f0fdd 0xf1c3b446ff8786) (w 0x5ee262817a8ed3 0x18e00184e100c5 0x1386002800701e9 0x95a3fbc3cf07c1)) (q (w 0xfa442c48238532 0x6040b94025804a 0xdb21f4c4270096 0x1214254485984be) (w 0x22c602584cc915f 0x22ce1f7879d0835 0xfd245ac1db0951 0x20842f7485b90b6))) (q (q (w 0x108a45bc6010be2 0xb0c02b48b98506 0xb0e036807a80af 0x1b1e22386c70fad) (w 0x1b523ebc071101d 0x1b561b4836f04d6 0x203e24783450955 0x22ee13982710959)) (q (w 0x11823afc3090ebd 0x175a45ec4450fa6 0x175e08c863d01ba 0x17c23afc3cf0ebd) (w 0x4e245fc5e50506 0x2a42e548c1888e 0x4942e245cb816e 0x230e17a8462824b)))) (q (q (q (w 0x170230ac31f0c29 0x2dc0f343cb8796 0x7c4093822c8b83 0x231e05d800a918b) (w 0x7f405e48c98172 0x19da465c009000a 0x7cc2d748cd8922 0x233e0ff81388b5f)) (q (w 0x137a168c24505a1 0x234e28e88d181f2 0x1cc246ac29f085d 0x4c0a04731828e) (w 0x1a36035868c8027 0x210246bc29910a1 0xa6439048d98536 0x19c14d82de8e43))) (q (q (w 0x237607384ca91b7 0x225a46fc4050951 0x20cc26148978286 0x23860c982de9067) (w 0x16fe23c85bf0651 0x662471c0b30995 0x102443b48e582ce 0x23a604e80c291cf)) (q (w 0x120a475c78f0cc9 0x13e42674337866e 0x7fc20884ae91db 0x23c607c85b891df) (w 0x83a479c20f0a2a 0x3e426148f581ba 0x23e623d86b491ef 0x12e2469c8d30459))))) (q (q (q (q (w 0x99420148fb890a 0x8f2132c3e107ca 0xf9623086850582 0x133c201c0e311b9) (w 0x238e05788e291bb 0xcde235833708dd 0x71247ec6650971 0x122c25c48ff812e)) (q (w 0x240e21d84609203 0x216a1f2c34507c9 0x11c12b485b87aa 0x10b2354c42f0d52) (w 0x1ed2482c17d030a 0x112623084630892 0x11243dac2f71121 0x22460d881388893))) (q (q (w 0x241e0eb81d3096d 0x2122484c79b0ed9 0x9d43bd4849875a 0x242e33488af11f6) (w 0x16d2362c2f90d89 0xce424045b581f2 0x10e2240c49d0942 0xbe423142ad855a)) (q (w 0x1244225490d880e 0x1d8e41487628897 0x8c2487c4091185 0x1c5c298419f833e) (w 0x7b42674717816e 0x8f420a84ac9223 0x61c0c18888882b 0x245620683f29227)))) (q (q (q (w 0x12a41a282750711 0x6cc23143898956 0x12aa48bc2f50822 0x1d4248cc49103fa) (w 0x104c231491b890a 0xa7e14f842c923b 0x12b22c0c4cb0b01 0x2dc2f6491f880a)) (q (w 0x24861ed83ee8bdb 0x422491c0530219 0x87c491492580aa 0xb1404488989247) (w 0x27c10e810a9133 0x24a62048462924f 0x24ae221821f10f9 0x243a496c09f01a9))) (q (q (w 0x104c461490f8366 0x13c03c44138366 0x226644c810c925f 0x12aa498c1bf0ab1) (w 0x1f4a244c1fd0912 0x21dc481843b04e6 0x24ce0f985e084e7 0x12a249ac1f30bd5)) (q (w 0x4e249bc1ff081a 0x24ee10f8939843a 0x24f60df830908dd 0x11d449fc0970c8d) (w 0x3bc268494188e6 0x1d3e3a7845e9287 0x250a101c20301ad 0x141420a494381da))))))) (q (q (q (q (q (q (w 0xea618083a8882b 0x1d12182c3050a49 0xa1c1cd4525888a 0x5f409c40e981d2) (w 0xe4c237494582ba 0x48609085d88727 0x1b0c32e82b708c1 0x252640c836c928f)) (q (w 0x25221c5c23b0715 0xa74317494984aa 0x1e0c46c865c8c5f 0x2064316889d0e86) (w 0x206645982550fba 0x1a5244ec25506d9 0x22ce1fc869589be 0xb4202bc18900ad))) (q (q (w 0xf0c43c4189878e 0x3a61e280e885a3 0x1b1a1e2c4c51109 0xf0c44743c7826e) (w 0x16be26385ae8787 0x220a224c1b10891 0x3842f946c78472 0x4842e245f38bb6)) (q (w 0x10b40c682de8243 0x83c3aa883c831b 0x20622a8c5130aa2 0x1f74327894902b2) (w 0x1d5618f83a082b3 0x1fea40cc0e10785 0x4b406847fb80ce 0x24e40854879813a)))) (q (q (q (w 0xac016877b1246 0x5c446a4883813a 0x223e1dc83a4910b 0xd2606a834901a1) (w 0x178246ac02d00f1 0xcf442c48d98772 0x10a42cc32d0472 0x216428640438096)) (q (w 0x67e0fc819e90b3 0x1b620fcc5b10479 0x1bc416d8237056e 0x137c28e86b29293) (w 0x1ace25988ea89bf 0x11e2475c1d30441 0x8f24a5c093012a 0xc34182494d867a))) (q (q (w 0xc3617a88da860b 0x97a46dc2950741 0x2054005494f84da 0x236e46d8704902b) (w 0x118c4a8c18f07e5 0xad43614407880e 0x10143dd46c38cba 0x7c00e836c92a7)) (q (w 0x3e4075839692ab 0x173c45f853e872f 0x4942e7453f8bfa 0x171e09385c6824b) (w 0x3e446280a909c9 0x23162a983c289cb 0x24142d2c2bb0b49 0x4f40f34957856a))))) (q (q (q (q (w 0x23c32341f583ea 0x256e3a6839692b3 0x18ea2e3c1230b8d 0x20642ec463b84a6) (w 0x257609185d89033 0x257e2fe88bf0e75 0xda41d5808f08f1 0x16e4336895e92c3)) (q (w 0x3e433b83ad12bf 0x3e44af49638be2 0x24360d7890c92bf 0x259604e80b901a5) (w 0x130c29081f30459 0x3e430185d90436 0x1e4c1df44c38cee 0x259e3cf83d50582))) (q (q (w 0x12c4381830112b5 0x1c0e07c83ad0f3e 0x20f23f9c2370fe5 0x1d3607c85d90e9a) (w 0x1fcc1d687250602 0xe5a41ec96312ce 0x25823d1c7a30602 0xc041b2823f0e72)) (q (w 0x1e8c2ff8613072e 0x18e42dd84370b56 0x20f43bd87030bf6 0x17c407c8963075a) (w 0x132411647038cee 0xf5c20285ff12ba 0x137410781b70cd6 0xf0c2a8855b0a3a)))) (q (q (q (w 0x17942ec80e10436 0x3e424285fd0be2 0x1214253866903d6 0x191a2adc703075a) (w 0xf5c44f84750646 0x19a42ad877b0816 0x11d63818485094e 0x1b8c0e986890441)) (q (w 0x19a424287f30cbe 0x13244ad455b867e 0x103c07c85f10bfe 0x227c180855b0ef6) (w 0x129c1d68475112a 0x229a23ac703090a 0x257a264c1c50c8e 0x7cc3a9455b8cee))) (q (q (w 0x7e43cf855b0bf2 0x183c1b883ad12ba 0xd141df82c10fe6 0xeb44af455b88ea) (w 0xef440189628dc7 0x17922adc4750ab6 0x16e433685fd1032 0x156c33980f9075a)) (q (w 0x18a438a85588b73 0x17ec070821b0602 0x180c2ec85ff0e9a 0x16e44b380f90ce6) (w 0x11d42ad8371075a 0x22cc2fd45598be2 0x173c0fd86e30b52 0x180c2ff877b0c3a)))))) (q (q (q (q (q (w 0x156c339847506e2 0x17c407c8559077a 0xe0c4ae853e83f7 0x156607085508a7f) (w 0x11d40fd83ad0a7d 0x7ec1bf877b0be2 0x228428b453f88ea 0x59c0e7821108ee)) (q (w 0x104421686890272 0x38410a84850c9a 0xfec133455b81f2 0x31c29782e90482) (w 0x1d24117822d0fea 0x26404d855b0bfe 0x154428e84e301fe 0x17642fd80e10256))) (q (q (w 0x12141b885e50b9e 0x26607c82150706 0x17c204dc0f90ab1 0xaec16082b50132) (w 0x259c1df865f0552 0x7ec2428345075a 0xdfc3bd853f08ea 0x46204cc47503f6)) (q (w 0x2452063c0f9118a 0x51c1fa40ff8286 0xd14392412b84b6 0x3e433d4147867e) (w 0x99e208845c83f7 0x26439281471125 0xfee09d819887eb 0x46a08bc0f9022d)))) (q (q (q (w 0x3e41aa411b81f2 0x46607c811886ab 0xe6208ec0f90239 0x3e41ca439981f2) (w 0xd6607c8358872b 0xd5a1adc0f906b5 0x3e41cd435781f2 0xb3e07c82ce8737)) (q (w 0xb4a166c0f90599 0x3e434142d381f2 0x138e07c870688eb 0x188a291c0f90a45) (w 0x3e42dd453f81f2 0x156607c86388aa3 0x1c3a2adc0f90b79 0x3e438e45b981f2))) (q (q (w 0x16f607c875a8b77 0x189a311c0f90f31 0x3e4314462781f2 0x175e07c85d68c53) (w 0x20ca2d7c0f90b5d 0x3e4417463981f2 0x1a0e07c89308cf7 0x1a52371c0f91165)) (q (w 0x3e4331469581f2 0x13be07c84ee8cc7 0x156207cc0f909bd 0x2ac33144df886e) (w 0x1c0e2a483588157 0x1c1e24286570fb1 0x15b6122856d05a5 0x14e42d985ab0e71))))) (q (q (q (q (w 0x21fa387c27d059a 0xb7c13082a50012 0x13c084426185c2 0x1c7624787328e2b) (w 0x2222100c1d70401 0x19c1704739888a 0x12ac20787e48e9b 0x1abc20b4753895a)) (q (w 0x1d6e190857a882f 0x1c2a3ccc40f08c5 0x23523cfc745030a 0x1e8e1dd877b0f6a) (w 0x4743ecc63711ed 0x1fce15e842c8fcb 0xc240cc067125d 0x1104162403184ee))) (q (q (w 0x10ec3f6874484ef 0x9c413586f28fdb 0x20be24f82e28de7 0x155623785550735) (w 0xf62419c30903f5 0xbdc3b6470f8e1e 0x37438b483d85f2 0x22860df871690ff)) (q (w 0x12e2459c5490781 0x124425588c583a6 0x24be48384aa922b 0x10e22a9c5530735) (w 0xad415045818b02 0x1ec01f80569263 0x6bc161407b85be 0x23340d481388587)))) (q (q (q (w 0x256e25684ab0822 0x111c25388cd0271 0x258e456840f12bf 0x11144b3c9070271) (w 0x256c0ad8963047a 0x117425288070cee 0x56c4b1823d088a 0x201e33b895b0d4a)) (q (w 0x118c230840f0a55 0x1d2433b86a5100e 0x217416a8688900f 0xcfc25b813906ca) (w 0x1bd421d86b5120e 0x1d2433b848f0956 0xb64012819892b7 0x2174253833f06ca))) (q (q (w 0x74c09c817f0306 0x19dc24786f50956 0x4e422384b50e92 0x123c25586f503a6) (w 0x25a640387490cee 0x19dc247833f0971 0xf3c26c86a092d7 0xfdc2fd85fd0c02)) (q (w 0x29425581eb094e 0x25ac1b48365047e 0x256c1eb879312d2 0x1d2433b848f0e3a) (w 0x217409c44d9900e 0x140415a88e0900f 0x118422e84a30e92 0x1d241bd87b70d4a))))))))) (q (q (q (q (q (q (q (q (w 0x1d243db844509b2 0x1a9226cc67709b2 0x5ca3e2c45b0f8a 0x1d220bec17d0086) (w 0x5f633b817d0f8a 0x22c23e2c48f0c91 0x22c60b9800500de 0x1a9438e84d90f8a)) (q (w 0x1c9a3e2c6770e92 0x10c222840f054a 0x2386385846108c6 0x12ac4adc1d30271) (w 0x1f14470874892d3 0x5f633b84d902fa 0x12dc3e2c6f512d1 0x2002324c64911c3))) (q (q (w 0x22b4352823d0e8a 0x200424786489003 0x1d2421d84d90cee 0x2284300417d82fa) (w 0x200632180eb0c93 0x12d440785b303d6 0xf5c2f884d90bde 0xbb411e871d091e)) (q (w 0x123c38c867705e2 0x19dc17882ed047a 0x191c003886e8b67 0x129c23b82d708b6) (w 0x10b419f880f0f8e 0x1ab421d86b507b2 0x8f4247871d0b66 0x5f433b82f105da)))) (q (q (q (w 0x111420787648b67 0x240c230870b08c6 0x21be42e895a901f 0x203c22b84a5096d) (w 0x228646684a6894b 0x21bc252895f08b9 0x19dc2d9880509b2 0x25a622b84ac92bf)) (q (w 0x201e25d86bd100d 0x1d8435682a5056a 0x117439383d90822 0x19a44b488ad0e8a) (w 0x13642d9880f12be 0x5f63a4817d0cee 0x1bd425587cb12b5 0x123c1d885b38972))) (q (q (w 0x22b420787ea92bf 0x201425649698cca 0xa3411e840f12c6 0x1a944b487070f52) (w 0x12ba383c74912be 0x5f24afc8cd03fa 0x5f626c86770e0e 0x1d2431981930d09)) (q (w 0x1a160be826b0472 0x1c1e33b880510dd 0x116416b81570331 0x74c38388b10272) (w 0x1ba422384d90952 0x199419e87cd0972 0xa3411e817d068e 0x46216bc2990d0a))))) (q (q (q (q (w 0x115417080590c86 0x219c06d86e905ae 0xa3411e817d067a 0x211c30042d78d0a) (w 0x139c2bb841f079e 0x17f41eb85fb05ae 0x199414c827d0f9a 0x1ba4218833d068e)) (q (w 0x5f4342828d047a 0x2ac2e742d78cee 0x19dc1c385ef0c86 0x219c06d82d7047e) (w 0xdc426c823d067a 0x1d24146868502fa 0xcf43ed832a8157 0x136433286b710a2))) (q (q (w 0x1d24055868502fa 0x64449040ab8cee 0xd1446f870711f6 0x1d14222823d068e) (w 0xb7c40784050fda 0x1a1433b80ab0e4e 0x4e216bc4d902fa 0x23ec23b8913039e)) (q (w 0xfb41f983db02ae 0x662393c8df080a 0xfac323800902e6 0x11dc239891308b2) (w 0xfae46f88fb0e6e 0x152c28881eb0d55 0x18041f783c10276 0x8fc16c83eb07b6)))) (q (q (q (w 0xdc420288df0e4e 0x2ac2f884d90bde 0xd1c17688030c1e 0x152e0be86a5067a) (w 0x1f360be84470dd1 0x4e200ac0151071 0x104422a87ed8d7a 0x20042f748398952)) (q (w 0x17c43e6883903d6 0x1a941a3860f0156 0x19dc26c817d05ae 0xcf42a583d708e6) (w 0xbb43528803068e 0x1d240be867705ae 0xa3c401874885af 0xa923e6c2d702fa))) (q (q (w 0x523b0c7611076 0x20841e087e7014e 0x5618485450d1e 0xf3c00a85790d95) (w 0x173c01984730c02 0xd1c19e8385054a 0xdc431882ed0662 0x1d2433b84c704fa)) (q (w 0x2ac2f884d90bde 0xf5c0be82d70bf6 0x1f343b087cd0bfa 0x136433b87490ff2) (w 0xb5c055868502fa 0x237c38384b8802b 0x1fe4222823d068e 0x19dc3a4854b0e8a)))))) (q (q (q (q (q (w 0x5416b868502fa 0xc3402b82c2802b 0x1b40d7819880af 0x1d8c02b80310032) (w 0xe1c3db87df1162 0x237c21d821d088a 0x4e446684b90e0e 0x1d2448b8807088e)) (q (w 0x1c1c2558677002a 0x111c09c88cd0972 0x19dc3a48917100e 0xbd43a44019802a) (w 0x23344974031802a 0xc423081b10272 0x19dc00a8749122e 0x115c036807a80af))) (q (q (w 0x1bc425389190036 0x111421d84b10272 0x25a43bd8057088e 0x245c018801912c6) (w 0x6e33b80150e92 0x1d2400d81af07c9 0x560188019002a 0x1ddc2a340198bca)) (q (w 0x9143b487ab0862 0xbac2e2401b879e 0xf0c1cd83350a4e 0x4e40e383370412) (w 0x160c0d781a909fa 0xb4445c81690872 0x14f421b85770b22 0x125c1ef85710ad6)))) (q (q (q (w 0xa0c3a4844d0cee 0x1552018c3cf0032 0x160202bc30f0382 0xf0a03dc16b02d2) (w 0x10dc053c2111092 0x22e42bf857d09ba 0x2ae141805700f6 0x155c347833b08d1)) (q (w 0x199c45c83070af2 0x3bc07684cb00f6 0xc412082490156 0xf3c00c8749089a) (w 0x1f9c19d85928063 0x107c2bc868f0722 0x3bc0b580a68157 0x15e0768056814f))) (q (q (w 0xc1c1cd80ab0729 0x15c26985a30a5e 0xf7c00b8241014e 0x13742d5843707c2) (w 0x107c2bf85790afa 0xfdc25184110062 0xaa4222846108ba 0xf3c00d85ef0f6e)) (q (w 0x19dc24b874906e2 0x140200dc0190506 0x211c3a887b70132 0x17c400d8601090a) (w 0x6e3a48677002a 0x25c32382750951 0x121433584730fb6 0x190c3f886488063))))) (q (q (q (q (w 0x17bc25c83b9035e 0x7ac0ad87b710de 0x117423184a9088a 0x17ec2fe801b0062) (w 0x25e33b874907ae 0x29e332883b106d 0xdfc15184b1012d 0x8dc11c82750dbe)) (q (w 0xf5c00d8031014e 0x1d2433b80150bfa 0x62c216401b8bf6 0x10ec481883b056a) (w 0x1d2433b801b1006 0x121425882a28037 0x8f413589508063 0x56c43784b9068a))) (q (q (w 0x1eec1ed8485115e 0x1d1432684450f6e 0x5400d84050e16 0x11ca00dc7490cee) (w 0x25e33b866b127e 0x10c43b489530bf5 0xdec2f7801906e2 0x200c38285f10bfa)) (q (w 0x180400a860f05ee 0x1ed419e834708e6 0x1ba433b87490036 0x29e3a4801b0f6a) (w 0x1c9c12e801f07d5 0xcf440183db07ae 0xbdc053834706f6 0x183c33b80150f6a)))) (q (q (q (w 0x7e3a4801b04e2 0x6a40d6888d0271 0x1402053c7490cee 0xaf4053845f0946) (w 0x183c138801f05fa 0x5433b87490036 0x7e0df81e88037 0xc2416685870729)) (q (w 0x227c25340a7848a 0x3b600482a08157 0x6c4668907095d 0x19dc00d84a681df) (w 0x826449832682fb 0x19a212ec4b5091e 0x25e33b801b012e 0xf7c1cd82491285))) (q (q (w 0x120c2d584370b42 0x107c2c985790afa 0x71c04b8601079e 0x17ec1eb8331091e) (w 0x1044202823d0272 0x125c3a483f7081e 0x71e2fe82830cee 0xacc15a8267100d)) (q (w 0x19dc00a84290ece 0xf7c3ae839a84cf 0xe6c08a835a84eb 0x14dc29c866d0a8a) (w 0xa8614182450ace 0xaa621d843f11c1 0xaa43b383f70e1d 0xaa638e848f10ee))))))) (q (q (q (q (q (q (w 0xa0c23980a70c01 0x91415485fd07ae 0x123c38e833f0bf6 0x5417282bb0f6a) (w 0x6bc2f886770036 0x1802053c3ad0e92 0x8f419f84730ebe 0x103c25885fd07ae)) (q (w 0x118448185fb07ee 0x29c38584630b4a 0x6bc2f88677075a 0xf3c13a40a78e92) (w 0x25c07586010612 0x91411e8283091e 0x103c22285fd07ae 0x118448185fb07ee))) (q (q (w 0x19dc3a4870b08c6 0xaa6239860084eb 0xf5c15083010612 0x1c7435a85fb0bfa) (w 0x9d417287b5091e 0x1742e281af014e 0x19dc3a4801b0be2 0x123c38c84b4814f)) (q (w 0x1d2433b801b0f6a 0x111418081c684eb 0x240c44f8431088e 0x54385846308c2) (w 0x71e33b87490036 0x1ed413a871d028d 0x17140d781c705f2 0x542f885ef00ba)))) (q (q (q (w 0x29c33b87490036 0xd044628752814f 0x111c3cb823d0272 0x118c230840f0822) (w 0x17140d78675002a 0x6c33b80a700ba 0x123c38c41c78e92 0x71c41e87b504eb)) (q (w 0x19dc053805d0b8a 0x1e620e3c01b0e92 0x71c1d886650f6a 0x29c02e85c5035e) (w 0x1b7a053c6770e92 0x1fac36f41c7888e 0xed41d8823d081e 0xa8633b801b0e92))) (q (q (w 0x6b40d480ef0271 0x3be33b874908b2 0x19dc3a4840f08bd 0xa8425384b101de) (w 0xed41d8823d081e 0x3be33b87490036 0xe8439984850d7d 0x62413e85fb10a2)) (q (w 0xf24275853b059e 0x19dc3a4801b05ca 0xa861a780ef014e 0x1d1432684450061) (w 0xc6399871d080a 0x14ec1ad876f05a5 0x2dc27484eb0a8a 0x10ec48442c38792))))) (q (q (q (q (w 0x17ec12282c2859f 0x541a782a10062 0x29c33b87490036 0x9f4169403181de) (w 0x36c1b683a7047e 0x14ec08d8119014a 0xa862cc85950c6e 0x11b2161c01b0b65)) (q (w 0x7ac0df84e30ee2 0x11ec00d80a70542 0x17bc16184850c02 0xb5e33b80ef0062) (w 0xb3c18086810bf9 0x103c44f85fb07b2 0x1d2400a84ad123e 0x11ec00d80a70542))) (q (q (w 0x17bc16184850c02 0xb5c33b80ef0062 0xa8622387c08063 0x23a2161c1270b9d) (w 0x59406c80d70042 0x6cc0ff802b0ca2 0x233442941658822 0xa8416181650272)) (q (w 0xc408f864312ba 0x3bc33b87490036 0x3be05383c88063 0x19342f882830bf9) (w 0x14ec0c482d305ca 0x29c12280ef09d6 0x19dc3a484110062 0x1cb43e383da81df)))) (q (q (q (w 0x17ea167c4110cde 0x19dc16785ef01de 0xb4a077c01b0e92 0x2a4141811b0ce2) (w 0x173c11f85f10bfa 0x12b424781ff0f02 0x29c07787c70dea 0x1d24208866f0062)) (q (w 0xb0a077c6770036 0x6c321895d02ca 0x3bc08f86770e92 0x257c448846281df) (w 0x6c3bd840f05f2 0x190c07786770e92 0x4e208dc2c312ba 0x246409c42d78542))) (q (q (w 0x2574161811b0542 0x3bc33b87490036 0x139c1e787568237 0xa0c31e86010862) (w 0x8742fe88fb097e 0x17ec09c88cd0ee6 0x19dc3a484050542 0x17c408d80ef014e)) (q (w 0x6c45042eb8062 0x19dc3a482eb05ae 0xac403d42eb81de 0x92402b841f0846) (w 0x31c1e583cf0aee 0x175c075860109ce 0x17f41eb8283012e 0x29c22688cd0ee6)))))) (q (q (q (q (q (w 0xbac01885f10236 0x19dc3a484050bf6 0x17bc12e872480af 0x17f414183cf0ada) (w 0x1cdc30083d904ce 0x17ec02b8139088e 0x541fb840f080a 0x29c33b87490036)) (q (w 0x5601885f101de 0x15e18487810bdd 0x17c41e5823f0736 0x6c00a866f0c02) (w 0x464273866d0cee 0x29c01882eb01be 0x1ef42fe407b8236 0x123c03d827d0506))) (q (q (w 0x17c433b801b094e 0x19ea03dc0150062 0x12bc2e781eb037e 0x1ec09c88cd12be) (w 0x6c00a866f0c02 0x46c07780a70cee 0x9f434487c4802b 0x19b421d8399096e)) (q (w 0x46406384e70bfa 0x5f4207877b01be 0x29c33b87490036 0xeb401885f10236) (w 0x31c2fe407b802a 0x1dec11e80df12ae 0x17c408d80a70e92 0x5424783ad0062)))) (q (q (q (w 0x19dc03d84910272 0x15c2dc409781de 0x1e3448283cd04fa 0x17c400d887704ce) (w 0x123c23d83ad0062 0x124409c80150962 0x1ec242860101de 0x1d2433b8097081e)) (q (w 0x17f407580c68037 0x541d6811b0036 0x6401885f1014e 0x1a943cf8138802b) (w 0x1c7416784910bca 0x23443d340198e66 0x111c40288a28037 0xc622e84ad094e))) (q (q (w 0x15e01884111181 0x1ee01884110271 0x15c03d81a908c1 0x98402c847480af) (w 0x1b5405280150b8e 0x25a43bd833f101e 0x124425581d30972 0x103c222823d08ae)) (q (w 0xc402b89190876 0x23f425284f1120e 0x15c24884ab03a6 0x842018c031081e) (w 0xc741a640578cb6 0xc203dc1d90016 0x5446940198032 0xbd410a86430063))))) (q (q (q (q (w 0x123c25540978032 0x6404b81eb0d4a 0x542ce85d8812f 0x1f4c13a86a4814f) (w 0x6600c809705e2 0x1d0204bc43b0fa5 0x12ea063c4290566 0x111c356895702fe)) (q (w 0x46e00c85e481df 0xfb2093c12709c9 0x156a0bec72f04d2 0x162c24c41d98b16) (w 0x5b2124c55b0036 0xec155828b0a06 0x83c1cb839b02f2 0x165c26e84370426))) (q (q (w 0xee075846f0b32 0x23c20b6c54906b5 0xb2c1ad41798d2e 0x118212ec39b023a) (w 0xbdc040426185ea 0x274084426780aa 0xa2e011827a84eb 0x12b2155c1d31169)) (q (w 0x156a100c4a70402 0xe1c1c442cf8d76 0xbcc36642eb8cd2 0xbe61e7833685ef) (w 0x992187c1370895 0x14f42ac41dd83ba 0x6460c882e084cb 0x1a6a18ec2830735)))) (q (q (q (w 0x84401a800d02d2 0x156426d85bd0232 0x159a108c8f10a2a 0xb9c297432784ca) (w 0x1c0c2ac437f85d2 0x9ac3fc4385848a 0xe921c4c2df05c2 0x16721c8c3a11116)) (q (w 0x5447843978246 0xb3e16784228763 0xf1a1e0c0eb0bed 0x6fc2dd43c788ca) (w 0xd6433086a08797 0xf86401811a87bf 0x10c0c0842702e5 0xccc18941818332))) (q (q (w 0x602189c35906b6 0x98416f82e1004a 0xbd40d7806d1186 0x6063ec863c804b) (w 0x7bc10c88dd0231 0x16d431b80b303da 0x5447b84750036 0x83c10b84ce8667)) (q (w 0x24421acc11511c6 0xd642de85230806 0x5447b84dd0d32 0xa740b8842e86b3) (w 0x17c030835887cb 0xccc10c81ef07d7 0x234428e822f0462 0x8141164333802a)))))))) (q (q (q (q (q (q (q (w 0x540a5815103c6 0x109e14c86a88823 0x13ea15cc2b30571 0x2a42774439811a) (w 0x112e0968886887f 0x576481815d0c99 0x18ea234c2990c21 0x1b842564473846e)) (q (w 0x17ea241c4a9091e 0xacc3f944998cfe 0x129636e85dc8947 0xcb2254c0150ab1) (w 0x204c25584af8682 0x47c03b8642897f 0xb8c15982e089b3 0x139606d810889c7))) (q (q (w 0x206a273c3b50fc5 0x123c47e44e9876a 0xc5443344eb8472 0x1ac36044fb8472) (w 0x122c18d847680d7 0x14de1dc895c8a07 0x236a29cc88f12b9 0x131c0cf45478cfa)) (q (w 0x51e11c8146833f 0x12ea0b2c12d02c9 0x76c03d454b888a 0x155611c82fa80f7) (w 0x3e22abc12d0f45 0x5411740f9898e 0x131626286e2845f 0x1c9a263c23b0aa9)))) (q (q (q (w 0x14c42f745558d6a 0x12e4160887c8ad7 0x264308877a8adb 0x15e631a88648ae3) (w 0x15f6308881f05bd 0x11722bfc95908ed 0x10f40638461128a 0x17322c0c7670e02)) (q (w 0xf408745838152 0x178a01ec0fb01ee 0x3ac18e40f781d6 0x17c421f85ce863b) (w 0x10602080fa887f 0x25722c3c045054d 0x9222c5c11f021a 0x184c41f42498346))) (q (q (w 0x164e33985ff0c06 0xbf22cac1f30c19 0x118c22287b504d2 0x61c39b459788be) (w 0x2e443c459991f6 0x169630e89648b43 0x42a051c12f0145 0x9141aa403d807a)) (q (w 0xe6c32c82128217 0x20d22d9c309037e 0x21f22dcc3450c1e 0x11da2e3c4430d12) (w 0x4e424686b1129a 0xe40bb84f2891b 0x8f201cc20f041a 0x4e2107c77b0a96))))) (q (q (q (q (w 0x1f520d5c1a70356 0xf0a2a5c069004e 0x75406944df89be 0x121437a41d581ae) (w 0x18c60f885cc8baf 0x239a31dc5d70271 0x91c1894647835a 0xb840228814848f)) (q (w 0x21ea189c4f10cba 0x175c4ad44f1800e 0x252a324c8fb0cd2 0xeec480465987aa) (w 0x19864a084aa8cb7 0x8f2338c4e91005 0xb4a339c7e10de6 0x166432442d38a7a))) (q (q (w 0x10ec3bc87668c93 0xbae24282ea8ceb 0x8f233bc29d1099 0x193233dc84b0b52) (w 0xd0437e467d812e 0x7660ec84528cff 0x15b2340c33d01a5 0x7434f456d890a)) (q (w 0x1a2635289488d0b 0x9ea340c3430d01 0x882014c24f0052 0x132127c4b90f96) (w 0x163414880510086 0x4d40da404d80ce 0x9e40b1841a80a3 0x9e617a8684836b)))) (q (q (q (w 0x101439c87b70cdd 0x193c22d819084f7 0x8f20c8c2550fba 0x16a43fc458d89c6) (w 0x95416d83130d86 0x183c3a542db8132 0xb6e04c82db0d4a 0x121c1b4857f0955)) (q (w 0x6342304313862e 0x636176828f087a 0x179221ec2550b19 0x5ea26fc5fd09be) (w 0x21c1cd457f8b12 0x156421b80e50b7a 0x16f410381e4810f 0x156647b85110152))) (q (q (w 0x25a2c6c6b30d69 0x2c412e4097901a 0x12c417425d8616 0x81c291430b85c6) (w 0x16a600a85bd11a6 0x1c222d8c2370b61 0xee418083a704fa 0xcfc23b4697911e)) (q (w 0x994168469f8696 0x1274114845284cb 0x1aa6430860085a3 0x8f22b6c56d0c01) (w 0x1802359c7b70626 0x1d640bc46bb8df2 0x22da360c1bf0796 0x22f2361c5cf015a)))))) (q (q (q (q (q (w 0x11e430046cb846e 0x8e4136868888f3 0x1e3c3e9426d8832 0x2dc2f7441988c2) (w 0x194e32986008d9b 0x105236ac0990e6d 0x1edc41544158f6e 0x13c627886008dbb)) (q (w 0x6d420d816101b1 0x114c1148694836b 0x23442c483ff05d2 0x412343ff802a) (w 0x76600a81d88003 0xe2072c0e504b9 0xe60a881bf03da 0x18020a8c31f0c01))) (q (q (w 0x11dc30041c38386 0x9761ea8600848f 0xf6a18fc4650929 0x11c430043d588ca) (w 0x8c600a823087b7 0xcb2115c0150455 0x1214300432d88ca 0x11c624586008837)) (q (w 0x126a23bc0150941 0x5424e4485802a 0xc5e18b86008917 0xcaa18dc31b0c01) (w 0x1194197432b88ca 0xc961928600865f 0x113a191c3230c01 0x54228444f802a)))) (q (q (q (w 0x121e243860088a3 0x114a116c0150459 0x5423a4453802a 0x125623286be88eb) (w 0x148a1ecc46507b1 0x1cdc300449b802a 0x128600a8562893b 0x1e02291c4650ee9)) (q (w 0x1ca4300456388ca 0x1b7e3c986008d7f 0x14fa370c01511a1 0x304300453f802a) (w 0x1b8e00a88f68183 0x156a2a8c0150aa1 0x5437f455b802a 0x72e00a81ca8deb))) (q (q (w 0x18022ddc0150b75 0x542de46f98e7e 0x1bfe3c886008b7b 0xa8a381c4650f05) (w 0x1f4430042a388ca 0x1c2623287a88e0f 0x1fba387c7db0c01 0x11943bf471988ca)) (q (w 0x1c9e232881a8e4b 0x1802394c8250c01 0x11943be472f904e 0x1cfe3df86008e6f) (w 0x189a0e8c1d10c01 0x19ac3004627802a 0x1d1643e86008cd7 0x18023a4c7950c01))))) (q (q (q (q (w 0xeac300474b915e 0x1d463e486008757 0x18023a9c01511e5 0x542da46158c2a) (w 0x1d5e47d86008b6b 0x1802334c6690c01 0x16fc30047599216 0x1d7644a86008b7f)) (q (w 0x1802240c0150901 0x5431c475f9086 0x1a0e00a86828c73 0x1a520acc46502b1) (w 0x542774695802a 0x13a623284e889df 0x18023b0c46510b1 0x5409347639296))) (q (q (w 0x26604c8600824f 0x18023b4c9610c01 0x26c30047558eaa 0x1dbe49586008137) (w 0x20ca0fdc01503f5 0x5400d4771802a 0x82623282088037 0x18023bac91b0c01)) (q (w 0x19bc30047358e6a 0xe5e00a83968cdf 0x8421e5c0150795 0x542ce4211802a) (w 0x1dde43186008b3b 0xb3a1c2c0150709 0x5419342cf802a 0x1de600a87e4864f)))) (q (q (q (w 0x139a25fc465097d 0x540bc44e788ca 0x140e281860082f3 0x1802257c465095d) (w 0x166430045718ae2 0x171e2e386008b33 0x180231dc63b0c01 0x5412445358a6a)) (q (w 0x60600a81808493 0x10fa2ebc5d70c01 0x1234300443f802a 0xb6e16d8600891b) (w 0x180232dc65b0c01 0x196430042eb85d6 0x19ee33d86008cb3 0x180226fc01509bd))) (q (q (w 0xc4c30046498c92 0x1bbe37786008627 0x180213dc27b0c01 0x119433846618cc2) (w 0x156600a85588ce3 0x1802043c015010d 0x1a7c300477d90b6 0x99600a82648d3f)) (q (w 0x1802168c01505a1 0x5436046b38d66 0x119623286c2802b 0x1802360c8310c01) (w 0x122430046c38daa 0x82c0bb822e8913 0x7b40ef84cf0432 0x5de26e852103de))))))) (q (q (q (q (q (q (w 0x12ec25c84450925 0x22407d810c8417 0x3ee1fc87f68113 0x472086c1bf0935) (w 0x8dc1c5422f80c2 0x124e37587088717 0x1c22300c2150b69 0x1b5611d8293076a)) (q (w 0x1bae41085450aa1 0x91a067c0cf00f1 0xc04154477f836e 0x1e0e35881c48f03) (w 0x199422381a90f1d 0xe9c06d85308f23 0x1d542f782a10242 0x217435287b503ee))) (q (q (w 0x1e4425d81830f1e 0x1b8c31b84470df2 0x11b406d83a88243 0x217415981bf0d06) (w 0x1db42a8868f08f6 0x111c25d8215081e 0x117c3c887cb0242 0x111c3c884bb0306)) (q (w 0xc408886a083ef 0x7dc1e382150d06 0xace09086e30a22 0x1a0c15980dd1265) (w 0x7dc1e3821f042a 0x87c1e341218242 0xace10f895c83ef 0x111c20c81b10c85)))) (q (q (q (w 0x6a444442b38566 0xa840e3877a8753 0x8fc2b185ee838f 0x17f42fd82650ace) (w 0x19d42ad853b0be2 0x87c223874507b2 0xea408d82c70776 0x111c09081c705ca)) (q (w 0x151423241c78542 0x1edc1c385ef0aa2 0xa841de81c706e2 0x87c09084470e8a) (w 0x103e3c68784838f 0x16ba0fbc1c703ed 0x180c107878f0336 0x7dc32d81c70566))) (q (q (w 0x156a0e3c447043e 0x77419b41f78c4a 0x13d426a859f0aea 0xf820eec1ed03de) (w 0x3be0778767058e 0x17cc2ed821b0d05 0x1ab436b81dc8833 0x8340f980e102ce)) (q (w 0x113410d859d0ade 0x6fc1ec82b302ea 0x16ac37184dd0a42 0x71c20c85510d1e) (w 0xf3c2ee40e18242 0x11ec07784a488cb 0x3be22384b7078e 0x1ab40f9846503b9))))) (q (q (q (q (w 0x3bc10a817f0062 0x16ac347841901c2 0x11341ec81bf0aa2 0x4840e382b302ea) (w 0x111c1d483c681c3 0x5d627680a681df 0xacc07789130985 0x8b2070c0e1038e)) (q (w 0x3be0f9848b0a3e 0x111c22f83f70c06 0x21743a2417f8566 0x3b40e243c7888e) (w 0xb1c1eb869f0b8e 0xaec08d8661077e 0x166420d83c70c1e 0x111c09b817f1112))) (q (q (w 0x6a407081c70242 0xacc0e384c281db 0x29c0f58668826f 0x26c1e3851d0c1e) (w 0x12d41d685f10bb2 0x3b423d8137088e 0x3840e382b30242 0x8543a284ec8137)) (q (w 0x6c07084470136 0xefc15d84610336 0x85425d84b70696 0x48415981c70136) (w 0x4c0f1409b888e 0x294375401383ca 0x229c43c85ef06e2 0x47c48386c10b42)))) (q (q (q (w 0x17f2053c21d005a 0x91a070c5e50dea 0x38418083090386 0xeb4053843b0962) (w 0x16942f783b90be2 0x47c321877b005a 0x118a053c3bd0586 0x41c266826d00e6)) (q (w 0x20a40ea8687011a 0x12cc15281391152 0x24003843b088e 0x2741dd87b50772) (w 0x104c1de802d0b4a 0x259c45540738ef6 0x98422e88ad0362 0x47c20980730d8a))) (q (q (w 0xeec32187b50ef6 0x1ce05382c3013a 0x29e0d880530101 0x29c09c81b31239) (w 0x1dec3da802d00e6 0xeec08f86430586 0x231c069407392ba 0x41a070c105009e)) (q (w 0x4e410e809f0082 0x38442b85570366 0xb0c01680a70772 0x8f432187b5023e) (w 0x25741dd83bd00e6 0x30c22b828a81c3 0x4e40ea88a7120e 0xb405380730366)))))) (q (q (q (q (q (w 0x34a053c11f12ba 0x1fc082804f0982 0x47c07080a710ae 0x190c3da82c3005a) (w 0xeec1de8073047a 0x3ac26f407392ba 0x8f403987a51052 0xee41dd83ad0be2)) (q (w 0x1902039c95d077a 0xfa417140a784d6 0x1852038c0710332 0x7442d68763011e) (w 0x38623d877e811f 0x10ec37c840f0479 0x1b4a076c25d0f36 0x1e9432b4105879a))) (q (q (w 0x41e21d87510836 0x154209bc0ad07bd 0x75c09c417f8d1e 0x6b40d4891f0e66) (w 0x6c60f9822c8353 0x71637185210455 0x7461ab854308ed 0x75e033863505b9)) (q (w 0x78e30b80eb0aa5 0x8ae01f80490211 0x16f2116c1e30be1 0x3cc35c424781be) (w 0x5b60b684a884c3 0xbfa136c12d0e29 0xe1c34282c70236 0x8c00e84e3017e)))) (q (q (q (w 0x24419582390186 0x46c17a876a8237 0x1a1428c832b0472 0x7427182e3073a) (w 0x192404880c30046 0xe7427180bf070e 0x30c00e802305c6 0x9242e240bf8122)) (q (w 0x15241ab85ff0c06 0x1a9432185ef0952 0xb9418080a50636 0x2fc04880c30d0a) (w 0x12d428d8070817f 0x146401080bf092a 0x8c171839d0d0a 0x1c604880c3003a))) (q (q (w 0x1c417a867f0c69 0xe7434284e30a32 0x30c00e802305c6 0xbfc34240718122) (w 0xca411d82390186 0xb8a05fc09100e2 0x740118005054a 0x21b406180bf0d6a)) (q (w 0x1c419483410476 0x10c425a40bf8122 0xe5208dc58f089e 0x46c21b86e10afe) (w 0x17fc30981d106ea 0x17c427686030bf6 0xd0419880a50c92 0xa9401086a9083a))))) (q (q (q (q (w 0x9f400283290476 0xb9400e802305c6 0xcbc05f82790d0a 0x17bc038884f10da) (w 0x8e18080910186 0x18d42bc874d0015 0x8c18b83630122 0x2fe048886a80e3)) (q (w 0x2fc171829d0015 0x8c1b180910176 0x1c4092843e817f 0x21ac1704071817e) (w 0x24425786b50d16 0xd8c0388563067e 0x231a038c02306be 0x8b205fc0230122))) (q (q (w 0x74171811b84fa 0xc0405280bf017a 0x2fe01183630122 0x8c05f88c70585) (w 0xd8c038862f0122 0x19dc00540718046 0x2440388519003a 0x1302038c02306c6)) (q (w 0x8c1b182e30122 0x2fe0118363109a 0x154434781bf08dd 0xc041ea864f0932) (w 0x1c405f829b1082 0x20ba05fc02302a2 0xd8c048800b003a 0x760388023017e)))) (q (q (q (w 0xf541f684550969 0x7460f985a8824b 0x190c0f1c1e30bf2 0x52442688ef04fa) (w 0x1bc443982f5024a 0x91a092c5630476 0xb8c024826d12ba 0x1bc4092868b00ce)) (q (w 0x2944398021017a 0x1c404884af0602 0x158c19f83430476 0x2fc011835f06c6) (w 0x47c115895c8043 0x129c22d86e48093 0x1bc413e804903c6 0x1bc426830b0332))) (q (q (w 0x12bc38c8301014a 0xcfc1a1823b0122 0x2fc1af83630ac6 0xf5401180210c9e) (w 0x1c8c005402180e2 0x8ec0488021054a 0x2fc1af83630ac6 0x2132010c0710046)) (q (w 0x2fc05283010236 0x190a038c02306c6 0x8c01083170c6a 0x235411e40bf80e2) (w 0x19c0eb8291007e 0x8418b80bf0c86 0x1405e802306c6 0x74038811f0122)))))))))) (q (q (q (q (w 0x8611d867e803b 0x8e1b0837d0c65 0xedc01fc32d0131 0xed417540678476) (w 0xd5c180865280e3 0x12a424d8549036e 0x17bc056c5cf015a 0x7ac1b887b7070e)) (q (w 0xb0420d874b094e 0x126a05fc7570e8a 0x194c0db811b816e 0x17bc175833f03d6) (w 0x2fc20586b3047a 0x2fe3ab87450582 0x4963a1801d1139 0x6c40cd821504e5))) (q (q (w 0x3ba0a4c1f30462 0xfdc10a877b11f2 0x10ec22f8273101a 0x9743d9867a81df) (w 0x200c3fe872483af 0x1cba0f1c1250876 0x54414c86b70de6 0x196419286c88457)) (q (w 0x91e10d88f4845b 0x926092860f0cb9 0x126c375847b0f61 0xeec25e417982f2) (w 0x2a42de426d868e 0x4a400d42798b9e 0xc5411e428b8346 0xe9c42880f48523)))) (q (q (w 0x8f418a86b681eb 0xa96191800a853b 0x15e0758057022d 0x97437787110cf5) (w 0x8f433d878a8567 0xda43d082a48583 0xb7612e812a854b 0xbfe0b781430271)) (q (w 0x47c27680f90c05 0x4e40b1816101a2 0x22c17f877702de 0xdc419184790386) (w 0x1b0c152800b0716 0x1bfc1478297056a 0xacc16087010882 0x22e16e825d0dbe)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,846853145309220564802562342919),(1,218254266155014),(9,11438305440069220450344),(10,990912322330320938),(12,1121528812863610958),(13,3758489632),(14,14161666199),(15,170432020135958),(16,1080992568195064019),(17,8006855315719552426126),(18,16174932113),(20,70125667467950870095929479),(24,4026990624),(28,11585073250524889292849),(29,34760528465067011962683442),(30,66498963705985443386523794),(31,66801195282514881545879698),(32,119857170497679),(33,114363102224523),(36,990903528384978977),(38,936862535705043083),(40,131953543487632),(43,409860554258382870),(49,2877773149089082458118),(51,66801084584032741841150098),(53,1085481323139833991),(56,9187473964635891630194),(57,16175046689),(61,544759813944144032382082695302),(67,50032745381907),(68,66498963705985443386458250),(69,1058472920454709362),(71,124259512541298),(75,1085496716839846064),(76,995415378846400626),(77,1974445),(81,455616341874975883689278439560),(83,127008157278374),(85,75264635318065312367788238),(86,9187163158528786096184),(95,136904701345906),(96,968391028410359922),(99,8707921672962785812686),(103,537328847096122236276697055372),(111,14631010331),(112,115456573587507),(114,104584702257691367991533587),(116,1558304301049856011),(118,1085496718316494962),(119,8892389086207996272672),(122,990912328102019210),(123,119860592492571),(124,990858444381028384),(125,108203325485551235583762470),(127,136904701427881),(130,108208048433061136637419590),(131,1121528814138777714),(133,12618036865563303231567),(134,7717978134),(139,157232310468630),(140,157232310468622),(141,5838929970),(142,157231907782670),(144,16175030445),(146,127008090284239),(147,4026744857),(149,127008761372807),(152,222104838832168),(155,4243147501553859362841),(163,1035949424760234190),(164,1441284387681280032),(167,891425031574052344718489616454),(168,120410953375858),(172,74962256293718162583183475),(174,132506923434153),(175,132506990542991),(178,75264524574524632911257745),(182,47834259308566),(186,175938504720416),(187,15976627795826120540183),(188,75259875432023019672190998),(189,7464226349789387355817909219360840),(190,8560329705974331482318),(191,371),(192,6107168782),(196,12322888959833724805134),(198,132506923425997),(200,8892371099301170503857),(207,1441218403963764753),(210,4132304886632550826000),(212,1121528813870317745),(213,12081045649),(216,175929981108256),(218,614090803631881119930512515220),(225,99517816004722),(226,4026990640),(227,16174653597),(229,113652751966364216383438932),(232,8120434710),(234,7969808679346279465096),(235,8892389116448593272946),(236,62129386946608),(238,7505377954691264233172928878288940),(241,72846451641948525897048179),(250,1396182411850883094),(251,359),(252,9150670554528199868616),(253,50583642456090),(256,1121523865060966552),(257,614083548121392365569435680904),(260,569518312498392242719450267763),(261,1085488469898657973),(263,1085484071852146845),(264,32340979518189348573102098),(277,1058466323385409650),(278,8671010166567827824754),(279,1288072925882269703),(280,175925618933792),(282,220457719136328),(291,21072592925),(292,1040453024387555530),(295,134155184013468),(299,986402131404865678),(302,129208120270962),(304,120410080518283),(306,481935193277063238),(307,72845344589573134576918664),(310,1062968823366779037),(313,132506923270320),(314,66496823744058005826723980),(315,8670960620924479029388),(316,10200809498),(317,9187564043225575850098),(325,7583760401),(328,986406530055766216),(334,986406529585987784),(335,1062978719373934731),(336,132505916514461),(337,579422437386274564424498511987),(340,134155586912370),(341,136904768463029),(342,1639371844329496620),(344,1630361895557636173),(348,7564079388915934544008),(353,1245217),(358,1504246261309063238),(359,58830449360938),(360,931042135182645058132087799841),(361,1932087675817869326),(363,1085488468556316829),(365,8892371096552592826482),(373,9187473961886441472114),(379,1040445326866129038),(380,921139219294373828201833463858),(386,34759827421229969580310534),(390,1085487920612253835),(391,1121528264315601077),(392,34458149440711615975153682),(393,1121515068901204082),(395,118211795902578),(396,118211795427475),(397,120410819158130),(398,1558304301049856079),(399,1117027411990839411),(401,118211661160562),(402,120410684416114),(403,3948067152569081397327),(406,981901281160478835),(409,5301993504),(411,112443752355270242096021554),(420,455612715245090992391564951686),(426,1540279456911474758),(427,1540279456911474710),(428,1623493640064728121350),(429,1540278906820018198),(430,977399330801049742),(443,136349643120727),(447,1837530776011939919),(450,463919145969901590),(451,136903761952921),(452,995414828620832910),(456,990912328638890130),(457,111829881506892948152139803),(459,21475295261),(460,1558296054712582170),(461,1558295504352788506),(468,1121528814205984941),(469,124258907996274),(472,416),(473,986399382491603098),(480,131956025983003),(481,12765628834750780792858),(482,13577348635934797389872),(484,157236001505294),(485,7717863450),(490,15705333875),(492,15436898419),(493,134705409843314),(496,1121528814138654798),(497,13208413754460270542886),(498,129207784562827),(501,355808562502696975),(506,69521389070625237620080840),(509,96768432914471),(510,1612355193965133865),(511,4464621020979418177569),(513,26105569286),(515,1085494517749588166),(520,11807312349999518785568),(521,1085481323140030609),(522,75264487744112172197150889),(523,8855486620552029077654),(525,16712114290),(531,1058470171944542347),(539,3514715),(540,120960977133715),(542,8523364152535823220878),(543,14630977568),(548,1121528812594897041),(549,65289410557456870878118033),(551,1657386792527921232),(552,1657386792527921200),(553,1657386792259289136),(564,1058466322848489614),(568,16443416690),(569,118210990121095),(570,2147663886),(571,1693419987324829752),(572,124258908258418),(576,113652751966364216383176756),(577,1121523864255914168),(578,1693419988130267224),(579,136905641074802),(580,1121515066619011186),(581,1693419988130267192),(582,66498926884576881244700786),(585,8117553800061971415155),(588,128658296430691),(589,3758506006),(590,136905037152370),(591,70730204160228680669446282),(592,5906292806),(593,129206643695786),(596,428),(599,1103501769634365555),(607,9187460449436949430387),(609,16644276256),(610,544997684231733304),(611,131955691233486),(612,65288598914230625764524168),(613,213856219643910),(614,8486466158039661658246),(615,213308745809960),(616,222652312666118),(617,224851335921670),(618,224853617901608),(619,3449143),(620,792711609139134497),(621,3514655),(622,3547451),(623,1053955568677117978),(624,10470252679),(626,8117288054694178029595),(627,986405980031524979),(628,1117025213437550707),(629,136903896244412),(630,2031673),(631,6107168790),(632,8486470661086043594866),(633,3910943954999190028298),(635,216059672625224),(636,3186983),(637,120410953392282),(638,3252597),(640,134156593627341),(641,120410818887794),(642,1121528264047395029),(643,1040449725315334286),(644,616564265231168433073143726102),(645,986374640459989126),(646,8486470663288824971398),(648,3547447),(649,3383611),(650,3416379),(653,130307833077937),(656,3547457),(657,1117022464725647475),(658,1121528813870252237),(659,218258695880776),(660,3285347),(661,132507057684680),(662,1824024375511933004),(663,224306009833544),(664,157236001505306),(666,120958427046002),(667,14832853025),(668,120410617364513),(670,3514703),(671,66528238829624),(675,1053963273782313099),(676,3514711),(677,53199119357155449502834823),(680,420),(682,75264635367613154941616326),(684,33538863005721),(685,424),(689,8043753311868605218931),(690,1612416766616289350),(693,157244524331034),(694,136902956515442),(695,172631043571738),(696,66801195282509380363337842),(699,3416427),(701,1040449725517127830),(702,1067469673812541582),(704,8892389113699881304244),(705,119856968712215),(707,1053962173398212751),(709,990895282450432033),(710,9003096604687772131504),(712,3416435),(713,1693489815441162356),(714,136355548889145),(715,8892375595203612434608),(722,64987289796530653948436616),(724,3758358550),(725,3449191),(726,1017933926738837618),(727,8120565792),(728,1117025214175772877),(729,4243161012353009795098),(730,4026925088),(731,2547999),(732,1085495068377948360),(733,3355787290),(734,2147696662),(735,8338910223695174844530),(736,170430141235238),(741,14362542103),(747,136903694557298),(751,131951865233469),(758,119861129461783),(768,12683968544),(775,14832836817),(776,113813011112078),(777,136354877808745),(778,986406526230118514),(780,1058459725644046478),(781,113813212446865),(782,119311441690777),(783,13872496542763753201752),(784,3088695),(785,1504253408134668358),(786,3481959),(787,517972787932479526),(788,544999334170386520),(789,1058466873409683663),(790,9150666051479267770566),(792,119856968712249),(794,116562259992721),(795,3547423),(796,4026875930),(797,1121515066552057970),(798,157236269940750),(799,14832853020),(801,1179681),(802,170432422887462),(803,132506923622569),(804,136903963377778),(805,2629947),(806,132506923630800),(807,1040455773166624934),(808,1121523864993988761),(809,136903291977842),(810,132506923581642),(812,1058472916428152946),(813,117110606110834),(815,1098998170074448028),(816,1121530462802215026),(817,3247018808625516986390),(818,14832853192),(819,213310893555784),(820,136903694680178),(821,136904365719666),(822,3416411),(823,136904768684146),(824,9150670557277448773747),(825,1058466323519627468),(826,8892389113700082729166),(828,132506654916777),(829,1058472920589369458),(830,1085496718383448252),(832,7859263322892843270280),(833,7718010906),(836,614091105900292572029103235270),(838,1040445877024596103),(839,3449203),(840,16644513965),(841,65289669010057027776749704),(842,66527433523256),(843,7505387888134042267337173771239451),(844,229707772936142854),(845,1918659564040838266886),(846,136355146186809),(848,170432020283414),(849,16644243513),(850,132505379938511),(851,8892393606303452627088),(853,170432020283430),(854,132506923581610),(855,128107534688406),(856,14765433011),(857,1121514518407086194),(858,134156593750236),(859,120410617757896),(861,136904970092658),(862,15839494325),(863,9187564043225643262066),(866,1085497268072161425),(867,117112015798416),(869,132504910004400),(870,1753111),(871,1121528813870399654),(872,1040449725315760270),(873,108208048433055081740124230),(874,1058466323318284403),(876,9150670557827942711496),(877,14564335804),(878,1121514518406955189),(879,124259244089458),(880,413),(881,432),(882,9187577558973267247304),(883,15839494205),(884,15839469781),(886,977398780709625990),(887,986407080079573106),(888,8634058125577939419334),(891,118211594494102),(893,124807925784691),(894,1099010266179010764),(896,129207784546474),(897,8523377665534265466995),(898,8634067138824709456076),(899,1121516718302879858),(900,8117553798412569755763),(901,1121528813870252208),(902,27506272503542194532073478),(903,9187564036628237844594),(904,129207784661197),(905,129207784562893),(907,391843957262516250),(909,170430141235250),(910,1121528813870317781),(911,118761685926023),(912,1058466322915647623),(915,1117025213504659571),(916,7969961827575354515570),(917,13208413754460270772294),(918,1121523315976634537),(920,127008761307271),(921,1121530463808970968),(922,136904365981810),(923,9187460451637516640371),(924,1121528813870227632),(925,190221686366282),(926,73752592536779443454320793),(927,990912325082046578),(928,8707921672962785788108),(930,136905036890226),(931,1288072926284955665),(932,124256962101362),(933,136904768422002),(935,109416679050727388246532170),(936,1121526064285810802),(937,4026941466),(938,990912328974811250),(939,136903963148402),(940,1121499673657581682),(941,8523382168583599734931),(942,136904970133618),(943,1058472919582457970),(944,569518312461471699435135221875),(946,579425459663930110651060027592),(947,8892389113699881304268),(948,1017932277471658098),(949,9187559541275551695048),(950,1121526064285843656),(951,1121525511442636914),(952,517964540790104090),(953,132506923532469),(954,9187496482084272898162),(955,1058473471284396146),(956,1745010702),(957,14832697501),(958,71032915262005098922950770),(960,134155586125907),(961,14765416594),(963,1085494518957662409),(964,1121523315976626377),(973,1085496717980950733),(974,127008761258150),(975,1121528813870252205),(978,132506923507913),(982,205062408601640),(983,1121523315238314134),(985,1085496717980852429),(986,132505379938449),(987,136903762043084),(988,1121523315976560841),(989,8560329705974532849870),(990,129207381868717),(993,129207381631133),(999,130306826453197),(1003,127007486197895),(1006,1044962122311327951),(1012,1103511116020621519),(1014,129757137436840),(1018,224857711607857),(1019,13208386729564038815782),(1020,121510599155912),(1021,1058460275534078091),(1023,1085485721589465289),(1025,132506923507916),(1028,157236270391328),(1029,132506923581613),(1030,132506923376816),(1032,1630361895557480459),(1035,1040449725315375251),(1036,62871780292669494613074056),(1038,1121523315305160857),(1041,1058466322848104590),(1044,1085487371528036553),(1046,1121530463473434833),(1047,8634058125027579117706),(1056,116009685147786),(1058,579421832554398342737652990090),(1062,113813011087499),(1064,120960977551507),(1065,134155184021661),(1066,127558852821161),(1071,14564384825),(1075,120410617741466),(1076,113809252540554),(1078,995415378779332754),(1080,69520208307842441641312390),(1082,15772434605),(1083,132506923630768),(1087,391843957262516253),(1088,1058466873409249419),(1089,48362825755862776908226697),(1090,129207784661131),(1094,136905037152437),(1095,120410617389210),(1099,136904701657257),(1100,4787193425973211725245748555784332),(1101,1058466322915647630),(1103,8597218685024632193230),(1106,120960306487484),(1113,15827824379233628250182),(1117,136903225057464),(1119,119860592730187),(1124,118207768879242),(1125,1121498024188764299),(1127,1121498024121827481),(1131,1058466873409659027),(1132,1117014218320576540),(1135,1121530463808970936),(1137,26105536522),(1138,96768164479019),(1141,103916265373852),(1142,162181455118376),(1150,134155117068476),(1151,14161445043),(1153,132506923434160),(1158,132506654941329),(1159,1085494517682217105),(1162,136903963377845),(1164,136903694655641),(1169,8117346603139205382289),(1170,66498483964537087903039633),(1171,8117382631936224346265),(1172,1085494517749383337),(1174,65288783476248604570755222),(1176,995415378242396298),(1177,136349911293980),(1178,136353266909241),(1179,1121530463137374361),(1180,103915392925853),(1181,12684951709),(1182,1666395090623094871),(1187,596757829619378413292138127536),(1191,1049465170840576134),(1193,75264524642109967430238414),(1194,118761685377159),(1198,1277985),(1202,65289927079803932852248712)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2326049,get4 s2326049 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2326049 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x141a068c31706d1 0x19d43b94163814a 0x16dc08b416f8b02 0x127c368428f83ca) (w 0x4941c18158854b 0xace247823c82b3 0x19cc31582bb1135 0x16b437784f107ae)) (q (w 0x23604a8093011a 0xa3a049c0b70b79 0x1dea15ac3c1037e 0x2e41b442c1805a) (w 0x14fc070849a85bb 0xfe01f886c81c3 0x12ea17fc0dd0c71 0xc542be86bd10e2))) (q (q (w 0x3cc30886b70cca 0x1414d86d1008e 0x1bc14d825700de 0x172c1bb86628617) (w 0x62051c0a30653 0x66163870f0926 0x1dac15e84e70ea1 0x184435b86650032)) (q (w 0xc2c14d806f05be 0x1a4401780a28033 0x1af425d82210266 0xb7c308857d0c6a) (w 0x8601085ef0186 0x74c09a83490651 0xd041a184b9049e 0x8418686a5025e)))) (q (q (q (w 0x8fc30886b70cca 0xa6c03782df109a 0x1400480c301b6 0x17bc00c80f312ba) (w 0x35419440198616 0xd0c0e9805100ea 0x1adc33284b9049e 0x19cc3f48459094e)) (q (w 0x1bec15e857d0332 0x109c216875f07ce 0x8fc308895d0032 0x13342f782df109a) (w 0x11c06d829b00de 0x1400480c301e6 0xa6c03782570616 0x6446b800a8033))) (q (q (w 0xbe0fb87f68043 0x187c085847b0f01 0x1be142881080a3 0x1d63a981df0b79) (w 0x864312868f03b9 0x156c2a8801b079e 0x28e30485af0b6a 0x4be0f880a90569)) (q (w 0xd62099c03509e5 0x1474288816b0822 0x1b8437183cb0302 0x182430280a3026b) (w 0x17a409a833283a7 0xf5430481d302b2 0x4d410c8030826b 0x2cc09785d10bee))))) (q (q (q (q (w 0xf0438b85ef056a 0x175c20b4135837e 0x1c8401041598cde 0x77e126840683a7) (w 0x21da0fbc25d0755 0x87c087424f835e 0xb4c254425780a6 0x5c414f429b848a)) (q (w 0xa7e054828e82e3 0xad62b7864b0361 0x82e10e877b0415 0x85c10c814b0349) (w 0x6960d885af0c8a 0x7520d3c1a70c85 0x8f2169c0bb004e 0xdec189430b8142))) (q (q (w 0x27412b8138861b 0xc4e1c1891884af 0x8e28380230249 0x1da194c2950765) (w 0x1a4a195c07f057e 0x14c11e813904a6 0x255403c405380aa 0xb0c321811f004e)) (q (w 0x34c050805284a7 0x190c01382d301ae 0x47c12982c30176 0x1a403c405392ba) (w 0x187402a811f004e 0xb0c029864312ba 0x190c01382c280a7 0x4e40c188a480d3)))) (q (q (q (w 0xcac16980d702b6 0x2844aa8473047a 0xb0c03480bb01a6 0x47c321805312ba) (w 0x11cc38f823d00ce 0x34c0508635000e 0xb0c034811f0176 0x19e029864312ba)) (q (w 0x187415e860f0969 0x1a602982c300ce 0xfdc37085a70909 0x180c1b8814507e2) (w 0xf6c16180670706 0x18a42fd825b06de 0x76c18f821f0272 0x2ec4ae806908f6))) (q (q (w 0x17fc1c1860306e2 0xb0c033837d0f6a 0x183c45280530c86 0xb0c03380530c3a) (w 0xc8407883a280a7 0xc84078853880cf 0x984005406992ba 0x2ee4ae805300d2)) (q (w 0x8f401681ab00ed 0x11414a809f0142 0x2c1dc804f0092 0xb0c029811f00d2) (w 0x11605d864312ba 0x432024c6f70479 0xcb2034c683044a 0x8ec15d82bf04ea)))))) (q (q (q (q (q (w 0x259404a88828177 0x2ec04a832c81e3 0x60e1c186488177 0x24643e1881d0271) (w 0x93c26341db8ef6 0x31c12e83e70a46 0x1dec13285fd03b6 0x17c42f282e5047e)) (q (w 0x190c134805304be 0x76e02282c312ba 0x87e15e843b05f5 0x8fc13285fd03b6) (w 0x1142f885e505ca 0xe4c16641db84d2 0x15441e5853d0d1e 0x187425181670952))) (q (q (w 0xf3412e81bf03b6 0x9942fe821f018e 0x14c11f826904be 0x1142f882c305ca) (w 0x8a40ec40c78bca 0x17ec2ff84c50c26 0xb0c1c1860306e2 0x12d41ed862c83b3)) (q (w 0x47c1b780bb03b2 0xe0c1c0895d05ca 0xdf432187b50c1e 0x2ee161861d057a) (w 0x1040e2819b09b1 0xf408481f3042a 0x2ec06680b90196 0x31c4ae8045023e)))) (q (q (q (w 0xafc30783830c06 0xd9205dc2c30c3a 0x139403440cb862e 0xdb41b280a5067e) (w 0x32e05080cb023e 0x11c0e2819b0331 0xf408482150082 0x6ac0328076808f)) (q (w 0x47c023809f0192 0x190c4ae804f0586 0x180c0f981e70276 0x19243718511014a) (w 0x158c1b680530016 0x31c05d8365007e 0x684267403f808a 0x13c065803e808f))) (q (q (w 0x190c4ae80530016 0xfe16180c70176 0x2ec01f80b906d9 0x141201fc2c3018e) (w 0x98c1f140bb824a 0x6642a7813b06f2 0x1a540e481670fea 0x89c11487530c72)) (q (w 0x114c168806d0336 0x16ac05d86030c26 0x1b842a885890b4e 0x4942fd85ff01d6) (w 0xbd431a861d0662 0x190c2f880c505de 0xb94022834f0586 0x15411e403f807e))))) (q (q (q (q (w 0x62c005807d0632 0x2574029811f0086 0x2a021c64300da 0x1da411e8323009a) (w 0x10ac2fe83cf0dbe 0x6640cd84510862 0x1cac09d83cd0086 0x942ff83f907c6)) (q (w 0x14c03682e1047e 0x15442d586e10b12 0x17ec301803f0c86 0x10e1918368804b) (w 0xb440c85a50015 0x47c4ae8025046e 0x9601f864300a6 0xac0d389390111))) (q (q (w 0x1b403c807d0712 0x154022811f009a 0x190c1c0837d047a 0xb0c012895d007e) (w 0x11f426a852e804b 0x6fc1fe846b08fe 0x10cc21a872b0482 0x1362a885ab079e)) (q (w 0x232412f80f106cd 0x1d0414b82370016 0x2574029811f0852 0x13420f40898c86) (w 0x1532026c3cf0506 0x122c19c837909ee 0x8a417382e9098a 0x22421883c5089e)))) (q (q (q (w 0xd3c1fc804d0bfa 0x180c2f883d9018a 0x15dc37085a70b12 0x17942fd83b10b22) (w 0x17fc02280250586 0x148c11c86d8809b 0xf3c141841f0862 0x1cc39387670bfa)) (q (w 0xec42bb85f107b2 0x1f2044c5e50bf6 0xb1410e85870356 0xa0c20f84311132) (w 0x17c408f85fd079e 0x257432180550bca 0x2ec22085228177 0xdf41c0861d0ef6))) (q (q (w 0xec42bb8089009a 0xfc022895d0bf6 0x13c2026c2c3004a 0xa5c13b40898172) (w 0x2ec18e85fc8177 0x13c25484370c3a 0x248c09c40bb8c86 0x1e40ea815b0082)) (q (w 0x97c13780d70102 0x143418080bb06da 0x17c404c803f023e 0x2c02785e5008a) (w 0x14c01282c30112 0x2ee321804d12ba 0x31606481ab0101 0x24ea063c04f013e))))))) (q (q (q (q (q (q (w 0x104065c0790056 0x31c066c109021e 0x190c005804f0176 0x257401f8053023e) (w 0x13404480450132 0x2062012c0250586 0x2574161811f0582 0x2e4021404d8c86)) (q (w 0x14c04c804d0016 0x1dea021c2c30706 0x136021895d0e6e 0x12b405281eb0219) (w 0x158c2d2894f0ec2 0xfd40a38237005a 0x25740298043009a 0x47c16183830c86))) (q (q (w 0x12fc44f86508087 0x1d84052810d03d6 0x822026c38300a6 0x27418c850d0896) (w 0x2574029804d0172 0x13616183830c86 0xda411e80951249 0x22605c809d0632)) (q (w 0xdb4257823f0da5 0x24ec01e409586d2 0x15442d580950192 0x20642fe802b079e) (w 0x1cdc044800b0ff6 0x190c4ae8053009a 0x10c16183830bf6 0x11401f8025023e)))) (q (q (q (w 0xe0c02280430c92 0x96012803f0586 0xc4201ec3810895 0xe641cd841f066a) (w 0x12a41d884370aee 0xa9c14182c50862 0x241ee86590bfa 0x17942f880db0106)) (q (w 0x36c40b82150d06 0x1dec02a8109021e 0x47c1a7803d047a 0xc6405c803f008a) (w 0x2574321809d004a 0x264381877a807b 0x94092804512ba 0xfc08f80cc804b))) (q (q (w 0xf4005804f008a 0x94321895d00a6 0xfc08f80c48087 0x14c01e800b009e) (w 0x2574021809f0c86 0x2040ad80d6809b 0x47c026893b0056 0xf4005804f007e)) (q (w 0x1364ae864300a6 0x4e411e81851131 0x1e403e802b005a 0x284026858b0082) (w 0x13c0128043013e 0x47c4ae86430016 0xf401f804500a6 0x43c02080ce804b))))) (q (q (q (q (w 0x190c4ae811f0b16 0x1141c0803f0ef6 0x14c01e800b009e 0x96012864312ba) (w 0x14c01e80650015 0x13c01280cb0c86 0xf44ae86430016 0xb0c01f8053023e)) (q (w 0xb6220849c804b 0xf61b6835d06dd 0x1434682591089 0x3c0088626800b) (w 0xfe11982888023 0x19bc020c40b0cc9 0xf342b240438c92 0x13612e816e808b))) (q (q (w 0x13e2fd83850bc9 0x14e0a084d109fd 0xe202ac0eb0be1 0x19635080398446) (w 0x1aaa03cc1fd1259 0x1f61fb84770c42 0xcca00fc0b7003d 0x14542f280b700ca)) (q (w 0x19637185110762 0x12a426d80550a61 0x24c2f740818bde 0x4a044c0df0107) (w 0x2574261401391da 0x25615087ec8127 0x1dc440187030bdd 0x2541d683bd0ef6)))) (q (q (q (w 0x69204ac43b0c8e 0x1543a38603037e 0x148425484db089a 0x17f204fc6e30a22) (w 0xc24075831d012a 0x27c01285ef0be2 0x2561d8866d0126 0x243410a865b041d)) (q (w 0x1d1c30185c50362 0x12a426d809300aa 0x27e04a86e30a42 0x10240d9874f10a9) (w 0xa842fe81390506 0xb1c039804d0a6a 0x27c1d885770c86 0x1362f880950126))) (q (q (w 0x29405b808b0bdd 0x9c04880c28117 0x58a048c0d901aa 0x5242f5409380b2) (w 0x1e943fc8248812b 0x254040812503c6 0x2563718521009a 0x8640a5816b06b1)) (q (w 0x16bc1e586ab0166 0x24d42778181056a 0x144407b85eb0bce 0x187413c409f8dc6) (w 0x6444a382ed00aa 0x27c1ea8081024a 0x60204ac04d012a 0x4e2049c4ef0126)))))) (q (q (q (q (q (w 0x1792050c2a10a6a 0x1a940ef40b9809a 0x1ba205dc3bb0ef6 0x1a9436d848d030e) (w 0x64c4a340c385da 0x75c33c80c305c2 0x49412a82db1052 0x2c0e187488187)) (q (w 0x202c1f287310272 0x222062c25d0c8e 0x25405c80c30176 0xb84222815e818f) (w 0x6b449440c98de2 0x2e406180888197 0x82c16b40cd812a 0x32412680cb019a))) (q (q (w 0x25405c80c5018e 0x59c05b8056818f 0x50c33c82d90332 0x12d409c82150a36) (w 0x2ec10582a10cb6 0xbc435284710112 0x31406185ef018e 0x15e2f880950172)) (q (w 0x1f741b8813b00f9 0x28203ec1250c9e 0x1a204ac90f00e6 0x942f780b700aa) (w 0x257205dc0570173 0x1342f280bb012a 0xd62026c0570c86 0x6042d7805f0342)))) (q (q (q (w 0xad414782190166 0x13b430185ff037e 0x17c402680eb0bca 0x15c049808080af) (w 0x1342ff40578be2 0x15e05c80568127 0x2560c080590045 0x238c10c8217008d)) (q (w 0x17c27680310036 0x1794049818109de 0x2405e40478be2 0x142838023054a) (w 0x22c277400580da 0x254351400980ae 0x1414585c48047 0x13ba002c2550046))) (q (q (w 0x24c00285ef016e 0x141a002c009008e 0x2942f685c300da 0x17dc0f985a90516) (w 0x13402380050bf2 0x4ec003877c800b 0x14440db85c10b7e 0x97427686e30936)) (q (w 0x942f780b700ae 0xf441584009800a 0xcd42b48561075e 0xc7402f84d109a6) (w 0x137c0728779045e 0x3f42f280550bfa 0x18dc2f780b712ba 0x12a421b85490dc6))))) (q (q (q (q (w 0xf7401283b10aee 0x17c4002800900ae 0x1e7418581b48013 0x8e33d825d0eee) (w 0x144430c85c10276 0x2dc3bc86e300b2 0xb0c321805509da 0x15c4ae811f009a)) (q (w 0x1401285ef0012 0xb3c1e68478808f 0x3a40b582870602 0x3c254843700c6) (w 0x14440db81bd0b82 0x17f43bc86e30936 0x4a42f8805509da 0x11c01285ef016e))) (q (q (w 0x15c0028009058e 0x16341a08866800b 0x13a4139880d047a 0x66c276801a8013) (w 0x13a421d86a7008f 0x191c09c404d800a 0x1b1433287730242 0x136002804d0876)) (q (w 0x86410b81a10025 0x6fc0d8833300af 0x1b8c28e851109da 0x17fc30185e50dc2) (w 0x12026c3dd009a 0xfaa049c04d01da 0xccc23a819d0342 0x24c2ff808b012b)))) (q (q (q (w 0x18fa026c5e5009a 0x8412485ef10fe 0xa6427681bf0fae 0x2a045c005009a) (w 0x22c12e8731045a 0x136002804d0032 0x432045c43b0a45 0x24e2f784ed016e)) (q (w 0x2ee02680b9804a 0x80a05ec0270d01 0x132442081450e92 0x974388867b0046) (w 0x2c01380ed03ee 0x1429b88810e7e 0x190c4ae82c3023e 0x5d2011c0bb009a))) (q (q (w 0xee4261404d8a3a 0x2ee0028537000a 0x3cc1d283290521 0x17840df82468187) (w 0x13a41488704818b 0x2ec00283d50f0e 0x4b404840c78046 0x4e40cd892905fa)) (q (w 0xc42da81eb0d46 0xd0410584b9042a 0xa8c11c8343067a 0x31c27482a10e0a) (w 0x2ec01180050986 0x2ee061800a8123 0x86410b814b0025 0x16bc0d880138d56)))))))) (q (q (q (q (q (q (q (w 0x1b8428e8595037e 0x6c2061c55109ae 0x13b42d781bf00ae 0x147426b86030186) (w 0xf7404886e10aa2 0x1d6c00540578172 0x4ec0f48731014a 0x832048c0190c9e)) (q (w 0xd6410c80c382d2 0x1c6c073800f03de 0x17bc00f85310792 0x136c26b84dd0122) (w 0x12a42a886e3037e 0x8c1ea80050c16 0x24c0f9807c8123 0x15c01183d50122))) (q (q (w 0x1d41cb40578172 0x1b8428e80dd0436 0xee433c80a080eb 0x1cfc2a3800a80fb) (w 0x1f2048c1510772 0x74203ec09104b6 0x1f42f74091816e 0x16a403a80b70bb2)) (q (w 0x15c011800509da 0x13441e6806e80fb 0x15dc10b8131011e 0x68405980af0bde) (w 0x2441d88031033a 0x13b42ff8333012a 0x1403e85fd0bca 0x1f630180570046)))) (q (q (q (w 0x14d43da80cb0271 0x25740398503038e 0x2dc24d81b70c86 0x1202049c0250bde) (w 0x134c34c85a30802 0x81c3bc822f00be 0x136c37085a70432 0x126c0dc81bd0952)) (q (w 0x13e400081408143 0x6843fa84cf0a82 0x12a42a481c5033a 0x170404985ff0142) (w 0x154424d84d70372 0x17bc2f280b709da 0xe341ee807d004a 0x63018057000a))) (q (q (w 0x7cc2bd80a501c1 0x1f6092815106e2 0x403e80910bdd 0x1f600280570c06) (w 0x2c34685030c69 0x14dc24d873f036e 0x257432180b709da 0x6403e80250bde)) (q (w 0x600280570002 0xbfa002c4df0be1 0x1ec11040578436 0x1a9c3da839f09c2) (w 0x10ec481800904e6 0x26c38880470ce2 0x10ec214816f02e2 0x52004c00107b2))))) (q (q (q (q (w 0x241dc86b508f6 0xf64356816f02ce 0x27c2f140098002 0x180c3a381a4802b) (w 0x14740df801500aa 0x135c25484db0dc2 0x2bc34d40158aa2 0x86409e813f00de)) (q (w 0x19141e785a9042e 0x176c2ee89330362 0x135c370851d018a 0x6fc37184dd0aa2) (w 0xf3c303404780ea 0x85401881b10d3a 0x11bc236847b0972 0x1b8428e87050602))) (q (q (w 0x175203dc5510d1e 0x1d403d83b9008e 0x15dc00a84e9037e 0x113400080090762) (w 0x560c580ee8013 0x37c10985130099 0x8e416a86d8808f 0xeb4180808b06d6)) (q (w 0x45c39d839b014a 0x17bc28b84db086e 0x59c07585b30426 0x10ec401827d0d5a) (w 0x6fc1ec86550f66 0x13400a85f8809b 0x59c14c81bf008e 0x41ec86ad0caa)))) (q (q (q (w 0x1ffc14e40158012 0xd640cf8062808f 0x2bc0b4816b0a3a 0x13bc1e586e10022) (w 0x17f430185fb0302 0xb1c00085f100aa 0xe9a008c0150012 0x13606d80dd11b2)) (q (w 0x14cc11f803f029d 0x132c00182e30ae6 0x2d40588059006e 0x17bc02685bd0232) (w 0xb1c226827d008e 0x16ac25484db071a 0x1b9c01840038aa2 0x10c406281dd0772))) (q (q (w 0xc167841f02d2 0x16ac34784dd0aee 0xf3c2a886e30762 0x113400086070c16) (w 0x1a5c2ec400389d2 0xfea01fc0db01ba 0x16bc35581730336 0x46402c84ed0136)) (q (w 0x135c3478577007e 0x12a42a883b109b6 0x6400184990bfa 0x400480150022) (w 0x6740d081328007 0x164c2d783cb08fe 0x15430185ff0302 0x437085a70be2)))))) (q (q (q (q (q (w 0x462004c41d0006 0x133c471840300be 0x6840598031042e 0xccc04a8039033a) (w 0x12a426d860d0bd6 0xf2a008c6e309ba 0xa64217804d02ce 0x4620e83d90022)) (q (w 0x9f40b681150535 0xee444783a70602 0x91406d80dd0bb2 0x10c41bf844e802b) (w 0x11f410a84bd0fea 0x6c41dc847b08fe 0x17940ba85930b5e 0x2400885fb07f2))) (q (q (w 0x162428e80030bfe 0xe600086e10b4e 0xb942ec83b903a5 0x10c40b3844f00ae) (w 0xe414c8429085e 0x17fc37083f90b12 0x41ec80110bf6 0x18a004c0090006)) (q (w 0xb8c019827d010e 0x4602c82c7105e 0x21c26583070ccd 0x1bc18e82410562) (w 0x10dc2f28005117e 0x162fe85f10952 0x1400884ed0515 0x60407d823f002e)))) (q (q (q (w 0x180c2fd85ff0e56 0x12642f880550bfa 0xec42bb85510b56 0x1600080030012) (w 0x114c211819b11c9 0x16242f282c90596 0x15aa008c0590dc2 0x29402c8011007a)) (q (w 0x16f408c823f0276 0xfc39580fb0c26 0x17f430185fb0bfe 0x1a3c2bb80050932) (w 0x15441d884db0b56 0x400180090952 0x108415682ce8007 0x16142d18337040a))) (q (q (w 0x1a3c10b821909aa 0x52c01740058aa2 0xc400d800502a6 0xdc2684009879e) (w 0x16f408c82cf001a 0xcdc0e08207040a 0x86426a81310b46 0x1a3c25484db042e)) (q (w 0x6ec10840118aa2 0x5e2de8753010a 0x16a2017c88f0bb1 0x17bc2768033816e) (w 0xc0178151006f 0xbe02a80dd01b6 0x1a94344824b03f1 0xd6201cc3d70dbe))))) (q (q (q (q (w 0xccc02f81a1033a 0x16c4718176807f 0x11e2de86e30516 0xdb411e86af0b2d) (w 0x3e410a83710d96 0x16bc0f981b10336 0xf5c36f86e10a3a 0x1b8428e80990292)) (q (w 0x136c2b585bd014a 0x13600080030952 0x92c40180d10479 0x15ac01c803d031a) (w 0x29408c8059009a 0x425485bd09b6 0xfc2ff40398006 0x12a426d8119001a))) (q (q (w 0x180c01c85e50b7a 0xd42dd404d805e 0x2bc02381e100c6 0xb1c01e823f07c6) (w 0x17fc0068059014a 0x16f425484db0232 0xdc2fd85510b56 0xbc0008039009a)) (q (w 0x11432640378c06 0xdc4262403982de 0x12414983d6807b 0x3040a8808f0eaa) (w 0x17842f785d30772 0x29403a80b70152 0x10941368048808b 0x1adc10a83910526)))) (q (q (q (w 0x2340d883d70cca 0x23c30a86ef0dee 0xdc022856b02a2 0x294370851d0006) (w 0x12a426d811900b2 0xe01780010b7a 0xa0c14d402f8172 0xe403f85fd00b2)) (q (w 0x179412285510b56 0x11c435a85fc806f 0xdc17287b5064e 0x14d409c81b30056) (w 0x17bc08f80730542 0xb0c2f8895d004a 0x1c3201bc5e50c86 0x18402f838506ea))) (q (q (w 0x17bc1cd829b0226 0x14b40e54039804a 0x7ec1cc830304fe 0x12a421b86e10b4e) (w 0x116294859f0ad2 0xe4296838f0215 0x14f42b480450c46 0x91425484370a92)) (q (w 0xe2022c0250bde 0x9141e182830c46 0xf4a01cc0250bde 0xfe43958039008a) (w 0x179412280370bfe 0x14f42f880250bde 0x15442d584a9086e 0x104c0ae8764806f))))))) (q (q (q (q (q (q (w 0xa842d885350272 0x257417a802500e6 0x17ec30180370c86 0x8cc157817a8073) (w 0x149c1ba81ca808b 0x11e1d7855d09fa 0xe6c1cc8335008a 0x1b416f404587f2)) (q (w 0x8a401e873c8093 0x18d4229877b08e2 0xc0402482e505e6 0xdd4262403d87f2) (w 0x114c198822902f6 0x7ec02482e50c6a 0x1074022827d007a 0x162409180250bde))) (q (q (w 0x12a421b86e10b4e 0x8d42af403d87f2 0xabc2274045875e 0xe6419a80470866) (w 0x1b842d385890736 0xf8a023c4a9086e 0xd4408e870d001e 0xaa2024c35306ea)) (q (w 0xc04024861f08f6 0xdd41b980448093 0xcec1218044809b 0x7ec026861f06aa) (w 0x11c14082870092 0x17bc01e83d70bfa 0x190c161895d0246 0x152426d86e10b4e)))) (q (q (q (w 0x942a885ab0952 0x42fd860307f2 0xdc01c85ff0006 0x42fd85f1005e) (w 0xde00180550c06 0x942f7837507fd 0x8f4014800a8073 0x1a0404e81610c6a)) (q (w 0x741b880d301ae 0xa341ab802b0032 0xe9c18081390bca 0x14e44938923002a) (w 0x942f7811f0c7e 0x257416184a90a92 0x5608880db0c86 0xc6c005806b0479))) (q (q (w 0x6600c8643064a 0x762fd81230029 0x1c1429c8103012d 0x164180807f00ee) (w 0x942f7811d06b6 0x47c133854909b6 0x4e401581b3016e 0x12a4150802f0a6a)) (q (w 0x74321895d0586 0x91401b81230c7e 0x17bc00085fb0bca 0xb42014c003004a) (w 0x17c182846705ce 0x17bc08e822f06b6 0x1b842d38589004a 0xe4254854909b6))))) (q (q (q (q (w 0xe8405e800a8057 0xa6c13e870910a2 0x220401580a50226 0x2574161811f0932) (w 0xfe4091863f0c86 0x9142a885ab0e56 0xae01285ef0bf6 0x1c142b4841d07a5)) (q (w 0x9c17382b90a5a 0x3cc13e800b059a 0x16418085390742 0x47c08e838506b6) (w 0x12a42a4853d09b6 0x16ac39586430586 0x942f782450aa2 0xf4a013c95d0e7e))) (q (q (w 0xdfc2b484d3050a 0xb9c02883730a5a 0x2d405881890536 0xf3401580270226) (w 0x91401485ff0e56 0x1b842d385ef0bca 0x16ac25485490a7a 0x180c2fd80250aa2)) (q (w 0x48c31f8001003a 0xeaa013c0370006 0x16c40e983d70032 0x190c4ae873f05ea) (w 0x120410c87ac8033 0x17fc01a83f90c72 0x6e40de801900c6 0x17040f2811d027e)))) (q (q (q (w 0x2e427680b703ea 0x17bc31f8027058e 0x1b842d381230252 0x154426b84a909b6) (w 0x7430185fb004a 0xe0008003006e 0x7ac10a88bb0cf9 0x21dc0cd801b0b6a)) (q (w 0x6600184050c9a 0x763db871d0479 0x55444683a90271 0x1ce429284450576) (w 0xc3678789003a 0x254c0d4870a803b 0x1c2a013c40502fa 0x740134029831e))) (q (q (w 0x66001801907aa 0x123200ec1af0e15 0xa40ad80a70b72 0x19bc3cf870b0a4a) (w 0x14aa013c4050e96 0x9c363882d04e2 0x64202841b0cde 0x7400140278006)) (q (w 0x1c376401d804e 0xcf432985550f06 0x121c35f837b068a 0x64013801d0f6a) (w 0x3401f40078006 0x4d2006c0950302 0x88c09c877b0f86 0xccc189881d0bbe)))))) (q (q (q (q (q (w 0x17a409785d10d06 0x6600187030782 0x642f2800d0be1 0xe0c21f4007800e) (w 0x1e0408003000e 0x60a006c1a10461 0x49c2e780830132 0x6602a80bf042a)) (q (w 0x62006c1ef0019 0x192200cc003000e 0x4e200ec02d0f6e 0x4b40b280790136) (w 0xfc2e283830bfe 0x2cc02e85d90bde 0x60403a80a5016e 0x17942f8843f09de))) (q (q (w 0x1c1c02140278006 0x106c38380aa8053 0xc04284402b82a2 0xfcc1b280a50276) (w 0xbe20582510f5e 0x110c255810111d5 0x13ac27d8315069a 0x199411e876d091e)) (q (w 0x1edc3888789006b 0x15642e440378e22 0x10540f581ff0062 0x1c443db89150272) (w 0x1d42ea83b90f86 0x1bf43e784b48073 0x11ac237847b0602 0x7a40a68052807b)))) (q (q (q (w 0xfe0df86a101c6 0xe0c02c863d0b05 0x2dc2f781250a0e 0xdec21e4043814a) (w 0x136c0214045824a 0xb72023c4a908ea 0x10e41b440498642 0x1cdc022404d8642)) (q (w 0x19ac47f8734808b 0x14e01285ee80a3 0x12aa02bc30902f1 0x97202dc40b0566) (w 0x18ea02ec3cd127a 0x10ba02fc76f0912 0x1cdc14c8469032a 0x1c4c3db8505047a))) (q (q (w 0x208c02a406187b2 0x14c41e480db00b2 0x18dc03085ef00c7 0x21a2030c0030dc6) (w 0x15c40ac87291196 0x1edc35987590c76 0x15b432f8443084a 0x74115841b0e8a)) (q (w 0x217c334406b861a 0x1ac10a803103d6 0x18dc031406b8d76 0x18403585ef0dc6) (w 0x11cc2e740618006 0x25402680a90016 0x17fc31f87b7006a 0x1d438888850072))))) (q (q (q (q (w 0x18400183d9004e 0xe403285ee8073 0x26201cc061083a 0x16a200ec01d0056) (w 0x13c1b8866903d6 0xe400e85ef016e 0x15200ec00300c2 0x14c05b8069002a)) (q (w 0x742fd895d01fa 0xe1c1de802c802b 0xb0c4ae801500be 0x2b200ac003003a) (w 0x1d2c1b8838703d6 0x1aea00ec0530cde 0x6341f0402b820a 0xb616380150006))) (q (q (w 0x203201cc1f1053d 0x10ec356876d0316 0x541ec80030f36 0xf64016801502de) (w 0xc00a8107009b 0x4e2027c02d004e 0x12240b284870892 0x16ac25083710056)) (q (w 0xb0c2f282450aa2 0x14c4ae85fb0c86 0xc00a804d009e 0x8e0118015805a) (w 0x144401880130035 0x2462009c1bf0dc6 0x104100402b870e 0xbc01a402d922a)))) (q (q (q (w 0xbe00a80230f6e 0x2c09c825b01fd 0x1af407a80670f7a 0x11041da829302e2) (w 0xf340118015005e 0x11c02c80448017 0xbe0118015000e 0x12b201ac3bd10a5)) (q (w 0x12da020c38700b6 0x124410e802b0882 0x25433985e4808b 0x17bc01580b7005a) (w 0x21d401b87110272 0xb600a8023112e 0x934234819707e5 0x1f5c01086650816))) (q (q (w 0x2dc04a85e50532 0x54016800b0bde 0x222005c5ff0046 0x21d409c8313008a) (w 0x173c00a8023112e 0x860df80550072 0x2dc18480950075 0x841e6802f0bde)) (q (w 0x17fc0df800b0be2 0x1244416400b883a 0x10ec323864d0272 0x8c00584050136) (w 0x1eec396400b802a 0x55c2414021881a 0xb620683ef07da 0x14dc02087c3119d))))))))) (q (q (q (q (q (w 0xbe02280250daa 0xd4015c02b0585 0x21d409c40358922 0x1c44016802b006f) (w 0x1af402589308073 0x110438087130852 0x1c4c016402b8056 0xe401580370042)) (q (w 0x2c01280150046 0xb0c017895c8043 0xae00580150046 0xac2f8817f00b9) (w 0x2c02980150042 0x543ae80228017 0x166c17c400b8016 0x100c073803f03da))) (q (q (w 0x18dc05b85310e36 0x1a3c0df86e30a22 0x126401e40158aa2 0x154434780750c7e) (w 0x18c2010c00b037e 0xc437280eb0706 0x11ac008847b002e 0x1a3c0df8497079e)) (q (w 0x1b8428e800d0aa2 0x241118682801b 0x181430480a30782 0x5e00583b10aee) (w 0x1cdc2fd800d0bf9 0x3624b800b002e 0x202400780150be9 0x342f783c9003e)))) (q (q (q (w 0x2c37185110c6e 0x9c0108003092e 0x14dc01e400d8042 0xf3c0df893d0be2) (w 0x3402985fd0bf6 0x3600585510d1e 0x14c4073800f007d 0x3e00f80b70792)) (q (w 0x49200ac4e70ed5 0x12405d401790be 0x199442f85cf0bb2 0x5c0f8800700ea) (w 0xf7400987890256 0x34000800b07aa 0x1c00785ee800f 0xf7437185110c6e))) (q (q (w 0x40064007801a 0x17c405b80568003 0x43dc877b002a 0x9400683d512ba) (w 0x2c00381bf00a6 0x248c2a5850a801f 0xd412b81390356 0x190c08f85f10a6e)) (q (w 0xc7200ac2c312ba 0x179444b80150612 0x341ea85fd0002 0x1c254843700a6) (w 0xc3a000c00f0016 0x2c3358051039e 0x102c00e40078002 0x24ec3ab877b077a))))) (q (q (q (q (w 0xadc30d400d926e 0xbdc3bd86fd096a 0xa4021400f80da 0x401985a90bde) (w 0x18dc005800707ae 0x68c30040158dc6 0x3c0f585c50eb2 0x1c1eb841b002a)) (q (w 0x2c03a85d90002 0x1b3404a400f8006 0x3c00c85e50052 0x4005800707ae) (w 0xb0a007c5ff0006 0x106c007895d001a 0xc00383d70002 0x1b7417540018016))) (q (q (w 0x7340e786b10ada 0x17f2003c66b00a2 0xec42bb80130012 0x3600585fc8013) (w 0x44007c0c303b9 0x16ac37184dd079e 0x7bc2a8868f037e 0x2c004800d0bf6)) (q (w 0xc0008497089a 0xf3c002800e8013 0x15dc2d586e309ba 0x154434781bf0762) (w 0x24003400583de 0x1e001800b07ae 0x124435581eb11bd 0x225c1f781390276)))) (q (q (q (w 0x26202809b07aa 0x6c2f7819b04f5 0x243a581eb0066 0x14440058007080a) (w 0x1e00180010dc6 0x4dc28788b30b99 0x11143db85ef0012 0x7f447e85b9111a)) (q (w 0x237c1b8826b03d6 0x4e424882ab0e66 0xf541f68855047e 0xc202809b0016) (w 0x46c02940098002 0x17ea006c1bf000e 0x4226800d000a 0x2c2fe8003092e))) (q (w 0x1ac40388774800b 0x144330833d039a 0x1420d87350cd6 0x94001800b07ae) (w 0x260048005800e 0x7411b85b90a01 0x1014004841b0cde 0x40018007000a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  intro h23 h48 h55 h59 h61 h95 h97 h112 h126
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u81 := (R (R Z4000 u48 48) u112 112)
  have u87 := (R (R (R Z4025 u23 23) u48 48) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u96 := (R u127 (R u95 (R u87 Z1588 87) 95) 127)
  have u93 := (R u127 (R u95 (R u87 Z1594 87) 95) 127)
  have u91 := (R u127 (R u95 (R u87 Z1597 87) 95) 127)
  have u79 := (R u127 (R u95 (R u87 Z1599 87) 95) 127)
  have u15 := (R (R (R Z3972 u48 48) u79 79) u112 112)
  have u27 := (R (R (R Z4041 u48 48) u91 91) u112 112)
  have u29 := (R (R (R Z4056 u48 48) u93 93) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have good : Claims4 f s2326049 := ⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1441 u91 91) u96 96),Z2665,(R (R Z4138 u48 48) u112 112)⟩,⟨Z405,Z1860,(R (R Z2990 u50 50) u62 62),Z405⟩,⟨Z703,Z2064,Z3521,Z703⟩,⟨(R u82 Z1109 82),Z2258,Z3810,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1547 u93 93) u96 96),(R (R Z2722 u55 55) u61 61),(R u65 Z128 65)⟩,⟨Z498,(R Z1900 u97 97),(R Z3096 u59 59),Z498⟩,⟨(R u15 Z779 15),Z2103,Z3619,(R u15 Z779 15)⟩,⟨(R u32 Z1200 32),(R (R Z2323 u111 111) u125 125),Z3848,(R u32 Z1200 32)⟩⟩,⟨⟨(R u65 Z231 65),Z1752,(R u126 Z2787 126),(R u65 Z231 65)⟩,⟨(R (R Z563 u79 79) u91 91),(R u98 Z1948 98),(R u63 Z3235 63),(R (R Z563 u79 79) u91 91)⟩,⟨(R (R Z940 u17 17) u23 23),(R u98 Z2151 98),Z3706,(R (R Z940 u17 17) u23 23)⟩,⟨(R u29 Z1254 29),(R u63 Z2394 63),Z3886,(R u29 Z1254 29)⟩⟩,⟨⟨(R u15 Z318 15),(R Z1796 u97 97),(R (R Z2909 u119 119) u128 128),(R u15 Z318 15)⟩,⟨(R u29 Z628 29),(R (R Z2009 u111 111) u119 119),Z3385,(R u29 Z628 29)⟩,⟨(R u82 Z1011 82),Z2205,Z3749,(R u82 Z1011 82)⟩,⟨(R u27 Z1355 27),(R (R Z2616 u55 55) u59 59),Z3959,(R u27 Z1355 27)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u29 Z1464 29),Z2680,Z4158⟩,⟨(R u65 Z437 65),(R Z1874 u33 33),Z2995,(R u65 Z437 65)⟩,⟨Z719,Z2076,Z3574,Z719⟩,⟨(R u82 Z1121 82),(R Z2271 u112 112),Z3826,(R u82 Z1121 82)⟩⟩,⟨⟨Z176,(R u32 Z1623 32),(R (R Z2747 u119 119) u125 125),Z176⟩,⟨(R u27 (R u15 Z518 15) 27),Z1905,(R (R Z3119 u123 123) u128 128),(R u27 (R u15 Z518 15) 27)⟩,⟨(R u32 (R u15 Z785 15) 32),(R Z2112 u97 97),Z3635,(R u32 (R u15 Z785 15) 32)⟩,⟨(R u87 Z1212 87),(R Z2327 u125 125),Z3860,(R u87 Z1212 87)⟩⟩,⟨⟨(R u65 Z238 65),Z1765,Z2795,(R u65 Z238 65)⟩,⟨Z593,Z1965,(R u63 (R u32 Z3273 32) 63),Z593⟩,⟨(R (R Z967 u81 81) u91 91),(R u98 Z2158 98),Z3722,(R (R Z967 u81 81) u91 91)⟩,⟨(R u18 Z1297 18),(R u63 (R u15 Z2401 15) 63),Z3928,(R u18 Z1297 18)⟩⟩,⟨⟨(R u87 Z332 87),(R u98 Z1826 98),(R (R Z2933 u59 59) u61 61),(R u87 Z332 87)⟩,⟨(R u15 Z633 15),Z2017,Z3463,(R u15 Z633 15)⟩,⟨(R u29 Z1032 29),(R (R Z2219 u111 111) u123 123),Z3773,(R u29 Z1032 29)⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z2630,Z4110,(R (R (R u27 Z1367 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2691,(R u1 Z101 1)⟩,⟨(R u65 Z447 65),Z1882,(R u126 Z3004 126),(R u65 Z447 65)⟩,⟨(R u15 Z725 15),(R Z2088 u33 33),Z3579,(R u15 Z725 15)⟩,⟨(R u87 Z1161 87),Z2283,Z3835,(R u87 Z1161 87)⟩⟩,⟨⟨(R Z191 u66 66),(R u32 (R Z1631 u31 31) 32),Z2753,(R Z191 u66 66)⟩,⟨(R u15 Z525 15),(R u34 Z1922 34),(R u126 Z3220 126),(R u15 Z525 15)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2117,Z3652,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨Z1224,(R u126 Z2361 126),Z3868,Z1224⟩⟩,⟨⟨Z277,Z1780,(R Z2881 u55 55),Z277⟩,⟨Z612,(R Z1983 u55 55),Z3325,Z612⟩,⟨(R u18 Z981 18),Z2172,Z3733,(R u18 Z981 18)⟩,⟨(R u82 Z1323 82),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3936,(R u82 Z1323 82)⟩⟩,⟨⟨(R u87 Z345 87),(R u98 Z1836 98),Z2946,(R u87 Z345 87)⟩,⟨Z651,Z2043,Z3488,Z651⟩,⟨(R u87 Z1065 87),Z2223,Z3791,(R u87 Z1065 87)⟩,⟨(R u32 (R u27 Z1400 27) 32),(R Z2644 u123 123),(R (R Z4124 u48 48) u112 112),(R u32 (R u27 Z1400 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u32 (R u29 Z1502 29) 32),(R Z2697 u114 114),(R u65 Z117 65)⟩,⟨Z471,Z1892,Z3091,Z471⟩,⟨(R (R u15 Z748 15) u31 31),Z2094,Z3596,(R (R u15 Z748 15) u31 31)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z2300 u61 61),Z3841,(R (R u87 Z1178 87) u119 119)⟩⟩,⟨⟨(R u1 Z211 1),(R u98 Z1736 98),(R (R Z2779 u50 50) u62 62),(R u1 Z211 1)⟩,⟨Z542,(R u98 Z1938 98),(R (R u126 (R Z3226 u125 125) 126) u128 128),Z542⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2131 34),Z3683,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u29 (R u27 Z1236 27) 29),(R u126 Z2365 126),Z3882,(R u29 (R u27 Z1236 27) 29)⟩⟩,⟨⟨Z300,Z1791,Z2901,Z300⟩,⟨Z617,Z1991,Z3335,Z617⟩,⟨(R u82 Z1000 82),(R Z2195 u59 59),Z3739,(R u82 Z1000 82)⟩,⟨(R u82 Z1331 82),(R (R (R Z2538 u81 81) u97 97) u114 114),(R (R Z3952 u48 48) u112 112),(R u82 Z1331 82)⟩⟩,⟨⟨Z401,(R u98 Z1841 98),(R (R Z2964 u123 123) u125 125),Z401⟩,⟨(R (R Z668 u79 79) u93 93),Z2056,Z3495,(R (R Z668 u79 79) u93 93)⟩,⟨(R u18 Z1081 18),(R Z2245 u48 48),Z3805,(R u18 Z1081 18)⟩,⟨(R u32 Z1412 32),Z2652,Z4131,(R u32 Z1412 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R Z1442 u91 91) u96 96),(R Z2673 u50 50),(R (R Z4139 u48 48) u112 112)⟩,⟨Z406,Z1866,(R (R Z2991 u50 50) u62 62),Z406⟩,⟨Z705,Z2065,Z3525,Z705⟩,⟨(R u82 Z1113 82),Z2259,Z3813,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u32 Z1617 32),(R (R Z2726 u55 55) u61 61),(R u65 Z129 65)⟩,⟨(R Z510 u66 66),(R Z1901 u97 97),Z3111,(R Z510 u66 66)⟩,⟨(R u32 (R u15 Z780 15) 32),Z2106,Z3620,(R u32 (R u15 Z780 15) 32)⟩,⟨(R u32 Z1202 32),(R Z2324 u111 111),Z3849,(R u32 Z1202 32)⟩⟩,⟨⟨(R u65 Z232 65),Z1754,(R u126 Z2788 126),(R u65 Z232 65)⟩,⟨(R (R Z564 u79 79) u91 91),(R u98 Z1950 98),(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R Z564 u79 79) u91 91)⟩,⟨(R u87 Z950 87),(R u98 Z2152 98),Z3716,(R u87 Z950 87)⟩,⟨Z1271,(R u63 Z2396 63),Z3908,Z1271⟩⟩,⟨⟨(R Z323 u23 23),(R u34 Z1801 34),(R (R Z2910 u119 119) u128 128),(R Z323 u23 23)⟩,⟨(R u29 (R u15 Z630 15) 29),(R (R Z2010 u111 111) u119 119),Z3451,(R u29 (R u15 Z630 15) 29)⟩,⟨(R u82 Z1012 82),Z2211,Z3756,(R u82 Z1012 82)⟩,⟨(R (R (R u27 Z1363 27) u31 31) u59 59),(R (R Z2619 u55 55) u59 59),Z4104,(R (R (R u27 Z1363 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R u29 Z1468 29) u31 31),Z2681,Z4160⟩,⟨(R u65 Z440 65),(R Z1875 u33 33),(R u126 Z2997 126),(R u65 Z440 65)⟩,⟨Z720,Z2077,Z3575,Z720⟩,⟨(R u95 (R u87 Z1157 87) 95),(R Z2275 u112 112),Z3829,(R u95 (R u87 Z1157 87) 95)⟩⟩,⟨⟨Z184,(R u32 (R Z1628 u31 31) 32),(R (R Z2748 u119 119) u125 125),Z184⟩,⟨(R u15 Z519 15),(R u34 Z1910 34),(R (R Z3120 u123 123) u128 128),(R u15 Z519 15)⟩,⟨(R u32 Z789 32),(R Z2114 u97 97),Z3637,(R u32 Z789 32)⟩,⟨(R u87 Z1214 87),(R (R Z2328 u111 111) u125 125),Z3861,(R u87 Z1214 87)⟩⟩,⟨⟨(R u65 Z239 65),Z1777,(R Z2802 u114 114),(R u65 Z239 65)⟩,⟨Z595,Z1971,Z3317,Z595⟩,⟨(R u18 Z971 18),(R u98 Z2160 98),Z3724,(R u18 Z971 18)⟩,⟨(R u18 Z1303 18),(R u63 (R u15 Z2402 15) 63),Z3929,(R u18 Z1303 18)⟩⟩,⟨⟨Z333,(R u98 Z1827 98),(R (R Z2934 u59 59) u61 61),Z333⟩,⟨(R u29 (R u15 Z634 15) 29),Z2018,Z3464,(R u29 (R u15 Z634 15) 29)⟩,⟨(R u29 Z1043 29),(R Z2220 u123 123),Z3786,(R u29 Z1043 29)⟩,⟨Z1394,Z2636,Z4112,Z1394⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2692,(R u1 Z102 1)⟩,⟨(R u65 Z449 65),Z1886,(R u126 Z3010 126),(R u65 Z449 65)⟩,⟨(R u15 Z729 15),(R Z2089 u33 33),Z3589,(R u15 Z729 15)⟩,⟨(R u95 (R u87 Z1163 87) 95),Z2294,Z3837,(R u95 (R u87 Z1163 87) 95)⟩⟩,⟨⟨Z194,(R u34 Z1719 34),Z2756,Z194⟩,⟨(R u27 (R u15 Z529 15) 27),(R u98 Z1932 98),(R u126 Z3223 126),(R u27 (R u15 Z529 15) 27)⟩,⟨(R u82 Z906 82),(R u34 Z2119 34),Z3665,(R u82 Z906 82)⟩,⟨Z1227,Z2362,Z3875,Z1227⟩⟩,⟨⟨Z287,Z1781,(R Z2884 u55 55),Z287⟩,⟨Z613,(R Z1984 u55 55),Z3327,Z613⟩,⟨(R u18 Z983 18),Z2174,Z3735,(R u18 Z983 18)⟩,⟨(R u82 Z1325 82),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3938,(R u82 Z1325 82)⟩⟩,⟨⟨Z382,(R u98 Z1837 98),(R (R Z2959 u123 123) u125 125),Z382⟩,⟨Z653,Z2044,Z3489,Z653⟩,⟨(R (R Z1074 u81 81) u93 93),Z2226,Z3793,(R (R Z1074 u81 81) u93 93)⟩,⟨(R u32 (R u27 Z1401 27) 32),(R (R Z2645 u119 119) u123 123),Z4127,(R u32 (R u27 Z1401 27) 32)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u32 (R u29 Z1503 29) 32),(R Z2699 u114 114),(R u65 Z118 65)⟩,⟨Z472,Z1893,(R Z3092 u59 59),Z472⟩,⟨(R (R u15 Z749 15) u31 31),Z2096,Z3613,(R (R u15 Z749 15) u31 31)⟩,⟨Z1182,(R Z2302 u61 61),Z3842,Z1182⟩⟩,⟨⟨(R u1 Z213 1),(R u98 Z1739 98),(R u126 Z2781 126),(R u1 Z213 1)⟩,⟨Z547,(R u98 Z1942 98),(R (R u126 (R Z3227 u125 125) 126) u128 128),Z547⟩,⟨Z917,(R u34 Z2134 34),Z3684,Z917⟩,⟨(R u29 Z1242 29),(R u126 Z2374 126),Z3883,(R u29 Z1242 29)⟩⟩,⟨⟨(R u15 Z302 15),Z1792,Z2904,(R u15 Z302 15)⟩,⟨Z618,(R (R Z2005 u111 111) u119 119),Z3337,Z618⟩,⟨(R u82 Z1007 82),(R Z2196 u59 59),Z3741,(R u82 Z1007 82)⟩,⟨(R u82 Z1332 82),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3955,(R u82 Z1332 82)⟩⟩,⟨⟨Z402,Z1850,Z2965,Z402⟩,⟨(R (R Z670 u79 79) u93 93),(R Z2058 u112 112),Z3496,(R (R Z670 u79 79) u93 93)⟩,⟨(R u18 Z1089 18),Z2252,Z3806,(R u18 Z1089 18)⟩,⟨(R u32 Z1413 32),Z2653,(R (R Z4135 u48 48) u112 112),(R u32 Z1413 32)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u29 Z1452 29),Z2678,Z4154⟩,⟨(R u1 Z420 1),Z1868,(R u126 Z2992 126),(R u1 Z420 1)⟩,⟨Z715,Z2067,Z3546,Z715⟩,⟨(R u82 Z1115 82),Z2265,Z3817,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u32 Z1618 32),Z2732,(R u65 Z130 65)⟩,⟨Z512,(R Z1903 u97 97),Z3112,Z512⟩,⟨(R u15 Z782 15),Z2109,Z3632,(R u15 Z782 15)⟩,⟨(R Z1205 u23 23),(R (R Z2325 u111 111) u125 125),Z3854,(R Z1205 u23 23)⟩⟩,⟨⟨(R u65 Z233 65),Z1763,(R u126 Z2793 126),(R u65 Z233 65)⟩,⟨Z565,Z1955,(R u63 Z3269 63),Z565⟩,⟨Z953,(R u98 Z2154 98),Z3719,Z953⟩,⟨(R (R (R Z1282 u81 81) u91 91) u93 93),(R u63 (R u15 Z2398 15) 63),(R (R Z3909 u48 48) u112 112),(R (R (R Z1282 u81 81) u91 91) u93 93)⟩⟩,⟨⟨(R u87 Z329 87),(R u34 Z1802 34),Z2912,(R u87 Z329 87)⟩,⟨(R u15 Z631 15),Z2011,Z3460,(R u15 Z631 15)⟩,⟨Z1021,(R (R Z2217 u111 111) u123 123),Z3763,Z1021⟩,⟨(R (R (R u27 Z1364 27) u31 31) u59 59),(R (R Z2620 u55 55) u59 59),(R (R Z4105 u48 48) u112 112),(R (R (R u27 Z1364 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2682,Z4163⟩,⟨(R u65 Z443 65),Z1880,(R u126 Z2998 126),(R u65 Z443 65)⟩,⟨Z721,Z2080,Z3577,Z721⟩,⟨(R u87 Z1158 87),Z2276,Z3830,(R u87 Z1158 87)⟩⟩,⟨⟨Z185,(R u32 (R Z1629 u31 31) 32),(R (R Z2750 u119 119) u125 125),Z185⟩,⟨(R u27 Z522 27),(R u34 Z1911 34),(R (R Z3122 u123 123) u128 128),(R u27 Z522 27)⟩,⟨Z814,(R Z2115 u97 97),Z3639,Z814⟩,⟨(R u87 Z1215 87),Z2329,Z3864,(R u87 Z1215 87)⟩⟩,⟨⟨Z244,Z1778,Z2859,Z244⟩,⟨Z600,(R Z1979 u55 55),Z3318,Z600⟩,⟨(R u18 Z972 18),Z2166,Z3726,(R u18 Z972 18)⟩,⟨(R u82 Z1316 82),Z2488,Z3930,(R u82 Z1316 82)⟩⟩,⟨⟨(R u87 Z336 87),(R u98 Z1828 98),(R (R Z2935 u59 59) u61 61),(R u87 Z336 87)⟩,⟨(R u29 Z637 29),Z2040,Z3465,(R u29 Z637 29)⟩,⟨(R (R Z1046 u17 17) u23 23),(R (R Z2221 u111 111) u123 123),Z3787,(R (R Z1046 u17 17) u23 23)⟩,⟨(R u32 (R u27 Z1395 27) 32),(R (R Z2641 u119 119) u123 123),Z4114,(R u32 (R u27 Z1395 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1500,Z2693,(R u1 Z103 1)⟩,⟨(R u65 Z450 65),Z1887,(R Z3015 u114 114),(R u65 Z450 65)⟩,⟨(R u15 Z735 15),Z2091,Z3591,(R u15 Z735 15)⟩,⟨(R u95 (R u87 Z1169 87) 95),(R Z2297 u61 61),Z3839,(R u95 (R u87 Z1169 87) 95)⟩⟩,⟨⟨(R u1 Z206 1),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2757,(R u1 Z206 1)⟩,⟨(R u15 Z530 15),(R u98 Z1936 98),(R (R u126 (R Z3224 u125 125) 126) u128 128),(R u15 Z530 15)⟩,⟨(R u82 Z907 82),(R u34 Z2122 34),Z3670,(R u82 Z907 82)⟩,⟨(R Z1234 u96 96),(R u126 Z2363 126),Z3880,(R Z1234 u96 96)⟩⟩,⟨⟨Z288,Z1789,Z2897,Z288⟩,⟨Z614,Z1985,Z3328,Z614⟩,⟨(R u82 Z997 82),(R Z2191 u59 59),Z3737,(R u82 Z997 82)⟩,⟨(R u82 Z1328 82),Z2525,Z3949,(R u82 Z1328 82)⟩⟩,⟨⟨Z399,(R u98 Z1839 98),(R (R Z2960 u123 123) u125 125),Z399⟩,⟨(R (R Z665 u79 79) u93 93),Z2047,Z3491,(R (R Z665 u79 79) u93 93)⟩,⟨Z1076,Z2231,Z3800,Z1076⟩,⟨(R u27 Z1403 27),(R (R Z2646 u119 119) u123 123),Z4128,(R u27 Z1403 27)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u126 Z1545 126),Z2700,(R u65 Z125 65)⟩,⟨Z486,Z1894,(R Z3093 u59 59),Z486⟩,⟨(R (R u15 Z750 15) u31 31),Z2097,Z3614,(R (R u15 Z750 15) u31 31)⟩,⟨(R u32 Z1197 32),Z2307,Z3845,(R u32 Z1197 32)⟩⟩,⟨⟨(R u65 Z225 65),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2782,(R u65 Z225 65)⟩,⟨(R (R Z559 u79 79) u91 91),(R u98 Z1943 98),(R u126 (R Z3228 u125 125) 126),(R (R Z559 u79 79) u91 91)⟩,⟨(R u27 Z926 27),(R u98 Z2145 98),Z3686,(R u27 Z926 27)⟩,⟨(R u29 (R u27 Z1247 27) 29),(R u126 Z2375 126),Z3884,(R u29 (R u27 Z1247 27) 29)⟩⟩,⟨⟨(R u15 Z309 15),(R Z1794 u97 97),(R (R Z2906 u119 119) u128 128),(R u15 Z309 15)⟩,⟨(R u29 (R u15 Z621 15) 29),(R Z2006 u111 111),Z3339,(R u29 (R u15 Z621 15) 29)⟩,⟨(R u82 Z1009 82),Z2198,Z3745,(R u82 Z1009 82)⟩,⟨(R u27 Z1343 27),Z2594,Z3956,(R u27 Z1343 27)⟩⟩,⟨⟨Z403,Z1852,Z2968,Z403⟩,⟨Z671,(R Z2059 u112 112),Z3498,Z671⟩,⟨(R u82 Z1103 82),Z2253,Z3808,(R u82 Z1103 82)⟩,⟨Z1436,Z2656,(R (R Z4136 u48 48) u112 112),Z1436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u29 Z1453 29),Z2679,Z4156⟩,⟨(R u1 Z421 1),Z1872,Z2994,(R u1 Z421 1)⟩,⟨Z718,Z2070,Z3572,Z718⟩,⟨(R u82 Z1120 82),Z2269,Z3823,(R u82 Z1120 82)⟩⟩,⟨⟨Z172,(R u32 Z1620 32),Z2736,Z172⟩,⟨Z516,(R Z1904 u97 97),(R (R Z3118 u123 123) u128 128),Z516⟩,⟨(R u32 (R u15 Z783 15) 32),(R Z2111 u97 97),Z3633,(R u32 (R u15 Z783 15) 32)⟩,⟨(R u87 Z1211 87),(R (R Z2326 u111 111) u125 125),Z3858,(R u87 Z1211 87)⟩⟩,⟨⟨(R u65 Z237 65),Z1764,(R u126 Z2794 126),(R u65 Z237 65)⟩,⟨Z579,Z1958,(R u63 (R u32 Z3271 32) 63),Z579⟩,⟨(R u87 Z962 87),(R u98 Z2157 98),Z3721,(R u87 Z962 87)⟩,⟨Z1288,(R u63 Z2399 63),Z3918,Z1288⟩⟩,⟨⟨Z330,Z1824,Z2920,Z330⟩,⟨(R u29 (R u15 Z632 15) 29),Z2014,Z3462,(R u29 (R u15 Z632 15) 29)⟩,⟨Z1023,(R Z2218 u111 111),Z3771,Z1023⟩,⟨(R (R (R u27 Z1366 27) u31 31) u59 59),Z2623,Z4109,(R (R (R u27 Z1366 27) u31 31) u59 59)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2690,(R u1 Z100 1)⟩,⟨(R u65 Z446 65),Z1881,(R u126 Z3003 126),(R u65 Z446 65)⟩,⟨Z723,Z2083,Z3578,Z723⟩,⟨(R u95 (R u87 Z1160 87) 95),Z2281,Z3831,(R u95 (R u87 Z1160 87) 95)⟩⟩,⟨⟨(R Z190 u66 66),(R u32 (R Z1630 u31 31) 32),(R (R Z2752 u119 119) u125 125),(R Z190 u66 66)⟩,⟨(R u27 (R u15 Z524 15) 27),(R u34 Z1916 34),(R Z3123 u128 128),(R u27 (R u15 Z524 15) 27)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R Z2116 u97 97),Z3641,(R (R (R Z827 u79 79) u96 96) u112 112)⟩,⟨(R u87 Z1218 87),(R (R Z2355 u48 48) u62 62),Z3866,(R u87 Z1218 87)⟩⟩,⟨⟨Z275,Z1779,(R Z2880 u55 55),Z275⟩,⟨Z606,(R Z1982 u55 55),Z3321,Z606⟩,⟨(R u18 Z974 18),Z2170,Z3732,(R u18 Z974 18)⟩,⟨(R u82 Z1319 82),Z2499,(R (R Z3931 u48 48) u112 112),(R u82 Z1319 82)⟩⟩,⟨⟨(R u87 Z342 87),(R u98 Z1829 98),(R (R Z2938 u59 59) u61 61),(R u87 Z342 87)⟩,⟨(R u29 Z638 29),Z2041,Z3467,(R u29 Z638 29)⟩,⟨(R u87 Z1053 87),(R (R Z2222 u111 111) u123 123),Z3789,(R u87 Z1053 87)⟩,⟨(R u32 (R u27 Z1399 27) 32),(R (R Z2642 u119 119) u123 123),(R (R Z4115 u48 48) u112 112),(R u32 (R u27 Z1399 27) 32)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R u32 (R u29 Z1501 29) 32),(R Z2696 u114 114),(R u1 Z104 1)⟩,⟨(R u65 Z452 65),Z1888,Z3071,(R u65 Z452 65)⟩,⟨(R (R u15 Z747 15) u31 31),Z2093,Z3595,(R (R u15 Z747 15) u31 31)⟩,⟨(R u95 (R u87 Z1172 87) 95),(R Z2299 u61 61),Z3840,(R u95 (R u87 Z1172 87) 95)⟩⟩,⟨⟨(R u1 Z207 1),(R u98 Z1735 98),(R (R Z2778 u50 50) u62 62),(R u1 Z207 1)⟩,⟨(R u27 (R u15 Z531 15) 27),(R u98 Z1937 98),(R (R u126 (R Z3225 u125 125) 126) u128 128),(R u27 (R u15 Z531 15) 27)⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),Z3682,(R u82 Z910 82)⟩,⟨Z1235,Z2364,Z3881,Z1235⟩⟩,⟨⟨(R Z298 u66 66),Z1790,Z2898,(R Z298 u66 66)⟩,⟨Z616,Z1988,Z3333,Z616⟩,⟨(R u82 Z998 82),(R Z2193 u59 59),Z3738,(R u82 Z998 82)⟩,⟨(R u82 Z1329 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3951,(R u82 Z1329 82)⟩⟩,⟨⟨Z400,(R u98 Z1840 98),(R (R Z2961 u123 123) u125 125),Z400⟩,⟨(R (R Z667 u79 79) u93 93),Z2053,Z3493,(R (R Z667 u79 79) u93 93)⟩,⟨(R u18 Z1077 18),Z2233,Z3803,(R u18 Z1077 18)⟩,⟨(R u27 Z1404 27),Z2647,Z4129,(R u27 Z1404 27)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u126 Z1546 126),(R (R Z2721 u55 55) u61 61),(R u65 Z127 65)⟩,⟨Z497,Z1898,(R Z3094 u59 59),Z497⟩,⟨Z777,Z2102,Z3616,Z777⟩,⟨(R u32 Z1199 32),Z2311,Z3847,(R u32 Z1199 32)⟩⟩,⟨⟨(R u65 Z227 65),Z1746,Z2783,(R u65 Z227 65)⟩,⟨(R (R Z561 u79 79) u91 91),(R u98 Z1944 98),(R (R u126 Z3229 126) u128 128),(R (R Z561 u79 79) u91 91)⟩,⟨(R u27 Z937 27),(R u98 Z2148 98),Z3704,(R u27 Z937 27)⟩,⟨(R u29 (R u27 Z1248 27) 29),(R Z2377 u112 112),Z3885,(R u29 (R u27 Z1248 27) 29)⟩⟩,⟨⟨(R u15 Z315 15),(R Z1795 u97 97),(R (R Z2907 u119 119) u128 128),(R u15 Z315 15)⟩,⟨(R u15 Z622 15),(R (R Z2008 u111 111) u119 119),Z3341,(R u15 Z622 15)⟩,⟨(R u82 Z1010 82),Z2200,Z3746,(R u82 Z1010 82)⟩,⟨(R u27 Z1344 27),(R (R Z2615 u55 55) u59 59),Z3957,(R u27 Z1344 27)⟩⟩,⟨⟨Z404,Z1854,Z2969,Z404⟩,⟨Z694,(R Z2063 u112 112),Z3505,Z694⟩,⟨(R u82 Z1107 82),Z2257,Z3809,(R u82 Z1107 82)⟩,⟨Z1440,Z2664,(R (R Z4137 u48 48) u112 112),Z1440⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
