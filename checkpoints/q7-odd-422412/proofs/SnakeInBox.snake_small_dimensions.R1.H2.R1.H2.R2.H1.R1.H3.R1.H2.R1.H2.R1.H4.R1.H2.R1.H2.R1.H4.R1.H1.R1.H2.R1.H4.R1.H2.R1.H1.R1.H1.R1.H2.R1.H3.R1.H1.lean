import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2522541 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 101717107957927) (lf 1007735) (lf 141838208024582)) (node (lf 14161191059) (lf 139100905906333) (lf 3359055) (lf 14161191059)) (node (lf 819750800968704134) (lf 1827027) (lf 113262180548666) (lf 819750800968704134)) (node (lf 106114751783085) (lf 7449731119) (lf 106114751783085) (lf 106114751783085))) (node (node (lf 1138699) (lf 12953526455) (lf 3350935) (lf 1138699)) (node (lf 12282159251) (lf 21743960136) (lf 3375473) (lf 12282159251)) (node (lf 58827831877675) (lf 1859683) (lf 1982578) (lf 58827831877675)) (node (lf 7084346957107568115856) (lf 138005018599603) (lf 7084346957107568115856) (lf 7084346957107568115856))) (node (node (lf 3154255887) (lf 1126003273486450858) (lf 3260709) (lf 3154255887)) (node (lf 10478164998020038606868) (lf 1941707) (lf 3359103) (lf 10478164998020038606868)) (node (lf 4094042157) (lf 1925227) (lf 4094042157) (lf 4094042157)) (node (lf 102816619585683) (lf 16443580601) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 927837190414786694) (lf 95509714816837451367415836) (lf 3506491) (lf 927837190414786694)) (node (lf 1417385) (lf 1712209) (lf 113260167282716) (lf 1417385)) (node (lf 11142328842320922066958) (lf 68727060930667) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 16443220149) (lf 16846250171) (lf 16443220149) (lf 16443220149)))) (node (node (node (lf 9799024774) (lf 828762948696850582) (lf 2056415) (lf 9799024774)) (node (lf 14161240211) (lf 9298023808193998979228) (lf 3318163) (lf 14161240211)) (node (lf 3825606697) (lf 1826967) (lf 138550948364346) (lf 3825606697)) (node (lf 97318524493969) (lf 111225898279995991998988336) (lf 97318524493969) (lf 97318524493969))) (node (node (lf 5033517067) (lf 864792845495992488) (lf 3547567) (lf 5033517067)) (node (lf 153935386165268) (lf 13893165191) (lf 3506545) (lf 153935386165268)) (node (lf 102816082665643) (lf 15638225063) (lf 138554572243056) (lf 102816082665643)) (node (lf 8855301943827497287824) (lf 1126034063570518194) (lf 8855301943827497287824) (lf 8855301943827497287824))) (node (node (lf 5301723147) (lf 1548349) (lf 3162411) (lf 5301723147)) (node (lf 8117414157133615939724) (lf 1941725) (lf 3506559) (lf 8117414157133615939724)) (node (lf 15906218155) (lf 109412288176133265261609002) (lf 15906218155) (lf 15906218155)) (node (lf 1089971177462849682) (lf 2056315) (lf 1089971177462849682) (lf 1089971177462849682))) (node (node (lf 97317584773263) (lf 139101174472891) (lf 3375425) (lf 97317584773263)) (node (lf 1368103) (lf 62127843434513) (lf 105564793733166) (lf 1368103)) (node (lf 96218744414351) (lf 132507057873069) (lf 96218744414351) (lf 96218744414351)) (node (lf 31339772796967) (lf 114852675792889672121417788) (lf 31339772796967) (lf 31339772796967)))) (node (node (node (lf 4764917767) (lf 35737953558581) (lf 8658067521) (lf 4764917767)) (node (lf 10470203538) (lf 1441222253865304120) (lf 3490145) (lf 10470203538)) (node (lf 12416524455) (lf 8389369941) (lf 131954281152576) (lf 12416524455)) (node (lf 132503030849681) (lf 132506990543024) (lf 132503030849681) (lf 132503030849681))) (node (node (lf 13624270987) (lf 11585104750433446281242) (lf 3391773) (lf 13624270987)) (node (lf 1946378251) (lf 1663051) (lf 3539315) (lf 1946378251)) (node (lf 102816082649227) (lf 15570878630) (lf 102816082649227) (lf 102816082649227)) (node (lf 32439284424723) (lf 1675407238955171892) (lf 32439284424723) (lf 32439284424723))) (node (node (lf 113809185431691) (lf 68723839311931) (lf 3506479) (lf 113809185431691)) (node (lf 19193348118) (lf 1695823) (lf 102264245534736) (lf 19193348118)) (node (lf 15906349229) (lf 138004481728683) (lf 15906349229) (lf 15906349229)) (node (lf 4094074901) (lf 8255332459) (lf 4094074901) (lf 4094074901))) (node (node (lf 1204243) (lf 139100906021037) (lf 3522881) (lf 1204243)) (node (lf 100617059377319) (lf 14027448465) (lf 102266795671606) (lf 100617059377319)) (node (lf 96218677297294) (lf 139104396091565) (lf 96218677297294) (lf 96218677297294)) (node (lf 65424767508503) (lf 1139548161054703836) (lf 65424767508503) (lf 65424767508503)))) (node (node (node (lf 11208417415) (lf 4362543145) (lf 3162371) (lf 11208417415)) (node (lf 188423) (lf 106115490054304) (lf 3342697) (lf 188423)) (node (lf 15637815465) (lf 1827023) (lf 131955220676686) (lf 15637815465)) (node (lf 106114751733905) (lf 111830139851395168316571698) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 10537246859) (lf 138001394393259) (lf 3473695) (lf 10537246859)) (node (lf 102814874558611) (lf 129206509461643) (lf 3375485) (lf 102814874558611)) (node (lf 1053937981860438154) (lf 1974505) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 100617462112403) (lf 16980549813) (lf 100617462112403) (lf 100617462112403))) (node (node (lf 113811198697607) (lf 68723839311925) (lf 3424567) (lf 113811198697607)) (node (lf 10805805200) (lf 999913480378728646) (lf 131951059927056) (lf 10805805200)) (node (lf 26941189316623) (lf 1126029664986939562) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443154611) (lf 16980599019) (lf 16443154611) (lf 16443154611))) (node (node (lf 3422773267) (lf 106115557073053) (lf 3342661) (lf 3422773267)) (node (lf 100617059360903) (lf 185823102918674) (lf 128655075131446) (lf 100617059360903)) (node (lf 62125695688721) (lf 7584211023) (lf 62125695688721) (lf 62125695688721)) (node (lf 11437512781245968695334) (lf 1139544861982818492) (lf 11437512781245968695334) (lf 11437512781245968695334))))) (node (node (node (node (lf 1138823) (lf 100617327796375) (lf 1007727) (lf 1138823)) (node (lf 10403111059) (lf 7084401006900703232156) (lf 3457359) (lf 10403111059)) (node (lf 1384489) (lf 1728711) (lf 1523770) (lf 1384489)) (node (lf 97318524526737) (lf 1974385) (lf 97318524526737) (lf 97318524526737))) (node (node (lf 1812062219) (lf 12416639145) (lf 3449251) (lf 1812062219)) (node (lf 12282159239) (lf 1630279) (lf 3408241) (lf 12282159239)) (node (lf 58827831894059) (lf 23757471843) (lf 2064508) (lf 58827831894059)) (node (lf 8855301943827497320616) (lf 138005018468531) (lf 8855301943827497320616) (lf 8855301943827497320616))) (node (node (lf 5301739535) (lf 1126003273486450842) (lf 3309861) (lf 5301739535)) (node (lf 121506840682651) (lf 1810641) (lf 3383707) (lf 121506840682651)) (node (lf 11879686315) (lf 59930565173291) (lf 11879686315) (lf 11879686315)) (node (lf 133603213631667) (lf 2007225) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 927837190347636870) (lf 106115557187765) (lf 3522875) (lf 927837190347636870)) (node (lf 1482921) (lf 5436465225) (lf 1277980) (lf 1482921)) (node (lf 97318524510375) (lf 62129722712109) (lf 97318524510375) (lf 97318524510375)) (node (lf 16443154581) (lf 1135045111048913082) (lf 16443154581) (lf 16443154581)))) (node (node (node (lf 1006706695) (lf 101167352037526) (lf 2048222) (lf 1006706695)) (node (lf 14161436819) (lf 1581121) (lf 3375457) (lf 14161436819)) (node (lf 3288670217) (lf 1630359) (lf 113262583201856) (lf 3288670217)) (node (lf 132503030849705) (lf 111225898279995991730552880) (lf 132503030849705) (lf 132503030849705))) (node (node (lf 9597722763) (lf 1531963) (lf 3383707) (lf 9597722763)) (node (lf 153935386165256) (lf 1630343) (lf 3539313) (lf 153935386165256)) (node (lf 129204361732267) (lf 15637995687) (lf 129204361732267) (lf 129204361732267)) (node (lf 1466419) (lf 1126034063570387122) (lf 1466419) (lf 1466419))) (node (node (lf 3154239495) (lf 35738222026805) (lf 3359023) (lf 3154239495)) (node (lf 8117414155484147122316) (lf 1810573) (lf 3539327) (lf 8117414155484147122316)) (node (lf 12685025453) (lf 109412288176133265261412394) (lf 12685025453) (lf 12685025453)) (node (lf 1089973376486105234) (lf 8389615731) (lf 1089973376486105234) (lf 1089973376486105234))) (node (node (lf 114910844690577) (lf 103916399665309) (lf 3408193) (lf 114910844690577)) (node (lf 30239724216359) (lf 7583965257) (lf 1425454) (lf 30239724216359)) (node (lf 96768768688294) (lf 16980484331) (lf 96768768688294) (lf 96768768688294)) (node (lf 65424767508531) (lf 139105067245757) (lf 65424767508531) (lf 65424767508531)))) (node (node (node (lf 10134610055) (lf 35737953558569) (lf 1056881) (lf 10134610055)) (node (lf 12080816274) (lf 1441222253865304112) (lf 3514795) (lf 12080816274)) (node (lf 15637749927) (lf 8389369885) (lf 138551351017536) (lf 15637749927)) (node (lf 106114751766673) (lf 132506722107568) (lf 106114751766673) (lf 106114751766673))) (node (node (lf 11476885643) (lf 11585104750433446215706) (lf 3359007) (lf 11476885643)) (node (lf 3959660571) (lf 181424653688842) (lf 3178869) (lf 3959660571)) (node (lf 129205167055019) (lf 15168225446) (lf 129205167055019) (lf 129205167055019)) (node (lf 63225878470707) (lf 16980549875) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 113809185431687) (lf 68723570860085) (lf 3522863) (lf 113809185431687)) (node (lf 19193348110) (lf 12322920481182758551566) (lf 105562780467216) (lf 19193348110)) (node (lf 15906218125) (lf 1126029664987136202) (lf 15906218125) (lf 15906218125)) (node (lf 12416622771) (lf 8255332411) (lf 12416622771) (lf 12416622771))) (node (node (lf 1812111379) (lf 139100906021021) (lf 3547567) (lf 1812111379)) (node (lf 11745435815) (lf 132505178595473) (lf 105565330604086) (lf 11745435815)) (node (lf 1450033) (lf 16175177901) (lf 1450033) (lf 1450033)) (node (lf 30239992635415) (lf 1139548161054703804) (lf 30239992635415) (lf 30239992635415)))) (node (node (node (lf 13355901063) (lf 106115288719541) (lf 3187075) (lf 13355901063)) (node (lf 450583) (lf 106115489988768) (lf 3359083) (lf 450583)) (node (lf 12416524425) (lf 23623368796) (lf 138552290541646) (lf 12416524425)) (node (lf 132504104607913) (lf 138005152948451) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 10537279629) (lf 102816351084699) (lf 3490079) (lf 10537279629)) (node (lf 102814874558603) (lf 128656686538890) (lf 3391869) (lf 102814874558603)) (node (lf 1053944578930204810) (lf 16175145129) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 133602945179827) (lf 138554908754100) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 783705509597364358) (lf 35738221912093) (lf 3522871) (lf 783705509597364358)) (node (lf 12886220956) (lf 999913480378728590) (lf 138548129792016) (lf 12886220956)) (node (lf 11142328842871013457958) (lf 9224435015574619766954) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 12685090997) (lf 16980598971) (lf 12685090997) (lf 12685090997))) (node (node (lf 10134659219) (lf 139101174472877) (lf 3342663) (lf 10134659219)) (node (lf 12282355879) (lf 16309182611) (lf 131953610063926) (lf 12282355879)) (node (lf 62126769446957) (lf 7584210991) (lf 62126769446957) (lf 62126769446957)) (node (lf 11437512781245968695318) (lf 1056891) (lf 11437512781245968695318) (lf 11437512781245968695318))))) (node (node (node (node (lf 1204359) (lf 101167352135846) (lf 974959) (lf 1204359)) (node (lf 12013723795) (lf 9298023808194401697964) (lf 3539279) (lf 12013723795)) (node (lf 3288670247) (lf 1728663) (lf 128655343566906) (lf 3288670247)) (node (lf 132503030849709) (lf 111225898279995991999184976) (lf 132503030849709) (lf 132503030849709))) (node (node (lf 2885902347) (lf 12953526453) (lf 3482023) (lf 2885902347)) (node (lf 100065692762246) (lf 179225227747334) (lf 3457393) (lf 100065692762246)) (node (lf 58827831861259) (lf 16309379299) (lf 131957099724906) (lf 58827831861259)) (node (lf 8855234388183685070992) (lf 133605898215603) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 43433863553039) (lf 1126003273486385306) (lf 3326245) (lf 43433863553039)) (node (lf 121508719763613) (lf 1941713) (lf 3408255) (lf 121508719763613)) (node (lf 12684992683) (lf 67627280851019) (lf 12684992683) (lf 12684992683)) (node (lf 133603213598867) (lf 1908921) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 1187857) (lf 106115557187757) (lf 3277117) (lf 1187857)) (node (lf 1482925) (lf 7583965263) (lf 131951865233436) (lf 1482925)) (node (lf 97318524510351) (lf 139104396091627) (lf 97318524510351) (lf 97318524510351)) (node (lf 9002857885867424759956) (lf 2072701) (lf 9002857885867424759956) (lf 9002857885867424759956)))) (node (node (node (lf 2617368583) (lf 100617260679318) (lf 8658067569) (lf 2617368583)) (node (lf 7748434236364146507923) (lf 35738222010417) (lf 3408225) (lf 7748434236364146507923)) (node (lf 7046897705) (lf 122059885166742) (lf 1572928) (lf 7046897705)) (node (lf 106114751783057) (lf 132506990739664) (lf 106114751783057) (lf 106114751783057))) (node (node (lf 10403045515) (lf 33539064487963) (lf 3522833) (lf 10403045515)) (node (lf 1269787) (lf 7047028807) (lf 3391859) (lf 1269787)) (node (lf 102815948431499) (lf 15571108038) (lf 102815948431499) (lf 102815948431499)) (node (lf 32439284441139) (lf 1099011914909499570) (lf 32439284441139) (lf 32439284441139))) (node (node (lf 5301723143) (lf 35738222026797) (lf 3408175) (lf 5301723143)) (node (lf 8117414157133615890572) (lf 1941645) (lf 95667175669776) (lf 8117414157133615890572)) (node (lf 11879686285) (lf 138004616012003) (lf 11879686285) (lf 11879686285)) (node (lf 1482805) (lf 8389615723) (lf 1482805) (lf 1482805))) (node (node (lf 6493974569610265067656) (lf 139100906021045) (lf 3473729) (lf 6493974569610265067656)) (node (lf 30239724199943) (lf 7583965201) (lf 128654538260526) (lf 30239724199943)) (node (lf 96768768688270) (lf 139104127639725) (lf 96768768688270) (lf 96768768688270)) (node (lf 31339772698647) (lf 139104664527037) (lf 31339772698647) (lf 31339772698647)))) (node (node (node (lf 11208351879) (lf 4362543159) (lf 8657969217) (lf 11208351879)) (node (lf 1237015) (lf 1441222253865271344) (lf 3539297) (lf 1237015)) (node (lf 12416589993) (lf 16980353181) (lf 1687630) (lf 12416589993)) (node (lf 132504104607917) (lf 1990771) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 13624369291) (lf 11585104749883086422042) (lf 3408159) (lf 13624369291)) (node (lf 3959644179) (lf 181426532737034) (lf 3342709) (lf 3959644179)) (node (lf 129204361715851) (lf 1908841) (lf 129204361715851) (lf 129204361715851)) (node (lf 11289920815357093109778) (lf 16443662517) (lf 11289920815357093109778) (lf 11289920815357093109778))) (node (node (lf 113811198713999) (lf 68723570860077) (lf 3309875) (lf 113811198713999)) (node (lf 19193315342) (lf 12322920481182758518798) (lf 113259361976336) (lf 19193315342)) (node (lf 8707709976289488486540) (lf 1126029664987136170) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12685058227) (lf 8255266875) (lf 12685058227) (lf 12685058227))) (node (node (lf 1812127763) (lf 106115557138589) (lf 3178821) (lf 1812127763)) (node (lf 100616656707719) (lf 16174948497) (lf 113261912113206) (lf 100616656707719)) (node (lf 35737416622097) (lf 16980484269) (lf 35737416622097) (lf 35737416622097)) (node (lf 65424633258023) (lf 1139548161054572732) (lf 65424633258023) (lf 65424633258023)))) (node (node (node (lf 13356032135) (lf 12416639157) (lf 3293443) (lf 13356032135)) (node (lf 3691175955) (lf 106115221553312) (lf 3391851) (lf 3691175955)) (node (lf 8560118009301034123400) (lf 193522637176912) (lf 1917034) (lf 8560118009301034123400)) (node (lf 132503030800529) (lf 138005152948403) (lf 132503030800529) (lf 132503030800529))) (node (node (lf 11611119757) (lf 138001260044443) (lf 3522847) (lf 11611119757)) (node (lf 85772310036618) (lf 1712331) (lf 3416479) (lf 85772310036618)) (node (lf 1417261) (lf 1908905) (lf 1417261) (lf 1417261)) (node (lf 102816485367955) (lf 7986896951) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 927820697673220230) (lf 68723839311917) (lf 3359035) (lf 927820697673220230)) (node (lf 12886220944) (lf 999913480378695822) (lf 102265050841116) (lf 12886220944)) (node (lf 11142328842871013457934) (lf 1126029114627145898) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12416622741) (lf 16846315755) (lf 12416622741) (lf 12416622741))) (node (node (lf 10403094675) (lf 139101174472861) (lf 3162443) (lf 10403094675)) (node (lf 11745419399) (lf 16242073746) (lf 138550679928886) (lf 11745419399)) (node (lf 62126769446953) (lf 7449960527) (lf 62126769446953) (lf 62126769446953)) (node (lf 11437512781245968597014) (lf 1056887) (lf 11437512781245968597014) (lf 11437512781245968597014))))) (node (node (node (node (lf 1204363) (lf 101167352135830) (lf 1720445434587955310) (lf 1204363)) (node (lf 12013756563) (lf 9298010295745849426076) (lf 3162451) (lf 12013756563)) (node (lf 3825541159) (lf 1827015) (lf 131953878499386) (lf 3825541159)) (node (lf 106114751783081) (lf 111225898279995991999184944) (lf 106114751783081) (lf 106114751783081))) (node (node (lf 5033385995) (lf 12953526441) (lf 3514795) (lf 5033385995)) (node (lf 3825393673) (lf 1695943) (lf 3482023) (lf 3825393673)) (node (lf 10994736881380184383498) (lf 16242262243) (lf 138554169589866) (lf 10994736881380184383498)) (node (lf 8855301943827497320592) (lf 1126034063570518226) (lf 8855301943827497320592) (lf 8855301943827497320592))) (node (node (lf 3154239499) (lf 1126002723126591642) (lf 3162407) (lf 3154239499)) (node (lf 6936696433977169445004) (lf 1712269) (lf 3473791) (lf 6936696433977169445004)) (node (lf 11611234445) (lf 109412288176133265261609034) (lf 11611234445) (lf 11611234445)) (node (lf 837769598330101906) (lf 16376463544) (lf 837769598330101906) (lf 837769598330101906))) (node (node (lf 10035389090457605750792) (lf 106115557187741) (lf 3350935) (lf 10035389090457605750792)) (node (lf 12081004712) (lf 5436465169) (lf 138548935098396) (lf 12081004712)) (node (lf 97318524477583) (lf 16175177963) (lf 97318524477583) (lf 97318524477583)) (node (lf 1499191) (lf 114852675792889672658288700) (lf 1499191) (lf 1499191)))) (node (node (node (lf 2617434119) (lf 1515577) (lf 1056893) (lf 2617434119)) (node (lf 1220629) (lf 11806492703664571351088) (lf 3473761) (lf 1220629)) (node (lf 11879653543) (lf 1810525) (lf 128655746220096) (lf 11879653543)) (node (lf 132504104607919) (lf 132506990739632) (lf 132504104607919) (lf 132504104607919))) (node (node (lf 11476787339) (lf 11585104750433446281258) (lf 3375385) (lf 11476787339)) (node (lf 1946378259) (lf 7047094345) (lf 3473779) (lf 1946378259)) (node (lf 129205167038635) (lf 15571108006) (lf 129205167038635) (lf 129205167038635)) (node (lf 63225610018867) (lf 2007157) (lf 63225610018867) (lf 63225610018867))) (node (node (lf 5301985295) (lf 35738222026781) (lf 3457327) (lf 5301985295)) (node (lf 1812127759) (lf 1062970472298791052) (lf 100065222246416) (lf 1812127759)) (node (lf 15906250925) (lf 138004481728715) (lf 15906250925) (lf 15906250925)) (node (lf 4094107701) (lf 8389615675) (lf 4094107701) (lf 4094107701))) (node (node (lf 7674638256168252833928) (lf 103916399599773) (lf 3506497) (lf 7674638256168252833928)) (node (lf 1324083581899038726) (lf 16174948559) (lf 131953073193006) (lf 1324083581899038726)) (node (lf 96768768655502) (lf 16980517101) (lf 96768768655502) (lf 96768768655502)) (node (lf 65424767508519) (lf 139104127525053) (lf 65424767508519) (lf 65424767508519)))) (node (node (node (lf 13355835527) (lf 4362543157) (lf 1056833) (lf 13355835527)) (node (lf 188435) (lf 106115490054320) (lf 3309923) (lf 188435)) (node (lf 11879653513) (lf 16913244316) (lf 128656685744206) (lf 11879653513)) (node (lf 132503030833297) (lf 111830139851395719213367346) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 9731940491) (lf 103916399648939) (lf 3440927) (lf 9731940491)) (node (lf 3959644171) (lf 15772278987) (lf 3187075) (lf 3959644171)) (node (lf 129205167022219) (lf 197919140020264) (lf 129205167022219) (lf 129205167022219)) (node (lf 102816619602099) (lf 139104664576181) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 113811198697611) (lf 68723570860061) (lf 3359031) (lf 113811198697611)) (node (lf 106113677893777) (lf 12322920480632667160590) (lf 1179664) (lf 106113677893777)) (node (lf 1433647) (lf 1062978719843958954) (lf 1433647) (lf 1433647)) (node (lf 12148170901) (lf 16980599027) (lf 12148170901) (lf 12148170901))) (node (node (lf 5570224147) (lf 139101174472885) (lf 3293509) (lf 5570224147)) (node (lf 12282306727) (lf 131955422773392) (lf 1490998) (lf 12282306727)) (node (lf 62126769446959) (lf 7584211051) (lf 62126769446959) (lf 62126769446959)) (node (lf 11437233557518980268054) (lf 1139548160517701820) (lf 11437233557518980268054) (lf 11437233557518980268054)))) (node (node (node (lf 11275411590) (lf 106115288719529) (lf 3326211) (lf 11275411590)) (node (lf 3691175943) (lf 869298094524989600) (lf 3285391) (lf 3691175943)) (node (lf 1400875) (lf 23623368784) (lf 1966192) (lf 1400875)) (node (lf 132504104607889) (lf 134706483716275) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 1171471) (lf 846779546229620890) (lf 3178789) (lf 1171471)) (node (lf 1286173) (lf 1810635) (lf 3506557) (lf 1286173)) (node (lf 4094009387) (lf 16175145129) (lf 4094009387) (lf 4094009387)) (node (lf 133603213615283) (lf 2007273) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 927837190414786698) (lf 68723839311901) (lf 3391803) (lf 927837190414786698)) (node (lf 160532187676712) (lf 999912930287337614) (lf 105563585773596) (lf 160532187676712)) (node (lf 11142328842871013425166) (lf 1941613) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16443187381) (lf 16846315707) (lf 16443187381) (lf 16443187381))) (node (node (lf 12013707411) (lf 139100905971869) (lf 3342667) (lf 12013707411)) (node (lf 12282290311) (lf 7852433491) (lf 105565599039546) (lf 12282290311)) (node (lf 62126769446929) (lf 7449960495) (lf 62126769446929) (lf 62126769446929)) (node (lf 11437512780695877238806) (lf 1056879) (lf 11437512780695877238806) (lf 11437512780695877238806))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a60bc817f09d1 0x13a4266817709a5 0x10ce2618432899b 0x130c23444e988d2) (w 0x14b6017805a8a57 0x11ba238c42908e1 0x14be21d8295084e 0x122a298c4c30895)) (q (w 0x14d606a85338866 0x14de21584c1080d 0x101c24584c30981 0x117229dc31f0a73) (w 0x14ac225445d8986 0x14f615e82dc8897 0x5c229fc4290879 0x5dc14a45418266))) (q (q (w 0x132626484068a87 0x10f420384290995 0x113c2538438887b 0x151e04a82068a8b) (w 0x140a2a4c2ed063d 0x14f416f454b87aa 0x1536091815c8a7b 0xa3a2a7c1c50011)) (q (w 0x6141c7428f84a2 0x15461af83610a3e 0x3522a9c54501a5 0x5241f945558136) (w 0x11742344557828a 0x103c1288291045e 0x156e1b2838c8ab3 0xcba2aec339071d)))) (q (q (q (w 0x13a406a455f81f6 0x12f424645618526 0x124c24845638976 0x120a2b3c46f0acb) (w 0x108c22c4483894e 0x1166299831c8847 0x129e25d84bd08d5 0x14322b4c4bd08bd)) (q (w 0x2ec004456b882e 0x15be281856d8172 0x5aa2b8c2a705b1 0x1094227457381f6) (w 0x15d6236815f089f 0x115e23484c308ad 0x108c21b457783fa 0x10de21484528847))) (q (q (w 0x832229c1810535 0x12f425d457981f6 0x10ee213843a8977 0x109e21384910639) (w 0x11122bdc18101cd 0x5c2210c0df0842 0x61c2bd4445805a 0xa5c0a182408af7)) (q (w 0xcc120457d84ca 0x159c149457f8486 0xf8409983588acf 0x160e0c782968b03) (w 0xa4a2c2c32506a9 0x130c24045878aea 0x16a2c4c48b0903 0x162e16e82d90062))))) (q (q (q (q (w 0x5c22a5c54b0a39 0x93c273458d81f6 0x14ac26044e784a2 0x352260c4070526) (w 0x1114122452b8a5e 0x352222c4090262 0x32a297c15f0a8a 0x72a2c7c3150502)) (q (w 0x3522c8c1d9073a 0x6dc120443d887a 0x1094252459384c6 0x14941bf84ee8b2b) (w 0xdec1bb84ec8b2f 0xd6419344ed8b2e 0x5441ac4035806a 0x130c24d4597828a))) (q (q (w 0x15d62ba82948987 0x421f84b70831 0x12f4256459981be 0x166e0918160895b) (w 0x16760ae844b0525 0x106620d84190001 0x106e215849b0691 0x4ea215c4bb0945)) (q (w 0x12f4226449b8286 0x10a4231444d88be 0x117e1b283548853 0x1096252842508d9) (w 0x7ea231c36507e1 0x52c0b644a388ae 0x12f424e44a5828a 0x167e214822e893b)))) (q (q (q (w 0x11f2243c4b7090d 0xa841598475096e 0x11d613483f48567 0x5dc277817509b1) (w 0xd841f4447d82ae 0x1686153830c89df 0xb7a2d1c3610711 0x95c26f42df854e)) (q (w 0x16960a5828289bf 0x69a2d3c2a90619 0x16620d3c1a901c2 0x8320d4c1ad0362) (w 0x70c12341b18386 0x16ae13282448b53 0x16b620784170a25 0x12a22b3c5670635))) (q (q (w 0x14cc18d44938926 0x14e629c831a8b5f 0x108e0fd842301a9 0xd1a2d8c19b071d) (w 0xd1e1e6837706c2 0xe322d9c3390725 0xdcc1c745b58592 0xaf416283568b6f)) (q (w 0x16e61ee82fc86af 0x16ee0ec81e10481 0x34c299c533063d 0x16fe05980d08b7b) (w 0xfc22e0c3df0815 0xc642d045c387ae 0xb7400a858a8b43 0x124624984908b8b)))))) (q (q (q (q (q (w 0xe12249c53301a1 0x131420345c785ca 0x17261898538898b 0xfa223cc4790541) (w 0x10a426545cb894e 0x173e20382350b9b 0x132c22dc47308b5 0xe222e8c40703f6)) (q (w 0x45410545d385ca 0xcf407b832e8bab 0xed40dd83a88baf 0x176e1ee840a8bb3) (w 0x170a2eec2210415 0x6ec1d545df8766 0x11dc15045e1876a 0x8c42e684068543))) (q (q (w 0x173619c838c88ef 0xa522f1c04301a5 0x6410245e5842a 0xc642b845e7840e) (w 0x16161ee85848ae3 0x163a2f4c417063d 0xc642d3458f807a 0x152620985488b4f)) (q (w 0x22b3c4170acd 0x107c000441d883a 0x107e21f80de8003 0x37a21fc44101bd) (w 0x132c20340df8886 0x101e26384068883 0x10b2218c4bd0861 0x12dc223442d88e6)))) (q (q (q (w 0x111e25b84488887 0x107221fc49f087d 0x1224150441d8912 0x623380008543) (w 0x1562147c411051d 0xcc01a4449879e 0x119e0198138806b 0xe22239c53708d1)) (q (w 0x107422a4489884a 0x127e13c829a88ab 0xa4a25bc5cb0525 0x11cc14a44898912) (w 0x12f619c85b488e7 0xe4c1af8173096d 0x34225bc339071a 0xa6a263c4c90876))) (q (q (w 0xa42265c1730492 0x89c073455988e2 0x222f5c2250b97 0x52c0d245ed802a) (w 0xe3a2f7c29d0532 0x10941c545f186d2 0x7841fb45f3852a 0x32403e80928beb)) (q (w 0xafc1a9407d819a 0x17e619283528bef 0x82a2fdc3b70751 0x108424c45fd81ee) (w 0xf9c2b1831a8933 0x17fe13482448ac7 0x7222fcc2bf0bf1 0x1806123824503aa))))) (q (q (q (q (w 0xcb2301c0bb0489 0x1302302c3350546 0x4bc122460784a2 0x812305c2650c13) (w 0xebc1e3460d8386 0x12ec14883e7041e 0xc7424a848d08e2 0x12de19c84b705c2)) (q (w 0x402307c221052d 0xdbc1f8401d803a 0xcbc00e832c87e3 0x18461b3838c803b) (w 0x82a309c2510521 0x94414946158656 0xee410e83c68c2f 0xdb413883f68c33))) (q (q (w 0x91404381c88c37 0x704106461d8482 0x9ac0db82428c3f 0x6860a181a08c43) (w 0x102a30ac6150619 0xca4105462387c2 0x189e1ec840a8c4b 0x1892314c30b0415)) (q (w 0xc141034625878a 0x18ae0e18242860b 0xcb2316c265052d 0x214121462f854e) (w 0x18ce13b80e68c63 0x2b4069463584f6 0x18e606b82988c6f 0x102a31dc2210531)))) (q (q (q (w 0xb041c6463d87ae 0xbbc19c85710c7f 0xb6615b82d88c83 0xc7a2d8c33b0b61) (w 0x19161c286438922 0x22604480830b41 0xbb42a484910715 0x153e2a782428c8f)) (q (w 0xfca324c3b907e9 0x26c211464b8592 0x193619c832c8847 0xf1a327c173052d) (w 0x7841e346518776 0x195608f83488ca7 0x49a32bc3190815 0x159a093c41f088e))) (q (q (w 0x91a223c25f0626 0xddc2d146598266 0x13be1e684ee8b47 0x572212c4250b45) (w 0x2dc000465b8896 0x85c148465d816a 0x754123465f8496 0xce43084661848a)) (q (w 0x198e09982448c23 0xfd2332c18502d9 0x126c0b8466783aa 0x3cc197449b82de) (w 0xd7416083548cd3 0xd562c482d28583 0x127a303c3cf0c0d 0x144004449f8326))))))) (q (q (q (q (q (q (w 0x19b6079816a8cd7 0x19be12280870481 0x14e154805305b9 0xa22154c1d90391) (w 0xa52144c14b03aa 0x21400445778aee 0x19ce09f85988ce3 0x10960bf84250c2d)) (q (w 0xe3a33ac0fb0415 0x8542bb46778292 0xccc08981008aef 0x11341174679865a) (w 0x19ee1538332889b 0xc3233cc2a70cf1 0x192c1fa467d85fa 0x19fe21b815a8c97))) (q (q (w 0x1792340c1b303f1 0xa9c29e45e582ee 0x112e225815a8d07 0xcca342c2a70661) (w 0xcba00bc015002e 0x94c11746878672 0xdd41fb41ad835a 0xd6c11b81c684a7)) (q (w 0x170c1f982bf03aa 0xea41d3808b06d6 0x10426a42378766 0xb94322435b809e) (w 0x13c21e43758826 0xb941aa831e8753 0x2cc27043558826 0xde41ba45c38a02)))) (q (q (q (w 0x141c05984e486eb 0xe9c18085da8c8b 0x1a2e17282d28d13 0x171a346c1770a15) (w 0x167c22045c78826 0x1a3e027850a8b3f 0x17b2348c13502e1 0x17b60b6816b005a)) (q (w 0x91411f83df0391 0x91433785ec8d27 0xe4a34bc1290d2b 0x90a34cc38f058a) (w 0x9020a2c247028a 0x4440b5469b83b6 0x74c34d469d822a 0xb9c17685188d37))) (q (q (w 0xe3e1b2838e8d3f 0x832350c18301cd 0xc5c16746a381f2 0x138c18985228d4b) (w 0x19f61ef867c8d4f 0x1a4a09cc3e10271 0x192a354c23f010a 0x89c14e46ab83be)) (q (w 0x98c11282988d5b 0xf6c35582988d5f 0xc9c19746ab84c6 0x5ba358c3e107be) (w 0x1ace33880130032 0x90a35ac37b0715 0x7640f085bb0066 0x53c0b545bb8812))))) (q (q (q (q (w 0xb9418e46b78292 0x5bc017813a8d73 0x1aee13482968277 0x118e1b285f508c5) (w 0x15722fac2c307ed 0x9b41f946bd8296 0xfca35fc3db0772 0x76c1e346c186ca)) (q (w 0xfd2361c3b907f2 0x8c11946c584fe 0xf54298845d02ba 0xcba011c12306fe) (w 0x155c2c24233867a 0x1b1e110862c8b0b 0x1b2618a828107f1 0xa5a365c1d90409))) (q (q (w 0x5aa366c18104f6 0x2140e5402f805e 0x5ba367c20b040a 0xf74344402f805e) (w 0x1b4619f86988d13 0x39a369c0f301cd 0x1b5e0cd86d5832a 0x79236cc04f09e9)) (q (w 0xf9c04781ab075e 0x15a425d80c10462 0x23e1e782570862 0x182a060c37f0a99) (w 0xc6416f443187c2 0x15361ed840a85bf 0x186a305c4110c2d 0x10342d1461787b2)))) (q (q (q (w 0x171e1bc85c68b47 0x6b2029c31900a5 0xf5c11b41ad879e 0x13be20684ee846f) (w 0x1a8a231c3d908c5 0xde4345461b8146 0x19f6204867c8d17 0xa42351c4130d71)) (q (w 0xde41aa46b9882e 0x109620a842486ab 0x17e236dc3190d05 0xc03045f987ba) (w 0xf6c2ff405f80be 0x179620a85e480c3 0x12da2ffc4110c0d 0xb9c26d44b7882e))) (q (q (w 0x86c14b46078a36 0x1b7e009820a8dbb 0x784370c339078d 0x1b9607d82048dc7) (w 0xcda373c351064d 0x6e410243378932 0xf1c0ec82068933 0x1bae10d86748dd3)) (q (w 0xe322fdc3d70bf5 0x4cc34a42cd859a 0x1bbe04180bc8ddb 0xe4a378c12b02d5) (w 0x98c07346f3867e 0x65436346f584ca 0x8fc09c82428d8f 0x90a09cc0070106)))))) (q (q (q (q (q (w 0x98c072859308ce 0x1be61ef82408def 0x39a37dc1490481 0x60431646fd836e) (w 0x10fe21f84648dff 0x89c232c187052d 0xb6e18c82da8e03 0x168a381c0f70df9)) (q (w 0x1bf2215c4ef0856 0x1c16123824504de 0x1c1e0c981990df9 0x1be2384c0a30415) (w 0x28410346f98386 0x3d437e82068e17 0xf6c1f940f58032 0x1c3e18583328e1b))) (q (q (w 0xeea36fc0150dbd 0x1292388c1c3036e 0x5c2389c247005a 0x1c4c120471581f2) (w 0x1c5e0a5802e8e27 0x82a38cc1c10e15 0x1942381c2070e06 0xcf4328471b867e)) (q (w 0x89c1e3471d844e 0x1c860d981fa8e3f 0xf1c38f822501cd 0x1c8e11180e68e3f) (w 0x9b41214725843a 0xc6428a472787b6 0x1cae05984e28e53 0xf6422f472d81a6)))) (q (q (q (w 0x1cbe1ed824088bf 0x1b5a00ec3390039 0x1cc614b86e10772 0x1cc2399c27b01cd) (w 0xfb42d847358c6a 0x1cd4398833f078e 0x1cc61d983c687db 0x89c112837101cd)) (q (w 0x9a4397473587da 0x1cde134870c8e5f 0x14121f6c5eb07d9 0x157239cc3d307a2) (w 0xfb639a83ed032a 0x14d233fc67f0881 0xa4a39ac6a3009e 0x854148473b82ee))) (q (q (w 0x1cfe07a820a8e7b 0x223a0c2210409 0x78407285bb0272 0x77c10282070032) (w 0xc2410341df83b2 0xe04027852e8b77 0x11e023841c8e87 0x11f623e84cd0a21)) (q (w 0x13361c0837f0a2d 0xa6a3a2c1150345 0x8040b54747831a 0x128c2f247498482) (w 0x64c14d44a3842a 0x1d3607d86b68e97 0x11e2150c3110541 0x11340ad44798622))))) (q (q (q (q (w 0x1d3e1ca86ce889b 0xc7a191c4970645 0x3c077449785d6 0xc4417282b28ea3) (w 0xc4609887128567 0x13bc2d184970565 0x11bc25d85950aca 0xace149846b08da)) (q (w 0xa96000847b0549 0x1062224c1ab0891 0x3cc119447b816e 0x5ba24bc3250467) (w 0x4ec3364713807e 0x106604f84188277 0x8c423085650635 0xf3c12b80b30626))) (q (q (w 0xcec1c740b3881e 0xc4e17f83b084af 0xfd21d8c443083d 0x8c2230c3d70766) (w 0x8ba3a9c29103d6 0x14c422e815b03ea 0x7ac0f7844c88bb 0xf3c22e8469051e)) (q (w 0xb241c841eb84a2 0x58406781fe889b 0x11ee05a847a88bb 0x3b40758755883e) (w 0x8bc0d6845d04aa 0x10a422d84370b9e 0x106222ec3cf0882 0x48c2cf409d813a)))) (q (q (q (w 0xc4c1cc441986fe 0xc9411b4313872e 0x11e0258046846f 0x5722cfc3650721) (w 0x53c1ac47578a8a 0xacc1a547598286 0xf3c09183610046 0x5dc14984690986)) (q (w 0xe42011c41704a2 0xd2e17a82b386e6 0x1aca20bc123045d 0x1ace33a8205005e) (w 0x6ec2fd475b81f6 0x5dc2ff45fb864a 0x3c436745ff86f6 0x3a404a820a8ebb))) (q (q (w 0x14723b0c0d50ebf 0xf2c2904763879a 0x6d622a81b48797 0x180a22ac535063d) (w 0xa8c19845358262 0x3542a281608c07 0x5440a482448ecb 0x1da60b784ea8ecf)) (q (w 0x5cc01f80e902b2 0x1e603c81b482b3 0x9820dac04109ad 0x97c2704261887e) (w 0x1dae108841e887f 0xea235ec1510d79 0xddc28f43a98702 0x1b841cf832e8edb)))))))) (q (q (q (q (q (q (q (w 0xdf41bb85188edf 0x1dce0cd86d08ee3 0x1a7c26a82e509b1 0x18b40a185aa89ab) (w 0xf2c29144d98812 0x18b619c876e8b57 0xcc22bfc4090afd 0xb9c28a469f867a)) (q (w 0x6741c9476f863e 0x3a43014775867e 0x1c4638886e08c07 0x5ba3bbc04f01a9) (w 0x13023bcc18901e2 0x674073477b82ee 0x9c437d419d832e 0x77c38646fb8812))) (q (q (w 0x9c430441df84da 0x1142ce46098812 0xdec28c417582ea 0x5dc2e9470d8702) (w 0x124624886a28ba7 0x5dc347477d8ba6 0x1d9e20487668eff 0x18da3c0c02d0179)) (q (w 0x41c13046378a7e 0xad23c1c1cf027e 0xe042e9868b068a 0x6ac2a385be868b) (w 0xf3c29145478b5e 0x174e07b86ce8b5f 0xa54074820f0415 0xf44290468b82be)))) (q (q (q (w 0x4b412243d18a3a 0x188620486208f0b 0x1e1e00180050179 0x1e2607386fd0e4d) (w 0x1e16204826f0f09 0x94a0aac24902a9 0x94e1408409062a 0x10cc2b484690ea5)) (q (w 0x10543bd4281886a 0xef40d984768ea7 0x1dee3b1852288ef 0x1e2e28b83610a31) (w 0xf1a3c6c3b50dc1 0xdbc2e6478f876a 0x1e4e0a180e68f23 0x13c39647958232))) (q (q (w 0x18d23cbc5030a2a 0x9dc3254799867a 0xf3e1e785048f37 0x1e760ca86bd052d) (w 0xf361ea83cd0a11 0x1e7e209840f0a51 0x1e8628381230a49 0x6923d1c4ab0b45)) (q (w 0x14023d2c0e301ca 0x13c2e147a7809e 0x11de1e984768b87 0x1d2a2d7c5af0a05) (w 0x151c059474b84ca 0x2ce28184e30a46 0x151e28183d30a41 0x3dc19e87310d9d))))) (q (q (q (q (w 0x15fc37782068d9f 0xa6406c87070486 0x3623d4c409052e 0x1eae14c8297033e) (w 0x39c1dcc3b90c95 0x3640c981990f5b 0x8842048299052e 0x9dc36786348f5f)) (q (w 0x18d611087af04d2 0x57a367c3ed0e19 0x1d8621b853f0ec2 0x94c0ab83ed0349) (w 0x9f414b829901ae 0x66c26a831e84a7 0xd6c3b0849504a6 0xa6414b80d702e6))) (q (q (w 0x1b3c31a827d0442 0x1e5a129c3190a1a 0x125429f86358632 0x1ca41c087608d9f) (w 0x125418c817306b6 0x1ca417384d68f5f 0x35c3d787b1863e 0x1ebe11082970532)) (q (w 0x141c073808f09c9 0x1a8c21a85290c8a 0x23e35386350e52 0x23a059c6a70165) (w 0x1eac06c81930d9e 0x88414c82970f5e 0x135c2a4851e811f 0xd6c386876089cb)))) (q (q (q (w 0x66c27284950632 0x87c14b81730332 0x1a9c18d408f811e 0x8843d8829901ae) (w 0xa6406b87a88c6b 0x18de31b86208c8b 0x2ec07487090011 0x15f426c815f0382)) (q (w 0x18dc36a81a50e1a 0x1024322835b01b2 0x5cc14c843702ae 0x12541108319052e) (w 0x194231ac08f0c6a 0xa5c08781190c1a 0x23c31a80e3043e 0x16ee0ea85ba811f))) (q (q (w 0x39c04782790165 0x23c37a808f0b76 0x66c37940b38442 0x66406b86ac8337) (w 0x1394170819a8b77 0xb0428e419b863e 0x140c117811f0246 0xf1c328839f0b5e)) (q (w 0x82c10381130356 0x92420480d5012a 0xd6c133821f01c6 0x125429f84290b76) (w 0x2cc2dd808f0336 0x66406b829c8337 0x66e18c819a853b 0x147c39a80950e05)))))) (q (q (q (q (q (w 0x87c28a86a70ee6 0x384071819b050e 0x23e18c808f0166 0x1432059c78b0a35) (w 0x31a047c253011e 0x64c14f40c78126 0xf341e7419b81ae 0xa7e13a80e684a7)) (q (w 0x135422a43cf84f2 0x9f431c445586b6 0xf34129852684fb 0xf3607185d284a7) (w 0x139606a85c301a1 0x9e414b814d0195 0xa2c047840a8b87 0x66e13c819a8ba7))) (q (q (w 0xeb2182c3a30609 0x193a1d1c3c70652 0xd6c06c852f04f2 0xcb21d6c1570bde) (w 0xe6c185860d877e 0xc1410387410746 0xe8e101870e8737 0xe841ce83c70c2a)) (q (w 0xa2c04783050736 0xa62182c2210ba6 0x66e0cd80d7053e 0x127a14fc0ad0195) (w 0x28c004439b81ae 0x1d0c28a439d8142 0x19440f0860f02e6 0xe8611083390dc2)))) (q (q (q (w 0x69406c82750db9 0x147a13ac0e50bde 0x127e35385150e6a 0x66c1d6827501cd) (w 0x55c1d0870d093e 0xe860748221060a 0x39c04982c30b85 0xb42f7827501b2)) (q (w 0xae42b882df00a2 0x1c2c1d086410012 0xae611081570e82 0x174a16fc30b0c99) (w 0x1d0400c82b907c6 0x1a9215cc095060a 0x9d401b806b01ae 0x1b84004834f069a))) (q (q (w 0xc2c20582210666 0xa2c04781570146 0x125429f8796806f 0x9d406b86a70636) (w 0x8840ab86e10cf6 0x18ec01b83270c76 0x72c0ea81d90c1e 0xc1415c80850406)) (q (w 0xcac045830c806f 0xc32035c6510396 0x6e4374832b0b72 0x102c11082070416) (w 0x884103820b00d6 0x884374865080d7 0x1ac1f1840a83ab 0xd52035c28b011e))))) (q (q (q (q (w 0x48c29342b9809e 0xdc03543558a12 0x87c1e64037860a 0x81a01bc305006e) (w 0xc9c110871105be 0xc14145808f0c46 0x6dc37b406b806e 0xeb602785148743)) (q (w 0x125429f849f81aa 0x11540cd86a70636 0x102a2dcc221012a 0x82c19581c10cfa) (w 0x75611081d5040e 0x24c16182c7053d 0x36417082670926 0x24e2f782750b8a))) (q (q (w 0x35401f82f105b9 0x1a9c18d84950a7e 0x19ec05080930336 0x75404a85b9054e) (w 0x55c1108623064e 0xdc182828b011e 0x38c38d403780d6 0x38c38e406b843e)) (q (w 0xde18280370127 0xb9428a419b87da 0x122c18f81d58a3e 0x115413e84e50866) (w 0x66c01b8221012a 0x79413e8090853f 0x183a048c27704ea 0xfc29781730e66)))) (q (q (q (w 0x80c30680910d06 0xa9c050867b01d2 0xc9c0ab84ed012a 0xa2c047840b07b2) (w 0xdc14f8221079a 0xbf2048c3050336 0x64c06c419b8116 0x1fc307863b0b1e)) (q (w 0x72c07383eb010e 0xc341958619078e 0x81c1e6840b0336 0xdc145808f0416) (w 0x2461108091060a 0x244145808f0a99 0x53c0d24037806e 0x5e60bc86468123))) (q (q (w 0x5720c9c5bf09c5 0x13bc28f419b8aa6 0x7e00f806c834b 0x1e12036c15708f9) (w 0xef434041cb8176 0x9f610e86e884eb 0x1c8209cc0850271 0x10542a1429f877a)) (q (w 0xf361ea8416860b 0x1062035c3ed00d5 0x10140f543d587aa 0x5d61c0817483d7) (w 0x1df21f5c4130c8d 0xdfc011441786f2 0xd1620a83448047 0x106619283dd074d))))))) (q (q (q (q (q (q (w 0x105a1a5c1970695 0x5240734417882a 0x114e13c845288ab 0x1d7223ec2ed09ad) (w 0x60414b449381c6 0x87c0c3875a89cb 0x8140b182408a87 0x16e609480e68b1f)) (q (w 0x15ea2c7c6fd0b1d 0x3ec102875b036e 0x56c3bf81608b7f 0x91413887888b87) (w 0x4b43c445c587b6 0x9242ce45c58b8a 0x174e1238243023e 0x1ad2225c44b0525))) (q (q (w 0x70412346158c86 0xf7c2d442478266 0x18d60ec86668b53 0x18de07c80590935) (w 0x5bc0b881150b71 0x1417e85a68c73 0xcc41e282088b4f 0xc9a104c67b074a)) (q (w 0x43c36843a58c4e 0x7419c832f0c77 0x132e26585a28c87 0x1492322c5eb0531) (w 0x1472323c77106f2 0x10c26b41a5834a 0x692327c515087a 0x12fa333c50d04a2)))) (q (q (q (w 0x147c33382e5084e 0x11c4305850c884f 0x5cc2d6831b092a 0xc3c226852307ae) (w 0x148a226c3d70586 0x16b42268515084e 0x11361ee83d7061e 0x155225fc2c30979)) (q (w 0x135c27b86678086 0x13542d181730c1e 0x125429f80c501ae 0x132a062c48f0b2a) (w 0x147c27780c505ca 0x123425d848f0b2a 0x31628e830f0636 0x12fc3cf85150a46))) (q (q (w 0xf741eb8317089a 0x5d2226c3df0a06 0x14520bac4d70246 0x17e21bec51d06fa) (w 0x191c28b44cb8592 0x26c39a45a38ee2 0x191e226840a8bf3 0x145233ec2e50a3d)) (q (w 0xc5a213c5ad084e 0x12f42138515018a 0x132c207830f0586 0x6440b740c58a46) (w 0x16b62e3851e884f 0x13aa340c0d70e8d 0x147c0bb86a58eb6 0x83c10a84f7097e))))) (q (q (q (q (w 0x5cc24a84710d72 0x14342b585670636 0xecc3258249061e 0x1cc2367c44d018a) (w 0x39c36ec227067a 0x192c367879b04f6 0x31606283b3089a 0x146a356c1990d59)) (q (w 0x129c39d443f887e 0x16e60df85b8894f 0x90a2a7c5350a9d 0x6c22dcc2450b72) (w 0x220d8c0ff0146 0x18ac01980b98172 0x103c28d40338df2 0x145c3c583488c57))) (q (q (w 0x1a7a1a4c5a30a36 0x3f4199469f81e6 0x2e42a746cf8556 0x129c27740b98a6a) (w 0xce0d88032894f 0x1dda277c1cb01cd 0x171a29ac4fb0136 0x3f419883350922)) (q (w 0x195205cc0b90556 0x8cc261816b0642 0x39c25c817301e6 0x9ac13781a50856) (w 0x14741b080b90492 0x13aa05cc51f05ca 0x147c1b080b9082e 0x148c281850d0a3a)))) (q (q (q (w 0x314226830f0a2a 0x12fc2d1877b062e 0x30c22986448173 0x105e13387010b72) (w 0xcc27585f909ed 0x140c28f8267082e 0x113418780b90a2a 0xce25f8317018a)) (q (w 0xca05cc1310011 0x31428140338996 0x1b42b3850c818b 0x1cc43a2811b00de) (w 0x1a7c06d84eb067a 0xb2c07385cd060e 0xfbc13682710586 0x1134187864b0492))) (q (q (w 0xcc06286470766 0x1bc164873680df 0xc5401983b3018a 0x13a439d40338066) (w 0x3162a180e680df 0x83430d80a10011 0x2400981708237 0x1c52101c1c10406)) (q (w 0x1c5c222420d8026 0xb2e0b684ea8593 0x177a18bc3690ab9 0x6ec073436986de) (w 0xace0ca82b28377 0x35220bc42309ed 0xbc42b8442b8086 0x10041fe8280888b)))))) (q (q (q (q (q (w 0xce40b986988503 0x11bc2b285e8889b 0x124615182d488a7 0x9640ac807903ed) (w 0x1cf4309829501a2 0xff4238853f08b6 0x1ac203cc2150136 0xb5212cc3390c76)) (q (w 0x184a25cc15f0c06 0x5cc35244bf89d2 0xa4c39d8291041e 0x10141fe85748997) (w 0x6e60dc870a8a9f 0x1d6a1f5c33507d5 0x171e0c785758442 0x1042fcc75701a9))) (q (q (w 0x87436586e08c07 0x1ddc17285328c37 0x3c08386728c77 0x57c0ae8075004a) (w 0x14fc21b80d501a6 0x940004645839e 0x57c0ae8075001e 0x10cc298877701a6)) (q (w 0x53c2d9400f809e 0x43419b414f8b9a 0x57601f86da821b 0xa4a19bc3db07ed) (w 0x191623882950c8a 0x25c054807301a1 0x11c421b868a80e7 0xb1616283588c8f)))) (q (q (q (w 0x57c14a87830525 0x10e4219844f08d2 0x5dc02780d30336 0xd6221cc40307f6) (w 0x48c2e7444f86d6 0xc7c2c482d48cab 0xadc227458985ca 0xdec3a9444f87b2)) (q (w 0x814101820a8ce7 0x82a101c13301e2 0x15c004468b8446 0xf8419380168d4b) (w 0x196231cc40b0c72 0xc1c198465987c2 0x19dc33246cb821e 0x1a6c30e4665830a))) (q (q (w 0x1a6e2af84ea8cef 0xd4a0c9c1930a05 0x61434b46e9857a 0x15de04d85768de7) (w 0x1bde38681770be5 0x10243ac82bf0c2d 0x1c062bd816e8df3 0x11920a2c4090289)) (q (w 0x163c14b4465843e 0x98c37f840908ca 0x16061af858088cb 0x11022c7c2f30721) (w 0x11a418245598ab2 0x1c2e13382448e13 0x56a0edc1db0ca5 0x11c421b829503de))))) (q (q (q (q (w 0x68a0f7c40507fa 0x16e2329c0e301ca 0x7c412480d1015a 0x11c429f82950526) (w 0x1a520f8c3df07fa 0x16e609482650302 0x34a34ac2250f1d 0x13c32d470f809e)) (q (w 0xcc232dc177060a 0x22c0e444918922 0x1c56172831e8e23 0x119e12184670481) (w 0x1c5e137826b01cd 0x166238dc1150f25 0x42c005814103a2 0x2ac14a80730152))) (q (q (w 0x3ec2ee400b81aa 0x2e005829080e7 0x173a054c43301a1 0x56a055c3bd0366) (w 0x86c232410b82ee 0x4a413287488283 0x56e20486ff0302 0x74614f84570c25)) (q (w 0x84c126875501a5 0x130429f809f0422 0x15ac220843d08e6 0x92c20f421b8516) (w 0x8c6067809d0462 0x174414fc47b0ed5 0x10a40d48231098e 0x6a6145856b0882)))) (q (q (q (w 0x84c118c049009a 0xa4c14a821b049a 0xa2c2b5853708d2 0x20e041863088cb) (w 0x11ee2cf81190ab5 0x1cdc260c0370551 0x85404d852a8ab7 0xe2415885808b33)) (q (w 0x5b408785408b03 0x62433645cf8266 0x4cc33645d18266 0xba42c082d28bbb) (w 0x9b413880e685d3 0x16062d5854704db 0xe3c26b817f0a3d 0x1604089850d0ba2))) (q (q (w 0x5cc376816b04d2 0xf4409985ab0792 0x17741e841138a8e 0xfec174438f8a8e) (w 0x165423484810806 0x91c27b42e988da 0x240698599015a 0xf2428a805700b2)) (q (w 0x173c01f811307f6 0xba4219854707a2 0x173c01f811308d2 0x151c1e885d109ae) (w 0x1661c7818b0a3e 0x1874099869d0405 0xa4c1248663005a 0xf2407185cf00b2))))))))) (q (q (q (q (q (q (q (q (w 0x151c1e8813307f6 0x1be431c40598226 0x13dc0db86fd0cea 0xb400480130b32) (w 0x16ac1fd803f02ce 0x90433186ed0226 0x4cc02c85810cde 0x1662a383c907a2)) (q (w 0x3a407d857709ed 0x10041fd80590a82 0x166089854707a2 0x18d4061818d01b1) (w 0x1cbc2bd86ab00c2 0x4cc1e482690dda 0x16ac2a380590a1a 0x21c3c0405987a2))) (q (q (w 0x1bf410f820a81c7 0x100c2fc809b09ee 0xd943d281c88227 0x44a101c55b006e) (w 0x16427580090026 0x151c09b811f007e 0x20c089424787a2 0x10c4030811f048e)) (q (w 0x13ac1e883c901c6 0x151c134803f00b2 0xdc27b40618b56 0x100c1fd85f90136) (w 0x13ac1e4870b023e 0x19da041c54700b2 0x151c13483c90442 0x13041fa41138b56)))) (q (q (q (w 0x8ec08982990186 0xf240308083010e 0xfc02c84eb07f6 0x1862d5854704d2) (w 0x1004073821f082d 0x30c0714083841e 0x74c04184310c2e 0x1840b9829b052e)) (q (w 0x9a401f83d10356 0x172a030c5ab0a8e 0x8941e88547025e 0x151c2d5872f0107) (w 0x1aec0b9819a843f 0x90c08f80ad043e 0x13ac20183c90e5e 0x151c134803f00b2))) (q (q (w 0x2ec071421f8b56 0x1a4296805b048a 0x1641e486bb0532 0x542d5854704d2) (w 0x402034c21f00c2 0x5403481110402 0x5602c821f00c2 0x21402c85a100c5)) (q (w 0x72400280070116 0xf0c1f9406183a6 0x88c2c080e706da 0x74c1e885ab0792) (w 0x1b7c004406180c2 0x161a045c02d00d3 0x147c0bb85610ebe 0x24018835906ca))))) (q (q (q (q (w 0x22c12282490dbe 0x16ac20183fb0792 0xfc02c84eb07a2 0x151c0e080150a1a) (w 0x4dc034403180c2 0xf4403080310382 0x85421140318a8e 0x143401f840100c3)) (q (w 0xc427b81ab002a 0x2b408f819a8063 0xfec1e485d30482 0xfc2a380698806) (w 0x5428681770062 0x174a045c05909d6 0x11a421980d3015a 0x5dc04582490e76))) (q (q (w 0x151c20183fb0792 0x143401f805909d6 0x95a045c031002a 0xd6408f859d02e6) (w 0x9242c0847b057a 0x13ac20183fb0792 0x54286803f00b2 0x2ee2d583d106ca)) (q (w 0x17e17a82ef00bd 0x17c2cf817300d1 0x16427585470176 0xc400a850d007e) (w 0x16ac1e8808b0a3e 0xc635f819c802b 0x1bc069405f8b1e 0x174c03480ad0492)))) (q (q (q (w 0x5dc20183fb0792 0xd941c4851e80df 0xb4c158835906be 0x16ac20183fb0792) (w 0x95c28f408b87a2 0x180a05dc17302ee 0x66426b80e38136 0x47c02c84eb0806)) (q (w 0x151c04186bb02e6 0xf243d684f70b56 0x151c13483d1025e 0x13ac1fd80370b56) (w 0xfec101408380b2 0x90402c84eb07a2 0x16ac13480830cde 0x44a080c5470792))) (q (q (w 0xaa432541118106 0x44435d81010e0e 0x9a404182410cde 0x20e2d585470792) (w 0xaa4080c6c10ca5 0x446120866f0c3a 0x40615481010391 0x100428f809b0945)) (q (w 0x143427b805909d6 0xb0c23d41138106 0x1e4c089836507ee 0x4440d58101037a) (w 0x16ac1e880590106 0x135a080c3c90a8e 0x151c03480410062 0x20c286805909d6)))))) (q (q (q (q (q (w 0x16ac1e8836502e6 0x11a40f980a88063 0x37c12d82930896 0x14a023c047035e) (w 0x10e428a405385e2 0xf2c05f856f00a6 0x16427585470456 0x14e05680830a1a)) (q (w 0x1a403880470225 0x40c02984e3017a 0xc428f81a70346 0xfec0808243015a) (w 0x13dc28684eb0806 0x4dc08f81730a42 0x1640418111025e 0xf442a383c90b56))) (q (q (w 0x1214255808a8063 0xfec02782e50c8a 0x143402c84eb0806 0x13c16b40478106) (w 0x1a6153851480a7 0x196c23f80290569 0x14a014c00f00a6 0x9419882a3056a)) (q (w 0x3c2ce80d308fe 0xf441a08403009e 0x43c08c805909d6 0x11a424084330b02) (w 0xc412481730526 0x1a41fd80830a1a 0x160408c810f0662 0x1ca416e400f8062)))) (q (q (q (w 0x5417082e50a2a 0x125423885e4802b 0x14341fd8015063e 0x13dc02c84eb0106) (w 0x95c2c085f4802b 0x147c018c3650b3e 0xf442d583c9002a 0xf240184015801e)) (q (w 0x3e00783d10b56 0x11a424084030051 0x1a40bb83fb052a 0x5415183d10682) (w 0x20c286800f0a3e 0x143410a805909d6 0x49a007c4f70106 0x14ac083813f039e))) (q (q (w 0xfec2fc852f0ac2 0x2fc05e40158806 0x73c010824504c2 0x47c0838249027e) (w 0x14bc2b0852b002a 0x100c1fd83c90bf2 0x83c39f40158456 0x94122865b025e)) (q (w 0x2fc1398439015a 0x8611584030792 0x11a412282490e75 0x34c0cd8433023e) (w 0x8427187870162 0x25420183fb0792 0x13c03781c1002a 0xd12010c34102ee))))) (q (q (q (q (w 0x24010800108fe 0x191425584850b56 0x25c04c840307f6 0x13c03781c1002a) (w 0x13ac041850d02ee 0xf2c1e8834100b2 0x11a010c00f0a8e 0x151c1e88021026e)) (q (w 0x13ac041850d02ee 0x88c381402180b2 0xf443948622804b 0x39a010c0210a8e) (w 0xa623d859f0df2 0x13c26b805f0a29 0x16427585470082 0xf44010851f06ca))) (q (q (w 0xd42e240318b56 0x5409b80bb08be 0x25405180a10012 0x13ac1a083cb0792) (w 0x14342a3800f00b2 0x8428f83650106 0x5601885ab07a2 0x1434219848b0bd1)) (q (w 0x77c01482e10106 0x151c007862300b2 0xf44010851f06ca 0x9407340298b56) (w 0xa406980ad0c12 0x3c02c862303be 0x8428f83650a8e 0x5401885ab07a2)))) (q (q (q (w 0x561858330801f 0x24406c80c3066d 0xfb426c86bb0bde 0x8635d870704e2) (w 0xda012c2bd0589 0xc9c1d140298826 0xc2431140318386 0x5dc28940318062)) (q (w 0x1a3428c40358a52 0x14e35e80e6808f 0xc40db87230415 0x164100870280b3) (w 0x15ac04740598062 0x13ac3cf803680bf 0x1be0ad86c700d3 0x56c07082210041))) (q (q (w 0x39a010c05900de 0x22037c14101e2 0x98c1d081370272 0x1bc20480e70b26) (w 0x81c2f380f700df 0x843a084090afa 0x195c01940218442 0x116406a40838812)) (q (w 0x1a4402b803f09aa 0xb841c884d48117 0x146c1728528811f 0x15d2048c3e7063a) (w 0xc2437540978302 0x28c04b80c48147 0x28e18485fc812f 0x1e72054c22101ce))))))) (q (q (q (q (q (q (w 0xa428f80a90442 0x9f2014c09709d6 0x2a601483090672 0xee2058c3ed0c55) (w 0xa4204879f04ee 0xd8428740298152 0x1ad41c2803502ee 0xc4437740358ad6)) (q (w 0xabc08640a98af2 0x2f610e878c8177 0x1bd409485eb052d 0x4c35240c382da) (w 0x3ec3a080850d06 0x13aa009c0730a2a 0x4e0098073806e 0x4c062c4130a3d))) (q (q (w 0x2142c886e08027 0x102c11087410416 0x76437040858026 0xc2c2c540d98442) (w 0x364103801905de 0x183a00cc221033e 0x6611080190dc6 0x6436a80530c1d)) (q (w 0x4c3b98013010a 0x6405880368033 0x4c2e3801309d6 0x25c01480728027) (w 0x8420540138026 0x16fc034801307b6 0x82a00cc0130442 0x8843a080318062)))) (q (q (q (w 0x4c01085c080a7 0x188c19382de8043 0x81c010806b00de 0x14c363805901ea) (w 0x4e00c80130442 0xa9c17d80a10619 0x3dc00a87028033 0x5611180e1067a)) (q (w 0x1e82010c0310409 0xa42b5403182ee 0x1661f086628053 0x184a034c3db08e9) (w 0x105439d406b8822 0x216209871480df 0x5e2058c40f0edd 0x104c30a40d98826))) (q (q (w 0x406207856281eb 0x1622081c40d094d 0x10440e8410d86f2 0x44e20785c88223) (w 0x18ea093c4150be5 0x105426541378826 0x4fe10485a08273 0xa4a0a0c4150ded)) (q (w 0x10cc234828b0ad6 0xdec085415b81aa 0x3661bd80d88217 0x170a086c4130219) (w 0xa9c09f417986f6 0x66619c8698827f 0xfd20d1c5650109 0x5cc38941a784da))))) (q (q (q (q (w 0x7060918764835f 0x13aa0e4c72b0a05 0xd4424d41d181f6 0x1ca0efc20d0666) (w 0x6c0ef41f3818a 0x14c20586710dbe 0x88407d86e50cea 0x22a00dc1f3012e)) (q (w 0x1a4401582cf061e 0xccc193834d069e 0x6340dd82f70616 0x1d6c2a1840b0302) (w 0x82c04a81f3012e 0x88400982d10e82 0x1ca009c01b018a 0x4e062801301f6))) (q (q (w 0xfb4291840f006d 0x63c3ad401b8026 0x884009801b09d6 0x14540ba850c8027) (w 0xc6a00dc56b0a3a 0x10cc2458523081e 0x140c015c6a70e5a 0x5bc07980c2806f)) (q (w 0x135c275850d031a 0x12402680790326 0x26c333803f009e 0x125429f84f70aaa) (w 0x12dc0d240538636 0x123425d850d04be 0x14e402980130ec6 0x14e18d83950ec6)))) (q (q (q (w 0x1cc419a83f10b59 0xd7c12486b9041e 0x148c28685df08c2 0x11c420480830026) (w 0x1ce2478595092a 0x64c39e80690a19 0x13dc230809b0492 0x20c02980730a46)) (q (w 0xc6c24a853f08e2 0xdf418c851509c6 0x4ac16040538632 0x1024192849701ce) (w 0x4d41604069876a 0xc9417d86cf0012 0x13ac03484090832 0x1a618c837d0702))) (q (q (w 0x18d4039c3010755 0x1a428a4079876e 0x1e541c640698632 0xb041b386e90722) (w 0x25e04d84f68117 0xcb418083bf074d 0x19b20bac3070812 0xcda0c0c6690232)) (q (w 0x7020d2c2710df6 0x6ee28e8503012e 0x9e40e0c03f006d 0x1cb428141df894a) (w 0x80e08785d483e7 0x10cc25d848b0121 0x1c02e4091886a 0x10ec0694005800a)))))) (q (q (q (q (q (w 0x10ec2f184d680bb 0x7c43d142058992 0x148c27b851f0a1a 0x70c28e856b040a) (w 0x135428a877b02e6 0x1bcc19280e70306 0x1a418c86970b72 0x5d41cf81a701ce)) (q (w 0x102412280ad0106 0x816192817483e3 0x1454027867d0b79 0x16da104c3190f3e) (w 0x1b8419c8229032a 0x2b40f884eb0412 0x69c0e180e7048a 0x10240418175073e))) (q (q (w 0x82629a834883e3 0x83621d80970eed 0xb9401a83c509b1 0xcc428f833500d2) (w 0x1144254816101d2 0x1454034804f041a 0x13ac155855d0632 0x8ec3c9812d0012)) (q (w 0x47c09781290292 0x70c0e280e703e2 0x20c0ba839f034e 0x15ac02940358812) (w 0x20c1cf81a70d4e 0xd4132826f0812 0x5d4192817501ce 0x2443878514806b)))) (q (q (q (w 0x66a096c56b0ef6 0x1e4c00f835b00da 0x904031811f028e 0xebc09682490afe) (w 0x102427580db00a6 0x81405680690632 0x20c0d286a70ad6 0x39c01a81450f0e)) (q (w 0xebc04880d2803f 0x129417d803f0756 0xc4412080090492 0xc64204801f0252) (w 0x15ac102877b015a 0x1e1c04181a50d4e 0x7e0738035028a 0xce412087930b6d))) (q (q (w 0x822031c4090d7a 0x10dc29f84c302f2 0xcc424a848b01d2 0xeac17083bf063e) (w 0x51c2758301059e 0xaac08f81290292 0x9bc2b682bb0482 0x15ac031801f0396)) (q (w 0x51419083190812 0x39c01a81a50ef6 0x7e0ba82050106 0x18e20483c300e5) (w 0xd4204801f0afa 0x53c28f401f81ce 0x122c18e86a305c2 0x1a9c02780d30866))))) (q (q (q (q (w 0x40c25b85188123 0x24428b851b087e 0x1a9c05484eb00be 0x4c01481b10ada) (w 0x2b418c8409003e 0xd40d2877b028a 0x7e102808301ce 0x7c0ef806309c9)) (q (w 0xb9c299402981ce 0x145427b84d70cce 0x13c207802b0736 0x4c28a85230a06) (w 0xc64014802b89d6 0x14a014c01f01ce 0x1c0419486650f3e 0xe7c07383250382))) (q (q (w 0x1a9c014801f02ea 0x7c07383190056 0x9e401e80ca8057 0x71c043807f0056) (w 0x7c07380830052 0x9ec23040298026 0xa607380830052 0xae23081510bbd)) (q (w 0x147c28e84250a05 0x143429184d509ae 0x147a01ac1850306 0x143426b84250aba) (w 0x23c291851d0a06 0x12ec1f4852280bf 0x7cc28184e7086a 0x152c2b586a70a1a)))) (q (q (q (w 0x39c192803480c7 0x18c2f680c6810f 0x54c0b6803f000a 0x17c1af815108aa) (w 0x39c0438063864a 0x1664286408781ba 0x13ac1ad856b09ee 0x7c0ba8319010e)) (q (w 0x54c03e40878052 0x20c01b805f02a2 0x5cc06e801f01ce 0xa4043831906b6) (w 0x13aa01bc175064a 0x21c0b9803700c6 0x5d4073831901ba 0x35201bc029003e))) (q (q (w 0x18e29f805f812e 0x143406a8215097d 0x15ac27b8503012e 0x7c047c523010f) (w 0x154420d40918052 0x85435c84690a3a 0x140c28684f704a2 0x5b4194811f0a46)) (q (w 0x1a4048803f02de 0x7c2d780290642 0xdc0738183064a 0xd2c28f403782ea) (w 0x1454027808e8123 0x7c18c803709d6 0x39c041802b0052 0x2a6041802a806f)))))))) (q (q (q (q (q (q (q (w 0x47c08d820f0891 0xd4017816b0d66 0x6a01ac31901f6 0xd427580230122) (w 0xc6428e850d04a2 0x2a429183250a06 0x39c00f8029006e 0x166427e401b82ea)) (q (w 0x6c07b868a803f 0xc1c34f40298612 0x166201bc01b006b 0x14342b584f702ee) (w 0xa401b84eb0a3e 0x24618c83ac8053 0xa2054c04f0a31 0xa601b84eb0122))) (q (q (w 0xa419d86cb0da1 0x1b4c09d40298036 0x6a01bc18701c2 0x6ea048c0290dba) (w 0xa5c14385bb036a 0xc1c19880e9021e 0x4c070833d044e 0x6c01b806909d6)) (q (w 0x148a01bc0910052 0x92413386a70202 0xd41d7839f08ce 0x102419e8227078e) (w 0x24401b877b01c2 0x6e0ba801b0052 0x6a014c03f0aa9 0x1e200dc175064a)))) (q (q (q (w 0xd600d80830812 0xed400d40378a46 0x14741b0837480f3 0x145437084190a3e) (w 0x8941808695066a 0x6c18c803700f2 0x14c1808418806f 0x6c1da80370ad6)) (q (w 0x142201ac0350d4e 0x14e27384dd04be 0x1aa03cc3b70d89 0x140c10a81f708ae) (w 0x13dc28680970a46 0x6ac041803500f2 0x6c01b8409037e 0x147c0ea81268123))) (q (q (w 0xcd410a81590c5a 0x13dc28683c7011e 0x1a418c809101d2 0x20c01a8079006e) (w 0x74c0df81d90812 0xed420480730036 0xc042f040358036 0x6e204801b006a)) (q (w 0xe2c1c382e50165 0xd4c22a835c806b 0x1a61bf8654806f 0x1ce079818b0239) (w 0x8da03cc2c30b69 0x20e007854b0026 0xa0a047c5fb046d 0x152c04783150106))))) (q (q (q (q (w 0xecc2a58585001e 0x192c1f7800f0792 0x16bc00783c90766 0x23e1da86888107) (w 0x152a048c01b001d 0x3c2d785df06d6 0xb8c23c40838106 0x62063c31b063e)) (q (w 0xddc28240198036 0x13c16540db8a0e 0x85428640f3807e 0x144c027801e81ef) (w 0xa5200fc56b0a36 0x7a414741018ad6 0x14dc1ea867f08d2 0x40e128812303d6))) (q (q (w 0x4761ec83650bed 0x169a096c2e70a75 0x3fc001839d027e 0xa440b9815481ff) (w 0x1524288413b852a 0xc31b413f89a6 0x3d60bb80f48007 0x20c007801b0b81)) (q (w 0x5dc1bd8472828b 0x5263cc871e828f 0x7c28a804f010d 0x7e275822b03ce) (w 0x5cc00f86950dad 0xce403c83690c82 0x7e1de85210332 0x21e1fe82950a19)))) (q (q (q (w 0xc7c30380b109ad 0xff4043846f0aca 0xda41da86e1041e 0x6140c7807901ce) (w 0x190400f81910316 0x148419c819902e6 0x944140401f877a 0xfc0b3849080f3)) (q (w 0x131c11681fa810f 0x2c6220845b0136 0x6642e681630049 0xf8430e415186ce) (w 0x556204864882a7 0x21a0b3c6bd0509 0x4c2864087866a 0xdfc091845c82db))) (q (q (w 0x5e600d863c82eb 0x14820c1c54909ad 0x103c26d418787be 0x4c20784fc8317) (w 0x103c284419b8ad6 0x190c34a8326834b 0x6620d3c0130672 0x55c2b581a70dae)) (q (w 0x6ae31e8520834f 0x23a0d3c1a70189 0x65418b408f864a 0x15ac0ca85f08363) (w 0x6ee2f5856a836b 0xffc012811f01c5 0x12e2012c19b034e 0x12c425784370906)))))) (q (q (q (q (q (w 0xfec1ab8321072e 0xb840d383ff07fa 0x38c373801c81c7 0x941f081a50366) (w 0xe34177862b008a 0xebc0cd81570026 0xed429081a706ce 0xa5c0cf818b02e6)) (q (w 0xfb407381bb03c2 0xa5a012c3390ad6 0xf0415e83dd0b2e 0x6540da82b30776) (w 0x1162b583ed01ca 0xd9c02285b10049 0x1b82012c56b034e 0x15ac0d880250376))) (q (q (w 0x312012c0c5034e 0xfda022c56b07da 0x63c0cc40c5857e 0x15ac01280e389d6) (w 0x1322012c0450f3e 0x941c0804f00ba 0x1760c486a0808b 0x14820c4c1850de1)) (q (w 0xf74290418b876a 0x66e1928520832b 0xa520cfc395064d 0xe5417e41a5804a) (w 0x6c6012831e834f 0x14820dac0250635 0xecc29041bb87ae 0x7060128388837f)))) (q (q (q (w 0xe1a0e1c02507d1 0xe541f141c5804a 0x72e012838a838f 0x14e20efc0250879) (w 0x9429b41e1804a 0x7ae012844083d3 0x13220f8c0250989 0x9420341f7804a)) (q (w 0x82601284c6840b 0x197a106c5db0a41 0x9429d421f804a 0x89601286b48443) (w 0x1482049c3950125 0x9439e42278e62 0x8b623085208453 0xea211bc5d90a41))) (q (q (w 0x942c3423b804a 0x90e01284768483 0x1482122c3950925 0x9432740338066) (w 0x95e1ca83a4848f 0x148212dc0250c89 0x94239425f8b52 0x98e012864684c3)) (q (w 0x1662055c0250155 0x940054265804a 0x2f605e85208017 0x1802133c3950ca1) (w 0xe540074269872a 0x9b61ca83d0801f 0x1482139c0250b79 0x942ac402b8056))))) (q (q (q (q (w 0x9e6012848884ef 0x1482034c02500d1 0x94063401b8036 0x6600c8520818f) (w 0x51a01ac0250069 0xe540a94147804a 0x4ee012813a82a7 0x40a13dc3950e21)) (q (w 0x940964103804a 0x2c601280b0825b 0x1482012c02502e9 0x23c290417582f2) (w 0x1474091810a811f 0x9da085c5030a3e 0x58c0cc4179842a 0x12ec0e142818d0e))) (q (q (w 0xa0e3b6851c8387 0xa1627c837709f5 0x3ec286810b09d5 0x25a085c0e90026) (w 0x116c0d981fb03ce 0xa0c0dd83bd03d6 0xf241ed850307b2 0x70405d81c4850f)) (q (w 0x12cc24382f88177 0xc4c17f80770383 0x2ec1a183970732 0x2ac1218121039e) (w 0x12b410285950366 0x70203bc3bd03e2 0xe5c1cc831305fe 0x2ae1de80bb0686)))) (q (q (q (w 0x84407386cd0a19 0x2aa0e0c20f039a 0x8142ca81b30242 0x1d41de81f1095a) (w 0x6340c140ab80ee 0x86c2864121852e 0x8bc12481210792 0xf9403b80cf0156)) (q (w 0x7ac21481b30a3a 0x140c1de81f70aca 0x70410783c907b6 0xf640dd819f0466) (w 0x1b34319829680ef 0x8bc092809c8157 0x14340bd828d083e 0x1dc0b981090156))) (q (q (w 0x14740cf82330382 0x7ac21481b307b2 0xf6c28181bb077a 0x1a203bc20f0792) (w 0x1dc275859b019e 0x6cc1ec851d03da 0x6ec1de81eb086e 0x1de1e483db0a06)) (q (w 0x5640e283630ea9 0x2761e482050b2a 0x5cc0bb82970a19 0x9240e7809d0182) (w 0x10dc0768069079a 0x7fc083820f0852 0x2761e481eb08b6 0x143408f828d045d))))))) (q (q (q (q (q (q (w 0xf240b980ab02d6 0x2ae10783db0a06 0x484286800d0435 0xc4c1a1822f0492) (w 0x108422184b501de 0x2ac0e28363083e 0xcf404e84eb0382 0x3a4083832f066a)) (q (w 0xa1c107807703fe 0x147c28e819f07ca 0x7ac214845b0366 0x8142ca81f70aca) (w 0x6ec1de81f1095a 0xf6c28183d90506 0xf14197400d8792 0x1de1ec81bb033e))) (q (q (w 0x3ec298870909d5 0xf6c10780770216 0x4c286851f07b2 0x145203bc00d09ee) (w 0xfe41df862f010a 0x2ec271835f062a 0x87c124824d049e 0x12840bb830500de)) (q (w 0x14c4275856508d2 0x67c08580fb08a2 0xf64141851f0376 0x4c28683db0a06) (w 0xcca037c00d09ee 0x13dc03b806f0c52 0xf640dd819f001a 0x1a60d98068801b)))) (q (q (q (w 0x1be0fd875103f1 0x13ea03bc4810971 0x137c289409d86f2 0x14c27f40ab80a6) (w 0x5c427540538156 0x3060ca808a8157 0x33e0c3801b0815 0x15c2077c3bd0035)) (q (w 0xe7431241078586 0x6940d780d48213 0x1a12085c4710a7e 0x832084c67b0212) (w 0x5b427941218036 0x198402e40ef81de 0x67a02ec40901e6 0xa92079c18707c2))) (q (q (w 0x1d400882ad004e 0xae409b810d04e6 0x692008c2e5009e 0x118a013c0d309d2) (w 0x4ec0774075823a 0x12142418471040a 0x1d603a808a81df 0x54a045c4990e9d)) (q (w 0x12086c26f025e 0x442002c5cf0ba2 0x722088c2150136 0xef403440bf817e) (w 0x436072810c80d3 0x1d208ec3830281 0x69c2d0407587b2 0x4be185827c824b))))) (q (q (q (q (w 0x13c427e8425099d 0x4de27d84f909e6 0x186a09dc09501a9 0x1cc275414181f6) (w 0x1ce08a81170232 0x45613f831502a9 0x147a051c2230145 0xc6408bc51506f2)) (q (w 0xc1c0a883308233 0x14541c084eb0672 0x54e18c840906fa 0xcc41968151033d) (w 0xce400d8409060e 0x4660a9811882a3 0x46a0a9c03f004d 0x3ec09481310dfa))) (q (q (w 0x9c42d241558ae6 0x155c36483f30ae6 0x3ec35b80130812 0x1d3c164839c82b3) (w 0x60e072801b0416 0x1a020c3c62109dd 0x13ac26b829d079e 0x13dc11d842b01ee)) (q (w 0x83c0fb843b012e 0x30c35d8092834f 0x13ac01f84d7031a 0x77c215819301ee) (w 0x10ec04b84f70476 0x24e0d3820f03ee 0x5bc085818d0a19 0x13ac01f84d701d2)))) (q (q (q (w 0x8ec0ef842b03fa 0x10ec049809709ee 0x24e0f5845b03ee 0x2e009800b0a19) (w 0x30e08a80c70a45 0x124000848b09c6 0x172000c729009a 0x2400080bf0262)) (q (w 0x37c09e80e70372 0x135c3bc80ad083a 0x85c107803f0856 0x124026800b0432) (w 0x7dc21d820903be 0x14340f48469085e 0x8ec27580f90026 0x24408c87290126))) (q (q (w 0x61c28140018036 0x2bc05a800909c6 0x2b407c800100e2 0x10ac26b87790412) (w 0x77c01f81f70876 0x1ca4049823b09d6 0x600d80910232 0x402ec3090415)) (q (w 0x77c024800b041e 0x10ec0f4842f08d2 0x464394809303ee 0x30a000c01b0122) (w 0x6dc28181c90cba 0x7a4245821d040e 0x24408c87290126 0x404c80950036)))))) (q (q (q (q (q (w 0x140c32e80c68017 0x39c1b887670a46 0x6741c88393067e 0x4b428f82e109ae) (w 0x2b400580850362 0x46439481e90916 0x600080990122 0x21428f80fb084d)) (q (w 0x11426b803f09d6 0x122c00085e301a6 0x24c0fb843b03d2 0x6c04881190e52) (w 0x9f410180e68003 0x16cc19c814f0612 0x69405380668017 0x96c24a8084808b))) (q (q (w 0x312024c04f02ee 0x4ac2b983590296 0x10241b6804909d6 0x5641e081828093) (w 0x19e07280fb0abe 0x12ac16a86050449 0x13c0bb825b090a 0x1240cf806709d6)) (q (w 0xef427b816d0232 0x1ca4172801b0002 0x19d407a84ea8093 0x87430c8309066a) (w 0x1ca4172804901ce 0xef427b80a302da 0x17d2024c01b0002 0x9f407386bd06e2)))) (q (q (q (w 0x147c00583090672 0x13dc20480a30092 0x12600d8001077a 0xdcc0d08359033d) (w 0xbd415e85b7065a 0x6c204800b060e 0x472005c0e10026 0x2c28f81d50022)) (q (w 0x13dc0b68267041e 0xc6400d8001077a 0x1ca427580e50092 0x96c25581ca8017) (w 0xce428f81d502ee 0x13ac027800b066a 0x13dc0b687290232 0xc6400d8001077a))) (q (q (w 0x46c22485028017 0x15cc0aa802f023e 0x49a017c0fb02da 0x7542c680ef010e) (w 0x5443c9814d0a3e 0x60c107802f02e6 0x38400580fb0e9a 0x1ca408c809101ca)) (q (w 0xef427b816d0026 0x148c18c801b0002 0xc2433a400b8092 0x147c0bb8240805f) (w 0x9f4281833904a2 0x3a418487250e06 0x13c0b6811900ba 0x1ca4392802f09d6))))) (q (q (q (w 0xbc05180e6805f 0x13dc02485230016 0x600d8001077a 0x2e0b7871b02e1) (w 0x7aa00dc05509d5 0xbe1bd817704b6 0x138c28684470a45 0x1760c284ea8093)) (q (w 0x13aa033c12909d5 0x9440bc40718d3e 0x2461c08514810f 0x24e29483770a4d) (w 0x57a037c3b100dd 0x14f2018c1610062 0x4001800900ae 0x1b6a001c2a70032))) (q (q (w 0x5f4118401980aa 0xde423281df02f6 0x26604e84f480ab 0x22e07d808b0011) (w 0x35203cc07901a1 0x95c03a409d813e 0x11421540758002 0x10b430584d10086)) (w 0x1402022c4710a7e 0x125423880450c16 0x6640b985230bd2 0x11603a861105c2))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,223),(1,8634008573885799587954),(2,8670897558982810214547),(5,833264898855452814),(6,16980599024),(7,1007731),(8,62129454047279),(9,1581239),(10,12550856873),(11,15167774855),(12,13892968593),(13,113809185431598),(14,1085491767225467048),(15,132499137585207),(16,102816686727334),(17,4612194984013515415599),(18,37783285776476156576809007),(19,292764765326098446),(20,19194306615),(21,139102986281074),(23,4501537040867929743374),(24,6125881982250684582246944434601998),(25,14832746610),(26,7464550728467797728579037212508208),(27,9224430507025579278504),(34,72846451529339838749630529),(35,8855365002462174257199),(36,138551351279664),(41,1135012671697158205),(42,302093037066631399403048853526),(44,1058449279075868826),(46,132503030833198),(47,19194626062),(48,531460493849018382),(49,29059629070),(51,102815948431406),(52,36876480731300742438445082),(53,1441220604597854264),(54,1080969473349263407),(55,6287839147908280031836112089874472),(56,13288939566),(57,132503030800430),(59,8377382952213624436452366207016974),(60,37783322480813119646154774),(62,8117414168128933568652),(65,1523835),(66,23623245903),(67,37783433399996380371968055),(68,13892804755),(69,56221839838154330077184115),(71,15772065906),(72,13825335343),(73,1135039063197188207),(75,1490967),(76,1080977172481302582),(78,157233853874183),(84,1080977167783157775),(85,93469629595694),(88,36876591425277083358003255),(89,9298240005716868702286),(92,842269349062525062),(93,911158025127214111915369693228),(94,132503433551986),(96,1085496717980631154),(103,1532018),(108,62129386676241),(109,1080992565912526906),(113,16174817326),(121,16846184635),(127,13893034119),(128,1441257438237360176),(129,2535603291075452371180973009010735),(131,14832754890),(132,113811735756938),(134,8670811987840976789619),(136,563013179702468663),(137,563017031550353437),(139,16107815023),(142,62263849142732406930210863),(144,1925234),(146,113809521000563),(151,127556704985269),(155,5111761502068322764316366005207094),(156,1441252493656334396),(157,19194372110),(159,1585399023115829312),(160,132503433552047),(162,123),(163,4501537040867929817135),(164,1139544859096883372),(167,16174940333),(169,644050484600373274),(173,292766964349321230),(174,1695759),(179,9298244486225611669684),(182,1499200),(186,2072690),(192,124256559382697),(196,1085496714558021798),(197,16443154546),(201,157242646298646),(202,16846250098),(204,1974448),(205,15772442738),(207,15705333875),(209,28790628431),(210,175926222979120),(212,166077403401581804119728164995039771049990),(213,16980361330),(214,11585118260682304167978),(216,2883664),(218,2883676),(223,16980549746),(225,15385147574504645165116),(227,1135045110511648883),(232,12282290222),(234,16107814993),(237,15570804917),(239,549504033107394574),(240,67078129041500),(244,227057339383918),(245,237502699847790),(247,130870610591137366605684778),(249,157242646298638),(251,235303676592238),(272,67078129041488),(275,139103791677554),(276,175926223011895),(278,139102986403954),(281,15168037033),(283,1126024163938967666),(289,4243246565901516333082),(290,6863017558368448749683),(291,7600707143792805658646),(297,138554170097787),(300,138004884054185),(303,842273747041992818),(304,4501537039218662375472),(305,1072111387911905341156610138126),(306,35737819283470),(307,1135034661795692659),(308,75564763627946491797192819),(310,15704481907),(314,11437499272096421175334),(315,4501537039218662408248),(316,34156213174242234870497328),(317,950359589014364275),(320,132506319184043),(321,16108044399),(322,1080992565644091446),(324,9298023808193931911324),(335,160950038866115298091547713542),(336,222659493994568),(358,132506722107533),(364,1058467972183089350),(365,114363102478478),(386,1441214007528063023),(401,27112915043),(419,13356005721448725102666),(426,9298212957725321977899),(429,113259361722383),(442,62129655578703),(446,15705161839),(486,11585037196439035723823),(487,106115557032093),(501,1049400842966663185),(537,3383583),(541,3514655),(546,13893189777),(550,1974321),(551,139103993192618),(553,21542600769),(557,3547447),(562,302093036955950934960791543856),(568,3547457),(574,9664602193),(590,3416427),(591,157243987582998),(606,16175046864),(614,128656685785135),(630,131957100232815),(662,783720353071489158),(663,4058499894839288709134),(664,3383599),(670,122059683840142),(671,3547423),(674,2482463),(676,23623245841),(678,16980361403),(679,35967941462492770755461134),(681,20334198798),(690,3514721),(691,50581897445424),(692,3416379),(695,86322065752122),(696,13960339658),(705,1085473625686343855),(710,100617059385486),(720,14094557334),(721,131957100494959),(729,16174940336),(730,132506722214096),(733,106114214764689),(742,16175169744),(747,15168102569),(756,23622975553),(757,12953526444),(767,4612217505310187151407),(773,1441220604597854256),(774,16443523270),(776,16175161552),(780,139103791669429),(783,842273746773524627),(785,15772401851),(787,16980467934),(791,15571108047),(799,132506722107595),(800,1974479),(801,132506319241390),(806,16175087814),(812,1058448728716075162),(816,1126002723327918234),(821,932325396946477190),(824,98416425255046),(825,4501537040867929849903),(828,1017927327454445702),(829,15168299174),(832,869298093920854161),(835,16175087782),(839,927847080649941007),(841,56826413423925238221193362),(844,16175136944),(845,127558516924462),(851,16912711773),(852,56826413423925238221193367),(854,106114214789265),(855,106115422920864),(856,138004280074406),(862,16174784685),(865,1139540463667871925),(871,15168036999),(872,16174678185),(876,927841582420713487),(877,1695886),(880,16376537272),(890,106115557187752),(898,75564763632450092364177562),(902,131955220668463),(907,103916399558813),(908,102816686727315),(915,1139513522210095258),(924,128655343706227),(933,869297544030847121),(938,2176950012070290743302),(946,4058495388490882269198),(948,96768164479022),(954,132505111175313),(955,157235464757270),(968,16980517072),(969,98967926169768),(979,927843781712404495)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2522541,get4 s2522541 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2522541 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x184203ac2e10441 0x7ca022c04505ea 0xd6c03e815f0a8a 0x1af40c284eb01ba) (w 0x5cc08786c301ce 0x1e441b782c3058e 0x1a1c07483390332 0x29e0e3840a8147)) (q (w 0x4022819f0146 0x64430c801c8147 0x53c2d9877501ce 0x159a00ec2f50672) (w 0x29a057c6a700a6 0x1140cf80a3003a 0x66c060401d8002 0x14c0e14045811e))) (q (q (w 0x404066846b0d4e 0x76c1e3820f03ba 0x2ba047c0830316 0x374047816700fa) (w 0x16cc0b982cd097a 0xce40ba85cd06be 0x140a03ec1750a46 0x66423881730c16)) (q (w 0xb8429185e9092a 0x1f600e817500fa 0x9c3d3801f0db1 0x2bc13080cb015a) (w 0x83c0ee85b5059a 0x62c0ed83c70356 0x64407384eb017a 0x53c2d9877502e6)))) (q (q (q (w 0x1f400e83390106 0x7603e82f50002 0x102a013c0010c4d 0x400e800d801a) (w 0x36000800c80fb 0x4e2047c17d0349 0x147c291825108a6 0xa7a051c1d50a06)) (q (w 0x9dc0be817b013e 0xef4121846500aa 0x140c291825109ee 0x1f4051851f0a2a) (w 0x102a03ec01d0106 0x5d4051409f8002 0x23a051c01d00fa 0x13404e408f8426))) (q (q (w 0x11c429f806b053e 0x5ec03c85e9092a 0x14741b0827902fa 0x147c04180550242) (w 0x13dc04b850304a2 0x5d40ea85150a46 0x76051801d00fa 0x6a2026c2230489)) (q (w 0x19cc05b804b049a 0x11a40478069005e 0x9543aa404b83d2 0x148c11a83cd035a) (w 0x15a40fa80ed01d6 0x13c09184350eca 0x7540d840558eee 0x1ae219848b00d3))))) (q (q (q (q (w 0x16ec1e7407981aa 0x23e0c984d70d02 0x13ac03c804300d6 0x7c041851d00aa) (w 0x52200fc5150242 0xae0df822d0056 0xcc015809b003d 0x19404784ea803f)) (q (w 0x7dc21d8247093e 0x7c019c09b0106 0x7e00984f70a06 0x13dc00f83bd0065) (w 0x1d416e401f8026 0x77c01f8001054e 0xef4041801f0136 0x13da019c01309ee))) (q (q (w 0x26c0ef40438026 0x10e04d804280ab 0xbac1a382a10645 0xac428e851f0a46) (w 0xc3c2b882d90056 0x122c0d881b505c2 0x35421a8433093a 0xfc32080330086)) (q (w 0x400f82a70a7a 0xae1bd851e803f 0x1252019c283003d 0xb84021c1b100c6) (w 0xa9c36d82d9007e 0x45c00080130066 0x18e3208033803e 0xcc031809101c5)))) (q (q (q (w 0x114266401f803e 0x1162c184ea8067 0xc32031c19f0cf5 0x429e40658002) (w 0x1d6000854c80d7 0x188a03cc00105b1 0x3c427540018002 0x23e09a84ea8107)) (q (w 0x13aa04bc13309d5 0x55c02d409b81fa 0x2760ab852c80b7 0x13aa051c16b09d5) (w 0x5a427540a7831e 0x15e02b84ea815f 0x13aa05ac16509d5 0x55c27640b782c6))) (q (q (w 0x2fe0ab8678817b 0x190a060c58d09d5 0x8cc27540c382ae 0x31e36784ea818b) (w 0x13aa02cc05909d5 0x60427540cd8cb2 0x37e0c484ea81a3 0x13aa05cc0b909d5)) (q (w 0x1427540e18502 0x38e0a084ea800b 0x13aa005c00b09d5 0x64275404d809a) (w 0x22e04584ea8033 0x8a2001c00309d5 0x7a423482150162 0x92c082806e8163)))))) (q (q (q (q (q (w 0x9dc1308275049a 0xf4c0d981eb08b6 0x7c00e84fe80df 0x3b600f850c81d7) (w 0x3b408880270a45 0x72013c1210a06 0x6c09f40ef803e 0x21428540f18db6)) (q (w 0x3ac01486da81eb 0x1ce41de81eb0a7e 0xfc0304029804e 0x6cc2d183bd0db6) (w 0x3c407a406181b6 0x7c28881e90916 0x36e1de80270e72 0x36c1de821500dd))) (q (q (w 0xddc287406f8052 0x9c03780610a22 0x2f40144061803e 0x149a014c02700c2) (w 0x12e1de85ff0096 0x12c29480250a49 0x2f400680290366 0xef4013873900c2)) (q (w 0x97405d400d81da 0x340ba402586c2 0x97425080ba801b 0x51c33981e90422) (w 0x15942a4402982ee 0x140a025c1a508de 0x9c12980930162 0x3b4043800d01da)))) (q (q (q (w 0x9c00682530a06 0x10a030c0270506 0x1ac00c803f08fa 0x3b400f801d054e) (w 0x147c03081e7080a 0x1ac01f82648087 0x21428d406f854e 0xd540f7849500de)) (q (w 0x3b40bb8027001a 0x1472030c0610086 0x140c0bb80610206 0x2f4076800d04a6) (w 0x3628f80270086 0x3400f86410039 0x1904006404381da 0x36021802706fa))) (q (q (w 0x874045402789ee 0x3043b4808f0f26 0x422021c1d1009a 0x3fc021805703a2) (w 0x9c0e88063004e 0x83c1f582268087 0x6c267817f0096 0x13ec00f84f30db6)) (q (w 0x340218121050a 0x133c17681368037 0x6400684fb003e 0x6602181210036) (w 0x6402181210005 0x111404e40038c82 0xc36d82b7089e 0x14a00cc02701fe))))) (q (q (q (q (w 0x2540ad82490192 0x374003802d024a 0x111408382c700b6 0xa9c01f82b700f2) (w 0xc00f81770db6 0x3b400c802701fe 0xadc01b40198a3e 0x6540cd85d7046e)) (q (w 0x9200cc0270032 0xec065401b839e 0x6d4124805b061e 0x7cc09c80070102) (w 0x25409285a10a3e 0x11a406980d5015a 0x1144298843b0aca 0x1b6c074803f0062))) (q (q (w 0x2f407f819f0cf6 0x9c00c80ed0006 0x8c291402582ea 0x140c01280030a3a) (w 0x190428f801901da 0x6631f82da8007 0x7c27980990039 0x760b68003001a)) (q (w 0x74011c00301dd 0xdd200ec003022e 0x37c07340118022 0x38c0e8804d033e) (w 0xce400684f70d36 0x7c03e4025803a 0xc01280910006 0x38c073401f81da)))) (q (q (q (w 0x3402e807309ee 0x3600e8199003a 0x34019802301d9 0xe00e8003003e) (w 0x3627081130a35 0xa00ec22b0005 0x6f4001401f80ea 0x9613580028047)) (q (w 0xa013c3e10005 0x8f4001402d812e 0xce11f80028063 0xa01bc2390005) (w 0x9bc001403b80ce 0x7600e856e8087 0xa025c6a90005 0x1ac4001404d8c3e))) (q (q (w 0x15e382800280a7 0xa02dc6f50005 0x400140618e4e 0x18e3a580028003) (w 0xa033c7190005 0x164001406f84be 0x1ce066800280b3 0xa03ac2590005)) (q (w 0x33c00140798e2e 0x5600a800280fb 0xa010c0210005 0x1abc001408584d2) (w 0x22e3308002810f 0xa047c0b90005 0x434001409181e6 0x1600280028127))))))) (q (q (q (q (q (q (w 0x82001c6930005 0x112041c2230106 0x29c36885eb00b6 0x39c10e8020808b) (w 0x16e041803b015e 0xa9c33d80af00d5 0x792035c02d033e 0x8c03283bf0102)) (q (w 0x67c06280e7065a 0x27c01b803b005a 0x78c181808c80cb 0x8c032832b078e) (w 0xb40cf80c501ce 0x67c30640658076 0x1ec0f2830b005a 0x27c01b802300ca))) (q (q (w 0xec0cf80c501ce 0xf141964037805a 0x1ee046830300cb 0x77403d830b00c9) (w 0x3140738023006e 0xde01d802d033e 0x168c0fb843b00bd 0x9b427b83bd005a)) (q (w 0xdc3b4803f005a 0x1b6a01bc08f00d6 0x147a02fc037016a 0x9b40f484a1006a) (w 0xd601685a302e6 0xd4032c3bd09ed 0x2dc197833500be 0x23c0118061006e)))) (q (q (q (w 0xb40cf80c501ce 0x67c06340358076 0x27a016c035005a 0x492016c02d0062) (w 0x9ec2d04031814a 0x39c02180330096 0xd601682a700e2 0x1cc13d86710b41)) (q (w 0x782003c031000e 0x1a9c27b83bd0506 0x1c0078037803e 0x9401b4007806a) (w 0x22c01180270066 0x3c0168031000e 0x21400280e6800f 0xa002c0270126))) (q (q (w 0xc3c0f0400380f2 0xf41de80358196 0xcc03f804309ee 0x34400180e70086) (w 0xb4002819f0b46 0x6d2001c007001e 0x1594001801f0d4e 0x1c00085a303ee)) (q (w 0xd2001c065001e 0x13dc1de80090072 0x94019802303ae 0x22c01385a3001e) (w 0x16003802d0006 0x8e2d186a703c1 0x22c013800f003e 0x1c001800500ca))))) (q (q (q (q (w 0x2240184003805a 0x3c01140058006 0x1400e800100ca 0x27a001c01f0006) (w 0x26c05580170122 0xe03e802d0006 0x1d4073805d0331 0x74c3704005813e)) (q (w 0x74024400783b2 0x1140b980070066 0x1407281db0d32 0x67c02980e10136) (w 0x1f419c8001013e 0xa22001c01f0006 0x9c039805900ae 0xf1434d40058026))) (q (q (w 0x20c0518005033e 0x2c02d806f003e 0xc0e88021043a 0x83c0a9816c800b) (w 0x2b402d80a302e6 0x8410e800b000a 0x135a001c00303a2 0x18c073400585e6)) (q (w 0x5c05f40078d5a 0x1da005c0030db6 0x47423483350a62 0x3e0bb837b060a) (w 0xef400184cd00a9 0x1a00bc00104da 0x35c0064007810e 0x2cc014868f000e)))) (q (q (q (w 0xd6c02780a90a36 0xc266801f002e 0x30c000826d077a 0x1e0008003033e) (w 0x1c000819f0015 0x83c2a7400789ee 0x284026806701d2 0x143c1b080108017)) (q (w 0x1142006c0130a26 0x84074815f0346 0x13c172800f041e 0x36386800d02ee) (w 0x1a2007c49500d1 0xc1400d84a90aca 0x1c3400784710272 0x4c023850b0a36))) (q (q (w 0x1c00685170006 0x147c00f80010006 0x14fc09d8262801b 0x57c0568552801f) (w 0x65c0a1835b0066 0x1af4100819902e6 0x3a409780e704ce 0xce434380150c9a)) (q (w 0x4266819f003e 0x36001800d000e 0x147a008c16d000d 0x5740018145005e) (w 0x3e226800e802b 0xfc02080050031 0xc00a8339001e 0x1c006814503d6)))))) (q (q (w 0x14426940058022 0xcd403380d90012 0x1b6c3178511078a 0x3fc00980030c82) (w 0x49404a852e8013 0xc33d800b01d2 0x1b4033866a8017 0x1b6c317800b078a)) (q (w 0x2407f80130006 0x4002815d033e 0x343208007001a 0x401580028003) (w 0x3e800d0c82 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3052 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h15 h31 h45 h79 h95 h97 h107 h108 h109 h115 h119 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u106 := (R u124 (R u108 (R u107 Z2252 107) 108) 124)
  have u112 := (R u124 (R u108 (R u107 Z2255 107) 108) 124)
  have u100 := (R u124 (R u108 (R u107 Z2257 107) 108) 124)
  have u76 := (R u124 (R u108 (R u107 Z2259 107) 108) 124)
  have u51 := (R u115 Z2594 115)
  have u123 := (R u124 (R u115 (R u107 Z3052 107) 115) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3930 u45 45) u76 76) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u48 := (R (R (R Z4124 u45 45) u109 109) u112 112)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have u16 := (R u48 (R u15 (R u12 Z784 12) 15) 48)
  have u102 := (R (R (R (R u98 (R (R Z1745 u66 66) u97 97) 98) u100 100) u106 106) u114 114)
  have u38 := (R u102 Z1905 102)
  have u47 := (R u63 (R u48 (R u15 Z2392 15) 48) 63)
  have good : Claims4 f s2522541 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1369,(R u63 Z3237 63),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,⟨(R u65 Z441 65),Z1546,Z3680,(R u65 Z441 65)⟩,⟨(R Z964 u81 81),(R u108 (R u107 Z2197 107) 108),Z4053,(R Z964 u81 81)⟩,⟨Z1210,(R u63 Z2826 63),Z1210,Z1210⟩⟩,⟨⟨Z194,(R u124 Z1427 124),Z3328,Z194⟩,⟨(R u107 Z554 107),(R (R (R u34 (R (R Z1729 u2 2) u33 33) 34) u38 38) u50 50),Z3826,(R u107 Z554 107)⟩,⟨Z1032,Z2488,(R (R Z4130 u45 45) u109 109),Z1032⟩,⟨Z1229,Z2956,Z1229,Z1229⟩⟩,⟨⟨(R u15 Z308 15),(R Z1495 u95 95),Z3493,(R u15 Z308 15)⟩,⟨(R Z694 u16 16),(R u102 (R u98 Z1937 98) 102),Z3880,(R Z694 u16 16)⟩,⟨(R u18 Z1087 18),Z2700,(R u18 Z1087 18),(R u18 Z1087 18)⟩,⟨Z1273,(R u124 Z3112 124),Z1273,Z1273⟩⟩,⟨⟨(R Z351 u79 79),Z1525,Z3595,(R Z351 u79 79)⟩,⟨(R u82 Z906 82),Z2011,Z3949,(R u82 Z906 82)⟩,⟨(R Z1155 u31 31),Z2755,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u82 Z1332 82),(R u127 Z3165 127),(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R Z1391 u123 123),(R u127 Z3255 127),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨(R u65 Z450 65),Z1552,Z3756,(R u65 Z450 65)⟩,⟨(R u18 Z981 18),(R u108 (R u107 Z2203 107) 108),Z4064,(R u18 Z981 18)⟩,⟨Z1214,Z2883,Z1214,Z1214⟩⟩,⟨⟨(R u1 Z213 1),(R Z1441 u76 76),Z3339,(R u1 Z213 1)⟩,⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R u107 Z1790 107),Z3831,(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1051,(R u115 Z2624 115),Z4164,Z1051⟩,⟨Z1233,(R Z2960 u123 123),Z1233,Z1233⟩⟩,⟨⟨(R u15 Z315 15),Z1500,Z3517,(R u15 Z315 15)⟩,⟨Z721,(R u102 (R u98 Z1948 98) 102),Z3885,Z721⟩,⟨(R u82 Z1109 82),Z2722,(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R Z1285 u81 81),Z3124,(R Z1285 u81 81),(R Z1285 u81 81)⟩⟩,⟨⟨Z387,Z1530,Z3614,Z387⟩,⟨Z917,Z2021,Z4019,Z917⟩,⟨Z1167,Z2783,Z1167,Z1167⟩,⟨Z1343,Z3201,Z1343,Z1343⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1395,(R u63 Z3268 63),(R u1 Z103 1)⟩,⟨(R (R (R Z507 u66 66) u76 76) u106 106),(R (R Z1629 u16 16) u31 31),Z3762,(R (R (R Z507 u66 66) u76 76) u106 106)⟩,⟨(R u82 Z998 82),(R u48 Z2341 48),Z4075,(R u82 Z998 82)⟩,⟨Z1218,(R (R Z2909 u119 119) u128 128),Z1218,Z1218⟩⟩,⟨⟨(R u65 Z233 65),(R Z1470 u31 31),Z3452,(R u65 Z233 65)⟩,⟨(R u15 Z620 15),Z1852,Z3841,(R u15 Z620 15)⟩,⟨Z1063,(R (R (R u115 Z2645 115) u119 119) u123 123),Z1063,Z1063⟩,⟨Z1247,(R (R Z2991 u50 50) u60 60),Z1247,Z1247⟩⟩,⟨⟨Z330,Z1504,Z3542,Z330⟩,⟨(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47),Z1958,Z3902,(R (R (R (R u15 Z747 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1120 82),Z2744,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u18 Z1305 18),(R u63 Z3135 63),(R u18 Z1305 18),(R u18 Z1305 18)⟩⟩,⟨⟨Z406,Z1535,Z3619,Z406⟩,⟨Z948,(R u102 Z2041 102),Z4034,Z948⟩,⟨(R (R Z1181 u95 95) u119 119),Z2794,(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨Z1351,(R Z3224 u128 128),Z1351,Z1351⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u12 Z1411 12),Z3317,(R u65 Z128 65)⟩,⟨(R u15 (R u12 Z517 12) 15),(R (R Z1655 u95 95) u128 128),Z3800,(R u15 (R u12 Z517 12) 15)⟩,⟨(R u82 Z1009 82),(R u127 (R u107 Z2425 107) 127),Z4110,(R u82 Z1009 82)⟩,⟨Z1225,Z2938,Z1225,Z1225⟩⟩,⟨⟨(R u102 Z282 102),Z1482,Z3464,(R u102 Z282 102)⟩,⟨Z650,Z1894,Z3873,Z650⟩,⟨(R Z1072 u81 81),(R u124 (R u115 Z2678 115) 124),(R Z1072 u81 81),(R Z1072 u81 81)⟩,⟨Z1264,(R u124 Z3004 124),Z1264,Z1264⟩⟩,⟨⟨Z345,Z1513,Z3575,Z345⟩,⟨(R (R (R Z825 u76 76) u79 79) u112 112),(R Z2005 u119 119),Z3914,(R (R (R Z825 u76 76) u79 79) u112 112)⟩,⟨Z1135,(R Z2750 u119 119),Z1135,Z1135⟩,⟨(R u82 Z1323 82),(R u127 Z3152 127),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1540,Z3641,(R u1 Z423 1)⟩,⟨Z960,(R (R (R Z2086 u33 33) u43 43) u45 45),Z4045,Z960⟩,⟨Z1192,(R u63 Z2814 63),Z1192,Z1192⟩,⟨(R Z1363 u31 31),(R Z3229 u128 128),(R Z1363 u31 31),(R Z1363 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1381,(R u63 Z3238 63),(R u65 Z24 65)⟩,⟨(R u65 Z443 65),Z1547,Z3684,(R u65 Z443 65)⟩,⟨Z970,(R u108 (R u107 Z2198 107) 108),(R (R Z4055 u45 45) u109 109),Z970⟩,⟨Z1211,Z2859,Z1211,Z1211⟩⟩,⟨⟨(R u1 Z205 1),(R u124 Z1429 124),Z3333,(R u1 Z205 1)⟩,⟨(R u107 Z558 107),Z1746,Z3827,(R u107 Z558 107)⟩,⟨Z1038,(R (R (R (R Z2512 u17 17) u33 33) u50 50) u51 51),(R (R Z4132 u45 45) u109 109),Z1038⟩,⟨Z1230,Z2957,Z1230,Z1230⟩⟩,⟨⟨(R u15 Z309 15),(R Z1496 u95 95),Z3495,(R u15 Z309 15)⟩,⟨Z701,(R u102 (R u98 Z1942 98) 102),Z3881,Z701⟩,⟨(R u82 Z1103 82),Z2707,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1274,(R u124 (R u108 Z3113 108) 124),Z1274,Z1274⟩⟩,⟨⟨(R Z352 u79 79),Z1527,Z3596,(R Z352 u79 79)⟩,⟨(R u82 Z907 82),(R u48 Z2016 48),(R (R Z3951 u45 45) u109 109),(R u82 Z907 82)⟩,⟨Z1156,Z2757,Z1156,Z1156⟩,⟨(R u82 Z1334 82),(R Z3175 u109 109),(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z1392 u95 95) u123 123),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u1 Z89 1)⟩,⟨(R u65 Z452 65),Z1606,Z3758,(R u65 Z452 65)⟩,⟨(R u18 Z982 18),(R u108 (R u107 Z2205 107) 108),Z4067,(R u18 Z982 18)⟩,⟨Z1215,Z2884,Z1215,Z1215⟩⟩,⟨⟨(R u65 Z221 65),Z1447,Z3341,(R u65 Z221 65)⟩,⟨(R (R (R u12 Z590 12) u16 16) u44 44),(R u115 (R u107 Z1792 107) 115),Z3832,(R (R (R u12 Z590 12) u16 16) u44 44)⟩,⟨Z1053,(R u115 Z2630 115),Z1053,Z1053⟩,⟨Z1235,(R Z2961 u123 123),Z1235,Z1235⟩⟩,⟨⟨(R u15 Z317 15),Z1501,Z3536,(R u15 Z317 15)⟩,⟨Z722,(R u102 (R u98 Z1949 98) 102),Z3886,Z722⟩,⟨(R u82 Z1113 82),Z2724,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R Z1286 u81 81),(R u63 Z3125 63),(R Z1286 u81 81),(R Z1286 u81 81)⟩⟩,⟨⟨Z399,Z1532,Z3615,Z399⟩,⟨Z922,(R u48 Z2028 48),(R (R Z4024 u45 45) u109 109),Z922⟩,⟨(R (R Z1177 u95 95) u119 119),(R u102 Z2787 102),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1345,Z3210,Z1345,Z1345⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1399,(R u63 (R u48 Z3272 48) 63),(R u65 Z125 65)⟩,⟨(R (R (R Z509 u66 66) u76 76) u106 106),(R (R Z1630 u16 16) u31 31),Z3763,(R (R (R Z509 u66 66) u76 76) u106 106)⟩,⟨(R u82 Z1000 82),(R u48 Z2345 48),Z4078,(R u82 Z1000 82)⟩,⟨Z1222,(R (R Z2910 u119 119) u128 128),Z1222,Z1222⟩⟩,⟨⟨(R u65 Z237 65),(R Z1471 u31 31),Z3460,(R u65 Z237 65)⟩,⟨(R u15 Z621 15),(R (R (R Z1874 u33 33) u38 38) u45 45),Z3842,(R u15 Z621 15)⟩,⟨Z1064,(R (R (R u115 Z2646 115) u119 119) u123 123),Z1064,Z1064⟩,⟨Z1248,(R u124 Z2992 124),Z1248,Z1248⟩⟩,⟨⟨Z333,Z1507,Z3543,Z333⟩,⟨(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47),(R Z1982 u47 47),Z3903,(R (R (R (R u15 Z748 15) u16 16) u31 31) u47 47)⟩,⟨(R u82 Z1121 82),(R Z2747 u119 119),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u82 Z1316 82),(R u63 Z3137 63),(R u82 Z1316 82),(R u82 Z1316 82)⟩⟩,⟨⟨(R u1 Z411 1),Z1536,Z3620,(R u1 Z411 1)⟩,⟨(R u115 Z950 115),Z2047,Z4035,(R u115 Z950 115)⟩,⟨Z1182,(R u102 Z2795 102),Z1182,Z1182⟩,⟨Z1355,(R Z3225 u128 128),Z1355,Z1355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1421,Z3318,(R u65 Z129 65)⟩,⟨(R u15 (R u12 Z518 12) 15),(R (R Z1656 u95 95) u128 128),Z3801,(R u15 (R u12 Z518 12) 15)⟩,⟨(R u82 Z1010 82),(R u48 (R (R (R Z2458 u16 16) u44 44) u47 47) 48),Z4113,(R u82 Z1010 82)⟩,⟨Z1226,Z2943,Z1226,Z1226⟩⟩,⟨⟨(R u102 Z288 102),Z1490,Z3465,(R u102 Z288 102)⟩,⟨Z652,(R (R Z1904 u97 97) u109 109),Z3874,Z652⟩,⟨(R Z1074 u81 81),(R u115 Z2680 115),(R Z1074 u81 81),(R Z1074 u81 81)⟩,⟨Z1265,(R (R Z3016 u106 106) u114 114),Z1265,Z1265⟩⟩,⟨⟨(R Z347 u79 79),Z1514,Z3579,(R Z347 u79 79)⟩,⟨(R (R (R Z826 u76 76) u79 79) u112 112),(R Z2008 u119 119),Z3917,(R (R (R Z826 u76 76) u79 79) u112 112)⟩,⟨(R Z1151 u31 31),Z2751,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨(R u82 Z1325 82),(R u127 Z3154 127),(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨(R u65 Z434 65),Z1541,Z3651,(R u65 Z434 65)⟩,⟨(R u115 Z961 115),(R u107 Z2106 107),Z4046,(R u115 Z961 115)⟩,⟨Z1197,(R u63 Z2815 63),Z1197,Z1197⟩,⟨(R Z1364 u31 31),(R u63 Z3232 63),(R Z1364 u31 31),(R Z1364 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1389 u95 95) u123 123),(R u63 Z3241 63),(R u65 Z25 65)⟩,⟨(R u65 Z446 65),Z1548,Z3688,(R u65 Z446 65)⟩,⟨(R u18 Z971 18),(R u108 (R u107 Z2200 107) 108),Z4060,(R u18 Z971 18)⟩,⟨Z1212,Z2880,Z1212,Z1212⟩⟩,⟨⟨(R u1 Z211 1),(R u124 Z1433 124),Z3335,(R u1 Z211 1)⟩,⟨(R (R Z559 u76 76) u79 79),(R (R (R Z1770 u33 33) u43 43) u51 51),Z3829,(R (R Z559 u76 76) u79 79)⟩,⟨Z1043,(R u115 Z2525 115),Z4158,Z1043⟩,⟨Z1231,Z2958,Z1231,Z1231⟩⟩,⟨⟨Z310,(R Z1497 u95 95),Z3496,Z310⟩,⟨Z713,(R u102 (R u98 Z1943 98) 102),Z3882,Z713⟩,⟨(R u82 Z1107 82),Z2708,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨Z1280,(R u124 (R u108 Z3117 108) 124),Z1280,Z1280⟩⟩,⟨⟨Z353,Z1528,Z3602,Z353⟩,⟨(R u82 Z910 82),(R u48 Z2019 48),Z3957,(R u82 Z910 82)⟩,⟨Z1158,Z2781,Z1158,Z1158⟩,⟨Z1337,Z3177,Z1337,Z1337⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1393 u95 95) u123 123),(R u63 Z3266 63),(R u1 Z100 1)⟩,⟨Z455,Z1617,Z3759,Z455⟩,⟨(R u18 Z985 18),(R (R u107 Z2222 107) u123 123),(R (R Z4069 u45 45) u109 109),(R u18 Z985 18)⟩,⟨Z1216,(R (R Z2906 u119 119) u128 128),Z1216,Z1216⟩⟩,⟨⟨(R u65 Z231 65),Z1453,Z3399,(R u65 Z231 65)⟩,⟨Z618,(R u34 Z1802 34),Z3835,Z618⟩,⟨Z1057,(R (R (R u115 Z2641 115) u119 119) u123 123),Z1057,Z1057⟩,⟨Z1236,(R Z2962 u123 123),Z1236,Z1236⟩⟩,⟨⟨(R u15 Z318 15),Z1502,Z3538,(R u15 Z318 15)⟩,⟨Z723,(R u102 (R u98 Z1950 98) 102),Z3900,Z723⟩,⟨(R u82 Z1114 82),Z2731,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1288,(R u63 Z3126 63),Z1288,Z1288⟩⟩,⟨⟨Z400,Z1533,Z3617,Z400⟩,⟨Z934,(R u48 Z2031 48),Z4029,Z934⟩,⟨(R (R Z1179 u95 95) u119 119),Z2788,(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1349,Z3221,Z1349,Z1349⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u12 Z1400 12),(R u63 Z3273 63),(R u65 Z126 65)⟩,⟨Z512,(R (R Z1631 u16 16) u31 31),Z3764,Z512⟩,⟨(R u82 Z1007 82),(R u102 Z2375 102),(R (R Z4104 u45 45) u109 109),(R u82 Z1007 82)⟩,⟨Z1223,Z2912,Z1223,Z1223⟩⟩,⟨⟨(R u65 Z238 65),(R Z1473 u31 31),Z3462,(R u65 Z238 65)⟩,⟨(R u15 Z630 15),(R (R (R Z1877 u33 33) u38 38) u45 45),Z3849,(R u15 Z630 15)⟩,⟨Z1065,Z2647,Z1065,Z1065⟩,⟨(R Z1260 u17 17),(R u124 Z2995 124),(R Z1260 u17 17),(R Z1260 u17 17)⟩⟩,⟨⟨Z336,Z1509,Z3560,Z336⟩,⟨(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47),(R Z1983 u47 47),Z3906,(R (R (R (R u15 Z749 15) u16 16) u31 31) u47 47)⟩,⟨Z1126,(R Z2748 u119 119),Z1126,Z1126⟩,⟨(R u82 Z1319 82),(R u63 Z3139 63),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1538,Z3632,(R u1 Z417 1)⟩,⟨Z951,(R u102 Z2053 102),Z4038,Z951⟩,⟨Z1190,(R u102 Z2799 102),Z1190,Z1190⟩,⟨Z1356,(R Z3226 u128 128),Z1356,Z1356⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u124 Z1424 124),Z3325,(R u65 Z130 65)⟩,⟨(R u15 Z524 15),(R (R Z1657 u95 95) u128 128),Z3803,(R u15 Z524 15)⟩,⟨Z1021,(R u48 (R (R Z2459 u16 16) u47 47) 48),(R (R Z4128 u45 45) u109 109),Z1021⟩,⟨Z1227,Z2945,Z1227,Z1227⟩⟩,⟨⟨(R u102 Z293 102),Z1493,Z3467,(R u102 Z293 102)⟩,⟨(R (R Z666 u79 79) u109 109),(R u102 (R u98 Z1932 98) 102),Z3875,(R (R Z666 u79 79) u109 109)⟩,⟨Z1076,(R u124 (R u115 Z2682 115) 124),Z1076,Z1076⟩,⟨Z1267,(R u63 Z3031 63),Z1267,Z1267⟩⟩,⟨⟨(R Z348 u79 79),Z1515,Z3589,(R Z348 u79 79)⟩,⟨(R (R (R Z828 u76 76) u79 79) u112 112),(R Z2009 u119 119),Z3945,(R (R (R Z828 u76 76) u79 79) u112 112)⟩,⟨(R Z1153 u31 31),(R Z2752 u119 119),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u82 Z1328 82),(R u127 Z3161 127),(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨(R u65 Z437 65),Z1542,Z3661,(R u65 Z437 65)⟩,⟨(R u115 Z962 115),(R (R (R Z2115 u97 97) u106 106) u109 109),Z4049,(R u115 Z962 115)⟩,⟨Z1200,(R u63 Z2820 63),Z1200,Z1200⟩,⟨(R Z1366 u31 31),(R u63 Z3233 63),(R Z1366 u31 31),(R Z1366 u31 31)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z1390 u95 95) u123 123),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R u65 Z28 65)⟩,⟨(R u65 Z449 65),Z1551,Z3697,(R u65 Z449 65)⟩,⟨(R u18 Z972 18),(R u108 (R u107 Z2201 107) 108),Z4061,(R u18 Z972 18)⟩,⟨Z1213,Z2881,Z1213,Z1213⟩⟩,⟨⟨(R u1 Z212 1),(R u124 Z1438 124),Z3337,(R u1 Z212 1)⟩,⟨(R u12 Z573 12),(R u115 (R u107 Z1789 107) 115),Z3830,(R u12 Z573 12)⟩,⟨(R Z1048 u17 17),(R (R (R Z2539 u81 81) u97 97) u114 114),Z4161,(R Z1048 u17 17)⟩,⟨Z1232,(R Z2959 u123 123),Z1232,Z1232⟩⟩,⟨⟨(R u15 Z314 15),(R Z1499 u95 95),Z3498,(R u15 Z314 15)⟩,⟨Z718,(R u102 (R u98 Z1944 98) 102),Z3884,Z718⟩,⟨(R u82 Z1108 82),Z2721,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R Z1282 u81 81),(R (R u124 (R Z3119 u123 123) 124) u128 128),(R Z1282 u81 81),(R Z1282 u81 81)⟩⟩,⟨⟨(R Z378 u16 16),Z1529,Z3613,(R Z378 u16 16)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u48 Z2020 48),Z3960,(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨Z1161,(R u102 Z2782 102),Z1161,Z1161⟩,⟨Z1341,Z3200,Z1341,Z1341⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1394,(R u63 (R u48 Z3267 48) 63),(R u1 Z102 1)⟩,⟨Z459,(R Z1628 u31 31),Z3761,Z459⟩,⟨(R u82 Z997 82),Z2329,Z4074,(R u82 Z997 82)⟩,⟨Z1217,(R (R Z2907 u119 119) u128 128),Z1217,Z1217⟩⟩,⟨⟨(R u65 Z232 65),(R Z1469 u31 31),Z3432,(R u65 Z232 65)⟩,⟨(R u15 Z619 15),(R u34 Z1811 34),Z3839,(R u15 Z619 15)⟩,⟨Z1058,(R (R (R u115 Z2642 115) u119 119) u123 123),Z1058,Z1058⟩,⟨Z1239,Z2965,Z1239,Z1239⟩⟩,⟨⟨(R u15 Z320 15),Z1503,Z3540,(R u15 Z320 15)⟩,⟨(R u15 Z735 15),(R u102 Z1955 102),Z3901,(R u15 Z735 15)⟩,⟨(R u82 Z1115 82),Z2743,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨(R u18 Z1299 18),(R u63 Z3128 63),(R u18 Z1299 18),(R u18 Z1299 18)⟩⟩,⟨⟨Z405,Z1534,Z3618,Z405⟩,⟨(R (R Z940 u17 17) u51 51),(R u102 Z2040 102),Z4030,(R (R Z940 u17 17) u51 51)⟩,⟨(R (R Z1180 u95 95) u119 119),(R u102 Z2793 102),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨Z1350,Z3223,Z1350,Z1350⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u12 Z1406 12),(R u63 (R u48 Z3274 48) 63),(R u65 Z127 65)⟩,⟨(R u15 (R u12 Z513 12) 15),(R (R Z1654 u95 95) u128 128),Z3773,(R u15 (R u12 Z513 12) 15)⟩,⟨(R u82 Z1008 82),(R (R (R Z2378 u106 106) u109 109) u112 112),Z4109,(R u82 Z1008 82)⟩,⟨Z1224,Z2934,Z1224,Z1224⟩⟩,⟨⟨(R u102 Z277 102),Z1478,Z3463,(R u102 Z277 102)⟩,⟨(R u15 Z632 15),(R u102 Z1881 102),Z3866,(R u15 Z632 15)⟩,⟨Z1069,(R (R (R Z2671 u50 50) u51 51) u60 60),Z1069,Z1069⟩,⟨Z1262,Z2998,Z1262,Z1262⟩⟩,⟨⟨Z342,Z1510,Z3572,Z342⟩,⟨Z817,(R Z1984 u47 47),(R (R Z3908 u45 45) u109 109),Z817⟩,⟨Z1129,(R Z2749 u119 119),Z1129,Z1129⟩,⟨(R u82 Z1322 82),(R u127 Z3151 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1539,Z3639,(R u1 Z421 1)⟩,⟨(R u115 Z952 115),(R (R Z2062 u100 100) u112 112),(R (R Z4040 u45 45) u109 109),(R u115 Z952 115)⟩,⟨Z1191,(R u63 Z2808 63),Z1191,Z1191⟩,⟨(R Z1362 u31 31),(R Z3227 u128 128),(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u100 100),Z1425,Z3327,(R (R (R Z191 u66 66) u76 76) u100 100)⟩,⟨(R u15 Z529 15),(R Z1658 u128 128),Z3823,(R u15 Z529 15)⟩,⟨Z1023,(R u48 (R (R (R Z2460 u16 16) u44 44) u47 47) 48),(R (R Z4129 u45 45) u109 109),Z1023⟩,⟨Z1228,Z2947,Z1228,Z1228⟩⟩,⟨⟨Z300,(R Z1494 u95 95),Z3488,Z300⟩,⟨Z671,(R u102 (R u98 Z1936 98) 102),Z3878,Z671⟩,⟨(R u18 Z1081 18),(R u124 Z2691 124),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1268,(R u124 (R u108 Z3111 108) 124),Z1268,Z1268⟩⟩,⟨⟨(R Z350 u79 79),Z1516,Z3591,(R Z350 u79 79)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R Z2010 u119 119),Z3946,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R Z1154 u31 31),Z2753,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u82 Z1329 82),(R u127 Z3163 127),(R u82 Z1329 82),(R u82 Z1329 82)⟩⟩,⟨⟨(R u65 Z440 65),Z1545,Z3670,(R u65 Z440 65)⟩,⟨(R u115 Z963 115),(R u34 Z2125 34),Z4050,(R u115 Z963 115)⟩,⟨Z1202,(R u63 Z2821 63),Z1202,Z1202⟩,⟨(R Z1367 u31 31),(R u63 Z3234 63),(R Z1367 u31 31),(R Z1367 u31 31)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
