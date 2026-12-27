import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s2404124 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 136351925076026) (lf 90119) (lf 90119)) (lf 11879653543) (lf 14832738507) (lf 16980549853)) (node (node (lf 43433863536647) (lf 138555109113976) (lf 43433863536647) (lf 43433863536647)) (lf 35737416572945) (lf 118761685827734) (lf 3195205)) (node (lf 100615985504407) (lf 100617327796375) (lf 6912794663) (lf 95667175669776)) (node (lf 8117414155484147122316) (lf 9298023808194401697964) (lf 132506722107568) (lf 138549069316126))) (node (node (node (lf 10134560903) (lf 15435874371) (lf 10134560903) (lf 10134560903)) (lf 96218878664843) (lf 62127843434513) (lf 3383707)) (node (lf 114908697059469) (lf 106114751733905) (lf 136903762026649) (lf 3359067)) (node (lf 84628054252200188107210760) (lf 136901614297269) (lf 136905372803303) (lf 86871619387416)) (node (lf 35736342749213) (lf 12953518256) (lf 139104933028083) (lf 15435874339))) (node (node (node (lf 92919001391241) (lf 126458199326806) (lf 92919001391241) (lf 92919001391241)) (lf 12684992683) (lf 133605361377491) (lf 3309861)) (node (lf 5570453523) (lf 8929043885775664726162) (lf 68725718605853) (lf 3391851)) (node (lf 32437673615371) (lf 9150449853405433495704) (lf 1630361895557480490) (lf 86871887822876)) (node (lf 434217) (lf 56630687948871) (lf 2039929) (lf 117659421818926))) (node (node (node (lf 7453250302387237781643) (lf 16643981413) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 97318524477583) (lf 16443482325) (lf 3326259)) (node (lf 810733705035423890) (lf 16443187381) (lf 1769680) (lf 3342711)) (node (lf 8043618172539944263826) (lf 68723839311931) (lf 132507057627309) (lf 10603487262)) (node (lf 127005875314855) (lf 15638012103) (lf 2072795) (lf 126456051843126)))) (node (node (node (node (lf 9518817198302440800262) (lf 117660629778496) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 12416589993) (lf 15906611405) (lf 139104664527069)) (node (lf 87420906365063) (lf 106114751783085) (lf 48934106505241) (lf 3408201)) (node (lf 100615985488019) (lf 100617260679318) (lf 127008828350631) (lf 9664225296)) (node (lf 1288047087694594070) (lf 1581121) (lf 16443662515) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 16643981379) (lf 11208351879) (lf 11208351879)) (lf 129205167055019) (lf 132505178579089) (lf 3375389)) (node (lf 936828446616682632) (lf 8855301943827363070096) (lf 136903761928345) (lf 3539291)) (node (lf 119309428007061) (lf 136901614297257) (lf 136904835915945) (lf 102264782405656)) (node (lf 18143888220177) (lf 811075) (lf 139104933028021) (lf 16107044899))) (node (node (node (lf 1138699) (lf 136353804124246) (lf 1138699) (lf 1138699)) (lf 11879686285) (lf 1744981) (lf 3309863)) (node (lf 10403111059) (lf 4094074931) (lf 14832853149) (lf 3260781)) (node (lf 87421711769747) (lf 1414163272303001642) (lf 1062978719843958954) (lf 102265050841116)) (node (lf 1482915) (lf 118210990497927) (lf 8121032761) (lf 128654538260526))) (node (node (node (lf 95118293082253) (lf 16242229350) (lf 95118293082253) (lf 95118293082253)) (lf 96768768655502) (lf 1761367) (lf 3391803)) (node (lf 17044108140563) (lf 9002857885867424759956) (lf 133606435250403) (lf 3187075)) (node (lf 1286173) (lf 68723839311925) (lf 1135039063399170220) (lf 102265185058846)) (node (lf 127005875298439) (lf 14027399305) (lf 1990843) (lf 136351656640566)))) (node (node (node (node (lf 1204363) (lf 128655746220096) (lf 1204363) (lf 1204363)) (lf 15637881001) (lf 1504246261309063182) (lf 3187075)) (node (lf 96217938911367) (lf 97318524493969) (lf 14564384969) (lf 3457359)) (node (lf 118208171532423) (lf 66524279136281) (lf 127558852591782) (lf 9664503824)) (node (lf 87421577519247) (lf 1441187618913386528) (lf 16309313715) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 15435874382) (lf 13356032135) (lf 13356032135)) (lf 3288703019) (lf 16174948497) (lf 3408159)) (node (lf 936845489248239752) (lf 11289650596080848748562) (lf 1558296054712647706) (lf 3195235)) (node (lf 972878684850667656) (lf 136901614280857) (lf 1117020816129196200) (lf 119856968712216)) (node (lf 319523) (lf 696393) (lf 1135043461982617780) (lf 16643981347))) (node (node (node (lf 9597722763) (lf 128657491050586) (lf 9597722763) (lf 9597722763)) (lf 15906218125) (lf 7852433429) (lf 3408175)) (node (lf 14161240211) (lf 7852204085) (lf 14832738461) (lf 3441009)) (node (lf 102814874558611) (lf 12685107379) (lf 68726792478765) (lf 117658213859356)) (node (lf 98967590600866) (lf 1646665) (lf 136905641107641) (lf 138550143057966))) (node (node (node (lf 1171471) (lf 16242262122) (lf 1171471) (lf 1171471)) (lf 62125695688749) (lf 5839052823) (lf 3350935)) (node (lf 47832447000599) (lf 3825655831) (lf 860261) (lf 3416479)) (node (lf 121506572230805) (lf 106115557187741) (lf 1657386792527724592) (lf 117658348077086)) (node (lf 8486322021408760414342) (lf 1663051) (lf 1135040162709586106) (lf 12482887738)))) (node (node (node (node (lf 2617368583) (lf 138551351017536) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 62127843434573) (lf 3350935)) (node (lf 783713206245908614) (lf 132503030849681) (lf 119311441666201) (lf 3277139)) (node (lf 7895918115861830975622) (lf 66524816023577) (lf 62129454243881) (lf 16241524752)) (node (lf 10671538318) (lf 106115490054320) (lf 2007157) (lf 14362001443))) (node (node (node (lf 40133852274697) (lf 16643981390) (lf 40133852274697) (lf 40133852274697)) (lf 4094042157) (lf 50033618214931) (lf 3522847)) (node (lf 1812127763) (lf 102816619585683) (lf 121510733439131) (lf 3178857)) (node (lf 50029859676187) (lf 136901614182553) (lf 59930564976683) (lf 131951596797976)) (node (lf 1368227) (lf 1745101) (lf 843863) (lf 102266258800686))) (node (node (node (lf 11476787339) (lf 138553095848026) (lf 11476787339) (lf 11476787339)) (lf 1360113478899417102) (lf 14295916693) (lf 3162419)) (node (lf 46731190542357) (lf 12148170901) (lf 14765719760) (lf 3277173)) (node (lf 120407194820755) (lf 1548349) (lf 132507057873101) (lf 131951865233436)) (node (lf 56628540203047) (lf 7047094345) (lf 136905573990584) (lf 12214452278))) (node (node (node (lf 43432789811215) (lf 136355548954736) (lf 43432789811215) (lf 43432789811215)) (lf 62126769446959) (lf 118211661586583) (lf 3506497)) (node (lf 87421443301523) (lf 11437233557518980268054) (lf 7047274595) (lf 83572547584016)) (node (lf 846763051944411276) (lf 139101174472885) (lf 132507057660081) (lf 128653464518686)) (node (lf 7046766631) (lf 119860459298954) (lf 1711436585663037532) (lf 126456320278586))))) (node (node (node (node (node (lf 155655) (lf 138550948364346) (lf 155655) (lf 155655)) (lf 12416524455) (lf 14832771277) (lf 16980549821)) (node (lf 43433863667727) (lf 62126769446953) (lf 118211594469526) (lf 3293509)) (node (lf 118208171548823) (lf 101167352135846) (lf 128108608643271) (lf 100065222246416)) (node (lf 990895282651824268) (lf 9298023808194401697948) (lf 1085497268139327664) (lf 11677319203))) (node (node (node (lf 11208302727) (lf 15704342595) (lf 11208302727) (lf 11208302727)) (lf 129204361732267) (lf 62127843418129) (lf 3457297)) (node (lf 114908697059465) (lf 132504104607913) (lf 16711885001) (lf 3391835)) (node (lf 101715094462613) (lf 106115288719529) (lf 132506789404873) (lf 10939990040)) (node (lf 18144022437905) (lf 581699) (lf 136905641320661) (lf 15436374118))) (node (node (node (lf 110512261177481) (lf 128657222615126) (lf 110512261177481) (lf 110512261177481)) (lf 11611234445) (lf 133605092909203) (lf 3326245)) (node (lf 10134659219) (lf 8929061900174174208146) (lf 14832853205) (lf 3457387)) (node (lf 50031738740763) (lf 9150449853405299277976) (lf 15906726115) (lf 10940022812)) (node (lf 10773348927599370633250) (lf 47834057990151) (lf 8121131113) (lf 119858445107246))) (node (node (node (lf 95117487743115) (lf 16912449637) (lf 95117487743115) (lf 95117487743115)) (lf 792729753094504590) (lf 14832803989) (lf 3359031)) (node (lf 954862087250813074) (lf 12685058197) (lf 14765719760) (lf 3375481)) (node (lf 8043618172539944263818) (lf 68723570860085) (lf 1135039063399415980) (lf 10940039198)) (node (lf 100617059360903) (lf 13490512009) (lf 2072763) (lf 128655075131446)))) (node (node (node (node (lf 1138823) (lf 119859653066816) (lf 1138823) (lf 1138823)) (lf 11879653513) (lf 14832738445) (lf 139104664395965)) (node (lf 96216999387271) (lf 97318524526737) (lf 14564384981) (lf 3342667)) (node (lf 118208171532435) (lf 1515577) (lf 127558852821190) (lf 9664315408)) (node (lf 1288047087694594062) (lf 11806208974138999439392) (lf 134706483716275) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 16912449603) (lf 13355835527) (lf 13355835527)) (lf 129204361715851) (lf 16174948553) (lf 3391773)) (node (lf 7674638247921714299016) (lf 1466419) (lf 9150562459341049888920) (lf 3318163)) (node (lf 828746454143238280) (lf 136901614297241) (lf 136905372803273) (lf 105563317338136)) (node (lf 35736342732825) (lf 598083) (lf 136905641074869) (lf 16107462768))) (node (node (node (lf 1812062219) (lf 138552827412566) (lf 1812062219) (lf 1812062219)) (lf 15906250925) (lf 6241820755) (lf 3326247)) (node (lf 12013723795) (lf 3557187605) (lf 16980353237) (lf 3285391)) (node (lf 87421711769739) (lf 1414163272303001626) (lf 1941613) (lf 105563585773596)) (node (lf 1417385) (lf 127008023044231) (lf 13872496542763149099064) (lf 131953073193006))) (node (node (node (lf 112711552966797) (lf 136354877866086) (lf 112711552966797) (lf 112711552966797)) (lf 96218677297294) (lf 5973401623) (lf 3473723)) (node (lf 17044108140551) (lf 1499191) (lf 128658297348258) (lf 3219847)) (node (lf 85837127663781805736280084) (lf 68723839311901) (lf 1974385) (lf 105563719991326)) (node (lf 6715398561535624495238) (lf 15638143177) (lf 1925339) (lf 138550679928886)))) (node (node (node (node (lf 1335435) (lf 131954281152576) (lf 1335435) (lf 1335435)) (lf 15637749897) (lf 1504246261309030414) (lf 3195139)) (node (lf 711647915559436422) (lf 132503030849705) (lf 16711885015) (lf 3490127)) (node (lf 118209782210711) (lf 35737953542169) (lf 127008761233574) (lf 126453501706256)) (node (lf 87421510402190) (lf 1441187618644951072) (lf 16309182643) (lf 1335363))) (node (node (node (lf 7305658333200028598407) (lf 15704342606) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 4094009387) (lf 1080978823225868432) (lf 3440927)) (node (lf 1204243) (lf 102816619602099) (lf 1558296054712582170) (lf 3260771)) (node (lf 972878684850651272) (lf 106115288604825) (lf 1117024664621220008) (lf 10201374744)) (node (lf 352291) (lf 11953940565911115726914) (lf 991335) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 131956025983066) (lf 10403029131) (lf 10403029131)) (lf 8707709976289488486540) (lf 14564368595) (lf 3457327)) (node (lf 14161436819) (lf 7852171285) (lf 16980353181) (lf 3457393)) (node (lf 102814874558603) (lf 12685107371) (lf 68727060930637) (lf 119857237147676)) (node (lf 1368103) (lf 5436416071) (lf 136904835801273) (lf 102266795671606))) (node (node (node (lf 17043571204103) (lf 136355146301546) (lf 17043571204103) (lf 17043571204103)) (lf 35737416622121) (lf 12617969311018801217558) (lf 3375425)) (node (lf 47830836371475) (lf 3691405351) (lf 893029) (lf 3473789)) (node (lf 121508719730843) (lf 139101174472891) (lf 1657386792259289136) (lf 119857371365406)) (node (lf 1384489) (lf 58829979639883) (lf 2072701) (lf 117660227125306)))) (node (node (node (node (lf 2617434119) (lf 639043) (lf 2617434119) (lf 2617434119)) (lf 32438747488267) (lf 44535523155985) (lf 3482023)) (node (lf 783713206178758790) (lf 106114751766673) (lf 136903762043033) (lf 3293523)) (node (lf 7896026202252887867526) (lf 94300641405253634983526424) (lf 66528037642313) (lf 136349106503696)) (node (lf 87421510402190) (lf 106115490054320) (lf 68727597867093) (lf 14362632278))) (node (node (node (lf 40134926082057) (lf 16912449614) (lf 40134926082057) (lf 40134926082057)) (lf 7315365933) (lf 12470386349580669698066) (lf 3178789)) (node (lf 3422740499) (lf 133603213631667) (lf 1810525) (lf 3211625)) (node (lf 50029725442067) (lf 7084382990303170461848) (lf 1630362445917470794) (lf 16241590296)) (node (lf 1400995) (lf 14228750536) (lf 843831) (lf 105564793733166))) (node (node (node (lf 13624270987) (lf 15435874405) (lf 13624270987) (lf 13624270987)) (lf 1360113478899384334) (lf 14832836821) (lf 3195187)) (node (lf 86321931657363) (lf 16443154611) (lf 14765719760) (lf 3309941)) (node (lf 102815008776331) (lf 35738222026805) (lf 132507057873069) (lf 16241623068)) (node (lf 88859811120682653817520134) (lf 99135754527527676485877768) (lf 136904768684216) (lf 117659958689846))) (node (node (node (lf 43433863553039) (lf 138554572243056) (lf 43433863553039) (lf 43433863553039)) (lf 62125695688721) (lf 118761685926086) (lf 3522881)) (node (lf 100615582834835) (lf 101717107957927) (lf 7047274567) (lf 85771570872336)) (node (lf 990878240020267148) (lf 106115557073053) (lf 132506990739664) (lf 131951999451166)) (node (lf 3825606697) (lf 1679437) (lf 1711436585663037500) (lf 128655343566906))))) (node (node (node (node (node (lf 548871) (lf 12885450816) (lf 548871) (lf 548871)) (lf 11342766217) (lf 15906513101) (lf 16980484317)) (node (lf 87420906365067) (lf 62125695639569) (lf 1777753) (lf 3342661)) (node (lf 118207768879239) (lf 101167352135830) (lf 128108608643239) (lf 102264245534736)) (node (lf 1302559) (lf 9298023808194401632412) (lf 16443662563) (lf 11678277678))) (node (node (node (lf 13355786375) (lf 16107044931) (lf 13355786375) (lf 13355786375)) (lf 129204227498123) (lf 16174948557) (lf 3375385)) (node (lf 114910844559503) (lf 132504104607889) (lf 14564270233) (lf 3473755)) (node (lf 119307280507029) (lf 106115288719513) (lf 132506789404841) (lf 95667712540696)) (node (lf 35736342749209) (lf 614467) (lf 136905641320629) (lf 15704342563))) (node (node (node (lf 900812294115631238) (lf 131955757547606) (lf 900812294115631238) (lf 900812294115631238)) (lf 15906218155) (lf 981902380739747986) (lf 3162407)) (node (lf 10403094675) (lf 1482805) (lf 14832853197) (lf 3506539)) (node (lf 50031738707987) (lf 1531963) (lf 15906726059) (lf 95667980976156)) (node (lf 1384611) (lf 98531217821732469624815622) (lf 8121131065) (lf 11677769774))) (node (node (node (lf 112709673787531) (lf 128658296356966) (lf 112709673787531) (lf 112709673787531)) (lf 96768768688294) (lf 16443416725) (lf 3211577)) (node (lf 954862087519248530) (lf 16443220149) (lf 1859683) (lf 3424633)) (node (lf 8043618171440365453450) (lf 68723570860077) (lf 1080994218401956012) (lf 95668115193886)) (node (lf 127005875364007) (lf 14564335817) (lf 1990891) (lf 131953610063926)))) (node (node (node (node (lf 1204359) (lf 12885729344) (lf 1204359) (lf 1204359)) (lf 15637815465) (lf 15906480269) (lf 1139544861982818492)) (node (lf 96217938927759) (lf 132503030849709) (lf 136903762043093) (lf 3359055)) (node (lf 118209782145171) (lf 35737953558553) (lf 127558852821158) (lf 117657408552976)) (node (lf 1288047087694561294) (lf 1441187618913452080) (lf 134706483585203) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 14362001486) (lf 11208417415) (lf 11208417415)) (lf 8633913991695816810658) (lf 14027399313) (lf 3522845)) (node (lf 936845489248256140) (lf 32439284441139) (lf 51133398212635) (lf 3514795)) (node (lf 972861642219094152) (lf 106115288703129) (lf 136905372803241) (lf 10201186328)) (node (lf 35736342732817) (lf 630851) (lf 1117027414004367540) (lf 1982499))) (node (node (node (lf 5033287691) (lf 14630559834) (lf 5033287691) (lf 5033287691)) (lf 12684992653) (lf 7852433491) (lf 3375401)) (node (lf 14161207443) (lf 7852171315) (lf 14832803997) (lf 3375473)) (node (lf 102815008792731) (lf 1414163272302936090) (lf 68727060930667) (lf 10469531676)) (node (lf 1482921) (lf 117661167575174) (lf 136905641238745) (lf 16241770542))) (node (node (node (lf 918828891648401546) (lf 138553901154406) (lf 918828891648401546) (lf 918828891648401546)) (lf 1450033) (lf 5839151175) (lf 3506491)) (node (lf 30238650343447) (lf 3825655859) (lf 133056612294818) (lf 3375485)) (node (lf 85837127663781805736280076) (lf 106115557187765) (lf 1657386792527921232) (lf 10603749406)) (node (lf 8486322024707362447522) (lf 14564270217) (lf 1925307) (lf 105565599039546)))) (node (node (node (node (lf 1335443) (lf 16241918016) (lf 1335443) (lf 1335443)) (lf 1400875) (lf 1504245711217672206) (lf 3293443)) (node (lf 783705509597364358) (lf 106114751783057) (lf 14564384921) (lf 3539279)) (node (lf 118209782145159) (lf 35737953443865) (lf 1908841) (lf 128652524994576)) (node (lf 10671571094) (lf 11806208974138999439392) (lf 133605898215603) (lf 639011))) (node (node (node (lf 1122313) (lf 16107044942) (lf 1122313) (lf 1122313)) (lf 3020251149) (lf 1728595) (lf 3473695)) (node (lf 3422724115) (lf 100617462112403) (lf 1558295504352788506) (lf 3309923)) (node (lf 1269787) (lf 136902151184553) (lf 1925227) (lf 126454038577176)) (node (lf 417827) (lf 1679561) (lf 991319) (lf 16912769148))) (node (node (node (lf 11476770955) (lf 16242131034) (lf 11476770955) (lf 11476770955)) (lf 1433647) (lf 14832804051) (lf 3506479)) (node (lf 7748434236364146507923) (lf 12416622771) (lf 9298154428528259072156) (lf 3482023)) (node (lf 120409073885339) (lf 12550824091) (lf 68727060930605) (lf 126454307012636)) (node (lf 30239724216359) (lf 7047028807) (lf 136905574121688) (lf 105565330604086))) (node (node (node (lf 43431850270727) (lf 138554169589866) (lf 43431850270727) (lf 43431850270727)) (lf 62125695688745) (lf 119311441748119) (lf 3408193)) (node (lf 47830836371463) (lf 3691405335) (lf 958565) (lf 3539325)) (node (lf 121506572181645) (lf 103916399665309) (lf 132507057856721) (lf 10604027934)) (node (lf 3288670247) (lf 99740291179273090748661770) (lf 68727329235005) (lf 119859250413626)))) (node (node (node (node (lf 4765048839) (lf 14362001475) (lf 4765048839) (lf 4765048839)) (lf 58827831894059) (lf 62127843434569) (lf 3514795)) (node (lf 1187857) (lf 132504104607917) (lf 16711885013) (lf 3342675)) (node (lf 13745439023113) (lf 106115288719541) (lf 66528037642281) (lf 138548129792016)) (node (lf 18144022470681) (lf 12953551032) (lf 68727597867061) (lf 14630469667))) (node (node (node (lf 84122371432583) (lf 119861129461846) (lf 84122371432583) (lf 84122371432583)) (lf 7315234829) (lf 133605092925651) (lf 3195173)) (node (lf 5570224147) (lf 133602945163411) (lf 68725718605909) (lf 3342697)) (node (lf 50031738724379) (lf 9150449853405433594008) (lf 1630362445917470762) (lf 136349643374616)) (node (lf 1466531) (lf 1630279) (lf 712759) (lf 11677491246))) (node (node (node (lf 11476885643) (lf 15704342629) (lf 11476885643) (lf 11476885643)) (lf 1360112928808026126) (lf 16443449557) (lf 3277107)) (node (lf 99516339626131) (lf 12685090997) (lf 1802456) (lf 3342709)) (node (lf 120407194820747) (lf 35738222026797) (lf 139104396091597) (lf 136349911810076)) (node (lf 100617059377319) (lf 14027399367) (lf 2072819) (lf 119858981978166))) (node (node (node (lf 43432789794827) (lf 16644980856) (lf 43432789794827) (lf 43432789794827)) (lf 35737416605713) (lf 972895731106496662) (lf 3547567)) (node (lf 118207768879251) (lf 101717107957911) (lf 7047274535) (lf 86871082516496)) (node (lf 990895282651873428) (lf 139101174472877) (lf 132506990739632) (lf 16241639454)) (node (lf 7046897705) (lf 7315496973) (lf 1711436585662906428) (lf 131953878499386))))) (node (node (node (node (node (lf 155659) (lf 12885540928) (lf 155659) (lf 155659)) (lf 15637749927) (lf 14027432077) (lf 16980484285)) (node (lf 96216999387275) (lf 62126769446929) (lf 48934106603545) (lf 3342663)) (node (lf 118209782161559) (lf 101167352037526) (lf 128108608413863) (lf 105562780467216)) (node (lf 10551681742394114621454) (lf 9298010295745849426076) (lf 16443662547) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 1982531) (lf 10134610055) (lf 10134610055)) (lf 102816082649227) (lf 14027432081) (lf 3522841)) (node (lf 792713258540826760) (lf 8855234388183685070992) (lf 16711884953) (lf 3490139)) (node (lf 101715094462601) (lf 136902151184567) (lf 136904835915977) (lf 100065759117336)) (node (lf 35736342749201) (lf 680003) (lf 139104933028053) (lf 15704809578))) (node (node (node (lf 900812294652502150) (lf 16242098262) (lf 900812294652502150) (lf 900812294652502150)) (lf 12685025453) (lf 1089990970819895442) (lf 3211559)) (node (lf 12013707411) (lf 3825639475) (lf 16980353243) (lf 3539307)) (node (lf 50031738707979) (lf 33539064487963) (lf 15772442795) (lf 100066027552796)) (node (lf 1417379) (lf 127008023060679) (lf 8121032793) (lf 126455514972206))) (node (node (node (lf 112710479093899) (lf 131956831289446) (lf 112710479093899) (lf 112710479093899)) (lf 96768768688270) (lf 9003002018649834406036) (lf 3359035)) (node (lf 1237015) (lf 16443154581) (lf 13060754226330580041762) (lf 3449251)) (node (lf 8043618172539877081226) (lf 68723570860061) (lf 1135037413930401964) (lf 100066161770526)) (node (lf 127005338427527) (lf 15638077641) (lf 1990875) (lf 16241836086)))) (node (node (node (node (lf 1335431) (lf 126456722931776) (lf 1335431) (lf 1335431)) (lf 12416524425) (lf 1504246261309063238) (lf 3162371)) (node (lf 96217938911371) (lf 106114751783081) (lf 119311441764505) (lf 3408207)) (node (lf 100615985488007) (lf 66524816023607) (lf 1044962122311188646) (lf 119856431841296)) (node (lf 1288046537603203086) (lf 1441187618913452064) (lf 16309313747) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 14630469710) (lf 13355901063) (lf 13355901063)) (lf 8633913990596238000266) (lf 132505178546321) (lf 3359007)) (node (lf 936845489248256136) (lf 32439284424723) (lf 1558296054712647754) (lf 3162467)) (node (lf 972878684850667668) (lf 136902151184565) (lf 1080992019110232232) (lf 117657945423896)) (node (lf 35736342700049) (lf 696387) (lf 1135041812513849524) (lf 1982627))) (node (node (node (lf 2885902347) (lf 126458467762266) (lf 2885902347) (lf 2885902347)) (lf 15906349229) (lf 5704933397) (lf 3359023)) (node (lf 12013756563) (lf 4094107701) (lf 16980353229) (lf 3408241)) (node (lf 120407194837147) (lf 1414162721943142426) (lf 62129722712109) (lf 10469621788)) (node (lf 1482925) (lf 126457260597382) (lf 136905641238713) (lf 136351119769646))) (node (node (node (lf 918828892453707914) (lf 131957099724906) (lf 918828892453707914) (lf 918828892453707914)) (lf 35737416622125) (lf 5839151127) (lf 3522875)) (node (lf 47830836387863) (lf 3825655847) (lf 827491) (lf 3391869)) (node (lf 103914386186389) (lf 106115557187757) (lf 1657386792527921200) (lf 10603839518)) (node (lf 8486285992611741450374) (lf 15638012041) (lf 1794235) (lf 12482797626)))) (node (node (node (node (lf 89070240874630) (lf 136352327729216) (lf 89070240874630) (lf 89070240874630)) (lf 32438747504683) (lf 1712209) (lf 3326211)) (node (lf 783713206245908618) (lf 132504104607919) (lf 136903762043081) (lf 3162451)) (node (lf 6715326495144419672198) (lf 66524816023593) (lf 66528037642343) (lf 131951059927056)) (node (lf 10671571086) (lf 106115557171377) (lf 1099011914909499570) (lf 1335374))) (node (node (node (lf 13745036271623) (lf 1982542) (lf 13745036271623) (lf 13745036271623)) (lf 7315234859) (lf 50033618231379) (lf 3490079)) (node (lf 5570207763) (lf 133602945179827) (lf 14832853203) (lf 3342691)) (node (lf 32437673631771) (lf 136902151184537) (lf 59930565173291) (lf 128653061865496)) (node (lf 811043) (lf 1745097) (lf 991287) (lf 100067235512366))) (node (node (node (lf 10403045515) (lf 136354072559706) (lf 10403045515) (lf 10403045515)) (lf 1360113478899417126) (lf 16443416787) (lf 3522863)) (node (lf 15944596496403) (lf 12685058227) (lf 14832836817) (lf 3539313)) (node (lf 102815008776339) (lf 846779546229620890) (lf 110016382146554406048989228) (lf 128653330300956)) (node (lf 30239724199943) (lf 4899528713) (lf 136905574121656) (lf 12214362166))) (node (node (node (lf 25840603766799) (lf 16242311280) (lf 25840603766799) (lf 25840603766799)) (lf 35737416622097) (lf 119311441649815) (lf 3473729)) (node (lf 47832447049751) (lf 3691307031) (lf 1892455) (lf 3383707)) (node (lf 121508719730837) (lf 106115557138589) (lf 132507057856689) (lf 126454441230366)) (node (lf 3825541159) (lf 99740291233316286277107722) (lf 68726792364093) (lf 12483076154)))) (node (node (node (node (lf 9597689991) (lf 14630469699) (lf 9597689991) (lf 9597689991)) (lf 58827831861259) (lf 44535523123217) (lf 3547567)) (node (lf 82209907429036952849072136) (lf 132503030833297) (lf 14564368537) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 101717107974297) (lf 108807751456828358694338600) (lf 85772107743256)) (node (lf 18144022470673) (lf 12953551024) (lf 13724918087123332661300) (lf 14631067738))) (node (node (node (lf 92919001325703) (lf 14362124374) (lf 92919001325703) (lf 92919001325703)) (lf 11879686315) (lf 118211795902611) (lf 3260709)) (node (lf 3422773267) (lf 6863008549520194945170) (lf 68725718605901) (lf 3359083)) (node (lf 32437673615379) (lf 9150418326558640242840) (lf 1630362445917274154) (lf 138548666662936)) (node (lf 1859747) (lf 47834058006599) (lf 1684412238180040758) (lf 11677581358))) (node (node (node (lf 13624500363) (lf 1982565) (lf 13624500363) (lf 13624500363)) (lf 97318524510375) (lf 14564368533) (lf 3309875)) (node (lf 99516339658901) (lf 12416622741) (lf 1802448) (lf 3211639)) (node (lf 120409073901723) (lf 35738222026781) (lf 139104396091565) (lf 138548935098396)) (node (lf 127005338443943) (lf 14564270279) (lf 2072811) (lf 12214640694))) (node (node (node (lf 43432789794823) (lf 16913416316) (lf 43432789794823) (lf 43432789794823)) (lf 62125695672337) (lf 118761685926038) (lf 3178821)) (node (lf 87421443301511) (lf 101717107859607) (lf 6913024071) (lf 10939924496)) (node (lf 990895282651873420) (lf 139101174472861) (lf 132506990543024) (lf 136350046027806)) (node (lf 89464347826477860678582280) (lf 14027432139) (lf 1711436585126035516) (lf 16241868858))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1eea441c44108f5 0x1c1a442c27b050e 0x2216442870104f2 0x11ea443c3e50775) (w 0x1bdc3174889877a 0x624445c6730c5f 0x223e37b8672911b 0x19ea448c88b0721)) (q (w 0x187433c467b8c3e 0x1b92449c6370726 0x13a428546e58dce 0x225e37b864e912b) (w 0x193a333c6f70ccd 0xc2c1824899911e 0x227610385329137 0x18e244fc6f70d99))) (q (q (w 0x8a413546398c3e 0x228e44b86cc9143 0x18d2452c2790725 0x1d62453c6530daa) (w 0x39c18248a986be 0x16cc2da88409157 0x21ac2dc8848915b 0x50c0c548ad915a)) (q (w 0x1f3c2da87c0915f 0x16d42de87e89163 0x21242db87da9167 0x16dc3f048b39166) (w 0x16ec43548b58b66 0x96245ac8b50fd2 0x1ba432c48b7843a 0x70c158863b0cb3)))) (q (q (q (w 0x22ee089819a9173 0x22f61f085070a61 0x16c245fc3610719 0x226445f45b185c2) (w 0x230e13c88c184ae 0x23162ce83630bf5 0x231e13a851d0add 0x1202464c023008d)) (q (w 0xf3a465c3dd07ca 0x229c0c548cd87ba 0x234616a82be919f 0x15f2469c6670ce5) (w 0x79428648d58a42 0xe44445818c91af 0x236e253813291b3 0x66246ec4a509c1))) (q (q (w 0x40c0ca48df8206 0x40408187da91c3 0x1e6c00b48e3832a 0x1bb2473c08f11cb) (w 0x126409648e98c42 0x1b5434844998206 0x23ae15183a08d23 0x1a4a476c42b09c1)) (q (w 0x23be32a86938d5a 0x23c637786f10ce9 0x19b2479c6f70d41 0x1bc433448f58c3a) (w 0x1a9a47cc63111ef 0x1e7c00b48f591ea 0x23ee47986ec8f3f 0x5a47ec7b5002d))))) (q (q (q (q (w 0x1e3400b47918f22 0xe8412383868f1b 0x186434248ff873a 0xeea480c6430766) (w 0xe7a481c4cf0996 0x186c32949058496 0x241e33b825b0ca7 0x1886310864f04b5)) (q (w 0x5860b1801102c1 0x1a7a0b1c6f70cc5 0x16d4440464f8dce 0x187c36b46639096) (w 0x16dc3ec469f8ae6 0x16f43ea46e79072 0x16f43b849099012 0x1e2400b490b8ece))) (q (q (w 0xc94080812a8f13 0x243e30f8656921b 0x2122488c289073d 0x244e40487db061e) (w 0x1bba48ac1e50611 0x187431b46ef8de2 0x246624d85d8922f 0x18f248dc20703a1)) (q (w 0x24760e186650dd6 0x195248fc28903a1 0x187631b825b0c3a 0xeca31bc79b03a1) (w 0x1ed40e8479b8cfe 0x1fcc2da88008f6b 0x1dc42da877e9243 0x125425388b29247)))) (q (q (q (w 0x1d9c2db877e924b 0x70c30c8642924f 0x190e04781968c33 0x55c494c0f90329) (w 0x24b62d085d89257 0x246a48fc28f123d 0x6e42ec85db0b4a 0x6e40de83089237)) (q (w 0x8a61148264925f 0x205a498c08f0335 0xe6a499c7d50b6e 0x23a43464935852e) (w 0x24de483839091d3 0x1a3249cc1590329 0x10ac481493b8dee 0x24fe37886a2927b))) (q (q (w 0x25063c0893d0ef5 0x1f9246dc33711b5 0x17524a1c7eb127a 0x1a4431a49458b42) (w 0x21024a4c413128f 0x7424a5c8450a42 0x17642ed82e5041a 0xa741cf494d848e)) (q (w 0xc0a4a8c37d129f 0x25344a9c1b9037a 0xc941ce83a1094e 0x118c0bb80e4929b) (w 0xb5c181495585c6 0x2556061895492af 0x2566099813109ba 0x1004262816100c1)))))) (q (q (q (q (q (w 0x7944ab891e8803 0x5bc072491f92a6 0x65422f82e3018a 0xe74080890d12b2) (w 0x794288490d864a 0x255e0f2826a92a7 0x25661b0835f0ebd 0x256e3fc835f0ea9)) (q (w 0x25763ad835f0ffd 0x6324afc5e51029 0x247418d49619126 0x1e163c28016923b) (w 0x392497c92f002d 0x258e062846302e2 0x3923cbc797002d 0x229c0c6496585b2))) (q (q (w 0x10fc23f496784b6 0x7ba4b5c48f12d3 0xf9c29841ef8372 0xb0a4b6c57f0afa) (w 0x211a2c4c2db0b12 0x4dc3aa496f8b72 0x16024b8c7f90eee 0x1b4a4b9c3e507d6)) (q (w 0x10142b449758c36 0x1bde37b86be8ad3 0xd324bbc23f0551 0xcf24bcc367043a) (w 0xcfa19ec341039a 0xe4a1a0c1cb039e 0x241c1c9497b84ee 0x15f4202856692fb)))) (q (q (q (w 0x2606108897f8b02 0xe3a35fc88f0d7d 0xb741c3498391e2 0x105c2bf8844930b) (w 0x2626469834a930f 0x1ba4307498b871e 0x70c004863b131b 0x2646136857e931f)) (q (w 0x3924c9c21d04b9 0x22641c8499588be 0x183c004499784b2 0x1bbc367460f8c22) (w 0x266611f822e8c23 0x19a44cdc6f10ca1 0xc34187873c8cd3 0x234e469834c933b))) (q (q (w 0xe6a0f6c1b903d9 0x72c0e682a3070e 0x200410e87ce933f 0x187e30f866e9343) (w 0x1bb2337c3670ea5 0x227c34649a38cce 0x1b4c30d86768d1b 0x16b622e85ac8c37)) (q (w 0x19ac369c6d50d85 0x9041238266913f 0x269e1008266934b 0xd324d4c21d0a7d) (w 0x1b0244fc53f113e 0x15e42b249ab8de2 0x228e45182588af3 0x1a5a360c99b0d81))))) (q (q (q (q (w 0xfb405846978dd2 0x1f2c13b87169337 0x26be12a8279135b 0x17fa4d6c8851359) (w 0xc4440b49b18a9a 0x26ce2a685708623 0x26d60f782030609 0x1d2a4dbc4c50775)) (q (w 0x122c26e49b986ce 0x11fc22d83ba9377 0x11f24dec4031196 0xaa24dfc43f0916) (w 0x83429849c1839e 0xeea4e1c57b0afe 0x177440a49c588ba 0x122c24883ba938f))) (q (q (w 0x272e25183ba9393 0xc224c8c54b1321 0x72c1a149cd8556 0x274622a83ba939f) (w 0x17542ed82e10b5d 0x26de26189b693a7 0x6524e3c9c71031 0x275e18489d5819e)) (q (w 0x176a4ecc5990ba9 0x14ba4edc30b0a2a 0x27762ea85d90422 0x9aa4efc20d0bb5) (w 0x93c48249e18456 0x1a7c32b49058ad2 0x1a7e10181ee8caf 0x5a4dac9b50611)))) (q (q (q (w 0xb741cf47238e46 0x11c05449e38742 0x279604280ad0542 0xecc004898d0cfd) (w 0x36406b8039006e 0xde0d4811f0242 0x263a01cc2d70739 0x137206cc2ad055e)) (q (w 0x263623f867f88aa 0xcfa0e2c1c5002d 0x279e1cf839d0412 0x65a4f4c42b0775) (w 0xaec18449eb810a 0x138420184dc93db 0xed41dc84ab13df 0x65c064819893e3))) (q (q (w 0x240648081c293e7 0x27d626f83e509b9 0x1d424fbc3e709c1 0xeea4fcc83d027a) (w 0xf7c1e640438086 0x27f6220847e93f7 0x6224ffc29504cd 0x1bc43184a0181de)) (q (w 0xd2c47c818a9407 0x137a502c361034e 0xf742884a07884e 0x23e41a64a0987ce) (w 0x2836249847e9417 0x159a507c36b071d 0xa8c2be4a118812 0x28562a6853a9427))))))) (q (q (q (q (q (q (w 0x83c01283e3008d 0xf8e2908580804b 0x1a8a50bc1430311 0x12cc50b86a39406) (w 0x127c1dd4a038286 0x12744e54a19894a 0x27a621289e89397 0x286e1f981390965)) (q (w 0x16042bd824b1421 0x1b0c36a86a4943b 0x287e2a084af0d87 0x25cc2be85610775) (w 0x17ac2f284469443 0x289609b81889447 0x289e37c819f0e3d 0x2c4056801f008d))) (q (q (w 0x269e4d3826a9453 0x28ae0f085250a19 0xeca516c3710739 0x23c42ff46858d0a) (w 0x28c62ba85d4945f 0x1d12519c67b141d 0xbc23f4a3586ce 0xd9c1a54a3788f6)) (q (w 0x28dc1e7847a9473 0x28f624989dc9477 0x7ba51fc49309b1 0x29061818305005a) (w 0xc1a521ca3109b1 0xc8c1814a458412 0x29260668304948f 0x14a4525c1e10a19)))) (q (q (q (w 0x15b430885f8949b 0x143401883cc949f 0x1454529c50b14a3 0x142c44e851294ab) (w 0x295e29085d4913b 0xd3a52cc0c10961 0x81c2974a5b8286 0x297e20b84de94bb)) (q (w 0x12ca530c0790ec9 0x1a0c1d94a638286 0x29962498a3a8d07 0x1a9a250c4a10bb1) (w 0x223c35046a78d5a 0x1ab62d987c68d43 0x1382447c48b1475 0x15ea533c4df08b6))) (q (q (w 0x1e40c54a698a42 0x29b6186839294d7 0x29be03c89490315 0x1762538c0790e01) (w 0x8144644a73864e 0x23260638964840b 0xb0a275c1bf09d5 0x6e40f542c3837a)) (q (w 0x13b60df84ec83d7 0x8b2160c1bd0581 0x6ec117422d8376 0x7c60dc81f0845f) (w 0x234215fc1bd057d 0x6f42c448d1837a 0x25961c489ac8b13 0xf124ccc1bb1331))))) (q (q (q (q (w 0xe941fb43c58746 0xfd61d283f487ef 0x167a28fc4f10a3d 0x6d4158459f89ea) (w 0x155e27985568563 0x76a21dc3a70875 0x6dc27341db8362 0x139e07e896a836f)) (q (w 0x22e24b5c08f13c1 0xe5c48f48b9836a 0x26b626684dc923f 0x285a200c4d10801) (w 0x185400449e18346 0x185e30b80088c2b 0x70a004c6130011 0x18f40e146138c76))) (q (q (w 0x18f631f81c28c77 0x7fa0e1c6410385 0x1a041d941ff8c9a 0xf6e34483da8767) (w 0x16fa31fc6df0b7d 0x1bc431545bf8dc2 0x188e36a86228c57 0x18b2313c67d0c4d)) (q (w 0x1ba4357462d8cfa 0x191637486448c83 0x196a326c6eb0d61 0x1bac004465b8dd6) (w 0x18ee375863a8013 0x1aca1d9c6eb0765 0x1b2c364467d8d96 0x18f6365863c8d03)))) (q (q (q (w 0x1852344c6ab0d35 0x1aac34146158d56 0x192e338864a8d07 0x185a330c6710cc1) (w 0x6e400b46178ce2 0x7260e480168373 0x5a0dfc1bf002d 0x6f400b41bb8376)) (q (w 0x71e0e38016837b 0x5a338c793002d 0x1e8c00b469b8ec6 0x1abe3d780168d57) (w 0x5a358c7ab002d 0x1ecc00b46b38e86 0x1b2e3d380168d93 0x74200bc6ff002d))) (q (q (w 0x4c0e8400f801e 0x5600a81d08027 0x6de27783a9036d 0x15e20e8c2071179) (w 0x102c2004579880a 0x1b5649f868e8803 0x28e236fc8f70695 0x16e43e046e1827a)) (q (w 0x2782375c7c70dd3 0x2342378c6d70c72 0x223c37546ff85fa 0x114c33f46eb8776) (w 0xc22375c3bb0dd6 0x3c0de47438052 0x12ec26f47638026 0x1e8e1af838e8f27)))))) (q (q (q (q (q (w 0x1ba2356c6ad0f9d 0x1bac3e389ef0926 0x1a2432f46ad8d5a 0x17f2374c2b10876) (w 0x1bae25d84d1146a 0x1e9e15886150cbd 0x62a36fc6df0c61 0x1ebe20a87ab928e)) (q (w 0x1c43d9c135032d 0x16041258566917b 0x105c27049e18af6 0x11ec1de840f146b) (w 0x15343e58a571162 0x23cc34886ed0bfe 0xd9c09e84b30d4a 0x133422a84610e8a))) (q (q (w 0xfcc3dc84bb08b6 0x17fc47d84b29473 0x29d61b384c1027a 0x66428882ff0741) (w 0xef4038851504da 0x103c208856d0ae2 0x1b144d586930d9e 0x122c4e588b094ef)) (q (w 0x29ee2d18a5694f3 0x52c0cb805102f5 0x29fe1bd839e94fb 0x1efc51c8a7909b9) (w 0xeec35685e50f92 0x1f0c2f485dd0fa2 0x29c42084a398bce 0x286e2608a1a94e3)))) (q (q (q (w 0x14ec1de84e51139 0x1b3449d86f7081e 0x105c21388850ae2 0x15b42728a5494f3) (w 0x24ec4d586cd142a 0x111252ac54d0d1e 0xb8c0714a81819a 0x6540bd817f0186)) (q (w 0x2a0e2688a0685c7 0x1efa542c6110bf5 0x7ec45c4a8787e6 0x2a2e30b869c9513) (w 0x3c3c24a8d8876 0x1442547c013002a 0x1042548c51503a6 0x340b247ab8f56))) (q (q (w 0x1e421087aa9527 0x105c2138a70952b 0x179454387c894e3 0x22e40e981fe952f) (w 0x39c05d811d0612 0x1c940d4803702d6 0x22c42e287b7092a 0xaac2ce87010b6e)) (q (w 0x145413682a5043e 0x15fc1a6834b0dd6 0x18b430f86ed143a 0x1aa447987cb0c4e) (w 0x29d425985510a9a 0x1e0c3de87c5152e 0x1f3c2f287c907f6 0x4f420184090976))))) (q (q (q (q (w 0x1ee4268874506ce 0x12142ee87d10bd2 0x22fa08eca3913de 0x15fc375826d0b8a) (w 0x23cc3e5867b0dda 0x29d4259854d0d52 0x102425d87cf150e 0x13443a2813d0806)) (q (w 0x7fc08e87ba83ff 0x1f442f287c91472 0x4762f487b90bba 0x22720ffc1a31529) (w 0x52c27280950056 0x44c0cc82e3142a 0x7fa1fdc54d14ee 0x1c941fd87650286))) (q (q (w 0x16dc3db89ef092a 0x29e453a88b10e8a 0x1f2c3df854d07e6 0x109c20384250e02) (w 0x28e41dc86ad082e 0x17743e885e50f92 0x4743e785e90f72 0xc1208ec11d09be)) (q (w 0x1e120ffc2bd0212 0x6640a580c9021e 0x1d9403887b705c6 0x295453884110b7a) (w 0x27bc25384930f82 0x105c356811d0772 0x29d43a284070806 0x17a43dc87bf07e6)))) (q (q (q (w 0x28e421287cb0a9a 0x17943e485dd0fa2 0x1bae2908a1c87f7 0x1f2c2a68a8714e9) (w 0x137c26887450dd6 0x226a392c7d10f92 0xfec39247458556 0x17742f487b9023a)) (q (w 0x47651c86ad0bca 0x1f0a1fdc2010605 0x120a08ec11d0bce 0x127453d46ad8796) (w 0x9b41ac839e8e4b 0x1e0e0cf8a6e8ecb 0xfcc2fc88e9081d 0x152c2bf47858a9a))) (q (q (w 0x1f323dcc26d0bfe 0x19ec1ca47c5823a 0x39c24043958dea 0x23a601481b89137) (w 0x66251cc2ab1155 0x154c4804a558112 0x91c15345538aaa 0xe722aac3a1073a)) (q (w 0xdbc1cf490186b2 0x16642ec4a71853a 0x29e630d857294ef 0x13042584a878726) (w 0xc941ce4a978272 0x5fc06280e29533 0x120a54ec1831537 0x40c23f4a9f8056)))))))) (q (q (q (q (q (q (q (w 0x2a8e2a685f89543 0x120423d80cd088d 0x2a9e152839e954b 0x15f2554c3c70a15) (w 0x1602555c57f07ce 0x4543564aad854a 0x2abe30c86bc8d5b 0x1432558c3c708f5)) (q (w 0x1202559c51307c2 0x27a426f4ab58796 0xc5c141838c956f 0x17f42ce859b0aa6) (w 0x255409945538bfe 0x2ada4aac39d0262 0xf745524ab99376 0xf1c5524abb876e))) (q (q (w 0x148c4f04abd876e 0x29842084abf876a 0x1a943db86910226 0x1f241f984af0b6e) (w 0x1f0c2d987c7112a 0x1c0423d84350882 0xf9c21683dd1196 0x137427084bb082e)) (q (w 0x1f3408e84910f9e 0xaec18147019162 0x29864a384109163 0x274a560c6190db9) (w 0x44455a4ac3876e 0x2b1e193839a958b 0x1434285803103d5 0xc1c16a82c29593)))) (q (q (q (w 0x43c0f48acb8612 0x2b3e29583ba959b 0x123624b848d0775 0x2ad2554c5271551) (w 0xf7c5294ad1822a 0xcdc1d04ad38a16 0x2b5e23089d295ab 0x221a56cc52114ae)) (q (w 0x274a443c45b0806 0x15ea56dc3b70a56 0x8245474add8ab2 0x2b861b0838e95bf) (w 0x175a571c3610721 0x274a572c5a90642 0x142a573c3b707ce 0xc842ec4ae98a2a))) (q (q (w 0x2bb617285ae95d7 0x14a4577c3290bb5 0x1f161db87c495e3 0x2bce29781cd0b5d) (w 0x2b7257ac5a71549 0x16945754add93d2 0x260e4c185fc95d7 0x62257bc3e5157d)) (q (w 0x156c56f4af981da 0x27da56fc57b0b02 0x1c043e6811d0946 0x293c27d87c693ef) (w 0xf742a687850a16 0x17942c284e10f92 0x27dc2ea85990fa2 0x1c043e6811d0946))))) (q (q (q (q (w 0x28d43e685e70f86 0x1c043e6811d0946 0x169456f89e08f0b 0x27a429585d50bb6) (w 0xed43e287850f96 0x1c043e6811d0946 0x1c0425184dc8f0b 0x1e143e6811d0976)) (q (w 0x14ba380c7cd0bba 0x16ac2ec4785841a 0x1f0e22b83ba8b57 0x1f161be8379151d) (w 0x7aa3e3c2c71171 0xc9c1ce41eb8052 0x1a0c36d859e8f93 0x1f2e31c8a168db7))) (q (q (w 0x11fa3e8cac10b3d 0x11fa4f0c443021a 0x8242c049f78886 0x2a3e16b82be949f) (w 0x111a560c24f073d 0xfac44e4adf88a6 0xce42ed4afb8a16 0xca42eb43398a52)) (q (w 0x5240c94afd8a52 0x2c06084819495ff 0xd32380c7010f7d 0xaac18147bf91ea) (w 0x1f163e2839c91eb 0xeea581c5a90bb1 0x128c4814b0588c2 0x1b12583c4e109be)))) (q (q (q (w 0x10242bd46938d26 0xcd42ed4b098776 0x2c3622e85ae9617 0xb942eb4b0f8bae) (w 0x2c4e08081989623 0x12c258ac1290305 0x29dc2fe4b17827a 0x2276274889c94ef)) (q (w 0x2c660d081970ecd 0x2c6e1c785c50bf9 0x120258ec1490f11 0xc643f44b1f892a) (w 0x2c8e14a82689643 0x99a592c3670bfd 0x52c58e4b27842a 0x2ca630d89b2963b))) (q (q (w 0x17f2595c89904b1 0xb461b4838f05a2 0xda61b088d315c5 0x2cb626884cd0775) (w 0xc4e1ad8313071d 0x2cbe00a80130f11 0x2cc63f188950fcd 0x1f9a597c00f165d)) (q (w 0x22c1344b338bca 0x2cde14c8266966b 0x1f9a59cc28d04cd 0x1f8a59dc7dd0bce) (w 0x30445c4b339666 0x9a44cc826a967b 0x2d061178264967f 0x2d0e3f385dd0fd5)))))) (q (q (q (q (q (w 0x2b7624e8add1395 0x2a025a2c14d032d 0xa6c53f4a8188a6 0x2d1e1bb839c94ff) (w 0x2d261bd8377165d 0x2c410983ef1451 0x2d3610381f09697 0x2cba5a7c1df04c9)) (q (w 0x1f9a5a8c36f06da 0x9340364b538bd2 0x25e25aac17b02fa 0xccc5974b57827a) (w 0x4e40c54b59865a 0x25e44d189b096b7 0x2b5c2ea49a386ce 0x274c57989dc95af))) (q (q (w 0x72c146896c95e7 0x2d7e487825896bb 0x228a32bc65704b5 0xe42451c9b3043a) (w 0x2b7c2404b6191a6 0x2d9606581bc96c7 0x2d9e135805d167d 0xf3a49cc10b1271)) (q (w 0x120c23f83df87be 0x263e119898e96d3 0x2b8a0e1c27f0385 0xc1a13fc2871652) (w 0x179c4234b2983ca 0x6ec0dc826a96d7 0x2dbe334834c96db 0x2dc61af81ad0721)))) (q (q (q (w 0x14fa5b9c6690691 0x42c0ca46c18d82 0x1cbc085872296eb 0x2de61e383ba96ef) (w 0x6640ae81110d5d 0x9ec3824b7b832e 0x1664542856e96fb 0x2a162ed85d90a2a)) (q (w 0x95a5bfc27914d9 0xf842404b819132 0x182c5764b8387d6 0x11fc01583de8c17) (w 0xac28943df8906 0x34c23f4b858052 0x10fc22d847e970f 0x43c08488e4887f))) (q (q (w 0x2c008811a9713 0xd240e988f49717 0x23d6487861f04ae 0xc1c181810f16c9) (w 0x2e3e2768512971b 0xd225c8c5210a19 0x662156c2ad06c6 0x3140ca4b9380e2)) (q (w 0x4244ea8304818b 0x94e1298012972b 0x5aa5cbc14b032d 0x29ba06bc13b01ae) (w 0x20c37e413b8842 0x1dc3854b9980f6 0x15ca5cccb990ede 0x5340ca4b9b8842))))) (q (q (q (q (w 0x1dbc09b874e973b 0x4dc3ac4b9f8fe2 0x1daa5d0c7fd0ef6 0x20525d1c8070106) (w 0x1aba5d2c719052a 0x3a5d3c013001e 0x1d8a5d4c28f0512 0x8ba5d5c28f0512)) (q (w 0x9925d6c2650482 0x6e4009800f0376 0x1e325d7c013001e 0x6625d8c013001e) (w 0x2ed607f8bb38122 0x99c132805711d1 0x2ec600a8bb091d3 0xb061ab85e90581))) (q (q (w 0x111a5d7c015175d 0x1a6a25cc4b908aa 0x10425dbc00f0026 0xfcc4d98bb98d1a) (w 0x2eda5dec4211777 0xe544d84bb7802a 0xe561b581ad0982 0x3c00980150f21)) (q (w 0x2f0614688e8977f 0x7225e1c0910f21 0x2f0a5e2c08f0122 0x17a43f64bc3811e) (w 0x2f2655983cc978f 0x20425e5c4e90a25 0x13a4286495f92be 0x8241018264979b)))) (q (q (q (w 0x2f461de8512979f 0x66a5e9c4550889 0x2d4c3e94bd58122 0x2f5e0f1826a96a7) (w 0x5925ecc6ad07bd 0x44c0cc4bdb8882 0x2f7e1f98a7497bb 0x16025c1cb830a61)) (q (w 0x9041cf4be193d2 0x2f962a3851297c7 0x6da0e1c6830385 0x103a5f3c6190d6e) (w 0xfcc2084be987e6 0x2fb60a48b7497d7 0x134426f84070305 0x2fc62218b6897df))) (q (q (w 0x5a0abc15716e9 0x2dd6048808d011e 0x2f525f9c5e90e31 0x44c4974bd58222) (w 0x2fde0f1830897eb 0x2fe61978335001d 0x44c0428089125d 0x2ff62f4844697f7)) (q (w 0x2ffe240802b0335 0x120c240845317f9 0x13744f784d497fb 0xd5c06582c09803) (w 0x76c32286b89807 0x4c44ca812a980b 0xe7201fc0ff007e 0x102c036499586da))))))) (q (q (q (q (q (q (w 0x1352603c17902fa 0x27d4604c3b5076e 0x303619a83a09817 0x1372607c54d0ef1) (w 0x45a608c4bb090a 0x9a2609c47f146e 0x143260acb8503ce 0x305e2f685e909da)) (q (w 0x3066213842d0775 0x306e013802d04d1 0x297260ec9cb0bb1 0x307e2eb85d907d6) (w 0x11741db8a5d0bb5 0xc0a610cc1f0b5e 0xcac3b3425f84be 0x308e3b889230b7a))) (q (q (w 0x2f3c1348059045d 0x309610482030396 0xe6a613c5170add 0x27a455f4c2986e6) (w 0x14b45274c2b876e 0x30b64f484d8949f 0x290e4818a430c19 0x12ca617c3f30ee5)) (q (w 0xc9c1d04c3187e6 0x13742308c009867 0x2a9400683ce986b 0xfac2994c37888e) (w 0xac261cc5d30422 0x192432f81db0382 0xd3400c80bf0c2a 0x199c12b82590692)))) (q (q (q (w 0x8741c68673112e 0x964025834c8383 0x19cc025c8970cce 0x70610e838d0382) (w 0x14f2025c21d0095 0x73c1c2465f843a 0xc9c18143838706 0x30ee127896c870b)) (q (w 0x2e3261ec3270bb5 0xc8c1d04c3f8372 0xeea621c28f1883 0x4244eb4c4593de) (w 0x13741f38b0493af 0x176c582c4e113de 0x34c1614c478bb2 0x10ca2c6c2db0b1a))) (q (q (w 0x1364624c3b70772 0x21d24e9cad713a6 0xb6c1814c4b87e6 0x11ec1f08a3a989b) (w 0xa241be839a989f 0x314e02c826498a3 0xc1c18180cb0585 0x132c2b2860c98ab)) (q (w 0x17943be44cb8772 0x315e1f480448acb 0x31661bd8377176d 0x23b2629cc5304d1) (w 0x2e6262dc3b51432 0xd441814c5d8862 0x42c5b64c5f98aa 0x318e296897e98c3))))) (q (q (q (q (w 0x76a57cc19d15f1 0x1aec32283b3000a 0x13c40fc851f0d72 0xa8c14e8b2e800b) (w 0xa6c1508b2e8767 0x31964e484e08d77 0x319e4f48c19054d 0x1e22634c0830fb1)) (q (w 0x15e2635c0f901fe 0x11d454045798496 0x182e230860a88eb 0x2e2225cc0d10971) (w 0xc945ac4a818226 0x2e260808c6a96b3 0x29523b1c0150ec5 0x4545fb4c6b81fe))) (q (q (w 0x2aee1f28aba97ef 0x2b3224bc4971579 0x13d436d4acd801a 0x2f660138bd88db7) (w 0x318a01fc1cd007d 0x2c4f24c638396 0x25c005809893cb 0x2662f78bfc812f)) (q (w 0xe5201fc00d007d 0x9c54f4395850e 0x2ff660c84da953f 0x301a2a1c54309d9) (w 0x441bb80dd0292 0xcbc588839c81bb 0x22542748a50980f 0x29460058a92912b)))) (q (q (q (w 0x2d32549c3410735 0xe6a636c0310a0e 0x8ba637c31d06f2 0x31c61328c53048a) (w 0x159a639c9cb14e5 0x272c2704c75876a 0xfe61ff83f898ef 0x7ba1ffc2d70609)) (q (w 0x15f2161c2c3001a 0x16445c24c798c0e 0x31f6013830698f7 0x202a63acc750a61) (w 0x5245804c7f8bce 0x320e0f28c1e9903 0x2f0c08482bd0611 0x2efc11081c69787))) (q (q (w 0x6e2642c2b7057a 0x151c2764c878026 0x143455985329913 0x322e126839e9567) (w 0x1362646c5e710ad 0xedc1dc84550866 0x32460808194991f 0x147a01bc049006d)) (q (w 0xef42884aaf955e 0x32562ee8c549927 0x30fa64bc05313c9 0x78c0dc4c3f821e) (w 0x2340cc4c99971a 0xc7448f839c9937 0x327e15a8302993b 0x32862eb82db0609)))))) (q (q (q (q (q (w 0x2db2651c3790739 0x2ea40098ca5802a 0x1aaa653c289051e 0xa245d48013002a) (w 0x543644ca9851e 0xc9c655c00f0026 0x32b61048289063a 0x144a657c9b31031)) (q (w 0x17746574bc99792 0x5740cb4caf8d9a 0x32ce04781989963 0x298265ac3f30a81) (w 0x61e0c38a6187e6 0x1f7265bc3ef008d 0x17b42764cb98bce 0x32f608383049977))) (q (q (w 0x27222a0c6c30a81 0x545d346c389a2 0x4c00a81be997f 0x7945594cc1801e) (w 0x331615987629987 0x4c663c0150371 0x332e22b85ae9993 0x333638c8421106d)) (q (w 0x333e3ae84c110ad 0x334619a828f0735 0x29da669c46115e5 0x18444d94a778dde) (w 0xacc1ab46119362 0x5441ab4cd586ea 0x15c34d4cd786e2 0x33662f487688d37)))) (q (q (q (w 0x176a63ec02918f9 0x1a6a66dc3e707ca 0x9ec37e469b804e 0x31d663a897e99bb) (w 0xc0a66fc10d0609 0x7846624ce183ca 0x30f2671c305060e 0x17943bc4ce5961e)) (q (w 0x176a674c77d19cf 0xcd429485d7161a 0x1374105895499d7 0xcd42eb4ced8742) (w 0x33c60898b2899df 0x175c677832f1981 0xc841948cc099df 0x33d65b7825899e7))) (q (q (w 0x2dda67bc49309c1 0xe325bbc4690222 0x11c40c64907920e 0x4c00786ca99f3) (w 0x22641c64cfb802a 0x3c0dd489984b2 0x3c3cb4cfd802a 0x1d4a67fc0150026)) (q (w 0x62c4578d01826e 0x87436088b69a07 0x34162908ac88d83 0xdf400a85dd174d) (w 0x175a5d3c39d06f2 0x2e9c1ce852d0c06 0x341e2d085d6974f 0x340244fc21d113d))))) (q (q (q (q (w 0x240c26e4d018286 0x15f429585d31a13 0x290a685cba7072e 0x173e2e7852b0ba6) (w 0x175430684d70af5 0x174430084dc9487 0x2e9c68585cf1486 0x169c3048c2c8b9f)) (q (w 0x173c2ae89cb0baa 0x15d448184e28c13 0x15744e586090a56 0xfcc50145758b9e) (w 0x18264e88a368b9f 0x21a24e8c07b106d 0x3b43974a378b76 0x8743f140f781ee))) (q (q (w 0xb8465f4a438fa6 0x284c2be860d053a 0x14c0364ba78bba 0x137a036c18302fa) (w 0x50c3a04d0b8af2 0x4e43a44d0d827a 0x1c9c07787da9a1f 0x2fac3ec40f781ee)) (q (w 0x342c1cf4d118fc6 0x31e25d3c5df174e 0x229c4574397872e 0x3c3554d0b84b2) (w 0x15ea689c013002a 0xe5c5d38605127a 0xe5c63c839a872f 0x343462e8cf4927b)))) (q (q (q (w 0x23bc2084ba7843a 0x4c0b24c7984b2 0x31e403889f3032e 0x105c67f83f3174e) (w 0x181c5d8857b043a 0xe741ac837f06f2 0xa7414b85e10f8a 0xe5c49e826d0546)) (q (w 0x178442a88710bc6 0x342a1cbc5dd0bbe 0xf94441460780ee 0x4dc57c47c587ba) (w 0x24f622e85b09107 0xe425d3c0270329 0x6941c74cf584f2 0x7e428f4d15861a))) (q (q (w 0x14a45854d1789fa 0x259e04189669a33 0x346e13b807712c1 0xac42cf86610db9) (w 0x16f442342cd859a 0x311e2538c468cc3 0x28e1f480a30089 0x94e02c805104a5)) (q (w 0x26be4d788851025 0x30d626e86011869 0x197a517ca2f117d 0x134450c4d1d8a9a) (w 0xe7a68fc4950ea2 0x314c5c64d21852a 0x349614d839e9a47 0x273a1e0c3c10825))))))))) (q (q (q (q (q (q (q (q (w 0x1efc25949cf839e 0x349e31786248f7f 0x34a60a180770315 0x1dc2303c21d0c0d) (w 0x2a040ca4d2b80ee 0x34be0a588e49a5b 0x34bc0cb4d31976a 0x2dce5b982569a5f)) (q (w 0x34ce2fd859d17cd 0x95c12c801903b5 0x5460a888e49a6b 0x34d269bc1491251) (w 0x17ea69cc6130c8a 0x2340cb4d3b8b8a 0x34fe2f3883c9a7b 0xf126a0cb851791))) (q (q (w 0x52c4f543c58d0e 0x350e0a0860e8d0f 0x17626a2c5210bad 0x26441c84d47894e) (w 0x10c42bf49918bfe 0xa3431b4d498e1a 0x1a845314d4b8526 0x10c42c04d4d871e)) (q (w 0x35462668c189a9f 0x35562708d5389ba 0x1d446abca831432 0x35660d381a10e1a) (w 0x1d426adc1a50e5e 0x1374270870d1aa2 0x1cbc0d381a1094e 0x285a6a8cd15071e)))) (q (q (q (w 0x199c1a582f51ab6 0x22cc6a886730c5e 0x35460a183610fb6 0xbc417686df142d) (w 0x3544186872f1ab2 0x1f6c2f3883d0286 0x211c3b8880906c2 0xa1c5cd46df8fe6)) (q (w 0x1cbc69b87509aa3 0x1c3447281af035a 0x34de0468091011e 0x2bfa6acc05d11c9) (w 0x16ec4204aff81f2 0x311c3974d5d8fb6 0xc2c4898d5f861a 0x99c60d8d589ac3))) (q (q (w 0x9842884d598192 0x10844a588450b02 0x104445983bd082e 0x1c3441683f3082a) (w 0x13dc41e8071011a 0x14e42594d639276 0x129c08d4d658bfe 0x6640cb84dd0192)) (q (w 0x9ac0f38d650976 0x22cc3d9834d042a 0x199c47986ef1ac6 0xd841c786730cea) (w 0x20243ed8d61107a 0x35742f288430bce 0x1cbc69887509ac3 0x65c06481af035a))))) (q (q (q (q (w 0x26ca698cd370332 0x19dc25d897514be 0x15341b088bf145e 0x23940a5838294bf) (w 0x1cbc0928bb505d2 0x244c1868a850b4a 0x18dc2a68a5f0616 0xa641458291108a)) (q (w 0x35641368d310e1a 0x34dc0cc81970192 0x1f6c2f288431ac2 0x1fcc40483610be6) (w 0x27a26b0c8470dbe 0xdec31b4d638e4a 0xd340388b269acf 0xccc31b4b278316))) (q (q (w 0x35a61cf83a106f6 0xddc6b5c32d0739 0x2c9a6b4cd691adb 0x15ba6b7c6390c3e) (w 0x145439780f70de2 0xcbc54285d7094e 0x18dc2a688b30b4a 0xa5414488450e1a)) (q (w 0x1bc61368297051e 0xe7c4f18c0d1acd 0x1d4450d882c950b 0x35bc35488b3150a) (w 0x20f40a188430de2 0x22ca378c5e50bce 0xa3c1448637065e 0x1bc41ac839f073a)))) (q (q (q (w 0x1dc46b086f18fe6 0xa3c14486369ae3 0x359a6b9cd691ada 0xe846128d6786ee) (w 0x35c44234d75873e 0x35de47c818e9ae3 0x35b43a84d79869a 0x18dc0d1819f0e5e)) (q (w 0xa3c14a82890e1a 0x35f656a88b29af7 0x35843b88d711af6 0x1d442f28d749aff) (w 0x35ec6bf872f033a 0x211c6b88d610ee2 0x35d62f288429ae3 0x130430884211059))) (q (q (w 0x179c2f2883d1086 0x1fcc6b6875106ce 0x1c3414b884504da 0xa3c1448637052a) (w 0xb459f4d7f9ac2 0x6640a5811b005b 0x360606e8bc5032e 0x1d4453a83f31059)) (q (w 0x20f4421854d1b02 0x1fcc6bf85e70bca 0xa2431b82951ae2 0x358414b8845051e) (w 0x35fe1978b469ae3 0x261a6b8cd71108d 0x1a4437684111362 0xfcc25986a511e6)))))) (q (q (q (q (q (w 0x26942608071105a 0x18dc3a889f9049e 0x20f44218c251ace 0xd643f985e70bca) (w 0xe7c1d089e3108e 0x13824c3cd611ae2 0xa646ac49a59832 0x34c40cb81990e1a)) (q (w 0x23c5b24d619a6e 0x35c65da8195032e 0x99c6c0c26d0721 0x199c5e2805d0ce6) (w 0x33c1a582bf11ca 0xaac6b88bb5026a 0x1fcc4048361130e 0x24408d4d838dbe))) (q (q (w 0x4d40ca81970196 0xe3c33986670696 0x1f6c6c1872f061a 0x20241b089870556) (w 0x2d926c1c6df0fe6 0x35c45da81990296 0x13044d88d749ae3 0x57459b883d108a)) (q (w 0x35c45b2875100ba 0x199c3768199176a 0xaac0cb81350696 0x22cc5418c1c9ae3) (w 0x35c439781ab0ea2 0x33c15f88d105b6 0x34dc69881970e1a 0x20241b089871b06)))) (q (q (q (w 0x1b7e42386df0fe6 0xa3c14482d50c6d 0x1b7a60ec39f073a 0x1bc642387710de2) (w 0x22ca69fc1431a7d 0x35f43974d71950a 0x35ec6b88751033a 0x1bc636f87710de2)) (q (w 0xb5c15f80cb13a9 0x1bc436f8987183a 0x18bc3338b268dbf 0x1b7c2ee884a8de3) (w 0x261e12481788dbf 0xfbe1f783e90b01 0x211a4eaca1909b9 0x177442346df8dbe))) (q (q (w 0x65c07c88e6983b 0x127426e48e7832a 0x2ed46974d71956e 0x35640cb4aff95fe) (w 0x23c0a488e49a5f 0x239e5da8aff11ce 0x60a57fcd2f0331 0x127c60c4d2f88be)) (q (w 0xd2a6acc4dd09be 0x15e26bdc38f05da 0x15e626f860d0bbe 0x211a6bec37d0c6d) (w 0x36164218d838bca 0x361e12b82f30691 0x35d2510c45d1441 0xfcc44f4d75843a))))) (q (q (q (q (w 0x252c3928be09b13 0x361a6c5c841108a 0x2dca6c3c8970cce 0x19cc45f82ed05de) (w 0xeea5b9c3611b0e 0x15fc4b98d878812 0x2adc6c7c4e11b1b 0x1c342188d9194ce)) (q (w 0x2114460826d04ee 0x87442581d91186 0x6dc32f48c39086 0x185430986b50aa2) (w 0xd2415682af0c1e 0x75433386f70096 0x22fc460867303ae 0x2ada025c21d06c2))) (q (q (w 0x10c42bf8a671b0e 0x9dc422870d1856 0x2104025826d04f2 0x244c6c188431186) (w 0x1f6c3cc883f103a 0x1b7c42588090f82 0x29dc32842ad8fe6 0xc2c6af42af84ae)) (q (w 0x137425d82ae8c1f 0xc2c186872f094e 0x160a157c3611182 0x129c204840b1696) (w 0x10c427084df1396 0x9e413b88450e1a 0x183c025458384da 0x8742c182af03b2)))) (q (q (q (w 0x20241568d831086 0x1f6c3cc883f103a 0x1fcc42586df0f82 0x76609f8d428097) (w 0x184c0ec8d77069d 0x75c17b82f303aa 0xd1c17a818e83b3 0x299c6c684de855b)) (q (w 0x20c41642af854a 0xbdc329825c868f 0x183e1a68d790cd6 0x23dc48b82ad069d) (w 0x76412e86510caa 0xd1c307836506c6 0x1f6c3cc883f103a 0x272a0ecc7711a7e))) (q (q (w 0x35d40ec42ad898a 0x1fcc36f884b0f82 0xcbc1ce41d9908e 0xa8c14e8d670c6e) (w 0x33bc5644347950a 0x252c46a82a3053a 0x26c42cc854b108a 0xd8e42085fd0bfe)) (q (w 0x29a307c9cb11d9 0x46c126870d0042 0x6644f9898504f6 0xe7c56a83a11b16) (w 0x9741368071150a 0x1794421821d04ae 0x12c3ed88b30b76 0x1b7c3e087f303b2))))))) (q (q (q (q (q (q (w 0x1c3413d89b28043 0x105c2128427108a 0x12ec26e84df1396 0x199c4ba86ed06c6) (w 0x252420c7c10cd6 0x24944e58b8b084e 0xd8c25d84dd09be 0x8401386510dde)) (q (w 0x4d41798197032a 0x212c420834d0692 0x16ec2f28843043a 0x76402587db1166) (w 0xd8e36f87c10fe6 0x137c27084d11395 0x4d4179834e9083 0x243c30f81970042))) (q (q (w 0x26cc45186d700e2 0xd1c4228841082e 0xd9c1cf875104da 0x210c10e836306b2) (w 0x1f043ed88b30bca 0x12c3f9884b0dbe 0x8660e884703b2 0x137a025c3791af9)) (q (w 0x3dc3b841d98862 0xd1e22d8d8c85e7 0x351a1b1c0831af1 0x229c12c46df866e) (w 0x230610a83688fb7 0xd32461c4e91791 0x23cc37789139aca 0x252e33986750cce)))) (q (q (q (w 0x210c35483f314c5 0x1fcc0a185e51ade 0x2a1606082cc94ef 0x15fc2c08561159d) (w 0xc0423a85969593 0x2b3e10e83488603 0xd341a480bf0f8d 0x1c410a8956817f)) (q (w 0x314c60d8b648693 0x33be0f28b290606 0x50c45783490699 0x285c51c834a8693) (w 0xe44339862f0cce 0x314c5a04a398286 0x341c1f587849683 0xfac2ec4785925a))) (q (q (w 0x24b657285a90a5e 0x1dc2525c2111495 0x34fe03880771626 0x19cc18b8667017d) (w 0x2fe10e83910382 0xc5e291842f0b01 0x153c217c5c90add 0x19dc4ba80bf0382)) (q (w 0x176a2a7c2790722 0x12a619585270952 0xc0a593c143164d 0x33ba6a1c2d705ba) (w 0x2b8c1c7826d0616 0x23044ab4d5f86c2 0x8440487f30f66 0x2f242c883089183))))) (q (q (q (q (w 0x230404780911502 0x179c41e83490ee2 0x199c31781e506c2 0x844048d5f0ce6) (w 0x239c4fc43498fe6 0x8bc3b8834d139e 0x9946298b27042a 0x179c136883d19de)) (q (w 0x360c42381e50692 0x357c339862f0cce 0x20241b088ad0042 0xd263e087f31096) (w 0x1c32460c5c30add 0x265c540827713d6 0x1dc43d98071032a 0x842f3883d0286))) (q (q (w 0x4d440487f306c2 0x9b413b8d4891cf 0x20742a58551017e 0x841758799107e) (w 0x2fe40487f306c2 0x1b4c3768d330cbd 0x19ac333827304de 0x8741b0834d06d2)) (q (w 0x153c42280bf11ce 0x20742f28843043a 0x841758799107e 0x212440487f306c2) (w 0x212c1a488ad09ee 0x299c6c740bf908e 0xd2604188ae84e7 0x17ec6a5854d1089)))) (q (q (q (w 0x2ec51c82cd0642 0x12f450b834b04da 0x18bc33386f10dde 0xbac33986751296) (w 0x50c01085c106c2 0xb1c59e454f8fe6 0xd341a582190aa3 0x1a7634e843a8de3)) (q (w 0x1f403f80bd1519 0x19b448b88af142e 0x29dc25a84bd0de2 0x35bc354882d07e6) (w 0x2b8c1c7826d03f6 0x20fc40e81430a9e 0x212c1b082eb0f32 0x210c05f88090fe6))) (q (q (w 0x34b203ec0211b06 0x8409a87b3011e 0x1c3414389b28a9f 0x272c2128427108a) (w 0x1d4442084dd082e 0x252c4ba84bb0982 0xc02378c3610cee 0x18dc48d819b0b4a)) (q (w 0x23c133822100ba 0x7fc6918c9903ba 0x357c136830b09d6 0x153c3788ae3071e) (w 0xd842f8807d0ee2 0x2fc40487f31096 0x20f46c188430042 0xda447385f080fb)))))) (q (q (q (q (q (w 0x1f43e0821d0b06 0x2fc42588090fe6 0x30745b58d831086 0x2fe1f989a880fb) (w 0x15ba180c1dd18a9 0x272c26e454f89f2 0x1bc626f84270b07 0x2c1c378842d1205)) (q (w 0x20fe0d7872e8f33 0x137455b870d093e 0x35843b848e783b2 0xc6444c491b9ab6) (w 0x1ecc47180710e5e 0x8741f987bf026a 0xbac42385e51086 0x1dc441e87f306c2))) (q (q (w 0x8403e88091ab6 0x13344f488409133 0xfcc3df89f91297 0x21246c18843043a) (w 0x12ec48d87c11132 0x212c1b0807d11ce 0x20f441688090fe6 0x8745b788b69353)) (q (w 0x6ac46e872e94ef 0x1d444f483bb151b 0x239c26484c3098a 0x1c342188272964f) (w 0x239c48d87c104ee 0x1f459389a904da 0x10ac54642739012 0x239c26989030ea2)))) (q (q (q (w 0x9ce03e880904e6 0x1cbc0a581ab0ea1 0x6640cb8d591502 0x1dc46988d370e1a) (w 0x179456648e79ab6 0x52c45188e51086 0x1d444718d3f1902 0x1fcc0d781ad0e5e)) (q (w 0x356c3b8884b05d6 0x239c3e084df082e 0x246e010880900fa 0x1cbc18c8a5f1b09) (w 0x246c3868d591353 0x212c3f98849115a 0x246e13988451012 0x1bc4253883f0e19))) (q (q (w 0x202403e891b09ba 0x8447387c104f2 0x9cc422807d1012 0x1f0444c882c907f) (w 0x356c3b88d311133 0x239e25d807d1012 0x1dc40808c9b1131 0x8403e88091ab6)) (q (w 0x2114473870d1352 0x12ec40487f304e6 0x239e1958c469133 0x246e2668c191081) (w 0x6bc0d5870d0ea2 0x23724d4c8e70e5e 0x6b4397870d1832 0x13143a883bb0356))))) (q (q (q (q (w 0x2bfa52fc4c90986 0x9b413c87c11a6e 0x26a44248a5f1132 0x846ad8771107e) (w 0x9cc422807d1012 0x1d4203ecc1d1096 0x349431b4273835a 0x1f418e83231ace)) (q (w 0xa846b3483f8042 0x1f441f839d0742 0x148414b8a40907f 0x12c6924849864e) (w 0x1f418e83230c6e 0xa8402548998042 0x1f444c839d0742 0x26a62da887c9133))) (q (q (w 0x229e0c688a704b9 0x236252fc0550301 0x91c46a4a8d80ee 0x9dc5464aff849e) (w 0x2c9e2948510951b 0x1f82305c60b0bb1 0x9a259ec5bd0b72 0x31a43b34b6b8412)) (q (w 0x2674590872696df 0x2674188872a9643 0x30760e98c928623 0x11a407b80f10e41) (w 0x311e041818c81e3 0x7741344c6981de 0x4c67e4c938522 0x9dc03d899699fb)))) (q (q (q (w 0x34b60dc83029a47 0x34ce403807b0e0d 0x34de3ac813910a5 0x1d3a69fc63916b5) (w 0x24726a4c82f027a 0x78462a4d4b858e 0x74c18583069abf 0x1d726b0c25b0726)) (q (w 0x176a6b7c7470b6e 0x54c0a84d758a42 0x2c006816682a3 0x35f60a187d29aef) (w 0x21ca696c1bd1a59 0xbc44b34d839342 0xbdc31042ef85de 0x19cc6bd46218ce6))) (q (q (w 0x35ee318862f11ee 0x361618f82b71979 0x361e1d183a50f5d 0x362e3a783f30ead) (w 0x17624d4c9a9108d 0x4b2198c3310b4a 0x20d26c6c45b08c6 0x5ea6c7c8330a9a)) (q (w 0x2cf46ae417b910e 0x3c00a86b2967b 0x25bc4344d5d8026 0x364e2d9877692df) (w 0x543584d958efe 0x25fa6cbc013001e 0x18526ccc57d049e 0x175a0a2c145028e)))))))) (q (q (q (q (q (q (q (w 0x74c5e841478b4a 0x296e10e8a5a97a3 0x298a6cdc55d14d1 0x15f22a0c21d0a82) (w 0x8fc67e4d9d849e 0x28de51b87e69b3f 0x1aa26d0c0831065 0x4e454a4d3f9a7e)) (q (w 0x34a43854da387e6 0x16dc3ee4da58ede 0x33743bd4da790ae 0x1d745ab885699bb) (w 0x36a640088731102 0x20ca6d5c13712f1 0x21ba6d6c7f1116e 0x1e026d7c7fd043a))) (q (q (w 0x22026d8c803115e 0x286a6d9c7eb0b6e 0x73c1534d3f9a7e 0x20c3b44db5839a) (w 0x228c3bd4db78fe2 0x1ff26dcc7690f02 0x9ec3854b7d96fa 0x16dc4004dbb906a)) (q (w 0x16d441c4dbd8fa6 0x1c1409b86fa9b7f 0x34926e0cba104f6 0x113c1664dc386de) (w 0x1b8454b85fd016a 0x23dc49f86ef02d6 0x67c5ad86310c56 0x21e2227c36700ee)))) (q (q (q (w 0x1e7a6e2c7e50b6e 0x371e00a8013001e 0x372642b81431001 0x18da6e5c37d1a49) (w 0x22c46724dcd8b6a 0xc8c0e68201041a 0x20ec0418b5a9163 0xc8c4754dcf8ebe)) (q (w 0x36fe6df882c91d7 0x374641e85b9109d 0x374e42585b910d9 0x375642b85b51079) (w 0x375e3ae85b50ea1 0x37663a88b571085 0x37626edcd8f1075 0x198c4908da90b6a))) (q (q (w 0x16d443c4dd99baa 0x350c62a4ddd908a 0x20ec6c785fe9bbf 0x5fc23180e29bc3) (w 0x7a408c417f82f2 0x378e5208303060a 0x32fa6f2c29b0731 0xddc6e34de786ee)) (q (w 0x9c4f64de986f6 0x37b622e847e9bd7 0x6340c48083173d 0x36c66d88858973f) (w 0x37924c3c37b130d 0x50c42c4de586f6 0xddc6434def9006 0x2002643cde5073a))))) (q (q (q (q (w 0x12026f2c7f90b66 0x96023802507da 0x1dc38781430e09 0x6fa1f6c18d0312) (w 0x32fa6f8c10d022a 0x16cc4344df394fe 0x29c02d85489beb 0x8942ad857d0a0a)) (q (w 0x16e152801300c6 0x10a40e889bf0775 0x542ad857f0afa 0xc5c012805b0372) (w 0x96152831d03d2 0x16e401821d10e9 0x89656581e9125d 0x32fa4dfc1cd1abd))) (q (q (w 0x37d443e4d5f86da 0x37de17f8ab29beb 0xe6c0e681e118bd 0x2e6a1cdc3230546) (w 0x4dc1a64c5f92ea 0x37e64008d830eba 0x331e009800f198d 0x72c151852512fd)) (q (w 0xd9c03b8a769bf7 0x21bc5d087590e2e 0xe126fec87b0ffa 0x27ea6ffc0150372) (w 0x30f2700c02f08ee 0x4dc2274e038a42 0x200438d875d10ae 0x23dc4bc444f9102)))) (q (q (q (w 0x4bc22c88c89c0b 0x23260838cbd08fe 0x24ec12d85010825 0x140636b86cd121e) (w 0x3152703c27b1736 0xb0c62a4c219842 0xadc3b142c39482 0x289450b87529c13)) (q (w 0x383604188369c17 0x383e0f0820d0a19 0x210a467c8cf04b1 0x210a708c8650b72) (w 0x16447074e138b6a 0x7841d08a47948e 0x26c44294e158aaa 0x219c2dc88449c2f))) (q (q (w 0x1d542dc87509c33 0x52c63e8d2c9c37 0x7fc61f81950332 0x30fe0428cb083ff) (w 0x2e3669681e91719 0x2f72658c10f14a9 0x2fc3a74e1d97f6 0x21ca70fc7530eae)) (q (w 0x16542874e218b66 0xa746ce839e9c47 0x389602b80949b3b 0x7be00681ef13ad) (w 0x2a7a713c05702c9 0x5645804e298882 0x2b41f480469603 0xdec4a74e2b814e)))))) (q (q (q (q (q (w 0x6547128198929f 0x20e2717c1131c5b 0x1c62718c71b00f6 0xd540cd49d193a2) (w 0x66e0f48b850612 0x28a109c213196d 0x9544d740a3803e 0x1a6e0c8869a86ab)) (q (w 0x3c24d7c10316ed 0xc8465040f185d6 0x3760e780dc96ef 0x33b2650c1cd19d5) (w 0x14b44244cb78666 0xffe16e83fe9093 0x323a278c4f1155d 0x69c546445388a6))) (q (q (w 0x2abe0d38d1a951b 0x3372647c19f1b45 0x6d406c4ceb9b82 0x33961938ce481b3) (w 0x2b9a34dc0c90d35 0xd8451743e587ca 0x2b9e18e8cbe945f 0x24ba676cd5f0739)) (q (w 0x55c0ca819b02b6 0x9ec38c419b8226 0x2a7c0158b629a37 0x33f61228cfc96c7) (w 0x96a6afcdcb197d 0x16d43864da393a2 0x37066df8e3100f6 0x1c6a719ce1310e5)))) (q (q (q (w 0x32aa71ac70d0b6a 0xa846204dcd9b9a 0x328e18e8ca29883 0x38de38d85b30e25) (w 0x24ba71cc13d0ead 0x66402b8b9518fa 0x1dca71dc113032a 0x17a42f3876916ae)) (q (w 0x38fe155834a9c7b 0x8746d7827b0e29 0xd6431888f7069a 0x390e5ca8b8c9c83) (w 0x1384255ca670955 0x391e4df85549c8b 0x1d22724c13d0ebd 0x33b2725c7f50982))) (q (q (w 0x662676ca7115ce 0x12aa726c10f18fa 0xae466b44ab92e6 0x1cdc0d1871499af) (w 0x133469784dc9c9f 0x1c3c0d187309a5f 0x68c37d4e518ee6 0x1dc0cf8b5a9ca7)) (q (w 0x1df438c88550eb6 0x395e6208cbe9cab 0x1c8272cc14314ed 0x6743af4a27944e) (w 0x6743ac4e5b8f02 0xa6c6554e5d8ef6 0x31041ce839f063a 0xdbc1b68caa9cbf))))) (q (q (q (q (w 0x398e0ce8a249cc3 0x29fc732c3771955 0x39a650c84e09ccf 0x356426184c51832) (w 0x289c0ce8e529cd7 0x137424f8ab69ca7 0xa9425584e0893f 0x4c6ff44ab8862)) (q (w 0x22c455bc763001e 0x3392458c24706da 0x321a6ffc1cd041a 0xe1c62a800f002a) (w 0x102c04d80a8990f 0x446398c19140e 0x25342eb82131bc6 0x378e19385d9093a))) (q (q (w 0x1abc60c8c9713d5 0x149c24e8de3172a 0x29042eb85d903d2 0x321c16b82e51a86) (w 0x91c12a894d0aaa 0xe846ff87c91162 0x175a643c9a9064e 0xc9c16b82e51092)) (q (w 0x339429082c29093 0x22c46ff8c871092 0x26a419387c90742 0x16b42bc4c8784aa) (w 0x804663457989ba 0xe841b9837d18aa 0x328c4d483270f92 0xc8c1ce45ad990e)))) (q (q (q (w 0x309e2a68c26990f 0x231c46284ef17cd 0x228a5f3c54d1a3a 0x36fc6e08c978842) (w 0x198c49088431bc7 0x21ca736ce350bca 0x248473685b51bc6 0x377471a85e50cc6)) (q (w 0xc746438dcd0536 0xe741cf85e904da 0xa746e64de38b5a 0x378c1ce839f063a) (w 0x8045234c87990e 0x8747094a47915a 0x19ac32982571b06 0x350c0e985e71bb2))) (q (q (w 0x291c6f1cdcd06ee 0x17a4123826d1242 0x179412a85ad190e 0x13044d14a478b5a) (w 0x27e63a88dd513f2 0x27e2709c137119d 0x198c49088430bce 0x39b609e89a293f3)) (q (w 0x179c3ae8dd5199e 0x24844fc85b510e6 0x37341bd8ddd0cc6 0xe842f4832313c6) (w 0x27e62d68c87148e 0x266e270899b1451 0x27e62d685e513f1 0x291e2d685e91241))))))) (q (q (q (q (q (q (w 0xe8413682471bc5 0x23ac2f485e5190e 0x291c12a85ad13f2 0x540dc8bc8948f) (w 0x38ca00ac00f0026 0x3704348841107e6 0x376420b866b1b7e 0x253c2f38e451baa)) (q (w 0x22b46e68c2b0956 0x1794523831d064a 0x16b44fc88eb0bd2 0x1d5409e884e8957) (w 0x16b42ee84aa93f3 0x8a60ee82288957 0x25b22d6cc271951 0xfbc0224a4798ea))) (q (q (w 0x309e18e839c87df 0xa3c6618c9d1981 0x379c1ce4c758512 0x138462b8132990f) (w 0xa5c4f18bae98af 0xc0a64ec8eb0e02 0x333a6e0c1e50b22 0x33ea6e6cb250bce)) (q (w 0xa3c14483770b5a 0x16b61d0839d04da 0xe7414782891cc9 0xdec4884dd98742) (w 0xe7c6298bac9223 0x378e63a8bad83ca 0x17a438085e5115a 0x291a6f3c9a90956)))) (q (q (q (w 0xa5c49a899f1876 0x2ebc560896c9877 0xa5c61d831d0646 0x291c1038b409c67) (w 0x253c719420792fe 0x17a43808297040e 0x26a46f385e50956 0x306c63d83089c67)) (q (w 0x2eb260dc1e504d2 0x38cc2f48701052e 0x26a46f385e50956 0x30ec1bd8206975b) (w 0x17a43808297126a 0x397439c4c3b8bca 0x379e72d873e98f7 0x37d2719c1a30e35))) (q (q (w 0x4e40c34e458bd2 0x226e1de889a830f 0x1fc2464c4951191 0x24042fd4e5d9436) (w 0x179c42749018b86 0x23d2732cb250982 0x39be38088f5843a 0xe741ac83771952)) (q (w 0x15bc36b8e650eaa 0x15342d987f91202 0x39c01b490184da 0x337c39a84230d56) (w 0x36143898bf7060a 0x1c046548295056e 0x20843d0836711ea 0xde313826d10b6))))) (q (q (q (q (w 0xe742d683591cdd 0x171c2e480370eaa 0x1bcc4ba856f1366 0x1fe413689010dea) (w 0xe842d988650a9a 0x39145d685b310da 0x16cc43340379bea 0xd3a01bc0370847)) (q (w 0x179c427814514b2 0x51641087a10bea 0x5142fc8c110b95 0x6dc02686b50c2a) (w 0x1bdc372865f0a7e 0x147436686d111e6 0x95c00c8d39118e 0x1e84487861f116e))) (q (q (w 0x231410e885b1042 0x2f9a00cc3650a9a 0xd9400c86c70dae 0x12b429f40198f42) (w 0x1b3430f86f7069a 0x179c2b7884f0dae 0x644d885fb0b86 0x6610e854d0b66)) (q (w 0x6dc69a864b0d6d 0x1bdc4ba865f118e 0x1bd437686f3121e 0x1534380821d0032) (w 0x21b43fc88651952 0x3914175826d0b66 0xdc18e830b1bea 0x16c422e8c348033)))) (q (q (q (w 0x2c5c15584350b2e 0x213c26081458dc2 0x1bb430f88f30bce 0xdec3aa8e650dea) (w 0x21942a6839f1a26 0x642d9886d0ff2 0xc746fa8e4509d6 0x6621180370646)) (q (w 0x35a01bcdcd0eb9 0x333c42b873d0352 0x361410c871b1172 0xa5428c82c50bce) (w 0x15bc1c3834d0696 0x9b412381371bf2 0x38ec1ce83a10efe 0x1d741b3886105d6))) (q (q (w 0x25d437a861f0c5a 0x21cc2a680370de6 0x2eb4440880110f2 0x1c0427c8d1c858b) (w 0x15341368cad0ade 0x333c0a2885686cb 0x187c47982c50bce 0x1d7401b86f50dda)) (q (w 0x21e4439854d1002 0x153c68e40379102 0x1c0447a86c70dae 0xe846ec835904da) (w 0x21e42a68801073a 0x2f743bf41459102 0xd92162c07100ee 0x194444b89ab0d9a)))))) (q (q (q (q (q (w 0x32b438082c5116e 0x29fc38d839f04da 0xc741918cab06f6 0x20044398037028a) (w 0x64440887910d6 0x39145d684eb1bea 0xde21984e08033 0x6600c85e51be9)) (q (w 0x124460587c509c1 0xc060e68300828b 0x27242688a9b17dd 0x12b62f7885486cb) (w 0x21c43ad877d191e 0x2e6a27cc719106e 0x1bbc4ba85fd0b86 0xd9c31886350982))) (q (q (w 0x1d6c72a885504f6 0x146638c88370ffe 0x1ffc28ec27b192d 0x2e6438c883710e2) (w 0x146443f454f90fe 0x16b619189be8a33 0x1bf43b784211b71 0x170e5cc877919ba)) (q (w 0x171e1b381370695 0x1d043b984c11cd9 0x17e22fac7690ef2 0x18d437789751182) (w 0x153403b8b5b0c62 0x2df43828e4b0fea 0x25e22fcc7490ff6 0x153445b8e1f19d6)))) (q (q (q (w 0x27bc01b46279732 0x338c28783c708ee 0x91c2aa81e1041a 0x91c72b839d0742) (w 0x13b41ce836d0742 0xde5d680190bda 0x96a1e3c967106d 0x192e48788f51b42)) (q (w 0x1ade39d819d0eb5 0x39c380877d078e 0x74c16b83ff197a 0x91c01b8ddf070e) (w 0x38ec1ce83a104da 0x2b7c55a4037975a 0x38740af8e2517b2 0x44c0ab81950332))) (q (q (w 0xf1c27c8876878f 0xf1e5d680190bda 0xc741e38dc3197d 0x17c21e3c0370646) (w 0x6547178e1d02b2 0x21da0accacd0226 0x20c53b44f98a9e 0x2ec41b381370a9f)) (q (w 0xa6c6ae8cfb19fe 0x27244c645f184da 0x37dc368c4271832 0xe7c4c2824d1336) (w 0xc8c192831d0be2 0x1df443f84ed0e02 0xdc00c815909f2 0x13e61e38701175a))))) (q (q (q (q (w 0x3494368824d1451 0x38bc6058cbf0536 0xc9418e8acd0226 0x17ac1e380370646) (w 0x1b9627c8bad0032 0x14662f5851910ed 0x20dc3ff89491cc5 0xef4038873b0eb6)) (q (w 0xbfc08a85111c56 0x266c20b86d101ce 0x32fc14d839f049a 0x14cc1918325063a) (w 0x1b943be85191816 0xf1c38084f90bd6 0x645d680370646 0xf1e2fa877a806f))) (q (q (w 0x1ca43f8819d12cd 0x18c4702883289f3 0x146609b8b9f12ce 0x67439b854f0e59) (w 0x13e627c81370a32 0x1b1c70f854d0eb1 0x13e43a487570c96 0x4dc1b144f9878e)) (q (w 0x1d7c02d87811076 0x74c07384f91006 0x36146a183050bce 0x9b41238387056e) (w 0x38ec1ce83a106b2 0x2a7a1b1c7010bca 0xe1e02b800d17b6 0x120c284893d0b2d)))) (q (q (q (w 0x110c4eb89e1057a 0x66402b8387125e 0x4ea1c3c113032a 0x1d5c38a83bd026e) (w 0x194c3138dad0a22 0x18c431a88f71356 0xf1c5cc8b9f0bf2 0xc242c88ab28277)) (q (w 0xf1c6fe813b01ce 0xe7c7208d028277 0x13e61368b7d19d6 0x17e40e9861d1a05) (w 0x394c27c8dfd0276 0x216209dcb99078e 0x1e0441d871d191e 0x4ec43d88750ebe))) (q (q (w 0x1fd40ce81868277 0x1d243fd87290fe2 0x1a442098de0830f 0x13e631886350dde) (w 0x61c27c8d01031d 0x137423d84bb077a 0x1c460c89c9087a 0x1b4407381151c56)) (q (w 0x9344cd8417084e 0x17c41cf8359130a 0xc8c192831d078e 0x23dc1a641878e02) (w 0x373c1cf863106b2 0x216409b829b1cb6 0x16c3da87810e7e 0x4ec0c388030ebe)))))))))) (q (q (q (q (q (w 0xe1c0a285330bce 0xd8c18e83250646 0xdc2f285e90e02 0x261201bc019175a) (w 0xe7c13283530482 0xdc0f28c750742 0x1ab435740378032 0x5540a98d2f088e)) (q (w 0x92411f8cd702fe 0xc8c18e8a99054e 0x37cc1b8839d073e 0xdc41ce831d0646) (w 0xdc00c8bad0bd2 0x6540a5892e8277 0x51656681131902 0x21c410e8d0b10a9))) (q (q (w 0x1b041f9883682ab 0x5547288e4f0a9a 0x55668d8b990ffe 0x1c64438827b1145) (w 0x132426f84170ffe 0x21fc3808b9902aa 0xdc0a2877d10ee 0x4ec7238325175a)) (q (w 0x2af41dd41558032 0x68c1a4424d93de 0x20dc39d87ff10aa 0xd4e32a89170e32) (w 0x92469783650499 0x2acc660837b073e 0x74c68d825a849b 0x391c18e8325049a)))) (q (q (q (w 0xd4c43b87010b5a 0x2e642f583250efa 0x5143808e4702aa 0x2eb400c80370276) (w 0x31646138bb6828b 0x9365738c8682ab 0x29fc09d80190b5a 0xc220a2c037028a)) (q (w 0x7a41e58c391c46 0x6644978a9f156a 0x38ec64081950296 0x170c3bd43538226) (w 0x21640d18d0a8a33 0x200c02d873f0e3a 0x1fc45de87f48a67 0x33ea2a7c7fb0e0a))) (q (q (w 0xd641bd8de91cb2 0x272455883ba8b87 0x2acc071858f17de 0x2de22f8c2ff021a) (w 0xd942fac48113de 0xa9c1248d2f0be2 0xc742a785c3073e 0x14642f38b99064a)) (q (w 0x2eb41a98e150646 0xd9638080190bca 0xd642a681431b11 0x9ec1cf87150e1e) (w 0xd941368b7d1b76 0x2eb41a985190bce 0xd9638080190bca 0xd9438e827b0a65))))) (w 0x14642f38b99064a 0x17945d683531c2a 0x1b2c7010032 0x0)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,297137347494770285183347638311),(4,14499438098204019736582),(7,98967590600839),(9,98967590600843),(10,8523413693229423755432),(11,657604719695413264),(12,9298276037814033850551),(16,117660227911766),(18,22655962938329228897502080622401189485860074209425),(22,70729023424464184121835655),(27,76171477301752223667290233),(28,106115221594291),(31,6789163014883785252999),(33,954875282531164297),(37,9335016377732847435862),(45,9298212957725321977899),(54,66498447197157976588845200),(62,117660630597718),(75,95668115996815),(76,968382784086392978),(81,114910240563337),(95,109411771653779054783848495),(98,87421241958547),(107,703177750965524787600633831443),(108,2028404386284037923462673126735878),(110,7121258451406152687760),(120,711652309847171095),(123,963870386016215063),(142,133604085973038),(157,623996742055954218483277217913),(162,623996742129952867259136721017),(163,1121529913448792245),(168,7896048723000072126550),(170,58337423079448340864409630),(171,118210050646163),(172,5111766453829918882481805781745823),(176,981886983952629915),(177,3383607),(189,8006828266634064593036),(191,56826155056903920744022156),(195,1544937361305660174756407761393173929042957700912490094717),(205,8523413693779649421471),(219,23757373539),(220,91819019944070),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,145657802037907904221885465188475355914274),(225,153824246902122092289668271055942659096593),(226,92918531571846),(227,95117554827398),(228,99515601338502),(232,136355079839911),(236,16175038609),(237,10847144912192706764806),(245,819750800968704143),(246,1035927981531660455),(247,8486326528306989752467),(248,1035927981128999046),(255,8965946382770263793802),(258,109962371203209),(259,5111781311226121239389141825085612),(265,128103306305670),(274,73148535320217264954949770),(276,8670811988390934077609),(278,1053944579064430763),(279,1053944578930204810),(294,8929093427020363530397),(297,71333560143779537324466315),(303,6789226075725338370219),(313,7895909072372920229905),(319,309519165923712737481087778833),(342,136904030511321),(343,1085486821168128145),(344,1378131176279400466),(351,837769598330101906),(352,56826413423925238221193362),(353,599232499111769452597506064552),(354,74961333740283409599701007),(358,4427745545029807398930),(360,114859759342597481028821024),(369,66498742214450520209424524),(375,23878388113937700028153887),(377,7896026205551489368087),(384,8929061902373466005673),(392,1116998270905163831),(393,11806208973589042167833),(395,1085494517279621265),(408,1121529912375025817),(412,1121523315305160857),(414,1116998273120780440),(416,1116994424628682904),(419,1085489020795486384),(420,86441553765684210439553055),(425,73451099019193826652971165),(426,1080969473349263407),(433,41875611087034743093450743000543379612),(434,343045836853395106806888327316902180421745),(436,37781330205425513064038426),(449,1135012671898730652),(450,1121502422369714342),(451,41875712506515238102450342695869341852),(458,309519165923762277076787503121),(459,139104396050625),(461,8929309626192165789865),(473,8892199938323725557814),(480,12322888959833724805134),(482,15053002578592818323462),(483,4868357726708106529163214493966366),(493,125732122559049518329413640),(495,1035946125889290383),(497,1121528813870252208),(498,1135044011537080521),(502,708167595791243854139286085654),(503,8892123369431062618246),(506,12175328513094859710474),(507,12175328519691929477130),(508,119860794843274),(509,828762948696940713),(511,103916131229846),(512,66800715536541482602315915),(529,131956831363184),(535,13577348635934797013040),(541,1522263958689046546),(543,995413729444282515),(551,343045836346201158007240103939156910399519),(553,131955691249808),(570,119861331779735),(582,136903762043084),(587,9187568546825404866761),(588,7933005262641651941512),(591,16175038617),(592,1121530461929537689),(596,1121523314298642585),(597,1117010368285564975),(598,16241877082),(604,133055739748507),(613,76473561182725833286451372),(627,118211795427475),(629,15705358563),(630,16242262243),(632,297137347494716228791800496162),(636,5821675550572011910810807711531022),(640,111527207249060129654824974),(652,623994323982922519197484703774),(654,309519165923708230582120095758),(655,13282196222757367775272),(672,264948790484262715057731133471),(673,16242286819),(680,30226207906616834150203432),(681,4237577169922119083631047376055497164277121058),(682,8855306451275415355536),(683,13429734148749316948012),(690,15771877406),(692,1135039063399211180),(698,139104932995265),(700,76473708765677923958423729),(705,16711909580),(708,134702658117778),(710,134704335896755),(719,1675405039931916340),(725,1121515068766748853),(726,8929264569304701395113),(728,1135043461982617785),(735,1837534625510637622),(737,2609483946523497185335199519776101461106352142),(739,11585118260681968443421),(743,264946977058585753522872246294),(762,1040450275608526998),(771,264946673646399610962649014289),(772,8154433776310325674119),(773,9187568541327712297144),(775,136905372565705),(776,37783101309053563100954672),(777,14315123789751604543522),(778,14942159955973048975366),(779,15089733908562725388294),(780,15089887040847405711394),(781,3023169),(783,3547451),(784,11843057419692470886414),(785,3481873),(789,3416349),(790,3547421),(791,3383583),(795,963869287847886934),(796,3547423),(797,14499591230488700059682),(798,14794739135668052885538),(799,1765477031472709686),(800,3187043),(801,96217939001483),(802,3186983),(806,3219811),(807,3449175),(809,3481903),(811,34155991687194967395319822),(812,3186995),(813,3219763),(815,13355929156955920621615),(816,16242098231),(817,138555109851260),(819,3383611),(820,2580783),(823,8043483046404751335483),(824,80273610948675),(829,3547457),(830,3285347),(831,14497259731),(832,3285357),(833,14942313105852063088706),(834,15052993570294320398402),(835,87421711687819),(836,3318099),(838,3023183),(840,3481935),(841,2974031),(843,3187027),(845,85222285762590),(846,1837515932604981266),(847,1035929630799093894),(848,2842945),(849,2842911),(851,3514715),(853,1035908187906162790),(854,1040449725516931207),(855,133050705985670),(856,1080944184179867760),(857,702641815480746012),(859,1089956881931444255),(861,7121262966551994310710),(863,2974017),(864,32644945066125572801159182),(865,121510599254173),(868,1116972981198831736),(869,1053922586415644778),(872,118211526967441),(873,3481963),(874,2842959),(877,36272091504896278249619508),(879,136905573802137),(880,11585118278274758623261),(883,16644489294),(884,25995004548547369836634130),(885,76171514199766513923891408),(887,3416445),(888,16711909521),(891,3383659),(895,837771247530205330),(896,1425454),(913,684627416971264024),(914,1121529914053157077),(929,824256598411174023),(930,100615380738099),(945,98968060395688),(946,12952510513),(961,24181431293125247895814161),(962,76473745663680668939780273),(964,819735405792378934),(966,837749804301860922),(968,864771402066083904),(969,1704029),(971,80273610948686),(972,16980582545),(973,14315123807345938333762),(975,981864992377716826),(977,11806208973589243494429),(979,163424407602926079720237907974),(981,24181431311140196295327758),(983,23879015370781403396653070),(985,10671472667),(986,1135006073687965820),(988,114856845130850747745271857),(991,27808651491857247890653210),(993,134704336044232),(994,1094495120404390089),(995,30225248662412552634171410),(996,136902151209143),(997,15975290227836303171606),(1000,297140974198442139580014854178),(1005,1292559484488859662),(1055,963872585375948886),(1056,16711811229),(1060,75264524470952838343073969),(1089,10551803352778528759833),(1090,864786795631353905),(1091,14832836817),(1092,118761685925959),(1093,2629919),(1094,1445673074652561430),(1095,1035946126091108552),(1096,1292568831210160160),(1097,1292568830941724704),(1098,8966176093294126874824),(1099,3383599),(1100,1139528365952344150),(1101,118761684787223),(1102,74962367014719950362837190),(1103,32644945066126123295170586),(1104,1058448728514674830),(1105,309519165923712734181814820878),(1106,11806425149669892284448),(1107,14206428078128464511811598),(1108,8855139778499468304443),(1109,101167352135703),(1110,16644882646),(1111,10551947470165694996494),(1112,76171513983568989845381297),(1113,16644751542),(1114,16644882614),(1115,11142315338119512449038),(1116,30225137972940911122120722),(1117,968374535870169230),(1118,10670530575),(1119,11806479192865622130736),(1120,13577348638134156230704),(1121,8966176092743229816966),(1122,14020088512500382261301),(1124,968375087236612249),(1125,118211527385238),(1126,126457864577158),(1127,14508844018487257410519054),(1128,837771247731761298),(1129,1445688469694529562),(1130,1121528814205984944),(1131,1044962122311065775),(1132,19647258394216945615552526),(1133,1121502420356202632),(1134,13960290457),(1135,118208171548814),(1136,118208171557017),(1137,716157013415608374),(1138,963850593868234838),(1139,16711606425),(1140,792729753094414482),(1141,132504104657065),(1142,16175005897),(1143,2744623),(1144,3121473),(1145,3383643),(1147,3416379),(1148,2580767),(1149,3121499),(1150,1134987379708313724),(1151,9298028310144627409052),(1153,16980353224),(1154,1135039063399211201),(1155,19647258430254539801411598),(1156,117660630564928),(1157,117659959279646),(1158,869295344068010120),(1159,3547439),(1160,106114617548957),(1161,63145348290970494991996903881989120026),(1162,1040432131183337622),(1163,3514655),(1164,1121530462063755417),(1165,136904030003345),(1166,2434136757675242939008448914014232),(1167,8523265060698026549423),(1168,136353804664890),(1169,136353804435486),(1170,14564114585),(1171,136351656951838),(1172,87421510426771),(1173,102815008759955),(1174,626472924366146514227314466984),(1175,824241204979908742),(1176,788217356300238987),(1177,136352328237120),(1178,1085473625686343855),(1179,19647258394225192422604814),(1180,120410952949907),(1181,3383631),(1182,1135043461982658745),(1183,3416411),(1184,8154402219771483258910),(1185,8154402232965622792246),(1186,1139547611231748312),(1187,2744607),(1189,136905372704925),(1190,136902151168153),(1191,132504104575133),(1192,139104395731117),(1193,1044962120432017583),(1194,8154433764214355206280),(1195,1040432130981970062),(1196,1134992872366907451),(1197,8486340029205837258813),(1198,1089973374874558525),(1199,12885770304),(1200,19647110820264355939139598),(1201,121508115734677),(1202,1080959577744744497),(1203,23878056036510077672480790),(1204,972895731307430035),(1205,1058442130840871051),(1206,9150670557827942449320),(1207,16242229462),(1208,8486340030308973068315),(1209,132505715417264),(1210,3481969),(1211,8855301943827295961232),(1212,94905289007684416478355482),(1213,11806208971939372072977),(1214,19647110820272602746191886),(1215,9298244509318241452204),(1216,76171219020309195453202601),(1217,37783211921949166198521888),(1218,9298010295746184970396),(1219,7121240444704224657556),(1220,1445688469694595098),(1221,19647258443769736931311642),(1223,16616688737389691836617105506075492358),(1224,7708108003858232444792497196466208),(1225,11142315338119445266446),(1226,106115422945461),(1227,19647258394225192691040270),(1228,1053944579265749130),(1229,7674638260566769148044),(1230,1116976274834137143),(1231,76171218835662161023672476),(1232,9150422825756194070571),(1233,309519165923766777377276010522),(1234,14497251473),(1235,96218677321870),(1236,16644980950),(1237,3416427),(1238,14497259677),(1239,968361341193633816),(1240,14020088508102268911676),(1241,13577366650333239574576),(1242,8486326530506415587462),(1243,14832853192),(1244,7084252354570109820987),(1245,14765711573),(1246,995413729243439254),(1248,8855301946026721869968),(1249,9150670557827942711496),(1250,134704738697416),(1251,12885917760),(1252,14564384972),(1253,16711885004),(1254,100616455241779),(1255,1116998273120706712),(1256,133050571022351),(1257,76171514204273412153213072),(1258,14765621401),(1259,100616455315603),(1260,136904768684149),(1261,136903694032953),(1262,9187577558973267247304),(1263,1121515066820534441),(1264,1094493471136735379),(1265,12953493680),(1266,515043509754858294182025461899),(1267,9150454358654328406168),(1268,16174973137),(1269,87421510361227),(1270,1094477526070509718),(1271,1769677),(1272,136353804820632),(1273,10671513742),(1274,1802441),(1275,1094493471136465043),(1276,8486484144393913065499),(1277,119311374540934),(1278,1094495120471548054),(1279,869290946759630990),(1280,10551929440923711389721),(1281,27808651491856696322809878),(1282,309504657042854804172140847118),(1283,14765629585),(1284,127007620407462),(1285,1292566082363932698),(1286,136903627784342),(1287,11806479192865420607517),(1288,1135037413930541228),(1289,1085497268139204777),(1290,13356005721448725102666),(1291,10551947470165694996502),(1292,14564294809),(1293,104576695564619044209549341),(1294,9298244509318241820880),(1295,32342381650910976496189482),(1296,9039990091185789468845),(1297,129206845071506),(1298,10551803340134145040406),(1299,5829873772406635765784),(1300,62871522110316104501043340),(1301,1085494518957400233),(1302,106115422945437),(1303,37782916774043986778587184),(1304,9187577559523492823249),(1305,15975443353523779272733),(1306,1769553),(1307,16242229430),(1308,3732416480631746550397719739105311),(1309,1035946675981140168),(1310,9187577558973267239112),(1311,136903963369680),(1312,8486331036855090659496),(1313,8633913996085943459883),(1314,824256049930616982),(1315,623996742093032377854448730280),(1316,950360688727310483),(1317,1040455771153162409),(1318,1121523315976364201),(1319,1121528812326559913),(1320,981886983818403975),(1321,1044962122311319752),(1322,87421241925767),(1323,1121530463808970968),(1325,94904624852840169098043423),(1326,1080992019110232231),(1327,66497856824778177679360139),(1328,10588913033502559690766),(1329,12765561280205473407007),(1330,1121522765482574024),(1331,1745104),(1332,1121528814205984976),(1333,10551893412126692425745),(1334,11806208971389683367961),(1335,24181431293125797785845777),(1336,132504104689837),(1337,1121530462130938039),(1338,4612172457219889520669),(1339,32340979549718945017839630),(1340,1445717609772875824),(1341,9187573055923462799573),(1342,990879339733221515),(1343,106114483200145),(1344,824246153117778006),(1345,13758603409),(1346,4427745545031753580595),(1347,34155991687204313848217632),(1348,247605237042488138627654451218),(1349,12507189738243388162054),(1350,2398346971400487747601),(1351,851282596369686674),(1352,127006881423399),(1353,74960522106096258035064984),(1354,34155069322960886986653713),(1355,12765709898993713274909),(1356,106115490046105),(1358,66498742345067553988214924),(1359,118211594018951),(1360,972895731106177177),(1361,14020088509751939129436),(1362,8929206035155875692742),(1363,132504104698001),(1364,1121523315976626377),(1365,132506990485680),(1366,1085495067505336465),(1367,2398328957001978265617),(1369,9150666051479267508390),(1371,9187347844052834156712),(1372,16175038679),(1373,1089990971021205705),(1374,8929264583050610270409),(1375,9298244509318174605513),(1376,130305081344173),(1377,9298280542513307254985),(1378,1040450275608092807),(1379,1121502422705299632),(1380,9187564032779745624237),(1381,8929061901822569136274),(1382,8929264565456209174663),(1383,11585037196439035723823),(1384,1040450275608289415),(1385,1044962122311344342),(1386,136902151110809),(1387,9298280542513307295960),(1388,76171514204273961841959128),(1389,9298280542513911234761),(1390,1121528814138884313),(1392,11806479192865622130720),(1393,11806479192865622065184),(1394,1139547610493149365),(1396,127008761233513),(1397,1121529912375042229),(1398,1135041812513849533),(1399,1121523865061089449),(1400,1121523315305275561),(1401,623997044361407791259610415304),(1402,626472924550668016853850972358),(1403,9298244509318174679241),(1404,10551785325185745502233),(1405,9150666051479267909830),(1406,1121530463137489065),(1407,1121528813870096557),(1408,120408805466259),(1409,1139547609419415733),(1410,16443580632),(1411,16980582608),(1412,8892375600151817486536),(1413,1121523865061171369),(1414,1135041812513890484),(1415,76171514204269013099806900),(1416,1121523863249158325),(1417,100615985504398),(1418,66498926812511039862808716),(1419,12765561280206010277917),(1420,55011807029187214829690909),(1421,940931148534689183821508083744),(1422,6715331001493094449206),(1423,118210788794518),(1424,1116992773347090489),(1425,869290946491195534),(1426,14020088505352482938909),(1427,1121523314097201318),(1428,1040432681274695830),(1429,1445681871819456526),(1430,14832697501),(1431,819754099772031030),(1432,8560329690579020365878),(1433,12214681654),(1434,792729752825897095),(1435,1085463728873414798),(1436,1085463729074946190),(1437,12214550582),(1438,15436791990),(1439,8633913992245169733770),(1440,8633913992795529773222),(1441,12214829110),(1442,102815008792718),(1443,106115221594269),(1444,7121294492848293650486),(1445,8597119583838369095820),(1446,1049465169229701254),(1447,1040428282691272873),(1448,7121294495598012334134),(1449,12214288438),(1450,66498447057536491931697290),(1451,94905289007702009469853725),(1452,869296444452053046),(1453,10551947455322220896270),(1454,9150670557827942441133),(1455,1950085030084952078),(1456,19647258443765338347929626),(1457,73148055835457595490033799),(1458,98416425255046),(1459,8633913992245169840270),(1460,1035946125889290374),(1461,833262149673730190),(1462,788210208669253766),(1463,819741997224288271),(1464,11806208973588706598929),(1465,37781330205429361757511722),(1466,788217355763310608),(1467,1121523862846480534),(1469,8929210538201988612238),(1471,96718234826095207838384153),(1472,1445681871819456550),(1473,9150634525731381903510),(1474,127008760782983),(1475,972895729025728659),(1476,716156463526002742),(1477,963870386017198219),(1478,8523224525001234464906),(1479,1089999768187879590),(1480,1121528813870399654),(1481,10671538191),(1482,101167351980179),(1483,87421711663243),(1484,86871082655759),(1485,13577312602188029493265),(1486,102815008792726),(1488,8855274911783164182555),(1489,864777994169081871),(1490,1089968428347293712),(1491,87421510344839),(1492,869293696008708231),(1493,7121253958802984001682),(1494,1135043459902087351),(1495,810744701695393960),(1496,837768498281513018),(1497,96217938968711),(1498,96217938993287),(1499,810742502202261534),(1500,1661872248267030542),(1501,309519165923762285324668370958),(1503,864790096045736000),(1504,8892118868581959295122),(1505,601696894284332867983982583872),(1506,815247750492995727),(1507,133603548201018),(1508,1040455773099180166),(1509,1094503917571063974),(1510,1094503917638443174),(1511,101716571013289),(1512,127008760193063),(1513,995415378779332754),(1514,968370137823658119),(1515,824254950485901447),(1516,968389380887666823),(1519,37782916841612276182507549),(1520,132506722140336),(1521,106114684657835),(1522,1058472919314030758),(1524,12322906976431257542726),(1525,12322906976431257542670),(1526,118208171581587),(1527,112712559599764),(1528,8966153565944704819334),(1529,12550537232),(1530,7932924197847889428614),(1531,968374537145409671),(1532,1121502422503882887),(1533,7932924197847889485967),(1534,120960776306833),(1535,7969961801183921356935),(1536,1135026967362044060),(1537,56826413423925238221193367),(1538,13319008618069786681350),(1539,136904768495797),(1540,1135028616763613340),(1541,138553096478876),(1542,136902151110825),(1543,8633787863964255625246),(1545,65289927304997658451706002),(1546,1040455770549117063),(1547,127558852501670),(1548,14228791441),(1549,8966158051953891205255),(1550,127558851551271),(1551,9187577558973266985127),(1552,5111783787408652625982233968566452),(1553,963872035687309342),(1554,1053944579802652841),(1555,106115490046133),(1556,1139516821147680944),(1557,1135039612953878729),(1558,132505916866772),(1559,8043492043707663343646),(1560,12765628834750780792858),(1561,136902151168176),(1562,134704805904540),(1563,599232500292505206097327055048),(1564,131957033476281),(1565,623996742166850879347819479086),(1566,1121523865061171383),(1567,120407194738827),(1568,106115154387089),(1569,106115154436265),(1570,14497251528),(1571,10551893420373096783894),(1572,131955691233424),(1573,9298212923638247186507),(1574,1103483076057931942),(1575,1049465171511795922),(1576,1139516820946280621),(1577,96768768655499),(1578,8929061902373466046630),(1579,65288783417697960520188038),(1581,16174882969),(1582,1085482419764977679),(1583,15680241426590918377489),(1584,64986219880867479893917830),(1585,9298280541963685331113),(1586,14430109900),(1587,7822360836893427728552),(1588,86441406191725022686732313),(1589,87421443252359),(1590,128106460790951),(1591,1139516820879220912),(1592,8744810635517526139046),(1593,1121530461325631671),(1594,74962256293700018493595823),(1595,16711811276),(1596,24181431311148993462222862),(1597,8855148809893817745441),(1598,101167351849095),(1599,133603548414016),(1600,100615985537171),(1601,75264635363083714307678375),(1602,4929100957977402469016370397888576),(1604,16242204843),(1605,106114684657805),(1606,136355750281306),(1607,34156102417216046910119953),(1608,100615985512601),(1609,824254950418817166),(1610,9334890271995076182182),(1611,2535581007247017824929279593553934),(1612,6789226074074862731402),(1613,96217938968721),(1614,1085473625350701102),(1615,828762948898177171),(1616,9298280542513239957673),(1617,139101174423733),(1618,54408119017795615619891334),(1619,869293696008708238),(1620,8486371567602402451558),(1621,1116991675178483832),(1623,1020136041698753625130843766832),(1624,100615985438855),(1625,96217938968715),(1626,13355924648408021327914),(1627,118760209195161),(1628,133602877325366),(1629,16242204859),(1630,968375087236792473),(1631,133052987965608),(1632,124806650757288),(1633,74962256293718160435437736),(1634,842273747646120104),(1635,98967590600871),(1636,810742502202335366),(1637,1135041812513841332),(1638,133050571563089),(1639,9150566931049000927325),(1640,1121502422705234089),(1641,5111783788315420822729688700616904),(1642,6899906541816393212058),(1644,133601266450462),(1645,136903225057464),(1647,968375087236792467),(1648,1040432681274720431),(1650,76171514204269011489185972),(1651,133601266843678),(1652,10604068894),(1654,8929309605301042208936),(1655,1040432681274704047),(1656,8523364137141049614495),(1657,1121521114201645228),(1658,11806425149670160719904),(1659,16711868624),(1660,10551929462364255281166),(1661,1053941280395296874),(1662,130304208887976),(1663,98967590600782),(1664,981870484633411611),(1665,86446239585456102966550542),(1666,75264524642109965081100456),(1667,1139547611231748280),(1668,16980312264),(1669,225322920576877649162462814222),(1670,711654509138894875),(1671,6862891406993494630427),(1672,100953939833753197487767566),(1673,1035926881885814886),(1674,11806208974138932191257),(1675,1621361843598065703),(1676,1121523315305357481),(1679,995414824928854044),(1680,106115489980561),(1681,23878683284360327426474001),(1683,2351385),(1684,86441553675605619815735313),(1685,7895918079570966880271),(1686,828762946549137542),(1687,117110606110860),(1688,64683988425928083304095761),(1689,864770297587687439),(1691,8855419025868774957083),(1693,14020088512500382269497),(1694,96217939001489),(1695,309517351944682983435171766286),(1696,1040455773099180175),(1697,103916131229862),(1698,1121530463808970936),(1699,136905573728409),(1700,981870485908709403),(1701,2434136757675242934504849286643736),(1702,1866207010990629628061817726304287),(1703,132506721845393),(1704,13577312602188029632529),(1705,118761282838673),(1706,14496800913),(1707,10537345169),(1708,14765203601),(1709,963817603619627039),(1710,810742502202245148),(1711,9335142478521809830033),(1712,6491118844266153468700924303376398),(1713,1121529914053157073),(1714,7708172341677700124820318760296474),(1715,7896075762190894997590),(1716,7896075755043331186774),(1717,106115490029721),(1718,106115020071065),(1719,136351656935452),(1720,16712081628),(1721,7896075754493575372886),(1722,1121528813870317752),(1723,981886983952621703),(1724,18136064199188363872485390),(1725,86742825904327642453377050),(1726,6863008500583537827867),(1727,136902151151773),(1728,1441249191900184608),(1729,9150639005139001606187),(1731,2914887322415409610766),(1733,1053928080819183644),(1734,995412625906122888),(1735,1080992561818869838),(1736,16174940336),(1737,126454441386014),(1738,136354878177310),(1739,1080962878159519856),(1740,9298244509318241558704),(1741,9335174030110903369933),(1742,132506721984685),(1743,98967926169768),(1745,11142923370798451646502),(1746,708149460354184458774054821920),(1747,136354073067610),(1748,6369300612288459218998474782474287),(1749,94905289007684416478371869),(1750,91282533294843413626478606),(1751,8855491099955487432747),(1752,708177872841491411418101317646),(1753,138555109589116),(1754,1080963428250927248),(1755,837756396002205711),(1758,136351925583930),(1759,16644751438),(1760,8966158076143683952815),(1762,136355549462640),(1763,981883686357368922),(1764,9150566947541339070491),(1765,139101174341777),(1768,126458468679770),(1769,138553901891708),(1770,136354073329754),(1771,136353804419100),(1773,1135039063197065294),(1774,136355549724784),(1775,8929075414271926919334),(1777,614090803668842158225796554927),(1778,136354878406714),(1779,9297870667662847082529),(1781,8965959893569615552647),(1782,1103500120501665942),(1783,9298140900131283918875),(1784,1022435325195247754),(1786,16644980966),(1789,9298244509318174482601),(1791,76171514204247570341306537),(1792,14564253847),(1793,9187564043225643098295),(1795,279805884750195533073965260814),(1796,1094475326778867880),(1797,86446239585456102966550550),(1798,133044061331471),(1799,1040455771018895529),(1800,128658297241706),(1801,146091433479693359695507202062),(1802,601711403165136749300704198800),(1803,940906973449409311594649436220),(1804,131956832125040),(1805,126458199769116),(1806,968374535870103697),(1808,136355146186855),(1811,8043618171440365453455),(1812,1094495120403849351),(1813,53198934853679317580349574),(1814,783713756404383878),(1815,7932924206095099101318),(1816,1116971880478531599),(1817,9150233644879191466009),(1818,136353804320784),(1819,136354878062608),(1820,8633778846318163615771),(1821,118209849516191),(1822,777499792744494537431679483933),(1823,1414228693312036890),(1825,1040432681274564746),(1827,4908937405125148588855171160064144),(1828,9297861642867312123931),(1829,8043618171438351753274),(1830,101167351980167),(1832,8043492068451037167649),(1833,5829873772406635765791),(1838,856710726848263184106005979165),(1839,9150454358654395228280),(1840,9150454359204419666040),(1843,74960522110592159805743224),(1844,13960315033),(1845,14698094737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404124,get4 s2404124 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404124 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x68c1cf826d0c0d 0x1ce438b885306f6 0xd943fe886f1b2e 0xc9419185e70a32) (w 0x17943808e15063a 0xd965d6801906a6 0x33fc04185e70b85 0xe841bb826d1762)) (q (w 0x1b021bdca7f073a 0x50c1f9889f0eca 0x33fc6e3854d0106 0x2ec46cb87b519f6) (w 0x5541bd831d0bce 0xd4c1b28c4114fe 0x4ec38081450bca 0xde01b8019175a))) (q (q (w 0x4ee191828f19dd 0x13b42a38c7504c9 0x640f2813b1986 0x17a46f14145806e) (w 0x330c0a2836589d2 0xde00c80370276 0x2b34717414590fa 0x13a619288c886f7)) (q (w 0xb16162851d1071 0xd4e71d8353070d 0xd4c1b185e7030d 0x21cc40082c50e36) (w 0x1f3c44088790bca 0x640a285e9006e 0x397c6208e67175a 0x21cc40082c50e36)))) (q (q (q (w 0x1f3c0a285e50bd2 0xdc43c8881175a 0x2acc1b28144806f 0x6401b81e50276) (w 0xde18e8b468033 0x1d6c3ff8dab10e1 0x39846138caa828b 0x1ba20c3c8eb14e2)) (q (w 0x2a5c2fe859b0b3a 0x17ac42a84c101ae 0x24fc37781450b8e 0x62c318862b11ee) (w 0x1ffc3be8367026e 0xb1643f873b0eb6 0x66e2f684ed0335 0xdec112802513ad))) (q (q (w 0xc9402b819b02b2 0x44c71d81950332 0xe6c67640258736 0x2e6472982c482b3) (w 0x1df4274846905d6 0x9444c2419b82b2 0x10c41d08a290afe 0x94655382a5062e)) (q (w 0xe6c0ac84e90336 0x645d68df5004a 0x2e6415784e082b3 0x253c126419b98ba) (w 0x646fa839b02b2 0x131461583ba82b3 0x113a126c5eb0986 0x61c17584e904a2))))) (q (q (q (q (w 0x2eb455c824d0976 0xdc65541878032 0x5643bf8187129e 0x37d41cd80250e02) (w 0x2d6a012c019175a 0x1fd43a4870500ee 0x25e447c8d2882b3 0x1d544b88713109e)) (q (w 0x16cc43688650ff2 0x7bc2f38e26830f 0x7be08981950332 0x61e6c98e53030d) (w 0xe842bf824f1309 0x93655382a50862 0x179c38084e9030e 0x17a42f288eb03de))) (q (q (w 0x61e5d680250032 0x1dfc667824d089d 0x7bc2f381871102 0x17a43808bad05d6) (w 0x61e00c88eb004a 0xdc65585b31a25 0x644758187129e 0x245c1f98da4830f)) (q (w 0x3434260866d0f7e 0x1dcc10e83671c7a 0x1da43a087810ef2 0x18c449f8e5c83df) (w 0x1fd43a487fb02b2 0xc0ed41599006 0x6d431d88b90c8e 0x13bc279865e8007)))) (q (q (q (w 0x8e416481f50006 0x22dc52d834d04ba 0x1a0432e41b5843a 0xff416982b10aae) (w 0x35c2ff85fd042e 0x13041a6816d02d6 0x1d5c39b83670b8e 0x8e60da81f590ea)) (q (w 0x216442889790ea5 0x1bbc3298d010472 0x18d431588f71356 0x5660ac8d030c62) (w 0x23dc4d586530369 0x2e120dac6310c6a 0x15c4a7892f1982 0x66418e83870292))) (q (q (w 0x37ec0898e3b032a 0x6a40f742398bca 0x9363a087210dfa 0x2e641268e5302b1) (w 0x15ac17584e904a2 0x1c042f28dfb09ee 0x50c0da41598bce 0x6dc2fb8540836b)) (q (w 0x1974136867d0d82 0xd6416482b1073e 0x87452d834d0176 0x2f4420a424d8286) (w 0x19ac329869104ba 0x63c67f83f3049a 0x8740cd8143036a 0x1ed46608cfb1b8e)))))) (q (q (q (q (q (w 0x253c01b8bb102aa 0x179c380823902b2 0x61c27b85e91bf6 0x2eb417580250bca) (w 0x29c464e40258032 0x55601282550032 0x32720acc3230601 0x5540ac896d1582)) (q (w 0x64012829704aa 0x10f46f6859682ab 0x2e0c2c088cb0776 0x158463882ff05f6) (w 0x13ac103832316ba 0x5542f285e91876 0x9414b8255175a 0x2f8c5d741558032))) (q (q (w 0x99409d8cef063a 0x9414b815503ca 0xfec52040198032 0x1d040d486fc804b) (w 0x37d209dce53144e 0xe820aac0190bba 0x34043b94187851e 0x4f461842079a1a)) (q (w 0x20c0da8348849b 0x323c2f087f484a3 0x1da43a487050fe2 0x384a157c7fd0ff6) (w 0x21dc38c875b04f6 0x1c045cc821d0efa 0x328c6af837a858b 0x16b400c87010956)))) (q (q (q (w 0x134c15742fb82aa 0xdf41cf85790536 0x4ec16242af9762 0xdfc2bc839e858b) (w 0xb14438430189a6 0xc042748cbf1b96 0x328c2d682fb055e 0x177c2f187010956)) (q (w 0x642ee801902aa 0x13b40ac8cc2855f 0x177c15785dd0bc6 0x2ae2157c01902aa) (w 0x148c38084ab1206 0x5541578019072e 0x31bc4a88bae858b 0x17741cd82c5052e))) (q (q (w 0x55600c8155055e 0x33bc15c82b31755 0x314a157c1e50606 0xaf466f42b983ba) (w 0x2e5434f89d6858b 0xc0602b86ae85f7 0x54e0ad81530e81 0x15ca192cb810721)) (q (w 0x6021a9c3930b92 0x177444042d985b2 0xd9604788ba86c7 0x77416f81290685) (w 0xb144f0830901aa 0x35608682bd0886 0x24f20eec6d517d1 0x21fa1bdc5970bba))))) (q (q (q (q (w 0xa4c15c437f8bc6 0x34e0698a488573 0x19b41c787450695 0xaac56743978cf2) (w 0x8744698b708737 0x113e0d2872c87f7 0x211a255cda30f99 0x345b144e98bd2)) (q (w 0x13ce0d686b289df 0x4b228cc5a31479 0x4041a1445988b2 0x6e40de8d2d0612) (w 0x10ca291c1c9038a 0x1506270853387ca 0x1d3c3f884c11649 0x13b22a3cd8f105e))) (q (q (w 0x3874717454f8bbe 0x15e60e9850e8aaf 0x2772078c0f105e5 0x108413f42f399a6) (w 0x1f8c38187d30b87 0x171e3f287eb0fb2 0x29da28ec07b0a39 0x1edc3e9807b06be)) (q (w 0x1f643a387e30e06 0x17de0d686f88be3 0x6522fcc11114a9 0x6bc37d44b98972) (w 0x42c4fb461d8356 0x17de2fb871e8c4f 0x18ee38b81af0e71 0x2aca325c10b0d5d)))) (q (q (q (w 0x184232ac1b9038a 0xf2423e465d850e 0x11f61b589b08793 0x165a32fc1af002d) (w 0x168c21e85d911a2 0x1ff423e88028cd7 0xe8223ec7490ff6 0x11ea33cc9e3067e)) (q (w 0xf9c1ee85d50b0e 0x1a0621e8a648cfb 0x137234fc49314f6 0xe415f46e58926) (w 0x11842cb403991a2 0x13a4010474588aa 0x27cc08d81988f9f 0x227e1ee847a90d7))) (q (q (w 0x66232ec36b0cb9 0x186c1c648c781fe 0x23260ad89ea8c37 0x4b409882df01c9) (w 0x20046c1836881cb 0x10fa468c5b71102 0x10fe60081650216 0xd844b286111b2d)) (q (w 0x1b2c47e842b085a 0x7145b681c9038e 0x4440c883bb0f1a 0x232c1dd46cb882e) (w 0x13340a486cb11eb 0x1b2e20184bb087e 0x1f743e986e10e8d 0x58c33382f91286))))))) (q (q (q (q (q (q (w 0xba415583930ce6 0x269c135801303a6 0x15c02e80111782 0x15ac1c4814b0706) (w 0x58c46885f082c7 0x58e218814b026a 0xfcc10e83610f7d 0x1c54387871d0e0a)) (q (w 0x99c38082770e16 0x18742fb42e984da 0x10c4174816305f3 0x1740a581350976) (w 0x2c841c4833d00ae 0xba62db87e282c7 0x9ac3808d83043a 0xaac3a28509067b))) (q (q (w 0x11f44ac834b069a 0x19cc33a86670dde 0x17942ee84bb0726 0x9e46e243838bd2) (w 0x9b413387010be3 0x25644c4838c8bef 0x1ca40d5874891a3 0x142419e834c91f3)) (q (w 0xaac33987450cce 0x23e44ac88d1071a 0x2c840b185f70706 0x39c0898a3b08f6) (w 0x66446f845508c6 0x15c6048c01186a 0x1774365814b00ba 0x138409a85e90bca)))) (q (q (q (w 0x1e4419f839c82c7 0x44c08881c50392 0x23d219ec19911be 0x5240b9833d0d36) (w 0x100c0c2843f099a 0x23a414b8932867b 0x29da1c1c05d0022 0x29da34dc8731c62)) (q (w 0x1f643f1870300f6 0x36ca34dc69b0b6e 0x1a6c365cd6f06ce 0x774618469b8862) (w 0x1fd43f887fb11a3 0x9b46fd867891eb 0xe0c380869b1266 0x1f521c1c14b026a))) (q (q (w 0xd9c30843118622 0x1d2c40888191026 0x19e6474826d052a 0x220443c89a30eb9) (w 0x268c3f2490190e6 0x24f63f587e30e8e 0x21d441d8c3110b1 0x24042db893c9287)) (q (w 0xe0c21986790e02 0x28ec23d83bd11ea 0x66446f84550226 0x17402b8c091802) (w 0x58c19e80110296 0x17a42f285dd0976 0x13842018417026a 0x140c089866a82c7))))) (q (q (q (q (w 0x175400889bd08f6 0x10fc22a869f0a32 0x19f459683bb186a 0x1774270840302c6) (w 0x2ffc49741638bd2 0x1d1219ec11313c2 0x42c0888b65037e 0x58c2ee81951802)) (q (w 0x10fe33e88b48707 0x4440dc83bb1412 0x134427081950216 0x58c19e8383099a) (w 0xcf672488588373 0x200c3a483950ff9 0xe0e3fa87fb0e0a 0x199c45b82e91b51))) (q (q (w 0x25641c58673112e 0x19cc1c7438b9b7a 0x21421cac34d0cce 0x16dc38d46799c2e) (w 0x6b438f49018e06 0x2c8413b838b0c3a 0x38e4428438b9202 0x104c34a890f116e)) (q (w 0x36f420b869b1a92 0x140c6ce897f04da 0xe2c49980390e8a 0x1a7c51d847b077a) (w 0x40c0388455023a 0x300432184330226 0x13844f78195032e 0x17a42f285dd1812)))) (q (q (q (w 0x58c0dc89eb0022 0x250c2588678823b 0x10fa1c5c6ef127e 0xf7423d858f0a16) (w 0x27a4219843f87ce 0x134427081950226 0x6e44f5811d099a 0x31c42bf411d82c6)) (q (w 0x1a640fd863c82c7 0x2b8c168823109ea 0xe3c2fe844d0876 0xac01384808373) (w 0x21441a48832889b 0xda4339821d0c5e 0x15345ef46798722 0x204440388190d33))) (q (q (w 0x1a6e409874b1016 0x1d3c3a98c310ead 0x23dc49f834d06ce 0x24066808e0b0c62) (w 0x1de43a086990ef5 0x1b824a4c7730ede 0x2174428875701b2 0x75410b821b1b0e)) (q (w 0x233c6d688b703ae 0x18c447b8d0104b6 0x36668186350ca6 0xd2c0d980c10371) (w 0x23dc4ac834d0716 0x18c431786730dde 0x25246808d030373 0xe2c258866e83ab)))))) (q (q (q (q (q (w 0x2c6c3b541d7927e 0x23cc0aa867b0dda 0x343461883670d52 0x1dbc3bc87410efe) (w 0x264210bc5e50ee6 0x19cc31886ef12b2 0x7d4428421b8c5e 0x7d66808701043a)) (q (w 0x21d441d85cf10b1 0x104c419438b8f02 0x240431a821d0d22 0x177462e81ef07da) (w 0x10c420b85e90bca 0x2cfc284874487db 0x17a42f28b650126 0x2d3c1f781328cdf))) (q (q (w 0x2b8c1c7826d0616 0x142462943ef92b2 0x24cc01c82970e8a 0x18bc10a867307de) (w 0x446098e0b1202 0x12ec1f687010cde 0x27bc30484630bca 0x17a423f80e71476)) (q (w 0x302434f89270862 0x300422a847b077a 0xfbe08e84e10bba 0x19be0d381a10df5) (w 0x140c1968d9d1981 0xe465b874518ae 0x4ec07e866f1266 0x4742f4892707de)))) (q (q (q (w 0x28ec4f7860908c6 0x10c422a847b08fe 0x3004604869f09c2 0x1e0c38e43ef8bba) (w 0x250441d875f067a 0x105c2b5843107de 0x115423d83bd09c2 0xfbe08e85dd1802)) (q (w 0x1c404189ff0e01 0x1a4434d85470826 0x18d40dc82150dde 0x340470589010c62) (w 0x1cc21c5c38b1292 0x31ec39b872d0d32 0x1c022a3c949033a 0x1a6603880831646))) (q (q (w 0x1b9c34c84f9031d 0x3f401c87450a12 0xd9c0d0869b0a8e 0xef4073838b1ade) (w 0x11a425d85dd0bd2 0xe62f289491a02 0x140c33580cb0e89 0x11fc23d85e90baa)) (q (w 0x7744a144f988aa 0x21d441d8859067a 0x12ec1f784330072 0x105c4f7811d0bca) (w 0x11ec1de847f09c2 0x302422a8a3b09f2 0xe62ee8c01186a 0x1fd43a4813911e9))))) (q (q (q (q (w 0x2fa440341dd8ed2 0xa5c571880b1022 0x994348867304da 0x18d4317821503ca) (w 0xfb470589010e02 0x17a420b81dd042e 0x29bc38e42178bca 0x85c3c0883b067a)) (q (w 0x1774218869f0276 0x17942f4841703ba 0x1d4c4688756842f 0x252468085470e9e) (w 0x85c219838b1bce 0x39c0ee8039020e 0x28ec23d847f077a 0x27bc600841708aa))) (q (q (w 0x12ec2348c0909c2 0x4742f485e50bba 0x13344f484e08073 0x1bf42e1876a83bb) (w 0x85e3b787790ef6 0xd842e3899d071d 0xfb60a184b08717 0xe4270843f1659)) (q (w 0x10fe03c871c87df 0x138420b8c190822 0x50c25986a50d22 0x21d441d885907e6) (w 0x16cc41844f98f02 0x1a8c1f645c79072 0xc64517466b942e 0x20e4403872d050e)))) (q (q (q (w 0x1a666c788350e16 0x21cc43783610aa5 0x19cc3d2885d1022 0x18bc1d383f30dde) (w 0x285c3358a030c62 0x1c1c1b089b08aa7 0x1bb453587150e2e 0xfb435488f30c72)) (q (w 0x154c073847f086a 0x170c40545538286 0x154c428870f10a6 0x6bc39045538d32) (w 0x55408382170ed6 0x3064465867d0dfa 0x85e26685e5165a 0x18e40c780791c6d))) (q (q (w 0x39440a183ed0d52 0x10d42c785530a16 0x39c08381550d32 0xf74465867d08f6) (w 0x179421983d107ce 0x12ec27082171832 0x7741f784d1099a 0x12ec27c811d0072)) (q (w 0x133408e85e50bba 0x142c6f2411d8072 0xf7433e847b0b1e 0x47459684e107ce) (w 0xf3a01cc5e90072 0x44c45d8481089a 0x1bb43dc88be823b 0x26c20eec3610ce6)))))))) (q (q (q (q (q (q (q (w 0x1bbc6b242178eca 0x2b84339867511e6 0x2cb418c8d49072a 0x12441b088390e5a) (w 0x20bc4038493092a 0xfbe25d88331076 0x23cc20888bd1861 0x38ea27cc3f31276)) (q (w 0x23cc6184387870e 0x35bc339813d0a17 0x24cc6d9855395c6 0x9b42bb89c3070e) (w 0x124450e8347165a 0x177425d84d70926 0xfbc01c85e90bca 0x19ae2ee85e50072))) (q (q (w 0x16dc4e183870fb9 0x272442b8b2d0812 0x19ac26b84930922 0x19ae2ee80390bd2) (w 0x270c2db83870fc5 0x27244398b2d0812 0x177426b84930922 0xe433585e90bca)) (q (w 0x1c0414c87068cd7 0x1d2c3b58b5714d6 0x19f6686826d15c6 0x1d7c40c835f0721) (w 0x19ec31c861f0cfa 0x9b46868c310d52 0x1c0414c870e8cfb 0xd8410d867914d6)))) (q (q (q (w 0x1dcc42c880b1a02 0xa6438a469984da 0x86c33c8a6b0e02 0x1de443a881106c2) (w 0x9b434c8d0d0cfa 0x135c2488347165a 0xe41f7866b0976 0x30c210dc5dd0bca)) (q (w 0x44c4798195026a 0x19ae57185530ce6 0x190c08581110d65 0x19e609a813d032a) (w 0x19ec1c58113072d 0x19e461886a90d4e 0xe2e335836112ca 0x83c3808e3b0be1))) (q (q (w 0x266c05680b1011a 0x102c335826d0716 0x83e25d84d50d36 0x83a1c5c8f115c1) (w 0x124c26b845b165a 0x30c2107c491092a 0xc6419e838f0d42 0x220439f8b2d12b2)) (q (w 0x124c25d820f1032 0x2c92107c491092a 0x153418c87530716 0x202c42b8731165a) (w 0x83c1c5c85910a6 0x124424a84930976 0x16dc06b86e8841f 0x199c31581d70696))))) (q (q (q (q (w 0x16742cd86730cea 0x1d5c4c18ae1027a 0x1cdc59683610632 0x21d4428881110e6) (w 0x124c24a8491041e 0x17a42ee84bb08d2 0xe41f785e50072 0x75e10d85dd0bca)) (q (w 0x8541cb85f70aa5 0x1efc03880e70d4e 0xd840ea85cf14c6 0xfcc34d89491a1a) (w 0x3532107c4bb165a 0x1e0459689590632 0x83c40c88810e7e 0x12ec1c584bb07e6))) (q (q (w 0x354011892e841f 0x1f8c13580a90802 0x1c0438a821501ce 0x1e41ca8e0b1106) (w 0x1d5c0dc80710106 0x75418c840b02c2 0x27245968d0106c2 0x21d440888730e6e)) (q (w 0x1254248820f0ef2 0x12ec23484d70926 0xe42f485e50bba 0x17741f7821b03ae) (w 0x1d3a011c0390bca 0x1244596872d0356 0x35ba06ac807092a 0x23cc0dccda7049a)))) (q (q (q (w 0x1d5a0eacdb303ba 0x77639b81d78356 0xe1c4998b2103aa 0xd1c59685771386) (w 0x124c24a8491143a 0x17942ee84bb09ae 0x8c06a80390bd2 0x26c46e241d58072)) (q (w 0x1b02107c8f30dda 0x1c04038854d04f2 0x4f433c81970eb2 0x326c31d421b826a) (w 0x1bb408987011362 0x1efc479820f043a 0xd841f9821b1862 0x1cc40d587528437))) (q (q (w 0x12ec596821b049b 0x86e2498491092a 0x1cfc59681ab0ebd 0x86e24884950436) (w 0x75a1c5cb2d0d35 0xe2c10d8737165a 0x17740ea84950922 0xe401180d50bca)) (q (w 0xfcc68687be83ab 0x1dcc0d0875283af 0x75e4ac81d70437 0x1d2c395819d0ed5) (w 0x75e10e81d6872b 0x75c3bc81a10ead 0x4ec14c8701072a 0x12542488347165a)))))) (q (q (q (q (q (w 0x35606a84bb09ae 0x25240ebc1a50e3d 0xe2c5968de70a8e 0x75406a84950922) (w 0xe42f285dd0046 0x4f41b387be8047 0x369c0eac3f301ab 0x2d7c354438b9ade)) (q (w 0xcf438e8c3100f6 0xe2e10e838b10b2 0xe2c1f7c2e910e5 0x14c438082390dce) (w 0x9b415182a5052e 0x124450e8347165a 0x177425d84d70926 0x8c01c85e90bca))) (q (q (w 0xe2e0aa86e68473 0x6e4107c6cb041d 0x5546d941b982aa 0x55417441b98372) (w 0xe2c0dc82e990e6 0x12ec2498491165a 0xe42f285dd0472 0x3640fa41b98046)) (q (w 0x18ac47b86ef00b6 0x340c6808631119e 0xa5c380819b03de 0xd1c596826d054a) (w 0x177426b84950922 0x8c01c85e90bca 0x369a06cc56b0372 0x554680820f1862)))) (q (q (q (w 0x5543f5419b9292 0x1cfc3c085cf01da 0xe2c174819b10b2 0x124c24a8491165a) (w 0x17942ee80d90976 0x3660dc80230072 0xd1c59682a50275 0x7be26b84950922)) (q (w 0x379c0cd85470ead 0x12542488b2d0716 0x3640f784bb0926 0x17942ee80230372) (w 0xa1c53640238072 0x66e10b89b281b3 0xe1c0dcc5b70fa5 0x200444385dd1386))) (q (q (w 0x10242488b2d0926 0x1bd20f7c5e91392 0xc640f7847d1466 0x200439488f90e92) (w 0x124c24a8491165a 0x177440185e50976 0x8c3f680390bd2 0x1a841c941ef8bd2)) (q (w 0x23e43a483191436 0x125459688010e52 0xd1c1f5826d0926 0x1fd401c8887143a) (w 0x1fb43f885e50ff6 0x8c3b485dd1006 0x286a0fac5e903de 0x1fec3a4847d11f6))))) (q (q (q (q (w 0x1da40fa86c31006 0xe425d87ed03de 0x1fc42f287f50bba 0x6e20f7c5e90046) (w 0x17a4249880102aa 0x8e011803903de 0xe668a80ed1119 0x30320dcc5a514ad)) (q (w 0x1a8c61841ef8546 0x83e2968aee83eb 0x85e40b85b3101d 0x32f211cc0cb0dfd) (w 0x23ec61842e98656 0x303c3bd43479362 0x219c2dd87e4870f 0xcd44ef8c0c8717))) (q (q (w 0x11f62dd87028803 0x5a0ebc1a103ad 0x153405f453180f6 0x61e1998186817f) (w 0x1faa2a3c3f31429 0x388443245538b76 0x167621684e08b37 0xe32211c42310f1)) (q (w 0x9b41c645cf84f2 0x17de45488128be3 0x75c39081ab0e81 0x115444741d7872a) (w 0x1d7c0d08818872b 0x1976210865c8cd7 0x33d233cc1390071 0x79c59a467d91e2)))) (q (q (q (w 0x7d60fa818a8d33 0x151a34fc49509c1 0x14f2374c6a50da6 0x1bfe41d88331b1e) (w 0x144a0efc1df164d 0x1dea0f3c3cb03ce 0x144e3c087790a8e 0x29aa33ec67d1361)) (q (w 0xa1c4b04745834e 0x6b437e476580f2 0x30bc3bc47838e82 0x1ee610487848f4b) (w 0x1e0a42ec4750609 0x12e423f466f8cde 0x28ec1ca8c368973 0x16dc43e47838046))) (q (q (w 0x2cb43618abc9107 0x2fdc08681ba911b 0xaac4c5488f8612 0x79459483090616) (w 0x22f60138bd69153 0x1e0a468c1350969 0x2b6c56c8783936e 0x23c64238493147e)) (q (w 0x2c2a47ac3f30a7d 0xcbc2d548fb8a5a 0xcd458788fa8b57 0xcd62ba81cd0a5a) (w 0x3c607b80f10ecd 0x35207bc85d0b2d 0x3561f9821d0982 0x1efa42ec2690e01))))))) (q (q (q (q (q (q (w 0xa40f848fb827a 0x182e30584d883e3 0x24060c48a171a1d 0x632497cd2b0e19) (w 0x8ec278494180f2 0x1ffa4a1c5730ae2 0xd9c4d844ad895a 0x17ac43f87ff10e2)) (q (w 0x25824a4c5e10bde 0x188613c88a50c42 0x18824a7c2e5197d 0xbbe041827905de) (w 0xbdc36b8639188d 0x333413d86570ae6 0xbde41b80830e32 0x2b541ce829b129d))) (q (q (w 0x17641758a371a32 0x220c330849b066e 0x35d468c82550aaa 0x220c330849b066e) (w 0x253a310c2eb146e 0x346456a839d0512 0xcdc2ec82eb146e 0x1c0444186610936)) (q (w 0xdac2fe46218c42 0xbd4178898a929f 0x4dc6bd8a2505e3 0xbd63ff875b12ba) (w 0x17d244dc89b0825 0x332a2fac4dd08aa 0x254652b8d7505c2 0x28dc08185f51541)))) (q (q (q (w 0x220c330849b05d6 0x31b4043826a92db 0x1c0423d86af044e 0xbbc22a84e705ea) (w 0x14cc43b83bb165a 0x2b5c56c83e50c12 0x1df426e84e113de 0xbac51b85f312da)) (q (w 0x220c330849b106e 0x2aea177c621102a 0x13742708903098e 0x126c177887f098f) (w 0xc02177c6611106 0xc060cc819501a2 0xc2c28a8a790719 0x139e13c85d90baa))) (q (q (w 0x1c644b8cd570eb5 0x25b43be81a70342 0xbbe310881505de 0x104a310c4c91119) (w 0x188426e48899112 0x124c1758a37111b 0x19e24b6c6611106 0x17bc43f885506d6)) (q (w 0x25b417a875b0bc6 0xbd6177873b034a 0x1df22f7c2e10675 0xef420942f585ea) (w 0x254420b88888cf3 0x18d4348849311e2 0x220c03c81a3031a 0xbac51b85bd0cc2))))) (q (q (q (q (w 0xbbc39d80ed106e 0x13b46908d049113 0x16ac65f8aff0ab6 0x235421483bb091a) (w 0x1c641528aad062e 0x14842ba83351112 0xbac51b86611106 0x13403f8a8a866b)) (q (w 0x12c425984130876 0x18c431a893f0d22 0x4e405983bd15f2 0x115442a811708f6) (w 0x1d6c25d89b70c12 0x26b422486d109ba 0x19843d688270776 0xbbc39d88370b7a))) (q (q (w 0x109c20b82eb0efa 0x1fe441871907ca 0x10a65148b4b1585 0x16ac2ec8aed0731) (w 0x10a46458cbf065e 0x28dc4418d1905de 0x2bb41ce439985d6 0x32fc19785ab0bb2)) (q (w 0x220c68c83990536 0x205438c82eb146e 0x198426382f500fe 0x1fe33088830926) (w 0x288c08b84ed03cd 0x11ec2408453019a 0x28dc33088830926 0x1a4420983bd013a)))) (q (q (q (w 0x3b40d1818d0c6a 0x108403c82ef0e76 0x205419a887700fe 0x20dc175877d05ea) (w 0xbdc548896683cf 0xef40f387cd04f6 0x63431a86910826 0x27403c84210346)) (q (w 0x205419a887700fe 0x3b441b8a3705ea 0xbbc39d82eb0efa 0x1ffc5a2875a80ff) (w 0x1cec1868ae1141e 0x192a0f3c07f05de 0xbd65cb81990222 0x5ac30b84510d39))) (q (q (w 0xd9c37080c10bfa 0x56c42a87ff0962 0x4d4357804902ba 0x6640cb81110216) (w 0x1fc2de87ad104e 0x42c0cc40498cc2 0x13646248aa485ef 0x125c5f48903077a)) (q (w 0x177c2f0887110aa 0x150219ac493106e 0x274210833513de 0x15ac41b82eb146e) (w 0xcd633088830926 0x17440a89050a91 0x1ffc1b3819709ce 0x21c44b585ed0f9a)))))) (q (q (q (q (q (w 0x140c2078be907e2 0x11ec35783bd0a0e 0x1154085875b10aa 0x2b5c2308b2d136e) (w 0x137443f8c190da2 0x16742638a3509c2 0x124c56283350e32 0x20dc1758a371106)) (q (w 0x1c42b5866100fe 0x12404087cc866b 0x215471584c1174a 0x42c357815d00a6) (w 0x1d6c0cc81970222 0x79c40a8ca105ea 0xbac51b888310fe 0x198403f82ef106e))) (q (q (w 0x187c316867b00e2 0x1a3c377893f0d2a 0x131a040c719066a 0x220c04081e78926) (w 0x12ec37240818cc2 0x215409e8c310733 0x178c2f088710ffe 0x130402444298bbe)) (q (w 0x1d4377861f0c5a 0xbd43ad842910fe 0x24fc34a808100e2 0x20dc03f83350d1e) (w 0x2522024c8830cc2 0x1d6c02488550732 0xcd434786ef05ea 0x198403f888300e2)))) (q (q (q (w 0x1d649c8b7a8093 0x18c14d8085014d 0x16ac0858cbf0d5e 0xeec21986d1008e) (w 0x13845628401157a 0xbac51b849313de 0x220c330807f05de 0xf944db40818ad6)) (q (w 0x124c27084c709ba 0x220c33080818102 0xbd633c85108537 0xcd61f9821d18f1) (w 0x1c0438c808d00e9 0x1fc3308b7f01b2 0xbbc39d829b102a 0x1c645748d5080eb))) (q (q (w 0x334357815d13d6 0x2b1423d848109da 0x104c1de84930bd6 0x20dc1758a371106) (w 0x2054024866100fe 0x25d4339893b0536 0x33da03ac0750cee 0x14c715415d882e)) (q (w 0x2a1c04289eb04da 0x42c28a85290d5e 0x131c26e86d115ae 0x2054186815d09c2) (w 0x2b14177873b0536 0x28dc03f88830926 0x2bd203fc66105d6 0x104c4e985d5077a))))) (q (q (q (q (w 0x19cc543893b0a2a 0x1fc38c80d9050e 0x1242b588370926 0x1cec14d8815061a) (w 0x19840ae807505de 0x124c44640499106 0x205203ac1ab0eb6 0x1cec02480750102)) (q (w 0x19841758a3705de 0x8245f040499106 0xb842ba85a70676 0x1d456c8ab880eb) (w 0x14842498a571aea 0x28dc177804910ee 0x12617588830cc2 0x143452982ff08fd))) (q (q (w 0x96c60e841280eb 0xe4c33988971276 0x1f3438c89d1035e 0x9b4146829f082e) (w 0x13b42ad88d514d2 0x32fc39d883700ea 0x205418582e10656 0x295c107895115b6)) (q (w 0x1243f38e030bb6 0x1bac26f40758a42 0x1d44e58add084a 0x10946cd40758a42) (w 0x27a42af8a6880ff 0x295c10785a7197e 0x1d4572807f1396 0x1d602487e70a42)))) (q (q (q (w 0x1fe03a81e712dd 0x206457888b15c1 0x2b6c4f483951571 0x1d44b7849300fe) (w 0x1d44b7849309c2 0x1fe48182f280eb 0x366317867315c5 0x9b40aeccef0e01)) (q (w 0x9ec0ae41e78616 0xdfc4ae415d84da 0x33d40f3838e8537 0xf5c20941e78722) (w 0x188c3488943013e 0x18d4167831512ea 0x3bc6348765151a 0x104a04fc2790106))) (q (q (w 0x1b3431c893b19f2 0x176c28a8d510dae 0x27c39d832b094e 0x1f9c3d68719199a) (w 0x1d443b85c10092 0x27e3be88370106 0x14e4239843707ed 0x147c342856f090e)) (q (w 0x104c20a841d0832 0x19140ed80010786 0x1864309868b0d7a 0x194c34882590466) (w 0x7dc167864f12ea 0x23644b086330c6a 0x20c0778c6912ce 0xb3c48e400184f2))))))))) (q (q (q (q (q (q (q (q (w 0xe441c9823b03ee 0x194c339856f04b6 0x9e431a862f12ea 0x16bc26784e28467) (w 0x11941738c190776 0x8cc62380e7025e 0x129c6a385db0a2a 0x439d84a90656)) (q (w 0x1f9c3d6882710be 0x1d443b85c10092 0x211c3be88370106 0x25c439d400189ee) (w 0x1df400081a50342 0x1c640d3809e8003 0x13dc3be88470002 0x1374310875a8003))) (q (q (w 0xdac46c409f8342 0x1b4431080e70eb6 0x13744f7887f0a66 0x20dc04184c709c2) (w 0x27c03a887704f2 0x63be80010926 0x124c46b854f13a5 0x4be0738940813f)) (q (w 0x1b5c18586391652 0x27c28a8d51150e 0x1243f38719199a 0x20dc3be807510ee) (w 0x162204fc0010e02 0xc0c086828b198a 0x7945948cef0bb2 0x4345c3423395e2)))) (q (q (q (w 0x314c13286af111e 0x32fa14fc0490fce 0x27c119828b0642 0x2b44578829f04da) (w 0x438081e50926 0x176204fc0490fce 0x13b2119c321189a 0x1a641328bc90446)) (q (w 0x2f944cc42238516 0x46400588bd005e 0x33bc18184a70566 0xc8464f82331652) (w 0x1f9c000870103ca 0x33ba159c09f0092 0x88c65f83290522 0x88e02487e703ca))) (q (q (w 0x128c594802f0799 0xbe578832903be 0x8fc45e8cbb1791 0x7945948cef18aa) (w 0x1d94077873a85cf 0x32fc173830b0656 0xacc1118719005e 0x1243f3809f108e)) (q (w 0x20dc3be807510ee 0x32fa04fc0010e02 0xce467782330516 0x1cec38c832b094e) (w 0x79404f81a5034e 0x1243f380010e02 0x317c31a40018efa 0x68c2eb818d0a2a))))) (q (q (q (q (w 0x9b45d282db00f2 0x33bc62a838501ce 0xc9c15781e51652 0x27e02487e7102a) (w 0xffc07386b712cd 0xdc6a1826d03a6 0x1f3419387c90742 0x20544a6873b013e)) (q (w 0x21dc00080490fce 0xde3be883700ea 0x1f241d08247197d 0x22c2111c3271882) (w 0x8ce1938e4706e6 0x74c31c812f060d 0x20c5cd86570dae 0x43e48814825f))) (q (q (w 0x377a157c0490fce 0x259c0e982af06e6 0x3394249884701de 0x68c0978515187a) (w 0x88c38c8ccd02ba 0x1cec04f87cd006e 0x440a894d064e 0x1d443b80490fce)) (q (w 0x14ba000c8370efa 0x2bb466d837302b2 0x29cc61e83270c16 0xf9c25b8a3e806f) (w 0x1d401b8cd10a5e 0xc9c0698447187a 0x25bc2498a7308ae 0x1f9a01bc0490fce)))) (q (q (q (w 0x1c6204fc0490f92 0x182c11184171c0e 0x1f34041809f05ca 0x29cc28a8c4f006e) (w 0x1243f38327187a 0x20dc3be807510ee 0x44b7849310d2 0x16a42f18c54806f)) (q (w 0x1f9c66d8af314ba 0x27e2ed85d90092 0x34e1f084b71549 0x115c04f8a3f00fe) (w 0x1d42ec85db189e 0x27e000896f0926 0x1fc1db80d3189d 0x1d4000896f0926))) (q (q (w 0x17543008ad680ff 0x44b7849300fe 0x1c64073876480ff 0x104a069c42d1196) (w 0x2a1c33984fb1276 0x1c6403c82870726 0x299451e84571832 0x1fc51f841701a6)) (q (w 0xc2c195873b034a 0x25bc01b8815013e 0x1df441b800110d2 0x1d443b80490fce) (w 0x111c0af8aca8003 0x4741e780d10062 0x1d44658a3d08ae 0x1f9c089847f0902)))))) (q (q (q (q (q (w 0x25bc24980010092 0xde4b7849309c2 0x44c03fc5f508fd 0x402487e70926) (w 0x27443e6409f806e 0x13b449d88d70826 0x274c1c985df0ce6 0x21dc04e8421050e)) (q (w 0x205441b803700ea 0x1f9c2ed830b187a 0x32c41e640d38092 0x6bc069411d8b3a) (w 0x41de811d0e32 0x1cec61e8815013e 0x1243f385db0656 0x13b42bc825a81a7))) (q (q (w 0x274c33985df112e 0x2740d7897b00f6 0x13744818ad6813b 0x9e404e87190b3a) (w 0x1cec06989530f9a 0x176c40a830b0656 0x1f9c03a8877187a 0x27641b80370092)) (q (w 0x1d6c40a836b09cd 0x240c5968a7310fe 0x137458287cd082e 0x1d443b8c9b09c2) (w 0x149c00080490fce 0x6bc39d40d3806e 0x1f9c185832b150e 0x195a08ec2870092)))) (q (q (q (w 0x2ca40e987cd13a2 0x1f9c143811d060e 0x47666687190092 0x47440a8b0514e5) (w 0x21dc04e851501a6 0xdc02487e700ea 0x2ca40f48e2c813b 0x403a8c39060e)) (q (w 0x27401b80490fce 0x47602b8e4281a7 0x4be19381950332 0x2c342ef84ed15a5) (w 0x34c5bb809f0bae 0x27402487e7006e 0x74c0f284aa82b3 0xbd20aec0490fce))) (q (q (w 0xabe0ae883713a2 0x254c4fd8c171599 0x24ec0ae82af0e02 0xc2c1c98673112e) (w 0x34c14381af02b2 0x1d443b8719199a 0x274253873b013e 0x401b812f102a)) (q (w 0x24da069c0490fce 0x1abc1b589d703a6 0x21413c887f0356 0x1f34583875b00e2) (w 0x32c42138a830332 0x4bc40a80d31936 0x27425389cb0e76 0x1d443b80490fce))))) (q (q (q (q (w 0xb3204ec0370002 0x253c58b80d7086e 0x21c42ef887f0982 0x1bbc1a5834d043a) (w 0x19d433388f30c56 0x255c3e68cf50ce6 0x21540d587ff12ba 0x1d6c09a815b00ba)) (q (w 0x1a1c4f58085187e 0xdc03a88770b82 0x424357809f108e 0x1f9c080873b021e) (w 0xaba069c0010092 0x24ec4ba8d510a2a 0x20dc3398677112e 0x35e38c8287199a))) (q (q (w 0x1640288cd502fd 0x1ffc3ad8153168a 0x4040c28ae306d6 0xd6408781090d5e) (w 0x18342e68a52825f 0xeec48189ef080a 0x13b45838c4919b6 0xd64097887f0bbe)) (q (w 0x35c1c98cf50616 0x21dc143809f006e 0x34c38c81af00ea 0x1f9c04e81010e76) (w 0x255a097c0010092 0xbc0478c5312ee 0x34c097870103ca 0x27c01b80750712)))) (q (q (q (w 0x27408781090d5e 0x27e00080490fce 0x302c639842713c9 0x14c172837901a7) (w 0x1a1c4f58223187e 0x1f241d0891f0466 0x1abc04f8815064e 0x27408781090202)) (q (w 0x402487e700ea 0x150c2be4001806e 0x322446b40378a1a 0x21dc06b8701179e) (w 0x37d41088209006e 0x44c1838155102a 0x1243f380011352 0x125425c84dc80eb))) (q (q (w 0x1f345c98936813b 0x20546fa81d303ca 0x1243f3811302aa 0x387204fc0011352) (w 0x1d41a140d793ae 0xc2406b830705aa 0x1cec18c8393013e 0x55440a8113013a)) (q (w 0x21f402487e71352 0x5245fd40758002 0x6640ca87190eb6 0x1cec03a81af0356) (w 0x44c0aa8815013a 0x44d480490fce 0xb542928bae80eb 0x2741848037139e))))))) (q (q (q (q (q (q (w 0x21dc38081e519e2 0x20546fa828704ee 0x1243f3811302aa 0xde13680011352) (w 0x122c0e88be110ed 0x1f3423f848304f2 0x32c464d80d70602 0x205413680370e32)) (q (w 0x1243f3811302aa 0x257201bc0011352 0x27670e8c8102ae 0x344eb81e51c5d) (w 0x8940af84ee813f 0x65402b809f0d5e 0x2740898df50332 0x55440a803700ea))) (q (q (w 0x1243f380011352 0x33140f981da806f 0xc1c1848649139e 0x96402781d30c2a) (w 0x18bc44b818b04b6 0x19cc07380e901d6 0x1dc13b8393155e 0x8a42764075834e)) (q (w 0x273c66282091496 0x2760f28b290612 0x9b44ab807112c1 0x4343578c53044e) (w 0x79404e80e7022a 0x1cec18c80750e02 0x13dc43e87ad104e 0x55440a81a71bea)))) (q (q (q (w 0x1243f380011352 0x2d0203ac0370efa 0x33bc0f285df139e 0x2b84136870110fe) (w 0x18bc339839312f6 0xdc3be81a71bea 0x205439d83190ffe 0x21f402487e702aa)) (q (w 0x24c5b5409d8002 0xb5400680110686 0x79459483091596 0x22dc2f58870813f) (w 0x25ec42a8673112e 0x1f3403b82771a52 0x1df40d38df5013e 0x1cec18c87ff006e))) (q (q (w 0x1243f38155102a 0x438c809d10fa 0x39c4a08836813f 0x41c24a807e81af) (w 0x27406b809e80ff 0x205438c81a700ea 0x1243f3800102aa 0x37d403f80370efa)) (q (w 0x1243f380011352 0x276477841280eb 0x44d4807f1be9 0x21da04fc0490fce) (w 0x25f413682791a9e 0x1d40e888370106 0xc6401b877d034a 0x74c43e8155102a))))) (q (q (q (q (w 0x46fa81e50f9a 0x51206bc0490fce 0x4433980990cce 0x2ac43f809b141e) (w 0x10342ae85590eb6 0x9e443b857f1506 0xdc3be81a504da 0x21f40aa88150632)) (q (w 0x37d40f287cd03d2 0x30644e480490fce 0x124410280750916 0x26a439d80d70902) (w 0x25f204cc09f0002 0x1df40d280991c1a 0x27c39d8319006e 0x74c43e8155102a))) (q (q (w 0x46fa81e50f9a 0x266a04cc0490fce 0x10c410280af00a2 0x9b413c8877062e) (w 0x4343578e0d12fa 0x7a40f087cd0132 0x1d46fa81d303ca 0xc6401b877d034a)) (q (w 0x55440a809f0e76 0x21f402487e71352 0x283c14d40998002 0x12b204dc75b071e) (w 0x18bc0c58b5b026e 0x6943ad809b0ce6 0x205418c80370efa 0x21f402487e702aa)))) (q (q (q (w 0x188455c409b8002 0x44d48df50136 0x137a055c09f0e76 0x44d48df50c42) (w 0x26e04f873b0136 0x18bc49d889b0319 0x229414f870081af 0x20dc22680d70ce6)) (q (w 0x105c60c80a50916 0x1c405588770136 0xdc3be81a500ea 0x205404f873b0632) (w 0x1243f389a902aa 0x3a604c800110fa 0xe4c452826d10b9 0x122c41b80d70ce6))) (q (q (w 0x26c43b84171832 0x1df40d280750156 0x27c39d8319006e 0x1f9c4d48155102a) (w 0x264000887d0092 0xad4447409b81d2 0x22841158df1044a 0xa2c5598cbf09da)) (q (w 0x324c4ab82690532 0x3a404d8e0d0e02 0x37d402487e70132 0xdc3be80011352) (w 0x14ac3e1400180ea 0x62a01bc5db0bb2 0x1f6c0c64049826e 0x46204cc07700eb)))))) (q (q (q (q (q (w 0x263a04dc00b0022 0x2e4027801b03ee 0x6340c5825b04b2 0x27e1678639121e) (w 0x2e400d804f0c2d 0x311c0c5825b04b2 0x6e041862f112e 0x13e534824b07c5)) (q (w 0xe42055c1fd09e1 0x27e33d8393013e 0x2e633d890f1ac1 0x4b206bc08f1671) (w 0x1672074c4dd12c6 0x253400c4119894a 0x4be3a189b48033 0x104209bc1a30e55))) (q (q (w 0x1ba450d41458daa 0x55e35184b482a7 0x1c020acc0790e2d 0x3c652415d84b6) (w 0x293c2ed417f8026 0x8ec11b834c83a3 0x7de590831083c3 0x31a20fecc1909bd)) (q (w 0xc845c64223834a 0x89e26984dc844b 0x29aa114c59d1a11 0x22ba115c411128e) (w 0x1042119c14302ae 0x12ec34884d9082e 0xfcc0c581f50c6a 0x382c48087f4846f)))) (q (q (q (w 0xe60d280388477 0x1d3a125c2870ae1 0x11bc0c4429b8342 0xabe09c8af8853f) (w 0x178c4218bbb1095 0xad621082b38bda 0xdb41ba82731011 0x20246b5872e84e7)) (q (w 0x1dc2166c1ad0352 0x232447242cf9ab6 0xb6e3b8892b18d6 0x674173c0190e5d) (w 0x34a177c7510042 0xb944f58053187e 0xc9c5ca88ff11ca 0x55400c8cb10f92))) (q (q (w 0x20fc44c82ef0ee2 0x1cba00cc4e90042 0x1f40d581a105b6 0x22ca069c0191012) (w 0x2a0c6aa8a811396 0x6403e89eb173a 0x202416780d30ea2 0x53416742db8032)) (q (w 0x64404807d05b6 0x8200cc0d30ea2 0x7c0a6807d121a 0x34e07f8199032a) (w 0x841b88b151459 0x347c26f840702aa 0xb3e0b484a71432 0xb6e41e82b31aed))))) (q (q (q (q (w 0x20b416d82c10041 0xa7411f8a99108a 0x18dc6b384170992 0xb3c65b84e109ba) (w 0x35a43e0826d125e 0x69c4048d731ada 0x6438680d30ee2 0xad442240d3801a)) (q (w 0x9b41998637053a 0x1c341cf839d1ad6 0xad6010882d0032 0xdbc31b8333007d) (w 0x57c41e82b504e6 0x1c400f890d0042 0x1dc407f8199032a 0x1d440d6819f1012))) (q (q (w 0xfe00c870d01a6 0x34e0a68ba71689 0x8407fc7c902a9 0x20240d1877101a6) (w 0x1cbc0d48751035e 0x57e00c870d007e 0x57c6b3832318f9 0x34c0108a810332)) (q (w 0x68c40487510ee2 0xfc39781af0352 0xfe00c870d0016 0x135c069cc4905c5) (w 0x1440aa88410bb6 0x32044728b9700ae 0x243439781a90ea2 0x23ac01f80190e1a)))) (q (q (q (w 0xc8c1d0820d0416 0x1cbc1678cb682bf 0x1dc40cf81a30ea2 0x57e00c870d02be) (w 0x12c3a881a905cd 0x64386815f1ace 0x300c0ca404b81fe 0x68c3a88771029a)) (q (w 0xcbc3978d9f0352 0x8400c870d066e 0xe7c1ce82090096 0x23940ad82c081ff) (w 0x57e010803f1256 0xd5c4c380c70581 0x1dc40cf875102a2 0x279c31b8d9f02be))) (q (q (w 0x8401f80190e1a 0xe7c1ce82090096 0x37408d40c781fe 0x68c0a88771032a) (w 0xcb4166872f0ea2 0x64386839d018e 0x31e0258021007e 0x6a43978925196d)) (q (w 0x9cc1b787510c6e 0x12c01080c706e2 0x127a010c0190e1a 0x29f2025cc5b165a) (w 0x20f2063cd1f024a 0x31c26e84c90566 0x9dc02588450842 0x239403887c1105a)))))))) (q (q (q (q (q (w 0x24ac5a28d31032a 0x1cbc3a8877102a2 0x20240d781ad034e 0x1c3401f802100fa) (w 0x2840bd40198032 0xfe16e8b108043 0x51a050c5030ba9 0x17bc2ed40c7865e)) (q (w 0x20c59540ff8baa 0x99208dc279114a 0x240a0a3c26703e2 0x24d20a8cd590232) (w 0xfcc25a415f865a 0x7c64db84dc82f7 0x47a115c0790455 0x2f405b81891a4e))) (q (q (w 0x8246cf40b78876 0x47e1cf839d017b 0x652139c9350fa9 0x179443b42b3963a) (w 0x124c3c142b590de 0x1e8a167ca3f059b 0x17a443b42db8342 0x86e10d880a85cf)) (q (w 0xbbe43a84c10ead 0x1d72179c3c70f01 0x1ff217ac8170342 0x95a180c8530286) (w 0x22c41d0425784f2 0x12d2186c3270f92 0x1440374311886a 0x15c2037c0af0162)))) (q (q (q (w 0x106434140af9772 0xc5626984de8163 0x29aa18bc0830829 0x3da191c2871122) (w 0xa343b1433b8bce 0xdb613c89b286af 0xc5a15dc2bb0001 0xc321b7cc47128e)) (q (w 0x18c715430d8bc6 0x1ee462a40638016 0x246c2c143738402 0xa7c54b43759506) (w 0xa7e479862f0272 0x17fc14f85e5070d 0x433986750dde 0x27a42bd43798982))) (q (q (w 0x295c290854b093a 0xdac2cc83790bfe 0x1dfc3b58777129e 0x19cc33a829f0dde) (w 0xde626085b50b72 0x35146ba8a2112fd 0x17940f3877b0a42 0x9b400084691216)) (q (w 0x79c3c3437f8722 0x351436c863d0f52 0x114427a85990b3e 0x253c16885ff047a) (w 0x18a4376816d02d6 0x16f41bf8139053e 0xc2c26085f30b6a 0x283c1b5839103f6))))) (q (q (w 0xe4e22887d086ff 0x5ac4a782d104de 0x33bc31486ed0e02 0x21843d88139053e) (w 0x16f41bf877f0fd2 0x9b418584c10b6a 0x283c1b5839103f6 0x17fc11e839284df)) (q (w 0x5b40b5894f05a2 0x4e414f86290dda 0x9bc3d0877710b6 0xdac507839103f6) (w 0x9be26085b50b72 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,242),(1,252569993152190516990543462439),(2,297137347494770285183347638311),(4,14499438098204019736582),(7,98967590600839),(9,98967590600843),(10,8523413693229423755432),(11,657604719695413264),(12,14362001441),(13,8377647825138995449960361045000223),(16,65591937160266257146192015),(17,133605495619799),(18,8486331036855090684078),(22,70729023424464184121835655),(23,9187518997881305817257),(27,9187564034978970435768),(28,2398346975798534291481),(31,136904768463029),(33,954875282531164297),(36,10551803340134145040398),(37,16174522521),(39,1121528813870252205),(45,9298212957725321977899),(49,53199119393181497205833867),(54,66498447197157976588845200),(55,62871669684270893469147272),(58,14508844018487257410486286),(62,117660630597718),(63,127008022913177),(64,309512515282083774287235506190),(75,95668115996815),(76,14508844018487257410486289),(77,963857191877664907),(78,1364634672860545038),(79,71946493676246668789299004826024402958),(80,9187577554025263595719),(81,114910240563337),(85,297137347494716231541116469282),(87,34156139261164601313984526),(88,1002765587665289297588608630850),(91,56161667886908894238892205559460872217),(92,1072111387911702669827462397966),(94,101716906614955),(95,896306371543924372040243961903),(98,87421241958547),(99,1121529913448865973),(105,4868323061665927315697924033347724),(106,37782879876059936313434141),(107,8892118868581959327883),(108,10588994084000791658528),(110,7121258451406152687760),(114,65289816381322892860866696),(116,7969804172997873025160),(120,963870386419859479),(123,604188189753717388217981264050),(127,75264192533143952200892568),(140,13490135185),(141,279798327561762288056119066655),(142,8523224525001234538639),(143,106115490021547),(151,8486326530506415587471),(155,7084234306634415071249),(157,711654513233231905),(162,1562793056464879630),(163,8486322025807343861928),(168,16979796113),(169,309519165923793816569373777949),(170,16644579511),(171,1292583126337929242),(172,8855085735304879136783),(174,1360182748199043086),(175,8892199941622327533721),(176,981886983952629915),(177,72846414644858892733243558),(189,12765628834200420999194),(191,810744151738220686),(195,106114617516185),(205,940945658153299779342303985744),(218,5821316506247402456388216608251918),(219,23757373539),(220,9187573055923462799541),(221,94018043199622),(222,98416089710726),(223,124804368777350),(224,145657802037907904221885465188475355914274),(225,153824246902122092289668271055942659096593),(226,92918531571846),(227,95117554827398),(228,99515601338502),(232,9187564043775399035049),(234,309517351981630540618521722909),(235,864778000343957537),(236,16175038609),(237,10847144912192706764806),(238,8633778871607937736737),(239,1121523314097250473),(240,1414190210337841178),(243,96722588789153246367678496),(245,819750800968704143),(246,1035927981531660455),(247,136905372475561),(248,14698610888),(250,264946977058585738679398121486),(251,1116998272919207993),(254,14765686929),(255,8965946382770263793802),(258,109962371203209),(259,981871590654828571),(263,1121528812863414441),(265,128103306305670),(267,136354878455872),(269,8043645194137707954209),(273,86441406191734919298015257),(274,75264155491030968220926090),(275,16980312221),(276,16980312209),(277,24181431311140196295327761),(278,1053944579064430763),(279,1053944578930204810),(281,27506087995559712257204238),(283,534822439094622193466812350478),(284,102266997989527),(285,86446239720617418101612566),(293,13577312604387119996945),(294,8043483061248158343201),(296,2170470394864720200476963125854239),(297,71333560143779537324466315),(299,11142342363015744405542),(303,6789226075725338370219),(311,792329382324614047614437163037),(313,72844717436315521306329142),(319,309519165923712737481087778833),(333,702604427185627167),(335,124826202971104286670577693),(342,136904030511321),(343,10551947467966604615705),(344,1378131176279400466),(345,6715331001492758904886),(346,16107044970),(348,1085468127255666827),(349,12550856883),(351,837769598330101906),(352,56826413423925238221193362),(353,599232499111769452597506064552),(354,1094492919300546707),(358,1121522765885268168),(359,1121522765482557640),(364,66497856869826268782346380),(365,11806208973589243486237),(369,66498742214450520209424524),(371,16107659376),(372,1121514516997619865),(375,9298212941231439978587),(376,19647258443769185967489047),(377,5111761502069281994995005567393822),(378,9150449837458353037343),(379,118208171499662),(380,702645114417717281),(381,8486326528306385674374),(384,8855419042361449373723),(390,136902151200951),(392,1558361475654434842),(393,11806208973589042167833),(394,16980246685),(395,12322780866295170981919),(401,279798327561780294207553093649),(402,19647258394225192691089440),(408,1121529912375025817),(410,264946674421302480245042307086),(412,1121523315305160857),(413,73753441132045027646038194),(414,9298140883638609731611),(416,1116994424628682904),(419,309519165923766794971609792538),(420,86441553765684210439553055),(425,911220587444230069240163860512),(426,1080969473349263407),(427,8892141389879100956840),(433,136355750314104),(434,7932924206644854997131),(436,37781330205425513064038426),(438,111225787599529898595065903),(439,23879015370789649801011222),(441,42041886280970012701146392644845707433),(442,16711393425),(444,794815539490289765964881068061),(445,74962366951659658565591218),(449,41875550224951558102990071812973871160),(450,1121502422369714342),(451,8855491084563197567006),(453,131956831862896),(459,1059731987518848873676346228762),(461,11585361481450796834863),(473,8892199938323725557814),(480,12322888959833724805134),(482,15053002578592818323462),(484,7969961829224621981831),(493,125732122559049518329413640),(495,1035946125889290383),(497,1121528813870252208),(502,12765561280206010277919),(503,136355146809450),(506,12175328513094859710474),(508,119860794843274),(509,2170378777931900061016850704842769),(512,136903694753961),(529,136355549855856),(535,13577348635934797013040),(541,1522263958689046546),(543,9297807599670978142223),(550,118761685377159),(551,684590028676145183),(556,7969952822571901829256),(570,119861331779735),(574,100065222647824),(582,136903762043084),(588,7933005262641651941512),(591,16175038617),(592,1121530461929537689),(596,1121523314298642585),(613,76473561182725833286451372),(629,15705358563),(633,47153494035810481221148689),(636,124827457421761645696909391),(640,111527207249060129654824974),(645,15237492540627860709402),(649,7342856270845887489854323978526750),(652,75264598469620857803808968),(654,37783101309046414865981457),(655,13282196222757367775272),(657,74960485190077466081837190),(664,44131105699797614385815567),(675,109412398870107956041179215),(680,30226207906616834150203432),(681,138550679928935),(682,8855306451275415355536),(683,7932924206095099117702),(690,15771877406),(692,1135039063399211180),(698,139104932995265),(708,134702658117778),(710,134704335896755),(717,136355147202666),(718,14497161361),(719,1675405039931916340),(725,1121515068766822581),(726,8929264569304701395113),(728,1135043461982617785),(735,1837534625510637622),(737,309519165923708233881460408337),(739,16644882510),(743,11806425149670160793647),(760,1441249191900184632),(763,8855301932278463569979),(764,118208171483271),(771,264946673646399610962649014289),(775,136905372565705),(776,37783101309053563100954672),(777,14315123789751604543522),(779,15089733908562725388294),(780,15089887040847405711394),(781,1661864000654606384),(782,702640711069343769),(783,3547451),(787,1094493471136538771),(790,3547421),(791,3383583),(796,3547423),(797,8855121781696299016225),(798,14794739135668052885538),(799,1765477031472709686),(800,3187043),(801,96217939001483),(806,3219811),(807,3449175),(809,3481903),(810,74962256293718157952106630),(812,3186995),(813,3219763),(814,309519165923766788373600247825),(815,44131105699797613446176793),(817,138555109851260),(819,3383611),(820,2580783),(821,9298023790048297885727),(823,711654512695713825),(824,80273610948675),(829,3547457),(830,309519165923766780676683456544),(831,14497259731),(832,9187573049875075080392),(834,15052993570294320398402),(835,87421711687819),(836,3318099),(838,3023183),(840,3481935),(841,2974031),(843,3187027),(844,1040428282691068039),(845,623994323983066653078063677499),(847,14430109849),(848,2842945),(849,2842911),(851,3514715),(853,1035908187906162790),(854,1040449725516931207),(856,1080944184179867760),(857,702641815480746012),(861,7121262966551994310710),(863,2974017),(864,32644945066125572801159182),(865,121510599254173),(868,1116972981198831736),(869,9298276005923229507643),(872,118211526967441),(873,3481963),(877,36272091504896278249619508),(879,136905573802137),(880,11585118278274758623261),(883,16644489294),(887,3416445),(888,16711909521),(891,3383659),(895,109417084915129649931599914),(896,1425454),(913,684627416971264024),(914,1121529914053157077),(930,10551893430268634284049),(945,98968060395688),(946,279798327561762279809043578897),(961,1035949424827359432),(962,76473745663680668939780273),(964,819735405792378934),(966,837749804301860922),(968,864771402066083904),(969,1704029),(971,80273610948686),(972,16980582545),(973,14315123807345938333762),(975,981864992377716826),(977,11806208973589243494429),(978,8634058098081557733406),(979,163424407602926079720237907974),(981,24181431311140196295327758),(983,23879015370781403396653070),(985,10671472667),(986,1135006073687965820),(991,27808651491857247890653210),(994,1094495120404390089),(995,30225248662412552634171410),(996,136902151209143),(997,15975290227836303171606),(999,14362787926),(1056,16711811229),(1060,75264524470952838343073969),(1070,96768164479022),(1077,7896026206101245640838),(1090,864786795631353905),(1091,14832836817),(1093,2629919),(1095,64986515114354248252702858),(1096,1292568831210160160),(1097,1292568830941724704),(1098,8966176093294126874824),(1099,3383599),(1101,100953275899579284265820174),(1102,74962367014719950362837190),(1103,972895731106586825),(1105,309519165923712734181814820878),(1106,11806425149669892284448),(1107,14206428078128464511811598),(1108,4685689757393953241241532473016346),(1109,101167352135703),(1110,16644882646),(1111,10551947470165694996494),(1113,16644751542),(1114,16644882614),(1115,11142315338119512449038),(1116,30225137972940911122120722),(1117,968374535870169230),(1119,11806479192865622130736),(1120,13577348638134156230704),(1121,8966176092743229816966),(1122,14020088512500382261301),(1123,87421443227783),(1126,126457864577158),(1127,14508844018487257410519054),(1128,1558330689328922698),(1129,1445688469694529562),(1130,1121528814205984944),(1133,1121502420356202632),(1134,13960290457),(1135,118208171548814),(1136,118208171557017),(1137,716157013415608374),(1139,16711606425),(1140,792729753094414482),(1141,132504104657065),(1142,16175005897),(1145,3383643),(1146,13355929156955451023402),(1147,3416379),(1148,6862891440529069260833),(1149,27808651491857247890653213),(1150,1134987379708313724),(1151,9298028310144627409052),(1153,16980353224),(1155,19647258430254539801411598),(1156,117660630564928),(1157,117659959279646),(1159,3547439),(1160,106114617548957),(1161,63145348290970494991996903881989120026),(1162,1040432131183337622),(1163,3514655),(1164,1121530462063755417),(1168,136353804664890),(1169,136353804435486),(1170,14564114585),(1171,136351656951838),(1172,87421510426771),(1174,626472924366146514227314466984),(1176,788217356300238987),(1177,136352328237120),(1179,19647258394225192422604814),(1181,3383631),(1182,41875550224940676663520618621694238746),(1183,3416411),(1184,10551893412126692392977),(1186,1139547611231748312),(1189,136905372704925),(1190,136902151168153),(1193,1044962120432017583),(1194,8154433764214355206280),(1195,1040432130981970062),(1196,1134992872366907451),(1197,8486340029205837258813),(1199,12885770304),(1200,19647110820264355939139598),(1202,1080959577744744497),(1204,972895731307430035),(1205,1058442130840871051),(1207,16242229462),(1209,132505715417264),(1210,3481969),(1213,11806208971939372072977),(1215,9298244509318241452204),(1216,76171219020309195453202601),(1225,11142315338119445266446),(1226,106115422945461),(1227,19647258394225192691040270),(1229,7674638260566769148044),(1231,76171218835662161023672476),(1232,9150422825756194070571),(1234,14497251473),(1235,96218677321870),(1237,3416427),(1239,968361341193633816),(1240,14020088508102268911676),(1241,13577366650333239574576),(1243,14832853192),(1244,7084252354570109820987),(1245,14765711573),(1248,8855301946026721869968),(1249,9150670557827942711496),(1250,134704738697416),(1251,12885917760),(1252,14564384972),(1253,16711885004),(1254,100616455241779),(1255,1116998273120706712),(1258,14765621401),(1259,100616455315603),(1260,136904768684149),(1261,136903694032953),(1262,9187577558973267247304),(1264,1094493471136735379),(1265,12953493680),(1267,9150454358654328406168),(1268,16174973137),(1269,87421510361227),(1270,1094477526070509718),(1271,1769677),(1272,136353804820632),(1273,10671513742),(1274,1802441),(1276,8486484144393913065499),(1278,1094495120471548054),(1280,10551929440923711389721),(1282,309504657042854804172140847118),(1283,14765629585),(1285,1292566082363932698),(1286,136903627784342),(1287,11806479192865420607517),(1288,1135037413930541228),(1289,1085497268139204777),(1290,13356005721448725102666),(1291,10551947470165694996502),(1292,14564294809),(1293,104576695564619044209549341),(1294,9298244509318241820880),(1295,32342381650910976496189482),(1301,1085494518957400233),(1302,106115422945437),(1304,9187577559523492823249),(1305,15975443353523779272733),(1308,3732416480631746550397719739105311),(1309,1035946675981140168),(1311,136903963369680),(1312,8486331036855090659496),(1313,8633913996085943459883),(1314,824256049930616982),(1315,623996742093032377854448730280),(1318,1121523315976364201),(1320,981886983818403975),(1323,1121530463808970968),(1327,66497856824778177679360139),(1328,10588913033502559690766),(1329,12765561280205473407007),(1331,1745104),(1332,1121528814205984976),(1333,10551893412126692425745),(1335,24181431293125797785845777),(1337,1121530462130938039),(1338,4612172457219889520669),(1339,32340979549718945017839630),(1342,990879339733221515),(1345,13758603409),(1346,4427745545031753580595),(1347,34155991687204313848217632),(1348,247605237042488138627654451218),(1351,851282596369686674),(1353,74960522106096258035064984),(1354,34155069322960886986653713),(1358,66498742345067553988214924),(1359,118211594018951),(1360,972895731106177177),(1361,14020088509751939129436),(1364,1121523315976626377),(1365,132506990485680),(1367,2398328957001978265617),(1369,9150666051479267508390),(1371,9187347844052834156712),(1372,16175038679),(1375,9298244509318174605513),(1379,1121502422705299632),(1380,9187564032779745624237),(1392,11806479192865622130720),(1393,11806479192865622065184),(1397,1121529912375042229),(1399,1121523865061089449),(1403,9298244509318174679241),(1405,9150666051479267909830),(1406,1121530463137489065),(1407,1121528813870096557),(1408,120408805466259),(1409,1139547609419415733),(1412,8892375600151817486536),(1417,100615985504398),(1419,12765561280206010277917),(1420,55011807029187214829690909),(1422,6715331001493094449206),(1423,118210788794518),(1428,1040432681274695830),(1430,14832697501),(1431,819754099772031030),(1432,8560329690579020365878),(1433,12214681654),(1435,1085463728873414798),(1436,1085463729074946190),(1437,12214550582),(1438,15436791990),(1439,8633913992245169733770),(1440,8633913992795529773222),(1441,12214829110),(1442,102815008792718),(1443,106115221594269),(1444,7121294492848293650486),(1446,1049465169229701254),(1448,7121294495598012334134),(1449,12214288438),(1450,66498447057536491931697290),(1452,869296444452053046),(1453,10551947455322220896270),(1456,19647258443765338347929626),(1459,8633913992245169840270),(1460,1035946125889290374),(1463,819741997224288271),(1464,11806208973588706598929),(1465,37781330205429361757511722),(1466,788217355763310608),(1476,716156463526002742),(1477,963870386017198219),(1479,1089999768187879590),(1480,1121528813870399654),(1482,101167351980179),(1483,87421711663243),(1484,86871082655759),(1485,13577312602188029493265),(1488,8855274911783164182555),(1489,864777994169081871),(1492,869293696008708231),(1497,96217938968711),(1498,96217938993287),(1499,810742502202261534),(1501,309519165923762285324668370958),(1503,864790096045736000),(1505,601696894284332867983982583872),(1506,815247750492995727),(1507,133603548201018),(1508,1040455773099180166),(1509,1094503917571063974),(1510,1094503917638443174),(1513,995415378779332754),(1514,968370137823658119),(1516,968389380887666823),(1520,132506722140336),(1524,12322906976431257542726),(1525,12322906976431257542670),(1526,118208171581587),(1527,112712559599764),(1528,8966153565944704819334),(1529,12550537232),(1530,7932924197847889428614),(1532,1121502422503882887),(1534,120960776306833),(1536,1135026967362044060),(1538,13319008618069786681350),(1539,136904768495797),(1541,138553096478876),(1542,136902151110825),(1546,1040455770549117063),(1548,14228791441),(1549,8966158051953891205255),(1551,9187577558973266985127),(1552,5111783787408652625982233968566452),(1553,963872035687309342),(1554,1053944579802652841),(1556,1139516821147680944),(1557,1135039612953878729),(1558,132505916866772),(1560,12765628834750780792858),(1561,136902151168176),(1562,134704805904540),(1564,131957033476281),(1567,120407194738827),(1568,106115154387089),(1569,106115154436265),(1570,14497251528),(1572,131955691233424),(1573,9298212923638247186507),(1576,1139516820946280621),(1577,96768768655499),(1581,16174882969),(1584,64986219880867479893917830),(1585,9298280541963685331113),(1586,14430109900),(1587,7822360836893427728552),(1588,86441406191725022686732313),(1590,128106460790951),(1591,1139516820879220912),(1592,8744810635517526139046),(1595,16711811276),(1596,24181431311148993462222862),(1597,8855148809893817745441),(1599,133603548414016),(1600,100615985537171),(1601,75264635363083714307678375),(1602,4929100957977402469016370397888576),(1606,136355750281306),(1608,100615985512601),(1610,9334890271995076182182),(1611,2535581007247017824929279593553934),(1612,6789226074074862731402),(1613,96217938968721),(1617,139101174423733),(1619,869293696008708238),(1620,8486371567602402451558),(1623,1020136041698753625130843766832),(1624,100615985438855),(1625,96217938968715),(1626,13355924648408021327914),(1627,118760209195161),(1628,133602877325366),(1632,124806650757288),(1635,98967590600871),(1636,810742502202335366),(1639,9150566931049000927325),(1644,133601266450462),(1645,136903225057464),(1648,1040432681274720431),(1651,133601266843678),(1652,10604068894),(1655,1040432681274704047),(1657,1121521114201645228),(1658,11806425149670160719904),(1660,10551929462364255281166),(1661,1053941280395296874),(1662,130304208887976),(1663,98967590600782),(1664,981870484633411611),(1665,86446239585456102966550542),(1667,1139547611231748280),(1669,225322920576877649162462814222),(1670,711654509138894875),(1672,100953939833753197487767566),(1675,1621361843598065703),(1681,23878683284360327426474001),(1686,828762946549137542),(1687,117110606110860),(1689,864770297587687439),(1691,8855419025868774957083),(1693,14020088512500382269497),(1694,96217939001489),(1695,309517351944682983435171766286),(1696,1040455773099180175),(1697,103916131229862),(1698,1121530463808970936),(1699,136905573728409),(1700,981870485908709403),(1701,2434136757675242934504849286643736),(1704,13577312602188029632529),(1705,118761282838673),(1706,14496800913),(1707,10537345169),(1708,14765203601),(1710,810742502202245148),(1713,1121529914053157073),(1718,106115020071065),(1719,136351656935452),(1720,16712081628),(1722,1121528813870317752),(1724,18136064199188363872485390),(1725,86742825904327642453377050),(1726,6863008500583537827867),(1727,136902151151773),(1728,1441249191900184608),(1729,9150639005139001606187),(1733,1053928080819183644),(1734,995412625906122888),(1736,16174940336),(1738,136354878177310),(1740,9298244509318241558704),(1742,132506721984685),(1743,98967926169768),(1747,136354073067610),(1751,8855491099955487432747),(1752,708177872841491411418101317646),(1753,138555109589116),(1754,1080963428250927248),(1755,837756396002205711),(1758,136351925583930),(1759,16644751438),(1760,8966158076143683952815),(1762,136355549462640),(1764,9150566947541339070491),(1765,139101174341777),(1768,126458468679770),(1769,138553901891708),(1770,136354073329754),(1771,136353804419100),(1773,1135039063197065294),(1774,136355549724784),(1775,8929075414271926919334),(1778,136354878406714),(1781,8965959893569615552647),(1783,9298140900131283918875),(1784,1022435325195247754),(1791,76171514204247570341306537),(1792,14564253847),(1795,279805884750195533073965260814),(1796,1094475326778867880),(1799,1040455771018895529),(1800,128658297241706),(1804,131956832125040),(1805,126458199769116),(1806,968374535870103697),(1812,1094495120403849351),(1817,9150233644879191466009),(1818,136353804320784),(1821,118209849516191),(1823,1414228693312036890),(1829,8043618171438351753274),(1830,101167351980167),(1844,13960315033),(1845,14698094737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404124 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cac077803b0241 0x295c185832b090a 0x20442a688131a8a 0x1b6c36c863d0bca) (w 0x114416985990b3e 0x17fc2fe823d07fa 0x205c260816d02d6 0x4e440688050f1e)) (q (w 0xec1b38bc68077 0xa7c31286290dda 0x9bc3ea876b101e 0x16e400085bd06f2) (w 0x1794000403b8b6a 0x50c0da818a8243 0x8f66b1804e836b 0x3512137c4210825))) (q (q (w 0x2baa14fc3210b4a 0xc8415b85a501ee 0xcac25385da81ef 0x32a429780c685a3) (w 0xc9c1d08c43052e 0x16e459e80010946 0xe82063c469115a 0x40638aeb1952)) (q (w 0x2cf445683270b72 0x38fc01240c788d2 0x31c1ce83a106b2 0x1cd4500863111ee) (w 0x50c59e8327129a 0x31e23488ad0b72 0x14e423983bf07e9 0x167c34285fb0912)))) (q (q (q (w 0xfb425a84bd097e 0x1a2c36e80070872 0x7ec11886191172 0x19cc5708ae30626) (w 0x18bc49f86ef0c9e 0x3bc50086310c66 0xd840a185b50b7a 0x7840fd8d4a800f)) (q (w 0x19cc2fd8ae115c6 0x16f4318862f0dde 0x16e442d87a10b6a 0x22ac50b41e186c2) (w 0xcac6a3859903c2 0x22b41a680070e6a 0x20843d08469167a 0x203c1b0814310b6))) (q (q (w 0x1e15585b9018e 0xc6c158865b0cc9 0x2b8c07981fb058e 0x19cc50b8a0115c2) (w 0x1c3368667122e 0x203c0a185b50b7a 0x1a12003c5b9018e 0x185c01a841707b6)) (q (w 0x13428a813109c6 0x129c25d84bd097e 0xc2c1f684b505a2 0x11ac07a846f0e6a) (w 0x2b84073847101e6 0x19cc4578a171402 0x199c47b89170d4e 0x2cf4003834b0cda))))) (q (q (q (q (w 0x50c42d88210f42 0x203c1b08469115a 0x16e43bb85b9018e 0xf8c22e89e8800f) (w 0x1f2201acd451aea 0x1c436404d85ca 0x552063c5b91ba2 0x13461040f39866)) (q (w 0x55419381e51906 0x3d66ef87c8809b 0x1360aa8327009a 0x3d60aa832701e9) (w 0x320c13085a9194d 0x554193804d01ea 0x9842d28ca6809b 0x13470483851906))) (q (q (w 0xc9c079828f0512 0x91c664404d82aa 0x3822079cc410742 0x1f241d08ddf048e) (w 0x3d61c283271882 0x1d8a0f0c2470ec5 0x7ee6208dcb1946 0x8c61d082010aa9)) (q (w 0xe8462082d703c1 0x20f0c3270f92 0x16e441842618bce 0x124c2c5850f105a) (w 0x100418385d71c02 0x15541188ddf041a 0x55402683270f92 0xe12144c1551866)))) (q (q (q (w 0x55419382890462 0xcec41b4231809a 0xb9401f8a730a0a 0x784123802519fe) (w 0x1f241d080f51882 0x554193804d0462 0x328c07987c8804b 0x180c60f404d864e)) (q (w 0xc746a1839c81e7 0x1c34303884283c3 0xa7467f42318ee2 0x23ac3e483a11092) (w 0x960128155064e 0x552144c2970741 0xaec1c2429d861a 0x55418680248577))) (q (q (w 0xb460148dea804b 0x30b2169c44f0edd 0x160216bc3bb12e6 0x67c38343138a5a) (w 0xc6e337874b0ed6 0x75206bc22101ad 0x72c03141d58982 0x3d618680f480c7)) (q (w 0xbea18ec3b70a31 0xadc19d42fb801a 0x8c600c82308677 0x1d921bcc4211c0d) (w 0x13407a437f834e 0x3d6190892c809b 0xde219dc5a50675 0x22440c5437980f6)))))) (q (q (q (q (q (w 0x47a1c9c07704ee 0x1b043b4411f9ada 0xe660778730872b 0x30c20a2c1450965) (w 0x105c328893f0f26 0x8c21dfc335116e 0x21143f9827b0bca 0xdca118c83d0e1a)) (q (w 0xdce0e68155064e 0x16b21e3c3271929 0x55419385291a0e 0xf5e55b8154879b) (w 0xf1a1b9c3cd06e5 0x1e021e3c15518de 0x1ec38b43db887e 0xc9c0e78c9487c3))) (q (q (w 0x2e3a15dc1550576 0x2c0c07a82b71c02 0xc9c1838385039a 0xcec00043e582aa) (w 0xfc0f08c1f0a0a 0x91c1eb82e514e6 0x5543e483270742 0xc9c53e81fe83c3)) (q (w 0x68c00342e582aa 0x17ac42782e50eee 0x1cd428e8b2d10ca 0x25342dc886d0e26) (w 0x1e01281550946 0x210c17285eb0461 0x212c386851d165a 0x1c0447f8c41000e)))) (q (q (q (w 0x32c07184a31886 0x38644a6849d039a 0x8342eb858b149a 0x8041838dff070a) (w 0x100424983270742 0x940aa830d03c2 0x1fe42dc87f2800f 0x175c2c58a4d000e)) (q (w 0x37fc1068493070a 0xe840f084010402 0x1e0aa8327061a 0x2b1c61480f3078d) (w 0x960aa8007064e 0x3d41eb8c510585 0x554193878506e6 0x9600380250bc6))) (q (q (w 0xc9c0f4804d0aa9 0xa741b9802502aa 0x7ec153404d800e 0x55402683850576) (w 0x136003829d06e6 0x7941eb85df07c9 0xa741b9804d18a2 0x940038155064e)) (q (w 0xdf41e683d6809b 0x1345638c6f1852 0x5541938007004a 0x91c42483d6800f) (w 0xc9c3e481ef0742 0x1dc2003c00702aa 0x1363bb80258b72 0x10944e585890bb1))))) (q (q (q (q (w 0xaf412782470afe 0x72c52081cf0586 0x72c520835115fe 0x10944e540cb95fe) (w 0x3ce12782470afe 0x3d62dc80c70ff1 0x3cc2ec85a313d1 0x3ce123824f0afe)) (q (w 0x2bfc079849312dd 0x25bc01b847a82ab 0x2aac0aa8425079e 0x9042bf826503c6) (w 0x93c12380cb01e6 0x1a8c0c5403795fe 0x5f40eb40cb8962 0x584029818281e7))) (q (q (w 0x944401415582ce 0x20ec3c0887510b2 0x1ca418c880082c3 0x20bc0a187f082fb) (w 0x50c0bd41838ede 0x34045058d0282f7 0x7ee23e871283c3 0x3ca100c2011489)) (q (w 0x15c0b340f382aa 0x59e1f9823282ab 0x83600680110125 0x21b2118cc4b10b1) (w 0xc3c570424f8aa6 0x14ec3498410853b 0xaee3e586c6854f 0x1da4673821d1969)))) (q (q (q (w 0x20d2161c76f0ee6 0x286a172c77b0106 0xdac40143078d42 0x602186c9590e92) (w 0xd5a0aac05102aa 0x221c58443278526 0x1c3e7433b88b6 0xa4c189407d80fa)) (q (w 0x1c8418c877e8627 0xd5e231813286a3 0x19ec4ba842f0719 0x27121b9c6f50de6) (w 0xdf6269822713ea 0x2a0c63289c91aa5 0x15ec3028a1c870b 0x13143e28c64878f))) (q (q (w 0x283a1e6c023136e 0xf3e3b5874103ae 0x10dc35a80b117d1 0x151c25781b708da) (w 0xf3c264877307e6 0x19ec49d88f30dee 0x166455186f50dda 0x176c2ea87810616)) (q (w 0xf442548527128a 0x16e425d87750eda 0x3362058c00719ce 0x1d041f9854d14ea) (w 0x240c59687730f02 0x128c05843cf936e 0x248c3b78ce7079e 0xf343b8804d1216))))))) (q (q (q (q (q (q (w 0x2bbc5db404d8ef6 0xa7c290823d0676 0x248a058c77d009a 0x26dc058877d0046) (w 0x26dc011890a8163 0x351a058c77d0162 0xb34012433b8656 0x2c46ca80b10eee)) (q (w 0xf043468572804b 0x15342b640b18a2e 0x4c416f812c859b 0x4e468687488263) (w 0x1ba09ccd010fea 0x201a021c2a10086 0x20ca037c74f06be 0x1aec38142a1843a))) (q (q (w 0xc8e0d383228783 0xf3e3ea81a70e05 0x15c21e8cd7d0fb9 0x108412543d78c36) (w 0xf9613c85708497 0x2a22169c2d3100d 0xe4411a80b50596 0x19ec0b6816b071e)) (q (w 0x345f840b58c5a 0x5b6197899482d7 0x105c2bf854b14e9 0x1a44133807117d6) (w 0x1c0438b86a5052e 0x85410e83471862 0x1c140ea8367027a 0x8d626083f317e6)))) (q (q (q (w 0x1c0c48a81130635 0x17142db8713141e 0x5a438d8e350b66 0xcec37c41698e0e) (w 0x1c4417580b50356 0x17c446a40b58e0e 0x2d438181fb05da 0x17f4155859902d2)) (q (w 0x19ec30f86ed0dc2 0x1c0435488f30e2e 0x87461883470a96 0xfcc0ea813d14ea) (w 0x8d4383836b0982 0x235420283e2816b 0xaf4064891482d3 0xd7c46982da83f7))) (q (q (w 0x10f4247847e846b 0xbb610e8b728597 0x2efa1f1cb2d09bd 0xf3c3b343ed863e) (w 0x1c1c0258136879f 0x69c02586f8826f 0x1efa09bc137034a 0x1c40a43f587e6)) (q (w 0xff60a184b487ef 0x1de13b8077013d 0xffe39e81a50efd 0x285a200c5dd0001) (w 0x1f2206cae11116 0xe543bc40f581ea 0x104e36884e0872b 0x41c0eb84950636))))) (q (q (q (q (w 0x286220cc00703ae 0x10762708d590816 0x375a0f8c11903e1 0x16f43a3442988d2) (w 0x300423084290676 0x19bc0eb81511ab2 0x7344e043898712 0x10be0838b288853)) (q (w 0x10e628682111565 0x1f6221fc0bb0f8d 0x10fc502844780f2 0x9f613e82810fbe) (w 0x1cc05d82c70f4d 0x18bc333818b0696 0xe441b48673043e 0x1f5c3c3836104fa))) (q (q (w 0x18bc53587d880e7 0x1cc1c740bb8ce6 0x51a039c3610176 0xc2c10a8c63006a) (w 0x32e201ac5350be6 0x17142fd8539096a 0xac406080350fd2 0x184c3f286590002)) (q (w 0xb1c1368281050e 0xd2c571838f0432 0x24fc3778673069a 0x624318862f11ee) (w 0x1c043ef878700e6 0x62201ac3610726 0xd8401a8d7b05e2 0x44408586c8806b)))) (q (q (q (w 0x21cc6c183f480e7 0x52436440bb9002 0x17746d940c18296 0x13747008afa843f) (w 0x16f43e78023116a 0x8c55c82eb0002 0x42de87cf0332 0x2ae213ec2eb04c2)) (q (w 0xac613082818046 0x16f43e782c78002 0x17a440042f185d6 0x450a821e87eb) (w 0x87a21fc3f305d6 0x1b143538c31199e 0x4440608839087e 0x21e40cb8199026a))) (q (q (w 0x1f3c13e84e505e2 0x9846d380010b7a 0x16dc090887305d6 0x2bc29b8c788183) (w 0x1c6c380842104f6 0x87e0388085011e 0xfd213ec1350329 0x105434789ab017e)) (q (w 0x1b242218483077a 0x224042870100e6 0x20e41f98071011a 0x16f43e780010182) (w 0x9846d3812110e6 0x21e417584011b66 0x12d21fac5b705e2 0xec4059843b04fa)))))) (q (q (q (q (q (w 0xb34048851f0d92 0x1b3438086890d72 0x1ad43208073127e 0x1a3c49d828504f6) (w 0x2fac05781b7043e 0xfd438d8421054e 0x36cc17888790a9a 0x1c441c83f30802)) (q (w 0x369c09088730182 0x16ec2db877f04c2 0x1ce17585bd0f9e 0x1f3a057c417147d) (w 0x2ce17585bd0926 0x3066638cc11721 0x165a10fc3611af5 0x168c23f85d90472))) (q (q (w 0x14b40e84239887a 0x10ac21e8a3a83a3 0x1a0213ec49313d2 0x227c51d4285876e) (w 0x98401184dc854f 0x42de87cf0763 0x1f3c45a849305d6 0x285a1fac2eb0b7a)) (q (w 0x2a3c16c40ed81da 0x31840cc42bf857e 0x1ca16cc08d0d0e 0x602059c1850166) (w 0x2d437d418185be 0x8e462240b58e1e 0x1f3c0008aa9068a 0x1cc1fa82eb0b7a)))) (q (q (q (w 0x11ea11cc0b3030a 0x8e42c785850142 0x2cc1fa818500e6 0xbac2de87cf0002) (w 0x18e04280628143 0x8e60df8091167d 0x333a215c1110331 0xc8c1a3871b070a)) (q (w 0x50c1b0828110f2 0x179c400888110ae 0x205c3bf85e90bba 0x21f441c8873000e) (w 0x44c0b586c88503 0xa0643e8281011e 0x10d442b81a702cd 0x1dfc38d88011072))) (q (q (w 0x22c1688bd91c52 0x205c03882810122 0x22e439887d000e 0x78c08a89ed167d) (w 0x22c13341678016 0xe4410a89a104da 0x18bc47b8673069a 0x1c40b88730c62)) (q (w 0x5ec42b408b868a 0x2da435384350882 0x20c3808167072e 0x1c3bf88171072) (w 0x624073807110e6 0x21f43bf808b0316 0x59e0a18c8c8117 0x59c045836106c5))))) (q (q (q (q (w 0x22e00388170efe 0xdf469780690995 0x134c26f8a831832 0x59e28d81c280d3) (w 0x127a0e1c4a7196d 0x26da0f1cc5b136e 0x99e6b884c50c1e 0xc12140c14b0c85)) (q (w 0xb5448a42d18656 0x30541088c84860b 0x7940038cef04ca 0xdf60d1894086c7) (w 0x8bc0e380fb139d 0x34fc3a5443b800e 0xf3440c880b02aa 0x26c0d185dd0bce))) (q (q (w 0x350c16f831f0e56 0x314c14685e90026 0x1c1c3b5820d0126 0x5560038027100e) (w 0xd8a21fc0071785 0x245416a83270b22 0x484408821102aa 0x1eec0f283f7087e)) (q (w 0x119c6164155800e 0x26c7008479079a 0xb8416f831f122a 0x314c1468013056e) (w 0x254c01580930572 0x7941fb843f02aa 0xc9a0aac0070f76 0xb866708cef056e)))) (q (q (q (w 0x1c1fb87bb02aa 0x314c60d879082ab 0x1c1fb87bb03ca 0x24ec5f58c7e863f) (w 0x108428a8b9b0d9a 0x32ba193c7071026 0x254c1de826f1276 0x484408826d064e)) (q (w 0x204c21087bb07ee 0x1c383880702aa 0xfdc21f820d063e 0x55600387bb03ca) (w 0xc7e70782091b81 0x255c11f83f70552 0x1eec0f2815504d2 0x16d44044327800e))) (q (q (w 0xa7c40b82b106c7 0x8fc1938293177e 0x7940aa826912ae 0x55600387bb07ee) (w 0xfb2149c079100d 0xd8a158c0070412 0xa7c1544327800e 0x205c18f8007177e)) (q (w 0x255c11f83f7064e 0x7940aa807104d2 0x1daa18fc0070f76 0x804149c1130526) (w 0x7940388269000e 0xadc14989148403 0x8fc18f8201177e 0x554038895704d2)))))))) (q (q (q (q (q (q (q (w 0x1c3dd81e50e0e 0xaec65a415587ee 0xf34405880701e6 0x1fb44ab82150bce) (w 0x37c42f4876b010e 0x4844088113021a 0xac448a80e71a86 0x79421c84e505be)) (q (w 0xfdc15b8ce10642 0xa641458291177e 0xd8c0aa80070f76 0xadc6708321102e) (w 0x1eec1458291177e 0x21e0aa83f7000e 0x75a079c5e90875 0x1b1c31c818d02f2))) (q (q (w 0x204c40c854d0a7a 0x90412188d50bba 0x3cc1908cf319fa 0x1c410a8cef1022) (w 0x4840fd843f0ed6 0x245406180fb01ce 0xaf44478bc909ca 0x99462983f70f22)) (q (w 0x21c34c81e504d2 0x30e00387bb02aa 0x33bc06185e91849 0x1eec09083f7010e) (w 0x9d40014087800e 0xd3c45b825d0592 0x18c431a88f70ca6 0xe10e818f1af2)))) (q (q (q (w 0x191c0a0813f0011 0x9d413881db0006 0xe10e8075114e 0x2004c0230001) (w 0x19ec6c040758bd2 0x12cc2a586a90afe 0xd842608a75027a 0x3ce0048ab88187)) (q (w 0xa1c1b98d3b07ad 0x16dc393808706c2 0xe1437c851d0842 0x1ce42a68a750e3e) (w 0xfcc200873f058e 0x1d439482610e62 0x48439b84930e7a 0x16cc39e40fb8e5a))) (q (q (w 0x3ee07d87350926 0xa5c6cc8a9312fd 0x10f4153413f800e 0xf340a0c4d9185a) (w 0x50400041558002 0x5e61558ce08283 0x63e00080fb0761 0x26da0edc6270001)) (q (w 0x25d446041fb8f8a 0xe441b986770bf6 0x7ee0fd80228403 0x8fe03c889b1281) (w 0x2120c1fb09b9 0x10f40004243863a 0x906120800084e3 0x6ea13acbcb0001))))) (q (q (q (q (w 0x1c0a0a4c14b0292 0x1e441c4293888e 0x36d44f342b18e36 0x25215dc007073e) (w 0x6540cb8b8b004e 0x163423f42c9800e 0x3064253899a863b 0x1694000431f934a)) (q (w 0x27cc0b28196864f 0xdce44a800086c7 0x21c8c5a30001 0x7c461a416b82d6) (w 0x16d417a84a70676 0x1dac1a2841900fa 0x35621d8c1d70636 0x2424011c1f10046))) (q (q (w 0xc6c00083b1124a 0x125401143b183ae 0x7c625381f08047 0xfb64918419124d) (w 0x308c60c85a30bb1 0xfb4253802309c6 0xe2400c404d809a 0xc6c0d081d70046)) (q (w 0x8c6eb84a703e2 0x75c18d804d0342 0x13c0dc80c0809b 0x75c25384e0809f) (w 0xbd20dcc31b0862 0x8c49180190b6a 0x6e60eb831b0372 0x6e402683b1178d)))) (q (q (q (w 0x6e614d8806809b 0x1fb20f8c0251ab1 0x1e4530429b8d36 0x91c54e42f586fa) (w 0x69437c42478492 0x69c39043898dfa 0x21ca1c4c389035e 0xd841a543b184fe)) (q (w 0xd841a643ed8286 0x1066298879687ef 0x20ea1f0c3e11069 0x16ac4d2443b8802) (w 0x1104000443d8926 0xade15b8000887f 0x2220c5970001 0x164400044478b2a))) (q (q (w 0x113e2c280008893 0x2228c5a10001 0x164c00044438886 0x116e2c3800088a7) (w 0x215ec2bd0001 0x2784000445d8e4a 0x1196575800088c7 0x2235c89d0001)) (q (w 0xdec00041ff83fe 0xb16162800086f7 0x2237cbcd0001 0x8f4000429f853e) (w 0x3de07b8000847b 0x2161c2c30001 0x22c00043cd879a 0x9f613e80008117)))))) (q (q (q (q (q (w 0x2238cd630001 0xb2c000447393fa 0xa1614280008597 0x2170c2e10001) (w 0x7ec00044799186 0x8e011800083f7 0x2027c04f0001 0xcc4000404d809a)) (q (w 0x576442815c8003 0xc72198c5f70ff9 0x246417481070936 0x7944eb42e98656) (w 0x72e0e58980863b 0x4f426083671225 0xa44145801288fb 0x1d405087ec8517))) (q (q (w 0x30640fd89ba8523 0x302c4d380470152 0x30fc69e805300ba 0x6ac30e86b3011a) (w 0x444081810b031e 0x6bc16c8016890f 0x4442438281135e 0x12c39142d98216)) (q (w 0x71447481af0552 0x2fb40a48b75038e 0x526048808f011a 0x11fc06884f316e9) (w 0x52430e818f092a 0x664046808f0122 0x297a0a4c2d9032a 0x2d344bf42a980ba)))) (q (q (q (w 0x2c003829718a6 0x1b1c0268a3285b3 0x14fc45d8007010e 0xfcc4908dbd1bca) (w 0x121e3fd87f10e92 0x15dc4a98e0109b1 0x12260f2891518e2 0x1346868369042d)) (q (w 0x110413684451176 0x158c24484eb148e 0xee42d884050022 0xaa424382d50ace) (w 0x33f416e8a1105be 0x8b412a8401184a 0x914117805d00b2 0x8542a2807504c2))) (q (q (w 0x7543a543698a96 0x35ba247c811100e 0x65c02644978982 0x17fc37a867b071e) (w 0xda4247830d092e 0x284416f82a9090e 0x10046128cfd05ba 0x17402c822d04aa)) (q (w 0x151403a8245045e 0x12ba1b4c54b042a 0x17fa24dcb171b16 0x126c47986ed0d96) (w 0x314c2828441086a 0xa5c0af813f092e 0x121c1b4800705b2 0x1742b182150a96))))) (q (q (q (q (w 0xee42d8825500b2 0xb7c15482d50ace 0xb7411784011422 0x9141168c2519fa) (w 0x206209fc0750a8a 0x1c33d804d0f46 0x198c6d986c71176 0x20ec118875f0a7e)) (q (w 0x152c09f880310ea 0x98402c805d042a 0x100450882df0552 0x309467e82dd045e) (w 0x1d42a28245045a 0x4fe2d9884e80b3 0x159c20285630912 0x1004508805905aa))) (q (q (w 0x9141168c2519fa 0x369c13080750a8a 0x97a0afc26100b2 0xb8467e8a47056e) (w 0x1d4116822f0572 0x9142a284010ac6 0x97c1308da684bf 0x10d40bd42a982be)) (q (w 0xade49884830ece 0x172a16ac47509b1 0x110423d8599090a 0x1b1435382b705aa) (w 0xfcc3a3853f057e 0x1b9c6d988b303aa 0x1d42db8dbd07de 0x1414008840104c2)))) (q (q (q (w 0x14542bb8c5318da 0x284411682150a96 0x8bc02a805d0ac6 0x10042b3840500ea) (w 0x57c12f8545048a 0x24ca15bc6e30552 0xa5c6de8db3117e 0x19cc15b897f04da)) (q (w 0x10042b18075045a 0x57c12f82450a8a 0xfbc47a86e6856f 0x152c15b86f7057f) (w 0x57c12f8545042a 0x57c12f88b50552 0xd641b0827282bf 0xafc37b86ed0bf6))) (q (q (w 0x16dc6de8db30b8a 0x1d411682150a96 0x9142a284010ac6 0x9ce0af830b04be) (w 0x1f7418782891015 0x57c185825f04e6 0x158c03a822d04c2 0x57e2a282450802)) (q (w 0x1fa412f830b00b1 0x158c0af885705e2 0x98420082450a8a 0xa7c27580f680b3) (w 0x351401f818082bf 0xb3c59e403f8a42 0x1f640ea8747007e 0x85417887eb0fc6))))))) (q (q (q (q (q (q (w 0x8bc02a805d1422 0x33f40af8327076a 0x101403a822d0626 0x10042b180590ace) (w 0xfe2a28261048a 0x1f4c2de8a3f00f9 0x33f40af8a11007e 0x101403a822d0626)) (q (w 0x10042b180590ace 0xfe2a28261048a 0x57c01f82f10fb9 0x101402c831319fa) (w 0x100411685670ac6 0x9142a2807504c2 0x6a45038702807f 0xeec20382e280ab))) (q (q (w 0x2e2c0108b5480b3 0x1641dc848b08be 0x27d426f8197032a 0x1e22010c14f0992) (w 0x6062fc8bed0d0e 0x27bc02a89250e4d 0x48449e40558e8e 0x22ca116c7d3027a)) (q (w 0x7f426e86f10916 0x6a44ea8726845f 0x1543a3822f0e06 0x8be36f88b280ab) (w 0xeec22a84611542 0x27ba122c1191432 0x91602a8245124a 0xa5403a822d0f6d)))) (q (q (q (w 0x13143ee84bb054a 0x8b63a3840100aa 0x27c41168c0d063d 0xee4262840b0012) (w 0x2772116c24500aa 0x42c209425f88f2 0x7ac3f1878904be 0xd8c1a3808d0112)) (q (w 0x1f4c03187dd027a 0x26dc23087d90fca 0x30642188b51165e 0x31dc4e58c0d085a) (w 0x15425d84010fd6 0xd644f1822d048a 0x22ca031c747073e 0x100426a8a6703f6))) (q (q (w 0x18c0f5c22d00aa 0x130c216804284bf 0xd0419f825f136e 0x1541d089e300c6) (w 0x7aa021c22d048a 0x2c1b1406384c2 0x10b4052886b136e 0x18c63b843d02da)) (q (w 0x91411680430d76 0x28c463404380aa 0x13844aa83e9008a 0x1160e184a7066e) (w 0x1c9c02288df1165 0x15402187030352 0x249427040638e8e 0x10c38181a90e4e))))) (q (q (q (q (w 0x11445940a58e8e 0x10c38181a90e4e 0x238a022c74700aa 0x114234810301d2) (w 0x32dc0518955065a 0x1c9c03180a5110e 0x15402187030352 0x118411740438e8e)) (q (w 0x67c38180231832 0x154270819d0e4e 0x249402187670e8e 0x10c3b3819d0e4e) (w 0x184459940238e8e 0x356420b84bb04da 0x249427084310fca 0x6ac39387eb06d6))) (q (q (w 0x1f540d687030802 0x27aa021c7470046 0x2e2404280a700a6 0x24946008d591b1a) (w 0x10040d587271cd6 0x6b438181a10ece 0x10c3a380230faa 0x28c09381988087)) (q (w 0x249427080430082 0x6843b381ab0e4e 0x8c3ea81ad0e06 0xd1c59940438e8e) (w 0x28c3f28b19026a 0x12ec1b58a670862 0x1f643f587dd1ab2 0x1c0c02084011cd6)))) (q (q (q (w 0x1f540d58727035a 0x3002020c7470046 0x1c0c7358041124a 0x1f540d58727035a) (w 0x10620087470046 0x2e243c480c50255 0x6ac39380850112 0x6843b381ad0e06)) (q (w 0x10c3a380230faa 0xd5c60c40458082 0x10740544055910e 0x10c020804500aa) (w 0x6b439387031ab2 0x1d1c01187d50356 0x1372020cd570047 0x2eec5984043924a))) (q (q (w 0x1ec2dc80458fc2 0x1f3c5c482810f6e 0xa1c09684170fb2 0xf741f484990fba) (w 0x1f9425288dd07ce 0xf3c0258b2d0992 0x8c20087eb0faa 0x15602180410e06)) (q (w 0x1ec13d85b30089 0x2d643f489110f6e 0xfa43ee813311b6 0x10cc26483e707ba) (w 0x8c20087eb0fca 0x105c020870300aa 0x1f640218403110e 0x39a2022c0230096)))))) (q (q (q (q (q (w 0x8c021804509a2 0xe7409484dc8087 0x654021817102de 0x1f82022c0231712) (w 0x9d43e787e90162 0x1f9424a84a7082e 0x12c26e84df0fc6 0x1f5413b836114ee)) (q (w 0x5c40a687d3008a 0x10043f58195026a 0x2ed43db807b1712 0xac3ec80410e06) (w 0x10c06d87890052 0x1165c481990046 0x105c3ee8bbb1665 0x137427087e50992))) (q (q (w 0x10043f582770096 0x1edc020870300f6 0x10c0ca81250502 0x2cca02ac0230296) (w 0xa8c3f280638a3a 0x28b41d08b490fa6 0x48c02a87d5073a 0xa040a587b7032a)) (q (w 0x8c20087eb008a 0x1f6402180410e06 0x50c1f88144808b 0xb0404b87d300c2) (w 0x2cbc08f87dd1222 0x5dc0ba81710992 0x37c26e8cb70976 0xf3c149804301b6)))) (q (q (q (w 0x1d9c02587e50842 0x1c0c3ec8023008a 0x7b202ac9250082 0x9ec0198bbb1662) (w 0xccc48887b7012e 0xfa43ee8b590246 0x13241ce83e707ba 0x13742708177165a)) (q (w 0xf3c14984010fd6 0x1d9c02587e50842 0x10438187d9008a 0x10c06d80550f12) (w 0x18c3db40338046 0x2d243e9818700ab 0xcc094839d145a 0x1141e7804b0fca))) (q (q (w 0x1c0c20087eb0fb2 0xce01180430082 0x22ca000c4a70001 0x8c020c38506ea) (w 0x8c36188b28087 0x22d423787e2808b 0x1b3420087eb0336 0x284c3f240638dda)) (q (w 0x1fac2ff854b00c6 0x1bb426f84170802 0x11455c88b280c7 0x8c1cf8b49181a) (w 0x1c9c38181af0faa 0x23140b340898066 0x1f8c2a682cd1366 0x12fc25e88b508de))))) (q (q (q (q (w 0x1f7c36686ed00c6 0x6bc3ea87d70f0e 0x1fac01180210fba 0x105c3f481f30802) (w 0x1c9c0d1876709be 0x1c421540638066 0x122c02c8d11163a 0x1f8449d846f1166)) (q (w 0x2243f285b300c6 0x1144fa84df082e 0x84460687d30fd2 0xd645a483710406) (w 0x6bc3ea839f0742 0x68c3b380210fba 0x8c01987270e06 0x1fac28e87d88043))) (q (q (w 0x1f4c3db8b330802 0x279c5a48371051e 0x841d987e50046 0x10c38181af0faa) (w 0x1f4a022c0330e4e 0x2cbc0a6828f00aa 0x2cb412380590fb2 0x1142518841093a)) (q (w 0x1f5401083b30fca 0x1c0c0d181af0ece 0x8c20087eb0086 0x2762010c0330e4e) (w 0x2cb43778aa307ce 0x26cc26e86cf0976 0xf043ea4043882e 0xcc39381a50346)))) (q (q (q (w 0x48402187e2808b 0x1004270826d0fd6 0x1f92021c0210046 0x8c26e80431296) (w 0x2416440438042 0x279c5a48173051e 0x1c0c26481af0faa 0x1d9c0218d5509ba)) (q (w 0xcc3938023008a 0x2445940438042 0x15626e84c9008b 0x2d22031c0210046) (w 0x6bc3ea839f181a 0x1c9c0118d550e06 0x8402180630066 0x10e1bb839e8043))) (q (q (w 0x846bf81811165 0x48401640638046 0x2f143c48b450332 0xb601080230502) (w 0x23b41f58121078d 0x133401682bb18ce 0x18c06e806d165a 0x35fc5a382df17de)) (q (w 0x734019802306ee 0x1c0a016c021039e 0x18e3ea81af0082 0xcc3938023005a) (w 0x1c9c0318022805b 0x8c01680430066 0xe14459402d8042 0x68c381839d065e))))))))) (q (q (q (q (q (q (q (q (w 0x1d9c0d287d506ee 0x840198727005a 0x8cc5a940218046 0xb610681168047) (w 0xb41f1819100b1 0x2c740cb402d953e 0x1f7417a87670222 0x105c23582610fc6)) (q (w 0x39c01684df1572 0x1c9c02087030906 0x124436188b50fb2 0xcd2016c8b30916) (w 0xfcc011403380f6 0x4843ec80210fc6 0x1f7421a80410526 0x8e459802d087e))) (q (q (w 0xfcc0ca893f11a1 0x11ac68887e30d1e 0x66455c841700e2 0x1f74011876707c6) (w 0xb421a843f08ea 0x124436188b50fb2 0x22bc5a940239166 0x1a5431c82b30ece)) (q (w 0xf2c1de8021082a 0x22cc0118477116a 0x64a016c7d907e6 0x1c403c8767163a) (w 0x1f8c0168b3a8087 0x8c1e584770086 0x1c0c3ec88b3116a 0x2494011c1210082)))) (q (q (q (w 0x2fe41d0402d80aa 0x1edc6bf89111752 0x1f8c13f851d0faa 0x2c740a687d30242) (w 0x10043f582e30042 0x109420387d90fca 0x129c4e5849d110e 0x210420b80410e06)) (q (w 0x13e43764043805a 0x105c09087e31546 0x1f7411387eb0976 0x252c3f287d904c2) (w 0x2cb41f385d50b32 0xb4021884109ba 0x18bc49d823e805b 0x8413f8b328087))) (q (q (w 0x1043818b430842 0x1edc00187e280ab 0x1f7c29481df06e6 0x1f8401087d70f0e) (w 0x2cbc0358a9c8007 0xc5a4839d065e 0x1a4413783bd0786 0x3c42dc89410c6a)) (q (w 0x124c4e5849d0f9e 0x8426e84a70946 0xa4c02a87d50e06 0x1f6401687670082) (w 0x32c2368a6e8007 0x1f7400481430f9e 0x108400184bb0992 0x843f287d90526))))) (q (q (q (q (w 0x1c0c3e9802d0ece 0x19cc6c040038082 0x2cf4317836102d2 0x3c420089410fd6) (w 0x1c0c01084a71396 0xb43ec87670082 0x2f8410480fe8083 0x2cf422e85211aea)) (q (w 0x1f4c3ea80410096 0x301c1d940418006 0x3d422e852117c2 0x84020857504ce) (w 0x22016c02d0006 0x11740a040418992 0xb42498041185a 0x125401140038006))) (q (q (w 0x22cc001804109ba 0x2cf2001c0750006 0x215a011c8b50926 0x15ba016c75d027a) (w 0x33d413c867712ea 0xc84679801480ab 0x26e440c40158652 0x12545504063861a)) (q (w 0x1b6136896080d7 0x22650b814302ad 0x18e031830d0fd9 0x11141db845713b9) (w 0x110204bc0cd08ea 0x3642052c12109d6 0x48441140b18532 0xe9c1d283fc818b)))) (q (q (q (w 0x2854200882a8197 0x26ac50a80c4819b 0x28fc20b840f0d1e 0xea41d283a30012) (w 0x20ac40d82f1104a 0x20a42de881d0802 0x332062c2610b6e 0x33641183a9074a)) (q (w 0x83c06dc23d0181 0x37606287d7053e 0x2406fc5b51039 0x37441484dd04c2) (w 0x1d3461583e281bb 0xea41d28a1f0982 0x98440f882b074e 0x1ef410e81211046))) (q (q (w 0x1d43f781211046 0x11f41f1874c81e3 0x19d433388f30dde 0xc2c136838d0ce6) (w 0x3c40f282e102c6 0x1d455f87ef06c2 0x3143eb8007100a 0x208c130881f1056)) (q (w 0x122c06f40f18242 0x37607889e901ba 0x3c406e84711051 0x16e440e40dd8802) (w 0x50206fc0dd1042 0x37413084930012 0x3740aa40f181be 0x102455c40ff81be)))))) (q (q (q (q (q (w 0x122c4e489e91386 0x3c406f80ff0922 0x33441240dd81ba 0x1a94369812101ba) (w 0x20ac10a83f6819b 0x1c402840112ae 0x1ef4354861f0286 0x32c3528691062e)) (q (w 0x1d43f78261103e 0x1f5c1d283a31036 0x2451f40df818a 0x16cc2dc8829103a) (w 0x103c20b80df1042 0xe8c06586a50d22 0x1fbc130881f074a 0x1db206fc81b00ea))) (q (q (w 0x12d206fc0df0f66 0xe9c1d280df019a 0x2e6a066c261103e 0x5743848965000a) (w 0xa044f585b90b6a 0x43c0898671103a 0xeac1d681951902 0x243c0038805075e)) (q (w 0x4d449d86cd0d2a 0xe9c25a813d0e9a 0x1a3c49f80cb0eda 0x206c0668071082a) (w 0xe941d180dd104a 0x1d43f78261103e 0x32d2062c0c50fae 0x1a44369831709fe)))) (q (q (q (w 0x28fa065c3f30d4a 0x1a1c3c840cd9832 0x271a06ecc811962 0x37e29a821d091e) (w 0x3c60c4888b071d 0x1ff207fc8930315 0x282c0c4411785ce 0x1c1c0d1876a823f)) (q (w 0x2722091c3890e56 0xe1438e4125940e 0x4a60d7897a824f 0x3204658868711f9) (w 0x4b6200887a8257 0x2112099c9150e01 0x2ce2de80b303b6 0x50641a8beb10dd))) (q (q (w 0x33c168806b1bb9 0x33e07c892901a2 0x1ac07cc5bd1089 0x33c3f2892901a2) (w 0x2cc64087e4819f 0x1c044b281c08167 0x16cc090831d10de 0x124c43c84230632)) (q (w 0xcc417587a908c6 0x1ce40038813068a 0x51606280cf0166 0x1c040a6cdaf1a45) (w 0x51470c831d0242 0xd1419888350e2e 0x1d6400388130356 0x51606780b30e72))))) (q (q (q (q (w 0x19cc44b89930569 0x1c418581d3071e 0x6645ca89d70e02 0xcc40d581451936) (w 0x1ce400381091026 0x2cc3ac8345019e 0x37142218a0c8167 0x51600484de819f)) (q (w 0x3e4059810b019d 0x2ce08b80b30fca 0x211424982411081 0x33e17585bd1b8a) (w 0x110c07cc49508fd 0x377207ec84501fa 0x50208bc38506ea 0x21040a0c121082e))) (q (q (w 0x137a0abc8531bba 0x1a440ab80410282 0x1c5c03c87450c6a 0x20d403a8301022e) (w 0x2cc3bd826110a6 0x33c3f280071026 0x45e1b0812c819f 0x214c026803b0259)) (q (w 0x33c3ac80b304c2 0x16f43f2414181fa 0x3f607e8141000e 0x1dec3ac8a1b0259) (w 0x48443780b3019e 0x50641a826110a6 0x20c07382bd0265 0xabc5ad81890fca)))) (q (q (q (w 0x214c0a086a90c72 0x9843bd8d370eb2 0x2cc0678c7b0e72 0x50670c80cf906a) (w 0x5040b5810d0715 0x1e6a067c0fd019e 0x3140e040fd818a 0x27e062809e8283)) (q (w 0x1da00dc0c50035 0xd1403e4077818a 0x4e60c28138818b 0x3720abc00917a5) (w 0x252c6b840dd800e 0x59e003852282bb 0x1fea062c0c70189 0x1fb43fe88030cfa))) (q (q (w 0x1c541c98810818f 0x4dc18d41698ef2 0x1fac13f8702826f 0x1f943f187d50fa6) (w 0x5be0e5899e82db 0x1c020b8c4930901 0x114c5064173967e 0x5c401881150612)) (q (w 0x1ec12c4031822a 0x2334240417184ee 0x174c2dc884b02eb 0xbfc436857f0afa) (w 0xa341328b390052 0x5de19083290f6a 0x116c1388a311591 0xbfc2b0848d08fe))))))) (q (q (q (q (q (q (w 0x212c127826502ee 0x21b42d988810b72 0x174c2314177851a 0xfc110857d11fa) (w 0xca43da828d02ee 0x22042dc884b0062 0xfe127886d0b66 0xf34142856105ad)) (q (w 0xa3401b8b3904a6 0x34b415c80130442 0xc40af803f058a 0x93c2dc884b04c2) (w 0xc643685b31102 0x13f427d809d04b5 0x212a01bc5010ae6 0x32cc089803f8b72))) (q (q (w 0x174047895710da 0x56c0508802813b 0x1cfa04ec09d0fd6 0x5840d2866b1aae) (w 0x79414c81628143 0x56c050870082b7 0x1c40c82eb0862 0x48427b878100ea)) (q (w 0x1a5c05b873e8143 0x3f424284950616 0x112c11b82e11096 0x107c20d870108da) (w 0x5840fa87af0466 0x1c741ed81a70456 0x48443a82310142 0x2064175886309ee)))) (q (q (q (w 0x37bc42c8803000e 0x28641d878100ea 0xfa018c1210061 0x32c53184bb1572) (w 0x2164401883b0462 0x1c0402d887510da 0x1d43c081210062 0x18c19e83fa807f)) (q (w 0x206413b88030ebe 0x5742d98880816f 0xfcc41d40b7816e 0x12ec3af806311f6) (w 0x2dc38e81d90256 0xc4380805b007e 0x1c436812110ea 0xc642c80751006))) (q (q (w 0x1ca201fc10902d5 0x2de3f887690446 0x32e3d283870729 0x1fb207ec3051651) (w 0x1372095c80b0286 0x124c039415b8012 0x841e6818509ba 0x1b0c1714163800e)) (q (w 0x7ec27041778916 0x13720c3c4dd0303 0x16743c141898082 0x94503419189ba) (w 0x920c9c4911392 0x960c984dd0b3a 0x940ce80071add 0x961c2818f02c6))))) (q (q (q (q (w 0x602092c12509b9 0x9601281250926 0x58c01280410275 0x16dc719877e8083) (w 0x9402084dd0926 0x1c010818f02c6 0x10624a8188804b 0x960128495030d)) (q (w 0x396072845908fd 0x65400f849501d1 0x1254098413b8222 0x66400f81110276) (w 0x108419a401f8222 0x204c40588110263 0x1c440387ed0e0e 0xefc38a413b86aa))) (q (q (w 0x6bc382870b0e1e 0x2ae438083550276 0x240388091031e 0x44401285f90332) (w 0x7e09a8075003e 0xbe438381a90e95 0x48400f81948277 0x48a00fc2610222)) (q (w 0x1a7c088c1d7070a 0x13720b1c01f004a 0xc6c24a8181965a 0xfa400f80250246) (w 0xe140eb416382c6 0x940b1803d030f 0x94088403d803e 0x2f4135401f803e)))) (q (q (q (w 0x55c1e440bd84d2 0x3426e84c9165a 0x39400f8495020a 0x3400f8105092a) (w 0x14241bd400d807a 0x204200fc9d7172a 0x82c023403d81be 0x63a023c0a9015a)) (q (w 0x6bc3f640ad8276 0x19c0bb40e58e0a 0x1e42033c4950296 0x125407d80670cbe) (w 0x942688bed09b6 0x4ec07d4067801a 0x2b207dc025092a 0x3ec27040ad804a))) (q (q (w 0x3ec0338c6481f7 0x237c05180e880cf 0x63c4d7849511c2 0x5c0e481c5035e) (w 0x2fb400680250f22 0x238455c80d2802f 0x52c5cb80510012 0x1aa00bc067002e)) (q (w 0x65402b816501a2 0x5c056810311be 0x1254209401784c2 0x35546ae40518206) (w 0x7240e381c50356 0xbdc00680250f22 0x1ae085896880cf 0x15a4451854919f5)))))) (q (q (q (q (q (w 0x71447e86b104f2 0x6ec3c681c9038e 0x1c040358791037e 0x8a40338071011a) (w 0x105c00680251832 0xfe44e4818f0862 0x9840288145084e 0x5241484051802e)) (q (w 0x27241148021004a 0x19e0088e1d084e 0x1d643ab827905d9 0xa6c0d588f90ebe) (w 0x10c401082610242 0x4470e8687031e 0x109c4e48229004a 0x5c02880670e02))) (q (q (w 0x4433f8aa08023 0x5c2138c191392 0x272403280468023 0x3434f84e10922) (w 0x5c0288011010a 0x340128186801b 0x34012804d1aae 0x5e4f784328023)) (q (w 0x4409180410635 0x1c02006c025001a 0xffc40b401184c6 0x3603a800c804b) (w 0x972020c0e7072d 0x2f22028c1b30362 0x2f4594400f801e 0x1c4032c1e501fa)))) (q (q (q (w 0x39c036406781ce 0x1c1407e8b4100f2 0x12c1c28343139e 0x309418581e50fda) (w 0x1d241838a0e80d7 0x1fb4170830b00d6 0xf4c1e2406b8ff6 0x3ac18b8beb0036)) (q (w 0x9dc55786950ce6 0x5f438280770252 0x1d2402583850e52 0x1ac38080831a7e) (w 0x16d41f984011006 0x20043fd89211b7a 0x13dc3fb878b0fda 0x39c454406b8242))) (q (q (w 0xc2c1b0840d00db 0x61404382e10142 0x30a03bc2550286 0xfcc3818d6f0862) (w 0x36cc1f780350006 0x48420080771266 0x1fc0c740358286 0x10040b080810632)) (q (w 0x204443985b500fa 0x1c04041825107de 0x614178806b006a 0x2cb201ac12109ee) (w 0x137c27084d315ee 0xd409b804d0862 0x1cc201ac1850242 0x61410d81a50096))))) (q (q (q (q (w 0x1b411d406b9016 0x39c1be40778272 0x1cc41a1870f01fa 0x18bc03b804b070a) (w 0xc2c6128ae10ce6 0xd84090806b05c2 0x369c6ea840110b2 0x1de01a880b0fea)) (q (w 0x78469183850e1d 0x1dc3808083043a 0x3754200885906c2 0x2144035880b0fea) (w 0x5e201ac0350242 0x23dc20683ed0616 0xd840368a170c62 0xa7441d406b8286))) (q (q (w 0x201c3f888390fb2 0x1de035870080db 0x63c10e83190469 0xe1403f88330e9e) (w 0x1c041c9870b0242 0xd8441c806b1b7e 0x1d3a03fc8071076 0x1bbc419847d0096)) (q (w 0x1cb4090866711e6 0x1b401c86730cea 0x20ec1b0807f0fb2 0x61440387f10306) (w 0x3c201cc401006a 0x20ba036c13900c6 0x6e201cc0350072 0xe40c282d30096)))) (q (q (q (w 0x177c0344035806a 0x35441ea80aa8073 0x3fc1ae835b12ea 0x108453783230c6a) (w 0xac438d88af050e 0x4b2025c7b10286 0x94403fc70100d6 0x21e427b8dc50b6e)) (q (w 0x1ff4429812110de 0x1c02040c035106a 0xd8421d406580ca 0x28e1c281388143) (w 0x2ae185842f02f9 0xdfc382838500d9 0x1b604084010156 0xef40be8107163d))) (q (q (w 0x36dc13c836f12c2 0x2040c2806d0e02 0x1b609087fb07e6 0x309422380f90685) (w 0x2ca407e89150872 0x28c18840ab83ca 0x10841de87050906 0x1a543548411062e)) (q (w 0x1c046db8279013e 0xfcc03680e70156 0x1fdc3c589210ff6 0x48401a8081030a) (w 0x2a54093806280db 0x1004118866303ce 0x50c090808100d6 0xc543ab406b80da)))))))) (q (q (q (q (q (q (w 0xd4c1af805b082e 0x33d44398ae31a16 0x1c0412882790106 0x18bc4ba867300d6) (w 0x48404084f70c6a 0x1c0202dc06d05d6 0xd244578a1700ce 0x1c0202dc06d00b6)) (q (w 0x39c10e80678156 0x18bc3338a17069a 0x20cc05081e70ce6 0x16c3f881831b7e) (w 0x4840408035030a 0x314c136820080b7 0x21643cf83610a9a 0x2ac200810d022a))) (q (q (w 0x214442b87f503ca 0xe4387406b8242 0x4e42e488591736 0x46c36b835906c2) (w 0x87404f8997119e 0x1ac38082790106 0x1fd442b88511baa 0x16c3ce884d105e)) (q (w 0xd609080350102 0xe140fb82db0eb9 0x87c3398db302a2 0xe63f488b30c5e) (w 0x39c49282cb17f9 0xe40768a170e7a 0x22cc37387e90096 0x153453a40398286)))) (q (q (q (w 0xc3a384010fd6 0x36f41f980390b6e 0xfbc6d386e7008a 0x13dc0408121006a) (w 0xe62008880806b 0xbac043825112bd 0x24cc3f6880b09ee 0x9201ac035100e)) (q (w 0x642da8e351aae 0x69c0c2804d001a 0x16d440b4025806a 0xd40068019004a) (w 0x255c02f8b3e804b 0x961308024806b 0x12e0d882570f51 0xe420085b310d9))) (q (q (w 0x222c67a4039804a 0x17e0128de480b7 0x1ae0a1813f10ad 0x1d52036c1850115) (w 0xc8c53a8713070a 0x2455c84230a9a 0x16cc427836107e6 0x1ac2cd806d0b8e)) (q (w 0x48401c802500be 0x9445a8025115a 0xe6012821704c2 0xe402fc00d1159) (w 0x2c43804025804a 0x13e0e8804e8073 0x1464878051013d 0x1542035c10d02d5))))) (q (q (q (q (w 0x23dc51c83ed0506 0x224318830b0432 0xbac50b840d023e 0x282c0c5406d86c2) (w 0x2a54092871a8103 0x37146d383f31b92 0xbc41f785b70dce 0x22cc09080070012)) (q (w 0x1140924083800e 0x1fac69f82931166 0xc3f187470802 0x48404187dd0fb2) (w 0x16744db4045800e 0x984022408389ba 0x226249815a808b 0x11602285bd00fa))) (q (q (w 0x1c41498b370fc9 0x130469f8215068e 0x10043f581d506ce 0x1f8c3a382510e02) (w 0x1f641e887d30006 0x1c09080450fba 0x1282022c26109ee 0x3cc03e408b8722)) (q (w 0x20c15686f0813f 0x137c4fa84328107 0x642de80208143 0x1160038045001a) (w 0x11400383f50005 0x2ae02283f48147 0x1c59e80230321 0x3459e40ad808a)))) (q (q (q (w 0xa4c01182368163 0x2ac3f187dd0fb2 0x28c09c8007015a 0x2c4022812104c2) (w 0x24f2011c007008a 0x302022c747027a 0x7bc2908d9d180e 0x1ec27e825a8147)) (q (w 0x51a055c37904f6 0x1c0414b800702de 0x2142056c215043a 0x2c643a87570dc2) (w 0x1c0205ec1bf0ca9 0x95404a40918122 0x3460f28700812b 0x1c02047c08f0e01))) (q (q (w 0x884380408d811a 0x3a64b5870081a7 0x1c02075cc530e01 0x255c38040ed9932) (w 0x3e664d870081e3 0x155a07dc25505f5 0xd9438040fd84aa 0x40e15c870081ff)) (q (w 0x4ba017c02f0e01 0x5fc380410584aa 0x35e06b8700820f 0x2ea085cce10e01) (w 0x8e438040bb84aa 0x46e14087008223 0x1c0208fcd3d0e01 0xb84380412597aa)))))) (q (q (q (w 0x4a61458700824f 0x1c02097cb670e01 0x2743804137863a 0x4fe5d98700813b) (w 0x6201ac0350e01 0x33040074019801a 0x51603d8036801f 0x1f3a011c02300e5)) (q (w 0x22613080890b7a 0x22d2011c023000e 0x13041a34147800e 0x1f740abc13d0293) (w 0x58e1b387d904c2 0x1fac00187470fa6 0x4843f187e50802 0x1f720b5c0070046))) (q (w 0x1f643f580ad03aa 0x1f8c0b5857504ce 0x1d1c3e981470242 0x2b600380230006) (w 0x51e20081630fd5 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,16711590041),(1,12215099446),(2,297137347494770285183347638311),(3,1581239),(4,14832845015),(6,1761313),(7,8523359631341660733606),(8,792727004046802990),(9,98967590600843),(10,9187518997881440100524),(11,1080982671852109968),(12,704545),(13,1022662088029581465168818470943),(15,5030609575595738353747455561162899),(16,12214255649),(17,12953534519),(18,136352328269855),(22,9150566931048664883227),(23,9187518997881305767982),(24,9298244507118278729852),(25,264946674421302480245042307089),(26,579425761341856577560853463086),(27,34155954793723862473629710),(28,132505110978606),(29,58034269075629479643316253),(30,70729244699791685132443695),(31,1035946124077424787),(32,1059731984382879862596017799191),(33,1022603762376443580140264611857),(34,41875550224940676663520636214215884847),(35,62871522002217068389302406),(36,10551803340134145040398),(37,11142914320168420458531),(38,105563720744993),(39,1121528813870317776),(40,1072086299564922611997035716622),(42,34156139369243294849949728),(44,544757698065646726459652522136),(45,10588940040805330313248),(47,16644882465),(49,1135012671697158205),(50,1040432129304018990),(51,41210936227063030245525224787054608430),(52,9335133493863080239249),(53,126458267099283),(54,16717318927372520592075087811672925473450357899286),(55,864776895597092923),(57,16643448862),(58,187),(59,4685689742280203780257419433869343),(62,14362820694),(63,39881525563285827381980721683026411551),(64,18136064199188913963876366),(65,16711901329),(67,127005874454574),(68,16711598135),(69,136903493353625),(70,87420906364974),(71,87420772114478),(72,87420772081710),(74,648596970684858415),(75,75264487744113822135902359),(76,14508844018487257410486289),(77,963857191877664907),(78,9297875170711846223918),(79,132505782403158),(80,131956160954512),(81,136905372786881),(82,134155855347890),(85,11142342383908612857873),(86,15436619962),(87,136903963369553),(88,777502515631912631258514415666),(89,131952066846832),(90,539789010548616072404778049552),(91,708157923351705319767619878959),(92,1072111387911702669827462397966),(93,41210814413729612334257904226591432730),(94,9150666051473898553478),(95,896306371543924372040243961903),(96,9187564043223227007144),(97,4888575735318684794046332956573725),(98,76170813119897921514856480),(99,41875550224943700084874300167228350496),(101,326709956585003488761982289980815722135566),(102,1121517267924451473),(103,16107331696),(104,127005875298350),(105,95119232557102),(106,37782879876059936313434141),(107,1085462628623540270),(108,10588994084000791658528),(109,1121528813870022824),(110,824246153520488512),(111,58034195207588389969158191),(114,7084387473003888517145),(116,1058437182568620078),(117,96768164454446),(118,6789226065277897228334),(120,1040432130646196270),(121,16175022295),(122,76170813119897923394715680),(123,1121520566660423861),(124,87421241925678),(125,1035928530280669231),(126,7932924197847889395759),(127,7932924197848426307630),(129,1085468126852767790),(130,8486326530504804917295),(131,810742502202130478),(133,1040432681274720302),(136,579424551788757579237524848686),(139,1080925487582650427),(140,13490135185),(141,87421711638574),(142,8523224525001234538639),(143,87421510361134),(144,235),(145,864778000075456545),(146,968361341394935854),(147,1085494516138827822),(148,810745249437671470),(149,8043645209524696244251),(150,16107143280),(151,8633913987296629211182),(152,2292177231887023076820097089806350),(153,1040432131183132718),(155,1040432129908039726),(156,981886983817388059),(157,7084252369418885275673),(159,87421241843758),(160,17780493410353163441833349192282923042),(162,34155954793723862473629713),(163,6715123808416001605661),(164,309519165923762284773637333018),(166,39881586417942278129982417954968698897),(168,16979796113),(169,309519165923793816569373777949),(170,132506587955415),(171,309519165923762284773637578781),(172,8855085735304879136783),(173,14631502039),(174,16712081565),(175,9187564044875044675765),(176,41875428490870182496116635893003313184),(179,9150409306712719835270),(180,4746559263987459479714847820873754),(181,16107708602),(182,41875550224943700085279670314656514080),(184,11142189240628413808657),(185,8633913987295756763182),(186,8486475169637432737926),(189,104576031409769848825667615),(192,14497153181),(218,2170470394863982308192167309598734),(219,23757373539),(222,98416089710726),(227,95117554827398),(234,37782879876059936313393181),(235,864778000343957537),(236,16175038609),(238,8633778871607937736737),(241,16175030425),(243,96722588789153246367678496),(248,900806797161537566),(254,14765686929),(255,828762947421708426),(256,309521583996838996413585424416),(258,109962371203209),(259,981871590654828571),(265,128103306305670),(267,136354878455872),(274,75264155491030968220926090),(277,24181431311140196295327761),(280,9298212975317508284491),(283,534822439094622193466812350478),(286,136905372786861),(287,6775032974612055878588697816588305),(289,1121528264047386837),(293,13577312604387052888081),(294,8043483061248158343201),(304,219),(311,12322933991431280402446),(312,14430150867),(314,129208120033446),(318,1121528813803200721),(319,309519165923712737481087778833),(333,623994323983066653080077697088),(336,1053885197717987371),(339,1035946675981140177),(350,12282388627),(353,109415830293296476361973790),(355,1974487),(369,66498742214450520209424524),(370,1080950779504091151),(372,1121514517198987417),(375,9298212941231439978587),(377,5111761502069281994995005567393822),(380,702645114417717281),(384,8855419042361449373723),(397,864778000343892001),(401,34155069282443883503108113),(402,19647258394225192691089440),(408,8855301948774091194429),(410,264946674421302480245042307086),(412,1121523315305160857),(413,136905573720217),(420,86441553765684210439553055),(424,9150296712868308394014),(426,1080969473349263407),(438,111225787599529898595065903),(442,16711393425),(449,41875550224951558102990071812973871160),(450,14429692049),(451,8855491084563197567006),(456,16712114389),(460,8043465012764586795031),(461,11585361481450796834863),(472,41210814262700928316155214492149743633),(488,8043618185727237677083),(491,34156139261156903793131568),(495,1035946125889290383),(496,1080943082922696719),(497,13960282269),(498,13577312604387119996975),(512,253),(524,5387097863744825712655),(529,136355549855856),(532,1080969475833340048),(545,14430134419),(547,15235440819),(548,1859763),(550,118761685377159),(551,2007267),(552,16980582645),(553,1728691),(558,136905372786901),(561,118761685704851),(562,136903694672053),(569,120411020517526),(572,1058472920387731590),(574,940939013525403961419945697309),(596,1121523314298642585),(629,15705358563),(645,15237492540627860709402),(649,7342856270845887489854323978526750),(654,37783101309046414865981457),(690,15771877406),(717,136355147202666),(735,1837534625510637622),(737,309519165923708233881460408337),(739,16644882510),(743,11806425149670160793647),(791,3383583),(797,8855121781696299016225),(799,1765477031472709686),(806,3219811),(809,3481903),(814,309519165923766788373600247825),(817,138555109851260),(819,3383611),(820,2580783),(835,87421711687819),(840,3481935),(851,3514715),(853,1035908187906162790),(854,1040449725516931207),(856,1080944184179867760),(863,2974017),(887,3416445),(891,3383659),(895,109417084915129649931599914),(972,16980582545),(981,24181431311140196295327758),(986,1135006073687965820),(1056,16711811229),(1070,96768164479022),(1099,3383599),(1105,309519165923712734181814820878),(1106,11806425149669892284448),(1110,16644882646),(1111,10551947470165694996494),(1113,16644751542),(1114,16644882614),(1115,11142315338119512449038),(1139,16711606425),(1145,3383643),(1148,6862891440529069260833),(1153,16980353224),(1155,19647258430254539801411598),(1168,136353804664890),(1169,136353804435486),(1179,19647258394225192422604814),(1181,3383631),(1197,8486340029205837258813),(1199,12885770304),(1210,3481969),(1227,19647258394225192691040270),(1234,14497251473),(1240,14020088508102268911676),(1253,16711885004),(1254,100616455241779),(1259,100616455315603),(1261,136903694032953),(1268,16174973137),(1269,87421510361227),(1274,1802441),(1276,8486484144393913065499),(1301,1085494518957400233),(1311,136903963369680),(1313,8633913996085943459883),(1320,981886983818403975),(1332,1121528814205984976),(1342,990879339733221515),(1346,4427745545031753580595),(1347,34155991687204313848217632),(1358,66498742345067553988214924),(1393,11806479192865622065184),(1406,1121530463137489065),(1408,120408805466259),(1417,100615985504398),(1419,12765561280206010277917),(1430,14832697501),(1433,12214681654),(1438,15436791990),(1441,12214829110),(1456,19647258443765338347929626),(1463,819741997224288271),(1464,11806208973588706598929),(1482,101167351980179),(1483,87421711663243),(1484,86871082655759),(1485,13577312602188029493265),(1488,8855274911783164182555),(1489,864777994169081871),(1501,309519165923762285324668370958),(1508,1040455773099180166),(1530,7932924197847889428614),(1538,13319008618069786681350),(1541,138553096478876),(1548,14228791441),(1557,1135039612953878729),(1564,131957033476281),(1567,120407194738827),(1572,131955691233424),(1588,86441406191725022686732313),(1600,100615985537171),(1608,100615985512601),(1611,2535581007247017824929279593553934),(1624,100615985438855),(1639,9150566931049000927325),(1645,136903225057464),(1652,10604068894),(1657,1121521114201645228),(1658,11806425149670160719904),(1660,10551929462364255281166),(1675,1621361843598065703),(1681,23878683284360327426474001),(1686,828762946549137542),(1689,864770297587687439),(1696,1040455773099180175),(1700,981870485908709403),(1720,16712081628),(1738,136354878177310),(1743,98967926169768),(1751,8855491099955487432747),(1752,708177872841491411418101317646),(1755,837756396002205711),(1759,16644751438),(1768,126458468679770),(1769,138553901891708),(1770,136354073329754),(1771,136353804419100),(1773,1135039063197065294),(1774,136355549724784),(1778,136354878406714),(1783,9298140900131283918875),(1800,128658297241706),(1804,131956832125040),(1805,126458199769116),(1806,968374535870103697),(1818,136353804320784),(1821,118209849516191),(1829,8043618171438351753274),(1830,101167351980167)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404124 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x58e13080f31165 0x1f8a0b5c00702d6 0x28c3f28121028e 0xc3a380ad02d6) (w 0x1e00380230fa6 0x1042011c1b30095 0x92c03d84210a72 0x94039404b82e2)) (q (w 0x8c41154073800e 0x28e3c0883b0e3a 0x1ce03982eb0111 0x2263c08def0145) (w 0x4ac4038ba3046d 0x1c408876b1016 0x5e66d80168147 0x1c72045c08b1349))) (q (q (w 0x1cfa056c8750096 0x22a0a3c71d035e 0x6ac3ac408b894e 0x394394416b8e72) (w 0xe6218803881cb 0x5be00c85b90ff1 0x5c638a81af0e6d 0x5de0c688af0731)) (q (w 0x42538339020d 0x3c40b9809b01a6 0x42a000c0d100ca 0x74c4eb41078892) (w 0x28ac2278afc8217 0xf6400240c18182 0x15425f84bd064a 0x15344d8836d043a)))) (q (q (q (w 0x9e43af87530eae 0x17f421b8a84800b 0x214405882ef162e 0x202c1f987aa80ab) (w 0x2c600388070256 0x1fc2095c10101f1 0x1bc5b041738542 0x1c3f88d4902e6)) (q (w 0x4cc2248d4080df 0x6f20bcc0d100ca 0x1940998091011e 0x34c679810680cb) (w 0x2f24088808f01e2 0xd54699833481a7 0x201c3f680df01ba 0x37e03980070faa))) (q (q (w 0x44c032410792be 0x2b8c35f80be8223 0xe6c18140bf84f2 0x19cc18581d30cce) (w 0x9e467a8141064a 0x2443584133843a 0x24605980eb10ba 0x137c64883b900b1)) (q (w 0x13240a780a113ea 0x90c00480cc8143 0x3363818b3d0167 0xf443a3835f0646) (w 0x1f9400187d9004a 0x1c3ea87d30ece 0x7c20a7c26100e6 0x946ca41198232))))) (q (q (q (q (w 0x1e4058417d800e 0x1dac40387071022 0x1e45dd40b1800e 0x1fd438287fb050e) (w 0x20ca03cc7690fe2 0x1b20bfc70b04fe 0x5ec1f986a70082 0x1c3c38887150286)) (q (w 0x19ca020c3610dfa 0x9fc57187790086 0x1e40bf8041050e 0x22415384350162) (w 0x2cc2008a3f015e 0x98409084930012 0x16e403e4041829e 0x1b60be80410087))) (q (q (w 0x124c0598159046d 0xc0470c8853106a 0x484036877b10de 0x312036c26102fa) (w 0x1fe401280410802 0x984036877710ce 0x43c09f4041800e 0x320408d816700db)) (q (w 0x59c0b281248163 0x2d62e180b4818b 0x3fc05a84010139 0x2c4090859b018a) (w 0x3794089803f01f2 0x171c45682170846 0x9840208007116a 0x2cc057816c807f)))) (q (q (q (w 0x48459e80090802 0xfc1308073000e 0x29c1028010818b 0x4ac029805d1816) (w 0x1aaa008c08f023e 0x46c0368bf50086 0xe0c14d40439902 0x4945fa40a7800e)) (q (w 0x386c23e8dd281ff 0x29c07f8dd11c22 0x19d433388f30dde 0xc2c08f838f0ce6) (w 0xa6c03180ed02ca 0x10413080430802 0x29e0628121000e 0x197403e80b30e09))) (q (q (w 0x1d244018e4b0b72 0x1ff43f887f90ff6 0x42059c0070536 0x5d451f40118252) (w 0x3fe24980090226 0x16e441880b51c31 0x3fc03e8e111ba6 0x13ac07b800b0022)) (q (w 0x100405980070536 0x31409080410086 0x20c2005c261007e 0x374c07c85b9016a) (w 0x424067807d1c22 0x2cc00580a700d6 0x1c02184010536 0x31409082610082)))))) (q (q (q (q (q (w 0x2ac066400b807e 0x19cc44b8261116a 0x1f843a3835f19ea 0x1f4c3f280030fb2) (w 0x2c03980070faa 0x30fc65881668023 0x114c1ef403f9602 0x22b40898199020a)) (q (w 0x1ae00580410022 0x4cc053c12110c9 0x203c3fc87a112b6 0x387403e8e190b72) (w 0x1cc003837501f6 0x1ac00880410016 0x34cc21080368157 0x204c403880f0e0e))) (q (q (w 0x51201bc00706aa 0x1fc43fc87050842 0x44c239815a8167 0x3162dc807d0926) (w 0x2844278335014d 0x1c1aa80b300f6 0x2ac38984210016 0x10403580c51062)) (q (w 0x7e460240a78022 0x2e6c1ea801d1a2e 0x19dc49d897504de 0x256c67a89370ce6) (w 0xd542e08073014e 0x1c4c03d8037000e 0x1ac06288310156 0x219c00580110082)))) (q (q (q (w 0x104008806b018a 0x44c23c812e8017 0x3e408f808d021e 0x76005801181a2) (w 0xdd401bc40100c5 0x48401e4041800e 0x1ae06e803f1016 0x29e648811d1625)) (q (w 0x1ec05c86950821 0x9e43f887050842 0x1c1402587fa8157 0xd841c382008167) (w 0x2f4075878104da 0x43408a80d10802 0x1da43b5856500ce 0x1dfc49187670ef6))) (q (q (w 0x2c003802500e6 0x1f740ab87ea80cf 0x984200835f0fc6 0xc3ec87470242) (w 0x1cc00387d50fa6 0x16d421083b08173 0x36fc4908e350cc6 0x1004032811300fa)) (q (w 0x21c00e8121026e 0x76033800b0172 0x1f9406781111bb9 0x2c0398067003a) (w 0x1d041af8140803b 0x1d8408c838506a2 0x2e6409886fc80cf 0x9e4674877300ce))))) (q (q (q (q (w 0x1da43b5876f04c2 0x13dc03989230ef6 0x7400380250016 0x290c09e8b6080cf) (w 0x984090835f0fba 0x1f4c00182790e8e 0x2e603980070faa 0x108413081071015)) (q (w 0x1fb4403806b0e0e 0x7403380b9000e 0x110c00f8482817b 0x7e70e82bd08c6) (w 0x4843fd83f30156 0x248413081130fea 0x7a055c0b90fe2 0x1a46eb401f8226))) (q (q (w 0x4cc331835906be 0x16d43d88873017e 0x7c03e8dbf1baa 0x2e427b8073007e) (w 0x7403380bd0156 0xd2a00fc1210016 0x199c0e98069939a 0x4f403d8673126e)) (q (w 0x1c54428835f16e2 0x6c419240bf8eae 0x33610e82790266 0x1bec3a984210065) (w 0x1bc05f80cd06be 0x143a019c27900e6 0x1ab461c8309088e 0x38ec226802b0052)))) (q (q (q (w 0xcc640819901fa 0x2c27b82610226 0xd7c0508dd68053 0x21cc19a813310ae) (w 0x16d4210807b0f62 0xa403e8dbf1c6a 0x9e40558121003e 0x13dc03980b9017a)) (q (w 0x7e033801d0016 0xf846d78117132d 0x377470e812106aa 0x1f9440987fd019e) (w 0x1c00e8067003e 0x6dc0a9401d80e6 0x18fc200864d0fd6 0x1d1c2e084f708d2))) (q (q (w 0xec5a1401f8006 0x9843ee801f00fa 0x1d9c3a381210fc6 0x1cc00380030fb2) (w 0x119a00fc00b003a 0x38460c82710722 0x118c1748465147e 0xce1ba84930012)) (q (w 0x36c43b9803b0e81 0x40738071031a 0x18bc019807d02f2 0xdd402081e70ce6) (w 0x9840908087000e 0x7c0058401003a 0x8fc03b870e8067 0x144c3b9403b810e))))))) (q (q (q (q (q (q (w 0x18bc49d86f70076 0xd840bf81e70ce6 0x193404481b700f2 0x124c004863f015e) (w 0x170427b807308d2 0x741308121010e 0xcc00f800b0802 0x113c19d809a8077)) (q (w 0x40138d410126 0x484019803b02f2 0x74005801f01a2 0xd7c02d80488003) (w 0xc3b38b6f0e8e 0x1cc00387d50fa6 0x1fec09c8236803f 0x9e3b48db70fea))) (q (q (w 0x18bc3bc834910a1 0x33d45b08673043a 0x276c2b9403384f2 0xee33986cd114a) (w 0xb0c00d81730dfd 0xec44b86f70046 0x28fc0db8279082e 0x484004864d0146)) (q (w 0x98431f85bf0802 0x13dc03984690926 0x400e85c10016 0x6e00380368013) (w 0x1cb438580ef0131 0x194c025403782e6 0x14431a86950dae 0x1fdc05b87050ff6)))) (q (q (q (w 0x9ba020c0371732 0x1ccc37c80510d2a 0x2b2024ccf918d2 0x1a443398ae30802) (w 0x18d431789750ca6 0x2e6401b80410092 0x126195808a806f 0x2e8c40581b51021)) (q (w 0x1cc00387ed0ed6 0x2dc10380328097 0x6c67a86730c5e 0x1f41ba804900de) (w 0x98402582790012 0x13dc00e801f0242 0x5a2019c0010016 0x18c01380b50272))) (q (q (w 0x9e4003806f05e6 0x10040b080330096 0x2c090807309ee 0x602013c2610002) (w 0x3640bb40518952 0x1065cc82790082 0x14402080cb0edd 0x1cc2008161004e)) (q (w 0x12c13c800900fa 0x7400f812104c2 0xcc5cc800b09ee 0x4c43bc401f8002) (w 0x1da43b787730dfa 0x7c25380371732 0x98402582790066 0x4004807d0242))))) (q (q (q (q (w 0x600e800b09ee 0x2c130807f10a5 0x1c40980730fca 0x26000877b0ffa) (w 0x20438b83751741 0x36bc43d83611a46 0x204c00e81210802 0x1dec41a87fd000e)) (q (w 0x6000800905ca 0x1f7459981490e8d 0x27403180f10fb2 0x4d4064816500ba) (w 0x47c04682610802 0x26039800701f2 0x17541858515150d 0xe4420b82790bb2))) (q (q (w 0x10044d284e10536 0x4841ba8009000e 0x2c00e80010106 0x9e02287dc803f) (w 0x9c099805510e9 0x1bbc4ba8023000a 0x19dc44b866711e6 0xa6c67a86730cea)) (q (w 0x6c25d8903018e 0x1274251807d03fa 0x20c090801f0926 0x1cc00383750012) (w 0x742e0800b09ee 0x147440c40098002 0x1fb440387071022 0x2cc3f8401b800e)))) (q (q (q (w 0x2ccc05a87ea803f 0x1f543e980030fb2 0x34a013c073000e 0x4dc032810f0226) (w 0x484200802701a2 0x290c1af8d22804f 0xc3ec87030e8e 0x1cc00387d50fa6)) (q (w 0x2b41b085fc8007 0x25d400f83e51bb6 0x229433a86770dde 0x24ec2ea830b0b32) (w 0xec2938cdb112e 0x137420b84bb165a 0x6c00383551082 0x98401381210802))) (q (q (w 0x24005801d0002 0x1402a807c8067 0x7c05681330052 0x23cc37789750046) (w 0x19dc44b86671276 0x1bc67a86730cea 0x100400d803300c6 0xd542e084f700e6)) (q (w 0x740138003000e 0x2400582610242 0x108406f401b8002 0x201c383880b1022) (w 0xd840994029800e 0x1fc43ca88331076 0x1a400f403380e6 0x24ec4ba810f03d2)))))) (q (q (q (q (q (w 0x19dc0e388970cce 0x22941ac83810ce6 0x7fc112830b153a 0x101c02c81350296) (w 0x1c6408b2d07c6 0x15400240378006 0x8c00f80ad0266 0x24ec47986ef12ea)) (q (w 0x19d433b88970cce 0xdc0318cf50ce6 0x1f401484010066 0x127425184a71396) (w 0x9c001801b0926 0x1c00482610242 0x170400584f700e6 0x4b2001c001003a))) (q (q (w 0x21bc078821d03aa 0x2144f5812100ba 0x32c43ac88530d62 0x7400583750106) (w 0x1f9441a80cf0ffa 0x1600080730006 0x92401a812f00c1 0x3c04780e91b3e)) (q (w 0x44c21486b1005e 0x3440328091021e 0x33c00e800b000e 0x403980030fca) (w 0xcc40a64009800a 0x1c40980a10bd6 0x403987e5106a 0x2400180050e2e)))) (q (q (q (w 0x105c42083308003 0x21bc6d783351a46 0xf8400088530242 0x1438b800906aa) (w 0xc40987fd106a 0x248a000c007003a 0x1c0128001001a 0x1602f80008007)) (q (w 0x26640868702cd 0x59c13c810b120d 0x15c185829b00c6 0x2c4c053815100e2) (w 0x32c400480071922 0xc0028011007e 0x48403980010042 0x1c03587ec8017))) (q (q (w 0x333c05d400f8022 0x16d46df8663005a 0x23e4126840100c6 0x44090800b001e) (w 0x1c6588009007e 0x140018019001a 0x2e03980010042 0x275c17c810100c9)) (q (w 0x3e06880870162 0x24843318c9710e5 0x10042da8e351b7e 0x2540f4802b04ea) (w 0x3244589807100ae 0x3c1aa8019001a 0x1cc0108003000a 0x6e003800b0002))))) (q (q (q (q (w 0x4ec09080a10051 0x401080070e56 0x6bc39e401d80e6 0x6c00e85b51c6a) (w 0xc002800b001e 0x40108019001a 0x40068ddd00e6 0xdd402481d68007)) (q (w 0x129c1958016800b 0x1c18d81231082 0x1cc00080210006 0x840018007000a) (w 0x34b2002c0730002 0x32445898b9500ae 0x5ac409400b8656 0x127460c80a8802f))) (q (q (w 0x6e2eb85d90426 0x114460c8c0b008d 0x27ac029801b0722 0x20c5ca8d2d010a) (w 0x6e658800b06ea 0x7e1c885d11349 0x9e04b82fd0149 0x66402b80fb02c9)) (q (w 0x7c01380f9032a 0x84041800d0036 0xc002837500e6 0x5040ee401f8002) (w 0x173c33988970046 0xa6c18588f904f2 0x1e6403181210036 0x5c00f84f70022)))) (q (q (q (w 0x32c404183750016 0x140398021000e 0x34b2005c0010006 0x101c171814b1c9a) (w 0x239c66d8433165a 0x464208c491902 0xf5a00bc63b1025 0x51c0b883610a9a)) (q (w 0x105c200802902de 0xd54008830b1082 0x28447380170086 0x40108003000a) (w 0x6e003800b00e6 0x6a00fc00701c9 0x71c00a401b8242 0x1ed200ac06d0236))) (q (q (w 0x71c20c84011146 0x134c45181468047 0x9e5cb8a7d00e2 0xaac45b8669069d) (w 0x664184813500e2 0x8c08781e9032a 0x740b8821d004e 0x6c090801506aa)) (q (w 0x44194832101c6 0x320442084171892 0x7c0038017001a 0x84001800511ce) (w 0x16000800b00e6 0x4617c813b0e55 0xc00588e7000a 0x1cc0008021000e)))))))) (q (q (q (q (q (w 0x416389228003 0x3d2001c007004a 0x554000400584c2 0x56001800b8926) (w 0x1600a84010009 0x272c53484091ae1 0x422e89e9009e 0x132002c0050006)) (q (w 0x1c001800502ba 0x78c00840038002 0x43c658819514a2 0x1cc0108001000e) (w 0x32c400440058006 0xb1c45640098006 0xb405d40118002 0x5e0b18000802b))) (q (q (w 0x1c40b85b5013d 0x21ca00dc00104c2 0x9dc03d85b5066a 0x1f46df8dd51242) (w 0xf8c0798e35082e 0x30ac13080b10012 0xc00b81210802 0x2600d80110002)) (q (w 0x1bbc2da847d00a9 0x24846eb866711e6 0x19d403e86631baa 0x1941c781130ce6) (w 0x1cc09381370616 0x18c00d82610242 0x400884010012 0x460038003002e)))) (q (q (q (w 0x2ea00bc2c70001 0x375c2da813d0982 0x36fc3318dd51242 0x18c008801700fa) (w 0x100409082610012 0x3c4564011800e 0x84001800d0072 0x3e00080730022)) (q (w 0x1c3f6803d1015 0x66402b8094802f 0x6e17c81011922 0x375449085b50029) (w 0x6c0ec84bb1b7e 0x3c00b840100c6 0x9840908009000a 0x4400680190042))) (q (q (w 0xc0008073000e 0x117413e8b3c800b 0x30c3f5400993d2 0x1f4c00387d50802) (w 0xfcc0ae87470042 0x9843ee81210fc6 0x1400480730fb2 0x40c00940098002)) (q (w 0x2e54076400d81ae 0xc06287f8801f 0x203a008c009000a 0xc0048007018a) (w 0x13042854013800a 0x386c339883113f2 0xe3c0628dd11c22 0xc2c003815d00c6))))) (q (q (q (w 0x4840af800d001e 0x4420080310016 0x1400482610026 0xbe2003c0030002) (w 0x57400980070072 0x57c006800f0656 0xc000812104c2 0xca406d80050012)) (q (w 0x9840af800d001e 0x2400280030242 0x3543aa40078002 0x314418884f10ca) (w 0x2409080310022 0x5741308401000e 0xe00080050006 0x57c001823d0181))) (w 0x14004812104c2 0x750002 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1715 := (m.upC 33 0 [32, 37] (by decide))
  have Z1716 := (m.upC 33 0 [32, 41] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2944 := (m.upC 56 1 [57, 60, 40] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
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
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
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
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h31 h57 h59 h80 h97 h103 h112 h114 h125
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404124 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4063,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z997 82),(R u98 Z1936 98),(R u125 Z3209 125)⟩,⟨⟨Z319,Z4167,Z319,Z319⟩,Z1199,(R (R Z2221 u111 111) u123 123),Z3633⟩,⟨Z544,Z1381,(R u59 Z2614 59),Z3900⟩,⟨Z722,Z1548,(R (R Z2910 u119 119) u128 128),Z3980⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4091,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1052,Z2021,Z3341⟩,⟨Z383,Z1225,Z2265,Z3733⟩,⟨Z590,Z1424,Z2678,Z3919⟩,⟨Z780,(R (R (R Z1657 u80 80) u95 95) u128 128),Z2992,Z4005⟩⟩,⟨⟨⟨Z184,Z4118,Z184,Z184⟩,(R u82 Z1107 82),Z2102,Z3495⟩,⟨(R u1 Z426 1),Z1285,Z2339,Z3803⟩,⟨Z632,Z1445,(R (R Z2726 u55 55) u61 61),Z3940⟩,⟨(R u18 Z891 18),Z1763,Z3071,Z4023⟩⟩,⟨⟨⟨Z244,Z4149,Z244,Z244⟩,Z1161,(R u98 Z2160 98),Z3561⟩,⟨(R Z506 u66 66),(R u82 Z1329 82),(R (R u112 (R (R Z2486 u80 80) u111 111) 112) u128 128),Z3857⟩,⟨Z667,Z1504,Z2795,Z3961⟩,⟨Z952,(R u98 Z1828 98),(R u127 (R u125 Z3153 125) 127),Z4044⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4068,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1007 82),(R u98 Z1948 98),Z3220⟩,⟨Z331,Z1210,Z2232,Z3653⟩,⟨Z550,(R (R Z1393 u95 95) u123 123),Z2636,Z3904⟩,⟨(R (R Z747 u31 31) u47 47),Z1606,(R u125 Z2945 125),Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4099,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1064,Z2053,Z3451⟩,⟨(R Z401 u80 80),Z1234,Z2269,Z3741⟩,⟨Z607,Z1429,Z2682,Z3924⟩,⟨Z788,(R u34 (R u1 Z1669 1) 34),Z3004,Z4009⟩⟩,⟨⟨⟨Z194,Z4122,Z194,Z194⟩,(R u82 Z1114 82),Z2117,Z3505⟩,⟨(R u65 Z443 65),(R u18 Z1293 18),(R u112 Z2359 112),Z3814⟩,⟨Z645,(R (R Z1469 u31 31) u61 61),(R Z2749 u119 119),Z3945⟩,⟨(R u82 Z903 82),Z1781,(R u59 Z3080 59),Z4029⟩⟩,⟨⟨⟨Z287,(R Z4155 u57 57),Z287,Z287⟩,(R (R Z1180 u95 95) u119 119),Z2170,Z3591⟩,⟨Z513,Z1337,Z2525,Z3866⟩,⟨Z671,Z1513,(R Z2805 u114 114),Z3965⟩,⟨Z963,(R u98 Z1838 98),(R u127 (R u125 Z3163 125) 127),Z4048⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4074,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1011 82),(R (R Z1982 u47 47) u55 55),Z3318⟩,⟨Z343,Z1214,(R u112 Z2254 112),Z3684⟩,⟨Z556,Z1404,(R (R Z2645 u119 119) u123 123),Z3910⟩,⟨Z761,(R (R Z1630 u31 31) u64 64),(R u125 Z2956 125),Z3988⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4108 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1077 18),(R u112 Z2057 112),Z3462⟩,⟨(R Z405 u80 80),(R Z1259 u57 57),(R (R Z2299 u47 47) u61 61),Z3767⟩,⟨(R Z616 u80 80),Z1436,(R Z2697 u114 114),Z3930⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1720 34),(R Z3017 u114 114),Z4013⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4128,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u82 Z1121 82),(R u34 Z2137 34),Z3538⟩,⟨(R u65 Z450 65),(R u18 Z1303 18),(R u112 Z2370 112),Z3828⟩,⟨Z650,(R u125 Z1480 125),Z2762,Z3950⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),Z1799,Z3113,Z4033⟩⟩,⟨⟨⟨Z300,(R Z4159 u57 57),Z300,Z300⟩,Z1186,(R u59 Z2190 59),Z3613⟩,⟨Z522,(R u59 Z1351 59),(R u34 (R u18 Z2557 18) 34),Z3875⟩,⟨Z704,Z1529,(R (R Z2883 u55 55) u64 64),Z3970⟩,⟨Z967,Z1852,(R u125 Z3175 125),(R Z4053 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4078,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,Z2014,Z3328⟩,⟨(R Z351 u103 103),Z1218,Z2258,Z3703⟩,⟨Z560,Z1413,Z2654,(R Z3915 u57 57)⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R (R Z1653 u80 80) u95 95),Z2965,Z3995⟩⟩,⟨⟨⟨Z159,(R Z4112 u103 103),Z159,Z159⟩,(R u18 Z1087 18),Z2077,Z3467⟩,⟨(R u1 Z417 1),Z1273,Z2309,Z3793⟩,⟨Z622,Z1440,Z2710,Z3936⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1739 98),(R u63 (R u59 Z3035 59) 63),Z4018⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4132,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2152 98),Z3553⟩,⟨Z472,(R u82 Z1322 82),(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3847⟩,⟨Z657,Z1500,Z2782,Z3957⟩,⟨Z935,(R u34 Z1811 34),(R (R Z3120 u123 123) u128 128),(R Z4038 u103 103)⟩⟩,⟨⟨⟨Z309,Z4163,Z309,Z309⟩,Z1191,Z2211,Z3618⟩,⟨Z539,(R Z1362 u31 31),(R u59 Z2596 59),Z3895⟩,⟨(R Z718 u80 80),Z1539,Z2901,Z3976⟩,⟨(R u18 Z974 18),(R (R Z1900 u97 97) u103 103),(R (R Z3198 u61 61) u64 64),Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4064,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z998 82),(R u98 Z1942 98),(R u125 Z3210 125)⟩,⟨Z320,Z1200,(R (R Z2222 u111 111) u123 123),Z3639⟩,⟨Z545,(R (R Z1389 u95 95) u123 123),Z2623,Z3901⟩,⟨(R Z723 u80 80),Z1549,(R Z2911 u128 128),Z3981⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4093,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1053,Z2027,Z3395⟩,⟨Z386,Z1226,(R u112 Z2266 112),Z3735⟩,⟨Z594,Z1425,Z2679,Z3921⟩,⟨Z782,(R u34 (R u1 Z1663 1) 34),Z2994,Z4006⟩⟩,⟨⟨⟨Z186,Z4119,Z186,Z186⟩,(R u82 Z1108 82),Z2106,Z3496⟩,⟨(R u65 Z434 65),Z1286,(R u112 Z2356 112),Z3806⟩,⟨Z634,Z1446,(R u125 Z2731 125),Z3942⟩,⟨(R u18 (R Z900 u2 2) 18),Z1764,(R u59 Z3073 59),Z4024⟩⟩,⟨⟨⟨Z276,Z4151,Z276,Z276⟩,(R Z1176 u95 95),(R u98 Z2161 98),Z3572⟩,⟨(R Z509 u66 66),(R u82 Z1331 82),(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3858⟩,⟨Z668,Z1507,(R Z2801 u114 114),Z3962⟩,⟨Z960,(R u98 Z1829 98),(R u127 (R u125 Z3154 125) 127),Z4045⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4069,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1008 82),(R u98 Z1949 98),Z3222⟩,⟨Z332,Z1211,(R u112 Z2250 112),Z3670⟩,⟨Z551,Z1394,(R (R Z2641 u119 119) u123 123),(R Z3906 u103 103)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1627 u31 31),Z2947,Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4101,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1065,(R u112 Z2054 112),Z3452⟩,⟨Z402,Z1235,Z2273,Z3756⟩,⟨(R Z612 u80 80),Z1430,Z2690,Z3925⟩,⟨Z789,(R u34 Z1714 34),Z3007,Z4010⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4123,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1115 82),(R u34 Z2122 34),Z3506⟩,⟨(R u65 Z446 65),(R u18 Z1296 18),(R u112 Z2367 112),Z3823⟩,⟨Z646,(R (R Z1470 u31 31) u61 61),Z2753,Z3946⟩,⟨(R u82 Z906 82),Z1792,(R Z3097 u64 64),Z4030⟩⟩,⟨⟨⟨Z293,Z4156,Z293,Z293⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2180 59),Z3594⟩,⟨Z517,Z1341,(R (R Z2537 u97 97) u114 114),Z3868⟩,⟨Z694,Z1516,Z2859,Z3966⟩,⟨Z964,(R u98 Z1839 98),(R u127 (R u125 Z3164 125) 127),Z4049⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4075,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1012 82),(R (R Z1983 u47 47) u55 55),Z3319⟩,⟨(R Z348 u103 103),Z1215,(R u112 Z2255 112),Z3686⟩,⟨Z557,Z1406,(R (R Z2646 u119 119) u123 123),Z3912⟩,⟨(R (R Z772 u80 80) u111 111),(R (R Z1631 u31 31) u64 64),(R u125 Z2957 125),Z3991⟩⟩,⟨⟨⟨Z139,(R Z4109 u103 103),Z139,Z139⟩,(R u18 Z1081 18),(R Z2060 u103 103),Z3463⟩,⟨Z406,Z1262,(R (R Z2300 u47 47) u61 61),Z3771⟩,⟨(R Z617 u80 80),Z1437,(R Z2699 u114 114),Z3932⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 (R Z1729 u2 2) 34),(R u63 (R u59 Z3023 59) 63),Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4129,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1126,(R u98 Z2145 98),Z3540⟩,⟨(R u65 Z452 65),(R u18 Z1308 18),(R u112 Z2371 112),Z3829⟩,⟨Z652,(R u125 Z1482 125),Z2767,Z3951⟩,⟨Z917,(R u34 Z1800 34),Z3117,Z4034⟩⟩,⟨⟨⟨Z305,Z4160,Z305,Z305⟩,Z1187,(R Z2192 u47 47),Z3614⟩,⟨Z525,(R u59 Z1356 59),(R u34 (R u18 Z2560 18) 34),Z3877⟩,⟨Z707,Z1530,(R (R Z2884 u55 55) u64 64),Z3971⟩,⟨Z970,Z1866,Z3177,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4079 u103 103),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1037,Z2015,Z3335⟩,⟨(R Z352 u103 103),Z1222,Z2259,Z3704⟩,⟨Z562,Z1418,Z2664,Z3916⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z1654 u95 95) u128 128),Z2977,Z3996⟩⟩,⟨⟨⟨Z161,(R Z4113 u103 103),Z161,Z161⟩,(R u18 Z1094 18),(R Z2088 u57 57),Z3488⟩,⟨(R u1 Z420 1),Z1274,Z2329,Z3794⟩,⟨Z625,Z1441,(R (R Z2721 u55 55) u61 61),(R Z3937 u57 57)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 (R u59 Z3036 59) 63),Z4019⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4141,(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2154 98),Z3555⟩,⟨Z486,(R u82 Z1323 82),(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3848⟩,⟨Z658,Z1501,Z2783,(R Z3958 u57 57)⟩,⟨Z941,Z1824,(R (R Z3122 u123 123) u128 128),Z4039⟩⟩,⟨⟨⟨Z310,Z4164,Z310,Z310⟩,Z1192,(R (R Z2217 u111 111) u123 123),Z3619⟩,⟨Z541,Z1369,(R u59 Z2602 59),Z3896⟩,⟨(R Z719 u80 80),Z1540,(R (R Z2906 u119 119) u128 128),Z3977⟩,⟨(R u18 Z981 18),Z1905,(R (R Z3199 u61 61) u64 64),Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4065,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z999 82),(R u98 Z1943 98),(R u125 Z3211 125)⟩,⟨Z328,Z1201,Z2223,Z3641⟩,⟨Z547,(R (R Z1390 u95 95) u123 123),Z2624,Z3902⟩,⟨Z724,Z1550,(R u125 Z2943 125),Z3982⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4095,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1059,(R u112 Z2051 112),Z3432⟩,⟨Z389,Z1228,(R u112 Z2267 112),Z3738⟩,⟨Z595,Z1426,Z2680,Z3922⟩,⟨Z783,(R u34 (R u1 Z1666 1) 34),Z2995,Z4007⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4120,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1109 82),(R Z2112 u97 97),Z3498⟩,⟨(R u65 Z437 65),Z1288,(R u112 Z2357 112),Z3808⟩,⟨Z637,Z1447,(R u125 Z2735 125),Z3943⟩,⟨(R u82 Z901 82),Z1770,(R u59 Z3075 59),Z4026⟩⟩,⟨⟨⟨Z277,Z4153,Z277,Z277⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2163 98),Z3582⟩,⟨(R Z510 u66 66),(R u82 Z1332 82),Z2488,Z3860⟩,⟨Z669,Z1509,(R Z2802 u114 114),Z3963⟩,⟨Z961,(R u98 Z1836 98),(R u127 (R u125 Z3161 125) 127),Z4046⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4071,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1009 82),(R u98 Z1950 98),(R Z3229 u128 128)⟩,⟨Z334,Z1212,Z2252,Z3680⟩,⟨Z554,Z1400,(R (R Z2642 u119 119) u123 123),Z3907⟩,⟨(R (R Z749 u31 31) u47 47),(R (R Z1628 u31 31) u64 64),Z2948,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4103 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,Z1071,(R u112 Z2055 112),Z3458⟩,⟨(R Z403 u80 80),Z1236,Z2285,Z3763⟩,⟨(R Z613 u80 80),Z1432,Z2691,(R Z3928 u103 103)⟩,⟨Z791,(R u34 Z1715 34),(R Z3015 u114 114),(R Z4011 u57 57)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4125,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1119 82),(R u34 Z2125 34),Z3508⟩,⟨(R u65 Z447 65),(R u18 Z1297 18),(R u112 Z2368 112),Z3826⟩,⟨Z647,(R (R Z1471 u31 31) u61 61),Z2755,Z3947⟩,⟨(R u82 Z907 82),(R (R Z1794 u97 97) u103 103),Z3111,(R Z4031 u57 57)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4157,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1182,(R u59 Z2184 59),Z3595⟩,⟨Z518,(R u59 Z1345 59),(R (R Z2539 u97 97) u114 114),Z3873⟩,⟨Z695,Z1527,(R (R Z2880 u55 55) u64 64),Z3967⟩,⟨Z965,(R u98 Z1840 98),(R u127 (R u125 Z3165 125) 127),Z4050⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4076 u57 57),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1023,(R (R Z1984 u47 47) u55 55),Z3325⟩,⟨(R Z349 u103 103),Z1216,(R u112 Z2256 112),Z3688⟩,⟨Z558,Z1411,Z2647,Z3913⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R Z1632 u64 64),Z2958,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z141,(R Z4110 u103 103),Z141,Z141⟩,(R u18 Z1082 18),Z2064,Z3464⟩,⟨(R u1 Z414 1),Z1264,(R (R Z2302 u47 47) u61 61),Z3773⟩,⟨Z618,Z1438,Z2700,Z3934⟩,⟨(R u18 (R u1 Z838 1) 18),(R u98 Z1735 98),(R u63 (R u59 Z3024 59) 63),Z4016⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4130 u57 57),(R u65 Z226 65),(R u65 Z226 65)⟩,Z1129,(R u98 Z2148 98),Z3542⟩,⟨Z455,(R u82 Z1316 82),Z2380,Z3830⟩,⟨Z654,(R u125 Z1492 125),Z2768,Z3955⟩,⟨Z922,(R u34 Z1802 34),(R (R Z3118 u123 123) u128 128),Z4035⟩⟩,⟨⟨⟨Z307,Z4161,Z307,Z307⟩,Z1189,Z2200,Z3615⟩,⟨Z530,(R u59 Z1357 59),(R u34 (R u18 Z2561 18) 34),Z3879⟩,⟨Z715,Z1532,Z2897,Z3973⟩,⟨(R u18 Z971 18),Z1875,Z3196,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4081,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1038,Z2017,Z3337⟩,⟨Z353,Z1223,(R u112 Z2261 112),Z3706⟩,⟨Z567,Z1421,Z2665,Z3917⟩,⟨Z778,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2978,Z3997⟩⟩,⟨⟨⟨Z172,Z4114,Z172,Z172⟩,(R u18 Z1095 18),Z2093,Z3489⟩,⟨(R u1 Z421 1),Z1277,Z2335,Z3800⟩,⟨Z628,Z1443,(R (R Z2722 u55 55) u61 61),Z3938⟩,⟨(R u82 (R u65 Z864 65) 82),Z1746,(R u63 (R u59 Z3037 59) 63),Z4020⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4143,(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2157 98),Z3559⟩,⟨Z491,(R u82 Z1325 82),(R (R u112 (R (R Z2484 u80 80) u111 111) 112) u128 128),Z3849⟩,⟨Z659,Z1502,Z2793,Z3959⟩,⟨Z948,(R u98 Z1826 98),(R u127 (R u125 Z3151 125) 127),Z4040⟩⟩,⟨⟨⟨Z315,(R Z4165 u57 57),Z315,Z315⟩,Z1196,(R Z2218 u111 111),Z3620⟩,⟨Z542,Z1370,(R u59 Z2603 59),Z3897⟩,⟨(R Z720 u80 80),Z1541,(R (R Z2907 u119 119) u128 128),(R Z3978 u57 57)⟩,⟨(R u18 Z985 18),(R u34 Z1924 34),(R (R Z3200 u61 61) u64 64),Z4061⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4067 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1000 82),(R u98 Z1944 98),(R u125 Z3212 125)⟩,⟨Z329,Z1202,Z2227,Z3651⟩,⟨Z548,(R (R Z1392 u95 95) u123 123),Z2630,Z3903⟩,⟨(R Z746 u47 47),Z1551,(R u125 Z2944 125),Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4097 u57 57),(R u65 Z125 65),(R u65 Z125 65)⟩,Z1063,(R u112 Z2052 112),Z3439⟩,⟨(R Z400 u80 80),Z1231,(R u112 Z2268 112),Z3739⟩,⟨Z599,Z1427,Z2681,Z3923⟩,⟨Z785,(R u34 (R u1 Z1668 1) 34),Z3003,Z4008⟩⟩,⟨⟨⟨(R Z191 u66 66),(R Z4121 u57 57),(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1113 82),(R Z2115 u97 97),Z3500⟩,⟨(R u65 Z440 65),(R u18 Z1290 18),(R u112 Z2358 112),Z3809⟩,⟨Z638,Z1453,(R u125 Z2744 125),Z3944⟩,⟨(R u82 Z902 82),Z1780,(R u59 Z3079 59),Z4028⟩⟩,⟨⟨⟨Z282,Z4154,Z282,Z282⟩,(R (R Z1179 u95 95) u119 119),Z2166,Z3589⟩,⟨Z512,(R u82 Z1334 82),(R Z2512 u57 57),Z3861⟩,⟨Z670,Z1510,(R Z2804 u114 114),Z3964⟩,⟨Z962,(R u98 Z1837 98),(R u127 (R u125 Z3162 125) 127),(R Z4047 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4073,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z1010 82),(R (R Z1979 u47 47) u55 55),Z3317⟩,⟨Z340,Z1213,Z2253,Z3682⟩,⟨Z555,Z1401,(R Z2644 u123 123),Z3908⟩,⟨(R (R Z750 u31 31) u47 47),(R (R Z1629 u31 31) u64 64),(R u125 Z2955 125),Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4104 u103 103),(R u65 Z129 65),(R u65 Z129 65)⟩,Z1074,Z2056,Z3460⟩,⟨(R Z404 u80 80),Z1247,(R (R Z2297 u47 47) u61 61),Z3765⟩,⟨(R Z614 u80 80),Z1433,(R Z2696 u114 114),Z3929⟩,⟨Z794,(R u34 Z1716 34),(R Z3016 u114 114),(R Z4012 u57 57)⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4127,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1120 82),(R u34 Z2126 34),Z3536⟩,⟨(R u65 Z449 65),(R u18 Z1299 18),(R u112 Z2369 112),Z3827⟩,⟨Z648,(R (R Z1473 u31 31) u61 61),Z2757,(R Z3949 u103 103)⟩,⟨(R u82 Z910 82),(R (R Z1795 u97 97) u103 103),Z3112,Z4032⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4158,(R Z298 u66 66),(R Z298 u66 66)⟩,Z1184,(R u59 Z2186 59),Z3596⟩,⟨Z519,(R u59 Z1350 59),(R u34 (R u18 Z2551 18) 34),Z3874⟩,⟨Z703,Z1528,(R (R Z2881 u55 55) u64 64),(R Z3969 u103 103)⟩,⟨Z966,(R u98 Z1841 98),(R u127 (R u125 Z3166 125) 127),Z4051⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4077,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1025,Z2011,Z3327⟩,⟨(R Z350 u103 103),Z1217,Z2257,Z3697⟩,⟨Z559,Z1412,Z2652,Z3914⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),Z1643,(R Z2962 u123 123),(R Z3994 u103 103)⟩⟩,⟨⟨⟨Z146,(R (R Z4111 u57 57) u103 103),Z146,Z146⟩,(R u18 Z1083 18),Z2065,Z3465⟩,⟨(R u1 Z415 1),Z1265,(R u125 Z2308 125),Z3774⟩,⟨Z621,Z1439,Z2707,Z3935⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1736 98),(R u63 (R u59 Z3025 59) 63),Z4017⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4131,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2151 98),Z3543⟩,⟨Z460,(R u82 Z1319 82),(R u112 Z2472 112),Z3832⟩,⟨Z656,(R Z1494 u95 95),Z2776,Z3956⟩,⟨Z934,(R u34 Z1803 34),(R (R Z3119 u123 123) u128 128),Z4036⟩⟩,⟨⟨⟨Z308,(R Z4162 u57 57),Z308,Z308⟩,Z1190,Z2205,Z3617⟩,⟨Z531,(R u59 Z1361 59),Z2594,Z3881⟩,⟨Z716,Z1538,Z2898,Z3975⟩,⟨(R u18 Z972 18),Z1877,Z3197,Z4057⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4083,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1043,Z2018,Z3339⟩,⟨Z378,Z1224,(R u112 Z2262 112),Z3719⟩,⟨Z588,Z1423,Z2671,Z3918⟩,⟨Z779,(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2989 u57 57),Z3998⟩⟩,⟨⟨⟨Z175,Z4116,Z175,Z175⟩,(R u82 Z1103 82),Z2094,Z3493⟩,⟨(R u1 Z423 1),Z1282,Z2337,Z3801⟩,⟨Z630,Z1444,(R (R Z2724 u55 55) u61 61),Z3939⟩,⟨(R u82 (R u65 Z866 65) 82),Z1751,(R u59 (R Z3042 u57 57) 59),(R Z4022 u103 103)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z4147 u57 57),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1156,(R u98 Z2158 98),Z3560⟩,⟨Z497,(R u82 Z1328 82),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3852⟩,⟨Z660,Z1503,Z2794,Z3960⟩,⟨Z950,(R u98 Z1827 98),(R u127 (R u125 Z3152 125) 127),Z4042⟩⟩,⟨⟨⟨Z318,(R Z4166 u57 57),Z318,Z318⟩,Z1198,(R (R Z2219 u111 111) u123 123),Z3632⟩,⟨Z543,Z1375,(R u59 Z2608 59),Z3899⟩,⟨(R Z721 u80 80),Z1542,(R (R Z2909 u119 119) u128 128),Z3979⟩,⟨Z995,(R u98 Z1932 98),(R (R Z3201 u61 61) u64 64),(R Z4062 u57 57)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
