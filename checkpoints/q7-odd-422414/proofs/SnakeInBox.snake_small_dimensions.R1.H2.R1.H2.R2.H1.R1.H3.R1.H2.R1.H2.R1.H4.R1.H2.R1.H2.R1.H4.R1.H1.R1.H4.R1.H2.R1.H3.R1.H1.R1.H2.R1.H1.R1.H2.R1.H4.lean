import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s2404126 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 16644333688) (lf 155655) (lf 155655)) (lf 6715398561535624495238) (lf 1810641) (lf 139104664527069)) (node (node (lf 113809185431691) (lf 16107044931) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446957) (lf 1540278906820018198) (lf 3522871)) (node (lf 118207768879251) (lf 35737953558581) (lf 893029) (lf 3285391)) (node (lf 10805829775) (lf 1499295) (lf 1648379043383132238) (lf 86871887822876))) (node (node (node (lf 4765048839) (lf 16644423800) (lf 4765048839) (lf 4765048839)) (lf 11879653513) (lf 114363102478478) (lf 3326211)) (node (node (lf 44533509398537) (lf 14362124374) (lf 44533509398537) (lf 44533509398537)) (lf 132504104607913) (lf 1558296054712582170) (lf 3195205)) (node (lf 12416393353) (lf 136901614280857) (lf 66528037642343) (lf 3506553)) (node (lf 35736342732825) (lf 581699) (lf 1085497268139327664) (lf 133051376877596))) (node (node (node (lf 1138699) (lf 105565599039546) (lf 1138699) (lf 1138699)) (lf 1417261) (lf 132506252353743) (lf 3522841)) (node (node (lf 3422773267) (lf 126458870415456) (lf 3422773267) (lf 3422773267)) (lf 133602945163411) (lf 68725987057749) (lf 3408215)) (node (lf 120407194837147) (lf 35738222026805) (lf 59930564976683) (lf 100065222246416)) (node (lf 123708011454621) (lf 127008023044231) (lf 2007157) (lf 128653464518686))) (node (node (node (lf 7453250302387237781643) (lf 119859653066816) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 12684992653) (lf 120410953375891) (lf 3326245)) (node (node (lf 10182981059645553156114) (lf 138553901154406) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 16443154611) (lf 193520556802128) (lf 3539297)) (node (lf 88521223397517) (lf 139101174472885) (lf 139104396091627) (lf 86871619387416)) (node (lf 10773348927599370633250) (lf 12175328513094792527882) (lf 2039929) (lf 13825761358)))) (node (node (node (node (lf 1204359) (lf 12483674170) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 1062970472298791052) (lf 139104597409980)) (node (node (lf 113810124972175) (lf 117661569302606) (lf 113810124972175) (lf 113810124972175)) (lf 11216124826914660876304) (lf 118211594469526) (lf 3473723)) (node (lf 118209782210711) (lf 66524816023607) (lf 7047274535) (lf 3391859)) (node (lf 1318945) (lf 35738222010417) (lf 7584194609) (lf 100066027552796))) (node (node (node (lf 11208351879) (lf 12214362166) (lf 11208351879) (lf 11208351879)) (lf 1400875) (lf 53331750412361) (lf 3547567)) (node (node (lf 97317584773261) (lf 133055269191766) (lf 97317584773261) (lf 97317584773261)) (lf 1466419) (lf 120960977617098) (lf 3342661)) (node (lf 50029859676187) (lf 1531963) (lf 108807456308923179341512744) (lf 3375485)) (node (lf 53330676293661) (lf 598083) (lf 1666395641519816754) (lf 10940039198))) (node (node (node (lf 2885804043) (lf 119859250413626) (lf 2885804043) (lf 2885804043)) (lf 7315234859) (lf 15101206673) (lf 3490077)) (node (node (lf 12013707411) (lf 136354475212896) (lf 12013707411) (lf 12013707411)) (lf 8929061900174174208146) (lf 15101305051) (lf 3359067)) (node (lf 120407060603019) (lf 33539064438813) (lf 130307900334283) (lf 113259361976336)) (node (lf 7084274890716363292816) (lf 5436416071) (lf 68727329415253) (lf 138549069316126))) (node (node (node (lf 95118293082253) (lf 128655746220096) (lf 95118293082253) (lf 95118293082253)) (lf 11879702699) (lf 133055269986450) (lf 3244331)) (node (node (lf 99516339658901) (lf 138554169589866) (lf 99516339658901) (lf 99516339658901)) (lf 9002857885867424759956) (lf 15101305041) (lf 3309923)) (node (lf 8117414157133615939732) (lf 139100905971869) (lf 139104127639725) (lf 105563317338136)) (node (lf 1482921) (lf 15772377291) (lf 206716307046456) (lf 14631067738)))) (node (node (node (node (lf 1335443) (lf 14362722390) (lf 1335443) (lf 1335443)) (lf 7046832169) (lf 44535523106831) (lf 1139544861982818492)) (node (node (lf 113810124955783) (lf 126457662455886) (lf 113810124955783) (lf 113810124955783)) (lf 132503030849705) (lf 16711950489) (lf 3375425)) (node (lf 10330428900450345598996) (lf 66524816023605) (lf 128108608643239) (lf 3277173)) (node (lf 53328528793629) (lf 1441187618913452064) (lf 132507057856721) (lf 113260167282716))) (node (node (node (lf 13356032135) (lf 123157516910646) (lf 13356032135) (lf 13356032135)) (lf 129204361732267) (lf 62127843434513) (lf 3457297)) (node (node (lf 7674638256168252850312) (lf 14630559834) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 63225610002451) (lf 990912328639266970) (lf 3359055)) (node (lf 32437673615379) (lf 1414163272302936090) (lf 136905372803241) (lf 3506557)) (node (lf 53330676293649) (lf 47834058006599) (lf 134706483716275) (lf 105563719991326))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 7315365933) (lf 63227757764691) (lf 3473695)) (node (node (lf 14161207443) (lf 16107044965) (lf 14161207443) (lf 14161207443)) (lf 4094074931) (lf 14832853149) (lf 3539291)) (node (lf 102815008776331) (lf 35738221912093) (lf 129758144512202) (lf 9664503824)) (node (lf 811043) (lf 5436416009) (lf 112434676557187076642734132) (lf 12215148598))) (node (node (node (lf 17043571204107) (lf 138551351017536) (lf 17043571204107) (lf 17043571204107)) (lf 11879702671) (lf 7852499029) (lf 3244337)) (node (node (lf 47830836387863) (lf 136355683172466) (lf 47830836387863) (lf 47830836387863)) (lf 30239992635415) (lf 1859683) (lf 3228009)) (node (lf 1302559) (lf 1581243) (lf 16175177901) (lf 119856968712216)) (node (lf 56628540153895) (lf 120410416439435) (lf 2072701) (lf 15436374118)))) (node (node (node (node (lf 1543626759) (lf 15436464230) (lf 1543626759) (lf 1543626759)) (lf 12416524455) (lf 5302181903) (lf 3227907)) (node (node (lf 7600842271574514024582) (lf 136353267253326) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 106114751766673) (lf 16644833432) (lf 3506497)) (node (lf 10268893321) (lf 66524279021593) (lf 127558852821158) (lf 3375481)) (node (lf 35736342749201) (lf 12953559217) (lf 132506990739632) (lf 10469810204))) (node (node (node (lf 40134926082057) (lf 131953610063926) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715851) (lf 12396716465226540187664) (lf 3277077)) (node (node (lf 3422724115) (lf 133055537627226) (lf 3422724115) (lf 3422724115)) (lf 133602945179827) (lf 68725987057755) (lf 3277139)) (node (lf 50031738740763) (lf 12550824107) (lf 1925227) (lf 85771570872336)) (node (lf 88521223381137) (lf 98531217785703672605851654) (lf 134156727894194) (lf 119857371365406))) (node (node (node (lf 13624270987) (lf 138550948364346) (lf 13624270987) (lf 13624270987)) (lf 15906218155) (lf 63228026183699) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 128658296356966) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 7852236853) (lf 139103322218653) (lf 3408225)) (node (lf 6862900449933387776138) (lf 139100906021045) (lf 1062978719843958954) (lf 133050571571216)) (node (lf 1859747) (lf 58829979639883) (lf 139104933028021) (lf 12886237248))) (node (node (node (lf 43432789794823) (lf 15033172035) (lf 43432789794823) (lf 43432789794823)) (lf 11745419407) (lf 188022327492678) (lf 3359031)) (node (lf 30238650327047) (lf 1396146674501730326) (lf 133056343859362) (lf 3309933)) (node (lf 1288047087694561294) (lf 1532087) (lf 925775) (lf 131951596797976)) (node (lf 127004935774343) (lf 1712331) (lf 1711436585663037532) (lf 16107462768))))) (node (node (node (node (node (lf 548875) (lf 16912449571) (lf 548875) (lf 548875)) (lf 8486322021408760414342) (lf 1941713) (lf 139104664527037)) (node (node (lf 87420906365063) (lf 16241279043) (lf 87420906365063) (lf 87420906365063)) (lf 35737416572945) (lf 14430134471) (lf 3359035)) (node (lf 87421443301511) (lf 66524279136309) (lf 958565) (lf 3309935)) (node (lf 10671579279) (lf 1433759) (lf 1974385) (lf 10469269532))) (node (node (node (lf 11208302727) (lf 16912859260) (lf 11208302727) (lf 11208302727)) (lf 15637815465) (lf 114363102445710) (lf 3350935)) (node (node (lf 82209907429036952849072140) (lf 126458199326806) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 132503030800529) (lf 1558295504352788506) (lf 3227973)) (node (lf 6789122479188201341064) (lf 106115288604825) (lf 62129454243913) (lf 3539321)) (node (lf 53328528777241) (lf 614467) (lf 1990771) (lf 136349911810076))) (node (node (node (lf 1006739467) (lf 12482797626) (lf 1006739467) (lf 1006739467)) (lf 3288703019) (lf 123709085573265) (lf 3244315)) (node (node (lf 5570256915) (lf 128657893703776) (lf 5570256915) (lf 5570256915)) (lf 133603213598867) (lf 53332555767837) (lf 3424599)) (node (lf 102814874558611) (lf 35738222026797) (lf 7181459531) (lf 102264245534736)) (node (lf 106113677861009) (lf 117661570228358) (lf 68727597867123) (lf 131951999451166))) (node (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (lf 15906349229) (lf 133605092909203) (lf 3162407)) (node (node (lf 86321931657363) (lf 131957099724906) (lf 86321931657363) (lf 86321931657363)) (lf 12685090997) (lf 193520556802080) (lf 3162467)) (node (lf 103914654638235) (lf 106115557073053) (lf 16175177963) (lf 11678187544)) (node (lf 1384611) (lf 14698537163) (lf 206716307144808) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 12886327360) (lf 1335431) (lf 1335431)) (lf 7046766631) (lf 1695823) (lf 139104597278908)) (node (node (lf 113811198713999) (lf 119860592590926) (lf 113811198713999) (lf 113811198713999)) (lf 97318524526737) (lf 16711950551) (lf 3506491)) (node (lf 7896026205551422750854) (lf 66524279136297) (lf 6913024071) (lf 3424627)) (node (lf 18144022470681) (lf 35738222010401) (lf 7584161873) (lf 102265050841116))) (node (node (node (lf 13355835527) (lf 113261912113206) (lf 13355835527) (lf 13355835527)) (lf 58827831877675) (lf 62127843434569) (lf 3383707)) (node (node (lf 7674566190327676371080) (lf 136353804124246) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 32439284441139) (lf 990912328639266970) (lf 3211591)) (node (lf 32437539397651) (lf 33539064487963) (lf 136905372803303) (lf 3391869)) (node (lf 35736342700049) (lf 696393) (lf 1666395641519685682) (lf 11678236702))) (node (node (node (lf 5033287691) (lf 123157785346106) (lf 5033287691) (lf 5033287691)) (lf 4094042157) (lf 16174948497) (lf 3359007)) (node (node (lf 14161191059) (lf 138553498501216) (lf 14161191059) (lf 14161191059)) (lf 8929061901273685835922) (lf 139103322218715) (lf 3391835)) (node (lf 120409073885339) (lf 68723570860077) (lf 130307900334251) (lf 117657408552976)) (node (lf 319523) (lf 7047028807) (lf 68727597867061) (lf 1425443))) (node (node (node (lf 10537279629) (lf 131954281152576) (lf 10537279629) (lf 10537279629)) (lf 97318524510351) (lf 133055538421906) (lf 3309867)) (node (node (lf 1237015) (lf 133057014022256) (lf 1237015) (lf 1237015)) (lf 1499191) (lf 15101304993) (lf 3342691)) (node (lf 8117414157133615939724) (lf 139100905906333) (lf 15906726061) (lf 10201096216)) (node (lf 1482925) (lf 14698504331) (lf 16712114409) (lf 15033172003)))) (node (node (node (node (lf 89070240874630) (lf 14631157850) (lf 89070240874630) (lf 89070240874630)) (lf 7046897705) (lf 5436465167) (lf 3162371)) (node (node (lf 113811198697607) (lf 128656685744206) (lf 113811198697607) (lf 113811198697607)) (lf 106114751783057) (lf 16644833494) (lf 3408193)) (node (lf 10330428896601853558792) (lf 35737953443865) (lf 128108608413863) (lf 3309941)) (node (lf 18144022437905) (lf 1441187618913386528) (lf 132507057856689) (lf 117658213859356))) (node (node (node (lf 7305658333200028598407) (lf 12214640694) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 129205167038635) (lf 62128917192777) (lf 3522833)) (node (node (lf 7674638256168252833928) (lf 126458467762266) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 92484965266054652776169490) (lf 120410617757850) (lf 3457359)) (node (lf 50029859659795) (lf 1414162721943142426) (lf 131957033582760) (lf 3539325)) (node (lf 123705863954589) (lf 56630151028807) (lf 134706483585203) (lf 10603749406))) (node (node (node (lf 13624254603) (lf 131953878499386) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 63228026200147) (lf 3490079)) (node (node (lf 12013756563) (lf 16241279077) (lf 12013756563) (lf 12013756563)) (lf 7852171315) (lf 139103053766813) (lf 3244381)) (node (lf 120407194820747) (lf 68723839311917) (lf 129758144512170) (lf 126453501706256)) (node (lf 1368227) (lf 7047028745) (lf 139104933028083) (lf 12482723875))) (node (node (node (lf 17043571204103) (lf 13825065027) (lf 17043571204103) (lf 17043571204103)) (lf 11745452199) (lf 6241820693) (lf 3162419)) (node (node (lf 47832447000599) (lf 138554706460786) (lf 47832447000599) (lf 47832447000599)) (lf 11437233557518980268054) (lf 106993846205060452603936802) (lf 3309929)) (node (lf 17044242358287) (lf 1581239) (lf 1135039063399415980) (lf 123155503644696)) (node (lf 10847144904496058220550) (lf 129206509461643) (lf 68727329366109) (lf 15704342563)))) (node (node (node (node (lf 2617368583) (lf 15704899690) (lf 2617368583) (lf 2617368583)) (lf 11342766217) (lf 12322785372643846045710) (lf 3260675)) (node (node (lf 1187857) (lf 138552290541646) (lf 1187857) (lf 1187857)) (lf 132504104607917) (lf 1794139) (lf 3522881)) (node (lf 101715094446217) (lf 136901614297269) (lf 127558852591782) (lf 3408249)) (node (lf 53328528793617) (lf 12953559201) (lf 1085497268139327664) (lf 126454307012636))) (node (node (node (lf 84122371432583) (lf 133053121708086) (lf 84122371432583) (lf 84122371432583)) (lf 129205167022219) (lf 15101206735) (lf 3375385)) (node (node (lf 1812127763) (lf 136354072559706) (lf 1812127763) (lf 1812127763)) (lf 133603213615283) (lf 53332555816989) (lf 3293523)) (node (lf 50031738707979) (lf 12550758555) (lf 7315742819) (lf 86871082516496)) (node (lf 106113677893785) (lf 127008023109831) (lf 134156727763122) (lf 123155906297886))) (node (node (node (lf 11476885643) (lf 12885450816) (lf 11476885643) (lf 11476885643)) (lf 12685025453) (lf 102157552558725185994768402) (lf 3227941)) (node (node (lf 29139004497941) (lf 131956831289446) (lf 29139004497941) (lf 29139004497941)) (lf 12416622771) (lf 16980353181) (lf 3440993)) (node (lf 8043618172539877081226) (lf 139100906021037) (lf 129207784521898) (lf 136349106503696)) (node (lf 368675) (lf 50033081278475) (lf 136355885498548) (lf 548899))) (node (node (node (lf 9961593089371192508422) (lf 827459) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 792729753094504590) (lf 1540278906820018198) (lf 3408183)) (node (lf 47830836371463) (lf 1396146124410372118) (lf 133056612294818) (lf 3342701)) (node (lf 1288046537603203086) (lf 1532079) (lf 876647) (lf 133051108442136)) (node (lf 127005875364007) (lf 1810635) (lf 1711436585663037500) (lf 16241279011))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 16912769148) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1384489) (lf 1941725) (lf 139104664395965)) (node (node (lf 96216999387271) (lf 16643981379) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446953) (lf 14430134423) (lf 3391803)) (node (lf 118207768879239) (lf 35737953558569) (lf 1892455) (lf 3482023)) (node (lf 10671546511) (lf 864793395251757214) (lf 7584194665) (lf 10940022812))) (node (node (node (lf 13355786375) (lf 102266795671606) (lf 13355786375) (lf 13355786375)) (lf 15637881001) (lf 113813011087502) (lf 3449251)) (node (node (lf 82209907429036952849072136) (lf 128657222615126) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 132504104607889) (lf 121510733439179) (lf 3260741)) (node (lf 1269787) (lf 136902151184553) (lf 66528037642313) (lf 3187075)) (node (lf 35736342732817) (lf 680003) (lf 64329148424243) (lf 138548935098396))) (node (node (node (lf 1812045835) (lf 113262180548666) (lf 1812045835) (lf 1812045835)) (lf 4094009387) (lf 132505178595473) (lf 3375389)) (node (node (lf 5570453523) (lf 131956428636256) (lf 5570453523) (lf 5570453523)) (lf 6863008549520194945170) (lf 68725987057693) (lf 3490135)) (node (lf 120407060603027) (lf 35738222026781) (lf 7181459499) (lf 105562780467216)) (node (lf 123705863905425) (lf 126457663250566) (lf 66528306159701) (lf 133051511095326))) (node (node (node (lf 1206988891270258698) (lf 12885729344) (lf 1206988891270258698) (lf 1206988891270258698)) (lf 8707709976289488486540) (lf 133605361344659) (lf 3309863)) (node (node (lf 99516071190675) (lf 133056611369066) (lf 99516071190675) (lf 99516071190675)) (lf 16443220149) (lf 1585320401323032608) (lf 3195235)) (node (lf 121506840682651) (lf 139101174472877) (lf 132507057873069) (lf 100065759117336)) (node (lf 1482915) (lf 15772278987) (lf 1693419988130267192) (lf 14362632278)))) (node (node (node (node (lf 1204363) (lf 1425475) (lf 1204363) (lf 1204363)) (lf 3825606697) (lf 5436465227) (lf 139104060407996)) (node (node (lf 113810124955787) (lf 123159127523406) (lf 113810124955787) (lf 113810124955787)) (lf 132503030849709) (lf 15101255833) (lf 3522875)) (node (lf 1253401) (lf 66524279136281) (lf 6913024039) (lf 3506547)) (node (lf 18144022470673) (lf 11806208974138999439392) (lf 7584161841) (lf 105563585773596))) (node (node (node (lf 11208417415) (lf 117659958689846) (lf 11208417415) (lf 11208417415)) (lf 58827831861259) (lf 62128917192783) (lf 3178765)) (node (node (lf 7674638247921714299016) (lf 138552827412566) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 32439284424723) (lf 120960977617050) (lf 3375433)) (node (lf 32437539397643) (lf 1414163272303001642) (lf 132506789404841) (lf 3416479)) (node (lf 53328528744465) (lf 1459221260487163970) (lf 1666395090623021106) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 12483076154) (lf 2885902347) (lf 2885902347)) (lf 3288702989) (lf 132506252353681) (lf 3408159)) (node (node (lf 10403111059) (lf 15435874405) (lf 10403111059) (lf 10403111059)) (lf 1482805) (lf 123709890977949) (lf 3440987)) (node (lf 102815008776339) (lf 68723570860061) (lf 130307900137643) (lf 119856431841296)) (node (lf 352291) (lf 4899528713) (lf 112434528969722038816768052) (lf 1425571))) (node (node (node (lf 774704907479523466) (lf 133053792796736) (lf 774704907479523466) (lf 774704907479523466)) (lf 11879702695) (lf 6241820755) (lf 3326251)) (node (node (lf 17044108140563) (lf 136355548954736) (lf 17044108140563) (lf 17044108140563)) (lf 31339772796951) (lf 15101206689) (lf 3178857)) (node (lf 8117414155484147122316) (lf 7084401006900703232156) (lf 16980517101) (lf 113259898847256)) (node (lf 98967590600866) (lf 15772246155) (lf 136905641238713) (lf 15033720928)))) (node (node (node (node (lf 1105927) (lf 15033811040) (lf 1105927) (lf 1105927)) (lf 89464347826477860678582280) (lf 5302214727) (lf 3187075)) (node (node (lf 113811198828687) (lf 131955220676686) (lf 113811198828687) (lf 113811198828687)) (lf 132504104607919) (lf 15034138776) (lf 3440961)) (node (lf 10330428900450345598984) (lf 66524816023593) (lf 127008828350631) (lf 3342709)) (node (lf 35736342749209) (lf 1441187618644951072) (lf 132506789224625) (lf 119857237147676))) (node (node (node (lf 13745036271623) (lf 126456051843126) (lf 13745036271623) (lf 13745036271623)) (lf 129204227498123) (lf 53331750363153) (lf 3178773)) (node (node (lf 1204243) (lf 128657491050586) (lf 1204243) (lf 1204243)) (lf 92487031301390908245950482) (lf 1810525) (lf 3244369)) (node (lf 32437673615371) (lf 12685107371) (lf 136355080093864) (lf 3383707)) (node (lf 123705863954585) (lf 43435608825863) (lf 133605898215603) (lf 113260301500446))) (node (node (node (lf 10403045515) (lf 133053390143546) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 63228026216531) (lf 3522847)) (node (node (lf 14161240211) (lf 16643981413) (lf 14161240211) (lf 14161240211)) (lf 4094107701) (lf 16980386013) (lf 3318163)) (node (lf 120409073868947) (lf 68723839311901) (lf 1062978719843958954) (lf 128652524994576)) (node (lf 1400995) (lf 12101532530700077023240) (lf 136905641320629) (lf 12483584058))) (node (node (node (lf 43432789811215) (lf 14362001475) (lf 43432789811215) (lf 43432789811215)) (lf 96218744414351) (lf 7852433429) (lf 3277107)) (node (node (lf 30238650327059) (lf 138555109113976) (lf 30238650327059) (lf 30238650327059)) (lf 1396146674501828646) (lf 133606435250403) (lf 3178861)) (node (lf 1288047087694594070) (lf 1581231) (lf 925803) (lf 126454038577176)) (node (lf 127005338443943) (lf 129207314768011) (lf 68727329235005) (lf 15704809578)))) (node (node (node (node (lf 2617434119) (lf 16107552880) (lf 2617434119) (lf 2617434119)) (lf 15637749927) (lf 114912858300615) (lf 3285391)) (node (node (lf 9346855575561) (lf 119861129461846) (lf 9346855575561) (lf 9346855575561)) (lf 132503030833297) (lf 1558296054712647754) (lf 3547567)) (node (lf 10268876937) (lf 106115288703129) (lf 127008761233574) (lf 3424633)) (node (lf 53330676293663) (lf 12953460897) (lf 132506990543024) (lf 128653330300956))) (node (node (node (lf 92919001391241) (lf 136351656640566) (lf 92919001391241) (lf 92919001391241)) (lf 6862972516324592599178) (lf 16174948559) (lf 3424537)) (node (node (lf 3422740499) (lf 138553095848026) (lf 3422740499) (lf 3422740499)) (lf 133602810945683) (lf 68725718605909) (lf 3342675)) (node (lf 85231410240267290920763402) (lf 102816351084699) (lf 7315742795) (lf 9663963152)) (node (lf 123705863938201) (lf 118211393151111) (lf 1099011914909499570) (lf 10604027934))) (node (node (node (lf 13624369291) (lf 113262583201856) (lf 13624369291) (lf 13624369291)) (lf 11879686285) (lf 102158438020455122562727954) (lf 3260709)) (node (node (lf 46731190542357) (lf 133056342933606) (lf 46731190542357) (lf 46731190542357)) (lf 12685058227) (lf 1843297) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 139100906021021) (lf 1941613) (lf 138548129792016)) (node (lf 368681) (lf 58829979607051) (lf 138554908754100) (lf 1335363))) (node (node (node (lf 87420906365067) (lf 15435874371) (lf 87420906365067) (lf 87420906365067)) (lf 1450033) (lf 188022327492630) (lf 3424567)) (node (lf 47832447049751) (lf 828762948696850582) (lf 827491) (lf 3211631)) (node (lf 10805829787) (lf 1532063) (lf 876623) (lf 136349643374616)) (node (lf 127005338427527) (lf 1941707) (lf 1711436585662906428) (lf 16241680498))))) (node (node (node (node (node (lf 1138823) (lf 12215238710) (lf 1138823) (lf 1138823)) (lf 3288670247) (lf 1941645) (lf 139104597410012)) (node (node (lf 113809185431687) (lf 16912449603) (lf 113809185431687) (lf 113809185431687)) (lf 62126769446929) (lf 118211661586583) (lf 3440955)) (node (lf 118209782161559) (lf 35737953558553) (lf 57731273482311) (lf 3359091)) (node (lf 720663361889681550) (lf 1581121) (lf 7584194641) (lf 11678220316))) (node (node (node (lf 10134610055) (lf 105565330604086) (lf 10134610055) (lf 10134610055)) (lf 15637749897) (lf 1712209) (lf 3514795)) (node (node (lf 97317584773263) (lf 131955757547606) (lf 97317584773263) (lf 97317584773263)) (lf 7084346957107568115856) (lf 120410684874907) (lf 3293509)) (node (lf 32437673631771) (lf 136902151184537) (lf 108807751488355205487820872) (lf 3219847)) (node (lf 53328528777233) (lf 811075) (lf 1666395641519816786) (lf 10603487262))) (node (node (node (lf 1812062219) (lf 117660227125306) (lf 1812062219) (lf 1812062219)) (lf 3020251149) (lf 16175079633) (lf 3391773)) (node (node (lf 10403094675) (lf 133055940280416) (lf 10403094675) (lf 10403094675)) (lf 8929061901273753084066) (lf 12839492372788973043740) (lf 3539287)) (node (lf 102814874558603) (lf 68723839311931) (lf 7181262891) (lf 9664225296)) (node (lf 123708011454617) (lf 126458200121478) (lf 66528306159669) (lf 136350046027806))) (node (node (node (lf 86321394720907) (lf 126456722931776) (lf 86321394720907) (lf 86321394720907)) (lf 97318524510375) (lf 119861130453138) (lf 3424553)) (node (node (lf 99516339626131) (lf 136355146301546) (lf 99516339626131) (lf 99516339626131)) (lf 16443154581) (lf 193520556703776) (lf 3228003)) (node (lf 8117288054694580748428) (lf 139101174472861) (lf 16980484331) (lf 102264782405656)) (node (lf 1417385) (lf 13893197963) (lf 206716307144760) (lf 14630469667)))) (node (node (node (node (lf 1335435) (lf 13825851470) (lf 1335435) (lf 1335435)) (lf 3288670217) (lf 5436465223) (lf 1139544861982818492)) (node (node (lf 113811198697611) (lf 13825253454) (lf 113811198697611) (lf 113811198697611)) (lf 97318524493969) (lf 16711868569) (lf 3350935)) (node (lf 31337759285257) (lf 35737953542169) (lf 128108608643271) (lf 3539315)) (node (lf 35736342749213) (lf 1441187618913452080) (lf 7583965233) (lf 10469531676))) (node (node (node (lf 13355901063) (lf 119858981978166) (lf 13355901063) (lf 13355901063)) (lf 10994736873683535806474) (lf 53331750412305) (lf 3211535)) (node (node (lf 7674638256168252850316) (lf 123159932829786) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 63225878470707) (lf 120960977551514) (lf 3342667)) (node (lf 50031738724379) (lf 1414163272303001626) (lf 136904835915945) (lf 3441021)) (node (lf 53330676293657) (lf 1630279) (lf 134706483716307) (lf 102265185058846))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 7315267629) (lf 1728595) (lf 3440927)) (node (node (lf 12013723795) (lf 15704342629) (lf 12013723795) (lf 12013723795)) (lf 3825639475) (lf 16980353243) (lf 3490139)) (node (lf 120407194820755) (lf 68723839311925) (lf 129207851638955) (lf 123154966773776)) (node (lf 417827) (lf 7047094345) (lf 112434676543674628493180980) (lf 12214255651))) (node (node (node (lf 1171471) (lf 136352327729216) (lf 1171471) (lf 1171471)) (lf 97318524477583) (lf 7852433491) (lf 3211569)) (node (node (lf 30238650343447) (lf 138554572243056) (lf 30238650343447) (lf 30238650343447)) (lf 31339772698647) (lf 123709823778976) (lf 3211625)) (node (lf 8117414157133615890572) (lf 9298023808194401697964) (lf 139104396091565) (lf 117657945423896)) (node (lf 1368103) (lf 129207314800843) (lf 136905574121656) (lf 15435874339)))) (node (node (node (node (lf 1006706695) (lf 1425509) (lf 1006706695) (lf 1006706695)) (lf 11879653543) (lf 5302214671) (lf 3195139)) (node (node (lf 6420178585566483398790) (lf 133054732320846) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 132503030849681) (lf 16644751512) (lf 3473729)) (node (lf 84122774184073) (lf 66524816023577) (lf 127558852821190) (lf 3252619)) (node (lf 53328528793625) (lf 12953559225) (lf 132506990739664) (lf 123155772080156))) (node (node (node (lf 40133852274697) (lf 128655075131446) (lf 40133852274697) (lf 40133852274697)) (lf 129205167055019) (lf 62128917192721) (lf 3227925)) (node (node (lf 1812111379) (lf 131956025983066) (lf 1812111379) (lf 1812111379)) (lf 92487031319405306755432466) (lf 53332555817045) (lf 3162451)) (node (lf 50029859659787) (lf 103916399648939) (lf 136355549880488) (lf 83572547584016)) (node (lf 123708011454623) (lf 56630687948871) (lf 134156727894226) (lf 117658348077086))) (node (node (node (lf 11476787339) (lf 136351925076026) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 63227757748243) (lf 3178789)) (node (node (lf 14161436819) (lf 16912449637) (lf 14161436819) (lf 14161436819)) (lf 4094074901) (lf 15101304989) (lf 3375457)) (node (lf 120409073868939) (lf 106115557187741) (lf 129758144315562) (lf 131951059927056)) (node (lf 1466531) (lf 1663051) (lf 139104664576181) (lf 12885426211))) (node (node (node (lf 43432789794827) (lf 14630469699) (lf 43432789794827) (lf 43432789794827)) (lf 11745452175) (lf 1761367) (lf 3309875)) (node (lf 47830836371475) (lf 1396146674501828630) (lf 128658297348258) (lf 3244397)) (node (lf 1288047087694594062) (lf 1581215) (lf 925799) (lf 128653061865496)) (node (lf 127005875314855) (lf 1053962173398212746) (lf 68726792364093) (lf 16107044899)))) (node (node (node (node (lf 4764917767) (lf 16241770610) (lf 4764917767) (lf 4764917767)) (lf 12416589993) (lf 114363102478534) (lf 3293443)) (node (node (lf 44533509398543) (lf 123159664394326) (lf 44533509398543) (lf 44533509398543)) (lf 106114751733905) (lf 1558296054712647706) (lf 3178821)) (node (lf 12416393365) (lf 136902151184565) (lf 1908841) (lf 3449251)) (node (lf 18143888220177) (lf 869298094524989600) (lf 132506722107568) (lf 131951865233436))) (node (node (node (lf 92369178402950) (lf 138550679928886) (lf 92369178402950) (lf 92369178402950)) (lf 8633913990596238000266) (lf 14027448465) (lf 3490073)) (node (node (lf 5570224147) (lf 15033213024) (lf 5570224147) (lf 5570224147)) (lf 133603213631667) (lf 68725718605853) (lf 3359063)) (node (lf 85232590957988797898440714) (lf 1548349) (lf 7315742763) (lf 11678122000)) (node (lf 123705863938193) (lf 127007486173319) (lf 133605831098546) (lf 126454441230366))) (node (node (node (lf 13624500363) (lf 117660629778496) (lf 13624500363) (lf 13624500363)) (lf 15906250925) (lf 133605361377491) (lf 3309861)) (node (node (lf 10182981059645284720658) (lf 136354877866086) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 12148170901) (lf 53332555735073) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 106115557138589) (lf 13429734148749317144620) (lf 85772107743256)) (node (lf 434221) (lf 12175328519692063694914) (lf 138555110105268) (lf 13825064995))) (node (node (node (lf 96216999387275) (lf 15704342595) (lf 96216999387275) (lf 96216999387275)) (lf 35737416605713) (lf 188022327394326) (lf 3506487)) (node (lf 47832446984199) (lf 1515577) (lf 860261) (lf 3244399)) (node (lf 88521357582479) (lf 1499311) (lf 843855) (lf 138548666662936)) (node (lf 127005875298439) (lf 1663117) (lf 1711436585126035516) (lf 16643981347))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23de39f82871015 0x23e647685791131 0x23ee2bb85791121 0x15dc40c808b0ea5) (w 0x20642bb881c91fb 0x240639a864a91ff 0x24160ba89038d22 0xe4a483c7350d21)) (q (w 0x4e40ba49099206 0x243602b80969217 0x22c487c43f0841 0x1a6e314869a9223) (w 0x189c34c4913872a 0x1c7248ac653072a 0x246634a89178e3e 0x4e4425491b8bca))) (q (q (w 0x247e27a8516923b 0x1c74490c71f0db5 0x179c492c4e71247 0x24a60ce84e6924f) (w 0x24ae4598139109d 0x1c62496c9010dad 0x1cd4341492f8e6a 0x1cea499c6d71263)) (q (w 0x197a49ac7c3086e 0xeb40f086a70daa 0x24e60d884e6926f 0x19e249dc9190729) (w 0xfbc254492f925e 0x24fe10e8536927b 0x19524a0c3f90845 0x250e0bb86558c52)))) (q (q (q (w 0x251645b84bb0f3d 0x242a4a3c3af0849 0x252e0ce894981fa 0x1eba4a6c3450f3d) (w 0x236a4a7c7ab046e 0x5da4a8c5750af6 0x25560ce89538272 0x1d3a4abc9410849)) (q (w 0x4a4acc19d0332 0x19ca4adc1d70586 0xad432b86738e4a 0xc2417a495d83c2) (w 0x25861a3838e92bf 0x258e0cb80ef02f1 0x1a424b2c2db0589 0x25a619689679262))) (q (q (w 0x25ae0ce83470722 0x1e724b6c5610b2d 0x25be3ca879107de 0x13ba31bc7170c6d) (w 0x14624b8c4af07f2 0x174c2dd497383f6 0xe4c481817892eb 0x1cac39686d892ef)) (q (w 0xddc1ba87aa92f3 0x25f60de87ba92f7 0x1ca24bfc7e50025 0x1b7c36e49818c56) (w 0x13944c1c6990dbb 0x1ace38286b2930b 0x192a33ec6250cf9 0x24b4272464b9302))))) (q (q (q (q (w 0x1cac3968692930f 0x5140a480129313 0x263639a86c89317 0x189c345498f8dae) (w 0x1a1639686849323 0x264436749938c9a 0x1f544c588489323 0x1fa63f480129317)) (q (w 0x262c0a58143028e 0x26564c687289317 0x4a4cbc4d31195 0x1f640094805900a) (w 0x1fb63f680128fb3 0x107a3eac7d50025 0x10ec27749998776 0x12ba4cec4d51337))) (q (q (w 0x2686267899f87c6 0x19e24d1c99d1115 0x24bc17c46798e6a 0x269e48c85e6934b) (w 0xcba4d4c6790d21 0x189c33f49ab8552 0x26be32982f9135b 0x193c4d8c71f0d85)) (q (w 0x1afa4dac47f1367 0x26e638c89b78e6a 0x4a4ddc67d0c9d 0xc2445547d18fa2) (w 0x1b5a4dec85f105a 0x1cb439549bf936e 0x189e31386529383 0x2322329c9070d7d)))) (q (q (q (w 0x1afe41888630612 0x197415b861d0ce9 0x19763f281ec8c3b 0x1ed23f2c69f0759) (w 0x21724e1c7c30af2 0x271e43589c58af2 0x188e0f086230cc1 0xe4a330c0d10959)) (q (w 0x15b42cb49c99306 0x8de11b85569397 0x4a4e6c5d30b71 0x13d42a949cf80b6) (w 0x1ac639a86b093a3 0x1b044e9c72d0d95 0x229c29588a293ab 0x27662b6859c93af))) (q (q (w 0x276e0fa852d0a35 0x277640c852b1039 0x108c20f8059012d 0x13bc1fd841e93bf) (w 0x278e4da817893c3 0x27824f2c7ab1022 0xfc425449e18876 0x1f0c2ba87c093cf)) (q (w 0x1efc2bf87b493d3 0x1ed42be87c093d7 0xd1c1a287a493db 0x213c1a2879a93df) (w 0x1e841a2885493e3 0x1e1c1aa882293e7 0x1e741aa88e893eb 0x27e648a817893ef)))))) (q (q (q (q (q (w 0x228a4fdc7cd0025 0x4a4fec8890afe 0x15ac2aa47e18fc2 0x16622aac3e50462) (w 0x15dc47149ff8a6a 0x49c3cd4a018af6 0x1092501c84f0f7e 0x15d440d4a0587f2)) (q (w 0x155c27d4a07903a 0x12fc4574a0980ba 0x155a505c7971196 0x108a506c25704c6) (w 0x1c7c3854a0f877e 0x1c1a508c6870e17 0x28563488a138e6a 0x15742cc4a178b52))) (q (q (w 0x286e4c483909433 0x2876384872d0cf5 0x10924c0c9810e0d 0x18943974a1f877a) (w 0x108a312c71d0bfa 0x259c197471d884e 0x288e39286129443 0x28960f080050cae)) (q (w 0x179a513c51f0bc9 0x170c3e34a298b8a 0x1c2639687089457 0x179a516ca130e31) (w 0x1c1c3158a2f8e32 0x28c613e859c8e0f 0x21a2519c6910725 0x1f2251ac8e70612)))) (q (q (q (w 0x184c0024a2b9456 0xbc21146138c2a 0x28de2e185aa8c2b 0x28e617c892f0bd1) (w 0x28ee18383090ef9 0x202a51ec9670661 0x209251fc8070612 0x18a43464a41860e)) (q (w 0x1a3618685e68c53 0x1ca227cc1d909f1 0x1742ad4a439262 0xfbc2124a4580b6) (w 0x15c02c855a948f 0x292e18483949493 0x16a2526c5610aa5 0xcfc3054a4f8b82))) (q (q (w 0x15843034a518b82 0x295618487b094a7 0x12a252bc2af0b59 0x26a417b4a59899e) (w 0x1834172860694b7 0x297e157832e94bb 0x167a530c55d0b2d 0x1c9435b4a6384fa)) (q (w 0x29962e085e68d6f 0x27ea533c5c31135 0x12ca048c091012a 0x23dc40e4a6987de) (w 0x29b6186886e94d7 0x1222537c3831015 0x117c2594a71878a 0x29d61dd842494e7))))) (q (q (q (q (w 0x108253bc4c9095d 0x13242544a7980aa 0x29f61a6878c94f7 0x12224d2c9a50bc9) (w 0x1082016c02d0062 0x29bc3d84a7f812a 0x2a0e1fd84ac9503 0x165c2ce82230a69)) (q (w 0x2a1e12d836c950b 0x13ba544c3bd0911 0x15745184a8b8366 0x2a3e0a789fa951b) (w 0x17fa548c441083d 0x1a7a315c62b0e52 0x1a7e1d680051446 0x288e15582ad1449))) (q (q (w 0x181630282e50bbd 0x1d8a0f1c1e30025 0x138a549c807060e 0x10dc27349c99392) (w 0x2a5e1f484ae952b 0xfbc20f4a99899e 0x187630e81e09537 0x11f254ec3350c11)) (q (w 0x24b42714a9f9366 0x12d4551c1751543 0x2a0c2594aa5824a 0x2a9e07881749507) (w 0x5da554c72d0c99 0x6641978aab9326 0xf6c34f4aad868e 0x2abe27a85b687b7)))) (q (q (q (w 0x181a558c9930661 0x26ec0bc4ab384c6 0xd541c84ab585ee 0x2ae64d38390956f) (w 0x18ae24e862b0d91 0xfa55dc2a10b31 0x14ac2cf403f804a 0x11fc4df84e6957b)) (q (w 0x1b2e55486ca957f 0x2aa609c84a11216 0x2b0613e851f0b3d 0x2b0e18b83950bd2) (w 0x139a562c4050b2d 0x2b260bb8ac7925a 0x5d2565c075085e 0x6343af4acd824e))) (q (q (w 0xeec2444acf8e6e 0x2b4e25c84a095a3 0x277e211802913bd 0x138a53cc05d14f1) (w 0x1aba4c7c49f131e 0x141f086210d1e 0x2b5e2b3855095ab 0x26b43624ad987ca)) (q (w 0x26ec17b49ad85ee 0x138a56ec17515b7 0x5e2361c6c31242 0x5d2490c47d1366) (w 0x26d40ba4adf958e 0x10a427349b581fa 0x2b8e0c8878695c3 0x12fc19f816d0f0d))))))) (q (q (q (q (q (q (w 0x1e1a572c5f90bf6 0x12e425d882306ba 0x1aa635483ac95cf 0x17fa574c0310a31) (w 0x25ec4054aeb9312 0x2bbe4bc85f895db 0x2bc640583471011 0x2bce3d5897b06fa)) (q (w 0x1b1257ac57f1031 0x8ec4ad46c58dbe 0x2bde2bf880e8477 0x2be6162800d0479) (w 0x2ada57dc37d0f55 0x1a0257ec6e10d36 0x109c20f46818d3a 0xac20f4aff875e))) (q (q (w 0xd1c4054b018842 0xde41b98af09607 0x2c161a6832e95e3 0x8f2583c4411601) (w 0x2243d5433d867a 0xf1a585c73f1613 0x5da586c41f1602 0x23fa587c4e5125a)) (q (w 0x8ec11e4b118ac6 0x16c19e4b1380ae 0x7dc11d8af8867b 0x14bc28b85190062) (w 0x156c17081ed0bbe 0x2c4427a85b70b7e 0x1f341fe85670ad6 0x1cfc0cd87aa95f3)))) (q (q (q (w 0x2c5e07e8174962b 0x1c4a58cc483083d 0xeb42e786a70daa 0x1b6c4d8847c9637) (w 0x17542b581ec963b 0x3411e855a963f 0x2c8623383fd0ad6 0x2c8e29781f70a31)) (q (w 0x10dc0c480b30e7d 0x1cb436c84e109c6 0x2c9625c85f90e56 0x204c23289cf095d) (w 0x7e410d8217164a 0x100c20385190ab6 0x208c29783fd080a 0x1f342e085d3163e))) (q (q (w 0x2c4427a8af90aba 0x273e2bc880e8437 0x119c1fe84031332 0x13d410d85b901ae) (w 0x207424d8af91622 0x156c19e84ae964b 0x13d41fe84050ad6 0x2c942dc8813067b)) (q (w 0x207458884f50436 0x1bc4f2421b8f9a 0xebc0c4842101fa 0x201c27783c30f56) (w 0x100c004837d0a2e 0x14bc59183fd080a 0x1f3458f84671642 0x204424d8b1109ea))))) (q (q (q (q (w 0x119a58fcaf90916 0x2c7c590c5b901ae 0x122c58884f50936 0x86e57c821b102a) (w 0x12bc02d833b0479 0xff4202856b0ab6 0x13d43e6821b1026 0x1a8c1d6421b9622)) (q (w 0x2c7e58484208d47 0x2c8e28c80310785 0xefc28e4b258a2e 0x145c49f851c964f) (w 0x16e42e08ae4927f 0x35406b80cb1046 0x119c2b38405080e 0x2c4427a8af90aba))) (q (q (w 0x120c57c4ae58936 0x1cb436084789653 0x113c572872b8e56 0x2ca440883af15f2) (w 0x86c58884f5127e 0x4c29b8ae895cb 0x12bc2ef805b03d2 0x159c20285b90ab6)) (q (w 0x204c232833d07fa 0x1f3410d893f15ca 0x158c58884f515f2 0xc340e387628437) (w 0x2bca19ec807147e 0xcb41998ae58272 0x2be62e9860695d3 0x2bb2588c48f0ec5)))) (q (q (q (w 0x1cfc594c19b0362 0x2cb60d8873e9657 0x10ec597c3e51619 0x2cce1be88089663) (w 0x128253dc3e914f5 0x26fc2704b358272 0x41c24c4b3788fe 0x1a9c1d64b398912)) (q (w 0x2cee1f484a88d4f 0x16dc2df82e10bbd 0x2cfe1f48a58967b 0x13845a0c9230bc5) (w 0x183430484b50b82 0x2c4c2ea85ba9687 0x1674298825503da 0x155c2108b010b2e))) (q (q (w 0x1672589c3e5087a 0x6bc5764b458896 0x2c4c57b4b47832e 0x23fc40c821b0f9a) (w 0x6740d88b0a9627 0x86c21e8a849617 0x206457b8b1311fe 0x2d261c9880a9627)) (q (w 0x66c40582a50e7d 0x2ba44044b4b833a 0x2ba615482290672 0x12ca5a6c6df0d9d) (w 0x2bec404415782ae 0x1b2648386c895f7 0x2bea483c0fd05ed 0xcba57dc129025e)))))) (q (q (q (q (q (w 0x24ce09c84e31266 0x108257ecafd09c5 0x24641c84b4f9616 0x181c4114b518bd2) (w 0x2d5625a84b916a7 0x2d425abc0fd100d 0x2d664058a3f0352 0x8f25adc4d50c0d)) (q (w 0x2c925aec33704ae 0x2cf45afc48b0bd6 0x16dc1fd83e50c1a 0x16fc2a8805f16ba) (w 0x86c58989d109ea 0x147c2f14b618f9a 0x2d964108b2516c7 0x1b3c2fe8ae515a5))) (q (q (w 0x1a2c39a86df0e52 0xce457488090d06 0x17f2341c8230972 0x183434146cf9486) (w 0x20541f483fb1026 0xf5c2db85c116c2 0x16fc2a8805f16ba 0x86c58989d109ea)) (q (w 0x14ac2cb46838f9a 0x1f3603a81768e6b 0x127c572cafb0f0d 0x13de0ec84f695d3) (w 0x802164c1d70591 0x76427d420183a6 0x8f60ea823c89f7 0x80a11fc1d5047d)))) (q (q (q (w 0x75c165420383a6 0xb1e0eb82c68597 0x23ea162c1d70589 0x75c4b248fd91fa) (w 0x29ae1c38a6a92cb 0x2d72046c08d0121 0x734117409183ae 0x149e27f8526845f)) (q (w 0x173a294c4ff0a51 0xe8c1ef45cf8a06 0xf861d183e087bf 0x17322e8c5030ba1) (w 0x73c15b45cd8a06 0xad60e782b4856f 0x157a159c1cf0565 0xe9422e455f8a02))) (q (q (w 0x116e1d2845a88bb 0xee20f9c1cb03e5 0x74427943b98742 0x25760e7895c89e7) (w 0x282256ac3a315a9 0xe8c1ed4a0983b2 0x187e30f800487b7 0x12310c6210009)) (q (w 0x186400246178c2e 0x1630d80048c33 0x78230dc65703c1 0x196c0f046578cb2) (w 0x78632f81e08cb3 0xeb210ac6670429 0x1a941d6465b8d42 0xf5635683d4875b))))) (q (q (q (q (w 0x160232fc6ff0b01 0x1c0c2c046678dfa 0x191e39686468b03 0x85231ec71f0c79) (w 0x1c1431842158e3e 0x18fe36f863e8c63 0x18ca324c6df0c91 0x1a7432046338d3a)) (q (w 0x1a7639286e28c83 0x1b92331c7250cc5 0x1c9c30b46a18e4e 0x195e39386568c2f) (w 0x1b9a32dc7270cb5 0x1c5c37846a58e2e 0x186638b86188d5b 0x1a8a32cc7170cb1))) (q (q (w 0x1c0400246a38e2e 0xeb638083ac800b 0x187a35dc6d50d75 0x1b54353461f8daa) (w 0x19b6347866c8d4f 0x4a310c68f0c41 0x79400941d383a6 0x7660ec801283cb)) (q (w 0x4a0eac1d50025 0x1f7400941d783ae 0x1b563d480128d1f 0x4a36fc7f10025) (w 0x1fe400946e38ffa 0x1b9e3c280128dcb 0x4a378c8010025 0x2c0f640138fea)))) (q (q (q (w 0x3e00781ec8017 0x13ca008c01103d9 0x28220f6c4fd074e 0x66c56544f380b6) (w 0x20645988af68dfb 0x12d426b8ae88dff 0x108402b89fa8e03 0x203c1f285571602)) (q (w 0x206447f857f088e 0x1c0e10d868308c6 0x2a12382c3af083d 0x1c0c37f47178916) (w 0x7ac0ff82c48dff 0x119c1e0823d0a3a 0x1c0e06b81d70672 0x1c8c03a8afb1285))) (q (q (w 0x178c39f87ab0f0e 0x147c0e281b5037a 0x6244078b25092e 0x24ec405471f9042) (w 0xcf413e839d0bca 0x24fc28f81ff0b3a 0x120c0ea85170a3a 0x2d7c410871f08c6)) (q (w 0x62438185b90b82 0xf941fc805f09de 0x27441f4881307f6 0x86c27a85510d06) (w 0xf0423341ff8dfe 0x2c1237fc0d703ae 0x4244034703825e 0x3c00581d68e3f)))))))) (q (q (q (q (q (q (q (w 0x1c9e20184ee8e4b 0x206a396c3450721 0x20640ff87858af6 0x1f76202859c8f53) (w 0x178a3f8c56d16b5 0x1fe639787f5922e 0x2a123fec3170729 0x1a6c1c948018ada)) (q (w 0x250e1c087aa9277 0x28263d58381100d 0x206c565c57b1031 0x2bde30f867695d3) (w 0x11f2582c347065d 0xcba589c5e71372 0x2d7e1a28b5d824e 0x2c5a5b0c3e31619))) (q (q (w 0x2bec2504b678252 0x2dae1b9880696d3 0x206a5b6c1770f55 0x3dc3104b6f8afa) (w 0x188a5b8c17901f6 0x26542504b7386a6 0xd3425f812f0bfe 0x1c7e38f87aa96eb)) (q (w 0x27ea5bbc53d0bfd 0x2bac1c94b79877e 0x2df6068846696f7 0x135c22481bf09dd) (w 0x17fc325817696ff 0x202c1aa85fe8c97 0x20244c683710e52 0x12fc57d8b750942)))) (q (q (q (w 0x2e060ff8a0696eb 0x2aa432689c116ed 0xd3439f818d02ea 0x135c2ce8787054a) (w 0x3f409c84b5080a 0x71c403880909de 0x2dde223837306e2 0x63c27784d70f0d)) (q (w 0xcc25c1c4470312 0x202409c83471556 0x279407e880706f2 0x107c03783af0a8e) (w 0xf5c1ec880f0842 0x17a2555c7ab1022 0x147c5c2c3951232 0x2e1e2ce859704fa))) (q (q (w 0x2dd427781bd0f0d 0x25725bac55d080a 0xcc419780f70456 0x1a44480893102ea) (w 0x202409c83470726 0x28fc184831106f2 0x16745c3827d062a 0x202c5c18aab16ea)) (q (w 0x168c40b87ab16ee 0x2582555c811088e 0x147c13e85e91232 0x13bc2028ac50b3a) (w 0x6d44058809147e 0x2aac1bb837d0702 0x7fc40d8821092e 0x10844074aab888e))))) (q (q (q (q (w 0x2a4c4fc857d00de 0x242a5bac76301e2 0xde440483471212 0x24263b180f116ea) (w 0x10845bbc57d101d 0x202c48487ab0302 0x9f42778189073a 0x165c2cf8ac507fa)) (q (w 0x2044555852b0922 0x111c3d481ff1036 0x27841ce859c9213 0x203c4cc83bb07fa) (w 0x2e1a555c4470afa 0xeec1fe89e10312 0xc5c2be880f1332 0x20843b18aab1016))) (q (q (w 0x206c484848b091a 0x2e0422387a903fe 0x4400589fa9213 0x113c2dd4aab801e) (w 0x281a5c4c2a91707 0xde41b64b8b888e 0x167419e85d704b6 0x15b45c38b5b0c1a)) (q (w 0x6f40e3880b140e 0x125c5c584ef0312 0x208c26a81ff1042 0x15b45034b8d9212) (w 0x2e345c8caf9171f 0x242441184d503fe 0x2e4e0ff8b8a971b 0x26641fe839b0c19)))) (q (q (q (w 0x2e5626a84ef16ee 0xe425cbc06f02ed 0xcfc28f891b9236 0x2d6c30685970b82) (w 0x202c18b8b810ada 0x12340c48763172a 0x206c4108b9309de 0x208c26a87a903fe)) (q (w 0x2e342458b8d1212 0x2e062958ac49213 0x167c2ae827d16f5 0x2d5a5bdc52b0b2e) (w 0x2dda5abc97b06e6 0x125c22f84a907c6 0x13bc0ff881b038e 0x15404b4b778992))) (q (q (w 0xf8c2108b01095e 0x2e3640d857d101e 0x1834296825b054d 0x2e562b685970b3a) (w 0x125c0da81c51719 0x2e4c26484ef03fe 0x281a5c6c9091026 0x202c0c48821170e)) (q (w 0x1d8c254831707fa 0x202c5c6848d08be 0x13240ff84ef16ee 0x2e4c41089091026) (w 0xd1c0a5880896ef 0x2ade55b83910f0e 0x167a5c6c3e30841 0x13bc503852b073a)))))) (q (q (q (q (q (w 0x12b25c9c4c91716 0x24da5ccc125089e 0x17fc2fd822b08e2 0x20241d883470662) (w 0xc4c1bc841f101e 0x11ec55b83af061e 0x1a144e089b10d22 0x2a9c326864f1202)) (q (w 0x1f2c406881701e2 0x12a4257844f024a 0xc4e1bc8808861f 0x5f43d5830f16e9) (w 0x9f42ae83fd095e 0x281c295859f0b2e 0x13bc0c484910ec6 0x13245c9880b1716))) (q (q (w 0x20445c8881b1046 0x204c2648b770916 0x5f63d481ff1212 0xf6a0ffc3c10911) (w 0x2bec24f430f88b2 0x1ea60798b1288f7 0x242618f83251555 0x2a9c49bc6cb093d)) (q (w 0x71c3d587630252 0x1c7a589c189036e 0x1c0c20b82af02f6 0x1954314898d0942) (w 0x4bc2fe87330e52 0x3ac2e18809069a 0x1c0c2d2849e8e3f 0xabc56e4b758bfa)))) (q (q (q (w 0xcf440480ef16ef 0xdcc1b88763100e 0xcf60c481c712f6 0x182a5c5c1750f55) (w 0xabc4d64b9186ba 0x1ea618687a8935b 0x12fc1aa86250bcd 0x64c49046258b86)) (q (w 0x2e6e2b08b6e9727 0x179a5cec41508f1 0x1a6c38c839114a2 0x1be2528c6c7136e) (w 0xcf25cfc55f0d4e 0x6dc3c387ab0252 0x1bbc29441b78382 0x169a5d0c657067b))) (q (q (w 0x27ea285c4790a16 0x129e2538a791602 0x2e8e17b85a50bcd 0x1c7a4e7c9cf1039) (w 0x54c547471f897e 0xc4e1898a92951f 0x2dd25d2c125162d 0x127a5bac4bf025e)) (q (w 0x2d4a5d3c129097e 0x18325a9c5c10b86 0xb942ed4ba985ca 0x2eb62bc881c9757) (w 0x245c2f1851f0b2d 0x2eb43808baf8d9a 0x1c0620084050b86 0x19541be817b0f55))))) (q (q (q (q (w 0x122439180eb0e3e 0x147c28784170bc6 0x2ebc2cb85510942 0x206440e881b15f6) (w 0x20442bf85790afa 0x1e1c380844f08aa 0x10141fd84d70802 0x2eb2380c5c3096a)) (q (w 0x203c38084ef088e 0x1a9a380c17d103e 0x7b424e86e9097a 0x11e42d384150762) (w 0x178c38c89b71426 0x165c542851f0a0a 0x170c29c8563175e 0x1c04410471f88aa))) (q (q (w 0x2bee5d7849c8e03 0x2eae3038bab0c19 0x1c9e5d584d50e4d 0x1c0441184d502fa) (w 0xfec2a847019026 0x112c59683929763 0x2cb62cc859704fa 0x2bea5d9c4270b2d)) (q (w 0x24e257dc3d707f2 0x112c34c873f0dba 0x165c2138597165a 0xdac4058aab0a5a) (w 0x18342eb833f06ce 0x1e1c25a856d16aa 0x6a44e449398976 0x2aac1b0880b165b)))) (q (q (q (w 0x1e1c296827d04b6 0x136c19f85970b3a 0x15b430386090802 0x12d4573860c96ab) (w 0x14b42eb8aaa95cf 0x8cc542859714a6 0x15442a983f907f6 0x103c27042338436)) (q (w 0x274c4d886d908f2 0x26fc23c4bb58d9a 0x1274206841509c2 0x84c2944bb5976a) (w 0x20241578806976f 0x11545da4bb98702 0x2ef61c8880a9777 0xd9c5dfc4db0c19))) (q (q (w 0x6440ce87871016 0x2f0e1eb849c9783 0x1a0c27a844f0aa2 0x167412d860c978b) (w 0xfb41fc83fb047a 0x86c11985530aa2 0x206440e881b09ea 0x203c2bf85790afa)) (q (w 0x2f1e5cd88228467 0xd845ac810705f9 0x41e19f82e305ba 0x17042068baf16d1) (w 0x165c28f86091686 0xbf4083849285fb 0x95428f852d1556 0x155c2ce85970a22))))))) (q (q (q (q (q (q (w 0xfec20087870aa2 0x206c5d5849909b6 0x2f1c2bf857d1032 0x208c41088150b46) (w 0x8ce119881e820f 0x273c411880f020e 0x2e6c5d541079026 0x12d411985a305fb)) (q (w 0x208c40789cf020e 0x8ce0d78762820f 0x202a288c1af0721 0x9442af49cf96ae) (w 0x157a5a1c5f90bfa 0x113c24f4b598dee 0x1374205810696d3 0x196c19e41078936))) (q (q (w 0x178c2f384530426 0x1cbc4c68917093a 0x114c24e433d8e52 0x157437b8baf0d46) (w 0x10a419e85f91686 0x15f42bf8427081a 0x1bec5a1433d8b86 0x94410982d50c46)) (q (w 0x17e42fe85e30bce 0x1b6436d89c1122e 0x170c19e821389c2 0x1f2c4068817020e) (w 0x15f42bc881d1042 0xb562b08baa820f 0xbf4411433d9036 0x207408384b50972)))) (q (q (q (w 0x167a083c5a30af2 0x86c40f42fd854a 0x8c0554b9b96de 0x62428e873f0052) (w 0x138427183c1085e 0xffc1fc86d913f6 0x2f142a889d307da 0x118c2bf881909ea)) (q (w 0x41c40f8b9b0d06 0x13d459e402396de 0x113c341881e9737 0x8c4088b6f176a) (w 0x13d42a84023820e 0x2ed60fb851a975f 0x207440f89391031 0x12e441181070af2))) (q (q (w 0x16e2011c57f0046 0x2fc22e41078bae 0x2bca5e2c47908fe 0xe2c405839f1696) (w 0x2f1e0a084ae8717 0x15845e4c3e9175d 0x5241fa84ae9797 0x15f410d881a979b)) (q (w 0x2f262be881b1792 0x12d45e7c2d51045 0x178c5db85e697a3 0xe5417682b2976f) (w 0x9f4152880b068e 0x2c0c1594bd385a2 0x2c0e16882ed16ae 0x2c0c4e78ab70959))))) (q (q (q (q (w 0x11e423f844f08ae 0x2c0e25a840f09be 0x6741578b6b1015 0x5040a587ab1012) (w 0x169c273844f095a 0x16a42fd8b0316d7 0x26dc50989c10dba 0x1c6438d87210d36)) (q (w 0x19dc0f68bb70e46 0x196c35386ef0dd2 0x160c25a880d102e 0x157426287870b86) (w 0x15242584b038afa 0xd1c4048b650296 0x245c2fd8b571016 0x204436c86db1382))) (q (q (w 0x6744e74b658aba 0x139c25681410f56 0x11fc227881116ca 0xe2a4e7c81108f2) (w 0x179c19f818905fe 0x1b6c38c85fb09ce 0x1b044d889b71382 0x2c0c21483b1139e)) (q (w 0x204425a840b0aba 0x1e1c410881f0b86 0x204c5e48bd1098a 0x15fc40c857d1036) (w 0x2f4c2d4438b8046 0x1c6434d8a130726 0x178c0f6880b0e46 0x115c3748677054a)))) (q (q (q (w 0x1a9c39f851f04fa 0x165c2ce847908fe 0x103c214842f09be 0x15f44068817084e) (w 0x2dac2d444df8b86 0x1c643908a130dba 0x1bbc3748bb703da 0x203440b865b0d4e)) (q (w 0x1e1c2e1857d0b06 0x11e42278b3a939f 0x12d426f89cf0762 0x1314410881f1022) (w 0x206c4098bc917a2 0x8c2bf88190afa 0x1bbc5db44df8716 0xdf411e46ef8cb6))) (q (q (w 0x169c278855304aa 0x12b4257844f07ea 0x139c5a587ab0282 0x147c2cb8599084e) (w 0x1c2436d87190bc6 0x137c36089b1136e 0x13142e187870716 0x20845e4881f17a2)) (q (w 0x206c2bf8819096a 0xe2e01188130afa 0x208c2b08bcb1755 0x15f440d838b0982) (w 0x8c409857f1032 0x1b4c263438b896a 0xe2c5d644c78d46 0x169c062845a8717)))))) (q (q (q (q (q (w 0x117c34140c58b52 0x158c1f4855089bf 0x113c2d384f10da7 0x273e38c8a131676) (w 0x95439f844b0b35 0x52c3d5823d0dfa 0x12bc02d81250282 0x147c2b183e90aae)) (q (w 0x170c3c389cf0bc6 0x137c40f84b5098a 0x15e440e857d1036 0x137c16a88231026) (w 0x15e42be881d1036 0x12d401188131042 0x5244fd42d58716 0xe2e25484af08c2))) (q (q (w 0x15e42be833d1039 0x1c6c4e08b42867b 0x170c35186ef0dee 0x2edc35686f6939f) (w 0x270438c86ad9686 0x114423c86c1136e 0x15fc2078429139e 0x170c10985c30afa)) (q (w 0x206c5e784518afa 0x1f2c40688170afa 0x20442d1881d1042 0x208a4e7c2d50af2) (w 0x205c2288b03899e 0x204c41087cb101a 0xb542bc88110046 0x2f2440c4451939e)))) (q (q (q (w 0x204c228881f0afe 0x86c5d744518046 0x2d2c4a18a3e8437 0x250e28f859f05fa) (w 0x1b6c4e089170d59 0x179a356c5c30db2 0x16724a1c5e31286 0x17e4579855d1696)) (q (w 0x250c38d89c10bfa 0x10bc39f86ad09c6 0x170c40e84270852 0x1f2c40b85c30426) (w 0x15f440d84df103e 0xcf2109c8130afe 0x137c1098823099e 0x204c410857d1036))) (q (q (w 0xcf630085968427 0x114416a85790425 0x25e427140238046 0x138a16ac5fd0427) (w 0x137e1c884519306 0x1ab635386f91685 0x61a4a1c66503e5 0x1cfc08181410106)) (q (w 0x6a40d887630f0e 0x202c3d58189168e 0x2c74271408392f6 0x273e1a28b2c8207) (w 0x5d258ec3fb175d 0xaa417b4b2d930e 0x41408089fa96cb 0x12bc06a846896d7))))) (q (q (q (q (w 0x13241f48a7b176f 0x205c223871e9793 0x20544098821101a 0x111c277471f8046) (w 0xabc09c8a089797 0x16ec09289aa9413 0x145c40c4bcf895a 0x20445e4871e97a3)) (q (w 0x2dbc0118815103e 0x8c40a817d1046 0x954036471f975a 0x154427981610152) (w 0x12bc20485570b3a 0x2f2c22383e90ac6 0x8c40a8bad00db 0x8c40a84c916de))) (q (q (w 0x206c2b18b868153 0x12343b1857d062e 0x1c7c5e5818909da 0x2eb44108023102a) (w 0x13ac38041619016 0x8c40a840b09e7 0x20540be80a902c2 0x1b45b740a98046)) (q (w 0x204a036c023102a 0x207c5e5806d036e 0x8c40a80a91042 0x1b426484f280db) (w 0x2eb401188150816 0x2a60f685a680db 0x8c40a817d00d9 0x5862018baa80db)))) (q (q (q (w 0x1c9a0dbc9d308f5 0x8c40a806d09aa 0x2eac2b38b8e88f7 0x15b45d5406d80da) (w 0x11ec275806c89e7 0x20540be8023102a 0x2f1c3c340238046 0x2c942cb84c50a92)) (q (w 0xd1c57a852b16f6 0x2bb401184770816 0x1b74272406d8f56 0xcbc3c3868b098a) (w 0xabc54b81250282 0x109c5798381100e 0x207c41187ab00da 0x2eb440a87ab1666))) (q (q (w 0x20c5478a9680db 0x1b640a806d0f56 0xe4c2ff827d1431 0x1b8436c869b1382) (w 0x20e5bd842709ca 0x14ac4bd880b15e6 0x2eb423dc02315ea 0x6a4268878689d7)) (q (w 0x12d4275897b1016 0x10142a847019046 0x2054380806c8e3f 0x1c060a08a9680db) (w 0x20a393c5c10bdd 0x14ac3808787098a 0x19a411747019046 0x1c0457a4a198cb2))))))))) (q (q (q (q (q (q (q (q (w 0x1eac4bd880b15e6 0x1c065d680231046 0x8c3808b471621 0x20e29580828e03) (w 0x1c0425a84eb1045 0x13ae40a806d1022 0x25ec40581af1621 0x8c036881109d6)) (q (w 0xfe4257406d902a 0x176412d836d0282 0x14ac30685970b32 0x2eb41be856114a6) (w 0x2bd401187ab12f6 0x204c03684cf1026 0xcbc5cc85ac80db 0xe044048807055e))) (q (q (w 0x13ae3d58af306fa 0x1c0627289790bfd 0x802036c06d16dd 0x15b430349798062) (w 0x2a5e1be8bb8951f 0x25e628c89790a2d 0xf0a576c4830785 0x146401889fb08c2)) (q (w 0xfe42cb4b118a2e 0xfd4588854916f7 0x2c4629584ad095e 0x2e3e2b1844b0b2d) (w 0x2c4409286fd0e7e 0x15e440c881d0a56 0x2054011840b0afe 0x2e662b185509623)))) (q (q (q (w 0x1b64098b1100d9 0x2b12588c05b0479 0x2ee62958ac58802 0xcec5884bc78046) (w 0x2c465e38af48677 0xcc25e3c5630b2d 0x2c445d64bd3824e 0x2edc254406d80da)) (q (w 0x15a4506860c9623 0x2f562b3860c976f 0x2aec370893b1015 0x96c2138aab09ce) (w 0x17645e0833f04fa 0x14ac30685990b2e 0x156a55dc56114a6 0xcee2578bb70676))) (q (q (w 0x12b25ebc3470721 0xd1c1c94bd9828a 0x176418d85ee97b7 0x1b60368b6e8637) (w 0x182a56bc3e915ad 0x2f7e2ec8bdd86b2 0x2f8640588f717b5 0x1b42458bc916dd)) (q (w 0x181a036c0231026 0x2a5c2d585c10ace 0x2f961b5860c97c7 0x17645554be78ad2) (w 0x8ce119880a97d3 0x27762bf857913b9 0x2fae1b4836b1555 0x15e440e807508f5))))) (q (q (q (q (w 0x20442478763035a 0x207c03684b91776 0x11434f447b8046 0x106c0518035079a) (w 0x114c22c847b014a 0x203440b8ad3093a 0x123c3b181ad0f96 0x8c40f8bbb1022)) (q (w 0x263435886e10c66 0x1b425c84e10dae 0xc3e229830e808b 0xf6a23dc3f90aa1) (w 0x169c2d685c90182 0x13c423d43db861e 0xdc187849f07b6 0x11420b80a5006a))) (q (q (w 0x6b4319898d1426 0x138439f86e10dae 0x1664213844b04fa 0x15f440d85630b2e) (w 0x207429587cb102e 0x204424787630af2 0x207c03684b91776 0x4245c540358046)) (q (w 0xd1c4e4403781d6 0x12ec5f38786808b 0x277401140a5896a 0x25b42008aba8213) (w 0x4240118579103a 0x2072187c0351046 0xe542bc827d0b32 0x20721edc6e10d36)))) (q (q (q (w 0x18ce213842d12da 0x2a4c5a383db09cd 0x8c24785670ec6 0x4ec34f43db8c66) (w 0x128c05d80ff0762 0x1b145a6847d08f2 0x13c425b85ad0e1a 0x204459284551776)) (q (w 0x202c403880907b6 0x25ec1c08a9706fa 0x203440b830f0f56 0x207c036840b0f96) (w 0x2dbc08480351046 0x1c343628b9c81ff 0x2c9422a84f10b5a 0x2a5c40583db1022))) (q (q (w 0xc3c3d5897b0702 0x102c07f83d91036 0xd4411881f00da 0xd657a88150212) (w 0x2eb4036c447178d 0xd65b78109006a 0x13d459284830d05 0x109c2ce40ff923e)) (q (w 0x42627184e11696 0x16fa09dca1b0bf9 0x133c57c430f88ca 0xf6e1a3808286fb) (w 0x12a2319c0ef02e9 0x117c50dc40507fa 0x2a5e25a85fe9527 0x277420580ff15e9)))))) (q (q (q (q (q (w 0x8e01a802316de 0x298201aca9306f9 0x1ca427085f9084e 0x8ca07fc4b90dae) (w 0x8ce55589090642 0x1822484c4010b39 0x15b457c49dd8ade 0x2a4e59085b694c3)) (q (w 0x8f2382c3d70e09 0x2e6447f4abb80ae 0x2bd61f2899909f2 0x2022590c34d16e9) (w 0x2d2e1b8897b12a6 0x23dc5f083130729 0x255c0378b4b1016 0xeec0d6869b0caa))) (q (q (w 0x207447f873f0dc2 0x109c21e843f09c2 0x203c247876315ea 0x1c1424e43138046) (w 0x1c164db898d08f2 0x15ac02b83710479 0x2c2c2a8855b1016 0x2c3420f84210a1e)) (q (w 0x1c1436b84e307ca 0x23de4088455101e 0x2ec5b7c04f15a9 0x11f424e849f003e) (w 0x26dc4c68b7588f2 0x2e2e21384e10dae 0xc4c408845511ee 0x14e440f80230f96)))) (q (q (q (w 0x10945cb84ea8627 0x13c432a86291426 0x1b8436b8483024a 0x138449e84af0aa2) (w 0x109c2008403168e 0x207c2478af50ec6 0x13ae011880f07de 0x143c47bc71f1621)) (q (w 0x2e761f78b0d083e 0x2e745d6c4011621 0xc4c40983ef09d6 0xc4e4118023101e) (w 0x15ec503852b1031 0x13445714b9d9036 0x20541898b9c95c7 0x2f84599890c8627))) (q (q (w 0xa40378b4b0aae 0x6b434d8655084a 0x1cfc37083bb0a36 0x10fc270881d11fe) (w 0x1d8c2138403087a 0x203c24783e515ea 0x2f1c40e490d8046 0xc9c3934b33886e)) (q (w 0x2c2c2c3880b0bf2 0xf945c78421103a 0x2ccc39f8b470ec6 0x1b5c39484e309c2) (w 0x2e2c22a880f0e0a 0x1f2c486881108aa 0x1c9e29c881f0046 0x12cc092818316d9))))) (q (q (q (q (w 0x19544db8479089e 0x1bc27186e10dae 0x25ec5718b108307 0xebc0c18b0b1016) (w 0x8c407841f0842 0x13ac5d681839022 0x203c393881307de 0xeec28b44eb8046)) (q (w 0x8642b882328e4f 0x170421385ef0b2e 0x1b6c07f84e309c2 0x115423c89b1136e) (w 0xff40c142199046 0xebc10c88130b2e 0x1c9c408881f0a32 0x13ec28b8023101e))) (q (q (w 0x281c40d857b1032 0x281c21e882309d6 0x8c407831309d6 0x181a10cc823102a) (w 0x2bd42b382338802 0x8c40785eb173a 0x2bd440743138432 0x272c50344eb8046)) (q (w 0x8f2275c4eb121b 0x18342ab8057066a 0x281c1dd8957176e 0x10f41fc840311fe) (w 0x203c18984eb0802 0x2aea189c2190046 0x155c2108a0d153a 0x13ae2b383e50c12)))) (q (q (q (w 0x14bc24f8beb15c9 0x182c36b88ff131a 0x109c20084e114a6 0x13ae2f58b9d09d6) (w 0x159c1f28bc1163d 0x13844868b330e7e 0x13ac38286d709c6 0x2a7629c8ad4921b)) (q (w 0x206c27d857b17a1 0x7c02780bb153a 0x11f424e849f075e 0x1b5c4db898d08f2) (w 0x13ac486842709c2 0x1f2c189881108aa 0x207c40a8023101e 0x2345b643138432))) (q (q (w 0x19544ab84eb80de 0x118424184e30dc2 0x1d8c2548125168e 0x123c26783e31342) (w 0x2c42486c023101e 0x2b8e2678a9d87c6 0x203c1898813121a 0x86610c88150046)) (q (w 0x8f2189c0bb15a9 0x195c337490d84b2 0x2044fd46578512 0xb4c2e84081810e) (w 0x1ba40f685a70b5a 0x19be1d686a70e22 0x11e423e801f0625 0x5e43d54313809e))))))) (q (q (q (q (q (q (w 0x2b961f788f68e23 0x12ba58fc12509d5 0xf944cc4b3389a2 0x2db6011880f1697) (w 0x11f423c801f0771 0x8645b684929717 0x202409c817a971f 0x1b1c5ab83710caa)) (q (w 0x22423c880b0f56 0x10841d7806f1616 0x16142fc4089883e 0x1c425d6c5c30bc6) (w 0x61603780eb030a 0x2dd2388c5671755 0x1c444114b7588aa 0x1b6c4e08917175a))) (q (q (w 0x208420084e10db2 0x2e3c213881d103e 0x2e3e47f8219102a 0x2a1207fcb6301fd) (w 0x10f457a4b638ac2 0x10825ddc023101e 0xfcc2ad805780ae 0x3fe38c80fe9783)) (q (w 0x3fc4db8a130a15 0x2a2285c4550b86 0x3fc3338a130d42 0x11542c185c30a16) (w 0x25ec1c08a3e8153 0x147c08485e90f56 0x1c144b686d70e32 0xc4c24e40ff8ac2)))) (q (q (q (w 0x2ca44db898d131e 0x1114270873f0dae 0x2a441180ff084e 0x2e3c5dd881108aa) (w 0x208440a87cb1026 0x203c29c881f0432 0x245c5d640a98046 0x138436c86db1382)) (q (w 0xfbc21e899881ff 0xc4e011880f0213 0x109c2228b2b09c9 0x17e439886dd15ea) (w 0x15742b088230b86 0x205418984f90aa2 0xfbc40f82191042 0x2e3c011880f0152))) (q (q (w 0xe062678a528627 0x203c1f7843d0305 0x2a45c783130046 0x16341ca40a9902a) (w 0xf945cc43138bd2 0x12bc2308b1e8a17 0x129a2c6c3ef127a 0x24f425784a781aa)) (q (w 0x13ac4a3466787de 0x113c09280d508f2 0x1a861f7893d095e 0x2ce42278b5315f5) (w 0x24fc10083fd07f6 0x20844cc84230052 0x147410e881f0432 0x2a427d87270776))))) (q (q (q (q (w 0x1cc64098023101e 0xeec4a3c43d127d 0x2a427d87310432 0x2662398c023101e) (w 0x1cc44a38a3f87c6 0x2a427d82190776 0x196a398c023101e 0x147c35585e30b8a)) (q (w 0xf2400f85170772 0x26c423c847d075e 0x14141eb849d0d9a 0xee622a87050e32) (w 0x13841dc80891655 0x205c38286d709c6 0x1154011880f101a 0x282415940899026))) (q (q (w 0x171c33b820105d6 0x16b430f821d0052 0x147428b84250b4e 0xf5c2a183dd0176) (w 0x127424f83af003e 0x2634509847908fa 0x109c27086d7136e 0x203440984550112)) (q (w 0x8c407881b0f96 0x13ec40881830113 0x8c40783e3103e 0x207c27d88110112) (w 0x170c5818b528307 0xee628f85910bc6 0x27d41eec5c30bf9 0x171626784d11046)))) (q (q (q (w 0x202c2e2841d0951 0x2cdc23c8b57089e 0x281c1dc8517075e 0x1b6c4db89c1122e) (w 0x109c27086d70db2 0x1cc440880890306 0x13ec10c8821102a 0x8c407881f0152)) (q (w 0x60e49184e28113 0x226054808915d1 0x2a61b283611555 0x86614082850c45) (w 0x161c2c587f90bf1 0x5e207fc5c301fe 0x2a4305428581fa 0x113c2a285ac8773))) (q (q (w 0x17161f2821a883b 0x8c407808911fe 0x1a9c38985cc8cb7 0x196e32d8a068e63) (w 0xeec568818512ad 0x8c2e2880e830b 0x281c1f7821a8b8b 0x13d456b421b9026)) (q (w 0x20448747f9940e 0xf94487492387de 0x28261fe8596928f 0x2c0e21e852b1332) (w 0x2c661f28b190d05 0x10f458188190f0a 0x201a59bc023101e 0x2bc4579806f050a)))))) (q (q (q (q (q (w 0x15741fe85ff0842 0x19544e0843d0b2e 0x203c27186e10db2 0x205459b88110046) (w 0x2bc632d80890a56 0x165c40583fd169d 0x2ca439f844505fa 0x208c011880f15e2)) (q (w 0xbf632d852b102a 0x10f4578c3e5083d 0x113c23c83af15e7 0x204436b89b70d06) (w 0x13842138b2e969f 0x8c4078785169e 0x205417e8819166e 0xbf6410865b0112))) (q (q (w 0xcfc1cc89c91015 0x2d1c2ce860904fa 0x123c3b1843d0ada 0x2d8427b8a928733) (w 0x1b8259bcb55165e 0x87c2cf49139226 0x174c1cc8b36843f 0xbfc1cb8bbc8733)) (q (w 0x164419f869b0bde 0x2be430586e11652 0x111420084e10e7e 0x203c2e98399084e) (w 0x205441082fd0046 0x138a17ec65b0112 0x1eac39f86d90336 0x1274046808113a6)))) (q (q (q (w 0x204c568844f08c6 0xf5c1f383e316d6 0x2b2c1dd899912ae 0x205458c84991036) (w 0x1784011880f0112 0x203c32d843d05fa 0xbf42f084930046 0x17fc29f832c8113)) (q (w 0xff454242fd868e 0x113c26884ac872f 0x11f409288130f0e 0x2c5c4048949159a) (w 0x201c1b8897b16ae 0x26345ba439986e6 0x196e27186d7136e 0x24924bdc52b0e4d))) (q (q (w 0x1c72492c5e3084e 0x19542c64b19875e 0x139c1de86e1084a 0x199c1f784270716) (w 0x204c2628787096a 0x203c40a80890972 0xe2e4118a070046 0x2c4259bc3bf0849)) (q (w 0x203c1c58a0707de 0x12e440984b50046 0xe2e41188150112 0x1b5c32a89b70d41) (w 0x109c40a84e70dc2 0x203c04484b50cce 0x10f433346a18046 0x22425c8813096a))))) (q (q (q (q (w 0x2d3e011880f102a 0x208451f85c31249 0x2b2c393897b0a3e 0x205404484b91026) (w 0x203c408881b1046 0x11dc54e49258046 0x178c1e786ee96a7 0x1bbe36b871909ce)) (q (w 0x12e440984b516a5 0x8c40788150112 0x208c5a784fb124a 0x2b7a1c5c81f0716) (w 0x2a2401380eb0e3a 0x5143d589fb077a 0x279c25681250282 0x13143c384b508be))) (q (q (w 0x204c1c58023101e 0x205404488230972 0x24962328bd88e3b 0x1bbc2e085f5179d) (w 0x146c342852b1042 0x13ac014864d1202 0x203440b8423094e 0x202409285830a0a)) (q (w 0x5244fd83bf0296 0x20443508a07133e 0xe2c49284c10e3a 0x12e440984c50f0e) (w 0x22425a88151046 0xad2377c023101e 0x2adc33a832f059e 0x1c44058005068e)))) (q (q (q (w 0x18a44db81770732 0x3f407b869b0caa 0x2b7c39f86e10dae 0x1bbc213844509ce) (w 0x20244fd87ab002a 0x4940a581490282 0x20343508a07133e 0x1c7440885a30f96)) (q (w 0x8c407838b124a 0x12e440984c50f0e 0x22425a88151046 0xe6635087848717) (w 0x1c74408838b1032 0x205441184b91026 0x11ac568438b8112 0x108c02c89fb004e))) (q (q (w 0x61202cc3bb1332 0x203c370865508d6 0x2f8c04b46ef8046 0x6142278957087e) (w 0x345b683bb103e 0x195450986ef0012 0x22425a86e10dae 0xe2c011880f1022)) (q (w 0x139c2138b4a812f 0x8c4078811012e 0x146a04bca07102a 0x2fac2968599042e) (w 0x2ce20c2c5610c1a 0xa40b682010196 0x2664211805907fe 0x13ec28b851d043a)))))))) (q (q (q (q (q (q (q (w 0x8745f5843d0776 0x13ec28e851712f6 0xe2c25a8097030a 0x22440984bb0f0e) (w 0x8c40783bb102a 0x33456840979022 0x13ac502418581aa 0x109c27386e10caa)) (q (w 0x25c092818500b2 0x203c40888150776 0xfcc11e40598046 0x29457385510aa6) (w 0x23fc3c280978ac2 0x204c02c881909f2 0x203c044838b102a 0x2bc440740598046))) (q (q (w 0x2d0427344eb8046 0x2b9c55d85568ddf 0x20542128567014a 0x203c044838b07f2) (w 0x29627588130046 0x13ae19f83671691 0x19bc2f185c10c16 0x139c219858b0b1e)) (q (w 0x1a6c38486db0e32 0x1b1c36089b1136e 0x205c05283af08f2 0x12dc2f884b5101a) (w 0x205404484bb0f0e 0x204c40f805908aa 0x2074282838b0a72 0x10ce362870c814b)))) (q (q (q (w 0x166434d827d09d5 0x2fac2d3852d0e1e 0x294c278860d0b82 0x12d405280970ac2) (w 0x205404484bb0f0e 0x204c40f805908aa 0x2961c58023101e 0x29427c809711fd)) (q (w 0x2241c58023101e 0x802052c813102a 0x85c12f8aab0636 0x139c213859f0b2e) (w 0xefc23c89b10db6 0x14ac28b8519075e 0xc6c25a84f28637 0x29427d8089140e))) (q (q (w 0x16440f881308aa 0x8c40788150716 0x166052881b1596 0x109c2128ac70b19) (w 0x12d440a866707de 0x8c40783bb0112 0x49401b8200814b 0xb62568ad1005a)) (q (w 0xf8c4d08b1f0849 0x2b1c1dd802d08c2 0x147451f821d084e 0xeec05284fb0e4e) (w 0x16404484b5102a 0xb6011880f0716 0xb440886a100b1 0x2961f184a8806f))))) (q (q (q (q (w 0x16404484b5089e 0x802275c023101e 0xc6c279458d842e 0x22425a8815140e) (w 0x2044011880f0716 0x13ac01b84fb005a 0x1e141f7833a805b 0x1641c58089096a)) (q (w 0x206427c8023101e 0xde2e2802d805a 0x25c52985af0d05 0xdc47f4059896a) (w 0xe2c016881300b2 0x8c40788150112 0xb449c8a06806f 0x205404488130716))) (q (q (w 0x2be45424059806e 0x16456540978ada 0x266201bc0371036 0x117c052405987fa) (w 0xdc0168089096a 0x12a2052c023101e 0xc6e1f189a1094e 0xdc01687f90715)) (q (w 0xb421e831a805b 0xdc1c58089096a 0x2042016c023101e 0x206401b80a50732) (w 0x199c503402d805a 0x28fc54e4037896a 0x208c25c8813096a 0x8c40788150112)))) (q (q (q (w 0x204c25a866715d2 0x205404488230972 0x1cfc21f8023101e 0xb4011880f1652) (w 0xfc45bc40a5902a 0x86a19dc4210846 0x29440a80890972 0x86e4118023101e)) (q (w 0x236040808d1629 0xcec10d84451655 0x1e1c0528925011a 0x208c25c8813098a) (w 0x20540168089096a 0x1e12046c023101e 0xb4594873f1246 0x12d42628787124a))) (q (q (w 0x208c25c8813014a 0x8c40788150112 0x11f2046c08d1032 0xf9421040a588aa) (w 0xcee18e85da8437 0x2c2c405836717a9 0x8c4078a070436 0x1e1c046802d096a)) (q (w 0x205404488130976 0x2cac011880f087e 0x2faa1c5c815005a 0xe6605780ab0442) (w 0x1832253c45508f1 0x10841fe83ff0732 0x10841f28a068733 0x11140c4839889d7)))))) (q (q (q (q (q (w 0x204c25d87870716 0x203c04484b5011a 0xe6640a802d0046 0x182c1cf83270675) (w 0x2c2c4058367054a 0x12d4011880f0732 0x204c25d87870312 0x2345a387630112)) (q (w 0xc9e40a838b005a 0x204c25a8939012d 0x2ca439f8445064e 0xb4011880f0716) (w 0x25e04688150112 0x8c40780370111 0x8c407843f012e 0xdc222831a806f))) (q (q (w 0x23404b8023101e 0x20545958089096a 0x170c55c402d805a 0xeec5c388fe806f) (w 0x1d8c4108497062e 0x10ec210842307fa 0x226011880f005a 0x2245038b9d0b2d)) (q (w 0x10ec21083e507fa 0x226011880f005a 0x23607884551241 0x15ec5c380591031) (w 0xc5c57a881b140e 0x234408848b1042 0x203c016843b0b46 0x5f440f40598046)))) (q (q (q (w 0x2240378059012f 0x1663b1802d1026 0x107c07883af13c9 0x1eac24583e31022) (w 0x20240a5899e864f 0x208418b8037068e 0x202c0d98189064e 0x13bc0de87630382)) (q (w 0x22403780970876 0x6f440587ab00b2 0x13bc0c481c10366 0x8c407802d0876) (w 0x11543d440899046 0xb426b80888367 0x12744ea84808113 0x107c1f284fa864f))) (q (q (w 0x2a1447f433b927e 0xb421d848b0776 0x1b021c5c023101e 0x204422a84a7036e) (w 0x278420283af0716 0x203c016843b09de 0x208c40984bf0046 0xcea0dbc0890f0e)) (q (w 0xb421d88ff0776 0x2b4219dc023101e 0x113c05389df02fe 0x13ec57d859d0a3a) (w 0x107c1f283fd072e 0x158c3c2417f8846 0x5fc1dd838b1032 0x122c41085c30676))))) (q (q (q (q (w 0x8c407802d0876 0x208c40984bf0b46 0x5fe0db80890f0e 0x29ac27580591611) (w 0x1574410859d0922 0xe4c2ff85c304fa 0x1a4439489f50bfa 0x115458987051016)) (q (w 0xb421d817f1022 0x204c25f8023101e 0x62404487871046 0x26441984059836e) (w 0x13e436987848113 0xf8c4cc833b1032 0x203c016843b0916 0x2a720bfc5a30046))) (q (q (w 0xb40bf81b78992 0x1642d18023101e 0x2c4202cc02d012e 0x6043d540978992) (w 0x1d8c275806f011a 0x135427781891022 0x8c407843b00b2 0xb42458491005a)) (q (w 0x60626a871082ff 0x207c0bf802d00b2 0x2e720bfc813140e 0x15b42cb852b1662) (w 0xb402c843b0916 0x13ca19dc023101e 0xb402c838b89aa 0xb40be817f0676)))) (q (q (q (w 0x5fc265831a82ff 0x203c016843b00b2 0x17ac1dc40238046 0x1014304402d8a62) (w 0x14c42f580a900b3 0x5fe0778aa88153 0x181a18dc4d509dd 0x3bc55a433b8bd6)) (q (w 0xee62eb860a8733 0xcee2b6833b0b2d 0x127a016c0a90059 0x15f441540a9825e) (w 0xd1c41244eb906e 0x11625c80448b8b 0x20f2333c4c515f9 0x26145ed466f862e))) (q (q (w 0x13d42ad46838972 0x1c161aa883e8d43 0x255a388c34d0bfd 0x2bac5ed471d877a) (w 0x4c409a86208e7f 0xc441a783908f0b 0xd1c51e8bda8f97 0x4cc09b861e8ff3)) (q (w 0x203e25d89ce9013 0x2442409c44b13b1 0x3c3e8481787ca 0x1c143c448198022) (w 0x146a382c4d709aa 0x9bc2c6481b84da 0x9c42ce458d8052 0x107c21183fd1043))))))) (q (q (q (q (w 0x20ac2ba8839100e 0x263a411c8370afa 0x2c40c49238976 0x25ee13488069273) (w 0x167429584f90aa6 0x273e41185630b2e 0x1eb24ecc5631045 0x4dc41887891516)) (q (w 0x128c25a84b9097e 0x1ba41eb861f093a 0x13c40f680bd0aa2 0x11f42d385ab003e) (w 0x1f3c4148455094e 0x1ff441349df8a72 0x12340e081890eca 0x12fc418878909de))) (q (q (w 0x44a3fec4b50972 0x2c8418c803901c2 0x1ab4159865901d6 0x116422982d10912) (w 0x7b42d385a9089e 0x1bdc34e86730c6e 0x12343b28b430dea 0x94441987cf1052)) (q (w 0xe62e185fd0bf2 0xd1c3a082a5104d 0xb4435682b3086a 0x169c2d4845908a6) (w 0x1bd434e867303da 0xe441884e11686 0x277c41687fd0bfa 0x263450989c10dba)))) (q (q (q (w 0x1a6c3208629136e 0x1c8c38c871b0e42 0x20cc41485c30bc6 0x20ec2c188230a72) (w 0x167413e85970a3e 0x20f44ec8a850a0a 0x25ec2ab4039939e 0xe441f84f307f6)) (q (w 0x208c4e789d90b3a 0x20940cc8bda8073 0x1d041c1837b0f5a 0x9f414a8297104e) (w 0x209a089c8070b3a 0x17ec1ba837b0b8a 0x1a6c4e081130aba 0x170c2f187230e36))) (q (w 0x13ca089c51f100e 0x206c2cf4319899e 0x114a22cc52b08a7 0x20f418c883f0226) (w 0x15fc41a880708b2 0xe44178a9b1056 0x1cc8231076 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,98967590600839),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(17,174),(22,9335174030111037464750),(26,1139547611231641815),(27,37783396492972694723559456),(28,8929309613548117606454),(31,109412682498185),(34,37782510941170765541015584),(43,936862535503929483),(44,139104597287100),(54,132506923630817),(64,932340790176391311),(65,5050916748228279694518374927663136),(68,1562782060006162458),(70,34759975013172765759053838),(72,851278747542053002),(75,1089994819580379338),(82,1540294300586926102),(84,12765561280206010277917),(98,916177787583101432530488442964),(127,4612231017211802427484),(129,3579082729299630096406),(131,1139544311555596466),(132,8892389116448727556303),(157,37783211921949166198521888),(171,986403780672577675),(176,1139547061408727249),(190,16309297326),(191,227808473021290068920909422617),(192,1139547061408850145),(193,207264452149280),(194,1040449725315375251),(217,36574286205931623916429337),(219,1089994819580379343),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,99515601338502),(246,194620672491619),(249,1324114368224616454),(255,1040449725516660871),(256,819750800968704134),(257,1035927981128999046),(265,209463475404832),(266,127243279689435022388150280),(268,123616834470152191827386402),(269,129206576603278),(271,1085495067505270953),(279,1342130966025822218),(281,139104597410001),(283,1062978718233223343),(285,8966176068551625236614),(286,837765199746654346),(287,1053944578930204810),(322,10551929453568162258958),(345,11289668611578937106450),(346,11289920813158069854226),(347,11289920815357093109778),(354,837769598330101906),(355,1089973376620331187),(356,1089973376486105234),(357,1089973376620322962),(362,4612208489316651335712),(382,940929335145896711482962829362),(391,1094498968963268755),(393,113650833504979998216749088),(396,1139547061408899291),(397,139103322112160),(403,27808651550416138681237526),(413,1139547611097432272),(414,9335156015712461103312),(446,1139547611231781083),(448,1139544862318485723),(453,1139547061408899297),(459,1117025214175772875),(460,16926990841650492131713038),(470,1805998431794692162),(476,1139544311153000629),(490,15200585535083281694728),(493,5050916748228279694518374927654944),(494,14020088512500852293692),(495,1486246157188972619),(496,1486246156383641610),(526,13651540937295543025707),(537,3039575),(552,176478126571552),(557,12470404365078758055954),(558,12470512453668838203410),(573,129758144512209),(595,1540294300586926150),(611,307039356319764441765111152668),(623,3579082717203525992480),(629,128656686366774),(633,1139547061408899292),(635,15705358563),(636,16242229475),(637,16242262243),(645,132506923581647),(648,11806353092076122865689),(659,13282196226605860044872),(660,13282160193960348811304),(682,1058470171138973869),(687,1639371844329750572),(704,1819515829223211086),(710,100067437764751),(742,13724918087124272185396),(743,13724936101522781667380),(744,13724936103172250435636),(770,136355885326525),(777,14351864145614343323654),(778,936862532081139847),(779,14499438098204019736582),(780,14647012050793696149510),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,37783396492986988710264861),(787,3514655),(788,3547451),(789,37782916774058281973399612),(792,3481873),(793,10551785325735635533849),(798,3449113),(799,3514649),(800,3547417),(803,3416349),(804,3514653),(805,309517654212945806846964482062),(809,2810177),(810,3547423),(811,277328793864097631546246447120),(812,14647165183078376472610),(813,2332739577028116335811932637642784),(814,963869287847886934),(815,1783487032204247118),(816,990912324880752787),(817,3186983),(819,4612122903329129103389),(822,3350827),(823,9150404751430072582169),(828,3383607),(830,3449143),(832,3547447),(833,309514329630138468605683433504),(834,3416379),(838,1693419988129865753),(839,80273610948675),(845,3547457),(846,3187043),(847,247613397955916365074981273606),(848,1094503917571096746),(849,1787984033285210178),(850,3252579),(851,1824012830304174146),(852,1837523629186285634),(856,3383631),(857,3481935),(859,3187027),(861,3318099),(863,9150593972441799458873),(865,188572754477088),(866,3514711),(868,2842945),(869,2842911),(871,1418702609883824188),(873,132506923581659),(874,711649014735487006),(878,3514721),(879,1035908187906162790),(881,1089951383434608754),(882,1080944184179867760),(883,702641815480746012),(887,4464634540575601328160),(888,1116972981198831736),(894,436892596644823057),(895,8523377662784412475530),(896,37782916796576829731733536),(897,11585118278274758623261),(898,8302030228746867810358),(899,203967528075320),(900,3416435),(901,3449203),(904,14020088505352482938909),(907,8892393619499001766096),(910,118211392684167),(911,129207784677578),(914,810746350761476242),(915,1044962122311327951),(917,209462804234310),(918,11806208973589243494429),(920,297140974715023048831985532980),(922,1121528814205984976),(927,309517654212968340240143351840),(962,123615100291544634567647238),(980,4464634531228745654297),(997,11806479223652350337056),(998,10551893412126692425745),(1000,819735405792378934),(1002,837749804301860922),(1004,864771402066083904),(1006,132505983910064),(1008,927821796849270862),(1010,1747451636638875714),(1012,981864992377716826),(1014,1008886590141939808),(1016,139104597450977),(1018,231455318769768),(1020,37781330205425513064038426),(1024,1139547061341700304),(1026,1134987379708313724),(1028,122407096840658888262115334),(1031,3579078213603831447581),(1033,139104395591825),(1035,129206509232273),(1036,6715425585332478853174),(1040,1085497266528444559),(1041,1053956675303030838),(1147,8929282601847367581898),(1148,136355549659256),(1149,15436726385),(1150,126453434687504),(1151,16108011694),(1152,3383583),(1153,2629919),(1154,1445673074652561430),(1155,11437373169657520209951),(1156,132506990649520),(1157,10551947470165694996502),(1158,1067455377946534026),(1159,113813010653326),(1160,113813010899089),(1161,1589806406348177440),(1162,1292568830941724704),(1163,3449209),(1164,3088705),(1165,36574286156377732552261664),(1166,8264979067335235330075),(1167,1094503917638443206),(1168,3210102781589172961294),(1169,3579078222947868188698),(1170,1094495670428213395),(1171,4464634536726169583648),(1172,1585320400517603359),(1173,8486484160886587252763),(1174,2892063),(1175,3088695),(1176,3383611),(1177,240188176272792579633177690143),(1178,8855148803293056737310),(1179,1292583676697788442),(1180,819754099772031030),(1181,1950094376806252576),(1182,1058466873409683663),(1183,1117024664487215302),(1184,113813078196366),(1185,1819510327235371014),(1186,8855419025868775497821),(1187,129206508986510),(1188,86441553801713007995387935),(1189,708131022280062442320593084447),(1190,8855139778499468304443),(1191,1058439931279917086),(1192,16108011627),(1193,10551947470165694996494),(1194,86441775180659589822799886),(1195,13893157006),(1196,1008885485730537503),(1197,1094477525801844870),(1198,282280554095039643588122443794),(1199,11437526296992653131814),(1200,11806479192865622130736),(1201,10551974489564368805902),(1202,837771247731761298),(1203,2629947),(1204,1445688469694595114),(1205,309514328670813196232205615135),(1206,1139543212648366288),(1207,7490080713748104462364),(1208,1013430877135569050),(1209,1044962122311065775),(1210,1139547611231568050),(1211,19647258394216945615552526),(1212,8560329705972183711912),(1214,5940563246797531381790),(1215,963850593868234838),(1216,3121523),(1217,2892097),(1218,1445708812874547232),(1219,1292586425543950368),(1220,3121473),(1221,707150362641645626),(1222,3383643),(1223,3579082731498653351962),(1224,2842939),(1225,2580767),(1226,3121499),(1227,8265136760946588352608),(1228,1040449725382910154),(1229,123709823770784),(1230,139103322103968),(1231,120960977592474),(1232,139102919450778),(1233,9335065931070697062478),(1234,36574286156372784414244886),(1235,176479737380920),(1236,2629943),(1237,1414228693312036890),(1238,12654984380961251581974),(1239,1292563883072208918),(1240,3449175),(1241,2810143),(1242,3210048751038095417370),(1243,3383639),(1244,3088727),(1245,2547999),(1246,9150548936445525671993),(1247,2892119),(1248,3416445),(1249,131955221053470),(1250,113262583488576),(1251,131955221332032),(1252,3579082717203525926944),(1253,139104396050640),(1254,1139547611231699122),(1256,1094504467595583658),(1257,3416411),(1258,2842967),(1259,9187528005075795230806),(1261,1085494517078286505),(1262,1139544862318100653),(1265,3210048738393644515342),(1268,131957100101662),(1269,126457662914590),(1270,128656686170142),(1271,1134992872366907451),(1272,8486340029205837258813),(1273,8929061886975671803965),(1275,9298212941231439749181),(1276,19647110820264355939139598),(1278,126458200178774),(1279,9150670557827942449320),(1280,16108044391),(1281,8486340030308973068315),(1283,16108044462),(1284,132506722107595),(1285,9298167939323382202461),(1286,129206173802669),(1287,1040445877024571527),(1288,3039547),(1289,3383667),(1290,3039553),(1291,1445719259778662450),(1292,262473513392650549699564290058),(1293,15906595026),(1294,3039543),(1295,968387732895285383),(1296,1445688469694595098),(1297,16616688732438838669006218255830958086),(1298,2028404384168011861222355525255174),(1299,1693481561117065272),(1300,1693419988063002680),(1301,9298275992726473170974),(1302,3088755),(1303,226507516444728),(1304,132506990542897),(1305,1855518784631472160),(1306,9150639008432972570679),(1307,13651153631026661179442),(1308,4464580470988974899222),(1309,1116976274834137143),(1310,1445688469694529562),(1311,1040451924875935951),(1312,6863008486290155315225),(1313,3121467),(1314,129207784136843),(1315,1058466322848465038),(1316,129207784038539),(1317,11806461178466844147744),(1318,1139543212648317098),(1319,1666466560019808306),(1320,103674724075314191601696800),(1321,1139544862318485724),(1322,7084261359569871495198),(1323,13651108582383788974135),(1324,139102919475402),(1325,1445686270402904086),(1326,139104060407989),(1327,11585073225236054728730),(1328,1139547611231822044),(1329,132506722107441),(1330,206724628684856),(1331,9298086821201158496334),(1332,1058466323049865370),(1334,9150449786876590481433),(1335,12886204480),(1336,8486470663288824971398),(1337,1094495120404332698),(1338,1040449725315760270),(1339,123709756620954),(1340,114363102093451),(1341,129207717552338),(1342,7084252354570109820987),(1343,936862535503962271),(1344,12885426206),(1345,14698561690),(1346,1117025214578606288),(1347,7084401006900703273116),(1350,132505110683697),(1351,139104597450972),(1352,1085491219147604166),(1353,1099011914909565142),(1354,1585329197751205905),(1355,1711489362825150524),(1356,139103993290906),(1357,1058466322915647686),(1359,157785757728790),(1360,157786428899360),(1361,3579082699059637731350),(1362,8154158991850325925910),(1363,10551929440923711389721),(1365,98967724851368),(1366,309504657042854804172140847118),(1367,1099011915513651410),(1368,1292566082363932698),(1369,1139544860908822701),(1370,16926990841650492131688462),(1372,4464634519132641361952),(1374,1121528813870252208),(1375,3579060207452397240342),(1376,132505110650929),(1377,931027632500442595833430671385),(1378,16175136989),(1380,3579028655864109285390),(1382,10551803340134145040406),(1383,5756068777307792465944),(1384,1040449725517127830),(1385,12765709902292852490266),(1386,32039412249651836778266630),(1387,139103993348315),(1388,139103993348303),(1389,1292563883072307222),(1390,16926990841650492131721238),(1391,3579028655864109285398),(1392,1585320400450560032),(1393,1139543761330290895),(1394,8929282601847367581903),(1398,116012302786694),(1399,1589839395724034140),(1400,129206576603334),(1401,132506923425990),(1403,11326598117525976858630),(1404,1139547611231781084),(1407,113813010128967),(1408,114363102478471),(1409,1121528813870309583),(1410,11585118263981107462170),(1411,1085491219147604103),(1414,1035945575999725770),(1415,29319845686869884500393998),(1416,1089992070801309898),(1419,10551929453568162258970),(1420,113808983597127),(1421,307044495029306091031178526772),(1422,1094504467595583709),(1425,8560329705974331457735),(1426,1044962122311319758),(1427,1040455772629418119),(1430,29319845686869884500394006),(1431,1058472370632261839),(1432,1058472371370508495),(1433,120410080518298),(1434,12765561280205473407007),(1435,1040445326933213319),(1437,129207382008018),(1438,1135043461848514770),(1439,139103993290962),(1442,132506990280849),(1445,1058472920455184591),(1446,3514715),(1448,4464580475937112916000),(1452,1783487032405606444),(1453,139104597410017),(1454,11584825526706189361181),(1455,11584848044704326213661),(1456,1035948325181456591),(1457,9335169526511544615120),(1458,1396214294534086678),(1459,86441553801710807428620317),(1460,1558361475721682970),(1463,32039412249651837382311942),(1464,8296213655892576140887563882840074),(1465,1012672734756945604285477224482),(1467,284744042757759830836367278102),(1469,132506990739659),(1470,119861130453143),(1471,15100780689),(1472,1121528813870358736),(1473,134156727500883),(1474,4464580475936844415008),(1475,72846488431799445993488416),(1476,134156726722611),(1477,103375185313601849316196424),(1478,120410483581070),(1480,1139544860908806301),(1481,26297161982271606736691214),(1482,626470506182420868840662876304),(1483,1288108110657085466),(1485,9298276039463637147858),(1487,277331515939669829995897307180),(1488,2271889873848535090615370251567138),(1489,931024605758256125913531342870),(1490,10552235715936553009183),(1491,12765709898993713274909),(1492,1139545411738632373),(1493,1139547061408858332),(1495,1094504467595583690),(1496,129758144512221),(1497,132506990739537),(1498,1044962120432017577),(1499,1139539913106604205),(1500,136905372786909),(1503,139104060145821),(1504,1058470171206344843),(1505,1558357077675171922),(1506,103375628089504463476916294),(1508,1090000317541212374),(1509,132506252443808),(1510,1058466873409249419),(1511,777500098112323837167787278395),(1513,11584825526705652490269),(1514,139103993299132),(1515,11806479192865622130720),(1517,11806479192865622065184),(1518,1139544860908806325),(1519,1139547609687875765),(1522,1139540462862180509),(1523,1139539913106366621),(1524,9335174032306101125288)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2404126,get4 s2404126 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2404126 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15fc4158af11045 0x99c4034113906a 0x14742b1859d13a2 0x208c01c811309ea) (w 0x15e4578882a8073 0xe641180391072 0x1bf4089c3830f59 0x114e40384af024a)) (q (w 0x20bc08981390df9 0x112c3a0840108a6 0x15e441c84471062 0x100c1fc8237104a) (w 0xf72089c8070072 0xe0c4034453868e 0x254c037895688b3 0x1b8411b8655104a))) (q (q (w 0x1d040cd8a95100e 0x10f4201843f1072 0x44c415803907f2 0x201a22cc4590f5a) (w 0x15406a87d10126 0xfbc49e84af12ae 0x44c41580390802 0x10ec22c88308b8b)) (q (w 0x20bc089882b0072 0x2a7c48541138b8a 0x10f441c445988aa 0x15f441585c58aea) (w 0xe601c8113106e 0x1092089c5c30bc5 0x100c2ab4637811e 0x1ab636b89288ce7)))) (q (q (q (w 0x15d441b82390ce5 0x23c210843d1072 0x167237ac80707ce 0x158c2ab86f784d2) (w 0x15dc41c8807087a 0x165a3fec3e5106a 0x142c21e85630a1e 0x208e13b84209037)) (q (w 0x194c5ed497b8aae 0x20942538199050e 0xdd41bd882f104e 0xf9440b8b110e82) (w 0xebc27a883b105a 0x101440d88390776 0x156a329c567107e 0x1eb44bd86531046))) (q (q (w 0x1ff440383e514fe 0x26fc49446538072 0x1eb441384a71037 0x2c441c18375105e) (w 0x100c4188baf1076 0x194c21384010876 0x1ff41dd882d100e 0x194e01c83af07ca)) (q (w 0x1ff62ff8a8d0725 0x132404b84650951 0xefc3e883bb07c6 0x194c41b857b106a) (w 0x12a204bc6f50072 0xf8c411c4af01aa 0x15ec41a83bf0fa2 0x1bd401c8653106e))))) (q (q (q (q (w 0x10045c0849292f7 0x15d441c809712f6 0x20dc2bd88350776 0x28ca04bc0390ca6) (w 0x5dc41389010e0a 0x9f414a8129031a 0x16743c4806f0e82 0x124c26b84211222)) (q (w 0xfec53f87ad0e6a 0x20e44038401080a 0x15ec41a83bb0aea 0x20bc01c8653106e) (w 0xaf42de4705812e 0x178c41d844f0b82 0x26dc48b84a708f2 0x20fa2dec6910d2a))) (q (q (w 0xe4c19f83550c1a 0x9f414688190b7a 0x167428f852d0a1e 0x192a2dec3af0b2e) (w 0x20fc0378355097e 0x15741fe856d0842 0x209c3c481290b7a 0x6240e381bd0f5a)) (q (w 0x124c24b8bcb036a 0x20b42ba8839100e 0x20d41df87d10776 0xe432988370af6) (w 0x1c1404b882f0dea 0x1c6456145bd907a 0x25ee1b4860a8c97 0x171632985c5106d)))) (q (q (q (w 0x20d44dfc56d0e69 0x20e42e285bd0af6 0x273e32988370aea 0x20943c4814302d9) (w 0xf6c19f835501ca 0x137425c8083092a 0x20bc37a87d10776 0xa4440c8705012e)) (q (w 0x20fc1468039077e 0x29fc3d68199080e 0x1d0439a89cf07fa 0x167c14a8827052e) (w 0x16f42bd88350a56 0x15d441c88070b8a 0x278a04bc653106e 0x10843b2806f01e2))) (q (q (w 0x66404b88310922 0x1d041fe8a7f0f5a 0x167c14a8297104e 0x17142de852b0e6a) (w 0x20e441a83bb105a 0x20dc2ba857b100e 0x25e01c83af0ca6 0xda072c1f50a31)) (q (w 0x158c2ce45bd868e 0x143c13485988b8b 0x2dea329c5510aae 0xe413485530a1e) (w 0x15fc41a857d106e 0x20ac40385791072 0xfe42ce46f5812e 0x20ac2bc88390dea)))))) (q (q (q (q (q (w 0x20e44038653012e 0x20dc2bf88350af2 0xe404b882b0afa 0x15e441b88390ac6) (w 0xe604b882b0afa 0x25e25189d508f1 0xfa329c44309dd 0x88605580af0442)) (q (w 0x31e0b580c702dd 0x1bd612d825f0c19 0x16e2101c21d0405 0x1672382c2bb0baa) (w 0x4a40bb47d184b6 0x20660d38780900f 0x21e1de80870845 0x16a24e7c4cf0959))) (q (q (w 0x7bc51c49d9855e 0x277e28b851d0a3e 0x27860f3828d13fd 0xe4a4f1ca2d0b4d) (w 0x33c0eb49e5947a 0x27d620084ae93cf 0x16fc2db82e10589 0x281622f85be93f7)) (q (w 0x117c2db82e10b7d 0x28b416285be945b 0x8741004a2d88be 0xe4a28bc5170a3a) (w 0x1542519c345034a 0x1472486c55b121a 0x27d42104a398776 0x2a261f7855a94d7)))) (q (q (q (w 0x182a545c44f0b59 0x28442d5405980b2 0x2a7615785aa951b 0x2a7e1eb855d0aad) (w 0x29d2554c2af05e9 0x28924a0c3bb1282 0x146a55bc3a709fa 0xac1e24abb8776)) (q (w 0xac28e43c58912 0x278c2f14ac38052 0x55e234815693c7 0x13ba234c52b0a31) (w 0xcdc1624ac787f6 0x18241fd82dd0ab2 0x16dc06b85670c0e 0x156a19bc5d30b72))) (q (q (w 0x2ab22acc55307fa 0x1f0c43588ef00ea 0x2b2e44a875710a6 0x1d2444d82870ff1) (w 0x15e442247f98af2 0x2b9c3fc89c495cf 0x4943fcc1891596 0x125425780ad09de)) (q (w 0x14741e086ff007e 0x2c0456181fd0706 0x8a415481d5047a 0xce416281eb03d2) (w 0x2bb428b403f81ae 0x2b2e00382391782 0xaa401f87f90245 0xbc16f89650452))))) (q (q (q (q (w 0x9a401280ad1602 0x1bfc25781251586 0xe0c0ea81fd0a3a 0xce416281eb047a) (w 0x2b2c11e837501ae 0xff420385630a66 0x7ac0f484050806 0x35c2ac8339058a)) (q (w 0x167428e8532804b 0x8f4241826904e6 0xfa41f683f91526 0x7ac2f780250aa2) (w 0xce4162896503d2 0x16dc06b83370ab2 0x3f423e40258b72 0x1ec40cd8744807f))) (q (q (w 0xfa453b433990c6 0x1ed409387908ff3 0x49c3cf4965908a 0x138a53bc8530f86) (w 0x15942a94ac3898a 0x2ba607e8ab49597 0x16c38f84af1525 0x2c3ea4aeb80be)) (q (w 0x1b52576c011001e 0x2bd6008800b001e 0x2c00780110fb1 0x1664201859e95f7) (w 0x60e0c185e695fb 0x5360a681510fb1 0x217a0a8c4f50a39 0x14621dbc867076e)))) (q (q (q (w 0x15bc4f04b0989ea 0x8c42b485529617 0x10bc21b88949627 0x12e425d87a4962b) (w 0x2c86223859e963f 0x2ca642584bb0f15 0x29c2595c5610b31 0x131445e4b3988c6)) (q (w 0x225a5a0cb1f0f2a 0x174c3044a6794ce 0x1b0e36180a49687 0x282a5a3c5c11705) (w 0x96457a4a0b9682 0xa441468af49683 0x2b2e1188aca9693 0x294a5a7c149095d))) (q (q (w 0x18325a9c5611752 0x14ac2cc4b558802 0x1f462b787d096af 0x10142ec83590c11) (w 0x14c410f435997be 0xcf42f7421f8802 0x87e2988401043e 0x139a19ecb490f55)) (q (w 0x2d2634c86dd1766 0x2d241c9827d0b31 0xcfc1ae87810352 0x87c298856d0c1a) (w 0x2d241b887b09693 0x1eec223833a9693 0xd6457a821f1692 0xcee2b08608843f))))))) (q (q (q (q (q (q (w 0x294c5a4c57b0f81 0x2dae29587bf0bd6 0xd843d88a31101d 0x1ee43c0856d0c12) (w 0x2dac26784db0802 0x17ac57a87f10f76 0x87e10f87af0a62 0x1fc610f84011395)) (q (w 0x87c19e856d0b31 0x272e2ec8606867b 0x176430582e30bdd 0x87e10f87f1067a) (w 0x1eaa19ec3d90941 0x12e43dc47f18462 0x15dc56887be9463 0x24325b5c7c31386))) (q (q (w 0x7dc0fa82c5001a 0x16fc2ea823b15ea 0x1b520fbc4f50b6e 0x8ee06b85b315d6) (w 0x175457a81f50f55 0x15640fb823b0b72 0xf945d7856b09ea 0x16dc11d85b895d7)) (q (w 0x17ac57585188477 0xefc1dd84f50476 0x146211dc4f50ab2 0x1cac2fc4aeb8a5e) (w 0x1ee40b68781097e 0x113c3db846501aa 0x2db65e086d48e57 0x17042ef82e50e55)))) (q (q (q (w 0x2db423280cb1526 0x100c2b387c9167a 0x2ebc2ae8405080e 0x1eaa065c4f507ca) (w 0x2db62ad872b8472 0x79c118853712f1 0xefc11d80ca96eb 0xf0a065c3af0776)) (q (w 0x7d428c852d16d6 0x32c27a8af5047a 0x183459e423b80be 0x33c11d8257163a) (w 0x13d400480d7057a 0x96c57a423b8a9a 0x2dae296860d0b3a 0x14dc0f3837f0479))) (q (q (w 0x2a4c2eb82c516d6 0x2c741fc86ff167a 0x1b541e08b250a9a 0x13d4065805f0476) (w 0x1bfe3f88af48477 0x253a11dc3e90475 0x119a11dc23b0652 0x1b523f8c3c30012)) (q (w 0x1fc25b5c3c108c6 0x16fc5b58b7987d2 0x32c27a805f0476 0x11941fa86d48477) (w 0x13d411d855896f7 0x2db627a8b6d0477 0x2dac5c1c5671679 0x2e3e11d8baf09ea))))) (q (q (q (q (w 0x2e3c27a87f11705 0x8ec5d780cb16da 0x32c36989c28477 0x2d0211dc23b09ea) (w 0x2c942ac8baf0a5e 0x32c27a8b6b16f2 0x7da5a0c23b0baa 0x2bd429785190062)) (q (w 0x8ec27a8baf04b2 0xff439a89c283ef 0x32c2ac81f707f2 0x2d0427a823b0baa) (w 0x16e415c802483ef 0x24325b6c4f51683 0x35c162837f16f2 0x2de627a85b70b72))) (q (q (w 0x2db45bc82bf0049 0x7dc2db85b916d6 0x9611d80cb09ea 0x1cac065c4f50ab1) (w 0x158c29b4025804a 0xae42dc85d503ef 0x8d45d7851715ea 0x874003805f0472)) (q (w 0x9448f84f50a3a 0x35c0fe86d4846b 0x1c142db85b9047a 0x7f411e423b8baa) (w 0x16e406b82bb0daa 0x8ec0fb42b98b6e 0x147410e825915ea 0x8d4012891f09ea)))) (q (q (q (w 0x7ec1bc823c83ef 0x1e044be816883f7 0x127409784b50972 0x1fd436642bb8946) (w 0x1edc3d487610576 0x2dec23180d50f72 0x1eac0fe894f0daa 0x1f2422781fb0f5a)) (q (w 0xb9417385d7167a 0x8ec15c87c70b82 0x147c27a851d03d6 0xf5c11a8025123e) (w 0x87437f81f7175e 0x9448f84f50a3a 0x1082012c4f50ab2 0x22c21041f787de))) (q (q (w 0x35c16441fb8886 0x17ea11ac2e10b66 0x2d34054423b9302 0x943e242b9889e) (w 0x29421985ac8577 0x62c31942bf88aa 0x16ce33686ae8593 0x256439d81b10f75)) (q (w 0x1bfe26689708c67 0x13bc382c3f90ce5 0x1ea62018b548e57 0x2023d5c48516f9) (w 0x18cc19c40818116 0x18ce00887248673 0x1cc20e8c1d1156d 0x177c2dc47258a06)))))) (q (q (q (q (q (w 0x1c00481588e63 0x253e25a84ac8feb 0x247e48f84f51645 0x80a4acc3ef14d5) (w 0x1d72018c0310a26 0x1e424bec89b085e 0x25a55bc739085e 0x25e21083af07ae)) (q (w 0x8f229bc5370a31 0x2c8e2a9855100be 0x2232172c2e50bdd 0x1b52218c74f0862) (w 0xf7259ec093011e 0x443784b6b869a 0x14725b6c00b001e 0x170c45643c38786))) (q (q (w 0x101c2cb4b799152 0x2e9c4ca85fc96f7 0x2df62a58598932b 0x27725c1c4550b4d) (w 0x440ec4b8f8bb6 0x74a5ccc00b001e 0x170c4754b9d8022 0x12fc45d4ba991de)) (q (w 0x13b45864bad8f46 0x2cde0498b369767 0x18225ddc3f30ab5 0x1c242d44bbd8bb6) (w 0x253e227894e9783 0x17f24c0c98107b9 0x1efa5a3c49f168e 0x943e04bc78aee)))) (q (q (q (w 0xabc17b4bd18f8a 0x2ace559860a97b3 0x4942278a8d0665 0x4a546c4af0952) (w 0x2f86008800f0016 0x2f8e008800b03a9 0x44007800b0fc1 0x17bc301859897d7)) (q (w 0x2fbe3d4859e97db 0x2fba5f8c2a10a62 0x17ba016c375005a 0x1e522c9c6090b26) (w 0x5dc4a98bef824e 0x164e2c9802c97e7 0x164a4bcc52b12f1 0xa6c5f8837517d2))) (q (q (w 0xdd4555402d805a 0xb41b083650b27 0x2aae385864e86c3 0x22ba5f4c5d30bdd) (w 0x2fba1ecc88d07b2 0x14c45f64bef8272 0xb601683610542 0xc9418f856f0b25)) (q (w 0xc7c2c942a1805a 0x277218fc02d064a 0xa6c01685990bda 0xb6150831f06ca) (w 0xa8607e80ef0edd 0x3c008800b0fd9 0x4bc09c8780863f 0xd86094878a864b))))) (q (q (q (q (w 0x1d9c3d780f1108d 0x1d94078882c8b27 0x2c36f45ed8542 0x167a5f6c00f0022) (w 0x117c5414bf1888a 0x2fde07e82f897eb 0x2fe618381950721 0xcb4197804d045d)) (q (w 0x2ff62ba88c497f7 0x115454e4bff9186 0x300600682c4953b 0x300e3ba81950f7d) (w 0x26561aa84bf1329 0x229a602c0890941 0x30264528c078aea 0x1a9a37cc6f90abd))) (q (q (w 0xfbc4fe4c0b8982 0x2dce1a78b72981b 0xe3e2f48919071d 0x7ca607c4c10d51) (w 0x7f45934c11840e 0x2fec0ee81f2964f 0x2f641578aa9003a 0x7ca609c9310cf2)) (q (w 0xc0c3114c15803a 0x2de44ec43038616 0x13d445149d99152 0x186c33181f2982f) (w 0x8c44e84c19803a 0x227449287929837 0x307625a84b9098a 0x208a60fc4b909c9)))) (q (q (q (w 0x2c044bf4c2187de 0x2c061f78b0092ff 0x1a2c611c6dd09c5 0xd1c25c81390662) (w 0x4d43094c25833a 0x30a62bb88a2984f 0x14d45904c2b89ea 0x24c4348896104fa)) (q (w 0x49460684ae8a6b 0xcc409c889d099a 0x30b611483470a6a 0x17ba617c3ef160d) (w 0x15dc4534c318a56 0x228c0f489ff1867 0x167421e89fc93ff 0x7a44ff85ef0a66))) (q (q (w 0x2224535889c8a67 0x24c4198857d0272 0x6744de83910d22 0x171445349ff90be) (w 0x9f449484270b1e 0x1a2c36e819d0726 0xd1c19689310d22 0x2de42f34c3590be)) (q (w 0x12442f888ab137a 0x245c61a889f186f 0x1a445fc876f0d0e 0x22a4157832d1262) (w 0x2294416885f068e 0x15ec4eb85ee9873 0x217c4b589bd0aea 0x49413b8a6a9877)))))))) (q (q (q (q (q (q (q (w 0x24c444e833113fa 0xd1c1c88691184a 0x14ca61ec19d0452 0x217c61e82ff04d2) (w 0x16e427a854f0a96 0x14c46194533914a 0x30f417f89bd0bde 0x13d445185330cba)) (q (w 0x229411885b90a9e 0x26f455c453390be 0x6741a3854f9156 0x7d45754c3d90be) (w 0x229a61fc4f515d7 0x100c21e85511856 0x27f41f7827703ee 0x22941148c25113a))) (q (q (w 0x30f42ea865d187e 0x8c442f85330b82 0x19645ac4533914a 0x22a41578c3496b3) (w 0x2294114882d0a66 0x30cc223859c8a67 0x152c27a82691146 0x1e4a2a5c8a50b72)) (q (w 0x229c616853517a6 0x8a41a388a30aee 0x111c2e24535914a 0x13d413982690a6e) (w 0x7da29ac8a50a6a 0x26f429a4bd384ee 0x1edc42f81e90baa 0x13d461f87308a6b)))) (q (q (q (w 0x229459889fc984b 0x17c429a865d184a 0x14cc44f854b0462 0x30da29ac8a50f6e) (w 0x2fe43b78687122e 0xabc19689310d22 0x20b442f83471152 0x1edc299889f0a6a)) (q (w 0xf8c44e45338452 0x49409c888913fe 0x9dc49883310afa 0xd1c4de83910d22) (w 0x14d642f819d0452 0x141445389d715f9 0x1254190865c8a97 0x152c6188291051a))) (q (q (w 0x137429a8575114e 0x27fe28784228a6b 0x1672612c4410b3e 0x15f44444c2b889a) (w 0x13dc1348277184a 0x30962ba88a70a72 0x13dc3db8535113e 0x9a42a545358a72)) (q (w 0x14cc29a85b8985b 0x15ec4514535908e 0xa44146865c9867 0x30cc2ba88a70a96) (w 0x30de2e08c3d0baa 0x133409d818f0f25 0x16c23384af096a 0x7ac11f800d00be))))) (q (q (q (q (w 0xd1c2f885bf0e62 0x217c4de8c25108e 0x30dc44f85c10a72 0x211c3db85330a6a) (w 0x30cc2ba8c2c8a6b 0x14d642385330a6a 0x27645bc853b0bf5 0x217c1a385f11156)) (q (w 0x99c28c453b905a 0x15ec45189d70a96 0x1c2c394853b0aea 0xabc19686871262) (w 0x14e429a88a909f6 0xd1c41682290a66 0x2b4a133c84710be 0xf5c1f7889d0272))) (q (q (w 0x12bc0a4897e8a67 0x12e444e84b5183a 0x14ee1f285568a6b 0x27f4453854b8ac6) (w 0x25fe45288a30aee 0x25fa60ec579114d 0x1562065c8a50196 0x1e14375497f89f2)) (q (w 0xcbc4ec801d03da 0x24c4509895f17b2 0x17c43f188750cf2 0x28bc45482af068e) (w 0x17c445589bd16f2 0x16b24ecc82d10be 0x13c435e8a2f88b6 0x7407a85190f0a)))) (q (q (q (w 0xbd45ec832f03de 0x1a4433c89311426 0x20c1c884c10972 0x14ac1578347033a) (w 0x2de4036889e96f3 0x22943f188750a56 0x19ac6094b799152 0x304e026861f0cca)) (q (w 0x3096197801d01ea 0x19e449882f517b2 0x6744b583910d22 0xcb2616c2af068e) (w 0x24c417a8bd9184a 0x1caa612c2af0cf2 0x25840c48589152e 0x309434887290722))) (q (q (w 0x2de44538c2d113e 0x22a41a387e310ea 0x1cae452897f0a0a 0x2a5e2b183e90aad) (w 0x20e04184b9113a 0x22742788a8b0965 0x14cc09281390ab6 0x24c44c68a13065e)) (q (w 0x2a2e2c789288a67 0x14cc34886d70726 0x20c45385791112 0x227a041c347033a) (w 0x1dbc04185338922 0x14144ec872b060e 0xabc452885f12fe 0x1edc041c82d1152)))))) (q (q (q (q (q (w 0x20844ff40cb8196 0x17cc27284270b2e 0x228c2ba88a70aba 0x6742be88890af6) (w 0x10f41f185348be7 0x12e4262889d0f26 0x229c1a385f30bfe 0x16e42be88890aea)) (q (w 0x1b7461e85358b82 0xe4434986991382 0x17ce42f8347033a 0xff40938b970841) (w 0x125c0c481bd0f26 0x1cae202844109de 0x165c13e851f071d 0x227c220872b0b3a))) (q (q (w 0x217c1a389010be6 0x15f44448575114e 0x2b1c0fd438f9156 0x1d2c395c4410be7) (w 0x6240ce8199113e 0x276621e873492ff 0x14d42fd49ff8aba 0x15f4444834713fe)) (q (w 0x15d4453857b1146 0x27fe13884208a6b 0x1104590873507fa 0x1b744eb8535113e) (w 0x1a4c34c838f1382 0x25fc1a383910d22 0x15ec451857d1112 0xe3e42f8575114e)))) (q (q (q (w 0x167c2b882910cb9 0x275c2ea843d0e6a 0xe3c17f89bd1862 0x15f445388a31112) (w 0x1e4a1c7c5750af6 0x1eda29ac74b16fe 0x116a1c7c0cb071e 0x16a42d686bd0b92)) (q (w 0x3e42a281390f0a 0x2f64196832f01ea 0x1a4433c89311426 0x15c615783470722) (w 0x275c28c826d15f9 0x22244bf8571137a 0x21d42ba857d114e 0x20b4454885f0fc6))) (q (q (w 0x30cc282853909f6 0x99c065838f0ae3 0x227a065c7b7108e 0x6740cc818f0a6a) (w 0x2ec00e8c1284cf 0x2f64554832f065a 0xe4434886791262 0x119c2df40bb855e)) (q (w 0x17fc2a084a0871f 0x15f42bf80ba8a6b 0x32e1c180ca8177 0x15064e089d3168d) (w 0x2b522e4c43b16c1 0x3e420b804b0a7a 0x254c56985ff01ea 0x189c5a687291216))))) (q (q (q (q (w 0x4e4197868b1262 0x10dc60f497f8972 0x32e1ba80ca958f 0x22942ab89d11819) (w 0xd1c2ff82fd0aba 0xb7c1ff816c85fb 0x249425782c505ba 0x270413482fd096a)) (q (w 0x4e444e81250d26 0x24c419781270f26 0x9f413383930d22 0x32c154885f068e) (w 0x15c43db42df908e 0xb7c114808305fb 0xe4c3488931065a 0x32c154827d04ce))) (q (q (w 0x1edc423885f068e 0x30d461d88a485bf 0x29a40b2893c8ae3 0x5961f7855b0b6a) (w 0x275c45589bd16a1 0xd1c2c18afd0a3e 0x2d1e452857b10be 0x8a40b288a5180e)) (q (w 0x227417082db0ae2 0xaa442f834712fe 0x24920b2c7e3105a 0x22740b282c509a2) (w 0xaa442f834712fe 0x5963f18847105a 0x229c16dc4f50da5 0x27f42be8579114a)))) (q (q (q (w 0x22740b285719112 0x1f8c0de889f12fe 0x217c1a382a9105a 0x2b0c2994165908e) (w 0x1b743488391137a 0x49c197868b1262 0xd1c15481650f26 0x2fe20b2c84710be)) (q (w 0x1dbc2f6830714b6 0x99c42f4533905a 0x2de6268893c96a3 0x30d4114855b0b6a) (w 0x32c42383ef0552 0xd1c4bf889d168e 0x32c1548b5110be 0x16d63f18847105a))) (q (q (w 0x2ebc2ad840317a5 0x229445183ef09ea 0x16d445385750aee 0x217c1a3897f113a) (w 0x20b406582a916a2 0x22742b887e3108e 0x2d4442f834712fe 0x32c15487b705be)) (q (w 0x15c63f18847105a 0xcbc34586dd1585 0x15c43c985b5824e 0x1edc5a8885f068e) (w 0x15c642380cb0552 0xc14180827f1449 0x5d41c8839301ea 0x1cc03886270d22))))))) (q (q (q (q (q (q (w 0xcbc556868b1262 0x1bfc44e497f868e 0x1d2c4bf81250272 0x1f8c450887516fe) (w 0xe4424889bc92ff 0x49c19789310d22 0x15c444f897f0f26 0xb7c4168b5102ca)) (q (w 0x217c1a387b70a66 0x32e42380cb0552 0xbf404182291871 0x20e3db88470196) (w 0x9ea065c0f90c25 0x1bc0f781658452 0x24c40bc82f3065a 0xb7e34889010cf2))) (q (q (w 0x20a179c27d0725 0xd342da40838706 0x15c603a888885fb 0x16d609c84b91659) (w 0x228a041c3750105 0x15d42bb88a51612 0xa441118217114e 0xda41b5865c842f)) (q (w 0x2b0e29888a692ff 0x2efa5a3c52d1655 0x15a460d4b518ade 0x15d42bb88a51146) (w 0x289a5dfcb51114e 0x22ac4de8bd38b82 0x301e57c86070b32 0x1a444c68b690b75)))) (q (q (q (w 0xbfc44e83950272 0x182c17484b509a6 0xa3432e85d701d2 0xba610b897f04fa) (w 0x26c14b8c1d00f5 0x15844848a5280f7 0x174c4e6852b09ee 0x2da617f89bd17d2)) (q (w 0x304e456821712fd 0x17042e9868d1155 0x22742698c130c16 0x1a5448089171216) (w 0xc1c45683950d22 0x273429b4c1384fa 0x15dc45288a309ea 0x85c17488a70aea))) (q (q (w 0x20c456884704da 0x181a136c7b710be 0x39445142e987fa 0x1794453851f0a42) (w 0x180c2d788ab180e 0x12b417485c10ba6 0x49409c889d095e 0x2cac2bd88a485d3)) (q (w 0x8744518577114e 0x1bc0b2421d83ea 0x24040bb833102cb 0x134c44e4c079262) (w 0x245c603813905d2 0x217c1c886910d2a 0x30a2174c97f043a 0x2da45f488a70a5e))))) (q (q (q (q (w 0x25fc17482ff137a 0x15ec1f788a485d3 0x16bc28c88a313fa 0x4e444e84af095a) (w 0x87428f8c07024a 0x175c455865d0bca 0x16be30585c10ba6 0x16bc60dc4b509c5)) (q (w 0x1a5434c89170dba 0x16be5df83910d22 0x2efe2e984db0c15 0x217c17485af137a) (w 0x15d45ea88a485d3 0x16be306856d114e 0xba6174833f09b6 0x13bc44484471839))) (q (q (w 0x227c26c81bd133a 0x12bc44e42e985d2 0xba260ec1250272 0x22b43db884704da) (w 0xee432e426d8106 0x85e37a821712fe 0xba64168c130f6d 0x7cc11f85051819)) (q (w 0x187c13d866500be 0x3074037801b113a 0x258c48582f9026a 0xab44808679180e) (w 0x14cc102821d0d22 0xcfc1b5897f17f2 0x22b442387e310ea 0x1dbc18385ed0106)))) (q (q (q (w 0x15c43a543b9905a 0x22744b881bf1342 0x301c4858179024a 0x87444f86911202) (w 0xcfc4bf83b917f2 0x22b441688470b5e 0xba42f6876f0106 0x20c3b787b70bda)) (q (w 0x2a8448542e9908e 0x134c26c889d113e 0x9b42f682e9096a 0x22b43db885f108e) (w 0x174c2a7426d8106 0x305c45242e98b82 0x229a1dcc5750aee 0x16e430383b90ada))) (q (q (w 0x1e4c42f834505d2 0x9b44238083115a 0x274293821485d3 0x15d42bd874b1572) (w 0x8bc03d83ab08ea 0x186c335862f01be 0x187c30b86350dda 0xaac17682470c26)) (q (w 0x3d407c82f10092 0xcbc198815f02ba 0x24c43238acd02ee 0x1a4434986951202) (w 0x1f8c45088750726 0x20b413e8127068a 0x1ee25a87b710be 0x227426584e3113d)))))) (q (q (q (q (q (w 0x1a644c686dd0152 0x229c5b483910d22 0x16ec2dc844f0772 0x27625a885f068a) (w 0x57c32e806304c9 0x301c3238273043a 0x26f41c886910d26 0x174c2eb86050c02)) (q (w 0x49c42f8345013a 0x434174807b096a 0x1e4c3db8083115a 0x13ba031c84704da) (w 0x2404164407b8f52 0x1a445fc409d824e 0x1e4c3b78345013a 0x9b4031885f0f6e))) (q (q (w 0x1742031c82d108e 0x182c456409d88de 0x198c30d40df867e 0x14241058c18842b) (w 0x26f42f2895f17b2 0xabc3f188a11156 0xd041a1882d1152 0x2f9c452426d90be)) (q (w 0x88c4eb865d0aea 0x7bc28688a30a32 0x1240bb42c989e2 0x3e40e881350666) (w 0xbec18282e981ea 0x9b42ec82c91552 0x245c06f85c10b52 0x240433c89311426)))) (q (q (q (w 0xabc45686910d2a 0xd041a1882d1152 0xba417d40df90be 0x24c450985a90592) (w 0x22a415789010cf2 0x229c54a874a84db 0xb2644f8291051e 0xba61468be71811)) (q (w 0x1b5c17482c90cb9 0x182c2e085d904da 0x37c1ca89bd060a 0xcfc13e88ad105a) (w 0x37e42f83410686 0x22941488b530cb9 0xba42bc857d114e 0x6f44ce888904db))) (q (q (w 0x37e3db88ad01be 0xfbc256841d1149 0x49409c8c1d113a 0x24c4509832f065a) (w 0x9b41c988890d22 0x1edc42f80df04fa 0x22b441688a9055e 0x180c298859881bf)) (q (w 0x14144fe426d92fe 0x229437483ef03da 0x16b407c85450c3e 0x12b4037844f02f2) (w 0x3074114889d04f6 0x4940988139026a 0x24c45098c07065a 0xabc3f188751202))))) (q (q (q (q (w 0x2a2c56142c99152 0xe4c17f89bd0bde 0xb2434886d70722 0x20b4305897f043a) (w 0x12b444e421d90be 0x16ac0928139089e 0xb264988a13065e 0x9b4174c56d0c19)) (q (w 0xe4c4de8a8b114e 0xb2434886d70722 0x20c456821d0b82 0x20b445482af10be) (w 0x15845ab421d908e 0x15f44de88a7114a 0x22244fe80bb0af2 0x87444f81bd133a))) (q (q (w 0x20c45687e310ea 0x211c454882d10be 0x2ec19f85ae8177 0x211c06f8083115a) (w 0x87603187b70106 0x24a42b6858f114d 0x9b63038491113e 0x1c445285750511)) (q (w 0x19640e885530ce2 0x18341b6824104ae 0x74627887e31142 0x864144c6eb03d9) (w 0x15b445385750aee 0x17042ec85a903a2 0xc0407a80f904da 0x2b340bb89bd060a)))) (q (q (q (w 0x1f8c45083910726 0x1c2c36e8083115a 0x189c49886910d0e 0x22a4157832f0d16) (w 0x1e4c1a28127105a 0x8740e8c84710be 0x37a10ec0630f6e 0xcbc0938793042e)) (q (w 0x9f41c986911262 0x37e3db885f115a 0x16bc49283690589 0x24c41978139113a) (w 0x211c4de83910d22 0xaa442f8083115a 0x229c1dc85b6842f 0xda4162856d01ae))) (q (q (w 0x85c2e98af90c16 0x2ee04188ad0176 0xe4c4de85d304d9 0x24c436e86910722) (w 0x744093832f0d16 0x211c06f80bb0f26 0x1edc42f8083115a 0x182a05dc21d0552)) (q (w 0x184206fc2dd05c2 0x324170816d080e 0x74616582c701a6 0x34c064840702d9) (w 0x18342d8823513f6 0xd143c981d10c16 0x211c10e80bb067e 0x2ee42f8083115a))))))))) (q (q (q (q (q (q (q (q (w 0xaa415780631151 0xe32031c82d108e 0x1edc2f6827d14b6 0x746416876f060e) (w 0x17b418382df17f1 0x1edc0e8876f105a 0xcfc2d788ac83a3 0x18c05d885f03a2)) (q (w 0x227a05dc8470106 0x134c26c889d1266 0x28820e8c4b50f6e 0x10c3094217824e) (w 0x2b340bb80f501f2 0x57c126861b024e 0xcbc34586490c4e 0xe4c1c883050602))) (q (q (w 0x20b43f188a110ea 0x85c09384b510be 0x10e3db81d10f26 0x10c1a284db0f25) (w 0x211c03180bb10be 0x1edc1338083115a 0x1704529404390be 0x20e22484ee80c7)) (q (w 0x10a05dc5d30c15 0x24c452f40438706 0x100421041d18d22 0x1b843148a5e842f) (w 0x10e1ba8042843b 0x309a11ac65512a5 0x3d4065424d8262 0x10e02188108197)))) (q (q (q (w 0x7b42d4809d0b59 0x188c34e809d8e2a 0x13d419b426d8c36 0x7b42e385a8858f) (w 0xb12164c6e903c2 0x1bac04e42cb81ae 0xb7e2b0859c813b 0x1eda178c44d09dd)) (q (w 0x11042cf43378bda 0x12e409c8540871b 0x20441bf80428757 0x292402d8a6a8773) (w 0x26ac1d5441d8ab6 0x97c2ab43ab8272 0xb04187444984aa 0x20e0e28082861f))) (q (q (w 0x14363db83831021 0x149e4a88a0111b1 0x14ce472857d112d 0xada2a7c3090f11) (w 0x12e445d42b795ee 0x17d42f3457191ea 0x16aa2d7c7190722 0x190c09f45ab88aa)) (q (w 0xe94240413f8c32 0x30415b45b18742 0xa0c1ca40c1839e 0x2f1a2e8c305056f) (w 0x17d64f487c3004a 0x180607e8adb162d 0x155a301c4b90bf9 0x944f5456b8ad6))))) (q (q (q (q (w 0x26dc01f460593da 0x98c12d8b568c5f 0x192655082848c6b 0xec61d88429157d) (w 0x225232ec575116d 0x1d5a338c57d0aea 0x1a7658a8749085a 0x146a376c1291545)) (q (w 0x19bc3b246f58a5e 0x29b43b4466f9476 0x3cc3b0474b9476 0x1dda3b2c4770bda) (w 0x1f8e3b6876f8afa 0x14ea408c00f17c5 0x12ec550453b8ace 0xebc253482d96ce))) (q (q (w 0x1bb625d86ec908f 0x22263ad83090e81 0x1f221fac3f50aad 0xd54477489f9462) (w 0x4a445b48a58f3e 0x130c35448ab8f3e 0x19263248038915b 0x24ce445812f0f21)) (q (w 0x25fe28184ff0bc5 0x227644e80fd105d 0x5aa4d5c4b91009 0xb8431949bd80d2) (w 0x27f619f826493af 0x5a24dec36b1379 0x1f82074c0e906d2 0x167a3f0c149028a)))) (q (q (q (w 0x190c09e4a218a5a 0x6c439c413d8c32 0xc242f446438352 0x153e2a787a29463) (w 0x28ee41583091131 0x294e49c830916d9 0x3c00580110dcd 0x2c00886e48dcf)) (q (w 0x6a43c84a5b801e 0xabc22a85ac94db 0x99603482649517 0x2a8e47484b91169) (w 0x9861b7826102cd 0x12c21b7c3f90e69 0x6443c644b1889e 0x2b6e0a387d89587))) (q (q (w 0x95611182551021 0xe3e3198011071d 0x2bde0c8819b0e71 0x206657b88190e75) (w 0x1e5a57bc1911599 0x6444164b15831a 0x1de40d7886a905b 0x6740cb876896d3)) (q (w 0x6740d78760978f 0x3c00587e897c7 0x13143d147e98022 0x1e44262889a980f) (w 0x301e60388f49813 0x29aa606c3ef1219 0x22f2609c12500de 0x24fa60bc8590272)))))) (q (q (q (q (q (w 0x2c5ce4c198776 0x2ca4424400b801e 0x26641fe859c973b 0x2b344858794983b) (w 0x30960ea855a983f 0x2cf247bc3e911ed 0xbac3b24b3d812a 0x2e3e0f58b8e8ecb)) (q (w 0x2d625cfc501173d 0x64417e4b598a02 0x288e0e78a2285fb 0x199a376c1910dd9) (w 0xdac5a846678352 0x309e12c881096a3 0x1e2a491c12f1245 0x1ce2614c849097e))) (q (q (w 0x2b3c3b04c2d8326 0x1f240c587a4959f 0x1f0c0c5879e9867 0x13bc1fc8b10986b) (w 0x2b3c0c58c2c986f 0x30e62d88874985b 0x30ee3cd812f1165 0x225261ec4cb09dd)) (q (w 0x23ee47d88db0afe 0x3106472857b11b9 0x310e474857b11c1 0x3116460857f1119) (w 0x1d4a623c57f1135 0x1eea624c0750afe 0x206640c874f162a 0x2c56428857b109d)))) (q (q (q (w 0x312e3cd857b0f39 0x3136459857b1169 0x22ca61acc350ef1 0x8a41984c4f8972) (w 0x155c135842098a3 0xcbc5c480a884d7 0x29ea629c931131a 0x117c2544c5588be)) (q (w 0x2d761a68b5c98af 0x2daa62cc3bb1521 0x15f44484b6b897e 0x311e62388e098b7) (w 0x2b3c3c0819f0e75 0x15dc427419f985a 0x15dc4604acf90a6 0x2fbc3dc4c2d918a))) (q (q (w 0x66c54a4c5d864a 0x23b42bb88de98bf 0x318e0ea855898c3 0x31965e38be30f61) (w 0x1b7a0d6c1ad0e89 0x180a633c6e50aee 0x208a109c4b90426 0x2b6a634c3ef0e3e)) (q (w 0x1ec40c8878d0286 0x12d4081414d829a 0x40e25984af089e 0x48a0d6c1ad0ed1) (w 0x42259c0e30372 0x136c4de816906d2 0x1ec24dec0e3007a 0x2eec47d4ac39586))))) (q (q (q (q (w 0x245c1894adb8a4e 0xc4e37086db0d36 0x139c2c7858b1709 0xdfc01143138626) (w 0x6a40ce87808b17 0x6743da41a99586 0x134c2564ac390ba 0x219c0ce87be970b)) (q (w 0x31ae0ce86d49777 0x5360d4814d0286 0x21a2635cc6b0fb1 0x15a636c8670af6) (w 0x15ec009405780be 0xc5415b46df8dbe 0x75c5268730856f 0x7960ec81d503ca))) (q (q (w 0xb52398c43d1001 0x15fc4224c6f8b86 0xedc42e4c71909e 0x31ce13e8bda876f) (w 0x107a46ccc5b11b1 0x13143c64c5b887a 0x90c4ae4c7590e2 0x15ec2bf889298ef)) (q (w 0xe0c01148d991b2 0x2d265a487be98f3 0x31ee06980d50b7d 0x6be0d881af0e6d) (w 0x31f63e0833d0f69 0x53263fc19d15f5 0x1d120a3c1a9028e 0x536321878d034e)))) (q (q (q (w 0x69e34283470755 0x190e559836d0c15 0x32061f789f51535 0x291c48683bf09f1) (w 0x1db2003c00707de 0x159c5ad490d832a 0xb0423185be9907 0x55e00681568583)) (q (w 0x2c42642c3eb0951 0x122c0b04c8787fa 0x32265088a5e82c3 0x16b20abc3f102ad) (w 0x2a12508ca5f1422 0xf944cc8c8b8ac6 0x7fe07581fe991b 0x2b4219bc765066d))) (q (q (w 0x9ac2ce4c8f81d6 0x324e1fe84ae9923 0x60264ac56d170d 0x170c09d4c9798aa) (w 0x7646314c9986aa 0x326e2958b2498c7 0x209a64ec4030aa1 0x15e4471474b8e96)) (q (w 0x1a441c84c9f8ce2 0x1ff2650c3311262 0x1a4432689c113de 0x63c39c47fd9202) (w 0x4e424f47398332 0x329603a875c9947 0x329e48586cb1945 0x1dcc1ec817f0f75))))))) (q (q (q (q (q (q (w 0x22320bfc8311186 0x67443443d99586 0x6744304ac39186 0x32ae14b80229953) (w 0x1f02654cca90f71 0x270429a4cad9586 0x2f5c3488693131a 0x135c18b89331942)) (q (w 0x12341a388990eda 0x226c445885d0916 0x24ce25a888d1126 0x1f3401182970e89) (w 0xc9413e8bdb0f62 0x21c41a283929943 0x1a6c32a8ca10f4a 0x9f4192833d0da2))) (q (q (w 0x8c14b874c867b 0x21845f787fd0f9a 0x1d52650c7b9117a 0x1ff43e68023052e) (w 0xcf43e088e910d2 0x1f7426b8ca1064a 0x1e4219ec4b509d2 0x123426b876d0342)) (q (w 0x1e523fec88d10ba 0x1ec2650c7b9031e 0x62e3c687690316 0x1f7426b8cab033d) (w 0x1f720cfc4e9091a 0xce42008caf9956 0x6543af419f833e 0x32ce2028b1c9963)))) (q (q (q (w 0x24165fc80ef1209 0x6bc3b981ab0e9d 0x32d61ba8022835f 0x32de42e857d10d1) (w 0x32e645a857d1115 0x69c65dc69317ad 0x22ba65ec88d1476 0xc2465d4cbf9952)) (q (w 0x230c41b88e7034e 0x8c1bf8cbd0afa 0x32ee20087dc834f 0x32f642e857f10cd) (w 0x3306445857f1165 0x330e09c80891945 0x69c1ec857d1585 0x2a120d3c605196e))) (q (q (w 0x112465d4a85880a 0x327c4494cc587f6 0xbe2338c671193f 0x222a185c30b03e2) (w 0xeaa663c8b70af2 0x332632683ab8d0a 0x24ca665c58b105d 0x67c19e47fd8ffa)) (q (w 0x31e433884dd0ffa 0x63c658419f9966 0x101438b88fa867b 0x67e65a819f09d2) (w 0x67c6598c79034d 0x19c20cfccb31972 0x1004659819f1702 0x69e2bc88ec833f))))) (q (q (q (q (w 0x8a274c19f11b1 0x155c3ee871784d2 0x10040cf84e911f6 0x67e65a83fb080a) (w 0x23a2274ccb510e1 0x23ba3fec89b0afa 0x32cc62349338af2 0x1d220cfc19f0ffa)) (q (w 0x32c642e87b50332 0x218c3cb818f0f75 0x15f44614ccd8352 0x26bc0ba4ccf911a) (w 0x3346188861a935f 0x218a669c07f18d5 0xcba0d6c1af035a 0x203c3c841af864a))) (q (q (w 0x12845f98cb7082e 0x1b5c32a898d18fa 0x333466784e30dc2 0xc245c34bf3864a) (w 0x2fcc45d8861105e 0x9f46668801163a 0x12d41c1837f0fba 0x21725f9c4050802)) (q (w 0x2fcc0114a6d94da 0x67c26d819f09aa 0x25364a6886a97e7 0x23ea63ecbf30ce1) (w 0x2fce5f98c7d1966 0x31f646285791119 0xe5266ac579116d 0x32d45f94cd78cde)))) (q (q (q (w 0xdd4666817e97e7 0x122c011837f0706 0x162c162417f891e 0x27342db82dd08c6) (w 0x164194873509ee 0x1014200819f0ba6 0x10b45b44cd997e6 0x138627184e114da)) (q (w 0xc940d78b89093d 0x1b5c4c686e10c52 0x138627080230706 0xcfc0bf848f19b2) (w 0x67c5f985d300b2 0x332a0bfccb5096a 0x1b8434d8511060e 0xcfc25a886109c6))) (q (q (w 0x68c0cf85d300b2 0x22bc24787710f2a 0x68e5f9848b02fe 0x222c0d1802d19a9) (w 0x136c0cf8bf302fe 0xae4345417f833e 0x8a416e83310b76 0x14c42ab8a0d063e)) (q (w 0x4bc19f85d312da 0xecc29183d48347 0x86408786a90856 0x68c46283930722) (w 0x19140ae80db01ba 0x4bc0d08c530d22 0x1dcc3cb88c110c6 0x22fc43c87eb111a)))))) (q (q (q (q (q (w 0xcfc24785d30916 0x4bc04480a881b7 0x61c0c489c90f1a 0xa9c11e807d00b6) (w 0x1eac661821f04d2 0x8a416e85bb089e 0x155c506827d1732 0x25b416f85310aa2)) (q (w 0x138419f85d30652 0xcfc24785d301b6 0x10141fd8cc1196a 0x12d465980590802) (w 0x5fc5f9819f0ba6 0x214203ec19f09b6 0x214a044c8450afa 0x1e0206dc8510aea))) (q (q (w 0x62c19e87610342 0x1e940c7887081bb 0x576134817c821f 0x8c1bd807d0111) (w 0xa741518aec82fb 0x61e1bd802282ff 0x14720c5c1f50de9 0x31c20cfc3c103fa)) (q (w 0xdec03e817d1966 0x69439d407d8046 0x6743e3417d8f02 0x1ce40be41a19192) (w 0x68e533889882fb 0xa8e44c857d11cd 0xa9e5b58a430e05 0xae620b840d161d)))) (q (q (q (w 0x1b5c0bb841309c9 0x1284368898d0caa 0x7bc13d42b98572 0x5e417c827d00de) (w 0x1a6c32a8681072a 0xf561ba881e8767 0xcdc3d6440d90da 0x11045b043378bda)) (q (w 0xa54011442b8916 0x2a4c2ea838e89c3 0x14461468022871f 0x11262b284490b39) (w 0x2a2291c9b30901 0x242c1b045ed9322 0xdcc021436182ea 0x1bd603a81788c8b))) (q (q (w 0x207a39cc06702cd 0x26fa3d5c7c50706 0x240c5eb48bf888e 0x1a445ed49b392a6) (w 0x28cc4818176937f 0x49c0bb4a0d824e 0x11b4061869e9487 0x11cc05b869e8187)) (q (w 0x1a7e2308ad088e7 0x97e39a825f1579 0x5d22b2c56516ad 0x5d2533c24d0c4e) (w 0x2de0768111016e 0x1eaa076c44b0155 0x45c0764a6d833a 0x45e536840c81db))))) (q (q (q (q (w 0x1ea536c3af08fd 0x63c3d5407b89b2 0x45c4638b7f0f42 0x1eaa08bc3d510da) (w 0x21b408b87590332 0x19540bc411787aa 0x173e38985ce87ab 0x2dca389c0930dc5)) (q (w 0x29443047ab840e 0x2da60c98768961f 0x2942e189b90bcd 0x2dce220825e96d7) (w 0x5ea5c4c5c30bcd 0xa440114bf38a46 0x32ce093860098a7 0xabc3004ccb855e))) (q (q (w 0x336636284a699ab 0x120266dc4550945 0x322454e44338866 0x1b2e36584a29913) (w 0x8a66ec52b00d9 0x1cd45974cdf812a 0x29fc0114ce1887a 0x3396157885299c7)) (q (w 0x1d2a673c08f0045 0x12d424e474b8cde 0x2f065e086c099d3 0x2f92675c58b104d) (w 0x1b2c4a94be58ade 0x14442ce4ced8272 0x212c396879699df 0x15ec4614cf190c6)))) (q (q (q (w 0x33d62b08b5499e7 0x293466282570c19 0x6544824cc58ade 0x28ee51d885c920b) (w 0x8ba67bc0f108f9 0x91402883e10b66 0x2d34199832f0946 0x16b4387870d0c52)) (q (w 0x13d447d42458272 0x12fc2a045b38ce2 0x33e60ca8aa68a83 0x167267dc18f0f21) (w 0xec0584cfd888a 0x99c2864cff810a 0x217c1b8864484cf 0x135c5e5426784ce))) (q (q (w 0x191625c84e28a1b 0x3406035844b0165 0x10a171c2e305c9 0x10fc5c64043830e) (w 0x2e3621b84e485cb 0x1872681c4d50105 0x176402c4d0585a2 0x2e861088ba080b3)) (q (w 0x108a683c1bd0a19 0x14f42504d098b1a 0x26c401f453d8bfe 0x192a685c4550d9a) (w 0x2d4c41f464b8d22 0x1f763ee84ee9a1b 0x5c12582d71449 0xe5405b8111041e)))))))) (q (q (q (q (q (q (q (w 0x3342107c179022a 0xe4c1c8827f0506 0xb5e21a87e48497 0x1cb2512c3fb0841) (w 0x141c2d64cd1831e 0x19dc35582b31716 0x4e409b88090c2e 0x11f407b80fb007e)) (q (w 0xace25383cb08aa 0x3012107c20f0721 0x328443043cb868e 0x17ce22185f28a0f) (w 0x129c23f889d0f71 0x215c18488408c2f 0x17ce2f980228cef 0x20ec3e281170509))) (q (q (w 0x22dc09c88528d57 0x2f1e5e388629717 0x11fa5aec99316b9 0x26a45eb4c05935a) (w 0x10fc2114ca197b2 0x2372687c08b0776 0x8fa688cd0f0aee 0x9ec02b82590a9a)) (q (w 0x16741dd82031a27 0x21c21084230b3e 0x34444758445052e 0x21e045837f06f6) (w 0x2cca101c44b0b89 0x1e8445c8d1187d2 0x49409c85331a2b 0x1dec18389050cce)))) (q (q (q (w 0x102c245848f118e 0xdfc41d8c790f8a 0x207c1ba886d068e 0x346620c847e9a2f) (w 0x3f448089b70d56 0x23aa68dc7c51076 0x139c213842d157a 0x9f43bd8491118e)) (q (w 0x1a4436b8bdb17f2 0x22a42bf88dd1a36 0x21b441d83471a2e 0x1f1440f837506fe) (w 0x3382216c11718f2 0x95c2a9477b8ac6 0x136c479486d8c1a 0x27ce42a89f3068e))) (q (q (w 0x1bc670c9411151 0x1f1408b89531292 0x10044cc4d1798f2 0x2c5c60986aa9a37) (w 0x22e41f78d1b1152 0x24041bf883b1a2e 0x225c40f88e511ba 0x15e42ba85770d22)) (q (w 0x1f1408b89f30726 0x5d24f9c85518f2 0x49422783af0a46 0x304e25784a9084a) (w 0x34761f7857511c9 0xdfc41d80fd1826 0x8c63c87c5022e 0x34744114c1393e6))))) (q (q (q (q (w 0x207c04780930dc6 0x225a371c9f31826 0x1b8e3718c138af2 0x208c53a86370e25) (w 0x239446e83ef0776 0x22a42ba8577103e 0x1b8e60989f30dc6 0xe4c479833f17a9)) (q (w 0x345c480869117b6 0x239446e837f1076 0x45c2ba8577103e 0x304c37188b910aa) (w 0x24a446346e393e6 0x23761a081e08e27 0x49409c89591171 0x1ab24f9cc790f8a))) (q (q (w 0x1ab663c87c51202 0x231c2218a6d0845 0x2c5c32789b10d5a 0x22c45480fd13e6) (w 0x15d444b88e5010e 0xdfc41d85790b1e 0x1b8c143881f0eb2 0x215463c87c5022e)) (q (w 0x108c0188d12810f 0x22c5f88cfd0842 0xc6222837f052e 0x1ab604388eb0046) (w 0x2762371c0fd19c1 0xc2447988f10ada 0x25dc4fc8347118f 0x1f1408b8c410dc6)))) (q (q (q (w 0x10f455e48e598f2 0x23c24ecc30911e2 0x146428f852b0bd2 0x276417c81ef17e3) (w 0x5e432789170cfa 0x31e43e281170dc6 0x23ac472827d1882 0x231c1ca48e589f6)) (q (w 0x29aa463c11717b6 0x5d445c812507c6 0x1b8c08b89011a2e 0x186a609cc790f8a) (w 0xbdc1a0867f14ce 0x9fc4ec8a230722 0x1a442e888c704fa 0x1c462086e31826))) (q (q (w 0x234c44188e500e6 0x31e43e281170ff6 0x9340bb48e591d6 0x2fc46204a6781f2) (w 0x27646204bf189f6 0x195453383b293b3 0x9fc1a087230c36 0x27641ca839117e2)) (q (w 0x1fec46988830ba2 0x20ec63c87c5022e 0x28e445447fb86fe 0x1a4448086ab1882) (w 0x9c413b82790ff6 0xdfc41d88e500de 0x215463c84fb0046 0x1ab43ac808711d6)))))) (q (q (q (q (q (w 0xfbc59987a084f3 0x5dc45c8125024e 0x31e43e2811712a6 0x142a355c6911202) (w 0x20ec356c6e309f2 0x27cc40f817506fe 0x1a4448086ab00de 0x1aae63c87c5022e)) (q (w 0x1b8e1f982390ab5 0x1f1408b86ad02e9 0x1ab61bf883b18f2 0x231c13e8b7d04f5) (w 0x20ec27c85150a1e 0x1c4a13dc50b06fe 0x9ec21184270882 0x207c35689010dae))) (q (q (w 0x27cc3558c790f8a 0x215413c808711d6 0x8c13b854a84f7 0x21c475827904f6) (w 0xc2421688f084f3 0x10b654b88b884f7 0xfe41fd87351755 0x293427c85610aae)) (q (w 0x2d5c27c847a8a2b 0x22e2355c2df0ac2 0x179409c85c10702 0x1a5449889170662) (w 0x23c418483910d22 0x147c67a833f0d56 0x8a41348b2b05be 0x31e43e281170a2a)))) (q (q (q (w 0x34521c0c37f1076 0xcc40928139024e 0x8a463c87c51262 0x1a4413d8bd68a2b) (w 0x254c216427b822e 0x31e43e2811700ea 0x1d6414b8202822f 0x23cc1a38515022e)) (q (w 0x9ec44b89010702 0xdfc41d838111e6 0x14cc011889711d6 0x103442a808704f2) (w 0x45e1f7841c810f 0x1982101c66b045d 0x3bc4fc4279819a 0x6f4277427b860e))) (q (q (w 0x6541cc438189b2 0x70c059440d860e 0x3f42918284883b 0x1eec0ca8bc6885b) (w 0x180a28acc650ee6 0x2072299c3931312 0x2c3c42f466186fe 0x1ab644f87ba8d57)) (q (w 0x10c634e84311189 0x97a118c2310045 0x1bc1ea469d888e 0x1d66079847e8e27) (w 0x8a3fdcb5d1599 0x110418d481d8526 0x328c2d286029077 0x274c4e0832f0b4b))))) (q (q (q (q (w 0x254c09c864d0d0a 0x22c21146038972 0x11e6227847890ab 0x167a441c90d0f69) (w 0x58461b45318a62 0x2140114161987a 0x227e0498022912f 0x18ba454cb851999)) (q (w 0xc8c1cf462f889e 0x6343a248b9853e 0x231e0be878d0f62 0x22e2472c5d30b6d) (w 0x101464341c38386 0x7160e285f29173 0x323213dc19504f5 0x73450c45f38882))) (q (q (w 0x23c60c78a0c91d7 0x60227fc4ff1741 0xe94061490d8922 0x185e23b86168187) (w 0x325a076c1b901d9 0xebc24049898916 0x27ce528847c93b3 0x27e630584051685)) (q (w 0x1eea506ca550f59 0x108226fc7b109be 0x4bc3cb4a198806 0x294622a8a36949b) (w 0x1e2a52acca50f91 0x12d426284af1316 0x4a415c44c58936 0x18ce06f86329317)))) (q (q (q (w 0x2142533c3751585 0x32e415c813906f6 0x1e72561c0230afa 0x2b0c55184bb16a2) (w 0x32e4338802314ce 0x2552533cccf0afa 0x165a561c3471992 0x158c23d859d04aa)) (q (w 0x3bc41742558ab2 0x9840b44b0f8ee2 0x1d9c18b885684c3 0x1f2434187b09657) (w 0x2112341c7b90f5e 0x2d763da888b0272 0x56a5becc010479 0xb0c2df4ba1948a))) (q (q (w 0x1540ad42c388c6 0x6240b58ccc978f 0x6860d0886e97e3 0x2092600ca0d0f8d) (w 0xc2447646778cee 0x2be2609c83910d6 0x2f5a131c0bb04c6 0xd1c4824c378612)) (q (w 0x1f0c143873a987b 0x226a341c6830f62 0x40406c4c418972 0x1e2c1aa8858990f) (w 0x175c4bd49ef93de 0x1dfc32588ee991b 0x3106620888a992f 0x328e44c857f11bd))))))) (q (q (q (q (q (w 0x2dba39fc3470e7d 0x156a5b7c01f017a 0xcca613c551184e 0x115415784a31322) (w 0x21ac2bb8866994b 0x33862bb88e09993 0xabc4794cfd91de 0x23ce1988333068e)) (q (w 0x344e41a80fd0f7d 0x1d3a589cb130045 0x5343cb8863034a 0x6961488530829b) (w 0x309c298c5d51681 0x35406989749683 0x139c2148c0e9a2b 0x90c4754d1789c6))) (q (q (w 0x3476197832d009a 0x6be3c08345035d 0x2bd268fc4db05d1 0x1452690c28b051e) (w 0xfec0414d2386ea 0x2cf40114d2583f6 0xfec4ff8cba9a4f 0x27b42fa80230882)) (q (w 0x264452f4025804a 0x1ebc1a683250152 0x122c3db818708aa 0xabc15340a98f02) (w 0xa9c0c387ae854f 0x1ee425a80a90f8e 0x1eb426b87810992 0x1f242c580250f8a)))) (q (q (q (w 0x122c021402589aa 0x1ede1b88c008153 0x1edc1b886250f61 0x1ee43d682a70f5e) (w 0x135c3c087c90992 0x162c3e284d50f8e 0x15fc58687b48c4b 0x1efc245840107f6)) (q (w 0x189631287ad804a 0x2a123dac02513d5 0x1eb401287b50882 0x20e2012c6250bea) (w 0x15fc3b6462586fe 0x1b2636484a08f5b 0x21a441b8a4b11cd 0x1ede2be879c8f6b))) (q (q (w 0x1e2a3e2c07f0045 0x2fbc4248129064a 0x24de49b81748253 0x21723dbc7b70f21) (w 0x1df24c8c791068a 0x1d324ffc86f17f2 0x2f82525c8610332 0xa445a34a858afa)) (q (w 0x1e7c2bb879a97df 0x1f0c0c7879e9a53 0xabc4b987889a57 0x25ce2d38a3709e2) (w 0xc5c3c483730f19 0x220c42e4a37861a 0x11fc20789289107 0x240436b864f1362))))) (q (q (q (q (w 0x24a60048b38881f 0x21b23afca370ebd 0x100c55e486d8ad2 0x13d463d4a3796ae) (w 0xd1451e8cd09673 0xfec4cc807c947b 0x15b430684cf1a5b 0xf4423947a98f52)) (q (w 0x2bce1dd8af29a5f 0x34c608081050fb1 0xcc2699c2770045 0x227c65e46cf8d9e) (w 0xa6014802b02a2 0xae02a81450fb1 0xac44fca691979 0x1f1419c4d358052))) (q (q (w 0xedc675806f085a 0x339c28284770f62 0x11943ec8bcd099a 0x29bc0148d35089e) (w 0x339c65e43b78a0a 0x119444f4ceb8a0a 0x14140148ceb0fb2 0x34d653d8ccc99d7)) (q (w 0x218a69bc5051979 0x240436b84e30992 0x24f425a8d351486 0x11940aa88411a6e) (w 0x1e3467580550fb2 0x1ec4014806f076e 0x15e443543b794de 0x7d457d8acb19d7)))) (q (w 0x21741e1809905c2 0x2ce45348aaf0b7e 0x13d452487d908ca 0xa423b83b710ce) (w 0x9994de 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(3,599234011486632664189098901639),(5,98967590600871),(7,98967590600843),(8,98967590600851),(9,1053922586415644778),(17,174),(18,123709890478110),(20,8966176071297988091968),(21,66195772880775615028969536),(22,139104932995265),(24,1085481322133446801),(26,1139547611231641815),(27,37783396492972694723559456),(28,1490998),(31,1540278906819895327),(33,14362787926),(34,37782510941170765541015584),(43,114363102224523),(44,139104932561077),(49,1139543212648267893),(54,132506923630817),(61,1139534413400637597),(62,1094496220117393614),(64,113809252556943),(65,123709823328401),(67,16241868914),(68,128656686399546),(70,34759975013172765759053838),(72,851278747542053002),(75,515045625596326953934933082138),(76,73450914497697246960345152),(78,8276139231400080858977336694308914),(82,1540294300586926102),(84,136904298643542),(91,86448526531346436739768339),(93,1139547611231649980),(96,282270278373146871828672757766),(97,247616118444865889210602700806),(98,916177787583101432530488442964),(99,8117414157133615882380),(101,117570471175457090184601610),(109,131957100331066),(110,864778000343957537),(111,139102986346675),(114,1044962122311000233),(116,76472675473257231524511897),(118,596734554919356978718689050764),(127,4612231017211802427484),(129,66196141802114400741752854),(131,1139544311555596466),(132,8892389116448727556303),(135,9298023790048297885727),(137,1693422187489157224),(139,1058470171944542347),(148,8043618172539943247899),(157,37783211921949166198521888),(158,1338782645162543749576811622776838),(159,1825580289944514897476308764278790),(163,58035339135439730027274273),(166,1008911880117420065),(168,1094503917571063974),(171,8929210537655454359691),(174,133605763719339),(176,9335142496116680646816),(178,792729752825061391),(190,711654512695713825),(191,8892168412026620747834),(192,1139547061408850145),(193,4464634536726974890016),(194,1040449725315375251),(195,187),(197,1121523314097250473),(207,1040455773166362759),(208,9150593972440189042721),(209,9298276038911934242894),(210,1121528812326477993),(211,136355548954703),(212,864778000343506977),(214,1008911879848984609),(215,777474102996887604790609461278),(217,36574286205931623916429337),(219,1089994819580379343),(225,869298093518168209),(226,123708950913169),(232,11843327642267988451354),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(240,14905419600110310195234),(241,92918531571846),(242,74962367019223544285446278),(246,194620672491619),(249,1324114368224616454),(251,1058466322915647630),(253,1013423729169260689),(255,1040449725516537879),(256,819750800968704134),(257,1819512526527094794),(263,29233222134314315883381309761762851770956257607690),(265,4612208489316584226848),(266,10884029392041627942946),(267,121509928059022),(268,123616834470152191827386402),(269,129206576603278),(270,13023919262985399754778),(271,9335174030106943537182),(272,62871485144761566481203340),(279,1342130966025822218),(280,15772000427),(281,139104597410001),(282,15975290227836303171598),(283,1062978718233223343),(285,1670904189016703036),(286,837765199746654346),(287,1053944578930204810),(290,2332739577330310856690096788619295),(293,7870367244415686452791706793541649),(294,117570471193471488694116358),(298,132506923581620),(303,1121528813870252205),(304,5111711971772808855189187672096916),(305,1139547611231649965),(306,71333560125763489681875089),(307,14362001441),(309,71335294263840300300902575),(310,4125806661722910743014263376384913609589063714),(316,120960977133715),(317,2398324453952106733582),(322,10551929453568162258958),(324,224307486441571),(336,963853886832238615),(337,136355147006072),(339,37783396492986988307603485),(345,4126103387115895442750059039794824370305884187),(346,11289920813158069854226),(347,11806461178465904492561),(348,29319845736435318991872026),(349,1058472916629209118),(351,4243192539750297124886),(352,1094498968694874259),(353,1094498968694907027),(354,837769598330101906),(355,9335174031210683621558),(356,549957784193497929607120731413282958934050),(357,950361788171845811),(362,4612208489316651335712),(363,117269494288329120636485649),(365,1094507216374653147),(367,1139543212648169648),(369,136904768463029),(370,120410415964302),(372,139104395952316),(376,1085491220019675281),(377,1441249191900184608),(382,4612122900030191558685),(385,123617129618052973334986786),(389,11437526317883373985814),(391,1094498968963309715),(393,4464621025926280839200),(396,1139547061408899291),(397,139103322112160),(399,1008905284121591904),(402,711654509138894875),(403,27808651550416138681237526),(411,963870386419859479),(412,1008911880251637793),(413,1139544862318485692),(414,702645109115854879),(428,139104932552885),(432,86445058993852977741291542),(439,1121528814205984971),(446,1139547611231781083),(448,1139534414742790297),(453,1139547061408899297),(454,1085495068646301872),(455,75264598406563865883410600),(459,1117025214175772875),(460,16926990841650492131713038),(469,1032515439619671655611281924127),(470,1805998431794692162),(472,3579060206902842753046),(473,8782716688776668839248514517295126),(476,14362820694),(482,8486470663288824971407),(485,309512818472836928721450778650),(490,1950076232918024206),(492,8265069192108837552161),(493,5050916748228279694518374927654944),(494,14020088512500852293692),(495,1486246157188972619),(496,1486246156383641610),(506,1062978719373934731),(518,2398324455051618361358),(519,86744006617556545591042070),(526,62871263855890825760309384),(533,9187564042676491477199),(534,26297162157928485549760526),(536,1080987069696835665),(537,1670883296013762582),(548,1085496716772851885),(552,176478126571552),(553,114852565094406981989965883),(556,34759975013187609233186838),(557,12470404365078758055954),(558,12470512453668838203410),(564,1121528813870399654),(569,2028471238975573999544143318171654),(572,188030649032774),(573,129758144512209),(595,1540294300586926150),(600,990912328102002771),(601,55616380669045303061651592),(610,542278794823679445675146977338),(611,307039356319764441765111152668),(623,554655171868777356802237136926),(624,16174817457),(628,16912449600),(629,128656686366774),(633,1139547061408899292),(635,15705358563),(636,16242229475),(637,16242262243),(639,277330306866150144393750085666),(643,8043645194137707954209),(645,132506923581647),(646,132506251952285),(648,16174686381),(650,1008911880251703329),(651,8523413684433464967302),(657,1292580927314640918),(659,16108044518),(660,13282160193960348811304),(664,1121529913650462901),(665,309520072249192106574746091552),(666,7708172341677700124820318760296474),(667,9150666051479267508390),(669,139103993192618),(670,940939006552453628518105317402),(672,1032515441575152628214060523546),(677,132506923425962),(679,9150404801458388541468),(682,1058470171138973869),(684,15772434602),(687,1639371844329750572),(690,9187564045425672847533),(693,129206173671594),(696,9298276025712023183453),(704,1819515829223211086),(709,183),(710,100067437764751),(713,7896044219949998620695),(722,517286689366230118061172669833153459150879),(725,13651113095329869389874),(727,1020159311048953521964807815200),(728,188022327369750),(729,133606770761934),(730,309514329630138465305336471574),(734,37783396492972694656450592),(738,132506923434160),(740,1035951624051933391),(742,13724918087124272185396),(743,14905527722240192970804),(744,11806208971389213605905),(758,11621863147636018077725),(761,9150670557277851410639),(762,133606770196510),(768,26296202859679909463449626),(769,2535585955985303143781221217329166),(770,133604488495134),(777,14351864145614343323654),(778,936862532081139847),(779,103371201177208933120139334),(780,14647012050793696149510),(781,14315123789751604543522),(782,2312442300355490579888528234397714),(783,14942159955973048975366),(784,15089733908562725388294),(785,15089887040847405711394),(786,131953140301878),(787,3514655),(788,3547451),(789,37782916774058281973399612),(791,1860102650419666975),(792,3481873),(793,1139531664017686696),(794,1121528813870096557),(795,932356186829086859),(798,3449113),(799,3514649),(800,3547417),(801,76473561092630749182853276),(802,1585335794821455904),(803,3416349),(804,55009703875194923723776014),(805,124528251687765580307496985),(809,1013430876330262673),(810,3547423),(811,277328793864097631546246447120),(812,14647165183078376472610),(813,2332739577028116335811932637642784),(814,131956025942106),(815,1783487032204247118),(816,16107626608),(817,3186983),(819,563003284097794077),(822,3350827),(823,1116992773347090489),(824,16108044494),(825,129206643671210),(827,9150449853955188408377),(828,3383607),(830,3449143),(832,3547447),(833,343044507118220237439298888728319677956126),(834,3416379),(838,1693419988129865753),(839,80273610948675),(845,3547457),(846,1121528813870391469),(847,8523382168583599734931),(848,1094503917571096746),(849,1787984033285210178),(850,3252579),(851,1824012830304174146),(852,1837523629186285634),(853,103371201321342812893478934),(854,9298167939323516395550),(856,3383631),(857,3481935),(859,3187027),(861,3318099),(863,9150593972441799458873),(865,34760196396652087761698838),(866,3514711),(868,1445706064028319770),(869,1292583126337929242),(871,37783211921946417352228890),(873,132506923581659),(874,711649014735487006),(878,3514721),(879,1053968766440915078),(881,1058470171138973835),(882,1080944184179867760),(883,810742502202245148),(886,436899193714614294),(887,4464634540575601328160),(888,1116972981198831736),(890,10551893412126692392977),(891,1085497266528444587),(892,1819515829424570412),(894,436892596644823057),(895,1013430323420307610),(896,37782916796576829731733536),(897,11585118278274758623261),(898,15772295338),(899,203967528075320),(900,3416435),(901,3449203),(904,14020088505352482938909),(905,1950137255880548374),(907,1450155),(910,118211392684167),(911,129207784677578),(914,36272091640008665117245492),(915,1044962122311327951),(917,8892344067255361077393),(918,11806208973589243494429),(920,1139547061341700303),(922,1121528814205984976),(924,66496823744058005491163275),(927,37782916774043986778521632),(933,1116998272919207993),(940,1540278906014588953),(943,702645112874147868),(946,711652309847171095),(951,128653061644312),(957,1121528814138736847),(962,123615100291544634567647238),(980,9335147008513139204284),(981,1012672734756945604285275889698),(982,113259899052056),(986,792356587177400500631468638240),(987,128656686153756),(994,9731956875),(997,11806479223652350337056),(998,10551893412126692425745),(1000,1139543210836074669),(1002,837749804301860922),(1004,864771402066083904),(1006,1085491219214500000),(1008,8080601732130087682126),(1009,128656686120984),(1010,1747451636638875714),(1012,981883686357368922),(1014,1008886590141939808),(1016,981902380672598215),(1018,837756402579759239),(1020,129207717552282),(1021,37781108803955435071840278),(1022,138554170261628),(1024,1139547061341700304),(1026,1134987379708313724),(1027,10551947455322220896270),(1028,122407096840658888262115334),(1031,3579078213603831447581),(1032,98967590625448),(1033,139104395591825),(1035,129206509232273),(1036,1008893188419747873),(1037,1544788003871268895),(1038,12953460881),(1040,1085497266528444559),(1041,120960977551507),(1046,3579078225698190778397),(1053,1139543211977072800),(1059,1540340481685938263),(1066,936862535235526801),(1078,1139539913509404845),(1089,7600923336368410181665),(1092,9150404794861318774800),(1099,9731956871),(1102,8043744286519219970071),(1103,71032878391037150408949824),(1106,9298239962829606625341),(1108,626465367804920604102992543777),(1109,8855419025868774957083),(1110,123314123386407213708361757),(1116,133056813555926),(1119,1139547611097522401),(1123,864778000343892001),(1132,15705358542),(1134,1000285777286429109445917474850),(1138,1139547611231699154),(1141,32040223802813787805122570),(1144,19647221500728248306376718),(1145,777502515926371432365142917146),(1147,1090000317608321238),(1148,136355549659256),(1149,16108011726),(1150,126453434687504),(1151,16108011694),(1152,3383583),(1153,2629919),(1154,2398346975798534291481),(1155,11437373169657520209951),(1156,132506990649520),(1157,10551947470165694996502),(1158,1139543762404122777),(1159,113813010653326),(1160,113813010899089),(1161,1589806406348177440),(1162,1292568830941724704),(1163,3449209),(1164,3088705),(1165,36574286156377732552261664),(1166,8264979067335235330075),(1167,8966176093294126874830),(1168,3210102781589172961294),(1169,3579078222949680152605),(1170,1094495670428213395),(1171,4464634536726169583648),(1172,8966153565948462940307),(1173,8486484160886587252763),(1174,2892063),(1175,3088695),(1176,3383611),(1177,138554572243023),(1178,8855148803293056737310),(1179,27808651527870649867649046),(1180,819754099772031030),(1181,1950094376806252576),(1182,1058466873409683663),(1183,1117024664487215302),(1184,127008023109774),(1185,1819510327235371014),(1186,8855419025868775497821),(1187,129206508986510),(1188,86441553801713007995387935),(1189,708131022280062442320593084447),(1190,8855301932278463569979),(1191,120406858768467),(1192,16108011627),(1193,10551947470165694996494),(1194,86441775180659589822799886),(1195,13893157006),(1196,1058466322848104590),(1197,1094477525801844870),(1198,282280554095039643588122443794),(1199,11437526296992653131814),(1200,11806479192865622130736),(1201,10551974489564368805902),(1202,7600896314770914394139),(1203,2629947),(1204,1445688469694595114),(1205,309514328670813196232205615135),(1206,1139543212648366288),(1207,7490080713748104462364),(1208,1013430877135569050),(1209,4125953682149676098323362418033412746221412380),(1210,1139547611231568050),(1211,19647258394216945615552526),(1212,75264524642109965081100456),(1213,1139544860908757149),(1214,9298086833846011830353),(1215,25233924197),(1216,13688047119174080364604),(1217,2892097),(1218,1445708812874547232),(1219,1292586425543950368),(1220,1139539913442287831),(1221,29319845736435318991872029),(1222,3383643),(1223,3579082731498653351962),(1224,7600923335263932358715),(1225,2580767),(1226,37783211917454912755327005),(1227,8265136760946588352608),(1228,1040449725382910154),(1229,123709823770784),(1230,139103322103968),(1231,120960977592474),(1232,139102919450778),(1233,9335065931070697062478),(1234,36574286156372784414244886),(1235,176479737380920),(1236,2629943),(1237,76167713706561583562072155),(1238,12654984380961251581974),(1239,16926990787607296603275286),(1240,3449175),(1241,309512515282083774287235506190),(1242,3210048751038095417370),(1243,3383639),(1244,3088727),(1245,2547999),(1246,626446022704158281875865084041),(1247,15200680102428179562528),(1248,3416445),(1249,131955221053470),(1250,113262583488576),(1251,131955221332032),(1252,3579082717203525926944),(1253,1139547610761887925),(1254,1139547611231699122),(1255,139102919475354),(1256,1094504467595583658),(1257,3416411),(1258,2842967),(1259,134702188298408),(1260,1540340479806816278),(1261,1085494517078286505),(1262,1139544862318100653),(1263,69823804902845401987997718),(1264,9150670557827942441133),(1265,4464634546623385190482),(1266,19647258443765338347929626),(1267,98416425255046),(1268,131957100101662),(1269,126457662914590),(1270,128656686170142),(1271,1135009371148263485),(1272,8486340029205837258813),(1273,5131994359914374330721875517505558),(1274,120410550648986),(1275,9298212941231439749181),(1276,1139547611298947260),(1277,8966135548799832473746),(1278,8707655931444491026493),(1279,792356585627693820366824071199),(1280,16108044391),(1281,8486340030308973068315),(1282,1094498968963571890),(1283,16108044462),(1284,132506722107595),(1285,1135030266030686301),(1286,7084369466306188484638),(1287,1040445877024571527),(1288,284755830743754298146871984154),(1289,3383667),(1290,3039553),(1291,1445719259778662450),(1292,130306021081230),(1293,15906595026),(1294,3039543),(1295,968387732895285383),(1296,1085494517749383337),(1297,2028404386284037923462673126735878),(1298,121509995208846),(1299,1693481561117065272),(1300,1693419988063002680),(1301,9298275992726473170974),(1302,73450582456316567458594962),(1303,7505328435577908255056601729613842),(1304,1693419987324641335),(1305,11806208973588706598929),(1306,9150639008432972570679),(1307,136905372786864),(1308,1040455773166624934),(1309,9150512907648506642489),(1310,19647221536763092773609498),(1311,1040451924875935951),(1312,6863008486290155315225),(1313,10551803340134145040398),(1314,129207784136843),(1315,1058466322848465038),(1316,129207784038539),(1317,8043645186436696907807),(1318,8264843959346414444571),(1319,1666466560019808306),(1320,111830250545370408986271794),(1321,74960116241692341310070841),(1322,9297870661063897899023),(1323,13651108582383788974135),(1324,139102919475402),(1325,1080962878159519856),(1326,139104060407989),(1327,11585073225236054728730),(1328,1139547611231822044),(1329,132506722107441),(1330,206724628684856),(1331,70730425570698808674344991),(1332,1058466323049865370),(1333,986402131404865678),(1334,188029843726358),(1335,12886204480),(1336,8486470663288824971398),(1337,1094495120404332698),(1338,1040449725315760270),(1339,8855274911783164182555),(1340,114363102093451),(1341,129207717552338),(1342,7084252354570109820987),(1343,936862535503962271),(1344,12885426206),(1345,14698561690),(1346,1053941280395296847),(1347,7084401006900703273116),(1348,1058470171944542378),(1349,111829881506892948957519927),(1350,544759813427198308464242081834),(1351,139104597450972),(1352,1085491219147604166),(1353,1099011914909565142),(1354,1585329197751205905),(1355,132506923524266),(1356,139103993290906),(1357,1058466322915647686),(1358,111829918476942290041921591),(1359,129204025663563),(1360,157786428899360),(1361,9298212975316300472413),(1362,8154158991850325925910),(1363,10551929440923711389721),(1364,11437499272096421175334),(1365,3039519),(1366,309504657042854804172140847118),(1367,1099011915513651410),(1368,1292566082363932698),(1369,139104597278893),(1370,16926990841650492131688462),(1371,7600761199081552486428),(1372,4464634519132641361952),(1373,1044962121573064870),(1374,1121528813870252208),(1375,3579060207452397240342),(1376,132505110650929),(1377,601676641603635984366515249166),(1378,16175136989),(1379,106390084321065885076029457),(1380,3579028655864109285390),(1382,10551803340134145040406),(1383,131956831895610),(1384,1040449725517127830),(1385,12765709902292852490266),(1386,32039412249651836778266630),(1387,139103993348315),(1388,139103993348303),(1389,1080990369574109323),(1390,16926990841650492131721238),(1391,3579028655864109285398),(1392,1585320400450560032),(1393,1139543761330290895),(1394,8929282601847367581903),(1395,113262180835386),(1396,26296202859679909463449614),(1397,1121523315976298665),(1398,837768498281513018),(1399,1589839395724034140),(1400,129206576603334),(1401,1085496718316462287),(1402,810742502202261534),(1403,10551974491763392094230),(1404,1139547611231781084),(1405,864790096045736000),(1406,16175136944),(1407,113813010128967),(1408,1058466322915647623),(1409,1121528813870309583),(1410,11585118263981107462170),(1411,1085491219147604103),(1412,1094503917638443174),(1413,9335169526511208620205),(1414,1035945575999725770),(1415,8043600154838469697559),(1416,1089992070801309898),(1417,139103993348269),(1418,128658297012282),(1419,10551929453568162258970),(1420,113808983597127),(1421,307044495029306091031178526772),(1422,1094504467595583709),(1423,1134992874514653275),(1424,132506722246832),(1425,8707921672960638042284),(1426,1044962122311319758),(1427,1040455772629491847),(1428,8264979100320718872634),(1429,9150422813657874776121),(1430,29319845686869884500394006),(1431,1058472370632261839),(1432,1058472371370508495),(1433,120410080518298),(1434,12765561280205473407007),(1435,1040445326933483655),(1436,1094503917570711699),(1437,129207382008018),(1438,932341339932188702),(1439,139103993290962),(1440,9187573052624592257192),(1441,1139547611231781052),(1442,132506990280849),(1443,9335137998015349260457),(1444,128658296782878),(1445,1058472920455184591),(1446,3514715),(1447,990912328102027403),(1448,139104395567261),(1449,1139543212648267957),(1450,139104060317884),(1451,1121528814205984944),(1452,33853944816827836330737698),(1453,139104597410017),(1454,8043708259925788049435),(1455,11584848044704326213661),(1456,1035948325181456591),(1457,9335169526511544615120),(1458,1396214294534086678),(1459,86441553801710807428620317),(1460,7084234306634415071249),(1461,37783396492986990186659862),(1462,1116991675178483832),(1463,262466865149314498217325584407),(1464,8296213655892576140887563882840074),(1465,9187564043226247192749),(1466,614090803705735664514888999083),(1467,284744042757759830836367278102),(1468,1058466323049865373),(1469,132506722107533),(1470,56221766037669437796352171),(1471,15100780689),(1472,1121528813870358736),(1473,13651113095330339184727),(1474,1139531116342124698),(1475,72846488431799445993488416),(1476,1693422187489157176),(1477,8855419042361449373723),(1478,12987016787981905428497),(1479,9335169527061702738093),(1480,1139544860908806301),(1481,26297161982271606736691214),(1482,626470506182420868840662876304),(1483,1288108110657085466),(1484,124806650757288),(1485,9298276039463637147858),(1486,8265123232005697019962),(1487,33853944816845430396043308),(1488,71032730812567764683939986),(1489,931024605758256125913531342870),(1490,10552235715936553009183),(1491,12765709898993713274909),(1492,9298249016208954138736),(1493,1139547061408858332),(1494,9150566931049000927325),(1495,1094504467595583690),(1496,129758144512221),(1497,8486515701484189466785),(1498,1044962120432017577),(1499,1139539913106604205),(1500,136905372786909),(1501,8486367051903113371681),(1502,9335169527061367193780),(1503,1139547611231387805),(1504,1544798451580813362),(1505,1558357077675171922),(1506,103375628089504463476916294),(1507,8043618172539877081231),(1508,1090000317541212374),(1509,132506252443808),(1510,1058466873409249419),(1511,777500098112323837167787278395),(1512,1040418382992457758),(1513,1693488165703065656),(1514,139103993299132),(1515,11806479192865622130720),(1516,11437499272096421175318),(1517,11806479192865622065184),(1518,1139544860908806325),(1519,1139547609687875765),(1520,1053941280395296874),(1521,711652310518341665),(1522,1139543211641249949),(1523,1139539913106366621),(1524,1139547611231748280),(1525,927840490828922958),(1526,1035926881885814886),(1527,9335137998015349252265),(1528,554663635604325655665584472097),(1529,26297162157915291007500302),(1530,133605361377434),(1531,11437373169657520111647),(1532,11806208974138932191257),(1533,94911671576630870917136428),(1534,131956428595296),(1535,131957100642400),(1536,9150449851754554531870),(1537,8486213926217247629345),(1538,34759827362673827502284822),(1539,9298275991627162722397),(1540,9298086840441269624910),(1541,122408351372412926619615298),(1542,71032730817082911062605962),(1543,123315045737123898500644930),(1544,1324114368828596230),(1545,9150666030035837517881),(1546,1324114368224616471),(1547,9298140900131283918875),(1548,9150666051479267893455),(1549,193528878342176),(1550,8892371093253386789040),(1551,86446239585456102966550550),(1552,1058466873409659027),(1553,235851754471456),(1554,8670987639219748421766),(1555,1058470170803470504),(1556,8043618171438351753274),(1557,1085497267669303441),(1558,131956832206944),(1559,8892389113150192607367),(1560,1121530463808970936),(1561,9297870667660967288857),(1562,8855148809893817745441),(1563,96718677800160054364004384),(1564,188030850195478),(1565,8486484144393913065499),(1566,37781330205429360616488985),(1567,9187573052624927580329),(1568,9298140911124588765262),(1569,138554170458236),(1570,126458871267424),(1571,138553901826172),(1572,1035907084434268175),(1573,128658296766492),(1574,128658297274458),(1575,8486484127351483146333),(1576,1414224295265525786),(1577,16174686377),(1578,1094503917168582871),(1579,1094495670428688586),(1580,8892371098751414689994),(1581,132505044336838),(1582,981871590654828571),(1583,1585329197751197713),(1584,136355549855864),(1585,129202415288454),(1586,864778000075071521),(1587,1080990364205138054),(1588,1058470171944542355),(1589,58034269170230913495998497),(1590,128658297061440),(1591,37783396492990289057120288),(1592,126457663143994),(1593,11806713413031996907552),(1594,9298023790046486437952),(1595,2312442299146564760276648040136722),(1596,159),(1597,133605830647955),(1598,131956429406304),(1599,58035080944080237218766879),(1600,1058466322848465050),(1601,139104597401825),(1602,120960977617035),(1603,64987511238522682488291475),(1604,287236849089221411937397956634),(1605,1117025214511497424),(1606,1139544311152943261),(1607,1040449725517127703),(1608,72846488553444474218954927),(1609,130306893635738),(1610,76473450358084070613123104),(1611,8356976741354039034996823241007136),(1612,309521584070553915114117136413),(1613,9187564043226314358990),(1614,129207784579274),(1615,131957100494954),(1616,309519768837001462063827255318),(1617,136354878570616),(1618,284753715308100463677694885914),(1619,27808651527885493341773846),(1620,8043645194133748531233),(1621,16174686353),(1622,8634085138376321482785),(1623,132505983910033),(1624,7600923336367873310753),(1625,215419400557778545337688121373),(1626,193),(1627,128656686448704),(1628,128657491869786),(1629,16175046832),(1630,126457663193152),(1631,8265123235304366096417),(1632,126458468614234),(1633,27808651527886044909617183),(1634,1139543212648317101),(1635,131956026753114),(1636,131956831944768),(1637,284752505349182113926925770781),(1638,1008911880251736097),(1639,128657894522976),(1640,11806208973589243486237),(1641,3894655970672827581642032573849633),(1642,284752505349182113926925770778),(1643,96723215973969593341706272),(1644,1932107468168159302),(1645,12765664862997775466522),(1646,1121528814138876129),(1647,13892837519),(1648,138553901154417),(1649,114363102478495),(1650,8855274888140710928435),(1651,13892706443),(1652,1558366973212639306),(1653,131954280882240),(1654,27506087995559712257204238),(1655,132506990543021),(1656,792349332072929274772731658272),(1657,128657893679200),(1658,1139543212648177852),(1659,1540278906819698713),(1660,10551929459065653248025),(1661,7600761162795520892959),(1662,138554573111420),(1663,62870636662092568835793031),(1664,8892123365033888587912),(1665,139103321661585),(1666,2312442301262406305528384630046738),(1667,132506251927705),(1668,7674777888649905578151),(1669,12802558351145194414111),(1670,72846451592388036992663606),(1671,1040449725315539089),(1672,129207314391194),(1673,8486322015906839584791),(1674,1139547611231117459),(1675,1010265462141132823406800551968),(1676,1540278906618298383),(1677,1040453024387555530),(1678,6368939089060312379133258705018920),(1679,139104395690141),(1680,6641625099887354978334),(1681,1008902534402867233),(1682,1013423727357141137),(1683,113809252540446),(1684,131956831649820),(1685,8855148809891133005857),(1686,8966158072847431033040),(1687,16617236411970822911402467010646450182),(1688,7932964726946336424000),(1689,1400975),(1690,71032472522125234266144801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2404126 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29243ec8b3917e9 0x26442f802909ea 0x217c22f889e85c3 0xb521dbc2e10132) (w 0x12d44318871069a 0x24f469a8a7b099e 0x21042dd83c50b82 0x1e340aa80d3019a)) (q (w 0xedc02a802b0fb2 0x217c22f8a6f0052 0x8a014c2e10132 0x15845d8402b8116) (w 0x1d5c0cc87c280ab 0x341c5b4409990d6 0x341c39b42d58e8a 0xb5616a81950332))) (q (q (w 0x2182170c3f30c6d 0x242c037812512b2 0xede07e828502ea 0x25b21e1c5c31539) (w 0x100425443c599ea 0x210242fc45f07f2 0x4e425143b7876e 0x1ddc2bd8774913f)) (q (w 0x234c5c188a09493 0x13f628184fd1162 0x1d343ad8a510eb9 0x234e52587b89143) (w 0x242a4fcc5d313f1 0x1852525cbd71206 0x9f44fe4615804e 0x21aa4fec3950722)))) (q (q (q (w 0x29464318745152a 0x155a537c6e30045 0x37202bc3f300ae 0x1e4253dcccd091a) (w 0x333419e817d038a 0x10b20bec781070e 0x16ba19ec3af00de 0x16be36389b70d36)) (q (w 0x1e22565c5790f21 0x1e2a5b4c3730606 0x17dc11b855718a2 0x2da43c645f78aba) (w 0x1e643c589ef0696 0x278a5b4c5f10f06 0x1bac60781ed0a4a 0x17dc2fd45258b86))) (q (q (w 0x1c8c38d86291382 0x161411d89728bef 0x1e6c3c385c30a3e 0x2da42fb85e30aee) (w 0x4941bd878b0a4a 0x1e7449e844f095e 0x15d43c3879112de 0x1e3c3cc85790aee)) (q (w 0x17c458f84b50b86 0x13c460c8ae48477 0x284c49e844f0b4e 0x15d438c87910f3a) (w 0x160c69485e70af2 0x8ec3d185c30b46 0x1e8c2f884b51416 0x1e8c3cb80ff0f2e))))) (q (q (q (q (w 0x6de2d181b68477 0x2f400f82b30279 0xb3c24f8973009e 0x115424e80a5094e) (w 0x1e4c0db87950b56 0x26dc4c68a13091a 0x1e1c3c885f90e52 0x1d7c28f85790b0a)) (q (w 0x1e3c3c185e70bc6 0x2dbc24f401f8b86 0x115424e80a5094e 0x1e4c0db87950b56) (w 0x2662027c7910f06 0x13c09ec3e50876 0x263450985790f22 0x34a400f8719136e))) (q (q (w 0x15d43ce823b0b06 0x1e1a00fc7a30b86 0x1c1c2d4404f86fe 0x1e241bd878b055e) (w 0x30643af84f1009e 0x1e443c387a3091a 0x15dc3cd85830af2 0xace3af8b88809f)) (q (w 0x1e043c68309120d 0x1c6415981b5038e 0xace3878a130d02 0x1e4c1e181b70f29) (w 0x6dc159899a836f 0x1e220dbc793055e 0x1e1c3c581b706fe 0x13c1bd85790f22)))) (q (q (q (w 0x8ec00f84b50f0e 0x307a00fc7a30b86 0x3f463483911206 0xefc3c981e302fa) (w 0x1b8c0a88a390a6e 0x27bc1c187810f16 0x1e3418484f506f6 0x1e6c1bf878906ea)) (q (w 0x17c42bc87910aee 0x15d43ce87870b06 0x13e3d1801f0f42 0x13c0bec2730ab1) (w 0x1e1c3cd879d09ea 0x7c3d085770aea 0x3746928ccc803f 0x163c380404f918e))) (q (q (w 0x260c5eb41b78b12 0x8ee63c87c683c7 0xace3aa828710d1 0xb3e0058b9908d1) (w 0x1c9c51c85951a11 0x1004696449d8776 0x1674135823c893f 0x152c1f285630892)) (q (w 0x694011423d887a 0x112663c8bba834b 0x2502253c0ef1215 0xd8c0084525812a) (w 0x33c244401186be 0x17ac2db85bb0a1e 0x152e2ba88e68a1f 0x5e40ba80730499)))))) (q (q (q (q (q (w 0x12d45a985708b2b 0x21e1bd80868b57 0x30322fbc4c91795 0x28408a4117822e) (w 0x21e043881e8143 0x8bc2af866d0df5 0x19b60e3899a8abf 0xb7a37dc4db0c21)) (q (w 0x24c212470199ea 0x1c021dec3ef077a 0x2c642734707867e 0x24044d886d708fe) (w 0xb5c273475f8c9e 0x1a644e486dd0982 0x2bc216bcbdb068e 0x1442af47838876))) (q (q (w 0x263439f84a10492 0x912028cbdb0d22 0xdfc405424988aa 0x64c37a437386e6) (w 0x1cfe097878c8abf 0x1db43c3c5790ef1 0x1e6621d84470f27 0x15ec3b68c590ee9)) (q (w 0x1b41fe87770afa 0xdec3b347a18b2e 0x8c14a8769068e 0x27042fc855d0b3a) (w 0x1e8428f85e30e36 0x2d2c3ba45f98f32 0x15e42bb87770eda 0x1e642fc87790aea)))) (q (q (q (w 0x1da43a58b868bf3 0x30745e582950312 0x162c2ba80230ef2 0x29244cc83fb07fa) (w 0x10ec245877d0eee 0x15dc3bc47998eda 0xf944cc87750be6 0x122c3b6843b0f32)) (q (w 0x1e862bb87748f33 0x1e843bc84471915 0x5744e847a18916 0x335c3b4415d8ac6) (w 0x62413e8379073a 0x2f6c270876886f3 0x1c8c34d83790ece 0x6043bf85c30bc6))) (q (q (w 0x2f2c0c4815d010e 0x1b428f848b0efa 0x111c2b1859d04fa 0x17e41ee415d8f42) (w 0x170c2f1871b1382 0x13243bf849f010e 0x147c0ae84b509aa 0x1e84245877d00da)) (q (w 0x2f3a0aec7990f0e 0x1dba0c0c5c108be 0x21a0aec79902ba 0x29fc0e441818302) (w 0x23ac1984295852a 0x5460a8808686f3 0x12e41e5439d875e 0x138625b87e48797))))) (q (q (q (q (w 0x1d8c3b9838317c5 0x1c6e4fc80868bf3 0x10fc4ab806b0441 0x1d8e50280868443) (w 0x21a3b7c7ad0ee9 0x1d441543ab8756 0x1d444c47998e82 0x13545e547a18eb6)) (q (w 0x13542b686108f5b 0x207e077815c8c23 0x10824b7c4cb0959 0x16fc04349738882) (w 0x278e5aa859c8b7f 0x21a4fccb1d010d 0x1f457c497592ea 0xa8640f82a0940b))) (q (q (w 0x24a4043481f9a0e 0x282e2ba886a9253 0x34944634a4990d2 0x3742bc802310ba) (w 0xa5c3ee4a7f999a 0x21ac226880b0fbb 0x3334463818914fe 0x29fe53f886a9017)) (q (w 0x2b96666849101b9 0x20a58cccfb10b9 0x3334012c8c7004a 0x7c6954b1d81ba) (w 0x340c0878a7f031e 0x333406e88c7163a 0x32bc041401f95ca 0x333400f844d01ba)))) (q (q (q (w 0x3464142401f918e 0x1b8436b8655136e 0x270429e410f81fa 0x17e43b4453d93a6) (w 0xa3c63f8d208bf3 0x664433428b8516 0x25843d7428f8ea6 0x1cda4b0c7b10f92)) (q (w 0x1d8239bc73b032a 0x6ae39b81ab0332 0x347239bc1391609 0x29fe10682af0602) (w 0x5e420c8413157d 0x261c37a4ae5881e 0x27440434b05885e 0x14c627a853093a3))) (q (q (w 0x21a22fc45f010d 0x175404342bd857a 0x175e2eb80868bab 0x21a2dcc5b9010d) (w 0x16ec04345b78b6e 0x13d627a80868b77 0x17722edc5a30bb5 0x256c04345dd8b46)) (q (w 0x13ee2d184fa92b7 0x21a2e9c5d3010d 0x118c043446588ca 0x29ce539808688c7) (w 0x21a27cc5a309f1 0x2e6c0434af995f2 0x2c7e2d18baa963b 0x21a5aacbaf010d))))))) (q (q (q (q (q (q (w 0x168c5884035806a 0x2a4e54980869623 0x13ca5b4c5a31791 0x249404344f38b46) (w 0x28b65168086924b 0x21a4e6c9cd010d 0x168c5c7491f923e 0x2e0e2d18ba896df)) (q (w 0x21a5a1cb43010d 0x168c5de4107820e 0x2e6e5f48086971f 0x21a4fdc9fb010d) (w 0x2fd4043437d86fa 0x2ee05d80869753 0x21a5d5cbbf010d 0x1a8404342c7858e))) (q (q (w 0x2ebe61f80868d43 0x21a302c605010d 0x2abc04345f58bea 0x2ec662a8086955f) (w 0x21a47bc5a311ed 0xc3c04342c18582 0x22e62d188b8861f 0x21a18cc5a30631)) (q (w 0x168c00341e583ca 0x55e2d18156800f 0x21a5decc7b010d 0x315c043407d80fa) (w 0x68e2d181a2977f 0x21a1c5c5a30715 0x2394043438f871e 0x2986530808691cb)))) (q (q (q (w 0x21a584cb09010d 0x168c57145418a82 0x11ae2d1846a95c7 0x24320b0c5a302c1) (w 0x98c043490d8b46 0x2f2668a808684c7 0x23ca5e7cc8d010d 0xb0c04348f38b46)) (q (w 0x2b0e56180868587 0x21a5a0cb41010d 0x1ea4043449f893e 0x2ce659c80868f53) (w 0x13f2014c029010d 0x217c04344fd8b46 0x143e28780868b47 0x21a16dc2db010d))) (q (q (w 0x16cc043485f940a 0x21e29880868b67 0x20a298c8890e89 0x253442948898992) (w 0x2f8e1848c98940b 0x2fa6338852b11b1 0x12fc1a685350661 0x17b43814535825e)) (q (w 0x1a4433c8bd88bdb 0x39e073816c8e07 0x5aa0b6c65d1169 0x20e20adc0c702b6) (w 0x214a0b5c8370aea 0x6443e0465d95ce 0x13542494bf58f3a 0xf040fc851a981b))))) (q (q (q (q (w 0x307e1f48b1083f3 0x30fe1f484cf1621 0x20d2628c11d0155 0x34c2dd4c558aee) (w 0x135c0e0899a98af 0x31ee19f839098b3 0x2f6c2c4c5890bf5 0x27042fd4c7f868e)) (q (w 0xbce34882f29917 0x6f4646c4d71335 0xe04201860c9933 0x12ec3db435d86ba) (w 0x133c13147b79972 0x335e5858022995f 0x53466786ef0545 0x10f422584470a3e))) (q (q (w 0x27443e88599084e 0x96c12b85c119ae 0x18345f28ab306ca 0x1bbe657856f099e) (w 0x12c2657c5eb0b31 0x17ac55944b1824a 0x183412d8599099e 0x2c7a67ac56f099e)) (q (w 0x1bbc67a856f099e 0x7ac1ad8b8e99eb 0x15bc14d89e286b7 0x2e3e63c83388537) (w 0xa745a24cfb8536 0x183426a856f19f6 0x31e400f4cfb8ade 0x33ec1b583651a13)))) (q (q (q (w 0x2d5c146897899f7 0xd9414d497983ce 0x212c41687ae8537 0xbac021878b1092) (w 0x20b628f85e886cb 0x278465782330b39 0x27862b78023051a 0x2182657c6bf19e1)) (q (w 0xf1427d473f8e7e 0x15bc4bc852b0c6a 0x1354272884a878b 0x17942e08607096a) (w 0x1a5434c89170dba 0x215c33b88410722 0x22ba4bcc5990a3e 0x1b7452f84e5149a))) (q (q (w 0x293634886991262 0x1e34272812f0439 0x29341c88cf110c2 0xc2409788ba843b) (w 0x18a452f873f0a9e 0x87435f84e50dc2 0x25e425a84d505d6 0xcfc12d87d1084e)) (q (w 0x2d441e2835b16de 0x33ec14d89e119ea 0x2172097c2eb0ade 0x87651d88991236) (w 0x27841e2812f163d 0x246a097c56f05d6 0x10f4151435b8612 0xd6c21e8cb6878b)))))) (q (q (q (q (q (w 0x147c14d8cfb078a 0x95c4e8859d0b32 0x4bc2b78cd713c6 0x15bc3e88b4284af) (w 0x4bc12b82630802 0x96c484412f8a22 0x17044ee856f0c0e 0x1004677412f825e)) (q (w 0x15bc097833f0c1a 0xbdc60a82f4825f 0x23041c18bba84af 0xa6e1c381891076) (w 0xf162b6843d0b39 0x236239fc37f1069 0xe0c3df43c5878a 0xaa4083490981de))) (q (q (w 0x13dc48482f717b2 0x2f7c39f884f0046 0x19e436e84e3096a 0xa6c1ca86910d32) (w 0xa445f6827d11b2 0xb443383c5051a 0xc1c39f41078046 0x8c293802d10ce)) (q (w 0xda461d8cda8e7f 0x228c53083d7109e 0x2ecc5ef86111166 0x20ec26a842b0916) (w 0x41c34888c1131a 0x236414d873f072a 0xa445f685d904fa 0xb443383c5051a)))) (q (q (q (w 0x1bea083c0230a4e 0x22cc407879b06d2 0x23042b68b61109e 0x12442478359087a) (w 0x2fb42ec81070eea 0xf1413e8291051a 0x149c46c802d10ce 0x15ec41a402d8046)) (q (w 0x20641528cba820f 0x4143f6428d999a 0xa3626d828c8537 0x2ea21acc96f1151) (w 0x20d21e2ca2d177a 0x15841be46118afe 0x1bee14b8a3686fb 0x124a39fc9810785))) (q (q (w 0x15c4464480f946e 0xa445428bea8ae3 0xc241c848198ce2 0x1de42ba877690cf) (w 0x230a454c3071147 0x24262ba88e9036e 0x21c248dc5c3144d 0x219a4b7c9ef14fa)) (q (w 0xc24189445188a2 0x260663587ec92f3 0x11f44dcc9b90bd1 0x242c09c86ca93bb) (w 0x278667988c08d97 0x14e029805d02cd 0x21aa02ec1b90e71 0xbc4ab4739833a))))) (q (q (q (q (w 0x162c068810b004e 0x25bc4f78840804f 0x22dc2bb88b2805f 0x206e40d847c8217) (w 0x2162459c37b1085 0x33324b7c8bd0d96 0x9a029c18900a6 0x119a013cc79090a)) (q (w 0x17042dd4467894a 0x278e4818acc890b 0x27be0c780fd19a2 0x4524bac44f12e9) (w 0x1622513c1111a5e 0x17c43d88961068e 0x16263d7872f0d2a 0x1ab43c08c5906f6))) (q (q (w 0x170c2f8849b097e 0x28b63e180231386 0x1b540ab83750b11 0x2cf42128a75077e) (w 0x28b43dc83ef1046 0x27a44e184b50b86 0x1f0c01185770f7e 0x21d407e8c3882af)) (q (w 0x28b62be88728b13 0x3f4526c3830f65 0x16b438686c50b62 0x29f61d283a7055e) (w 0x33e4542c32b120d 0xe4259ec30717f2 0x21e40ce8b170656 0x27bc483878f1a0e)))) (q (q (q (w 0xcae42d8b3d0ed6 0x221c0ce8c73101d 0x14ac2488b9b10f2 0xcac17f8309110a) (w 0x19543408b3d0ed6 0x3f42d886c70d36 0x11dc53e8c790f66 0x8c4218cb510b6)) (q (w 0x33b443b432b830e 0x255c0ce8a3f00de 0xe8c2468879087a 0x2212407c3bb074a) (w 0x28dc27f89170bd2 0xaac13e827f0c9e 0x103413d89630e8e 0xea43ed806f0116))) (q (q (w 0xc1c01185050b06 0xcac43a880f0ed6 0x216c51681871086 0xeec43c8957196a) (w 0xea6516832b10ea 0x21dc1d483e31521 0x1dac0ca80ef0d96 0x216c1d283a3101e)) (q (w 0xeec0c38843196a 0x2934516832b10ea 0x6fc3ee432b8046 0xc1c05043a9889a) (w 0x106c1ba885b04f6 0x193c328863d0d66 0x1d1c03a81930abe 0x341c3b582a10752)))))))) (q (q (q (q (q (q (q (w 0xde2050c3a30742 0x33441a2827f0602 0x1a4442d8a330ba2 0x193448083750d0a) (w 0xdec42181271486 0xc43d8075031a 0xa5c2b18c2a8007 0x2843c780030e8e)) (q (w 0x21fa050c32b10fe 0xa5c225832b0b8a 0xcac3c780030e8e 0x12e41148cc28007) (w 0x216c43b83470ab2 0xe9427a8375078a 0x216a13dc37b1086 0x29fc5ed437986ea))) (q (q (w 0xdd442d834717ae 0x16b4387869b0c52 0x21ec1d3827b055e 0xdec42182eb074a) (w 0xcac43f80a110f2 0x1cd4134870484f7 0x1c1a1d0c56116ae 0xc241ca886704fa)) (q (w 0x136c031835a8753 0x1664380851f067e 0x295c4e840638ac2 0x1a44509806304d2) (w 0x216c1d088850752 0x9ec443856106ea 0xe941d3837b1086 0xe001832b10fe)))) (q (q (q (w 0x295a134c19d06f1 0x210c13dc3a5074e 0x210c4a4887705b6 0x1b0432a870906f6) (w 0x21d407e85b10d8e 0x28443c82690006 0x142a001c32b10fe 0x42443b40a189ea)) (q (w 0xabc53e824510ea 0x21fc1d283a70142 0x22cc00188730656 0xe941d1889e8007) (w 0xe001880c84d3 0xc3d983831019 0x15845818b1e8007 0xde622f8b788657))) (q (q (w 0x117c5348a790479 0x9a61348a4c8743 0x10f42b183e51921 0xc43e857f10e6) (w 0x15ec43f43a3901a 0xe001887d0746 0xe8e22f83ef14b1 0x29321d2c0930e39)) (q (w 0x157e40683a78b12 0xc440857710f9 0x2ce42328a688b33 0x9a44ea85888b63) (w 0x29a4067887715a2 0x1b044e982688ca3 0x118c232858910ee 0x19442df4589901a))))) (q (q (q (q (w 0x2ce41c187b30b12 0x13d43718b270d1e 0x1c342cc880d04f6 0x15e4439857510fe) (w 0x203445980031102 0x9ec362855e84f7 0x16262cc89410abf 0x1d1c62f878310f1)) (q (w 0x162404a808b0f66 0x1b7440680031102 0x16642af83bb04f6 0x1bc4b187b2812b) (w 0x255c43c876b0a4a 0x13ec49f848b091e 0xc2af83bb012a 0x9ec313880d0b32))) (q (q (w 0x2542bc8872812b 0xe9a04ac0031102 0x1b141348877078a 0x210c27a827b169a) (w 0x20342cc809506f6 0x15d443f409585d6 0xe0018881012a 0x2034001837f1051)) (q (w 0x25626c835c8007 0x9a60a881fd0045 0x13d428b817d02a1 0x15620bec58b04d2) (w 0x120c3f8426989ea 0x2e2a1aec17d04f7 0xe9e0ba8b5d0af2 0x245c34885e513fd)))) (q (q (q (w 0xa841d3864f1202 0xe043a5851f0576 0xdfc07283830072 0x24412a818906da) (w 0x275c19f83350736 0x297427785bf0b82 0x320c3068af910da 0x11ec1f289f906ba)) (q (w 0x13d42b38b5500be 0x17ac48f405f84d2 0x9ec2db8b1d0916 0x24602f817d09ea) (w 0x8a13dcb5507ca 0x15340488a1904ea 0x177a13ac26904f6 0x14da19ac1e90a5e))) (q (q (w 0x2a4c28c8335071e 0x24428583bb04ea 0x9a402f827b04b2 0x5da02fc4f502fa) (w 0x2982048c077026e 0x240c1c8417d80fa 0x24540bb425982ea 0x179c2e384fe84d3)) (q (w 0x327458042758bd2 0x208c0ac427b87de 0xfbc5394335895e 0x223456888c086bb) (w 0xe0646285790aee 0x1ec21cdcab102e9 0x6ac3b487450326 0xe9e49a86828357)))))) (q (q (q (q (q (w 0x1d9a23dc1390735 0x1a6c02283951482 0x1912022c6450dc2 0x2e32241c4b915de) (w 0x2c6a27fc1b11226 0x1d7228bc003096e 0x65c0c988cb16fe 0x16e2292c7c91866)) (q (w 0x13d456b453797a6 0x157e0cf80228a9b 0x7d4408458989ea 0x144c4b68b751646) (w 0x23e433b85e483eb 0x1b6c3148917065a 0x139c1c045138dc2 0x2f54218833f0a26))) (q (q (w 0x2b62ac8229015a 0x2b2218ccc516e9 0x894091818904ee 0xdd429682270446) (w 0x147c2188b231022 0x3242e081f51612 0x122455782a9057a 0x118c16182c10b7e)) (q (w 0xfec42f81d50932 0xfe41f283ff07da 0x17c2ac856716aa 0x2b62c484f50a9a) (w 0x214a064c4631639 0x21ac41c88ed186e 0x8e4011412391de 0x162406481d503eb)))) (q (q (q (w 0x1562111c4f50ab2 0x2df20fac4f503ea 0xaf4139820103ce 0xb0428785bf1612) (w 0x7d40ea84630586 0x13d42ac85890446 0x12e44c740ad815a 0x23ba0f3c86310c2)) (q (w 0x1545a941f59756 0x8061b5826480ab 0x88e273810f1385 0x306202ac05504a9) (w 0x14bc0fc4225891e 0x94c30f86f883f3 0x17fc05f80190096 0x5d45d384a102be))) (q (q (w 0x24044c686471382 0xc25f86910d26 0x57e2c58838817f 0x89e338869f0a4d) (w 0x94e4358a051209 0x304a132c7c306ea 0x2c5c66888a7091e 0x1a2c49886270d22)) (q (w 0xdd44358d2b16be 0x1f0c09282650ef2 0xabc0a2879f029e 0x9ce41c815510a6) (w 0x23ea13bcb17114d 0xaf627c852718d2 0x13dc49e840103ed 0x34c06687631252))))) (q (q (q (q (w 0x22243ab41f781aa 0x30d40c8818d118a 0x24f2160c79f0f86 0x149c06a88fb0992) (w 0x10c61ba886a87db 0x229a244caa11189 0x290c58b806f03ee 0x24f425a83ed0912)) (q (w 0xaf4160852711f6 0x354092858b1072 0x554429814f0f86 0x219a15ec1450f3e) (w 0xdd4476886b140a 0x20e40a281551792 0x14fc19843ed86fe 0xfb4477834d0bf6))) (q (q (w 0x240434289c10d22 0x170441c8b170c9a 0x89c2dd837f114e 0x49459c88e3140e) (w 0x1f0c06a80d3019a 0x1e7c0aa8853029e 0x9ca066c2bd028a 0xb04066802306fe)) (q (w 0x1f0a066c14f028a 0x33454140d398f2 0x17042fe414f88ca 0x89e2ef85ba82ab) (w 0x1fea139c81d073d 0x2a0a15ec79f0582 0x1f0a06bc0cd01ae 0x139446242bd857a)))) (q (q (q (w 0x19221a6c4270876 0x231404587570336 0x12d425284cd14d6 0xfb617583830f86) (w 0x2312244c0fd1241 0x122404c819b0cda 0x1f0c23088a7089e 0x1de2244c7570706)) (q (w 0x1d5c24488a71726 0xe0c3e180fd089e 0xb92244c461114e 0xd3420f42e58116) (w 0x10b448083af0dae 0x12941f682c1050a 0x229c2278489096a 0xb941c187c308c2))) (q (q (w 0x1294535434d819a 0x3341a6806f133e 0x2a6a1a6c0230c4a 0x9e219ec959067a) (w 0x654650427989a2 0x1de41f6c30701de 0x21ac13c80d901c6 0x31e43e18853029e)) (q (w 0xd345c288ef01ae 0x35e0118375019a 0x9da06cca7704c9 0x149c34582250c4e) (w 0x1de41ba886b16be 0x1e7c1608a7701b2 0xabc63c87c301ae 0x3341a68a6909f6))))))) (q (q (q (q (q (q (w 0x57c0118853029e 0x12ba06bc02306f6 0x6f4266816707fe 0x71c43540d981c6) (w 0x132c342897116be 0xaf456688ef0c9a 0x3643e1879f0582 0x3660c38853019a)) (q (w 0x21ac3ab80750819 0x225437f81c1037e 0x8a0e3c839055e 0x1de40e38a7704ca) (w 0x20e415780fd01b2 0x214c06b80cd0b16 0x229c3e1814f030e 0x53e65a886a81b3))) (q (q (w 0x134460f41c7833a 0x2bdc4c98b5e84cb 0x5e4209822284ef 0x88e07e840f033a) (w 0x9e6191831d14b5 0x1f0c44a82230861 0x8c06c88c5114e 0x2a0a06cc15f01ae)) (q (w 0x33606680d908c2 0x1c0c39640d998f2 0x281c02f88fe8447 0x25041f285268583) (w 0x123445343238842 0x219c4818284869b 0x23ec02f86708863 0x12961ba82c08913)))) (q (q (q (w 0x143e06c8c8d0911 0x144e4298b8b1879 0x7d619f834703e9 0x245c4768a650c15) (w 0x193c19f81f509b2 0x144c253890511de 0xc1c0c388531716 0x1de4435858b1072)) (q (w 0x143c0c481bd0382 0x31e43e180d9116e 0x1c42a18ad483eb 0x5ec66d807300ea) (w 0x1fdc4298b8b1516 0x179a0bdc0fd116e 0x5a45c183571826 0x1c640bd8143012a))) (q (q (w 0x26dc32a89d30e12 0x115401f86c70d82 0x124445388ed09ae 0x36445b80b5091a) (w 0x162c41c8c790f86 0x1d5c0de80e303ea 0x8dc429409596fe 0xe6401188e3055e)) (q (w 0x100c44a80750afa 0x13bc18683f90876 0x64c24584d711da 0x1d5c2c5883903ea) (w 0x31e43e180950ef2 0x329c0c388528287 0x162c41c82a1096a 0x2543bc87570326))))) (q (q (q (q (w 0x229c22a8c790f86 0x36445b81f50286 0x1d44cd889482f7 0x50c453817b011a) (w 0x36445b87570326 0x1f0c04a877903ea 0x2dda0a1cb7f18f2 0x61c0bdc8531716)) (q (w 0x1de40e0886b060e 0x25415081430312 0x1f0c0fa858b1072 0x83a04ac0d918f2) (w 0x1c434d86550c82 0xc052808d0d8e 0xdd44a68a5e811b 0x254455837b10a6))) (q (q (w 0x1a1406c8c790f86 0x25445581750c9a 0x8c63c87c301b2 0x50c695814e8287) (w 0xa820a1cc79012a 0x3f4453814f891a 0x50e63c87c30286 0x174430e415f82be)) (q (w 0x240416883510d22 0x2d9c4f78add04b2 0x70641c8c1301fa 0x7020fac66d0911) (w 0x21ac0c688d10fee 0x20c3ab81f50b16 0x2d42468491114e 0x254455879f116e)))) (q (q (q (w 0x57c06c8c790f86 0x70629e864c831b 0x17c03788e3100e 0x22942448b0d144a) (w 0x10041fd8c0d11de 0x22ac3cf88b70922 0x9620fac477096a 0x7c0fa423781fa)) (q (w 0x57c0c6834d10d6 0x36463c87c3012a 0xdec129418d996a 0x22ac160837f1072) (w 0x1f0c0c684a50ef2 0x31e404a815f01b2 0x20e46098236812b 0xaa44ba415f90d6))) (q (q (w 0xcfc429832f007e 0x23bc2e980bb1722 0x22dc25a89450972 0x193c4d8864d0d0a) (w 0x2c5c48086d709c6 0x71c0c6c8a7118a 0x20e404a88c501b2 0x71e63c87c30cc2)) (q (w 0x12cc06880cf044d 0x7a40e1803d06ce 0x2540e38492819f 0x1914169851681a3) (w 0x245c36b85e709c6 0x180432789010792 0x3f458b89b515be 0x21ac609819d038f)))))) (q (q (q (q (q (w 0x7a6476883911a2 0x191416983cf0a2d 0x1b5c2f385e909c6 0x2b743278901122e) (w 0x214a0fac17515be 0xaa44ad82d9065e 0x17041e785bb0a2e 0x1b5c2f385e909ce)) (q (w 0x193c4808685122e 0x234400680090c9a 0x12e447680d108c6 0x36445b8095118a) (w 0x24403884388013 0x138435180cb0d6a 0x2252113c003096e 0x109c1138ae10646))) (q (q (w 0x22dc46887f709ce 0x250446d422780de 0xaa417a85090b66 0x17a42e085bb0b6e) (w 0x1b6c34089170bce 0x5dc03782270dc2 0x23b40fa84630012 0x36445b8095118a)) (q (w 0x20e463c87c311a2 0xf82004c0d10cc2 0x2b4431089510d5e 0x128407580f90096) (w 0x263444a817502ee 0x1b8436b82b90caa 0x22dc3fb80b509c6 0x2544628c790f86)))) (q (q (q (w 0x56a025c00301b2 0x1de41b881bb080e 0x304c18683670c1a 0x251425c800911de) (w 0x22dc006804b096a 0x2544628c7901b2 0x23b406884631072 0x244401140098cc2)) (q (w 0x31c03e83fb0097 0x66c3ab806b01b2 0x1f0c0c8879f01a2 0x62404a88c518f2) (w 0x9e406740c78012 0x1e7c06383630022 0x64443587790eae 0x240ce81970336))) (q (q (w 0x2544628c790f86 0xd9c482886a8013 0x12d447780bb067e 0x1e7c36b84e30c8a) (w 0x3bc0ba86ed1202 0x123c3bc4011832e 0x20e406880090022 0x1f0c06c88b70cc2)) (q (w 0x2604a88c518f2 0x12008c0030c31 0xc30f40058006 0x2ee0018620812b) (w 0x131a063c00316e1 0xc1d640cf8006 0x56e00186a681a3 0x1aa20ddc0030fc9))))) (q (q (q (q (w 0xc30942278006 0x94e0018724846f 0x1e1213cc0031011 0xc5cf42c18006) (w 0xb660018c0a85a3 0x32a17ac003181d 0xc51140cb8006 0x936001824c869b)) (q (w 0x4fa1a8c0031159 0xc060413f8006 0xd5e00184728183 0x345a107c003041d) (w 0xc2ca43678006 0xb5e00182d686e3 0x289a1d6c00309c1 0x24040bb40038006))) (q (q (w 0x118c67386e487c3 0x1b92203c94115a2 0xca41dc4439811e 0xc61bd80308653) (w 0x2c12094c1710251 0x6444c5443b8336 0x11ce2058a668323 0x231a046c1930119)) (q (w 0x3720c9c33905aa 0xb5666688c7038a 0x108427c843d15b5 0x23c1f88a7500b6) (w 0x12962008bbe88ef 0x23c1f8842108ee 0x11de04783f114d6 0x12ce07e8523162d)))) (q (q (q (w 0x12a422789e902d6 0x108431b83af0802 0x23c23b858b0086 0x54c027812507e2) (w 0x108421e83750292 0x137a027c3f1011e 0x19cc02741539802 0x16c1f8808f0842)) (q (w 0x27a407e816a809f 0xdd62ba879c80b7 0xfc4047804f14d5 0x214461b88e6809f) (w 0xfc6474883710d2 0x261a23bc44f0859 0xcf619e8285084e 0x3092027c04f0045))) (q (q (w 0x13c0ec804f1842 0x1dc05d44a99046 0x131e22f84ac896f 0x28a415882370375) (w 0xb0c1e242b185ee 0x137e0ce84e88587 0x1386292848d0efd 0x13843e484df1195)) (q (w 0x158c02b823c89bf 0xc245d14057887a 0x138651284ee847b 0x25f40d8891309cd) (w 0x6d42fb41b18136 0x280c2bf896489d3 0x145e4b48bda8a1f 0x136196804d065d))))))))) (q (q (q (q (q (q (q (q (w 0x2640ce8b7f1189 0x148e43587c31a56 0x34ac0e8c1d10725 0x214c4358a0514ee) (w 0xc1c077817a8a4b 0x16564a083b88a87 0x2e2c42982af0c02 0x16ce114853a8b33)) (q (w 0x16de58b848f0771 0xccc2dcc68b0c4e 0xabc1a388ef0b66 0x150c3bc8b8b10a6) (w 0x171e1c382eb1826 0x214c2e385b914bd 0x304c2a187791716 0x236c500838705d6))) (q (q (w 0x149c11286708b73 0xee42a1877909f6 0x214c1578b8b0c02 0xf2c24583808b8f) (w 0x2ec251809d089e 0xabc2bf8091082e 0x3d407581770032 0x25042dc409d82ea)) (q (w 0x1fdc121809d112a 0x1a1c3858b4d116e 0x2c5c1dc806f10ce 0xc041c382eb1826) (w 0x5dc49886910722 0x74452f868b0c4e 0x32a04ecb8b10a6 0x186c32b83cb80e2)))) (q (q (q (w 0xe441828301013a 0x189c348817702ea 0x297c0e8868b1262 0x2e2c42987f711a2) (w 0x14142d988fa813b 0x1a14384833304da 0x304c18485b70c9a 0xbac3fb88d1060a)) (q (w 0x150c3bc8b8b055e 0x23bc1c383430682 0x214c29c809d068e 0x11f44a784e28667) (w 0x1a4434c89b70dba 0x2dc00b813e870f 0xd5a05bc047022a 0x138c27383d1002e))) (q (q (w 0x18fc36e81150222 0xbdc56e80470cfe 0xd5e07781970732 0x139c00b81370005) (w 0x4540ba896309c6 0x65c31f86270dba 0x34431c400381de 0xf4c05c847501c2)) (q (w 0xb4c0cb81150222 0xf3c15880c0802f 0x258c27381370036 0x190448086e102ea) (w 0xbe416980170c76 0x1c8433f868d0bd2 0x65c07783570006 0x5e1f784a88007))))) (q (q (q (q (w 0xe0c69140b99602 0x386011810d09ba 0x43626e8cb5171d 0x13d454584550865) (w 0x13d44fd411189e2 0xb4e39c87c28563 0x99c28e84f1057d 0xabc65480eb020a)) (q (w 0x7f401c8a470066 0x17e42c583bf0076 0x1ebc15d84dd01c2 0x31e4086802306f6) (w 0x2a2c66c870c857f 0x99c01c8ba109e2 0xeec1bf8ca900c2 0x19c02783f3075e))) (q (q (w 0xafc36a82e10472 0x6a415d837b0f5e 0xafe0868c790046 0x51c42081110ab5) (w 0xfcc07e8ca900c2 0x99c11c8067009e 0xebc1df83bb18d6 0x67463c81a9021a)) (q (w 0xabc124826680c3 0x1474420810509e2 0x7f41bd81510066 0x291c6358ca90076) (w 0xdcc01c806105c2 0x3842fc82bf033a 0x8c205853909ba 0x4340408c79021a)))) (q (q (q (w 0x1860428cd28067 0x31ac033844b015d 0xa5c03081a90312 0x8c086857905a6) (w 0x31e426e803307b2 0x18401d8d0080c3 0x15e401182d3052e 0x4340c4803307b2)) (q (w 0x6a426e80e10bf2 0x6743d7403398f2 0x67443840619082 0x162c01c40818f92) (w 0x6a401e8d00810b 0x624148833918ca 0x12e436140e189ba 0x51e11c83f4820b))) (q (q (w 0x147c2e187270ff9 0x19e438c85e90bce 0x339441c41a989f6 0x12d430686ac8473) (w 0x4e415c885c857f 0x3bc56e42e1868e 0x23bc2bc889a86af 0x311c2bf8c4e86f7)) (q (w 0x24cc62043839882 0xd5a1ccccc70972 0x219a1e8c2af061a 0xeb21e9ca5f12ce) (w 0x1b740488ae10196 0x12e440188d70c4e 0x12e45a988588123 0xda468f43ad896a)))))) (q (q (q (q (q (w 0x218409c884087e7 0xa6e080829a87eb 0x5420aec15d0ee5 0x117c50d4433890e) (w 0x118e2318c5688eb 0x121e03588970155 0x212a28ecbbb1181 0xec243406180c2)) (q (w 0x6242468ccd0672 0x6aa01dcc79196a 0x16de06e848796fe 0x32d401d85b98a2a) (w 0x123419c403b98f2 0x177e65a81ab0ba3 0x17ae28a8b7f01b9 0x123463c8cb50b6d))) (q (q (w 0xf642bc85228bef 0x17dc19c844b087e 0x32d463c803b0bf3 0x11840a284aa8077) (w 0x17f45a789808bfb 0x134465a8ccd0076 0x137a309ccb5199a 0x3334230814506b2)) (q (w 0x2044654359996a 0xd641f589808103 0xd663098cb50076 0x13440b482dd04c1) (w 0x26040718461190e 0x145401d818907d6 0x5a62f88cb5199a 0x5a40a481451301)))) (q (q (q (w 0x32d4666861306b2 0x121c24681498076 0x231a0b4c149196a 0x32d406ec0dd1112) (w 0x52663c814902d2 0x3a0a1c1430dc9 0xe02007c36b06d2 0x5a665a857905a6)) (q (w 0x17e2130c033196d 0x8a1accc79196a 0x15d429143818062 0x205c0578cad052e) (w 0x1ac0c480230116 0x123466683590bbe 0x177c2f58c79196a 0x14721f5cc79196a))) (q (q (w 0x17dc243c3d90afe 0xfae1f58c79196a 0x15e429182971975 0x8c65a8d1b07b2) (w 0x135c2efc3fb09bf 0x32b22f5c3eb18f2 0x17de1ec8b390afa 0x15f40b485631959)) (q (w 0x32d41ec85f9996a 0x20428f81128c27 0x245c14b82df0b42 0xe452f868702d2) (w 0x10241fb802306fe 0x6841ec85f70c26 0x3540c2833f00c2 0x5bc246848f024a))))) (q (q (q (q (w 0x6242f5806b02ce 0xd6463c8149196a 0x38c1f58101001a 0x29ec63c8cb50ba2) (w 0x8a006cc79196a 0x2f1c62840d58516 0x33340c48bf102de 0x137c19c40e38672)) (q (w 0x38c65a848d07f6 0x19c0a483eb06b2 0x333401d800d1302 0x32d463c848d0672) (w 0x343e2898081c7 0x31e424683390076 0x32ac2b94113996a 0x1f405680530812))) (q (q (w 0x32d419c8ccd00ce 0x19c029840882cf 0x17e42ef8339199a 0x96c007816708d6) (w 0xf6401e8119023a 0x44c4a080ab015e 0xce44c0806701c6 0x624006848d199a)) (q (w 0x31e40a4803b196a 0x31e42dc83eb06b2 0x3002006c187196a 0x2be2007c5310332) (w 0x15e43b6403b8ace 0x137463c8cac80a7 0x10fc2258c9e8157 0x2f8414f803d0166)))) (q (q (q (w 0x624055836306be 0xc74139403d80d6 0x70c0c4806917c2 0x281a034c0ab007a) (w 0x6241cf8293054a 0x1072057c0ab007a 0x6240b784010242 0xc745f0829900d2)) (q (w 0x2ac01e81c3015e 0x10fc225867081c7 0xa64071811b0166 0x624057831d17c2) (w 0x1a4055803d0386 0x1a61bb87c0807b 0x2ac01e8777032e 0x1d540cd8068807b))) (q (q (w 0x2aa01ec0ab007a 0xf601e8bf506ee 0x3012034c0950405 0x2ae2138423075e) (w 0x104421384231125 0x1b5c23f84e7075e 0xf432789011362 0xf2427340af80de)) (q (w 0xbea059c2f508fe 0x240433c82850036 0x2d942dd40e381fa 0x1b842e086810227) (w 0x1d6208cc4e30306 0xcfc433411b875e 0x1b842e0869b0c16 0x2b0208ec4e7124e))))))) (q (q (q (q (q (q (w 0x139c3da85e9084e 0x19e436e86910e32 0x17841758bd90cfe 0x21a401e831311c6) (w 0x14242944121996a 0x2f744288aa90416 0x1bcc2cf8c5317c2 0x109c474815b025e)) (q (w 0x17042e1851f079e 0x179c2f48a2909ce 0x1a6433c89170dba 0x12d446786910d2a) (w 0x21a401e831311c6 0xba44714149996a 0x32d4434803d0626 0x109c6498b8682cf))) (q (q (w 0xfc42e1814b124e 0x59c4748aa313ee 0xcfc18988e3096a 0xbac0a4886910ce) (w 0x52665a803d0bc2 0xf0a0a5c2af05f5 0x8a0b3c9491556 0x29445d41698316)) (q (w 0x65e2138b868317 0xa120cdc9ad0149 0x191205bcb17016e 0x245c2f441c383c6) (w 0x80e27a805483c7 0x96e25a8bcf0f6d 0x193c0fa891712fd 0xe72139c90b0272)))) (q (q (q (w 0x78c327428b83de 0x12e432d41e38a3e 0x5e420984e68527 0x11f2087c40f021e) (w 0x245c33e89b1047a 0x21240828858847b 0x115425c8ca6820b 0x2a9c09b820e8533)) (q (w 0x1a6c32a8641060e 0x209442087d3109a 0x3c405284590d8e 0x189c348820e853f) (w 0x19fc33c81350c7e 0xc1c1578bd915ba 0x22c4430882f1092 0x3c6078829f0fce))) (q (q (w 0x6ee5e286b70375 0x1992082c1051095 0x2122107c1f3012a 0x16a42d382af08aa) (w 0xa9648e88ae853f 0x2f6416fc38914fd 0xd660928ac8863b 0x3f4422810f1081)) (q (w 0x2b7c258881a86bf 0x1a4407182c086c7 0xabc10c8bdb03a2 0x12d46864377868e) (w 0x20bc3e7865b0526 0x8f40c543898a72 0x26c4355818b9362 0x30dc1d488bc873b))))) (q (q (q (q (w 0xe7445d88610d2a 0xca619480fd08b2 0x1a04314831d17b5 0x2d4c57a431d8d36) (w 0x17a44978aa8873b 0x3f40a5439f8a3e 0x300418987c28297 0x11621f5c7b10f8e)) (q (w 0x15ec47343f781fa 0x15ec41b440991be 0x103e5a48d1301fa 0x20dc434894b10a1) (w 0x252442c4411916a 0x120220ec8bd107e 0x195436282850832 0x106607e870f0e1a))) (q (q (w 0x11661a383d30071 0x24da235c3471911 0x20e2258c1291652 0xc244f744df98aa) (w 0x14a641787951176 0x1b5a1bac3750f3d 0x252208cc1190c5e 0x19322b9c4b91542)) (q (w 0x71a2d0c3470756 0x8406145a78612 0xfc17c84e70792 0x4d433c86dd08fe) (w 0x96434886990b5e 0xc241a38c3708a2 0xf2423680ce8187 0x23bc2ba88e8819f)))) (q (q (q (w 0x16e62ba88c288db 0x1ec41a284bb02a5 0xda419d41538f76 0xa5c5a245d18bae) (w 0x1f1c556875a8bbf 0x1f7c06145eb90ae 0x22407e810f111e 0x181465b82a309d6)) (q (w 0x17e607e80388bef 0x95a309c3af13bd 0x25fc46a4215842a 0x187e1a283d28c33) (w 0x18865f28a5d1731 0x20f447a834714bd 0x2974543462590de 0x2e542b68b7f1026))) (q (q (w 0x2f2c1bf87a909da 0x18de24683b88c5f 0x18ee4a486398542 0x141c0ca8d070ee1) (w 0xae2283c86102e2 0xae231fc8c90ae2 0x308a323cccf1546 0xea45768699075a)) (q (w 0x2144011812f17de 0x12e40c143ad8afa 0x19dc1d688590b86 0x212c4208857104a) (w 0x4bc2d58b6c875b 0xa8c41e82b917de 0x16ae011840b1192 0x1884373812f0f11)))))) (q (q (q (q (q (w 0xae425a84bb16a6 0xfcc3cb44bb8ac2 0xf4c09783451732 0x1545f784bb1062) (w 0x52225dc1390046 0x333c27582b90612 0x4e42be840b0976 0x2bec25a8a5c8293)) (q (w 0x4bc15c856117de 0x5244138863196e 0x4e4011840b0b56 0x8520a4c58b075a) (w 0x19fc1ca8aa9040e 0xd0c1a080910d32 0xabc18483d315ba 0x12e440188d7107e))) (q (q (w 0xf4a048c1390572 0x232c4188215868e 0xae2048c1390122 0x218c43884bb8972) (w 0x52431f80910c43 0x14142c583ad0272 0x105c20a8bf28293 0xe407e8d0b0946)) (q (w 0x18422a813906fe 0x5c40a4800d04ce 0x245c2f341498046 0x2dfc3a186f50c9e) (w 0x2f8a1d6cd070542 0x170c1d6878b1852 0x209433b838b10b2 0x162c0a4884110ae)))) (q (q (q (w 0x2eb420b84a0875b 0x189c5a68d0712a6 0x18941f6868b0efa 0x4e4437883d11ea) (w 0xc2422c883e882b 0x2fc4d944178272 0xe443e7883f0f12 0x192609c802f07a6)) (q (w 0xe4157881f15b9 0x15f42c184170c92 0x1e3220bc4150272 0xf4415387691a0e) (w 0x105420b882710e2 0x162c1d681390716 0x11343ee42a78292 0x52415381890326))) (q (q (w 0xee20a4c02302e2 0x3b2153c84b06be 0x1d0c03f805d00ce 0x3ac080843b03ca) (w 0xa9c03e80ad0b12 0x49409480030ece 0x216425c82b90322 0x214441286770406)) (q (w 0x212c42687d310ae 0x5242c580230afa 0x109c08e40038816 0x2064033ca2100bb) (w 0x28d425a825b17c2 0x333c65b84eb0572 0x15f410185ab08e6 0x102c0a4858b0046))))) (q (q (q (q (w 0x20fa03fc0030272 0x232a076c8310976 0xee20c8c8d703ea 0x7d607580fd015a) (w 0x4e40fa8a4b0321 0x102c32341918612 0x644310425b8afa 0x1fc31f80ed04b6)) (q (w 0x5242c580030272 0x1a44480863a8007 0x4e41a28cd104b2 0x20642968b2080ff) (w 0x1e7426c8bcf17c2 0x1fe044812f00fe 0xa8405f8d070f39 0xfc41a38a4b1366))) (q (q (w 0x28d409c807f0ffa 0x32dc04487f309d6 0x160c2c5800300be 0x524011857d0816) (w 0x143400684928007 0x5c40018189003e 0x2d7c1f987948007 0xea45cc86911262)) (q (w 0xabc02a812f17de 0x16f445e407f905e 0x20bc184807f01db 0x1fe45d884906fe) (w 0x5260b88507197d 0x3240f784330561 0x19e41dc82f9015a 0xc240fa86910186)))) (q (q (q (w 0xdfc1a3882f10ce 0x17c10188af117a 0x32e445d814900fe 0x1f9c458884910c2) (w 0xe20580230006 0x1fe19583fb1a35 0x226a064c4411695 0x211444c882b186e)) (q (w 0x24ec387414990ba 0x182c1f985da8323 0xf4c19f899109b6 0x21145ae88991056) (w 0x96e001817110ba 0x1a52158cd0706c1 0x20941d480fd0316 0x62e1dc884110ae))) (q (q (w 0x24e425a8be70f11 0x20c41c4865b1246 0x7b412281cf055e 0x14145f7865f0d4a) (w 0x8c22a85390b06 0x1fc1dc818b0716 0x62e2c5825b0006 0xbe624e843d1839)) (q (w 0x109c28f8a630729 0x8f440d89dd0d2a 0xee407e88571096 0x193c15887668657) (w 0x3f4195823d01e2 0x19dc17c83b908aa 0x96c4208857104a 0x3c60c584fb0b16)))))))) (q (q (q (q (q (q (w 0x16440058cbb14b9 0xe460e852d025e 0x13ec24e8a390e4e 0x25e04b84228017) (w 0x92c15b834311b9 0xe211bc237012a 0x3c400583b907ee 0x2e2c5825b0316)) (q (w 0xd1c1bf83d31055 0x2d7444c889b0046 0x3c60b8885d108a 0x60c1a7831516b1) (w 0x120c25c821304a2 0x1f4c2c180c91096 0x212a064c53910ae 0x62e1dc87d30526))) (q (q (w 0x3264595859316d5 0x11544ca878b0316 0x5c429c80c90772 0x412064c8570b86) (w 0x26543b3878b1a0e 0xee422a81b301fa 0x3242e184fb05f2 0x210442b882510b2)) (q (w 0x162c001800b01e2 0x41603785948193 0x1a2c31389531292 0x62e09c883d0c4a) (w 0x20fc15783090c01 0x21c20d9c13908b2 0xee40d9882702ce 0xc240d4895e82cf)))) (q (q (q (w 0x1bc11a87228353 0x21c42e189410bc6 0x1c9c0f7851f0352 0xe427d82af1472) (w 0x3240c5816715e6 0xc00580f10b16 0x2f945e78b988017 0x33442a386c88193)) (q (w 0x224c3db8791147a 0x20640338bea81e3 0x22340788067979e 0x4bc10180231132) (w 0x13b464a407d80fa 0x1f644c807d0f5a 0x9643c8833f1a3d 0x1f41dc80fd13de))) (q (q (w 0x2d742c5882b1476 0xc0b8885d108a 0x14b45da407d8016 0x2f945e78aec81e3) (w 0x1bb42278c8e82cf 0x4a45ce878b131e 0x18bc42580f102ce 0x2972078c49f0776)) (q (w 0x4bc17c8b990ada 0x3c41c2882513b6 0x2c0b883bb093e 0x17442540f180fa) (w 0x14b4148838d0b3e 0x209442b84db02ce 0xcfc26a82e880bb 0x174094836504b2))))) (q (q (q (q (w 0xe14412867701fa 0x210407883b90b16 0x17603e800b02e2 0x10f421182711839) (w 0x26d441b40f18776 0x108c2b6882082cf 0x6ce1488a208353 0x17409c89b50071)) (q (w 0x6a41d780f10772 0x1f40b8858b070a 0x223202ec07d087a 0x14f43c88c411a0e) (w 0x26344e088930a6a 0x1a4c3b681f51262 0x5244828a4b0d22 0xd1c2c5882b1476))) (q (q (w 0x21744228b5d1136 0x174005800302e2 0x6a6322884a80fb 0x166a101c64b0ecd) (w 0x147c21e8c5b07fa 0x245c1ca85e904fa 0x191437086db0d36 0x2a441fe8b868427)) (q (w 0x84c42582358882 0x210442b88590cee 0xa6c4d58b348427 0x193456889d30202) (w 0x24c6768953089e 0x12641f383d700de 0x92e1dd89990846 0x9f41344251887a)))) (q (q (q (w 0x123460e806f0e96 0x4e412884411282 0x109c6478b2c84a3 0x79c12584b9089e) (w 0x79e438813910c6 0x1d2c50481e3094d 0x11042468a9102ba 0x209c43781e709ba)) (q (w 0x1741dd821304a2 0x18720aec58b00fa 0xe544838a310422 0x1a6c340891706a6) (w 0x1b6c22881330b96 0x12e40e381830dc2 0x21341dc884b0352 0x9620e3c8570fa6))) (q (q (w 0x1d620f1c129005e 0x341c3b3864b136e 0x110411a83af03c6 0x209433b80fd038e) (w 0x2c420885710b2 0x162c1dc807d00ba 0x232c2d3883e83cf 0x2b4c35f421391ae)) (q (w 0x2cd42b882131366 0xf5c4a9864d13a6 0x4e4211841f00de 0x84e10988f48497) (w 0x20f42b881c11291 0x14f436c42518272 0x4e441884b90c8a 0xc2407e8a4a84b7)))))) (q (q (q (q (q (w 0x84c1a3825104b6 0x4e412583af02ce 0x21c42b9886282cf 0x1dfa0b3c167104e) (w 0x3f432581e31a0e 0x107441f89010612 0x32645d6424b91ea 0x28d4184866f0a7a)) (q (w 0x252407e864d1496 0x4e412583470072 0x1e3468384968497 0x1a144e989c10a6a) (w 0x21c443489490c9a 0x1740b3824b104e 0x2840f3858b0772 0x59e005807d02ba))) (q (q (w 0x1afa125c25b106d 0x92c07e8a4b0b6a 0x84e09c8213068e 0x209c43180fd15bd) (w 0x59c21384410426 0xee40f381390142 0x1f402e800b02ba 0x178a005c0230b16)) (q (w 0x9f428f8bdb1232 0x1762e1859d0b2e 0x245c5ed8ac10bc5 0x17ec399872f0d36) (w 0x170c1a3805d0aba 0x222c03f832880bb 0x162c41788490006 0x7bc1cf407d8016)))) (q (q (q (w 0x9d203fca390e4e 0x22bc51884e7079e 0x28645d83090fce 0x1104683864b0ee1) (w 0x219c1ca83430142 0x19e436e86910e32 0xee429489070cfe 0x141403e84fb00fe)) (q (w 0xc24001888b0b06 0x20bc15788611176 0x3b400588490b16 0x162c41783091092) (w 0x1f600588611176 0xebc2138abf115d 0x276c1488a21071a 0x136c5e787e90a5a))) (q (q (w 0x3c41dc889d0a52 0x222c0b8812f070a 0x20bc43088490006 0x1f603e800b0b16) (w 0x108c1fe826f0b35 0x139c55d84271332 0x17a4457851f0046 0x8d2050c3bb046a)) (q (w 0x227406188af14da 0x245c36e80a10772 0x1a4434a8699136e 0xc2403e88bd186e) (w 0x218445d858b105e 0x1f9c458888b1092 0x2c62005c0030016 0x5c444183d91a0e))))) (q (q (q (w 0x64c001838100fb 0x176a001c00b02e2 0x1ac307816f05ce 0x1bf43ab81b90ace) (w 0xcfc4a682b9096a 0x150c1e985c70ef2 0x69c09c88391826 0x69c04885790006)) (q (w 0xc4a005c0030a0a 0x225444c806b9476 0xc2c5865d0016 0x2462bc88c48017) (w 0x331c001800b18f9 0x6fc03d400b8006 0x1de448688ee80f7 0x304c2a182150b8e))) (q (q (w 0x162c32e81391072 0x69c2bc80030016 0x18dc3b640a18006 0x28ec15783d10c02) (w 0x4e405088991056 0x2c001858b0cba 0x2b22005c003198e 0xa0c32c40a180de)) (q (w 0x14e43ab82690cbe 0xd0c1a0808b00de 0xf4c01185990b8e 0x23445c588ed1826) (w 0x141441c88530fee 0x162c005840b0006 0x1db 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,74962293187201910412099615),(2,1805962143481282566),(3,581898014790542441863391010931),(4,1080944732324888602),(5,41210753645754959488409361003692949535),(6,1761313),(7,614076294640216609290952581153),(8,1787947744971800582),(9,1053922586415644778),(11,1058466873409659014),(15,105563720744993),(17,174),(18,68009161614701708844474398),(19,14161666199),(20,8670956108524597166144),(21,13892722831),(22,1139547610627752038),(23,1135012671697158205),(24,132505044115601),(25,8671010151720326799393),(26,1139547609620996210),(27,37783396492972694723559456),(28,1490998),(29,1139547610694778994),(30,128649974784033),(31,1540278906819895327),(33,14362787926),(34,3772978842397303845547784043626528),(37,13893189777),(38,1414163272303001611),(39,14698537099),(40,170159794802573447013674270624883251871770),(41,113259899133976),(42,139104396075234),(43,132506923425978),(44,139104932561077),(45,8855491097759551512599),(46,596749967690404270427043487776),(47,1058472921126355058),(48,8265006138415519318049),(49,5132046387853694033956232042569760),(51,104090266937300808756881576453717178134701170179890043354872209440),(52,32038157726939636452900870),(53,41210246521134729979124869118321762336),(54,132506923630817),(61,1139534413400613009),(62,8892258490609593229343),(63,4685796232328693161147684136353847),(64,9298167925029865488417),(65,123709823328401),(66,54),(67,1121525515335147634),(68,128656686399546),(70,156546505979493699787812038967310193704977),(72,131956428505167),(74,1823976541990764550),(75,62871780211568413543907354),(76,8855301933380123099169),(78,326707297479799010224456539914513796038687),(80,5276205698227399548954),(82,1540294300586926102),(84,136904298643542),(85,4198810397686880237968575770845206),(86,1058472920454709362),(87,86749061111011032009195535),(89,67797768039999964398932169738355474454),(91,26127463994133792572641112112475806934302799896598),(92,1058466873409667279),(93,1841990940500246534),(95,3579439764158967585178246059538173872339894287),(96,34456525915544701768908806),(97,1393961288191071237026515345867653634431639574),(98,916177787583101432530488442964),(99,1012721393541430119660534218762),(100,76473450443706896271777906),(101,14351814606019314769930),(102,1080984317696565360),(103,307039356319764441215959359516),(104,220458792943688),(105,16107044894),(106,58035080966592741019230241),(107,1080984320984899696),(108,131956093378672),(109,131957100331066),(110,8302021227051413110817),(111,139102986346675),(112,72844864969728566370246689),(113,124824800856404757194203143),(114,1044962122311000233),(115,66497856869814173953056908),(116,76472675473257231524511897),(118,41210753645750728026360023694256111647),(127,4612231017211802427484),(129,66196141802114400741752854),(130,1040445325859012623),(131,126456051884086),(132,8892389116448727556303),(133,131956832157786),(134,9664471073),(135,240186664672818719375585697814),(136,4766938253766190357717882698653718),(137,93700753977060328970051606),(139,8670987648569691291822),(140,480498808978236240255278244715874861965334),(141,1540340479806595097),(142,5131994359914743256596150453985312),(144,4746383463504526401776000793239574),(145,6490995069910590485377454237941792),(148,981886983817388059),(151,139104395567159),(157,37783211921949166198521888),(158,1058472921126330575),(159,222846737750257574251306500102),(161,72543850833281343355224119),(163,1062978719373975691),(164,6490995069909336106780441988153376),(165,93695994163116321102151711),(166,1008911880117420065),(167,1013428117349589015),(168,1058472919313989746),(169,41210611604507597074152461537741357085),(170,1711502556964552764),(171,8519206292509740666384859980562462),(173,222657816199240),(175,41210936123061253803760776063729524762),(176,9335065932174168686707),(178,792729752825061391),(180,136904701427881),(181,131957100298294),(182,131957100593242),(189,39881261899389527615064919489227513878),(190,76473745654661374050680946),(191,8892168412026620747834),(192,777492843671939859775008243771),(193,4464634536726974890016),(194,1040449725315375251),(195,187),(197,23021416394821643462998874089004201098487609425951),(198,338961118836927814842548535442753462722586),(200,1670871199909281824),(201,8892195421527541555231),(203,72846488039964288179699744),(205,34759975013187610843996182),(207,1040455773166362759),(208,9150593972440189042721),(209,9298276019114752237646),(210,136905372598441),(211,136355548954703),(212,106393737105170645528297504),(213,864778000075456545),(214,1008911879848984609),(215,777474102996887604790609461278),(216,623984044054771227133366108177),(217,1085494517749375145),(219,37783101264017565484982304),(221,846785444946813311505247305798),(224,86745039725303814443991066),(225,37782510941170765541081120),(226,123708950913169),(227,22655773353403843832757769217119204794948512907295),(232,284745856294081232413839851546),(233,91819019944070),(234,94018043199622),(235,98416089710726),(236,124804368777350),(240,14905419600110310195234),(241,41875103907943641952497364479131246614),(242,74962293205176722878677106),(244,337599988720117791765793691190697895649306),(246,194620672491619),(249,1324114368224616454),(250,71032915135853724371771415),(251,69521315270104604231188594),(252,1121523315238051975),(253,1013423729169260689),(255,1040449725516537879),(256,76473265746556739791331473),(257,8356949506674429261328574121984032),(263,30829084315358019092299782),(266,309521584070432314625576140826),(267,121509928059022),(268,123616834470152191827386402),(269,129206576603278),(270,5030547671036954320631944035401760),(271,9335174030106943537182),(272,7637672708777998164110),(273,284745856257174233466464870422),(274,8855477611153751400601),(275,224307083640904),(279,1342130966025822218),(280,15772000427),(281,139104597410001),(282,596755108650750441159244840992),(283,435581536260639390488881671462789463490566),(284,8855274924974552252467),(285,16643981342),(286,127243907144467348615258134),(287,1053944578930204810),(290,2332739577330310856690096788619295),(292,2332739577330310879208094925471775),(294,14351832620417824284678),(297,4427745561524495253556),(298,132506923581620),(299,93702598165047054264844328),(300,19647258430245742634549270),(303,1121528813870252205),(304,69823067006074602488594465),(305,1139547609687761010),(306,1058466323317891187),(307,14362001441),(308,19647110820264355939172366),(309,71335294263840300300902575),(310,4125806661722910743014263376384913609589063714),(313,20106885871129541728826450433118822422),(314,62476170258213150600646983293805625378),(315,29318849468124207614500886),(316,14942272545964605792262),(317,1058470171944542343),(322,10551929453568162258958),(324,224307486441571),(325,1058472913676066855),(326,9335137991967364071457),(327,8486367044206531452959),(329,2535585958705607738470006073344032),(330,40047212626786383767648961849900335248),(332,2535585955985303265378411156332566),(335,916141522391061676920597569591),(336,1013393482733314071),(337,136355147006072),(338,8265123232001669980187),(339,4543789651821552415300968297791519),(345,8633940996796946661425),(346,11289920813158069854226),(348,29319845736435318991872026),(349,1058472916629209118),(350,4868320570371933720248125938352150),(351,71334888480496226650529822),(352,15089702383366206349318),(353,8338914727844826472562),(354,837769598330101906),(355,9335174026812368273522),(356,549957784193497929607120731413282958934050),(357,950361788171845811),(359,9187564043223227007144),(360,4132561623150076952620),(361,8855301933377975492641),(362,932350686586437665),(363,7869884441453393921042701894287377),(364,14942425704640249831496),(365,1085496718316494962),(367,6368961373795884011951493940174897),(368,34231515423619814515075923824446013471),(369,136904768463029),(370,120410416210065),(376,1085491220019675281),(377,1855580357618270240),(378,15053106169082507141192),(382,4612122900030191558685),(385,123617129618052973334986786),(389,11437526317883373985814),(391,1017933924591100018),(393,4464621025926280839200),(396,1139547061341610099),(397,139103322112160),(398,71947000857817277339220382600986361878),(399,1008905284121591904),(401,1080982122029244558),(402,711654509138894875),(403,27808651550416138681237526),(409,326710122738502948880034163708071736770591),(410,66499000662538279307149450),(411,963870386419859479),(412,1008911880251637793),(413,1139544862318485692),(414,2620635682577669083426277507141292302430101518),(422,247605841542286926641138581510),(424,15052993577442286829597),(427,16926990841650492131721241),(428,5718927555996428787726),(429,36574286156377732552253472),(430,8670956121173276180594),(433,36558212231945481753190616954401185814),(435,123323420671525002857275424),(439,1121528814205984971),(440,963203790936997240536834424849),(441,1499200),(442,131957100085276),(443,37361029557394780168056576227783341733437218488351),(444,8670956121173276205170),(445,138554572914812),(446,9335174030111171895410),(448,16174932113),(449,9298194960924501876829),(451,97024377391585950821515286),(453,1139547061341659251),(454,1085495068646301872),(455,75263971181234360897831026),(459,1117025214175772875),(460,9298239996920775581789),(461,18136064199188913963876374),(462,626470506329994801637519245342),(464,596758131408097944533162475634),(465,9335110967620418527346),(466,118211392954503),(467,41875550185329618828039415127968317470),(468,792358098593123057195991621664),(469,1032479775902164654429017956383),(472,3579060206902842753046),(473,8782716688776668839248514517295126),(475,47524667728132812164930309793295630367),(476,14362820694),(478,8670956121173276352647),(481,916113412467674390415538610231),(482,8338914727845095194738),(485,117570065252510226595323919),(489,299616248522722925113529073690),(490,1950076232918024206),(492,8265069192108837552161),(493,5050916748228279694518374927654944),(494,14020088512500852293692),(495,1486246157188972619),(496,1860004240370647054),(501,614090802119094960405025652766),(502,37783174906860529969782809),(506,8043645209524696244251),(507,34759975013187610776698911),(515,594281042256097556076757401712),(516,136355147202680),(518,2398324455051618361358),(519,8634112154476527411223),(520,47524647472957889377966116950988480543),(524,112131079872064285260906527),(533,9187564042676491477199),(534,26297162157928485549760526),(536,299607786041985620508739362830),(540,72543186917134474973069424),(541,3579082724898160951313),(548,1035933474257379361),(552,36573585126059736060846112),(553,114852565094406981989965883),(557,12470404365078758055954),(558,12470512453668838203410),(559,120410953375858),(561,1098996516981465202),(562,120410684416114),(563,995413179554685074),(564,1121528813870399654),(565,2535588437305548024408092587778074),(566,138554573144188),(570,130306826494066),(571,63774047033422727061168142),(572,188030649032774),(573,27505276271257128777539606),(578,115460667252850),(579,8486511193485508591649),(580,1080987620258463858),(594,986406529921532018),(595,86441553675610017862246425),(596,8670960626971927199878),(600,37222805907832086584262199461485469718),(601,26297162157928485549760538),(603,123615579794298910191771654),(605,37782510941178460310331418),(610,542278794823679445675146977338),(611,990912328974418034),(623,131956831862838),(624,1013424279260496014),(628,1085491219952558233),(629,128656686366774),(633,1139547061341618291),(634,129208120270962),(635,15705358563),(636,15436898419),(637,15705333875),(638,1666451723256750181),(639,34155733486830477442940945),(645,132506923581647),(646,132506251952285),(647,8486430117694817927195),(648,16174686381),(649,4868318102953192130084776423186457),(650,1008911880251703329),(651,309504657079788835163043348512),(654,8486511185786645037089),(657,1080969474289303585),(658,4868253730072366973605221719531568),(659,16108044518),(660,5030577378574623272927198748041247),(664,9150449851753615007760),(665,309520072249192106574746091552),(666,940939013525403961419945697309),(667,113647624244424871515144248),(669,139103993192618),(670,126035128862779262621941786),(672,1032495794575179479080858001434),(677,136355146301553),(678,1139539913844940914),(679,9150404801458388541468),(682,1058470171138973869),(684,15772434602),(687,127008761372807),(690,9187564045425672847533),(693,129206173671594),(704,1819515829223211086),(709,183),(710,100067437764751),(720,710615365687965782955581202463),(721,120410953359474),(722,517286689366230118061172669833153459150879),(727,103670001262959565684015136),(728,8671010166567827824754),(729,139103993192491),(731,1013415479879073825),(732,128657893761120),(733,134154512908402),(734,37783396492972694656450592),(735,124258908258418),(738,132506923434160),(740,1035951624051933391),(742,13724918087124272185396),(743,14905527722240192970804),(744,9335137998011993661554),(745,139104933027954),(746,136905640812658),(747,139104664068210),(750,138554908246131),(751,132506990272657),(757,41209840788751249626629652695998480398),(758,37782326473739374294351901),(761,9150670557277851410639),(762,131951999467550),(763,2765610943144750842626422201123450450489303072),(764,100061396852759),(766,8117553798961654112403),(768,26296202859679909463449626),(769,2535585955985303143781221217329166),(770,113260301795358),(776,126456051654710),(777,69823804556040742889775126),(778,114363102060679),(779,103371201177208933120139334),(780,25234964581),(781,14315123789751604543522),(783,299616248522718419313334919194),(785,15089887040847405711394),(786,6369300612286909530330409959120922),(787,3514655),(788,3547451),(789,37782916774058281973399612),(792,3481873),(793,1139531664017686696),(794,1121528813870096557),(796,8301872549982680375319),(798,3449113),(800,3547417),(801,76473561092630749182853276),(802,1585335794821455904),(805,124528251687765580307496985),(809,1013430876330262673),(810,3547423),(811,277328793864097631546246447120),(814,131955221282874),(817,3186983),(819,563003284097794077),(824,16108044494),(827,9150449853955188408377),(828,3383607),(830,3449143),(832,3547447),(834,3416379),(845,3547457),(846,1121528813870391469),(847,8523382168583599734931),(848,1058472919582457970),(854,9298167939323516395550),(856,3383631),(857,3481935),(859,3187027),(861,3318099),(863,9150593972441799458873),(866,3514711),(871,37783211921946417352228890),(873,132506923581659),(878,3514721),(879,1053968766440915078),(882,1080944184179867760),(887,1139543211574141042),(888,1116972981198831736),(891,1085497266528444587),(893,1121528813869981841),(894,436892596644823057),(895,1013430323420307610),(898,15772295338),(900,3416435),(901,3449203),(904,14020088505352482938909),(905,1950137255880548374),(907,1450155),(909,139104932561010),(911,129207784677578),(917,8892344067255361077393),(918,11806208973589243494429),(920,1139547061341700303),(922,1121528814205984976),(923,94905288935630121780789279),(927,2535600816705977789725482202652727),(933,1116998272919207993),(940,1540278906014588953),(943,86748065148960638278828054),(945,1017933926738837618),(946,711652309847171095),(951,126457662865432),(957,1121528814138736847),(963,131951596527640),(969,131955221004312),(972,7600878292668978028559),(976,9150512881256066441231),(981,1012672734756945604285275889698),(986,792356587177400500631468638240),(997,11806479223652350337056),(998,10551893412126692425745),(1000,1139543210836074669),(1002,837749804301860922),(1004,864771402066083904),(1008,8080601732130087682126),(1009,128656686120984),(1014,1008886590141939808),(1018,837756402579759239),(1020,129207717552282),(1021,37781108803955435071840278),(1022,138554170261628),(1024,1139547061341700304),(1026,1134987379708313724),(1029,864778000343236641),(1032,98967590625448),(1035,129206509232273),(1036,8634004066987234681004),(1037,29319661228462737220427798),(1041,120960977551507),(1046,206723823378488),(1053,1139543211977072800),(1059,1540340481685938263),(1066,936862535235526801),(1075,11806461178467179749408),(1089,7600923336368410181665),(1102,8043744286519219970071),(1104,7505115550092362133623752429551632),(1105,131957100052504),(1108,8855491081260635725879),(1116,130306826485875),(1119,1139547611097522401),(1129,8043645194136902647841),(1132,15705358542),(1138,1139547610090717298),(1141,32040223802813787805122570),(1144,19647221500728248306376718),(1145,777502511240898437642916806682),(1147,1058470171944599667),(1148,136355549659256),(1149,16108011726),(1150,126453434687504),(1151,16108011694),(1152,3383583),(1154,2398346975798534291481),(1155,11437373169657520209951),(1156,623992510224929416717212721184),(1157,10551947470165694996502),(1159,113813010653326),(1160,113813010899089),(1163,3449209),(1165,13873000950870357991480),(1168,3210102781589172961294),(1170,990912325082046578),(1171,4464634536726169583648),(1173,8486484160886587252763),(1174,2892063),(1176,3383611),(1177,138554572243023),(1184,127008023109774),(1185,1819510327235371014),(1187,129206508986510),(1188,86441553801713007995387935),(1189,708131022280062442320593084447),(1190,8855301932278463569979),(1193,10551947470165694996494),(1194,86441775180659589822799886),(1195,13893157006),(1196,1058466322848104590),(1198,282280554095039643588122443794),(1199,11437526296992653131814),(1200,792357794553666578273781809182),(1202,7600896314770914394139),(1205,309514328670813196232205615135),(1206,1139543212648366288),(1207,5111707018196975146580953457221654),(1209,1085491219147604110),(1211,19647258394216945615552526),(1212,4464621025926280831008),(1213,1139544860908757149),(1217,2892097),(1218,1445708812874547232),(1220,1139539913442287831),(1222,3383643),(1225,2580767),(1227,8265136760946588352608),(1228,1040449725382910154),(1230,139103322103968),(1231,120960977592474),(1232,139102919450778),(1233,9335065931070697062478),(1234,36574286156372784414244886),(1235,176479737380920),(1236,2629943),(1239,16926990787607296603275286),(1240,3449175),(1241,309512515282083774287235506190),(1242,3210048751038095417370),(1243,3383639),(1244,188574365188152),(1245,2547999),(1246,626446022704158281875865084041),(1247,15200680102428179562528),(1248,3416445),(1249,131955221053470),(1250,113262583488576),(1251,131955221332032),(1252,3579082717203525926944),(1253,1139547610761887925),(1254,1139547610090455154),(1255,139102919475354),(1257,3416411),(1260,1540340479806816278),(1261,1085494517078286505),(1264,128658297323616),(1265,11843075425293813653526),(1266,19647258443765338347929626),(1267,98416425255046),(1268,131957100101662),(1269,126457662914590),(1270,128656686170142),(1271,26296534919090934823247901),(1272,8486340029205837258813),(1273,5131994359914374330721875517505558),(1274,120410550648986),(1278,792352958149339777467081490464),(1283,16108044462),(1284,132506722107595),(1285,131954281111616),(1286,7084369466306188484638),(1287,1040445877024571527),(1288,284755830743754298146871984154),(1289,3383667),(1290,3039553),(1291,1445719259778662450),(1292,130306021081230),(1293,15906595026),(1294,3039543),(1295,968387732895285383),(1301,9298275992726473170974),(1303,7505328435577908255056601729613842),(1307,136905372786864),(1308,1040455773166624934),(1309,9150512907648506642489),(1310,19647221536763092773609498),(1311,1040451924875935951),(1313,10551803340134145040398),(1314,129207784136843),(1315,1058466322848465038),(1316,131957100380224),(1317,309512515282083774287235506198),(1319,1666466560019808306),(1320,106394327572154627270377504),(1321,74960116241692341310070841),(1322,9297870661063897899023),(1324,139102919475402),(1326,139104060407989),(1327,11585073225236054728730),(1328,1139547611097432178),(1332,1058466323049865370),(1335,129207784562827),(1336,8486470663288824971398),(1339,8855274911783164182555),(1344,12885426206),(1345,14698561690),(1346,767549120744280908782603853851),(1348,1058470171944542378),(1349,111829881506892948957519927),(1350,544759813427198308464242081834),(1351,139104597450972),(1352,1085491219147604166),(1354,1585329197751205905),(1355,132506923524266),(1356,139103993290906),(1358,111829918476942290041921591),(1359,129204025663563),(1360,157786428899360),(1361,9298212975316300472413),(1362,8154158991850325925910),(1364,11437499272096421175334),(1366,309504657042854804172140847118),(1369,139104597278893),(1370,16926990841650492131688462),(1371,7600761199081552486428),(1372,4464634519132641361952),(1374,1121528813870252208),(1377,309519467786282299260091490318),(1378,16175136989),(1379,106390084321065885076029457),(1380,3579028655864109285390),(1381,113260167569436),(1383,131956831895610),(1384,1040449725517127830),(1387,139103993348315),(1388,139103993348303),(1390,16926990841650492131721238),(1391,3579028655864109285398),(1392,1585320400450560032),(1393,1139531116610969715),(1394,29319661214943689786515478),(1395,113262180835386),(1396,26296202859679909463449614),(1397,1121523315976298665),(1398,837768498281513018),(1400,129206576603334),(1402,810742502202261534),(1403,10551974491763392094230),(1404,1139547610761887858),(1405,864790096045736000),(1406,16175136944),(1407,113813010128967),(1409,1121528813870309583),(1411,1085491219147604103),(1412,1058473471284396146),(1413,9335169526511208620205),(1415,8043600154838469697559),(1416,990912328907702387),(1417,139103993348269),(1418,128658297012282),(1419,10551929453568162258970),(1422,9298276035065322029170),(1423,1139547061006073971),(1426,1044962122311319758),(1427,1040455772629491847),(1430,29319845686869884500394006),(1431,1058472370632261839),(1432,1058472371370508495),(1433,120410080518298),(1435,1040445326933483655),(1437,129207382008018),(1439,139103993290962),(1440,9187537018878160076914),(1441,1139547610761625714),(1443,9335137998015349260457),(1444,128658296782878),(1446,3514715),(1449,1139543212648267957),(1452,33853944816827836330737698),(1453,139104597410017),(1454,8043708259925788049435),(1455,11584848044704326213661),(1456,1035948325181456591),(1457,9335169526511544615120),(1460,1058469622188785779),(1462,1116991675178483832),(1465,9187564043226247192749),(1469,132506722107533),(1471,15100780689),(1472,1121528813870358736),(1474,1139531116342124698),(1475,72846488431799445993488416),(1476,1693422187489157176),(1477,8855419042361449373723),(1479,123158188392481),(1483,1288108110657085466),(1484,124806650757288),(1485,1139547610493157490),(1486,8265123232005697019962),(1490,10552235715936553009183),(1492,120410952908914),(1493,1139547607540146290),(1495,9187537021625127215218),(1496,1058469622188793970),(1499,1139539913106604205),(1500,136905372786909),(1503,990912328974811250),(1504,1544798451580813362),(1505,1558357077675171922),(1510,1058466873409249419),(1511,1139531664151781490),(1512,1040418382992457758),(1514,139103993299132),(1515,11806479192865622130720),(1516,11437499272096421175318),(1517,11806479192865622065184),(1520,1053941280395296874),(1522,1139543211641249949),(1523,1139539913106366621),(1524,136904903041230),(1527,9335137998015349252265),(1531,11437373169657520111647),(1532,11806208974138932191257),(1533,94911671576630870917136428),(1534,131956428595296),(1535,131957100642400),(1536,9150449851754554531870),(1537,8486213926217247629345),(1538,34759827362673827502284822),(1539,9298275991627162722397),(1540,9298086840441269624910),(1544,1324114368828596230),(1545,9150666030035837517881),(1547,9298140900131283918875),(1548,9150666051479267893455),(1549,193528878342176),(1551,1058466873409716339),(1552,1058466873409659027),(1555,1058470170803470504),(1558,131956832206944),(1559,8892389113150192607367),(1560,1121530463808970936),(1563,96718677800160054364004384),(1567,1139539913039593587),(1569,138554170458236),(1570,126458871267424),(1571,138553901826172),(1572,1035907084434268175),(1573,128658296766492),(1574,128658297274458),(1581,132505044336838),(1582,981871590654828571),(1583,1585329197751197713),(1584,136355549855864),(1585,129202415288454),(1587,1080990364205138054),(1588,1058470171944542355),(1590,128658297061440),(1591,37783396492990289057120288),(1592,126457663143994),(1594,9298023790046486437952),(1595,2312442299146564760276648040136722),(1596,159),(1597,1441255788969918496),(1598,131956429406304),(1599,940931148534666677368243314720),(1600,1058466322848465050),(1601,139104597401825),(1602,120960977617035),(1604,287236849089221411937397956634),(1605,1878069771875745852),(1610,76473450358084070613123104),(1611,8356976741354039034996823241007136),(1612,123708950945945),(1613,9187564043226314358990),(1616,309519768837001462063827255318),(1617,136354878570616),(1618,284753715308100463677694885914),(1622,8634085138376321482785),(1623,6490985159134950370192605347315744),(1624,7600923336367873310753),(1625,215419400557778545337688121373),(1626,193),(1627,128656686448704),(1628,128657491869786),(1629,16175046832),(1630,126457663193152),(1631,8265123235304366096417),(1632,126458468614234),(1635,131956026753114),(1636,131956831944768),(1637,284752505349182113926925770781),(1638,1008911880251736097),(1639,128657894522976),(1642,284752505349182113926925770778),(1645,12765664862997775466522),(1646,1121528814138876129),(1647,13892837519),(1648,138553901154417),(1649,114363102478495),(1651,13892706443),(1652,1558366973212639306),(1653,131954280882240),(1658,139104395944109),(1659,1540278906819698713),(1662,138554573111420),(1663,62870636662092568835793031),(1665,139103321661585),(1666,2312442301262406305528384630046738),(1667,132506251927705),(1668,12886179873),(1669,12802558351145194414111),(1671,1040449725315539089),(1672,129207314391194),(1677,1040453024387555530),(1678,6368939089060312379133258705018920),(1683,113809252540446),(1688,7932964726946336424000),(1689,1400975)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2404126 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x215c33b83131095 0x254c1e5890a81e3 0x186c136870f0caa 0x414134415d855e) (w 0xd040ae83050c02 0x141414381d10686 0xee2082c2af0272 0x205c3ad415d87ee)) (q (w 0x62c47385f1020a 0x15d446a87ff107a 0x162c07680f10046 0xc2401c41678016) (w 0x84e189874e83cf 0xee407e8c5f1061 0x240436e890b1282 0x9a4348869900de))) (q (q (w 0x79c1098287072a 0x20c2109c0f10272 0xee41fb824b8626 0x84c04581e71282) (w 0x3b401180f102ce 0x20ba0b3c58b0016 0x22ec45b88af12f2 0x59e2c5800302ce)) (q (w 0x1ffc46a85750209 0x2b72109c83d10ae 0x340c3a582518542 0xabc2f882130eb6) (w 0x215c41e818b0272 0xee422a803e8317 0x36c34889b7027a 0x194a109c287072a)))) (q (q (q (w 0xc9c09484b5037e 0xee422a80fd0966 0x108c4a083d7075e 0x1d0c221808b03f6) (w 0x209433b80230426 0x162c0b380ed0006 0x79c0c542138016 0x123415782508317)) (q (w 0x335401c42518072 0x4e40c582510772 0x162c00580ed0426 0x22745ec40ed82ce) (w 0x5b4348813d0cf2 0x20bc45b8287072a 0x6fc4d188bc8317 0xee444e85291942))) (q (q (w 0x62c3a6808b1282 0x22ec41783090046 0x162c0b380ed1092 0x2e001800b0816) (w 0x2c00181710a45 0x5c42bc83d881db 0x226a0b3c0ed0016 0x32c468181a308d6)) (q (w 0x2b9c09c85791106 0x331c006826702e2 0x3b40b3858b0072 0x1092076c00b0006) (w 0xf5c362808b13b2 0x2f64251867f0046 0xe435f80fd1a16 0xce415284550b16))))) (q (q (q (q (w 0x99c0b88061197e 0x3b4005800d033a 0x62e64c81aa82cf 0x84e3a181c50ecd) (w 0x26745ec8a1d1141 0x341338189001e 0x25a007c039055e 0x8c00784430116)) (q (w 0xe407e82130272 0x99c0b884550b16 0x2c00681950332 0x1dc2007c16701da) (w 0x59c00788d3038a 0x5c4005819501da 0x3e05089408017 0xeec007842715e1))) (q (q (w 0x15d443483f70772 0x2184431858b104e 0x2864e2884107ea 0x15d4434813d02b9) (w 0x27140508373104e 0xdca050c84110c2 0x244419c40ed8016 0x241c18186ea82bb)) (q (w 0xd2c122868103da 0xf0c64485750e1e 0x5744ce88710b86 0x342c66d802307ae) (w 0x102c0768039055e 0x341338455138a 0x21bc43580a10312 0x219443083f51082)))) (q (q (q (w 0x14140b8800b0fae 0x7d4139400b8006 0x20e460986710143 0x22dc42988c50b16) (w 0x3b6005800311da 0x3b20aec0fd0c71 0x3b600580030912 0x1ac44641678af2)) (q (w 0x3b42c581671132 0x3b600580030912 0x162c00180f110a5 0x2820b3c00b00be) (w 0x23b446288391826 0x2c02f858b0006 0x2a543ad40a182ce 0x1b5c02f88171192))) (q (q (w 0x7d4011890b1202 0x2840b3858b107a 0x14c20ccc00b01da 0x2b7c3af84370116) (w 0x79a109c1391216 0x9460cc81e78b16 0xaa458489170a6d 0x252430081ef0c9e)) (q (w 0x13d412581f5135e 0x306412883b90272 0x13d40b380a10332 0x3b4005800300be) (w 0xc06d40a18b16 0x24c20341678142 0xeec139895701d6 0x8c41c88c511da)))))) (q (q (q (q (q (w 0x6640f483b88333 0x2c00188c51826 0x59c09c858b01da 0x7a6184816a8333) (w 0x152c0f483130b71 0x2842c580030332 0x92e04984388333 0x57c4a68c99092d)) (q (w 0x8c12589410772 0x3b400580030012 0x6640b381390b16 0x15d468782b284a3) (w 0x7a403782690046 0xe5212dc1391282 0xcfc348807b0566 0x964480837511d2))) (q (q (w 0x25244f785751496 0xee40f4816b01fa 0x664128854b04b6 0xc05081670272) (w 0x22ba03dc58b01da 0x22ec45b805f12f2 0x162c03d882f02da 0x271c03dc00b0006)) (q (w 0x1ec1b940a18006 0x8c109827281db 0x7d44318c190772 0x2184005805f09ea) (w 0xc435886f1082 0x1ec07688270142 0x3b62ba88688143 0xc03d886b0142)))) (q (q (q (w 0x17c04883d880f7 0x1ec005800302e2 0xc03d819d0ce2 0x59e40b80228143) (w 0x5c402f81998672 0x1ec050800b8016 0x23142ba8cac83d3 0x62a109c19d02e2)) (q (w 0x714110418b82e2 0x7c0c4818b0116 0x2840f4821302e2 0x22e011800300f6) (w 0x2860458003138d 0x3b4050800b00f5 0xe001808b10d6 0x5d457082c105e9))) (q (q (w 0x1b74272873d0ea2 0x104c03c80751202 0x2f6c4bb86910d32 0x7b4062400b868e) (w 0x2d4c25a84e480eb 0x33d434c8aed0dba 0x249a03dc3a917de 0x19dc42b88590b86)) (q (w 0x22e4258845085e 0x10bc045807b0045 0x215c412884b0e86 0x1ee2c58003108a) (w 0x1e2455b89850751 0xd1430684b509a6 0x252045c561067e 0xc6400140a181f2))))) (q (q (q (q (w 0x18b41238064818b 0x18c4065832d0146 0x1a4434b81351262 0xd1c5ed85eb12ee) (w 0x23d4157842f11e2 0x1ffc41e875b0f42 0xc240d8406582e2 0x1d2051c83f0eba)) (q (w 0x76c35c80c70dd2 0xb44068822702b6 0x2b8409a84c10a02 0x1b740bb83dd0bf6) (w 0x1a644808a131382 0x170c5ed86910d26 0x2a03ac0a3068e 0x1e6452a821502e6))) (q (q (w 0x2e0b8806500ea 0x134032c1310141 0x32841a385811262 0x226c34882af042a) (w 0x22640a4882b1476 0x126c282800b0fbe 0x32c1b8400b8006 0x1a2c30d8627009b)) (q (w 0xa0c13f82df0602 0x28607c806880eb 0x4c403a8ca112d6 0xabc13f85eb026a) (w 0x20f43ad87a111ea 0x28e0b888d50ffe 0x19941648a1d04ad 0x25409a86fc818f)))) (q (q (q (w 0x2ad407a80f9018e 0xabc184827f0506 0x20fc40188d70eba 0xc2401b40d18a0a) (w 0x3441a3808501db 0x3142c1800b0146 0x21629c858b00f6 0xc2410a81731941)) (q (w 0x5c4042879914aa 0x3142c1800b0146 0x21629c858b00f6 0x32842c0813500c9) (w 0x20ac51d889b042a 0x2c05180850fbe 0x162c2c185390a0a 0x16f2005c0c500f6))) (q (q (w 0x19646488cb0d7e 0x162c03d80c50016 0x5fc5a38aec8017 0x1ee67a84cf16a6) (w 0x215c2e189a70729 0x1f542258cfe810b 0x4fc0208a8308c2 0x126c01783550372)) (q (w 0x10609288590fa6 0x2ec051c2f509c9 0x1040bb80770826 0x3e40778ae10ece) (w 0x269432786db01ea 0x84410385e5122e 0x26c2c180230cae 0xd3c13e87d3109a))))))) (q (q (q (q (q (q (w 0xa9c01b885906a6 0x1ec42c85c3010a 0x215c41286771096 0x2c2c58003108a) (w 0x10a41da841a8083 0x1ba404a82d900f2 0x113c1eb85ad03da 0x14e425a84ad095e)) (q (w 0x1ac450989c900f7 0x1a4409281350262 0xd1c1578bdb03a2 0x93c03d85fe810b) (w 0x195c359870b0e52 0xc0434486871262 0xabc29c820d05be 0x4c409a8125068e))) (q (q (w 0x328412180a080f7 0x4d4098807b12d6 0x1ee04282af0a72 0x1af426081ed145d) (w 0x3d405d84e50dd6 0x2c5c03b80790826 0x1b74385817702ea 0x189434586870c4e)) (q (w 0x235429c849b00f6 0x20f415788f50ffe 0xb04051407b9132 0x23ca03cc0790826) (w 0x3444092826902ca 0x257c5af81ef0f4a 0xe5434886791262 0x9d2050c309055e)))) (q (q (q (w 0x19e436e871915c2 0x195c1038aa90cfe 0x160c28283430682 0x235c40183090136) (w 0x90c04a80c68147 0x2f64196801d040e 0x1a4433c893112be 0x4d409880a310ce)) (q (w 0xc2415785390a0a 0x1a2051c8d71006 0x1a140bb88f300ee 0x2aa433f867b0c4e) (w 0x3d407c8657040e 0xf4c56e83430682 0x200c46b80a10146 0xa5c04d85830a72))) (q (q (w 0x16f418482af0046 0xc6403d80390612 0x162c005809b0082 0x1a628280030b06) (w 0x1a451d85bd1135 0x26c2c1850500f6 0x162c00580410632 0x10418c80650006)) (q (w 0x3c2005c0030b16 0x10600588530b16 0xee41e0882d0a35 0x19e448b81fd120e) (w 0x1a4434a86e50046 0x14941ca84d3179a 0x257a032c0d902e2 0x16b438786811822))))) (q (q (q (q (w 0x254375866503da 0x113c37280150582 0x29dc5c284d3179a 0x5c409281350262) (w 0x5606c87f70a72 0xcfc4a684d317a9 0x304c032801507a6 0x69c00182391072)) (q (w 0x2c2c585790a0a 0xdfc03540698082 0x1a444a88990046 0x16f447740698016) (w 0x162c2bc81a71826 0x1ae03480410016 0x87434985851915 0xd1c011837f0292))) (q (q (w 0x1ac44a81a31136 0x31f4020800b00d2 0xb6c001400b8016 0x2b92034c00b0083) (w 0x162c1e283b90bf2 0x1ae00584f50006 0x1a603580690121 0x22542c589791055)) (q (w 0x1a444c888d0082 0x109c1ac400b8016 0x2e2003c00700de 0x9dc3d184d1087a) (w 0x42415783b901fa 0x162c42b883d1192 0x2e92020c00b0006 0x3f411e81030c9e)))) (q (q (q (w 0xfbc41281090772 0x10f426780b880d3 0xc24092860080d7 0xbc41f8b33055e) (w 0x114441f4077868e 0x133c03bc07718de 0xee459b84a9096a 0x12ba03dc3ef0212)) (q (w 0x12d405c84a9000e 0x42403583b900ee 0xfbc2c5806900f6 0x1e020800b0006) (w 0x232c020c0fd1941 0x42403583b900d3 0x1c42588310d7e 0x1e2c580030016))) (q (q (w 0x3f413b84d10f45 0x2cdc2548d1b0772 0x20f446482af0046 0x8f203bc3ef10ae) (w 0x133c41f407b81fa 0x1b6c03d883901fe 0x12d468d83b909c6 0x2cdc011409b87de)) (q (w 0x26c051c4a90143 0x265c3cb409b87de 0xee407e8cb31942 0x8c59b84a91a36) (w 0x212c41886bf055e 0x162c00380770136 0x1e001800b07de 0x45c59385b103a9)))))) (q (q (q (q (q (w 0x13c00384f50d42 0x1e001800b07de 0xbf4005c4d10f19 0x209c15784cf10e2) (w 0x158458f40779082 0x2a341148a968137 0x1dc04d88710b86 0x209c157886f0006)) (q (w 0x1c43183731082 0xc16d800307d2 0x1de003885d19d6 0x32042138125001d) (w 0x3e1f783bb1332 0x49456f8aff1369 0x3c1dc80fd0206 0x1c431858b104e))) (q (q (w 0x1e001807707de 0x111c2b186f7152d 0x5c42c5800f870a 0x1e9203bc003000e) (w 0x26e3c4854f0082 0x24ca05dc0770cb9 0xc240a780c79942 0x17ea068c0070072)) (q (w 0xd1c4e0835b0b0a 0x5240d1889b0d26 0x262406888951056 0x23e400180070176) (w 0x19205dc58b00ee 0xabc3008579002a 0xee432e80390612 0x1dc28288f90176)))) (q (q (q (w 0x1d2200ac0030b16 0x1bfc1ca81bf050e 0x1e4433c81250d22 0xabc6658bd90c02) (w 0x22544158a3b01fa 0x2ec1dc865d002a 0xc003858b00ee 0x3f418480c6802b)) (q (w 0x10444d40658072 0x54032882b1476 0x23e405d83b90cba 0x2c7200ac58b00ee) (w 0x10627a871f08ce 0xbc2bc8a7702bd 0x26dc4ec406582e2 0x48c0fe869102a2))) (q (q (w 0x2f3463185790046 0x113c232804100ca 0x17e416d854d163a 0x162c27a83c50772) (w 0x1202020c003002a 0x19e44db8bf70516 0x20ac51d81490d22 0x153458e844f0082)) (q (w 0x162c1e283b90bf2 0x56001801509ea 0x1061f784c90145 0x560018007002a) (w 0xc003800f19d5 0x21741b9801502e2 0x2843ec400f802a 0xfbc02784c91046))))) (q (q (q (q (w 0xc0038015001e 0xa342298080800f 0x2fbc18f400f896a 0x20200acb5317ca) (w 0x1c6400780151712 0x19e446280231382 0xabc48385790cf6 0xf642c580390d7e)) (q (w 0x33340d0806104ce 0x1c0b8819d001a 0xfbc2688b10801f 0x33340068003001e) (w 0x242007c171000e 0x5c400183d905b6 0x560078007033a 0x45c59b84d10951))) (q (q (w 0x3c27a801507de 0x1c0018171199a 0x5c41788192801f 0x133404140158312) (w 0x32c42bc809880cb 0x1943c3888280ef 0x133400a819500ee 0xc003817101ba)) (q (w 0xfbc0514065801e 0x374266806500ef 0xc003800f02e2 0x202c0068264801f) (w 0xc003800f02e2 0x2c74232826080cb 0x2494130408189a6 0x5c440580030102)))) (q (q (q (w 0x194007800710c6 0x2041f7890e8103 0xc19c80650052 0xa60b88007001e) (w 0x202c2668015138d 0xc0038171001e 0x202c26680770052 0xc003802902e2)) (q (w 0x15f41ec4007801e 0x16f43fe400f995a 0x162c27583090632 0xc33882a30112) (w 0x5c40078029800e 0x113c01f4065800e 0x1c0328cb680ef 0xe4184807e80cb))) (q (q (w 0x1d2c65088f48103 0x6140758101139e 0x67c0e9869f08c2 0x20e41e804f1472) (w 0x38c04a89430295 0x74434881350cf2 0x1d6a048c2af0726 0x138a051c27f0062)) (q (w 0x24044d886d70166 0x186c32b83710c9e 0x23542c180a30c46 0xc1447a80fd0ffe) (w 0x242051c83d0602 0xc1405181d10262 0x23d41a3883d0ffe 0x3f418c88f51942)))))))) (q (q (q (q (q (q (q (w 0x20f401180830772 0x13ec28288571192 0xc00380650b16 0x2fdc3d580b28107) (w 0xe5451f83b901fa 0x16bc34d86810dba 0x60c3918721084e 0x170c01b85e7124e)) (q (w 0x209433b831910b2 0x162c42687d31096 0x28e041800300ca 0x25457b80191485) (w 0x8ac116890103c2 0x49c1c989e50d22 0x31e0f380828177 0x230c41b80fd0241))) (q (q (w 0x1bc05584e681a3 0x3f403d8ae90db6 0x2ae2de883f055e 0x31c05580691061) (w 0x28c04083b9018a 0x1942c584fb0106 0x15d44764069800e 0x35c372408191ce)) (q (w 0x20418480d10aea 0x36c50383b9164e 0x162c034816b1832 0x194027800709f6) (w 0xe0403240698006 0x2ff403481710672 0x5c40348cad033a 0x109c51f4069800e)))) (q (q (q (w 0x1a7c698874a8107 0x209c437804f00fe 0xd24181835080ff 0x1a1436b8a5f09c6) (w 0x2b7c32689010792 0x49c6658af7136a 0x1bc23b40a381fa 0x316c21084ab075e)) (q (w 0x5141f1843d09a2 0x219443780a30f1a 0x1fc1dc88270fae 0xdcc0118b270fb2) (w 0xc032804f09f6 0x1a443180071082 0x28c1c083388147 0x21a4505806502e2))) (q (q (w 0xa8a032c00700d2 0x20c56f4069800e 0x276c0644083824e 0x1852051c4d3070a) (w 0x49456f80ab884e 0x134449284c70de2 0x2b4407580830f46 0xc027885708be)) (q (w 0x1aec22e89208107 0x195c1a681e100e6 0x8ac11680bb0986 0xab41558aa1060a) (w 0x9dc57b89ef0736 0x2ee07e8127068a 0x283a063c3bf13b5 0x1bc4064c093087a))))) (q (q (q (q (w 0x1e8c01184d1124a 0x160c04183b90176 0x215c3ff88d50936 0x13c41e800711ce) (w 0x162c03480810006 0x1c0b881a11192 0x7643b1406980ca 0x134c4928c8503ae)) (q (w 0x1c044408388be 0x20c1e080a281a3 0xfe452c4083878a 0xc2422f8475170e) (w 0x3e40bc40a38072 0x12da03cc0790582 0x9640bb80f901ea 0x233c3f9836700f2))) (q (q (w 0xd1c184857d15c2 0x1a6436e86911202 0x14fc51e4079986e 0x1e444b28c090e22) (w 0x134426340dd82e2 0x1f840ff825881c7 0x224c06e80e3024a 0x30dc34989c100f2)) (q (w 0xc2405187fd068e 0x19a03cc03908be 0x27bc572879109a6 0x13ac18480fd0dde) (w 0x162c06880790772 0x1a4001800700ca 0x19c2fb87fc80cf 0x5c406880790772)))) (q (q (q (w 0x1a403280070006 0x1c66780230b16 0x5c400780070ce2 0x175c529400f800e) (w 0x19e306860b0ade 0x16ec3708c1b01bd 0x8fc07585d70766 0xc243778ad11732)) (q (w 0xeec01c845f13b6 0x16ea03cc04f078a 0x12d42e089db0c66 0x138c2f383af089e) (w 0x1b84391847f08fa 0x3f411f83b30d8e 0x1c41286770dde 0x28e0b88003070a))) (q (q (w 0x1f4452985d7151d 0x19e26781b300ce 0x139c2718619019d 0x1b84391803f08fe) (w 0x27bc11f83b30d8e 0xe418486ef01fa 0xe1403c83b90146 0x5c4003849b0be2)) (q (w 0x76203cc003009e 0x4940c28adf0156 0x2b445d480a381d6 0x2ae02783c508be) (w 0x33e07e811909c5 0x24c092875f162d 0x249422787d5095a 0x199c2d7878b007e)))))) (q (q (q (q (q (w 0x3f4184804f10b2 0x249440240d1896a 0x1d7c01783470126 0x3f40278b1704b2) (w 0x1194064880481bb 0x4941c384ad17ae 0xc2402780d101ba 0x33c01184b501fa)) (q (w 0xe418480ab0772 0x1a42c5800f00f2 0x278a03cc00300ca 0x2b44657879701d6) (w 0xc0b8845f0106 0x212c2c5800f00ca 0x31c18f408380f2 0x134c4928bcf0fda))) (q (q (w 0x20c1dc89ef0f2e 0x1940b886ef070a 0x212c001800f009e 0x162c03c86bf1062) (w 0x3ac2e081128107 0x31e22f8ad10bce 0x19940f9820b0bd1 0x6c09a8131012a)) (q (w 0xee42188b1717ee 0x240433c8917018e 0xd1c61b86910d2a 0x20c435f80831196) (w 0x141403c884b0fd6 0x194034858b001e 0x1c0b540798006 0x3262c580790107)))) (q (q (q (w 0x109c061811d08d9 0x35c372824b141e 0x36c4bc87f711a2 0x3f406784b5140e) (w 0x2ac1dc80c90612 0x162c007804f000e 0x1e4001806500d2 0x1a6003807917fe)) (q (w 0x5c419c80311029 0x32b40ce8bfd033a 0x5c4003800f00d2 0x32da034c373001f) (w 0x2ac03cc00f000e 0xc032886300d2 0x175c2dd40ab801e 0xebc4ed863315f6))) (q (q (w 0x1bbc2568125136a 0x10f40378a0e8187 0x113c23289210fb2 0x133c06140c9809e) (w 0x2bdc00540c3904e 0x12d427186e10caa 0x1f644928c748017 0x1d7c36b809309c6)) (q (w 0x12b40928b171202 0x3f406480c30016 0x15d443580ab0772 0x21a442080650046) (w 0x1a44138863000e 0xc03c804f001e 0x15d401882d28017 0x1e400583390046))))) (q (q (q (q (w 0x5c4007886910c6 0x132c0b0400b800e 0x2e1c3e88b6c801f 0x15b40338a5d0c1a) (w 0xc626584470366 0x117c4db803f0771 0x30dc50d8691089e 0x13ac3fe8309170e)) (q (w 0xc422382a30112 0x162c0058007070a 0x19c40b880030052 0xa60038cb7000e) (w 0xc600380c501b5 0x6fc34882b30f69 0x50c1ba86790aea 0xc245938ccb17b2))) (q (q (w 0xe407e8081140e 0x31460c83b90062 0xa402784fb001e 0x2c003858b0006) (w 0x13c1f18334801f 0xfe1f18bbe8063 0x3c0188c99092e 0xa400581710996)) (q (w 0x190405b400f8006 0x341c391864f0ece 0xd542f3807b01fa 0xdc2e183b9005e) (w 0x215c33b8859147e 0xe4220849b0fa6 0x2c0148003001e 0x26a41c840378b16)))) (q (q (q (w 0x1963a582a105ee 0x26c1d781271369 0x12341f183b9083e 0xabc220802f00ca) (w 0xc0078039006e 0x1962c5800b0052 0x19e447a864b0efd 0x1d2c15082f71942)) (q (w 0xdc15780651a0e 0xa400584410072 0x20a01bc58b001e 0x36a032c0370b16) (w 0x152a033c007006e 0x11b2034cc130612 0x3f403380691942 0xdc60c83b900ca))) (q (q (w 0x3c014858b09f6 0x6f424b4037800e 0x13242778031007e 0xdc0b580318882) (w 0x1c005858b0052 0xfa032c1710006 0x49c1ba403f8992 0x19e017825901b6)) (q (w 0x26dc09280770959 0x30dc1a3869104b2 0x133406d808108da 0xee407e806900ce) (w 0xdc0188065007e 0x1c0018171001e 0x3e014858b0016 0x1c43480c51415))))))) (q (q (q (q (q (q (w 0x184c6024037801e 0x3f427d8d070e96 0x3f43fd878d1416 0x2c9c3ec807f0772) (w 0xabc01b88710046 0xa4027800b09f6 0x21a443788410006 0x162c0078827000e)) (q (w 0xdc0188a0a806f 0x5c4014800f10d2 0x3e00580070006 0x7c26680150ce1) (w 0xc005800f02e2 0x194c0d54015800e 0x54014c1891932 0x3c0b8801f099a))) (q (q (w 0x152001c0030016 0xc46c800309f2 0x4a45ce84a08017 0x13e4285400f9092) (w 0x102200fc003002b 0x41c41b40378006 0x2c0018730807f 0x19609289a08017)) (q (w 0x1a627c8ad911f5 0x13fa03bc00b0006 0x11e41dc4079850e 0x291c50f8a59075e) (w 0x13c06b824b0dca 0x1dc293407b87de 0x20d2005c0030016 0x1de1a3857f01da)))) (q (q (q (w 0xabc284867912bd 0x2244415821d0d22 0xd1c2c580770292 0x31c46238ca30b86) (w 0x186a03bc00b0006 0x169439b407f849a 0x1a4c498898d1382 0x1912040c3470d22)) (q (w 0x1da041c68b0dba 0xc54475401f803e 0x20cc02482430f96 0x85436780810276) (w 0x4e425c86030a66 0x20c203bc3470b86 0x1dc085408186fe 0x1de0018c610b16))) (q (q (w 0x31a413d804f18cd 0x2b3c67e807711f6 0x14e4005800309f2 0xd6c0404077803e) (w 0x170c29083470046 0x232446088c51196 0xc00f80771096 0x2c62180778016)) (q (w 0x1dc204400b8006 0xc242de40818006 0x2c040858b007e 0x2e0018077162a) (w 0x318447a80778716 0x341c3ba40818006 0xa845ec409b8f36 0x2de1bf883e8157))))) (q (q (q (q (w 0x341c42c86790156 0x341c3bf8317192e 0x2da055c4410b06 0xbc3d2812707a6) (w 0x216462380230156 0x2c040800300ee 0x33f4034852680ef 0x5a03bc00300ee)) (q (w 0x7c01b4017899a 0x2364220805c806f 0xc00f8037162a 0x2d62005c0770016) (w 0xdfc26f401f8fee 0x23fc6308309006f 0x2c6308acf0b7a 0x31b2005c00300ee))) (q (q (w 0x2c0018cbd002a 0x2e001800b1992 0x211200ac1f112bd 0x177c3a187cd00ae) (w 0xea43488901070a 0x17641281710ac2 0x8da03bc3a50045 0x168c5b1408180e2)) (q (w 0x12d421380b88157 0x5da05bc4e309ce 0x110410140b98c4e 0xe5c4b940c39a0e) (w 0x341417b40c58882 0x5430d40c98616 0x32407c80cb0182 0x17ea00ac1370266)))) (q (q (q (w 0x13da060c5030a02 0xcbc15487631762 0xa4457640c98d0a 0xdfc41285d100c6) (w 0x18c54c812880c7 0x2c2c1bf805d024a 0x2c5456788570016 0x5202ec0030046)) (q (w 0x19fc1c887cb06a6 0x17cc0d440158d32 0x1b745678c71162a 0x1d9c08d842280c7) (w 0xa14683844100de 0x1b7403183b90352 0x4a400a86270d8a 0x20943e9884d1092))) (q (q (w 0x31c4427802306fe 0x1f5200ac857159e 0x29a44ac84650126 0x31c40928015009e) (w 0xf8200ac023162a 0x1e2c1c88691017e 0x18e42c87d3005e 0x34648086d70c89)) (q (w 0x3440bb806f0435 0x17cc42540d1887a 0x240406140d181a2 0x3441dc81c7162e) (w 0x20942bb857b00c6 0x8c1bf8677002a 0x2b3c6388b15109e 0x2c02e885910ae)))))) (q (q (q (q (q (w 0x170423140638006 0x56426280c38276 0xde41ae83bd005e 0x3461f7804f10b2) (w 0xee458b892d016d 0xee2068c17101a2 0x1bc01780d78862 0x11044b980170742)) (q (w 0xfbc068884b185e 0x19dc00a80631092 0x17442c837f104a 0x2b3c6388b150046) (w 0x56005800310ae 0x318420480571945 0xc243088a3a80bb 0x1a6c63d833a80c7))) (q (q (w 0x139c49386e10b82 0x15840318b87084e 0x162c39888d9188a 0x2043a040d18006) (w 0x3dc07d869b0f9e 0x2b24370850301fa 0x109c273892715be 0x111c4004081970e)) (q (w 0x34600180d101bb 0x38e4a6857713e1 0x1a4449885b30661 0x136c5ea40ed8722) (w 0x3b419f80e30a4e 0xc2409c852711f6 0x54001805d09be 0x1742c580d10216)))) (q (q (q (w 0x15c47740d18006 0x311c62188e10aee 0xe1a068c00301a2 0x17e404080e3824a) (w 0x22c1c880ab0772 0x3740118c450bbe 0x23642c580630ac2 0x344001801500ba)) (q (w 0x113c24240818016 0x2f3c4f985e7058a 0x12d46258723124a 0x103c06789ef0766) (w 0xfc1e283090772 0x22e27b81710b16 0xdfc4f083c50b91 0x8c585823f0116))) (q (q (w 0x204027806b09ee 0x344001801500ba 0x25e401b406b8016 0x2dc36b89b700f6) (w 0x149c1d185c9185a 0x17403588fb11fe 0xde00580d10006 0x232c0378aa102ed)) (q (w 0x56425a84c903ee 0xde41ae8bbf024a 0x1ae1f7804f02e2 0xc244338a85162d) (w 0x1954340858b107e 0x1ee05b86e10d36 0x1bc0178431107d 0x30bc4b9801706fe))))) (q (q (q (q (w 0x1ac1dc807b1196 0x15dc1f788ef0046 0xdc4708c471886 0x2c001805d01a2) (w 0x1a4c0a4402f802a 0x8c1a3837f0756 0x330409c82b90016 0x17c40018383002a)) (q (w 0x15fc3c84037805e 0x2414150809b1a0e 0x19d411781df056a 0x2fc00880050cd2) (w 0xcc40e780bd0092 0x1a4400c89310e6e 0x18c5eb89b31496 0x4e401b8c4506fe))) (q (q (w 0x328c01185391982 0xd1c005800311b2 0x462c18015005e 0xeac349401980ae) (w 0x162c01f8037986e 0x642048c4d13c2 0xbc1a3800b0006 0x31dc5ed4049802a)) (q (w 0x1a4439b83310182 0xc4405a86851382 0x193448083150612 0x24c4a989b30dbe) (w 0x31409c806f011e 0x12400c8409189a 0x8c1a3800b0022 0x460018015005e)))) (q (q (q (w 0x30b41bf803709bd 0x540178023068e 0xc0088c610216 0x57452540198016) (w 0x641bf84df0612 0x8c008810b18c2 0x4601780150006 0x256423280930de1)) (q (w 0x7da00cc04f14d2 0x301c0ac8aa1172e 0x494027817106f2 0x17fc31180b2806f) (w 0x155c5ed855d0486 0x27044d886910dae 0x240418283010452 0x9641cd864d0c9e))) (q (q (w 0xdc1dc80fd162e 0x64092837f107a 0x328c46483ef0046 0x17c446a87ff0812) (w 0x12d40aa4019868e 0x49415484c70b76 0xde22f825905ee 0x1fd426881811571)) (q (w 0xdc0758ba914e2 0xd1c0b8845f0072 0x270434889310cf2 0x96201bcbd70d26) (w 0xee42fc804981c6 0xdfc0318bd7006e 0x4400c8347188a 0xc0058015005e))))))))) (q (q (q (q (q (q (q (q (w 0x1ae037895880bb 0x79418484b50185 0xd741de8039177e 0x40a03dc3ef009e) (w 0xcc2040c175024a 0x19d41218005026a 0x3dc07d82b512ba 0x18a45ed8d1d0102)) (q (w 0x2dc370869b0caa 0xc4435f88330f9e 0x14e41a383150612 0x494035400587de) (w 0x20c458b82850103 0x1a6448086dd016e 0xee40028bd70d22 0xd1c02e837f00f6))) (q (q (w 0x5401780110032 0x1601180030016 0xc241dc840f0091 0x162c01f83c5186e) (w 0x6400284f713c2 0xbc1a3800302e2 0x160058011002a 0x31242278cf70ed9)) (q (w 0x341c26681bf095a 0x5e4092850f0dfe 0x24044db85f904b2 0x2f5c01b86910772) (w 0x328c011837f00c6 0x5401783470006 0x140b8800b0022 0x2a441d083c68033)))) (q (q (q (w 0x641f78441185e 0x1400580110006 0xb0c06b803e8033 0x1bc04986df061e) (w 0x23640628023009e 0x1400c84f70812 0xbc1a3800b0006 0x2da002c011002a)) (q (w 0x137c61b86990dba 0xbc00a8c2d06fe 0x23ec630852711fe 0x660088003000a) (w 0xde1ae81250191 0xee42188081162d 0x1a443498901006e 0x641bf84df186e))) (q (q (w 0x23ec47f852718c2 0xbc1a38011000a 0x160058003002a 0x1400180571979) (w 0x31b400280031992 0x2152002c003000a 0xa5c2228cff078e 0xce46168c450046)) (q (w 0x62400181710a2a 0x2e002819d001a 0x23ec03e857f0135 0x300a008c195031e) (w 0x440b8828f038a 0x6ac3958778802b 0x7140c940198312 0x71404c402f82e2))))) (q (q (q (q (w 0x15dc0118019005e 0x5c40058011002a 0x2e00281950006 0x462508a9f0bfd) (w 0x332465e83810325 0x5c400180050016 0x1d7460b86fc800b 0x25b2005c8cb1136)) (q (w 0xc842f740158896 0x158457c40198baa 0xde38f84ae805f 0xfe0ec81f91731) (w 0x13ec2d6844f167d 0x15d43f9405d89e2 0x286c1b78bbe80c7 0x1ee22f852b158a))) (q (q (w 0xbec10481cb041d 0x6c1578bd90262 0x254c3b34047808e 0x2504247806f161e) (w 0x1f607e80ef0772 0x1b82040c125133d 0x12d427189410e26 0x3ac02780a3098e)) (q (w 0x317a045c45f15a2 0x279c2df408f8dba 0x122463e4027804e 0x1b8458783d48127) (w 0x26656484e70272 0x1e52051c4bf0bd9 0xf446140ab9932 0x16a4237845a807b)))) (q (q (q (w 0x12d419e40b78b5a 0x26e43ac40bd889e 0xee442b8767061a 0x21645638852817f) (w 0x1292061c8490e86 0x1b92062ca3f07c6 0xb2c47240c9964e 0x13c19a40cf939a)) (q (w 0x8a068c4c907de 0x7ec01140d78aaa 0x3ae5d7802281bb 0x8a076c26b0045) (w 0x2bac01140f18766 0x396072802281eb 0x8a07bc2950045 0x2c9c01140fb877a))) (q (q (w 0x40637d802281ff 0x8a081c8190045 0x3840114107828e 0x4265f7802281c3) (w 0x8a089c24b0045 0x32401141178366 0x8e17280228193 0x2a7208cc00d04cd)) (q (w 0x2a2c27a411b9456 0x15dc3e1412189e2 0x1cfc08c41238f7e 0xd1c3dc86ad0276) (w 0x65c27341318f92 0x11c44db81ba8267 0x219c2288ab90d22 0x15c3e141378612)))))) (q (q (q (q (q (w 0x143df857713d6 0x138202bcc79196a 0x1db209dc44119be 0xeda09fc7911a0e) (w 0x32d46644143996a 0x494035892a828b 0x251a035c60115d2 0x51e2bb875311fa)) (q (w 0xc1c0a4c48f0ee9 0x51e2bb814700f2 0x2408984010435 0x42c25a8139028e) (w 0x23ec56783a30076 0x51e02b8c2d00d2 0xee59784010075 0xea0a7cb8b0319))) (q (q (w 0x23ec0918069028e 0x148a01dc14500ae 0xea0a3c51d0aee 0x50c3d8403b98f2) (w 0x1eba0a1cc79196a 0x72c03f415198f2 0xa140a58b170036 0x55624885b680ff)) (q (w 0x174c641415f98f2 0xee01d805700d2 0xfb4034c1490085 0x15c17588e100d6) (w 0x32d466482af0076 0x2a22035c12311f6 0xd1c4b5809d0452 0x14e4035857711de)))) (q (q (q (w 0x2b3c15784f90076 0x23ec65a8cc9185a 0x6dc0e8406b8246 0x42c49584b90293) (w 0x32d466483470aee 0x9ec38f84a882c3 0x584670416587de 0x48c03581650666)) (q (w 0x32d46168cc911f6 0x31e456784f90076 0x1ac65a814680d7 0x1cdc470406b98f2) (w 0x193419986850aee 0xabc01d817515ba 0x48c0ae810b0272 0x51403584f902ca))) (q (q (w 0x51e63c88fb159e 0x58616a84d70051 0x51c035816b996a 0x1a2035cc7911f6) (w 0x1a617580fd01de 0xfbc1ae8aa5177d 0x12bc03780bc828f 0x2f61f7895914d2)) (q (w 0x2f6c0db82190165 0x26c434886d70602 0x5d4327890104b2 0x51c02180bd024a) (w 0x15dc3f788cd00d2 0x12ca034c34705d6 0x13441d78b3b089e 0x291c021812502b2))))) (q (q (q (q (w 0x319c08980fb12b2 0x15c0278069019a 0x1ac2fa88fb05d6 0xc8a034c03b19fa) (w 0x2c5c2728043084e 0xeac037864d0db2 0x42c25c81391586 0x17d467e834700d2)) (q (w 0x2b3c0a28c2d11f6 0x1a603582eb0076 0x23ec0348bb11661 0x31fc00f40bd80d6) (w 0x188c38a85cd0bf6 0x3045ed84bd0486 0x274c4e086910022 0xc1418081cd0452))) (q (q (w 0x292c23d864d1202 0x42c09c815d1216 0x17d467e8347017a 0x14e465a8acf1992) (w 0x1ac01d80570bc2 0x48a008cc7900d2 0x30b4664819d18f2 0x58200fc011196a)) (q (w 0x4400f88fb18f2 0x3b42ce4011996a 0x442b1843d07ca 0xee1838356803f) (w 0x1a6431829910c1 0x1ae4a489930e6d 0x154c1eb855d0c55 0x3f403440bd8ab6)))) (q (q (q (w 0x13e436940698f62 0x32d465e40c18022 0x311c0418736819b 0x33462289eb1982) (w 0x30402a8c71055e 0x121c00f801109f2 0x3282060c01f196a 0x302066c30701e6)) (q (w 0x26a448340c198f2 0x4944fa40ed8722 0x8a438b839b0b3a 0x3ee54b856307d2) (w 0x27ac247804301fa 0xdf4623834718f2 0x15c06082eb0022 0x7c6388cb5197a))) (q (q (w 0x171438b8a968217 0x38c48241238b46 0xcdc572876d17f2 0xd1c08581230086) (w 0x3114175837d188e 0x27ac6388cb5197a 0x15c00880c118f2 0xbcc65d40e3803e)) (q (w 0x2d0c4a5833f1202 0x5f42b0804315f2 0xbb40ba410b85d6 0xcbc349864d17ae) (w 0x311c1a380830756 0x38c66081390216 0x311465e8c7113d6 0x30463c801f196a))))))) (q (q (q (q (q (q (w 0x31e424380570022 0x32f2060c01f196a 0x4fa071ccb5003e 0x1fea04dc09b0afe) (w 0x13a44f5810b81fa 0x26a091c76f0136 0x48c66084550146 0x311c2458043019a)) (q (w 0x38c63882af00aa 0x7c008805705d6 0xba02ac4f90182 0x7c638402f89aa) (w 0x48e683876081c7 0xbc623834701f5 0x3ee63c860501fa 0x193448285410135))) (q (q (w 0x1ac4a481390552 0x122c02180fb1982 0x32f43028c47068e 0xbac00f8cb518f2) (w 0x440608055005e 0x342200fc0e300ae 0x30400f81890a1a 0x10a008ccb50022)) (q (w 0x2842548d1b0286 0x7e175801107de 0x31e4017c3eb0f75 0x32d41758011000e) (w 0x32d400389c280ab 0x15463c8011027a 0xfbc050801680af 0x326419b89f2802f)))) (q (q (q (w 0x26e3e3804309b2 0x1f2408d8a15186d 0x5c3dc84550136 0x26e3e382eb0086) (w 0x34462e861f0f01 0x1ebc3d889c30136 0x4400387c7141a 0xbac02b8055196a)) (q (w 0x1344610405598f2 0x1f1c515813080af 0x26f406a80b08137 0x136c04b812501d2) (w 0x1ee422a809b087e 0x270c019802b00ae 0xce428a8ccd0f76 0x283402a81190312))) (q (q (w 0x1ec43d782eb0f8e 0xae65a8011000e 0xd1c39f870b02ad 0xce3e387c90236) (w 0x1ee401984d90051 0x1f1c5068119002e 0xb544e187b105d6 0x1c3d7802b1386)) (q (w 0x31e402a8cb50022 0xa64c18132802f 0xea2015c5bd0f91 0x16f43e485610052) (w 0x1ec417587c7141a 0xa341ce40298f76 0x99404d4033825e 0x3466680e10066))))) (q (q (q (q (w 0x1f1c50687bb0052 0xe72014c7b105d6 0xac09784d90212 0x7745fd402b8f8e) (w 0x254332866b04ae 0x19e4498895f003a 0xf4c348812d0256 0x1e041a2872d0446)) (q (w 0x1f1c28285390056 0x125a00ec2af0f4e 0x341c012402b801a 0x1ec4014801d0056) (w 0xbac3e38a0d0f5e 0x5c65a8011000e 0x31e415d401798f2 0x5c0088cb5000e))) (q (q (w 0x15e456c885c800f 0x7c4e24017996a 0x17465a870f0caa 0x7665a8841055e) (w 0x217436b816714a1 0x1da425385791202 0x7e430886b091e 0x115409084190489)) (q (w 0x74430801f0086 0x21ac157801709e2 0x4429c88410f62 0x5e1758cb5000e) (w 0x4e4157803b0f25 0x76663865d091e 0x197200fc00715b2 0x10c56c8cc707ee)))) (q (q (q (w 0x7e175801f004b 0x2b5c00f8ad91385 0x2edc01f401f802e 0x41c52e83350bfa) (w 0x442b384cf07d2 0x7c61f8029800e 0x27448280528067 0xfec19f81291a36)) (q (w 0x159c52e860909b6 0x1c29c85d9091e 0x170450b403f8022 0x197455989fd055e) (w 0x155c29d83fb07fe 0x14e27885690462 0x7202ac48f0f25 0x1c00881690776))) (q (q (w 0x14ec1838054803b 0x745cc823100a6 0x286200ec007007e 0x2d7403786090a92) (w 0x3b43008ae9067e 0x14e26d897a807f 0x10c42484550962 0x15e401f40578bb2)) (q (w 0x1e5201fc0fd02f6 0xabc13b83f700a6 0x10c07e85d900ae 0x5c00f8033003a) (w 0x2f9a029c2eb000e 0x2124007845519d2 0xabc527803e801f 0x3c4368870f001e)))))) (q (q (q (q (q (w 0xf5c02180fd09e2 0x7411885690aae 0xbac00b8033003e 0x1b344d880a4807f) (w 0x1e42007c849001e 0x9dc29d83fb17ce 0xccc2bc800f055e 0x8c42ab83d7007e)) (q (w 0x7402180fd0ad2 0xbac00b801f0066 0x206c2138420801f 0x115421683e500de) (w 0x10c07e88490cba 0x1c24136403f85d6 0x22c43f383430682 0x2f6408880ed0cf6))) (q (q (w 0x141429c803f055e 0x10c07e85f10bc2 0xebc10282eb003a 0x15e008800702d2) (w 0xfc30b82af1781 0x15c17f85ef0b82 0x2e642978169075e 0x740218053001e)) (q (w 0x5c17580070022 0x3e019801f09e2 0x29741fd8d1b1385 0xeec4e1401d8ace) (w 0x14ec4e1403f82d2 0x7401f8b990462 0xda42b38608803b 0x211c0b4403f8bb2)))) (q (q (q (w 0xafc5e1855680a7 0x2e642b4823106d6 0x2d340d7803f00a6 0x1c3c38686290d8a) (w 0x74021812108aa 0x3c3d787b9055e 0x4400b801f0066 0x92007c2eb000e)) (q (w 0x1dcc00382eb091e 0x32d443182a50076 0x1a00bc84b055e 0xa9401d8773091e) (w 0x212c1578cb510c6 0x11542bc8244803b 0x5c278801d0086 0x23141578033115e))) (q (q (w 0x14e4007884b0f76 0x1764119400f85d6 0x1584084896d059e 0x1c007852b025e) (w 0x14bc592400f8022 0x3e63c800e802f 0xfc57d819d15e9 0x31e407a8b13199a)) (q (w 0x3c0088007196a 0x960068c3e803f 0x2e642b482310401 0x48438686c500a6) (w 0xfc06a8025197e 0x31e40308339199a 0x4640088007196a 0xc7a00fc01f001e))))) (q (q (q (q (w 0xfec52e40339626 0x5a01dc5670aa2 0x1c01d803315b2 0x7c007800d0022) (w 0x5e012800e801b 0x15e463c82450f75 0x13c400b88af08aa 0x212c46282af001a)) (q (w 0x3c08c8539003e 0x14ac00a8b8e801b 0x1c65a800f001a 0x3d4408400d8022) (w 0x159c26a855914ba 0x159c52e400f9626 0xa40a0836c802b 0x32d45b487f917aa))) (q (q (w 0x342658015001e 0x2eda00bc0070022 0x34265801707d2 0x2e6426a8014802f) (w 0x1c245800c802b 0x5a41d78616803f 0x10c14f870d0d8a 0x13542b386070b82)) (q (w 0x3400784f1002e 0x31e400382eb0022 0x44003800f002a 0x3222007c01f001a) (w 0x331c32e8c79064a 0x17041f2848b0086 0x2f9c5598bb7067e 0x3c09784d517aa)))) (q (q (q (w 0x1c175800d002e 0x29142af81d4801b 0x23dc01b871f1046 0x3e00883e90ab2) (w 0x1ebc03080fd021d 0x32d4420884b108a 0x12a46998216802b 0x441f485570142)) (q (w 0x270c1f68054802f 0x31e41bd865d138e 0x340038cb5003f 0x42c56582bc804b) (w 0x19744e182af01fa 0x134463c8ccd06f6 0x5c0128043183e 0x5e00682eb196a))) (q (q (w 0x271c15783471421 0x12bc092837b0cba 0x286c2028a3f089e 0x32d400b88b90806) (w 0x3c278800d0022 0x1c5c51b400f87d2 0x44003800f152e 0xa4c63c8060801f)) (q (w 0x1f4c42588591092 0x5e0068539196a 0x3292012c06910e1 0xa63e488bd182e) (w 0xce3dc87a70525 0x2c5c5c5828100fd 0xdc01987ba806f 0x13f45eb8bdb060a)))))))) (q (q (q (q (w 0x189c33e870b0d22 0xcb434586871262 0x32d40128029068e 0x5c157800d0a72) (w 0xb3463c82eb0086 0x156407a82291022 0x3c2058011000e 0x1f2412488bc802f)) (q (w 0x115c0db80908053 0x1c3c1bb85ad0166 0xc0418286c70dc2 0x1f9c44e80ed063a) (w 0x10c45b88b10f72 0xce1a382af05d6 0x4843e181b70321 0x14e4019806b0972))) (q (q (w 0xabc17580430a0a 0x22ba01bc34709e2 0xa401b87bb00d6 0xbac0218539004a) (w 0x25ba014c4f1055e 0x1f2445e80fd08aa 0x27409c8148806f 0x271c4e1839905c2)) (q (w 0x32d46638c7d06f6 0x31e4006865d0a72 0xfe63c89c28077 0x2cb40bc807304f1) (w 0x31e40f087af00fa 0x1a6c32a839306a6 0xa1c3708301060a 0x12e4061843700f2)))) (q (q (w 0x212c42c88490e86 0x1f4c426884110a6 0x1c00882eb196a 0x2664699870480a7) (w 0x1aba02ac3e51282 0x1ee43f383df06ee 0x15e45b88b1117a 0x17665a83a70f75)) (q (w 0x15c1d784550859 0x28641668af100de 0x154400b8c270806 0x10c014802501ea) (w 0x14e41758cb500aa 0xf9420580070022 0x3c0b3805d00a6 0x17801a))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(1,1117019714067316767),(2,136352328269855),(3,136355213951031),(4,1080944732324888602),(5,623989487689438337707791056927),(6,1139539910824190007),(7,8670978641369026682935),(8,129208052826167),(9,1053922586415644778),(10,67707446794734000067264567),(11,39881606794464040703642761052058738720),(12,1121523862712033394),(14,39050616175739965494661144911531999263),(15,5111783786803267270888141515284535),(17,14698537105),(18,343041848662228659143485667098133761810464),(19,8338860649461973041266),(20,1544935115982392533957481540438516626258818003328058187808),(21,16644243489),(22,1139547610627752038),(23,614090803299731630316943835166),(24,614091105568201633057371046002),(25,1471358865747351958415935081849678510956568807602722889760),(26,1139547609620996210),(27,41875103893079897819969075085325033504),(28,1490998),(29,4868360204402754637155699582754848),(30,128657893703713),(31,16107814942),(32,1058472921126363343),(33,14362787926),(34,3772978842397303845547784043626528),(35,51509917566327511716495674917269979151),(36,53339715418759613272375470605117677590),(37,13893189777),(38,7890565455356656166736593024065546),(39,14698537099),(40,170159794802573447013674270624883251871770),(41,343044507463100438537106077286294824083488),(44,139104932561077),(45,8855491097759551512599),(46,5111761499046967445958431825199134),(47,1058472921126355058),(49,15704399907),(50,139102919450651),(51,343044507442738791097651472728267088453654),(53,2535526531840143661293822783258655),(54,132506923630817),(58,10505725093935134790259932359498963096591505956874),(59,14430101639),(61,9187564043225844605042),(64,120960977592347),(65,1418702608608747552),(66,1440709695088790139687676128870689772489472016629585149983),(67,1121525515335147634),(68,128656686399546),(69,4685798709417993086737063210123295),(70,156546505979493699787812038967310193704977),(71,1932106369058725905),(72,10505680474750054669412210551738883693013318754322),(73,1080983771161706592),(76,4422015949713124204867180283813902),(80,127007486197895),(81,4612095891077415190557),(84,136904298643542),(85,8302016731697786863644),(86,1058472920454709362),(87,86749061111011032009195535),(89,67797768039999964398932169738355474454),(91,916177787546131378791088799762),(92,1932061834408574990),(93,85315159272417455037011896745006965187313896180146205),(94,581900129045392941349270601788),(95,614082943879771398753428652087),(98,1040451924875927666),(99,62480003920862672815812206777862651959),(100,72544072590567129333448816),(101,14351814606019314769930),(102,309519769648685224554079191065),(103,76473745587089785239273586),(105,16107044894),(107,129207784562861),(108,131956093378672),(109,131957100331066),(110,123708951314577),(111,139102986346675),(114,127558852821161),(115,66497856869814173953056908),(117,1121525515335049330),(118,215421214094086426220741001247),(123,4888575760105759737254139246346384),(127,127008761307271),(128,136905372786833),(129,1053955574583402668),(130,95038284206042930460511283998984472333722855202260883065394159633),(133,309511306134885213076501815325),(134,9664471073),(135,240186664672818719375585697814),(137,1080977719821459568),(139,132506654998697),(142,5131994359914743256596150453985312),(145,8892344040316117172248),(151,139104395567159),(155,1349350269887736211900756742236427886933762080),(157,1085491219147260063),(165,93695994163116321102151711),(166,1008911880117420065),(167,338961118836927814845204875627904517799967),(168,12482723870),(169,41210611604507597074152461537741357085),(170,1121520015159574561),(173,222657816199240),(175,136904298725409),(176,1013423728498032673),(178,129207784661199),(179,15772278929),(180,136904701427881),(181,123708950954017),(182,131957100593242),(195,187),(201,8892195421527541555231),(204,8670978634772359921697),(205,34759975013187610843996182),(210,136905372598441),(214,1008911879848984609),(219,37783101264017565484982304),(224,86745039725303814443991066),(225,37782510941170765541081120),(232,284745856294081232413839851546),(236,124804368777350),(240,14905419600110310195234),(241,41875103907943641952497364479131246614),(249,1324114368224616454),(250,71032915135853724371771415),(271,9335174030106943537182),(274,8855477611153751400601),(280,15772000427),(282,596755108650750441159244840992),(285,16643981342),(294,14351832620417824284678),(297,4427745561524495253556),(298,132506923581620),(303,1121528813870252205),(305,1139547609687761010),(322,10551929453568162258958),(324,224307486441571),(345,8633940996796946661425),(355,9335174026812368273522),(359,9187564043223227007144),(361,8855301933377975492641),(362,932350686586437665),(363,7869884441453393921042701894287377),(364,14942425704640249831496),(367,6368961373795884011951493940174897),(369,136904768463029),(396,1139547061341610099),(397,139103322112160),(398,71947000857817277339220382600986361878),(412,1008911880251637793),(433,36558212231945481753190616954401185814),(440,963203790936997240536834424849),(442,131957100085276),(443,37361029557394780168056576227783341733437218488351),(445,138554572914812),(448,16174932113),(454,1085495068646301872),(455,75263971181234360897831026),(472,3579060206902842753046),(482,8338914727845095194738),(492,8265069192108837552161),(493,5050916748228279694518374927654944),(502,37783174906860529969782809),(506,8043645209524696244251),(507,34759975013187610776698911),(518,2398324455051618361358),(519,8634112154476527411223),(520,47524647472957889377966116950988480543),(533,9187564042676491477199),(541,3579082724898160951313),(548,1035933474257379361),(564,1121528813870399654),(566,138554573144188),(605,37782510941178460310331418),(633,1139547061341618291),(634,129208120270962),(635,15705358563),(637,15705333875),(648,16174686381),(649,4868318102953192130084776423186457),(651,309504657079788835163043348512),(659,16108044518),(666,940939013525403961419945697309),(670,126035128862779262621941786),(690,9187564045425672847533),(693,129206173671594),(709,183),(710,100067437764751),(720,710615365687965782955581202463),(732,128657893761120),(743,14905527722240192970804),(745,139104933027954),(746,136905640812658),(750,138554908246131),(762,131951999467550),(769,2535585955985303143781221217329166),(770,113260301795358),(781,14315123789751604543522),(787,3514655),(794,1121528813870096557),(798,3449113),(801,76473561092630749182853276),(811,277328793864097631546246447120),(814,131955221282874),(817,3186983),(819,563003284097794077),(824,16108044494),(828,3383607),(830,3449143),(845,3547457),(846,1121528813870391469),(854,9298167939323516395550),(859,3187027),(878,3514721),(879,1053968766440915078),(882,1080944184179867760),(900,3416435),(909,139104932561010),(918,11806208973589243494429),(922,1121528814205984976),(923,94905288935630121780789279),(940,1540278906014588953),(946,711652309847171095),(957,1121528814138736847),(969,131955221004312),(1009,128656686120984),(1022,138554170261628),(1053,1139543211977072800),(1102,8043744286519219970071),(1105,131957100052504),(1108,8855491081260635725879),(1119,1139547611097522401),(1132,15705358542),(1141,32040223802813787805122570),(1152,3383583),(1154,2398346975798534291481),(1155,11437373169657520209951),(1156,623992510224929416717212721184),(1157,10551947470165694996502),(1163,3449209),(1165,13873000950870357991480),(1170,990912325082046578),(1173,8486484160886587252763),(1176,3383611),(1184,127008023109774),(1188,86441553801713007995387935),(1194,86441775180659589822799886),(1200,792357794553666578273781809182),(1209,1085491219147604110),(1211,19647258394216945615552526),(1222,3383643),(1228,1040449725382910154),(1240,3449175),(1242,3210048751038095417370),(1243,3383639),(1245,2547999),(1247,15200680102428179562528),(1248,3416445),(1249,131955221053470),(1251,131955221332032),(1253,1139547610761887925),(1254,1139547610090455154),(1264,128658297323616),(1268,131957100101662),(1270,128656686170142),(1284,132506722107595),(1292,130306021081230),(1307,136905372786864),(1316,131957100380224),(1317,309512515282083774287235506198),(1327,11585073225236054728730),(1328,1139547611097432178),(1335,129207784562827),(1344,12885426206),(1345,14698561690),(1352,1085491219147604166),(1361,9298212975316300472413),(1364,11437499272096421175334),(1366,309504657042854804172140847118),(1372,4464634519132641361952),(1374,1121528813870252208),(1377,309519467786282299260091490318),(1378,16175136989),(1391,3579028655864109285398),(1393,1139531116610969715),(1402,810742502202261534),(1404,1139547610761887858),(1406,16175136944),(1409,1121528813870309583),(1411,1085491219147604103),(1418,128658297012282),(1419,10551929453568162258970),(1440,9187537018878160076914),(1444,128658296782878),(1453,139104597410017),(1456,1035948325181456591),(1465,9187564043226247192749),(1469,132506722107533),(1471,15100780689),(1472,1121528813870358736),(1477,8855419042361449373723),(1479,123158188392481),(1484,124806650757288),(1485,1139547610493157490),(1493,1139547607540146290),(1500,136905372786909),(1511,1139531664151781490),(1512,1040418382992457758),(1515,11806479192865622130720),(1516,11437499272096421175318),(1517,11806479192865622065184),(1520,1053941280395296874),(1524,136904903041230),(1535,131957100642400),(1536,9150449851754554531870),(1560,1121530463808970936),(1569,138554170458236),(1574,128658297274458),(1590,128658297061440),(1596,159),(1598,131956429406304),(1610,76473450358084070613123104),(1612,123708950945945),(1613,9187564043226314358990),(1616,309519768837001462063827255318),(1626,193),(1627,128656686448704),(1628,128657491869786),(1635,131956026753114),(1639,128657894522976),(1646,1121528814138876129),(1647,13892837519),(1649,114363102478495),(1651,13892706443),(1653,131954280882240),(1667,132506251927705),(1683,113809252540446)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2404126 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x123c03784270131 0xbac4a08999003a 0xa2200ec0070022 0x22bc3f3803306ee) (w 0x10c45b88b1117a 0x31e400b403385d6 0x5e65a8167171e 0x270a02accb5138d)) (q (w 0x31e402a8c7d033a 0x3c00b80578076 0x186581877a802f 0x1a60088007002e) (w 0x28dc13e848f0089 0x11400a8042808b 0x5c003801105d6 0x212c0348cb51082))) (q (q (w 0x3c424800d10b2 0xfd425d401598f2 0x218c438886110ba 0x2a022ccb50f62) (w 0x4400b87c90202 0x1c006800f00d2 0x10c44e810e8017 0x222c1f68771091e)) (q (w 0x1ce17587b9115e 0x10a03cc4b907b5 0x1ac3b9807d891e 0x1cc03c87bb07da) (w 0x3417580450016 0x1c0088017001e 0x31e400a82af00d2 0x31e408083388017)))) (q (q (q (w 0x4400b8cb50016 0xfbc2b5400b800e 0x17200ac00b0462 0x31e40b383e5003a) (w 0x210400bc015001a 0x31e4012401d996a 0x32d4420801d0086 0x7600a800d05d6)) (q (w 0x54006816700a5 0x1f2200bc017004b 0xca022c8bd07ee 0xabc03580ed0602) (w 0xce1a382eb0086 0x1ee435684550179 0x141402283470066 0xbac021800b0462))) (q (q (w 0x9429c801d0052 0x3400a80170816 0x18463c8cb50022 0x7c00ac011000e) (w 0x5e65a8007001a 0x2cc27285870bfd 0xddc36386e10e66 0x15e444787df063a)) (q (w 0xd1c076830101fa 0xb6421d401d855e 0x2140f083b10cae 0x743fb88d1112a) (w 0x3f40768301060a 0xfc1a382af0a72 0xbac00b80430482 0x19744e38c7d06f6))))) (q (q (q (q (w 0x3400580150a0a 0x5401d8cb50022 0x542888564802b 0x560058011000e) (w 0x5465a8c790331 0x5c0078056802f 0x177408f8c30801f 0x2ee40d6814d02de)) (q (w 0x159431a829d04ba 0x7ac00a8189001e 0x440038cb50016 0x12443b3400b801a) (w 0x32d44208007060e 0x1d0c0468766801f 0x3c0f18b7f1932 0x210442687d301fa))) (q (q (w 0x104424800d196a 0x1c005848b0086 0x3e0a882eb0022 0x32d443083f70f61) (w 0x2c020848b0086 0x561758011000e 0x4141eb80dd0eb9 0x23bc45e87c9006e)) (q (w 0x178429c880311ae 0x1042458043001a 0xbac00880070016 0x1dc200bc00f002a) (w 0x76035810b0156 0x115464c80a30f01 0x33400e87b90ec2 0x122c0218015002e)))) (q (q (q (w 0x44003800b0082 0x31e400782af05d6 0x3c63c816a801f 0x1c0088cdd0016) (w 0x5602a800f8016 0x1e4a00bc00f0cb9 0xdec4e183ed0922 0x1c005800d002e)) (q (w 0x3663c8015001e 0x34295806d0015 0xe3a005c011000e 0x29bc01380ad01ae) (w 0x13d40b280eb01fe 0x440058007001b 0x561f48b40801f 0x2c00380eb09ea))) (q (q (w 0x168448540178022 0x5c0498cc706f6 0x1c1638cb5138e 0x3c32e81f505d6) (w 0x44005853917a2 0x33ac1ec400f98f2 0x32d4003800f001a 0x31f200bc00b0022)) (q (w 0x14e45e88017033a 0x44003800b001a 0x17a006cc79001e 0x13d4075800d002a) (w 0x3600880070016 0x13d4006808704a9 0x1e00880070016 0xbac65a8005005d)))))) (q (q (q (q (q (w 0x1c23086de8017 0x3e2488774801b 0x2c5a008c0070a4d 0x52c07e8285008e) (w 0x1c65a8a48802b 0x7663c8c00802f 0x32d40018c7913d1 0x228a001c0070022)) (q (w 0x1bc66f89e9081a 0x13ec33882251282 0x2b8c1fb816c803f 0x7c021867113d2) (w 0x4400b80db055e 0x66a012c2eb000e 0x92013c30701e6 0x5545ff402598f2))) (q (q (w 0x32d44f48005033a 0x1c00b802518f2 0x2440598908804b 0xddc05a86c70dc2) (w 0x233c4618013063a 0xc1418080630aea 0x4e157834701da 0xa602780d90191)) (q (w 0x15d40098c990eed 0xdd40b6804f0052 0x10c02d810b00d6 0x27a407f801f07da) (w 0x4428284fb05d6 0xabc012846d0ce2 0x32d40038a4901b6 0x31e4169401398f2)))) (q (q (q (w 0x7e01e8575118a 0x32d400f81610ce1 0x1c0098c79004b 0x32d400281508027) (w 0x33c16e8058805f 0x4c1758033939a 0xee00380da806f 0x2a0201fccdf1281)) (q (w 0x2a020ccb5000a 0xff4025400b98f2 0xf2022c4db0c0e 0x2e003800b0aea) (w 0x34a023c3fd1431 0x2e65a80050016 0x12e1ca808f0d31 0x14bc1b5836917c1))) (q (q (w 0x12c17f8b9b1756 0x1142ba87550566 0xdc27b85d3196a 0x2b7a022c013000e) (w 0x240434883930b1e 0x123c02180fd162e 0x49c1a289050eee 0x19c4022857506ea)) (q (w 0x2c003803b05d6 0x11600385b9002e 0x4c0228c790be9 0x2e2c0048112808b) (w 0x31e43e180351282 0x44c0238af88013 0x53a01ac0d909a6 0x31e43e186710012))))) (q (q (q (q (w 0x1c01b84f7008a 0x1e7a023c0130016 0x11c24d80350176 0x238c46887f70076) (w 0x231433880090086 0x31e43e18cb510d6 0x1c01b84f7008a 0x7c17580130016)) (q (w 0x1f22004c007196a 0x1c236403598f2 0x292c0b640458012 0x3143e0830701de) (w 0x19c4247803f0eee 0xd1c0248bd6807f 0xb5c0578370808f 0x8c159875512ee))) (q (q (w 0x19c465a88cf068e 0xfc02180fd00c6 0x5c00880450aea 0x1c009803b0016) (w 0x6dc4df402385d6 0x32d42088aa31202 0x15d41a3800705d6 0xfc02180090046)) (q (w 0x5c00880450aea 0x1c009803b0016 0x31e45e8400985d6 0x4400985750012) (w 0x1b941f180a08013 0x8e33880d9009e 0x2e2c4a484b90381 0x123c021802302da)))) (q (q (q (w 0xd1c008800b05d6 0x238c00b803b008a 0x10a005c0070012 0x144c01480470116) (w 0x2c3bc830701de 0x5c01d801305d6 0x1c33880450022 0x2ffc00480d30012)) (q (w 0x1c65a801f000e 0x26d409c816c8013 0x2e642578169075e 0x31e45e7816313d2) (w 0x2fa2005c26309ee 0x190c0e482e301ba 0x100c1fe831b0016 0x10c26a8b5b0e36))) (q (q (w 0x174c63c848b0922 0xbac65a8003006e 0x2401d8013000e 0x292c040816c8017) (w 0x15d43bb8307120a 0x4623683470ce2 0x1de428980811209 0x11b41a384d70022)) (q (w 0x122c021805b0922 0xc4f482eb0ce2 0xec00480170016 0x22a40334011800e) (w 0x10c02d84910022 0xbac65a89e90916 0x1c00580170012 0x57a001cc790006))))))) (q (q (q (q (q (q (w 0x940014009996a 0xc64001cc79000e 0xc26d84f28017 0x2c3dc81530f02) (w 0xbac4f683810672 0x1c0018cb5000a 0x3252005cc79005e 0x1044f680118882)) (q (w 0x300400580070006 0x32d400287c705d6 0x62441d89ec8027 0xc65a80050026) (w 0x2e63c800b000e 0x47457a8427022d 0x4e26d812f179e 0x190c0ad82cd0b9d))) (q (q (w 0x139c25a8471086a 0x1a642e086dd09c6 0x1e041a2872d1572 0x2d241c0873b0026) (w 0x30043e387bd0c0a 0x1c17587af0f76 0x10465a80050be2 0x4e63c800b0006)) (q (w 0x31e419c83810c09 0xc65a80050026 0x4430240138016 0x32d40028c010f8e) (w 0xbac009800b0082 0x1812008cc790006 0x2c63c81891076 0x4465a8003000a)))) (q (q (q (w 0x31e410f400b8026 0x4e00a807c8023 0x3bc021848f0eed 0xabc1758bd9120e) (w 0x25540328c4c802b 0x139c1ca809f02ee 0x19e431386dd0d22 0x32d463680150cfe)) (q (w 0x23641c08755162a 0x13dc016857b0066 0xbac001800b000e 0xc005812f0022) (w 0x22d41fb8010802b 0x1ddc247804315c6 0x15ec0198015060e 0xb44f08b1511b2))) (q (q (w 0xbac65a84f718da 0x2c001812f000e 0x2b142b689ca8023 0x1c27d80e5059e) (w 0xc005852b025e 0x14ac5628a60802b 0xc0088015802a 0x9c3bb40118016)) (q (w 0x122c2488c4d0086 0x2c5446c857b0856 0xbac65a8c6d005a 0x440058003000e) (w 0x273406f80ce802f 0xbac27b801709aa 0x22fc008800b000e 0x4600580030022))))) (q (q (q (q (w 0x1c01e857b0059 0x2a00bc0110016 0x5400880170012 0x2d22004c0030016) (w 0x32d4002800b98f2 0x345414011800e 0x313403b8125009e 0x24c439b804314be)) (q (w 0x31e43488b49081e 0x23641758bd71942 0x31b40048c43068e 0x1c58a82af196a) (w 0x240402682d6801b 0x2f6c0e88691026a 0x563f988cf068e 0x1a2c09a80710171))) (q (q (w 0x1d5400a82df00ea 0x4a00ac8cf0fe6 0x1a2c34386270cfa 0xabc1758545065a) (w 0x11fc05b40138af6 0x8438489b10c06 0x193432780010036 0x198c35b837103e6)) (q (w 0x9fc28b40018c36 0x200bc3470456 0x2ab2000c2af05de 0x3e4065824d00e2) (w 0xbec4dd83708037 0x5c30d80010036 0x23343ba87530026 0xd1c00a857b0fde)))) (q (q (q (w 0xc141838301055e 0xc1c0800d0016 0x32d46368b150022 0x1c46c80091886) (w 0x1122000c00713c2 0x401e89e10af6 0x2a2000c007196a 0x313400582eb00d6)) (q (w 0x2462180110856 0x2c541578cb518da 0xc000800711b2 0x4ec0c98b48801b) (w 0x23641c0800d0312 0xc0038cb50002 0xf1421e8b608003 0x427b800305d6))) (q (q (w 0x2b0a006c00711b2 0x90c14188eb00e2 0x4e4155833100a2 0x313455180830e6e) (w 0x160c4678755001a 0x2c540048c43068e 0xe040008cb518da 0x6001800711b2)) (q (w 0x1cdc5eb82ed1215 0x14f404186930c9a 0x34626892b0972 0x310c1a380010af6) (w 0x1c6368b150012 0x12443bb4001996a 0x342bd800e801b 0x10ac6268139120a)))))) (q (q (q (q (q (w 0xd1c46c800113c2 0x31b458a80091886 0x440018cb5000e 0x582000c0070016) (w 0x62408689e10276 0x32d446c83810002 0x1462000c003000e 0x2aa40f7823b1236)) (q (w 0x1a4434a8679122e 0x32d4002800117ae 0xbac00e800709f6 0x2401a8cb5000a) (w 0xbc0208cb5000a 0xce41c089ec8017 0x1c005800d98f2 0x3e65a80050006))) (q (q (w 0x32d400280090069 0xebc69384228023 0xf3c25a8137124a 0x139c2718043084e) (w 0x1ee43c085e9018e 0x199c33c89170dba 0x1a4434a86990386 0x1ef43dd89ed17ae)) (q (w 0x1c1758c010f8e 0x3c65a80050002 0x1040178011068e 0xc003800d18f2) (w 0x2fa006ccb5000a 0xebc0da8a090a3e 0x108c09d894112e6 0x2243d78cdf0882)))) (q (q (q (w 0x32d40028001000e 0x48a007c003001a 0x14d402187810eb2 0x26344e083af0776) (w 0x1ee411a8931136e 0x2f5c01886910d26 0x1ec43e087c913da 0x241758c010f8e)) (q (w 0x32d400280030002 0x3c0058007001a 0x341c16a400b98f2 0xc63c802b13da) (w 0x1c0068cb5000a 0x163421040058016 0x2e2958abd1412 0x1c27d8469087a))) (q (q (w 0xbac0008003000a 0xb3c00c8494801b 0x3e295825f034a 0x14581800d087a) (w 0x1f8a006c0010006 0x13ec1f68c9b091e 0x1ff40018001000a 0x32d465b89ed0012)) (q (w 0xd8a008c0070112 0x3c07e842707f2 0x12d4008807b0086 0x22403c83db1972) (w 0x1ff44f68cb7199e 0x1c1758cb5001a 0x1400080090006 0x31e41ec400f98f2))))) (q (q (q (w 0x3c01e857d001a 0x2582006c007196a 0x49417f869b136a 0x11fc0738c310d8e) (w 0x1d940ec85d505c6 0x3dc6718ce7059e 0x10c5b98cb5034a 0x62413e8b7b1606)) (q (w 0x25cc0538491160e 0xebc1c68b8109de 0x13ec2958a091522 0x34220800b08d2) (w 0x400182eb0012 0x326a005c007000a 0x94a007c4fb0916 0x45423f846f079a))) (q (q (w 0x270431e847d0bf6 0x1a443498695136e 0x3cc0c4834717b6 0x157402187e3060e) (w 0x13bc2458491059a 0x9f408187351702 0x3c34e8afd088e 0x2c3fe8cb70112)) (q (w 0x142f0852b001a 0x1c00180090002 0x162c01c8cb505d6 0x30e) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1.H4 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1873 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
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
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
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
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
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
  intro h23 h55 h59 h61 h95 h97 h102 h108 h114
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u100 := (R u102 (R u98 Z1735 98) 102)
  have u106 := (R u102 (R u98 Z1739 98) 102)
  have u38 := (R u102 Z1905 102)
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2404126 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4014,(R u1 Z9 1),(R u1 Z9 1)⟩,Z964,(R u102 (R u98 Z1942 98) 102),Z3220⟩,⟨⟨Z330,Z4095,Z330,Z330⟩,Z1197,(R (R Z2196 u47 47) u59 59),Z3579⟩,⟨Z542,Z1395,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u95 Z758 95),(R u127 (R u95 Z1598 95) 127),(R u55 (R Z2829 u23 23) 55),Z3940⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4032 u23 23),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1008 82),(R (R Z2008 u111 111) u119 119),Z3327⟩,⟨⟨Z372,Z4116,Z372,Z372⟩,Z1226,(R (R Z2300 u47 47) u61 61),Z3633⟩,⟨(R u108 Z611 108),Z1436,Z2652,Z3863⟩,⟨Z789,(R u34 (R u1 Z1663 1) 34),(R Z2911 u128 128),Z3958⟩⟩,⟨⟨⟨Z194,Z4050,Z194,Z194⟩,Z1076,Z2045,Z3439⟩,⟨⟨(R u1 Z423 1),Z4135,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1277,Z2341,Z3718⟩,⟨Z648,Z1501,Z2710,Z3901⟩,⟨Z819,Z1792,Z2965,Z3976⟩⟩,⟨⟨⟨Z244,Z4069,Z244,Z244⟩,(R u82 Z1119 82),Z2103,Z3496⟩,⟨⟨(R Z484 u2 2),Z4157,(R Z484 u2 2),(R Z484 u2 2)⟩,(R u82 Z1323 82),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3764⟩,⟨Z699,Z1539,Z2781,Z3919⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1875 u38 38),Z3071,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4018 u23 23),(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),(R u102 Z1955 102),(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z335,Z4103,Z335,Z335⟩,(R Z1205 u23 23),(R (R Z2222 u111 111) u123 123),Z3594⟩,⟨Z557,Z1401,(R u55 Z2601 55),Z3835⟩,⟨Z777,Z1617,(R u55 Z2863 55),Z3944⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4036,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1023,Z2016,Z3339⟩,⟨⟨Z393,Z4121,Z393,Z393⟩,Z1235,(R (R Z2323 u111 111) u125 125),Z3641⟩,⟨Z622,Z1447,Z2670,Z3873⟩,⟨Z793,(R u34 Z1714 34),(R (R Z2934 u59 59) u61 61),Z3962⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4055,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u18 Z1083 18),(R u102 Z2052 102),Z3456⟩,⟨⟨(R u65 Z440 65),Z4139,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1286,(R u102 Z2357 102),Z3733⟩,⟨Z653,Z1508,Z2732,Z3906⟩,⟨Z824,(R u34 Z1800 34),Z2971,Z3980⟩⟩,⟨⟨⟨Z287,Z4074,Z287,Z287⟩,(R u95 Z1157 95),(R (R Z2114 u97 97) u106 106),Z3521⟩,⟨⟨Z497,Z4161,Z497,Z497⟩,Z1337,(R u108 Z2472 108),Z3773⟩,⟨Z720,Z1545,Z2788,Z3925⟩,⟨(R u82 Z907 82),(R u102 Z1886 102),(R (R (R Z3096 u44 44) u59 59) u64 64),Z3998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4023 u23 23),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z983 18),Z1965,(R Z3229 u128 128)⟩,⟨⟨Z344,Z4108,Z344,Z344⟩,Z1215,(R u108 Z2268 108),Z3614⟩,⟨(R Z588 u44 44),Z1407,Z2624,Z3847⟩,⟨Z781,(R (R Z1629 u31 31) u64 64),Z2897,Z3949⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4041,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1053,Z2021,Z3395⟩,⟨⟨Z404,Z4125,Z404,Z404⟩,Z1251,(R Z2327 u125 125),Z3680⟩,⟨Z630,(R (R Z1471 u31 31) u61 61),Z2691,Z3878⟩,⟨Z797,Z1751,Z2947,Z3966⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1094 18),Z2067,Z3464⟩,⟨⟨(R u65 Z447 65),Z4145,(R u65 Z447 65),(R u65 Z447 65)⟩,(R u18 Z1293 18),(R u102 Z2364 102),Z3741⟩,⟨Z658,Z1514,(R (R Z2747 u119 119) u125 125),Z3910⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1812 34),Z2991,Z3984⟩⟩,⟨⟨⟨Z302,Z4078,Z302,Z302⟩,(R u95 Z1163 95),(R u34 Z2134 34),Z3547⟩,⟨⟨Z519,Z4165,Z519,Z519⟩,Z1355,Z2488,Z3795⟩,⟨Z724,(R u127 (R u95 Z1583 95) 127),(R u102 Z2795 102),Z3930⟩,⟨Z926,Z1893,Z3177,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4028 u23 23),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z998 82),(R u55 Z1977 55),Z3321⟩,⟨⟨Z352,Z4112,Z352,Z352⟩,Z1222,(R u108 (R (R Z2275 u100 100) u106 106) 108),Z3618⟩,⟨(R u108 Z600 108),Z1414,(R (R Z2642 u119 119) u123 123),Z3858⟩,⟨Z785,(R u95 Z1634 95),(R (R Z2907 u119 119) u128 128),Z3953⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,Z1065,(R Z2034 u38 38),Z3417⟩,⟨⟨(R u1 Z414 1),Z4130,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1265,Z2332,Z3703⟩,⟨Z634,(R u95 Z1484 95),Z2700,Z3896⟩,⟨Z814,Z1769,(R (R Z2960 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4064,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1109 82),Z2083,Z3489⟩,⟨⟨Z455,Z4153,Z455,Z455⟩,(R u18 Z1306 18),Z2371,Z3759⟩,⟨Z665,Z1533,(R Z2751 u125 125),Z3915⟩,⟨(R u82 (R u65 Z866 65) 82),Z1866,Z3004,Z3988⟩⟩,⟨⟨⟨Z318,Z4085,Z318,Z318⟩,(R u95 Z1172 95),(R (R (R Z2191 u44 44) u47 47) u59 59),Z3572⟩,⟨Z529,(R (R Z1366 u31 31) u59 59),(R (R Z2538 u97 97) u114 114),Z3816⟩,⟨(R (R Z749 u31 31) u47 47),(R u127 (R u95 Z1592 95) 127),(R u63 (R u55 Z2814 55) 63),Z3936⟩,⟨Z953,(R u102 (R u98 Z1932 98) 102),(R (R Z3198 u61 61) u64 64),Z4010⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4015,(R u1 Z14 1),(R u1 Z14 1)⟩,Z967,(R u102 (R u98 Z1943 98) 102),Z3221⟩,⟨⟨Z331,Z4097,Z331,Z331⟩,Z1199,(R u108 Z2198 108),Z3589⟩,⟨Z543,Z1398,(R u34 (R u18 Z2561 18) 34),Z3824⟩,⟨(R u95 Z764 95),(R u127 (R u95 Z1599 95) 127),Z2859,Z3941⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4033 u23 23),(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1009 82),(R (R Z2009 u111 111) u119 119),Z3328⟩,⟨⟨Z377,Z4118,Z377,Z377⟩,Z1227,(R (R Z2302 u47 47) u61 61),Z3635⟩,⟨Z612,Z1437,Z2653,Z3864⟩,⟨Z790,(R u34 (R u1 Z1666 1) 34),Z2912,Z3959⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4051,(R u1 Z195 1),(R u1 Z195 1)⟩,(R u18 Z1077 18),Z2046,Z3445⟩,⟨⟨(R u1 Z424 1),Z4136,(R u1 Z424 1),(R u1 Z424 1)⟩,Z1280,Z2342,Z3719⟩,⟨Z650,Z1502,(R u55 Z2712 55),Z3902⟩,⟨Z820,(R (R Z1794 u97 97) u100 100),Z2966,Z3977⟩⟩,⟨⟨⟨Z247,Z4070,Z247,Z247⟩,(R u82 Z1120 82),Z2106,Z3498⟩,⟨⟨Z486,Z4158,Z486,Z486⟩,(R u82 Z1325 82),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3765⟩,⟨Z700,Z1540,(R u102 Z2782 102),(R Z3922 u23 23)⟩,⟨(R u82 Z901 82),(R u102 Z1880 102),(R (R (R Z3092 u44 44) u59 59) u64 64),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4019 u23 23),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z974 18),Z1958,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨Z336,Z4104,Z336,Z336⟩,Z1211,(R u108 Z2255 108),Z3595⟩,⟨Z564,Z1403,(R u55 Z2606 55),Z3837⟩,⟨Z778,Z1618,(R u55 Z2865 55),Z3945⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4038,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1032,Z2017,Z3341⟩,⟨⟨Z401,Z4122,Z401,Z401⟩,Z1236,(R Z2324 u111 111),Z3644⟩,⟨Z624,Z1453,Z2678,Z3874⟩,⟨Z794,(R u34 Z1720 34),(R (R Z2935 u59 59) u61 61),(R Z3963 u23 23)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4056,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u18 Z1087 18),(R u102 Z2053 102),Z3460⟩,⟨⟨(R u65 Z441 65),Z4140,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1287,Z2358,Z3735⟩,⟨Z654,Z1509,Z2733,Z3907⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),Z2978,(R Z3981 u23 23)⟩⟩,⟨⟨⟨(R u102 Z288 102),Z4075,(R u102 Z288 102),(R u102 Z288 102)⟩,Z1158,(R (R Z2115 u97 97) u106 106),Z3524⟩,⟨⟨Z512,Z4162,Z512,Z512⟩,Z1341,(R u108 Z2474 108),Z3774⟩,⟨Z721,Z1546,(R u102 Z2789 102),Z3926⟩,⟨(R u82 Z910 82),(R u102 Z1887 102),(R u108 Z3111 108),Z3999⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z4024 u23 23),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u18 Z985 18),(R u55 Z1968 55),Z3317⟩,⟨⟨Z345,Z4109,Z345,Z345⟩,Z1216,(R u108 (R (R Z2270 u100 100) u106 106) 108),Z3615⟩,⟨(R Z589 u44 44),Z1411,Z2630,Z3848⟩,⟨Z782,(R (R Z1630 u31 31) u64 64),Z2898,Z3950⟩⟩,⟨⟨⟨Z139,Z4042,Z139,Z139⟩,Z1058,Z2028,Z3399⟩,⟨⟨Z405,Z4127,Z405,Z405⟩,Z1256,(R (R Z2328 u111 111) u125 125),Z3684⟩,⟨Z631,(R (R Z1473 u31 31) u61 61),(R (R Z2696 u100 100) u114 114),Z3879⟩,⟨Z807,Z1752,Z2948,Z3967⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4061,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),Z2070,Z3465⟩,⟨⟨(R u65 Z449 65),Z4147,(R u65 Z449 65),(R u65 Z449 65)⟩,(R u18 Z1297 18),Z2365,Z3745⟩,⟨Z659,Z1515,(R (R Z2748 u119 119) u125 125),Z3912⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1815 34),Z2992,Z3985⟩⟩,⟨⟨⟨Z305,Z4079,Z305,Z305⟩,(R u95 Z1166 95),(R u34 Z2135 34),Z3553⟩,⟨⟨Z522,Z4166,Z522,Z522⟩,(R Z1362 u31 31),Z2511,Z3799⟩,⟨Z735,(R u127 (R u95 Z1586 95) 127),(R Z2801 u114 114),Z3931⟩,⟨(R Z940 u23 23),Z1894,Z3194,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4029 u23 23),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z999 82),(R Z1980 u47 47),Z3323⟩,⟨⟨Z353,Z4113,Z353,Z353⟩,Z1223,Z2276,Z3619⟩,⟨Z605,Z1424,(R (R Z2645 u119 119) u123 123),Z3859⟩,⟨Z786,(R u95 Z1635 95),(R Z2908 u119 119),Z3955⟩⟩,⟨⟨⟨Z172,Z4047,Z172,Z172⟩,Z1069,(R u102 Z2039 102),Z3432⟩,⟨⟨(R u1 Z417 1),Z4131,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1268,Z2333,Z3704⟩,⟨Z638,(R u95 Z1487 95),(R u55 Z2701 55),Z3897⟩,⟨Z815,Z1789,(R (R Z2961 u123 123) u125 125),Z3972⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4065,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1113 82),Z2086,Z3491⟩,⟨⟨Z471,Z4154,Z471,Z471⟩,(R u82 Z1316 82),(R u102 Z2375 102),Z3760⟩,⟨Z670,Z1535,(R (R Z2752 u119 119) u125 125),Z3916⟩,⟨(R u18 Z886 18),Z1867,(R (R Z3015 u106 106) u114 114),Z3989⟩⟩,⟨⟨⟨(R Z323 u23 23),Z4087,(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1178 u119 119),(R (R Z2192 u44 44) u47 47),Z3574⟩,⟨Z530,(R (R Z1367 u31 31) u59 59),(R (R Z2539 u97 97) u114 114),Z3817⟩,⟨(R (R Z750 u31 31) u47 47),(R u127 (R u95 Z1594 95) 127),(R u63 (R u55 Z2817 55) 63),Z3937⟩,⟨Z961,(R u102 (R u98 Z1936 98) 102),(R (R Z3199 u61 61) u64 64),Z4011⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4016,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z970,(R u102 (R u98 Z1948 98) 102),Z3222⟩,⟨⟨Z332,Z4099,Z332,Z332⟩,Z1200,(R u108 Z2200 108),Z3591⟩,⟨Z547,Z1399,Z2594,Z3830⟩,⟨(R u95 Z767 95),(R u95 Z1600 95),(R u55 Z2860 55),Z3942⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4034,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3333⟩,⟨⟨Z378,Z4119,Z378,Z378⟩,Z1228,Z2307,Z3637⟩,⟨Z618,Z1438,Z2664,Z3866⟩,⟨Z791,(R u34 (R u1 Z1668 1) 34),Z2922,Z3960⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4053,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u18 Z1081 18),Z2047,Z3451⟩,⟨⟨(R u1 Z426 1),Z4137,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1282,Z2345,Z3722⟩,⟨Z651,Z1503,(R u55 Z2713 55),Z3903⟩,⟨Z821,(R (R Z1795 u97 97) u100 100),Z2968,Z3978⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u38 38),Z4071,(R (R Z272 u2 2) u38 38),(R (R Z272 u2 2) u38 38)⟩,Z1126,Z2109,Z3505⟩,⟨⟨Z488,Z4159,Z488,Z488⟩,(R u82 Z1332 82),(R (R Z2459 u47 47) u64 64),Z3767⟩,⟨Z701,Z1541,Z2783,Z3923⟩,⟨(R u82 Z903 82),(R u102 Z1881 102),(R (R Z3093 u59 59) u64 64),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4020 u23 23),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z981 18),(R u55 Z1961 55),(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z341,Z4105,Z341,Z341⟩,Z1212,(R u108 Z2256 108),Z3596⟩,⟨Z565,Z1404,(R u55 Z2607 55),Z3840⟩,⟨Z779,(R Z1627 u31 31),(R u55 Z2866 55),Z3946⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4039,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1043,Z2019,Z3372⟩,⟨⟨Z402,Z4123,Z402,Z402⟩,Z1247,(R (R Z2325 u111 111) u125 125),Z3652⟩,⟨Z626,(R (R Z1469 u31 31) u61 61),Z2680,Z3875⟩,⟨Z795,(R (R u34 (R Z1729 u2 2) 34) u38 38),(R (R Z2938 u59 59) u61 61),Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4057,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1088 18),Z2057,Z3462⟩,⟨⟨(R u65 Z443 65),Z4141,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1288,Z2359,Z3737⟩,⟨Z656,Z1510,Z2736,Z3908⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1803 34),Z2989,(R Z3982 u23 23)⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4076,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u95 Z1160 95),(R u34 Z2122 34),Z3525⟩,⟨⟨Z513,Z4163,Z513,Z513⟩,Z1344,(R u108 Z2479 108),Z3793⟩,⟨Z722,Z1547,(R u102 Z2793 102),Z3928⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u102 Z1888 102),Z3112,Z4000⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4025 u23 23),Z88,Z88⟩,Z995,(R u55 Z1970 55),Z3318⟩,⟨⟨Z346,Z4110,Z346,Z346⟩,Z1217,(R u108 (R (R Z2271 u100 100) u106 106) 108),Z3616⟩,⟨(R Z590 u44 44),Z1412,Z2636,Z3849⟩,⟨Z783,(R (R Z1631 u31 31) u64 64),Z2904,Z3951⟩⟩,⟨⟨⟨Z146,Z4044,Z146,Z146⟩,Z1059,Z2029,Z3412⟩,⟨⟨Z406,Z4128,Z406,Z406⟩,Z1259,Z2329,Z3691⟩,⟨Z632,(R u95 Z1475 95),(R (R Z2697 u100 100) u114 114),Z3881⟩,⟨Z810,Z1753,Z2958,Z3969⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4062,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2076,Z3467⟩,⟨⟨(R u65 Z450 65),Z4149,(R u65 Z450 65),(R u65 Z450 65)⟩,(R u18 Z1299 18),(R u102 Z2369 102),Z3756⟩,⟨Z663,Z1516,(R Z2749 u119 119),Z3913⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1824 u44 44),Z2995,Z3986⟩⟩,⟨⟨⟨Z309,Z4081,Z309,Z309⟩,Z1167,(R u34 Z2137 34),Z3559⟩,⟨⟨Z524,Z4167,Z524,Z524⟩,(R (R Z1363 u31 31) u59 59),Z2525,Z3810⟩,⟨(R (R Z747 u31 31) u47 47),(R u127 (R u95 Z1588 95) 127),(R u63 (R u55 Z2808 55) 63),Z3934⟩,⟨Z950,Z1898,Z3196,Z4008⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4030 u23 23),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1000 82),Z1985,Z3324⟩,⟨⟨Z354,Z4114,Z354,Z354⟩,Z1224,(R (R Z2297 u47 47) u61 61),Z3620⟩,⟨(R u108 Z606 108),Z1432,(R (R Z2646 u119 119) u123 123),Z3860⟩,⟨Z787,(R u95 Z1640 95),(R (R Z2909 u119 119) u128 128),Z3956⟩⟩,⟨⟨⟨Z184,Z4048,Z184,Z184⟩,Z1070,(R u102 Z2040 102),Z3434⟩,⟨⟨(R u1 Z420 1),Z4132,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1271,Z2335,Z3706⟩,⟨Z639,Z1490,(R u55 Z2703 55),Z3898⟩,⟨Z816,Z1790,(R Z2962 u123 123),Z3973⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4067,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1114 82),Z2089,Z3493⟩,⟨⟨Z472,Z4155,Z472,Z472⟩,(R u82 Z1319 82),Z2435,Z3762⟩,⟨Z694,Z1536,Z2753,Z3917⟩,⟨(R u18 Z890 18),Z1872,(R (R Z3016 u106 106) u114 114),Z3991⟩⟩,⟨⟨⟨Z328,Z4091,Z328,Z328⟩,Z1182,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3575⟩,⟨Z531,(R Z1391 u123 123),(R u34 (R u18 Z2551 18) 34),Z3820⟩,⟨(R u95 Z753 95),(R u127 (R u95 Z1595 95) 127),(R u63 (R u55 Z2820 55) 63),Z3938⟩,⟨Z962,(R u102 (R u98 Z1937 98) 102),(R (R Z3200 u61 61) u64 64),Z4012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4017 u23 23),(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z971 18),(R u102 (R u98 Z1950 98) 102),(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z333,Z4101,Z333,Z333⟩,Z1202,Z2211,Z3593⟩,⟨Z548,Z1400,Z2597,Z3833⟩,⟨(R Z772 u111 111),Z1606,(R u55 Z2862 55),(R Z3943 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4035,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1012 82),Z2011,Z3337⟩,⟨⟨Z387,Z4120,Z387,Z387⟩,Z1229,Z2320,Z3639⟩,⟨Z621,Z1439,Z2668,Z3868⟩,⟨Z792,(R u34 (R u1 Z1669 1) 34),(R (R Z2933 u59 59) u61 61),Z3961⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4054,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u18 Z1082 18),(R u102 Z2051 102),Z3452⟩,⟨⟨(R u65 Z437 65),Z4138,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1283,(R Z2354 u38 38),Z3724⟩,⟨Z652,Z1504,(R u55 Z2716 55),Z3904⟩,⟨Z822,(R (R Z1796 u97 97) u100 100),Z2969,Z3979⟩⟩,⟨⟨⟨Z275,Z4073,Z275,Z275⟩,Z1156,(R (R Z2112 u97 97) u106 106),Z3510⟩,⟨⟨Z491,Z4160,Z491,Z491⟩,(R u82 Z1334 82),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3769⟩,⟨Z719,Z1542,(R u102 Z2787 102),Z3924⟩,⟨(R u82 Z906 82),(R u102 Z1882 102),(R (R (R Z3094 u44 44) u59 59) u64 64),Z3997⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4022 u23 23),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z982 18),(R u55 Z1964 55),(R Z3228 u125 125)⟩,⟨⟨Z342,Z4106,Z342,Z342⟩,Z1214,(R u108 Z2259 108),Z3613⟩,⟨Z579,Z1406,Z2623,Z3841⟩,⟨Z780,(R (R Z1628 u31 31) u64 64),(R u55 Z2869 55),Z3947⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4040,(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1046 u23 23),Z2020,Z3384⟩,⟨⟨Z403,Z4124,Z403,Z403⟩,Z1248,(R (R Z2326 u111 111) u125 125),Z3670⟩,⟨Z628,(R (R Z1470 u31 31) u61 61),Z2682,Z3876⟩,⟨Z796,Z1746,Z2946,Z3965⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1089 18),Z2064,Z3463⟩,⟨⟨(R u65 Z446 65),Z4143,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u18 Z1290 18),(R u102 Z2363 102),Z3739⟩,⟨Z657,Z1513,Z2745,Z3909⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1811 34),Z2990,Z3983⟩⟩,⟨⟨⟨Z300,Z4077,Z300,Z300⟩,Z1161,(R u34 Z2125 34),Z3546⟩,⟨⟨Z518,Z4164,Z518,Z518⟩,Z1349,(R (R Z2485 u111 111) u128 128),Z3794⟩,⟨Z723,Z1548,Z2794,Z3929⟩,⟨Z917,Z1892,(R (R Z3119 u123 123) u128 128),Z4005⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4026 u23 23),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z997 82),(R u55 Z1974 55),Z3319⟩,⟨⟨Z347,Z4111,Z347,Z347⟩,Z1218,(R u108 (R (R Z2273 u100 100) u106 106) 108),Z3617⟩,⟨Z593,Z1413,(R (R Z2641 u119 119) u123 123),Z3854⟩,⟨Z784,(R u95 Z1633 95),(R (R Z2906 u119 119) u128 128),Z3952⟩⟩,⟨⟨⟨Z159,Z4045,Z159,Z159⟩,Z1064,Z2031,Z3415⟩,⟨⟨(R u1 Z411 1),Z4129,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1260,Z2330,Z3697⟩,⟨Z633,Z1478,(R (R Z2699 u100 100) u114 114),Z3895⟩,⟨Z813,Z1763,(R (R Z2959 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4063,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2080,Z3488⟩,⟨⟨(R u65 Z452 65),Z4151,(R u65 Z452 65),(R u65 Z452 65)⟩,(R u18 Z1305 18),(R u102 Z2370 102),Z3758⟩,⟨Z664,Z1529,(R (R Z2750 u119 119) u125 125),Z3914⟩,⟨(R u82 (R u65 Z864 65) 82),Z1852,Z2998,Z3987⟩⟩,⟨⟨⟨Z315,Z4083,Z315,Z315⟩,(R u95 Z1169 95),Z2170,Z3560⟩,⟨Z525,(R (R Z1364 u31 31) u59 59),(R (R Z2537 u97 97) u114 114),Z3813⟩,⟨(R (R Z748 u31 31) u47 47),(R u127 (R u95 Z1589 95) 127),(R u63 (R u55 Z2811 55) 63),Z3935⟩,⟨Z952,(R Z1904 u97 97),Z3197,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z4031 u23 23),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1007 82),(R (R Z2005 u111 111) u119 119),Z3325⟩,⟨⟨Z363,Z4115,Z363,Z363⟩,Z1225,(R (R Z2299 u47 47) u61 61),Z3632⟩,⟨(R u108 Z607 108),Z1433,Z2647,Z3861⟩,⟨Z788,(R Z1658 u128 128),(R (R Z2910 u119 119) u128 128),Z3957⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u100 100),Z4049,(R (R Z191 u66 66) u100 100),(R (R Z191 u66 66) u100 100)⟩,Z1074,(R u102 Z2041 102),Z3437⟩,⟨⟨(R u1 Z421 1),Z4133,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1274,Z2339,Z3716⟩,⟨Z643,Z1500,(R u55 Z2704 55),(R Z3900 u23 23)⟩,⟨Z818,Z1791,(R (R Z2964 u123 123) u125 125),Z3975⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4068,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1115 82),Z2102,Z3495⟩,⟨⟨(R Z483 u2 2),Z4156,(R Z483 u2 2),(R Z483 u2 2)⟩,(R u82 Z1322 82),Z2450,Z3763⟩,⟨Z695,Z1538,(R Z2776 u38 38),Z3918⟩,⟨(R u18 Z894 18),(R Z1873 u38 38),(R (R Z3017 u106 106) u114 114),Z3993⟩⟩,⟨⟨⟨Z329,Z4093,Z329,Z329⟩,Z1196,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3578⟩,⟨Z532,Z1394,(R u34 (R u18 Z2557 18) 34),Z3821⟩,⟨Z755,(R u127 (R u95 Z1597 95) 127),(R u63 (R u55 Z2823 55) 63),Z3939⟩,⟨Z963,(R u102 (R u98 Z1938 98) 102),(R (R Z3201 u61 61) u64 64),Z4013⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
