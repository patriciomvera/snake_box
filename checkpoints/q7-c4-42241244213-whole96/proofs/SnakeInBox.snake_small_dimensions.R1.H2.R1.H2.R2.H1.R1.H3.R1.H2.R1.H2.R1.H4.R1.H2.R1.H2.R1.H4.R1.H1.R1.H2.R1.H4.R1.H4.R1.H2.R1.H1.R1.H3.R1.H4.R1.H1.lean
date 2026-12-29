import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2576111 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 12214599734) (lf 155655) (lf 155655)) (lf 1876141) (lf 50033081278475) (lf 3449251)) (node (node (lf 5301985311) (lf 14362034262) (lf 5301985311) (lf 5301985311)) (lf 7315365933) (lf 5973385299) (lf 3162439)) (node (lf 100615985488019) (lf 12685090997) (lf 51133398229021) (lf 3383707)) (node (lf 121506572230805) (lf 12685058205) (lf 1941613) (lf 13087522846))) (node (node (node (lf 319495) (lf 15369453626) (lf 319495) (lf 319495)) (lf 127005875364007) (lf 14832738507) (lf 3244315)) (node (node (lf 1204243) (lf 983130) (lf 1204243) (lf 1204243)) (lf 11812593834) (lf 16443482325) (lf 3211609)) (node (lf 31337759301641) (lf 101167352135846) (lf 106994141370980030466244642) (lf 133050571571216)) (node (lf 87971601793174) (lf 11953940565911115726914) (lf 134706483716307) (lf 12482723875))) (node (node (node (lf 92919001391241) (lf 917568) (lf 92919001391241) (lf 92919001391241)) (lf 12416524455) (lf 13893189830) (lf 3162411)) (node (node (lf 12013756563) (lf 1876088) (lf 12013756563) (lf 12013756563)) (lf 97318457409704) (lf 118211661586583) (lf 3424615)) (node (lf 17044376608779) (lf 101717107974297) (lf 1612345848116297766) (lf 126454038577176)) (node (lf 53328528777233) (lf 118211393167559) (lf 1693419988130267192) (lf 15436374118))) (node (node (node (lf 112710479093899) (lf 15705071722) (lf 112710479093899) (lf 112710479093899)) (lf 129205167038635) (lf 114912858284177) (lf 3522871)) (node (lf 30238650327059) (lf 133603213598867) (lf 119311441764505) (lf 3506545)) (node (lf 102815008776331) (lf 103366643826858) (lf 108807751456828358694338600) (lf 10469720092)) (node (lf 811043) (lf 5973352521) (lf 16443613405) (lf 11677679662)))) (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 30239724216359) (lf 129206375243915) (lf 3383707)) (node (node (lf 82209907429036952849055752) (lf 126458199326806) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 11611234445) (lf 7852466261) (lf 3342667)) (node (lf 118208171532423) (lf 16443220149) (lf 14832803997) (lf 95667175669776)) (node (lf 121506572181645) (lf 1441187618913386528) (lf 15906480301) (lf 10603986974))) (node (node (node (lf 10134560903) (lf 133053390143546) (lf 10134560903) (lf 10134560903)) (lf 8486322024707362447522) (lf 15906513101) (lf 3473695)) (node (node (lf 3422740499) (lf 15704342624) (lf 3422740499) (lf 3422740499)) (lf 35737416622125) (lf 1761367) (lf 3318163)) (node (lf 119307817394325) (lf 100617260679318) (lf 8929278099347788546210) (lf 10939990040)) (node (lf 1318945) (lf 1745097) (lf 134156727894226) (lf 548899))) (node (node (node (lf 221195) (lf 13826023502) (lf 221195) (lf 221195)) (lf 11879653513) (lf 62127843434569) (lf 3440943)) (node (node (lf 1220629) (lf 15436021862) (lf 1220629) (lf 1220629)) (lf 1466419) (lf 118211594469526) (lf 3211625)) (node (lf 32437673615379) (lf 101717040758936) (lf 127558852821190) (lf 10201530392)) (node (lf 53330676293657) (lf 118210990497927) (lf 942187) (lf 1335408))) (node (node (node (lf 918828891648401546) (lf 16241942642) (lf 918828891648401546) (lf 918828891648401546)) (lf 129204361715851) (lf 47834460741651) (lf 3375425)) (node (lf 47830836371463) (lf 1482805) (lf 119311374549144) (lf 3309941)) (node (lf 837755303000948874) (lf 1548349) (lf 1925227) (lf 126454307012636)) (node (lf 1859747) (lf 14027399367) (lf 3187075) (lf 126455514972206)))) (node (node (node (node (lf 1335435) (lf 12482773050) (lf 1335435) (lf 1335435)) (lf 88859811120682653817520134) (lf 1053954476615417994) (lf 3457297)) (node (node (lf 114910844559501) (lf 14362280022) (lf 114910844559501) (lf 114910844559501)) (lf 15906349229) (lf 7852433429) (lf 3490127)) (node (lf 7895918115861830975622) (lf 1396146674501828630) (lf 53332555800609) (lf 9664225296)) (node (lf 8117414157133615939724) (lf 614467) (lf 1657386792527921200) (lf 128653464518686))) (node (node (node (lf 13355901063) (lf 13825065024) (lf 13355901063) (lf 13355901063)) (lf 1384489) (lf 8707854109071898132620) (lf 3195173)) (node (node (lf 5570453523) (lf 15436914790) (lf 5570453523) (lf 5570453523)) (lf 62126769446959) (lf 1540279456911474758) (lf 3473761)) (node (lf 6789122479188201341064) (lf 35737953558569) (lf 958565) (lf 10201071640)) (node (lf 35736342749209) (lf 1026937276964864194) (lf 2007157) (lf 13825761358))) (node (node (node (lf 11476770955) (lf 1597530) (lf 11476770955) (lf 11476770955)) (lf 15637749897) (lf 62128917192781) (lf 3162419)) (node (node (lf 117108525703317) (lf 16241279088) (lf 117108525703317) (lf 117108525703317)) (lf 102816619602099) (lf 66526963769431) (lf 3244397)) (node (lf 50031738740763) (lf 4094124075) (lf 1908841) (lf 95667980976156)) (node (lf 88521357598865) (lf 127007486173319) (lf 876603) (lf 1335416))) (node (node (node (lf 5301854225) (lf 13825163342) (lf 5301854225) (lf 5301854225)) (lf 8633913990596238000266) (lf 133605092925651) (lf 3506497)) (node (lf 100615582834835) (lf 4094107701) (lf 51133398212635) (lf 3424633)) (node (lf 51131384569877) (lf 35738221977629) (lf 130307900334283) (lf 10469965852)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 3252619) (lf 11677925422)))) (node (node (node (node (lf 873787397950750854) (lf 117660227125306) (lf 873787397950750854) (lf 873787397950750854)) (lf 100616656707719) (lf 7315529805) (lf 3375385)) (node (node (lf 936845489248239752) (lf 15435874394) (lf 936845489248239752) (lf 936845489248239752)) (lf 1360113478899417126) (lf 14295916693) (lf 3424599)) (node (lf 7896026205551422750854) (lf 101717107957911) (lf 1585320401323032608) (lf 9664462864)) (node (lf 1288047087694594070) (lf 1663171) (lf 7852679267) (lf 11677319203))) (node (node (node (lf 9740205152083657170950) (lf 827456) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 7046832169) (lf 114363102478534) (lf 3326245)) (node (node (lf 14161191059) (lf 1876080) (lf 14161191059) (lf 14161191059)) (lf 62126769446953) (lf 1540278906820018198) (lf 3162467)) (node (lf 7969822190145161576584) (lf 66524279136281) (lf 2007269) (lf 117657945423896)) (node (lf 53330676293663) (lf 56630687948871) (lf 16443662517) (lf 1335386))) (node (node (node (lf 13624500363) (lf 1876163) (lf 13624500363) (lf 13624500363)) (lf 90068884532266470469812234) (lf 62127843385361) (lf 3359031)) (node (lf 1237015) (lf 133602810945683) (lf 66526963769429) (lf 3375473)) (node (lf 102815008792731) (lf 103916399648939) (lf 66527500755017) (lf 10469531676)) (node (lf 88521156264080) (lf 8486466154191170060422) (lf 2007229) (lf 11677491246))) (node (node (node (lf 5301985291) (lf 128656685744206) (lf 5301985291) (lf 5301985291)) (lf 7315234859) (lf 963886882651390098) (lf 3195205)) (node (lf 118208171548823) (lf 12416622771) (lf 1810525) (lf 3539321)) (node (lf 88521223397525) (lf 12685107381) (lf 129758144512202) (lf 100066161770526)) (node (lf 1417385) (lf 15638012041) (lf 3318163) (lf 13087719478))))) (node (node (node (node (node (lf 548875) (lf 12214640694) (lf 548875) (lf 548875)) (lf 1876149) (lf 99740291233316286277107722) (lf 3482023)) (node (node (lf 9961593097067841011718) (lf 14362083414) (lf 9961593097067841011718) (lf 9961593097067841011718)) (lf 7315234829) (lf 6241820755) (lf 3211591)) (node (lf 118208171532435) (lf 12416622741) (lf 53332555767837) (lf 83572547584016)) (node (lf 121506572230797) (lf 12684992669) (lf 13429720636300764741676) (lf 113260301500446))) (node (node (node (lf 581639) (lf 126456320278586) (lf 581639) (lf 581639)) (lf 127005338427527) (lf 15906480331) (lf 3391773)) (node (node (lf 1543675923) (lf 827488) (lf 1543675923) (lf 1543675923)) (lf 11812593830) (lf 14832803989) (lf 3359067)) (node (lf 31337759285257) (lf 101167352135830) (lf 133606435250403) (lf 9664659472)) (node (lf 10738720922) (lf 1646787) (lf 134706483716275) (lf 12483584058))) (node (node (node (lf 110511187435657) (lf 16241279040) (lf 110511187435657) (lf 110511187435657)) (lf 11342766217) (lf 1712209) (lf 3309867)) (node (node (lf 14161240211) (lf 128658296356966) (lf 14161240211) (lf 14161240211)) (lf 97318457409680) (lf 118761685926086) (lf 3457383)) (node (lf 32437673631771) (lf 101717107875993) (lf 1612345848116068390) (lf 128653061865496)) (node (lf 53330676293661) (lf 127007486189767) (lf 1693419988130136120) (lf 15704342563))) (node (node (node (lf 95118293082253) (lf 917571) (lf 95118293082253) (lf 95118293082253)) (lf 129204227498123) (lf 114912656949392) (lf 3244349)) (node (lf 47830836371475) (lf 6863008549520194945170) (lf 119311441666201) (lf 3539313)) (node (lf 711654513434574986) (lf 103366643826842) (lf 128108608430249) (lf 10469769244)) (node (lf 1368227) (lf 7047094345) (lf 16443613373) (lf 11677728814)))) (node (node (node (node (lf 1335431) (lf 12214730806) (lf 1335431) (lf 1335431)) (lf 56628540203047) (lf 129206509461643) (lf 3211529)) (node (node (lf 97316510998665) (lf 128657222615126) (lf 97316510998665) (lf 97316510998665)) (lf 15906218155) (lf 5973385237) (lf 3359055)) (node (lf 118209782210711) (lf 16443154581) (lf 14832738461) (lf 100065222246416)) (node (lf 6936696433977169445004) (lf 1441187618644951072) (lf 1067481769849749676) (lf 10604027934))) (node (node (node (lf 11208302727) (lf 12483231802) (lf 11208302727) (lf 11208302727)) (lf 8486285992611741450374) (lf 14027432077) (lf 3490079)) (node (node (lf 5570224147) (lf 917600) (lf 5570224147) (lf 5570224147)) (lf 62125695688749) (lf 48934106587207) (lf 3375457)) (node (lf 119309428007061) (lf 1515577) (lf 827491) (lf 95667712540696)) (node (lf 18144022470681) (lf 1876169) (lf 134156727894194) (lf 1335363))) (node (node (node (lf 352267) (lf 14362001475) (lf 352267) (lf 352267)) (lf 15637815465) (lf 62128917192783) (lf 3457327)) (node (node (lf 10182981059645553156114) (lf 15704391786) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 32439284424723) (lf 1777753) (lf 3309929)) (node (lf 50029859659795) (lf 101716906541208) (lf 127558852821158) (lf 86871887822876)) (node (lf 53330676293649) (lf 127007083520135) (lf 942171) (lf 16241279011))) (node (node (node (lf 918828892453707914) (lf 983107) (lf 918828892453707914) (lf 918828892453707914)) (lf 129205167022219) (lf 63228026216531) (lf 3408193)) (node (lf 47832447049751) (lf 3825639475) (lf 119311240331416) (lf 3342709)) (node (lf 837756402512576650) (lf 35738222026805) (lf 7315742819) (lf 128653330300956)) (node (lf 368681) (lf 14564270279) (lf 3195139) (lf 128654538260526)))) (node (node (node (node (lf 1597579) (lf 12482797626) (lf 1597579) (lf 1597579)) (lf 100617059377319) (lf 1679437) (lf 3490065)) (node (node (lf 114910844690577) (lf 786522) (lf 114910844690577) (lf 114910844690577)) (lf 8707709976289488486540) (lf 14564368595) (lf 3244369)) (node (lf 7896026205551489900690) (lf 1396146674501730326) (lf 53332287299617) (lf 113259361976336)) (node (lf 8117414155484147122316) (lf 680003) (lf 1657386792527724592) (lf 10604118046))) (node (node (node (lf 13356032135) (lf 14362001472) (lf 13356032135) (lf 13356032135)) (lf 3288670247) (lf 1695823) (lf 3227941)) (node (node (lf 10134659219) (lf 15704342629) (lf 10134659219) (lf 10134659219)) (lf 62125695688721) (lf 12617969311018801217558) (lf 3490145)) (node (lf 7969714099905612644488) (lf 35737953558553) (lf 1876195) (lf 10201096216)) (node (lf 53328528793625) (lf 1630279) (lf 66528306159701) (lf 14362001443))) (node (node (node (lf 13624254603) (lf 786499) (lf 13624254603) (lf 13624254603)) (lf 8560118009301034123400) (lf 62127843418129) (lf 3277107)) (node (node (lf 954862087250813074) (lf 983152) (lf 954862087250813074) (lf 954862087250813074)) (lf 133602945179827) (lf 53332287348761) (lf 3309933)) (node (lf 85232590957988797898440714) (lf 4094124059) (lf 66528037642343) (lf 100066027552796)) (node (lf 88521223381137) (lf 127008023044231) (lf 745531) (lf 100067235512366))) (node (node (node (lf 5301985297) (lf 13825212494) (lf 5301985297) (lf 5301985297)) (lf 8633913991695749628042) (lf 118211795902611) (lf 3522881)) (node (lf 118207768879251) (lf 7852204085) (lf 6241869851) (lf 3449251)) (node (lf 85837127537679366701088780) (lf 35738221912093) (lf 130307900334251) (lf 10603487262)) (node (lf 1384611) (lf 15638077641) (lf 3260675) (lf 102266795671606)))) (node (node (node (node (lf 1105927) (lf 12482986042) (lf 1105927) (lf 1105927)) (lf 127005875314855) (lf 5436448781) (lf 3424537)) (node (node (lf 936845490254913676) (lf 15704342618) (lf 936845490254913676) (lf 936845490254913676)) (lf 97318524510375) (lf 14832836821) (lf 3473751)) (node (lf 1253401) (lf 101717107859607) (lf 1585320401054597152) (lf 126453501706256)) (node (lf 88521357615255) (lf 1728707) (lf 7852679251) (lf 11678277678))) (node (node (node (lf 84122371432583) (lf 1876032) (lf 84122371432583) (lf 84122371432583)) (lf 7046897705) (lf 114363102478534) (lf 3162407)) (node (node (lf 10403111059) (lf 16241279077) (lf 10403111059) (lf 10403111059)) (lf 62126769446929) (lf 119311441748167) (lf 3309923)) (node (lf 7969822190145161560200) (lf 66524816023605) (lf 1892455) (lf 10201284632)) (node (lf 35736342732825) (lf 56630151012359) (lf 1103514964915290292) (lf 786467))) (node (node (node (lf 909820593553113227) (lf 15435874371) (lf 909820593553113227) (lf 909820593553113227)) (lf 102816082665643) (lf 62128917192721) (lf 3424567)) (node (lf 30238650343447) (lf 102816619585683) (lf 66526963769417) (lf 3441009)) (node (lf 102814874558611) (lf 103916399648923) (lf 66528037642313) (lf 13087506460)) (node (lf 319523) (lf 1646665) (lf 1941725) (lf 13087653934))) (node (node (node (lf 3154370567) (lf 13825343566) (lf 3154370567) (lf 3154370567)) (lf 4094042157) (lf 1089987672217763986) (lf 3227973)) (node (lf 100615582834823) (lf 12685058227) (lf 53332555817045) (lf 3187075)) (node (lf 121506840682651) (lf 103916399599773) (lf 129758144512170) (lf 102265185058846)) (node (lf 1482921) (lf 8560262142083443769480) (lf 3326211) (lf 113261912113206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1026919682631073954) (lf 129206509478091) (lf 3514795)) (node (node (lf 1187857) (lf 14362124374) (lf 1187857) (lf 1187857)) (lf 11879686315) (lf 7852433491) (lf 3293511)) (node (lf 118209782145171) (lf 16443187381) (lf 53332555702301) (lf 85771570872336)) (node (lf 103914654638229) (lf 1441187618913452080) (lf 15906726093) (lf 117658348077086))) (node (node (node (lf 2617434119) (lf 128655343566906) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 13758980237) (lf 3359007)) (node (node (lf 1812111379) (lf 1876064) (lf 1812111379) (lf 1812111379)) (lf 11745444006) (lf 16443416725) (lf 3539291)) (node (lf 84628054252200188107210772) (lf 828762948696850582) (lf 8634112179769926238370) (lf 85772107743256)) (node (lf 10738720918) (lf 1745091) (lf 134706483585203) (lf 524323))) (node (node (node (lf 110512261177481) (lf 983104) (lf 110512261177481) (lf 110512261177481)) (lf 15637749927) (lf 62127843434573) (lf 3326251)) (node (node (lf 14161436819) (lf 15435956326) (lf 14161436819) (lf 14161436819)) (lf 97318457376912) (lf 118761685926038) (lf 3506535)) (node (lf 50029859676187) (lf 101717040857256) (lf 1612345298024710182) (lf 10201464856)) (node (lf 35736342700049) (lf 113812943986823) (lf 1693419987324829752) (lf 15704809578))) (node (node (node (lf 112710479126669) (lf 1597552) (lf 112710479126669) (lf 112710479126669)) (lf 102816082649227) (lf 1728595) (lf 3277117)) (node (lf 47832446984211) (lf 8929043885775664726162) (lf 119311374647496) (lf 3178869)) (node (lf 837756402579759250) (lf 103366643761306) (lf 128108541542600) (lf 10469810204)) (node (lf 1400995) (lf 5436416009) (lf 134156258083004) (lf 11677769774)))) (node (node (node (node (lf 1597575) (lf 133053121708086) (lf 1597575) (lf 1597575)) (lf 88858040197222780681601030) (lf 1053955576194228418) (lf 3326217)) (node (node (lf 114908697043081) (lf 14362214486) (lf 114908697043081) (lf 114908697043081)) (lf 12685025453) (lf 7852499029) (lf 3440975)) (node (lf 118209782145159) (lf 1499191) (lf 121510263619740) (lf 102264245534736)) (node (lf 8117288054694580748428) (lf 1597507) (lf 62129454063665) (lf 15369224222))) (node (node (node (lf 13355786375) (lf 548928) (lf 13355786375) (lf 13355786375)) (lf 8486322021408760414342) (lf 15906611405) (lf 3522847)) (node (node (lf 3422773267) (lf 16241279072) (lf 3422773267) (lf 3422773267)) (lf 35737416622121) (lf 48934106587159) (lf 3408225)) (node (lf 119307817394313) (lf 35737953558581) (lf 860261) (lf 100065759117336)) (node (lf 35736342749213) (lf 1745101) (lf 134156727763122) (lf 1597603))) (node (node (node (lf 614411) (lf 14362894422) (lf 614411) (lf 614411)) (lf 12416524425) (lf 53331750412305) (lf 3506479)) (node (node (lf 86321931657363) (lf 133056611369066) (lf 86321931657363) (lf 86321931657363)) (lf 63225610002451) (lf 53332287348821) (lf 3342697)) (node (lf 32437673615371) (lf 1531963) (lf 127558852591782) (lf 10469269532)) (node (lf 88521357631641) (lf 127008023109831) (lf 942139) (lf 16241680498))) (node (node (node (lf 3154255883) (lf 1597560) (lf 3154255883) (lf 3154255883)) (lf 6862972516324592599178) (lf 50033618214931) (lf 3440961)) (node (lf 47832446984199) (lf 4094074931) (lf 6241869907) (lf 3252619)) (node (lf 1286173) (lf 35738222026797) (lf 7315742795) (lf 10469900316)) (node (lf 434217) (lf 15638012103) (lf 3219847) (lf 11677859886)))) (node (node (node (node (lf 1335443) (lf 13087752250) (lf 1335443) (lf 1335443)) (lf 96218610196615) (lf 7315497035) (lf 3277077)) (node (node (lf 792721505079361672) (lf 827482) (lf 792721505079361672) (lf 792721505079361672)) (lf 1433647) (lf 14832804051) (lf 3342675)) (node (lf 7896026202252887867526) (lf 1396146124410372118) (lf 1585320401323098192) (lf 117657408552976)) (node (lf 8117414157133615890572) (lf 811075) (lf 1657386792259289136) (lf 133051511095326))) (node (node (node (lf 891803995751907463) (lf 737344) (lf 891803995751907463) (lf 891803995751907463)) (lf 3825541159) (lf 1504246261309063238) (lf 3260709)) (node (node (lf 10403094675) (lf 15705350250) (lf 10403094675) (lf 10403094675)) (lf 62126769446957) (lf 1540279456911474710) (lf 3514795)) (node (lf 7969822190145161576596) (lf 66524816023607) (lf 1908965) (lf 13087473688)) (node (lf 35736342749201) (lf 56630151028807) (lf 13724904574675183108148) (lf 14362632278))) (node (node (node (lf 11476885643) (lf 1597536) (lf 11476885643) (lf 11476885643)) (lf 1400875) (lf 62128917192777) (lf 3309875)) (node (node (lf 954862087519248530) (lf 16241328242) (lf 954862087519248530) (lf 954862087519248530)) (lf 102816485367955) (lf 66526426882121) (lf 3342701)) (node (lf 87421711769747) (lf 3959840811) (lf 62129454243913) (lf 102265050841116)) (node (lf 88521290514584) (lf 7896134315035445444742) (lf 2007277) (lf 102266258800686))) (node (node (node (lf 3154370571) (lf 15369617486) (lf 3154370571) (lf 3154370571)) (lf 1417261) (lf 133604958691475) (lf 3547567)) (node (lf 87421443301511) (lf 7852236853) (lf 6107586587) (lf 3473785)) (node (lf 85837127663781805736280084) (lf 11658617006051033448476) (lf 130307900137643) (lf 10940039198)) (node (lf 1417379) (lf 15638143177) (lf 3285391) (lf 12214337590)))) (node (node (node (node (lf 73735) (lf 12483035194) (lf 73735) (lf 73735)) (lf 127004935774343) (lf 7315628109) (lf 3490073)) (node (node (lf 936845490254913672) (lf 917594) (lf 936845490254913672) (lf 936845490254913672)) (lf 96768768688294) (lf 16443449557) (lf 3490135)) (node (lf 31338296188951) (lf 100617327796375) (lf 1859683) (lf 128652524994576)) (node (lf 87971601793174) (lf 1859779) (lf 7852679219) (lf 12214255651))) (node (node (node (lf 92918464454791) (lf 15435874368) (lf 92918464454791) (lf 92918464454791)) (lf 7046766601) (lf 13960339658) (lf 3211559)) (node (node (lf 12013723795) (lf 16242221170) (lf 12013723795) (lf 12013723795)) (lf 97318524526737) (lf 119311441748119) (lf 3342691)) (node (lf 1269787) (lf 66524816023593) (lf 57731273252903) (lf 10201333784)) (node (lf 53328528777241) (lf 98530627489893313900199942) (lf 66527500640313) (lf 1335392))) (node (node (node (lf 42333143965709) (lf 15436636262) (lf 42333143965709) (lf 42333143965709)) (lf 129204361732267) (lf 101553310987325458780586000) (lf 3473719)) (node (lf 47830836387863) (lf 133603213631667) (lf 66526963769369) (lf 3457393)) (node (lf 102814874558603) (lf 103916399583387) (lf 66528037642281) (lf 113260167282716)) (node (lf 352291) (lf 5436416071) (lf 1941693) (lf 113261375242286))) (node (node (node (lf 5301854215) (lf 133054732320846) (lf 5301854215) (lf 5301854215)) (lf 7315267629) (lf 1089988771729391762) (lf 3293509)) (node (lf 118207768879239) (lf 12148170901) (lf 53332555817037) (lf 3219847)) (node (lf 86322065875085) (lf 12685107373) (lf 129758144315562) (lf 10603724830)) (node (lf 1876137) (lf 1663051) (lf 3350935) (lf 117659958689846))))) (node (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 1368103) (lf 113813212455051) (lf 3547567)) (node (node (lf 5436088337) (lf 15369683030) (lf 5436088337) (lf 5436088337)) (lf 12684992683) (lf 6241853525) (lf 3244363)) (node (lf 100615985488007) (lf 12685058197) (lf 12839352759550854397980) (lf 86871082516496)) (node (lf 121508719763613) (lf 1441187618913452064) (lf 15906726061) (lf 10603937822))) (node (node (node (lf 4765048839) (lf 12483166266) (lf 4765048839) (lf 4765048839)) (lf 6715398561535624495238) (lf 14832771277) (lf 3440927)) (node (node (lf 3422724115) (lf 15435874400) (lf 3422724115) (lf 3422724115)) (lf 1450033) (lf 9003002018649834406036) (lf 3244381)) (node (lf 84628054252200188107210760) (lf 101167352037526) (lf 8929260084949279064226) (lf 86871619387416)) (node (lf 10671571094) (lf 1679561) (lf 133605898215603) (lf 1335360))) (node (node (node (lf 1138699) (lf 13825065027) (lf 1138699) (lf 1138699)) (lf 12416589993) (lf 53331750412361) (lf 3359023)) (node (node (lf 7748434236364146507923) (lf 133056342933606) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 97318323159184) (lf 118761685827734) (lf 3539303)) (node (lf 50031738724379) (lf 101717040857240) (lf 127008828350631) (lf 133051108442136)) (node (lf 53328528744465) (lf 127008023060679) (lf 13872496542763149099064) (lf 917539))) (node (node (node (lf 918820095555379338) (lf 16241279043) (lf 918820095555379338) (lf 918820095555379338)) (lf 129205167055019) (lf 50033618231379) (lf 3350935)) (node (lf 30238650327047) (lf 8929061900174174208146) (lf 119311374647448) (lf 3277173)) (node (lf 837756402579759242) (lf 102816283967642) (lf 128108407095464) (lf 15369207836)) (node (lf 1466531) (lf 7047159881) (lf 3162371) (lf 15369355310)))) (node (node (node (node (lf 1204363) (lf 12214796342) (lf 1204363) (lf 1204363)) (lf 88859811084653856798556166) (lf 927853687049044106) (lf 3211535)) (node (node (lf 114909770817677) (lf 133055269191766) (lf 114909770817677) (lf 114909770817677)) (lf 15906250925) (lf 6241820693) (lf 3457359)) (node (lf 6715326495144419672198) (lf 1396146674501828646) (lf 53332555800657) (lf 9664200720)) (node (lf 8117414157133615939732) (lf 581699) (lf 1657386792527921232) (lf 126454441230366))) (node (node (node (lf 11208417415) (lf 1597504) (lf 11208417415) (lf 11208417415)) (lf 8486322024707295297670) (lf 14832738445) (lf 3178789)) (node (node (lf 5570256915) (lf 983136) (lf 5570256915) (lf 5570256915)) (lf 35737416622097) (lf 47834326425623) (lf 3440993)) (node (lf 119309428072601) (lf 66524279136309) (lf 893029) (lf 102264782405656)) (node (lf 53328528793629) (lf 1876173) (lf 133605831098546) (lf 13825064995))) (node (node (node (lf 10403029131) (lf 737347) (lf 10403029131) (lf 10403029131)) (lf 15637881001) (lf 62127843434513) (lf 3522863)) (node (node (lf 99516339658901) (lf 15704457322) (lf 99516339658901) (lf 99516339658901)) (lf 92487031319405306755432466) (lf 66526426882133) (lf 3178861)) (node (lf 50029859659787) (lf 4094124083) (lf 127008761233574) (lf 10940022812)) (node (lf 88521357631633) (lf 118211393151111) (lf 876635) (lf 983075))) (node (node (node (lf 3154370577) (lf 117661569302606) (lf 3154370577) (lf 3154370577)) (lf 8633859947400709554314) (lf 102158438020455122562727954) (lf 3473729)) (node (lf 87421443301523) (lf 7852171315) (lf 6241869899) (lf 3375481)) (node (lf 51129237069845) (lf 35738222026781) (lf 7315742763) (lf 133051376877596)) (node (lf 434221) (lf 13490512009) (lf 3227907) (lf 133052584837166)))) (node (node (node (node (lf 1597587) (lf 113262180548666) (lf 1597587) (lf 1597587)) (lf 127005338443943) (lf 6241787981) (lf 3293461)) (node (node (lf 936836693155217544) (lf 1876058) (lf 936836693155217544) (lf 936836693155217544)) (lf 3288719399) (lf 16443416787) (lf 3359063)) (node (lf 7896026205551489900678) (lf 101717107957927) (lf 1585320401323098144) (lf 9664413712)) (node (lf 1302559) (lf 1630403) (lf 1990771) (lf 10604183582))) (node (node (node (lf 9740205152083120300038) (lf 786496) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 3825606697) (lf 114912858300615) (lf 3309861)) (node (node (lf 12013707411) (lf 917605) (lf 12013707411) (lf 12013707411)) (lf 35737416572945) (lf 1540279456911376406) (lf 3539297)) (node (lf 7969822186296669536392) (lf 66524279136297) (lf 1941733) (lf 113259898847256)) (node (lf 53328528793617) (lf 56630687899719) (lf 16443662549) (lf 737315))) (node (node (node (lf 13624369291) (lf 827459) (lf 13624369291) (lf 13624369291)) (lf 32438747504683) (lf 53331750363153) (lf 3326259)) (node (lf 954862087519273109) (lf 133603213615283) (lf 66526426882073) (lf 3285391)) (node (lf 87421711769739) (lf 3959840795) (lf 62129454243881) (lf 10469507100)) (node (lf 88521290514576) (lf 8486430125394151096454) (lf 2007261) (lf 11677466670))) (node (node (node (lf 5301854219) (lf 126457662455886) (lf 5301854219) (lf 5301854219)) (lf 4094009387) (lf 133605092909203) (lf 3178821)) (node (lf 100615985504407) (lf 7852171285) (lf 12765561280206010400794) (lf 3506553)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 129207851638955) (lf 95668115193886)) (node (lf 1482915) (lf 14564270217) (lf 3293443) (lf 12214362166)))) (node (node (node (node (lf 188423) (lf 12483076154) (lf 188423) (lf 188423)) (lf 100617059360903) (lf 14027432139) (lf 3522841)) (node (node (lf 7674638256168252833928) (lf 16241279066) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96768768688294) (lf 14564368533) (lf 3539287)) (node (lf 48930482233367) (lf 828762948696850582) (lf 106993846205060452603936802) (lf 9664593936)) (node (lf 87971601793174) (lf 696397) (lf 7718199347) (lf 12215148598))) (node (node (node (lf 92919001325703) (lf 15704342592) (lf 92919001325703) (lf 92919001325703)) (lf 11879653543) (lf 13960339654) (lf 3309863)) (node (node (lf 14161207443) (lf 983141) (lf 14161207443) (lf 14161207443)) (lf 97318524493969) (lf 119311441649815) (lf 3359079)) (node (lf 17044376608787) (lf 66524816023577) (lf 1612345848116297798) (lf 15369175064)) (node (lf 35736342732817) (lf 98531217785703672605851654) (lf 1693419988130267224) (lf 15435874339))) (node (node (node (lf 86321394720907) (lf 15704342595) (lf 86321394720907) (lf 86321394720907)) (lf 102815948431499) (lf 114912858316945) (lf 3506487)) (node (lf 47832447000599) (lf 133602945163411) (lf 103972048106303450790821912) (lf 3482023)) (node (lf 102815008776339) (lf 102816351084699) (lf 108807456308923179341512744) (lf 117658213859356)) (node (lf 417827) (lf 5973286983) (lf 1810621) (lf 117659421818926))) (node (node (node (lf 5301985287) (lf 13825409102) (lf 5301985287) (lf 5301985287)) (lf 4094009357) (lf 1744981) (lf 3342661)) (node (lf 118209782161559) (lf 16443154611) (lf 53332555816989) (lf 3416479)) (node (lf 103914386186389) (lf 12685107357) (lf 129207784521898) (lf 10603749406)) (node (lf 1482925) (lf 50033081294923) (lf 3416479) (lf 12214550582))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f5a46bc52f0b05 0x1c3a46cc2b30576 0x236e46c87090562 0x163c2ca827d0b05) (w 0x237e225843491bb 0x23762c7852f11b9 0x3fc19185a50989 0x13443a2880b111a)) (q (w 0xcac19f83350996 0x234c42085c10b7e 0x7842a048e18b62 0xfc41d848e383b6) (w 0x110421f840511cb 0x23a6221843c91cf 0x104c20288dd91ba 0x11041f4843c91d7))) (q (q (w 0x165415d872291db 0x14fa477c44308c2 0x23bc21f88f18766 0x1b7436188eb0762) (w 0x3f400c48eb90da 0xf0426184c708ee 0x23be20584050762 0x2314479c8db0b29)) (q (w 0x23d636e86c30a7e 0x1c6a47bc53f1191 0x1e3c3f488f980de 0x182435f853f11f7) (w 0x23f646d85950db2 0x1bd447e88e11155 0x1afa470c8f50c06 0x23fe33488f58e02)))) (q (q (q (w 0x82c157838b0a8a 0x1fb438f85bd0372 0x2314455880b0f26 0x1c04312490191a6) (w 0x664482c6691207 0x6e40a8838b120f 0x154c44c878f1046 0x1bcc32449098b7a)) (q (w 0x243614c890b8d82 0x203c3f8820b0a8a 0x2424453490f9192 0x240446d890f0aa6) (w 0x110c22f88e11203 0x64134826b087a 0xecc07f80f301f2 0x15f412a83cf079a))) (q (q (w 0x168426280d90a3a 0xf041d884050af2 0x132c2ea85390b6e 0x64c22f81d891c3) (w 0x43c069843d0346 0x2426007805500a2 0xa24218845f1201 0x40c05d836304da)) (q (w 0x36412a89090032 0x229c2a988ae8863 0x244626e87409203 0x1c0433449138aa6) (w 0x6644828388922b 0x6e40a8836f122f 0x22843cb882b0ee2 0x246646d89011226))))) (q (q (q (q (w 0x234c45584dd0e89 0x64c22f89189237 0x1541358051087a 0x41408580d30032) (w 0x15e428e857d0862 0x34e48d80d9080a 0x20ac0dc81510331 0x23f2218c8a10f2e)) (q (w 0x23f648d843d0886 0x42c08189090031 0x246622f843c9213 0x15e428e80d311fa) (w 0x34e202857d1212 0x1b0c2e086030de9 0x200429f833511fb 0x19ca48ec8a7115e))) (q (q (w 0x247e1c586738c0e 0x6e419a82bb0d8e 0x1c9c39687030a7e 0x189a490c4dd0e82) (w 0x23dc21886c10de6 0x229a47bc91d1242 0x19c2488c8c91222 0xaec315838b0c0a)) (q (w 0x1c8c21881b90666 0x154c40787970e92 0x246448888f71202 0x9a41338019020a) (w 0x238448d890901a6 0x16842d184c501b2 0x10142be85790a3a 0xf341e083cf0762)))) (q (q (q (w 0x17542d885390766 0x16e42db85d90bae 0x4f41b140d38996 0x18940cc843111c3) (w 0xaec1c586690c12 0x1d2439181b90666 0x1bc247bc80f0f2e 0x248e33689218de6)) (q (w 0xaec1c589258b82 0x1cb438181b9066a 0x23dc2a984dd0e4e 0x1bc437986da924f) (w 0x1704495c5951253 0x1c6448083350576 0x118449388af1002 0x153c21f89110886))) (q (q (w 0x246c017810d0212 0x101447780190762 0x168406c85790816 0x130c26384770b4a) (w 0x16c429c84cb01a6 0x34e2db85d90baa 0x6c438c82bb0715 0x42421f878908c2)) (q (w 0x24b60a8881c924f 0x1e241b181b10332 0x249c00c81030176 0x102c20288930762) (w 0xfc4275492f81b2 0x10e42d084c31263 0x24ce2db85d50af2 0x18b42e186070df1)))))) (q (q (q (q (q (w 0x249c00c80bd125e 0xec4205833f0b62 0x1522493c539080a 0x1544480892f8a46) (w 0xfcc21f49359156 0x249c47384c6926f 0x180433688ab0bb2 0x16c449a85c70de2)) (q (w 0x22bc069873d067e 0x249e49985390b6e 0xec249cc8e70985 0x1014477893b89c6) (w 0x14e449c85a10af2 0x191a49ec5b70baa 0x240c377493f8e02 0x250e29c88e69283))) (q (q (w 0x1bc44a2c6f30d5d 0x170c4a4c51b128f 0x1e4c19a81b91297 0x146a4a6c8d31016) (w 0xaec2ca494f8372 0x253c3c787070aa6 0x171a4a8c6af0db6 0x1e3c3938553067e)) (q (w 0x254e2a985be8b8f 0x254c44c81511045 0x18940cc813d06c6 0x6e44a786ab0c12) (w 0x254430086f10b8e 0x110c230894d11ee 0xa4086810907f6 0x644a184c701b2)))) (q (q (q (w 0x17642d884770b4a 0x24dc2a4892701a6 0x14e42db84050762 0x24e449e89330816) (w 0x1aaa2e3c5b70a72 0x1c0437748f79206 0x171c2d08938924f 0x254a2e3c5b70a72)) (q (w 0x1c0435549339242 0x250e47b894e9273 0x20aa218c7970862 0x2546450894d8ba6) (w 0x14fc4aac8f50ddd 0x209a4abc55312a6 0x25424acc89d0ba6 0x174c411495b92ae))) (q (q (w 0x256c4afc89912bb 0x116c38d495b92b2 0xecc4ad4961918a 0x1aa431b495b879a) (w 0x258e1d081f10cfa 0x15e428e85b112b5 0xf041d884050baa 0x248c1c5495b8a72)) (q (w 0xcd415881b90b86 0x232440387e90f1e 0x180c3614965918a 0x82c37a854512cf) (w 0x255c19a87ed0b86 0x1fc4158890e92d3 0x25a4405490f91a6 0x2594487896992ae))))) (q (q (q (q (w 0x99c135801902be 0x17642d8895b06c6 0x9541e783cd0766 0x10142bc851d0afa) (w 0x175429c83c10762 0xca4120832292b7 0x9ac1028019020a 0x974115496b84c2)) (q (w 0xca41918241040a 0x5444a1819892db 0x1d1441387930392 0x23e43c74943913a) (w 0x250c4ab88fa91f3 0x10f4221845f0862 0x2424082801904d2 0x25ac4b680d901fe))) (q (q (w 0xecc2ec85b112b6 0x14742be83cf079a 0x10142eb85d50af2 0x10c629c83c10762) (w 0x22ac4578957114d 0x15e428e85a30862 0xf341e083b1080a 0x14e406985c70766)) (q (w 0x16e42db85d50b62 0x7940f4857a81a7 0x171e2e988188863 0x99c3ef48fb85c2) (w 0x24263fe82e30416 0x15224a1c2dd0b8d 0x171a4adc3c3126e 0x191a4b5c0c306c6)))) (q (q (q (w 0x16944b54915922a 0x22042db85d908f2 0x25ae2ea843101a6 0x1704493c9270cb1) (w 0x1ff44848335061e 0x154c47d89430592 0x25ac2d7895b1112 0x15ec20288810762)) (q (w 0x16dc2d885390af2 0x34c44688910b72 0x206247dc5d50862 0x189c135819902a2) (w 0x6e420586010afa 0x15043c280190d82 0x81c06c80f701f6 0xcac39c83210646))) (q (q (w 0x10c44a985c109ba 0x15dc22049098aa6 0x250c1b085c69287 0x182435f853f0766) (w 0x154c28e89090dde 0x206413383608b8f 0x150410585d30fbe 0x170437786090d7e)) (q (w 0x25040cc4909866a 0x20640a889418b82 0xd8c3c281c9067e 0x3c405d81010e72) (w 0x23f42a0494381b2 0xc8c103832b11fb 0x1ff42e389430652 0x22242a988811212))))))) (q (q (q (q (q (q (w 0x23ec28e85230b46 0x34c4488883111a 0x175421885d90b62 0xe641ce857881a7) (w 0x34e2ea80d30b8f 0xfcc47dc2450acd 0xf342a785490872 0x250e1e784409213)) (q (w 0xd841b180550032 0x16bc23b85d3104a 0x222c43087c50bb2 0x3fc404496b81a6) (w 0x137419a84c50e86 0x154c4a985c10996 0x17a436788dc92df 0x1b6c29f85210d72))) (q (q (w 0x1bc430486010d7e 0xec4209896f0dde 0x169422083b30782 0x16dc2cb85b112d6) (w 0x22cc430885f0f86 0x230c46785531152 0x232c29c888b1212 0x2376069889b01a6)) (q (w 0x10fc484c41f11c9 0x20924b7c4c312d7 0x6417089718ba6 0xf041e783b1080e) (w 0x14e42d7889b12de 0x222c43087c50b6e 0x624b9c8dd01a6 0xf3c4bac3b1080e)))) (q (q (q (w 0x107c21f49778782 0x25ee38086d892f3 0x104402b836312e1 0x169444d897712f2) (w 0x14e446e897308ee 0x21843e285b70bb2 0x110246ec0d31116 0x14942d083cd12de)) (q (w 0x1f14430888b11ba 0x34e2db853901a6 0x117c46ec4610761 0x81413a81f092df) (w 0xc9c2fc821b0c6e 0x156c1d088090cfa 0x8ec19583350676 0x16fc23380d91186))) (q (q (w 0x12c425b89530b86 0x182430086970de2 0x72c28d86ab0d5e 0xec4209845f0e3a) (w 0x16c429c844307d2 0x218442f87c50f86 0x9d61d984d11166 0x3c42fcc2df0645)) (q (w 0x110413a843c92e7 0x232c2dc85b71136 0x9d606988a9119e 0x109400c80cd0329) (w 0x1d0c0e983b1080e 0x1c743b583c307a2 0x116c27f88c3067e 0x146c28b89530b86))))) (q (q (q (q (w 0x16c429c86ab0dde 0x20224bbc8610f8a 0x17e619583350bf2 0xb7c2d785470651) (w 0x1abc276851692fb 0x17e42e186f10c02 0xf441d884070032 0x14844ab88c30786)) (q (w 0xe8433b85e90d72 0x16c429c845508a2 0x217c3e287c30b2e 0x25fe1d988b310c2) (w 0x17e41e183d112e9 0x1bc44a985c31186 0x25fc28d86af0c02 0x12c425b846701b2))) (q (q (w 0x14e44bb86090d2e 0x16dc2ec85d70b62 0x134446588610f8a 0x9d406988a9119e) (w 0x15c00c45f98766 0x6940d181550062 0x6e40e187910ed6 0x1f1444d85f90352)) (q (w 0x17e613a88a910c2 0x16444d836512e1 0x107c208497180ae 0x17e44b8843f10c2) (w 0xf6213ac5d904ea 0x148c2fcc44111da 0x25c6003840b0af2 0x25d60e583351295)))) (q (q (q (w 0x1c7a4bbc71b100e 0x25dc4ab880b12ea 0x240448e497589a2 0x99c4a8491d9156) (w 0xca448e8975121e 0x14742d1844308be 0x15f42bc843d04aa 0xcc01883b1080a)) (q (w 0x14e41d983d1078a 0x25c400c85b70b62 0x243e2ea84310952 0x16ba48ec6070c59) (w 0x101446e497588f2 0x25fe22088dd887e 0x18cc4c0c6ed0da1 0x19ea4c1c1f10b06))) (q (q (w 0x26061d085831302 0x164c26684fd0502 0x1b641c4851b0a32 0x184a4c2c6690d56) (w 0x164c04486e10d6a 0x7ac140827f0072 0xe2c1c482f106ea 0xa0c04441eb8576)) (q (w 0x164c2ab85830072 0x180c30886dd11d6 0x198c36881eb0cde 0x19ec2f685f10c16) (w 0x13f427f83a10cf2 0x146c28c84d3099a 0xaec22d85d310d6 0x5ca0f5c8bf0396)))))) (q (q (q (q (q (w 0x48409184b509ea 0x174044803909a6 0x1b441ba858309fe 0x17b42f8860b0cc6) (w 0xa040f886310c66 0xe2c1c4855705e2 0x1b7433885950b26 0x180c30286230c22)) (q (w 0x1ab435886b30bfe 0x2614304869703d6 0xaec22d85d310d6 0x1763e788bf0396) (w 0x87c090c2670549 0x5ce10582988247 0x99c16e87f1101e 0x191c2bd85af04aa))) (q (q (w 0x261402e86090a3a 0x174c415886b0036 0x22fc0e582bb08b6 0x11e445083b107b6) (w 0x12a44b88019080a 0x22bc39184410862 0x243c4bf88d31192 0x16dc13a85d501a6)) (q (w 0x24ac4a9405d8a72 0x154c15d845b03d7 0x155e16e832284ff 0x209c3a2880b01f6) (w 0x174c195833f066a 0x1abc30086f10b86 0x9fc21f84430a36 0x17b60e584d10b62)))) (q (q (q (w 0x3ec19182dd12b9 0x170c195833f0e82 0x146c35786010de2 0x16c42f6896112ee) (w 0x22622f6c1cb09a2 0x13442f6889d04fe 0x64487897f0b62 0x175421884a912e2)) (q (w 0x10fa2f6c5390b6e 0x17fe2ca85f18886 0xaec37886010db6 0xa6449f86d88c27) (w 0x15ec22182550b2a 0x87c2d187e3087e 0x3ec1938323040e 0xcac19a873d1002))) (q (q (w 0x184c4a985c109ae 0x22ac49a88a70576 0x25c400c85b10bda 0x243c2ea84310952) (w 0x184e46d85fe8bdb 0x99c2bd85a306c1 0x17542e9870d0c26 0x184e38b871f0bb2)) (q (w 0x184a319c2dd06c1 0x16fc37886010db6 0x1c7c38d84d10aa6 0x16c402e85ed0e32) (w 0x9d4069890f12fe 0x159a02ec5390b6e 0x15242a7824512b6 0x14e4487805d0a46))))) (q (q (q (q (w 0xe2a02ec0d304ea 0x13fc3b645ed8562 0x256c1d84613913a 0x14e42918579080a) (w 0x17e2323c5d50b6e 0x25b405f85af0aee 0x198e004853905be 0x208c0d1815b0ed1)) (q (w 0xe2c2e981a90386 0x170c37886010cda 0x198c4038965066a 0x16e42d887e90562) (w 0x232446285d50862 0x25b2331c899114e 0x2572356c0f105be 0x2264268866304ce))) (q (q (w 0x191c25488c9114e 0x1cec35687fe8cc7 0xd8c39746d18012 0xb7c4b680f10176) (w 0xfac27248eb8012 0x2ec020813711ce 0x9841b18205016a 0x1fcc385872d05c2)) (q (w 0x16c413f85d311d6 0x10c436885b70bb2 0x239e29c85b90baa 0x239c40586ad0e89) (w 0x14e4268833f066a 0x175421884a90b72 0xcac33186470012 0x2ec1b1894c8d5b)))) (q (q (q (w 0x228400482df12da 0x23ae2e988a091cf 0x66432586df0c51 0x1e5c14c81c301d6) (w 0x57c158820b0ee2 0xd8c3f8813d02b6 0x954475882b04ce 0xb844a8490f91a6)) (q (w 0x239e473880f121e 0x16e42ec85390d5a 0x198c32385d50862 0x11041d989688d5b) (w 0x16bc4b6851d0aee 0x99c1b180c30176 0x17642d8853905c2 0x242ea84310b72))) (q (q (w 0x3ac06e86d0921f 0x6e41c383530332 0x10fa368c5d30f0e 0x24ae27684b10766) (w 0x253c49ac5170886 0x1b4440d877b0372 0x24d649a851a8da3 0x25360d280bb0345)) (q (w 0x24d640d89350352 0x73c1c3836f0ec1 0x174c38b894d0352 0x256413f86d1126a) (w 0x1a5c33686af121e 0x1bc430486010c4a 0x239c26885c30dde 0x17642d885390d5a)))))))) (q (q (q (q (q (q (q (w 0x191c2ea84310b72 0x57c1b146258cc6 0x174c40e466385c2 0x2502356c5d90cc6) (w 0x6b4400833501d6 0x56c05d876312da 0x20741708363027a 0x224c35687890ba6)) (q (w 0x189445588af1202 0x16e42ec85b10a72 0x191c00485d50862 0x1ddc133877a8863) (w 0x191e230843e8c4b 0x255c13f83b30e1a 0x208c415882709a2 0x191c38b46ad903a))) (q (q (w 0x255c13f83b30ba6 0x9fc2e9889884ff 0x9fe2d888eb09a2 0x9fc323c5d31139) (w 0x1b462e9889284ff 0x14742d886ad04fe 0x17641b085d50af6 0x148c2d184050762)) (q (w 0x174218857b0afa 0x175406985b70a72 0x175413a85c704ea 0x34e2e9881080bb) (w 0x25d42d780c306c6 0xb840694275905e 0x10c607a81a484ff 0x6dc0e3877d0e62)))) (q (q (q (w 0x1c3c22d851b0352 0x9fc00c83c512fe 0x1bc430086af04ea 0x17642d8883d12a6) (w 0x102c41a87a71082 0x17542bc84050762 0x14e42db882f107e 0x20dc42284d10952)) (q (w 0x10141d8895b00ba 0x20bc41f85d50af2 0x9d629c85b700ba 0x9fe22d81c70a35) (w 0x1abc13f897f0e1d 0x13744a986f10c02 0x24f42a48731107a 0x9d441983c1126e))) (q (q (w 0x14e42bc84050762 0x20bc2db85d50b62 0x20fc3d388451082 0x237213ac05d106e) (w 0x25bc21c427f905e 0x9fe417827f0d5b 0x165415382a311b1 0x81c13f870f08b6)) (q (w 0x180435f86db0a82 0x1bbc37883b30c12 0x16c429c895312ae 0x34a13fc5530a3a) (w 0x3cc2be801904d6 0x130c26288ef079e 0x134426e88330e62 0x168441e827f0996))))) (q (q (q (q (w 0x1e9c41a82750a46 0x20dc41f8841108a 0x175429c805d105e 0x3f4263405d8b6e) (w 0x173c2e8881a81a7 0x9fe4b5844084eb 0x86c2a6824f0641 0x23762a988f291b3)) (q (w 0x239e0dc81b50e31 0x1ce427f81cd0ebd 0x146426884dd1102 0x1652475c1a90a36) (w 0x1b641c5851b0b7a 0x15322dec6690d56 0xb8400c48ef8446 0xf3444c48f383ce))) (q (q (w 0x1bec328490f9102 0x24d608581a68ca3 0x131a49bc335061d 0x1afa49ec3e907e2) (w 0x256e2c7894192f6 0x17144aec9290b21 0x25a6376867a92cb 0x20424b5c2210a95)) (q (w 0xdfc1b1496d86fe 0x25d607c81a492e3 0x68407b80f90ff9 0x21343da801892ef) (w 0x26161a1813092ff 0x19c44c3c6b50d65 0x1a3a4c5c5191313 0x1ad4348468f8dbe)))) (q (q (q (w 0x196e300865a8d23 0x1a8a4c6c8f70a31 0x263e35586a38e02 0x1ee642887b90031) (w 0x264640d815b02ba 0x1e9e41787a70031 0x1ef63de88550031 0x1e8e40a87a30031)) (q (w 0x24ea4c9c3cd0871 0x180c325493b89c2 0x265619583128c97 0x5960b3800f02c9) (w 0x170a0b3c7010cb1 0x59c33449979246 0x197a4cdc3131333 0x18ac189899d8c0a))) (q (q (w 0x26863798698933f 0x269625b89a38c4e 0x1bbc4d3c7010d2d 0x26ae32d86269353) (w 0x1e7e3fc879f0031 0x1a32303c6070c9d 0xcd4448464f9342 0xca24d6c8330ffa)) (q (w 0x134440749af8442 0x1aaa4d8c8010ffa 0x181431549b3934e 0x20dc19a88ae8c0b) (w 0x5840d1462b9002 0xb3c2fa8652936b 0x1ed410245f58c6a 0x19dc1d047b5910e)))))) (q (q (q (q (q (w 0x7c42fe8638936f 0x18e613282a48bfb 0x96c1b083170549 0x26ee07781a09373) (w 0x14cc4dec5390b55 0xd8c02a8360937f 0x270e4c483889383 0x27160f181e70651)) (q (w 0x271e0b0815f0f71 0x69a4e4c267053d 0xe6c26449cb82c2 0x99c2be49cd872e) (w 0x2746291857a939f 0x1a2a4e9c2210545 0x275e35589d58e02 0x10fa4ecc5230b5d))) (q (q (w 0x1b042a149db8782 0x259c34d46018c02 0x277e1cb83d893bb 0x9d441285d31135) (w 0x2786379868c904b 0xa924f1c2210a99 0xe742a749e58442 0x154c2a149e7872e)) (q (w 0x1e6c3ed801893d3 0x27344e2801893d7 0x21243d88018938b 0x27b617e80d48f63) (w 0x13124f7c2650541 0x8aa239c4e108e6 0xb6c191422b83c6 0x107c23149f181e2)))) (q (q (q (w 0x27ce21f844107e2 0x16544fac6030db9 0x15c2be852893ef 0x13443f849f98026) (w 0x24a42e249fb8fbe 0xf4421f49fd8b1e 0xd240fd834693ff 0xd26157838a868f)) (q (w 0x10fa500c0510129 0x7340d04a03879e 0x7fc1a24a0581f2 0x82c44c4a0783f2) (w 0xd82505c7ff1413 0x283e12a8a0d8592 0x17121fdc24f07f5 0xc041b14a118dde))) (q (q (w 0x96c1504a1385f2 0x285e37d85e6942b 0x28660f880050c5e 0x170a50dc5510b81) (w 0x13742e145b38b66 0x287e3348388943b 0x179e2f485e70009 0xc422f4c3e913bd)) (q (w 0x10fa304c6090cb2 0x249c2e24a218062 0x17a421e49278626 0xda41c345e98882) (w 0xccc19a87489447 0x8a60f18228944b 0x289e3e983350fad 0x170a514c05906cd))))) (q (q (q (q (w 0xce450e4a2b8672 0x28b608181a6943b 0x1512517c0d9034d 0x14cc2934a318416) (w 0x180c32e452783d2 0x15402b857e9467 0x9542c0857a946b 0x28e619a838a946f)) (q (w 0x1a2a51dc5530b89 0x180c337497b92f6 0x28f601982a28c07 0x1b7251fc2670541) (w 0x29061c586038c06 0x21b2521c3350ef9 0xc42522c82f066a 0x29261c38a479332))) (q (q (w 0xa1c525c28d0541 0x293e11f82a0949b 0x62519ca330d85 0x68a528c0f501de) (w 0x15442e24a53938e 0x1fb4157871e94ab 0x296614a82b114af 0x1b6252bc8db14ad)) (q (w 0xce44224a5b934e 0x297e1e084c694bb 0x1b02530c0730e1d 0xf342204a638de6) (w 0xbc01984c894cb 0x29a624d83b094cf 0x29ae213893d098a 0x131a536c0550541)))) (q (q (q (w 0x7fc1634a6f8066 0x29ce039883094e3 0xd2a53ac3cf0991 0x12541d84a7783f2) (w 0x29ee26b85c294f3 0xb0e16281f90585 0x10f2162c1670db1 0x28cc1894a7d80ae)) (q (w 0x16c42e04a338a86 0x2a0613482a494ff 0x8aa541c3970881 0x2a1e1918a858482) (w 0x1ca400c4a898652 0xe6454147298e6a 0x2a0e36d85948e6b 0xe840028a170ced))) (q (q (w 0x7ce0f98018942f 0xca2545c51d0b55 0xcac1904a8d85ba 0xd9a548c207151f) (w 0x14cc2924a9385ba 0x7f402283b08a4b 0x270e4e18516808b 0x110254ac45b0a35)) (q (w 0x1ad43704a9780ae 0x2a6e49d80d29533 0xe2a54ec4d30a2d 0x2a861888a9f9332) (w 0x1f4c551c06f0e15 0x17d62fa81f0954b 0x262553c2ef0b3a 0x12d2217c427085e))))))) (q (q (q (q (q (q (w 0x145a4d1c1991346 0x2aae0cc8aa991ee 0x16ba556c0dd0331 0xfa42a64aaf85ba) (w 0x16942dd4ab187e6 0x265c1c34ab385fe 0x2ad64d9851a932f 0x25a43494ab7896e)) (q (w 0x285a22ec45d0742 0xd82349c46d08ce 0x146a4b4c2ff0612 0x25242e248f791ee) (w 0x25324a4c55309ba 0xf342644ab9839e 0x2af602e85ac9577 0x1f52527ca4f0549))) (q (q (w 0x173c2e98abd05ba 0x10142c28578957f 0x2b0e0e881a49583 0x237454cca990d65) (w 0x1c2422d81cb152a 0x15c2fc4ac58fae 0x2b0c0d180f514a2 0xb742d545f983a2)) (q (w 0x2b1e0ac81a294a3 0x2b1c3bb4ac9839e 0x2b0a565c1a90372 0x7440ce4acd81f2) (w 0x146c4eb8434833b 0x26764ce869c93af 0xc42567c4ff0ea1 0x251428b4ad19356)))) (q (q (q (w 0x13d425a46998d32 0x1c0431686970332 0x18b635b86ab0cea 0x23dc0cc494581d6) (w 0x2b4e225858e91ef 0x3ac4d2c9a50331 0x2b5e1358a9295ab 0x8aa56cc4470a35)) (q (w 0x148429f4adb847e 0x174c3ea4add8d76 0x13fc1bf875095bf 0x8641a1832695c3) (w 0x25164a2851695c7 0x26404e81d300d5 0x19fe33f83a095cb 0x4740d481350e55))) (q (q (w 0x2ba62db85a895cf 0x3fc3954aeb8a46 0x2bbe16e8ade95db 0x1712578c5b70b5a) (w 0x1fb42a9853f12aa 0x24e432c4af38fd2 0x13241d98af28cb3 0x12fc22049398672)) (q (w 0x132c270872b1272 0x16dc2d4851d0fa6 0x1b64474858e897f 0x154c29f86bf0e02) (w 0xecc3f485810fda 0x16a428e84bf0986 0x1f8457887f10b6e 0x23a64ad853e897f))))) (q (q (q (q (w 0x1f6c25f83d90881 0x154c22589fc87b3 0x1f4c19c87ed097f 0x1fc4577872b0b02) (w 0x127427087e30b5a 0x24e63f484c30996 0x256e2a9844b11d1 0x1fb234ec6b50d39)) (q (w 0x16dc2d4851d12b6 0x23ca4fec5810772 0x27f43ef4aef84d6 0xf5c49c87e30fe2) (w 0x1f841ec87dd0fb6 0x102c00c43d98fd2 0x130c26283d7017a 0x15c62b88ae89273))) (q (q (w 0x24a42c743d987b2 0x1fa43f6855312a6 0x2bc60d481a29253 0x1312330c6750cc1) (w 0x132257ac4c30062 0xce41d987d3021a 0x1cac3f884bf12b6 0x132c27087dd0fc6)) (q (w 0x23a225fcaf51286 0x10f422184410766 0x27f43ee48e98aa6 0x1f7c3f187f111d2) (w 0x16dc2d4851d097e 0x16043f483d90fda 0x112c49443d98ae2 0x2a6428a44bf8fda)))) (q (q (q (w 0x2bac1ec45718b1e 0x2bd41eb84c287b3 0xcc018832691d3 0x27f62c283b09253) (w 0xf663f387db07b2 0x8aa57bc44b0b25 0x2be61908323005e 0xee42c78a5b0961)) (q (w 0x3645734afb8896 0x171425a851b0656 0x1b7c37a869b0d62 0x110c573c58f0dba) (w 0x27ec57d87dd087a 0x11c424c84930fbe 0x1fc42a985850762 0x16043ed87e70fda))) (q (q (w 0x1f8c3f483d908ca 0x2bcc17985b495fb 0x1ba41d9852112ae 0x19f4354843f0d76) (w 0x110c22a84510742 0x1fa43f287990fb2 0x2bec3ee8ae70fda 0x1fb43f889fb0aa6)) (q (w 0x11942c085690b2e 0x1f7c249849908fe 0x1f6c21183b108e2 0x2bf43f483d90fce) (w 0x3ac0cc4ae78fc6 0x1ae437d867695fb 0x1aa437446778742 0x2bfe1d085b50cfa)))))) (q (q (q (q (q (w 0x1caa580c5530a7d 0x6e40e4877712ea 0x86c2a54b038352 0x19ee33d83a0960b) (w 0x2c1e10d8aef05c5 0x2c263ed87e713f9 0xcc00c840b07a9 0x159c2bf85490a96)) (q (w 0x89a585c1f90516 0x15242a582d307a2 0x2c1a586c567040a 0x148c2a4854b07a2) (w 0x1aac28a4b0783f6 0x1a5c21e87010886 0x9142a783b30962 0x1f9c3cd8b0d160e))) (q (q (w 0x2c3e291857f0fb6 0x15242a5803307a9 0x112c2b885511623 0x153a589c7db0fba) (w 0x102c00c821d07a2 0x2c4c5868b0f162b 0x1f7c3f684650b02 0x2c2c24b85ab13f6)) (q (w 0xf64584847508e2 0x1f9c3ed8ae70a46 0x6a428d4b0f8f36 0x1c04221818d0d56) (w 0x1a5c21e805500a2 0xecc1e884b10032 0x15fc58382450a9e 0x148c5868b150a46)))) (q (q (q (w 0x1b7c34d84b0960f 0x163c2a786dd0766 0x2c442a88567048a 0x1d4458387dd0896) (w 0x16ac5858b0f09fe 0x125c24a87df13f6 0x2c2423a84710932 0x16043ed87e70f36)) (q (w 0x2b9c29183d908ca 0x23ec2a743d98fda 0xf643f046dd8a92 0x23ee184836287b3) (w 0x10f21ecc3d90fc5 0x9ac56f4ae78816 0x101421e4b078afa 0x15543548adc9613))) (q (q (w 0x7c00286930bee 0x12c425b840108da 0x1b14345869711be 0x1acc35586b50e02) (w 0x100622583b90a2a 0x155625b89b30a29 0x130c26480ff09d5 0x19f633e83a08d2f)) (q (w 0x15a43ed8aef1579 0x250c359c57d15be 0x1f6c1d883d9080a 0x13bc46f4add8fce) (w 0x1bcc355868d0a2a 0x112c35f86c10e02 0x2a0e13e8a829617 0x1b3c37885830de6))))) (q (q (q (q (w 0x16c437d85bf097e 0x147429085a90d72 0x165c3f287990fb2 0x112c3f485530ad2) (w 0x2c2c29f44bf8fda 0x160e3f687e90aa6 0x1b3e355894f0fad 0x2c1a378c26b0af9)) (q (w 0x3f407980190812 0x12fc2c183b30992 0x1f7447484cb09d6 0xf643cd87e315ba) (w 0x1f9c3ed83b10826 0x117c5624add8fe2 0x2c1e3f48405087a 0x1f741dc84bf0b05))) (q (q (w 0x104c3f489fb160e 0x1f7c3f087f10fda 0xec43f08add0fc6 0x260225fc7e70fb6) (w 0x136c26c8add84fa 0x1b64367858f0b2a 0x1b3e2a987e50fb2 0x137426280f30e55)) (q (w 0x2b2c3a84b078996 0x2c3607583109597 0x1caa587c0d1094d 0x47406c87091586) (w 0x145428b84b708b6 0x1c0436f86ab0d36 0x2bcc29f86bf0d86 0x4763f487ed0aa6)))) (q (q (q (w 0x160a35fc1b91289 0x1f4a2c1c7e90772 0x1f5c3f186bf157e 0xcfc0e489488d7f) (w 0xecc21f872b0886 0x1afc3bb811d0bf2 0x1f5c3ef87db0f36 0x1fa43f687e3158a)) (q (w 0x17945708ade823b 0x160c3ee811d09f2 0x16a428e87e313f6 0x4763ef87f107b2) (w 0x15ec2bc8059081d 0x17e607b81a48b07 0x47625f85b70239 0x1afe3f48b010fd9))) (q (q (w 0x1f5c513833f15d9 0x2bd449c86b28d87 0xf643ed879b11d2 0x12fc2db85ad023a) (w 0x171449183868d67 0xda419f81c91273 0x126c49d85e50e56 0x1f5c2a986b30996)) (q (w 0x4742db87ed0fc6 0xeb41ec87db0fce 0x4763f487f1097e 0x1afc46f89e10d81) (w 0x4743f044bf8fda 0x1ace1dc88de823b 0x1b061ac828704d9 0x2c444fd85510b7d))))))))) (q (q (q (q (q (q (q (q (w 0x130a4a2c7f10fb6 0x2bac08e49e1879a 0x14540c98ace957f 0x6458380c1016e) (w 0x1aac377894507a6 0xecc46f868b0e02 0x1f9c3cd87f10dba 0x1f743f6844b0fb6)) (q (w 0x16bc36085a90b62 0x101421287e10f36 0x1f8c55f83b10842 0x1641fe87db0fce) (w 0x4744e885230af2 0x26a4258411d87b2 0x1b06199838a8d17 0x15f41b38057081d))) (q (q (w 0x149e1ce85268e03 0x14923cdc0b713d9 0x79c173452583d2 0x89e0f1822685cf) (w 0x11e2117c1e3045d 0x14e42dd44798736 0x14a60f485288b77 0xb921eac39707a9)) (q (w 0xe6c23d42e583ce 0x9b60f2826c88f7 0x9ba138c1e504e1 0xe64207426f83ca) (w 0x11f61cd847c881f 0xf5a116c1e30459 0x79c17143d7872e 0x9ce0f2827285c7)))) (q (q (q (w 0x162a208c3990821 0xe64206458b8a6e 0x24261cc8908881b 0x159a2b2c5350ac9) (w 0x14e455945678a6a 0x157e296855e928b 0x100a2dac5310b69 0x77412c44038722)) (q (w 0x1586296856084b3 0x832167c1df059d 0xe4c237420d83b6 0x8460ed821088df) (w 0xefa107c1db041d 0xe3c1de43bf871e 0x147e0f0851e877b 0x11ca290c1e10a41))) (q (q (w 0x3ec571447381e6 0x29ae4e68a6a93db 0x27e2553c531154d 0xe4c34949f983d2) (w 0x17de2fb80048d27 0x122fdc5fb0009 0x17bc00245eb8bd6 0x162f980048bdf)) (q (w 0x7c22f9c62f03e1 0x18d40f8462f8c62 0x7c631b81f08c63 0x188a1d0c6790741) (w 0x1bcc30d46238dfe 0x184636f86108c37 0x187a30ec6b50c39 0x1bec35c461f8cea))))) (q (q (q (q (w 0x18de37d86808c6b 0x190231dc6fb0c75 0x1bf42f546418df6 0x18be37e862e8bd7) (w 0x17ba1d0c6fd0741 0x1bb433d45ef8dda 0x1636b80048ceb 0x185a318c6d70c61)) (q (w 0x1aa434246178d52 0x17de35485f68cf3 0x183233dc6a90cf9 0x199c322460d8cce) (w 0x195e33386568c8b 0x622fdc6670bf5 0x7dc00c41e383c6 0x7a60f4801883ef))) (q (q (w 0x620f2c1e50031 0x7d400c41e783ce 0x199e3d5801883eb 0x6233ec7750031) (w 0x1f3400c46818f82 0x1aa63e480188d0b 0x6235ac74f0031 0x1f1400c46b98fa2)) (q (w 0x2e00582048033 0x812008c0110409 0x1eb41024015802a 0x147e1ca851e840b) (w 0x147a290c3950a41 0x14ac290451f8a56 0x1b5e1ce85248a43 0x2512294c5330a51)))) (q (q (q (w 0xe740f446df892e 0x199e1c6866683d3 0x19f2102c8590409 0x2174340467d8f02) (w 0x1a1643486848d03 0x1ad2354c8650d51 0x21b435c46b58eb6 0x6643080188d73)) (q (w 0x27e2376c1df154d 0x133c33d46f380aa 0x1a2c4a946fb89aa 0x1bf62e787e08d17) (w 0x79a37fc02b0455 0x9ba3a7c0110016 0x2fc544477580aa 0x1540b147ab8012))) (q (q (w 0xa1c13747ad86c6 0x30c3e0c36706c6 0x180c2c947c5801e 0x19562fb86548f93) (w 0x1f362e189a90969 0x16ba3e8c14515f9 0xd8a24bc5ab092e 0xecc36e485982b2)) (q (w 0x27e60ab81a2928b 0x2a9e083810103d1 0x1faa559c4210879 0x31423c4abf8b9e) (w 0x2b3e1128326958b 0x692571c5fb0d79 0x248c2e24aeb8212 0x27aa579c38b15db)))))) (q (q (q (q (q (w 0x2c4e00880150016 0x2a2a58ac4650b59 0x119425a4b178592 0x2c6e1e989ea9633) (w 0x132258ec0dd1345 0x1f8258fc10907a6 0x37c3e64b218b96 0x163c4bd84348f9b)) (q (w 0x2c8e2c0857892f7 0x1fa2592c1990eed 0x37c25a4b278dba 0x2cae06c81a49653) (w 0x157a3e6c3390f99 0x6922afc62f0d92 0xee459346c9820e 0x1652593c7e70766))) (q (q (w 0x1eaa596c38b0c06 0x1f9c58947ab818a 0x2cbe0e189c29627 0x148c1358b1b0db9) (w 0x11dc1ec87e713a2 0x81c2a54b1b823a 0x142c1d84b318aa2 0x11c45874b338a12)) (q (w 0x7241c34b0f8b6e 0x2cde1a08322966b 0x1f5a069c3d301a5 0x148c2bc4b039606) (w 0x2cee1e384c69673 0xff41d3894511bd 0x10cc29185790b06 0x171417985b4967b)))) (q (q (q (w 0x16dc23885a8967f 0x2cfe59f85be9683 0x16aa5a1c0ff098d 0x2d1e1698b458b72) (w 0x10d4026801f0bf5 0x2ac23786951693 0x1f5a055c4b1096e 0x1a9c2834b4b8386)) (q (w 0x13420145078cea 0x109404b4403886a 0x36407c8b248ceb 0x165420e8adc8d4f) (w 0x1b3256ec5530b1e 0x262428b46cd8bfa 0x130a5a6c387164b 0x4741e3892f07ea))) (q (q (w 0x1a265a48688969f 0x153a5a4c2ff0b75 0x15444974b518796 0x2d461128b5096a7) (w 0x12c42c783b316a5 0x1aac35889a713ea 0x153c1f6854a96a7 0x2d5e2eb85a896ab)) (q (w 0x2cba52aca550a99 0x17542c14b2f86de 0xe9c3ed85230b52 0x251c59f4b59823a) (w 0x172c27684670a2a 0x1794570851488cf 0x26842d885810d5e 0x119c258868b15f6))))) (q (q (q (q (w 0x14fc29086350dca 0x1fa41dc85531616 0x10cc3f6844b16b2 0x172c3f785d30faa) (w 0x119e3f085cf0fd6 0x1abc21a84ef0a29 0x12c434d89a10d1e 0x175406285aa8d17)) (q (w 0xe9c1d4858308f2 0x10cc3ed8523164e 0x173c3f585cb0fde 0x11943f6844b0d16) (w 0x27ec3f087f108ce 0xee43f44ae18fbe 0x1fb4225868b15c2 0x1f7c3f8846708ca))) (q (q (w 0x16a2233c7e113f6 0x17862918b3d0bc2 0x1fa420083ff0d65 0x145435589d50bc2) (w 0x1f9c3ed87ed0896 0x1f7c3cc87d90fca 0x1fac2e587ef13f6 0x119c27c87e10b9e)) (q (w 0x2ce421085828803 0x16045a945e18a46 0x1a2c1dc87e90bc2 0x11943f6844b0a2a) (w 0x1f7c21987db0802 0x1fac2e587ef13f6 0x119c27c87e10b9e 0x119e06c84c88803)))) (q (q (q (w 0xf4c263468b8766 0x2bee17d82e495c3 0xf242634b0b86ca 0x235c1cf8b3e964f) (w 0xbcc2fe86d50dd6 0x254c2e2827d046e 0x1abc4fa89210b2a 0x154c28a85710d62)) (q (w 0x9f64c68198846f 0x15c42b6856b097d 0x112c3cc87e5046e 0x15b63f687e90aa6) (w 0x1b6c3748921167d 0x13f427d8add0cf6 0x19da2b8c553046e 0x256c4bd852107fe))) (q (q (w 0x12fa36ac44b0aa6 0x160c2be851d07fa 0xecc13586d50b02 0x2c1c2618af513d6) (w 0x112c2b884cb09b2 0xe9c1ed87e90fda 0x1f943ed811d169e 0x1f8421987990fb2)) (q (w 0x275a25fc7ef0fd6 0x15c427783b51606 0x1e643ec87e5046e 0xed622585cf0b96) (w 0x3f44f584090de1 0x235c5318a828813 0xecc36a86bf8d7e 0x1b4c2908409098e))))))) (q (q (q (q (q (q (w 0x137433d872b0d76 0xed426584db09b2 0xec43f484130aa6 0x1f9c3ed8b1b07b2) (w 0x11dc23887d90fca 0x100425f87ed0896 0x1fbc2e787eb0fe2 0x1f842e987d50b96)) (q (w 0x16e416b85aa876b 0x158c2c38b130813 0x148c1e3892f0b06 0x1a9a378c3a70fb6) (w 0x642288c4f30a22 0x1c240ae805f06fe 0x6a45a581b70ea2 0x24744c385110a32))) (q (q (w 0x16042c786e30dc2 0x3e43bb85d30faa 0x1c042d385828a23 0x27ac13585110e03) (w 0x1f9c3ed84c71536 0x173c3f585d30faa 0x1f842e587ef08ee 0x144626e872b0996)) (q (w 0x27ac2c0826b0e01 0x14441d983c90daa 0x1fa42a9857109b2 0xed41d383db0de2) (w 0x12fc23b87ed0896 0x1e643ec87e50fb6 0x1f5420087f10866 0x1fac2e587ef0ba6)))) (q (q (q (w 0x1a9a1dac7e10b9e 0x1b3c0a281af1206 0x131c39580f90eee 0x142c26584dd0ea2) (w 0x1fa41d882370826 0x1f6c08e8b1b08e2 0x1fc43cc87e50fce 0x1fb427c87ef0fd6)) (q (w 0x14460ae8364897f 0x2a6c4f5857184d6 0x1374261872b08ee 0x1fa41bf82370996) (w 0xe9c1d486f10a1a 0x1f943f387db097e 0x13e43f087f10f32 0x8de3f787eb0fda))) (q (q (w 0x1aec36985210d7d 0x136420986d50cf6 0x15b41d8855309b6 0x47458d84710fd2) (w 0x1f643f287e70fb6 0x1fac2e987d50fe2 0x112c2e587ef0b9e 0xdfc2b844bf8fda)) (q (w 0x27ac23b8b068d4f 0xf24286856d0d4e 0x12fc1d383a90de2 0x1fb422582370766) (w 0x174c3ea87f10866 0x172c3f785cf0fd6 0xed427c84010fc2 0xed60608322846f))))) (q (q (q (q (w 0x11e2200c2330bf9 0x12c225fc40f001e 0x3143e2456d88ca 0x1b3e16e89c08d7f) (w 0xc8211bc2370fc5 0x42457046d385ba 0x1bc608484c68dab 0x89a380c1cf0345)) (q (w 0x1e662a585490066 0xca419382f905cd 0x1f16249890885cf 0x235e24d842711c9) (w 0xb92472c63d041d 0x256e1b083650182 0xca24bdc3fd1645 0x10409c498d85b6))) (q (q (w 0xb7413083609507 0x2c4e54c8518960f 0x2b3a58dc0db0331 0x8941904acf81f6) (w 0x2d2e16e83629647 0x25233bc6770a41 0x2b142d54b5380c6 0xb7457c4ac58b52)) (q (w 0x148431a85f296b3 0x2d761e6854896b7 0x9b25afc4050761 0x134c5944b618516) (w 0x2d8e07a89ea9653 0x27aa5b2ca990b25 0x1fba5b3cae71406 0x251c28b4b219642)))) (q (q (q (w 0x1a0e1d08682928f 0x17f25b4c3a90a19 0x4725b5c2b50572 0x11d41d84b6d8782) (w 0xf441e189eb023a 0x29a208ec7e70fb6 0xfcc5b34b6f8842 0x2d3c49786dd08ee)) (q (w 0x2d3e1e687e70a46 0x1faa581cb030a2d 0x1fae5a786fd8dfa 0x2d3e11b87dd1642) (w 0x11941d489450961 0x269c02e85a9158a 0x8dc3ee87e70d56 0x251629185690fbe))) (q (q (w 0xea41d6811d0db9 0x15e25b8c5230fce 0xf0c08e83d9080a 0x14542218ae7087e) (w 0x8dc3ee8523128a 0x1f8c5a787e1157e 0x1b0c2ab411d9642 0x17143ea832b144e)) (q (w 0x1b0e35789210ba6 0x1fb43f485531606 0x36458c49458fc2 0x289c16e8323157a) (w 0x174c2e287d50656 0x1abc4d389210b9e 0x1f5611b87dd0d56 0x2b7c3eb81c31595)))))) (q (q (q (q (q (w 0x1fa42a987d50a2e 0x1f844a287df0fda 0x2c843f187f1023a 0x251657389ea823b) (w 0x27ae23b81050989 0x130a513c44316cd 0xf144a24acb96da 0x27ea4a2c461087e)) (q (w 0x1fae11b87dd0fd6 0xec448cc4051231 0x1f6e3f387db128a 0x1c2446e81cb1625) (w 0x11dc51387d70fb6 0x8dc3ee8acb08e2 0x150401383bc8fb7 0x1fa43ed86fc8fcf))) (q (q (w 0x132c3f889fb0fd6 0x2c843f187ed023a 0x1bf623b84c4823b 0x13923edc91f0d6d) (w 0x68a3f5c3a7075a 0xb8a46ec44100ae 0x29f40d1494585f6 0x289e07a8ac293f7)) (q (w 0x1ba2565c2e106cd 0x2a6428d4adf8cf6 0x146a589c58f1607 0xecc2f84b1989a2) (w 0x8941e8854c96cf 0x2dce249847a96db 0xf3426380bf13c1 0x30c05d8aba96eb)))) (q (q (q (w 0x143c26d8adc96ef 0x15241fa86dc96f3 0x2df621483b096f7 0x23d429fc7e70a7d) (w 0x13445bc85210db2 0x2ce23f3c55309b6 0xea45b883d90816 0x15a4291805d158a)) (q (w 0x8dc3ee8b4f157e 0x23c21ecc7e11642 0x23d42e7843f0a42 0x18d43748b3f0dde) (w 0x110c22a89b70cf6 0x1f643f286c30a36 0x2c842cb82370fba 0x4743f084fb09fa))) (q (q (w 0xf643f485530fc6 0x1f9a361c7f10fda 0x26dc31a86370b9e 0x1f9e27d84fd09b6) (w 0x2cfc37789a71255 0x110c22a867b0dd2 0x1b0c3ef87d50a36 0xf643f485530fce)) (q (w 0x13f427d87f10fda 0x1f743ec87e50fc2 0x165c08e87e3046e 0xf1421f42379642) (w 0x1b0e54c859487b3 0x12d23eac45b152a 0x27e45b147dd88d6 0x1cac3bb8ac31572))))) (q (q (q (q (w 0x6a43eb81c90372 0x4743f084ff0ea2 0x1f5a08ec7e3046e 0x8dc08e87090396) (w 0x154c2ca411d8fc6 0xf0423b84c2846f 0x1cae47983628e13 0x2a523ebc1010341)) (q (w 0x7aa3f2c45b16ca 0x126406a41eb8aa6 0x1fa629186dc8fcf 0x23c601780bf03c5) (w 0x99c15182230a49 0x24ae08481a68a4b 0x6b439684310ef1 0x201a54cc1a90376))) (q (q (w 0xf3c2634ab9846e 0x17cc3208258957f 0xdbc17883730096 0xe241c582990ade) (w 0x23bc2a687d3040e 0x15742a9880707a2 0x1e742ca85930aa2 0x1482590ca991006)) (q (w 0x17f435e85990ad6 0x163c2a085c505e6 0x88c403855312a6 0xae43e982a3040e) (w 0x2c8415382b1056a 0x181c47a89f51242 0x1aac35886af0ce6 0x200c3ce851b0d6e)))) (q (q (q (w 0xa8c3e942f39532 0x201a2b5c2a70562 0x16542a885530a9a 0x26c428d86b113ea) (w 0x1ffa54cc801101e 0x584590c7f30ba6 0x2d8e225880a969f 0x2d9627f837f0ea5)) (q (w 0xa9c15882a10fa5 0x2de62e7880896e3 0xd941b48b651385 0x20243f9826b16e2) (w 0x1ffc40585cf0ba6 0x146a5b2c79f169e 0x1e7a5b8c33f0fb6 0x5543cf4b7f969e))) (q (q (w 0x2e0e159880a9703 0x1cb25c2c33f101d 0x99c1b34b8781f2 0x2e2e2e987f29713) (w 0x27da5c6c15f1641 0x146c40386b10aa6 0x2bd426484cb07a6 0x88c4fa8ab893ef)) (q (w 0x4b428d80350d62 0x4b60d484cb0976 0x7ec12387e7026d 0xa941518285058e) (w 0x4b42638033005a 0x6940d4880b13ee 0x4b403987d2825b 0x1fd40ec82bb16fe)))))))) (q (q (q (q (q (q (q (w 0x694407880b1002 0x202a096cb8d010a 0x13745b847e78576 0x1fd439687e7101e) (w 0x6a409681cd1002 0x2cf4404412d834a 0x1fe42e585cf101a 0x1ffc4ea880b100a)) (q (w 0x27d42ca8553100e 0x1f9435586b10b02 0x203c40588010a36 0x4b40d281a91362) (w 0x15401781e48fcf 0x2e0c3e982a10546 0x2e1a4fbc7f9054e 0x2ae640789b109ba))) (q (q (w 0xda59ec5230afd 0x8f420b83a10c16 0x146c28b83e3090a 0x12d42e285c3024e) (w 0x269c490861b130e 0xe2c334866d0ce2 0x200c3fb880f067e 0xde3fe84d30392)) (q (w 0x42400d80d91002 0x2d3c3cf80f50e5a 0x200211ec7f50176 0x15ac405460b89fe) (w 0x2d3e017856b8fea 0x2d3c3cf81611715 0x8f611e87ff0176 0x6a43398b85070d)))) (q (q (q (w 0x1fcc1b781d10e5a 0x6943fa81cf0ea6 0x203a5a7c70b047a 0x124c13f4b8389ba) (w 0x2e1e53a83cf098e 0x1f4c150826716f1 0x240b4880b0562 0x73c15387f5000e)) (q (w 0x1c2c11e81a50ffe 0x1adc5c1851696f3 0x2de45bf815f169e 0x20040d487ff0c16) (w 0x73c3a981d10e5a 0x2d3e385823d034a 0x20040e88b830e59 0x2de6385823d034a))) (q (q (w 0x1adc3398b850715 0x1cb43058b790a2e 0x2d3c0e7875303a2 0x6a438588010fea) (w 0x1fea11ec23d034a 0x8f43ff460b96c6 0x2d3e22d880a847b 0x1fe45c3812d0ff5)) (q (w 0x2d3c4d8823d100a 0x2e345bf819b047a 0x2d3e0ac8b8a825b 0x116c17987e70ff5) (w 0x8f4407880b0576 0x2dfc0cd8b4f0ea6 0x2a52096c12d171a 0x4b43ff42f38fb6))))) (q (q (q (q (w 0x202c19f82f2825b 0x134c11e89f7101e 0x3d439681090ffa 0x4b40d2894d16fe) (w 0x28ec403412d8fea 0x4b6096880085e7 0x1fd23f3c1571701 0x6fc3fa49f7838a)) (q (w 0x1cb407a87e70ea6 0x4b40d481a513ee 0xbc54c412d847a 0x116c3fa82bb0062) (w 0x69c08481a30352 0xda11ec80b025a 0x1fd406c823d0ad6 0x1cb4084802f0036))) (q (q (w 0x200409681a701ea 0x8f61358366806f 0x20242b5c5cf0ffd 0x2af42e5880c8fcf) (w 0x1e7c3ff80bd017e 0xdc2b5880915ce 0x1ff22b5c12d034e 0x3bc081872d09a6)) (q (w 0x203423587fe93ef 0x12d42e185b10b5a 0x269c490833f1533 0x1aac357872d0ffa) (w 0x3bc05f80bd0206 0x203c55c8b650a36 0x69c06c856b0886 0x1fd409681a30352)))) (q (q (q (w 0x2a622b5c801006e 0x1aac35789a71242 0x202c19f844b0a36 0x68c0d480d9101e) (w 0x2fc2b587fb0fea 0x1cb440089f7017a 0x69c08187fd01de 0x2ae45b2456b825a)) (q (w 0x20040d181a9034e 0xdc3fa812d0ad6 0x4b604087fa806f 0x15ae26e833f1699) (w 0x27de0a4814d0bf5 0x17da54cc5770549 0x13da55cc14b029e 0xd9a4c7c519131e))) (q (q (w 0x2d3e1b28b4d85f6 0x201400a80110f3d 0x124c2d44b638016 0x1c43fd4b65893a) (w 0x2dfe133836496f3 0x2d925c0c5270afd 0x3bc0d34b838a46 0x2e2e2498478970f)) (q (w 0x2e36527822d0549 0x26cc4a74b8f84d2 0x2e4e10b854a9723 0x1042508c9a71421) (w 0x108c2074b95883e 0x2e662bf8b978af6 0x13a247fc8ff0a81 0x2cfa273c4e70752)))))) (q (q (q (q (q (w 0x20145b144e995be 0x2cfe170836295bf 0x2d8e1bf815b031d 0x2bce158855315e5) (w 0x25562e289550a85 0x2d60c880b50329 0xd825cdc217053d 0x16d25cec3650182)) (q (w 0x2e7e17786e98dd2 0x111421a84150b1d 0x23d436c86c50d22 0x2e8610382a4882b) (w 0x9fa21dc3cf0875 0x23c42634ba38976 0x81c4934ba58986 0x2e9e2a4854f0aa2))) (q (q (w 0x1ef24cdc99b0715 0x2f40f34ba98212 0x16a417f82e29757 0x2e5421f42ff8b5e) (w 0x1f142634b958882 0x29d422087c5887e 0xfac1eb4bad879e 0x17025d7c4c9098a)) (q (w 0xa9c1504bb19242 0xc9a5dac38b1767 0x78c1524bb78442 0x4245d64bb983ca) (w 0x266e199899a9777 0x2ef608481030f71 0x15242a78245044d 0x67e0ab819e977f)))) (q (q (q (w 0x131a5e0c1c90e75 0x2f0e1e78a750926 0x15e25e2c2b11155 0x6825b0c57f16c2) (w 0x40c3944bc78206 0xf342a74bc98e72 0x2f361e383b09797 0x2b9a5e7c3cd177d)) (q (w 0x19042f94bd18886 0xe3c34183bc97a7 0x1a0e158899a877b 0x22c25eac6070531) (w 0x2d76299853516ba 0x2aea360c2b10d81 0x1f161e68a650f8a 0xa625d1c4931745))) (q (q (w 0xfb42634bd7922a 0x59c1874bd987ea 0x1cc38c4bdb8cd2 0x15965ec856497bb) (w 0x25fa5ecc93d13b5 0x153a5efc1070202 0x3c08a4be18062 0x41c5d54be3800e)) (q (w 0x229a5f2c3270642 0x2fc2d64be78416 0x2fae103829897d3 0x1ee25f6c0f7034d) (w 0x2e725f7c0ef01ea 0xd7c1944bf184aa 0x108c2bf4bf3854a 0x1cc38f4bf58af6))))) (q (q (q (q (w 0x1c1a5fcc87b17ef 0x1c4a5fdc0730102 0x2ff65fd878300de 0x2c4a5ffc44f0b29) (w 0x2043c44b138896 0x2f9e5f388009803 0x1c3a601c0eb0969 0x6de41b877d036e)) (q (w 0xee435986010d19 0x20c4040877c8c03 0x440058684980b 0x2c3d14c07917a) (w 0x302600a88210022 0x11ea605c16106c9 0x4433e4c0d892a 0x1e3400a878d0016))) (q (q (w 0x26e61be89b8981f 0x2c608c0150f4d 0x304e41d825b04ca 0x20ec00580111821) (w 0x87c07d83289823 0x3bc0af81a6982b 0x30660608328982f 0x170a60dc12f0349)) (q (w 0x5843d34c1d928e 0x29341b24c1f82be 0xbe418b83449843 0xf4401a43178482) (w 0x30965aa83d49847 0x20ca613c5230a9d 0x152a614c83d0772 0xc041b04c2b8a46)))) (q (q (q (w 0x30be06185ac985b 0x30c61238241053d 0x1502619c35f034d 0xdf44ad4c3591ea) (w 0x30e624a8478986f 0x97461dc5870af5 0x308612d8c20987b 0x21ea616c2f91859)) (q (w 0x1ef261fc44d08b6 0x310640e816102be 0x2e92621c21f0545 0x79419480331836) (w 0x273402a815f06be 0x13743924c4581ee 0x137439d4c478ee2 0x116c4a44c499142))) (q (q (w 0x13fc3aa4c4b838e 0x5545e34c4d903a 0x314623b8bae989f 0x28b25e3c15f178d) (w 0x87c1944c5382be 0x315e49581e498ab 0x316638b807310e1 0x1aa34cc6990fb9)) (q (w 0x1f7604a809d0856 0xa8a62dc37906c1 0x88c1524c5d842a 0x318662e8c0e98bf) (w 0x15fa5ccc2671731 0xbc0904c6384ce 0x30be6178b3e98cb 0x319e2628af5021d))))))) (q (q (q (q (q (w 0x792634c2230545 0x1e0412d826518c2 0x2f6c1c24c618542 0x31b601782a298d7) (w 0x15e2637ca4b06c1 0x1462638c57b00b2 0x154c2c84c738896 0x149a63bc2b118eb)) (q (w 0x193c21a4c798b46 0x172c3c3464f8962 0xa9c48f4c7b8f2a 0x93c1fa856698fb) (w 0xfd41f5892e98ff 0x10142c28b389903 0x2bbc2e9877a9907 0x1e1c33e840b0afe))) (q (q (w 0x148c24b878108ea 0x9742b3879888eb 0x92c1514aef83f2 0x2ba2642c2170a96) (w 0xf0c64183b108ea 0x148c3c6878107a2 0x1dec2e9878688eb 0x116c26889d695d3)) (q (w 0x1c1c3be87890396 0x103c20f84250132 0x1e14588824b0f26 0xf4c1e5802d181e) (w 0x2ba416b88f304c2 0x1e0c1d985230f02 0x1641fe879708ea 0xf5400484789907)))) (q (q (q (w 0xf4c23b867c990f 0x321c1d385829913 0x320c2d784971912 0x148c3c0857500b2) (w 0x2645fd458388ea 0x12fc2ea85a897f7 0x15ec23a83a9078e 0x12fe291858317ea)) (q (w 0x103c0038b4107a9 0x160c5fa84bf0762 0x11d4291878d0f02 0x27f42918b40897f) (w 0x12fc59c878d0f02 0x112422284e88b07 0x269c4fa86ef0b1e 0x1c9c26b84b10d36))) (q (q (w 0x93c2328499026e 0x16dc3c985670b52 0xc44fe847f1706 0x2c441ea8551005a) (w 0x1e343c085830f0a 0x148c2cb878b0efe 0x1e5c23a87830766 0xf5625f8b390b02)) (q (w 0x8fc6078b470f31 0x9a4028877717f6 0x15fc59c828b0f06 0xfbc1f683e9097e) (w 0x148c1ea8b5508ea 0xfa626b87cc80a3 0x23c405c81370e4e 0x2d8417085af08ca))))) (q (q (q (q (w 0x90410d82170ef2 0xa2c3c085b9181e 0x16c4291857f1672 0x1e14028867d158a) (w 0xf1c1e583ef16aa 0x12fc1ea83a907d6 0x303a028c5230f2e 0x9a41318bbf168e)) (q (w 0x148c2a78245000e 0x9b205cc051125e 0x31416b867d0446 0x159a131c5a90b56) (w 0x16e413143cb874e 0x144291854f03fe 0x116c3c440b98172 0xa6449f86d90b2a))) (q (q (w 0xfe404c87070566 0x1ddc3c9856707e6 0x303c142828904ba 0x81c2a882550172) (w 0x24bc291854f048a 0xb5c57440b980a2 0x161c60785b90b56 0x144497854f048a)) (q (w 0x14629180b90af6 0x2e640784d70e59 0x1cf2131c3f30acd 0x22ba144c4d109ae) (w 0xf56144874909a6 0xfb644184dd0e71 0x1f5a222c4dd0e4d 0x2242224c1011832)))) (w 0x25fa23ac3d507da 0x134c45644bf938a 0x5838e8e 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(27,12215115830),(34,7822338328240803946633),(40,1094503917570736158),(46,134706483552362),(85,3813882065134267505692918882532686877061300258),(90,8117414157133615882380),(92,819738701038542902),(105,1040450275608043655),(142,1425454),(144,129205167055014),(145,1058448729051619463),(150,927841582420713503),(178,102265185861787),(179,3383607),(185,11142297321521979711530),(206,716157013416132753),(207,720663362091008139),(219,86871082795041),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,36574286196931021798768688),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(258,107214464712872),(262,10846928735012546469894),(263,10847144907794660253702),(264,10847144912192706764806),(275,819750800968704134),(276,1035927981531660455),(277,1035923583082487942),(278,1035927981128999046),(279,1035927981531652230),(283,13577348635934461657136),(286,1058448728715903115),(300,10994736881380184383498),(305,15638077608),(310,837765199746654346),(311,1053937981860438154),(312,1053944578930204810),(313,1053944579064422538),(314,1523819),(318,29319845686869884500394006),(319,8412692695292820635842),(324,83571004612695),(353,11879694480),(354,3023159),(359,11289920815357093109778),(369,837769598330101906),(370,1089971177462849682),(371,8929061901822569136274),(377,931000429492393648415188647990),(383,8966135548799832473746),(395,12416606375),(419,12416630936),(420,11806208971939372072977),(464,14499591248083033849922),(474,828762947153215635),(478,247614002861602096447494873094),(479,12027736546106405347334),(485,15638044840),(490,10201276503),(491,1035941177416278150),(492,114363102470279),(500,4464634531228745654297),(502,963853891261898838),(509,65289669010057027776749704),(512,123616354638624696635285538),(513,827043686533867342118183862342),(516,133605830910133),(518,128656686547147),(519,113263389532298),(520,128656552321162),(522,13245271208861257801798),(535,995408229403074696),(536,87971601784967),(541,968388282987135111),(546,5829855740962542395422),(548,824250002012627091),(558,2028478670243140771177216585777168),(563,118211594469399),(567,12470512453668838203410),(569,118211795427475),(570,14362542169),(572,117661972979858),(573,133055135768722),(574,133055269986450),(587,133605831123122),(607,6752183951195412414550),(627,14564376728),(628,62476170255734852596722090179832643650),(643,247616118703174372530829410332),(648,846779545692643467),(655,194620672491619),(656,194621209395299),(658,68613698442100704057581703),(659,16242229475),(660,133056612294850),(671,886463599420017561080559157320),(682,29319845722928921377816598),(683,1094477526137757846),(687,2271889873848535090615370251567138),(688,13282196222757367775272),(690,128108541436054),(691,15638003880),(693,36573585126059736060657689),(694,1540347076943732806),(696,1058449279075721355),(705,1089954680358510679),(709,130307833036972),(729,13872496542212319518776),(730,1675403390463148084),(733,134706416484532),(734,1020099166546597742856454406176),(739,15839617219),(752,73450951463264434129584322),(755,14351864145614343323654),(756,1035945575932575878),(757,14499438098204019736582),(758,11806425149669892284448),(759,14647012050793696149510),(760,13893156945),(761,14315123789751604543522),(762,2312442300355490579888528234397714),(763,14942159955973048975366),(764,100616052662425),(765,15089733908562725388294),(766,15089887040847405711394),(767,13577735992232330985520),(768,279805884750272098667825020966),(769,3023169),(770,3514655),(771,3547439),(772,1860017436120989718),(773,927841585306673206),(774,3350793),(776,3481873),(777,85769423954013),(779,3318037),(781,3449113),(782,3514649),(783,3547417),(785,3416349),(786,8670739917045080899614),(789,12214599737),(790,106691061284777037918363670),(791,14499591230488700059682),(792,14794739135668052885538),(793,1094478076094898346),(794,3187043),(795,3187015),(796,102816082608267),(797,3186983),(800,3186987),(802,3350827),(803,917563),(805,3481903),(807,26599578134329822517215302),(808,3186995),(810,11326598117525976858630),(811,3350835),(812,2892087),(813,3449143),(816,3547447),(817,1094478076094701715),(819,80273610948675),(825,3547457),(826,7674768884197953249416),(827,282282369181081207639739269186),(828,3318087),(829,14942313105852063088706),(830,711649014735487006),(831,15052993570294320398402),(832,1035908187906162790),(833,279794095952418218034696757270),(834,1089951383434608754),(836,6775144348107096136484854834585618),(837,118211593429015),(839,3481935),(840,3514703),(841,2028466291749516060052333485178886),(843,7933054830278254051511),(844,284755528881373903497283764246),(846,3514711),(849,3383643),(851,129205166907531),(852,80273610948720),(854,68916594069877302637379729),(857,100949475365906288218857546),(858,702641815480746012),(860,80273610948728),(863,1053958323832209555),(864,96718234826095207838384153),(865,1589832797848731696),(868,100616052662407),(870,13318999609771288756258),(871,1094478076094898315),(872,786491),(873,1094477526137757862),(874,1040450275608092807),(875,15705358563),(878,1040456873416392902),(879,16443400371),(884,1819518578539003956),(886,4316799350066922192914),(888,972895730300870791),(889,8929287106547042967691),(893,122408203798455938494070850),(894,1094493471136465043),(895,1035923583082487945),(896,87421711761553),(900,8966090515553747280019),(916,684627416971264024),(917,73449401725068866288173190),(922,1695939),(935,68915929865480813025755282),(954,1053937981860438171),(972,8560329705972183711912),(973,116560246309013),(975,819735405792378934),(977,837749804301860922),(979,80273610948672),(981,1035943925054292115),(982,56826413405905891104096402),(984,927821796849270862),(986,963869287847886934),(988,80273610948698),(990,80273610948704),(992,8633918497494601515146),(994,1040456872678252694),(996,1445717610041311280),(1000,86441553801710807428620317),(1002,34155991763778151360233489),(1003,824246703410593939),(1005,1589806406348177440),(1006,53199082463666751790989448),(1010,34156139337730741036646417),(1011,15704965174),(1012,8966176092744169619654),(1013,14564376781),(1042,1917114),(1068,846779546229530781),(1131,1026942225639678146),(1132,1040440377856114857),(1133,95667176218673),(1134,932353985255563403),(1135,12322934001327489499206),(1136,103366643826715),(1137,196819561537571),(1138,14462706746241732370438),(1139,79169199546399),(1140,69521204589670402503540930),(1141,106393368057717874364260432),(1142,13893189833),(1143,1044962120431952007),(1144,950366185211486346),(1145,8965991420966902775942),(1146,3383655),(1147,29319698112917294823981078),(1148,1035914785378320431),(1149,1103484725191131290),(1150,36574286156398625823326246),(1151,1445712661903589414),(1152,126451421356128),(1153,3383583),(1154,2629919),(1155,1445673074652561430),(1156,1026940026280878283),(1157,2941231),(1158,1616818657659535398),(1159,932354531118497878),(1160,126454038577241),(1161,69518842983037269615321177),(1162,2629935),(1163,19647258394216945615585302),(1164,129206509478033),(1165,10201464921),(1166,3547423),(1167,1950094376537817120),(1168,3449209),(1169,3088705),(1170,1445722008624889912),(1171,36573843362457421347078166),(1172,109413756493959),(1173,118208171556999),(1174,837722313356206107),(1175,1094503917638443206),(1176,119311240405144),(1177,15532703509397612847192),(1178,118209782210714),(1179,11437526296992653131814),(1180,36573843362462369485094944),(1181,8412692696941886718105),(1182,118211527385238),(1183,3383599),(1184,3023207),(1185,118211393175687),(1186,851282596369686674),(1187,1697910392007360544),(1188,299615645461932312132019552281),(1189,36574286124865180886564896),(1190,10738720915),(1191,12986944725439260139551),(1192,1523832),(1193,13872496542763753201752),(1194,36573843430029008950460454),(1195,36574286196931022469922886),(1196,1523824),(1197,8929070911221921120426),(1198,1697919189174255664),(1199,15436562534),(1200,1035907085978312785),(1201,2028448957264014187371642338213922),(1202,36574175493949131160223792),(1203,3481959),(1204,134702725243050),(1205,1044962122311065775),(1206,103914385440826),(1207,8412670175645416308881),(1208,102816283861146),(1209,1094475876802961555),(1210,118208238706841),(1211,5903674260600472125494),(1212,113813212455110),(1213,129207783759947),(1214,73450766883216111613165715),(1215,963850593868234838),(1216,269902968788159846498022473772),(1217,269902968788123804504984715298),(1218,55314591967526261657600136),(1219,3514721),(1220,2892097),(1221,1445708812874547232),(1222,842273746773524627),(1223,240188176272891670371462545434),(1224,707150362641645626),(1225,1040449725382910154),(1226,1396217593001721878),(1227,36574286084320138514333728),(1228,2629943),(1229,19647073926779507122053142),(1230,2810167),(1231,1292563883072208918),(1232,3449175),(1233,26599578134303431016529942),(1234,26599578080260235488083990),(1235,3383639),(1236,3088727),(1237,2547999),(1238,117659958689849),(1239,1040432131183337622),(1240,117659958714422),(1241,2892119),(1242,102815075917963),(1243,14315123807345938333762),(1244,842274847426207917),(1245,720663361889706131),(1246,133606032556210),(1247,16309330098),(1248,103366643826827),(1249,29319845722916825407553568),(1250,7932924192900087103622),(1251,842260551895662682),(1252,1058448728581857446),(1253,102815008735371),(1254,14430003350),(1255,1062978718233223343),(1256,1094504467595583658),(1257,127005875372207),(1258,3383631),(1259,29319698112943136233275424),(1260,1094503917571162290),(1261,118211460325577),(1262,2941271),(1263,1035945575462789254),(1264,1040450275608510671),(1265,1044962120432017583),(1266,127005875364010),(1267,15503745190),(1268,13208413754460270542886),(1269,1094493471136735379),(1270,100616656593031),(1271,102816149790859),(1272,842274297670213779),(1273,119310904770704),(1274,3481969),(1275,123615100291544634567647238),(1276,87971601817739),(1277,936862532685258891),(1278,8744815162209313816770),(1279,127007553347719),(1280,6494024117452704669832),(1281,118211460325511),(1282,968361341596418201),(1283,12416630957),(1284,1035877396009836583),(1285,1035927975893524519),(1286,103366643761203),(1287,103366642786347),(1288,1544801199621603384),(1289,102816753819802),(1290,102816149790893),(1291,2028448957264014187361744988487686),(1292,2028404384168011861222355525255174),(1293,1693481561117065272),(1294,13872496542762679066649),(1295,1855518784631472160),(1296,114363102060679),(1297,1441255788969918496),(1298,83567246254135),(1299,87421443252359),(1300,914333540640047243),(1301,13872496542762075086873),(1302,118208171557011),(1303,10671570967),(1304,13208332681418425950255),(1305,31435871654542306642804758),(1306,129207784136843),(1307,129207783759915),(1308,11806461178466844147744),(1309,13872496541113814548536),(1310,109413219557511),(1311,129205167063215),(1312,1661864000386105376),(1313,711635265403674654),(1314,13086695479),(1315,1445686270402904086),(1316,19647258430258388293386262),(1317,103915594293418),(1318,12685009069),(1319,11745444009),(1320,1099011914909311159),(1321,842261101919912026),(1322,113647550331341190040584248),(1323,95667175825457),(1324,79169199677487),(1325,3023191),(1326,35188197744665),(1327,972895730905194646),(1328,79170139324463),(1329,3449191),(1330,127008023109834),(1331,118211594215559),(1332,8412710712439907877058),(1333,8412710711340798976150),(1334,96768768565387),(1335,972895728220422279),(1336,99517681959056),(1337,113253993013265),(1338,968389382498336903),(1339,101716906582168),(1340,8412710709141372993730),(1341,13872496542762007986201),(1342,114363102093451),(1343,1693488158186733624),(1344,129204361674891),(1345,65288783422205408773849233),(1346,1035929630799093894),(1347,69519986937908557633470598),(1348,8486326530506415587462),(1349,134156727500899),(1350,1094477526070509718),(1351,100617260679225),(1352,100617259786279),(1353,1094477526070542490),(1354,12987016787981636993041),(1355,113812742299787),(1356,1058470720626352294),(1357,68916704736828746720551047),(1358,12986944727638752886809),(1359,1400655221998616608),(1360,19647110851799450076315670),(1361,819734300642893855),(1362,819750799357165599),(1363,1022417731398590602),(1364,1292586425544015904),(1365,29319845722898681519357974),(1366,10551929440923711389721),(1367,1094498968359362743),(1368,127007620407462),(1369,121509995208909),(1370,1544788004408262688),(1371,29319698144468883111936022),(1372,122407096840658888262115334),(1373,1040449725517127830),(1374,1094490172064940138),(1375,972895730904776839),(1376,129207784562893),(1377,87421443293329),(1379,102815075917981),(1380,102815008792721),(1381,1094477525197996179),(1382,118208171548817),(1383,1040432681274515591),(1384,1292563883072307222),(1385,13577312604388730871887),(1386,26599578080272879938953242),(1387,8966176068551893532811),(1388,12986944725439193096224),(1389,1035925232752582790),(1390,500915750973232424705161973518060919259202),(1391,819754099772031030),(1392,1040450275608019079),(1393,13097485548602093813766),(1394,515044718053547157649987027080),(1395,129206576603275),(1396,12483543070),(1397,118208238706823),(1398,1445722007819452472),(1399,71032915316044996990574763),(1400,10671570977),(1401,299615645461891771489036132384),(1402,118761685926023),(1403,13577312604388260962352),(1404,8486331036855090659496),(1405,1089975025887764626),(1406,10551929453568162258970),(1407,289712427268365160154757873716),(1408,13208413754460270772294),(1409,1661881594719895584),(1410,1044962122311065769),(1411,8966176069101918019757),(1412,129206576603341),(1413,73146911988722182323912850),(1414,11437373169657520209951),(1415,73450361081876885873598617),(1417,34156139369260888915304480),(1418,134156727500883),(1419,134156726853683),(1420,12987052816778589241376),(1421,10551785325735635533849),(1422,26599578134303431016529945),(1423,1040449725516734599),(1424,12483739702),(1425,1040432681274720391),(1426,1445708812874612768),(1427,972895730502123655),(1428,12618009843415447429145),(1429,10738720791),(1430,34155991687204313848217632),(1431,29319845722916825340444701),(1432,127008760471591),(1433,1026942224498704541),(1434,11806353092076122865689),(1435,824258249557745814),(1436,1094504467595583690),(1437,1040450275608436886),(1438,1094503917571096746),(1439,1094478076094660755),(1440,133605831139541),(1441,972895730301067417),(1442,133605830860978),(1443,133605830877365),(1444,134706416484531),(1445,1094478076094898330),(1446,851283146058317978),(1447,102816485294234),(1448,1040455772226904199),(1449,6494033124652764766344),(1450,127008761258150),(1451,133605831188690),(1452,73450729886136926427529384),(1453,282282369181081190045405478946),(1454,125908511481958),(1455,71032804572534009650282690),(1456,8670987639222433071242),(1457,8117409653533988520083),(1458,133605831155925),(1459,13892198471),(1460,121509726724252),(1461,123616834470152191827386402),(1462,1044962121035997319),(1463,8412710712439840768194),(1464,299610809205174961963494801433),(1465,133055471313042),(1466,1040450275608486035),(1467,1040449725315375251),(1468,927841582420582417),(1469,1040456873416532166),(1470,8744783628215627874498),(1471,1058449279075868826),(1472,1090000317876617386),(1473,1094503917571219669),(1474,819690870134980633),(1475,87421510426771),(1476,1058448728716075162),(1477,119311374639250),(1478,1035927981598785670),(1479,8671005642625087791238),(1480,12654903332112488210463),(1481,1044962122311000233),(1482,128656753606794),(1483,8670987641422597144714),(1484,8670987641421523443850),(1485,1040428282691272873),(1486,103366643761299),(1487,1819518578539003955),(1488,11745443879),(1489,8412692696942356586690),(1490,7969961822627082592394),(1491,571996609764109550677930729494),(1492,7932816107058786025568),(1493,873796744135131270),(1494,1026938926433222791),(1495,8486470663288824971398),(1496,1896081971361939512),(1497,11745443889),(1498,11806704430571753766944),(1499,1040432681274695830),(1500,873794544776331398),(1501,1026938926433296519),(1502,968361341193633882),(1503,8523413684433464967302),(1504,684600475714592801),(1505,968391031765778567),(1506,52780920610863),(1507,968376734960574611),(1508,48060409819999336426815512),(1509,1040455773166624934),(1510,69823878766432928203858114),(1511,69823804979453883109982342),(1512,129206508937297),(1513,11031603344631304355874),(1514,1950085030084952102),(1515,1445681871819456550),(1516,118211393167510),(1517,1445686270402904102),(1518,79171280298031),(1519,7896030709700805869654),(1520,1040455769877831815),(1521,963870386017198219),(1522,7158165463547197513866),(1523,1035927976296177703),(1524,1099011911687790739),(1525,1360178899908419626),(1526,100615985512601),(1527,716156463526002778),(1528,103366643572779),(1529,6899906538517589876886),(1530,129207784546474),(1531,79172354039855),(1532,113259362254895),(1534,113260302041135),(1535,13577312602188029493265),(1536,86867861692463),(1537,12617969311018801094687),(1538,113260301385775),(1539,8929034874177625145458),(1540,8412553066109837049914),(1541,846779545692659851),(1542,133055739748498),(1543,810742502202261534),(1544,98967590600768),(1545,6899893027719043416128),(1546,824256600088977543),(1547,102815008759955),(1549,977382834636529814),(1550,36574286124867380446691360),(1551,842260551895662656),(1552,102816082665626),(1553,8523328098446211088519),(1554,69823804974949734867583110),(1555,1094503917571063974),(1556,1035945567341568064),(1557,1094503917638443174),(1558,102816753819818),(1559,9003105586046356045971),(1560,101716571013289),(1561,842271548085887126),(1562,1860043827621675046),(1563,8929066404873380405418),(1564,121510397894802),(1565,129207784284330),(1566,129207784300717),(1567,113256207884305),(1568,716157561896435770),(1569,100617126535303),(1570,532370741000900062143799582873),(1571,702645111263797276),(1572,83569394008153),(1573,36574175471427282584936465),(1574,837755298839748666),(1575,968361891486474387),(1576,73450730012249808406995078),(1577,118210050646163),(1578,824256600088952967),(1579,64986920911189875237208202),(1580,113259362074671),(1581,102816485359786),(1582,96768768680071),(1583,127005338452103),(1584,56523923687580201645129758),(1585,1058470170803527855),(1586,1058448728514551943),(1587,65289927304997658451706002),(1588,127005405601927),(1589,19647258430258388293517350),(1590,96768768532615),(1591,842270998598623402),(1592,129758144512139),(1593,12987016787981905813536),(1594,13577348635934797389872),(1595,111225640025577860217970735),(1596,134705611301043),(1597,16241639454),(1598,1950155949793017888),(1599,15638143161),(1600,1094503917571219657),(1602,127008761045161)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576111,get4 s2576111 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576111 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1dde01f80fd0271 0x1e523c5c2690541 0x914151405180a2 0x57c25f42458496) (w 0x1f36085893502c2 0x2b161d3841111d9 0x1ec2588c1ab1635 0x2eaa58dc1e30e6a)) (q (w 0x2fee1b1836504ca 0x239c38381cb0f11 0x3066029806a91cf 0x204552845f0ff5) (w 0x2de4385445f8fa6 0x127c06784ea8fa7 0x14a61ce8528954b 0x3032478c39b11e1))) (q (q (w 0x42c5ef4b798186 0x6de47381b697bf 0x2dba144c28907d9 0x543a743ed8732) (w 0x239e2ce8b9e8e9f 0x1bca5b7c10d18a9 0x138458746f38a66 0x2a6e0068a9a961f)) (q (w 0x45a5cfc39b1745 0x103a089c1130012 0x45e2bc857b00b2 0x2c3a3a7c2050e9d) (w 0xb846174b0f8a12 0x15ae0e4856a9747 0x162a292c00d0a49 0x20846044c0d8516)))) (q (q (q (w 0x150e1dc85429813 0x103a617c2070545 0x14dc08b4c55883e 0x321e0aa87d69907) (w 0x2b165ca8ac513bd 0x159a644c1bd0ead 0x1f5a645c54b16aa 0x682646c101076a)) (q (w 0x1641364c8f81ee 0x1582648c57b0af2 0xedc34946cd8d9a 0x2f9410f81e28d27) (w 0x1c6422788729927 0x2a2e5458540889f 0x3256463855311a9 0x325e00880151771))) (q (q (w 0x2c00880150d71 0x30942a74c999182 0xed608083b4984b 0x326e003840b0bd1) (w 0x58a64ec9470b89 0x2ec1b14c9f8176 0x328e07f83229943 0x7a25d8c5b11761)) (q (w 0x14cc0058011002a 0x329e168874e994b 0x44654c01503c5 0x18c43324cab840a) (w 0xd9402b81628ccb 0x2e43fe4cad973a 0x32be2a985c08173 0x32c60a0813f0bf5))))) (q (q (q (q (w 0xa92659c5270af5 0x27942934cb58426 0x32e615f8ca6996f 0x2be265dc0bb06cd) (w 0xc8a591cca71646 0x32f616e86d3005e 0xbc10c8ca70645 0x330613289e4997f)) (q (w 0x330e36b83d30a99 0x322a662c5810b21 0x84c1514cc78496 0x332e08283229993) (w 0xc8c193821b194d 0x2ae1dc80aa999b 0xce426b80df124d 0x30b46188ca4999f))) (q (q (w 0x334e1bc836299a3 0xec247dc8fb14a1 0x4245e449db93b6 0x543944bc98952) (w 0x1cfc005873f0022 0x4400580188e7f 0x2e7266ac8b5002a 0x2c0f24cd784b6)) (q (w 0x2c3d84cd9802a 0x336e43a80150022 0x337643b820b0ff5 0x1502485c90b0a81) (w 0x50c3b0490d921a 0x337e039870c8287 0x2bd20a1c1510285 0x1ce253cc00d14f2)))) (q (q (q (w 0x28ca670c0eb01b6 0x3642624a338416 0x1ef427f87b899c7 0x2c3de4ce58d6a) (w 0x1d2a673c011002a 0x1ff20a3c14702a2 0x3386670872d01ba 0x1452674c0db0e81)) (q (w 0x22946734ceb89ba 0x54005868099cf 0x301a458c8b10022 0x1bc3bd4c07802a) (w 0x1bc3c34ced8e1a 0x203c10588c899df 0x33be677871699e3 0x2bc2418417142d))) (q (q (w 0x145c28d802707ba 0x206426884b7096a 0x120e409881f0f42 0x31da679c0eb0625) (w 0x1f8a520c2b11482 0x1e240d68a41149e 0x5843b1862b19ce 0xd942b8863305ae)) (q (w 0x16042ee858706c2 0x9ac41b88ab0afa 0x172c45788a9115a 0x1b4440e88930b9e) (w 0x308411f8ce699eb 0xd9417d82a1054a 0x82c6354cf786ce 0x33e641b88010c56)))))) (q (q (q (q (q (w 0x149c2e48c711151 0xac467c4cfb915a 0x33ec16e88ab19f3 0x33dc3f185dd106e) (w 0xd941b383690592 0x14ec67a805700b2 0x20da67ac6d1103a 0x33dc3f14cf999f2)) (q (w 0xb241ad835919f2 0x1b4440e83691156 0x33e61338a4e99ef 0xac410588ff0709) (w 0x147436b8cf90fc6 0x20dc29d8cf70b56 0x200445788ab0aa6 0x339c2ec83690c56))) (q (q (w 0x1b4440e837906fa 0x82c5eb838491ff 0x95413387e30562 0x149c2e488a90af6) (w 0xda42ee88ff115a 0x20dc368881d0a76 0x23fe31588011156 0x298c2e085990a81)) (q (w 0x28dc2c84cf79242 0x33dc32486db0532 0x22b429385c91152 0xac445785530a76) (w 0x22a251bc8ab106e 0x16042b7851d0af6 0x27d44b385910a82 0xd84164830f0cba)))) (q (q (q (w 0x154c368881d04aa 0xac447f862b115e 0x200410588ab106e 0x259e2d88b168adf) (w 0x298c2e089370a82 0x192458bc9210cb6 0x82c51b856f0532 0x22ac2a988370562)) (q (w 0x15be3158801115e 0x24dc2a089671159 0x196c5318cf70b82 0x22ac2a988371242) (w 0x259e3158801115e 0x22a467dc5cf1125 0x15ec1538cc499fb 0x207467e82670542))) (q (q (w 0x22bc45585530da2 0x259c36d856f0fc6 0x1984164893692cf 0x150413386c706c2) (w 0x14ec4b3851d0dae 0x154c41b86d1103a 0x23fc40088af1156 0x33f247fc56f0fc6)) (q (w 0x1f8c47f82070242 0x15be368881d0ade 0xca4191824119cd 0x2e7405d837906fa) (w 0x33ec45482671712 0x91c67348ff85b6 0xa8c2048cbd04b6 0x1b5c2e488ad054a))))) (q (q (q (q (w 0x1ef410f81231152 0x6c4579412391fe 0x1cf423a833f11ff 0x2f9408680fb0f12) (w 0x1f8c41b8855064e 0x22bc455856f0246 0x14ec368881d19ea 0x23fe23a88fe92cf)) (q (w 0x41c07d87890e7a 0x172c4494cc5821a 0xcac6628a8d115a 0x33d409187e312ce) (w 0x22bc41b88ab0a76 0x259e368881d0ade 0x294261dc2611875 0xa6436b86491762))) (q (q (w 0xdf4319825504c2 0x95428e890c9763 0x2ec46738c2d168a 0xac451b82dd16b2) (w 0x22bc2a981230fc6 0x14ec368881d19ea 0x86410388ab106e 0x22a2486c56f12ce)) (q (w 0x22b429385c91876 0x24341958cbd197e 0x207429d88a512ce 0x1cf2486c56f0da2) (w 0x259e195833f13e2 0x40457981b10f11 0x332c191873d08ea 0x22ac09187e313e2)))) (q (q (q (w 0x1ef44b382db0a76 0x20dc2b78cf5121a 0x28de368881d115e 0x40408288ff0f11) (w 0x2a144c680f10e7a 0x24343de8967146e 0x22ac2b781230fc6 0x207429d88af106e)) (q (w 0x21ca091ccf50da2 0xac41c4456f97ba 0x23fe07a81a68fc7 0x243619981b1070d) (w 0xc524b3ccbf064d 0x2fa419142cb8596 0x2eac5f44a3785be 0x3cc07e81e496b3))) (q (q (w 0x2f7632b86ea9763 0x236e52c88db1081 0xb0252cc2470581 0x26e04d80970492) (w 0x18ca124c2dd0b59 0x1b025f4ca510ae6 0x29da662c333148e 0x8c44b14a7783fe)) (q (w 0x224423a8b7099eb 0x20ca5b8c7391106 0x1e1267dc88d18ee 0x6a40dc8cff8bf2) (w 0x340e51f88189a03 0xb3c0b380a90625 0x31ae1c28c6b0cd2 0x248e2e289230709))))))) (q (q (q (q (q (q (w 0x6a40dc8cff0e71 0x1664228867699ff 0x24844fa85c10b2a 0x13641c2866d0cde) (w 0x173440c467789b6 0x15ec35d82670a42 0x164422885810cf6 0x212c33789f50b2a)) (q (w 0x3416445851d110a 0x10c4683c15712fd 0x1e143af8977191a 0xe240d481b90386) (w 0xcd44d68d051a13 0x136c23a86770656 0x220c442884b09b2 0x342e44688910aa6))) (q (q (w 0x16a451b847f08f1 0x1154228888f09d2 0x254c2ca85b10b32 0x19b4337892113ea) (w 0x154c28e88851096 0x254e4418891111a 0x26b419f87391a12 0x342c491832b066a)) (q (w 0x220c448888d0aa6 0x253468381a29a13 0x70c3c2875f0862 0x2d6a685c1a90372) (w 0x25fa5adc5cd06da 0x161c02b8ca713da 0x15fc2bd836106ca 0x2d6c40c826713e2)))) (q (q (q (w 0xcac19e89ad0676 0x11d46828d0b0716 0x221c44284d909b6 0x220c445851d0f66) (w 0x22442a98d0906d2 0x254c4d64d05911a 0x19b449085c50656 0x254e448888d0aa6)) (q (w 0x342e0e48d0b0e71 0xa841b085871971 0x2d6c40c82670af6 0x1c5419e89ad0676) (w 0x254c68587d50716 0x220c68483691a0a 0x14743d98887110a 0x224444685531116))) (q (q (w 0x19de33b89229973 0x1484491c5cb1101 0x1654228867b0d76 0x13642a988851096) (w 0x19bc4a989f509b6 0x1ce4680838912a7 0x220c33b89ad067e 0x22342a988851096)) (q (w 0x25742e04d059122 0x22344a9889092bb 0x7c57149539106 0xc4c290804b0152) (w 0x198467b8299126e 0x82c37186db0c0e 0x31c44a6897e803f 0x1ff400f8c770b02))))) (q (q (q (q (w 0x1e1438a8d01144e 0x7240dc81cb0e72 0x220c4a9838b0352 0x222c28e87b31096) (w 0x1f7c448888d0aa6 0x27b4591401f9972 0x31c4130895392fe 0x2b8e4f888870af6)) (q (w 0x2944491c923111d 0x20645718b238baa 0xcfc19d873916b6 0x7c195833d135a) (w 0x1ecc4428cb91a0a 0x7e44588910a3a 0x19ec2288add0a31 0x136c2cc85210d76))) (q (q (w 0x261c2e285c109b2 0x19bc338892113ea 0xdac2a983870cda 0x148435e85fd0676) (w 0x342c51f88190b9a 0xad415c87df1106 0x212c00f82a70562 0x222c44887b3110a)) (q (w 0x12c12c401f911a 0x7e00f88328b33 0x2d6e1c585130b89 0x1d7a5b5cb6b0dd5) (w 0x6e40e18785158e 0x33de1c58cb98352 0x2abc2ec89c111e1 0x1b4c52882dd0aae)))) (q (q (q (w 0x33da680c32b135a 0x2202301c5910c06 0x7e00f8d058b9e 0x11e22ccc5990531) (w 0x72467f4d098f56 0x2b6626d8ad899ff 0x25da686c58118e1 0x289c3fe8c871a0e)) (q (w 0x25de38a87850ebe 0x274c4b58221198d 0xa64010821092d7 0x56c16a8362998f) (w 0x341e2e9888085ab 0x25dc39c4d0f9032 0x24dc103812092ef 0x19a41b081670592))) (q (q (w 0x26b42bd838b0bba 0x14744b582670ffa 0x32e4448801f1112 0x17545f44d119106) (w 0x31ac2bd87fd0bba 0x172c0f78255111e 0x81c44085990532 0x212c33b85510a96)) (q (w 0x220c444851d110a 0x195c322834d1122 0x24fc00f851f0d7a 0x343c4458d110fbe) (w 0x8c46454657911a 0x19142cc85fd040e 0xbd450d854a8cef 0x19142cc8677040e)))))) (q (q (q (q (q (w 0x180c59882988c8b 0x195c322828104ee 0x22141c5866d1242 0x2244444851d0f66) (w 0x1af44418cb9069a 0x34443ef801f0a3e 0x24fc4468d0f1116 0x191468089228c8b)) (q (w 0x25fa322cd0f0a3a 0x2b9c4f883b116a2 0x21bc39c847f1582 0xcac4d6833f0cf6) (w 0x110c22884550896 0x191433485bd19ee 0x213444388851096 0x224444688890a3a))) (q (q (w 0x222c4418d0f1972 0x7e00f851f0d76 0xa9c1588a3f0fbd 0x343c446888b003e) (w 0x7244bb401f9a0a 0x6a40e581b90386 0x152c1228c8a8a3f 0xcdc19785fc848b)) (q (w 0x2eac68685908c8b 0xc9c19080310aa2 0x322c127854f0a96 0x7c41946578a96) (w 0x19de1328c6e803f 0x16042bd82671a1d 0x4841b6848292ef 0x25fc3178199008e)))) (q (q (q (w 0x3dc07d863d0f0a 0x1ce410680bd01b2 0x9c1038321064e 0xbc4195833f067a) (w 0xe241c58b010a82 0x24744d388f5130e 0x1b8c36c86e10ce6 0x1ecc44289770b22)) (q (w 0x154c1868295003e 0x22244418d0b1122 0x16c4492404792d6 0x223c6808a5119ee) (w 0x222c2e885c91032 0x22242a98883008e 0x11e419889112d6 0x223a106c9771115))) (q (q (w 0x220416485cb092e 0x81c1e1830f0762 0x21bc2a585491582 0x15442a9844b1112) (w 0x222c10685910b26 0x19a40b3884d110e 0x342c1c5866f13ea 0x22444d68d051106)) (q (w 0x11e41980470ffa 0xcac19f8ae30e71 0x120e0ad8362841b 0x294455785b71a11) (w 0x172c103888f0cae 0x15ec12a88810532 0x341c40c893f109a 0x206459186578fbe))))) (q (q (q (q (w 0xe2433789f51a0e 0x25de441830d0a3e 0x81c1058c8b1111 0x954136829903f2) (w 0x286e3ef857b18e2 0x3143cc81fb05c5 0x16ac2d488890aa2 0x16042ea8cfb0b22)) (q (w 0x20642e6888f1436 0x286e3fe88910fbe 0x116c5608ae50e29 0x165443784750886) (w 0xecc2a888df0b8a 0x153c2a5824b04a2 0x81c10588891916 0x95413083fd0532))) (q (q (w 0x220c2bd8c710af2 0x2b964ea893f1122 0x2b9c14c8bf112fd 0x21bc103821d1663) (w 0x110c22587990a96 0x16442c988890aa2 0x2b942c085dd19f6 0x19bc49089f51436)) (q (w 0x1ff44d683850cda 0x2244441883312ee 0x25de02387df127e 0x1b8c339820d19ed) (w 0x2c8c44888830cae 0xec2106cd071032 0x81c598465796aa 0x15242a5886f0066)))) (q (q (q (w 0x154444484430896 0x16043018a410b26 0x19bc49089f515ca 0x343c65c8cf70cda) (w 0xda410687fd135a 0x1f7c419893f12ee 0x8364488883008e 0x2b8c4f8858712a5)) (q (w 0x21bc39c8ae71a1e 0x110c225832b067e 0xc3428f85bd0716 0x19a44488883110e) (w 0x8fc121809c8c07 0x110c2a589538f32 0x16442c988890aa2 0x25de44887df19f6))) (q (q (w 0x31c44bf81551375 0x1ce451389770b02 0x72438a87850ebe 0x6a40e581b90386) (w 0x1b6430189ad0bda 0x1f7c419820d0cd2 0x11e4458883008e 0x8362f9863b198d)) (q (w 0x22242a9820b0a81 0x11e68280468c07 0x1b4a38ac2210241 0x15041be820719a2) (w 0x222429385530c66 0x341c40c82670e2a 0x222c47a801f1122 0x132c4a747158fbe)))))))) (q (q (q (q (q (q (q (w 0x114422583bc92ef 0x1654013848909b6 0x2c042a085c10b8a 0x248c29188890aa6) (w 0x19b4337892113ea 0x22444d68d0b0716 0x7c44287151106 0x222c47a80471066)) (q (w 0xef62918602804f 0x7a4008837d1381 0x3ec07883410686 0x1b4c1958af308ea) (w 0x341c40c82dd151a 0x22242a98541040e 0xc3428f89230a46 0x222c47a801f110e))) (q (q (w 0x248a28fc8911106 0x224428f87fd077a 0x11c419801f004e 0x7a200fc88b11ea) (w 0x27042ab8cbd1942 0xe241c583690656 0x26e43da402785ba 0x7a21dec3410686)) (q (w 0x21bc1328a2116b2 0x110c2258cd10b62 0xa245b88a770b86 0xe2c3368921077a) (w 0x88454686d30656 0x11c36b8529109a 0x220c4198cb91122 0x7e682801e8513)))) (q (q (q (w 0xef60f480bb0f81 0x147e53e8a290879 0x20cc1c580271359 0xe241b68982804f) (w 0x26b419d833d19fe 0x16542c8845116b6 0x223c29188890aa6 0x20cc3d988850b9a)) (q (w 0x1bbc36c8669008e 0x222c4488883003e 0x1c5657381e88c07 0x1ce44378acf13e2) (w 0xcfc221844b0a4e 0x16f4013832b135a 0x180c40c8cb919ee 0x11c41988831122))) (q (q (w 0x9e445801f0cd2 0x180e01385d11031 0xa2416e89c10779 0x26b41b48557197a) (w 0x32e467b83890656 0x19a441988830c06 0x9c2b48529003e 0x18ec107401f808e)) (q (w 0x10744c040278be6 0xa9c6838d02808f 0x20cc00f82b10fbe 0x28fa00fcd051116) (w 0x7c4464289854e 0x5360a685e6803f 0x2e521dec4050af9 0x2e3400385298066))))) (q (q (q (q (w 0xaec5ff4557854a 0x16bc24b84788c07 0x1ece10389368c77 0x6623dac0e70bcd) (w 0x222a3efc90306ae 0x112c4a447fd8ba2 0x221603a85e6909b 0x1ed20a4c1490299)) (q (w 0x136c28a414d81c2 0x260629085448f6b 0x82c63b82c5126d 0x1ec03a85f69307) (w 0x148c2db8656935b 0x26e667087848caf 0x17e24ddc9ad03e1 0x148c6124a1b8352))) (q (q (w 0xe8435084de9453 0xa14147857c8743 0x1a86078897e89bf 0x2d1a571c24f1609) (w 0x161432b4ae58a46 0x171424485b48caf 0xc041904b058b82 0xcd43a942fb85f6)) (q (w 0x195632a82ce9647 0x144251cc2af1471 0xaf450a451184ca 0x17bc3108152942b) (w 0xe601c808882a7 0xa5c044c2a30239 0x1952310c2a7040e 0xe2a32ac1df015a)))) (q (q (q (w 0x2d461988b31856e 0x2b460758ad115f9 0x268a1bac66506e9 0xaf4150466589da) (w 0x2dc6020813696b7 0x26025f4cc050239 0x1bc38f49818c6a 0x1c4c225871e97e3)) (q (w 0x5145554bff987e 0x309603d8ab89557 0x21fa61fc08110f9 0x37c5244c6b8102) (w 0x37c5234c6f8666 0x32e60968778948f 0x2e165128b850e59 0x29765128a5d0e61))) (q (q (w 0x1c9a0a9c7b702a5 0x331e2548ce101be 0x1e52539ca730e1d 0xafc6644cf78102) (w 0x8140088cd89993 0xef62c283bc99b3 0x2aa63e884ff1551 0x33ee00a801102c5)) (q (w 0x33fe2e585cf1199 0x2d7e2bc839916bd 0x172c67f85710d09 0xdf41bc8ce69a03) (w 0x30d661a86aa9a07 0x2aaa682c2ef0ca9 0x173c4544aab89fe 0x301e45e8c069a0f)))))) (q (q (q (q (q (w 0x21e2684c0730e2d 0x270a43cc8710b9e 0xcd43854d0b89fe 0xe1c1578d0f8e46) (w 0x2043c94d118712 0x345604087969a27 0x2bda68bc5c911a1 0x78c1904af78562)) (q (w 0x346e2e488b49a33 0x31ca68ec2b11809 0x64a68fc44b0d86 0x26242f64d2189f2) (w 0x33641b34d2398e6 0x140c33f4d258e9e 0x173c42f4d278a0a 0xdc42fe4d29909e))) (q (q (w 0x349a695c3870cfe 0x1cc3ae4d2d8bf6 0x205c040877a9a5f 0x34ce05886ec9a63) (w 0x1c1269ac081102d 0x14b42df4d2f9a5e 0xcac19345bf8a62 0x220407587fe9a6f)) (q (w 0x26664cc8cf29a73 0x25a332c4f30cc9 0x26641c54d3b80ca 0x199428b49998372) (w 0x110c13e462d8c5a 0x226c2e4889e8ccb 0x8946114d3d99fe 0x64269fc03b01f6)))) (q (q (q (w 0x240b14d4180c6 0xac45ea4d43800e 0x446538cd297ab 0x351e0a887f29a8b) (w 0x6326a4c043012d 0xe0c6a04d4b80ca 0x353606781309a83 0x353e0678381031d)) (q (w 0xc9a68cc1e71a31 0x6e43164d518486 0x355600383d69aa7 0x2a0a6abc37d160d) (w 0xb4c6514a838686 0xb6c2414d598682 0x356e2e487948907 0x35760e181cb0e09))) (q (q (w 0x7a26afc0f10cf9 0x1ed26b0c6d7044a 0x283c49b4447888e 0x27544d380aa8f6b) (w 0x150e10585428157 0x283e19a84d10b89 0x358e46585cf1139 0x303a6b2c3b90a89)) (q (w 0x1dc26b3c37b06ee 0xcd443f4b239646 0xcd464c4d698ff6 0x5435a4d6b95be) (w 0x30226b6c0110016 0x6721c0c3830702 0x54354419d82ae 0x1d726b7c0110016))))) (q (q (q (q (w 0x213c4b14d718386 0x258a6b9c8950f6e 0x258e3e388b710c6 0x4e237fc2430dfd) (w 0x90c09c4d519aa2 0xec42c28b5e9aeb 0xd84164831496bf 0x12d434984b69aef)) (q (w 0x35e60d787568d27 0x1e9a6bdc4ff0ead 0xa1466c4d7d82ba 0x3606040878e9aff) (w 0x208c4138caf1055 0x20ac2e888ce995f 0x1e442e8877a9b07 0x361e689887a9b0b))) (q (q (w 0x362646785cf1141 0x362e46185cf1131 0x20226c6c74f0c75 0x2aa2404c7f30ba2) (w 0x2fc43c94aa9835e 0x1d140e4884097e3 0x172c2e988289b1f 0x6e40d987309053)) (q (w 0x206c2e6889e9b23 0x7243934d939052 0x174c3974d958372 0x354c44e4d978e76) (w 0x172c3a34d53911a 0x134c3164d998e76 0x32946c6462d81ba 0x2c3dc4d8d802a)))) (q (q (q (w 0x22226cdc0150022 0x22e46b74d9d81ba 0x367e1dc88c49adf 0x368639b84dd10fd) (w 0x366a6adcd5b0f21 0x13744154d9b912e 0x1c8c26e87029b47 0x145c28c8da1089a)) (q (w 0x141e2e785069b4b 0x337e66f85d31a11 0x1cba684c5531079 0x112c48d4da39b46) (w 0x369e28b85191b42 0x36a63a281bd0ed9 0x209a6d5c15906c9 0x27fa6d6c8cb0ba2))) (q (q (w 0x174c6044daf8886 0x108402d4db19b36 0x98e131843e9b67 0x2d742d38b7b098d) (w 0x2d7629d8abb079a 0x7a26dac3ad09d5 0x15226dbc105021a 0xf342634db98a6a)) (q (w 0x36f6135857e9b77 0x32a23fec7fd1031 0x32a600882050016 0x112c4388aab0eb9) (w 0x2aac44c4dbf8c26 0x174c4384dc18ed2 0xfac2754dc3902e 0x9fa6e2c4c50992))))))) (q (q (q (q (q (q (w 0x2aac3b7427f8732 0x313440d4dc7913e 0x9fe13f8440989b 0x16526e4c1451035) (w 0x372e2a9845b0566 0x1f526e6c0330455 0x172c44e42b38566 0x26441b147d591a2)) (q (w 0x86c125854a9b9f 0x35b63b38d6c9ba3 0x374e1cc840b1a31 0x37563a284d31119) (w 0x375e382845b0ed9 0x3766221843f17fd 0x2f926edc5d31891 0x17a26eecd19044a))) (q (q (w 0x1cc43f4ddf80ae 0xa5446d4de18e46 0x2f2607c8bc891b7 0x331a16ac37705a9) (w 0xdfc1c04cc7861a 0x1f3625487cc8703 0x32826f1c1cf13f1 0xb4447d4ca1817a)) (q (w 0x2d660048b5891f7 0x11a366c52d0d99 0x14e432b40478a5e 0x54e42781528a5f) (w 0x13a232bcd011051 0x148c2d444e98b7e 0x2d6600b8b589a03 0x792555c1af1555)))) (q (q (q (w 0x69c6f2c1070202 0x1c5c27f87049bcf 0x37ae1458cd89bd3 0x1c5a6f6c123114d) (w 0x16a26f7c70d0ba6 0x378c3de4df18736 0x37d605f85ae9be7 0x37de44584d70e85)) (q (w 0x20724e4c2131391 0x24ca40cc81909a2 0x116433d493389a2 0x20ac64e881c88b3) (w 0xe5c1d28696993b 0x114e2298458874b 0x1fc222ccc470ec5 0x1e5a34bc87f0102))) (q (q (w 0x13444554df998d6 0x20aa6fdc8d3111a 0x13fc4504dfd9032 0x38062e888a89bff) (w 0xb6c6654e03903a 0x270405d81e49997 0xecc5804e0586c6 0x5c05d8bfa9c0f)) (q (w 0x96c66c4e098222 0xe8c1cd83a49c17 0x383619f8af2874b 0x1a043d386a90e52) (w 0x36446ca877c9c1f 0x384e121822a9c23 0xa620e3c1c70e1d 0x57c3eb4d1d9a3a))))) (q (q (q (q (w 0x17b468485c49c2b 0x1adc35786731242 0x7243944d098a36 0x68c0b08c1f1c2f) (w 0x384470a8e110352 0x7243974e158352 0x2a1c5464e199022 0x73c3eb4e1b85ba)) (q (w 0x323454284489c3b 0xb6c0828a888893 0x27c4542898c991b 0x3fc25f4e1f81e2) (w 0x2a1e543898c9c43 0x388e56b86d70c75 0x38961b2837d1a89 0x1e9a34cc4ff0d31))) (q (q (w 0x120e1bf85110906 0x2ee218ec31d0549 0x286c70a4e278e6a 0x84c61886d29c53) (w 0xd9c1bc837d19f6 0x38ae16e82650c66 0x38b670485d916b1 0x20d2717c5c9107d)) (q (w 0x38c641988430d32 0x38c4711c2dd1c45 0x42c3d38de30eae 0x38ce06c8c1f0202) (w 0x20d271ac5cb1069 0x2b5c71bc83f0b9e 0x20d271cce351086 0x38ee0ae87571556)))) (q (q (q (w 0x1cc426e87a71c72 0x20d271cc77d01b2 0x38e408288330c5a 0xacc3878e330efa) (w 0x1cc426e883d0aa6 0x38d44214e33823a 0x38cc71cce1b1c6b 0x384460f81a29c67)) (q (w 0x2fb2719ce330352 0x15c47174e3d983e 0x38c43ab837f1c5f 0x1e9c71d8e231086) (w 0x38e406c80ff01e2 0x2dc2718ce3d0efa 0x97c6a24b718686 0x3fc71c4d459c4a))) (q (q (w 0x389671884d11066 0xb740f38e2f1085 0x1d5c1bf836305b6 0x20bc647877d035e) (w 0x56c6be4e2f8352 0x307c3be81af0eae 0x38cc7128e2f035f 0xacc19f87029afb)) (q (w 0x3422712c55315e6 0x38943a08961067e 0x1d1c34c873a9c5f 0x3c71147398e72) (w 0xcfc39c87249c47 0x1a6444c473995e6 0x1ce446388890ed2 0x42c7178de31c46)))))) (q (q (q (q (q (w 0x35f408e81a701b2 0x1ce671288f88d33 0x2aac16e89710e49 0xcfc393873b1b32) (w 0x348247cc0d915e6 0x145c1bf805f0192 0x186c4c38dc1024a 0xcfc2f6866d0ce2)) (q (w 0x1ce447c87410f1e 0x16042f240c981b2 0x2bcc19f8d988e73 0x172457388c291f3) (w 0x3424221844b10ee 0x23e43a088c7067e 0x47434c80c91c36 0x36fc3c140c99afa))) (q (q (w 0x75404d806b1612 0x1a6622180d90202 0x29641a5824d0139 0x1a640d3831f03aa) (w 0x146c10384430896 0x19c449f89870532 0x38bc1c489c30cd2 0x98412a836906fe)) (q (w 0x1f041b38cd306c6 0xac40648e0f05b6 0x1cea064c11d1afa 0x1a6639387251556) (w 0xcfc5798dc10f1d 0x172c46346998d32 0xcfc57988f99132 0x1a6406c8e1b1b32)))) (q (q (q (w 0x25c608e816102ba 0xcfc5798d9d0f1d 0x57c70d86991b32 0x383c64680bb02b6) (w 0x35f408e80c912e2 0x2b5c2e787428193 0x1a6626e8c491b32 0x18cc4818369143d)) (q (w 0x4f402a81991b32 0x36408587270d32 0x1a6623a84dd0562 0x1a6470d84dd1b31) (w 0x137423a8c8d0e52 0x3266be811d0192 0x7247088ac70e49 0x35f406481a90386))) (q (q (w 0xd941358d3c8193 0x34f464d88708d33 0x31ec0408dc70b96 0x3245f680ff1c46) (w 0x34f24b8c11d01b2 0x388c4b8837f0ae2 0x31da4b8c0c901fe 0x34f433789f51a1a)) (q (w 0xac434c83690712 0x386c293811d11f2 0x21a24b8cd7d12e2 0xd8c0f282dd0b96) (w 0x2aac35a837f06ca 0x364078867d0f72 0x1a142e587b8943f 0x3392584c36305b6))))) (q (q (q (q (w 0xda41bf89c31c3e 0x386c08e82b11612 0xb6c0f24a1f943e 0x3462584c36506c6) (w 0x3396579832b1c3e 0x35f45f68971143d 0x2b9c43849718192 0x23dc2218d3d0b96)) (q (w 0x287e63d80811b8e 0x66428d844b0f05 0x19a43388903130e 0xda436b83891936) (w 0x287c16e86330c76 0x3c15880d901fe 0x15c2bf8d3c943f 0x287c70d80550a4e))) (q (q (w 0x4740b0815d00aa 0x25c409e80c91afa 0x2fb616e863a943f 0x58c3dc837f0cae) (w 0x3fc07b80f103d2 0x271c2e586849a13 0x387c0b14d0d82be 0x56c32b89909a43)) (q (w 0x342470d834d1a42 0x58c00b8ce49a43 0x343447c8d2106fe 0x287c08e8d091c36) (w 0x25c60648d7d12e2 0x21c250fc0ff003d 0x2b9c672c87d0b96 0x27d42ca84430896)))) (q (q (q (w 0x23e469e866f0aa6 0x386c34c83690712 0x4746be82b1143e 0x1a664b884d10192) (w 0x75a684cd1b1179 0x75e1a18d5116e2 0x2faa350c0ff0d41 0xd0c334831f127e)) (q (w 0xdf412a8cd90712 0xd9c669888706d2 0x5c16d8c8d1612 0xac434c86a1097e) (w 0x1344064811d1afa 0x34dc520469992e2 0x17940eb85810456 0x11ec5bc86df0932))) (q (q (w 0x248c54484c506b6 0x57450f8e1b11f2 0x75e08e800f02c2 0x386c25f8c8d1245) (w 0x134434c81d70d42 0x3246be89710996 0x9ac16e8d5a83af 0xdfc1b283631612)) (q (w 0x324647874b0f02 0x75c0dc81c30352 0x5743a540c99afa 0x3dc6af422b82c2) (w 0x57c0ac86b48d33 0x1d2c0ad867c8d43 0x6e4064822b0d42 0x3266be81d70386))))))))) (q (q (q (q (q (q (q (q (w 0x1f520ebc5c91195 0x15c46b148879c46 0x2274555876d06fe 0x364443810b0f26) (w 0x23e670d87d4910f 0x221e064891b110e 0x3dc6fd8d530f25 0x23e442080d901fe)) (q (w 0x15aa443c0c9110e 0x2f5c1c449238c26 0x248c70f874492e3 0x5c584836906fe) (w 0x32442088870d52 0x246c07f8dfa910f 0x1f5470d80d91556 0x5743c9876d113a))) (q (q (w 0x2ec47c47d582c2 0x32444387d50d52 0x2bcc19f8d968193 0x20442e988348fab) (w 0x1f546ed8da2910f 0x32408e888712be 0x370c64d882491f3 0x3dc07f8ae90102)) (q (w 0x23e6064811d11f2 0x370a50fcb030b29 0x287c221844b15ce 0x29062a982b1104a) (w 0x27f2555cbd11049 0x2c0428e85790a6e 0xf0455585bd11ea 0x20941d980130816)))) (q (q (q (w 0x27f40408dc293fb 0x131c6c98ae908e2 0x132c268801f098a 0x257c581c2b11482) (w 0x23e40d3811d110e 0x68c57448f98192 0x2dc60d488870372 0x20fa0e3c1c70e61)) (q (w 0x2dc447c4b798ba2 0x32444348f98192 0x2f7c4f589c496e3 0x2f5e26584d1003e) (w 0x1f546f781d1191d 0x154c6c98bd70566 0x1e8c2e987b88fab 0x270c1b989ba97af))) (q (q (w 0x204c40f8c4d0eaa 0x74c09849bb8f42 0x95c6b94bdf819a 0xdbc59789710a06) (w 0x2f7c4dd85d30ec2 0x3c419282071c26 0x365c5eb80a105be 0x4745748d931bde)) (q (w 0xcec228845504af 0x287c195833f067a 0x154c1588af30566 0x2f5a192c11d0faa) (w 0x134400f8d9313d6 0x3244af83250996 0x2f5a192cb7111f2 0x6823eacae90fae))))) (q (q (q (q (w 0x1a66394867d0d32 0xc940d481b90fa9 0xc9606488f916e2 0x132c26884c5003d) (w 0x3dc0de87308faf 0x6a40ab81a50eae 0x23e66bc877c837b 0x27f40e88cdf1b85)) (q (w 0x131426381a508e2 0x7c6cb80ff1606 0x290426584d109ba 0x4741588d9312be) (w 0x95a4ddc0c9110e 0xcfc19e833b076a 0x2bcc22884550656 0x154c3eb82b3143e))) (q (q (w 0x2f5c4af80bb0186 0x221c4dd811d0562 0x1c9212bc0c9064a 0x2ba40d2815701ee) (w 0x2ba42248bd68567 0x70c0dc81c90566 0xc9444382570352 0x3244ac42578192)) (q (w 0x21346e140c984ae 0x14dc6a24257867e 0x994090857b0426 0x342465a8d44864b) (w 0xd9c16e8527064a 0x2dac58243b584ca 0x17041c3838b05ea 0xb9c19385970656)))) (q (q (q (w 0x27a458082070a56 0x370a173c55311c6 0x1e2a224c44b1556 0x27d4295c595054e) (w 0x154c224851b0d62 0xb9a3ebc82512be 0x1b6c33988f51242 0xecc29586e30db2)) (q (w 0x365c2a980ff098e 0x3c412895f0892 0x132c26884dd003e 0xed444382e78fae) (w 0x11c42d643b58192 0x38ac5c08d3c8893 0x15402b816102ba 0x1f5e41d88870a57))) (q (q (w 0x225c2bf8a5119fd 0x15c29585330a72 0xb9c3eb452b80aa 0xb9e06483b50a56) (w 0xd9a1dace210e51 0x1a12394c26705b6 0x7a43dc85cb17da 0x16ac2ea857a8faf)) (q (w 0x7dc08d834a8bab 0xe941da8d1903e6 0x2f5c3eb83a58952 0x26341098cd8876b) (w 0x2abc52880bf0a72 0x1b5c1be8d3d11c7 0x1ca4584836719a6 0x95a4ddc01705b6)))))) (q (q (q (q (q (w 0x3c405f8d97157a 0x95e6c982df04ea 0x370c47a805d1515 0x25542e283b90dde) (w 0xca419182070656 0x9d416f888704ae 0x95e26885531b26 0xee4589897b13ad)) (q (w 0x95c00f497b8896 0x238c68442579376 0x1b5c1be821319b2 0x2c244c6836719a6) (w 0x41400b82db0e52 0x11dc55e8bae9377 0x4146c9827505be 0x238c46349eb9376))) (q (q (w 0x1b5c461837d0b92 0x1ca4584836719a6 0x95c4af801705b6 0xb9c06483b513d6) (w 0x27ae6bd883484af 0x16a42d5839b03cd 0x1a144bd87b100ba 0x1e8c2e885cd0032)) (q (w 0xe944bf87d709a2 0xe960f486810aa6 0x541098c31063d 0x15ec1bc837d0a6e) (w 0x149c69e8267173a 0x99c2ec8b9c8b9b 0x173455782490dae 0x173606180bb0182)))) (q (q (q (w 0x81c195851d11f9 0xca419185af0b62 0x257c2a98d930b5a 0x2ec06185cd0faf) (w 0xb9c12b83a50182 0x6e43a542578192 0x1a62173c8f90386 0xdfc24185110372)) (q (w 0x385450d811b05ce 0x6e43c143a58352 0x6e43c744839062 0xdfc5844699907a) (w 0x286c0ae82e691f3 0x72439248fd9c2a 0x286c0de81570386 0x6f60dc867c82af))) (q (q (w 0x25ee17381af02b6 0x385a0dec1bd0f4d 0x1f5a4fec7a71436 0x1f5e06080bb0186) (w 0x38a40d1815713fa 0x6e457441578352 0x3c1d289fd910e 0x286e0dc8886874b)) (q (w 0xed400b88f90faa 0xe9617381a9074a 0x6a447e8a1b0565 0x1f5c0de42b382da) (w 0x46c1d282b312f6 0x95c0ab8e1105ce 0xc940eb41578192 0xd9c16e852711a2))))) (q (q (q (q (w 0x345a0ebc95904ca 0xd9c36b88cb11c6 0xb6c394837906fa 0x256435480171612) (w 0x75e0ab80c903ae 0x256429585cd0d51 0x3260ab80c903ae 0x23520abc2fd0325)) (q (w 0x174c2e5882b1c46 0x11d468541d79142 0x1fc470f87710562 0x2c2439488f906d2) (w 0x22846c485d31056 0x234c0eb86b910da 0x23520ebc0c9108a 0x174c2e5882b15ae))) (q (q (w 0x3232159c8a11b12 0xacc35c89511376 0x15f20ebc0c903ae 0x58435c42b38bba) (w 0x326c34b432582be 0x387a1d2cd890a56 0x1d241d286b90b9a 0xc943cb88910c5a)) (q (w 0xe9606488a103ae 0x15c02a82b306c1 0x172c46a82dd1b12 0x173464642b39142) (w 0x75c1d282b30d72 0x75e06489510192 0x1e5c6438de30d71 0x72c0dc87710e46)))) (q (q (q (w 0x21140eb81a90386 0xb6c54340c98192 0xace19e8b3083af 0x16ba1d2cc291061) (w 0x1c0a1dac0c10186 0x3042295c1cb0392 0x70c35045cd8372 0x25ea0d7c1af02c2)) (q (w 0x1c3a34bc2e702ba 0x7066ae87570382 0x1c0e3c681b91075 0x382a394c1b10e6d) (w 0x1f5615182a5048e 0x245e1847b14e9 0x1fc613283668faf 0x16ba224c5b70891))) (q (q (w 0x130a471c2df08ee 0x16a47cc39b072e 0x3dc1a5405b82ba 0x78c0f38d190652) (w 0x2dea47ec1f703e6 0x7a45e5497b9b72 0x26ee1e68b75174a 0x26ea4dcccc71371)) (q (w 0x286e50189930816 0x202c462820b126d 0x2a1e08186fc9483 0x2a2e38f81c50e89) (w 0x2aae0f181f31915 0x2c0e4ff81e913fe 0x1aa23f6ca410fd9 0x2e32598c15f02c2))))))) (q (q (q (q (q (q (w 0x5c17f4b6b84ca 0x1fd25b8c39d0736 0x173c3c84b7594ba 0x120c4394b7b8f0e) (w 0x22a40dc883e8907 0x2fb60dc88349703 0x30a638b81cb1069 0x1e425f6cbed0f0d)) (q (w 0x6b43b04b819702 0x6ac3be4c878f0e 0x1c920d5c7570e62 0x2f0441a4cb58362) (w 0x331e0848baa9783 0x67451381550f45 0x72c07c870d0342 0x337e40881a91c32))) (q (q (w 0x241a67fc339174d 0x320a486c90d01b6 0x7344ba4c838a66 0x1cf40e2871892eb) (w 0x4245dc452b8a56 0x2fb44494d09834a 0x24d40bd81a49a17 0x6cc6d34d0d8216)) (q (w 0x346643987830e6e 0x2cd265ac1ad1969 0x25346844b358666 0x112c44e4d099bc6) (w 0x6d43894d1b90e2 0x2a6a389c8310f06 0x35542634d218792 0x5a649a810b02d2)))) (q (q (q (w 0x14cc0fe85350f31 0x1d840e188928a6b 0x6b43c44d51906a 0xb9e17388370ec6) (w 0x6626a9c34d1049 0x3cc099499f933e 0x176c2f04d55819a 0x10b45a0850c9ab7)) (q (w 0x2da26afc5e10a46 0x31cc44e4b69874e 0xcd41c38671130e 0x20d43b087ff06de) (w 0x5a42e988711142 0x2da41a684f9150e 0x5a63688d531abe 0x131c1eb803b085d))) (q (q (w 0x347c13e82a701b2 0x1cec44e844b0aa6 0x50c038856b1bde 0x1d8444c878706de) (w 0x174c43888a1106a 0x23a424a850d02d2 0xd3427c8d5f16d2 0x16aa0b4c6d11aa6)) (q (w 0x80c299853905c6 0x27a6bccd0d1666 0x4e40c48a0714b2 0x37bc0e68d08813f) (w 0x252415d811d0e76 0x112c2a98d1f1a46 0x2c844508335113a 0x257c44385d31b86))))) (q (q (q (q (w 0xd3427c8d5b1a1a 0x6260b486d11aa6 0x35ee3c1844b0f25 0x5241c3833b0be5) (w 0x131c06c827d06a6 0x147458083b30776 0xad42c78581022e 0x19cc47a89f50572)) (q (w 0x1adc35586b11a3e 0x22742258c730aa6 0x228441a88990f0e 0x213c44a87b710e2) (w 0x356c28584f90ba6 0x354c36881690312 0x5a60868b268293 0x62641a81c30ec1))) (q (q (w 0xeee36881490ba6 0x2ccc3818a871af1 0x2a1e15883848b1f 0x343449e809f0265) (w 0x2fb407c80431a12 0x163c2e98bc11852 0x6a41a686d10776 0x71c41b409f8292)) (q (w 0xbc5df41498a56 0x148c1e38b55098e 0xeee6b88830838f 0x95a295c5cf1169) (w 0x3fc5db8327043e 0xe1c19583350ffe 0xac435b811d0ce6 0x70c1b78b2f0a2e)))) (q (q (q (w 0x20d44498761113a 0x2da427585d31142 0x27c24d84cb09f2 0x2264640882484af) (w 0x2f0439d833f1292 0x2274599893b0896 0x21c445088351126 0x95c28585d3112e)) (q (w 0xe2a04fc09f069a 0xe6c5ab4257970a 0x27e04f858f873a 0x32d439381bb0e95) (w 0x29bc70d41ab8356 0x82c3854a6f951a 0x96c3a7470b8e36 0x31b45704b2785ae))) (q (q (w 0x1cae288872a965f 0x2c9e1b28b2706c5 0x2d5e112810d1519 0x2d2c02a815b03c9) (w 0x337c3bd4cb58c66 0x337e408881d0372 0x281264bc00b192d 0x56c0f44a0582b2)) (q (w 0x34361e988ee9a13 0x35c61e982230a9d 0x23cc0ad81e506c1 0x3422395c5110e56) (w 0x35e61b18d0982ba 0x6a45ff898b0d81 0x28140d181cf0e6e 0x1ec24c5c87b02b2)))))) (q (q (q (q (q (w 0x347a6bec15d02b6 0x5644954d9d8562 0x36fe13281e49b73 0xd8457a85a71731) (w 0x3706133872b0a22 0x371e2168421139d 0x23a624a849b11d1 0x242a58bc335162d)) (q (w 0x1284124490b8a3a 0x61c65044a1892a 0x36e40d181a703ca 0x82c405418782b2) (w 0xccc6914ddb918a 0x19cc6954e0b8392 0xad415c84d909b6 0x31cc68f8c9d0d6e))) (q (q (w 0x13e420988270aa6 0x204c40f88170f42 0x20743aa81c31056 0x34ae04f8d5f1046) (w 0x357c69588e90a19 0x204419a882516d2 0x34ae04f882b0fe6 0x32be65782f506e9)) (q (w 0xae43398921070e 0x347c35b86af056a 0x337c413855318e6 0x1e8427c8d5b1046) (w 0x2074412881f102e 0x20ac3f98811066a 0x337e695816d013e 0x225a0e3cc81038d)))) (q (q (q (w 0x173c41f452b8a56 0x384e30d866c9a57 0x173c4658d231151 0x31a400c4e15866a) (w 0x19cc1c582a713de 0x232c4548c730d6e 0x4742ef86630b9e 0x385619a84f91c2a)) (q (w 0x173c3b581c31151 0x31a45dc48a99c2a 0x177c33182a713de 0x1adc3f086730716) (w 0x112c0e185191a46 0x22a43b0889d1126 0x38dc27c8d89066a 0x17ca454ccdf10f2))) (q (q (w 0xe1c15a82b906e2 0x1dc339814d0716 0x112c639827d0d6e 0x1dac3c888cb028a) (w 0x341c2e787c31166 0xb9c6958d89066a 0x188449b4e159a52 0x19440f280a1059e)) (q (w 0xa842f98c6904ca 0xa9c15a82b906e2 0x19cc330838b070e 0x348c63987e10d6e) (w 0x20d444e8893066a 0x22543db87611142 0x21e470a82e70b2e 0x337c04f84f91152))))) (q (q (q (q (w 0x136450b46218fce 0x145c03f80790152 0x261c49b83130ab2 0x19b43388167162e) (w 0xcd4105838b0cd2 0x1dac0e1883e8ab3 0x1d0c566871c8fc3 0x112c68f89490576)) (q (w 0x230c4658553066a 0x341c2e788cf107e 0x13646b948a99c2a 0xe1c2e2837109b6) (w 0xad415c86731242 0x31cc68f86b70d5e 0x22744498553066a 0x1d8445088351132))) (q (q (w 0x1f8468348a99152 0x104c4548d510b9e 0x21e436b8b410a1a 0x18863f384f90c42) (w 0x33742f68b170cd9 0x21ec43b85530ff6 0x258a454c87f1ad2 0x145c223837109b2)) (q (w 0x111e33686af070e 0x131c1eb802d085d 0x132c37685c287af 0xc4c06c80a907ae) (w 0x111c490865b1482 0xa9c46d82ad0552 0x22ac19a820b0ab2 0x1f1c431876d118a)))) (q (q (q (w 0x104c27c88d3116e 0x82c58b44139152 0x17b445389010cda 0x37e2217c3351a46) (w 0x348c52e8de1159a 0x13e4209842f115e 0x104e4548b69013e 0x201c40585531b39)) (q (w 0x104c40784479002 0xeec43944139152 0x1db40e188aa8777 0x289c62081a08ab3) (w 0x6fc39e871901f2 0x258e0d487630376 0x104a520c5531a3d 0x289c392441389f2))) (q (q (w 0x382c0f281c31aba 0x15645e3803712c6 0x104c0d482e70776 0x371c08e809f09f2) (w 0x1434210857d04d6 0x176c6af8b6911d2 0xf5a1ddccdf0c42 0x33ac15384cb1792)) (q (w 0x261c14c8d1d0a2a 0x150436386c50c0e 0x82c2a9844b14c2 0x21143fa88371082) (w 0x14741dd8831107a 0x15e408e825504d6 0x14342108dc70afa 0x337c27c85db11d2)))))))) (q (q (q (q (q (q (q (w 0xeee5b486211abe 0xf5e19a8d231ac5 0x104e46189490e85 0x173c44c89490e75) (w 0x33f46b1844b0826 0x358a209ca5d1b12 0x344a310c4f9085e 0x345422384f9085e)) (q (w 0x33f40dc8b7a885f 0x22bc0dc8796888f 0x20040dc877891d3 0x60c04b82c692c7) (w 0x2c9c152828502f6 0xfd42b183f9165e 0x1cac1118d0d1562 0xf5c69188d2850b))) (q (q (w 0x158e502898b14ba 0x158c6fc83d710f1 0x2ccc142811d19fa 0x17841bf84f90a56) (w 0x337c2f087e70bb6 0x3452142c5db0776 0x3484395811d0c42 0x2ccc43c8413140a)) (q (w 0x142c1bf82850a56 0xf5e3f38cdf0776 0x4744548187085d 0x15c4207857d139e) (w 0x142c27c828507ae 0x176c1dd8cdf06fe 0x10c6aa81bc830f 0x300470884e31a42)))) (q (q (q (w 0x103c59989cf023a 0x6dc22385711906 0x61c0d48ac70906 0x337c1bf850b0bb6) (w 0x37040e341878776 0x71e41a8d2b1902 0xa16690872b17d1 0x14442ed840f139d)) (q (w 0x30d21ebc37f0a16 0x45c63985530a3a 0x47410585db1082 0x71c41e8d2b07ae) (w 0x337c1bf850b09f2 0x1fd44228831106a 0x61c41d8b33106e 0xa1470841178776))) (q (q (w 0x2ccc08b81a9158e 0x142c0c3883b106e 0x45e1dd8cdf06fe 0x61e3a185cf0e75) (w 0x1434210842d0af1 0xcfc3ed41c79682 0x21ec39b8d190562 0x12fa142c83110fe)) (q (w 0x1b5c6db847716ae 0x175c4e08a510492 0x209416e84a90bbe 0x30bc08e43bb822e) (w 0x23d415382b10a82 0x31cc2a986ab1a3e 0x209c28e81c31046 0x1d540e3881d1abe))))) (q (q (q (q (w 0x204440b83bb09f2 0x32720e3c09f1056 0x3864413833f0aa6 0x5a469084cb0e5e) (w 0x20746ad80c91046 0x13e40e3850b1666 0x204441083bb022e 0x2c4a04fc09f1056)) (q (w 0x306c27541698aa2 0xb740858a6f0646 0x4340648c00838f 0x474275828514de) (w 0x2c70d4285838e 0x3fc6ac8ca30686 0x371c0e382e7050a 0x2da46af850d075e))) (q (q (w 0x355c25082dd09f2 0x71e08b809f0776 0x2964015809517f9 0x43465e811d151a) (w 0x32d40ac817b0306 0x71c1bf83d71696 0x45c1dd809f1aae 0x4140f2409f8b1e)) (q (w 0x47208bc32916de 0xe746f841838542 0x33844dc8778838f 0xebe03e8654850b) (w 0x34921ddc0f30df9 0x13ec02343d799f6 0x10b64c4851a8827 0x1f8c15389d30239)))) (q (q (q (w 0x10742c9442f8712 0x114435586d90a32 0x12860868abe888f 0x83225fcb330329) (w 0x3c088450b86e6 0x8d414c4111800e 0x123c0528a16846b 0x17b47098124891f)) (q (w 0x243d58bae8ac7 0x163e11d86cc8ae3 0x1a1211ac2350419 0x67451381a102aa) (w 0x17862a88a0e833b 0x1dbc0e5819d0e41 0x1e540e487470386 0x1a120cec1a90372))) (q (q (w 0x67407780f51bc6 0x1e543a3876f0e42 0x6e40e481c30396 0x3d40778684833b) (w 0x227c0b088288c43 0x4ea310c6210346 0x210a366c18d11ae 0x2440ca419d833a)) (q (w 0x8f60b0823c8123 0x301a0cec19d1159 0x20344f689670682 0x22f40cc8afd01b2) (w 0x13a44ff8c948f57 0x112c22a845110fa 0x2484355851b0886 0x67443386271206)))))) (q (q (q (q (q (w 0x1eac273482991aa 0x325458948a98952 0x2eb4264887d07a6 0x66406c88a9111e) (w 0x4f40ad86851052 0x22b4265819d117a 0x1fbc21e8c3e9153 0x1a404782670aea)) (q (w 0x22a40c9818f06ca 0x234424f847f075a 0x34f42f285870b02 0x124c24e8d9306fe) (w 0x1a60e78068811f 0x1e540ac8ac70326 0xdfc2f28587011e 0x127c24e8d931a7a))) (q (q (w 0x1f94468408f875a 0x179224ec19d0b02 0xabc24e88a99692 0x73c13387210fde) (w 0x2b1c1b18365115a 0x47224ec84302b2 0xdfc24e498b99f2 0x12760478d3d0996)) (q (w 0x7fc2c385bb0bc9 0x64c034818e9373 0x64e225842c80d3 0x103a216c49d1b25) (w 0xec41f58909087e 0x127643488bd011e 0xdfc6c94a5d8fd6 0xcd422d894a94c3)))) (q (q (q (w 0x328c0e9880d0e42 0x16ec5528305032a 0x13ac2f288a90b62 0x12741d38423084a) (w 0x210c46a88d114c2 0x23c265819d115a 0x22a41b1442594ba 0x10e461f449d8b0a)) (q (w 0x1fbc1d883eb07e2 0x21a445e849d16fe 0x2e6447785268873 0x10f443e8081023a) (w 0xec41f883eb07ea 0xfae69e8869117a 0x13ac1e98bb10991 0x15f42bc85270fd6))) (q (q (w 0x21a41f583a70b0a 0x10e40ad847b0d0a 0x10b43ca837f1a7a 0x23e6c9808f084a) (w 0xfae69e86a71b25 0x2f24561408f811e 0x134426e888f0e8e 0x145c27f889e87eb)) (q (w 0xcfc2f68671130e 0x73c0e8876f0e8e 0x2bfa212c19d034a 0x156c24682f708a2) (w 0x17142e1851b0a2e 0x19b43388921130e 0xbde19f85ed0ac6 0xbdc3a381d10c41))))) (q (q (q (q (w 0x219c45d842501b2 0x109646a87ef033a 0x13744478acd0e8d 0x109646a842509a2) (w 0x22b2216c15919ed 0xda439c44398896 0x19cc4fa838915ee 0xac428d86b70d62)) (q (w 0x2f74167447b8896 0x1334447449d8b6a 0x16ee516888e899b 0x223a310c2b111a1) (w 0x21a426584d11436 0xcfc56787468d4f 0x160c25b47398656 0x2eac4478bdf050a))) (q (q (w 0xf041f781e51612 0xfbe43483b3078a 0x223c1958b0d1019 0xf141e083ef1612) (w 0x10fc164819710d2 0x269c330837f06c6 0x1bc39084610d56 0xfbe13387ef0d6e)) (q (w 0xfbc0ad83d90d09 0x1fbc037872108c2 0x17c428c43d984ce 0x67413588ad07b2) (w 0x13344db43ef878a 0x1ec21f85e70782 0x110c22880a100ea 0xfbc28b851903ca)))) (q (q (q (w 0x219c45d88d107b2 0xf6c45684f90f96 0x9ac43488bd1666 0xf660ce82670fde) (w 0x22f46038ca718b5 0x92418287d487b7 0x12d2230ccbd07df 0x119412444cd934e)) (q (w 0x286e16d8cba8be3 0x2e3252ec51b106d 0x30840084a6184ce 0x17c2537c265149e) (w 0x2a9625a85f18b62 0x2ac608481030f4d 0x256a210c421081d 0x37c3fa4abf985a))) (q (q (w 0x2e145ba4b098e62 0x36c0d8899a9627 0x1d40a68198965f 0x6c44864b49835a) (w 0x2dd61588b2c921b 0x20c25c2c2671769 0x37425a4baf9ad2 0xdfc1b04bdd89ae)) (q (w 0x97612e8b5a97bf 0x472556c1b11559 0x2e1408e4b5b947e 0x25fe4da897e97d3) (w 0x261601f80fb1309 0x17141c5858d0a35 0x240c49086690d56 0x128c06a4bfd8c4e))))))) (q (q (q (q (w 0x7ec0ff82c08947 0x30061308b9c8583 0x305c0e88a2712fd 0x306e22d851892ff) (w 0x306a617c44b0a35 0x8e42af4c35930e 0xb5c61c85ac8abf 0x1dd41b04ba39746)) (q (w 0x30c23c477586c6 0xbcc4074495892a 0x12142cd85b485e7 0x100a61fc6eb0962) (w 0x12c41cf84690d12 0x17444ea89a70156 0xee428d86ab0ba6 0x10c04584be873f))) (q (q (w 0xc9c10f80c88087 0x324455408b976e 0x12fe110821f08d3 0x1a260ad815d0d51) (w 0x35ba5dbc4bf064d 0xc0414f8c31051a 0xb4425f87d4853f 0x35ba5dbc8b9176e)) (q (w 0xca2641c3410686 0x1fc225fc4bf176e 0x40408386a91662 0x99461847f1897e) (w 0xc6c45c87d4976f 0x119458e4c9d897e 0x234409e8461196b 0x6c42e48a131c12)))) (q (w 0x3794446879309ae 0x232c31c8c2d022e 0x327418088410242 0xc6c45c886511a6) (w 0x320c3a284bf0632 0x8c3 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1026919682631073939),(12,1053922586415644778),(15,1753174),(19,2069053383298060412922936460328966),(27,12215115830),(28,370271081356612996638333846223948859146246),(33,37886933132852166444306930538917273737),(34,7822338328240803946633),(35,32947139713123221101887532),(40,1058472916629209118),(45,7453326872378002735243),(46,134706483552362),(52,4462635249165255846428144173219978),(68,11812519982),(69,828762948495392865),(71,1089992070666625138),(72,544756790596415182150296567953),(77,7674629255567074533516),(79,133605495595214),(85,562165413741641321675455296180960576946210),(90,8117414157133615882380),(92,963870386016690230),(100,126456119214177),(105,1040450275608043655),(136,963857191877664907),(137,963870386419859607),(139,532372856547274895651708911754),(142,1425454),(144,129205167055014),(145,843872),(150,927841582420713503),(161,85765866643483),(163,711654509138894875),(164,10201727009),(166,117570471175457090184601610),(169,27202970889757340920266758),(171,66497856869826268782346380),(178,102265185861787),(179,3383607),(180,70424098443154899761487904),(185,11142297321521979711530),(193,11812552750),(195,15704719384),(196,85768417263649),(201,11843318655411645177888),(206,16241279009),(207,720663362091008139),(213,86871888822305),(215,6899798441129268748321),(219,10604380193),(222,5829828728713110102049),(224,85771571437601),(227,16376553667),(235,69520134534379144305860742),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,36574286196931021798768688),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(258,107214464712872),(262,411078048925814595148352666896638757109794),(263,10847144907794660253702),(264,10847144912192706764806),(275,819750800968704134),(276,1035927981531660455),(277,842258351797813276),(278,1035927981128999046),(279,1035927981531652230),(282,411078048925822023393198867443441444667426),(283,13577348635934461657136),(286,1058448728715944075),(290,127008761045158),(292,1099011913835569335),(299,11806735945873540644896),(300,10994736881380184383498),(302,129204361732241),(305,128106997792936),(310,837765199746654346),(311,1053937981860438154),(312,1053944578930204810),(313,1053944579064422538),(314,1523819),(318,29319845686869884500394006),(319,1026940026280861894),(322,963870386419859479),(324,129205167054897),(335,6973702522011951349872),(345,11806461178465904492561),(352,12148154542),(353,11879694480),(354,3023159),(357,11437247068317056942099),(359,11289920815357093109778),(362,102816485187731),(369,837769598330101906),(370,1089971177462849682),(371,10604478497),(377,113647513365766309310562358),(379,1349350272047792569611518550783156927389179926),(381,103916131229862),(383,8966135548799832473746),(395,12416606375),(398,824257149844930711),(402,842260551895662712),(419,12416630936),(420,11806208971939372072977),(442,247606446115881701997610811420),(448,103915124400186),(463,1271282688770091462077457424766480533688680471),(464,2434136767347830231678982132613144),(466,1035945575864393792),(471,2312390309291913598582572649242634),(474,133605830647955),(477,1094493471136489619),(478,129206509478058),(479,12027736546106405347334),(485,15638044840),(490,10201276503),(491,68915671611059932532818076),(492,4908925022702957699346364155969567),(493,73146911993221933660700786),(500,4464634531228745654297),(501,16241631371),(502,1026942225639629000),(503,601707775612887633269370511526),(506,599211039165631079213322477657),(509,65289669010057027776749704),(512,123616354638624696635285538),(513,827043686533867342118183862342),(516,133605830910133),(518,128656686547147),(519,113263389532298),(520,128656552321162),(521,269902968677519922698748706860),(522,13245271208861257801798),(528,121509860958346),(530,599215573153994989485628858433),(534,73146911876118993741406255),(535,96722588789153246367678496),(536,87971601784967),(540,1089933789570408527),(541,968388282987135111),(546,5829855740962542395422),(547,15200626076826045120544),(548,133605092925618),(551,927820695659610193),(553,122407908650548009959440401),(556,85772108242972),(558,2028478670243140771177216585777168),(559,7711662360801439039519),(560,6899915550115495247984),(563,118211594469399),(564,126456119214192),(567,12470512453668838203410),(569,118211795427475),(570,14362542169),(572,117661972979858),(573,4949452671064026619587861047271456),(574,133055269986450),(577,113260301500449),(583,16617236399593237087901235419493253126),(586,121510397894811),(587,133605831123122),(590,35365286459710967164330002),(592,972895730905047175),(593,995394484165582994),(607,842273747377504368),(614,1860035030454779926),(623,129206173704365),(627,14564376728),(628,7626485626920758319577906935300162),(643,264949394984034486422730194972),(645,27586980878749665626076606430770404511516331360285),(648,846779546028187787),(655,936862534497353867),(656,194621209395299),(658,8375664079363223412871),(659,16242229475),(660,1053956123466481799),(661,1917157),(663,74055672636498179599646886),(666,127008962429102),(671,886463599420017561080559157320),(673,108202698242195238399959087),(682,29319845722928921377816598),(683,8634112168222034092202),(684,85769423691809),(687,2271889873848535090615370587144226),(688,13282196222757367775272),(689,2292130182306663800595177550299156),(690,128108541436054),(691,15638003880),(693,4464548965583463874585),(694,1540347076943732806),(695,113259362123823),(696,69521167655635012883234963),(705,1089954680358510679),(709,130307833036972),(711,297137347494716231541116469282),(716,747805852612901954708832616486),(729,13872496542212319518776),(730,1675403390463148084),(733,8928940288688436166742),(734,1020099166546597742856454406176),(735,206716307021912),(739,15839617219),(742,6641602578036832870431),(746,1094503917235355818),(752,113647623771502378138214455),(755,14351864145614343323654),(756,1035945575932575878),(757,14499438098204019736582),(758,11806425149669892284448),(759,14647012050793696149510),(760,1094477526070108243),(761,14315123789751604543522),(762,2312442300355490579888528234397714),(763,14942159955973048975366),(764,100616052662425),(765,15089733908562725388294),(766,15089887040847405711394),(767,13577735992232330985520),(768,279805884750272098667825020966),(769,13577312602188029632529),(770,3514655),(771,3547439),(772,1860017436120989718),(773,927841585306673206),(774,3350793),(776,3481873),(777,85769423954013),(779,3318037),(781,3449113),(782,3514649),(783,3547417),(784,1089933786348920879),(785,3416349),(786,8670739917045080899614),(789,12214599737),(790,3579078225696647274521),(791,14499591230488700059682),(792,14794739135668052885538),(793,1094478076094898346),(794,3187043),(795,3187015),(796,102816082608267),(797,1094498968627724434),(800,3186987),(802,123617129618052973334986786),(803,917563),(805,3481903),(807,26599578134329822517215302),(808,3186995),(810,282270278373146871828672757766),(811,8929070894726830407771),(812,2892087),(813,3449143),(816,3547447),(817,1094478076094701715),(818,63169953157563434016129046),(819,80273610948675),(825,3547457),(826,7674768884197953249416),(827,842270998598623371),(828,3318087),(829,14942313105852063088706),(830,711649014735487006),(831,15052993570294320398402),(832,1035908187906162790),(833,279794095952418218034696757270),(834,1089951383434608754),(836,842259452384034928),(837,118211593429015),(839,3481935),(840,3514703),(841,465523393786755840861655188370248951742470),(843,6899793937529641377825),(844,1035914782559707169),(846,3514711),(848,6899798441129537486876),(849,3383643),(851,4908925025725309231915586382733401),(852,80273610948720),(854,68916594069877302637379729),(857,100949475365906288218857546),(858,702641815480746012),(860,80273610948728),(863,1053958323832209555),(864,96718234826095207838384153),(865,1589832797848731696),(868,100616052662407),(870,310372248648528833011484091986929035346056),(871,1094478076094898315),(872,786491),(873,1094477526137757862),(874,1040450275608092807),(875,15705358563),(878,1040456873416392902),(879,16443400371),(884,1819518578539003956),(886,4316799350066922192914),(888,972895730300870791),(889,1090000867430719627),(893,122408203798455938494070850),(894,1094493471136465043),(895,126455515504777),(896,87421711761553),(897,125904685375521),(900,8966090515553747280019),(901,8486322008206566809616),(905,927828394321231905),(906,8670992146122004381830),(916,7600743148397011410975),(917,73449401725068867697614982),(922,1695939),(924,599232801232323181341510737977),(927,810742502202212376),(935,1026919683100868776),(954,8633923006042299809964),(955,65289927187896921448718471),(965,129204428857483),(972,8560329705972183711912),(973,116560246309013),(975,819735405792378934),(977,837749804301860922),(979,80273610948672),(981,389323240697662589410026165775873538777114),(982,56826413405905891104096402),(984,927821796849270862),(985,11437733493362508881970),(986,767579650770084912868771586086),(988,80273610948698),(990,80273610948704),(992,8633918497494601515146),(994,1040456872678252694),(996,1445717610041311280),(998,968376736504078470),(1000,86441553801710807428620317),(1001,927841588460568607),(1002,8412557572458780418214),(1003,1089989321216409735),(1005,1589806406348177440),(1006,53199082463666751790989448),(1007,15237276345301798739990),(1008,1053928081825996833),(1009,11806425149670160719904),(1010,34156139337730741036646417),(1011,15704965174),(1012,8966176092744169619654),(1013,14564376781),(1014,767592344306962147308412084274),(1016,6899906540167461331056),(1022,128657223270486),(1028,128655344189494),(1036,963872582959571002),(1042,1917114),(1044,710650727543029335245183451220),(1062,299615645461932311582263738393),(1068,846779546229530781),(1084,15705161806),(1090,117570471139428293165596678),(1091,1523776),(1108,8929287102147990094003),(1112,1035926881885814886),(1131,1026942225639678146),(1132,1040440377856114857),(1133,9664077871),(1134,932353985255563403),(1135,12322934001327489499206),(1136,103366643826715),(1137,1094498968694874259),(1138,14462706746241732370438),(1139,222109201236019),(1140,86869472190497),(1141,106393368057717874364260432),(1142,13893189833),(1143,1044962120431952007),(1144,116009685147786),(1145,8965991420966902775942),(1146,3383655),(1147,29319698112917294823981078),(1148,14497276099),(1149,8966135536155247419546),(1150,7158160946752088260742),(1151,87421510426759),(1152,126451421356128),(1153,3383583),(1154,2629919),(1155,1445673074652561430),(1156,1026940026280878283),(1157,1364715488643178534),(1158,2398346975798534291481),(1159,932354531118497878),(1160,126454038577241),(1161,69518842983037269615321177),(1162,2629935),(1163,19647258394216945615585302),(1164,129206509478033),(1165,10201464921),(1166,3547423),(1167,1950094376537817120),(1168,3449209),(1169,47152571581492864467042329),(1170,1445722008624889912),(1171,36573843362457421347078166),(1172,109413756493959),(1173,118208171556999),(1174,837722313356206107),(1175,1094503917638443206),(1176,119311240405144),(1177,127243907148985244444270679),(1178,118209782210714),(1179,11437526296992653131814),(1180,36573843362462369485094944),(1181,8412692696941886718105),(1182,118211527385238),(1183,3383599),(1184,3023207),(1185,118211393175687),(1186,851282596369686674),(1187,1697910392007360544),(1188,299615645461932312132019552281),(1189,36574286124865180886564896),(1190,10738720915),(1191,12986944725439260139551),(1192,1523832),(1193,4706091024657320857554778139656337),(1194,36573843430029008950460454),(1195,36574286196931022469922886),(1196,1523824),(1197,8929070911221921120426),(1198,36574286196933771651383344),(1199,15436562534),(1200,1035907085978312785),(1201,819741997962543137),(1202,36574175493949131160223792),(1203,68915671629080378624622727),(1204,134702725243050),(1205,127008761110703),(1206,103914385440826),(1207,8412670175645416308881),(1208,19647258394225192691089440),(1209,1094475876802961555),(1210,118208171581593),(1211,12987485162342346924063),(1212,113813212455110),(1213,127008761389254),(1214,73450766883216111613165715),(1215,7896048724099449626710),(1216,117581244339748101828427814),(1217,299615645646426766220475121711),(1218,6752269527285920596103),(1219,3514721),(1220,2892097),(1221,129205167005742),(1222,842273746773524627),(1223,240188176272891670371462545434),(1224,707150362641645626),(1225,1040449725382910154),(1226,1396217593001721878),(1227,36574286084320138514333728),(1228,240186664156269352916145717279),(1229,19647073926779507122053142),(1230,2810167),(1231,16926990787607296603275286),(1232,3449175),(1233,26599578134303431016529942),(1234,26599578080260235488083990),(1235,3383639),(1236,3088727),(1237,2547999),(1238,14942159963120948469778),(1239,1040432131183337622),(1240,117659958714422),(1241,2892119),(1242,102815075917963),(1243,14315123807345938333762),(1244,8929282598548362723501),(1245,69823436044572409723961478),(1246,133606032556210),(1247,16309330098),(1248,103366643826827),(1249,29319845722916825407553568),(1250,7932924192900087103622),(1251,842260551895662682),(1252,8670811988390934077609),(1253,102815008735371),(1254,14430003350),(1255,1062978718233223343),(1256,1094504467595583658),(1257,127005875372207),(1258,3383631),(1259,29319698112943136233275424),(1260,1094503917571162290),(1261,68916704772863042170486978),(1262,2941271),(1263,1035945575462789254),(1264,1040450275608510671),(1265,1044962120432017583),(1266,127005875364010),(1267,15503745190),(1268,13208413754460270542886),(1269,85768417288256),(1270,100616656593031),(1271,102816149790859),(1272,842274297670213779),(1273,119310904770704),(1274,3481969),(1275,123615100291544634567647238),(1276,87971601817739),(1277,936862532685258891),(1278,102265185378337),(1279,127007553347719),(1280,6494024117452704669832),(1281,118211460325511),(1282,968376734893449369),(1283,12416630957),(1284,1035877396009836583),(1285,1035927975893524519),(1286,103366643761203),(1287,113643491624268673533354039),(1288,1544801199621603384),(1289,102816753819802),(1290,102816082665617),(1291,2028448957264014187361744988487686),(1292,2028404384168011861222355525255174),(1293,842273747041968275),(1294,13872496542762679066649),(1295,34155991763778153507848224),(1296,114363102060679),(1297,1441255788969918496),(1298,83567246254135),(1299,87421443252359),(1300,73450914551752541345202310),(1301,13872496542762075086873),(1302,118208171557011),(1303,10671570967),(1304,13208332681418425950255),(1305,31435871654542306642878486),(1306,129207784136843),(1307,1099011912090706067),(1308,96718529974000387191210001),(1309,13872496541113814548536),(1310,109413219557511),(1311,129205167063215),(1312,299615645461932318730632953888),(1313,711635265403674654),(1314,13086695479),(1315,11843201539279130345497),(1316,19647258430258388293386262),(1317,103915594293418),(1318,12685009069),(1319,11745444009),(1320,1099011914909311159),(1321,842261101919912026),(1322,113647550331341190040584248),(1323,95667175825457),(1324,101716705263788),(1325,3023191),(1326,1585315452715270176),(1327,972895730905194646),(1328,8671005645374336917638),(1329,3449191),(1330,127008023109834),(1331,118211594215559),(1332,8412710712439907877058),(1333,8412710711340798976150),(1334,96768768565387),(1335,8412557569709665632395),(1336,99517681959056),(1337,113259361861679),(1338,968389382498336903),(1339,12416557208),(1340,68916926151810173283926151),(1341,13872496542762007986201),(1342,114363102093451),(1343,1693488158186733624),(1344,129204361674891),(1345,65288746528717261354746001),(1346,1035929630799093894),(1347,11806425149670160793647),(1348,8486326530506415587462),(1349,684626315714240545),(1350,1094477526070509718),(1351,100617260679225),(1352,100617259786279),(1353,1094477526070542490),(1354,12987016787981636993041),(1355,113812742299787),(1356,1058470720626352294),(1357,8412683683694915035271),(1358,12986944727638752886809),(1359,1400655221998616608),(1360,19647110851799450076315670),(1361,819734300642893855),(1362,846824436014648203379881992214),(1363,1022417731398590602),(1364,29319808829440772280672285),(1365,8523413682232025497734),(1366,10551929459065653248025),(1367,1094498968359362743),(1368,968361341193633856),(1369,121509995208909),(1370,1544788004408262688),(1371,29319698144468883111936022),(1372,122407096840658888262115334),(1373,1040449725517127830),(1374,1094490172064940138),(1375,8929070911222122463402),(1376,129207784562893),(1377,87421443293329),(1378,8634112172072002207878),(1379,102815075917981),(1380,102815008792721),(1381,1094477525197996179),(1382,118208171548817),(1383,1040432681274515591),(1384,26296202859679909463449626),(1385,13577312604388730871887),(1386,26599578080272879938953242),(1387,8966176068551893532811),(1388,12987052816778052313120),(1389,1035925232752582790),(1390,500915750973232424705161973518060919259202),(1391,819754099772031030),(1392,1040450275608019079),(1393,1040455771153162409),(1394,1094503917570941109),(1395,129206576603275),(1396,12483543070),(1397,118208238706823),(1398,1445722007819452472),(1399,71032915316044996990574763),(1400,10671570977),(1401,299615645461891771489036132384),(1402,118761685926023),(1403,111225344855148633803726895),(1404,8486331036855090659496),(1405,1089975025887764626),(1406,10551929453568162258970),(1407,289712427268365160154757873716),(1408,13208413754460270772294),(1409,8523332624588779700362),(1410,113652751966364216383176756),(1411,8966176069101918019757),(1412,819738700904136727),(1413,73146911988722182323912850),(1414,11437373169657520209951),(1415,1094492921246490777),(1416,10551785325185745502233),(1417,12215058489),(1418,134156727500883),(1419,1042418959786412277015595376678),(1420,12987052816778589241376),(1421,752181411381821518),(1422,26599578134303431016529945),(1423,1040449725516734599),(1424,12483739702),(1425,819740898450939932),(1426,1445708812874612768),(1427,73450656103665879947215002),(1428,12618009843415447429145),(1429,10738720791),(1430,34155991687204313848217632),(1431,2398324453952576544793),(1432,842260551895662704),(1433,1026942224498704541),(1434,11806353092076122857497),(1435,824258249557745814),(1436,1094504467595583690),(1437,1040450275608436886),(1438,1094503917571096746),(1439,1094478076094660755),(1440,133605831139541),(1441,972895730301067417),(1442,133605830860978),(1443,133605830877365),(1444,64639512227615910957281337215088304154),(1445,1094478076094898330),(1446,851283146058317978),(1447,102816485294234),(1448,11806208971389213605905),(1449,6494033124652764766344),(1450,127008761258150),(1451,8966158069546815512711),(1452,1099011909875818634),(1453,129205167063086),(1454,8966158069548157657238),(1455,71032804635587153480974530),(1456,8670987639222433071242),(1457,8117409653533988520083),(1458,133605831155925),(1459,13892198471),(1460,14832705692),(1461,8486344547104015343750),(1462,1044962121035997319),(1463,968374537145409671),(1464,133603750527158),(1465,133055471313042),(1466,34155991687204313848209440),(1467,1040449725315375251),(1468,15703998523),(1469,15704768542),(1470,8744783628215627874498),(1471,1058449279075868826),(1472,128653464518689),(1473,1094503917571219669),(1474,96722736381154319414001696),(1475,87421510426771),(1476,1058448728716075162),(1477,119311374639250),(1478,1035927981598785670),(1479,8671005642625087791238),(1480,12654903332112488210463),(1481,1044962122311000233),(1482,128656753606794),(1483,8670987641422597144714),(1484,8670987641421523443850),(1485,1040428282691272873),(1486,103366643761299),(1487,1026940026482221263),(1488,11745443879),(1489,73753441109525380510212277),(1490,7969961822627082592394),(1491,571996609764109550677930729494),(1492,7932816107058786025568),(1493,873796744135131270),(1494,1026938926433222791),(1495,113261912113209),(1496,7932973744041330139274),(1497,11745443889),(1498,11806704430571753766944),(1499,842274846889287819),(1500,873794544776331398),(1501,1026938926433296519),(1502,968361341193633882),(1503,8523413684433464967302),(1504,83569394008097),(1505,968391031765778567),(1506,52780920610863),(1507,968376734960574611),(1508,968361341193633816),(1509,1040455773166624934),(1510,69823878766432928203858114),(1511,69823804979453883109982342),(1512,129206508937297),(1513,11031603344631304355874),(1514,15975389310327646928934),(1515,102264380407942),(1516,118211393167510),(1517,1445686270402904102),(1518,12618117929806504124441),(1519,102816283967645),(1520,1040455769877831815),(1521,963870386017198219),(1522,7158165463547197513866),(1523,1035927976296177703),(1524,96722736381093845670412320),(1525,1360178899908419626),(1526,86867928891425),(1527,716156463526002778),(1528,86871083188271),(1529,6899906538517589876886),(1530,129207784546474),(1531,79172354039855),(1532,113259362254895),(1533,58639839069350577686372486),(1534,710614156725252678529719926816),(1535,113259362132049),(1536,1058449279075852435),(1537,12617969311018801094687),(1538,113260301385775),(1539,1089970077414260850),(1540,837768498281513018),(1541,846779545692659851),(1542,130307833036971),(1543,810742502202261534),(1544,98967590600768),(1545,6899893027719043416128),(1546,824256600088977543),(1547,102815008759955),(1548,918845935957803149),(1549,12987016787981905428497),(1550,36574286124867380446691360),(1551,842260551895662656),(1552,102816082665626),(1553,8523328098446211088519),(1554,122407096840666035289055259),(1555,1094503917571063974),(1556,79171347496993),(1557,1094503917638443174),(1558,102816753819818),(1559,12987016787981637378080),(1560,101716571013289),(1561,842271548085887126),(1562,15827815375333176377361),(1563,8929066404873380405418),(1564,121510397894802),(1565,129207784399021),(1566,129207784300717),(1567,123323051700608133906350132),(1568,716157561896435770),(1569,100617126535303),(1570,532370741000900062143799582873),(1571,702645111263797276),(1572,83569394008153),(1573,36574175471427282584936465),(1574,102265051127866),(1575,968361891486474387),(1576,73450730012249808406995078),(1577,118210050646163),(1578,114912791191690),(1579,64986920911189875237208202),(1580,113259362074671),(1581,102816485359786),(1582,96768768680071),(1583,127005338452103),(1584,56523923687580201645129758),(1585,1058470170803527855),(1586,1058448728514551943),(1587,65289927304997658451706002),(1588,127005405601927),(1589,113257751109663),(1590,96768768532615),(1591,26296534923593984359268377),(1592,129758144512139),(1593,12987016787981905813536),(1594,13577348635934797389872),(1595,111225640025577860217970735),(1596,134705611301043),(1597,16241639454),(1598,1950155949793017888),(1599,15638143161),(1600,1094503917571219657),(1601,833266547921461360),(1602,127008761045161),(1603,711654509071835169),(1604,702614872478982169),(1605,127008760987814),(1606,69521167570066619963170950),(1607,824246703410593945),(1608,8707921672960638042284),(1609,58639691477383589835980938),(1610,1089997561312190569),(1611,8412589094907057373352),(1612,98967590600824),(1613,1058472370632253579),(1615,711654513434615946),(1616,103366643605651),(1617,968375087236792473),(1618,124806650757288),(1619,8412557571359201657000),(1620,1026919682631073959),(1621,8412526040113757872262),(1622,7490224873471770607772),(1623,511822898926746058105587992600947309428764),(1624,123615100178952994481725446),(1625,1090000867968204970),(1626,63774084003459423694700569),(1627,1089995916675768490),(1628,927841589400092719),(1630,1094477526137757831),(1631,68915671629080378624761991),(1632,1040434330542137483),(1633,8634121186418619629703),(1634,279794095952431733781381193750),(1635,7932973748439779303562),(1636,100617059377297),(1637,968376736571383955),(1638,69823878640316744065187990),(1639,4464580488031405129753),(1640,8375664084311025746090),(1641,102816485359770),(1642,1053941280395296874),(1643,846779546028318867),(1644,1026919682631098536),(1645,927840490828922958),(1646,8486430115490425069607),(1649,118761685925911),(1650,16242032718),(1651,98967590600800),(1652,8486186877128538316823),(1654,837756401773658159),(1655,86871083008047),(1656,1035927977906790439),(1657,11437373169657520111647),(1658,3427974836415235819003942357270562),(1660,129205167055017),(1662,1917024),(1663,571996609764109550677863374870),(1664,1099011915513651410),(1665,103916399558752),(1666,289712426013869455805281026054),(1668,1022419930287661190),(1669,10603937825),(1670,1044962121572802695),(1671,819734301381173264),(1672,96720780832567248749453344),(1675,16241262699),(1677,113256207958097),(1679,34155991763780352463994912),(1680,8412683683695116361863),(1681,279803768724178326555694850080),(1683,123314123386407213708361757),(1684,1916995),(1686,16617317571321613030285861654378921990),(1687,927827294809350172),(1688,927843788423381039),(1689,4316911943906366947368),(1690,927843781712404511),(1691,100616455241785),(1692,963870381855465495),(1693,7674768860558251925640),(1694,1982698),(1695,8523328107792261324935),(1696,8117346603139205382289),(1697,86871888846983),(1698,8412557571358463312011),(1699,6863008500583537827867),(1700,7674750846159474008204),(1701,66498483964537087903039633),(1702,55617266144289887205113992),(1703,8117382631936224346265),(1705,1916987),(1706,65289927079803932852248712),(1707,1094503914618151085),(1712,8634098644228005576842),(1713,1917040),(1714,13208332681419566997542),(1715,6973711525362110013470),(1717,6715425585332478287929),(1718,810742502202245148),(1720,1040455773166362759),(1722,65288783422209257534333078),(1723,93698687838172068329078806),(1724,8375668589010365948038),(1725,927828391167139870),(1726,7600900817820719300686),(1727,1026919682966642856),(1728,1035914782559559727),(1729,15704998008),(1730,128655343992862),(1731,113260301778991),(1732,1917048),(1733,15705358438),(1734,8966144558197707735208),(1735,83570400698401),(1736,83569393541151),(1737,1982650),(1738,711652310518341665),(1739,12483493912),(1740,16241590296),(1741,98967590600794),(1743,1035889492785487943),(1744,927825092632322126),(1745,837753100084912186),(1746,106393072869272050417238048),(1747,12987435652984156684320),(1748,702645112270495777),(1749,846779545692659869),(1750,15704998000),(1751,127007485648977),(1752,102266662387880),(1753,8154384211972057038987),(1754,119310770569368),(1755,1022435325195247754),(1756,968376734893449351),(1757,1040450275608486038),(1758,1058470170803527819),(1759,7158178969948368552070),(1761,13825949774),(1762,968390482211307670),(1763,1058467422225785007),(1764,837701418608730139),(1765,111225640025575111036100625),(1766,1035937327380496551),(1767,56826413405898192911548474),(1768,1040455771018895529),(1769,71032029768737871476441222),(1770,963853890657984601),(1771,702640713217220636),(1772,108861315620945),(1773,1035927977369919527),(1774,69822624248208381566926986),(1775,8486466158036507517062),(1776,113259362320431),(1777,87421711687819),(1778,7158160953350030549130),(1779,7158160953350030573706),(1780,702640713217318928),(1781,1067478468093370536),(1782,1884256),(1783,12483428368),(1785,5866771760855215292512),(1786,1094498966211584147),(1787,8634040080387332194393),(1789,14362214489),(1790,117660227149882),(1791,65977207988253),(1792,15704260667),(1793,15704997984),(1794,58639839069352228094664838),(1795,13208765039629923311714),(1798,299615645461891771488432029721),(1799,4665330586742711273958622269661216),(1800,86871619936289),(1804,837753100084658209),(1805,73450729886136376067539078),(1806,6752224489640446550161),(1811,932341339932147846),(1813,601707774764319385980985639051),(1814,40379641270664472124119984465029185670),(1818,1982528),(1819,1916992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576111 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd822e4c907070d 0xc64230825b053e 0xc8414fc4bf0636 0x21040d689168633) (w 0x1e4c1b482a1054e 0x87c344876d027a 0x3643f883670632 0xc6625f831d097e)) (q (w 0x12fc18c831d06c1 0x23c436b8aae8633 0x99413386d30442 0x12fc14f8d1708c3) (w 0xa7e18c82671196 0xc66082810d0d51 0x204225fcc871069 0x1dc2344c82b066a))) (q (q (w 0x209a3f8c845035a 0x17b2465c89d02a2 0x203442188d5066a 0x245e6c888369087) (w 0x2c2a643cb890239 0xa62585c23d04d6 0x325429f4c9d8562 0x233429086a7118e)) (q (w 0x26dc31b863509a2 0xf8445d886709b2 0x2354225887d08a2 0x1204237453f8886) (w 0x1a9a237c4b70972 0x67428c85170886 0x1141f880988903 0x9a42bf40458762)))) (q (q (q (w 0x107c33a43f18816 0x18de55a84b48c6b 0x19d64fa82b10b29 0x1f940d181cd1891) (w 0x160438b889d1852 0x34f45bf8e3514ae 0x1a12353c15906fe 0x160c44785bb1256)) (q (w 0x23440d187e5039a 0x1a9c2e5819d0e42 0x34f45bf870114ae 0x5641bf8e350b02) (w 0x129403445bb9b26 0x1a645485e5075a 0x3400b865710a1 0x95c523801e894b))) (q (q (w 0xb6c6e280371626 0xb6e1648ca1018a 0x369428c83c51bb1 0x80c3388b33130e) (w 0x379c27c82e504ae 0x366452b82db03ca 0x6a40e781cd1c6a 0x1a428484a50346)) (q (w 0x16ec69e8b7f04c2 0xdfc0ac836506c6 0x172c6cd40699b26 0x20467242db980e) (w 0x18b444787d7094b 0x3832284c0d90b96 0x33e469e45bb89ae 0x2a7c49b46579b26))))) (q (q (q (q (w 0x1c0616486a7866a 0xf6c1b088d5101a 0x22b40dc81ff06f2 0x99c15082a719f2) (w 0x364c69e8121040e 0x30f465b8c368fcb 0x33e43f28c9710fb 0x34f41338869117a)) (q (w 0x99c43e47e59b26 0x21f669e8d9305b6 0x4841118c9512c9 0xb1c2c0833507ea) (w 0x20340b08685054e 0x28fc46885e511aa 0x25a41ed8365173a 0x195c43e81ff06f2))) (q (q (w 0x364c13387e50f2a 0x19c21fac8ad1a7a 0x17b427f8721186a 0xcd43b7819d084a) (w 0xf6c1b2880d02b2 0xfd408e88ad113e 0x23441bc81ff03f6 0x142a1edcd9311aa)) (q (w 0xe2451c82b31b96 0x1adc358867313ea 0x1a43b784ff1836 0x72c22d85bd127e) (w 0x1e5445d87cb0e42 0x954135842500d3 0xba446888d507b6 0x22b444f8d3d1b26)))) (q (q (q (w 0x1e541fa811d0c42 0xfd421288ac8567 0x164c209851885d3 0x19c42ad89f5130e) (w 0xcec2f68b2d0cde 0x1a40e5845b03de 0x15a446a82e90e42 0x1884456889f10ce)) (q (w 0x9543ca83f5023a 0x234469e8d9304d6 0x16546ee8c9480d3 0xba439043db90d2) (w 0x5841ed82e988b6 0xcac4ad8365173a 0x27d41c4838b06d2 0x22b435b86b10ce6))) (q (q (w 0x1e541fa811d0c42 0xacc46880691b26 0x1e5417488ac8567 0xdfc6d542e991a2) (w 0xacc174851887b7 0xf6c3b784ff0386 0x227c6c9879500d2 0x164c4684069915a)) (q (w 0x32b42be82b38b02 0xe241b48d3d1b26 0x1adc358867313ea 0x5b40cb86210a32) (w 0x227c1fa811d09fe 0xba645680690372 0x106c24580a3142d 0x5dc0ba807500f6)))))) (q (q (q (q (q (w 0xf8448186230332 0xe244e186690cd6 0x28e0a284ff0372 0x2e746a18a7d0d09) (w 0x110c051836906ca 0x364c0b684a505d2 0x227c45d88670f96 0x65c1fa811d0c42)) (q (w 0x223a051c8ad00d2 0x13dc256843f079e 0xff448186a30332 0x74c09c4175887a) (w 0xb4447858302ef 0x10fc39083cf0062 0x19a41c5832b00de 0x12943b7862102ea))) (q (q (w 0x5d6456889f0372 0x1c843a3802d02ed 0xcac06c8509087e 0x24741c5819900de) (w 0x5d428b86b70ce6 0xd945ce813d0d0a 0x12946c9837f0c42 0xfac456889f0372)) (q (w 0x47404784430ede 0x28c3b7806907ea 0x256c39c8d0882eb 0x25a4293836511aa) (w 0xe2c15985e50af6 0x1adc358867313ea 0x188469e81750a32 0x1a40dc83f5023a)))) (q (q (q (w 0x28c3b7837f115a 0x3444dc41759b26 0xec0e987ab0266 0x1c843eb8747111e) (w 0x66403780d90a12 0x1a142de8ce51206 0x2e7446888d5085a 0x34f41f5808f06ca)) (q (w 0xfd408e8621113e 0xdfc45680690372 0x23e6c980a30ede 0x223c0cc80e31109) (w 0x6c5018829136e 0x10e4342845519ca 0x143c1f58b9d11a2 0x13f427d808f0886))) (q (q (w 0x22ec43387cb09e6 0x6e41fa811d113e 0x1dbc1bf88ad00d2 0x2342047cd930146) (w 0x23c0ba40a38a7e 0x27fc4ab88c6811f 0x2842f281e50b62 0x17ec29085750766)) (q (w 0x1aec1bf843d087e 0x19fc3b7807500f6 0x15a427d84ff0cf6 0x21a445d88670f96) (w 0x1a41fa811d113e 0x34f46c9808f04d6 0x339422a84510886 0x235445688d10896))))) (q (q (q (q (w 0xc844f68baa82eb 0xcfc1038747064e 0xe2c42182990656 0x235443486730c0e) (w 0x28c0ba851682ef 0x34f42b486b70d8e 0x28e45680690372 0x210c14c8ca71521)) (q (w 0x19cc30381770716 0x47431088bd0146 0x22b403481b907ea 0x23c130826b04aa) (w 0x28e4688d3d1b26 0xe2c4218ca7151d 0x5d645e867302ee 0x223c2a683d11375))) (q (q (w 0x132c2688551192a 0x1adc371851b0b2a 0x24fc14c820702ea 0x20446a8ce50b7a) (w 0xfd408e862110d2 0x95445680690372 0x364c047826104d6 0x38d405188d11a7a)) (q (w 0x188451f87ee80d3 0xa9c69e8d931c6a 0x79405085fa811f 0x11fc0ea803b0cfe) (w 0x30641d8809b0132 0x1d403d843d1232 0x109463d83d916d2 0x1154225872119ca)))) (q (q (q (w 0x1f2c221845108b6 0x21a445e88bb10ce 0x1a451f811d115a 0x34f46c9826104d6) (w 0x2fac0ba409b91a2 0x14642de86b7127e 0x13e445688d10136 0x1a451f811d011e)) (q (w 0x364c130826b04aa 0x26e71a88d51a7a 0x23d44c3853f0a2d 0x210a050c6690ce2) (w 0x1adc339838b0e72 0x1a1429384210902 0x15f42bd88d500ae 0x176c1b28b9d11a2))) (q (q (w 0x23c27c88ad0bbe 0x34f40348a3f023a 0x26e71a809b1b26 0x19c405089870a31) (w 0x149c62f86848143 0x2dfc133857b0de6 0x149c69f8dd28147 0x7920bac57b0afa)) (q (w 0x9ac1308cd913da 0x109463d84a502ea 0x28c08e82c10586 0xcfc406874713e2) (w 0x2841c5832b066a 0x176c4688e3511aa 0x364c047809b0bbe 0x21a445e8d3d0ad2))))))) (q (q (q (q (q (q (w 0x67403484f9115a 0x1e1c1ed876080d3 0x294a047c1b5037e 0x23c38b8d0b144e) (w 0x34f413380690b96 0x23e71a81a91b26 0x364c1bc837d05b5 0x1ffc18e808a8137)) (q (w 0xd8416483170d4e 0x33e409082070136 0x34f40478e3504ce 0x172c45088931b26) (w 0x34f46c9828900d2 0x364c1448d3c811f 0x8842938c3c8143 0x6ec1c540a3994e))) (q (q (w 0x59c1ed86690ec2 0xccc597830f0f0e 0x48410380a30ffe 0x195c04d83610592) (w 0x99c03485cb112e 0x23c6cc8d931a7a 0x29a2047ce350142 0x286098813507ee)) (q (w 0x224a051c0df1989 0xdfc42c41359782 0x5de158889c82eb 0x67662a84370a99) (w 0x18d41d9819b0069 0x31642078435007a 0xff40ce89ff19ca 0x16542c085510afa)))) (q (q (q (w 0x27d433489d50b26 0x5dc1c4889d0cde 0xda469e808f023a 0x8741ae8e35026a) (w 0x1a42e589c70136 0x112c449403d9b26 0x172c22189ff19ca 0x22744e3803d00d2)) (q (w 0xf603485cb1b26 0x149c2ee857b1a79 0xf66c9835d007a 0xe20cdc45b1139) (w 0x11c69382830c1a 0x22742c9859507ce 0x66c28d8519090e 0x19c44fa8611130e))) (q (q (w 0x6a438b83890cde 0x2fbc0d28893144e 0x6c0bb803d0236 0x225469e8569138e) (w 0xda4047811d109e 0x1a42e5837f0ec2 0x26c1188d931c6a 0xf65f781a68073)) (q (w 0xccc2ce8a7b1141 0x379444087ff18de 0x172c42881a7177a 0xac41c4866d1242) (w 0xf46cc8135113a 0x34f411e803906ce 0x23c08e80690b96 0xe66c98e3506d2))))) (q (q (q (q (w 0x135c53d859b0969 0x24d444088a1067e 0x69c06c80bd15f6 0x248433489a706b6) (w 0x366409a83890cda 0x47401c817706d2 0x38d403485cb011e 0x3dc58540bd9b26)) (q (w 0x2f401e8c17034e 0x172c69e803906b6 0x302a01ccd9300d2 0x161c14940bd84d6) (w 0x19c4f682c30e9e 0x225c0398ce5077a 0x1c5c08e803d02b2 0x34f405e87b9144e))) (q (q (w 0x1a42e5808f182e 0x364c01c836105a2 0x1344263888080cf 0x132c09b88a1005a) (w 0x5de51c88a08237 0x46c54a86b70ce6 0xb9455f82fd113a 0x6a41b080670ffe)) (q (w 0x2fbc0d28e351126 0x1ee45138717023a 0x305c69e8039017a 0x1a42e5808f1b26) (w 0x31646d7889880cf 0x24fc4c381730a36 0x5dc08dc6690ce2 0x22620bbc717055e)))) (q (q (q (w 0x2cb444085530daa 0x228422d833509a2 0x6a40bb84cb113a 0x69471a82af1126) (w 0x289c38b811d17de 0x19c12a8c170f72 0x364c69e8039017a 0x5de03485cb011e)) (q (w 0x66e1a183411b35 0xd7c0bb87ff0646 0xf45f7806704c2 0xe405e80690b96) (w 0x2be201ecd931a7a 0x3794666808f194e 0x9844288039017a 0x172c44b8d931a7a))) (q (q (w 0x8644e3406780d2 0x19c6198363063e 0x1a42e588511bca 0x364c69e8039017a) (w 0x225c0fc896680cf 0x19c5ce87b9020e 0xe405e80690b96 0x32ca0bbcd931a7a)) (q (w 0x366c2c38be5044a 0x2e7416887b902ee 0x172c428806706c2 0x34f401c80bd00d2) (w 0x2f6c36040679b26 0x119a0bbc1350666 0x226436a83d316e6 0x5dc06f820b1102)))))) (q (q (q (q (q (w 0x227471a8135198a 0xd945ce82c9138e 0x364c047811d06c2 0x1ffc01e8d990072) (w 0x5de03485cb00ce 0x112c0cecb0319c9 0x31244c3851b0886 0x38d436088930ce2)) (q (w 0x21440d281a9113a 0x23c08e80690b96 0x36646c98039017a 0x19c3ff8d3d007a) (w 0x3272141c0690b96 0x6a471a86c1122a 0x3664047811d034a 0x172c03387ff007a))) (q (q (w 0x82c0bb825500d2 0x19c3ff808f023a 0x172c44e80690b96 0x172c141889900d2) (w 0x269c594417780d2 0x1b0466286690b3e 0x23c08e889d1c6a 0x19c3ff803d1b32)) (q (w 0x5dc5de888101b2 0x364c69e8039017a 0x172c44980690b96 0x172c09a406780d2) (w 0x69a09ac03d00d2 0x19c0bbc15f1942 0x19e01c8d93026a 0x110c225819d1131)))) (q (q (q (w 0x2284624851b15e6 0x22742f68671130e 0xcac01e80bd10a2 0x19c71a813502ee) (w 0x172c047811d0072 0x224c6c98d3d00d2 0x24201cc0690b96 0x17b444e403d8126)) (q (w 0x172c71a808f023a 0x59c3348d0b00d2 0x47410580390626 0x1ffc71a8335011e) (w 0x2272033c0690b96 0x132c57940918aa6 0x34e468584c7113a 0x228419a806701b2))) (q (q (w 0xe463d808f023a 0x1a42e587ff1c6a 0x13442ce85c280cf 0x10fc6724135961a) (w 0x172c44984430896 0x81c64e419d80d2 0x11c2a882790a9a 0x164c2ca848709b6)) (q (w 0x261c0ce8519129e 0x19bc338893f13ea 0x2fb419a85ed0cd2 0x213c2b488931142) (w 0xe463d80690b96 0x47471a82b11a7a 0x1ffc0338899011e 0x172c44e80690b96))))) (q (q (q (q (w 0x342c48f406780d2 0xecc19a89e90d8e 0x47410582b100ce 0x38d444e8039011e) (w 0x228403485cb0ffe 0xa0e03485cb1132 0x248409a890f0949 0xe2c334866d02ce)) (q (w 0x224c4508bed066a 0x19c3ff803918f6 0x1a42e5889d0562 0x14ec047811d1c6a) (w 0x308c3dc40678506 0x86c666898d049a 0x2a7209ac89703f2 0x2940a9898702de))) (q (q (w 0x664338807500f6 0xcfc5fe838b0ac6 0x29626982b10362 0x27c404d8c010335) (w 0x172c69e87b9026a 0x26e6c9806700d2 0x15f42c3819b1999 0x34fc04d826b0816)) (q (w 0x19c44b8d3d1b26 0x1a42e5806f0e2e 0x23c08e808119ca 0x259a04dc03918f6) (w 0x149c0648c3b0336 0x225c69e8d930136 0x1a42e5889300ce 0x110c1d98ab68137)))) (q (q (q (w 0x1ee42058ae70882 0x26c06c80fb01e2 0x13445f680671a7a 0x1a42e588931142) (w 0x23c08e808119ca 0x29209ac03918f6 0xd3409a8d9901ba 0x31ec047811d1b26)) (q (w 0x224c44e8e350072 0x29603485cb1142 0x112c0ce890f19c9 0xe2c3388987129e) (w 0x31ec19f84dd1c1a 0x38d444e82b11142 0x224c5f6808f023a 0x29403485cb0072))) (q (q (w 0x366407f809a8073 0x19c05288810072 0x22201cc0690b96 0x1792033c2a70562) (w 0x1d02034c5390a6e 0x23e3c788a70366 0x1cf43c481b1122d 0x18b43a0409b9c22)) (q (w 0x22643c78889114e 0x3766ea88aa814b 0x22aa09ac7031149 0x15ea0a9cbff089e) (w 0x1b4440e416f84ce 0x17b40cc87928337 0x327a0cec673123a 0x3362141c9af0cee)))))))) (q (q (q (q (q (q (q (w 0x12da144c2411426 0x17642d6429381be 0x1544f28dde8567 0xb464bc84408583) (w 0x2d6451b82890651 0x2d2c549828705ba 0x2a3216dc2490186 0x1042172c0330062)) (q (w 0xdfc64f42e9800e 0x18ec2bb863306ce 0x41c168844105d2 0x2400382dd021a) (w 0x355c652431d85ca 0x86465e8577185a 0x16aa18fc2dd0652 0xba42b4831f00ba))) (q (q (w 0xb7418e82d10882 0x1f543ba42e985ca 0x16ac2dc85d914ee 0x11944d1431d85ba) (w 0xc145098249027a 0x236443f834b09ae 0x21d416e831d0dae 0x6c44378a8d01b2)) (q (w 0x21fa18fc7371062 0x336c46c88770b76 0x2a4c5a58a13050e 0x19a44818aad027a) (w 0xc7c090811d0bda 0x1cdc43787830362 0x2a3407d810d020e 0x32f419582e505ba)))) (q (q (q (w 0x327218fc83110f6 0xc1412a8a511216 0x355c66d4321985a 0x21dc43f85530642) (w 0x81c43d8cbd1062 0x89410f811d0432 0x1be2190c2e9063e 0x154c2e0825517aa)) (q (w 0x16c42ec887f0c66 0x21dc19086d70b56 0x81c10f8225023a 0xba443d8831063e) (w 0xba616e8cbd0656 0xc7e17480c910e5 0x1b3c180837d1955 0x92429186bf0f62))) (q (q (w 0x26bc120887514a2 0x2742190c31b05ba 0x21e41308b070522 0xc7c19083051956) (w 0xc7e43a82e90482 0xc8650d82871941 0x97c14889d110f1 0xba419087b10d9e)) (q (w 0xa4616e831f0646 0x336c1848e0512d1 0xc8c42482e90522 0xa4610d82dd063e) (w 0x1b3c1be837919b5 0xa4410d824911e2 0xa4616e831f0646 0x1f8c1c48bb30239))))) (q (q (q (q (w 0x6b40cc89030cd2 0x35f40b0875d0f06 0x286c1b387b1027a 0x6b606c883105ba) (w 0x6a450081a30e25 0x25cc394878287b3 0x25c41ec87b11bca 0x47437f8adb0562)) (q (w 0x6b412a835d08c2 0x21ec42482e906d2 0xc7c19182071062 0x1ec2148c29105ba) (w 0xa441f0c9c11942 0xba416e831f0646 0xc7e26b89968523 0x1e0c2d8886f0362))) (q (q (w 0x1ec46f282db020a 0xda441888751092 0xfae43f82dd07c2 0x1e0c0cc8ab910e1) (w 0xfd606c87af108e 0x42c43784d7096d 0x8441d9863f07ea 0x14ec46c8903134e)) (q (w 0x25c436b86690042 0x47418e87e30562 0xfac5db826b07b2 0x91c126873710fe) (w 0xa1c66d82310686 0xc040d6825506ba 0x36419583e106d2 0x20c41488a8d0da6)))) (q (q (q (w 0xb74186887510f6 0x10bc52e41ad85d2 0x1a7c4d386730d56 0x176412484650966) (w 0x299400f836907aa 0xd2c0fe831d0dae 0x1b4c36782fb01b2 0x159c2a589de8423)) (q (w 0xa461a180ff194a 0x4421ecc2111ac5 0x1b5c53283d915e2 0xa441a581fd063a) (w 0x16422088ed0766 0x110c1ae828704d6 0xbec36982dd0a3e 0x13fc13e41118d9e))) (q (q (w 0x1df441a8757106e 0xdf41488210863b 0xac42c985810afa 0xecc02b88ed05f6) (w 0x57418e819d0dc6 0x58406c813d0d9e 0xb741b382a5023a 0x1e4a0cec6d30656)) (q (w 0xc740ce8387120e 0x58402b844105ce 0x4441b3813d02ba 0x1b3c1b486d30656) (w 0x36416e851f0886 0x1f8c30985188223 0xa9c536811d178a 0x1aac33484430712)))))) (q (q (q (q (q (w 0x1e2427f8518833b 0x472108c671130e 0xe243f182a714da 0x1e4c11587870422) (w 0xb9c0ce89030332 0x4f422186cf06d2 0xc720cec16102ba 0x5740b0819d05ce)) (q (w 0xb7428f8443027a 0x1304557419d81b2 0x84622085e90dae 0x16ac47d85391955) (w 0x1104108821b0a8e 0x2a4c56b828700b2 0x1b3c16e8111033a 0x67665289bc8223))) (q (q (w 0xb7454982870512 0x16aa108c3010482 0xa4616e822b8bb2 0x151c65286771509) (w 0x84402b84410522 0xca419182410602 0x44616e86cf0222 0x14cc0f485d905b5)) (q (w 0x151c5ca42fb8222 0xbec66b8b071c36 0x7a416d8305194a 0xc8c12081110a66) (w 0x78a17dc2dd0652 0xa441cd8b4b076a 0xb7419482fb155e 0xe6c55742fb8222)))) (q (q (q (w 0x328418ec1e503d2 0x15dc2f443d98c66 0x118410d826f07c3 0x329450d8db70da6) (w 0x7a416d83090642 0xbec1ec82910a66 0x148c1f043eb8222 0x29ec39843e184de)) (q (w 0x24843348387108a 0xf821fac6271206 0xc241f5831b0faa 0x7a416d8a1b0642) (w 0xf6414885331b6e 0xba40d6811105f6 0xca41088b4a8223 0x2f720d6c2dd0646))) (q (q (w 0x24942f642118be2 0xba64b7843e8523 0x283a17dc5e306c1 0x34dc57943099242) (w 0xfae5ed85ec87c3 0x15b2209c4d10a2d 0x2ff40cc441b8772 0x10b62308322884b)) (q (w 0x41c3c881b11639 0x2d5c4d7801f1bee 0xb6c36b81e908ca 0x233c3a18a510492) (w 0x10b41a08305107e 0x1b3c3198775027a 0x7fc45a8d3d1696 0x37dc25a42db86f2))))) (q (q (q (q (w 0x5140cc442f9116 0x10bc3e6889b0f22 0xe1c3348903134e 0x1d0c1bf876b0376) (w 0x233c369832b0686 0xa1c66a83690436 0x34f41ae81ad01b2 0x10e6232883f000e)) (q (w 0x34f4227c6d70455 0xd743e082db0872 0x10e42ec82488873 0x20408844399a7a) (w 0x584083801888cf 0x19a448181990f22 0x6ec06c8a1b070e 0xd0c1208743151a))) (q (q (w 0x34f4549813d0656 0x58423387908903 0x32f41918a1b0032 0x20fc66a876b0902) (w 0x10e4549837d06fe 0xda416d8d3d023a 0x84c1be8cd48873 0x10e416d8d3d0da6)) (q (w 0x5840ae8e2a8903 0xa0c668448b9a7a 0xed40ad815f0dae 0xa3466a42839a7a) (w 0x6410f8c31053a 0xd74240848b0506 0xa0e21c82db116a 0x269c1248465085d)))) (q (q (q (w 0xe1c4cb86690b62 0x233c3a181b11bee 0xd0c3c88117107e 0x33546f2832b0512) (w 0x36412d826508c2 0x10e414181ad1526 0x218445a8d3d06d2 0x32d41f7428385b6)) (q (w 0x222c6fb87910362 0x45c46787431bca 0x84c1a1883f151a 0x22d412d842d19aa) (w 0x18cc36782db10c2 0x34f41418b4b027a 0xf6407d834a822f 0x472144cd3d0d9e))) (q (q (w 0x34f408b83ef88ce 0x18ec622834a885b 0x57c18e82250dae 0xa24546842d0f22) (w 0x7e43678b4b05b6 0xa0c31981170eea 0xf6419141179a7a 0xa0c3678117197a)) (q (w 0x1b3c1ec41179a7a 0x286c190826e8507 0x2abc36b81e90442 0x3512144cd3d11e2) (w 0x34f4141835d0a66 0x336216dc21b0512 0xb6c2d588fb0a72 0xa1c1ae86d30436))))))) (q (q (q (q (q (q (w 0x34f465e83230506 0xc8649a863a85b7 0x1b5c19084670f0d 0xd74132811d05b6) (w 0x3c14181170b9e 0x32f436983230512 0x3fc0ea42db9a7a 0x1b5c38b863b012a)) (q (w 0x8fc121821b00de 0xdf47158011023a 0x13c3c3889706f2 0xb6c54989c71322) (w 0xc8c1418289001e 0xd3469e8cbd0da6 0x172207fc1170b9e 0xa263c38835097e))) (q (q (w 0xd344e3899106d2 0x84442242db827a 0xe1c398883307ea 0x189c48189a10cd2) (w 0x170a108c32b0332 0x135c4d38921154a 0xe1c3cb86690cda 0x84439387850efa)) (q (w 0x34f41b4832b0356 0x3ec083837f01fe 0x2a4c09e82db021a 0x45c2e78d3d0c66) (w 0x6ae06c80ff0656 0x278c2f283cb0b15 0x2d1413786d71746 0x1c0fd81ff0b72)))) (q (q (q (w 0x1f52108cd3d05ca 0xb6e1518247033a 0x1c07f831b04de 0x4341ae82111a7a) (w 0x3ec07f8a770356 0xc8629b8dea8423 0x284c3e0828705b5 0x34f400382111696)) (q (w 0x8460d580ff0636 0x99418e81051c59 0xb6e0d58d3d0422 0x91c1268a010e2d) (w 0x1f043c38d9b00de 0x173c0ea82db023a 0xd7407f8301022e 0xa0c1bf81ab050e))) (q (q (w 0x33620eacd3d0422 0x6ec18f419d833a 0x22040c388351142 0xdfc1b485b10ec2) (w 0x135c2668668849b 0x20d445081bb070e 0x11943b08881030e 0x754085824d0492)) (q (w 0xcac08b85cf06fe 0x6741a1836901b2 0x8441418301050e 0x6ae07f8d3d0356) (w 0x366a0eac4090695 0x8463198c2d06fa 0x173c69e83ef0f0d 0x1b5c5a24249822e))))) (q (q (q (q (w 0x90412d8221033a 0x3fc69e81ab151a 0x2a3412082110492 0x45c2e780ff0356) (w 0x31140ea42499a7a 0x57c1088d610c76 0x6b4120824902c2 0x173c07f81ab151a)) (q (w 0x204207fcd3d022e 0x38046fe411796f2 0x20920d5c01f09a2 0x6ac31b40ff81fe) (w 0x1daa0eac7fd1c06 0x1f82108c7550ba2 0x2e020c4c1890b9e 0x6240ba8bed0b9e))) (q (q (w 0x2d62124c82519fa 0x584350424d801e 0xc6e0048c8c85b7 0x2e9218fc1551c39) (w 0x240eb43cb91f2 0xf661d38d2083af 0x325a1f7cacd12fd 0x14b42af4205840a)) (q (w 0x10b60d9862c87eb 0x112217c16114dd 0x23c052404583fa 0x29626e82f6811f) (w 0xb0217bc3ab07b1 0x4142b842c1800e 0x12d469985c28757 0x170c0108d0487b3)))) (q (q (q (w 0x10e60248cf3161a 0x1f02059c0b30231 0x762230c36700b2 0x19cc1c38c13057e) (w 0xa8c23a84b50d3e 0xd9c66984a90492 0xd8c07f8b1306d2 0x34f42ec85ad08ca)) (q (w 0x3640d1836302ea 0x12a408a81a7005e 0xaca233c1a701fe 0x34f40d38467017e) (w 0x29c24e446786c6 0x49418882ef0922 0x135c06f83391456 0x1bbc34f86610c3e))) (q (q (w 0x92c0ce4481934e 0x88c2a685b90546 0x34f400c88c30b5a 0x92c2dc8d8c8917) (w 0x153c2a685ad0a4a 0x225c44c89c70446 0x21e41dc848b0b9e 0x12d41d98465172a)) (q (w 0x362426b8481096e 0xd34124859704b6 0x34f4254815f02c2 0x122e07f87e701be) (w 0xc4a24ec5cf0031 0xe1c33481671742 0xd8471b83690666 0x61c3f380df0916)))))) (q (q (q (q (q (w 0x119e12480ff08ce 0x1be433986c11ac5 0x11942d685b10b86 0xce424084b51c6e) (w 0x34f42cb8d8909ae 0x119c08e834d0492 0x61c07f87e701be 0x57c24e89c688cf)) (q (w 0xe2c15d8d628917 0x13fc28b86b70ce6 0x9242e7876b0e3a 0x362407f87e7066a) (w 0xeb42c585e4894b 0x34f42d68479092a 0x141422b8cf4892b 0x33641b983710a06))) (q (q (w 0x16e44cb8c1d1296 0x1d8438b84950b62 0x225c3db884f112a 0x38dc2688335094a) (w 0x69c0af835d19fa 0x5d425482491586 0x362407f87e708ce 0x127222bcd3d04b6)) (q (w 0x115c0778bef01ea 0x366a22bc46704ca 0xde45278cd50b9e 0x115e22b836106fa) (w 0x269c2d88b150969 0xcd42688669132e 0x74467e8d891a22 0x38dc0d381a301b2)))) (q (q (q (w 0x92469e836906ba 0x115c08e80ff0fce 0x46c51c449588ce 0x13442528717055e) (w 0x3fc3f381750492 0x5842458a27023a 0x3624233845706c6 0x95424a8e3719fa)) (q (w 0xabe2e788c28237 0x7fe0ff83790ee9 0x358c6c484d108f5 0xf4443c85d90bbe) (w 0xfc10e803519fa 0x26fc31d800b0dae 0x47425482491a7a 0x38dc0af845703fe))) (q (q (w 0x122c07a836106fa 0x119c08d836702c2 0x2b0c386411b904a 0x7c4409867a83ff) (w 0xbb420b848d07c6 0x17140ed8233069e 0xc4428b85bf0b86 0x198435586ef0626)) (q (w 0x75425a869f134e 0x75613d84d10952 0x115e45985d1103d 0x19cc1c381d50715) (w 0x134419a84b50d3e 0x217c2e8881283ab 0x12562688c1c88cf 0x127642885cf10c1))))) (q (q (q (q (w 0x92423281d51c05 0x202408d8d8501d6 0x6aa0eac11701fe 0xbb450c41ab8952) (w 0x2bc024802303b6 0x300c25b827b0466 0xe2c57e83130622 0x19cc48e8661134e)) (q (w 0x265c2e186f90dde 0x7542d685b10356 0x115c1248d3d066a 0x3614075811708ce) (w 0x360c07f88090236 0xdf41bc8ca4815f 0x31a41258262822f 0x1de20d5c3d111de))) (q (q (w 0x262420941d59486 0x18fc1dc820e84c7 0x17dc0f68cf30972 0x2b432a8167134e) (w 0xe1c524866903be 0x1f409e836306d2 0xd340408afd0092 0x23bc0f440ad81d6)) (q (w 0x7b629e83be83bf 0x7b60f680b10971 0xdc402480210ca9 0xe1c57e8cf3161a) (w 0xefe339891d0cc2 0x2c14167800103d9 0x17cc33c86eb0ca2 0xbb41b981f10bfa)))) (q (q (q (w 0x2c341c3838b0466 0x240c32d866919e6 0x7b619a80eb0c4e 0xdcc22bc23307b1) (w 0x7b41c3838b09aa 0x240c34f86f90cd2 0x1f441df8ad1133e 0x12960758335028a)) (q (w 0xbb413d823306e9 0x19a41c382ed8716 0x2b444cf8afd1206 0x12ce1bf88e101d6) (w 0x165c25284bf8ed6 0x2bc1a682491a7a 0x38dc07f87e7066a 0x1f0c08d8b7b1b12))) (q (q (w 0x12962e7885f1166 0x2bc1a68249097d 0x2dec6c48e37066a 0x1f0c07f87e70236) (w 0x13da25fc5cf1166 0xb3c28083ff08da 0x7c41ec86530df6 0xdc41b982330c62)) (q (w 0x1be433483870716 0x267c481869f0d4a 0x5143e883bf15a2 0x22cc42f84a5097e) (w 0x34f42cb85cf0f86 0xcd4057834d0492 0x2dec0758d891c6e 0xffe07f87e70236))))))))) (q (q (q (q (q (q (q (q (w 0x12e41dc8081041d 0x18f416780010162 0x8cc318862f0ca6 0xdcc48186690716) (w 0x2b444cf8afd06e2 0x22543db80eb0512 0x213c1df869f02da 0x134467e44a5866a)) (q (w 0x1a7c07583d9097f 0xcd442783bf0df2 0xf6669e8597069a 0x292403e83711431) (w 0x1edc075833507b2 0xf5a1ecc895109e 0x1c5c08e8a1519a6 0x2bc11882b7055a))) (q (q (w 0xffc44b811b1c6e 0xdcc1d78a48855b 0x7be0a080eb03de 0x10e405684ab08dd) (w 0x32c448181670d2a 0x3ac1c5807d0cd2 0xcd41df86f90d3e 0xf62056c13f069a)) (q (w 0x5040f780ad055a 0x5b4252813d027e 0xd341248d3d0b2e 0x3fc3f38335015e) (w 0x46c5bd8d891c6e 0x2b61ff884f0f6e 0x2b40a0c4b30ec1 0xcd4057834d0492)))) (q (q (q (w 0x46c5bd8d891c6e 0x22543db80ff0fce 0x9240a040ad87fe 0x38dc19a80af069a) (w 0x1f9c08d8b7b1b12 0xffc44a87b701fe 0x59c25f84388283 0xd8c1b483870cd2)) (q (w 0x213c0a083bf0df2 0x1f9c6c4833507fe 0x46c5bd8e3701fe 0x165c12480af069a) (w 0xe2a0f7c13d1a7a 0x7b433484d508ae 0x267c57e83731206 0x1be40f7828915a2))) (q (q (w 0x5040b683bf0d3e 0x1edc4278895015a 0xcd45bd80eb07fe 0xd346c487e71c6e) (w 0x165c07f811b015e 0x33f2056c2491a7a 0x1bac2da848d0a2e 0x17142e182390bfa)) (q (w 0x34f42cb86ab0dde 0xd82057c2490716 0x209423b811b8f5a 0x83c29d86d70b5e) (w 0x17d431e830f052e 0x2b400f85970c5e 0xae46b141419a7a 0x66407080e70282))))) (q (q (q (q (w 0xdcc057890302ce 0xe1c1c5836906e2 0x2be0cb816d0492 0x2b6427f884f1a59) (w 0x21e403b8cfd0a2e 0x16c42d586d70f8a 0x170c06c80e101ce 0x240c49089870332)) (q (w 0x2bc334866d0ce2 0x2b400f89bf0492 0x173c44a40af9a7a 0x354c3f380af1166) (w 0x410740af81fe 0xfd42fa863d0bda 0x8e41b883730c5e 0xe1c1c5852d07ce))) (q (q (w 0x196c33485c10622 0x267c31389031242 0x14ec67180018332 0x16b42d785b10dae) (w 0x2b400f82490b2e 0xd3407f87e71a7a 0x50605784cb104a 0x131c5dc85470c71)) (q (w 0x7b623b839b15c2 0x2ee433b8c8507ad 0x4740f68d71168a 0x3643e288790102) (w 0x65c4df82490332 0x34f423b839b104a 0xc3a0f6c0ad003e 0x17d431785ed11ca)))) (q (q (q (w 0x14b41f3823907ea 0x42e080e101ce 0xe1c1b983710716 0x24dc07082ce8003) (w 0x19443188233133e 0x12242da86e50dce 0xdc41b980010a62 0x196c33483870716)) (q (w 0x7b431389031242 0x92469e85970a76 0xd3407f87e702da 0x50405784cb104a) (w 0x5b41b4811a8003 0x358a057c825032e 0x248408dc5c10aa6 0x92405783870cda))) (q (q (w 0x1b5c2d585b11b16 0x40a084771a7a 0x669e80ad003e 0x43e185cf0f6d) (w 0x3fc19a87e68003 0x198c58f81e8815f 0x5062d685d91382 0x1dd443c81691a19)) (q (w 0x108c2c48429087a 0x7c1248581181a 0xd8467e8d63015a 0x235c4c94169904a) (w 0x179404f8b6907da 0x7a436a84cb02d2 0x11dc1ce89bf1382 0x209436b81410b42)))))) (q (q (q (q (q (w 0x7b669e80ad003e 0x1b5410e84cb14a9 0x61c26e847a83df 0x69c22080f910f2) (w 0x5842178461023a 0x33f46b181ef03d2 0x2bc0a085a108ee 0x209436b8249137e)) (q (w 0x7be69e80ad003e 0x13041e989cb03d1 0xe1c336892103de 0xda41bc81170bbe) (w 0x1b5c0a0847703da 0x7c0578d3d0492 0x25ea0a0c825015a 0x31720f6c6d507a6))) (q (q (w 0x96c1c5800b054e 0xa4437c811d0ce6 0x7b46c585530b82 0x358c1b089c103ca) (w 0x2bc4df82490bb2 0x16ac2d88b45104a 0x34f42d784770736 0x2dec0a080ad003e)) (q (w 0x6057816d0002 0x7b63b585cf0ec1 0x16ba0f7c82502ea 0x209469e837f1af2) (w 0x640ae8362841f 0x2b400f820f08ee 0x66412837f1a7a 0x179402e808110f1)))) (q (q (q (w 0x34f408e826f0516 0x83e41281ed06fe 0xfc3bb8179026d 0x8540c387d501fa) (w 0x252c00584cb09ba 0x209469e85b10b72 0x2ec40c3417999fa 0xf4c26584dd098e)) (q (w 0x16ac2f286d702d2 0x1c69e80ad003e 0x112c43c416999fa 0x33f40b4805d02f2) (w 0x7c4df82491ac6 0x96c4308d3d015a 0x83c412837f06c6 0x173c00c8007015e))) (q (q (w 0x40f78b7b03da 0x5e64b78a0282d3 0x20941bf816906c1 0x358a0b4c00103da) (w 0x61c06d84dd084a 0x5a459982f719fa 0x9242e788610032 0x34f4056801f137e)) (q (w 0x2dec07f87e7015e 0x6600081ed03de 0x196c33482ed0621 0x6644cf86271206) (w 0x2eb20b4c0db121a 0x61c07e8d3d137e 0x643db889502d2 0x7bc5bd8825069a))))) (q (q (q (q (w 0x92405780010fce 0x83e07f80ad003e 0x65415f80cf1afd 0x4ca137c1d3012a) (w 0x9bc0be80651276 0x74c01d836106c6 0x1c40408717023a 0x362a0bec0fd10a2)) (q (w 0x16ac6b885b10236 0x34f4056801f0a4a 0x27c0be411b904a 0x5a40c3820f10f2) (w 0x1f9c1a687b7112a 0x2dec0f6837f0032 0x26fc412800103de 0x3fc056801f1a7a))) (q (q (w 0x646e780af0492 0x20941a681ed06fe 0x66c48e370002 0x664768b7d0879) (w 0x5a641288e10001 0x16ac040814116f5 0xdfc69e85d91b12 0x21e441281691c6e)) (q (w 0x29942274141823a 0x2b400f80590282 0x4f41b381691a7a 0x4f43e088250002) (w 0x1b5a0a0c8250002 0x16ac23b84bb03be 0x17142d885510b5a 0x2b400f84cb132e)))) (q (q (q (w 0x2bc1c3866d1242 0x4f41b382651b12 0xda469e81410002 0x92441281691c6e) (w 0x92c661822a82fb 0xde40ce82150236 0x2bc1c3866d1242 0x409e83671b12)) (q (w 0x38dc1b4837d0282 0x34f4124882502d2 0xaca057c0ad003e 0x23e405781e508ee) (w 0x5041b3826502fa 0x2b400f882502d2 0x6000813d1a7a 0x2be07f82dd1049))) (q (q (w 0x103207fc1431b91 0x386440e411b883e 0x1cec06d87fe8283 0x594027819482d3) (w 0xcfc415404f82d6 0xdfc39541658e5e 0x2e4c1258b9a82fb 0x21c40a8881683bf)) (q (w 0x13fc2b541518f06 0x11dc17085ae83df 0x8ae1758654841f 0x9260d4819105cd) (w 0x1e5a137c8e91089 0x1a243f941d583aa 0x210419a88d28513 0xcfc4a4428b9016))))))) (q (q (q (q (q (q (w 0x1cc44268840852f 0x20dc418883d108a 0xace49d8d54855b 0x84c4e482470da5) (w 0x21fc6d08e0c8427 0xade43b887b0e6e 0x31a176c3391099 0x13c0c7436381e6)) (q (w 0x63e1dc84b0809f 0x81c1058bcb1b15 0xefe06c8a48875f 0xabe10582af1415) (w 0x2dea1ebc3351491 0x6a40c483d9958e 0x1b8c339838b0102 0x20942f2858115ee))) (q (q (w 0x1e1a1f6ce370562 0x348c27f8081034e 0xd6c1bf818903da 0xcd426285a507da) (w 0xe400082dd0fce 0x33f471b8d89104a 0x6e41ec43ed9ac6 0x16f40c4c1a90312)) (q (w 0xfb406c831102ce 0xcd467e82c90896 0xe400082dd0fce 0x38dc1588d89104a) (w 0x62441243d99ac6 0x169c4f041899c6e 0x21e41d783ed8dae 0x358c16483d907d6)))) (q (q (q (w 0xb743f38e37066a 0x467e81891b12 0x2e521ecc039104a 0x99447983f5879e) (w 0x2094000849d054a 0x16043e443ff8072 0xd6415385e50716 0x2bd42d282a50546)) (q (w 0x103431c81e6881b 0x81c1ff88790896 0xcd46b182e1093a 0x362416e87e71c6e) (w 0x20940008cfd0312 0x10361ec811d0072 0x336420fcc5d11e5 0x19a45da826504b6))) (q (q (w 0x24dc3538167054e 0x6241ec811d081a 0x127471b8d89066a 0xb743f382d70592) (w 0x14ac41280390002 0x196428c43d999fa 0x10fc06c8443062a 0x12741d883c117b2)) (q (w 0x14ac16e87e70592 0x27c1f68b4109f2 0x467e818907b2 0x2aca206c039104a) (w 0xe404f840d084e 0xffc08e440d87b2 0xfb42068207075e 0xb743f383d9013e))))) (q (q (q (q (w 0xf6641280390002 0x2aec33480d90c11 0xcd436b85a70bda 0x4746b18d89075e) (w 0xb743f382c907fe 0x33f40c48e37040e 0xebe01c88250002 0xbd40128553004d)) (q (w 0xc442e28233056a 0x14c42f6838b070e 0x252c33986611242 0x30bc19a86b70d5e) (w 0x21e46b18d890896 0xb2471b8189075e 0xe400082dd0fce 0xf642658cfd104a))) (q (q (w 0xabc3f3402583b6 0x209401c800105ba 0x146c2c685c4804f 0x197c0b389870dde) (w 0x362449b86a7066a 0x9471b81891ac6 0x1f9c67e83d90996 0x209401c82c905ba)) (q (w 0xc842bf40258002 0x32441b41898af2 0x57c0198b1a8467 0x367c43d42af8242) (w 0x225c2e988208643 0x20dc0df8718875f 0x20c20e0c1c10ec6 0x4721ecc8410896)))) (q (q (q (w 0x112c41343ed971a 0xec0e8813287ff 0x7243688140881b 0x21fa211c8871b2e) (w 0x164c225887718ea 0x30bc4d9818e884b 0x10e658b86da884f 0x44005801517ad)) (q (w 0x31d44a08b00802b 0x1c9c19f8796889f 0xc8c651810b08af 0xafc60744618656) (w 0x235c04e446f857a 0x3346508b630266 0x31843c0837f0f1a 0x26c020846f05ce))) (q (q (w 0xb5c01c447b8352 0x11ee0fd847a891b 0x30b433e8c650261 0xd3414a8625173a) (w 0x1e043c6804316f6 0x10e0678d670a22 0x19f429284091a79 0x28fc28882a105aa)) (q (w 0x2d4a021cd670086 0x335c33e82d58076 0x1444021846f181e 0x26c23d82e71ace) (w 0x3ac51940438352 0x2e4179447b8772 0x20f411b88448173 0xc0c09942379082)))))) (q (q (q (q (q (w 0x51c3aa43038272 0x50e0a1881b028a 0x1ffa0a3c2c90001 0x8fc51f44a59a8e) (w 0x12ce15885928957 0x22ba25fc33f0ead 0x2462844cd8386 0x12fe25f872489a7)) (q (w 0x2165c0e50595 0x322a27bcd3d05ae 0x1384262450195c6 0xf2c5aa450588e2) (w 0x142629183c71902 0x1c9439e81c30e61 0x143e0dd87628a17 0x69a28fc3e5091d))) (q (q (w 0x23cc5c4452794fa 0x2e0c64083b08a7b 0x151e51e8a9a8a7f 0x34f427b841f1951) (w 0x28fc50a82a30002 0x1b2404d441f93de 0x444443455f8352 0x17922b1ce350866)) (q (w 0x44401c456b80ba 0x4722b6c4330223 0x134425845719886 0x6a436481b68aeb) (w 0x2be05780388b07 0x1e5a2c4ce0d0e79 0x2eb20d8c7490362 0x18d421d458b9076)))) (q (q (q (w 0xf3c0068a9b12de 0x6a436481350076 0x353221dc0fb1786 0x126c01e458d8682) (w 0x25c4b780d10266 0xf65a98063051a 0xd406883c509c9 0x2c10c89851506)) (q (w 0xb9c09a858d007a 0x160c01d843b0d92 0xf607d800d0352 0x15aa1e2c2c304a5) (w 0x47221dc5690b0e 0xac450f449b949e 0x1394153857089cb 0x146c35889f50b2a))) (q (q (w 0x124c0868a748ad7 0x257a249c93109ce 0x139e2a8855316da 0x25644a8819b0ad6) (w 0x132c249803d0ac6 0x139c4ac44938886 0xf42af44e792a2 0x139c268856a807b)) (q (w 0x158c4ac89510336 0x110c2afc03d003e 0x1282249c4930942 0x157c0cd856b0996) (w 0x139c4438959007a 0x135c57685ec8943 0xf8408e455f867e 0x30541698d7e87c3))))) (q (q (q (q (w 0xf8415182a51992 0x1be463e82a287c3 0x157c2e28563823a 0x13441f08d97067e) (w 0x10fc4af801f0066 0x116c6f789ff1406 0x2884250803d0336 0x221c4a889590072)) (q (w 0xf62b6849309ce 0x14e401c8a51075d 0xf601e833f8a66 0x18ec06180bf0359) (w 0x66a1f0c2dd155e 0xf44d784938192 0x10ea250c56d05be 0x2a2429185ab0bae))) (q (q (w 0x9b41438001007a 0xe42b682df0942 0x9b62b6803d17ae 0xa1e01e856d0925) (w 0x2f5c16f80010a46 0x124a21dc56d007a 0x10ec2ea44a1807a 0x9b45eb82df0002)) (q (w 0x9b601c803d0ada 0x94426b81371b2d 0x2b8c4d38c2b0962 0x1b6423284990436) (w 0x164c2d4801f1936 0xecc2db8b4116ca 0x2b9c22080190886 0x4742c089590562)))) (q (q (q (w 0x2d1c1f885790312 0xebc44389510026 0x2bc20580390ada 0x148c250401984da) (w 0x15b405780390032 0x164452d84b88033 0x4742d482b108ca 0xecc2978551003e)) (q (w 0x279c6158bcb13a6 0x5410d8dd1184e 0x6406c852315ca 0x160401c83af110e) (w 0x15b405789590b0e 0x562b6803d0926 0x102c5eb8bab1be9 0x171c14385231672))) (q (q (w 0xf401c80af002a 0x2daa00ac0190ada 0x37342634019800e 0x724647850a807b) (w 0x1d820c4c1a905ce 0x10fc3ae426d8ba6 0x289c4a686b4850f 0xb9c0e481c10a16)) (q (w 0x280c3ae42df8352 0xfc63b684430896 0x1d7221dcc6d0239 0x1db4221844b13fe) (w 0x724513850a8927 0x19a250c1c105ce 0xac40c144e7840e 0x7440d14539854e)))))))) (q (q (q (w 0x15ae12686fc8abf 0x29c2069c0d30d69 0x2d3c217457183f6 0xb6e132800705b6) (w 0x160e1bc848d1381 0x8fc6b684df03d9 0x99402b8a6d054a 0xa9410386a68b37)) (q (w 0xb743a985390b3b 0xd9c16487711a7a 0xdf46b68cf904ca 0xb9c2c1859b06ca) (w 0x14e63b3826505b6 0x14e42c1c26d0ea9 0x166e064822c8a73 0xe42ca820b0871))) (q (w 0x1da406485530ea6 0x10e615880070ee2 0x2cf42ee805706c9 0x169601c859f93a2) (w 0x160c0f687630872 0x14e408e87630896 0x7242fc87248873 0x2dac1a905ce)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1917106),(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,1695927),(12,1035930730847658123),(15,1753174),(18,1917143),(19,128658295873575),(27,12215115830),(28,242),(30,69521204589650608743833750),(33,6899870500373311791134),(34,537330057645439991822052106380),(35,32947139713123221101887532),(39,544750443661998666759114227858),(40,1058472916629209118),(45,7453326872378002735243),(46,134706483552362),(51,91267048939569),(52,15369732284),(68,11812519982),(69,828762948495392865),(71,1035945572643831910),(72,66527500755034),(77,10604445729),(79,133605495595214),(80,4624936620792319960538468557439124),(81,279800745413397015364444094489),(82,164715609380834053906844411840907626881046),(85,562165413741641321675455296180960576946210),(86,15704932439),(87,1917111),(89,7896026205551422775430),(90,8117414157133615882380),(92,931000430673260010152024014902),(94,1058449279075737739),(100,126456119214177),(105,571993588076907474338245066780),(110,117657945636953),(127,837755294678491163),(136,12550856782),(137,963870386419859607),(139,124807254859944),(141,128656887890123),(142,1425454),(144,129205167055014),(145,843872),(150,927841582420713503),(154,15369224225),(160,102264782405665),(161,837756402578743323),(163,1916979),(164,10201727009),(166,117570471175457090184601610),(168,927843788423544859),(169,13825605713),(171,66497856869826268782346380),(178,837753097937174585),(179,3383607),(180,819738701105192983),(183,1062978719843836079),(185,11142297321521979711530),(186,102816283877533),(187,103366643671187),(188,68916704772862491541774471),(190,8965991420966634496134),(193,11812552750),(195,15704719384),(196,6752210977188471119905),(199,12618036865563303231567),(201,11843318655411645177888),(205,1523808),(206,8965928365623847772328),(207,720663362091008139),(213,127007485976711),(214,1094477526070411414),(215,6899798441129268748321),(216,711652312061845537),(219,10604380193),(222,5829828728713110102049),(224,10470162465),(227,16376553667),(234,100066161795102),(235,8486344547653704138899),(239,1040455770481967273),(241,873790146729820294),(242,873792345753075846),(243,873796743799586950),(244,124804368777350),(245,36574286196931021798768688),(246,15704752156),(247,36573585121556136433262617),(248,14905419600110310195234),(249,873791246241448070),(250,873793445264703622),(251,873797843311214726),(255,6862904951883411439632),(258,1026919682832433320),(262,411078048925814595148352666896638757109794),(263,1094498968694907027),(264,128655343976476),(265,8966176068551893704873),(275,819750800968704134),(276,1035927981531660455),(277,282270278373169389826809610246),(278,1035927981128999046),(279,1035927981531652230),(281,126456119214144),(282,411078048925822023393198867443441444667426),(283,1657451112078770224),(286,1058448728715944075),(290,127008761045158),(292,8117414156033902870561),(294,134156727279763),(299,11806735945873540644896),(300,10994736881380184383498),(302,129204361732241),(305,11843354684208932642848),(310,10469466140),(311,10604183585),(312,1053944578930204810),(313,1053944579064422538),(314,1523819),(318,29319845686869884500394006),(319,1026940026280861894),(321,8965964399369407094918),(322,963870386419859479),(323,936857584613834780),(324,102266795671609),(325,12214730809),(328,299616552525263421529146122272),(329,12617969311017995788313),(331,299615645461932312132623532057),(335,102816619552880),(342,8486430098996811202592),(343,581891969423525057927769571406),(345,4624921765511848427887129443590280),(347,569514683359232170312969084960),(352,7896138809287613046923),(353,11879694480),(354,3023159),(357,11437373171306787553299),(359,11289920815357093109778),(360,13893214406),(362,53199119357155449502834823),(365,8412557566959812698140),(367,5756005701076633526300),(369,837769598330101906),(370,1094484123408851079),(371,10604478497),(372,8412670174545300701329),(374,299615645461932311582196629529),(377,113647513365766309310562358),(379,118210990121095),(381,1103512213384478890),(383,8966135548799832473746),(385,7969808679346279465096),(388,127243907094933251748798519),(395,12416606375),(396,968374535333167216),(397,8486470650642897944723),(398,73449143448125039587704966),(399,824246153520504977),(400,1035941171509780551),(402,842260551895662712),(415,1876151),(419,12416630936),(420,11806208971939372072977),(433,64987511238522682488291475),(442,247606446115881701997610811420),(448,103915124400186),(463,1271282688770091462077457424766480533688680471),(464,2434136767347830231678982132613144),(466,1035945575864393792),(469,8486470661088258408595),(471,1876154),(474,133605830647955),(477,1094493471136489619),(478,129206509478058),(479,45639348037428601246072864),(482,70124486723186872284217480),(485,972895730300936330),(490,10201276503),(491,36572404390318332344270870),(492,113256207884352),(493,102815747006621),(496,1094498968627798199),(500,4464634531228745654297),(501,279794095989347741577211330592),(502,1035927981262946350),(503,842260551761535062),(504,7932802587460522090524),(506,1053960524197347463),(509,65289669010057027776749704),(511,837722862441324602),(512,123616354638624696635285538),(513,827043686533867342118183862342),(516,133605830910133),(518,65287861012938631364616327),(519,113263389532298),(520,128656552321162),(521,12987052816778924843040),(522,13245271208861257801798),(525,12618523262569463603279),(527,8412589098755415203985),(528,121509860958346),(529,12483493921),(530,111229661834623443360555056),(531,279805582297415733729571758112),(534,436899197472727065),(535,8412557569709665673355),(536,87971601784967),(540,51385103343835213218717724),(541,96767157788718),(546,5829855740962542395422),(547,15200626076826045120544),(548,133605092925618),(551,36574175493948582075613232),(553,122407908650548009959440401),(555,711652308370792478),(556,85772108242972),(558,2028478670243140771177216585777168),(559,7711662360801439039519),(560,7932924208287813410846),(563,15704997955),(564,126456119214192),(567,6641625099887354978334),(569,118211795427475),(570,14362542169),(572,117661972979858),(573,257522661221303457866307723295),(574,133055269986450),(576,849263441162063704976221536281),(577,113260301500449),(581,8633918487047965851782),(582,12550840499),(583,16617236399593237087901235419493253126),(585,8523098397819227742236),(586,36574286124867380379582496),(587,133605831123122),(589,11409891374),(590,1917123),(592,702635765414764577),(593,995394484165582994),(594,837769589873172507),(597,1058448728514699431),(601,13577312604387119996975),(607,702645112874147868),(614,65975060013085),(617,8966153565948462940307),(623,129206173704365),(626,279805884528870633537433624608),(627,62126769446951),(628,7626485626920758319577906935300162),(635,15705006261),(640,1040455771153162406),(642,1094492921246458006),(643,264949394984034486422730194972),(644,8966176092743297212554),(645,85772107784216),(647,702614322790277145),(648,846779546028187787),(655,136128400686889749762659555718424179056646),(656,194621209395299),(658,8375664079363223412871),(659,936862532618076299),(660,1053956123466481799),(661,1917157),(663,74055672636498179599646886),(666,127008962429102),(668,6457063063763854827548),(670,601709890642776143012215996550),(671,73450914551760238665105602),(673,108202698242195238399959087),(675,68916704736816650817577095),(682,29319845722928921377816598),(683,8634112168222034092202),(684,85769423691809),(687,87421510426769),(688,13282196222757367775272),(689,13909592664853031796768),(690,128108541436054),(691,15638003880),(693,1099011914238451859),(694,13893066935),(695,113259362123823),(696,12148154512),(698,12618117935304398225478),(705,12483526684),(708,3083225875400515832252913238269984),(709,968387729405567040),(710,55315034689386229911437448),(711,297137347494716231541116469282),(716,747805852612901954708832616486),(717,1035920284480225377),(718,433330397561621548008034664480),(719,8966176092741417910411),(722,1058472918575825035),(729,13872496542212319518776),(730,6752210945850241982492),(734,1020099166546597742856454406176),(739,15839617219),(740,19647258430245742634549270),(742,6641602578036832870431),(752,113647623771502378138214455),(755,14351864145614343323654),(757,14499438098204019736582),(758,11806425149669892284448),(759,14647012050793696149510),(761,14315123789751604543522),(762,2312442300355490579888528234397714),(764,100616052662425),(765,15089733908562725388294),(767,13577735992232330985520),(768,279805884750272098667825020966),(769,13577312602188029632529),(770,3514655),(771,3547439),(773,927841585306673206),(777,85769423954013),(779,3318037),(781,3449113),(782,3514649),(783,3547417),(789,12214599737),(792,14794739135668052885538),(793,1094478076094898346),(797,1094498968627724434),(800,3186987),(802,123617129618052973334986786),(803,917563),(805,3481903),(807,26599578134329822517215302),(810,282270278373146871828672757766),(812,2892087),(813,3449143),(816,3547447),(818,63169953157563434016129046),(819,80273610948675),(825,3547457),(826,15680241426590985625647),(829,14942313105852063088706),(832,1035908187906162790),(833,279794095952418218034696757270),(837,118211593429015),(839,3481935),(840,3514703),(841,465523393786755840861655188370248951742470),(843,6899793937529641377825),(844,1035914782559707169),(846,3514711),(851,36572404367797585294180384),(852,80273610948720),(854,68916594069877302637379729),(857,100949475365906288218857546),(858,702641815480746012),(860,80273610948728),(865,1589832797848731696),(868,100616052662407),(870,310372248648528833011484091986929035346056),(871,1094478076094898315),(874,1040450275608092807),(875,15705358563),(878,1040456873416392902),(879,16443400371),(884,1819518578539003956),(886,4316799350066922192914),(888,972895730300870791),(896,54103894832584708849975328),(900,8966090515553747280019),(901,8486322008206566809616),(906,8670992146122004381830),(922,1695939),(927,810742502202212376),(935,1026919683100868776),(965,129204428857483),(972,8560329705972183711912),(973,116560246309013),(975,819735405792378934),(977,837749804301860922),(979,80273610948672),(985,11437733493362508881970),(986,767579650770084912868771586086),(990,80273610948704),(996,1445717610041311280),(1001,927841588460568607),(1005,1589806406348177440),(1006,53199082463666751790989448),(1007,15237276345301798739990),(1009,11806425149670160719904),(1011,15704965174),(1012,8966176092744169619654),(1013,14564376781),(1014,767592344306962147308412084274),(1016,85769960300575),(1028,128655344189494),(1036,963872582959571002),(1042,1917114),(1062,299615645461932311582263738393),(1084,15705161806),(1091,1523776),(1112,1035926881885814886),(1125,102262097829915),(1131,1026942225639678146),(1133,9664077871),(1134,932353985255563403),(1135,12322934001327489499206),(1137,1094498968694874259),(1139,222109201236019),(1141,106393368057717874364260432),(1145,8965991420966902775942),(1146,3383655),(1147,29319698112917294823981078),(1150,7158160946752088260742),(1151,87421510426759),(1152,126451421356128),(1153,3383583),(1154,2629919),(1156,1026940026280878283),(1158,2398346975798534291481),(1160,126454038577241),(1161,69518842983037269615321177),(1164,129206509478033),(1165,10201464921),(1166,3547423),(1168,3449209),(1169,47152571581492864467042329),(1171,36573843362457421347078166),(1172,109413756493959),(1173,118208171556999),(1174,837722313356206107),(1175,1094503917638443206),(1177,127243907148985244444270679),(1179,11437526296992653131814),(1180,36573843362462369485094944),(1181,8412692696941886718105),(1182,118211527385238),(1183,3383599),(1185,118211393175687),(1186,851282596369686674),(1187,1697910392007360544),(1188,299615645461932312132019552281),(1190,10738720915),(1191,12986944725439260139551),(1192,1523832),(1193,4706091024657320857554778139656337),(1194,36573843430029008950460454),(1196,1523824),(1198,36574286196933771651383344),(1199,15436562534),(1200,1035907085978312785),(1201,819741997962543137),(1205,127008761110703),(1206,103914385440826),(1207,8412670175645416308881),(1208,19647258394225192691089440),(1209,1094475876802961555),(1210,118208171581593),(1211,12987485162342346924063),(1213,127008761389254),(1214,73450766883216111613165715),(1216,117581244339748101828427814),(1217,299615645646426766220475121711),(1219,3514721),(1221,129205167005742),(1223,240188176272891670371462545434),(1226,1396217593001721878),(1227,36574286084320138514333728),(1228,240186664156269352916145717279),(1229,19647073926779507122053142),(1230,2810167),(1231,16926990787607296603275286),(1232,3449175),(1234,26599578080260235488083990),(1235,3383639),(1236,3088727),(1237,2547999),(1238,14942159963120948469778),(1240,117659958714422),(1242,102815075917963),(1243,14315123807345938333762),(1245,69823436044572409723961478),(1247,16309330098),(1248,103366643826827),(1249,29319845722916825407553568),(1250,7932924192900087103622),(1253,102815008735371),(1254,14430003350),(1255,1062978718233223343),(1256,1094504467595583658),(1258,3383631),(1259,29319698112943136233275424),(1260,1094503917571162290),(1261,68916704772863042170486978),(1262,2941271),(1263,1035945575462789254),(1264,1040450275608510671),(1268,13208413754460270542886),(1269,85768417288256),(1270,100616656593031),(1271,102816149790859),(1273,119310904770704),(1274,3481969),(1275,123615100291544634567647238),(1276,87971601817739),(1277,936862532685258891),(1278,102265185378337),(1279,127007553347719),(1280,6494024117452704669832),(1281,118211460325511),(1282,968376734893449369),(1283,12416630957),(1284,1035877396009836583),(1285,1035927975893524519),(1286,103366643761203),(1287,113643491624268673533354039),(1288,1544801199621603384),(1294,13872496542762679066649),(1295,34155991763778153507848224),(1296,114363102060679),(1297,1441255788969918496),(1298,83567246254135),(1299,87421443252359),(1300,73450914551752541345202310),(1302,118208171557011),(1303,10671570967),(1304,13208332681418425950255),(1305,31435871654542306642878486),(1306,129207784136843),(1308,96718529974000387191210001),(1309,13872496541113814548536),(1311,129205167063215),(1312,299615645461932318730632953888),(1314,13086695479),(1316,19647258430258388293386262),(1317,103915594293418),(1318,12685009069),(1319,11745444009),(1320,1099011914909311159),(1323,95667175825457),(1324,101716705263788),(1327,972895730905194646),(1328,8671005645374336917638),(1329,3449191),(1331,118211594215559),(1333,8412710711340798976150),(1337,113259361861679),(1340,68916926151810173283926151),(1343,1693488158186733624),(1344,129204361674891),(1347,11806425149670160793647),(1348,8486326530506415587462),(1349,684626315714240545),(1350,1094477526070509718),(1353,1094477526070542490),(1354,12987016787981636993041),(1355,113812742299787),(1356,1058470720626352294),(1357,8412683683694915035271),(1360,19647110851799450076315670),(1361,819734300642893855),(1363,1022417731398590602),(1364,29319808829440772280672285),(1365,8523413682232025497734),(1367,1094498968359362743),(1368,968361341193633856),(1370,1544788004408262688),(1371,29319698144468883111936022),(1374,1094490172064940138),(1376,129207784562893),(1377,87421443293329),(1378,8634112172072002207878),(1379,102815075917981),(1380,102815008792721),(1381,1094477525197996179),(1382,118208171548817),(1383,1040432681274515591),(1384,26296202859679909463449626),(1385,13577312604388730871887),(1386,26599578080272879938953242),(1390,500915750973232424705161973518060919259202),(1391,819754099772031030),(1392,1040450275608019079),(1394,1094503917570941109),(1395,129206576603275),(1396,12483543070),(1397,118208238706823),(1399,71032915316044996990574763),(1401,299615645461891771489036132384),(1402,118761685926023),(1403,111225344855148633803726895),(1406,10551929453568162258970),(1407,289712427268365160154757873716),(1408,13208413754460270772294),(1409,8523332624588779700362),(1412,819738700904136727),(1415,1094492921246490777),(1416,10551785325185745502233),(1417,12215058489),(1419,1042418959786412277015595376678),(1420,12987052816778589241376),(1424,12483739702),(1425,819740898450939932),(1426,1445708812874612768),(1427,73450656103665879947215002),(1429,10738720791),(1430,34155991687204313848217632),(1431,2398324453952576544793),(1432,842260551895662704),(1433,1026942224498704541),(1434,11806353092076122857497),(1435,824258249557745814),(1436,1094504467595583690),(1437,1040450275608436886),(1438,1094503917571096746),(1439,1094478076094660755),(1440,133605831139541),(1441,972895730301067417),(1442,133605830860978),(1443,133605830877365),(1444,64639512227615910957281337215088304154),(1446,851283146058317978),(1447,102816485294234),(1448,11806208971389213605905),(1450,127008761258150),(1453,129205167063086),(1454,8966158069548157657238),(1455,71032804635587153480974530),(1456,8670987639222433071242),(1459,13892198471),(1460,14832705692),(1463,968374537145409671),(1464,133603750527158),(1466,34155991687204313848209440),(1467,1040449725315375251),(1469,15704768542),(1472,128653464518689),(1474,96722736381154319414001696),(1475,87421510426771),(1476,1058448728716075162),(1477,119311374639250),(1478,1035927981598785670),(1479,8671005642625087791238),(1480,12654903332112488210463),(1481,1044962122311000233),(1482,128656753606794),(1483,8670987641422597144714),(1484,8670987641421523443850),(1486,103366643761299),(1487,1026940026482221263),(1491,571996609764109550677930729494),(1492,7932816107058786025568),(1493,873796744135131270),(1494,1026938926433222791),(1495,113261912113209),(1496,7932973744041330139274),(1498,11806704430571753766944),(1500,873794544776331398),(1501,1026938926433296519),(1502,968361341193633882),(1503,8523413684433464967302),(1505,968391031765778567),(1507,968376734960574611),(1508,968361341193633816),(1509,1040455773166624934),(1510,69823878766432928203858114),(1511,69823804979453883109982342),(1512,129206508937297),(1513,11031603344631304355874),(1515,102264380407942),(1516,118211393167510),(1519,102816283967645),(1520,1040455769877831815),(1521,963870386017198219),(1523,1035927976296177703),(1524,96722736381093845670412320),(1527,716156463526002778),(1528,86871083188271),(1529,6899906538517589876886),(1530,129207784546474),(1531,79172354039855),(1532,113259362254895),(1533,58639839069350577686372486),(1534,710614156725252678529719926816),(1537,12617969311018801094687),(1538,113260301385775),(1540,837768498281513018),(1544,98967590600768),(1549,12987016787981905428497),(1550,36574286124867380446691360),(1551,842260551895662656),(1552,102816082665626),(1554,122407096840666035289055259),(1555,1094503917571063974),(1557,1094503917638443174),(1559,12987016787981637378080),(1564,121510397894802),(1565,129207784399021),(1566,129207784300717),(1567,123323051700608133906350132),(1568,716157561896435770),(1571,702645111263797276),(1572,83569394008153),(1573,36574175471427282584936465),(1574,102265051127866),(1575,968361891486474387),(1577,118210050646163),(1579,64986920911189875237208202),(1580,113259362074671),(1581,102816485359786),(1582,96768768680071),(1583,127005338452103),(1585,1058470170803527855),(1586,1058448728514551943),(1587,65289927304997658451706002),(1589,113257751109663),(1592,129758144512139),(1593,12987016787981905813536),(1594,13577348635934797389872),(1595,111225640025577860217970735),(1596,134705611301043),(1599,15638143161),(1601,833266547921461360),(1603,1058448728715903022),(1604,702614872478982169),(1605,127008760987814),(1608,8707921672960638042284),(1609,58639691477383589835980938),(1612,98967590600824),(1614,11142342363015744405542),(1618,124806650757288),(1619,8412557571359201657000),(1620,1026919682631073959),(1623,511822898926746058105587992600947309428764),(1628,927841589400092719),(1630,1094477526137757831),(1631,68915671629080378624761991),(1632,1040434330542137483),(1634,279794095952431733781381193750),(1635,7932973748439779303562),(1636,100617059377297),(1637,968376736571383955),(1639,4464580488031405129753),(1644,1026919682631098536),(1646,8486430115490425069607),(1651,98967590600800),(1652,8486186877128538316823),(1654,837756401773658159),(1655,86871083008047),(1656,1035927977906790439),(1657,11437373169657520111647),(1660,129205167055017),(1662,1917024),(1663,571996609764109550677863374870),(1664,1099011915513651410),(1665,103916399558752),(1669,10603937825),(1671,819734301381173264),(1677,113256207958097),(1679,34155991763780352463994912),(1681,279803768724178326555694850080),(1684,1916995),(1687,927827294809350172),(1688,927843788423381039),(1690,927843781712404511),(1692,963870381855465495),(1693,7674768860558251925640),(1694,1982698),(1696,8117346603139205382289),(1697,86871888846983),(1700,7674750846159474008204),(1701,66498483964537087903039633),(1703,8117382631936224346265),(1707,1094503914618151085),(1712,8634098644228005576842),(1713,1917040),(1714,13208332681419566997542),(1717,6715425585332478287929),(1722,65288783422209257534333078),(1723,93698687838172068329078806),(1725,927828391167139870),(1727,1026919682966642856),(1728,1035914782559559727),(1730,128655343992862),(1731,113260301778991),(1732,1917048),(1733,15705358438),(1734,8966144558197707735208),(1735,83570400698401),(1738,711652310518341665),(1739,12483493912),(1741,98967590600794),(1745,837753100084912186),(1747,12987435652984156684320),(1748,702645112270495777),(1750,15704998000),(1752,102266662387880),(1753,8154384211972057038987),(1754,119310770569368),(1756,968376734893449351),(1757,1040450275608486038),(1758,1058470170803527819),(1759,7158178969948368552070),(1761,13825949774),(1762,968390482211307670),(1763,1058467422225785007),(1765,111225640025575111036100625),(1771,702640713217220636),(1773,1035927977369919527),(1776,113259362320431),(1777,87421711687819),(1780,702640713217318928),(1782,1884256),(1783,12483428368),(1785,5866771760855215292512),(1789,14362214489),(1790,117660227149882),(1791,65977207988253),(1795,13208765039629923311714),(1799,4665330586742711273958622269661216),(1811,932341339932147846),(1813,601707774764319385980985639051),(1819,1916992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576111 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x146c0d181d1188d 0x20438289870e96 0x6243f180730ce2 0x14e408e843900aa) (w 0x146a0c4c7630896 0x68c0d481d108b2 0x204039874b0e0a 0x2c8c1c28671130e)) (q (w 0xac421c80550312 0x1d8c2258539023a 0x1364283804680ab 0x2bdc28d8281083a) (w 0x19bc33889f5130e 0x348c5ba838b0ab6 0x174c3aa41898562 0xb9c4da85828873))) (q (q (w 0x1d643b281890352 0x1d8c59180550ee2 0x11662da87628313 0x1d2c2fc81d10e09) (w 0x141e623808100e6 0xa041ba83510419 0x27d41c58af70676 0x157435b86b10ce6)) (q (w 0x24fc28384e5185e 0x32429d84590b7a 0x1d940c4830d0ec6 0x15400387710e9a) (w 0x112c3b141898562 0xb242ce41898312 0x99416d89c105ce 0xda42c187710ece)))) (q (q (q (w 0x1540c487510ea6 0x27bc3c5821080ab 0x6243a88055054e 0x324660858280ab) (w 0x6243a880070ec6 0x7b202ac75700aa 0x82c1f541898816 0x270408e82e70592)) (q (w 0x17743b48019017a 0x1d54135857d0b3e 0x1d840f680390ba6 0x543ab8b230ea6) (w 0x1db402a875d0312 0x6262ec8b3e80ab 0x3142d585d30eaa 0x10e2106c761076a))) (q (q (w 0x1d8410685af05c2 0xb6e0178be0841b 0x1c1425f8c4b0e49 0xa946bf82bf13da) (w 0x87c3b887670546 0x116615d8b2c8873 0x1d8a283c7051bae 0x25ac3b48b470872)) (q (w 0x1db402a820d0d6a 0x141e283876c8873 0xfc433683090ebd 0x2c8c3a98b2d0716) (w 0x1db42a987630942 0x107c2c143098ee2 0x154c2838309054e 0x1db43b8875b0ece))))) (q (q (q (q (w 0x10e459187630942 0x107e02a820d0d6a 0x1da421cc2230489 0x15410686b5083e) (w 0x16c41958290883f 0x12842c18a51197a 0x1dc42a987630612 0xac402a820d0d6a)) (q (w 0xc263b6841f023a 0x14061128501064d 0x141e2a5824f1915 0x87418b8b450689) (w 0xc2c2d545398a0e 0x1c9409b80d50f36 0x2b842a8875f199e 0x1b744bd85490752))) (q (q (w 0x1d9c103802b0066 0x140429c87530ee2 0x1ad4184876905b6 0x1c12185c055041a) (w 0x17b430181a90fba 0x1be437a867313ea 0x14e450787628a73 0x7e4125875d0ebe)) (q (w 0xb41e883d30aa2 0xc2c2a7854b1916 0xb6c28087531646 0x107c08e83090ed2) (w 0x15410686b50ee2 0x112c143402d8eda 0xb43ab420d8886 0xfe41288566805b)))) (q (q (q (w 0x8441708000850f 0xac121859a8613 0x2b3c4b986b48617 0x1dc419584bf1646) (w 0x32f459143f980aa 0xeec00f441f8656 0x1dc426584d1188e 0x131c01980668777)) (q (w 0xfc425080fd165a 0x311c1dd801f0d6a 0x1543b884cb09a2 0x16521f8c7570ec6) (w 0xecc103820d00ce 0x23d44fa8b010a82 0xfc42e286ef0dea 0xb428e87710aa6))) (q (q (w 0x24da033c7570ec6 0x19843a9838b09ce 0x1adc16482dd0ce6 0x1dc428d80010422) (w 0xb7a106c7570ec6 0x8463ab876300aa 0x83418484930d69 0x148c108876300aa)) (q (w 0x34c00f402d805a 0x132c2688c470776 0x1d8c02a8771005a 0xb40338768805b) (w 0x32420f8582805b 0x1d5c0168b2307f2 0x25f4264402d8ec6 0xb43b6405588ee)))))) (q (q (q (q (q (w 0x2fcc0d3402d8072 0x64c2f64067843e 0x2efc26082fe81a7 0x10bc1328b4c8327) (w 0xbc5d6420d97f6 0xb7e5e58bcf0423 0x55e171894502ad 0x22ba0cfc1cf033d)) (q (w 0xc26400873d199e 0x18ca1ddc6c30a31 0x4fc2f343f186fe 0x4fe19885f31692) (w 0xfe61dc84d1096d 0xa4a20fc3390625 0x884064429389ae 0x2d9c28d4221843e))) (q (q (w 0x240c4d086ab096e 0x8fc2a644938c4e 0x102c01244a18496 0x135e632811c897f) (w 0x26da273cc270071 0x2baa29cc4fb09fa 0x2b1c21145498352 0x142c39e8d950352)) (q (w 0x152e4b789da8a17 0x15361ce839918c5 0x229c45585530611 0x145a184c8af17ce) (w 0x1a4a2a7ca951bd2 0xe22adc6491342 0x2a5c35c455d8b5e 0x22c1cb77079a)))) (q (q (q (w 0xa922cdc26706be 0x846460859b0422 0x1c4608bbb02d5 0x2e32108c2110012) (w 0x166e29d8009002a 0x232401c89d90001 0x166e06180c10b36 0x11ac05883730be9)) (q (w 0x12e41c48331065a 0x26843348845062a 0x267c31389030cb6 0x81c1d980eb15fa) (w 0x1dc41528441101e 0xb0444887f11142 0x160c3cb815d00ae 0x22fc62f83250d72))) (q (q (w 0xa9c1a6813d0f9e 0x44400c40b18542 0xe046bb42c18866 0x2bf40b186270cb6) (w 0xd3409e819701d6 0x81c2b6880f149e 0x1ae415282111122 0x35aa160c0b10582)) (q (w 0x2114150828d06f2 0xe2433481670626 0xa8415282a7040e 0x54407884506d2) (w 0x4da2b6c3650703 0x31e412b85e50946 0x161c422831713e6 0xe416b8c99187a))))) (q (q (q (q (w 0xb2418a81670cd2 0x5640d283610126 0xb045ca843f0f2e 0xa9c00a880f0702) (w 0x1c2cd82a1040e 0x15b4019802b005e 0x540588b8d18be 0x2c6152856d0b36)) (q (w 0x326209bca4d1931 0x166c5ce8b4f1496 0x4dc1b242d7949e 0xb0209bca4f169e) (w 0xa3464c83770fe2 0xe0616b82a1149e 0x2112251c2d70581 0xbc01581310362))) (q (q (w 0x6a43f885110d72 0x326417c82fd0946 0xd841528197149e 0xae16b81370702) (w 0x211439181b50581 0x4dc150802b057a 0x26042f9402b85ae 0x23d41b8837316a2)) (q (w 0x1adc35589c30ce6 0x146423584af095a 0x22bc42284ff131e 0x24c0d487230162) (w 0x203c2b483fd0886 0x81c4648891034a 0x2e54220843f1142 0xbc019821f0ee2)))) (q (q (q (w 0x5641528c5f0422 0xac3cb832502c2 0x4dc09e82a1054e 0xae52787cf117e) (w 0x34f2049ca670549 0x3c004800111e6 0x4de56580388163 0x16aa0d8c4d30071)) (q (w 0x62617083b50312 0xa1c2b3824f0275 0x8462858730836b 0xaf415f85cd08dd) (w 0xaf64e88038849f 0xe2160c4450f2d 0xb6401c42d385a6 0xb662dc803885af))) (q (q (w 0xe21c0c5ab0071 0x16b401c43b58b52 0x11ae2918038888b 0xe2251c8f30071) (w 0x169c01c44ad8b46 0x134e2d08038895f 0xe2288c5b70071 0x11c401c405d80ba)) (q (w 0x11f62cb847c88e3 0xe223bc4770071 0xb8401c42dd85ba 0x148e557803885c3) (w 0xe22b3ca8d0071 0x2d0401c456d957a 0x166e49780388b07 0xe22cecb0f0071))))))) (q (q (q (q (q (q (w 0x2ce401c4497892e 0x16863f480388b3f 0xe22d1c7090071 0x32f401c45a7967e) (w 0x16ae31980388b53 0xe22d6cb450071 0x102401c42ff85fe 0x93612680388813)) (q (w 0xe22d7cae50071 0x18ec01c45b5968e 0x16e659e80388b6f 0xe2297c52f0071) (w 0x340401c45bb96ba 0x172e47180388b7f 0xe2224c4490071 0x27c01c45cd9c56))) (q (q (w 0x17463678038813f 0xe22eacb270071 0x2c5c01c45d79aae 0x177e5b880388bb7) (w 0xe22f1ca930071 0x71c01c45e99b1a 0x17c66158038838f 0xe22cbc5970071)) (q (w 0xc7401c419d833a 0x6b60d68038863b 0xe2141c2830071 0xb9401c45f5937e) (w 0x5f60be803885cb 0xe2107c20f0071 0xfc401c42138426 0x1426284803887e3)))) (q (q (q (w 0xe202ac0550071 0x64c01c453f8a7e 0x15ae2b580388327 0xe229ec53d0071) (w 0xf8401c45058a0a 0x17de514803887c3 0x1c3a01cc1890071 0xcd44a841899a1e)) (q (w 0x4fc1ba45fd9642 0x27d41c484b30502 0x1adc3588673123a 0x21ac3e7832d0662) (w 0xdd61588335117e 0x1584301c27902e5 0xf9c33d86cb03e2 0x192c2598595083a))) (q (q (w 0x22fc43587cf13ea 0x23409d441d8562 0x2360e980d1032a 0x2343b88373027d) (w 0x19bc314838906d2 0x146426584f9083a 0xa2c1588375129e 0x25bc315826f08fe)) (q (w 0xcb4198832b0886 0x21ac3e78a45144a 0x75419a88c1117e 0x5540e0408d861a) (w 0x12ec1fb8034827f 0x19a0aacdc509d6 0x48401240678212 0xd7c204819c86eb))))) (q (q (q (q (w 0x28fc15086d704b6 0x45c2ec8380833b 0x12bc5cc42a186c2 0xda419a83610056) (w 0x19cc13389c3176a 0x8da20ec5170d6e 0x27d420e858b07b2 0x145c51f86b1054e)) (q (w 0x6a40038ded004a 0x132c1118067006e 0xf2c5338109034a 0x1792033c0070066) (w 0x1b7c034874f051e 0xa6c150835b091a 0x299c03384f9033a 0x19e4958223042a))) (q (q (w 0xdd2034cdff115d 0x36fc1b2406780ce 0x2e64245419d8b4e 0x58403381e91c4e) (w 0x153429e422382be 0x61418380d6851f 0x13140638129093e 0x2f1c17085a708ee)) (q (w 0xa3c01240c78206 0x1cfa06bc22300ce 0x340c6088d9b03de 0xb4527820d1182) (w 0x2d3c1b4817d06fa 0x994009806706ca 0x35c4e580f90446 0x19e0038b8e805b)))) (q (q (q (w 0x4a644984d11141 0x2d605a816b0321 0x275a0c2caeb1be5 0xe9c6da41ef8896) (w 0xdc4b187f4841b 0x30606084448447 0xa3e42284cd0ee1 0x221c0cd81cb1bdd)) (q (w 0x1d540e1881c8537 0xcd424a42a19022 0x9467e8e37003e 0x2064554877a860f) (w 0x7c3aa881b103a 0xf2e228851486eb 0x3400981bd10a9 0xace00b82b2883b))) (q (q (w 0x1c0098bcd177d 0x378c57587a688ff 0x40c5d44495989e 0x12ce0e4850e893f) (w 0x8442598c89106d 0x7ec3c582268967 0x15cc1c044cd83ee 0x154c66744eb86be)) (q (w 0x2ac242818e8a1f 0xe1a0c7c9a70896 0x2640ec4387866a 0xb6016811c8133) (w 0x962131c263070d 0x68c09a448584f2 0x15ec353835f0352 0x22c4158820b1182)))))) (q (q (q (q (q (w 0x201429a82c9023a 0xebc19f85f502de 0x7f460885370a66 0x14ac45c82010406) (w 0x5be0de87bc826b 0x1ab20deca110969 0x6e442041fd826a 0x80e25c801e8403)) (q (w 0x5408c84631441 0x2fc23c83ad0752 0x47433a877c867f 0x2ba425a8c650d36) (w 0x1e243cb84d10aa6 0x139c06c878f0f26 0x12d21d7c031005e 0x1d404644639722))) (q (q (w 0x26c4158820b1332 0x110c00f84631bf6 0x19844ca813a811b 0x12d43ab869f03a6) (w 0x211410584d11552 0x174c00f808d0fea 0x12e62688462811b 0x47404688c9107a)) (q (w 0x44c00f80d918ca 0x23622180290036 0x118c0e9896d009d 0x25445908dfd06ea) (w 0x119406c85d3011a 0xcfc23c8499003e 0xbc27384430226 0x30e400a81190062)))) (q (q (q (w 0x10441d780bf1716 0x11040038479075a 0x7c51084430062 0x2fc23280150232) (w 0x224c25c8834809f 0x13c6f6408d9142 0x139c1d780d9011a 0x11e41d68411005e)) (q (w 0x110c0188441000e 0x2fc08c801f1442 0xba2027c465002a 0x13c23884c10736) (w 0x1741c0408d826a 0x102c0f48bab0227 0x2fc1cd80fd0882 0x46602785690982))) (q (q (w 0xba667685d319dd 0xd1c1298c3b0015 0x4d417484090586 0x94c08b8360867f) (w 0x15dc25782c3068e 0x23408e833f05d2 0xfcc220802f0052 0x11c426082d10762)) (q (w 0x4640878a030736 0x4d402780bf002a 0x15c417181128053 0x23454c82a30ad2) (w 0x13c2608441005e 0x464087802918ca 0x13a014c0bf002a 0xec2014c029004a))))) (q (q (q (q (w 0x7f420380531a92 0x11f2027c13512de 0xdbc16780bf0212 0x18c430a86530196) (w 0x9ec17a8491014e 0xe1c09283110472 0x19cc30f866104ae 0x12d41f481bd0d3e)) (q (w 0x119406c83d5115e 0x20dc19988a30f76 0x12a408a88010e7a 0x14e00a8029017e) (w 0x14c00f84bf093d 0x110c55a40538052 0x45423a8a21096a 0x2fc23280d9003e))) (q (q (w 0x82c341408d802a 0x389c3cf8681023a 0x1aa455889bb1792 0x5405f839b01b2) (w 0x12fc25e80290212 0x44c04680528227 0x2361d6847880a7 0x7d40f981f70bd1)) (q (w 0x3d405f839b0816 0x4d4014805301f2 0x36241b483d68227 0x209471b82c906ca) (w 0x5406c80010fce 0x234208805900ae 0x2fc014805301f2 0x130410140538226)))) (q (q (q (w 0x23623280d90766 0xc446c483351c6d 0x36400087e70592 0x54046869f0cc2) (w 0x7ec1138c8a8227 0x9a424b8dbd05c6 0x4562dc846b03ca 0x11e41d489df0226)) (q (w 0x2fc1cd84c10062 0x14c2208053002a 0x1ef40d7836680a7 0xe6c0f28bab17ae) (w 0x44e01480bf00a6 0x108a08cc69d0119 0x6f60a484b31592 0xa407a820380a6))) (q (q (w 0x80c01441138226 0x89e0d488dc8407 0x10dc08a89b51049 0x11e41d4822713be) (w 0x1c0d480bf0736 0xa410180f90226 0x44c4fd801500a6 0xa602981a90052)) (q (w 0x36cc0c840538986 0x4d41d8406180c2 0x44e09a8908817f 0x29aa08ac1351275) (w 0x4d454d4203826a 0x94e09a86dc844f 0x42134c13504fd 0x4d40054011826a)))))))) (q (q (q (q (q (q (q (w 0x9ee09a88d68017 0x2eb213fc1350b41 0x4d45dd42c3826a 0xcfe09a8b3285d3) (w 0x2e7a1bac1350e9d 0x4d465343ad826a 0xec609a8cbe875f 0x33621ebc13514f1)) (q (w 0x4d42ea43e9826a 0x81609a820487e7 0x1b32203c1350bd1 0x4d42174411826a) (w 0x10de09a8d7e885f 0x25ba050c1350141 0x4d45af4463826a 0x5e609a817888cb))) (q (q (w 0x14fa23ec1351951 0x4d416f4499826a 0x127e09a854685bf 0xaca254c1350b99) (w 0x4d423f42b3826a 0x4d609a854a88ff 0x49a20fc0df083d 0x105e20b81250a3e)) (q (w 0x12e64f080291b75 0x1f6225ec5751095 0x174c42744bf8102 0x80c06c827c8a2b) (w 0x9f62a88a7e8407 0x237c42385bb0979 0x218c1c98391071e 0xc4406c885310d6)))) (q (q (q (w 0xb240b389d5134e 0x147e2e7884e897b 0x1ed2295ca0d126d 0x1984543817306d2) (w 0x2c0436386730c0e 0xac41ca838f0416 0x2572299c33510c6 0x17c42f9855105ea)) (q (w 0x1ea442b82070412 0x254c2f8420990c6 0x110c04385510e22 0x19744fa85930b22) (w 0x218c158830d0a56 0xaf42c081a908d6 0x8243ec853310b6 0xaf412c85810c82))) (q (q (w 0xd34001825504ee 0x216c19a88630562 0xda43ec885f0a66 0x1ccc1208d748007) (w 0x132c08f85f10f32 0x16c42e085c30aa2 0xc3c06c82c90702 0x6a4235830d0626)) (q (w 0x214a104c65b1242 0x15442ca85c50a26 0x1b6410482070be2 0x218c324893f1242) (w 0xc4408f873285eb 0xe0404682c90272 0x17142d884cb0b7e 0x248432d89a10b82))))) (q (q (q (q (w 0x1c42046c1a908d6 0x16542218087013a 0xa1c125808d0db6 0x17c464585070aa2) (w 0xbd414c820709ce 0xcd443182b10006 0x21ac299885b08d6 0xe0d4885f0fb2)) (q (w 0x141c2a882870119 0x82410384e70be2 0xac400183850cda 0x216c235833510c6) (w 0x217c3ec886b0a66 0x16c425e83808007 0x21e235886b0b82 0xb2415e82fb0701))) (q (q (w 0x81c64e830f04aa 0x248404385510be2 0x19a4336893f02ce 0x216c23580030716) (w 0xac443583350a66 0x147c42f8863105a 0x87427340038fb2 0x1a4446f8852810f)) (q (w 0x1454409408d8d8a 0x214a001c003023f 0xe4c1c784b109a2 0x11ac16f42099096) (w 0xb7e63282c28533 0x6410783f50ccd 0x119c36b8003061a 0x128c061856c85eb)))) (q (q (q (w 0x6416f853d0cce 0x15a4001830d071a 0x822061c2f5023e 0xe3c4358b0113ba) (w 0x30c42d8863072a 0x2360468b008187 0xe541c8838f10d6 0x30c423886310b6)) (q (w 0x77c23e8c8a8187 0x11ac13384091876 0x34a4001811f03bf 0x134443540038186) (w 0xe441c7844b0c9e 0x80a061c84b0726 0x12fa08fc4f90886 0x199c3bf837f0952))) (q (q (w 0x434082810b0506 0x214a082c0030fee 0x218c08280c38186 0xc08887f6820b) (w 0x1546b04105820a 0x90423581170ba2 0x1562b382dd0646 0x199c23e837d0ba1)) (q (w 0x89402a820f0b6a 0x159c16e83230482 0x15600187f7020a 0xe3c02a808d10b5) (w 0x218c43583950722 0x1fdc08888630186 0x11ac4b540038006 0xc2e9881280ab)))))) (q (q (q (q (q (w 0x148c5df4003909e 0xe6c1cb849d0a9a 0x2fa046c39d001a 0x43426340c3880a) (w 0x132c18e82e508ea 0x26946bd8ab6820b 0x1a7420d84448407 0x15141f486c5060a)) (q (w 0x36419482070432 0x48c00f83b90406 0xf8428e846b011e 0x2bc13085a905ba) (w 0x23e00a81110136 0xfa418284eb0bc9 0x27c08683290432 0x5409e8105011e))) (q (q (w 0xc742d4835d05ba 0xfa2047c0af04c2 0x16a404789ed0682 0x23e057831d04c2) (w 0x9ac13083b103c9 0x48e6c08cdc820b 0x812101c0810581 0x99c67c8c21169e)) (q (w 0x41418c83268413 0x2fa082cccb04d6 0xa0e2c285730b06 0xc6c18c808f0359) (w 0x361c1e081fc811f 0x7f61d4886511b6 0x131417ac47703c9 0xe9c08a8bb105ee)))) (q (q (q (w 0x13241e081b085f7 0x7f4597438588ee 0x21041c281030f26 0xc6c2bb880b1bb6) (w 0x1424133811d041e 0x9ac43282fb0e8a 0xa41348c6683fb 0x47408681091b0e)) (q (w 0xf2417d83a904ce 0x219413581fd03ca 0x9a41618d8684d3 0x47443281fd03ca) (w 0x76218dc26b04ce 0x8a4035823f008a 0xc6c0aa81a51b72 0x14241d4826704c2))) (q (q (w 0xf2413484c705f6 0x7f4432826b03ca 0x1ac04c4045874e 0x23c52c8175034a) (w 0xfdc022810505ba 0xf24134893d098e 0x142417d81fd03ca 0x984133826b074e)) (q (w 0xb6423e404590ca 0x27c1ae82410bca 0x5408281ad0ace 0x2fe2035c261139a) (w 0x4741a38d87144e 0x6c40f2806b04ce 0x472047c9cd04d6 0x41613380999b0e))))) (q (q (q (q (w 0xd7408280c718ad 0xf12063c86504d6 0xfc0198565011e 0x246c37886d5081a) (w 0x184c06a8c1d0996 0x14442d888ab04ce 0x9842f282d907d2 0x794084806b0516)) (q (w 0x9ac46980c702ee 0x21940228283013e 0x5dc0f28db90ab2 0x2194063884104d6) (w 0xfe133811d1b0e 0xcfc035c05d0bc9 0x2ec4262408f86fe 0x1194265891b09a6))) (q (q (w 0x9ac2d88511183a 0x31e45588d310ca 0x15ac5d882c303c9 0x35643284cb1236) (w 0x8e415480a90dd9 0x176c1c587ed0626 0x1adc35786730cc2 0x31c06a8c1d0a2e)) (q (w 0x1ac27c88ab0ab2 0x9ac1a688d30516 0xa646ed88c51016 0x210400a8267023a) (w 0x15a44328283011e 0x7940bc88da80d7 0x15b42ac847712e2 0x1ac1b483590892)))) (q (q (q (w 0xa646ed8841011e 0x114141803f002a 0x9ac12a856910ca 0x8aa01fc267023a) (w 0x2bf418a8cf30092 0x116001891d0cc2 0x306a035c0170839 0x2bfa047c1cb0fb6)) (q (w 0x31e00184fd09f6 0xe0206ac1c50691 0x423585f104fa 0xc4418982c9040e) (w 0x2cea082c65b1242 0x4264e680bf0932 0x27342628ae105e9 0x94463f813082ab))) (q (q (w 0x32441ba81a91726 0xecc4ac8aef03de 0x66c6e182d7016e 0x83c2e5855d0992) (w 0x132c1fe83a708ee 0x2fd402c8155041a 0x4242c2859f080a 0x2de012846b0b06)) (q (w 0x2dc0f283d304fd 0x16145fa859f00b2 0x27342c18109074e 0x2de012805988d6) (w 0xf4c4bd84af0991 0x30940cc410995c2 0x13cc28b41558006 0x71616c85be82ef))))))) (q (q (q (q (q (q (w 0x76c0f08d650f7d 0x2bf409e82088397 0xc444d5819883b3 0x2c1d78c5a83df) (w 0x1694086846883fb 0x83618c895904d6 0x8a600082dd1b59 0x86401f85d703f9)) (q (w 0xb7414f85671512 0x2564114820d00b2 0x8b4255822e841b 0x78c107846b0453) (w 0x8a20f1c20d10ca 0x9ac1b380570b72 0x120f1c20d03c6 0xbbc167865300f2))) (q (q (w 0x59c49b83130152 0xa2c1c389970cd2 0x4740d4887b11a6 0x58c06b81a50586) (w 0xd84420836906fe 0x202c3e3803f06ce 0x1c103834d041a 0x131c265801b0012)) (q (w 0xc0f1802f0066 0x118c57340058b2e 0x1bc38f8d870037 0x6c5f840a9823a) (w 0x8f4090811d1b0e 0x219423b84710d52 0x112409080a883c7 0x2a6432823d0f26)))) (q (q (q (w 0x140f185690ad9 0x2ec5c480988453 0x1aa411481b10206 0x78c2ae846b0152) (w 0xfc1b34099800a 0x2ee1e984e68153 0x240038bdf02c5 0x248c45541638132)) (q (w 0x2fda0f1c74511a6 0x4741b481e3144e 0x58c06b815906c2 0x2a443d8099000e) (w 0xb0a054c03f1082 0x1d14545899b01b2 0x47452b82271bb6 0xb7c1e78179077a))) (q (q (w 0x1404c84490176 0x2104106880b10ca 0x22ac4bb8792800b 0x11c42218cc715ea) (w 0x1c7c0bc8a031786 0x59c4c3866901aa 0x1d14199830f0cbe 0xa646ed83bd044e)) (q (w 0x1c16f83cf023a 0xb24420880b10ca 0x1984145830e8133 0x11041d985450d8e) (w 0x6428e811d1bb6 0x102c2dc8dbd118a 0xb24170809903ce 0x8344058865000a))))) (q (q (q (q (w 0x288a002cd63007e 0x2661ed80bd0ab2 0x11ac2c2858308fd 0x361a05ec1df057a) (w 0x1fb40b386690132 0x47442088d30516 0x79c164820d017a 0x298405482e110ca)) (q (w 0xb8443281e7017a 0x358c01f80050152 0x184c28b4099841a 0x295c513891b1156) (w 0x234c106880b0d4e 0x1fb432f89870ab2 0x376c6b1803f07b6 0x83400380d7023a))) (q (q (w 0x2a4164884111a6 0x2f604c8d63000a 0x1c5cc84af0125 0x47405e8d868127) (w 0x1405480990126 0x2ea002cd63007e 0x14017c0b7005e 0x25ea002cd630132)) (q (w 0x9340d3403f879a 0x26659889588127 0x162054c009170e 0x36a428b40bb8206) (w 0x22ac06e80bd8c26 0x191c629882681ab 0x57c08081ac81af 0x210206ec647104e)))) (q (q (q (w 0x35435b8673166a 0x128c2d3836902ea 0x22ac06b80dd1016 0x1d1400780170012) (w 0x191c413815f0152 0x356105841e801f 0x170c28b82ef018d 0x240c1ee89210d56)) (q (w 0x2b5447b8ad10c4e 0x6e406bc0eb15fa 0x202c45b88410516 0xf8c06340dd91a6) (w 0x170c2e2851705de 0x189c48189210d56 0x31e0cc88f703de 0xd8a002c00512b1))) (q (q (w 0xc2f7410188ee 0x58e00185fa8207 0x26da0bac00315b9 0xc2f341e38006) (w 0x8a600185ea841b 0x13a2115c00313ed 0xc4d6422d8006 0x536001814c845f)) (q (w 0x1952023c003008d 0xc05542398006 0x93600184528157 0x292128c003091d) (w 0xc22e40a58006 0x9f600183a084d3 0x14e213fc003073d 0xc0c742838006)))))) (q (q (q (q (q (w 0xe0018416831f 0x1aac09281710a2d 0x2c4431389030c36 0x6e419980db121a) (w 0x6fe0df876c82e3 0x363c0dc8a050f25 0xa7e45588410ab2 0x50a07fc16d01fd)) (q (w 0x6bc34b4143832e 0x6be13585a482db 0x78a154c2af0411 0x16cc16681e3841a) (w 0x10c435442af8622 0x7427e8250859b 0x49428b851b07ca 0x197c30e8987024e))) (q (q (w 0x6cc18881ef0092 0x53c001425181b6 0x66428b851b003a 0x18743028987024e) (w 0x239a001c0db0366 0x29c24880cb0c2e 0x7617781b3024a 0x13f41f182af0471)) (q (w 0x145c28d814f0042 0x187c48186b70332 0xc4c177801d0c32 0x1bdc32f8a1d0b8a) (w 0x6cc06d82510006 0x3bc561400389ba 0x8623582fe803b 0x9ca053c2010f25)))) (q (q (q (w 0x7a412940cb96c2 0x4960f283a3072e 0x2b4a093c49d03c9 0x1b6443686a90aa6) (w 0x3274417414f927e 0x16043de814f0d52 0x82c12a81270af2 0xe64065831d0f3e)) (q (w 0x49434081e903ca 0x1cd442440cb823a 0x32e0f280cb024b 0x1272092c12503c9) (w 0x32c093cbd70a9a 0xf9c2c740cb83ca 0xe241c58c2f05e2 0x4720a7c6690d56))) (q (q (w 0x83414141b384ba 0x13c421a802307be 0xc0a011c0770296 0x2fa0f2c0fd0076) (w 0xbe4222420181a2 0x6ac08e420d860a 0x61662781848357 0x2bac1a68c410345)) (q (w 0x30623b80c084a3 0x94e04e842b0129 0x340d48d3b0229 0x26c0db803b05ce) (w 0xf241fd42738a92 0x19403180bf0016 0x4e40688097001a 0xec13981e50266))))) (q (q (q (q (w 0x26c17381b701fa 0x229a031c5490352 0x15240db40658d32 0x9cc01d809a84e7) (w 0x91c21b42738a92 0xd12141c2a3054a 0xa342f286df0652 0x94c141824714b2)) (q (w 0x2fc04f80330852 0x118c17b8af5098e 0x79409c813301a2 0x9cc031800d0352) (w 0x26c07e81b705ce 0xdfc0b541338a92 0x6a4095818d032a 0x9ec1738009000e))) (q (q (w 0x18c00681150856 0x4ae2a4809b0266 0x5ae0db81a904a5 0x2c0b5823f0069) (w 0x6a409880cf0706 0x9201ac09b05ce 0xd42f284d30af2 0x3f413984bb0256)) (q (w 0x454214811304f6 0x4cc031800d09c2 0xa7a01ac5490136 0x179405a85b103d6) (w 0x132c1738443000e 0x9ec214842b04de 0x4541398253054e 0x13241e980650352)))) (q (q (q (w 0x26c09980fd006a 0x18c0068549036e 0x5fc0ab8444816b 0x240d489290262) (w 0x2a089c2e70136 0xe0c0898301048e 0x94c05a85d906fe 0x9cc0d480350992)) (q (w 0x6dc13d80fd05ce 0x26c09981150856 0xd6031800d0a92 0x10f2031c9fd0335) (w 0x29c45540b588c6 0x44e23884c281fb 0x6c2095c29d0239 0x93c08e40f381e6))) (q (q (w 0x4ce48c81348263 0x2f5c0cf826d0541 0x70c14d813301e6 0x273401288870336) (w 0x3e401a8505016e 0x642099c0630846 0x57400d805f013e 0x4020abc1330352)) (q (w 0x5bc251815b019a 0xb9c04d8133006a 0xdfc0ab410180d6 0xb9c08081b700d6) (w 0xb9c04d859d0266 0x17c02d813282af 0x16e0db82e70202 0x33e06783770315))))))))) (q (q (q (q (q (q (q (q (w 0x118c04f837f0491 0x25c123841101a2 0x97c00880411402 0x6dc02f80cf00d6) (w 0x26c173810102ba 0x10420b5c1a90266 0x46c123846301a2 0x2560208097012a)) (q (w 0x13c04bc3c1017d 0x62c030809f01a2 0x254008837b0322 0x55c067816b00b6) (w 0x6a4080815d00be 0x6dc173809b0266 0x5b40d0401180d6 0x6a425980f904a2))) (q (q (w 0xd60998011006a 0x5240c281c90929 0x4401a8a050422 0x2f5a008c1a90266) (w 0x73c5758c4f1bc6 0x92c12940359592 0x16e231809e809f 0x17e26383ad0991)) (q (w 0x472030c17518e5 0x308408e406b84b6 0x33e1b68388812b 0x472080c27f156d) (w 0x414357411b8872 0x19843ef83108267 0x4720abc6f90dde 0x2ed408e416b83b2)))) (q (q (q (w 0x2e1448281d882df 0x82408e4175823a 0x6160ef811c82ff 0x2820c5c92d1125) (w 0x1af2050c18102f6 0x7a0b1c52102c6 0x5ee06c80eb00b2 0x37f20a6c14d0be5)) (q (w 0xa0a0c0c4cb0972 0x53c2ca418d8682 0x34c408e414f8896 0x174c0cb882500aa) (w 0x15602a811c8323 0x64443888250102 0x31cc0118c2e8323 0x189c357868d0332))) (q (q (w 0x112c412817b020a 0x20ac3f98289103a 0x6442e9881f0f42 0x662011cdc312b2) (w 0x19b4313838706a6 0xcd4412817b020a 0x8c40d88a10ffe 0xfc25c40238322)) (q (w 0x64600a8022807f 0x41406386af02ed 0xa2440e818102f6 0x8c40f882b0fe6) (w 0x20942e985970322 0x19b41a98386818f 0x4a45fe81050332 0x5ec449803f003e))))) (q (q (q (q (w 0xcd444e881b08d6 0x31c3ff88251142 0x8e44380230322 0x8e011819700c5) (w 0x17c45aa82010369 0xaf201fc49908d6 0x327423e82550b0e 0x18e2d782070436)) (q (w 0x53a063c2930e61 0x33e33480cf0db2 0x4120a7c1050cd9 0x30bc05b86af01b2) (w 0x76c64e87c6820b 0x129c17e82e282ef 0x606122811c82f7 0x2f62047c2bb011d))) (q (q (w 0x353c14141918052 0x1cbc0e982210116 0x20414b8def023a 0x27c086844b00e2) (w 0x254400a80c9102e 0x168c5eb407192be 0x16c501801b09c6 0x1674412809f067e)) (q (w 0x2484657838680b7 0x1adc35782b50ce6 0x1e8440f8c731a3e 0x3346a582b2832b) (w 0x205c0bc801b0f46 0x36c41188041032a 0x74c02d8d4f1a82 0x23c3978def0b3a)))) (q (q (q (w 0x1c43f982890006 0x205407f8825027a 0x232c2a987a1103e 0x25440a1881b09e6) (w 0x1fca00dc02312be 0x205c4d380151806 0x37f420984270d56 0x257c4a8801b003e)) (q (w 0x13cc27a88cb0046 0xa0a00dc81d1036 0x4345b7832705a6 0x62c020c0c90442) (w 0x540a88081023a 0x131a038c023032e 0x1af426585211c0e 0x23d4490822b0b8a))) (q (q (w 0x19a433680d901ce 0x12942fe83871492 0x165c44e855300e2 0x8c4af895104ea) (w 0x174c3db835306ae 0x34e42fe8a4880e3 0x346c08040cd894a 0x5441dc818b0252)) (q (w 0x1c400f80cd002a 0x174c1ab83530f6e 0x8c0cb895f0036 0x1aac209401b8b2e) (w 0x33634786b280e3 0x47404582210319 0xa5c39780fb1a6a 0x5440b80c90896)))))) (q (q (q (q (q (w 0x20ac4138ded1046 0x302416c85e48117 0x1e8c24f8c5d0b0a 0x182073c25d0f16) (w 0x136426d89f5130e 0xe1c49c866f0ce2 0x39a030c44b0aa6 0x35a04fc09f01e6)) (q (w 0x27c06bc01f1bfa 0xaec6f7806106d2 0x1cbc596811d054e 0x207c176844b1a6a) (w 0x1fcc13a88251036 0x20ac41385530116 0x27e6f688171046 0x1cbc6d181710005))) (q (q (w 0xe41587a1103e 0x1c52073c45b08b1 0x11c423983d7023e 0x16c2868b690b06) (w 0x5ea02dc115104a 0x11c4288844908e6 0x246408a805b026a 0x176c336405b904a)) (q (w 0x37ba07fc5ed01e7 0x16e2a980e700b6 0x207c40a800301ae 0x37b43f9881b1056) (w 0x22c1448827013e 0x8c2cb801b1046 0x22e1698b368007 0x20408e80411bd9)))) (q (q (q (w 0x2692020c0151b86 0x37b40948d1b04fe 0x370c020801f0772 0x174c3db895f002a) (w 0xae40a681ee8083 0x2cb41a7836b06da 0x22543db8d1b00c2 0x25646f685530ba6)) (q (w 0x254413a8dc300ee 0x257c0208b210bfa 0x165c00d80030046 0x31240ab85c480c3) (w 0x174c428805b02d2 0x25442a985fd1642 0x17241a781ee80b7 0x257c02d8dec80ef))) (q (q (w 0x256403b8d390082 0x10459085fd00c2 0x165c01180030ba6 0x2b4400f40038036) (w 0x47200dc2c9066a 0xf0406140418f16 0x17c282809680b7 0x45452f80be80bf)) (q (w 0xe001888680c3 0xc0dc80231bd9 0x63c4994003910e 0x1de26886d90db6) (w 0x205a04bc2b90715 0xcc404b409f87fe 0x9746648204812f 0x35e10e847c8187))))) (q (q (q (q (w 0x58a086c7eb0931 0xbac11c411f83c2 0x82c03d83150626 0x14c03040498092) (w 0x14e05f83c1022a 0x662030cac10b06 0x4a648e86610092 0x183a09ac3390b89)) (q (w 0x389a041c0830452 0x68a0a1c94d00ce 0x198406a414d946a 0xe742bf41518d3e) (w 0x3400980cb0732 0x153c05e40cb802e 0x4061dc810082af 0x4d639781351055))) (q (q (w 0x2aaa0b1c2e30701 0x99c08e416983d2 0x5ee10f811c82e3 0x4720c5c2150239) (w 0x99408e418d854a 0x65610b811c831f 0x4720cfc2bf0239 0xa543cc41b19502)) (q (w 0x70e4e7811c836b 0x4720e9c5250239 0xa545df41d99772 0x77e5cc811c83b7) (w 0x472090c1210239 0xa5422f41e19926 0x7ae62e811c83cb 0x32420f7c96b0239)))) (q (q (q (w 0xa540eb4201852a 0x8261f9811c83af 0xeaa10acdc70239 0x81408e4217852a) (w 0x86e61e811c840b 0x47210fc42f0239 0x10c08e422998be 0x8ae154811c8087)) (q (w 0x472118c46f0239 0xa540c942138426 0x8e62ab811c8327 0x47201ec2950079) (w 0xac08e40198032 0x5f60be811c8057 0x472110c2210239 0x67408e423f9b7e))) (q (q (w 0x19e033811c833b 0xa62122ce270239 0x298408e4247852a 0x92e141811c8493) (w 0x472093c1270239 0x50c08e40c38186 0x50e008801e823b 0x4d2127c00315d1)) (q (w 0x2b346268da3128e 0x27201ac81d006a 0x110c04481cf0616 0x145c58c82a7189a) (w 0x1bdc33989870716 0x7c40c8a0f0df2 0x2074073870d006a 0x154c18682891022))))))) (q (q (q (q (q (q (w 0xd612788231056 0x6a40a084310239 0xd6127830d006a 0xc3414480ff1021) (w 0x276105882b0aa6 0x1bd41d989f50bfd 0x206450780ff92aa 0xac404e80110286)) (q (w 0xa242a980350416 0x208c413882b1022 0x69a01ac30d103a 0x2ef402e82450182) (w 0xc42060c56905d2 0x1d8433081cf1656 0xdbc1a78def0df2 0x154c49c80e7141e))) (q (q (w 0x227426885d3066a 0x174c060801f12be 0xc340338887006a 0x108a060cded049e) (w 0x3040d4811d0862 0x176a060c24f061a 0x282c4af811d8aa6 0xcd42f6866d061a)) (q (w 0x221c01a85d312b2 0x3fc2e241358182 0xac4505895f0aa6 0x174c4ac8335061a) (w 0x4d40cd814309a2 0x254444380350182 0x289c07781d8806b 0x39c397870d1586)))) (q (q (q (w 0x208c04f8553052e 0x2fbc5618dee813f 0x21342a98d9701ce 0x27c2e98dc312be) (w 0x19c0658887066a 0x27e1278035061a 0x3060a984590e31 0x1cf423a8a110525)) (q (w 0x27c6f640ff9106 0x2b0c14d409f92b2 0x142c21881d901de 0x4fa09ac1a90392) (w 0x1ef407781a11586 0x24041dc80ff0862 0x4d445388ab10e6 0x440a18887066a))) (q (q (w 0x19c01a809f0352 0x2544065824f061a 0x32e2688100813f 0x2740b9835507d5) (w 0x19a449f82b10416 0x256404f895f0bda 0x1a1a04ec887066a 0x1a4420182cb0206)) (q (w 0x1b1c36284150cc2 0x27a42e9804d00fe 0xe942a9820b0c02 0x20dc42083d91062) (w 0x13640887a5107a 0x205c543834f126d 0x1be41dc86730cc2 0x154c1058a0f12aa))))) (q (q (q (q (w 0x257c4ac84d1066a 0x2740088143009a 0x1fe2b48035013e 0x105426784d503c5) (w 0x255407280ed00f2 0x24041dc8a330a86 0x229c4558be710e6 0xcd403f87bb1146)) (q (w 0x2740088143009a 0x27c01a8569061a 0x1a2c518403592a2 0x82c0b388f50626) (w 0x1e61d280c6809b 0x33fa03fc3cf044d 0x846d1872f0982 0x16405d80d901f2))) (q (q (w 0x11ac0118051061a 0x27641580350b2e 0x246c18982c50b21 0x81c15385810aa2) (w 0x104638859b174e 0x5a458984c10362 0x2ec06c80f90042 0x46c18685df00b2)) (q (w 0x8c2cb805108d6 0x7445f14041806a 0x53416381a7013f 0x3140f384cd146a) (w 0x65423e81c50b5a 0x11ac08d821b0302 0x31c0208950818f 0xd42ef802300a2)))) (q (q (q (w 0x7ca020c597061a 0xe044ff8ae7018a 0x16c422181b50b7e 0x170c28d88170aa2) (w 0x24844c380d3141e 0x19b4338801f1bfa 0x209c40e85ed013a 0xc342ef88110512)) (q (w 0x27601a846b0082 0xbc02c80bb0325 0xecc0ed40c588d6 0x31e06c80f5096e) (w 0xfac1a7835512e1 0x17842f840ff8562 0x3fc33682071242 0xcd44ac819b0bda))) (q (q (w 0x104062801f110e 0xd42cb802300a2 0x2764a8809d061a 0x205a062cb970b71) (w 0x6d207fc82701a6 0x11ac14385f10486 0x4d6120847c8207 0x4fe09c8303140e)) (q (w 0x364063899d0625 0x5061868207027e 0x4e450789a9018d 0x5042f885070aa2) (w 0x11ac0e484d10422 0xc3408181430352 0x46432f40c7866a 0x3d4189802103b6)))))) (q (q (q (q (q (w 0x81c09f80d901de 0x2740d4802300a2 0x165c020846b0206 0x58a07ac30d006a) (w 0x4e410080ef0a5e 0x322c28381fb03f2 0x177c011805101ea 0x11ac081809d0352)) (q (w 0xc3401a85970082 0x144063819a81eb 0x4408680410046 0xc3401a85df013a) (w 0x82063c8870b2e 0x4ec07780d108f2 0x84407a832b0272 0x31c457828f0392))) (q (q (w 0x8c028810d110e 0x27400881a90bbe 0xd42cb80410206 0x7740bb4021861a) (w 0xd64fc82cc8047 0xd2010c0211049 0x2a2c38f81bf001e 0x5401b400f8352)) (q (w 0x8400a8778806b 0x5601080350006 0x162201ac021006d 0x10645588a708ea) (w 0xe0204ec5f90965 0x31e0e381e903ce 0x92a01ac035049d 0x41c0f0832905a6)))) (q (q (q (w 0x1c004800d02f6 0x93c077c0c901a3 0x15441240f5806a 0xc9a02ac0f5006a) (w 0x27b4265832b007a 0x154c6cb84e516ea 0x257c4a8844b052e 0x32444380151b86)) (q (w 0x15412780350216 0x201c4d88100807b 0x1fcc3ce87fb0c16 0x7c2cb80150042) (w 0x32c42240f5807a 0x1e9441883d9107a 0x1392065c0151022 0x13442a98a2702a6))) (q (q (w 0x41e43f82b710ee 0x2064411855309c9 0x289c6f041199056 0x1f3a09cc4d108ea) (w 0x4e408084e50aa6 0x112c08c895f0896 0x165c06480cb020e 0xf400f801500aa)) (q (w 0x2da01ec24f01ea 0xf412780350216 0x81c1a88c9c806b 0x24fc33985f10fc6) (w 0x16f435b85511012 0x26c44078c2f09ca 0x843f987fb0c16 0xac401a803d002a))))) (q (q (q (q (w 0x370a05bc055110e 0x1cc0ff40cb802a 0x20ac40c80ff02ca 0x221c065824f002a) (w 0x33a039c055006a 0x33e22585bd0f9e 0x11ac28080630bed 0x33c49f8825002a)) (q (w 0x32c158853b00e6 0xf401a8887016e 0xd4411a406380aa 0x1f8c01182f106da) (w 0x1adc29686730c0e 0x34c61784e502ca 0x112c03180f707aa 0x93c01080b70196))) (q (q (w 0xd400f803d0a76 0x256402a88870562 0x9c409540238336 0x8c411082d50186) (w 0x3ec01d858d000e 0x1e0d480210446 0x16542cb85d300ed 0x35ec06480070562)) (q (w 0x1e2404d82e7036e 0x8c01082230286 0x1e0c3be87730ef6 0x1e5c3c78553002a) (w 0x165c02840078006 0x1e00380031b0a 0x88c0d485f90291 0x23f200ac0210046)))) (q (q (q (w 0x27401ac31f1bc6 0x88c00381a90d92 0x1a01dc0210046 0x1d12003c03b002a) (w 0xd43b685f90376 0x1e4c00781a90d92 0x88c00180071082 0x842001c0210046)) (q (w 0x6a442a81c90bf2 0x88c001824f105e 0xd34001c0230042 0x3e1248002800f) (w 0x1e4c14581751119 0x56001880b000a 0xa010c17f0005 0xde40014023891a))) (q (q (w 0xee1bb8002806b 0xa01ec2610005 0x5c4001405584d6 0x1ce251800280c7) (w 0xa03bc1610005 0xd6c001409d86be 0x30e0ae8002816f 0xa065c1590005)) (q (w 0x56c00140cf82be 0x3fe1b0800281eb 0xa080c3650005 0xd9c001410786fe) (w 0x4ae00382588233 0xa09cc2dd0005 0x63c001406b80d6 0x52617080028283)))))))) (q (q (q (q (q (q (w 0xa0a6c3590005 0x148c001415986fa 0x5764e0800282b7 0xa0afc5670005) (w 0x74c00141618386 0x4de09b800282c7 0xa0b2c0071881 0x77c0014171983e)) (q (w 0x486090800282eb 0xa04ac0950005 0x1c2cc417b8b56 0x606204800282ff) (w 0xa0c7cd030005 0x272c001419383ae 0x66e34b8002832b 0xa0d0c3250005))) (q (q (w 0x85400141b18412 0x6ee5638002836b 0xa0dfcdbd0005 0x8f400141c38bc6) (w 0x71e6438002838b 0xa0e7c21f0005 0x2d6c00141d387de 0x7664c5800283af)) (q (w 0xa0efcbe90005 0x45c00141118222 0x78661d8002822f 0xa0f1c31d0005) (w 0x1c24041ad835a 0x7ee245800283f3 0xa0ffc2e50005 0x13dc00140438086)))) (q (q (q (w 0x82610780028403 0xa107c22b0005 0x6bc00142138426 0x6600c8002835f) (w 0xa10ac3e10005 0x2c4001421b89ae 0xe601c80028163 0xa10fcb4f0005)) (q (w 0xac00142218bae 0x5b60b680028057 0xa0bec17d0005 0x8fc00142278b52) (w 0x8c600384848457 0xa0cec19d0005 0xb400142359592 0x8f64da8002805b))) (q (q (w 0xa0c2c1850005 0xfc4001408d811a 0x1160038044847f 0xa0b5c16b0005) (w 0x1c024400383fa 0x1e00381288093 0x254094c49b0409 0x67c0f54095843e)) (q (w 0x2262948088833f 0x154c0c58563141d 0x8ac1f48335003e 0x1f9c71b80251b16) (w 0x1ac05882011ac6 0x7ae0318d8900c6 0x5f4083819f0361 0x33f20bec2e7036e))))) (q (q (q (q (w 0x5f60be806303d6 0x6340ac818b08f9 0x87c080811903ce 0x40600c817d026e) (w 0x200ac0151081 0x4040318119813a 0x1cc294818c82fb 0x284142418b81fe)) (q (w 0x161c25682c30bca 0x8c18b837503c2 0x7646a1810701fe 0x66406c8121001e) (w 0x4a2050c3bd027a 0xd607f803502b2 0x10fc22185bd046d 0x6340c18033054e))) (q (q (w 0x240c4fa803500e6 0xce01580190c52 0xd4094c0230251 0x154c07387070366) (w 0x2843c781d50efa 0x5f400a802b0066 0x2dc00040338202 0x6408080330316)) (q (w 0x4a407f403382fa 0xb9c0db81070366 0xec0988088806b 0x62c17381b70336) (w 0x640be8033006a 0x28d40ba40338202 0x45c25780fe806b 0x48400781d914ce)))) (q (q (q (w 0x3e031816b003e 0xe1c4f58c731061 0x103a01dc369020e 0x5842f28057036a) (w 0xa9c25684250b02 0x1aac01d81d701fe 0x18a448189f50cd2 0xee01a8063001e)) (q (w 0x45c56f802301fd 0x18c3e981d90366 0x75a01dc0350076 0x1df42a98b2d054e) (w 0xec3c78d7b03aa 0x13ec13e403b802a 0x146428d80eb07ce 0x1aac16483150a82))) (q (q (w 0x3fc223865b14c6 0xa9c3138903165e 0x3c2258207022e 0x228409081d903ae) (w 0x2324407884510fe 0x5401d88bf0f2e 0x40401a851d00c6 0x9400d400f8066)) (q (w 0x471b87e716f6 0x4f400780159b12 0x13bc066400f8202 0x3ac1fc85550d36) (w 0x134422583b90086 0x342c0538483036e 0x88c0a1826f00ca 0x3e6f68033001e)))))) (q (q (q (q (q (w 0xb240c681670f65 0xcd40b780ff0cd2 0x10cc08b80348037 0x4440e1821302f6) (w 0x3c057800f00c6 0xce19a81de801f 0x83c21f8443046d 0x27d4019843300ce)) (q (w 0x23ac35b86b10ce6 0x60c1538037005a 0xfb410d81a50056 0x83c21f844300c6) (w 0xce007843300ce 0xcc0c7801b106d 0x3c01b802b0936 0x10842f2401b80c6))) (q (q (w 0x12b4652858709be 0x76408b80ff0046 0x840c1801b006a 0x16da00dc06300ce) (w 0x69c00486d7013a 0x2e540168ac50062 0x3c00d80190472 0x660fc82928013)) (q (w 0x1cc1b483bf0329 0xae16488ff033a 0x24dc61f81cb0801 0x19844d388f50716) (w 0xdcc1b885310ce6 0x98c18386b70d56 0xcd400082c90826 0x13446c583b91c6e)))) (q (q (q (w 0x2ac35588ea8067 0x13fc281844d0f6e 0x289c21880331bd2 0x32c03b81fb03da) (w 0x134400c81870056 0x362c6c483350772 0x471b87e710f2 0x242cb802d003e)) (q (w 0x6c67e800f0036 0x10c40b681648013 0x6ec259801b8346 0x2600780090352) (w 0x2bc01080d102c9 0x26004800f01de 0x33cc022807d175d 0xfa2007c0eb0cc2))) (q (q (w 0x86035822b033e 0x101a015c0b91015 0xb60fa81f703e6 0x2019c0791089) (w 0x128421d4035838e 0x4ca01dc10907a6 0x1f9c0758b19066a 0x33f45bd8d891c6e)) (q (w 0x6dc004801f02a6 0x6c40d580210076 0x53403980230292 0xd400480630282) (w 0x18c08c8021812a 0x3d406181688047 0x4f400a40358012 0x5600481850042))))) (q (q (q (w 0x5417382290069 0x5601180090042 0x540f7846b015d 0xc425040158012) (w 0x8608d81a702c6 0x8ac0ce85d90125 0x2403583e90042 0x73c0b44021802a)) (q (w 0x240108229026e 0x6141004021802a 0x8a2010c0090042 0x33c0c281690232) (w 0x54004802100ee 0x32740b981228013 0x301400440158562 0x8e0408bae8043))) (q (q (w 0xc613b8bd302fd 0xd613c8bd30461 0x25c64e80310fc5 0xd43e440318562) (w 0xd61588c9d0062 0xee0ee81770f49 0x2c62021c0550af9 0x190c095404587b2)) (q (w 0x18e040800880af 0x6fa020c041115d 0x27c0d140678816 0xf1c0ed406b834e) (w 0x43a03cc00908d6 0x16623580590412 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1917106),(1,824253301218672775),(2,1761392),(3,1072090532207275337998464704534),(4,1589294),(5,98967590600839),(7,8782793444687689912200258174320671),(8,1761313),(10,50183022305175722226365433067197554730),(12,36574212292842992492085273),(13,87971601784865),(14,87421443268753),(15,1753174),(16,113262718074944),(17,927841582622040095),(18,1917143),(19,128658295873575),(20,14161666199),(21,113647513509919434832543798),(22,963876982684205190),(23,129208120172679),(24,3568530311641635819797157393001582385713922080),(25,846820508001962237848195694647),(26,225993552208042804088676229647350201509996499757694986),(27,12215115830),(28,1851539),(29,20267261987),(30,15772000427),(31,581901641457356845708838412441),(32,69521130518904649514606624),(33,129758144315531),(34,106393072729634622774181920),(35,4021867640762111950892),(36,767557282543071790373213003798),(38,1022603459960624828984276213807),(39,8597106069191733158024),(40,1058472916629209118),(41,7933054828629255012505),(42,15771984011),(43,1819512526527094794),(44,71032915266495503874064518),(45,71032324957188093201932482),(46,16443367530),(47,7933032308981179293846),(48,8670987646370668101785),(49,13019766815),(50,126454441230369),(51,129207784562827),(52,8053825565),(53,7896026206101379883147),(56,15200662105624071036960),(57,106664641511558),(59,10671579275),(60,71032915266505951650693254),(63,968387733029593223),(65,23575307996200166655868934),(67,1058472919314014343),(69,100617461899414),(70,1892547),(71,4169401060404111015953),(72,66527500755034),(76,87421577379952),(77,10604445729),(78,12013887643),(81,279800745413397015364444094489),(82,20106885910746344471045829746059583510),(84,87421443268720),(86,15704932439),(87,1917111),(88,15705063571),(89,7896026205551422775430),(90,954876934013599889),(93,1058472920454783123),(94,12987210473003794833496),(95,116561924391106),(96,510074821684515387709254467616),(98,8671010170416051601546),(99,134150217613446),(100,126456119214177),(101,10671595675),(103,10671579283),(105,279803768576604373966018437152),(106,93696215596118192817561625),(107,1040430481513177223),(110,3691680832047063111296943720226842),(121,97020761604570819439550502),(126,10604118049),(127,12617924778),(129,1058472918240010287),(130,38385819395969876179769427825724416032),(131,1548445),(134,1058472920589451458),(136,1499214),(137,118761685950662),(138,977399330331181209),(139,15235260584),(142,127243907135468945453539366),(143,4206335084793312657414),(146,770195809891303502),(147,878282200948195374),(150,927841582420713503),(153,13024441714077078052886),(154,101716906573991),(156,1499315),(159,65288709626221914680901768),(161,704545),(163,1916979),(164,1466515),(167,11843850093359666749462),(168,103669853607938883508887577),(169,13825605713),(170,1002817873374779577945752330262),(171,106391228194864679462043680),(173,15168323767),(174,12617924747),(175,12282282134),(178,87421577379936),(179,3383607),(180,1040438176349503622),(184,87421577379904),(185,11142297321521979711530),(188,7933054828628583522439),(192,1851573),(195,15704719384),(196,100065222270992),(200,118211661652169),(201,1035928529676689455),(208,87421577379960),(214,12282183830),(215,15772475531),(219,10604380193),(221,10738720925),(222,10671554593),(224,10470162465),(226,129204562944139),(233,87421443252310),(234,100066161795102),(237,8523413684433464639535),(240,15772434605),(241,824252749852000390),(242,7711662360793385918495),(244,124804368777350),(248,14905419600110310195234),(253,1053929734382108806),(255,13356163207),(257,5829855727767865909295),(260,15168364691),(262,14094377141),(264,10200817688),(266,15168356535),(267,8486470661088258187311),(272,15772082349),(273,12214255649),(275,12349530247),(278,930967483754975380807849967688),(279,1823983689890258962),(281,126456119214144),(282,10671595665),(286,10738720907),(287,12282314909),(291,8671010164368804855855),(294,14942371661443848871953),(299,11806735945873540644896),(308,247617025176164644919093821456),(311,10604183585),(322,963870386419859479),(328,299616552525263421529146122272),(342,8486430098996811202592),(347,569514683359232170312969084960),(352,711652310518538270),(360,13893214406),(365,127008760848519),(371,10604478497),(372,118211392823431),(377,113647513365766309310562358),(388,8486322012607902048303),(400,1035941171509780551),(442,98968060395688),(474,16376414418),(477,34155991763780352531103776),(478,129206509478058),(485,12987016787981905887309),(501,279794095989347741577211330592),(521,12987052816778924843040),(530,111229661834623443360555056),(534,436899197472727065),(548,14430150834),(551,36574175493948582075613232),(555,711652308370792478),(560,7932924208287813410846),(562,8670987644721400709314),(565,15772475619),(569,118211795427475),(570,14362542169),(571,14430134419),(573,257522661221303457866307723295),(585,86748064946293707244830742),(587,15168348338),(590,1917123),(599,15235440819),(601,10470228001),(626,279805884528870633537433624608),(627,129208120033446),(640,1040455771018674311),(642,118211795427478),(647,36574175471421784959795225),(648,2007253),(656,194621209395299),(659,936862532618076299),(685,412439344547089440561368749610893110755334),(686,15168323762),(687,87421510426769),(694,115462613909610),(695,113259362123823),(705,15168364757),(715,115),(718,118211795460249),(726,15168086194),(731,124259176693906),(739,15839617219),(749,127243907094936548807204902),(758,11806425149669892284448),(760,129208187412646),(763,8671010163818981802118),(764,100616052662425),(769,91277921235013572783104045),(770,3514655),(771,3547439),(789,12214599737),(802,123617129618052973334986786),(812,2892087),(813,3449143),(818,63169953157563434016129046),(825,3547457),(832,1035908187906162790),(841,465523393786755840861655188370248951742470),(852,80273610948720),(860,80273610948728),(875,15705358563),(884,1819518578539003956),(896,54103894832584708849975328),(901,8486322008206566809616),(975,819735405792378934),(1009,11806425149670160719904),(1011,15704965174),(1084,15705161806),(1133,9664077871),(1146,3383655),(1150,7158160946752088260742),(1152,126451421356128),(1153,3383583),(1160,126454038577241),(1161,69518842983037269615321177),(1164,129206509478033),(1168,3449209),(1171,36573843362457421347078166),(1183,3383599),(1185,118211393175687),(1188,299615645461932312132019552281),(1194,36573843430029008950460454),(1200,1035907085978312785),(1210,118208171581593),(1217,299615645646426766220475121711),(1219,3514721),(1228,240186664156269352916145717279),(1229,19647073926779507122053142),(1235,3383639),(1240,117659958714422),(1249,29319845722916825407553568),(1250,7932924192900087103622),(1262,2941271),(1269,85768417288256),(1274,3481969),(1284,1035877396009836583),(1287,113643491624268673533354039),(1295,34155991763778153507848224),(1299,87421443252359),(1302,118208171557011),(1303,10671570967),(1305,31435871654542306642878486),(1308,96718529974000387191210001),(1309,13872496541113814548536),(1312,299615645461932318730632953888),(1329,3449191),(1337,113259361861679),(1360,19647110851799450076315670),(1361,819734300642893855),(1363,1022417731398590602),(1382,118208171548817),(1395,129206576603275),(1401,299615645461891771489036132384),(1406,10551929453568162258970),(1409,8523332624588779700362),(1412,819738700904136727),(1417,12215058489),(1420,12987052816778589241376),(1426,1445708812874612768),(1430,34155991687204313848217632),(1441,972895730301067417),(1450,127008761258150),(1469,15704768542),(1472,128653464518689),(1512,129206508937297),(1523,1035927976296177703),(1530,129207784546474),(1532,113259362254895),(1537,12617969311018801094687),(1538,113260301385775),(1564,121510397894802),(1580,113259362074671),(1587,65289927304997658451706002),(1589,113257751109663),(1593,12987016787981905813536),(1594,13577348635934797389872),(1595,111225640025577860217970735),(1601,833266547921461360),(1614,11142342363015744405542),(1628,927841589400092719),(1634,279794095952431733781381193750),(1639,4464580488031405129753),(1646,8486430115490425069607),(1651,98967590600800),(1652,8486186877128538316823),(1656,1035927977906790439),(1662,1917024),(1669,10603937825),(1687,927827294809350172),(1713,1917040),(1725,927828391167139870),(1731,113260301778991),(1732,1917048),(1747,12987435652984156684320),(1765,111225640025575111036100625),(1773,1035927977369919527),(1776,113259362320431),(1782,1884256),(1789,14362214489),(1799,4665330586742711273958622269661216),(1819,1916992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2576111 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x37b415b820301a5 0x2402c807d855a 0x166002809b1626 0x2402c802f00f9) (w 0x166002809b1626 0x12dc34f800f1971 0x17dc0ed82070766 0x165c004846b00a2)) (q (w 0x34c6c3400f803e 0x2c4c1568309056e 0x171443f407d8136 0x12dc4d386ef0102) (w 0x17c427385510766 0x6040f0800b043a 0x1f42358051001e 0x16400f828508ea))) (q (q (w 0x26c58985970012 0x5a416d8500801f 0x16623581af0072 0x8cc156832b044d) (w 0x1e2416080d280fb 0x2408880810113 0x24c04084568127 0x1f46c381110012)) (q (w 0x44203ec0090136 0x16403e409380c6 0x53c2f6400f801e 0x18c43d87fb10fe) (w 0x165c02880090042 0x20f40a8803280fb 0x51c66240338e62 0x1fec06d887b012b)))) (q (q (q (w 0x3c00480630e6e 0x12031c0210136 0x1e0c04d80090112 0x1c9c01087790666) (w 0x2543c9408980c6 0x1c9c3bc8089050a 0x3c04d802100c6 0x3e00780af0012)) (q (w 0x2ec01781af02d1 0x4400782ad0043 0x1408282ac80c7 0x211426e80111062) (w 0x1fd45898731106e 0x20dc09980448113 0x211401981bd108a 0x22400f8b091626))) (q (q (w 0xce3fa8009001e 0x18a022c1710345 0x3c08583230656 0xab2031c0330272) (w 0xc8c065832b0966 0x8542358aa7035a 0x4e400781c500c6 0xce01980af0066)) (q (w 0x203a031c1c90421 0xf9c48980470c06 0x10945968911090e 0xac46d3844b01a6) (w 0x19bc4fa8669127e 0x11e2f68671130e 0x229c45789010bb5 0x226004880117ce))))) (q (q (q (q (w 0x840448047056d 0x442f6866d0ad2 0xcc0078009000a 0x27406240979626) (w 0x5a416d81a70b6e 0xe623581af0072 0x1d14190801911a5 0x165c15b80471016)) (q (w 0xc2403180090612 0xcc00780090072 0x25c00f8b130ad2 0x252023c0250033) (w 0x1cf4400806381be 0x1cdc03187fa812b 0x11d46b1809501a6 0x2c4c023801f037a))) (q (q (w 0xcc00780090032 0x61c16480a28033 0x3272023c0ad1ac6 0x19a4001893f04aa) (w 0x57c2f682070432 0x118410b8005138a 0x7140cb80090216 0x18e02c82210272)) (q (w 0x8342b98c390bc9 0xd2c0018117060a 0x57c19181930432 0x8540208aa70192) (w 0x714110805900c6 0x4e4019800f0012 0x6f400c80af0032 0x137451d4003801e)))) (q (q (q (w 0x1c37c8b13108a 0x1fd441e883701b6 0x444123877d0e62 0xc00485970866) (w 0x131c2658156801f 0x157200cc3cf02f2 0xce22484650322 0x5742bb89430249)) (q (w 0x10a020c43301fe 0x177400c80c70816 0xa423b8041020e 0x17422480330ada) (w 0x33a43c740198ad2 0x132c179804d0622 0x2428e84af18ce 0xa60a482c902ce))) (q (q (w 0x160c1da819108c9 0x261c02e80190052 0x19b433889210112 0x3c15882570cd2) (w 0x2412380050ad2 0xc21981111626 0x10f402d843e801f 0x20dc21688348033)) (q (w 0x7c014c77d0e62 0x2d5406b81da8067 0x125c0f084650786 0x444004846b0b5a) (w 0x13b450440418866 0x12d401585170626 0x59c4d38921130e 0x7c334866d0ce2)))))) (q (q (q (q (q (w 0x10b40488cce8057 0x1d1446988c51bb6 0xac2f687931016 0x11d4142801f0612) (w 0xdd41e880868087 0x60403381e100e6 0x10a020c46b0082 0x44400480331626)) (q (w 0x3c00180410866 0x2114105850e801f 0x1cc43fa8841107a 0x10e00780248067) (w 0x202c40080a5101d 0x165c00488030e5a 0xa1400f8029008e 0x444021800f0012))) (q (q (w 0x3e04d80030866 0xa600180411c6d 0x9400f80470011 0x3c01b80410052) (w 0xa600184330222 0x25245168bd11c1d 0xba441b817109ba 0x240198841003e)) (q (w 0x10cc0888b13001e 0xa441e88450e62 0x266a019ce370006 0xac467881a1145e) (w 0x13fc11a87688087 0x2bcc28b89611132 0x261c02184dd0a36 0x10e00485ed0ce2)))) (q (q (q (w 0x1d243a0820b0239 0x17b46f6866d0086 0x3c004800505d2 0x10cc0888b130052) (w 0x2f2021c0030066 0x234c11a80d50cb2 0x95c2f688db118a 0xcc58980df0056)) (q (w 0xa41848475001e 0x444021801f0012 0x1d02015c0030866 0xac3a4874515e6) (w 0x2c4c014800908ea 0xcc00184330222 0x44400780370086 0x3c0de80030866))) (q (q (w 0x24011807c8007 0x19a41968030801f 0xa62688af28047 0x59c015c04915f9) (w 0x3ac2cb80091206 0x196c302802a8063 0x165c00486490c9a 0x1545fa402b81d6)) (q (w 0x160c03c8169017e 0xbe235802f0412 0x165c02880eb001d 0x32e4017801f0082) (w 0x1c3a007c0410012 0x3646e5805f1232 0x1b1c47a80070db2 0x3014030851d0a82))))) (q (q (q (q (w 0x20f410585530006 0x104a017c0090b2e 0x1a7c35b8c0309da 0x7c07584d1000e) (w 0x211441e8835005e 0x242cb87f5106e 0x3374189402f801e 0x17b4334808102ce)) (q (w 0x14a019cc6b066a 0x24641d981150226 0x1bc36387230a8a 0x244648cf1000e) (w 0x14a003c5970006 0x1c2c16489190892 0x19a40b383130622 0x1c19a85ed00de))) (q (q (w 0xc01980610a3a 0x8bc02b40078012 0x54212827900ea 0x24fc04489f50076) (w 0x17b4334866d0cde 0x241588c6b066a 0x15141d982d0802b 0x33c40b9864914c6)) (q (w 0x2d438540339192 0x19a449f8c9d00de 0x95401983350bda 0x17c28e83bd080a) (w 0x384282801500c2 0x15a4001800701b2 0x2401782b1001e 0xc40158022800f)))) (q (q (q (w 0x1f3c67888af1332 0x2415888bf1192 0x22642798412802b 0xc44c38afd114e) (w 0x17b433486711206 0x1c00f8015066a 0x24017800f0ad2 0x51427f8664800f)) (q (w 0x11cc063875315ce 0x1fc02985110b3a 0xa0422740158006 0xecc4e1811f0047) (w 0x10fc279814b03e2 0xcec221819902aa 0x2bcc2728493067a 0x246400a801f1362))) (q (q (w 0x165c03d8aa300ea 0x1e7400482b10ad2 0x203c2a988011006 0x17c0f28018802b) (w 0x36400180090a0a 0x104c27d822c8033 0x8a015c6b70df2 0x10fc08f81f10766)) (q (w 0x19cc3f18075045e 0x110c22a84510056 0x2bcc272833d0676 0x7c4d880e301d2) (w 0x154c09680150032 0x20043ff8807101e 0xac4003879d1006 0x242b48597005e))))))) (q (q (q (q (q (q (w 0x154c0794007801e 0x1e3c3cb85ed0416 0x1c3be877903aa 0x1c2003c009001e) (w 0x7c06e84f30062 0x37ec44e88ab118a 0x1e4c002880b11a6 0x1e00780070b2e)) (q (w 0x22ac64182270191 0xcac596400f8006 0xac40648553044e 0x1e243c787971af6) (w 0x16400780930efa 0x1c08884330442 0x10460240078012 0x2774601400f8012))) (q (q (w 0x8bc290846d0a82 0x165c32281f10d7a 0x82c493832f066e 0xf2a00ac0eb0012) (w 0x261c601869309da 0x3ac36c86e1134e 0x10642ad81728033 0x6463a859504f2)) (q (w 0x1ec03a80150556 0x2426880eb0aa6 0x20dc00780651a16 0x50c2b487a51072) (w 0x3e00380fd04de 0xc2f8804f007d 0x4fc059813a802b 0x339c00a821d0482)))) (q (q (q (w 0x43408181e10302 0x6a4001800908d6 0x1c17381b70022 0x165420c82688023) (w 0x197426789f518ee 0xc4c493847b076e 0x1945f389011466 0xcd415888a30022)) (q (w 0x214075800f0372 0x9bc0a18223036e 0x3e004800701fa 0x181c0b9804b0105) (w 0x1be407680e50772 0x154c507892712aa 0x75415884d10416 0x1df402887890f1e))) (q (q (w 0x9bc07e800f0ee6 0x6dc04285970012 0x3e00381430446 0xc07880fb03c5) (w 0xc8c04581348023 0x15401e801102be 0x3c0018139047e 0x38dc003c00705ce)) (q (w 0xb240758aa0801f 0x419a82b1003e 0x3c6c48d63004a 0x1c3f380070012) (w 0x1c057800716f6 0x2e042e78d0a801f 0xe2003c00f000e 0x3e00380410042))))) (q (q (q (q (w 0x2c6422185271605 0x3643388879130e 0xac455085ed01a6 0x358c00f833509a2) (w 0x33f401287e71b12 0x416480b10012 0x3e00780071c6e 0x289c04c806b0d51)) (q (w 0x7340dd40118152 0x3c0d4801a802b 0x702007c003000e 0x2b3400340198376) (w 0x157c001401b8006 0x8403b802c8043 0xc513801d0036 0x2404060401b800e))) (q (q (w 0x31cc43b40218c56 0x19c42a984ff130e 0xcd42f68b2d1a5e 0x201c27f8a408047) (w 0x316401187fb0ea6 0x25d400280211bc2 0x54c46d80070006 0x16004800f14e6)) (q (w 0x31642a98023100d 0x236c6f084d1143e 0x7c2b78a7302a6 0x3c00d8009000a) (w 0x5600a8002800b 0x2400d800517f1 0x249a002c007002a 0x82c2a9833509a2)))) (q (q (q (w 0x1140e9801101b2 0x594340879f0d72 0x2b340d281a3047a 0x240e88a27003a) (w 0x4600780070006 0x154c22d89eb0775 0x20f442288410e1e 0x6e00488db106e)) (q (w 0x1540f480cf034d 0x184174805f077a 0xd200ec00301f2 0x1adc11d832d0c0e) (w 0x146404783bb00da 0x33c43b8872300d2 0x8640788bf0f9e 0x19cc4038a390e35))) (q (q (w 0x2c6450f86b70aa6 0xa2010c02109a2 0x258422d87230312 0x1ba2010c8db0042) (w 0x2cb424482ef049a 0x2f9c1488af307d6 0x18ac4808719114e 0x844518801115e)) (q (w 0x7400f85690b2e 0x4446d80150036 0x1c002800f0012 0x13fc5928a38803f) (w 0x37ec38f88d30eda 0x7c44e880b1156 0x14008801b003a 0x1c00a800f0012)))))) (q (q (q (w 0x68c03b81fa800b 0x1c00181d1144e 0x9c38087e6802b 0x236c71b80011b12) (w 0x3c0048005002a 0x6a400880188003 0x1b5a000c0070002 0x4bc5a182150442)) (q (w 0x2c0ff82250bf2 0x1dc067834311fa 0x57c0d683230116 0x1c000813901ee) (w 0xe1ce80018006 0x2002c00d0001 0x4c00040078736 0x2e00b80008013))) (q (q (w 0x20ba006c08d0001 0x1574164886d1306 0x56c2e387f90b02 0x3442e86a9093a) (w 0x2400380030002 0x1409380050016 0x4800b0002 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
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
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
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
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2931 := (m.upC 56 0 [60, 40, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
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
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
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
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  intro h7 h59 h61 h95 h109 h126 h128
  have u7 := posOk (f:=f) (i:=7) ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mpr h7)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u71 := (R u7 Z300 7)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u125 := (R u61 Z3124 61)
  have u62 := (R u126 Z3177 126)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u111 := (R u128 (R u127 Z3251 127) 128)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2576111 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4041 u112 112),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z912 82),Z1867,Z3333⟩,⟨⟨(R u7 Z320 7),(R Z4114 u109 109),(R u7 Z320 7),(R u7 Z320 7)⟩,(R u18 Z1094 18),(R u34 Z2119 34),Z3642⟩,⟨Z550,(R u82 Z1325 82),Z2338,Z3881⟩,⟨Z704,(R u126 Z1545 126),Z2753,Z3968⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4058,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z961,(R u98 Z1936 98),Z3445⟩,⟨⟨Z406,(R (R Z4131 u109 109) u124 124),Z406,Z406⟩,(R (R (R Z1179 u71 71) u95 95) u119 119),(R u98 Z2160 98),Z3726⟩,⟨Z573,(R (R Z1389 u95 95) u123 123),Z2513,Z3915⟩,⟨(R (R Z773 u95 95) u111 111),(R u34 (R Z1729 u2 2) 34),Z2946,Z3985⟩⟩,⟨⟨⟨Z184,(R (R Z4075 u96 96) u120 120),Z184,Z184⟩,(R u82 Z998 82),(R (R (R Z2010 u71 71) u111 111) u119 119),Z3517⟩,⟨⟨(R u65 Z449 65),(R Z4150 u124 124),(R u65 Z449 65),(R u65 Z449 65)⟩,(R (R Z1230 u96 96) u120 120),Z2211,Z3787⟩,⟨Z620,Z1423,(R (R Z2616 u55 55) u59 59),Z3934⟩,⟨Z792,Z1777,(R (R Z3093 u59 59) u64 64),Z4006⟩⟩,⟨⟨⟨Z282,Z4094,Z282,Z282⟩,Z1058,Z2044,Z3579⟩,⟨Z524,Z1280,Z2253,Z3831⟩,⟨Z658,(R (R Z1495 u95 95) u125 125),Z2671,(R Z3951 u109 109)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1810 34),(R u126 Z3220 126),(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z922,Z1888,Z3341⟩,⟨⟨Z379,Z4118,Z379,Z379⟩,(R u82 Z1108 82),(R u34 Z2131 34),Z3670⟩,⟨Z556,(R u82 Z1332 82),(R u126 Z2374 126),Z3900⟩,⟨Z715,(R (R Z1630 u31 31) u64 64),(R u126 Z2799 126),(R Z3972 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4062,(R u65 Z116 65),(R u65 Z116 65)⟩,Z965,(R u98 Z1943 98),Z3464⟩,⟨⟨(R u1 Z420 1),(R Z4136 u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,Z1184,Z2170,Z3756⟩,⟨Z604,(R (R Z1393 u95 95) u123 123),Z2539,Z3921⟩,⟨Z777,(R u98 Z1736 98),(R (R Z2959 u123 123) u125 125),Z3989⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4080,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u82 Z1008 82),Z2017,Z3539⟩,⟨⟨Z459,(R Z4156 u124 124),Z459,Z459⟩,Z1235,(R (R Z2222 u111 111) u123 123),Z3794⟩,⟨Z630,(R (R Z1445 u96 96) u124 124),(R (R Z2641 u119 119) u123 123),(R Z3938 u124 124)⟩,⟨Z796,Z1781,(R u63 (R u61 Z3135 61) 63),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4098,(R Z296 u66 66),(R Z296 u66 66)⟩,Z1065,Z2068,Z3614⟩,⟨Z530,Z1288,(R (R Z2274 u112 112) u124 124),Z3848⟩,⟨(R Z669 u109 109),Z1500,Z2700,Z3955⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1826 98),Z3318,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4050 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z941,(R Z1903 u109 109),Z3395⟩,⟨⟨Z395,(R Z4122 u124 124),Z395,Z395⟩,(R u82 Z1120 82),(R u34 Z2137 34),Z3686⟩,⟨Z560,(R (R Z1364 u31 31) u59 59),Z2448,Z3904⟩,⟨Z721,(R u34 (R u1 Z1666 1) 34),(R (R Z2881 u55 55) u64 64),Z3976⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4067 u96 96),(R u65 Z129 65),(R u65 Z129 65)⟩,Z970,Z1955,Z3489⟩,⟨⟨(R u1 Z426 1),Z4142,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1191,(R (R Z2191 u47 47) u59 59),Z3761⟩,⟨Z612,Z1399,(R u34 (R u18 Z2561 18) 34),(R Z3925 u96 96)⟩,⟨Z783,(R u98 (R Z1745 u66 66) 98),Z2965,Z3994⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4084 u109 109),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u82 Z1012 82),Z2025,Z3553⟩,⟨⟨Z498,(R Z4162 u120 120),Z498,Z498⟩,Z1262,Z2229,Z3813⟩,⟨Z634,(R u61 Z1456 61),Z2647,Z3943⟩,⟨Z808,Z1791,(R u63 (R u61 Z3139 61) 63),(R Z4014 u124 124)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R Z4104 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,Z1074,Z2093,Z3618⟩,⟨Z541,(R u18 Z1299 18),Z2285,Z3860⟩,⟨Z690,Z1512,Z2732,(R Z3959 u124 124)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),Z3322,(R Z4032 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4054,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z951,(R u34 Z1917 34),Z3432⟩,⟨⟨(R Z402 u71 71),(R Z4127 u109 109),(R Z402 u71 71),(R Z402 u71 71)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2152 98),Z3719⟩,⟨Z564,Z1370,(R (R Z2459 u47 47) u64 64),(R Z3909 u112 112)⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 (R u65 Z1692 65) 98),(R u61 Z2917 61),Z3981⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4071 u96 96),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z983 18),(R (R Z2005 u111 111) u119 119),Z3496⟩,⟨⟨(R u65 Z441 65),(R Z4146 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,Z1200,(R (R Z2196 u47 47) u59 59),Z3765⟩,⟨Z616,Z1404,(R u98 (R u82 Z2587 82) 98),Z3929⟩,⟨Z787,Z1763,(R u126 Z2998 126),(R Z3998 u109 109)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4090,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1048,Z2030,Z3572⟩,⟨Z512,Z1271,Z2235,Z3826⟩,⟨Z647,Z1478,Z2655,Z3947⟩,⟨(R (R Z829 u96 96) u112 112),Z1796,(R u128 (R u126 Z3216 126) 128),Z4020⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4109,(R u7 Z316 7),(R u7 Z316 7)⟩,(R u18 Z1083 18),(R Z2112 u109 109),Z3633⟩,⟨Z545,(R u82 Z1316 82),Z2329,Z3864⟩,⟨Z698,(R u126 Z1533 126),(R (R Z2747 u119 119) u125 125),Z3964⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z3326,Z4037⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4042,(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z914 82),Z1877,Z3335⟩,⟨⟨(R u7 Z322 7),(R Z4115 u112 112),(R u7 Z322 7),(R u7 Z322 7)⟩,(R u18 Z1095 18),(R u34 Z2122 34),Z3644⟩,⟨Z551,(R u82 Z1328 82),Z2342,Z3895⟩,⟨Z706,(R u126 Z1546 126),(R Z2778 u62 62),Z3969⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4059,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z962,(R u98 Z1937 98),Z3452⟩,⟨⟨(R u1 Z408 1),(R Z4133 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,(R (R (R Z1180 u71 71) u95 95) u119 119),(R u98 Z2161 98),Z3733⟩,⟨Z579,(R (R Z1390 u95 95) u123 123),Z2525,(R Z3916 u124 124)⟩,⟨(R (R (R Z774 u71 71) u95 95) u111 111),(R u98 Z1730 98),Z2947,Z3986⟩⟩,⟨⟨⟨Z185,(R Z4076 u96 96),Z185,Z185⟩,(R u82 Z999 82),Z2011,Z3524⟩,⟨⟨(R u65 Z450 65),Z4153,(R u65 Z450 65),(R u65 Z450 65)⟩,(R (R Z1232 u96 96) u120 120),(R (R Z2217 u111 111) u123 123),Z3789⟩,⟨Z621,Z1428,(R (R Z2619 u55 55) u59 59),Z3935⟩,⟨Z793,Z1778,(R (R Z3094 u59 59) u64 64),Z4007⟩⟩,⟨⟨⟨Z287,(R Z4095 u120 120),Z287,Z287⟩,Z1059,(R (R Z2063 u112 112) u120 120),Z3601⟩,⟨Z525,Z1282,Z2258,Z3832⟩,⟨(R Z666 u109 109),(R (R Z1496 u95 95) u125 125),Z2683,(R Z3952 u112 112)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1811 34),(R u126 Z3221 126),(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4046 u120 120),(R u65 Z26 65),(R u65 Z26 65)⟩,Z935,Z1894,Z3352⟩,⟨⟨Z391,Z4119,Z391,Z391⟩,(R u82 Z1109 82),(R u34 Z2132 34),Z3680⟩,⟨Z557,(R u82 Z1334 82),(R u126 Z2375 126),Z3901⟩,⟨Z718,(R (R Z1631 u31 31) u64 64),(R Z2802 u120 120),Z3973⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4063 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,Z966,(R u98 Z1944 98),Z3465⟩,⟨⟨(R u1 Z421 1),(R (R Z4137 u112 112) u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1186,Z2172,Z3758⟩,⟨Z607,Z1394,(R u34 (R u18 Z2551 18) 34),Z3922⟩,⟨Z778,(R u98 Z1737 98),(R (R Z2960 u123 123) u125 125),Z3991⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4081,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u82 Z1009 82),Z2019,Z3540⟩,⟨⟨(R Z484 u2 2),(R Z4158 u120 120),(R Z484 u2 2),(R Z484 u2 2)⟩,Z1247,Z2223,Z3799⟩,⟨Z631,(R (R Z1446 u96 96) u124 124),(R (R Z2642 u119 119) u123 123),Z3940⟩,⟨Z797,Z1782,(R u63 (R u61 Z3136 61) 63),Z4011⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4099 u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1069,Z2076,Z3615⟩,⟨Z531,(R u18 Z1290 18),(R (R Z2275 u112 112) u124 124),Z3849⟩,⟨(R Z670 u109 109),Z1501,(R u61 Z2705 61),Z3956⟩,⟨(R u18 Z890 18),(R u98 Z1827 98),Z3319,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4051,(R u65 Z30 65),(R u65 Z30 65)⟩,Z948,Z1905,Z3397⟩,⟨⟨Z399,(R (R Z4124 u109 109) u112 112),Z399,Z399⟩,Z1126,(R u98 Z2145 98),Z3691⟩,⟨Z561,(R (R Z1366 u31 31) u59 59),Z2453,Z3906⟩,⟨Z722,(R u34 (R u1 Z1668 1) 34),(R (R Z2883 u55 55) u64 64),(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4068 u96 96),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z971 18),Z1958,Z3491⟩,⟨⟨(R u65 Z434 65),Z4143,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1192,(R Z2192 u47 47),Z3762⟩,⟨Z613,Z1400,(R u98 (R u82 Z2577 82) 98),Z3926⟩,⟨Z784,Z1746,Z2968,Z3995⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4085 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,Z1021,Z2027,Z3559⟩,⟨⟨(R Z509 u66 66),(R (R Z4163 u120 120) u124 124),(R Z509 u66 66),(R Z509 u66 66)⟩,Z1265,Z2230,Z3816⟩,⟨Z643,(R u61 Z1457 61),Z2652,Z3944⟩,⟨Z814,Z1792,(R u63 (R u61 Z3140 61) 63),Z4017⟩⟩,⟨⟨⟨(R u7 Z310 7),(R Z4105 u112 112),(R u7 Z310 7),(R u7 Z310 7)⟩,Z1075,Z2094,Z3619⟩,⟨Z542,(R u18 Z1303 18),(R u61 Z2286 61),Z3861⟩,⟨Z693,Z1514,Z2733,Z3961⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),Z3323,Z4034⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4055 u109 109),Z88,Z88⟩,Z952,(R u34 Z1918 34),Z3434⟩,⟨⟨(R Z403 u71 71),(R Z4128 u109 109),(R Z403 u71 71),(R Z403 u71 71)⟩,Z1156,(R u98 Z2154 98),Z3721⟩,⟨Z565,Z1375,(R (R Z2460 u47 47) u64 64),Z3912⟩,⟨Z751,(R u98 (R u65 Z1694 65) 98),(R u61 Z2918 61),Z3982⟩⟩,⟨⟨⟨Z172,(R Z4072 u96 96),Z172,Z172⟩,(R u18 Z985 18),(R (R Z2006 u71 71) u111 111),Z3498⟩,⟨⟨(R u65 Z443 65),Z4147,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1202,Z2198,Z3773⟩,⟨Z617,Z1407,Z2594,(R Z3930 u109 109)⟩,⟨Z789,Z1765,(R Z3015 u124 124),(R Z3999 u112 112)⟩⟩,⟨⟨⟨(R Z244 u71 71),Z4091,(R Z244 u71 71),(R Z244 u71 71)⟩,Z1051,Z2031,Z3575⟩,⟨Z518,Z1273,Z2240,Z3828⟩,⟨Z650,Z1479,Z2664,Z3948⟩,⟨(R u18 (R u1 Z833 1) 18),Z1799,(R u128 (R u126 Z3217 126) 128),Z4021⟩⟩,⟨⟨⟨(R u7 Z317 7),(R Z4110 u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,(R u18 Z1087 18),(R Z2115 u109 109),Z3635⟩,⟨Z546,(R u82 Z1319 82),Z2330,Z3866⟩,⟨Z701,Z1534,(R (R Z2748 u119 119) u125 125),Z3965⟩,⟨(R u82 Z907 82),Z1850,Z3327,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 (R Z916 u66 66) 82),Z1881,Z3337⟩,⟨⟨Z353,Z4116,Z353,Z353⟩,(R u82 Z1103 82),(R u34 Z2125 34),Z3649⟩,⟨Z554,(R u82 Z1329 82),Z2344,Z3896⟩,⟨Z709,(R (R Z1628 u31 31) u64 64),(R u126 Z2787 126),Z3970⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4060,(R u1 Z102 1),(R u1 Z102 1)⟩,Z963,(R u98 Z1938 98),Z3460⟩,⟨⟨(R u1 Z411 1),(R Z4134 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R Z1181 u71 71) u95 95) u119 119),(R u98 Z2163 98),Z3741⟩,⟨Z588,(R Z1391 u123 123),Z2537,Z3918⟩,⟨(R (R (R Z775 u71 71) u95 95) u111 111),(R u98 Z1732 98),Z2948,(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z186,(R (R Z4077 u96 96) u124 124),Z186,Z186⟩,(R u82 Z1000 82),Z2014,Z3525⟩,⟨⟨(R u65 Z452 65),(R Z4154 u120 120),(R u65 Z452 65),(R u65 Z452 65)⟩,(R (R Z1233 u96 96) u120 120),(R (R Z2219 u111 111) u123 123),Z3791⟩,⟨Z622,(R (R Z1442 u96 96) u124 124),(R (R Z2620 u55 55) u59 59),(R Z3936 u120 120)⟩,⟨Z794,Z1779,(R (R Z3096 u59 59) u64 64),Z4008⟩⟩,⟨⟨⟨Z288,(R Z4096 u120 120),Z288,Z288⟩,Z1063,Z2064,Z3602⟩,⟨Z528,Z1285,(R (R Z2270 u112 112) u124 124),Z3842⟩,⟨(R Z667 u109 109),(R (R Z1497 u95 95) u125 125),(R (R Z2694 u120 120) u124 124),Z3953⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1812 34),(R u126 (R Z3228 u125 125) 126),Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4047,(R u65 Z27 65),(R u65 Z27 65)⟩,Z938,(R Z1899 u109 109),Z3359⟩,⟨⟨Z392,(R Z4120 u120 120),Z392,Z392⟩,(R u82 Z1113 82),(R u34 Z2134 34),Z3683⟩,⟨Z558,Z1341,(R (R Z2377 u109 109) u112 112),Z3902⟩,⟨Z719,Z1659,Z2878,Z3974⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4065 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,Z967,(R u98 Z1948 98),Z3467⟩,⟨⟨(R u1 Z423 1),(R Z4138 u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,Z1187,Z2174,Z3759⟩,⟨Z609,Z1395,(R u34 (R u18 Z2557 18) 34),Z3923⟩,⟨Z780,(R u98 Z1739 98),(R (R Z2961 u123 123) u125 125),Z3992⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4082,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u82 Z1010 82),Z2020,Z3542⟩,⟨⟨Z486,Z4159,Z486,Z486⟩,Z1251,Z2224,Z3800⟩,⟨Z632,Z1447,(R (R Z2645 u119 119) u123 123),Z3941⟩,⟨Z804,Z1789,(R u63 (R u61 Z3137 61) 63),Z4012⟩⟩,⟨⟨⟨(R u7 Z303 7),(R Z4100 u124 124),(R u7 Z303 7),(R u7 Z303 7)⟩,Z1070,Z2077,Z3616⟩,⟨Z532,(R u18 Z1293 18),(R u61 Z2282 61),Z3854⟩,⟨Z671,Z1502,(R u61 Z2708 61),(R Z3957 u120 120)⟩,⟨(R u18 Z891 18),(R u98 Z1828 98),Z3320,(R Z4030 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4052,(R u65 Z31 65),(R u65 Z31 65)⟩,Z949,(R u34 Z1911 34),Z3417⟩,⟨⟨(R Z400 u71 71),(R Z4125 u109 109),(R Z400 u71 71),(R Z400 u71 71)⟩,Z1129,(R u98 Z2148 98),Z3706⟩,⟨Z562,(R (R Z1367 u31 31) u59 59),(R (R Z2456 u47 47) u64 64),Z3907⟩,⟨Z723,(R u34 (R u1 Z1669 1) 34),(R (R Z2884 u55 55) u64 64),Z3978⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4069 u96 96) u109 109),(R Z139 u71 71),(R Z139 u71 71)⟩,(R u18 Z972 18),(R (R Z1979 u47 47) u55 55),Z3493⟩,⟨⟨(R u65 Z437 65),Z4144,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1197,(R (R Z2193 u47 47) u59 59),Z3763⟩,⟨Z614,Z1401,(R u98 (R u82 Z2583 82) 98),Z3927⟩,⟨Z785,Z1752,(R Z2990 u62 62),Z3996⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4086 u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,Z1023,Z2028,Z3560⟩,⟨⟨(R Z510 u66 66),(R Z4165 u124 124),(R Z510 u66 66),(R Z510 u66 66)⟩,Z1267,Z2231,Z3817⟩,⟨Z645,(R u61 Z1465 61),Z2653,Z3945⟩,⟨(R (R Z826 u96 96) u112 112),Z1794,(R u128 (R u126 Z3214 126) 128),Z4018⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4107,(R u7 Z314 7),(R u7 Z314 7)⟩,Z1076,Z2100,Z3620⟩,⟨Z543,(R u18 Z1306 18),(R u61 Z2295 61),Z3862⟩,⟨Z694,(R Z1525 u62 62),Z2736,Z3962⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z3324,(R Z4035 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4056 u112 112),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z953,(R u34 Z1922 34),Z3437⟩,⟨⟨(R Z404 u71 71),(R (R Z4129 u109 109) u120 120),(R Z404 u71 71),(R Z404 u71 71)⟩,(R (R Z1176 u71 71) u95 95),(R u98 Z2157 98),Z3722⟩,⟨Z571,Z1381,Z2488,Z3913⟩,⟨(R (R Z771 u71 71) u95 95),(R u98 (R u65 Z1695 65) 98),(R u61 Z2919 61),Z3983⟩⟩,⟨⟨⟨Z173,(R Z4073 u96 96),Z173,Z173⟩,(R u18 Z986 18),(R (R (R Z2008 u71 71) u111 111) u119 119),Z3500⟩,⟨⟨(R u65 Z446 65),Z4148,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1211,Z2200,Z3774⟩,⟨Z618,Z1412,Z2604,(R Z3931 u112 112)⟩,⟨Z790,Z1768,Z3091,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z262,Z4092,Z262,Z262⟩,Z1053,Z2033,Z3577⟩,⟨Z519,Z1274,Z2242,Z3829⟩,⟨Z652,Z1481,Z2665,Z3949⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1800 34),(R u128 (R u126 Z3218 126) 128),Z4022⟩⟩,⟨⟨⟨(R u7 Z318 7),Z4111,(R u7 Z318 7),(R u7 Z318 7)⟩,(R u18 Z1089 18),(R Z2116 u109 109),Z3639⟩,⟨Z547,(R u82 Z1322 82),Z2331,Z3868⟩,⟨Z702,(R u126 Z1535 126),(R (R Z2750 u119 119) u125 125),(R Z3966 u96 96)⟩,⟨(R u82 Z909 82),Z1852,Z3328,Z4039⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,Z917,Z1882,Z3339⟩,⟨⟨(R u7 Z362 7),Z4117,(R u7 Z362 7),(R u7 Z362 7)⟩,(R u82 Z1107 82),(R u34 Z2128 34),Z3665⟩,⟨Z555,(R u82 Z1331 82),(R Z2354 u62 62),Z3897⟩,⟨Z713,(R (R Z1629 u31 31) u64 64),(R u126 Z2788 126),(R Z3971 u109 109)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4061 u120 120),(R u1 Z104 1),(R u1 Z104 1)⟩,Z964,(R u98 Z1942 98),Z3463⟩,⟨⟨(R u1 Z414 1),(R Z4135 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,Z1182,Z2166,Z3745⟩,⟨Z590,(R (R Z1392 u95 95) u123 123),Z2538,Z3919⟩,⟨(R (R (R Z776 u71 71) u95 95) u111 111),(R u98 Z1735 98),Z2958,(R Z3988 u96 96)⟩⟩,⟨⟨⟨Z194,Z4079,Z194,Z194⟩,(R u82 Z1007 82),Z2016,Z3536⟩,⟨⟨Z455,Z4155,Z455,Z455⟩,(R (R Z1234 u96 96) u120 120),(R (R Z2221 u111 111) u123 123),Z3792⟩,⟨Z628,(R (R Z1443 u96 96) u124 124),Z2636,Z3937⟩,⟨Z795,Z1780,(R Z3097 u64 64),(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4097,(R Z295 u66 66),(R Z295 u66 66)⟩,Z1064,Z2065,Z3613⟩,⟨Z529,Z1286,(R (R Z2272 u112 112) u124 124),Z3847⟩,⟨(R Z668 u109 109),(R (R Z1499 u95 95) u125 125),(R (R Z2699 u120 120) u124 124),Z3954⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1813 34),Z3317,Z4027⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4048 u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,Z940,(R Z1900 u109 109),Z3384⟩,⟨⟨Z394,Z4121,Z394,Z394⟩,(R u82 Z1115 82),(R u34 Z2135 34),Z3684⟩,⟨Z559,(R (R Z1363 u31 31) u59 59),Z2446,(R Z3903 u96 96)⟩,⟨Z720,(R u34 (R u1 Z1663 1) 34),(R (R Z2880 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4066 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,Z969,(R u98 Z1949 98),Z3488⟩,⟨⟨(R u1 Z424 1),(R (R Z4139 u112 112) u124 124),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1190,Z2185,Z3760⟩,⟨Z610,Z1398,(R u34 (R u18 Z2560 18) 34),Z3924⟩,⟨Z781,(R u98 Z1740 98),(R (R Z2964 u123 123) u125 125),Z3993⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4083 u109 109),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1011 82),Z2021,Z3543⟩,⟨⟨Z497,(R Z4160 u124 124),Z497,Z497⟩,Z1260,Z2226,Z3810⟩,⟨Z633,(R u61 Z1454 61),(R (R Z2646 u119 119) u123 123),Z3942⟩,⟨Z805,Z1790,(R u63 (R u61 Z3138 61) 63),(R Z4013 u124 124)⟩⟩,⟨⟨⟨(R u7 Z308 7),Z4103,(R u7 Z308 7),(R u7 Z308 7)⟩,Z1072,Z2089,Z3617⟩,⟨Z539,(R u18 Z1297 18),(R u61 Z2284 61),Z3858⟩,⟨Z678,Z1503,(R u61 Z2709 61),Z3958⟩,⟨(R u18 Z894 18),(R u98 Z1829 98),Z3321,Z4031⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4053,(R u65 Z32 65),(R u65 Z32 65)⟩,Z950,(R u34 Z1916 34),Z3418⟩,⟨⟨(R Z401 u71 71),(R Z4126 u109 109),(R Z401 u71 71),(R Z401 u71 71)⟩,(R u7 Z1135 7),(R u98 Z2151 98),Z3716⟩,⟨Z563,Z1369,(R (R Z2458 u47 47) u64 64),(R Z3908 u109 109)⟩,⟨Z724,(R u98 (R u65 Z1689 65) 98),Z2912,(R Z3979 u124 124)⟩⟩,⟨⟨⟨(R Z164 u2 2),(R (R Z4070 u96 96) u112 112),(R Z164 u2 2),(R Z164 u2 2)⟩,(R u18 Z981 18),Z1985,Z3495⟩,⟨⟨(R u65 Z440 65),(R Z4145 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1199,(R (R Z2195 u47 47) u59 59),Z3764⟩,⟨Z615,Z1403,(R u98 (R u82 Z2586 82) 98),Z3928⟩,⟨Z786,Z1754,(R u126 Z2997 126),(R Z3997 u109 109)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4087,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1025,Z2029,Z3561⟩,⟨(R Z511 u66 66),Z1268,Z2233,Z3823⟩,⟨Z646,(R u61 Z1466 61),Z2654,(R Z3946 u96 96)⟩,⟨(R (R Z827 u96 96) u112 112),Z1795,(R u128 (R u126 Z3215 126) 128),(R Z4019 u96 96)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z4108,(R u7 Z315 7),(R u7 Z315 7)⟩,(R u18 Z1081 18),Z2106,Z3632⟩,⟨Z544,(R u18 Z1308 18),(R Z2298 u47 47),Z3863⟩,⟨Z695,Z1532,Z2745,Z3963⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),Z3325,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4057,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z960,(R u98 Z1932 98),Z3439⟩,⟨⟨Z405,(R Z4130 u109 109),Z405,Z405⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2158 98),Z3724⟩,⟨Z572,(R Z1388 u95 95),Z2511,(R Z3914 u120 120)⟩,⟨(R (R Z772 u71 71) u111 111),(R u34 Z1723 34),(R u61 Z2931 61),Z3984⟩⟩,⟨⟨⟨Z175,(R Z4074 u96 96),Z175,Z175⟩,(R u82 Z997 82),(R (R (R Z2009 u71 71) u111 111) u119 119),Z3505⟩,⟨⟨(R u65 Z447 65),(R Z4149 u124 124),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1214,Z2205,Z3784⟩,⟨Z619,Z1413,(R (R Z2615 u55 55) u59 59),Z3933⟩,⟨Z791,Z1769,(R (R Z3092 u59 59) u64 64),Z4005⟩⟩,⟨⟨⟨Z275,Z4093,Z275,Z275⟩,Z1057,Z2041,Z3578⟩,⟨Z522,Z1277,Z2247,Z3830⟩,⟨Z656,Z1490,Z2670,Z3950⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1801 34),(R u128 (R u126 Z3219 126) 128),Z4023⟩⟩,⟨⟨⟨(R u7 Z319 7),(R Z4112 u124 124),(R u7 Z319 7),(R u7 Z319 7)⟩,(R u18 Z1093 18),Z2117,Z3641⟩,⟨Z548,(R u82 Z1323 82),Z2333,Z3875⟩,⟨Z703,(R u126 Z1536 126),(R (R Z2752 u119 119) u125 125),Z3967⟩,⟨(R u82 Z910 82),Z1854,Z3331,(R Z4040 u109 109)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
