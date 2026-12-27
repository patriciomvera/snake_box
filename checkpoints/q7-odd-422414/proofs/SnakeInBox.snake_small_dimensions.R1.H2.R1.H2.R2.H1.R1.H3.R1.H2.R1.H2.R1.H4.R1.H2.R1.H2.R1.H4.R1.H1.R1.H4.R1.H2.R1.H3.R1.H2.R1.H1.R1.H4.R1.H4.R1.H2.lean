import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s2537262 : Store4 := (node (node (node (node (node (lf 17314234374) (lf 126457663258823) (lf 3416479) (lf 17314234374)) (node (lf 12550643867) (lf 7852433429) (lf 12550643867) (lf 12550643867)) (node (lf 58827831877675) (lf 1925227) (lf 58827831877675) (lf 58827831877675)) (node (lf 12685058227) (lf 3375389) (lf 12685058227) (lf 12685058227))) (node (node (lf 11611021453) (lf 120410416455883) (lf 126454307012636) (lf 11611021453)) (node (lf 1302559) (lf 118761685926038) (lf 1302559) (lf 1302559)) (node (lf 4094009357) (lf 202317388120112) (lf 4094009357) (lf 4094009357)) (node (lf 100617327796375) (lf 3506479) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 113811198828687) (lf 14832738445) (lf 128655343566906) (lf 113811198828687)) (node (lf 88521357631633) (lf 6241869909) (lf 88521357631633) (lf 88521357631633)) (node (lf 96768768688294) (lf 7852679253) (lf 96768768688294) (lf 96768768688294)) (node (lf 103916399583387) (lf 3227973) (lf 103916399583387) (lf 103916399583387))) (node (node (lf 2080563219) (lf 114912858316945) (lf 133056342933606) (lf 2080563219)) (node (lf 100067236446375) (lf 7047274535) (lf 100067236446375) (lf 100067236446375)) (node (lf 97318323159184) (lf 1908953) (lf 97318323159184) (lf 97318323159184)) (node (lf 103915929829532) (lf 3211625) (lf 103915929829532) (lf 103915929829532)))) (node (node (node (lf 1171597) (lf 14027399367) (lf 102264245534736) (lf 1171597)) (node (lf 120409073901723) (lf 14832836821) (lf 120409073901723) (lf 120409073901723)) (node (lf 102816082665643) (lf 1630362445917274154) (lf 102816082665643) (lf 102816082665643)) (node (lf 12416622741) (lf 3490079) (lf 12416622741) (lf 12416622741))) (node (node (lf 43433863553039) (lf 129207314800843) (lf 119857371365406) (lf 43433863553039)) (node (lf 87971601793174) (lf 14564384969) (lf 87971601793174) (lf 87971601793174)) (node (lf 15906218155) (lf 7852679251) (lf 15906218155) (lf 15906218155)) (node (lf 101167352037526) (lf 3359031) (lf 101167352037526) (lf 101167352037526))) (node (node (lf 6493974569610265067656) (lf 1504246261309030414) (lf 119861129461846) (lf 6493974569610265067656)) (node (lf 434217) (lf 121510733455517) (lf 434217) (lf 434217)) (node (lf 1450033) (lf 16443662517) (lf 1450033) (lf 1450033)) (node (lf 103366643761306) (lf 3408207) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 118209782210711) (lf 114912791167120) (lf 118209782210711) (lf 118209782210711)) (node (lf 7046766631) (lf 127008828350631) (lf 7046766631) (lf 7046766631)) (node (lf 102816619602099) (lf 208914994790460) (lf 102816619602099) (lf 102816619602099)) (node (lf 175925618933792) (lf 3375473) (lf 175925618933792) (lf 175925618933792)))) (node (node (node (lf 1269903) (lf 14564335817) (lf 126453501706256) (lf 1269903)) (node (lf 121508719730843) (lf 16443416725) (lf 121508719730843) (lf 121508719730843)) (node (lf 15772000427) (lf 129758144315562) (lf 15772000427) (lf 15772000427)) (node (lf 3825655847) (lf 3309861) (lf 3825655847) (lf 3825655847))) (node (node (lf 10671497359) (lf 6241787981) (lf 117659958689846) (lf 10671497359)) (node (lf 1318945) (lf 1558296054712582170) (lf 1318945) (lf 1318945)) (node (lf 15906349229) (lf 134706483716275) (lf 15906349229) (lf 15906349229)) (node (lf 12416639157) (lf 3522875) (lf 12416639157) (lf 12416639157))) (node (node (lf 7674638256168252833928) (lf 114363102478478) (lf 133055269191766) (lf 7674638256168252833928)) (node (lf 1482925) (lf 121510666272924) (lf 1482925) (lf 1482925)) (node (lf 401455) (lf 942135) (lf 401455) (lf 401455)) (node (lf 499771) (lf 3342675) (lf 499771) (lf 499771))) (node (node (lf 1269787) (lf 133605092925651) (lf 1269787) (lf 1269787)) (node (lf 12416524455) (lf 127558852591782) (lf 12416524455) (lf 12416524455)) (node (lf 102266796671155) (lf 3293443) (lf 102266796671155) (lf 102266796671155)) (node (lf 1745101) (lf 3539313) (lf 1745101) (lf 1745101)))) (node (node (node (lf 1663131) (lf 15638012041) (lf 113260167282716) (lf 1663131)) (node (lf 8117288054694580748428) (lf 119311441748119) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 15772115115) (lf 893035) (lf 15772115115) (lf 15772115115)) (node (lf 3691307031) (lf 3244331) (lf 3691307031) (lf 3691307031))) (node (node (lf 113810124972175) (lf 14832771277) (lf 128655075131446) (lf 113810124972175)) (node (lf 270367) (lf 120960977617050) (lf 270367) (lf 270367)) (node (lf 1360113478899384334) (lf 134156727894194) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 1414163272303001642) (lf 3473729) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 3422773267) (lf 5436465229) (lf 1884262) (lf 3422773267)) (node (lf 100617059377319) (lf 15705358563) (lf 100617059377319) (lf 100617059377319)) (node (lf 401425) (lf 2007273) (lf 401425) (lf 401425)) (node (lf 499741) (lf 3539291) (lf 499741) (lf 499741))) (node (node (lf 50029859659795) (lf 133055269994707) (lf 50029859659795) (lf 50029859659795)) (node (lf 11879653513) (lf 15638257865) (lf 11879653513) (lf 11879653513)) (node (lf 7852171315) (lf 3514795) (lf 7852171315) (lf 7852171315)) (node (lf 127007486189767) (lf 3187075) (lf 127007486189767) (lf 127007486189767))))) (node (node (node (node (lf 2617368583) (lf 126458200129735) (lf 3539325) (lf 2617368583)) (node (lf 14698127515) (lf 14564368595) (lf 14698127515) (lf 14698127515)) (node (lf 58827831894059) (lf 59930564976683) (lf 58827831894059) (lf 58827831894059)) (node (lf 12148170901) (lf 3359007) (lf 12148170901) (lf 12148170901))) (node (node (lf 1171471) (lf 129206509478091) (lf 100066161770526) (lf 1171471)) (node (lf 1288047087694594070) (lf 118761685827734) (lf 1288047087694594070) (lf 1288047087694594070)) (node (lf 7315234829) (lf 202317387923504) (lf 7315234829) (lf 7315234829)) (node (lf 101167352135846) (lf 3522863) (lf 101167352135846) (lf 101167352135846))) (node (node (lf 82209907429036952849072140) (lf 8707854109071898132620) (lf 1687630) (lf 82209907429036952849072140)) (node (lf 10805821596) (lf 6241869901) (lf 10805821596) (lf 10805821596)) (node (lf 96768768688270) (lf 7852679221) (lf 96768768688270) (lf 96768768688270)) (node (lf 102816351084699) (lf 3293509) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 2080563207) (lf 114912858284177) (lf 2080563207) (lf 2080563207)) (node (lf 126455515512999) (lf 6912794663) (lf 126455515512999) (lf 126455515512999)) (node (lf 1466419) (lf 1908921) (lf 1466419) (lf 1466419)) (node (lf 175925887434800) (lf 3309929) (lf 175925887434800) (lf 175925887434800)))) (node (node (node (lf 1269901) (lf 14564270279) (lf 113259361976336) (lf 1269901)) (node (lf 14698373275) (lf 16443449557) (lf 14698373275) (lf 14698373275)) (node (lf 11745468587) (lf 1630361895557480490) (lf 11745468587) (lf 11745468587)) (node (lf 16443220149) (lf 3522847) (lf 16443220149) (lf 16443220149))) (node (node (lf 25840603750407) (lf 14698537163) (lf 1294366) (lf 25840603750407)) (node (lf 87971601793166) (lf 1794139) (lf 87971601793166) (lf 87971601793166)) (node (lf 12685025453) (lf 7852679219) (lf 12685025453) (lf 12685025453)) (node (lf 100617260679318) (lf 3359035) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 7674566190327676371080) (lf 1504245711217672206) (lf 1753174) (lf 7674566190327676371080)) (node (lf 160532187676712) (lf 121510733389981) (lf 160532187676712) (lf 160532187676712)) (node (lf 3288719405) (lf 134706416484532) (lf 3288719405) (lf 3288719405)) (node (lf 102816283967642) (lf 3457359) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 12215107735) (lf 114912656949392) (lf 12215107735) (lf 12215107735)) (node (lf 3825606697) (lf 127558852821190) (lf 3825606697) (lf 3825606697)) (node (lf 133602945179827) (lf 208914994659388) (lf 133602945179827) (lf 133602945179827)) (node (lf 178126521466952) (lf 3408241) (lf 178126521466952) (lf 178126521466952)))) (node (node (node (lf 1400975) (lf 15638077641) (lf 86871887822876) (lf 1400975)) (node (lf 121508719763613) (lf 1761367) (lf 121508719763613) (lf 121508719763613)) (node (lf 12550791339) (lf 1062978719843958954) (lf 12550791339) (lf 12550791339)) (node (lf 3825655831) (lf 3326245) (lf 3825655831) (lf 3825655831))) (node (node (lf 11745239183) (lf 14027432139) (lf 119858981978166) (lf 11745239183)) (node (lf 2214846493) (lf 1558295504352788506) (lf 2214846493) (lf 2214846493)) (node (lf 1433647) (lf 134706483585203) (lf 1433647) (lf 1433647)) (node (lf 12416639145) (lf 3350935) (lf 12416639145) (lf 12416639145))) (node (node (lf 1812127763) (lf 114363102445710) (lf 1785946) (lf 1812127763)) (node (lf 12081004712) (lf 121510263619740) (lf 12081004712) (lf 12081004712)) (node (lf 3288719377) (lf 843863) (lf 3288719377) (lf 3288719377)) (node (lf 4094124061) (lf 3359067) (lf 4094124061) (lf 4094124061))) (node (node (lf 32437673631771) (lf 133605361361107) (lf 32437673631771) (lf 32437673631771)) (node (lf 11342766217) (lf 127008761233574) (lf 11342766217) (lf 11342766217)) (node (lf 133053390684339) (lf 3326211) (lf 133053390684339) (lf 133053390684339)) (node (lf 14228750536) (lf 3309941) (lf 14228750536) (lf 14228750536)))) (node (node (node (lf 1663147) (lf 8560262142083443769480) (lf 117658213859356) (lf 1663147)) (node (lf 8117414157133615939724) (lf 119311441649815) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1053944579064430763) (lf 15906717868) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 11437233557518980268054) (lf 3359023) (lf 11437233557518980268054) (lf 11437233557518980268054))) (node (node (lf 11745353871) (lf 15906513101) (lf 119859250413626) (lf 11745353871)) (node (lf 2214846481) (lf 120960977551514) (lf 2214846481) (lf 2214846481)) (node (lf 97318524510375) (lf 134156727763122) (lf 97318524510375) (lf 97318524510375)) (node (lf 1414163272303001626) (lf 3506497) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 5570453523) (lf 5436465225) (lf 1917034) (lf 5570453523)) (node (lf 127005338443943) (lf 16242229475) (lf 127005338443943) (lf 127005338443943)) (node (lf 97318524526737) (lf 2007257) (lf 97318524526737) (lf 97318524526737)) (node (lf 103916399665309) (lf 3244381) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 50031738740763) (lf 133055538430163) (lf 50031738740763) (lf 50031738740763)) (node (lf 15637815465) (lf 15638257833) (lf 15637815465) (lf 15637815465)) (node (lf 4094107701) (lf 3547567) (lf 4094107701) (lf 4094107701)) (node (lf 127008023060679) (lf 3219847) (lf 127008023060679) (lf 127008023060679))))) (node (node (node (node (lf 2617434119) (lf 1646665) (lf 3383707) (lf 2617434119)) (node (lf 12550660251) (lf 14832804051) (lf 12550660251) (lf 12550660251)) (node (lf 1342130966160048171) (lf 1630362445917470794) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 16443154611) (lf 3408159) (lf 16443154611) (lf 16443154611))) (node (node (lf 25840603766799) (lf 13893214411) (lf 113260301500446) (lf 25840603766799)) (node (lf 1288047087694594062) (lf 118211594469526) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 11879686315) (lf 202317119488048) (lf 11879686315) (lf 11879686315)) (node (lf 101167352135830) (lf 3162419) (lf 101167352135830) (lf 101167352135830))) (node (node (lf 97317584773257) (lf 1695823) (lf 126457662455886) (lf 97317584773257)) (node (lf 10805821584) (lf 6241869853) (lf 10805821584) (lf 10805821584)) (node (lf 96768768655502) (lf 1675403390463148084) (lf 96768768655502) (lf 96768768655502)) (node (lf 103366643826858) (lf 3342661) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 3691241495) (lf 114912791199944) (lf 3691241495) (lf 3691241495)) (node (lf 126456052383911) (lf 128108608643271) (lf 126456052383911) (lf 126456052383911)) (node (lf 11289920813158069854226) (lf 15638143161) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 175925887434784) (lf 3342697) (lf 175925887434784) (lf 175925887434784)))) (node (node (node (lf 1400973) (lf 15638012103) (lf 119856431841296) (lf 1400973)) (node (lf 85837127663781805736280084) (lf 16443482325) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 129204361732267) (lf 129758144512202) (lf 129204361732267) (lf 129204361732267)) (node (lf 1499191) (lf 3178789) (lf 1499191) (lf 1499191))) (node (node (lf 43432789794823) (lf 15772278987) (lf 126454441230366) (lf 43432789794823)) (node (lf 87971601760398) (lf 1558296054712647754) (lf 87971601760398) (lf 87971601760398)) (node (lf 15906250925) (lf 7718199347) (lf 15906250925) (lf 15906250925)) (node (lf 1515577) (lf 3391803) (lf 1515577) (lf 1515577))) (node (node (lf 7674638247921714299016) (lf 114363102478534) (lf 126458199326806) (lf 7674638247921714299016)) (node (lf 1417385) (lf 121510666338508) (lf 1417385) (lf 1417385)) (node (lf 3288719401) (lf 942183) (lf 3288719401) (lf 3288719401)) (node (lf 1548349) (lf 3490127) (lf 1548349) (lf 1548349))) (node (node (lf 14362591383) (lf 1728595) (lf 14362591383) (lf 14362591383)) (node (lf 7046897705) (lf 127558852821158) (lf 7046897705) (lf 7046897705)) (node (lf 133603213615283) (lf 208914457788476) (lf 133603213615283) (lf 133603213615283)) (node (lf 1679561) (lf 3457393) (lf 1679561) (lf 1679561)))) (node (node (node (lf 1663119) (lf 14027399305) (lf 100066027552796) (lf 1663119)) (node (lf 121508719730829) (lf 5839151127) (lf 121508719730829) (lf 121508719730829)) (node (lf 129205167055019) (lf 129207784521898) (lf 129205167055019) (lf 129205167055019)) (node (lf 3691405351) (lf 3309863) (lf 3691405351) (lf 3691405351))) (node (node (lf 13892722831) (lf 14832738507) (lf 1490998) (lf 13892722831)) (node (lf 2214846493) (lf 120960977617098) (lf 2214846493) (lf 2214846493)) (node (lf 1360113478899417126) (lf 133605898215603) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 101717040857256) (lf 3375425) (lf 101717040857256) (lf 101717040857256))) (node (node (lf 3422740499) (lf 113813011087502) (lf 126458467762266) (lf 3422740499)) (node (lf 1368103) (lf 1859683) (lf 1368103) (lf 1368103)) (node (lf 401453) (lf 843831) (lf 401453) (lf 401453)) (node (lf 499765) (lf 3391835) (lf 499765) (lf 499765))) (node (node (lf 50029859676187) (lf 133605361377491) (lf 50029859676187) (lf 50029859676187)) (node (lf 15637749927) (lf 1908841) (lf 15637749927) (lf 15637749927)) (node (lf 1482805) (lf 3350935) (lf 1482805) (lf 1482805)) (node (lf 1630279) (lf 3342709) (lf 1630279) (lf 1630279)))) (node (node (node (lf 909820593553129612) (lf 1663051) (lf 119857237147676) (lf 909820593553129612)) (node (lf 8117414155484147122316) (lf 118211661586583) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 3288703019) (lf 15906472108) (lf 3288703019) (lf 3288703019)) (node (lf 101717107957911) (lf 3408175) (lf 101717107957911) (lf 101717107957911))) (node (node (lf 13892837519) (lf 14027432077) (lf 1523770) (lf 13892837519)) (node (lf 270365) (lf 120410617757850) (lf 270365) (lf 270365)) (node (lf 96218744414351) (lf 133605831098546) (lf 96218744414351) (lf 96218744414351)) (node (lf 1414163272302936090) (lf 3522881) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 14228553877) (lf 5436465169) (lf 1982578) (lf 14228553877)) (node (lf 127005875314855) (lf 16242262243) (lf 127005875314855) (lf 127005875314855)) (node (lf 97318524493969) (lf 2007225) (lf 97318524493969) (lf 97318524493969)) (node (lf 103916399599773) (lf 3318163) (lf 103916399599773) (lf 103916399599773))) (node (node (lf 10671595675) (lf 133055538446547) (lf 10671595675) (lf 10671595675)) (node (lf 15637749897) (lf 15638012073) (lf 15637749897) (lf 15637749897)) (node (lf 7852204085) (lf 3383707) (lf 7852204085) (lf 7852204085)) (node (lf 127008023109831) (lf 3375485) (lf 127008023109831) (lf 127008023109831))))) (node (node (node (node (lf 13423149193) (lf 7047094345) (lf 86871082516496) (lf 13423149193)) (node (lf 14698143899) (lf 16443416787) (lf 14698143899) (lf 14698143899)) (node (lf 1342130966965354539) (lf 1630362445917470762) (lf 1342130966965354539) (lf 1342130966965354539)) (node (lf 12685090997) (lf 3473695) (lf 12685090997) (lf 12685090997))) (node (node (lf 43432789811215) (lf 15772262603) (lf 117658348077086) (lf 43432789811215)) (node (lf 1288047087694561294) (lf 14564384981) (lf 1288047087694561294) (lf 1288047087694561294)) (node (lf 12684992683) (lf 1990771) (lf 12684992683) (lf 12684992683)) (node (lf 828762948696850582) (lf 3309875) (lf 828762948696850582) (lf 828762948696850582))) (node (node (lf 114910844690577) (lf 1504246261309063182) (lf 133054732320846) (lf 114910844690577)) (node (lf 10805805200) (lf 12839352759550854397980) (lf 10805805200) (lf 10805805200)) (node (lf 96218677297294) (lf 16443662549) (lf 96218677297294) (lf 96218677297294)) (node (lf 103366643826842) (lf 3359055) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 5838725143) (lf 114912791199888) (lf 5838725143) (lf 5838725143)) (node (lf 3825541159) (lf 128108608643239) (lf 3825541159) (lf 3825541159)) (node (lf 11289920815357093109778) (lf 134155989614776) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 175925887369248) (lf 3359083) (lf 175925887369248) (lf 175925887369248)))) (node (node (node (lf 1663117) (lf 13490512009) (lf 1179664) (lf 1663117)) (node (lf 85837127663781805736280076) (lf 14832803989) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12550774955) (lf 129758144512170) (lf 12550774955) (lf 12550774955)) (node (lf 3825655859) (lf 3227941) (lf 3825655859) (lf 3825655859))) (node (node (lf 43433863667727) (lf 15772377291) (lf 1425454) (lf 43433863667727)) (node (lf 87421510402190) (lf 1558296054712647706) (lf 87421510402190) (lf 87421510402190)) (node (lf 12684992653) (lf 134706483716307) (lf 12684992653) (lf 12684992653)) (node (lf 466999) (lf 3506491) (lf 466999) (lf 466999))) (node (node (lf 7674638256168252850316) (lf 936862535504150670) (lf 128657222615126) (lf 7674638256168252850316)) (node (lf 1482921) (lf 121510666338460) (lf 1482921) (lf 1482921)) (node (lf 3288719377) (lf 942167) (lf 3288719377) (lf 3288719377)) (node (lf 4094124061) (lf 3539279) (lf 4094124061) (lf 4094124061))) (node (node (lf 14362787991) (lf 12470512451469814947858) (lf 14362787991) (lf 14362787991)) (node (lf 11879653543) (lf 1044962122311188646) (lf 11879653543) (lf 11879653543)) (node (lf 133603213631667) (lf 3162371) (lf 133603213631667) (lf 133603213631667)) (node (lf 1745097) (lf 3482023) (lf 1745097) (lf 1745097)))) (node (node (node (lf 1400987) (lf 15638143177) (lf 102265050841116) (lf 1400987)) (node (lf 6936696433977169445004) (lf 119311441748167) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 15772016811) (lf 1941613) (lf 15772016811) (lf 15772016811)) (node (lf 3691405335) (lf 3162411) (lf 3691405335) (lf 3691405335))) (node (node (lf 96217938927759) (lf 15906480331) (lf 126456051843126) (lf 96217938927759)) (node (lf 2214846481) (lf 990912328639266970) (lf 2214846481) (lf 2214846481)) (node (lf 1360113478899417102) (lf 134156727894226) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 1531963) (lf 3408193) (lf 1531963) (lf 1531963))) (node (node (lf 5570224147) (lf 1712209) (lf 128657491050586) (lf 5570224147)) (node (lf 10847144912192706764806) (lf 133606435250403) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 401449) (lf 712759) (lf 401449) (lf 401449)) (node (lf 499757) (lf 3490139) (lf 499757) (lf 499757))) (node (node (lf 50031738724379) (lf 119861130461395) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416589993) (lf 1621353597059530792) (lf 12416589993) (lf 12416589993)) (node (lf 3825639475) (lf 3482023) (lf 3825639475) (lf 3825639475)) (node (lf 118211393167559) (lf 3252619) (lf 118211393167559) (lf 118211393167559)))) (node (node (node (lf 10537279629) (lf 58829979639883) (lf 1277980) (lf 10537279629)) (node (lf 8117414157133615890572) (lf 118761685926086) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 4094009387) (lf 202317388120144) (lf 4094009387) (lf 4094009387)) (node (lf 101717107859607) (lf 3457327) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 13892968591) (lf 15906611405) (lf 126456320278586) (lf 13892968591)) (node (lf 270353) (lf 1810525) (lf 270353) (lf 270353)) (node (lf 792729753094504590) (lf 2007157) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 103916399648923) (lf 3195205) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 1237015) (lf 5436416017) (lf 128658296356966) (lf 1237015)) (node (lf 127005875364007) (lf 1892455) (lf 127005875364007) (lf 127005875364007)) (node (lf 97318457409704) (lf 16443449529) (lf 97318457409704) (lf 97318457409704)) (node (lf 103916332548268) (lf 3514795) (lf 103916332548268) (lf 103916332548268))) (node (node (lf 102815008792731) (lf 7852499029) (lf 102815008792731) (lf 102815008792731)) (node (lf 1400875) (lf 128108541313192) (lf 1400875) (lf 1400875)) (node (lf 12416622771) (lf 3457297) (lf 12416622771) (lf 12416622771)) (node (lf 117661570236615) (lf 3391869) (lf 117661570236615) (lf 117661570236615))))))
set_option maxRecDepth 65536 in
private def p2537262 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10ba231c275053d 0x7ca232c40f02a6 0x82412844678422 0x10141c1446984aa) (w 0x28c235c3b50707 0x11be20283b488db 0x28a238c46b03cd 0x984128447380f6)) (q (w 0xef61bd83bc88eb 0xe240f483790775 0x11de03d843c8713 0xe6a23cc2d705d5) (w 0x10141d5447b880a 0x11f607881a48757 0x69223fc46f0735 0x8cc2334481835a))) (q (q (w 0x7ca242c2530907 0x80a243c26104c6 0xe2a244c25508d2 0x11ec1f4438b86f6) (w 0x12360a881e88917 0x123e1cf83ef070d 0x6aa248c05f0349 0x1ec052449381aa)) (q (w 0x12162428254892b 0x103a24bc103026d 0xfe41d244998176 0xe960658165071a) (w 0x78a24dc069015d 0x54188449d83a2 0x5fc0b8449f8286 0x128e1d583b48943)))) (q (q (q (w 0x12961bb839f0271 0x120a253c0a7070e 0xfdc1e044838506 0xb1e16381eb07b6) (w 0x29a1e0c0df05d9 0x2aa1edc1e708d6 0xfbc1e544a98082 0xe841ef83cc8797)) (q (w 0xffc20083b68743 0x12ae20283d2879b 0xeb21bcc379075d 0x12be1c284ad8802) (w 0xff21bcc37907ad 0x7f412644b18956 0xe7e1bb839e8967 0x4e2252c4a50771))) (q (q (w 0xea21cdc37d0736 0x58c0dd43a9880a 0x108c1ab8426896b 0xe8e1bd83a2884f) (w 0xffa25bc0df0355 0xf405543ff8802 0x12ee02081428973 0xdd606583750725)) (q (w 0x7121c9c03b0155 0x2ba25ec1c7002e 0x10405744bf8076 0x130e1ab84348983) (w 0x79a262c2d7061d 0x10141e344c7894a 0x132620083d4878f 0xe1a265c1f704a5))))) (q (q (q (q (w 0x5412644cd8796 0x37c0a344cf84a6 0x80c269c01b09a3 0x80e01f825304a2) (w 0x114a1c4c389014d 0x50a26ac41f00ea 0xd3422844d78226 0xddc1f6445186a6)) (q (w 0x107c162845289b3 0x49c098831089b7 0x137e11d831c89bb 0x13860f781f104d5) (w 0xf9a202c40507cd 0x10141fe43e788de 0x5fc0c381c688df 0x79425181ba89c7))) (q (q (w 0xe341fc836e89cb 0x79a1b7c0cb0002 0xfaa273c13708fe 0x10041ce43eb87fe) (w 0x128c0de43ad875a 0xdee1bd83b08947 0xc521d8c3ab07f9 0xc52274c0170032)) (q (w 0xee2275c013002a 0x50a1bbc3ed06ee 0x50a1f6c1270256 0x5c0a344ed81de) (w 0x13c6081830889df 0xdb2245c48b026d 0x82c10044f38632 0xaf227ac2a50542)))) (q (q (q (w 0xc6419144f784ea 0x11f623e80e289f3 0x7ca27dc1fd04a9 0x3440b044fd8512) (w 0x120e24182a289ff 0x952245c48b0645 0x3c407145018082 0x11f623e81aa8a07)) (q (w 0xdf61be83fd06d9 0x6aa282c0310155 0x5bc0e5450782de 0x142e10581fe8a13) (w 0xb3e16781f105a1 0xcda168c2750541 0x8d415c450d851a 0x19c051450f857a))) (q (q (w 0x144e0b7833c8a23 0xbc2200c4010709 0x6f228ac2130412 0x6415a44af895e) (w 0x7640f245178572 0x146e04481c68a33 0xdf6156837d07a5 0x1a182c3190609)) (q (w 0x10041ea43d3841e 0x6140c581c487ab 0x147603980a28803 0x51a28fc1fd0549) (w 0x4412844ed89da 0x5bc19c45218032 0x149608c85088a47 0xcda1e2c3c503d5)))))) (q (q (q (q (q (w 0xf40574527868e 0x14ae1e6836c8a53 0x6ea296c03d04a9 0x80414f452f83a6) (w 0x14ce07181a28a63 0x14d617d80dd05d9 0x14de1a4816b0671 0xc420c5c18b038d)) (q (w 0xd7c0d24539843a 0x14ee07a82fe86bf 0x14f61a4816b0675 0x7aa29fc07b0561) (w 0xf7c1eb43c38786 0xf7e04582bc87af 0xc3c2a0c01b0619 0x15160fe829e8a87))) (q (q (w 0x15022a3c3b106d5 0x292262c4c505ae 0x6bc0f44541804e 0xdc61b880008a93) (w 0x32a000c3730001 0xe3c0654373871a 0x32e1c880ca871b 0xdfa0f5c3bf03d5)) (q (w 0xfe41cb437f87de 0x7ae1fd81ea871f 0xdc21c6c3f70719 0xf741e1437187ba) (w 0x61d980008723 0x12821cbc0770a5d 0xec41b443b3833a 0x73c0f243b18376)))) (q (q (q (w 0x79c1bb8322877f 0xf76142850c8787 0xfbe19c82870679 0xaca1fbc0710155) (w 0x75c1ba43f987aa 0xdb425882b087f7 0x12860e982c500ee 0x14360e8837703cd)) (q (w 0xcf2297c2d50609 0x9b419d454b85aa 0x152a2a7c1630a9b 0x12022a5c16304da) (w 0x12c4157448182c6 0xc6410f837c8aa3 0x1dc2a8836a86fb 0x11ac0f2455183a6))) (q (q (w 0x4a418e45538146 0x12422abc3150aab 0xb142a8449182c6 0x15661ff83688aa3) (w 0xe5a18fc319063d 0xb1419683290a8e 0x1d416282ae8653 0x151e13d829e865b)) (q (w 0xc322adc1fb05d5 0x20c15d455d85ae 0x15861ba83e48abf 0xaea2b1c08309ed) (w 0xbb22b2c08b045e 0x722106c2f3041a 0x7341b545678102 0x15ae0b784bc8ad3))))) (q (q (q (q (w 0xfd22b6c16f0345 0xb240f943f586ea 0x8fc2aa42c98596 0x412165c30d062a) (w 0xbb2082c38d0732 0x5fc0b9438d81c2 0xa8a1ccc1ab0352 0x7ca2aac1fb0552)) (q (w 0x156a2b7c2a9054e 0x8e4233455b85f2 0x7440f244678512 0x15ce0e881e68ae3) (w 0xc922bac379055d 0xd7c19c450d8a1a 0x15de11c81f286bf 0x71a2bcc05d0139))) (q (q (w 0x5b419d457b82de 0x5bc299457d8692 0xf3e1e782488a67 0x2aa2bfc1fd05d5) (w 0x5412940398072 0xaea2c0c1fd0966 0x7dc2a345838592 0x4c128458583de)) (q (w 0x5540ab83748b0f 0x16260bb83a486eb 0xe461c883f30689 0xd121f9c23509f9) (w 0x8b4128434587ea 0x149a2c5c03507eb 0x88c23a452784e2 0x1636111824c88eb)))) (q (q (q (w 0x163e12a80190155 0x9ea2c8c18102e1 0xde40de45938506 0x165e03b82ae8b2b) (w 0x7222ccc2f50649 0x4540e5459b8226 0x167e16b83148b3b 0x72a295c52b0ae5)) (q (w 0xddc27c45a18232 0x7940be836a8b47 0x128c2b9417d83aa 0xdc22d2c1d10947) (w 0x53406545a780f2 0x6040e540cb8296 0xa0c19b414b8392 0x4540e4414d8516))) (q (q (w 0x53616b814c822b 0xe92145c28304ed 0x3e41e9405b80b6 0x155a07cc04b009e) (w 0xce21d2c55d05ae 0x2921e9c16d0692 0x7e40f9455780ea 0x15760c081e083f3)) (q (w 0xa142bb45a98256 0x5c22bbc2bd0576 0x16ae19e8337030a 0xcf2241c48304a5) (w 0x61419e45ad84ea 0xdba0c2c275066e 0x5c419e436f823e 0x15ca0c2c275030a))))))) (q (q (q (q (q (q (w 0x6a22d1c1590b46 0x7f428045af81be 0x50c078801b01ca 0x163a072c041028a) (w 0x3d40704501807a 0x10d2070c2eb05e6 0x8fc18e40f5835e 0xeb61d681b88b1f)) (q (w 0x15da2d8c1fd05e5 0x82612a82510412 0x3822d9c1fb03e5 0x5cc0d245b583fa) (w 0xe6407180cf01e2 0x16e611c826a8b6f 0x147a2a4c1510a91 0x120e0fe84fb0906))) (q (q (w 0xbc223fc47f0269 0xa409c45bb83fa 0x16fe098831c8b7b 0xaea2e0c1fb0545) (w 0x9e61ef8279050a 0x8de18782370629 0x170e014802f080d 0x170c21280250815)) (q (w 0x170e1aa84588817 0x97419245c5886a 0x1726221840f0b8f 0x10c22e5c1d9083d) (w 0x10da218c35306aa 0x10c6218844d06ae 0x11222e6c0650711 0x10b2224c43306ae)))) (q (q (q (w 0x722211c42306aa 0x16fe11b830f0b7e 0x50a2e7c0890395 0x8340ff45d18022) (w 0x83616b82ec83ff 0x174e07b80f10281 0x42608483ed0391 0x2ba2eac0850879)) (q (w 0x4c0e445d789de 0x13da2ecc0850156 0xbd417645db802a 0x153619f854c8bbb) (w 0x157a2efc06b0541 0x7b4134455f845e 0x4c0a2426784ce 0x9a607b80f10ba6))) (q (q (w 0xac22bac0770ae9 0x3240b242b1843e 0xdc41ca83a701ae 0x6e40de800300b2) (w 0x11ec1d58135026e 0xe08181e3076a 0x35e10b820b08f1 0x6a20b2c2fb05d9)) (q (w 0x84c17f421786c6 0xbfe01d849a8427 0x68a1cac0130281 0x45c24f447982e6) (w 0xe561ca8144893f 0xf8226bc03b09ad 0x7ae07482f703d6 0xa2a1f0c4990855))))) (q (q (q (q (w 0xaa42c244998532 0xca60e983288b0b 0x6922f0c2290411 0x80415145e38302) (w 0x179e00d84888bcb 0xb6a2f4c0170ba1 0x158417b45eb866a 0x103c12e84428ac3)) (q (w 0xc3c11b831c8bdb 0x7fe0ff82f28bdf 0xaca2f8c22d0911 0x86400345f3843e) (w 0x14cc077856c8433 0x17d60b480d28a67 0xcda2fbc2870695 0x18c00045f984ea))) (q (q (w 0x13cc1f584f880c7 0x7240ee85f487d7 0x5bc0e245f58396 0xa9410584fc8bf7) (w 0x5a41a5420b8542 0x441f6434b82de 0xc3a0e2c1c50396 0x101a187c5ef025a)) (q (w 0x37c0d144fd82a6 0xabc2a6836a8bdf 0x17f603485ae8a9b 0x17fe0d881b301a5) (w 0x13da0c5c18b0a45 0x1152300c0170036 0x1cc20e4603869a 0x181e1a6843e8c0b)))) (q (q (q (w 0x1826221821f08a5 0x117a171c2e30491 0x1ec302460b869a 0x18361aa84548c0b) (w 0x10de1a68351086d 0x104a307c3510869 0x105a308c07700f6 0xe84123461380ea)) (q (w 0x82c15c43a1826e 0x92a105c2750a1e 0x17ac0e54615805e 0xf7c0458119062a) (w 0xd761ae852287bf 0x7922f5c15103cd 0xbda30bc1af0172 0x110a30cc2e101d2))) (q (q (w 0xbc253461b805e 0x53c01283888c3b 0x188615f809a8c3f 0x4d20eac1d507f5) (w 0xc9c23c43ad875a 0x11e606f839487f7 0x2aa0e2c1130389 0x45c0a14623806e)) (q (w 0xfc0a1462589d6 0xf7e11783de8c4f 0x14122acc559076d 0x36c0b2450580fa) (w 0xcf41f7827682cb 0xffc264854c87df 0x7940c781ba8a9b 0x11a42dc82508c53)))))) (q (q (q (q (q (w 0x4d40ca81b88b73 0xeb20cac47b0756 0xed424e818f0322 0xdc20cac1d1032a) (w 0x123c09b43718056 0x123e16b81fe875b 0xc5427580170411 0x4940968310893b)) (q (w 0x18b608181b88c57 0x6f40dc80590b11 0x11cc24881ba80b3 0x79c1da83830756) (w 0x61c0d141b980f6 0xbc24a44918302 0x18c6162854c8c5f 0x13c202dc17700b5))) (q (q (w 0xb8409c44f1843e 0x18d601481368c67 0x76e0ed81dd01a5 0x78231bc1130acd) (w 0x18e60e381cb024e 0x13b231dc145085d 0x941ed463d807e 0x10660ec84188c7f)) (q (w 0xbc231fc14f0c7d 0xac2d3464185f6 0x169e146834a8057 0x29a321c15b0285) (w 0x3640a24645805e 0xddc190464782ba 0x53c01484e68c93 0x193611783108c97)))) (q (q (q (w 0x193e06a81ad0351 0x1872328c13903d2 0xe6a0c8c1910326 0x18a20ccc3b50332) (w 0xe141c184ad076a 0x187607882ec8737 0x1144226834f08c1 0x38e07980e2889b)) (q (w 0x292228c12501a5 0xc5c245446180e6 0xd34223448b81fe 0x940534445888a) (w 0x2941ea82b0888f 0x26c147805c87ab 0xcd41654097812e 0xc42147c2bb057a))) (q (q (w 0x1ec20442cb89be 0x29c0518025081a 0xade04182b68c53 0xa8a329c0470485) (w 0x46418a465583fa 0x12160fe84848caf 0x4e232cc29b0a15 0xfa41d183c705c6)) (q (w 0xb8e0a985c707e2 0xfa628e84730839 0x106a20ec07d0971 0xfd220dc42106a6) (w 0x15d41cb4421807a 0xc403480ac872f 0x1476043820a8973 0x1240278215000d))))) (q (q (q (q (w 0x2a400880ac809f 0x3f410c421580d2 0x15d609984648433 0x62a282c0c10a09) (w 0x61c2f1418b82d2 0x18fe05d863e8bc7 0xcda30fc0bb0c3d 0x4a4069465b85ae)) (q (w 0x197618c845a8253 0x2de21480b70819 0x17c232fc479085d 0x2cc20f4661807e) (w 0x6ec2a785968167 0x14c22a7c3ab0956 0x9d415a459784e2 0x74c03981ba856b))) (q (q (w 0xa430483a080e7 0x8b416583f483a7 0x50c2e885da8597 0x4b426f43f58c02) (w 0xfc0a1831104a2 0x160a096c117045a 0x20420944df8106 0x11fc0f345d1810a)) (q (w 0x60e0c1809c88ff 0x9ec0f782830bc9 0x161e00d85868507 0x1892141c28309e9) (w 0x1222187c117061e 0xb322edc0190022 0x12040dd462587ba 0xebe1dd83af03ca)))) (q (q (q (w 0x14a21ddc1630c59 0x44c0e54481810e 0x9e604582788a53 0x129624681510949) (w 0x10ea331c1510641 0x8ac13c46658b46 0xfae0ac83ea84f3 0x78a2d9c5b308c5)) (q (w 0x1c40dd41e386ee 0x199e268842e86ef 0xabc334c4f308ad 0xedc264c3ff0992) (w 0xabe03d82ae8cd7 0x10ca2f2c0690bc9 0x40c0ca44338c1a 0x10e41aa845e832b))) (q (q (w 0x7442f683ea8873 0x13ca1f5c45b081e 0x74429f845f8962 0x114c22d86090856) (w 0x14fe0e886688963 0x11b21d0c0290741 0x1532236c61700ca 0x7bc16644b5896a)) (q (w 0x152c156454d83da 0x87c081862d0616 0xc2e20284ab0756 0x189205fc0bf081d) (w 0x131626282d7047e 0xed41db83ab0969 0xed41c1862e896b 0x1654157454b885e)))))))) (q (q (q (q (q (q (q (w 0xc2c1fe42af80f6 0x117c158459589e6 0x1a416a85aa8563 0x9b420282a1060a) (w 0x87c279837d07fa 0x744221845b036e 0x117e15f84c50962 0x117c2a685e50b89)) (q (w 0x3fc157842a8c1b 0xb3411f82350622 0x12c4298826d050a 0x18342a6845f057e) (w 0x116a157c45303a2 0xfda22fc1d10b2a 0x116c15880c1006e 0x117c01bc42f07d6))) (q (q (w 0x110c258845303a2 0xfae16782bf098a 0x58c15683790c59 0xcfc19b833904da) (w 0x87c18583fd06d6 0xda185c45b03a2 0x110c167830b03a2 0x114c15f83eb05b2)) (q (w 0x124a01bc2bf0962 0x8c27a84c7066a 0x12d40348071015e 0x5441aa8573086a) (w 0xc42185c1d108b2 0xc42074379822e 0x1a4038864b015e 0xc4c21a84b501fe)))) (q (q (q (w 0x54418583550ae6 0x74422c8379085e 0xd5425c84348617 0x116418580b1017e) (w 0xfac01b82bf0886 0xa24166823f046a 0x544217430b855e 0xc2e18584528627)) (q (w 0x5240a8849f085d 0x1ec05c84b50ae6 0xafc229842b03a2 0xc2c14482cd047e) (w 0x13c201bc2af006e 0x87c18242af8632 0x114c317842a860b 0x107c05a842a8617))) (q (q (w 0xde605c842a816b 0x153a1f5c117085d 0xf342f543f780ee 0x5bc034835e879b) (w 0x15a42bd445f8bca 0xf54255807107fa 0x10ac10f802f055a 0xd7a1eac44308b6)) (q (w 0x11bc279435f8932 0x734237c45b060a 0x124e16a82bf0c6e 0x110a24fc0910a51) (w 0x1902249c43d0926 0x59406940db81b6 0x124c1e9863703ba 0x124e1678037087a))))) (q (q (q (q (w 0x11ec09b8029081d 0x2c42ba81e9076a 0x6b42ef80970a0a 0x12f4006833106ce) (w 0x3fc217857d0102 0xb94221856b0ace 0xb3c249843d053e 0xf9c24644b1806e)) (q (w 0x2c422d80f5060a 0x110c16a8081012e 0x9042be856b085e 0x124c21e84b10ade) (w 0x71a182c037059e 0x10f418283350102 0x11ba182c037059e 0x73422182bf05aa))) (q (q (w 0xf342794305860a 0x87c2f683a0879b 0x15d407f845b081e 0x1fc2ec80c10392) (w 0x18741b3421f885e 0x34c17d85df0666 0x2040e381c9021e 0x10f4221821f07a6)) (q (w 0xf320e3c43d0ad6 0x10bc282845b017e 0xdf413685de8667 0xcce0e6833308b6) (w 0xf4c199853501a5 0x10f422181c703ba 0xbc2e641c7857e 0x10d407a842b02a2)))) (q (q (q (w 0x20404b80b101eb 0x15ac217844307a6 0x3d204bc443043e 0x25a07ac42b0172) (w 0xffc1b540978482 0x35409c839d043f 0x15d417d833f05de 0x126428280d3066e)) (q (w 0x2ac05480230536 0x10bc07a842f07a6 0xd7c28940a98886 0x77404980a902de) (w 0x71c04b81cd0122 0xc141ee82cd087a 0xb3c01b82bf0926 0x25e2e2809188a6))) (q (q (w 0x2a60b7849f0ad5 0x24c02883e107a9 0x15b4299856b01c6 0x148c19f82bf06ba) (w 0x2a4217851304da 0x10f404b845f05b2 0x8e42a68037059e 0xb641ee82cd0482)) (q (w 0x14c2048c4530122 0x10f204bc2850512 0x8d41888119006e 0x153404b82cd047e) (w 0x139201bc091098a 0x16bc0d581ad02c6 0x50c217409181be 0x28c2398612812f)))))) (q (q (q (q (q (w 0x38e11084b28153 0xe2207ac03509f5 0x6440a8848d0332 0xdaa0c8c02f02a2) (w 0x7c04c419983b2 0x9c0ac83da8133 0x17ac0a4865e804f 0x11ac2ab41c783ce)) (q (w 0x90606a847e846b 0x29a124c02f0491 0x39c1b74285875a 0x4e409b8053000a) (w 0xe2c1d180a7014a 0x3b42b0400582f6 0x7a400281e680a7 0xe8c3284005877a))) (q (q (w 0x2142d040ed877a 0xa6e11d83108513 0xaea167c1d90bd5 0x11c13542ef8112) (w 0xcce2d48142860b 0x146095812f00a1 0x4be08d803f0bcd 0x14842c3803f0039)) (q (w 0xd3422e435f8456 0x10ea1b7c45906d7 0x11b2054c3e90152 0x11b21cec43509aa) (w 0x56419143a18172 0x4360868642875b 0x57a14ac2950145 0x2920afc0cf01a2)))) (q (q (q (w 0x8840fc43d58706 0x7e6243825104a6 0x112a1f4c34f0895 0x9641e2445f86ae) (w 0xcc0b0446d84b6 0x44c237c395028e 0x4d60a881348927 0xe2c09b80a709f9)) (q (w 0x84413541378746 0x8a6114849c8423 0x173224ec3b50bd5 0x94253449f835e) (w 0x111e05d84468963 0x12d60ac84710a81 0xdac22280270821 0x1136298844c804f))) (q (q (w 0x734013836b0859 0x4402f816f0b36 0xec01983e1007e 0xd2c0f8831c804f) (w 0xb7432c83670622 0x9c0b280db05f6 0x44c0ce816f019a 0x124a013c03f002a)) (q (w 0x6842cd83950256 0x101a013c011004e 0x97417144078b8e 0x124e1a7845c85c7) (w 0x112a262c15109f1 0x101c21244d58926 0xa6e119829a880f 0x17d2278c56f00d9))))) (q (q (q (q (w 0x197433144fd8102 0x1a40b784d48a47 0x14ce0a3842e89ab 0xf6a13dc28704f5) (w 0x127220cc4250832 0x110c212c6450706 0x87c1e445418856 0x15d420584190496)) (q (w 0x1c061821d00a2 0xbb40fa82dd09ba 0x1574066844d05e2 0x68402f816f09b6) (w 0x133430a4051839a 0xb7429c821f8c8a 0x14c414f853503ea 0x10ac22184930896))) (q (q (w 0x1440ee85f5063a 0xcfc26a805f037e 0x7bc132835906b6 0x17dc1a581f10a2e) (w 0x1460b785a702d2 0x7d407c85ed0491 0xf2c225829f0186 0x17c05183870926)) (q (w 0x2c040842b0886 0x72207cc0710022 0x7c413280f900a2 0x5a42fb834b03de) (w 0x1460b784d506b6 0xb7406985350899 0xd6c0288119021e 0x5a42fb834b03de)))) (q (q (q (w 0x20404c405182de 0x26605880b507c2 0x6840898027028d 0x3e602f8540804f) (w 0x6fe0e481cd0a81 0x92621584250889 0x10ba125c4d90a45 0x73426a802701f2)) (q (w 0x13541bc80110392 0x2541f9801c81f3 0x73412480b50132 0x172c12440958392) (w 0x17404a8081016a 0x1b402f82a9054e 0x256217865905e2 0xd2c02882910131))) (q (q (w 0x1354013842f0b4e 0x3f407d804880a3 0xf8404085f5003e 0x10ba04cc0b1016a) (w 0x9c02f8099037e 0xc920dfc4d501f2 0x124025814904ae 0x12c2ba85c88097)) (q (w 0xe1c26c82190186 0x2c040842b0146 0xbd404c81bf00e2 0x1354013842f00be) (w 0x2541b3400b81f2 0x5a40b780f90016 0x9c26a81a1033a 0xbb41b7400b80a2))))))) (q (q (q (q (q (q (w 0x1241f0404b85ba 0x151c03640498162 0x1342bb826503e2 0x80400d800d0026) (w 0xa141f8840680a3 0x1442ba840b026e 0xbec07e80fb0092 0xbd41b080d305fa)) (q (w 0x43c08c800d0096 0x2c07f80130386 0x5a40b78027085e 0x2e26a81a100be) (w 0x43c06982fb06dd 0x112a013c16902de 0xb74249836f0b62 0x1461e6845a8093))) (q (q (w 0x256045808109b5 0x34c00881310391 0xb6c17282fb04aa 0x12411683110cae) (w 0x6840b4816f004e 0x7f403640278016 0x8b432b82db05e2 0x135400581a102de)) (q (w 0x9c025400b804e 0x2e0b781a10016 0x16c427d822d05b9 0x12627485be804f) (w 0xc92010c021009d 0xa54196404b82a2 0x13e255838300ea 0x105a04cc3b50856)))) (q (q (q (w 0x17ac2b981cd0ad6 0x32c12040f982a2 0x734248817501fe 0x15ec31c850906e2) (w 0x29c038807902de 0xed41c185110152 0x1054209806701f2 0xaac2498357016a)) (q (w 0xa4c0e3842680cf 0x48c14083448197 0x2340cc817d06da 0x13c1c083fd011e) (w 0xd3c065804f80ea 0x7640f380eb058a 0x13c216408d8a32 0x14640f380eb011a))) (q (q (w 0xb141a9834f03b2 0x7742b5404f8132 0x19c217408d8926 0x5bc027808d038a) (w 0x19e1ab84350926 0x236190820700a5 0x37c047c5ff0ad9 0x5bc1f7409985b2)) (q (w 0x1674040841a8197 0x5bc149809905ae 0x20429240998926 0x124c14982d70836) (w 0x3540a8847e81f3 0x141a07dc0ff039a 0xa4c28480fb00da 0x124c0b784bd085e))))) (q (q (q (q (w 0x14f424c836681f7 0x34c0c384010bc6 0x70404780dd05ce 0x3e425e82d901f6) (w 0x32c249816f0132 0x34a047c2930926 0x130a04cc0f109c6 0x13c1558067011e)) (q (w 0xd9c24c81a6809f 0x10f2033c32f066a 0xd4c22c404f809e 0x3e608b84d0811f) (w 0x3ee02080690cc2 0x3f600b84d10bb5 0x43e2f480470a41 0x48e06980d90729))) (q (q (w 0x4de12a823304a5 0x17fa005c00b0351 0x5a62b5856d024e 0x28c2e886310851) (w 0x12341da83b70706 0x1c42b581cd0116 0x51c217808500be 0x6b40b781cb0022)) (q (w 0x20404280b50ada 0x5a60b781690396 0x79c0a485e90625 0xeda0bec3b502eb) (w 0x17a421741998c62 0x10a40cc8174834f 0x5f41c180a30ba2 0x15ac0e6816f016a)))) (q (q (q (w 0x22c042808100e2 0xa74289417580be 0x5f612a848905b2 0x374174818b01a5) (w 0x4c00d825502fa 0x5d42848525024e 0x2620b4c56b02d2 0x140a04cc509024e)) (q (w 0xd7417480d3038a 0x26400c801104aa 0x6ac0d280f1030e 0x110c0b7856b02d2) (w 0x6ac04c857a81e3 0x68a04cc16f034a 0x2e424f400b8016 0x8606680208173))) (q (q (w 0xb8a066c01101f9 0x11c405240fd8052 0x10ba0b4c025029e 0x7a424681490976) (w 0x5f6045852882eb 0x29a03bc077083d 0x1c4310418b80be 0x16f20ccc2b3055a)) (q (w 0x11620d5c40f08ca 0x4401041bf869a 0x7061d9833a8043 0x17ca0e1c31d0a85) (w 0x74433541c580f6 0x31404f420183d2 0x7441d0409f80ba 0x8ce30d842a8433)))))) (q (q (q (q (q (w 0x7660e881d9082d 0xc52120c1d10a55 0x137a094c30d0252 0x8bc2b142498456) (w 0xa062c3831084cb 0x105a148c11708dd 0x181421d80750c22 0xa561a9844a80eb)) (q (w 0xc8a05dc0bb0969 0x9741d641e383c6 0xb8e0a883228553 0x14a17ec4f7006d) (w 0x122c18a405385c2 0xd841754313861a 0x53406b81f285d7 0x5361b1800a81af))) (q (q (w 0x11ca18ac1ad0015 0xa0218ec57108d6 0xe405f4281845a 0x25a01cc0b1016a) (w 0x13fa04bc14902a2 0xa742d5432d819e 0xd6c32d40e181c2 0xd2e0e8839a868b)) (q (w 0x11cc0cb819309c9 0x7ca0c9c1d10696 0xa9c2cb4197826e 0x8e4290434b83de) (w 0xd6e01e848486b3 0xd7613a80870a1d 0x60e0b885910305 0xa5e1a2829705d5)))) (q (q (q (w 0xbae2f685a3081d 0xd6c17543458a0a 0x112c2e1845b054e 0x128420f850506ae) (w 0xa9c1ad86090632 0x15bc1ae845308b6 0x112c1a8845d0b86 0xb5c14b435d86ae)) (q (w 0x11741ab844b06ba 0xc3a14bc5c306a2 0xd1426d435d85ae 0x744229844306fa) (w 0xd140fe8136868b 0x65a1a2c45b03e6 0xec1a2419783fa 0x170c0c2855b06ba))) (q (q (w 0x11742d5826d0a4e 0x6341ab844b06a2 0x9c40cb4361836e 0x7041b3436d8a8a) (w 0x90c0ae82668383 0xd1c1a481f301a6 0x3401b831b0382 0x51c300810b0036)) (q (w 0x7ec17482e5072a 0xdbe150829f0a8a 0xec174829d0bad 0xfdc1ff853e86e3) (w 0x73c1df83b5076e 0xbf404e84db083e 0x5c00d800d01ca 0xbc40d682750276))))) (q (q (q (q (w 0xdc40da8189030e 0xdbc197836704d2 0xd840db835d0076 0x6341ab844b0b86) (w 0x39614b835108ba 0x11c022821b0689 0x58413a827104da 0x6d406880e50286)) (q (w 0xcbc1b3826906e2 0xd740db803b06de 0x11742e1829706c2 0x6341ab844b06a2) (w 0x188c0388200808b 0x58428284db008a 0x34407281430292 0xd9c0d68269036a))) (q (q (w 0xdbc197827504da 0xd840db835d0076 0xd4422e82970b86 0x1160c683570896) (w 0xc6c0b086530155 0x42c00b801b001a 0x7cc1ca8147006e 0x36c17c82e706da)) (q (w 0x9d41388371008a 0xd741b0803b06de 0x117414b85c3036e 0xde1ab844b06a2) (w 0x952022c17f096d 0x3fc09f40e58036 0x4fe0b185ee8277 0x74a0a1c5ad08b9)))) (q (q (q (w 0x116c207844308ca 0x11720bfc42f0bda 0x3c41b54187867a 0x2dc332840c8313) (w 0x1ec0e881ba816f 0x8ac16482b6836b 0x80613a845c83a7 0x11720b9c32702e5)) (q (w 0x5b422e416b82d6 0x86e1a4845c82db 0x1172134c33908b9 0xcec22e4275866e) (w 0xade16b845c852f 0x1172164c32705b9 0xcd422e42d78662 0x9c6138845c85bb))) (q (q (w 0x9f2139c27308b9 0x5bc22e427d864e 0xbc61a3845c82df 0xb6a17cc4f708b9) (w 0x144c22e42db864e 0xcc629e845c865f 0x117219ac3270a8d 0x149c22e433787ba)) (q (w 0xcee231845c8673 0x117219ec3270b09 0xc9c2db4185830a 0xd1e1938398868b) (w 0x11721a4c3a508b9 0x17e422e435787a6 0xd862fd845c86bb 0x11721b5c56d08b9))))))))) (q (q (q (q (q (q (q (q (w 0x16ac22e436f8afa 0xb46168845c86e3 0x1172105c20b08b9 0xfbc22e43818a6e) (w 0xe6e2cf845c8733 0xa0a147c28f08b9 0xfd422e4283864e 0x9e619382788743)) (q (w 0x117215ac2b508b9 0x16cc22e43a58ad6 0xece284845c875b 0x1172106c20d08b9) (w 0x19c22e40f181e2 0xefe318845c80cf 0x164a04cc09908b9 0xc9c01343c9864e))) (q (q (w 0x9ee193827a804f 0x117217ec2fd08b9 0x147422e426584ca 0x35e06b845c864f) (w 0x1172070c0e108b9 0xdb422e41c18382 0xd2e1a5845c86db 0x1172065c0cb08b9)) (q (w 0x40c09a43cb891e 0x78a09ac43b08ae 0x5820f1c65d03a2 0x77428284d709da) (w 0x44c01d80850392 0x7240e5803b0666 0x34a0b0c0850226 0x12fa0adc15d02b6)))) (q (q (q (w 0x2f420f415d80fa 0x37c09a842e817b 0x234191413581aa 0x4ae09581de811b) (w 0xe220efc3170481 0x42c3134323835a 0x1de03b84528667 0xf4e2f581510c91)) (q (w 0x9f21eec03507c1 0xfbe12280f104f2 0x93e01a8487049d 0x41a1f9c03504a9) (w 0xb841c783210632 0x47c2b9843f06e6 0x129c142817b01ce 0x13640a8848d0bd6))) (q (q (w 0x29c1c183b5070e 0x3c402f83790046 0x16ea073c42f048a 0xe1c06a84d90b32) (w 0xde412b80a7094e 0x8c02f80e70b02 0xfcc01f842f0aea 0x14542bb40e78856)) (q (w 0x40c30541078b02 0xb6c1a6843f0452 0x41c1c48315023f 0xf84253828501aa) (w 0x15d40738011066a 0xa6402f803f085e 0x1384011842b07e6 0x39e12a824d07e6))))) (q (q (q (q (w 0x18a4083c07b07f1 0x624114c40d0812 0x87412284110456 0xd3424b843e8313) (w 0x14c19242858c16 0xa1413881f3040a 0x354005822d04ae 0x187c0bd81ad0962)) (q (w 0x10c090839f09b2 0x94223838706fe 0x62431f814f04ae 0x14541b6402584da) (w 0x53c2584027804e 0x10c0e582288087 0x6401380d50342 0x9b4012822b0036))) (q (q (w 0x4dc12983e1043a 0x17c215829901ce 0x10e0838472804b 0x9c41c082cd013d) (w 0xf641c580a9069a 0x3140cc405387c2 0x1d613682b300ea 0x10c03a8053087d)) (q (w 0x2da029c3e104da 0x115c22a834d01e2 0x34a03ac257048a 0xd341f6809f8702) (w 0xf840218053087e 0x9ec1b3405384da 0x4dc03a805301e2 0x94c31e8213001e)))) (q (q (q (w 0x13440a3819f05b2 0xa64115822d0036 0x39c10e8025085e 0x54122805f0856) (w 0x10c301402581ce 0x67402f81cb0c0e 0x121c013827106f2 0xa64215826d04a6)) (q (w 0x9401a819f043a 0x6c07380190456 0x10c21f405381ce 0x9c1a6800b08aa) (w 0x9c414c826d00be 0x1d629d8366804f 0xe8c09a80430879 0xbd40e5804b07e2))) (q (q (w 0x1d4268857f085e 0x9b402f80270342 0xb2414382570532 0x121c131837904e2) (w 0x14c10e842b04a6 0x8b41158025006a 0x1b407380190036 0x9e0d08398804b)) (q (w 0x96012829d00d9 0xa74280404b80d6 0x12c034844a80a7 0xccc06f812e80eb) (w 0x2a602084bb028a 0x9dc05bc22b0411 0x7c4182820281cf 0x2ac05480e703de)))))) (q (q (q (q (q (w 0x10407d83ef019a 0x9a2054c04b00d2 0xee207dc1a105d2 0xbb417a85eb0496) (w 0x78a083c1d9017a 0x19c0d6843d02a2 0x122407d810705ca 0xfbc12b842f04aa)) (q (w 0x9cc054828700d2 0x19e0258505090e 0xed425582ad08a5 0x2f40ec84db0bd6) (w 0x10bc1368067043a 0x12c282806907de 0xd3c24382730152 0x9f41a4406780ea))) (q (q (w 0x19c2f0822d0be2 0x19e025826100d2 0x116c0a881030945 0x9f41cd81d90baa) (w 0x21c2ed8019002e 0x141405e806700e2 0x1a41f780a9085e 0x21c07340678096)) (q (w 0x1a403384e104ee 0x19e025803d0096 0x197418483e70ae5 0x944055821d0162) (w 0x40c0a8803d0a42 0x10bc03483ef087a 0x19c210845b0152 0x1d626180678096)))) (q (q (q (w 0x11640f9852f0ab5 0x10141a8835504e2 0x6c22d8175076a 0x1d4225822d044a) (w 0x19c0258435035e 0xa740374075843a 0x12c03a852d00ce 0x19c029806e80eb)) (q (w 0x12e02580750162 0x15bc029c5450caa 0x1be15b85b480cf 0x4a203ac1cf0945) (w 0xadc29a8381045e 0x14d411681288153 0x160a073c2b70702 0x12ca07dc555045e))) (q (q (w 0x18a083c05308ce 0x30425c406180c2 0x30625780a280c7 0x172a090c2fb0419) (w 0x1702094c1cd0c6e 0xa82097c1f301ae 0x35c097813584e2 0x15d4205831281af)) (q (w 0x14d404f412f8bda 0x134097409f856e 0x48407780f3015e 0xadc27584e901a6) (w 0x2d40ec83d281df 0x9a417a80af0306 0x3bc067821b071a 0x10bc18b823b013e))))) (q (q (q (q (w 0x46424182fd061a 0x3411381170222 0x35c11b84e909d6 0xac051409f856e) (w 0x121c2c5402b814e 0xa7c01a8210814f 0x16fa06bc255049a 0x4641cd82b70032)) (q (w 0x12608c804881df 0x162079c13308f9 0xdec0f381e501d6 0x2041d94059877a) (w 0xed403883d48103 0x23e047844a8223 0x147a059c0b30739 0xaf2090c0530792))) (q (q (w 0x8ac04384810096 0x76432e83c2825f 0x9440fc82570aea 0x8ac1a984590736) (w 0x2d400880170896 0x3c409782730106 0x804066842f048a 0x134092811a819b)) (q (w 0x7c107801d06be 0xd424380a7049e 0x90421e401d8456 0x119412280f10cba) (w 0xd24147847c803f 0x7405b803f003e 0xafc012824501e2 0xaec15e827306f2)))) (q (q (q (w 0xb4c0f6812f0456 0xaec15e827303da 0xafc028401d8456 0xa04217822b0576) (w 0x7cc10181d9047e 0x3c400e85770492 0x9cc1bc82f9048a 0x4bc11582bb057a)) (q (w 0x441158468803b 0xf34220401f803a 0x3341ac8516804b 0x18ac0104051803a) (w 0xb6406182cb0b72 0x5c02881f3066e 0x145c00f822b0022 0x4bc00e80cd0106))) (q (q (w 0xeac1da81c68043 0x2d403880250376 0x10bc1cd81d9057e 0xa5c0b1801709a2) (w 0x94411c81f3051a 0x7c11580110042 0x91407880830a2e 0x7600e80cd025e)) (q (w 0x7e20781690855 0x5c00e84d1037d 0x5442d240218022 0x112c27d811f087e) (w 0x1c4115834f069a 0x84217801d0022 0xaea010c087016a 0xd3c08f844b020e))))))) (q (q (q (q (q (q (w 0x15d400e822b09ce 0x8c01a803f085e 0x2dc0ec80210072 0x8ac24440218042) (w 0xe601f8208804b 0x14601080830456 0x74c0f681f701ad 0x12c1a240a78456)) (q (w 0xd1205ac01d014e 0x2d4012803d00da 0xfa400e4025803a 0x26c0c08172816b) (w 0x15fc1b280c5034a 0xf42af804b0592 0x41c05380350012 0x9405a84fb00a6))) (q (q (w 0x8ac010808300a2 0xf342174021803a 0xf740e481cd0c16 0xafc09782090026) (w 0x7413c810707be 0x84045822b0576 0x8ac010808b0072 0xaec0838436803b)) (q (w 0x8600e822b05f2 0x74012c4c30895 0x1712010c0210073 0x13ec01c401d803a) (w 0x8ac0108011003a 0x8610082b8803b 0x76201cc14f0c69 0x1622028c08500fa)))) (q (q (q (w 0xdc203ec0eb023a 0x45c3264083856e 0x11602285ae814f 0xa9205ac2270c55) (w 0x114205bc2a30792 0x30e0a2814701ee 0xa7a066c1510329 0x141405f40d784e2)) (q (w 0x3ae1bc80bf817a 0x10ba07bc109085d 0x11dc22940db81b6 0x16ba08bc5a50213) (w 0x11606f80450186 0x4fa048c05f0121 0x12b418e81b5035a 0x7440488473070a))) (q (q (w 0x394268409180f6 0x10ba072c1fd007e 0x37c1a34045808a 0x47606882908237) (w 0x79208fc29d068d 0x132c0f941258ab2 0x41e8412f890e 0x55c082400184de)) (q (w 0x15cc2f5817702aa 0xe0c25683b5036a 0xc7423980c1070a 0x1f2082c07b03a2) (w 0x6f42b8857300aa 0xe0c25683b5036a 0x15603d81d1070a 0x6a40b580d901a5))))) (q (q (q (q (w 0x74405d407b834a 0x10f42218109081e 0x8c19183fa80fb 0xe5407c8149065a) (w 0x2ee06f811b00be 0x2ee05d82c90781 0x744048854b038d 0x24621e844308a6)) (q (w 0x114c08481930869 0x1ea048c091087a 0x43432380d30362 0xc2c24a842f0046) (w 0x1f4082805f00aa 0x6340508301069a 0x110c0488459087a 0x55c02d407b88a6))) (q (q (w 0x40425681b9036a 0x3040218385035a 0x7440c68473063a 0x71402b80008087) (w 0xebc24a83d7005a 0xb04021805f00aa 0xa4c0c681d10562 0xa5430484530886)) (q (w 0x42403d845b037e 0x1714048843d08b2 0x4741fd40018122 0x3e2016c2fb06c6) (w 0xbca021c0bb0066 0x1c41d84055823e 0x9d415c8163067e 0x7d419d4057830e)))) (q (q (q (w 0x87402f84f1043e 0x28415e820b0a1e 0xb4021405b8402 0xdd4236402d81be) (w 0xd041a1831f0642 0x19741e0836905ea 0x110c016845b0592 0xee426c83b707fe)) (q (w 0xb621e81d1038e 0x1c420f80fb08b5 0x294230849700be 0x10bc11981510c8a) (w 0xed41c1847b005a 0x405081d1038e 0x6fc1f48443087a 0xb1c0bc8072805b))) (q (q (w 0x9fc12d82590722 0x11e4262842e8087 0xda402184f90292 0xeac1ff84d909e6) (w 0x71c1da83b70772 0x2a422d865d03a2 0x10e221843d0556 0x145c16980b50b1d)) (q (w 0x80413283a1014e 0x684019813a80e7 0x55427a840f00b2 0x904201814902b2) (w 0x15c19f82bf06d2 0xb6432e835d0286 0xd2c100818d00e6 0x17aa02bc43d03a2)))))) (q (q (q (q (q (w 0x10bc119805b0222 0x10f405081d100ae 0x116414a80430886 0xb6000802d0086) (w 0x63c287837b06ed 0xda409283ad0806 0xb940e0833f05e2 0x74410082d10676)) (q (w 0xb1419583968087 0xa9c0cb40578aa2 0x8e415a405980a6 0x18ca02dc0e30442) (w 0x1ce07e81530052 0x10ba02cc33d00b1 0x504217407b81b2 0x246089842e80fb))) (q (q (w 0x10ba050c0df085d 0x4f4217403b8076 0xfe01f842e814f 0x10ba020c041085d) (w 0x42c21740338066 0x2ee276842e816b 0x10ba060c5d3085d 0x130421740d9872a)) (q (w 0x38e1e0842e81bf 0x10ba07cc5fd085d 0xe4c21740fb825a 0x40617f842e81fb) (w 0x10ba082c30f085d 0x594217410b8c6e 0x44608a842e821b 0x10ba089c59d085d)))) (q (q (q (w 0x4cc0af41158952 0x4760be842e8237 0x10ba087c10f085d 0x4cc0d5411f8246) (w 0x38609980e08247 0x10ba01bc037085d 0x4cc0bf412d82c2 0x4f625f842e8277)) (q (w 0x10ba09fc15b085d 0x57421741418666 0x516277842e8287 0x10ba037c13300dd) (w 0x30c21741298252 0x4ce269842e8187 0x15a072c0e5085d 0x38404f40578652))) (q (q (w 0x412070c45f056e 0x170c1a88147856e 0x6342e1835101c2 0x3440f881c281c3) (w 0x20c1cc817104ee 0x232041c2b7003a 0x19a046c31903ae 0xd6a068c1fd026e)) (q (w 0x14e033805303e2 0xa412e8303048d 0x86201cc0390552 0xd44033805b0212) (w 0x1c410c405b887a 0x804021856f0a1e 0x10ac02d8001030a 0x130c22580370b86))))) (q (q (q (q (w 0x10f41a8818d0cba 0x33422d400181c2 0x3ac21e80e10002 0x107a01bc4350003) (w 0x50408f404380ae 0xf14030855280af 0x97c0d682310582 0x7440dc83c30482)) (q (w 0x114c32e8109081e 0x52409f842b087a 0xb6400e838100ae 0x16e01b81bf01f6) (w 0x2b40a1810f018d 0x18602080690936 0x31c17882cd0af1 0x14cc02581a1052e))) (q (q (w 0x89406f812b027e 0x3f402b801b001e 0xe0403084890bb6 0xdc00e80fb05b2) (w 0x3e0df805b0082 0xdc072806d0089 0x272025c03f001e 0x16e4063805d0256)) (q (w 0x3402384e1065a 0x18ec09981150b0e 0x12c02081450a66 0x3ac00780370142) (w 0x1060378082801f 0x4ba023c2f50381 0x1434023856f026a 0x95c13582f104e2)))) (q (q (q (w 0x15bc234825103e6 0x7a023c00f02a2 0x4240e88047006a 0x74007808f045a) (w 0xd621581bf087a 0x125400f802308e9 0xe0c21584530212 0x5440e88573076a)) (q (w 0xd421e801d001e 0x73404d81d8803f 0x44090805f07b6 0x3d4083823d018a) (w 0x8c03382230b1a 0xd3c225805903fa 0x7400f800f02a2 0xdc00f80e70856))) (q (q (w 0x40c08b401f86f2 0x10f4007815108b6 0x7e215801f003a 0x7a01ac17b0119) (w 0xeac24e401f86f2 0x1c402881630376 0xf4034849b01e6 0x3c01b843d003e)) (q (w 0x183c020403d811e 0x2da020c03d001e 0x112c0fe8069003a 0x10400f803d069e) (w 0x10601e804101ce 0xb0c160820703d5 0x11fc12083c307a6 0x114c0a8810303a2)))))))) (q (q (q (q (q (q (w 0x7421e865d08b6 0x3c020803d05be 0x2c420e80bc801f 0x10aa007c01f001e) (w 0x7e01b800f005a 0xd1a016c2db0209 0x7c034802d0142 0x4f2016c3e9006e)) (q (w 0x3c1418069010e 0xf601b801f00d2 0x38c02a83650541 0x1a401e80a101f2) (w 0xb41648037003e 0x3b41e7402d87d2 0x131c06a8346806f 0x21c24d802303a2))) (q (q (w 0x421a8069087a 0x103c0148036807b 0xa60a884430bda 0xa201bc04308a5) (w 0xdc03180b703ea 0x3c21e8069007a 0x54400f8001086a 0x13d2014c3e9005a)) (q (w 0x25c0ef402d8402 0x6400b84db0622 0x1a401d81010286 0x6601d8044802f) (w 0xc9a016c0690059 0x13a4057403780d2 0x9c1e5403d8062 0xbaa013c2b70152)))) (q (q (q (w 0x1824250841f00c6 0x114c00b845b0cba 0x3c21e808f005a 0xa40008435003e) (w 0x6ec0b180f2802f 0x103c018849b00e2 0xed423d83ab00e6 0x110c21e81d10ae6)) (q (w 0x421a801f001e 0x1a400b815108b2 0x7c22c83530896 0xc1a00bc001086a) (w 0x3fc32e857307ce 0x116c16a86670292 0xf2c0ff803b01b2 0x10f4050801900d2))) (q (q (w 0x421a801f001e 0x1d200cc0170052 0x4ec031841f00ee 0xdc04f845b0206) (w 0x11fa016c15100d2 0x40c0e880030c9e 0xb7c21a80a908b6 0x110c01e8122806f)) (q (w 0x35410b820c8077 0x15cc1da847b0076 0xaba01dc151056e 0x116c0a8857307ce) (w 0xa401b84530076 0x10d40078443087a 0x54400b801f0002 0xeec0d140378032))))) (q (q (q (q (w 0xed40d680d50756 0x5442f5800308fe 0x9c22d81d10206 0xb7c00c802d006e) (w 0xa421a843d002e 0x60078001003e 0x600080bf06f2 0x5b40004003836e)) (q (w 0x5e08c8000801f 0x200cc08b0001 0x214000401f8112 0xa603f8000804f) (w 0x2016c1c90001 0xc0b340378396 0xf60b780008077 0x2020c0910001))) (q (q (w 0xcbc000404383ba 0x11e25e8000808b 0x2025c5650001 0x3dc000405186ae) (w 0x15e2fa800080ab 0x202cc3610001 0xdbc000405b86d6 0x186085800080bb)) (q (w 0x2031c3b30001 0xa24000406d8222 0x1ce089800080df 0x203ac2ef0001) (w 0xc027407783b6 0x13e27e80008007 0x203fc0f10001 0x2c0004083823a)))) (q (q (q (w 0x21604c80008017 0x2043c3a50001 0x146c0004089812a 0x23609680008117) (w 0x2047c14d0001 0x52c00040918196 0x2662e78000812b 0x2040c0810001)) (q (w 0x3bc000409b8252 0x60248000813b 0x154024c0bb01a5 0x64035820a80ab) (w 0x2a035c431086e 0x20a03dc1b300f6 0x1ae03581bf007a 0x29c06981b10015))) (q (q (w 0x25a041c07b016a 0xe140f385570046 0x1c40e683bf076e 0x1cc02c8081083e) (w 0xdf202cc03d07d6 0x2d404d80630112 0x14402280d304da 0x114c02c82d908b6)) (q (w 0x1fc03d806b0856 0x2341bc85c5037e 0x14604a8054808b 0x90a001c0030891) (w 0xd9c285856f05fa 0x36c17d80c105ae 0x10c03b831b021a 0x99c0048015005a)))))) (q (q (q (q (q (w 0x14401b803f0066 0xb742ad4055808a 0x11406b829f03e6 0xce40f940598ade) (w 0x90c02c82e903f6 0x1f4012804505fa 0x1540f085a90262 0xcc00a800904ce)) (q (w 0xb401b8147007e 0x183c022804100a2 0x5600880488013 0x2ca019c04300c1) (w 0xcc00c842b0136 0x260208009002a 0x252001c0030895 0x79a00ac0090082))) (q (q (w 0x5240e684c9076e 0x640d380470112 0x174038826d001e 0x183c0a38009002a) (w 0x16a2004c379008a 0x3e039806d00ae 0x3c164808f01c5 0x20c031807b00fa)) (q (w 0x28400581b10186 0x30c0088009008a 0x24050800b0362 0xc42004c08d008a) (w 0x163a007c22f002e 0x5c007802d0262 0x2a007c04b0032 0xb3a008c1b301ba)))) (q (q (q (w 0x241198453046a 0x44027841f001e 0x3e215860f002e 0x3c000c2db0001) (w 0x131c01a84a4801f 0x754092401582a2 0x2c1a083e5035a 0x3540f5861901d2)) (q (w 0x198c12d8259002a 0x116c00283f105c6 0xbc16f81510cba 0x3c004860f0886) (w 0x62c0764005837e 0x14215400b8716 0xaf400d8036800b 0x133c009829a801f))) (q (q (w 0x140fe80d100ce 0x61a7844b0002 0x354090805f094d 0x5e004801d0b62) (w 0xc6406a85dd0cc5 0xfc400b844f002a 0xd3c00481510016 0x112a005c2c9069a)) (q (w 0xd3c005802301a2 0x6fc30780050002 0x31a000c0eb0856 0x854018801300ae) (w 0xd3c22580110936 0xd3422c860f0002 0x212000c001004e 0x1914052805f00e2))))) (q (q (q (q (w 0xbc000807f0012 0x16000807f0012 0x110c00481910869 0x16a005c42b06f2) (w 0x123409c81ad01aa 0xed4000800902a2 0x141c3839f0706 0xde4000807f005e)) (q (w 0x1621580090016 0x2e2e280010139 0xafc26d801f0041 0x103c28285cb079a) (w 0x11ec1e384d90072 0x116c2a483b50772 0x40758009086a 0x9422180050016))) (q (q (w 0x46c003804c8017 0x7840f68239019e 0x9cc04980c705a6 0x3400780750156) (w 0x22c093801b0026 0x14004801f0132 0x1e000800b007a 0x107c22985cb077d)) (q (w 0xa40d681e9076e 0x2140d2815100e2 0x401e800900d2 0xcc41458366801b) (w 0x16c06982e70436 0x49c04885ff0022 0x9c037806305b2 0x140068091010e)))) (q (q (q (w 0x1c000800b007a 0x2e2002c005017e 0x1fc21a80d10046 0x5442158001048a) (w 0x12003c0050012 0x1c001800b803a 0x4002824500fe 0x4bc13885de8007)) (q (w 0x8c20884750ade 0xd540d780b90c3e 0x4122807f0012 0x4122807f086a) (w 0x10d2003c00902a2 0x91403f800700ca 0x10ac0018001000a 0x66c064803a800f))) (q (q (w 0xf8c103861905ee 0x13e43318079074e 0xea426c80a30056 0x15241da83b90706) (w 0x40328355035e 0x10d418c800902a2 0x91403f84390866 0x1c2118001000a)) (q (w 0x14122807f0862 0xde400580030002 0x10d4029845e8007 0x14122807f0006) (w 0x1fc2e240038002 0x40018005048a 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2537262 : (runProg 5 (evenMask 217) (s2537262,get4 s2537262 0) p2537262).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  intro h48 h56 h59 h69 h76 h95 h97 h124 h128
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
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
  have u126 := (R u128 (R u127 (R u124 Z3291 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have u12 := (R (R (R Z3931 u48 48) u76 76) u112 112)
  have u17 := (R (R Z3999 u48 48) u112 112)
  have u32 := (R (R (R Z4070 u48 48) u96 96) u112 112)
  have u33 := (R (R Z4085 u48 48) u112 112)
  have u50 := (R (R Z4133 u48 48) u112 112)
  have u114 := (R (R Z4134 u48 48) u112 112)
  have u62 := (R (R (R Z4140 u48 48) u112 112) u126 126)
  have good : Claims4 f s2537262 := ⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33),(R (R Z1795 u67 67) u97 97),Z3875,(R (R (R (R (R u1 Z18 1) u2 2) u5 5) u17 17) u33 33)⟩,⟨(R u69 Z652 69),(R u34 Z2137 34),(R u69 Z652 69),(R u69 Z652 69)⟩,⟨Z1032,Z2700,Z1032,Z1032⟩,⟨(R u82 Z1319 82),Z3451,(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨(R u69 Z276 69),Z1880,Z3955,(R u69 Z276 69)⟩,⟨Z724,(R (R Z2219 u111 111) u123 123),Z724,Z724⟩,⟨(R u18 Z1093 18),(R (R u56 (R Z2881 u55 55) 56) u64 64),(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨Z1381,Z3542,Z1381,Z1381⟩⟩,⟨⟨Z346,(R u98 Z1949 98),Z4060,Z346⟩,⟨Z805,(R u62 Z2335 62),Z805,Z805⟩,⟨(R (R Z1177 u95 95) u119 119),(R u62 Z2971 62),(R (R Z1177 u95 95) u119 119),(R (R Z1177 u95 95) u119 119)⟩,⟨Z1481,Z3635,Z1481,Z1481⟩⟩,⟨⟨(R u12 Z513 12),Z2041,Z4155,(R u12 Z513 12)⟩,⟨(R (R Z964 u67 67) u81 81),(R u59 Z2603 59),(R (R Z964 u67 67) u81 81),(R (R Z964 u67 67) u81 81)⟩,⟨(R (R Z1234 u96 96) u120 120),(R u128 (R u124 Z3114 124) 128),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z1552 u96 96) u126 126),Z3794,(R (R Z1552 u96 96) u126 126),(R (R Z1552 u96 96) u126 126)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R u98 Z1826 98),Z3902,(R u69 (R u65 Z221 65) 69)⟩,⟨Z660,(R u98 Z2154 98),Z660,Z660⟩,⟨Z1051,(R (R Z2724 u55 55) u61 61),Z1051,Z1051⟩,⟨(R u82 Z1328 82),Z3465,(R u82 Z1328 82),(R u82 Z1328 82)⟩⟩,⟨⟨Z310,Z1892,Z3971,Z310⟩,⟨(R (R Z773 u95 95) u111 111),(R u124 Z2257 124),(R (R Z773 u95 95) u111 111),(R (R Z773 u95 95) u111 111)⟩,⟨(R u82 Z1109 82),(R u59 Z2915 59),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3572,(R (R Z1392 u95 95) u123 123),(R (R Z1392 u95 95) u123 123)⟩⟩,⟨⟨Z400,(R (R Z1983 u47 47) u55 55),Z4114,Z400⟩,⟨(R u18 Z891 18),Z2362,(R u18 Z891 18),(R u18 Z891 18)⟩,⟨Z1182,(R u124 Z2995 124),Z1182,Z1182⟩,⟨(R (R Z1497 u95 95) u125 125),Z3682,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨Z557,(R (R Z2062 u112 112) u120 120),Z557,Z557⟩,⟨(R u18 Z974 18),Z2636,(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z1262,(R (R u62 (R Z3199 u61 61) 62) u64 64),Z1262,Z1262⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z3826,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R u98 Z1836 98),Z3912,(R u69 (R u65 Z231 65) 69)⟩,⟨Z707,(R u98 Z2163 98),Z707,Z707⟩,⟨(R u69 Z1059 69),(R (R Z2750 u119 119) u125 125),(R u69 Z1059 69),(R u69 Z1059 69)⟩,⟨(R u59 Z1350 59),Z3495,(R u59 Z1350 59),(R u59 Z1350 59)⟩⟩,⟨⟨(R u69 Z328 69),(R u34 Z1916 34),Z4039,(R u69 Z328 69)⟩,⟨Z777,(R (R Z2300 u47 47) u61 61),Z777,Z777⟩,⟨(R u82 Z1120 82),Z2947,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R u124 Z1424 124),Z3596,(R u124 Z1424 124),(R u124 Z1424 124)⟩⟩,⟨⟨Z405,(R (R Z2008 u111 111) u119 119),Z4121,Z405⟩,⟨(R u82 Z910 82),(R (R Z2379 u112 112) u126 126),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u56 (R u32 Z1191 32) 56),(R u63 (R u59 Z3031 59) 63),(R u56 (R u32 Z1191 32) 56),(R u56 (R u32 Z1191 32) 56)⟩,⟨(R u62 (R u32 Z1504 32) 62),Z3706,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩⟩,⟨⟨Z618,Z2093,Z618,Z618⟩,⟨(R u82 Z998 82),(R (R Z2645 u119 119) u123 123),(R u82 Z998 82),(R u82 Z998 82)⟩,⟨(R (R Z1282 u73 73) u81 81),Z3325,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨(R u98 Z1739 98),Z3832,(R u98 Z1739 98),(R u98 Z1739 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z238 65) 69),(R u98 Z1841 98),Z3949,(R u69 (R u65 Z238 65) 69)⟩,⟨Z719,Z2200,Z719,Z719⟩,⟨(R u69 Z1069 69),(R u62 (R u56 Z2755 56) 62),(R u69 Z1069 69),(R u69 Z1069 69)⟩,⟨(R u59 Z1361 59),Z3521,(R u59 Z1361 59),(R u59 Z1361 59)⟩⟩,⟨⟨Z335,(R u98 Z1942 98),Z4045,Z335⟩,⟨(R u32 (R u12 Z783 12) 32),(R (R Z2325 u111 111) u125 125),(R u32 (R u12 Z783 12) 32),(R u32 (R u12 Z783 12) 32)⟩,⟨(R (R Z1154 u31 31) u55 55),(R (R Z2960 u123 123) u125 125),(R (R Z1154 u31 31) u55 55),(R (R Z1154 u31 31) u55 55)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3617,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z423 1),(R u56 Z2014 56),(R (R Z4135 u48 48) u112 112),(R u1 Z423 1)⟩,⟨Z948,(R (R (R Z2537 u81 81) u97 97) u114 114),Z948,Z948⟩,⟨(R u56 (R u32 Z1202 32) 56),(R u128 (R u124 Z3108 124) 128),(R u56 (R u32 Z1202 32) 56),(R u56 (R u32 Z1202 32) 56)⟩,⟨(R u62 (R u32 Z1516 32) 62),Z3741,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩⟩,⟨⟨Z631,(R (R Z2114 u73 73) u97 97),Z631,Z631⟩,⟨(R u82 Z1008 82),(R u124 Z2681 124),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨(R u18 Z1297 18),Z3337,(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨Z1778,Z3866,Z1778,Z1778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z1796 u67 67) u97 97),Z3879,(R u1 Z100 1)⟩,⟨(R u69 Z653 69),(R u98 Z2145 98),(R u69 Z653 69),(R u69 Z653 69)⟩,⟨Z1038,Z2710,Z1038,Z1038⟩,⟨(R u82 Z1322 82),Z3460,(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z300,Z1881,Z3964,Z300⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z2221 u111 111) u123 123),(R (R Z747 u31 31) u47 47),(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z1095 18),(R (R u56 (R Z2883 u55 55) 56) u64 64),(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R (R Z1389 u95 95) u123 123),Z3543,(R (R Z1389 u95 95) u123 123),(R (R Z1389 u95 95) u123 123)⟩⟩,⟨⟨Z377,Z1955,(R (R Z4105 u48 48) u112 112),Z377⟩,⟨(R (R (R Z826 u76 76) u96 96) u112 112),(R u62 Z2337 62),(R (R (R Z826 u76 76) u96 96) u112 112),(R (R (R Z826 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1179 u95 95) u119 119),(R u62 Z2972 62),(R (R Z1179 u95 95) u119 119),(R (R Z1179 u95 95) u119 119)⟩,⟨Z1490,Z3639,Z1490,Z1490⟩⟩,⟨⟨(R u12 Z517 12),Z2044,(R u12 Z517 12),(R u12 Z517 12)⟩,⟨(R (R Z966 u67 67) u81 81),(R u59 Z2614 59),(R (R Z966 u67 67) u81 81),(R (R Z966 u67 67) u81 81)⟩,⟨Z1235,(R u128 (R u124 Z3115 124) 128),Z1235,Z1235⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z3799,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R u98 Z1827 98),Z3906,(R u69 (R u65 Z225 65) 69)⟩,⟨(R u69 Z664 69),(R u98 Z2157 98),(R u69 Z664 69),(R u69 Z664 69)⟩,⟨(R u69 Z1052 69),(R (R Z2726 u55 55) u61 61),(R u69 Z1052 69),(R u69 Z1052 69)⟩,⟨(R u82 Z1332 82),Z3467,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z317,(R u69 Z1893 69),(R (R Z3972 u48 48) u112 112),Z317⟩,⟨(R (R Z774 u95 95) u111 111),Z2276,(R (R Z774 u95 95) u111 111),(R (R Z774 u95 95) u111 111)⟩,⟨(R u82 Z1113 82),(R u59 Z2916 59),(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3589,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨Z401,(R (R Z1984 u47 47) u55 55),(R (R Z4115 u48 48) u112 112),Z401⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2364,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩,⟨(R u32 Z1184 32),(R (R Z3016 u114 114) u126 126),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R (R Z1499 u95 95) u125 125),Z3684,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R (R (R Z559 u67 67) u73 73) u76 76),(R (R Z2063 u112 112) u120 120),(R (R (R Z559 u67 67) u73 73) u76 76),(R (R (R Z559 u67 67) u73 73) u76 76)⟩,⟨(R u18 Z981 18),(R (R Z2641 u119 119) u123 123),(R u18 Z981 18),(R u18 Z981 18)⟩,⟨Z1265,(R (R u62 (R Z3200 u61 61) 62) u64 64),Z1265,Z1265⟩,⟨(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z3827,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R u98 Z1837 98),Z3940,(R u69 (R u65 Z232 65) 69)⟩,⟨Z713,Z2170,Z713,Z713⟩,⟨(R u69 Z1063 69),(R Z2751 u125 125),(R u69 Z1063 69),(R u69 Z1063 69)⟩,⟨(R u59 Z1351 59),Z3496,(R u59 Z1351 59),(R u59 Z1351 59)⟩⟩,⟨⟨(R u69 Z329 69),(R u98 Z1932 98),Z4040,(R u69 Z329 69)⟩,⟨(R u12 Z778 12),(R (R Z2302 u47 47) u61 61),(R u12 Z778 12),(R u12 Z778 12)⟩,⟨Z1129,Z2948,Z1129,Z1129⟩,⟨(R u124 Z1429 124),Z3613,(R u124 Z1429 124),(R u124 Z1429 124)⟩⟩,⟨⟨(R u1 Z417 1),(R (R Z2009 u111 111) u119 119),(R (R Z4124 u48 48) u112 112),(R u1 Z417 1)⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R Z2381 u112 112) u126 126),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩,⟨(R u56 Z1192 56),(R u63 (R u59 Z3035 59) 63),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨(R u62 Z1510 62),Z3733,(R u62 Z1510 62),(R u62 Z1510 62)⟩⟩,⟨⟨Z621,Z2096,Z621,Z621⟩,⟨(R u82 Z999 82),(R (R Z2646 u119 119) u123 123),(R u82 Z999 82),(R u82 Z999 82)⟩,⟨(R (R Z1286 u73 73) u81 81),Z3327,(R (R Z1286 u73 73) u81 81),(R (R Z1286 u73 73) u81 81)⟩,⟨(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z3848,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z239 65) 69),Z1850,Z3950,(R u69 (R u65 Z239 65) 69)⟩,⟨Z721,Z2205,Z721,Z721⟩,⟨(R Z1071 u81 81),(R (R (R Z2801 u114 114) u120 120) u126 126),(R Z1071 u81 81),(R Z1071 u81 81)⟩,⟨(R Z1362 u31 31),Z3536,(R Z1362 u31 31),(R Z1362 u31 31)⟩⟩,⟨⟨(R u69 Z340 69),(R u98 Z1943 98),Z4055,(R u69 Z340 69)⟩,⟨(R u32 Z785 32),(R (R Z2326 u111 111) u125 125),(R u32 Z785 32),(R u32 Z785 32)⟩,⟨Z1156,(R (R Z2961 u123 123) u125 125),Z1156,Z1156⟩,⟨(R (R Z1470 u31 31) u61 61),Z3618,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨(R u1 Z426 1),(R u56 Z2017 56),(R (R Z4136 u48 48) u112 112),(R u1 Z426 1)⟩,⟨Z950,(R (R (R Z2538 u81 81) u97 97) u114 114),Z950,Z950⟩,⟨Z1211,(R u128 (R u124 Z3109 124) 128),Z1211,Z1211⟩,⟨Z1532,Z3745,Z1532,Z1532⟩⟩,⟨⟨Z634,(R (R Z2115 u73 73) u97 97),Z634,Z634⟩,⟨(R u82 Z1009 82),(R u124 Z2682 124),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u18 Z1299 18),Z3339,(R u18 Z1299 18),(R u18 Z1299 18)⟩,⟨Z1780,Z3868,Z1780,Z1780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z1799,Z3881,(R u1 Z102 1)⟩,⟨(R u69 Z658 69),(R u98 Z2148 98),(R u69 Z658 69),(R u69 Z658 69)⟩,⟨(R (R Z1046 u5 5) u17 17),(R (R Z2721 u55 55) u61 61),(R (R Z1046 u5 5) u17 17),(R (R Z1046 u5 5) u17 17)⟩,⟨(R u82 Z1323 82),Z3462,(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z308,(R u69 Z1882 69),Z3969,Z308⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z2222 u111 111) u123 123),(R (R Z748 u31 31) u47 47),(R (R Z748 u31 31) u47 47)⟩,⟨(R u82 Z1103 82),(R (R u56 (R Z2884 u55 55) 56) u64 64),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R (R Z1390 u95 95) u123 123),Z3553,(R (R Z1390 u95 95) u123 123),(R (R Z1390 u95 95) u123 123)⟩⟩,⟨⟨Z396,Z1958,Z4108,Z396⟩,⟨(R (R (R Z828 u76 76) u96 96) u112 112),(R u62 Z2339 62),(R (R (R Z828 u76 76) u96 96) u112 112),(R (R (R Z828 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1180 u95 95) u119 119),(R (R Z2989 u50 50) u60 60),(R (R Z1180 u95 95) u119 119),(R (R Z1180 u95 95) u119 119)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3641,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z518 12),(R (R Z2058 u112 112) u120 120),(R u12 Z518 12),(R u12 Z518 12)⟩,⟨(R (R Z967 u67 67) u81 81),Z2623,(R (R Z967 u67 67) u81 81),(R (R Z967 u67 67) u81 81)⟩,⟨(R Z1259 u17 17),(R u124 Z3117 124),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z3800,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R u98 Z1828 98),Z3908,(R u69 (R u65 Z226 65) 69)⟩,⟨Z694,(R u98 Z2160 98),Z694,Z694⟩,⟨Z1053,(R (R Z2747 u119 119) u125 125),Z1053,Z1053⟩,⟨Z1341,Z3488,Z1341,Z1341⟩⟩,⟨⟨Z318,(R u69 Z1894 69),Z3975,Z318⟩,⟨(R (R Z775 u95 95) u111 111),(R (R Z2297 u47 47) u61 61),(R (R Z775 u95 95) u111 111),(R (R Z775 u95 95) u111 111)⟩,⟨(R u82 Z1115 82),(R u59 Z2928 59),(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1394,Z3591,Z1394,Z1394⟩⟩,⟨⟨Z402,(R (R Z2005 u111 111) u119 119),Z4118,Z402⟩,⟨(R u82 Z906 82),(R (R Z2376 u112 112) u126 126),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u32 Z1187 32),(R u63 (R u59 Z3029 59) 63),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z1500,Z3686,Z1500,Z1500⟩⟩,⟨⟨(R (R (R Z560 u67 67) u73 73) u76 76),Z2064,(R (R (R Z560 u67 67) u73 73) u76 76),(R (R (R Z560 u67 67) u73 73) u76 76)⟩,⟨(R u18 Z985 18),(R (R Z2642 u119 119) u123 123),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨Z1268,(R (R u62 (R Z3201 u61 61) 62) u64 64),Z1268,Z1268⟩,⟨(R u98 Z1735 98),Z3829,(R u98 Z1735 98),(R u98 Z1735 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R u98 Z1838 98),Z3944,(R u69 (R u65 Z233 65) 69)⟩,⟨Z717,(R u59 Z2186 59),Z717,Z717⟩,⟨Z1064,(R (R Z2752 u119 119) u125 125),Z1064,Z1064⟩,⟨(R u59 Z1356 59),Z3505,(R u59 Z1356 59),(R u59 Z1356 59)⟩⟩,⟨⟨(R u69 Z330 69),(R u98 Z1936 98),(R (R Z4041 u48 48) u112 112),(R u69 Z330 69)⟩,⟨(R u32 Z780 32),(R (R Z2323 u111 111) u125 125),(R u32 Z780 32),(R u32 Z780 32)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2958,(R (R Z1151 u31 31) u55 55),(R (R Z1151 u31 31) u55 55)⟩,⟨(R (R Z1441 u76 76) u96 96),Z3614,(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z2010 u111 111) u119 119),Z4127,(R u1 Z420 1)⟩,⟨Z917,Z2488,Z917,Z917⟩,⟨(R u56 (R u32 Z1197 32) 56),(R u63 (R u59 Z3036 59) 63),(R u56 (R u32 Z1197 32) 56),(R u56 (R u32 Z1197 32) 56)⟩,⟨(R u62 (R u32 Z1513 32) 62),Z3735,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩⟩,⟨⟨Z622,Z2102,Z622,Z622⟩,⟨(R u82 Z1000 82),Z2647,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1288,Z3328,Z1288,Z1288⟩,⟨Z1746,Z3849,Z1746,Z1746⟩⟩⟩,⟨⟨⟨(R u69 Z244 69),Z1852,Z3951,(R u69 Z244 69)⟩,⟨Z722,Z2211,Z722,Z722⟩,⟨(R u18 Z1077 18),(R (R (R Z2805 u114 114) u120 120) u126 126),(R u18 Z1077 18),(R u18 Z1077 18)⟩,⟨Z1370,Z3538,Z1370,Z1370⟩⟩,⟨⟨(R u69 Z341 69),(R u98 Z1944 98),(R (R Z4056 u48 48) u112 112),(R u69 Z341 69)⟩,⟨(R u32 (R u12 Z789 12) 32),(R (R Z2328 u111 111) u125 125),(R u32 (R u12 Z789 12) 32),(R u32 (R u12 Z789 12) 32)⟩,⟨Z1167,(R (R Z2964 u123 123) u125 125),Z1167,Z1167⟩,⟨(R (R Z1471 u31 31) u61 61),Z3619,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u56 Z2021 56),(R (R Z4138 u48 48) u112 112),(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨Z952,(R (R (R Z2539 u81 81) u97 97) u114 114),Z952,Z952⟩,⟨Z1214,(R u128 (R u124 Z3110 124) 128),Z1214,Z1214⟩,⟨Z1534,Z3756,Z1534,Z1534⟩⟩,⟨⟨(R u69 Z646 69),(R (R Z2116 u73 73) u97 97),(R u69 Z646 69),(R u69 Z646 69)⟩,⟨(R u82 Z1012 82),(R u124 Z2693 124),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u18 Z1303 18),Z3341,(R u18 Z1303 18),(R u18 Z1303 18)⟩,⟨Z1789,Z3873,Z1789,Z1789⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),(R u34 Z1811 34),Z3897,(R (R (R Z191 u66 66) u67 67) u76 76)⟩,⟨(R u69 Z659 69),(R u98 Z2151 98),(R u69 Z659 69),(R u69 Z659 69)⟩,⟨(R (R Z1048 u5 5) u17 17),(R (R Z2722 u55 55) u61 61),(R (R Z1048 u5 5) u17 17),(R (R Z1048 u5 5) u17 17)⟩,⟨(R u82 Z1325 82),Z3464,(R u82 Z1325 82),(R u82 Z1325 82)⟩⟩,⟨⟨Z309,(R u69 Z1888 69),Z3970,Z309⟩,⟨(R (R Z749 u31 31) u47 47),(R u124 Z2252 124),(R (R Z749 u31 31) u47 47),(R (R Z749 u31 31) u47 47)⟩,⟨(R u82 Z1107 82),Z2912,(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R Z1391 u123 123),Z3560,(R Z1391 u123 123),(R Z1391 u123 123)⟩⟩,⟨⟨Z399,(R (R Z1982 u47 47) u55 55),Z4111,Z399⟩,⟨(R (R (R Z829 u76 76) u96 96) u112 112),(R Z2351 u48 48),(R (R (R Z829 u76 76) u96 96) u112 112),(R (R (R Z829 u76 76) u96 96) u112 112)⟩,⟨(R (R Z1181 u95 95) u119 119),(R u124 Z2994 124),(R (R Z1181 u95 95) u119 119),(R (R Z1181 u95 95) u119 119)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3680,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R u12 Z519 12),(R (R Z2061 u112 112) u120 120),(R u12 Z519 12),(R u12 Z519 12)⟩,⟨(R u18 Z972 18),Z2624,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨(R Z1260 u17 17),(R u124 (R Z3121 u123 123) 124),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z3801,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R u98 Z1829 98),(R (R Z3909 u48 48) u112 112),(R u69 (R u65 Z227 65) 69)⟩,⟨Z695,(R u98 Z2161 98),Z695,Z695⟩,⟨(R u69 Z1057 69),(R (R Z2748 u119 119) u125 125),(R u69 Z1057 69),(R u69 Z1057 69)⟩,⟨(R u59 Z1345 59),Z3491,(R u59 Z1345 59),(R u59 Z1345 59)⟩⟩,⟨⟨Z320,(R u69 Z1898 69),(R (R Z4025 u48 48) u112 112),Z320⟩,⟨(R (R Z776 u95 95) u111 111),(R (R Z2299 u47 47) u61 61),(R (R Z776 u95 95) u111 111),(R (R Z776 u95 95) u111 111)⟩,⟨(R u82 Z1119 82),Z2946,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨(R u32 (R u12 Z1400 12) 32),Z3595,(R u32 (R u12 Z1400 12) 32),(R u32 (R u12 Z1400 12) 32)⟩⟩,⟨⟨Z403,(R Z2006 u111 111),Z4119,Z403⟩,⟨(R u82 Z907 82),(R (R Z2378 u112 112) u126 126),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨(R u32 Z1190 32),(R u63 (R u59 Z3030 59) 63),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u32 Z1503 32),Z3688,(R u32 Z1503 32),(R u32 Z1503 32)⟩⟩,⟨⟨(R (R (R Z562 u67 67) u73 73) u76 76),(R Z2088 u33 33),(R (R (R Z562 u67 67) u73 73) u76 76),(R (R (R Z562 u67 67) u73 73) u76 76)⟩,⟨(R u82 Z997 82),(R Z2644 u123 123),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1274,Z3317,Z1274,Z1274⟩,⟨(R u98 Z1736 98),Z3830,(R u98 Z1736 98),(R u98 Z1736 98)⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z237 65) 69),(R u98 Z1839 98),Z3945,(R u69 (R u65 Z237 65) 69)⟩,⟨Z718,Z2198,Z718,Z718⟩,⟨(R u69 Z1065 69),Z2753,(R u69 Z1065 69),(R u69 Z1065 69)⟩,⟨(R u59 Z1357 59),Z3517,(R u59 Z1357 59),(R u59 Z1357 59)⟩⟩,⟨⟨Z334,(R u98 Z1937 98),Z4044,Z334⟩,⟨(R u12 Z782 12),(R Z2324 u111 111),(R u12 Z782 12),(R u12 Z782 12)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2959 u123 123) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨Z1447,Z3615,Z1447,Z1447⟩⟩,⟨⟨(R u1 Z421 1),Z2011,Z4128,(R u1 Z421 1)⟩,⟨(R Z941 u17 17),Z2525,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R u56 (R u32 Z1200 32) 56),(R u63 (R u59 Z3037 59) 63),(R u56 (R u32 Z1200 32) 56),(R u56 (R u32 Z1200 32) 56)⟩,⟨(R u62 (R u32 Z1515 32) 62),Z3739,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩⟩,⟨⟨Z628,(R (R Z2112 u73 73) u97 97),Z628,Z628⟩,⟨(R u82 Z1007 82),(R (R Z2671 u50 50) u60 60),(R u82 Z1007 82),(R u82 Z1007 82)⟩,⟨(R u18 Z1290 18),Z3335,(R u18 Z1290 18),(R u18 Z1290 18)⟩,⟨Z1777,Z3854,Z1777,Z1777⟩⟩⟩,⟨⟨⟨(R u69 Z275 69),Z1866,(R (R Z3952 u48 48) u112 112),(R u69 Z275 69)⟩,⟨Z723,(R (R Z2217 u111 111) u123 123),Z723,Z723⟩,⟨(R u18 Z1081 18),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z1375,Z3540,Z1375,Z1375⟩⟩,⟨⟨(R u69 Z342 69),(R u98 Z1948 98),Z4059,(R u69 Z342 69)⟩,⟨(R u32 (R u12 Z794 12) 32),Z2329,(R u32 (R u12 Z794 12) 32),(R u32 (R u12 Z794 12) 32)⟩,⟨(R Z1176 u95 95),Z2965,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z1479,Z3633,Z1479,Z1479⟩⟩,⟨⟨Z512,(R u56 Z2030 56),Z4153,Z512⟩,⟨Z961,Z2594,Z961,Z961⟩,⟨(R (R Z1230 u96 96) u120 120),(R u124 Z3113 124),(R (R Z1230 u96 96) u120 120),(R (R Z1230 u96 96) u120 120)⟩,⟨(R (R Z1548 u96 96) u126 126),Z3763,(R (R Z1548 u96 96) u126 126),(R (R Z1548 u96 96) u126 126)⟩⟩,⟨⟨Z647,(R u34 Z2134 34),Z647,Z647⟩,⟨Z1023,(R (R Z2696 u114 114) u120 120),Z1023,Z1023⟩,⟨(R u82 Z1316 82),Z3395,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R (R Z1794 u67 67) u97 97),Z3874,(R (R Z1794 u67 67) u97 97),(R (R Z1794 u67 67) u97 97)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2537262 ok2537262)
