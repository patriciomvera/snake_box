import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s2573325 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 126454307012636) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 10773348927599370633250) (lf 598083) (lf 130307900154029)) (node (node (lf 87420906365067) (lf 119858981978166) (lf 87420906365067) (lf 87420906365067)) (lf 15906218155) (lf 114362766901390) (lf 9150688575524852891828)) (node (node (lf 10671562903) (lf 16643981413) (lf 10671562903) (lf 10671562903)) (lf 8929043885775664726162) (lf 1843353) (lf 3244331)) (node (lf 8117288054694580748428) (lf 12685107355) (lf 123709823778976) (lf 3539315))) (node (node (node (lf 10134610055) (lf 15369224222) (lf 10134610055) (lf 10134610055)) (lf 56628540137479) (lf 15503777927) (lf 7584194665)) (node (node (lf 97316511015053) (lf 126456320278586) (lf 97316511015053) (lf 97316511015053)) (lf 11879702695) (lf 16174948497) (lf 1711436585662906428)) (node (node (lf 101715094462613) (lf 136355683172466) (lf 101715094462613) (lf 101715094462613)) (lf 9002857885867424759956) (lf 1558295504352788506) (lf 3440955)) (node (lf 1318945) (lf 68723839311901) (lf 7047274595) (lf 3506557))) (node (node (node (lf 900812294652502150) (lf 1335363) (lf 900812294652502150) (lf 900812294652502150)) (lf 11879653543) (lf 58829979607051) (lf 1990771)) (node (node (lf 3422773267) (lf 138551351017536) (lf 3422773267) (lf 3422773267)) (lf 91882494582086001678942224) (lf 133605361361107) (lf 3293443)) (node (lf 50029859659787) (lf 35737953558569) (lf 68725718605853) (lf 3342667)) (node (lf 53330676293661) (lf 139100905906333) (lf 108807456308923179341512744) (lf 128652524994576))) (node (node (node (lf 13624500363) (lf 100067235512366) (lf 13624500363) (lf 13624500363)) (lf 129205167038635) (lf 7315529805) (lf 66528306159669)) (node (node (lf 86321931657363) (lf 138553095848026) (lf 86321931657363) (lf 86321931657363)) (lf 32439284441139) (lf 16443416787) (lf 3490073)) (node (lf 6862900449933387776138) (lf 106115288604825) (lf 123709890928797) (lf 3309923)) (node (lf 123708011454621) (lf 864793395251757214) (lf 7181262891) (lf 126454038577176)))) (node (node (node (node (lf 1204363) (lf 136349911810076) (lf 1204363) (lf 1204363)) (lf 1417385) (lf 1745097) (lf 139104127393965)) (node (node (lf 10671497359) (lf 126456051843126) (lf 10671497359) (lf 10671497359)) (lf 15906349229) (lf 1712209) (lf 206716307144808)) (node (node (lf 12282159251) (lf 128658296356966) (lf 12282159251) (lf 12282159251)) (lf 3825639475) (lf 16711950549) (lf 3457327)) (node (lf 8117414157133615890572) (lf 12550758555) (lf 1053968771944571042) (lf 3375481))) (node (node (node (lf 13355901063) (lf 133051511095326) (lf 13355901063) (lf 13355901063)) (lf 127005338427527) (lf 7047028745) (lf 7584161841)) (node (node (lf 114910844559497) (lf 136351925076026) (lf 114910844559497) (lf 114910844559497)) (lf 11745452175) (lf 132506252353737) (lf 139104664395965)) (node (lf 101715094446217) (lf 30239992635415) (lf 120960977617098) (lf 3350935)) (node (lf 53328528793629) (lf 139101174472891) (lf 128108608643271) (lf 85771570872336))) (node (node (node (lf 2885804043) (lf 15435874339) (lf 2885804043) (lf 2885804043)) (lf 11879653513) (lf 13758980235) (lf 1666395641519685682)) (node (node (lf 12013707411) (lf 15704342595) (lf 12013707411) (lf 12013707411)) (lf 132504104607919) (lf 14698569875) (lf 3482023)) (node (lf 85232590957988797898440714) (lf 66524279136281) (lf 53332555702301) (lf 3391835)) (node (lf 53330676293649) (lf 9298023808194401632412) (lf 136904835915977) (lf 138548129792016))) (node (node (node (lf 112710479093899) (lf 119858445107246) (lf 112710479093899) (lf 112710479093899)) (lf 129205167022219) (lf 13758980237) (lf 112434676557187076642734132)) (node (node (lf 117110136348821) (lf 131956428636256) (lf 117110136348821) (lf 117110136348821)) (lf 63225610002451) (lf 16443482325) (lf 3359007)) (node (lf 8043618172539877081226) (lf 9150449853405433594024) (lf 139103053717661) (lf 3178861)) (node (lf 123708011454609) (lf 1441187618913452064) (lf 129758144512202) (lf 136349643374616)))) (node (node (node (node (lf 1006706695) (lf 95668115193886) (lf 1006706695) (lf 1006706695)) (lf 1876141) (lf 1876181) (lf 925803)) (node (node (lf 10671480967) (lf 136351656640566) (lf 10671480967) (lf 10671480967)) (lf 3288719399) (lf 15101206733) (lf 16712114409)) (node (node (lf 6715326495144419672198) (lf 138553901154406) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 7852236853) (lf 15101141145) (lf 3309875)) (node (lf 1288047087694594062) (lf 35738222026797) (lf 860261) (lf 3506553))) (node (node (node (lf 40134926016521) (lf 11678277678) (lf 40134926016521) (lf 40134926016521)) (lf 8486322021408760414342) (lf 15638012103) (lf 132507057660081)) (node (node (lf 7674638256168252850312) (lf 123158187999296) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 35737416622125) (lf 8855446076609772716176) (lf 139104597278908)) (node (lf 6789122479188201341064) (lf 1396146124410372118) (lf 120410617757850) (lf 3506497)) (node (lf 35736342749201) (lf 139100906021037) (lf 127558852821158) (lf 100065222246416))) (node (node (node (lf 9597722763) (lf 16107044899) (lf 9597722763) (lf 9597722763)) (lf 8560118009301034123400) (lf 15772377291) (lf 134156727894226)) (node (node (lf 14161207443) (lf 16912449603) (lf 14161207443) (lf 14161207443)) (lf 132503030833297) (lf 1744981) (lf 3244303)) (node (lf 102814874558611) (lf 66524816023593) (lf 139103322218715) (lf 3318163)) (node (lf 88521357598865) (lf 1581231) (lf 132506789159081) (lf 95667712540696))) (node (node (node (lf 918828891648401546) (lf 128654538260526) (lf 918828891648401546) (lf 918828891648401546)) (lf 3288703019) (lf 15906611405) (lf 139104664576213)) (node (node (lf 17044108140563) (lf 15435874405) (lf 17044108140563) (lf 17044108140563)) (lf 133602945179827) (lf 1728663) (lf 3490079)) (node (lf 85837127663781805736280084) (lf 1531963) (lf 9298167940976408625308) (lf 3162479)) (node (lf 417827) (lf 12953559217) (lf 129207784521898) (lf 95667980976156)))) (node (node (node (node (lf 9597689991) (lf 10603749406) (lf 9597689991) (lf 9597689991)) (lf 30239724216359) (lf 15503794375) (lf 876591)) (node (node (lf 44533509398543) (lf 119859250413626) (lf 44533509398543) (lf 44533509398543)) (lf 3154436111) (lf 16174948553) (lf 136905574121656)) (node (node (lf 10330428896601853558792) (lf 138554169589866) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 12685090997) (lf 1794139) (lf 3506487)) (node (lf 10805829775) (lf 68723570860077) (lf 1908965) (lf 3375485))) (node (node (node (lf 92919001391241) (lf 12483584058) (lf 92919001391241) (lf 92919001391241)) (lf 3825606697) (lf 1908937) (lf 1085497268139327664)) (node (node (lf 1812111379) (lf 128655746220096) (lf 1812111379) (lf 1812111379)) (lf 62125695688721) (lf 12470512450370236071954) (lf 3162371)) (node (lf 50031738724379) (lf 828762948696850582) (lf 68725987057755) (lf 3260741)) (node (lf 35736342732825) (lf 106115557073053) (lf 66528037642343) (lf 119856431841296))) (node (node (node (lf 11476787339) (lf 16643981347) (lf 11476787339) (lf 11476787339)) (lf 90068884478223274941366282) (lf 1053962173263995018) (lf 133605831098546)) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 132504104607889) (lf 6241820693) (lf 3277077)) (node (lf 120409073885339) (lf 136902151184567) (lf 139103053766861) (lf 3490145)) (node (lf 106113677893785) (lf 1532063) (lf 1925227) (lf 10201096216))) (node (node (node (lf 25840603766799) (lf 138550143057966) (lf 25840603766799) (lf 25840603766799)) (lf 7315365933) (lf 14027415695) (lf 139104933028021)) (node (node (lf 30238650327047) (lf 16107044965) (lf 30238650327047) (lf 30238650327047)) (lf 133602945163411) (lf 2040021) (lf 3227941)) (node (lf 103914386186381) (lf 1414163272302936090) (lf 1585320401323032608) (lf 3359091)) (node (lf 1466531) (lf 869298094524989600) (lf 132507057873101) (lf 10469531676))))) (node (node (node (node (node (lf 1138823) (lf 128653330300956) (lf 1138823) (lf 1138823)) (lf 1384611) (lf 630857) (lf 139104396091597)) (node (node (lf 9731956875) (lf 123157516910646) (lf 9731956875) (lf 9731956875)) (lf 12685025453) (lf 13960298638) (lf 9298262528114529304756)) (node (node (lf 10268893319) (lf 16644874360) (lf 10268893319) (lf 10268893319)) (lf 8929061900174174208146) (lf 2040009) (lf 3309867)) (node (lf 8117414157133615939732) (lf 103916399648939) (lf 1859683) (lf 3309941))) (node (node (node (lf 11208351879) (lf 126454441230366) (lf 11208351879) (lf 11208351879)) (lf 127005338443943) (lf 15503777927) (lf 7584194641)) (node (node (lf 97316511015049) (lf 128655343566906) (lf 97316511015049) (lf 97316511015049)) (lf 97318524477583) (lf 132506252353741) (lf 1711436585126035516)) (node (node (lf 10268893333) (lf 138554706460786) (lf 10268893333) (lf 10268893333)) (lf 1499191) (lf 121510733439179) (lf 3506491)) (node (lf 18144022470681) (lf 95509714816837451367415836) (lf 57731273482279) (lf 3539325))) (node (node (node (lf 1138699) (lf 14631067738) (lf 1138699) (lf 1138699)) (lf 11342766217) (lf 12175328511995280900106) (lf 64329148424243)) (node (node (lf 5570453523) (lf 14630469699) (lf 5570453523) (lf 5570453523)) (lf 132503030849709) (lf 120410819158163) (lf 3326211)) (node (lf 50031738740763) (lf 35737953558553) (lf 68725987057749) (lf 3162451)) (node (lf 35736342700049) (lf 7084401006900703232156) (lf 136905372803303) (lf 131951059927056))) (node (node (node (lf 7453250302387237781643) (lf 102266258800686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 129204227498123) (lf 14027432139) (lf 68727597867061)) (node (node (lf 117108257235091) (lf 15369764960) (lf 117108257235091) (lf 117108257235091)) (lf 63225610018867) (lf 1810645) (lf 3522841)) (node (lf 8043618172539944263826) (lf 136902151184553) (lf 139103322218701) (lf 3178857)) (node (lf 106113677861009) (lf 1581121) (lf 130307900334283) (lf 128653061865496)))) (node (node (node (node (lf 1335435) (lf 138548935098396) (lf 1335435) (lf 1335435)) (lf 1482921) (lf 1876169) (lf 8855504637150434525356)) (node (node (lf 11745239183) (lf 128655075131446) (lf 11745239183) (lf 11745239183)) (lf 15906218125) (lf 53331750395921) (lf 1693419988130267192)) (node (node (lf 10671546503) (lf 131956831289446) (lf 10671546503) (lf 10671546503)) (lf 4094074931) (lf 15101239449) (lf 3211569)) (node (lf 1302559) (lf 846779546229620890) (lf 1089997568963535010) (lf 3408249))) (node (node (node (lf 13356032135) (lf 136350046027806) (lf 13356032135) (lf 13356032135)) (lf 127005875298439) (lf 12101532530700077023240) (lf 7583965233)) (node (node (lf 6493974569610265067656) (lf 138550948364346) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 11745419407) (lf 123709085524113) (lf 139104127525053)) (node (lf 10268876937) (lf 1396146674501828646) (lf 990912328639266970) (lf 3375425)) (node (lf 18144022437905) (lf 103916399665309) (lf 128108608643239) (lf 86871082516496))) (node (node (node (lf 5033287691) (lf 15436374118) (lf 5033287691) (lf 5033287691)) (lf 15637815465) (lf 129207314784459) (lf 1666395090623021106)) (node (node (lf 14161191059) (lf 16107044931) (lf 14161191059) (lf 14161191059)) (lf 132503030849681) (lf 16309182611) (lf 3514795)) (node (lf 87421711769747) (lf 35737953542169) (lf 68725987057693) (lf 3440987)) (node (lf 88521357631641) (lf 9298010295745849426076) (lf 136904835915945) (lf 85772107743256))) (node (node (node (lf 95118293082253) (lf 123156980039726) (lf 95118293082253) (lf 95118293082253)) (lf 6862972516324592599178) (lf 14832771277) (lf 139104933028083)) (node (node (lf 954862087250813074) (lf 133055940280416) (lf 954862087250813074) (lf 954862087250813074)) (lf 92484965266054652776169490) (lf 14832803989) (lf 3408159)) (node (lf 1286173) (lf 9150449853405433594008) (lf 139103053652125) (lf 3244397)) (node (lf 8265006124671624741008) (lf 1441187618913386528) (lf 129758144512170) (lf 138548666662936)))) (node (node (node (node (lf 2617319431) (lf 100066161770526) (lf 2617319431) (lf 2617319431)) (lf 1876149) (lf 125358554317000) (lf 925799)) (node (node (lf 11745222791) (lf 138550679928886) (lf 11745222791) (lf 11745222791)) (lf 3288719375) (lf 16174948557) (lf 136905641238713)) (node (node (lf 1253401) (lf 131957099724906) (lf 1253401) (lf 1253401)) (lf 12416622771) (lf 16711950489) (lf 3359031)) (node (lf 1288047087694561294) (lf 35738222026781) (lf 893029) (lf 3539321))) (node (node (node (lf 40134926082057) (lf 12214255651) (lf 40134926082057) (lf 40134926082057)) (lf 1384489) (lf 13490512009) (lf 132506789224625)) (node (node (lf 7674638256168252833928) (lf 12885729344) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 35737416622121) (lf 1728595) (lf 139104060407996)) (node (lf 1269787) (lf 12282388647) (lf 1810525) (lf 3522881)) (node (lf 53328528793617) (lf 139100906021021) (lf 127558852591782) (lf 102264245534736))) (node (node (node (lf 10403029131) (lf 16107462768) (lf 10403029131) (lf 10403029131)) (lf 1400875) (lf 14698504331) (lf 134156727894194)) (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 106114751733905) (lf 6241820755) (lf 3457297)) (node (lf 120407060603027) (lf 66524816023577) (lf 123709890977949) (lf 3375457)) (node (lf 123705863954585) (lf 1581215) (lf 8855486620552901755048) (lf 100065759117336))) (node (node (node (lf 1171471) (lf 131953073193006) (lf 1171471) (lf 1171471)) (lf 3020251149) (lf 14832738445) (lf 139104664576181)) (node (node (lf 17044108140551) (lf 15436914790) (lf 17044108140551) (lf 17044108140551)) (lf 133603213615283) (lf 1630359) (lf 3522847)) (node (lf 85837127663781805736280076) (lf 33539064487979) (lf 1843297) (lf 3244399)) (node (lf 811043) (lf 12953526449) (lf 1941613) (lf 100066027552796)))) (node (node (node (node (lf 10134560903) (lf 119857371365406) (lf 10134560903) (lf 10134560903)) (lf 56628540153895) (lf 15503794375) (lf 843823)) (node (node (lf 44531361882121) (lf 123157785346106) (lf 44531361882121) (lf 44531361882121)) (lf 11142049619144025096206) (lf 14027399313) (lf 2072701)) (node (node (lf 10330428900450345598984) (lf 133057014022256) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 16443187381) (lf 1558296054712647754) (lf 3522871)) (node (lf 10671579279) (lf 68723570860061) (lf 1941733) (lf 3391869))) (node (node (node (lf 110511187435657) (lf 12885426211) (lf 110511187435657) (lf 110511187435657)) (lf 7046832169) (lf 1646729) (lf 132506990543024)) (node (node (lf 3422724115) (lf 131954281152576) (lf 3422724115) (lf 3422724115)) (lf 35737416605713) (lf 14698586323) (lf 3187075)) (node (lf 32437673615379) (lf 1515577) (lf 53332555816989) (lf 3293509)) (node (lf 53328528777241) (lf 139101174472877) (lf 66527500755017) (lf 123154966773776))) (node (node (node (lf 13624270987) (lf 16644333688) (lf 13624270987) (lf 13624270987)) (lf 90068884532266470469812234) (lf 1679437) (lf 2007157)) (node (node (lf 1220629) (lf 131956025983066) (lf 1220629) (lf 1220629)) (lf 7084346957107568115856) (lf 7852433429) (lf 3326229)) (node (lf 120407194820755) (lf 136901614297257) (lf 121510733389981) (lf 3514795)) (node (lf 123705863938201) (lf 1499311) (lf 7315742795) (lf 119856968712216))) (node (node (node (lf 25840603750411) (lf 102266795671606) (lf 25840603750411) (lf 25840603750411)) (lf 7315234829) (lf 14027382927) (lf 139104664330421)) (node (node (lf 87421443301523) (lf 16108003440) (lf 87421443301523) (lf 87421443301523)) (lf 133603213598867) (lf 1745049) (lf 3260709)) (node (lf 103914386137229) (lf 1414162721943142426) (lf 193520556703776) (lf 3391859)) (node (lf 1859747) (lf 614467) (lf 132507057873069) (lf 119857237147676))))) (node (node (node (node (node (lf 1204359) (lf 131951865233436) (lf 1204359) (lf 1204359)) (lf 1417379) (lf 11953940565911115726914) (lf 139104396091565)) (node (node (lf 87420906365063) (lf 12214640694) (lf 87420906365063) (lf 87420906365063)) (lf 15906250925) (lf 13960265870) (lf 9298276040562678857908)) (node (node (lf 12282175639) (lf 16912449637) (lf 12282175639) (lf 12282175639)) (lf 8929061901273685835922) (lf 1646745) (lf 3326251)) (node (lf 8117414157133615939724) (lf 12550824107) (lf 106993846205060452603936802) (lf 3342709))) (node (node (node (lf 13355835527) (lf 128653464518686) (lf 13355835527) (lf 13355835527)) (lf 127005875314855) (lf 7047094345) (lf 7584194609)) (node (node (lf 97317584773263) (lf 131953878499386) (lf 97317584773263) (lf 97317584773263)) (lf 11879702671) (lf 123709085556881) (lf 139104664527069)) (node (node (lf 101715094462601) (lf 138555109113976) (lf 101715094462601) (lf 101715094462601)) (lf 31339772796967) (lf 121510733373595) (lf 3522875)) (node (lf 18144022470673) (lf 106115557187757) (lf 7047274535) (lf 3383707))) (node (node (node (lf 2885787659) (lf 15033720928) (lf 2885787659) (lf 2885787659)) (lf 15637749927) (lf 14698520779) (lf 1666395641519816786)) (node (node (lf 10134659219) (lf 15033172035) (lf 10134659219) (lf 10134659219)) (lf 132503030849705) (lf 133604958691475) (lf 3350935)) (node (lf 50031738707987) (lf 66524816023607) (lf 53332555767837) (lf 3342675)) (node (lf 53328528744465) (lf 9298023808194401697964) (lf 132506789404873) (lf 133050571571216))) (node (node (node (lf 42333143965709) (lf 105564793733166) (lf 42333143965709) (lf 42333143965709)) (lf 129205167055019) (lf 14832738507) (lf 112434528969722038816768052)) (node (node (lf 99516339658901) (lf 126458870415456) (lf 99516339658901) (lf 99516339658901)) (lf 32439284424723) (lf 2007253) (lf 3244315)) (node (lf 8043618172539944263818) (lf 136902151184537) (lf 123709890863261) (lf 3211625)) (node (lf 123705863905425) (lf 35738222010417) (lf 130307900334251) (lf 131951596797976)))) (node (node (node (node (lf 1335443) (lf 10603487262) (lf 1335443) (lf 1335443)) (lf 1876137) (lf 1745101) (lf 9298226494919463764140)) (node (node (lf 10671480971) (lf 131953610063926) (lf 10671480971) (lf 10671480971)) (lf 1433647) (lf 53331750363153) (lf 206716307144760)) (node (node (lf 12282224791) (lf 133056342933606) (lf 12282224791) (lf 12282224791)) (lf 7852171315) (lf 16711852185) (lf 3162419)) (node (lf 18144022454295) (lf 1548349) (lf 1089999767986790562) (lf 3424633))) (node (node (node (lf 1122313) (lf 138549069316126) (lf 1122313) (lf 1122313)) (lf 6715398561535624495238) (lf 14027399367) (lf 132507057856721)) (node (node (lf 7674566190327676371080) (lf 12885450816) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 792729753094504590) (lf 132505178546321) (lf 139104597410012)) (node (lf 12416393365) (lf 1396146674501828630) (lf 120960977617050) (lf 3408193)) (node (lf 35736342749209) (lf 139100906021045) (lf 127008828350631) (lf 10939924496))) (node (node (node (lf 2885902347) (lf 15704342563) (lf 2885902347) (lf 2885902347)) (lf 15637881001) (lf 120410282221707) (lf 134706483716307)) (node (node (lf 10403111059) (lf 16241279043) (lf 10403111059) (lf 10403111059)) (lf 106114751766673) (lf 133605361344659) (lf 3547567)) (node (lf 87421711769739) (lf 66524816023605) (lf 123709890978005) (lf 3490139)) (node (lf 88521357631633) (lf 1581243) (lf 136905372803273) (lf 86871619387416))) (node (node (node (lf 112710479126669) (lf 15369355310) (lf 112710479126669) (lf 112710479126669)) (lf 8633913990596238000266) (lf 15906513101) (lf 136905641320661)) (node (node (lf 954862087519248530) (lf 136354475212896) (lf 954862087519248530) (lf 954862087519248530)) (lf 92487031301390908245950482) (lf 16443416725) (lf 3440927)) (node (lf 51131384569877) (lf 9150449853405433495704) (lf 8265136760400524181660) (lf 3309933)) (node (lf 1335331) (lf 1441187618644951072) (lf 129758144315562) (lf 86871887822876)))) (node (node (node (node (lf 1543626759) (lf 102265185058846) (lf 1543626759) (lf 1543626759)) (lf 1026919682631073954) (lf 1630279) (lf 925743)) (node (node (lf 11745353871) (lf 105565599039546) (lf 11745353871) (lf 11745353871)) (lf 3154468903) (lf 14027432081) (lf 16712114361)) (node (node (lf 10330320810210796666888) (lf 133056611369066) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 12685058227) (lf 16711753881) (lf 3408183)) (node (lf 1288046537603203086) (lf 68723839311931) (lf 958565) (lf 3187075))) (node (node (node (lf 84122371432583) (lf 12215148598) (lf 84122371432583) (lf 84122371432583)) (lf 3288670247) (lf 1712329) (lf 132506990739664)) (node (node (lf 1204243) (lf 15369502784) (lf 1204243) (lf 1204243)) (lf 35737416622097) (lf 63228026200147) (lf 1139544861982818492)) (node (lf 32437673631771) (lf 12282388631) (lf 53332555817045) (lf 3547567)) (node (lf 53330676293663) (lf 106115557138589) (lf 127008761233574) (lf 105562780467216))) (node (node (node (lf 13624254603) (lf 16241279011) (lf 13624254603) (lf 13624254603)) (lf 58827831894059) (lf 15772246155) (lf 134156727763122)) (node (node (lf 14161240211) (lf 15369715802) (lf 14161240211) (lf 14161240211)) (lf 132504104607913) (lf 7852433491) (lf 3178773)) (node (lf 102814874558603) (lf 66524279021593) (lf 139103053766869) (lf 3408225)) (node (lf 123705863954577) (lf 1532087) (lf 9150634525732254580904) (lf 102264782405656))) (node (node (node (lf 17043571204107) (lf 133052584837166) (lf 17043571204107) (lf 17043571204107)) (lf 7315234859) (lf 15906480269) (lf 134706483601589)) (node (node (lf 30238650343447) (lf 15704342629) (lf 30238650343447) (lf 30238650343447)) (lf 133602810945683) (lf 14094483606) (lf 3178789)) (node (lf 86322065875085) (lf 1414163272303001642) (lf 193520556802128) (lf 3285391)) (node (lf 1368227) (lf 12953460897) (lf 110016382146554406048989228) (lf 102265050841116)))) (node (node (node (node (lf 11208302727) (lf 123155906297886) (lf 11208302727) (lf 11208302727)) (lf 30239724199943) (lf 1892551) (lf 1648379043383132206)) (node (node (lf 82209907429036952849072136) (lf 12483076154) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 11879702699) (lf 16175079633) (lf 1711436585663037532)) (node (node (lf 10330428900450345582600) (lf 136355548954736) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 12685058197) (lf 1558296054712647706) (lf 3359035)) (node (lf 10671546511) (lf 68723839311925) (lf 2007269) (lf 3416479))) (node (node (node (lf 110512261243017) (lf 12886237248) (lf 110512261243017) (lf 110512261243017)) (lf 7046897705) (lf 15638012041) (lf 132506722107568)) (node (node (lf 3422740499) (lf 133053792796736) (lf 3422740499) (lf 3422740499)) (lf 35737416572945) (lf 16309199059) (lf 3227907)) (node (lf 50029859659795) (lf 35737953558581) (lf 68725718605909) (lf 3342661)) (node (lf 35736342732817) (lf 139101174472861) (lf 66527500754985) (lf 15369109520))) (node (node (node (lf 11476885643) (lf 16912449571) (lf 11476885643) (lf 11476885643)) (lf 129204361732267) (lf 7315497035) (lf 68727597867123)) (node (node (lf 46731190542357) (lf 133055537627226) (lf 46731190542357) (lf 46731190542357)) (lf 8855234388183685070992) (lf 1745107) (lf 3375385)) (node (lf 120407194820747) (lf 106115288703129) (lf 139103053766813) (lf 3539297)) (node (lf 106113677893777) (lf 1499295) (lf 7315742763) (lf 123155503644696))) (node (node (node (lf 25840603750407) (lf 105565330604086) (lf 25840603750407) (lf 25840603750407)) (lf 11879686315) (lf 13624729743) (lf 9298276040563618513108)) (node (node (lf 10268893331) (lf 16241279077) (lf 10268893331) (lf 10268893331)) (lf 6863008549520194945170) (lf 1843401) (lf 3309861)) (node (lf 121508719730837) (lf 12685107379) (lf 1585320401323032608) (lf 3424627)) (node (lf 368681) (lf 680003) (lf 139104127639757) (lf 123155772080156))))) (node (node (node (node (node (lf 1335431) (lf 133051376877596) (lf 1335431) (lf 1335431)) (lf 1482915) (lf 1679561) (lf 132507057627309)) (node (node (lf 9731956871) (lf 15369420854) (lf 9731956871) (lf 9731956871)) (lf 12684992653) (lf 13557612686) (lf 2039929)) (node (node (lf 10671546515) (lf 16913309820) (lf 10671546515) (lf 10671546515)) (lf 1482805) (lf 2039961) (lf 3359023)) (node (lf 8117414155484147122316) (lf 12550824091) (lf 133606435250403) (lf 3252619))) (node (node (node (lf 11208417415) (lf 131951999451166) (lf 11208417415) (lf 11208417415)) (lf 127005875364007) (lf 5436416009) (lf 7584161873)) (node (node (lf 97316510998665) (lf 133053390143546) (lf 97316510998665) (lf 97316510998665)) (lf 11745452199) (lf 132505178579089) (lf 139104664527037)) (node (lf 10805780629) (lf 31339772796951) (lf 120410684874907) (lf 3277117)) (node (lf 35736342749213) (lf 106115557187741) (lf 6913024039) (lf 83572547584016))) (node (node (node (lf 1812062219) (lf 1876131) (lf 1812062219) (lf 1812062219)) (lf 12416589993) (lf 15772262603) (lf 1666395641519816754)) (node (node (lf 10403094675) (lf 15435874371) (lf 10403094675) (lf 10403094675)) (lf 106114751783057) (lf 16309248211) (lf 3449251)) (node (lf 50031738707979) (lf 66524279136297) (lf 68725987057741) (lf 3359067)) (node (lf 53330676293657) (lf 9298023808194401697948) (lf 132506789404841) (lf 136349106503696))) (node (node (node (lf 86321394720907) (lf 11677491246) (lf 86321394720907) (lf 86321394720907)) (lf 129204361715851) (lf 15906480331) (lf 112434676543674628493180980)) (node (node (lf 117108525703317) (lf 128657893703776) (lf 117108525703317) (lf 117108525703317)) (lf 63225878470707) (lf 1745045) (lf 3391773)) (node (lf 8043618171440365453450) (lf 7084382990303170461848) (lf 139103322218653) (lf 3309929)) (node (lf 123708011454617) (lf 1441187618913452080) (lf 130307900137643) (lf 133051108442136)))) (node (node (node (node (lf 89070240874630) (lf 10940039198) (lf 89070240874630) (lf 89070240874630)) (lf 1482925) (lf 1876173) (lf 9298240007367613317292)) (node (node (lf 11745222795) (lf 133053121708086) (lf 11745222795) (lf 11745222795)) (lf 3288719403) (lf 62128917192721) (lf 206716307046456)) (node (node (lf 12282159239) (lf 136354877866086) (lf 12282159239) (lf 12282159239)) (lf 7852204085) (lf 16711950537) (lf 3277107)) (node (lf 1288047087694594070) (lf 35738222026805) (lf 827491) (lf 3449251))) (node (node (node (lf 22541666230281) (lf 11677319203) (lf 22541666230281) (lf 22541666230281)) (lf 8486285992611741450374) (lf 1646791) (lf 132507057856689)) (node (node (lf 7674638256168252850316) (lf 119859653066816) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 1450033) (lf 132506252353681) (lf 139104597409980)) (node (lf 12416393353) (lf 1396146674501730326) (lf 120960977551514) (lf 3440961)) (node (lf 53328528793625) (lf 103916399599773) (lf 127558852821190) (lf 95667175669776))) (node (node (node (lf 5033517067) (lf 15704809578) (lf 5033517067) (lf 5033517067)) (lf 15637749897) (lf 129206375243915) (lf 133605898215603)) (node (node (lf 12013723795) (lf 16643981379) (lf 12013723795) (lf 12013723795)) (lf 132504104607917) (lf 1089990970819895442) (lf 3383707)) (node (lf 120407194837147) (lf 35737953443865) (lf 123709890977997) (lf 3539291)) (node (lf 123705863954589) (lf 1581239) (lf 136905372803241) (lf 10939990040))) (node (node (node (lf 112711552966797) (lf 126455514972206) (lf 112711552966797) (lf 112711552966797)) (lf 1417261) (lf 14027432077) (lf 136905641320629)) (node (node (lf 1237015) (lf 138553498501216) (lf 1237015) (lf 1237015)) (lf 92487031319405306755432466) (lf 1728711) (lf 3473695)) (node (lf 85837127537679366701088780) (lf 9150449853405299277976) (lf 9298154428528259072156) (lf 3342701)) (node (lf 352291) (lf 12953559225) (lf 1062978719843958954) (lf 10940022812)))) (node (node (node (node (lf 2617368583) (lf 105563719991326) (lf 2617368583) (lf 2617368583)) (lf 1368103) (lf 1646791) (lf 876647)) (node (node (lf 6420178585566483398790) (lf 12482797626) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 3154468879) (lf 15101206729) (lf 16712016057)) (node (node (lf 10330428900450345598996) (lf 136355146301546) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 16443154611) (lf 1117015867118911640) (lf 3424567)) (node (lf 88521357582479) (lf 68723570860085) (lf 1876195) (lf 3219847))) (node (node (node (lf 92919001325703) (lf 12482723875) (lf 92919001325703) (lf 92919001325703)) (lf 7046766631) (lf 15638077641) (lf 132506990739632)) (node (node (lf 1543675923) (lf 126456722931776) (lf 1543675923) (lf 1543675923)) (lf 62126769446959) (lf 63228026183699) (lf 1139544861982818492)) (node (lf 50029859676187) (lf 12282290327) (lf 53332555817037) (lf 3178821)) (node (lf 18143888220177) (lf 139101174472885) (lf 1908841) (lf 9664225296))) (node (node (node (lf 10403045515) (lf 16241680498) (lf 10403045515) (lf 10403045515)) (lf 58827831861259) (lf 129207314768011) (lf 1099011914909499570)) (node (node (lf 14161436819) (lf 126458467762266) (lf 14161436819) (lf 14161436819)) (lf 132503030800529) (lf 7852499029) (lf 3227925)) (node (lf 120407060603019) (lf 136901614297269) (lf 121510733455517) (lf 3440993)) (node (lf 88521223381137) (lf 1532079) (lf 9150666052578913616040) (lf 105563317338136))) (node (node (node (lf 17043571204103) (lf 136351119769646) (lf 17043571204103) (lf 17043571204103)) (lf 4094042157) (lf 14027415751) (lf 139104933028053)) (node (node (lf 30238650327059) (lf 15705350250) (lf 30238650327059) (lf 30238650327059)) (lf 133603213631667) (lf 1843413) (lf 3195173)) (node (lf 103914386186389) (lf 1414163272303001626) (lf 193520556802080) (lf 3482023)) (node (lf 1400995) (lf 106115557171377) (lf 139104396091627) (lf 105563585773596)))) (node (node (node (node (lf 13355786375) (lf 10604027934) (lf 13355786375) (lf 13355786375)) (lf 56628540203047) (lf 1630343) (lf 1974385)) (node (node (lf 79724190736521) (lf 15369453626) (lf 79724190736521) (lf 79724190736521)) (lf 97318524510351) (lf 15101206673) (lf 1711436585663037500)) (node (node (lf 84122774184073) (lf 138554572243056) (lf 84122774184073) (lf 84122774184073)) (lf 16443220149) (lf 1558296054712582170) (lf 3391803)) (node (lf 720663361889681550) (lf 68723839311917) (lf 1892455) (lf 3441021))) (node (node (node (lf 900812294115631238) (lf 548899) (lf 900812294115631238) (lf 900812294115631238)) (lf 7046766601) (lf 1663051) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 136352327729216) (lf 5570224147) (lf 5570224147)) (lf 62126769446929) (lf 14295916691) (lf 3285391)) (node (lf 32437673615371) (lf 66524279136309) (lf 68725718605901) (lf 3424585)) (node (lf 53328528777233) (lf 139100905971869) (lf 66527500509225) (lf 126453501706256))) (node (node (node (lf 13624369291) (lf 16912769148) (lf 13624369291) (lf 13624369291)) (lf 102815948431499) (lf 6241787981) (lf 66528306159701)) (node (node (lf 10182981059645553156114) (lf 136354072559706) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 1466419) (lf 14832804051) (lf 3424537)) (node (lf 120409073868947) (lf 136902151184565) (lf 139103322218709) (lf 3162467)) (node (lf 123705863938193) (lf 1433759) (lf 7181459499) (lf 15369175064))) (node (node (node (lf 9961448974183116652550) (lf 12214362166) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 12684992683) (lf 13960298694) (lf 9298276040563618513076)) (node (node (lf 87421443301511) (lf 16242221170) (lf 87421443301511) (lf 87421443301511)) (lf 8929061901273753084066) (lf 2040033) (lf 3326245)) (node (lf 6936696433977169445004) (lf 12685107371) (lf 15101206689) (lf 3506547)) (node (lf 434217) (lf 811075) (lf 139104127639725) (lf 15369207836))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xae615c82bf10c9 0xae43d782b70f69 0x21bc04587be8573 0x104a493c6130c2a) (w 0x10b42414929886a 0x1854437492b890e 0x186c439492d9216 0x1ba2496c92d0c26)) (q (w 0x24c6395892f8f4a 0x50c0c74933831e 0x24de02c8096926b 0x22c49cc4950905) (w 0x1cce36687329277 0x1b2c398493d87da 0x1e3249fc6f107da 0x250e39789418f1e))) (q (q (w 0x226a4a2c3ed0d16 0x10d428b49478286 0x252e2c385ae9293 0x1c1a4a6c5050825) (w 0x24bc3c447078f4a 0x1e343c78756929f 0x1a344a8c57b0f1b 0x25560da857a92a7)) (q (w 0x255e46b81431141 0x64c4acc92f0ea5 0x25763d2878892b7 0x1c724afc7a50ea5) (w 0x258e3a989618f4a 0x2596413848f0f55 0x80439d87510df9 0x7242bd4967880a)))) (q (q (q (w 0x25ae4a183ec92d3 0x14a24aec95d0e25 0x9142eb496d88a2 0x25c6263852892df) (w 0x12144b9c4631251 0x125424d841292eb 0x25e6069865892ef 0x2012379c6cd0de5)) (q (w 0x20124bdc8db0a76 0x7142bd497d8726 0x185c485497f891e 0x50c0c849818c22) (w 0x121a4c2c1b51307 0x6c43dd497592ea 0x10743df4987836a 0x7e417d800e9313))) (q (q (w 0x263624f84849317 0x1bd4386c7950e19 0xcaa176c20105da 0xe541f3498f868a) (w 0xc6e18d86849323 0x64a4c9c4930825 0xbf24cac1af01ea 0x258439543138626)) (q (w 0xe541f48375132f 0x17dc31a4999836a 0x267624e86349337 0x25ca36bc7870dad) (w 0x14b42c0899f89ba 0x19ac32a49a18a5e 0x26962fb85e89347 0x269e1f589310325))))) (q (q (q (q (w 0x26a63cd879d0ea9 0x26ae1e983d11021 0x1e624d6c09510c1 0x1d6c3ac49af8d9e) (w 0x15e44d9c7311363 0x1b1e3638716936b 0x25642bc4717865e 0x1e6c3ce872c936f)) (q (w 0x3a4ddc3eb1373 0x1d1a4dec15302ae 0x27063a989bf8f4a 0x1c7a4e1c6cb0e45) (w 0x2716375871f8f3a 0x22624e1c9c30e99 0x3a4dec839137a 0x5440aa88439086))) (q (q (w 0x3a4dec9bd02b2 0x20f400749c790be 0x2116422800e907b 0x104a41cc839001d) (w 0x107423f49c9892e 0x27262a789c89397 0x104c2b184910b01 0x104a4e6c5110a16)) (q (w 0x14ba4e7c5630abe 0x25324e8c559088a 0x26cc1f5494d89f6 0x1b26364870893a7) (w 0x58e0b2800902c5 0x22d40b2c4910825 0x104c423800e8e13 0x27563d28712908f)))) (q (q (q (w 0x1caa4ebc9430d19 0x276e19789d993aa 0x1ab24eec2df06ed 0x1bb24efc59b0b3a) (w 0x20d400749e18d8e 0x278e2ac8412906b 0x1bc23cdc79d0f35 0xd1447646cb8d96)) (q (w 0x1c3a378c8831162 0x1afe37d82ef0d7e 0x1aba387c7370809 0x8524f2c59b0b3a) (w 0x170242fc90710be 0x1bfa4f3c6150c36 0x14b2362c2010d8a 0x23441e46ff81a2))) (q (q (w 0x27ae301863493d3 0x194a4f6c2650bd9 0x161c2f549ef8cd6 0x27ce25489ce93e3) (w 0x12124fac79d0e91 0x105c24249f7883a 0x27ee301863a93f3 0x27f611185c70b65)) (q (w 0xc74275817d01d9 0x11fc02d809681db 0x1194209417d890a 0x27fe248858108fe) (w 0x2092500c4530a51 0x202a501c8270c22 0x2002502c3950726 0x229a503c8a10726)))))) (q (q (q (q (q (w 0x2462504c8070726 0x64a505c8030742 0x20c40074a0d927e 0x165c2ce8650941f) (w 0x8be0fa822e9423 0x284e12082450c79 0x18ec31b84370ba9 0x185c3098912942b)) (q (w 0x16642ce8698942f 0x10d421c863c9433 0x10d423184b09437 0x21ca50ec485090e) (w 0x21c250fc9130c32 0x287e50f86150c22 0x21ac510c61911cd 0x23bc2a088d29447))) (q (q (w 0xa242f64a258ffa 0x11b43074a2784fe 0x10342584a298b36 0x10842424a2b8812) (w 0xdb4105836a945b 0xdb615a83ec86d7 0x1c843bec78f0ef9 0x28c63d28778945f)) (q (w 0x28ce104820f06d1 0xfa251ac24705b5 0x12ec2094a379372 0x26be4d787789473) (w 0x12122bec78d0af9 0x166c3064a3b8912 0x1a743cd878a8c1b 0x1e5435c4a3d8d16)))) (q (q (q (w 0x80400086f5147f 0x197e32f868c9483 0x1dea521c65d1055 0x28c43c4477b8f3a) (w 0x291e157863a948b 0x22e2524c43b007d 0x20b2525c917068a 0x1ae40004a439486)) (q (w 0xa424246b98d76 0x293632e86488d77 0x1a3a527c15b1089 0x15c2528c32f12ba) (w 0xd143f44a5389be 0x265c1bc4a558686 0x22a412a887694af 0x21841a2886484ab))) (q (q (w 0x296e24c841294b3 0x1a8a366c6cd0e49 0xd2434647258be6 0x162a2bec57d14bb) (w 0x1e622c5c1fb0b2e 0x17c2f84a5f92c2 0x11442434a6180ba 0x2996085884494c7)) (q (w 0x299e02c805b0be1 0x17aa534c34507d9 0x17dc3564a6b8bee 0x29be1a2881694db) (w 0x278a538c2e70c95 0x29ce29489e38aaa 0x1ab253ac4e50d01 0xdda53bc6b3063e))))) (q (q (q (q (w 0xb4c0554a7985ce 0x29f62e2863494f7 0x1aca53fc5f30c69 0x1e543a14a8189d2) (w 0x15344e447438e6e 0x24404a8a0e9393 0x2a1622885309507 0x1f0a543c6770d61)) (q (w 0xadc544c873056a 0xae45444a8b851a 0x2a361a488be9513 0x104a547c4190909) (w 0x13d420b8a9189ee 0x2a5626385309527 0x1c2254bc41d090d 0x15c2414709892e))) (q (q (w 0x2a6e2a784129533 0x1fda54ec54f0a51 0xac27a4a9f8736 0x138c2094aa1804e) (w 0x2a9623584351547 0x27a2553c41708fd 0x119429649e98122 0x18ec12585d49553)) (q (w 0x13942094aab8c6a 0x13dc27e8412955b 0x2ac614183c2955f 0x1602559c41f09e9) (w 0x138c2964ab5839e 0x143c2094ab78826 0xdbe104836e9573 0x1b3e36787790c89)))) (q (q (q (w 0x2a6a3bcc4df0825 0x125c0b2454d8a9a 0x2a6e04a848682cb 0x3a55dc49d08fd) (w 0x28fc39b47cf8f9e 0x290239bc4050002 0x3a172c2e105ca 0x12a420942038406)) (q (w 0x290627286ac947f 0x2af643083430fa1 0x15da2c4c5970b11 0x123c2bd4abf93a6) (w 0x67c02f84869583 0x112c2974ac3811a 0x114423f4ac58ab2 0x2b262a9852c958f))) (q (q (w 0x1ec2565c42f09e9 0x21e2566c86100f2 0x1afc1004acf8d62 0x2b464ac85768d7f) (w 0x4cc2998ad3831e 0x131c54a852915ab 0x2aa6554853095af 0x64256cc79d0dd5)) (q (w 0x12942c04adb938a 0x10b42d941e983d2 0x161c3284add886e 0x2b8614486ac95bf) (w 0x2b8e19689e10325 0xfa2572c3a107d1 0xb5431b49d793ae 0x7c219804095cf))))))) (q (q (q (q (q (q (w 0x10ce2e1863c803f 0x24d43a4cad90e91 0x104a56cc1430a3e 0x18f2574c5110a16) (w 0x1a3c575c2af0b6e 0x2bbe1a983ed15db 0x28fa55cc5091571 0x25642bd4a3f8946)) (q (w 0x63a578c19112b3 0x6943e54af3826a 0x640204af58f4e 0x13d200cc0b3015e) (w 0x14e428f4af7883a 0x1214011817c95f3 0x2a6602f8a9895f7 0x2bf628e89c10aed))) (q (q (w 0x110c36187290e81 0x17f42f44aff8002 0x1212581c4471603 0x131c4344b058112) (w 0x2c2616f8654960f 0x27860c789e10659 0x63a585c5f710f1 0x171c2d84b0d92b2)) (q (w 0x9041174b0f844a 0x14e4585892c9623 0x1e943a985771617 0x204443189350dd2) (w 0x2c4e1d987f08dd3 0x2c5629c853b10f2 0x2b3e2998539159e 0x4c239ec73d0809)))) (q (q (q (w 0x6bc3744b17806a 0x2c2c57e46e99022 0x1b0c39487450972 0x6bc07980f10002) (w 0x219c27d87d10dd2 0x20440a184d1105e 0x3ce02183dd10c6 0x134643683351525)) (q (w 0x3c26880f310d5 0x139432a82f905ee 0x3ce20686411062 0x15dc268c95f0e25) (w 0x3d40d786e9865a 0x1d164dc86a28e27 0x20be1ca81c707d2 0x20bc4afc9ab10c9))) (q (q (w 0x1c4c40883d910c6 0x24b42fb88790a72 0x1f441a482df0be6 0x139432a886109f6) (w 0x29640da86e88e27 0x1ba61e6886110ca 0x3cc27c871310ed 0x2abc43540f390d2)) (q (w 0x3ce206886d01e6 0x1c4e432839510c5 0x9aa417c2691315 0x14a2549c2fd0012) (w 0x1942079c0f309c6 0x2c662f18b0b89ca 0x1ccc57240f381e6 0x1cd438d4ae58eba))))) (q (q (q (q (w 0x2c6e244847e8e37 0x2c76241802508fd 0x2acc20f8021090d 0x26ac1ec8712963f) (w 0x2c7c07947139022 0xe6c1bb40f39632 0x2c862c38b0a9633 0x22440840f381e6)) (q (w 0x2192592c7af1647 0x17e44964b27879e 0x2ca643680f30826 0x2cae02c882f04d5) (w 0xac112882f1525 0x1a142e585af0b62 0x19642f88317042a 0x180459485870ca2))) (q (q (w 0x3cc20984670bfa 0x15e2079c86d1062 0x6d4408482f9382 0x2ca625e84129527) (w 0x3cc436892d0bf2 0x1cec3a88782965b 0x16c2597c4050cce 0x194a598c5cb044a)) (q (w 0x272a599c66f05e2 0x21b4209846708da 0x3ce07984bd165a 0x16d2596c4210b69) (w 0x1f424b7c5af12de 0x218452c834903ce 0x2cde0a18712966b 0x257a59cc66b0d59)))) (q (q (q (w 0x1ebc59dc1b30392 0x218c0a1837a967b 0x2d060e487ae967f 0x2a725a1c3d910c5) (w 0x50c28f4a9d8896 0x13d40828516968b 0x1cee39d8404968f 0x1a125a4c44b0a51)) (q (w 0x2d2e3288659062e 0x195252cca5907d1 0x9f410a8b2b0cde 0x2c7431a863b0b9e) (w 0x111c24985ed0906 0x6bc0e3895e9657 0x104c595892c969b 0x2cae418886d01e6))) (q (q (w 0x2c960da81c91649 0x3cc5a7c4931555 0x2cac496886d0826 0x4dc58988629657) (w 0x1d0c2024b138286 0x2d463ad874c8e87 0x21a25a9c4f91655 0x13945954b5592da)) (q (w 0x94c1c28b3e96af 0x1ba44314b3f85be 0x13d40a180ef066a 0x17b421f847715f2) (w 0x1ba629c82df167e 0x1c4c1ee8a5910c9 0x1d1c37488111356 0x1d6c3d287310e46)))))) (q (q (q (q (q (w 0x24b43ac87531556 0x21dc43685390aee 0x21ac3e88b4d16aa 0x103443684f7129a) (w 0x1ab443c865516a6 0x3cc5ab8b2b09c6 0x218c38983748dd3 0xb7c1298385167e)) (q (w 0x1d662aa86ac8e8f 0x29662bb896306ed 0x15da595c1b50286 0x250c1f44ae595ca) (w 0x1ab25a9c68f167f 0x21e25aac6710abe 0x14cc29c8b578d5a 0x2d6e271858096b3))) (q (q (w 0x1ab25aec5b70c6d 0x9fc1354b5f939e 0x13fc5a54b618706 0x2c2c20984650d66) (w 0x17a40308b6110da 0x1ba44f885870cb2 0x2be2585c83101e6 0x1e643a686a1166e)) (q (w 0x1c7439187a50eb6 0x14e41c2874710c6 0x1d1e59086e88e3b 0x1a8238ec71d10f1) (w 0x1acc38e474d94be 0x104c225846510d2 0x21b4585886b0e8e 0x2d8421f86510cb6)))) (q (q (q (w 0x161c32c85e900c2 0x20c407986e913e2 0x1c762e186348dd3 0xc0a2c4c1fb0b11) (w 0x7d4116430383f2 0x19f62ce867c845b 0x1a0a340c59d0d01 0x7ec2c646838b3a)) (q (w 0xc060fc83008b1b 0x9b2135c1f704d5 0x7d4118426d83ee 0xc160fc83048463) (w 0xbfa33fc59d0cfd 0x7e417e42ff83f2 0xc6e2ce831a85fb 0x182a342c59d0d09))) (q (q (w 0x16642e9460b8b36 0x175e2cc85d68ba7 0x1752307c59b0c1d 0x7e418945d58b32) (w 0x1d1e1f18a888627 0x29d23d2c08d1505 0x7bc12c48318b3a 0x17062c885c084b3)) (q (w 0x110a333c5950ccd 0x7bc12d444387f6 0x19a62ca866884b7 0xbba332c5950cc9) (w 0x7c417542ef83e2 0x17d62c985f485d7 0x161225cc3fd0971 0x16444f341f383e6))))) (q (q (q (q (w 0xbb60f882ec8b0b 0x27fa4f3c3fb15fd 0x1b0400049ff880e 0x1b0e36180008d83) (w 0x802000c6bd0001 0x1bdc10046bd8dea 0x1bde37c82008deb 0x80237cc6fb0401)) (q (w 0x1ce420242018dfa 0x10ae39f842a880b 0x187237dc7730c39 0x1e74373461d8ee2) (w 0x1b7e3c786de8dcf 0x1b4a215c78f0855 0x1d6c37046d38eee 0x1b8e39a86e28dc3))) (q (q (w 0x187237ec7950ebd 0x1e5c37a461d8f2a 0x63c380008deb 0x1be237bc7870ded) (w 0x1dd420246f98eea 0x1b063a886c0880b 0x1b6a39ac7510e75 0x1ca438246db8e52)) (q (w 0x1b0e39486c28e0b 0x3a0fac1f5001d 0x7ec0074207840e 0x7b60f6800e83f7) (w 0x3a0fbc1f7001d 0x81400741f983f2 0x1ca6420800e840b 0x3a39cc80f001d)))) (q (q (q (w 0x215c007473b9096 0x1d46429800e8e7f 0x3a3adc7ef001d 0x213c007475f90b6) (w 0x3e3d6800e8ee3 0x852003c0070429 0x3410a400b8016 0x163c1ff81f2801b)) (q (w 0x8562cb858c83e7 0x2ca22c6c40f13fd 0x283a2c7c6e910da 0x17b458e848300b2) (w 0x132c49684a3088e 0x1dce079858f0dd2 0xbf23bac4dd0825 0x16d410787778456))) (q (q (w 0x7e41c2842304d6 0x25ac432478781ae 0x2cd415783f50d16 0x25bc2db822b0c76) (w 0x13bc0fb85af0b6a 0x196c27f88770996 0x16040d087870ca6 0x1dd4232846300c2)) (q (w 0x17a443686e913e2 0x1dce3b980f30b0e 0x1e1e06b842303f1 0xa1410485d50c79) (w 0x4e458c478f8c1a 0x1e5e30b886e8f2b 0x1eb63b9879d90e2 0x1fbe005800703f1)))))))) (q (q (q (q (q (q (q (w 0x21c2407c39307d1 0x11c431d48418c2e 0x213e3018b5e9097 0x2aaa429c35307d9) (w 0x16f44b348578c06 0x1d240c845bb8b76 0x1c4636087108b7b 0x216e32984e10cb1)) (q (w 0x11624b3c1911021 0x121423f896b80b6 0x18f4142860c93ff 0x21b45484a758c6a) (w 0x1ac4144860a9507 0x2a462108a0e9513 0xfaa57fc4b315ed 0x77c2c04b0b8e8a))) (q (q (w 0x287a58cc565094a 0x250c34747738ee6 0xabc2db8b2187da 0x18ea594c63b0c6a) (w 0x1074233858d07ea 0x2cd6251840d1396 0x119c2c681a11651 0x21941a989cb083a)) (q (w 0x140443b87d1166a 0x1dcc25187ad09fe 0x283a3b9ca83081a 0x1eb6005800d000e) (w 0xb7c59ac4b30ca9 0x16dc10b85b2966f 0x2d8e039819096c3 0x18f42f982af1615)))) (q (q (q (w 0xb6a585c5c30c6a 0x18ec35985c70506 0x283a5b2c6030c6a 0x14b25b3c109021e) (w 0x13d25b4c1330966 0x17cc34e4b6b8846 0x1e54321851c96db 0x24c41f44b6f8d42)) (q (w 0x2dce17389e096e3 0x15041d089bb0d41 0x63c40849bb8cba 0x2dde1d986b096eb) (w 0x17c45bcc2810c1d 0x1d9a5bec5e916f7 0x29b443c4b7f8e6a 0x1bd43b285c09703))) (q (q (w 0x2e0e4b68a1e8ecb 0x149c54c8b1d141d 0x218c1ea8860970b 0x25043958aee970f) (w 0x279a5c4c6ed125e 0xef40c149e788ba 0x2a2654486ac9717 0x2df25c6c1330a5d)) (q (w 0x4e45b74b7d88a2 0x150428e4b6f8a82 0x19745ab4b8f826e 0xc7c3594b578cb6) (w 0xc7e18f86809723 0x13d25c9c77d0e95 0x16dc31a4b95804a 0x1d2c4a08689172f))))) (q (q (q (q (w 0xc7c359474b8a36 0x2d041f5431f8d5a 0x18dc31a82af094e 0x10fc231874a9683) (w 0x1ebc4d889688e97 0x18d45a084a70e62 0x1eb643687ac92d3 0x171c31a848912d1)) (q (w 0xef41e088650f5a 0x2d643598673071a 0x14ec3f885330c06 0x2d060e08abe92d3) (w 0x1aca25cc7430971 0xde23a1c533162a 0x8f42e04b5984e2 0x218c1738860847b))) (q (q (w 0x15ac2094b9987ba 0x2e763598b9b8ad2 0x6d43f88865077a 0x1fc25cfc86d0352) (w 0x21b409b8b13173a 0x2e8e2c1864a9743 0x12cc2f4843f0a35 0x1aca5d2c6e90b0e)) (q (w 0x138c5204ba78506 0xfa25d4c31f1483 0x9e42fa4bab838e 0x17d25d6c69d0d42) (w 0x17142d74baf8ed6 0x16dc53f4bb18836 0x147a53fc6890d3a 0x16ba2dec1370b7a)))) (q (q (q (w 0x161c5d84bb38836 0x10c42168634976b 0x18ec21b8636976f 0x2eee5da80f29773) (w 0x2d2a5dec2d90c79 0x161c2f44bbf8b0e 0x2f0e25e86509783 0x8942d94bc589ca)) (q (w 0x2f1e3388bc2844b 0xbc45e4c6730ca5 0x6a40e0895e9797 0x2f360a7852e92bf) (w 0x8f6344823d0d19 0x17a25e7c153141d 0x283a5e8c5f90896 0x14a429784c902ae))) (q (q (w 0x2f561da800a97a7 0x8f25b5c10f16d5 0xfe211ecbad0806 0x55c2b8440385b2) (w 0x1a9431a4bd7952a 0x2f664d485768d4b 0x26cc2bb4bdb8d42 0xcdc2d94bdd87d2)) (q (w 0x2f7e20d85c51596 0x2f8620d84391295 0x1db45d64be38dd2 0x10245eb4be58e6a) (w 0x131c3748457080e 0x2f9e13f826a97af 0x67a5f4c4570a5d 0x1ebc07f814f010a)))))) (q (q (q (q (q (w 0x7040e487d10fe2 0x219440881a1169a 0x10c42d840ff9356 0xe043594beb8b6a) (w 0x2d061c98b4097db 0x63a5f7c4890c69 0x10e44cd4bf1936e 0xd241964bf3886a)) (q (w 0xb7c17b8bf590c2 0x40c07e8a0e85ef 0x2fe651f858097ef 0x14b432a813313b9) (w 0x2ff627b8bf897f7 0x29d25ffc54f155d 0x29fa600c4070b8a 0x2e3a53fc79b1282))) (q (q (w 0x1dca601c6eb13ea 0x13f44e7477389fa 0x301e301831e980b 0x155e2ad85570825) (w 0x17a42f8847116f1 0xcec32d86988ab7 0x1ccc3cd83e90d42 0x12242bc875d0eaa)) (q (w 0x1c0412c4b0b9616 0x170c58547018dee 0xddc5b4864a9617 0xf74431886105ce) (w 0x1c4e408871307b2 0x2da62bc89a90d45 0x8b25bcc107141d 0xf645cc402b8056)))) (q (q (q (w 0x16c401585ae9733 0x2ece2e48bb28057 0x30262fc84a70c69 0x104a605c5f90bd1) (w 0x13e42094c0d8b9a 0x1741354c0f8a06 0x145428684129823 0x145623589288a1b)) (q (w 0x18d2494c3891821 0x289c3594c118bf2 0x17f42094c138bfe 0x304c49485f0982b) (w 0xe541f449298a5e 0x30660a9852c982f 0x1aca60dc39507d5 0x112c5804c1d877a))) (q (q (w 0x307e1d686b09603 0x17f45f64c218cf2 0xae460d4bed958a 0x2ecc60a4c2390ca) (w 0x192c32d85830d5a 0x2e664368b990c92 0x17fc60ac3c10d65 0x309e2db899a984b)) (q (w 0x2a0a614c27d05b5 0x1eb2615c409081a 0x2042616c3bf0782 0x4345ba4ba19742) (w 0xe5455f4b7581de 0x1fc461686b0985f 0x1fc2618c5330a76 0x30ce299853b184a))))) (q (q (q (q (w 0x304261ac3910d79 0x28dc3504c11947e 0x30de2668658946f 0x2c2a61cc2d10c7d) (w 0x3d40c74c3b872a 0x11c42338528987b 0x31062ac8b38987f 0x30fe2638c3f181d)) (q (w 0x2e32621c46b0825 0xf5455e4b8d8a66 0x303c61f8c40957b 0x310603580aa987f) (w 0x2ce435783b30ad9 0x18143574c458cd6 0x31262c38bb2988f 0x1f4424181af1645))) (q (q (w 0x21b46078507088e 0x162c605892c9647 0x2dba625c4471396 0x260c4314b6f8736) (w 0x218a626c3cd1356 0xae461183ed157a 0x25d40398c4d10ca 0x10740e287330de6)) (q (w 0x21cc49687af0eba 0x122424984950aea 0x141c27c87d11896 0x1c4a55ec86d181e) (w 0x1b34518848716c6 0x13bc09985830de6 0x14bc2f4875d0ea6 0x11b45a6857512da)))) (q (q (q (w 0x312c3e88489154a 0x21d44368c0f0a0e 0x2af4389c86908a2 0x170c4374abd90f2) (w 0x313e4388617143e 0x24da55ec86b157a 0x31342f68c231686 0x1bcc243802300e6)) (q (w 0x10742d981c50e66 0x21cc49687af0eba 0x11b424984950aea 0x111c62587d10912) (w 0x2d0e4368c0f0a0e 0x1c4a611c5f90825 0x10742d747139686 0x85430b886f1687))) (q (q (w 0x21ac55e871310e2 0x13744b6471390f2 0x313655286ac957b 0x1a446278c4b0bfa) (w 0x313e4368c0f0e26 0x27ae62589eb143d 0x17b402c837f04d5 0x10744ba8c130d66)) (q (w 0x118c236892d143e 0x313c4f58aa50926 0x1c4c4368c0f09f2 0x1cc3d2896686ff) (w 0x259e140826a8e27 0x1c2a4f5cb791021 0x283a160c2c10dea 0x25b237ac0870106))))))) (q (q (q (q (q (q (w 0x2042270c4e909c2 0x4cc389470b8326 0x313e2ab852e96f3 0x3bc010819313d5) (w 0x146c25984f513d7 0x1d4c37989bf18a3 0x1f445a685770eba 0x111c22a8073129a)) (q (w 0x10744e58485087e 0x31564358c5390da 0x197434486210d39 0x3bc0ce870a98af) (w 0x17f418f470b80e6 0x1c2c2434c598826 0x1f4427a85e3169a 0x21b420e896f09f6))) (q (q (w 0x21e462c8a4109ba 0x1bcc3cd894118ae 0x15d43ae87550eae 0x21dc4368435154a) (w 0x3154244887310ea 0x24b4434837f10d6 0x2e0432e823c98ab 0x250430e87630ed2)) (q (w 0x1d543ab84e50f36 0x2a9424985750826 0x21b46298489086a 0x21a42cf861f0bb2) (w 0x29fc3ab423d90ea 0x2d3430ec5770eaa 0x21b4625894d0fa2 0x2aaa3b1c8750cba)))) (q (q (q (w 0x1d8c43c85f717e6 0x218253fc87710da 0x15f41a98b27964e 0x2d3443c865d0d1a) (w 0x13943e8894114da 0x15d4209894d0eae 0x122421a8aa50926 0x21d443b886d14fe)) (q (w 0x29fe02c84828afb 0x15f25c0c4550be2 0x21ac62a8877047a 0x160c367423d86fe) (w 0x15d44b784b30ea6 0x122421a8aa51706 0x21b4496841d1396 0x114443b88750cba))) (q (q (w 0x25b426e8c588afb 0x24a2367c435154a 0x11fc2c5841713c6 0x21e436784511396) (w 0x2af22bec86d0afa 0x106423f46cf89c6 0xdfc2be886a957b 0x25344a4457d847a)) (q (w 0x21b44e584930d9e 0x2cf42bc4b8388a2 0x26c43b184890942 0x21e432e869d0f42) (w 0x162c2f485f30bee 0xdfc43b886b1706 0x15f411e845110ea 0x2bdc0778192847b))))) (q (q (q (q (w 0x104c25f88110afb 0x21b424a86f50112 0x18a41f6476380e6 0x111c60547a18d1e) (w 0x14bc2648b789707 0x2e12605c45112da 0x25b42978b8581aa 0x2d5c3a54c5388a2)) (q (w 0x119c2328b470966 0x25bc22c822d081a 0x121421c805b0046 0xdfc43b886d1396) (w 0x10742da824510ea 0x21a411e82151686 0x1974520887896af 0x2d0c2db8c558d12))) (q (q (w 0x21ac2ba87571282 0x18b4244887510ee 0x10744b784930826 0x2d0c5ab843706fe) (w 0x2d5e436823d042a 0x8b425d810915ed 0x114c0118413141e 0x272c2428439088a)) (q (w 0x315e122841d10da 0x124c4a08c550825 0x15d44b787570c5a 0x2d5c62b8489086e) (w 0x10745a185b50b6e 0xdfc43b886b10da 0xdfe11e821510ea 0x1a82071c0e301b1)))) (q (q (q (w 0x1e342bb4b578cba 0x11fc222894c8f1b 0x31565a687d110da 0x8f611e837f0f39) (w 0x1ac21bfc4090ad9 0x316e3f8855d077a 0x317662480f31749 0x2c1a184c30905d9)) (q (w 0x8f44968be318ba 0x120a583c753137e 0x2c8c2bb4be3887e 0x15d424787af0912) (w 0x2c1e439886b160e 0x283c37484c50825 0x2c8e43684210832 0xf74549ca9310c9))) (q (q (w 0x114454a4c5d879e 0x3186011822c98bf 0x2c1e43b8b07143d 0x3cc20984471781) (w 0x161c4368c49178e 0x13e438589749893 0x318e20e886d15ee 0x2a4e1e683d91525)) (q (w 0xf82632c4651545 0x316e0c581a918b6 0x114c4088b4d15ad 0x4145b3810d0fa2) (w 0x2f3c2b8410581de 0x14c4203840917ae 0x1144374896d163e 0x10e44b74ad7898e)))))) (q (q (q (q (q (w 0x21b42c3894b16cf 0x1a1c50f8bcf883a 0x1a3a583c23d160e 0x157460c4b6196c2) (w 0x133440881a90fe2 0x14b25ebc6f50112 0x24b2633c65501a6 0x11542414b07960e)) (q (w 0x12f4336865098d3 0x24e6223893898d7 0x272c636c4670c69 0x11fa637c4930b86) (w 0x31c622386e909de 0x124c637886f1082 0x31ce4368c0f0a06 0x296a63ac44708fd))) (q (q (w 0x31cc11e4a5b8926 0x12645534c73960e 0x31ce6398876954f 0x17dc5f98a410825) (w 0x31e649e875c98ef 0x31ee50780230b69 0x10744e5896b0909 0x1d540d9857692d7)) (q (w 0x1bd44fa88110f5e 0x12cc265851b0f4a 0x11145fb886915ee 0x272c4ba843f0892) (w 0x1e5c206886d083a 0x1034638851710e2 0x1a1c11e886b080e 0x2e944344bf798e6)))) (q (q (q (w 0x2e9656b8bbb176a 0x25ac26389eb15ed 0x1214039805b174a 0x31424f5c41d1396) (w 0x11fc039805b087e 0x163c204842f12ea 0x1f445a68ad710d2 0x2104435886d129a)) (q (w 0x1bcc4df89eb10de 0x2d342bb875d0ea6 0x21b45fb894d0fa2 0x27ae583823d10d6) (w 0x21841a48b61065d 0x3bc49a8811021a 0x2fd2086c41d15ee 0x218c0868869020a))) (q (q (w 0xb7c57b80ef05ee 0x2d3432886550b12 0x1394379871b1282 0x1d743ab87d1097a) (w 0x15d44a684130b1e 0x27ac24484930932 0x2c1c11e886b10da 0x105c4ff42f798e6)) (q (w 0x119c3c749eb880e 0x131463d84848f1f 0x2e0c5c084131646 0x1316374886d0b0e) (w 0x29d256bc31505f9 0x1e3c5554b2398da 0x2b9e2e38ae68f1f 0x50c28f87490329))))) (q (q (q (q (w 0x1c4c3018ba096c3 0x132c20988690f4a 0x1c2c27a84bd098e 0x12142bb875d0de6) (w 0x2f1c2094ba190da 0x3cc5d2c6030b12 0x21b45d0841d1556 0x2fd43e840f38d0e)) (q (w 0x2bdc4a680ef066a 0x1c6c32a858905be 0x1d7433884bd178e 0x124c2bc84130b1e) (w 0x3ce43680f30912 0x21b42fb84c51555 0x132c07e84f4898b 0x2aaa2c7c4850dea))) (q (q (w 0x21b42c7841d174a 0x1f443d784a1098a 0x1a1c0798b4d1676 0x31dc26389fe81e7) (w 0x1d74379870b1596 0x21b420b84850aee 0x13160798499080e 0xb64385c5f71771)) (q (w 0x2c945eb886513fe 0x105c24c8407090a 0x3cc2628b3b0f5e 0x21ac5838c7305ee) (w 0x11943bc40f3847a 0xbde2e18b42847b 0x1316344848912a1 0x1d7424386f31815)))) (q (q (q (w 0x12245e9857b083e 0x1fc42998c5308a2 0x3cc29c88690a96 0x1de643c8a1f10d6) (w 0x28e24a8c421090d 0x314c4b684930932 0x14e4434853310da 0x131251cc86b01e6)) (q (w 0x16dc43b8c570cba 0x10745a182f70b6a 0x3cc29c88690f2e 0x854438887910d6) (w 0x21e443a87791472 0x1de651d8b0c898b 0x107c559802101de 0x53c0a98811141e))) (q (q (w 0x131c500852d0266 0x13142a587f10a66 0x3cc43c853910d2 0x8ac59644c590d6) (w 0x2c1e2668c189473 0x2e8611584210b65 0x2bdc5d2c4dd099d 0x121402d8a0f0042)) (q (w 0x133a5dac41d1396 0x145a5ddcc6309f2 0x28ac0c38185024e 0x1bd402884351626) (w 0x21a422a84870e26 0x218a093cbb5083a 0x178c08686b5162a 0x25d44b784dd09ca))))))))) (q (q (q (q (q (q (q (q (w 0x1bcc299886d086a 0x1d5c4a0875d0e36 0x1f4420e848710ee 0x21b42438447129a) (w 0x1bcc5dd8bb50d6b 0x21a4079841d0eba 0x2c7a589c4c510d6 0x1bd423c8a2b099e)) (q (w 0x2ed40938a0f1626 0x1fc43ae86f31776 0x21a407985330a76 0x2522093c4c510d6) (w 0x42c4a68af709ba 0x121c2238455141e 0x2eec09388110f4a 0x1bcc20e886d176a))) (q (q (w 0x26545c341278eba 0x178c18f47a59306 0x137420984391686 0x1e94408810715ee) (w 0x25340398c0f0fa2 0x21b44e58485088e 0x1314079853310d6 0x2e6404b431f883a)) (q (w 0x303c2598975092a 0x21d44368c6309f2 0x25343e84949883a 0x1ad620e86b49627) (w 0x1ad43b18a2b18b1 0x2418f8949086a 0x1bcc5188127000a 0x14cc436875d0ea6)))) (q (q (q (w 0x21ac262886901e6 0xd4c1a48b26824f 0x1bb44a086270d1e 0x253443b87d10f4a) (w 0x111c0398811181e 0x1ebc4e584850112 0x49c2bd8ac10912 0x21a420e887310da)) (q (w 0x16ca093ca1f10d6 0x171c31b831f8482 0x1d8e2fb86b3185a 0x61c11680cb168d) (w 0x2ed42348023081a 0x9144e5848512d6 0x107410a85af0b6a 0x104c27286b68197))) (q (q (w 0x30b406584930c5a 0x16bc17b8bb1048a 0x49c3b182150b6a 0x1fc4262853310da) (w 0x21ac07988690a76 0x33457b40cb883a 0x1d8c35a412781aa 0x17c2318459181e)) (q (w 0x1d743798713090e 0x49c5da84890af6 0x21b420e80cb0266 0x14ec3f884c50a66) (w 0x32e43580f310d2 0x17a42f5845504d5 0x17dc619874305ef 0x162c49688410d6b))))) (q (q (q (q (w 0x21ac43480cb10de 0x16ba065c0f3098a 0x1034603471396ce 0x19ec30287ac8e87) (w 0x30b461884130d66 0x14cc43685c70b8a 0x302a3b1c53b0fe2 0x1144244848712b2)) (q (w 0x3cc299886b18a6 0x2dd411647a5883a 0x14b457b8aa10266 0x27445bc848690e7) (w 0x12ec2648413088a 0x256420e886d10e6 0x315c1228489086e 0x1e9410a8b430b6a))) (q (q (w 0x3cc299886b083a 0x8b23d2c4c50196 0x114449448738482 0x162c26280cb0a66) (w 0x104a065c0f30f4a 0x32c420492988da 0x2f3a065c7a510de 0x3cc2c386b51892)) (q (w 0x1314065886b10d2 0x174424c899a8f4b 0x1acc3268c2d0dd2 0x14cc35a85f714da) (w 0x24b2326c53b0fe2 0x32c434864d0f4a 0x1ad643580f3098a 0x2504567810d10c5)))) (q (q (q (w 0x19c425e86f30e36 0x1f4443b875d0eae 0x2534607857b0826 0x21b44b584890932) (w 0x3cc35a8a1f12d2 0x21ac43484c50196 0x180c59c8aaa821b 0x16245e389eb0826)) (q (w 0x21c408687968dd3 0x119c4e5410d8d6a 0x843bc88108d6b 0x49c0778a0f0216) (w 0x1de6099841d15ee 0x21840c7894f14b9 0x42c07781051022 0x34c20b8a0f09ea))) (q (q (w 0x194432c85170cb6 0x1f443bc8589178e 0x21dc2228133129a 0x14a4500852d12da) (w 0x21ac43684c7187e 0x131406580f30a66 0x2e1429440cb821a 0x3152082c44513a2)) (q (w 0x3cc29c8869083a 0x3062086c86b0196 0x21e2261c4130986 0x1b3c50f410d821a) (w 0x131624a849b0826 0x14cc629810d0f39 0x3cc43c853910d2 0x1284262410d90d6)))))) (q (q (q (q (q (w 0x21b459d87af021a 0x21e429c88690196 0x2a42086c86b01e6 0x1316241848508a6) (w 0x20c23bcc4951299 0x4c4286879d86ba 0x60c0c480cd013e 0x1ac43e885fd01c2)) (q (w 0x20441de81af0d66 0x27dc592808910ca 0x14cc4368bb5143e 0x1fc408680cb0342) (w 0x21ac07988690a76 0x27e43580cb167a 0x27c24a8b4d1625 0x27e43580cb10da))) (q (q (w 0x2cf23d2c14b033d 0x27e43580cb013e 0x2bc05682491859 0x2a6403381851063) (w 0x11a441886b290c7 0x105c27d841308ce 0x20c64368483090a 0x163a04fc09f1259)) (q (w 0x1f44436841d0ef2 0x24b443580cb169a 0x21ac065809f167a 0x1f440d08830813f) (w 0x1fc404f84a1169a 0x14cc08688690a76 0x163e43580cb01e6 0x1ac41fc83650f39)))) (q (q (q (w 0x2c9443283bd05b2 0x1fc40d085330b1e 0x1f4407988690a76 0x27c065810d169a) (w 0x25a4374458f90d6 0x21a4326853310da 0x120c43184588ef3 0x2ef43b186e88f3b)) (q (w 0x1de43ce8b2510ca 0x1ebc250858f0c9a 0x14ec3f8809f1676 0x684299886d10d2) (w 0x43443580f30196 0x106426184c4813f 0x287a261c48510da 0x27c079853318a6))) (q (q (w 0x1384145860a898b 0xef45cf8c5b0312 0x39c62e81a11356 0x2d343e8886d0826) (w 0x3ec2298a0e8517 0x53c0cf80ff0a5e 0xa2c43283e1036a 0x68426284950936)) (q (w 0x2d343e88a9318ba 0x3cc299810d013e 0x2e2a07fc86b0196 0x1bd4432815301c2) (w 0x14cc07f828b964a 0x1f4408681a101e6 0x21ac04f80cb169a 0x21ac065895f0fe2))))) (q (q (q (q (w 0x21c4261879681ff 0x684145449b98a6 0x257c3f88b4d0fa2 0x3fc25081050936) (w 0x43404f895f0fe2 0x21ac07985330196 0x27e065886b167a 0x21d2065cb19155d)) (q (w 0x19744eb40f38ee6 0x2ca435a886e81ff 0x312c4388a1f0c2e 0x13fc557887706a6) (w 0x27c61581650c82 0x1f4404f80f310da 0x6840f081db10ca 0x27c61581650b02))) (q (q (w 0xed40bf410d90da 0x15944368aae8517 0x852086c09f021a 0x101c4b7847f088e) (w 0x1074555892c8937 0x27c615816509fe 0x163423884c390da 0x5942c0856f080e)) (q (w 0x434436809f1856 0x24b420e849a898b 0x21b404f8c2b02ca 0x2bec0cb8af68937) (w 0x18ec2da84b3014a 0x119c3c782150e96 0x65e242847f088e 0x130c43785f91081)))) (q (q (q (w 0x197424d8197083a 0x13fc27e8aaf10ee 0x21b404f8c2b02ca 0x21e443485410c82) (w 0x436262810d0fe2 0xde20cbc9cb1259 0x2f4442044c39386 0x272c24d886f0b16)) (q (w 0x59427f8aaf088a 0x1904436809f1856 0x3ce04f80f3021a 0x3162086c4ff013d) (w 0x30ac27e849b939e 0x43404f80f310da 0x273c3a144c5943e 0x27c079886d1506))) (q (q (w 0x2fcc4ff410d821a 0x4342c6c407085e 0x27c6158165098a 0x27c3b980f310da) (w 0x15440828aae821b 0x30ac0b280f3021a 0x303a04fc09f10da 0x143c4e740f38c06)) (q (w 0x2b8a086c581020b 0x19cc35844c581ea 0x104c23886348a1f 0x19362488ab88b1f) (w 0x180c35686910c69 0x1a0e27286828d6b 0x152c5ed46e98d32 0x10e412585d68e97))))))) (q (q (q (q (q (q (w 0x1dce23480708ec7 0x25ba3bcc1390a39 0x41c41a47978b0e 0x1ebe29c8c2e8f3b) (w 0x2afa3f8c54b15c9 0x26b2418c3a10a96 0xd4c44848418c2a 0x14e44da8c1a90c7)) (q (w 0x121c24a845890d3 0x21b61cd86a290d7 0x2acc20f84dd12e9 0x21c632182ec90df) (w 0x2f7243cc7451835 0xe741f4494986a6 0xc3c350494f869a 0x306a187c39d07d2))) (q (q (w 0x1b024acc39514ae 0x104a4afc13d0282 0x2d024b4c5650ac2 0xd2c1f4496f8a76) (w 0x15a4543434b871e 0x26d625389fa935b 0x270e15882b30401 0x12124f5c4471275)) (q (w 0xaac43048419082 0xa8c43949f78c2a 0x27dc44648738046 0x22242d988730c7a) (w 0x10bc21c8435090a 0x25d4152863c93ef 0x10bc21c8409110e 0x2184309888d086a)))) (q (q (q (w 0x319a4fbc9f70c36 0x27fc27184e509ba 0xaac2da49fb881a 0x222430c8861090a) (w 0x283e10a888b0c2e 0x104c23382a50c75 0x24c41a8a0f13f6 0x221c23f848500b6)) (q (w 0x223430c886113ee 0x18724fdc88b0c22 0x218230ec65d0a72 0x162c30d85eb053a) (w 0x18d431d85c31112 0x283c2fc8c0e941f 0x21f2507c9fb110e 0x7140e387b1177a))) (q (q (w 0x1a242db894d0fa6 0x187434e879f1282 0x187632e88870a72 0x224c30e8aaf1105) (w 0x221c2f985f90bee 0x21f230ec88f13f6 0x7840d087d310a6 0x220c3f985810a02)) (q (w 0x214e29985390a82 0xd5401980df0231 0xbac37b80ef16de 0x12d418584f517ca) (w 0x191432384b3096e 0x1bf438686d703e6 0x1f4c5d687690ed6 0x221c557850108b6))))) (q (q (q (q (w 0x9e4442883310fe 0xce32e86a10d3a 0xe543d882d910f9 0xc2c5f282eb091a) (w 0x191432384b7096a 0x1da437e870d03e6 0x220c2ba8461175a 0x214c34e86a10066)) (q (w 0x26fc518879b1362 0x1e4439986e30d9a 0x1a243c987890f16 0x1764442887f0cba) (w 0x16dc447861f13f6 0x167c31d82af0c6a 0x283c448861d1556 0x11fa019c9f7110e))) (q (q (w 0x224c63b874308ca 0x27ec4438a0f0066 0x46622389ca8067 0x204c43d81b11835) (w 0x2202175c3df07ae 0xce4fd8033158e 0x194415285e30c75 0x111c20984e509ba)) (q (w 0x27dc443847f090a 0x186c43089fb0066 0x2e0c20943559112 0xcc1aa8587178a) (w 0xce4fd89f7110e 0x46630981191111 0x290439582eb1125 0x6c44c185e3125e)))) (q (q (q (w 0x21f443d85b5057e 0x22241e883d70556 0x1cc36788810c26 0x1854430808b0f62) (w 0x11fc24288411026 0xcc44681190826 0xce44389f713f6 0x21a208cc3df1025)) (q (w 0x21f444981c9056a 0xf4c536886110f6 0x1b3c44083df07b2 0x220c3d8841309ca) (w 0x27dc24e84a10926 0x221c0198aa50912 0xd561ef886085d7 0xbae175888d0c2a))) (q (q (w 0x2bda230c4f702c9 0x1bcc2be44b581de 0x1ec40d9857b0eba 0x2f122bac4890942) (w 0x1cc4ba457d8b0e 0x27b4379887b1306 0x6cc56088610eba 0x125444687b10c2a)) (q (w 0x104c4b9849308da 0x204c01989f7110e 0x1854430461d85d6 0x124c41a888d0126) (w 0x25d4209805701aa 0x1b3c228896d0a5e 0x221c0198aa513ee 0x59430e88828c8b)))))) (q (q (q (q (q (w 0x19144408033110e 0x50c25a8b0c8c3b 0xf5c43e887b036a 0x1854444886107a2) (w 0x1374244888d0c26 0x220430e84f71106 0xcc17588130c8a 0x1a8405f88708daf)) (q (w 0xaec15e8afd1656 0xc3c0a18395126a 0xf5c43e887b1836 0x14e40d9888507a2) (w 0x186c2ba8888861f 0x1e6c1878861159a 0x1d743aa87330de6 0x1ec444981b30af6))) (q (q (w 0x220c36b84a114da 0x187427284dd09ee 0xbac40986451102 0x221c0198aa50912) (w 0xddc584821485d7 0x1ac4316838d0b5e 0x21ec44981431482 0x218455283d7061e)) (q (w 0x139430b88890c32 0x27dc249841309ba 0x1b343798733110e 0x15ec3aa879b0eba) (w 0x220c25087b10366 0x222c308888d093a 0xc3e019848905d6 0x170c448865d0d11)))) (q (q (q (w 0x223c10a85af0b6e 0x185c4448611111a 0xc3c08c45759116 0xbac445861910c2) (w 0x13d4085879c8233 0x18644308a9b08a6 0x2234249841309ba 0x221c4fb80330c22)) (q (w 0xbac44581191102 0x94c1bd887a861f 0x16cc31982ad07ae 0x34c16f88350452) (w 0x14b432a84790266 0x18b4520461d8a52 0x8542ba85af1126 0x1b3430c88610c3a))) (q (q (w 0x15ec3ab89410eba 0x1ec418788130366 0x122424e88830942 0x139426e81191102) (w 0x22244fb84930826 0x222c308888d0c2e 0x221c0198aa505d6 0xc3e04784868067)) (q (w 0x464440803308a6 0xbac445861910c2 0x46620e88888067 0x462175c3150d61) (w 0x18ea08cc88b0c2e 0x124c2fc85ed053a 0x184c30d888d10c2 0xcc20e84471112))))) (q (q (q (q (w 0x14e41ca89488aeb 0xf5c449887d10f6 0x22344308c7707a2 0x2244309861b035e) (w 0x303c44488830fa6 0xcc20e8aaf129a 0x15d420986cf1102 0xd522bac88713ee)) (q (w 0xcc20e88890c36 0x14a21aac5751026 0x4622bac52f01aa 0x2ae2019c03306aa) (w 0x2aba08cc5091822 0x25424243558bf2 0x191623184588c3b 0x1b5e2bb89c10a35))) (q (q (w 0x6223b4c49f0b01 0x62063c185018e 0x66059824f087a 0x1dae14182850d65) (w 0x2dea3cec2450461 0x104a3d8cbc10b0e 0x19bc32948338872 0xa0c31d483585e6)) (q (w 0x60c14380709083 0x4dc0c848538302 0x21c60df87ec90c3 0x221e20f80870909) (w 0x14aa4a4c9e30a59 0x11fc2438aa500ae 0x126423f49c188a6 0xa0c11882ac93db)))) (q (q (q (w 0x29424fbc3c30412 0x16bc2da85b7042e 0x8241618a1493f7 0x11fc5538992941f) (w 0x276e4ed83ec9327 0x310a515c0cf03f1 0x2946298852f09be 0x1964328831705f9)) (q (w 0x25e6265897894af 0x1212322c6450909 0x131c32c499f933e 0x194418b86589507) (w 0xbf432c4a87898e 0x2ada543c4c7150e 0xd0c4ed4a919552 0x16d4122822c93b7))) (q (q (w 0x5340cf4a938b5e 0xe4c0de83ea9537 0x2b3626e8ab2956f 0x28b2527c15d149d) (w 0x2b2c5484acf8122 0x17c44b385e89523 0x2b8e21c85b292cf 0x16d2572c1070f9d)) (q (w 0x10b45284b09883a 0x2a4a216c4870906 0x11442f84b13883a 0x19265178648962b) (w 0x10fc517c5f30bd9 0x2c9650c8902963f 0x120c20b846b0961 0xb9c19544b1890e)))))))) (q (q (q (q (q (q (q (w 0x16645a188f2964f 0x267c57b4b2b8b2e 0x25d24cfc41d152e 0x16ca59dc4dd09de) (w 0x18d447d4b3d883a 0x2a4423b85990b36 0xb6a5a6c53109ea 0x942da4b678942)) (q (w 0x11f44b34b6f8046 0x2de615a8c1a96eb 0x2f8a517c253145d 0x13044a44b7b8912) (w 0x10c42424b858826 0x16c2218c49914ea 0x10645714a758b86 0x2e1e20c89ce95c7))) (q (q (w 0x18d25c5ca1b1845 0x20cc34c4b998b9a 0x20ce17e83130426 0xc542f7838305f9) (w 0x17f435686af08ca 0x148c1c185ee973f 0x303a1c1c6ad0d5e 0x194c32880d7173e)) (q (w 0x14041b345238cd6 0x1abc1c183a9188a 0x8342cd8b2505fa 0x1a1c5e285230426) (w 0x194c32880d7173e 0x18f430743838cd6 0x1a641b38209048e 0x143420989730872)))) (q (q (q (w 0xf342f585f10b36 0xe0c4198385106a 0x2f14329865101ae 0x17ac23385f086cf) (w 0x99c2778a928707 0x1e1c2da43a98006 0x83c13581f70452 0xea406b838505fa)) (q (w 0x82c20385f90ba6 0x35c1c1838505fa 0x18ec2da85d28753 0x9ac277829d054e) (w 0xea42f4844f08c6 0xc4c105820f0d32 0x101c1c1838505fa 0x194c32880d706ce))) (q (q (w 0xd9e03680b28627 0x22c440b81b30f69 0x209c09a8804870b 0x152c2bb43a9914a) (w 0x148e07a8a0c889f 0x104a2f7c5fb0bd5 0x1c39f478798d6 0x20e2419c8ff0016)) (q (w 0x25ce44f800b000e 0x25ca5cfc9b10efd 0x2c39c4973801a 0x20840068821000e) (w 0x2c006883c975b 0xc6a5dac8b5000e 0x18325ddc65310b6 0x2ef631b863d08da))))) (q (q (q (q (w 0x16d23c6c78d0d19 0x161c2d84bcf8b0e 0x1a06540868097a7 0x17aa540c605141d) (w 0x1a0433f4bd78bfe 0x14e429d880a8cff 0x2f7651f863c8d03 0x2f8e44d853b0fe9)) (q (w 0x23825f2c5f70c6d 0x1a0634087fb0a96 0x2fd63e4865d0f89 0x1aba5fbc65d11b9) (w 0x16c54a4c078cd6 0x182e238860a9817 0x289259ac65b1669 0x182c35846818d02))) (q (q (w 0x12ac209460b8d5e 0xb0c5d644ab894a 0x278c2b64a25858a 0x13a45cd846b139e) (w 0x306612e85ee9823 0x1ce2611c1570a5d 0x2eb2615c083010e 0x3002616c2d105ae)) (q (w 0x296a617c409147e 0x2e445364c3189ca 0x30443594b918bee 0x170c31b4c118d5e) (w 0x210630288409867 0x296c2aa8c310d59 0x289c4124c319042 0xde428f843f0bc2)))) (q (q (q (w 0x1d743a986cd137e 0x206c29d81390af2 0x6f424e881d1862 0x1fb41c684890f56) (w 0xec440a88170782 0x181424c8c110776 0x17c0b04a279042 0x289e2508a269863)) (q (w 0x310e33c83ad0d5d 0x311641186171049 0x15cc28c84e30ad9 0x273c40e416b82d6) (w 0x2e6c40d87ed02d6 0x208431e85cd13c6 0x5ae6218c2108e2 0x15da624c8211549))) (q (q (w 0x1f3440b81c718f2 0x1a64286833b06be 0x312e29986791042 0x18bc62581051039) (w 0x11c4624816b055e 0x4164108c211886 0x173c12380f30c7d 0x1a620b5c821154a)) (q (w 0x2084552816b0d4a 0x3cc356416b8b9e 0x208407946a59042 0x26c45f7857a9887) (w 0xabc31b4bef8e62 0x1fb40e08bef07d6 0x310c359838d0766 0x205a1d9c16b0b9e)))))) (q (q (q (q (q (w 0x1ad21d9c3b3079a 0xecc40e8ab90946 0x4145d6816b1042 0x5ae2fb86ae820b) (w 0xece410884f1571 0x25ba251c6910d49 0x1abc1db8817148e 0x206c3f684130c06)) (q (w 0x278c5cd8aa509c6 0x2eb41d9881d0946 0x20842e785cd0d22 0x18d2082c105102a) (w 0x4144108aa51886 0x208435a8c0e8767 0x7244e9857a8947 0x29041c68a3f103a))) (q (q (w 0x10d424488211822 0xb5431887ab102e 0x128e25182af185a 0x208425180f30c6d) (w 0x4161d98105175a 0x41407986790d59 0x104a079c8210766 0xabc49e4105895a)) (q (w 0x128e1df86b08767 0x934352c4390bad 0x185440846b58d2e 0x24f629c881a909f) (w 0x104a4b7c4cb0e71 0x171420949d39436 0x101c3d84a478bf2 0x2fbe3398a470bae)))) (q (q (q (w 0xbc4329885b0cde 0x98c5e08a93175a 0x2084001806104ce 0x252c2c385b5048a) (w 0x8a439c4c43883a 0x1944329826b01ae 0x9aa41ac66f106a 0x35c17987390452)) (q (w 0x2fba179c6510ca6 0x2eb441a82f30cea 0x91441082810bce 0x10744a585870b6a) (w 0xf541354bef9886 0x296c5164c49844e 0x2dbc4108615104e 0x19d462488111526))) (q (q (w 0x16d4621820f05e6 0x25ba625c587083a 0x19cc5a58c4b0452 0x83c41a82f30cea) (w 0x10742c385b51042 0x1ddc39c42f39886 0x1a1241ac0d70eef 0x20d4329885b0d22)) (q (w 0x2eb434d82611886 0x161c2da824505e6 0x2a4a41ac41d1296 0x16d43bb800505f2) (w 0x25be26586588eef 0x209a513ca270c75 0x20b45138c4b8c2a 0x20443bb8659106a))))) (q (q (q (q (w 0x2eb413e825d04c2 0x9146218bef05e6 0x10744a585870b6a 0x8a422a873885e7) (w 0x17dc41386151022 0x17ac2f8841d0b6a 0xbf23bbc58705e6 0x213c107822707ae)) (q (w 0x175c20486850ca6 0x10744a585b5048a 0xe0c307820f104e 0x161c17985eb0eee) (w 0x1ddc2e487868eef 0xe0c20e894b1042 0x2f0a3bbc58705e6 0x17bc5238bad0cea))) (q (q (w 0x16d412288210eee 0xbcc2f5841d1296 0xbd442d47778b0e 0x20842f78a47175a) (w 0x10744a585b5048a 0x1ddc2c382f30bd6 0x102433687968f0f 0x2d2c2e484128f2f)) (q (w 0x19445d685ff0f2e 0x91441080d705ea 0x17ac20e894b0b6a 0x1ddc2c382f30706) (w 0x17fc34247778f0e 0x19cc30745ff975a 0x104c2e485ff041e 0x1e1c3bb865310b6)))) (q (q (q (w 0x91417985eb0706 0x161c20e894b0b6a 0x114424142f39042 0xf1c10783c88bff) (w 0x2e6c1e086b6878f 0x10de21b85d68793 0x14aa35bc9af0d3d 0x2eb22a7c54f089a)) (q (w 0x2ba23bbc3b9076a 0xb3c5d64787880e 0xbcc414479785aa 0x1a642728b8a9023) (w 0x101c2184835977a 0x101c22c892a8863 0x289e0d18c3c909f 0x20725a5c7050e81))) (q (q (w 0x261e4c387ab0392 0x1aca5c5c06d1299 0x15942c04bbd8bfa 0x2fbe30d88889787) (w 0x17b22a9c5531341 0x16024d0c46308da 0x196c190446188c2 0xddc35080db05be)) (q (w 0x1b9c38f879b02e2 0x14cc2bb40db8736 0x30f630c888a82e3 0x2ab233dc67b0825) (w 0x2a9460886b108da 0x7542c04aad886a 0x175621c85d49887 0xca3b9c0550ee5))))))) (q (q (q (q (q (q (w 0x22c37a4c51879e 0xe164c383848deb 0x1d624c3c0891855 0x343f747598ce2) (w 0x2e6624c8b988fdf 0x1632540c2111501 0x166c523458d886a 0x12e61fe84b8948f)) (q (w 0xf22418c1c11061 0x84c28643c98422 0x16ee2c885ba9857 0x283a624cc490671) (w 0x15645f64a0f8422 0x4368807e97db 0x23bc0d4880a80ff 0x25ce44f89728da3))) (q (q (w 0x314e42d86850ca5 0x5825cac0211729 0x14b262ac003000a 0x11442164c578a66) (w 0x16642cd863698b3 0x31760dd87f698b7 0x2fae2d88beb0bad 0x318e049808f0e71)) (q (w 0x2d5a633c0930d75 0xe0c3074c6b8736 0x343af4c6d8bd6 0x31c648180070016) (w 0x18da639c6310bd1 0x19fc62345e58bca 0x15945574c7b8c0a 0x23fc32e890698fb)))) (q (q (q (w 0x197441949039206 0x2c006875f138e 0x7ea481c903000e 0x165c003800b001a) (w 0x31fe00681f4920f 0x224237cc6f90e4d 0x111455747278cba 0x254604989509903)) (q (w 0x17c2641c1590a5d 0x19fc3574c8588aa 0x13d42178aa2990f 0x147459a86a09913) (w 0x322e3098822966b 0x323641482f31049 0x191a647c2e70659 0x42c57246b78d6e))) (q (q (w 0x2c00687ce95cb 0x1f3e3ef80070fbe 0xdea570cae10d61 0x14a409984b30c92) (w 0x1c3b846498a5e 0x324647b800d0016 0x324e006800703ed 0x1a9e34c86a70c6d)) (q (w 0x173c64acaad0c79 0x325264bc20d05aa 0x18ea64ac687164a 0x19dc20986031822) (w 0x1ac43018aa29933 0x32542e68c990d5e 0x1a6264ac687164a 0x242264cc6af0c5e))))) (q (q (q (q (w 0x1fea64dc61b0c32 0x6444c18c9d826a 0x326664c8c94993f 0x1eb2650c5c30055) (w 0x29ac64882cf0c32 0x34005800703ee 0x32642ce8679120e 0x32541678c9707a2)) (q (w 0x1eb61e887ac992b 0x7dc5358c910c32 0x340058007120e 0xedc1dd8687164a) (w 0x19ac34c4b25992a 0x32660a18c9c992f 0x2c9416a85cf0d4d 0x18143d646a7992a))) (q (q (w 0x1864353836306be 0xd7c2fb86051922 0x1cea592c6a706c6 0x186c4794c958c36) (w 0xd7c64a8007193b 0x2a651c6a706c6 0xd7c1b18ca3193a 0xfdc31b4c9d8d4e)) (q (w 0x2c9464e800d0b32 0x1abc353835f06c6 0x2c9464e800d0b3a 0x3284353836306be) (w 0xd8c4838359051a 0xd7c3d686a706be 0x311a1acc6a706c6 0xb3c35386370d26)))) (q (q (q (w 0xd6659283590776 0x1d6c422853b1085 0x34003884487ef 0x14c03846938016) (w 0x1fb2353c1890306 0x1fd23d6c1390286 0x3d43f04b25826e 0x6bc3dd421f843e)) (q (w 0x2c0074c9d8356 0x1a4e47186929947 0x2c00680070e75 0x344194ca591e6) (w 0x329e250863c9067 0x3192654c4c71521 0x131c2968a950872 0x32b609a8a269957))) (q (q (w 0xfa25ebc26117ad 0xcba657c343035a 0x1c7c3638379052a 0x2832658c6eb0dda) (w 0x266a659c2b500f2 0x22ea65ac67d14b6 0x264215cca8b0572 0x2417e47458e8a)) (q (w 0xdbe107836e9323 0x642261c4c30a3d 0x17d2545c14300f2 0x150c39a476d8eda) (w 0x1a3c4a183e6996f 0x32de2a38cb687cf 0x28b2114c2291659 0x14e42bc4a2d810e)))))) (q (q (q (q (q (w 0x32e62288574965b 0x120a65dc4511639 0x1ae265ec08308a6 0x170c34c4cbf827e) (w 0x2ebe37b8bae9983 0x17e4661c4470bd9 0x17e422585ec998b 0x2c6658c8ae8998f)) (q (w 0x2cd63cd89f51669 0x2cb2664c49d0865 0x3e435c4b2d891e 0x33362488ae89997) (w 0xe6c09a854b14b1 0x50c29c8bf094b3 0x33462e38be4999f 0x1de2669cbb913c5))) (q (q (w 0x177c3234cd58a76 0x135626a86688bbf 0x29b2284c50917f1 0x142c25546698cb6) (w 0x19ac3584cd78b02 0x1cac4b08a7899b3 0x1d743668a7899b7 0x2f362288bcc99bb)) (q (w 0x104a66fc4470905 0x338631d8a1b08e2 0x329a671c6f31305 0x8641954ce585b2) (w 0x4ec65f4219868e 0x32fe07b8cca8277 0x16042b2c5651571 0x1af437e81f29997)))) (q (q (q (w 0x19de33b8a5a99cf 0x7cc32384d50c95 0x1af436286fd0f0a 0x2e6c2e28cb489ab) (w 0x1bf635986af0ad2 0x191a65acadd14f9 0x1d8410081f30cc2 0x1f403d86c08cc3)) (q (w 0x33a633886b080fb 0x1602675c5f70c75 0x3382676c1d5095e 0x127431e4ce189c6) (w 0x14e40a18b3499df 0x299c02e842c966b 0x277459a4cf18be2 0xa142f649dd8286))) (q (q (w 0x181c6064b3584fa 0x412303c63b0c7a 0x181e3038105894e 0xde41ba80c10611) (w 0x33ce03580ae981b 0x325c66c84391735 0x33de2c38bca99eb 0x18f267cc4ad14f9)) (q (w 0x2e7267dc5c5095a 0xbe461b4b9d99f2 0x7960f28cd6986f 0x2a2e29c8ad11515) (w 0x202a41ac8350c6d 0x242266bc8070cba 0x1fca50bc981142e 0x1c4417747f3868a))))) (q (q (q (q (w 0x249429c88de8e23 0x33f615a8a6899f3 0x52267fc5c7194d 0x642000c0010dca) (w 0x30438841499262 0xaf41f640c183e2 0x322a388c3410dcb 0xbce501882705e6)) (q (w 0x1a821d1c6f90745 0x1e44d346a18a72 0x180630085ec8df3 0x322e14482831865) (w 0x236a37cc2b50df1 0x10f401f4d018c22 0x2b4e09b8ad2887b 0x18f2681c5cb0b65))) (q (q (w 0x341625085cf05ae 0x1f4e52a88630fa5 0x218e52a8a8d0fad 0x330a546c00b1925) (w 0x14ec5694c938bfa 0x20ce47f883295a7 0x1ee63e485390f71 0x236a49ec93d1059)) (q (w 0xfaa661c805026e 0x1c7c3958379051e 0x644683c6eb125e 0x323664688229a13) (w 0x342e4b0829706f1 0x260c149829712b1 0x25661ca81431a0e 0x34362ca85910d11)))) (q (q (w 0x33ca613cc271175 0xa4438b4cf385a2 0x14e44e347178dda 0x344601c80aa9a1f) (w 0x328e003800d1945 0x344e001800502d1 0x34564968587143d 0x4c268bc4e90305)) (w 0x6d46844d1981ca 0x3424685872a9a13 0x245a685c1b507d6 0x25584aa))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1825580289944514897476308764278790),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,657604719695413264),(12,70427603630808318149271692),(15,109412682498185),(21,8560329705972183711912),(25,1490998),(62,122406174417886809864421391),(63,163421989087055435124835434502),(79,1425454),(96,282270278373146871828672757766),(99,8117414157133615882380),(101,125359426347153),(109,69289822828910869351608530264234631194),(113,64383048328715367900954771),(118,121508719665298),(121,9335174030106943537182),(127,37783396492972694723559456),(130,1085492868750647441),(134,9335174022963675136160),(140,9187564045425740382433),(147,15503417491),(157,117570471193471488694116358),(164,1445673074652561422),(177,981886983952629915),(178,125359426797777),(181,1139544862318485692),(184,193528878342176),(190,7674737343057508827270),(203,131955355631790),(242,1026944424863801489),(244,1013430876196315281),(246,80273610948643),(249,194620672491619),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(266,16242262243),(268,11437526291494759424041),(271,69518842685763405895426071),(274,1044962120432017577),(276,127008761045127),(278,819750800968704134),(279,1035923583082487942),(280,1035927981128999046),(286,1026942225236975816),(298,9150639005139001606187),(300,10994736874783114616842),(301,10994736881380184383498),(309,837765199746654346),(310,1053944578930204810),(325,58337349238422802915295372),(348,8855301942176215605295),(352,2271877479334687806636249575604240),(370,16616688732438838669006218255830958086),(373,1139544860908757171),(374,282280554095039643588122443794),(375,11289920815357093109778),(377,133606770196510),(379,8707921672960638042284),(382,837769598330101906),(383,1089973376620331187),(384,1089971177462849682),(385,1089973376486105234),(386,1089973376620322962),(388,282280554205729115229634494482),(391,111063963394187),(393,9187577560622870315190),(397,1135043461982617785),(399,1044962120431968425),(421,11806208973589042167833),(426,1085497818096632033),(428,139104932995265),(435,62871706577752443885592712),(437,1116998273120780440),(438,11806208971939372072977),(439,1116998273120706712),(447,8265136760399987286172),(449,129207784546474),(450,1008911880251637793),(465,2515266397298923014271456770277404),(468,8855274911783164182555),(473,1950155949793017888),(483,1135012671898730652),(484,9335151509361906786461),(499,4464580475937112916016),(507,67707889381477186628796509),(513,8892199941622528737425),(514,14794739153262386675778),(533,15532626928410053623816),(534,1026941125120966798),(536,1135039612953632910),(537,1121528813870252208),(539,1117024664621293736),(542,1049431081818857606),(545,1486246156249423882),(551,1585335794820972573),(560,125359426863264),(589,626472622208501129055070486728),(593,1139544860908757149),(597,1026944424327389329),(600,8855446083206707806350),(602,15503867927),(604,34458075586179676921987090),(609,27808651491857247890653210),(610,16926990841650492131713038),(616,2892087),(618,4125806661722910743014263376384913609589063714),(624,134705946779861),(644,9187564041576979857568),(646,136904500150425),(647,1139544311153000629),(650,125359158362321),(657,160949132097932079029763121166),(678,1026944424931451080),(679,8302021236950171861131),(681,8412728727934975844506),(683,1026942225773822109),(685,9298240006267967611082),(690,1121521666642124957),(698,120960977551507),(702,133606435250389),(706,1621353595046060072),(708,15705358563),(709,16242229475),(710,139104395935945),(711,72846340947973834312122568),(733,2454431560583041301546289728946210),(734,27808651491841852848709646),(736,13282160193960348811304),(745,1080992019110232232),(746,136355080093864),(747,1117024664621220008),(751,13651113095330942828587),(754,8892389116999019921579),(759,1085496717980573866),(762,13429734148749316948012),(767,129207314808974),(768,1058458625931321514),(771,75264524628591469214933137),(773,9335151511563211866284),(774,1135037413930401964),(775,1135039063399170220),(782,114362498277535),(802,8634058122828555862154),(804,544759813427198308464242081834),(806,136904500322513),(815,1693419988063002680),(816,549957784193497929607120731413282958934050),(818,13724918087124272185396),(819,13724936101522781667380),(820,1139543212648267893),(827,9335174032310597877969),(829,9335156008563756302517),(830,1135043461982863572),(831,9150688575525389566132),(832,1135030266030686301),(833,138554908754100),(834,1135043461982617780),(841,1008905284121591904),(848,14020088509750865256508),(850,136355549880488),(851,544755279439118145865691332752),(858,16108036281),(859,37783212025555599678210098),(860,14351864145614343323654),(861,114359343890567),(862,14315123789751604543522),(863,2312442300355490579888528234397714),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,3481903),(869,3514655),(870,3547451),(871,15772377301),(872,9298167905236373741599),(873,3481873),(875,3579082731498653696032),(877,3350805),(879,3449113),(880,3514649),(881,3547417),(882,11806208971938969419793),(883,3416349),(884,9298280542513306992820),(888,9150593972441799458873),(889,3547423),(890,80274080784430),(891,14647165183078376472610),(892,19647258389713345988182033),(893,1783487032204247086),(894,42041866003515495597525547370872799389),(895,990912324880752787),(896,2150183021712667094620374800023562),(898,3350827),(899,3383599),(900,1013426478418231360),(901,1139543212648112304),(902,3186995),(903,14315123807345938333762),(904,11806208971389213605905),(905,9150666051479402201286),(907,10588683330128273858582),(909,3547447),(910,1121528814205984976),(911,3416379),(914,1711498158918041660),(915,9150404784419448447030),(916,80273610948675),(921,3547457),(922,14942313105852063088706),(923,2028448957264014187361744988487686),(924,711649014735487006),(925,1035908187906162790),(926,15052993570294320398402),(927,1089951383434608754),(929,9335169527061703000269),(930,309517654212968340240143417392),(931,1080959577744744497),(932,2842911),(933,4612208489314503622685),(934,1418702609883824188),(936,1080944184179867760),(940,1139544312226996437),(941,702641815480746012),(943,1116972981198831736),(945,136355549880497),(946,2271889873848535090615370251567138),(948,123709823385745),(949,139102986313901),(950,14905473674646081077292),(952,1053922586415644778),(953,111611974123661),(954,125358487208136),(955,7121294485151041167390),(956,12765561280206010277917),(957,3416435),(958,3449203),(963,125359426707609),(966,4464634536726974890016),(967,5111781311226121239412233716981960),(970,11585118278274758623261),(971,8892199937224012447774),(973,3416445),(974,1049465169229701254),(976,113650833504979998216749088),(978,5903674262249538740366),(982,711654509138894875),(983,37782510941170765541015584),(984,76171292834334579537576138),(988,9298140877039728304144),(999,810742502202212376),(1001,1116992773347090489),(1015,1026919683100868776),(1016,4612122903329129103389),(1017,6715317470896962609180),(1031,11806208973589243494429),(1032,1058472916629209118),(1047,1562802403186180128),(1048,563003284097728541),(1049,1089970077414260850),(1050,623997044324478273213512941740),(1052,837749804301860922),(1054,864771402066083904),(1056,1139543210836074669),(1057,981864992377716826),(1058,1008886590141939808),(1059,7822338331537795268742),(1061,1085489020191482032),(1063,1053962173062168714),(1065,544755278406032920444406988938),(1067,626472622171585122908373622984),(1069,133605831123122),(1071,1135006073687965820),(1072,10551947455322220896270),(1073,1116998270905163831),(1076,309514329630138468605683433504),(1077,70730204169233127588348042),(1078,14020088505352482938909),(1079,125354393059463),(1080,5829873742162616893457),(1081,100067437764751),(1084,309517654212968340240143351840),(1091,13959831687),(1153,76171477310752275358351477),(1155,124806650757288),(1171,126453434687504),(1172,1067478470241165512),(1173,13557637262),(1174,16108011694),(1175,3383583),(1176,2629919),(1177,1445673074652561430),(1178,10551947470165694996502),(1179,6420237140058287759494),(1180,129206374768782),(1181,112713499271313),(1182,9298140884736309698590),(1183,1292568830941724704),(1184,3449209),(1185,3088705),(1186,36574286156377732283760672),(1187,8264979067335235330075),(1188,9335079442422691332250),(1189,1094503917638443206),(1190,15302492313),(1191,11806479223652350337056),(1192,127007150432391),(1193,4464634536726169583648),(1194,1585320400517603359),(1195,8486484160886587252763),(1196,37782289463144991374442527),(1197,1589788262728384526),(1198,3088695),(1199,122407096840658888262115334),(1200,3383611),(1201,2892091),(1202,8855148803293056737310),(1203,8670987639222433071242),(1204,1026944424931295389),(1205,1053969321029140684),(1206,129207382008018),(1207,133605830836371),(1208,133605428519114),(1209,837768498281513018),(1210,125358554267790),(1211,125358554357905),(1212,133605830647955),(1213,8855419025868775497821),(1214,8855139778499468304443),(1215,1585329197751148561),(1216,16108011627),(1217,10551947470165694996494),(1218,86441775180659589822799886),(1219,80274080784414),(1220,109411071475728),(1221,1094477525801844870),(1222,123708346867854),(1223,11437526296992653131814),(1224,837769598330101899),(1225,1085492868750590150),(1226,10551974489564368805902),(1227,2629947),(1228,309514328670813196232205615135),(1229,1139543212648366288),(1230,132506990739681),(1231,127008895058062),(1232,129206643695786),(1233,1139547611231568050),(1234,1139543212648317130),(1235,19647258394216945615552526),(1236,3121505),(1237,12952387614),(1238,1139547609218121885),(1239,3121523),(1240,3514721),(1241,2892097),(1242,1139543210634641553),(1243,1292586425543950368),(1244,3121473),(1245,309521584070549411513952895005),(1246,707150362641645626),(1247,3383643),(1248,1026941125658198155),(1249,122105197422654854925770786),(1250,2580767),(1251,1134987379708313724),(1252,1026944424931451089),(1253,15503851722),(1254,1139536065151107225),(1255,1139536065151606984),(1256,139102919434394),(1257,1085492868750606512),(1258,3383607),(1259,4464634519132641361952),(1260,2629943),(1261,19647073926779507122053142),(1262,8458542304514273450104985848602655),(1263,16980418780),(1264,16926990841650492131721238),(1265,1139536064883155144),(1266,16980418748),(1267,32947139632030936394186758),(1268,864778549428609088),(1269,129206375014545),(1270,132504708784326),(1271,1139547611231699122),(1272,1094504467595583658),(1273,9335137994166656278737),(1274,3416411),(1275,313091682872998208164800610350533086134406),(1276,13960290446),(1277,69823804902845401987997718),(1278,1085494517078286505),(1279,1053962173532438726),(1280,120960977617035),(1281,131957100101662),(1282,1134992872366907451),(1283,8486340029205837258813),(1284,8929061886975671803965),(1285,9298212941231439749181),(1286,19647110820264355939139598),(1287,9150670557827942441133),(1288,16309330130),(1289,132505111175335),(1290,74962293209726508034556072),(1291,16108044518),(1292,16711983288),(1293,16174882992),(1294,1080987069159964814),(1295,16108044462),(1296,128657893621807),(1297,128657894260832),(1298,8892141388779454971934),(1299,10551785325185745502233),(1300,1135039063399211180),(1301,98416425255046),(1302,127007552839815),(1303,129206173147179),(1304,3383667),(1305,1116998273120780461),(1306,7084382987553988771984),(1307,37783211921949166198521888),(1308,127008761110663),(1309,13288718417),(1310,37783396497499936804012088),(1311,1085492869623087313),(1312,16980476117),(1313,9298275992726473170974),(1314,3088755),(1315,8892398125847945208020),(1316,92368641532038),(1317,9150639008432972570679),(1318,13651153631026661179442),(1319,8265127720761850642528),(1320,8412701700842472407194),(1321,9298167940976341516444),(1322,1116976274834137143),(1323,8966135548799832473746),(1324,37782510797047329315872797),(1325,132506453704913),(1326,1693419988129865753),(1327,3121467),(1328,129207784136843),(1329,129207314727054),(1330,8264857500385557954656),(1331,129207784038539),(1332,11806461178466844147744),(1333,1139543212648317098),(1334,1139544862318485724),(1335,7084261359569871495198),(1336,13651108582383788974135),(1337,9335079442422691348680),(1338,1121528813870399654),(1339,139104060407989),(1340,11585073225236054728730),(1341,58336906516558436010918024),(1342,1085497268072218825),(1343,114362766680203),(1344,9335169526511208620205),(1345,133605831172274),(1346,129207314825370),(1347,8966135553747634798738),(1348,9335151511563212128460),(1349,309514329630043883116091924497),(1350,1026919682631098536),(1351,127007553298574),(1352,1026941125657837718),(1353,8523413684433464967302),(1354,133605361270938),(1355,15503802510),(1356,13959913611),(1357,5903674262249538699403),(1358,1058469622188753101),(1359,7084252354570109820987),(1360,14094229639),(1361,125359158296776),(1362,15302631633),(1363,16174891209),(1364,120410617782426),(1365,74962293209726508034818248),(1366,139103523446972),(1367,15302664396),(1368,7084401006900703273116),(1369,14094090375),(1370,1013430876397363357),(1371,11806208973588706598929),(1372,136904500322508),(1373,132506252296390),(1374,127007553306825),(1375,3579082717203525926944),(1376,1585329197751205905),(1377,891800697821118603),(1378,1139539913039519898),(1379,129207314809030),(1380,1013430326775750810),(1381,14094508182),(1382,14295416967),(1383,127007552954503),(1384,157786428899360),(1385,3579078195460010385430),(1386,8154158991850325925910),(1387,851282596369686674),(1388,27808651491856696322809878),(1389,1418651476888338446),(1390,127007620407462),(1391,1099011915513651410),(1392,139104597278893),(1393,15503794342),(1394,716155913770188824),(1395,1085497268072095913),(1396,125359426732185),(1397,132505110650929),(1398,13873037025297109024817),(1399,931027632500442595833430671385),(1400,3579028655864109285390),(1401,10551803340134145040406),(1402,5756068777307792465944),(1403,15503868054),(1404,12765709902292852490266),(1405,7674737343058112921744),(1406,3579082731498653351962),(1407,15503376467),(1408,1139539913509396685),(1409,139103993348301),(1410,114362498146449),(1411,1094495670428213395),(1412,15503999142),(1413,5050916748228279694518374927663136),(1414,3579028655864109285398),(1415,1085494518957400233),(1416,1035925232752582790),(1417,1040455770951762054),(1418,129207784661162),(1419,55616491349509745386070151),(1420,1026944420635943057),(1421,13557612625),(1422,13960298631),(1423,129204025663563),(1424,4464580475936844415008),(1425,9298244509318241714379),(1426,6862891406993494630427),(1427,11437499272096421175334),(1428,72846488431799445993488416),(1429,1876070),(1430,106390084321065885076029457),(1431,2515308503280075497729613917339700),(1432,1121523315976364201),(1433,1121529913046130869),(1434,129206173704365),(1435,134156726722611),(1436,1139547611231781084),(1437,15302549646),(1438,15571148966),(1439,1697892797673570336),(1440,3579082717203458818077),(1441,15571149026),(1442,12765561280205473407007),(1443,74961665912330613857763511),(1444,1058466873409683661),(1445,2711851),(1446,986403777451049072),(1447,74962293209726508034793672),(1448,3514715),(1449,4464580475937112916000),(1450,1139544312227045589),(1451,14020088512500852293692),(1452,11584825526706122367002),(1453,123709354016928),(1454,132506990280809),(1455,9335151509363786260680),(1456,27808651491856696255627278),(1457,1288108110657085466),(1458,5132046386646391757549858316468368),(1459,72845492235592665281167528),(1460,37782916796576829731733536),(1461,127007687368839),(1462,1711498158918238300),(1463,127008760782983),(1464,1292568831210225696),(1465,284744042757759830836367278102),(1466,71032730726999372837544074),(1467,1139544860908806301),(1468,96718677547955175890878481),(1469,9530122315),(1470,9298240006267967594700),(1471,13318999627365622546498),(1472,129207784571019),(1473,132506923581645),(1474,76473524235186243397812378),(1475,9335092958170382573767),(1476,86749319824808418597928985),(1477,1026907036972097677),(1478,120410079993883),(1479,12765709898993713274909),(1480,1139543212648267957),(1481,3039579),(1482,14094033031),(1483,132506990542953),(1484,136905372827849),(1485,1139536064882999453),(1486,626470506366937860168507170961),(1487,3039585),(1488,127558852468871),(1489,1666456664415027250),(1490,133055538421906),(1491,1139540462862213293),(1492,1139547061408858332),(1493,11806353092076122865689),(1494,810742502202261534),(1495,2271899778577775211286597128749090),(1496,132506655146185),(1497,136904701657289),(1498,864790096045736000),(1499,132506990485703),(1500,132506990485680),(1501,9298276039463032791218),(1502,1139539913106628796),(1503,623996742166823858302160109778),(1504,1094504467595583690),(1505,1013424279126278301),(1506,16309305557),(1507,139104530219221),(1508,1139544311555596466),(1509,1139544311555612853),(1510,1058466873409265821),(1511,1094503917571063974),(1512,1085496717980950733),(1513,1094503917638443174),(1514,68915893012521213693763723),(1515,1139539913509134509),(1516,209463475404832),(1517,4612208489316651335712),(1518,8892375604000980631728),(1519,1085494517883805879),(1520,133606435250377),(1521,8264979100320718872634),(1522,1139543212648366256),(1523,851282595832750218),(1524,1058466873409224843),(1525,9150666051479267508390),(1526,1139539913039519931),(1527,126456051449903),(1528,29319845686869884500394006),(1529,139104396075209),(1530,9298248963432396005392),(1531,8929205985121787617370),(1532,8892357587952868163744),(1533,777500098112323837167787278395),(1534,1085492869623152800),(1535,125359426871515),(1536,9298244509318174605513),(1537,10588994098295986184221),(1538,139103523578077),(1539,1139547611231781052),(1540,1085496718383489169),(1541,1094495116310208651),(1542,52174511276858908223245567086349860904),(1543,16711975116),(1544,9335115476167445512380),(1545,1139539913106604205),(1546,1139540462862180509),(1547,11806479192865622130720),(1548,1085496717980590253),(1549,11806479192865622065184),(1550,1139540462862344349),(1551,1139544860908806325),(1552,1139547609687875765),(1553,990912328102027403),(1554,1139539913106366621),(1555,76473228997194221915807808),(1556,7084346957107501006992),(1557,136902889349273),(1558,8892141388778314014750),(1559,76171219020334487710736585),(1560,7490215850328657715346),(1561,1121528814205984944),(1562,960671696029296940649682370594),(1563,1094498968963309715),(1564,8892393620597372199057),(1565,5050916748228279694518374927654944),(1566,128655074705455),(1567,1139547611231715547),(1568,53199119357155448965939336),(1569,1013430876397363345),(1570,128658296782878),(1571,1139544862318100653),(1572,571983915489858026226276548746),(1573,131951998918686),(1574,1139544861982884049),(1575,8412701696994047139994),(1576,1581110),(1577,9298276039463032750258),(1578,837756402579759239),(1579,120410617364573),(1580,1058471271455735950),(1581,16175112368),(1582,7084252339176946802713),(1583,133606435152026),(1584,819750800968704143),(1585,788216806007496734),(1586,125359158288584),(1587,114360954577031),(1588,129206576070795),(1589,114852565094406981989916701),(1590,9298240006267967209642),(1591,136905372786893),(1592,1116991675178483832),(1593,8892389113699277291697),(1594,129206576586950),(1595,1139543212648333516),(1596,1589806406348177440),(1597,76473708765689468830515373),(1598,125359426871453),(1599,68915413320611904489603206),(1600,125359426855115),(1601,990912328102273181),(1602,129207784259723),(1603,9335169527061367193780),(1604,1026942225169875094),(1605,1121528813870096557),(1606,711631420401696798),(1607,11437499272096421175318),(1608,1053941280395296874),(1609,139103993176234),(1610,1035908187906162735),(1611,1139547611231748280),(1612,981870484633411611),(1613,15705358383),(1614,1008885483583037465),(1615,86446239585456102966550542),(1616,75264524642109965081100456),(1617,8412526040113757683728),(1618,1035926881885814886),(1619,132506721845393),(1620,1094500068474699926),(1621,1094502817858281626),(1622,10551803352778528759833),(1623,11806208974138932191257),(1624,710595718614070529746301829142),(1625,19647110815760756311769105),(1626,1085497268072161446),(1627,122408351372412926619615298),(1628,129207382007955),(1629,129207314808967),(1630,120410483073163),(1631,117570471175457090184601610),(1632,1121530463808970936),(1633,8855419025868774957083),(1634,132506923409578),(1635,1085496717511073962),(1636,1121528813870391472),(1637,9187505493131415257245),(1638,125359426773145),(1639,309514329630138465305336471574),(1640,9335137998015349260457),(1641,76473450484243694521901232),(1642,12765583798204147130397),(1643,9298248970029465772060),(1644,1139547611231649980),(1645,11843327642267988451354),(1646,13023919262985399754778),(1647,129206576586894),(1648,1085492869354619056),(1649,15975290227836303171598),(1650,132506721984657),(1651,262474119626695491017844785186),(1652,1139544311153205436),(1653,1139543212648169648),(1654,1085491220019667089),(1655,132506722246832),(1656,8670996659618042167435),(1657,72845455256526777952116878),(1658,76473745663674069051441309),(1659,9335147005214604058805),(1660,9298276025712023183453),(1661,1085494517279621265),(1662,96718529974000387191210001),(1663,1085494515601842321),(1664,131956025942106),(1665,1121523314097201318),(1666,136905372278929),(1667,86742825904327641916506138),(1668,240180014879807538118283968526),(1669,240180014879807538669113565210),(1670,25233924197),(1671,76167713706561583562072155),(1672,53198971783200660266270860),(1673,981886983952621703),(1674,133606770761902),(1675,74054565611136138632970388),(1676,55617266144289887205113992)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573325,get4 s2573325 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573325 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x342668482931a15 0x4c267fc2d719fd 0x7243d44d0b8072 0x8ac0fd4d1b8382) (w 0x2a940c04d1d8b12 0x1fce3f988089a3f 0x2c003800d0eb5 0x1c00687509a43)) (q (w 0x14e446c4d238016 0xa1c0c04d259232 0x51c3604287878a 0x19bc34c4145828a) (w 0xf160d487f6828f 0x2a3234cc53b0fed 0x6a43fa427d84fa 0x14ec4db88609a4f))) (q (q (w 0x6a40d987a89a53 0x1b46368882c9a57 0x34b645589831059 0x21c669588710f55) (w 0x2a2a695c1a50ff9 0x6bc3eb4a8b8366 0x71c3e64d2f836a 0xefc5da4d31836a)) (q (w 0x2c00388429a67 0x6a43e54d35801a 0x6ec3f64d37835e 0x2b9a0ddcd370f9a) (w 0x23ec6914d378bee 0x34d646a8d349a47 0x20223dec7bd1945 0xb646914ca38a96)))) (q (q (q (w 0x328c4924d39859a 0x6cc0e287cc9947 0x1eac0d787a69a77 0xb341fc4d3b9a76) (w 0xed44194d3d83ba 0x350622889669a7f 0x350e1dc83b51a69 0xc6a6a2c5f705ed)) (q (w 0x1384342431b89c2 0x352623280629a8f 0x34f2696cd2d11c1 0x50c4704d3d8772) (w 0x119c31d4d4b9156 0xb646a6c96b1396 0x103428b4d4f8942 0x42408781fa9aa3))) (q (q (w 0x2f561dc8bd49aa7 0x167c20e8b2b0e25 0x355e233852e9aab 0x31fa6acc5990b5d) (w 0x145a63fc00b000e 0x25d26adc4f5085e 0x2f8c44c4d5d883a 0x7760ee818297c7)) (q (w 0x357e0ec8bd507f1 0x1fea6b0c43f1395 0x272a6b1caf3126a 0x7dc2f84d6588a2) (w 0x1ffe3ff8d209acf 0xae2631c09518c5 0x40457242b9851a 0x32ae2cc8caa95cb))))) (q (q (q (q (w 0x30ba690c2d31a71 0x316c50a4c2f8816 0x31ee1078c7a942b 0x1be25d7c593175d) (w 0x6c465946f98362 0x29660d48a589967 0x181a0f8c1f105c9 0x316c41a42e58422)) (q (w 0x1e1e20587868c0f 0x33823a2c3950e89 0xb44172483598b6 0x2b4e0d48ad285cb) (w 0x34a23f8c1c10fe1 0x2e945ca4ce18352 0x2a361408a8c9a53 0x1f3269cc1ab0f51))) (q (q (w 0x68c4054af595ea 0x68c4024d69905a 0xed43494d6b904e 0x35be1da83f89adb) (w 0x34e657a81a31a71 0x235a6b8c50b17f1 0x16026b9c8010272 0x185c4864d758aa2)) (q (w 0x185c4884d77922a 0x150466b4d799232 0x1a7c5fb86a30d3e 0x1eec695881c97ef) (w 0x185c4504d2b90e2 0x185c4014d7b9146 0x185c46c4d7d9002 0x1e43e04d7f91ae)))) (q (q (q (w 0x35ae6b587e49b03 0x120a6c1c1a30ff9 0x1de214fc5ed053e 0x25844df8377166e) (w 0x361606d86ea8ef3 0x361e3f381a3100d 0x2182635c54118d5 0x22643fa87b300f2)) (q (w 0x1fb40db87aa9b13 0x228257acd3915ea 0x239269cc8a50c26 0x25b26c5c8e90c26) (w 0x14ec46f4d8d8a66 0x1eb464c881a9b1f 0x36266c488149b23 0xfe26c9c1b31581))) (q (q (w 0x184c4874d9585a6 0x7dc6364d97923a 0x19542728d5a98db 0x356e26582f90212) (w 0x36666978d31102d 0x8ba0e2c1c50f69 0xc6c6a383390416 0x1d44309873a8637)) (q (w 0x366e1ed892c9a8f 0xcd46cec4e90ca9 0x1a826cfcc890ae2 0x15d25ecc53917b2) (w 0x208a6d0c4510ab6 0x55c6274da387ba 0x369e084883c9b4b 0x274620b89d10825)))))) (q (q (q (q (q (w 0x1f5a6d4c08318d1 0x75c0984dab838a 0xf1440b4dad81c2 0x32166428a16878b) (w 0x1e826d7c4bd0ca9 0x1d743ab87331282 0x18ac3138b208f43 0x22ba3d0c7a10af6)) (q (w 0x6d43f646998d32 0xf161e28b218382 0x208a6d8c55d0a59 0x4c26d9c8b7036a) (w 0x6d439c4a499492 0xec0564db5907a 0x22dc30b88b89b6f 0x29fe0308a7e9b73))) (q (q (w 0x36ee39d86170ee1 0x1b926decc9b013d 0x215c20946e586a2 0x36fe1ed8dbc90af) (w 0x27c6e0c61b1141 0xa3c1598c0c9b87 0xe5460d83e90562 0x23c445b87330d9a)) (q (w 0x14e42bb861b0eba 0x30364ac8da28563 0xf3c04f861b116e 0x24426d1c3d51b86) (w 0x368c04f8dc58c36 0x29fc4958c109b47 0x34242f6838d00b2 0x23cc411814308aa)))) (q (q (q (w 0x17dc1ee861b116e 0xf3c04f8d9b1b46 0xf6c1ea8dbf1b86 0x25be17c896e9a13) (w 0x3514535827f18f5 0x19741ca8bd89b47 0x228460689109b8f 0x162c6d1861b116e)) (q (w 0x36f41e783d5013e 0x29ac6294c0d9b36 0x7ec0fb820703f2 0x2d3e2fc8b4e9b93) (w 0x356c508894d0a0a 0x30346e484cb1423 0x34246cd85731b7a 0x103c2338aaa981b))) (q (q (w 0x34264ff847f080e 0x20e439f8dc7138d 0x10fc58d4d5b907a 0x103424988569637) (w 0x30361ed8c0c9b8f 0x235c6e5c61b013d 0x30346e7c3db1b9b 0x9141268338981b)) (q (w 0x2f962fb8be5142a 0x2f6a588c3391622 0x1aac6694dd18cba 0x334e30d88b68d57) (w 0x115c64a4dd3813e 0x115e296852f0992 0x24446eac3951ba1 0x14cc30d88a1121a))))) (q (q (q (q (w 0x374c04f8dbd08ae 0xf6c1e78c0d07aa 0xbae18b82ea88af 0x366c04f8da31935) (w 0xf6c22b83d50b16 0x27c62f8c9a862f 0xc5e1ed8c0d062e 0x1fda22bcd5b1085)) (q (w 0x27a421c8c10a96 0x298418b4c0d87b6 0xbb26adcdbf0b16 0xde41a88dd784e2) (w 0x1ccc36683e906ee 0x37442ca86630eba 0xe5429c8bd90aee 0x186c6064dd98f5e))) (q (q (w 0x22826eec8b71bb7 0x37661918dd91bb6 0x37746ec8ddb1221 0x356c22b80b50266) (w 0x373c18b83cf07aa 0x162c2288d6688af 0x210c1cd8dd09ab7 0x225445e88c10fee)) (q (w 0x1d2e1d0874a9087 0x1fd45028d8d17b5 0x2d64176474b8e96 0x1d741a88a590d9a) (w 0x20c43f88829114e 0x198c32e83a1089e 0xbb63a5859519ae 0x94c2bb896306f1)))) (q (q (q (w 0x11444b685f10a66 0x210c17688ab140a 0x2d406a815b02a6 0x162c53081331ab6) (w 0xc8c6df83d508ae 0x1d72176c317079e 0xf6c6d143b38766 0x366c176858b1b7e)) (q (w 0xac46e242ed87aa 0x17dc6e68dc30646 0x372402f805d0bda 0x36fc1ea809f0c82) (w 0xf3c6cd831705da 0xac406a8a108563 0x36fc6cd83170ae6 0x14a2158c3db05da))) (q (q (w 0x17dc2fc84c71b3e 0x55c53085ed0b2e 0x15cc6e4805f00ba 0xbb46df8d9b062e) (w 0x149459a44578562 0x2f9412389070ed6 0x195418d86731622 0x34c06680d512f2)) (q (w 0x36fc18b8d9b08ae 0xac61ed82b105da 0xbb60e481c70f4d 0x27c1ee861b1b65) (w 0x36a2158c2b1079e 0x7043ad43178942 0x115e0a98db48637 0x346c3fb81bf0f69))))))) (q (q (q (q (q (q (w 0xac61ed82b0837f 0x32f2292c4a10909 0x186c43b46638942 0x1d2e1ed82b1121e) (w 0x1ac23b5c1091951 0x2b1a1e1cae10786 0x162a418c45114a2 0x114453189670842)) (q (w 0x133c55948438006 0x34a2267c005159a 0x17f45af4877800a 0x1ad419c4963880e) (w 0x2846584864f0b66 0x121252cc6711b5d 0x13f442b4b1180b6 0x16645914b5989ee))) (q (q (w 0x13fc5ac478f8f1e 0x166c31a4b59893a 0x35643894b5f8b32 0x2f960468c688e27) (w 0x2aaa634c447155d 0x13f463489cb06aa 0x335e15485f0997b 0x346e4e5846512d5)) (q (w 0x273a694c95d191d 0x6f43d34d59882e 0x6e40e187a89ab7 0x367e046819e9b1b) (w 0x31b26adcd5b0f95 0x80c5f54c6d840a 0x2b3c0fd8acf03ea 0xe8432e8a369b5f)))) (q (q (q (w 0x31b60fd8c6c9b87 0x17fa5f4c15d17d1 0x178c23f4dcd8332 0x374647d84129b9f) (w 0x356a6ecc46d0bd1 0x218c43e4d5b9b1a 0x6c40d387a89b1b 0x376e0a1851c8f53)) (q (w 0x34ec3ee8c9d1039 0x239c0da88b8993b 0x68c40b4d3b904a 0x1f2a0d1c7f70fae) (w 0x71c3f14ddd835a 0x25646064ddf9172 0x32bc07a89329bc3 0x1f740e187ba9267))) (q (q (w 0x11ac42542ed85da 0x378e1e8809e9097 0x379623584711555 0x379e2328b351095) (w 0x37a61a3821b065d 0x1bac4eec71f13b9 0x11ac23980189bd7 0x332e0f08cca88e7)) (q (w 0x20be0da882f1689 0x27a6eec1a71bb9 0xa7404f4ded87be 0x2444309891e9bdf) (w 0x8342cc802a9be3 0x377c4734df38b2e 0x4e41c984c29bbf 0x1ff40d3881c9beb))))) (q (q (q (q (w 0xdfa1e2c3c51162 0x36ac458437f880e 0x30445554dab85da 0x37e63d683769bef) (w 0xfb24bec97d1175 0x2cdc28e4dfb8fa6 0x1d7436687ad1bf2 0x1de259bc753137e)) (q (w 0x184445247798272 0x6e43f64df99146 0x68e0d18ddd0f9a 0x1fd440a8c031b11) (w 0x3672601c8991156 0x88c6814d8989be 0x340e090817e8447 0x1eaa6cecbe10825))) (q (q (w 0x20aa6eec7ed037a 0x37da6fec8ed036a 0x37726fbc9e50bee 0x297c3ca47a98f52) (w 0x297c5ab479598d6 0x85c1564c6b86ee 0x64c19782af00e6 0x1ccc379871b07da)) (q (w 0x173c1b186e89bbb 0x18ea374c3590416 0x228259ac5fb166a 0x14726ffc8010736) (w 0x2c92700c6eb13ea 0x272a592c18f126a 0x12546074e03888a 0x248a703c9cb1c0b)))) (q (q (q (w 0x27a704c733182e 0xf4445e4e0b87ae 0x383e1e988bc9c1b 0x305a708c9b30af5) (w 0x2ada709c9831262 0x121255bc1350292 0x4d40c84e158106 0x136405c87369c2f)) (q (w 0x38662648af68e6f 0x10ca70dc5cd0c79 0xdb2142c71d050a 0x1cc4cf4e119c22) (w 0x4ec365818e9c3b 0x45c05c818e9c3f 0x2240cf40b981e2 0x7243e2814b01e3))) (q (q (w 0x20a40d081c1100e 0x20439f4e21836a 0x2e2c0564e23810a 0x246a5c5c8ff0942) (w 0xd45c58e258c2a 0x388c0cf814d0e7e 0x1f141ef88751c42 0x1f9c0e088070392)) (q (w 0x6840da8829038e 0x71c41487e70202 0x383e7078b8b836a 0xed40bc8a7b1065) (w 0xb4c4194a7b8772 0x48407280ab1a7a 0xb64712411f823e 0x4946af4121917a)))))) (q (q (q (q (q (w 0x21d409080ab0072 0x23fc03380571c1a 0x4863e287e7117a 0x622092c35d1065) (w 0x23fc08f80ad154a 0x3836309890c9abf 0x20cc61587630b66 0x1ac16c82d31236)) (q (w 0x4923b1c80700da 0x1d8c1fc812586c2 0xa453d8d5f00d6 0x1cfc01080270036) (w 0x1f9c45e80cd0242 0x1cfa00dc8070f8a 0x19c081802981fa 0xb4c6884121900e))) (q (q (w 0x5fc1dc83b51066 0x47e4038121023e 0x347c06280830e7d 0x48601088ff0166) (w 0xe409080510051 0x841fc83b51066 0x3941454029824a 0xa405082d31066)) (q (w 0xee46818d3c8053 0x6c08f802900d6 0x6a43f387c5100e 0x383c41481af0366) (w 0x6e5c588bd0342 0x13ac09485150165 0xee469e818502fe 0xa647f82cd00d6)))) (q (q (q (w 0xb4c01c89770165 0x23fc07380e51066 0xe469f40518052 0x494028813102fe) (w 0x365441940518052 0x28609280e502f6 0xe40538d6f1065 0x49402880a10262)) (q (w 0x6a43e288070052 0x6841e988290366 0xa600d8b8b117a 0x5d41fc80a70261) (w 0x2a94059405182f2 0x23fc0c4812f0143 0x1ac1dc8d3d025a 0x342c419411f859a))) (q (q (w 0x48609283b502ee 0x28c0548c650905 0x39409881890076 0x4841fc82d31066) (w 0x201c08f812500a2 0x23fc0d981a90f8a 0x6c5c588bd0342 0xf4c414401b8052)) (q (w 0x2e2c45e801b0053 0x1f9c0d780288037 0x6e5c588bd0036 0x6c47588ff0195) (w 0x1f140d580288077 0xa201dc7e70076 0xa201dc03b1b0e 0x20d416c87c5034a))))) (q (q (q (q (w 0x23fc2c08969100e 0x6c47581a10f0e 0x142c51f40298076 0x6c47588ff0052) (w 0x185443a40298076 0x14648d83d10077 0x14444e740298052 0x6c47588ff023f)) (q (w 0x201c28889688243 0x6c47588ff037a 0x4963e28029117a 0x69c41483df0075) (w 0x23ac47f8b19100e 0x49401488bd0036 0x16dc1a283e682eb 0x18ec31a888f055e))) (q (q (w 0x2484574847107ba 0x248c25783a10a26 0x201c0d388290242 0x23ac0ba891b1632) (w 0xa445e88ff0036 0x2e5c3474121824a 0x2ca092c72f1282 0x3332095c1810256)) (q (w 0x160400d88eb11fe 0x48400d88eb0342 0x12ac2178b048243 0x23ac47f856112d2) (w 0x1f140d688290036 0x1f9c0dc88070386 0x5d601488bd0242 0x20a40ba8ced1c49)))) (q (q (q (w 0x1f1400d88eb035a 0x22f409087e70386 0x6b44148ded0052 0xa445e81210fce) (w 0x19c0a681808037 0x4863c186668053 0x303a0bac6191229 0x2a944e5417991fe)) (q (w 0x88a1f3c8ff0517 0x19e4419803b083a 0x304c0bc85fd0d5a 0x1c742498c76895f) (w 0xf9c25744eb8bee 0xf9e47f84eb1236 0x2b1a257c0930e7d 0xf9a275c435085e))) (q (q (w 0x16d20bcc179088e 0x41c41e43e7844e 0x1d2429045158216 0x4662e181188ac3) (w 0x27fa341c20b0d05 0x1f4c6c64749970e 0x29ee2b187428ec7 0x7560ea84ab0b01)) (q (w 0x30525c3c3dd1119 0x15844c14b8b8c0a 0xf7c6de4b978286 0x27164e283789827) (w 0x22c444d880f0ff9 0x358c5928898982b 0x16762ce8676964b 0x304233bc61711cd)))))))) (q (q (q (q (q (q (q (w 0x6b44ed4c2b8bee 0x6b44994d0381ea 0x110c5a582589267 0x342e250863a9697) (w 0x1e1e3c389691ae1 0x18f2688c5390aed 0x129c0594d3f8b8e 0x3840c044a780da)) (q (w 0x51e1af81469abf 0x15e20e9c1d31399 0x47c0f24d63891e 0xc2e18586be823f) (w 0x182a35fc53b0a3d 0x2f72305c20f0cf2 0x19e64e7855f0b8a 0x1e1a11dc23b0ec9))) (q (q (w 0x16dc4a2476583b6 0x1e1e31d8635055e 0x147a4a2c8730909 0xde22edc6a30bb6) (w 0x21b61cd886d145e 0x28be395878915dd 0x160235fc1390d7d 0x12343874aef906a)) (q (w 0x10bc6324bdd8916 0x147a6b7c483090a 0x14cc2a888db1986 0x14b26b8c6eb13ea) (w 0x5ba294c5291862 0x4520b7c0dd09a6 0x26e06e816f0136 0x376084810f0ea1)))) (q (q (q (w 0x200a08ac3950985 0x22520b7c9190a82 0x1fd2261c8a9068a 0x134e3f687fb168a) (w 0x1fee46d81431149 0x2852618cd2f1161 0x305a50ac2090c0a 0x23aa697cc8f13b2)) (q (w 0x1074242849f0f42 0x24841a28613121a 0xf4445e808b0036 0x12126c3c3db111e) (w 0x22c47f841d1c0a 0x9b26c3cd871c1a 0xab453f82810bce 0x18f431d841d0f3a))) (q (q (w 0xa064438483090a 0x361c48d84a10596 0x179e04583db07ae 0x121420e890d1b96) (w 0x201c41a8ab48f3b 0x6c1f6880f055e 0xf4c45e83d9114e 0x73c6e68bf6956b)) (q (w 0xe543a285330b02 0xabc0ba85f71246 0x250434785b719de 0x2ad4396872f0f36) (w 0x27c00d8b290be6 0xd141ec88a707be 0xf4c45e83dd111e 0x2ad61ef809f1c4a))))) (q (q (q (q (w 0x2fde1ef8e25013d 0x23740a78451189d 0x23fc2a58539100e 0x361e22889ec99df) (w 0x36361ef8175013d 0x196c3ae8a6d1c11 0x122455289530af6 0x2f3446e4d9591fe)) (q (w 0x26c43518d110a66 0x1cb439888070f36 0x248c1ca8c170fe2 0x365459485f30bee) (w 0xd141ec88a70036 0xf4c45e83dd111e 0x23aa5e6cd8d17ee 0x23ac24e8bcd156a))) (q (q (w 0x245255acbf7179a 0x186c30c890d02f2 0x243408c891482f3 0x27c47f861b0c32) (w 0x46655a892107be 0x33bc46e842f1b0d 0x243448a8b0b0a72 0x248c1ca861b0c32)) (q (w 0x229c1ef809f0036 0x24841e988bd07b2 0x5e408c88eb156a 0x2ad449083df013e) (w 0x4661ef809f1c4a 0x50c56c8b1b17e1 0x3d428287e6956b 0x10641ed888f156a)))) (q (q (q (w 0x18543098875121a 0x2e6c2ae88eb11ba 0x28241ca89230ace 0x464414801b11fe) (w 0x387255ac533114e 0x23fc49a898301de 0x2c2e08c88290036 0x2c2c46e84510515)) (q (w 0x1cac48a890d125e 0x2ad41f586110c26 0xa2e453801b11fe 0x15d454b830f095d) (w 0x24544868451083a 0x1854308861310ea 0x2ef428644af8516 0xd141c687e71242))) (q (q (w 0xfb41f589230686 0x2c2c497872b1836 0x245448683db111e 0x1854308861310ea) (w 0x2374453801b11fe 0x2372145c28b095e 0x23fc099814318b2 0x1f12257c1191052)) (q (w 0xadc15f88750bce 0x22c140428b8516 0xa0625083db0596 0x246c2f3c4a10f39) (w 0x17dc5ce479d8516 0x243448a838d1412 0x260c30d86191a0e 0x2564491879d00e6)))))) (q (q (q (q (q (w 0x20a400d88ff0286 0xa0404f88a70232 0x36a3cec28b1236 0xf1c396833b026a) (w 0x155c60d8745100e 0xabc2f989230a66 0x18d44cd88330aea 0x2cd467f873f194e)) (q (w 0x162c04384190b52 0x35042ff8ac708a2 0x464414801b11fe 0xa0425083e3114e) (w 0x1e7446e81750cc6 0xa2c48d8281013e 0xf1e30c809e81b7 0xd143f3850d1241))) (q (q (w 0x1d1647f83430cc7 0x1e7647f80ef133d 0x248430184930e39 0x2ad61a287451246) (w 0x1e744d38a0d072a 0x464414801b1aee 0x2f3624984329637 0x2fde1a287451242)) (q (w 0x16dc2e1868f1241 0x2fdc19782170b62 0x64c37689410d8e 0x464414801b0f3a) (w 0x246c58d82af1aee 0x2ad41f64b1b842a 0x2c2255ac01b1836 0x11143a2832f042e)))) (q (q (q (w 0x63c46e8133085a 0x23fc49789d51616 0x464414879d0036 0x1c6470f86bc8e8b) (w 0x7c41f4832d071e 0x2ad415782bb17ee 0x1e743a2872b0e22 0x2c6c03b80751aee)) (q (w 0x6c42a88fd119a 0x85448d81191052 0xaac5848d7683e3 0xf1c1ed888f03e2) (w 0xa2c4538215122a 0x1a8a0f8c0db0f8a 0x2edc49185f3072a 0x313c299855d13da))) (q (q (w 0x4d422888070a5e 0x260c0c888dd0266 0x464414801b11fe 0x1cb43cd872b125e) (w 0x162c5c1894c8557 0x1d1607a879d0fce 0x21d40c783db111e 0xaac0398079095e)) (q (w 0x6c47f872b125e 0x17c2155c1191052 0x63a3cec45504ce 0x20a400d88ff0e8a) (w 0x1d161ed888f0232 0x1f9c499834b1869 0x1cfc05a84fb0d72 0x215447e88cd083e))))) (q (q (q (q (w 0x1e7408c88290036 0x223c47f8b830826 0xab21a5c4af07b6 0x16a455a82af0bca) (w 0xf6c447858b0b5a 0x16b420b834a8b5b 0x12744aa88ea8697 0xd2c2f2c4850912)) (q (w 0x1c443a2892f0ea6 0x1d443a83db111e 0x20a400d807700f2 0xd2e25782ab0232) (w 0x179608c85e51051 0x282449189ad1bed 0xd0c4998c17071a 0x105c20984fb0fce))) (q (q (w 0x17942d68b83083a 0xaac47f83db111e 0xd2c0c8892f0ea6 0xa2c48d80db0f8a) (w 0x20a445381f1095e 0x1bf22d6c01b0232 0xe3450485f702f2 0x2de4683890d1246)) (q (w 0x6442d6809f0c36 0x6c47f84af0696 0x7c415581191052 0xa2c48d80db0f8a) (w 0x162c6d14179914e 0x2e6c24c8b9914fa 0x201c1c685f70d66 0x2de455b83eb1246)))) (q (q (q (w 0x6c47f809f056a 0xd2e45381191052 0x17dc67584790bd9 0x305c6578662895f) (w 0x33142578923072a 0xf6c15282a9111e 0xaac0bc80730696 0x23fc06d87c503e2)) (q (w 0x229c08c88290036 0xfa206dc28b1236 0x8d411c832b06e6 0x35bc4398ae282f3) (w 0x7842c0883512d2 0x6420f8c49d079e 0xfc403988331b0a 0x35bc1f982d5059e))) (q (q (w 0x23fc2c088350a66 0x20a409a849d0036 0xd24658428b8232 0x1f9c4908cad01ea) (w 0xa2c1fa81e71992 0x7c4403839b026a 0x185430d891b121a 0x223c08c882911fe)) (q (w 0x22f41e8809f079e 0x31da0f8c8a701b6 0x246c48a835914f6 0x7c449186150c32) (w 0x22f41e8809f11fe 0x14445e41f181b6 0x179c3e2405181b6 0x464414807300f2))))))) (q (q (q (q (q (q (w 0x36c45e83d1013e 0x10644f6428b80a2 0x24544868451189e 0x201c47f86190c36) (w 0x4cc0a1813511ba 0x272a155c1191052 0x30aa1a5c8ff14b6 0x14e44038923077a)) (q (w 0x11fc244857919c2 0x1d4c47f834b0812 0x4644148191125e 0x30721b9c41d0036) (w 0x248c29988070bee 0x10fc57c8b450d7e 0x245437589f506e6 0x64430d890d0c32))) (q (q (w 0x6c08c88290556 0xd2a00dc3d1013e 0x6c46e84510d9e 0x186430d8915121a) (w 0x7c447580510516 0x36c45e83d1013e 0x1384536401b914e 0x14624c8a5b13c6)) (q (w 0x33c206dc14907d5 0x33437f414988a2 0xa2e1e6801a83e3 0xaae675824b1335) (w 0x148a1a5c4071299 0x1c2c61543738686 0x6b426243f199d6 0x10ec55143f58686)))) (q (q (q (w 0x5440bf44af8262 0x142c288849a8a47 0x16b64bb8a8e8a17 0x14c62978a530a61) (w 0x1f822f2caa51069 0x179e41188e5035e 0x2074331c1ad1861 0x1a8235fcd990fba)) (q (w 0x207237ec3eb1372 0x1be43df46ff927a 0x17aa37cc8b71046 0x1cc4ad426584ca) (w 0x121c23184848e23 0x1cfe30a88e888c7 0x147c269839b11c1 0x1bac38f89f506ee))) (q (q (w 0x273a269cc99193e 0x2d7c6ba85810b1a 0x190c3504745893a 0x1e6c1bb88079bb6) (w 0x50c375871f13ea 0x181a41ac5391306 0x2c444c948558b9e 0x42427a487394b6)) (q (w 0x1d0a453c41d0996 0x12ec4a447438ab2 0x166c54649558812 0x19c4260865492b7) (w 0x26e670a817c935b 0xfe24f6cdb10789 0x1ed2504c2d306c2 0x1ea43fb8817034a))))) (q (q (q (q (w 0x294e33586508f53 0x17ba331c1130cc5 0x78c504426184c2 0xa60e6802883c7) (w 0xdca2f7c40f12c5 0x316c2f24373835a 0x104620889548bcb 0x30424aacb5f1555)) (q (w 0x127465e496393ca 0x2a362038de49413 0x2ada380c1ef0e01 0x164411d4a8f834e) (w 0x164620485ac8477 0x26e2285c5130a15 0x284457b45138006 0x26e0db809a8b5b))) (q (q (w 0x26e624f80890905 0xd2a158c6870561 0x103c546434b8816 0x16462058590881f) (w 0x36a2d6c41d0b59 0x1a06dc079056a 0x241a508c36106ba 0x301a546c3b1075a)) (q (w 0x204a551c6b108e2 0x1aa42964a6f94de 0xd243c643818702 0x2c4c5b78d5c8d53) (w 0x24ac49484829557 0x2ad609c87fc9253 0x1fd21dbc3b70a1d 0x14cc2a5852f137a)))) (q (q (q (w 0x360c3ee450f8a32 0xbac3f745198376 0xe546f58984937b 0x1f6c07a8880956f) (w 0x58c02981889617 0xa1c0c1416382d2 0x1f541a988a8850f 0x20b443488169637)) (q (w 0x9aa5bcc81b102a 0xbec32c49919322 0x15c0b442fb8996 0x2fde6fe88be9733) (w 0x21ea608ca6f1055 0xd1448e44c38986 0x64260ec88d1176 0x13943424c358d96))) (q (q (w 0x33641448b388d0b 0x329e1a28c16993f 0x205c41382bf0f55 0x3f46d64b7996f2) (w 0x32c607e80d8995b 0x28143fa83a11155 0x128e33984a2940b 0x247a0b1c1630305)) (q (w 0x215a65ec7eb145e 0x16ac31e4cc98cd6 0xe5443c45ab8546 0x1e6c5b685ec90f3) (w 0x82429c875504d6 0x8bc32d88c11a22 0x19544d183db0d7e 0xbe41ee81090672)))))) (q (q (q (q (q (w 0x132c00283d5114e 0x372a117c8af1162 0x256c2f849a387be 0x114c6d24b6d8bd2) (w 0x5740ad883c99df 0x14e453688c099e3 0xf741c24a6d8a66 0x22ec30988b69aeb)) (q (w 0x360e30989109aef 0xdec1ca82e71245 0x11dc6394d8586f2 0x2f9e5f385ec88ef) (w 0x163e2718aa50b1d 0x1ff445881bd0f75 0x2ccc18941bf837e 0x1dd432a43138cde))) (q (q (w 0x211a3bac67305d6 0x1c483800d10b6 0x1dd63ba800b0fde 0xdd402682710e01) (w 0x2c4455347ef86ee 0x1afa588c41714b6 0x3842914c7387a2 0x229c2c486588a47)) (q (w 0xf1a6c3c2f90996 0x186c4114c6398c6 0x20946c38c629b1b 0x361e2e1858e98c7) (w 0x1e526cac3db078d 0x185404f479585ce 0x16dc2f98a3c9b33 0x209a51ec63d0c76)))) (q (q (q (w 0x26aa6d2c8230c26 0x382a6f2c8230c36 0x184c4794deb8c36 0x158c2af89cf1ba2) (w 0x24b404589f88abf 0x35626fec55f092e 0x157a6acc49d16be 0x208a6accd59082e)) (q (w 0x16f646b88010b7a 0x16f430d82a5013d 0x1cc3a281a10332 0x2aec2428ceb087e) (w 0x159c299849d13fe 0x6666ac85510ac6 0x236c4138d7110c1 0x14cc2de8613100a))) (q (q (w 0x24b430e85510ace 0x1214039847f087e 0x6646ac855f092e 0x6844e68af48b7b) (w 0x102c24b861d0b7a 0x664496855f1bfa 0x245a0ccc5671ab2 0x102e45c888b14d2)) (q (w 0x1fd224bc3450f0d 0x326444c81370f5a 0x157e700818e826f 0x34fa2dec60514f9) (w 0x32bc3f4461d85aa 0x3240c047ad917e 0x3342064c30301a6 0x69c4024303858a))))) (q (q (q (q (w 0x296c70d41a7904e 0x161c4bc49cd8826 0x32660678af694d3 0x1fa445f88631755) (w 0x15a62b48ce890c7 0x180c35984651395 0x2a845ef822c9757 0x284c150896b098e)) (q (w 0x106c2e28a1b0b66 0x2ab45d5841318ee 0x7043eb441b93ca 0x1ff20e0c7cb0fba) (w 0x13ac20945c58372 0xf5c44a47cb8d9e 0x2a86379893513cb 0x1e4c2bd86270d1d))) (q (q (w 0x22fc3b18aa10eba 0x23025d5c615013e 0x1a3c5d58489184e 0x1d743c9857b1a22) (w 0x198c3b188bf1542 0x1f5c43e80f50ae6 0x5c02380009543 0x63c05c832f191e)) (q (w 0x1bcc371871b132a 0x1974227868d0f26 0x15ec244899b1182 0x15cc331883b115a) (w 0x323c4f2400181ea 0x1bd205cc0f50e36 0x11442ff87b50aea 0x16dc00088bb12fe)))) (q (q (q (w 0x15dc34784890a66 0x2e43ae87930af6 0x22fc1468aa1115e 0x15cc331876310fa) (w 0x189c45d40018fae 0x19742db88c11336 0x12243c98a5d0d1e 0x113e21387368173)) (q (w 0x45c197801700f6 0x1c6c4ca818f0236 0x117c05c86f30dc6 0x22b4459857b0aee) (w 0x3d42b986631076 0x265414c832e80f7 0x1ec3ae86f30e36 0x1f5c07a8001013e))) (q (q (w 0x63b1887d117e 0x253427d84471325 0xf7c1c2407b883a 0x189e2498c748173) (w 0x25342828507169d 0x20f2331c8b500f6 0x17b237ac0fd0206 0x372a1aac8b506aa)) (q (w 0x272c45b84830552 0xde21aac355093a 0xaac16d474d8e9a 0x145465442ab99d6) (w 0x2e546788c0b116a 0x24c04f4515898e 0x945e788b70c36 0x131c5ca40258046))))))))) (q (q (q (q (q (q (q (q (w 0x15c0a9883c92ff 0x2a86288854c93cb 0xf140d18a9d15d1 0xe6c5ed4ae9916a) (w 0x278c29988b11182 0x13ac4b68ae9153a 0x225432a865b0f96 0x20f43fb815f01a6)) (q (w 0x22d462f805713ca 0xe6e2638515004a 0xaa61548cc5155d 0xa944e6884b050d) (w 0x22fc335866d0cde 0x22d415481eb14ba 0x1456045865b0fae 0x122c246809b0971))) (q (q (w 0x27d43738ce119aa 0x65437686df0dd6 0xaa4458409b8286 0x1ed428a87f70136) (w 0x22cc45a86410116 0x1bb44a087d7016a 0x22bc44a8143032a 0x27c40b80730736)) (q (w 0x21f46f5861b1aee 0x28ac06281090caa 0x22dc07781070dea 0x26e012883d0996) (w 0x29b446084e51991 0xd5445885771a22 0x6ac6bb80c5916a 0x372a25cc4f5082e)))) (q (q (q (w 0x1d4c25c87b50116 0x22dc0398195125e 0x132c27a847d08f6 0x22bc0a18025107a) (w 0x12e63eb88950736 0x195428b8695045d 0x22ea117c4cb05f2 0x8bc1aa85158c26)) (q (w 0xbe406c865509da 0x1f5c25c80f510fa 0x13d423e8417116e 0x9441e84cb0136) (w 0x198c6bb409b8736 0x2546e9409b8136 0x22dc6f5809b102e 0x1d4c06288ba8137))) (q (q (w 0x644578892f091e 0x1ed440b88b1070a 0x22d41548514818b 0x10bc23d847d018a) (w 0x4cc27a80950116 0x20f404d80d5019a 0x22bc0128073011e 0x22dc6e588b70736)) (q (w 0x30cc1208ca0804b 0x93c21e409b94ea 0x1f0c0d88826818b 0x1154187422f9176) (w 0x15f46ce4241883a 0xaa6615899a849f 0x19c075831d0309 0x155c4b642f98012))))) (q (q (q (q (w 0x102462c84c118aa 0xc760a18520861f 0xd5648883a11001 0x209a1d0c9df1379) (w 0x2a8a217c7c300f2 0x119458e443d8cd6 0x170c5d044b988d6 0x1304336865489db)) (q (w 0x8419a84630826 0x2e842cc85c90842 0x2e842cc899e8983 0x322260c97f0982) (w 0x11bc19c826b041e 0x1ad428381eb1342 0x25b425d84ff0826 0x24c0108c550aae))) (q (q (w 0xf5456380870122 0x130410a8a631062 0x108411583cf0006 0x166427685c91472) (w 0x16b426740c99742 0x28e411580031aa6 0xf3c1ee86be8457 0x13b4064822a8983)) (q (w 0x305c49889348193 0x13b603c87c88457 0x235a010c0210d75 0x318a28ac82312b2) (w 0xb7c3408c0309a6 0x344c07583390302 0x2ce41ea8b330d2e 0x27c5d285890c6a)))) (q (q (q (w 0x31d423384690982 0x8c0f5843f088a 0x8f403980910126 0x303c28385030966) (w 0x2b344378887163a 0x2d7c087841f1566 0x13fc06483cf000a 0x15ec19d83b281d7)) (q (w 0x238c50c8c5b0982 0xf3c6078507116a 0x3ac249848909fe 0x3422064c0c91b36) (w 0x2b0445d40eb94b6 0x17b211ec8b10f6a 0x2a121d9c45514fe 0x18fa260c0d1019a))) (q (q (w 0x68a269c46b08e2 0x2faa28bc3c50a02 0x1a32126c5b1049a 0x33342c045ad8f12) (w 0x18943158b688b93 0x534040819e8c57 0x198e044899e8c7f 0x2392336c9b3182d)) (q (w 0xafc45c466f89fe 0x2f3460746958f82 0x18cc4a2469798b6 0x1ad620e8b431612) (w 0x21ba35dc25306f5 0x2c245898c61004e 0x212e2318412804f 0x11fc68d8be118c9)))))) (q (q (q (q (q (w 0x9aa45acaa5083a 0x17e459a863b053e 0x25162498cc5088e 0x2bda4d9c0f51269) (w 0x2340fd84cb020e 0x26f62cb8d5d0122 0x357231fc1cd0c7d 0x212a4e6cb2b012a)) (q (w 0x32425c41d1656 0x13d24efc3b50772 0x194432a85a9019e 0xf7c41546518d22) (w 0x184448b425584aa 0x63c03b813a93cb 0xf5c00d413b8326 0x29b66b2890c9433))) (q (q (w 0x245253ac1491a81 0x21d430c861b14da 0x29b601d891b0942 0x1aca08cc1191051) (w 0x6a414c3b10c0a 0x5d200dc88f07aa 0x185448d84a119d6 0x2e4448a488f90ea)) (q (w 0xb5c16888330c32 0x14cc29c8923111e 0x20ce43a86151236 0xfb414989950231) (w 0x15dc3ae87330de6 0x71c43a83431066 0x237414588bd0fce 0xb6a00dc01b14da)))) (q (q (q (w 0xa14660899b0d06 0xd4c49084330b86 0x245414588bd0676 0x21d430d890d0c32) (w 0xb6c3418cc08233 0x170c142899b146a 0x2dfc2c242858866 0x2484346868f09ae)) (q (w 0x25044d88577050a 0x4641b6872f0e62 0x2334244848b091a 0x22f43f381c711fa) (w 0x246c00d87c50516 0x243430c89150076 0x384208cc8750c36 0x3302341c1c706a6))) (q (q (w 0x1ccc1b6833b09ca 0xa1452d857b0eba 0x243408c86831242 0x23fc30c861b122a) (w 0x22f43f381c710ea 0x246c00d87c50516 0x1fc433341198076 0x1cd436d878301be)) (q (w 0x136405b868d0e7a 0x15dc08d811d1242 0x1224245848d050a 0xbc0ff88fd119a) (w 0x26c439786df1282 0x24341b681750e62 0xd3c0e387c50c36 0x6c01d891b0232))))) (q (q (q (q (w 0xa2c45e88750fce 0xdb439889b10af6 0x6c3e28119069e 0xa2c45e8875038e) (w 0x13fc504401b8fce 0x389400d88eb11fe 0x6e43a817510ea 0x2432017c1d70255)) (q (w 0x186430d891500f6 0x246c00d887511fe 0x4cc06d401b8076 0x33ac5d382aa8077) (w 0x210463d407b8bee 0x286400d40b78556 0x46622a8a968037 0x9642fa87050edd))) (q (q (w 0x1140328b4a823b 0x5cc1bc851f04e6 0x116373871f13ea 0x114420f8093090d) (w 0x150c5ee857a80cb 0xe543988abf1362 0x92c18f412b9836 0x75e2488c7482eb)) (q (w 0x9d4027845d0239 0x1cac4df88790a3e 0xf6c432411d9836 0x89c58441ff879e) (w 0xf3c0878da6844f 0x96609c87f68497 0x1f82139c61503fd 0x1f8a142c7e30c2e)))) (q (q (q (w 0x1d8c594428b9b2a 0x2ff416481a10fae 0x184404f87e51a9a 0x1194233828b0c32) (w 0x1f8c14289cb088a 0x59427f87e9155e 0x1f92142c4f70fbe 0x272c3f08a090c26)) (q (w 0x13fc0b28285088e 0xa1627b87df155e 0x16c2145c4091621 0x17aa155c6350bc6) (w 0x9ac15585a90c5e 0x7c11683d90162 0x120c67983dd19fe 0x2c1418b8a2d0112))) (q (q (w 0x1f843f1801f8942 0x185430d86190fca 0x6a155c3df0fa2 0x14e408a431f979e) (w 0x14d429b870e822b 0xa427382f8869f 0x10f400d4029829a 0xf8c15581c085f3)) (q (w 0x1f740d082ed1a62 0x1f842508d648383 0x1f4430a861b0fca 0x18643f142ab87a2) (w 0xf443e882ab0813 0x107e541801a8557 0x1f5c1e982ab1939 0x277400d42ab8382))))))) (q (q (q (q (q (q (w 0x122e14287dc887b 0x20ac3e381b311d9 0x13962a8874889b3 0x20922a1cc0517f9) (w 0x3d414245f587a6 0x1b6e2a8852c8ccf 0x120a382c0f50fa9 0x196400d473d893a)) (q (w 0x9e6f980268cb3 0x1d2631d8bb912c5 0x204a3b7ca3f0c75 0xf3417b478387a6) (w 0x6842018c9c8f8b 0x1f4616c8d0a8807 0x16bc2428633086d 0x13962b184e4886f))) (q (q (w 0x158e4fa879b0bb5 0x1f5a2edc3d11861 0x72400741c18382 0x6b43d347df907a) (w 0x6c43e647a78f56 0xdda3d3c7a70386 0x2b7a3f3c143072a 0x1fba33acbbf0cea)) (q (w 0x1fbe11c82e7067a 0xc4a409c9f10035 0x131c00d43138b0e 0xbc6178801a898f) (w 0x6a17ac2f50035 0x194c00d46738ce6 0x195632a801a8ca7 0x6a32bc6570035)))) (q (q (q (w 0x190433e45878b0e 0x20ce4c5801a8cfb 0x6a10ac6410429 0x1904180464f8c9e) (w 0x19ae335801a8603 0x6a338c6710035 0x133400d44bd897a 0x132e265801a899b)) (q (w 0xbfa182c6410609 0x2a5400d42ff8c82 0x162e320858a90cb 0x6a43acb390035) (w 0x2efc00d488f96aa 0x23365e3801a917b 0x6a46ec94b0035 0x1d6400d485b90b6))) (q (q (w 0x23ae5e0801a8eb3 0x6a47ecc3f0035 0x190424d48ff97f6 0x24363208ba88937) (w 0x6a48acbc50035 0x2c1c00d457d8afa 0x2486543801a9237 0x6a3d8c7b10035)) (q (w 0x190433f4923970a 0x252e5dd801a8cff 0x2fd24c5c9ef0035 0x314c00d49dd8c82) (w 0x27c63208c7a93df 0x6a481c6411205 0x2f2400d4a19980e 0x29fe3208c8694db))))) (q (q (q (q (w 0x6a541cc970035 0x32ac00d4a5794ae 0x2a56654801a950f 0x6a551ccd90035) (w 0x33dc00d4ab399ea 0x2b365e5801a9583 0x6a574cb330035 0x345400d42f385e6)) (q (w 0x2b7e56f801a960f 0x6a4b7c96f0035 0x296400d4b11986e 0x2cce3208da294b3) (w 0x21da3a1c6410e85 0x372400d48778c82 0x133e32084ce9673 0x6a421c6411085))) (q (q (w 0x25e400d476b8ed6 0x25c64b8801a92f3 0x6a59bcb370035 0x190437447798ef2) (w 0x29ee3208a7a8dd3 0x6a529ca530035 0x51c00d4b4b97a6 0x2d3e3208ba4828f)) (q (w 0x6a285c6410a15 0x229c00d49ad935a 0x2d5664f801a914f 0x6a1dbc3b70035) (w 0x19046c244a38946 0xbee17d801a96bf 0x6a3bac7750035 0x22d400d4ab7956e)))) (q (q (q (w 0x106e20d801a916b 0x6a2b4c5690035 0x93c00d4a6994d2 0x26f64de801a849f) (w 0x2da1cdc39b0035 0xc3c00d40b78c82 0x1906328801a861f 0x6a012c0250035)) (q (w 0x362400d465192fe 0x19d633a801a92ff 0x79200dc3130035 0x25f445241e59542) (w 0x7160e381c48627 0x370a550cd8f11d9 0x27546474b69868a 0x180c33d4b7f8e56))) (q (q (w 0x19ee10986b30d62 0x297e1ba8a5f0d3d 0x6125c2cd0111b1 0x22320b4c0c702d2) (w 0x199a5c8c88b0c22 0x18241e441e783ce 0x200c0d488248793 0x101c27f849a8c13)) (q (w 0x101c6a8449b881a 0x2e8630a8dec972b 0x2e9606a80d30ca9 0xda25d3c12f07f1) (w 0xb7c32a43198632 0x31f40f0846086d3 0x2224309888c88c3 0x306c312869e9753)))))) (q (q (q (q (q (w 0x19346654625872a 0x10e421a86348c9b 0x2eae10889e30c0a 0x21025dcc2831429) (w 0x8445d586b314b6 0x30e23acc6050eb2 0x2a9431a4bab895a 0x181410889e30b9a)) (q (w 0x2efe34886369777 0x2b8430286b30506 0x1aac4864ae19776 0x27c414186050422) (w 0x29fa355c75915c2 0x6fa53fc20f0762 0xa0c1e086051a16 0x68410885430776))) (q (q (w 0x2b8616787488a87 0x10e431a4bbb8c0a 0x22d43388a5b12aa 0x8444f886b30d5e) (w 0x10e635585430c0a 0x68428489f30219 0x6fc1688d0a821b 0xb46302843906b2)) (q (w 0x2e2a284c5cd1755 0x181410885091736 0x150e30c8dec8a13 0x2e2c2e6c56b0a19) (w 0x8440e381c113e7 0x2eae21c835905a2 0x7140e082110b99 0x10e41ac82d10a12)))) (q (q (q (w 0x17362a188b8838b 0xe145d581c5184a 0x10e41ac82d10a12 0x22c44f982ec838b) (w 0x8441688509038a 0x10e4086843906b2 0xb0c650410d8422 0x303a0e2c2091866)) (q (w 0xb461088b8b0ad6 0xbb616883c113e1 0x10e61688a811b79 0x181435982111169) (w 0xbb435584390782 0x186c24b88b68873 0x243a24bc81314b6 0x27c40984970c36))) (q (q (w 0x10e41f882c304fa 0x4341088209041e 0x1abc32d856905a2 0x2b8430283c105da) (w 0x2eea168c6050782 0xb0c1e342ed8776 0x2f5c64d8e0a8873 0xf5c6bd44979142)) (q (w 0x125c30d809f1832 0x313431d44978b16 0x27c1618a0f177e 0x142630282110c36) (w 0xabc31d8a4114b5 0x29e44b0872b07d6 0x35cc40088b70726 0x43430282110a12))))) (q (q (q (q (w 0x125c35582ed05a2 0x14263788c14892f 0xdfa12cc259115d 0x85415486b30952) (w 0x7142e1871d1916 0x226a0e2c6050422 0x1ab429986790af2 0x25044d8868b0cb6)) (q (w 0x22541f4872f0e62 0x18dc2db88a90986 0x15e455a88d28553 0x1cc44b089b114f2) (w 0x4e466e44a98e56 0x305445787f70af2 0x237a254c4a907d2 0x9643f983450272))) (q (q (w 0x15e43ae86cd14f2 0x19e419184a90de2 0x210424482a90a66 0x29fc4f8838d0506) (w 0x125c35582d1038a 0x844302810d05da 0x2cfc34541398646 0x71409c890c84b3)) (q (w 0x1aac3028323092e 0xd1412c413985a2 0x9662f28b54838b 0x15e41ef8671166d) (w 0x2a84154c3c714b6 0x122440488df122e 0x22e434c82a8892f 0x84424b81c5115e)))) (q (q (q (w 0xbb4168810d0d56 0x18ec24486370b6e 0x28543a4827f1026 0x22c2154c1390c0a) (w 0x16dc15488ed038a 0xbb408686050c6e 0x18144208a188553 0xaa45aa8497954a)) (q (w 0x2552154c1390422 0x286423584a9916a 0x15b4108813906fe 0x1acc35586af09d2) (w 0xb4430282a90506 0xa0c5ae81c48553 0x181441486b31152 0x10e45ae456b821a))) (q (q (w 0x10e645488a3038a 0x16dc1e381c5122d 0x15b423583d70c6a 0x10e41d886af09d2) (w 0xb4408686ab0c0a 0x2ee2086c2a90ad6 0x19c426f816b15be 0x15ac0868de70ada)) (q (w 0xaa409c82d10d56 0xdfc4b184a8821b 0x43444a83b10d66 0xb4435586050422) (w 0x436154813905da 0x43450c828304b1 0x2852086c1390c0a 0x1aac1418211116a)))))))) (q (q (q (q (q (q (q (w 0x196c62386050d5a 0x125a12cc139021a 0x96430286ad0422 0x43609c810d0cb6) (w 0x16f44e742598332 0x127408682590422 0xa0c3b74259821a 0x223c10882590d66)) (q (w 0x43609c810d0c0a 0x273c51f8a7d0331 0x1acc35784e90422 0x966302810d071a) (w 0x13a42b682111b8d 0x1aac12c837f0d5e 0xe3450c82d10d66 0x22d409c8605021a))) (q (q (w 0xe3435986ab0422 0x43609c8605021a 0x1d1447283df1b65 0x18ea09cc3e30342) (w 0x23cc60786030926 0x3d41ef882284b3 0x323c16f8a6c8507 0xf1c2c48283065a)) (q (w 0x2222141c8a11212 0x308414182a987b6 0x27544d885770a66 0x4e41f6872b0e62) (w 0xb0c1628ca5055e 0xf1c1ac88b704b2 0xd0c15441399212 0xf1c50b8359116e)))) (q (q (q (w 0x4e433742599212 0x1f8209cca1704b2 0x4e609c82598a0e 0x2a141c6171111) (w 0x3a154c35d06c2 0x2112161c8450366 0xf446cc42d18206 0x1f921acc8e905db)) (q (w 0x10ec056437f8c2a 0x10e60838a648763 0x22c221dc1c70b89 0x10ee0e0843b18ba) (w 0xd6224bc1bb1039 0xbb440243598352 0xbb4413435986b2 0x15ae36d89ec8953))) (q (q (w 0x107c4bc80cf1529 0xa0c445456d9242 0x16f60998af08507 0x20f218dc31b1079) (w 0x171600788450392 0x23b201bc0370261 0xd141f4460599f2 0x1f9430887e28cdf)) (q (w 0x19742db868a8ce3 0x281454f88c08cf3 0x1abe1ef88208d57 0x186c47b8265013d) (w 0x9962cd85970c2e 0x1664309899d11f5 0x2c9a36dcb2b0b36 0x11dc2d7471d93aa))))) (q (q (q (q (w 0x18d462d88f311ee 0x16642cb8265078e 0x1aba132c3d70b36 0x114446a81150286) (w 0x17ac5b68253087e 0x166c2cb861711ee 0x8345da86db11c6 0x217c59582110426)) (q (w 0x227c1098211041a 0x2d9c62d411584ca 0x1664108820d0c6a 0x23da08ac1150b36) (w 0x8442cb8d45078e 0x165c14e8a6a88ef 0x185c595429d98b6 0x45423b829d11ee))) (q (q (w 0x184c595411584ca 0x45608a826591f6 0x329214ec10f099d 0x84c04f802b0c36) (w 0x1664108820d0b2e 0x1f12106c115079e 0xb24106421187a2 0x45608a826518b6)) (q (w 0x47a106c5010ccd 0x36d4422411f822a 0x9961c280830427 0x21ca23bc6151819) (w 0x25dc2404597822a 0x50c2b044818106 0x19dc4724561926a 0x166e30a88a48b33)))) (q (q (q (w 0x228c40183931a0d 0x120233bc3c71172 0xf1c6c04481822a 0x281444a46af813e) (w 0x214c69546ab8d56 0x103426f88528db7 0x236c30988d68e93 0x1b6e0d086da8edf)) (q (w 0x1ee63dd87b90af1 0x1ce23e2c1d90301 0x440b47f38586 0x204e1eb88968003) (w 0x104a410c3d1143d 0x120422480551b6e 0x120608a89770106 0x20a608a8a5b0041))) (q (q (w 0x2a4a420c9a311c9 0x372c39d487387be 0x13ec4ba489f87be 0x24b246ac11509e6) (w 0x347c0cb48e387a2 0x454034844903b2 0x65c02b88d4832f 0x48c4a684fb0b2e)) (q (w 0xc08883d109e6 0x2f52091c115079e 0x35240c24197822a 0x454065406980d2) (w 0x104e08a84128197 0x2a92279c1151299 0x4544f148f3822a 0x59608a816491ef)))))) (q (q (q (q (q (w 0x25d247dc115155d 0x45455c4921822a 0x22f608a88bc929b 0x2a006c1150019) (w 0x454003400b822a 0x258e08a8c0e800f 0x2ff24bac11518ed 0x45447e4979822a)) (q (w 0x267608a8bf891fb 0x31322abc1150aad 0x45428649cf822a 0x278e08a8a908a1b) (w 0x27024f6c1151735 0x45443749c1822a 0x267e08a899e90df 0x10b24f9c11514a1))) (q (q (w 0x454491442d822a 0x281608a8a729247 0x2cea4a4c1151291 0x4542554a0f822a) (w 0x272608a89c88957 0x319250ac11514b5 0x4545564a19822a 0x294608a8c88947f)) (q (w 0x2aca52dc1151529 0x4545ce4a65822a 0x159608a856494db 0x3572539c1151631) (w 0x4546274a7d822a 0x215e08a885694ff 0x2d624c9c1151325 0x4546e34a91822a)))) (q (q (q (w 0x1dae08a876a952b 0x2742418c1151061 0x45464049d1822a 0x282608a8a08953f) (w 0x1532550c11518d1 0x45463e454d822a 0x25a608a8968954b 0x381a082c1150209)) (q (w 0x4540504aad822a 0x2abe08a8d1e8143 0x1d920eac11503a9 0x4546b74765822a) (w 0x74e08a81d29567 0x12ba13ec11504f9 0x4544bb44af822a 0x14608a805092ef))) (q (q (w 0x31fa0a4c1150291 0x4545554ab5822a 0x154e08a85529557 0x24a2285c1150a15) (w 0x4545084929822a 0x163e08a858e9423 0x316255cc11519dd 0x4543ba4ae1822a)) (q (w 0x22d608a88b48eeb 0x93a58cc1151b0d 0x454075424f822a 0x277e08a89de81d7) (w 0x1722331c1150cc5 0x45453a45c9822a 0xc3e08a830e94eb 0x7923e5c1150f95))))) (q (q (q (q (w 0x4544e941e5822a 0x19d608a867493a7 0x13921f8c11507e1 0x45414544e5822a) (w 0x126e08a849a8517 0x1932230c11508c1 0x454154464d822a 0x15b608a856c8553)) (q (w 0x2bca08ac11517fd 0x113c08d49319262 0x3232227c45f022e 0x2bce04f83c70c36) (w 0x272c31d846709e5 0x2cde1e883c69657 0xf1a59dcc6f12c5 0x2e5c4614b3f87ae))) (q (q (w 0x118c0da8e0300e6 0x140427988c50926 0x2d6620e83fd07f6 0x8ec4a0868f119d) (w 0xabc15d86ed0d2e 0xdcc4ca87b705c2 0x20fc039808b07ea 0xf1c2cf861f0802)) (q (w 0x225c5ac87d90686 0x8ee59b88ad167e 0x4cc09a88530ff1 0x12242508b0d03d6) (w 0x12144e084e309ce 0x8ec507892108c6 0x230c0c5841d118a 0xff41fd80f50ac2)))) (q (q (q (w 0x225c5ac87d9035a 0x8ee59b88ad167e 0x230c11d8a9f1575 0x1f640d680f50ac2) (w 0x22b41fe83fb16b2 0x107459f8897166e 0x10061ef88188477 0x60a11dc3c70476)) (q (w 0x14b2273c55702a6 0x13ec08246978976 0xf5c60b8896907f 0x2cfe1e888ac90a7) (w 0x19bc157838d07e1 0x7125acc34507da 0x16dc1c689ed0cd2 0x17dc31b83f10e16))) (q (q (w 0x161c5c1824e8cd3 0x1144367899296bb 0xffc53846cf883a 0x2d7446443ff87fa) (w 0xfec18e4a718476 0x33143e5431d87fa 0x1b34173837b04a6 0x2d4418e88c30f02)) (q (w 0x232453883ff0efe 0x10644c94b678476 0x14bc3fc84df0aae 0x2d9c0998135150a) (w 0x2d4418e88c308a2 0x232453883ff0efe 0x1b3c46444df8476 0x14e436b47f98476))))))) (q (q (q (q (q (q (w 0x23ec46888c50d7e 0xff41fd897509e6 0x10741e6862716cf 0x225c0c5823b1192) (w 0x137e3fc88c309be 0x17dc4ba8c6f1219 0x231427f8a088ff3 0x14cc3fc88d10a72)) (q (w 0xfec36788c30a36 0x2d4411d88c907fa 0x8ee53883ff0efe 0x206411d83d9112d) (w 0x2a9c2ab423b89be 0x137e263845112da 0x131c28dc8f312d9 0x230c2498b66921b))) (q (q (w 0x2342486c3d1121a 0xfb442982af19d6 0x1ccc14087b70362 0x22b440c831d0e9e) (w 0x33452841b1912e 0x25b454c894502c2 0x214e26384df150a 0xf5c48681b11186)) (q (w 0x17fa0d8c3df07a2 0x1002468c45119ae 0x1006461831d863a 0xffc3bf8b5111a2) (w 0x204c11d81b10b16 0x17c409986ba91a3 0xc74461845113e6 0x1dfc3668b510932)))) (q (q (q (w 0x225c17383ff0f02 0x6c42c588d107ae 0x186c43341b18476 0x8ec46381b10d77) (w 0x233c1a28b3e8363 0x2cfa467c5070362 0x6c446787d90686 0x6c611d88c70d76)) (q (w 0x231c0d886171191 0x245455541b18476 0x13ac502423b8b0e 0x219a467c4c708a2) (w 0x23460d888cb0c2a 0x24c437490d87ae 0x232c30988c694e3 0x15b44614b3f8362))) (q (q (w 0x132c64c865896cf 0x161c3ce82290e52 0x1dfc59f88d107fe 0x6c446586111192) (w 0x2cfa1ffc8d11026 0x1002120c8d10482 0x2324049842114c6 0x100412087288803)) (q (w 0x243444b86111192 0x2cfc46881b11196 0x26ca120c3ff16a2 0x231444b8819035e) (w 0xf5c08387d91186 0x267c46a8a631542 0xffc36588d1152e 0x23ea200cb3f083a))))) (q (q (q (q (w 0x364c46281d783ae 0x25404588190f6e 0x23440d888cb0802 0x2cfc20e83ff1362) (w 0x1cc4ca88188803 0x118c46287d9139a 0x258c27f850709f2 0x107420082150e26)) (q (w 0x2cfc2cf81b10482 0x9061ff86cb11a2 0xffc5a8831d16cd 0x9041eb88970b0e) (w 0x90619188d1167e 0x232c12086111191 0xf6c43f41b18362 0xf1c46442418362))) (q (q (w 0x231c12086ba863b 0x29ac13e8cea87ff 0x9f62c38b0f1582 0x83c178894b1891) (w 0x6c41ee887e8803 0x3bc039899e8d77 0xfec2b08b970e53 0x1aec40c81b507fa)) (q (w 0x6c443f83cf115a 0x232a1fdc3ff118a 0xfec46186150d9e 0x21fc1ea889707fe) (w 0x23cc4e543fb8362 0xfec146831c87fb 0xc741208866863b 0x107427b89208483)))) (q (q (q (w 0x127455089ca863b 0x186446588c907f7 0x90643382410c2a 0x219c120861b118d) (w 0x6c60d8887f07b6 0x9062c38b6f0639 0xa9c1ffc383049d 0x9042c38a93063e)) (q (w 0x15862c383fe8483 0x291c2eb84070f61 0xbc45748acd10b6 0x158403088eb16da) (w 0xc7c46e82450b0e 0x161c38942f18482 0xccc34886528ac3 0x10044f745d78b0e))) (q (q (w 0x127419b833304fa 0xc7c2c385d70ac2 0xffc178824111ba 0x17f412742418b0e) (w 0xbc6223841284fb 0x9f444788eb0832 0x13fc45e427d8482 0x15f413e824109de)) (q (w 0x9f65b8818e8483 0x32ea18fc93f0321 0xcce5be84511bb2 0x104a19bc4c913c5) (w 0x41c4e343ff8976 0x15d40b044018216 0x132c56544198a5e 0x246048886e8ac3)))))) (q (q (q (q (w 0x25a2ebc45110c9 0x2a5c4e588770942 0x12fc07146918d9e 0x12fe250888681c7) (w 0x63a1ffc3ff14a1 0x6ac40b46bb938a 0x1c4e3d387d70f6a 0x1aea3cec96516f1)) (q (w 0x26a434e47a78286 0x358a3d8c5391a22 0x2cba3dbc1c918f2 0x1f660d885370a6a) (w 0x2c4c084c1091c31 0x7a447d4813800a 0x23bc06587c883d3 0x20b46b481af0356))) (q (q (w 0x131c54e88fa8357 0x216e0dc880e9033 0x29f20e1c1c306d9 0x15f62c38b6f0afa) (w 0x93c2fe844711d5 0x132c48a88bc90cf 0x11b45c0487f8b0e 0x21fc0fb806111d6)) (q (w 0x161c12783830afa 0x2cc4574800a80c3 0x13bc52b446d8b0e 0x98c134846d1526) (w 0xe0c2be800904ce 0x219c0308587049e 0x8b4104899084c7 0x19645a582f5054e)))) (q (q (q (w 0x132c17d896f0c82 0x15f4030826303ee 0x219c2c3824f0706 0x22bc29c8afc80c3) (w 0xf64413424f9162 0x99e146892c84c7 0xcbc134c0ef133d 0xa4c1f6872b13aa)) (q (w 0x31e2153c0730532 0x12244bb857b0572 0x13cc27d8c7511d2 0x3d43f2841d0a02) (w 0x283217ac88d07c6 0xbd41c1c1930e2e 0x22341468a1f054e 0xa9e13383e3183a))) (q (q (w 0x247a17ac1cd0f49 0x16242b6446d94ca 0x19d43398ade8c83 0x194e32d86528cb3) (w 0x2a5a33ac9771b51 0x141c6aa46458c8a 0x9ec360876c8e2f 0x2fc00a845d0096)) (w 0x2e3c28f81730d46 0x26fc373879b031e 0x1504395872d125e 0x158362))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,5030619471559233061865463296565312),(3,98967590600839),(5,98967590600843),(6,98967590600851),(7,657604719695413264),(10,3579439764158967585178246059538173872339894287),(12,70427603630808318149271692),(13,1121525515335147634),(15,4888642616120402971246338002583697),(16,13959880839),(18,8671005648120498241600),(19,1040455770951762088),(20,66496823753066854281781387),(21,8560329705972183711912),(23,544756487922148345432622899340),(25,1490998),(27,55616823422429918951276679),(29,46848273857038281074794513),(34,567608602161276513951392656056229189337105),(40,1139543212648259793),(48,15772475506),(50,129207314538631),(52,507612241893141447603477659787),(61,626470506329994821430339289232),(62,122406174417886809864421391),(63,163421989087055435124835434502),(72,10671538311),(77,75264524664630714949877934),(79,1425454),(80,8154253602084701175944),(91,5132063720829809704225343093735539),(92,1008911881392488481),(96,282270278373146871828672757766),(98,128102769434758),(99,8117414157133615882380),(100,16711606407),(101,15100780689),(109,19647258389713345988214801),(110,1080964526017429616),(113,7859114700806605160595),(117,74962293200719308109021382),(118,121508719665298),(120,720663361889681553),(121,9335174030106943537182),(127,37783396492972694723559456),(130,132505379938449),(132,127008291348627),(134,139104395567159),(138,15101305051),(140,129208119574667),(142,1393949039022681677936019624959045249339228186),(143,139103321661585),(144,14905527722240192970804),(145,7121154867514808877195),(146,11843895192588060139576),(147,15503417491),(149,64470093344386203038102329711573336081),(155,8043618172539943247899),(156,1139547610627752038),(157,7890565457472423925014783756255249),(162,122407096840672632358789126),(163,1121523863517569138),(164,129207784661131),(177,4462669911486872350414054800654482),(178,15101231313),(180,4462669911486872350414054800588938),(181,1139544862318485692),(183,9298212941231439978587),(184,193528878342176),(186,127006882013353),(188,6491138615640113003696900110884896),(190,7674737343057508827270),(203,869298643206905995),(204,139103657795805),(209,864778000343957537),(211,8855148809891133005857),(213,1134993975837728793),(216,67),(221,711654513232846881),(223,1008911880117420065),(224,1008911879848075288),(225,11806208971939372015633),(226,36574286156377732552253472),(233,139103321710745),(234,1013430876665798801),(235,15772426438),(238,66498041368780108440174737),(241,869298093518168209),(242,123709756219537),(243,8301904116411758010391),(244,123709823656081),(246,80273610948643),(248,120960977133715),(249,194620672491619),(250,91819019944070),(251,94018043199622),(252,98416089710726),(253,124804368777350),(255,12281446446),(256,14905419600110310195234),(257,92918531571846),(258,95117554827398),(259,99515601338502),(262,123698749366295),(264,1062978719843885228),(265,67706930159792552986853409),(266,15705333875),(268,11437526291494759424041),(271,69518842685763405895426071),(273,1121523314097250473),(274,1044962120432017577),(275,127008761110703),(276,127008761045127),(277,309512515282083774287235506198),(278,819750800968704134),(279,8855301933380123099169),(280,1035927981128999046),(285,1058472918240313458),(286,106394327572154627270377504),(288,129208120254578),(293,100615448510528),(294,9150666051479267647654),(295,554663031141132079786990239770),(298,9150639005135377096734),(300,136904633532440),(301,10994736881380184383498),(304,1085496717980688557),(305,131953945608222),(306,67706930159792553322397729),(307,16108011567),(308,15503310871),(309,837765199746654346),(310,1053944578930204810),(313,12281847872),(318,19647258430245742634549270),(320,132503634829457),(321,128658296979510),(322,15100739608),(323,5111711971772808855189187672096916),(325,16174882955),(334,119859049455731),(335,8707921663066107158703),(339,614090801749844775826272550943),(340,869296444452053131),(341,1008926723255050264),(344,1035928528602734689),(348,1080969473349263407),(352,2271877479334687806636249575604240),(353,67705232996282978609143839),(360,8264830478787793731680),(370,1121528812594897041),(373,139102986346675),(374,1581169),(375,11289920815357093109778),(376,129206845006024),(377,131951999467550),(378,5866771763054372855950),(379,8707921672960638042284),(380,1139547608681250930),(381,124257364500594),(382,837769598330101906),(383,837769598330101875),(384,819754100241612915),(385,9335137998015349252265),(386,837769598262722675),(388,282280554205729115229634494482),(389,2312442301262406305528384630046738),(391,581898015011903361951812608114),(393,8855301948774091194429),(395,132506922918027),(396,9150449855604658192552),(397,58034195383254618657792033),(398,15503990926),(399,19647110820264355939172366),(409,9298240006267967594631),(411,120406859235475),(421,1646745),(423,117269494288334069109948482),(426,9298194926832661831741),(428,8855446067810457100319),(435,62871706577752443885592712),(436,134154512384051),(437,1116998273120780440),(438,11806208971939372072977),(439,1116998273120706712),(441,2398324453952106733582),(447,131951596265496),(448,9335156003616356540603),(449,160949132097927575430135726094),(450,1008911880251637793),(461,8670956108524597166144),(464,1139531664017686696),(465,2515266397298923014271456770277404),(468,8855274911783164182555),(472,7674750846158937112716),(473,129758144364683),(475,1139531664957284466),(481,76473561092630749182853276),(482,1008911880251736097),(483,1425515),(484,9335151492319476555933),(499,1040455772025577647),(504,1139543212648005808),(506,2398324455051618361358),(507,67707889381477186628796509),(509,132506923622625),(510,15503958218),(511,995415927863967894),(512,1134994527406342268),(513,596754805902741702082668199969),(514,14794739153262386675778),(516,128653061382168),(517,792356587177400500631468638240),(519,1117025214175879373),(520,139102919499930),(521,14228750536),(524,66499000662538279307149450),(525,9335137995815051034738),(527,124259512238194),(533,15532626928410053623816),(534,120410080493710),(535,8855148803294063091727),(536,1135039612953632910),(537,1121528813870252208),(539,74961924229791441961156750),(540,1008893737839968352),(541,1008911880117485601),(542,1032479775902164654429017956383),(545,1486246156249423882),(551,25577393817149227866545685442497480800465225596934),(555,4442323119933164259420824033566753),(560,15101075613),(561,13758939278),(566,616566682050100775016459026544),(569,70428083376767420421308561),(571,1499249),(576,7822311287950268309643),(581,10201333784),(587,8264852999535111446558),(589,1139539913442173043),(593,1139531664151781490),(595,72845344589573134576918664),(596,131954348638238),(597,123709286916241),(599,66800678634040638034854036),(600,8855446083206707806350),(602,15503867927),(604,14832738439),(606,14295916658),(607,16174424199),(608,129207314342035),(609,9150449853955188408377),(610,16926990841650492131713038),(611,14698569842),(613,14161174642),(614,120410684416114),(615,119856834863219),(616,2892087),(617,1085495068377850032),(618,4125806661722910743014263376384913609589063714),(620,9150593953747551846433),(623,1085496717510680690),(624,134705946779861),(626,9335106470618532126928),(627,66196068168295132548989075),(629,15772377289),(630,9297807599668830658575),(633,1671321),(644,6490985159134950370192605347315744),(645,1139539913441747059),(646,16711778457),(647,542278794823679445675146977338),(649,936857585822449803),(650,4665493998454194643506903682244640),(651,105563720744993),(652,8264852999535111446559),(653,129207314825425),(657,56826413324833400894414988),(658,132504439890062),(660,66499000698567076326113426),(664,76170591763467142023053466),(673,1302635),(678,123709890977992),(679,8302021236950171861131),(681,1013430323420307610),(683,121510733349021),(685,9298240006267967611082),(687,27808651527870649867649046),(688,110510986125426),(689,126035128862779262621941786),(690,136904298963101),(692,1139527816330846322),(693,76472638710391065552306209),(694,1017933924792713330),(698,120960977551507),(702,129208119517298),(706,1621353595046060072),(707,129208120270962),(708,15705358563),(709,15436898419),(710,139104395935945),(711,132506722214088),(712,127007083077774),(715,132505379848331),(716,128658297323616),(717,131953878057007),(718,1139547611366039761),(725,72846304049974937956704399),(726,226507516444728),(733,2454431560583041301546289728946210),(734,5718927555996428787726),(736,13282160193960348811304),(738,67706930105748257946779681),(740,123709823385753),(742,128655746654272),(745,1080992019110232232),(746,136355080093864),(747,129207314366578),(749,8264929558523847909407),(751,13651113095330942828587),(754,16175046832),(755,8486511167094544711713),(759,1139544861915750605),(762,128655813328926),(767,129207314808974),(768,1058458625931321514),(770,9298276029017134923869),(771,76171514199765411257778348),(772,8633787881006215995425),(773,9335174029561348718773),(774,1135037413930401964),(775,1135039063399170220),(782,1085494517749522601),(786,940931148534666677368243314720),(787,132506923409606),(789,37783101264017565484982304),(799,716158662482206859),(800,8634112174819372351602),(802,8634116677870048886922),(804,544759813427198308464242081834),(806,136904298733725),(807,124808731189362),(808,120406120915058),(809,124256760275058),(810,134154512908402),(811,1099002567986659442),(812,9150643533480057020530),(815,1693419988063002680),(816,549957784193497929607120731413282958934050),(817,127004264546449),(818,13724918087124272185396),(819,1013393482733314071),(820,5132046387853694033956232042569760),(821,139104933027954),(822,13023964301730452537376),(823,11806461178467179749408),(824,131957100052504),(825,139104664068210),(826,129206844530827),(827,5821630970221717283651234472132634),(828,13873000950870357991480),(829,9335137989766931775669),(830,1135043461982617715),(831,9150688572223633391731),(832,1135030266030686301),(833,36573585072016539659739153),(834,138555110105268),(840,596758131850761236812049498227),(841,1008905284121591904),(842,8633940996796946661425),(843,120960977641626),(844,8043645193034236928064),(848,14020088509750865256508),(850,136355549880488),(851,544755279439118145865691332752),(852,36574286124867378231902233),(853,1135012671697158205),(855,1053937979980242959),(858,1085494518957392049),(859,37783212025555599678210098),(860,14351864145614343323654),(861,18136064199188913963876374),(862,14315123789751604543522),(863,1008911880251703329),(864,14942159955973048975366),(865,15089733908562725388294),(866,15089887040847405711394),(867,3449143),(868,3481903),(869,3514655),(870,3547451),(871,132506923622619),(872,9298167906338033598497),(873,3481873),(875,3579082731498653696032),(877,4543804506496306407394236171370529),(879,3449113),(880,3514649),(881,3547417),(882,11806461178465904492561),(884,1121528811319795827),(888,9150593972441799458873),(889,3547423),(890,864775251229229120),(891,14647165183078376472610),(892,569510452340436130371662635030),(893,1783487032204247086),(894,309520072249192106574746091552),(895,9298167939323516395550),(896,262473513392659557448776220682),(898,6862873374452841963543),(899,3383599),(900,1013426478418231360),(901,1139543212648112304),(902,3186995),(903,14315123807345938333762),(904,1589849285690908694),(905,864778000075456545),(907,131956899332249),(909,3547447),(910,15237528551280588808230),(911,3416379),(914,1711498158918041660),(915,9150404784419448447030),(916,15502336015),(921,3547457),(922,14942313105852063088706),(923,16617236399593237087901235419493253126),(924,711649014735487006),(925,1035908187906162790),(926,132506252296334),(927,131956428505135),(929,9335169526510470668403),(930,139104395993248),(931,1080959577744744497),(932,527426233476221922196874985610),(933,1117019163707097185),(934,37783211921946417352228890),(936,1080944184179867760),(940,1139543211574141042),(941,702641815480746012),(943,1116972981198831736),(945,1116998272919207993),(946,132506251927705),(948,123709823385745),(949,986388934044049522),(951,131956832157786),(952,1053922586415644778),(953,111611974123661),(954,76472675576862014193336434),(955,7121294485151041167390),(956,1022612221130992629449635618845),(957,3416435),(958,3449203),(961,106115086336030),(963,596758433233301089616807788576),(966,4464634536726974890016),(967,623996742093032377856596467912),(970,37783396492986988307603485),(971,8892199937224012447774),(973,3416445),(974,41875550185329618828039415127968317470),(976,4464621025926280839200),(979,27505276271257128777539606),(980,864778000343892001),(982,792356585627693820366824071199),(983,37782510941170765541015584),(984,4612208495364301086752),(987,34155733486830477442940945),(988,871585958248666644077842006032),(990,810742502202146832),(994,66498041229166870657138828),(997,15772377292),(999,810742502202212376),(1000,132506990420113),(1001,1116992773347090489),(1004,2515308503280075556285756197109812),(1007,58033826439365945212018721),(1011,94905288935630121780789279),(1015,427413762655321143917864083924467887513646),(1016,563003284097794077),(1017,67705675727151245697269793),(1020,9335137998015349620851),(1021,8855419042361449373723),(1023,810742502202245148),(1027,517286689366230118061172669833153459150879),(1031,11806208973589243494429),(1032,1058472916629209118),(1033,1040455773434790035),(1036,129207717552242),(1040,16108044481),(1044,132505379463303),(1047,240188176272882659873069162527),(1048,1058466322378703002),(1049,842271545871089778),(1050,2535585955985303143781221217329166),(1052,837749804301860922),(1054,864771402066083904),(1055,132505178153105),(1056,126458870882400),(1057,71032472414028946530689139),(1058,1008886590141939808),(1059,7822338331537795268742),(1061,1040448075578064998),(1063,1053962173062168714),(1065,72846451587898731352277106),(1066,76171514199739022441808041),(1067,76473708761179823500034248),(1069,11806208973589243469849),(1071,1135006073687965820),(1072,10551947455322220896270),(1073,792356585627693820369307140151),(1074,120410080493682),(1076,309514329630138468605683433504),(1077,70730204169233127588348042),(1078,7708093146764150929878369727389722),(1079,10067492999),(1080,711654512695975969),(1081,8523413684433464844422),(1082,1139547610761887858),(1083,119856365101171),(1084,37782916774043986778521632),(1091,13959831687),(1103,1035915335268647046),(1107,127005875134578),(1114,127008425853042),(1126,139103389261938),(1127,139103993290866),(1130,10268893326),(1137,16108011713),(1145,1810641),(1147,139103053766856),(1149,1843404),(1150,139104932814962),(1151,777500097263769101223275757627),(1153,76171477031524700146016371),(1155,124806650757288),(1165,990912325082046578),(1169,9335038901779036323954),(1171,126453434687504),(1172,130306356625550),(1173,13557637262),(1174,16108011694),(1175,3383583),(1176,11843075425293813653526),(1177,2398346975798534291481),(1178,10551947470165694996502),(1179,6420237140058287759494),(1180,129206374768782),(1181,112713499271313),(1182,9298140884736309698590),(1184,3449209),(1185,3088705),(1186,1085496716571394186),(1187,8264979067335235330075),(1188,1139531116342476954),(1190,16711950540),(1191,11806479223652350337056),(1192,127007150432391),(1193,4464634536726169583648),(1194,9150670557827942711496),(1195,8486484160886587252763),(1196,37782289463144991374442527),(1197,130304208887976),(1198,3088695),(1199,122407096840658888262115334),(1200,3383611),(1201,2040012),(1203,8670987639222433071242),(1204,123709890822301),(1205,1053969321029140684),(1206,129207382008018),(1208,120960977551474),(1209,837768498281513018),(1210,139104396075212),(1211,14228791441),(1212,132506252443808),(1213,8855419025868775497821),(1214,8855301932278463569979),(1215,121510330515570),(1216,16108011627),(1217,10551947470165694996494),(1218,86441775180659589822799886),(1219,80274080784414),(1220,109411071475728),(1221,1139547610090455154),(1222,123708346867854),(1223,11437526296992653131814),(1225,132505379881158),(1226,10551974489564368805902),(1227,2629947),(1228,309514328670813196232205615135),(1229,1139543212648366288),(1230,1085491220020101280),(1231,15503376526),(1232,129206643695786),(1233,1302631),(1234,1139543212648317130),(1235,19647258394216945615552526),(1237,12952387614),(1238,1139531116543623282),(1239,3121523),(1240,3514721),(1241,86441553675610017862246425),(1242,1139543210634641553),(1243,1292586425543950368),(1244,123708615418001),(1245,309521584070549411513952895005),(1246,1040456322720718962),(1247,3383643),(1248,120410617725067),(1249,122105197422654854925770786),(1251,1134987379708313724),(1252,123709890978001),(1253,15503851722),(1255,139104597410001),(1256,1139531116476686490),(1257,132505379897520),(1258,3383607),(1259,4464634519132641361952),(1260,2629943),(1261,19647073926779507122053142),(1262,9297807598024261525520),(1263,869298643206906003),(1264,16926990841650492131721238),(1265,120410617364630),(1266,136355146301553),(1267,32947139632030936394186758),(1268,864778549428609088),(1269,129206375014545),(1270,139103053611165),(1271,9298276030114096889970),(1272,9335169526508390031475),(1273,986403230916870298),(1274,3416411),(1275,313091682872998208164800610350533086134406),(1276,13960290446),(1277,69823804902845401987997718),(1278,1085494517078286505),(1279,1053962173532438726),(1280,120960977617035),(1281,131957100101662),(1282,1139531116342493384),(1283,8486340029205837258813),(1284,136355617005793),(1285,9298212941231439749181),(1286,19647110820264355939139598),(1287,1728654),(1288,869296444452053127),(1289,132505111175335),(1290,16174973137),(1291,16108044518),(1292,14832722120),(1293,16174882992),(1294,1080987069159964814),(1295,16108044462),(1296,128657893621807),(1297,128657894260832),(1298,8892141388779454971934),(1299,10551785325185745502233),(1300,1135039063399211180),(1301,98416425255046),(1302,127007552839815),(1303,124528251687765580307496985),(1304,3383667),(1305,1116998273120780461),(1306,7084382987553988771984),(1307,37783211921949166198521888),(1308,127008761110663),(1309,13288718417),(1310,596749969571990183645884940344),(1311,16980254908),(1312,16980476117),(1313,9298275992726473170974),(1314,3088755),(1315,8892398125847945208020),(1316,455612715245090992391564951686),(1317,9150639008432972570679),(1318,13651153631026661179442),(1319,8265127720761850642528),(1320,121510129402006),(1321,1139547610090717298),(1322,1116976274834137143),(1324,139102516559986),(1325,120406859235442),(1326,1693419988129865753),(1327,37783211994004011390222378),(1328,129207784136843),(1329,129207314727054),(1330,9335174000970690699378),(1331,129207784038539),(1332,1058472916428152946),(1333,1139543212648317098),(1334,76473450484245341574242449),(1335,7084369466306188484638),(1336,11745280135),(1337,123705595469969),(1338,1058470171944370350),(1339,139104060407989),(1340,11585073225236054728730),(1341,9335169526510873321587),(1342,15503884430),(1343,986399382491603098),(1344,9335169526511208620205),(1345,1139547610493157490),(1346,129207314825370),(1347,128107802738802),(1348,9335151511563212128460),(1349,37782510941167466200686609),(1350,1139535512979595432),(1351,19647221500728248306376718),(1352,139104396034273),(1354,9335169526511208865992),(1355,15503802510),(1356,13959913611),(1357,5903674262249538699403),(1359,15101288651),(1360,15772426443),(1361,1139547609687883890),(1362,15101304989),(1363,16174891209),(1364,120410617782426),(1365,1040455772965093550),(1366,136904701460625),(1367,7711459685072970612876),(1368,7084401006900703273116),(1369,14832763022),(1370,98967590600871),(1371,309519467786282299260091490318),(1372,120409946300555),(1373,132506252296390),(1374,127007553306825),(1375,3579082717203525926944),(1377,891800697821118603),(1378,1139539913039519898),(1379,129207314809030),(1380,1013430326775750810),(1381,14094508182),(1383,127007552954503),(1384,157786428899360),(1385,436899193714614294),(1386,8154158991850325925910),(1387,851282596369686674),(1388,27808651491856696322809878),(1389,1418651476888338446),(1390,127007620407462),(1392,129207314366606),(1393,15503794342),(1394,87421308977176),(1395,1085497268072095913),(1396,1121520564311597170),(1397,132505110650929),(1398,13873037025297109024817),(1399,1085491219214500000),(1400,3579028655864109285390),(1401,95668115750942),(1402,711654513233231905),(1403,15503868054),(1404,12765709902292852490266),(1405,7674737343058112921744),(1406,3579082731498653351962),(1407,15503376467),(1408,1139539913509396685),(1409,139103993348301),(1410,114362498146449),(1411,131956630470770),(1412,15503999142),(1413,8043600154838469697559),(1414,3579028655864109285398),(1415,1085494518957400233),(1416,1017933924591100018),(1417,1040455770951762054),(1418,129207784661162),(1419,55616491349509745386070151),(1420,1121528813870358728),(1421,9150422813657874776121),(1422,13960298631),(1423,129204025663563),(1424,711654509541597217),(1425,9298244509318241714379),(1426,86446239720617418101612566),(1427,11437499272096421175334),(1428,72846488431799445993488416),(1429,1085494517749383321),(1430,106390084321065885076029457),(1432,1121523315976364201),(1433,626472622171607639805522198643),(1434,1085496716772851885),(1435,1581163),(1436,74962293205176722878677106),(1437,16712081639),(1438,15571148966),(1440,3579082717203458818077),(1441,15571149026),(1442,12765561280205473407007),(1443,74961665912330613857763511),(1444,1058466873409683661),(1446,986403777451049072),(1447,119860928594035),(1448,3514715),(1449,4464580475937112916000),(1450,1139547609687761010),(1451,14020088512500852293692),(1452,792358098593123057195991621664),(1453,123709354016928),(1454,132506923622514),(1455,777502511240898437642916806682),(1456,27808651491856696255627278),(1457,1288108110657085466),(1458,5132046386646391757549858316468368),(1460,309521584070553915114050027549),(1461,127007687368839),(1462,1058470170803470504),(1463,127008760782983),(1465,284744042757759830836367278102),(1466,71032730726999372837544074),(1467,1139544860908806301),(1469,9530122315),(1471,11843327641718031310870),(1473,132506923581645),(1474,131957100593242),(1475,131952066560054),(1476,86749319824808418597928985),(1477,1139543211641249949),(1478,120410079993883),(1480,131957100298294),(1481,3039579),(1482,136354475909272),(1483,27506087995559712257204238),(1484,8043618172539877081231),(1487,3039585),(1488,1302641),(1489,1666456664415027250),(1490,134150821666930),(1491,7121289985949594493065),(1492,131956831862838),(1494,810742502202261534),(1495,277331515939561726010775109666),(1496,132506655146185),(1497,136904701657289),(1499,132506990485703),(1502,1139539913106628796),(1505,1013424279126278301),(1510,1121528813870227632),(1512,1085496717980950733),(1516,4612208489316584226848),(1521,8265123232005697019962),(1522,129206576210059),(1523,71335294236808805858263178),(1524,1058466873409265803),(1526,1139539913039519931),(1527,126456051449903),(1528,29319845686869884500394006),(1529,139104396075209),(1531,9150593972440189042721),(1536,9298244509318174605513),(1540,1085496718383489169),(1542,1499182),(1544,9150449851754554531870),(1545,15705358495),(1547,11806479192865622130720),(1549,11806479192865622065184),(1550,9150666030035837517881),(1551,1139544860908806325),(1553,990912328102027403),(1556,7084346957107501006992),(1558,8892141388778314014750),(1559,9298244509318174744777),(1562,1932061834408574990),(1565,5050916748228279694518374927654944),(1566,128655074705455),(1568,53199119357155448965939336),(1569,1013430876397363345),(1570,128658296782878),(1573,131951998918686),(1576,1581110),(1579,120410617364573),(1587,114360954577031),(1589,309521584070553912365539541018),(1590,9298240006262598221958),(1592,1116991675178483832),(1593,1008902534402867233),(1594,129206576586950),(1601,990912328102273181),(1602,1080990369574109323),(1607,11437499272096421175318),(1608,1053941280395296874),(1609,139103993176234),(1610,1035908187906162735),(1613,15705358383),(1614,1008893188151312417),(1617,9298275991627162722397),(1618,1035926881885814886),(1619,96718677800160054364004384),(1622,6789108968389117878408),(1624,7748434236364347834515),(1625,2398328957001978265617),(1626,1085497268072161446),(1627,122408351372412926619615298),(1628,129207382007955),(1629,129207314808967),(1630,8356976741354039034996823241007136),(1631,117570471175457090184601610),(1633,8855419025868774957083),(1634,132506923409578),(1635,1085496717511073962),(1639,309514329630138465305336471574),(1640,9335137998015349260457),(1641,126456722620463),(1645,11843327642267988451354),(1647,129206576586894),(1649,15975290227836303171598),(1650,132506721984657),(1651,262474119626695491017844785186),(1653,1139543212648169648),(1654,1085491220019667089),(1656,8080538682834816122944),(1660,9298276025712023183453),(1661,1085494517279621265),(1662,96718529974000387191210001),(1663,132506654679185),(1665,2398324453952576544793),(1666,136905372278929),(1667,86742825904327641916506138),(1669,132506990280849),(1670,25233924197),(1671,76167713706561583562072155),(1672,1585335794821455904),(1673,981886983952621703),(1675,74054565611136138632970388),(1676,55617266144289887205113992),(1677,1053969321230549200),(1678,8634098644228005576842),(1680,869293696008462448),(1681,1080962878159519856),(1682,9298212975316300472413),(1683,6862891410292029530143),(1684,13909362977973501091862),(1685,1008893188419747873),(1686,708177872841491411418101317646),(1687,309519768837001462063827255318),(1689,76471642491624498616574016),(1690,981883686357368922),(1691,9335137998015349399721),(1692,131956831895610),(1693,8634085138376321482785),(1694,869295894763380881),(1695,1085494517749383337),(1697,8043649714780571410522),(1698,76473450479738993033724076),(1699,1080990364205138054),(1701,9298140900131283918875),(1702,8892384612849033019568),(1703,8892384612849032896657),(1705,124806851911818),(1706,136355549864162),(1707,1067474072664383642),(1709,702645114417717281),(1711,66496823744058005826723980),(1712,15503851595),(1715,8670987639219748421766),(1717,8855148809893817745441),(1718,67706967192906584519057504),(1721,8486484144393913065499),(1722,1008911881929359393),(1723,131956831944768),(1724,138554170458236),(1725,128658297012282),(1726,128658296766492),(1727,128658297274458),(1729,138553901154417),(1733,131956832206944),(1734,126454440779806),(1736,981871590654828571),(1737,1585329197751197713),(1738,1499243),(1739,136355549855864),(1740,1425521),(1741,16108011703),(1743,720663361889681547),(1744,9298240006267967594643),(1746,131956831666206),(1749,1008911879848984609),(1750,55616380669045303061651592),(1751,74962256293708263219937418),(1752,1139531116342124698),(1753,8486367051903113371681),(1756,128658297061440),(1757,1053968766440915078),(1759,15705358519),(1760,126456319918127),(1762,138553901154351),(1765,1425511),(1766,1058466322915270815),(1767,1067482319538487494),(1768,1080980472493310064),(1770,309521584070576447956265164832),(1771,2312442299146564760276648040136722),(1773,12765561280206010277919),(1774,8782716688776668839248514517295126),(1775,8634085138375918829601),(1776,55312968343251016309014559),(1777,1581102),(1778,126456790499358),(1780,11437526317883373985814),(1782,1302574),(1783,11879669806),(1784,138554573111420),(1786,27808651491859996669722653),(1787,76473708761182573486997692),(1788,131957100331066),(1789,96723215973969593341706272),(1791,8486340029207381065789),(1793,127008291553485),(1797,1531950),(1801,309512515282083774287235506190),(1802,114362498031755),(1803,10551803340134145040398),(1804,127008291078291)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573325 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x694474811f0f85 0x20144138d6b0352 0x22ec189893282e7 0xc4e41383d104f7) (w 0x24a41bd807315b5 0x15542f885e904a6 0x3684228896d02e6 0x54c06a8133142e)) (q (w 0x2294173815b104e 0x162c6cd888d02be 0x25b423585fe82e7 0x34c20f85890f96) (w 0x117603980d381aa 0x69447481e50f85 0x20144138d6b0352 0x3342b0854c834b))) (q (q (w 0x5cc50b80d512da 0x158656888e88aab 0x15542b0845d1c2d 0x69450b896d0a66) (w 0x56c41380d502e6 0x54c402815f114a 0x57c0668e1882bf 0x1e320b9c76b02bf)) (q (w 0x24744748349035e 0x104c2998503022a 0x1f9432a865b09d2 0x41c07e80cf104e) (w 0x57c2968aa914b6 0x19520d2c88d099a 0x5cc0d2445d8d0a 0x6960da826282e7)))) (q (q (q (w 0x24515815f13c5 0x204a06bc0d7000a 0x57c0b98a85042a 0x57c5428a1684c7) (w 0x15541ed82628aab 0x13245428a1e84c7 0x15861ef855582be 0x30745d9855703e1)) (q (w 0x1b1c0f8cc8f142e 0x132454282150e42 0x5cc452832302be 0x1c540f846e781de) (w 0x57c2648a85042a 0x3bc0b988a50646 0x177462b86a283e3 0x36c448f88bb072a))) (q (q (w 0x1e6c4528a851226 0xb9c373837503e2 0x247c45d839502e6 0x22940af84c91b62) (w 0x3d40d68d2e83e3 0x3843f286e78686 0x5cc45d81f101b2 0x35c2b08827114a)) (q (w 0x57c2648db1123e 0xc4a06bc55507a2 0x1c5c50b41f18752 0x35c0f887e50627) (w 0x132454282150ac2 0x35e2aa817302be 0x132406b82631119 0x13245428a1f07ae))))) (q (q (q (q (w 0xd7469140d782be 0x2dfc407415f86c2 0x287c120892c82e7 0x98e288896883e3) (w 0x1ab2078c1d101e1 0x3840e5818108ea 0x196c48f853312f6 0x26c43468d110aee)) (q (w 0xdb439787311282 0x23a448e8c1d0392 0x1f0c28084f30a0e 0x236c1ef809f01e2) (w 0x3ec1e988bb01ae 0xf7c49641cb87ba 0x72e0e5812703a3 0xf7c4968061143d))) (q (q (w 0x70e1a181c286db 0x120c4cf8447142d 0x14462598ba28753 0x15564968af71626) (w 0xf4c39981c31175 0x155433187810f86 0xb9c1ef809f125a 0xf7444683d9114a)) (q (w 0x1f94002836d020e 0xd0c42d41c38396 0x98e13185c88397 0x2a942c0849111f5) (w 0x36e06d8c0c86db 0x12460e18827072a 0x124448f856716a9 0xf5469188a50ff6)))) (q (q (q (w 0x209c06b835706b6 0x78445d81a10386 0xd5e1b681df0f86 0x1ac43fd838d1265) (w 0x1f942b3866b16ee 0xd6e0f088bb03b6 0x22943fd83951265 0xd6c48f83d70923)) (q (w 0x22343338cb3013e 0x70c41380d706ae 0x78445d81db0fca 0xcec1b681df0f86) (w 0x1d1c03c831e86af 0x1fec1adc3db013e 0xcec1ab836b07aa 0x6840e1882701ae))) (q (q (w 0x1f0c0f088bb03b6 0xd6a1abc36d03be 0x1f0c3f2891d06a6 0x35c0e188270ff6) (w 0xe341ca846c86b7 0x1fec1ad80db06d7 0x70c41380d7114a 0x78445d81db0342)) (q (w 0xd5c1b681df0f86 0x32cc70540db87aa 0x22ec3f2834306b7 0x199c0ef87c303c2) (w 0xdb40ed80db111a 0x1a32236c1c3104e 0x250448e86b10cb6 0x1bb41c6836b0ace)))))) (q (q (q (q (q (w 0x12444d98933123e 0xd0c23688a50ff6 0x22ec1ab80db111a 0x6840ed81e10fca) (w 0x209c06b88db06da 0x76c13140db8386 0x1d1c217831e83b7 0xc72131c827013e)) (q (w 0x70c00283db012e 0xd5e0658d9b0012 0xdae45287fb16e5 0xdac0ef835b0f85) (w 0x1f940f088bb0686 0x1404333836d0342 0x209c06d8357111a 0x29e206dc0d70386))) (q (q (w 0xf5c45283d112fa 0x70c41380db1986 0x63c375871f01ae 0x209c06b80db1986) (w 0x129423f41df8386 0x107447d8aa1012e 0x77c4968a1f063a 0x77e0e18009000a)) (q (w 0x36c0ef85011ad5 0x70c413820d0386 0x30344ac88a483bf 0x247c0d3882711b6) (w 0x35c0e183cf1176 0x36c0ef888d07aa 0x8546aa8a1683bf 0x77c27f88fb0936)))) (q (q (q (w 0x7861e881f083bf 0xf6c44683d704f5 0x7843f28cc303e2 0x77c06b88270a02) (w 0x244a06dc1c301b6 0x366c04f80610c32 0xf6c50f41df87b6 0x344067845c83c3)) (q (w 0x78c01c83bd1b5a 0x10943ec40cf8416 0x1a3c2bb8d11061a 0x24bc4a087530d1a) (w 0x63c58689e10dda 0xc441bb88a481a3 0x19543ec82df1066 0x1a3c2bd865b084a))) (q (q (w 0x1c7c4a087530d1a 0x1437586ed125e 0x247426588f90012 0x236c06d88e90a72) (w 0x12241d4427b81ae 0xc4603980ef0af6 0xcac2d2884b1215 0x1a3c32d865505be)) (q (w 0x1d5c38d89410d1a 0x64403983110eba 0x13ec2798acb04f6 0x3d43f284cb01de) (w 0x36c474891d01a2 0x209c47c80d711b6 0x9ee0ef888d0386 0x26043a0845b0885))))) (q (q (q (q (w 0x2bdc3f286c309e6 0x3bc07a80f90096 0x26fc0c781910a3e 0x15dc3ae87530de6) (w 0x209c46d8851016a 0x35c06d88e90386 0x11d4279404b8362 0x1f941e681d902d2)) (q (w 0x30741a483bd0d66 0x25ec29c827b123e 0x236c004804b0a66 0x36c47481c301ae) (w 0x77c48e84cb111a 0x2bdc49d892c8097 0x1b456580c71432 0x3f427981b30f86))) (q (q (w 0x20140d787e50996 0x23a40e188270352 0x76602581a101b6 0xee44ef815f019d) (w 0x1f943e1880503b2 0x6bc0d981a91176 0x70c413804b036a 0x22ea025c0db11d2)) (q (w 0x2a8c1c683bd1266 0x15dc6888533123e 0x2b4c49788050ea6 0x33e0d780f5031e) (w 0x33c0afc5070fc9 0x236c0ef888d0096 0x23a40e1882701ae 0x132c658404b81b6)))) (q (q (q (w 0x36e0d886c0819f 0x1cd20ecc1b10809 0x6c438741df8362 0xc460d886b884f7) (w 0x16ea1abc1b112bd 0x6c465b435b8362 0x1f60d8807c86db 0x302202c1b1197d)) (q (w 0x6c40a240c18362 0x10be0d88736828b 0x4ea03fc1b100fd 0x6c4095413b8362) (w 0xd3e0d8834e8257 0x8ea0d8c1b1089d 0xf5c4968a1f07aa 0x45c0b685768887))) (q (q (w 0x1bb449786df0ea6 0xd0c07a8933144e 0x69445d416d836a 0xa9c04f41a591d2) (w 0x1d444de808f104e 0x267c57b84cb097a 0x23c3a8444f9aaa 0xa061eb828088bb)) (q (w 0x4da236c18b0a31 0x2409141378316 0x11b623684968247 0x219223acb4f15ed) (w 0x114c495449788a6 0x2a6224dc49700ae 0xf74004852908d6 0x125c0ab83d5098e))))))) (q (q (q (q (q (q (w 0x25fc19a8a508a33 0x14a424d85190826 0x125c263800902ae 0x270219ac3dd07aa) (w 0x125e20e859709ba 0x125c2c5449b9b7e 0xcd619a849b0292 0x185430d8a971215)) (q (w 0x27c02b833508a6 0x2a3c3e1449b87b6 0x185445d88a5100a 0x23c04f82b91896) (w 0xcd40398083011a 0x114c2164335879e 0x11fa19ac49b066a 0x114c55c8417086a))) (q (q (w 0x22ea19ac3d5066a 0x27dc359447f8c2a 0x23dc25d892914ee 0x55c1eb892b140a) (w 0x2a5c19a805d07a2 0x126e047800308a6 0x285425d88f31401 0x174241858b190a)) (q (w 0x14660478453152e 0x8c430786310559 0x25fc17e820b041e 0x11ac2c485710bda) (w 0x14644b8856d0a9a 0xc02e81570936 0xf5c241892b0012 0xcd40478453152e)))) (q (q (q (w 0x1760478453085a 0x245a118c6111005 0x222c45c88a3194e 0x52464d42ad9232) (w 0x219402e809f0b16 0x114c29783fd08a6 0x162c4798970866b 0x15c22981490bfe)) (q (w 0x17404f8c9b066a 0x114c19a8057152e 0x27c53a8c9a80bb 0x17465c8d668293) (w 0xcd62ba805d03f6 0x9ea229c4c70a59 0xcb432f82e90622 0xba617d856c84f7))) (q (q (w 0xb3442f8a111a31 0xd403680ab05a6 0x6cc0da87c91182 0x20b40d088ef0da2) (w 0x6ac28087ea85f7 0xe44ef80c68937 0x68417d80ab138e 0x6bc3f581b51182)) (q (w 0x23bc0d987c900da 0x2bc23586d1105a 0x6cc3e4806d0342 0xbee368882d11de) (w 0xb641638d99123d 0x277c5d345199182 0x2cc0438039138e 0x6844bb851905f6))))) (q (q (q (q (w 0x6d4460806d081a 0x1f240d787eb0da2 0x20b424d88ef0366 0x6ac27987ea85f7) (w 0x29840cf41ab85f6 0x16243278b6a85f7 0x14662598b968937 0x124c2fc83b31289)) (q (w 0x14a64798c748767 0xc22297cab30b01 0x21ba11cc23904e2 0x29cc3f2410f821e) (w 0x8bc0da81ad11d2 0x69e45d8827034e 0xdaa0d6ccdb07d5 0xdaa0dac34301ea))) (q (q (w 0x124380422f84d2 0x30740da815e8613 0xc4a0afc3e30646 0xc4e0da87e5042a) (w 0x2584395815f07d1 0xdae3fd88a514f2 0x10ba2aac0750809 0x15ec21380110a6e)) (q (w 0x26c408d81170aee 0x278402387190dc2 0x3d40d784c5065a 0x440a081b0808f) (w 0x63c4ca85770af6 0x1b8436589b10236 0x2bf2008c0f5035e 0xbbc0a085370c86)))) (q (q (q (w 0x1b64386831103b2 0x2ec26d80df0daa 0x46c08b84290026 0x302009c30d035e) (w 0x5c29b842504f6 0x26542bb857b0282 0x1b8c497875d031e 0xcbc18680130dba)) (q (w 0x1e4438c8a5d0d1e 0x6bc07a80470022 0x4e18886bc8023 0x5e65d84510669) (w 0x44c2b983df18e5 0x81c27386fe808f 0x3a41a48a2d147a 0x290c416882b00ce))) (q (q (w 0x17ec5238777175a 0x33ec67584330032 0xb646858cff0066 0x179c1e784a119ca) (w 0x32742368825104e 0x44c0d086bf15e6 0x27c30d8615078e 0x6bc02383d30033)) (q (w 0x7c45b40bb8ae6 0x2ec21d88bb1bbe 0xf1c0e381130342 0x6404f861b0c2a) (w 0x7e2b981af008e 0x6400f83d31b55 0x15cc08981af008e 0x1f0c0d988268033)))))) (q (q (q (q (q (w 0x33468b867c803f 0x28ac16186590642 0xd74524812309e2 0x32740d083b501ca) (w 0xd741b087bc808f 0x10c09986da8177 0x87406d84e306f6 0x293433080bf052a)) (q (w 0x28c410c8c8f164e 0x1e4c3c4871b0d9a 0x28542db80e70d16 0x290c31d86370926) (w 0xfc413785fb105a 0xd941f98bad1056 0x186c64e833b06ba 0x209404f880d103e))) (q (q (w 0xf3440a82e7078e 0xf4457983cf0066 0x5fa021c3d30eee 0x1ce466280cd00e2) (w 0x394524812304d6 0x10c1fc82cf0f2e 0x209464e83cd0342 0xf4c3bb83d1078e)) (q (w 0x13a441484ae8087 0x3941908cc50d4e 0xfe4167879704d6 0x124c27940718006) (w 0xfcc2fd863b017f 0x1418280711422 0x32740d087770086 0xf3c1e683c7104a)))) (q (q (q (w 0x161e883d315e6 0xe3435b85831685 0x20b452185f307f2 0x334457383610dd2) (w 0xb9c00282d50b8e 0x2bcc4128823102a 0xf341e780330342 0x186c1e98c9d078e)) (q (w 0x16ba002c3d1013e 0x197435b85831312 0x27c30d87bf05ce 0xe3411d87c90f66) (w 0x181c2f983f909b2 0x171c6688ae706c2 0xcc0d0820905aa 0xf4c64e83cd079e))) (q (q (w 0x186c3df83c70f82 0x1ef2021c3d1013e 0x1a9a038c3b9076a 0x5f463a8021095e) (w 0x18cc31782f70b52 0x12642c786a6819b 0x11a06fc0e50926 0x17e42f1850d163a)) (q (w 0xac06f899b0c6a 0xb3c3de80e5019a 0x32741e781a107f2 0x2914345402b80e2) (w 0x161c17389dd0c8e 0x18dc2db80270b06 0x2ec26c83f10bf6 0xac19d836507e6))))) (q (q (q (q (w 0x1efc3d9804300e2 0x7c00281b30f82 0xf1c64e86150c36 0xf441e983cd013e) (w 0x161e780330ae6 0x7e1ba8295013d 0x1600283d310e1 0x1f0a015cba11175)) (q (w 0xe1401581c91742 0x21ca015c573000a 0x10e1ec83dd16ea 0x16a459a8a350c79) (w 0x1792023c47b08fa 0xc645198183146a 0x292402385b30b86 0x284c5714071845a))) (q (q (w 0x33143a48a150826 0x82417f826b01b2 0x2d7402180710416 0x3ec0a580e1033e) (w 0x2ee1ec83dd001e 0xf1c3e0808d0231 0x2e404f861b0f7e 0x3a62b98005070a)) (q (w 0x18b40988a3305ed 0x16d42d7801d0b86 0x2ec05f8ace803b 0x186c3e087bf01d2) (w 0x68405c809f078e 0x6fc1c280190382 0x2e60158573000a 0x34fc06c87491429)))) (q (q (q (w 0x1c4105817505fe 0x7ec0a580e1033e 0x2b0c1ef85870122 0xf640df83850342) (w 0x34fa05dc3851aea 0x11c23d81310492 0x52c070819f00e2 0x6841c281bf07be)) (q (w 0x27a454d40478842 0x2ec2108047107a 0x6fc1c281a11aea 0x1c604682fa808f) (w 0x20f40a58043033d 0x6841ef842100e2 0x2854073801c8087 0x21cc1ef8acf07b2))) (q (q (w 0x6840238d750086 0x22da00ec1bf070a 0x40400e40439346 0x2e40e480430b9a) (w 0x140e083850056 0x62200ec0190ae6 0x260a015c06b0782 0x2d0a021c539136e)) (q (w 0x27543c4868f0b6e 0x2e543e54047842a 0x2e62d1864680e3 0xd2405dc0f513c1) (w 0x19ba074c2e701b3 0x1f5207dca79132e 0x225208bc8a90d52 0xb4208cc8af0286)))))))) (q (q (q (q (q (q (q (w 0x349c40a41af81fa 0x13240a98a848363 0x8262fd8d0a83b3 0x18643f186150fca) (w 0xf8c2ed82cd013e 0xd7c1da840284df 0xfe213dc6e90f9e 0x1f92161c2d306c6)) (q (w 0x3274137827b05da 0x6c204426f8f9a 0x51c20185030ba6 0x9bc105835f076a) (w 0x27c2b980190376 0x366442a87e48037 0xb4c1b182c3077a 0x6841e8801b0f9e))) (q (q (w 0x15cc00c81bb193a 0x13e4172837e8037 0xf8c00d85db013e 0x643e68573193a) (w 0x1f8c11d87e08037 0x51e04f83c70c36 0x3662137c3cf07a2 0x1f941fc827b858e)) (q (w 0x6413742c38806 0xb9c29c8c6a84df 0xef43ea87eb0286 0xb0a168c38d074e) (w 0xb442b98c9d0342 0xf3c01981bb0f9a 0x19742508a3c8587 0x1f8c1f887eb0a72)))) (q (q (q (w 0xb641e8809f0c32 0xb4464e82ed0fca 0xf3c01981bb0f9a 0x1fa413782c30676) (w 0x15cc15587db0036 0x15f200dc3d30032 0x272c2ea41bb90ee 0x13fc2c78a1905aa)) (q (w 0x12744bc8aef09fa 0x12846e78b1284df 0x239425f8d0b083a 0x27c30a861b11d2) (w 0xb0e1e782ab9446 0xb461fc8d3d1ad9 0xb9600d83d10585 0xbbe30d8b3d11c9))) (q (q (w 0x1cfa172c0cb05c9 0x6c17282d90196 0x134a00dc3d1013e 0x35ac16c88fb08e6) (w 0x6c23681e905da 0x327200dc3d30342 0xf4c00d8af508c2 0x80a0f4c5010037)) (q (w 0x13ca172c1030246 0x5ec01782f7892a 0xb94098817701da 0x78c01c8361195a) (w 0xbe0d0801b05a6 0x28440368435108d 0x310405580b10552 0xfe40b180e70252))))) (q (q (q (q (w 0x384015800c8157 0xac09681628057 0xae1de83f906ba 0x6141ae806b10bd) (w 0xee442f40b187f2 0x3f40d540ed876a 0x2aa0bbcb9900ae 0x217c0bb806b018e)) (q (w 0x3b41fc80b106ba 0x68400d802f0056 0x31c02b80aa8057 0x2ae035818502d2) (w 0x350c1fc835d1a6a 0x1a4c1dc80aa8163 0x2c429c82d106ba 0x68400d81e90056))) (q (q (w 0x622015c533005e 0x351a055c06b025a 0x4a40598105049a 0x13ca058c18901ce) (w 0x2ad405880b380da 0xd9405589071422 0x55c0a983f906ba 0x6840158533005e)) (q (w 0x4b40ee40b18036 0x68400d83f90162 0x9d45d740b18a66 0xcfc1a385dd0c42) (w 0xdd434686890d3e 0x28c436687890f32 0x31c44818a4d0f02 0x4a6259850705ce)))) (q (q (q (w 0x16dc2d085b11949 0x31c448186890c8e 0x1c844a0877d0a0e 0x4a4296813314f2) (w 0x151c2b682e703da 0x25cc0038ab50d26 0x65c4ef80ed120e 0xe341de83b50772)) (q (w 0xcc299802b0162 0xbc0f4801b079e 0xcc41e8801e8057 0x1e8c0c6871b0d9a) (w 0xb9c00fcb5718d6 0x31c2058c3cf0066 0x15b41738507003e 0x1ddc076890712e6))) (q (q (w 0xe341de83b50772 0xbc1e780330036 0x29d43b8401f8056 0x27c00389070c32) (w 0xd7401782a907a2 0x6c0d0801f07f2 0xd2c2ab80aa8253 0x7c1fc801b0252)) (q (w 0x141427340ab8342 0x6c00f80ab01c2 0x4bc050401f8342 0x24006806b02d2) (w 0x4bc47983668157 0x2ac096816309e6 0x68400d83f906ba 0x1a82055c01f005e)))))) (q (q (q (q (q (w 0x1b343cc8a790ca6 0x241c6ed874f137e 0x195a094c9730286 0x141c3428c710162) (w 0x25cc34981290966 0x350c56b80ed120e 0xed41dc877713be 0x7c055838d077a)) (q (w 0x6c1e780330056 0x7e1e6802f03d2 0x31a015c103162d 0x28c05380a91566) (w 0x23cc54c402f995a 0x81c033817f0312 0xd74072802b005e 0xbe30a8d208057))) (q (q (w 0x27c0d0801b0056 0xba015c01f058e 0xb1c04f802b076a 0x6a4349401f803e) (w 0xb0a015c7ff175a 0xac0d483d1059a 0x6c0f4801f03c6 0x20141048608805f)) (q (w 0xf4404f86150c32 0xac166802f0ffa 0x7a400f801b03c6 0x20941048826805f) (w 0xf4404f83c70c2a 0x78c015802f059a 0xae00f81e90036 0x290c5ab89af0c8d)))) (q (q (q (w 0x17ac2c185071056 0xb9c4d58619104a 0x28e1e88af2805f 0x1b440d8854b005e) (w 0xeec1d2827f0512 0xe3400d83cf0066 0x1fb40f4881d0056 0x34dc2c5402f803e)) (q (w 0x186441284a91a8a 0xf2c1e889ab0146 0x7c0178bad079a 0x7a400f83590056) (w 0xa2441f863a805f 0x6c01782d90056 0xf2c4da84f2814f 0xbc16c83cd014e))) (q (q (w 0xae00f801b0056 0x41431e8b2b0ba9 0x6c16c820b0a0e 0xae00d84fb0056) (w 0xbe41381a91009 0xf4404f86150556 0xac00f81e9079e 0xbe01788e8814f)) (q (w 0xac017827b014d 0x191a00fc1e9003e 0x31d2015c21919ce 0x107406684f301be) (w 0x39430d88e51446 0x82c16e83cd013e 0xd741da83f9041e 0x7a400f8d2b0342))))) (q (q (q (q (w 0x23544cf402f8036 0x7c002802e814f 0xdc003402f87a2 0x1fca01bc1031422) (w 0x34ac00d80fd0246 0x344a054c1e9003e 0x9241fc40ab879a 0x13ca058c3610262)) (q (w 0x2c4006806f80de 0x14c05580a90fe6 0x6c0d081830312 0xbc0f4801f1a56) (w 0x2ae00e82ee80a7 0x27c4ef80b18486 0xee401b80c507a2 0x7a400f8d2b00a6))) (q (q (w 0x31e0d0801b005e 0x31c3f980b1032d 0xdc1e8809f018a 0x7c69580530772) (w 0x68400d802f03d2 0x2c41f781308163 0x14c1dc80370152 0x7c695801b0342)) (q (w 0x1fca029c02f03d2 0x2c6695815702a6 0x2c43e2877314fd 0xfbc5248131007a) (w 0x6841dc80370152 0x7a400f8d2b0036 0xda01ec053005e 0x60c0c480b100de)))) (q (q (q (w 0x6c0d08053007a 0xbc0f4801f1a56 0xf62828556806f 0x90c1e880ab013d) (w 0x6c0628505007e 0x2aa01fc1e9003e 0xd841e8809f045a 0x2a401f8131079e)) (q (w 0x6c0f4801f0342 0x14c31d86a480a7 0x23cc098836506c2 0x68401f84f308e2) (w 0xfcc01b801b0152 0x684054803f0262 0x12e4279403f8036 0xde00d8037007e))) (q (q (w 0x1a4a01fc12d07f1 0xb3c3cb87bd0366 0x2c3f9405385aa 0x10742894007800e) (w 0x27c30d88e5142a 0x1b3c26787f280df 0x288c03788e500c2 0x27c00382e50c36)) (q (w 0xdc07380e107a2 0x7a400f8d2b0036 0xee401f4007805e 0xdc0d08005000e) (w 0x7c695802f00a6 0x1cfa003c01b03d2 0x27c0f4801f000a 0x27a002c00707a2))))))) (q (q (q (q (q (q (w 0x7e44f740078e7e 0x2e4c526401b83f6 0xf4c002401f8a3a 0x1efc0e488e4800b) (w 0x42c048402f916e 0x1ed40db87f6806f 0x36cc472403f9ab6 0xd404380ac80a7)) (q (w 0xf14279806d0342 0xdc2808005070a 0x1be0658712806b 0x2a635f80918346) (w 0xd601b8005006a 0x1c4c055c5010709 0x32c0d140b1800a 0x1404840c58d7e))) (q (q (w 0xe12063c501006e 0x31c066c6bf05ee 0xd60028037006a 0xde26481530a55) (w 0xd401b8c230425 0x1afa01bc005078a 0x141e28037007a 0x54c2b581aa806f)) (q (w 0x1afc00480fd0992 0x84a063c005078a 0x1401a80c700ba 0x1afc22684f2818f) (w 0xc5414340df800a 0x1324658803d0306 0x68406f821301c2 0x141e286bf006a)))) (q (q (q (w 0x54c109403d8d36 0xdc063803d02ae 0xde01a8005078a 0xdc002806f0a02) (w 0x68c0f287a8807b 0xde01b803d000a 0xf6083815b066d 0x7542a78d5b1079)) (q (w 0xd427b88fb022a 0x278c0808ac9007a 0x1404142406f800a 0x33c43ad81b9018f) (w 0x14037815d029e 0x1ef2037c03d006a 0x81410181bd1372 0x149c678875b040e))) (q (q (w 0xd4002815d029e 0x310a06fc06f007a 0x356c076c4ab022a 0x3b43da41058a02) (w 0x1fdc2808285036e 0x37c2a98005020a 0x1be0d0806f0976 0x3c0e08ae501e1)) (q (w 0x211441e81c9038e 0x1bc01e8035000a 0x293a007c05d006e 0x3c0ae814f0636) (w 0x1401b803d00de 0x24e464d400f806a 0x2b2c27d84130cc6 0x6fc1ef809f0336))))) (q (q (q (q (w 0x354002843b0202 0x6fc078800f02ce 0x3e002843b0202 0x67c02f89770905) (w 0x4040df800f0102 0x13ec00281a10876 0x10e2007c0050876 0x23944748663062e)) (q (w 0xf7c04f861b0c2a 0x70201bc3df1446 0xdc00281010032 0x198c17a889e8033) (w 0xd404480190c7e 0x9240204019801e 0x357a01bc0ad015e 0x5346cf403d8296))) (q (q (w 0x85429484f28083 0x2bdc589841d0996 0xd4191861b005e 0x1be04f80051b56) (w 0x211403783dd0065 0x40402083df006a 0x3560d080051b56 0xf74019806f0fbd)) (q (w 0x6841ef804101aa 0x146d58101006a 0x272c30d802e80df 0x171401e846908de) (w 0xf7c020809f09e6 0x646d5810100de 0xd400281a1001e 0xfc0b28bc2801f)))) (q (q (q (w 0x6842068501050a 0x3c47d800f000a 0x23ec23480368033 0x26e401a81a109fa) (w 0x23ea017c5010112 0x64007802f094a 0x3c00280cc801f 0x1c4c0ed87a88033)) (q (w 0x3c0028019093e 0xbe045809e8033 0x14a01ec281013d 0x3c28080051b96) (w 0xb2c30881a6807f 0x22c4f580af1a76 0x104c03681a1007e 0x64058850509f6))) (q (q (w 0x3c0028501078a 0x3c00280b1018a 0xfe23283fc8033 0x10600c84fb0826) (w 0x10403681270301 0x13ec0d085050826 0x1405580e10032 0x3c0028517001e)) (q (w 0x14e50c83fc8083 0x140401a804104c9 0x14144258005001e 0x2a400c859f09f6) (w 0x33a007c005001e 0x84c419815101c2 0xf1435f800f006a 0x9940314019800a)))))) (q (q (q (q (q (w 0x19c0aa8009006a 0xf1400783850032 0xeac0bf4041800a 0x39c4bb406381ca) (w 0x1be01c80ad155e 0x18c12f80590016 0x640aa838500ce 0x3c00286bf078a)) (q (w 0x105c20940598342 0x1a407384810153 0x1bc00583af02fe 0x18c02c804100b6) (w 0x68400c815500ce 0xe141e286bf001e 0xc041c54019800a 0x84c0aa825f07aa))) (q (q (w 0x83c03583af0a46 0x1afc00780350342 0x640028385078a 0x10616b84a68033) (w 0x69430886751a75 0x68427d84f30082 0x1afc00c800b0072 0x141e2800f070a)) (q (w 0x1afc1e2815500c6 0x2e0d0800f000a 0xe465682470141 0x3840318181001a) (w 0x684005821302a2 0xf1435f800f006a 0x2cc00c8005070a 0x1435f83c5070a)))) (q (q (q (w 0x2c08980908017 0xf6400580c7000a 0x81c00d4005801e 0x7ec5898c948017) (w 0x361ef809f07ba 0x21ba007c5fd10e9 0x3600680850216 0x34083808905e9)) (q (w 0x661d88036801b 0x640e688f30051 0x19c0408003039a 0x36006863f0202) (w 0x21aa00cca0f09e9 0xe0018a2d0842 0x2aaa00dcc9b1bc5 0x13ec10a83cf07a2))) (q (q (w 0xd61e88dca8053 0x3242014c0291212 0xf3c445810d076e 0x194407e81fa806f) (w 0x131c0538af7092e 0xe41e88b068073 0x246201cc3cf0ada 0xb2401b809f1516)) (q (w 0x1f042498d4d0c3a 0xf4c4128d4f09e6 0x6c01488b511b2 0x6c01480391042) (w 0x21d2014c3cd1146 0x380c4e58d2508ce 0x15dc2bd85330912 0x3d40c9892f0ea6))))) (q (q (q (q (w 0x1cc10a89bd104a 0x258c27c84631556 0xf3c4458005083a 0x326c1e880290fc6) (w 0x161201cc3d1013e 0x135c11f81df0ece 0x2974347842708be 0x1e2408d857b0aee)) (q (w 0x1061a486dd0ea6 0xcbc14c89950be9 0x23d4020892f13aa 0xd241e8809f000a) (w 0xa43f18039122e 0x17d201cc3cf1116 0xf3c445803901ea 0x19ba014c0290fc6))) (q (q (w 0x196c39986b1071a 0xe62bd89530eba 0x196c32e8b771231 0xb04246836c8083) (w 0xa4411a82010746 0xcb4197827705c6 0x1e4c399871b0816 0x1044eb868d12a6)) (q (w 0xc8c47a884d1146 0x143d086870a66 0x10640180291172 0x102c347848915d5) (w 0x26c439587890af6 0xc8c647871913aa 0x143d089130d0e 0x102a02cc0291172)))) (q (q (q (w 0x14395878915da 0x382a02dc6870052 0x16c4ea832f0522 0x1d9c2e040638646) (w 0x109411b85a503be 0xfb439789410d1e 0x16c4ea832f00c6 0x152448c80390912)) (q (w 0x228c02087f10a8a 0x14cc19188f500b2 0x22e400287a11226 0x161404f40418052) (w 0x170202cc233058a 0x228c59382370b4a 0x18f402c8c91183e 0x24640ef810d0ece))) (q (q (w 0x16dc212848908be 0x197c2bd865b0cba 0x25044d8868d0d1e 0x1cac397873113aa) (w 0x1e84489853311ea 0x16601488b9000a 0x16c031c4890af5 0x1438c89d51362)) (q (w 0x244c50d867a80b7 0xa445c80050f42 0x355c3064067855e 0x5644a984891652) (w 0x349450582ad0cba 0x14cc10780671232 0x19bc1c687a11226 0xc8c02c840b1172))))))))) (q (q (q (q (q (q (q (q (w 0x19e01480050d0e 0xac4ad82df0715 0x27c5188b290c36 0x254c1eb87890912) (w 0x19741ce81590d1a 0x24646928a0b055a 0x23d44268c91021a 0x102c3378277071a)) (q (w 0x244c02d868700b2 0xa445c80050f42 0x320a02dc0670646 0x349450582ad0f1e) (w 0x14cc01488b9000a 0x19c30184f280cf 0xf7c41280f50fc6 0x34fc2e88c9b013e))) (q (q (w 0x102c157863d1652 0x1433786870646 0x2462033c0291172 0x12244a9865d0072) (w 0x244c299805b00ce 0x1402c80410f42 0x27a020c0291172 0x445840598446)) (q (w 0x16e1ca80fe8003 0x1a3a033c66d1a21 0x250468640699282 0x24d40a186ed01a2) (w 0x16dc03486ec80d7 0x1be4a388d280d3 0x2c9a040c3e50fdd 0x2162db868f12ba)))) (q (q (q (w 0x20ac60887a1104d 0x185c48b4089902e 0x1bcc0c94091921e 0x2ae11888048143) (w 0x2b648f86111231 0x2be33983bf02d5 0x29b433f820b05b5 0x17dc4f883f102d6)) (q (w 0x24941ca8a788163 0x2ac2059c8bf1122 0x180c06589b514ee 0x106c2bf88fb16ca) (w 0x3164bc83db09ee 0x31e32e85390f19 0x25d2065c39501f5 0x3d406840cd94f6))) (q (q (w 0x3fa067c9050fd6 0x34646f87db06a6 0x24d206ac05b11c1 0x2940b440df8e52) (w 0x346c21b8e1500da 0x128420e896b1a9a 0x35340528afa80db 0x127418e8b09083a)) (q (w 0x1fe45f9805281c3 0x38468d899c80a7 0xf1a072c49d09ee 0x85445180ed844e) (w 0xe34036817c81e3 0x260c5788d070912 0x27c20e81430316 0x1cc29286ae80db))))) (q (q (q (q (w 0x260c036867681ff 0x288c1e388b901fe 0x2c3c20e83e7013e 0x85407881431472) (w 0x2944c6406d80a6 0x266c67580b70b52 0x2de24e83db1666 0x8540708215044d)) (q (w 0x62c0368745016e 0xa8465a89ec80db 0x17dc33480b10d66 0x95c0bc80128163) (w 0x1c7c363872b06f6 0xc7c37586ed125e 0x278407c80f71306 0x124c27987d48027))) (q (q (w 0x1ad44fd8d4d01ea 0x2de43d88a9083a 0x2c3427980f50fd1 0x179453b40e191da) (w 0x171c086862d156a 0x2c245a180331a9a 0x1b402982150d6a 0x13cc22d8bae80db)) (q (w 0x1e341ce8b1b06a2 0x1ec429c8bd904f2 0x20dc30f83fb1136 0x22a432e85d91152) (w 0x225445580f10203 0x378449240f180da 0x13b45784105917e 0x34b2083c4890942)))) (q (q (q (w 0x13cc03987eb1712 0x25640838c75090a 0x50c0c583db013e 0x37844774107883a) (w 0x92c57b4107820e 0x93c3da84b3062e 0x7fc45888c11516 0x41e1fd8143020e)) (q (w 0x3b445c8de11231 0x3c40828107042a 0x85405b40ed80da 0x225426188ab0202) (w 0x260a078c0ed00da 0x2cc39186cb01be 0x285463a40df8286 0x1fac080c4fb09e6))) (q (q (w 0x32c08087d6820b 0x107401980e9020a 0xd14023898e820f 0x1cc6718792808f) (w 0x1f5c32e80a70d12 0x85c2db80471182 0xb9c0748b091686 0x37c0838033042a)) (q (w 0x1b407680f10286 0x2e2c2518906808f 0x3b62e3822480db 0x3c65c584a312e5) (w 0x2bf456984b30969 0x3c409b8be30fea 0x1074062889b01da 0x180c53b40f1916a)))))) (q (q (q (q (q (w 0x43405b89070eea 0xf8443d84c313fa 0x22d45ae858d01e2 0x2de023818b083a) (w 0x1d6a078c58d13d9 0xabc42283f71682 0x12146a68b65010e 0x41e20e896b0a26)) (q (w 0x28fc3ba82891481 0x2c22085c493142a 0x21c036811383ea 0x144c242810716ca) (w 0x2d74062810b12d6 0x163445383db116a 0x20f2062c41d01da 0x144c2428b65010e))) (q (q (w 0x2d74062810b12d6 0x229c2c680ed116a 0x62c043c3db083a 0x353205bc0b7008e) (w 0x27f40858485054a 0x107445a858d16ba 0x3b61628d3e818b 0x2dc062c0c507c1)) (q (w 0x228a05bc0470316 0x41e0238b5d1b2a 0x10fc0398519168d 0x272c2428407081a) (w 0x2882085c41d12d6 0x12f457b80ef161a 0x50c0858489142a 0xdbc24d83388217)))) (q (q (q (w 0x29416d80971aa6 0x35342898d1d02ea 0xc74072850112f2 0x229c20e8b5d093a) (w 0xf6c04f810b116a 0x41c0238b5d0316 0x264c2338638814b 0x13cc15785b7142a)) (q (w 0x1f541f6868f09f6 0x1d5c00887331282 0x227468887f10eba 0x119c59440e5906e) (w 0x127447d8abb020f 0x21ec26180e51136 0x39644a88a91156 0x3f40d78d0f1689))) (q (q (w 0x12cc3758af713ea 0x1cc0498b971306 0x12145ca8449087e 0x42e20e896b1396) (w 0x3bc586822b11dd 0x13cc25e876315ee 0x42c2448493142a 0xc7a08dc14316ba)) (q (w 0x35340398763055e 0x46c24e831d0a02 0x2fc208dc14316ba 0x14e42598489096a) (w 0x50c458824f0216 0x1a44d9410b9182 0x2aec24587631646 0x42c2b9849d0a02))))) (q (q (q (q (w 0x39408d887d117e 0x2dc023841d16ba 0x41c4ff4047814a 0xf82034c49d1576) (w 0x11e052818b008e 0x85446c83e7078d 0x21c023841d00a6 0x21e02388990316)) (q (w 0x29620e810101a1 0x16dc60d89430d11 0x197431d8635055e 0x306c5758688816f) (w 0x1e8c3cf87331282 0xe5405b85f30d3e 0xe5405240b78cba 0xf1c46c40a59132))) (q (q (w 0x23841ed80a501a3 0xf6c5ae80d0814b 0x11c4578087014a 0x2d0c10b8084810f) (w 0x14c10a80859612 0x220445788df068a 0x3540238899010e 0x21c44083451132)) (q (w 0x29602388af11be 0x294043818b0189 0x119c1518638818b 0x12244b589cb090a) (w 0x16dc1e3857b167a 0x1a434788d911a6 0x25044d8841d16ba 0x2384653872f0e62)))) (q (q (q (w 0x22041a280a5018a 0x226445788df010e 0x2292023c005008e 0x2bc2043c04708ee) (w 0x11546a940a580e6 0x2472062c99f152e 0x24dc64940d188ee 0x1f9405381bb09e6)) (q (w 0xf6c50f826306a6 0x358206ac1430316 0x12cc26e852112ee 0x1bac20e84f513ea) (w 0x1cc041898301ba 0x3146aa40838286 0xf6c50f8083018b 0x20e6f0891f01aa))) (q (q (w 0x20a06ac7a10f75 0x21c02380d108ee 0x20c23b88da8107 0xaf437b4083808e) (w 0x17643e1831f0df6 0xe441c7808b00e6 0x3ec04f822f0626 0x1fec153891d183a)) (q (w 0x2234452885111f2 0x21e04180470b3e 0x22a426187a11135 0x260c2aa893481a3) (w 0x1af426a87810de6 0x1ca418f40dd85ce 0xe3c06e834113c2 0x167c15f81ad0722))))))) (q (q (q (q (q (q (w 0x38206ec2e70286 0x22c49c841d1476 0x245c34d80dd0f8e 0x240442c889101be) (w 0x50c30a809f0c22 0x386041808701a2 0x24d2072c3450065 0x1cac039892f04d2)) (q (w 0x35415f83ed063e 0x356068814301ca 0x2dca072c0a70fa5 0x3944cf803301de) (w 0x50c07080d50116 0x21c30a809f01a2 0xd143d040d18106 0x237c46d88d31102))) (q (q (w 0x346041804701a2 0x2164480861101b9 0x278206ac8911152 0x47c3b180dd8cce) (w 0xb9c34d80d50f8e 0x22a444880df0286 0x37e20e81d681ab 0x38606880471bf2)) (q (w 0x3541a280df1721 0x140417380dc81ab 0x3840a180d50066 0x3440418047010e) (w 0x20c06f8b848107 0x20e002804701a2 0x31d2043c0a5014d 0x34604384f30912)))) (q (q (q (w 0x1f5c30888b9083a 0x22c4139887d01d2 0x22e206ac8950232 0x1406a861101be) (w 0x11c04188bf1176 0x3562c38d548107 0x2a5a06ec083008e 0x28e43a8845514ce)) (q (w 0x1fec0f0804b0b0e 0x386041804708ee 0x29c32280090221 0xe0458003133e) (w 0x39606e80471bf1 0x28740778093089d 0x62c20e800300d6 0x27c44688e9123a))) (q (q (w 0x20c0238c1d054e 0x1ae07280dd01c2 0x239a080c3451721 0x42e3d081078c22) (w 0x11c03589e50202 0x1172035c0dd01c2 0x27c18e81118126 0x20c023804b054e)) (q (w 0x1ac072814301c2 0x184400186948237 0x1cc30a831f013e 0x62c20e831d0202) (w 0x1ac08d89e50286 0x38402380dd01ca 0x1ac06a8b8480d7 0x22e2035c083008e))))) (q (q (q (q (w 0x22ec06e80838c22 0x11e002804700d6 0x1b2c035c4050275 0x20419e87230d7a) (w 0x1c0a06ec2bd0576 0x1b3c02340db81b6 0x1cc24485bc81c3 0x3144e585051062)) (q (w 0x1c62288071083a 0x1c2062c4890149 0x27c39f804701c2 0x5a038c0e107b6) (w 0xcd2072c05111ee 0x46e4a8810187fa 0xa9a08fc45107f9 0x254404f81298c2a))) (q (q (w 0x47e228811f066a 0x47a08dc11b013d 0x386023807101c2 0x20c42448133010d) (w 0x114420e89cb0a0a 0x62c0388001010f 0x1c602380e11162 0x10b44a88a691079)) (q (w 0x1c42c3839b14ea 0x11c070845100ba 0x15344e48abc80e3 0x1406f807081c3) (w 0x2c2408481f480e3 0x854084ca3900ba 0x212096c047023f 0x4c6019812f868a)))) (q (q (q (w 0x25243b18d2f1249 0x132409380ef01fa 0x2c2411481f51c32 0xf1c448805d1762) (w 0x47c10a88a9122e 0x27ea09dc04700e2 0x52e20e84f30e0a 0x52a0a6c2150e86)) (q (w 0x254c244814b9c06 0x130c0a688ab0cba 0x47c10a889b10f6 0x4c409d804700e2) (w 0x1c408f82150276 0x1c410a8d55008e 0x1224701413b800a 0x1bd43b1414d89e6))) (q (q (w 0x22fc02e80851c32 0xf1c114883d10fa 0x17410a811f010b 0x1c445c8895008e) (w 0x354c57b411f8276 0x42602e84c70212 0x1fa209dc11f008e 0x4d40b68b0d029a)) (q (w 0xf844fe806c829b 0x1ccc3d6406d8aba 0x155c2bb85050eba 0x319c1e3414f8a66) (w 0x1d7c0998b0d0912 0xe540a7891b08a6 0x534404806d124a 0x10742638af701de)))))) (q (q (q (q (q (w 0x245c454818b0ada 0x2244023805d00e2 0x5344f2891c829b 0x62c5fb88ed0276) (w 0x107a0a6c11f00e2 0x246c50081f903f6 0x1b20a7c4c70aba 0x1b62b6814f0846)) (q (w 0x19543ae817105d5 0x9b407786731bba 0xd143ac8af7120e 0x107401984c713fa) (w 0x1c41f0805d0ada 0x820a7c0470316 0x49c58681fb0912 0x3002010c0ef0266))) (q (q (w 0x21942298a1911e6 0x15b42638af70042 0x4ec038814f00ba 0x53e023811f029a) (w 0x14243fe80ef1261 0x62c263806d15ee 0x226c09d811f008e 0xda4196406d829e)) (q (w 0x2bdc34680ef0cb6 0x27544a08153898e 0x23bc653872b0e5e 0x226c44186f100da) (w 0x47c0a6813b029e 0x1344197406d808e 0x2cf429982170aee 0x3bc0108a8708a6)))) (q (q (q (w 0xcc263834515ee 0x53409d805d0ada 0x23a20a6c047023e 0x5340a7c8e70c22) (w 0x1b6002807100da 0x2aca0a6c6191171 0x114c59e88f30b56 0x131c27a8021150e)) (q (w 0xf1c02e856d083a 0x22c409d86111176 0x1c445c8047023e 0x4b2036c00500da) (w 0x426023810900e2 0x274c20982a115c5 0x11c3a188fa823f 0x1c410a8d5500da))) (q (q (w 0x4ee54f8970825b 0x11c0368551025a 0x22a4261814a825b 0x1c4019849d042a) (w 0x52e084806d008e 0x199c19689d907d1 0xb9c35585010ec6 0x1b409680330296)) (q (w 0x28bc3f541578212 0xcb469789d5124a 0x55c3b287630cce 0x1274019814b05ce) (w 0x4b6084812d00da 0x52e60e834513c9 0x1c410a812d1aa9 0x30bc2a6813a825b))))) (q (q (q (q (w 0x45608a813a82af 0x4b60368047025a 0x11c02e82150109 0x4b403888b9112a) (w 0x1b402381150212 0x76c3b48712808f 0x14023406d8342 0x21629d8df4808f)) (q (w 0x162c084cb8312e9 0x35ea09dc047025b 0x2420acc13b008e 0x11c6df415b808e) (w 0x4ec02382830276 0x58e27d841282bb 0x3a43f18aa7152a 0x11f407541658286))) (q (q (w 0x86c184416789f6 0x27544b0898f06f6 0x17c073818682d3 0x27b422c841300aa) (w 0xa2c4274055952a 0x5940b3805580aa 0x3ec1c680e90fc6 0x10ac397405f8286)) (q (w 0x1af401886e50b7e 0x262403a8405069e 0x12242508415105e 0x1540398483090e) (w 0x23c4424801300e6 0x3a402f86170fc2 0xe34173834513c2 0xe4c6be8391071e)))) (q (q (q (w 0xc66bf814301f6 0x10fc55381630fc5 0x1fc39586e480ab 0x101400989610d7a) (w 0x1104478884906f6 0x2a5402a86170bc2 0x3dc018843f154e 0x27841c7839101f2)) (q (w 0x326c0a180e901f6 0x11c0ad83451afe 0x5640ae82e70276 0x4e09d80470b32) (w 0x36ea018c10f0561 0x36c424284c90126 0x10446be8a1513a2 0x52402e8133026a))) (q (q (w 0x13cc3f140558b16 0x17e141805501d2 0x1c7c3bd85df06f5 0x1fc3c5868c80ff) (w 0x281c2ae86b10cb6 0xd1417380fb071a 0xa0c02f80550c2e 0x11c2c5814907b6)) (q (w 0x564009815b0e86 0x11c69c40138276 0xa74158405f8026 0x2c0c27987e480ff) (w 0x1dbc0a180e90b16 0xf6c5d483450f42 0x17c6cb8d8b125a 0x1eda02fc013008e)))))))) (q (q (q (q (q (w 0x2c043e540e7857e 0x285c023805f0b16 0x1f9a009c0470026 0x25844df879b100e) (w 0x17e1ca872b0e5a 0x4ee39189b11a21 0x237c0a183db0166 0x1a8a059c8a9124a)) (q (w 0x25843cd8379171a 0xcd20acc72b0e5a 0x1e64351853300ca 0xf6c448808112c2) (w 0x94c0ac8c171836 0x11442f485f10be6 0x186c1ca809f0166 0x240448788a9124a))) (q (q (w 0x2ce2ec80470b16 0x14e41ed84c30f19 0x228430d809f0cba 0x764032883882bb) (w 0x2da43fa416580ba 0x21ec03281650a1e 0x57444c845107b6 0x22ac450861b013e)) (q (w 0x57600980b3008e 0x58e5c18aa702c5 0x263c5af82350611 0x1bcc38d86cd1306) (w 0x3ec1c8838f05ce 0x2d1421f816282cb 0x58e2ec81650e9e 0xc7c1f681690e55)))) (q (q (q (w 0xd6c3474167868a 0x58c3c985370a6a 0xe443f5816702ca 0xd1407d80e9071e) (w 0x27c1ed889305ce 0x352c482885d0c36 0x11c2c588e11222 0x57400980b30bb2)) (q (w 0x253c1a8870082c7 0x28dc442804904e2 0x1bf4065874d00be 0x19740a18539106a) (w 0x169438e405f872a 0xd1465381c50e56 0xe5432e88d71102 0x17e4ac805e82cb))) (q (q (w 0x11c0b1807f02ca 0x57400980b30bb2 0x1aac09980fa80ff 0x7dc26481d9150a) (w 0x29fa0b1c05d00ca 0x4cc2988165954e 0x1a7c3d186cd06f2 0x58c4498727072a)) (q (w 0x17c42f983db04a6 0x2f440a484510bd2 0x162c059815d00fe 0x220a03fc013008e) (w 0x1bc06580b387b6 0x226c00988ef11da 0x1fc472861b013e 0xf6c37840cb808e))))) (q (q (w 0x17cc1298159182e 0x32c22885e90be2 0x23bc30d8395013e 0x162c03f889b11ca) (w 0x366a03fc013008e 0x17c3b740cb808e 0x17e0238d970196 0x3684199805d1a8d)) (q (w 0x162c69c8df100be 0x1fc2ec8013008e 0x27c0e280b280bf 0x1cfc32e85b9072a) (w 0x23b447288e911de 0x11c03f805f1136 0x4c6bc805f8026 0x13808e))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,5030619481231008661753662960197696),(1,579425761895312942418516754577),(2,33),(3,131956429144160),(5,9298275986130812846194),(6,10671595665),(7,9335174026811630264434),(8,164713282907300581937537245383196120678425),(9,5030592236878516204309273540558879),(10,3579439764158967585178246059538173872339894287),(11,129207382008016),(12,13288784014),(13,15705358529),(14,9664471073),(15,309521584070553929409513275418),(16,571996910409279599475566051359),(18,8671005648120498241600),(19,1040455770951762088),(20,128655813328993),(21,276895188119542529707702894009510433681369394770706466),(23,9731956782),(24,1035928529139605601),(25,1490998),(26,1581159),(27,626470506293101325034971873386),(28,5131994359914743256596150453985312),(29,46848273857038281074794513),(30,16174424110),(31,15503958221),(32,579392512634829883031578673207),(33,309514329630138465305336471566),(34,567608602161276513951392656056229189337105),(35,1117019714067316767),(37,1080944732324888602),(40,1139543212648259793),(41,1139543212648358003),(42,42041724006837904233852516440614363163),(44,1121523314097201198),(45,37783396492972694656450592),(46,1794187),(47,5030619481231008679744416130531359),(48,15772475506),(49,193528073035808),(50,129207314538631),(51,37782510941170765541081120),(52,4888640138428559155658219827167264),(53,7890565455356656166736593024065546),(54,8302025730651040489505),(55,8265123232001669980187),(56,9150643533478849101855),(61,626470506329994821430339289232),(62,14942074387581001416719),(64,52174531574135881825906638357912756270),(65,128655746277440),(66,29319808766378283138105373),(67,71032915284493955370319903),(68,614090802119094960405025652766),(72,136355147202680),(77,75264524664630714949877934),(79,1425454),(80,1950076232918024206),(81,106113476214814),(82,5276205698227399548954),(83,15503401102),(84,14228750535),(85,131957100085276),(86,138554573144188),(87,9335137998011993661554),(88,23112760260770772661238221772779503024629979996192),(91,596749967690404270427043487776),(92,111829918476949987696984103),(93,16926990841650492131721241),(95,16174948505),(96,34456525915544701768908806),(98,7711383090885768241178),(99,37783396492990288989978656),(100,16711606407),(102,9335169526511544574067),(103,2810100807299434834927172881997329784052637722),(104,581901641235811231297859477530),(105,8486488647446805201010),(106,1117024664755691634),(107,131956093378672),(108,36572035410388216220696601),(109,1346594981489491974),(110,86062899969516624201809365889015948418143135778086922),(111,15772475617),(112,1040455223813562570),(113,7859114700806605160595),(114,1139543212648259784),(115,4169401060404111015953),(116,299616248301339463385859964953),(117,74962293200719308109021382),(118,1085494517749375145),(120,1139543211708727453),(121,9335174030106943537182),(125,299616248522722925113529073690),(127,8892384594704136921103),(128,1058472920723570822),(130,9298244509865715138584),(131,128657893761120),(132,139104396075234),(133,70730425133798510280769568),(134,139104395567159),(135,12282085511),(136,1080960127635415152),(137,1040455768535548038),(138,15101288562),(139,5030498141343689653481935330533408),(140,8043645209524696244251),(141,1058472920723570734),(142,1393949039022681677936019624959045249339228186),(143,1085494518018048175),(144,14905527722240192970804),(145,869281600038428811),(146,11843895192588060139576),(147,15503417491),(148,74962256072953258880270367),(149,7869884441453393921042701894287377),(150,1139543212648349811),(151,69823804556064932749598775),(152,69823804830787811909574715),(155,981886983817388059),(156,1139547610627752038),(157,1418702608608747552),(162,14942272559708702466054),(163,819750799894528024),(164,1035952173807517870),(165,614090803668666511784893947959),(166,128655745876015),(167,131957100642400),(169,931024609817008217385492480055),(171,76171219020334487509360754),(173,9150639008438341795871),(175,39881261899389527615105452986928988191),(178,1085487920276807834),(181,1139544862318485692),(182,29318849450099363610312729),(183,9298212941231439978587),(185,284745856257174233466464870422),(186,127006882013353),(204,139103657795805),(214,284745856294081232413839851546),(215,1008890439305085024),(218,39881261899389527615105451885873848345),(225,131952066846832),(229,11806208973589176360985),(232,16108011679),(233,139103321710745),(237,15100780697),(239,1824012830304206920),(243,8301904116411758010391),(248,131956496253042),(249,194620672491619),(251,94018043199622),(253,124804368777350),(256,14905419600110310195234),(259,99515601338502),(262,123698749366295),(264,1062978719843885228),(266,15705333875),(271,69518842685763405895426071),(276,127008761045127),(277,309512515282083774287235506198),(284,282280554205729115229970063378),(285,1058472918240313458),(286,106394327572154627270377504),(288,129208120254578),(298,9150639005135377096734),(300,136904633532440),(301,10994736881380184383498),(304,1085496717980688557),(307,16108011567),(308,15503310871),(309,837765199746654346),(311,132506252222624),(318,19647258430245742634549270),(321,128658296979510),(335,8707921663066107158703),(339,614090801749844775826272550943),(342,6490995069910369124448569723273248),(344,1035928528602734689),(348,1080969473349263407),(372,1017933924523991154),(374,1581169),(376,129206845006024),(377,131951999467550),(380,1139547608681250930),(382,837769598330101906),(385,9335137998015349252265),(389,2312442301262406305528384630046738),(391,581898015011903361951812608114),(395,132506922918027),(399,19647110820264355939172366),(409,9298240006267967594631),(410,1058466873409618054),(426,9298194926832661831741),(427,14942272545964605792262),(437,39881261899389527615105454636196429855),(441,2398324453952106733582),(448,9335156003616356540603),(449,160949132097927575430135726094),(450,1008911880251637793),(461,8670956108524597166144),(464,1139531664017686696),(468,1080978273536753806),(473,132506923409594),(481,76473561092630749182853276),(483,1425515),(484,9335151492319476555933),(504,1139543212648005808),(506,2398324455051618361358),(509,132506923622625),(510,15503958218),(511,995415927863967894),(512,1134994527406342268),(514,14351814606019314769930),(516,128653061382168),(519,1117025214175879373),(520,139102919499930),(521,14228750536),(524,66499000662538279307149450),(525,9335137995815051034738),(536,1135039612953632910),(542,1032479775902164654429017956383),(545,16107659378),(553,120960977158258),(555,4442323119933164259420824033566753),(560,15101075613),(570,1040451370757537907),(575,131954280759343),(581,10201333784),(584,4868318102953192130084776423186457),(593,1139531664151781490),(596,131954348638238),(600,8855446083206707806350),(607,16174424199),(608,129207314342035),(609,9150449853955188408377),(611,14698569842),(613,14161174642),(614,120410684416114),(615,119856834863219),(623,1085496717510680690),(624,134705946779861),(626,9335106470618532126928),(629,15772377289),(633,1671321),(645,1139539913441747059),(646,16711778457),(647,542278794823679445675146977338),(648,1666456670857748530),(650,4665493998454194643506903682244640),(651,105563720744993),(653,129207314825425),(663,123709018079374),(673,1302635),(678,123709890977992),(685,9298240006267967611082),(687,27808651527870649867649046),(689,126035128862779262621941786),(690,136904298963101),(692,1139527816330846322),(694,1017933924792713330),(707,129208120270962),(708,15705358563),(709,15436898419),(710,139104395935945),(712,127007083077774),(715,132505379848331),(716,128658297323616),(717,131953878057007),(718,1139547611366039761),(726,226507516444728),(747,129207314366578),(759,1139544861915750605),(767,129207314808974),(768,1058458625931321514),(770,9298276029017134923869),(773,9335174029561348718773),(782,1085494517749522601),(786,940931148534666677368243314720),(787,132506923409606),(789,37783101264017565484982304),(800,8634112174819372351602),(804,544759813427198308464242081834),(806,136904298733725),(810,134154512908402),(817,127004264546449),(818,13724918087124272185396),(819,1013393482733314071),(820,5132046387853694033956232042569760),(821,139104933027954),(824,131957100052504),(825,139104664068210),(828,13873000950870357991480),(832,1135030266030686301),(833,36573585072016539659739153),(840,596758131850761236812049498227),(842,8633940996796946661425),(843,120960977641626),(844,8043645193034236928064),(848,14020088509750865256508),(853,1135012671697158205),(861,18136064199188913963876374),(862,14315123789751604543522),(866,15089887040847405711394),(867,3449143),(868,3481903),(869,3514655),(870,3547451),(871,132506923622619),(873,3481873),(875,3579082731498653696032),(883,37783174906860529969782809),(888,9150593972441799458873),(889,3547423),(892,569510452340436130371662635030),(895,9298167939323516395550),(896,262473513392659557448776220682),(899,3383599),(900,1013426478418231360),(901,1139543212648112304),(904,1589849285690908694),(907,131956899332249),(909,3547447),(911,3416379),(914,1711498158918041660),(921,3547457),(925,1035908187906162790),(926,132506252296334),(927,131956428505135),(930,139104395993248),(933,1117019163707097185),(936,1080944184179867760),(943,1116972981198831736),(945,1116998272919207993),(946,132506251927705),(951,131956832157786),(952,1053922586415644778),(956,1022612221130992629449635618845),(961,106115086336030),(963,596758433233301089616807788576),(966,4464634536726974890016),(967,623996742093032377856596467912),(970,37783396492986988307603485),(973,3416445),(974,41875550185329618828039415127968317470),(979,27505276271257128777539606),(983,37782510941170765541015584),(988,871585958248666644077842006032),(997,15772377292),(1000,132506990420113),(1011,94905288935630121780789279),(1016,563003284097794077),(1021,8855419042361449373723),(1031,11806208973589243494429),(1032,1058472916629209118),(1036,129207717552242),(1050,2535585955985303143781221217329166),(1052,837749804301860922),(1054,864771402066083904),(1056,126458870882400),(1057,71032472414028946530689139),(1061,1040448075578064998),(1065,72846451587898731352277106),(1067,76473708761179823500034248),(1072,10551947455322220896270),(1073,792356585627693820369307140151),(1076,309514329630138468605683433504),(1078,7708093146764150929878369727389722),(1083,119856365101171),(1084,37782916774043986778521632),(1091,13959831687),(1114,127008425853042),(1126,139103389261938),(1127,139103993290866),(1137,16108011713),(1145,1810641),(1149,1843404),(1150,139104932814962),(1151,777500097263769101223275757627),(1155,124806650757288),(1165,990912325082046578),(1169,9335038901779036323954),(1171,126453434687504),(1174,16108011694),(1175,3383583),(1177,2398346975798534291481),(1178,10551947470165694996502),(1179,6420237140058287759494),(1180,129206374768782),(1181,112713499271313),(1182,9298140884736309698590),(1184,3449209),(1190,16711950540),(1191,11806479223652350337056),(1192,127007150432391),(1193,4464634536726169583648),(1194,9150670557827942711496),(1195,8486484160886587252763),(1196,37782289463144991374442527),(1200,3383611),(1201,2040012),(1203,8670987639222433071242),(1206,129207382008018),(1208,120960977551474),(1209,837768498281513018),(1210,139104396075212),(1211,14228791441),(1214,8855301932278463569979),(1217,10551947470165694996494),(1218,86441775180659589822799886),(1219,80274080784414),(1221,1139547610090455154),(1223,11437526296992653131814),(1225,132505379881158),(1228,309514328670813196232205615135),(1229,1139543212648366288),(1231,15503376526),(1232,129206643695786),(1233,1302631),(1234,1139543212648317130),(1235,19647258394216945615552526),(1238,1139531116543623282),(1240,3514721),(1245,309521584070549411513952895005),(1247,3383643),(1249,122105197422654854925770786),(1253,15503851722),(1255,139104597410001),(1258,3383607),(1259,4464634519132641361952),(1260,2629943),(1261,19647073926779507122053142),(1264,16926990841650492131721238),(1266,136355146301553),(1267,32947139632030936394186758),(1269,129206375014545),(1270,139103053611165),(1273,986403230916870298),(1274,3416411),(1276,13960290446),(1281,131957100101662),(1283,8486340029205837258813),(1284,136355617005793),(1286,19647110820264355939139598),(1289,132505111175335),(1290,16174973137),(1291,16108044518),(1294,1080987069159964814),(1295,16108044462),(1296,128657893621807),(1297,128657894260832),(1298,8892141388779454971934),(1300,1135039063399211180),(1304,3383667),(1307,37783211921949166198521888),(1311,16980254908),(1313,9298275992726473170974),(1317,9150639008432972570679),(1318,13651153631026661179442),(1320,121510129402006),(1321,1139547610090717298),(1322,1116976274834137143),(1324,139102516559986),(1326,1693419988129865753),(1327,37783211994004011390222378),(1328,129207784136843),(1329,129207314727054),(1330,9335174000970690699378),(1333,1139543212648317098),(1335,7084369466306188484638),(1336,11745280135),(1338,1058470171944370350),(1339,139104060407989),(1340,11585073225236054728730),(1342,15503884430),(1344,9335169526511208620205),(1345,1139547610493157490),(1346,129207314825370),(1348,9335151511563212128460),(1350,1139535512979595432),(1352,139104396034273),(1363,16174891209),(1366,136904701460625),(1371,309519467786282299260091490318),(1375,3579082717203525926944),(1378,1139539913039519898),(1379,129207314809030),(1383,127007552954503),(1384,157786428899360),(1385,436899193714614294),(1386,8154158991850325925910),(1388,27808651491856696322809878),(1390,127007620407462),(1392,129207314366606),(1393,15503794342),(1396,1121520564311597170),(1400,3579028655864109285390),(1401,95668115750942),(1403,15503868054),(1404,12765709902292852490266),(1407,15503376467),(1409,139103993348301),(1410,114362498146449),(1411,131956630470770),(1412,15503999142),(1413,8043600154838469697559),(1416,1017933924591100018),(1417,1040455770951762054),(1418,129207784661162),(1420,1121528813870358728),(1423,129204025663563),(1424,711654509541597217),(1426,86446239720617418101612566),(1427,11437499272096421175334),(1428,72846488431799445993488416),(1430,106390084321065885076029457),(1432,1121523315976364201),(1433,626472622171607639805522198643),(1435,1581163),(1436,74962293205176722878677106),(1437,16712081639),(1438,15571148966),(1441,15571149026),(1444,1058466873409683661),(1446,986403777451049072),(1448,3514715),(1449,4464580475937112916000),(1452,792358098593123057195991621664),(1453,123709354016928),(1454,132506923622514),(1456,27808651491856696255627278),(1457,1288108110657085466),(1458,5132046386646391757549858316468368),(1462,1058470170803470504),(1463,127008760782983),(1469,9530122315),(1473,132506923581645),(1474,131957100593242),(1475,131952066560054),(1487,3039585),(1490,134150821666930),(1492,131956831862838),(1494,810742502202261534),(1495,277331515939561726010775109666),(1497,136904701657289),(1499,132506990485703),(1502,1139539913106628796),(1510,1121528813870227632),(1516,4612208489316584226848),(1522,129206576210059),(1523,71335294236808805858263178),(1524,1058466873409265803),(1526,1139539913039519931),(1527,126456051449903),(1528,29319845686869884500394006),(1540,1085496718383489169),(1542,1499182),(1544,9150449851754554531870),(1545,15705358495),(1547,11806479192865622130720),(1549,11806479192865622065184),(1556,7084346957107501006992),(1558,8892141388778314014750),(1562,1932061834408574990),(1565,5050916748228279694518374927654944),(1566,128655074705455),(1570,128658296782878),(1573,131951998918686),(1576,1581110),(1589,309521584070553912365539541018),(1590,9298240006262598221958),(1594,129206576586950),(1607,11437499272096421175318),(1608,1053941280395296874),(1609,139103993176234),(1613,15705358383),(1617,9298275991627162722397),(1618,1035926881885814886),(1619,96718677800160054364004384),(1629,129207314808967),(1630,8356976741354039034996823241007136),(1634,132506923409578),(1635,1085496717511073962),(1639,309514329630138465305336471574),(1641,126456722620463),(1647,129206576586894),(1654,1085491220019667089),(1660,9298276025712023183453),(1662,96718529974000387191210001),(1665,2398324453952576544793),(1666,136905372278929),(1669,132506990280849),(1672,1585335794821455904),(1682,9298212975316300472413),(1684,13909362977973501091862),(1686,708177872841491411418101317646),(1687,309519768837001462063827255318),(1689,76471642491624498616574016),(1692,131956831895610),(1699,1080990364205138054),(1701,9298140900131283918875),(1702,8892384612849033019568),(1706,136355549864162),(1721,8486484144393913065499),(1723,131956831944768),(1724,138554170458236),(1725,128658297012282),(1727,128658297274458),(1729,138553901154417),(1733,131956832206944),(1734,126454440779806),(1736,981871590654828571),(1737,1585329197751197713),(1739,136355549855864),(1741,16108011703),(1746,131956831666206),(1751,74962256293708263219937418),(1756,128658297061440),(1757,1053968766440915078),(1759,15705358519),(1760,126456319918127),(1762,138553901154351),(1766,1058466322915270815),(1768,1080980472493310064),(1770,309521584070576447956265164832),(1771,2312442299146564760276648040136722),(1778,126456790499358),(1780,11437526317883373985814),(1782,1302574),(1783,11879669806),(1784,138554573111420),(1787,76473708761182573486997692),(1788,131957100331066),(1789,96723215973969593341706272),(1791,8486340029207381065789),(1793,127008291553485),(1797,1531950),(1801,309512515282083774287235506190)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2573325 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe023805f0121 0x36fc141834500b5 0x17c6bd801300fe 0x3340484013808e) (w 0x365c49280470026 0x1d943f0405f808e 0x334009407f9002 0x32e3338c8e8167)) (q (w 0x32c066c3db1125 0x32f43b288ab13aa 0x187c3b287eb06a6 0x3ec06640cb893a) (w 0x32c355880b026a 0x22ac488861b013e 0x4c02f80470166 0x4c0238a908167))) (q (q (w 0x2ce02380b31af2 0xf6c3f281b51119 0x24b469c897d03b6 0x285c2c58b030f96) (w 0x3366cd8ba88197 0x56669c814301d2 0x32c309850b0fc1 0x3ec06640cb942e)) (q (w 0x1dbc0a181590196 0x34e42c58b030f96 0x11c0598df1142e 0x4a02fc05f0026) (w 0x127405b40b39412 0x336059815a8197 0x2cc06680cb1af5 0x4e02f8013008e)))) (q (q (q (w 0x2ea2059c851175d 0x24b46cb834507b6 0x4c6cb8d3900b6 0x36e2009c04700be) (w 0x4c4608047025a 0x17e02380131aee 0x4d422881650fed 0x35dc44a81330232)) (q (w 0x32e00980471b72 0x1a7407c804913cd 0x63c0c8837b15f2 0x1bcc3668b510f32) (w 0x14e43c0877f1462 0x13c1a387008093 0x26fc593837b15f2 0x1d743a9871b0d9a))) (q (q (w 0xb9c6358399072e 0x191c2d385770a72 0xb9c00f84b70092 0x20ec29c83db10fa) (w 0x185c32e88951166 0x7e45b861b013e 0x14cc4b087990d39 0x21f4173864906f6)) (q (w 0x17a412985f307b6 0x7c45784510be2 0x197444a858b0196 0x27c6dc88bf00be) (w 0x11c00988b70c36 0x12650488b0803f 0x11c6bb8db9003e 0x86c4c740138026))))) (q (q (q (q (w 0x13e03f88e4803f 0x17e562870b1245 0x13ec1d980a90031 0x3bc07a80730faa) (w 0x1cac497818f0322 0x4203fc87b16b2 0x20dc44e87d502da 0x27e420940cb9152)) (q (w 0x105c42b40cd92ee 0x16244668a1501d6 0x4661d9897481d7 0x29c404f40eb81d6) (w 0x331447d88ec825b 0x1aec3758253087a 0x5660a18395126a 0x305c60d80bd0471))) (q (q (w 0x1c7c39587e706f2 0x50c1ca86eb125e 0x28243a588ec817b 0x2f40c88073021e) (w 0x237c0a1890102b2 0x1cf205ec3231152 0x43e24e84310f1e 0x56e6f4830b0659)) (q (w 0x1014060801f0d79 0x50409e815b01f2 0x3064e183ea803f 0x4f62ca85930d3d) (w 0x2bc33482c512e5 0x17a0aec3db10f6 0x4dc2288051053e 0xf6c03f813302ba)))) (q (q (q (w 0x22a400985f71502 0x186c04f8d7b1a72 0x7a02fc0471142 0x1c641f4894f073e) (w 0x344444d401f8e62 0x26c469c8d7b1412 0x20dc44e8899003e 0x186c04f83db10f6)) (q (w 0x20e200fc8a91142 0x2a1457084cd0126 0x35ec099801f00ba 0x7e450861b013e) (w 0xe7c06186c702b5 0x9f44f0855f0dda 0x1d4c688407f831e 0x105c17840c3925e))) (q (q (w 0x1cc00c8483026f 0x13ec50a80c30322 0x32c29c807f01de 0x1fe4548837113a) (w 0x21ec03f8a091135 0x27c1ed84c3003e 0x34e46bd88a10c36 0x11c009805f1156)) (q (w 0x28dc32d8ba4803f 0x1aac0b0850f00ff 0x22ac26f85d700ca 0x32e0c5845100ba) (w 0x226c0adc49d10a5 0x130c00f88990196 0x186c04f805f07b6 0x62c4508d391af6)))))) (q (q (q (q (q (w 0x24200fc013008e 0x17e4928d970232 0x362c15880930061 0x2552018c0eb125a) (w 0x12742c68c9b0bee 0xc41ed8d9b013e 0x11c00980ea8063 0x3ae1658d0a8197)) (q (w 0x5764be8613140d 0x6452c8c930151 0xde403982df04a6 0x24bc4b0819106ee) (w 0xfa413e872b01de 0x242c314868e82c7 0x111c20b8dd082cb 0x18c0b3c483090a))) (q (q (w 0x594309804b0222 0x2504395875307da 0x285c49686ed125e 0x27b45de4063868a) (w 0x1cc00c84170826 0x18c0c7819101de 0xe340ae8a170ad2 0xd140a18a1702c6)) (q (w 0x4c02f8d8b1752 0x23ea031c01f008e 0x285c0b1838d177a 0x50c1a280630332) (w 0xc4065876f1752 0x11c009801f00be 0x16dc05f863c8063 0x1cac1f682af0d1e)))) (q (q (q (w 0xd14376892f1282 0x6427d80a880c7 0x34b40c7807301de 0xecc0318d4b0316) (w 0x186c04f83db1126 0x35e44888613123e 0x23846a588ef019e 0x27c1ed8893068a)) (q (w 0x282402f89110c36 0x24446bc8613123e 0xc602380130062 0x16240a483db0ad9) (w 0xc402388cf00bf 0x2b440c840638026 0x153406988ef00e6 0x2a9c09981610a66))) (q (q (w 0x62c26f85d712e2 0x184c48f845100ba 0xc403189111af2 0x104a018c013008e) (w 0x13ec244806399be 0x644318579082e 0x3bc396875500e6 0x56421e8ab71122)) (q (w 0xc41ca8047017a 0x181446f8013003e 0x2a6018869b11da 0x344205ec61b0a29) (w 0xd14440843d0eaa 0x16945a940bf872a 0x305c39589d5065e 0x13cc58540cf872a))))) (q (q (q (q (w 0x220446b83b3019e 0x2fc60b872d087a 0x285403140bf872a 0x64031c4fb082e) (w 0x24cc03980ef0916 0x220c3788e130456 0xf6c05f88d300de 0x2f404f83950152)) (q (w 0x62c023801f0062 0x10f439640a98026 0x36fc14180bf994e 0x2a40488d7f0b32) (w 0xc41ca8013008e 0x33e50480a9803e 0xde409e8dd71835 0x1c7c3cd872b0fce))) (q (q (w 0xd441a2834d016a 0x384c6dd86eb125e 0x1cc04780931306 0x2446bf810f0286) (w 0x1a6c00980a9019e 0xc405e809f072a 0x23e0c58047003e 0x362c1ed80bf1751)) (q (w 0xc405e809f072a 0x365c3b7818b003e 0x2a60098047011e 0x2ea41a2820d0455) (w 0x1dbc6cb80a907b6 0x62c05e809f011e 0x23e018801f008e 0x2b8426680930ebd)))) (q (q (q (w 0x34a054c05d150a 0x58456880bd96c6 0x1740c584df1946 0x186c04f80a90266) (w 0x1a6c487809111da 0xd14299807e8123 0x19401989711672 0x1fe228805d0bae)) (q (w 0x23c048839507b6 0x11c009801f0062 0x1efc01d89f28123 0x294201dc4a10932) (w 0x7ec26684c10766 0x52401d80171976 0x27c30d805d08a2 0xc404783950122))) (q (q (w 0x17c0238013003e 0xee009808f008e 0x62c009815b011d 0x2c44174405f8076) (w 0x52402e80931b76 0xec02f8589021e 0xc434d8013008e 0x2f4636403b811e)) (q (w 0x24bc2eb80650266 0xf6c5d48ca70e56 0x4c018869b003e 0x1746cb8a17125a) (w 0x7e04780470076 0xc600f80cb1181 0x14e46678b7b15b1 0x6403187d68077))))))) (q (q (q (q (q (q (w 0x9401d80ef01ea 0x186c04f83db10fa 0x12445788b7112a 0x4c00f80470062) (w 0x36e400f80471aee 0x20f200cc047003e 0x17418784e1174a 0x25c2012c39b15c2)) (q (w 0x9450a89770962 0xe6c0c584510bfe 0xc600c801f0026 0xe6c2ff80250e11) (w 0x7c009818b0062 0x11c00f8db90032 0x147c58f86a28027 0x4e00280128033))) (q (q (w 0x44a007c00f12c5 0x260c3ea401f83f6 0x267c28380731616 0x212a012c0ef01ea) (w 0x29f2018c59f09f2 0x14cc27185770e22 0x3bc02e802108a6 0x288a010c4c715ee)) (q (w 0xf44013404787a2 0x8545848b43048a 0x26843e54049879e 0x1b3c06f800680bf) (w 0x2bc402f81f712a2 0x1cc2448133024e 0x13ac5318ac713e6 0x107402e804908a2)))) (q (q (q (w 0x161c0108046800f 0xf3c003856d022a 0x3a406887e4800f 0x85420e87fb123a) (w 0x40c00f40479aaa 0xbb4023401f81fa 0x11e00383cf0066 0x11e02382ed1149)) (q (w 0x15cc592868115a1 0x287402581108093 0xa400181430c22 0x35542c38b07170a) (w 0x1c0c583cf083a 0x37e2001c0470ae6 0xe023800301aa 0x1f42023cb370051))) (q (q (w 0x2c4c04b89930bc6 0x11d426784dd0012 0x10741e7899f15ee 0xd246948a5c80bf) (w 0x1f6c47080638cba 0xd24082408f91be 0x2b644f08cf90a72 0x7c21f808f0286)) (q (w 0x3bc02481230d22 0x14c20e818b00be 0xf3c01982e7008e 0x11e1e88003000e) (w 0x12408b8123003d 0x22ac077865d0a72 0xf1c014805300be 0xf3c01980030316))))) (q (q (q (q (w 0x1c02388991152 0x8ec014400387a2 0xf44023c3cf078e 0xa5c1bd40038006) (w 0x23a406f8a1e8093 0x23e04f86150006 0x50c06c85010811 0x228c48b88d905ce)) (q (w 0x2461e3809f1446 0x1f743fe8123035d 0x23b447780e90f2a 0x17c06f88d300de) (w 0x3144048818b00a6 0x23e0038003011e 0x24404780df1135 0x23e001800718a2))) (q (q (w 0x27c30a81f111d1 0x220c120888a8123 0x187427280368127 0x10fc5b04037893a) (w 0x272c07f816f03ce 0xdc20e846104de 0x288c45188d9093a 0xf1c04780930122)) (q (w 0x2d741e780070006 0xf44001808f0122 0x27cc09980a48007 0x32ec011848915ba) (w 0x35c47481fb1086 0x287c30a845114ea 0x1e1e8805d013e 0x1144070864d0831)))) (q (q (q (w 0x1c1e8805d143e 0x31d2003c0030316 0x258c2818031018a 0x185447487fb083a) (w 0x1c1e8809f143e 0x2c2c05040078006 0x2bc42bd81430eba 0xc27f80068047)) (q (w 0x242003c0031676 0x2cec1e88007008e 0x1240ca40038006 0x1c6438a86cb0e3e) (w 0xe0028002800f 0xbf2014c02911cd 0xde529898b0996 0x238a023c9390199))) (q (q (w 0x2cdc01440498006 0x186c53a89568053 0x258a047c58b013e 0x1f82048c58b1706) (w 0x3d430d8b8309e6 0xf44024858b013e 0xdea049c0030052 0x1bac198871f052a)) (q (w 0x23c049818f000e 0xf4404f802905ce 0x13cc0a340078006 0x23e1e780f50766) (w 0xc30d85d712ad 0xf44003809f0266 0x146c42940938052 0x63a050c18b098e)))))) (q (q (q (q (q (w 0x186c05088d70186 0xf4404f808f0126 0xc0248029000e 0x1c4ba8910800f) (w 0xf4404f83b30c36 0x1e02480290006 0xf440038bef013d 0x2392003c3cf0006)) (q (w 0x140018007006a 0xc01a88a0800f 0xecc47d4007800e 0x1e0038049006b) (w 0xe00380030035 0x22c266858b12cd 0x11445428ae1130e 0x2cb4452400780ba))) (q (q (w 0x6e44c87b31156 0x380c222846b12e1 0x22e00184a88093 0x3942fb8bb7158d) (w 0xc6f2405180a2 0xf4c014808b0d9e 0x24e2fb8210811f 0x28c04980530b15)) (q (w 0x22e001808b021a 0x48c031801f0f99 0x1e543f6805f01de 0x17e00188151036) (w 0xf4402f8b3b1055 0xc254882d1bca 0xc047808b0146 0x94c00c40298052)))) (q (q (q (w 0x22846ff8d7306f2 0xf4c014405f91ae 0xa600183cf0f06 0x1d42031c5030061) (w 0xc622408b8452 0x2c9c05c868a811f 0x3692049c2e70cba 0xa2050c3d30006)) (q (w 0x23a01ac0a1006a 0x27a01ac03507a6 0xa3404b408f84ba 0x2861468936812f) (w 0xf82051c28d04d5 0x25404f40a5851a 0x2a61468a1e812b 0x2d9205cc93b013d))) (q (q (w 0x27ac04f40bd851a 0x30e1468b12817f 0x2cca062ca25013d 0xa3453a40cb851a) (w 0x3461468c28819f 0x26a03dc28d00f5 0xa34013409b851a 0x196032809e804f)) (q (w 0x8ea069c28d15e5 0xa345f340d5851a 0x386181809e81b3 0x27a072c111013d) (w 0xa3407f40e981da 0x22e045809e81db 0x27a07ec11f013d 0x1fc04f40eb81d6))))) (q (q (q (q (w 0x33c288896c80ff 0xd406f8028813f 0xc59b88248053 0x3692001c3d30052) (w 0x802014c0030026 0x88410d8391028a 0x2c9c1ba837b060e 0x19a44ea8961018a)) (q (w 0x2145ac87ed0e56 0x144075881b070a 0x205c40e881f101a 0x10fc12982e70bee) (w 0x162c06589a50bd6 0x3044411882b102a 0x17dc19180030026 0x30b468540358052))) (q (q (w 0x20745908385015e 0x19a2042c5f7102e 0x112057c0af018a 0x1fb46c8853b0726) (w 0x186c07587ab015e 0x206c0428b590e5a 0x207440a85d900a2 0xd42fb8003102e)) (q (w 0x4c411882b0052 0x17cc52f40298006 0x11442f885e904a6 0x1bfc0028a36806b) (w 0x290c01a882d072a 0x20b41ca82e70b16 0x30440148817102a 0x11600180130646)))) (q (q (q (w 0xe54415861b00fd 0xc0098817102a 0x1c65d845680a3 0x14459083850942) (w 0x205c411881d00ba 0x19a003c0030026 0x205c40e881b1822 0x20544168007000a)) (q (w 0x1140018013104e 0xc8c41180290c26 0x35da003c0030026 0x74400340298006) (w 0x1466f68006808b 0x1fe028800319a5 0x1a042c1190089 0x1a8446b40af9346))) (q (q (w 0xb9c32e8093006a 0x14cc43640358b16 0x175c4b888010266 0x235a049c45109be) (w 0x186c01a80931a22 0x28c43cd89411362 0x1cbc39889d512c2 0x329c1ca872b0e5a)) (q (w 0x2140288dc51b82 0x210403f8345008a 0x243a003c005000e 0x209a003c007015e) (w 0x208c00386131412 0x37b401ac0030026 0x33b424e807a808b 0xc022819904ce)))))))) (q (q (q (q (q (q (q (w 0x14ba028c035000e 0x2ca203dc49d012a 0x73c2c085330e4a 0x1f2c2b7407f893a) (w 0x12742c08b5b081e 0x235c2a0805e810b 0x1fc40080851b9a 0x1cb44b089bf0f36)) (q (w 0xd141ca8ca70e56 0x228445b8911093a 0x1440e880450c36 0x1401a80070006) (w 0x243c30d8044800f 0x2c0c4b14007800e 0x116003858b006b 0x184c3df8927008d))) (q (q (w 0x39c1a18258808f 0x59a023c613008e 0x11c02580e511e6 0x13e43b785330286) (w 0x11469c88cf001e 0xa46d280071b16 0xc052400f9bda 0x3e133800e808f)) (q (w 0x11433585ef1299 0x962007c00f000e 0x3c00389110dce 0x1166d280031aee) (w 0x26641b582531629 0x114309891f072a 0x34e4173858b001e 0x36940018d771b16)))) (q (q (q (w 0x14e431581ac808b 0xe54309876f12ae 0xcd2028c0031aee 0x17e22883330ab6) (w 0x17c0af80511b05 0x362c6bb8da5008a 0x34e42c5800f0006 0x188c43440459bda)) (q (w 0xe5429c862b10f2 0x112028c6131222 0x2442022c00504ce 0x57c38f86130fce) (w 0x3c0c789e10dd6 0x8343b7814305ce 0x162c007805f1b4a 0x37b469c8029008a))) (q (q (w 0x17e2b2806c808b 0x11613380050089 0x25c2036c0f504b1 0x1b422885d715aa) (w 0x1946a3407f8c26 0x1c02e807f01ae 0x13ca032c04505e6 0x15e407784890752)) (q (w 0x1cc3aa87e50076 0x14e455b843d0922 0xe54032876f00a2 0xa46c582f31be2) (w 0x99c022800f1a72 0xee02288190053 0x199434f86250165 0x14f413886c50f0a))))) (q (q (q (q (w 0x6409e8c1b0a7e 0x94c4fa879b0e56 0x24bc1a0833d03de 0x24d411587a70dd6) (w 0xec3b78143041a 0x35dc1798df1072a 0x1a1c2ec80031a72 0xa4022800f000e)) (q (w 0x3e00282671bda 0x258a00cc05f0a2d 0xd0c05d40298766 0xdd41478abe8077) (w 0x3a022c5390276 0x2052003c0070052 0x114408d400f9bda 0x37b440b4029800e))) (q (q (w 0x37b4044881c80a3 0xc00380710646 0x19606f800680bf 0x20b202fc00500be) (w 0x20ac537805b00a6 0x1c440b88150646 0x2eb203fc003000e 0x43407080b1077e)) (q (w 0x20b2042c8171056 0x20ac537808500b6 0x104a042c8170646 0x2b8c66383ff0d2e) (w 0x263c1ba821704a6 0x4cc6c889d512c2 0x5cc07d872b01de 0x2143f68393101e)))) (q (q (q (w 0x205c191882b14de 0x1c440a800505ce 0x37b402f8003000e 0x17a042c59b00bf) (w 0x36ba044c00308fe 0x15ec50e8489011a 0xfb4398841d1362 0x23a40e180030572)) (q (w 0x5cc0778662811b 0x312c046800d100a 0xd14001800700e2 0x17c04480850c2a) (w 0x3430a891c801b 0x36002806500be 0x1d4c38d8a310055 0x34441cb83990eba))) (q (q (w 0x2304457865d17b2 0x167c2ec80530d9e 0x22c417388b31076 0x22fc44a800d00be) (w 0x1c06f8003000e 0x122400b88988057 0x1e344a985330a72 0x226c02988ab0cba)) (q (w 0x5e00188a90986 0x1c600380530019 0x2f94325840115fd 0x1a0c39584891462) (w 0x1284582408599fa 0x23bc08280850f92 0x1074098858300b6 0x1c1a282e70646)))))) (q (q (q (q (q (w 0x237a03fc05f00fe 0x24941ca86cf008a 0xb9c038807f11da 0x340038323002e) (w 0x14032805f0056 0x340308006801b 0x3200bc035001b 0x1cc031402b92c6)) (q (w 0x17f401f8a76806b 0xfe003800d12c6 0x340478c9312c5 0x1c20e8058808b) (w 0x114483405f801a 0xc052803f00be 0x3200bc0170646 0x1bc01d87dd0a0e))) (q (q (w 0x226c17380031162 0x1acc5f480d88077 0xac2fe85590896 0x11d201fc0171bda) (w 0x18540e18063033a 0x340038ded008b 0x273a00bc017007e 0x170c2fb899b0b3a)) (q (w 0x5e003800d002e 0x17422880a30bd9 0x28a470140298052 0xac00b80070052) (w 0x2d2427781748053 0x302458c8def01a2 0xa42e18cc7179a 0x34001802b080e)))) (q (q (q (w 0x1dc1ab4029800e 0x20540128bf10326 0xfac1cf8ded0402 0xcf41a087330de6) (w 0x123c07382bf0eba 0x22643d985390036 0x2254452889b1156 0xc8c0018837113a)) (q (w 0x207200dc00d000e 0x8a012c0030f3a 0xec28380730912 0x1c19180631396) (w 0x111c011c025001a 0xa401580bf0036 0x2540314025802e 0x1c00680250077))) (q (q (w 0x946f68384804b 0x960158003017e 0x247c46d8959104d 0xc2cd86151176) (w 0x340038045002e 0xa4012802b800a 0x9459d800c804b 0x14e461d4025800e)) (q (w 0x114430089628053 0x96012808f001a 0x3400d80bf12c5 0x8a00dc025002e) (w 0x31d404a802f08f2 0x1c20e806312c6 0x6c0128017001a 0x27c5cf857a802f))))) (q (q (q (q (w 0x11444e583fd0912 0xac39f859b05ce 0x3459d8007002e 0x3427f8005000e) (w 0x36ea003c00700c2 0x200a006c0070992 0x285a00bc7e30396 0xbc11e401b800e)) (q (w 0x37b460840238062 0x280c1fa8670804b 0x1c5c0188073012a 0x22ea015c2151766) (w 0x35c04540318106 0xac009403f80ba 0x37e4173801b1406 0x37b400180070062))) (q (q (w 0x3a015c0070152 0x182a007c0030026 0xc8c4c58037062a 0x37e2022c02b000e) (w 0x37b4413405f800e 0x1c50140618026 0x1966f680030026 0x182037c0070152)) (q (w 0x119c05c40618006 0x16444f68a890d5a 0x164699402f805e 0x107420382f90792) (w 0x1d4a02cc66b12c6 0x1a64011838d0ef2 0x16420382f90fee 0x22c447e88af12c6)))) (q (q (q (w 0xac335805f0006 0x1bc00380450b12 0x1cc44d88d928047 0xefc648405987da) (w 0x2a0c53285cb0782 0x1f0434a80590676 0x19ac001802f0c22 0xac00380450b12)) (q (w 0x16628387e2805f 0x2ac09a83931266 0x1c02f802f0c22 0x1c083802300de) (w 0x8e0038ded1406 0x29f43fd804b01c9 0x37b441384f911fa 0x1c02285890046))) (q (q (w 0x2a4002806f0056 0x4c0284023800e 0x42c4f2402f8006 0xbc0a58061000e) (w 0x11600180070646 0x112025cded1059 0x11600280070152 0xc600180070061)) (q (w 0x8e01180070159 0xd0c07a822b1709 0xec3f18049104a 0xac308850712c6) (w 0x6c018804500be 0x112028c0070046 0x8401f405f8a0e 0xac02f87e50922))))))) (q (q (q (q (q (q (w 0x144011801b0062 0x8401d88268043 0x53c00d804500a2 0x1400380a9000e) (w 0x1c054806509fe 0x22e430c802e8037 0x3112010c003000e 0x85409740238262)) (q (w 0x85401180208057 0x20ac191800f000e 0x8e6f680030026 0xe45d6848901d1) (w 0x3c2018c10d0946 0xc6018803b8aba 0xf0c0ef83070241 0x14cc26b8549091a))) (q (q (w 0x196c4d885770af6 0xe4c40789d70e62 0xf43d580310fda 0x3044415881f188a) (w 0x1c1918815103a 0x8400180130d36 0x146f680230036 0x180c26e80fc8063)) (q (w 0xe8459486730caa 0x127427280e9175a 0x434608882b188a 0x8c01080030026) (w 0x6c19180070062 0x292011c0051bda 0xc600180230646 0x2cf201fc3230c81)))) (q (q (q (w 0x324424485c71426 0xac01d84a30072 0xae48b8a4b021a 0x17447f84cd0ee1) (w 0x10424488d9159e 0x15dc2bd85330a76 0x1cc432d89611362 0xe4c40789d70e56)) (q (w 0x292c48b802b1006 0x326c30c8a211146 0x8400d80070006 0xae00280310046) (w 0x5c092860311f5 0x1d1424e81d3039e 0x841a286191146 0x1c01580310046))) (q (q (w 0x186448b40178036 0x5e0038023002e 0xdc18a82f912c5 0x180c4b140239316) (w 0x37b4079402b8136 0x323c07a80588063 0x261402a8d7e806f 0x15ec1f680990322)) (q (w 0x275436589b10e56 0xc6dc80370e32 0x326c01e87c11af6 0x162409c86170046) (w 0xc8c00d8017000e 0x1c64d810d0062 0x162011c01b002e 0x166430b80230686))))) (q (q (q (q (w 0x1c0018db90272 0x5c00d8b3b002e 0x8c27f80168047 0x37b46224017800a) (w 0x326c00180130047 0x345a64031800e 0x35fc096813300ba 0x31144b087e714f2)) (q (w 0x34bc6f6872b01de 0x326c00d861f182e 0x36e400b8d79072a 0x1c6bd82e70006) (w 0x24bc035812a801b 0x306c0d6872b027e 0xde42688f5072a 0x1c8c09f80751869))) (q (q (w 0x1f0401b808101ba 0xde64d88f5109a 0xd0c01b861704b1 0x6c01e800d0046) (w 0xc6dc8d7b0062 0x1c64d80171af2 0x3600280070b32 0x3600684ff0061)) (q (w 0x2ada011c007007e 0x9c415e870100ea 0x50c1708379023a 0x35fc692813b0fce) (w 0x187c47a87c10046 0x35ec00b8d79072a 0xf400680031b72 0x3600d80071936)))) (q (q (q (w 0x1f9c60b83271269 0x158c09d872d0dd6 0x8c6bf89570a72 0x35e41ca800d0c2e) (w 0x1c6dc8d7b002e 0x13fc2cc400d8006 0x360188007001a 0x3462280071825)) (q (w 0x1ec00c400d800e 0x340d0801d0b32 0xc64d8031007a 0x2052006c01b000e) (w 0xc00988a30a86 0x19e42d84019800e 0x2c9c1ba821704aa 0x1cbc4ea89611282))) (q (q (w 0x4c0068c170e56 0xb9c00382150006 0x4c1918025072a 0x4c00b804b0006) (w 0x7600c80210006 0x246448b8a4b00b5 0x8400c801d0c32 0x1400b80070006)) (q (w 0x4c00b804a8033 0x54c40d40218006 0x1cbc03389d51282 0x20ac40e8c170e56) (w 0x4c00683231822 0x3c01080190006 0x2a007cded005e 0x122402e891b159e)))))) (q (q (q (q (q (w 0x15ec46c88030a66 0x26c403387f10aee 0x24641568a4b0e62 0x288406988b91146) (w 0x1c191800f0c32 0x640018013002e 0x1a2005c005001a 0x205c0ab800f883a)) (q (w 0x5c1918c111056 0xc009801b001a 0x37b400e80070016 0x22e405b801a8033) (w 0x1c48c88a30006 0x4540074017802e 0x245c525849d002e 0xc00c86191172))) (q (q (w 0x6c003800d0016 0x3400d8b3b000a 0x3034005c033000f 0x32007c267001b) (w 0x5e00180131b1a 0x66006800717dd 0x375200bc01707ba 0x14c367882d127a)) (q (w 0x1854413881d1022 0x20ac40a8817001a 0x6e0018013002e 0x5c30a83fb104d) (w 0x6c0018013001a 0x6e30c8824802f 0xc009800d002e 0xf740054013800a)))) (q (q (q (w 0x11c006400b8026 0x5e30a800c8027 0x111c6498aad0141 0x3400ec96300c6) (w 0x3c00580130192 0x32422881008043 0x8e007800b0026 0x1cc63a84890085)) (q (w 0x22bc4b18063083a 0x225440b88b11182 0x84007800b0006 0x166c00640258046) (w 0xe340c286aa805f 0x15c23a80ef134e 0x11bc04b81eb0012 0x111c63a8aad07fa))) (q (q (w 0x18c20e807312c6 0x3400182b70a0e 0x3c00580130192 0x2601280230042) (w 0x236c1ca80351069 0x2c00488e9123e 0x940118021001e 0xadc3d74009805e)) (q (w 0x209c40e881b105a 0x8c012802f0012 0x258a004c00d0042 0x2cc45748b6d088e) (w 0x4c00780090b0e 0x13fc00540098016 0x3405480050012 0xecc4b1800a8013))))) (q (q (q (q (w 0x2cec0068c9b0012 0xf74004c00b0012 0x1c00b8b86801f 0x1b3c44040098012) (w 0x46400c88930052 0x21ec001887d0016 0x1c4418c3d000e 0x13fc0078009001a)) (q (w 0xdc4001c0050016 0x261e68002800f 0xa005ce0b0005 0xeb4001400d8886) (w 0x4e0aa8002801f 0xa00bc1510005 0x1c12d40198716 0x8e1ea80028043))) (q (q (w 0xa012c3d90005 0xe240014029870e 0xc61be8002805f 0xa01acbed0005) (w 0x2a3400140378702 0xe13080028073 0x81a003c0070021 0x2a008c013002e)) (q (w 0xcf4195401384ce 0x42464d401785c6 0xee009858b0016 0x2a143b0835711ad) (w 0x293432384b303e6 0xc7c39583291462 0x87414883ed141a 0x197430d88490bb2)))) (q (q (q (w 0xd142d6403d868a 0x1af41cf8a36807f 0x3d402784050a72 0x64c43080170282) (w 0xf43e588d70322 0x24bc1a2858b1706 0x244432e803f13aa 0x2c30d884911e2)) (q (w 0x334071873a802f 0x1f8418b84bf0083 0x340c3df82df01de 0xa4c03c898f065e) (w 0x275400b80730532 0x19741a28233007e 0x243c48888b7194a 0xec005861b1706))) (q (q (w 0x24009858b0006 0x2c5f7800b1b1a 0x2a01dc00b1936 0x12843dc40438c36) (w 0x1efa022c489093a 0x87a023c0791a0a 0xb404e404b8a0e 0xb5431e82510912)) (q (w 0xfd428687e0805b 0xcb419d802d116e 0x1bb436387bf0b9e 0x11c0c986ef0da6) (w 0xd8c01640518016 0x1441928a0d116e 0x12c0c986ef0da6 0x1efc2e782170522))))))))) (q (q (q (q (q (q (w 0xb600580471a0a 0xe3414d82530031 0x2445b86f9056a 0x1b1c364833105be) (w 0x1b40c986ed0dde 0x11c68287bf005a 0xc0058043194a 0x162c009803b1706)) (q (w 0x2c64d800b1b1a 0x66002800b17de 0xa6a016c0910025 0xfb43958707007a) (w 0x221c020403b868a 0x1f8416f80ef062e 0x263c19787bf008a 0xa6403c8ae11a06))) (q (q (w 0x2754005882300e6 0xfb439889b10e56 0x36c010403d868a 0x7f407b80f9009a) (w 0x5c0c9831f0076 0x1cac5c1892f007a 0x4c2c5800b07da 0xd1441188490bb2)) (q (w 0x2445b802d121e 0xa4c00b40219222 0x4c00580210566 0x243c00488b71046) (w 0x12b43c34017805a 0x5ac6fb80d10cb6 0x3c53585f707e2 0xb44878345002e)))) (q (q (q (w 0x82c2c5800b116e 0x186c00480130032 0x326c0058bef0016 0xcba007c0050016) (w 0x3d41a183730522 0x6632e803e802f 0x6444978963121e 0x2e0c00488b71222)) (q (w 0x862c5800f0266 0xd5403e80150181 0x1cec00880b51002 0x12842ff88d7097e) (w 0x8403980790f7e 0x298430f85d9060e 0x244447888490b16 0x4cc0058009116e))) (q (q (w 0x141c4874011801e 0x1b1c00b87e10032 0x24440c886ed125e 0x56099800b116e) (w 0x2be407a89bb009d 0x235c21f818f0526 0x17fc241892f137e 0x1efc48784a10032)) (q (w 0x540398079008e 0x244445b8011194a 0x2c2c580030012 0x2c30d800f0266) (w 0x2c5f7800b1b1a 0x29aa001c00b04ce 0x2c133858b005e 0x2c64d8003001e))))) (q (q (q (q (w 0x3e0318d548007 0x2c054841d01d9 0x2dbc06140118006 0x3e005800f002b) (w 0x29a00bc0a90015 0xe0c07a87e3002a 0x2430c88b91496 0x2c00880170056)) (q (w 0x2c00d82150006 0x14c008c00b187a 0x185400540158006 0x5600a8017904e) (w 0x258c00e803510ed 0xc008800b00c6 0x31d424a80a08033 0x13cc04388771926))) (q (q (w 0x2c00088b1014e 0x37c00c80150012 0x4a4001841d0022 0xc008800b00a6) (w 0x37ea008c019002a 0xa64149832f13b2 0x854007401594aa 0xdcc24a82b8801f)) (q (w 0x141c4b187e518ea 0xa9c45d800b083a 0x3c00586151176 0x29c00a8000801f) (w 0xc00580df00c6 0x18c153401580e6 0x1cc00586151176 0x3e0048003001e)))) (q (q (q (w 0xd0c07a8ad3000d 0x230447088ef124a 0x1e42e8905020a 0x2c2c24580c70fd1) (w 0x452a838301ea 0x2cec003862709e6 0x2c36780df083a 0x60018011001e)) (q (w 0x1cc00182690029 0x9a000c0090002 0x1e5848b43048a 0x2c000800f842a) (w 0x5600b80018006 0x5e00a86cf0005 0x290c4158c110f19 0x2cec004881d0dfe))) (q (q (w 0x4008800301be 0x2c0078017002a 0x1401180330006 0x4dc2424001804a) (w 0x400640038906 0x3e0188a58801b 0x28fa008c14d0015 0x3e0008a15001e)) (q (w 0x4c00acb3b0019 0x54669800a8027 0xd0c0398382802f 0x22243f0800301ea) (w 0x285430d80d31936 0x4011800b09f2 0xe00b8013002a 0xe0c149829913b5)))))) (q (q (q (q (w 0x2c06a80108027 0x2c66980010046 0x3b407a83828023 0x35420e87e31116) (w 0x2c30c80010046 0x1d8c0058615054e 0x34c00880230006 0x4a00ac0010016)) (q (w 0x186c44487e101ea 0x5400887630016 0x2a001c0230006 0x14001800101a6) (w 0x141c001c009004a 0x406a800a8023 0x124c2fc89548027 0x3400184f3080e))) (q (q (w 0x4601180110026 0x106a009c5010005 0x401480310822 0x195401b841a802b) (w 0x42638015135a 0xb5c05e4015801a 0x106c0078d4d0072 0x2c00384f309f6)) (q (w 0x4400088b50006 0x13ca003c015001a 0x600180010092 0x186446c8d250dad) (w 0x7c57b84b31442 0x13ec4c98597087e 0x34001800b083a 0x326c00880070002)))) (w 0x1401180110016 0x90026 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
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
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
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
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h55 h59 h95 h97 h103 h107 h108
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2573325 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3955,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 (R Z900 u2 2) 18),(R u34 Z1714 34),Z2789⟩,⟨⟨Z328,Z4040,Z328,Z328⟩,(R u82 Z1109 82),(R (R u103 Z2006 103) u111 111),Z3015⟩,⟨⟨(R u107 Z545 107),Z4149,(R u107 Z545 107),(R u107 Z545 107)⟩,Z1285,(R u108 (R u107 Z2256 107) 108),Z3521⟩,⟨Z719,(R u95 Z1476 95),(R (R Z2485 u111 111) u128 128),Z3841⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3974,(R u65 Z125 65),(R u65 Z125 65)⟩,Z937,(R u103 Z1791 103),(R u55 Z2860 55)⟩,⟨⟨Z382,Z4059,Z382,Z382⟩,(R u95 Z1160 95),(R u103 Z2047 103),(R (R Z3200 u61 61) u64 64)⟩,⟨⟨Z594,Z4165,Z594,Z594⟩,Z1337,(R (R Z2302 u47 47) u61 61),Z3593⟩,⟨Z777,Z1516,(R u55 Z2595 55),Z3878⟩⟩,⟨⟨⟨(R Z191 u66 66),Z3991,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z997 82),Z1872,Z2912⟩,⟨⟨(R u1 Z423 1),Z4078,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1205,Z2096,Z3325⟩,⟨Z633,Z1399,Z2339,Z3670⟩,⟨Z793,Z1546,Z2670,Z3913⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4017,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1058,(R u34 Z1917 34),Z2969⟩,⟨⟨Z486,Z4132,Z486,Z486⟩,Z1236,(R u98 Z2151 98),Z3437⟩,⟨Z665,Z1437,Z2368,Z3773⟩,⟨Z819,(R u95 Z1600 95),(R u55 Z2716 55),Z3934⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3959,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z906 82),(R u98 Z1736 98),Z2799⟩,⟨⟨(R u103 Z335 103),Z4044,(R u103 Z335 103),(R u103 Z335 103)⟩,(R u82 Z1120 82),Z2011,(R (R (R Z3092 u44 44) u59 59) u64 64)⟩,⟨⟨(R u107 Z554 107),Z4153,(R u107 Z554 107),(R u107 Z554 107)⟩,(R u18 Z1290 18),(R u108 Z2261 108),Z3540⟩,⟨Z723,(R u95 Z1487 95),(R Z2537 u97 97),Z3858⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3978,(R u65 Z129 65),(R u65 Z129 65)⟩,Z962,(R u34 Z1815 34),(R u55 Z2866 55)⟩,⟨⟨Z398,Z4063,Z398,Z398⟩,(R u95 Z1169 95),Z2054,Z3222⟩,⟨Z605,Z1355,(R (R Z2323 u111 111) u125 125),Z3613⟩,⟨Z781,Z1530,Z2623,Z3896⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4005,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1008 82),(R u103 Z1882 103),(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z440 65),Z4093,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1217,(R u107 Z2103 107),Z3335⟩,⟨Z643,Z1404,Z2344,Z3735⟩,⟨Z797,Z1550,Z2681,Z3917⟩⟩,⟨⟨⟨Z282,Z4024,Z282,Z282⟩,Z1069,(R u98 Z1938 98),Z2991⟩,⟨⟨Z504,Z4137,Z504,Z504⟩,Z1251,(R u98 Z2160 98),Z3460⟩,⟨Z670,Z1442,Z2374,Z3810⟩,⟨Z823,(R (R Z1629 u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z3938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z3963,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z912 82),(R u98 Z1742 98),(R u63 (R u55 Z2808 55) 63)⟩,⟨⟨(R u103 Z344 103),Z4048,(R u103 Z344 103),(R u103 Z344 103)⟩,(R u55 Z1136 55),(R u103 Z2039 103),(R u108 Z3111 108)⟩,⟨⟨Z559,Z4157,Z559,Z559⟩,(R u18 Z1306 18),(R u108 Z2267 108),Z3560⟩,⟨(R (R Z748 u31 31) u47 47),Z1502,(R u34 (R u18 Z2557 18) 34),Z3863⟩⟩,⟨⟨⟨Z160,Z3982,Z160,Z160⟩,Z967,(R u98 Z1828 98),Z2901⟩,⟨⟨Z404,Z4070,Z404,Z404⟩,Z1184,Z2063,(R (R Z3226 u125 125) u128 128)⟩,⟨Z612,(R (R Z1367 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3618⟩,⟨Z785,Z1535,(R (R Z2642 u119 119) u123 123),Z3901⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4009,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1021,(R u103 Z1892 103),(R (R Z2959 u123 123) u125 125)⟩,⟨⟨(R u65 Z447 65),Z4101,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1224,Z2117,Z3385⟩,⟨Z650,Z1412,Z2358,Z3756⟩,⟨Z808,(R u127 (R u95 Z1588 95) 127),Z2692,Z3922⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4029,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u18 Z1077 18),(R u98 Z1948 98),Z2997⟩,⟨⟨Z513,Z4141,Z513,Z513⟩,Z1265,(R u108 (R u107 Z2200 107) 108),Z3465⟩,⟨Z694,Z1447,Z2381,Z3818⟩,⟨(R u18 (R u1 Z838 1) 18),(R u95 Z1634 95),(R (R Z2752 u119 119) u125 125),Z3943⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3967,(R u65 Z115 65),(R u65 Z115 65)⟩,Z922,(R u103 Z1778 103),(R u63 (R u55 Z2821 55) 63)⟩,⟨⟨Z363,Z4055,Z363,Z363⟩,(R u55 Z1148 55),(R u103 Z2043 103),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨(R Z589 u44 44),Z4161,(R Z589 u44 44),(R Z589 u44 44)⟩,(R u82 Z1325 82),Z2276,Z3578⟩,⟨(R u95 Z758 95),Z1509,(R u98 (R u82 Z2583 82) 98),Z3873⟩⟩,⟨⟨⟨Z184,Z3986,Z184,Z184⟩,(R u18 Z981 18),(R u108 (R u98 Z1839 98) 108),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z411 1),Z4074,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1192,(R Z2088 u43 43),Z3317⟩,⟨Z628,(R Z1391 u123 123),Z2332,Z3637⟩,⟨Z789,Z1540,Z2652,Z3908⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4013,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1046,(R Z1903 u97 97),(R (R Z2964 u123 123) u125 125)⟩,⟨⟨Z455,Z4128,Z455,Z455⟩,Z1228,(R u34 Z2135 34),Z3417⟩,⟨Z654,Z1427,Z2363,Z3762⟩,⟨Z815,(R u127 (R u95 Z1595 95) 127),Z2700,Z3926⟩⟩,⟨⟨⟨Z308,Z4033,Z308,Z308⟩,(R u18 Z1094 18),(R u103 Z1988 103),Z3004⟩,⟨⟨Z529,Z4145,Z529,Z529⟩,Z1277,(R u108 (R u107 Z2252 107) 108),Z3491⟩,⟨Z705,(R (R Z1471 u31 31) u61 61),(R (R Z2459 u47 47) u64 64),Z3833⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1658 u128 128),Z2782,Z3947⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3956,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z901 82),(R u34 Z1719 34),Z2793⟩,⟨⟨(R u103 Z330 103),Z4041,(R u103 Z330 103),(R u103 Z330 103)⟩,(R u82 Z1113 82),(R (R (R u103 Z2008 103) u111 111) u119 119),Z3016⟩,⟨⟨(R u107 Z547 107),Z4150,(R u107 Z547 107),(R u107 Z547 107)⟩,Z1286,(R u108 (R u107 Z2257 107) 108),Z3524⟩,⟨Z720,Z1478,Z2488,Z3848⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3975,(R u65 Z126 65),(R u65 Z126 65)⟩,Z950,(R u107 Z1792 107),(R u55 Z2862 55)⟩,⟨⟨Z385,Z4060,Z385,Z385⟩,Z1161,Z2051,(R (R Z3201 u61 61) u64 64)⟩,⟨⟨(R u108 Z595 108),Z4166,(R u108 Z595 108),(R u108 Z595 108)⟩,Z1341,Z2307,Z3595⟩,⟨Z778,Z1525,Z2598,Z3879⟩⟩,⟨⟨⟨Z194,Z3998,Z194,Z194⟩,(R u82 Z999 82),(R Z1875 u39 39),Z2922⟩,⟨⟨(R u1 Z426 1),Z4083,(R u1 Z426 1),(R u1 Z426 1)⟩,Z1212,Z2097,Z3327⟩,⟨Z634,Z1400,Z2341,Z3697⟩,⟨Z794,Z1547,Z2678,Z3914⟩⟩,⟨⟨⟨Z244,Z4018,Z244,Z244⟩,Z1059,(R u98 Z1932 98),Z2978⟩,⟨⟨Z489,Z4134,Z489,Z489⟩,Z1239,(R u108 (R u98 Z2154 98) 108),Z3439⟩,⟨Z667,Z1438,Z2369,Z3793⟩,⟨Z820,Z1606,Z2732,Z3935⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3960,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z907 82),(R u98 Z1737 98),Z2802⟩,⟨⟨(R u103 Z336 103),Z4045,(R u103 Z336 103),(R u103 Z336 103)⟩,(R u82 Z1121 82),Z2026,(R (R Z3093 u59 59) u64 64)⟩,⟨⟨(R u107 Z556 107),Z4154,(R u107 Z556 107),(R u107 Z556 107)⟩,(R u18 Z1293 18),(R u108 Z2262 108),Z3546⟩,⟨Z724,(R Z1498 u125 125),(R Z2538 u97 97),Z3859⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3979,(R u65 Z130 65),(R u65 Z130 65)⟩,Z963,(R Z1824 u44 44),(R u55 Z2869 55)⟩,⟨⟨Z400,Z4064,Z400,Z400⟩,(R u95 Z1172 95),Z2055,Z3223⟩,⟨(R u108 Z606 108),(R (R Z1363 u31 31) u59 59),(R Z2324 u111 111),Z3614⟩,⟨Z782,Z1532,Z2624,Z3897⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4006,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1009 82),Z1886,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z441 65),Z4095,(R u65 Z441 65),(R u65 Z441 65)⟩,Z1218,(R u107 Z2106 107),Z3337⟩,⟨Z645,Z1406,Z2345,Z3737⟩,⟨Z804,Z1551,Z2682,Z3918⟩⟩,⟨⟨⟨Z287,Z4025,Z287,Z287⟩,Z1070,(R u98 Z1942 98),Z2992⟩,⟨⟨(R Z509 u66 66),Z4138,(R Z509 u66 66),(R Z509 u66 66)⟩,Z1256,(R u98 Z2161 98),Z3462⟩,⟨Z671,Z1443,Z2375,Z3813⟩,⟨Z828,(R (R Z1630 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z3964,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z914 82),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R u63 (R u55 Z2811 55) 63)⟩,⟨⟨(R u103 Z345 103),Z4049,(R u103 Z345 103),(R u103 Z345 103)⟩,(R u55 Z1139 55),(R u103 Z2040 103),Z3112⟩,⟨⟨Z565,Z4158,Z565,Z565⟩,(R u82 Z1316 82),(R u108 Z2268 108),Z3572⟩,⟨(R (R Z749 u31 31) u47 47),Z1503,(R u34 (R u18 Z2560 18) 34),Z3864⟩⟩,⟨⟨⟨Z161,Z3983,Z161,Z161⟩,Z970,(R u98 Z1829 98),Z2904⟩,⟨⟨Z405,Z4071,Z405,Z405⟩,Z1187,Z2064,(R (R Z3227 u125 125) u128 128)⟩,⟨Z618,(R u95 Z1378 95),Z2329,Z3619⟩,⟨Z786,Z1536,(R (R Z2645 u119 119) u123 123),Z3902⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4010,(R u65 Z225 65),(R u65 Z225 65)⟩,Z1023,(R u103 Z1893 103),(R (R Z2960 u123 123) u125 125)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1225,(R u34 Z2122 34),Z3395⟩,⟨Z651,Z1413,Z2359,Z3758⟩,⟨Z810,(R u127 (R u95 Z1589 95) 127),Z2696,Z3923⟩⟩,⟨⟨⟨Z300,Z4030,Z300,Z300⟩,(R u18 Z1082 18),(R u98 Z1949 98),Z2998⟩,⟨⟨Z517,Z4142,Z517,Z517⟩,Z1268,(R u108 (R u107 Z2205 107) 108),Z3467⟩,⟨Z695,Z1452,Z2435,Z3821⟩,⟨(R u18 (R u1 Z840 1) 18),(R u95 Z1637 95),Z2753,Z3944⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3971,(R u65 Z116 65),(R u65 Z116 65)⟩,Z926,(R u107 Z1780 107),(R u63 (R u55 Z2824 55) 63)⟩,⟨⟨Z366,Z4056,Z366,Z366⟩,(R Z1150 u31 31),(R u103 Z2044 103),Z3177⟩,⟨⟨(R Z590 u44 44),Z4162,(R Z590 u44 44),(R Z590 u44 44)⟩,(R u82 Z1329 82),(R (R Z2297 u47 47) u61 61),Z3579⟩,⟨(R u95 Z764 95),Z1510,(R u98 (R u82 Z2586 82) 98),Z3874⟩⟩,⟨⟨⟨Z185,Z3987,Z185,Z185⟩,(R u18 Z983 18),(R u108 (R u98 Z1840 98) 108),(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z414 1),Z4075,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1196,(R u107 Z2091 107),Z3318⟩,⟨Z630,Z1394,Z2333,Z3639⟩,⟨Z790,Z1541,Z2655,Z3909⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4014,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1048,Z1905,Z2965⟩,⟨⟨Z459,Z4129,Z459,Z459⟩,Z1229,(R u34 Z2137 34),Z3420⟩,⟨Z657,Z1429,Z2364,Z3763⟩,⟨Z816,(R u127 (R u95 Z1597 95) 127),(R u55 Z2703 55),Z3930⟩⟩,⟨⟨⟨Z314,Z4034,Z314,Z314⟩,(R u18 Z1095 18),(R u103 Z1991 103),Z3010⟩,⟨⟨Z539,Z4146,Z539,Z539⟩,Z1280,(R u108 (R u107 Z2253 107) 108),Z3493⟩,⟨Z714,(R (R Z1473 u31 31) u61 61),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3835⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 (R u1 Z1666 1) 34),Z2783,Z3951⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3957,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z902 82),(R u34 (R Z1729 u2 2) 34),Z2794⟩,⟨⟨Z331,Z4042,Z331,Z331⟩,(R u82 Z1115 82),(R (R (R u103 Z2009 103) u111 111) u119 119),Z3017⟩,⟨⟨(R u107 Z548 107),Z4151,(R u107 Z548 107),(R u107 Z548 107)⟩,Z1287,(R u108 (R u107 Z2258 107) 108),Z3525⟩,⟨Z721,(R u95 Z1484 95),Z2511,Z3849⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3976,(R u65 Z127 65),(R u65 Z127 65)⟩,Z952,(R u34 Z1811 34),(R u55 Z2863 55)⟩,⟨⟨Z387,Z4061,Z387,Z387⟩,(R u95 Z1163 95),Z2052,Z3220⟩,⟨⟨Z599,Z4167,Z599,Z599⟩,Z1343,Z2311,Z3596⟩,⟨Z779,Z1528,(R u55 Z2601 55),Z3881⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4000,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1000 82),(R u103 Z1880 103),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z434 65),Z4085,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1215,Z2100,Z3328⟩,⟨Z637,Z1401,Z2342,Z3706⟩,⟨Z795,Z1548,Z2679,Z3915⟩⟩,⟨⟨⟨Z262,Z4019,Z262,Z262⟩,Z1064,(R u98 Z1936 98),Z2989⟩,⟨⟨Z497,Z4135,Z497,Z497⟩,Z1247,(R u108 (R u98 Z2157 98) 108),Z3445⟩,⟨Z668,Z1439,Z2370,Z3794⟩,⟨Z821,Z1617,Z2733,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3961,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z909 82),(R u98 Z1739 98),Z2804⟩,⟨⟨(R u103 Z341 103),Z4046,(R u103 Z341 103),(R u103 Z341 103)⟩,Z1129,Z2029,(R (R (R Z3094 u44 44) u59 59) u64 64)⟩,⟨⟨(R u107 Z557 107),Z4155,(R u107 Z557 107),(R u107 Z557 107)⟩,(R u18 Z1297 18),(R u108 Z2265 108),Z3553⟩,⟨Z725,Z1500,(R Z2539 u97 97),Z3860⟩⟩,⟨⟨⟨Z141,Z3980,Z141,Z141⟩,Z964,(R u98 Z1826 98),Z2897⟩,⟨⟨Z401,Z4065,Z401,Z401⟩,(R Z1178 u119 119),Z2056,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u108 Z607 108),(R (R Z1364 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3615⟩,⟨Z783,Z1533,Z2636,Z3899⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4007,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1011 82),Z1887,Z2946⟩,⟨⟨(R u65 Z443 65),Z4097,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1222,Z2109,Z3339⟩,⟨Z646,Z1407,Z2356,Z3739⟩,⟨Z805,(R u127 (R u95 Z1583 95) 127),Z2690,Z3919⟩⟩,⟨⟨⟨Z288,Z4027,Z288,Z288⟩,Z1074,(R u98 Z1943 98),Z2994⟩,⟨⟨(R Z510 u66 66),Z4139,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1259,(R u98 Z2163 98),Z3463⟩,⟨Z690,Z1445,Z2377,Z3816⟩,⟨Z830,(R (R Z1631 u31 31) u64 64),(R (R Z2750 u119 119) u125 125),Z3940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3965,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 (R Z916 u66 66) 82),Z1746,(R u63 (R u55 Z2815 55) 63)⟩,⟨⟨(R u103 Z346 103),Z4050,(R u103 Z346 103),(R u103 Z346 103)⟩,(R u55 Z1142 55),(R u103 Z2041 103),(R u108 Z3113 108)⟩,⟨⟨(R Z587 u44 44),Z4159,(R Z587 u44 44),(R Z587 u44 44)⟩,(R u82 Z1319 82),(R u108 Z2269 108),Z3574⟩,⟨(R (R Z750 u31 31) u47 47),Z1504,(R u34 (R u18 Z2561 18) 34),Z3866⟩⟩,⟨⟨⟨Z172,Z3984,Z172,Z172⟩,(R u18 Z971 18),(R u108 (R u98 Z1836 98) 108),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨Z406,Z4072,Z406,Z406⟩,Z1190,Z2070,(R Z3228 u125 125)⟩,⟨Z621,(R u95 Z1379 95),Z2330,Z3620⟩,⟨Z787,Z1538,(R (R Z2646 u119 119) u123 123),Z3903⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4011,(R u65 Z227 65),(R u65 Z227 65)⟩,Z1038,(R u103 Z1894 103),(R (R Z2961 u123 123) u125 125)⟩,⟨⟨(R u65 Z450 65),Z4126,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1226,(R u34 Z2125 34),Z3412⟩,⟨Z652,Z1414,Z2361,Z3759⟩,⟨Z812,(R u127 (R u95 Z1592 95) 127),Z2697,Z3924⟩⟩,⟨⟨⟨Z302,Z4031,Z302,Z302⟩,(R u18 Z1083 18),(R u98 Z1950 98),Z3001⟩,⟨⟨Z518,Z4143,Z518,Z518⟩,Z1271,(R (R (R u107 Z2222 107) u111 111) u123 123),Z3488⟩,⟨Z702,(R (R Z1469 u31 31) u61 61),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3823⟩,⟨(R u82 (R u65 Z859 65) 82),(R u95 Z1640 95),Z2776,Z3945⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3972,(R u65 Z117 65),(R u65 Z117 65)⟩,Z934,(R u107 (R u103 Z1789 103) 107),(R u55 (R Z2829 u39 39) 55)⟩,⟨⟨Z378,Z4057,Z378,Z378⟩,(R u95 Z1157 95),(R u103 Z2045 103),(R (R Z3198 u61 61) u64 64)⟩,⟨⟨(R Z591 u44 44),Z4163,(R Z591 u44 44),(R Z591 u44 44)⟩,(R u82 Z1331 82),(R (R Z2299 u47 47) u61 61),Z3589⟩,⟨(R u95 Z767 95),Z1513,(R u98 (R u82 Z2587 82) 98),Z3875⟩⟩,⟨⟨⟨Z187,Z3988,Z187,Z187⟩,(R u18 Z985 18),(R u98 Z1841 98),(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4076,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1199,(R u107 Z2093 107),Z3321⟩,⟨Z631,Z1395,Z2335,Z3641⟩,⟨Z791,Z1542,Z2656,Z3911⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4015,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1053,(R u34 Z1911 34),Z2966⟩,⟨⟨Z472,Z4130,Z472,Z472⟩,Z1231,(R u108 (R u98 Z2145 98) 108),Z3432⟩,⟨Z659,Z1432,Z2365,Z3764⟩,⟨Z817,(R u127 (R u95 Z1598 95) 127),(R u55 Z2704 55),Z3931⟩⟩,⟨⟨⟨Z317,Z4035,Z317,Z317⟩,(R u82 Z1103 82),(R u103 Z1997 103),Z3012⟩,⟨⟨(R u107 Z542 107),Z4147,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1282,(R u108 (R u107 Z2254 107) 108),Z3495⟩,⟨Z716,(R u95 Z1474 95),(R (R Z2461 u44 44) u64 64),Z3837⟩,⟨(R u18 Z890 18),(R u34 (R u1 Z1668 1) 34),Z2787,Z3952⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3958,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u82 Z903 82),(R u98 Z1735 98),Z2795⟩,⟨⟨(R u103 Z333 103),Z4043,(R u103 Z333 103),(R u103 Z333 103)⟩,(R u82 Z1119 82),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3071⟩,⟨⟨(R u107 Z551 107),Z4152,(R u107 Z551 107),(R u107 Z551 107)⟩,Z1288,(R u108 (R u107 Z2259 107) 108),Z3536⟩,⟨Z722,(R u95 Z1485 95),Z2525,Z3854⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3977,(R u65 Z128 65),(R u65 Z128 65)⟩,Z961,(R u34 Z1812 34),(R u55 Z2865 55)⟩,⟨⟨Z391,Z4062,Z391,Z391⟩,(R u95 Z1166 95),Z2053,Z3221⟩,⟨(R u108 Z604 108),Z1344,Z2320,Z3602⟩,⟨Z780,Z1529,(R u55 Z2607 55),Z3895⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4004,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1007 82),(R u103 Z1881 103),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z437 65),Z4091,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1216,(R u107 Z2102 107),Z3333⟩,⟨Z638,Z1403,Z2343,Z3733⟩,⟨Z796,Z1549,Z2680,Z3916⟩⟩,⟨⟨⟨Z275,Z4020,Z275,Z275⟩,Z1065,(R u98 Z1937 98),Z2990⟩,⟨⟨Z498,Z4136,Z498,Z498⟩,Z1248,(R u108 (R u98 Z2158 98) 108),Z3452⟩,⟨Z669,Z1441,Z2371,Z3799⟩,⟨Z822,(R (R Z1628 u31 31) u64 64),Z2736,Z3937⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z3962,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z910 82),(R u98 Z1740 98),Z2805⟩,⟨⟨(R u103 Z342 103),Z4047,(R u103 Z342 103),(R u103 Z342 103)⟩,(R u55 Z1133 55),Z2031,(R (R (R Z3096 u44 44) u59 59) u64 64)⟩,⟨⟨(R u107 Z558 107),Z4156,(R u107 Z558 107),(R u107 Z558 107)⟩,(R u18 Z1303 18),(R u108 Z2266 108),Z3559⟩,⟨(R (R Z747 u31 31) u47 47),Z1501,(R u34 (R u18 Z2551 18) 34),Z3861⟩⟩,⟨⟨⟨Z158,Z3981,Z158,Z158⟩,Z966,(R u108 (R u98 Z1827 98) 108),Z2898⟩,⟨⟨Z403,Z4069,Z403,Z403⟩,Z1182,Z2057,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u108 Z611 108),(R (R Z1366 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3616⟩,⟨Z784,Z1534,(R (R Z2641 u119 119) u123 123),Z3900⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4008,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1012 82),Z1888,Z2958⟩,⟨⟨(R u65 Z446 65),Z4099,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1223,(R Z2115 u97 97),Z3341⟩,⟨Z648,Z1411,Z2357,Z3741⟩,⟨Z807,(R u127 (R u95 Z1586 95) 127),Z2691,Z3921⟩⟩,⟨⟨⟨Z293,Z4028,Z293,Z293⟩,Z1076,(R u98 Z1944 98),Z2995⟩,⟨⟨Z512,Z4140,Z512,Z512⟩,Z1260,(R u108 (R u107 Z2198 107) 108),Z3464⟩,⟨Z693,Z1446,Z2380,Z3817⟩,⟨(R u18 (R u1 Z836 1) 18),(R u95 Z1633 95),(R Z2751 u125 125),Z3942⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3966,(R u1 Z100 1),(R u1 Z100 1)⟩,Z917,(R u107 (R u103 Z1777 103) 107),(R u63 (R u55 Z2817 55) 63)⟩,⟨⟨Z347,Z4051,Z347,Z347⟩,(R u55 Z1145 55),(R u103 Z2042 103),(R u108 Z3117 108)⟩,⟨⟨(R Z588 u44 44),Z4160,(R Z588 u44 44),(R Z588 u44 44)⟩,(R u82 Z1323 82),(R u108 Z2275 108),Z3575⟩,⟨Z755,Z1507,(R u98 (R u82 Z2577 82) 98),Z3868⟩⟩,⟨⟨⟨Z175,Z3985,Z175,Z175⟩,(R u18 Z974 18),(R u98 Z1837 98),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z408 1),Z4073,(R u1 Z408 1),(R u1 Z408 1)⟩,Z1191,Z2083,(R Z3229 u128 128)⟩,⟨Z622,(R u95 Z1384 95),Z2331,Z3632⟩,⟨Z788,Z1539,Z2647,Z3904⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4012,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1043,Z1898,(R Z2963 u125 125)⟩,⟨⟨(R u65 Z452 65),Z4127,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1227,(R u34 Z2134 34),Z3415⟩,⟨Z653,Z1424,Z2362,Z3760⟩,⟨Z814,(R u127 (R u95 Z1594 95) 127),Z2699,Z3925⟩⟩,⟨⟨⟨Z305,Z4032,Z305,Z305⟩,(R u18 Z1087 18),(R u103 Z1985 103),Z3003⟩,⟨⟨Z524,Z4144,Z524,Z524⟩,Z1274,(R u108 (R u107 Z2250 107) 108),Z3489⟩,⟨Z703,(R (R Z1470 u31 31) u61 61),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3830⟩,⟨(R u82 (R u65 Z862 65) 82),Z1643,Z2781,Z3946⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3973,(R u65 Z118 65),(R u65 Z118 65)⟩,Z935,(R u107 (R u103 Z1790 103) 107),Z2859⟩,⟨⟨Z380,Z4058,Z380,Z380⟩,Z1158,(R u103 Z2046 103),(R (R Z3199 u61 61) u64 64)⟩,⟨⟨Z593,Z4164,Z593,Z593⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3591⟩,⟨(R Z772 u111 111),Z1515,Z2594,Z3876⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3989,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u18 Z986 18),Z1852,(R Z2911 u128 128)⟩,⟨⟨(R u1 Z421 1),Z4077,(R u1 Z421 1),(R u1 Z421 1)⟩,Z1202,(R u107 Z2094 107),Z3324⟩,⟨Z632,Z1398,Z2337,Z3654⟩,⟨Z792,Z1545,Z2667,Z3912⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4016,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1057,(R u34 Z1916 34),Z2968⟩,⟨⟨(R Z484 u2 2),Z4131,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1235,(R u98 Z2148 98),Z3434⟩,⟨Z663,Z1433,Z2367,Z3765⟩,⟨Z818,(R u127 (R u95 Z1599 95) 127),(R u55 Z2713 55),Z3933⟩⟩,⟨⟨⟨(R Z323 u39 39),Z4036,(R Z323 u39 39),(R Z323 u39 39)⟩,(R u82 Z1107 82),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3013⟩,⟨⟨Z543,Z4148,Z543,Z543⟩,Z1283,(R u108 (R u107 Z2255 107) 108),Z3496⟩,⟨Z718,(R u95 Z1475 95),(R u108 Z2479 108),Z3840⟩,⟨(R u18 Z891 18),(R u34 (R u1 Z1669 1) 34),Z2788,Z3954⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
