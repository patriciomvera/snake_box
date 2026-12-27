import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s2568065 : Store4 := (node (node (node (node (node (lf 155655) (lf 35737416572945) (lf 133606435250403) (lf 128653061865496)) (node (lf 117108525703317) (lf 4094124075) (lf 134156727894226) (lf 102266795671606)) (node (lf 1288047087694594070) (lf 15638012041) (lf 3211559) (lf 126458199326806)) (node (lf 126456052433063) (lf 14295916693) (lf 3342691) (lf 126456052433063))) (node (node (lf 1663117) (lf 133053122248883) (lf 1612345848116068390) (lf 10469900316)) (node (lf 118208171548823) (lf 35738222026781) (lf 942187) (lf 113262180548666)) (node (lf 35736342749201) (lf 761933) (lf 3424567) (lf 15704342624)) (node (lf 15637881001) (lf 118211594469526) (lf 3539313) (lf 15637881001))) (node (node (lf 9961593097067841052678) (lf 12685058197) (lf 108807456308923179341512744) (lf 128653464518686)) (node (lf 7969822190145161576584) (lf 581699) (lf 134156258083004) (lf 827456)) (node (lf 88521290514584) (lf 7583948873) (lf 3260741) (lf 15436021862)) (node (lf 1417261) (lf 6107586587) (lf 83572547584016) (lf 1417261))) (node (node (lf 792721505079378060) (lf 66524279136309) (lf 15906726093) (lf 983075)) (node (lf 12550660251) (lf 127008023060679) (lf 3424537) (lf 16241279043)) (node (lf 1876149) (lf 133605361361107) (lf 3473751) (lf 1876149)) (node (lf 1360112928808026126) (lf 12839352759550854397980) (lf 9664659472) (lf 1360112928808026126)))) (node (node (node (lf 1543626759) (lf 97318524493969) (lf 1876069) (lf 86871887822876)) (node (lf 30238650343447) (lf 3959775259) (lf 2007157) (lf 117659958689846)) (node (lf 720663361889681550) (lf 12175328519691929477186) (lf 3244331) (lf 14362280022)) (node (lf 3825606697) (lf 14832803989) (lf 3506535) (lf 3825606697))) (node (node (lf 1400987) (lf 7852171315) (lf 127008828350631) (lf 95668115193886)) (node (lf 117658348617879) (lf 103916399665309) (lf 876603) (lf 12483076154)) (node (lf 53328528777241) (lf 15906480331) (lf 3277117) (lf 15436914790)) (node (lf 58827831894059) (lf 53332287348761) (lf 3309941) (lf 58827831894059))) (node (node (lf 96217938927759) (lf 1396146674501828630) (lf 128108407095464) (lf 12214255651)) (node (lf 32437673631771) (lf 11953940565911115726914) (lf 3227907) (lf 917568)) (node (lf 352291) (lf 7584096333) (lf 3211591) (lf 16241279088)) (node (lf 4094042157) (lf 120410684874907) (lf 100065222246416) (lf 4094042157))) (node (node (lf 1812111379) (lf 66524279136297) (lf 7584161841) (lf 11677491246)) (node (lf 1286173) (lf 126458200129735) (lf 3391773) (lf 13825212494)) (node (lf 56628540203047) (lf 133055538430163) (lf 3244381) (lf 56628540203047)) (node (lf 96768768655502) (lf 121510733389981) (lf 95667712540696) (lf 96768768655502)))) (node (node (node (lf 4764917767) (lf 32439284441139) (lf 1876195) (lf 10469507100)) (node (lf 47830836371475) (lf 103366643826858) (lf 13724904574675183108148) (lf 15369420854)) (node (lf 87971601760398) (lf 129207314784459) (lf 3457327) (lf 126458467762266)) (node (lf 11879653543) (lf 1540279456911474710) (lf 3342697) (lf 11879653543))) (node (node (lf 95118293082253) (lf 7852236853) (lf 127558852591782) (lf 10603749406)) (node (lf 48930482233367) (lf 12685107357) (lf 2007261) (lf 12483166266)) (node (lf 35736342700049) (lf 13893189830) (lf 3440961) (lf 1876080)) (node (lf 129204361732267) (lf 66526963769417) (lf 3424633) (lf 129204361732267))) (node (node (lf 13892837519) (lf 100617327796375) (lf 7181459499) (lf 13825064995)) (node (lf 50031738740763) (lf 125358554317000) (lf 3350935) (lf 14362001475)) (node (lf 434217) (lf 12396716463577138528272) (lf 3359055) (lf 434217)) (node (lf 12685025453) (lf 120410617757850) (lf 113259361976336) (lf 12685025453))) (node (node (lf 5570224147) (lf 66524816023593) (lf 7852679251) (lf 11677728814)) (node (lf 85837127663781805736280076) (lf 729161) (lf 3490079) (lf 128656685744206)) (node (lf 88859811120682653817520134) (lf 7852433491) (lf 3473761) (lf 88859811120682653817520134)) (node (lf 62125695688749) (lf 995415378645057692) (lf 10201096216) (lf 62125695688749)))) (node (node (node (lf 110512261243017) (lf 133602945179827) (lf 1892455) (lf 10469769244)) (node (lf 47832447049751) (lf 102816283967642) (lf 1693419988130267224) (lf 133053121708086)) (node (lf 35736342749213) (lf 15772278987) (lf 3277107) (lf 14630715482)) (node (lf 12416589993) (lf 118211661586583) (lf 3441009) (lf 12416589993))) (node (node (lf 25840603750407) (lf 12148170901) (lf 62129454243913) (lf 10603986974)) (node (lf 101715631349897) (lf 1441187618913452080) (lf 1810621) (lf 13825065024)) (node (lf 88521357631641) (lf 113813011087502) (lf 3547567) (lf 1876088)) (node (lf 12550791339) (lf 119311374647496) (lf 3219847) (lf 12550791339))) (node (node (lf 2214731791) (lf 101167352037526) (lf 129758144315562) (lf 1876003)) (node (lf 120407194837147) (lf 98530627489893313900199942) (lf 3547567) (lf 1876035)) (node (lf 1482921) (lf 50033618214931) (lf 3162451) (lf 1482921)) (node (lf 26941189316623) (lf 53332555816989) (lf 126453501706256) (lf 26941189316623))) (node (node (lf 1220629) (lf 101717040857256) (lf 134706483716307) (lf 128654538260526)) (node (lf 8117414157133615939732) (lf 14564270279) (lf 3227941) (lf 119861129461846)) (node (lf 127005875364007) (lf 7852433429) (lf 3162467) (lf 127005875364007)) (node (lf 62126769446959) (lf 1859683) (lf 10201333784) (lf 62126769446959))))) (node (node (node (node (lf 548883) (lf 62126769446953) (lf 128658297356515) (lf 10201464856)) (node (lf 116560313417877) (lf 4094124059) (lf 134156727894194) (lf 12214337590)) (node (lf 1288047087694594062) (lf 1044953874296258696) (lf 3309863) (lf 128657222615126)) (node (lf 1384489) (lf 14832836821) (lf 3359079) (lf 1384489))) (node (node (lf 1269903) (lf 133053390684339) (lf 1612345298024710182) (lf 133051376877596)) (node (lf 118209782161559) (lf 35738221977629) (lf 942171) (lf 117660227125306)) (node (lf 53328528793617) (lf 893005) (lf 3473719) (lf 917600)) (node (lf 15637749897) (lf 1777753) (lf 3359091) (lf 15637749897))) (node (node (lf 10671497359) (lf 16443220149) (lf 108807751456828358694338600) (lf 10604118046)) (node (lf 7969822190145161560200) (lf 614467) (lf 3162371) (lf 1876032)) (node (lf 88521290514576) (lf 7584096335) (lf 3293509) (lf 15704391786)) (node (lf 3288703019) (lf 12765561280206010400794) (lf 85771570872336) (lf 3288703019))) (node (node (lf 792721505079378056) (lf 35737953558569) (lf 15906726061) (lf 100067235512366)) (node (lf 14698143899) (lf 127008023109831) (lf 3490073) (lf 983107)) (node (lf 125356406571176) (lf 133605361377491) (lf 3490135) (lf 125356406571176)) (node (lf 792729753094504590) (lf 14832853205) (lf 85772107743256) (lf 792729753094504590)))) (node (node (node (lf 2617368583) (lf 97318457409704) (lf 827491) (lf 95667980976156)) (node (lf 47830836387863) (lf 103916399648939) (lf 66528306159701) (lf 119858981978166)) (node (lf 720663361889681550) (lf 120410416455883) (lf 3309867) (lf 14630518874)) (node (lf 3288670217) (lf 1761367) (lf 3539303) (lf 3288670217))) (node (node (lf 1663131) (lf 4094107701) (lf 127558852821190) (lf 100066161770526)) (node (lf 117659959230615) (lf 12685107381) (lf 745531) (lf 15369453626)) (node (lf 35736342732817) (lf 15906611405) (lf 3350935) (lf 15704342629)) (node (lf 10994736881380184383522) (lf 66526426882121) (lf 3342709) (lf 10994736881380184383522))) (node (node (lf 113810124972175) (lf 1396146674501730326) (lf 1925227) (lf 12482723875)) (node (lf 50029859676187) (lf 1679561) (lf 3285391) (lf 16241279040)) (node (lf 417827) (lf 7584096329) (lf 3293511) (lf 983152)) (node (lf 7315365933) (lf 120960977617098) (lf 102264245534736) (lf 7315365933))) (node (node (lf 3422724115) (lf 66524279136281) (lf 1657386792527921200) (lf 113261375242286)) (node (lf 33537051025429) (lf 1646665) (lf 3359007) (lf 13825253454)) (node (lf 56628003266567) (lf 1744981) (lf 3318163) (lf 56628003266567)) (node (lf 96218677297294) (lf 14832853149) (lf 100065759117336) (lf 96218677297294)))) (node (node (node (lf 4765048839) (lf 63225878470707) (lf 1908965) (lf 113260167282716)) (node (lf 47832446984211) (lf 103366643826842) (lf 16443662549) (lf 126456051843126)) (node (lf 87421510402190) (lf 14698520779) (lf 3506479) (lf 128657491050586)) (node (lf 12416524455) (lf 1540279456911376406) (lf 3244397) (lf 12416524455))) (node (node (lf 1171471) (lf 7852171285) (lf 127008761233574) (lf 113260301500446)) (node (lf 84628054252200188107210772) (lf 12685058205) (lf 2007229) (lf 133053390143546)) (node (lf 53328528744465) (lf 113813011087502) (lf 3473729) (lf 16241279077)) (node (lf 12550774955) (lf 66526963769369) (lf 3449251) (lf 12550774955))) (node (node (lf 13892968591) (lf 101167352135846) (lf 129207851638955) (lf 14362001443)) (node (lf 10404369013426366930962) (lf 1630279) (lf 3449251) (lf 14630469699)) (node (lf 434221) (lf 1728595) (lf 3457359) (lf 434221)) (node (lf 15906250925) (lf 1810525) (lf 117657408552976) (lf 15906250925))) (node (node (lf 3422773267) (lf 66524816023577) (lf 7852679219) (lf 11677769774)) (node (lf 121508719730837) (lf 860233) (lf 3522847) (lf 13825343566)) (node (lf 100617059377319) (lf 7852466261) (lf 3490145) (lf 100617059377319)) (node (lf 35737416622121) (lf 6510321753) (lf 113259898847256) (lf 35737416622121)))) (node (node (node (lf 1171597) (lf 133603213615283) (lf 57731273252903) (lf 15369207836)) (node (lf 47832446984199) (lf 1548349) (lf 1693419988130267192) (lf 12214796342)) (node (lf 53328528793629) (lf 15772377291) (lf 3309875) (lf 827488)) (node (lf 11879653513) (lf 118761685926086) (lf 3457393) (lf 11879653513))) (node (node (lf 43432789794823) (lf 16443154611) (lf 66527500755017) (lf 10604027934)) (node (lf 119309428072601) (lf 1441187618913452064) (lf 16443613373) (lf 14362001472)) (node (lf 88521357631633) (lf 6510207053) (lf 3178821) (lf 128658296356966)) (node (lf 129205167055019) (lf 1794139) (lf 3342715) (lf 129205167055019))) (node (node (lf 6493974569610265067656) (lf 100617260679318) (lf 129207784521898) (lf 15704342563)) (node (lf 12550643867) (lf 98531217785703672605851654) (lf 3383707) (lf 15435874371)) (node (lf 1876137) (lf 102158438020455122562727954) (lf 3342675) (lf 1876137)) (node (lf 1360113478899417126) (lf 51133398229021) (lf 128652524994576) (lf 1360113478899417126))) (node (node (lf 29139004497941) (lf 101716906541208) (lf 134706483716275) (lf 11677859886)) (node (lf 8117414157133615939724) (lf 15638012103) (lf 3260709) (lf 14362083414)) (node (lf 100067236446375) (lf 14564368595) (lf 3228003) (lf 100067236446375)) (node (lf 62125695688721) (lf 63229100089443) (lf 10201374744) (lf 62125695688721))))) (node (node (node (node (lf 1161964990027153414) (lf 62126769446929) (lf 133056343867619) (lf 133051108442136)) (node (lf 1237015) (lf 3959840811) (lf 134156727763122) (lf 12214362166)) (node (lf 1288047087694561294) (lf 1663051) (lf 3326247) (lf 14362214486)) (node (lf 3288670247) (lf 16443449557) (lf 3424615) (lf 3288670247))) (node (node (lf 1400975) (lf 3825639475) (lf 128108608643271) (lf 10469965852)) (node (lf 118209782210711) (lf 35738221912093) (lf 942139) (lf 119859250413626)) (node (lf 53330676293663) (lf 630797) (lf 3506487) (lf 16241279072)) (node (lf 1400875) (lf 66526426882133) (lf 3178869) (lf 1400875))) (node (node (lf 11745239183) (lf 1499191) (lf 108807751488355205353373736) (lf 133051511095326)) (node (lf 1269787) (lf 680003) (lf 3187075) (lf 15435874368)) (node (lf 88521156264080) (lf 6510206993) (lf 3342661) (lf 133056611369066)) (node (lf 4094009387) (lf 121510733439179) (lf 86871082516496) (lf 4094009387))) (node (node (lf 792721505079361672) (lf 35737953558553) (lf 15906480301) (lf 102266258800686)) (node (lf 120409073901723) (lf 117661570236615) (lf 3522841) (lf 117661569302606)) (node (lf 1368103) (lf 119861130461395) (lf 3539287) (lf 1368103)) (node (lf 96768768688294) (lf 121510733455517) (lf 86871619387416) (lf 96768768688294)))) (node (node (node (lf 4764852231) (lf 97318323159184) (lf 860261) (lf 100066027552796)) (node (lf 47832447000599) (lf 103916399648923) (lf 66528306159669) (lf 12214599734)) (node (lf 87971601793174) (lf 129206509478091) (lf 3359023) (lf 14630559834)) (node (lf 7046832169) (lf 48934106587207) (lf 3211625) (lf 7046832169))) (node (node (lf 1663147) (lf 7852204085) (lf 127558852821158) (lf 102265185058846)) (node (lf 117659959279767) (lf 103916399599773) (lf 1702423338423107642) (lf 126456320278586)) (node (lf 53328528777233) (lf 1695823) (lf 3375425) (lf 15705350250)) (node (lf 102816082665643) (lf 66526426882073) (lf 3252619) (lf 102816082665643))) (node (node (lf 113811198713999) (lf 1396146124410372118) (lf 7315742819) (lf 524323)) (node (lf 32437673615379) (lf 1745097) (lf 3293443) (lf 983104)) (node (lf 811043) (lf 7584096273) (lf 3342663) (lf 16241328242)) (node (lf 12684992683) (lf 120960977617050) (lf 9664200720) (lf 12684992683))) (node (node (lf 1812127763) (lf 35737953542169) (lf 1990771) (lf 117659421818926)) (node (lf 51131384569877) (lf 598087) (lf 3440927) (lf 15369617486)) (node (lf 88858040197222780681601030) (lf 5973385299) (lf 3375457) (lf 88858040197222780681601030)) (node (lf 1450033) (lf 14832803997) (lf 102264782405656) (lf 1450033)))) (node (node (node (lf 92919001391241) (lf 92487031319405306755432466) (lf 1941733) (lf 117658213859356)) (node (lf 30238650327047) (lf 103366643761306) (lf 16443662517) (lf 128655075131446)) (node (lf 1318945) (lf 129207314800843) (lf 3522863) (lf 14630649946)) (node (lf 11342766217) (lf 1540278906820018198) (lf 3285391) (lf 11342766217))) (node (node (lf 25840603766799) (lf 12416622771) (lf 1908841) (lf 117658348077086)) (node (lf 84628054252200188107210760) (lf 12684992669) (lf 1941725) (lf 12483231802)) (node (lf 53330676293657) (lf 13893189774) (lf 3506497) (lf 16242221170)) (node (lf 129205167038635) (lf 119311441764505) (lf 3539321) (lf 129205167038635))) (node (node (lf 113811198828687) (lf 101167352135830) (lf 129758144512202) (lf 14630469667)) (node (lf 10671595675) (lf 56630687899719) (lf 3482023) (lf 786499)) (node (lf 10773348927599370633250) (lf 50033618231379) (lf 3211601) (lf 10773348927599370633250)) (node (lf 15906218125) (lf 53332555817045) (lf 119856431841296) (lf 15906218125))) (node (node (lf 5570256915) (lf 101717107974297) (lf 63228563054643) (lf 15369355310)) (node (lf 6936696433977169445004) (lf 7047159881) (lf 3178789) (lf 133054732320846)) (node (lf 127005338443943) (lf 5973385237) (lf 3514795) (lf 127005338443943)) (node (lf 62125695688745) (lf 6510288929) (lf 117657945423896) (lf 62125695688745)))) (node (node (node (lf 1269901) (lf 133603213631667) (lf 1612345848116297798) (lf 126454307012636)) (node (lf 84023517546404981246148614) (lf 35738222026805) (lf 1693419988130136120) (lf 12482773050)) (node (lf 35736342749209) (lf 1679437) (lf 3326259) (lf 1876064)) (node (lf 15637815465) (lf 118761685926038) (lf 3482023) (lf 15637815465))) (node (node (lf 43433863536647) (lf 12685090997) (lf 66528037642313) (lf 15369224222)) (node (lf 7969714099905612644488) (lf 1441187618913386528) (lf 16443482301) (lf 14630469696)) (node (lf 88521357598865) (lf 7583948877) (lf 3195205) (lf 15435956326)) (node (lf 15772016811) (lf 6241869907) (lf 3416479) (lf 15772016811))) (node (node (lf 720655664502898824) (lf 1515577) (lf 1941613) (lf 917539)) (node (lf 14698127515) (lf 118211393167559) (lf 3211535) (lf 15704342595)) (node (lf 1482925) (lf 120410953392339) (lf 3359063) (lf 1482925)) (node (lf 1360113478899417102) (lf 53332555767837) (lf 9664593936) (lf 1360113478899417102))) (node (node (lf 46731190542357) (lf 1531963) (lf 134706483585203) (lf 133052584837166)) (node (lf 8117414155484147122316) (lf 13490512009) (lf 3309861) (lf 14362124374)) (node (lf 126455515512999) (lf 14832804051) (lf 3260771) (lf 126455515512999)) (node (lf 35737416605713) (lf 106993846205060452603936802) (lf 15369175064) (lf 35737416605713))))) (node (node (node (node (lf 1006706695) (lf 97318524526737) (lf 133056612303075) (lf 10201530392)) (node (lf 17044108140563) (lf 3959840795) (lf 133605831098546) (lf 113261912113206)) (node (lf 1288046537603203086) (lf 50033081294923) (lf 3162411) (lf 133055269191766)) (node (lf 3825541159) (lf 16443482325) (lf 3457383) (lf 3825541159))) (node (node (lf 1663119) (lf 4094074931) (lf 128108608643239) (lf 10603487262)) (node (lf 100066162573463) (lf 11658617006051033448476) (lf 876635) (lf 12483035194)) (node (lf 35736342732825) (lf 14832738507) (lf 3522871) (lf 983136)) (node (lf 32438747504683) (lf 66526963769431) (lf 3277173) (lf 32438747504683))) (node (node (lf 13892722831) (lf 1396146674501828646) (lf 128108608430249) (lf 10604183582)) (node (lf 17044376608787) (lf 811075) (lf 3195139) (lf 15704342592)) (node (lf 319523) (lf 7583948817) (lf 3162439) (lf 15704457322)) (node (lf 7315234859) (lf 121510733439131) (lf 95667175669776) (lf 7315234859))) (node (node (lf 1543675923) (lf 66524816023607) (lf 1067481769849749676) (lf 11677466670)) (node (lf 14698373275) (lf 126457663258823) (lf 3244315) (lf 119860592590926)) (node (lf 30239724216359) (lf 133055269994707) (lf 3539291) (lf 30239724216359)) (node (lf 96768768688270) (lf 14832853197) (lf 10200834072) (lf 96768768688270)))) (node (node (node (lf 2617434119) (lf 1466419) (lf 958565) (lf 102265050841116)) (node (lf 30238650327059) (lf 103916399583387) (lf 66528305913909) (lf 12214640694)) (node (lf 87971601793166) (lf 13893214411) (lf 3440943) (lf 15369715802)) (node (lf 7046897705) (lf 1540279456911474758) (lf 3228009) (lf 7046897705))) (node (node (lf 10537279629) (lf 4094074901) (lf 1044962122311188646) (lf 10603724830)) (node (lf 1253401) (lf 12685107373) (lf 2007277) (lf 128655343566906)) (node (lf 53330676293661) (lf 1504245711217672206) (lf 3408193) (lf 917605)) (node (lf 11745468587) (lf 66526963769429) (lf 3375481) (lf 11745468587))) (node (node (lf 11745353871) (lf 101717107859607) (lf 7315742763) (lf 548899)) (node (lf 50029859659795) (lf 1745101) (lf 3326211) (lf 13825065027)) (node (lf 434211) (lf 12396644405983100600336) (lf 3342667) (lf 434211)) (node (lf 15906218155) (lf 120960977551514) (lf 9664225296) (lf 15906218155))) (node (node (lf 3422740499) (lf 66524816023605) (lf 7852679267) (lf 119858445107246)) (node (lf 85837127663781805736280084) (lf 7047028807) (lf 3473695) (lf 126457662455886)) (node (lf 88859811084653856798556166) (lf 6241820755) (lf 3440993) (lf 88859811084653856798556166)) (node (lf 35737416622125) (lf 14832738461) (lf 10201071640) (lf 35737416622125)))) (node (node (node (lf 110511187435657) (lf 102816619602099) (lf 2007269) (lf 119857237147676)) (node (lf 47830836371463) (lf 846779546229620890) (lf 1103514964915290292) (lf 12214730806)) (node (lf 18144022470673) (lf 14698537163) (lf 3162419) (lf 133055537627226)) (node (lf 15637749927) (lf 119311441748167) (lf 3375473) (lf 15637749927))) (node (node (lf 43432789811215) (lf 12685058227) (lf 66528037642343) (lf 119857371365406)) (node (lf 119307280507029) (lf 35738222010417) (lf 1941693) (lf 548928)) (node (lf 53330676293649) (lf 13893157006) (lf 3522881) (lf 983141)) (node (lf 15772000427) (lf 119311441666201) (lf 3187075) (lf 15772000427))) (node (node (lf 1187857) (lf 828762948696850582) (lf 129758144512170) (lf 786467)) (node (lf 102815008792731) (lf 56630687948871) (lf 3514795) (lf 827459)) (node (lf 1417385) (lf 63228026216531) (lf 3244369) (lf 1417385)) (node (lf 1433647) (lf 53332555817037) (lf 9664462864) (lf 1433647))) (node (node (lf 5570453523) (lf 101717107875993) (lf 13651113095330339110962) (lf 126455514972206)) (node (lf 8117288054694580748428) (lf 7047028745) (lf 3195173) (lf 13825409102)) (node (lf 127005875314855) (lf 7852499029) (lf 3539297) (lf 127005875314855)) (node (lf 35737416622097) (lf 1585320401323098144) (lf 119856968712216) (lf 35737416622097)))) (node (node (node (lf 1400973) (lf 102266796671155) (lf 1612345848116297766) (lf 128653330300956)) (node (lf 100615985504407) (lf 35738222026797) (lf 1693419987324829752) (lf 12482797626)) (node (lf 53328528793625) (lf 630859) (lf 3359031) (lf 15435874400)) (node (lf 12416524425) (lf 118761685827734) (lf 3506545) (lf 12416524425))) (node (node (lf 43433863667727) (lf 12416622741) (lf 66528037642281) (lf 126454441230366)) (node (lf 7969822186296669536392) (lf 1441187618644951072) (lf 15906611389) (lf 786496)) (node (lf 88521223381137) (lf 6510207049) (lf 3227973) (lf 133056342933606)) (node (lf 15772115115) (lf 6241869851) (lf 3383707) (lf 15772115115))) (node (node (lf 792713258540826760) (lf 35737953558581) (lf 13429720636300764741676) (lf 16241279011)) (node (lf 120409073885339) (lf 127007486189767) (lf 3211543) (lf 917571)) (node (lf 1876141) (lf 133605092925651) (lf 3424599) (lf 1876141)) (node (lf 1360113478899384334) (lf 53332555702301) (lf 133050571571216) (lf 1360113478899384334))) (node (node (lf 99516339658901) (lf 4094124083) (lf 133605898215603) (lf 11677925422)) (node (lf 1302559) (lf 15638143177) (lf 3326245) (lf 15369683030)) (node (lf 126456052383911) (lf 16443416787) (lf 3309923) (lf 126456052383911)) (node (lf 62126769446957) (lf 106994141370980030466244642) (lf 126454038577176) (lf 62126769446957))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x199a3a7c3630735 0x17323a8c1fb040a 0x1d463a885c703f2 0x1c9c3a9c3430ded) (w 0x10723abc74b0eab 0x107a3acc2c1058e 0x160a3adc147029a 0x108c296875d8b7e)) (q (w 0x13ae2df84ea8ebf 0x1d8e08087618a5a 0xcd23b2c5b30a1d 0x1da622c8767804a) (w 0x124c16e82d1061a 0x1c9a3b5c4af082e 0x14b23b6c71f086e 0xecc301476f8b7e))) (q (q (w 0xcd23b8c74b0e46 0x136429b4773809a 0x13b23bac2bf0a6f 0x14d23bbc5850b66) (w 0x1de627882bf09ae 0x16c23bdc0c50525 0x1dfe298877d8b66 0x16cc2cc47818936)) (q (w 0xc6422a47838b62 0x1dac1cd84790f0b 0x1a9a3b5c4af0746 0x1004215478781a2) (w 0x1e2e1db82d08f13 0x15ba3c6c5bf0a19 0x1e462d8878f8b66 0x15b23c9c4370931)))) (q (q (q (w 0x12ac35a479589d6 0x12ac31647978e32 0x16ba3cdc6370f33 0xc64198479d8b7e) (w 0x1e8601983348f3f 0x16ba3d1c5bf0ad9 0x1e4c20e87a58eba 0xd342ec47a7886e)) (q (w 0xd342e247a98e7a 0x1e5a3d6c6430f57 0x15ac27e47af8f4e 0x1ec616481550a86) (w 0x1ece38a84ab0d61 0x1ab23d7c4890f5e 0x1ebc3dac7110956 0x11541fc82e305a6))) (q (q (w 0xc3425883cb095e 0x1ebe20b82dd05a2 0x1ede24e877f057d 0x1eba3dcc4d50b0d) (w 0xb441868459037e 0x11e4257841705ba 0xb74168830d08aa 0x12bc20b876b0f3e)) (q (w 0x12ac351476b8926 0x1dbe3b7850c8f3f 0x1e123cec79d0a3d 0x3443514785895e) (w 0x116427681bf0202 0x1614092831909a6 0x21404f841f0c6a 0x17d4129825502ca))))) (q (q (q (q (w 0x1e4c24d83b304ba 0x9419c47af886e 0xa443cf445388a6 0x160c20e82d308a6) (w 0xfe43d785af09b6 0xc541e54453886e 0x1a8c0dd82908f3f 0x107c0b484ab0cda)) (q (w 0x126c2d784db0b06 0x114c34447af84ce 0x10dc3cf86f90f5e 0x100423c847b0e02) (w 0x1bec382878507f2 0x12c4244876b0e12 0xcc2229c4af0966 0x97412a447b85a6))) (q (q (w 0x1e1617183308ed7 0xa4a3cfc1970891 0x1abc3d7c2910052 0x1eee22984b30956) (w 0xe7430080a30d29 0x126c1d183b304ce 0xfda3dec4370f26 0xebc1ea8641024a)) (q (w 0xcd42ed82c90096 0x131429d834d0696 0x15bc20e83ff0af2 0x16c426d84d30b06) (w 0xb4418e87bd0b5e 0x11f419882d305ba 0x124c23684890f76 0x1c8439586dd0cb6)))) (q (q (q (w 0x1e1439d8747086e 0x114c3a184170e06 0x1c4c1b183ca8b63 0x114c38184b10b62) (w 0x1eee01383368b63 0xb74187c30f05a1 0x1c0c24984170f76 0x165a229c5b108a6)) (q (w 0x11c2ed45b18b7e 0x1c843a18335069a 0x1cec16f830e8f7b 0x105c2d78793061f) (w 0x1e9c18747bf8912 0x14ec262857907fe 0x105c1a583490592 0x1b7432d846d0912))) (q (q (w 0xe3c1aa82d30e56 0x124c3df84db0aba 0x1c843a383a70e86 0x1c4c16987bd08a6) (w 0x1ef43dd87bd062e 0x114e0118334861f 0x1ef618b87a7879e 0xcd23b4c3190ed1)) (q (w 0x136427947bf861a 0x13e42d685928f83 0x6ec0f5445f88be 0x1f0e0b481da8b27) (w 0x11523e2c21d04a9 0x12bc18a83cb08f2 0x87414847c78962 0x12bc3b4830e8f93)))))) (q (q (q (q (q (w 0x1f2e0fc82be861f 0x1f36288859d09dd 0xcda3e7c2a10c41 0x1f4e01987d185a6) (w 0x1c2a3eac4ab0e29 0x12ac34e47d78956 0x1f6e1a685cc8fb3 0xc6422c81bf0fb1)) (q (w 0xc3c36387c70d7a 0x12a4352430f895e 0x68412947c7894e 0x175a218c1770862) (w 0x145a3ecc1250242 0x29408945178b6e 0x1f7e13382468fbb 0x7d60fa843f08d5))) (q (q (w 0x11aa2c1c5b10b05 0x1f3408145b18f06 0x40c14d877a8f07 0x135429684ef0576) (w 0x1436286851109b6 0x10b23f0c5ad0a7d 0x1d8408247e382f2 0xa4a3f3c2bd0fcb)) (q (w 0x28408647e98562 0x1a223f5c6290cda 0x1fb6086809f0142 0x14d42b9c5750ae5) (w 0x154e2ce85528fdf 0x1a92269c4d30a41 0x1ae22cec0db01ba 0xc2c1e747f1862e)))) (q (q (q (w 0xed43c547f387ce 0x144626a85108f17 0x147a3fac53303be 0x1dfc24e47f78b7e) (w 0x1fee3fb852c8ff3 0x92c3fec4d70a49 0x16cc2af47ff89e2 0xe4c401c4ed1003)) (q (w 0x201e2df855c900b 0x932404c4d309d9 0x1452405c4f10ffa 0x99c38444d989b2) (w 0x96a28ac6bb0d12 0xf9c168480d82f2 0x1a241d3869a901f 0x201c2b648118d1a))) (q (q (w 0x135e26b84f09027 0x1a3435f82670e4d 0x854265851889e3 0x1bfc0b144cb89f6) (w 0x205e29d82c8902b 0x13460aa84d109fd 0x120a27fc04f021d 0x206e2088819882e)) (q (w 0x20761e883990671 0x19c240fc7ef0579 0x6ec0f248218372 0x209602781129047) (w 0x6ec22c482781c2 0x20ae02a81129053 0x115a22fc45f02a9 0x1fd415e482d8802))))) (q (q (q (q (w 0x15462df8550905f 0xcda418c2e3066d 0x154c277483385ba 0x20de3dc8560906b) (w 0x20a290c7650a41 0x3ce120838901e6 0x90619b80270661 0x1c4a1c4c8050209)) (q (w 0x1d963e386af0956 0x187241cc17903d5 0x7aa41dc6ad0542 0x10dc210483d8372) (w 0x21063bc8104907f 0x120211cc2390105 0x79a421c411082e 0x211e02988458372))) (q (q (w 0x21260ef87cd0209 0x101a425c4d50b35 0x19fa426c02b08b2 0xafa427c66d074e) (w 0x9402d485183ee 0x16fc2d1405b803e 0x28409c810c8b47 0x55c0ae827890a7)) (q (w 0x1a2c0b4871084f3 0x215e1ae82d090ab 0x69442cc20f0521 0x21762d7849e90b7) (w 0x217e11a823d0525 0x13d4430c5b70985 0x172a431c155000a 0x2196350862d0096)))) (q (q (q (w 0x1b1a433c52d0579 0xaf2434c74704ce 0x12435c1dd0ede 0xcd2261c4c50986) (w 0x147c12444c5862e 0x1e7424f44db89b6 0xa6c15d479d8496 0x994133860690db)) (q (w 0x198c133866690df 0x21c607283cc8cc7 0x1152439c26b0939 0x5a42114875862a) (w 0x1016208840490ef 0x116a43cc4d50a45 0xce243dc0290056 0xc5419a487d862a))) (q (q (w 0x94013845a90ff 0x220e1a686f29103 0x14ca442c437093d 0xafc26ac59b09aa) (w 0x221e133862e8b37 0xf2c1f1c3e3101d 0x22263fd8248901f 0x7440f3488b8576)) (q (w 0x6440f3488d839a 0x161e43c8586911f 0x156243cc1e70ce1 0x21b414945598b6e) (w 0x19ec0fb85dc9123 0x22560eb81f91127 0x165a449c7511125 0x9ac3664897900e))))))) (q (q (q (q (q (q (w 0x226e16e839e9133 0x161244ec36307a1 0x64c12a45858b66 0xb8c19c489f82fa) (w 0x228e1c182d09143 0x76a452c2f90739 0xeb424e45218a42 0x22a619a86b8914f)) (q (w 0x92a455c7f70b2d 0x126a456c4210b0e 0x6f40f548af8912 0x22ce44f825a9163) (w 0xb2400288610a75 0x22d6021810e90c3 0x96a45bc3f90905 0x87414c48b9843a))) (q (q (w 0x100e20884029177 0xe7240fc81f07ed 0xc441e748bd86c6 0xe1c24043e787ce) (w 0x230618a8330917f 0xafa452c8a50741 0x231612488c38ff6 0x552463c0350b91)) (q (w 0x8a423984cb8996 0x1d241b187149193 0xe42465c4a50956 0xfda466c1011006) (w 0xf32467c1010f2a 0x121a468c3d1064e 0xac1e548d3843a 0x202408248d5879a)))) (q (q (q (w 0x11f424b48d78492 0x1fe415d447d8476 0x1fe60728292892f 0xd3c16487e10aad) (w 0xd641aa8860869f 0x5d40d7816286ab 0x155e17183a0835f 0x7aa187c30f0909)) (q (w 0xac22947e1911e 0x223e230845488a7 0x4f408848d9861a 0x171a46ec04b11b7) (w 0xc2c19a48df869a 0x238610e84828617 0x18a402580d7021d 0x2372471c115024a))) (q (q (w 0x4f408448dd8142 0x1ff42b141098086 0x239640482488ffb 0x157e2af878f07ed) (w 0x157408083c10721 0x15b429c85bf09e6 0x200c08243c18aee 0xd0c33d44f38722)) (q (w 0x26440281008abb 0x18a406a860a8b7f 0x107421b867a8c53 0x20160df88ba8f1f) (w 0x1992473c19102f9 0x151416448e98956 0x23ae24984808a8b 0x17a2476c4530531))))) (q (q (q (q (w 0x1e8c28f48ef8146 0x1e8e02881128a3f 0x158a2aec55d0ce1 0x14e429345638aea) (w 0x23c6173839a8a4f 0x402479c46105a1 0x16dc29d48f58132 0x16a229dc2c90af2)) (q (w 0xb2424885430ad6 0x23e621b841c91ef 0x23ee2b788010721 0x10ca29fc53f0591) (w 0xa4a3cfc42b0f3e 0x150c16442438486 0x4bc31487ea8a87 0x18a61c58115024a))) (q (q (w 0xf42305c8e30c15 0x26412447eb81ce 0x115c016845491c7 0x1e3e3c7867691fb) (w 0x199c331827311dd 0x127c3bf82ba91df 0x2406171839a91ff 0x119a481c265057d)) (q (w 0x104c2244467882a 0x11f620b847c8893 0x1242220c40d0881 0xb0c1844491881e) (w 0x6ae0a481aa8613 0x1112221c40d0885 0x52c10a4445881a 0x5b60a3816c842b)))) (q (q (q (w 0x5c21adc2c506b5 0x51c0b74171828e 0xb6e16082da82df 0xff216cc2c105b1) (w 0x5341ff43fd829a 0x22c602788b087ff 0xd52464c40f1191 0x13340024355858a)) (q (w 0x133e2678004899b 0x12263c4c70009 0x13d40aa40058992 0x13d627b81548993) (w 0x55227bc4f902a9 0x13f40aa44f989f6 0x13ee29e82c882ab 0x12b2164c5410591))) (q (q (w 0x16f427444ad8b76 0x13862d984e089d3 0x1392271c57509c5 0x16dc2bc44e58a72) (w 0x14e62db854689fb 0x131a283c5b70a0d 0x16e427a44c78b72 0x13ee2dc84fa89eb)) (q (w 0x163a29ec5ad0af5 0x16b400245418b5a 0x13de2d684f6800b 0x15f229fc5ad0a7d) (w 0x165427c45478b2a 0xb262ca82c889f3 0x13322a5c56b0a95 0x15ac2a144cd8ad6)))))) (q (q (q (q (q (w 0x141629585048a87 0x133a28ec52b0a39 0xb1c1fe44cf8a56 0xffe16383fe87fb) (w 0xffa1fec40b07f9 0x104420343ff8816 0x11f61bf847c880f 0x2132295c14b1191)) (q (w 0xe942a1456b8052 0x129c33745758756 0x15ee15082ba8af3 0x96228dc4cd0a35) (w 0xc4c1e7457d82ca 0x165606588f48b1f 0x121a2d6c37d117d 0x40a1bfc48306fe))) (q (q (w 0xa4a2d9c32f106a 0x129c33c45b781ae 0x16ee26785808b73 0x16f615f877f093d) (w 0x22da426c3530909 0xd4c1c848b7841e 0x13d42c68440917f 0x241606283cc9193)) (q (w 0xe3a483c12f103d 0x59421648139026 0x11060c784409213 0xfb61f683ef05a1) (w 0x17a21f7c1350575 0xda41cd45e98c52 0x199c09a85e88c53 0x242e20084548bd3)))) (q (q (q (w 0x8b624f822d0921 0x2436249835f0901 0x120a116c22d0931 0x1c41ad490f892a) (w 0xf3a038c38f0726 0x244e06e89118636 0x110624c84410939 0xf8629f856907c1)) (q (w 0x164229fc36311a9 0x1fbc1fb456989a2 0x37444e45918576 0x245e0738910922b) (w 0x10b248cc239017d 0xa4a48dc43305f6 0xfda48ec485097a 0x37c14948fb91f6))) (q (q (w 0x241e1508906923f 0x882490c40111f9 0x248e14c8295046e 0x6fc492c0db0529) (w 0xb341708628924f 0x24a610e87ae8c53 0x94a495c36711a9 0xf94168492d843a)) (q (w 0x5ec21643e587d2 0x96411a822287d3 0x12fc14a492f84b6 0x241648288f49263) (w 0x5ba447c311111d 0x88414849338a02 0x24de21a842a926b 0xe8249cc0150181))))) (q (q (q (q (w 0x874149493b810a 0x14ee29d83fe927b 0xffc49fc4fd0991 0x250e171842a9283) (w 0xb6a1f2c3e5079d 0x461c8838f0022 0x1d9e18c876708b5 0x1e124a2c2df0661)) (q (w 0xc543d34947862a 0xcc416f83e30f4f 0x19d4251866f062a 0x25262ae866b0cfa) (w 0xc5422a84b50f4d 0x1014251866f0f4f 0x19f42ae866b1292 0x1e463c883f69293))) (q (q (w 0x15224a5c3170661 0x128433c494d89f6 0xfc24a4c67d1292 0x80c268494f859a) (w 0x264082495183fe 0x2556169841c92a7 0x228a4abc033066d 0x10043b34959864e)) (q (w 0x17a62f483f692b7 0x16e42ae895b0cd5 0xcdc02388de8b73 0x256e02384c491bf) (w 0x19bc4aec34d0b8e 0x19c42ae866b0b72 0x1f124afc9490cf6 0x199412e866311de)))) (q (q (q (w 0x15bc3be84ab093e 0x19ec33b84370bd2 0x1e3c18a847a8bd3 0x122424083f90806) (w 0x15bc3ae877d0f26 0x11ee33b867b0ada 0x14fe16e83e30a7d 0x17a433786751296)) (q (w 0x22fa2f4c55d0cd6 0x87412a830f010a 0x127c332825d0cc6 0x201c3be84a70956) (w 0x1574335856d0ade 0x199c097860a861f 0xd342e388e90c17 0x1574335830f07ee))) (q (q (w 0x19b433d8677086e 0xb4c46f430f8bd2 0x11ec4038353071e 0x19ec2ae866b0ada) (w 0xc54254867888f7 0x11c30583350cca 0x11ec1fb834d0b8e 0x19b433d855d0cd6)) (q (w 0x257c187866f0bd2 0xc3e4a486710cfe 0xcd223dc0e71009 0x182e02385e98632) (w 0x1574335834d0b8e 0x19d429f874e8cc7 0x213c33186790af2 0x19ac33d830f0746)))))))) (q (q (q (q (q (q (q (w 0xc3e4a486710aba 0xee229fc7750aed 0x43a167c2cb059e 0x122424243b988a6) (w 0x198e2a185a88af3 0x199621582ff0f3d 0x14b424f8469057d 0x16e44a446678efa)) (q (w 0xffc4aa45b98cde 0x1d7402384a7066e 0x13f42d4822d0b5e 0xd2c2e388170a86) (w 0x19ac3348673069a 0xf5c4a4846d0aba 0x19c4187866f07aa 0x19ec2dc8677086e))) (q (q (w 0xc3c33883f30cfe 0x19c44ae867a861f 0xc3e2ae866b061e 0x1d3a1abc3570721) (w 0x22446b43f385ba 0x15761a4854489fb 0xffa234c469093d 0x1a2a2dcc46f089a)) (q (w 0x1a5a2e3c6810956 0x19be343866b8686 0x1a5a339c4b90529 0x1a3233ac68d069a) (w 0x19ba33bc6970686 0x1a3433a85c90096 0x19e6139869a8ceb 0x116a33fc1bb0531)))) (q (q (q (w 0x221434947758802 0x1f160df82988f1f 0x1a54427c4a70d15 0xcd418b884e917f) (w 0x17a434a484f8cea 0x1a343378675109e 0x213e02983348ceb 0x16461d982730b21)) (q (w 0x133a46fc76f03b9 0x33c26640cd819a 0x23be1ec890691d3 0x9b614e826d0575) (w 0x25260f781f302a9 0xa624a5c0e507a1 0x257614a8955846e 0xa524afc69102c5))) (q (q (w 0xdec240496181be 0x101422d437b870a 0xdee200837a870b 0x7aa4b1c0530671) (w 0xe224b2c7e102fe 0x5d421643898116 0x25a61e983f692cf 0x8b242ec80710b9)) (q (w 0x10dc2de422d8cc6 0x1e9421045bd83f2 0x5d40f24421893e 0x1e9606581028cc7) (w 0x25ae3f982df05a1 0x25b611485a90921 0xf324b7c12d0c11 0x160c20f497187c6))))) (q (q (q (q (w 0x25d6258848492e7 0x10cc21a81650f39 0xf2419849778856 0x7ac12882988793) (w 0x120411d821e92f3 0xbe4173497b890e 0x175a4bec3a1073a 0xd8c243497f868e)) (q (w 0x120411d84869303 0x714431498386c6 0x260c10f8486930b 0x6e4491498386c6) (w 0x10cc0cb817a930f 0xb8c21949898856 0x2636071810e9317 0x26224c7c2e105a1))) (q (q (w 0x88c12a499185c6 0x24bc0be81590326 0x264e0fd85ca8447 0xb624cac5070991) (w 0x20724a6c2c1129a 0x84c123481d862e 0x104c4a187288427 0x7e448149438822)) (q (w 0xe5e1cb83369207 0x91a3b7c76f03b5 0xf3a4cbc52d0fee 0x19ce01380250ce6) (w 0x21aa4ccc2e1073d 0xfac1e7499b8536 0xdf41e7499d81b2 0xc5c4cfc7eb06ce)))) (q (q (q (w 0xd9e1be83669343 0x25c24d1c1690e3d 0x44a4d2c2d106c2 0xbe417449a78066) (w 0x26a6244849685d3 0x26ae22b832908b5 0x1afc4d6c3430d71 0x26c61a285dc935f)) (q (w 0x1b224d9c3430d7d 0x268c34649b58686 0x26de04c83909347 0x17324d7c9af0d91) (w 0x26e635f862f0246 0x18cc4ddc3430c71 0x26fe1a186ec937b 0x270638283430df5))) (q (q (w 0x1cf24e1c6770d0d 0x32431049c58686 0x190a4e3c6b10c86 0x1f644dc49bd937a) (w 0x235a4e4c11500ca 0xd0c31949cb8132 0x1b924e7c643139b 0x1cd40b149d18686)) (q (w 0x2756355816293a7 0x190a4ebc0e50531 0x8c0f349d99376 0x2776070829493b7) (w 0xa524efc3430d41 0xdf41b449e193b6 0x18f40b149e3878e 0x279e1a686be93cb)))))) (q (q (q (q (q (w 0x1f6a4f4c6c302c5 0x1e4424e49eb827a 0x27b602a817c8f23 0x17324f7c91b05c9) (w 0x100421949e793ce 0x1b1416b86ba93e3 0x27d6200842c93e7 0x7924fbc23d0521)) (q (w 0x24d24fcc1990326 0xdf41b249fb855e 0x27fe231845693fb 0x223414a41b18362) (w 0x8d44fb4a01835a 0x6640c981e2846b 0x220e1a2888283c7 0x172a4fbc0e10d4d))) (q (q (w 0x1c52501c6b1069a 0x281e3738a058686 0x282638c83b30bed 0x1772505c9ad0d91) (w 0x39414a4a0d8686 0x28461a185f2941f 0x1d24509c34d0bbd 0x43c0128294942b)) (q (w 0x88414c4a1781c2 0x286e16b86869433 0x22721abc55f06ad 0xd342e0455f804e) (w 0x287e1558290943b 0x18e2510c4350859 0x6ec22d47ab8f56 0x1ba44bf87229447)))) (q (q (q (w 0x220c50685d092ff 0x18a4bfc97f1107 0xf1c4fe4a0d832a 0x2896053839c93fb) (w 0x11aa513c9970571 0x28ae0fc8a29886e 0x18da4b0c2b112c1 0x1e22516c6450946)) (q (w 0x242a517c2ff05f2 0x1e62518c30d08c2 0x18dc18c845b037e 0x7a23ccc40106c2) (w 0x28ce0ba842d033a 0x28c4168879911d5 0x1e66200863d05be 0x87a475c31b06c9))) (q (q (w 0x27940bb802b052a 0x121c11d84630976 0xb8448d88eb0902 0x10040168457059a) (w 0xb4448682e48477 0x18f401689ab0476 0x243211dc7990802 0x242c31e88f30802)) (q (w 0x23ae3cc82e50476 0x17c2e283470c85 0x28c610c890e91e7 0x23cc0c889e507d2) (w 0x18cc44081bd003e 0x8ec22d890b039e 0x246c3cc82fd05f6 0x279200fc40111d6))))) (q (q (q (q (w 0x6f40db89891462 0x1e242008433032e 0x75c4c441b7803e 0xc6c2558636839f) (w 0x1254241821b0c5a 0x10cc0cb846313ca 0x115c22d801f0f12 0x17b200fc401036e)) (q (w 0x17aa0dbc6b5075a 0x17e211dc69b075a 0x1c9a24ac3a7075a 0x125624a86070752) (w 0x1c2437d83b30be9 0xea43724607892a 0xbec47847998be6 0x940f248eb8736))) (q (q (w 0x27961a1864291e7 0x7a251ac3a70d99 0x7c32248f391e6 0x6740cb81e8803f) (w 0x28de07087dc832f 0x18e251cc1b90529 0x1f663ec85c5026e 0x26e251dc03f0d0d)) (q (w 0x11cc4b647d98fb2 0x15ae208856a92db 0x16424dcc0ff1391 0xc543b94591826a) (w 0x272601683348ee7 0x112251ec1290c21 0x178251fc42d1236 0xd0c38f4347868e)))) (q (q (q (w 0xf8c2c74a418dde 0x11fc202458f934a 0x290e04f810c934b 0xd52221c5690885) (w 0x10dc3a3435585aa 0x1ce40b145698e76 0x10ce4f78432948b 0x27be203847f07a1)) (q (w 0x58a523c0a304a9 0x85c0b14a498822 0x14a627c85289497 0x126a11dc23b0d11) (w 0x6ec4f04a4d886e 0x29461b18480949f 0xf3a529c0c7099d 0xc6c3f54a5581be))) (q (q (w 0x20e641c840494af 0x228a52cc2091495 0x228e1ce83a105f2 0x223219ec33d0a89) (w 0x223614882990046 0x28fa52dc8810b25 0x5e41294a5d833a 0x272601289c894bf)) (q (w 0x18ca530c1770865 0x2343ce4a6385ae 0x2922532c26b075a 0xa4a533c23513f2) (w 0x90c4704a698556 0xa4016889c8487 0x29b6396816294d7 0x1a1a537c6ed02c5))))))) (q (q (q (q (q (q (w 0x1c92538c6ef02d2 0x1aba539c4a107ee 0x17d253ac4a50942 0x22b253bc0990112) (w 0x22c34448ad82d2 0x17fa53bca770bd6 0x29ee0b48a798112 0x58a53ec71d02c5)) (q (w 0x5a43a04a7f8e52 0x228c1e64a818d36 0x2182451c36311a2 0x1d41b78a838642) (w 0xe441fb801305da 0x192c35183a70726 0x1d3a1b7c69f0d52 0x23aa17fc2fb05fe))) (q (q (w 0x16b43a78425062e 0x227417f82d112b2 0xbfe1b183cd11a2 0x92a212c03f065d) (w 0x12d41e545ad8132 0xd8c535831b08b2 0x1c2c252872511d7 0x256625487210956)) (q (w 0xf4425a802908b1 0x1c2c542c31b0796 0x2a1e25487210956 0x8c22c84b5079d) (w 0x18e2544c31b004a 0x45408c8085021a 0x14dc2b182bd072a 0x10740fc858b0b12)))) (q (q (q (w 0x6f41fc82a1061e 0xfac22c84550c32 0x1db435f84b5078e 0xc6c54383530e46) (w 0x2a242f486e905ae 0x12a439084ab0e16 0x16264ac86fb0832 0xaf451581ed10f1)) (q (w 0x162c3ae85370b2e 0x117408c82a1083a 0x116431c861907f2 0xa407180dd08b6) (w 0x1ba416b8589079e 0x1bec18d8a890bd2 0x1afc391876d12b2 0x12a4393870b0e42))) (q (q (w 0xa622c4c4190956 0x39c0df845b134a 0x148412348798fd6 0x694410816903f2) (w 0xa5434684f1041e 0x238435f87230906 0x128439284b10972 0xf3c43c87210806)) (q (w 0x1624353841901ce 0x7e42cd8a2a8a43 0x166c3f086708b37 0x13c453e86390232) (w 0x86c07080230c32 0xa4414a89270f92 0x116422e84b708c6 0x1c940df86bf0e46))))) (q (q (q (q (w 0x129c25187270e42 0x162435385210e16 0x28040c88a7c8a43 0xa5411b81e703d6) (w 0x5a451342378532 0x208635f868d09e2 0x101425088fd0e41 0x7e441049598e4a)) (q (w 0x1afc4ac821d0e46 0x83c11b8671096e 0xb414a82990536 0x1064290802b004e) (w 0x107a11bc5890d4e 0x1df42c2849b08de 0x107c24488b68a43 0x134c2c2849b0fbe))) (q (q (w 0x86c48745898efa 0x6d60da89fe8ce3 0xaf22c3c587083d 0xfc374482183f2) (w 0x256601f8848916f 0x26960fb80351081 0x1b2228ec51d0b55 0x82a3a8c8950ea2)) (q (w 0x186030805d0336 0x240a0cdc21d0909 0x1b92105c2651112 0x10c0884889862a) (w 0x9cc1f74903813e 0x127c3bf82b887df 0x11bc1a4853a8eff 0x14c43be849b0a77)))) (q (q (q (w 0x27fe1d883af0572 0x6ec1ff84a50d45 0x11742a184570afe 0x14cc425846b0692) (w 0x1c0c1fc86fd0da2 0x185406a87ec944f 0x49409787ed8c6a 0x289c543c2bd022a)) (q (w 0xec430389ff04ce 0x1bec37e86d1075e 0x2a263828709086e 0x12041b5831506c9) (w 0x1c1c11686e508aa 0xd2c1a4834308ba 0x1e4c235848908de 0x14c4299877d1096))) (q (q (w 0x1c0c1fc86fd0da2 0x1bec3848705086e 0x9cc2fa8a8706d7 0x10dc544877f04ce) (w 0x2a1e37d87090e0a 0x185402480d5021d 0x4dc09786350ba6 0x2502544c115024a)) (q (w 0xa524a0c4a5053e 0x6ec22d8a8b8056 0x9c413789410d46 0xec45138a89057e) (w 0xfe432986fd075e 0x2a1c14d86fb0e06 0x289e3828709086e 0x2784148846314b1)))))) (q (q (q (q (q (w 0x250435181bb08ae 0x174c138851504de 0xdac544834d057e 0x1bec543829b144e) (w 0xfe432986ff0dfa 0x289e38487050e06 0x4dc31a89030ba5 0x27fc3bf4903824a)) (q (w 0xffc25186f88eff 0x1b9422a857f062a 0xd241a1845d0a86 0xfe437e86d11456) (w 0x15fe1d883af0e06 0x15fa481c1151205 0xdae299836b1096 0x9cc2fa8903057a))) (q (q (w 0x1b4437d877f0a2a 0x1c2438284370dfa 0x126a2bfca270cda 0xdac38445b18b62) (w 0x16ea1b5c6fb0e0a 0x92c1ff806f0012 0x149c29081df0fbe 0x5a42d0859909b2)) (q (w 0x28ac22e88fc8013 0x240c34480090a43 0xdac15f81350bea 0xfe432986d10df6) (w 0x1c2438284370e06 0x1be2004ca270cda 0x238438384a3122e 0x1a8c47e84b5095e)))) (q (q (q (w 0x9c428a826f1282 0x194c37e857f0012 0x26381870907f2 0x126c1d783b10a75) (w 0xaec298877d093e 0x12dc4f0436b886e 0xdaa257c1bb08ae 0x1604268826f053a)) (q (w 0x12bc35184a507fe 0x80c33686fb1512 0x240f681f903fe 0xfe432986fd0da2) (w 0x1aec38287030e12 0xafc1fa849e8013 0x12be4a885aa86d7 0x4540928a170c69))) (q (q (w 0x14ee15c82bf0536 0x8742bfc4b30f5d 0x16ee28a859991c2 0x135623584d50a75) (w 0x240e1a188470dc9 0x13540f681f90cda 0x12a422686a30b76 0xfe421b86fb0d76)) (q (w 0x241fd87070e12 0x185406b88b48013 0x26004870487f7 0x185614980e506c9) (w 0x250610382091029 0x76a4ffc31b08b5 0xfec2e94a278356 0x49409b812f0c6a))))) (q (q (q (q (w 0x5e447943fb822a 0x1f8c0bc8a5c94b3 0x2c0b84a5d94b2 0x2972543c1db03ba) (w 0x2a36004870107f2 0x243c26881c11029 0x5d43ef820f0422 0x10d421f842d02ca)) (q (w 0x1b44252877f0e0e 0x1c041fc86530dfa 0x160434487090e0a 0x14b43fb800907fa) (w 0x2a245468515057e 0x84c24841c18df6 0x127c24d8165075e 0x13440c1843f147e))) (q (q (w 0x1df40e0829f053a 0xafc29685310fee 0x1c041fc86530dfa 0x1bec54487090e0a) (w 0x160454685150d12 0x241fe85470b4e 0x924007816e8383 0xaec29687f70fbe)) (q (w 0x80c4a8829d0422 0xff42c085050382 0x1c1400486530dfa 0x1bec54481d70e12) (w 0x12a454685150d12 0xd0c44441c18d46 0x76c0d2845b0423 0x1c041fc842d02ca)))) (q (q (q (w 0x84e38286fb0012 0x9c454381a709a1 0x10d43bf826f04ce 0x1e3425586f90426) (w 0x1bec32986fd0da2 0x19b40fc86a30e12 0x141438187050382 0x69e00483fd0b02)) (q (w 0x99c109c7ed0be9 0xfbc08a8125025e 0x69c29682bd0572 0x19b40fc87090df6) (w 0xdaa0d3c7050382 0x143c3c6877d0a5a 0x28fc0b2828103b6 0x13440c18271087e))) (q (q (w 0x16040d3829f053a 0xfe432986fd07fa 0x1c2437d80090e02 0x70433681f90d46) (w 0x69e35184a90e0a 0x1b920e0c4b71515 0xfe41b5c3430ece 0xff638186fb0e0a)) (q (w 0x1f7c40a820f1119 0x10b40b28175035e 0x13543fb8671086a 0x1284226852d0e0e) (w 0x29743448515057e 0x2438083f90dfe 0x1bec0d383fb0e12 0x13520d7c70507fa))))))))) (q (q (q (q (q (q (q (q (w 0x76c2dd81651442 0x128422684510e0e 0x2438083f90f1a 0x1c141fe81a70df6) (w 0x1c1a004c1af0cda 0x14ec0d7c5bb0942 0x69c1fc80090a5a 0x1bea004c3fd0df6)) (q (w 0x7e433681ed1206 0x260d387050012 0x49409781350425 0x65c51f41a7822a) (w 0x9842684197885a 0x2435d421384d2 0xff60dc888c8013 0x1a8c25582110df1))) (q (q (w 0x117422b84550376 0xa7c1b742118df6 0x18d427a810114b6 0x5b4042809f0a02) (w 0x4c0b282590bea 0x8ac12e827304e2 0xaf415f88f9083e 0x1f04403875d0ae6)) (q (w 0x16842cb859f0a6e 0x194c37e821108d6 0x10dc12281d70012 0x1c0437d8a890e12) (w 0x12243c0436f94ba 0x1c1c2dd88e10a76 0x1c0c25484a10d46 0x1c0421b86fb06de)))) (q (q (q (w 0xdbe35d870914ba 0x1c1a108c2110e05 0x1be410784a306fe 0xb7c43f824705a2) (w 0x10ac46c804d02ca 0x1c0437285d3085a 0x10d421b8343069a 0x1bfc381821108d6)) (q (w 0x14cc425852d0fee 0x13637d8a89057e 0x1b942e98941108d 0x1c1c3388343069a) (w 0x13425484a10d46 0x1a2438485150df6 0x21fa026c6bb06de 0xdac37d42118066))) (q (q (w 0xdbe48d82d086d7 0x22e21b5c36b0e05 0x76c0808165010a 0x185406281a50c6a) (w 0xd8425982930522 0x1be447088d3043a 0x128425386a30e0e 0x69c3c684eb0952)) (q (w 0x10fe37d866d048a 0x1204185836105a1 0x126c1a184890dca 0xcc216891b086a) (w 0x113c0ed81dd02ca 0x1be425087070dfe 0x114c2c7430b894e 0xd0c21586e505be))))) (q (q (q (q (w 0x1bfc18584d5086a 0x129c37c87090cda 0x14c43be84a10e0e 0x1bec25486a30a76) (w 0x10dc0b4841e85bf 0x145416f830b8e02 0x1e343ae843f0d12 0x13433686bb0012)) (q (w 0x1a8a16fc36b0e12 0x69c3e584a9035e 0x1a8a0d7c52d0df6 0x99c29d842b8952) (w 0xdac16f852d035e 0x13433686fb0e12 0x14c2c9404d8d76 0xd0c46086e4835f))) (q (q (w 0x1c0447c82d305bf 0x129437c87070802 0x27421b5c0090956 0x6be37d8179035e) (w 0xabc0b28a671259 0x101421b87c9083e 0x1a8c0dd81af0e02 0x2437d870906d6)) (q (w 0x6be33687030eba 0xd3437287730ba5 0x1c1c25186f90686 0xd0c4a6436b8df6) (w 0xdcc1d88349087f 0x107c24d849f0026 0x1004380843711f2 0xafc298877d06d6)))) (q (q (q (w 0x1bec38485151512 0x2437e866d035e 0x1c0c3ae804d0d76 0x174c023887e8027) (w 0x6be1a1834d0dca 0x1be2185c4010615 0x1c0c38384a3035e 0xb7c37c41af8df6)) (q (w 0xb7e16986fb0956 0x9dc0b182af0f5d 0x9742de860704ea 0xb7c351821d125a) (w 0x10dc47c841f02ca 0x69c0d784010e02 0x1d7400486ff048a 0x69e38486fb0e06))) (q (q (w 0x69c344830b035d 0x1aec00480130e12 0x26381875d009a 0xaf4009c29b0f5d) (w 0x256c2e941a7843a 0x1be41a1834d0dca 0x2600486fb094e 0x174a0d3c1a70a29)) (q (w 0xd0c1a686e50c16 0x10ac0d7c7030df6 0xfec0d3853a85bf 0x14b435d86fb05be) (w 0x6bc22584070012 0x1240874009809a 0x69e0de81e6809b 0x12a40d742df9102)))))) (q (q (q (q (q (w 0xc2e0dc89e0835f 0x21121b5c9510ab9 0x6bc35183b1808a 0x174c0fc866d03da) (w 0x2635d8009040a 0x21e20d7c05303cd 0x35445a42058636 0x26004870487f7)) (q (w 0x1162215c317109d 0xdfc1b2444d861a 0x12a4381437f890e 0x108c177844488a3) (w 0x169c2484445883e 0x141601c84cc89ab 0xdbe200849306dd 0x77228aca770c69))) (q (q (w 0x1004219453b8f9a 0x15762008a308a8f 0x12421b7c46106dd 0x167e24d849f06e6) (w 0x8522ddc2670c19 0x6e4492451b8a36 0x1427380d28ba7 0x4143e681e0800b)) (q (w 0xb04162839481a7 0x7640f4830e89cf 0x18560f6803302ca 0x146e0a580730a35) (w 0x98c31ac201057d 0x26447288f48ca7 0xa9e29482a68cdb 0x1f82294c3bd1199)))) (q (q (q (w 0xd43f3468980a6 0x1bf61a187488df7 0x21da37fc3430e85 0x5405f477385ae) (w 0x1bee0fb86fa8eff 0x9223e6c0cb119d 0x81c0f3451f8a3e 0x28ec31547ed835a)) (q (w 0x21bc33c85ea908b 0x21bc44c85ee8cf3 0x29dc04685e4908f 0xfc082484f8716) (w 0x1136230844c90df 0x21e625184a70e89 0x9c413782a502a9 0x22260fc87cb057a))) (q (q (w 0x1f32446c2290a35 0x210c39a47cd87b2 0x233e25387209133 0x1bd2286c50d03c1) (w 0xd0c469c6f10942 0x1b9c25386f091cb 0x178413385c89207 0x249615e82bb03ee)) (q (w 0x11624a0c3430e95 0x1284396494d8636 0x3f61e980fc92b7 0x15124a4c5431291) (w 0x133c1efc3df07ba 0x274603b852a8a8b 0x2886207840d0931 0x1a2a51dc25d04b1))))) (q (q (q (q (w 0x16b2543c6f90132 0xefc2944a898ff6 0x2a2e15284c88a53 0x2a260928a89057d) (w 0xf061e0852907ed 0x21e438984a10e2d 0x2a360d982948a53 0x1c1a018c03101f5)) (q (w 0x29a2547c6f90946 0x172548c1631496 0x3443404a93804a 0xc615a8030952b) (w 0x3e603f82b301f1 0xf0254bc19504b1 0x9dc49c4a99824a 0x27626f809c9273))) (q (q (w 0x25a2184c31f0611 0x89c28d431f8ae6 0x2a6e250864489bf 0x2a7609781370b85) (w 0x1f7a54fc3430d61 0xe9c24f485b90b6 0x129c38a4aa184ce 0x16ec3124aa38e86)) (q (w 0x1a1c13386f68b77 0x257c1338a44954b 0x2a7e54f86a092bf 0xace15a82b313a9) (w 0x1ec215ac12f0c25 0x1ec632e872f0dbe 0x1bd2553c19502f9 0x2a5c0604aa98686)))) (q (q (q (w 0x2aae0ca80c0952f 0xd561c883550725 0x1b22556c11b0c21 0x129434e49b39366) (w 0x27542548a6c955f 0x1acc25487449563 0x12843814a7594ea 0x12a43784ab38e0e)) (q (w 0x29343a34ab58d42 0x1d1a55bc73b0e86 0x18b255cc6b50952 0x170a55dc6410952) (w 0x1c62091c11b0246 0x1c4255ec747094e 0x2b0639d8abf894e 0x2b0e34084a90d29))) (q (q (w 0x2b1635881a90e85 0x24660518919148d 0x48e091896f0b89 0x25be350803f0c59) (w 0x18624c9c9930d61 0x4d43644117822e 0x12ac3594ac78c06 0x47c2f746b38946)) (q (w 0x129438b4ac9824a 0x1792359c6b30d4a 0x17b2565c125026a 0x1c52566c5f70956) (w 0x181254cc7051532 0xf02567c5f70946 0x25a21e0c08b0752 0x1cc40b149698ada))))))) (q (q (q (q (q (q (w 0x2b4e16b873c95a3 0x2b562f983b30ded 0x2b663b88ad78686 0x58a54dca9b0c81) (w 0xecc35a4adb8e1e 0x2b641fb4add8bda 0x2b7e06b829495b3 0x1ac2570c4a5153d)) (q (w 0xe22571c7430952 0x1cea572c03f05ae 0x2b62573c6ad0952 0x3141e981010f2a) (w 0xe823cac3d10796 0x19941cf4ae98852 0x155c171894308fe 0xc5c3c24aeb8832))) (q (q (w 0x250c332879f0c52 0x1d2a314c41905c6 0xb8c1cf46658ea6 0x250e0df845a8f3f) (w 0x1c42228c4510d45 0x1b9a576c61d0f9a 0xd0c577c6a10956 0x232e46586b095e3)) (q (w 0x2bce38b87cd0c45 0x1c5257ac3430ddd 0x2be63a48af78946 0x2bee0bb819d0859) (w 0x28223c1c78303b9 0xecc50e4afd8956 0x220e0288882943b 0x263257fc0510bd1)))) (q (q (q (w 0x210c451498d8086 0x1d42421c36301c6 0x104c17f475183ae 0x213e122884e85ff) (w 0xfea159c2b10565 0x85c12143fb8276 0x110e20684428487 0x1bea1b7c41706dd)) (q (w 0x4844d246fb8242 0x8b6510822c934b 0x1f32580c4010901 0xc5c1e747cd8236) (w 0x2c1611b871e9607 0x21f2531ca630c7d 0x12942f6487d85a6 0x17b2584c605160f))) (q (q (w 0x1752585c6010952 0x176a586c5cb0956 0x6a60d48ac503f6 0x1b420dbc1b70d45) (w 0xeb430041fb89ce 0xd1c3a544e78e06 0x2c3e50a8724868f 0x1a9a411c1731045)) (q (w 0x17fa351c6a3074e 0x18e2588c701075a 0x45e09185d7022e 0x205452283a714f9) (w 0x275425289d28247 0x1a9c252872493ab 0x2c4e25286b094fb 0x1d2c38283a70e45))))) (q (q (q (q (w 0x2c5e25286b4962b 0x277c3534b198e9a 0x1bc41a1872093bf 0x1ad24efc9df0952) (w 0x12a42734b1b8d46 0x1c820dbc1b71572 0x2c7e3538b1d8952 0x1a9a590c2d311f1)) (q (w 0xc6c3ca4b238952 0xc6c44e479586c6 0x79c4ed855e964b 0x9cc2de4b2794d6) (w 0x2b24565862e9653 0x4ce09985cc9657 0x45402780e1021d 0x4d42f64b2d9656))) (q (q (w 0x227c45c4b2f8d3a 0x13c088489f843a 0x290a598c115013e 0x494310864301ae) (w 0x12446d4b33825e 0xd0c3f8899e8093 0x12f41e747f18d7a 0xb44708b3586fe)) (q (w 0x201414982990806 0xa541578a90966f 0xd5e1ec83569673 0x24b22e9c2b10ba5) (w 0x8c0b1817303c6 0x1f2414c82ab055e 0x1fc20f1c21d0372 0x1fc635d86cb06ae)))) (q (q (q (w 0x1fc459bc21d166d 0x38405283fb0c22 0x12843634b3b810a 0x207259fc1bf167b) (w 0x2d064d6881d808e 0x2d045a1c4a30d79 0x1af25a2c34d0b9a 0x1b1c5358b47894e)) (q (w 0x1b2c10e88050532 0x1f3435e4b45968a 0x2d2606d80e70c22 0x17bc1d980a9168a) (w 0x173459d862f010a 0x2cee2f783b3069a 0xc6c498c93108b1 0x1af43638b3f122e))) (q (q (w 0x227c36584a30942 0x39c5a14b3f9676 0x227c3658b3f168b 0xac450b4b3b9676) (w 0x4a45958611167f 0x2cee2f78b3b022a 0x2d2e07089eb1485 0x184415889271679)) (q (w 0x2d2459b86cb0fe2 0x2cf23f8c0850146 0xd0c35c80470bd2 0x2cf6365834d0b9a) (w 0xf3c3c580f3017d 0x2cf205fc3170fe6 0x2d2c31787f1113e 0x1fc65a186ca81e7)))))) (q (q (q (q (q (w 0x2a423bfc2770efd 0x24620d9cb390366 0x9dc00a8939027e 0x1f6c3f8835d0366) (w 0xe7444f86cb168a 0xe8c1d386bb0146 0x22a2079c6c301e6 0xa5401680250686)) (q (w 0x18bc08d86110562 0x184209fc1151486 0x384317811b01b6 0x3ce59d80f3027e) (w 0x16f41a682730b81 0x17da3d4c7a9027f 0xd0c1ab85f31342 0x9cc2f185f50c0a))) (q (q (w 0xc5c37745f58b7a 0xd5c3888343133e 0x17d439f87010c3a 0x2943d483fb166e) (w 0x10c3d44357810a 0x3cc18783570226 0x18fc13989a486af 0x4fe09f85ff0bb2)) (q (w 0x1f3410e87e90bc5 0x17cc40e85f7159e 0x16f413985e50686 0x1e407e45d9810a) (w 0x2cc1fb82b1005e 0x2074270857315da 0x1f2c37785310a6a 0x17fc31f82730686)))) (q (q (q (w 0x214054813f0bb2 0x3f6250860080f3 0x12841e989170c01 0x3f22ecc1f9103e) (w 0x176414d8295037e 0x16f41398605159e 0x12843b3873a81fb 0x3f439f83430dde)) (q (w 0xd5c03c889f080a 0x17da03cc0f3061e 0x3f62f285e30f9a 0x9cc2de8aed0c7d) (w 0x128c39f40fd81fa 0x9cc2de83578e22 0x3f4042889f159e 0xc3c07080db01ce))) (q (q (w 0x180203cc0f300f2 0x28245678805094e 0xd0c56a881d0766 0x219a07ec607143a) (w 0x2b3c3e484eb0536 0x31407380290202 0x21405285e501fa 0x3f630383b303f2)) (q (w 0x2b5c16e87f305a1 0xecc2fe8acf06ba 0xe8c303839f073a 0x17640738ace8bb3) (w 0x1e41d980fd113e 0x178a03cc0f3061e 0x4bc09a8b2b167e 0x1e60798079022a))))) (q (q (q (q (w 0xa6414981a51335 0x44c09e888281fb 0x14a22ecc09f1486 0x2cdc2fac295037e) (w 0xcc2f486e68fb7 0xa6c3f384a30a52 0xd0c0fc8af30fb6 0x17640518b37145a)) (q (w 0xc3c079808500f2 0xac449385288bb3 0x1e40518b370bb2 0xc6c18b88e48bb3) (w 0x2cdc2ec87db933e 0x14822ecc0790146 0xaf429485331096 0xd5c0fc85f50536))) (q (q (w 0x144a290c405061e 0xb40ed83cf063e 0xc4c3c5431f834a 0xf4c1ae83cf1232) (w 0xa6c05f881f12fa 0x56c18f829512c2 0x9640b2817d154e 0x7e42de825d0fb6)) (q (w 0x176444f8521061e 0xc7a2fac0f300f2 0x245c39d431f8afa 0xa6c40f84a107a6) (w 0x6cc13b831f052a 0x14842fa87290e7e 0x3cc0fc85d9113e 0x1b9a18fc079061e)))) (q (q (q (w 0x2bcc29484a30ece 0x14862028a2d0686 0x14b427581011399 0xa6c20182bd0bd2) (w 0x148410e87c906fe 0xdfe0fc80850146 0xac073845b0a51 0xdfc44f8029080a)) (q (w 0x36c07380230052 0x1e4079830f01c2 0x150a18fc31f018a 0x1e4c44483f706ee) (w 0xd2c3be852d0ada 0x40427684eb0692 0x1486051800886ff 0x15f637a84a30dcd))) (q (q (w 0x101429483430ece 0xe9c03c8521113e 0xc5c37245d9863e 0x28c59b899f0686) (w 0x19ce33981128beb 0x2462394c95b0e69 0x6cc1f182770032 0xf3c1ae83eb0e52)) (q (w 0xb40df899f0fd6 0x267c18d8ab28033 0x2a5c3bf81428fb7 0x2534394477f84ee) (w 0x8e43bf81b3082a 0x25843ed839d06ba 0x227c33980190532 0xe8c03c85d90bea)))))))) (q (q (q (q (q (q (q (w 0x166a00cc31f074e 0x1dfc22e817d1476 0x278c23e83810982 0x22cc1ce828d06d2) (w 0x148444f8357151e 0xc3c07080db01ce 0xc7c1d183a70032 0x273200cc07901e6)) (q (w 0xa540168025066a 0x1e452186090562 0x64092812f022a 0x36c304407981e6) (w 0x4bc092807901c2 0x1d0a00cc0f30032 0x267c18d80798942 0x1d24251871501e7))) (q (q (w 0x249c551417d966e 0x1c543e686210562 0x8cc07682a68473 0x127405983ef07ee) (w 0x1df4270852d0ada 0x210427684eb03de 0x2074379803f020a 0x190c4d285dd0472)) (q (w 0xc3c042817d014a 0x60c397865d04fa 0x3b613987310366 0x1d0a0bec1bf00f1) (w 0x164425083d3122e 0x2bdc0be82950536 0x180c076889f0e92 0x3b600c86c90ee2)))) (q (q (q (w 0x190c3a480f31531 0x28c04f8b15166e 0x1d2211cc6c9010a 0xf9c03c40f381e6) (w 0x25f41ae89190f16 0x5f414a8961017e 0x3cc12c8aa70e92 0x1cc40d98277113e)) (q (w 0x3b411c889f15f2 0x1dbc15e40bf8032 0x1dc40518b1481db 0x2be444f80850f9a) (w 0x39c32186210e2a 0x6405f80e101b6 0x4545998ac6817f 0x6600c86c9017e))) (q (q (w 0x12a436385e91359 0x1a741a685cd0086 0x16f41398acc817f 0x1c44477861c81e7) (w 0x5f60fc80f30d5a 0x241c58583d31221 0x16f413985ed0bc6 0x2444573423983f2)) (q (w 0x1ab430e890707a6 0x1ea41fd817d0472 0x29430380bf03f2 0x1af205fc019061e) (w 0xd342e684ab1682 0x2bf456e417d8d3a 0x2842079c7b501e6 0x4fc2de8273103a))))) (q (q (q (q (w 0x207456a4239810a 0x2bd2146ca1d0686 0xa3409f8239103a 0x2fc054817d01e6) (w 0x2fe0428019061e 0x3ce586860b0ec9 0x4fe1a6834315de 0x1eac4e7860b1575)) (q (w 0xfac48385c282fb 0x174418b83cf07a6 0xf4c47d42398b96 0xa361e883cf06a6) (w 0xa3418d831713bd 0x241d3813f063f 0x6404280bf0146 0x1a7425586bc817f))) (q (q (w 0x5c1f6803086af 0x4fa030c05d00c2 0x182c4d6435d8032 0xd342e684a90d8e) (w 0x204c00443698d3a 0xf4c169889d07ee 0xf3c1998a7506a6 0xc5c023860b07a2)) (q (w 0xfac48386128667 0x1bc418d83cf07a6 0x8e419986a10952 0x8e60fc834d0686) (w 0x88e1ce83630445 0x8e41d183a70012 0x2fc1ae8369061e 0x11c03040bf8032)))) (q (q (q (w 0x18444d68061805e 0x22d4595862f0236 0x454361834d0b9a 0x290c45a85c08473) (w 0x18f403089cc8667 0xccc59587d90c12 0x4bc09b8125026a 0x17ba030c1150472)) (q (w 0x18405f41338266 0xe9c1ce800880c3 0x4a42f740bf8746 0x3540888611013e) (w 0x18ba094c023022a 0xdfc2f14239955a 0x17ec2f385f10bca 0xf2a199c5bd04e6))) (q (q (w 0x4041a984eb12d2 0x28c004817d119a 0x176a0bec0850666 0x280c2e884a910fe) (w 0x239c553805e8667 0xf2c23f825686bb 0x1bc437a83d308b6 0x184c25484a5120e)) (q (w 0xccc1ae83350d42 0xd3412e834302fa 0xac0fc80c50b7a 0x3740718029003a) (w 0x641b48023027e 0x1bba0bec061061e 0x13ac2f48103007e 0x18fc41d82bd0a5a)))))) (q (q (q (q (q (w 0x7e4062817d15ce 0x8c09f80dd01c6 0x184187801906d2 0xd8c1f9880e82fb) (w 0x17945848b0b0f2a 0x95e04280a30bfa 0xe9c1d980090446 0x4fc071817d0746)) (q (w 0x5f600c80610056 0x88e06a809f0bc5 0x442199c0dd0c11 0x1e6a088c0230446) (w 0x4d4088c1110666 0x5f408a812f024a 0x18600c806106d2 0xe3c30582d70de5))) (q (q (w 0x15b44838807112a 0xf4c1f583f70c42 0xf3c0048b1506a6 0x1d2418d889d07a2) (w 0x12a425287150e86 0x1ac4364830f0956 0x5f6030873d0032 0x40c01f85e90de5)) (q (w 0x1d0c15e852d09d6 0x21fc38a42238952 0x1ac425487430956 0xcec1ee89488667) (w 0x1b7c32e822307ee 0x13ac2b682a10e5e 0x25f2111c03f0206 0x2c5412b835d9196)))) (q (q (q (w 0xcfc13782230746 0x13ac29682bb07de 0xccc379803f0206 0x37432186210542) (w 0x8c255871501c6 0xc3c0be80c50056 0x6403086b10d92 0x5f625883cc8033)) (q (w 0xfec3214223890a 0x4dc09286210bba 0x1843648019025e 0x1860dc89788033) (w 0xc7c3b285e915e1 0x27c30380610012 0x13c08987dd010a 0x10540d940618032))) (q (q (w 0x6e452d845702e6 0x6cc34488e484af 0x87420282570e52 0x167a1b4c1b90532) (w 0xaec15f8231095e 0x964236825d0936 0x23e40b2840b125e 0xdfe21b875b107e)) (q (w 0xf3c0de84b508b1 0x1af436383818636 0xf2e34e84ab0952 0x28a21f6c3811575) (w 0x5b40ff841f0b72 0x9bc26485010b02 0x130c26384cf04e2 0x1d6c5108793093e))))) (q (q (q (q (w 0x1d74425877d0eb2 0x10dc2b685710ade 0xc6c18b8ab482db 0xfdc1a183d3079e) (w 0x25c048816c83ff 0x2c2a0b6c1ff063e 0x1e2a18fcb0911d6 0x11bc53a873507ce)) (q (w 0xe7c1d0841f06c6 0xdfc12c82d302ca 0x5b4004831f0146 0x1e4c24f825d04e6) (w 0x14dc0eb8245086e 0x1df42b6875d0aee 0x2b9a0b6c1ff0ade 0x4fc1f6816d0702))) (q (q (w 0x6f44ff416d8796 0xd8c2028a7503ff 0x4fc18f80a3017e 0x5b41d383b30012) (w 0x18600c806106d2 0x2fe1a184530ddd 0x14a209fc35f0909 0xac07381e3070a)) (q (w 0x238443c416d8052 0x104420b870f08b6 0xa401580e702da 0xfe44b9846a82db) (w 0x277c22c845b08ba 0x7ac19a81ed02ca 0x8c015843713b6 0x64030816d0052)))) (q (q (q (w 0x1b2a030c061017e 0x1a8205fc6c70942 0x494304431f894a 0x174c11cc239025e) (w 0x18ca1b4cb2d1662 0xf321bfc6b9024a 0x49431f438587d6 0x36c11c43e78d8a)) (q (w 0x102e5968b3107df 0x35409781350bc5 0x45427f8b310252 0x4941f6879a8253) (w 0xd5a1b4c3690796 0x37408883cb824a 0xda407481150816 0x4a45958239015e))) (q (q (w 0x1e2030c01900c2 0x874202874904ae 0x1d0a03cc1b90532 0x12ac25487150702) (w 0x18400c80790d62 0xaf416b875e80f3 0x1bcc0b283f90542 0x116c310870503da)) (q (w 0x23ac4ed833303d6 0xac011802901ba 0x1d2425587150e7a 0x1ac42548743094a) (w 0x1b2400c807902da 0x2cc4321402980c2 0x1b240148ac7024a 0x178200cc01900c2))))))) (q (q (q (q (q (q (w 0xd0c37b834d0c16 0x18602787dc8053 0x128c35a8b370e99 0xc6c3a340798956) (w 0x2cdc3a6899f0942 0x2ae203cc0790e32 0x643a580790052 0x1ad4402874c8053)) (q (w 0x1c6455e84ab0946 0x1284102874680f3 0x1d4c18b889d0e9a 0x2c9458c411180f2) (w 0xa403c81111572 0x1162014c0190e96 0x17a43324079896e 0xa455e81118046))) (q (q (w 0x4a601480e70032 0xa409481111571 0x5402f40198032 0x44613886348053) (w 0x1cea094c9f30d71 0x276a0b6c73f0942 0x4d42e0425783da 0xf2c3cd4333826e)) (q (w 0x184409685cc86d3 0x4943614381953a 0x6e414c43cb8c7a 0x4fe249813e87db) (w 0xf3a205c0e7133d 0x1fd227fc31301ce 0x102a290c7cb03f2 0x213c28a4571862e)))) (q (q (q (w 0x1cf40b487de8a2b 0x2ac08945918d2e 0x16e607189108b37 0x1d3a2e0c5910cf5) (w 0x6e44b245cd931e 0x179e440810e8bb3 0x17a6208841508a9 0x2f4060823f0105)) (q (w 0x17b642386828107 0x170e09081190b85 0x17d631b84a70c81 0x1b1a1bfc37f0dd1) (w 0x1af22fdc721024a 0x4944f245fd824a 0x17f431b4635936a 0x19962fd86408bfb))) (q (q (w 0x185a1bfc63506fd 0x180231ac6370232 0x1a9a339c6c7026a 0x4c42eb467b8686) (w 0x1c2a199c3330bf2 0x1bfc390473f8bfa 0x1d664a087268dff 0x18cc2f9811f15b1)) (q (w 0x279c364475b8dd2 0x1dbe502870a8ebf 0x17423bfc3430e4d 0x174635c86330242) (w 0x10440ad841307d1 0x19ce33987208f2b 0x1afc30c81190c71 0x1ffc08042398472))))) (q (q (q (q (w 0xcac48683f08f53 0x253a3d5c9210802 0x12ac50347cd8596 0x9bc26447db8fae) (w 0x1af409786168fd3 0x1fce0fc82b88fd7 0x4ce19981330d7d 0x1cb215ac2b50d71)) (q (w 0x1f3c3644805894e 0x204e33c82be8f9f 0x214a40ec1a50f05 0x19ec358483b81ae) (w 0x23c241fc6a10cf7 0x27821c1c37d0706 0x211e15d81ed0536 0xc9e19583271051))) (q (q (w 0x66a195c2670b11 0x1a5a1c3c37d070e 0x20fa2c4c73d02d2 0x2014387484f8fb6) (w 0x1ffe3ff886e900b 0x1bfa429c4e10a61 0x240c3b7c76f094e 0x1bc1d7886090cf)) (q (w 0x92c21d83f7007a 0xcac2b981df0fbe 0x14c429a878d0fee 0x99c0b482bf0a5a) (w 0x187c09786c6807b 0x1f2c19585308877 0x1bbc21b868714e2 0x182409585c490f3)))) (q (q (q (w 0x2a9443c86f28b8b 0xebc3d848798dee 0xaec1fb833f0546 0xe7a1d7c5310ade) (w 0x14ac24e42e785ce 0x21403782e70746 0x1df426985910496 0xf40f981ef075e)) (q (w 0x1cf4391826702d2 0x1cbc32e86df0c42 0x21e418e83d30e96 0x14c40b4832a807b) (w 0xd0c3e5871f0eda 0x28446d42e784ce 0xf4173877e863b 0x19dc43c87cd0fb6))) (q (q (w 0x211c15f403d90f2 0xad615a86e885cf 0xebe310812f0e45 0x17e405089f70219) (w 0xd0c08a8619024e 0xf411c82b5075e 0xfc4193830f0fb6 0x219c3d587cd0706)) (q (w 0x1c2a01ec9af109e 0xd0c55142b5919e 0x1c9c09286468707 0x1a34092862a8b23) (w 0xac449388668f9b 0x17da01ec03d109e 0x14fa2fbc601094e 0x17cc3ad81f904e6)))))) (q (q (q (q (q (w 0x14fe35c86f70de6 0x227a3adc7611041 0xa6c3f347db814a 0x24a40fc803f108f) (w 0x6435f87230c72 0xc3c29f889f010a 0x28c44f453f8fb6 0xc9c3ed82390a7e)) (q (w 0xe1c1e987ab07e2 0xc9e01e884f10ce 0x213c19382b11251 0x170c2e2403d807a) (w 0x29dc28a862a864f 0xfc64018394870f 0x1c0431f89cb0d25 0xde01b81048a2b))) (q (q (w 0xc3a29fc3430e49 0xbc07b40498092 0x7b452c830e81ef 0x40a2e1c2bd1042) (w 0x32408145c58ec2 0x14ee29d81048e03 0x1eae3e588530165 0x1b400781871309)) (q (w 0x41408181df03ba 0x1b611587c109b2 0xaf20c3c18f0885 0x1b629b82bf00da) (w 0x21c05980690201 0x21e21a8aa080d3 0x177a0c7c31b1339 0x4dc322862307f6)))) (q (q (q (w 0x110e3658125025e 0x1c922efc0e10f89 0x114c08944438886 0xd2447b47c58096) (w 0xfdc21e83770466 0x1df42b9849f093a 0x1f2c3d585310a6a 0x384359423384e6)) (q (w 0x181409e810f131a 0x1ccc3e280850466 0x19f402584430dc2 0x1bd221ec74d1552) (w 0x1c1c302834311ba 0x1d3421e83a70766 0x124428e8214887b 0x18160fc87488a3b))) (q (q (w 0x19f627684d30b59 0x287a17cc2f91181 0x1c1e39a89d31496 0xe423d5c0e5079d) (w 0x16bc1a987c5900e 0x214e0dd89648fb7 0x6e43f08a0102c5 0x219e1f881068fc3)) (q (w 0xa523fec7fd0725 0x19e42f64879855e 0x19e63f1830e8bdb 0x6ca3f1c02d1431) (w 0x6ec173488381c2 0x225655286b89113 0x199a3bcc7790205 0x166a333c4ed09d6))))) (q (q (q (q (w 0xcc3f248a9804a 0x1f960d687ed05ce 0x7e43e5803f11bd 0x232e025887e8fdb) (w 0x2322467c2270995 0x25452948c9831a 0x264a46dc103020a 0x6a60ef81e10352)) (q (w 0x12423c7c78f0d35 0x16ac1c7837108e2 0xcf61a0833c91bb 0x1c0e4822f10c5) (w 0xafc03480b30316 0x1fa20c5c105016a 0xaf415d81fd0402 0x8be00c872283fb))) (q (q (w 0x96612c834182f2 0x7944fc81d115a1 0x9640dc8341047a 0x7ac0118a3884b3) (w 0x9661a081b904b2 0xfb20c5c18b0575 0x664479434181c2 0x237e3b182ba8fd3)) (q (w 0x1b2408c87630579 0x190c14d89db03da 0xa6406d8621018a 0x1d8e12c80850682) (w 0x1b2432181210fcd 0x1140f6804f0bba 0x9440f581e50066 0x964042829b0ec6)))) (q (q (q (w 0x94401181ea8ec7 0x9643b18291052a 0x18d435e42598372 0x1ad4133869c8c6b) (w 0x1c5406886b08ec7 0x1d3413387ca81a3 0x1afa472c6990d96 0x7e40ed48eb9592)) (q (w 0xe541b6835a91df 0xa0c435435b8726 0x171415e436d8f06 0xfc1b682810512) (w 0x1d6a478c1f90b8b 0x7e41b681030502 0xb41f58a548503 0x249c14a852911e7))) (q (q (w 0x244a47dc0db0562 0x1acc53a890787d6 0x128c56d48fb91f6 0xd0c2be491193a6) (w 0x128c37e49198e92 0x6442c949218afa 0x115a493c1bb03ce 0x58c3318405096e)) (q (w 0x6ec39a8a4f055e 0x2852497c6b30a52 0x24e639289d30412 0x6c40e9856b0529) (w 0x6ec4978939055e 0xe9c6b30a52 0x0 0x0))))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222849156487367541195838472198),(4,1753174),(8,846849518089030855946956030024),(9,12550815805),(12,15436537953),(15,1058472916629209118),(20,6494015106405159256204),(24,8117346603139205382289),(27,10551893412126692392977),(30,1094496220117393614),(36,716156463458951214),(38,788217906391629969),(45,792727553399988360),(48,968374536943952026),(52,708186330525489717430808944659),(54,71946493676246668789299004826024402958),(56,846853145309220565352855535686),(60,129206173802666),(65,65289816399338940839149704),(67,113647623771502378138214455),(78,118477903405421912725274630),(95,16242262080),(102,123615100291544634567647238),(104,981886980864598043),(105,14206428078128464511811598),(118,19647258394225192691089440),(121,119860660486160),(123,8117288054694580748433),(124,8117382631936224346265),(126,463043377573595008880301309966),(132,716157013416132753),(136,11806461178465904492561),(139,86871888756769),(145,963869287847886937),(148,1035945575864393792),(153,10201727009),(159,133605092925618),(170,14905419600110310195234),(182,133056612319334),(183,10847144907794660253702),(184,10847144912192706764806),(190,134704872964250),(195,297137347494716231541116469282),(197,29233222134314316329596799643072931738253860741142),(199,129207314407581),(203,1040455770481934478),(205,1099011913835569335),(211,129204428857486),(212,91282533294879697443012622),(213,1342130966965354539),(215,113811266068650),(216,129207784300717),(217,1026923531659968666),(218,129207784399021),(219,1053959973032362073),(224,130305752522922),(231,1040455772025569327),(233,1089990968672116850),(241,1094500066327453871),(250,13577348635934796931113),(253,188030850195478),(254,7870367244415686452791706793541649),(255,129207784661167),(258,129208053096635),(261,279794095952431733781381193750),(264,129207314800655),(265,123617129618052973334986786),(266,11289920815357093109778),(273,1094495120068591770),(278,7626485626920758319577906935300162),(279,15436537968),(281,1349350272047792569611518550783156927389179926),(282,102816753819818),(283,843872),(284,10604478497),(285,963870386016690230),(288,1695942),(289,8966135536155247419546),(299,96218677207089),(300,102816619552880),(310,11806208973589042167833),(316,12416630957),(320,279794096099992167325771186190),(326,542278793642921171429886263318),(339,247606446115881701997610811420),(345,103915124400186),(346,15705260128),(356,14794739153262386675778),(359,14564376781),(364,12027664488512367419398),(365,12027736546106405347334),(367,129207784308911),(371,96720965439677298989531168),(372,126458401571015),(380,1058466323519627465),(383,1094502817254269082),(388,181426532859979),(389,103366643810479),(391,1425454),(398,968361341327909006),(399,113262180851790),(403,711654512695713825),(405,1042418959786412277015595376678),(409,83572547919905),(414,15053052125886106165314),(416,102816284008607),(419,9664659535),(423,247617025176151133020431597584),(426,56826586155609843855182518111602655238),(427,14631256128),(429,846853145309220564801958363154),(430,8486470661088459538544),(435,133055739773139),(436,981886983952146465),(437,18777373921608059592012769921887248418),(438,160950038534037874867708354574),(439,9039999101135031689382),(445,1094503917571219669),(447,113260301656097),(448,85771571437601),(449,128657490976847),(450,120410617389210),(451,963870386419859479),(452,26599578080260235488075790),(459,977399330801049742),(471,85769423691809),(472,102816149790865),(476,113810192195726),(480,3579078225696647274521),(484,986404330764026011),(485,125904685375521),(495,123314123386407213708361757),(496,247616118703174372530829410332),(497,125359158419656),(498,8412701696994047139994),(499,1035914782559707169),(500,8560329705972183711912),(502,102816284008602),(503,842260002139545633),(504,1292580927314640918),(505,8966104026902922125513),(509,10671595665),(510,102816284008621),(511,194621209395299),(513,15705358563),(514,16242229475),(515,16242262243),(517,1089991520709853371),(528,36573843430029008950460454),(530,12322780866295170981919),(533,14698537135),(536,1040440377856114857),(537,1040455773099507878),(541,1053928081825996833),(542,599215573153994989485628858433),(543,2292159902540120177940609723064326),(544,931039717331005828323848421448),(545,16241279009),(546,891425031574052344718489354278),(548,15638003880),(550,129206509478058),(552,128657223270486),(553,1695899),(559,269902968788123804504984715298),(563,130307833036972),(564,13872496541112807653425),(573,1094503916765667511),(574,16443400371),(584,1675403390463148084),(586,10201276503),(587,36574286084320138514333728),(598,1837531327244222522),(599,112736502093620529255030818),(609,1751936541212688390),(610,14698537102),(611,1769950939722170374),(612,14315123789751604543522),(613,2312442300355490579888528234397714),(614,1823994135250616326),(615,1842008533760098310),(616,15089887040847405711394),(617,3449143),(618,1801504180029521972),(619,3514655),(620,3547439),(621,1860017436120989718),(623,34456821103986127669518342),(624,3449113),(625,3514649),(626,3547417),(627,8634040080387332194393),(628,3416349),(629,3383583),(632,12214599737),(633,26599578134303431016497166),(634,14499591230488700059682),(635,14647165183078376472610),(636,14794739135668052885538),(637,14499591248083033849922),(638,16926990841650492131713038),(639,120960977576123),(642,122406174417886809864421391),(643,3186987),(646,31074314831330990329219108196030078990),(648,3481903),(650,4665484102188652763256395961466894),(651,3186995),(653,34456821090472030252523526),(654,35365286459710967164330002),(655,1589801458478759958),(656,34154552733070276633559054),(659,3547447),(660,16242262234),(661,4316799350066922192914),(667,3547457),(668,3187015),(669,14508844018487257410486286),(670,3252579),(671,133048558297167),(672,3252585),(673,14942313105852063088706),(674,2028481148842970340611067096481798),(675,8966176092743230144678),(677,3318087),(680,3383631),(681,3481935),(683,1040449725517127830),(684,3187027),(686,1094503917570941109),(687,1094495120403939471),(689,3514711),(692,1053968764226060393),(696,1089991520709894331),(697,3514721),(698,122408203798455938494070850),(700,133604757094517),(701,11806208973589243494429),(702,133055538380878),(703,16443203762),(705,3023207),(706,3449191),(707,1400676665629884454),(708,1035927977369919527),(711,1094500068475076762),(712,86869472190497),(713,1058448728514674830),(714,86441553801710807428620317),(716,133605830910135),(717,7896026206101379940494),(718,86322065391674),(719,113652751966364216383176756),(721,3383667),(726,11437373169657520111647),(728,36574286196933771651383344),(729,23879015370781403396653070),(731,846779546229530781),(732,129207382007967),(733,819740898450939932),(734,299615645461891771489036132384),(735,26599578080272879938953242),(736,767592344306962147308412084274),(737,96722588789153246367678496),(738,23878683279857277890461727),(739,119859251167286),(742,601708682971479263127449272524),(744,927828394321231905),(745,12550791325),(748,1035930730847658126),(751,129205167079583),(755,1058470167984726170),(756,15772459210),(758,12215058489),(762,128657491476510),(763,128657491427352),(765,128649974259743),(766,981871586695659553),(770,1089933786348920879),(771,14362542169),(773,15772278929),(778,3288653839),(788,1089998118585032911),(794,981871590655082529),(809,11806208971389213605905),(817,1040428282691272873),(818,128653464518689),(819,86744892178370621763682336),(821,100062068334646),(822,26296202859679909463449626),(823,113261912268854),(824,133605830910133),(825,128653061865505),(826,12215115830),(827,12214460470),(828,1044962122311065646),(829,12482895930),(830,10588822942266880737311),(831,1058448728716075162),(836,113811198918825),(849,963872582959571002),(857,16242131130),(893,2398346971400487747601),(894,133048558166095),(895,15704342607),(896,10551803340134145040398),(899,73146911993221933660700786),(916,16242262245),(927,119857371365409),(935,1094495120471548102),(936,9664077871),(937,113257751650401),(938,13825409137),(939,1687672),(940,983119),(941,10588940040805330313248),(942,3383655),(943,1179712),(944,2629919),(945,102258474164279),(946,15705260218),(947,15772434639),(948,15839617231),(949,100617260548153),(950,126451421356128),(951,15705260111),(952,10201464921),(953,108202661326189092844003375),(954,1094503917571096746),(955,2941215),(956,19647110820264355939172366),(957,103366643826715),(958,3449209),(959,8053989455),(960,1445722008624889912),(961,14508844018487257410519054),(962,127008023109834),(963,837722313356206107),(964,1094503917638443206),(965,1026940026482163865),(966,3383599),(967,113647513365766309310562358),(968,36574286124867380446691360),(969,13872496542763753201752),(970,127008962429102),(971,14631256184),(972,7896134288640320413774),(973,119859250970654),(974,36573843362457421347078166),(975,1040450275608486038),(976,13893189647),(977,113810125045910),(978,10551947455322220896270),(979,129207784661199),(980,16926990787607296603275286),(981,990912328102273183),(982,86871083065374),(983,12617998514),(984,33853022344527157685223464),(985,14631256176),(986,126458468450406),(987,36574286084320138245832736),(988,3481959),(989,13893198022),(990,14765744335),(991,129206509478030),(992,3547423),(993,11142297321521979711530),(994,1860035030454779926),(995,14631256171),(996,1094478076094898346),(997,11806425149669892284448),(998,819741997962543137),(999,85769423659067),(1000,13892698183),(1001,13892116495),(1002,14630649915),(1003,14630518843),(1004,10604380193),(1005,1697973063901700118),(1006,968374535870169230),(1007,11437526296992653131814),(1008,8412557569709665632398),(1009,8929138465216331677850),(1010,3793243927188003799253202512371734),(1011,19647258394216945615552526),(1012,101716571005094),(1013,981870487184031777),(1014,279798327561762288056119066655),(1015,2892097),(1016,16242131008),(1017,11806425149670160793647),(1018,1445681871819423758),(1019,3383607),(1020,986391685037965471),(1021,2629943),(1022,1400667868462891030),(1023,195611453197918226425913270294),(1024,3449175),(1025,2810143),(1026,15705350362),(1027,3383639),(1028,2547999),(1029,1292563332980850710),(1030,1040432131183337622),(1031,1026941125658230984),(1032,117659958714422),(1033,11806735945873540644896),(1034,963869287847886934),(1035,14315123807345938333762),(1036,133606032556210),(1037,16309330098),(1038,51683349887643250088689678),(1039,29319845722916825407553568),(1040,11806425149670160719904),(1041,8670811988390934077609),(1042,96217939001494),(1043,102816082550934),(1044,1062978718233223343),(1045,932341340804694166),(1046,1094504467595583658),(1047,19647258394225192422604814),(1048,127008023109774),(1049,118211393167502),(1050,2744607),(1051,2941271),(1052,8929246549407895470222),(1053,968376734893449369),(1054,102816082608270),(1055,13825949754),(1056,19647110820264355939139598),(1057,1094495120403980438),(1058,7600878300365559554063),(1059,57124143269711187126960142),(1060,14508844000472858901004302),(1061,3481969),(1062,134156727500883),(1063,14631420090),(1064,11806208971939372072977),(1065,8671005645374336917646),(1066,8486484158686758821927),(1067,8412701704141611303112),(1068,103366643761203),(1069,767579650770084912868771586086),(1070,1544801199621603384),(1071,102816753819802),(1072,247613398103517356855681761286),(1073,247607957051759260403119570950),(1074,6862832853051513225232),(1075,26297162157915291007500302),(1076,128649974456375),(1077,19647258394225192691040270),(1078,1441255788969918496),(1079,10551893420373096783894),(1080,990912328639144095),(1081,13872496542762075086873),(1082,1062978719844098255),(1083,13208332681418425950255),(1084,102815948423322),(1085,15772434587),(1086,1058466322848006215),(1087,129207314800782),(1088,15772434575),(1089,1026923531659968671),(1090,13872496541113814548536),(1091,711635265403674654),(1092,96722736381154319414001696),(1093,19647258430258388293386262),(1094,35365286378646173804355590),(1095,129207784661197),(1096,96720965453179301778620448),(1097,95667175825457),(1098,113261912113209),(1099,3023191),(1100,15369650290),(1101,972895730905194646),(1102,1094495120404332698),(1103,8966153550553756844182),(1104,1040449725315760270),(1105,8966144560948835467414),(1106,118211594494102),(1107,13872496542762007986201),(1108,7896026212698785267864),(1109,3023159),(1110,31435871654542306642878486),(1111,1693488158186733624),(1112,129204361674911),(1113,1035928531555958934),(1114,87971601793169),(1115,927794302950825999),(1116,1094477526070509718),(1117,1094477526070542490),(1118,1094495120471548054),(1119,128657491673142),(1120,129207314800838),(1121,1400655221998616608),(1122,19647110851799450076315670),(1123,6715263390866586460175),(1124,2271889873848535090615370587144226),(1125,1058466322848145553),(1126,26599578134303431016529942),(1127,2312442301262406305528384630046738),(1128,120410617782426),(1129,133056612122702),(1130,14765744338),(1131,16926990841650492131688462),(1132,129207784562893),(1133,8296213649545309759541139105619982),(1134,123323051700608133906350132),(1135,19647258430245742634549270),(1136,1099011914909311159),(1137,11437373169657520209951),(1138,96722994613019821327376416),(1139,126455716888743),(1140,122407096840658888262115334),(1141,83567178948639),(1142,113812004290730),(1143,11142342363015744405542),(1144,34155069282443334821085215),(1145,120409074000029),(1146,10551929453568162258970),(1147,289712427268365160154757873716),(1148,13208413754460270772294),(1149,1982621),(1150,15839617250),(1151,36573843362462369485094944),(1152,1040450275608510671),(1153,128657491869774),(1154,708168201471936029885886365727),(1155,15772377245),(1156,127558852821031),(1157,1094504467595583690),(1158,133605831139541),(1159,133605830860978),(1160,1089990968672092328),(1161,129207382007965),(1162,1094495120404332701),(1163,129207382007995),(1164,1089990970416447585),(1165,127008761258150),(1166,8966113030801762697370),(1167,986391685037965469),(1168,1089990970416308315),(1169,1089973926376063130),(1170,96720780832567248749453344),(1171,1058448728514699406),(1172,133603280773303),(1173,1089992070801309908),(1174,1094477526137757862),(1176,8670965121224363294874),(1177,14462706746241732370438),(1178,8929070911221921120426),(1179,127008761233513),(1181,118211594469399),(1182,1094478076094898330),(1183,13097638680886774136866),(1184,8053858383),(1185,129207784521915),(1186,127007486197961),(1187,1058472920723677391),(1189,986403780672577695),(1192,123616834470152191827386402),(1193,10551929453568162258958),(1194,851283146058317978),(1195,13893156879),(1196,23878056036510077672480790),(1198,102816485294234),(1199,6715425585332478287929),(1200,120409073991837),(1201,113813011087535),(1202,1035927981598785678),(1203,1044962122311000233),(1205,69823878784447326914666650),(1206,222109201236019),(1207,7600896314764337471503),(1208,1026941125658214554),(1210,133605495554226),(1211,571996609764109550677930729494),(1213,1094498968359354550),(1214,1035946125889749142),(1215,1687696),(1216,1094498968963571890),(1217,8966135553749580988598),(1219,1089973926376104090),(1220,1040455772025569454),(1221,1040455773166624934),(1222,120407261962385),(1223,8523422700980582056135),(1224,8523413693780991590574),(1226,11031603344631304355874),(1227,1445686270402904102),(1228,1040450275608436886),(1230,120410080534685),(1233,1035927976296177703),(1234,2398328957001978265617),(1235,87421510402063),(1236,74051170959814380025741344),(1237,129207784546474),(1238,113257281757248),(1239,1687616),(1240,79172354187343),(1241,647232),(1242,6510207040),(1243,12617969311018801094687),(1244,792710509358227487),(1245,86869002543134),(1246,13825720350),(1247,125907906732129),(1248,14362001487),(1249,13825916982),(1250,126450683093071),(1251,837756402579406875),(1252,1695915),(1253,26296202859679909463449614),(1255,113260301656094),(1256,4316911943906366947368),(1258,1089973376486047912),(1259,986391134678106271),(1260,10603847710),(1261,96768768688283),(1262,103366643761311),(1263,128656686399601),(1268,98967590600768),(1269,5940567748195451150400),(1270,8486434611399444652175),(1271,8634098664021563957402),(1272,1094503917571063974),(1274,1094503917638443174),(1275,87421577068602),(1277,8929066404873380405418),(1278,121510397894811),(1280,842269349196808334),(1283,119860592648282),(1285,13825220672),(1286,6494015114102747308174),(1287,986391685037899935),(1289,1089950282312196193),(1291,103366643679391),(1293,7600878270131204579382),(1296,206716307021912),(1297,1058470170803527855),(1298,7969961829223346978968),(1299,747805852612901954708832616486),(1300,13577348635934797389872),(1301,111225640025577860217970735),(1303,1094503917571219657),(1304,133605830877365),(1305,1040455770481959054),(1306,53332287348800),(1307,968376736504078478),(1308,103366643802266),(1310,702614872478982169),(1311,127008760987814),(1312,126457662546022),(1314,98967590600824),(1315,968375087236792473),(1316,124806650757288),(1317,8412557571359201657000),(1318,13872496542763753201720),(1319,1058449279075877039),(1320,1099011914909573335),(1321,123615100178952994481725446),(1323,129207314825403),(1324,127005875372207),(1326,127008761110703),(1327,1040432681274720431),(1328,8523413693231168676009),(1329,8486430102296889712670),(1330,4464580488031405129753),(1331,8375664084311025746090),(1332,102816485359770),(1333,133605361377451),(1334,1053941280395296874),(1335,927840490828922958),(1336,8486430115490425069607),(1337,12987597757831394820128),(1338,16242262202),(1340,8486186877128538316823),(1341,69518842685763405895426071),(1342,16241868896),(1343,1035926881885814886),(1344,1035927977906790439),(1345,247616118481759394950677676038),(1346,15772377298),(1347,8043744286519219970071),(1348,240186664156269352916145717279),(1349,960671696029296936800586317853),(1350,103366643785882),(1353,770203506942509192),(1354,6863008500583537827867),(1357,133056611729438),(1359,113262180704314),(1360,113643491624268673533354039),(1361,15705260144),(1362,927841584031473721),(1363,126455515504777),(1365,65288783422209257534333078),(1367,12483190848),(1368,1053944579467083944),(1369,133056612188246),(1370,128656686399566),(1371,13873005512194010202168),(1372,15704998008),(1373,128655343992862),(1374,15705260152),(1375,126458467803238),(1376,128658297274470),(1377,128655344189494),(1378,1053944574902657067),(1379,83570400698401),(1381,711652310518341665),(1382,119859250921496),(1384,98967590600816),(1385,1035889492785487943),(1386,927825092632322126),(1389,981883686357368922),(1390,837753100084912186),(1391,846779545692659869),(1392,113262180851809),(1393,15704998000),(1394,255042247670909137507758366745),(1395,128658297012326),(1396,8523418197380820164758),(1397,8966158069548157657238),(1402,1035941171577012321),(1405,1040455771018895529),(1407,15772278943),(1408,1099011915513651410),(1409,120960977592474),(1410,1884256),(1411,102264782872600),(1413,128655343943704),(1414,119859250855952),(1415,16241524850),(1416,8486466127797655748697),(1417,12483190896),(1418,14362214489),(1419,12483231859),(1421,117660227149882),(1422,15704260667),(1423,15704997984),(1424,13208765039629923311714),(1425,12483125344),(1427,1094495120404119727),(1428,299615645461891771488432029721),(1429,86871619936289),(1431,837753100084658209),(1434,606664069832270126123268325530),(1439,102815075917981),(1443,14630608960)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568065,get4 s2568065 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568065 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3140f682670ef1 0xa54527874d0d32 0x5640ae82ab0e0e 0x1acc29481bb03a6) (w 0x1f7a0e9c725024a 0x83c2b5c2671186 0xa443a686991187 0x4940ae82ab0e0e)) (q (w 0x79c0f689270e4a 0xcc2c981650376 0x576359852903a6 0x58c0d8883913f5) (w 0x74c019892702ba 0x1acc29481bb0e6a 0x55c44189fa82bb 0x24620abc1bb0e6a))) (q (q (w 0x14a4392892700aa 0x55c48841d38d66 0x27720abc5290d66 0x19140e981570556) (w 0x14a435981bb02ba 0x1d2421e8a1282af 0x57632281570e4a 0x21820e9c2b115bd)) (q (w 0xe4192837500ce 0x1e9408080f101de 0x14bc17884eb09d2 0x49415e881f0a5a) (w 0xa52033c0cb07b2 0x2484033829b08a6 0x1ccc370865f0d66 0x55c18786050e2e)))) (q (q (q (w 0x188a033c72502ba 0x1acc0df806711f6 0x132033c7f10a52 0x47427e404d81c2) (w 0x3c6011829481df 0x82a077c26501dd 0x31440e4157811a 0x40a0aec0fd0522)) (q (w 0x574062829b0eb6 0x16da0aec1f901fa 0x6fc4ee43258562 0x10f6132824a86eb) (w 0x7dc01a87f510a1 0xe9c239849c83ef 0x182c2be44e991c6 0x14a41a683430baa))) (q (q (w 0x19c251870b0e2a 0x149c2d784e880cf 0x1e42251c565100e 0xd4c23883cd07a6) (w 0x23d406284a3136e 0x254a238c3a70cce 0x23aa1f8c09907e2 0x2cac2fc8639023a)) (q (w 0x13a61a483548947 0x13f643788350849 0x8e43ec80db01ed 0xfc31f40f7822a) (w 0xf2e1e5871c8a5f 0x115a2bec0e71605 0x1f5c35345b78376 0x1f2c08086428c0b))))) (q (q (q (q (w 0x61a311c5370f82 0x58a0c3c46b05e6 0xe4a322c19310be 0x272445d465f811a) (w 0x272447646b388a6 0x8f415781628dc3 0x1c1e0c986ed1252 0x24a415782ab14dd)) (q (w 0x95c187471782ee 0x13ac2968821057a 0x184c31981190202 0xa6406280db01c2) (w 0x95e04286b9043a 0x9402d810f0ba1 0x7e407682bd822a 0x6e41878aa711ce))) (q (q (w 0xa6c12b81a5051e 0x9540b286b90de6 0x1ebc38b821d0e0e 0xeb424b45d1843a) (w 0x29ac47486e68e0f 0x1b3c31980a90202 0xe4a373c0850ca2 0x1b9c05286e5075a)) (q (w 0x201c0b882d30a06 0x2c20c843109d6 0x3b4201852d10d6 0xc3c2cc882103f2) (w 0x1bdc3f481bf057a 0x9dc0cc819f0be6 0xa3c0e68a6f0306 0xa6c11e8257034a)))) (q (q (q (w 0x22e449680850f5e 0x91437986b90ba2 0x292440c4171843a 0x22ec0e6864504af) (w 0xaf611e8193043a 0x5c2218c4b30905 0xaf449e41718d66 0xaf610e825504b6)) (q (w 0x1f0431181010c5d 0x174637e88d28b33 0x1c92311c7810f95 0x19161e98a73074e) (w 0xa42372c3a70f25 0x174439246e78976 0x1c5e01f815c8dfb 0x18a40b68019046d))) (q (q (w 0x29d411bc4070ae2 0x174639285d10a52 0x5b2392c9970f95 0x5640b28169147e) (w 0x101c10782210ad6 0x1cd63e1816c8e67 0x7e4515844f0f85 0x1e0631485708eb7)) (q (w 0xf8c4b884ff10ad 0xb34495479385c2 0x1e4c55982e50c8a 0x39c22187450e52) (w 0x1e044c4852914ea 0x75c2948a75080e 0x1d6c0b685350ae6 0x14b43c685331096)))))) (q (q (q (q (q (w 0x1a643a6844311ca 0x1b2c3a287490ba2 0x6cc34486fc859b 0x39c39489870372) (w 0x29d4166830f0a52 0x110e1d383f6859b 0xb3425086ff11a5 0x174425c857c8ba3)) (q (w 0x1eaa2e8c52914ea 0x1cd2322c0e50fc6 0x14b4378878d0c52 0x11c43e587ed0012) (w 0x99c0d28a9b0bf6 0x101c34a89350c8a 0x1d1c2e88a750a52 0x2fc18781f90e42))) (q (q (w 0x11c616684a10e86 0x14a41a182370de1 0x12843a1872114ea 0x11c62388237859a) (w 0x11f4260832908cd 0xa4c1e683cf035a 0x297400c4329852a 0x11c4073832888cf)) (q (w 0xca62e88a750a52 0x174453a81b91269 0x1284390840708ce 0x246c0b64467859a) (w 0x1e340ed87c302ca 0x99c0d287cb0a5a 0x7e411b8695126a 0x187c0978467061e)))) (q (q (q (w 0x101c19483e307d6 0x174453a87290a52 0x1c843a38743017e 0x2a6a11bc2cd0942) (w 0x29d408a8125142e 0x128439080bf0ba2 0x1ccc3d74329859a 0x1d0c2e88a7503f2)) (q (w 0xb3425086950e8e 0x1074178843e88cf 0x122c550849f0646 0x2adc21b8a2908de) (w 0x5940078a3f02da 0x1cac203856b0492 0x14b43ae87f70e86 0x14cc42585310efa))) (q (q (w 0x12843a38267057e 0x83c3d7400f859a 0x1c842e88a75001e 0xb34250869502b2) (w 0x7b4185400f817e 0x29d4233830f001e 0xca411b80bf0ba2 0x3c10b87ae801f)) (q (w 0x3e2e88a75046e 0xe4205fc2ab1252 0x4020b6c70309ce 0x28dc38986410196) (w 0x13ac403816d14d6 0x187c09382bb0a5a 0x97413b86010562 0xa6c0bb8747125a))))) (q (q (q (q (w 0xaf404281cd14da 0xd4c363800f051e 0x85e201843082db 0x9405f816d001e) (w 0x5b4259819a82db 0x384320416d801e 0xaec29684eb0202 0x180445c8127010a)) (q (w 0x31412e82770326 0x85a11bc00f1176 0x187c11b892d02ee 0xabc15886c714da) (w 0xa6c05f800f02da 0x34a05fc00f1252 0x6ca0b6c119007e 0x3c494828f0822))) (q (q (w 0x105c0b141b382ee 0x5dc0d984830486 0x24a40e6828f125a 0x1f7459a41b3801e) (w 0x5c211bc4831252 0x185c35e863702da 0x8dc15884bd079e 0xc3c0d984030906)) (q (w 0xa3c0dc8025005a 0x59405f84a7034a 0x24b412a8929010a 0x17c2ea416d801e) (w 0xc3c0c881950df6 0xabc0f181630d7a 0x7431b870f0556 0x22ec07080e70046)))) (q (q (q (w 0x214494829b02da 0x129c007892d04aa 0x18d446f401d817e 0xa6c02fc6370d7a) (w 0x9f4070859d01ce 0x3c3e488bb018a 0x7412e80bf094e 0x6ce0dc816d810a)) (q (w 0x6640cf805b0ba9 0x18dc56d86bd134a 0x6cc18780a914d6 0x97405f84a70282) (w 0x73400e823d010a 0x3c49482b102da 0x2a612b816280b7 0x1c1a0a0cb350905))) (q (q (w 0x17dc35e8719024e 0x12f443886170df2 0xa6c007848908f2 0x1f14296419f8562) (w 0x1c6409382bb075a 0x185c37c85f70d7a 0x201c1c889c08367 0xa3435f41e38a5a)) (q (w 0x181c0f182bb0d76 0x6cc0b8810f022a 0x5040cf819b06a6 0x16c0528025005a) (w 0x97405f84a70562 0x9dc147829b010a 0x24a411e81cd0152 0x16e00e800f02da))))))) (q (q (q (q (q (q (w 0xaf20a0c03f0a19 0x5b6007805b01ce 0x1f2411a82af15b5 0xc3c0a081708337) (w 0x69431b816504ba 0x7445c81930336 0x129c35e800f00b6 0x243a0a0c16d017e)) (q (w 0x6b40bc80a90806 0x3c02d88b90326 0x49438540a9803a 0x2a431b86bd0282) (w 0x22e40c9816d0336 0x2fc253801d00b6 0x16c15e80e1001e 0x12a4363401d801e))) (q (q (w 0x1f6c453405b8d3a 0x8ca054c489090e 0x1aa435886a7026a 0x19cc11940bf8d3e) (w 0x1cac36e87430e42 0x5e418780bf0952 0x2940db808508da 0x95404f8b0b00b6)) (q (w 0x7400782531572 0x2a605484828283 0x6dc13981410806 0x27c0048b0b1572) (w 0x16c12a8085014a 0x1d0a0a0c01d001e 0x12a401981150a42 0x38c05f8113021a)))) (q (q (q (w 0x243c2018179061e 0x594127819304f6 0x3c3b2805b08da 0x2bc0a0825d003a) (w 0x124425788c8817f 0x9b414f816d86f2 0x19cc15d82bf0166 0x3c23686af0cb6)) (q (w 0x66e17580af00b6 0x2cc0e4823102d9 0x172a0b6c2bb057e 0x5b408a8131116a) (w 0x127c0cd84a90c96 0x13942d7849d1442 0x11b42b288070a6e 0x1d94071805b001e))) (q (q (w 0xd4c111413185d6 0x38c2c781310722 0x240a0825d0822 0x1d9405f825b014a) (w 0x100c20c801d001e 0x96c05280090152 0x50412e800f017e 0x10c4ce81448153)) (q (w 0x38c089810d004e 0x2a205fc01d0eca 0x2fc04280a5036e 0x2c6a054c01d015e) (w 0x2fe00483a7163a 0x27c3b2800f1086 0xd8c57484028263 0x38c0be41459302))))) (q (q (q (q (w 0x743b2800f090a 0xc3c4d381a882db 0x100c0bc80e30212 0x16bc24e84890906) (w 0x9742b2880709b2 0x96c09881650282 0x1d940548b0b013e 0xc0a084c00f003a)) (q (w 0x12c4241417d884e 0x2e405d83cf02fa 0x44c086858f004e 0x2e604f825b01c6) (w 0x2ad44f683c90225 0xb4c05c8ae705ae 0x5b41a98109071e 0x57c09881450012))) (q (q (w 0x27c13a825b1562 0x1d940548b0b04ee 0x2ae40a0801d001e 0x1a7c00240a9803a) (w 0xa0c00380eb0c96 0x41403480b50166 0x14dc3e084e50576 0x47446683910aca)) (q (w 0x192c00240b98116 0x2cc141800701d6 0x4040828069016a 0x125c2da87c109ca) (w 0x12142448ab9093a 0x22c05c8353058a 0x4743b283bb001e 0x1600e80a91576)))) (q (q (q (w 0x100c17083e311a9 0x26041b1874f0822 0x743b2800f000f 0x6dc13980048117) (w 0x16c55c8b0b08a2 0x1f2c5714005803a 0xafc0f68a59061e 0x122424e85b50a6e)) (q (w 0x22c20184850746 0x9cc002898106c6 0x3c55c805b023a 0x2c2c0548abb0eca) (w 0xd842424005803a 0x7e456240b98926 0xce2084c1e103be 0xcc01f8ab5062e))) (q (q (w 0xe1411c41318eca 0x41c0828353018a 0x144c40084d70722 0x2fc09881090a1e) (w 0x594214808508a2 0x2aec1298255148e 0x1402d8ab90152 0x297c187801d0eca)) (q (w 0x49459141098806 0x176a098c05b0bf6 0x2fa0a0c5cb0952 0x7455c83a30116) (w 0x19405d83028117 0x96c4498427002e 0x75404282d3101a 0x11442608391071e)))))) (q (q (q (q (q (w 0x23541a9836308f2 0xf4c201841105a2 0x2c7c24b829b0f22 0xafc0f685af100e) (w 0x22c24e85b50a6e 0x9dc13a8ab10262 0x3c05c825d00b6 0x1408487651572)) (q (w 0x19600e80a91576 0x130423c8313101d 0xa6c03282cb08ca 0x10443c8849707a6) (w 0x9d45588b1f0262 0x42412e805b04ee 0x2aec0028ab9001e 0x22c00e87650152))) (q (q (w 0x2b8c3de89de800b 0xc3a032c01d0eca 0x21429b880d0f96 0xf141fb828d0aee) (w 0x2b8c03283d313fa 0x1224242836308a2 0x2c7c0988403000a 0x3c084825d00b6)) (q (w 0x743b280a91576 0x24dc24c40058116 0x1dac3c8408b8b5e 0x2c7c05f806507a6) (w 0x1d944c08ab9010a 0x142418489003a 0x255c0824065801e 0x159406287c112d6)))) (q (q (q (w 0x2fc00c8391119a 0x114455c8765163e 0xb9417d86788177 0x201c3e0808b10de) (w 0x2fc00c83910aca 0x2ae405d8ab5163e 0x2a455d806508a2 0x743b289810172)) (q (w 0xd4c24184170912 0x4c40078005090e 0x1600e80a91576 0x7630784a90c3d) (w 0x4b40a0898d0ec9 0x19608a811b1576 0x54017804300b9 0x36401880f91562))) (q (q (w 0xfac08a81311576 0xc63b28065003a 0xc40a0813700b5 0x2c2c09a805a8063) (w 0x247a018cb1f0062 0x94087405d8562 0x17411c80e50532 0x10ea032c031022a)) (q (w 0x1992045c7eb094e 0x22c19285fd094e 0xc60328031056a 0x7da026c13d0099) (w 0x103446440658242 0x2e608f83c08153 0x8ca05dc0e10fc1 0x13c05d40f98766))))) (q (q (q (q (w 0xe444e8849c8177 0xa4c25e83cc8213 0x1274005888c8237 0xa62096c5ad11c6) (w 0x2d1c3634131805a 0xde4035851c82db 0x21cc05982490452 0x13941d6808d04d6)) (q (w 0x201c2d785650a4e 0x384454829882fb 0xf3a0cdc38b000a 0xa643fc802d0972) (w 0x38414c419f81ca 0x122442683908353 0xe9c2968497100e 0xad455e892504ce))) (q (q (w 0x44c0878085027a 0xa6c147802502da 0x67c45f8031001e 0x66c1a0830f000a) (w 0x66c07082928337 0x67e253873a8337 0x6a20d6c3831205 0x1a7c2a1419b8336)) (q (w 0xc841bb82f302aa 0x51c0c2827f044e 0xfdc510849d093e 0x15b42d7824b0492) (w 0xe442b288070a4e 0x218a0d4c1c9074e 0x196c43141b38c96 0x5020d9c1b30952)))) (q (q (q (w 0x12610081f30092 0x4e44ce80270215 0x1d94151801d01ba 0x1cac25486a881bb) (w 0xaec0d482be8273 0x99c1c885650a6e 0x12a434f4141874e 0x23da0dbc6dd0353)) (q (w 0xfdc176832106ee 0x1df42b9838f093a 0x14b42988535100e 0x1240d941cd874e) (w 0x73415d82bf0392 0x6dc09c800f08da 0xfdc1768a828093 0x123c4038573071e))) (q (q (w 0xaec24b852d0a6a 0x2c2c024814f01ba 0x21404680930136 0x6dc09c83530282) (w 0x2352024c3a704ce 0x1214244879107a6 0xc400783a70092 0x2b0c55c82670eca)) (q (w 0x66c58f80050336 0x2c7a024c19b00b6 0x26401883530282 0x1456180491576) (w 0xe2c05f40dd80b6 0x51c1138862817f 0x7240c28075001a 0x92c12489b70726)))))))) (q (q (q (q (q (q (q (w 0x201c15f88f512a6 0x16bc29b87c10a4e 0x2fc24b849d0b6a 0x99c06e84850912) (w 0x6dc09c8031001e 0x12455d809900b6 0x1d655c80051586 0x2fe15782ab1491)) (q (w 0x57401f86e10ded 0xc3c07383ec81bb 0xc43a580dd0283 0x1b34024864700ea) (w 0x31444840dd957a 0x2642b288cd0a6e 0x12c446a414f936e 0x18e20aec485157a))) (q (q (w 0xe9c58a86bf0e2e 0x99c335419b8716 0x37400281b389e2 0x75600284f1136a) (w 0x2a20f1c8870c55 0x127415d82f5044e 0x7e43be852d0936 0x13b4275814703de)) (q (w 0x21bc3ff88411396 0x5040fbc099007e 0x26f44d986770832 0x1224018800503aa) (w 0xcb424284870806 0x3c024807501ba 0x88e3f7844283ab 0x5ba119c12d12a5)))) (q (q (q (w 0x16b41ca850305ae 0x1fdc40384cd02a2 0x14b40a580730a36 0xa4c14d82bb1116) (w 0x254c47a803b018a 0x1ce04c827d10de 0x5020a5c0050ced 0x1d402480310336)) (q (w 0x53c35b414181ba 0x149c2d78953025a 0x23342b288070f82 0x52c04c8141136e) (w 0x9f4018800f08da 0x7541a980dd00ea 0x3740d9804913b2 0x23520a0c9b3000a))) (q (q (w 0x314581414b86a6 0x264018814b119a 0x50435c80050d06 0x52e06e86bf074e) (w 0x201c4db835312e9 0x52c1e984430ada 0xc400786bf074e 0x52e002868301ba)) (q (w 0xe520cdc41b05b5 0x1d20cdc19b00ee 0x3741d386e90afa 0x199c48241b38282) (w 0x2a940a786f306a6 0x1d401880050d0e 0x6cc0a5814101ba 0xa8c545414f8f7a))))) (q (q (q (q (w 0x24408884c303fa 0x11c08285c9012e 0x192434283350066 0xf144ba41118d1e) (w 0x15dc29b87c10222 0x1a1c346860d0886 0x3740188005001e 0xfac1e9814b0282)) (q (w 0x149c1194111829e 0xa342b286d50f82 0x27f41e289b7119a 0x1274244848506a6) (w 0xe2c018800f08da 0x2640a7807504fa 0x3740a5811104ce 0xe4c00684de8367))) (q (q (w 0x254c47a88e303f6 0x1f0429388070576 0x6cc2da85af0a6e 0xe2c018800f08da) (w 0x99c04c807504fa 0x3606e814b0222 0x238c151800b0a35 0xaec4a988f50b5a)) (q (w 0x2e29b87c10a4e 0x31419a83c51239 0x3c4a988f50066 0x53c08880750062) (w 0x854000819a8367 0x152c2d585170b3e 0xa940aa84d10992 0xaec15f8185044e)))) (q (q (q (w 0x134c29685ad11c6 0x99c04c84ed09d6 0x15942da81b30337 0x1b5432b86190016) (w 0x341d383ab0e36 0x9f4018800f08da 0x53c1f5814100ea 0x3740a5811104ce)) (q (w 0x110c0058576801b 0x3436786e90c26 0xf4c1f5811104ce 0x3c236814b029e) (w 0x37403a827d0062 0x1fec3ef400d8282 0xa8c114841b0576 0xd4c03884910022))) (q (q (w 0x121429c85590b52 0x122440b854307c2 0x1274190837705e6 0x15dc2da8443093e) (w 0xc4007846d0aca 0x18bc31581410776 0x340f1863b0c62 0x3741d380050092)) (q (w 0x1554329835080e3 0xf7c27d895109a2 0x190a088c3dd0642 0x189c22181110696) (w 0x1f7a088c63b0c62 0x44049841b0a56 0x23741a982ef0722 0x122426884850a9a)))))) (q (q (q (q (q (w 0x1df424f849d031a 0x4442b6856f100e 0x1d413e800f0546 0x50431d86270c56) (w 0xafc0e48527074e 0x18bc03885370576 0x12406e800d03c6 0x182431c8031000a)) (q (w 0x1d4024800d00ba 0x460c28108801b 0xaec15f83ab054a 0x15942da852d0336) (w 0x2c33687a909d6 0x26413380cb0b2a 0x7240c282a680e3 0x14b415d82bf044e))) (q (q (w 0x19b43d488f509d6 0x446158877b0132 0x11b403881418c3e 0x1d413e8031001e) (w 0x5b400288bf04ce 0x12400685f501ba 0x129c36e872b0cb6 0x9f4018814080e3)) (q (w 0x3740b6826700ea 0x3445f80490bea 0x129c395865b000a 0xc1c1ac83c28283) (w 0x14642ba821507b6 0x61427c81550212 0xaec15f82a3054a 0x15942b385b50a5a)))) (q (q (q (w 0x2c33687a909d6 0x1c40a080cb0b2a 0x129c32d872b0dba 0x9f4018800f08da) (w 0x3740b6826700ea 0x22fc02485f50132 0x5ba038c005001a 0x1dc1ca82d703ee)) (q (w 0xe9424882150002 0x4242d585190a02 0x61426884f909ea 0xa94275852d057e) (w 0x19b43d488f50546 0x1c3432a809900be 0x2c2da856501d2 0x16b203bc2670da6))) (q (q (w 0xe9c15a40cb8c2a 0x159404c81090283 0x99c369800b0b6a 0x52e007846d04fa) (w 0x222c01d82a310c5 0x264133814b11ae 0x52e38686d30caa 0xc3c3f28a6902c5)) (q (w 0x60c10081f30baa 0x5b413380750062 0x1242fa809901ba 0x1c43878005117e) (w 0xec4a9414f801a 0x222c296851b09d6 0x2640a982a50576 0x1cc1c6835a8307))))) (q (q (q (q (w 0x13ac3fb855b025a 0xafc01d852d14a6 0x16d42b280991082 0x31c13e82670016) (w 0x1cc0a7814a80e7 0x1dc06280c70306 0x9f4018800f08da 0x1445f826700ea)) (q (w 0x1242fa80dd02da 0x3403886d30caa 0x1de088861680e7 0x1d413e803100e6) (w 0x17d406e816d04ce 0x195400288bf0092 0x1ce00680710e1a 0x1d413e803100ed))) (q (q (w 0x17d406e816d04ce 0x195400288bf0092 0x1de00680710e1a 0x14b43fb81410259) (w 0x16d4149829b0576 0x1c436980770016 0x1445f80dd04ce 0x12400685f502da)) (q (w 0x11b4018807504fa 0x422063c0c5001e 0x14b41d582bb054a 0x272c275819b029e) (w 0x31406389531082 0x1cc38686550132 0x1dc00585b50aca 0x37413380710da6)))) (q (q (q (w 0x17d40b68005117e 0x1d413e8049001a 0x31e007846d0062 0x14b41d58011057d) (w 0x23d415284eb0336 0x31c02f866d0f52 0x3a400585650b6a 0x1b4c386807300ee)) (q (w 0x17d404c80710caa 0x3445f816d04ce 0x12403a827d01ba 0xc4007846d000a) (w 0xddc1fb82b4801b 0x12142d583630922 0x12740c6848909a2 0x11b42b685af093e))) (q (q (w 0xafc007800d0012 0x1ebc3b240118062 0x106420189810093 0x140412381d902de) (w 0x2423684f50996 0x2afa02fc00f001a 0x3c201873b1302 0x7a2038c00d0012)) (q (w 0x7cc1878aa3028a 0x254019805f0406 0x4040818085011e 0x7b400884eb0fee) (w 0xafc14d82a3054a 0x3400480310576 0x1b4c2a24011801e 0xad41fb833f07b2))))))) (q (q (q (q (q (q (w 0xd8c20188311206 0xcc24484850906 0x40c24e808f012a 0x13ac3be85730202) (w 0x4429685310a6a 0x3c00680090062 0x17e07388a28023 0x1d60808073810a)) (q (w 0x16d438680778f82 0x1cac3548a21094e 0x2440d80310022 0x15e2008c00f001a) (w 0xa843b2849706c6 0x34004803104fa 0x1dc2da40c7801e 0xd8c2428489093a))) (q (q (w 0x31c0088681117e 0x34004881b0062 0x22008c00f000a 0x1e007800d000e) (w 0x14043e5800102dd 0xa9427a80a90996 0x103417a818d0546 0x126c12482bb057e)) (q (w 0x13ac3be84d30a5a 0x1de08087a909da 0x3761cf84291079 0x243c1fe8a3302c5) (w 0x240c01f830f01ba 0x40c04280331062 0x1d9440d80310202 0x34004800f000e)))) (q (q (q (w 0x1f2c499824681bb 0x63405484cb09ea 0x23c04a840d05ea 0xa8c15f80770936) (w 0x85203bc2bb054a 0x6143d487df011e 0x16942d3851709f2 0x1dc20783730922)) (q (w 0xaec15f82a3054a 0x13ac3be84d30a5a 0x11b420c80dd09da 0x1445f8031001e) (w 0xe8c003876504fa 0x10dc55140778022 0x4c3b240dd8936 0x14c43be80dc8027))) (q (q (w 0x1c401880130576 0x3c20184830912 0x1dc00883a3000e 0x195402f864a8023) (w 0x1ea425384a9010a 0x440a386490cb6 0x34004881b0062 0x13fa008c00f000a)) (q (w 0x1c1db878b07c6 0x17b41338ac3117e 0x1400680091036 0x16640b74013801e) (w 0x132c27a80010a02 0x149c1258249030a 0x18ac039863b0c4e 0x620c846d0ff2))))) (q (q (q (q (w 0x614059806b0995 0x28412582491616 0x2aec3258843010a 0xafc0008ac30272) (w 0xa9429b84e50a4e 0x125c2da829b0546 0xe8c24480c7093a 0x260400384850806)) (q (w 0x206c018846d06c6 0x3c002800d0012 0x240a000c0130022 0x9419c805f8686) (w 0x2a8c07082990262 0x17a035c765056a 0x2a8c15a806b05c6 0x1ae00680090806))) (q (q (w 0x3c241857f0ec9 0x4400085f500d6 0x129c30b40018026 0x1d9419280118c3e) (w 0x38c1c2801c80e3 0x122424b829b0ff2 0xd8c00384850746 0x34004803100e2)) (q (w 0x2352038c013001e 0xd8c00e807387d6 0x76007800d0012 0x7402e80750c11) (w 0x122424e85b50f82 0xd8c00384850746 0x34004881b0062 0x40388013001e)))) (q (q (q (w 0xac406d82928027 0x400980110eca 0xa4a008c16d0003 0x1214259801101ce) (w 0x3c006800906c6 0x6000805b0022 0x34004836302b9 0x455e8011801e)) (q (w 0x1c5c03585f48003 0xc42598aa30906 0x1d94024816d001e 0x85a009c30f1206) (w 0x9401680131142 0x124007800d0012 0x1d9400080c50532 0x4062876507da))) (q (q (w 0x1afc07582ba8027 0x17e429b84e50166 0x12743c885b50c32 0xe8c1c280110062) (w 0xf341e988a3010a 0x314468881b0f16 0x121424480070002 0x34004801306c6)) (q (w 0x9ac585401d801e 0x1e2c00e811b1586 0x1c00888d1090a 0x4062801306c6) (w 0x1400680091036 0x8743b24001801e 0x2cbc3534005800a 0x464408926800f)))))) (q (q (q (q (q (w 0x4e4b3819d0cc5 0x8e200ec2250a35 0x1b32012c11501f6 0x78c32340318b22) (w 0x1763b186808093 0x1a5c36482670e95 0x1c644a834300d7 0x5cc41181991259)) (q (w 0x1de45b863880eb 0x17cc37b8ad51651 0x1bca063c6ef0de6 0xe3a06ec643007e) (w 0x262c56040e985ae 0x222a075c16502d2 0x67c42a40fb810a 0x99c445410982d2))) (q (q (w 0x49450b85f48223 0x46e0b68765022a 0x4b6201847f1201 0x1d9404582b10235) (w 0x240c09680ea8117 0x2a8c107876f0e4a 0x87445f816d04ce 0x415a808b157a)) (q (w 0x7aa08dc0670eca 0x1d940dc812d80a6 0x2a8c0b2805f0263 0x17e08d830f056a) (w 0x1fdc29681b905cd 0x46c187805f0fbe 0x5b455e82670116 0x410e88bf041e)))) (q (q (q (w 0x17e15a876500ce 0x155c296808509b5 0x99c201847f0f96 0xc3c5518abd01d6) (w 0x87445f820f0262 0xad4045816d02ca 0x6b403387650002 0x42445f40eb856a)) (q (w 0x1d940338001043a 0x1fdc2d784688213 0x2af43ef856b04ce 0x3ac0b6808b1546) (w 0x22fc15a805f0746 0x1d94033820f043a 0xd9c1e8405f8002 0x2b4c379408b879e))) (q (q (w 0x1a4c04c863e81d7 0x1a0425286988237 0x56c0af89d48263 0x12ac355413982c2) (w 0x4ac2eb41418e1e 0x4ae1c086190d7e 0x2b920a2c31b1229 0x1f5c003411f823e)) (q (w 0x1e1ab8acd026a 0x46a0a5c1cd0575 0xe441c789b71436 0x1bda08dc38f14c6) (w 0x53e1a186ef1452 0x576514858311f1 0x5be2f282730c8d 0x5ce16b80991159))))) (q (q (q (q (w 0x2f20c1c23b0f1d 0x205ec0c1047e 0xa8435c4185841e 0x2a54345418d8c26) (w 0x66e3dd87848333 0x20cfc12f0e4d 0xe720d6c00f0436 0x17ba0d9c35f076a)) (q (w 0x7262f185f9025e 0x18e2093c1270c31 0x1e8a0e6c68d0cda 0x10c3af41d588a6) (w 0x78e0f689b883b3 0x77a0f4c0230709 0x1364187816903c6 0x128c2b28045002e))) (q (q (w 0x2641f883950fb2 0x1a0a00bc01b0066 0x4a400b801b8032 0x1afc20c838b0c5e) (w 0xb4c1f8801a802f 0x5c02387d91182 0xd4c01383e50d7e 0x1b0c019802303d2)) (q (w 0x5e20c81d90c5e 0x20041c78a350d7d 0x5c434e870109da 0x230416983f10d06) (w 0xcc1968047022e 0x5c30881d90c5e 0x6e01383d106a6 0x8e406483090b65)))) (q (q (q (w 0x24404b84cf0a9e 0x193435b80c910ce 0x78e308862f0776 0x4a40f182050d39) (w 0xf441a9801b0d72 0x7642258033004e 0x8c00b84190716 0x1b142008880802f)) (q (w 0x8c2af4017802e 0x1d4200bc0170d76 0x11c3af401b808e 0xb8c18c89628253) (w 0xdec51782d083c7 0x7de1d3838e83d3 0xd62ee80350c85 0x19a002c00500cd))) (q (q (w 0x7f620b841111c2 0x524354869f00d9 0x136440f81dd0506 0xfdc2bb87c10206) (w 0x81614482808403 0x1c8c31c86a706da 0x2c6c1028b14842b 0x224c10a87ad0402)) (q (w 0x191a100c30f0066 0x15cc22186b506da 0x2ac2102c1dd0a26 0x101210bc15b02be) (w 0xc542b889430f0a 0x89e359800f00ce 0x89c119c0190c09 0x8c3cf808a846b))))))))) (q (q (q (q (q (q (q (q (w 0x8de18b887f05f2 0x101411b83e30f79 0x89c00781390ece 0x2c7c4a280188273) (w 0x1ef418b822707c6 0x8541008204846f 0xf4c1f5801b064e 0xc3c02880470066)) (q (w 0x228c00dc00900a6 0x8dc43f8023002e 0x4e609c82270f7a 0x57c20a84551561) (w 0x4e40b0841102b6 0x1209cc227062e 0x8ca100c1390ece 0x1403382010802))) (q (q (w 0xe5209cc2270272 0x7e41a9846b112e 0x10d4004830f0902 0x262c52c82d306de) (w 0x5dc57d89f113ea 0x214200855d02c6 0x19c0a083570272 0x143d9846308ba)) (q (w 0x4e61138233044e 0x4e411a83191215 0x6a09cc067000a 0x21fc17c801707e6) (w 0x1ef418a85e907c6 0x22a00dc139044e 0x6c202894708a6 0x6e09c83150ece)))) (q (q (q (w 0x85c00d82370271 0x6c00780010432 0x14c2ec401b844e 0x20b40e0877480a7) (w 0x10b40d08a3e8117 0xc040d184488273 0x68e25586168343 0x149c15f80cb12a5)) (q (w 0x26da065c5370f82 0x42a065c0cb0aca 0x25ea06ac0d50086 0x2552085c9890732) (w 0x70651c80bb0372 0x1c9a06ac13b01a9 0x4ee34685f914ca 0x3a100c2b10f91))) (q (q (w 0x81629f86f50c16 0x85616b83a70725 0x81658782050e91 0x197a10cc32308bd) (w 0x6c1104227875a 0x8ce0e88a668443 0xa4202ac0550865 0x5e40f28a5f0466)) (q (w 0x66e171819a8467 0x35211ac9f10409 0xfec0e442378156 0x72619985f91596) (w 0x4ea11dc9810409 0x268c38f8723086e 0x23434b413b8e4e 0x6240ef423d8c06))))) (q (q (q (q (w 0x13b426981670b5a 0xd520c4c4ef0a22 0x81211fc50f1002 0xfe423a8243890e) (w 0x7440d7424f86a6 0x1a244ae8295148a 0x1141a341af88a6 0x1160d786f703d6)) (q (w 0x25f423f80111579 0xda008c1af010a 0x227400840379016 0x48401b80990e12) (w 0x191c14c820f0dee 0x1a6c39c895d0176 0x17840f3802702ca 0x22ec0bf81910762))) (q (q (w 0x4636681af008a 0x7fc007403780ce 0x460088405006e 0x1d0a01bc1c90bdd) (w 0x20b410240458ad2 0x5fe1b182048243 0x8120d7c21b0409 0x120410241c98906)) (q (w 0x79e200820483a3 0x8120f5c46d080d 0xd7c102421b88fe 0x9561b0820484a7) (w 0x81210ec21d0409 0x11b42024257913a 0x9b6486820484b7 0x81213ac7890409)))) (q (q (q (w 0xfcc10242779216 0xa064c1820484f7 0x812144c46d130d 0x163c102428f94a2) (w 0xa4e47082048523 0x81214fc7c90409 0x25ec10242a5925a 0xb2e5358204854f)) (q (w 0x812166c8bd0409 0x228c10242db85fe 0xb96338820485c7 0x812173c55d0409) (w 0x1dd410242ef9462 0xbd61b7820485e3 0x81217dcaeb0409 0x210c10242ff9602))) (q (q (w 0xc0e2368a7c8603 0x81209fc13f0409 0x11b42054307964e 0xf601e82048613) (w 0x812185c5cd0409 0x22ec10243138656 0xc9e4fa8204864b 0x8120b8c1710409)) (q (w 0x24a410242bd857a 0xcae23689228653 0x3a033c46d00cd 0x206c102400f88da) (w 0x4c623681308667 0x81219cc46d11f5 0x227c1024145828a 0x1d603a82048683)))))) (q (q (q (q (q (w 0x812045c08b0409 0x7a410242018402 0x5e00b820483d3 0x812085c10b0409) (w 0x6cc102434788f6 0x88623682208367 0x1e5a102c5470409 0x1ac21a8c5c704ce)) (q (w 0x22640e043558f9e 0x384030828902fe 0x17c04589648383 0x13c0dc82890382) (w 0x58a030c0e100c2 0x25920e0c209040e 0x1c620dec04f037a 0xdaa1adc70b074e))) (q (q (w 0x1f34341435f8696 0x67c31243618cea 0x4dc586419f8d9a 0x1a9a1b1c3570c0a) (w 0xd9e34e860f025e 0x92c03782290995 0x263c4c4406f848e 0xdb61f5806686d7)) (q (w 0x1afa093c135024d 0x49e01b8127147a 0x13c0d3436d86da 0x18720bdc15902f6) (w 0x69e38f86c5025e 0x95a1b7c3171385 0xdbe4e1836f08a6 0x1ba2144c0e10511)))) (q (q (q (w 0x22c40f543738f32 0x65a1bcc17914ba 0xde4144405580aa 0x99c15d4197861e) (w 0xde609e897e8513 0xa221bdc061061d 0x7f40a042238446 0x1054208887483fb)) (q (w 0xe06398871d137e 0xa2c08a8a170795 0x5a439c84570ad6 0x83c1878a7f03f2) (w 0xccc2db86910f2a 0xe04033814103fa 0x56c4f484150822 0x506398815f02c2))) (q (q (w 0x1bb418780e51055 0x3a404281690c7a 0x201c124824711c6 0x127c2da85af0a4e) (w 0x1ce44af8123086e 0x5840af881513d2 0x1cc453f869102b6 0x20141478001041e)) (q (w 0x22641a9815b02be 0x104420b800f0526 0x3a60b08141042e 0x5443fb890900dd) (w 0x125c0a5852d02a6 0xacc30d812f0512 0x196420984090536 0x1cb4254871d0db2))))) (q (q (q (q (w 0x1a4444c8353102a 0x27a44af873901d2 0x58409182170526 0x201420b800f051e) (w 0x56c0af84110282 0xf1c51c83e880df 0xa4c074806f0982 0x201400782171132)) (q (w 0x56c20881610282 0x1be20a8413082e 0x1b22074c85d0721 0xe540044123824a) (w 0x52e00d80ac8283 0x52e0a583990481 0xa5455e829b0221 0x22fc3b2816d041e))) (q (q (w 0xac00d80850002 0xcd418b8319005a 0x5020a8c14b00a2 0xd4c04282d30732) (w 0xee20a9c5630283 0x54408a814b00a2 0x1bc168414b8736 0x56e037878a82a3)) (q (w 0x58a0afc06f07c5 0x1bc407416180de 0x7f6037896a82c7 0xa4210bc06f1495) (w 0x1bc171424180de 0xa46037830a8517 0x7a205dc06f0175 0x1bc0e041e980de)))) (q (q (q (w 0x1be037836a8383 0x7ee368809903f5 0x5420fbc1f70da1 0x10d445742939236) (w 0xb4609286d48567 0x45414d8a170c62 0x1adc0fc87cb0572 0xbec0fb42e38dbe)) (q (w 0xb1416083430d9e 0x21436a86e30dbe 0x83c3fb88070492 0x7dc29682e283ef) (w 0x3c37186b704ce 0x1f7c37142e38002 0x5a4211858b0a4e 0xb1c16082e30db6))) (q (q (w 0x112c000820f0d6e 0xb1c160887685c7 0xc2e42c87de85f7 0x1b3a199c19b0d9d) (w 0x7741a1803310fe 0x45415f852d0f1a 0x7e45078a17034a 0x1b3c4a386da86d7)) (q (w 0x1d7421281fb05f6 0xafc2968551100e 0x1b541b5863105a2 0x7e416182c100ce) (w 0xb4637182670dbe 0xb04212833303f5 0x1b6c40385510586 0x18c2199c75d05f6))))))) (q (q (q (q (q (q (w 0x11dc10783330bbe 0xdae2d182c5058e 0xcbc07e82210d9d 0x44c0868033022a) (w 0x19c16182c101ca 0x3f4199863081fb 0xdac2398249010a 0xae429687f70aa2)) (q (w 0x99c168829b0556 0x1adc36f81f90dc6 0x3f633482e30dba 0x1fcc3e1829b10b5) (w 0x162c29b84d90a4e 0xb1c160816911f2 0x88613386df03f2 0x132421a82310b61))) (q (q (w 0x1b5c0b28167064e 0x28320b3c6df0c9e 0x173c19383e90322 0x212c2358059086a) (w 0xc2c0ef85230066 0x79c36f81f9048a 0x1b6c090845d022a 0x233a0c8c6690442)) (q (w 0x134c2cb824703ea 0x59c0c8850f0f1a 0x4840d5845d0a0e 0x193c36b81a5038a) (w 0x1b7c0fc827d0006 0x1b7411086db04ce 0x2aaa001c29b0cd2 0xc9c1f485f10326)))) (q (q (q (w 0x127421a83a30162 0x83c0e484890936 0x9141258247010a 0x134c3be811503ce) (w 0x127c1fa86d482cf 0x59c0b28327086a 0x17c20c8c50f0efa 0x83c06082490162)) (q (w 0xe8c17f81c90282 0x200424d849f0912 0x4540f3877d09a6 0x16403185ce8163) (w 0xc9c51f81a1033a 0x76c0ee81650066 0x1b7c0fc80030322 0x88436d81e704ce))) (q (q (w 0x45436e86690dc6 0x10d40d080b08007 0x59411a83270272 0xc15c853102ce) (w 0x79c13386df03f2 0x19a437182210db6 0x7dc0e440038dba 0x79c371849b0912)) (q (w 0x48437381c880b3 0x23bc12381a5041e 0x16421a832702ca 0x14c43c687f70efa) (w 0x79c00182bf0a5a 0x1b8c13382210db6 0x1b7436f86b703f2 0xe07e866905c6))))) (q (q (q (q (w 0x1a7a02cc3430da9 0x2c60018063894a 0xb041c783a70da9 0x1b7a07ec6d1058a) (w 0x79c3d3405980b2 0x12ac36d86d30273 0x6a405882fb0dba 0x1b3c001869f0cd2)) (q (w 0x59e2b087b900b2 0x1b4a0c8c1e71321 0xd3425585cf1196 0x1a7c36f81a90dba) (w 0x1b5402c86cf0006 0x58c17c827a833b 0x1b4c0edc17f062a 0x1b740fd81f58956))) (q (q (w 0x18c40d480b102ce 0x1a7c02c86cf033a 0x7d434f40038006 0x2c6001824500a6) (w 0x6dc001824500a5 0x20dc07e40b18162 0xb1c16086e311f2 0x2c605886db0dbe)) (q (w 0x3c03383151445 0x2c412d80630006 0x2c602c86ce80c7 0x78c184406380c6) (w 0x1a7c02c86cf062a 0xc252800f00ce 0x4c0b0405980c6 0x79c0dd82e5036a)))) (q (q (q (w 0x12ac0ff86d28027 0xc0f380130d3e 0xc21580b081fb 0x3f436e84a70da6) (w 0xa02001c06300b2 0x1b3a02cc1e70026 0xc34283430036 0x2972001c6df0daa)) (q (w 0xd0c181406383ce 0xfdc239851e8163 0x2c458940fd8f22 0x38c4d340b1863e) (w 0x228412d416780ce 0xc3c4b783150f4e 0xcc252800f00ce 0x6a62978a70833b))) (q (q (w 0x7fc12d88a10161 0x19c18d8033033a 0x2b7407e419d801e 0xdb4098826b0606) (w 0x1f740428b0707a6 0x38c0b380a10b72 0x3c0338b17033a 0x245a07ec033094a)) (q (w 0x3f40df80e71262 0x3f600780670636 0x249c500895d02c1 0x21fc50541318376) (w 0x67618a825682cf 0x23d4126801d0b59 0x7600187c10a4e 0x23da0dbc00306bd)))))) (q (q (q (q (q (w 0x78e00183d707aa 0x79c19382b30391 0x92c10781650002 0x7d6269877d0492) (w 0xa2c452802b02c5 0x7ee02f81f782fe 0x7fe0a881e91331 0x11844d5802d04ed)) (q (w 0x7ec0f3826d03fe 0x7ee1df83f6805b 0x23d401980c50261 0x202408041ff92a6) (w 0x49406542218492 0xd544e388de8197 0x1ecc3a5814504e6 0x4763648643023a))) (q (q (w 0xc6c48b81bf1261 0x8d60338b1301ce 0x4740df808b045d 0x180c0528085046a) (w 0x87457140a38146 0x22ca08ec00f0002 0x28c016821d04b2 0x6c016835d023a)) (q (w 0x47411a811d0146 0xbc442981808147 0x8c073802b00ce 0x60605181bf0532) (w 0xc6c14b84bf08b1 0x19c0df80e7122e 0x11141518288846b 0x14f42a084f707fe)))) (q (q (q (w 0x7cc0f781ab0a12 0x144429681df03c2 0x13b427784eb0b0a 0x182c01a42598f4a) (w 0x1cf42c4825901ba 0x8e42c982f1061e 0x36c011802b0c42 0x177c32186c90532)) (q (w 0x19740bf8715037e 0x112c05186970e5e 0x182c06e403584fa 0x162403282590bba) (w 0x188411c8593061e 0x1ac36480db0046 0x295c32187150532 0x1cbc32e85df037e))) (q (q (w 0x9f422580a30d2e 0x90c0f3873d006a 0xd60c08235006a 0x162c293806b048d) (w 0x162419882d30846 0x1cf402983f9061e 0x83c18c82f11286 0x28c34b8067006a)) (q (w 0x22220c0caa3037e 0x18603085d30472 0xc141ba84250c85 0x74447e89430976) (w 0xc3c2c4842307f2 0x154c3dc852d00c2 0x21412485230fee 0x1bcc051869712fa))))) (q (q (q (q (w 0x19c0c08035041e 0x186364873d1546 0x154c197811301b9 0xc1418785c10a46) (w 0x220443d894310a6 0x1ac030821b0732 0x83c37980a30d92 0x1d2c1698aa3006a)) (q (w 0x21b2030c0670302 0x44e0e98375075e 0x79c230826d00dd 0x180a037c0130242) (w 0x3bc2ee81ed0052 0x190c06e806503be 0x1fdc288852d0226 0x1ac01085c10a46))) (q (q (w 0x22044a181610e96 0x16243648697036a 0x86051806f061e 0x29c46b80b701ed) (w 0x1b24089864301ba 0x21412687f70a5a 0x1ac03785890d2e 0x8410d897d0736)) (q (w 0x1bc0d7820f061e 0x3c2010c0a3006a 0x84429802700f2 0x6040378061007a) (w 0x28c5518067037e 0xa611880a88043 0xd632181250e45 0x12741fb822903c5)))) (q (q (q (w 0x13ac176877d0ada 0x23d42df866d09da 0x1cbc364806b024a 0x78a01ec74b0d2e) (w 0x127c1fb822905e6 0x13ac3be856d093a 0x186080822109da 0x133a010c0210f65)) (q (w 0xc1f040658006 0x1e600182c880df 0x332051c003098d 0xc11640b78006) (w 0x3be0018504819b 0x1b2078c0030a35 0xc07c406d8006 0x3e600188da81ef))) (q (q (w 0xd3a089c0030315 0xc19e41818006 0xe001800a8317 0x222a005c0e70515) (w 0x2b1c107829b04ca 0x2844eb8a0f0c06 0x2c04287230d92 0x39c16583250d2e)) (q (w 0x25740e08306836b 0xe6c16984fd061e 0x29c1a2815b0bba 0x1bcc0da8643006a) (w 0xb2c1828317064a 0x2c1e888d1010a 0x5fc364872301ce 0x3841f7400b8042)))))))) (q (q (q (q (q (w 0xd60df808a8043 0x1312045c3a9023d 0xfac08b40238046 0x11c0288317079e) (w 0x1d9c0074117898a 0x1e1418b825704b6 0x13cc31c411f862e 0x20c1c38495051a)) (q (w 0xcc0fe82e905fa 0x6c0568009022e 0xd4c08f84c500a2 0xfac0af83d106fa) (w 0x50c1988317079e 0x1314028804707d6 0x8e0118317079e 0xa9a023c17f0799))) (q (q (w 0x48c321408383ce 0x1a74092862c822f 0xb5c1d48388823f 0x50e04288468247) (w 0x22d204ec0a30139 0x15220afc27d13ee 0xf9c38f41b58146 0x47e08f86a68383)) (q (w 0x18b20e8c3690c09 0x1c8a08cc60f0232 0x94c1cd4117822e 0xce41f5804683a7) (w 0x128c003812701b2 0x3540d18366800f 0xd5c302812f06c6 0x1e00380a10602)))) (q (q (q (w 0x1c19c84a506cd 0x129408c8aae800f 0x51433240d58672 0x8e408f81d10952) (w 0x3d2003c00701aa 0x2a3203fc07f0552 0x8e400382ad01b6 0x3d614a800681b3)) (q (w 0x3d411c82b1000d 0x2a4c003823901b6 0x36c03f8161002a 0x8e42518007022a) (w 0x1f6401780d90fb2 0x8408640158472 0x49c09580a102be 0x1fe0038015022a))) (q (q (w 0x1fc41d83fb0265 0xe82003c007002a 0xb200ac39f072e 0x1e426a407f810a) (w 0x1f403d82f70642 0x2d41fb8873093e 0x138c2b985af0166 0x83c12485250fee)) (q (w 0xecc1358001001e 0x934107824e80f3 0xc3a03dc1690ee6 0x4c4187407d90de) (w 0x1f60ff807c8167 0xc3a009c013061d 0x14b408940b59112 0x1c2a06cc4e309ae))))) (q (q (q (q (w 0x1d8444440f58f0e 0x51c0f0411383fe 0xd0c44a41198292 0x4c604c89c2825f) (w 0x16020a2c67d12a5 0x220afc3ff00ca 0x68e0428099005a 0x213a0e8c19b1635)) (q (w 0x15bc0fd41e18036 0x7440d181f500c2 0x1ad4340805d0d4e 0x19c0f0884f0d52) (w 0xa0c14440618956 0x199c0fa81010a62 0x66c004835b03a3 0x99c38a86a50346))) (q (q (w 0x784030868b0e32 0x1861ab8067109e 0x12ac03080ff023d 0x18603080ff0e7e) (w 0x5840d284630241 0xb9c0b2817711de 0x11041bb844282ef 0xa2414188f48337)) (q (w 0x7d40f0c53109da 0x9b414841e384ce 0x7f648389c683f7 0x66c3d841ff81fe) (w 0xcfc19d877d0ada 0x7fc08184ed09d6 0x106413784f50b1a 0x7ec00483a7007e)))) (q (q (q (w 0x19740f3888f03d2 0x66e0f781f30e5e 0x127c15d829d0151 0x13ac19f877d0a5a) (w 0x66c0fe810309da 0x23c42e2865d03de 0x7a40fd8009074e 0x79c20c80ff111e)) (q (w 0x18c187803f00c2 0x2a633d80b11282 0x1ac04183530195 0xa0400483a70d2e) (w 0x25041a1806103ce 0xc3a054c0b10152 0x32e391806311e2 0x68c0fa81e10011))) (w 0x32c34684f10502 0x18433d80a90e4e 0x54c0b103ce 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1917106),(1,71946777681974601931646337049015083037),(2,15705260215),(3,1761313),(4,1753174),(5,118210050277488),(6,15704932439),(7,1917043),(8,8486344543255389225080),(9,1058472918575366190),(10,968387732626915470),(11,1058466318552809536),(12,15436537953),(13,1695927),(14,71946777681972486200700469567958466566),(15,1058472916629209118),(16,102814739865633),(17,1794255),(18,8117414156033902870561),(20,2373319253934111589751169952874530),(22,127008022642802),(24,10604183585),(26,129208119943282),(27,10200817688),(30,3691680832047063111296943720226842),(34,128658296356969),(35,990912328974418034),(36,100066161795102),(38,842269348257276049),(41,1035941726299537583),(42,8523413693229088161951),(44,71032915284528045936205938),(45,15704997952),(46,102266795671609),(47,15705260247),(48,127008224264223),(49,1058472918307430514),(50,224852409729030),(51,1785971),(52,708186330525489717430808944659),(53,12214730809),(54,8782530966035846037480816169443342),(55,30226576990133590396829724),(56,113261912268857),(57,14698561693),(58,8670811988390866919538),(59,927828391099752463),(60,4746383458970722347661785047441430),(61,7261870192064704909931283600498710),(62,5801351034983334026245465115451414),(63,127008022347799),(65,8671010161618616500338),(67,113647623771502378138214455),(69,31133418915283602346598425),(78,25993897523210070901538822),(81,216056316706822),(84,581901641531107745371525480479),(88,13825949811),(89,1058448727105191982),(90,96722736381093845670412320),(91,15089702383366206349318),(92,436899197472727065),(93,102816418226335),(94,7969808679346279465096),(95,124807254859944),(99,569514683359232170312969084960),(102,930967483754975380807849967688),(104,981886980864598043),(105,14206428078128464511811598),(106,102265185525793),(108,583992998906572183929797398953587219046422),(110,927828392173494287),(116,36573843362474465589395478),(117,1035941171509780551),(118,19647258394225192691089440),(119,14942074387581001416719),(120,4206118886174890352646),(121,119860660486160),(122,981886979790856219),(123,20106885910746344471045829746059583510),(124,1012721392360838498943123038222),(125,45639348037428601246072864),(126,14429347855),(132,1053968771272007719),(133,571996610391591634844800704626),(136,36572404390318332344270870),(137,4766829299326549916224033975959583),(139,10604118049),(140,166029410197518),(141,846820507706706249576388157522),(142,15704973424),(143,102265185058849),(144,1062978720179241074),(145,255044967754003262176997089294),(147,10470228001),(148,13892706368),(149,10470162465),(150,113811198918822),(151,927841586380546105),(152,927841584635174935),(153,10201727009),(156,1058472920723611762),(157,8486322012607902048303),(159,118211795632242),(160,188030649950359),(161,57127316186261854995341326),(162,26296202859673312393682958),(165,972895730905170071),(167,111229661834623443360555056),(168,14228750536),(169,235859405758615),(170,14905419600110310195234),(171,279800745413397015364444094489),(173,119311441690777),(174,36574175493948582075613232),(175,4206335084794386464774),(176,12081004712),(177,120410617757896),(179,1058466318485561408),(182,15705260096),(183,711652308370792478),(184,102816619053134),(185,257522661221303457866307723295),(187,6125869601943486940000902529425455),(189,8670789469293285531807),(190,849263441162063704976221536281),(191,120410953375858),(192,30226687643573136355033104),(193,931000430673260010152024014902),(194,1916979),(195,61146921975065661993044060364001869858),(196,86743637538542289527496718),(197,1837530777085706319),(198,927827290380279867),(199,129207314407581),(200,71032915266509249380204658),(203,1040434328931033134),(204,8043618185727237677083),(206,8670956121173276180594),(207,10469965857),(208,1908873),(209,1040394189776609303),(211,126454307012641),(212,569514684466311547505743290383),(213,1342130966965354539),(214,15705006261),(215,102816485367922),(216,129207784300717),(217,968391028141899890),(218,179772432990214),(219,279804675603032996262539829282),(222,1058472368484507807),(224,126454441230369),(228,134155586650226),(230,450657930411919904025178538010),(231,1040455772025569327),(232,2575900786039667777181049697201738000057491478),(233,972895731307823218),(234,13892837526),(236,10671480896),(237,1058466323385409650),(241,38383912832128113174204519543524810774),(243,129208120270962),(244,1058472920589369458),(245,15705333875),(250,127247965455200005283831830),(251,120410952876146),(256,842273747042017394),(258,8671010163818981802098),(261,279794095952431733781381193750),(264,129207314800655),(265,123617129618052973334986786),(266,103367622153040725921095702),(267,842273747646120104),(268,32947139744630824428175394),(269,124808731189362),(270,102816619585650),(272,16926990841650492131721238),(273,299610809352780439751368302624),(275,12618117929805699014681),(279,15436537968),(281,69823841746828046554751146),(283,7896026206101581267089),(284,10604478497),(285,1017933926738837618),(286,819738702582046743),(287,50346599676158378974776458692735975430),(288,120409946275954),(298,120410819158130),(299,986406529451376754),(301,15436898419),(310,124259244089458),(314,1058473471284658290),(316,12416630957),(320,8338914727845095194738),(324,11806461178467179749408),(325,986406526230118514),(327,1099002568590942322),(329,1040455772965273766),(335,846779546565165170),(338,842274297670320242),(346,15705260128),(350,842273745968218226),(358,986407080079573106),(359,14564376781),(364,12027664488512367419398),(365,1049459124130234482),(367,129207784308911),(371,1058472918307479666),(375,124257096343666),(378,9039972078437486870642),(384,986406526565662834),(385,12483190880),(391,1425454),(393,1042382087290659613793833115686),(398,968361341327909006),(402,842273747041992818),(403,1058473471284396146),(404,103366643867762),(405,842273197286178931),(416,8486344547653704138866),(419,1058466321506164850),(424,981886985562497081),(427,14631256128),(432,12214255649),(433,119859250855969),(439,986406528108871734),(441,963883580156223566),(444,113260503490713),(445,118210050646062),(447,113260301656097),(450,120410617389210),(451,963870386419859479),(471,85769423691809),(500,8560329705972183711912),(511,194621209395299),(513,15705358563),(528,36573843430029008950460454),(542,11437274089914821189654),(545,12987052816778924843040),(550,129206509478058),(593,10604445729),(598,1837531327244222522),(613,2312442300355490579888528234397714),(617,3449143),(619,3514655),(620,3547439),(624,3449113),(628,465525055382620086458389188403702951755782),(629,3383583),(632,12214599737),(648,3481903),(650,4665484102188652763256395961466894),(656,34154552733070276633559054),(659,3547447),(667,3547457),(669,14508844018487257410486286),(697,3514721),(701,11806208973589243494429),(706,3449191),(707,1400676665629884454),(708,1035927977369919527),(717,7896026206101379940494),(726,11437373169657520111647),(731,1062978719843836079),(732,129207382007967),(733,819740898450939932),(734,299615645461891771489036132384),(737,96722588789153246367678496),(751,129205167079583),(755,1058470167984726170),(758,12215058489),(762,128657491476510),(763,128657491427352),(770,14631256160),(771,14362542169),(773,15772278929),(785,299616552525263421529146122272),(817,1040428282691272873),(818,128653464518689),(822,26296202859679909463449626),(823,113261912268854),(826,12215115830),(829,12482895930),(831,1058448728716075162),(849,963872582959571002),(882,113643491678320666228826199),(914,279794095989347741577211330592),(927,119857371365409),(936,9664077871),(937,113257751650401),(938,13825409137),(939,1687672),(940,983119),(942,3383655),(943,1179712),(946,15705260218),(947,15772434639),(948,15839617231),(950,126451421356128),(952,10201464921),(955,2941215),(956,19647110820264355939172366),(958,3449209),(959,8053989455),(961,14508844018487257410519054),(966,3383599),(967,113647513365766309310562358),(971,14631256184),(973,119859250970654),(974,36573843362457421347078166),(976,13893189647),(979,129207784661199),(980,16926990787607296603275286),(983,12617998514),(985,14631256176),(986,126458468450406),(987,36574286084320138245832736),(991,129206509478030),(992,3547423),(993,11142297321521979711530),(995,14631256171),(997,11806425149669892284448),(999,85769423659067),(1000,13892698183),(1001,13892116495),(1002,14630649915),(1004,10604380193),(1007,11437526296992653131814),(1011,19647258394216945615552526),(1014,279798327561762288056119066655),(1017,11806425149670160793647),(1019,3383607),(1021,2629943),(1022,1400667868462891030),(1023,195611453197918226425913270294),(1024,3449175),(1025,2810143),(1027,3383639),(1029,1292563332980850710),(1032,117659958714422),(1033,11806735945873540644896),(1040,11806425149670160719904),(1042,96217939001494),(1043,102816082550934),(1044,1062978718233223343),(1047,19647258394225192422604814),(1049,118211393167502),(1051,2941271),(1055,13825949754),(1056,19647110820264355939139598),(1058,7600878300365559554063),(1060,14508844000472858901004302),(1061,3481969),(1065,8671005645374336917646),(1066,8486484158686758821927),(1074,6862832853051513225232),(1076,128649974456375),(1079,10551893420373096783894),(1083,13208332681418425950255),(1084,102815948423322),(1085,15772434587),(1086,1058466322848006215),(1087,129207314800782),(1090,13872496541113814548536),(1093,19647258430258388293386262),(1095,129207784661197),(1098,113261912113209),(1101,972895730905194646),(1106,118211594494102),(1109,3023159),(1110,31435871654542306642878486),(1112,129204361674911),(1114,87971601793169),(1119,128657491673142),(1121,54103894832584708849975328),(1122,19647110851799450076315670),(1123,6715263390866586460175),(1130,14765744338),(1131,16926990841650492131688462),(1132,129207784562893),(1135,19647258430245742634549270),(1137,11437373169657520209951),(1143,11142342363015744405542),(1145,120409074000029),(1146,10551929453568162258970),(1150,15839617250),(1151,36573843362462369485094944),(1153,128657491869774),(1155,15772377245),(1161,129207382007965),(1163,129207382007995),(1165,127008761258150),(1181,118211594469399),(1183,13097638680886774136866),(1189,986403780672577695),(1193,10551929453568162258958),(1196,23878056036510077672480790),(1200,120409073991837),(1206,222109201236019),(1211,571996609764109550677930729494),(1215,1687696),(1226,11031603344631304355874),(1230,120410080534685),(1233,1035927976296177703),(1236,74051170959814380025741344),(1237,129207784546474),(1238,113257281757248),(1239,1687616),(1240,79172354187343),(1243,12617969311018801094687),(1245,86869002543134),(1246,13825720350),(1249,13825916982),(1250,126450683093071),(1253,26296202859679909463449614),(1255,113260301656094),(1261,96768768688283),(1269,5940567748195451150400),(1271,8634098664021563957402),(1275,87421577068602),(1283,119860592648282),(1285,13825220672),(1287,986391685037899935),(1291,103366643679391),(1298,7969961829223346978968),(1299,747805852612901954708832616486),(1300,13577348635934797389872),(1301,111225640025577860217970735),(1308,103366643802266),(1311,127008760987814),(1312,126457662546022),(1318,13872496542763753201720),(1319,1058449279075877039),(1326,127008761110703),(1328,8523413693231168676009),(1330,4464580488031405129753),(1335,927840490828922958),(1336,8486430115490425069607),(1340,8486186877128538316823),(1341,69518842685763405895426071),(1344,1035927977906790439),(1346,15772377298),(1347,8043744286519219970071),(1348,240186664156269352916145717279),(1359,113262180704314),(1360,113643491624268673533354039),(1361,15705260144),(1362,927841584031473721),(1367,12483190848),(1370,128656686399566),(1372,15704998008),(1374,15705260152),(1377,128655344189494),(1384,98967590600816),(1392,113262180851809),(1393,15704998000),(1402,1035941171577012321),(1407,15772278943),(1410,1884256),(1414,119859250855952),(1416,8486466127797655748697),(1418,14362214489),(1423,15704997984),(1424,13208765039629923311714),(1439,102815075917981)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2568065 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x944193887b05b5 0x32e0f3802d0476 0x8120c6c9070319 0x170c296878d02ee) (w 0x18c18786f3031a 0x2a403086a10196 0xe9c0e840638162 0x225414081a30012)) (q (w 0x1ba437980630d0e 0x79c05486a10dee 0x182031c0610162 0x2abc031c0630046) (w 0x32e03189ae8153 0xc5405480170669 0x18e03080630196 0x14c2054c2550105))) (q (q (w 0x5de14480cb83ea 0x18448983eb0471 0x18e03180ff0472 0x18c55c418d801e) (w 0x2ad41a1811c8337 0x4760318b1f00c6 0x47e08f84a90cc9 0x78a0e8c0950209)) (q (w 0xa2c00441e18132 0x884141817683c7 0x4016820f010a 0x270a0bbc36f04ce) (w 0x2a7c0bb800903c2 0x4740cd818d00c2 0x47c0318b1f00c6 0x197208ec06301fe)))) (q (q (q (w 0x47208fc14711de 0x16a030c0610046 0x2a7a030c06100c6 0x184033825b0f4e) (w 0x4760078303094a 0xadc51481cb0431 0x1a820bbc26f04e2 0xd3458683430c16)) (q (w 0x34635380d10eca 0x3d600d8a0701e9 0x2c841cf418d8956 0x127c2c083a307fe) (w 0x2543ae877d016e 0x222c2968531010a 0x6340cc83510512 0x1f1c08e8715086e))) (q (q (w 0xa1c03087b50f2e 0x2de25586550506 0x66454383511115 0xa1c14180b701ea) (w 0x2a7a05bc0d10956 0x641408403033a 0x110a068c0c50d4e 0x6c41f40f58ada)) (q (w 0xc1c2860e831b 0x2a8407485b506a6 0x10dc3538099074e 0x634340805d0d62) (w 0x1ad435680d10012 0x31405b811d00c2 0x34600c8b048007 0x2640f140e980c2))))) (q (q (q (q (w 0x16ec306888b010a 0x1d2c18a8754831b 0xa2433741999572 0xe9c08d85650a6e) (w 0x11413388fe8237 0xe9c08d83150d2a 0xd4c0048199160a 0xfac1c283cf008e)) (q (w 0xa1c14180e9031a 0x2dc00184a90192 0x47403080ff018a 0x11654f8b048007) (w 0x14c2023c83302a1 0x3263e580b78626 0x3ce582834d01e5 0x11603086b1008a))) (q (q (w 0x2c1208dc7bf02a1 0x281c582418d8686 0x11602280610956 0x66646f827f0441) (w 0x18402280f30f65 0x1941d2818a808b 0x3ce188816280cb 0x7dc04281990cf5)) (q (w 0x58e1b7875904ce 0x2712079c0f302b5 0x20043ac8b05042a 0x24098810109da) (w 0xc030832d02c6 0x58e08e804501d2 0x17ca0cdc0230ded 0x22416688a501e6)))) (q (q (q (w 0x99c3508199010a 0x3ce0bf836f03b6 0x1a8444a81310331 0x3cc00480230d0e) (w 0x3a400181630336 0x22079c11d008a 0x4c610782670cda 0x2ae40008ac30502)) (q (w 0x11407480f30806 0xe08e80610006 0x3a616e81b30235 0x3ce0ad889b02a1) (w 0xd5a00ac0e90029 0xc4d740e98006 0x58e00b887e8237 0x3a4001811d0236))) (q (q (w 0x2c12001c00300b6 0x186001812500c2 0x58c02d40e9935e 0x3fc02280e901aa) (w 0x1b2001c0610006 0xafa022c4d90232 0x74202dc2630406 0xb3c0f4403b8076)) (q (w 0x3560a6815e80c3 0x11e01987bf008d 0xb62074c34314e1 0x26404a808f036a) (w 0x92c11280f0812b 0x3c60b48039049a 0xb740ad814b01e5 0x236413680f382a2)))))) (q (q (q (q (q (w 0x404078810481ff 0x1372080c7c10a4e 0x179a020c0410146 0x87c0e440a390f6) (w 0x46e21b8a648233 0xc3a08ec1bb061d 0x6e4187414b83ca 0x57e0bc830e829b)) (q (w 0xc3a027c04f061d 0x824187417582ea 0x666103830e82f3 0xfa20cdc8b1061d) (w 0x20a4187419d83ae 0x6e6331830e836b 0xc3a0ddc9db061d 0xb7c18741d194ba))) (q (q (w 0x78e412830e83c3 0xc3a0f2c827061d 0x6c418741e98cfe 0x2ee05d830e8363) (w 0xc3a026c04d061d 0x293c18741f38b6e 0x4b6096830e83ef 0xc3a0fdc1d70681)) (q (w 0x75c085407580ea 0x14e029830e8217 0xc3a0fec233061d 0x15418740118022) (w 0x7fe51c830e80ab 0x6420dec1bd061d 0x164187419183ae 0x75e429830e80b3)))) (q (q (q (w 0x22089c113061d 0x2ac0864203800e 0x1e6a103c007022a 0x273c104c0030046) (w 0x1e9a10cc0030c72 0x87e058806704b6 0x88610c82450379 0x91402e80c90d39)) (q (w 0x3260b486b5086e 0x2194112c7d10841 0x32400381370d46 0x17421b822102d2) (w 0x1ab435886b50d3a 0x87c00182450d4e 0x58c1ab4003865a 0x10dc189405d843e))) (q (q (w 0x9140ed88550f6a 0xe9c2de87b4826f 0x14c409b80090046 0x1eca09bc2670f96) (w 0x87c25581370046 0x4de110805d0006 0x268c29082110c09 0x99c12281370e46)) (q (w 0x108209bc22100ba 0x10dc0b4804b10fa 0xc544ce81a70256 0x10dc025822482c7) (w 0x58c42a87b506c6 0x2672025c267048a 0x12c3d983af062a 0x12e10183a70956))))) (q (q (q (q (w 0xa842c585370571 0x26741fc8619083e 0x7e430283150f4e 0x1c7c39189a30eda) (w 0x99c11081370096 0x1740018219048a 0x14443f87968007 0x1c92001c0030432)) (q (w 0x5a406487c3050a 0x1f2c296878d03f2 0xc10f8af50097 0x88c004405d8442) (w 0xf4c1f582570f9e 0x1ecc07185b90636 0x99c10c805d0d62 0x176001821f135e))) (q (q (w 0x17438f804b0e45 0xc10f89af04ce 0x9fc3ef404b8442 0x14dc29386a10fe6) (w 0x2a8421085b505ae 0xe9c133843702d2 0x69c0c787b480bb 0xebc0c787b28193)) (q (w 0x26bc10c80c900ba 0xc110804b0406 0x24c04d806480bb 0x1db416b88ad0842) (w 0x1c7c39189a30dd2 0x99c02e86570e36 0x9140258203135e 0xc3ab82210006)))) (q (q (q (w 0x12e169893a8007 0x21da02ec1b301e5 0x1fdc3ae824b0096 0x1fec471404b82d2) (w 0x21fc03340658576 0x1294031862d00a2 0x11aa028c0b10006 0x10d43b8824b1156)) (q (w 0x25dc0b281ed08ba 0x66c0f088fd04ea 0x28404185ed0732 0x79c122802d010a) (w 0xc0318051003e 0x78c09e80aa8163 0x5ec43d80a3041a 0x6c402a817502c2))) (q (q (w 0x2c43cb405583ce 0x18c00f805500b2 0x15602882450006 0x1a9c1a18aff0d41) (w 0x144031801f0d62 0x42c01640598006 0x1e9c1ab40a383ce 0xc02889af03ce)) (q (w 0x9fc14280ec8163 0x1ba064c1f90e4a 0x15ec24e832106ee 0x15cc29685af0886) (w 0x722037c5250fee 0x1f7c107827f1352 0x1cbc3918b1500de 0xbac48d81650192))))))) (q (q (q (q (q (q (w 0xeec054888f02a2 0x154051800903ce 0x164122800300a2 0xc9a037c0b104ce) (w 0x14c40b2877d010e 0x1ecc30287cb0192 0x24058826700de 0xc02880550146)) (q (w 0xa4a02cc059048a 0x324054888f02ca 0x1d2c35a82450f2e 0x154001805103ce) (w 0x4e4097406f8d9a 0x1d2c393806f0f2e 0x914001805100b2 0xc9c0ca819c80b3))) (q (q (w 0x582037c1e70342 0x30405e82790326 0x73c0a98524810f 0x21c042824b0106) (w 0x1bc02c811502ca 0xc028805503ce 0xbd408c40a3848a 0x28c51f815911fa)) (q (w 0x914001805103ce 0x4cc11b81268147 0x18c00f82670146 0xc02c800700c2) (w 0x2a60588051048a 0x204041818f06c9 0xdc051825d0186 0x2a4393819f026a)))) (q (q (q (w 0x18c00f80610162 0x1bc02c8007022a 0x914001805100aa 0x14622e81868007) (w 0x1d941a180231569 0xc02acb1f15c6 0x82400d86748007 0x166570801b8006)) (q (w 0x18e00d80030cdd 0x18a02cc0590605 0xd0c06340818032 0x18c052802c8107) (w 0x28e04080590432 0x2ad2052c0a50601 0x118c47e40a98036 0x6c5308a6f0163))) (q (q (w 0x16405482e703ce 0x16e425a88fc8153 0xd0c05440bd83ce 0x18e051808100c6) (w 0xc34b80a50fa9 0x2c456840a38d62 0x6c0f38a6105de 0x28c57180030d2e)) (q (w 0x18c10c80590102 0x181200dcb050007 0xc00d8055017a 0x9f4001c21900b2) (w 0x116c18a89ae8037 0x156001811d04b6 0x154001801703ad 0x15400c86be80ab))))) (q (q (q (q (w 0x123424581b68033 0x1df44258a4d029e 0x1ba405a85310a66 0x1bcc37b86510dd6) (w 0x96c0f9845d154a 0x3f43bc40558006 0x3140dd800903da 0x190c035832b0226)) (q (w 0x166001811d0d2e 0x3e4526848b0315 0x14c407e84eb0efa 0x44c05a80090a5a) (w 0x1c6c32b861909e2 0x8e41a1868d0c72 0x16402a877f0006 0x258411c845b062a))) (q (q (w 0xc00c811d04b6 0xc5411c80591482 0x47412d845b12c2 0xa02ac0030032) (w 0xcc0eb405380a6 0x2d429684eb01f2 0x1a1c31986510c26 0x1660018053112a)) (q (w 0x190c03581130e09 0x18e00186970016 0x12b411c8059031a 0x47422583bb12c2) (w 0x6c00180550032 0x23cc001401981a2 0x1660d7800280ab 0xa040c1bf0005)))) (q (q (q (w 0x39c00140a3823a 0x2a606f8002814b 0xa058c0e50005 0x36c00140b581c2) (w 0x30606b8002817b 0xa061c2950005 0xa6400140c98562 0x36e00d81aa81af)) (q (w 0xa06fc21d0005 0xabc00140e1829a 0x3963d7800281c7 0xa073c9170005) (w 0x283c00140ed836a 0x3f600d89f681f3 0xa085c9610005 0xa7c0014113842e))) (q (q (w 0x47615280028233 0xa097c01b144d 0xc94001413383ca 0x4e62ef8002826f) (w 0xa0a6c1e90005 0x285c00140bb8176 0x136026800282a7 0xa0acc1f70005)) (q (w 0x5c400141639296 0x2fe05f800282e3 0xa0bdc2bd0005 0x6c265418b8656) (w 0x5f600d817c831b 0xa0c7c1ad0005 0x1d4001419383f6 0xd601a800280eb)))))) (q (q (q (q (q (w 0xa0cac3470005 0x44001419b83fa 0x67659f80028023 0xa010c0210005) (w 0xdec001419f83fe 0x65e0cb80028343 0xa009c0130005 0x75c00141a78402)) (q (w 0x2ce05980028357 0xa00ec01b0039 0x2c00141ad90f2 0x6be19480028017) (w 0x3c2001c07d0005 0x6c080407d8036 0x3c600c800e8037 0x29446a84bd033d))) (q (q (w 0x3c4201817f051e 0x1c433640f18032 0xa6c0888a0a80e3 0x26406280110186) (w 0x83c33789cf00e2 0x30a038c0090002 0x4440e6829b018a 0x1c9c35f84f10132)) (q (w 0x83c038868d0c72 0x6407880090002 0x8e2038c02301c2 0x8e2078c07100aa) (w 0x1c603880f10216 0x3c600780df0001 0x19c00cc01900e2 0x12dc01380ec80e3)))) (q (q (q (w 0x19400440b38166 0x5b42fa805f04ce 0x18c3644065917e 0x44059806480c7) (w 0x8e406b820f0536 0x38406180190192 0x40c01981aa8023 0xa6c14489ac80cb)) (q (w 0x117401580ec8167 0x2cc0ac81ed029e 0x13bc275884b0a5a 0x273c33780c500ca) (w 0x44031875300c6 0x4c2015c07100a6 0x5b445f85f500be 0xac031cabd0002))) (q (q (w 0xdfc00880c50032 0x21ea008cb0500a6 0x4dc03a8119017e 0x1400880a300e2) (w 0x25fa002c0110032 0x8c09980ab009a 0x12008c0050342 0x5f41134019837a)) (q (w 0xa6c07d81328057 0x99c05a820f033e 0x40b688bf157a 0x4600280190022) (w 0x43c00cc02101f9 0x140088115009e 0xec44a400581a2 0x26429385ad003a))))) (q (q (q (q (w 0x762c3824c8023 0x2010c1830d2d 0x664089403b829a 0x3840c5404d82f2) (w 0x14e07081ac809f 0x5d4096817912fd 0x16402981610372 0x384002804f0076)) (q (w 0x13e13381448077 0x14e03380a50075 0xec06280a500c5 0x14e00280530026) (w 0xec02980bd0471 0x134096897e8077 0x7ac051814b0336 0x1401d81d102be))) (q (q (w 0x1340f380f0809b 0xee002803b03a2 0x4c0c7404d8176 0xec002804d032e) (w 0x7743e181a8800b 0x5da009c1f911de 0x2654097403b8b42 0x1ec1ca404d838a)) (q (w 0x23bc026882080a7 0x1932026c1f900b6 0x116202cc149023e 0x36a02dc31b0102) (w 0x12d402d40638a16 0x154085405b81ce 0x3c02d806680ab 0x21bc4018214801f)))) (q (q (q (w 0x4f4021859a80b7 0x69407c4065916a 0x136441081dd0536 0x10f42f940678a6e) (w 0xb5c029407194e2 0x1a3404585ea80a7 0x73a03ac8d70a2a 0x3c00281e705c2)) (q (w 0x28e053802c80f7 0x28c4d780831609 0x3c00584a3000a 0x4442281048147) (w 0xb4c1c985650f82 0x7c10281cf02ca 0x24007800503ce 0x1a5c2c481448023))) (q (q (w 0x31c1a1864301ba 0x128c2f689af0276 0x241c386070022 0x4625180050146) (w 0x1fdc422803f00e1 0x1f2c0fc852d1082 0xd60078034814b 0x1de40d280c5026d)) (q (w 0x5c44dd803f0fda 0x2ae00281f9001e 0x64c0d7803f0285 0x140fc80ab02de) (w 0x1cf2055c00f02e2 0x1c8c30187050246 0x2ac005864301ba 0x5c400284a3135e)))))))) (q (q (q (q (q (q (q (w 0x3140bd40ab801e 0x144378103010a 0x1401f800f02e2 0x2aa059c00f02e2) (w 0x482008c011006a 0x714115884b00a2 0x1f9c2778147034a 0xfc43789590a76)) (q (w 0x140fc8419001e 0x17cc132868680a3 0xc0fa84ec8157 0x7c34186b90d9a) (w 0x7d434b4003801e 0x210427681f90e96 0x3c002803f10de 0x1bdc06587ca8177))) (q (q (w 0xc05d86f30d0e 0xe007801f000a 0x1413280530bfd 0x14e2c2880109a6) (w 0x1a342f5808b0d25 0x1443784ed00a6 0x3c03f80ba80a7 0x614105408b8bda)) (q (w 0x22405fc6f3017b 0x1404585f30d0e 0x30e2f680ba8117 0x30c2f980bf0d0d) (w 0x14008808b070e 0xa2a045c9af0946 0x29ec29040a7814e 0x3c045800b014a)))) (q (q (q (w 0x26bc2f68005007e 0xdbc02f40a58946 0x296008800f014a 0x1ea406280a700bd) (w 0x1a1c53880ab0112 0x4400780a50be6 0x22c4d784a3000a 0x341078074814b)) (q (w 0x24002803f00a6 0x1fdc06c4053870e 0x2ac1b980710a4a 0x1bac32885f30d0e) (w 0x22c052838700a6 0x26bc2518011000a 0xe1c05e864280a7 0x14c2f2862b0146))) (q (q (w 0x1400884a3135e 0x9740b2811c80a7 0x140fc87cb03be 0x13ac288852d001e) (w 0x14059803f09de 0x14a038c00f02e2 0x81a008c01101e2 0x2a12029c1270182)) (q (w 0x4d401b407582fe 0x1c9c3b68312806f 0x1434689a30e3e 0x20e041808b801e) (w 0x1c3e58531006a 0x26bc002800f0016 0xac3a540a38bda 0xd0c34b860301d6))))) (q (q (q (q (w 0x1409d800f018e 0x1401a813b006e 0xde0518009135e 0x1a3403fc07f0179) (w 0x14003800f0bf2 0x17cc03f86868147 0x144d780a30686 0x3c0058007006e)) (q (w 0x2c3e585310106 0x144d7800f000e 0x23405e407f8bda 0x2362fc868d0107) (w 0xd0c2f980830d0d 0x1e43104083811a 0x2a8c3a5872f00aa 0x1a5c3918603047a))) (q (q (w 0x1fc00480530106 0x26bc0088005006e 0x14e3fe8248806f 0x2a8c2fb820f02ad) (w 0x4e4008400d801a 0x3c4007803701be 0xecc4424011806e 0x6c2da85ed0d9a)) (q (w 0x1a0c36286bf0112 0x5c40c8862f0bde 0x44002800f065a 0x39425b8768806f) (w 0x92453c863e80ab 0x28941d1878f0096 0x1fdc00283f90436 0x1543b3800f041e)))) (q (q (q (w 0x204c29685310efa 0x644005803703f2 0xcb40b885ed000a 0x1d9a01bc00f0022) (w 0x46a025c00f03ce 0x1b2436286cd02d2 0x25b202ac5ef0d06 0xdc4420806901de)) (q (w 0x1edc31f85ff0722 0x92c54081691622 0x138402c80210492 0x1e343fb88070efa) (w 0x1f2c296853109d6 0x17b402a838703f2 0x1f4c02740218012 0x180c3a585890056))) (q (q (w 0x15401086430d2e 0x5c400280370012 0x44025800f065a 0xae011805e8043) (w 0x1ca01bc0210022 0x1e44db861106a6 0x1b3405c86bd02fa 0x1b042f786830d7e)) (q (w 0x13e19681710c5e 0x1a5c34680f70d35 0x3c002868f0bd6 0x36011800c80ab) (w 0x24303804f00aa 0xdc0108005070e 0x3c008832d02e2 0x4457f80218946)))))) (q (q (q (q (q (w 0x44011816c806f 0x34004404f806e 0x13c00880050056 0x5c40108675006e) (w 0x360078011065a 0x454010819d024d 0x3c03a400d801a 0x1c8c0fc88488023)) (q (w 0x18e435f89a300ee 0x210401f8a708043 0x1ddc43b402b9512 0x374075873d12a6) (w 0x97c49f40378c86 0x25643ff83ff0386 0x2644a9818901a6 0x1bcc2c4872f006e))) (q (q (w 0x190c36480dd0cba 0x256201bc005001e 0xac44a82671502 0x26401089ad03f2) (w 0x132010c009000a 0x16f2015c52d04be 0x18fc3218647074e 0x13631780490c72)) (q (w 0x1ae4366805b0d89 0x15603e88f4809f 0x3c00284eb0fee 0x8401b405b8132) (w 0x244e1804d0012 0x112c00280350022 0x4600781950046 0x144c26984d700a9)))) (q (q (q (w 0x26400780050a1e 0x1b2402589ac8043 0x2044d540378d7e 0x79c136807b02a2) (w 0x99c028404d801e 0x7c04c8003112a 0x134004804b001e 0x14602580371386)) (q (w 0x1a5c03580990005 0x12c026800900a2 0x52001c00f003e 0x107c2c5801b010a) (w 0x282c07f812907f2 0x1b140b48437001a 0x110a00ac005001e 0x15942bb89b7077a))) (q (q (w 0x2404c83a70036 0x1b3436286bd002a 0x4400786830d7e 0x1bda00ac003000a) (w 0x92a026ca8112b2 0x14b401f87f714e2 0x13413387cb1082 0x74c079404d83f2)) (q (w 0x108c3df82d302b6 0x6c424858b0066 0x3400287411502 0x4fc079401b801e) (w 0x1fdc124820f0f7e 0x1f2c420852d0066 0x3fc1fc801b04ce 0x140fc800d009a))))) (q (q (q (q (w 0x3a4290401b801e 0x144077806280a3 0x164009814f038e 0x14cc3c6808b1096) (w 0x99c3e5852d0a62 0x4e00281f90eaa 0x108c20f84390129 0x2a043e1850f0b0a)) (q (w 0x14619687410cc2 0x14b43c687a103b9 0x69402882670f96 0x1741fc844d061a) (w 0x214047801301fe 0x112c006800f0036 0x1400a81f90006 0x16c010802a8027))) (q (q (w 0x2a0439388491512 0x7e439b87410cc2 0x110a00dc099000a 0x23d438f8711077e) (w 0x14d4275805b0ae6 0x99c3e588410a5a 0x4c00480990036 0x7e400180110896)) (q (w 0x1f9a009c005002a 0x7e403688410076 0x860e5815c8037 0x112c00d860b118d) (w 0x1a6c3478649000a 0x107c0b5809c8037 0x1b43c1858b019e 0x11c00680af000a)))) (q (q (q (w 0x1741fc844d034a 0x3c1c580ff0366 0x1a4c3478649001a 0xf54066402b810a) (w 0xee2bb85b50886 0x3540aa82d30041 0x208401980ef066e 0xd2401d853700da)) (q (w 0x16f4138826f0696 0x244088091012e 0x10dc337801b0056 0x1a3434586930d36) (w 0x7e400986490d1e 0x44225800f002a 0x2da009c003000a 0x191c3e58169086e))) (q (q (w 0x18bc31580490c7e 0x14001800f0026 0xefc02d80f48027 0x1624004803d028a) (w 0x1c54391806b0e7a 0x2c34b874b162a 0x4c002800f0c86 0x26ba001c0110006)) (q (w 0x3c0b8832d00e2 0xcb401a822f137a 0xe007800302e2 0x59a008c2671501) (w 0x4e00786bf002e 0x6343e080cf020d 0xffc20f801d0b16 0x98413482130b02))))))) (q (q (q (q (q (w 0x3341b889b6802b 0x143c3be88010dca 0x7c40ef834b0692 0x10dc3ce800f002a) (w 0x2641d3800502d2 0x107c41b89b6802b 0x160407783ff06b2 0x9a4007821302aa)) (q (w 0x140b4879d04c2 0x201c27440178132 0x1f0a00dc0990b2e 0x28a40e38323047e) (w 0xe400b81f10036 0xe9c04c8437002a 0x704009873f000a 0x193436086bf006e))) (q (q (w 0x45c01882030896 0x3c10240138006 0x540568086802b 0x14025806100de) (w 0xc0038115001a 0xc8c0c04015801e 0x148c1d2884b1456 0x92c3ce817305aa)) (q (w 0x7044d1876d115a 0x494133871b002a 0x1f6402b80990026 0x45c018820306c2) (w 0x77a009c0050006 0x24c16b84d90082 0x1e7421085b50136 0xe9c0b484371542)))) (q (q (q (w 0x18e431f804903f2 0x4c313862f003e 0x3c0028031022e 0x80c1b087d900ae) (w 0x2040d340138006 0xc11c8013001e 0x113c2d081868007 0x14ec022825f038a)) (q (w 0x7e404c89cb0fce 0xd0c01186b88027 0x225200ac6bf0d92 0x2141a188c50046) (w 0x14005802d03f2 0x4a00bc20f001e 0x225439b8661007e 0x7e4462886904ce))) (q (q (w 0x4e04c8001041e 0x4c379806b0175 0x8c04c80050832 0x4e00080170012) (w 0x13c40fc81a31189 0x410780130e46 0x4e00a800f000a 0x231200bc00302d9)) (q (w 0x7e4004820f0132 0x2a8c02f800104ce 0x4c00b801b957a 0x19ba009c003000a) (w 0x22fc009868d0046 0x21ba009c0030026 0x29c4392401d9016 0x7e0028343112a))))) (q (q (q (q (w 0xfc00e801111ad 0x1c9c27886228023 0x1224005801f0eda 0x8ec00a820f051e) (w 0xc0028403001e 0x13a005c0230026 0x26400286bf0046 0x83c00886f2802b)) (q (w 0x264002804d0002 0x2c00480150046 0x8c4e180130006 0x1400d80170017) (w 0xc45f800b0006 0xbb4014400b8016 0x7bc2d78aa1093a 0x222c02987f703f2))) (q (q (w 0x10640028249118a 0x8c4e74011874e 0xc00586390bea 0x2c00180f08017) (w 0xfac01780248017 0x129c064873f0152 0x1f6400186650472 0x27ac08740038016)) (q (w 0x5b436481d90162 0x2e001800d0d7e 0x27bc2238141085d 0x9c120856502c6) (w 0x20bc0b0806702ca 0x43c14d80e30066 0x2c40078153021a 0xc02009c00503f2)))) (q (q (q (w 0x56006800f0142 0x400683790025 0xc01a800b031e 0x43409e89b08027) (w 0x19743a58011010a 0x1a5c03587230de6 0x4107800d0026 0x2405880350016)) (q (w 0x260118003002a 0xd0c04281d51205 0x2a8c13381f9118a 0x1415a88bf157a) (w 0x2c0048001041e 0x192004c0350006 0x64032400b816a 0x454003819d0256))) (q (q (w 0x260018009000f 0x3400180430639 0x2bfc4bf80030016 0x2d445a400b8006) (w 0x46001800d027a 0x230c45f401392fe 0x1d7c0008abd0212 0x443a880130046)) (w 0x1c00480050016 0x2d40bd40018006 0x3c0018001013e 0x1a)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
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
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2936 := (m.lowC 56 0 [57, 58, 48, 40, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  intro h40 h59 h61 h69 h73 h95 h126 h128
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u104 := (R u40 Z2011 40)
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
  have good : Claims4 f s2568065 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1199,Z2525,Z3935⟩,⟨Z498,(R u61 Z1456 61),(R (R Z2959 u123 123) u125 125),Z4034⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1841 98),Z3500,Z4118⟩,⟨(R (R Z969 u67 67) u81 81),(R u98 Z2152 98),Z3774,(R (R Z969 u67 67) u81 81)⟩⟩,⟨⟨(R u69 (R u65 Z227 65) 69),(R (R Z1285 u73 73) u81 81),(R (R Z2619 u55 55) u59 59),(R Z3957 u120 120)⟩,⟨Z545,Z1503,(R u63 (R u61 Z3135 61) 63),Z4053⟩,⟨Z785,(R u40 (R u34 Z1916 34) 40),Z3575,(R Z4136 u112 112)⟩,⟨(R u82 Z1011 82),(R (R Z2222 u111 111) u123 123),Z3832,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z322 u5 5),(R u82 Z1331 82),Z2670,Z3976⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),(R u126 (R Z3228 u125 125) 126),(R Z4071 u96 96)⟩,⟨(R (R Z826 u96 96) u112 112),(R u40 Z2017 40),Z3637,(R Z4156 u124 124)⟩,⟨Z1076,(R u61 Z2295 61),Z3895,Z1076⟩⟩,⟨⟨(R Z403 u104 104),Z1398,(R u126 Z2787 126),(R Z4013 u124 124)⟩,⟨(R u69 Z658 69),Z1780,Z3434,Z4097⟩,⟨(R u82 Z914 82),Z2096,Z3721,(R u82 Z914 82)⟩,⟨(R (R Z1155 u31 31) u55 55),(R Z2354 u62 62),(R Z3916 u124 124),(R (R Z1155 u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1214,Z2541,Z3940⟩,⟨Z518,(R u61 Z1467 61),Z2965,Z4039⟩,⟨(R Z771 u95 95),(R Z1877 u5 5),Z3521,(R Z4122 u124 124)⟩,⟨(R u18 Z981 18),(R u98 Z2161 98),Z3791,(R u18 Z981 18)⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R u18 Z1297 18),Z2636,Z3963⟩,⟨(R (R Z560 u67 67) u73 73),Z1532,(R u63 (R u61 Z3139 61) 63),Z4057⟩,⟨Z790,(R u98 Z1937 98),Z3602,Z4142⟩,⟨Z1038,Z2230,Z3848,Z1038⟩⟩,⟨⟨Z334,(R (R Z1364 u31 31) u59 59),(R (R Z2699 u120 120) u124 124),Z3983⟩,⟨Z621,(R u34 (R Z1729 u2 2) 34),Z3321,(R (R Z4075 u96 96) u120 120)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u40 Z2025 40),Z3644,(R Z4162 u120 120)⟩,⟨(R u18 Z1087 18),Z2320,Z3901,(R u18 Z1087 18)⟩⟩,⟨⟨(R u1 Z411 1),Z1403,(R u40 Z2878 40),Z4020⟩,⟨Z671,(R (R Z1796 u67 67) u97 97),Z3452,(R Z4105 u112 112)⟩,⟨Z935,(R (R Z2115 u73 73) u97 97),Z3745,Z935⟩,⟨(R (R Z1180 u95 95) u119 119),Z2364,Z3922,(R (R Z1180 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1236,(R u98 (R u82 Z2577 82) 98),(R Z3946 u96 96)⟩,⟨Z525,(R (R Z1495 u95 95) u125 125),(R Z2990 u62 62),Z4043⟩,⟨(R (R Z775 u95 95) u111 111),Z1886,Z3540,Z4127⟩,⟨(R u82 Z997 82),(R (R Z2193 u47 47) u59 59),Z3800,(R u82 Z997 82)⟩⟩,⟨⟨Z287,(R u18 Z1306 18),(R (R Z2645 u119 119) u123 123),Z3967⟩,⟨Z572,(R u126 Z1536 126),(R u128 (R u126 Z3215 126) 128),(R Z4061 u120 120)⟩,⟨Z794,(R (R (R Z2005 u104 104) u111 111) u119 119),Z3616,(R Z4146 u120 120)⟩,⟨Z1053,Z2240,Z3860,Z1053⟩⟩,⟨⟨(R u69 Z341 69),Z1381,(R u61 Z2718 61),Z3993⟩,⟨Z634,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3328,Z4081⟩,⟨(R u18 Z891 18),(R u40 Z2034 40),Z3680,(R u18 Z891 18)⟩,⟨(R u82 Z1113 82),(R (R Z2328 u111 111) u125 125),Z3906,(R u82 Z1113 82)⟩⟩,⟨⟨(R u1 Z421 1),Z1412,(R u61 Z2918 61),(R Z4025 u112 112)⟩,⟨Z695,(R u40 (R u34 Z1810 34) 40),Z3465,Z4109⟩,⟨Z941,(R u34 Z2125 34),Z3761,Z941⟩,⟨Z1186,(R Z2377 u112 112),Z3926,Z1186⟩⟩⟩,⟨⟨⟨Z187,Z1265,Z2594,(R Z3952 u112 112)⟩,⟨Z531,(R (R Z1499 u95 95) u125 125),(R (R Z3092 u59 59) u64 64),Z4047⟩,⟨Z780,(R u69 Z1894 69),Z3559,(R Z4131 u124 124)⟩,⟨(R u82 Z1007 82),Z2211,Z3828,(R u82 Z1007 82)⟩⟩,⟨⟨Z317,(R u82 Z1322 82),Z2653,(R Z3972 u112 112)⟩,⟨Z608,(R (R Z1628 u31 31) u64 64),(R u128 (R u126 Z3219 126) 128),(R Z4067 u96 96)⟩,⟨Z804,(R (R Z2010 u111 111) u119 119),Z3620,(R Z4150 u124 124)⟩,⟨(R u69 Z1063 69),(R (R Z2270 u112 112) u124 124),Z3868,(R u69 Z1063 69)⟩⟩,⟨⟨(R u40 Z362 40),(R (R Z1392 u95 95) u123 123),(R (R Z2750 u119 119) u125 125),Z4002⟩,⟨Z648,Z1768,Z3339,Z4088⟩,⟨(R u82 Z907 82),Z2077,Z3697,(R u82 Z907 82)⟩,⟨Z1135,Z2333,Z3912,Z1135⟩⟩,⟨⟨Z459,(R (R Z1442 u96 96) u124 124),Z2946,Z4029⟩,⟨Z720,(R u98 Z1827 98),Z3491,Z4114⟩,⟨Z961,(R u34 Z2137 34),Z3765,Z961⟩,⟨Z1191,Z2488,(R Z3931 u112 112),Z1191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z1200,(R (R Z2537 u81 81) u97 97),(R Z3936 u120 120)⟩,⟨(R (R Z510 u66 66) u73 73),(R u61 Z1457 61),(R (R Z2960 u123 123) u125 125),(R Z4035 u96 96)⟩,⟨(R (R Z748 u31 31) u47 47),(R Z1850 u104 104),Z3505,Z4119⟩,⟨Z970,(R u98 Z2154 98),Z3784,Z970⟩⟩,⟨⟨(R u69 (R u65 Z231 65) 69),(R (R Z1286 u73 73) u81 81),(R (R Z2620 u55 55) u59 59),Z3958⟩,⟨Z548,Z1512,(R u63 (R u61 Z3136 61) 63),Z4054⟩,⟨Z786,(R u40 (R u34 Z1917 34) 40),Z3577,(R (R Z4137 u112 112) u120 120)⟩,⟨(R u82 Z1012 82),Z2223,Z3833,(R u82 Z1012 82)⟩⟩,⟨⟨(R u69 Z328 69),(R u82 Z1332 82),Z2671,(R Z3977 u120 120)⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),Z3317,(R Z4072 u96 96)⟩,⟨(R (R Z827 u96 96) u112 112),(R u40 Z2019 40),Z3639,(R Z4158 u120 120)⟩,⟨(R u18 Z1077 18),(R Z2298 u47 47),Z3896,(R u18 Z1077 18)⟩⟩,⟨⟨(R Z404 u104 104),Z1399,(R u126 Z2788 126),Z4017⟩,⟨(R u69 Z659 69),Z1789,Z3437,(R Z4099 u124 124)⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z2102,Z3722,(R u82 (R (R Z916 u66 66) u81 81) 82)⟩,⟨(R Z1176 u95 95),(R u126 Z2361 126),Z3918,(R Z1176 u95 95)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1230 u96 96) u120 120),(R u34 (R u18 Z2551 18) 34),Z3943⟩,⟨Z519,Z1478,Z2968,Z4040⟩,⟨(R Z772 u111 111),Z1880,Z3524,(R Z4124 u112 112)⟩,⟨(R u18 Z982 18),Z2170,Z3792,(R u18 Z982 18)⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R u18 Z1299 18),(R (R Z2641 u119 119) u123 123),Z3964⟩,⟨(R (R Z562 u67 67) u73 73),(R u126 Z1533 126),(R u63 (R u61 Z3140 61) 63),Z4058⟩,⟨Z791,(R u98 Z1948 98),Z3613,Z4143⟩,⟨(R Z1048 u5 5),Z2231,Z3849,(R Z1048 u5 5)⟩⟩,⟨⟨Z335,(R (R Z1366 u31 31) u59 59),Z2700,Z3985⟩,⟨Z622,(R u98 Z1735 98),Z3324,(R Z4076 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u40 Z2028 40),Z3649,(R (R Z4163 u120 120) u124 124)⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),Z3902,(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z414 1),Z1404,(R (R Z2881 u55 55) u64 64),Z4022⟩,⟨Z677,Z1799,Z3460,Z4106⟩,⟨Z936,Z2117,Z3756,Z936⟩,⟨(R (R Z1181 u95 95) u119 119),(R u126 Z2365 126),Z3923,(R (R Z1181 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1248,(R u98 (R u82 Z2583 82) 98),Z3949⟩,⟨Z528,(R (R Z1496 u95 95) u125 125),(R u126 Z2997 126),Z4044⟩,⟨(R (R Z776 u95 95) u111 111),(R u69 Z1887 69),Z3542,Z4128⟩,⟨(R u82 Z998 82),(R (R Z2195 u47 47) u59 59),Z3813,(R u82 Z998 82)⟩⟩,⟨⟨Z300,(R u18 Z1308 18),(R (R Z2646 u119 119) u123 123),Z3969⟩,⟨Z588,(R u126 Z1545 126),(R u128 (R u126 Z3216 126) 128),Z4062⟩,⟨Z795,(R (R Z2006 u104 104) u111 111),Z3617,Z4147⟩,⟨(R u69 Z1057 69),Z2242,Z3861,(R u69 Z1057 69)⟩⟩,⟨⟨(R u69 Z342 69),(R (R Z1389 u95 95) u123 123),Z2745,Z3995⟩,⟨(R Z643 u5 5),Z1746,Z3333,Z4083⟩,⟨(R u18 Z894 18),Z2064,Z3684,(R u18 Z894 18)⟩,⟨(R u82 Z1115 82),Z2329,Z3907,(R u82 Z1115 82)⟩⟩,⟨⟨(R u1 Z423 1),Z1413,(R u61 Z2919 61),Z4026⟩,⟨Z716,(R u40 (R u34 Z1811 34) 40),Z3467,(R Z4110 u120 120)⟩,⟨Z948,(R u34 Z2131 34),Z3762,Z948⟩,⟨Z1187,(R u40 Z2446 40),Z3928,Z1187⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z221 65) 69),Z1268,Z2604,Z3954⟩,⟨Z532,Z1500,(R (R Z3093 u59 59) u64 64),(R Z4048 u124 124)⟩,⟨Z781,(R u69 Z1898 69),Z3560,(R Z4133 u112 112)⟩,⟨(R u82 Z1008 82),(R (R Z2217 u111 111) u123 123),Z3829,(R u82 Z1008 82)⟩⟩,⟨⟨Z318,(R u82 Z1323 82),Z2655,Z3973⟩,⟨Z610,(R (R Z1629 u31 31) u64 64),(R u126 Z3221 126),(R Z4068 u96 96)⟩,⟨Z805,(R u40 Z2013 40),Z3632,Z4153⟩,⟨Z1064,Z2276,Z3872,Z1064⟩⟩,⟨⟨Z400,(R (R Z1393 u95 95) u123 123),(R (R Z2752 u119 119) u125 125),Z4007⟩,⟨(R u69 Z652 69),Z1769,Z3341,Z4091⟩,⟨(R u82 Z909 82),Z2089,Z3706,(R u82 Z909 82)⟩,⟨(R (R Z1151 u31 31) u55 55),Z2338,Z3913,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z471,(R (R Z1446 u96 96) u124 124),Z2947,(R Z4030 u120 120)⟩,⟨Z721,(R u98 Z1828 98),Z3493,(R Z4115 u112 112)⟩,⟨(R (R Z964 u67 67) u81 81),(R u98 Z2145 98),Z3769,(R (R Z964 u67 67) u81 81)⟩,⟨Z1192,Z2499,Z3932,Z1192⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z1202,(R (R Z2538 u81 81) u97 97),Z3937⟩,⟨Z512,(R u61 Z1465 61),(R (R Z2961 u123 123) u125 125),Z4036⟩,⟨(R (R Z749 u31 31) u47 47),Z1852,Z3506,(R Z4120 u120 120)⟩,⟨(R u18 Z971 18),(R u98 Z2157 98),Z3787,(R u18 Z971 18)⟩⟩,⟨⟨(R u69 (R u65 Z232 65) 69),(R u18 Z1290 18),Z2623,(R Z3959 u124 124)⟩,⟨Z557,Z1514,(R u63 (R u61 Z3137 61) 63),Z4055⟩,⟨Z787,(R u40 (R u34 Z1918 34) 40),Z3578,(R Z4138 u112 112)⟩,⟨Z1023,Z2226,Z3842,Z1023⟩⟩,⟨⟨(R u69 Z329 69),Z1341,Z2673,Z3978⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z3318,(R Z4073 u96 96)⟩,⟨(R (R Z829 u96 96) u112 112),(R u40 Z2020 40),Z3641,Z4159⟩,⟨(R u18 Z1081 18),Z2307,Z3897,(R u18 Z1081 18)⟩⟩,⟨⟨(R Z405 u104 104),Z1400,(R u126 Z2799 126),Z4018⟩,⟨Z660,(R (R Z1794 u67 67) u97 97),Z3439,Z4103⟩,⟨Z917,(R (R Z2112 u73 73) u97 97),Z3724,Z917⟩,⟨(R (R Z1177 u95 95) u119 119),Z2362,Z3919,(R (R Z1177 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1234 u96 96) u120 120),(R u34 (R u18 Z2557 18) 34),Z3944⟩,⟨Z522,Z1479,Z2969,(R Z4041 u112 112)⟩,⟨(R (R Z773 u95 95) u111 111),Z1881,Z3536,Z4125⟩,⟨(R u18 Z983 18),Z2172,Z3794,(R u18 Z983 18)⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),(R u18 Z1303 18),(R (R Z2642 u119 119) u123 123),Z3965⟩,⟨(R (R Z564 u67 67) u73 73),Z1534,(R (R u61 Z3149 61) u62 62),Z4059⟩,⟨Z792,Z1958,Z3614,Z4144⟩,⟨Z1051,Z2233,Z3854,Z1051⟩⟩,⟨⟨Z336,(R (R Z1367 u31 31) u59 59),(R u61 Z2705 61),(R Z3987 u96 96)⟩,⟨Z630,(R u98 Z1736 98),Z3325,(R (R Z4077 u96 96) u124 124)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u40 Z2031 40),Z3651,(R Z4165 u124 124)⟩,⟨(R u82 Z1107 82),(R (R Z2325 u111 111) u125 125),(R Z3903 u96 96),(R u82 Z1107 82)⟩⟩,⟨⟨(R u1 Z417 1),Z1406,Z2912,Z4023⟩,⟨Z690,(R u40 (R u34 Z1800 34) 40),Z3463,Z4107⟩,⟨Z938,(R u34 Z2119 34),Z3758,Z938⟩,⟨Z1182,(R u126 Z2374 126),Z3924,Z1182⟩⟩⟩,⟨⟨⟨Z184,Z1260,(R u98 (R u82 Z2586 82) 98),Z3950⟩,⟨Z529,(R (R Z1497 u95 95) u125 125),(R u126 Z2998 126),Z4045⟩,⟨Z777,Z1892,Z3543,(R Z4129 u120 120)⟩,⟨(R u82 Z999 82),(R (R Z2196 u47 47) u59 59),Z3823,(R u82 Z999 82)⟩⟩,⟨⟨Z308,(R u82 Z1316 82),Z2647,Z3970⟩,⟨Z590,(R u126 Z1546 126),(R u128 (R u126 Z3217 126) 128),(R Z4063 u124 124)⟩,⟨Z796,(R (R (R Z2008 u104 104) u111 111) u119 119),Z3618,Z4148⟩,⟨Z1058,Z2253,Z3864,Z1058⟩⟩,⟨⟨Z346,(R (R Z1390 u95 95) u123 123),(R (R Z2747 u119 119) u125 125),Z3997⟩,⟨(R u69 Z646 69),Z1754,Z3335,(R Z4085 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),Z2065,Z3690,(R u18 (R Z900 u2 2) 18)⟩,⟨(R u82 Z1121 82),Z2330,Z3908,(R u82 Z1121 82)⟩⟩,⟨⟨(R u1 Z424 1),Z1423,Z2932,Z4027⟩,⟨Z718,(R u34 Z1813 34),Z3488,Z4111⟩,⟨Z950,(R u34 Z2132 34),Z3763,Z950⟩,⟨Z1189,(R u40 Z2453 40),Z3929,Z1189⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z225 65) 69),Z1274,(R (R Z2615 u55 55) u59 59),Z3955⟩,⟨Z536,Z1501,(R (R Z3094 u59 59) u64 64),(R Z4050 u96 96)⟩,⟨Z783,Z1905,Z3561,(R Z4134 u112 112)⟩,⟨(R u82 Z1009 82),(R (R Z2219 u111 111) u123 123),Z3830,(R u82 Z1009 82)⟩⟩,⟨⟨Z319,(R u82 Z1325 82),Z2664,Z3974⟩,⟨Z613,(R (R Z1630 u31 31) u64 64),(R u126 Z3222 126),(R Z4069 u96 96)⟩,⟨Z808,(R u40 Z2014 40),Z3633,(R Z4154 u120 120)⟩,⟨(R u69 Z1065 69),(R u61 Z2282 61),Z3875,(R u69 Z1065 69)⟩⟩,⟨⟨(R Z401 u104 104),Z1394,Z2753,(R Z4009 u120 120)⟩,⟨(R u69 Z653 69),Z1777,Z3384,Z4093⟩,⟨(R u82 Z910 82),Z2091,Z3716,(R u82 Z910 82)⟩,⟨(R (R Z1153 u31 31) u55 55),Z2342,(R Z3914 u120 120),(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z472,Z1447,Z2948,Z4031⟩,⟨Z722,(R u98 Z1829 98),Z3495,Z4116⟩,⟨(R (R Z966 u67 67) u81 81),(R u98 Z2148 98),Z3771,(R (R Z966 u67 67) u81 81)⟩,⟨Z1196,Z2511,Z3933,Z1196⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z1211,(R (R Z2539 u81 81) u97 97),(R Z3938 u124 124)⟩,⟨Z513,(R u61 Z1466 61),(R (R Z2964 u123 123) u125 125),Z4038⟩,⟨(R (R Z750 u31 31) u47 47),Z1854,Z3517,Z4121⟩,⟨(R u18 Z972 18),(R u98 Z2160 98),Z3789,(R u18 Z972 18)⟩⟩,⟨⟨(R u69 (R u65 Z233 65) 69),(R u18 Z1293 18),Z2624,Z3961⟩,⟨(R (R Z559 u67 67) u73 73),(R Z1525 u62 62),(R u63 (R u61 Z3138 61) 63),(R Z4056 u112 112)⟩,⟨Z789,(R u98 Z1936 98),Z3579,(R (R Z4139 u112 112) u124 124)⟩,⟨Z1025,Z2229,Z3847,Z1025⟩⟩,⟨⟨(R u69 Z330 69),(R (R Z1363 u31 31) u59 59),Z2683,(R Z3979 u124 124)⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),Z3319,(R Z4074 u96 96)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u40 Z2021 40),Z3642,(R Z4160 u124 124)⟩,⟨(R u18 Z1083 18),Z2309,Z3900,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z408 1),Z1401,(R Z2802 u120 120),(R Z4019 u96 96)⟩,⟨(R u69 Z664 69),(R (R Z1795 u67 67) u97 97),Z3445,Z4104⟩,⟨Z922,(R (R Z2114 u73 73) u97 97),Z3741,Z922⟩,⟨(R (R Z1179 u95 95) u119 119),(R u126 Z2363 126),Z3920,(R (R Z1179 u95 95) u119 119)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1235,(R u34 (R u18 Z2561 18) 34),Z3945⟩,⟨Z524,Z1481,Z2981,Z4042⟩,⟨(R (R Z774 u95 95) u111 111),(R u69 Z1882 69),Z3539,Z4126⟩,⟨(R u18 Z985 18),(R (R Z2191 u47 47) u59 59),Z3795,(R u18 Z985 18)⟩⟩,⟨⟨(R u69 Z275 69),(R u18 Z1305 18),(R Z2644 u123 123),(R Z3966 u96 96)⟩,⟨Z565,(R u126 Z1535 126),(R u128 (R u126 Z3214 126) 128),Z4060⟩,⟨Z793,(R (R Z1984 u47 47) u55 55),Z3615,(R Z4145 u120 120)⟩,⟨(R u69 Z1052 69),Z2235,Z3858,(R u69 Z1052 69)⟩⟩,⟨⟨(R u69 Z340 69),Z1375,(R u61 Z2709 61),Z3989⟩,⟨Z631,(R u98 Z1739 98),Z3327,Z4079⟩,⟨(R u18 Z887 18),(R u40 Z2033 40),Z3670,(R u18 Z887 18)⟩,⟨(R u82 Z1109 82),(R (R Z2326 u111 111) u125 125),Z3904,(R u82 Z1109 82)⟩⟩,⟨⟨(R u1 Z420 1),Z1407,(R u61 Z2917 61),Z4024⟩,⟨Z694,(R u34 Z1802 34),Z3464,Z4108⟩,⟨Z940,(R u34 Z2122 34),Z3760,Z940⟩,⟨Z1184,(R u126 Z2375 126),(R Z3925 u96 96),Z1184⟩⟩⟩,⟨⟨⟨Z185,Z1262,(R u98 (R u82 Z2587 82) 98),Z3951⟩,⟨Z530,(R Z1498 u125 125),(R Z3015 u124 124),(R Z4046 u120 120)⟩,⟨Z779,(R u69 Z1893 69),Z3553,Z4130⟩,⟨(R u82 Z1000 82),Z2198,Z3826,(R u82 Z1000 82)⟩⟩,⟨⟨Z309,(R u82 Z1319 82),Z2652,Z3971⟩,⟨Z595,Z1617,(R u128 (R u126 Z3218 126) 128),(R Z4065 u96 96)⟩,⟨Z797,(R (R (R Z2009 u104 104) u111 111) u119 119),Z3619,(R Z4149 u124 124)⟩,⟨(R u69 Z1059 69),Z2258,Z3866,(R u69 Z1059 69)⟩⟩,⟨⟨Z353,(R Z1391 u123 123),(R (R Z2748 u119 119) u125 125),(R Z3999 u112 112)⟩,⟨Z647,Z1763,Z3337,Z4087⟩,⟨(R u82 Z906 82),Z2076,Z3691,(R u82 Z906 82)⟩,⟨Z1129,Z2331,(R Z3909 u112 112),Z1129⟩⟩,⟨⟨(R u1 Z426 1),Z1428,(R Z2936 u59 59),Z4028⟩,⟨Z719,(R u34 Z1815 34),Z3489,(R Z4112 u124 124)⟩,⟨Z952,(R u34 Z2134 34),Z3764,Z952⟩,⟨Z1190,(R (R Z2458 u47 47) u64 64),Z3930,Z1190⟩⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),(R (R Z1282 u73 73) u81 81),(R (R Z2616 u55 55) u59 59),Z3956⟩,⟨Z544,Z1502,(R (R Z3096 u59 59) u64 64),Z4051⟩,⟨Z784,(R u40 (R u34 Z1906 34) 40),Z3572,(R Z4135 u112 112)⟩,⟨(R u82 Z1010 82),(R (R Z2221 u111 111) u123 123),Z3831,(R u82 Z1010 82)⟩⟩,⟨⟨Z320,(R u82 Z1328 82),Z2665,Z3975⟩,⟨Z615,(R (R Z1631 u31 31) u64 64),(R u126 Z3223 126),(R (R Z4070 u96 96) u112 112)⟩,⟨Z814,(R u40 Z2016 40),Z3635,Z4155⟩,⟨(R u69 Z1069 69),(R u61 Z2286 61),Z3881,(R u69 Z1069 69)⟩⟩,⟨⟨(R Z402 u104 104),Z1395,(R Z2778 u62 62),Z4011⟩,⟨Z654,Z1778,Z3424,(R Z4095 u120 120)⟩,⟨(R u82 Z912 82),Z2093,Z3719,(R u82 Z912 82)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2344,Z3915,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z497,(R u61 Z1454 61),Z2958,(R Z4032 u124 124)⟩,⟨Z724,(R u98 Z1839 98),Z3496,Z4117⟩,⟨(R (R Z967 u67 67) u81 81),(R u98 Z2151 98),Z3773,(R (R Z967 u67 67) u81 81)⟩,⟨Z1197,Z2513,Z3934,Z1197⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
