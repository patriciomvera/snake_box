import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2577808 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 12685090997) (lf 7047274567) (lf 128653464518686)) (node (lf 14161191059) (lf 106115557138589) (lf 139104664576213) (lf 14362894422)) (node (lf 1288046537603203086) (lf 7315628109) (lf 3326245) (lf 1288046537603203086)) (node (lf 1400875) (lf 66526963769369) (lf 3424633) (lf 1400875))) (node (node (lf 9597689991) (lf 12282290327) (lf 129758144512170) (lf 835619)) (node (lf 47832447049751) (lf 12953559225) (lf 1693419988130267192) (lf 1876046)) (node (lf 15100797073) (lf 53331750412365) (lf 3375425) (lf 15100797073)) (node (lf 7315365933) (lf 120960977617098) (lf 9664315408) (lf 7315365933))) (node (node (lf 5033385995) (lf 106115288719513) (lf 925775) (lf 12214452278)) (node (lf 1269787) (lf 1745097) (lf 139104597409980) (lf 15369715802)) (node (lf 811043) (lf 120410819158163) (lf 3359063) (lf 811043)) (node (lf 96218677297294) (lf 123709890977997) (lf 10201382936) (lf 96218677297294))) (node (node (lf 96217938927759) (lf 102816283967642) (lf 1666395641519816786) (lf 136351925076026)) (node (lf 120407194820755) (lf 14564270279) (lf 3277079) (lf 16107044966)) (node (lf 1368103) (lf 16443482325) (lf 3162467) (lf 1368103)) (node (lf 32439284441139) (lf 193520556769360) (lf 133051376877596) (lf 32439284441139)))) (node (node (node (lf 1597575) (lf 9002857885867424759956) (lf 1908841) (lf 138549069316126)) (node (lf 14161240211) (lf 139101174472861) (lf 139104664330421) (lf 835651)) (node (lf 1288046537603203086) (lf 15906480331) (lf 3277107) (lf 1288046537603203086)) (node (lf 129205167038635) (lf 136904298930389) (lf 3187075) (lf 129205167038635))) (node (node (lf 11208417415) (lf 31339772813337) (lf 110016382146554406048989228) (lf 16241680498)) (node (lf 100615582834823) (lf 614467) (lf 16712016057) (lf 16241279054)) (node (lf 15100780697) (lf 132506252353741) (lf 3506497) (lf 15100780697)) (node (lf 15906218155) (lf 120410617757850) (lf 86871619387416) (lf 15906218155))) (node (node (lf 11476885643) (lf 1531963) (lf 876591) (lf 12214648886)) (node (lf 50029725442059) (lf 47834058006599) (lf 3162371) (lf 133055537627226)) (node (lf 1859747) (lf 6241820755) (lf 3391835) (lf 1859747)) (node (lf 106114751783085) (lf 139103053766861) (lf 86871887822876) (lf 106114751783085))) (node (node (lf 10035389090457605750796) (lf 33539064504349) (lf 16443662563) (lf 117660629778496)) (node (lf 120409073868939) (lf 15638143177) (lf 3391773) (lf 131957099724906)) (node (lf 783718705347707014) (lf 1540279456911474758) (lf 3244397) (lf 783718705347707014)) (node (lf 102816619602099) (lf 63229100089443) (lf 10940039198) (lf 102816619602099)))) (node (node (node (lf 1335443) (lf 1396146674501730326) (lf 136905372803273) (lf 12886237248)) (node (lf 99516339658901) (lf 9298010295745849426076) (lf 2040023) (lf 16241279043)) (node (lf 10671595673) (lf 5436465227) (lf 3506487) (lf 10671595673)) (node (lf 129205167022219) (lf 123709622395033) (lf 3416479) (lf 129205167022219))) (node (node (lf 110511187370119) (lf 66524279136281) (lf 139104127639757) (lf 13087653934)) (node (lf 118209782210711) (lf 1663171) (lf 1711436585663037532) (lf 123159664394326)) (node (lf 12953264273) (lf 132506252353681) (lf 3227973) (lf 12953264273)) (node (lf 1433647) (lf 68725987057755) (lf 105563317338136) (lf 1433647))) (node (node (lf 24740957921293) (lf 1414162721943142426) (lf 1974385) (lf 13087752250)) (node (lf 50031738740763) (lf 98531217785703672605851654) (lf 3293443) (lf 128657893703776)) (node (lf 1482915) (lf 6241820693) (lf 3244381) (lf 1482915)) (node (lf 132503030849705) (lf 139103322218653) (lf 105563585773596) (lf 132503030849705))) (node (node (lf 1204243) (lf 106115557187757) (lf 16309313715) (lf 12885737536)) (node (lf 10478164998020038606868) (lf 99740291179273090748661770) (lf 3408159) (lf 136355548954736)) (node (lf 7046832169) (lf 972895731106496662) (lf 3359091) (lf 7046832169)) (node (lf 133603213598867) (lf 860261) (lf 105563719991326) (lf 133603213598867)))) (node (node (node (lf 2617319431) (lf 12416639143) (lf 1925227) (lf 14362001443)) (node (lf 47830836387863) (lf 175926223011896) (lf 1761463) (lf 14362001486)) (node (lf 10671562897) (lf 5302214671) (lf 3440955) (lf 10671562897)) (node (lf 1417261) (lf 1558296054712582170) (lf 3383707) (lf 1417261))) (node (node (lf 1006739467) (lf 66524279021593) (lf 9298226494919463764140) (lf 11677777966)) (node (lf 1253401) (lf 11953940565911115726914) (lf 139104664527069) (lf 133055269191766)) (node (lf 864778000343957648) (lf 63228026200147) (lf 3162443) (lf 864778000343957648)) (node (lf 96218744414351) (lf 68725987057741) (lf 117657945423896) (lf 96218744414351))) (node (node (lf 43432789811215) (lf 846779546229620890) (lf 132506990739632) (lf 123157785346106)) (node (lf 102814874558603) (lf 7047094345) (lf 3514795) (lf 1876070)) (node (lf 1482925) (lf 16443416787) (lf 3440993) (lf 1482925)) (node (lf 132504104607913) (lf 9298167940976408625308) (lf 119857237147676) (lf 132504104607913))) (node (node (lf 3422740499) (lf 139100906021045) (lf 68727597867123) (lf 138551351017536)) (node (lf 14832607389) (lf 1053954476615417994) (lf 3178789) (lf 14832607389)) (node (lf 11342766217) (lf 66526963769431) (lf 3342709) (lf 11342766217)) (node (lf 12416622771) (lf 1908965) (lf 119857371365406) (lf 12416622771))))) (node (node (node (node (lf 1138823) (lf 16443187381) (lf 7047274535) (lf 131951999451166)) (node (lf 10403111059) (lf 139101174472885) (lf 139104664576181) (lf 14631329882)) (node (lf 157232243359766) (lf 7315496973) (lf 3244331) (lf 157232243359766)) (node (lf 90068884478223274941366282) (lf 123709622509781) (lf 3449251) (lf 90068884478223274941366282))) (node (node (lf 11208302727) (lf 828762948696850582) (lf 129758144315562) (lf 1335398)) (node (lf 47832446984199) (lf 12953559217) (lf 1693419988130136120) (lf 835662)) (node (lf 15101075615) (lf 53331750412361) (lf 3408193) (lf 15101075615)) (node (lf 7315234829) (lf 120960977617050) (lf 9664512016) (lf 7315234829))) (node (node (lf 10403045515) (lf 101717107875993) (lf 925743) (lf 117659958689846)) (node (lf 32437673631771) (lf 1745101) (lf 139104597278908) (lf 14630568026)) (node (lf 1368227) (lf 133605361377491) (lf 3424599) (lf 1368227)) (node (lf 1450033) (lf 139103322218715) (lf 128653061865496) (lf 1450033))) (node (node (lf 96217938911371) (lf 1548349) (lf 1666395641519816754) (lf 138550948364346)) (node (lf 102815008776331) (lf 14564335817) (lf 3424537) (lf 16241279078)) (node (lf 100617059377319) (lf 14832803989) (lf 3309923) (lf 100617059377319)) (node (lf 63225878454323) (lf 15101305041) (lf 136349911810076) (lf 63225878454323)))) (node (node (node (lf 1204363) (lf 1499191) (lf 66527500755017) (lf 11678277678)) (node (lf 14161436819) (lf 139100905906333) (lf 9298276040563618513076) (lf 1597542)) (node (lf 10671579279) (lf 14832771277) (lf 3391797) (lf 10671579279)) (node (lf 102816082649227) (lf 123709622493337) (lf 3219847) (lf 102816082649227))) (node (node (lf 7305658333200028598407) (lf 35737953558569) (lf 139104396091627) (lf 16644333688)) (node (lf 100615985488019) (lf 680003) (lf 136905641238745) (lf 16643981390)) (node (lf 12953297041) (lf 132505178579089) (lf 3522881) (lf 12953297041)) (node (lf 12685025453) (lf 1810525) (lf 10200834072) (lf 12685025453))) (node (node (lf 13624369291) (lf 1414163272303001642) (lf 843855) (lf 131953610063926)) (node (lf 50031738724379) (lf 43435608825863) (lf 3187075) (lf 136354072559706)) (node (lf 434221) (lf 7852433491) (lf 3440987) (lf 434221)) (node (lf 132503030849709) (lf 139103053766813) (lf 10940022812) (lf 132503030849709))) (node (node (lf 10035389090457605750792) (lf 68723570860061) (lf 16443662547) (lf 119859653066816)) (node (lf 6862900449933387776138) (lf 14564270217) (lf 3490077) (lf 133056611369066)) (node (lf 819747502366670982) (lf 1540279456911474710) (lf 3309933) (lf 819747502366670982)) (node (lf 133603213615283) (lf 106993846205060452603936802) (lf 95668115193886) (lf 133603213615283)))) (node (node (node (lf 1597587) (lf 1396146124410372118) (lf 136905372803241) (lf 1597603)) (node (lf 954862087519248530) (lf 9298023808193998979228) (lf 2039991) (lf 16241942642)) (node (lf 10671595665) (lf 5436465223) (lf 3522871) (lf 10671595665)) (node (lf 6862972516324592599178) (lf 136903761928345) (lf 3441021) (lf 6862972516324592599178))) (node (node (lf 900812294115631238) (lf 66524816023605) (lf 139104127639725) (lf 11677581358)) (node (lf 118209782145159) (lf 1728707) (lf 1711436585663037500) (lf 14362124374)) (node (lf 15100747921) (lf 1008921229187940496) (lf 3293509) (lf 15100747921)) (node (lf 26941189316623) (lf 53332555816989) (lf 10201096216) (lf 26941189316623))) (node (node (lf 918828891648401546) (lf 103916399648939) (lf 132507057856689) (lf 12482887738)) (node (lf 102815008792731) (lf 117661167575234) (lf 3326211) (lf 136354475212896)) (node (lf 1417385) (lf 7852433429) (lf 3318163) (lf 1417385)) (node (lf 132504104607919) (lf 139103053717661) (lf 13087506460) (lf 132504104607919))) (node (node (lf 1543675923) (lf 106115557187741) (lf 16309182643) (lf 128655746220096)) (node (lf 10478164998020038606860) (lf 129207314784459) (lf 3440927) (lf 138555109113976)) (node (lf 7046897705) (lf 1777753) (lf 3391859) (lf 7046897705)) (node (lf 8929043885775664726162) (lf 893029) (lf 13087522846) (lf 8929043885775664726162)))) (node (node (node (lf 1543626759) (lf 100617327796375) (lf 59930565173323) (lf 14362632278)) (node (lf 47832447000599) (lf 175926223011888) (lf 136355683942582) (lf 14630469710)) (node (lf 12953313433) (lf 5302181903) (lf 3506491) (lf 12953313433)) (node (lf 3288703019) (lf 1558295504352788506) (lf 83572547584016) (lf 3288703019))) (node (node (lf 2885804043) (lf 106115288719541) (lf 9298240007367613317292) (lf 131953073193006)) (node (lf 10330573028832560988180) (lf 1679555) (lf 139104664527037) (lf 136353804124246)) (node (lf 1008893188419813520) (lf 63228026216531) (lf 3342667) (lf 1008893188419813520)) (node (lf 96768768688294) (lf 68725987057693) (lf 119856968712216) (lf 96768768688294))) (node (node (lf 43432789794823) (lf 103366643826858) (lf 132506990543024) (lf 12483084346)) (node (lf 120407060603019) (lf 5436416009) (lf 3547567) (lf 15705350250)) (node (lf 1876141) (lf 14295916693) (lf 3490145) (lf 1876141)) (node (lf 132504104607889) (lf 1843297) (lf 123155772080156) (lf 132504104607889))) (node (node (lf 5570224147) (lf 103916399599773) (lf 68727597867061) (lf 639043)) (node (lf 121508719730837) (lf 7315497035) (lf 3195173) (lf 121508719730837)) (node (lf 15637749927) (lf 53332287348761) (lf 3252619) (lf 15637749927)) (node (lf 12685058227) (lf 1941733) (lf 123155906297886) (lf 12685058227))))) (node (node (node (node (lf 1204359) (lf 12685058197) (lf 6913024071) (lf 133051511095326)) (node (lf 14161207443) (lf 106115557073053) (lf 139104933028053) (lf 15033983072)) (node (lf 157232243359758) (lf 14027432139) (lf 3309867) (lf 157232243359758)) (node (lf 102816082665643) (lf 123709622509769) (lf 3506553) (lf 102816082665643))) (node (node (lf 10134610055) (lf 1515577) (lf 129207784521898) (lf 15704809578)) (node (lf 84022336846697872777953286) (lf 106115490054320) (lf 1693419987324829752) (lf 15704342606)) (node (lf 10537345169) (lf 53331750412305) (lf 3440961) (lf 10537345169)) (node (lf 11879686315) (lf 120960977551514) (lf 136349106503696) (lf 11879686315))) (node (node (lf 11476787339) (lf 136902151184565) (lf 876647) (lf 119858981978166)) (node (lf 50029859676187) (lf 1876173) (lf 139104060407996) (lf 128657491050586)) (node (lf 1400995) (lf 120410953375891) (lf 3539287) (lf 1400995)) (node (lf 35737416605713) (lf 123709890977949) (lf 136349643374616) (lf 35737416605713))) (node (node (lf 96217938911367) (lf 35738222026781) (lf 1666395641519685682) (lf 13087801408)) (node (lf 120409073901723) (lf 15638077641) (lf 3522841) (lf 16643981414)) (node (lf 96218610196615) (lf 9003002018649834406036) (lf 3211625) (lf 96218610196615)) (node (lf 63225878470707) (lf 15101272273) (lf 138548935098396) (lf 63225878470707)))) (node (node (node (lf 1335435) (lf 1396146674501828646) (lf 66527500754985) (lf 12215148598)) (node (lf 1220629) (lf 7084401006900703232156) (lf 9150688575524852891828) (lf 15705071722)) (node (lf 10671546511) (lf 15906513101) (lf 3359031) (lf 10671546511)) (node (lf 129205167055019) (lf 136903762026649) (lf 3375485) (lf 129205167055019))) (node (node (lf 13745036271623) (lf 35737953558553) (lf 132507057873101) (lf 16912769148)) (node (lf 100615985488007) (lf 811075) (lf 1121530463204868280) (lf 16912449614)) (node (lf 15100780689) (lf 132506252353737) (lf 3547567) (lf 15100780689)) (node (lf 15906250925) (lf 53332555817045) (lf 100065759117336) (lf 15906250925))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 843823) (lf 136351656640566)) (node (lf 32437673615379) (lf 56630687899719) (lf 3227907) (lf 138553095848026)) (node (lf 10773348927599370633250) (lf 6241853525) (lf 3490139) (lf 10773348927599370633250)) (node (lf 106114751783081) (lf 139103322218709) (lf 100066027552796) (lf 106114751783081))) (node (node (lf 14026940559) (lf 68723839311901) (lf 134706483716275) (lf 123158187999296)) (node (lf 8043492070650799079562) (lf 15638012041) (lf 3522845) (lf 136355146301546)) (node (lf 7046766631) (lf 1540279456911376406) (lf 3285391) (lf 7046766631)) (node (lf 102816619585683) (lf 1089996469384528034) (lf 100066161770526) (lf 102816619585683)))) (node (node (node (lf 873787397950750854) (lf 101717107957927) (lf 132506789159081) (lf 639011)) (node (lf 1237015) (lf 1581121) (lf 1990871) (lf 16644595832)) (node (lf 12953313437) (lf 5436465167) (lf 3359035) (lf 12953313437)) (node (lf 8633859947400709554314) (lf 1558296054712647754) (lf 3506557) (lf 8633859947400709554314))) (node (node (lf 900812294652559497) (lf 66524816023593) (lf 139104396091597) (lf 119858445107246)) (node (lf 7895918115861830975622) (lf 1859779) (lf 1711436585662906428) (lf 14362132566)) (node (lf 15101075609) (lf 1080978823225868432) (lf 3342661) (lf 15101075609)) (node (lf 97318524510375) (lf 68725718605853) (lf 13087473688) (lf 97318524510375))) (node (node (lf 1171471) (lf 103916399648923) (lf 132507057660081) (lf 117660227125306)) (node (lf 102814874558611) (lf 1646665) (lf 3350935) (lf 138553498501216)) (node (lf 1482921) (lf 14564368595) (lf 3375457) (lf 1482921)) (node (lf 132503030849681) (lf 139103053652125) (lf 10469621788) (lf 132503030849681))) (node (node (lf 1812111379) (lf 139101174472891) (lf 133605898215603) (lf 133053792796736)) (node (lf 12684861595) (lf 129207314768011) (lf 3490079) (lf 12684861595)) (node (lf 11879653543) (lf 53332287348821) (lf 3424627) (lf 11879653543)) (node (lf 8929061900174174208146) (lf 958565) (lf 10603839518) (lf 8929061900174174208146)))) (node (node (node (lf 2617434119) (lf 12282388647) (lf 130307900137643) (lf 14631067738)) (node (lf 47830836371475) (lf 175926222979120) (lf 2039929) (lf 15033172046)) (node (lf 15100797081) (lf 12322785372643846045710) (lf 3522875) (lf 15100797081)) (node (lf 7315234859) (lf 121510733373595) (lf 85771570872336) (lf 7315234859))) (node (node (lf 5033287691) (lf 101717107974297) (lf 925803) (lf 105565330604086)) (node (lf 10330573028832560988168) (lf 1745091) (lf 139104127525053) (lf 138552827412566)) (node (lf 352291) (lf 63227757748243) (lf 3359055) (lf 352291)) (node (lf 96768768688270) (lf 105180088500219139439820828) (lf 123155503644696) (lf 96768768688270))) (node (node (lf 96216999387275) (lf 103366643826842) (lf 132506722107568) (lf 128655343566906)) (node (lf 120409073885339) (lf 7047159881) (lf 3383707) (lf 16644874360)) (node (lf 1876149) (lf 14832836821) (lf 3514795) (lf 1876149)) (node (lf 8855301943827363070096) (lf 193520556802136) (lf 10469818396) (lf 8855301943827363070096))) (node (node (lf 5570256915) (lf 139100906021037) (lf 112434676557187076642734132) (lf 1597518)) (node (lf 8117414155484147122316) (lf 6241787981) (lf 3227941) (lf 8117414155484147122316)) (node (lf 12416589993) (lf 66526426882073) (lf 3375481) (lf 12416589993)) (node (lf 12148170901) (lf 2007269) (lf 15369224222) (lf 12148170901))))) (node (node (node (node (lf 1335431) (lf 16443220149) (lf 6912794663) (lf 136350046027806)) (node (lf 12013756563) (lf 139101174472877) (lf 139104933028021) (lf 1876163)) (node (lf 157232243326990) (lf 14832738507) (lf 3162419) (lf 157232243326990)) (node (lf 129204361732267) (lf 136904298930391) (lf 3539321) (lf 129204361732267))) (node (node (lf 11208351879) (lf 35737953558581) (lf 1941613) (lf 16241279011)) (node (lf 100615582834835) (lf 581699) (lf 16712114361) (lf 16107044942)) (node (lf 12953297049) (lf 53331750363153) (lf 3473729) (lf 12953297049)) (node (lf 12684992683) (lf 990912328639266970) (lf 138548129792016) (lf 12684992683))) (node (node (lf 13624270987) (lf 136902151184553) (lf 876623) (lf 123157516910646)) (node (lf 50029725442067) (lf 1026937276964864194) (lf 1139544861982818492) (lf 131956025983066)) (node (lf 1466531) (lf 8929188018558074372242) (lf 3359067) (lf 1466531)) (node (lf 35737416572945) (lf 139103053766869) (lf 138548666662936) (lf 35737416572945))) (node (node (lf 711647915559436422) (lf 68723839311931) (lf 1666395090623021106) (lf 12885540928)) (node (lf 120409073868947) (lf 14027399305) (lf 3375389) (lf 16912449638)) (node (lf 100617059360903) (lf 1761367) (lf 3309929) (lf 100617059360903)) (node (lf 92487031301390908245950482) (lf 123709823844560) (lf 10603487262) (lf 92487031301390908245950482)))) (node (node (node (lf 1597579) (lf 1396146674501828630) (lf 108807456308923179341512744) (lf 12483584058)) (node (lf 29139004497941) (lf 9298023808194401697964) (lf 2040051) (lf 16107724912)) (node (lf 87421510402190) (lf 15906611405) (lf 3424567) (lf 87421510402190)) (node (lf 129204361715851) (lf 136904298930377) (lf 3391869) (lf 129204361715851))) (node (node (lf 22541666230281) (lf 66524816023607) (lf 132507057873069) (lf 105564793733166)) (node (lf 118208171532423) (lf 1630403) (lf 2072701) (lf 119861129461846)) (node (lf 15101075613) (lf 132505178546321) (lf 3178821) (lf 15101075613)) (node (lf 15906349229) (lf 53332555817037) (lf 102264782405656) (lf 15906349229))) (node (node (lf 15944059559947) (lf 1414163272302936090) (lf 647215) (lf 105565599039546)) (node (lf 32437673615371) (lf 56630687948871) (lf 3260675) (lf 15033221216)) (node (lf 1384611) (lf 7852466261) (lf 3539291) (lf 1384611)) (node (lf 97318524493969) (lf 139103322218701) (lf 102265050841116) (lf 97318524493969))) (node (node (lf 14027202705) (lf 106115557187765) (lf 16309313747) (lf 15369502784)) (node (lf 1286173) (lf 1663051) (lf 3359007) (lf 138554169589866)) (node (lf 3825606697) (lf 1540278906820018198) (lf 3482023) (lf 3825606697)) (node (lf 133603213631667) (lf 827491) (lf 102265185058846) (lf 133603213631667)))) (node (node (node (lf 1105927) (lf 12416639155) (lf 1117020815994978472) (lf 1335374)) (node (lf 30238650343447) (lf 35738222010417) (lf 1990839) (lf 16913031292)) (node (lf 15100797085) (lf 5302214727) (lf 3391803) (lf 15100797085)) (node (lf 8633913990596238000266) (lf 1558296054712647706) (lf 3539325) (lf 8633913990596238000266))) (node (node (lf 1138699) (lf 66524816023577) (lf 139104396091565) (lf 15369355310)) (node (lf 7896026205551422750854) (lf 630857) (lf 1711436585126035516) (lf 128657222615126)) (node (lf 15101075601) (lf 1728595) (lf 3342663) (lf 15101075601)) (node (lf 97318524510351) (lf 68725987057749) (lf 10201186328) (lf 97318524510351))) (node (node (lf 43431850270727) (lf 103916399583387) (lf 132506990739664) (lf 119859250413626)) (node (lf 120407060603027) (lf 5973352521) (lf 3449251) (lf 835685)) (node (lf 1876137) (lf 14832804051) (lf 3408225) (lf 1876137)) (node (lf 132504104607917) (lf 8265136760400524181660) (lf 117658213859356) (lf 132504104607917))) (node (node (lf 1812127763) (lf 103916399665309) (lf 2007157) (lf 136352327729216)) (node (lf 14832345243) (lf 981896882577490058) (lf 3522847) (lf 14832345243)) (node (lf 12416524455) (lf 53332287348809) (lf 3539315) (lf 12416524455)) (node (lf 93091568025198314593337364) (lf 1876195) (lf 117658348077086) (lf 93091568025198314593337364)))) (node (node (node (lf 4764917767) (lf 12282388631) (lf 129758144512202) (lf 15033720928)) (node (lf 47830836371463) (lf 106115557171377) (lf 1693419988130267224) (lf 827470)) (node (lf 12953313425) (lf 1712209) (lf 3350935) (lf 12953313425)) (node (lf 7315267629) (lf 120410684874907) (lf 100065222246416) (lf 7315267629))) (node (node (lf 2885902347) (lf 106115288719529) (lf 925799) (lf 13087719478)) (node (lf 7969822186296669536392) (lf 1679561) (lf 139104597410012) (lf 123159932829786)) (node (lf 417827) (lf 102158438020455122562727954) (lf 3162451) (lf 417827)) (node (lf 96768768655502) (lf 123709890978005) (lf 10201374744) (lf 96768768655502))) (node (node (lf 96216999387271) (lf 103366643761306) (lf 1990771) (lf 133053390143546)) (node (lf 102815008776339) (lf 14027399367) (lf 3457297) (lf 15704342630)) (node (lf 1026919682631073954) (lf 16443449557) (lf 3539297) (lf 1026919682631073954)) (node (lf 1466419) (lf 193520556802128) (lf 128653330300956) (lf 1466419))) (node (node (lf 5570453523) (lf 139100906021021) (lf 139104933028083) (lf 14362001475)) (node (lf 1302559) (lf 5436448781) (lf 3309861) (lf 1302559)) (node (lf 15637815465) (lf 66526963769417) (lf 3408249) (lf 15637815465)) (node (lf 16443154611) (lf 57731273482279) (lf 10604036126) (lf 16443154611))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x110621f84410d45 0x18e237ac2e3058d 0x18ea221c6e10886 0x110e221843f089a) (w 0x148431dc59909dd 0x170237cc1030def 0x34408146fb8702 0x14ae26d852a8dfb)) (q (w 0x1bee37286fb0d9d 0x149437fc5830b01 0x1c0e2c185588e03 0x128c1f085818b02) (w 0x1c1e21f85fe8e0b 0x15f2384c63b0aa9 0x8dc251470b8b32 0x1c3e38483e08e1b))) (q (q (w 0x13fa28ac5990a29 0xae40a685330aa6 0x1c2e385850c89ff 0x1c4615882b5083d) (w 0x1bc6378843f0dc9 0x70227bc4db09ed 0x10fc3614713831a 0x28437e46c78d8e)) (q (w 0x10f422286e08e2b 0x1c5e0688104887b 0x1c660a381f10029 0x79c27c85890a0d) (w 0x2c40874507829a 0x1c6e117820c8163 0x41a38ec5150a41 0x10ac22b471f89e6)))) (q (q (q (w 0x15442bd85308e43 0x107a1dec3bd0572 0x16442ab45318856 0x1c8e1ef85518b1e) (w 0x186e340861b0029 0x156a26ec4dd0b19 0x1c9629486818aba 0x135c287472787be)) (q (w 0x137626e84ee89af 0x13be2c785910a45 0x36c00a47298536 0x16642a3472b81ae) (w 0x146a396c5550a8f 0x164428b472f89b2 0x1532398c4f10a2f 0x1cac32b454d8e5e))) (q (q (w 0x52395c6510c1e 0x36430ec6830c3a 0x1a0e39580dd01aa 0x52395c5470b19) (w 0x52316c62d0d2e 0x52308c6650c22 0x5230fc61f0d0a 0xb1a307c6510c1e)) (q (w 0xa6a328c3cf079a 0x4c07546658e4a 0xacc1d04685801e 0x166428646978562) (w 0x1cbe38084a28a1b 0x844399c50d0a41 0xfec1fe84be8e6b 0x1ce62c185428e6f))))) (q (q (q (q (w 0x1cf61b6873b89e6 0x522a0c5990a81 0xb1a306c63f0c1a 0x15042aa463f8792) (w 0x1d062c8858e8e7f 0x1b4a26cc4d909e9 0x13d6323866d045e 0xae2080c73d0201)) (q (w 0xff426047438a5e 0x1354280474587f6 0x6340dd44d5829a 0x1d1e031810e8a03) (w 0x634211474981c6 0x1d360e982a48e97 0x152229ec5990a79 0x160c38f45498b22))) (q (q (w 0x3ec049450f8a1e 0x41a049c20506c6 0x10fc34740fb8e7a 0x112c2fa43638d16) (w 0x111c300468f8bfe 0x9942f2471f8bea 0x9942ee474f84ce 0x113c33347518cb6)) (q (w 0x18c400a47538c5e 0x112c35a460b8c16 0x185c00a46318d32 0xfa430046178cfa) (w 0x50c0b443e98c0a 0x1164172841682d3 0x10fc374475588b6 0x7340df46e9888a)))) (q (q (q (w 0x30c2ee475782c6 0x96a3acc65b0bfe 0x11723adc26f03d2 0x1afa3aec2e305d2) (w 0x1afe2ed86d5076a 0x15c22bac5830ae9 0x3e414945718b32 0x1d7e27782988b33)) (q (w 0x1b8a21cc3fb0871 0x13223b0c6b5092a 0x427c87638b12 0xe042514765829a) (w 0x15ce2c885728ecf 0x116a2bec5710af9 0x77c11147698386 0x132c26480008ed7))) (q (q (w 0x119623c84648993 0x132e108870b0949 0x7040df81a5032d 0x1dbe13182988edb) (w 0x1dc60a181450381 0x8bc2e2476d8eda 0x1c741274773845a 0x76414882a48eeb)) (q (w 0x14723bbc15302aa 0x124435544db89b6 0x8c43b3451d8d32 0x5241fb83ec8ecf) (w 0x12402584248ef3 0x116c17283328ef7 0x11c212477d88b2 0x1604252477f808a)))))) (q (q (q (q (q (w 0x1e0e21584208f03 0x12fa3c2c18d0379 0x123c1f647878856 0x1e2e24b83ec8f13) (w 0x12321e3c3c70c7d 0x7fc261463f86be 0x1e3e07383a28f1b 0x1e462628207097d)) (q (w 0x1e4e0d381ab0379 0x5aa3cac1750379 0x6f40e081750052 0x1e660f2824c8f2f) (w 0xa923cdc359068d 0xd84262479d847e 0xac415983a88f3f 0x14fe2c4853e8f43))) (q (q (w 0x1ab229cc5890a71 0x8c433b47a388f2 0x1e961a183a88cef 0xe823d3c3c1058d) (w 0x9ac2e847a98782 0x1eb618383a28f57 0x105a3d7c15903b9 0x1ec622b845b02fe)) (q (w 0x1ece1c18385058d 0xb1a3dac1ab0519 0xefc3d3438f871e 0x1ee61be84a28f6f) (w 0x1d8c29747bb88f2 0x52297c2b90002 0xcb4163414f829e 0x7be0f782608ec7)))) (q (q (q (w 0xe821afc35f097d 0x19941ee47bd86aa 0x130e1e184c28ccb 0xd4c18181a309fd) (w 0x12d425b8233046a 0x163414c80f101e6 0xea2273c52109ce 0x26408147ad8f5a)) (q (w 0xbc11c80bc8f7f 0x8e624a83ec805f 0xfb613680c509cd 0x1efc273c731049d) (w 0x143c10747c18186 0x1f0e13682988a1f 0x1162397c72f0531 0x1cfc1f047c583b2))) (q (q (w 0xe2c163473f86da 0x102422e438b8722 0xa7425283918386 0xe241c747c7846e) (w 0xca619487628713 0xe3e0ff820704b5 0xc94387c70f0209 0x30c081476380b2)) (q (w 0x2641bd873c8f93 0x1e540e047cb8f7e 0xe5c39683dc8f2b 0x134c28f853a8e5b) (w 0x107a29dc00105e2 0x112c31c47cd8862 0x150c38183dc8c73 0xdac39d81068a87))))) (q (q (q (q (w 0x28439e81028e07 0x1cf60ba81688e77 0x163c2c8855707b9 0xae23e7c4b10b1f) (w 0x13bc25b45358a6a 0x157c29587c289df 0x144e29685128f87 0x9323e1c7c307b9)) (q (w 0x165425b47d184d6 0x4122adc55b0aba 0x12da3e9c3df0e12 0x28408147238e46) (w 0x156439c836a8fab 0x1ea617987a88faf 0xa6215cc5330571 0x3a41d44533846e))) (q (q (w 0x1f6e38082988fb3 0x120624083cd097d 0x11623eec2630549 0x194425f47df8812) (w 0x1f8e11b872e8fc3 0x1de23f2c0590209 0x51c0fa4779856a 0x12361fe848c83eb)) (q (w 0x7ca157c2af05a5 0x5140c941f3828e 0x65e0a281968327 0xbda0cac1450329) (w 0xacc1a342d38562 0x5ae0a1816a85ef 0xbe21a3c3fd0915 0xfec21d42f98562)))) (q (q (q (w 0x105e1fc84168877 0x18fa159c2b30f35 0x5243c4448b87fa 0x1e260a4878a8c7f) (w 0x60a11cc1490471 0xfc42074183827a 0xbc615482f0881f 0x79a23ec3f508f9)) (q (w 0xfcc21441e7827e 0xcfe155833e8853 0xfaa168c2a705a1 0x1dc43cb43eb8282) (w 0x141e09f85068ee3 0x229dc2a90a75 0x134c00044d189a2 0x1336266800089a7))) (q (q (w 0x532000c4cf0001 0x13ec0a644cf89f2 0x53627e814c89f3 0x13a20fbc50b03ed) (w 0x16440fb44e98b22 0x138e2c184e283ef 0x13aa26fc56f09bd 0x14b427244eb8aba)) (q (w 0x13b629684ec89cb 0x13e227dc5890ac1 0x15ec26644f98b16 0x5362bd814c899b) (w 0x1342000c56d0001 0x154c15c44d18aa6 0x134e28f84d28573 0x520a1c1430029))))))) (q (q (q (q (q (q (w 0x52400a415182a2 0x5160a280148293 0x520a3c1470029 0x188c00a44fd8bd2) (w 0x147e31480148a17 0x52296c5cb0029 0x189400a45538c56 0x1e003815e802b)) (q (w 0x57a006c00d02bd 0x184c0af40118022 0xfbc15683ea82bf 0xfae15a863e855b) (w 0x8e21f7c2b50f11 0xad40a44239856a 0x57e343815e8293 0x142a27ec5f309f9))) (q (q (w 0x1a4c28f450b8d16 0x14b62e9852c8a3f 0x522a9c6950aa5 0x32c3e840158d1a) (w 0x3400381468abb 0x15b613282988ac3 0x13fa2b7c4350fc1 0x652205c40b081a)) (q (w 0x10d43d841958092 0x137626e84b6881b 0x129227fc1c30535 0x70c204829d0e02) (w 0x182a2bdc45b08ae 0x160e0068011000e 0x1f722c4c2750989 0x1cac1cb458b844a)))) (q (q (q (w 0x91412385828b23 0x164425a45cb8c6e 0x12c22c8c26b0196 0x1d041ca84610836) (w 0x9b439484b48837 0x10ea2e9c479076a 0x9c0a145e98352 0x184e04c836a8c17)) (q (w 0x188e21482b90ad5 0x13e627c8565081d 0x40616780590201 0x18ec37f85210f8d) (w 0xed42c8456589e6 0x121624284be8b23 0x189606283b5072d 0x1232314c2070989))) (q (q (w 0xc3c3d8462b840e 0x12fc31584c48c7f 0x1a1e183841e8c57 0x103a2c1c6370b05) (w 0xf54163417382e6 0xd741af43d387a6 0xf562b4842886bf 0xb9622d82e508b1)) (q (w 0xcfa2b4c1db08b9 0xcfe1b4836d00f6 0x5ce24f81730945 0x18de21682f3083d) (w 0xf7234ac58f0969 0xe9a394c2990e4a 0x97a1d3c0e905ea 0x1f5c1ee472b84ea))))) (q (q (q (q (w 0x1e2e23484208f13 0xf723cbc2650cc9 0x7ec0f9479b8776 0x1c823e3c26104be) (w 0x97a3e8c2e305d2 0x22417b47d781b2 0xbcc3d487dd874a 0xfb21e0c2c30782)) (q (w 0x62421d43ed876a 0x18aa3f0c425083e 0xc3c2f447e7886a 0x60a2f4c41f084a) (w 0x1c8a3f4c14d0a06 0xdba3f5c3bb04d6 0xb1a04ec33d013a 0x1bd219ec393071a))) (q (q (w 0x115a1b7c35d0616 0x1f741d0438d885a 0x1bd613382988727 0x1f323eec2670535) (w 0x9f426247cd85e6 0x21c0f947ed8866 0x1cfa3f7c25b04be 0xa2c26247f18132)) (q (w 0x1fd619487208fe7 0xe323fbc2670cc9 0x1d7c25a438d8652 0x1fee04b81028ff3) (w 0xa923fec4370981 0x18e431947ff84e2 0x14dc15b82d08c73 0x10403b84d30a76)))) (q (q (q (w 0xda41ca8397003e 0x14e4178404186d6 0x10cc26042b78e86 0xf1c24282c685a3) (w 0x121623b84ac85e3 0x10c616384310c55 0x12d2020c33b0081 0x11e425a45378aa2)) (q (w 0x15462c083dc8a73 0x1d9a2c0c2c107ad 0x28408348018aa2 0x1f441af82c69007) (w 0x7c4130435f8856 0x95612a83a2900b 0x15542a085470081 0xde41f0404187ba))) (q (q (w 0x1f9e16187e6900f 0xda2404c33b06d5 0x11e4397480b8676 0x26419d87028e5f) (w 0x10c632884308e07 0x1302287c0970a1d 0x156c1ee480d8906 0x20461dd8694901f)) (q (w 0x1922409c0cb072d 0xec43fb443f887e 0x20560c5825e8fef 0x1f0a40bc19b049d) (w 0xeec33247c38776 0x8dc326481984da 0x20760c682609037 0x12da40fc2650535)))))) (q (q (q (q (q (w 0x112c324482184d6 0x1f72412c6411047 0x33c26944ef89de 0xecc3cb44d3819a) (w 0x97c0fd8260904f 0x10fe21f864a9053 0x102325c1d30375 0x17c0df482b8762)) (q (w 0x20be0688762905b 0x702418c18d04bd 0x20ce0c7879502d6 0x1e9a41ac3b107b9) (w 0x11e429b47a786ba 0xe9404483a08a6f 0x3ee04c80fa8113 0x1cba41bc1d5037d))) (q (q (w 0x7ac12d483984ce 0x108418482d29077 0x5ec0b5483d884a 0x97c043825a907f) (w 0x210e06281049083 0x11ae23583590919 0x7ca422c3c70745 0x72c3aa484783fe)) (q (w 0x15f4230484982a6 0x1dd63ba829a8afb 0x982425c1fb0525 0xa7210dc1c10436) (w 0x62c3e347358e6a 0x5140a181c0909b 0x1cd61168734909f 0x832428c30f0875)))) (q (q (q (w 0x75c3ff485383ca 0x215608885d48fff 0xe9242bc1af0875 0x21663ec82f706ae) (w 0x7d2386c37d0e19 0x1443b2485b83f6 0xc24212404f809e 0xabc01540518842)) (q (w 0x1d96050836a8613 0x194c2fa80c30ba9 0x217e217842090bb 0x144210885704bd) (w 0x7340e4800690af 0x5140a181ba90c3 0x218e0af800d000e 0x182a432c3790e59))) (q (q (w 0x182e0de81bb0086 0x4443148679082 0x219e433825e90c7 0x3427e4869830a) (w 0x17f400885fd000e 0x13041b0848c90d7 0x44308486d898a 0x21be3378007001a)) (q (w 0x116422e830d0871 0x164623c8590861b 0x19a22a8c5510945 0x20f2438c671059e) (w 0x80412d487387de 0x5f40bb81ba90eb 0x219619d886482ef 0x1eb61d487ad05f1))))) (q (q (q (q (w 0x1db23cfc79f0919 0x21223b6c1c1030e 0x10cc2104877886e 0x97a43dc18710f3) (w 0x21d23c9c1850f26 0x1e7c1a3487583f2 0xec41d985e4868f 0x21f6194845c8f3f)) (q (w 0x98243fc42b08b1 0x19408741b98372 0xd143d640af815e 0x220e1d8872c9103) (w 0x1e7c2ec83bb0d99 0x1e8e3d186a88f3f 0x1302364c4790d91 0xb3c320447f88fe))) (q (q (w 0x150e2a18808910b 0x20f2443c0470f49 0x634212483d831a 0x1afe3cf86be9113) (w 0x6fa416c1651059 0x21aa445c0250052 0xf5a446c1d10396 0xf4c1858651078e)) (q (w 0x11342f5488f86c2 0x224e0c3885e9123 0x116244ac2c30665 0x1140cb489782fa) (w 0x18a43c34899837e 0x223c26246298856 0x9e4260488f8982 0x10ac38f489b890e)))) (q (q (q (w 0x180244dc89b113b 0x2234448489f888a 0x224443f889e9123 0xf9a448c4130bfe) (w 0x224443548a18652 0x64a44dc89b1123 0x107c43f804d111a 0x17fc44f842b0842)) (q (w 0x104c0aa85fd07d6 0x227426048a39136 0x227624384ad0402 0xfa4452c42b0981) (w 0x15d4126846704c6 0x204c2a7854b09b6 0x17e42e4833b0196 0x17cc1d583c707a6))) (q (q (w 0x227a1f4c6050bfa 0x7941f4854b8f0e 0x123c2f685f70c0a 0x227420884930922) (w 0x228c43584870bfe 0xe221f4c89b0bde 0xe262fe85f30ade 0x152e2ff84ab0a95)) (q (w 0xa0c2f88769104d 0x172416384350982 0xf4c1b7835d0bf2 0xe242fd854b078e) (w 0x104c20884ab10d6 0x226c2f785fd0be6 0x1c7a1c4c3e906e6 0x17cc2fe836f0e42)))))))) (q (q (q (q (q (q (q (w 0x1c7a1c4c38907d2 0xe2444884870f0e 0xcbe19782c68713 0x16b21f4c0dd0745) (w 0x16f2255c64d06fa 0x1b4a2a5c37906fa 0x15be2a585c506f6 0x17e635883810b71)) (q (w 0x17f616082c30669 0x15be2b785f90d75 0x19362db837b0d31 0x1160df80450375) (w 0x43a34cc4f7020d 0x6e605581ed0372 0x1ac61d583a30d7d 0xfaa3b4c3850f4d))) (q (q (w 0xfdc1f743eb87ee 0x8e61fb823887df 0x15822a5c54b0bf1 0x56c43b45618022) (w 0x1e9e1bd87f08bf3 0x102a154c2a9056d 0x13416942b787e2 0x1582205c41f0842)) (q (w 0x56c424456182be 0x209e005884c8fe3 0x3ae001800501d5 0x169a424c3ab0745) (w 0x1752426c6ad064a 0x65a2cec59d064a 0x107402681978352 0x6ec022819690ef)))) (q (q (q (w 0x224611d82a4832f 0xafc21c489b90c6 0x227618282d28873 0xfdc16283fb0815) (w 0xfe41fd8458913f 0x1ab416786e69147 0x88c24b885a914f 0x105a42dc005004a)) (q (w 0x12430544178872 0x22a623c88108873 0xcd41f348ab84d6 0xd5e16082c306ae) (w 0x108420f804d0325 0x15e02b806a8327 0x10ea035c29f0981 0x213a14fc42100a2))) (q (q (w 0x2184006843b8022 0x213e0e481cd02be 0x1c00680110aa5 0xe7420f46dd8dba) (w 0x94c11148ad8856 0x22c60c381ba915f 0x218a021c04300cd 0x972459c27104de)) (q (w 0x9bc0ac875b032a 0x20c0b48222832b 0x10ac2c44083800a 0x1e760ec879c8b13) (w 0x1ff621b83470ff9 0x1c00680110291 0x7a42b048b587ee 0x91c0e682a4916f))))) (q (q (q (q (w 0x12ae25586429173 0x1f8245dc18d10cd 0x1f8615a82b10576 0x97a3ecc2f50fb1) (w 0x6f213dc8b704f6 0x9ec13048bd83aa 0x9dc0f4825884f7 0x9cc06a8258917f)) (q (w 0x223644681ba9183 0x108245fc0d9117d 0xc32461c29f035a 0xcdc424430d882e) (w 0x14de29b83dc882f 0x2232301c7070c05 0x11142f58601031a 0x17ae0bd85ff089a))) (q (q (w 0x1174213831f0e45 0x180c0ec85eb08b2 0x9c4137886b04c6 0x9d430485fb0776) (w 0x182a138c2730b92 0xb3c2fa45eb81ce 0xdf404d84ca8beb 0x79410744cb8462)) (q (w 0x21d40bb88b48c03 0x1c1e13c825c8c07 0x1c8e024804d0f49 0x4400680070029) (w 0x1c0a246db8db6 0x1c30b47a58022 0x21ae3508011001a 0x22360ec81650375)))) (q (q (q (w 0x116422e84350665 0x23160ec82a4886b 0x231e22684490dbd 0x1c5c464c0c30bb1) (w 0x112436d48cb820a 0x20604087ac919b 0x10ac467c8c70c71 0x2332468c74d0982)) (q (w 0x1c2c181450f06 0x22d40af8011001a 0x1d3446883fd090e 0x160e15281d7118a) (w 0x142c3c184450db5 0xa1c0af88b5028a 0xa8c45148c58506 0xa1c1418007119b))) (q (q (w 0x233400648d18b06 0x160c1438283118a 0x233400848c591a2 0x160c1418287118a) (w 0x1f1625d87c4918b 0x1f14256875d0869 0x231420981d90b06 0x1a9416787ca886b)) (q (w 0x30c24886df0d6e 0x1b4432e85df0b86 0x4c443f828904ea 0x104c21a811f0712) (w 0x160c14388c503b2 0x10d622386a28713 0x34446445c3888a 0x1f16222865a8da3)))))) (q (q (q (q (q (w 0x12b21c4c5c30711 0x116422e84bb07ca 0x23140ec84130712 0x11242e541d98b06) (w 0x57c0a181450c96 0x3400880070db6 0x9141fd842b086e 0x11621c4c1d9048e)) (q (w 0x12a4253838900d6 0x9d412d406b83b2 0xe26226850a83b3 0xf960b081810375) (w 0x129e05080970b71 0x12a606580d10b91 0x195225dc0c50b9d 0x160e2d785ef0132))) (q (q (w 0x129c2d680990c85 0x44003850a894f 0x21e22dcc6d9001a 0x26c39a41898312) (w 0x172e11682988b93 0x92c126803f0305 0x1956227869c8c87 0x1ad236dc0611179)) (q (w 0x10a235bc6b7088a 0xedc15c44298ad6 0xee41db85348573 0x1cd617a84248ad7) (w 0x186a15cc3b90571 0x1d7c259487981aa 0x23160c781bc8ebf 0x1322464c44d0d69)))) (q (q (q (w 0x5341ea44c9819e 0x10b41798422829b 0x13e027806887ab 0x422034c055037d) (w 0x14ba084c24f0e62 0xd4c039801b05ae 0xf7c25a82ff0072 0x3c4082810307ba)) (q (w 0x1364340858d01e6 0x93428d851509d6 0xe613580c30776 0x1ce0fd81f90e99) (w 0x7e617682e708b9 0x20fa173c2e5078d 0x14842e542ff804e 0x11f21a9c7fb0c76))) (q (q (w 0x7ec3c6434b8696 0x11f623b878683f7 0x172e29085150f31 0x116c3ae830f058d) (w 0x132606684c8861f 0x119a3aec3b10969 0x15e415684630696 0xd2e26784d509f6)) (q (w 0x17da27dc42b08b5 0xd741874579894e 0xd761b983e6861f 0x1e360d281ad0845) (w 0x1302195c32b065d 0xbc2101c2030402 0x1054163432f8c6e 0x178423c85e4882b))))) (q (q (q (q (w 0x10f437486de8bc3 0x1ba61178298887b 0x1bae37584470d51 0x200a3fdc44f0d55) (w 0x111400a48cd80b2 0x62c3eb48d18a16 0xde419286aa8faf 0x215a469c3dd07be)) (q (w 0x1114376485790be 0x235637b81048ddb 0x6cc46bc1bf0c71 0x6ce0e1805502c2) (w 0x18e246cc41308b9 0xc9c2b548db8c16 0x6ec31c432787c2 0x8ac0e3829c91bb))) (q (q (w 0x238622686e691bf 0x63412f884b04c1 0x23960f4829291c7 0xf72473c74d0c71) (w 0xde42d248e986f2 0x201a469c8d307ba 0x201a475c5e30b3a 0x23ac1dd86f3109a)) (q (w 0x113435148d391a6 0x23b631c88eb889e 0x16b2477c44b0d39 0x16c22d6c7731036) (w 0x16a22d8c7730cee 0xd9e1b384a70136 0x19de0af800d0f49 0x108a3b9c31f09f5)))) (q (q (q (w 0x1bb4372442385ea 0xf8418f857a8ddb 0xde411787288f4b 0x1e961bc87a48e53) (w 0x206e1fa83f1093d 0x3b243cc0d910f1 0x1582478c003000a 0xde425241ff83fe)) (q (w 0x8bc35548f3845e 0x89c26a48f58c82 0x14ec166809c91ef 0xe6c1d683af0552) (w 0x19da04ec33b072e 0xb360bf82a9834a 0x53e15882f5029d 0x4400680070c39))) (q (q (w 0xa940ed813a872f 0x16dc1c086aa83b7 0xe5e36083968737 0x7621c0c3810cc1) (w 0xeb63a288b70cee 0x1efa1c0c3810b5d 0x178a1d7c5b710ba 0xeec356453b8776)) (q (w 0xec442646c18baa 0x1bca47cc3e107ba 0xdec2e0453b8a76 0xa14140839691f7) (w 0x64e2158192872f 0x1884344882b0dc5 0x1b32415c6c30dce 0x65247ec66301a2))))))) (q (q (q (q (q (q (w 0x644212419583d2 0xd1c14382d091ff 0x14da168c2870866 0x1bf42ec434784d6) (w 0xde440845d98f92 0x177435a890188f2 0xe4a481c6e70dc6 0xbce16182f30bd2)) (q (w 0x65431488ad01d9 0x97433b80830092 0x1d143ff88b703b2 0xeec2ce408384ea) (w 0x82c1b340ed909a 0xb460ac82d086cf 0x216a1c6c2c50719 0x228c3aa45e9804e))) (q (q (w 0x5660ac87fc8eab 0x6e21aac35506ad 0xfcc31141b981be 0x5361f9814c86af) (w 0xc3a1c6c2bb0719 0x18dc179430f9146 0x154c454862c85e7 0xf72311c51f0a5a)) (q (w 0x1582076c3e101da 0x1d6c210825b07f6 0x1ff616088948eb7 0x1ffe05680ab0289) (w 0xa9c348880b0cfd 0x85e10b825a854f 0xf5c15f830b0f61 0x57426284c106c2)))) (q (q (q (w 0x15242b9841a909b 0x152622686e28837 0xf9a2b9c5f50bfd 0x130c245848d0bfa) (w 0x7b4460448b8786 0x130e0d7829e891b 0x32e2ee80cb0d85 0x186c2a983790c45)) (q (w 0x14022fac0a70c3e 0x7b40a3450182c6 0x188e0c6875a8bfb 0x1104370844b0d4d) (w 0x6343f088668883 0x1ad41be85c08d4f 0x85408582588dc3 0x218c0d481bb037a))) (q (q (w 0x74c11d87551146 0x42e31c879d0e9a 0x228c43181a9042d 0x76c0e9823b0eaa) (w 0x1e74475810b0c72 0x90447341db8882 0x16d438185f28483 0x182c34188790d26)) (q (w 0x85402a848d04b2 0x6ec0de81db02ce 0x1d5445188630352 0x18e43a681d30476) (w 0x15bc3ce82490216 0x42e47584410482 0x3b42ed826b0cb1 0x16143a086810966))))) (q (q (q (q (w 0x76e23c84a30afe 0x85637784450dcd 0x47c37686eb03b6 0x1d620edc56f022a) (w 0x13dc08283af0896 0x129438f86310b0e 0x117420486ed0ade 0x1540e9813b00da)) (q (w 0x16cc26983268493 0x16f42cd85bf0b56 0x12c42c18099013e 0x1d043408107020a) (w 0x161c2bf858509ee 0x85435b84790946 0x4ac376871f0dd6 0x6f402a81db0492))) (q (q (w 0x218c21381a9085e 0x89411d87551146 0x42c31c874d03a6 0x1104120856f0f3a) (w 0x434457410b91d6 0x22cc0b187570376 0x43615182a11146 0x41c35884dd0429)) (q (w 0x109c04a80b5010a 0x94c12b845b0446 0x154036805f04e2 0x14040b187570376) (w 0x434451813b1166 0x98c22088eb0c72 0x42c13982a30542 0x88c44585f4816b)))) (q (q (q (w 0x58c0dd804504a6 0x98c31c88a31166 0x2d413982a30542 0x2d6085844111d6) (w 0x2082086c30d0ea9 0x194c2ea86c10e82 0x240c076844b0aae 0x76e47786ce8277)) (q (w 0x4ec120c44b0d59 0x109c09dc1db1206 0x1bcc29d880e8493 0x47c12442598da6) (w 0x1a3a124c42704b2 0x9c62cb84f7020e 0x12dc25983bb0bc1 0x112c07d85c0861b))) (q (q (w 0xebc1f083150626 0x165c2ca84f70d02 0x76c3478631061a 0x229c3e54327884e) (w 0x18242e386630186 0xc9c36a86bd0bca 0x1d5421382590492 0x1ddc2b782a304c6)) (q (w 0x110408582a1016a 0x1142f480668493 0x218c0b18757064f 0x4ac08a8281050a) (w 0x18e415188a30492 0x42c15088eb016a 0x4ec12c42498882 0x4ee3aa842704c6)))))) (q (q (q (q (q (w 0x183c29680c30211 0x17a404a80a709fa 0x114111818100aa 0x29e13181bb037e) (w 0x2fa019c1f90065 0x29c0b380330442 0x1cc102813b06e6 0x1ddc3aa81af0522)) (q (w 0x924098811b024e 0xa8415180b50c72 0xce22088eb0216 0x22444318185042d) (w 0x74c451879d0e9a 0x88c445806680e7 0x1d5c0dd804504a6 0x1cc15088b302c6))) (q (q (w 0x74c45181370246 0x6ec0d487f080e7 0x1d3444888630432 0x18e40e988a30f3a) (w 0x6fa053c44111d6 0xed42f040b5864e 0x160a084c4b70966 0x165c13884f71196)) (q (w 0x12cc08486c88217 0x16422585a28213 0x4ec1d786308277 0x4242cb810b09ee) (w 0x90437341098d1e 0x147a084c1090217 0x12cc1d584790112 0x1d640824089896e)))) (q (q (q (w 0x1a3c1d7844b0276 0x2242cb84f70c62 0x16407d40898212 0x169c2e386ad114e) (w 0x1982084c6bd0c12 0x178c2e286070f82 0xdf408441a98d76 0x6a404486bd0b8e)) (q (w 0x18e40c0818f083a 0x19a044c42711d6 0x59c04481bd0efe 0x1d540d7810d016a) (w 0x98c15087770ef2 0x18e40e98073014e 0x4bc09a8123026e 0xce47584410066))) (q (q (w 0x1ce36a83790d79 0x1972019c4970065 0x11142ef40898f8a 0x111436240a78bba) (w 0xec436140b58d86 0xce24c80328213 0x6a613580c30499 0xe74183812307ad)) (q (w 0x130420f80830912 0x8ec2c4842b01ee 0xeb445b8707032a 0x1e743a2877902b2) (w 0xcc221849704ea 0x188c0e685008107 0x1de421e827505a2 0x226a07bc0330106))))) (q (q (q (q (w 0x6563ce81d30bf2 0x20c0ca849701ed 0x20e01982750e8a 0x92a07bc2831121) (w 0x6ea0d7c2630302 0x7360e681631132 0xc14199812300cd 0x13ec20f82e500da)) (q (w 0x73402285e90856 0x1de411f81630eae 0x3dc24b8863032a 0x23b40e985f91146) (w 0xce01980830882 0x221a022c1630089 0x20e39181bd0c16 0x88a07bc05d1189))) (q (q (w 0x2ae0f680ab0372 0x6561d8858f0eb9 0xde40dcc4990c61 0x9740f68144839b) (w 0xeac3c441f984be 0x85e1d483a5066e 0x1cd210cc7510535 0x7b4130423b831e)) (q (w 0xf2c1d1423f831a 0x92613f81f88483 0x178a058c0630161 0x111433942538796) (w 0x9761d980a684b3 0x62c3a480630435 0xb3c354421b919e 0x98410f810e84e3)))) (q (q (q (w 0x1de410d81910efe 0x113431a421b892e 0x86e10d868e843f 0x98412f885f11c9) (w 0x19c213ac1910f06 0x219435b425984b2 0x1bac05383b3018a 0x125c3bc803304ea)) (q (w 0x1a9422286a284eb 0x151c4058395062e 0xcec1ee85550a82 0x85413f87d6850b) (w 0x1adc1bc82850762 0x9fe24b88cf0dd6 0x3447681d10379 0x1dfc42f88bf07f6))) (q (q (w 0x9d413f81910842 0x125c3bc821b0882 0x1b0c225869a8323 0x22f20c8c1910437) (w 0x12640c8405d80ba 0x9241d985dc8323 0x4c1bc882b0082 0x1a2428586b50dc6)) (q (w 0x113422784490c42 0x9d60c886390932 0x51a086c1b50219 0x63413084250562) (w 0x101436f41b5847e 0x15c420d880b08c2 0xf742aa85570a82 0x1bac1d884790676))))))))) (q (q (q (q (q (q (q (q (w 0x1ada13fc6b7042a 0x9fe13f829186f2 0x138405585e70001 0x14cc14c80a5044a) (w 0x234400981f904c6 0x32406280c7003e 0x150439682a71016 0x15542a1833b0a56)) (q (w 0x1adc37580a70abe 0x96412e820b07ba 0x9d40c88779036a 0x4c468401f8066) (w 0x6d413f801f0492 0xa4413a81910ef2 0x6443bc8275036a 0x1b0a00fc4970932))) (q (q (w 0x2d2052c01f043e 0x6443bc80a5036a 0x1b8a00fc497003e 0x296404836d04e2) (w 0x2ae222844b0d49 0x2ae05584350dbd 0x1aa430a80d10139 0x168a04ec44b0ca6)) (q (w 0x27432d882b105e 0x2543a3868f013e 0x151c37f881b014a 0x23e42aa85590a82) (w 0x106401b863106f2 0x1bec225839a806f 0x17424c8036813b 0x23b4055818f0f06)))) (q (q (q (w 0xde00f84410ef2 0xda02ec40d058d 0x112c3294037892e 0x744022409f8cb6) (w 0x29622585b6808b 0x64c3c181a702b1 0x3261338194818f 0x87e373819188f2)) (q (w 0x183c28f81910c59 0x100424f41918c22 0x150437f880b0493 0xec41ee85550ab2) (w 0x196c32f866308f2 0x324333425d86f2 0x32622586ad0f46 0xcc318825d06f2))) (q (q (w 0x87c3384271803e 0x18c412e837904e2 0x1aa200fc01f0066 0x7c10fc6e30896) (w 0x107c3f382d2803f 0xc1c16942718856 0x9c620f827104eb 0xdc055801f0856)) (q (w 0x125c24c87790882 0x7440b181ba803f 0xa8621787f0806f 0x64a00fc01f0435) (w 0x2162153c783034e 0x7e2167c04d0016 0xcc12c42d1902a 0xc5e17a8858860f))))) (q (q (q (q (w 0x18ba193c23f036a 0xc1c24c8327089a 0xcc3388779003e 0x98410e81c0860f) (w 0x2c42c8047009a 0x88c0b1810c808f 0x1cbc1308225030a 0x234437581ed010a)) (q (w 0x98c22083070746 0x13600f87a105a2 0xeac34a84790dd5 0x1e841688263009a) (w 0x233c0238215003e 0xb3c12f404d803e 0xc5a086c7a103f2 0x1cf422c41f98016))) (q (q (w 0x1074111816902f6 0xeac1d183a5010a 0x11e43978695044a 0xe242a481ed04c2) (w 0x98c0fc88e10c72 0x1341938639021a 0xc1c00f87790882 0x126435b404d8932)) (q (w 0x436026808586f2 0x18e424c83791191 0x63439a404d809a 0x1de4086804d036a) (w 0x12f4173404d803e 0xe943f382f8821b 0x744022810d02d3 0x1163d0866f10de)))) (q (q (q (w 0x19940e188a30219 0x5a40bdc2630756 0x12641938045008e 0x1e8416882790ef2) (w 0xcc02688ed0bf2 0xc9c1488441003e 0x1de400f88ed0932 0x109c1d587ce808b)) (q (w 0x199a023c41f074a 0xda2026c6710896 0x14942a086ff0492 0x4942d041698a42) (w 0x13540b487dd038a 0x18c416382d50ad6 0x16dc30b83450682 0x19ec36086a10c2a))) (q (q (w 0x49619b844b0d3e 0x159c156857d02e5 0xb1c16a82b90ac6 0x1b5c36c850b0682) (w 0x114419b81250d12 0x27c133853708f2 0x8cc11a82371092 0x27c13385370e5e)) (q (w 0x1e8423c804705ea 0x1de410f86370832 0x114085804d0156 0x7340198441003e) (w 0x1e1c314846a808f 0x110402383a30156 0x2044684125803e 0x3c4061871f0e8e)))))) (q (q (q (q (q (w 0x8844318209011a 0x12e40cb8163043a 0x89445183c705ca 0x9943cb82990386) (w 0x96404480a702f6 0x13b429583cb0f42 0x2061d583dd0abe 0x43c0db80610ef9)) (q (w 0x994127408d8ffe 0x3c6333885d0baa 0x19c43a88759049d 0x27c04680f10896) (w 0x10ac3c1823b0302 0xf742af84db0102 0x4941d583cb0792 0x17e424c863106f2))) (q (q (w 0x11402387a111da 0x11041ed80330ef2 0x21c4333401f803e 0x7e24b801e808b) (w 0x11e24c827f0169 0x2342040c1910c39 0x1742046c0e701d2 0x29a078c6790776)) (q (w 0x70c10a82591032 0x36c46386390c16 0x126007800b0092 0x29c23c874f1021) (w 0x1bac10a808904b2 0x23402488d101ae 0x7c0198047039a 0x12619d8882808f)))) (q (q (q (w 0x187428f862d0c36 0x1b8c02086b4811b 0x113c31086890d86 0xc343664041889a) (w 0xbbc21382630732 0x63421284211082 0x151c3a080410c72 0x1e7c1ee85550aae)) (q (w 0x1064060808d01aa 0x210a020c7790ef6 0x6340de863b00aa 0x17dc31c81c307da) (w 0x175c06f844d0ba6 0x1ae430c867f0d66 0x186c43c86690d6a 0x1cc1bc837f0d5e))) (q (q (w 0xf6c01984990082 0x7c3bc80470ef6 0x186c13689008083 0x126428f862d0c22) (w 0x10406e80e70a5a 0x1de400f80330ef6 0x1dec00f4041808e 0x19e2039c0470ef2)) (q (w 0x141a024c6750092 0x93412782350336 0x157c29584db0532 0xf7429b83f508f6) (w 0x1fdc13383b1032a 0x23406486e6811b 0x1c4060825d0092 0x204105821b0c62))))) (q (q (q (q (w 0x7c019804100e6 0x185a024c1cd0932 0xd1a039c50b0896 0x19d433c85d101e2) (w 0x9b440840818c9e 0x32622585d4811b 0x23604680db8bba 0xe426d88170a0d)) (q (w 0x181432f855f046a 0x20643e186910c4e 0x11ec23c826d0f36 0x42c04683f50bc2) (w 0x1c407080d70102 0x1de43bd80c100e6 0x11c0208049039a 0x10600f80330416))) (q (q (w 0xecc24c82850d6d 0x36405a86eb014e 0x512023c01f11a2 0x1e0c3bd841f0562) (w 0x110402380498856 0x11e0208779003e 0x1264396833b0d6d 0x2d437580a70766)) (q (w 0x95c426886c80e3 0x1ce3bc842b0f06 0xf6c02380d500e2 0x10400f80c10882) (w 0x3540394047810a 0xf6c02387790092 0x11e020801f0882 0x39c074804911a1)))) (q (q (q (w 0x1043bc801f008e 0x1dec13840478882 0x1de400f80ab0856 0xa32024c4410082) (w 0x51431484c501ae 0x107c3f882b1073a 0x10ac3c180c70ef6 0x10402380490156)) (q (w 0x7c22080330ef2 0x112c372401f892e 0x11e00f80418d56 0x115a024c2010445) (w 0x1e3a038c3f907f6 0xd9c2bc4073868a 0x21638586008103 0x10c43d983430f51))) (q (q (w 0x16da046c3830e6e 0x7840fb40a786fa 0x10ac205408f811e 0x3c62d8863c816b) (w 0xb92092c30b0c7d 0xafc2c041638856 0x5ce11984ce82d3 0x1ec20bdc1550519)) (q (w 0x16b414e4191911e 0x3540a2860a832b 0x62c0a240d981b2 0x70c1318866832f) (w 0x6420e6c29d0532 0x1aaa0c8c7450856 0xc443e941e18f46 0xc541ef41ed8632))))))) (q (q (q (q (q (q (w 0x151c27b8555020a 0x7b60f683990a9e 0x20625380810bd9 0xca20fbc1d30c71) (w 0x196a0fcc2b507ee 0x1e82104c5dd04d6 0x9c0b542158d0a 0x8862a68812843b)) (q (w 0x916123824510c5 0x91e0dd82ff0379 0x92608186fd0975 0x96638b86f70de9) (w 0x30e06188d5103d 0x14ba12ec0dd04f5 0x14ba03ec34900fa 0x10e203ac35100ea))) (q (q (w 0x15943df425f8016 0x1e54006426b86fa 0x1fd2138c18b0f26 0x74431c427b882a) (w 0x34003843a84ff 0xa1643a87ee801b 0x6860d0819d049d 0x1f9a078c5ad01e1)) (q (w 0x1c4c31c4291879e 0xb46388868c859f 0x1fca16ac42b065d 0xd041b242e7886e) (w 0xb4217ac20502a2 0x10ac46842f9888a 0x92432b42f985f2 0x225c25642498bb2)))) (q (q (q (w 0x1c4444742ff8826 0xc1420543078856 0x224c3194305883e 0x21a2186c0ab11d6) (w 0x104425643118396 0x9d443582d50406 0x1a8433e878705fe 0x21fa16ac42b083e)) (q (w 0x121c435841303a2 0xc343c1818f05aa 0x2ac475863307d6 0x7360c681cc85ab) (w 0x199a025c04b04e9 0xdf430942ff91ea 0xc5e09485d4861b 0x8760de821d0375))) (q (q (w 0x1e0a18cc08b03e5 0x5c427c4327831a 0xd063c0879a865f 0x97c30580df00cd) (w 0xddc29a4343837a 0x62c3b8434786ea 0xd26215862a8317 0x5ca1a8c42b0e95)) (q (w 0xa6c14c81c5038e 0x2361c2808c82e7 0xa62019c4930065 0x10dc3aa41c78df2) (w 0x1cc40d4436582a6 0xd9e1af82d48353 0xdd630087330de9 0x2fa1bbc31b06d9))))) (q (q (q (q (w 0x5fc39040318062 0x5d4389417f89f6 0x10820bac18d037a 0x8b4287438387d6) (w 0xe260c68638870b 0x1582187c36f061d 0xdc0dd83958396 0xbe41b1439b83d2)) (q (w 0x1e0c05542f98a16 0x10821d4c77906c7 0xde43cd43ad831a 0xece04d836c875f) (w 0x6a43e443ed86f6 0x95e12b85ea8353 0x1f9a1fcc41510f9 0xb0c1c643c98792))) (q (q (w 0x97e007825e8587 0xc3a17cc00905f1 0x1c43d8430f9146 0xe363a2888e80e3) (w 0x23a179c7cd05e5 0xafc092408f84d2 0x9a60ab827a824b 0x1fa2006c15f0019)) (q (w 0xfc4197415f827a 0x20e007808284f7 0x1f2103c20705e9 0x38c138407d8556) (w 0xaae00782f884e3 0x23a00fc49d003d 0xb14092408f8452 0x20e0058082824b)))) (q (q (q (w 0x81a046c3870119 0x18c1384207857a 0x9c60c688568453 0x22d215ec3790aa1) (w 0x1a2162c27d04f2 0x44c2d140698386 0x20f43bf817485eb 0xcbe46181bc85f3)) (q (w 0x115a1c3c0bf0b6d 0x10b4182845b059a 0x25c32242cd80a2 0x8dc33043f18b76) (w 0x139c46544058b5e 0x61c10e440d8da2 0x140058066830f 0x104e16680b48017))) (q (q (w 0x1ab220ac22f0de9 0x9b4331441b8762 0x1a6a216c74f0b9e 0x7441ca441b8836) (w 0x10be13384ee872b 0x17fa218c45f0ef1 0x236221ac6490142 0x221421a443983a2)) (q (w 0x15cc1b583690eca 0xc8c2b5436986d2 0x57a21dc3dd07c2 0x934125803f0336) (w 0xef618083bc8887 0xe1a222c4910c61 0x414124813b012a 0x9ac14d85210c76)))))) (q (q (q (q (q (w 0x92604f868f0da2 0x15ec1be80a50dc1 0x92408e849701e2 0x13041318279040a) (w 0x22d402682030906 0x18c40e181d503a6 0x13ec17680410542 0x1fd4134848f092a)) (q (w 0x1de40fc865106be 0x10ac05a889f05a2 0x23ac05586390832 0xf0c1e783cd07a2) (w 0x12a42e741f98882 0x3163688657018a 0x80e2ea82650ccd 0x1e62124c1350101))) (q (q (w 0x13c428b86010b16 0x16ea134c4f309ae 0x1abc33586cb0e1a 0x9e60ba863884d7) (w 0x1fb426284370879 0x1eca150c1f904fa 0xc4c1f042c38586 0x1554279873906da)) (q (w 0xac421242ed8c76 0x7341c3c18d056a 0xb3631b82cc839b 0x1d21e6c3c906bd) (w 0x6dc31c407585b6 0xf3e38c881c85b7 0x2d621586870169 0x1772137c26f1075)))) (q (q (q (w 0x17721e8c6e704da 0x1b3a224c5c10252 0x118635a86e5100e 0x11ae37a86f70df9) (w 0x171c30488fd0f7d 0x88c24b81f48907 0x12262a587e283eb 0x59c0c281cb0375)) (q (w 0x128e0aa87ae891b 0x1bd2253c4c30841 0x23ec36744a98e4a 0xcbc13787788963) (w 0x6343c281d3109e 0xb6016805684df 0x15e0a981850439 0x63425388c30d4d))) (q (q (w 0xa40128712830b 0xcbe11882108053 0x1e1a1d9c37d0765 0x58c183410d821a) (w 0xb941c6845a860f 0x129e0b3801e871b 0x91a183c30709f5 0x2942e0445388a6)) (q (w 0x125624a821e814b 0x87a014c0290c71 0x164355448f891e 0x25c05240598b4a) (w 0x7fe1fe81fe8973 0x40a1fec3c30745 0xf0c34b426984d2 0x130e09185ec8977))))) (q (q (q (q (w 0x12fa234c469043d 0x1dec41844bf8f16 0xb1444e817e899f 0xddc401417f86a2) (w 0x157c2aa84f70a82 0x207431c43778142 0x344133824c89a7 0x14406e82d289ab)) (q (w 0x1de41e88889099e 0xe540ff81eb114a 0x22ec12d883103a2 0x1b6434582630622) (w 0x10d410941ff831a 0x8fc31881df0c92 0x50c12b8073103a 0x9c3bf816105a6))) (q (q (w 0x13fc45d87850376 0x42c21384b70756 0xea41d6888900a2 0x1444294868b0ef2) (w 0x1b7c0ff818d0b2a 0x113c31c8441088e 0x95c1e743a98896 0x2224028877f05a6)) (q (w 0x6ec3c280271176 0x2fc2e042d3831a 0xe1405b830f0126 0x192404183a702f2) (w 0xf3c0ef847510c6 0x2074402882903de 0x1b6422080ff04ae 0x1e1401380551176)))) (q (q (q (w 0x1a2c16986030376 0x111c22586df031a 0x2072041c44f0c72 0x1b7c34582d308e2) (w 0x113c31c84470896 0x2de24b821c8127 0x97c0bf829302aa 0x1104041809301b2)) (q (w 0x1e1401388bb052a 0x1a2c169818d0376 0x18e4223844b0dbe 0x54c05b4083889e) (w 0x112c36f818d0106 0xea42278639088e 0x18e40ff84ff01fe 0x112c36f8441089e))) (q (q (w 0x2d2041c529088e 0x18a440683cb0ef2 0xa6c08582630856 0x72c10c85b90fba) (w 0x113c31c81c303a2 0x111c22586df0882 0xc1c0854093813e 0x2de220826304ce)) (q (w 0x5bc0f282270885 0xc6c18a873e81b3 0x2641bd82ed020e 0x7c24980408133) (w 0x5be227863902ce 0x24a0bcc1cb1161 0x88c2af81e90a56 0x16e4192823d08c2)))))))) (q (q (q (q (q (q (q (w 0x5e40ea81d10b46 0x124c372801f0152 0x113c31c84470dbe 0x76c04c85c10882) (w 0x5ca049c44b0c62 0x1184264855f0a56 0x168c05b83250ec6 0x6fc0c6805f013e)) (q (w 0xde400b80930376 0x1b6424986e5003e 0x18c436b86890c42 0x1b7c0ed844f0c72) (w 0x76c0b784470896 0x24e24b821e802f 0x87a04cc1eb043d 0x11d410f416f88da))) (q (q (w 0x5fe237821e82e7 0x7ca0efc471043d 0x117c17b41e988be 0x7ce239821e83d7) (w 0x87a0ffc45f0935 0x117c15941f183e2 0x97e240821e8433 0xf0214ac45f0725)) (q (w 0x117c41342b388be 0x56622f815885a7 0x122a176c47f043d 0x117c17942f788be) (w 0x31e22f80c685e7 0x782187c45f0791 0x117c14841e188be 0x7be0f7821e8523)))) (q (q (q (w 0x211a142c45f0509 0x117c1a4438588be 0xe4e22f87c68693 0xc621d3c3cf043d) (w 0x117c1e6431988be 0x87e25f821e8753 0xc11c883d0155 0x612057c0af01ca)) (q (w 0x51c0a481d303b2 0x63406f80e30c16 0x10c41d34147870e 0x20a41c383f70452) (w 0xf621e0c18d028e 0x20f422e80730ffa 0x8a40918143107e 0xfec0e986db0c96))) (q (q (w 0xf041d68051030a 0x4540a3872b1052 0xcc057818d070e 0x111c30b41478156) (w 0x39441e88d08453 0x38c05780df0292 0x8a605782288783 0x6341c38393074d)) (q (w 0xf040578229002a 0x1e0c42540158416 0x3e421884411126 0x8e441e422980e6) (w 0x98442081470452 0x5605580150782 0x125400a818d0155 0x51e24c860c802b))))) (q (q (q (q (w 0x51c412823f0155 0x561e080af002a 0x2c43a480630315 0x157200ac3c1002a) (w 0x18c41940af8442 0x109c25940638006 0x51e3de82948163 0x11e429c83bd0965)) (q (w 0xaf411787528317 0x125431887fb0caa 0x6ac31c84c108ee 0x10dc17281d70396) (w 0x56c1e383c30756 0x8a600982aa8443 0x6ac1b242218442 0x88411fc4c50473))) (q (q (w 0xb52110c48f086e 0x72c1b78639089e 0xf1c20882e508ae 0x8a621b815b0452) (w 0x13140d3843106c5 0x69e11084370452 0x8840d3823902b1 0x10c405a80aa82b3)) (q (w 0x564145843705da 0x17e446741a785ce 0x72c31c41a7834e 0xc1c0e588ec8443) (w 0x69e145815b034e 0xaec22d83e307ad 0x13142608361071a 0x56414381d7086e)))) (q (q (q (w 0xc4431c41d7834e 0x1a2c0c4827d118e 0x15c04441898cb6 0x113431c81cb1126) (w 0x226218820b0312 0x113431c88930155 0x8bc2e1834a8313 0x14842b682270456)) (q (w 0x1e6428c85150aea 0x19c431086d704ca 0x12bc0c480cb0bba 0x5640eb81a70332) (w 0x22604481e50862 0x199c0c4c7db0941 0x6220ccc2ff0d56 0x123c1b24189845e))) (q (q (w 0xc2c03841d78112 0xf5c044816905da 0x13140ac84c106c2 0x69c21b81d70356) (w 0x123c21b823f03f2 0x74c18340898112 0x5a625e878e82b3 0x22ea0d3c64d0d39)) (q (w 0x1eac33c41d7870e 0x112c3504229885a 0x5740ab815b0b72 0x56e1d6863882af) (w 0x193a0aec3c507d1 0xb32114c229085a 0x55c163423982ae 0x9f60ab8328847f)))))) (q (q (q (q (q (w 0x42143c1570715 0x55c003401182ae 0xa2e0ab82f0800f 0x1fd214ac15706bd) (w 0x55c19e42ab82ae 0xaf60ab83d28577 0x2112163c1570ac1 0x55c43042cd82ae)) (q (w 0xb960ab88a085ab 0x218a173c15710e5 0x55c45b42ed82ae 0xc2e0ab867685e3) (w 0x1eda02ec15700b9 0x55c195431182ae 0x360ab800c8653 0x972122c1570489))) (q (q (w 0x55c154425d82ae 0xcae0ab83668553 0xe6a19ec15707f1 0x55c161434b82ae) (w 0xd7e0ab83948587 0x9ba1b0c1570825 0x55c086426f82ae 0xd8e0ab83a8821b)) (q (w 0xc1a05bc157016d 0x55c0ac430782ae 0x55e0ab876882b3 0x1e52197c09b065d) (w 0x2f20d7c8b9035e 0x1d617e80bb00ea 0x1ba40e18263060d 0x62205dc22f053a)))) (q (q (q (w 0x102413182bd08fa 0x10ac22c830702c6 0x1a24225867a857b 0xf0c0f983a285fb) (w 0xf0c3e882e483e7 0x1a408343678582 0x1a629584f7053a 0xe1c0da80e70285)) (q (w 0x116a0a1c1670476 0x1f942d141b58652 0x12412d436f8d46 0xe1e1ce87908093) (w 0x5ae389817502d5 0x320f4c1fb03d1 0x6340ba87931052 0x54e0a9818682eb))) (q (q (w 0x11020c3c4e70205 0x18a20fdc8eb04fe 0x12c435a40b5816a 0xe361bd83e08717) (w 0xd821cac1110bb9 0x3040ba4361816a 0xe6e40187d500aa 0xf40d184d10851)) (q (w 0x12dc03d801b05f6 0x40c312839901e6 0x18ec2a384e90e82 0xbf41da85210a46) (w 0x1ee38488e8807b 0xbee116809706e9 0xb617e802d009d 0x13e1d887270de9))))) (q (q (q (q (w 0x13321ccc39b0c71 0xbf400043a985fa 0xeb617e84d08003 0xada1dec2fd0e85) (w 0xbf41ab42b785fa 0xae617e82b886af 0xd1a01cc2fd0071 0xbf421d434785fa)) (q (w 0x62e17e818a8783 0x31203ac2fd00e9 0x12ec1b340c581fe 0x2360ab808c85fb) (w 0x1d20abc87b04e1 0x17c41b40758462 0xc1f7883c84e3 0x1cbc1be85ba86cf))) (q (q (w 0x27c02080b704b2 0x90c026810b0d1e 0xcc0aa81f5044a 0x90e24c86310926) (w 0x13dc37f871704d5 0x12cc09485970b26 0x10405b8479081a 0x42c026868f013e)) (q (w 0xd841218755084e 0xb9c0c081b70882 0xcc21884930932 0x1540b380050006) (w 0x24c012836700ca 0x9ae1aa81ea8487 0xb9e3ac844b10b9 0xa6412682250ed5)))) (q (q (q (w 0x8a417e81908533 0x145c290829904c6 0xb9c08284f10c76 0xd5604f868f0066) (w 0x99c0db87830215 0x148414c40b7816e 0x414278863b0a2e 0xa3c10085e8836f)) (q (w 0x8641ad878701fa 0x6dc06083a303d6 0x27c1aa83c5016e 0xbcc0bc80530d1e) (w 0x13400182430862 0x59c24984990882 0x1940498005004a 0xcc004805500be))) (q (q (w 0xd2c024800680a7 0x1260b3848d006e 0x1c15084310309 0x124251809302ee) (w 0x6ec02f8033004a 0x1e0b38053031a 0x9ac1e1825505ed 0x124c2188499030a)) (q (w 0x12425180070446 0x14c0c680930376 0xcc012805f0486 0x32003c167000a) (w 0x1260df81f502fa 0x14e17582e10055 0x17e04f842f0215 0xb941d580b7809a))))))) (q (q (q (q (q (q (w 0x102c21380530066 0x70c00482bf0582 0x1c4c04981bf0862 0x14e0b380070882) (w 0x55402980350611 0x9c4001876d0092 0x1c4c00284410932 0x1dd2029c167000e)) (q (w 0x3f6026809f05ce 0x5de094811d0452 0x70c0c0803300a6 0x59c0e08713037e) (w 0x1db402480b5000e 0x110404984310006 0x59c0038713000a 0x2d61e1862880a7))) (q (q (w 0x107403882e908ad 0xd20a3c3e7028e 0xcb4157802b02ee 0x7040c08033028e) (w 0x9c40aa81bf0386 0x14c05a84990926 0x14001876d0092 0x24c0b380070e26)) (q (w 0x7f4018402b8882 0x2411e82870446 0x109c05b403582ce 0x4e4087839d083e) (w 0xeac18883c5006a 0x14c15980b50056 0x9c404984310932 0x1401980490882)))) (q (q (q (w 0xc389876d0012 0x59c00381bf0386 0x1a42c387ba8057 0x198c24984050cc2) (w 0x18c40b385ef0b5e 0xcdc1e283a2806b 0x1eec18684830bca 0x1cbc22586e08093)) (q (w 0x1242e382670b6e 0x40c3e480c10082 0x1822024c631012a 0x1242d486070f76) (w 0x150437f84930c62 0xa7429085250c76 0x2a40df81c3006a 0xac04a80ad0166))) (q (q (w 0xd60b380070e26 0x104024c2370149 0xac05480350926 0x32015c033009a) (w 0x7e422081fb0c52 0x6fc001876d0056 0x24c0b380070e26 0x92c01f824c8007)) (q (w 0xae2e5829a800f 0x1a041b5841707b9 0xd629085290a82 0xfe35582310b6d) (w 0x142c225867d0289 0x1a5c1e5821480a7 0x2560c7842280d3 0x422059c3ff08c5))))) (q (q (q (q (w 0x2de20d810b0896 0x1104361836103da 0x1ba2084c44b0862 0x8320a2c7990e3a) (w 0xa940dd822502c2 0x1e6412882630302 0x51e0f285110a36 0x19841c088010b5d)) (q (w 0x5e613981d682ef 0x18e20bec19d0299 0x75431c418d8db6 0xc4c18a80fa836f) (w 0x16da07dc377071a 0x79410941bb862e 0x75e225838a8383 0x132a0f5c4a91069))) (q (q (w 0x1d20fdc401080e 0x2f410883dd0032 0x33c27285130aaa 0x1cec3d385450a82) (w 0x5d431c401987da 0xcc0e4815280eb 0x5d621c8638817b 0x180406cc29701b1)) (q (w 0xe6c37b81cc8393 0x136c0e487dc839b 0x10920e4c52b0a26 0x7f600982b100a6) (w 0x168a0e0c0a10381 0x7f2100c649119a 0x72c02b41fd8012 0x1ee03d871480af)))) (q (q (q (w 0x23a20dac1d50369 0x28441241cb8ab6 0xad400781fc841b 0x20e041804c83fb) (w 0x18c20a2c2670289 0x84e0508211892a 0x1aac32084150d59 0x11aa10ac6670ca6)) (q (w 0x1c0424f42198426 0x115c0e184090fba 0x127a114c47908b6 0x14ac37f87dd0722) (w 0x109c25985970b26 0x8a623c82670452 0x8f619083b907bd 0x8fc08683590599))) (q (q (w 0x436187830702c6 0x8fe20782b90acd 0x1b7406182530c51 0x1c9c05d405980b2) (w 0xeac1e585cd0b3a 0x10ac1318265098a 0xdfc0b8823e8187 0x11e439787f90312)) (q (w 0xc8c165831c82e3 0x158c1d682b900b6 0xcdc1778467055a 0x10641d583a3074a) (w 0x674191835680b7 0x12d421783df069e 0x92c11e805b0cca 0x14f42b887410d02)))))) (q (q (q (q (q (w 0x30406780cd0a2a 0xac29085230a52 0x99c0f284190fba 0x16e1a383c08057) (w 0x33621883610155 0x1dd407581c30219 0x5c173801f0406 0x3fc03481db0082)) (q (w 0x10c424c87830302 0x35c4168052819f 0x1c412081d10666 0x18a416083590616) (w 0x33c1e583490f0e 0x2544498783061e 0x209421880c70856 0x1c605580cd013e))) (q (q (w 0xe7407582070519 0x434183877d0652 0x1a41b1842b09f6 0x76c06180fc819b) (w 0x70c0e881d500b2 0x1f3410580ff019a 0x31c04a80710112 0x604215841f06c2)) (q (w 0x16604f84310f06 0xc2c0e882bd0081 0x1a402c83cb0c52 0x3fc063878306c2) (w 0x2ac03880890862 0x208c10a40598882 0xde429586310932 0x1fe429b8597045e)))) (q (q (q (w 0x99c02084790a72 0xc2034c09f0216 0x7d4199809105c6 0x8dc2db80a90452) (w 0xde4360872f044a 0x141388631002e 0x76c00f84a70932 0x42c13388eb0c72)) (q (w 0x8bc0b84017813e 0x1b5c31086490056 0x1c6a018c2670896 0x14840f284030a1a) (w 0x85435186410332 0x2dc31b80170062 0x76c23c826700d2 0x10c404f810b0082))) (q (q (w 0x2ac220845100b2 0x131417e8274802f 0x63c21587110322 0xc1407a82408063) (w 0xd241f3828d06b2 0xc40fc87870c52 0xa444498711052a 0x10ac06387830a62)) (q (w 0x2fa018c0170862 0xc40854059850e 0xa32018c4410156 0x2d40c887b506ca) (w 0xcec0dc407185fa 0x684068818a8123 0xb7409c835701de 0x1bfc1f384a10662))))) (q (q (q (q (w 0xfcc18085150e82 0x148c29283ab069a 0x1fe43af83730a42 0x3fc02488390dea) (w 0x11e420c845107b6 0xd74114404984ce 0x3f409e817c8153 0x1d0425984b50602)) (q (w 0x11e422887dd0a46 0x2d611a823304ce 0xec0cd869f02bd 0xb9c082824f0276) (w 0x13dc26d80ff11d6 0x12cc0998597017f 0x11e420c845b084e 0x70c11a823304ce))) (q (q (w 0x4fc0a08462819b 0x12d4180819f029a 0x2fc2bb85970966 0x3fc05a80cd0662) (w 0x99c23c841908a2 0x5c018809f0092 0x2d602082350466 0x4fc0f182b706dd)) (q (w 0x93425083310342 0x145437f80a905ce 0x14941d583010c76 0x1fe43af834d0a42) (w 0x4a405a88390dea 0x11e404f82670092 0xc400b80ff0082 0x5e02684410156)))) (q (q (q (w 0x5ea018c2d706ad 0x7541838755057a 0x18e2024c0890856 0xfcc2594089836a) (w 0x97c17240a987ea 0x208c17f40b583f2 0x1dbc45240bf845e 0x1c142af84770a56)) (q (w 0x2fc2bd831f100e 0x10ac24a863106f2 0x1252066c0ab03b6 0x24c06640cf802e) (w 0xba402e40cd802e 0x97c05a827d0556 0x17620c842b05a2 0x110400b80cd0156))) (q (q (w 0xd205ac10b0082 0x24c32040358182 0x7b406786310e52 0x1041338017016e) (w 0x86c06880b5095e 0x4a406440cd813e 0x79c1a984b90892 0x140c28481830296)) (q (w 0xec01e83a90002 0x1354127813f00f2 0x11ac290801b0a2a 0x24c05f86f504b2) (w 0x86c06880cd03b6 0x2ac02088eb0832 0x27c05a8267002e 0x8bc10c400188a2)))))))))) (q (q (w 0x1b1c3788093087e 0x2d404f80170002 0xde401a81c68003 0x1bd424a8631041a) (w 0x99c0ed8093017e 0x27c05a80010082 0xc342db401b802e 0x4b41d1813b066e)) (q (w 0x3041738129078a 0x150410681c7020e 0x125429086310c76 0x10404980bf0dea) (w 0x404f80b504ce 0x13400d80ff002e 0x64c0d283068003 0xbc2a70f06))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,136352328269855),(1,1058469619772547207),(3,1414163272303001611),(5,86871284777103),(6,810744151738220686),(8,98967590600851),(10,118210050777247),(11,9335137998015013798062),(12,11053721301619061488093166188639214806018258313238),(15,100614307520609),(20,1058448726903808046),(21,1440709695088790153299303173598973423823714825737871835167),(22,24846642980788760736582557018786207138197924880398),(23,84629271881429188815798289),(24,277331515939620290400600293420),(25,1581239),(27,1085468127255675049),(28,309515236545769524621889232925),(31,1116976275706552375),(32,2031736),(33,711653962940539014),(34,117660629655616),(35,136351723864161),(36,2821381867769869618016243387923459278272733239),(37,121510666264731),(38,1572928),(39,37782510941179012280967224),(40,129207784546474),(41,94018043199622),(43,1085470326748733613),(44,557134680053386916845965181064),(45,1010265462141132823407337529420),(46,9335169526511544574066),(47,9297996742060107374640),(49,1058445979735548043),(52,623996740285035222621578035265),(53,139104932995265),(56,42041866001037801724324917318283378844),(57,990912328974688403),(58,1058448727105191982),(61,299610809352798466244438581279),(62,2028471242300489109506482273075206),(64,963870386419859479),(65,1927646206180843551),(66,13909362977973501091862),(68,8892393609601316167726),(70,76473229073770266035413186),(71,126034796605192810220724249),(72,100613032206419),(73,1499250),(74,1062978719373975691),(76,102816485367922),(78,1117015863091535961),(79,1523770),(82,1245208),(83,684613669787197518),(84,208915598712892),(85,234),(87,37782326473739374294351901),(88,1711498158918238268),(89,111829918476949987696984103),(91,138553095626845),(93,96723400707168341942870071),(94,129205569708205),(95,9150449851752071569465),(97,344405803084271275222393875844391632347195),(98,981886983817388059),(99,626472622171607639805522198643),(101,981870487519322139),(108,52174531574135881825906638357912756270),(109,1277980),(118,12987642820769193140312),(120,1116998272919207993),(123,1058442681200550027),(125,29319698144468332349480985),(128,255042247670909128711262617617),(132,71032435200742890141900826),(133,2064508),(146,136355616891085),(157,79170139054095),(161,71032730817071915745009831),(162,37783396492972694656442394),(163,1059735010793124028277760385050),(164,124804368777350),(167,8670956114573656211590),(168,873797843311214726),(169,1058445979802788013),(171,8670987630975357657242),(172,9335137998012799221935),(173,1062978719843835950),(174,1013430326775996573),(175,262473513392659557448776220682),(177,1139543212648112304),(180,76473302833720013427794067),(181,8670811987841110884486),(183,134705409581170),(185,124808731189362),(186,1121528812326428718),(187,614074480144493365903556558903),(188,8670839012187721556125),(191,15235440754),(194,9298240006267967332527),(195,2213875024314985824278),(196,4464634540573453680695),(198,1085460979356147758),(202,11807033199947460124720),(203,7158178969948368552070),(211,1008923974476439630),(212,4611951758295274070038),(215,777501607424721258607714721842),(217,3288653839),(219,132503030603822),(221,123700292845592),(224,93695994163116321102151711),(227,2398346976348290105366),(228,71947000857817277339220382600986476566),(229,37783396461465091665748028),(230,581888342202947987820316647455),(235,1008923974476439631),(236,1139516821147631786),(237,1835104),(239,15235178610),(240,1135043453391888462),(244,9335043393282626437235),(245,37782510941183410327478328),(247,842273747041992818),(248,102816350888050),(249,9335065931621728469106),(251,132504104607790),(253,4464575984432851640345),(254,1925315),(255,136353804632179),(256,86444911365863243541766175),(260,837755300987322429),(264,933974),(265,62675854024727),(267,66196141802114400809312278),(269,1785946),(270,819751900950118568),(271,9335115480016474161266),(272,132503030833198),(284,1085496717980836020),(285,1058470171944280203),(286,1585335794821357645),(290,9187347845152077373612),(291,1049438780548047018),(292,8301998709604642701335),(299,66195846811884692344004763),(302,8080516178031825715357),(308,477898052143236709364611104790),(311,9298217465177468952718),(314,121510666264714),(316,1058448728111824942),(317,277330306866150144393750085666),(319,132503030800430),(322,6936818046562150465651),(323,1013429226861772953),(325,76473745632143924931395778),(335,9298240006267967209642),(340,98967926169768),(349,1121515617918664857),(353,72846451646454874437771458),(354,1139535512979595432),(355,98968060395688),(359,1058448727910498350),(361,6899902034917157068915),(362,869293696008708231),(365,97318255845422),(371,102265185861659),(374,810744701695393960),(376,842273747646120104),(377,8670987648570161209459),(378,87421711335440),(380,8670987648018593210537),(381,37783174906860529969782809),(396,950359589014364275),(403,9335137998015013806255),(405,76473745654670719161221198),(407,11437526309087280939033),(414,72846082621489861283414185),(415,846853145309220565352855535686),(416,37783396443450692887576605),(417,480377259018836667924221132934),(421,72844680538322124993282214),(424,9335137998013403193519),(431,1085466478256726191),(432,1139543212648317146),(436,12618392688416839622738),(442,37783174906860530037088278),(449,136905037275306),(450,1103481976277581939),(451,9335115471219240378523),(452,129205167022126),(455,134702725243050),(457,6899902032168378056819),(458,87421442899996),(459,8043649714780571410522),(460,86446866914381592246206495),(467,581890458266250536891381235826),(470,1823976541990764550),(471,12987070844371909402653),(473,12618117929805699014681),(478,1747451636638908488),(490,1085496717511073962),(498,96768767647783),(501,2040035),(502,12618009843414642122777),(503,1859767),(504,8043600154838469697559),(510,1139534415481421978),(522,11806479223652350386231),(525,1135026959375114318),(534,1135009371148263485),(536,1859699),(540,1121528812326477993),(542,1966314),(544,240),(546,2039894),(548,123701903458328),(553,8892398124745010569386),(562,13651153631026661179442),(564,16443531378),(578,1121523865061097589),(580,554661820739554943554306932761),(583,2039922),(586,1761394),(597,9150548930945954291766),(604,83566574952471),(609,1013416031244697630),(617,1058448728715903022),(618,94905288935630121780789279),(619,3449143),(620,3514655),(621,3547451),(623,3481873),(625,3449113),(629,3514653),(634,9150593972441799458873),(635,3547423),(637,1139543212648169648),(646,3383607),(650,3383611),(654,8053768270),(661,3547457),(664,1139543212648317130),(671,3187027),(672,3383639),(681,1116972981198831736),(686,11585118278274758623261),(692,1085495067505336465),(695,1117015867252736089),(696,3383667),(697,86867257647134),(712,37783396492986989851140125),(716,9298154414233064210604),(718,702640713217220636),(740,3210026233041032364057),(757,66195846802871445708161179),(764,1139547061341249709),(766,7158178974346951868550),(769,8375664084311025746090),(783,1008886590141939808),(792,1753174),(795,1085496717980950733),(796,1425454),(797,3383583),(801,777516413555760094553181634604),(832,3514721),(839,1294366),(844,238046347968526),(863,1135030266030686301),(864,1134992874514653262),(880,963853891262005337),(884,1441218405574606903),(890,1441220604597854264),(891,2629919),(895,3449209),(903,3579064711049407315982),(906,10551947485560669921311),(917,1139516821147566234),(919,37783396492985339442855992),(920,2580767),(924,3449175),(928,3416445),(934,1085473625686343855),(943,4612208495362153349176),(944,7651246166),(947,13872496542762679066649),(953,1139543212647907409),(955,76171218835662161023672476),(957,129207784136843),(958,8892393616199057277072),(959,129207784038539),(961,1139543212648317098),(963,1139544862318485724),(966,129206173704365),(967,990912328639144083),(972,11585073225236054728730),(975,1135026963334570077),(978,871582634144947686614732644408),(982,1053962723422060682),(988,13872496542762007986201),(998,1139539913509396685),(1002,1288077325875011610),(1004,1058466323049701515),(1006,1441220604597854256),(1007,132506990280809),(1013,4612172460518827057181),(1022,123159598211216),(1023,7158160953350030549130),(1025,1288077325875011598),(1027,1585333595798167632),(1036,4612122915974116933661),(1040,14020088505352482938909),(1042,1490998),(1044,102816485294234),(1048,1058449279075868826),(1052,37783396492985339442847800),(1054,8670987648018593210506),(1056,103366643761299),(1061,9298023808193931870364),(1064,1135039063399309484),(1065,11437499272096421175334),(1066,87421442703388),(1082,102816753819818),(1083,130305752514731),(1088,8634062633022300250250),(1094,8892199934474763706503),(1106,1139544862318485692),(1109,37783396492990288788676637),(1114,124806650757288),(1117,8670843516337842946223),(1128,128652659474566),(1129,106394770402078996147478615),(1131,96768164479022),(1133,7158129427602614665262),(1134,96768433111086),(1135,1441187618577784849),(1137,623992811276126011666770133146),(1140,1585333595798208599),(1141,47),(1142,174),(1144,981871590655615111),(1145,113643491624268673533354039),(1147,1012665177679264895597375979554),(1151,1058470170803527819)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577808,get4 s2577808 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577808 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x6e36b805b0dcd 0xd621587cd0ef9 0x1d9a01dc0a70d55 0xf623c8231010a) (w 0x16e36585bb0d9a 0x3442af83f10d31 0x2ba03cc70f07c2 0x49c0524085876a)) (q (w 0x25c053c0ff05ce 0x223403381bc816b 0xa0410b82ed10ee 0x914318874d06f6) (w 0x42c01e80410922 0xb9c3be8035014e 0x30405e81d301fe 0x10c411d8637016a))) (q (q (w 0xa240ac403d8882 0x157c26d81ae8193 0xc7c03c83e100aa 0x18c41cb837b0872) (w 0x16c12284910e9a 0x31409385bb0192 0x79405e81d30066 0xb9a02dc0d1016a)) (q (w 0x3fc02d803d0256 0x6201ec0ab0882 0x1a8c34f861503f6 0x1041bd823101f6) (w 0x123c24a8631014e 0x42a00cc03d0426 0xd43be81e10162 0xf621886370276)))) (q (q (q (w 0x74c01e81310149 0xf6248874d04c6 0x4c41ef80390b39 0x16dc20d810b024e) (w 0x4241b0869f0c2a 0x214c112803d0862 0x146428a84d70b1a 0x6fc0c0816104a2)) (q (w 0x18c40828055037a 0x28404b84d90d02 0x2ac0f28269028e 0xe600c844103a6) (w 0x11741d08877048d 0xc7c1d5833708b6 0xde440388e906d2 0x74c07f80330082))) (q (q (w 0xf624a8631091e 0x1ec4038773016d 0x1ce401e821b0082 0x1f5431d855509e6) (w 0xe424784950c62 0x11040e980ab0032 0xe601988248033 0x27c0ed88ed0032)) (q (w 0xcc24a82488033 0x209201ec0ff0032 0x16e09a80330972 0x3fc00c812f05cd) (w 0x1e4134882480f3 0x16c475863903a6 0x642208033013e 0x129420083b280b7))))) (q (q (q (q (w 0x1a8c2db803f0076 0xf940c3403b8082 0x112c2e08209065e 0x1bfc47586390076) (w 0x40c279873909ae 0x12ac080403f8082 0xfc2cf86490c82 0x174085812f026e)) (q (w 0x74c24a848f0c62 0x27c47580790c72 0xcc09a805b007a 0x6605584410032) (w 0x208418181a30061 0x163407983dd07be 0x145419c84eb0d02 0x32c2ae80af0a36))) (q (q (w 0xec432d85dd0412 0xde445540318d86 0x1aac20d88e8807b 0x1b0441085d4807f) (w 0xeec410405b8d5a 0x1ee00c868e80f3 0x13ec0b182390665 0x5c0ac81d30506)) (q (w 0x494151877c802f 0x10c42348787114a 0x1104035842b002e 0x5da00bc07b023e) (w 0x173c33083bb08f2 0x22ac06d406b8cc6 0x1ac0858041013a 0x5c03d81150236)))) (q (q (q (w 0x10042a083ec80d7 0x8c41d783410aaa 0x16bc2e786610cb6 0x1f7c1a040978cc6) (w 0x170403c8231084e 0x1bfc01d844b0bba 0x15640e985410e82 0x234c31c85550aae)) (q (w 0x25c475810b0082 0x1ac24a86310ade 0x45408f811b0882 0x1244035c01700f6) (w 0x3b40eb81a680f3 0x604125851b0d02 0x1d343bb8263043a 0x7940e980bd048a))) (q (q (w 0x1e4475809f0c72 0x47c08d84410066 0x1ac00b807b022a 0x5e055806b091e) (w 0x11e442980b30941 0x5c0ed406b83ca 0x5c091807a802f 0x1ee0b3863880f3)) (q (w 0x18e204bc1650c71 0x18431c406580ca 0x2760e7863880c3 0x18e2053c2d30c71) (w 0x17e431c40af85aa 0x2ce41e86388163 0x18e205ac6030c71 0x6c406340b78bd6)))))) (q (q (q (q (q (w 0xde01b8638817b 0x18e2062c23b0c71 0x91c31c40c781ee 0x3600686388193) (w 0x18e2065c8310c71 0xd0c31c40cd82ae 0x35e1938638819f 0x18e2075c8bb0c71)) (q (w 0xd4431c40ed843a 0x3ce12b863881df 0x18e207ac34b0c71 0xd7c31c40f785f2) (w 0x3f61d3863881f7 0x18e207fc1850c71 0x238c31c410184de 0x4362298638820b))) (q (q (w 0x18e208ac1970c71 0x18c31c405780ae 0x5600a863880c7 0x18e208dc1430c71) (w 0x54c31c411f82d6 0x25604a8638824b 0x18e2001c0030c71 0x73431c412782f2)) (q (w 0x12602486388253 0x237200bc0170071 0x1e4261403983ee 0x5e0198019002e) (w 0x600b80010d1d 0x76a00cc0170099 0x148428a824b0186 0x7f400b80bb0092)))) (q (q (q (w 0x82c05e87830302 0x110400c843106c2 0x126020809f03ca 0x14a434087a503b5) (w 0x10ac00c822f0176 0x12422084950c62 0x1e608580498082 0xdfc310801d00f9)) (q (w 0x214c00384650772 0x51441c837500d6 0x8bc00b81e500d2 0x14842b885150a1a) (w 0x1d0405485250dfe 0x7613384150a46 0x1a8a03ec32505e9 0x14fc19f84010626))) (q (q (w 0xee41db82d9077a 0x23a440388f303d6 0x7424a863106f2 0x1d0437f86810152) (w 0x148c29285290a82 0x1e420a82670a42 0x12400c809f045e 0xd8200ec04103b6)) (q (w 0x17408b843100e2 0x7400b81fd0882 0x6740af40498002 0x1d7c0c4808f02da) (w 0x11e442980070496 0x1454286822f03ca 0x148c3a080a90a42 0xec108405d8dd2))))) (q (q (q (q (w 0x9ea01dc44b00d6 0x11ec03f802d038a 0xc4c18d820f005e 0x1ee4252836b0592) (w 0x1d8437083b30136 0x17042d1805d092a 0xec31086a30bba 0x143411784510832)) (q (w 0x1bfc29085710a82 0x149c26f852509c6 0x1ba429187410152 0x10b408e81210216) (w 0x110400c809f022e 0x23ac00e80010092 0x434242401d8082 0xb60ce84210966))) (q (q (w 0xbe38a873109a9 0xee13184871149 0x58c125827f0552 0x10ac3c1828b0302) (w 0x1112024c1fd0c6e 0xb0426c80890402 0x124145844b0a36 0x7f431b842b0656)) (q (w 0x604016815e80bb 0xb620c80070496 0x200c0e081b30fb9 0x145426c84d70a42) (w 0xb2035c51b0a32 0x16dc0e482bb0b2e 0x18dc20c820b0d3e 0x99c0f281fd0862)))) (q (q (q (w 0xdd4113822b044a 0x1b5c06c802a805b 0x92c09e802d0896 0x99c228841900d6) (w 0x18c4050837505f6 0x79402e810b0922 0x134347820b0862 0x7400b809f03b6)) (q (w 0x42428e402b8882 0x86c08580d1005e 0x79400c81db0d1e 0xd8400e849d013e) (w 0xae22084310056 0x9fc154803b0535 0x14540b185210386 0x10ac3c180490516))) (q (q (w 0x190a017c1fd0c6e 0x1b04282805f038a 0x108408883ad084e 0xb403b81810146) (w 0x10643cc80070496 0x42c13384910c62 0x7421881e5005e 0x2e430a8017009a)) (q (w 0x1e22081190b42 0x1df4213811100b5 0x14842c687dd0386 0x18dc08c80070a2a) (w 0x794017810b03b6 0x1104015804d0862 0x1e04f8017003a 0xb6116809b06e9))))))) (q (q (q (q (q (q (w 0x42c01680070b6d 0x13421881e5005e 0x1244318809f002e 0xe52003c441003a) (w 0x60421084270fd6 0xee0f284310496 0x237c00d81c511ed 0x148411e87dd0dea)) (q (w 0xec28d85150d02 0x170408c85a3064a 0x1c22586210dae 0xbc0858267005a) (w 0x27c0f281db009a 0x7400b84910c62 0x1e01584310882 0x215200dc49d0a39))) (q (q (w 0x6e00d833b010a 0x6c2db802d0a39 0x13a00dc1e5093a 0x4442e0822d00fa) (w 0x42c00d844b0062 0x7940ed804d0436 0x5c0038361013e 0x10c4228801d0832)) (q (w 0x74247802b0882 0xbc1b0400791d6 0x112422581ba8037 0x1a3c05081a88057) (w 0xb4052802b023a 0x6c08584910c62 0x7400c809f03ca 0x23ac21880070882)))) (q (q (q (w 0x2094055801d091e 0x400dc493000f 0x13403481da8003 0x43c07083610d7e) (w 0x31c3ff80530226 0x1ec0c68431002e 0x403088d7000e 0x760558441036e)) (q (w 0x9fc0068387021d 0x25401a82db0ffe 0x10ac1b085310f06 0x3622080010162) (w 0x76c085803d01b5 0x444318809f0082 0x187a015c0070932 0x11e4244401f803e))) (q (q (w 0x10408580a504ce 0x126400b804d013e 0x10c4006802b000e 0x2ac000801d000e) (w 0x45c000400d91d6 0xdf4397810a803b 0x18c40388265046e 0x2ac04f80db014a)) (q (w 0x110408e80170932 0x40068007022e 0x32000c0410032 0x2442c8400d803a) (w 0x86c06d83610216 0x110421880ab013e 0x1040068001000e 0x24c00340018036))))) (q (q (q (q (w 0x112c34540018002 0x7a2000c0010cfa 0x7640438007873a 0xe4a006c0010e56) (w 0x5a2003c001000e 0x400388410116 0x29c18c87ac800f 0x5e000882904c2)) (q (w 0x200cc0990001 0xe24000401b84ee 0xae0748000803b 0x2016c0e70001) (w 0x394000402f81ba 0xd607180008063 0x201dc0d30001 0x354000403d81be))) (q (q (w 0x13e12d80008093 0x2029c2610001 0xe3c000405b83e2 0x17e3c7800080bb) (w 0x2034c0a70001 0xb3c000406b8166 0x1de43a800080e3 0x203cc2f10001)) (q (w 0x2d4000407d8fb2 0x21605b800080ff 0x2043c8ff0001 0xa14000408983de) (w 0x2460658000811f 0x204ac4d30001 0x9740004099819a 0x27e06780008137)))) (q (q (q (w 0x2050c15b0001 0x3ac00040a381ae 0x2a60778000814f 0x2058c2790001) (w 0xb14000407380e6 0x2d607980008167 0x205bc0f50001 0x3dc00040b98726)) (q (w 0x2f607e80008177 0x2061c0ff0001 0x41400040c78202 0xa601480008197) (w 0x2066c8290001 0x15c00040cf822a 0x3460ae800080af 0x200ac0150001))) (q (q (w 0x17f400040d38236 0x35e08f800081ab 0x203ac0750001 0x49c00040d98732) (w 0x37e094800081bb 0x2aa000c0830001 0x11e43af4083803a 0x104085804d017e)) (q (w 0x98c05a81f7017f 0x109c051804f00a6 0x1662070c4310142 0x22c02f806d0ad2) (w 0x24405c80cd0016 0x9b405f400b80ea 0x7dc085804d01b6 0x384005802f010a)))))) (q (q (q (q (q (w 0x2840518427021a 0x20c22080570862 0x22e059878280bf 0xa6c31e87d50be1) (w 0x19b205fc52b09ee 0x191c2fd84f501be 0x18c405f855f11a6 0x6dc13f808b092a)) (q (w 0xbc05a81c303ee 0x13c02982630182 0x1f40bf8086816b 0x236c04b80bd029e) (w 0x16c07d82c711ba 0x15c02f80b50032 0x16e05580830882 0x17e00e800b0129))) (q (q (w 0x15cc14d86f701b1 0xaec040836d008a 0x15142568373104a 0xa4c05f805d00ee) (w 0x11600e863104c6 0x76c026881901b5 0xe1425683730216 0x7dc022808f009e)) (q (w 0xbc01680850386 0x28c086805f0182 0x15c00e83d50706 0x110424783eb0922) (w 0x34a022c0ab00b6 0x25404480b70862 0x1ec111405b803a 0xa4c03b81510052)))) (q (q (q (w 0x88403c804f0116 0x16c015802d010a 0xcc00e80370136 0x11422080ab0067) (w 0x7e00f8552806f 0x1aa022c77b00d5 0x1d202dc04500d2 0x40c08380c100aa)) (q (w 0x87c025809480ab 0x10ac054843103be 0x16a025c01d0f06 0x72c085405b8862) (w 0x11643cf8631084e 0x37424a804104c6 0x740fb80a70192 0xfa02ec05b0096))) (q (q (w 0x18ec26c85550002 0x16c24a863101b2 0x602e88250096 0x1b40ef809f0129) (w 0x3b422e80270176 0x7dc01c80c70192 0xe602d804b003a 0xdc22080010d1d)) (q (w 0xdc02d848f03b6 0x1dfc03a40018156 0xdc218806b008a 0x605580010126) (w 0x401bc01503fd 0x2f40328074807f 0xc4055805d80c6 0x131a02fc001007e))))) (q (q (q (q (w 0x22d4219878d04ea 0x2cc027801902de 0x36c1bc88188033 0x76c085804d0082) (w 0x1940588019018e 0x236c0e180450292 0x18c02e803b007a 0x400a8631003a)) (q (w 0x66055805f007e 0x11c0568065021d 0x1ec03880aa8077 0xd401e801f00ca) (w 0x6400081db0076 0xa7c3fe81748033 0xb1c25e80f907b2 0xc6404c80a10746))) (q (q (w 0x33421882f300c2 0x17403a80950122 0xc400c8015003a 0x172000c0ab0002) (w 0x16c247401f80b6 0x124c05580010032 0x220406740018032 0x27419e4019803a)) (q (w 0x19c1fe83bf10a2 0x2641a280730022 0x33403a80510142 0x1a400c80170172) (w 0x46218800103fe 0x4400280830171 0x1f40bf80c4800b 0x30c0b980d08023)))) (q (q (q (w 0x2bc0d580fb0196 0x4405e802711ba 0x25404880cd03e6 0x2ac000801d00ea) (w 0x2aa002c0050023 0x66002801780b6 0x3b40ef80bb0155 0x334029844101f6)) (q (w 0x1600280190106 0x2c40a7802506e1 0x1bc19a81dd05be 0x340ff808d07ce) (w 0x14421280010146 0x3621880a1035a 0x11540ff82c307cd 0xe7c00680c3021a))) (q (q (w 0x10940508085073a 0x2ac01684310002 0x3600b8083000a 0x18ec29081950099) (w 0xa4a00cc4b900aa 0x236c076804902aa 0x9600e8125014e 0x11541f382870271)) (q (w 0xbc21280a1073a 0x2140db81f707aa 0x8c0384027803a 0x71c31e40218042) (w 0x16a200cc0f10032 0x17b430385730766 0x1642a280810032 0x8141318021017e)))))))) (q (q (q (q (w 0x52445a804f0052 0x9fc013807f03be 0x2141ea81c303ee 0x14060802b005a) (w 0x12543188057003a 0x6600680010882 0x6c478804301ad 0x13c0db827f116a)) (q (w 0x12c01c81df004a 0x110402b8019008a 0x2ac0068005003a 0x28400380c2800b) (w 0x10f400e8095084a 0x434005400d8862 0x7404a80a10f06 0x3405580570862))) (q (q (w 0x110401380aa8017 0x5c21880010016 0xdc002c005091e 0x1401880108017) (w 0x1724052400d8016 0x48c08e8161009a 0x236c03281c300e2 0x174035803d0292)) (q (w 0x400e8063104a 0x2c00280150c62 0x212a005c0ab001a 0x24408b80070246) (w 0x123c00f8099012a 0x41f584250706 0x1e00e800b000a 0xfac00380310089)))) (q (q (w 0x16055800b000a 0x22406a84310efd 0x40018075012a 0x112000c01d000a) (w 0x4220803307de 0x647580ab000a 0x3c00040038012 0x1e0098000800b)) (q (w 0x2342000c1fd0001 0x1c0008003000a 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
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
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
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
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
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
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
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
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h59 h80 h95 h103 h115 h123 h125
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u119 := (R u55 Z2806 55)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u61 := (R u63 (R u55 Z3238 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u128 := (R u127 (R u123 Z3249 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2577808 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u82 Z1325 82),(R u55 Z2600 55),Z3976⟩,⟨(R u65 Z441 65),Z1538,Z2997,Z4082⟩,⟨(R (R Z746 u16 16) u47 47),(R u34 Z1922 34),Z3496,(R (R Z746 u16 16) u47 47)⟩,⟨Z1023,Z2242,Z3860,Z1023⟩⟩,⟨⟨(R u65 Z115 65),(R u123 Z1387 123),(R (R Z2748 u119 119) u125 125),(R Z4005 u115 115)⟩,⟨Z531,(R u80 Z1644 80),(R (R Z3093 u59 59) u64 64),(R Z4107 u103 103)⟩,⟨(R u80 Z812 80),Z2013,Z3614,(R u80 Z812 80)⟩,⟨(R u18 Z1094 18),(R (R Z2323 u111 111) u125 125),(R Z3906 u103 103),(R u18 Z1094 18)⟩⟩,⟨⟨(R u1 Z212 1),Z1426,(R u63 (R u55 Z2814 55) 63),(R Z4038 u103 103)⟩,⟨Z618,(R u98 Z1736 98),(R (R Z3225 u125 125) u128 128),Z4126⟩,⟨(R u18 (R u1 Z840 1) 18),Z2097,Z3716,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2357,(R Z3934 u115 115),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z334,(R (R Z1499 u95 95) u125 125),(R (R Z2933 u59 59) u61 61),Z4063⟩,⟨Z657,(R u98 Z1827 98),Z3427,(R Z4154 u115 115)⟩,⟨Z917,(R u98 Z2160 98),Z3765,Z917⟩,⟨Z1236,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3958,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1337,Z2647,Z3980⟩,⟨(R u65 Z450 65),Z1542,Z3010,(R Z4091 u115 115)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1937 98),Z3559,(R (R Z750 u31 31) u47 47)⟩,⟨Z1058,Z2261,Z3866,Z1058⟩⟩,⟨⟨(R u65 Z128 65),Z1397,Z2776,Z4012⟩,⟨Z546,(R u34 (R u1 Z1666 1) 34),(R u123 Z3106 123),(R Z4111 u103 103)⟩,⟨(R u80 Z816 80),Z2051,Z3618,(R u80 Z816 80)⟩,⟨(R u82 Z1109 82),(R (R Z2328 u111 111) u125 125),Z3919,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1447,(R u63 (R u55 Z2821 55) 63),(R Z4044 u115 115)⟩,⟨Z627,Z1751,Z3317,Z4130⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z2122 34),Z3735,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1210,Z2363,Z3940,Z1210⟩⟩,⟨⟨(R Z377 u16 16),Z1506,(R u123 Z2940 123),Z4068⟩,⟨Z664,(R u98 Z1839 98),Z3452,Z4158⟩,⟨(R Z966 u115 115),(R (R Z2191 u47 47) u59 59),Z3813,(R Z966 u115 115)⟩,⟨Z1262,Z2499,Z3962,Z1262⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1366 u31 31) u59 59),Z2690,Z3988⟩,⟨Z497,Z1551,(R u127 (R u123 Z3050 123) 127),Z4097⟩,⟨(R u80 Z804 80),(R u55 Z1961 55),Z3578,(R u80 Z804 80)⟩,⟨Z1069,Z2267,Z3875,Z1069⟩⟩,⟨⟨Z176,Z1404,Z2787,Z4021⟩,⟨Z557,(R u98 (R u65 Z1692 65) 98),(R (R Z3198 u61 61) u64 64),Z4115⟩,⟨(R u80 Z820 80),Z2057,Z3635,(R u80 Z820 80)⟩,⟨Z1129,Z2332,Z3925,Z1129⟩⟩,⟨⟨Z261,(R (R Z1473 u31 31) u61 61),Z2859,Z4052⟩,⟨Z634,Z1769,Z3325,Z4136⟩,⟨(R u82 Z903 82),(R u34 Z2135 34),Z3745,(R u82 Z903 82)⟩,⟨Z1215,Z2371,Z3946,Z1215⟩⟩,⟨⟨Z406,Z1528,(R u123 Z2953 123),(R Z4073 u115 115)⟩,⟨(R Z694 u16 16),Z1875,Z3462,Z4163⟩,⟨(R u18 Z983 18),(R Z2218 u111 111),Z3833,(R u18 Z983 18)⟩,⟨Z1280,(R u34 (R u18 Z2557 18) 34),Z3966,Z1280⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u123 Z1376 123),Z2700,Z3995⟩,⟨Z519,(R (R (R Z1629 u16 16) u31 31) u64 64),(R u127 (R u123 Z3063 123) 127),(R Z4103 u103 103)⟩,⟨(R u80 Z808 80),(R u55 Z1974 55),Z3593,(R u80 Z808 80)⟩,⟨Z1076,(R (R Z2300 u47 47) u61 61),Z3881,Z1076⟩⟩,⟨⟨(R u1 Z195 1),Z1414,Z2804,(R Z4028 u115 115)⟩,⟨Z565,(R u34 (R Z1729 u2 2) 34),Z3220,Z4121⟩,⟨(R u80 Z824 80),Z2070,Z3661,(R u80 Z824 80)⟩,⟨Z1167,Z2343,Z3929,Z1167⟩⟩,⟨⟨Z309,(R Z1494 u95 95),(R (R Z2907 u119 119) u128 128),Z4056⟩,⟨Z652,(R u34 Z1811 34),Z3337,(R Z4142 u115 115)⟩,⟨(R u82 Z910 82),(R u98 Z2151 98),Z3760,(R u82 Z910 82)⟩,⟨Z1226,Z2381,Z3951,Z1226⟩⟩,⟨⟨(R u1 Z420 1),Z1533,Z2966,Z4078⟩,⟨(R u80 Z713 80),(R Z1901 u103 103),Z3488,(R u80 Z713 80)⟩,⟨(R u82 Z999 82),Z2229,Z3849,(R u82 Z999 82)⟩,⟨(R u82 Z1316 82),(R u98 (R u82 Z2583 82) 98),Z3971,(R u82 Z1316 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1329 82),(R u55 Z2601 55),Z3977⟩,⟨(R u65 Z443 65),Z1539,Z2998,Z4084⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1924 34),Z3521,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1046,Z2250,Z3861,Z1046⟩⟩,⟨⟨(R u65 Z117 65),(R Z1388 u95 95),(R (R Z2750 u119 119) u125 125),(R Z4006 u115 115)⟩,⟨Z532,(R u80 Z1646 80),(R (R Z3094 u59 59) u64 64),(R (R Z4108 u103 103) u115 115)⟩,⟨(R u80 Z813 80),Z2016,Z3615,(R u80 Z813 80)⟩,⟨(R u18 Z1095 18),(R (R Z2325 u111 111) u125 125),(R Z3912 u115 115),(R u18 Z1095 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1428,(R u63 (R u55 Z2815 55) 63),Z4039⟩,⟨Z621,(R u98 Z1739 98),(R (R Z3226 u125 125) u128 128),(R Z4127 u115 115)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2102,Z3719,(R u82 (R u65 Z859 65) 82)⟩,⟨Z1182,Z2358,Z3935,Z1182⟩⟩,⟨⟨Z340,Z1500,(R (R Z2934 u59 59) u61 61),Z4064⟩,⟨Z658,(R u98 Z1836 98),Z3434,(R Z4155 u115 115)⟩,⟨Z948,(R u98 Z2161 98),Z3773,Z948⟩,⟨Z1242,(R u80 Z2476 80),Z3959,Z1242⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1341,Z2655,Z3982⟩,⟨(R u65 Z452 65),Z1546,Z3013,(R Z4092 u115 115)⟩,⟨(R u80 Z752 80),(R u98 Z1942 98),Z3564,(R u80 Z752 80)⟩,⟨Z1063,Z2262,Z3868,Z1063⟩⟩,⟨⟨Z139,Z1399,Z2781,Z4014⟩,⟨Z550,(R u34 (R u1 Z1668 1) 34),Z3111,(R Z4112 u103 103)⟩,⟨(R u80 Z817 80),Z2053,Z3619,(R u80 Z817 80)⟩,⟨(R u82 Z1113 82),Z2329,Z3920,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u31 31) u61 61),(R u63 (R u55 Z2823 55) 63),Z4046⟩,⟨Z628,Z1753,Z3318,Z4131⟩,⟨(R u18 Z894 18),(R u34 Z2125 34),Z3737,(R u18 Z894 18)⟩,⟨Z1212,Z2365,Z3942,Z1212⟩⟩,⟨⟨(R Z378 u16 16),Z1510,(R u123 Z2941 123),Z4069⟩,⟨Z665,(R u98 Z1840 98),Z3456,Z4159⟩,⟨(R Z967 u115 115),(R (R Z2193 u47 47) u59 59),Z3816,(R Z967 u115 115)⟩,⟨Z1268,Z2511,Z3963,Z1268⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z1367 u31 31) u59 59),Z2691,Z3992⟩,⟨(R Z510 u66 66),Z1552,(R u127 (R u123 Z3051 123) 127),Z4098⟩,⟨(R u80 Z805 80),(R u55 Z1964 55),Z3579,(R u80 Z805 80)⟩,⟨Z1070,Z2269,Z3876,Z1070⟩⟩,⟨⟨(R Z190 u66 66),Z1407,Z2788,(R Z4022 u103 103)⟩,⟨Z558,(R u98 (R u65 Z1694 65) 98),(R (R Z3199 u61 61) u64 64),Z4116⟩,⟨(R u80 Z821 80),(R Z2059 u103 103),Z3639,(R u80 Z821 80)⟩,⟨Z1135,Z2333,Z3926,Z1135⟩⟩,⟨⟨(R Z296 u66 66),Z1478,Z2898,(R Z4053 u103 103)⟩,⟨Z647,(R (R Z1793 u103 103) u115 115),Z3327,Z4139⟩,⟨(R u82 Z906 82),(R u34 Z2137 34),Z3756,(R u82 Z906 82)⟩,⟨Z1217,Z2374,Z3948,Z1217⟩⟩,⟨⟨(R u1 Z408 1),Z1529,(R u123 Z2954 123),Z4074⟩,⟨(R Z695 u16 16),Z1886,Z3463,Z4167⟩,⟨(R u18 Z985 18),Z2223,Z3835,(R u18 Z985 18)⟩,⟨Z1285,(R u34 (R u18 Z2560 18) 34),Z3968,Z1285⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1381,Z2706,Z3996⟩,⟨Z522,(R (R (R Z1630 u16 16) u31 31) u64 64),(R u123 (R Z3068 u115 115) 123),(R Z4104 u103 103)⟩,⟨(R u80 Z809 80),(R u55 Z1977 55),Z3595,(R u80 Z809 80)⟩,⟨(R u18 Z1077 18),(R (R Z2302 u47 47) u61 61),Z3895,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z206 1),Z1421,Z2805,Z4030⟩,⟨(R Z588 u16 16),(R u98 Z1731 98),Z3221,Z4122⟩,⟨(R u80 Z825 80),Z2076,Z3670,(R u80 Z825 80)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2345,Z3930,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z318,(R (R Z1495 u95 95) u125 125),(R (R Z2909 u119 119) u128 128),(R Z4059 u115 115)⟩,⟨Z653,(R u34 Z1812 34),Z3339,Z4144⟩,⟨(R u82 Z912 82),(R u98 Z2152 98),Z3762,(R u82 Z912 82)⟩,⟨Z1228,Z2435,Z3952,Z1228⟩⟩,⟨⟨(R u1 Z421 1),Z1534,Z2978,(R Z4079 u103 103)⟩,⟨Z716,(R u34 Z1911 34),Z3489,Z716⟩,⟨(R u82 Z1000 82),Z2230,Z3854,(R u82 Z1000 82)⟩,⟨(R u82 Z1319 82),(R u98 (R u82 Z2586 82) 98),Z3972,(R u82 Z1319 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1331 82),(R u55 Z2606 55),Z3978⟩,⟨(R u65 Z447 65),Z1540,Z3003,Z4086⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1932 98),Z3524,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1051,Z2254,Z3863,Z1051⟩⟩,⟨⟨(R u65 Z125 65),Z1394,(R (R Z2752 u119 119) u125 125),Z4008⟩,⟨Z533,(R (R Z1654 u95 95) u128 128),(R (R Z3096 u59 59) u64 64),(R Z4109 u103 103)⟩,⟨(R u80 Z814 80),Z2020,Z3616,(R u80 Z814 80)⟩,⟨(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3916,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1433,(R u63 (R u55 Z2817 55) 63),Z4040⟩,⟨Z622,(R u98 Z1740 98),(R (R Z3227 u125 125) u128 128),Z4128⟩,⟨(R u82 (R u65 Z862 65) 82),Z2103,Z3724,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1196,Z2359,Z3938,Z1196⟩⟩,⟨⟨Z343,Z1503,(R (R Z2935 u59 59) u61 61),Z4066⟩,⟨Z660,(R u98 Z1837 98),Z3439,(R Z4156 u115 115)⟩,⟨Z949,Z2166,Z3794,Z949⟩,⟨Z1248,(R u80 Z2479 80),Z3960,Z1248⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z1363 u31 31) u59 59),Z2656,Z3984⟩,⟨Z459,Z1547,Z3015,Z4094⟩,⟨(R u80 Z755 80),(R u98 Z1943 98),Z3572,(R u80 Z755 80)⟩,⟨Z1064,Z2265,Z3873,Z1064⟩⟩,⟨⟨Z146,Z1400,Z2782,Z4016⟩,⟨Z555,(R u34 (R u1 Z1669 1) 34),(R Z3123 u128 128),(R Z4113 u103 103)⟩,⟨(R u80 Z818 80),Z2054,Z3620,(R u80 Z818 80)⟩,⟨(R u82 Z1115 82),Z2330,Z3923,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),(R u63 (R u55 Z2824 55) 63),Z4048⟩,⟨Z630,Z1754,Z3321,Z4132⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z2128 34),Z3739,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1213,Z2367,Z3944,Z1213⟩⟩,⟨⟨(R u80 Z388 80),Z1516,Z2947,Z4070⟩,⟨Z666,(R u98 Z1841 98),Z3458,Z4160⟩,⟨(R u18 Z974 18),(R (R Z2195 u47 47) u59 59),Z3823,(R u18 Z974 18)⟩,⟨Z1273,(R Z2538 u115 115),Z3964,Z1273⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1369,Z2692,(R Z3993 u103 103)⟩,⟨Z512,Z1606,(R u127 (R u123 Z3056 123) 127),Z4100⟩,⟨(R u80 Z806 80),(R u55 Z1968 55),Z3589,(R u80 Z806 80)⟩,⟨Z1072,(R (R Z2297 u47 47) u61 61),Z3878,Z1072⟩⟩,⟨⟨(R Z193 u66 66),Z1412,Z2793,Z4024⟩,⟨Z560,(R u98 (R u65 Z1695 65) 98),(R (R Z3200 u61 61) u64 64),(R Z4118 u115 115)⟩,⟨(R u80 Z822 80),(R Z2060 u103 103),Z3641,(R u80 Z822 80)⟩,⟨Z1156,Z2339,Z3927,Z1156⟩⟩,⟨⟨Z300,Z1479,Z2901,Z4054⟩,⟨Z650,Z1799,Z3328,Z4140⟩,⟨(R u82 Z907 82),(R u98 Z2145 98),Z3758,(R u82 Z907 82)⟩,⟨Z1218,Z2375,(R Z3949 u103 103),Z1218⟩⟩,⟨⟨(R u1 Z411 1),Z1530,Z2958,Z4076⟩,⟨(R u80 Z700 80),Z1898,Z3465,(R u80 Z700 80)⟩,⟨(R u82 Z997 82),Z2224,Z3837,(R u82 Z997 82)⟩,⟨Z1286,(R u34 (R u18 Z2561 18) 34),(R Z3969 u103 103),Z1286⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u123 Z1382 123),Z2736,Z3998⟩,⟨Z525,(R (R (R Z1631 u16 16) u31 31) u64 64),Z3071,(R Z4105 u103 103)⟩,⟨(R u80 Z810 80),(R Z1980 u47 47),Z3596,(R u80 Z810 80)⟩,⟨(R u18 Z1083 18),Z2311,Z3896,(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1423,(R u63 (R u55 Z2808 55) 63),Z4035⟩,⟨(R Z590 u16 16),(R u98 Z1732 98),Z3223,Z4123⟩,⟨(R u18 (R u1 Z836 1) 18),Z2080,Z3680,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2351,Z3931,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z329,(R (R Z1496 u95 95) u125 125),(R (R Z2910 u119 119) u128 128),Z4060⟩,⟨Z654,(R u34 Z1813 34),Z3341,Z4150⟩,⟨(R u82 Z914 82),(R u98 Z2154 98),Z3763,(R u82 Z914 82)⟩,⟨Z1234,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3955 u115 115),Z1234⟩⟩,⟨⟨(R u1 Z424 1),Z1535,Z2991,(R Z4080 u103 103)⟩,⟨Z722,(R u34 Z1916 34),Z3491,Z722⟩,⟨(R u82 Z1007 82),Z2233,Z3858,(R u82 Z1007 82)⟩,⟨(R u82 Z1322 82),(R u98 (R u82 Z2587 82) 98),Z3974,(R u82 Z1322 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u82 Z1332 82),(R u55 Z2613 55),Z3979⟩,⟨(R u65 Z449 65),Z1541,Z3004,Z4090⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1936 98),Z3553,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1053,Z2255,Z3864,Z1053⟩⟩,⟨⟨(R u65 Z126 65),Z1395,Z2753,Z4011⟩,⟨Z541,(R u34 (R u1 Z1663 1) 34),(R u123 Z3101 123),(R Z4110 u103 103)⟩,⟨(R u80 Z815 80),Z2029,Z3617,(R u80 Z815 80)⟩,⟨(R u82 Z1107 82),(R Z2327 u125 125),Z3917,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z233 65),Z1438,(R u63 (R u55 Z2820 55) 63),Z4041⟩,⟨Z625,(R u98 (R Z1745 u66 66) 98),(R Z3228 u125 125),Z4129⟩,⟨(R u82 (R u65 Z864 65) 82),Z2114,Z3733,(R u82 (R u65 Z864 65) 82)⟩,⟨Z1199,Z2361,Z3939,Z1199⟩⟩,⟨⟨(R Z348 u103 103),Z1504,(R (R Z2938 u59 59) u61 61),(R Z4067 u103 103)⟩,⟨Z663,(R u98 Z1838 98),Z3451,(R Z4157 u115 115)⟩,⟨Z960,Z2170,Z3799,Z960⟩,⟨Z1259,(R (R Z2482 u111 111) u128 128),Z3961,Z1259⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z1364 u31 31) u59 59),Z2670,Z3986⟩,⟨Z471,Z1548,(R u127 (R u123 Z3045 123) 127),Z4096⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1948 98),Z3575,(R (R Z776 u95 95) u111 111)⟩,⟨Z1065,Z2266,Z3874,Z1065⟩⟩,⟨⟨Z158,Z1401,Z2783,Z4019⟩,⟨Z556,(R u98 (R u65 Z1689 65) 98),Z3177,Z4114⟩,⟨(R u80 Z819 80),Z2056,Z3632,(R u80 Z819 80)⟩,⟨(R u82 Z1120 82),Z2331,Z3924,(R u82 Z1120 82)⟩⟩,⟨⟨Z249,(R (R Z1471 u31 31) u61 61),(R u63 (R u55 Z2826 55) 63),Z4050⟩,⟨Z632,Z1763,Z3323,(R Z4135 u115 115)⟩,⟨(R u82 Z901 82),(R u34 Z2131 34),Z3741,(R u82 Z901 82)⟩,⟨Z1214,Z2369,Z3945,Z1214⟩⟩,⟨⟨(R u80 Z399 80),Z1527,(R u123 Z2952 123),Z4072⟩,⟨Z671,Z1852,Z3460,Z4161⟩,⟨(R u18 Z981 18),(R (R Z2196 u47 47) u59 59),Z3830,(R u18 Z981 18)⟩,⟨Z1274,(R u34 (R u18 Z2551 18) 34),Z3965,Z1274⟩⟩⟩,⟨⟨⟨Z88,(R u123 Z1371 123),(R Z2697 u115 115),(R Z3994 u103 103)⟩,⟨Z518,Z1617,(R u127 (R u123 Z3057 123) 127),Z4102⟩,⟨(R u80 Z807 80),(R u55 Z1970 55),Z3591,(R u80 Z807 80)⟩,⟨Z1074,(R (R Z2299 u47 47) u61 61),Z3879,Z1074⟩⟩,⟨⟨Z194,Z1413,Z2794,Z4027⟩,⟨Z564,(R u34 Z1719 34),(R (R Z3201 u61 61) u64 64),Z4119⟩,⟨(R u80 Z823 80),Z2064,Z3651,(R u80 Z823 80)⟩,⟨Z1158,Z2341,(R Z3928 u103 103),Z1158⟩⟩,⟨⟨Z307,Z1481,(R (R Z2906 u119 119) u128 128),Z4055⟩,⟨Z651,(R u34 Z1810 34),Z3333,(R Z4141 u115 115)⟩,⟨(R u82 Z909 82),(R u98 Z2148 98),Z3759,(R u82 Z909 82)⟩,⟨Z1223,Z2377,Z3950,Z1223⟩⟩,⟨⟨(R u1 Z417 1),Z1532,Z2965,Z4077⟩,⟨(R u80 Z701 80),(R Z1900 u103 103),Z3467,(R u80 Z701 80)⟩,⟨(R u82 Z998 82),Z2228,Z3841,(R u82 Z998 82)⟩,⟨Z1311,(R u98 (R u82 Z2577 82) 98),Z3970,Z1311⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u123 Z1383 123),(R (R Z2747 u119 119) u125 125),Z4000⟩,⟨Z530,Z1643,(R (R Z3092 u59 59) u64 64),(R Z4106 u103 103)⟩,⟨(R u80 Z811 80),Z2011,Z3613,(R u80 Z811 80)⟩,⟨(R u18 Z1089 18),Z2320,Z3901,(R u18 Z1089 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1425,(R u63 (R u55 Z2811 55) 63),Z4037⟩,⟨Z615,(R u98 Z1735 98),(R (R Z3224 u125 125) u128 128),Z4124⟩,⟨(R u18 (R u1 Z838 1) 18),Z2089,Z3697,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2356,Z3932,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z332,(R (R Z1497 u95 95) u125 125),Z2912,Z4062⟩,⟨Z656,(R u98 Z1826 98),Z3395,(R Z4153 u115 115)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2157 98),Z3764,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1235,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3956,Z1235⟩⟩,⟨⟨(R u1 Z426 1),Z1536,Z2992,Z4081⟩,⟨Z724,(R u34 Z1918 34),Z3495,Z724⟩,⟨(R u82 Z1009 82),Z2240,Z3859,(R u82 Z1009 82)⟩,⟨(R u82 Z1323 82),Z2598,(R Z3975 u115 115),(R u82 Z1323 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
