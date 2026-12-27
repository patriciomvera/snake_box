import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def s2574720 : Store4 := (node (node (node (node (node (lf 155659) (lf 4094107701) (lf 1089996469384528034) (lf 117658348077086)) (node (lf 1543675923) (lf 1581121) (lf 1085497268139327664) (lf 131954281152576)) (node (lf 10671595665) (lf 15906480331) (lf 3244303) (lf 10671595665)) (node (lf 129205167055019) (lf 16443416787) (lf 3309929) (lf 129205167055019))) (node (node (lf 13355901063) (lf 35737953558553) (lf 66528037642343) (lf 14631067738)) (node (lf 47830836387863) (lf 1646787) (lf 139104664576213) (lf 15369617486)) (node (lf 15101075609) (lf 113813011087502) (lf 3244331) (lf 15101075609)) (node (lf 15906349229) (lf 103972048106303450790821912) (lf 3219847) (lf 15906349229))) (node (node (lf 112709673787531) (lf 1414162721943142426) (lf 130307900334251) (lf 13825065014)) (node (lf 50029859676187) (lf 1646665) (lf 2039929) (lf 138553095848026)) (node (lf 1417379) (lf 123709085573321) (lf 3350935) (lf 1417379)) (node (lf 35737416622121) (lf 68725987057749) (lf 123154966773776) (lf 35737416622121))) (node (node (lf 113809185431687) (lf 139100906021045) (lf 139104396091597) (lf 119859250413626)) (node (lf 33537051025421) (lf 113813212455051) (lf 139104127525053) (lf 16241279078)) (node (lf 3825541129) (lf 102158438002440724053245970) (lf 3342673) (lf 3825541129)) (node (lf 132504104607913) (lf 139103322218653) (lf 86871887822876) (lf 132504104607913)))) (node (node (node (lf 1335431) (lf 12685058227) (lf 1876195) (lf 10604036126)) (node (lf 5570256915) (lf 175926222979120) (lf 134706483585203) (lf 13825065027)) (node (lf 15100797081) (lf 14832738445) (lf 3490077) (lf 15100797081)) (node (lf 8633913991695749628042) (lf 5973401671) (lf 3457387) (lf 8633913991695749628042))) (node (node (lf 1006739467) (lf 66524816023577) (lf 136905372803273) (lf 16107044899)) (node (lf 84023517546404981246148614) (lf 1876169) (lf 9298262528114529304756) (lf 136353267253326)) (node (lf 1008911880251736208) (lf 62128917192783) (lf 3457327) (lf 1008911880251736208)) (node (lf 1360113478899417126) (lf 1558296054712582170) (lf 3506557) (lf 1360113478899417126))) (node (node (lf 17043571204103) (lf 1548349) (lf 129758144315562) (lf 827446)) (node (lf 50029859659787) (lf 14027399367) (lf 136905574121656) (lf 131956428636256)) (node (lf 1482925) (lf 123709085573265) (lf 3506497) (lf 1482925)) (node (lf 62125695688721) (lf 123709890977997) (lf 131951059927056) (lf 62125695688721))) (node (node (lf 113811198697611) (lf 139101174472877) (lf 9298226494919463764140) (lf 128655343566906)) (node (lf 14832345243) (lf 129206509461643) (lf 139104060407996) (lf 138555109113976)) (node (lf 12416589993) (lf 133604958691475) (lf 3391835) (lf 12416589993)) (node (lf 1466419) (lf 8265136760400524181660) (lf 113260167282716) (lf 1466419)))) (node (node (node (lf 1335443) (lf 3825655859) (lf 7047274595) (lf 138549069316126)) (node (lf 14161207443) (lf 12953526449) (lf 134156727763122) (lf 1876163)) (node (lf 10537345169) (lf 1504246261309030414) (lf 3473695) (lf 10537345169)) (node (lf 7315234859) (lf 118211594469526) (lf 3457393) (lf 7315234859))) (node (node (lf 13624254603) (lf 136902151184553) (lf 1117020815994978472) (lf 105564793733166)) (node (lf 118208171532435) (lf 1026937276964864194) (lf 991319) (lf 136353804124246)) (node (lf 1368227) (lf 53331750395921) (lf 3309875) (lf 1368227)) (node (lf 11879702699) (lf 120960977617098) (lf 85771570872336) (lf 11879702699))) (node (node (lf 43433863553039) (lf 68723839311931) (lf 68727060930637) (lf 16107044918)) (node (lf 120407060603019) (lf 15638012041) (lf 136905574121656) (lf 1876070)) (node (lf 30239724199943) (lf 132505178579089) (lf 3195205) (lf 30239724199943)) (node (lf 62126769446953) (lf 121510733455517) (lf 86871619387416) (lf 62126769446953))) (node (node (lf 7600842271574581174410) (lf 7084401006900703232156) (lf 1657386792527921200) (lf 13087801408)) (node (lf 17044242358287) (lf 8634058123378647646346) (lf 3227907) (lf 17044242358287)) (node (lf 58827026571307) (lf 133605361344659) (lf 3318163) (lf 58827026571307)) (node (lf 92487031319405306755432466) (lf 9298167940976408625308) (lf 128653330300956) (lf 92487031319405306755432466)))) (node (node (node (lf 1543626759) (lf 3691405335) (lf 6913024039) (lf 12483584058)) (node (lf 1237015) (lf 1663171) (lf 112434528969722038816768052) (lf 16913031292)) (node (lf 15100780689) (lf 114363102478534) (lf 3195173) (lf 15100780689)) (node (lf 12684992683) (lf 53332287348809) (lf 3309941) (lf 12684992683))) (node (node (lf 11476885643) (lf 1531963) (lf 1630362445917470794) (lf 12482723894)) (node (lf 48932092846103) (lf 113812943986823) (lf 942135) (lf 14630568026)) (node (lf 434217) (lf 101553310987325458780586000) (lf 3359035) (lf 434217)) (node (lf 792729753094504590) (lf 1810525) (lf 102264245534736) (lf 792729753094504590))) (node (node (lf 43432789794823) (lf 68723839311917) (lf 132507057873069) (lf 105565599039546)) (node (lf 120409073868939) (lf 99739700883462732043010058) (lf 1711436585662906428) (lf 16644874360)) (node (lf 92370185240710) (lf 132506252353681) (lf 3359055) (lf 92370185240710)) (node (lf 132504104607919) (lf 139103322218709) (lf 119856968712216) (lf 132504104607919))) (node (node (lf 11879456911) (lf 1532079) (lf 132506990739664) (lf 123158187999296)) (node (lf 1288046537603203086) (lf 5436448781) (lf 3482023) (lf 1288046537603203086)) (node (lf 58827831861259) (lf 7852466261) (lf 3490145) (lf 58827831861259)) (node (lf 837768498751226002) (lf 193520556769360) (lf 102265185058846) (lf 837768498751226002))))) (node (node (node (node (lf 9518817198302440800262) (lf 7852204085) (lf 860261) (lf 119857371365406)) (node (lf 1812127763) (lf 1441187618913452080) (lf 1990771) (lf 133053792796736)) (node (lf 12953313437) (lf 14832771277) (lf 3522833) (lf 12953313437)) (node (lf 129205167022219) (lf 16443482325) (lf 3342697) (lf 129205167022219))) (node (node (lf 13356032135) (lf 66524816023607) (lf 62129454243913) (lf 15033720928)) (node (lf 47832447000599) (lf 1679555) (lf 139104664576181) (lf 13825261646)) (node (lf 15101075601) (lf 1712209) (lf 3309867) (lf 15101075601)) (node (lf 15906218125) (lf 51133398212635) (lf 3375485) (lf 15906218125))) (node (node (lf 918820095555379338) (lf 12685107379) (lf 130307900137643) (lf 14362001462)) (node (lf 50029725442067) (lf 5973352521) (lf 8121131113) (lf 15369764960)) (node (lf 1482915) (lf 132505178595529) (lf 3375425) (lf 1482915)) (node (lf 26941189333009) (lf 68725987057741) (lf 15369109520) (lf 26941189333009))) (node (node (lf 113810124972175) (lf 139100906021037) (lf 139104396091565) (lf 123157785346106)) (node (lf 10478020865789331144716) (lf 120410282221707) (lf 139104597410012) (lf 16643981414)) (node (lf 7046897705) (lf 120410953392339) (lf 3162451) (lf 7046897705)) (node (lf 132503030800529) (lf 139103053717661) (lf 10469425180) (lf 132503030800529)))) (node (node (node (lf 1597575) (lf 16443154611) (lf 1908965) (lf 128653464518686)) (node (lf 5570453523) (lf 1581241) (lf 133605898215603) (lf 13826023502)) (node (lf 12953313425) (lf 1695823) (lf 3522845) (lf 12953313425)) (node (lf 1417261) (lf 118211661586583) (lf 3309933) (lf 1417261))) (node (node (lf 1812062219) (lf 94300641405253634983526424) (lf 136905372803241) (lf 16241680498)) (node (lf 118207768879251) (lf 1745101) (lf 9298276040562678857908) (lf 138552290541646)) (node (lf 319523) (lf 53331750412305) (lf 3506479) (lf 319523)) (node (lf 1360113478899417102) (lf 1558295504352788506) (lf 3539325) (lf 1360113478899417102))) (node (node (lf 43431850270727) (lf 35738222026805) (lf 129207784521898) (lf 1876022)) (node (lf 50031738740763) (lf 15638012103) (lf 16712106168) (lf 133055940280416)) (node (lf 1876141) (lf 132505178595473) (lf 3522881) (lf 1876141)) (node (lf 35737416605713) (lf 139103322218715) (lf 136349106503696) (lf 35737416605713))) (node (node (lf 113811198697607) (lf 139101174472861) (lf 9298240007367613317292) (lf 131953878499386)) (node (lf 14832345229) (lf 129207314768011) (lf 3162371) (lf 14832345229)) (node (lf 15637815465) (lf 133605361377491) (lf 3473755) (lf 15637815465)) (node (lf 32439284441139) (lf 9298167940976811344028) (lf 119857237147676) (lf 32439284441139)))) (node (node (node (lf 1597587) (lf 3825655847) (lf 7047274567) (lf 442403)) (node (lf 12013756563) (lf 614467) (lf 1099011914909499570) (lf 835651)) (node (lf 12953297049) (lf 1504245711217672206) (lf 3490079) (lf 12953297049)) (node (lf 4094042157) (lf 14430027926) (lf 3482023) (lf 4094042157))) (node (node (lf 10403045515) (lf 136902151184537) (lf 1925227) (lf 123156980039726)) (node (lf 118208171532423) (lf 1630279) (lf 991287) (lf 138552827412566)) (node (lf 1400995) (lf 62128917192777) (lf 3326259) (lf 1400995)) (node (lf 97318524510351) (lf 120960977617050) (lf 86871082516496) (lf 97318524510351))) (node (node (lf 25840603750411) (lf 68723570860085) (lf 110016382146554406048989228) (lf 16241279030)) (node (lf 120409073885339) (lf 1663051) (lf 2072701) (lf 15705350250)) (node (lf 56628540203047) (lf 132506252353737) (lf 3293509) (lf 56628540203047)) (node (lf 62126769446929) (lf 139103053766861) (lf 10200989720) (lf 62126769446929))) (node (node (lf 26939175854093) (lf 1581243) (lf 1657386792527724592) (lf 113262583201856)) (node (lf 157232243359766) (lf 1679437) (lf 3293443) (lf 157232243359766)) (node (lf 58827831877675) (lf 8043744303020015894674) (lf 3375457) (lf 58827831877675)) (node (lf 133603213615283) (lf 1585320401323098192) (lf 138548935098396) (lf 133603213615283)))) (node (node (node (lf 2617434119) (lf 3691307031) (lf 6912794663) (lf 12885426211)) (node (lf 17044108140563) (lf 1728707) (lf 139104933028083) (lf 119860592590926)) (node (lf 15101075613) (lf 936862535504150670) (lf 3227941) (lf 15101075613)) (node (lf 15906218155) (lf 53332287332377) (lf 3342709) (lf 15906218155))) (node (node (lf 13624369291) (lf 1414163272303001642) (lf 1630362445917470762) (lf 12885426230)) (node (lf 12416393367) (lf 118211393151111) (lf 843863) (lf 128657491050586)) (node (lf 434221) (lf 123709085573325) (lf 3391803) (lf 434221)) (node (lf 1450033) (lf 68725987057755) (lf 105562780467216) (lf 1450033))) (node (node (lf 43433863667727) (lf 68723839311901) (lf 139104127639757) (lf 12482797626)) (node (lf 6862900449933387776138) (lf 99740291233316286277107722) (lf 1711436585126035516) (lf 16913309820)) (node (lf 3825541159) (lf 8265082710607389065360) (lf 3408207) (lf 3825541159)) (node (lf 132503030849681) (lf 123709890928797) (lf 10201382936) (lf 132503030849681))) (node (node (lf 14026940557) (lf 1532063) (lf 132506990739632) (lf 15369502784)) (node (lf 1302679) (lf 7315628109) (lf 3514795) (lf 1302679)) (node (lf 90068884478223274941366282) (lf 7852499029) (lf 3514795) (lf 90068884478223274941366282)) (node (lf 1482805) (lf 15101305041) (lf 105563719991326) (lf 1482805))))) (node (node (node (node (lf 1138823) (lf 7852236853) (lf 893029) (lf 123155906297886)) (node (lf 3422740499) (lf 175926223011896) (lf 7852679219) (lf 136352327729216)) (node (lf 15100797085) (lf 15906513101) (lf 3211543) (lf 15100797085)) (node (lf 6862972516324592599178) (lf 1761367) (lf 3359083) (lf 6862972516324592599178))) (node (node (lf 7305658333200028598407) (lf 35737953542169) (lf 62129454243881) (lf 835619)) (node (lf 47830836371475) (lf 1679561) (lf 139104933028053) (lf 128656685744206)) (node (lf 864778000343957648) (lf 53331750412365) (lf 3359023) (lf 864778000343957648)) (node (lf 8707709976289488486540) (lf 1558296054712647754) (lf 3391869) (lf 8707709976289488486540))) (node (node (lf 1171471) (lf 12550824091) (lf 129758144512202) (lf 14630469686)) (node (lf 50031738724379) (lf 7047094345) (lf 136905641238713) (lf 15033221216)) (node (lf 1417385) (lf 114912858284177) (lf 3408193) (lf 1417385)) (node (lf 35737416622097) (lf 68725987057693) (lf 9664512016) (lf 35737416622097))) (node (node (lf 113811198713999) (lf 139100906021021) (lf 132507057627309) (lf 15369453626)) (node (lf 10478164998020038606868) (lf 129207314800843) (lf 139104597409980) (lf 16912449638)) (node (lf 12416524455) (lf 133605092925651) (lf 3211609) (lf 12416524455)) (node (lf 132504104607889) (lf 139103053652125) (lf 102265050841116) (lf 132504104607889)))) (node (node (node (lf 1335435) (lf 12685090997) (lf 1941733) (lf 131951999451166)) (node (lf 10403111059) (lf 1581233) (lf 134156727894226) (lf 14631329882)) (node (lf 15100797073) (lf 1504246261309063238) (lf 3359007) (lf 15100797073)) (node (lf 3288703019) (lf 14430126278) (lf 3375473) (lf 3288703019))) (node (node (lf 5033287691) (lf 136902151184565) (lf 136904835670185) (lf 16912769148)) (node (lf 118208171548823) (lf 1876173) (lf 991347) (lf 14362132566)) (node (lf 352291) (lf 62127843434513) (lf 3522863) (lf 352291)) (node (lf 1360113478899384334) (lf 121510733439179) (lf 3383707) (lf 1360113478899384334))) (node (node (lf 25840603766799) (lf 35738222026797) (lf 1941613) (lf 835638)) (node (lf 85231410240267290920763402) (lf 13490512009) (lf 136905574121656) (lf 136354475212896)) (node (lf 1026919682631073954) (lf 132506252353741) (lf 3547567) (lf 1026919682631073954)) (node (lf 62126769446957) (lf 123709890977949) (lf 138548129792016) (lf 62126769446957))) (node (node (lf 113811198828687) (lf 139100905971869) (lf 1974385) (lf 136351925076026)) (node (lf 14832607389) (lf 8043708269824413548682) (lf 3187075) (lf 14832607389)) (node (lf 15637881001) (lf 120410953375891) (lf 3490139) (lf 15637881001)) (node (lf 32439284424723) (lf 9298167940976811278492) (lf 123155772080156) (lf 32439284424723)))) (node (node (node (lf 873787397950750854) (lf 3825655831) (lf 7047274535) (lf 1335350)) (node (lf 14161436819) (lf 680003) (lf 133605831098546) (lf 1597542)) (node (lf 15100780697) (lf 114912858300615) (lf 3522847) (lf 15100780697)) (node (lf 7315365933) (lf 118211594469526) (lf 3506545) (lf 7315365933))) (node (node (lf 11476787339) (lf 136901614182553) (lf 59930565173323) (lf 11677777966)) (node (lf 711652314142883974) (lf 56630687948871) (lf 942183) (lf 123159932829786)) (node (lf 1466531) (lf 53331750363153) (lf 3359031) (lf 1466531)) (node (lf 11879702671) (lf 120960977551514) (lf 95667175669776) (lf 11879702671))) (node (node (lf 43432789794827) (lf 68723570860061) (lf 139104396091627) (lf 16643981366)) (node (lf 120407194820747) (lf 58829979639883) (lf 1711436585663037532) (lf 16107044965)) (node (lf 56628003266567) (lf 123709085524113) (lf 3342661) (lf 56628003266567)) (node (lf 132503030849709) (lf 121510733389981) (lf 113259898847256) (lf 132503030849709))) (node (node (lf 10035389090457605750796) (lf 1581231) (lf 1657386792259289136) (lf 117660629778496)) (node (lf 157232243359758) (lf 5436448843) (lf 3326211) (lf 157232243359758)) (node (lf 58827831894059) (lf 1744981) (lf 3408225) (lf 58827831894059)) (node (lf 133602810945683) (lf 193520556802136) (lf 10940039198) (lf 133602810945683)))) (node (node (node (lf 10134610055) (lf 11437233557518980268054) (lf 13208337187768711561254) (lf 12886237248)) (node (lf 17044108140551) (lf 1859779) (lf 136905641320661) (lf 123159127523406)) (node (lf 12953264273) (lf 114363102478478) (lf 3309861) (lf 12953264273)) (node (lf 12685025453) (lf 53332287234073) (lf 3252619) (lf 12685025453))) (node (node (lf 13624500363) (lf 1414163272303001626) (lf 1630362445917274154) (lf 548918)) (node (lf 1269787) (lf 927851487757353094) (lf 843831) (lf 131956025983066)) (node (lf 10773348927599370633250) (lf 132505178595533) (lf 3506491) (lf 10773348927599370633250)) (node (lf 35737416622125) (lf 53332555816989) (lf 113259361976336) (lf 35737416622125))) (node (node (lf 81605370723237347941498886) (lf 106115557187757) (lf 139104127639725) (lf 13087752250)) (node (lf 8043492070650799079562) (lf 120410416455883) (lf 139104664527037) (lf 15704342630)) (node (lf 7046766631) (lf 8855446076609772716176) (lf 3457359) (lf 7046766631)) (node (lf 132504104607917) (lf 139103322218701) (lf 136349643374616) (lf 132504104607917))) (node (node (lf 7674638247921714299016) (lf 1433759) (lf 132506990543024) (lf 12885737536)) (node (lf 10671546511) (lf 14027432139) (lf 3547567) (lf 10671546511)) (node (lf 90068884532266470469812234) (lf 7852433429) (lf 3539297) (lf 90068884532266470469812234)) (node (lf 3825639475) (lf 15101296848) (lf 13087522846) (lf 3825639475))))) (node (node (node (node (lf 1204359) (lf 12416622771) (lf 958565) (lf 15369224222)) (node (lf 5570224147) (lf 175926223011888) (lf 134706483716307) (lf 138551351017536)) (node (lf 12953313433) (lf 15906611405) (lf 3244315) (lf 12953313433)) (node (lf 8633913990596238000266) (lf 5973401683) (lf 3391851) (lf 8633913990596238000266))) (node (node (lf 1138699) (lf 35737953443865) (lf 108807751456828358694338600) (lf 1335398)) (node (lf 47832447049751) (lf 1745097) (lf 139104933028021) (lf 131955220676686)) (node (lf 1008911880251736216) (lf 53331750412361) (lf 3408175) (lf 1008911880251736216)) (node (lf 1433647) (lf 1558296054712647706) (lf 3416479) (lf 1433647))) (node (node (lf 17043571204107) (lf 846779546229620890) (lf 129758144512170) (lf 15033172022)) (node (lf 50029859659795) (lf 7047159881) (lf 16712106216) (lf 128657893703776)) (node (lf 1482921) (lf 132506252353743) (lf 3473729) (lf 1482921)) (node (lf 62126769446959) (lf 123709890978005) (lf 128652524994576) (lf 62126769446959))) (node (node (lf 113810124955787) (lf 139101174472885) (lf 8855504637150434525356) (lf 12483084346)) (node (lf 10478164998020038606860) (lf 120410416439435) (lf 139104597278908) (lf 138554169589866)) (node (lf 15637749927) (lf 133605361361107) (lf 3359067) (lf 15637749927)) (node (lf 7084346957107568115856) (lf 9298167940976811344076) (lf 105563585773596) (lf 7084346957107568115856)))) (node (node (node (lf 1597579) (lf 16443187381) (lf 2007269) (lf 136350046027806)) (node (lf 12013723795) (lf 12953559225) (lf 134156727894194) (lf 15033983072)) (node (lf 15101075615) (lf 1504246261309063182) (lf 3408159) (lf 15101075615)) (node (lf 4094009387) (lf 14430126230) (lf 3408241) (lf 4094009387))) (node (node (lf 2885902347) (lf 136901614280857) (lf 1080992018976014504) (lf 11677384750)) (node (lf 118207768879239) (lf 1876181) (lf 991335) (lf 131955757547606)) (node (lf 417827) (lf 62128917192781) (lf 3162419) (lf 417827)) (node (lf 1360112928808026126) (lf 121510733373595) (lf 83572547584016) (lf 1360112928808026126))) (node (node (lf 43432789811215) (lf 35738222026781) (lf 68727060930667) (lf 15704342582)) (node (lf 120407060603027) (lf 15638077641) (lf 16712007864) (lf 835685)) (node (lf 56628003282983) (lf 123709085556881) (lf 3178821) (lf 56628003282983)) (node (lf 35737416572945) (lf 139103053766869) (lf 85772107743256) (lf 35737416572945))) (node (node (lf 6420178585566483398790) (lf 139100905906333) (lf 1657386792527921232) (lf 138550948364346)) (node (lf 1302559) (lf 8634004080183119200394) (lf 3195139) (lf 1302559)) (node (lf 1400875) (lf 133605092909203) (lf 3539291) (lf 1400875)) (node (lf 92487031301390908245950482) (lf 9298154428528259072156) (lf 10469818396) (lf 92487031301390908245950482)))) (node (node (node (lf 1543577607) (lf 3691405351) (lf 6913024071) (lf 12482723875)) (node (lf 15944596496403) (lf 1630403) (lf 2007157) (lf 16241942642)) (node (lf 12953297041) (lf 114912858300559) (lf 3178789) (lf 12953297041)) (node (lf 11879686315) (lf 53332287348821) (lf 3539313) (lf 11879686315))) (node (node (lf 13624270987) (lf 864792845361676440) (lf 59930564976683) (lf 131953073193006)) (node (lf 1253401) (lf 118211393167559) (lf 942167) (lf 15369715802)) (node (lf 1859747) (lf 62128917192721) (lf 3211577) (lf 1859747)) (node (lf 11745452175) (lf 120410617757850) (lf 9664118800) (lf 11745452175))) (node (node (lf 25840603750407) (lf 68723839311925) (lf 132507057873101) (lf 16912449590)) (node (lf 120409073868947) (lf 58829979607051) (lf 1711436585663037500) (lf 16242221170)) (node (lf 95668787273890) (lf 132505178546321) (lf 3162443) (lf 95668787273890)) (node (lf 132503030849705) (lf 139103053766813) (lf 117657945423896) (lf 132503030849705))) (node (node (lf 10035389090457605750792) (lf 1581215) (lf 132507057856721) (lf 119859653066816)) (node (lf 157232243326990) (lf 7315529805) (lf 3350935) (lf 157232243326990)) (node (lf 58827026554891) (lf 5973385299) (lf 3473761) (lf 58827026554891)) (node (lf 133603213598867) (lf 193520556802128) (lf 10603642910) (lf 133603213598867)))) (node (node (node (lf 13355835527) (lf 1515577) (lf 1908841) (lf 1597603)) (node (lf 30238650343447) (lf 11953940565911115726914) (lf 136905641320629) (lf 13825253454)) (node (lf 15100747921) (lf 114363102445710) (lf 3326245) (lf 15100747921)) (node (lf 15906250925) (lf 66526963769369) (lf 3187075) (lf 15906250925))) (node (node (lf 7453250302387237781643) (lf 1414163272302936090) (lf 130307900334283) (lf 1597494)) (node (lf 32437673631771) (lf 963880284776317062) (lf 712759) (lf 136354072559706)) (node (lf 1384611) (lf 114912858316945) (lf 3522875) (lf 1384611)) (node (lf 26941189365777) (lf 68725718605853) (lf 119856431841296) (lf 26941189365777))) (node (node (lf 113809185431691) (lf 106115557187741) (lf 130307900154029) (lf 113262180548666)) (node (lf 1286173) (lf 129206509478091) (lf 139104664395965) (lf 16107044966)) (node (lf 3825606697) (lf 1728595) (lf 3490127) (lf 3825606697)) (node (lf 132503030833297) (lf 123709890863261) (lf 138548666662936) (lf 132503030833297))) (node (node (lf 1204243) (lf 105565599940766) (lf 132506722107568) (lf 128655746220096)) (node (lf 10671595673) (lf 14832738507) (lf 3383707) (lf 10671595673)) (node (lf 129205167038635) (lf 14832804051) (lf 3539303) (lf 129205167038635)) (node (lf 7852171315) (lf 1053967672365564066) (lf 113260301500446) (lf 7852171315))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ca375c36b0719 0x18c2319c5c10392 0x16ea318c1c903a6 0x16d631885b5038e) (w 0xc72318c3290619 0x1ac2376c3210592 0x12f432a46b18976 0x14362d6850c8ddf)) (q (w 0x16b42a146f18a86 0x1bd637882868de7 0x1ba37bc0cb01e5 0xcfc18e46f9806a) (w 0x152a37ec0650df7 0x1bfe144854b89fa 0x144c14484fb0a91 0x1c0e2d685248e03))) (q (q (w 0x1bba382c50d0ae5 0x12cc32646ef895e 0x14e2377c6ef0dc6 0xcdc2e245398b5a) (w 0x1bcc29247078dbe 0x1c2617283b08a4b 0xc7a385c36b0761 0x16b42c6470d803a)) (q (w 0xcfc1a282b08e1f 0xd1617082b0867f 0x111228ac4fd0a29 0x71c1444711890e) (w 0x14a42c985108e27 0x199c257866c8e2b 0x1c5e05783928cdb 0x12be25784b10d59)))) (q (q (q (w 0x12be25786b10dc5 0x6aa258c0cb01e9 0x7dc00a46b182ea 0x167c29746e3826a) (w 0x4f40f785170a5f 0xa0e12882828e33 0x3d238dc2c90725 0x81c0fc471d8e2a)) (q (w 0x6640cd84e48e3f 0x1c8e29c85428e43 0x6b2392c45508f1 0x1444393c4f90a52) (w 0x126c248472981ee 0xa1c37880f68e57 0x1a1c12f866e8e5b 0x9ac132865884bf))) (q (q (w 0x169c2ba425f84be 0x15ec2bc426b8b4a 0xfdc398c5490e5f 0x157239ac2870e67) (w 0x15ec2af455d8b26 0x14ae0d683110a56 0x15122afc70507ed 0xa1a39bc5a50b4e)) (q (w 0x1ce62bc84fb0a92 0x15cc39dc5ad0acd 0x1cfe27d853c8e7b 0x143c3a0c5a70a75) (w 0x1cfe39f856c8e87 0x188634686210029 0x52346c73b0b45 0x52316c62d0d32))))) (q (q (q (q (w 0x5230ec6710c3a 0x52311c6230d1e 0xac230cc65d0c32 0x14a21ecc3dd07b2) (w 0x1c9c2a343dd89f2 0xcee19d82b08a53 0x197614c829b0761 0x8f229ac5ad0a69)) (q (w 0x103c271467183d2 0x13f42cb468f881a 0x12cc320469988ea 0x12fc31d47278d52) (w 0x18fc30a80148e8b 0x1d1e27e852c8c2b 0xac23a4c4bf0cad 0x169c2d243d387a6))) (q (q (w 0x13ee27d85128b4b 0x1392289c54f053d 0x183a3a5c40d081e 0x147a3a6c5f70966) (w 0x132a27bc13d09ee 0xa6c1ca451f8936 0x604224474f852e 0x18ec25986848303)) (q (w 0x191c25986cc8d0b 0x1d4624d848e8d9b 0x15623a9c529050d 0x1d5e2b987558b5a) (w 0xc7a3acc5a70ad1 0x126c263475b856e 0x1d7e2ae85108ebb 0xc7c18c803700dd)))) (q (q (q (w 0x1d8e14b82be8ec3 0x17ca3b2c2e70761 0x3da3b3c251049e 0x103c24647698e02) (w 0x2fc2f7476b8812 0x13223b6c6670c12 0x16423b7c40b081e 0x684224477189f2)) (q (w 0xc1423541998332 0x16b42c24773881a 0x9540ba823e8b5b 0x1dde0e282888eeb) (w 0x16123bcc5290511 0x161621d84710e1e 0x55a3bdc16903cd 0x1cdc142415782ca))) (q (q (w 0x1df6206846882cb 0x1dfe14287230479 0x145c3c0c59f09d5 0x5dc3c1c13d0006) (w 0x6ec23e478582e2 0x1e260ba81ae8f0f 0x1e2e0d58525050d 0x13ae27684eb0005)) (q (w 0x163a276c2c90ec5 0x8418f478d8b4a 0xc84276831c8f1f 0x14ec2d3852689db) (w 0x1e461bf83f08a77 0x177611082230bb9 0xac23c9c723047d 0x13f429f47958686)))))) (q (q (q (q (q (w 0x14fe22684da89fb 0x100609b84090801 0xc823cbc5390b45 0xdc225479985ca) (w 0x1c3c2ac479b806a 0x164427c85468ab3 0xf3e1e783d289f3 0xc7a1e9c5a70b0d)) (q (w 0xa6c1db45878686 0x167c2b1470f8532 0x167c2ab45638a9e 0xa7c16c854f0aaf) (w 0x167e1a383fc85b3 0x17223cec2e5076d 0x71c31bc637038a 0x16d431b479f834e))) (q (q (w 0x1e8622784da8c6f 0xe4a3d1c2b70725 0xac41bf83fd062a 0xeda18ac7a3071e) (w 0x113c23947a586d6 0x1ea61e482b08f4f 0x10c23d5c2b70631 0x10c623c847d02d6)) (q (w 0x1e1a3d6c2bb0729 0xdfc1584787889a 0x133c10784a88f5f 0xf1c3d444a9898e) (w 0x107c24b84c6878f 0x87c20f84ce8f53 0x1ece10382368f63 0x131c265816d085d)))) (q (q (q (w 0xcee1a0833a8f6b 0x14b21a0c3470631 0x168c26d452d8d32 0x1e042a744ff89fe) (w 0x1e0a2a7c29f0006 0x520f5c1eb03da 0xd4c158413f827e 0xffe20483fe83db)) (q (w 0xfb234cc73907e9 0x16521f5c3eb0556 0xdac1c743ed8af6 0x1e061c1848c8e73) (w 0xc623dbc3670766 0x10b426347b985ca 0x131c0b684ca885b 0x1eee02685b682db))) (q (q (w 0x1c141fa47bd8c5e 0xedc17f83b28e0b 0x169e2d3850e8f7f 0x8f43e0c74301e9) (w 0x1d0c11f47c384a2 0xec401d82ee8f8b 0x96c14242ef8766 0x11a618384688f8f)) (q (w 0x13fe1d284ff0acd 0x15a23e4c44f0871 0xea437b85698b4e 0xd340f645a78196) (w 0xb5406083a883db 0x11e40cf8468869b 0x164c2b5446988fe 0x2fc07945898b12))))) (q (q (q (q (w 0x1f361dd83a88f97 0x1f3e01d80330639 0xc321f6c3ed0af1 0x12f431a45798eae) (w 0x155414f46358c5e 0x1f4605d82368aab 0x1ba3e9c477098d 0x841c747d5823e)) (q (w 0x7c18c47d7871a 0x7419047d9863a 0x8f23d6c7ad0576 0x156423747db84aa) (w 0xe322acc3290c62 0xfda3eec7d7057a 0x1f6415f47df8652 0xca423942bf8632))) (q (q (w 0x1cf639e83f68fc3 0x16442c9857707ed 0xc1c18283fc8b23 0x11bc3c684d48b27) (w 0x1f9624d84e28fc7 0xafa3f3c0cb0481 0x32c1d447e985be 0x154e2a9829e8fd7)) (q (w 0x123424a820b0955 0x1d5e3ab83f68957 0x1fb6195804f061e 0x15b22b1c563053d) (w 0x3641db456d8af6 0x159e37985668fdf 0x3d2031c06306b9 0x88414446f3809e)))) (q (q (q (w 0x100614e84008fe3 0xdca1ffc13707fd 0x4cc0c243738536 0x61e0998186830b) (w 0x562176c29905d9 0xa5c15e41598262 0x7e609a81f8857b 0xbc20c4c1330311)) (q (w 0x103423342f18532 0x10be205842e88cf 0x1c7a235c40d08d5 0xa0431b471f826a) (w 0x4c609881568c6f 0xb6a0abc12d02f5 0x4b40be417b8526 0xa4e201842682fb))) (q (q (w 0x7c216dc4070931 0x4bc0f741f1825e 0x109e202845283df 0x1c621b0c29506c1) (w 0x4b43c24453825e 0xc563a783148933 0xa279c4f30005 0x13bc00144f589ea)) (q (w 0xe278800289df 0x4f2278c5170279 0x146c09e45178a32 0x4f628e813c8a33) (w 0x142214fc551053d 0x153428145098af6 0x142e2a6850a8a07 0x145a277c5a109dd))))))) (q (q (q (q (q (q (w 0x168414f45178b42 0xe2ce8002853f 0x13ca28cc59d0a31 0x15c42a944f38ae2) (w 0x14762a085328a37 0x5227ac54109e9 0x4dc00a41438286 0x4ce0998014826f)) (q (w 0x5209ac1350029 0x17d400a41418282 0x150631380148a67 0x53200ac62b0029) (w 0x340a640098012 0x46008814c801b 0xffa0a6c61f0299 0xa7409b43ff853a))) (q (q (w 0x536348814c826f 0x1502299c5fd0a65 0x1a5c00a45418d2a 0x15363ac855a802b) (w 0x4d22a8c0c50fb5 0x11f22a9c00d0012 0x15a407a455b860e 0xb7616e82be8ae3)) (q (w 0x1e022bdc4610861 0xe0424a459d86fe 0x1d7c07a45a1891e 0xc6401b82f08beb) (w 0x67c3be45fd863e 0xeaa30fc47908fe 0x96427b46278ad2 0x136c34683a88c57)))) (q (q (q (w 0x1a4612a83bf018a 0x11ca34bc3bf0699 0x2541b947198ee2 0x1e063c684d68e9f) (w 0x8fa3c2c1bb050d 0xd7c24847c18f82 0xc3a3f9c1e90fb7 0x17d6027832d0bea)) (q (w 0xff41b582fd0761 0x169426c43c98792 0x1fde2a582848feb 0x143a3fcc68d074d) (w 0x13fa3fac2550fea 0x136227fc44f05aa 0x1fee06287f98ff2 0xa123fec55d0625))) (q (q (w 0x66c23547ff8de2 0x200e222844b1003 0x162a402c0990725 0x654213c4270a36) (w 0x162e2d284d6832b 0x200a403c4a509c5 0xd7c1c7480385ca 0x202e24b84ca9013)) (q (w 0xefc1d3480d843e 0x7c1ca480f8182 0xd862b18360872b 0xac22b1c0ad071d) (w 0x11e2408c3e307ca 0x1232409c2cb0592 0x5ea40ac4a106ca 0xb6188830d005a))))) (q (q (q (q (w 0x160a0bdc32907f1 0x1cc41fa458389ee 0x3443d24731850a 0x204e409838c81a3) (w 0x18c240bc55f01e5 0x204a3abc2d30eae 0x1d64407481388aa 0xf4415848198a1e)) (q (w 0xc1c40043d187aa 0x55a1eac4450896 0x144a0abc5190a42 0xac2016c02d0aae) (w 0xe5c1f945138852 0x10a425443978782 0x115c23c43f3854e 0x136440682848953))) (q (q (w 0x944142451984a2 0x155e12882868a43 0x1dc426a87a908dd 0x15de2ba85a50aee) (w 0x79a3d4c4a5098d 0x94434c4801832e 0x12a60f684a88d33 0xe92406c3290e79)) (q (w 0x59426c473d8e7a 0x206e1b8849482cb 0x81c049824503f1 0x207604f80f2848b) (w 0xac240fc2cb0fb9 0x9941f448218606 0x208e24d87e509ca 0x1d3e246874f091d)))) (q (q (q (w 0x612412c2df0561 0x1c341c948278336 0x12943da470d8576 0xe041584829854e) (w 0x1cf6169873c8703 0xac2415c45d09c9 0xc72403c3cf100e 0xa9c1f4482d806a)) (q (w 0x20c605380f6905f 0xc72419c1fd08a5 0x166416d483585a6 0x96426d451b8a36) (w 0x8141bc851a8b33 0x20de1658318840b 0x123241cc2e90639 0x20f61b2883b893a))) (q (q (w 0x81626d820509a9 0x35e1b880d7076d 0x11e21b8c2df0df5 0xcf43ca46fb8602) (w 0x20fe214861e8f2b 0x1eaa420c2b10686 0xdbc1c747ab8686 0x1fa615287e89087)) (q (w 0x11fa37fc6ff0af9 0x8240fc484582d2 0x1bee37d861e908f 0x21260e581cf08a5) (w 0x123a3d7c2ff0f5d 0xae418f484b83d2 0xadc1b7838c909b 0x214619d83fc909f)))))) (q (q (q (q (q (w 0xe3239fc73f047d 0x133a429c36b056e 0x3141d3428b8516 0x1a661dd869890ab) (w 0x193232ac2290ca9 0x93c1434857896a 0xeec399855690b3 0x217612a84da90b7)) (q (w 0x193242fc2bb0725 0x13e43d348618976 0xe7c114873090c7 0xa1410184d88453) (w 0x1e4c2ab420384ae 0x324279473184a2 0xf6c1584793818e 0x219e1fe886587be))) (q (q (w 0x92e12582250509 0x185237ec2df0df9 0x243258011001a 0x21ae0e2885a90d3) (w 0xbc2436c0690641 0x192c43442f185fa 0x59e0b3815890d3 0x21be030805f0c29)) (q (w 0x18fc30a86e31035 0x7cc24f848e9037 0x6760ce847c90e3 0x1852439c0c50ee9) (w 0x3d243ac08d0f9e 0x1e5c3d048778182 0xc7a43cc2550eea 0x6b2030c2bb00c2)))) (q (q (q (w 0xbf41ad452d8a5a 0x21f6047813490f7 0xedc1da837f1041 0x21fe10581f89043) (w 0xc7a440c495091a 0xdac24a42f185e2 0x123410584949107 0x63c3c1420b86d6)) (q (w 0x82c0fc8494831f 0x218c2ab488586d6 0x14ec11d486383a6 0x112c41384448a77) (w 0xc741648820904f 0x53c3c148878642 0xc1c1f4414f82aa 0x11c20aac4e709ca))) (q (q (w 0x132c20f84970f02 0x1dbc36c4781899e 0xd76181835c8db3 0x6a23b7c1c70fe1) (w 0xb2c1c945258a4a 0x83414782368f07 0x155a147c4cb02da 0xc8c41a47f1838a)) (q (w 0x22260a986c4906b 0x39215cc2b90b0d 0x11e204bc0c3012e 0x98c27240c38852) (w 0x81c205855308ba 0x132c0b684c70e3e 0x123c246829b012a 0xc0422545878936))))) (q (q (q (q (w 0x12ec36f488b888e 0x16c2d9488d8d5e 0x1342de488f80a2 0x18ea447c88f0bfe) (w 0x1a8a448c67d097a 0x1b12449c641097a 0x11d244ac647097a 0x12f436f4897865a)) (q (w 0x222432348998ca2 0x226e25e86d09113 0x227625d84bd0c85 0x227435684bf0c99) (w 0x228604f8768913f 0x1aca451c459088d 0x228c3da46b38e92 0x81c2a9871f02fe))) (q (q (w 0x131c205816d0996 0x123c246829b012a 0xad615a85588e93 0x183430485ff0c0a) (w 0x2643b445598c02 0x223c0388637004a 0x20c43574025843e 0x14343b884710ca2)) (q (w 0x1c614485430a8e 0x11403881c71119 0x18d410f802500fa 0xad433c40258262) (w 0x1a0433e86730cea 0xff409a8559004a 0xbac13d827904e6 0xa6c3a78803075a)))) (q (q (q (w 0x123c24680950e3e 0x1822012c44d05a6 0x1e0a038c5f7097a 0xb3c01282730fa2) (w 0x1d2415382cb05a2 0x112c22381a3033e 0x228c20f85871116 0x81c2a9871f02fe)) (q (w 0x131c205816d0996 0x123c246829b012a 0x1b9425e8656804b 0x68e25d86a28263) (w 0x5215ac2cf0999 0xb4636b800d0012 0x14ca1d6c54d061d 0x443038009001a))) (q (q (w 0x4430e454d8c0e 0x156633d8009001a 0x11ec23f83050ef9 0x18de1bf83728c3b) (w 0x19d619583370d4d 0x17622c8c59108e9 0x11fa357c6bf073e 0x1d5418746bf83da)) (q (w 0xacc3fe856a8e93 0x126c272474f874a 0x14fe2d2853e8efb 0x1f6a233c30708cd) (w 0xa9c1f747d1892e 0x113c30547db854a 0x139423384e68ffb 0xe3c3eb80b488cf)))))))) (q (q (q (q (q (q (q (w 0xd3c1aa82b09007 0xf641e783e8869f 0xd561c188110606 0x11ea418c2ab06b5) (w 0xd54274488d82d2 0x118c0ce435589ca 0x228e2158844833b 0xea2452c1ed07f9)) (q (w 0xd5c15848a785aa 0x6ac015823e86af 0x22a60ba87030a72 0xc72455c7470add) (w 0x19418e48ad85ca 0x207c1c643498692 0x7840ee854c903f 0x1234047887e915f))) (q (q (w 0x21fe2d08365071e 0x22c6118822d0a99 0x133a30ec42b0c39 0x1902459c38d0596) (w 0x190245ac6510652 0xa6c3d748b780b6 0x154e00885528f5f 0xbba154c2a907e5)) (q (w 0x1dac25542ef8cba 0xa5614a836087e7 0x146a1b0c2af1051 0x1c3c4104407880e) (w 0x146e0a2861c8957 0x53a16ec2a505b9 0x5342a9414f8256 0xc280805c8aa7)))) (q (q (q (w 0xe5600e839480bb 0x1406002800701b5 0x221a30ec25b02c9 0x8c0b3465d85ca) (w 0x1aac19585cc8047 0x1dae16a869082cf 0x2086205840d08f5 0x16ca414c35f0929)) (q (w 0xca419686050246 0x160e2c18292910f 0x1ae03580690a65 0x111e223888b08d5) (w 0x11ae00282e909d9 0x203c276c68d09b1 0x3400881368d1b 0x20da445c4090012))) (q (q (w 0x1f7a41bc42f059e 0xdac246426b84d6 0x22ee1b587d69173 0x1fba45ec09d09e9) (w 0x1e343d348bf85d6 0x15dc3ef478d8f42 0x230e25284ca9183 0x1362462c2cf099d)) (q (w 0xafa3e8c3a70fa2 0xafe17287b9052e 0xe601c803d0f49 0x231e00880090265) (w 0x132626484dd08f5 0x10a464c42b099d 0x13a40d280eb00f6 0x209c231818908fa))))) (q (q (q (q (w 0x3c14c82a3029a 0x11841aa847c8087 0x129420080430562 0x1852021c49b094e) (w 0x4c03dc541097a 0xac4005c00b001e 0x10c27284611186 0x9cc36c84cf0852)) (q (w 0x3e46482750982 0x17aa021c8570ca5 0x3d425880eb817e 0x3e146800e8313) (w 0x154c3a884b905a1 0x130436c80111116 0x21a4007826704d2 0x1006007826704d2))) (q (q (w 0x8f40ba80bf0be1 0x62428787410476 0x3c21584c889d3 0xc42007c40103c2) (w 0x32c07544018836 0x132625c886881d7 0x340088009002a 0x103400ac5530ea2)) (q (w 0x8c411684631116 0xb542d34653801e 0x209e25e85408db3 0x3c116823110d2) (w 0x232e25e886890af 0x1b44007822d0462 0x8c411688570012 0x226c0064857801e)))) (q (q (q (w 0x8b4118886910ae 0x232c3684857801e 0x8b411888570022 0x12f43704231801e) (w 0x11ea021c0430972 0x27c2eb447b83ba 0x131423d45d7814e 0x8c4134800f09ca)) (q (w 0x12f4356400f8ca6 0x11ee25e85da8463 0x1932272c4bd0d71 0x193a2edc4b50972) (w 0x188a329c63902ea 0x1ab600680110012 0x1b8606280cb0bc1 0x190a42bc0c10bc9))) (q (q (w 0x2862eb85d30142 0x175e0d587150961 0x1502356c6c30d59 0x1b4400680110012) (w 0xb4600882d08013 0x12c2466c04d0bad 0x5d446648cf809a 0x23461a5847e919b)) (q (w 0x1baa469c2cb0dd5 0xb9c40f48d58592 0x22ec248808f026a 0x1e9446982b10706) (w 0xecc3df870f0e72 0x16c189470f86d6 0x23660e3828691af 0xa4a46dc2210509)))))) (q (q (q (q (q (w 0x1ca20aec41502ba 0x16c07b48dd80b6 0x714026876891bf 0xb6c28e859a91c3) (w 0x131a28ec1ff03de 0x1a02471c40f0816 0x1b722dac79f0b6a 0x6b4358864f02a6)) (q (w 0x96c1df868c8d63 0x1e7e047838e8d1b 0x3d239fc73f0751 0x95c31548e5809a) (w 0xf0c1e085548c57 0x212e24b884a91cf 0xfe229dc53b0351 0x11be199846f058e))) (q (q (w 0xf0c1e0832905b1 0x1e843d3846f0776 0x15242d287710e5e 0x113c14385450a8e) (w 0x11be1dd83f685b3 0x1f622c5c58b0a89 0x8c432148e985ca 0x136c3c382868463)) (q (w 0x1e1e16f84488c87 0x74c44b48eb88ae 0x12542d0837291db 0x136c21b83a886e7) (w 0xd7c24b87f88b43 0x16943ac87d08ff3 0x23be2b987de8fa3 0x23c611f874301f1)))) (q (q (q (w 0x23ce24f822d0995 0x153a237c33708dd 0xdf404080190586 0xfdc26c82f90052) (w 0x39407a80f307ea 0x13ec39785a301ce 0x8f429e85390a12 0xa612a80bf078a)) (q (w 0x39606583bb102d 0x236a073c5690699 0x207417cc50d0a86 0xdf611a88c8869b) (w 0x139a2a7c4290d7d 0x84411e48c98936 0xc7247bc28511eb 0x8ea1aec6ed06ba))) (q (q (w 0x1c0c29c81a9042e 0x844109853a842f 0x94410b85430506 0xa0e1dd84d8842f) (w 0x139a29dc4a50f29 0x14c27943cf879e 0x284300405380ae 0x1c5638a81aa8c03)) (q (w 0x19c41dd80cb0fa1 0xb543f548f98196 0xa7c2b283a08fd7 0x65c0cf8448853f) (w 0x22a416c843c8743 0x150c2d68175089e 0xb6612881c7050e 0x11f423f84650a25))))) (q (q (q (q (w 0xd461a883568a27 0x5d411d43578a26 0x4ec0ff84270acb 0x136417b8379080e) (w 0xb0c29c85a509b6 0x216c34c85430a8a 0x4ee1dd8251050e 0x119a0ffc0990ded)) (q (w 0x16c2584427894e 0x22a61df87d08d33 0x233a47dc4150359 0x143a382c3bb0e0a) (w 0x13439448fd8fa2 0x2406026872c91ff 0x132a22fc45f0891 0x96c2f44903890e))) (q (q (w 0x12242458024920b 0x122e10f87c68913 0x240222fc17f08bd 0xca42e44901838a) (w 0x1e4a33ac6750b7a 0x12fc430490780ae 0xeec195869a897f 0x11fa430c3f507f2)) (q (w 0x24261a5842b03c6 0x174a45bc8b70bed 0x17422eec5dd0caa 0x28e1c280a10146) (w 0x360a6800d118d 0x536253822f0995 0x1ab21c2c45b0f0d 0x154a22dc26304c2)))) (q (q (q (w 0xb420f1c1df03c6 0x1443c542d18dae 0x1c642884655838a 0x1e1e0e387e08daf) (w 0x1e2e3c383ed0fbd 0x1f862e683bb0b7d 0x150c381821b0359 0x16dc25e85c48437)) (q (w 0xe4615e8390918f 0x242e1de80e710ed 0x21aa486c51510ed 0x21ae2db86570656) (w 0x243e34d80c50bd1 0x199a0b5c16b03cd 0x5842784911897a 0xbdc0ca416189d6))) (q (q (w 0x3720cac4d509b2 0x18e206ec005000e 0x85446e49138196 0x150c47b49158426) (w 0x23de287850d0e82 0x245e22e826f0ef9 0x22400185070199 0x22624f84ca8007)) (q (w 0x113c35340cd845e 0x88c35445078d4a 0x25438f42238c82 0x179a48cc48d091e) (w 0x98c2a9425f84be 0x1f9e0ba87e69237 0x3d248ec1970019 0x24342b7491f817e))))))) (q (q (q (q (q (q (w 0x248602d8876921b 0x17d616a80c10be9 0x19a430588cf0b8d 0x9a4133888a9247) (w 0x5241338466924b 0xdce2a9837284cf 0x11f2233c90d0d2d 0x248c35d453f8a7e)) (q (w 0x11ee23d85d28d2f 0xdce008888b06e5 0x1aa62ea839f0d51 0xcac2e5839f0b5d) (w 0x16be1fa83f70d52 0x16ea2e5c4b50d05 0xe7c37446838202 0x13407b439f8bbe))) (q (q (w 0xfd41dd81668bbf 0xeec1cf416787f2 0x1aaa0b3c1670b5e 0x136a1cfc5f31242) (w 0x1d42354c6ab0a0e 0x1abc43045538aa6 0x16bc0b387e10d82 0x16be18183e682cf)) (q (w 0x1abe33781750dcd 0x1ba62b9832b0e91 0x6b2134c2691055 0x16343a387550802) (w 0x72444b84018b2e 0x1f2c37b85ea8e93 0x1c7638e81aa8fc3 0x16d2035c06d00d5)))) (q (q (q (w 0x102c387406d834e 0xb7615182dc8b6b 0x1fa2254c2ad0951 0x100c2c1470f8546) (w 0x153e153854e8b07 0x144a097c12f03d5 0x52c1ab41eb8296 0x12a615184a886af)) (q (w 0xd5a289c2a10a9d 0xa9c41841df83be 0x153e22785c686af 0x17023f4c19b0019) (w 0xa6c246482b822e 0x21860ba871c9063 0x21da44bc0c50be5 0x1b042f9890d809a))) (q (q (w 0x1ae2490c6110b9a 0xfd2491c5ef018a 0xacc40249278776 0x24a639d880e900b) (w 0xc72495c36b0765 0x21520d9c4490366 0x14e439d823d0fe6 0x24b61af87dc8fe7)) (q (w 0x19842f2890d0b71 0x18243e585ee921b 0x243648685f8925f 0x111a498c08d0265) (w 0x149414344478266 0x24ce02f88388a4b 0x124249ac1110b89 0x1054295493786ca))))) (q (q (q (q (w 0xf441644138826 0x14ae2bd82b0807b 0xa9415683010861 0xc622bdc5fd0632) (w 0xd2c49945fd8f2a 0x24e604c88de905b 0x24da49dc21f02c9 0xdc18f49378942)) (q (w 0x24fe24e87b4927b 0xcec4a0c365071d 0xb8e17183b09287 0x251614b82990631) (w 0x251e14d82970719 0x11e24a4c7370aad 0x14a2205c40b081a 0x20e2294c713038e))) (q (q (w 0xb8c177483980ce 0xbbe0e3847085c7 0x18021b1c3630675 0x147c3ed40a38146) (w 0x218a300c1150176 0x193c2db8639065a 0x218e32886570c82 0x111a421c0b11085)) (q (w 0x123a223c1370282 0x252e265816d0f66 0x19042db88ed0ca1 0x14960a98524929b) (w 0xe324a7c3650fb9 0x4c44042c98592 0x1942009c29d0536 0x195c32785e310f2)))) (q (q (q (w 0x225e44b86c092a3 0xe4a488c9110c71 0x1a9200fc01f003a 0x5d428686bb0d32) (w 0x254e14387310a86 0x1a1c3b5c44f0ed5 0x179c33b867f0ce6 0x229c2f846818d02)) (q (w 0x8fc12a85e90bd6 0x1f8428787410eb2 0x1dac306495581d6 0x180c2ff860b0bc2) (w 0x16943b386428ed7 0x190e28685430a1e 0x15a44abc0cb074d 0xeb445345698dee))) (q (q (w 0x170c06582d5009e 0x1adc35086070da6 0xeb619181ed06b2 0x170e04c835f0ad1) (w 0x7b423484290cd9 0x181e332886507b6 0x152439781670d99 0x14fc2a241678aae)) (q (w 0x17740b382850376 0x19f20b3c68504a2 0x155c4484685897a 0xb541d2856f0a96) (w 0x139627286448d43 0x16f22d7c3570b5d 0x17fc352869b119a 0x193c25e86dc8d6f)))))) (q (q (q (q (q (w 0x1cec1af89568d9b 0xfdc04c8573071e 0x18d40ed85ba8da7 0x179c2fd88730de6) (w 0x16ee37081bb0aae 0x1bcc31a81db0b7d 0x3ac128864312a6 0x6ec30186c10cee)) (q (w 0xb54370873e8dbb 0x31412a873e90e7 0xfaa4acc2d512a7 0x1fac306495b8206) (w 0x12f442447eb8d7a 0x216412580970aa2 0x15bc2a5850b09fa 0x17542de835f10aa))) (q (q (w 0x42408687dd0d46 0x120c1dc87db0bd2 0x1aac128869b0d3e 0x25e082810f0ce6) (w 0x5d44a986550b61 0x1fc2285c25105aa 0x17c42e388550ace 0x5d44ac450b8a16)) (q (w 0x142e285867f0bce 0x16fc0ba82510ca9 0xd7c28586bb0cee 0x25c1dc810d0fba) (w 0x142e3ed827d0c6a 0x1abc16a87670e7d 0x1b9c3608687112e 0x18d404b83b90a16)))) (q (q (q (w 0x43c082823904fa 0x11f42158800812f 0xbfc25484310892 0xfec08682ad0b26) (w 0x1f6c3ee837f07de 0x414285c27704fa 0x125c3f94097812e 0x95429081650a86)) (q (w 0x125c496868c8acf 0x159c10f82230996 0xe3c04c89548447 0x14f42b6885506be) (w 0x9d431a877502ea 0x243c35282230ce6 0x1aac34d85ff0bd2 0x159e0ba88728447))) (q (q (w 0x13a434c81e911f9 0x1b842b3860b00b6 0x1bcc2e344e984a2 0x6ec0ed80710d42) (w 0x1f74321847d06be 0x253c1d683ef0b26 0x1f6c11184e90c6a 0x13a604b86e10772)) (q (w 0xfbc2c985bb08f9 0x145427e894f075a 0x19fc453856f0a96 0x1f6c11186e109d2) (w 0x622274c3b9012e 0x3ac02d87750e86 0x1b742c9847c8313 0x13a44a783ad07de))))) (q (q (q (q (w 0xee404b87db0446 0x1a643ba85e0875b 0x15bc28a84fd0d2e 0x48c3ee835f074e) (w 0x1f6c11182390dc2 0xeb413a86350772 0x6242f544e9812e 0x18d427486030d76)) (q (w 0x1f6c11183ad04ea 0x6e20c4c3b9012e 0xd640ed84690046 0x11404c85cd0726) (w 0x1b64379816f0c6a 0x1d9c43985670962 0x15bc28a86110db6 0xd661dc86e7114e))) (q (q (w 0x9d431a81231241 0x15bc28a83590d0e 0x1b9c3608897114e 0x25c1dc82230312) (w 0x6c413f41898fb6 0xbfc224847d051a 0xdfc1f783fb0b26 0x8e43ed81890fba)) (q (w 0x127c11b4189812e 0x144c26384cf03ae 0x102c43286ef0852 0x1f42111c3fb022a) (w 0x88c13f43598ce2 0x46c0c480970472 0x71409d40978312 0x4042ea85bd0452)))) (q (q (q (w 0x944344869f01fe 0xa9415383e68313 0x120c1dc81888447 0x25c34e83eb08da) (w 0x19cc13e86350d36 0x13640dd89488313 0x252c183849708fa 0xe3c1bf83ff07ce)) (q (w 0x9441dc80fb02ce 0xfac08085af01fe 0x1ba41fb4167812e 0xee4341832b00a2) (w 0x19e413e863507d6 0x59c33b867f05aa 0x5aa0b3c189012e 0x112423e8479032e))) (q (q (w 0xdfc3d783e7060e 0xc0c080840b0446 0x9f43ee837f07ce 0x59c04b822307d6) (w 0x4c404b83eb0206 0x6ec29f857482cf 0x16cc195885b07ee 0x5ae12886050bfe)) (q (w 0xe0c27e86710921 0x136c1f385ab06fe 0x6261dc844d060e 0x150c2a2853906b1) (w 0x11f40dd8557032f 0x16bc0b580cb0312 0x15320b5c2510772 0x11fc23e842b08b2))))))))) (q (q (q (q (q (q (q (q (w 0x132c10f85208453 0x150c286869886b3 0x6ec0ed85570c6a 0x13a61bf87dc875b) (w 0xeb423e830307ce 0x14fe04b82230e4e 0x1a7434f86890275 0x6ec0ed83ad0c6a)) (q (w 0x1c8c290413b88da 0x132c0f4821f047a 0xf9c1bf83830922 0x130409d847d0606) (w 0x1c406581890a7e 0x25c0b3848302d6 0x157c379413b84a2 0x4ec448416b8656))) (q (q (w 0xc0c2ad413b89ca 0x22bc45880888313 0xf9c0c483ad83ba 0x25c3a683ff0b3a) (w 0x16da241c13b02ce 0x1bcc415453f822e 0x1b1c453856f0a2a 0x156e06583b90d3a)) (q (w 0x7940ec86b70c69 0x21822b3c1890376 0x7642e3863500b6 0x5ac0c481bb03ca) (w 0xfac1dc855b0ace 0xffc2ce83e70196 0x4ec0b380970906 0x120e0b3874c83b3)))) (q (q (q (w 0x8b4114811706ad 0x6241f383830996 0x59c1f58483075a 0x59e04b81d90276) (w 0x22520ecc2750c69 0x45c4634229812e 0x224c06583b902d6 0x4ec1f581670452)) (q (w 0x2244454097812e 0x11140f081dd0522 0xe42044c3070312 0x1392003c007011e) (w 0x1c7a04bc131012e 0xe0c24884cb000e 0x944354400786fe 0x212c26c413b8ce6))) (q (q (w 0x7fc1c74167847a 0x15d43ef41e186be 0x8a61b781f883ff 0x11ec431822102c9) (w 0x1ed4084810d092e 0x8e41dc87db0d02 0x1bbc04b810511c6 0x1ebc24383d48213)) (q (w 0x25c3ed87dd0f6a 0x41408486ef11c6 0xa4612888908213 0x13b44ab41098212) (w 0x1f743da835f092e 0x238c1dc87db0ed6 0x255c0f4882886af 0x32c27e873b047a))))) (q (q (q (q (w 0x4ec2ff85ab0b46 0x13f42d181668277 0x32c0b3c56f0e76 0x1c7a1c8c60d0fd6) (w 0x22cc24a8483811e 0x13fc1c844ed871e 0x32c0b389568723 0x13b41af83910c16)) (q (w 0xffc1ab88650276 0x238c04b82390772 0x255a09dc1090dde 0x168c28a873b03c2) (w 0x59e24b84d90b56 0x17fc065819706b2 0x42437783b90ce6 0x1f743fc87b483c3))) (q (q (w 0x238c1dc87db0dc2 0x183447685b286af 0x65c3b880cb0232 0x131c1ac841f0a8e) (w 0xd6649d88b2832f 0x121c1d282d307a9 0x168c39d835906be 0xee40cb849709b2)) (q (w 0x207a0cbc8e310ca 0x131a1acc7830b86 0x65c2fd835902ce 0x4ec0f0835710ca) (w 0x1bbc47180970772 0x1b32084c2910212 0x1cec1d282d507aa 0x125c24384d90b46)))) (q (q (q (w 0x25c3da835f0772 0xf9c17f82ad0dde 0x88c44987dd06fe 0x1ed2084c2910212) (w 0x9ac26c413b91c6 0x65e406895682cf 0x4244ad810f0211 0x9ae3a088f883c3)) (q (w 0x1ff430642918a1e 0x123c116822886b3 0x178a114c4cb091a 0x15a41c8c5cf013e) (w 0x954090835f0bc2 0xee43ed83570fba 0x25c377810903c2 0x11ba1abc1090236))) (q (q (w 0x141c2de86750aee 0x230227fc69d0d4e 0x1834302888706b2 0x13542a785c886b3) (w 0x1cec28a85a30de6 0xd6406589570ade 0x121c222811709fe 0x4ec24b87dd06be)) (q (w 0x1c158830705fe 0x7841ab83eb0446 0x238c04b82390772 0x4c427286ef0212) (w 0x25e13e8634800f 0x1f22084c1850891 0x93c39f411785aa 0x71c04b41e1818a)))))) (q (q (q (q (q (w 0x2204047849486af 0xa944174359871e 0xffc300894a89ff 0x131c47183d90f06) (w 0xdbc38f45078936 0x8e41ff881f091e 0x1bbc24d84c70a3e 0x93c3fb454f800e)) (q (w 0xe9c2f085fb0ade 0x1f2a2adc6e10ad2 0x17ac301824f0ffe 0x26407d855b0cee) (w 0x238c1dc83d90f06 0x147c10f849b098e 0x8340cc82708ab7 0x156c27f81550f5e))) (q (q (w 0x147c471849b0472 0x1c20ccc37f06be 0x3ec27280990ad2 0xd7c0cc88110f06) (w 0x238c1dc854f103e 0x1c377849b098e 0x153e1aa84308333 0x222c134c26907fd)) (q (w 0x147c0b68229045a 0x8e40cc86ef0936 0x17741444007800e 0x8a606287f28333) (w 0x8b62f784bd0bc5 0x1e11c8013000d 0xe7a2adc7d10a89 0x17cc373861101ce)))) (q (q (q (w 0x241435540e78d56 0x125c24584ca873f 0x1cec2a585a309b2 0xb5412d83a50ade) (w 0x19a433785e50cb2 0xc4a245c6610cbe 0x14542ae88df100a 0xb541d2856f0ad6)) (q (w 0x1c444986cd00b6 0x18d43ee835f04f6 0xd7c24584e504f2 0x1bbc1dc80070fba) (w 0x2064486448b8fb6 0x198433785e50bf2 0x17a440785fe8acf 0x17c4407860a8ad7))) (q (q (w 0x15ae1d2856b05aa 0x15340b7825d0349 0x12040a9842b035e 0x6961d686090bee) (w 0x69443b839101ed 0x15ac2b787470a2a 0x13941ff887101ce 0x48431a888f0ace)) (q (w 0x122c13a810f0246 0xc1c18487dd06be 0xee44a781ed07de 0xfac47187db000e) (w 0x3041a640e78dde 0x17542ff8641073e 0x23620d2c6730bd2 0x17d42dc425d8e6e))))) (q (q (q (q (w 0x19a42f2866b0bf2 0x1d2184c2730cbe 0x145428180f501c2 0x724239878d0b2e) (w 0x180c2df844f065a 0x1b042f586bb0d7a 0x18d444783090d36 0x122c087812304ea)) (q (w 0xfac00383b901ce 0x17dc12d852480eb 0x1c72070c5fb0c12 0x384073c05b0182) (w 0x1842070c1a5045a 0x38435585f301ce 0x16c0a9875281c3 0x1ae4301864504b6))) (q (q (w 0x1a6c36085eb0cee 0x79c31a811f01c2 0x5bc0dd83a10362 0x22422481890856) (w 0x1f743d7850b0952 0x13a41f7830711c6 0xfac37787db00ea 0x224388813a8113)) (q (w 0x13a43d783ef060e 0x1bbc47180750fba 0xb543f640758fb6 0x3863cf88028113) (w 0x229c015804b0005 0x1d5439d830f074a 0xb5419583f70ae6 0xe4c1af874e8007)))) (q (q (q (w 0x1fb4001402b871e 0x198c0c481db0b72 0x196c16a860707ce 0xee430b865f0cd2) (w 0x167403a80df000e 0x2442001c27907fe 0x7b441f404b800e 0x37e1ef88e310ca)) (q (w 0x24e2073c27b0095 0x16c2b7802b0a2a 0x24b40d2c071074a 0x18d444986cd05aa) (w 0x1bbc06f82230772 0x39c1ff859d00ea 0x1e82001c4e50006 0x27c46f40df84ba))) (q (q (w 0x123c38f84ca8363 0x1cec2d184d5092e 0x13b41af836f074a 0x45a0f3c3b910ca) (w 0x1d542d68631082e 0xb541dc87df0ae6 0x19bc335865f0cd2 0xb5422781e70cc6)) (q (w 0x19a4337866b0cce 0x45e1ff86650cbe 0xd7c24a811501c1 0x9ec36682d5034a) (w 0x224c1ff82790c6a 0xc3778007022e 0x2262003c3b900ea 0x24b416a83a5101a))))))) (q (q (q (q (q (q (w 0xee444988950d9a 0x139400180070446 0xc1c17f81808007 0x19443ef8646800f) (w 0xab415783e6822f 0x46422c877a8303 0x10a40618513099e 0x22ca0d2c8e303da)) (q (w 0x150c144821f1206 0x6ac176870307aa 0x223c0b781831122 0x3a408c824700da) (w 0x41431a83df01da 0xf6c4718865034a 0x1d4001804b04f2 0xe3c30080e081db))) (q (q (w 0x219408280ed0912 0x1d400186ef11c6 0x1c203ac0750236 0x150c38181ab00b6) (w 0x224410f88930512 0x5bc006849f0996 0x11240dd827b0856 0x6040c4847908be)) (q (w 0x18d417f83070606 0x1942003c3e7000e 0x4ea006c6df02a6 0x1c22287dd090e) (w 0x12c17f83070dde 0x1d411184e907ce 0x9cc02540038006 0x74c3b440038006)))) (q (q (q (w 0x11542a74007809e 0x39c09340758e96 0x39e00186ef0a0e 0x13a43a8891b02a9) (w 0x1bbc24d804b07fe 0x154a076c4ff0006 0x8bc07641279116 0x39c471851f02da)) (q (w 0xc377849b0a0e 0x110406e824681cf 0xa3c07d877d016a 0x1e0c1b784890c02) (w 0x12c1ec84c7103e 0x39c2c384090936 0x11e206ec0030dde 0x5b444540ed8856))) (q (q (w 0x13a40aa826104c6 0x126c02580dd09fe 0xc37780e70b0e 0x1e0a06ec04b04e6) (w 0x147c1ff894b0176 0x91a073c49b098e 0x110444581f301d2 0x10b4073858708ba)) (q (w 0x9943a588110936 0xf8c1f0882304e6 0x12c37780dd07ca 0x20c2001c9470006) (w 0x1184158804b853a 0x37634787e50936 0x28605080a30bed 0x28e22c83a108f9))))) (q (q (q (q (w 0xdfc26587b30921 0x10a41ec40e7893a 0x126c02588e3098e 0x17bc12a866681d3) (w 0x3cc37b88568303 0x22940c483ee8307 0x13c07b41a5928e 0x1c4c10d876883cf)) (q (w 0x16c0e38915038e 0x86410a877e83e7 0x86e10d82888447 0x2014188422d8ed2) (w 0xe6c1ce8554848f 0x996107823684bb 0xc7a147c6f110ed 0xe1c14a42ad80be))) (q (q (w 0xbec239429586ee 0xcbc2b9858d07ee 0x132c214838085db 0x1e0c21742fb899e) (w 0xc3e38a80f68613 0x63a00bc01702c1 0x20c017801b02b6 0x3dc07a81ad0356)) (q (w 0x56e10085150e8e 0x20c00d802f09e9 0x237c07a81ad0356 0x6e02d850d0e06) (w 0x160a0b0c42908fd 0x56c143416382c6 0x4ba0adc54b0512 0xf743f381af02a2)))) (q (q (q (w 0x14440df81c30e82 0x13446788cd0a1e 0xbc4190412f82ea 0x63e3ac83a482a3) (w 0x97a0d6c2d30755 0x181212fc0cb0182 0xbc62e086c7119a 0x12c2188c81f098d)) (q (w 0xb421c0c0cb0c4e 0x118c45184a70992 0x1d7423c84cf098e 0x56445801485a3) (w 0xb44215840b08c6 0x10ac2058014870f 0x1df4021439185a2 0xe1c1c8819d0727))) (q (q (w 0xe1e3588910833b 0x39c40883d902a9 0x8341e780431192 0x674253814d0996) (w 0x102c16884290856 0x1fcc2e540e7928a 0x97c1fb86590ae6 0x19dc2f3867904c6)) (q (w 0x134c2fd85590cfa 0x12d4365414d8492 0x1b142f686630452 0x1cbc1fb845b0d6a) (w 0x53414285430a92 0x1e5440384a50492 0xcf41a1832311c6 0x536073800b068e)))))) (q (q (q (q (q (w 0x67623b84dd098d 0x156435687330509 0x924191814d04de 0x5360738347033a) (w 0x20840cec8c30f29 0x9242ac82870376 0x97c0a5819c84bf 0xc8c1fb857d0a96)) (q (w 0x1b0c0ce414b8016 0xd1c0a6821f0296 0x1ea20a5c0e70016 0x1d2c1aa879508ee) (w 0x1df20a6c00b0686 0x5320cec75d08ee 0x10a0a5c0e70296 0x52c215814d8eba))) (q (q (w 0x60e0c186608297 0xd2c1a3826d0251 0x60e3f0818284bf 0x97c0cec19d0085) (w 0x14ea0a5c0e70296 0x232c004425f881e 0x97c3e984e284db 0x52c1dc825f8016)) (q (w 0x6ec39a414b81ce 0x1d2c41083b90492 0x9be33d868f0d86 0xb46215888d09a1) (w 0xb44136820d0995 0x227a1aac4e109be 0x8dc3ca837f0ac6 0x1384168851f0096)))) (q (q (q (w 0x9bc26f83550292 0x67402183470646 0x12e073814b04be 0xd2c23e40e79126) (w 0x86e10a821a833b 0x8b602d89150459 0x97e2638265099d 0x109a132c33707ed)) (q (w 0x253431d426f8292 0xd561b5804285a3 0x61a0d4c1c70351 0x6e401e819b0886) (w 0x66e27c8786830f 0xc7418f8023030d 0x76c03288d1033a 0x1b5c07a40238696))) (q (q (w 0x23620c3c04d066e 0xb94376419b8336 0xe4611088a086ff 0xe7e1da8791076d) (w 0xe860e986f50de5 0xa0a1d6c32d0e91 0x37a1dac2870e6e 0x1d7c46b43cf84b6)) (q (w 0x1c1c40b43d991be 0xeec04443db8c12 0xf7e13c86348113 0xf8600e80690c29) (w 0xf8e14b82990641 0xbf619082fd063d 0x11fa1f5c099102d 0x10343f443ef8856))))) (q (q (q (q (w 0x103e1568760881b 0x39a20bc49b0919 0x1d9417140e7801e 0x109e205846885c7) (w 0x1f72205c40b0861 0x251c40f442d928e 0x1106153893e8863 0xe3a0abc12d02ad)) (q (w 0xa6c17d4095812a 0x103e002840e85f7 0xeb20c3c1c9030d 0xabc22043ad80a2) (w 0x2560478094855f 0x1340e286f501e9 0x98c130888a8883 0x139c183877c84c3))) (q (q (w 0x116e19f80608887 0x118648f80bf0f89 0x17142f783c502d5 0x11a6372876d0c12) (w 0xe9a239c4830921 0x156c14344778ae2 0x94414884b08903 0x176404f86448523)) (q (w 0xdbc04a84948917 0xdbc0fb8494812b 0x23240d087e4894b 0x129e10a85208343) (w 0x112a254c35f101d 0x342206c445081a 0x51c0fc40d185d6 0x1334248842f0126)))) (q (q (q (w 0xac41cf83670706 0xf5414e840907a2 0x24c41c7409385ca 0x1f6401e836b0f4a) (w 0xc1c181870f0892 0xb941ea829d0126 0x75e0eb83ee8127 0x92076c45701d9)) (q (w 0x4dc24a429d893e 0xe3c1d9887d011a 0x1c2c1b587d705d6 0xa7614e840c8707) (w 0xfd41fc832711cd 0xe7e1c183fe864f 0x2f411e81e91106 0xf561b586950766))) (q (q (w 0xbac04788bb0269 0x8f405e87a50e72 0x123424883ff03d2 0xf541dc84d9092e) (w 0x16943a0869506d6 0xbc0c6815687ab 0x55a017c23d0476 0x1eaa000c4530002)) (q (w 0x55e15b8795127a 0x8ee26d8797047d 0x1792008c1690021 0x3ac33080c10dc2) (w 0xfbe24d816c81d7 0x19121fcc1210141 0xfbc09344099226 0xd8415b8824888b)))))))) (q (q (q (q (q (q (q (w 0xc2c073831f063a 0x13363d280028993 0xbd617a82f70871 0x586158879502c1) (w 0xd9c24882450995 0xd0c3ca84ab093a 0x834093424585ca 0x232428f83ef11c6)) (q (w 0x836065834c824f 0x132a10bc175042d 0x68409342f79232 0x5a60b48008824f) (w 0x30c35f861f08b2 0x1b4415381ed054a 0x131c24f84cf0d2a 0xec2154c2a90852))) (q (q (w 0xdac1ad887b0606 0xf44384434d91aa 0xa9c32e83670a02 0x714026815a86b7) (w 0x1b9412d85ee8763 0x110e24d84428873 0x12ae29086f10ded 0x15ea268c01d0f1d)) (q (w 0xf422444db8f2a 0x2343ce44dd85d2 0xf401f44df8122 0x17c3e782e10082) (w 0x12b404e822a807f 0x145c22984f30a6e 0x10604281fd027a 0x141412584bf0151)))) (q (q (q (w 0x192427584ef09e2 0x72c0e7863d0c26 0x56428d86ee8457 0x8ac052823110be) (w 0x14e40dc86410a86 0x8f4022804f0092 0x5bc0bc80410f86 0x110431a84d30866)) (q (w 0x18f4309864904a2 0x72c0e781bb0132 0x139424b828282b3 0x45444284cb0c8e) (w 0x178c1ff80430dde 0x20411885d301c6 0x8ac03f80a50136 0x3d4023804900e6))) (q (q (w 0x142427d85430b46 0x56411f853d0a72 0x87c12884330472 0x7bc25b80a8808f) (w 0x13bc11385310a0a 0x2140fe804109e6 0x14e407a823d0092 0x150c0bc81730a1a)) (q (w 0x94402382870e62 0x10631e86130c92 0xd7c27281ad0639 0x21fc24a88830f2a) (w 0x12fc11883ff0086 0x11e0f4863f0c96 0x74c23884c30a39 0x1e8426b848506f6))))) (q (q (q (q (w 0x2140238651089e 0x3d411e8641008a 0x1cec2d287710de6 0x15142a3850d0a72) (w 0x94421982390a86 0x74c0208650808f 0x9440238557050a 0x125c21b84d68083)) (q (w 0x2214272848f0756 0x10cc02183ff113e 0x176c0f7807f0116 0x7f40e784f10a5e) (w 0x155c142817303d2 0x16942a1823f047a 0x143c28687410eb2 0x1924309804101e6))) (q (q (w 0x3ca020c2510472 0x94402088f70446 0x11e12888f68083 0x11fc2a0819f0021) (w 0xd641ff80d10186 0x22cc263820f1176 0x1a5436883d10852 0xf2c154401186d6)) (q (w 0x12634a86d1078e 0xa94153881307e1 0x3f401980da80e7 0x10b4456879d09be) (w 0xd641ff804900e6 0x8e4008836b0e72 0x10c44f86ef097a 0x10b412283fe8023)))) (q (q (q (w 0xdac00888d506b2 0x1b4411c8043113e 0x4637784bd0d2a 0x1274024c4730995) (w 0x2472039c38f0f2a 0xac40c488eb01da 0x206024849d093e 0x77431a82170cf9)) (q (w 0x2960dd84bd03aa 0x2a626584830925 0xac400480a50311 0x10ac054849d093e) (w 0x20436683ff084e 0xe3c07382b70dca 0xc039830b071a 0x12f436886950022))) (q (q (w 0x227c02182390dde 0x255c455838680e7 0x19c03486090c6a 0x62418e81bb008a) (w 0xf415888eb0f5e 0x1e54386854102ae 0x1cc1af836f06ca 0xee400884e50006)) (q (w 0x1b4411c8043113e 0x18d2008c4bd0d2a 0x1a43668609025e 0x231c47584e500ce) (w 0xfc01e870b063a 0x10c44f833d05c2 0x4425e86cf0d26 0x1241c7403d804e)))))) (q (q (q (q (q (w 0xac4039c365093a 0x36e17487ab0103 0xd9424e80a9071d 0x39c06d83ff1082) (w 0x8e4021889f007a 0x1bbc25e86950da2 0x213c2a0403d8616 0x1cc3ca82b10e1a)) (q (w 0x612054c6950da2 0x115c051847d0366 0x36e19e88eb05be 0xcf43ec80950a81) (w 0x12f405480db07fe 0x10c44f8239007a 0x127c17b40958dde 0x10ac23e80a50012))) (q (q (w 0x1b9404a86fb0602 0xcf415282ab01ba 0x36c1ff86cd0022 0x1bbc01e84bd0152) (w 0xf6021889f0472 0x133c23f849f02d1 0x25634a84310622 0x2962158845099d)) (q (w 0xfd41cd839d080d 0xbcc0b285490e5e 0x944158847b050a 0x19f4214821f045e) (w 0x127c47984c70996 0xeec052800903f6 0x2541b5836509ca 0x1a5434986d10966)))) (q (q (q (w 0x227c1fe86c5007a 0x12e402181270dca 0x25625e86ef0022 0x474083811308d1) (w 0x24ba054c4bd0d46 0x1db401480470432 0x1b3c34982390bde 0xa625e86090c4a)) (q (w 0x1a8c02386f31269 0x2a433e80290c12 0x6843728239007a 0xff43628043012a) (w 0xa625e86ef0022 0x2f4065892b09c9 0x227c25e86090052 0x248a014c0110086))) (q (q (w 0x23d429040dd81fe 0xe9c2b7854b09fa 0xd7c27283bb01ba 0xa405685630e72) (w 0x8e4054867d04a2 0x227c1fe86c5007a 0x4404a81a10dca 0xa625e80430dde)) (q (w 0x88411b880b02c9 0x5140a4828104a2 0x4404a81a10dca 0x11ec25e80430dde) (w 0x9dc33e40a98052 0x1b141dd80a9015b 0x2540d086e507fa 0x12f402186ef0022))))) (q (q (q (q (w 0xdac1cf83588153 0x1a5411c8043113e 0x139206ec011097a 0x28a054c0dd0152) (w 0x1b642d386cd05a6 0xeec0548609013e 0xa423d80dd09ca 0x1b1404a81a10dca)) (q (w 0x44377804307fa 0xa625e803d0d46 0xd4c04ac3650859 0xa9c04a40a983da) (w 0xeec0938130812b 0x1a8c00880cb02d6 0xd4446380a90d8a 0x10c377803d012a))) (q (q (w 0x1a543688029113e 0xb2421640dd897a 0x18d43f8867c81c7 0x15f42a5827d04ee) (w 0x49c37283bb07ee 0x2a436283230022 0xf404a8351118e 0xa444f80430dde)) (q (w 0x37430486950da2 0x94446d4011897a 0x441a684e481bb 0xa4054809506a2) (w 0x12f43688695007a 0x1332008c043113e 0x3442a080cf0eae 0xee4152875d07e2)))) (q (q (q (w 0xe0c21684310566 0xca41ff86eb1176 0x226411c86a306b2 0xdac34a86ef0022) (w 0x12f43628043113e 0xc0c3e785408053 0xac4384879d09be 0x22ec1ac885307fe)) (q (w 0xdac34a86d10e72 0x10c44f82390052 0x24c3844029897a 0x1ce424883ff0906) (w 0x12741b08095107a 0x4411c8029054e 0x10c44f836b0dde 0x143c087892e8053))) (q (q (w 0x60430e83d50cfa 0x87c1dc83cd0bde 0xffc45986e50706 0xac404c84970936) (w 0xabc1c7804906b2 0x227c1b580290792 0x1bbc00882390086 0xa625e86950da2)) (q (w 0x17bc0c083bf0ff5 0x1c304403d8472 0xf408d81050cfa 0x87c04c84c7092e) (w 0x2264462871b059e 0x1b9435184e50022 0x231c071835f024e 0xa400183fd069e))))))) (q (q (q (q (q (q (w 0x10c37780950d2a 0x1e25e86d1113e 0x182423d82510419 0x46c08281150cfa) (w 0x1c3da8497007a 0x441fe80e306be 0x49c37284e50da2 0x10c44f80290006)) (q (w 0x1822003c4bd0dde 0xf636283bb032e 0x12f433e825102cd 0x13941dd80111132) (w 0xf408184970052 0x1a8c27280111132 0xa400181270dca 0x12f400386c5113e))) (q (q (w 0x19f201ec6ef0086 0x15f42a580dd0206 0x22642b1847b0fbe 0x1b141dd86a30022) (w 0x49c37284e5000e 0x1bbc25e80290006 0x10c44f803d06be 0x12407286088093)) (q (w 0xf41af838f0132 0xc09386e509ca 0x1bbc021889f0052 0x226400386c50652) (w 0xf625e86a30022 0x125c01e818102cd 0x1a8c00888990472 0x139400386c50776)))) (q (q (q (w 0xa400181270dca 0x12f43778043113e 0x60411488ee807b 0x8e402184bd0bde) (w 0x13941dd80111132 0x84401740498052 0x80c46c87a103a2 0x2264128885b050a)) (q (w 0xeec25e86cf0022 0x1822017c02909ca 0x10c41af89570206 0x1694017867d098e) (w 0x15d42a584fd0e76 0x1243ef857d0ae6 0x1b1419483bb007a 0x226409386e5000e))) (q (q (w 0x12f435184e50022 0x10c37780290006 0xdbc4234007913e 0xf624d8417091e) (w 0xd7c2b480fd0c11 0xffc1c680990992 0xee41658783059e 0x49c3ae813b05ee)) (q (w 0x1b440088239113e 0xa427284bd0d2a 0x1bbc021849b000e 0x151425386f68093) (w 0x1824065826b008e 0x94401484e50086 0x12f402486e50cfa 0x1c3417484468127))))) (q (q (q (q (w 0x213c16783ff106e 0x4ec17b816d098e 0x4411c8043113e 0x1c25e86950dde) (w 0x27c37b40cf8092 0x1822076c51501bb 0x43c491847b103a 0x148433e811b0466)) (q (w 0x13542d5854b0a2a 0x214426783b9043e 0x1c01486950da2 0x125c25e80490dca) (w 0x10c37780cf093a 0x374085860881fb 0x19f4383823308f6 0x1bbc008852107ee))) (q (q (w 0x1b9401484e50776 0x133c10f84bd0092 0x16ac28a854b0dde 0xeec26a85a90e5e) (w 0xa427280fd0d8a 0x12437280cf092e 0xa2c33e40dd897a 0x1140b788f104a2)) (q (w 0xb7c065831d0892 0xe3c15886090132 0x15041b7884f1086 0x113c36684dd0e1a) (w 0x226444f80dd089a 0x139434a86d10022 0x12437280070052 0x1bbc067849d097a)))) (q (q (q (w 0x51408440dd8086 0x213c158842f05be 0x137413a870d0a82 0x227c226844f0d9a) (w 0x1b4400888990472 0x12437280070d2a 0x374021849d097a 0xdc207ec0cf0dde)) (q (w 0xffc15880f9008a 0xe3c1ac88b30132 0x145439d895706be 0x1f8c2d585a30e0e) (w 0x24c06580fd09aa 0x226411c889f0c12 0x1c34a86d10022 0x107c021849d092e))) (q (q (w 0x33c37780dd098a 0x1b9401484e50776 0x1c1a049c4bd0092 0x226407e87e30216) (w 0x37420f84970022 0xa427283bb019e 0x24c25e80490dca 0x22641ab878081f3)) (q (w 0x1c342a040ff8dde 0x3fc22786cd1072 0x210c07c867d04a2 0x2264021889f0126) (w 0x12437280070022 0x1bbc06e84c5097a 0x74c2404093819e 0x19f446381811246)))))) (q (q (q (q (w 0x43c086810503f2 0x4444c82391086 0x124372802909ca 0x127442883b9093e) (w 0x1b143688695000e 0x33c37784bd0126 0x1bda06ec043113e 0x9440238165042a)) (q (w 0x125c25e80490dca 0xa427280cb019e 0x11ec07685aa808f 0x19f407e812109aa) (w 0xee406e8609008e 0x1b4404986c510a2 0x1c01484e50d2a 0x125c25e80490dca))) (q (q (w 0x10c37780cf093a 0x32c36983da808f 0xc8c008889f0c12 0xcec36283bb067e) (w 0x1bbc067849d008e 0x1c36886950086 0x124372802909ca 0xbc0564093897a)) (q (w 0x15d42a584fd0b4a 0xeec19183f70afa 0x1274023833b0d8a 0x1a5402186ef019e) (w 0xa427280070da2 0x24c25e80490dca 0xa601e88c8800f 0x5a017c2e10639)))) (q (w 0x80c12c80830192 0xa1c07b80f500ee 0x145428185a50eee 0xfdc2be85750a96) (w 0x5e02681c50776 0x15bc23e854b0f09 0x1a4406283a9089a 0x1ec251077e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,1094496220117393614),(3,483383),(4,98967590600806),(5,195),(6,131948911910951),(7,139104932995265),(8,16173719607),(9,16309051578),(10,9335174022960654942376),(11,170157800778035604002412226907182364614673),(13,1022662088029662530512739385375),(15,14429577351),(17,1085481322133446801),(18,1121530463943221474),(20,76473745663672971687551162),(21,64985297241889629805297678),(22,454634856505781752285016908601761049657410),(23,936862535705018507),(28,1094495120404078731),(30,596749967690269139898234003485),(31,936862535705043083),(32,37782879758955349006303249),(33,242),(37,1139547611097325760),(41,122406174417886809864421391),(46,1582191371073917348503010435743750),(48,968388282986668167),(49,594278926414552331282430550159),(53,932341339932188702),(54,1080969473349263407),(56,1294366),(57,1121529912308179130),(58,76473708761182571473682620),(61,9799024774),(64,616567590220344649317176852666),(68,37782879903088132489469969),(74,133605092925646),(75,1302574),(80,117658348617751),(81,1085496716772851885),(82,136905372598441),(84,601711705286055320747991744706),(97,1121528814205796553),(102,136905506594969),(104,8966176086146227085451),(107,1094495119531794579),(109,8892389103253648261258),(111,37783101309053562094321711),(112,968389380619354264),(113,118211594559694),(114,37782510941179011878084630),(115,139104932995150),(116,9335174031211086225629),(117,8043618172539943247899),(139,12987588814953570230326),(147,139104933011676),(152,2064508),(153,873792345753075846),(154,873796743799586950),(155,124804368777350),(157,136905574187208),(158,14905419600110310195234),(159,873791246241448070),(160,873793445264703622),(161,873797843311214726),(165,9335174030109292626078),(166,16980582632),(167,2089335797133173826439968242941962),(168,8634058125027579117706),(170,76473561110659443088392348),(171,596756015640326154993389813899),(173,8782530966338704686193726175043598),(174,1621361843598065703),(176,616566985757421332853243265200),(177,297137347494716231541116469282),(178,4612208486566060326968),(189,1585329197751664719),(190,10994736881380184383498),(193,10552519497145680912406),(195,34156139337708199907377169),(199,1878051628255952970),(202,517249969260297448407461202620828797698114),(204,1441288230401482800),(205,34156139337725794375401519),(206,1085497266461343889),(209,13825138766),(210,5111763976136230234897171453706396),(212,11142342363015744405542),(216,10551893424772149927961),(217,71335294263840300300902575),(235,1121528812326477993),(236,1581102),(239,9187564032778806075537),(240,27808651491859996669722653),(241,8892357563211104788625),(243,1288072926217814033),(245,75264524556531677361733805),(248,11289920815357093109778),(249,4169319980766740209695),(252,102266662445202),(255,1873559573903409231),(258,517249969341432039186687935647780430217282),(261,1094498968963571893),(269,2398324453953180459022),(278,2914878327861679611935),(280,1753174),(285,37782916774041237999403034),(290,5050921703014810258813643401060546),(291,12323393359143632035854),(302,123314123386405014953541657),(303,1121523863450353816),(304,1139535512979595432),(306,1585329197751697425),(307,9335151511563211907253),(308,1139544861378617517),(309,1032515439619671655611281924127),(310,12081004712),(311,9335174029561348718773),(327,1445705510245605390),(328,601676641603635984366515249166),(329,13282196222757367775272),(330,34458075608697675058839570),(334,9187573052624592257192),(335,2434136767347830231678982132613144),(342,936862535235281035),(343,136905507078357),(346,1121530461661241528),(348,1085481323139809415),(350,113263121064070),(351,8670956120623587909832),(360,111230030769548350676860982),(364,2535581007247792759327058047754287),(365,13724918087124272185396),(366,986405980098650317),(369,1053963273782313099),(374,1855545175393804336),(375,13577312604388730609711),(376,4746638492149973699033488326787119),(378,1630361895557537869),(379,1121530463943147706),(380,1292568831210217497),(381,9187564041576040202424),(382,113813212414094),(388,1080992018103337110),(391,1771099123350428106766),(392,9187577545228029640898),(394,68917073721254765286482070),(403,1010265462141132823407404638274),(413,8412728724089973891266),(415,8412670175645416308881),(416,1085491219147604166),(418,68916594069877852527411339),(420,1013423729169260689),(423,8412728724089973784721),(424,8892357580805304238225),(426,14698602707),(429,330793511344460040142892241302565749375111),(430,72543814313632103021019278),(433,564568668072129022462250311874),(440,1058459725644046478),(441,73450656238788712510881960),(446,136905372278937),(447,1058466322848489614),(448,3357676757270472679438),(450,1139539912234213546),(456,2398324453952106733582),(457,139104932954300),(458,118211594018951),(459,12987070831177098764368),(464,34155069282443883503108113),(470,4169432591649756012561),(472,1072086299601892661338254336017),(474,37783211944481458322112560),(483,8412728729038447247554),(484,1094498419207758029),(487,37783101309053562094215197),(489,3416427),(492,2914918868504595914774),(494,3481903),(495,1531950),(496,7637740259473471168566),(497,13893132430),(501,5571353610007043366938),(502,3023201),(503,139104933011625),(505,9298276039463033012434),(508,1013427576855838743),(511,1917155),(512,111527207249060129654824974),(516,981886976972283931),(517,1117025214578426056),(518,1058470170803470504),(519,7674777888649368551563),(521,31738103154494604124217358),(523,1139547611231699154),(534,118211594535112),(536,128107534762190),(540,1134992874849968189),(544,2398346971400487780369),(545,1139547611231527100),(546,9335174031210213441708),(547,76171182131329593450250374),(557,68916704772862491541774471),(559,1058458625931436205),(560,2213875024314985848846),(563,37782879876059934434238478),(565,1058463574068936843),(567,12987070839973862924305),(571,3394610782210705539086),(573,1245208),(580,1121529913650340019),(581,981868287690530839),(588,2170465435547780508135207559380998),(594,1094498968694907027),(596,12766097227253968789533),(597,37782289463144991978414102),(599,2031830),(600,1288079525166702606),(607,87),(612,5132066194896241322680912895819918),(616,114363102060679),(621,5030634339535122963086118865125570),(622,1062978718636040331),(623,1058466322848080019),(626,1785946),(634,15089733908562725388294),(635,15089887040847405711394),(638,3547451),(646,3383583),(652,114859759901061978576658491),(655,139104933011640),(656,1441220604597854264),(660,4169256925423617753102),(661,626472622171576106913025818818),(662,34155991687194967395319822),(665,711649014735487006),(666,3383607),(668,3383611),(671,106113408614416),(672,80273610948710),(677,3547457),(680,11585118278274758623261),(682,15052993570294320398402),(683,1441220604597854256),(686,3481935),(687,157786428899408),(690,11585037196439035723823),(692,3394610782212584628246),(700,1589814654229102662),(706,34156139382775536758947882),(707,1139547611231772898),(708,2974043),(709,1445724207648178236),(712,4169432588352093814832),(713,15906644173),(716,14020088505352482988077),(719,132506252443855),(720,7708172341677700124820318760296474),(722,3416445),(723,3394610777814538117142),(726,3383659),(730,1094502817254269082),(747,27505239328232134907518990),(749,115),(750,136349642924089),(751,1288055334031769617),(766,72846193301955953345216706),(778,80273610948662),(780,837749804301860922),(784,981864992377716826),(785,1008886590141939808),(787,1292583126337929242),(789,123617277192009961460531234),(790,1134987379708313724),(792,12322934001327489499206),(793,8264925050529462878257),(794,1425454),(795,995415378779332754),(809,1053944571010342955),(822,16644522042),(834,12885426231),(838,37783211917454912755327005),(840,4612172457219889520669),(844,10551947481162623344671),(857,16913186940),(863,72846340947976033335263408),(870,1917034),(881,8965991420966902775942),(885,133605361377478),(887,248),(891,1288079525166702614),(892,6420237140058287759494),(894,1058459725644292241),(895,194068164837424),(896,157784281120816),(897,3383599),(898,309514329630174494103362068497),(899,1080943082252017745),(901,1094495670428688586),(902,118211460325511),(905,1441214007528063023),(907,118210788794503),(908,1914091971287842864),(910,1771099123350428139534),(912,139104596893867),(914,1139543212648366288),(916,1771099121151404851214),(917,1139547611231568050),(918,2398346971950243561486),(919,3514721),(921,176478126571600),(924,133605361377430),(925,3383643),(926,7489814993673575350352),(928,3416379),(930,12885614656),(931,3547439),(936,1139547611231699122),(938,3383631),(940,3416411),(941,968388282987126926),(944,62871780463815627174445190),(945,117661167575174),(948,2398328957551734079502),(951,11806425149669825175577),(952,3481969),(953,1135039063399211180),(956,2398328957552807952398),(961,128107534688406),(964,11142315338119445266446),(965,34156139337732942140547119),(969,122407096840658888262115334),(970,8892357580805304344770),(972,1058466322848465038),(973,129207784038539),(974,1058466323049865370),(976,14020088508102268911676),(977,118211393167510),(978,1094495120404332698),(979,13577366650333239574576),(982,968389382498762887),(984,16710967353),(987,1094498968963555482),(988,1058466322915647686),(989,648548036309671951),(990,783705503623798799),(991,120410617782426),(992,2213875024314985824270),(994,1292566082363932698),(995,1441220604597829661),(996,13356005721448725102666),(997,1288061931101593622),(998,12765709902292852490266),(1000,1032515441575152628765896966170),(1002,68008497531913405362946182),(1005,1135028616763613340),(1007,1585329197751697487),(1010,1139547611231781084),(1015,986403780672577675),(1018,10588994112040552849437),(1025,968389379210018962),(1028,14429634643),(1033,9335137998014275797193),(1034,1139544311555875029),(1035,3579082725447916797974),(1037,73450582456301171074187318),(1043,80273610948663),(1046,1085496716705276043),(1049,282280554205729115229634494482),(1050,113808983597131),(1052,1058460275534192779),(1053,1121529913046376658),(1054,1121529913046393045),(1056,5111783787106199801156788100366530),(1057,133605092483219),(1062,936862535436583047),(1063,1094492920844198035),(1064,8412728728488221728962),(1065,1094495120404373705),(1069,37782510941179012280967216),(1070,14020088505352482938909),(1071,118211392749703),(1074,8412728729037172129949),(1075,8412728721890346549405),(1076,98967590600758),(1077,5111523776171343925250159546908719),(1078,932356186829086859),(1079,932325396946477110),(1080,1121529913046163637),(1082,7674777865008324853814),(1084,309519165923766777377276010522),(1086,873796744135131270),(1089,1094498968963571890),(1090,8966135553749580988562),(1092,123151745146919),(1093,124806650757288),(1096,1572928),(1097,1687630),(1098,1835104),(1100,1966192),(1101,1876023),(1102,1753191),(1103,214),(1106,8892357587952868163778),(1108,1032515441575152628214060523546),(1113,1121514518809747640),(1114,1080977166776803382),(1115,927828388281180175),(1116,1099011914909573335),(1117,133605361377415),(1118,1012654900665982928595003260938),(1119,1058466323049701515),(1123,1179664),(1124,1139547611231649980),(1126,32342123247851515010080785),(1129,1094502817254269129),(1130,1094495120404390089),(1132,1441214007528095791),(1134,2914801762269296582678),(1135,1288072927291629590),(1136,2398328957001978265617),(1138,1288055334031802385),(1140,1058466322915647623),(1141,1085496716705767594),(1145,136905506693301),(1149,11142306355109513519118),(1151,1771099121151404851217),(1152,2398346971400487747601),(1155,1002758937318736161087940681743),(1156,1121528812259319953),(1157,32342344752912628957028366),(1160,1523770),(1162,2914842299064660647967),(1163,9335174031210683146397),(1170,1139535513248047272),(1171,1585335794821455960),(1172,15237573604870793191453),(1177,1058460275534078091),(1179,1139544310817661106),(1184,133605092925590),(1185,601707776166416069465973735574),(1186,13960339651),(1192,5111761502066994175337067939487770),(1195,12765561280206010277919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574720,get4 s2574720 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574720 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xff4452836501c5 0xa9c0ab40478b3e 0x2d400f884c8093 0x13c12381e6803f) (w 0x111413482f680ef 0x10a041c8f30936 0x161c02140938886 0x33e4418042815b)) (q (w 0x190206ec26b0085 0x11ea027c5b7009e 0x13423040ed813e 0x3f61a3831c81f3) (w 0x1a2a07fc4950085 0x40e14b82990682 0xf1a083c4a304cd 0x10a084c00311a6))) (q (q (w 0x94411e410b8e56 0x7d4021410d8196 0x4be24f8042823b 0x10a0a2c48d0085) (w 0x1b8c02141578922 0x59e243804282b3 0x10a0b4c49b0085 0xd94021416b8942)) (q (w 0x5ce1b3804282db 0x10a0c0c3690085 0x1274021418586de 0x65e0fb80428313) (w 0x10a0cfc7a50085 0xfcc02141a18f6e 0x6e63f28042835b 0x10a0e5c3c90085)))) (q (q (q (w 0x20f402141cf902a 0x79e375804283bb 0x10a06bc0d70085 0x214c02141ed909e) (w 0x7d6442804283df 0x10a0fbc20b0085 0x21c40214025804a 0x80e40d804283f7)) (q (w 0x10a105c7510085 0x22e4021420d9176 0xe601c8042841f 0x10a108c5b50085) (w 0x1ce4021421591aa 0x8664648042842f 0x10a111c51f0085 0xabc02142298fa2))) (q (q (w 0x8be49b80428457 0x10a11bc9430085 0x1c2c02140038006 0x91e48b8042847b) (w 0x10a009c0130085 0x1224021424b9086 0x9a61b9804284cf 0x10a135c4170085)) (q (w 0x22a402140e981d2 0xa0641d804284fb 0x10a141c4450085 0x344021428b87de) (w 0x916122804281a3 0x10a14bc4a50085 0xa7402142918522 0xa601480428533))))) (q (q (q (q (w 0x10a054c0a90085 0x1cc0214127824e 0xa764a0804280e7 0x10a04ac0950085) (w 0x11c02142a986b6 0x20e0418042808f 0x10a040c0810085 0x4240214107820e)) (q (w 0x10e06680428213 0x3b2066c5890879 0x43c31d42ab8242 0x1d5403b42af84b6) (w 0x9442c540778a1a 0x5a432b844f0aae 0xf3400142c9892e 0x18fc325889f008e))) (q (q (w 0x294214825e8597 0x97e1a3811510ce 0xb2a17bc0770a85 0x18fc32586ef04be) (w 0x8ac428425f8236 0x1bbc12f863f0c96 0x1e8c0f6801e8597 0xb2c43283fb113e)) (q (w 0x454082863f0c96 0x17dc17b8198803f 0x18ec0e98115020a 0x7c320832d0236) (w 0x4642db825f0ca2 0xa243d882d08333 0x66403b85430b1a 0x18ec0e981050bee)))) (q (q (q (w 0x7c320832d0236 0x4642db825f0ca2 0x98c333401f913e 0x12f423186ef0726) (w 0x23c10b40118022 0x1f203bc1f5019e 0xcac32885b703c6 0xfda03ec64b0652)) (q (w 0x18ea03ec07d0af2 0x200c08782af02ca 0x6b4267821f0176 0x7c1e585e30cae) (w 0xdc018807d0c8e 0x185415982cd0c82 0x85410681e703de 0x1efc15883b905a6))) (q (q (w 0x8440d083b3033e 0x125c0fb83550c7e 0x1dc0678197041e 0x185445f864b07fe) (w 0x65c1aa8217041a 0x80a018c077019e 0xc403b80d9041a 0x185404682168063)) (q (w 0x8f41d9803b041a 0x205c2fb403786aa 0x185443a80d50646 0x191c3ce84df017a) (w 0x18fc0f783c707fe 0xee401883550c96 0x85c04c820d006e 0xf2c39281168077)))))) (q (q (q (q (q (w 0x16942b9885d0cae 0x1f2c226850f0a1a 0x18e42fb85e30892 0x22fc06a80d10072) (w 0xee41d7808d0c2a 0x85c04c820d006e 0xec07184310c82 0x13d412e403986aa)) (q (w 0xfd4192805900aa 0x15742b9830d0626 0x65202ac5110a1a 0xfdc1fa87df0736) (w 0x194202cc5730b46 0x1d5431886ef0186 0x178c1eb865700b2 0x18bc13c86390f96))) (q (q (w 0x184c324805511be 0xacc01b83b90c7a 0x190407184330132 0xec0f382bd0582) (w 0x174c03f843f05a6 0x4dc05885f70156 0x21f40ab84970062 0x18fc01c819f05d6)) (q (w 0x1561aa820d042e 0x9e431c87f50f95 0x178c32b83d90c5e 0x154323801f0796) (w 0x2c40ab85f7092e 0xb4c175813710fa 0xd5431f8039033e 0x83401b83b90062)))) (q (q (q (w 0x85c04c81e70566 0xc201bc03b0c82 0x16da018c03707fe 0xc444e4037823e) (w 0x4442db40398c9a 0x1562d185188077 0x6440be40598a96 0x23644d864a80fb)) (q (w 0x17f2058c3b90fbd 0x1260468049068a 0xc6a061c33f0559 0x189a02fc05f067e) (w 0x17a068c6f70196 0xc8c39e405f811a 0x7401084d10642 0xab403d40218776))) (q (q (w 0x24414d833f08b6 0x23444f816d0716 0x144438c800c81ab 0x114006c0f70e52) (w 0x54c210852c820b 0x17dc304860d0c1e 0x1c2082c045020a 0x8cc03688910ed2)) (q (w 0xc1415882b5043e 0x1e6c024844902ce 0x1bc3b086f905d2 0x11414d816d0c6a) (w 0xeec0c7410f811a 0x3dc31682d30a1e 0x188c31080150896 0x4cc09f81370282))))) (q (q (q (q (w 0x1bbc087806b00d2 0x2441af829b0132 0x227c05780d50716 0x55200ac08d008a) (w 0x412035c9250226 0x1dcc226806b00da 0x59c31a810f0646 0x1a401a83190892)) (q (w 0x50c174879b0092 0x26400a81470292 0x2bc06a816d0122 0x5614d889f0716) (w 0x5419082e900f5 0x227c1c58091015e 0xd60a686ee802b 0xd427280210261))) (q (q (w 0xac4167835f112a 0x5b41c5801d05fa 0x2d444f870d0536 0xd540468091002a) (w 0xd5444f4015913e 0x222419b800c8043 0x13409888ff089e 0x1b3431a81270392)) (q (w 0x231c13c86ef1132 0x1c400a80990222 0x227c1c5816d0092 0x24400280b50536) (w 0x23414d80c2801b 0x1ac139812880d7 0x227c1c5816d001a 0xf9c1678034801b)))) (q (q (q (w 0x5b418f83030562 0x222201ac08d0536 0x1ca4463889904ca 0x9cc286806d0ae6) (w 0x11403480f70c6a 0x5b40248111006a 0x4ea01ac3b90536 0xc0c18c406b82d2)) (q (w 0x3401a83e905c2 0x5b403880210132 0x1405a889f0716 0x15a427240058122) (w 0xee4006c35f1222 0x1b601084e4806b 0x2be364863305e1 0xeec09881270ddd))) (q (q (w 0xb4c4368635015e 0x49c33740af81a2 0x30e331866d0776 0x34405782d300bd) (w 0x1241af806d0186 0xd4006829b02da 0x540108071000a 0x1604c889f0716)) (q (w 0x542006c0071221 0xe2c048807b003a 0x227c00280150042 0x7441383e0800b) (w 0xd8c18f40158122 0xa6c00a803582a2 0x234002889f0716 0x23414d8034802b))))))) (q (q (q (q (q (q (w 0x743ea80b4806b 0xe2c0488015006a 0x186200ac005113e 0x47c1c0806f04f2) (w 0x1ee418c862105a6 0x11444f838b06be 0x5400e8533016a 0x112a01ac091000a)) (q (w 0x4cc09b8035062e 0x54048829b003a 0x760b6833a802b 0xa6c0028035863e) (w 0x23444f838b002a 0x541c5840e802b 0x227c14d801d113e 0xd200ec08d000a))) (q (q (w 0x1400a801d00d2 0x23414d889f0716 0xfb4237400581f6 0x231c09883370f4e) (w 0x225444c86cd09ca 0x18e40728656802b 0x762fb86470c8a 0xc5201ac08d0561)) (q (w 0x23419d4049811a 0x1a6046884080bf 0x1e52036c08d069d 0x23435f4091811a) (w 0x2d6046852a815f 0xd42061c08d046d 0x23413440d1811a 0x3ee04681a481ab)))) (q (q (q (w 0xcfa082c08d05f5 0x234141410f811a 0x45e04681608227 0x1322094c08d0489) (w 0x23426d4133811a 0x51e04688508283 0xaa2054c08d0151 0x2340414149811a)) (q (w 0x11e04680468107 0x202084c08d0211 0x18ac1424081811a 0x5461f5838e811b) (w 0x1a4a0a9c1890069 0xa020aac63d097a 0xc8c0a8416182e6 0xc1fe41518772))) (q (q (w 0x59e16f803482cb 0x5ce0aa809b1179 0x49a036c06d07f9 0x34423e418f8006) (w 0x66638080f48323 0x1820d2c2f90361 0x1f1407941ad8696 0x78e37f82648363)) (q (w 0x55407b890701e5 0x7d60c4815683df 0x14820fbc10f1265 0xe3a101c3bb0e66) (w 0xe3a107c0ab030a 0x55424c40ab8156 0x8560aa85548423 0xb2102c1550409))))) (q (q (q (q (w 0x5543c9402d82aa 0x53e0aa814e8467 0x14a11bc15505b1 0x5540ca405382aa) (w 0x56e0aa815a832b 0x6a11ec15504b9 0x55414f401b82aa 0x1760aa805c848b)) (q (w 0x5a12ec155064d 0x5541d8401782aa 0x8e13c802282ab 0x12a075c0ef01d5) (w 0xd1c054404b801e 0x191c13285b68153 0x841db425f8ca2 0x34018426385ce))) (q (q (w 0x98c06c803308d6 0x1de03b889e8067 0x364019826587fe 0x137406d403384c6) (w 0x11d206cc33d08ae 0x20ca06dc4010826 0x249a0afc15f031a 0xa2c184418d847a)) (q (w 0x222c206414d829a 0xeec2af84b084c7 0x804163816284d3 0x15cc143828902f6) (w 0x115c01a41638a86 0x474097815684f3 0x4be0b681f4823b 0xadc0abc0050719)))) (q (q (q (w 0x19431a42818f46 0xa0e27b821480cb 0x54a126c24d050d 0x75c31a415385be) (w 0x4b409581ae83af 0x7560ea847c835f 0xd2053c0a70071 0x58c23a429b853a)) (q (w 0xf0c1fb41638652 0x8f412e429d864a 0xa7411284f7047b 0x9342c6816284bb) (w 0x4dc06741638a86 0x6a43144137826a 0xec2f1412b8256 0x7861de81e08077))) (q (q (w 0x6520f1c1d303c5 0x6561fb83f50586 0xd2126c01f0c8d 0x2d2087c10f0eb6) (w 0x73c0488141056e 0x204c205414187fe 0xae405a429f88aa 0x3fc0a2813502d6)) (q (w 0x3fc1718134816b 0x7340e8800081ff 0x4342ab88d903fa 0x143c28687410a86) (w 0x94425586f70362 0x2140af40018196 0x43411f85210aae 0x143c28687410a86)))))) (q (q (q (q (q (w 0xe9a042c0cb04a2 0xeec28787591012 0x57e15b8166828b 0x169a0b3c7a30069) (w 0x3961dd80e5106a 0x30c18e82df0091 0x1d1c0d7815a8093 0x191413486388187)) (q (w 0x49a0b5c657009e 0x10a404041b18772 0x73623e847f08ae 0x7320e8c1c701b5) (w 0xa420edc1db01a2 0x13940038131009e 0x4c04a818f03b6 0x3bc13f8911113e))) (q (q (w 0x3740ff404f8dde 0x226409882510776 0x227c00181271126 0x1bbc02784e51222) (w 0x15bc39d8058809f 0x4c416a83bb0f9a 0x244406586cd1126 0x227c1ff80030052)) (q (w 0x2254377804f09ca 0xd540b483108053 0x5a421884c6809f 0x85c118405986aa) (w 0x6260c484ca8197 0x14fa0edc24d0bc5 0xeec2278951030e 0x191c31a86cd0cae)))) (q (q (q (w 0x194413284090c8a 0x82c0c281f8830f 0x1bbc0fcc89f04d6 0x341ff8187020e) (w 0xdc4087410784ea 0x7f601c8408830f 0xc13481270261 0x191407788b5116e)) (q (w 0x53409841ff8dde 0x61a0a2c6ef028a 0x239407a85b7008a 0x1bbc03981ff028a) (w 0xe432280990c7e 0x9d4323863503fa 0x3d644f800d020e 0x15a414a807f10dd))) (q (q (w 0x249c197833304be 0x195c00e83bb01ca 0x1944323864901de 0x18409a401d8c8a) (w 0x544047825f1266 0x74093810b0772 0x19140ff8145000a 0x227c28680310ae6)) (q (w 0x7f407a80f30dde 0x3431f86470bb6 0x7613a8635020e 0x1e6401a81490ec5) (w 0x1022030c3e306fe 0x1fe00683ff00ee 0x94c19883350505 0x9a40df81c306ee))))) (q (q (q (q (w 0x233438284770f82 0x18d40ba85b70f7a 0x23e1dd86130c92 0x113416980cd0f99) (w 0x22dc1a5819d063a 0xb5c0a740cd808a 0x9043e687890116 0x94c3a0875907ba)) (q (w 0x1f0428785110326 0x33425885d708ee 0x195c1dd808f03ca 0x1bbc03b800f0c8a) (w 0x34326864900fe 0x1b3413a863502ea 0x1fe00e80ef07fe 0xc8c04880d102d5))) (q (q (w 0xa340078073039a 0x3431f80310dde 0x225444f807f003a 0x1fe2148278803b) (w 0x59a00ec01d1221 0x23e01a82b702ae 0xe2066c2ab0039 0x12a409840f5801a)) (q (w 0x143c041838f0eb2 0x11425881078dde 0x178c09080a10092 0x33431f801f0c8a) (w 0x244400e80ef0132 0xefc26c40cd81ea 0x4ec098849704aa 0x227c2d282810106)))) (q (q (q (w 0x178c0c1850f0dde 0x334006801f0c8a 0x336488801d01ea 0x29e04c80a70195) (w 0x9d431a81070d31 0x19142f1864107f2 0x264053800d003e 0x334488801d01de)) (q (w 0xefc1338228814f 0x178c071850f04aa 0xc1fe86f70262 0x1394041801f0812) (w 0x3d43778007113e 0x244400e80cd014e 0x29e08d801c800f 0x284065c2810535))) (q (q (w 0x73437740cd8132 0xc2c0818347051a 0x38e44f801d000e 0x227c054c0a902c9) (w 0x3d4003801d01df 0x762003c00b01c6 0x178c09883bf10f2 0x244436684e50106)) (q (w 0x1c377800d1132 0x20e07a80a701d6 0x3e400782550261 0x178c2db86530dde) (w 0x9d431a800d0c72 0x48c0538083000e 0xdb40554007803a 0x72402888fa801f)))))))) (q (q (q (q (q (q (q (w 0x18c1f1401d875a 0x14615182a1128a 0x1e003827700e1 0x9fa031c1a700dd) (w 0x6dc31a406f834e 0x29e0da86348107 0x18d2055c1a70ec1 0xd2431a40e38dfa)) (q (w 0x3e60d9863481d7 0x18d2011c0230c69 0x10a401a410383aa 0x49c02c8002820f) (w 0x4c039808e80b3 0x46e15d87168027 0xcf416f80f908f9 0x116408140f988ae))) (q (q (w 0x14e42a180548207 0x29c153811680ab 0x3640948061057e 0x41c2674061812e) (w 0xc8c08140a78312 0x87c11a820301aa 0x392053c043014e 0x11fa06ac291008a)) (q (w 0x1fe068819100fe 0x9601281530531 0x82c0fc820904dd 0x1be003806e820f) (w 0x113439780b10371 0x2c646c819b0a92 0xe4c1dc844d0f15 0x2c605882490432)))) (q (q (q (w 0x88a08bc1b103c5 0x48610581f9040e 0x1a2027c04f031d 0x532091c09105ba) (w 0x4cc0a88135800a 0x227c01881270812 0x4841ff85f70c8e 0x4ce377800d0c7e)) (q (w 0x16dc08b821f0445 0x18ec377813300ca 0x343238651000e 0x97c07180ca822f) (w 0xeec06e80990aea 0x227c018864501aa 0x9442fb86470c7e 0x18ec31c81170cae))) (q (q (w 0x255a065c00d000e 0x1cec02e810d0116 0x168c0bc801909fa 0x1e8411d84b10b56) (w 0x3941dd8041010a 0x1dc22786450812 0xc2c06583ff0c9e 0x194432486130bb6)) (q (w 0x195c12885f70c8e 0x1c31d8639022e 0xc43224019801a 0x74c19b889f10b6) (w 0x195c00c80650b6e 0x18e43288647022e 0x25c00680070c76 0x17604b85f68033))))) (q (q (q (q (w 0x1ac04c80010cad 0xc414080490c8a 0x194431f86490866 0x164c04184488003) (w 0xa04040800105be 0x18ec37784b5113e 0x193431f8639000e 0x3402e800d0032)) (q (w 0x16dc16980ea8003 0x10413284e50d22 0x2fc0908657089e 0x7c2f183ff0dde) (w 0x18ec31c86510c9e 0x3400c8001000e 0x352000c00d00ba 0x18432280a70142))) (q (q (w 0x18e431d86470026 0xc2c07c80e70cae 0x400385f70dde 0x21a200cc00d0c7e) (w 0x75c09280430206 0x8c00c8347003e 0x3400080070dde 0xc40914019812e)) (q (w 0x10405e84090342 0x8c2db81210cae 0x1c31d80010dde 0xffc327863f0c72) (w 0x3402e8019001a 0x178c169803c8003 0x661a3801f01fa 0x2011c18103e9)))) (q (q (q (w 0x91c089403d80de 0x9c2020c12707d2 0xe1404983e50e42 0x1c09380730082) (w 0x1612020c6ef02d2 0x71c0d484150832 0x17610283f48093 0xccc197872f0b4a)) (q (w 0x11c42c885950b1e 0x7bc04383a680c3 0x8cc029850d0e76 0xbb402e405380ae) (w 0x49a02bc5730b46 0x1c31d405d8c6e 0x7dc1ae4065801a 0x14602882e900ce))) (q (q (w 0x217a035c1850239 0x1ac30a406f8166 0xc4093804100a2 0x1bbc037800d00e6) (w 0x92c03d4041807a 0x195c42d83231072 0xc4322806f0082 0x191c328889f038e)) (q (w 0xf4000800d0c72 0x41c32b404180ca 0x191c328864f046e 0x1c31d86390c92) (w 0xffc3778001001a 0x12c37740418082 0x227c06c801280a3 0x24401740138dde)))))) (q (q (q (q (q (w 0x15940f4812f00d2 0xcc32283bb00aa 0x944327863f00ce 0x92c30a402f8cae) (w 0x14444f806f005e 0x18ec31c86470026 0xf4000800d000e 0x20e2009c6ef0082)) (q (w 0x1bc125807b00be 0xf4005889f0456 0x4ea017c6ef0026 0x71c164889f0502) (w 0x18ec31c86510c9e 0x1bbc000800d000e 0x19c00c4001805e 0x39c32286150cae))) (q (q (w 0x227c018806f0496 0x34003863b0c72 0x4c01e86ef0616 0xe401440018002) (w 0x1c31d85f70027 0x6604b8001001a 0x1bbc42d80b10cad 0x22d401881c70c8a)) (q (w 0x1c31d86390c82 0xa600c8001001a 0x1c3a2402f895e 0x68a01cc0290462) (w 0xe24016403d8002 0x1cbc0bd83970732 0x1d540cd854908a2 0x216c0b182510aae)))) (q (q (q (w 0x199c31286cf046e 0xca405884bb0d66 0x130401c81c7007a 0x640148231005e) (w 0x34323800d0ca2 0x8ac001806c8033 0xe84001c5b7113e 0x1bbc20485e3049e)) (q (w 0x17dc328801f0c82 0x1c31d86390c7e 0x3d40008019001a 0x740014029812e) (w 0x150c38180f50dde 0x19342f1824f11b2 0x18fc328801f0c82 0x34003863b0c72))) (q (q (w 0xe01480010032 0x400680070025 0x3d4054401380ca 0x660018001113e) (w 0x4a00ec441006d 0x4e00685f70032 0x4a00cc29d0479 0x4044354029812e)) (q (w 0x18ec3778013009e 0x43208639000e 0x3407a86450c8e 0x732014c89f0052) (w 0x155c1fb81bb0646 0x7a413e85450aea 0x13c32b80550aa2 0x1bbc0018001113e))))) (q (q (q (q (w 0xef4003863b049e 0x3d432280c50c8e 0x3401485e30c72 0x7843298096805b) (w 0x1914016864f05aa 0x191c01485e301ea 0x18e4003863b0026 0x1e00680010c82)) (q (w 0xc003800101dd 0x174135400181ea 0x3431f80008007 0x2003c2390003) (w 0x5fc000400d84e6 0xa60ac80008027 0x5f2016c0d30001 0x1c0f8402f800e))) (q (q (w 0xe61ef8000806f 0x201ec27b0001 0x65c00040418486 0x15606b800080a3) (w 0x202ec7ef0001 0x22fc000406583f6 0x1b622f800080cf 0x2037c2610001)) (q (w 0x1c03e4001852e 0x195c12d8286800f 0x1ce31d801f0bc6 0x1de1aa88b30859) (w 0x1ee04c82170141 0x33c03b80bb01c1 0x10e203ec355042e 0x4ac30d40818222)))) (q (q (q (w 0xa3c2f14083825a 0x232042c01f00e6 0x640de81c104ba 0x22e2a18573010f) (w 0xae02d82d50055 0x100c20282ef0da9 0x24e08c8438811b 0x227a04bc3c5079d)) (q (w 0x190202cc6ef00b2 0x224a050c5d50442 0x1c4c2a1850d11be 0x6e00d8018814f) (w 0x224c098889508f6 0x15243978543038e 0x20c04680710e26 0x150c2a387030ee2))) (q (q (w 0xe402c88910e26 0x22d406d40839132 0x16c48a88950c9a 0x28401c8899038e) (w 0x174411085f6811b 0x20c448808d0163 0x174c04386568107 0x22a043c6490c8e)) (q (w 0x4c444a847b0d9e 0x15cc0d78087097a 0x144428683dd0a86 0x21e02d876911be) (w 0x6ec0e2807f0b6d 0x15f400d407f8072 0x1fc14480c30a86 0x25404f86130c92))))))) (q (q (q (q (q (q (w 0x1bbc098889508f6 0x224c01c805b010e 0x18ac396401b80e2 0x15f41fa80190172) (w 0x1fc27280c30776 0x89c30986490062 0x4c444a847b0442 0x2c42ee803900b6)) (q (w 0x20c00d80a1012a 0x6644f80591122 0x195c00f87c70bc5 0x11c08480ae8037) (w 0x29c3b488990376 0x24a42a140838072 0x6c272835f0bc6 0x3b403d838f003e))) (q (q (w 0x227c04a80830132 0x224c01c805b0262 0x1c400c889100b2 0x178c1af868c80f7) (w 0x139400f84970862 0x1dc11084cb099e 0x164098889f08f6 0x224403d85dd043e)) (q (w 0x224403d80b10032 0x13e02786ee8033 0x166110809f010d 0x143420d808b11b9) (w 0xaa03bc8df07b2 0xeec16a80770132 0x1924018864d09ca 0x225423d80590c26)))) (q (q (q (w 0x224c01c86cd0262 0x227c4488019009e 0x24c463402b80e2 0x88425e81a511c2) (w 0x178a02cc03901da 0xc400f864508ce 0x16c02c864f0cae 0x13c44888930072)) (q (w 0x227c015801908f6 0x49a00cc03d00e2 0x384085402b81d2 0xc600c86ef026a) (w 0x13e18e815f063d 0x1e0a02cc031113d 0x102c392829f000a 0x104117400588aa))) (q (q (w 0x141a1809100ea 0x6402c889f0096 0x2d41ca8028800b 0x5040198355019e) (w 0x73c00080910296 0x1400c803107fe 0x640a58058800b 0x1eb2002c005095e)) (q (w 0x154223889f06aa 0x64019800505ca 0xd5400088028063 0xc41ff889f0083) (w 0x50c09f82628063 0x4a4051805511d2 0x48a019c03305ca 0xcc1ff81610082))))) (q (q (q (q (w 0xc600280190062 0xce0b680e1025d 0x1714020c371021e 0x8841c888e1008a) (w 0x12e23d8039097a 0x1da42db80450081 0x63202ac03911c2 0x1434315857d05da)) (q (w 0x71c07b872d02b6 0x11402087ba80b3 0x96c0ed40418072 0x89c020872d00b2) (w 0x12c309864900aa 0x71c098847b09ca 0x1c0d540458072 0x8cc38182ef0a46))) (q (q (w 0x6642a184150192 0x16e0e382890a52 0x49401f8185088d 0x7c066838f0e1a) (w 0x249c323822b00be 0x15f42cb805b0172 0x1924326804102b6 0x11ec04e809f0c26)) (q (w 0x11404c848b0262 0x642198031000a 0xe44488899038e 0x4e401b403f80e2) (w 0xb140ae8293043a 0xbbc06385310b02 0x1dc407981ef0f4e 0x150c2a3850d0a6a)))) (q (q (q (w 0x12f4110876f0c4a 0xe40e385db013e 0xe8c06f4037889e 0x109409e87c904ae) (w 0x12417781710822 0x16b43b880f303de 0x150c2a3850d0e06 0x108c02b4045889e)) (q (w 0xeec02c806100a6 0x89412c8647027a 0xa241438073044e 0xe40e385db008a) (w 0x1163248613089e 0x95c19c83c10b41 0x158410a804d01e2 0x5cc17a87790422))) (q (q (w 0x108c2088415084a 0x1243d382ef02ee 0x1cec2d685a50ee2 0x150c2a285470e06) (w 0x27422781c70512 0x104417740598136 0x1c0c1e9858d0876 0x89410880490a4e)) (q (w 0x27404d8059044e 0x184c324864d008a 0x11ec272844f006e 0x6418586cd0262) (w 0x226401f80710072 0x13040028891113e 0x77c00440378062 0x7740ef8868807f)))))) (q (q (q (q (q (w 0x7ac445404580ca 0x6ec000806b0046 0x20b402585410052 0xd2c48481ad097a) (w 0x27c11088e1118e 0xfa000c03908f6 0x41ff806503ba 0x88447088c71212)) (q (w 0x11ec01c84bd013e 0xeec16d81948003 0x18ac32383750b36 0x6c0e0807f04ae) (w 0x130401c8055050a 0x176c324861308da 0x150c28785a50866 0x10407b850d0ae6))) (q (q (w 0x4140f688028037 0x87c0b788eb006a 0x10401c801b061e 0x166200dc03300fe) (w 0x191c003802f0776 0x148c381801f0356 0x30411985430bc6 0x184c0cc82890192)) (q (w 0x1e32480c30b56 0x7c092807901f5 0x1c05c89270c8e 0x30c2be801b013a) (w 0x10cc020804f00fe 0x4c401980910072 0x432484e508f6 0xdc44880050062)))) (q (q (q (w 0x242402240078032 0x8e0c686468037 0x89c315854300e6 0x177c47089010a1a) (w 0xbe0e286490c26 0x5cc2f1801f0045 0x192430980c90182 0x80411382108047)) (q (w 0x8c22081990e3a 0x15f4017809d0136 0x231c3dd8155038a 0x193c03482f30036) (w 0x184c324800707fe 0x4c423d84e50002 0xdc01880050072 0x1c400c80331122))) (q (q (w 0x3401e86ef113e 0x1bc22e83928003 0x4021828b0226 0x3c0338136800b) (w 0x1e000820d06aa 0x77c06880a510d1 0x1e003889e8033 0x224a002c0050159)) (q (w 0xe4342802383e6 0x22d40e8402f9132 0x18ec32088b70c9a 0xe444c8895005e) (w 0x204383402f80e2 0xeec0e38591076a 0x4c425e84e50cfa 0xc600088990072))))) (q (q (q (q (w 0xed419b825b0075 0x18ec1dd81c70b22 0x2254018813109ca 0x22640028039000e) (w 0x107c152813b092e 0x1b41318235099e 0x8ac04782df0086 0xbe44f8001005e)) (q (w 0xc639482130ed1 0x1bba017c02f0ddd 0x77c4634033800a 0x12f40e28009006b) (w 0x10c1be8039045a 0xcac00b40378002 0x184c3248019118e 0x224c04a8043006e))) (q (q (w 0x227c44a84e50262 0xcc00080391122 0x4ba00cc007005e 0x46c04782e90052) (w 0x4c22c88eb0892 0x10c13680138002 0x400c889f06fa 0x663778071005e)) (q (w 0x8e01c80231131 0xc1c08f84dd00c5 0x51c047804f0e1a 0xe4115802300be) (w 0x4c44540238002 0xdf405487db004a 0x10c0118115008e 0x1c44f8001000a)))) (q (q (q (w 0x72009c8910032 0x7c2f180c104b6 0x224400986450cae 0x401c8007000a) (w 0x2002c6ef0032 0x47c0004007841e 0x1600280708027 0x6604c8217113d)) (q (w 0x761ff802104d5 0x3fc02e82ff07e1 0xd5400780cf0052 0x227c0b08001041a) (w 0x224a007c01d07fe 0xacc169808f07b2 0xd540f3819f0f7e 0x227c1ff81610072))) (q (q (w 0x14007802d0032 0x660888000801f 0x1440018135031d 0x17ba00ec20b04d6) (w 0x4c425e80970032 0x71c3668895002a 0x7444880391132 0x56002800f07fe)) (q (w 0x4603280110225 0x10e406084410069 0x231a00cc0390bde 0x444980890222) (w 0x86c018401f89ca 0x6ec463804d0043 0x7c04881eb03be 0x4c425e80090032))))))))) (q (q (q (q (w 0x2244366889509ca 0xe4000837d03ba 0xffc00a801100ca 0x2644f800f000a) (w 0x4f4381805311f5 0x964211842500ae 0x113c06f806104ae 0x740e386570776)) (q (w 0x184c26085db0ca2 0x193401c86450c92 0xc0a5818e8023 0x178a001c20b00a2) (w 0x22dc320801f1216 0x107200ac6450072 0x95c0638435029e 0xddc26c83a7074a))) (q (q (w 0x249c122820506f2 0x15fc2d58335083e 0x9c159856f0afa 0x2ac0aa801708f2) (w 0x16dc17984650c2a 0x6c04780910e1a 0x774434818b002a 0x227c25f800706fa)) (q (w 0x4400186570776 0x19141ff864d00ca 0x192431d86470c9e 0xe400780090c26) (w 0x13040028001016e 0x637780710bb6 0xac09383cb0039 0x400283ff0dde)))) (q (q (w 0x1e00980008007 0x5840e5808f00f9 0x141ff8001113e 0x7140108084800b) (w 0x1446384e5009a 0xc00080071122 0xf403886ef0072 0xb001a)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h59 h80 h91 h95 h108 h115 h125
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574720 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u18 Z1299 18),(R Z2538 u115 115),Z3970⟩,⟨(R u1 Z408 1),Z1606,(R Z2911 u128 128),Z4075⟩,⟨(R u80 Z805 80),(R u98 Z1937 98),Z3385,(R u80 Z805 80)⟩,⟨Z1064,(R u98 Z2151 98),Z3799,Z1064⟩⟩,⟨⟨(R u65 Z129 65),Z1400,Z2652,Z3998⟩,⟨Z519,(R u98 Z1730 98),Z2997,Z4107⟩,⟨(R u80 Z822 80),(R (R Z2010 u111 111) u119 119),Z3521,(R u80 Z822 80)⟩,⟨(R u82 Z1120 82),Z2247,Z3868,(R u82 Z1120 82)⟩⟩,⟨⟨Z277,(R (R Z1473 u31 31) u61 61),Z2733,(R Z4038 u91 91)⟩,⟨Z622,Z1799,Z3071,Z4132⟩,⟨(R u82 Z902 82),Z2042,Z3613,(R u82 Z902 82)⟩,⟨Z1187,Z2341,Z3909,Z1187⟩⟩,⟨⟨Z333,Z1533,Z2793,Z4055⟩,⟨Z679,Z1882,Z3223,(R Z4155 u115 115)⟩,⟨(R u18 Z984 18),Z2088,Z3696,(R u18 Z984 18)⟩,⟨Z1226,Z2371,Z3940,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u82 Z1319 82),(R u98 (R u82 Z2577 82) 98),(R Z3975 u115 115)⟩,⟨(R u1 Z424 1),(R (R (R Z1631 u16 16) u31 31) u64 64),Z2948,Z4079⟩,⟨(R u80 Z810 80),(R u98 Z1949 98),Z3456,(R u80 Z810 80)⟩,⟨Z1075,(R u59 Z2178 59),Z3806,Z1075⟩⟩,⟨⟨(R u1 Z195 1),Z1413,Z2690,Z4009⟩,⟨Z536,(R u98 Z1737 98),Z3016,Z4112⟩,⟨(R u80 Z827 80),Z2019,Z3540,(R u80 Z827 80)⟩,⟨(R (R Z1151 u31 31) u55 55),(R (R Z2300 u47 47) u61 61),Z3878,(R (R Z1151 u31 31) u55 55)⟩⟩,⟨⟨Z305,Z1500,(R (R Z2750 u119 119) u125 125),(R Z4042 u91 91)⟩,⟨Z633,(R u98 Z1826 98),(R (R Z3119 u123 123) u128 128),Z4137⟩,⟨(R u82 Z910 82),Z2046,Z3618,(R u82 Z910 82)⟩,⟨Z1192,Z2357,Z3914,Z1192⟩⟩,⟨⟨Z342,Z1541,Z2804,Z4060⟩,⟨(R u80 Z701 80),Z1894,(R (R Z3227 u125 125) u128 128),Z4167⟩,⟨(R u82 Z1007 82),Z2100,Z3735,(R u82 Z1007 82)⟩,⟨Z1235,Z2377,Z3949,Z1235⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u59 Z1345 59),(R u59 Z2596 59),Z3980⟩,⟨(R u65 Z447 65),(R u80 Z1649 80),(R (R Z2961 u123 123) u125 125),Z4090⟩,⟨(R u80 Z814 80),(R (R Z1983 u47 47) u55 55),Z3464,(R u80 Z814 80)⟩,⟨(R u18 Z1083 18),(R (R Z2220 u108 108) u123 123),Z3829,(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z227 65),Z1438,(R Z2697 u115 115),Z4019⟩,⟨Z551,(R u98 (R Z1745 u66 66) 98),(R u63 (R u59 Z3024 59) 63),Z4122⟩,⟨(R u82 (R u65 Z859 65) 82),Z2026,Z3560,(R u82 (R u65 Z859 65) 82)⟩,⟨(R u95 Z1157 95),(R (R Z2323 u111 111) u125 125),Z3896,(R u95 Z1157 95)⟩⟩,⟨⟨Z310,Z1504,Z2767,(R Z4046 u91 91)⟩,⟨Z653,(R u98 Z1841 98),(R (R Z3123 u108 108) u128 128),(R Z4142 u115 115)⟩,⟨Z934,Z2053,Z3633,Z934⟩,⟨Z1200,Z2362,Z3919,Z1200⟩⟩,⟨⟨Z350,Z1547,(R (R Z2881 u55 55) u64 64),Z4066⟩,⟨Z735,Z1903,Z3321,Z735⟩,⟨Z1027,Z2109,Z3756,Z1027⟩,⟨Z1260,Z2381,Z3956,Z1260⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u59 Z1357 59),(R u59 Z2609 59),Z3986⟩,⟨Z512,(R u98 (R u65 Z1692 65) 98),Z2989,Z4102⟩,⟨(R u80 Z818 80),(R (R Z2005 u111 111) u119 119),Z3489,(R u80 Z818 80)⟩,⟨(R u82 Z1107 82),Z2228,Z3848,(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1447,(R (R Z2721 u55 55) u61 61),(R Z4034 u91 91)⟩,⟨Z575,Z1779,(R u63 (R u59 Z3031 59) 63),(R Z4127 u115 115)⟩,⟨(R u18 Z891 18),Z2033,Z3589,(R u18 Z891 18)⟩,⟨(R Z1178 u119 119),Z2329,Z3902,(R Z1178 u119 119)⟩⟩,⟨⟨Z318,Z1515,Z2783,Z4050⟩,⟨Z664,Z1874,(R (R Z3200 u61 61) u64 64),Z4150⟩,⟨(R (R Z967 u91 91) u115 115),Z2057,Z3680,(R (R Z967 u91 91) u115 115)⟩,⟨Z1217,Z2367,Z3930,Z1217⟩⟩,⟨⟨(R u80 Z387 80),(R u127 (R u95 Z1594 95) 127),(R (R Z2906 u119 119) u128 128),Z4070⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1918 34),Z3335,(R (R Z750 u31 31) u47 47)⟩,⟨Z1043,(R u34 Z2131 34),Z3762,Z1043⟩,⟨(R Z1282 u91 91),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3965,(R Z1282 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u18 Z1303 18),(R u34 (R u18 Z2557 18) 34),Z3971⟩,⟨(R u1 Z417 1),(R (R Z1628 u31 31) u64 64),Z2912,Z4076⟩,⟨(R u80 Z806 80),(R u98 Z1942 98),Z3399,(R u80 Z806 80)⟩,⟨Z1069,(R u98 Z2160 98),Z3800,Z1069⟩⟩,⟨⟨(R u65 Z130 65),Z1401,Z2653,Z4000⟩,⟨Z522,(R u98 Z1731 98),Z2998,(R Z4108 u115 115)⟩,⟨(R u80 Z823 80),Z2011,Z3524,(R u80 Z823 80)⟩,⟨(R u82 Z1121 82),Z2285,Z3873,(R u82 Z1121 82)⟩⟩,⟨⟨(R Z295 u66 66),(R u95 Z1474 95),Z2736,(R Z4039 u91 91)⟩,⟨Z625,(R u34 Z1810 34),(R u59 Z3073 59),Z4134⟩,⟨(R u82 Z903 82),Z2043,Z3614,(R u82 Z903 82)⟩,⟨Z1188,Z2343,Z3911,Z1188⟩⟩,⟨⟨Z335,Z1535,Z2794,Z4056⟩,⟨(R Z692 u16 16),Z1887,(R (R Z3224 u125 125) u128 128),(R Z4156 u115 115)⟩,⟨(R u18 Z985 18),Z2091,Z3697,(R u18 Z985 18)⟩,⟨Z1227,Z2374,(R Z3944 u91 91),Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u82 Z1323 82),(R u98 (R u82 Z2583 82) 98),Z3976⟩,⟨(R u1 Z426 1),(R u95 (R u80 Z1638 80) 95),Z2958,Z4080⟩,⟨(R u80 Z811 80),Z1958,Z3458,(R u80 Z811 80)⟩,⟨Z1076,Z2211,Z3816,Z1076⟩⟩,⟨⟨(R u1 Z205 1),Z1418,Z2691,Z4012⟩,⟨Z542,(R u98 Z1739 98),Z3017,Z4113⟩,⟨(R u18 (R u1 Z833 1) 18),Z2020,Z3542,(R u18 (R u1 Z833 1) 18)⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2302 u47 47) u61 61),Z3879,(R (R Z1153 u31 31) u55 55)⟩⟩,⟨⟨Z307,Z1501,(R (R Z2752 u119 119) u125 125),(R Z4043 u91 91)⟩,⟨Z634,(R u98 Z1828 98),(R (R (R Z3120 u108 108) u123 123) u128 128),Z4138⟩,⟨(R u82 Z912 82),Z2047,Z3619,(R u82 Z912 82)⟩,⟨Z1196,Z2358,Z3916,Z1196⟩⟩,⟨⟨Z345,Z1542,Z2805,Z4061⟩,⟨(R u80 Z712 80),Z1898,Z3317,(R u80 Z712 80)⟩,⟨(R u82 Z1009 82),Z2102,Z3738,(R u82 Z1009 82)⟩,⟨Z1236,Z2378,Z3951,Z1236⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u59 Z1350 59),(R u59 Z2602 59),(R Z3983 u91 91)⟩,⟨(R u65 Z449 65),(R u34 (R u1 Z1666 1) 34),(R Z2962 u123 123),(R Z4091 u115 115)⟩,⟨(R u80 Z815 80),(R (R Z1984 u47 47) u55 55),Z3465,(R u80 Z815 80)⟩,⟨(R u18 Z1087 18),(R (R (R Z2221 u108 108) u111 111) u123 123),Z3830,(R u18 Z1087 18)⟩⟩,⟨⟨(R u65 Z231 65),Z1439,Z2700,Z4025⟩,⟨Z556,Z1746,(R u63 (R u59 Z3025 59) 63),Z4123⟩,⟨(R u82 (R u65 Z862 65) 82),Z2028,Z3561,(R u82 (R u65 Z862 65) 82)⟩,⟨Z1158,(R (R Z2325 u111 111) u125 125),Z3897,Z1158⟩⟩,⟨⟨Z314,Z1507,Z2776,(R Z4047 u91 91)⟩,⟨Z654,Z1852,Z3177,Z4144⟩,⟨Z935,Z2054,Z3639,Z935⟩,⟨Z1202,Z2363,(R Z3923 u91 91),Z1202⟩⟩,⟨⟨Z356,(R u127 (R u95 Z1583 95) 127),(R (R Z2883 u55 55) u64 64),Z4067⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),Z1905,Z3325,(R (R (R Z747 u16 16) u31 31) u47 47)⟩,⟨Z1032,Z2112,Z3758,Z1032⟩,⟨Z1268,(R (R Z2456 u47 47) u64 64),Z3960,Z1268⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u59 Z1361 59),(R u59 Z2614 59),Z3987⟩,⟨Z513,(R u98 (R u65 Z1694 65) 98),Z2992,Z4104⟩,⟨(R u80 Z819 80),(R Z2006 u111 111),Z3491,(R u80 Z819 80)⟩,⟨(R u82 Z1109 82),Z2236,Z3849,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1469 u31 31) u61 61),(R (R Z2722 u55 55) u61 61),(R Z4035 u91 91)⟩,⟨(R u80 Z597 80),Z1790,(R u63 (R u59 Z3035 59) 63),Z4128⟩,⟨(R u18 Z894 18),Z2039,Z3591,(R u18 Z894 18)⟩,⟨Z1182,Z2332,Z3903,Z1182⟩⟩,⟨⟨Z320,Z1516,Z2787,Z4051⟩,⟨Z665,Z1877,(R (R Z3201 u61 61) u64 64),Z4152⟩,⟨(R u18 Z972 18),Z2059,Z3682,(R u18 Z972 18)⟩,⟨Z1218,Z2368,(R Z3934 u115 115),Z1218⟩⟩,⟨⟨(R u80 Z394 80),(R u127 (R u95 Z1595 95) 127),(R (R Z2907 u119 119) u128 128),Z4072⟩,⟨(R u95 (R u80 Z756 80) 95),(R u34 Z1922 34),Z3337,(R u95 (R u80 Z756 80) 95)⟩,⟨Z1046,(R u34 Z2134 34),Z3763,Z1046⟩,⟨Z1288,(R u80 Z2476 80),Z3966,Z1288⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z1306 18),(R u34 (R u18 Z2560 18) 34),Z3972⟩,⟨(R u1 Z420 1),(R (R (R Z1629 u16 16) u31 31) u64 64),(R u59 Z2916 59),Z4077⟩,⟨(R u80 Z807 80),(R u98 Z1943 98),Z3424,(R u80 Z807 80)⟩,⟨Z1070,Z2170,Z3801,Z1070⟩⟩,⟨⟨Z139,Z1406,Z2654,(R Z4005 u115 115)⟩,⟨Z525,(R u98 Z1735 98),Z3003,Z4109⟩,⟨(R u80 Z824 80),Z2013,Z3536,(R u80 Z824 80)⟩,⟨Z1126,(R (R Z2297 u47 47) u61 61),Z3874,Z1126⟩⟩,⟨⟨Z300,(R u95 Z1485 95),(R (R Z2747 u119 119) u125 125),(R Z4040 u91 91)⟩,⟨Z628,(R u34 Z1811 34),Z3112,(R Z4135 u115 115)⟩,⟨(R u82 Z906 82),Z2044,Z3615,(R u82 Z906 82)⟩,⟨Z1190,Z2345,(R Z3912 u115 115),Z1190⟩⟩,⟨⟨Z336,Z1536,Z2795,Z4058⟩,⟨(R Z694 u16 16),Z1892,(R (R Z3225 u125 125) u128 128),(R Z4157 u115 115)⟩,⟨(R u82 Z998 82),Z2093,Z3726,(R u82 Z998 82)⟩,⟨Z1228,Z2375,Z3945,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u82 Z1325 82),(R u98 (R u82 Z2586 82) 98),Z3977⟩,⟨(R u65 Z443 65),(R u95 (R u80 Z1640 80) 95),(R (R Z2959 u123 123) u125 125),Z4084⟩,⟨(R u80 Z812 80),(R (R Z1979 u47 47) u55 55),Z3460,(R u80 Z812 80)⟩,⟨(R u18 Z1077 18),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3826,(R u18 Z1077 18)⟩⟩,⟨⟨(R u1 Z207 1),Z1433,Z2693,Z4016⟩,⟨Z545,(R u98 Z1740 98),(R u63 (R u59 Z3019 59) 63),(R Z4118 u115 115)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2021,Z3543,(R u18 (R u1 Z836 1) 18)⟩,⟨(R (R Z1154 u31 31) u55 55),Z2307,Z3881,(R (R Z1154 u31 31) u55 55)⟩⟩,⟨⟨Z308,Z1502,Z2753,(R (R Z4044 u91 91) u115 115)⟩,⟨Z639,(R u98 Z1829 98),(R (R Z3121 u108 108) u123 123),Z4139⟩,⟨(R u82 (R Z916 u66 66) 82),Z2051,Z3620,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1197,Z2359,Z3917,Z1197⟩⟩,⟨⟨Z346,Z1545,Z2859,Z4063⟩,⟨(R u80 Z713 80),Z1900,Z3318,(R u80 Z713 80)⟩,⟨(R u82 Z1011 82),Z2103,Z3739,(R u82 Z1011 82)⟩,⟨Z1247,Z2379,Z3952,Z1247⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u59 Z1351 59),(R u59 Z2603 59),(R Z3984 u91 91)⟩,⟨(R u65 Z452 65),(R u34 (R u1 Z1668 1) 34),(R (R Z2964 u123 123) u125 125),(R Z4092 u115 115)⟩,⟨(R u80 Z816 80),Z1985,Z3467,(R u80 Z816 80)⟩,⟨(R u18 Z1094 18),(R (R Z2222 u111 111) u123 123),Z3831,(R u18 Z1094 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1440,Z2706,(R Z4028 u115 115)⟩,⟨(R Z559 u91 91),Z1763,(R u63 (R u59 Z3029 59) 63),Z4124⟩,⟨(R u82 (R u65 Z864 65) 82),Z2029,Z3572,(R u82 (R u65 Z864 65) 82)⟩,⟨(R u95 Z1163 95),(R (R Z2326 u111 111) u125 125),Z3900,(R u95 Z1163 95)⟩⟩,⟨⟨Z315,Z1510,Z2781,(R Z4048 u91 91)⟩,⟨Z659,Z1866,(R (R Z3198 u61 61) u64 64),Z4145⟩,⟨Z936,Z2055,Z3641,Z936⟩,⟨Z1212,Z2364,Z3928,Z1212⟩⟩,⟨⟨(R Z377 u16 16),(R u127 (R u95 Z1588 95) 127),(R (R Z2884 u55 55) u64 64),Z4068⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u34 Z1906 34),Z3327,(R (R (R Z748 u16 16) u31 31) u47 47)⟩,⟨Z1038,Z2117,Z3759,Z1038⟩,⟨Z1271,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3962,Z1271⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z1362 u31 31),(R Z2617 u55 55),Z3988⟩,⟨Z517,(R u98 (R u65 Z1695 65) 98),Z2994,Z4105⟩,⟨(R u80 Z820 80),(R (R Z2008 u111 111) u119 119),Z3495,(R u80 Z820 80)⟩,⟨(R u82 Z1113 82),Z2241,Z3854,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1470 u31 31) u61 61),(R (R Z2724 u55 55) u61 61),(R Z4036 u91 91)⟩,⟨Z618,(R Z1795 u115 115),(R u63 (R u59 Z3036 59) 63),Z4129⟩,⟨(R u18 (R Z900 u2 2) 18),Z2040,Z3595,(R u18 (R Z900 u2 2) 18)⟩,⟨Z1184,Z2333,Z3906,Z1184⟩⟩,⟨⟨Z323,Z1528,Z2788,Z4052⟩,⟨Z666,Z1880,Z3221,(R Z4153 u115 115)⟩,⟨(R u18 Z974 18),Z2063,Z3684,(R u18 Z974 18)⟩,⟨Z1223,Z2369,Z3938,Z1223⟩⟩,⟨⟨Z402,(R u127 (R u95 Z1599 95) 127),(R (R Z2909 u119 119) u128 128),(R Z4073 u115 115)⟩,⟨(R u95 Z767 95),(R u98 Z1932 98),Z3339,(R u95 Z767 95)⟩,⟨Z1048,(R u34 Z2137 34),Z3764,Z1048⟩,⟨(R u18 Z1290 18),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3968,(R u18 Z1290 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1316 82),(R u34 (R u18 Z2561 18) 34),Z3974⟩,⟨(R u1 Z421 1),(R (R (R Z1630 u16 16) u31 31) u64 64),Z2946,Z4078⟩,⟨(R u80 Z809 80),(R u98 Z1948 98),Z3445,(R u80 Z809 80)⟩,⟨Z1074,(R u59 Z2173 59),Z3803,Z1074⟩⟩,⟨⟨Z194,Z1411,Z2671,(R Z4006 u115 115)⟩,⟨Z531,(R u98 Z1736 98),Z3004,Z4110⟩,⟨(R u80 Z826 80),Z2016,Z3538,(R u80 Z826 80)⟩,⟨Z1129,(R (R Z2299 u47 47) u61 61),Z3875,Z1129⟩⟩,⟨⟨Z302,(R Z1498 u125 125),(R (R Z2748 u119 119) u125 125),(R Z4041 u91 91)⟩,⟨Z631,(R u34 Z1813 34),(R (R (R Z3118 u108 108) u123 123) u128 128),Z4136⟩,⟨(R u82 Z907 82),Z2045,Z3617,(R u82 Z907 82)⟩,⟨Z1191,Z2356,Z3913,Z1191⟩⟩,⟨⟨Z341,Z1539,Z2802,(R Z4059 u115 115)⟩,⟨(R Z695 u16 16),Z1893,(R (R Z3226 u125 125) u128 128),Z4161⟩,⟨(R u82 Z1000 82),Z2096,Z3733,(R u82 Z1000 82)⟩,⟨Z1229,Z2376,Z3946,Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u82 Z1329 82),(R u98 (R u82 Z2587 82) 98),Z3979⟩,⟨(R u65 Z446 65),(R u80 Z1644 80),(R (R Z2960 u123 123) u125 125),Z4086⟩,⟨(R u80 Z813 80),(R (R Z1982 u47 47) u55 55),Z3462,(R u80 Z813 80)⟩,⟨(R u18 Z1081 18),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3827,(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z211 1),Z1436,(R Z2696 u115 115),(R Z4017 u91 91)⟩,⟨Z547,(R u98 Z1742 98),(R u63 (R u59 Z3023 59) 63),Z4120⟩,⟨(R u18 (R u1 Z838 1) 18),Z2025,Z3553,(R u18 (R u1 Z838 1) 18)⟩,⟨(R (R Z1155 u31 31) u55 55),Z2311,Z3895,(R (R Z1155 u31 31) u55 55)⟩⟩,⟨⟨Z309,Z1503,Z2755,(R Z4045 u91 91)⟩,⟨Z651,(R u98 Z1837 98),(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4141 u115 115)⟩,⟨Z924,Z2052,Z3632,Z924⟩,⟨Z1199,Z2361,Z3918,Z1199⟩⟩,⟨⟨Z347,Z1546,(R (R Z2880 u55 55) u64 64),Z4064⟩,⟨Z724,Z1901,Z3319,Z724⟩,⟨Z1023,Z2106,Z3741,Z1023⟩,⟨Z1259,Z2380,(R Z3955 u115 115),Z1259⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u59 Z1356 59),(R u59 Z2608 59),Z3985⟩,⟨Z460,(R u98 (R u65 Z1689 65) 98),Z2965,Z4098⟩,⟨(R u80 Z817 80),Z1988,Z3488,(R u80 Z817 80)⟩,⟨(R u82 Z1103 82),Z2224,Z3832,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1441 u91 91),Z2710,Z4030⟩,⟨Z565,Z1777,(R u63 (R u59 Z3030 59) 63),Z4126⟩,⟨(R u82 (R u65 Z866 65) 82),Z2031,Z3582,(R u82 (R u65 Z866 65) 82)⟩,⟨(R u95 Z1169 95),(R (R Z2328 u111 111) u125 125),(R Z3901 u91 91),(R u95 Z1169 95)⟩⟩,⟨⟨Z317,Z1513,Z2782,(R Z4049 u91 91)⟩,⟨Z663,Z1872,(R (R Z3199 u61 61) u64 64),Z4148⟩,⟨(R (R Z965 u91 91) u115 115),Z2056,Z3661,(R (R Z965 u91 91) u115 115)⟩,⟨Z1215,Z2365,Z3929,Z1215⟩⟩,⟨⟨(R Z378 u16 16),(R u127 (R u95 Z1589 95) 127),Z2897,Z4069⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u34 Z1917 34),Z3328,(R (R (R Z749 u16 16) u31 31) u47 47)⟩,⟨Z1039,(R u34 Z2119 34),Z3761,Z1039⟩,⟨Z1280,(R (R (R Z2459 u16 16) u47 47) u64 64),(R Z3964 u91 91),Z1280⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1394,Z2647,Z3992⟩,⟨Z518,(R u34 (R Z1729 u2 2) 34),Z2995,Z4106⟩,⟨(R u80 Z821 80),(R (R Z2009 u111 111) u119 119),Z3496,(R u80 Z821 80)⟩,⟨(R u82 Z1115 82),Z2242,Z3866,(R u82 Z1115 82)⟩⟩,⟨⟨Z244,(R (R Z1471 u31 31) u61 61),Z2732,(R Z4037 u91 91)⟩,⟨Z621,(R Z1796 u115 115),(R u63 (R u59 Z3037 59) 63),Z4131⟩,⟨(R u82 Z901 82),Z2041,Z3596,(R u82 Z901 82)⟩,⟨Z1185,Z2339,Z3908,Z1185⟩⟩,⟨⟨Z330,Z1529,Z2789,Z4053⟩,⟨Z671,Z1881,Z3222,(R Z4154 u115 115)⟩,⟨(R u18 Z981 18),Z2064,Z3686,(R u18 Z981 18)⟩,⟨Z1224,Z2370,Z3939,Z1224⟩⟩,⟨⟨Z406,(R u95 (R Z1600 u91 91) 95),(R (R Z2910 u119 119) u128 128),Z4074⟩,⟨(R u80 Z804 80),(R u98 Z1936 98),Z3341,(R u80 Z804 80)⟩,⟨Z1058,(R u98 Z2148 98),Z3792,Z1058⟩,⟨(R u18 Z1297 18),(R Z2537 u115 115),Z3969,(R u18 Z1297 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
