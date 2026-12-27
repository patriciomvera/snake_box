import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s2568061 : Store4 := (node (node (node (node (node (lf 155659) (lf 129205167022219) (lf 1558296054712647754) (lf 3342709)) (node (lf 113810124955787) (lf 12416622741) (lf 13208337187768711561254) (lf 1335350)) (node (lf 828750302635278472) (lf 1745101) (lf 139104933028083) (lf 136353267253326)) (node (lf 53330676293661) (lf 53331750412361) (lf 3178789) (lf 53330676293661))) (node (node (lf 13355901063) (lf 1360113478899417126) (lf 68725987057693) (lf 102264245534736)) (node (lf 7674638247921714299016) (lf 35737953443865) (lf 1630362445917274154) (lf 11677777966)) (node (lf 120407060603019) (lf 14027399367) (lf 843831) (lf 128657893703776)) (node (lf 319523) (lf 123709085573265) (lf 3211577) (lf 319523))) (node (node (lf 13624270987) (lf 62125695688721) (lf 139103053652125) (lf 113259898847256)) (node (lf 15944596496403) (lf 846779546229620890) (lf 139104127639757) (lf 16912449590)) (node (lf 121506572181645) (lf 129207314768011) (lf 1711436585663037500) (lf 16912449638)) (node (lf 1876141) (lf 133604958691475) (lf 3162443) (lf 1876141))) (node (node (lf 25840603766799) (lf 92487031301390908245950482) (lf 15101198496) (lf 128653330300956)) (node (lf 87421443301511) (lf 139100905906333) (lf 132506990739664) (lf 835648)) (node (lf 10671546511) (lf 15906611405) (lf 3350935) (lf 10671546511)) (node (lf 12416589993) (lf 16443416725) (lf 3514795) (lf 12416589993)))) (node (node (node (lf 1335431) (lf 3288703019) (lf 121510733439179) (lf 3375485)) (node (lf 113811198828687) (lf 3825655859) (lf 62129454243881) (lf 1335360)) (node (lf 50029859676187) (lf 1630279) (lf 139104933028053) (lf 131955757547606)) (node (lf 53330676293649) (lf 62128917192781) (lf 3326245) (lf 53330676293649))) (node (node (lf 92919001391241) (lf 11879702699) (lf 123709890977949) (lf 123154966773776)) (node (lf 1204243) (lf 136901614182553) (lf 130307900137643) (lf 548918)) (node (lf 120409073868939) (lf 15638012041) (lf 8121131097) (lf 138553498501216)) (node (lf 1400995) (lf 132505178579089) (lf 3522875) (lf 1400995))) (node (node (lf 7453250302387237781643) (lf 62126769446953) (lf 9298167940976811278492) (lf 10201382936)) (node (lf 954862087250813074) (lf 35738222026781) (lf 139104396091565) (lf 119859250413626)) (node (lf 8117414157133615939724) (lf 1679437) (lf 139104664395965) (lf 8117414157133615939724)) (node (lf 30239724199943) (lf 133605361344659) (lf 3490127) (lf 30239724199943))) (node (node (lf 43432789794827) (lf 133603213598867) (lf 860261) (lf 10603724830)) (node (lf 118208171532423) (lf 1532063) (lf 1990771) (lf 16643981376)) (node (lf 18144022470673) (lf 1504246261309063182) (lf 3383707) (lf 18144022470673)) (node (lf 15637881001) (lf 14430126278) (lf 3342697) (lf 15637881001)))) (node (node (node (lf 89070240874630) (lf 11879686315) (lf 120960977551514) (lf 3539325)) (node (lf 82209907429036952849072136) (lf 3691405335) (lf 136904835670185) (lf 1335398)) (node (lf 50029859659787) (lf 118210990497927) (lf 991347) (lf 15369715802)) (node (lf 88521357598865) (lf 101553310987325458780586000) (lf 3408175) (lf 88521357598865))) (node (node (lf 1006739467) (lf 792729753094504590) (lf 121510733389981) (lf 131951059927056)) (node (lf 5570224147) (lf 1414163272303001642) (lf 129207784521898) (lf 15033172022)) (node (lf 85835946946058649289785356) (lf 99740291233316286277107722) (lf 16712106216) (lf 16107044965)) (node (lf 434221) (lf 132506252353681) (lf 3473729) (lf 434221))) (node (node (lf 112710479093899) (lf 132503030849681) (lf 1585320401323098192) (lf 102265050841116)) (node (lf 30238650343447) (lf 68723839311917) (lf 9298240007367613317292) (lf 128655343566906)) (node (lf 10551681742394114621454) (lf 7315628109) (lf 139104597278908) (lf 10551681742394114621454)) (node (lf 92370185240710) (lf 7852466261) (lf 3391835) (lf 92370185240710))) (node (node (lf 81605370723237347941498886) (lf 7852171315) (lf 1908965) (lf 123155906297886)) (node (lf 48932092846103) (lf 1441187618913452064) (lf 133605898215603) (lf 15704342595)) (node (lf 35736342749209) (lf 114912858300559) (lf 3244315) (lf 35736342749209)) (node (lf 58827831877675) (lf 53332287348821) (lf 3309933) (lf 58827831877675)))) (node (node (node (lf 9597689991) (lf 15906250925) (lf 53332555816989) (lf 86871082516496)) (node (lf 114908697059465) (lf 35737953558553) (lf 59930565173323) (lf 16912769148)) (node (lf 87421711769739) (lf 1646665) (lf 942183) (lf 136354072559706)) (node (lf 123705863938201) (lf 123709085573321) (lf 3162419) (lf 123705863938201))) (node (node (lf 9597722763) (lf 35737416622121) (lf 139103322218701) (lf 86871619387416)) (node (lf 12013723795) (lf 12685107379) (lf 110016382146554406048989228) (lf 15704342582)) (node (lf 86322065875085) (lf 120410282221707) (lf 16712007864) (lf 15704342630)) (node (lf 1482915) (lf 1728595) (lf 3178821) (lf 1482915))) (node (node (lf 1171471) (lf 1080961229026328744) (lf 123709890896033) (lf 119857237147676)) (node (lf 47832447049751) (lf 103916399599773) (lf 1657386792527724592) (lf 14362001472)) (node (lf 1288046537603203086) (lf 13758980237) (lf 3195139) (lf 1288046537603203086)) (node (lf 3825541129) (lf 16443416787) (lf 3318163) (lf 3825541129))) (node (node (lf 113809185431687) (lf 12416622771) (lf 7047274567) (lf 131951999451166)) (node (lf 101715631349911) (lf 11953940565911115726914) (lf 1099011914909499570) (lf 15369617486)) (node (lf 53330676293663) (lf 114363102445710) (lf 3408159) (lf 53330676293663)) (node (lf 90068884478223274941366282) (lf 53332287234073) (lf 3482023) (lf 90068884478223274941366282))))) (node (node (node (node (lf 9518817198302440800262) (lf 6862972516324592599178) (lf 1558296054712647706) (lf 3252619)) (node (lf 113811198697611) (lf 16443187381) (lf 1908841) (lf 12482723875)) (node (lf 828750302635262088) (lf 1876173) (lf 136905641320661) (lf 138552290541646)) (node (lf 35736342700049) (lf 62128917192783) (lf 3195173) (lf 35736342700049))) (node (node (lf 13356032135) (lf 1360113478899417102) (lf 123709890978005) (lf 9664200720)) (node (lf 7674638256168252850316) (lf 66524816023577) (lf 1630361895557480490) (lf 131953073193006)) (node (lf 120409073885339) (lf 15638012103) (lf 712759) (lf 131956428636256)) (node (lf 352291) (lf 132505178595473) (lf 3359035) (lf 352291))) (node (node (lf 11476885643) (lf 35737416605713) (lf 9298167940976811344076) (lf 117657945423896)) (node (lf 86321931657363) (lf 1548349) (lf 139104127639725) (lf 12482773050)) (node (lf 6936696433977169445004) (lf 981897982156300426) (lf 1711436585662906428) (lf 138554169589866)) (node (lf 1876149) (lf 133605361377491) (lf 3359055) (lf 1876149))) (node (node (lf 43432789811215) (lf 92487031319405306755432466) (lf 123709823778976) (lf 138548935098396)) (node (lf 118208171548823) (lf 851282596235411612) (lf 132506990739632) (lf 15704342592)) (node (lf 720663361889681550) (lf 14832738445) (lf 3482023) (lf 720663361889681550)) (node (lf 11879653513) (lf 1761367) (lf 3539297) (lf 11879653513)))) (node (node (node (lf 1204363) (lf 4094009387) (lf 121510733373595) (lf 3391869)) (node (lf 6420178585566483398790) (lf 3825655847) (lf 108807751456828358694338600) (lf 14631067738)) (node (lf 50029725442067) (lf 56630687948871) (lf 139104933028021) (lf 136353804124246)) (node (lf 88521357631641) (lf 62128917192777) (lf 3244331) (lf 88521357631641))) (node (node (lf 110511187435657) (lf 97318524510351) (lf 139103053766869) (lf 15369109520)) (node (lf 1543675923) (lf 101716906541208) (lf 129758144512202) (lf 13825065014)) (node (lf 6862900449933387776138) (lf 1663051) (lf 8121131065) (lf 835685)) (node (lf 1466531) (lf 132506252353737) (lf 3350935) (lf 1466531))) (node (node (lf 86321394720907) (lf 62126769446929) (lf 9298154428528259072156) (lf 136349643374616)) (node (lf 1237015) (lf 68723839311931) (lf 132507057627309) (lf 123157785346106)) (node (lf 8117414157133615890572) (lf 5436448843) (lf 139104127525053) (lf 8117414157133615890572)) (node (lf 56628540203047) (lf 981902380739747986) (lf 3342673) (lf 56628540203047))) (node (node (lf 25840603750407) (lf 837768498751226002) (lf 893029) (lf 113260301500446)) (node (lf 711652314142883974) (lf 1433759) (lf 7852679219) (lf 16912449600)) (node (lf 35736342749213) (lf 1504246261309030414) (lf 3244303) (lf 35736342749213)) (node (lf 15637749897) (lf 14430126230) (lf 3359083) (lf 15637749897)))) (node (node (node (lf 1543577607) (lf 12684992683) (lf 120410617757850) (lf 3383707)) (node (lf 79724190736521) (lf 3691307031) (lf 1080992018976014504) (lf 16107044899)) (node (lf 50031738740763) (lf 118211393151111) (lf 991335) (lf 14630568026)) (node (lf 123705863954585) (lf 123709085573325) (lf 3457327) (lf 123705863954585))) (node (node (lf 1812062219) (lf 1450033) (lf 139103053766813) (lf 136349106503696)) (node (lf 5570256915) (lf 1414163272303001626) (lf 1941613) (lf 827446)) (node (lf 85837127663781805736280084) (lf 120410416455883) (lf 136905574121656) (lf 16242221170)) (node (lf 10773348927599370633250) (lf 8855446076609906966728) (lf 3506497) (lf 10773348927599370633250))) (node (node (lf 95118293082253) (lf 132503030833297) (lf 1585320401323098144) (lf 10469507100)) (node (lf 47830836387863) (lf 68723839311901) (lf 1974385) (lf 136351925076026)) (node (lf 1288047087694594070) (lf 14027432139) (lf 139104060407996) (lf 1288047087694594070)) (node (lf 3825541159) (lf 7852499029) (lf 3473755) (lf 3825541159))) (node (node (lf 87420906365067) (lf 4094107701) (lf 1941733) (lf 15369224222)) (node (lf 88520954929301) (lf 1441187618913386528) (lf 134156727894226) (lf 119860592590926)) (node (lf 53328528793625) (lf 114363102478534) (lf 3490077) (lf 53328528793625)) (node (lf 58827831894059) (lf 53332287348809) (lf 3375473) (lf 58827831894059)))) (node (node (node (lf 13355786375) (lf 15906349229) (lf 68725718605853) (lf 10939924496)) (node (lf 97317584773263) (lf 66524816023607) (lf 59930564976683) (lf 11677384750)) (node (lf 120407194837147) (lf 5973352521) (lf 942167) (lf 138553095848026)) (node (lf 123705863938193) (lf 132505178595529) (lf 3309875) (lf 123705863938193))) (node (node (lf 13624254603) (lf 26941189333009) (lf 123709890863261) (lf 10939990040)) (node (lf 14161207443) (lf 12685107371) (lf 139104396091627) (lf 16107044918)) (node (lf 121506572230805) (lf 129207314800843) (lf 136905574121656) (lf 16107044966)) (node (lf 1417385) (lf 120410953392339) (lf 3195205) (lf 1417385))) (node (node (lf 17043571204107) (lf 1466419) (lf 15101296848) (lf 123155772080156)) (node (lf 84023517546404981246148614) (lf 139100906021037) (lf 1657386792259289136) (lf 14630469696)) (node (lf 88521357582479) (lf 14832771277) (lf 3227907) (lf 88521357582479)) (node (lf 7046897705) (lf 14295916693) (lf 3375457) (lf 7046897705))) (node (node (lf 96217938927759) (lf 12685058227) (lf 7047274535) (lf 136350046027806)) (node (lf 6789122479188201341064) (lf 1679561) (lf 133605831098546) (lf 13825261646)) (node (lf 35736342732825) (lf 113813011087502) (lf 3473695) (lf 35736342732825)) (node (lf 90068884532266470469812234) (lf 66526963769369) (lf 3506545) (lf 90068884532266470469812234))))) (node (node (node (node (lf 1138823) (lf 8633913990596238000266) (lf 1558296054712582170) (lf 3187075)) (node (lf 113810124955783) (lf 12685058197) (lf 66528037642343) (lf 12483584058)) (node (lf 1269787) (lf 1876181) (lf 136905641320629) (lf 119861129461846)) (node (lf 53328528744465) (lf 53331750412305) (lf 3227941) (lf 53328528744465))) (node (node (lf 7305658333200028598407) (lf 1360113478899384334) (lf 123709890977997) (lf 113259361976336)) (node (lf 7674638256168252850312) (lf 94300641405253634983526424) (lf 130307900334283) (lf 12482723894)) (node (lf 120407194820747) (lf 13490512009) (lf 2039929) (lf 133055940280416)) (node (lf 417827) (lf 132506252353741) (lf 3391803) (lf 417827))) (node (node (lf 13624369291) (lf 62126769446957) (lf 8265136760400524181660) (lf 119856968712216)) (node (lf 99516339658901) (lf 35738222026805) (lf 130307900154029) (lf 12482797626)) (node (lf 8117288054694580748428) (lf 1053955576194228362) (lf 1711436585126035516) (lf 8117288054694580748428)) (node (lf 1026919682631073954) (lf 120410953375891) (lf 3408207) (lf 1026919682631073954))) (node (node (lf 43433863553039) (lf 133603213615283) (lf 1859683) (lf 10940039198)) (node (lf 118207768879239) (lf 1135011022429913260) (lf 132506990543024) (lf 16107044928)) (node (lf 1318945) (lf 1695823) (lf 3514795) (lf 1318945)) (node (lf 15637815465) (lf 5973401671) (lf 3539303) (lf 15637815465)))) (node (node (node (lf 1335435) (lf 7315234859) (lf 120960977617098) (lf 3416479)) (node (lf 7600842271574581174410) (lf 3825655831) (lf 136905372803273) (lf 15033720928)) (node (lf 50031738724379) (lf 118211393167559) (lf 9298262528114529304756) (lf 138552827412566)) (node (lf 88521357631633) (lf 53331750363153) (lf 3309867) (lf 88521357631633))) (node (node (lf 900812294652502150) (lf 11879702671) (lf 121510733455517) (lf 9664512016)) (node (lf 1812127763) (lf 136351858458792) (lf 129758144512170) (lf 14362001462)) (node (lf 8043492070650799079562) (lf 58829979639883) (lf 8120901689) (lf 1876070)) (node (lf 1859747) (lf 123709085524113) (lf 3375425) (lf 1859747))) (node (node (lf 112709673787531) (lf 132503030849709) (lf 9298167940976408625308) (lf 86871887822876)) (node (lf 17044108140563) (lf 68723570860061) (lf 8855504637150434525356) (lf 15369453626)) (node (lf 1302559) (lf 7315529805) (lf 139104597410012) (lf 1302559)) (node (lf 56628003266567) (lf 1744981) (lf 3211609) (lf 56628003266567))) (node (node (lf 43432789794823) (lf 1482805) (lf 958565) (lf 117658348077086)) (node (lf 963853893275631750) (lf 12483674270) (lf 134706483716307) (lf 13825065027)) (node (lf 53328528793629) (lf 1504245711217672206) (lf 3522833) (lf 53328528793629)) (node (lf 1400875) (lf 14430027926) (lf 3391851) (lf 1400875)))) (node (node (node (lf 1543626759) (lf 15906218155) (lf 1810525) (lf 83572547584016)) (node (lf 114908697059469) (lf 11437233557518980268054) (lf 1117020815994978472) (lf 16241680498)) (node (lf 85231410240267290920763402) (lf 113263121064070) (lf 991319) (lf 128657491050586)) (node (lf 123705863954577) (lf 132505178595533) (lf 3506479) (lf 123705863954577))) (node (node (lf 5033287691) (lf 35737416622125) (lf 139103322218709) (lf 138548129792016)) (node (lf 5570453523) (lf 1414163272302936090) (lf 68727060930667) (lf 1876022)) (node (lf 85837127663781805736280076) (lf 129206509478091) (lf 16712106168) (lf 16644874360)) (node (lf 1384611) (lf 8265082710607389065360) (lf 3522881) (lf 1384611))) (node (node (lf 112710479126669) (lf 132503030800529) (lf 1585320401323032608) (lf 113260167282716)) (node (lf 47832447000599) (lf 103916399665309) (lf 1657386792527921232) (lf 138550948364346)) (node (lf 1288047087694594062) (lf 14832738507) (lf 3162371) (lf 1288047087694594062)) (node (lf 7046766631) (lf 7852433429) (lf 3490139) (lf 7046766631))) (node (node (lf 113809185431691) (lf 7852204085) (lf 2007269) (lf 10604036126)) (node (lf 84122774184073) (lf 1441187618644951072) (lf 134156727894194) (lf 123159127523406)) (node (lf 35736342749201) (lf 936862535504150670) (lf 3522845) (lf 35736342749201)) (node (lf 58827026554891) (lf 66526963769431) (lf 3408241) (lf 58827026554891)))) (node (node (node (lf 10134610055) (lf 15906218125) (lf 68725987057749) (lf 95667175669776)) (node (lf 6493974569610265067656) (lf 66524279136281) (lf 1630362445917470794) (lf 11677466670)) (node (lf 120407060603027) (lf 7047094345) (lf 942135) (lf 15369764960)) (node (lf 123705863905425) (lf 114912858284177) (lf 3326259) (lf 123705863905425))) (node (node (lf 10403045515) (lf 35737416622097) (lf 139103322218653) (lf 10200989720)) (node (lf 12013756563) (lf 12550824091) (lf 132507057873101) (lf 16241279030)) (node (lf 121506572230797) (lf 120410416439435) (lf 2072701) (lf 16241279078)) (node (lf 1482921) (lf 133605092925651) (lf 3293509) (lf 1482921))) (node (node (lf 17043571204103) (lf 32439284441139) (lf 123709823778976) (lf 15369207836)) (node (lf 87421443301523) (lf 139100906021021) (lf 132507057856721) (lf 15033172032)) (node (lf 10805829783) (lf 15906513101) (lf 3293443) (lf 10805829783)) (node (lf 12416524455) (lf 16443482325) (lf 3408225) (lf 12416524455))) (node (node (lf 113810124972175) (lf 16443154611) (lf 6913024039) (lf 138549069316126)) (node (lf 720660063086346376) (lf 1745097) (lf 2007157) (lf 128656685744206)) (node (lf 53328528777241) (lf 1712209) (lf 3490079) (lf 53328528777241)) (node (lf 129205167038635) (lf 103972048106303450790821912) (lf 3539313) (lf 129205167038635))))) (node (node (node (node (lf 1204359) (lf 1417261) (lf 1558295504352788506) (lf 3219847)) (node (lf 113811198697607) (lf 16443220149) (lf 62129454243913) (lf 524323)) (node (lf 32437673631771) (lf 125358554317000) (lf 139104664576213) (lf 14362132566)) (node (lf 53330676293657) (lf 62127843434513) (lf 3309861) (lf 53330676293657))) (node (node (lf 84122371432583) (lf 1360112928808026126) (lf 139103322218715) (lf 119856431841296)) (node (lf 7674638256168252833928) (lf 136901614280857) (lf 130307900334251) (lf 524342)) (node (lf 120409073868947) (lf 15638077641) (lf 8121131113) (lf 136354475212896)) (node (lf 1368227) (lf 123709085556881) (lf 3506491) (lf 1368227))) (node (node (lf 13624500363) (lf 35737416572945) (lf 9298167940976811344028) (lf 123155503644696)) (node (lf 117108525703317) (lf 35738222026797) (lf 139104396091597) (lf 113262180548666)) (node (lf 8117414157133615939732) (lf 1053962173263995018) (lf 139104664527037) (lf 8117414157133615939732)) (node (lf 56628003282983) (lf 133605092909203) (lf 3457359) (lf 56628003282983))) (node (node (lf 25840603750411) (lf 133602810945683) (lf 128658163130530) (lf 10603642910)) (node (lf 118208171532435) (lf 1532079) (lf 132506722107568) (lf 16241279040)) (node (lf 18144022470681) (lf 1504246261309063238) (lf 3547567) (lf 18144022470681)) (node (lf 12416524425) (lf 118211661586583) (lf 3309929) (lf 12416524425)))) (node (node (node (lf 1335443) (lf 7315365933) (lf 120960977617050) (lf 3506557)) (node (lf 26939175854093) (lf 3691405351) (lf 136905372803241) (lf 835619)) (node (lf 50029859659795) (lf 113812943986823) (lf 9298276040562678857908) (lf 123159932829786)) (node (lf 123705863954589) (lf 62128917192721) (lf 3359023) (lf 123705863954589))) (node (node (lf 1138699) (lf 11745452175) (lf 139103053766861) (lf 128652524994576)) (node (lf 3422740499) (lf 1531963) (lf 129758144315562) (lf 14630469686)) (node (lf 1286173) (lf 99739700883462732043010058) (lf 136905641238713) (lf 15705350250)) (node (lf 434217) (lf 132505178546321) (lf 3408193) (lf 434217))) (node (node (lf 95118293049483) (lf 132503030849705) (lf 1843297) (lf 10469425180)) (node (lf 17044108140551) (lf 68723839311925) (lf 9298226494919463764140) (lf 12483084346)) (node (lf 17044242358287) (lf 5436448781) (lf 139104597409980) (lf 17044242358287)) (node (lf 95668787273890) (lf 5973385299) (lf 3359067) (lf 95668787273890))) (node (node (lf 43433863667727) (lf 3825639475) (lf 1876195) (lf 119857371365406)) (node (lf 1253401) (lf 1441187618913452080) (lf 134706483585203) (lf 835651)) (node (lf 18144022437905) (lf 114912858300615) (lf 3211543) (lf 18144022437905)) (node (lf 58827026571307) (lf 118211594469526) (lf 3457387) (lf 58827026571307)))) (node (node (node (lf 2617434119) (lf 12685025453) (lf 68725987057755) (lf 85771570872336)) (node (lf 97316511015049) (lf 1515577) (lf 1925227) (lf 16644333688)) (node (lf 87421711769747) (lf 117661167575174) (lf 991287) (lf 131956025983066)) (node (lf 88521223381137) (lf 114912858316945) (lf 3522863) (lf 88521223381137))) (node (node (lf 2885902347) (lf 26941189365777) (lf 123709890928797) (lf 85772107743256)) (node (lf 10403111059) (lf 1414162721943142426) (lf 68727060930637) (lf 835638)) (node (lf 121506840682651) (lf 113813212455051) (lf 136905574121656) (lf 16913309820)) (node (lf 1417379) (lf 8855446076609772716176) (lf 3547567) (lf 1417379))) (node (node (lf 918828891648401546) (lf 797232803100295312) (lf 1585320401054597152) (lf 117658213859356)) (node (lf 47830836371475) (lf 139100906021045) (lf 1657386792527921200) (lf 13825065024)) (node (lf 1288047087694561294) (lf 15906480331) (lf 3187075) (lf 1288047087694561294)) (node (lf 3825606697) (lf 14832804051) (lf 3539291) (lf 3825606697))) (node (node (lf 87420906365063) (lf 7852236853) (lf 7047274595) (lf 128653464518686)) (node (lf 101715094462613) (lf 614467) (lf 134156727763122) (lf 13825253454)) (node (lf 53328528793617) (lf 114363102478478) (lf 3359007) (lf 53328528793617)) (node (lf 58827831861259) (lf 53332287332377) (lf 3457393) (lf 58827831861259)))) (node (node (node (lf 13355835527) (lf 1433647) (lf 68725987057741) (lf 9664118800)) (node (lf 7674566190327676371080) (lf 35737953542169) (lf 1630362445917470762) (lf 123156980039726)) (node (lf 102814874558603) (lf 7047159881) (lf 843863) (lf 15033221216)) (node (lf 725166411895472272) (lf 132506252353743) (lf 3359031) (lf 725166411895472272))) (node (node (lf 11476787339) (lf 62126769446959) (lf 139103053717661) (lf 10201071640)) (node (lf 14161436819) (lf 12550758555) (lf 132507057873069) (lf 16643981366)) (node (lf 121508719763613) (lf 129206509461643) (lf 1711436585663037532) (lf 16643981414)) (node (lf 1482925) (lf 133605361361107) (lf 3342661) (lf 1482925))) (node (node (lf 43431850270727) (lf 32439284424723) (lf 15101296800) (lf 10469818396)) (node (lf 118207768879251) (lf 139100905971869) (lf 132506789224625) (lf 1876032)) (node (lf 10671579287) (lf 14027432077) (lf 3326211) (lf 10671579287)) (node (lf 15637749927) (lf 14832803989) (lf 3490145) (lf 15637749927))) (node (node (lf 113811198713999) (lf 12685090997) (lf 6912794663) (lf 442403)) (node (lf 828750302635278484) (lf 1876169) (lf 112434528969722038816768052) (lf 131955220676686)) (node (lf 35736342732817) (lf 53331750412365) (lf 3522847) (lf 35736342732817)) (node (lf 129205167055019) (lf 51133398212635) (lf 3309941) (lf 129205167055019))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7a3a2c3c307d1 0x1a7234fc6290482 0x188a34ec2410496 0x187634e861d047e) (w 0xdda34ec38306cd 0x1c2a3a3c37b0642 0x148435f470b8a3e 0x15de30985768e93)) (q (w 0x1d360a9874b8b5a 0xbca3a7c6130b59 0x44c0a947518e96 0x1d5601f808a8ea7) (w 0x1fc3abc39706ed 0x1d6e2b385b48eb3 0x15942d9475d85ea 0x163a3afc57d05ea))) (q (q (w 0x15dc2ed47618c26 0x1d2628987488ec7 0x1d2439f85170d6d 0x168e30985a28e93) (w 0x1d9639d838f0c59 0x10323b3c74f0b1d 0x741bc47698676 0x1db630985f28ed7)) (q (w 0xe5e1cb839d060d 0x15fa3b7c337060d 0x13b4255457f8ace 0x1dce11f82f48ee3) (w 0x1dd62c985f90af5 0x1b4e36785130da5 0x1c1a3bbc0e507d9 0x1cfa3bcc5130a2a)))) (q (q (q (w 0x552385c7790e16 0x1de60bc873f8226 0x18a23bdc1f30445 0x423bec17902ea) (w 0x16623bfc1ab04d2 0x9842c085998c0a 0xb2c17747818366 0x1e1619083ec8f07)) (q (w 0x9aa3c3c77502a9 0x8542a7478984f2 0x168c2d6478b8426 0x1e3e25d84e08f1b) (w 0x15ec2b185930449 0x140427b479182ae 0xbcc3a581568f27 0x1bac16e86c28f2b))) (q (q (w 0x1e661cf84608f2f 0x177a3cdc5230d4d 0x1e7e2d9879d8bc2 0x1e8e17987a188aa) (w 0x8922e3c5f90b8d 0x163e2d685690b1e 0xeac23047a585e6 0x16542f085c88f4f)) (q (w 0x199a2cac22506d6 0x11522e4c67b0a2e 0x5460a887638ec6 0x1ea6305860d0b5d) (w 0x177c2b285b305e5 0x1eb630985ce8f57 0x15942d347af8bb6 0x1ece30685a48f63))))) (q (q (q (q (w 0x1ec42ea47b58af2 0x1a2e34580108f63 0x1aba3dbc7ad0c11 0x42382c7050a46) (w 0x1a2400846998d32 0x1a3634680108d13 0xc1a342c6850021 0x118421c84350732)) (q (w 0x10d418347b988be 0x158c2c944358872 0xe4e1c983068873 0xaca2c9c6130b3d) (w 0x11d42a6459f84b6 0x159c2fe47bb88e6 0x16d62da87bd89b6 0x1efe38085170d55))) (q (q (w 0x423cdc79b0db1 0x159c2cb46818d02 0x10be21783068f83 0x1ac435683f50d7d) (w 0x182e306860a87eb 0x1c9a2b2c5650af9 0x15f635886dd0536 0x153a393c5b905f1)) (q (w 0x16223e1c47308ea 0x14d22b0c1b30ac2 0xba435245898a02 0x7fe0ff84ae8f8b) (w 0x170a3e3c50109e9 0x1f2e2ed87c98c26 0xde23e6c60d0ba1 0x140429847cf861a)))) (q (q (q (w 0x1f4e2e3857a8fa3 0xde41b980410115 0x1f5e19e840c8fab 0x1f6616582c90cc5) (w 0x13ca3edc75f02ad 0x197a3eec46f08ea 0x1f7e3678675020e 0x14ce23884750a65)) (q (w 0x1c3a3f0c5630bed 0x1ca632d87290836 0x84e109821b095d 0xad2309c6130bd5) (w 0xbd23f1c2cd03e6 0x163c17a47e5847a 0x1fa61a983468fcf 0x127c26b876d0bd5))) (q (q (w 0x1fae0f082568bd7 0xbc20e7c1dd039d 0x184c30441dd8f52 0x1fbe23984ce8fdb) (w 0xaca3f8c5ad05e1 0x15523f9c2f10f1a 0xc2c087f58c0a 0x7bc0fa87f78366)) (q (w 0x1fee11984e48ff3 0x1ff6111876705e5 0x15562ab85550005 0x17d22abc321062d) (w 0x841bc47ff8c16 0xdec2ab83769003 0x200e30685908aaf 0xf5c22645a58b4a)))))) (q (q (q (q (q (w 0xa6414d864a900b 0x201e3c682b48c97 0x16a2404c39b060d 0x12cc2a245678ace) (w 0x202e2d186088b53 0x12c2406c33b06f5 0x170a407c03f0082 0x158c2d845c38eda)) (q (w 0x10ac21745638bee 0x10be0f984a08857 0xde22fbc60d0bd9 0x200c2f6476d8736) (w 0x170630285c08bdb 0xcbe17c832f0b72 0x104a302c39f08b5 0x8f431848038676))) (q (q (w 0x87c11f86a38d46 0x1a8e30e86a29023 0x1512409c4b50a89 0xa7437447ed8fda) (w 0x1ba618683ec853b 0xf5c22d836f07d9 0xdbe37483eb060e 0x136240ac3c30825)) (q (w 0x10941834817896a 0x206e18683729033 0x138427281e50929 0x207618983ee892b) (w 0xc1a3fdc4b30ff5 0xa0c286481f87ae 0x2062286c5310a72 0x120c29c44238846)))) (q (q (q (w 0x9e41554819852e 0x14d40f484929043 0xe641c948238a62 0x165e3de85968727) (w 0x151231dc63b0021 0x16e22b4c5690c12 0x16e617c80030fea 0x97612e825f0fed)) (q (w 0x97e2a482870a1d 0xc1a0dac1b50021 0xd6c22f47bd8756 0x11bc23347f588c2) (w 0x1eae3d5845288cf 0x111e22383010891 0xfaa224c5e10bf5 0xf7427948258786))) (q (q (w 0x20a61df840f104f 0x14c2415c33b06e5 0x7a429a44918922 0x18430f41e98a62) (w 0x104c1aa840e905b 0x18363068578905f 0x5d415987b502a9 0x1ed415a48318596)) (q (w 0x103402283449067 0xb4c1784345881e 0x133e1b084ce906b 0x15a620085690b9d) (w 0x174241bc4b50939 0x10143a985d18c1a 0xe943de460d8226 0xcb40848404874b))))) (q (q (q (q (w 0x138410c84ce8f7b 0x17e42e944cf89ce 0xcb425184010bde 0x17e608381528bdf) (w 0x29c05180190059 0x20e620b84048033 0x20ee022803d06ed 0xd9a224c4490bbd)) (q (w 0x148434d45df8f96 0x16fc17c46a18d42 0x20f626e85308b7f 0x20fe1f4802107d5) (w 0x21061bb801f06e5 0x2074189801d06f5 0x210e16682b2903b 0xe0c34e85c309a9))) (q (q (w 0x20fc18a83e88b87 0xdcc4208316908b 0x21261c184d8908f 0x212e1ae836108b5) (w 0xb8a426c5010a99 0x44c15b484f8426 0x214619a8846856f 0xbe2429c1130809)) (q (w 0x9f428745bd8b7a 0x115242ac4f309f6 0x1f2e03183690f96 0x175242bc38502ee) (w 0x4a420945d58bc2 0x173e3a785ce90b3 0x12b425580470685 0x216e03181548e9f)))) (q (q (q (w 0x119a42ec29905e9 0x6a41014467835a 0x8160d482048407 0x9aa0e8c1a703a1) (w 0x11d4287426b8356 0x133623984cc8a1f 0x1342249c4710925 0x6ac3c444d188e6)) (q (w 0x69e0d381ce8f13 0x7e20e7c3dd04bd 0xbdc19841f98346 0x7ee0d181fa84bf) (w 0x13fa17bc4690915 0x694131433188da 0x9860d2826084c7 0x1e02245c46b0971))) (q (q (w 0x68c3fc44b9834a 0x15762ae800289ff 0xa2afc55f0005 0x156c00145598ab2) (w 0x156e2c081b28007 0x6ca2c0c5830365 0x161c0d945838b0a 0xbe62dd82f88367)) (q (w 0x15b22b9c5e10ae5 0x16dc2ba456d8b6e 0x156630385588aeb 0xbe22c0c6070b01) (w 0x180c00142f98c0e 0x160e30185828007 0x16f22aec5d90ab9 0x16ac2ce45858bb2))))))) (q (q (q (q (q (q (w 0x157e2d5855e8b0f 0x420dcc1b90021 0x6a400841ad835a 0x6ae0d580108353) (w 0x420dbc1b70021 0x1a44008459d8cca 0x16de34a80108b57 0x422ddc6970021)) (q (w 0x240e240118c36 0x3600681c48013 0x73a007c00f0389 0xd5422d41c588ea) (w 0x16f63e685c4839f 0x6aa2e2c10d1085 0x13922ecc00d0012 0xccc42345e186c2))) (q (q (w 0x181e26384948c07 0x13ea30dc3d7104d 0xd1a332c4f507b2 0x1a461bc83730082) (w 0x138427382190fdd 0x1a5e2e884068d2b 0x10123c0c2d10ac1 0x106c08685450f6e)) (q (w 0x106c3de47f9859a 0x210e3f084d8904f 0x13ea42fc0bf0795 0x1ffc2a0446588ca) (w 0x218611982f28fff 0x96c431c3b909ed 0x96c1dc846490cb 0xf0c1a9840c88cb)))) (q (q (q (w 0x150a212c42508b6 0x1d6c17848678c16 0x21ae3db840290d3 0x15a2433c8670af1) (w 0x100a2b4c4b5065a 0x12cc272486d8b9e 0x150a437c2330a8a 0x21c6086886b90d6)) (q (w 0xbc2439c5c706d9 0x85426848758e96 0x21e625584b110ef 0x17c243dc0cb07d9) (w 0x83c245c48b0b0a 0x17c63058540841f 0x21e243ec5090a99 0x13f429a48798676))) (q (q (w 0xbd2440c29710ff 0x106c20148838b6a 0x7c1f748858212 0x221e07183ea87df) (w 0x222621f8441060d 0x1382445c18705e1 0xfb2446c3230642 0xef4279488f81c6)) (q (w 0xd412f48918a0e 0x17a201ac36b06ce 0x1e7c229425f8ac2 0x48440a45e985e2) (w 0x1e7e44683e88243 0x1e7a446c76302a5 0x10b4183479f8976 0xd8443b442d8862))))) (q (q (q (q (w 0x7e2218c4ab0962 0x1c9a0fcc5830b16 0xc1a01ac0350b82 0xfc42284583891a) (w 0x123428643f1883a 0x12f4270445185fa 0x150c44082f08a1b 0xb2c178458b8596)) (q (w 0x1c9e16582f28b83 0x95a43bc5090a61 0xb2c3d548818422 0x14361d2850c8f57) (w 0x13ea0eec1dd0a85 0xc8c42248938792 0x225e1ad8306912b 0x2266282826509ed))) (q (q (w 0x21342a782dd0889 0x131c426489b8a02 0x217c27a44c7860e 0x5940ee485f89e6) (w 0x227e19a8306913b 0xfb2450c2150405 0x208a3b5c3130ed6 0xc1a451c2fd0a12)) (q (w 0xc9c29848a587b2 0x10ac43e8306914f 0x22a601f837690fb 0x55a455c2fd0889) (w 0x9bc25c48ad81b2 0x22c61958376915f 0x16162c285ff0661 0x16122ffc2d10a89)))) (q (q (q (w 0xdca13bc27707a2 0xcfc1bb48b38646 0x22de28184f2916b 0x9dc29f48b9877a) (w 0x49c20942778a8a 0xcd43ab41278792 0x1d5e1ab84e08793 0x1a52404c3951011)) (q (w 0xc1c1cd88bb891a 0x206e1cd881a917b 0x214245fc3c707d5 0x1d742f1485185f6) (w 0x23060f084e68ebb 0x1a52461c27b04d5 0x91c25c47578eae 0xd5440f48c58486))) (q (q (w 0x232612d84f4918f 0xde2465c44909b5 0xf1c1f448cd861e 0xe4c22d48cf861a) (w 0xc343b587d491a3 0x1ec63d882b491a7 0x23561e1830d07d1 0x100a02bc35900ad)) (q (w 0xc4c1f64359821a 0x1adc28f86ac91af 0x1eae20b87aa91b3 0x1ae208bc1170d01) (w 0xa8c35f48db896a 0x237628c86b68547 0x1c9a46fc0e30c79 0x237a470c4170f42)))))) (q (q (q (q (q (w 0x113c35f83f507f6 0xfee166854487eb 0x1a9a08bc119022d 0x5fc35348df8306) (w 0x147c35b48e38c9e 0x239e2b1881691cb 0xb3c17882750a85 0xb2c403872684eb)) (q (w 0x43c088855c900f 0x10ec21b830691d3 0xbc2476c45b11d7 0x1d62162c2c5053e) (w 0x343404759866a 0x23be00486b5001e 0x2382478c1870d4d 0xdea479c189047a))) (q (q (w 0x62435348f58106 0x1ebe3d7840091ef 0x62477c6b511dd 0x6605381eb0652) (w 0x23e610b82190aa5 0x224a0efc1df03a1 0x13d2449c6810efe 0x139247dc2650a0a)) (q (w 0x4343f148fd842e 0x2dc41d86808fc7 0x2406084815491ff 0x1e6189807906f1) (w 0xed22cbc5970449 0x2e40d5490386a6 0x10441eb8896920b 0x9f413548978826)))) (q (q (q (w 0x242627d84f3120f 0x13ea3f4c7e906f1 0x9f427d490b8786 0x1fda13ec3c309e6) (w 0x9ac27d420b8416 0x1c9a486c3c304fa 0x1912473c24b11ce 0x5fc179490f830e)) (q (w 0x169415849118592 0x12c445084aa8b4b 0x17b62f684a09143 0xdec1bb8321112d) (w 0x7340e387f69227 0x153c1b08444838f 0x1ffc26b41cd8aa2 0x14e429a848309fa))) (q (q (w 0xede1ad83b68fef 0x8823ffc23f10b9 0xc8c1f647678ece 0x7a413f82aa90bb) (w 0x169411349158a6a 0x246611e8726922f 0x246e002800b01d9 0x1c7a458c37d1161)) (q (w 0xc3c3b6491d8396 0x118421b8392861f 0x42c06081328edb 0x42e24684e08183) (w 0x176426182db0a9d 0x14c43c4827908e2 0x13cc05f853503d2 0x12c248fc50109ea))))) (q (q (q (q (w 0x1cea490c4ad06ae 0x1862491c7090a3e 0x1892492c06500de 0x2496492866b00c2) (w 0x1b84493c5210d4d 0x1aac29086fa9253 0x1ac4290871e9257 0xe3c1c18624925b)) (q (w 0xe1c26d492f89b6 0x1aec290873a9263 0x247648e86b09267 0x1b7433481770c45) (w 0x19b428f8674926b 0x147c29086ac926f 0x1c1c29186b69273 0x3443ed49399272))) (q (q (w 0x24f625f84ac9277 0x17643c481fd1046 0x11c40f4853504f2 0x13d427980bf0a62) (w 0xc2e18585c2927f 0x19e433a866b0ce2 0x1df449a45c38cda 0x1f6a4a0c165014e)) (q (w 0x23435180250196 0x1c22012c297124a 0x1f8426b86bb115a 0xbd42d685b10aee) (w 0x23411f8922811b 0xa5c01280a100b2 0x964a081a70d42 0x1b5c36c830b0db9)))) (q (q (q (w 0x170c01286e50dc2 0xba4173845b0356 0x217c43c84090682 0x13d427980bf0f12) (w 0x24ba012c4b30656 0x23637286dd0c3a 0x1f8404686a30fb5 0x2364a081570af6)) (q (w 0x69e33385210ce9 0x234c3508925011a 0x32c07c8461014e 0xba4173885d0556) (w 0xc9c1948483052e 0xc8c1948327004a 0x87410c893f05fa 0x247c49084b1095a))) (q (q (w 0x1e240fe893d0906 0x7a429a82790bb2 0x13cc05f853108e2 0x1484360402589ea) (w 0x147c37d408d8e82 0xe0c11f86d6814f 0x14da185c4d509ae 0x1bc33445c3864e)) (q (w 0x242db46a38dae 0xda22dbc733001a 0x3c34445bd8b7a 0x1b6636f8009001a) (w 0x138c273835d0fdd 0x217e1eb83ca8e13 0x21e61c2838f0dfd 0x22b620b84190cc5)))))))) (q (q (q (q (q (q (q (w 0xd9a469c3a509cd 0x21cc2e94923865a 0x1c6a439c4010612 0x22b645686590842) (w 0x1fd622f87f50895 0x16a2497c5010a9d 0xd8426645a98c16 0x218e27e8862899b)) (q (w 0x24f617d82fd0895 0x1542394c8ad0e51 0x3aa266c54f099a 0xc1a456c3eb107e) (w 0xeca1d3c3a7075a 0xece1ae832709ba 0xd6c21a842b0889 0x118249fc3dd1112))) (q (q (w 0xed24a0c16506fa 0x78427149438602 0x251e1c18454928b 0x154a4a4c02b01f9) (w 0x116a2a7c54f127e 0xcb42024553874a 0xebe1d78306927f 0x168c11180330569)) (q (w 0x175a4a5c1f30ec2 0xcec1bb494d8f82 0xe8403f8376929f 0x225644a83e892a3) (w 0xfac27980b9120d 0x1c22483c665077a 0xc8c29c4709891e 0x11c4298495387d2)))) (q (q (q (w 0x624338495588ea 0x1aaa3bec77d0c32 0x117a4abc6bb0706 0x31408149598852) (w 0x257603786aa92b7 0x50a4afc38308ad 0x256c07e827f02be 0x384340495b818a)) (q (w 0xec02b496181ba 0x1df63be893480af 0x11422ecc00f0bb1 0x1f7442a445185fe) (w 0x228e18288a290ab 0x1c222c2c46d0b09 0x62c4ad47098376 0x180e17d8602926b))) (q (q (w 0x1c20e3c1a1038d 0x13d2038c0030ad6 0xfba287c6650a1e 0x1c09543ef803a) (w 0xb4c0ee456b800a 0x244e19d891292b7 0x114a011c02303bd 0xcb43fc41df8f3a)) (q (w 0x25961a9834292c7 0x138a4b3c4730e9d 0x13ea271c47108e6 0x5f432949698772) (w 0x97e12f82f692d7 0x25b631483870de9 0x21e04380830b39 0x12b6256892109a1))))) (q (q (q (q (w 0x24006800f0b75 0xcfc2ab45bb8e6a 0x1edc2a14557800a 0xb2490c8850f6f) (w 0x3c0d6402d8652 0x25be2378009001a 0x22ce24983271165 0x20fa4b8c3c309e5)) (q (w 0x33c2af49738786 0x25de1a0885892eb 0x150a4bcc3270a71 0x211a431c40310c6) (w 0x11c40a48478676 0xaac29a40438086 0x3c00481a892f7 0x25fe083865892fb))) (q (q (w 0x1dea4c0c1550e7e 0x19822f6c1f30bda 0xac415981f3020e 0x26064c085790f66) (w 0x18324bfc11312fd 0x207c41f4983865a 0x1cf6290873c903f 0x190e06c80d10c85)) (q (w 0x261635281f30d71 0x3400780090d19 0x434089864c930f 0x18f406986ac9313) (w 0x5cc31440d38c86 0x1dd439f464382de 0x1c744c3498b8446 0x3c00485aa930f)))) (q (q (q (w 0x16da004c72d001a 0x72c3c845b7801e 0x262e030898a931b 0x1d124c7c3a309cd) (w 0xc843a249918646 0x6ac19e88949327 0xf744b984f70172 0x209440a8991060e)) (q (w 0x26561e1840f105e 0xbca4cbc06f06d9 0x5c41784999847e 0x75417b499b8532) (w 0x1bc3c841d588f6 0x50c02a8442933b 0x1843ed499f828e 0x161c30049a1847a))) (q (q (w 0x161e13882610662 0x2046408861d0dc9 0x1dec35c81cb0e71 0x78412c477b844a) (w 0x27c0f182589347 0x106c49041e38146 0x2e41f5492185a6 0x269e0c98460934b)) (q (w 0x28a3d8c7b10809 0x5524d4c21d0432 0x262a4d5c11300c2 0xb3c3c0498b83e6) (w 0x107c20e85be8f03 0x232627e88c8935b 0x115a2d2c5a50441 0x26be1c584d5063e)))))) (q (q (q (q (q (w 0x107c20e8383065d 0x204c40b89af082e 0x16cc30587e10f3a 0x12d417985af0b62) (w 0x1c1e2908706865f 0x11524d7c04b0285 0x17c42d749b1882e 0x26ce19d88408be3)) (q (w 0x774307852d03bd 0x14a42f441df8a86 0x1ab20efc1df0a56 0x1fec17945298e0e) (w 0xcd4257452b8a8a 0x11822f4c4bd0a5b 0x10dc1d343a18742 0x24c2356c46108be))) (q (q (w 0x19941e547078496 0x126c202466589f6 0x13f443547fb8a8a 0x1f34431486b8772) (w 0x1ed40ac48638c16 0xe3c4d84159856a 0x5418d85b88f6b 0xd3c01883d50156)) (q (w 0x54c22984550a86 0x182409a813302aa 0x168c2b985650f3a 0x41c21082b30b4e) (w 0x105c4464031859a 0x16b44cd41338226 0x123446941358aee 0xf562808550869f)))) (q (q (q (w 0xbc42dcc2890565 0x1d1c1db83769363 0x88414782b0876f 0x1692147c7610b46) (w 0x16b43c182890516 0x2022147c2cb051e 0x19c2ae45a58a12 0x2fc135406780d6)) (q (w 0x19b6069866c8f07 0x218a3bac7750445 0x44c2cf84170226 0x214e1968852936b) (w 0xbe617c85cd07f9 0xff61088219095d 0x12d44a5832f0941 0xbcc2d6861303e6))) (q (q (w 0x160a197c2cb047e 0x128627284e70996 0x12841d4c3a9075d 0x160e0f982b0875f) (w 0x16140d882710916 0x15142a1834d07a2 0x16bc18d85a30c16 0xbcc47087ab0b5a)) (q (w 0x28a0d8c4170596 0x9ec266427180a6 0x1cfa245c1bf0a16 0x106c43145cd80de) (w 0x10be196842e8f57 0x117a4a5c47b0449 0xe9423049b7833a 0xb6447749b9886e))))) (q (q (q (q (w 0x218c2bc42d585aa 0x26f603087909377 0x26fe477848f0d75 0x150a472c52311c9) (w 0x1843ca49c1882e 0x131626284ae9387 0x19524e2c4ed0a69 0x13c401249c785a6)) (q (w 0xa5c41a44ef89de 0x13160fe84c489e3 0x18c24e1c23d1385 0x18c643c86250706) (w 0x139a43cc06b11d1 0x27261d1848f04aa 0x18f24aec95d0ccd 0x18fa151c64b0546))) (q (q (w 0x18e214ec64b053a 0x3561f180d301aa 0x25f21f1c06f02ad 0xa9c29a400d801a) (w 0x1304296464b8a16 0xb6c16b89868983 0x94c12a85d88a5b 0x16de39985b692fb)) (q (w 0x1cce11e80650ff9 0x18ce319829b0c3d 0x251a3fec23f1091 0x251a424c7fd0892) (w 0x8924e5c3831196 0x27362d687610526 0x273e30f85210c59 0x24024e8c5210dc1)))) (q (q (q (w 0xe1447949d38afe 0x1d02479c61f0d82 0x43432a49d58a3e 0x148436749d78de6) (w 0x193c290865e93b3 0x15540ec855a93b7 0x150c1a6820e83b3 0x94c138420f8a7e)) (q (w 0x2776029814884e3 0x1e00280070259 0x1a92096c5230d01 0x142429a49df8226) (w 0x278e17089dc93c3 0x51e06282df028d 0x2796145828d1339 0xbd44f3c9cd0fb5))) (q (q (w 0x148438949e993ca 0x68411349eb8d5e 0x16b44d849ed8346 0x26c62bc85770f66) (w 0x27be26182e1125d 0x27a4f8c0c501fd 0x15c408a49f38096 0x1aea001c0b30006)) (q (w 0x141429a40b3928e 0x148c2944115854e 0x1bf425a86fe8ae3 0x1aac14d87008dff) (w 0x23bc14d85ba8e03 0x16ee06381028537 0x13cc27a80bf0f11 0x1054259884893eb))))))) (q (q (q (q (q (q (w 0x1e5e3cb86529093 0x1b9a4fbc2db0bb1 0x5b432946e78a32 0xade0f982b693f3) (w 0x323dec4190f79 0x147446e49fb8422 0x237439e86bc91bb 0x1cf64e985d68d7b)) (q (w 0x19923dec7bd02da 0x1cf441346658bb2 0x209e0f989168e7b 0x18fa2d4c5a909c9) (w 0x18e248bc17902e6 0x19224e9c179030e 0x19924fec63d0a42 0x18e2332c00f12de))) (q (q (w 0x18524ffc177030a 0x27fe4ff861902e6 0x1512386c9d50e19 0x24fa37fc7030dfe) (w 0x3224eac1550ba2 0x28060a1814907be 0x122501c5d90f8d 0xd6c2214a0586aa)) (q (w 0x1b540f98742940f 0x89423f836a9413 0x17f42f987c10f92 0x24c612089311417) (w 0x1cb23c3c7870445 0x147c32b4a0d8a26 0x144c38c46578cbe 0x7ac01647198e26)))) (q (q (q (w 0x21e0448086805b 0x2652044c21f1021 0xc0c286481188e2 0x97e234825e8a1b) (w 0x1ab21a7c2fd069d 0x5d44e14995832e 0x26860ba89a09387 0x972018c16d0061)) (q (w 0x70425041a5834a 0x94c0e083ae84bb 0x128617e8942875f 0x198a4a1c2150019) (w 0x5a44804a0f821a 0x197c08687129203 0x21ee184887a9423 0x103a442c7ad1109))) (q (q (w 0x8ac1bb4a138786 0x21941ac422b895e 0x21962d187ad0566 0x211250ac3c30819) (w 0x17e432f4a178772 0x2dc0d44a198cea 0x12b60d484ac9437 0x274e48b89d30cd1)) (q (w 0x26ba50ec1850c45 0x1d9c1794a1f832e 0x288603a88b48ecf 0x19a250eca1d0c7d) (w 0xef427b49f993f2 0x28960cb81429447 0x27e40c081790c99 0x1b840bc867493f3))))) (q (q (q (q (w 0x1a240bc859c944f 0x28ae015809e9453 0x165623c847b0b29 0x22a2516c1970145) (w 0x181c1834047808e 0x105c16581de8c0f 0xc0c1ab849483bf 0x1a46348837305f6)) (q (w 0x1852454c80906e5 0x2882517c189030e 0x32c1f14a318746 0x288e2838a229467) (w 0x208a51ac04106f1 0xef41f54a378a06 0xce42064a398726 0x11c423984e08673))) (q (q (w 0x28ee191831488e3 0x163e3b9823f0b1d 0xd1245ac0811169 0x8fc26b43398672) (w 0x35606a866c868b 0x24f2336c30d0869 0x28f60cc80f90b12 0x187c352838711cd)) (q (w 0x1aec36086ab0d72 0x28fe07388be91cf 0x12b60d681b70959 0x772520c40908b5) (w 0x14e4298829709fa 0x7a441084f49487 0x1c1c35d4a458a6a 0x1d9a523c6ab0c3e)))) (q (q (q (w 0xef442247678396 0x292e475845e9493 0xbba526c32107d1 0x9ac2874a4f8ac6) (w 0xa7614e86a694a3 0x1a92507ca0f0e35 0x263435349d993b2 0x1a8e33486a30dc2)) (q (w 0x7e00f801d07d9 0x15dc38a85cd0df9 0xbcc40385ad03e6 0x258e25a89628dfb) (w 0x1b6c37186d70dd6 0x19e2372c6e50ca6 0x19ac33b864d12c6 0x1f6429549638cde))) (q (q (w 0x15dc2d685790c16 0x5d40b586168a57 0x294e0898402931b 0x1c642e8c7530ba2) (w 0xfa406583b90b92 0x23ac191885d091a 0x59422c8471099e 0x16f449f45c9882a)) (q (w 0x18ac089832d00c6 0x1c4437c86730e5e 0x16f61be83a50762 0x10542de85c908c1) (w 0x123436945c9886e 0x23ac21b83a5099e 0x1c9c49446cd8d9a 0xcb420085d70eb6)))))) (q (q (q (q (q (w 0x18bc1c288e08e33 0xc5252ac7210dc6 0x1c6452a4a57803e 0x12862508a0694b3) (w 0x19c2503c1f3051d 0x190e4ff86470c86 0x1ce635c85210e71 0x27fe31381890db5)) (q (w 0x188a52dc1890c5d 0x1f8c42d86a104a2 0x8cc39386530cd2 0x94431347e39312) (w 0x14ac37e885b0d42 0x1c6c36d897f0596 0x17b237ec2330cde 0x26243d845ed847e))) (q (q (w 0x59c334497f865a 0x18da0b3c6530c7e 0xb343d8463782e2 0x297e1968a5d821a) (w 0x29864fe81871251 0x19e2487c90f0db5 0x231238bc71710a6 0xb1406085c50a42)) (q (w 0x1d6c2ba85671222 0x18941dc83590bae 0x65442286fb0c82 0x29243fa81650326) (w 0x13a420a893d0caa 0x1c0c16586f30dee 0x23ac0c787a68183 0x15d406086d68aeb)))) (q (q (q (w 0x1ccc30b40c18df2 0xb2c19681f314ba 0xd642e789188c2f 0xd6630b86610c5e) (w 0x1b8c32981f314bd 0xb2c399435986b2 0x1c5436d862703e6 0x65442283b906b2)) (q (w 0x105452487f502ca 0x24f417586a10182 0xcb43ec87b086b3 0x1c6c3758a0f1412) (w 0x30420a83590e86 0xd6615782eb0d42 0x194413847d0e59 0xb2c315825b0bde))) (q (q (w 0xec428781f30772 0x1cdc3ee89550dbe 0x70c23787110e5e 0xd640c7857508c2) (w 0xbac35080c1082a 0x139424788808183 0xd542868495095e 0x11640ca83031096)) (q (w 0x21141eb87f50896 0x29421acc2eb127a 0x15d40e1846f12aa 0xabc51f80c106b2) (w 0x16b427e88648183 0x70e16685c103ba 0x14d427e8a171241 0x5ac0e182970e02))))) (q (q (q (q (w 0x19ac32a89d70dae 0x25fa0e1c7030de6 0x96c4dd450f83e6 0x1bc0b589810b9a) (w 0x262428786770cc2 0x216c31745758596 0x8cc12881a70e32 0x211429584e50772)) (q (w 0x1fd422581651096 0x15d43508a490b7a 0x262420a893d0386 0x1f8c272452b8182) (w 0x1fd422581651096 0x15fc2b38a490b7a 0x1b8c49f85d70eb6 0x24f40e189890a56))) (q (q (w 0x1392295c4150182 0x16f422586fd1096 0x1b6c32c816b1492 0x24f40e1852b0cde) (w 0x8c2295c4150182 0xec412884cf0046 0x164065863507da 0x260c42d81ed0d42)) (q (w 0x5ac4bf850f0e7e 0x198c33e87370fb2 0x1d0c49f85d70afe 0x1c6c50786eb082a) (w 0x30420a81c30a56 0x8a417641c3927a 0x212c1aa84af09ca 0xf5c3fa844b08b2)))) (q (q (q (w 0xabc49e81c3108a 0x3443a641c38182 0x1414155450f9336 0xd3c2988539049e) (w 0x11c44758749091a 0x259a295c4590332 0x14ac3d3457588de 0x14ae21d857511d6)) (q (w 0xbb22bac59f10c5 0x3042e482af0a56 0x1cc0db40c18386 0xd843f7881f1352) (w 0x77c0d841c389ca 0xbec17e844283bf 0x296411e89ce8a57 0x189c0f987328b7b))) (q (q (w 0xee42de85c98e2a 0x111c20a818d108a 0x1a8449580c10a56 0x187a2dec2cb05d6) (w 0x29540f98733051e 0x1fb421745cf8596 0x8f4272862f0966 0x172416585cf0466)) (q (w 0x10be16584150942 0x160c25184650801 0x1eb42d1832d03e6 0x1bc40ef44658c26) (w 0x150c23684650e42 0x1c9c2d685af0c16 0x26ba236c2cb09d2 0x6b40af826b04f6))))))))) (q (q (q (q (q (q (q (q (w 0xf7430d83eb09ee 0x110c40f83d707be 0x111c27181c306b6 0x1aba0afca3f0a56) (w 0x8cc2368715140e 0x134c20a842f02be 0xbac350892b0182 0x15f20e1c5bd055e)) (q (w 0x13f429a86330312 0x18241778543052e 0x296c390427b8b5a 0x1824437827a87bf) (w 0x105425083df08ca 0x38c4f8427b8596 0x13f429a82a30536 0x18241778543052e))) (q (q (w 0x119439c429b8b5a 0x8cc12a82530536 0x111c20a827b02be 0xbac350892b0182) (w 0x70c0b282cb055e 0x9ee119828e82bf 0xd8c13d8a570145 0xf5c357844306b6)) (q (w 0x7cc071888707da 0x1c3c38a890f13fe 0x14ac0e1816502be 0x24a417586a10182) (w 0x191c0c1862882bf 0x77c35841c3945e 0x9ec35486b30d5e 0x12bc27281ed0466)))) (q (q (q (w 0x110c1ad836106aa 0xbac350884507ae 0x30429584d309d2 0xa9c53041df82be) (w 0x9ec29a89bf0d62 0x125427681ed07fa 0x12ac25784e509c2 0xc0c1ad836106aa)) (q (w 0x1a8442283d70886 0x30429584d305d6 0x23449481df02be 0x8cc2d485dc82bf) (w 0x18641c288e108aa 0x77e16586710cd6 0xf742b3859f09ed 0x1514221861107ae))) (q (q (w 0x9ee20a84b306c2 0x16b42d785a30ae9 0x13941198727051f 0x12840ef811304f6) (w 0x17320efc2cb082a 0x1c9c35085ad0aee 0x211214dc23304a2 0xd6c221836387ae)) (q (w 0x14ac3df829b09ca 0x1bb40d843df8182 0xa6c35086f50dee 0x6c6269823304a2) (w 0xa5c159878d0b81 0xf7427b853504b6 0x13941ad844307ae 0x9ec1ef85250362))))) (q (q (q (q (w 0x13a40ef81a70226 0x6c616580c102be 0x24b20afc15f034d 0x3040d8815f02f2) (w 0xe143b1885a8183 0x27ac060892882bf 0x6c61ad85e08183 0x1bfa060c0c10119)) (q (w 0x150a0efc6d70596 0x1b8213dc2b31192 0x17744a3429b8596 0x63c453846087bf) (w 0x594230442f9046 0xa5c19385c108cb 0x1286276843088db 0x27f4473829903b9))) (q (q (w 0x5940c9819509fa 0x24f437287f51046 0x64e4aa82af082a 0x1eb4200832d0e71) (w 0x10bc27e85430c12 0x186c48483b90326 0x24ac060841508ce 0xabc3a48955147e)) (q (w 0x208c46384a08327 0x2554060893d108a 0x1282251c1930e92 0x1eb4250c4010656) (w 0x150c1f486090772 0x10bc23084fd0642 0x64c25188eb031e 0x1d244aa80c1082a)))) (q (q (q (w 0x10be16589288327 0x1edc52941938326 0x211441183b909fa 0x255420a893d12c6) (w 0x294c12d89688947 0x44c2b387ad0566 0x77c33586110c12 0x159c304827a83bf)) (q (w 0x44c13dc5d70f5a 0x1e22274c6790e2e 0x254c27d85758172 0x15a4274457d87d6) (w 0x44c13d8a5289d3 0x15f41dc84e90cee 0x119c25188eb03be 0x255406082af082a))) (q (q (w 0x24820efc1930e92 0x211441183b909fa 0x9ee4aa893d0caa 0x11b629a846d0a61) (w 0x32c19084650ea5 0x294c1dc83eb07d2 0x1844304857f0f5a 0x11b4232c4fd0a86)) (q (w 0x44c147827b11d6 0x30420a86d70cd6 0x9ee0c9874912aa 0x2624422886b1045) (w 0x128e4aa8415127a 0x66c33c87070c31 0xa3c23087e10226 0x11b424183270b62)))))) (q (q (q (q (q (w 0x2274230428f8a62 0xfa44a98321052e 0x11b41dc84a088db 0x13f42a186090f5a) (w 0x25544758415051e 0x11840b285d0851f 0x225419380cb0772 0x1194298446d90ba)) (q (w 0x23ac147866908da 0x10540ef827b0946 0x64c3a489550182 0x10c439c4193885e) (w 0x18243d68401065a 0x105427e84ed0a86 0x1d2406088230772 0xf5c22183550606))) (q (q (w 0x64c295892b108a 0x255441140c1885e 0x77e3d989b48327 0x3044f5427b8af2) (w 0x5ac31b40c1811a 0x10be5068734851f 0x1182232c2eb0d41 0x1dda1d6c3ad033a)) (q (w 0xb243d8446d8622 0x5ac33844a1821a 0x128e4fc86dd0cb6 0xfac48480b909f5) (w 0x30c06f80fc89d3 0x167e17d88aa8afb 0x119c2308a3d1489 0x255421a832710ba)))) (q (q (q (w 0x1e222d4c5010a62 0x119c44a84f5078e 0x14042988589055e 0x21a22dec0c10e92) (w 0x193433485d70592 0x17264c485d10806 0x19bc16488750bf1 0x5742e486db0cb2)) (q (w 0x217423080cb02ca 0x255420a8435064e 0x162414b85010a62 0x231c13f884e8b93) (w 0xabc2e4859f039a 0xee42c489550a02 0x25b444145c987ae 0x24aa2e6c6dd0e46))) (q (q (w 0x173e2e689331396 0x70e0e18a1d0db9 0x50c02580890b9e 0x6b416f82810232) (w 0x1a840ae891f0556 0xa5c175888f01d2 0x17440d345cf878e 0x25ba2f0c9eb0196)) (q (w 0x274c153891f13de 0x21742e785e1125a 0x10f4444848d0646 0x16f444a83b90b92) (w 0x7a44aa8589082a 0x1d2428085310906 0x158c18540c18182 0x434432430b8ee6))))) (q (q (q (q (w 0x172643185ae8b7b 0xa3c31c817b0c99 0x271c381416782ce 0x13f42788534851f) (w 0x1eb43ad86090a86 0xcb416984010bae 0x1b4436a86510d86 0xdb2278c6c90d8e)) (q (w 0x15fc2e383e310f6 0xcb420085d70ba6 0x69c495873900de 0x29243fa816505d2) (w 0xb9c35088450772 0x21141dc84f113d6 0x30452487f502ca 0x24f42238749082a))) (q (q (w 0xa3c084850e89e3 0x1954320866b0d56 0x1ea44cc428f8dae 0x199c16987668b9f) (w 0x1e1a2f0c6690cea 0x17842f7c06f0212 0x19f2147c28f13b6 0xa3c38186630bde)) (q (w 0x1bc0e587a4851f 0x1c4c33786af05a6 0x1bcc38d86590db6 0x95c350819d051e) (w 0x7b411983fd0452 0x143425781b1091e 0x255442288c706b2 0x1fd40b2844b06c2)))) (q (q (q (w 0x1d2449e84f106c6 0x1dc40c94229888e 0x231c22583610452 0x2554278884506c6) (w 0x1f2a114c93d0e92 0x26944564257870a 0xcc02f8002851f 0x1eb41b48401127e)) (q (w 0xe1422a85db0f92 0xee44394003865a 0xa019c3eb07da 0x944310818904ae) (w 0x1b3422186cb0362 0x1b4436286c3065a 0x30420a86830d8e 0x119c30d8229025e))) (q (q (w 0x3044ec400385ce 0x23ac1d288ba80bf 0x17a097c43b12aa 0x15fc519425785d2) (w 0x100403785d70066 0x1ce41968a17034e 0x14ac20a86a11256 0x186c1148749025e)) (q (w 0xe001825708ce 0x289c0d38179124d 0x4bc0018359925a 0x119c30d82290e92) (w 0x204a001c9eb04ae 0x3441f1412f8b9e 0x13c63ce894684af 0x32c1b4894107c5))))))) (q (q (q (q (q (q (w 0x174c019857f0b8e 0x69c200806f0bae 0x1436190846086d3 0x13ec14783e90332) (w 0x1ce419683690772 0x119c17386a105d2 0x27644aa88eb1256 0x105411487490182)) (q (w 0x115423c8a2686d3 0x171c2ed892309aa 0x1eb425a83830fc2 0xcb420089330ba6) (w 0xba40468739142e 0x276420a892b125a 0xc1b4852b0182 0xd540ff400393d6))) (q (q (w 0xc1422140c186c2 0x12fc3f541ff8606 0x42c1a785390336 0x25541d2848d0f4e) (w 0xa5c4e289528607 0x1d8421885ad05ea 0x80449482230686 0xb04044892503da)) (q (w 0x59409f81370336 0xb64160413f8876 0xd0c2688215023e 0xfa427684310e9e) (w 0x118419383210a62 0xba4350843b027e 0x10dc4aa88eb0606 0x8a4001805f05ce)))) (q (q (q (w 0xfa451e850c827f 0x4fc27783eb051e 0x17c4aa88eb05d2 0x4fe11480030e92) (w 0x1d84111806f034d 0x267c0b282f50b5a 0x24a414b82811256 0x220400685050a6a)) (q (w 0x123c0f682bb057e 0x1314257823305d2 0xd6c0ff81b109c2 0x304350835506c2) (w 0x72c35d400d8886 0x13b40c940c18e76 0x8a400684ab108a 0x17c1aa83610e92))) (q (q (w 0x4fc29583630886 0x7a44bd40038006 0x361eb83dd1132 0x1f6a09fc0f70285) (w 0x18620ffc0630496 0x199a100c64d02fe 0x12520bcc6b102f2 0x8a63e184bb0a9e)) (q (w 0x73423382b90f8d 0x16a4280805f001a 0x732006c0030e92 0x119c1b187c713ee) (w 0xc3a4850100be 0x25bc50142bb8b3e 0x7a415382ba857f 0x16a400689550b12))))) (q (q (q (q (w 0x3600187490a02 0x3ac25380070581 0x28f448a815d125e 0x21741e384ef08c2) (w 0x10d42988895064e 0x247c237850100be 0x1e0018749001a 0x25ba15dc48f09c1)) (q (w 0x73416b82db03d2 0x17c003859f06c6 0x1d24006891f0a02 0x47c0a140078006) (w 0x11b407b80f90356 0x1f1c522826910ba 0x16242668467043a 0x140416e8531091a))) (q (q (w 0xc2c0a88678801b 0x249435185cd0c62 0x64065877d0112 0x41409b813d10ba) (w 0x268c35082c105d2 0x25bc1738265054e 0x3448f84c3094e 0xa5c24884b3082a)) (q (w 0x10f41d984830b12 0x22242808531091a 0x10f444d82dd0f86 0x1d240038441087e) (w 0x802001c00300be 0x1eec2634007931a 0x34c06a8666801b 0x12fc1fe84e48033)))) (q (q (q (w 0x2f415e878880bf 0x14d441084f681a7 0x10d206ac50307ae 0x14044aa8531091a) (w 0x197c16686ce826f 0x154c0d8844a827b 0x54603181568287 0x1dca100c06102ad)) (q (w 0x8fc4f2823f13ce 0xa343f9421d80de 0x273417a42658522 0xb0643d836a857b) (w 0xbba16ec04b0289 0x14c414b84830b6a 0x16fa177c23f0a6a 0xaaa181c3f707f2))) (q (q (w 0x1d41bc430b8506 0x11541a884d88643 0xd3e1c485db0be6 0x14e429a848d1149) (w 0xd8e42e849286a3 0x7621b4c77502ad 0x74c10540138026 0x88c0568037002e)) (q (w 0x1f040ab8155044a 0x157a0e9c2730afe 0x88c0568017006e 0x1d841f18155044a) (w 0x23f200bc06f0aee 0x151c29841d98992 0x89624684e68417 0xbca0edc1db04bd)))))) (q (q (q (q (q (w 0x74e3ad82f503a6 0x51212fc07513e5 0x6921b5c04b0232 0x10e415b82270392) (w 0x15ec11b823b0f66 0x1844d5898b0af2 0xa6417841a583e6 0x7ce3f4837a8393)) (q (w 0x101a113c7cd0801 0x39c34442378656 0x4243cb423b81d2 0xd541a142b78226) (w 0x1c844c586708687 0x123c46043b38c52 0xa76151829c886f 0x10f421dc18f08bd))) (q (q (w 0x112e44a8530887f 0x11e608986970e7d 0x142c2db85190011 0x14e429884c9086e) (w 0x16da21bc7d109c2 0x176400487c70a32 0x11c4264849192de 0x1242253c437091e)) (q (w 0x131e21b848f08e2 0x764266c92f0d79 0x27620ecc4a7098e 0x10ac2a844a78ef6) (w 0x222421a81cc8857 0x10ac35e83d501aa 0x142c325853504fe 0x10dc246848f03b2)))) (q (q (q (w 0x219437340d588e2 0xadc22a86c30bb6 0x1b6c32986dd05b6 0x14f433486d90dc2) (w 0x1c920e6c2c30efa 0x196c36585bd0a32 0x1154296870f0e3e 0xbc42d685b30f3a)) (q (w 0x1424161877d039a 0xdf44aa880910fa 0xe8c1cf83950736 0x137410541cd81aa) (w 0x261c3d082f083b3 0xdf40e682e10db2 0xe8c3be81d90586 0x20220e6c0d5073e))) (q (q (w 0x8cc27181d993c2 0xe7c3be86d905e6 0x762105c2c30746 0x178c3ad820b0382) (w 0xe8c3be837d08aa 0x1c740ec41c1873e 0xe7c0e682970382 0x137443b41c181aa)) (q (w 0xe6c3e1854f1012 0x1f4426e892e839b 0x3540e081cc83b3 0x7363e886bc8383) (w 0x14d20e0c1c1091e 0xade285820b84fe 0xadc0ecc1d90d79 0x16920e0c0d50382))))) (q (q (q (q (w 0x148447742b788ea 0x20f42a6442b8012 0x70420a82b7856e 0x8cc3d141c181aa) (w 0x138c20a82c30312 0x1eec38e87c30c56 0x251429d44378dbe 0x82c2154475891e)) (q (w 0x82e2a5854908ea 0x24e2263c5bd0fe1 0xaac40483d7110e 0x6fc2a584750b12) (w 0xdf421b85490416 0x76435e83a3073e 0x35606a81c1056e 0x5c428741d99256))) (q (q (w 0xade1d184e48417 0x114a1ebc7a71495 0xcb442b4437882e 0x13463af815488eb) (w 0xaf226ac0c30289 0x1bc4f442bd851a 0x6f40df825889bb 0x14c4185853889c7)) (q (w 0x13be1c784548617 0x10d64db83ad0869 0xde21ebc19907ad 0x291c353450980fa) (w 0x1436211845e8a17 0x1af2287c9170db9 0x8fc110452b8786 0x85425482048443)))) (q (q (q (w 0x1ff2102c231008e 0x8c10242158ac6 0x263c15b837706f2 0x8e1d1825100fe) (w 0x2522102c2151331 0xcec3a34215832e 0x12a614c893a856f 0x104a100c1750401)) (q (w 0x216a208c411100a 0x1922209c24b0ea2 0x5ce33a871f02e6 0x191c33881710a1d) (w 0x1ea44e0450f93a6 0xb4c097452d85e6 0xf8c3e989968a77 0x11d620b84748a8f))) (q (q (w 0xd4e1bd835306f1 0x250a2a5c48f09cd 0xc843ea447388e6 0x19a40b486228a9b) (w 0x13ca003c0070ca6 0x6341b541698a02 0xce63eb833886d7 0x133a254c1710951)) (q (w 0x11c424a44cf88e2 0x125617e8a3688e3 0x7e20afc17702bd 0x2fc1f541f98346) (w 0x1536002854c817f 0x12522a7c3871261 0x5d40ff4305860a 0x2fe05c80be83ff)))))))) (q (q (q (q (q (q (q (w 0x55224ac0650a9d 0x153e030823d0ea2 0xb5e16d82d712dd 0x15462a88361125d) (w 0x13da2b1c39700f1 0x289c38f45a58aea 0x16d62e482f28b53 0x9ee165827b0ef1)) (q (w 0x16de32280d10d5d 0x2fe1e380bf09f5 0x16f61e3826909f5 0x1a022e4c3af139d) (w 0x21322e6c5ab0a42 0x27722e7c3d50436 0x17022e9c105032e 0x65c2be45d9851a))) (q (q (w 0x178633683e88afb 0x11ce25584730961 0xbfc32582a9057d 0x4861a0812085ff) (w 0x124c05e81bd04d5 0xefc1ee853709ee 0x11bc21683070822 0xfaa05ec33b0862)) (q (w 0x11c1e188151436 0xd6c42884af1082 0x2f619d80bd06c2 0x167c2c489ef05fd) (w 0x93e127854a837b 0x9215dc4bd0575 0x6b427d42ff8a0a 0xfac2078905016e)))) (q (q (q (w 0x28541e1883f0682 0x9c0c880fc8823 0xbfe17f84728323 0x114c22b83811359) (w 0x10c61658a428703 0xac401b820903f1 0x40fc40378566 0x28d440d40018972)) (q (w 0xad20fcc30d1012 0x1172158c5451016 0x5ac36f445d91d6 0x124a237c6730cba) (w 0x3f2255c32709be 0x3a140c1010502 0x14040f4400f83c2 0x104e0ba84128a6f))) (q (q (w 0x151635381750c3d 0xafa2a5c9df0d5d 0x293c26c45ef8a6e 0x228c186889e89b3) (w 0xd940ec837906ee 0x186e40a80028c2f 0xd2e1a5834d0939 0x89618388090449)) (q (w 0xefc27b80d30a69 0xe6c40488970a06 0x9fc15f40d38676 0xf542c4853712aa) (w 0xd360ba854e857f 0x14d2105c1130415 0x5ec32d449d93ea 0x18961d684228c43))))) (q (q (q (q (w 0x2215fc5cf057d 0x1a5425f862783c2 0xe9417d810b11a6 0x141429c872d05fa) (w 0x1146228848d0a62 0x10322a2c5450ccd 0xf0c1da890306b6 0x3840b143b59326)) (q (w 0xa140a4440d80ee 0xa16005804b0192 0xefc2b5842d0ed1 0x74a2b5c2fd1226) (w 0x197a314c23d00c2 0x1542315c74105a6 0xf8418345518a02 0x1d4a1f0c9790a6a))) (q (q (w 0x2002317c5c10e96 0x20243484631803a 0xcfc02384ae8c67 0x2ec05b88028c6b) (w 0xf6419b88a88c6f 0x14ce29983e906a2 0xcdc02680470091 0x1432024c0751076)) (q (w 0x33c152404d875a 0x12e42ae85a10a22 0x2bc13781b30b02 0xb1447280da854b) (w 0x15542ac855b0ade 0x91c354867f0d66 0x1c243a442c58486 0x35c29488d703a2)))) (q (q (q (w 0x8c435585ad058a 0x164031805d0b46 0x7dc15288310566 0x1a8429e849703da) (w 0x19fc35982cb0a9e 0x91c11980cb0d52 0x13f44e041d18486 0x243429a86b113d6)) (q (w 0x119c35e874907ae 0x14a431e81310c9e 0x2a406b80cd0156 0x16c02e808f058a) (w 0x15942d6860902aa 0xad42d385a30ae6 0xb2c24b82af03a2 0x36a02dc2970d6a))) (q (q (w 0x166c2b782610a36 0xa942ae85590542 0xacc02e80af04de 0x7c42bb85a302aa) (w 0xbcc40385ad03ee 0x19fc35982cb00b6 0x8dc1bb405b8d52 0x242c40483b913d6)) (q (w 0x119c35e890709f6 0x96c35a88e50a52 0x135c293858680bb 0x150427583d30496) (w 0x17435d84b51026 0xacc3558059015e 0x182c3f0885b02aa 0x16c42bb85a30f5a)))))) (q (q (q (q (q (w 0x125c15785ad0b5e 0x16c35d405d8596 0x17439382f10496 0x126c2a0405b8596) (w 0x27ac27a840709fa 0x1af42338939121a 0x98405480b5092e 0x91c2ad859911ba)) (q (w 0xbc40f8825b04de 0x16b415a82b30e4e 0x15dc3d987cd0c16 0x19fc02d81530af2) (w 0x16e16582af0d66 0x16c4d8826502a5 0x71427b405b8596 0x1cc0b1405d9186))) (q (q (w 0xb2c4d8408f8232 0x19d444389fc8157 0x14a4290816d02fa 0x86400740d78a46) (w 0x48408584e70b56 0xa0c4b984e908ce 0x10b424689530a62 0x1142007c3c30e5a)) (q (w 0x36e3968423084e 0xbec17e879f0899 0x58401e812a8263 0x21144a788030c6e) (w 0x13a423380db0262 0xabc00783c3104a 0x148c29487490a42 0x34c233400f8d7a)))) (q (q (q (w 0x3c4c984e9108a 0x1af429185290786 0x1d24290872d055e 0x36e2d28534801f) (w 0x4ae1f588090a06 0x6c42f482bb13f5 0x36c2818505060e 0x1a8450386e08263)) (q (w 0x5b61198521049a 0x5f629a857509f1 0xc1c004816d0361 0x123c0be85030a0a) (w 0x4c439c8467099e 0xfac0ec830d0e82 0xc095836507d2 0x1d24290872d001e))) (q (q (w 0x148c29486bd055e 0x294c4a684a68257 0x20404186750d42 0x6c41bb823300b2) (w 0x11c18385e9118e 0x20243b585ab03f2 0x4ac1dc83c7077a 0x105400789eb0006)) (q (w 0xabc35e85230a52 0x692007c5210e5a 0x1ce433a86a102ee 0x17a44f580810106) (w 0x28541bb89cf0e3e 0xcdc024845b008e 0x1af42918529072a 0x3c290872b0dde))))) (q (q (q (q (w 0x36c1f54047805e 0xc1c095c3bd0a06 0x69619f881b0263 0xef4281817d07d5) (w 0x7640d28467117a 0x1af42918529008e 0x1d24290872d055e 0x233c2d5404786ca)) (q (w 0x4ac40483070ed6 0x8ac101417d8e5a 0xcd425e805f09ca 0x16aa0d2c3950bd2) (w 0x119c1ca8841017e 0x11c290817d034a 0x1af42918529055e 0x141424e40bf8e92))) (q (q (w 0x123c272816d0012 0x1d0405f875706ae 0xe5417d8301001a 0x6942338739001e) (w 0x1d24023852102fa 0x1af42918529055e 0x139c2828626801b 0x11e44a844b0a72)) (q (w 0x2fe24788c10a71 0x114c1fb83f90b09 0xd240ee85b30f3a 0xc1c4fe8a611116) (w 0x123414b82a70596 0x141429885350dc2 0x105c05f800904da 0x11c1e183bd13d6)))) (q (q (q (w 0x34377872d0a2e 0x148c294845b0e3e 0x147435e82bf0e82 0x11e2908749001e) (w 0x9c4047801f0b55 0x6240c0862d0cbe 0x28fc53080e30dc2 0x1af429185290a42)) (q (w 0x116c38f8a2702ca 0x5b60238521001e 0xc405582911431 0x1bbc157865f0fbe) (w 0x148433a868f0e56 0x94c0298a2c8063 0x216c0aa862d00b2 0xc433a86fb0156))) (q (q (w 0x1d040b6800d0dc2 0x1c7c35e80470b9e 0x14843a4800f08b6 0x44c50989ea8063) (w 0x148433a8031020a 0x3c35e85230a52 0x58c00f8a3a8063 0x414508818b0862)) (q (w 0x1702029c0e307da 0x175c3ad85670b72 0x27ac20b80530806 0x38c44388250772) (w 0x3437082cb0062 0x148c294845b0e3e 0x3c02385cf0e82 0x5b429086bd0e92))))))) (q (q (q (q (q (q (w 0xaac43f81dc8063 0x6ec0df82cb0532 0x3c02385cf0e82 0x5b429086bd0e92) (w 0x119a018c03113fa 0x14a41e184e90822 0x3c15786bd0a46 0x105c01886e080a7)) (q (w 0x173c3a0805313d6 0x3c22d871f0d7a 0xc602385210e92 0x11e1d283ab1491) (w 0x232029c2fd1491 0x44c0af8417057e 0x11c38f86fb001e 0x3402983a9139e))) (q (q (w 0x148c29486bd0e92 0x57e290872d0062 0x1b820b6ca4d1089 0x62e290817d8312) (w 0xbac35089190dc1 0x62c22a85e30eb6 0x3c15f8741082e 0x273c023871f06fa)) (q (w 0x1d2400680530752 0xc429185290d7a 0x14840af86750e5a 0x1b8416581c8801f) (w 0x27aa0afc5e30eb6 0x14c1d4800f076a 0x1cb40068031008e 0x1af429185290a42)))) (q (q (q (w 0x251c19585de801b 0x37c08e81730c36 0x113409085ab147e 0xc2420a82fb0fa2) (w 0x25cc2088845112a 0xe0c23388250e8a 0x24cc15786fb09d2 0x14a41e18749001a)) (q (w 0x148438f86bd0a46 0xd6c41d85aa801f 0xc1c3b488030c6e 0x25cc27488d508ce) (w 0xc61e1872d104a 0x148c29482af001e 0x1da2007c5210d7a 0x13dc2338575017a))) (q (q (w 0x228c02988b9104a 0xabc00782fd0a06 0x14a41e18749001a 0x1b82007c6bd0a46) (w 0x10a40b2865f12b6 0x10442308297082a 0x119c0b689530e82 0xc418384fd0a02)) (q (w 0xc141f580db09d2 0x14a41e1800f084a 0x3415786bd0a46 0x3e290872d0e92) (w 0x197c09e841b10e1 0x7fc33a4031855e 0x13f4018843b0dc2 0xc9c14b80cb0a62))))) (q (q (q (q (w 0x3449989790f0a 0xafc3a086fb13d6 0xe9c4e7816d0772 0x14c007800308b6) (w 0x148c29486bd0e92 0x82a05ec5210e5a 0x1b8433a89fd0596 0x13f4018818f0332)) (q (w 0x5b41dc80bd1046 0x1cb4006845b08be 0xc15f874113d6 0x1af42918529001e) (w 0x228205ec5210e92 0x18b407182eb011e 0xcac0b2818914c2 0x1eb43ce8401128e))) (q (q (w 0x15a4304860f0e72 0x148437082cb0a86 0x24cc15785230a52 0x3c4f58417001a) (w 0x176c513894681b7 0x105c33a8a530f5a 0x13b4443411d8e3e 0x1e744a380db14c2)) (q (w 0x1b8416585430c1e 0x1af429185290a42 0x27ac20b800d1266 0x24cc08e84fd001e) (w 0x1d0437d89eb001a 0x14a40078003057e 0x148405e871f0a46 0x251a06dc7490d7a)))) (q (q (q (w 0xdac4e7818502be 0x221c2d589fd0192 0x1bec0068933147e 0x2f438f841700a6) (w 0xc15f874113d6 0x1d242828521001e 0x14a406d83b9107e 0x4ca064c6bd0a46)) (q (w 0x32c0648675144e 0x27ac06d83b907d6 0x3c00182bf0e82 0x1d2435e85230a52) (w 0x24cc05e871f0706 0x32629086fb001a 0xee430780d709e1 0x197c09e80310a86))) (q (q (w 0x24cc15784fd0192 0x1c7c20b86fb001a 0xafc3a089eb017a 0x148c294800f0006) (w 0x32629087490d7a 0xbac35082cb05dd 0x24cc1c186e1144e 0x2f438f80c9001a)) (q (w 0x3c00182bf0e82 0x1d2435e85230a52 0xda064c5210df6 0x266440982490512) (w 0xb2c47082f104ea 0x1484395800d1266 0x1b8400789eb082e 0x17743ad85670c16)))))) (q (q (q (q (q (w 0x3244a380378bc6 0x2f438f8383082e 0x3449982bf0e82 0xc29086fb13d6) (w 0x14a435e8749001e 0xf1c46140bd8a46 0x326280816909ea 0xee42e881610ce9)) (q (w 0xfa406bc0cb0c2e 0xc8c42e832708ce 0x1f440c9849d082a 0xabc2918529057e) (w 0x27ac290872d001a 0x1af428080bd001e 0x5840b940db8e92 0xc9c2338617037a))) (q (q (w 0x1f440c9849d10ba 0x14a422780db057e 0x1cb400682af0a46 0x140405e800f0a42) (w 0x119a06dc7490d7a 0x1ba420a85e101ae 0x208c15f849d02ca 0x1c7c18283930f72)) (q (w 0x148c294850101b6 0x1d2400682af0d7a 0x3c4f585210e5a 0x17643a940d7817a) (w 0x44c0ef80ab0b5e 0x27ac35e8675144e 0x1d0437082cb001e 0x131a06dc52101ae)))) (q (q (q (w 0xcfc256411d8302 0xc9c23388b30ed6 0x12740f48531119e 0x1af429185290326) (w 0x2f43a4800d055e 0x1704370415f81ae 0x14fc308875b02c3 0x14e420a8165052e)) (q (w 0x2f439688d108c2 0x13f429080d70e82 0x1af43a4815f0a06 0x35c0b0874082e7) (w 0x16aa0b0c2970a42 0xc4c018862d011e 0x1b841f683b90312 0x28fc53080e3110e))) (q (q (w 0x27ac35e85230a52 0x35c3a080bd001e 0x5940af84fd0a42 0x1d2429c816101b6) (w 0x105c29f86110eb6 0x3c4f581730e3e 0x35c3a0815f09fa 0xa6c0ac40318a42)) (q (w 0xddc257805903da 0x19d406583350226 0x233c51f83eb060e 0x18d43b585ab078e) (w 0xc425984b50e72 0x3449985230a52 0x2f400789eb0e5a 0x140c29080d70e82))))) (q (q (w 0xc635e874902be 0x24cc3fb823f08c9 0x1dac2d541598e92 0x56425a8739116a) (w 0x36c51f86e10596 0x24cc35e85230a52 0x35c3a080bd001a 0x1d24018852f0a42)) (w 0x3182be 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,18943649122957368540276134029824450600),(1,1094496220117393614),(3,86871888756769),(4,98967590600806),(6,16173719607),(7,14697324599),(8,657604719695413264),(9,16616688727486171559200523809223426057),(11,8377647825138995449960361045000223),(12,117658348617751),(15,14429577351),(17,1085481322133446801),(18,1121530463943221474),(22,128103306305670),(24,114355719331895),(25,64985297241889629805297678),(26,454634856505781752285016908601761049657410),(27,874023450430914115425519722528),(33,1094495120404078731),(35,73451135899176674895995086),(36,936862535705043083),(38,8412728727934975811729),(41,133605092925646),(43,111611974123661),(45,309517350985362219609727647761),(46,74962366929137810728763538),(47,1085496716772851885),(51,122406174417886809864421391),(56,1582191371073917348503010435743750),(60,968388282986668167),(67,932341339932188702),(68,131951059410991),(70,2064508),(71,5903674262249538723979),(83,13825138766),(85,86745039536134485736423450),(89,106394327000142494650777632),(94,13824909367),(95,136905372598441),(96,131948911910951),(100,76473745663672971351793850),(105,616567590700050080421587329231),(106,139104932995279),(107,16979025975),(133,1121528814205796553),(138,136905506594969),(139,716158662817660982),(142,40546382737161797752294232702287544349),(144,8966176086146227085451),(147,1094495119531794579),(149,1121529912308179130),(150,80273610948695),(151,309519165923766780676683456544),(152,75264598415569415199850682),(153,309514329630138465305336471574),(154,10588723865274101784601),(155,9335174031211086225629),(158,837755300987322429),(159,465521373494125413362618785932),(161,623994625993192167345644503196),(163,76472675473257231524511897),(168,10551893412126692392977),(175,16375046199),(179,86871888822305),(180,1139547611231699154),(182,118211594559694),(188,1008893182312103969),(190,56081602846737),(200,5866753748655930482823),(201,136905574187208),(210,8892389103253648261258),(211,1294366),(212,94018043199622),(213,98416089710726),(214,124804368777350),(217,14905419600110310195234),(218,92918531571846),(219,95117554827398),(220,99515601338502),(224,1139547611097325726),(225,123155504037921),(227,2089335797133173826439968242941962),(230,16980582632),(231,123709018448075),(233,71946493676246668789299004826024402958),(234,1621361843598065703),(236,139104932995150),(237,297137347494716231541116469282),(238,37783211921949166198521888),(239,1032515439619671655611281924127),(241,594274089419844137426158207116),(249,8634058125027579117706),(252,72846193315469501341966475),(253,10994736881380184383498),(256,10551830369978246414353),(258,279807093454649707523289243680),(263,517249969260297448407461202620828797698114),(265,129206173802669),(266,7416298266895443984529),(270,34155069282441135797829663),(272,11142342363015744405542),(274,75264524628591471295561904),(275,1878051628255952970),(276,9335169526511544369340),(277,71335294263840300300902575),(285,968361341193633856),(295,1121528812326477993),(299,86441110935733452277014553),(302,9187564032779745624237),(303,62871780292669494613074056),(305,11289920815357093109778),(309,102266662445202),(314,114859759342597481028821024),(315,517249969341432039186687935647780430217282),(317,601676641603635984366515249166),(318,1094498968963571893),(320,815239503753166984),(322,4462655047742850250367179798225035),(327,968389380619354264),(334,16644243513),(337,136349642924089),(344,37782916774041237999403034),(347,1058466322848489614),(350,19647073926784454924361742),(351,139104933011676),(352,12323393359143632035854),(362,851283145185796150),(363,1139535512979595432),(366,66496823744058005491163275),(379,13282196222757367775272),(380,2434136767347830231678982132613144),(383,9187573052624592257192),(385,123314123386405014953541657),(386,136905507078357),(389,136904768290968),(391,1085481323139809415),(400,936862535235281035),(407,20771479611373918284407259527203119136),(408,13724918087124272185396),(412,1053963273782313099),(417,995415378242396298),(418,13577312604388730609711),(421,1630361895557537869),(422,2398346971400487780369),(423,15200626076826045120544),(424,9187564041576040202424),(425,113813212414094),(428,15033679905),(433,1080992018103337110),(436,14508844018487257410486286),(437,8117283551094550700171),(439,68917073721254765286482070),(448,8276094665860160089353458796740640),(457,1026944424327389391),(459,1026937277300465809),(464,123708950970513),(467,1026944424327389329),(468,1085492868750647441),(470,123708548259985),(471,1121528812594897041),(473,38884462527692584542482336373040078880),(475,72543814313632103021019278),(484,1058459725644046478),(490,1139547611231649980),(491,1085492869622636697),(495,15348200029416728420384),(496,9187505484335053996181),(497,10551893420373096783894),(503,118211594018951),(504,12987070831177098764368),(506,9150301215920327696438),(509,14020088505352482938909),(510,129206173704365),(518,5903674260600472608903),(521,34155069282443883503108113),(529,1026944424931451080),(530,1094498419207758029),(533,12081004712),(534,1026942225773822109),(535,2031845),(536,75264192123261402676158496),(538,1139536065151049873),(539,12987070831177367224352),(540,3481903),(543,139103321710749),(547,1135030266232520860),(548,3023201),(549,1121530462063968462),(558,8412728721890346270877),(562,1302574),(563,1917155),(566,118210990121095),(567,125904685858849),(568,1117025214578426056),(569,1058470170803470504),(570,37782879903088132489469969),(572,27506087995559712257204238),(581,9335174029561348661427),(584,9335174022960654942376),(585,131957033337000),(586,4169432591649756012561),(592,27808651491859996669722653),(593,123155906789409),(596,2398324453952106733582),(597,128107131838632),(598,9298240006262598221958),(608,1139539912234213546),(610,1058458625931436205),(614,139104932954300),(616,19647110820264355939172366),(618,66496823744058005826723980),(620,34156139261156903793131568),(622,23878683261842879380979743),(625,131953543487662),(631,12987016787981905428497),(639,2170465435547780508135207559380998),(644,936862535235395729),(645,13577884615420161097782),(647,123155906756641),(660,1753174),(661,14698602707),(662,309520072249192106574746091552),(665,616568195162869804197345689739),(667,139104933011625),(669,309519165923766780675810918429),(674,86871082713121),(675,23879015370789649801011222),(677,981886976972283931),(678,7674777888649368551563),(679,19647258389713345988214801),(680,1139547611231527100),(681,1085492869623152852),(683,1058463574068936843),(687,15089733908562725388294),(688,15089887040847405711394),(689,8412683688093565460615),(691,3547451),(693,40380067302790532244005396149703917703),(694,3547409),(696,1753143),(699,3383583),(702,7932807100959110078600),(703,3547423),(705,11585037196439035723823),(708,139104933011640),(709,940931153109499728499986358304),(711,34154552733070276633559054),(713,3383607),(714,31738103154494604124217358),(715,34155991687194967395319822),(718,711649014735487006),(719,1008927827197239452),(721,3383611),(724,123155906347041),(725,80273610948710),(730,40378910950389088109584995642031472666),(731,981868287690530839),(733,7859141725703172726920),(734,1094498968694907027),(735,15052993570294320398402),(736,11806479192865622130720),(737,1121530461661241528),(738,11585118278274758623261),(739,3481935),(740,1121528812594896912),(742,9799024774),(744,27808651527885493341773846),(745,66497856833785376866967579),(746,3514715),(751,1589814654229102662),(756,1085496716705767594),(757,34156139382775536758947882),(758,279807093823562070999276314638),(759,9335174031210213441708),(760,1445724207648178236),(763,3416427),(764,10551803340134145040406),(767,14020088505352482988077),(769,986405980098650317),(770,132506252443855),(771,76473708761178723988406472),(773,3416445),(774,27808651491856696322809878),(777,3383659),(779,626472924181670083335072374926),(782,95667176218673),(784,8264843959344669401113),(786,8412728729038446862481),(788,8782530966338704681682979587874833),(789,1134992874849968189),(791,309512515282083774287235506198),(792,114363102060679),(793,614091105900283564829848494278),(794,1062978718636040331),(795,1058466322848080019),(797,684627416971264024),(801,1008893188151312417),(811,14362574876),(818,73450656238788712510881960),(832,80273610948662),(834,837749804301860922),(837,981864992377716826),(838,1008886590141939808),(843,1292583126337929242),(844,1134987379708313724),(846,12322934001327489499206),(847,8264925050529462878257),(848,1425454),(854,1026944420837302417),(862,242),(873,16644522042),(884,118211393167510),(898,14631485530),(901,2031830),(902,16913186940),(915,11806479192865622065184),(916,1135030266030686301),(924,1917034),(926,309517351944682983435171766286),(927,10551947470165694996494),(930,133605361377478),(932,248),(937,10551947470165694996502),(938,6420237140058287759494),(940,1058459725644292241),(941,3547457),(942,1589806406348177440),(944,3383599),(946,1080943082252017745),(949,118211460325511),(950,8412728729037641613469),(951,8412670174545636294795),(953,11806425149669892284448),(955,118210788794503),(958,123155906691105),(959,1094477525801844870),(960,123617277192009961460531234),(961,116010960453811),(962,118211527385238),(963,14508844018487257410519054),(965,139104596893867),(967,1139543212648366288),(968,14508844000472858901004302),(969,1139547611231568050),(970,19647258394216945615552526),(972,132506252337312),(973,1753152),(974,3514721),(975,9335137998014275797193),(976,1445708812874547232),(981,1032515441575152628214060523546),(982,3383643),(983,1589821252104241226),(985,3416379),(986,106390084321065885076029457),(990,32342344752912628957028366),(992,3547439),(994,10670784566),(995,1139547611231699122),(996,3383631),(999,968388282987126926),(1002,62871780463815627174445190),(1005,19647110820264355939139598),(1008,3481969),(1010,11806208971939372072977),(1011,19647110820272602746191886),(1018,9298172442926768193692),(1020,4612172457219889520669),(1021,7708172341677700124820318760296474),(1023,96718234826095207838384153),(1025,1058466323049865370),(1028,1085492868750647503),(1030,1058466322848465038),(1031,129207784038539),(1032,1094502817254269082),(1033,14020088508102268911676),(1034,1094495120404332698),(1035,13577366650333239574576),(1036,16710967353),(1038,968389382498762887),(1042,133605361377430),(1044,1094498968963555482),(1045,1058466322915647686),(1046,648548036309671951),(1047,120410617782426),(1049,1292566082363932698),(1050,11806479192865420607517),(1051,13356005721448725102666),(1052,12765709902292852490266),(1056,114363102478471),(1057,1914091971287842864),(1058,118211594535112),(1059,8670956120623587909832),(1060,586850375942205011821372760096),(1061,15906644173),(1062,1139547611231781084),(1066,9298276039463033012434),(1068,986403780672577675),(1070,128107534688406),(1071,995415378779332754),(1072,1441249191900184608),(1075,1292601820317450300),(1078,1445706064028385306),(1084,1002758937318736161087940681743),(1090,15237573604870793191453),(1092,1139536064882999453),(1094,29319845686869884500394006),(1096,1139544311555875029),(1097,73450582456301171074187318),(1098,128107534762190),(1108,8892357580805170086086),(1110,968389379210018962),(1111,282280554205729115229634494482),(1112,113808983597131),(1114,1058460275534192779),(1115,1121529913046376658),(1116,1121529913046393045),(1118,623997044324487280414646984908),(1119,133605092409491),(1121,103916332540050),(1123,1026942225236975816),(1125,1589832797848731696),(1126,936862535436583047),(1127,1094492920844198035),(1128,1026944424864284879),(1129,8892375604000980631728),(1130,1094495120404373705),(1131,118211392749703),(1132,1753142),(1133,1053911039865626678),(1134,115),(1135,29689028747281),(1136,309514329630138468605683433504),(1137,85765531115537),(1138,87),(1140,122407096840658888262115334),(1141,1026944424931295389),(1142,1026944424058880157),(1143,98967590600758),(1144,53329938096153),(1145,5111523776171343925250159546908719),(1146,932356186829086859),(1147,53329938096145),(1148,139102986313901),(1149,1121529913046163637),(1151,7674777865008324853814),(1152,10551947454772330766350),(1154,98416425255046),(1157,1094498968963571890),(1158,8966135553749580988562),(1165,117657945956491),(1166,123151745146919),(1167,1139547611231772898),(1168,37783211917454912755327005),(1172,64),(1173,1687630),(1174,1835104),(1177,1966192),(1178,6678437513345541177480),(1179,14362591262),(1180,214),(1182,1135028616763613340),(1187,12987016787981905813536),(1189,11142306355109513519118),(1192,1013423729169260689),(1193,1121514518809747640),(1194,2040037),(1195,1080977166776803382),(1196,123709756276893),(1198,927828388281180175),(1199,12987016787981637378080),(1200,716156463526002742),(1202,981899631557959818),(1205,702614872478982169),(1207,124806650757288),(1208,1099011914909573335),(1209,133605361377415),(1210,1012654900665982928595003260938),(1211,1058466323049701515),(1212,136903225057464),(1214,8892357563211104788625),(1218,1053944571010342955),(1224,1094502817254269129),(1225,1094495120404390089),(1226,1026944420635943057),(1228,11806425149670160719904),(1230,23878056036510077672480790),(1232,2398328957001978265617),(1233,1080965627274182828),(1235,123709018071193),(1241,1058466322915647623),(1243,123709823328401),(1244,8892357587952934846621),(1246,14508844000472858901004305),(1249,2398346971400487747601),(1252,1121528812259319953),(1255,1179664),(1256,524343),(1258,264946977058585738679398121486),(1260,1523770),(1265,76472675437228434505547921),(1266,23878388113937700028153887),(1269,1785946),(1270,166029410197518),(1271,9335174031210683146397),(1278,1245208),(1280,465519862336850895076083253388),(1282,66800715464475091397607563),(1285,111527207249060129654824974),(1288,981870487519322139),(1290,1094495670428688586),(1295,56825306493165181198278795),(1296,1058460275534078091),(1297,1139544310817661106),(1298,56825306493165181198278796),(1300,5829828728713110102049),(1301,62871558931738411075223692),(1304,1085496716705276043),(1308,73450656270314461604733078),(1311,133605092483219),(1312,1013430326843277515),(1321,12765561280206010277919)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2568061,get4 s2568061 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2568061 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4f4508824b0b69 0x63c13586e1139e 0x24cc1578a3f032a 0x1d0400789eb001a) (w 0x234420a850501ae 0x59439680bd0a06 0x1484018871f08c2 0x148c294815f0e92)) (q (w 0xa343a940db8d7a 0x1d0416580ab03ba 0x57c27e852101ae 0x1b8400789eb0226) (w 0x10540b280db0cea 0xc438f88d108c2 0x140c29080bd0e5a 0xc635e874902be))) (q (q (w 0x105c1be803708a9 0x140c01883930e3e 0x1cb435e874902be 0x1d0400789eb017a) (w 0x273c0be852101ae 0xc41c983970e3e 0x140c05e85210e5a 0x3e35e874902be)) (q (w 0xf52018c18d011d 0x232c22a40378192 0x2f60cd86ac8157 0x40a064c33706ed) (w 0x44400940d78282 0x24413a82d1015a 0x1f94179815702aa 0x1d6c2bf856d0c16)))) (q (q (q (w 0x105c22a85e30bba 0x2182009c061047a 0x12cc2eb84e50eb6 0x106c3fc810d080a) (w 0xef40b640918596 0x2b6302845b0aa6 0x1af206dc2fd03f1 0x264c21140ad815a)) (q (w 0x50617386a0827b 0x7e075801f1199 0x54209ec13d0005 0xdaa0a8c0630582) (w 0x154435e4155850a 0xc1c186850882b3 0x247c35e415f872e 0x5ce48586bc82c3))) (q (q (w 0x1aaa0bec1df0d79 0x27f2031c61f00c6 0xe7c1bb418581a2 0x65627d86bc8317) (w 0x66e00189910845 0x1af20d8c7930d79 0xc4db41bb917e 0x1e6c026c3a1009a)) (q (w 0x5940268936837b 0x5ac0268656838b 0x1c2378165038a 0x5940de84a302ce) (w 0x128c0b3800708de 0x18640b88614800f 0x60c0ba863882d7 0xb2c159416b82d6))))) (q (q (q (q (w 0x64c3a441758226 0x6f613386bc8307 0x1af20e2c5050d79 0x13dc35e41c989e6) (w 0x77e3bf86bc83a3 0x1af20f4c4ed0d79 0x141c35e41f18a02 0x7fe1de86bc83f3)) (q (w 0x1af2101c3bf0d79 0xf1c35e420b8782 0x8c628186bc8433 0x1af211bc2690d79) (w 0x20a435e4243902a 0x94e42a86bc848f 0x1af2130c84d0d79 0x224435e4265884a))) (q (q (w 0x9a645c86bc84cf 0x1af2136c7450d79 0x233c35e4127824e 0x9d646a86bc84e3) (w 0x1af2141c90d0d79 0x9435e427d84fa 0xa1647d86bc804b 0x1af2144c8930d79)) (q (w 0x25cc35e42918f8e 0xa964b886bc8537 0x1af2021c0430d79 0x264c35e42ab9022) (w 0xaee41286bc8567 0x1af2160c3d50d79 0xc1435e42c58b12 0xc1651186bc85df)))) (q (q (q (w 0x1af2191ca390d79 0x285435e40038006 0xe864f786bc86af 0x1af21d2ca3f0d79) (w 0x5a435e43ab8cca 0x4de09b86bc82d3 0x1af21dac7ab0d79 0x17bc35e43bd916e)) (q (w 0xf0629b86bc877f 0x1af2090c1210d79 0x16f435e40d381a6 0x9ee13d86bc8787) (w 0x1af217fc2ff0d79 0x47435e4037806e 0x17602e86bc823b 0x1af2023c0470d79))) (q (q (w 0x4ac35e42bf857e 0x14e02986bc8257 0x1af21e3c56b0d79 0x4c435e413d827a) (w 0x66e0cd86bc8263 0x1af2026c04d0d79 0x45435e4007800e 0xf4e31289b6822b)) (q (w 0x1a9a1eac2d30d4d 0x10d430f43f982f6 0x101e0c78958880b 0x10f41fcc3f90c9d) (w 0x104631e88f10d62 0x6040bf84050d61 0x1044202c6a70d6a 0x10f447b86b08837)))))) (q (q (q (q (q (w 0x1a02212c41b0c9e 0x38c2be808f08da 0x30c340443b8056 0x4fa227c08f042a) (w 0x1afc29889790a92 0x12c04f83270a2a 0x45c227896100e6 0x222421d85290056)) (q (w 0x4ec10a413f8d6a 0x222409f840d01c2 0x12c4b0413b8d6a 0x1ada09fc163013e) (w 0x5e435342158a26 0x109430f813b0877 0x104420d864f087a 0x10d421d413b82ca))) (q (q (w 0x135434044118d6a 0x2540398077022e 0x79429c870a812b 0x58c12c89a301c6) (w 0xea404a82eb13c6 0x40212cc6b5018e 0x258417588f91346 0x31c1d482590232)) (q (w 0x78407d42598d6a 0xb7c170896111de 0x27412c814b06d6 0x4e40c8414b812a) (w 0x12c4b08163022e 0x64204ac0950296 0x12c08b813912c2 0x25604a809f027e)))) (q (q (q (w 0x258434080c301f9 0x25604a807300ee 0x45c4f1814711dd 0x104404a80270052) (w 0x193a04ac13b02ca 0x18f204ac095080a 0x1afa09dc09507f2 0x1ab43584147842a)) (q (w 0x59435a86a7030e 0x25609d80950c7a 0x10fc358413b8a8a 0x187c09d86a70312) (w 0x25430f88e3012a 0xec40c98146812b 0x26dc1d683dd08c2 0x187c0c086b102ca))) (q (q (w 0x1a9c0bd863d02fe 0xf4c0b287f50c9e 0x5fc30f81810d62 0x1a9c0bd863d0d6a) (w 0x118a09dc0950c9e 0x4fc21d40d781ae 0x3ec4b0843a827f 0x4fa0a3c16501f7)) (q (w 0x12c06b81470272 0x35e09d8165013e 0x1a04353840d02f1 0x12c0b281390186) (w 0x12c0b280fb0276 0x16ec1d340fb8276 0x4ec0b286b501f6 0x4fe0b2810281f7))))) (q (q (q (q (w 0x51e10b82e905c9 0xf8429485150d7d 0x5240b1835b01c6 0x52e09d81650d6a) (w 0x52c08c89610201 0x3143538179028e 0x3ec04e8995027e 0x2540b286b501ae)) (q (w 0x1dc34040d78276 0x30c21d80fb80e6 0x1ad409d899501ae 0x5e206bc1650206) (w 0x103434041018d5a 0x258407e80c30272 0x40e09d804b02ca 0x1a9c081899502f1))) (q (q (w 0x1ab2081c13b0d6a 0x4e609d81650d6a 0x289409fc21705c9 0x46404e82e9126a) (w 0x4e40bc896100e6 0x40c09d809502ca 0x3de35380d701ee 0x259426c83fd11b5)) (q (w 0x58c352811b0596 0x1aec0bc82e9011e 0xe5c1d483a711de 0x27c11981e106fa) (w 0x25436086b5013a 0xa0408180d7052e 0x59407b80fd018e 0x3ec080408f8276)))) (q (q (q (w 0x3f406186b5011e 0x1a9c09d816501ee 0x37406180fe811f 0x1a9c156817901f6) (w 0x31e09d8165037e 0x5e407d80dd01fd 0x314512827f0d4e 0x4ec0b280c711de)) (q (w 0x31408b843a818b 0x24c01480270276 0xcb42f640c5811e 0x139435c86bb096a) (w 0x3fa063c21b0426 0x1abc06388ef054e 0x28940a2842d0686 0x30c34d87c50d56))) (q (q (w 0x1cc03e811701ba 0x1a9c0bc80fb00f6 0x1b040b286b5018a 0x9c015813b012a) (w 0x25c04c80590052 0x26422e808f0126 0xac09d81650d6a 0x265409d407b811e)) (q (w 0xd6c051407d8d6a 0x8c44778307042e 0x1ad40e8805d050e 0x12c216885f1186) (w 0x38c4b080dd06d6 0x5e408b816301ea 0x59435a82d50d4e 0xa4013802b0276))))))) (q (q (q (q (q (q (w 0xa603e807b011e 0x58c07a8a1f12c1 0x9c09d8165022e 0x10ec014807b011e) (w 0x1e14475402980fa 0x2364071845f08c2 0x1ad435381890d62 0xa430f813b02ca)) (q (w 0x187a014c0290a8a 0xa431e813911be 0xac47886b08057 0x2f2014c0290c7a) (w 0xc46c402b8d6a 0x63c203845f0eda 0x1db422f405d8d6a 0x15dc3e4815080f7))) (q (q (w 0x1c9c16585f080fb 0x13f40f886c1096a 0x784185408f8052 0x25621480028127) (w 0x25e35a8939015a 0x23b405f848d0615 0x24e204cc39f07ae 0x117c35a876d012a)) (q (w 0x1d2404c8096812b 0xbbc46840978d6a 0x2663a480970d6a 0x24e43748271003d) (w 0x1ad404c88eb08b2 0x7e04a819900ba 0x17cc17a88190a15 0xa43a4807d0b5a)))) (q (q (q (w 0x1a9c125805d0cce 0x1aec00f86ab070e 0x24e4015861f012e 0x133416d86ce803f) (w 0x3429084c90e92 0x1a340bb8010801b 0xae0c386208023 0x27f4015896b0db9)) (q (w 0x5cc05c82ba8057 0x25f4050405d8506 0xe0c1c286bb0c3e 0x177c22a407d8d6a) (w 0x1a9a03ec02900fa 0x14e414b83d503ba 0x109c32786c104a6 0xec03e86b1003e))) (q (q (w 0xc2419286ab0082 0xa6c13682750d02 0xc1c20a832b0566 0x91c2078243105e) (w 0x9f429580290556 0x5cc11b82a509fa 0x25dc35a846700ba 0x8dc295829b0d02)) (q (w 0xa2203ec05d02e6 0x1f402e81290536 0x1a0405b82ba80fb 0xd5c20780450536) (w 0x223433340958a56 0x1a0447f812506fa 0x1ac44018637020a 0xa413a842308ce))))) (q (q (q (q (w 0x105403e852b0d6a 0xaec065829b012a 0x1e3c05986b0812f 0x176c1fd86c1084e) (w 0x12cc2bc85770c16 0x199c32784af0bf2 0x49409080430d4a 0x102c05b868112ee)) (q (w 0xa6c04a84150052 0x225435582bb0196 0x10e295809702da 0x1b4034855f0605) (w 0xd9c1b6845306fe 0x15ec2bb85c70bb6 0x251c1fb820e80d3 0x176c304845508a6))) (q (q (w 0x1d2408586ba80db 0x1b0403687c90d3a 0x1a942fc864f0866 0x1a41f1869b05ce) (w 0xa4354867f0d66 0x32c1848095082a 0xc64355816d092e 0xcac04b826d062a)) (q (w 0x37c31e80a9094a 0x1f40d680e70cce 0xd0448281d109fa 0xa6c15d80430486) (w 0xb3443340698a56 0x1a6c17386a50bf2 0x109c32786c10a8e 0x13f403486b1003e)))) (q (q (q (w 0x241407381d10cce 0x90c1958341035a 0x1f429580290086 0xc2414d8095082a) (w 0x1aac15d80cb04da 0x10e03e8467012e 0x1d6c034c6090b15 0x1f64aa842e80db)) (q (w 0x251a04ac20d03f5 0x28a43464097882a 0x115204cc77d00ea 0x1dbc45440a18f5e) (w 0xc82054c07d01b6 0xdd2059c07d072e 0x1a5a05bc075072e 0x51205cc7530226))) (q (q (w 0x2da022c03b008a 0x65c16e40b780fa 0xf2c17e83168187 0xdf419580a0818b) (w 0x74010863106f6 0x31e29085aa8143 0xe5c2b183210b99 0x24e40ff83e70176)) (q (w 0x210c06040d780fa 0x3060ab87910af6 0x165a04cc0590132 0x19e433d81cb090a) (w 0x16404c86670cea 0x2661be84b30112 0x22449487db034d 0xc1c2e182970efa)))))) (q (q (q (q (q (w 0x2a425781e906ba 0x1f543aa833f101e 0x1640ff86a10116 0x105c11340db80fa) (w 0x55c34c832b0af2 0x1a2c00884910962 0x6d40d681b70d1a 0x36c04380830352)) (q (w 0x2ec1dc80cb0e92 0x24e407280d707ce 0x262008c07d00b2 0xdcc25786a101b6) (w 0xcfc0548083007e 0x2ec06580110372 0xf9c07280d703fe 0xcfc2e640119272))) (q (q (w 0x2ec072801106f6 0x282008c93907ce 0x7343a4403f882e 0x27ac01f808c810f) (w 0x190c1dc892d010e 0xd4c183832701ae 0x1dac0ff83e7003a 0x2ec00880eb1272)) (q (w 0x4649c852b00fa 0x30201fc52b1271 0x26f425a891d071e 0xafc1208061011a) (w 0x1d2449987390d42 0x47c06189cf05ce 0x2a40d380110196 0x3ac49c83e703fe)))) (q (q (q (w 0x13ba04cc0bb000a 0x1ca42bb891d0bb6 0xafc12081570f22 0x273c3a4893300c2) (w 0x28605982e70d42 0x69c01f80cb0132 0x24e41f381ff0152 0x7fc05480a08133)) (q (w 0x24a44e189ce8143 0xdea059c6a10586 0x52402780570072 0xe608f82e70166) (w 0x28401c839704bd 0x32c04c80f301ea 0x7fc0d3803f07ce 0x2ec00280eb1272))) (q (q (w 0x28ac463403980fa 0x1d405b804b032e 0x21a027c07d072e 0xd6c1838443064e) (w 0x15e03e81ff06f2 0x273c49984ef1239 0x15dc04485db0f22 0x16404181570d42)) (q (w 0x7fc054804f00ae 0x7c40c9404f882a 0x111c2cf874900af 0xfc0658039009e) (w 0xf9c0ff80a9034e 0x2ec00280eb1272 0x27642e889ea8073 0x21e20a804f8772))))) (q (q (q (q (w 0xeca044c03f13d5 0x1d2204cc7230d3e 0x26420b808d057e 0x2e419588f50d42) (w 0x105c15f86d48133 0x2da050c6cb0da6 0x28405c80990656 0x7fc05483b90112)) (q (w 0x69c01c8087009e 0x24e41f38011007e 0x28ac18340398196 0x1d405b83370076) (w 0x276201dc07d072e 0xec3be404f801e 0x14075803902ca 0x24e40ff83e70176))) (q (q (w 0x1f440486308073 0x173400e81f28077 0x4401f83e70176 0xdd2008c9390072) (w 0x1f41dd83931482 0xdd40e783468073 0x21e0ff839280eb 0xe603e803900ea)) (q (w 0x2ec01c801d0b99 0xe6008893907ce 0x11e404582e70d09 0xcac2308165033a) (w 0xee441583730d16 0x3ac02c893907ce 0x4401c801d0b3a 0xdc425840758176)))) (q (q (q (w 0x740d481ad00ea 0xde200ec0390176 0x740088039810e 0x7603e893907ce) (w 0x24e400e83e70a99 0x1f40088939010e 0x1d4041803880eb 0x24e41f38011003a)) (q (w 0xe640c1401180fa 0x1f41c983d9073e 0x2ec4d380ec803b 0x11840ad83788073) (w 0x74318803907ce 0x102442f401d8022 0x1d60ff80a88073 0x31a041c01d1259))) (q (q (w 0x2022020c3790082 0x3a41f3804103fe 0x15c403e80110176 0xfd40ec86c08083) (w 0x1e742008457082e 0x1f9423240878baa 0xe8c30f80870b66 0xcf41bc86af06fa)) (q (w 0x3a41f386810102 0x4405d83b906ca 0x80c1a340878656 0x214010803b06a6) (w 0x10404380ed1236 0xee04180110176 0x214010835306a1 0x1f400880bb01da)))))))) (q (q (q (q (q (q (q (w 0x1a0414c863a8083 0x3a41f385350a66 0xec14b829d0082 0x8ea01dc0110176) (w 0xec00883e700ea 0xee01d86a70ae2 0xcfc49c80e90b99 0xee00880bb0076)) (q (w 0x3a4020c0bb0b99 0x11243da40758022 0x7340468085902e 0xe5c19389cf0c3a) (w 0xde403e874906fa 0x24cc0ff830705d6 0xcfc19b873913d6 0xf9c03a8081067a))) (q (q (w 0x1f401d80830022 0xccc1e5403b9272 0xcfc09640758602 0x38c29480e10176) (w 0x1c2a041c0110076 0xb2408e40878a6a 0x193c3528419052e 0x1e6c38280870d62)) (q (w 0xba40ae80450a46 0xf2c1a383db07b2 0x1d401c8529003a 0x2ec008803b01c6) (w 0xcf409640398106 0x38c07085290072 0xe600880bb0076 0x2ec1f380210189)))) (q (q (q (w 0x2041bd4021807e 0x8600880390042 0x8402080e91271 0x3a42b840218022) (w 0x8401480110082 0x231c1ed80448073 0x70c015839d02be 0xf9c1bd837906a6)) (q (w 0x840b2801d1236 0x1f400880390102 0x740718570803b 0x4601080290022) (w 0x273c046838f0109 0x24b4499873913d6 0x1445028148803b 0xae24785388043))) (q (q (w 0xdba01cc07d060d 0x1f41c9403b80fa 0x11603e88bc8083 0xe9a028c07d1111) (w 0x1f4404407580fa 0x21603e88d28107 0xc8a043c07d0c0d 0x1f41d4408980fa)) (q (w 0x28603e83aa8133 0xd42054c07d0285 0x1f41eb40b380fa 0x2e603e8396816f) (w 0x89205dc07d077d 0x1f406940c180fa 0x31603e86168187 0x18ca05ec07d0179))))) (q (q (q (q (w 0x1f446840c780fa 0x11e03e804681a7 0x2b206bc07d078d 0x1f40cd40ad80fa) (w 0x13603e804c81b7 0x4f206ec07d0261 0x1f44dc40e180fa 0x1ee03e807a81cb)) (q (w 0x223203ec78105e1 0xe2073c3eb0196 0x148437740eb8462 0x3ce10183bc81db) (w 0x39e20a837d01cd 0x116a076c0ed0d51 0xcd401c40f58006 0x3b4066897481ef))) (q (q (w 0x1d603a845a81f7 0x139207ec003057d 0x4d412b40ff8132 0xe8c03c410182e2) (w 0x40e419815280f3 0x18fc311816f0cd1 0x1d74277410b82d6 0x21e40a941178312)) (q (w 0x74208ec0ed02ae 0x2e4510411f8462 0x105c3d085c08243 0x4b60cc807a824b) (w 0x13fa098c0df07d5 0x3b42df413581da 0x4ee07682768273 0x23a201ac0ed0069)))) (q (q (q (w 0x3b40e3413d81da 0x516076832e8287 0x83a033c0ed00cd 0x3b40e9414781da) (w 0x52e07683028293 0xbe200bc0ed002d 0x3b4038415181da 0x56e076838080e3)) (q (w 0x18a2009c0ed0025 0xb9c01140ed81da 0x396072845e8047 0x187a023c39f008d) (w 0x57635d86b109de 0x57e19e82431271 0xf42ab804f0085 0x24e201ec15f0252))) (q (q (w 0x5ae233805d80ba 0xf60af8129007a 0xe5425e86350349 0x282c2ca84da8253) (w 0x75c10488ae82bf 0x5c60a5843682df 0x5de0e683c106c5 0x76a0bcc96f08e5)) (q (w 0xbd44af8273063e 0x5ee2d685db05e6 0x7420bfc4bd0071 0xa20c0c1bd038a) (w 0xd7c04e4183809e 0x2f408540a5814a 0x552085c50f02ce 0xc22f41558232)))))) (q (q (q (q (q (w 0x7fc08f407b80f6 0x61e00883e882cf 0x1a820c4c6e9061a 0x37c0dd407f80fe) (w 0x1c4ac807a81bf 0x60c174835902ca 0x1a14007868080f7 0x794255418f85d2)) (q (w 0x1540528431013e 0xc4436080dd082e 0x1ec1f682bf0036 0x46c46b80030d4e) (w 0x1dc0c680e902c6 0x3c49689eb0e92 0x3a40b1811b05d2 0x27640c78077031a))) (q (q (w 0x55200dc3a505d2 0x280409f8051060a 0x2c0c684e304d6 0xc4071804b0232) (w 0x14e40f3830a8017 0x24c4bc402d805a 0x27404f800b064e 0xba40c68749005a)) (q (w 0x12c039800505d6 0x2e00d803101c6 0x27c12a84df0615 0x2c3a4802d013a) (w 0x12c0398005031a 0x1600d803101c6 0x3aa005c2c705e5 0x93c350401b866a)))) (q (q (q (w 0xc612684e4805b 0x136a025c51f0b51 0x1152028c38302f6 0x56a039c37f083e) (w 0xa7c2b080778296 0x17cc028409380e6 0x5ca005c5ad0016 0x1a4a028c1ab035a)) (q (w 0x128204ec1a10442 0x92c08b40a58832 0x114c18d814681c7 0x7c35840eb88aa) (w 0x2e43e78038822f 0x31c18680868233 0x31e23382670106 0x46e25d879f08e1))) (q (q (w 0x6ac0fc830f010d 0x6aa043c1950392 0x209fc1950672 0x266413782450492) (w 0x1ecc2d681750e4e 0x1d4c08185790aee 0x608982cb0c5e 0x170439380af02dd)) (q (w 0x1ecc2d68175056a 0x44c16585790aee 0x3de18680f6815f 0x1832081c6e90071) (w 0x4ce20b81331162 0x2241bb83350075 0x1f044f681488077 0x51e20a82be8113))))) (q (q (q (q (w 0x139c25e848d01b9 0x8fc0af414b89ca 0x94404c814a82ab 0x234031827a82b7) (w 0x3f40ad89eb001e 0xbb44ec893900a6 0xf7a007c749029a 0x234165841702fa)) (q (w 0xc15f892b1266 0x3c4f589d91272 0x1eb4036400f8e92 0xcb420b88390bae) (w 0x44c39c892b011a 0x119c001803713b2 0x1d2400789eb1272 0x7c4225400f925a))) (q (q (w 0x10c49c40378a56 0x1b6118853480c7 0x10da089c1170c9d 0xe2430585db0276) (w 0x45e2bc85770716 0x203401c80d7062d 0x12340bf40d7856e 0xc340c38102829b)) (q (w 0x7fc01c41038072 0x640adc18907d6 0x11c07a41638196 0x3d61e28130808f) (w 0x125412080651295 0xa443c1816880cb 0x22e10f808a8263 0x1a820b7c21f05d9)))) (q (q (q (w 0x8b4350417b845e 0x61e10f87d482ff 0x1a820c6c7590d41 0x87c0f1418f92a2) (w 0x65611586a08323 0x1a82011c0230d41 0x1ec29440318062 0x66e24680388333)) (q (w 0xde15f80370005 0x1dda0d0c12b0205 0x65427241a58626 0x65625e8395066a) (w 0x1a2018c4bf0061 0x302034c5a30b5a 0x35c423817f05fa 0x30623281290186))) (q (q (w 0x1b6036819b0a71 0x494050837d0061 0x45403682970552 0x9ec02c813280db) (w 0x3fc0a684e68143 0x6c17f40d78132 0x122c098401b804a 0x25c13040258522)) (q (w 0x8142d984b30f3a 0x212426640979332 0x25e04b82c30582 0xb12071c14701c5) (w 0x3fe148813104f2 0x49604186030089 0x39c098c01102ed 0x10c15f854b018a))))))) (q (q (q (q (q (q (w 0x119c33386b11272 0x3163a4804f01fe 0x187c07182970589 0x1a9c3a480c500fe) (w 0x31602786b10d76 0x17740ae818d02b5 0x28420b817d0196 0x1ac449c80430d5e)) (q (w 0x31436082cb0cce 0x38e02786a70d4a 0x1c40ba80b514a5 0x7dc00a85670f5a) (w 0xac439f86110c12 0x105c02d80af1026 0x12d4357854b0266 0x38c23386b900ba))) (q (q (w 0x1acc33f88dd06ca 0xb2c33386b10d76 0x1a9c35280c50d82 0x10c3574015809e) (w 0x92c1c7893911c2 0x1b0400a807f0c3e 0x1a9435d86b1018a 0x56232804f0d4e)) (q (w 0x5202ec4650ccd 0x1b0200ac04f0052 0x1abc02b80cb0002 0x125c02181890076) (w 0x12ba000c6bb0d66 0x419a884b02f6 0x146449c818901ba 0x1adc35286a70e92)))) (q (q (q (w 0x13c02e804f002a 0x63a000c04f0052 0x27ac3fc861f0656 0x1b0425a805b02d6) (w 0x119c3a4810701fe 0x1aec35c801f0c9e 0x5400086a70d4a 0x60c027805d009e)) (q (w 0x1b400c80a08003 0x1ac40d080c10d5e 0x76436086a50d4e 0x199c3a48365032a) (w 0x23ba00ac04f0002 0x11840cf81150062 0x541cf801f005a 0x13c00087490046))) (q (q (w 0x10c092401588ca 0x16c082854b048e 0x8c30f80ff0d82 0x1a9435380010e92) (w 0x5402784670d72 0x242000c04f00ba 0x7c0c5864f0656 0x82c08f4015873e)) (q (w 0x13c01480008047 0x2ea016c16f0003 0xc615f84450742 0x564220878b05c5) (w 0xafc09580310982 0x17aa018c74903e2 0x8fc110847b08fa 0x15e09d84528077))))) (q (q (q (q (w 0xe2c1c4879d0c16 0x135c05585fb0bea 0x474058840280b7 0x4f403385770f5a) (w 0xd3c02b405d80d6 0xafa02bc5db0c12 0x13c353406790be 0x20409083b680d7)) (q (w 0x8640c0406d867e 0x1fe07488d680e3 0xc403680710d01 0x13c0958043057e) (w 0xc6016874900fe 0xdf445a83a50b99 0x1fc01886c111c2 0x24e411f80430d5e))) (q (q (w 0x13c35286b10d76 0xc6035802d0002 0x1ae40a280250d81 0x1a9435986b10d76) (w 0x1d24000804f0d4e 0x682012c03108ce 0xc63a489390252 0x1b63a4846701fd)) (q (w 0x59c02280830191 0x105c034858304b6 0x1ae4040803d0d5e 0x1a02048c6c10596) (w 0x24e403f8091074a 0x1a94358803100da 0xb4000804f0d4e 0x22d2012c749004a)))) (q (q (q (w 0x1fc1d285cd0082 0x94016893905de 0x6240c940318e92 0x1ae411f808f1272) (w 0x13c35386a50d76 0x601887490002 0x1a0436080810029 0x1fc1d281d90d5e)) (q (w 0x1a9c35289390086 0xb43a48365009e 0x13c0148001004a 0x3e031800e8003) (w 0x402786a70cce 0x25c360401588ca 0x8fc357874911c2 0x1a9435589570086))) (q (q (w 0x54000804f0d4e 0x1e6a016c70b004b 0x40534031804a 0xfcc1f2803480db) (w 0x12dc3ce895f07e2 0x1c9c3e482050b66 0x514470800b0596 0x1c34367868f0e56)) (q (w 0x1b41c180970a3e 0xb42928031047e 0x1aec00a80250a52 0x2e02786b1009e) (w 0x1d200ac04f00c5 0x187c49c82ef0006 0x193c1648413004b 0x7c35587490a96)))))) (q (q (q (q (q (w 0x1a9c35286670d76 0x54000800b009e 0x194012402d88ca 0x16b43b080150e92) (w 0x1adc32782c91332 0x1a9435d801f0d56 0x4005804f0d4e 0x5b422d400b805a)) (q (w 0xa400540258a56 0x13c007400b809e 0x11a007c06b0002 0x2c0008939002a) (w 0x674026400f801e 0x4dc15f402d9272 0x13c00786668063 0xd60398076801f))) (q (q (w 0x66400380e50095 0x1e005800f02ca 0x14479400f88ca 0x1a9c3a48007006e) (w 0x1ac400086ab0d4a 0x3c02780150d5e 0xdf40a540059272 0x177439384550466)) (q (w 0x171412d83b50b5e 0x24e401b86c100d2 0xb243a4800b0002 0x1ac420c80290d4e) (w 0x1a9400a86af021a 0x3e02780050c9e 0xcb4052898508c9 0x54357800f0d72)))) (q (q (q (w 0x1c35880050c9e 0x435586a50d4e 0x11c49c4005809e 0x5400580050002) (w 0x1603381688003 0x2003c2af0001 0x7f4000400b8282 0x560ef8000801f)) (q (w 0x7ea014c1230001 0x1c131404b800e 0x13e1748000809b 0x2032c2b90001) (w 0xb640004067846e 0x1ae093800080d3 0x2036c8590001 0x25dc0004073850a))) (q (q (w 0x1de262800080eb 0x203fc2d70001 0x1c04a40018786 0x1ee03d8938800f) (w 0x193c36082d305e5 0x2112040c6a7003e 0x62047c52b12a6 0x124a00cc0cb0576)) (q (w 0x3e4147409183d6 0x5cc04780e108c2 0x96012852b0576 0x1a1a015c2a90055) (w 0x1f204ac1a3013a 0xd411a82390126 0x24e2d685db00fb 0xce037832d0065))))) (q (q (q (q (w 0x11a423583450e61 0x276210853a812f 0x2863a480371271 0x29632082990d55) (w 0x16b42bb83e31255 0x5c01a40a78ee6 0x23449689fd002f 0x1e742d6823f1256)) (q (w 0x25c0d387730b66 0x16c43b087e1012a 0x28449487730b5a 0x256499850f0016) (w 0x24b435b895702bd 0x24cc11f806f13ca 0x199a04bc0a50016 0x25c057c6390532))) (q (q (w 0x25628780951252 0x1ac431e807d0d81 0x1cac049407d8d66 0x1484046892d13fa) (w 0x16b42ed89ed00fa 0xf8c2bd85770872 0x187a03ec06f0fb6 0x2c119823d01ae)) (q (w 0x16b42f18016812f 0x1acc04b82f50112 0x27f402980d10cfe 0x1f43a4808d125a) (w 0x69c495800b00de 0x3c43c08794802f 0x105c2f18453006a 0x10c04b89eb0112)))) (q (q (q (w 0xa64150867f0d66 0x1bc046892d13fa 0x14c05782a30016 0x143c04a8017014a) (w 0x5e49c80a11252 0x1b0400f88350c9d 0x2b406d8084806b 0x29c3ed89330466)) (q (w 0x22142d640858016 0xd44f583b90c9e 0x61400c83eb003e 0x24e402980850196) (w 0x24ac005806f011a 0x69c00b89290142 0x193c1dc89208033 0x27ac00f84fd112a))) (q (q (w 0x23c14c85350a72 0x284046893913fa 0x24a400c82a3052e 0x24a400c80af002e) (w 0xdc3a4401780f6 0xa64068807c8033 0x11fc049899c806f 0x1f61f185470aee)) (q (w 0xcb403e80cb0065 0x10c35b89eb082e 0x27f401b867f0d66 0x2c39c808d125a) (w 0x143c00b80191256 0xce0d389391252 0x26844e780bd0c55 0x61414c85210202))))))))) (q (q (q (q (q (q (q (w 0x1cf432740378016 0x1b04021801f0d5e 0x2c03780370d72 0x27f400c89291256) (w 0x1ec49c8033002e 0x6c200bc04f034e 0x5c3a48131051e 0xddc07b83788033)) (q (w 0xde00c89388067 0x1e3c08d801110b9 0xc12008c4bb08e2 0xe6c041822900ca) (w 0xdc49c80d50022 0xfbc00a4011802e 0xf42958173010e 0x404181c1018e))) (q (q (w 0x5c00c846704ce 0x2072008c9390022 0x1ac25689390a56 0x5c01e80110676) (w 0x14ac00088ac8033 0x642338939006f 0x6e40da81788033 0x30c02f806b1366)) (q (w 0x49201ec03d0676 0xf423380f3006e 0x6600880170032 0xde0ff828f02cd) (w 0x18b401ec3c90232 0xa6425489a100b2 0x10e4fe800b0a42 0x1f6c30f80590079)))) (q (q (q (w 0x5c202fc00b1342 0x15dc3c085e3069e 0x8fc0ab87950292 0x16401e882c80cb) (w 0xb4c089403d8016 0xa8401e879500ca 0x10c33f86b300be 0x8fc04689fd13d6)) (q (w 0x1c111406b8016 0x4f43b083450b1a 0x13442d6847b0222 0x1f611f82f50b1e) (w 0x67c02482190959 0x1fd40b183eb0ed6 0x1ac41778041003e 0x17f403e80f1086e))) (q (q (w 0x1adc01e81490bc6 0x33c068867f0d66 0x32c2db808d13fa 0x125c00c801100d6) (w 0x24a4499823f002e 0x132024c1a70016 0x75417b8295035e 0x43c2cd85e7063a)) (q (w 0x54c08e8817068a 0x16c42bb85930fc2 0xa643ff868f0b5a 0x8fc46e80d10a42) (w 0x4ba026c4b50016 0x6cc41b82cf07fe 0xd140f784770912 0x1f840a9811d0076))))) (q (q (q (q (w 0x16c42bb87610c26 0x15a035c4b50b5a 0x19402d805d090e 0xb4435881b3082e) (w 0xbcc04082a1053e 0x8fc46e806b05ea 0x1acc33f84b50016 0xe4420e87fa80cb)) (q (w 0x4e4030814f059e 0xd2c3f381350b96 0x11dc23d848901f6 0x205c1a281f5090e) (w 0x184c30587e10076 0x16bc2d887610f5a 0x12d411f82f50b5a 0xd12035c0cd019e))) (q (q (w 0x17dc2f9849f08ee 0x4d401d85910ec2 0x33403582a1053e 0x1acc35b8065019e) (w 0x27ac25a804d0cfe 0xd9439c808d13fa 0x1240d3800b002e 0x4449489391266)) (q (w 0x2201dc0190a4a 0xebc4774049875e 0x25ba026c07304d2 0x4038802304ba) (w 0x10c2d580150466 0x272403c85211462 0xa644d089cf0746 0x600589fd01a2)))) (q (q (q (w 0x119c03982690091 0x26844e789c90002 0x2c29080d10532 0xcc4075400193fa) (w 0x1ac41e68601082e 0x8e404b82cf0f02 0x2c02f82f1006a 0x1acc33f84d30a4a)) (q (w 0x15e4305849711ba 0x55c2bb85db0b5a 0x9c44564023807a 0x7b42f480390166) (w 0x2c0118369052e 0x8e01b8097007a 0x1c02584170bfd 0x1d8400f82230d62))) (q (q (w 0x4f42d6864f0b1a 0x134417a81110212 0x1acc04486110cfe 0x67c04d80a8800f) (w 0x10dc358801f0f32 0x8c067800701e2 0xcc04b80890bc6 0x20c0058497007a)) (q (w 0x27ac4fe808d006e 0x4400c80010d66 0x1e00b803b1252 0x1ac2011c9c90099) (w 0x16b4040803582e2 0x270c2bb82a10f02 0x1acc33f82011342 0x7c01a4039847a)))))) (q (q (q (q (q (w 0x44408480fb0c9e 0x4d201ac6b30cfe 0x13443c382730542 0x33c06680350a9e) (w 0x3b411e85e30072 0xd2401189cf105a 0x1c23386b9008a 0x27ac000867f0d66)) (q (w 0x44005808d13fa 0xdc494803b0032 0x1d2449c81a7002e 0x2232000c04f0216) (w 0x1e20b8153022e 0x2ec03f84c30999 0x4600081150782 0x14200bc3290121))) (q (q (w 0xa6c29580f500ea 0x2fc47740198002 0x24e201ac3af0132 0x440b040198032) (w 0xde10e892a8023 0xe6499800b13a2 0x257435b895702a9 0x24b401c86a70d56)) (q (w 0xe60d3800b1266 0x210431a857d0b99 0xdf43b284b30c56 0x8fc055805b0a5a) (w 0x27ac370872b082e 0x2c292808d0a42 0x237408183351266 0x15f4340403b8002)))) (q (q (q (w 0x210431a861f0c9e 0xdf41c784b305a6 0x8fc055805b0a5a 0x27ac35986a7082e) (w 0x64496803b011a 0x24cc008800b0a4a 0x120c17d819309fa 0x5e41548539002e)) (q (w 0x40c19a811500ee 0x401c88dd05de 0xa2c3ed40179272 0x5c3a440398f22) (w 0xee0088748802f 0x148411e85c90011 0x454015800b09ba 0xe14009403d8002))) (q (q (w 0x19fc3598035139e 0x24ac0298115007a 0x24e449689eb011a 0xec000800b1252) (w 0x59a01ac019002e 0x694081833f002a 0x3c25f85e9095e 0x454215800f8002)) (q (w 0x401a89390056 0x5e3a481a7002e 0xd600580371265 0xd840ce86350115) (w 0x40c3fa80330ed6 0xd4096804101a6 0x4008800b05de 0x6c007896e8067))))) (q (q (q (q (w 0x2b40158047127a 0x4408a8033016e 0x5c00c89390002 0xec4177400f9252) (w 0x187c0ce87f508c2 0x193c08482d30a9e 0x3c35786c1003e 0x2c00c80111252)) (q (w 0x3e3a480170002 0x69a008c0df0001 0x14a2007c07b001e 0x5e06580d90576) (w 0x66233803f02d1 0x4fc03683550899 0x14ac07a8173002a 0x24e407980010536))) (q (q (w 0x24aa00ac01908ce 0xc2419581030a8e 0x14ac1368243105e 0x24e423380f30016) (w 0x3c00a8029002e 0x4c407e401580c6 0xa440b48067000a 0x9c01085cc802f)) (q (w 0x644051809f0422 0xe40038059020a 0x2374499823f0022 0x15400081970016) (w 0xee40a7886c800f 0xa341f587e70ee6 0xb0c00380cb0526 0x197c09781030172)))) (q (q (q (w 0x27420b892b0e56 0x23426e8521096a 0x1ce449689eb003a 0x2c4998269047e) (w 0x149423380171252 0x1e00780151272 0x36039800d0175 0x18ac084834d0b91)) (q (w 0x273a00cc00b0cbe 0x1bc23a89d50ba6 0x400580031256 0xe03489eb082e) (w 0x18400dc2bd0071 0x9741d78233139e 0x2400c80030106 0x24b44f5808d0a42))) (q (q (w 0xac13489290e72 0x34039800b0002 0x540078467000e 0x1744a540079272) (w 0x122402b81b30ec2 0x16c16782d1090e 0x1b0420b84b5025e 0x237435d8017047e)) (q (w 0x1abc359867f0a4a 0x3f2004c6b70016 0xa4403380050382 0xc3de864e800b) (w 0x1abc005895d0d56 0x50c24040039272 0x1004167810f0932 0xf441e785430806))))))) (q (q (q (w 0x120c21b81510276 0x178c2f28611071a 0x138401783090bae 0x1a040c380ed0026) (w 0x1dac30f83490996 0xc01181030106 0xac13488ef040e 0x105c49c88e50022)) (q (w 0x1cc00480050d82 0x1ae435784670d6e 0x19fc35986a70d62 0x3bc0058015000e) (w 0x2374292800f0002 0xe1ac8749034e 0xc415f8427002d 0xc00784670e92))) (q (q (w 0xc0168000800b 0x99408180248003 0x119c001893901e6 0x15dc4804007801e) (w 0x7c040864f0b5a 0x27ac030823d0036 0x44948007139e 0x1d2400580050006)) (w 0x27807b034e 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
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
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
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
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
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
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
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
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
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
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h59 h91 h95 h96 h97 h108 h115 h125 h128
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2568061 := ⟨⟨⟨⟨⟨(R u1 Z12 1),Z1069,(R (R Z2297 u47 47) u61 61),Z3849⟩,⟨Z341,(R u82 Z1328 82),(R Z2617 u55 55),(R Z3984 u91 91)⟩,⟨(R Z616 u108 108),(R u98 Z1739 98),Z2992,Z4112⟩,⟨Z793,Z2016,Z3488,Z793⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1151 u31 31) u55 55),Z2345,Z3902⟩,⟨Z402,Z1411,(R (R Z2724 u55 55) u61 61),(R Z4028 u115 115)⟩,⟨Z653,(R u98 Z1826 98),(R u63 (R u59 Z3036 59) 63),Z4136⟩,⟨(R u18 (R u1 Z833 1) 18),Z2046,Z3582,(R u18 (R u1 Z833 1) 18)⟩⟩,⟨⟨(R u65 Z233 65),Z1192,Z2375,Z3928⟩,⟨Z460,(R Z1498 u125 125),Z2787,(R Z4049 u91 91)⟩,⟨Z715,Z1898,(R (R Z3199 u61 61) u64 64),(R Z4157 u115 115)⟩,⟨(R u82 Z912 82),Z2100,Z3661,(R u82 Z912 82)⟩⟩,⟨⟨Z308,Z1259,(R (R (R Z2486 u108 108) u111 111) u128 128),Z3956⟩,⟨Z543,Z1546,(R (R Z2906 u119 119) u128 128),(R (R Z4073 u96 96) u115 115)⟩,⟨(R u95 Z767 95),(R u98 Z1948 98),Z3328,(R u95 Z767 95)⟩,⟨(R u82 Z1007 82),(R u98 Z2163 98),Z3763,(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u18 Z1077 18),Z2307,Z3873⟩,⟨Z346,(R u59 Z1345 59),Z2654,(R Z3988 u96 96)⟩,⟨Z622,Z1746,Z3003,Z4120⟩,⟨Z797,Z2025,Z3496,Z797⟩⟩,⟨⟨Z184,(R u95 Z1157 95),Z2359,Z3909⟩,⟨Z406,Z1440,Z2736,(R Z4036 u91 91)⟩,⟨Z664,(R u98 Z1841 98),(R u59 Z3074 59),Z4140⟩,⟨(R u82 (R u65 Z862 65) 82),Z2053,Z3596,(R u82 (R u65 Z862 65) 82)⟩⟩,⟨⟨Z244,Z1200,Z2379,(R Z3934 u115 115)⟩,⟨(R Z509 u66 66),Z1503,Z2794,Z4055⟩,⟨Z721,Z1905,Z3222,Z721⟩,⟨Z934,Z2109,Z3686,Z934⟩⟩,⟨⟨Z315,Z1280,(R u34 (R u18 Z2557 18) 34),(R Z3966 u96 96)⟩,⟨Z556,(R u127 (R u95 Z1595 95) 127),Z2912,(R Z4077 u96 96)⟩,⟨Z779,(R (R Z1982 u47 47) u55 55),Z3341,Z779⟩,⟨(R u82 Z1011 82),(R (R (R Z2217 u108 108) u111 111) u123 123),Z3800,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u82 Z1103 82),(R (R Z2326 u111 111) u125 125),Z3879⟩,⟨Z378,(R u59 Z1357 59),Z2693,(R Z4006 u115 115)⟩,⟨Z633,Z1781,(R u63 (R u59 Z3019 59) 63),Z4126⟩,⟨Z808,Z2033,Z3538,Z808⟩⟩,⟨⟨(R u1 Z195 1),(R Z1178 u119 119),Z2364,Z3914⟩,⟨(R u1 Z421 1),(R (R Z1469 u31 31) u61 61),(R (R Z2752 u119 119) u125 125),(R Z4041 u91 91)⟩,⟨Z692,Z1877,(R (R (R Z3118 u108 108) u123 123) u128 128),Z4145⟩,⟨(R u18 Z894 18),Z2057,Z3617,(R u18 Z894 18)⟩⟩,⟨⟨Z282,Z1218,(R (R Z2456 u47 47) u64 64),Z3945⟩,⟨Z518,Z1515,Z2805,Z4060⟩,⟨(R Z746 u47 47),(R u34 Z1922 34),(R (R Z3226 u125 125) u128 128),(R Z746 u47 47)⟩,⟨(R (R Z967 u91 91) u115 115),(R u34 Z2131 34),Z3735,(R (R Z967 u91 91) u115 115)⟩⟩,⟨⟨Z323,(R u18 Z1297 18),(R u98 (R u82 Z2583 82) 98),Z3972⟩,⟨Z575,(R (R Z1629 u31 31) u64 64),Z2958,Z4093⟩,⟨Z783,Z1988,Z3445,Z783⟩,⟨Z1032,Z2224,Z3816,Z1032⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1115 82),Z2333,Z3897⟩,⟨Z386,Z1400,Z2706,Z4016⟩,⟨Z646,Z1799,(R u63 (R u59 Z3029 59) 63),Z4131⟩,⟨Z816,Z2042,Z3553,Z816⟩⟩,⟨⟨(R u65 Z221 65),Z1187,Z2369,Z3919⟩,⟨(R u65 Z446 65),(R u95 Z1474 95),Z2776,(R Z4045 u91 91)⟩,⟨Z702,Z1887,(R (R (R Z3122 u108 108) u123 123) u128 128),(R Z4153 u115 115)⟩,⟨(R u82 Z903 82),Z2064,Z3632,(R u82 Z903 82)⟩⟩,⟨⟨Z300,(R Z1230 u96 96),Z2476,Z3951⟩,⟨Z531,Z1534,(R (R Z2883 u55 55) u64 64),(R Z4068 u96 96)⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1938 98),Z3319,(R (R Z750 u31 31) u47 47)⟩,⟨(R u18 Z984 18),(R u98 Z2151 98),Z3756,(R u18 Z984 18)⟩⟩,⟨⟨Z333,(R u82 Z1316 82),(R u59 Z2602 59),Z3977⟩,⟨Z597,(R u34 (R Z1729 u2 2) 34),(R Z2962 u123 123),Z4107⟩,⟨Z787,(R (R Z2009 u111 111) u119 119),Z3462,Z787⟩,⟨Z1046,Z2241,Z3830,Z1046⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z1070,(R (R Z2299 u47 47) u61 61),Z3854⟩,⟨Z342,(R u82 Z1329 82),Z2647,Z3985⟩,⟨(R Z617 u108 108),(R u98 Z1740 98),Z2994,Z4113⟩,⟨Z794,Z2019,Z3489,Z794⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1153 u31 31) u55 55),Z2356,(R Z3903 u96 96)⟩,⟨Z403,Z1413,(R (R Z2726 u55 55) u61 61),Z4030⟩,⟨Z654,(R u98 Z1828 98),(R u63 (R u59 Z3037 59) 63),Z4137⟩,⟨(R u18 (R u1 Z836 1) 18),Z2047,Z3589,(R u18 (R u1 Z836 1) 18)⟩⟩,⟨⟨(R u65 Z237 65),Z1196,Z2376,Z3929⟩,⟨Z486,Z1500,Z2788,(R Z4050 u96 96)⟩,⟨Z718,(R Z1900 u97 97),(R (R Z3200 u61 61) u64 64),Z4161⟩,⟨(R u82 Z914 82),Z2102,Z3680,(R u82 Z914 82)⟩⟩,⟨⟨Z309,Z1260,(R (R Z2487 u108 108) u128 128),Z3960⟩,⟨Z545,(R Z1547 u96 96),(R (R Z2907 u119 119) u128 128),(R Z4074 u96 96)⟩,⟨(R Z772 u111 111),(R u98 Z1949 98),Z3335,(R Z772 u111 111)⟩,⟨(R u82 Z1008 82),Z2170,Z3764,(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u18 Z1081 18),Z2311,Z3874⟩,⟨Z347,(R u59 Z1350 59),Z2671,Z3998⟩,⟨Z625,Z1763,Z3004,Z4122⟩,⟨Z804,Z2028,Z3521,Z804⟩⟩,⟨⟨Z185,Z1158,Z2361,Z3911⟩,⟨(R u1 Z408 1),(R (R Z1441 u91 91) u96 96),(R (R Z2747 u119 119) u125 125),(R Z4038 u91 91)⟩,⟨Z665,Z1852,(R u59 Z3075 59),(R Z4141 u115 115)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2054,Z3613,(R u82 (R u65 Z864 65) 82)⟩⟩,⟨⟨Z275,Z1202,Z2380,Z3938⟩,⟨Z512,Z1504,Z2795,Z4056⟩,⟨Z723,(R u34 Z1906 34),Z3223,Z723⟩,⟨Z935,(R Z2112 u97 97),Z3696,Z935⟩⟩,⟨⟨Z317,(R Z1282 u91 91),(R u34 (R u18 Z2560 18) 34),Z3969⟩,⟨(R Z559 u91 91),(R u127 (R u95 Z1599 95) 127),(R u59 Z2916 59),(R Z4078 u96 96)⟩,⟨Z780,(R (R Z1983 u47 47) u55 55),Z3385,Z780⟩,⟨(R u82 Z1012 82),(R (R (R Z2219 u108 108) u111 111) u123 123),Z3801,(R u82 Z1012 82)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),(R u82 Z1107 82),(R (R Z2328 u111 111) u125 125),Z3881⟩,⟨Z380,(R u59 Z1361 59),(R Z2696 u115 115),Z4009⟩,⟨Z634,Z1790,(R u63 (R u59 Z3023 59) 63),(R Z4127 u115 115)⟩,⟨Z810,Z2039,Z3540,Z810⟩⟩,⟨⟨(R u1 Z205 1),Z1182,Z2365,Z3916⟩,⟨(R u1 Z424 1),(R (R Z1470 u31 31) u61 61),Z2753,(R Z4042 u91 91)⟩,⟨Z694,Z1880,(R (R Z3119 u123 123) u128 128),Z4148⟩,⟨(R u18 (R Z900 u2 2) 18),Z2058,Z3618,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨Z287,Z1224,(R (R Z2458 u47 47) u64 64),(R Z3946 u96 96)⟩,⟨Z519,Z1516,Z2859,Z4063⟩,⟨(R (R Z747 u31 31) u47 47),(R u98 Z1932 98),(R (R Z3227 u125 125) u128 128),(R (R Z747 u31 31) u47 47)⟩,⟨(R u18 Z972 18),(R u34 Z2134 34),Z3738,(R u18 Z972 18)⟩⟩,⟨⟨Z328,(R u18 Z1299 18),(R u98 (R u82 Z2586 82) 98),Z3974⟩,⟨Z592,(R (R Z1630 u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z4104⟩,⟨Z784,(R (R Z2005 u111 111) u119 119),Z3456,Z784⟩,⟨Z1038,Z2228,Z3826,Z1038⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u82 Z1120 82),Z2339,Z3899⟩,⟨Z387,Z1401,Z2710,(R Z4017 u91 91)⟩,⟨Z648,(R u34 Z1810 34),(R u63 (R u59 Z3030 59) 63),Z4132⟩,⟨Z818,Z2043,Z3560,Z818⟩⟩,⟨⟨(R u65 Z227 65),Z1188,Z2370,Z3921⟩,⟨(R u65 Z447 65),(R u95 Z1475 95),Z2781,(R Z4046 u91 91)⟩,⟨Z704,Z1892,(R (R Z3123 u108 108) u128 128),(R Z4154 u115 115)⟩,⟨(R u82 Z906 82),Z2091,Z3633,(R u82 Z906 82)⟩⟩,⟨⟨Z302,Z1235,(R (R (R Z2482 u108 108) u111 111) u128 128),Z3952⟩,⟨Z536,Z1535,(R (R Z2884 u55 55) u64 64),(R Z4069 u96 96)⟩,⟨Z755,(R u98 Z1942 98),Z3321,Z755⟩,⟨(R u18 Z985 18),(R u98 Z2152 98),Z3758,(R u18 Z985 18)⟩⟩,⟨⟨Z334,(R u82 Z1319 82),(R u59 Z2603 59),Z3979⟩,⟨Z612,(R u98 Z1735 98),(R (R Z2964 u123 123) u125 125),(R Z4108 u115 115)⟩,⟨Z789,(R (R Z2010 u111 111) u119 119),Z3464,Z789⟩,⟨Z1048,Z2242,Z3831,Z1048⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z1074,(R (R Z2300 u47 47) u61 61),Z3866⟩,⟨Z344,(R u82 Z1331 82),Z2652,Z3986⟩,⟨Z618,(R u98 Z1742 98),Z2995,Z4114⟩,⟨Z795,Z2020,Z3491,Z795⟩⟩,⟨⟨Z139,(R (R Z1154 u31 31) u55 55),Z2357,Z3906⟩,⟨Z404,Z1418,Z2732,(R Z4034 u91 91)⟩,⟨Z659,(R u98 Z1829 98),Z3071,Z4138⟩,⟨(R u18 (R u1 Z838 1) 18),Z2051,Z3591,(R u18 (R u1 Z838 1) 18)⟩⟩,⟨⟨(R u65 Z238 65),Z1197,Z2377,Z3930⟩,⟨Z497,Z1501,Z2789,Z4051⟩,⟨Z719,(R Z1901 u97 97),(R (R Z3201 u61 61) u64 64),Z719⟩,⟨(R u82 (R Z916 u66 66) 82),Z2103,Z3682,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z310,Z1268,Z2488,Z3962⟩,⟨Z547,(R Z1548 u96 96),(R (R Z2909 u119 119) u128 128),(R Z4075 u96 96)⟩,⟨Z777,Z1958,Z3337,Z777⟩,⟨(R u82 Z1009 82),(R u59 Z2178 59),Z3792,(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u18 Z1083 18),(R (R Z2323 u111 111) u125 125),Z3875⟩,⟨Z350,(R u59 Z1351 59),Z2690,Z4000⟩,⟨Z628,Z1777,Z3016,Z4123⟩,⟨Z805,Z2029,Z3524,Z805⟩⟩,⟨⟨(R Z191 u66 66),(R u95 Z1163 95),Z2362,(R Z3912 u115 115)⟩,⟨(R u1 Z417 1),(R (R Z1442 u91 91) u96 96),(R (R Z2748 u119 119) u125 125),(R Z4039 u91 91)⟩,⟨Z666,Z1866,(R u59 Z3081 59),(R Z4142 u115 115)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2055,Z3614,(R u82 (R u65 Z866 65) 82)⟩⟩,⟨⟨Z277,Z1212,Z2381,Z3940⟩,⟨Z513,Z1510,Z2802,Z4058⟩,⟨Z724,(R u34 Z1917 34),(R (R Z3224 u125 125) u128 128),Z724⟩,⟨Z936,Z2117,Z3726,Z936⟩⟩,⟨⟨Z318,Z1288,(R u34 (R u18 Z2561 18) 34),Z3970⟩,⟨(R Z562 u91 91),(R (R u95 (R Z1600 u91 91) 95) u96 96),Z2946,Z4079⟩,⟨Z781,(R (R Z1984 u47 47) u55 55),Z3399,Z781⟩,⟨Z1023,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3803,Z1023⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1109 82),Z2329,Z3895⟩,⟨Z383,(R Z1362 u31 31),(R Z2697 u115 115),Z4012⟩,⟨Z639,(R (R Z1795 u97 97) u115 115),(R u63 (R u59 Z3024 59) 63),Z4128⟩,⟨Z812,Z2040,Z3542,Z812⟩⟩,⟨⟨(R u1 Z207 1),Z1184,Z2367,Z3917⟩,⟨(R u1 Z426 1),(R (R Z1471 u31 31) u61 61),Z2755,(R Z4043 u91 91)⟩,⟨Z695,Z1881,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4150⟩,⟨(R u82 Z901 82),Z2059,Z3619,(R u82 Z901 82)⟩⟩,⟨⟨Z288,Z1227,(R (R Z2459 u47 47) u64 64),Z3949⟩,⟨Z522,Z1532,(R (R Z2880 u55 55) u64 64),Z4064⟩,⟨(R (R Z748 u31 31) u47 47),(R u98 Z1936 98),Z3317,(R (R Z748 u31 31) u47 47)⟩,⟨(R u18 Z974 18),(R u34 Z2137 34),Z3739,(R u18 Z974 18)⟩⟩,⟨⟨Z330,(R u18 Z1303 18),(R u98 (R u82 Z2587 82) 98),(R Z3975 u115 115)⟩,⟨Z593,(R (R Z1631 u31 31) u64 64),(R (R Z2960 u123 123) u125 125),Z4105⟩,⟨Z785,(R Z2006 u111 111),Z3458,Z785⟩,⟨Z1039,Z2229,Z3827,Z1039⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1121 82),Z2341,Z3900⟩,⟨Z400,Z1404,(R (R Z2721 u55 55) u61 61),(R Z4019 u96 96)⟩,⟨Z651,(R u34 Z1811 34),(R u63 (R u59 Z3031 59) 63),Z4134⟩,⟨Z821,Z2044,Z3561,Z821⟩⟩,⟨⟨(R u65 Z231 65),Z1190,Z2371,(R Z3923 u91 91)⟩,⟨(R u65 Z449 65),(R u95 Z1485 95),Z2782,(R Z4047 u91 91)⟩,⟨Z706,Z1893,Z3177,(R Z4155 u115 115)⟩,⟨(R u82 Z907 82),Z2093,Z3639,(R u82 Z907 82)⟩⟩,⟨⟨Z305,Z1236,(R (R Z2483 u108 108) u111 111),Z3954⟩,⟨Z539,Z1536,Z2897,(R Z4070 u96 96)⟩,⟨(R u95 Z756 95),(R u98 Z1943 98),Z3325,(R u95 Z756 95)⟩,⟨(R u82 Z998 82),(R u98 Z2160 98),Z3759,(R u82 Z998 82)⟩⟩,⟨⟨Z335,(R u82 Z1323 82),(R u59 Z2609 59),Z3980⟩,⟨(R Z613 u108 108),(R u98 Z1736 98),Z2965,Z4109⟩,⟨Z790,Z2011,Z3465,Z790⟩,⟨Z1058,Z2247,Z3832,Z1058⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1076,(R (R Z2302 u47 47) u61 61),Z3868⟩,⟨Z345,(R u82 Z1332 82),Z2653,(R Z3987 u96 96)⟩,⟨Z621,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2997,(R Z4118 u115 115)⟩,⟨Z796,Z2021,Z3495,Z796⟩⟩,⟨⟨Z172,(R (R Z1155 u31 31) u55 55),Z2358,Z3908⟩,⟨Z405,Z1436,Z2733,(R (R Z4035 u91 91) u96 96)⟩,⟨Z663,(R u98 Z1837 98),(R u59 Z3073 59),Z4139⟩,⟨(R u82 (R u65 Z859 65) 82),Z2052,Z3595,(R u82 (R u65 Z859 65) 82)⟩⟩,⟨⟨(R u65 Z239 65),Z1199,Z2378,Z3931⟩,⟨Z498,Z1502,Z2793,Z4053⟩,⟨Z720,(R Z1903 u97 97),Z3221,Z720⟩,⟨Z924,Z2106,Z3684,Z924⟩⟩,⟨⟨Z314,Z1271,(R (R Z2537 u97 97) u115 115),(R Z3964 u91 91)⟩,⟨Z551,(R u127 (R u95 Z1594 95) 127),(R (R Z2910 u119 119) u128 128),(R Z4076 u96 96)⟩,⟨Z778,(R (R Z1979 u47 47) u55 55),Z3339,Z778⟩,⟨(R u82 Z1010 82),Z2211,Z3799,(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u18 Z1094 18),(R (R Z2325 u111 111) u125 125),Z3878⟩,⟨Z356,(R u59 Z1356 59),Z2691,(R Z4005 u115 115)⟩,⟨Z631,Z1779,Z3017,Z4124⟩,⟨Z807,Z2031,Z3536,Z807⟩⟩,⟨⟨Z194,(R u95 Z1169 95),Z2363,Z3913⟩,⟨(R u1 Z420 1),Z1447,(R (R Z2750 u119 119) u125 125),(R Z4040 u91 91)⟩,⟨Z671,Z1874,Z3112,Z4144⟩,⟨(R u18 Z891 18),Z2056,Z3615,(R u18 Z891 18)⟩⟩,⟨⟨Z281,Z1215,Z2435,(R Z3944 u91 91)⟩,⟨Z517,Z1513,Z2804,(R Z4059 u115 115)⟩,⟨Z735,(R u34 Z1918 34),(R (R Z3225 u125 125) u128 128),Z735⟩,⟨(R (R Z965 u91 91) u115 115),(R u34 Z2119 34),Z3733,(R (R Z965 u91 91) u115 115)⟩⟩,⟨⟨Z320,(R u18 Z1290 18),(R u98 (R u82 Z2577 82) 98),Z3971⟩,⟨Z565,(R (R Z1628 u31 31) u64 64),Z2948,(R Z4091 u115 115)⟩,⟨Z782,Z1985,Z3424,Z782⟩,⟨Z1027,(R (R Z2222 u111 111) u123 123),Z3806,Z1027⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1113 82),Z2332,Z3896⟩,⟨Z385,Z1394,Z2700,Z4014⟩,⟨Z645,(R (R Z1796 u97 97) u115 115),(R u63 (R u59 Z3025 59) 63),Z4129⟩,⟨Z814,Z2041,Z3543,Z814⟩⟩,⟨⟨(R u1 Z211 1),Z1185,Z2368,Z3918⟩,⟨(R u65 Z443 65),(R (R Z1473 u31 31) u61 61),Z2767,(R (R Z4044 u91 91) u115 115)⟩,⟨Z701,Z1882,(R (R Z3121 u108 108) u123 123),Z4152⟩,⟨(R u82 Z902 82),Z2063,Z3620,(R u82 Z902 82)⟩⟩,⟨⟨(R Z296 u66 66),(R Z1229 u96 96),(R (R Z2460 u47 47) u64 64),Z3950⟩,⟨Z525,Z1533,(R (R Z2881 u55 55) u64 64),(R Z4067 u96 96)⟩,⟨(R (R Z749 u31 31) u47 47),(R u98 Z1937 98),Z3318,(R (R Z749 u31 31) u47 47)⟩,⟨(R u18 Z981 18),(R u98 Z2148 98),Z3741,(R u18 Z981 18)⟩⟩,⟨⟨Z331,(R u18 Z1306 18),(R u59 Z2596 59),Z3976⟩,⟨Z594,(R u34 (R u1 Z1666 1) 34),(R (R Z2961 u123 123) u125 125),Z4106⟩,⟨Z786,(R (R Z2008 u111 111) u119 119),Z3460,Z786⟩,⟨Z1043,Z2236,Z3829,Z1043⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1129,Z2343,(R Z3901 u91 91)⟩,⟨Z401,Z1406,(R (R Z2722 u55 55) u61 61),Z4025⟩,⟨Z652,(R u34 Z1813 34),(R u63 (R u59 Z3035 59) 63),(R Z4135 u115 115)⟩,⟨(R Z824 u96 96),Z2045,Z3572,(R Z824 u96 96)⟩⟩,⟨⟨(R u65 Z232 65),Z1191,Z2374,(R Z3925 u96 96)⟩,⟨(R u65 Z452 65),(R u95 Z1487 95),Z2783,(R Z4048 u91 91)⟩,⟨Z713,Z1894,(R (R Z3198 u61 61) u64 64),(R Z4156 u115 115)⟩,⟨(R u82 Z910 82),Z2096,Z3641,(R u82 Z910 82)⟩⟩,⟨⟨Z307,Z1247,(R (R (R Z2484 u108 108) u111 111) u128 128),(R Z3955 u115 115)⟩,⟨Z542,Z1545,Z2904,(R Z4072 u96 96)⟩,⟨(R u95 Z762 95),(R u98 Z1944 98),Z3327,(R u95 Z762 95)⟩,⟨(R u82 Z1000 82),(R u98 Z2161 98),Z3762,(R u82 Z1000 82)⟩⟩,⟨⟨Z336,(R u82 Z1325 82),(R u59 Z2614 59),(R Z3983 u91 91)⟩,⟨(R Z614 u108 108),(R u98 Z1737 98),Z2989,Z4110⟩,⟨Z791,Z2013,Z3467,Z791⟩,⟨Z1064,Z2285,Z3848,Z1064⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
