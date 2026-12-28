import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s2574519 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 14630559834) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 32439284441139) (lf 14430036119) (lf 3309867)) (node (lf 99516071190675) (lf 136901614297241) (lf 123709890863261) (lf 3309929)) (node (lf 51129237069845) (lf 1433759) (lf 139104396091627) (lf 131951865233436)) (node (lf 12282306727) (lf 15906480331) (lf 9298276040563618513076) (lf 12214362166))) (node (node (node (lf 13355835527) (lf 16107044965) (lf 13355835527) (lf 13355835527)) (lf 1482805) (lf 15101141145) (lf 3440955)) (node (lf 87421443301523) (lf 1414163272303001642) (lf 16309379299) (lf 3252619)) (node (lf 157232243359766) (lf 680003) (lf 876623) (lf 15369224222)) (node (lf 1400875) (lf 7584096335) (lf 1711436585663037532) (lf 119859250413626))) (node (node (node (lf 95118293049483) (lf 138555109113976) (lf 95118293049483) (lf 95118293049483)) (lf 1499191) (lf 120410684874907) (lf 3342661)) (node (lf 7896026202252887867526) (lf 68723839311931) (lf 127558517047462) (lf 86871619387416)) (node (lf 106113677893785) (lf 14430101703) (lf 1666395641519816786) (lf 14362001443)) (node (lf 7315234859) (lf 133605361377491) (lf 3227907) (lf 131954281152576))) (node (node (lf 5570224147) (lf 35737953558569) (lf 68725987057741) (lf 3490139)) (node (lf 50031738707979) (lf 139101174472885) (lf 7315742763) (lf 136349643374616)) (node (lf 10773348927599370633250) (lf 129206375243915) (lf 68727329415253) (lf 102266258800686)) (node (lf 97318524510351) (lf 1745107) (lf 3391773) (lf 15369617486)))) (node (node (node (node (lf 1204363) (lf 133055537627226) (lf 1204363) (lf 1204363)) (lf 92487031301390908245950482) (lf 16711868629) (lf 3457327)) (node (lf 117108525703317) (lf 106115288604825) (lf 9298167940976811344076) (lf 3309933)) (node (lf 88521223397517) (lf 175926223011896) (lf 139104127639725) (lf 10603487262)) (node (lf 12282290311) (lf 15906480269) (lf 2039929) (lf 123157516910646))) (node (node (node (lf 1138699) (lf 16644874360) (lf 1138699) (lf 1138699)) (lf 7852171315) (lf 1008923978503880856) (lf 3350935)) (node (lf 100615985504407) (lf 12685107379) (lf 893029) (lf 3449251)) (node (lf 157232243359766) (lf 1745097) (lf 1974385) (lf 136350046027806)) (node (lf 58827831894059) (lf 925793) (lf 139104664527069) (lf 131953878499386))) (node (node (lf 113810124955787) (lf 1396146674501828630) (lf 120960977551514) (lf 3342663)) (node (lf 828750302635278484) (lf 68723570860061) (lf 1621357445551783976) (lf 102264782405656)) (node (lf 864779649745649816) (lf 963883583378350214) (lf 134706483716307) (lf 15033720928)) (node (lf 11611234445) (lf 1089990970954121427) (lf 3350935) (lf 13825065027))) (node (node (lf 12013707411) (lf 66524279136297) (lf 123709890978005) (lf 3375457)) (node (lf 102814874558611) (lf 139100905971869) (lf 130307900334283) (lf 10940022812)) (node (lf 1417385) (lf 129207314768011) (lf 112434676557187076642734132) (lf 117659421818926)) (node (lf 11745452199) (lf 1810645) (lf 3440927) (lf 136353267253326)))) (node (node (node (node (lf 1105927) (lf 15369764960) (lf 1105927) (lf 1105927)) (lf 133602810945683) (lf 15101255833) (lf 3326259)) (node (lf 47832447000599) (lf 7084382990303170461848) (lf 9298154428528259072156) (lf 3309935)) (node (lf 6936696433977169445004) (lf 12953559217) (lf 132507057627309) (lf 102265185058846)) (node (lf 7046766631) (lf 647239) (lf 206716307046456) (lf 131953610063926))) (node (node (node (lf 10403029131) (lf 133056611369066) (lf 10403029131) (lf 10403029131)) (lf 12685058227) (lf 1117015867118911640) (lf 3506497)) (node (lf 118209782161559) (lf 12550824107) (lf 1941733) (lf 3219847)) (node (lf 87421577519247) (lf 1876181) (lf 16175169768) (lf 12214255651)) (node (lf 129205167038635) (lf 63228026216531) (lf 139104597410012) (lf 12885450816))) (node (node (lf 113811198828687) (lf 12416639143) (lf 53332555817037) (lf 3359063)) (node (lf 32437539397643) (lf 68723839311901) (lf 16712016073) (lf 117657945423896)) (node (lf 352291) (lf 1663051) (lf 134156727894226) (lf 16107044899)) (node (lf 15906250925) (lf 1089990970954113170) (lf 3547567) (lf 15704342595))) (node (node (lf 14161207443) (lf 35737953443865) (lf 139103053766869) (lf 3514795)) (node (lf 102815008776339) (lf 1581239) (lf 129758144512170) (lf 105563585773596)) (node (lf 1876141) (lf 1679437) (lf 139104664576213) (lf 15369355310)) (node (lf 792729753094504590) (lf 16443416725) (lf 3195173) (lf 14362124374)))) (node (node (node (node (lf 4764917767) (lf 136354475212896) (lf 4764917767) (lf 4764917767)) (lf 6863008549520194945170) (lf 16711950549) (lf 3506487)) (node (lf 30238650327047) (lf 33539064487979) (lf 15101304993) (lf 3506547)) (node (lf 8117414155484147122316) (lf 106115557171361) (lf 9298240007367613317292) (lf 117658348077086)) (node (lf 15637749927) (lf 113813011087502) (lf 16712016057) (lf 105565599039546))) (node (node (node (lf 13624270987) (lf 136355548954736) (lf 13624270987) (lf 13624270987)) (lf 16443187381) (lf 1558296054712647706) (lf 3195205)) (node (lf 118209782210711) (lf 1548349) (lf 15637995687) (lf 3441021)) (node (lf 88521357631641) (lf 118211393167559) (lf 16175136944) (lf 12885426211)) (node (lf 129205167022219) (lf 133605092925651) (lf 1139544861982818492) (lf 123158187999296))) (node (node (lf 1812111379) (lf 828762948696850582) (lf 68725718605901) (lf 3539287)) (node (lf 32437673615371) (lf 139100906021045) (lf 132506789159081) (lf 15369175064)) (node (lf 1400995) (lf 129206509478091) (lf 133605831098546) (lf 16644333688)) (node (lf 3154468903) (lf 5704933397) (lf 3375385) (lf 117661569302606))) (node (node (lf 7748434236364146507923) (lf 136901614297269) (lf 139103053766813) (lf 3309923)) (node (lf 120409073868947) (lf 1532079) (lf 129207784521898) (lf 119857237147676)) (node (lf 30239724216359) (lf 761933) (lf 139104933028021) (lf 136351119769646)) (node (lf 132504104607917) (lf 188022327394326) (lf 3326245) (lf 133055269191766))))) (node (node (node (node (node (lf 1138823) (lf 15369715802) (lf 1138823) (lf 1138823)) (lf 32439284424723) (lf 118211661586583) (lf 3326251)) (node (lf 117108257235091) (lf 106115288703129) (lf 139103322218653) (lf 3342697)) (node (lf 51131384569877) (lf 864793395251757214) (lf 132507057873101) (lf 133051376877596)) (node (lf 11342766215) (lf 13758980237) (lf 9150688575524852891828) (lf 113261912113206))) (node (node (node (lf 11208417415) (lf 16108003440) (lf 11208417415) (lf 11208417415)) (lf 3825639475) (lf 16711950489) (lf 3473723)) (node (lf 100615582834835) (lf 1414163272303001626) (lf 1089999767986790562) (lf 3375481)) (node (lf 157232243359766) (lf 811075) (lf 876591) (lf 128653464518686)) (node (lf 32438747504683) (lf 794703) (lf 1711436585663037500) (lf 123157785346106))) (node (node (lf 112710479093899) (lf 31339772796967) (lf 120960977617098) (lf 3162439)) (node (lf 7896026205551422750854) (lf 68723570860085) (lf 15570878630) (lf 10200834072)) (node (lf 123705863938201) (lf 118211393151111) (lf 1666395641519816754) (lf 14362632278)) (node (lf 7315365933) (lf 120410953375891) (lf 3285391) (lf 133053792796736))) (node (node (lf 5570256915) (lf 35737953558553) (lf 53332555702301) (lf 3539291)) (node (lf 85231410240267290920763402) (lf 106115557073053) (lf 59930564976683) (lf 138548666662936)) (node (lf 1384611) (lf 129207314800843) (lf 68727329415221) (lf 105564793733166)) (node (lf 11879702695) (lf 14832804051) (lf 3490077) (lf 128656685744206)))) (node (node (node (node (lf 1335435) (lf 136354072559706) (lf 1335435) (lf 1335435)) (lf 92487031319405306755432466) (lf 14430150809) (lf 3522863)) (node (lf 1237015) (lf 136902151184553) (lf 8265136760400524181660) (lf 3342701)) (node (lf 103914654638235) (lf 175926223011896) (lf 130307900154029) (lf 10940039198)) (node (lf 6715398561535624495238) (lf 1062970472097464460) (lf 206716307144808) (lf 12214640694))) (node (node (node (lf 2885902347) (lf 16912449637) (lf 2885902347) (lf 2885902347)) (lf 7852204085) (lf 1117015867253227672) (lf 3375425)) (node (lf 118208171548823) (lf 12685107371) (lf 958565) (lf 3506553)) (node (lf 10805829787) (lf 1876169) (lf 7584194665) (lf 138549069316126)) (node (lf 58827831861259) (lf 1728595) (lf 139104664527037) (lf 133053390143546))) (node (node (lf 113811198697611) (lf 1396146674501730326) (lf 120410617757850) (lf 3342667)) (node (lf 1269787) (lf 68723839311925) (lf 16712081641) (lf 105563317338136)) (node (lf 1008911880453079196) (lf 1646791) (lf 134706483716275) (lf 1876131)) (node (lf 15906218155) (lf 981902380739747986) (lf 3449251) (lf 14362001475))) (node (node (lf 14161191059) (lf 66524279136281) (lf 123709890977997) (lf 3408225)) (node (lf 120407060603027) (lf 139100905906333) (lf 130307900137643) (lf 95667980976156)) (node (lf 1482921) (lf 981897982156300426) (lf 139104933028083) (lf 119858445107246)) (node (lf 96218744414351) (lf 2007253) (lf 3490079) (lf 138552290541646)))) (node (node (node (node (lf 319495) (lf 128657893703776) (lf 319495) (lf 319495)) (lf 133603213631667) (lf 16711868617) (lf 3359031)) (node (lf 30238650327059) (lf 9150449853405433594008) (lf 9298167940976408625308) (lf 3359091)) (node (lf 8117288054694580748428) (lf 12953559201) (lf 139104127393965) (lf 105563719991326)) (node (lf 7046897705) (lf 5302214727) (lf 1693419988130267192) (lf 133053121708086))) (node (node (node (lf 13624254603) (lf 136355146301546) (lf 13624254603) (lf 13624254603)) (lf 12148170901) (lf 1794139) (lf 3522881)) (node (lf 118208171532435) (lf 12550824091) (lf 2007269) (lf 3375485)) (node (lf 10671579279) (lf 125358554317000) (lf 132506990739632) (lf 12215148598)) (node (lf 129204227498123) (lf 102157552558725185994768402) (lf 139104597409980) (lf 113262583201856))) (node (node (lf 783713206178758790) (lf 12282388647) (lf 68725987057755) (lf 3408215)) (node (lf 50031738724379) (lf 68723570745373) (lf 16712016041) (lf 119856968712216)) (node (lf 417827) (lf 58829979639883) (lf 134156727894194) (lf 16107462768)) (node (lf 15906349229) (lf 1744981) (lf 3383707) (lf 16107044931))) (node (node (lf 12013756563) (lf 66524816023593) (lf 121510733455517) (lf 3539297)) (node (lf 120407194820755) (lf 1581231) (lf 1062978719843958954) (lf 10469531676)) (node (lf 1876149) (lf 630859) (lf 139104664576181) (lf 128654538260526)) (node (lf 132503030849709) (lf 1761367) (lf 3227941) (lf 15369683030)))) (node (node (node (node (lf 4765048839) (lf 138553498501216) (lf 4765048839) (lf 4765048839)) (lf 8929061901273753084066) (lf 15101239449) (lf 3522871)) (node (lf 47830836371463) (lf 33539064487963) (lf 15101296800) (lf 3539315)) (node (lf 8117414157133615890572) (lf 869298094524989600) (lf 925803) (lf 119857371365406)) (node (lf 12416589993) (lf 13893189774) (lf 136905574121656) (lf 12482797626))) (node (node (node (lf 11476885643) (lf 138554572243056) (lf 11476885643) (lf 11476885643)) (lf 16443220149) (lf 1558296054712582170) (lf 3227973)) (node (lf 118209782145159) (lf 35738222026805) (lf 15235342503) (lf 3539325)) (node (lf 123705863954589) (lf 13893181639) (lf 132506990739632) (lf 12886237248)) (node (lf 6862972516324592599178) (lf 133605361361107) (lf 3162371) (lf 12885729344))) (node (node (lf 3422724115) (lf 1515577) (lf 68725718605853) (lf 3359067)) (node (lf 50029859659787) (lf 139100906021037) (lf 9150666052578913616040) (lf 128653061865496)) (node (lf 1466531) (lf 113813212455051) (lf 2007157) (lf 16912449571)) (node (lf 166029410254886) (lf 7852499029) (lf 3424537) (lf 119860592590926))) (node (node (lf 1220629) (lf 136902151184567) (lf 139103322218709) (lf 3342691)) (node (lf 6862900449933387776138) (lf 1532063) (lf 1941613) (lf 123155772080156)) (node (lf 30239724199943) (lf 893005) (lf 136905641074869) (lf 138550143057966)) (node (lf 132504104607913) (lf 1540278906820018198) (lf 3162407) (lf 136353804124246))))) (node (node (node (node (node (lf 1204359) (lf 128657491050586) (lf 1204359) (lf 1204359)) (lf 63225878470707) (lf 118211594469526) (lf 3359023)) (node (lf 99516339626131) (lf 136902151184565) (lf 139103053717661) (lf 3178861)) (node (lf 10478164998020038606868) (lf 1581121) (lf 132507057873069) (lf 136349911810076)) (node (lf 12282355879) (lf 15906611405) (lf 9298262528114529304756) (lf 117659958689846))) (node (node (node (lf 13355901063) (lf 16242221170) (lf 13355901063) (lf 13355901063)) (lf 4094074931) (lf 16711753881) (lf 3506491)) (node (lf 118207768879251) (lf 1414163272302936090) (lf 827491) (lf 3408249)) (node (lf 19193389082) (lf 1459221260487196738) (lf 647215) (lf 131951999451166)) (node (lf 58827831877675) (lf 925775) (lf 1711436585662906428) (lf 15369453626))) (node (node (lf 94568470126730) (lf 31339772698647) (lf 990912328639266970) (lf 3211591)) (node (lf 1261038683667218452) (lf 33539064438813) (lf 15168225446) (lf 95667712540696)) (node (lf 123708011454621) (lf 13893165191) (lf 1666395641519685682) (lf 14630469667)) (node (lf 11879686315) (lf 133605092909203) (lf 3293443) (lf 136352327729216))) (node (node (lf 5570453523) (lf 66524816023607) (lf 68725987057693) (lf 3244381)) (node (lf 87421711769747) (lf 139101174472877) (lf 7181459499) (lf 86871887822876)) (node (lf 1417379) (lf 120410416439435) (lf 112434528969722038816768052) (lf 11677491246)) (node (lf 97318524477583) (lf 16443416787) (lf 3359007) (lf 131955220676686)))) (node (node (node (node (lf 1335443) (lf 138553095848026) (lf 1335443) (lf 1335443)) (lf 133602945179827) (lf 15101255881) (lf 3162419)) (node (lf 30238650343447) (lf 136902151184537) (lf 9298167940976811344028) (lf 3211631)) (node (lf 121506840682651) (lf 21475369020) (lf 139104396091597) (lf 95668115193886)) (node (lf 1384489) (lf 1695823) (lf 1693419988130267192) (lf 15369420854))) (node (node (node (lf 5033385995) (lf 16913309820) (lf 5033385995) (lf 5033385995)) (lf 7852236853) (lf 1117010369560772760) (lf 3408193)) (node (lf 100615582834823) (lf 12685107355) (lf 1876195) (lf 3539321)) (node (lf 88521357582479) (lf 1745101) (lf 925801) (lf 11677319203)) (node (lf 90068884478223274941366282) (lf 63227757764691) (lf 139104664395965) (lf 136351925076026))) (node (node (lf 113810124955783) (lf 1396146124410372118) (lf 1810525) (lf 3162451)) (node (lf 32437673631771) (lf 35738221912093) (lf 16175145161) (lf 10201096216)) (node (lf 1008911880453079192) (lf 15638012103) (lf 134706483585203) (lf 15704342563)) (node (lf 12685025453) (lf 1089988771796639890) (lf 3482023) (lf 14630469699))) (node (node (lf 10403111059) (lf 35737953542169) (lf 139103322218715) (lf 3440993)) (node (lf 120407060603019) (lf 7084401006900703232156) (lf 129207851638955) (lf 100066027552796)) (node (lf 1876137) (lf 1053955576194228362) (lf 136905641320661) (lf 123156980039726)) (node (lf 11745452175) (lf 1745045) (lf 3522847) (lf 119861129461846)))) (node (node (node (node (lf 581639) (lf 131956428636256) (lf 581639) (lf 581639)) (lf 133602945163411) (lf 14430052505) (lf 3408183)) (node (lf 47830836371475) (lf 9150449853405433495704) (lf 1843297) (lf 3391859)) (node (lf 8117414157133615939732) (lf 12953526449) (lf 8855504637150434525356) (lf 10603749406)) (node (lf 11879653543) (lf 113813078204559) (lf 16712114409) (lf 136351656640566))) (node (node (node (lf 10403045515) (lf 138554169589866) (lf 10403045515) (lf 10403045515)) (lf 16443154611) (lf 51133398278171) (lf 3547567)) (node (lf 118209782145171) (lf 12550758555) (lf 15638225095) (lf 3391869)) (node (lf 10671546511) (lf 1630279) (lf 132506990739632) (lf 12482723875)) (node (lf 129205167055019) (lf 102158438020455122562727954) (lf 139104597278908) (lf 117660629778496))) (node (node (lf 7600842271574514024582) (lf 100617327796375) (lf 53332555816989) (lf 3424599)) (node (lf 32437673615379) (lf 106115557187741) (lf 136905372803273) (lf 123155503644696)) (node (lf 811043) (lf 99740291179273090748661770) (lf 134156727763122) (lf 16241680498)) (node (lf 15906218125) (lf 6241820755) (lf 3178773) (lf 16643981379))) (node (node (lf 14161240211) (lf 66524816023577) (lf 139103053766861) (lf 3162467)) (node (lf 102815008776331) (lf 1581215) (lf 129758144315562) (lf 113260167282716)) (node (lf 1026919682631073954) (lf 6241755211) (lf 134706483601589) (lf 131953073193006)) (node (lf 132503030849705) (lf 188022327492678) (lf 3260709) (lf 128657222615126)))) (node (node (node (node (lf 10134610055) (lf 15704342629) (lf 10134610055) (lf 10134610055)) (lf 8929061900174174208146) (lf 16711852185) (lf 3359035)) (node (lf 47832447049751) (lf 33539064422427) (lf 1859683) (lf 3309941)) (node (lf 1302559) (lf 581699) (lf 925775) (lf 123155906297886)) (node (lf 15637815465) (lf 13893157006) (lf 2072701) (lf 113262180548666))) (node (node (node (lf 13624369291) (lf 136355683172466) (lf 13624369291) (lf 13624369291)) (lf 16443154581) (lf 1558295504352788506) (lf 3260741)) (node (lf 6715326495144419672198) (lf 35738222026797) (lf 15571108038) (lf 3383707)) (node (lf 123705863954585) (lf 14430052551) (lf 1990771) (lf 13825064995)) (node (lf 8633913990596238000266) (lf 120410819158163) (lf 3187075) (lf 15369502784))) (node (node (lf 1812127763) (lf 35737953558581) (lf 68725987057749) (lf 3391835)) (node (lf 50031738740763) (lf 139100906021021) (lf 1925227) (lf 131951596797976)) (node (lf 1859747) (lf 129207314784459) (lf 68727597867123) (lf 16912769148)) (node (lf 97318524510375) (lf 6241820693) (lf 3490073) (lf 123159127523406))) (node (node (lf 10182981059645553156114) (lf 101717107875993) (lf 123709890928797) (lf 3178857)) (node (lf 8043618172539877081226) (lf 1499311) (lf 68727060930637) (lf 15369207836)) (node (lf 10846892702916925472774) (lf 7315628109) (lf 139104664330421) (lf 102266795671606)) (node (lf 864788446912544936) (lf 14430134471) (lf 3211559) (lf 138552827412566))))) (node (node (node (node (node (lf 1335431) (lf 131956025983066) (lf 1335431) (lf 1335431)) (lf 92484965266054652776169490) (lf 15101255893) (lf 3440943)) (node (lf 99516339658901) (lf 136901614280857) (lf 139103053652125) (lf 3244397)) (node (lf 1279072875734867994) (lf 175926223011896) (lf 139104127639757) (lf 138548935098396)) (node (lf 11745419399) (lf 14832738445) (lf 9298276040562678857908) (lf 119858981978166))) (node (node (node (lf 13356032135) (lf 16643981413) (lf 13356032135) (lf 13356032135)) (lf 3557187605) (lf 1117015867253227720) (lf 3522875)) (node (lf 87421443301511) (lf 1414162721943142426) (lf 860261) (lf 3424633)) (node (lf 19193389078) (lf 1679561) (lf 1648379043382935598) (lf 133051511095326)) (node (lf 32438747488267) (lf 794701) (lf 1711436585126035516) (lf 128655343566906))) (node (node (lf 112161729912970) (lf 1396146674501828646) (lf 120960977617050) (lf 3293511)) (node (lf 101715094462613) (lf 68723570860077) (lf 1908841) (lf 100065759117336)) (node (lf 123708011454617) (lf 14430036103) (lf 1666395090623021106) (lf 14631067738)) (node (lf 12684992683) (lf 133605361344659) (lf 3326211) (lf 138551351017536))) (node (node (lf 10403094675) (lf 31339772715033) (lf 105181121517887267174711324) (lf 3318163)) (node (lf 120407194837147) (lf 139101174472861) (lf 7181262891) (lf 10469269532)) (node (lf 1482915) (lf 129206509461643) (lf 112434676543674628493180980) (lf 113261375242286)) (node (lf 11879702671) (lf 14295916693) (lf 3408159) (lf 133054732320846)))) (node (node (node (node (lf 89070240874630) (lf 15033213024) (lf 89070240874630) (lf 89070240874630)) (lf 133603213615283) (lf 16711950551) (lf 3277107)) (node (lf 47830836387863) (lf 136901614182553) (lf 9298167940976811278492) (lf 3285391)) (node (lf 103914654638221) (lf 21475369016) (lf 139104396091565) (lf 100066161770526)) (node (lf 3825541159) (lf 647243) (lf 206716307144760) (lf 128655075131446))) (node (node (node (lf 5033517067) (lf 131957099724906) (lf 5033517067) (lf 5033517067)) (lf 12416622771) (lf 1117015867253129368) (lf 3440961)) (node (lf 118207768879239) (lf 103916399648939) (lf 1908965) (lf 3187075)) (node (lf 10805829775) (lf 1876173) (lf 132507057856689) (lf 11678277678)) (node (lf 129204361732267) (lf 63228026200147) (lf 139104127525053) (lf 138550948364346))) (node (node (lf 113811198697607) (lf 12416639155) (lf 53332555817045) (lf 3342675)) (node (lf 50029859676187) (lf 68723839311917) (lf 16175145129) (lf 113259898847256)) (node (lf 319523) (lf 1908937) (lf 133605898215603) (lf 15704809578)) (node (lf 11879686285) (lf 1089990970819895442) (lf 3514795) (lf 15033172035))) (node (node (lf 12013723795) (lf 66524816023605) (lf 123709890977949) (lf 3490145)) (node (lf 120409073885339) (lf 1581243) (lf 129758144512202) (lf 102265050841116)) (node (lf 1482925) (lf 1053962173263995018) (lf 136905641320629) (lf 11677769774)) (node (lf 11745419407) (lf 16443482325) (lf 3178789) (lf 123159664394326)))) (node (node (node (node (lf 2617434119) (lf 133055940280416) (lf 2617434119) (lf 2617434119)) (lf 133603213598867) (lf 16711868569) (lf 3424567)) (node (lf 47832446984211) (lf 1531963) (lf 23623114844) (lf 3424627)) (node (lf 8117414157133615939724) (lf 12953460897) (lf 9298226494919463764140) (lf 113260301500446)) (node (lf 12416524455) (lf 13893189830) (lf 136905641238713) (lf 138550679928886))) (node (node (node (lf 11476787339) (lf 133057014022256) (lf 11476787339) (lf 11476787339)) (lf 12685090997) (lf 1558296054712647754) (lf 3178821)) (node (lf 118208171532423) (lf 102816351084699) (lf 15638225063) (lf 3416479)) (node (lf 720663361889681550) (lf 1468216364241534982) (lf 16175169712) (lf 12483584058)) (node (lf 129204361715851) (lf 120410953392339) (lf 139104060407996) (lf 119859653066816))) (node (node (lf 1204243) (lf 12282290327) (lf 68725718605909) (lf 3490135)) (node (lf 50029859659795) (lf 139101174472891) (lf 136905372803241) (lf 10201374744)) (node (lf 1368227) (lf 120410416455883) (lf 1099011914909499570) (lf 16643981347)) (node (lf 1433647) (lf 7852433491) (lf 3277077) (lf 16912449603))) (node (node (lf 14161436819) (lf 101717107974297) (lf 121510733389981) (lf 3195235)) (node (lf 120407194820747) (lf 1532087) (lf 1062978719843958954) (lf 117658213859356)) (node (lf 1368103) (lf 7315497035) (lf 139104933028053) (lf 133052584837166)) (node (lf 132504104607919) (lf 188022327492630) (lf 3309861) (lf 131955757547606)))) (node (node (node (node (lf 11208351879) (lf 15705350250) (lf 11208351879) (lf 11208351879)) (lf 8929061901273685835922) (lf 16711950537) (lf 3391803)) (node (lf 47832446984199) (lf 32439015923739) (lf 13060772240729089523746) (lf 3342709)) (node (lf 157232243359766) (lf 614467) (lf 925743) (lf 10604027934)) (node (lf 15637881001) (lf 113813011087502) (lf 68727329235005) (lf 117660227125306))) (node (node (node (lf 13624500363) (lf 138554706460786) (lf 13624500363) (lf 13624500363)) (lf 9002857885867424759956) (lf 121510733439179) (lf 3293509)) (node (lf 7895918115861830975622) (lf 35738222026781) (lf 15571108006) (lf 85772107743256)) (node (lf 123708011454623) (lf 13490512007) (lf 64329148424243) (lf 13825761358)) (node (lf 4094009387) (lf 133604958691475) (lf 3195139) (lf 128655746220096))) (node (node (lf 3422740499) (lf 66524279136309) (lf 53332555767837) (lf 3440987)) (node (lf 50031738707987) (lf 106115557138589) (lf 7315742795) (lf 133051108442136)) (node (lf 368681) (lf 120410282221707) (lf 66528306159701) (lf 100067235512366)) (node (lf 11879702699) (lf 7852433429) (lf 3244315) (lf 13825253454))) (node (node (lf 86321931657363) (lf 136901614297257) (lf 139103322218701) (lf 3211625)) (node (lf 1286173) (lf 1499295) (lf 110016382146554406048989228) (lf 128653330300956)) (node (lf 11745435815) (lf 14832738507) (lf 9298276040563618513108) (lf 105565330604086)) (node (lf 1466419) (lf 14430134423) (lf 3309863) (lf 123159932829786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18ac421c6bd0bc9 0x181a423c123108b 0xdc1cd46078d52 0x212e35e862a9093) (w 0x48a426c8450619 0xdc029484f81ba 0x18ce2e8863290a3 0x173c3184853861e)) (q (w 0x1a9a42ac5eb061e 0x216631788578d52 0x2176187885b8b1a 0x12f242fc0dd0f45) (w 0x105419948618942 0x181635e860490c7 0x1a9c432c6a90cd9 0x21a6421866890cf))) (q (q (w 0x1872435c6bd0d45 0xea4392486d8d7a 0x21c6317830e90df 0x163c439c6a70b96) (w 0x21de354862e90eb 0x110a435c86b0c25 0xcd41cb487986c6 0x21f61a0839690f7)) (q (w 0xe7243fc19909b5 0xea441748818072 0x22161ad83329107 0x17b2443c0350735) (w 0x222609285ed8ba2 0xe72445c3a91031 0x1154380488d803e 0x274427488f900e)))) (q (q (q (w 0x224e15f87009123 0xfd244ac3350739 0x6d43884897866a 0xea43d441b58e1a) (w 0x1f0244dc7a31133 0x374092489d8752 0x56c10b800e913f 0x1836357860c9143)) (q (w 0x228e0b082090bde 0xc22452c265048d 0x8e42c348a78582 0x22ae04681269153) (w 0x16ca456c22f0431 0x18aa457c1c70396 0xc2c15088b190da 0x1f1a45ac2c11167))) (q (q (w 0x22de3db87b908da 0x126a45cc5010a61 0x61425f48bb828e 0x22fe2b58554917b) (w 0xc34460c845024d 0xbd4179870c9187 0x231e0a1871c918b 0x1e0a464c743001d)) (q (w 0x1aca465c75f00a2 0x19c433748cd8ba6 0x185a467c6310cdf 0x23342f245cb8b96) (w 0x1ad435b862c8bcb 0x196a469c30d11a3 0x235e33488d58d7a 0x187a46cc5cf0c49))))) (q (q (q (q (w 0x236e2f3861f8d6e 0x3a46cc8d90cc1 0x235435947478e8e 0x237e3ae800e91bb) (w 0x3a39dc73b001d 0x1cdc00747498e92 0xc942e486408e6f 0x11fc24d48e18bf2)) (q (w 0x108420d833311c7 0x11fc23d833291cb 0x11d41ab844891cf 0x218e205886291d3) (w 0x1822475c46d0935 0xbb42d945cd8b9a 0x5c40b984b10966 0xccc3a5800e8c13))) (q (q (w 0x23b635e86128e97 0x18aa477c8590b1d 0x7fc15148f191da 0x23d62e7861891e7) (w 0x16c247bc5eb0496 0x195247cc4b10966 0x23f62f488fb8d52 0x1af432848ff87f2)) (q (w 0x17a2481c6a31203 0x1b406149058b96 0x1cce399800e920f 0x1fea305c5d10c15) (w 0x24263da878504ca 0x19a2485c4750665 0x1adc35a490d9202 0x173e2e785ea921f)))) (q (q (q (w 0x2062328c84b0ca1 0x24463c487b904ca 0x183a090c8ff0241 0x170e2fa820b0b86) (w 0x17d63f9874302e9 0x16ca307c6370649 0x5d23a1c4b10966 0x1c5a3aec82d0eba)) (q (w 0x1322489c7250a3a 0x14743d949158a3e 0x17e248cc7c1122f 0x154a2e4c1610b92) (w 0xc322fcc4ad0966 0x12439d491b919e 0x247e2868530923b 0x185248ec91d0f65))) (q (q (w 0x93415189218c3e 0x24962b585529247 0x13c2493c03b001d 0x3cc00749298942) (w 0x24b635b865c9257 0x24c621c892f8ca6 0x20ea499c905023d 0xd041ce49358996)) (q (w 0x24e62f6811e926f 0x14da49dc4cb0fed 0x133c261493d8a1a 0x1dd24a0c17f127f) (w 0x181c30b49438996 0xe5c01c80528c0f 0xdfc1994617873a 0x49a4a2c49b072e)))))) (q (q (q (q (q (w 0x1c343b4894791fe 0x252e1b284429293 0x2536392851b0e45 0x253e38b85210e45) (w 0x254616082bf0e0d 0x254e38182bf0f55 0x255637582d10ef5 0x255e37f82d11069)) (q (w 0x1d8c4acc5250f65 0x257642a812692b7 0x3a4afc72f001d 0x12cc2a8473f8e7e) (w 0x142c2794961895a 0x14e24b1c359035e 0x166a4b2c1950332 0x14e24b3c4af0966))) (q (q (w 0x148c3ba4969869e 0x146c3b9496b905e 0x128a4b5c96b0a3e 0x204a4b6c03d09ea) (w 0x25c63b6896f8a46 0x1bec40d845b0ffd 0x71c0e984f492e7 0x25de1a2839c92eb)) (q (w 0xa4e14a816b0525 0x174c14ac62b061d 0x1a5e354869692f3 0x1af4349497b8c42) (w 0x25fe2a1862b12fb 0xe724c0c4fb0a6d 0x66c0fe49838686 0x261e468830a930b)))) (q (q (q (w 0xedc19949898b4a 0x263635b86149317 0x1fda349c8cd0d25 0x12c428b48cd8752) (w 0x2646012839c931f 0xa8a4c9c62b0615 0x181c12349959162 0x265e35785ba8c0f)) (q (w 0x26660b080010bde 0x163a4cdc4c70b19 0x1574394499d8abe 0x1a5635b8694933f) (w 0x47a4d0c4fb0a61 0xd4029411f8b9e 0x2696315830c9347 0x269e41982650f7d))) (q (q (w 0x24cfc99f0e55 0xe6a2ddc5bd0b76 0x15742a245bd86ca 0x92c43585909353) (w 0x26b6160830c9357 0x124a4d7c8d30b49 0x25e430949b187c6 0x98c13286e08c27)) (q (w 0x26ce45882a492f3 0x6a43bc49b58616 0x9943b149b78f5a 0x98c3be49b98ebe) (w 0x17462e886269377 0x1aca313c26b0b1d 0xf427c49bd90da 0xe9440a49bf8076))))) (q (q (q (q (w 0xdc01c84f89383 0x2716132830e9387 0x13c24e3c3a90fc9 0x156c2a149c98a02) (w 0xae42da49cb8b66 0x14042d849cd8ab6 0x27461328712939f 0x242a4e9c2050a8d)) (q (w 0x271c3ee490b88e2 0xc2c478824893ab 0x24ce499824893af 0x276e13589d9811a) (w 0x2776226855b0b69 0xa824efc0f9088d 0x8ec2d849219242 0x81415149e18b6e))) (q (q (w 0x27961f283cc93c7 0xc2a4f3c4cd0a61 0xea441b487790ee 0x27ae1f785b693d3) (w 0x1faa326c6af0c99 0x24ac40549ed8aba 0x134028895e9257 0x27c61b1844a93df)) (q (w 0x1f124f9c4c70981 0xf8419949f584d6 0x27e61d287c093ef 0xe7a4fdc3c10895) (w 0x11ac22449fd8682 0x2806235833293ff 0x1bc2501c46b0885 0x9c2024a058592)))) (q (q (q (w 0xfa41994a078046 0x282e028839a9413 0x24763d9804d1239 0xcca506c3570665) (w 0x1012507c407081a 0x4ec24d4a118686 0xccc1f484469427 0x285e20f8332942b)) (q (w 0x197250cc34b0665 0xdfc223498d931a 0x28761f183329437 0xe62500c4691401) (w 0x1acc2d34399803a 0x265c31b45d38ba6 0x266231bc3250002 0x3a101c2010406))) (q (q (w 0xcb4216416382c6 0x23840b04997864e 0x287e15c85b691c3 0x110a510c3eb0b61) (w 0x17441514a2387c2 0x1d7c13186c4944b 0x28a61a58348944f 0x123a48dc91b092d)) (q (w 0x1dd2246c48d065a 0x28ae3b3848f874a 0x28b623a835d0891 0x111c517c3ef0aa1) (w 0x26541864a318776 0x28ce1b18396932b 0x101251ac46d0b69 0x16d43bd4a378696))))))) (q (q (q (q (q (q (w 0x170e2e181609473 0x48c51dc869092d 0x286e50d844a947b 0x179a51fc08f0245) (w 0x236c0924a418d6e 0x291616082a31487 0xa92523c4a10aa1 0x33451f8a4991b6)) (q (w 0x110c01e836c9497 0x24140934a4d888e 0xc2a528c249149f 0x23bc1854a5385a2) (w 0x145e1c2851694ab 0x174e21b85d30cb5 0x295e263855b0b15 0x14e252cc1fb0a65))) (q (q (w 0x290432e4a5b8996 0x37421d884f1483 0x108420d833294bb 0x298613a830e94bf) (w 0x145a50bc419142d 0x145e29c853103a2 0x23fa531c0cd0245 0xdaa47fca3f011e)) (q (w 0x1012532c333076e 0x114c21d4a678682 0xe7400f861694d3 0x221e01e888694d7) (w 0x10e446bc8d7092d 0x171c314864a94db 0x13ba537c00106aa 0x29ce1ac8a718a0e)))) (q (q (q (w 0x92447ac8f50cad 0x29de1d1876c94eb 0x92253cc0890191 0x219424b4905920a) (w 0x23f409346558caa 0x48253dc3f710cb 0x133c25f4121813a 0xc9253fc18114fb)) (q (w 0x46437546418c82 0x16842d1845b0572 0x1adc33584969503 0x114c2d08a838d6a) (w 0x2a1e16e86ea950b 0x2a2622984550ef6 0x28e622684531472 0x5d428c818314f9))) (q (q (w 0x2a2e01384be94fb 0xc2c546c8d10b4d 0x17ac0934a8f8582 0x51c47245eb8ce2) (w 0x2a4e16087609523 0xea43ba4a958ec6 0x195e3388656952f 0x6ea54cc1b91141)) (q (w 0x1c3254dc2190012 0x18cc5294a9d85f6 0xe843b34a9f8ce6 0x186e31a861a9543) (w 0x18d61cd8021072d 0xd0e50883430731 0x1c3446282fb1529 0x2a561788a948733))))) (q (q (q (q (w 0xa8a512c0dd1449 0x21dc3534aa38592 0xadc0dd46a78b22 0x2a961f5855090ef) (w 0x21a40924aa78942 0xdc54c81ba9553 0x21de01d88769557 0x9c0c08a991535)) (q (w 0x161c26984bd097e 0x156427c823502ea 0x141c28584a10aa2 0x1cbc55383330702) (w 0xea43b64a9b8ee2 0x2740914aad8eea 0x2ac6333869c955f 0x2ace19285670c7e))) (q (q (w 0x19b455ac8fb07ed 0xe0443e8aa0956f 0xccc28581749543 0x13e255cc3e50ade) (w 0x142c0048abb8376 0x2af619983cb0702 0x2afe2698181097d 0x2b062b7820d0aa5)) (q (w 0x1122561c50713ed 0x2a143b583c7124e 0xe1425f84f90306 0xccc3bd84d30702) (w 0x156c1f2856b1572 0x2a6c27d87710e5e 0x2a841e549278942 0x154c03b87710666)))) (q (q (q (w 0x2a8654d84a1124e 0xcdc2b28ab10c8d 0xfdc1d0822d0032 0x1acc32985a107ea) (w 0x196c32e86bd0d6e 0x13e41a884370ba6 0xee428c87690396 0x114c550832d07a6)) (q (w 0x1dc43b787650866 0x2a6c1d584fb0a7a 0x16742c487750942 0x13e443b84488ba7) (w 0xccc1c083850a16 0x1dac323c4a10776 0x128449385d30aa6 0x1dc454d8ac30ef6))) (q (q (w 0x2744a445d38e5e 0x12f43af870d066a 0x2af42698abf05f6 0x128439783e51572) (w 0x2a6c20787690866 0xf841e548778ee2 0x21dc2a98077124f 0x1db420784a10866)) (q (w 0x6ea2e9ca9b0ba6 0x13e4224803b056a 0xccc1c083850a16 0x1cbc2e9876b0776) (w 0xad62508a9b0ee2 0x125a2e9c63b0649 0x235c21b463b8cd2 0x12fc013834890ef)))))) (q (q (q (q (q (w 0x1312550c4bd11af 0x2aac1cd4ab1868a 0x12f443f84c49557 0x154c2ad8a8090ff) (w 0x1d403b806b0ef6 0xf2c28383850712 0x2a6c27d87710666 0x2a6a540c4330942)) (q (w 0x194c1fa4ab987fa 0x2a0435ac6b50d6e 0x1da419a8a9b0756 0x1dc4250887f1572) (w 0x2a0654d83e1056a 0x5ac00784db1515 0x13e422485870076 0xe0428383850aa6))) (q (q (w 0xeec1e383330c8e 0xad443f8a810ed6 0x128454d87710e5e 0xd9c55584f8856b) (w 0x1312323c4a1001e 0x191c540c345111a 0xdac55d46478942 0xd240c584c49517)) (q (w 0x8341078a8b0006 0x128455084cf02ea 0x141439786469517 0xee41f285531516) (w 0x140c19983bf0776 0x1dc439782b50a0a 0x1b1215ac4a11536 0x1d7c4dc826b028e)))) (q (q (q (w 0x2a2e06e83988c8f 0x13d254dc56b0b61 0x3741534aab9092 0xd745014ab98ec2) (w 0x15bc10685549407 0x2af614084289577 0x10ea561c08f0d89 0x2c42184ac581ba)) (q (w 0x18fc19240b1880a 0x2b1e1ae84428c7f 0x15442ac82350b0d 0x2b2e13a830a9593) (w 0x1d8a566c9b90615 0x2a1c3b04acf861a 0x14da543c0dd019e 0xbdc3af4ad1838a))) (q (q (w 0x14c256ac76115a7 0x19c43304ad7898e 0x2a7654e876095b3 0x196a568cad109e9) (w 0x274124465b9096 0x6841588ab89097 0x2b343b14ab983fe 0x1d841cc82a0959b)) (q (w 0x7fc0d082b11572 0x33c0698a9c9573 0x2b6e23885b0953b 0xdaa54fca9f092d) (w 0x2b7627884ef007e 0x16c2555c3671555 0x2b862b88adf88f6 0x114c571c5b10ef5))))) (q (q (q (q (w 0x2743af4ae5889a 0x2ba61f4849a95cf 0x14ca575c46910f1 0x239c2d84aed898e) (w 0xabc0e381ba95df 0x103c2ca8aa095e3 0xd642db8ac915e7 0x1dc4552833306fe)) (q (w 0x13bc01f8af10aa2 0xad449484a10ab2 0x131c2c54af58e5e 0x16945458a6895ef) (w 0x1af433886b30cc2 0x2ae43b0861d0c4a 0x16dc3bd84530562 0xccc1ae837f0ed6))) (q (q (w 0x1dc457a876d154e 0x2bc41a885510ab6 0x12842ac84ef007e 0x187639782b51252) (w 0x492330c4cb0a61 0x197435b86bd8bce 0xc3a397c4390cbb 0x2a743754a8b84c6)) (q (w 0x56c10e4aa78872 0x62e0ab818a843b 0x160a2bfc4b30afd 0x12cc2c245838966) (w 0x128e0ae84a28b0b 0x6f20ddc1590375 0x56c10f41bd82b2 0x16062598580843f)))) (q (q (q (w 0x86210dc15b0435 0x12cc454421982b6 0x161e25985869153 0x136a28ac4b10a29) (w 0x12c428c44db895e 0x22b60ad88ac8a33 0x2bc24f7c04913dd 0x5440d64ab982b6)) (q (w 0x132625384c8835b 0xd522b3c4ab0acd 0x12ac2b44355863e 0x159625585648ad3) (w 0x822105c1530415 0x54c103420982a6 0x13fe25484fe840f 0xeca1dac3210769))) (q (q (w 0x53c0be43b38642 0xcde18e833682fb 0x245224fc155093d 0x1d644954915894e) (w 0x228e0a988a29257 0x25b2537c31f14dd 0xc9c4a2496d82ba 0x29f60038a7c95e3)) (q (w 0x22e2c5c50001 0x16fc00045c78b8e 0x62e080008b7f 0x5822e0c5ef02c1) (w 0x17cc0b045ef8be2 0x5862fb81608be3 0xc922f9c6390649 0x1a3429343258c7a)))))))) (q (q (q (q (q (q (q (w 0x149e34885268bef 0x176a2f0c6b70bc1 0x19c42ee45db8d52 0x178e33885e28bbb) (w 0x190a31cc6af0ce9 0x1abc2fd463d8d5e 0x190e35886768bf7 0x17ba2dfc6b10b7d)) (q (w 0x1ac42f945ef8d62 0x635080008be7 0x174a2f8c6a10be1 0x1a3c19245d38d42) (w 0x171633385c4864b 0x180a31fc6670c7d 0x18a430846038c52 0x171e31485c68c23))) (q (q (w 0x3a0abc157001d 0x574007416782ce 0x5660ac800e82bb 0x3a0adc15b001d) (w 0x1c2c007416582ca 0x199e3aa800e8c53 0x3a338c753001d 0x1d6400746758dd2)) (q (w 0x3e3a7800e8cef 0x5d2003c00702e9 0x340ba400b8016 0x1294191849e801b) (w 0x127e25684a282eb 0x2bc2251c03b12d9 0x12c453e468d865e 0x11342408aa68d1f)))) (q (q (q (w 0x1a86319830c8d23 0x862354c1f90375 0x13140b786af8312 0xac41e583470376) (w 0x2222358c07702b6 0x1c3437586ad153a 0x131c09e81430b16 0x1ade3bc8aa1085a)) (q (w 0xc5c2c688730ec5 0x131c0c485370c8e 0x56425e84c510fe 0x1de435b83c507fa) (w 0x1ac42a9855b15e6 0xd64196803f0936 0x27dc1ae876b06fe 0x13bc3b8861d1252))) (q (q (w 0xf2a358c2b50942 0x1ade03b815b068e 0x2a8a374c61f0545 0x2e43af470b81a6) (w 0x2c003815a8173 0x1c3406e8a3e8e9f 0x1d4e0a1813b0d8a 0xc2a3aac4810935)) (q (w 0x1dc2a94759857e 0xe1429b48738796 0x29f60468a5092db 0x1d7a551c2ff0e19) (w 0x2443868aa785fe 0x2bce1fb808f15e3 0xfda57ac2c10545 0xa8a57cc58f1206))))) (q (q (q (q (w 0x2bf615f8afb819a 0x179a57fc1270e19 0x186c12446e98dd2 0x2c0e0678aae9603) (w 0x1562517c3e3145d 0x2942582c55307ca 0x24bc21e4b07813a 0x2c26092870c925f)) (q (w 0xe5c585c03906dd 0x2c3e25a8b0d873a 0x14843b3896b0a2e 0x11ec51787730ee2) (w 0x14843b94b1188d2 0x263a58ac6b11627 0x2c5e298853903a2 0x16744b58b0f961e))) (q (q (w 0x21143a94b198866 0x1d8c17682750616 0x8c43b0849b0626 0x16d415c82a903a6) (w 0x1de458c877b15be 0x106c50b87690d8a 0x1dc41998b11080e 0x155458a87670d62)) (q (w 0x51452287628ea7 0x126c095870d01f6 0x3ea58cc7610196 0x86424d82ff0216) (w 0x2c643bd85b50462 0x111c4a582b300e6 0x15540ff87530ed6 0x1ac43b883331622)))) (q (q (q (w 0xccc1f58b150ece 0x1dc41998aa50ee2 0x16d40e985148ea7 0x1d4a56fcadf154b) (w 0x1d4e3b8833307c2 0x49c04d80950b8d 0x25564aa830c9623 0x27bc58ac97712bd)) (q (w 0x169c46e843a9633 0x2c6e164845b01a6 0x169a05cc0b90e19 0xb045654b1d89be) (w 0x234e46985a69597 0xf2a58fc3ab14cd 0x171c33d4b2180e2 0x169c2f281249647))) (q (q (w 0x2a4e17b8a928bcb 0x1acc3b182d10b4d 0x10ec3b088d505de 0x2c9622d8a9d1636) (w 0x225a593c6b112d5 0x210c09248978756 0xc2c595c62b1653 0x213a596c0dd0582)) (q (w 0x2cbe3b082c1109a 0x29742f3890f1639 0x120437582c90246 0x126c04e80dd089a) (w 0xbbc0a3875f0ec2 0x290c1524b1d85e2 0x1d84521c0dd0582 0x252404e875f05ee)))))) (q (q (q (q (q (w 0x1d9c1cb833509ce 0x1c343b4835106a6 0xc3c42c85909663 0x2cd629884c71667) (w 0x2c9424d81430dd5 0x228a592c4fb070a 0xa941518095034a 0x18ac421886d0246)) (q (w 0x1d8406e82c1061a 0x26e4132826f05ee 0x2cc45928b3504e6 0x1dbc3868b1d0ec6) (w 0x229a58ec7690a7a 0x145c263859110b2 0x1d8c3b089b90936 0xbd417d82ff027a))) (q (q (w 0x1dc43bc842d163a 0x167419686b10ee6 0x289c4ae4b1d8ea6 0x2cba513c6c5011e) (w 0x1b140478a2705ee 0x2cbe2908766964b 0x2c94386812f0736 0xe0424d83170ec6)) (q (w 0x108c29885390a2e 0x1dc43b48b1d0996 0x1d4c2ce86b10ee6 0x2c9618b8536963b) (w 0x21f41a083810d1a 0x2cc619685210ece 0x2cd41c0887d165d 0x18ac4534b2f84ea)))) (q (q (q (w 0x2ce61c08b34966f 0x1b145988b2f0ec5 0x2c7420784110ef2 0x1d4c59386b10ee6) (w 0x34003895e963b 0xeac2aa4b2f8016 0x130a59dc1ff1663 0x2cf619a84c702ee)) (q (w 0x15cc0e682f705d9 0x2bbc2db85370c8e 0x1d8c4b5850d166a 0x10b424d8143028e) (w 0x1ac419687710ef2 0x2c743bd875308fe 0x2d06286896a967f 0x11fc3588b3f1536))) (q (q (w 0x2cfe3a98b1d0ef6 0xe045a1c3130b6d 0x14345a14b4590fa 0x2d143b383a50eea) (w 0xc2a5a1c47f0936 0xae4263885b90b6 0x2bbc2db85310ab6 0x1d8c13a8b270a1a)) (q (w 0x1de420886c51686 0x2c743bd847f0ee2 0x2cfc2078b3f0ea6 0x1bac0678a3e963b) (w 0x2c9e0a381450d8a 0x10ea52bca570a61 0x132c28b465d8cba 0x14c427d88d2967f))))) (q (q (q (q (w 0x2ad42f448d38996 0x23141788ae6956b 0xe94592877495cf 0x110c1ab83810ece) (w 0xcb40a3842d0782 0x1122592c46b0936 0xd5c1cd86351346 0x268e3b985210ece)) (q (w 0x16dc26781cd03f9 0x2d0e28685310a6e 0x1ac4216813d1345 0x1dac235849b065a) (w 0x25aa4d1c753163a 0xe043b18779166a 0xf04362844304ea 0x2c943b189a30822))) (q (q (w 0x2c743b5846b0d62 0x1d824d1c7790ea6 0xc2c37582c101de 0x2c9613a8a5394a6) (w 0x25ac26583170a71 0x2d1e178875e968b 0x2d162358b450935 0x168c0d283db11c1)) (q (w 0x1d8416082a50b4e 0x294c136827105ee 0x210c30f890f0c56 0x1d943b78a3f0bce) (w 0x289c22480cb0e5a 0xe04224812b0e1a 0x25ac265853109f6 0x1d8c24d84230d8a)))) (q (q (q (w 0x1dec2358371168a 0x134c00548e18ee6 0xc6409f859b01f6 0xc6608582e105ae) (w 0x1c32513c11d0291 0x108c18c8a270256 0x112424d810b078e 0xe0428985b50886)) (q (w 0x1da44708a9b0ad6 0x1dac23589a3081e 0x1d4c3588771163a 0xc661a384048257) (w 0x10e2289c8dd0871 0x13ec56e46b1953a 0x1acc2a085a1093a 0x10e432f88d50d2e))) (q (q (w 0x23860488af88ea7 0x10e24d1c7711411 0x1b140678a3f1482 0x289e09f81470e1a) (w 0x16924c0c9810b4d 0x144e16480d30a26 0x1c2c10281290171 0x169435d85ed0ba2)) (q (w 0x15743b082c901a6 0x14fc21c40b98116 0xc3a529c5a50e16 0x9d404783f70ca2) (w 0x4ec3b186c50e1a 0x24ca57cc1450286 0x1d840468b1d840a 0xbbc362875f0c8e))))))) (q (q (q (q (q (q (w 0x2d160a388c505e2 0x157422d82d1135d 0x2d26091870c935f 0x14625a5c2dd0b69) (w 0x2d3e27c8b4d8396 0x26bc3b14b5189de 0x2ad60478ab496a7 0x4fc38683b1164e)) (q (w 0xfda593c1470d8a 0x268c24d4b558122 0x238613588e096af 0xc2c315890115e5) (w 0x1dec13a85b50572 0x1bac5938b530ec6 0x1b145ab83b115f2 0x101c20d83eb0ed2))) (q (q (w 0x1de44d187710666 0x29ea579c12b0eee 0x2a4c3af4b27811e 0x9d42ae88e114aa) (w 0xc2c4e6858e9527 0x196448086330d46 0x1c340678b4496a7 0x2d5e0a2813f0dd6)) (q (w 0x257a591cb2302e9 0x110622088870c6a 0x2d66124853f0b1d 0x1c32323c75f0c8e) (w 0x51c09f86c5164e 0x28ac43c896a96b7 0x32c5a2849a9457 0x9d44778b24968b)))) (q (q (q (w 0x1dec2ae8b450ec6 0x23be2238a4d139e 0x215c178864707ed 0x28fc2f485cb11f6) (w 0x191e09f870d011e 0x210c592c62b14c1 0x1c340798b18968b 0x191c3b18b45147e)) (q (w 0xf451588ef0936 0x110c22386c50196 0xf8420d83eb0ed2 0xccc579876b080e) (w 0x1ddc3bc89a30ee2 0x116c05c46478256 0x28ae06681248173 0x257a289c45b0a25))) (q (q (w 0xcca579c0f701e6 0x2c6632387710832 0x171c5aec649066d 0x2a9655285b096bf) (w 0x32c2234b618aee 0x2d461b18b5096c7 0x294a5b2c0cb155d 0x10e2529c45b01a6)) (q (w 0x2b8a5b3c0cf08b6 0x16da571c55b0aba 0x8ec2c14b698476 0x2db6010840496d7) (w 0x215c5b7cad70b15 0x123c3488b718cbe 0x2d22348c3850aba 0x22c05c85ed05f6))))) (q (q (q (q (w 0x12d42c584050d5a 0x2a7429884ef098e 0x147429087750ee6 0x1a441d583b10ed2) (w 0xe141bf84810dd6 0x2c643b3849b0aba 0x18fa05cc12b0eee 0x5d421b867908ae)) (q (w 0x25f41fa85410726 0x131c2c586a31202 0x13742818b710a62 0x1a461d8855d06e2) (w 0x10da05cc0b90ef1 0x2dac2db477596e2 0x238c58c4a9d8b62 0x2e63b580b90ef6))) (q (q (w 0x1dd2471c37f09dd 0x1dc4597477586a2 0x2cbc2678530965f 0x2b942db857305d6) (w 0x1154375844d0a1a 0xb8448d876295cb 0x14dc26781cd165e 0x14342d982b90a62)) (q (w 0x113454485b69693 0x23ec1c883f49513 0xe3c21b4b6b8cbe 0x64c2644b6b96d6) (w 0x1d84102875e8327 0xec45b54b7185fe 0x1214243833296d7 0x2a1c37585b716e7)))) (q (q (q (w 0x151a543c771019e 0xd4421b4b75893a 0x12841d584ef16ef 0xfa45104b798c3a) (w 0x13fa5bdca9d1443 0x2df62d085a50386 0x12f2343c68709fd 0x2e0619e8b7f899a)) (q (w 0x162c2d084c71341 0x2e0e1d584389343 0x2e025c2c1750a85 0xd342984b878942) (w 0x2e2e5c382b49713 0x13ba5c6c4a11591 0x8ac2b34b8f8942 0xee42a84b918b22))) (q (q (w 0x2e560c084c29727 0x162a5c9c5711725 0xb9c5674b919722 0xcf42614b978572) (w 0x2e6e2b985529733 0x2c5c5c6889710c1 0x225e1938329099a 0xfd41fc80610769)) (q (w 0xad4266886080c3 0xed60738448856b 0x64e2c581930b1d 0x64a5a3cb470ec5) (w 0x1a8c5cec5f30cfe 0x2e86075895e973f 0x119e2e9866508cd 0x174e281835d09dd)))))) (q (q (q (q (q (w 0x22e216fc2df0015 0x19541fa4665899a 0x2a8e55189b89747 0x2e964fd80ed0925) (w 0x18725d3ca830b49 0x2ea63b88b8d0652 0x133451b82570985 0x1a245be4bab867a)) (q (w 0xca45d246898c7e 0xf0430e8369064e 0x2eb60e381ba974b 0x5f25d7c3690891) (w 0xec27c4bb18bfe 0x12fa5d9c3690892 0x16da5dac4c5069a 0x2740934bb7855a))) (q (q (w 0x125a5ddc75f1773 0xafc48d4ab7956e 0x2efe2328496977b 0xb5e15c82d71599) (w 0x12845c7837f15b9 0x2f060ff8248959b 0x2f0e05780a512bd 0x2f1622480750799)) (q (w 0xcb4235835d1406 0x108447786c4978f 0x1db4323848f11df 0x2f261c687790746) (w 0x64a567c2f1159d 0x150c0ba86390cfa 0x1474567875f040a 0x1ae4319897d10ae)))) (q (q (q (w 0xb242d286bb0d66 0x1574226846f0dd6 0x19f61d1876d0ef2 0x1b145498b5b0ec5) (w 0x1da43bc849b0842 0x2a4e1d583a30eda 0xca42bf867d1792 0xe8c3b68bc70c8e)) (q (w 0x191e26e877b0eee 0x1de43b2876f0d21 0xe8c3b68b190ed6 0xec457c849a8cfb) (w 0xe8c3b687690ed6 0x157428986eb0ef2 0x1da43b583b10ef6 0x238455346918ef2))) (q (q (w 0x108406e86c50e1a 0x1dac1d8855d0ea6 0x1a4422684811346 0x1dac1d885130dd6) (w 0xe8c3b6838d0c8e 0x1dec3bb855d0ed2 0x51424d45138ef2 0x1d842898b128c8f)) (q (w 0x155406588f28a27 0xad42984691888e 0xad6095834b069e 0x1db23a9c34b10c1) (w 0x144e28983a3056a 0x2c4a4d1c08f07f1 0x241e545138a26 0x144c2474aa786d6))))) (q (q (q (q (w 0x1da45e3867c8a27 0xe8c3b68b190eee 0x2a4c477467d9626 0xe8c3b68779071a) (w 0x2d1a477c3270eee 0x163c362826b04ea 0x168435c88570842 0x1134266853109f6)) (q (w 0x15741d1876d11de 0xca42bf87790eee 0x2b4a477c77b0cfa 0xec421086c511c2) (w 0x15743b488ef0ed6 0xe8c3b687790eee 0x144e3bd85130cfa 0x144a33ec9650315))) (q (q (w 0x2c4c1d1876d056a 0x71402242b5891e 0x14dc27784a30212 0x140c224838b09ea) (w 0x1dc424d8a0f06ba 0x4262358a0e808b 0x9d43b985031669 0x283c20886c50a42)) (q (w 0xe8c3b682b50ee2 0x144e3b1848f0ef2 0x2e624c840d0171 0x23be19384cd162d) (w 0x1db415a80451625 0x215c4d040458746 0x2d5c3b549a1921e 0x1de43bb849b008a)))) (q (q (q (w 0x1161d1876d0a26 0x2c64022846b0171 0xe8c3b682b5071a 0xe8c3b682b5081a) (w 0x10340954045891e 0xe8c3b682b5008a 0x2e649686b0808b 0x11454e85071681)) (q (w 0x143454e42b5865a 0x1db415a8b188a27 0xdb422442b58746 0x29341e6800900ea) (w 0x1143328b1286db 0xad615a848f0d63 0x14843b98665091d 0x1143b882b511ce))) (q (q (w 0xfda022c3a30eda 0x4aa15ac4211586 0xe8c3b680450d62 0x140459a4045891e) (w 0x11dc23983328d63 0x13e41c28b4c88e7 0x14043304a9389de 0xbfc013867c9587)) (q (w 0x19f626584bd097e 0x16c2569c0270315 0xbec5b84af98a1a 0x12fc56984bc9683) (w 0x2d1e059895e95a7 0x13ba5a6c4e90a61 0x10241994b578a06 0xec0dd44098826))))))))) (q (q (q (q (q (q (q (q (w 0x2d6e27784f90a16 0x2a825b8c4d10979 0xcca5e4c4bd0696 0x14c25e5c425083a) (w 0x2f142214bcd8a06 0x14244ba85b6978b 0x2f3e283833292eb 0x16da5e8c0eb088d)) (q (w 0x9e42cd4bd385ce 0xd745384bd58af2 0x2f5e16c85b494e3 0x28b65168507176d) (w 0x16da5dbc19b0a71 0x2f6e2848bd985d6 0x2c625eec1c503f9 0x250a5efc329065a))) (q (q (w 0x12d427749438a3a 0xba41758b2e97c3 0x2a1e543870c97c7 0x1baa5f2c2c11235) (w 0x2f9e226845517b6 0x123a4a1c9430089 0x29dc3b88a17179a 0x1165898943008a)) (q (w 0x21da247c3c70ab1 0xb0446949438756 0x2c4e0e985b494ef 0x48a5f4c8530ce5) (w 0xe042214beb811a 0x11d454d4bed870a 0x2fc65f4849697df 0x2fce1e08bed0811)))) (q (q (q (w 0x2fd62b7820f0aa9 0x2fbe2048bf317dd 0x15425f9c50f0b65 0xd641cb487390e6) (w 0x21ea5fcc34117ef 0xb245294bfb86a2 0x1dc45fc840894a7 0xe5a5fec0450ece)) (q (w 0x2fec21b4bff86a2 0x2fee48088d507ea 0x300e3b38c018c76 0x1145fe87690762) (w 0xcb45e24c058eee 0x12d45a8cb511526 0x301e1b183970996 0x302643c83e11789))) (q (q (w 0x30143b58bfd180d 0x25aa603c0450ece 0x1db46038c0b8996 0x32c0998b08980f) (w 0x24041fa83ab0896 0x125c33986690bda 0x1d9c1cb839b066a 0x2ff4606c769008a)) (q (w 0x1d9c602876b06c6 0xd0425e4bfd808a 0x2e8e1d88ba2980b 0xeac2988bed162d) (w 0x125c334890107ea 0x1da45d1876b066a 0x25ac25e8c05066a 0x1d9c6038bfd093e))))) (q (q (q (q (w 0x2e8e3bb876d008a 0x302a5fec3e110f1 0x1024022876717f2 0x2fe43b34c078ee2) (w 0x247c4b54c0f808a 0x1dc42048c07181e 0xec4600491f9746 0x247c603c7691803)) (q (w 0x1ddc3b680450ece 0x303e1ab887c923f 0xe74608c9ef1611 0xff424b86730bda) (w 0x23a422180cb0786 0x1dc4204847506ae 0x3032609c0450ece 0x3056022876706c6))) (q (q (w 0xccc60bc3571789 0x3066212841d1216 0x19f419a89a30e19 0x127c605896b097a) (w 0x19a44808769182a 0x304c60c86c5092e 0x1d9c3b8891f0ed6 0x247e5d1876d008a)) (q (w 0x2d7a5d1c3590665 0x10e400c802d00ba 0x2d7e1fb83f5086e 0x112c0658af31611) (w 0x18d419a83f50756 0x72c0dd4b09872e 0x2d1e5a3870c9817 0xa54609c8431155)))) (q (q (q (w 0x306628485b2852b 0x62a60dc365072d 0x2d84199425184a2 0x30761968c1696c3) (w 0x11225a8c36316a1 0x49c5a34c1f88e6 0x10145a3c08b003a 0x17b446a84370756)) (q (w 0xd9c24b86730cd2 0xd0443e839d06a2 0xcda610c0450ece 0x308e1fb83f50032) (w 0x1d9c3b68c21180d 0x2bfa603c777008a 0x2a7257fc08b026a 0x2d7a610c3330a0e))) (q (q (w 0x301c3b54b5f8762 0x19ac4d0866c980f 0x13e2612c4971343 0x30a61b38c279092) (w 0x14043328a21084d 0x2ff61f48bfc9857 0x21f2616c33b072d 0x1143b38c2f86c6)) (q (w 0x1db46038c15180e 0x2d5e1ac8b56980f 0x1124220c0750881 0x1dd260ac36310f2) (w 0xdfc05883ab15c6 0xdbc0c5832d0702 0xd3c01c801f10fe 0x1de43b8887d073a)))))) (q (q (q (q (q (w 0x13140cc8777123e 0x301c24f8c050682 0x2b8e3b580450ece 0x62c1db80b514cd) (w 0xd9400f833312be 0x21f41ce834f06ae 0x30c60cc83410ee2 0xd0460284c515c6)) (q (w 0x1143b38c07093e 0xec40228c0295c7 0x15746124c038ed6 0x30346014c338ef6) (w 0x1e2606c7770ed2 0x49436280cb0106 0x17b43b1870d14c2 0x94c17882ff0c66))) (q (q (w 0x62c33983bd04ae 0x7c24b833312be 0x12f41ce8199099a 0x1143b38771098a) (w 0x2aa655484968107 0x111c06580f30e1a 0xccc1de8c331216 0x20c1a2833b12be)) (q (w 0x30341ab836512d6 0x300c02287670ee2 0x20e3bb849f0ed2 0x20a601c55d0b49) (w 0x247c3bc876d15c6 0x219c24b4083980e 0xb941708b2e90cf 0x2b8e0658124923f)))) (q (q (q (w 0x2fea603c53f0491 0x13942a34c0d8762 0xcca61ac3ab1867 0x7c0c54c37877e) (w 0x2a5617b8a949873 0x30ee31f869d0ac9 0x124a61ec37f1411 0xc9c1948ba51742)) (q (w 0x187443c83430896 0xc3a1a1c3c106c6 0x1cc22344939372 0xd9c1cd49b98aaa) (w 0x2e962b685509743 0x21f461fc3810a61 0x1dc42048c418996 0xe62621c0450ece))) (q (q (w 0x13ec2d38a951776 0x19ac2f6890f0a62 0x310c3b484970ce6 0x1dec55684cb0eda) (w 0xccc26a8b168733 0x2eee51d889e952b 0xcca1ccc3990ef1 0x310e28086651442)) (q (w 0xc5424b8be90ec5 0x13544b4859b04b6 0x311e5db859a988b 0x143c1188b2f0996) (w 0xf8451085b50aaa 0x1dc45a4833307d2 0x31162b58c450ad6 0x143c29b81cd0b65))))) (q (q (q (q (w 0x1de462283989893 0xe6655680830eda 0xd0443e8b0b0739 0x1dac4a18a669617) (w 0xd441ad83571786 0xc9c196843110fa 0x162402287670eda 0x2de43b549438732)) (q (w 0xd0e1a18b8b170e 0x2c2c1e08b4714cd 0x21f41ce80390686 0x19a42f688d50682) (w 0x1db44a184970ce6 0x1143b38aad0106 0xc9c19684268687 0x1d8c17b84929287))) (q (q (w 0x1d9c2198b0e8927 0x304458a4b0f808a 0x252c22380cb00e6 0x15545d48b0f0ed6) (w 0xfac1f483e10aa2 0x2c3e2c480450ece 0x1dc45878897084d 0x250c3b48aad0106)) (q (w 0x17b41cc85890686 0x125c33489010ce6 0x138415043438eda 0x86244bc2c10b4e) (w 0x2b9c0934b0f8462 0x30fc58b4b15918a 0x29662678a58968f 0x1dac06e809d15a9)))) (q (q (q (w 0xe5c1b18125024e 0x30442868a8695ab 0xf14199876b13de 0x2bfc20283b90782) (w 0xe7424b86730bda 0xd0402287670ee2 0x2d22543c0450ece 0x16d252bc50d14ae)) (q (w 0x2ef415c86eb090a 0x15c42498761061a 0x2c543b18a570666 0x17b431987690ee2) (w 0x125c33688570ce6 0xf045864493950e 0x17b457f8a371886 0xce41ce84970ce6))) (q (q (w 0x1d9c24983270ee2 0x2b545514a57808a 0x1d8c02287670d62 0x15cc1088554950f) (w 0x259400f8b2f12be 0x133429884c30a1e 0xe741cb80391547 0x2d7256ac0450ece)) (q (w 0xbdc3b080d91622 0x64386809d0ebe 0xfd41fb89ef1822 0x2c3456a83ab078e) (w 0x1cb43b2839d150e 0x19a44808b15064e 0x124c24b86730bda 0x1143b38a570ed2))))))) (q (q (q (q (q (q (w 0x1143b384930676 0x1db455683990686 0x23545af40838106 0xd0e24b86691202) (w 0x1a721b9c37314dd 0x30c426243998c7e 0x1cb61a08493980a 0x30124f7c0d90249)) (q (w 0xfcc4a44a578996 0x2b562268c14950f 0x1db404184530ed6 0x25ac57fc0450ece) (w 0xd141cf4b118ef6 0x2d7660a896a9693 0x1143b38ad50105 0x114c396876a95ab))) (q (q (w 0x1da43bd876d0106 0x305a396c0450ece 0x23c3628bcb083a 0x132c25e8335150e) (w 0xfcc24f811d0ee2 0x32c1de8446950f 0x7c199812512be 0x12f41ce84c5099a)) (q (w 0xeac5e84b5f8ee2 0xcd41a283f512be 0x2c241b2835716be 0x1dac23286eb089a) (w 0x210c022876708a6 0x14a42ae8b9f1202 0x1db4041845d08c2 0x2a1c3bc876f0eca)))) (q (q (q (w 0x20c229876b089a 0x1cb402287670eda 0x2c443bd8aff093e 0x2d042a2472d8eee) (w 0x1de42ae8b9f12fa 0x127c3b2876f0cfa 0x111c1d58a970a52 0x1134073844906c6)) (q (w 0x1c3402287670ed6 0x119437587770e5a 0x20c229845d08c2 0x2ac233ec76d0ef6) (w 0xf1c5e8472d8312 0x6241a284c2950f 0x133444684c2952f 0xeec4af8333068a))) (q (q (w 0x1124223836506ae 0x167c3484aff8ee2 0x132c3bc8b9f0ab6 0x179c42184c30c3e) (w 0xe742208c11003e 0x32c29487650ede 0x257c1a280ef0ec2 0x2b544b58aff01da)) (q (w 0x19f4543845d08c2 0x114c3b584650dd6 0x20c226876d0ef6 0xf3a33ec0450ece) (w 0x745338b0987c2 0x21f41ce803912be 0x6542614b118682 0x2f8c26785331683))))) (q (q (q (q (w 0x2c25bcc5010b6e 0xcb408c818b00d6 0x2c2c5888383003e 0x13140cc887d073a) (w 0x2f8c1a0849f097a 0x12f452b8b810332 0x2ab45bc849f098a 0x1154375867d089a)) (q (w 0xd043b680830ed6 0x2c63b480450ece 0x295e03a806d14cd 0x1d9c3b480b11622) (w 0xd9c0dd40b1808a 0x2f9c54484ef09e2 0xd3c43f4a898a02 0x18f46114b11897a))) (q (q (w 0x195c34c4b798c1e 0x156c5cb85b49717 0x1a6c3198b969753 0x12742db855b0a82) (w 0x2ab45448501139e 0x20c22a86eb089a 0x1ddc05883b10eda 0x19f402287670ed6)) (q (w 0x2cbc5ea818a9787 0x14e4298819503a2 0x132c25e84bf068a 0x144e196851297a3) (w 0x24043198ba9173d 0x2c3419a83f50cb2 0x11343b2876f0a26 0x1de429484550dd6)))) (q (q (q (w 0x1144227896b17a2 0xec45e1849f0106 0x19f405887770ed6 0x2c602287670eda) (w 0xd0456a849f0925 0x124e02287670162 0x2dc256acad50161 0x25941284b718676)) (q (w 0x12f425f859b068a 0x2d8419984cb0aee 0xafc152425196e2 0x2f0e56a896a9753) (w 0x187c5cf853f0545 0x179c42182bf08c6 0x4943b187610dd6 0x1c3417882f701d6))) (q (q (w 0x7c099818b12be 0xeb43b687650ede 0x252c3bb84930ed2 0x9443bc84470196) (w 0x11341d5844306ae 0x2f0c29487710106 0x13140cc80b10cfa 0x127c0228767097a)) (q (w 0x1143b3839d15aa 0x96c29f8a548267 0xc0c15f82590546 0x210c4368b150ec6) (w 0x247c1814b158ec2 0x156c12d85b504b2 0x2c543518b9f0b22 0x1d943b784c70972)))))) (q (q (q (q (q (w 0x1ddc2498769075a 0xd5c12887790196 0x14a43b88ad5093e 0x3e457984431786) (w 0x1bac231807300da 0x4cc1a2895f01d6 0x11341d584471296 0x2c433e80450ece)) (q (w 0x2e7248fc0830eda 0x21b442b82a30a7e 0xafc567862b0c5e 0x247c56982f10ec6) (w 0x1de41d687650ede 0x1dc424f835704a2 0x1d842318bc30a52 0x257c07586eb01f2))) (q (q (w 0x110c09983451296 0x11341d584470196 0x1ddc56a867d0106 0x1d9c05884930ed2) (w 0x12fa099c76d008a 0x4cc267825192ca 0x4ce56a849f1786 0x23ec1e9837916f1)) (q (w 0x2d7c26685e90666 0x62c17f870d12d6 0x131425e8199003e 0x11343b2876f0ee2) (w 0x127c24987690106 0xd941ce813315aa 0x1143b3839706ae 0x6540c540b18162)))) (q (q (q (w 0x81461982a0923f 0x1d7c15c82d70ec2 0x156c2da82b9159e 0x144c19983d3173e) (w 0x146c1bc8bd10ef2 0x18cc2e8869512d6 0xfd432c86531202 0x1dc405883350676)) (q (w 0x20c22687650ede 0x1da402287670cfa 0x2b543b9849f0926 0x22e2058c1330eee) (w 0x15245f1861d09b2 0x2a2428089cf0b6e 0x2ab422a86eb089a 0x20c33e80b10ed6))) (q (q (w 0x4ce02287670eda 0xb5e269827f0b35 0x2b940228b0b0ecd 0x2c40418133155a) (w 0x124e3b6876b0cfa 0xeac21a88f30aa9 0x18ac436890107ea 0x28e415c8b970ec2)) (q (w 0xcec19985710b6a 0x1d9c3b88b0d066a 0x1154375844d008a 0x2c40998aad15ca) (w 0x1db4041867d0ed6 0x21f2099c4930ed2 0x110422144938702 0x24fa30ec35711d2))))) (q (q (q (q (w 0x2cbc3b0c3450312 0x1cc118895f0432 0x252c2238555055a 0xf1c2208afe8edb) (w 0x16c42da850f0eda 0xd942a48aa28883 0x13341cb839d097a 0x1dc430e83330676)) (q (w 0x2ab4220c4410ae2 0x4cc33e8083089a 0x20e05880450ece 0xfd2058c3b107ed) (w 0x2e343bb41338762 0x24b421b83ab0762 0x2f7c3b881270bce 0x1da4386808f0106))) (q (q (w 0x1db62ae8a548cfb 0x23c3b7c3b114f5 0x25ac2498b348ee7 0x283c3bc827517f2) (w 0x20c3b98769081e 0x124e3b880450ece 0x24fe0478b45024d 0x107c20687790ed2)) (q (w 0x1dac24987770256 0x2522249c6c50106 0x1da41cb808f066a 0x1dc450b840f06ae) (w 0x157443a49498e1a 0x25243bc827512bf 0x1b140a287630276 0x25aa4a4c49b0286)))) (q (q (q (w 0x3054193834f162e 0x124c4a487770256 0x4ec0a187630e1a 0x1d9c041849b028a) (w 0x2382249c77b008a 0x28e62ae89498762 0x1d7c51c88610eed 0x1dac226867d05fe)) (q (w 0x1b143bc834f0ef6 0x285c507876914be 0xe5c1a8846f161a 0x124c2408b190696) (w 0x1dc402287670106 0xe6c1ac896a8927 0xe5c1ac849e9473 0x21d2544c32710fe))) (q (q (w 0xd043b34aa384ea 0x2e43294aad808a 0x2ab43b483b10266 0x126c248868d066a) (w 0x1143b3808317be 0x1bac3bd876b08b6 0xd0454440b98926 0x2a263b880450ece)) (q (w 0xeac535812d14cd 0xe0424f8775098a 0xd041ce839706b2 0x283c3bc855d1512) (w 0x1143b38083081e 0x1dac22d853d0ee2 0x2e424986eb0ef6 0x1d8c3158954825b)))))))) (q (q (q (q (q (q (q (w 0x1da41d88a2717f6 0x1143b38083025a 0x1bac3bd876b08b6 0xa9205cc0b90926) (w 0x303c507412d91b2 0x1dc402287670106 0xe5c1b1896a8eeb 0x255658c834b0ef3)) (q (w 0x14f40418bc712d5 0x1143b3808312aa 0x2c5a4aac0b90eea 0x2c641a7834b1466) (w 0x2a262358c16944f 0x2f7c3ba8955144e 0x14f402287670106 0xd8c61640b98172))) (q (q (w 0xd44097867c8eeb 0x1b14586839d072e 0x107c20684210696 0x1dac248845b0936) (w 0x1dec022876717be 0x4ac19384930dd6 0x124e04180b90eee 0x1d9c1a58a270ef1)) (q (w 0x1ddc0958327008a 0x2e624980830172 0x1c32249c46b1789 0x28e433ec773025e) (w 0x239c24d87690d8a 0x1143b387710172 0x285c20784230106 0x1de60418771083e)))) (q (q (q (w 0x126a3bdc8e71841 0x1da421086c50cfa 0x20c1a5839d081a 0x2bc233ec0450ece) (w 0x197c47d83f7056a 0xd4433e844d086e 0x1da436283970762 0x1dec20684210696)) (q (w 0x1dc4022876717be 0x1ddc3bc80830172 0x19f61a58b0c856b 0xad63b582b512d5) (w 0x285c362c50d0cc1 0x1dae04180b90ee2 0x1dc458c88e70a25 0x1dc63b580830172))) (q (q (w 0xc9c1a586651619 0x1d9c15a87710ef3 0x239a15ac0b9008a 0x218458647718cca) (w 0xd3c19380450ece 0x20c15a812b0696 0xad42368b5c856b 0x1143b380830172)) (q (w 0x289e53584c092ab 0xd2c1a78c15093e 0xad4236861d1632 0x20c02287670172) (w 0x7f40ca84c09473 0xd2c4b48a39027e 0x2a7458c850f069e 0x127c4aa876b0c3a))))) (q (q (q (q (w 0xad42368c150936 0x1d9c0418bdf0172 0x11044b5413f808a 0xad4236813f182a) (w 0x1143b380830172 0x20e1c285b2808b 0x2e624d841f11cd 0x92a09fc5730b69)) (q (w 0xe1429842b58c36 0xfac2c244418666 0x154a30ec59b0b0b 0xe0c02347678942) (w 0x1dae06984388707 0x55a43fc4a110fd 0x1e0a4aac02300e2 0xea43c44a398746))) (q (q (w 0x2b3e1d48790955b 0x2b563c785210f05 0x2f92572c2c10ef9 0xe943c14af188a6) (w 0x2bfe1d1878895e7 0x1e4254fc465153d 0x147c4654aad955a 0x9d43ca48cb8a3a)) (q (w 0x2c6615f830c962b 0x1e5a5aec4a109f1 0xe743c14b5f85a2 0x2e5e16485a696f3) (w 0xe6a5ceca8d1359 0x21340924b9f8096 0x35406c85c69787 0xc2c11585a497a3)))) (q (q (q (w 0x26cc4d64bdf8596 0x11f41994be38582 0x9b4185447d8902 0x2c3994be78576) (w 0x1bb25fdc78d001a 0x2d7e240847f16be 0x2de628e88cb16f1 0x2bfa608c55d0a81)) (q (w 0x2a8c3634c15883e 0x1dfc1d187890842 0x1574292875f03ee 0x22e43cb8c150f2a) (w 0x21843c9851d0f22 0xd3c1a585210f1e 0xd3c28e87910a72 0x30560f184c29547))) (q (q (w 0x1e3c4b485230ebe 0x305e1a5834f1172 0x247e00f81e5123d 0x130c48f8539159d) (w 0xd3c5518783073a 0x13a42604c218696 0x14e4298891f1863 0x1e4a619c783072e)) (q (w 0x232c38788610ee6 0xd8c3c38c330f22 0x23ba465c783072e 0x1e3c28d8791182e) (w 0x1b1c3c2839d1196 0x30843c48421081a 0xd3c1a58aa30f06 0xe740f784c49197)))))) (q (q (q (q (q (w 0x14843c185230ebe 0x2c32551c49f0f1e 0xfa41f583e11372 0x79c29b49b9865a) (w 0x26e41998381182f 0xe402787331546 0x232c3c68397073a 0x146c3c885230ebe)) (q (w 0x26e63c785210f06 0x2a8e2ae84531849 0x1d7a610c00717f5 0x30043c14c2583be) (w 0x1e243c2845316d6 0x19842818a170812 0x26e43c68ac30f2e 0xe4c3c14c018f26))) (q (q (w 0x23546068133086e 0xec42d086b31202 0x4ec3b9870e981b 0x1e14606845b0dda) (w 0x297c507849b0d8e 0xfa42ae8aa30f12 0x140c28083330f2e 0x26e4465878d09f6)) (q (w 0x284c3874c0d8f26 0x116c06d87890dda 0x10dc21e844d08a6 0x13bc33c83510b8a) (w 0x6424e817500be 0x4cc1fb85410a8a 0x137439887810762 0x1b1c530877e9427)))) (q (q (q (w 0x1bb424d8411028a 0x1134229845b0f12 0x15041d786889867 0x2df4342863902ea) (w 0x1e1461985a106f6 0x23544be890f1426 0x1a8c35286331202 0x1e042ae858b0d5a)) (q (w 0x14a44dc84dd0f16 0x303429884c70f26 0x30921d7cc010f2a 0xe5c27a87830a4a) (w 0x1e5c621851306fe 0x1e546068537075e 0xebe4dc878d1802 0x1a1617c89ad0ef9))) (q (q (w 0x1d7c29b81f70efe 0x2b943bf46898a4a 0x13ec2d182f305f2 0x1a94319890f0d12) (w 0x1d7c2ae858b0d5a 0x144a344c4c70a4a 0x14e2509cc431216 0x2df62658ae5982a)) (q (w 0x284c3cb868915c9 0x14943af8b7d0f2a 0xebc3c38a330f06 0x26e4465878d0f26) (w 0xfac1f08550875f 0x774292875e8d13 0x2d5c29b89290f06 0x131434483330a06))))) (q (q (q (q (w 0x232c3c683af0942 0x2fdc3c143af9372 0x1a143cb4a138a3a 0x13a44218a210c56) (w 0x1dfc3be84c5113e 0x1e1c17982f903de 0x1e0c28f875f17fa 0xe745bc870f0a3a)) (q (w 0x1e0c5098333072e 0x26e41d787910a3a 0x1b1a1d7c78d1196 0x157457b46858ee6) (w 0x284e25086889373 0x16d2572c04b073d 0x155417c8b17161e 0x24ba57bc4b5093e))) (q (q (w 0x1e4c06e81330762 0xbe4344870f0efa 0x2bdc1d783350602 0xfa41a88009075e) (w 0x232c19983e107d6 0x1e3c28d87910f1a 0xd9c3c383410f0a 0xebc5cf836506b6)) (q (w 0x2bde5d0878e925f 0x15743ca841d0d09 0xec432986950a82 0x1e5c5fe87870266) (w 0x140c28087930666 0x30a427a849d0942 0xd9c19a88cb0f1a 0x2bdc024870f0f1e)))) (q (q (q (w 0x1e441d783410f0a 0x24bc3af85230a3e 0x310c5618512883b 0xd0c22684530f2e) (w 0x1cc43c0878d0f26 0x212420e46858f1e 0x1d7c291878f06ce 0x2b2c3bf441d925e)) (q (w 0x106c0a287950d8e 0x106e1f4849b0832 0x13d4497c1df0a6d 0x2bde25a85309597) (w 0xe6a587cb570a06 0x2df627a8b7983da 0x1df409986511359 0xbcc17c87870efe))) (q (q (w 0x1e141ac832d178a 0xd0419a84a10f26 0x19462838797070a 0x24c609983b11261) (w 0x2df43288b7909f1 0x1e4428f875f06b2 0x2df2328c3af161e 0x2c3e229843706a2)) (q (w 0x163c13a82f30efd 0x297c3ca86c70aba 0xec45878789142e 0x24043518653125a) (w 0xcd45fe87870266 0xccc5108797075e 0x2c3e3c688cb0ca2 0x285c3ca89b90a61))))))) (q (q (q (q (q (w 0xd445f049b98f1a 0x1e2422984370a62 0x1d7c28f87911372 0x194c49683b1161e) (w 0x1e1c09989010d46 0x1e5c1d7833517fa 0x232c32883331442 0x2c3e3c989b98f1a)) (q (w 0x1a1620c86850f11 0x19ec20d8611040d 0x163c3c481750446 0x157455185450a82) (w 0x1ccc02b86850f2a 0x137420e838d068a 0x1a8c34a86590c66 0xec45b386ed1202))) (q (q (w 0x1e140998653125a 0x1e1c1d783350f26 0x232c328833317fa 0x2b8c08c42078f1a) (w 0x81c28c81d503a6 0xfa42ce8b670dda 0x19642f683b107da 0x1e1c0998653125a)) (q (w 0x232c328833317fa 0xebc19a87930f1a 0x213a103c785161e 0xdd40178a6f0136) (w 0x374498843d054a 0xec439882dd0efa 0x24b432c85d10bda 0xae43cb81330ca6)))) (q (q (q (w 0x297c51f86c68447 0x33c49884550f12 0x1ccc02b82230dda 0x81c3cb85b5068a) (w 0x1e1409986590bda 0x10741c683af066a 0x1e1c1f583e909ba 0x232c328833317fa)) (q (w 0xebc1a087930f1a 0x88e1a083ae840f 0x106e10383010e1d 0x15743c48a170f29) (w 0x13ec2d385a308a6 0x1df43bf82c11372 0x310c3cb82fb05ea 0x106c3af851f0f22))) (q (q (w 0x1e140998653121e 0x1e4c103870f0446 0x2ff43c383af066a 0x1e3446586510666) (w 0x1e144d186c6840f 0xcd43c68a0f14be 0x284c1034223875e 0x19443c688cb0666)) (q (w 0x106e1b18c08840f 0x28fa249c4930665 0x3cc387822311fa 0xf8436384470196) (w 0x1e341998a5f07d2 0x1ccc1a087851196 0x194620e83af068a 0x11ac24983c70885))))) (q (q (q (q (w 0x1e34328832d06ae 0xd1439983411196 0x168a249c41d075e 0x15743c9465189c2) (w 0x12d424b85571342 0x1a163cb8b1708ca 0x7c625c852f03e1 0x2fec0a582370191)) (q (w 0x7c429c81f503ee 0x28842da850f037a 0x1b1c5e587950d0a 0x241c38786ed11fe) (w 0x32c07980eb00e6 0x148c3af8335088e 0xd043c2851b0f22 0x81c3c783450e66))) (q (q (w 0xe542498789083a 0xf841f583ed075e 0x1e3446583570666 0xd5c19983e113be) (w 0xd1439988cb0f1a 0x110a0a5c41d075e 0x52c0f8c44900ea 0x10741d783450e66)) (q (w 0x242c59f84268297 0x1e34249814b07d2 0xd0428d87911196 0x52e1d782070f1e) (w 0x1dfc4218b5f1349 0x1bb40fb80cf024a 0x198421384810a6e 0xe141bf8a0b0e1e)))) (q (q (q (w 0x232c3c683e90666 0x146c3c885230ebe 0xebc103878f0682 0x155a249c14b0f0e) (w 0x1e4c1d5855b0422 0x215c09983f50b16 0x155e315862f1202 0xae416885b70f2d)) (q (w 0x7cc5fd8557061a 0x14dc26384cf096a 0x17922abc3350a62 0x14343cb82d108b6) (w 0x1bb4067855709f6 0x51c0a1870f0efe 0x250c216849b027a 0x148c3af88cb065a))) (w 0xd043c2851b0f22 0x81c3c783450e66 0x52c3c3841d075e 0x2abc7950926)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696149510),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(34,1425454),(48,103375628089504463476916294),(65,1139544860976062652),(88,1540294300586926102),(92,1139547610225057952),(132,1026944424931451095),(143,235847324745750),(144,391851654179446810),(149,1094498417932353582),(150,1562782060006162458),(153,1540294300586926150),(159,1139544311153000629),(165,120410416267318),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(176,14905419600110310195234),(177,92918531571846),(178,95117554827398),(179,99515601338502),(186,23757406307),(190,1324083581899038726),(197,819750800968704134),(201,1693551380105429104),(214,10994736874783114616842),(218,8670739917045080899614),(221,837765199746654346),(222,1053944578930204810),(248,120960977551507),(257,16616688732438838669006218255830958086),(259,129206509289526),(260,11289920813158069854226),(261,11289920815357093109778),(268,837769598330101906),(269,1089973376620331187),(270,1089973376486105234),(271,1089973376620322962),(273,12618586368495891955743),(296,132506722255017),(329,1116998273120780440),(330,292764765795901465),(346,1950089428668301334),(363,136905573720233),(367,68915893012521213693763723),(396,118211594076295),(402,1805998431794724930),(411,179225630400518),(417,284755528881373902946924249122),(426,12175328513094859710474),(438,599233709292125307270466224332),(441,32039412249651836778266630),(449,111611974099082),(460,1679897642228351042),(471,13289046070),(473,12470404365078758055954),(474,990912328102043805),(516,136904500240588),(525,8929282598548832698575),(526,113811668426806),(544,8892375604000712196296),(563,307039356319764441765379588124),(569,1026942225773822109),(574,1026944424931295389),(582,1135030266232520860),(583,1094498968963268755),(585,121509927895094),(591,16242262243),(593,8929287106547042967691),(612,197919610052648),(621,1117024664621220008),(639,13429734148749316948012),(649,9335169527061703000269),(650,1080994218401956012),(651,9298244509318241878237),(652,1135039063399170220),(659,1819515829223014446),(683,1117006520800165942),(690,13724918087124272185396),(691,13724936101522781667380),(692,13724936103172250435636),(703,1135043461982863572),(704,1135043461982863540),(705,1117027414004367540),(706,138554908754100),(707,1135043461982617780),(733,14351864145614343323654),(734,120410415939723),(735,14499438098204019736582),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,3449143),(742,3481903),(743,3514655),(744,3547451),(745,1085496717980950733),(749,3449113),(750,3514649),(752,3416349),(753,3514653),(757,28789956630),(758,3547423),(759,14499591230488700059682),(760,14647165183078376472610),(761,1769969634775760962),(762,963869287847886934),(763,1765472633694568494),(764,16309330098),(765,3186983),(769,3350827),(770,3383599),(771,1364621477110235174),(772,1139536612692541596),(773,3547439),(774,3186995),(775,1747451636638908482),(776,3350835),(777,20871389240),(779,932353986195079302),(781,3547447),(782,9298280542513306992820),(783,3416379),(787,1693419988129865753),(788,711649014735487006),(793,3547457),(794,13893189767),(795,247613398103490317664657686534),(796,3187043),(797,27649646684),(798,3187015),(799,1824012830304206914),(800,1837523629186318402),(801,3219811),(803,123709823656093),(806,3187027),(808,14020088509751536091179),(810,23019135068),(811,3514711),(813,2842945),(814,414381198463459354),(816,16712081644),(818,139104396075209),(819,1089951383434608754),(823,3514721),(824,1080944184179867760),(826,702641815480746012),(827,1116972981198831736),(830,1053962173465329865),(835,14610325769466728251436),(836,16309305557),(838,8301989710103513186464),(839,76171071410338254386724999),(840,777500098112323837167787278395),(841,3121523),(842,3416435),(843,3449203),(848,29058670652),(851,544992733879042104),(852,72844901912760708811284618),(855,6862999541770378952839),(856,9335137998007966375992),(858,209462804234310),(859,8043735295270199910538),(862,27917541402),(866,139104932995277),(884,1292566082363998234),(901,11585118278274758623261),(918,124258706972807),(919,414381199000330266),(921,819735405792378934),(923,837749804301860922),(925,864771402066083904),(927,927821796849270862),(929,16980418748),(931,981864992377716826),(932,1008886590141939808),(933,7822338331537795268742),(935,8412526043962317013138),(937,133606435258569),(938,123708816752797),(940,1441187618846343197),(942,1135006073687965820),(944,1085481321932071047),(947,134156727967922),(949,12765561280206010277917),(950,4612231017208580898872),(951,517963990765395990),(952,9335137998015148335325),(953,517963990765395993),(954,129207314800841),(956,1139543211507310793),(957,626472622208501129055070486728),(1057,3383583),(1058,2629919),(1059,176473696845846),(1060,113813010866315),(1061,11437373169657520209951),(1062,19260776508),(1063,1288079525166702614),(1064,783720354011013254),(1065,29058670648),(1066,19260776504),(1067,3449209),(1068,3088705),(1069,4464634540573453680696),(1070,544999333566095416),(1071,8264979067335235330075),(1072,133606435258566),(1073,125358755643545),(1074,23018594326),(1075,25300836444),(1076,2892063),(1077,3088695),(1078,3383611),(1079,131951999328286),(1080,28186255416),(1081,9003105606939157643476),(1082,66528238641208),(1083,436899747497394250),(1084,1058466873409683663),(1085,13893189703),(1086,14430101706),(1087,74962367014719950161510598),(1088,113813078196363),(1089,131957099675745),(1090,8412670174545636294795),(1091,13892804747),(1092,29058392090),(1093,136354475212913),(1094,113812742398087),(1095,8855419025868775497821),(1096,10551947485560669921311),(1097,8855139778499468304443),(1098,13892698183),(1099,940929335145896711482962829362),(1100,131953878376506),(1101,131956429242426),(1102,131954281029696),(1103,157236270161951),(1104,1094477525801844870),(1105,282280554095039643588122443794),(1106,11437526296992653131814),(1107,1441220604597854264),(1108,1135043461982617785),(1109,157233854013465),(1110,837771247731761298),(1111,139104596893867),(1112,2629947),(1113,2398346977999235465258),(1114,4611978784842518511658),(1115,8154325639884241059904),(1116,139104396075240),(1117,123709823656089),(1118,127558516924591),(1119,1139547611231568050),(1120,21542199318),(1121,35738154688534),(1122,12952387614),(1123,5940563246797531381790),(1124,963850593868234838),(1125,13490372662),(1126,131955757424726),(1127,2892097),(1128,3121473),(1129,9187563984943204278332),(1130,3383643),(1131,8560307181378587918535),(1132,2842939),(1133,2580767),(1134,3121499),(1135,1134987379708313724),(1136,4464634531228745654297),(1137,1062978719844114637),(1138,1139536065151107225),(1139,1139536065151606984),(1140,1139531116141191322),(1141,139103322202272),(1142,3383607),(1143,138554640253129),(1144,2629943),(1145,1414228693312036890),(1146,2810167),(1147,1292563883072208918),(1148,16980418780),(1149,3449175),(1150,2810143),(1152,3383639),(1153,3088727),(1154,1292563883072307222),(1156,9150548936445525671993),(1157,1139536064883155144),(1158,2892119),(1159,3416445),(1160,9150593972441799458873),(1161,131955221053470),(1162,197919139815464),(1163,113262583488576),(1164,131955221332032),(1165,53332488495164),(1166,7084265876919165763648),(1167,100067437764751),(1168,1400652473420890154),(1169,18136064257745605194104854),(1170,1139547611231699122),(1171,119861130453138),(1172,133606502391978),(1173,74959267578856266007511130),(1174,3416411),(1175,132506990272683),(1177,2066283061724846440470),(1178,1135044010932404336),(1179,14430101646),(1180,238046348001302),(1181,1121524414682103894),(1182,139104395829424),(1183,544983388029968409),(1184,132504440135849),(1185,136354475983053),(1186,68917073707743966135894176),(1187,47833453682710),(1188,36574286205931623916429337),(1189,990912328639307915),(1190,131957100101662),(1191,128656686170142),(1192,1134992872366907451),(1193,8929061886975671803965),(1194,116009685147786),(1195,9298212941231439749181),(1196,113262583087151),(1197,113262583988288),(1198,35737886253078),(1199,563016481592844344),(1200,16309330130),(1201,8670987641972487217325),(1202,16174620839),(1203,16711983288),(1204,16174882992),(1205,16108044462),(1206,132505983885488),(1207,128657893621807),(1208,128657894260832),(1209,9298167939323382202461),(1210,1139539913106604205),(1211,13892698247),(1212,1116976274834137143),(1213,3039547),(1214,3383667),(1215,1445719259778662450),(1216,14020610960294868123708),(1217,118211392684167),(1218,864792845160399020),(1219,209461327659064),(1220,4612208486566060326968),(1221,8412701704141611303112),(1222,2842935),(1223,1135037413930401964),(1224,113809588076679),(1225,226503757889592),(1226,292766965087748122),(1227,136353804820632),(1228,2028404384168011861222355525255174),(1229,1693481561117065272),(1230,1693419988063002680),(1231,9298275992726473170974),(1234,27649384508),(1235,9150639008432972570679),(1236,13651153631026661179442),(1237,4464580470988974899222),(1238,175930249584699),(1239,4612231017210325770269),(1240,9298167940976341516444),(1241,1445688469694529562),(1242,2398346977999235399706),(1243,9150422825756194070571),(1245,6863008486290155315225),(1246,3121467),(1247,129207784136843),(1248,131956428505167),(1249,129207784038539),(1250,175929981149239),(1251,131955220553806),(1252,1139543212648317098),(1253,111834973429807369564209202),(1254,139102985822269),(1255,1139544862318485724),(1256,7084261359569871495198),(1257,13651108582383788974135),(1258,131956429406286),(1259,2398346976349900914710),(1260,2066283061724846440473),(1261,4464359791307088150553),(1262,139100838338653),(1264,139104060407989),(1265,11585073225236054728730),(1266,1103514963975757970),(1267,16175169737),(1268,133057014022241),(1269,1139545411738575036),(1270,9298086821201158496334),(1271,157234122448907),(1272,1058466323049865370),(1273,124258102853737),(1274,9150449786876590481433),(1275,125358487208136),(1276,131954280882240),(1277,1094495120404332698),(1278,118211393175694),(1279,1013430326440575130),(1280,1026944424931451080),(1281,1058469622188753101),(1282,7084252354570109820987),(1283,118211594215559),(1284,125359158296776),(1285,113813010899103),(1286,8412701702492075417800),(1287,125359426822348),(1288,968389382498336903),(1289,16309379285),(1290,8412701701392362438810),(1291,136904500322508),(1292,125358554316999),(1293,120410617782426),(1294,1026942225236984008),(1295,139104060407869),(1296,16980476117),(1297,120960977641674),(1298,15975290228387871080479),(1299,8560307177529760137374),(1300,117661570228358),(1301,157234122448925),(1302,9335110968170442760379),(1303,133605831188693),(1304,1094498968963555482),(1305,129207314800838),(1306,1139544861244612796),(1307,118211594494102),(1308,113261912268854),(1309,19261038684),(1310,436899743470403606),(1311,1288077324264357913),(1312,2842911),(1313,4612095881731566288927),(1314,4611978784842115702810),(1315,134156727967954),(1316,1292566082363932698),(1317,26296350451642499535708185),(1318,8634067138824709456076),(1319,20871110678),(1320,252231819058208790),(1321,940939013525403965817992208413),(1322,544999330948808760),(1323,118211392790675),(1324,132506990420137),(1325,16712081584),(1326,3394610777814538117142),(1327,125359426732185),(1328,175929981149209),(1329,1288061931101593622),(1330,564565645462391544464620978314),(1331,118211594543254),(1332,12765709902292852490266),(1333,932353986195153054),(1334,436899747497394202),(1335,262466865186225991416331452422),(1336,1139539913509396685),(1337,1139539913509298381),(1338,1544765462205054998),(1339,9187563984943204278331),(1340,7859141725703172726934),(1341,47834258989078),(1342,252231819058208793),(1343,132506319249577),(1344,15168299143),(1345,25569271900),(1346,563013732344275035),(1347,1094495670428213395),(1348,73148314107924214735036621),(1349,175926222970905),(1350,1445724207111176252),(1351,4612172457769041354808),(1352,1139536065151377561),(1353,9298240006267967611082),(1354,76171514199766513722491084),(1355,127557241856135),(1356,8966176068551625236614),(1357,1139547611231781084),(1358,9335169527061367455956),(1359,563003284097794077),(1360,1044959372726878408),(1361,8891893660009596985435),(1362,9335151511563212128460),(1363,65894353330339971014951115),(1364,53332488216602),(1365,129758144356491),(1366,131956429209654),(1367,1288077325875011610),(1368,124258706833543),(1369,307044495029306091031446962228),(1370,1292580927314321433),(1371,436899747228958742),(1372,851278747542053002),(1373,1121529911972389045),(1374,75263897376242569917702327),(1375,136904365760681),(1376,1121529913046130869),(1377,139104932995307),(1378,12765561280205473407007),(1379,1058466873409683661),(1380,76171477315282266889027794),(1381,1085497268340605103),(1382,8966180598542350631118),(1383,131953609941046),(1384,1085497268340605101),(1385,1044959370579132584),(1386,128656686366774),(1387,16175169641),(1388,3514715),(1389,1139544861982810325),(1390,8707921672962785788108),(1391,626471413208890032881827225804),(1392,1139544312227045589),(1394,932356186829086859),(1395,869290391432970263),(1396,15101239456),(1397,8670983144970466771151),(1398,132506990280809),(1399,9335151509363786260680),(1400,563003285842698299),(1401,113261912399926),(1402,11585118263981107462170),(1403,132506990698695),(1404,1139544862318362829),(1405,11584825526706189361181),(1406,11584848044704326213661),(1407,123157516771382),(1408,1950089428668399638),(1409,10551947485560401289245),(1410,133605831123122),(1411,391843957598208031),(1412,133055538421906),(1413,1053962174002225356),(1414,1053962173465329862),(1416,1117024664285888710),(1417,1139544862049927341),(1418,9150404751430072582169),(1419,1135039612953886924),(1420,175926223003677),(1421,4612172457219889520669),(1422,34758794281953104282992662),(1423,118211392749651),(1424,981902380739747991),(1425,32040186972370535933100038),(1426,226507516026905),(1427,47834258989081),(1428,27716214810),(1429,21542199322),(1430,4612095881731566403615),(1431,810743601982406702),(1432,134156727500883),(1433,66527433334840),(1434,1085497260689072184),(1435,1855551770315939896),(1436,8892253993060165754936),(1437,134156726722611),(1438,7047012391),(1439,9298280541963685757149),(1440,127556637827241),(1441,9335137989767267352750),(1442,157788039290905),(1443,1135039612953886923),(1444,113813010628743),(1445,1139544860908806301),(1446,1085496718383669451),(1447,76171182140359338062610634),(1448,623994928667413969166757707983),(1449,12655605966224876904504),(1450,1540278906819895321),(1451,1085496717980852429),(1452,931024605758256125913531342870),(1453,71032730754029767500349595),(1454,133606435012778),(1456,626472924366164552817562976456),(1457,120960977616923),(1458,1288114711418036255),(1459,12765709898993713274909),(1460,1139545411738632373),(1461,517964540790104143),(1462,968389378673074311),(1463,1693485966881136756),(1464,136904365957321),(1465,1139536064882999453),(1466,1666456664415027250),(1467,1558357077675171922),(1469,1139547061408858332),(1471,132506319397062),(1472,132506319511753),(1473,1558361475721682970),(1474,13652184952592550150194),(1475,1094507216374522057),(1476,132506990485703),(1477,3039575),(1478,76171477315286115313942738),(1479,133606502392010),(1480,113652751979878864227467348),(1481,1139544311555875029),(1482,127556637876393),(1483,14020088505352482938909),(1484,127557778874534),(1485,1139544311555596466),(1486,4612172457769041363003),(1488,129206508961931),(1489,8670996651920655474888),(1490,1121529913046376658),(1491,563013731606036540),(1492,11584848044703789326362),(1493,1085485721790783671),(1494,851282595832750218),(1495,1058466873409224843),(1496,1819479540909793286),(1497,1058470172011749515),(1498,15168250022),(1499,132506721919145),(1500,157236001693727),(1501,436899747497205791),(1502,436899745752375325),(1503,193522435891229),(1504,1396214294534086678),(1505,35738154688538),(1506,8929215044004330766538),(1507,8929282601297611768013),(1508,127558517178574),(1509,136904500150425),(1510,132506923630797),(1511,9335119983616638746824),(1512,123615100291544634567647238),(1513,1139540462862344349),(1514,1139547610493149365),(1515,1139544860908806325),(1516,1139540462862180509),(1517,1139539913106366621),(1518,864788446912536744),(1519,14020966716625669070901),(1521,562985691508981786),(1522,563003285909807163),(1523,1441187618846318617),(1524,23689961528),(1525,1288059732078313497),(1526,130306826453197),(1527,9335174031210213761239),(1528,53332488495160),(1529,1139544862318100653),(1530,1121529911972421813),(1531,129206509478086),(1532,129207046365389),(1533,6715425585332478853174),(1534,129207314849999),(1535,13893156939),(1537,14020088512500852293692),(1538,127558517186767),(1539,93696068076206599713513494),(1541,1067455377946534026),(1543,120410953343181),(1544,13651153631026661310546),(1545,227052842377241),(1546,127556637827247),(1547,132506990272655),(1548,1139544861915447469),(1549,120410416398475),(1550,8929215044004330725581),(1551,8412701696994047139994),(1552,8412535051711327567926),(1553,1540410298795180110),(1555,1058470171139195019),(1556,129207784562827),(1557,9335169526511544565974),(1558,13893189833),(1559,129207314866383),(1560,8744815164407733076134),(1562,13651540937295543025707),(1563,8966144556550051135635),(1564,819750800968704143),(1565,297140974715023048832253968436),(1566,125359158288584),(1568,1121528812796502221),(1569,1139543212648333516),(1571,1121530463808979113),(1572,139104597450925)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574519,get4 s2574519 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574519 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1964363863314c1 0x1c3c3c6822314be 0x52c20e836f1416 0x81c3c785230ebe) (w 0x179617485b48447 0x1e5c376850f17f6 0x1df2342c45308aa 0x15540ff82170546)) (q (w 0xfd424b8793086a 0x21b4480866f0266 0x1e24186862b0c62 0xd043c283350446) (w 0x10741d783450e66 0xf841f5814b0f0e 0x23fe3c688cb0666 0x240409986890f25))) (q (q (w 0x12d434284970cd2 0x1e4419a8539099e 0xd043c283450a36 0x1e1c1d782070f1e) (w 0x1a161f584930296 0x1a140f985b5131d 0x232c19983eb0926 0x1d7c28d87910f1a)) (q (w 0x1a16103878f0a46 0x8fc55182110f25 0x7cc12d879717f6 0x14dc59a85b9099e) (w 0x1e2415c86850a62 0xd14399822311fe 0xfb4249814b0f0e 0x1e34465833307d6)))) (q (q (q (w 0x146c3c882f30efe 0x81c3c785230ebe 0x1e542ab83af083a 0x1e2411b86848447) (w 0x14342bc8a170b36 0x7d45fd86610f1a 0x14e40f983af068a 0x148c3af82230996)) (q (w 0x81c3c7851b0f22 0x1bb4074811887db 0xae416880810efa 0x114c469842914ee) (w 0x1ccc1a088cb092a 0x124c0a58787083a 0xebc1a281f517f6 0xe24196879703e6))) (q (q (w 0x1dfc33083ed162e 0x88c265853903ee 0x146c3c885230ebe 0x251a040c2070f1e) (w 0x1e2421186c7011e 0xe04505870f0102 0x132c33083ed162e 0x1e441a087850446)) (q (w 0x1e3c291851b0ebe 0x2061d78335040e 0x2bfc0a5cbcd142d 0x14843c7878d0996) (w 0x2043c1851d0f22 0x88e0408a38840f 0x1db21f6c17f097d 0x2bdc278441d8582))))) (q (q (q (q (w 0x14843c783af03be 0x14943af851d0f22 0x1e4429b80810f06 0xebe04087830a3a) (w 0x1df4249c2750839 0x1e4c17982f90efe 0x297c3cb8a130d8e 0xebc28185010666)) (q (w 0x81c3ca82230f12 0x14943c787910ebe 0x2043c185210a3a 0x2c82040c78d1196) (w 0xca4217420787c2 0xe645c842238856 0xebe3c68c208733 0x19e08b80670235))) (q (q (w 0x10ae0e681d10b6d 0x10be5c784a1169d 0x2f242abc34f0665 0x154a342c4a11426) (w 0x492465c20f0ade 0xcec19948ff819e 0x1892498c8e9120f 0xea438e411f823e)) (q (w 0x14c1cd498f8e4a 0x268e48584469343 0x26aa4dcc2050a85 0x12f426284c702ee) (w 0x277e4d9830c9357 0x56a51cc26313ad 0x8d410c4aa380de 0x1f72571c5590aa2)))) (q (q (q (w 0x156257bc815074a 0x8d42ac4aff8782 0x1562587c3c10aa2 0x2c3e1e08b0f0432) (w 0x62a50aca1b1429 0x2c8625e84c50332 0x28425a7c3810735 0x1344bb4b5f87c2)) (q (w 0x13e460584ee96f3 0x2e461a784c296fb 0x131250aca371429 0xd045904a378682) (w 0x2f861d58546973f 0xa8c31285e3020d 0x16cc1c2848a97f7 0x25ec2a24c018b6a))) (q (q (w 0x302e10285449813 0x91a606c9671051 0x12bc6024c21840a 0x12944cc4c25895a) (w 0xd042614c338646 0x12c42988822987f 0x23b41234c45895e 0x842624c4b8c56)) (q (w 0xe545be4c4d803e 0x313e1f183cc872b 0xa84628c86d1349 0xccc1dd89a298a7) (w 0x315e26584be98ab 0x65c62cc3eb0b35 0x2e4262dc4bf15a6 0xcec4734c5d8676)))))) (q (q (q (q (q (w 0x318626a853098bf 0x12c421f840910e5 0xaa427884f90b6a 0x15ac2a885530562) (w 0x5cc2ab859a98c7 0x318c2abc219115a 0x15ac2a9855100ee 0x13dc1578218915b)) (q (w 0x16c42d9837f0462 0x1a2445644f78a0e 0x154c2a8807709ee 0x14e428c44f78ad6) (w 0x166c14881690336 0x12c45e58333069e 0xac446582ef09e2 0x154403b84f70aae))) (q (q (w 0x13e22abc6890aa6 0x20ea456c4f10702 0x1ea439287c1148a 0xe945f187ea98c7) (w 0x319e1d2879c98cb 0x318c6338c65122d 0x131435b84490196 0x6ec31a81870602)) (q (w 0x5bc0d081ff02b2 0x318e03b82b10432 0x30a459083fd0691 0x318a632c003036e) (w 0x140c63281bb05e6 0x5bc19383850702 0x1dc45682b10432 0xff40f484c498c7)))) (q (q (q (w 0xd741b088730376 0x8640b78c6309de 0x13dc2ab88ad0562 0x1a242a9855100ee) (w 0x1ee41d087b28aaf 0x31961d1881498c7 0xfda634c3a10f81 0xd744ff4c6b813a)) (q (w 0x1c5c06686f493ff 0x3343804c6d8f3a 0x13c2637c7a90e4a 0x318c3e04c718a0a) (w 0x31ce1d487b898c7 0xe8438b4c758f82 0x1464196887298ef 0xec54984ef0892))) (q (q (w 0x1c3334c79807e 0x1cda63dc8250016 0x1cde3d2800b000e 0x1e7263ec3a50f51) (w 0x3439b4c7f8746 0x1c00586288e6f 0x3206390800d0e42 0x1c005800d0e75)) (q (w 0x2c144544c838f7a 0xe8c3d948a98aa6 0x219c2c74c858f72 0x321e5da834890cf) (w 0x12fa644c4a10989 0xf8c1e54c8b8942 0x27ae4f58582991b 0x1e8a589cb130b61))))) (q (q (q (q (w 0xea44114c8f98fe 0x324e1d187ea9923 0x13c264ac3a30fcd 0x32660d78c978a12) (w 0x11a64dc3a30f45 0x27ac2c04c9d8712 0x271e1d189c68b03 0x27ae22984550e0d)) (q (w 0x1ea264fc3a1100d 0x11543774c6798ce 0x14042994ca18f46 0x324e649881a9947) (w 0x27564ea89c71381 0x1b3a2cbc5970a75 0x11944064ca58742 0x1f9a4f5c9eb0df2))) (q (q (w 0x157440449ed93da 0x32a62b585b2994f 0x1b3a32ac6550161 0xe1428a4cab874a) (w 0x2cc62ad8b30995b 0x32be40383a50fb5 0x32c619383290921 0x16d24b9c9eb12e5)) (q (w 0xc224f5c5b3195a 0x72c6404c4b9896 0x32ce0d78c70995b 0x32d61b480ed0891) (w 0x3202128c4d904a1 0x14c429c850f032a 0x14045b489ce996f 0x32e6265853296d3)))) (q (q (q (w 0x96c1428bf10e25 0x2fc622685790b36 0x1c5a5dbc4d7176d 0x16a42984cbb8746) (w 0x32f626b8bb70b36 0x1c4a65fc1f50a71 0x14042d94cc185de 0x285c5f8871c9987)) (q (w 0x2fc629887210a1a 0x132c5f88cbd1901 0x127c65b84be97e3 0x320445c8c470ad6) (w 0x15e42d84c478996 0x16d411b859a996f 0x132c5f88c470af2 0x311e1a9843a97e3))) (q (q (w 0x154c03b8409124d 0x136a65ec4e90702 0x67e2cc819f069e 0x244a2ccc4530e35) (w 0xd3c3a94cc594ce 0x1c340f5839a8ea7 0x1c94489851f06b2 0x1c845098333115a)) (q (w 0x245be4cc78942 0x33260c0817f0432 0x15642b78a991902 0x18a2665c4a10aa2) (w 0x154c03b854d18f2 0x331c25f4c798aa2 0x2e3c2838c790b2a 0x284c1998b5706b2))))))) (q (q (q (q (q (q (w 0xd141a084a10e42 0xd6461b4c798676 0x72c0d98b8f0c52 0xcec1a2872118f2) (w 0xccc1df8628986f 0x30dc27c88ad06ce 0xcec1a284a10e42 0x31e626984be986f)) (q (w 0x2e3c2858ccb1902 0x15bc19988ad06b2 0x1c8461b85510ada 0x30de19d83450942) (w 0x1b9422d86b50b41 0xf1c03a871b0232 0x18a235ac3ab0e32 0x8ec35a4cc79852))) (q (q (w 0x1ac439855b0b0e 0x1cac5648cc7078e 0x13ec1c283890a0e 0x1c841968359171e) (w 0x147c39246b58942 0x133c66484be998f 0x10bc0e58a991902 0x33262508b8f09f2)) (q (w 0x7540e981190dc9 0x1cac27d85191636 0x6bc26d8ad29637 0x284c1994ccb82d2) (w 0xcec61b86b5199b 0xcd43908341068a 0x133c66283488d6b 0x6ec0bf84bf176a)))) (q (q (q (w 0xfc35a84a11902 0x16dc1968ac8986f 0xd2450a8acd06d6 0x71c0d78ad3069a) (w 0x1cc0378c3702d2 0x1403b8211042a 0x13ac35a84a10e42 0x7346404c37807e)) (q (w 0x331626785b70a6e 0x333e0b482fd0375 0x15cc10c8cc509b6 0xcb435b8ac910e6) (w 0x13ac3908acd06d6 0x18a419f83471542 0x128435a803f186e 0x3346292870c998b))) (q (q (w 0x8646678c81035e 0xccc1dd85510aea 0x18a419f8cc506ba 0x1c5c2508721186e) (w 0xcca61bc03f0d6a 0x1284390835d1462 0x1adc2db8ac8998b 0x3314566836b065a)) (q (w 0xabc45082b7067e 0x1ad42508721186e 0xf2a157c03f09d6 0x18a215bc349000a) (w 0xada35bc347078a 0x18a261bc33306ba 0xc9c19f8add078e 0x156458286b7186e))))) (q (q (q (q (w 0x1c84275803f055e 0x18a2157c6b50942 0x2a9c662c3c706d2 0x2b242808912954f) (w 0xca419e833f154e 0x22b427886b50e42 0xd22667c4a1055e 0x14039806f142a)) (q (w 0x5a463884da99a7 0x18a41a3868f1542 0x15442ba857119a6 0x13c435a83690776) (w 0x22b46678333160a 0x334e2508721055e 0x1c4417c821315a5 0x320463884db1636))) (q (q (w 0xccc5828a2f09e2 0x33562508721115a 0x133c25f817f19a1 0xfc466a81690a32) (w 0xee45c985510aea 0xdac001803d0692 0x333c1998cd30e36 0xd4415784f1115a)) (q (w 0x1ad438b84a10e42 0x15442ba8cc8855f 0xcb458283b91726 0xff456443b98942) (w 0xd241dc83330a0e 0x2e3c35a87210006 0x2b221f8c4a1055e 0xd1c35b83b9179e)))) (q (q (q (w 0xabc5c784a10e42 0xadc2838ac88773 0xee450984a10666 0x2e3c35a872107e2) (w 0x15c434743f1855e 0xcb41dd85510aea 0x174c1d287248d1f 0x1c841a4868f0666)) (q (w 0x2e3c0e586b50e2e 0xfc425082af09f2 0x27ec01d83b88693 0xabc27c83f10692) (w 0x14e439242af8942 0xd2c1574349874a 0x2e3c2698cac855f 0xccc61b8aa1115a))) (q (q (w 0x128439086b70696 0xabc2b7856d0d6a 0x5fc54c81ba8773 0x320426984bf004e) (w 0x18a21f8c2af0942 0x12fc5698027042a 0xfc40b481af0b2a 0x15b43908333115a)) (q (w 0x12842ac82af0ade 0x155a1dcc3b90696 0x12841f8c553041a 0x2df45098c368d1f) (w 0x154c03b821905fa 0x155a5e7c4a10aa2 0xcfc3478bcf0426 0x154c35b80770c52)))))) (q (q (q (q (q (w 0x128439083b90aa2 0x154219fc2af0d6a 0x13e41b48721197a 0xabc19f81b309e2) (w 0x15b450c43b98942 0x32040d988ad0772 0xcfc390820d157e 0x28621dcc4a1055e)) (q (w 0x15bc10c8a99115a 0xc25087210ada 0xee4157833f0012 0xabc25083b90aae) (w 0x32040ca83488773 0x2a9a1a4c7170396 0x13e44568333067a 0xcfc00186b50e42))) (q (q (w 0x12841dc8b050ab2 0x2e3c35a83488d1f 0x320426984bf007e 0x15bc19f868f0366) (w 0x128415783b90aa6 0xcfe2668332855f 0xc9c21743498a06 0xee62b9834909b6)) (q (w 0x8342a98b050ade 0x6cc5c78b211902 0x1c84001803f036e 0x218425084c50332) (w 0x61c31441b3855e 0x15442a981bb00ee 0x6ea347c56f1196 0x1dc1078629030e)))) (q (q (q (w 0xee235ac5510aa6 0x320434786b50aea 0x66439081cb09d6 0xabc43084a1098a) (w 0xbdc0dd43b98366 0x25dc38b46b7830a 0x1c345908c4d0a4a 0x13140d9816f0d6e)) (q (w 0x45254cc4a1055e 0x113422986e5118e 0x231e21e843701a6 0x231c32f88570b15) (w 0x1c6c38c88e10d82 0x18a466283c500ea 0x2a640eb8187036a 0x1cac1d586b70e1e))) (q (q (w 0x8ec11e85731592 0x1ad4394855b0aea 0x1314390816f0d1e 0xabc43084c70942) (w 0xee45c783510366 0x6d635786288367 0x6d400282151641 0x14dc66341b5898a)) (q (w 0x32040e281af0e1a 0x13140cc83b90366 0x6ce15788610942 0x61c31483671225) (w 0x1404392851f0e1a 0x13c427c82af098a 0x86211ec4a10366 0xee60b7818505f2))))) (q (q (q (q (w 0x154c1dc851f0e19 0x66426d83290b0e 0x1c941578861098a 0x8f4456851902de) (w 0x1a3e25081b309e2 0x1344199856d0aad 0x6cc45682af10c2 0x2c6a357c7210942)) (q (w 0x84c38881b5007a 0xeec1f3871b0d5e 0x28bc58285510772 0x1a3c26883330ada) (w 0x2184390851902de 0x22b427882af098a 0x12840d984f906a2 0x284c1a441b5847a))) (q (q (w 0xabc4308721036a 0x6d625081b309e2 0xd2464082111609 0x13140cc872118e2) (w 0x6cc27882af10c2 0x21fa109c1b50942 0xcca11ec3290ada 0x142411e8ac909a2)) (q (w 0x1dc10885511902 0x218426281990e42 0x6cc45684f1055e 0x6d610981b50942) (w 0x8f664085090b0d 0x8f40b785730a31 0x154c582833309a2 0x13c44568213036a)))) (q (q (q (w 0x218426281990366 0x6ce39084a1055e 0x8d42a680770439 0x84e34985a2836b) (w 0x46c2db80311939 0x6cc3934031822a 0xabe26b8538847b 0x1c421dcc6030c95)) (q (w 0x16da2a6c2f705fe 0x11bc24d46038a0e 0x7fc2ad823e8c97 0x41415185a500f6) (w 0xb242f0861f121e 0x15f62be833280f7 0x1a3e193832d0851 0xe0a103c3ff040d))) (q (q (w 0xbcc57343838066 0x1abe2b88ada8d27 0x128a35ac00d0e9d 0x55461944a3895a) (w 0xd26258834882ab 0x2b22346c32d0d19 0x12ac61d470d92c2 0x1ade35b82588e9f)) (q (w 0x1cda463c4751459 0x161c2a947378f4a 0x745b64a2d960a 0x2a9e22684469533) (w 0x235e43084a111ad 0x1bd2564c3630735 0x12c456e4adb8746 0x12bc258853295cf)))))))) (q (q (q (q (q (q (q (w 0x12fc5da84da9637 0x13bc01f81ba96db 0x7140dd4bcf89e2 0x30ce4948b8f007e) (w 0x18a211dc23b0b35 0x264261bc04f0096 0xb246014991809e 0x13c445685189877)) (q (w 0x32f617685b4995b 0x1c005800d0ced 0x321c2624cc59052 0x1fe42ae87fc990f) (w 0x14c41c48b169993 0x33461b18634999f 0x1692669c50f0a6d 0x1c7246ecb6711ba))) (q (q (w 0x140429b4cbb9976 0x143c2c08bf299ab 0x335e2408a0e97e7 0x57266cc3a50fcd) (w 0x12b4003800b001a 0x3376006815699b7 0x337e41d855d106d 0x3386382845b1015)) (q (w 0x2d220f0c1e10735 0xd43144b49809e 0x10141a58a0899c7 0x27ce19a89f299cb) (w 0x150a671c01d19c5 0xeac5534ce78d2a 0x10e459885a4954f 0x33a60d987229663)))) (q (q (q (w 0xa2c2cd4ceb8e4e 0x33be102824899db 0x336a109c2130a85 0x33b62cd8ced050a) (w 0x33c613c827f19b5 0x316e2658c5b1431 0x33ce01d803f13f5 0x234618688d11805)) (q (w 0x32c1d58c09054d 0x3a604c4490886 0x207c006800b000e 0x34003815899eb) (w 0x2c003873e99ef 0xaba67cc7e1001a 0x24f41994cfb83f6 0x1434504493d8aee))) (q (q (w 0x135449e85b30b6a 0x13562c48c0d0a72 0x24f62d9852f0b35 0x227c504c0cd0df1) (w 0x24f426a4cfd824a 0x33fe2658ad2927b 0x33d40fc8523165d 0x2c00381591392)) (q (w 0x12cc2bc8cdb001a 0x7e467d82f3127a 0xbcc59744d589aa 0x272467a8523127b) (w 0x2c0038cdb02b2 0xb942c48c0d001a 0x14c2597c4d505c2 0x14ea606c4af0962))))) (q (q (q (q (w 0x135426b859b0b56 0x166a26acb2f03f6 0x37450445ab8ad6 0xa14287893c9413) (w 0x33d429184d50516 0xa2c14285010a1e 0x75c67f4b2f89aa 0xa141458cdb04f6)) (q (w 0xa2c142893d09aa 0x7e429b427b89aa 0x1b4453e8784927b 0x27404686d099f7) (w 0x13542cb85b29a03 0x2cbc13d82e503f2 0x34003874884f7 0x37437244d58016))) (q (q (w 0x33c377459781a6 0x1c44047879e965f 0x23c3c24d038d92 0x1352682cd010d8e) (w 0x3463d44d59022 0x341e1e08a1498f7 0x30f25a6cb4d0a2d 0xf0422389fb069e)) (q (w 0x342e04e824a9a13 0x2e6a686c0cd17d5 0x6c464b4d0f841e 0x3446131830a992f) (w 0xa84151802b0359 0x4441c381149a27 0x34565208b66870f 0x172c15281d90495)))) (q (q (q (w 0x345e2f385e90c3e 0xcfe5698b57067d 0x346633085031795 0xe5a605c3b11815) (w 0x13a42818a199432 0x15ec2658cff0a62 0x22e42bf4d1b82d6 0x2d5c25a8bf69a3b)) (q (w 0x347428089e70666 0xbc468d457f8afe 0xbc419f4d1f85e6 0x5ac68f857f0942) (w 0x10d42d2433f85e6 0x1a5448782a30a8a 0x184434f44358c3e 0x82611482090aca))) (q (q (w 0x1f8a2b2ca8d114d 0x297a308c5250a46 0x10443f986f70902 0x347e0048218951b) (w 0x2376168845b11b9 0x10ea690c3eb0859 0x146c3fb4d23825a 0x143c693c7f51a4b)) (q (w 0x210c44f4d2997b6 0x28663f98a189a57 0x1fba696c5ed113d 0x117431f4d2f8752) (w 0x34ce31589ac9a63 0x34d6230845d0c81 0x2ac2698c4611a61 0x24241874ab1830e)))))) (q (q (q (q (q (w 0x344c0af817c9a6f 0x33bc1028c21002e 0x1fda0afc86d11da 0x97c2e44d139a5e) (w 0xb642fa4d2f84d2 0x33244dc4d3985b6 0x261c2d149b98ff2 0x17042fd817c930f)) (q (w 0x6bc49445fb802e 0x1fb454386f69a77 0x34f6226845308ca 0x34d269fc36303e1) (w 0x18d44644d418b8e 0xa826a1c44901da 0x229a6a2c54312f6 0x3642dd4d479212))) (q (q (w 0x352e265859a9a93 0x1ed4629c2c118a5 0x1e143fc82051a9b 0x146c49d859a9a9f) (w 0x35463da88b51212 0x49a3b3c7670fe9 0xa945e88d538132 0x18ac69a884310da)) (q (w 0x1f2c484830b1312 0xb043c287410fe2 0x5fc63c4d558f6a 0x2b226abc4a118f3) (w 0x17c43434d5983da 0x2db41a485368be3 0x12840f481df097e 0x5ac2b785750fea)))) (q (q (q (w 0x12846ab8a2c8d0f 0x6bc2ce86870bea 0x6846a787f50ece 0x1fdc49d85388d0f) (w 0x357625a839c9ab7 0x14843ec4d5f8a72 0x1fdc0ef81ed1abe 0x77c6ad4d5f8a36)) (q (w 0x358e0a1849a9ac3 0x1e7c3438d5f0aa5 0x359e22689889acb 0xfc01d83cb0892) (w 0x28b40b781bd0012 0xb042ce8b050ab2 0x1ed44848d5f0f3e 0x1a1c6b2855b09ba))) (q (q (w 0x146c6b041bd8f3e 0x6f63cf8687037a 0x12fa6a3cd470f69 0x146c49d8d5b03ba) (w 0xa84436862b1a8e 0x6f43fc849f040a 0x1e140d0868709ba 0x6f63cf87b50582)) (q (w 0xd8c3f680dd14d1 0x34f46a1468786a2 0x350e22987ed089a 0x1aec6a3c633114d) (w 0x154c6afc55b0b46 0xb0449484a109f6 0x13d26b0c7b51212 0x35a62818d6586b2))))) (q (q (q (q (w 0x14143ec851d0fed 0x15bc19985f516e2 0x355c2ab88ad160a 0x1fcc6b089290942) (w 0x2f4433d4d618fea 0xa8c4dc801702ea 0x21b44be88a519de 0x16743a087cb11da)) (q (w 0x2cdc3fc82050582 0x1e143da87fb1212 0x17fc300815e966f 0x5c049802b0b8a) (w 0x91c67782a10546 0x264c10288ed10da 0x1fe416087410f96 0x140c1ae84f482bf))) (q (q (w 0x114c5e587ed0bff 0x112a300c7f311a6 0x13e43f6849d17c2 0xa8c34380cb01ba) (w 0x269443688d512fa 0x18043fb851d0fb2 0x108c3f746018582 0x57c13186d10c02)) (q (w 0x8143fa87b5166e 0x1c640afc7850ff2 0x3572300c1d71ac2 0x1fdc27d8531182e) (w 0x264e29087d90a36 0xeec4778a0d1a85 0x114c23287ed0dee 0x156c2aa89930b4e)))) (q (q (q (w 0x1374160859d0fe6 0x14843ec851b0fee 0x168c2708d549327 0x154a506c7b50582) (w 0x28344c9c55b1326 0xb04185862d121e 0x28ac37b4a0d8f6a 0x126c1f0842d0286)) (q (w 0x2cdc1c28a1c966f 0x357c2aa4a1d8fe6 0x287616084fb143a 0x287429884c70d4d) (w 0x210c50687ef11de 0x13743da82c10b3a 0x1a9e3fd851b0fee 0x168a506c4fb0cc1))) (q (q (w 0x1fdc1608a0d1326 0x79c1cd49938a36 0x14e43308381143b 0x264c3f78419152a) (w 0x18b4353890f1276 0xb043f9830b0c56 0x146c3fb85210fb2 0x1a9e2ce87b509ba)) (q (w 0x14e428881f50be9 0x15bc2b68a950cc2 0x96c4848d4b1276 0x1fcc28d87f70d4e) (w 0x180438c84dd0b3a 0x193c2b083b28a23 0x3745e885430a8e 0xa8c049809909ca))))))) (q (q (q (q (q (q (w 0x21b44be8cef0542 0xb04185862b11da 0x78c29c43b3840a 0xecc484893b097e) (w 0x1d043e5851b0fee 0x127c3c287f90f6a 0x1db43fc43b389ba 0x180428883b28ac3)) (q (w 0x6f638c879f037a 0x14461608d2b1349 0x180631285cf113d 0xf2a327c0dd0546) (w 0x6f2353c559160a 0x138c21d41bd8602 0x12dc29c44e38b4e 0x243c4968b308edb))) (q (q (w 0x2cc623786469327 0x16941bd83df0e9d 0x41623285a7020a 0x6f21bdc32d1511) (w 0x24a43fa41bd85e6 0xb042d3889709f6 0x8cc1c181189513 0x112410c816f0462)) (q (w 0x77c544844d150e 0x1fb4065862d121e 0xa8c06686f701ba 0xb04186862b10da) (w 0x1e7c0de81ff0f6a 0xe0e1d987188467 0xa8411981a102be 0x75c186862b10da)))) (q (q (q (w 0x1ed416081bd03fe 0x2912119c7190f3e 0x21e21d9c6f7019a 0x13e42a789f1021a) (w 0x2646a0410d86c6 0x243c12488970126 0x18ac31688ed10da 0x14e449d89090616)) (q (w 0x1d043f887cb0a52 0x1fd43da82c10f0a 0x1fd40d58d25112f 0x1fb46a681a1021a) (w 0x7fc3da82c10c9e 0x25a4199410d8f3e 0x32c2e98a311513 0x1fd43fb8a450942))) (q (q (w 0x4343ec85210a3a 0x50c3f7864f0fda 0x1ed416081ff0fe6 0x3344ca410d8f3e) (w 0x43459bc6f7132b 0x1e7c3da82c103fe 0x1b446828a38821b 0x25a42394a398f0a)) (q (w 0x68427c854f10f2 0xd8c0ff87f31a9a 0x35425f0c1bd0f3e 0x8d411788970356) (w 0x11ca0d5c7f503fe 0x6ac10c8a8711de 0x1fb42ce87f317c2 0x7fc3da82c10c9e))))) (q (q (q (q (w 0x13e20d5c79f037a 0x1fd41b184a11ab2 0x1fb40d587f70a36 0x7fc3da82c10c9e) (w 0x1a120d5c79f037a 0x1fdc44bc4a10ba6 0x1f64290851d0fea 0x193c3f687f30356)) (q (w 0x1c6411987b50582 0x6ae3cf81bd03fe 0xc2c5ef82650209 0x21b42f1862b0d66) (w 0x33423282a30c4a 0x1e143e581ab0dee 0x1c6429e87b50582 0x4163cf81bd03fe))) (q (q (w 0x291406e864b0fd9 0x43408287ef0766 0xb0438c8a390466 0x1e7c0de81ff0f6a) (w 0x57c0d08d4e820b 0x1e7c0eb81050706 0x2642dd41058e32 0x57e4608d10821b)) (q (w 0x2fea082c3010209 0x6ae16480cd08ca 0x1fd2082c2f30209 0x6543fb851b1916) (w 0x17d20dec1f5033a 0x1ed2119c2e905d6 0x133c6514383861a 0x1fd42848d3a8767)))) (q (q (q (w 0x178e66987f70a36 0x8cc325c1f51199 0x136429c48c18ffa 0x23545c1855489b3) (w 0x1fb418780dd0c56 0x8fc226847904b6 0x17d42b980870b6a 0x8fe0de823303e6)) (q (w 0x2ed2466c1cf0221 0x2f0a51cc17f0942 0x3343da8b83857e 0x41a5efc7190dee) (w 0x41e31685e1019a 0x14da2f0c0cd1705 0x23043f745af8b5e 0x15ac31387fa9183))) (q (q (w 0x11e446085b50ab6 0x210c42b884f0fda 0x1ff4187862b0c5e 0x211c18348c184c6) (w 0x12844928b6c860f 0x8fc3fb851b0fea 0x1ff43cf81e3037a 0x8fe38c87b5020a)) (q (w 0x13a419989690a29 0x1fcc2d885530702 0x163426383ec9707 0x156c2b585490ff6) (w 0x112422383bb1706 0x2e0e06580dd0fda 0x3745c184790fd9 0x18ac31788571652)))))) (q (q (q (q (q (w 0x8cc17587b50616 0x242426985aa9707 0x2e0e1198b8304b6 0x1fb42238549097d) (w 0x131c59480cb01ba 0x1fec2fa858d02fe 0x16d42ad856b0ae6 0x2f8622684968a93)) (q (w 0x18c442b866f0a92 0x178c185862b0c5e 0x16d42128b728a93 0x2e0c2a489090ad6) (w 0xcca2a4c7b50fe6 0x13663f9850d09b2 0x1fd451c86030665 0x17d426c87f70a36))) (q (q (w 0x16d42db85710ae6 0x28e43fa4b838fe6 0x17d429b87f70a36 0x29b22d4c5730b52) (w 0x3742d485550756 0x113423c8b730fda 0x152415c85e31706 0x120c6b145498fe6)) (q (w 0x15262a487ef0b53 0x32c06e84490fd9 0x2fee0a188e49473 0x1c643cf823f0a91) (w 0x17d211fc1050ffa 0x10ac0de8233027e 0x1ff44608483037b 0x2e0a119c7850e32)))) (q (q (q (w 0xae40af45498bc6 0x4143fe87850a92 0xe720afcd050da2 0x8cc0af45e383de) (w 0x41436887191a0a 0x28ec427415f8f3e 0x11e424187ed0fde 0x8fc682815f089a)) (q (w 0x1ff438c87b50f3e 0x57e3cf8bdf020a 0x1fd2119c4550ed5 0xc1a11fc51b0942) (w 0x15a2460c0cd057e 0x16d43fe456987ae 0x6442fd4b838572 0x24242c688a519de))) (q (q (w 0x8143a087f10ff6 0xaec15e87850ff2 0x2f6c3fa45fb8f6a 0x67449d85f50a36) (w 0x2f7e24e8177097e 0x24c04c89ef02a9 0x2f7c610824d04c2 0x156c2a185fb0af2)) (q (w 0x23b44be88571706 0x1ff4315862f1086 0xaf43c287f9040a 0x1fba4f7c7b50576) (w 0x2f6c693464b8c96 0x192c2fa4b8383e6 0x24242da85791706 0x1ff40eb89ef061e))))) (q (q (q (q (w 0x17d2325c7b50572 0x1fdc3fa81f516d2 0x27be5c1851d0a42 0x1ff43f98bfb0c95) (w 0x30d43fa464b8e32 0x28e43f68363088e 0xa8c15080cb01ba 0x1f64315886d12fa)) (q (w 0x1ed432589ef061a 0x1e143fc82050e32 0x1394591464b8ffa 0xeac09385470132) (w 0x37406c87ed088e 0x2ca415080cb01aa 0x1f2c421886d12fa 0x26943fc82050e82))) (q (q (w 0x13963cf87b50f0a 0x18e43fb851b02e9 0x17d40c685c109b2 0x150c2fd85790aee) (w 0x18bc476897d10ae 0x75c3a087f10c56 0xaf43c287f9040a 0x17ee2ad87b50576)) (q (w 0x2f2a4f7cd370f69 0x146c3fa8a398c06 0x15dc2fa84d90fee 0x34a42fd89ef0af2) (w 0x139415c85b50b6e 0x4143fe879f0fe6 0x17ee2868bca89b3 0x4143cf864b09b1)))) (q (q (q (w 0x17ea26cc15f0e32 0x265438c45fb8fe6 0xafc3c287f9040a 0x57c26c86f70f6a) (w 0x6f432544d98f3e 0x21b415180cd0dee 0x1ed43fe830d0c56 0xba410c41bd8e32)) (q (w 0x3743f68549150e 0xc2c315886d0546 0x4143fe879f1212 0x15422a4c1ff0f6a) (w 0x17ec03b87f7047e 0x2a6c2da82e90432 0x1ff427285490ad6 0x1e7c0de8b37020a))) (q (q (w 0x7fc38c87b5020a 0x8d42da41bd89b2 0x32742dc423f8462 0x1a40b782350232) (w 0x87c10d800900e6 0x4640ea8c9c843f 0x2b8c004807300d2 0x16d42db854b036a)) (q (w 0xae415f86f7043e 0x1ff43cf84d9037a 0x1fe20dac7b5020a 0x1e7c0ff820502be) (w 0x98c528415f8f0a 0x1b443c287191a0a 0x6d60af81b50f6a 0x1c6423c864f0fd9))))))))) (q (q (q (q (q (q (q (q (w 0x1bdc0838382837b 0x41e2268719037a 0x24220dec0dd1655 0x1fb40de830f084a) (w 0xafc37b847916e6 0x1c643da87f3020e 0x1fb40de830e820f 0x34320dec26308f2)) (q (w 0x1bdc15f80cd0dd2 0x6d408386d1037a 0x1ff43c2879f02be 0x41638c87b5020a) (w 0x412083c56b0b69 0x21b44f141058602 0xb942fa415f8c56 0x4161798104836b))) (q (q (w 0x352c2ad8a0d0b45 0x41418141bd8fee 0x30a469e88c8843f 0x30cc27d856516f2) (w 0xe0e3cf82c10942 0x260226cc5610ff9 0x2df2272c2c108a6 0x1fb22a4c363184e)) (q (w 0x12841c1854909ca 0xc2c316890f09b2 0x1f643fa851f0fee 0x1fbc3b485230a4a) (w 0x24243cf87fd0582 0x87c3da81050ff6 0x21845ab8c5a8707 0xd8c1da44d98942)))) (q (q (q (w 0x11943f686f7076b 0x1f64469844d08a6 0x148c29287f70fea 0xe0c16087690a3e) (w 0x1ff4082879f0fde 0x241a1c1c21f0f6a 0x12845ab8b210d12 0x1fec484856089cb)) (q (w 0x52a2b2c7fd0f6a 0x13942b285fb9276 0x1fdc3fa87d916f2 0x1fcc28f85230a4a) (w 0xe1419945658ed2 0xe0a325c53712d2 0x1ed4160821f0aca 0x87e3cf87fd020a))) (q (q (w 0x2c142a9833f1459 0x2484123433f8942 0x81419f87f88707 0x1fcc1c1856583fe) (w 0x1fd428f87f70f0a 0x193e29287d90a46 0x169a2b2c56514a1 0x13ec01485c71a6a)) (q (w 0x9245c78b7d0126 0x2b642e586b30d0e 0xa84312862110da 0x1f2c250833f03fe) (w 0x1e143a087f30fe2 0x1fdc3fe821f0f3e 0x1f6429187f50a3e 0x1ba608287690a4a))))) (q (q (q (q (w 0x12fc464c8571335 0x3514150849d0c42 0x1ba43fc8cc9040a 0x1fec3f7879f0f0a) (w 0x1e14327817702f6 0x4143b4821f0f3e 0x198c69687ec8c9f 0x91a374c68706c6)) (q (w 0x2d740ff8687131a 0x241e3fe87f3067e 0x248606583ab13e1 0x10d44f185450fda) (w 0x308430a861f0d2a 0x241c3fc8cc9040a 0x6840ec87fb0ffa 0x87c3cf87850c9e))) (q (q (w 0x1fd428f87f70fde 0x1da429287d90a46 0x17340ed4435820a 0x7fc2e6c2a10c46) (w 0x1fdc3cf87f3067e 0x1f6429187f50a3e 0x1732311c7690a4a 0x1e1431187f9040a)) (q (w 0x4143b4821f0f3e 0xa842f586248b9b 0x1e7c2e68243048a 0x90e3c28719086a) (w 0xd8c3318a250fd9 0xcfc5ae81ff0d0e 0x16922e6c7fd0fe6 0x25f427f86b308c2)))) (q (q (q (w 0x33244dc82050426 0x1a2c0ba85cd0ff2 0x6840d18d2f0cf6 0x1d043f884350486) (w 0x1c6410f879f0f0a 0x147c3fb87fd0fde 0x14943ec85230fea 0x90e3fd81050ed2)) (q (w 0x1b44682826b0ac9 0x1fdc3c287f30282 0x1f6429187f50a3e 0x76a21ac7fb0a4a) (w 0x2ed466644ff8c0e 0x1e143f984ff02ee 0x147c3fb84a116ae 0x148c3fa85250fb2))) (q (q (w 0x1fdc3f9833f03fe 0x1f6429187f50a3e 0x4143b4821f0a4a 0x1a8c48a858c867f) (w 0x1a0c0ba89b912fa 0x1d043f885c90cf6 0x1ff416182c70a46 0x5e427f45659992)) (q (w 0xcfc3fc82050aca 0x4143b487850f3e 0x2b4a19fc2430ff6 0x13fe2508c330a5e) (w 0x17b40ed8245024d 0x13fc4dc869b0c16 0xc6c33d81fb02ea 0x1fc419f825b1a5e)))))) (q (q (q (q (q (w 0x147c3fb87850e82 0xae43fd85230fea 0xb2437b8435058e 0x87c38c87fd0486) (w 0x9163cf81050ed2 0x1ff419fc6e916b9 0x24c04c8b22886b 0x173c34a81291372)) (q (w 0x1d043e586190c2a 0x26413489988253 0x4a41268c210126 0xa7414c84350ff2) (w 0x9140d081d9034e 0x1f2c12182c70586 0x1e143cf87410fe2 0x1fd43f787190ffa))) (q (q (w 0x1da429287d90a46 0x352a121c7fb020a 0x150c368855b051a 0x173c34b849d1156) (w 0x5dc3128621097e 0x24ec3fb83830542 0x1612122c2050a3e 0xa3414ccd4b1a36)) (q (w 0x96c14c428d89b2 0x1fd426c87f9048a 0x24ec3c287f30a46 0x147c3fb85250fb2) (w 0x156c5c242458ed2 0x17246a586950cf6 0x22ac133825b0bce 0xb0c14686d119f6)))) (q (q (q (w 0x13643fc8205058e 0x1ff43c287f30fea 0x33b2133c7f10e82 0x141424e82130ab6) (w 0x68427a84f909f6 0x8143748267048a 0x90c49d84d90ff2 0x14943fb87f50fb2)) (q (w 0x1e7c3f9851f0a46 0x87c08287690f0a 0x84e3fe87ef0e32 0x90e1348179048d) (w 0x1392122c0d51a91 0x2dba133c4a11502 0x215c35985a309f6 0xa36150862110da))) (q (q (w 0x133419d8b4d144d 0x2a34240842d1432 0x1bdc0a28ae90936 0x1fdc29287d90fe6) (w 0x55214cc7690a3e 0x2644dc825f04d2 0x248c34b8c210126 0x69c0d186210252)) (q (w 0x33414689e303b2 0x1fec66482990592 0x1fdc29187190ffa 0x1fe410287690a3e) (w 0x1fd43ec82670bf6 0x147c29185250fee 0x4a63b487850fe6 0x80a049c0930219))))) (q (q (q (q (w 0x68c0d3817b02f2 0x1e7c0948212821b 0x87c17a821f020a 0x5562358a168253) (w 0x126c0d3c481142d 0x170431c81748407 0x140461985368427 0x148c3fb87f5043f)) (q (w 0x4a408287690a3e 0x1fe41028c4a84cf 0xa363c2879f04ce 0x1fe410281d91165) (w 0x1e143cf828d04ce 0x1ed448481050ed2 0x147c56187f6851b 0x150c2b485468533))) (q (q (w 0x172431c869f02ea 0xa643fa429d8b82 0xe0e3b482998a46 0x13da21ac129020a) (w 0x10d4146446b8942 0x2dcc2668d1c851b 0x14042db85b3090a 0x147c29187f70fea)) (q (w 0x4143b482670fe6 0xafc37b82b90252 0xa363da879f051a 0xa3221ac5230fe9) (w 0x4a408287690532 0x6d617081b4851b 0x16dc2d983ef0afd 0x1f642808a59036a)))) (q (q (q (w 0x149413387f70fea 0x1da43f9851f0a46 0x6d61468129020a 0x1da2133c90b0b69) (w 0x1fdc08284e58a3e 0xa3409481b504f6 0x4a603b8218820b 0x1c620dac5710b69)) (q (w 0x47c152428d9a0a 0x13fe1f4864a823f 0x264a2b2c51f0fed 0x4122b4c45301ba) (w 0xbfc38c457f85fa 0x1fd40d0833e8b9b 0xcfe29287d90a46 0xcfc52185490fd9))) (q (q (w 0x14943fa87d90942 0x15fc3b4879f0a46 0xbfc3fe87ef0e32 0x114c468433f820a) (w 0x113420d45eb8582 0x17ac3f688d10837 0x148c29287f50fb2 0xb043f7857f0ed2)) (q (w 0xcfc3fc87fb0f3e 0x23cc2b4433f8ffa 0x9fc2fa456981ba 0x74427a45eb84f2) (w 0xbf43b445fb838a 0x113453b4607820a 0x32c06686f7022e 0x7340e7814d024a))))))) (q (q (q (q (q (q (w 0xcfc08282810bd6 0xc3431588430e32 0x1ed43cf87fd0582 0xc34316890f037a) (w 0xcfc3cf87fd0582 0xcfc6ad87f70f6a 0x536303851f0f6a 0x5360a682ff0209)) (q (w 0x6f611c82370b65 0x16ac083834f16e5 0x17d40e68bf28473 0x5bc0fe8536867f) (w 0x53428081d702d6 0x8345cd45eb8c0e 0x22e2310c4a10c17 0x87c19f8623899e))) (q (q (w 0x181c2f58cd503ae 0x181c21a8d13029a 0xcfe2878660843f 0x181c0a68299043d) (w 0x87e3a98332829b 0x174c09280cb1462 0x1fcc4218d2b0fda 0xbfc38c84a10f3e)) (q (w 0x1ed43cf8d33020a 0x1ff430384350aca 0x9d40a186d08533 0x1bdc22685610936) (w 0x23544878a531806 0xb04315862d10da 0x1f622b0c9ad0ff2 0x243c2928c030836)))) (q (q (q (w 0x1fb44d687f90c5a 0xa6421a82c10ac2 0x1ed43cf87fd029a 0x26b214cc6070ff6) (w 0x17ae35d85618c66 0x52a303c8431a65 0x5343f9864b8996 0x15fc3b485650532)) (q (w 0x159629187688533 0xa6614c87f50afe 0x9d437b85a90da1 0x193e186830f057e) (w 0x193c3158d2b0b99 0x1fec14c814d020a 0x2dea2e6c79f0f6a 0x1f642808363171e))) (q (q (w 0x11b428f85250fee 0x123e10a848e8c9f 0x17343f6864f0299 0x10d414c857f0ed2) (w 0xe0a0a6c57f0ed2 0x5360a682990afe 0x1c1a14cc4531775 0x1f9a1c1c7030aba)) (q (w 0x1eca2bfc8310a42 0x99437645cd98d2 0x2104229880a8c9f 0xc2c2cf858e8d0f) (w 0xec42a2430b8d46 0x1a5e2f68bb88d17 0x1a7e31588431771 0x1aee18e832107f5))))) (q (q (q (q (w 0x2532368c261061d 0x241455746e98366 0x114c2d2479f813a 0x142e28584f49167) (w 0x253a468c2d10de9 0x28ec5dc48f38366 0x241e28d8806920b 0x1f9234bc6970ce5)) (q (w 0x296a491c5210a36 0xec45b3498183ee 0x264e0678a3c931b 0x10a24cac4d30985) (w 0x10a62cd83e9069e 0x1b1e4bc8b150d8d 0x26664bc89f50d95 0xfcc68280910d81))) (q (q (w 0x27be29086da9373 0x6c463849f58d9e 0x136626584d8941b 0x359250cc00b19ed) (w 0x115451d4a258a0e 0x2e8c2774a279606 0x290e3228336947b 0x148c3e085010f7d)) (q (w 0xcd40994a818a3e 0x264e22a8992951b 0x31ea58ac8fd1771 0x147c3f24b29904a) (w 0x113450f4b2b8a4a 0x2cde1b484f4943f 0x20ea2ccc5990e55 0x201a5a6c70105a2)))) (q (q (q (w 0x19025b3c701019e 0x20222fc46308be 0x7641534b6f920a 0x34c37a4b83849a) (w 0x129c2c54ba38fb6 0x6542994bbb8956 0x2f7e15f884c8a67 0x2fee3f6809d0f0d)) (q (w 0x1ad2613c45311bd 0x12844b54c33846a 0x2f8e5f1883a986b 0x312e03f80a30191) (w 0x316e04382e90229 0x1cfe07680eb0e7d 0x14e24dbc9b71065 0xd1c2614c69899e))) (q (q (w 0x42ef80e298f7 0x38e05186288003 0x1c122efc2650b21 0x9943f4464f8c9e) (w 0x9946624c9d8f06 0x3433a43af875e 0x166a33ac00b000e 0x19c2147c28f09a6)) (q (w 0x328e0058007001a 0x333610283b10a8d 0x20121b9c0e106e5 0x334a676c83508a6) (w 0x3842e24cf7839a 0x141c51e40e181be 0x15bc2cd4cfb8666 0x346e0e28a189a27)))))) (q (q (q (q (q (w 0x9ec4e04d1d833a 0x343534d258fba 0x227c3914d278d6a 0x7e466d4d298f4e) (w 0xb941708cda9a57 0x5bc17089ea9a6f 0x34f635a86a69a77 0x35063d481a9105d)) (q (w 0x350e3d7889f0e55 0x1fac6a2c3a51075 0x34a669488049a93 0x17a430f85cb1705) (w 0x336c69e4b838bce 0x1c3a34d3d801a 0x29623a3c00d0016 0x208c6514a598a02))) (q (q (w 0x1d1e40187469047 0x1faa401c08f14c5 0x2df2651c6f508ca 0x744bb4d4d86c6) (w 0x354635a89249a9f 0x213a6aac501179d 0x29726acc0b111fa 0x350c4064d5d86a2)) (q (w 0x1ebc06e880c9a87 0x29ae1a08a6a9abf 0x5726b0c32d0861 0xb7a6b1c0b50176) (w 0x309458842df85c6 0x29ac51b4c258682 0x359625784bc94d7 0x3376005800719b9)))) (q (q (q (w 0x10c2172c2e51831 0x1e82218c4050696 0x7ec6344c199942 0x14dc1c08b0c9ad7) (w 0x28a26b6c34110fa 0xc6a012c0250802 0x1be2514c14105be 0x12fa6b7ca63109e)) (q (w 0x13e26b8c181033a 0x1bf433a4d7382b2 0xd745498bc48ceb 0x14461b4d75865a) (w 0x4c60988ce2986f 0x26e2671c4af1a11 0x11ec56f49b98482 0x2fce0b78bf295bf))) (q (q (w 0x432254c4a90be1 0x2eec1cc410d82a6 0x4c6036813082a7 0x13fa1ccc57115bd) (w 0x174c6ba44ff9636 0x2b7e5848a988be3 0x15f258dc1cb1431 0x5cc48585b50a26)) (q (w 0x35d60e082a09a13 0x10b2655ccab0db9 0x34c3834d7795d2 0x1e8422d86ee9af3) (w 0x265c33e8d769af7 0x340ab8c868cfb 0x205a4cbc0070016 0x200c3804d7793d2))))) (q (q (q (q (w 0xe0a401c6dd0e4a 0x329c2d385a308b6 0x200c3d443838b46 0x78427a48038fee) (w 0xa8c59d876a83c3 0x179a59dc86d11aa 0xf04221407b80f6 0x2bee1648afa994f)) (q (w 0x30ea6bec523105d 0x23fc3774c3b88b6 0x1ad42a94d7f8f42 0xb942d98cdb0962) (w 0x3606241849a85cb 0x21e26c1c1a10541 0x1c4243cc3ab089a 0x5646564d7f9afe))) (q (q (w 0x114c54188b29b0b 0xd8c54981f09507 0x36260768c1e9b0f 0x2ada054c0a901c5) (w 0x112c22483ab089a 0x2ade2968b3281c7 0x16f2599c479088d 0x113448d4d8b8096)) (q (w 0x212601f88489b1b 0x1eca6c7c89f0e4d 0x71c5f94d9195e2 0x28b26c9cd551392) (w 0x5640b3815b1392 0xbf40224d9582ba 0x27240e38d549b2f 0x2e9e2ae8ba69b33)))) (q (q (q (w 0x1bc26cdcb89072d 0x2e9a6cec7c708ca 0x1d42ac4d9f8592 0x311c38b4da180e6) (w 0x28bc2444da38e46 0x187c16085688913 0x369e519849e9b4b 0x18d265ecb131979)) (q (w 0x17ec0dd4da986ae 0x36ae17e853709ea 0x145af83cf1421 0x2b7e0028ade9423) (w 0x2bba5afc3590c69 0x9626d6c3270a0e 0x28dc2a784c3033e 0xce44408396833f))) (q (q (w 0x8541e285588673 0xd7e1af84428a9f 0x220619683811789 0x2e82588cd651621) (w 0xd7c5264ba18092 0x35964bd89e286bf 0x151a6d7c357141d 0x14da4bdc9e312f6)) (q (w 0x24dc5858381123e 0x283a6d8c87d146e 0xc626d9c87d06b2 0x26e414643198116) (w 0x36d60458a66851b 0x36de43e837f1615 0x1e426dcc86b19dd 0x143459a4af395e6)))))))) (q (q (q (q (q (q (q (w 0x283c1e08a029b77 0x280e20388f90ef6 0x36f619683bb1499 0x5726c2c1651b09) (w 0x58c5b64dbf96f2 0x2de40ae8b7902ae 0x370e2ae89889b83 0x5746c24dc585a2)) (q (w 0x2ebe07b8bae9b0b 0x259a6e3c12f1591 0xa460b9816d0522 0x2f226e4c4e9072d) (w 0x303454a4dcb8996 0x12fc0ca82ae952b 0x19c2157ccff0996 0x19c2078c0f101ea))) (q (q (w 0x28046de40f58092 0x373e2808adc9b9b 0x1dfa591c3231645 0x35e440649999332) (w 0x248c28e882e9af3 0x374e13586da9ba3 0x210c31589510619 0x375e06e84389bab)) (q (w 0x2346ecc26312b9 0x375a6eec6c91bb7 0x11f26efc84f1482 0x37866068517099a) (w 0x18b446a890f09c5 0x2e8c4da88a70c56 0x1fa4367847d04ea 0x103c208840d0582)))) (q (q (q (w 0x1fac3f087db0f66 0x26d622687dd0fc6 0x165c4d681250e25 0x1c1c58c87c69747) (w 0x198c31985ed1746 0x4925d1c597188e 0x1edc5048c479baa 0x311c3df4dd58e36)) (q (w 0x37542cb8ba30e46 0x11342068c0d08fa 0x34c1648d229747 0x1fac6c887da988f) (w 0x37561d087a29b23 0x12426f1c6110089 0x2b342508385145e 0x37961798de28923))) (q (q (w 0x211e688808d108d 0x112573c4ad15cd 0x14843df4de78a4a 0x14843ed4de98f66) (w 0x369435e4deb900a 0x1af606e85211026 0x36966d2862d1359 0x23cc6f486bd0fba)) (q (w 0x12841c284888d7b 0x4b46eb4489959a 0xbcc022412d81ba 0xdfc2fd896c9bdb) (w 0x37c617882189bdf 0x1f8a6f9c2ff0f05 0x229a491c9231ba2 0x12b45164dd184ca))))) (q (q (q (q (w 0x187c2b44df582e6 0x37de25a85508ad3 0x12444da83011bcd 0x2e8c4da4df9892a) (w 0x12446fc8923092a 0x25841fe84bc936b 0x26d466b84ad095e 0x1142488610936b)) (q (w 0x37c25d1c9b505e6 0x25846fa8df1878a 0x335c5d14df582e6 0xa5c20789b51bea) (w 0x26d46c887dc936b 0x364618080449747 0x26d424485250d7a 0x36343db46bd9746))) (q (q (w 0x1af43db87ff0582 0x77c02246bd936a 0x12246f286bc9747 0x26d464946bd936a) (w 0x1b1c18746bd8d7a 0x1f742908812936b 0x23de47b81229b1b 0x12841c28b930915)) (q (w 0x37e635e8df5959a 0x12b44b08df10aa5 0x2b324b0c8e702e6 0x12cc1994df18a02) (w 0x11ee23d847f12c2 0x5cc0b684b305c9 0x2586595804485cb 0x368a6fdc5970545)))) (q (q (q (w 0x19a42f688d519fa 0x10344734cfd8ce6 0x363467e84969b47 0x99459a4cfd8b2e) (w 0x33f440587b70f0e 0x113418082fd159a 0x378c1f4848b070a 0x1af414b86091b46)) (q (w 0xa5c3048da31bea 0x148440f4cfd8d7a 0x78c02247e18fc2 0xd2c30884ff0986) (w 0x1af43f08b73069e 0x2b9c62147e199fa 0x1af467e84870fc2 0x18263048da28fc3))) (q (q (w 0x248a40fc8930f81 0x1af43048df50fc2 0x1f8457b4609852e 0x182635e86090906) (w 0x182630487e1138d 0x103423d47e19bca 0x310c2438df488f7 0x11ec40887dd1382)) (q (w 0x1af430482970fc2 0x11ec24a8df888f7 0x1d4c5b9447b8fc2 0x1f8423d82e705ca) (w 0x2cea172c6090d7a 0x246c3db447b81a6 0x1f8613d8c9e8c13 0x1ee40698b3b1349)))))) (q (q (q (q (q (w 0xae42b5840f0df6 0x11ec48d86f09127 0x15ac44984970cd2 0x271c692447b8572) (w 0x11ee207847b04f6 0x11ec3ff82b90c11 0x1af42b583e91802 0x1f84172840f089a)) (q (w 0x300423d87db0ffe 0x15ac20783e9089a 0x1ef223dc2e50d7a 0x1d0c15c82e71236) (w 0x104c23d8b731022 0x113435e82e5081e 0x11ee29087a685cb 0x184409546098f3a))) (q (q (w 0x32c4246860905f2 0x146c3d4448d85ca 0x23443f546bd8f4e 0x1236248848c8fc3) (w 0x1bbc3888d151afd 0x323a248c7a10f5e 0x12341728de105f2 0x23466068b3e9127)) (q (w 0x224e49188931bc5 0x27063ce8dd50f51 0x13124cac17f1329 0x1e724e3c347030e) (w 0x2b9c66b4b3b9bce 0x122424684811126 0x37c463e44899126 0x11ec24482e50f3a)))) (q (q (q (w 0x378a172c2e50f3a 0x271223dc2e505f2 0x1484419448d8c5e 0x11fc258821e9127) (w 0x12846fa8acd1726 0x2052573c47b0912 0x18cc4e24b3f8a3e 0x2dcc3a9847a9727)) (q (w 0x2b9c17282dd0e86 0x336c6a842e58912 0x12264ae871688f7 0x1fa2573c5250f39) (w 0x224c3f449ed93da 0x1fac29088349127 0x30ec4de870a9803 0xe3e1c7865c937b))) (q (q (w 0x187232ec9390cc5 0x9ec0b584d70516 0x3414146870e8517 0x187618b81fc851b) (w 0x11261dca7507ed 0x116c6234c7d83ee 0x21cc2b78d26988f 0x2b462828ad0993f)) (q (w 0xfea658c5ed024d 0x23f41fd486590ca 0x1e0c583871691fb 0xad432c4cfd8fb2) (w 0x341646c876a856b 0x2cbe091884f165d 0x298a68ac2f10209 0x126a692c62b1086))))) (q (q (q (q (w 0x1ac08c4d2789fe 0xc00480be80d7 0xf5403186369aa3 0xf7402c863680c7) (w 0xf761e18a6680b3 0x74633081d114b5 0x18bc42b8ad70b21 0x2b5e2f688aa8c6f)) (q (w 0x159a6bfc58f0d5a 0x316419945678d3a 0x134c25f8b71032e 0x1a7625a8396832f) (w 0x6f62bc81bd0b36 0x199a4f4cac313d1 0x27a440b4c59809e 0xbb26d1c825142e))) (q (q (w 0x25d41558313021e 0x239c301849b0716 0x13bc0de89e9102e 0xc9c1ac8507144a) (w 0x1eda087c8251b46 0x22541fc41bd8162 0x1574481858e912b 0x24341fc49e98162)) (q (w 0x368e0c284c4921b 0x48a6eac55d0b1d 0x3343cf48fd91fa 0x8143cf4de1840a) (w 0x37d632b81329be3 0xfea5c5cb8b07f5 0x35946054df9962a 0x2906520843c9acb)))) (q (q (q (w 0x2c326fec16b0b09 0x8145834c5f98be 0x380610287a89bff 0x380e10280dd0f3d) (w 0x1ae075806b088d 0x381636580910efd 0x7060e181c10549 0x10da4ccc6c71331)) (q (w 0x11fc2894e07889a 0x194e67386529c13 0x1e4261dc2051875 0x8141264ce785fa) (w 0x38364f388e69c17 0x227a5ecc50f17b1 0x10e2707c0dd1482 0x1d6437d4e118762))) (q (q (w 0x1e82709c7b90f46 0x16da597cd6f165e 0x143c4e48def038e 0x385664e87b29adf) (w 0xdd41aa83b90359 0x375c21e81bf005e 0x174456c82a70546 0x3742a3869b0d32)) (q (w 0x6b62e78124805f 0x126a0dfc2f90089 0x5321aac42108fa 0x114c24b414d9a2a) (w 0x8de11b823a86eb 0x257211dc2851a25 0x4f447243b9851a 0x345617781049a27))))))) (q (q (q (q (q (w 0xcb41948bfd16c1 0x1dd4199447188e2 0x386622a843a9c2f 0x27ae0b7857913d5) (w 0x139608282f909c9 0x4121aac14306a9 0x188c2fa4e1b85f2 0x14042d982d905b6)) (q (w 0x2176263885c85b3 0x198429887fb1212 0xbbc3da82d90ab6 0x1fdc24f8501020a) (w 0x217429842d989ca 0x994664898690bb 0x16146a54e1d8ffa 0x18d401480528b0b))) (q (q (w 0x25743ec80930736 0x63438c85c10a4a 0x17d416782cb05f6 0x13ec27485051c3a) (w 0x1fc41328cc910ba 0x127c3b487cb0e82 0xb6468a87b50ffa 0x1e1427287f71c36)) (q (w 0x106c3f64029820a 0x19bc3ec8375092e 0x1fbc18786310a4a 0x1fec2c2825b0c96) (w 0x386c3b487f30052 0x1ff424f84e50fee 0xa668a87b505b2 0x5ac0fe84e51ab5)))) (q (q (q (w 0x345470d802902de 0x14e4464862e859f 0x1fec4848cc9138a 0x386c3c281fd059e) (w 0x1ed416c84e50fee 0xa40b7816b1a2a 0x1da429287d88053 0x247c1ce42cf9c36)) (q (w 0x215c2c742d98982 0x332448488748837 0x33fa260c7b50ff6 0x22e468a84c1032e) (w 0x1fcc29187f516ae 0x386c3b484e50fee 0x16ca014c2cf0052 0x21742ad8cc91a72))) (q (q (w 0x1da42808434832f 0x1ed448481970982 0x1fec2678e1b020a 0x13943fb80290996) (w 0x1d9a014c10505de 0x137c21d41978a46 0x65c01442cf8b4e 0x16345c986ac832f)) (q (w 0x10d63da84c70f0a 0x148c3fa84a118e1 0x65c158820f0bea 0x1fdc01484350ab6) (w 0x41417c876909ca 0x41668a89090ff6 0x41427284cf0fed 0x414272893a820b))))) (q (q (q (w 0x1fd470d8564820b 0xa42508ad2832f 0x10d60cb8e1b020a 0x10d42508195097d) (w 0xa60cb81050052 0x41427285390fed 0x23ec63540298052 0xe5a082c3b10cbe)) (q (w 0x34c70c419786fe 0xe9e1d3860e886b 0xe6c1ce834b1879 0x137e2068a028983) (w 0x36c2df86451845 0xec41fb80950136 0x9dc13e8822812b 0x2d405d867084fb))) (q (w 0x20d422d86fe8177 0xfe45fd871a89cb 0x9943cc45658266 0x2ee439345858f5a) (w 0x3743d4458d8f26 0x194415045f5900e 0x328c61f121e 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1338782645162543749576811622776838),(3,1026919682631073927),(5,1026919682631073931),(6,1026919682631073939),(7,1053922586415644778),(18,13826056343),(20,14362787926),(23,19109802617489906538005272892369387551),(24,76472675504789026187223188),(34,1425454),(44,2028471240184499819158772492877830),(48,103375628089504463476916294),(49,2028471242300489082484884508852230),(51,8117414157133615882380),(53,8117553784115227156620),(61,5821517077320066701284382999814170),(64,1490998),(65,1139544860976062652),(73,117570471175457090184601610),(74,6936868838164179403471883025506331),(84,6752197464743073595422),(88,1540294300586926102),(92,1139547610225057952),(93,8855405529915917942896),(112,122407096840672632358789126),(113,8080583716078418059286),(120,8855279415932480438384),(122,72543186845076880935141488),(130,12802558351145194414111),(131,1139547611231649980),(132,1026944424931451095),(134,247607957310063223079140941863),(135,9335174030660927610994),(143,2213875024314985824278),(144,391851654179446810),(148,950361788171845811),(149,1094498417932353582),(150,27808651527886044909617183),(152,85222285762590),(153,1540294300586926150),(159,1139544311153000629),(165,9187564045425740382433),(166,14362820694),(169,930968390707639553604031447106),(170,1121521666642125019),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,11843327642267988451354),(176,14905419600110310195234),(177,92918531571846),(178,95117554827398),(179,99515601338502),(186,23757406307),(190,1324083581899038726),(197,819750800968704134),(201,1693551380105429104),(203,121509928083654),(207,4929219809893761158190544012492950),(211,1121521666642124957),(213,4612122900030191558685),(214,28789956634),(217,133606434652190),(218,1139544311153205436),(221,837765199746654346),(222,103371201222221288014610454),(223,1531950),(224,1414190210337841178),(232,16712081581),(240,8707921662516351344815),(248,120960977551507),(257,1121521666641625245),(259,14631461015),(260,36272091640008663909163026),(261,11289920815357093109778),(265,32040224014487368405155874),(268,837769598330101906),(269,1089973376620331187),(270,1089973376486105234),(271,1094503917369852108),(273,136354475983000),(281,12765583798204147130397),(283,136904768463029),(284,76473745663674069051441309),(285,1121529913448865973),(286,129203220398110),(287,139102986346675),(289,11437526291494759424041),(290,117570471193471488694116358),(296,132506319397033),(307,9335151504965135564988),(317,139104932995265),(318,8855270421928506237040),(325,1121529364297031849),(326,963870386419859479),(327,136905573605529),(328,1121522214183026840),(329,1116998273120780440),(330,292764765795901465),(332,563003285842649119),(334,503638508511097502809284319162434658304034),(343,1121528813534494894),(346,1544765462204956694),(347,65894353330339971014918343),(359,940939006552453628518105317402),(363,136905573720233),(364,8560307177529760202929),(367,8412584596254762442891),(370,1094496220117393614),(387,2398346976348290105366),(389,124531165899530459224219704),(396,118211593953303),(402,1805998431794724930),(411,179225630400518),(412,118211393167499),(415,139104932995245),(417,284755528881373902946924249122),(420,1085497818096672980),(426,125359426347161),(431,8634067138824709456011),(438,599233709292125307270466224332),(441,2150160746651047763975837141057542),(442,193522435891291),(445,8929237562002467578061),(449,7707939644315490162489976549113916),(451,7564011834922329391252),(455,414381198799003674),(458,581900130410785320858819879050),(460,76473524289237686672859340),(467,1747451637511389250),(471,74960116241692341310070841),(473,1139543212647907497),(474,8670960626971926847645),(476,64684246675877799494352927),(494,986406529786888339),(502,127558516859049),(504,9187577560622870315189),(516,136904500240588),(525,231455318769720),(526,4612231017208580890680),(532,75264635291046463315312792),(533,139102986313901),(535,9298253519816232632522),(536,74961665925842512922214550),(538,12765583798203610259485),(544,8892375604000712196296),(559,15052993577442286780445),(563,307039356319764441765379588124),(565,1139547611231772854),(568,76473745650163272249942223),(569,1026942225773822109),(573,76473745663674068514472104),(574,1026944424931295389),(580,7600770169994775822358),(582,230905562538039),(583,1094498968963309715),(584,76170370253894177950154810),(585,4612231017208580890649),(591,16242262243),(593,1090000867430719627),(596,277331515939561726010775109666),(608,125359158321294),(612,197919610052648),(618,1008905284121591904),(620,616567590700050080420781801646),(621,1117024664621220008),(623,76473708734155477493702871),(625,7708172341677700124820318760296474),(626,9298212941231439978587),(635,9335174031210683580598),(639,16175046832),(645,1058458625931321514),(648,562999985562935327),(649,9335169527061703000269),(650,1080994218401956012),(651,9298244509318241878237),(652,1135039063399170220),(659,1819515829223014446),(665,1085497268139008167),(676,8670987648569691291822),(678,12281397278),(679,1094498968694874259),(683,9187577560622870315190),(688,238052656554043),(690,846816881224395310870028804166),(691,14905527722240192970804),(692,1032515439619671655611281924127),(702,9335156008563756302517),(703,133056612122738),(704,9150688575525389566132),(705,1117027414004367540),(706,9150449853946866901047),(707,1135043461982617780),(710,10552627581337849446487),(715,711654509138894875),(716,9298140884736309698590),(724,139103321694361),(725,1139547611231748280),(727,1139543211708489904),(733,14351864145614343323654),(734,120410415939723),(735,14499438098204019736582),(736,14315123789751604543522),(737,2312442300355490579888528234397714),(738,14942159955973048975366),(739,15089733908562725388294),(740,15089887040847405711394),(741,3449143),(742,1080977173152276544),(743,3514655),(744,3547451),(745,1085496717980950733),(749,3449113),(750,3514649),(751,1693419987324641335),(752,35738087579677),(753,113812742463655),(754,1139544860908757149),(757,209465354231867),(758,3547423),(759,14499591230488700059682),(760,76171255918323485374070989),(761,1769969634775760962),(762,8855419042361449373723),(763,1765472633694568494),(764,16309330098),(765,129206173704365),(767,1085496717511073962),(768,173179188764703),(769,1139539913106628796),(770,3383599),(771,157788307726395),(772,128656686399546),(773,1139544311555612853),(774,3186995),(775,1747451636638908482),(776,15705161775),(777,20871389240),(779,932353986195079302),(781,3547447),(782,797232803100295329),(783,3416379),(784,1139544312159592629),(785,139104396075177),(787,1693419988129865753),(788,711649014735487006),(793,3547457),(794,13893189767),(795,1445787987375759416),(796,3187043),(797,27649646684),(798,3187015),(799,1824012830304206914),(800,1837523629186318402),(801,3219811),(803,123709823656093),(805,1121528814138851553),(806,3187027),(807,9150404801458388541468),(808,126035128903319903525101618),(809,1544798451580813362),(810,4243188036700694306838),(811,3514711),(813,2842945),(814,190767348006934),(816,16712081644),(818,139104396075209),(819,1089951383434608754),(823,3514721),(824,1080944184179867760),(826,810742502202245148),(827,1116972981198831736),(830,614088989948012807706387939480),(834,8966176091093962703052),(835,9298276025712023183453),(836,16309305557),(837,13651113095329869389874),(838,1013423729370775712),(839,123159665287320),(840,777500098112323837167787278395),(841,106108710928407),(842,3416435),(843,194069641224223),(846,128108340043978),(847,176477455179807),(848,29058670652),(851,8966135553199758000274),(852,72844901912760708811284618),(855,1139544312226996437),(856,9335137998007966375992),(858,1026919683100868776),(859,55617340012339222881157258),(861,188022327369750),(862,131957100331066),(866,139104932995277),(867,1116992773347090489),(872,175926222970921),(884,133606770196510),(901,11585118278274758623261),(902,9298276039463033012434),(918,124258706972807),(919,414381199000330266),(921,819735405792378934),(923,837768498281513018),(925,864771402066083904),(927,8080601732130087682126),(929,16980418748),(931,981883686357368922),(932,1008886590141939808),(933,7822338331537795268742),(935,36272091640008665385680948),(937,16309379273),(938,123708816752797),(940,1441187618846343197),(942,1135006073687965820),(944,1085481321932071047),(949,12765561280206010277917),(950,132506386301095),(951,517963990765395990),(952,9335137998015148335325),(953,517963990765395993),(954,129207314800841),(956,1139543211507310793),(957,626472622208501129055070486728),(975,3209985700644520189978),(1008,9298086840439994327101),(1025,708174245916458614943049252976),(1039,8855301932278463569979),(1041,1080962878159519856),(1057,3383583),(1058,2629919),(1059,2398346975798534291481),(1060,13892935819),(1061,11437373169657520209951),(1062,19260776508),(1063,1288079525166702614),(1064,783720354011013254),(1065,29058670648),(1066,19260776504),(1067,3449209),(1068,3088705),(1069,4464634540573453680696),(1070,8892393559568301957176),(1071,8264979067335235330075),(1072,133606435258566),(1073,125358755643545),(1074,391858252255846422),(1075,544999333096554552),(1076,2892063),(1077,3088695),(1078,3383611),(1079,131951999328286),(1080,28186255416),(1081,9003105606939157643476),(1083,436899747497394250),(1084,1058466322847604819),(1085,13893189703),(1086,14430101706),(1087,74962367014719950161510598),(1088,8929291605748087439565),(1089,131957099675745),(1090,8412670174545636294795),(1091,13892804747),(1092,29058392090),(1093,136354475212913),(1094,113812742398087),(1095,8855419025868775497821),(1096,10551947485560669921311),(1097,136355147006072),(1098,1540344881544355862),(1099,73451135930703521823506638),(1100,131953878376506),(1101,131956429242426),(1102,131954281029696),(1103,157236270161951),(1104,1094477525801844870),(1105,282280554095039643588122443794),(1106,11437526296992653131814),(1107,1441220604597854264),(1108,9298276039463032791218),(1109,157233854013465),(1110,129207784546474),(1111,139104596893867),(1112,2629947),(1113,14020088509750865256508),(1114,4611978784842518511658),(1115,8154325639884241059904),(1116,139104396075240),(1117,123709823656089),(1118,127558516924591),(1119,1139547611231568050),(1120,2398342472748662759446),(1121,35738154688534),(1122,12952387614),(1123,1139539913039519931),(1125,1121529913046163637),(1126,56826044448500371395133588),(1127,2892097),(1128,1135044011470176477),(1129,9187563984943204278332),(1130,3383643),(1131,8966176093292985958600),(1132,2842939),(1133,2580767),(1134,37783211917454912755327005),(1135,1134987379708313724),(1136,4464634531228745654297),(1137,1062978719844114637),(1138,1139536065151107225),(1139,1139536065151606984),(1140,1139531116141191322),(1141,139103322202272),(1142,3383607),(1143,138554640253129),(1144,2629943),(1145,133604488495134),(1146,2810167),(1147,2066283055127776673814),(1148,16980418780),(1149,3449175),(1150,3210102802479893921814),(1151,157236269932573),(1152,3383639),(1153,3088727),(1154,436899747228737567),(1155,131956025942106),(1157,1139536064883155144),(1158,194069641347094),(1159,3416445),(1160,9150593972441799458873),(1161,131955221053470),(1162,197919139815464),(1163,113262583488576),(1164,131955221332032),(1165,53332488495164),(1166,7084265876919165763648),(1167,100067437764751),(1168,1058466322847522843),(1169,16108044494),(1170,1139547611231699122),(1171,119861130453138),(1172,133606502391978),(1173,74959267578856266007511130),(1174,3416411),(1175,132506990272683),(1176,76472970792327787375550618),(1177,2066283061724846440470),(1178,1135044010932404336),(1179,14430101646),(1180,238046348001302),(1182,132506990420141),(1183,544983388029968409),(1184,132504440135849),(1185,136354475983053),(1186,68917073707743966135894176),(1187,47833453682710),(1188,36574286205931623916429337),(1189,990912328639307915),(1190,131957100101662),(1191,128656686170142),(1192,1134992872366907451),(1193,8929061886975671803965),(1194,116009685147786),(1195,9298212941231439749181),(1196,113262583087151),(1197,113262583988288),(1198,35737886253078),(1199,563016481592844344),(1200,16107815086),(1201,8670987641972487217325),(1202,16174620839),(1203,16711983288),(1204,16174882992),(1205,16108044462),(1206,132505983885488),(1207,128657893621807),(1208,128657894260832),(1209,1135030266030686301),(1210,1139539913106604205),(1211,13892698247),(1212,1116976274834137143),(1213,284755830743754298146871984154),(1214,3383667),(1215,1445719259778662450),(1216,136905372475567),(1217,118211392684167),(1218,864792845160399020),(1219,4612208495362153349176),(1220,4612208486566060326968),(1221,8412701704141611303112),(1222,104576695600647841765384221),(1223,131956429013022),(1224,113811198763143),(1225,436899193714614294),(1226,136902486646953),(1227,68917110610238761711534248),(1228,1116998272919207993),(1229,1693481561117065272),(1230,1693419988063002680),(1231,9298275992726473170974),(1232,7637861869308599156870),(1233,9335079442422691332250),(1234,27649384508),(1235,9150639008432972570679),(1236,13651153631026661179442),(1237,8338820100567148716054),(1238,175930249584699),(1239,4612231017210325770269),(1240,9298167940976341516444),(1241,1445688469694529562),(1242,1441288232415461441),(1243,9150639005139001606187),(1244,711652309847171095),(1245,6863008486290155315225),(1246,37783396492986988307562525),(1247,129207784136843),(1248,1080987069697179706),(1249,129207784038539),(1250,175929981149239),(1251,124259243778183),(1252,1139543212648317098),(1253,111834973429807369564209202),(1254,139102985822269),(1255,1139544862318485724),(1256,7084261359569871495198),(1257,13651108582383788974135),(1258,16107962574),(1259,2398346976349900914710),(1260,2066283061724846440473),(1261,4464359791307088150553),(1262,139100838338653),(1263,292766965087682586),(1264,139104060407989),(1265,11585073225236054728730),(1266,1103514963975757970),(1267,16175169737),(1268,37783396492986990186659862),(1269,9335174029561348718773),(1270,9298276038911934242894),(1271,128653061644312),(1272,1058466323049865370),(1273,124255954870343),(1274,128656686120984),(1275,125358487208136),(1276,131954280882240),(1277,1094495120404332698),(1278,118211393175694),(1279,1058469622188712090),(1280,1026944424931451080),(1282,7084252354570109820987),(1283,118211594215559),(1284,981870484633411611),(1285,113813010899103),(1286,1085496717980688557),(1287,125359426822348),(1288,8929206034605582499975),(1289,16309379285),(1290,8412701704141543784598),(1291,136904500322508),(1292,1026919682631098536),(1293,120410617782426),(1294,113813010915503),(1295,139104059367485),(1296,16980476117),(1297,120960977641674),(1298,1139539912234213546),(1299,3579078225698190778397),(1300,564558995374124356240726499467),(1301,157234122448925),(1302,9298276039463032750258),(1303,133605831188693),(1304,1094498968963555482),(1305,129207314800838),(1306,1139544861244612796),(1307,124259244040358),(1308,76473745627645274179993753),(1309,19261038684),(1310,71335294353922738880110792),(1311,1288077324264357913),(1312,1292583126337929242),(1313,215509514117126),(1314,4611978784842115702810),(1315,134156727967954),(1316,1292566082363932698),(1317,26296350451642499535708185),(1318,8634067138824709456076),(1319,20871110678),(1320,252231819058208790),(1321,940939013525403965817992208413),(1322,544999330948808760),(1323,118211392790675),(1324,1139543212648046761),(1325,16712081584),(1326,3394610777814538117142),(1327,125359426732185),(1328,175929981149209),(1329,1288061931101593622),(1330,564565645462391544464620978314),(1331,118211594543254),(1332,12765709902292852490266),(1333,1017931727178678430),(1334,436899747497394202),(1335,262466865186225991416331452422),(1336,1139539913509396685),(1337,1139539913509298381),(1338,1544765462205054998),(1339,9187563984943204278331),(1340,7859141725703172726934),(1341,47834258989078),(1342,252231819058208793),(1343,132506319249577),(1344,1139541010738053167),(1345,563013731606028348),(1346,563013732344275035),(1347,1094495670428213395),(1348,1085492868750606512),(1349,175926222970905),(1350,1540340481685938263),(1351,4612172457769041354808),(1352,1139536065151377561),(1353,9298240006267967611082),(1354,9298280541963685626060),(1355,127557241856135),(1356,118211594018951),(1357,1139547611231781084),(1358,9335169527061367455956),(1359,563003284097794077),(1360,1044959372726878408),(1361,98416425255046),(1362,9335151511563212128460),(1363,120406858768467),(1364,53332488216602),(1365,129758144356491),(1366,131956429209654),(1367,1288077325875011610),(1368,124258706907271),(1369,307044495029306091031446962228),(1370,1292580927314321433),(1371,66528037314616),(1372,851278747542053002),(1373,1121529911972389045),(1374,75263897376242569917702327),(1375,136904365760681),(1376,1121529913046130869),(1377,139104932995307),(1378,12765561280205473407007),(1379,1058466873409683661),(1380,129207314800782),(1381,1085497268340605103),(1382,8966180598542350631118),(1383,131953609941046),(1384,132506923385005),(1385,1044959370579132584),(1386,128656686366774),(1387,238047958655001),(1388,3514715),(1389,113260167438364),(1390,8707921672962785788108),(1391,1089990971020664967),(1392,1139544312227045589),(1393,8966135548799832473746),(1394,932356186829086859),(1395,113262180384815),(1396,15101239456),(1397,8670983144970466771151),(1398,132506990280809),(1399,9335151509363786260680),(1400,563003285842698299),(1401,131955221250102),(1402,11585118263981107462170),(1403,131956429406304),(1404,1139544862318362829),(1405,11585118260681968443421),(1406,11584848044704326213661),(1407,1094498968963571890),(1408,1950089428668399638),(1409,10551947485560401289245),(1410,133605831123122),(1411,391843957598208031),(1412,133055538421906),(1413,1053962174002225356),(1414,1053962173465329862),(1415,73450582456316567458594962),(1416,136355549823174),(1417,139104597278893),(1418,188572083085343),(1419,1135039612953886924),(1420,175926223003677),(1421,1067478468093370536),(1422,34758794281953104282992662),(1423,118211392749651),(1424,1017922379652120710),(1425,3911155618682440335366),(1426,226507516026905),(1427,47834258989081),(1428,1089970077414260850),(1429,16107814959),(1430,4612095881731566403615),(1431,10552519497145680912406),(1432,123709756547229),(1433,1139531116342124698),(1434,1085497260689072184),(1435,1062978719373934731),(1436,8892253993060165754936),(1437,113262181335098),(1438,7047012391),(1439,131956428505135),(1440,127556637827241),(1441,9335137989767267352750),(1442,157788039290905),(1443,1135039612953886923),(1444,113813010899079),(1445,1139544860908806301),(1446,9298239962829606625341),(1447,130306021105806),(1448,623994928667413969166757707983),(1449,12655605966224876904504),(1450,1540278906819895321),(1451,1085496717980852429),(1452,931024605758256125913531342870),(1453,71032730754029767500349595),(1454,133606435012778),(1455,129206509478023),(1456,626472924366164552817562976456),(1457,120960977616923),(1458,1288114711418036255),(1459,8855419025868774957083),(1460,1139543212648267957),(1461,517964540790104143),(1462,1117024664151195814),(1463,819708464670105631),(1464,136904365957321),(1465,1139536064882999453),(1466,1666456664415027250),(1467,1558357077675171922),(1468,13892837511),(1469,1139547061408858332),(1470,8670987639222433071242),(1471,132506319397062),(1472,132506319511753),(1473,86742604520875811462660118),(1474,13652184952592550150194),(1475,1094507216374522057),(1476,132506990485703),(1477,1670883296013762582),(1478,76171477315286115313942738),(1479,133606502392010),(1480,13490503846),(1482,127556637876393),(1483,14020088505352482938909),(1484,127557778874534),(1485,1139544311555596466),(1486,4612172457769041363003),(1487,8338896709048270700678),(1488,129206509101195),(1489,11879669806),(1490,1121529913046376658),(1491,4612231017210728644668),(1492,11584848044703789326362),(1493,1085485721790783671),(1494,851282595832750218),(1495,1058466873409265803),(1496,1819479540909793286),(1497,1058470172011749515),(1498,15168250022),(1499,136905372410025),(1500,157236001693727),(1501,25233924197),(1502,436899745752375325),(1503,193522435891229),(1504,1396214294534086678),(1505,35738154688538),(1506,8929215044004330766538),(1507,8929282601297611768013),(1508,127558517178574),(1509,136904500150425),(1510,132506923630797),(1511,8707921672960638042284),(1512,123615100291544634567647238),(1513,1139540462862344349),(1514,1139547610493149365),(1515,1139544860908806325),(1516,1139543211641249949),(1517,1139539913106366621),(1518,864788446912536744),(1519,157784281145373),(1520,23624130657),(1521,76171181577315914944430106),(1522,563003285909807163),(1523,1441187618846318617),(1524,23689961528),(1525,1288059732078313497),(1526,130306826453197),(1527,9335174031210213761239),(1528,9335174030106943537182),(1529,9335169527061702738093),(1530,1121529911972421813),(1531,129206509478086),(1532,129207046365389),(1533,8043744286519219970071),(1534,129207314849999),(1535,13893156939),(1536,138554170261628),(1537,14020088512500852293692),(1538,127558517186767),(1539,93696068076206599713513494),(1540,544759813427198308464242081834),(1541,111829918476942290041921591),(1542,1974501),(1543,120410953343181),(1544,13651153631026661310546),(1545,227052842377241),(1546,127556637827247),(1547,132506990272655),(1548,8265123232005697019962),(1549,120410416398475),(1550,8929215044004330725581),(1551,8412701696994047139994),(1552,11437499272096421175334),(1553,1540410298795180110),(1554,1117024664151580879),(1555,76167713706561583562072155),(1556,129207784562827),(1557,9335169526511544565974),(1558,13893189833),(1559,129207314866383),(1560,8744815164407733076134),(1561,1103507265045233832),(1562,133606770761902),(1563,932341339932188702),(1564,819750800968704143),(1565,34759827416717023030730774),(1566,125359158288584),(1567,127557778923686),(1568,1121528812796502221),(1569,1139543212648333516),(1570,1876080),(1571,4612095886679368613917),(1572,139104597450925),(1573,6789226065828391362707),(1574,15167774855),(1575,1089992620221554834),(1576,21139824700),(1577,562985691509047338),(1578,76473524235186243397812378),(1579,136905372745894),(1580,73147649826941789560455282),(1581,76472675473257231524511897),(1582,13893181606),(1583,626468390451578603944057364684),(1584,136905372827849),(1585,1080987069697228864),(1586,131956428636239),(1587,131955221282874),(1588,16174678185),(1589,1540278906819895327),(1590,7600896314770914394139),(1591,8855274911783164182555),(1593,123158188138560),(1594,131956429291584),(1595,927828392241012766),(1596,136904365695145),(1597,127557778587783),(1598,132504104607790),(1599,113262180704314),(1600,810742502202261534),(1601,864790096045736000),(1602,123159128309824),(1603,1017931177355690118),(1604,133606434980006),(1605,133606435258534),(1606,995415378779332754),(1607,123159128260666),(1608,16108003425),(1609,138553499172988),(1610,133054732320865),(1611,1139539913509134509),(1612,1139539913509036205),(1613,123157785206842),(1614,9150512902143969075257),(1615,5050921699085469258634026959601832),(1616,8264979100320718872634),(1617,9298086840441269624910),(1618,927825093706129432),(1619,1094495670428688586),(1620,1139547611231781052),(1621,131955221004312),(1622,9298240006267967209642),(1623,131956026753114),(1624,29058392086),(1625,1085496717980590253),(1626,1058466873409249419),(1627,1139547610761887925),(1628,136905372827824),(1629,123159128031262),(1630,76473561092630749182853276),(1631,132506721837225),(1632,102814940921886),(1633,1139544862318485692),(1634,1116991675178483832),(1635,131951998918686),(1637,614090803705713132223100985515),(1638,111829881506892948957519927),(1639,1135039612953886861),(1640,129207314800775),(1641,139104395591853),(1642,139104396075184),(1643,1026944424931418269),(1644,133054732320881),(1645,124806650757288),(1646,1026919682631073959),(1647,9298249016208954138736),(1648,9150566931049000927325),(1649,1094502817254269082),(1650,8412710711340798935190),(1651,131953140301878),(1652,133601266843678),(1653,86869069873182),(1654,9298212975316300472413),(1655,11437499272096421175318),(1656,1121521114201645228),(1657,1094495120404078731),(1658,1053941280395296874),(1659,139104395698349),(1660,927840490828922958),(1661,76473229087284912872612040),(1662,64685132227683028017020978),(1663,9187564040474582171816),(1664,963853886832238615),(1665,7896044219949998620695),(1666,11621863147636018077725),(1667,8966144560948835467414),(1668,626472622208528145703354466485),(1669,11437373169657520111647),(1670,10551803352778528759833),(1671,1139544311555645621),(1672,1441187618913443865),(1673,1139536065151099033),(1675,710595718614070529746301829142),(1676,1121528814138851481),(1677,1026919682966642856),(1678,1049464069583937707),(1679,837769598330101899),(1680,1117027412125221016),(1681,27808651491857247890653210),(1682,1445687918059560982),(1683,132506252083360),(1684,10552591572333919191146),(1685,8892353066758370107560),(1686,238050374803487),(1687,123617129618052973334986786),(1688,14942425704640249831490),(1689,226507784462395),(1690,15053106169082507141186),(1691,1139535513248047272),(1693,9335151511563211907253),(1694,73450656238788712510881960),(1695,1058466873409659027),(1696,8855491099955487432747),(1697,10552672637127211860092),(1698,138554572243023),(1699,1950127362490720312),(1700,138554572914812),(1701,136905574195384),(1702,71032730817082911062605962),(1703,13892771975),(1704,963857191877664907),(1705,157233854013447),(1706,76473450479738993033724076),(1707,1121529913650045097),(1708,4243161012352003072022),(1710,7489792475123534782486),(1711,9298140900131283918875),(1712,1117015866649149592),(1713,1022435325195247754),(1714,287236849089221411937397956634),(1715,8154023894309080105016),(1716,1085496716705767594),(1717,16174817449),(1718,8892384605702006104240),(1719,9335137998015013953709),(1720,124257096310953),(1721,8670987639219748421766),(1722,11585046203638290464813),(1723,133057014923378),(1724,9298140883638609731611),(1725,8043618171438351753274),(1726,131957099724847),(1727,4464634514184503287833),(1728,139103321718941),(1729,1414224295265525810),(1730,9298240006262598221958),(1731,76171182131347190535807123),(1732,8412701696994047139979),(1733,120410416210059),(1734,128657894522976),(1735,10552627568140756934715),(1736,1302574),(1737,626472622208528154501192302766),(1738,74962367019223544285446278),(1739,1499182),(1740,76473450479738993235148974),(1741,1085497266461556937),(1742,9298023790046486437952),(1743,37783396492990289057112093),(1744,133605830647955),(1745,124258102993071),(1746,73446855664506345747865631),(1747,1089995919091949766),(1748,120410416455815),(1749,72846488553441174274629770),(1750,9335151508814030446797),(1751,8412728727938667241675),(1752,72846414725941280829464758),(1753,1058471271858888911),(1754,118211594543127),(1755,1053963823471059151),(1756,13909362977973501091862),(1757,9335137981515291959352),(1758,8966171583096624423118),(1759,1022430925538082954),(1760,9150666038280631500938),(1761,37783396492987538466111544),(1762,37783396492987538466078749),(1763,1058466322848161951),(1764,1067482319538479302),(1765,1121528813534757070),(1766,601709589665870997346227699912),(1767,76473450479738995181469900),(1768,11806479223652350386231),(1769,8633760840166997958711),(1770,1693422187489157176),(1771,12765561280206010277919),(1772,292764214429425686),(1773,35737819144217),(1774,6862873378301334183967),(1775,3394610782212584628246),(1776,34759827313132582266462237),(1777,15705161902),(1778,15705161921),(1779,1425487),(1780,128656686448704),(1781,128657491869786),(1782,1581102),(1783,1085496717645291693),(1784,34759827313132582266462234),(1785,113260368609334),(1786,1932107468168159302),(1787,1099011915379261639),(1788,3210102802481504575510),(1789,94906506713487256108621874),(1790,138554908754089),(1791,4243142982560129671199),(1792,8855274888140710928435),(1793,34759975013187610843996191),(1794,7084369463005371957271),(1795,1558366973212639306),(1796,9335169527061703041229),(1797,11437499272096353927190),(1798,9335137998564904149213),(1799,409872651033993247),(1800,12765664863547799822362),(1801,96722330575308749361905720),(1802,9150512907648506642489),(1803,8670996655769281749196)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574519 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x34343a0c8db15f5 0x23d46774767840a 0x23c4453476987f2 0x140c330478599de) (w 0xbd418787c28fb3 0x1fbe29188308fdb 0x126c09d8dc70705 0x20fc1608a8f089a)) (q (w 0x18b448787ef0a02 0x11459a84fb0fda 0x99417d87ab0602 0xbd43e182ff0f26) (w 0x1fb628f88368707 0xe0e18080450706 0x1fc618087ed0089 0x20240738363183d))) (q (q (w 0x209423284530e06 0x1fbe3f780448fe7 0xed440447fb8602 0x169c1ba87e7089a) (w 0x1c0c487866f0a4a 0x229c54f862d0c62 0x13ec280883f0582 0x1eac1808045166a)) (q (w 0xbfc3c9826505f6 0x1fec3f882f50f86 0xe0c29287e6876b 0xed440b8301008a) (w 0x1f9c08788308707 0x20c2087c5250a46 0x11441285230c96 0xed61c1883d0602)))) (q (q (q (w 0x114c3f987751011 0x148c3f3883111a6 0x11441f82c10a4a 0x1f0c17d87ab0602) (w 0x205c1c1883d05ea 0xe0c41e810f076a 0x3352087c301008a 0xe0e4e48d55038a)) (q (w 0xed62db81c709e1 0xc04022810f0fd9 0x1fb65ff8a5c821f 0x2343fc84150dbd) (w 0xbf43c987ed013a 0x147c3f387770676 0x2dcc23c88090a3a 0x20944a982c1107e))) (q (q (w 0x11343d5810f0e4e 0x1fc649b87f88fdb 0x1fe23f9c10f1b1d 0x20241b1887d0b1a) (w 0x20c442182fd0fe6 0x146c31587e70eee 0x1fb4186851d0a3e 0x23f23f6c7ab021e)) (q (w 0xe7c06583ab066a 0x20c21cfc4490886 0xe7c3fdc3630a36 0x1c9c17e8793013a) (w 0x147c022439f821e 0xe7e3f6839f0ffb 0x13c33387fb03e1 0xe7c28f87770096))))) (q (q (q (q (w 0x31621cfccd90fda 0xd040f889fd15ca 0x146c3bb883106c6 0x1fb41cf87f90a3e) (w 0x28e441e439f99b2 0x98c13282b90dbe 0x26b4187830d107e 0x1e4c3f988430c56)) (q (w 0x146c3bb883105fa 0x20243d588250a3e 0x1121cfc7ed073e 0x2f2c41e46678a46) (w 0x209413182650dbe 0x1fc604e87f08fdb 0x1fb441f86c51079 0x230c4ae82c104ca))) (q (q (w 0x1fb608787270fe2 0x1fc61328a5b1079 0xc3a3f6c7ed106d 0x1fc617e87930fe2) (w 0x210c2c68a370ff1 0x79c0f787f10c56 0x199c17e87930fda 0x1eac087849f1062)) (q (w 0x169a3f6c39f106e 0x2e2441f84fb0582 0x307c2268479072e 0x3341b187030892) (w 0x227c09288090196 0x210c0878727104a 0x1fc6316890f0c56 0x1fce1b381b709f1)))) (q (q (q (w 0x14042db89e716e5 0xc3441f87030572 0x1c9c41289ad0bc2 0x1fb43f887ab021e) (w 0x1fb61cf88370f56 0x2a723f8c5011441 0x1fc4199837f0cc2 0x1fc628084f5104a)) (q (w 0x2e2466a84cd1829 0x33523f8c7f10a02 0xfea3f8c7f103be 0x13143fc8335013a) (w 0x13b41ae83ab14ca 0x1c0c2398c1f088e 0x32c06e80cd1012 0x20944368901054a))) (q (q (w 0x7a40d0810f0e4e 0x13b617e8793036e 0x1fe450a85ff1315 0x163404580cb1012) (w 0x20940938125113e 0xbf4276810f0e4e 0x210c3f8883f0582 0x1fe443186de89db)) (q (w 0xc9c093858d011a 0x20fc699884309da 0x209417e87930fe2 0x379c41b810f0e4e) (w 0xe7c3f6857f0fce 0xbcc6f3439f8f56 0x130448f8c5c89db 0x51424d84ff08fa)))))) (q (q (q (q (q (w 0x1ec092457f85e2 0x7ec0fc83111652 0x126c27f844d062a 0x1ee0878727019a) (w 0x3434046826b1a2d 0x51c52d86df107a 0xb24066807b062e 0x147c41b857f0e06)) (q (w 0x1e4c0878727104a 0x1f9c179804505e2 0x1eac1cf87c309da 0x9ec7048c4280f7) (w 0x147c29188371062 0x114412807b107e 0x1ee1cf87c305e6 0x30b460f41fb9aee))) (q (q (w 0x2094291883106c6 0x37406688090e06 0xc4608787270196 0xcd418ac1210ff1) (w 0x43c393839710fa 0xc522bfc2f10f26 0x43c39383350682 0x2f4a18ac2f10f26)) (q (w 0x20fc22687030a02 0xd445348ac5086a 0x20c42f3892d0afe 0x1f9c18881250a46) (w 0x114087872709da 0x28cc404443585e6 0x148c4188315086a 0x1ec40b81fb0622)))) (q (q (q (w 0xbcc02284ed0fce 0x1ee3d5839f0f86 0x11c03541fb85de 0x1ae1938862808f) (w 0x29f2188c00900a5 0x2746fc431584c6 0x11244d8844a873f 0x15fe0f986b4886b)) (q (w 0xc320dec1bd0f69 0x166438e4703969a 0x9e42b78d4a8b33 0x1fc604883f88fdb) (w 0x298a3fdc07302b1 0x313402947418e82 0x126c3bc88e6907b 0x22ca43acc0d11d6))) (q (q (w 0x243c1518dd70a7e 0x3742f3861f125a 0x1012459c453113e 0x23261a083c5016a) (w 0x32fa47ac4751839 0x7d463444d789ae 0x144e23a85129213 0x268a49dc3ab073d)) (q (w 0x2c6a4a9c329076e 0xeec2aa498b8962 0xeac53d49b18ae2 0x10ae215853693fb) (w 0x1542054c0ad0151 0xcb41cc4a038ad6 0xcbe1978dac8733 0xd7a440c3851101))))) (q (q (q (q (w 0xcc44a9435f9296 0x145e60685168663 0x185a2f8ca710be1 0xc84031494b8006) (w 0x15961f9856480c7 0x1aa0cfc19f14cd 0x103c26f406b8656 0x67e1a0819e89bf)) (q (w 0x230a4a9c33507f5 0x4f424d4a21813a 0x16d41c28ca89473 0x2236446815694cb) (w 0x125a4e8c9d10e1d 0x16b42234a8f919e 0x9ac43342ad855a 0x2e7c62689368b5b))) (q (q (w 0x28ac0668a489637 0x4fe170813e9493 0x1ad2170c5250fb5 0xbe43d34b29847e) (w 0x14846f5838f01ba 0x33b25c9c525008a 0x1140f98b9319a6 0x363429089230a4a)) (q (w 0x2f4e28c8adc9727 0x140c29b8d1d0a61 0x2343c34bff915a 0x9d43d64c158da6) (w 0x14cc25f4c1d8d92 0x173c4554533899e 0x1f6c06e879c9157 0x36943e04c598e2e)))) (q (q (q (w 0x31c641d88070f52 0x156265fcd1f0375 0x205210bc3c5042e 0x27443944c7198e2) (w 0x16162c2877c9993 0x1e443e082651071 0x34365ff8dce99b3 0x2a6a68ac3eb0b0d)) (q (w 0x1c920e9c10703a6 0xb044234c7198e2 0x181e30381249a3b 0x1eba68fc4530fd5) (w 0x34ce4a886ef05a2 0x1b8a69cc5730bc9 0x347c3ed4d55964a 0x15fe0fa857e9a3f))) (q (q (w 0x313e2248c4f0895 0x2e723b6c1e50ed9 0xb45374b9d8582 0x13e2537c01900be) (w 0x36224c5c4ef1316 0x23641534d5b86ca 0x35de1d88205087a 0x1e826c4cc0d06a9)) (q (w 0x1e6c3d587a30686 0x2eb427a47ab8e6a 0x363e04e895c975b 0xfda220c3e90881) (w 0x15bc1f84da58756 0x23f604e88fc87e3 0x22fa6d6c3f11315 0x15526e3c07500e6))))))) (q (q (q (q (q (q (w 0x27de2b9823f13ee 0x336c0068b050e95 0x27dc00586b5000e 0x1d2e69a8496801b) (w 0x27de36082750e51 0x37e637282bf1bf5 0xccc6fdc50d0b6d 0x132c2204e1996e6)) (q (w 0x387639086e91c37 0x153270fc51f1b2d 0x21b446a890f14a6 0x1c9c186862b0c5a) (w 0xb44500871b1c3a 0x11f437282f10e26 0x153639088e70e56 0x1c6c17889af0e25))) (q (q (w 0x26be39586e50e52 0x33a4529c2fd0ccd 0x15344d78e1d8e4e 0x1c8450088e708fa) (w 0xdfc50e896c8a9b 0x25b63748523008a 0x2c341f183ef1bed 0x6cc28b896d0666)) (q (w 0x280467486e911ce 0x6ce0d9894f0e42 0x278a28bc5231189 0x165c3b586e991b2) (w 0xbe43fe476b8592 0xec43b587108ffb 0x1b9420787190ffa 0x236610289bc8ed7)))) (q (q (q (w 0x1ca446c87fd0e21 0x280438d844d0ed6 0x1c9c387847d0dca 0x239c395854d0366) (w 0xb44660476b8e42 0x1dae3b587248ffb 0x1ae442b899f0b1d 0x1ca422687271806)) (q (w 0x1cac3b581b31c36 0x332235cc72111ce 0x1ff435c496d85de 0x1ca446c871112da) (w 0x6cc393876b1c36 0x280438d854d0e1e 0x11f437288e70e56 0x196c21d41b38e42))) (q (q (w 0x1e3c4e2883288fb 0xbdc014454d8f7e 0x99442e465b829a 0x1c8629086fe8d73) (w 0x33e06785970ddd 0x1dae24186fd11cd 0x33e50480cf0f41 0x279a32ec65d0871)) (q (w 0x1c8437a47fd8a1e 0x1bd415f87b28e43 0x278c4e68c0a92db 0x1b824d7c6950c3e) (w 0x1eda4e6c7c51a22 0x33d2504c6d304c6 0x7d41d94a1d8a42 0x330670a8cfc8767))))) (q (q (q (q (w 0x1f419b863d0ba9 0x176c06283d9044e 0x49c59385e900ca 0x9ac0468a7d002a) (w 0x81445e86ec802b 0x1962a089a9093a 0x1bc2113cbcd141d 0x9ac13a86ed05e2)) (q (w 0x23ec1c883f887b3 0xf6435f4b278bd2 0x23b460383f687b3 0x14241da46bf9202) (w 0x1ee42f087a2876b 0x3682603c6fb0e3a 0x26cc3ac4ce98942 0x12140da49b3857e))) (q (q (w 0xdfc43e82e4836b 0x121628685b708ea 0x62a67ecb0b05c9 0x33f41e08a071756) (w 0x78c66d85730b6a 0x25a43fe84c312ca 0x310c19e84cd1702 0x12163a184850666)) (q (w 0x1c723a1cd6b1a55 0x310a4b4c7890f3e 0x2ff470b4a078a26 0x1f1c2ae8d7e9757) (w 0x1644263889d1172 0x1dfc3e28ad70d5a 0x1cea44ec6cb1332 0x7f256bc0a5015e)))) (q (q (q (w 0x27c25feccd50c46 0x1ecc48e83c701e6 0xe34180895a923b 0x84644491d923a) (w 0xf0454c401f803e 0x320c65989f88043 0x321c02a823502fe 0x27c452385590f66)) (q (w 0x270c39d83c719d2 0x247400f83f30942 0x1bc6748d0680ab 0x12844e18aff0e76) (w 0x1543da801f0f7a 0x14044718dce803f 0x32e40ca8cfe80ab 0x4146eb47bd98ae))) (q (q (w 0x157460541058762 0x87e509821e91c7 0x1cea1a9c3531a45 0x383a48ec2f10c6a) (w 0xd441b187b70762 0x1ed425087c3123a 0xbfc38982f70f32 0x1cec1a28189098a)) (q (w 0x148c3df47b585e2 0xbf402287b5123b 0x28fc36d47b585e2 0x2ca254cc7f50e46) (w 0x20c5e548f991f2 0x20e11a8231047e 0x18d2532c56b14c9 0xe0431a4b2986fe)))))) (q (q (q (q (q (w 0x2f2c2b58b290b62 0x259c0028083043a 0x31c41d4896e8107 0xbfc02282f11a96) (w 0xbf405682590106 0xd641ab82f70502 0x20c2a5872c8107 0x2b414082590c6a)) (q (w 0x2b61ac8b7c8107 0x20c5af849f0e59 0x62414089671796 0x17d451f86dc8107) (w 0x132c54b421d8e4a 0x1c74522881a9653 0x35045f14a458f46 0x32c52283a90f52))) (q (q (w 0x11c450b83e9088e 0xeec2b6855503fe 0x1ed46d482f70666 0xbf402289770042) (w 0x2ca426880050006 0xd140c48c89095e 0xd146d38a9705fe 0x67c50843e98e5a)) (q (w 0x1cb40c480031ac6 0x1cb417e8c34833f 0xec455a44719652 0x1c9436e821d0f6b) (w 0x387c41b821d900e 0x53423882ff0106 0x2ca41f4819f05ee 0x20c5fb8a168107)))) (q (q (q (w 0x1cb42578471093e 0x213a041c345152e 0x14ea0cfc8a7108a 0xea437d43e9870a) (w 0x141628284f488e3 0xc2a29dc335073d 0xc2e32c89010c66 0x385a422c51d0de9)) (q (w 0x12742a083ab15d6 0x291629e837b16a2 0x17c00c80950001 0x4cc21c8065005a) (w 0x1a2c1d884370162 0x104437b8a450df2 0x1acc48088d512fa 0x14ac37586f50b42))) (q (q (w 0xf64263851f0a3a 0x1b9c37e858f0b16 0x1bfc2ce85290de6 0x10e2000c55d0a36) (w 0x10dc058813314de 0x291437c868b0762 0x1bfc37386fd0dee 0x1bd427e8db30dea)) (q (w 0x25f4487851d0b42 0x1a8c352890111aa 0x167429486fd0002 0x157428d86ff08e2) (w 0xbf437540018e0a 0x1a8c2c740198a3e 0x1bbc102854312fa 0x127400c86ed05f2))))) (q (q (q (q (w 0x1c142088c2507b2 0x147437a851f0dd6 0xf646ea40198a52 0x1bc4132884a805b) (w 0xb409e81470dca 0x1a6c4be861b0d46 0x238c52286f8805b 0x1bdc2ae859d0dfa)) (q (w 0x17c016849a80bf 0x1bb2016c6f7040a 0x1bac377802d05fa 0x14a428e86f50a3e) (w 0x1a6a016c51b0dfe 0xbe4016405f9272 0x113428f86eb0032 0x1c142ae84710002))) (q (q (w 0x661d88c3a8003 0x1eb441989b706a5 0x2c842018ae2805b 0x25646788a680cb) (w 0x315a1a9c40f13a9 0xa9a1ecccdd19b6 0x30e44c144398342 0x30f2238ca37173e)) (q (w 0xd041cb8db70ea6 0x7840dd44fd85ca 0xd642818ad10a6e 0x23442741e19ad2) (w 0xf140598a668d17 0x24dc026804902ba 0x1b9e02889368d67 0x155425a806f0809)))) (q (q (q (w 0x28da375c5950aa2 0x146c41946f782ee 0x1ca418089b68dfb 0x11345b48686919f) (w 0x24e6618839691c7 0x126a4c1c2f900f5 0x126a4dbc4211402 0x143c2db415582aa)) (q (w 0xbdc03d4a4585b6 0x7f46fe8d4a80f7 0x132c0e888b9130a 0xcec49c4a6f94b6) (w 0x43e08787269273 0x43a03dc07b0f25 0x1ec0fd87c31bb6 0x2f74279407b8dbe))) (q (q (w 0x1104281819d096a 0x297c27f8c3d128a 0x7ec24c842115d2 0x14943f385231062) (w 0x1ec3bb851f106e 0x73c0fe4499904a 0xd6429b838b099e 0x126452f8503179a)) (q (w 0x149441888370fce 0x1ddc41285230a3e 0x10d20e7c07b03f6 0x12ec2808939183e) (w 0x13e427a8887096a 0x28cc42880530bfe 0x3254564836319a2 0x205c41283a9106e)))))))) (q (q (q (q (q (q (q (w 0xe2e3f7811d039e 0x1eac2f682f70b19 0xdd42298af10ce6 0x2aac280883f0933) (w 0xe6c43e80530ff2 0x202408e88170c6a 0x147c41b85250fce 0x1f0c0e7838b0fde)) (q (w 0x205a25dc1fb0eee 0x1494404811d0932 0x7ec3e181cf0716 0x33dc5f941cf8eee) (w 0x73c3fc438b97fa 0x20dc537838b107e 0x1ddc0fd87ef0a3e 0x209425d835910c6))) (q (q (w 0x14943f387ef00f6 0x25da03dc10f0eee 0x260c03d410f809e 0x73e19a890c80f7) (w 0x28aa0fdc26b0495 0x49a24ccafb11b6 0xe4409044bb964e 0x17a447d889489e7)) (q (w 0x246c22e83a689ff 0x6745a043a78582 0x16361d8802e833b 0x1b7e17882fd0ec5) (w 0x1b7a393c0d30de1 0x147436e47638a3e 0x148443e86ce8eef 0x14c45e683810db6)))) (q (q (q (w 0x148c0f280448f27 0x2fdc24f86db146e 0x1b223d5c341126e 0x7dc36582c105f2) (w 0x1eac3678525008a 0x243c2d084fb0a6e 0x1e4c263858b0d4a 0x1b3a3c9c6d9141e)) (q (w 0x146c28e86db17f2 0x1b6450787930dba 0x1eae17f86168f27 0x2cd23e1ca530db5) (w 0x35b40fb86cb1332 0x148c28d80450dba 0x21f41ab83810f86 0x103c3708a0f0db6))) (q (q (w 0x1b3c5fc86d90d9e 0x4aa3e1c6d9141e 0x140c49481df0a4a 0xc5c4da86ca8257) (w 0x31f4365431785ee 0xc5c36489ad0a4a 0x15742c586ad0c66 0x4ac03d877b0dc6)) (q (w 0x103c370840d0936 0x14dc5e684c70f86 0x1b642038a0f0a06 0x243c3c98c028257) (w 0x1ec2ae858b0d4a 0x239c50086e309fa 0x2f34263812b089a 0x1b8436c8a0f081a))))) (q (q (q (q (w 0x27bc3e18777081e 0x282c0a4412b8f86 0x210c515431783ee 0x322403d46a58c56) (w 0x183a3bbc3350db3 0x1ea3bdc44f08a2 0x13dc03d479394ca 0x1f0e23b840889ef)) (q (w 0x1ea3f3caff00f5 0x32c433945698ad2 0x1b7404887908fdf 0x20262368c5e8ff3) (w 0x1c8a40bca4f19dd 0x234095482585ea 0x20de2598c329063 0x127a41fc46d088d))) (q (q (w 0xbc426582af0476 0x22543a18538912b 0x1b223a1c4cb055e 0xbbc3d34895811a) (w 0x15662ac807a921b 0x1ea16cc2d90a71 0xbd438749399b9a 0xc841cf8714928b)) (q (w 0x2b3403d4983863a 0x27be1a584c2936b 0x26ba527c2ef179d 0x2740144a65889a) (w 0x37402f8ccc94df 0x32c434d405f813a 0x22fc03d4ab58a86 0x2b361728a9a917f)))) (q (q (q (w 0x34024f7c4d113dd 0x11fc40448319062 0x24b448782ce9013 0x1f6c288879c859f) (w 0x112568c5250fd6 0x2c541fc44d789ae 0x1cac453871095d3 0x1d9c37a4aeb8e26)) (q (w 0x1fac36787830f3a 0x37457a47678e2e 0x2e342ba8a4695eb 0x22ce16088b28aeb) (w 0xfc2494c92900f5 0x347c43343f18942 0xf0403d4afb93da 0x836106807a8783))) (q (q (w 0x1ea107c20f00f5 0x15bc03d42118422 0x15ce2b9807a8adf 0x1ea2a9c55300f5) (w 0x155403d45518aa2 0x1286250807a8aab 0x1ea2c1c53d0b05 0x14f424f48a19142)) (q (w 0x152e2a5807a893f 0x1ea1e7c53d079d 0x15c403d456b8ad6 0xeee1dd807a8ae3) (w 0xf221dfc3bf00f5 0x14f41e643c98a7a 0xf4629e83d0879b 0x1ea1e3c3c700f5)))))) (q (q (q (q (q (w 0x14f410d43c5878a 0x15b62b6807a8437 0x128a10ac21500f5 0x27ec03d44a38a7a) (w 0x279629e89e493f7 0x1ea518ca3100f5 0x2a6c03d470d8e1a 0x2aee55d807a9537)) (q (w 0x1ea570cae100f5 0x2e3403d43998732 0x2a7629e8a9c95ff 0x1ea593cb8700f5) (w 0x28bc03d486190c2 0x2c16582807a945f 0x1ea357c6af00f5 0x14f41b64b29971e))) (q (q (w 0x2d065f7807a86db 0x2f12348c69100f5 0x21cc03d4b518a7a 0x2d7e29e8bc690e7) (w 0x1ea5bdc53d16f5 0x1a2403d487f90fe 0x284e509807a8d13 0x1ea543ca8700f5)) (q (w 0x155c03d4b0f961e 0x10be217807a8aaf 0x1ea465c8cb00f5 0x1a1403d4b8798aa) (w 0x160629e85808d0b 0x1ea3a9c75300f5 0x249403d48a99152 0x28b6516807a924b)))) (q (q (q (w 0x2fca46bc8d700f5 0x14f466f4b8d8a7a 0x2f16654807a971f 0x1ea5cdcb9b00f5) (w 0x2fd403d45ab8b56 0x2b8e571807a978f 0x1ea5e6ccf300f5 0x341c03d4be399c6)) (q (w 0x2fce687807a97df 0x1ea083c10700f5 0x188403d42398472 0x182e305807a8c43) (w 0x1ea560cac100f5 0x11ac03d46a78d4e 0x136626c807a88d7 0x1ea1bdc53d06f5))) (q (q (w 0x355c03d4b5d96ba 0x23ce479807a97eb 0x1ea5fecc3500f5 0x14f46844a47948e) (w 0x17c629e85f09817 0x1ea2a7c54f00f5 0x14f46c9448f891e 0x220629e88809863)) (q (w 0x2b7a289c53d0a25 0x365403d4adf8a7a 0x284629e8a109867 0x1ea61acda100f5) (w 0x36f403d42e585ca 0x3156653807a9877 0xa2a4f6c53d13d9 0x14f4704428b8a7a))))) (q (q (q (q (w 0x31c669e807a98bf 0x1ea643cc9f00f5 0x322c03d4a039406 0x8ee11d807a9913) (w 0x23d23f6c7ed00f5 0x14f458448f58a7a 0x26c64d8807a9613 0x1ea2fcc5f900f5)) (q (w 0x2e9403d48c99192 0x313e29e8c4e974b 0x1ea0e9c1d300f5 0x11ec03d4c8b9b8e) (w 0x4fe09f807a88f7 0x1ea64acd3900f5 0x3403d4217842e 0x327e6d6807a801b))) (q (q (w 0x1ea27ec4fd00f5 0x6d403d4485890a 0x329e674807a836b 0x1ea10fc21f00f5) (w 0x7c03d46b38d66 0xe2e29e838a803f 0x281a032c06500f5 0x1bac03d4a078a7a)) (q (w 0x86010807a8dd7 0x1ea44bc89700f5 0x15d403d4acd959a 0x1ee1f8807a8aeb) (w 0x1ea21f8c53d15f5 0x9946e2453d903e 0xb2427182a495f7 0x1c2a271c0d308b6)))) (q (q (q (w 0x23b4677470b9a0a 0x32c63048ca98c56 0x16dc2da850d0af9 0x21408c457d82e6) (w 0x241e4838804810b 0x19e03380fd022d 0x3f63c7851b0f21 0x28fa65cc1471061)) (q (w 0x11fc4a147b58f6a 0x338e1938d6099bf 0x7de52d81f7055d 0xc32511ca2316a1) (w 0x11d45a84ce98572 0x492679c32d06ba 0x335c3234cfd81b6 0x33fe48785a28c8f))) (q (q (w 0x1e4428f82f90ebd 0x37ac22a87208ebf 0x20cc35c87be8e43 0x346c02289c90a46) (w 0x156c29b81f903e6 0x15ac29985730966 0x2f140e685ae8a67 0x1ae628785af83a6)) (q (w 0x340643383a31c29 0x34043dc891110b9 0x5c43fe890a9a03 0x341e33387be9a0b) (w 0x34162878d050855 0x16e2684ccf71719 0x143c49e45b98ed6 0x2f646308b728ed7))))))) (q (q (q (q (q (q (w 0x2dfa49ec50f02e2 0xbac5c64b899712 0x279c70c493d927a 0xbac49e81b502e2) (w 0x289c388493d8a1e 0xa437787a10f46 0xafc0af4c618482 0x1efc3d380d30eb2)) (q (w 0x16420afc8050dfe 0x7cc3334d0f898e 0x314662889e29a23 0x1eda691c9111c25) (w 0x34c40547278e4e 0x1fa442d87b29a57 0xcfc6844d399c2a 0x216e132885a867f))) (q (q (w 0x342642d8d2b0e09 0x34e41708d010059 0x14c42638045052e 0xb434e8532805b) (w 0x37bc226876b03e6 0xcfc5e2853106fe 0x34142d983ef0916 0x143c66981cd0b6e)) (q (w 0x1c9a016c241127a 0x14c4263802d1a12 0x341419f8bc50ed6 0x143c66981cd127a) (w 0x734576885a805b 0x143c52285b70f5a 0x216c6888aec839b 0x20ca170c7ad0f4e)))) (q (q (q (w 0x14c4263866710b6 0xb428782e105f2 0x15c467b8cc285c3 0x7341708def0916) (w 0xb419f893d1a0a 0x122c6f78d06839b 0x16dc17c85b307de 0x143c0e6879905b6)) (q (w 0xb43b5893d1a0a 0xb619f850f0b5e 0xb6016855b1891 0xb40b887fd11cd) (w 0x3832016c50f0856 0xb415c85b702e2 0x199c4d341cd8a1e 0x14dc0f98def0ed6))) (q (q (w 0x7342d983ef0916 0x2f1449e85b71a0a 0xcfc287802d0572 0x199c433883285b7) (w 0x7cc16d844d12e2 0x7342458def0a6e 0x16cc5e2855b07de 0xcfc01682b90b6e)) (q (w 0xb62878d05127a 0x73614182890015 0x2e42141c0af0e91 0x1bc5f742898696) (w 0xb6e58787e7186a 0x14043578b890665 0x86a170c4a10ba6 0x12bc550433f8462))))) (q (q (q (q (w 0x1574470442b8656 0x14ce04887688917 0xf222d7c51d0f21 0x114c5b543c987c6) (w 0x10ae256842a87c7 0x1e4429e86e90465 0x2d5234ec7a90e02 0x1a1c40c46af8762)) (q (w 0x9e467889968dd3 0x33e2215c42b04fe 0x1c9e49181f5143a 0x1b6a3b5c2650611) (w 0x266a3fec6dd0a36 0x4f44ea48e18aba 0x34cc50287c6927b 0x266e19a8b0c932f))) (q (q (w 0x20b2502ca8f0ed5 0xae416082bf0b72 0xcae25884b30656 0x5cc12d8967075d) (w 0xa42258c17102da 0x12b425f42918846 0x7fc2fc44b3895e 0x18ac4768c21048e)) (q (w 0xbe43d2832b0ed6 0x12b4259817715a6 0x5b464184b1095e 0xa44414817102e6) (w 0x12b445e416d8482 0x5b60b6878d095e 0x5c6022851f1889 0x2fa41ba416d82da)))) (q (q (q (w 0x91e1328ab682e7 0x5b44088c0d1921 0xbcc527416d85e6 0x5b60b681708523) (w 0x199c6758c4f07a1 0x1c431480390262 0x18a401c887d003a 0x76038801d186e)) (q (w 0xe603883d11c39 0xfdc098c9030b21 0x2a5c39489f7098e 0xeac04580bf0106) (w 0x1c64178871300e2 0xd9400e839a817f 0xe605f80a90072 0xe4201801d0739))) (q (q (w 0xce44428396803b 0x374520403982da 0x1edc3cc80a9909e 0x5c66a7815c817f) (w 0xcae4aa8071098a 0x1e8437c81a91751 0x24b421e87b7100a 0x2cbc06785e70c3e)) (q (w 0xae446180be8673 0xbf402283390232 0xd441b38033007a 0x7417883ab0116) (w 0xbdc1e583e7191a 0xce03883ff0656 0xcc05fcae51295 0x2f7c37f40338656)))))) (q (q (q (q (q (w 0xce633387bf0f4e 0xcac0198365017d 0xcd41d588648067 0x7404582f7029a) (w 0x30a00ec0330806 0x7600e80711a9e 0x1e62019c1270e45 0x7205fc9971a66)) (q (w 0xcae17f801d87fe 0x30221ec43f1919 0xcac03883ff1a9e 0x58c0b38c708183) (w 0xd8c1b383d102ca 0x30405580a700e2 0x3a055c16d003a 0xd9403883010cce))) (q (q (w 0x30405580a7040e 0x4d41cd40a7803a 0xe200ec0a7003a 0x2f406184010816) (w 0x2752053c2f10006 0xc05e80c30822 0xb7a055c0a705e2 0xf3c17240c182da)) (q (w 0x128c07682e482c7 0x10c59081110236 0xc297802510c6 0x46a103c16d010e) (w 0x21c43184410086 0x2c103841502da 0x5041788a2903f2 0x10e0b680c105e6)))) (q (q (q (w 0xf401d85050c21 0x31c0e680410222 0x1146b580c10086 0x50405380ab05e6) (w 0xbc400180c3017a 0x5b45ff403b82da 0xcb41ae8b50807b 0x10e0b683328083)) (q (w 0x239a043c16d11c9 0x5b443140a782da 0x3060b6890a8157 0x285a061c16d141d) (w 0x5b452f40c782da 0x46e0b68afe8223 0x1a005c16d0015 0x5b4577400782da))) (q (q (w 0x7e60b68408839b 0x310a103c16d16c1 0x5b45a042df82da 0xcce0b684728657) (w 0x2f2a05cc16d0171 0x5b40a543cf82da 0xf460b6887e8297 0x2dca1ffc16d1429)) (q (w 0x5b435a440182da 0x11ce0b68b868813 0x2a42251c16d1345 0x5b434244ad82da) (w 0x12c60b68930895f 0x3392259c16d1879 0x5b45f7450582da 0x8e60b682388a5f))))) (q (q (q (q (w 0x69a26cc16d09b1 0x5b410141a782da 0x16e60b68a3c8407 0x34622fcc16d1431) (w 0x5b460f468582da 0x1e360b68dae8d6b 0x28023d2c16d1b65 0x5b466b481182da)) (q (w 0x99e0b682669053 0x321a416c16d18e1 0x5b43b8486382da 0xd560b683548ee3) (w 0x344a260c16d0981 0x5b468d486582da 0x22160b68cfa90ff 0x11ea472c16d19b9))) (q (q (w 0x5b4220447b82da 0x192e0b6864a8883 0x356a113c16d044d 0x5b42bf48e782da) (w 0x360b6800c8aff 0x13f2481c16d1a19 0x5b470d44fd82da 0x87e0b6821e9217)) (q (w 0x26da1ecc16d07b1 0x5b40aa493182da 0x25560b68baa82ab 0x24e24b3c16d140d) (w 0x5b4544493982da 0x1f0e0b687c2932f 0x20222bac16d0ae9 0x5b444b480982da)))) (q (q (q (w 0x191e0b68646912f 0x42216dc16d05b5 0x5b4170410982da 0x7ee04881fa82db) (w 0x2302170c69f0ed5 0xeac45f469f813a 0xde402c80c49183 0x268e3338cea80b3)) (q (w 0x30424dbc39f0f95 0x1aea4fbc3210646 0x199a500c09d162a 0x14843e44a0785e6) (w 0x285617c8666941f 0x1c5250bcc4103f1 0x195c35d809d0602 0xc8c10285470d32))) (q (q (w 0xc043334a198642 0x2abc14d8308943b 0x1f5a14dc7b11096 0x1f5426585ab135a) (w 0x186c14d825b04ca 0x1aec32c86330bda 0x286450e8715013a 0x199c3cd8a070f62)) (q (w 0x383c3e6429b942a 0xc8418f80ab181e 0x1aec6ed86cc8d77 0x28543cd829b0f96) (w 0x1aee50387b1141e 0x1f2c35d86e70e29 0xa6e50786670536 0x1b341798ddb0f61))))))))) (q (q (q (q (q (q (q (q (w 0x2c643d846bb86aa 0x28ac42182f30c56 0x1aec37982f90f36 0x114c0d0812c8d77) (w 0x10c3e682c1115a 0xbcc34482db0f62 0x1e6c19084a1164e 0xbcc3d8412d85f2)) (q (w 0x27dc34d86331ba2 0x26044d687b08d9b 0x151c3ea869b0c66 0xc8c09682050d9a) (w 0xbe43cd82410642 0xa6c3e886bb0f9e 0x77c4e98928825b 0x2714315897d19aa))) (q (q (w 0xbcc3d88ac30faa 0x1e6c09687d70a02 0x1f44190832305f2 0xc8418e89b70536) (w 0x12845ab821e825b 0xc8419189d283bf 0xd8c43e89b68647 0xa6c3e88321063a)) (q (w 0x12842e9821e8d77 0x149435d87c88d9b 0x21da35dc12d0eca 0x30c3eb87cf08a6) (w 0x2fdc190831f05be 0x1f4450087cb0682 0x1aee35d87cd0536 0x1aec3d8c5250f91)))) (q (q (q (w 0x1c52096c12d0eca 0x1bca35dc12d05f6 0x28c408c87cd188e 0x8640348073145e) (w 0xf451687d70086 0x5bc01681c70392 0x2e243de8bcf0342 0x1284120831f1252)) (q (w 0x1f4418086bb0f36 0x46609687150536 0x1f4408c8503043d 0xc741fa41198536) (w 0xc8c34c86570642 0x31045bd41c78232 0x1f3a0e4c50105be 0x7243eb84530f4a))) (q (q (w 0x30bc3e68437089a 0xc043b285250f92 0xc8418f81c70f96 0x4b438a829b0fa2) (w 0x464191869915b2 0x46417d879a8233 0x10e208cc12d0e2a 0x1b62096c4f90196)) (q (w 0xe943e441c78306 0xc8e25085488537 0x1d921d2c4a11635 0xc0408c87d30a3e) (w 0x27c221cc7cb1306 0x30a27ccca7078e 0x1f4c1d487cf17ee 0xa6c21c83410232))))) (q (q (q (q (w 0x1f4214dc1190fa6 0x4643e9829b0a36 0x128417c82da8233 0x46417e87808537) (w 0x1aee33387d08873 0x1ef608c82ff0f01 0x33523e4c1df112d 0x29fc31089c910fe)) (q (w 0x22a435b46218942 0x16aa35bc16f041a 0x296c0e8847b0336 0x7e223dc4cb0fda) (w 0x383a3e7c56b15f2 0x1f2a18fc321063e 0xc76190831d07ea 0x1c52190c4390ec9))) (q (q (w 0x1ad218fc7bd063e 0x1bcc0658439985a 0x19642f68a2b024a 0x1f341b18c2f063a) (w 0x1e6c3de8715063e 0x4643c082f70f62 0x46619081d70d76 0x262c456897706d5)) (q (w 0x156457182350562 0xc43081990aa2 0x6242508c4d000a 0x71430e40038db2) (w 0x22b424d83490a6e 0xb943a9804307a2 0xc50983cb126e 0x128462688610332)))) (q (q (q (w 0xe36c8187000a 0xc0e2c5950aad 0x1b640c488610942 0xc76456821e8007) (w 0x128459086d903d2 0x128418e431f8006 0x136c193842e863b 0x2b043058b050692)) (q (w 0xfc594898b041a 0x21840cc84a1063a 0x2c42106c31f0db2 0x16542a943218942) (w 0x28b2305c4a104a6 0x95c12986210d6e 0x1b64250860b0642 0x94e106831f10c2))) (q (q (w 0x2d7445687ab06d5 0xc7c0c2820d04a6 0xe25086d90006 0x9c0ab836711ad) (w 0x14640b48b6d09b6 0x141c10f40278942 0x8361fe82b6830b 0x6145708add064e)) (q (w 0x10a129c4a10006 0x273212bc33b06b2 0x210c42b862b0b26 0x8f441881270bd2) (w 0x2042d48999098e 0xbb417e83ed0602 0xae415583131572 0x126c2ac855b106e)))))) (q (q (q (q (q (w 0x16dc54d83b513c2 0x2b744da8253065e 0x2b84594803f04ae 0xc7400184a1030a) (w 0x103c2ca88d6830b 0x128410685510236 0xc9c106c1850006 0xc250825715ba)) (q (w 0x94e25086891652 0x6ea106ca130419 0x2b4c35382f70012 0x21cc0ca81dd106e) (w 0xd3419e842f0a72 0xc2508327176a 0x94c0e584eb030a 0x2020eeca13063a))) (q (q (w 0x126c097823d073e 0xcd40f580ad05ee 0x196c0218c29070a 0x8341cd84a10682) (w 0x94c275800303ba 0x161a12bca13063a 0x2db215bc16b09a6 0x21cc25f82b710c6)) (q (w 0xeac4508558856f 0xadc0f58257015a 0xd141a0839b1852 0x774021820d16ae) (w 0x94c27581cb1426 0x1284001831d030a 0x61617287ce8007 0x10a0e5c8550249)))) (q (q (q (w 0xedc02141dd86ba 0x2dc05988de83d7 0x11240f880fa816f 0x1ae035804281f7) (w 0x2bc418789bb0d91 0x8361ba86730c66 0x464228844f1565 0x95e05a83dc84a7)) (q (w 0x20d215bc4a11459 0x149433387eb09b2 0x29c410f431383ae 0x14943ee431d8942) (w 0x347c43b87da863f 0x2ca41a8831f0a4a 0x11400183d10a06 0x16dc1558d98863f))) (q (q (w 0x7141e8831f0a02 0x6241d583c102c6 0x218436c8405115a 0x1d4c509821f126e) (w 0x141a38c4d138e 0x5fc2fc41638942 0x12e445c8ccb179e 0xc9c6b78cca82ff)) (q (w 0x17e426789d4838b 0x8440bf8c89038a 0x85c2a78559080a 0xd845668159078a) (w 0x22b42838b2906b2 0xc7410f8003064e 0x46a0bfc1630942 0x71625083c50d12))))) (q (q (q (q (w 0x1e4441c8dd10f51 0x2752155c83b0f82 0x30a418fc5030006 0x7140ac803f1652) (w 0x128410f88ad02c6 0x24dc18f84ee807f 0x128410f89c306c2 0x62c0b48cbe863f)) (q (w 0x1564644821103d2 0xf1410b854f0dd6 0x58c01f831f02b2 0x5fc250821f115a) (w 0x14bc3fd87e6807f 0x87c456803f179a 0x2aa01fc4a102c6 0x62e1a0817f97ee))) (q (q (w 0x23404e86dd0052 0x75c4b5895d0f22 0x20ea182c30519b2 0x1545b442398472) (w 0x15d42b98a4680ab 0xc862328d9e863f 0x2e6202ac0551205 0xd1c36c432f869e)) (q (w 0x3092011c1630046 0xf744914163882e 0x1f0429e8846867b 0xd3e39282f3069b) (w 0x1d643fb841719b1 0x21b42e7862b155e 0xbcc3e08afd0c4a 0x1c94065834f0dba)))) (q (q (q (w 0x814075870101e6 0xd863c880f90f52 0x28aa1b5caaf0fed 0x1ea439283d1909a) (w 0x1f0407c853d0e02 0x1d62217c0eb01e6 0x14f43b5444f8d4a 0x322c17988390f82)) (q (w 0xbf43c880eb01f2 0x168c27082a48973 0x18ac25c883b0592 0x179c421861f121e) (w 0x1fdc2ad8791155e 0x25ac19e855505fa 0x1b40658ca7105e 0x3cc392807500e6))) (q (q (w 0x3ac38080f90f52 0x1d617e836080e7 0x81404e8b83155d 0xbc41ee87910fee) (w 0x1d4022842f1656 0x3cc392806d0196 0x1ce03980f90f52 0x42441c85ad1029)) (q (w 0x10c03ac44d0826 0x1b742aa855b07de 0x286c29780a500de 0x1be1e38073088e) (w 0x3ce4f8830112d5 0x3cc07ccb2b1b21 0x113424b86970e4a 0x1fdc1e38073088e))))))) (q (q (q (q (q (q (w 0xc32079c79100de 0xa9609b81390a7a 0x1692079c0f31029 0x7fc48785550ab6) (w 0x27453187410bce 0x31c079433d8592 0x3ce1e380731436 0x1c941b0c44d1209)) (q (w 0x1cc1b0844687df 0x20543fb8725078e 0xcf441d436180de 0x1134237883f0e02) (w 0x111c1b087250f52 0x1bc3fb83c700e6 0x2814599853c80df 0x18cc3c887c10556))) (q (q (w 0xbd441c84970ce6 0xf1c0398447089a 0x3cc3c8881500de 0xf1c039844708da) (w 0x25ac6c38b2a81e7 0x3cc180804517fa 0x1be3c8806f0482 0x1bc24782fd17f9)) (q (w 0x156417c8bfc80df 0xf1c03780051142 0x1a0c264406f8012 0x3ce2c58d2f04d2) (w 0xcf6425886b0b1d 0x31921b0c2fd12c1 0x1c9424c883b107e 0x1f943d48701127a)))) (q (q (q (w 0x12e616088c2885f 0x20ec3e084eb813a 0x4e459981410e4a 0x1ea403980c9085e) (w 0x1d04380442f8f22 0x1a40ff842e8a5f 0x1dc00280091546 0xd84037821b045e)) (q (w 0x125c40a40698fee 0x11343ac870108de 0x23b4223866f0c56 0x1f0413182490c32) (w 0x1e443fc896105e6 0x1ea403b81ff00e6 0xbf403486dd0fee 0x2a8c1ff406992c2))) (q (q (w 0x1cc03b80050012 0x1a403983fe845f 0x1dc00280091546 0x10be17e896a80d3) (w 0x34ec29e454f93e2 0xfbc40a45519666 0x1c921f7c7f708de 0x1ea41f7852f8a5e)) (q (w 0x1e44392809d088e 0xc1a1f7c7f70a9e 0x154463787c119b2 0x20ec59989eb1a76) (w 0xc04392809d07de 0xcfc10d8d7d008a 0x27c40ff854f0f22 0x1bc03b807300d2))))) (q (q (q (q (w 0x360a034c22f0fee 0x1a6c27a82c90ba2 0x151c38088811076 0x127435a80430182) (w 0x1ea40048d4d0eea 0x10fc1de83ab00de 0xbdc3d4407780e6 0x27c443e8076845f)) (q (w 0x1cc4b58d3f06c6 0x1de03787a9040a 0x1fdc1d5809d14f5 0xfbe18087250786) (w 0x1e4221fcb8f1071 0x25aa1f7c2fd07de 0x2400280531592 0x28ca2a7c2fb07de))) (q (q (w 0x1dc3c8453b8a76 0x14c2a783ef05fe 0x24002896b1592 0x27c44b5407787de) (w 0xc041f7c07300ee 0x2dc419984468a9f 0x127c3c2824119b2 0x27c4599883b0f82)) (q (w 0x1dc037808b0f52 0x2343c2455180e6 0x1a411a821a8aeb 0x98c2ba406980de) (w 0x1e403f86dd0437 0x1ea403787c10aa2 0x904034854f0e4a 0x1cc03b8b331076)))) (q (q (q (w 0xd3a034c3ef05e6 0x173c1b5423598de 0x1f0457e862502c6 0x31bc11a86dd05e6) (w 0x153c39280690e02 0x1dc4f8849f040a 0xfbc3d4806f00e6 0x1412034c3ef19ce)) (q (w 0xbe4034434f814a 0x1cc03b89f112d6 0xbe40228b2b00d3 0x298c46d8afc80ef) (w 0x2741c88ae886d7 0x1fdc39287e50723 0xd843c843ef80d2 0x1d21f7c06907de))) (q (q (w 0x2ccc1998413087e 0x2ec36e8791046a 0x111c50d83ff069e 0xfbc1e18b2b008a) (w 0x1a403780730012 0x32a43ac406f80ee 0x1bc03480f880e7 0x1d61808b2080df)) (q (w 0x1c0440a80d30d39 0x1de14b8139027a 0x1e419f8387079d 0x223c24b407980fe) (w 0x34e001896a8177 0x1bc05d88150602 0x12841ca8b208177 0x8d6004800512d6)))))) (q (q (q (q (q (w 0xbec152433f85f6 0x1f041808961067e 0x19cc31980a105ea 0x4dc1ca8074854b) (w 0x1ea46668077093a 0xec4291882f05f6 0x1bc4038009000a 0x1fdc3c880a105ea)) (q (w 0x4da03ac97d008a 0xbec05d8139046a 0x1e203bc0a1054a 0xae466c81150792) (w 0x1c0403f830d061e 0x8d403a862b1632 0x1bc17d81370f52 0x1e605082f50f82))) (q (q (w 0x223c31d807500ed 0x1e409c813d102a 0x1d6180896100de 0x4e408983890b61) (w 0x20ec226888f00fe 0x163c1ba84970ab6 0x18bc31888570cde 0x205441c8cd9061e)) (q (w 0x1d420880ab082e 0xbd43e0806f100e 0x28e440a407585fe 0x394037844d111e) (w 0xec4385407780ea 0x201c4b58ca7040a 0x1fda03cc7a900de 0x21c41d807914ae)))) (q (q (q (w 0x3c409e80f90602 0x1d40728701000a 0x1e603b82ff0f22 0xbd43e0853d1235) (w 0x205403b800501e2 0x1d603a80e500f2 0x88a03bc0b3007d 0x201c1ba883b09ee)) (q (w 0xcd43f889010cd2 0x1b743fb80051642 0x205403b82ff0f22 0x2ff403780750006) (w 0x2c203cc30112d6 0x21e102826314ea 0xbec17a87a90f82 0x201c17f87f90f22))) (q (q (w 0x1d436e807900de 0xeac5ba40a18fee 0x1f0205dca67173e 0x1a6c17a86331516) (w 0x1ea410283010176 0xbfc3c880f905f6 0x1403c80a10166 0x1d6203ac0750dba)) (q (w 0x10443fb407984c6 0x2ce3aa81108143 0x126a05dc0031245 0x543f840e58982) (w 0x69c41488390fee 0x23ec24d838d01fe 0x1b7441881270bd2 0x1c9403780bb0166))))) (q (q (q (q (w 0x23c183401580ea 0x20e43fb82c104ea 0x120c0d388291076 0x1ea417887c10936) (w 0x543c882f70bea 0x1b7403780750e4a 0xbdc59687a88167 0x1d4392806f100e)) (q (w 0x543c882f10f82 0xbac2da40f19076 0x9f412d80f10906 0x2cc00a87911896) (w 0x3c413b8d1481e3 0x543c88c4b0b52 0x2cc62582810166 0x1c9200ac0150f22))) (q (q (w 0x74a059c0750c0e 0x17d4059883b0906 0x9fc17b88230f52 0x1d4392806f04f2) (w 0x2ce00a81450f82 0x3c63d485f51a39 0x1e4407fc83112b9 0x50c03a87250166)) (q (w 0x96c00a81450f82 0xbdc2fa81ca8167 0x1bc12d80b30526 0x1f040a180750e4a) (w 0x72a059c015028a 0x17d436e883904ea 0x44e03780750e4a 0x2f0c15c82c10471)))) (q (q (q (w 0x1bc3d485f50226 0x1f040a180750e4a 0xbdc0598015028a 0x44e6ec86dc8167) (w 0x4de41881450f82 0x540a180b30f22 0x1ea200ac0750e4a 0x8ba059c8071122)) (q (w 0x69e17887c10582 0x1f0403a8bc30e49 0x1444392422385e2 0x1bc4038075045f) (w 0xbdc17887c10f52 0x8e60e58724846b 0x24dc13a83531071 0x1417e80530472))) (q (q (w 0x1c942fa82f10f82 0x2436e806f00ea 0x1bc10e87f705ee 0x16a417b801500ea) (w 0x163a10ec2351076 0x4545c782d519b2 0x1a8c05980e91b02 0x31ac32c89010bda)) (q (w 0x1fdc41c84810762 0x201c20884230222 0x1e4403a872500de 0x50c03f8015043a) (w 0x3a6414849a8167 0x201c07487730fed 0x2cc36e801500de 0x4da00ac0750e4a)))))))) (q (q (q (q (q (q (q (w 0x5410e87910166 0x2c7200ac0750e4a 0x201a059c7a90bea 0x17a447d80e98162) (w 0x1bc00a8b670246 0x336209bc0750e4a 0x162417c80b305e6 0x1d4392806f0482)) (q (w 0x8742078838843b 0x24da10ec1370fee 0x8740228b2b00a6 0x2400281370fee) (w 0x1044418413780ea 0x4dc04e87f7043b 0x2f0a09bc0750e4a 0xbc43e082358a7a))) (q (q (w 0x545b381370f22 0xbdc03a872500de 0x8d213bc1370f22 0x1c9400a8b6705ee) (w 0x8d63e0806f00ea 0xb3431586d10b85 0x24cc1838843044a 0x336404e8b030d3e)) (q (w 0x1f0441087510f22 0x9e6288883a844b 0x1fdc45d82350449 0x201c02b84110846) (w 0x1c9400a8b670e02 0x89613b806f00ea 0x23fc11ac2cf0bcd 0x20ec5a68003105e)))) (q (q (q (w 0x201c211811119be 0xfcc2268b670e02 0xa4e04e830684fb 0x894050827d0f81) (w 0x1d4392801504ee 0xcd4346422580de 0x1e4408881210176 0x28411282f1028e)) (q (w 0x1d4392801516ce 0x34a050c27700de 0x9dc05d422585e6 0xbe4069427d80de) (w 0xa965b38791069a 0x9c413688a315f9 0x179c18381a50c3e 0x1fdc401808f1496))) (q (q (w 0xbdc46487a90a7a 0xc41782a50482 0x1b7411287c104fa 0x1c0441080570142) (w 0x1d4392801516ce 0xa4a00ac27700de 0x2863e0879119b2 0x16aa0d2c03f1af9)) (q (w 0x9e4112c925096e 0xa0412c82f70f52 0x1d4392806f100e 0x28c17887c1042a) (w 0x69e0d3883a84db 0x250c1a587531619 0x69429287e5084e 0x540da82fd008a))))) (q (q (q (q (w 0x88c15c81a70146 0x14f2051c06f04da 0xbc411180a305ee 0x174410482a28147) (w 0x2a0c536867307ae 0x20ec0d3845306ea 0x162417b87a9117e 0x904037880700ae)) (q (w 0xf1400a8815042a 0x10c4509842e834b 0x541e280b5034a 0x94c2c740b58146) (w 0x215c410883904ea 0x19a41ba84970bd2 0x6963fb8a3f1086 0x1c4678822504b1))) (q (q (w 0x69445f81d3124a 0x20ec17b87a917ce 0x19a424b8375089a 0x1fdc51f88430c56) (w 0x1f0405186dd016a 0x1bc40382f1042a 0x5440a80750e4a 0x31ac0ff88c080e3)) (q (w 0x2d2c15c87a90546 0x114c41d856b020e 0x187c403844d111e 0x125c2f488fb0bce) (w 0x205455788430cd2 0x5403780a38fee 0x1d439280710f22 0x20ec1738030816b)))) (q (q (q (w 0x19a424b8375089a 0x289c3808aaf1086 0x289c380814100fe 0x1bc4038015102a) (w 0x1c943fb80710f22 0x1b4466403180ea 0xc417180c90636 0x289c380814100fe)) (q (w 0x1bc4038015102a 0x1c943fb80710f22 0x8a4129403180ea 0x19a42c7849706ea) (w 0x1b62f4884310ae 0x96c064caaf0f3e 0x2d441c88210062 0x1bc4038015102a))) (q (q (w 0x1c943fb80710f22 0x3364064403180ea 0x69641c87911042 0xc436e826b0191) (w 0x1fdc05a8839034a 0x1c9403788071042 0x1e4400a881500ea 0x1b4499403180e2)) (q (w 0xa8c3d4406d8246 0x94c0ff88a1045a 0x215c2c7855b0aaa 0x142f385e90c3e) (w 0xc41e288210012 0x5440a84531072 0x1c94092806f100e 0x2aa439240b580ea)))))) (q (q (q (q (q (w 0x69e00a881500ea 0x50403383890155 0xb9c2db86dd05de 0x2d441d8cd904d6) (w 0x69c226888f08a6 0x1d403788070012 0xc43c88015102a 0x1f02033c0711072)) (q (w 0x41c15c82e7108e 0x125c1ba844d1076 0x264c42187010cd2 0x1b7205ac08d0246) (w 0xc403380b5082e 0x1bc40380710f22 0x5440a80750e4a 0xc608c85c4802b))) (q (q (w 0x119a033c1190b8d 0x46419240718232 0x69e08c863e816b 0x1902104c1190c1d) (w 0x4642f942238232 0x8b608c85ba844b 0x1d3a129c1190b7d 0x4641a1426d8232)) (q (w 0x9de08c8bd084e3 0x34c20a9c11902a5 0x46469a42798232 0x24e08c809284fb) (w 0x432122c1190489 0x46422f410d8232 0x38608c80e08503 0xe9a149c1190e95)))) (q (q (q (w 0x4643bd42a58232 0x16608c8058859b 0x125a08cc2f912d5 0x125a16ac44d0fde) (w 0x176c33480c50206 0x211c5f585e91086 0x462171c263011a 0xc140224119807e)) (q (w 0x19c4359804b0e4a 0x309449b8a67078a 0x4666a781188603 0x46417b8bfd173d) (w 0xc6e02586708233 0x379a08cc2f90231 0x46608c87e505f2 0x33a14bc2970299))) (q (q (w 0x2401d40cf823a 0xbe61c68b928077 0x16f2192cb0914cd 0x178437f4035806a) (w 0x268c33387a7067f 0x1bc40d48a488687 0xd0c3df87130f32 0x12c419d88e7017e)) (q (w 0xbfc17b82f116ba 0x112c1dd83971092 0xd941cd804b008a 0xd363b187c08687) (w 0x1efa01ac0350685 0x306a1a1c7231786 0x221c627434f8682 0xd41b28009069e))))) (q (q (q (q (w 0x253404e80fc806b 0xe1e28d86fe86a7 0x1efc3d38dd11065 0x12621cac8350f1e) (w 0x1e9c39186ff040a 0xe9e33388350f1e 0x199c4d1839f0f1d 0x1246c58397066a)) (q (w 0x313c01a80290b7a 0x112c1d5834f0012 0x148c3c7403586ca 0xf262918722878b) (w 0x313c01a803716b9 0xd942de834f0012 0x34fc6b94035910e 0x7c401a815d006a))) (q (q (w 0xd961e08446806f 0x7821f7c22d0411 0x2d620f0c5031556 0x24d458b43f384ca) (w 0xffe41a851b1076 0x18cc142830f0f8d 0x96c5db86590eba 0xfac4068d4b0266)) (q (w 0xcd40e88955043e 0x12f2099c33b0086 0x24d433081331b92 0x2102099c3ff1076) (w 0x14943f542859aaa 0xa8401582a287d7 0x14f46378c508057 0x2ca1ffc7a90f82)))) (q (q (q (w 0x1ea2059c263011a 0xa72213c5f518a2 0x4942f384318d2a 0x1d44410826104ca) (w 0xaf415d85f5040a 0x1ea426e84270582 0xb1c0e085a6887f 0xfdc55384968383)) (q (w 0x18ac31889010cde 0x114429f8a6c88bf 0x8b405a820b01b6 0x1f42ea85d70c1a) (w 0x314009805b07be 0x304c2ec405b8452 0x1864313824b00b6 0x23453e88ab0d56))) (q (q (w 0x33441b1803680b7 0x148c36786db00fb 0xec45c540b58a4a 0x82e24e84a1199a) (w 0x17a114c4a115c5 0x195202fc4a1093a 0x6dc59b422d88a6 0x15746028c00836f)) (q (w 0x1a8c2c8858f098e 0x1e421efc49f11da 0x16dc2cc44679c02 0xe3c3d94481889a) (w 0x347a25bc2c101ba 0x13de65784531a8a 0x72a282cd2d0d35 0x72a29ec7b31c2a))))))) (q (q (q (q (q (w 0x8144ed454f99b2 0x278c458876a8aa3 0x33f404982cc8aeb 0x114c3ad882b0b9e) (w 0x385418787b28127 0x1eb42d686c88b0f 0x1656318830e8b27 0x11342298b690f5d)) (q (w 0xba4200857c8b4f 0x1edc06e87988afb 0xa0e05282828b5b 0x8a095c12b0da9) (w 0x12cc43e45bb95be 0x103624d840d0b7b 0x2b4a2dfc4030db1 0x438045c38942))) (q (q (w 0xbcc4d140018e0e 0x90c10985428b8b 0xf045f680aa8427 0x5740ad8a2c8487) (w 0xf0c07584448b8f 0x4de09b86708b9f 0x1b6a0b3c1670b8d 0x2c6c30845c78a46)) (q (w 0x127c17882f3008a 0xb409f8cf48bab 0x57209fc2f10f1e 0x299c1a78021014a) (w 0xbcc0228611126e 0x8617882db0782 0x35ac09f82991069 0x13f440282f50e46)))) (q (q (q (w 0x175401088830baa 0x64a010c2ef0f4e 0x20cc2ad81530a5a 0xb9c34081070b6a) (w 0x11346768451034e 0xfdc24b837507aa 0x210c42b88fb0cd2 0xbbc3d388910bd2)) (q (w 0x27440e89930dfe 0xbc43c780210fea 0x41e40282f50e46 0x179c22689af19d9) (w 0x1e9c44880dd1bbe 0x201408383b105de 0x1e3c01087f5013a 0x41e17a872305e2))) (q (q (w 0xa9c12681d91bd9 0x179c2f4861f0b96 0x843fa809d155e 0x1e9c10282f50e46) (w 0x14520a9c2f10f1e 0x7541c4858304f6 0x45c2db85b50112 0x5041738c5b022a)) (q (w 0x54c06580cd0dfe 0x2263d382f50e46 0x11e437f8a3b14c5 0x1fd404e8089089a) (w 0x41c17a87230042 0x226178878f0f4e 0x1c8c17889050f1d 0x45e01087f505ea))))) (q (q (w 0xbc43c78dff0f4d 0x843fa82f50e46 0x1e3c0bd8dec8283 0xb0c2e4415385e2) (w 0x54c13b89e3058e 0x172c126818f04fa 0x2ee42f385e90c3e 0x22441a81170282)) (w 0x20743a687a7040a 0x1e3c01087f5013a 0xbbc17a872305e2 0x113))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,9298276037809067155484),(1,129207717544050),(3,98967590600839),(5,98967590600843),(6,76472675576862014193336434),(7,1053922586415644778),(10,1080944732324888602),(12,34759975013187610843996182),(14,14161666199),(15,8670956108524597166144),(16,8634044606529095417953),(17,129207045775474),(18,13826056343),(19,2810231495004491473309301325632987796591493234),(20,14362787926),(21,1414163272303001611),(22,139104395567159),(23,19109802617489906538005272892369387551),(24,1823976541990764550),(25,1288158146892480534),(26,14698537099),(27,8670960626971927199878),(28,968390482010357899),(29,869281600038428811),(30,1085496717980836020),(31,129207045898354),(32,8670960626972396986483),(33,14228750536),(34,1425454),(35,544759813501309575274909819018),(42,9335137998015014060238),(44,46525008323706194241731185722183991302),(45,164713282907300581937537245383196120678425),(47,71032767134044326956818463),(48,103375628089504463476916294),(49,247616118444883903609112182790),(50,4584356940863936239962730404036722),(51,1841990940500246534),(52,1080984320984899696),(53,118211728736409),(54,20106885878558996533859774743619780630),(55,131956093378672),(56,37480390175752495332687900),(57,34759015656393339046174742),(58,131952066846832),(59,1058464120603566194),(60,11806208973589176360985),(61,136904969724018),(62,129207382008015),(64,1490998),(65,136903090692231),(66,66497856869814173953056908),(67,284753715308059931281048412182),(68,8633945505344510574689),(73,1062228719612579232597923848215),(74,1589839392301080632),(80,5030631850959625708466891609333786),(81,41377089701773414897772038017914232858),(83,139103322218696),(84,3357676757270472679446),(85,14430077081),(86,71032730763038616022532234),(88,1540294300586926102),(89,4868318102952823195203302232154137),(90,990912324745682968),(91,9298127374490807648380),(92,139104932864160),(93,1080987620258463858),(95,1135012671697158205),(96,139103053766856),(97,15101255884),(99,16711950540),(100,20106885878558996533999386883434733594),(103,981886983817388059),(105,1080987620258201714),(112,14942272559708702466054),(113,8080583716078418059286),(114,123708950970510),(116,103372012996054123224424470),(120,4868318102953192130084776423186457),(121,7626485627525516431318751587434530),(122,72543186845076880935141488),(124,16107815071),(125,66499000662538279307149450),(126,131957100298294),(127,8301719416050544992287),(130,34760011924705550136696863),(131,8634058117327977529441),(132,123709890978007),(134,30225322453892447301099559),(135,13892968583),(136,15101165721),(137,72541157491515054270701590),(139,8633945505343906521180),(140,1080982120619196528),(141,9298276035064046960754),(143,2213875024314985824278),(144,391851654179446810),(148,950361788171845811),(149,118207701319704),(150,94909347827387610566189106),(152,188574365188152),(153,76171514046627626737336407),(155,72543850833281343355224119),(159,626470506293101325034971873386),(165,1121528814138884321),(166,14362820694),(170,136904298946720),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,4746623647146921537925904060579895),(176,14905419600110310195234),(177,1080988169812959385),(178,95117554827398),(179,9298275986130812846194),(182,1139543212648259698),(184,1022430925001212042),(185,563003285842698296),(186,23757406307),(190,1324083581899038726),(191,1058464123825209497),(194,76473745654661374050680946),(197,129207046365337),(203,121509928083654),(206,13289005225),(207,37782289463144991978414102),(210,337599988720117791765793691190697895649306),(211,222657816199244),(213,4612122900030191558685),(214,28789956634),(217,1013431425616298014),(218,1139527816330846322),(219,1062978719373975691),(221,837765199746654346),(222,103371201321342812893478934),(223,1531950),(224,114859537981668596111482906),(226,9298276035064247771250),(227,1058454775425720434),(228,76473450479735696445268083),(229,35737886253082),(230,1139544861982859464),(231,194077157679126),(232,16712081581),(233,1139547609687761010),(238,1058466323184050376),(239,132506923425906),(240,1085496716705767610),(245,986406530055766216),(248,120960977551507),(251,1121528813534585014),(252,16711868620),(253,11437526309087280939033),(257,136904298463389),(259,76473745650166570851860680),(260,213311967363148),(261,581900428362091132477839433750),(262,56221765911538956247982145),(263,102816485367922),(264,99517816004722),(265,33800682143498843958459825322772186325648245358626),(266,100617327632498),(267,1017931725836279922),(268,837769598330101906),(269,37783174906860529969782809),(270,1013428117349589015),(271,15772254322),(273,224307083640908),(274,216060746432588),(275,1085496718383653079),(276,8670915572832033456242),(278,4612203985716957077526),(279,72541378911016574880587835),(281,12765583798204147130397),(282,86745039725303814443991066),(283,136904768463029),(284,8855148785698723004442),(285,1121523863517569138),(286,129203220398110),(287,139102986346675),(289,1067473522639708274),(290,14351832620417824284678),(291,66528037314615),(296,132506319397033),(297,1769933346462318598),(299,986406529787158675),(307,1139544860841803964),(310,4427745561524495286324),(312,34760196396652087762075682),(315,15089702383366206349318),(316,1824026575273467997),(317,139104932995265),(318,1837537374155579485),(320,1837523630058872861),(321,8265109703064537874528),(322,15201252160192411304001),(324,1646758),(325,1121528811319795827),(326,963870386419859479),(327,136905573605529),(328,1062978719843885228),(329,1837662170403078241),(330,292764765795901465),(331,14362001467),(332,563003285842649119),(333,8670956121171598631026),(334,503638508511097502809284319162434658304034),(338,14315236406134124847163),(341,792357796619945127609552519280),(342,9335156003616356540603),(343,1121528813534494894),(346,1544765462204956694),(347,9298276035061899214962),(358,1747451637511463003),(359,126035128862779262621941786),(362,121502544683030),(363,136905573720233),(364,8892375602900260929718),(365,8338914727845095194738),(367,139104396075212),(368,4464503914743447609375),(369,29318849450099363610312729),(370,995415378846400626),(380,8634085152670979055647),(384,41210936180014053980088797924726538305),(386,614090802672497257325397401631),(387,2398346976348290105366),(389,12655029451044868857912),(392,783713206447235206),(393,76171514199737919440044079),(394,292764215704543257),(395,596749668300000188691945586840),(396,118211593953303),(397,72543186917134474973069424),(398,139103993290866),(399,1117021914298490994),(400,4612231017210728374301),(401,8670956116773820547186),(402,8043748803866770161779),(405,1139547609620996210),(407,14430052518),(408,1139531116678127770),(409,121510733349021),(411,179225630400518),(412,10589485046187687264412),(414,36574286079811590749044767),(415,8633778846316418785311),(417,8633941004493057916954),(420,1085497818096672980),(422,131954281734208),(425,8855491097759551512599),(426,15100780697),(431,1053963273782313099),(432,16107815095),(434,990912328974418034),(437,2398342469450127876118),(438,579422437386274564424498511987),(441,2150160746651047763975837141057542),(442,193522435891291),(445,8302021239149329752179),(449,9335137998015013798062),(451,128653330358300),(453,76473708761182570936647795),(455,414381198799003674),(456,47834057859103),(458,792357796619918106011788296298),(460,9335133493865563725938),(463,391858252256043039),(466,8670938102375042629746),(467,623992508823287660576129646707),(471,74960116241692341310070841),(473,1139543212647899305),(474,1139539913509404845),(476,64684246675877799494352927),(477,120410819158130),(479,117112149532786),(480,120410953375858),(482,128655074705455),(483,120410684416114),(484,128653464035358),(486,963886882650996851),(487,16711778457),(488,292766965087592477),(492,1121528810447405224),(494,986406529786888339),(495,94003280688011086373216312),(497,4612203985716957077583),(500,1085495068377850032),(501,138552290541615),(502,127558516859049),(503,30226244885662377158197254),(504,5111781304273764268005498987069496),(505,931024605758256125914135322646),(511,594269254159224484082668666935),(512,139103053611165),(516,98968060395688),(518,123709488226464),(525,231455318769720),(526,4612231017208580890680),(531,4868318102952823195203302567895071),(532,75264635291046463315312792),(533,9187442432289728290988),(535,16108044471),(536,567611593492233933940398745359607082057762),(538,76170591763467142023053466),(540,986402131404890266),(542,995413179554685074),(543,39881606779602410751957295374520475679),(544,132506722214088),(551,292766415130451997),(559,11843796068308831887382),(563,8855274924974552252467),(565,1139547610694467698),(568,8338896709048270700712),(569,9335038901779036323954),(573,1139547611097129074),(574,1445706064028319770),(576,71334888480496226650529822),(578,9335137987018958012530),(580,7600770169994775822358),(581,37783396492984790827851801),(582,230905562538039),(583,1017933924591100018),(584,76170370253894177950154810),(585,4612231017208580890649),(588,562982392370028573),(591,15705333875),(592,15772442738),(593,1139531116342476954),(596,277331515939561726010775109666),(598,139103321989273),(599,1058463574002335858),(600,9335038906177552965786),(601,14832722120),(603,510089329237018575083804254239),(604,562985691508891670),(605,47834057662486),(608,14832754830),(612,197919610052648),(618,1008905284121591904),(619,136905372278830),(620,75264524660113918230118514),(621,1117024664621220008),(623,9335110970919289053399),(625,940939013525403961419945697309),(626,9298212941231439978587),(629,4612077867333056913439),(630,1581135),(633,391856601981771802),(635,9298239996920775581789),(636,1058466322848047218),(638,121510666362994),(639,1292646902038978582),(642,203965514342431),(645,1058458625931321514),(648,562999985562935327),(649,9335169526510470668403),(651,12952887326),(652,1135039063399170220),(659,1819515829223014446),(663,594258977182804472331392925718),(665,34759827362673827502284825),(669,71032472508556705922474015),(670,74961001739456566415056922),(676,8670987648569691291822),(677,134705409581170),(678,11807033228537447759978),(679,614090802119094935114110722074),(680,36574249060222102396944409),(681,134155586650226),(682,134154512908402),(683,9187577556224219463794),(684,124258908258418),(688,238052656554043),(690,103371201177208933120139334),(691,14905527722240192970804),(692,1032479775902164654429017956383),(693,139104933027954),(694,136905641074802),(695,136905640812658),(696,139104664330354),(697,139104664068210),(698,36574249087246450819522586),(702,1139543210299138205),(703,1085466478256726191),(704,9150688572223633391731),(706,9150449853955188408377),(707,11807033213144284971086),(710,19109802617489906722472713629464903711),(713,614074480144493365903556558903),(714,28723126328),(715,711654509138894875),(716,9298167939323516395550),(723,596758130190459652250454941754),(724,139103321694361),(725,1139547610493157490),(726,8043645209524696244251),(727,131953609793590),(732,8707921672962383143112),(733,1058465773629071495),(734,121510464970952),(735,8670938104572991955058),(736,14315123789751604543522),(737,8671014649824275660914),(738,106113476214814),(739,128653061382168),(741,3449143),(742,1080977173152276544),(743,8117553798961654112403),(744,3547451),(745,1085496717980950733),(749,3449113),(750,3514649),(751,1693419987324641335),(752,35738087579677),(753,113812742463655),(754,1139544860908757149),(757,209465354231867),(758,3547423),(759,14499591230488700059682),(760,8670987648570161209459),(762,8855419042361449373723),(763,1765472633694568494),(764,98967590625448),(765,129206173704365),(767,1085496717511073962),(768,173179188764703),(769,1139539913106628796),(770,3383599),(772,128656686399546),(776,15705161775),(777,20871389240),(779,932353986195079302),(781,3547447),(783,3416379),(784,1139543212647964786),(785,139104396075177),(787,1693419988129865753),(788,711649014735487006),(793,3547457),(794,13893189767),(795,1445787987375759416),(796,3187043),(798,3187015),(801,3219811),(803,123709488111773),(805,136905372819681),(806,3187027),(807,9150404801458388541468),(808,126035128903319903525101618),(809,1544798451580813362),(811,3514711),(814,3394610782210705539094),(816,16712081644),(818,139104396075209),(819,1425515),(823,3514721),(824,1080944184179867760),(826,810742502202245148),(827,1116972981198831736),(830,614088989948012807706387939480),(834,136905372819609),(835,9298276025712023183453),(836,15168348274),(837,10551947470167238500377),(839,123159665287320),(840,777500097263769101223275757627),(841,106108710928407),(842,3416435),(847,26296534919090934823247901),(848,29058670652),(851,8338910223695174844530),(852,72844901912760708811284618),(855,12618090910408098897945),(856,9335137998007966375992),(858,986399382491603098),(860,1139547611097047154),(862,131957100331066),(863,124825907931285499985453078),(866,139104932995277),(867,1116992773347090489),(870,132506923524210),(872,175926222970921),(876,129205905178738),(879,12281446446),(883,118211392954527),(884,9298276029017134923869),(891,124259244040231),(894,136355146301553),(897,11807051246232075632705),(901,37782326473739374294351901),(902,9298276030116244635762),(912,8634058124475004362845),(915,8634004066987234681004),(918,124258706972807),(919,414381199000330266),(921,819735405792378934),(923,837768498281513018),(925,864771402066083904),(927,8080601732130087682126),(928,4611951758295274070038),(929,9187564044873366945966),(931,981883686357368922),(932,1008886590141939808),(940,1441187618846343197),(943,131953946181686),(944,1085481321932071047),(945,12281847872),(947,5111677307638172462085565896876110),(948,34759827362673827502284822),(949,1441218405574606903),(950,1085492316511461519),(951,517963990765395990),(952,1139543212648308957),(953,517963990765395993),(955,129203757269063),(956,1139543211507310793),(962,37783174906860530037088278),(966,1013430327111704779),(969,1139547608681250930),(975,3209985700644520189978),(978,129207717519567),(986,4243161012350123982873),(993,1121517817948725405),(996,1085496717511147634),(1004,136905372819661),(1008,9298086840439994327101),(1011,1017933926738837618),(1014,1121528810648805490),(1016,1540278906014588953),(1017,1058470171138973835),(1020,8855256894083166822423),(1022,131957100052504),(1028,1139539363686490319),(1032,123709890977992),(1035,4243016880121228550166),(1039,8855301932278463569979),(1042,128655813328926),(1046,8043744285425212391538),(1048,1013393482733314071),(1054,1017909183901720714),(1057,3383583),(1058,113260167569436),(1059,2398346975798534291481),(1061,11437373169657520209951),(1062,19260776508),(1063,1288079525166702614),(1064,783720354011013254),(1065,29058670648),(1066,19260776504),(1067,3449209),(1068,3088705),(1069,4464634540573453680695),(1070,8892393559568301957176),(1071,8264979067335235330075),(1072,129208187142258),(1073,616562451916671906465533198450),(1074,139103321710745),(1075,544999333096554552),(1076,2892063),(1077,3088695),(1078,3383611),(1079,131951999328286),(1080,28186255416),(1082,1139543211977072800),(1083,436899747497394250),(1084,1058466322847604819),(1085,13893189703),(1086,14430101706),(1088,1067473522573025395),(1090,9335110971468507898056),(1092,29058392090),(1093,136354475212913),(1094,932353985725218954),(1096,10551947485560669921311),(1097,136355147006072),(1098,6862873374452841963543),(1100,131953878376506),(1101,131956429242426),(1102,5030619471559233034823523358998559),(1103,157236270161951),(1104,842271545871089778),(1106,11437526296992653131814),(1107,1441220604597854264),(1110,129207784546474),(1111,139104596893867),(1113,37783175050993310903001119),(1114,4611978784842518511658),(1115,8154325639884241059904),(1116,139104396075240),(1117,123709823656089),(1118,127558516924591),(1119,1139547609016713330),(1121,35738154688534),(1122,12952387614),(1123,1139539913039519931),(1125,1121520564580032626),(1127,9150639005135377096734),(1128,1135044011470176477),(1129,9187563984943204278332),(1130,3383643),(1131,8671014667418609451122),(1132,37783396492986988307603485),(1133,2580767),(1134,37783211917454912755327005),(1136,13873000950870357991480),(1137,614091105937131996633853861981),(1138,98967590600871),(1140,1139531116141191322),(1141,139103322202272),(1142,3383607),(1143,138554640253129),(1144,2629943),(1145,113260301795358),(1146,9335038907277064642675),(1147,2066283055127776673814),(1148,1139531664017686696),(1149,3449175),(1150,3210102802481504575514),(1151,157236269932573),(1152,3383639),(1154,436899747228737567),(1155,131957100593242),(1156,16174669993),(1157,136905372704968),(1158,128655813328954),(1159,3416445),(1160,9150593972441799458873),(1161,131955221053470),(1162,197919139815464),(1163,113262583488576),(1164,131955221332032),(1165,53332488495164),(1166,128655745876015),(1167,100067437764751),(1168,1058466322847522843),(1169,16108044494),(1170,1139547610090455154),(1171,119861130453138),(1172,129758144053362),(1173,74959267578856266007511130),(1174,3416411),(1175,132506990272683),(1176,123709756276889),(1177,2066283061724846440470),(1179,14430101646),(1180,70730462468694406227099762),(1181,950307354829053983),(1183,544983388029968409),(1184,132504440135849),(1185,136354475983053),(1186,106115086336030),(1187,47833453682710),(1188,36574286205931623916429337),(1189,932353986195079307),(1190,131957100101662),(1191,128656686170142),(1192,1134992872366907451),(1193,1540340479806816278),(1194,129207314800844),(1195,9298212941231439749181),(1196,113262583087151),(1197,113262583988288),(1198,35737886253078),(1199,563016481592844344),(1201,8670987641972487217325),(1202,16174620839),(1203,9335169526511544524915),(1204,554652149554246349471216975898),(1205,16108044462),(1206,7600923335263932358715),(1207,128657893621807),(1208,128657894260832),(1209,1135030266030686301),(1210,1139539913106604205),(1211,13892698247),(1212,1116976274834137143),(1213,284755830743754298146871984154),(1214,3383667),(1215,1445719259778662450),(1216,136905372475567),(1218,864792845160399020),(1219,4612208495362153349176),(1220,4612208486566060326968),(1221,1058470170803470504),(1222,104576695600647841765384221),(1223,131956429013022),(1224,113811198763143),(1225,436899193714614294),(1226,136902486646953),(1227,132505379897520),(1228,1116998272919207993),(1229,1053962173465329735),(1230,1693419988063002680),(1231,9298275992726473170974),(1232,7637861869308599156870),(1233,95668115750942),(1234,27649384508),(1235,9150639008432972570679),(1236,13651153631026661179442),(1237,8338820100567148716054),(1238,175930249584699),(1240,1139531116543623282),(1241,2398342472749400956954),(1244,711652309847171095),(1246,37783396492986988307562525),(1247,129207784136843),(1248,1080987069697179706),(1249,129207784038539),(1250,175929981149239),(1251,124259243778183),(1253,111834973429807369564209202),(1254,96723216019005593306497079),(1255,1139544862318485724),(1256,7084369466306188484638),(1258,16107962574),(1259,2398346976349900914710),(1260,2066283061724846440473),(1261,4464359791307088150553),(1262,139100838338653),(1263,292766965087682586),(1264,139104060407989),(1265,11585073225236054728730),(1266,1103499570611110003),(1267,16175169737),(1268,37783396492986990186659862),(1269,9335174029561348718773),(1270,9298276019114752237646),(1271,16711753894),(1272,1058466323049865370),(1273,124255954870343),(1274,128656686120984),(1276,131954280882240),(1277,986406529451376754),(1278,116004315455510),(1279,1058469622188712090),(1281,1139547610090717298),(1282,4464548965583463874615),(1283,1581163),(1284,8043645190834743615543),(1285,113813010899103),(1286,1085496717980688557),(1288,8043748803866770071667),(1291,136905372655823),(1294,1302635),(1295,139104059367485),(1296,391848905736118303),(1297,990912328907702387),(1298,1139539912234213546),(1304,1017933926604423282),(1305,129207314800838),(1306,1139544861244612796),(1307,124259244040358),(1309,19261038684),(1313,215509514117126),(1315,134156190892146),(1318,8634067138824709456076),(1320,252231819058208790),(1321,1499243),(1322,544999330948808760),(1323,118211392790675),(1324,1139543212648046761),(1325,16712081584),(1326,3394610777814538117142),(1328,175929981149209),(1329,1288061931101593622),(1330,8458391237142673787398800298926106),(1331,118211594543254),(1332,12765709902292852490266),(1333,1017931727178678430),(1334,436899747497394202),(1335,963870379506655255),(1336,1139539913509396685),(1337,1139539913509298381),(1339,9187563984943204278331),(1340,7859141725703172726934),(1341,47834258989078),(1342,252231819058208793),(1343,132506319249577),(1344,1139541010738053167),(1345,563013731606028348),(1346,563013732344275035),(1347,990912325082046578),(1350,1540340481685938263),(1353,9298240006267967611082),(1354,9298280541963685626060),(1355,127557241856135),(1356,86446830142529673938944026),(1357,1139547610761887858),(1358,9335169523761758765171),(1359,563003284097794077),(1361,98416425255046),(1362,9335151511563212128460),(1365,129758144356491),(1366,131956429209654),(1367,1288077325875011610),(1368,124258706907271),(1370,4280162592937189040150),(1371,66528037314616),(1373,1121511768218574962),(1374,75263897376242569917702327),(1375,136904365760681),(1376,1121520564311597170),(1377,139104932995307),(1378,12765561280205473407007),(1379,1058466873409683661),(1380,129207314800782),(1381,1085497268340605103),(1383,131953609941046),(1384,76170370343981557553160223),(1385,1044959370579132584),(1386,128656686366774),(1387,7932964726946336424000),(1388,3514715),(1389,113260167438364),(1391,981902925864427635),(1393,8338874179505261527154),(1395,113262180384815),(1397,96723363592976877230686238),(1400,563003285842698299),(1401,131955221250102),(1402,94905288935630121780789279),(1403,131956429406304),(1404,1139544862318362829),(1405,37783396492987538466070557),(1406,11584848044704326213661),(1408,1950089428668399638),(1410,124259109585010),(1411,391843957598208031),(1413,1053962174002225356),(1414,1053962173465329862),(1417,139104597278893),(1419,1135039612953886924),(1421,1017931727178743982),(1423,118211392749651),(1424,1017922379652120710),(1425,3911155618682440335366),(1426,226507516026905),(1429,16107814959),(1430,4612095881731566403615),(1431,10552519497145680912406),(1432,123709756547229),(1433,1139531116342124698),(1434,1085497260689072184),(1436,8892253993060165754936),(1437,113262181335098),(1438,7047012391),(1439,131956428505135),(1441,9335137989767267352750),(1442,157788039290905),(1443,1135039612953886923),(1444,113813010899079),(1447,130306021105806),(1448,8117553798412569755763),(1449,12655605966224876904504),(1450,1540278906819895321),(1451,1085496717980852429),(1453,71032730754029767500349595),(1454,129206173646962),(1455,8670983144970533838963),(1457,120960977616923),(1458,1288114711418036255),(1460,1139543212648267957),(1462,1117024664151195814),(1463,819708464670105631),(1464,136904365957321),(1467,1558357077675171922),(1468,13892837511),(1469,1139547061006073971),(1470,8670987639222433071242),(1471,132506319397062),(1472,132506319511753),(1473,86742604520875811462660118),(1474,13652184952592550150194),(1478,9335169526508390031475),(1482,127556637876393),(1483,14020088505352482938909),(1485,1139534962686836850),(1486,563009333223759931),(1488,129206509101195),(1489,11879669806),(1490,1121520566325100658),(1491,4612231017210728644668),(1494,71335294236808805858263178),(1495,1058466873409265803),(1496,1819479540909793286),(1497,1058470172011749515),(1498,15168250022),(1499,136905372410025),(1500,157236001693727),(1501,25233924197),(1502,436899745752375325),(1503,193522435891229),(1504,1396214294534086678),(1505,35738154688538),(1507,1121511768487010418),(1508,127558517178574),(1511,8707921672960638042284),(1513,623994324019996184319509495980),(1514,1139547610493149365),(1515,1139544860908806325),(1516,1139543211641249949),(1517,1139539913106366621),(1518,864788446912536744),(1519,157784281145373),(1520,23624130657),(1521,1049459124130234482),(1522,563003285909807163),(1524,23689961528),(1526,130306826453197),(1528,9335174030106943537182),(1529,1139534963089514610),(1530,1121525511576952946),(1531,129206509478086),(1532,129207046365389),(1533,8043744286519219970071),(1534,131956630470770),(1536,138554170261628),(1537,14020088512500852293692),(1538,127558517186767),(1539,8265006138415520120928),(1540,544759813427198308464242081834),(1541,626472622171535567917967384691),(1543,120410953343181),(1546,8043600154838469697559),(1547,132506990272655),(1548,8265123232005697019962),(1550,9150422813657874776121),(1552,11437499272096421175334),(1553,1540410298795180110),(1554,1117024664151580879),(1555,76167713706561583562072155),(1556,129207784562827),(1557,9335169526511544565974),(1558,13893189833),(1559,129207314866383),(1560,626472622171607639805522198643),(1561,74962293205176722878677106),(1563,932341339932188702),(1564,819750800968704143),(1565,8634067138824910782578),(1567,127557778923686),(1575,8080637785666051260531),(1576,4243043903918284660762),(1577,562985691509047338),(1578,990912328974811250),(1579,136905372745894),(1580,8043708259925788049435),(1582,13893181606),(1583,9335169526510873321587),(1584,554663031953063580395096195127),(1585,1080987069697228864),(1587,131955221282874),(1588,16174678185),(1589,1540278906819895327),(1590,7600896314770914394139),(1591,8855274911783164182555),(1593,123158188138560),(1594,131956429291584),(1595,927828392241012766),(1596,136904365695145),(1597,127557778587783),(1598,132504104607790),(1599,113262180704314),(1600,810742502202261534),(1601,864790096045736000),(1602,123159128309824),(1604,129208186880114),(1607,123159128260666),(1609,138553499172988),(1610,1139531664151781490),(1611,1139539913509134509),(1612,1139539913509036205),(1613,123157785206842),(1614,9150512902143969075257),(1615,9187537018878160076914),(1616,8264979100320718872634),(1617,9298086840441269624910),(1618,927825093706129432),(1619,129203019341938),(1621,131955221004312),(1622,9298240006267967209642),(1623,131956026753114),(1624,794828234982557883416661385238),(1625,1085496717980590253),(1626,1058466873409249419),(1627,1139547610761887925),(1628,8301904116411758010391),(1629,123159128031262),(1630,76473561092630749182853276),(1632,614082944617821348573764763698),(1633,1139544862318485692),(1634,1116991675178483832),(1635,131951998918686),(1636,9150449851754554531870),(1638,111829881506892948957519927),(1639,1135039612953886861),(1640,129207314800775),(1642,139104396075184),(1644,9150666030035837517881),(1645,124806650757288),(1648,9150566931049000927325),(1649,136354475909272),(1652,21476384833),(1653,86869069873182),(1654,9298212975316300472413),(1655,11437499272096421175318),(1657,9335110967620351402099),(1658,1053941280395296874),(1659,139104395698349),(1660,927840490828922958),(1663,1878069771875745852),(1665,7896044219949998620695),(1666,139104395944109),(1667,128655746777152),(1669,11437373169657520111647),(1671,206723823378488),(1675,710595718614070529746301829142),(1679,9298140911124588765262),(1680,1117027412125221016),(1681,792356586808465621361402019936),(1682,1445687918059560982),(1683,132506252083360),(1684,10552591572333919191146),(1686,238050374803487),(1687,123617129618052973334986786),(1691,1139535513248047272),(1692,614080526249628212967766605884),(1697,10552672637127211860092),(1698,138554572243023),(1699,1950127362490720312),(1700,138554572914812),(1701,136905574195384),(1704,963857191877664907),(1705,157233854013447),(1708,4243161012352003072022),(1710,7489792475123534782486),(1711,9298140900131283918875),(1713,1022435325195247754),(1714,287236849089221411937397956634),(1715,8154023894309080105016),(1717,16174817449),(1718,8892384605702006104240),(1720,124257096310953),(1722,11585046203638290464813),(1723,284753715308100463677694885914),(1724,9298140883638609731611),(1725,8043618171438351753274),(1730,9298240006262598221958),(1732,132506251927705),(1734,128657894522976),(1735,391848905467682847),(1736,1302574),(1739,1499182),(1741,1085497266461556937),(1742,9298023790046486437952),(1745,124258102993071),(1746,188030649032726),(1749,72846488553441174274629770),(1752,72846414725941280829464758),(1754,118211594543127),(1756,13909362977973501091862),(1757,9335137981515291959352),(1759,1022430925538082954),(1760,9150666038280631500938),(1761,37783396492987538466111544),(1765,1121528813534757070),(1768,11806479223652350386231),(1769,8633760840166997958711),(1773,35737819144217),(1774,6862873378301334183967),(1775,3394610782212584628246),(1776,34759827313132582266462237),(1777,15705161902),(1778,15705161921),(1780,128656686448704),(1781,128657491869786),(1782,1581102),(1784,34759827313132582266462234),(1785,113260368609334),(1786,1932107468168159302),(1788,777474102996887604790609461278),(1789,1139543211641512124),(1791,4243142982560129671199),(1793,34759975013187610843996191),(1794,7084369463005371957271),(1795,1558366973212639306),(1797,11437499272096353927190),(1799,409872651033993247),(1800,12765664863547799822362),(1802,9150512907648506642489),(1807,1499249)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574519 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fd404e89fd088d 0x1c8c178878f089a 0x506083802105ea 0x484104863d066d) (w 0x4417980450a4a 0x32c07680eb001e 0x118422e86ff0282 0x843fa881d08ca)) (q (w 0xbd439182f10f1e 0x35ac09f4021820e 0x113404480ed92d6 0x45c1798021106a) (w 0x2265e085548043 0xbc4179874312d5 0x374102806c820f 0x16e046805b14fa))) (q (q (w 0x20743a682f50e46 0x20cc178878f04d6 0x45e01086db020e 0xf6c1bc859f00e1) (w 0x215c3348627092e 0x4342f48843023e 0x9ac49988f70246 0x4c02c410d811a)) (q (w 0x172c334824b092e 0x9ac2f488430bb6 0x1d3408680d90066 0x20cc1798045103a) (w 0x1c8c0468117020e 0x8436d82f10f1e 0x2092009c2f5121a 0x1b6c178878f011a)))) (q (q (q (w 0x1a0448a40598042 0x11940768834821b 0x3b600982f3089a 0x130c3fa83350fe1) (w 0x16440bb84c7187e 0x186c48088570496 0x184433986690cda 0xbcc02280ed092e)) (q (w 0x41c419805904d6 0xbc43c780210db6 0x92c37b87f481db 0x19cc334861b0d7e) (w 0x11424b88670c22 0x20cc02c826b05e6 0x1e3c01086db020e 0x45e076849f05e2))) (q (q (w 0x314080810313c5 0x186430a85dd0c3e 0x3b408b890d19de 0x20cc135801300b2) (w 0x1e3c01086db020e 0xae43b5401385e2 0x18ac2a640218b6a 0x90467788ed00b3)) (q (w 0x112062c0130b12 0x3b60c681f5122a 0x1e9c61081910991 0x14e40768cf517ae) (w 0x20d40d3802d0d02 0x156c2ae84c706f2 0x215c2c78591133a 0x2074315862f11da))))) (q (q (q (q (w 0x1efc55b882f089a 0x9042a640ed8026 0x3b600980ed0b12 0x374054839311f9) (w 0x40640587e90762 0x19e2081c9950089 0xde40384107834e 0x47e058880a822f)) (q (w 0x5063dc889d0e25 0x54e67788ed1649 0x230a04ac09506e9 0x215c2c84191811e) (w 0x75625080548327 0x7d62268c950e41 0x17a403688571775 0x1dda173c84f01ba))) (q (q (w 0x64c2f4433782ee 0x114c1384193898e 0x23ec1f983f6869f 0x17a41c4c8570b96) (w 0xeec5d243939772 0x1e8411687ae87e7 0xec42298dde88a3 0x114568895a88bb)) (q (w 0x1e8413188168993 0x23c3b987b70f0e 0x18432682088a2b 0x82622887a280c3) (w 0x1e82296c9810089 0x150c2a082050762 0x160e42f87fe8a9b 0x33022e4c38910e1)))) (q (q (q (w 0x814014809d0976 0xe4e04e83928bab 0x47e47d8389023d 0x2ee20dec8fb037a) (w 0xb3432e45d78bd2 0x202c24687b6859b 0xa5c04e8d59037a 0x16444358c20852f)) (q (w 0x274705448d898e 0x176e03786708bb3 0xd3c54182c10e71 0x2adc39245dd8aba) (w 0x17ce38987291992 0x1eba303c09d1ab1 0x182e40687971122 0x1eb2129c2531485))) (q (q (w 0x202080c09d0202 0x328432e460d8aea 0x99434f460f819e 0x18763c386f91016) (w 0x22421c3c3870e01 0x179a312c4531476 0x3222b4c2c10ad2 0x6c03140c984ca)) (q (w 0x23b41fc8c6b0496 0x18ac185846101b2 0xb046e88a05060e 0xf5408b430b84ca) (w 0x20ec28d8834822f 0x118628d881287ab 0x9946c7463b902a 0x18fe47783328c7b)))))) (q (q (q (q (q (w 0x12ec3ef873d0615 0x224c56a8609013a 0x202320c8f31bd2 0xeac2ac464d813a) (w 0x196e19a89aa8cab 0x7f2340cbbb104d 0x3354661858102d6 0x16066748501171a)) (q (w 0x1a0e5ec89e119b5 0x1e5442082c113c5 0xd54418468d8f8a 0xbf45a180c28d2f) (w 0x1a8e208814c8d3b 0xe3a352c8911062 0x14946cb46ab8dd2 0x3634676838e8d67))) (q (q (w 0x169c33784968d6f 0xecc4e287370c62 0x1e9c2928045005a 0x114c43345a78a42) (w 0x169c3d786bb8aba 0x1e643d6877d0b0a 0x238c66245a78f46 0x1e541c783b3005a)) (q (w 0x1141c688191126 0xb437646bf8a4a 0x11545b486830cea 0x19d6280838f089a) (w 0x53437d84150af9 0x17c15f86d519b6 0x1e242ba8551005a 0xe3402a83b30cea)))) (q (q (q (w 0x17e06e8525008a 0x2b541c7826501d9 0x14841c6805f1b1a 0x11344f0405f81ba) (w 0xe3c28083b31906 0x17c3bf8de9005a 0x1494022838d0d7e 0x17e35985a701ba)) (q (w 0x99449980930b29 0xe3c2298797040a 0xb042ba409381ba 0x24c40d87890b2b) (w 0x114c1c7409381ba 0x1a0e3dc87c70ceb 0x37402f86ab0126 0x2da202fc6b30b4e))) (q (q (w 0xecc0168cdb0ee2 0xd5407f409380aa 0x1bbc6bd8afa81ff 0x161404987af01fe) (w 0x1e643d687a70efa 0x14940228521071a 0x1e5207fc6b300be 0x2022d3c8930126)) (q (w 0xd5436d46bf8126 0x2b544d3855102be 0x14841c685a70d7e 0x1a320afc525008a) (w 0x2022d3c0dd0c02 0x2cb43cb460184ca 0x1a3606e80bf0aea 0x20410286971265))))) (q (q (q (q (w 0x169c06e86010d1a 0x1b2c1aa86f08d1b 0x1f1c2a888d90d2f 0x57c2d3868d0efe) (w 0x17c35980ff01ba 0x33d43938c6880bf 0x36341c781f501ff 0x11429081d505f2)) (q (w 0x3741c6852500be 0x19d43cb415f9936 0x1b440d41f58f12 0xfc0a6406d9056) (w 0x1b217cc08b013a 0x99406e82f9033e 0x14841c686b680db 0xe3c0368682871f))) (q (q (w 0x3740af86ab03ea 0x149402f8d971936 0x18ac42186a480db 0x37415f8759060e) (w 0x120c64a80fe82bf 0x1824016815f0dfe 0x3fc5968c0081ff 0x37a43048ad5134e)) (q (w 0xe346cb806d0006 0x17c29280450a42 0x1be4197857c80bf 0x308457e8bfb02ee) (w 0x18ac476886d19de 0xb41d989c519b6 0x1e1c132820500aa 0x3fe20e880c80db)))) (q (q (q (w 0xbf43c3826500da 0x8a2036c80b0f42 0xfc0e281770b7e 0xc2c476814d0496) (w 0x1dac13282f90c56 0x203417e82c10f0e 0x1b400181d50ffe 0x1e843db8deb1016)) (q (w 0x11402f87451002 0x16f202fc38d0a4a 0x1faa036c1c90cca 0x1e743f487831ba2) (w 0xbf41c5415f8f66 0x7263088d96838b 0x1a8434d41f5838a 0x156c15c85410497))) (q (q (w 0x9c422689cf0b6e 0x140439a87990f46 0xc2e0a683b1093a 0x227c3978a1f1099) (w 0xe3e280832f81ba 0x15f60fa806d1855 0x185a2deca530f4d 0xd046d18341023a)) (q (w 0x2a341cb45bf8e5a 0x383c2f4835111f6 0x53430bc3b1113e 0x127c2de85bf0ccb) (w 0x34a22bec1f50afa 0x1b6c1aa85bf8672 0x1e9c0a680dd0f6a 0x127c17e866714d6))))))) (q (q (q (q (q (q (w 0x4740fa857d038a 0x16dc4f3840083eb 0x316429e457d8a02 0x18ba29ec05f023a) (w 0x1df44e2809d023e 0x47e0a687990f5a 0x1b41c782970efd 0x317c16f438f8762)) (q (w 0x5341c7811e8d07 0x47e0fa853d00da 0x53404e85c90f59 0x1e643be85851b62) (w 0x47c24f81f50a7a 0x172624f8db0871f 0x14f408f838f0cca 0x15d43c1411f83ea))) (q (q (w 0x1fac26482c105fa 0x1ecc3ce8c590fd2 0xdc425441f5823a 0xb2c60e82730156) (w 0x114c54181c310ce 0x14a43d287a3150a 0x70e26e87ad0e6a 0x53439a834f0f45)) (q (w 0x307468189e88597 0x237437782cb06aa 0x4740e1814d0762 0x16f40e1c7ad0aba) (w 0x47c0fa87990f5e 0x144442042cb80be 0x2d146a1438f8f8a 0x14445fb80ab0dc6)))) (q (q (q (w 0x1f1a29ec341023a 0x1e9429e87b90532 0x144441a42998cca 0x1a36529853d8f7e) (w 0x7d4165838f0532 0x82214cc05f023e 0x237436486ef06aa 0x5341d88949013a)) (q (w 0x70c2ae849f1b62 0x1e643d6877d0f5e 0xa6402f811f03ea 0xb2e0bf86e28387) (w 0xb2c2ca817f0d95 0xe3e1a080810aa2 0xf7e13283df1149 0x15742c58d2d0d59))) (q (q (w 0x5dc26383df0f8e 0x127c1028a37180a 0x169c332838f0102 0x7d414c81c301ba) (w 0x336a08fc05f023e 0x11f20e1cbd9192a 0x1bd44d9875909ce 0x33e20fac7e30e42)) (q (w 0xa6664a872718d2 0x1f8c33387dd03ea 0x7d6172802d03aa 0x1fa40fa8dbb0185) (w 0x53442a889083eb 0x365c3c18e1503ea 0x1e7462c81d50c22 0x47c02f811d0f66))))) (q (q (q (q (w 0xb962678b9483eb 0xe3e5ec8c950e6d 0x29b44c983ab1b69 0xe3c0678c190dde) (w 0xd0434e87a305ca 0x14344f043df89fa 0xb46d88cdb001a 0xf7c181877d1282)) (q (w 0xd0427e81df0ef2 0xf7e0fa811f023a 0x11429186210f4d 0x1de4200447d85fa) (w 0x139c484838e89cf 0x5246fd8110871f 0xc43a82b91012 0xe3c0678c61060e))) (q (q (w 0xc0c3be8585013a 0x1e641ef814d08fa 0xe3e0fa811f023a 0x2c321efc157146d) (w 0xce444f4197832e 0xce60cb833b0802 0x11f617e8b431619 0xbf402285230b7d)) (q (w 0x16fe08f811d0c42 0xae44ef81a90685 0x16fc5a18043036a 0x37419c847d0676) (w 0x4741c782fd008a 0x341c08f81f50c42 0x6a608f82fd0c42 0x77c1ce81e71ad9)))) (q (q (q (w 0x8445cd41b58682 0x1fcc558882d1866 0x6d425083b31966 0x846090878e83cf) (w 0x2c341ce850d182d 0x37409080808673 0xcd40da814d071e 0x6a418181e70672)) (q (w 0x6a608f81f5023a 0x1e743d985110fd5 0x1e8a0f3c1a900be 0x77c2de41f586ea) (w 0x1b2a19cc11f03ce 0x1a3419c438f811e 0x47c0d481e703be 0x30c59c83968673))) (q (q (w 0x1ebc2c281730f46 0x2b120b9c7990f5a 0x24b40528283184e 0x227c1d585e714ce) (w 0xd6c1a8804f1c1e 0x2c2c43e839d19c6 0x11f60ef835b8682 0x11f420889990395)) (q (w 0x64c345447d81ba 0xe5c0958999168e 0x1f141ad84950822 0x77c0b9847d0efe) (w 0x79c0d4811f0682 0x73c4d541738672 0x53400184a103ea 0x2fa40fa41938f5a)))))) (q (q (q (q (q (w 0xe5c59c8b0c839f 0x33c05f830683eb 0x2c9448087f086b7 0xcd41ad83550d92) (w 0x2740c981cf03ea 0x1eb43d7877d0b0a 0x79c0d4811f0f32 0x1b620c9c339029a)) (q (w 0x15fc63441cf8bc6 0xefc582831f105a 0x32cc0e7833b0086 0x2ac43f98c3316ae) (w 0x3243cb41cf8942 0x2442064c82b1036 0x1ba40648b2d14d2 0x227c2f3892d158a))) (q (q (w 0x11f606e839706a2 0x2242064c0c91081 0x3743ca86e9046a 0xdd4167866a8aff) (w 0x16fe06e878908a6 0x16fc132809d033d 0x84406482c10afe 0x32606e847d066a)) (q (w 0x1dfc3e386250f71 0xd5437140c98192 0x274592835b0423 0x182c3cb884304ca) (w 0xd54670447d9082 0x269c13286c7059e 0x224404e85e7033e 0x37423e82c10102)))) (q (q (q (w 0x1fc4196899a859f 0x1bc41aa86cb085a 0x24b448788fb09c6 0x22442f385e90c3e) (w 0xb3c3bf87c70f7e 0x5340d480c911de 0x5cc0e781930672 0x474181811f03ce)) (q (w 0x199c40240c98672 0x32417e838b023f 0x188417e811e82e7 0x162a0b9c0c902e6) (w 0x14c426389ad10b2 0x17ac2d141938aba 0x1574160819309f6 0x20343d0880b0327))) (q (q (w 0xbf40ef811e8353 0x17c3ed81730352 0xa5a08fc0c90f6e 0x1e8402f87db00da) (w 0x5ce064811f0f0e 0x28dc60281770919 0x534309884a8353 0x1f6c0b9849f0352)) (q (w 0x1edc405826500be 0x1e8408f8787040a 0x9943d080ff0192 0x1edc405811f0f0e) (w 0x24243a340ff8192 0x53430e84e7192a 0x4740168303036a 0x1edc3d0805f0fb6))))) (q (q (q (q (w 0x3fc064811f0f0e 0xe040f2853482e7 0x30fc585887d073a 0x164440284c70cce) (w 0x5320dac34103be 0x215c0da81cf85c2 0x20341608dd10c5e 0x1e1c13280ff02e6)) (q (w 0x1e843db880b023e 0x17e02f80c90fb6 0x2752064c44d0209 0x147441c40ff80be) (w 0x5ce02f8360823f 0x1b7440f85a91075 0x1e4405985750b2a 0x3fc0b98c6701ba))) (q (q (w 0x17c08f851d00be 0x1e7c35186ce8167 0x1e0c70a82050aa2 0x319c06e80b30fd2) (w 0x32bc07f805f02e6 0x387c3d440b380be 0x387c41c417380be 0x2ac4288a24836b)) (q (w 0x1b7433289370b76 0xbf44b5823904ea 0x144441d80dd023a 0x2cc02f81b51c3e) (w 0x387c403417382e6 0x153a0b9c05f02e6 0x6d60b9805f0bea 0x7963d68585156d)))) (q (q (q (w 0x79e10285050539 0xaec0f382610395 0x79e06e8c51057a 0x72c11cc3a91221) (w 0x5cc0da81e501ba 0x201c123878684eb 0x17c13a82979016 0x146c0f3427582e6)) (q (w 0x1e543d68757104e 0xce64188932859f 0x1eb42d3859d059d 0xfec00d8252859f) (w 0x27468580db01ae 0x1e940a683b1155e 0x18ac42188ed1202 0x1cd41c6830f0d7a))) (q (q (w 0x9d402f877d0b0a 0xb3a06bc0b302e6 0x81419c40db8c02 0x202129c0810822) (w 0x36c129814d1be2 0x5cc0da80d701ba 0x2fec67740d784ea 0x241c31587a511da)) (q (w 0x1e1c1328787061e 0x9d406b87a11016 0x2ce02f80b302e6 0x1efc303818b0299) (w 0x1dfc2a886cb0a36 0x1e642d687b70ec6 0x181c0a640d7922e 0x35c3e040db8f4a)))))))) (q (q (q (q (q (q (q (w 0x2ce02f80b30f8a 0x2cc02f80bb01fd 0x3fe529882e81af 0x12843968c290ce1) (w 0x387c2fa80ff002a 0x3fe06b80b300be 0x3fc02f81e50f51 0x336417c82e682e7)) (q (w 0x17c41c88150f22 0x5cc059800301fe 0x5cc001888a82e7 0xc11c418b8166) (w 0x2adc059817301fe 0x1af20b9c1730316 0xc020c5c17300be 0xb9c1ce808b009e))) (q (q (w 0x1e4440a88390682 0x5320dac305008a 0x205466c81b5034a 0x3fc06b80b300be) (w 0x3f20d2c18b01ba 0x1bf455b81b584ca 0x5cc07f805f034a 0x796027831a834b)) (q (w 0xd542da82891a41 0x23dc41d81770906 0x27415c881f0582 0x79449b814d0142) (w 0x1e4466c8305008a 0x35c059805f002a 0x6940c580dd01fe 0x3740da81ca81af)))) (q (q (q (w 0x5cc0c580d70dfa 0x3fc14b80ff00be 0xc63940d780be 0x35c02f87c10166) (w 0x2cc28d87be8167 0x17e02f80d70f82 0x76c33c80170061 0x15142a0829f02ea)) (q (w 0x113400bc4470756 0x18144be890f1806 0x18b406580d901aa 0x26b45e188c30c56) (w 0xe2c4f687eb0582 0x114292873d0fd2 0x323c02f84dd05fa 0x36406a80168167))) (q (q (w 0x137409288c30196 0x18ac4be86051086 0x243c2d2844d061a 0x5e160830d0c5a) (w 0xafc2db847915b5 0xc206bc5010572 0x149c3c180318132 0xe8c02e80d90e7a)) (q (w 0x18ac42188c3024a 0x14a426e80d7061a 0x301c23c8b6880bb 0xecc0f9805d09aa) (w 0x323c059811d03ae 0xe2c02f85010a6e 0xac06a803080bb 0x1e14160852710da))))) (q (q (q (q (w 0x1fac31582050b2a 0x1fa40af87831c2a 0x14a426e83a30e7a 0xc602e8c8f0166) (w 0x206440d89110839 0x3fe29287e881af 0x1cf44f680170fd5 0x17406b80310a4a)) (q (w 0x5e059805f191e 0x19e2018c3b31989 0xeac2a3817504f2 0x246c26e844d088e) (w 0x314431580cb12fa 0x1761608205135a 0x264253806704f9 0x262406c80d502a2))) (q (q (w 0x165445a878510b6 0x2702033c2c10aba 0x5c1b04099802e 0xd1c68784c28167) (w 0x215c0c3884b029a 0x18bc338804511da 0x11e465a8b2b0c56 0x1bc08e83ff061e)) (q (w 0x119c3c88cd901ab 0x2cc1d0811f00be 0x385455b40b3802e 0x1fa428f804505fa) (w 0x2ce00b80b30fca 0x20843c8805d1075 0x5c02f86b30742 0x33fa02ec0b30132)))) (q (q (q (w 0x57c69c862d0a56 0x147c160804505fa 0x1743f289ed0fd6 0x2bdc04c80170166) (w 0x1b3402f4017802e 0x32244df8be280bb 0x8c3f382551546 0x275204cc4a1007e)) (q (w 0x36aa00bc01700ba 0x17601a83630a02 0x2b24627800500a5 0xd8c08e8bc30196) (w 0xb0461782fd006a 0x2ce3d6805d1082 0x113419980bf174d 0xccc03e40d780fa))) (q (q (w 0x3ec2268bbc81b3 0x35c3d780d90e0e 0x30b401a811d00ba 0xf4437d415186c6) (w 0x206c06c87a30582 0x2cc616805d02a2 0x2ce00b805f06c6 0x176a0a8c51f0f51)) (q (w 0x11428f803519a2 0x17c00b80b305fa 0xdac06c87048167 0x30bc102814d013a) (w 0x30b405987ad0f2a 0x5ce00b805f06c6 0xe2407185e916c9 0x1df4617814d013a)))))) (q (q (q (q (q (w 0x30403e418b86c6 0x994065879e834b 0x2fc3cb86b5040a 0x28143cb41b58582) (w 0x1f20dac1b5174e 0x5340da81cb889a 0x2cc0c58c2f034a 0x5c02f8363185a)) (q (w 0x2743c2417382e6 0x6940a6881b0317 0x1e8c3c48911185e 0x5c1b18c2d02e6) (w 0x14ea059c0b300be 0x2741c441738756 0x2ac427c8158836b 0x2cc2508b5d0a92))) (q (q (w 0x17c00b8363006a 0x2ce2808aca802f 0x6ac37884150665 0x1dfc10280b30f8e) (w 0x140454e40b38f32 0x6842ff806a83b7 0x76c3e3855d1812 0x17c0598443076e)) (q (w 0x1e643bf82050f8a 0x38c06584f280d7 0x504035814d013a 0x256402286df0efe) (w 0x1ecc3dc805f023a 0xe440a6406b802e 0x1b7c3bf81410156 0x474035835d12b2)))) (q (q (q (w 0x1b3400b87b300be 0x5c3dc85cd00be 0x17406b87c680d7 0x1f141a68363185a) (w 0x5c02f806b0f72 0x32c43d812080bb 0x30bc0a6809d01c6 0x5c3dc805d0efe)) (q (w 0x17602f806b06c6 0xd8c02e801f0735 0x5e02f801700d6 0x1faa00fc2fd1675) (w 0x7c29289670326 0x17c17e804501fe 0x24bc2ff401f86c2 0x101c11380c30692))) (q (q (w 0x1264420405d8606 0x1ae237846d0e0a 0xc66828b690061 0x2ce37083550e09) (w 0xc4420821b0e82 0x274102804500d6 0x5343d6879501fe 0x53431e877c8063)) (q (w 0x47400f805d0062 0x1c1a035c05f002e 0x35e376864f0316 0x2fc06b80cd0c19) (w 0x76e4cc8dfe81ff 0x259c07f83550102 0x1740a6803100d6 0x7c08e805f002e))))) (q (q (q (q (w 0x1ae08f87e88063 0x2bca07fc03118cd 0x405f80cd0aea 0x602f846f08da) (w 0x87408fc7851a89 0x7ce00b808104ca 0x243c42d852b0b45 0x27b43f5862d0582)) (q (w 0x7cc3f2878302be 0x5c07f800109be 0x7c018806b00be 0x1df42c28d8e8003) (w 0x81428e80d481ff 0x53407f85af04ca 0x7c018806b0002 0x184c67740d580be))) (q (q (w 0x3543c18e15013a 0x7c000814d01fe 0x274132811e81ab 0x62c3f5411f8102) (w 0x35408f87831c2a 0x1ac000814d01fe 0x1f22000c01f0062 0x7e02f80010132)) (q (w 0x11a4549843d0235 0x5a45e740318942 0x1b645da8b6d004e 0x2df46c2835d0312) (w 0xbf4250848f0132 0x7c18e80311766 0x17c00b8099091e 0x8a200fc0010942)))) (q (q (q (w 0x128451883bb194e 0x128416d87c8804f 0x147463780a080d7 0x254a04cc11d017e) (w 0x61c31586d91202 0x2cac28e80450556 0xc404c8cb51b0a 0xc7408d83ab078e)) (q (w 0x534326802700d6 0x400f84a105b6 0xfea04cc01700be 0x23b44808d0b066e) (w 0x1e0c70a815f0c56 0xc7408d83ab0132 0xb6c0a6864d004e 0x17c00084a1003e))) (q (q (w 0x7e61688108003 0x404cc36300fa 0x2564000c05f002e 0x5c02e89f88143) (w 0x176000811d00be 0x1dfa06ac7410de1 0x3543e340ff83b6 0x1dfc102896706aa)) (q (w 0x27407f89f90f32 0x1b7c3bf805d029a 0x1e6400b805f0142 0x1b7a02ec0010f66) (w 0x28600087b30a4a 0x174050806b13f1 0x264000805f0f66 0x724000c05f002e))))))) (q (q (q (q (q (q (w 0x1762ea8ad4802f 0x9946e1406b823a 0x2fc56a88931802 0x18240358b810182) (w 0x17c2268001093e 0x1ae0008923002e 0x378a050c4970f45 0x35624f84cd117a)) (q (w 0x2e0406a805d0c11 0x248c000849f023a 0x402f806b0666 0x144c0f58a4c80bb) (w 0x1752035c49f1702 0x19c60040d5823a 0x81413280d500d6 0x363430481c915aa))) (q (q (w 0x402f89231126 0x46f4405d80ba 0x95c0ab405d80ba 0x19e3968035146e) (w 0x35604082650351 0x162a07fca531065 0x17bc2ad867f122a 0x47e15c82bd0b6a)) (q (w 0xf4c02184b116fd 0x10cc37f807101d6 0x3c1e881878b3a 0xde408f80350e5a) (w 0x19cc3568497089a 0x11a08fc513093e 0xafc5c686ff08f2 0x47c319830d0572)))) (q (q (q (w 0x127c396800f0a26 0x9e40864047806a 0x2e9c2b086ad0b16 0x11c41a82c10aba) (w 0x9bc17e80450cce 0x17840c3404784e6 0x214c339849706f2 0x199c00788350a26)) (q (w 0xd4023841d05fa 0x3fc24f85bd0e5a 0x436529881c808f 0x4340238a530e99) (w 0x43617e8970808f 0x2102023c42f008e 0x29425189990f0a 0xf741e18a570116))) (q (q (w 0x2e0451b89c702ae 0xb6208fc795006a 0xef402184b1099a 0x19da0c3c0eb1666) (w 0x127c28981871562 0x28843ca418b806a 0x62c0e4c8410582 0x53404e836b0e0a)) (q (w 0x1e543338205023e 0x11c24f87ad1066 0x47e02f800100ba 0xd0405588951355) (w 0x163c15c89dc8317 0x19b4356876b0142 0x5340da88530c5e 0x28624f85130316))))) (q (q (q (q (w 0x1eba0c5cc0f0315 0x1df42c280a112be 0x17c000805d008e 0x2ac439940a1823e) (w 0x127c15f86ed030e 0x1bb20edc513006a 0xd4399818707a2 0x199c0ed8ab104ca)) (q (w 0x11c05082650f1e 0x424f805d023e 0x3120f5c05f0a26 0x7ce409878f013a) (w 0x2bf4322853f1845 0x125c1bc8071044a 0x157c43689010cde 0xc2452a862b0c62))) (q (q (w 0xe34219878b03b6 0x127c06a814d0b3a 0x127c06a814d1bfe 0x18ac4f2802080e3) (w 0x23b423c81871666 0x25a442586fb0196 0x4743c482051bc2 0x1c4333402181aa)) (q (w 0x144c0f581f30042 0x11c05080d5029a 0x127c02e811f00be 0x64c3cb40218002) (w 0x17c02380a104ca 0x84000805d023e 0x10746ff879680e3 0x3540a6802100e2)))) (q (q (q (w 0x11c24f811f0142 0x8602f800100ba 0x1c6419851b1071 0x7cc28d80690ce1) (w 0x534558807104ca 0x3f461286bd12d6 0x424f80470042 0x8602f805d006a)) (q (w 0x11e3df85230dbd 0x2662050cc0f0155 0xd40d483dd15ae 0xa0208fc77f0f8a) (w 0x278c24b82c51a5e 0x179c421861f0cd2 0x2740668de114c6 0x61e28981868353))) (q (q (w 0xb1c697827d1209 0x2ee20edc7390f76 0x157410286510bce 0x111419a893a83d7) (w 0x7ce1ab8477072e 0xcf43bf81db0f89 0x61c3e3855d03d6 0x47c0a681a90de2)) (q (w 0x8143338ab10e76 0xd424f80470efe 0x1eec39c805f00ba 0x43df87c50f32) (w 0x8463a80210f72 0x19c6b18a668043 0x3fa02ec0350782 0x444940ff8002)))))) (q (q (q (q (q (w 0xb8c05086e08353 0x25040e141db819a 0x27320f5c4790606 0x125c20a86730c66) (w 0x199a112c44d0666 0x89454386771322 0x1c140f588410582 0xd041e08a6703b6)) (q (w 0x20cc3d6811d05b6 0x1e5402f80350002 0x2745ef8a6283b7 0x89e1a28940844b) (w 0xc0c5438cc50cee 0xd46828479192a 0x89438281c90473 0x1eb408e81db029a))) (q (q (w 0x6a4038805f0f2a 0x84000881901fe 0x56c0ae87e681ff 0xf0423c8a8706be) (w 0x99422786fe8353 0xd1c0f541c98a42 0x2cd20d4c2db0352 0x25b442386cf0486)) (q (w 0x724132811d18da 0x726040811d0352 0xa4c0928d5304ed 0x210c290881d0e9a) (w 0x3744318866f0c56 0x2e5c27089b283b7 0x47437a8c6d1946 0x90e31f836483d7)))) (q (q (q (w 0x32c39f8319060d 0x76c3f181eb0486 0xb046e8862d121e 0xf0413281c91802) (w 0x11e414c41c98102 0x341434f84bb0dea 0x53456a8265013a 0x8400b8c7f0392)) (q (w 0x76e07f805f0002 0x5340ed86411801 0x17c08e8c7f0392 0x5c07f80210002) (w 0x363400b811d0606 0x72600089230002 0x3a0edc479067d 0x11cc1e384cd152e))) (q (q (w 0x7ae01a88e9088e 0x10c67a833b05c9 0x143428785730ae2 0x2f0a121c5b70b6a) (w 0x7ac06582430572 0x76e17e866703b6 0x441a182450549 0x119437f8a87001e)) (q (w 0x20d41608be5089a 0xbf4333881d0e9a 0xd400085bd03b6 0x4086805f023a) (w 0x10ba008c1c90042 0x46008810d8002 0x16d42878573075d 0x2f8411f41db8b6e))))) (q (q (q (q (w 0x15cc42985550ce6 0x25041328d0519b6 0xb6c1a080810782 0x250447c855483d7) (w 0xcd41d5844d0ab6 0xfe41fb84970b1e 0x214c32c86730d5a 0x1df42c28d05013a)) (q (w 0x8fe08e805f0606 0x26c42b98af90085 0x76c67b88f9075e 0x45a0edc0c11212) (w 0x1ab463584970d02 0x1a7c42986590ce6 0x53411f808104ca 0x10cc2ce830303d6))) (q (q (w 0x1cca08bc05f023a 0x11943768a87021e 0x1e5c3338be5089a 0x7ae01a877d0f1e) (w 0x12ca0b8ca5702e1 0x5c44fd836511de 0xd416d83c114ce 0x8fc6c7814c847f)) (q (w 0x408b81eb04ca 0x8407f80110392 0x22c692411780be 0x6a45338d230df6) (w 0x402f811d0782 0x1e8c00881c90042 0x89c26a41eb822e 0x11e45438c950e92)))) (q (q (q (w 0x7ac0a6869f0df6 0x8408e8d050606 0x1e8c02f81c9006a 0x4408b89110f12) (w 0x22c2ad808883d7 0x2261e08a670b1e 0x18bc4768857039e 0x206c1608dd10c56)) (q (w 0x1e8c3c4891103d6 0x3fc00881c9022e 0x2b3c08bc05f0042 0x7944bb40118022) (w 0x25ac12380690ce2 0x72401a80010022 0x18ec08b805f01fe 0x11a008c001022e))) (q (q (w 0x321207fc0110002 0x1db426041178022 0x5c45f18365187e 0xb6c1a083c1080a) (w 0x146c3e08667006a 0x17c01080ff022e 0x72600880010f7e 0x15520e7c44d16dd)) (q (w 0x250447c8c830ae6 0x111c0658121066a 0x1dfc0e781eb9a0a 0x1cec5438d9c839f) (w 0x13fc334804f092e 0x111c0658aaf1086 0x2744fe81cf05aa 0x146c3e081c9029a))))))))) (q (q (q (q (q (q (q (q (w 0x43df80210cce 0x4407f877f0f72 0x4602f8117006a 0x20cc0478b450065) (w 0x11b408e8523016a 0x44417e8045029a 0x424f806711ea 0x2a0402f8011002e)) (q (w 0xbf4022846d16f6 0x2682010c01100be 0x20d2019c03506ae 0x2d43d388330926) (w 0x11401981110a46 0x204424f872d05fa 0x17c010800111de 0x11c00b8011023a))) (q (q (w 0x86000842f0002 0x3ec1ab81110291 0x23ac2368033806a 0x70c3b0815c808f) (w 0x11b401a8047150e 0x1cb4291800e808f 0xd40008047091e 0xbf4022811d002e)) (q (w 0x11e02f80210022 0x334088884d1531 0x47407d86ff06ae 0x13e29187a7006a) (w 0x13c1aa893f0169 0x1e9c41988350582 0x11c47788110a46 0x5c02e814d0002)))) (q (q (q (w 0x8400882fd008a 0xbf4022891d00be 0x1f0200bc10d0002 0x11e3df80218a36) (w 0x17c23688ef1021 0xdb2027c0010022 0x144c0358a4d07c2 0x176027800100be)) (q (w 0x18b406686510dfd 0x8143b585750aba 0x224c3048ad51802 0x5c000805d017e) (w 0x19e658830880bb 0x28d452683e506d9 0x3002035c51300d6 0xae403586090f0a))) (q (q (w 0xd544cc883100ce 0x4402f805d0102 0x248c02780170002 0x78c144404f8002) (w 0x331202ec9970086 0x27842db8b3519ee 0x174193850d03b6 0x19e2368c3b1212)) (q (w 0xf044808c6b0299 0x37445f6862b0756 0x2b546008265166a 0x24e402188930c12) (w 0x4181806711de 0x17c02780170022 0x37a40008923023a 0x18bc530404f8002))))) (q (q (q (q (w 0x37fc3d686c9036a 0x204088814d1332 0x4402f85130186 0x435e8067802e) (w 0x23b428d805880d7 0x9945588cef026e 0x20404e807112d6 0x19c612814d00d6)) (q (w 0x17c0278035093e 0x1660088001002e 0x20c45718b531b49 0x70c11c814d1332) (w 0x2040d48355150e 0x11b447589090066 0x164181800100be 0x5c08e804f0022))) (q (q (w 0x1ae3c68c5480cf 0x10b419d888d18b9 0xcc1aa8a8700d6 0x16447580670732) (w 0x44000811d08da 0x16602f804f006a 0x16140c583930299 0x4040849f0f5a)) (q (w 0x19e00b804f00be 0x3fe4cc883113ad 0x35c19a80cd0241 0x10441ab814d072e) (w 0x81405f80ff0222 0x17c02c808100ce 0x33600b8011009e 0x9243c288ed0509)))) (q (q (q (w 0x3341aa89991062 0x440408067040a 0x572033c01700b2 0x2a1c2168689021e) (w 0x126c019806b0286 0xd447783031022 0x16403380fd0067 0x40088017009e)) (q (w 0x1aa066c11d00be 0xb04170406b8212 0x53435e807107aa 0x19c01980cd00d6) (w 0x402f811d00b2 0x16602780170022 0x4444cc883114a1 0x1dfc3cc82050a26))) (q (q (w 0x17c008801700b2 0x16400087bf0042 0x266432d876880cf 0x1bc404e849f06aa) (w 0x47c0a6809d0e82 0x148c0228ab10e76 0x127c10280670f8e 0x17c02780350022)) (q (w 0x43df87c50f32 0x19e00b80590efe 0x8404e89fd03d5 0x1efc08e846d0606) (w 0x1c63bf806b029a 0x19c03880330041 0x47402780590f7e 0x5c008800100be)))))) (q (q (q (q (q (w 0x33c60c843a8023 0x20042e040178f42 0x1a6a010c0dd048a 0x72c24b404f9112) (w 0x17e6cd81a480b3 0x17a033c0cb08bd 0xc1a02fc3630a02 0x32c071406780ce)) (q (w 0x78c0fe40718246 0x3360e88a5b12ca 0x128401ec03d043d 0x110400640d780f6) (w 0x1b14066819b0512 0x132c2d581d114b6 0x15bc143859a801b 0x152c12c830281fb))) (q (q (w 0x4262bb804281ff 0x242a086c2770445 0xd740fc410f8826 0x31ea08bc10f0892) (w 0x744472411f8312 0x45c08f873e8247 0x2a4c22441178996 0x4de5f68660823f)) (q (w 0x10a0a1ca7103f1 0x4dc0fc418989a2 0x51c498418b8782 0x861638020828f) (w 0xf7a0c1c18311c9 0x21a4038419b82ba 0x19241d58c22834b 0x6d617983228353)))) (q (q (q (w 0xd40b882d506c9 0x5c61e08a670116 0x70e1788a070f1d 0x32c13b81a913e1) (w 0x240409381250136 0x16433986690bda 0x1cc40a6838d0386 0x69c5d8409b85e2)) (q (w 0x125c1d6801b06f2 0x6a653d868107f2 0x125a0e1ca070025 0x151a0e4ca7b10f2) (w 0x76424e82a71242 0x70a0e5c0450a92 0x2ee442186690392 0x26e04d814d013a))) (q (q (w 0x25c20e1c2f10101 0x374c41941c985e6 0x76e24f84c4839f 0x5dc0ed833507f1) (w 0x17a42e588fb0bb2 0x5340e1809d1772 0x1bec16285ee83b7 0x32c07585fd13c6)) (q (w 0xeac00d844b02fa 0x187c04e8a7b07f2 0x63c0a788fb0bce 0x2ee42f485cb0bb2) (w 0x6e4078205160e 0xeac24e812d0895 0x4b61b185450a86 0x8ac01a801b0e91))))) (q (q (q (q (w 0x4b400f8205160e 0x72c0eb8b49006e 0x187c34a85cb0bb2 0x8145dc85e70bd2) (w 0x26c0e181db06c6 0x73c687401b829a 0xd5c61c81110986 0xfe419a8397073a)) (q (w 0x35ac41982f10f1e 0x215c009881312d6 0x27417985d711f6 0x6d450382f10f1e) (w 0x1e9a00dc14d0036 0x69402c409b940e 0x2d7c4aa417d86c6 0x26c0be87a3034b))) (q (q (w 0x534178877d013a 0x281c0da87a68137 0x11c200dc01b0136 0x28dc602819905e6) (w 0x28cc178801b093e 0x72204dc01b0682 0xb6c03584a102e2 0x6e178801b0136)) (q (w 0x5ec1bc810d054d 0x19a42ec849703b2 0x210c1d6861f0b96 0x2ee453d85e70bd2) (w 0x1e0c04dc205013a 0xbc429287df0e7a 0x17640c781a8821b 0x215c2e588fb0cd2)))) (q (q (q (w 0x2ee452885e91086 0x37b20bec205013a 0x4360a6801b021a 0x4343ce83910ef9) (w 0x4360a6801b05e2 0x1b3c2a88b3118d9 0x14943f487dd028e 0x63e0e18ded023a)) (q (w 0x29442f4853f0835 0x9ac04e8bb914f6 0x1e8c0a386c90353 0x4340c787ad0efa) (w 0x4360a6801b05e2 0x170a0c7cb2b1bd9 0x10c0dac4cd04a2 0x184425080270ba6))) (q (q (w 0xbc40c782f3008a 0x72e00d818e8393 0x243c1638d750b45 0x29442f38d2f0c3e) (w 0x68460441cf824e 0x11dc6f285ff06ba 0x27b43f583210dea 0x23436780ab0a26)) (q (w 0xbc43c182050fd2 0x19ec34a8b8483b7 0x81409381cf0bce 0x1f7c4f687eb039f) (w 0xbc43c187e90e7a 0x72408681cb03b6 0x302a0edc01b0cce 0x296467c8d3713ce))))))) (q (q (q (q (q (q (w 0x76c01685011862 0x72c0e480450c22 0xbcc00d82f10f06 0x72e00d84ed0f3a) (w 0x4ac2a8864718d9 0x1e0c3f487dd028e 0x72408681cb05e2 0x436276801b023a)) (q (w 0x4340e4c4ed0f39 0x1a4c6ac401b8036 0xbc43c887870a3e 0x72e3038806821b) (w 0x4340e5851f02f9 0x5fc36e410d829a 0xd042fa88390aa2 0x66a0becc25093e))) (q (q (w 0x5f2052c0a5015e 0xbc408680810752 0x37b2057c8990036 0x43617887910a3e) (w 0x2abc27f89c31079 0x25ac5fe851f0bea 0x53404e811d008a 0x66e4a1821e82fb)) (q (w 0x7600e8aa30ab1 0x125459789731475 0x434179817c8397 0x792086c0af0036) (w 0x37428d839d002a 0x12845fe89070026 0x6c0868341184a 0x30940cd410d815e)))) (q (q (q (w 0x2bc08686bd0942 0x185c3c340af892a 0x4360a682f10efa 0x181c3a288010135) (w 0x6c08682f3008a 0x1dbc3d0409b829a 0x534086809d0136 0xbc42e4409b8036)) (q (w 0xc945088310821b 0x36e4313417d926e 0x20340edc55d04d6 0xb2a0f1c80b0da6) (w 0x24cc343845304d6 0xd440f180dd14ba 0x72c01d887d014a 0xd0408e817d0116))) (q (q (w 0x204102810d00da 0x26c057801b05e2 0xec052410d85e6 0x157422981cb0b26) (w 0x1b40be87af0116 0x2bc08e86670026 0x1eb4178809b0102 0xbcc00d810d0f42)) (q (w 0x199c0ef80128137 0x26e179809b015e 0xbc433383a50025 0xb1c30d8212815f) (w 0x2e9c027825f0ce6 0x27b43f583f1092e 0x1fa439e87df1a3e 0x2e0c093404f840a))))) (q (q (q (q (w 0x4742928c590f3a 0x34dc34c89ca821b 0x296402a81ad093a 0x1844333804f0a02) (w 0x814595811d18b2 0x14943c1801b0f3a 0xbcc04d82f1008a 0x7fc32a865c809f)) (q (w 0xbe40ea810d1a3e 0x1e0c3ed8c590942 0x4742928b2b0c22 0xbc404d804f1bda) (w 0x32445d404f8036 0x15443d286dd029a 0x17d440387a91072 0xbc440a896b0f22))) (q (q (w 0x11428f804f0036 0x12b46c483a680ab 0x81406e89db0b8e 0x25c43d38833100a) (w 0x474333804505e2 0x20342ae81ce8137 0x1d14400880b0193 0x2ad20d6c09d0c0e)) (q (w 0x127469b85b30ab6 0x6b42808a591862 0x81404d8667013a 0x6c02780550386) (w 0x1bec01d8282835b 0x206c2a888d90daa 0x1e943ff85831032 0x6b40a6806d02fa)))) (q (q (q (w 0x1540e1809b023a 0x12420d6c01b009e 0x1ebc24586c906aa 0x2da20e5c7a10762) (w 0x140439b89e7014e 0x35ac0a681cb005a 0x6b43d687a30f4a 0x47402a81c30136)) (q (w 0x205202ac04f0036 0x26e022851f01a6 0x6b63c480030f1d 0x70e1aa81450cf9) (w 0x345c1bb82690951 0x2e5c52e81c10402 0x20d427287410592 0x243c30f80dd0e9a))) (q (q (w 0x4fa0e0c6ff0bce 0x224209fcd6b1012 0x5340e1809d0382 0x70640288330f4e) (w 0x21f42728cb91ab9 0x4fc0e08647081a 0x147c4b887a7100a 0x1540d6809b008a)) (q (w 0xbc400d804f0cce 0x6c02a809b03be 0x63c02ac2f3009e 0x6b627687dc827f) (w 0x1e0a0e0c055009e 0x72e02a82f109da 0x11429080930191 0x1d1440087db1bd6)))))) (q (q (q (q (q (w 0x2740808607021a 0x70409f80550036 0x432049c1cb040a 0x24c0a68ded043a) (w 0x6c0e081cb040a 0x24e02a81c900aa 0x379205dc0bb15ed 0x15404981ad0006)) (q (w 0x57200dc01b009e 0x147c2a4806919a2 0x13e01a804512d6 0x20ea02ac18f05e6) (w 0x11742f38ddf14ca 0x1a604e88910762 0x24e1a08bf703f1 0x201c3d48069029a))) (q (q (w 0x147c40a87910bea 0x154179804512d6 0x5d2034c01b05e2 0x36c3d440c9820e) (w 0x25ac28f8791100e 0x1a402a82f1008a 0x255202ac18f05e6 0x127c0fb40698fb2)) (q (w 0x11743cb40db85e2 0xa82080c7890f0e 0x20342b182a70042 0x53c0ec817b02f2) (w 0x8142ec8ccd0a86 0x187c34a85cb0202 0xa3409385e70bd2 0xbc40a687d9079e)))) (q (q (q (w 0x1142010c27b023a 0x841e787a3051a 0x127450b814d0fb2 0x192c034804515a6) (w 0x47417880db1302 0x15414584cb04f6 0x110402040218036 0x1982080c3cf084a)) (q (w 0x167c24b410789d2 0x1a5433489e30a86 0x32c2f388430c3e 0x1f7408380e300e2) (w 0x81413d87eb093a 0x1c61788783013a 0x1bd4038814502a9 0x2b4c0a6809d0e82))) (q (q (w 0x1fac308828b0996 0x81400d805504f6 0x14943ce82f10f06 0x17fa038c021008a) (w 0x32d40218a5b0d52 0x6ac22186f5076e 0x8143f587dd020e 0x43c3ce82f10f06)) (q (w 0x1d9a071c27b0826 0x1c407181470c8e 0x11456985250c22 0x132c13d811d05e2) (w 0x8400d80550516 0x1c600d80551302 0x534071c4170d9d 0x814086809d011a))))) (q (q (q (q (w 0xbc4292879d0f06 0x15401080710a5a 0x15244b540218036 0x28a02ac2f317fa) (w 0x2bc3c880718bea 0x114069809b0a3e 0x6c010805505e2 0x33d202ac18f05e6)) (q (w 0x199c26c8d6b03a2 0x2604265823b05e2 0x26e00d80550042 0x114051c0d70c21) (w 0x8402a809b1302 0x116c385401b8036 0x1c0441d83b10043 0x12840da4055900e))) (q (q (w 0x9c2e980428137 0x4c40940af8942 0x27c2069ca070027 0x4c43f8410d82e6) (w 0x5343d686c904d6 0x80c32381c2821f 0x2c8c666411d828a 0x6c4c74127813e)) (q (w 0x1c9428f88c48263 0x34c02f813f8036 0x25f4096415585ea 0x16433986690ba2) (w 0x1c441028069133e 0x6c2e2801b027e 0x55400d871d01a6 0x1404148412d85ea)))) (q (q (q (w 0x534240827082ab 0x55452c806d1a6e 0x1c6c38e8709071a 0xb42e2801b0a02) (w 0x1b02098c01b0262 0x22c01d81db014a 0x1c6c46c86e502fa 0xec1a7814c8077)) (q (w 0x1c6c3888709071a 0x9c40a6403b8036 0xbcc01d8729142e 0x1cac38d8709071a) (w 0x16642e2801b10de 0x6c38e812d0262 0xbc44a282f501a6 0xbd465d403b8036))) (q (q (w 0x3dc1b48c4e81a7 0x6c06940f78012 0x282c022403b8076 0x4b6558867081a7) (w 0x4a649281291405 0x2032098c4ed0e2d 0x145a0aac6e30d5e 0x7441ec41738036)) (q (w 0x36e06d84cb0476 0x1c8a0bcc7f10db5 0x1120b9c01b02e6 0x75c029417d835e) (w 0x63e0eb885080a7 0x7f20d6c1d70375 0x75c18141af83ae 0x6ee0f48044836b)))))))) (q (q (q (q (q (q (w 0x1120e0c1ed0089 0x12c02241c383de 0x14602880448097 0x1120e4c1d712d5) (w 0x75c4c241cb92c6 0x76e0eb8b42839f 0x2d6a0f1c1d715a5 0x75c5be41e983ae)) (q (w 0x7b60eb8b2083d7 0x2f3a0f7cc370089 0x2fd402241f783ae 0x8060eb854883fb) (w 0xaba10ec1d70705 0x31e4022421f83ae 0x89e4e380448447 0x112115c1d717b9))) (q (q (w 0x1fcc02242399932 0x8fe1f680448477 0x2c6a121c1d71295 0x75c1c5424583ae) (w 0x1960eb8064848f 0x112056c1d70159 0x1b9c0224249862e 0x94e558804484a3)) (q (w 0x268a12ac7270089 0x75c1d2425783ae 0x9a614d804484bf 0x112135c1d70991) (w 0x75c2e141b7836e 0x9ce0eb8bac84df 0x160207fc1d701fd 0x75c191427583ae)))) (q (q (q (w 0x7960f2804484ef 0x13a13cc9090089 0x75c04d404f83ae 0x4b609680448137) (w 0x1120ebcb490089 0x3334250404580ba 0x26401d405d893a 0x7ee59e81fa8133)) (q (w 0x4fa06dcd6b01b5 0x1a0c01d413f85ea 0x1084360427b827e 0xa424d89490366) (w 0xbc404c87a50e36 0x349a13ec03b0036 0x9f438b852518fa 0x9f600d813f0076))) (q (q (w 0x236438d80990261 0x267c13e81450dca 0x1c4401d827b0e56 0x5cc11e801b0e52) (w 0x36a04cc2f50036 0xec09f80990c96 0x6e178801b128a 0x58201dc66f00b1)) (q (w 0x6c63a409981c2 0x3860268ac881b7 0x2814318803b12e5 0x99438389510eb2) (w 0xf6c48080608077 0x1dac5028a550c56 0x144072406184ca 0x4c600d81b481cb))))) (q (q (q (q (w 0x4fe25584a50a85 0xda0a2cd910e25 0x5861b18cd11526 0x201a0b9c13b0405) (w 0xc32101c51f0a22 0x32c086427b817e 0x98c4ec427d955e 0x1ee422e87b68503)) (q (w 0x224446d8af48507 0x1c4c04e8282850b 0xa141e786d28513 0x822145c2050436) (w 0x90401486c90122 0x98c0488b008413 0x5560aa86e30cb2 0x41638981050f6d))) (q (q (w 0x1e12148c2b91985 0x212a149c2630122 0x1c4214bc30911e2 0x2743a042999b22) (w 0xa7e1aa86c08537 0x9040008d910be5 0x7c01b42a58036 0x1074358872a803f)) (q (w 0x1c44120872913a2 0xa9e00d80010e26 0x62152cd91054a 0x846108880d0122) (w 0x320c5b48019116d 0xb42ce82411c0a 0xabe0a882a48557 0xd041ce80491b81)))) (q (q (q (w 0x466380751656 0x126152851f0036 0x1742ef817713e5 0x25f442b88a507ea) (w 0x18ac31788ed1202 0x99410283b1061e 0x19c40708b2a858b 0xa4162880701ee)) (q (w 0x90428f80750092 0x6c00082a5198e 0x147c41c4049855e 0xb2628f87c0855f) (w 0xabc024801b054a 0xd8c6274049854a 0x188c5b48c82855f 0x25f410942cf805a))) (q (q (w 0xb1c33986690c36 0x157454183750586 0x1b461787c70f6e 0x8143dd873909ba) (w 0x9c422682ce8427 0x6c39c805f0f6e 0xd8c07384388587 0xc843db86f1058f)) (q (w 0xa416187c70bba 0x1ee429289590426 0x1e6402482a50482 0x6c00087130f8a) (w 0x188c4cc82aa8427 0xaae24a824110ca 0x1a5a0d2c7a50349 0x6943db89bd1292)))))) (q (q (w 0xa415587c70aba 0x81410989590f4a 0x9043cc87c50e26 0x124152801b0002) (w 0xaae31582748427 0x1b402f830b0f41 0xb0e3ce801b043a 0x1134229807d0f41)) (w 0xb0c3d7855d10ce 0x1eb42c287a30f3a 0x7d8036 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1117021913090572319),(1,129207717544050),(3,98967590600839),(5,98967590600843),(6,1139547611097202802),(7,1053922586415644778),(8,136352328269855),(9,128657894416490),(10,1080944732324888602),(11,856722215074999740898906423327),(12,34759975013187610843996182),(13,1581242),(14,8338860649461973041266),(15,8670983144970064052358),(16,4612095891077415190557),(17,129207045775474),(18,13826056343),(19,8670956120072355496050),(20,14362787926),(21,1414163272303001611),(22,139104395567159),(23,19109802617489906538005272892369387551),(24,41875712499088807161650201830576242802),(25,2810231495170584100796315336932521774492663922),(26,14698537099),(27,8670960626971927199878),(28,968390482010357899),(29,343043676472454458621768778511313988444215),(30,1085496717980631154),(31,129207045898354),(32,8670960626972396986483),(33,14228750536),(34,132505379897390),(35,131957100380224),(36,9150666053675605975095),(37,113809051181102),(39,1080984320985219119),(40,113810124955694),(41,711647365468045359),(42,5111761497231291000490481943011378),(44,1585396276149215329),(45,20106601917395090494755535584776912921),(46,111834309306434991180701751),(47,1139543212648259791),(48,164715609117155299304291612525681210523703),(49,247616118444883903609112182790),(50,4584356940863936136377189389975599),(51,6511195729829054354538021314093078),(52,1121528814138777807),(53,1013430327111704690),(54,9335137998014275772531),(55,131956093378672),(56,41377089701773414898096298294421938207),(57,34759015656393339046174742),(58,131952066846832),(59,1058464120603566194),(60,11806208973589176360985),(61,136904969724018),(62,41210956511946397285625852371910737967),(64,1490998),(65,136903090692231),(66,66497856869814173953056908),(67,284753715308059931281048412182),(68,7626953599994006671338897332961335),(73,136904970002639),(74,4612122917623384465464),(76,2028466283285891480484579008274438),(77,8892389099953569284143),(80,120410953343129),(81,1121528812191760431),(82,968387729607024778),(83,139103322218696),(84,3357676757270472679446),(85,14430077081),(86,71032730763038616022237231),(87,72846451587894333305962610),(88,1540294300586926102),(89,1117016410699300888),(90,990912324745682968),(91,9298127374490807648380),(92,139104932864160),(93,1080983771161706592),(95,1135012671697158205),(96,139103053766856),(97,15101255884),(98,4746383463504526401776000793239574),(99,16711950540),(100,477436542727127116),(102,136905372467367),(103,981886983817388059),(105,113813010767918),(106,559613885157567938748651937851),(107,136905372819570),(108,1058466322848481437),(109,131956429242432),(112,1058466322848145543),(113,1121514518540304408),(114,1013423726350557230),(116,103372012996054123224424470),(118,579392512634829883031578673207),(120,4868318102953192130084776423186457),(121,7626485627525516431318751587434530),(122,72543186845076880935141488),(123,8670956120620299018355),(124,16107815071),(125,66499000662538279307149450),(126,1121523862712033394),(127,40712211953318274462212936599759372335),(128,616566986015765828475464917107),(129,136902486597678),(130,4422040710327962778739866411163703),(131,1121528814138843339),(132,1139547611365736648),(134,71032472508593539897548831),(135,614082943879771398753428652087),(136,15101165721),(137,72541157491515054270701590),(139,5050916749440674033506297610215502),(140,1080982120619196528),(141,9298276035064046960754),(142,8634089656272889061533),(143,76171182131347190535766170),(144,391851654179446810),(145,1121528810447372455),(147,503637012845589083462007955509503783485450),(148,76473745587089785239273586),(149,118207701319704),(150,72543888037524463676162094),(152,102266796490799),(153,76171514046627626737336407),(155,1121528813064962253),(159,203417369485362),(160,5030619481231008661753662960197696),(161,9335174026812033032407),(162,105557411610654),(163,123709756547225),(165,1121528814138884321),(166,14362820694),(168,131953878057007),(169,299616248522718419864634204182),(170,5111707007921105828482542215815218),(171,91819019944070),(172,94018043199622),(173,98416089710726),(174,124804368777350),(175,792357796619792005222221922382),(176,9298240006267967594703),(177,1080988169812959385),(178,95117554827398),(179,9298275986130812846194),(182,1139543212648259698),(184,68614620905422217437519903),(185,136904298455197),(186,23757406307),(188,103371791337882713823166519),(190,129204227498030),(191,1058464123825209497),(193,98967590592647),(194,76473745654661374050680946),(195,42041866001035081419815805723178328179),(196,136904835760332),(197,1121528813065003122),(199,770202407296614447),(200,391848905735921689),(201,8891893660009596723259),(203,1053963823470993606),(205,1117021915238285426),(206,13289005225),(207,37782289463144991978414102),(210,1058469622188728435),(211,222657816199244),(212,4464630027627306147865),(213,4612122900030191558685),(214,837764100167647279),(215,864788446778294319),(217,1013431425616298014),(218,864793395251626031),(219,1062978719373680686),(221,11476983854),(222,8539508527291192037313336679260182),(223,1531950),(224,11476787246),(225,11208351790),(226,76473708761182570936721523),(227,1058454775425720434),(228,16108044335),(229,8670987641972487200814),(230,1139544861982859464),(231,864792845160382511),(232,16712081581),(233,1139547609687761010),(234,9335137998014477090930),(235,113813010571310),(237,9335137989767267352623),(238,1058466323184050376),(239,132506923425906),(240,1085496716705767610),(241,1044959370579083311),(242,8855369480777396781102),(243,168799994745461829550701052317833319694367),(244,71032730754029767500193839),(245,8670987639222432776239),(246,1017922379651792943),(247,932325396811464734),(248,120960977551507),(249,542280306682033837496255045663),(250,596757829139713518428100239416),(251,8707921672960638025775),(252,16711868620),(253,93696215605125393146109977),(254,1121525511173849134),(256,8670987648569691291695),(257,72543592520279579355897887),(259,76473745650166570851860680),(260,5111721883152174010411801133924407),(261,581900428362091132477839433750),(262,56221765911538956247982145),(263,102816485367922),(264,41875245949174983664471476651327684663),(265,9150643508734669094967),(266,100617327632498),(267,1017931725836279922),(268,837769598330101906),(269,37783174906860529969782809),(270,9335137998015013797935),(271,1121528813534494767),(273,136904365645870),(274,3210026235240525324317),(275,124259243450414),(276,8670915572832033456242),(277,864788446711185455),(278,4612203985716957077526),(279,72541378911016574880587835),(281,12765583798204147130397),(282,86745039725303814443991066),(283,136904768463029),(284,1139539913509019694),(285,1058470171138678830),(286,129203220398110),(287,127558516809774),(289,932353985121181743),(290,1017931727178743855),(291,76473708761182570936164399),(292,596749668300000180995028615214),(293,24897921084),(296,118211392823342),(297,124258706579502),(298,8634004066987234656302),(299,86869069389854),(303,8670938102375042138159),(307,1139544860841803964),(308,8670956121171598131246),(309,76170370343984864208216095),(310,4427745561524495286324),(311,8671014649823872565295),(312,34760196396652087762075682),(313,71335294236808805857968175),(314,6490997545790706143284229470429231),(315,8670956116773820055599),(316,16174620718),(317,11807051219845810192449),(318,86446867058562753167286303),(320,2398324455051618369561),(321,37222805922677998766050986220713140246),(322,309512516093767536779031101471),(324,37222805922687972773123801819881365559),(325,41376643439216421811724510431424208927),(326,963870386419859479),(327,136905573605529),(328,1139544862318485565),(329,37783175005943020575449113),(330,292764765795901465),(331,26296534923594534450774047),(332,102258474074142),(333,37782141862168605111869469),(334,503638508511097502809284319162434658304034),(335,1013396788113293336),(338,9150643508734669021230),(339,74962293205198714453254199),(341,8356979229326659822287376588742703),(342,9335156003616356540603),(343,71032472540147878844317811),(346,1544765462204956694),(347,9298276035061899214962),(354,581868392713333084087529201719),(355,1058466322848145565),(356,131954280759343),(357,76170997573824014122450968),(358,960671697210023681998889107478),(363,136905573720233),(367,139104396075212),(380,8670807446850034196503),(386,614090802672497257325397401631),(393,76171514199737919440044079),(394,292764215704543257),(398,139103993290866),(399,1117021914298490994),(402,8043748803866770161779),(405,1139547609620996210),(407,76473265363700736638541855),(408,1139531116678127770),(422,131954281734208),(423,37783175050993312379551778),(425,8855491097759551512599),(426,15100780697),(429,5111707020012651605529463437385750),(434,990912328974418034),(437,2398342469450127876118),(441,2150160746651047763975837141057542),(445,8302021239149329752179),(451,131957100085276),(452,127243907144467348615258134),(455,7084234319280879165463),(458,792357796619918106011788296298),(463,391858252256043039),(474,1139539913509404845),(476,64684246675877799494352927),(479,117112149532786),(480,120410953375858),(482,128655074705455),(483,120410684416114),(484,128653464035358),(486,963886882650996851),(487,16711778457),(490,138554573144188),(492,1121528810447405224),(497,4612203985716957077583),(500,1085495068377850032),(501,138552290541615),(503,30226244885662377158197254),(504,5111781304273764268005498987069496),(505,1121520566727778418),(512,139103053611165),(516,98968060395688),(526,4612231017208580890680),(531,4868318102952823195203302567895071),(532,75264635291046463315312792),(533,9187442432289728290988),(536,567611593492233933940398745359607082057762),(538,76170591763467142023053466),(543,39881606779602410751957295374520475679),(544,132506722214088),(552,623987673119707418548433797142),(560,128657893761120),(563,8855274924974552252467),(565,1139547610694467698),(573,1139547611097129074),(576,71334888480496226650529822),(578,9335137987018958012530),(580,7600770169994775822358),(581,37783396492984790827851801),(591,15705333875),(592,15772442738),(599,1058463574002335858),(603,510089329237018575083804254239),(604,562985691508891670),(605,47834057662486),(619,136905372278830),(621,1117024664621220008),(625,940939013525403961419945697309),(627,9335137990317895704733),(629,4612077867333056913439),(635,9298239996920775581789),(638,121510666362994),(645,1058458625931321514),(648,562999985562935327),(650,539799892430775815836296011801),(652,1135039063399170220),(663,594258977182804472331392925718),(665,34759827362673827502284825),(670,76170960576697542755442719),(677,134705409581170),(678,916141522391061676920597569591),(681,134155586650226),(682,134154512908402),(683,9187577556224219463794),(684,124258908258418),(690,103371201177208933120139334),(691,14905527722240192970804),(692,710615365687965782955581202463),(693,139104933027954),(694,136905641074802),(695,136905640812658),(697,139104664068210),(698,36574249087246450819522586),(702,1139543212648005789),(705,8265123232001669980187),(707,11807033213144284971086),(710,19109802617489906722472713629464903711),(715,711654509138894875),(716,9298167939323516395550),(725,1139547610493157490),(726,8043645209524696244251),(732,8707921672962383143112),(743,8117553798961654112403),(744,3547451),(745,1085496717980950733),(749,1080984316354281584),(754,1139544860908757149),(760,8670987648570161209459),(762,8855419042361449373723),(763,1765472633694568494),(764,98967590625448),(765,129206173704365),(767,1085496717511073962),(769,1139539913106628796),(771,4243161012352003268639),(772,128656686399546),(775,4543799549295909006867944270192662),(776,15705161775),(781,3547447),(788,711649014735487006),(793,3547457),(794,13893189767),(795,1445787987375759416),(796,3187043),(797,131957100642400),(801,3219811),(805,136905372819681),(807,9150404801458388541468),(809,1544798451580813362),(811,3514711),(816,16712081644),(823,3514721),(824,1080944184179867760),(826,4612122917624323760154),(834,136905372819609),(839,123159665287320),(840,777500097263769101223275757627),(842,3416435),(851,8338910223695174844530),(858,986399382491603098),(860,1139547611097047154),(861,4612231017210728636472),(862,131957100331066),(866,139104932995277),(872,175926222970921),(876,129205905178738),(884,9298276029017134923869),(897,11807051246232075632705),(902,9298276030116244635762),(923,837768498281513018),(931,981883686357368922),(940,1441187618846343197),(943,131953946181686),(948,34759827362673827502284822),(956,1139543211507310793),(962,37783174906860530037088278),(966,1013430327111704779),(969,1139547608681250930),(975,3209985700644520189978),(978,129207717519567),(993,1121517817948725405),(1004,136905372819661),(1008,9298086840439994327101),(1014,1121528810648805490),(1016,1540278906014588953),(1020,8855256894083166822423),(1022,131957100052504),(1028,1139539363686490319),(1032,123709890977992),(1046,8043744285425212391538),(1057,3383583),(1058,113260167569436),(1059,2398346975798534291481),(1063,1288079525166702614),(1065,29058670648),(1066,19260776504),(1067,3449209),(1070,8892393559568301957176),(1072,129208187142258),(1073,616562451916671906465533198450),(1074,139103321710745),(1075,544999333096554552),(1078,3383611),(1079,131951999328286),(1082,1139543211977072800),(1083,436899747497394250),(1086,14430101706),(1088,1067473522573025395),(1090,9335110971468507898056),(1096,10551947485560669921311),(1097,136355147006072),(1100,131953878376506),(1101,131956429242426),(1104,842271545871089778),(1106,11437526296992653131814),(1107,1441220604597854264),(1110,129207784546474),(1111,139104596893867),(1113,37783175050993310903001119),(1116,139104396075240),(1117,123709823656089),(1119,1139547609016713330),(1123,1139539913039519931),(1125,1121520564580032626),(1127,9150639005135377096734),(1128,1135044011470176477),(1129,9187563984943204278332),(1130,3383643),(1131,8671014667418609451122),(1136,13873000950870357991480),(1142,3383607),(1143,138554640253129),(1145,113260301795358),(1146,9335038907277064642675),(1148,1139531664017686696),(1149,3449175),(1151,157236269932573),(1152,3383639),(1155,131957100593242),(1157,136905372704968),(1159,3416445),(1161,131955221053470),(1164,131955221332032),(1166,128655745876015),(1167,100067437764751),(1169,16108044494),(1170,1139547610090455154),(1171,119861130453138),(1172,129758144053362),(1173,74959267578856266007511130),(1174,3416411),(1179,14430101646),(1187,47833453682710),(1188,36574286205931623916429337),(1190,131957100101662),(1191,128656686170142),(1194,129207314800844),(1195,9298212941231439749181),(1196,113262583087151),(1198,35737886253078),(1202,16174620839),(1203,9335169526511544524915),(1207,128657893621807),(1210,1139539913106604205),(1211,13892698247),(1212,1116976274834137143),(1213,284755830743754298146871984154),(1214,3383667),(1215,1445719259778662450),(1219,4612208495362153349176),(1221,1058470170803470504),(1222,104576695600647841765384221),(1223,131956429013022),(1225,436899193714614294),(1228,1116998272919207993),(1231,9298275992726473170974),(1234,27649384508),(1235,9150639008432972570679),(1236,13651153631026661179442),(1238,175930249584699),(1240,1139531116543623282),(1244,711652309847171095),(1247,129207784136843),(1248,1080987069697179706),(1250,175929981149239),(1258,16107962574),(1264,139104060407989),(1265,11585073225236054728730),(1269,9335174029561348718773),(1270,9298276019114752237646),(1271,16711753894),(1274,128656686120984),(1278,116004315455510),(1279,1058469622188712090),(1281,1139547610090717298),(1282,4464548965583463874615),(1284,8043645190834743615543),(1286,1085496717980688557),(1291,136905372655823),(1294,1302635),(1296,391848905736118303),(1297,990912328907702387),(1298,1139539912234213546),(1304,1017933926604423282),(1305,129207314800838),(1315,134156190892146),(1322,544999330948808760),(1325,16712081584),(1331,118211594543254),(1335,963870379506655255),(1336,1139539913509396685),(1337,1139539913509298381),(1339,9187563984943204278331),(1340,7859141725703172726934),(1343,132506319249577),(1347,990912325082046578),(1350,1540340481685938263),(1353,9298240006267967611082),(1354,9298280541963685626060),(1357,1139547610761887858),(1359,563003284097794077),(1362,9335151511563212128460),(1365,129758144356491),(1366,131956429209654),(1373,1121511768218574962),(1374,75263897376242569917702327),(1375,136904365760681),(1376,1121520564311597170),(1377,139104932995307),(1379,1058466873409683661),(1380,129207314800782),(1388,3514715),(1391,981902925864427635),(1395,113262180384815),(1397,96723363592976877230686238),(1400,563003285842698299),(1403,131956429406304),(1404,1139544862318362829),(1410,124259109585010),(1411,391843957598208031),(1413,1053962174002225356),(1414,1053962173465329862),(1417,139104597278893),(1419,1135039612953886924),(1423,118211392749651),(1429,16107814959),(1433,1139531116342124698),(1434,1085497260689072184),(1439,131956428505135),(1443,1135039612953886923),(1447,130306021105806),(1448,8117553798412569755763),(1449,12655605966224876904504),(1450,1540278906819895321),(1451,1085496717980852429),(1455,8670983144970533838963),(1457,120960977616923),(1463,819708464670105631),(1464,136904365957321),(1467,1558357077675171922),(1468,13892837511),(1485,1139534962686836850),(1486,563009333223759931),(1488,129206509101195),(1489,11879669806),(1490,1121520566325100658),(1491,4612231017210728644668),(1495,1058466873409265803),(1498,15168250022),(1499,136905372410025),(1500,157236001693727),(1503,193522435891229),(1507,1121511768487010418),(1508,127558517178574),(1513,623994324019996184319509495980),(1514,1139547610493149365),(1517,1139539913106366621),(1526,130306826453197),(1528,9335174030106943537182),(1529,1139534963089514610),(1531,129206509478086),(1532,129207046365389),(1533,8043744286519219970071),(1536,138554170261628),(1537,14020088512500852293692),(1543,120410953343181),(1546,8043600154838469697559),(1552,11437499272096421175334),(1556,129207784562827),(1558,13893189833),(1559,129207314866383),(1561,74962293205176722878677106),(1567,127557778923686),(1576,4243043903918284660762),(1577,562985691509047338),(1579,136905372745894),(1585,1080987069697228864),(1587,131955221282874),(1588,16174678185),(1595,927828392241012766),(1600,810742502202261534),(1602,123159128309824),(1604,129208186880114),(1609,138553499172988),(1610,1139531664151781490),(1611,1139539913509134509),(1614,9150512902143969075257),(1615,9187537018878160076914),(1617,9298086840441269624910),(1618,927825093706129432),(1621,131955221004312),(1622,9298240006267967209642),(1623,131956026753114),(1627,1139547610761887925),(1630,76473561092630749182853276),(1635,131951998918686),(1636,9150449851754554531870),(1638,111829881506892948957519927),(1639,1135039612953886861),(1644,9150666030035837517881),(1645,124806650757288),(1649,136354475909272),(1653,86869069873182),(1654,9298212975316300472413),(1655,11437499272096421175318),(1657,9335110967620351402099),(1658,1053941280395296874),(1665,7896044219949998620695),(1679,9298140911124588765262),(1699,1950127362490720312),(1700,138554572914812),(1701,136905574195384),(1704,963857191877664907),(1708,4243161012352003072022),(1711,9298140900131283918875),(1714,287236849089221411937397956634),(1715,8154023894309080105016),(1720,124257096310953),(1723,284753715308100463677694885914),(1724,9298140883638609731611),(1730,9298240006262598221958),(1734,128657894522976),(1736,1302574),(1739,1499182),(1759,1022430925538082954),(1765,1121528813534757070),(1773,35737819144217),(1774,6862873378301334183967),(1780,128656686448704),(1781,128657491869786),(1785,113260368609334),(1786,1932107468168159302),(1788,777474102996887604790609461278),(1791,4243142982560129671199),(1793,34759975013187610843996191),(1794,7084369463005371957271),(1795,1558366973212639306),(1800,12765664863547799822362)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574519 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7642ad82910541 0x21b44be88a50a86 0x8144e2862b11da 0x1a6c31982748523) (w 0x17c014880b199a 0x127414887e900da 0x149403e8213043a 0x90400d82a50092)) (q (w 0xa840ec88a480bf 0x18ac16088ed10da 0x90400d815f0fd6 0x2dc58f415f8a4a) (w 0x18ac4be8ba10a8e 0x35424e841d138a 0x2de13282050482 0xec16282c71019))) (q (q (w 0x107412080291036 0x814132815f016e 0x202a01dc2a5054e 0x14943f48c2f15e2) (w 0x76607386b4816f 0x17fc1f485fb0359 0x24ac5198435096a 0x30b40ec80e1006e)) (q (w 0x10cc01a83630402 0x21b4015812683b3 0x351c31580970d36 0xb0410288a70f0a) (w 0x202c3748270812f 0x210405b802903b2 0xec3ab88190fd2 0x90403e805f054e)))) (q (q (q (w 0xa9429282130092 0x1b2428181108077 0x1ebc2ae848b10ba 0xa43d083b1048e) (w 0x9043ce87a5034a 0xec15285250036 0x17e10982650092 0x1f610e849d0521)) (q (w 0x84405f8d790ae9 0xa40c982650036 0x1f40af87a5034a 0xa94120805f040a) (w 0x17e01d82130092 0xec414980210165 0x91c014880b1082 0x1fa410287a5034a))) (q (q (w 0x149401d805f0f5a 0xa9400d82410426 0x5ec126403b8092 0x364411e4049813e) (w 0x17e01d801b0002 0x8c01f807700c9 0x136c13740658942 0xf2c10c832902d6)) (q (w 0x1d410082290d4e 0x194250851f1656 0x87400d8001047a 0x90401d805f0942) (w 0x1de18e800280bf 0x78c0b58219056d 0x2bc08d84cd078e 0x8f46c884a1004e))))) (q (q (q (q (w 0x66a03ec01b0002 0x411e8d9100ca 0x2be120803b0036 0xa8415181a30131) (w 0x2694476886d0092 0x12ba04cc26104ba 0x2ebc0f580b386ba 0x1f408d83c70062)) (q (w 0x2bc0018277004e 0x8f402f8d9100ca 0x904250801b0002 0x81418a40018076) (w 0x12ec4e080278d9e 0x36c04e83cf12aa 0x40a1802914e2 0x255448940318482))) (q (q (w 0x7e2018ca710062 0xa04655403b94e6 0x319c20b80dd040a 0x401d805f995e) (w 0x1cdc701874680fb 0x32bc3038c66815f 0x2de00083cf14e6 0xa400d85150d91)) (q (w 0x1d14368829c817f 0x37434a862b1002 0x1e7c30a88ed057a 0x2fc1028cef052e) (w 0x2740578221016e 0x1374120807d0052 0x4111859d0b12 0xa3400c40af8472)))) (q (q (q (w 0x29cc01d83cf0052 0x2bc388871b1226 0x40da80db0062 0x1b3a00cc2410036) (w 0x2741e789550976 0xf3c36040318002 0x50c53880290062 0x2fa018c2410002)) (q (w 0xa405b8a090c0e 0x1f6120801b00fa 0x1b041e78a7318ed 0x98c018807d0e4a) (w 0x6606d80010032 0x40a018c1f90001 0x25d40ae8cdb068e 0x6dc4f080fb0b9e))) (q (q (w 0xc4283847506ba 0x90400d8001036a 0x2be1e7800080fb 0x255425d802718cd) (w 0x2bc1208029013a 0x36c00c807d19e6 0x211c652402790de 0xae4067887d084e)) (q (w 0x27842d9840106fe 0x105c0fc83270a0e 0x25fa057c0010af2 0x2c4c18782050ab6) (w 0x7e4512837f18ce 0x4284817d09ea 0x105c65540cf893a 0x40c1a0805e81f7)))))) (q (q (q (q (q (w 0x98c07d405f8002 0x5f40fc80cf144a 0x4057805f19b6 0x183c24385e480bf) (w 0x1e8405f83b1079e 0x1792057c5790052 0x134430386f90802 0xdac583825b0b36)) (q (w 0x2742bc80af040a 0x64013805f0052 0x6c00081b501b6 0x381c5ed40af8482) (w 0x5e3d080170762 0xa442986631bfe 0x5f428484f506a2 0x36c013801900be))) (q (q (w 0x2fe120801b036a 0x5c32f88fb0161 0x2f6c37a40178f42 0x2a2067ca2506fe) (w 0x33c1e78a090762 0x147400b820506d6 0x13d41a880bf087e 0xa404e850902fa)) (q (w 0x36c00c802700be 0x90400d8001036a 0x2a61d8839e802f 0x2fe12080290f42) (w 0x1d1415e82bb0861 0x82c14b86151002 0x137405f820519de 0xa404e859d0b12)))) (q (q (q (w 0xcd40c6824100be 0x194a067c0010206 0x156c05f8565040a 0xcd4067825b0b36) (w 0x5c66d84d30206 0x6d402f8029015e 0x36c120801b0002 0x5e0138019093a)) (q (w 0x27841bf887d1225 0x244a02fc1f90a0e 0x244a057c1030682 0x336c0be81f9144a) (w 0x16ca02fc05f015e 0x15e417483cf0a0e 0x2fe5468102815f 0xbac2408b7709e9))) (q (q (w 0x2fc66d850902fa 0x37e45aa86c1015e 0x1a642e8865715b2 0xa402e83b10d36) (w 0x1c4438d820500be 0x36c00c8027002e 0x90400d8001036a 0x2b240e184c2802f)) (q (w 0xdc06084d10676 0x14743ee836303ae 0x6c1208001036a 0xa200cc017102a) (w 0x41208417016e 0x1ee42c182810daa 0x9e3d182050036 0xa0436a84170001))))) (q (q (q (q (w 0x81400d87b90b06 0x1474017405f8f46 0x127402f80290762 0x81400c87ff004e) (w 0x5c3d1871d102a 0x90400d81b509ba 0xb2200bc0011586 0x2ebc13940198036)) (q (w 0x141c23a835d0b6e 0x17e2698bc8804f 0x2cac03a80e10ce1 0x9c01880f70a3e) (w 0x2caa013c0171b22 0x21a018cd910076 0x201c1e786dd0ff2 0x7dc283851f0f52))) (q (q (w 0x90401480190002 0x134408488ae8077 0x262c0f184f106fe 0x5bc0b48509076a) (w 0x364412080310076 0xc60138001002e 0x1d449b81350649 0xee6c8851f1656)) (q (w 0x141c5128aab0359 0x195c5aa86dd079e 0x201c1d88ccd0d32 0x127428f8b2b0f52) (w 0x46c8803b0052 0x90400b80270062 0x10dc06f8372810f 0x1c045ed844d1c22)))) (q (q (q (w 0x186c56c80490466 0xec4666869b0d32 0x1d443d48467100e 0xa4043851f0a4a) (w 0x9c018849d0076 0x5c6c884dd0482 0x2b0c00b8d91167e 0x134405340178002)) (q (w 0x278411185f8804f 0x141c23f88ad03ee 0x9c0f14031818e 0xc40b48239076a) (w 0x278428380c6804f 0x1f407382ec8063 0x31c5af89ff0c06 0xc412080270036))) (q (q (w 0xee000801708da 0xec4ba835d018d 0xee000801708da 0x336c018847f018d) (w 0x406380168063 0x420780168093 0x40c19a856480fb 0x1a6432b801b036a)) (q (w 0x16c42ad80290a9a 0xec024847f0a0e 0x90400b8027093a 0x180c17681730002) (w 0xc4024847f02d6 0x6c1208001004e 0x3592013c07d002e 0x32bc6338d910b2e))))))) (q (q (q (q (q (q (w 0xd6420780291656 0x2c4c4ba82b90ab6 0x12423f860317b6 0x5c01d8027005a) (w 0x1da200bc0010482 0x10a45b1402784b6 0x9c1e783e10242 0x244c0fc8029013a)) (q (w 0xcd4021857b18ce 0x6ec2fc84c5176a 0x14640fb8d910446 0x41208161195a) (w 0x7e46e54027802e 0x9e000802700d2 0x26fc0f4822702b1 0x17c408f8a9303e2))) (q (q (w 0x9c2e9835d115a 0x9f43884027802e 0xd8c0d684f48063 0x3ac13d403b806a) (w 0x1c44421810d0c56 0xc600d87990062 0x32aa01dc03b1655 0x2464489821b079e)) (q (w 0x36444aa8d4918ce 0xec00080170036 0x27ba024c0170a32 0x13a45118441019a) (w 0x1240fc84cb0cc2 0x12600d8001004e 0xd7427a81c10735 0x86c07d407d8092)))) (q (q (q (w 0x352463389191226 0x5c000801b1b22 0xa6c422852e810f 0x319c4898205013a) (w 0x10423b8d911a92 0x90403e80870052 0x25ea020c049002e 0x319c48c82050582)) (q (w 0xeac22480cb1a92 0x22045f68385181e 0x127400b801b0082 0x9e024835d004e) (w 0x303c595403b8076 0x124013803b1102 0x2d441fe819c804f 0x242c5d1822b158e))) (q (q (w 0xd7401385ff14b6 0x6c0248327065a 0xd3c3d040278002 0x5c39a87a30f5e) (w 0x10614487c68077 0x1cac4068d5f1aed 0x5c00d804118a6 0x904014803b040a)) (q (w 0x5c65681a11b22 0x2032024c027071a 0x1c6a03ec72b0b1a 0xb0412080291442) (w 0x21c125805c810f 0x1f416082410052 0x90401484dd0082 0x364402ec49d040a))))) (q (q (q (q (w 0xec00b801b0092 0xe34120802906a2 0xe34138403b804e 0x1ebc3d184530e6a) (w 0x7e401487a1002e 0x172024c2410002 0xec277804901a6 0x9c000801b03f2)) (q (w 0xee1c680170a32 0x12dc024c0dd18a1 0x352448c891309ee 0x270400d8caf15ee) (w 0xec0138d91002e 0x2034275871a8077 0x17419a80a880bb 0x2fe4014804117ee))) (q (q (w 0x263c44d82410036 0x17600b80270076 0x34a043c0871019 0x275401d805d06b2) (w 0x20ec11788068077 0x54402ec51f0f82 0x2be00b80a98036 0xb041028099012d)) (q (w 0x24dc02680f4812f 0x20ec40380970052 0x1d4441087c100ea 0x2cfc05788990a3e) (w 0x5c26e82410036 0x9c01d8b2b009b 0x5c1e782088077 0xec50b87d9004e)))) (q (q (q (w 0x166453b40998002 0x190c0ba807d0516 0x137400d80410bee 0xe342948027002e) (w 0x450b80290fb2 0x26410282410076 0x105c10640af9b22 0x6c3cc87af0f46)) (q (w 0x2dc1f18028816f 0x1e8c3d787a10f3a 0x401380170482 0x16b433a40b7815e) (w 0x1ee43e387b70f66 0x324a05fc01b0e26 0x12ea060c017015e 0x1b4c20b802917f6))) (q (q (w 0x90438d87db0436 0x33e2298a76819b 0xa1436a84170051 0x334067871d0436) (w 0x5c12080bf0182 0x2bc000803b004e 0x2be6c880b7040a 0x8b205bc1550f8d)) (q (w 0x2fe3dc87b71c0a 0x1b4c36b86c3012d 0xf3c05b80bf0526 0x1f6404c8029040a) (w 0x1374120801b142e 0x401d8027002e 0x5c1f54097815e 0x29da04cc097015e)))))) (q (q (q (q (q (w 0x2b9c29287dd1a3e 0x6c04b809912b2 0xec01380170002 0x3ac3784027815e) (w 0x514102810d0356 0x6c3cc87b90f8e 0xd8c0eb8165002e 0xc201dc035004e)) (q (w 0xdac3834031802e 0x1cac086809d01d6 0xec0188205173a 0x59401b8029089a) (w 0x75c27d81f91b22 0xd41b184f50a16 0x5f400b80010482 0x24c0004031804e))) (q (q (w 0xa46c88040806f 0x90400d8799006e 0xb3201dc031002e 0x5d406e809d0c72) (w 0x203403e872b0762 0x21a020c2051056 0x9040148205050a 0xa4020886f00fb)) (q (w 0x226c26e803b0482 0x5c0188037071a 0x206c03e871c8083 0xec01880170082) (w 0xc66c880371136 0x744018804f0099 0x7444ea80270002 0x31a013c0270002)))) (q (q (q (w 0x1b22018c40f06f6 0x1e6400082630846 0xd546ee40378036 0x1e6404e803706b6) (w 0xa401880170036 0x9040008027081e 0x116406440378532 0x4141d8802f08ae)) (q (w 0x1eec3e387b70e26 0xe3400b84dd0036 0x9c018840f0052 0xbe10282410002) (w 0x20ac40681e70e55 0x5c2c484dd0eb6 0xbc00080270062 0xd5437c403b806e))) (q (q (w 0x106142829b0da6 0xec41aa80210dc9 0xa4c020871b0d82 0x103c014802f0076) (w 0x90400080270062 0x866c88037040a 0x6c02e402f82a2 0x40138031002e)) (q (w 0x15201bc02f0042 0x81401b81730a3e 0xa400b8021005e 0x40138031081e) (w 0x9c000864b0482 0x8400d89188043 0x103c5af80c6805f 0x319a018c0270002))))) (q (q (q (q (w 0xb0402440378042 0xdc6578d491226 0xc40178021002e 0x5c01080f8802f) (w 0x5c3258000802f 0xefc5d24017804e 0x218c0e580428043 0x361400e803f0042)) (q (w 0x5840fe82530476 0x6400ec4a116e2 0x90400b800108d6 0x80c28f883a8033) (w 0x58444d801d0032 0x90400084a108d6 0x6600b84dd19d6 0x1284013c0b3193d))) (q (q (w 0x400c826903fa 0x213a017c241002e 0x2ec6578d490ad2 0x11ac00d8c63005e) (w 0x319c17c82410002 0x5c26e8ceb0032 0x8a200cc0191656 0x19428f8075124e)) (q (w 0x12842358161003a 0x6400b82410002 0x2cac6c88018803b 0x17c0134019803a) (w 0x64001840f02c2 0x90400084a108d6 0x2b40214019802e 0xf2004c0090042)))) (q (q (q (w 0x5c250801900f6 0x1e437f40018002 0x6c02340178db6 0x23d410340198002) (w 0x866c88cc8803b 0x6c0088d911299 0xc543fe40278002 0x58c49b8051129a)) (q (w 0x241a017c49f1246 0xe1c200801d0c0e 0x2dc44a6835306d6 0xbc014849f1246) (w 0x6435e8205004e 0x766c882410002 0xc601a806f0259 0xbc01bc4eb0051))) (q (q (w 0x741ea8241129a 0x402386bd040a 0x72200ecd910036 0xf3200ec01d0002) (w 0x2ccc08a83e700fe 0x8c44f5402f88f2 0x412089250252 0x435e403b803a)) (q (w 0x40e48026807b 0x11e6c887248083 0x1261d4800108c1 0x24dc2fa801503c9) (w 0x566c887250656 0x79454d8b4f1549 0x1362b5806f08f2 0x1c94491801500e1)))))))) (q (q (q (q (q (q (q (w 0x10400080491b22 0x894380404f803a 0xa401e804f009a 0x6c3e08923002a) (w 0x40248d910e4a 0x724120801d0082 0x440a240158002 0x364439540498036)) (q (w 0x5400083d4809b 0x2340cf8906802b 0x1b6c607872304c6 0x248c20b81f904a2) (w 0x36c00a851b006e 0x904000803d0082 0xb0403388a6806f 0xdc6c88cea809f))) (q (q (w 0x19c201bc01d0a36 0x1bc01a81e512ee 0x114c11a40559246 0x15448385f51122) (w 0x10412084170052 0x36c01e80150582 0x1060008037105e 0xc402781710051)) (q (w 0x1b74131808d01e2 0xf400e82410082 0x4491801501b6 0x18ec01b8047006e) (w 0x5600081c90002 0xcd409080dd120d 0x253466d84490206 0x74c6c88c950216)))) (q (q (q (w 0x1e4c1c080b90292 0x31c01480a7039a 0x3644207841f0846 0x6c013803b0ad6) (w 0xf400e80010482 0x7ec2c8401d802a 0x90401486db02f2 0xd4c25c83d48063)) (q (w 0x2534120840f0052 0x5400c801d004e 0x7246c88001007a 0xcec02140158002) (w 0x1efc29180488033 0xa6200ec01b0002 0xfba013c01b0022 0x27c23183db01a2))) (q (q (w 0x1cc502857514aa 0x15c0c386e5057e 0x5401a82530c52 0xa438f87091992) (w 0x74000849f01aa 0x9c00d80110e52 0x143458640378482 0x24042b28b35066a)) (q (w 0xa401b830f0c56 0x3324394894f01aa 0x6c00882410e3a 0x424f8015003a) (w 0x54a01bcd91004e 0x143408886c1051a 0x744a780d5166a 0x9c000849f002a))))) (q (q (q (q (w 0x1ca41208cc9006e 0xde6c8801b0022 0xb464a82791901 0xf623c84e68077) (w 0x8842b3403b8076 0xf6c2318cbd034e 0x156c3378497089a 0xafc3ac8a550c62)) (q (w 0x1c7c479803b0dca 0x1c4438e8cc90e52 0x6c008859d0482 0x364401b8015003a) (w 0x14341f080448077 0x23e459a85730aaa 0x23cc40482791902 0x440168cc90e52))) (q (q (w 0xec01b801d0036 0x364400a82410002 0x6c00883c9006f 0x39c017403b8002) (w 0x1b6c15c88050272 0xa40488a0504e2 0x127c06280ed01aa 0x29e2017c74d0482)) (q (w 0xfe402181390116 0xcd419d802902f2 0x76c0e7819d187e 0x33d42678c6912ca) (w 0xbc01e8c9516a6 0x20cc4d3802d0482 0x1a441e3800e805f 0x3b44028b79006a)))) (q (q (q (w 0x19bc24b844d08aa 0x18ac318855b10da 0x1bfc15f875914aa 0x1e9c4d38833005e) (w 0x148c308896f0a4a 0x7400a80010036 0xc2007c03b006e 0x240442b850d0186)) (q (w 0x18ac317863711da 0x21d4432813b002e 0x99429186110f4e 0x3c01d8037003a) (w 0x20ca007c0150002 0x401b800f0a46 0x285c1958184801f 0x308412d8d4a802f))) (q (q (w 0x12fc1ec81770af2 0x132c016849f0446 0x24415a87f0805f 0x37d436940378d92) (w 0xdc01785330c32 0x32dc28681f90052 0x96c14382670882 0x15e411b8d4b0696)) (q (w 0x8fc0bb833507b2 0x127c25f821f097a 0x132c01680010482 0x32017c015001e) (w 0x54007802f0036 0xc9c2208af8801b 0x1e9c50e8710801f 0xbe000801b0022)))))) (q (q (q (q (q (w 0x5dc46788e1097d 0x21b442b8c210542 0x229c315862f11da 0x424f801b0022) (w 0x224a01bc2c1040a 0xdc664826504a2 0x400d80110482 0x261c1be8062806f)) (q (w 0x233c2ae8c031352 0xa84015813f029e 0x25f44878c2113c6 0x18b404f88ed10da) (w 0x445387850c56 0xb04102801b0022 0x13401b80290042 0x6c008800d0482))) (q (q (w 0x1072010c02f003a 0x148c41a8833134e 0x6c00e802f0042 0x13200ec00d0002) (w 0xae00d8011001a 0x2a1c19a81ef0739 0xa41bc844d00c2 0x1c6c3728089092e)) (q (w 0x2a7c47688570cde 0x18ac3178631012a 0x1c7c38e894f114e 0x41208cc90e52) (w 0xb0400e801b0022 0x364402480270056 0x2a1c5bc8166804f 0x201437f844d006a)))) (q (q (q (w 0x19bc04a8a9f092e 0x20d41ca89a70c62 0x25bc12b87bf0f4e 0x90401385230c22) (w 0x6c008800d0002 0x131c087401d803a 0xe6c19a813d168e 0x1441ce80e5126e)) (q (w 0x3400086090e22 0x5400e801b0022 0x1b943f8829e804f 0xcd41a084e30052) (w 0x21b448088d5121e 0x18ac316871b03ea 0x1cac4a788a70066 0x332439487130e46))) (q (q (w 0x4400a800d0482 0x84000801d0036 0x52010cd91004e 0x1e9c00d87bf0326) (w 0x9e0068001106a 0xae035834103e9 0x126c08883850c6d 0x9c0158031027a)) (q (w 0x18bc476890110ae 0x1c8c41989a70c56 0x148c30887bf072a 0x6c00882410042) (w 0x54000800d003a 0x2d1c48f839a803b 0x234a010c4cb14b6 0x8462b402788ca))))) (q (q (q (q (w 0x74000800d093e 0x315a015c241002a 0x1a3a017c15d02ae 0x135c58b83d901fa) (w 0xac018c4cb03a2 0x74000800d142e 0x105c4fa402b802a 0x7424f821b1b96)) (q (w 0x253c0068c01002a 0x4304801b1bd2 0xcc0c580308067 0x363430480cf1bd6) (w 0x6c0158c011bd2 0x7400680150002 0x36fc0da402b9b22 0x119401a86ff150e))) (q (q (w 0x29dc24f8805089a 0x1efc3d38835019e 0x148c308896f043e 0x4120801b0056) (w 0xae00a801d001a 0x96c319812115d5 0x2146a586590196 0x5742b7823707f2)) (q (w 0x34c02583d91372 0x74400d84d70492 0x18d46678a170052 0x234424d839b0846) (w 0x2d1c1cb83350a72 0x8462b849f0996 0x54120800d0056 0x261a018c001003a)))) (q (q (q (w 0x352c16082630ab6 0xc4c3df87a70db6 0x127c0188523039e 0x8427d842318ae) (w 0x6c0e885390cc2 0x132c000800d0482 0xc60158015003a 0xce24f840f1b95)) (q (w 0xfdc2d183d704d9 0x18ac3168901121e 0x27d404882c1135a 0x108c11084fb0052) (w 0x9543308371081e 0x74420c85390086 0x30046f486090066 0xac47780310c22))) (q (q (w 0x3400e85890996 0x6c1208001002a 0x202006caad0003 0x766cb80158002) (w 0x1c3a015c1910da5 0x4411e8001038a 0x64c39540318036 0x8f428f87250062)) (q (w 0x7439487110e26 0x741e4801b0022 0x72008c01b0022 0x43c880318a3e) (w 0x5417f80108067 0xde098801c802b 0xee01a80531591 0x7e449b818f1449))))))) (q (q (q (q (q (q (w 0xdc00d834c807b 0x1160a8801c8083 0x11e36e808f1ab1 0x11c1e78507065d) (w 0xc439288070762 0xf40a68041008a 0xdc041801d0076 0x147c2ed403b802a)) (q (w 0xdc041801d006a 0x22cc4034045802a 0xec01888151076 0x331c44d8041008a) (w 0x56c3534031803a 0x262c1ac836703f2 0x2afc5b88ac10012 0x7401884a104ee))) (q (q (w 0x2600a80370106 0xdc0418363003d 0xec054401f802a 0xc004801f003a) (w 0x22fa004c009003e 0x154a00fc215078e 0xd400f815d02b6 0x65a00fc56b0106)) (q (w 0x10242d581d3096a 0x280c45f8abb049e 0x7e2b582d7003e 0x2600e80090391) (w 0x127c62b8abf0245 0xc62658bd51586 0xee00e85230f4d 0x333c1ec82370109)))) (q (q (q (w 0x119437f80eb03a2 0x25bc3df883514ee 0x55c485803b0a46 0x127c62b8abf16e2) (w 0x132c0418069006a 0xdc004801d0062 0x1142020c01b002a 0x1160a687a31a06)) (q (w 0x11e3e3838f0505 0x285c0a685290265 0xb040154049802a 0x11402380490a22) (w 0x285c0a686850fb2 0x5401b80090062 0x2012015c0410036 0xee01d85230a7a))) (q (q (w 0x6c01880410056 0x2400e8037002a 0x1060f082de8057 0x15542b681371529) (w 0xbc23d8215078e 0x2af2017c083006a 0x7c2d5877907c2 0x7e0178a170996)) (q (w 0xdc017801b0076 0x5400e802b03be 0x2d1c1cd402b8012 0x16640348722806b) (w 0xc43958a770a46 0x33c39540318e26 0x8f4017801f0e36 0x1c44389871d0062))))) (q (q (q (q (w 0xdc00a801b0056 0x6ba00fc009003a 0x192c52d849f1ae2 0x7401b801b03a2) (w 0xae004801f002a 0xb5c0298d5101fd 0xf6453f827f0302 0x108c06383810736)) (q (w 0x285c0e886610fda 0xdc041801b0056 0x2400f8015003a 0x3200fc2ff0013) (w 0x1e1a006c00905fe 0x1043cb80cf00d2 0x1df400d877f002a 0x43c483c50002))) (q (q (w 0x3600f800d003a 0xbfc00fc51f0f21 0xae004801d0002 0x1b1424d812f0069) (w 0x192c20c80430882 0x3420f802b0996 0xca004c009002a 0x360048b2b1b2e)) (q (w 0x1c5a00ac5250f05 0x24642402b8a4a 0x22e4308402f8036 0x2400e800d0996) (w 0x41c51140318022 0x328c22681171b96 0x1e0c3ee87eb14ee 0xc4308826b0a4a)))) (q (q (q (w 0x6c00e8ae7005e 0x3400880090002 0x6c051801c8037 0x6e008800d0012) (w 0x127a017c011081e 0x240178dcb0296 0x6c00680110996 0xf643f68080805f)) (q (w 0x340e8800109ae 0x9412c40318022 0x352c0ca819d0a96 0x4c43f6842b07b2) (w 0x14e42078bc90062 0x2400d802f03a2 0x3600680110996 0x72008c1d117e1))) (q (q (w 0x2400687170a4a 0x742928df2801b 0x600680090002 0x263dc8bbf0f8d) (w 0x2006c2ef0001 0x6c4000401b841e 0x960dc8000803b 0x2017c8a10001)) (q (w 0xb74000403181de 0xd617b80008067 0x201bc1bf0001 0xac4000403b85f6) (w 0x11615980008083 0x2023c2a90001 0x232c0004049918e 0x1365e380008097)))))) (q (q (q (q (q (w 0x2027cbf30001 0x325c0004051855a 0x156506800080a7 0x202bc2170001) (w 0x464000405d8ebe 0x1860e480368003 0x257404e82450051 0x148c30887bf134e)) (q (w 0xdc030821f001a 0xf1401b83c9093e 0x91c01b4063806e 0xb45f8800d00cb) (w 0x147c01b406780c6 0x19c038c72500d7 0x1bd4019857c80cf 0x1f6c315884311fe))) (q (q (w 0x259c292800d0b0e 0x19840318067006e 0xdc59580630a02 0xf40248ade8067) (w 0xf601b893703f2 0x34024c2c9006d 0xf3a03acac300e7 0x376c36e80e919e6)) (q (w 0x2ee42f488fb0a3e 0x1d4014809d006e 0x19c031803d1586 0x5fc0a0403d8066) (w 0x18c3d2803d001a 0xc1203ac0330682 0x1b403a80798a3e 0xcc0338063006e)))) (q (q (q (w 0x194039406d807a 0x19601e8063001a 0xf40198079006d 0xaaa019c06500ce) (w 0xcc0068bb91086 0xf4036802900ca 0xce031803700ce 0x18c0358ac30f21)) (q (w 0x91c3c8403d8066 0x18c006803700d6 0xda019c033007a 0x376c071403d9656) (w 0x402031c0370a4a 0x2c43ed40658996 0x14946ed86cf00ca 0x2745dc85e911f6))) (q (q (w 0x344ac80630052 0x344ac4063806e 0x1f846b34065806e 0xc9c1ae86b50892) (w 0x1f72033c7eb0156 0x23fc37a835507e2 0x1fa44f680670fb6 0x215453781250196)) (q (w 0x3274244808d0d9e 0xdc03180650a4a 0xdc015803d0066 0x18e30880368057) (w 0xc4381402b8056 0x18ac074806f055e 0x2ee42f4884311f6 0xc140498029013a))))) (q (q (q (q (w 0x72401b851f0f82 0x34019802b006e 0x2344c9805a80cb 0x203440d884104c6) (w 0x1d6c41582cb0f8e 0x4ac35d86e080b7 0x25e44ae808d182a 0x16c5fb80ab0282)) (q (w 0x30bc3d28341142e 0x16e019802b00ca 0x1edc4ae83cf1411 0x2743ec80690162) (w 0x19e5dc85e911f6 0x1b63e383891081 0x2692004c0090de1 0x244ae864f05a2))) (q (q (w 0x69461680d900da 0x19a42f4809d06c6 0xa40338bb91086 0x2ee42f48067037a) (w 0x19402d8029013a 0x2600680330056 0x148c3df89a712b9 0x274032821f00b7)) (q (w 0x2424f82450052 0x4a033c0370056 0x6a441940138a46 0x51c4088523016a) (w 0xcc10f801311de 0x2424f82450052 0x19403380370056 0x20144c686fe80cb)))) (q (q (q (w 0x179c291892d106a 0x194009811d1772 0x127c122802900ce 0xac01980370012) (w 0x3ca009c0710013 0x215c5d3886705a6 0x164372866d08ca 0x1c744cf872901b2)) (q (w 0xd8c0d28069185a 0x1cac38f87090056 0x4c29480090066 0x1ca4664886680b3) (w 0x3438e8599133e 0xac01987a5142e 0x19602c80130012 0xe3438e859904e1))) (q (q (w 0x1c6401987090056 0x2402c871b00ca 0x13ec16889868057 0x1ca43898cc910ba) (w 0x10840d988ba80cf 0x1b041aa86e500ce 0x192c4cf87291292 0x1c6c03287190056)) (q (w 0xcc395801300b2 0xdc00483c90012 0x2601d80350102 0x128401f80570179) (w 0xae19a89468027 0xdc250823d03da 0x4a019c0290012 0x5b40ea40138046))))))))) (q (q (q (q (q (q (w 0x1da02cc03d0012 0x372c01e40658012 0x19e00480130942 0xda034c3b918c5) (w 0x133c46b406d92b2 0x1c3418f8329000e 0x1e4fe84a100aa 0x19c4cc803300d2)) (q (w 0xa34014823d00b2 0x77202cc0090026 0x17c1378c9f09a2 0xc250803707e6) (w 0x257403640678012 0x2664034c009047a 0x4c146805900ce 0xdc30880350012))) (q (q (w 0x134c46b40138076 0x745e985f9064e 0x7b200ec4a10096 0x221419d8bb50306) (w 0x12845cd8b0500a6 0x12e0048035006e 0xbc2048345038d 0x12c0278c2900a6)) (q (w 0x4c025c0090942 0xda029c061009f 0x257412b4059923a 0xf04533808b00cf) (w 0x1645858009006e 0x285c4cc804f19c6 0x1b60098053006a 0x20243c681db06dd)))) (q (q (q (w 0xd0443e824300da 0x14c009804f006e 0x1345db840880db 0xd401489fd117e) (w 0x2435c856b1a96 0xd4036828d0022 0x13c02c401180a6 0x2664146803700ce)) (q (w 0x2401a806d0022 0xdc12f81c88023 0x1360048013006a 0x44a027c4a102c1) (w 0x8f4024801f0a3e 0xd4026828d006e 0x7e01b81c90012 0x132c010802b0985))) (q (q (w 0x77c01a8a170052 0x285c14682570012 0x4c01a8037003e 0x1f02008c0110012) (w 0x148c28f87bf03be 0x7e0048013006e 0xbc0f68b050031 0x660048035006e)) (q (w 0x1b6400d81990811 0x141a286a710c2 0xa543c740058032 0x2401a825f0db6) (w 0x26641dc80370a46 0x7c00980350022 0x46004803704ae 0x4e0048257006d))))) (q (q (q (q (w 0x46006803b0021 0x6651880451609 0x10a00dc04b0079 0x6401b85d30136) (w 0x275200cc0090942 0xd400c801b009e 0x1c019401b8012 0x1e0148009047a)) (q (w 0x9ba00fc4170021 0x7402f88ad0312 0x155c2b6801f006e 0x76004846b0942) (w 0x15641d5839f00b9 0x22b41cb8041066a 0x2dc42dc80430702 0x15b400f8029003a))) (q (q (w 0x6c11e84a10aae 0x147c000401d8012 0x1a2000c009006e 0x1e4466c809d060a) (w 0x124000802900d6 0x2411e801d006e 0x12c0ea4001806a 0x76000801b0012)) (q (w 0x86000800901ad 0x1f743f58d1f0b41 0x93430a890f0a4a 0x13ec2678c8902ee) (w 0x24a42ad800b03fe 0x94523831f0ab2 0x22c0f68c330806 0xdc01f802300ae)))) (q (q (q (w 0x2e00484a100aa 0x2c014809d000d 0x8400e80010036 0x12003c037002a) (w 0x1c1228b571852 0x2401b84a100aa 0xd400980010036 0x2caa002c0650003)) (q (w 0x2401b8019009e 0x40048003000a 0x3c1e74001806a 0x132c00880090ad6) (w 0xdc000891c8007 0x243e18364800b 0x255c01340078062 0xdc29183130dfe))) (q (q (w 0x1844b780030012 0x7cc1e74003806e 0xa430880310022 0x1401b8003000e) (w 0xf1401b40038002 0xe0008003000b 0x20b2003c00100c1 0x15ac00b802d051e)) (q (w 0x4400484cb01fa 0x25bc6768b6e8017 0x2c00f80290a46 0xc0008037000e) (w 0xdc12b8001000a 0xcc424240038012 0x160048045008e 0x1212005c1db0155)))))) (q (q (q (w 0x144d8855500a2 0x16a002c0090782 0x56014800f813a 0xc0008037000a) (w 0x40314005800e 0x440058036802f 0x14003800909fa 0xc0008037002a)) (q (w 0x1601b8001078a 0x5400880a1002d 0xf140018001006e 0x21da003c001006e) (w 0x25bc291880519da 0xd440528a670756 0xd0420583970072 0x1c0088037002e))) (q (q (w 0xdc00a8001000a 0xdc1e280010006 0xe01a80130002 0x1600184230021) (w 0xa4291800f0f1d 0xc2088010800f 0x401b8005000e 0x3401d80350026)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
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
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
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
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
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
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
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
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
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
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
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
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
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
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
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
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h55 h59 h61 h95 h97 h108 h115 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u44 := (R u108 Z2223 108)
  have u51 := (R u115 Z2594 115)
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
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2574519 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4125,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1236,(R u108 Z2205 108),Z3524⟩,⟨Z488,Z1430,Z2370,Z3799⟩,⟨Z678,(R u127 (R u95 Z1599 95) 127),Z2781,Z3957⟩,⟨(R u115 Z952 115),(R u98 Z1937 98),Z3013,Z4036⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4145,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1288,(R u108 Z2267 108),Z3593⟩,⟨Z539,(R (R Z1469 u31 31) u61 61),(R u115 Z2525 115),Z3854⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u34 (R u1 Z1668 1) 34),(R u63 (R u55 Z2820 55) 63),Z3974⟩,⟨Z1023,(R u40 Z2019 40),(R (R Z3198 u61 61) u64 64),Z4055⟩⟩,⟨⟨⟨Z281,Z4167,Z281,Z281⟩,Z1341,Z2320,Z3641⟩,⟨Z562,Z1504,(R (R u115 Z2643 115) u119 119),Z3919⟩,⟨Z815,(R u115 Z1789 115),(R (R Z2933 u59 59) u61 61),Z3995⟩,⟨(R u18 Z1083 18),Z2102,Z3321,Z4075⟩⟩,⟨⟨(R u1 Z421 1),Z1399,Z2343,Z3739⟩,⟨Z638,Z1539,(R u55 Z2704 55),Z3938⟩,⟨(R u18 (R Z900 u2 2) 18),Z1888,Z2971,Z4018⟩,⟨Z1158,(R u108 (R u98 Z2145 98) 108),Z3452,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4130,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1259,(R u108 Z2252 108),Z3540⟩,⟨Z498,Z1437,Z2376,Z3816⟩,⟨Z699,(R (R (R Z1628 u24 24) u31 31) u64 64),Z2788,Z3961⟩,⟨(R u115 Z963 115),(R u98 Z1950 98),Z3071,Z4041⟩⟩,⟨⟨⟨Z194,Z4150,Z194,Z194⟩,(R u18 Z1297 18),(R u108 Z2271 108),Z3613⟩,⟨Z544,(R u95 Z1474 95),(R u34 (R u18 Z2560 18) 34),Z3861⟩,⟨(R (R (R Z750 u7 7) u31 31) u47 47),(R u98 Z1736 98),Z2859,Z3979⟩,⟨Z1038,(R u40 (R u8 Z2031 8) 40),Z3220,Z4061⟩⟩,⟨⟨Z341,(R (R Z1364 u31 31) u59 59),(R (R Z2326 u111 111) u125 125),Z3651⟩,⟨(R Z612 u68 68),Z1510,(R (R Z2670 u36 36) u51 51),Z3924⟩,⟨(R Z824 u72 72),(R Z1794 u97 97),Z2946,Z4000⟩,⟨(R u82 Z1108 82),(R Z2111 u97 97),Z3328,Z4079⟩⟩,⟨⟨(R u65 Z440 65),Z1403,Z2356,Z3758⟩,⟨Z650,Z1545,Z2732,Z3942⟩,⟨(R u82 Z906 82),Z1898,Z2991,Z4023⟩,⟨(R u95 Z1166 95),(R u108 (R u98 Z2154 98) 108),Z3463,Z4112⟩⟩⟩,⟨⟨⟨⟨Z88,Z4134,Z88,Z88⟩,Z1271,(R u108 Z2256 108),Z3561⟩,⟨Z522,Z1441,Z2380,Z3824⟩,⟨Z718,(R u95 Z1634 95),Z2795,Z3965⟩,⟨(R u18 Z974 18),(R u55 (R u40 Z1964 40) 55),(R (R (R Z3096 u44 44) u59 59) u64 64),Z4046⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4159,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1319 82),(R u108 Z2275 108),Z3618⟩,⟨Z548,(R u95 Z1484 95),(R u98 (R u82 Z2586 82) 98),Z3868⟩,⟨Z761,(R u98 Z1742 98),(R (R (R Z2906 u104 104) u119 119) u128 128),Z3983⟩,⟨Z1058,Z2076,(R (R Z3224 u125 125) u128 128),Z4065⟩⟩,⟨⟨Z346,(R u95 Z1372 95),Z2331,Z3716⟩,⟨Z626,Z1516,(R u115 Z2681 115),Z3929⟩,⟨(R u18 (R u1 Z836 1) 18),Z1852,(R (R Z2959 u123 123) u125 125),Z4009⟩,⟨(R u82 Z1115 82),(R Z2116 u97 97),Z3339,Z4093⟩⟩,⟨⟨(R u65 Z447 65),Z1411,Z2361,Z3763⟩,⟨Z656,(R u127 (R u95 Z1586 95) 127),(R (R Z2748 u119 119) u125 125),Z3946⟩,⟨(R u82 Z912 82),Z1905,Z2997,Z4027⟩,⟨(R Z1178 u119 119),(R u98 Z2163 98),Z3489,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4139,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1282,(R u108 Z2261 108),Z3578⟩,⟨Z529,Z1452,(R u108 Z2474 108),Z3840⟩,⟨Z722,Z1644,Z2805,Z3970⟩,⟨(R u82 Z1000 82),(R (R Z2006 u104 104) u111 111),(R u108 Z3117 108),Z4050⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4163,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1329 82),(R (R Z2299 u47 47) u61 61),Z3633⟩,⟨Z557,Z1500,(R u115 Z2630 115),Z3876⟩,⟨Z804,Z1777,(R (R (R Z2910 u104 104) u119 119) u128 128),Z3987⟩,⟨Z1069,Z2093,(R Z3229 u128 128),Z4070⟩⟩,⟨⟨(R u1 Z411 1),(R Z1391 u123 123),Z2337,Z3724⟩,⟨Z632,Z1533,Z2692,Z3933⟩,⟨(R u82 (R u65 Z862 65) 82),Z1881,(R (R Z2964 u123 123) u125 125),Z4014⟩,⟨(R u55 Z1142 55),(R u34 Z2126 34),Z3432,Z4103⟩⟩,⟨⟨Z455,Z1424,Z2365,Z3773⟩,⟨Z663,(R u127 (R u95 Z1594 95) 127),(R (R Z2752 u119 119) u125 125),Z3951⟩,⟨Z922,(R u40 (R u34 Z1916 34) 40),Z3004,Z4032⟩,⟨Z1223,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3496,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4126,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1247,Z2211,Z3525⟩,⟨Z489,Z1432,Z2371,Z3800⟩,⟨Z690,(R u95 Z1600 95),Z2782,Z3958⟩,⟨(R u115 Z953 115),(R u98 Z1938 98),Z3015,Z4038⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4146,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1290 18),(R u108 Z2268 108),Z3594⟩,⟨Z541,(R (R Z1470 u31 31) u61 61),(R Z2539 u97 97),Z3858⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 (R u1 Z1669 1) 34),(R u63 (R u55 Z2821 55) 63),Z3976⟩,⟨Z1025,(R u40 (R u8 Z2020 8) 40),(R (R Z3199 u61 61) u64 64),Z4056⟩⟩,⟨⟨Z282,Z1343,(R (R Z2323 u111 111) u125 125),Z3642⟩,⟨Z564,Z1507,(R (R (R u115 Z2645 115) u119 119) u123 123),Z3920⟩,⟨Z816,Z1790,(R (R Z2934 u59 59) u61 61),Z3996⟩,⟨(R u18 Z1094 18),Z2103,Z3324,Z4076⟩⟩,⟨⟨(R u1 Z424 1),Z1400,Z2344,Z3741⟩,⟨Z639,Z1540,Z2710,Z3939⟩,⟨(R u82 Z901 82),Z1892,Z2972,Z4019⟩,⟨(R u95 Z1160 95),(R u98 Z2148 98),Z3456,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4131,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1260,(R u108 Z2253 108),Z3543⟩,⟨Z512,Z1438,Z2377,Z3817⟩,⟨Z700,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2789,Z3962⟩,⟨Z964,(R Z1955 u104 104),(R (R (R Z3092 u44 44) u59 59) u64 64),Z4042⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4151,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1303 18),(R u108 Z2272 108),Z3614⟩,⟨Z545,(R u95 Z1475 95),(R u34 (R u18 Z2561 18) 34),Z3863⟩,⟨(R u95 Z753 95),(R u98 Z1737 98),(R u55 Z2860 55),Z3980⟩,⟨Z1043,Z2064,Z3221,Z4062⟩⟩,⟨⟨Z342,(R (R Z1366 u31 31) u59 59),(R (R Z2328 u111 111) u125 125),Z3670⟩,⟨Z618,Z1513,(R u115 Z2678 115),Z3925⟩,⟨(R Z827 u72 72),(R u108 (R u98 Z1827 98) 108),Z2947,Z4004⟩,⟨(R u82 Z1109 82),(R Z2112 u97 97),Z3333,Z4081⟩⟩,⟨⟨(R u65 Z441 65),Z1404,Z2357,Z3759⟩,⟨Z651,Z1546,Z2736,Z3943⟩,⟨(R u82 Z907 82),(R Z1900 u97 97),Z2992,Z4024⟩,⟨Z1167,(R u108 (R u98 Z2157 98) 108),Z3465,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4136,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,Z1274,(R u108 Z2257 108),Z3572⟩,⟨Z524,Z1443,Z2381,Z3833⟩,⟨Z719,(R u95 Z1635 95),Z2799,Z3966⟩,⟨(R u18 Z985 18),(R u55 Z1970 55),(R (R Z3097 u44 44) u64 64),Z4047⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4160,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1322 82),Z2276,Z3619⟩,⟨Z551,(R u95 Z1485 95),(R u98 (R u82 Z2587 82) 98),Z3873⟩,⟨(R u95 Z764 95),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2907 u119 119) u128 128),Z3984⟩,⟨Z1059,Z2086,(R (R Z3225 u125 125) u128 128),Z4067⟩⟩,⟨⟨(R Z347 u72 72),(R u95 Z1378 95),Z2332,Z3718⟩,⟨Z628,Z1520,(R u115 Z2682 115),Z3930⟩,⟨(R u18 (R u1 Z838 1) 18),Z1866,(R (R Z2960 u123 123) u125 125),Z4010⟩,⟨(R u82 Z1120 82),Z2117,Z3341,Z4095⟩⟩,⟨⟨(R u65 Z449 65),Z1412,Z2362,Z3764⟩,⟨Z657,(R u127 (R u95 Z1588 95) 127),(R Z2749 u119 119),Z3947⟩,⟨(R u82 Z914 82),(R u40 (R u34 Z1906 34) 40),Z2998,Z4029⟩,⟨Z1212,Z2170,Z3491,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4140,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1283,(R u108 Z2262 108),Z3579⟩,⟨Z530,Z1453,(R (R (R Z2485 u104 104) u111 111) u128 128),Z3841⟩,⟨Z723,(R Z1658 u128 128),(R u63 (R u55 Z2808 55) 63),Z3971⟩,⟨(R u82 Z1007 82),(R (R (R Z2008 u104 104) u111 111) u119 119),(R (R Z3119 u123 123) u128 128),Z4051⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4164,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1332 82),(R (R Z2300 u47 47) u61 61),Z3635⟩,⟨Z558,Z1501,(R u115 Z2636 115),Z3879⟩,⟨Z807,(R u115 Z1778 115),(R (R Z2911 u104 104) u128 128),Z3988⟩,⟨Z1070,Z2096,Z3317,Z4071⟩⟩,⟨⟨(R u1 Z414 1),Z1394,Z2339,Z3733⟩,⟨Z633,Z1535,Z2699,Z3935⟩,⟨(R u82 (R u65 Z864 65) 82),Z1882,Z2965,Z4015⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),(R u34 Z2134 34),Z3434,Z4104⟩⟩,⟨⟨Z459,Z1427,Z2367,Z3774⟩,⟨Z665,(R u127 (R u95 Z1595 95) 127),Z2753,Z3952⟩,⟨Z934,(R u40 (R u34 Z1917 34) 40),Z3007,Z4033⟩,⟨Z1226,(R (R Z2196 u47 47) u59 59),Z3498,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4128,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1248,(R (R Z2222 u111 111) u123 123),Z3536⟩,⟨Z491,Z1433,Z2374,Z3810⟩,⟨(R Z694 u16 16),Z1606,Z2783,Z3959⟩,⟨(R u115 Z961 115),(R u98 Z1948 98),Z3016,Z4039⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4148,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1293 18),(R u108 Z2269 108),Z3595⟩,⟨Z542,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3859⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R (R u34 (R Z1729 u2 2) 34) u36 36),(R u63 (R u55 Z2826 55) 63),Z3977⟩,⟨Z1032,(R u40 (R u8 Z2021 8) 40),(R (R Z3200 u61 61) u64 64),Z4058⟩⟩,⟨⟨(R (R Z294 u66 66) u72 72),Z1349,(R Z2324 u111 111),Z3644⟩,⟨(R (R Z588 u16 16) u44 44),Z1508,(R (R (R u115 Z2646 115) u119 119) u123 123),Z3922⟩,⟨Z819,(R u115 Z1791 115),(R (R Z2935 u59 59) u61 61),Z3997⟩,⟨(R u82 Z1103 82),Z2106,Z3325,Z4077⟩⟩,⟨⟨(R u1 Z426 1),Z1401,Z2345,Z3745⟩,⟨Z645,Z1541,(R u55 Z2713 55),Z3940⟩,⟨(R u82 Z902 82),Z1893,Z2989,Z4020⟩,⟨Z1161,(R u98 Z2151 98),Z3460,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1265,(R u108 Z2254 108),Z3553⟩,⟨Z518,Z1439,Z2378,Z3820⟩,⟨Z701,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2793,Z3963⟩,⟨Z970,Z1958,(R (R Z3093 u59 59) u64 64),Z4043⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4152,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1306 18),(R u108 Z2273 108),Z3615⟩,⟨Z546,(R u95 Z1476 95),(R u98 (R u82 Z2577 82) 98),Z3864⟩,⟨Z755,(R u98 Z1739 98),(R u55 (R u40 Z2865 40) 55),Z3981⟩,⟨Z1046,Z2067,Z3222,Z4063⟩⟩,⟨⟨Z344,(R (R Z1367 u31 31) u59 59),Z2329,Z3697⟩,⟨Z621,Z1514,(R u115 Z2679 115),Z3926⟩,⟨(R Z828 u72 72),(R u98 Z1828 98),Z2948,Z4007⟩,⟨(R u82 Z1113 82),(R Z2114 u97 97),Z3335,Z4083⟩⟩,⟨⟨(R u65 Z443 65),Z1406,Z2358,Z3760⟩,⟨Z653,Z1547,Z2745,Z3944⟩,⟨(R u82 Z909 82),(R Z1901 u97 97),Z2994,Z4025⟩,⟨(R u95 Z1169 95),(R u108 (R u98 Z2158 98) 108),Z3467,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4137,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,Z1277,(R u108 Z2258 108),Z3574⟩,⟨Z525,Z1445,Z2435,Z3835⟩,⟨Z720,(R u95 Z1637 95),Z2802,Z3967⟩,⟨(R u82 Z997 82),Z1997,(R u108 Z3111 108),Z4048⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4161,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1323 82),Z2283,Z3620⟩,⟨Z554,(R u95 Z1487 95),(R u115 Z2623 115),Z3874⟩,⟨(R u95 Z767 95),Z1746,(R (R Z2908 u104 104) u119 119),Z3985⟩,⟨Z1064,Z2089,(R (R Z3226 u125 125) u128 128),Z4068⟩⟩,⟨⟨Z352,Z1381,Z2333,Z3719⟩,⟨Z630,Z1529,Z2690,Z3931⟩,⟨(R u18 (R u1 Z840 1) 18),Z1875,(R (R Z2961 u123 123) u125 125),Z4012⟩,⟨(R u82 Z1121 82),(R u34 Z2122 34),Z3412,Z4099⟩⟩,⟨⟨(R u65 Z450 65),Z1413,Z2363,Z3765⟩,⟨Z658,(R u127 (R u95 Z1589 95) 127),(R (R Z2750 u119 119) u125 125),Z3949⟩,⟨(R u82 (R Z916 u66 66) 82),(R u34 Z1910 34),Z3001,Z4030⟩,⟨Z1215,(R (R (R Z2191 u44 44) u47 47) u59 59),Z3493,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4143,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1286,(R u108 Z2265 108),Z3589⟩,⟨Z531,Z1455,Z2488,Z3848⟩,⟨Z724,(R u34 (R u1 Z1663 1) 34),(R u63 (R u55 Z2814 55) 63),Z3972⟩,⟨(R u82 Z1009 82),(R (R (R Z2009 u104 104) u111 111) u119 119),Z3177,Z4053⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4165,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1334 82),(R (R Z2302 u47 47) u61 61),Z3637⟩,⟨Z559,Z1502,(R (R (R u115 Z2641 115) u119 119) u123 123),Z3881⟩,⟨Z810,(R u115 Z1780 115),Z2912,Z3993⟩,⟨Z1074,Z2097,Z3318,Z4072⟩⟩,⟨⟨(R u1 Z417 1),Z1395,Z2341,Z3735⟩,⟨Z634,Z1536,Z2700,Z3936⟩,⟨(R u82 (R u65 Z866 65) 82),Z1886,Z2966,Z4016⟩,⟨Z1156,(R u34 Z2135 34),Z3437,Z4105⟩⟩,⟨⟨(R Z484 u2 2),Z1428,Z2368,Z3793⟩,⟨Z670,(R u127 (R u95 Z1597 95) 127),Z2767,Z3954⟩,⟨(R Z940 u51 51),(R u34 Z1922 34),Z3010,Z4034⟩,⟨(R Z1229 u72 72),(R u108 Z2198 108),Z3500,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4129,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1256,(R u108 Z2250 108),Z3539⟩,⟨Z497,Z1436,Z2375,Z3813⟩,⟨(R (R Z695 u6 6) u16 16),(R (R (R Z1627 u16 16) u24 24) u31 31),Z2787,Z3960⟩,⟨(R u115 Z962 115),(R u98 Z1949 98),Z3017,Z4040⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4149,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1296 18),(R u108 Z2270 108),Z3596⟩,⟨Z543,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3860⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1735 98),(R u55 (R Z2829 u51 51) 55),Z3978⟩,⟨Z1037,(R u40 (R u8 Z2026 8) 40),(R (R Z3201 u61 61) u64 64),Z4060⟩⟩,⟨⟨(R (R Z296 u66 66) u72 72),(R (R Z1363 u31 31) u59 59),(R (R Z2325 u111 111) u125 125),Z3649⟩,⟨Z594,Z1509,Z2647,Z3923⟩,⟨Z822,(R u115 Z1792 115),(R (R Z2938 u59 59) u61 61),Z3998⟩,⟨(R u82 Z1107 82),Z2109,Z3327,Z4078⟩⟩,⟨⟨(R u65 Z437 65),Z1402,Z2354,Z3756⟩,⟨Z648,Z1542,(R u55 Z2716 55),Z3941⟩,⟨(R u82 Z903 82),Z1894,Z2990,Z4022⟩,⟨(R u95 Z1163 95),(R u98 Z2152 98),Z3462,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4133,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1268,(R u108 Z2255 108),Z3559⟩,⟨Z519,Z1440,Z2379,Z3823⟩,⟨Z711,(R (R (R (R Z1631 u16 16) u24 24) u31 31) u64 64),Z2794,Z3964⟩,⟨(R u18 Z972 18),(R u55 (R u40 Z1961 40) 55),(R (R (R Z3094 u44 44) u59 59) u64 64),Z4045⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4158,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1316 82),(R u108 Z2274 108),Z3616⟩,⟨Z547,Z1478,(R u98 (R u82 Z2583 82) 98),Z3866⟩,⟨(R u95 Z758 95),(R u98 Z1740 98),Z2898,Z3982⟩,⟨Z1053,Z2070,Z3223,Z4064⟩⟩,⟨⟨Z345,(R u95 Z1368 95),Z2330,Z3706⟩,⟨Z622,Z1515,(R u115 Z2680 115),Z3928⟩,⟨(R u18 (R u1 Z833 1) 18),(R u108 (R u98 Z1839 98) 108),Z2958,Z4008⟩,⟨(R u82 Z1114 82),(R Z2115 u97 97),Z3337,Z4085⟩⟩,⟨⟨(R u65 Z446 65),Z1407,Z2359,Z3762⟩,⟨Z654,(R u127 (R u95 Z1583 95) 127),(R (R Z2747 u119 119) u125 125),Z3945⟩,⟨(R u82 Z910 82),(R Z1903 u97 97),Z2995,Z4026⟩,⟨(R u95 Z1172 95),(R u98 Z2160 98),Z3488,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4138,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1280,(R u108 Z2259 108),Z3575⟩,⟨Z528,Z1447,(R (R (R (R Z2458 u16 16) u44 44) u47 47) u64 64),Z3837⟩,⟨Z721,(R u95 Z1640 95),Z2804,Z3969⟩,⟨(R u82 Z998 82),(R (R (R Z2005 u104 104) u111 111) u119 119),Z3112,Z4049⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4162,(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1325 82),(R (R Z2297 u47 47) u61 61),Z3632⟩,⟨Z556,Z1490,(R u115 Z2624 115),Z3875⟩,⟨(R Z772 u111 111),(R (R Z1769 u36 36) u51 51),(R (R (R Z2909 u104 104) u119 119) u128 128),Z3986⟩,⟨Z1065,Z2091,(R (R Z3227 u125 125) u128 128),Z4069⟩⟩,⟨⟨Z406,(R u95 Z1384 95),Z2335,Z3722⟩,⟨Z631,Z1530,Z2691,Z3932⟩,⟨(R u82 (R u65 Z859 65) 82),Z1880,(R Z2962 u123 123),Z4013⟩,⟨Z1129,(R u34 Z2125 34),Z3417,Z4101⟩⟩,⟨⟨(R u65 Z452 65),Z1423,Z2364,Z3767⟩,⟨Z659,(R u127 (R u95 Z1592 95) 127),(R Z2751 u125 125),Z3950⟩,⟨Z917,(R u34 Z1911 34),Z3003,Z4031⟩,⟨Z1217,(R (R (R Z2193 u44 44) u47 47) u59 59),Z3495,Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z4144,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1287,(R u108 Z2266 108),Z3591⟩,⟨Z532,Z1464,(R Z2511 u51 51),Z3849⟩,⟨(R (R (R Z745 u7 7) u16 16) u31 31),(R u34 (R u1 Z1666 1) 34),(R u63 (R u55 Z2815 55) 63),Z3973⟩,⟨(R u82 Z1011 82),(R (R Z2010 u111 111) u119 119),Z3196,Z4054⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4166,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1337,Z2307,Z3639⟩,⟨Z560,Z1503,(R (R (R u115 Z2642 115) u119 119) u123 123),Z3918⟩,⟨Z813,(R u115 Z1782 115),Z2922,Z3994⟩,⟨(R u18 Z1081 18),Z2100,Z3319,Z4074⟩⟩,⟨⟨(R u1 Z420 1),Z1398,Z2342,Z3737⟩,⟨Z637,Z1538,(R u55 Z2703 55),Z3937⟩,⟨(R u18 Z890 18),Z1887,Z2968,Z4017⟩,⟨(R u95 Z1157 95),(R u34 Z2137 34),Z3445,Z4106⟩⟩,⟨⟨Z486,Z1429,Z2369,Z3794⟩,⟨Z671,(R u127 (R u95 Z1598 95) 127),Z2776,Z3956⟩,⟨(R u115 Z950 115),(R u98 Z1936 98),Z3012,Z4035⟩,⟨Z1235,(R u108 Z2200 108),Z3505,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
