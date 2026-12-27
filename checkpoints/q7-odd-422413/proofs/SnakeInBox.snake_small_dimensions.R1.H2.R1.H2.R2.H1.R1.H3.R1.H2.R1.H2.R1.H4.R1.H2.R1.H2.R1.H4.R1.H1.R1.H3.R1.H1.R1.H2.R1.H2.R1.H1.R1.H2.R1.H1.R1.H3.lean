import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2577123 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 138552290541646) (lf 548871) (lf 548871)) (lf 166029410254886) (lf 122609976631495) (lf 3293443)) (node (lf 7748434236364146507923) (lf 12953510057) (lf 68725718556701) (lf 3359083)) (node (lf 102815008776331) (lf 21475369020) (lf 13282196222757368004648) (lf 100066161770526)) (node (lf 1384611) (lf 893005) (lf 64329148424243) (lf 12214648886))) (node (node (node (lf 11208417415) (lf 131956025983066) (lf 11208417415) (lf 11208417415)) (lf 132503030849709) (lf 136903762043093) (lf 3522847)) (node (lf 118207768879251) (lf 1116992775226982552) (lf 139103053652125) (lf 3342711)) (node (lf 103914654638229) (lf 1663171) (lf 131407546245323) (lf 138549069316126)) (node (lf 100616656707719) (lf 1071978770998050958) (lf 136905641320661) (lf 131953878499386))) (node (node (node (lf 7453250302387237781643) (lf 16242221170) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 133603213615283) (lf 9150562459341049888920) (lf 3350935)) (node (lf 7896026202252887867526) (lf 102816283967642) (lf 14966972575) (lf 113259898847256)) (node (lf 88521357582479) (lf 118211393167559) (lf 139104396091627) (lf 1335398)) (node (lf 90068884532266470469812234) (lf 118211795902611) (lf 942135) (lf 136352327729216))) (node (node (node (lf 927837191354310794) (lf 136355683172466) (lf 927837191354310794) (lf 927837191354310794)) (lf 1548469) (lf 120410684874907) (lf 3211609)) (node (lf 32437673615379) (lf 103916399665309) (lf 827491) (lf 105563585773596)) (node (lf 123708011454617) (lf 120410416455883) (lf 16175194287) (lf 11677777966)) (node (lf 1417261) (lf 16443416787) (lf 1711436585662906428) (lf 16107724912)))) (node (node (node (node (lf 1335431) (lf 15369683030) (lf 1335431) (lf 1335431)) (lf 97318524510351) (lf 999917878962176150) (lf 3514795)) (node (lf 954862087519273109) (lf 16711606441) (lf 123709890977949) (lf 3539307)) (node (lf 120409073868939) (lf 2621505) (lf 136904835670185) (lf 13087522846)) (node (lf 1482921) (lf 15906611405) (lf 134706483585203) (lf 136351656640566))) (node (node (node (lf 1138699) (lf 15369764960) (lf 1138699) (lf 1138699)) (lf 132504104607917) (lf 123709622509721) (lf 3309867)) (node (lf 100615582834823) (lf 1414163272303001642) (lf 9298167940976811278492) (lf 3375485)) (node (lf 8117414157133615939732) (lf 1646787) (lf 130307900137643) (lf 12483584058)) (node (lf 1384489) (lf 7584096335) (lf 139104933028053) (lf 12885450816))) (node (node (node (lf 112160656171146) (lf 15704342630) (lf 112160656171146) (lf 112160656171146)) (lf 133602945163411) (lf 1558296054712647754) (lf 3506497)) (node (lf 1261056275853262868) (lf 35738222026781) (lf 123710025212121) (lf 15369175064)) (node (lf 999887088878043278) (lf 927851487757353094) (lf 139104127639725) (lf 16644333688)) (node (lf 102815948431499) (lf 133605092909203) (lf 13798705061769037660214) (lf 14362001475))) (node (node (lf 3422740499) (lf 16443220149) (lf 999919527894007962) (lf 3490139)) (node (lf 50031738740763) (lf 139100906021021) (lf 1876195) (lf 117658213859356)) (node (lf 1008911880453079192) (lf 120410282221707) (lf 1080995317913600174) (lf 136351119769646)) (node (lf 12684992683) (lf 16443482325) (lf 139104664527037) (lf 16912449603)))) (node (node (node (node (lf 1597579) (lf 133055269191766) (lf 1597579) (lf 1597579)) (lf 131403384971431) (lf 1777753) (lf 3391773)) (node (lf 30238650343447) (lf 16711590041) (lf 121510733389981) (lf 3408241)) (node (lf 8043618172539944263818) (lf 12953460897) (lf 1925227) (lf 123155906297886)) (node (lf 1876149) (lf 1695823) (lf 134156727763122) (lf 13087752250))) (node (node (node (lf 11476770955) (lf 133055940280416) (lf 11476770955) (lf 11476770955)) (lf 1080969475564880044) (lf 136904298930389) (lf 3506479)) (node (lf 118208171532435) (lf 103916399648939) (lf 15101321431) (lf 3383707)) (node (lf 1302559) (lf 1745097) (lf 1071986469458690218) (lf 13825064995)) (node (lf 15637749927) (lf 925793) (lf 9298262528114529304756) (lf 119859653066816))) (node (node (node (lf 113811198697611) (lf 16912449638) (lf 113811198697611) (lf 113811198697611)) (lf 8929061900174174208146) (lf 122610379350227) (lf 3195205)) (node (lf 14563942553) (lf 68723570860061) (lf 123709958095008) (lf 136349643374616)) (node (lf 106113677910173) (lf 15638012103) (lf 132507057627309) (lf 105564793733166)) (node (lf 129205167055019) (lf 8929206032956583854226) (lf 136905641238745) (lf 15033172035))) (node (node (lf 12013707411) (lf 12282388647) (lf 68725987057755) (lf 3408225)) (node (lf 120407194837147) (lf 139101174472877) (lf 7047274595) (lf 10469818396)) (node (lf 417827) (lf 129207314768011) (lf 132507124990184) (lf 12214362166)) (node (lf 11879686285) (lf 5973401683) (lf 139104597409980) (lf 123159127523406)))) (node (node (node (node (lf 2617434119) (lf 14630559834) (lf 2617434119) (lf 2617434119)) (lf 1071953480082866318) (lf 53332287332377) (lf 3408159)) (node (lf 47830836371463) (lf 16711491737) (lf 139103322218701) (lf 3539313)) (node (lf 10478164998020038606868) (lf 614467) (lf 1630362445917470762) (lf 128653464518686)) (node (lf 56628540203047) (lf 131405532684431) (lf 68727597867123) (lf 123157785346106))) (node (node (node (lf 13624270987) (lf 1876070) (lf 13624270987) (lf 13624270987)) (lf 32439284441139) (lf 123709622395033) (lf 3359035)) (node (lf 118209782210711) (lf 103366643826858) (lf 14967070927) (lf 100065759117336)) (node (lf 19193389078) (lf 1876181) (lf 1941613) (lf 14630469667)) (node (lf 1400875) (lf 50033618214931) (lf 991319) (lf 12885737536))) (node (node (node (lf 113811198828687) (lf 138554169589866) (lf 113811198828687) (lf 113811198828687)) (lf 1482931) (lf 121510733439131) (lf 3359055)) (node (lf 32437673631771) (lf 106115557187765) (lf 63229100089443) (lf 10940022812)) (node (lf 123708011454623) (lf 50033081294923) (lf 9298226494919463764140) (lf 117659421818926)) (node (lf 8633913991695816810658) (lf 5704933397) (lf 136905574121688) (lf 1597542))) (node (node (lf 14161207443) (lf 100617260679318) (lf 53332555767837) (lf 3342691)) (node (lf 120407060603019) (lf 7084401006900703232156) (lf 13208337187768711561254) (lf 136349911810076)) (node (lf 1466531) (lf 8634058123378647646346) (lf 132506990739632) (lf 119858981978166)) (node (lf 15906218125) (lf 122610110882003) (lf 1958111) (lf 128656685744206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119861129461846) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 20267261994) (lf 122609976631447) (lf 3326211)) (node (lf 15944596496403) (lf 12953510041) (lf 123709890978005) (lf 3391851)) (node (lf 120407194820747) (lf 21475369020) (lf 136905372803273) (lf 102265185058846)) (node (lf 1417379) (lf 14832738507) (lf 7718199347) (lf 128655075131446))) (node (node (node (lf 13355901063) (lf 133055537627226) (lf 13355901063) (lf 13355901063)) (lf 106114751783081) (lf 119311441764505) (lf 3178789)) (node (lf 87421443301511) (lf 1116998272919339160) (lf 9298167940976811344076) (lf 3449251)) (node (lf 121508719763613) (lf 1728707) (lf 131407546245291) (lf 11678277678)) (node (lf 100617059360903) (lf 1071978770998018190) (lf 136905641320629) (lf 133053390143546))) (node (node (node (lf 95118293049483) (lf 16643981413) (lf 95118293049483) (lf 95118293049483)) (lf 133602810945683) (lf 9150593986187708924056) (lf 3375425)) (node (lf 7896026205551422750854) (lf 1548349) (lf 8265145767599913156766) (lf 117657945423896)) (node (lf 122606352326799) (lf 113812943986823) (lf 132507057873101) (lf 15704809578)) (node (lf 102816082665643) (lf 133605361361107) (lf 843863) (lf 138551351017536))) (node (node (node (lf 927837191354310790) (lf 138554706460786) (lf 927837191354310790) (lf 927837191354310790)) (lf 1482901) (lf 999920078253867210) (lf 3359067)) (node (lf 50029859659795) (lf 139100906021045) (lf 860261) (lf 10469531676)) (node (lf 864779649745649816) (lf 129206509478091) (lf 16040943823) (lf 128654538260526)) (node (lf 7315234859) (lf 14832836821) (lf 1711436585126035516) (lf 16241942642)))) (node (node (node (node (lf 1597575) (lf 14362132566) (lf 1597575) (lf 1597575)) (lf 131403519221927) (lf 972895731106496662) (lf 3547567)) (node (lf 1237015) (lf 16711606425) (lf 139103053766869) (lf 3309933)) (node (lf 6862900449933387776138) (lf 21475369020) (lf 1117024664621449384) (lf 113260301500446)) (node (lf 1876137) (lf 14832738445) (lf 133605898215603) (lf 138550679928886))) (node (node (node (lf 2885902347) (lf 15033221216) (lf 2885902347) (lf 2885902347)) (lf 132504104607913) (lf 136903762043081) (lf 3359023)) (node (lf 118207768879239) (lf 1414163272303001626) (lf 9298154428528259072156) (lf 3391869)) (node (lf 8117414157133615939724) (lf 1679555) (lf 131407411962059) (lf 12886237248)) (node (lf 7046766631) (lf 794703) (lf 139104933028021) (lf 13087801408))) (node (node (node (lf 112161729912970) (lf 16107044966) (lf 112161729912970) (lf 112161729912970)) (lf 133603213598867) (lf 1558296054712647706) (lf 3522881)) (node (lf 10805780631) (lf 68723839311931) (lf 123710025212065) (lf 10201382936)) (node (lf 999887088878010510) (lf 963880284776317062) (lf 130307900154029) (lf 16912769148)) (node (lf 129205167038635) (lf 133605361344659) (lf 2039929) (lf 14362894422))) (node (node (lf 3422773267) (lf 1499191) (lf 1810525) (lf 3539291)) (node (lf 87421711769747) (lf 106115557138589) (lf 1908965) (lf 119857237147676)) (node (lf 1008911880453062808) (lf 129207314800843) (lf 1974385) (lf 138550143057966)) (node (lf 11611234445) (lf 14832803989) (lf 139104664395965) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 136353804124246) (lf 1335443) (lf 1335443)) (lf 131403384938639) (lf 66526963769431) (lf 3490077)) (node (lf 47830836387863) (lf 12953395353) (lf 139103053766813) (lf 3457393)) (node (lf 8043618171440365453450) (lf 106115489988768) (lf 59930565173323) (lf 10604027934)) (node (lf 1026919682631073954) (lf 183623744045126) (lf 1099011914909499570) (lf 113262180548666))) (node (node (node (lf 13624254603) (lf 136354475212896) (lf 13624254603) (lf 13624254603)) (lf 1080969475564880040) (lf 123709622493337) (lf 3522863)) (node (lf 118209782145171) (lf 103916399648923) (lf 15101321423) (lf 85772107743256)) (node (lf 157232243359766) (lf 1876169) (lf 1071986469458493610) (lf 13825761358)) (node (lf 1450153) (lf 1728595) (lf 9298276040562678857908) (lf 123158187999296))) (node (node (node (lf 96217938911367) (lf 131957099724906) (lf 96217938911367) (lf 96217938911367)) (lf 1482805) (lf 122610379350219) (lf 3293509)) (node (lf 972865490711134356) (lf 68723839311925) (lf 123709958062240) (lf 138548666662936)) (node (lf 123705863954589) (lf 15638143177) (lf 139104127393965) (lf 11677491246)) (node (lf 129204361715851) (lf 8929206034056095482002) (lf 16712114409) (lf 15033983072))) (node (node (lf 14161191059) (lf 12282388631) (lf 53332555816989) (lf 3490145)) (node (lf 102814874558611) (lf 139101174472861) (lf 7047274535) (lf 128653330300956)) (node (lf 811043) (lf 8634058124478226456770) (lf 1085498367919587504) (lf 13087719478)) (node (lf 15906250925) (lf 5973401623) (lf 139104597278908) (lf 13825253454)))) (node (node (node (node (lf 10134610055) (lf 15369715802) (lf 10134610055) (lf 10134610055)) (lf 1071953480082833550) (lf 66526963769369) (lf 3440927)) (node (lf 47832447049751) (lf 864791196094234776) (lf 123709890863261) (lf 3309941)) (node (lf 1279072875734867994) (lf 680003) (lf 1630362445917274154) (lf 131951999451166)) (node (lf 56628003266567) (lf 1071978770998051014) (lf 68727597867061) (lf 15369453626))) (node (node (node (lf 11476885643) (lf 15705350250) (lf 11476885643) (lf 11476885643)) (lf 92487031301390908245950482) (lf 136904298930329) (lf 3391803)) (node (lf 118209782145159) (lf 103366643826842) (lf 14967070879) (lf 102264782405656)) (node (lf 88521357615255) (lf 1026937276964864194) (lf 68727060930667) (lf 14631067738)) (node (lf 32438747488267) (lf 102158438002440724053245970) (lf 991287) (lf 128655746220096))) (node (node (node (lf 783713206178758790) (lf 133057014022256) (lf 783713206178758790) (lf 783713206178758790)) (lf 12685058227) (lf 121510733373595) (lf 3457359)) (node (lf 50029859676187) (lf 106115557187757) (lf 106994141352965631956762658) (lf 95667980976156)) (node (lf 106113677893785) (lf 58829979639883) (lf 9298240007367613317292) (lf 119858445107246)) (node (lf 8633859947400709554314) (lf 7852466261) (lf 2072701) (lf 15704342595))) (node (node (lf 12013756563) (lf 12953510069) (lf 68725987057741) (lf 3539303)) (node (lf 120409073885339) (lf 9298023808194401697964) (lf 1908841) (lf 138548935098396)) (node (lf 1859747) (lf 8634058124478159274122) (lf 1990771) (lf 123157516910646)) (node (lf 8707709976289488486540) (lf 119311441748167) (lf 1949918) (lf 131955220676686))))) (node (node (node (node (node (lf 1138823) (lf 123159664394326) (lf 1138823) (lf 1138823)) (lf 20267261990) (lf 118211661586583) (lf 3350935)) (node (lf 954862087250813074) (lf 16711688375) (lf 123709890977997) (lf 3457387)) (node (lf 120409073901723) (lf 21475369020) (lf 136905372803241) (lf 105563719991326)) (node (lf 1482915) (lf 15906480331) (lf 134706483716307) (lf 131953610063926))) (node (node (node (lf 13356032135) (lf 136354072559706) (lf 13356032135) (lf 13356032135)) (lf 132503030849705) (lf 123709622509769) (lf 3326245)) (node (lf 100615985504407) (lf 1116998272785121432) (lf 8265136760400524181660) (lf 3187075)) (node (lf 6936696433977169445004) (lf 1859779) (lf 130307900334283) (lf 12214255651)) (node (lf 783718705347707014) (lf 8781650092016033906830) (lf 139104664576213) (lf 136351925076026))) (node (node (node (lf 112711552835723) (lf 16644874360) (lf 112711552835723) (lf 112711552835723)) (lf 102816619585683) (lf 1794139) (lf 3408193)) (node (lf 1253401) (lf 35738222026805) (lf 1843297) (lf 119856968712216)) (node (lf 87421577519247) (lf 118210990497927) (lf 132507057873069) (lf 16107462768)) (node (lf 96218878664843) (lf 133605361377491) (lf 843831) (lf 13825065027))) (node (node (node (lf 3422724115) (lf 138555109113976) (lf 3422724115) (lf 3422724115)) (lf 2007221) (lf 999920078253867162) (lf 3391835)) (node (lf 32437673615371) (lf 103916399599773) (lf 893029) (lf 13087506460)) (node (lf 1008894837821505688) (lf 113813212455051) (lf 16040943791) (lf 131953073193006)) (node (lf 7315365933) (lf 16443449557) (lf 14020088509751603462204) (lf 16643981379)))) (node (node (node (node (lf 1204363) (lf 128657222615126) (lf 1204363) (lf 1204363)) (lf 131403519221903) (lf 999917878962077846) (lf 3383707)) (node (lf 17044108140563) (lf 12953493657) (lf 121510733455517) (lf 3285391)) (node (lf 8043492070650799079562) (lf 12953559217) (lf 1080992018976014504) (lf 117658348077086)) (node (lf 1482925) (lf 15906480269) (lf 134156727894226) (lf 105565599039546))) (node (node (node (lf 9597722763) (lf 128657893703776) (lf 9597722763) (lf 9597722763)) (lf 864788446912544936) (lf 119311441666201) (lf 3408175)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 9298167940976408625308) (lf 3416479)) (node (lf 8117414155484147122316) (lf 1745091) (lf 131407411962027) (lf 1335363)) (node (lf 11879653543) (lf 925775) (lf 9298276040563618513076) (lf 113262583201856))) (node (node (node (lf 96217938911371) (lf 16241279078) (lf 96217938911371) (lf 96217938911371)) (lf 6863008549520194945170) (lf 1558296054712582170) (lf 3547567)) (node (lf 10805780629) (lf 68723570860085) (lf 123709890961569) (lf 131951596797976)) (node (lf 999886538786652302) (lf 963883583311200390) (lf 139104396091597) (lf 100067235512366)) (node (lf 129204227498123) (lf 8043744303020015894674) (lf 8121131113) (lf 14630469699))) (node (node (lf 5570256915) (lf 3691405351) (lf 53332555817045) (lf 3318163)) (node (lf 87421711769739) (lf 139101174472885) (lf 1941733) (lf 123155772080156)) (node (lf 319523) (lf 120410416439435) (lf 202317723697256) (lf 102266795671606)) (node (lf 15906218155) (lf 16443416725) (lf 139104127525053) (lf 117661569302606)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 792729753094504590) (lf 53332287348761) (lf 3522845)) (node (lf 47832447000599) (lf 16711688361) (lf 139103322218709) (lf 3482023)) (node (lf 8043618172539877081226) (lf 1597507) (lf 59930564976683) (lf 15369224222)) (node (lf 1368103) (lf 131405532717255) (lf 133605831098546) (lf 117660227125306))) (node (node (node (lf 10403045515) (lf 138553498501216) (lf 10403045515) (lf 10403045515)) (lf 1080969475564863656) (lf 136903762026649) (lf 3309875)) (node (lf 100615985488007) (lf 103916399583387) (lf 15101321375) (lf 86871619387416)) (node (lf 157232243359766) (lf 1745101) (lf 1062978719843958954) (lf 14362001443)) (node (lf 15637815465) (lf 50033618231379) (lf 991347) (lf 12885729344))) (node (node (node (lf 113810124955783) (lf 133056611369066) (lf 113810124955783) (lf 113810124955783)) (lf 7852171315) (lf 122610379350171) (lf 3342661)) (node (lf 1269787) (lf 68723839311917) (lf 123709823844512) (lf 86871887822876)) (node (lf 106113677910169) (lf 127557845983430) (lf 9298240007368016167116) (lf 13087653934)) (node (lf 129205167022219) (lf 5973385299) (lf 16712114393) (lf 1876163))) (node (node (lf 10403111059) (lf 12282290327) (lf 68725718605853) (lf 3514795)) (node (lf 120407060603027) (lf 139100905971869) (lf 6913024039) (lf 131951865233436)) (node (lf 1368227) (lf 8043708269824413548682) (lf 132507124990128) (lf 113261912113206)) (node (lf 12684992653) (lf 5839151175) (lf 139104060407996) (lf 15369617486)))) (node (node (node (node (lf 11208351879) (lf 14630568026) (lf 11208351879) (lf 11208351879)) (lf 1071952929991475342) (lf 12691900403601495457816) (lf 3473695)) (node (lf 87421443301523) (lf 1116998272919437480) (lf 139103322218653) (lf 3342709)) (node (lf 121506840682651) (lf 811075) (lf 1630361895557480490) (lf 133051511095326)) (node (lf 88859811120682653817520134) (lf 999912930287337614) (lf 112434528969722038816768052) (lf 12483084346))) (node (node (node (lf 13624369291) (lf 16107044965) (lf 13624369291) (lf 13624369291)) (lf 102816619602099) (lf 136903761928345) (lf 3506491)) (node (lf 6715326495144419672198) (lf 103366643761306) (lf 14967038159) (lf 105563317338136)) (node (lf 88521357615247) (lf 1630279) (lf 68726792478797) (lf 15033720928)) (node (lf 58827831894059) (lf 120410953392339) (lf 942183) (lf 131954281152576))) (node (node (node (lf 927828394254614662) (lf 136355548954736) (lf 927828394254614662) (lf 927828394254614662)) (lf 12148170901) (lf 122610245066955) (lf 3539279)) (node (lf 50029725442067) (lf 106115557187741) (lf 1053967672365564066) (lf 100066027552796)) (node (lf 123705863938201) (lf 50033081278475) (lf 16175194347) (lf 123156980039726)) (node (lf 8633913990596238000266) (lf 14564368595) (lf 1711436585663037532) (lf 15705071722))) (node (node (lf 14161240211) (lf 12282405017) (lf 53332555702301) (lf 3178857)) (node (lf 102815008776339) (lf 9298023808193998979228) (lf 66528037642343) (lf 10940039198)) (node (lf 434221) (lf 1679437) (lf 7852679251) (lf 12214640694)) (node (lf 1433647) (lf 119311441748119) (lf 3162371) (lf 133054732320846))))) (node (node (node (node (node (lf 1204359) (lf 14362124374) (lf 1204359) (lf 1204359)) (lf 166029410254886) (lf 999917878962176198) (lf 3482023)) (node (lf 954862087519248530) (lf 12282306713) (lf 139103322218715) (lf 3506539)) (node (lf 120409073868947) (lf 21475369020) (lf 132506789159081) (lf 10603749406)) (node (lf 1417385) (lf 13758980237) (lf 134706483716275) (lf 133053121708086))) (node (node (node (lf 891803995751956615) (lf 138553095848026) (lf 891803995751956615) (lf 891803995751956615)) (lf 132504104607919) (lf 136904298930391) (lf 3162407)) (node (lf 118208171548823) (lf 1531963) (lf 9298167940976811344028) (lf 3219847)) (node (lf 8117288054694580748428) (lf 1459221260487196738) (lf 130307900334251) (lf 12215148598)) (node (lf 819747502366670982) (lf 6510207053) (lf 139104664576181) (lf 138550948364346))) (node (node (node (lf 112711552966797) (lf 16913309820) (lf 112711552966797) (lf 112711552966797)) (lf 133603213631667) (lf 51133398212635) (lf 3473729)) (node (lf 48929945346069) (lf 35738222026797) (lf 193520556802136) (lf 123155503644696)) (node (lf 999887088878043286) (lf 118211393151111) (lf 139104127639757) (lf 16241680498)) (node (lf 129204361732267) (lf 120410953375891) (lf 712759) (lf 13826023502))) (node (node (lf 1812127763) (lf 12685058197) (lf 999920078253801626) (lf 3473755)) (node (lf 50029859659787) (lf 139100906021037) (lf 958565) (lf 113260167282716)) (node (lf 1008911880453079196) (lf 129207314784459) (lf 16040714415) (lf 133052584837166)) (node (lf 11879686315) (lf 14564368533) (lf 139104664527069) (lf 16644595832)))) (node (node (node (node (lf 1335435) (lf 131955757547606) (lf 1335435) (lf 1335435)) (lf 96218744414351) (lf 999917328870719638) (lf 3424537)) (node (lf 17044108140551) (lf 16711688373) (lf 139103053766861) (lf 3375473)) (node (lf 8043618172539944263826) (lf 12953559201) (lf 1117020815994978472) (lf 119857371365406)) (node (lf 1876141) (lf 1062970472097464460) (lf 134156727894194) (lf 12482797626))) (node (node (node (lf 10403029131) (lf 131956428636256) (lf 10403029131) (lf 10403029131)) (lf 1080961229026328744) (lf 136903762043033) (lf 3457327)) (node (lf 100615985488019) (lf 1414162721943142426) (lf 15101321435) (lf 3539325)) (node (lf 8117414157133615890572) (lf 1679561) (lf 1071986469458690250) (lf 1597603)) (node (lf 1384615) (lf 7584096333) (lf 9150688575524852891828) (lf 117660629778496))) (node (node (node (lf 113810124955787) (lf 16643981414) (lf 113810124955787) (lf 113810124955787)) (lf 8929043885775664726162) (lf 1558295504352788506) (lf 3178821)) (node (lf 119307817394325) (lf 68723570860077) (lf 123709958095064) (lf 133051108442136)) (node (lf 88521357631641) (lf 14564270279) (lf 139104396091565) (lf 102266258800686)) (node (lf 102816082649227) (lf 8929188018558074372242) (lf 8121131097) (lf 14631329882))) (node (node (lf 5570453523) (lf 3691307031) (lf 53332555817037) (lf 3375457)) (node (lf 102815008792731) (lf 106115557073053) (lf 2007269) (lf 10469810204)) (node (lf 352291) (lf 129206509461643) (lf 132507192074417) (lf 105565330604086)) (node (lf 12685025453) (lf 1761367) (lf 139104597410012) (lf 119860592590926)))) (node (node (node (node (lf 873787397950750854) (lf 123159932829786) (lf 873787397950750854) (lf 873787397950750854)) (lf 1071953480082866342) (lf 66526426882073) (lf 3359007)) (node (lf 47830836371475) (lf 16711688345) (lf 123709890928797) (lf 3506545)) (node (lf 51131384569877) (lf 581699) (lf 1630362445917470794) (lf 10604036126)) (node (lf 56628003282983) (lf 113813078204559) (lf 2007157) (lf 119859250413626))) (node (node (node (lf 11476787339) (lf 835685) (lf 11476787339) (lf 11476787339)) (lf 1466419) (lf 136904298930377) (lf 3326259)) (node (lf 118208171532423) (lf 102816351084699) (lf 14967070935) (lf 10939990040)) (node (lf 19193389082) (lf 1876173) (lf 1071985919098699946) (lf 14362632278)) (node (lf 1908905) (lf 63228026216531) (lf 991335) (lf 15369502784))) (node (node (node (lf 113811198697607) (lf 136355146301546) (lf 113811198697607) (lf 113811198697607)) (lf 7852236853) (lf 121510733439179) (lf 3342667)) (node (lf 17044376608779) (lf 68723839311901) (lf 1859683) (lf 10469269532)) (node (lf 123705863954585) (lf 1663051) (lf 8855504637150434525356) (lf 113261375242286)) (node (lf 6862972516324592599178) (lf 7852433491) (lf 16712016089) (lf 835651))) (node (node (lf 12013723795) (lf 100617327796375) (lf 68725987057749) (lf 3539297)) (node (lf 102814874558603) (lf 139100905906333) (lf 6912794663) (lf 133051376877596)) (node (lf 1400995) (lf 8634004080183119200394) (lf 132507124957360) (lf 117659958689846)) (node (lf 15906349229) (lf 5839151127) (lf 1139544861982818492) (lf 13825261646)))) (node (node (node (node (lf 13355835527) (lf 128657491050586) (lf 13355835527) (lf 13355835527)) (lf 106114751783085) (lf 123709622509781) (lf 3490079)) (node (lf 100615582834835) (lf 1116998272919437464) (lf 139103053717661) (lf 3277175)) (node (lf 121508719730843) (lf 1630403) (lf 131407546245347) (lf 136350046027806)) (node (lf 100617059377319) (lf 1071970524325265550) (lf 139104933028083) (lf 128655343566906))) (node (node (node (lf 13624500363) (lf 16108003440) (lf 13624500363) (lf 13624500363)) (lf 133602945179827) (lf 8265118743802991411352) (lf 3522875)) (node (lf 7895918115861830975622) (lf 846779546229620890) (lf 14967038111) (lf 13087473688)) (node (lf 122606352326811) (lf 56630687948871) (lf 110016382146554406048989228) (lf 835619)) (node (lf 90068884478223274941366282) (lf 133605092925651) (lf 942167) (lf 133053792796736))) (node (node (node (lf 927837190347636870) (lf 138554572243056) (lf 927837190347636870) (lf 927837190347636870)) (lf 16443154611) (lf 122610245066907) (lf 3162451)) (node (lf 50031738724379) (lf 139101174472891) (lf 1089996469384528034) (lf 102265050841116)) (node (lf 123708011454621) (lf 99740291233316286277107722) (lf 16175194319) (lf 15369355310)) (node (lf 8633913991695749628042) (lf 14832804051) (lf 1711436585663037500) (lf 16107044931))) (node (node (lf 14161436819) (lf 16711606453) (lf 68725987057693) (lf 3211625)) (node (lf 120407194820755) (lf 1581121) (lf 66528037642281) (lf 95668115193886)) (node (lf 10773348927599370633250) (lf 761933) (lf 7852679219) (lf 15369420854)) (node (lf 166029410254886) (lf 119311441649815) (lf 3260675) (lf 136353267253326))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20cc433c3a90ffd 0x1ac430b486990ba 0x4d4436c64310d7 0x21c601b83a090df) (w 0x190a439c41b0d95 0x21b418348758d62 0x20bc20d86cc90ef 0x3a409a487990ba)) (q (w 0x21f601b805a90f7 0xc24325c60b0c95 0x213c439882a90ff 0xc24304864890e7) (w 0x35415d48818c3e 0x221600d83a29107 0xcea443c0e90f31 0x1ac4315442d885a))) (q (q (w 0x2074074879c9113 0x2236435866e9117 0x1ac431c488f8272 0x22461d8884a8c73) (w 0x9e2449c3b10e35 0x21d43154895835e 0x22661b58462912f 0x226e19083250a5d)) (q (w 0xcea44ec0390745 0xd9419d489f871e 0x228601a83a086cb 0x872310c60b0c41) (w 0x6e415e48a383a2 0x4dc10180d5114b 0x229e30686170c56 0x22a642e83b11065)))) (q (q (q (w 0x22ae41084730de9 0x22b6306862b0405 0x22be31786950c39 0x1e64458c3b10f41) (w 0x22d60ca82789167 0x103245bc3b10f79 0x16e440548b98156 0x170c40948bb8b6e)) (q (w 0x4da45ec8bb109e 0x16e43ac48bf81d2 0x171c3c448c18ed2 0x16ec3bb48c38b72) (w 0x7ea462c8c31026 0xdc028802d0466 0x1e02463c00f0326 0x213a464c5b70b76))) (q (q (w 0x232646487890b8a 0x5a465c1bd0405 0x2072466c1790496 0x2e40a648cf8b6e) (w 0x234e165830291a3 0x177a46ac2650b65 0x15b2166c59b059a 0xe429944ff89fe)) (q (w 0xb0c441459b8432 0x190c30e8305026e 0x18ac317860d0c0e 0x235e04881388c57) (w 0x17c246cc2590499 0x190a46dc1e903da 0x15042b848dd8c72 0x238625784d091bf))))) (q (q (q (q (w 0x4e2471c59f0b21 0x134a436c30710da 0x1ab433848e58872 0x29c0a548e78d56) (w 0x23ae053814691d3 0x5a476c0590291 0x1aa2477c7cb0e6e 0x19d4339460d8c1a)) (q (w 0x196a478c6490ce7 0x183430b48f38d2a 0x1aac35686448c1b 0x198a47ac3070c2f) (w 0x23e633788f78d62 0x18ea47dc6090c79 0x23fe30c88fd8d5a 0x5a47dc8fb0cd1))) (q (q (w 0x1aa239dc7cf0e76 0x1fac00b490191ee 0x1cac00b49038e96 0x1f4c00b472b8f56) (w 0x1ca400b473d8e7a 0x181432a47298f22 0xcea482c625064e 0x119a483c499092a)) (q (w 0x10b2484c48f06c2 0xf1420344238846 0x242e24388e0885b 0x814317c6070c5d) (w 0xbe42f8490d8c8e 0x63c0c884ed09de 0x444006810e921f 0x1eb42b38750821f)))) (q (q (q (w 0x4400a810a8223 0xc8419184629223 0x245611b82aa9227 0x245e27684ef0bdd) (w 0x246640a85b910c9 0x246e3ff85bb0ee9 0x1c0448ec5c70e19 0x1dcc3938016923f)) (q (w 0x18ce30586329243 0x87c1894923840a 0x1e2a493c2f1124b 0x123c19d49298b8e) (w 0x24b635686aa9257 0x20ca304c6090c3d 0x24be402861f8b72 0x24c6080804f0291))) (q (q (w 0x1dcc3938775002e 0x202439b81928e4f 0x13b427785f08e6f 0x211c3a581929267) (w 0x211e25a85fa8e97 0x24d63ca85b90f49 0x24de38685b90e3d 0x24e638085bb0e3d)) (q (w 0x18160bf86050c49 0x522312c0350439 0x2740a3493b809a 0x12c42fd409d81fa) (w 0x24fe277858e927b 0xec15c494189d2 0xdc16049438576 0x23c64788306928b)))))) (q (q (q (q (q (w 0x1caa4a3c3c70811 0x5e413c4949809e 0x3f439d494b82ea 0x85a4a6c1050202) (w 0x1340a6494f83a2 0x1eb24a9c10112a3 0xc8c20749499292 0x7442994955863e)) (q (w 0x164260814c92af 0x1dec2dd883292b3 0x25762df87be92b7 0xc1a4afc59f0b1d) (w 0x12cc2fd4961921a 0x1966358865892c7 0x17624b2c6ad0cc9 0x241c26849678b3e))) (q (q (w 0x25ae479861c92d3 0xbc44b6c2290625 0xe6c01c805a92df 0xc7c1a549718746) (w 0x21142dc880892e7 0x25de1b6846292eb 0x1442b3834b0745 0xb2c16486fa92f3)) (q (w 0x1e7416486f092f7 0x1b6c16b876a92fb 0x2606440813892ff 0x17e40e786250579) (w 0x1c8c3aa80168c4b 0x25544a580168e47 0x1f1c39980169297 0x97612e80868e67)))) (q (q (q (w 0x260e37680db102d 0x261627484ef0b19 0x261e10288af0271 0x6924c4c3c10811) (w 0x16f440841a582ea 0x364378498b8b86 0xae24c6c79d0e2e 0x15da4c7c2d9047a)) (q (w 0x181c349499186a6 0x20d423a88169327 0x7dc29949958dda 0x1ac4340499783d2) (w 0xb440de82ac8d03 0xa8c0c4829e8d63 0x61c0c682a0853f 0x243648683088547))) (q (q (w 0x15da4ccc5390ae9 0xd1c1d1499b836e 0x61c0c6829c933b 0x26860d9822c933f) (w 0x268e18f83210735 0x15624d2c3b1101d 0x8c1d149a789da 0x96413082ba9353)) (q (w 0x26b632183049357 0x26be18288dd0555 0x188c2fec6a50bf9 0xc1a311c17f0006) (w 0x225c18349b185ae 0x26d616589b38406 0x18b24dbc1e703b9 0x178231dc63b0d5a))))) (q (q (q (q (w 0xb0c18249b991ea 0x26f6091816a9377 0x1da246ec8dd0559 0x11924dfc7a5037a) (w 0x182c31f49c1820a 0x5ec27484de8c17 0x18fe31c86a889bf 0x14da4e1c0550295)) (q (w 0x20ba4e2c03b007a 0xe429b49c7875a 0xec43fd49c9806e 0x27362a085309397) (w 0x181e34986070c8d 0x1b32349c5410bdd 0xdc0a449cf8762 0x122c49549d18076))) (q (q (w 0x1fc24e9c4631257 0xd041cd49d59396 0x27661f285ae93af 0x11924edc4590579) (w 0x1a5434249dd820e 0x7a40f7821893bf 0x278e0d6821893c3 0x1a0a4f2c1bd0a35)) (q (w 0xfa42fa46838d5a 0xc84191846893cf 0x193c352865e93d3 0x27ae0ac81468cbf) (w 0x1ef24f6c2df0be5 0x14ec2f149ef8aee 0xd0420f833a93e3 0x10324f9c40f0812)))) (q (q (q (w 0x27de21289f58682 0x27e61ee83df099d 0x11a24fdc3ad0f79 0x159c1d049fd878a) (w 0x28061a0833a93ff 0x1b82501c4850675 0x942074a0585a2 0xf8c19d4a078042)) (q (w 0x282e02c89fe9413 0x283600e80250739 0x25263d680551291 0x143a507c457099d) (w 0x28462b88575036a 0x284e20f84250675 0x17ea50ac1ef05f1 0xd1c2074a178abe))) (q (q (w 0x286e21b833a9433 0x1e3250ec1870549 0xf7c19d4a1f837a 0x176413285b09443) (w 0x28962418a029447 0x8c611981870461 0xa6a119c1b30535 0x6dc2864a2784b2)) (q (w 0x13c1d14a298bb2 0x28b62af839a9457 0xe92517c62f0405 0x692518c56700b2) (w 0x28d613c8a33835e 0x1ade35f86b7002d 0xc4a51bc42709a5 0x17f43274a3984c2))))))) (q (q (q (q (q (q (w 0x13722fec3270006 0x9a42d9464f8aca 0xb742554a3b8bd6 0x60400b4a3d85be) (w 0xc4c0d982a08303 0x17642778a22947f 0x290e1d688209483 0xaf2522c2470581)) (q (w 0x24140bf4a4785b6 0x24161f285ee82ff 0x29262f5826905f9 0x131a26ec4e909b9) (w 0xcd42544a4b91e2 0x91c13c44a7894e 0x29361e284088953 0x1d5c527c3ad0ec9))) (q (q (w 0x294e2b1855d14a3 0x163245cc4231171 0xf0c2328a5587d2 0x12d40ab809c94af) (w 0x158c1b5839a813b 0x142421585d894b3 0xf7c19d83cd14b7 0x297e0db85d894bb)) (q (w 0x2986207834f0811 0x4d4531c88d098d 0x11a41c1846494cb 0x29a6049813494cf) (w 0x1862535c2470b29 0x23fc09b4a6d8d5a 0xd641ae85fc94df 0x29ce47f82ac94e3)))) (q (q (q (w 0x17ba53ac4270811 0xf41bb4a7783ee 0x16ba53cc46508c6 0x156253dc25f0b12) (w 0x41415d45598712 0x29fe29d851694fb 0x21ec536ca6d0cc9 0x17f2540c0e9089a)) (q (w 0xcea1dac3b9076a 0x286a1dcc4390866 0x36c22644338862 0xc44119443986b6) (w 0x15be2b785d90b46 0x15dc2b881f30ab1 0x1a1434a86668bfb 0xd6c28e84490d0b))) (q (q (w 0x15cc2a8833a9437 0x9a415c4a839322 0x36409a4a8584be 0x278e4f1821c950f) (w 0xf44504a898ace 0x23e647c84c69143 0x91c2c74a8b8896 0x2a3e0788148951b)) (q (w 0x1d72548c3a90eb9 0x1d5c2588a938756 0x2a5e3108a68952b 0x2a5254cc5c50e99) (w 0x7545224a95897a 0x195632a83269537 0x1d6254ec41b098d 0x17e41cf4a9f8b86))))) (q (q (q (q (w 0x2a862db8768873f 0x1ab4551c671098d 0x2a843b046ab8d56 0x2a9e5498756954b) (w 0x17ea554c0d50269 0x13c0a64aab8ac6 0x2abe30b85e2955b 0x1d92558c2cb060a)) (q (w 0xfa42674ab38762 0x223409a4ab587ca 0x1a5432d8392956f 0x1a5632589b08cb7) (w 0xea43ab4ab98cee 0x2af616886da9577 0x2afe20380230811 0x2b061d0801f0735))) (q (q (w 0x28641a3801b0749 0x2a465488756874b 0x1d3a561c2d10555 0xb0c1688ac58572) (w 0x2afc1a48406958f 0xe6c560834a9593 0x2b2e2138a288697 0x1d5a566c427099d)) (q (w 0x12c454f4acf875a 0xb0c1658ac495a3 0x2b4e15e874e958b 0x2b563b283b10eb9) (w 0x131a56bc389099d 0x23e42244ad98cde 0x2b7613482ba95b7 0x14ca56fc59f0bdd)))) (q (q (q (w 0x2aec3b24ae190e2 0x109c5558ac89577 0x2ace3aa8ab30eba 0x2a42571c0e9055d) (w 0x1d9455984b1097a 0x158c1b1834a9523 0x25fc3a84ab38676 0x133c269849b02b2)) (q (w 0x1d545598a5092ff 0x118a528ca910ebe 0x1782548c367090a 0x8fc2c84ae58b2e) (w 0x12cc56a4ae78b46 0x2bae074844c95d3 0x29443b28ae9159d 0x103c056844294a3))) (q (q (w 0x194c1934acf880e 0x2ba61b384628ca7 0x16342ca825f0b65 0x29465288aa495db) (w 0x2b22577c15909a5 0x15742fd4af1884e 0x2a7a528ca5115e7 0x294457ac761097a)) (q (w 0x29443b08ad1154e 0x2a9e0f3857494a3 0x2aea32fc65f064d 0x19a255dc5630aba) (w 0x2aec2fd46698cea 0x2bcc514475d8eba 0x1d543af875d0866 0x1d7652885a1066a)))))) (q (q (q (q (q (w 0x1d72528c10908d1 0x2a9c299475d952a 0x1d843ae8a9e952b 0x198e43a86628ebb) (w 0x2a9243ac55d1421 0x107c564475d8eba 0x2ae655c84c6954f 0x14c4297803f06e9)) (q (w 0x2b861b78ae09577 0xaa257bc4950bdd 0xf8c2694af9846e 0xb7415d4afb89a2) (w 0x241c2f74afd81de 0xac40f481d695ff 0x2c0e25984ce9603 0x52a582c63f0bc1))) (q (q (w 0x2c1e2fc8147006a 0x1ab4584c619026d 0xc9426f46658cca 0x976038825c89bf) (w 0x94226ec17b09b9 0xc8c1e6425182f2 0x16be27785ae879b 0xd322d8c4ef0b61)) (q (w 0x5e4127434d863e 0xf4619183d0849f 0x7620ebc17703ad 0x5dc0ee41d982ee) (w 0x76e0bb81da83bb 0xf3a1bac32106e9 0xc8c1e943cf8646 0x69e0ba81a687a7)))) (q (q (q (w 0x16b21a4c31f0691 0x5e412645ad89de 0x235627788d4849b 0x77a2d9c4ef0b65) (w 0xc841bc41df82ee 0x155e276855686f3 0xdca1bbc32106ed 0xc841bd43738642)) (q (w 0x142e275850a86f7 0x156a286c4eb0a19 0x13b42aa455b89da 0x143e275850e8aab) (w 0x2362484c4b91211 0x12dc4fe48d982f2 0x282e2608a0a93fb 0x26da4ecc4ef13b1))) (q (q (w 0x130451849b782ee 0x193e0bd864e9463 0x28ea53dc4ef14f5 0x12d45774a3b87d2) (w 0x2c2e2588acc95df 0x6fa580c1791601 0xc641af41bf82de 0x5be0b781c086bf)) (q (w 0x16720e0c4e30a01 0x5c411d450189ce 0x8ee272853e82e3 0x6721ddc31b0775) (w 0x5cc26d419d82da 0x136e25c897682e7 0x27da29fc4bd1431 0x12cc560459d8962))))) (q (q (q (q (w 0x226625c889892ef 0x25e24fbc4b309a5 0x25544f949798022 0x286618c8a7093e7) (w 0x29721dac31b0769 0x18040014a5d8316 0x180e30180028c03 0xc9a001c5ff0005)) (q (w 0x1a7c2e443278ca2 0x172635085c88bff 0x183a308c6ad0c21 0x19d4309460f8d46) (w 0x185632686148c27 0xc9a313c6a50c4d 0x1a3400143278d4e 0x180633686008007))) (q (q (w 0x18da326c66d0ca5 0x190430146378c82 0x5d60ba80168c07 0x5a0c2c185002d) (w 0x5dc00b417b82f6 0x5e60bc801682ef 0x5a0c1c183002d 0x1bf400b46418e5a)) (q (w 0x194e3a080168ca3 0x5a336c747002d 0x1b6400b46758e8a 0x1a7e3a480168d1b) (w 0x64a00bc743002d 0x3c0c940098012 0x4e0098192801f 0x5ca0c9c72f0325)))) (q (q (q (w 0x13720b9c4e1063a 0x13a432746a1864a 0x1a8e1f08a7a8c9f 0x5ea352c4ef1475) (w 0xc54320417b864a 0x64e3ea81928c83 0x1942353c55f12ed 0x1f6432946518e12)) (q (w 0x19b63f1866c8ca7 0x1a3233ac7e10ce9 0x1f9c34f468d8dca 0x5e3ee80168d3f) (w 0x27ca356c00512f1 0xc8c52e46d98962 0x1bf652985fa8dcb 0x1bf2396c383099d))) (q (q (w 0xaaa37ec76115a2 0x143c2bb472f91fa 0x28444d381f3030e 0x1d44142874c8e83) (w 0x1d1606f8ac28e87 0x16323a3c27311b1 0x1d2637e875509ba 0x1d543af833b156a)) (q (w 0x1d543af833b13f2 0x25de00e82788fab 0x25e6007800902f1 0xc124f9c0e914d1) (w 0x37c36d4a3b8592 0x294e235849b0896 0x1d0a52ec427153d 0x19ac32589b10b8a)))))))) (q (q (q (q (q (q (q (w 0x157c3ab835b0892 0x126c36d846b0bf6 0x241c3b583b3099e 0x1d843af8a29099e) (w 0x1bf43b187d50eaa 0x1d84552874914ba 0xe242ba47438eb6 0x1abc30a811a8e93)) (q (w 0x1b6c16880df0bc2 0x29c63b5846b0936 0x1d3c53dc2471531 0x1d84357860b0e8a) (w 0x8dc2cf876b0eb6 0x2a943aa84dd0b2a 0x15e255ac6fd0e86 0x17ec2b78ac38ba6))) (q (q (w 0x1d443a78161048e 0x14ec16b82d10eca 0x1b6c55a85dd0bc2 0x1d8c23583890936) (w 0x2a942cf876b0b2e 0x1d5426e85950e86 0x133c3ea84d30dfa 0x15be552876114ba)) (q (w 0x11ac24d8abd0bc1 0x2ad601d81da8ec7 0x16cc15d82b9031a 0x28d255ec9070d4a) (w 0xbf2586c00700f2 0xaec37f81e915de 0x1b6c06a80db148a 0xaec01d810c961f)))) (q (q (q (w 0xb0c4bf8ac71623 0x112c47b86a90bc2 0x7a40ed497f961e 0x2c3e1608ac78576) (w 0x2af2589c00d00fa 0x1d3a55ec7550ebe 0x1d544838abd14e2 0x1bf43ad83350ebe)) (q (w 0x15bc26785890b2e 0x1d32538c7d50e86 0x1d6c58985c512fe 0x1b6c235876b0766) (w 0x23dc529497f8936 0x25fc3a787630d52 0x133c3b583b30eb6 0x1d8453885a30b3e))) (q (q (w 0x16242cb86fd0faa 0x2a922b7c7430ade 0x15be3b0856f14ba 0xab422685150bc9) (w 0x179647e8965125a 0x1bf61ad8665089d 0x1d845508b0b153d 0x15be3ea856f090a)) (q (w 0xd2a3a1c0930271 0x1cbc30c476386c2 0x1f562a68a108e5f 0x16524bfc3df14a9) (w 0x199a529c58f07c2 0x25ac09b465b8cb6 0x2b442b74a558726 0xe41bc456f8ec2))))) (q (q (q (q (w 0x269a52ec3a30736 0x29c62b8857703e6 0x2af62f981f70aad 0x25c3014b1595ee) (w 0xed204bc1390132 0xd5c1d043b58132 0x178c480844c962f 0x2c66168847501be)) (q (w 0x2c6e05a80af02f5 0xf3258ec4750871 0x1fc1e64b1f80f2 0x2c8e26b85949643) (w 0x4da592c03703b5 0x21ac09b4b278c1a 0xc14595c6431653 0x4c0048722965b))) (q (q (w 0xecc2c84b2f801e 0x44a599c2371663 0xecc5914b35800e 0xb7c2fa4b23846e) (w 0x2cc05d8722966f 0x91c5638a448e47 0x2ce62428b0a958f 0x112a59dc92d0bc1)) (q (w 0x18342ee4b3d9202 0x2cfe334844a8c1b 0x112a5a0c5b50ed1 0x16f43b04b4394da) (w 0x2d1e2b78b458ece 0x112a59ecb3d0bc1 0x2d262f087450b02 0x26e25a5c5450ae9)))) (q (q (q (w 0x2d3e23a8b4d85ae 0x156a5a8c2e90be5 0x22c2064b5383da 0x2d5e00e817496ab) (w 0x8ee11d864d0d15 0x23a2345c4b1099d 0x36409b48e982ae 0x8a416d831296b3)) (q (w 0x2d762598aaa96b7 0x160c2be8b050e89 0x2af42f7458388ea 0x37c5a44abd8b52) (w 0x11d42254b0588ea 0xa041174b4981b6 0x2c3603f8b0c96bf 0x9a42fa4b6187a2))) (q (q (w 0x2d9613485ae96c7 0x17d25b3c01f081d 0x14ba5b2c5ef16ca 0x1d7c5974b698706) (w 0xeee32f83ba965f 0xe4a32fc35b0891 0x29c2044a199432 0x128419d4b6b897e)) (q (w 0xf8c4824b6d893e 0x17725b2cb65120b 0x1e41e84b6f8a76 0x15c25b8c40d080e) (w 0xefc2c64b7386a2 0x2b42064b758b4a 0x2de62d3858e96ef 0x14ba5bdc38506ed)))))) (q (q (q (q (q (w 0x237a5bec54306ce 0x1aac2f048df8aba 0x2e0607c89fc96ff 0x2e0e084837108cd) (w 0x2e1616082e703b5 0x131a5c3c2df0579 0xb24525488f911e 0x2e2e13485b29713)) (q (w 0xe4a5c6c47f098d 0x96c1274b8f86ae 0x2e4e1608b91857a 0x237a5cacb73080d) (w 0x15045ca8b9786a6 0x16142f84b958aba 0x2e6e07b82bc9733 0x2e6455d4b9d83aa))) (q (q (w 0x164406a89149733 0x14e42bc4b9f88ca 0x2c4e03f8b129743 0x14dc29781cb0ab5) (w 0x2e960e582bc9747 0x12c42684ba785b6 0x2eae25884d29753 0x133a5d6c37708cd)) (q (w 0x137c55d4baf884a 0x230255dc5410aba 0x2d0c09a48c1884a 0x1244246833a9763) (w 0x14dc1c48b529767 0xd142064b538a5e 0x2ede28188de976b 0x9425dcc54d0bdd)))) (q (q (q (w 0xe4a5ddc27904b2 0x140c19d4bbd867e 0x10ac210833a977f 0x10f421a833a9783) (w 0x10f61f48a22886b 0x2f0e19885031445 0x2f162a489970be9 0x2f1e2a482e70be9)) (q (w 0x2f262d582e30be5 0xae415e807b049d 0x2f360d985769797 0x2f3e2b88545165e) (w 0xaea5e8c24504f1 0x17d25e9c2e1047a 0x2d1a5eac54905ee 0x11ac2674b478662))) (q (q (w 0x2f661c18b0a97af 0x2f6e28681890b61 0x292a5eec4b116e1 0x17542c74bdf8596) (w 0x1d741a8840697c3 0x91c0e582b88ebb 0x2f961e5859497c7 0x19da56dc3b315b5)) (q (w 0x79c2bc4be790fe 0x2fae048813497d3 0x2fb61c4838508c5 0x4ba5f7c48f15bd) (w 0x2fb45e04bf183e2 0xaea5f9c3c5096e 0xd6c1c94bf5848e 0x168c120859097ef))))) (q (q (q (q (w 0x2f045f98bee97f3 0x2f3e2ae8bce97df 0x2b7c2f882e90949 0x153c2f84bf38b3e) (w 0x1634590858e97f7 0x1d3c53d82ba9643 0x48c3a889b90596 0x2a4c5a2811d02be)) (q (w 0x29ee1398a988e9f 0x10dc1e284090b2a 0x2a945498b450ade 0x134c3a784ab153e) (w 0x17e43b084dd099e 0x165c2d18bcf14e2 0xeb43b285030bb2 0x10dc1978b470eaa))) (q (q (w 0x2a945498b450ade 0x2f3c538474f8ed6 0x133c2ec85f90b46 0x15bc21b832f0a06) (w 0x2d143a7846b149e 0x19aa3a7caa51526 0x293e225876590fe 0x2e43a886ff01b6)) (q (w 0x1d6c24e86db050a 0xd4420684cf090e 0x10dc3a7859f0bb2 0x2a945a28a930ade) (w 0x1d843ae83b31532 0x15bc21b859f0bb2 0x1d3c5498aa5168a 0x2f236dc761153e)))) (q (q (q (w 0x15a42fd475d800a 0x140c1c886db1533 0x10dc3a7859f0bb2 0x2a945a28a930ade) (w 0x2a4c56887608db7 0x133c23586da8e9f 0x2a4c2b784370e9e 0xe6a36dcaa5168a)) (q (w 0xb44582474f86c6 0xe6c1a7834a9527 0x2a961ee88988697 0x1032568c1ed03ad) (w 0x28a2442c347110a 0x17c22d4c3310b52 0x2af419d4b058a92 0x4dc06b8096957b))) (q (q (w 0xcc41a08b70812f 0x2a961f18aa481af 0x14025e7c3310949 0x2822326c64d0d36) (w 0xf6c326469b8706 0x42454d425784ae 0x2ffe1b783a097fb 0x30061e480b30811)) (q (w 0xefc601c5a10b19 0x178c12b85dc980b 0xf2c083846884af 0x1b6c50b8756980f) (w 0x140c5384ad595aa 0x22fa604c55f0676 0xf242044c0b94c6 0x2e5c482833a981b))))))) (q (q (q (q (q (q (w 0xe0c51049058a82 0x1b6c57a87569443 0x8dc2c74ad595aa 0x303e1ee83d0972f) (w 0x17ea608c4b90bf5 0x2bd636d875715ea 0xe8a609c3350aad 0xf2420343438686)) (q (w 0x233415d4c158682 0x1d642138b40982f 0x23025a0cad50b7e 0x51a460c56f086e) (w 0x35c3ac4c19815e 0xab260dc57b0b7e 0x16245624c1d91f6 0x231c01b886d0dca))) (q (q (w 0x2b4a372c7510ebe 0xe741ab803f1502 0x9fc04587230dca 0xd0460a859d080e) (w 0x170c2e287590e9a 0x133c235832f0eb6 0x1bfc259856f086e 0x57c0a9811d0246)) (q (w 0x155426984cf0956 0x2d142b7832f086e 0x1d8456a8b470966 0x1d5c57a85630abe) (w 0x1d84550876b0db6 0x1bfe4608b448dcb 0xd04203472395aa 0x1c8c54f8751878a)))) (q (q (q (w 0x1d843728b450ade 0x1b6c3ab8ad50966 0x1c8e5a087668dcb 0x1c8c2678c1b120d) (w 0x1b6c3ab84b30ece 0x2b5437287550ebe 0x163c53d859c8e47 0x1b945a3859f1642)) (q (w 0x1d8456a87230ade 0x2bd42b1875509ba 0x1d8455086db0eae 0x121c37f84ce89bb) (w 0x2b5425986e509ba 0x113226ec6db0eae 0x24454046db91ee 0x134421b89068dcb))) (q (q (w 0xe242b846ff89a6 0x7cc2f847238676 0x1d5e1f285b08eab 0x52a3adc075017d) (w 0x37c225475f814a 0x8403c81748ecf 0x230605b814c8ed7 0x1dec463c3ab0ee9)) (q (w 0x2a7e1a3840c94f7 0x2f7a550c3b10ef5 0xeb43c24ac588e2 0x2b560dc820295a7) (w 0x1dea57ac3ad0ee9 0x11fc55c4b418756 0x2a8655087849573 0x5da5a2c1d10581))))) (q (q (q (q (w 0xb442f14b478076 0x2abe55788d29837 0x292a60fc1d50581 0x225c1014c218836) (w 0x38407286029847 0xb2c46e88d2984b 0x38c0738600984f 0x126c24b833a9853)) (q (w 0xc12616c4cf1857 0x96c1604c2f858a 0x26b2619c2bd1863 0x3c4904c358592) (w 0xaf261bc77f0026 0x11cc5454c3981f6 0x30de0048c369877 0x30f61f283dd0b19))) (q (q (w 0xe8261fc2210431 0xf741e64c418972 0x2a240d3821c9887 0x311612d85f29513) (w 0x280a623c4bd0bf5 0x26dc10e4a0387c6 0xf7458f49b78436 0x312612082b8963f)) (q (w 0x312e08080fd1241 0x14dc298838506e9 0x30de3bf8c36989b 0x17d2627c24b0575) (w 0x69a628c1ef03e6 0x23345f241b18362 0x163a629c7731242 0x103262ac2410b46)))) (q (q (q (w 0xae262bc14b003e 0x80a62cc2bd00f6 0x7d40254c5b8c66 0x1ac262ec1270252) (w 0x22844904c5f81be 0x36c09b4c6180ea 0x31962b383a298c7 0x319e38d83b10e21)) (q (w 0xb44358863f13e1 0x31ae495846498d3 0x28a221ec43d0bb1 0x2282511ca2317b6) (w 0x1dac2064bdb8ace 0x6c0bc4c6d880e 0x8842ba4c6f80ee 0x31ce319820698e3))) (q (q (w 0xbf263ac8dd060d 0x31e60f78c7784b6 0x5e263dcc0f0819 0x97c1264c7d80ee) (w 0x26da63fc5950b1a 0x5aa640c21d0076 0xd3c1a44c8381a2 0x321e2078409190b)) (q (w 0xeb43f84c89878e 0xf142ca4c8b905e 0x163412f8594991b 0x9342ca4c8f878a) (w 0x2e4a648c3c5191e 0x5d410e4c93839e 0xc845184c9582ee 0xf742064a31863e)))))) (q (q (q (q (q (w 0x271a64bc3470a7e 0xe242ad4c998aba 0x326664c85fa9937 0x2b4629b8ad10a5d) (w 0x1ada64ec0b1028d 0x2eea64fc6c30162 0x65c3114ca19466 0x184c08d41978336)) (q (w 0x1292309c2ab0c7a 0x188e2f985f10712 0x802651c56317fd 0xd442064897912e) (w 0x15743504ca586a6 0xa6a654c5fb194f 0x32ae52f8261061e 0x32b60f681f90081))) (q (q (w 0x103c204801f1909 0x119c1c48534990b 0x7dc2ad4caf86ce 0x328400e8bba9963) (w 0x32d601b81de9967 0x32de39e83b10ce9 0x32e605a80af11dd 0x119a5c2cb850575)) (q (w 0x32ee52883cf07be 0x32f6002800d0181 0x163a65fc3df079d 0x6644154cc18d42) (w 0x308e61183089987 0xe8a1a1c55f0685 0x33162af8a7106a2 0x2c82663c5530be9)))) (q (q (q (w 0x25ca57bc59f15ee 0x20c08c4cc9869e 0x167c546408381ba 0x332e281857081bb) (w 0xac41264ccd8abe 0x17c41c1825b0a6a 0x14d2667c5470bde 0x17bc2f884570562)) (q (w 0x276e2f689da99a3 0x334e29b85f908cd 0x1486290845d0bf5 0x276c2f982b319a5) (w 0x17ec22885f293b7 0x14844ed85230562 0x2f0459088d919a2 0x163403f8ccf0646))) (q (q (w 0x276e61e859f0b1e 0x2c845f984290535 0x9342f88cd105be 0x276c0c8818b09da) (w 0x163403f8ccf187a 0x17c2214c59f0b1e 0x13ac4bc854905ce 0x297c2ec88d904b2)) (q (w 0x1634191807f0852 0x14da214c59f0b1e 0x1e4a4edc531070a 0xea43d64bf3875a) (w 0xeac4174ccf8f66 0x334e1d487b299a3 0x33563ba85c50fed 0x212a66bc2d71365))))) (q (q (q (q (w 0x20aa66cc7850b8a 0x33763bd8cdb8b8a 0x335466fccd90752 0x338e1d487bc99c3) (w 0xea4661ccc30ef5 0x339e048898099cb 0x190c2e383090f5d 0x247648e813710d6)) (q (w 0x1ddc674c5c30f01 0xb5c376491d923a 0xd9c242846699d7 0x171441c4ced895e) (w 0x2472678c77f19df 0x14d42a58009052a 0x35415b810502f2 0x280c1b38ced1706))) (q (q (w 0x10dc2578cf10866 0x1fc46c82590646 0x24762c683c50b1e 0x25e42a581cb0a69) (w 0xcdc1b3843f0532 0x2012679c259065e 0x33d62e1880f0752 0x33de40585c70f01)) (q (w 0x33d467cc5c50ee9 0x33de1b58cf599ee 0x33ee3c283a90ef5 0x33dc5d1856319e9) (w 0x10a41e2891d19e6 0x1fc46c8c3d0646 0x51a48ec58f0b1a 0xa544bc4cf381de)))) (q (q (q (w 0x1dd267bc259174e 0xea44254cfd99f6 0x3382680c82b19ff 0x2c8421383f91556) (w 0x247661e858d123a 0x1e4c38580d90dcd 0xcec0d989909a07 0x31540e584ed12f2)) (q (w 0x117446c852f0a6e 0x15741fc8b2116fa 0xc8c61e891d15e6 0x11762c7858d00fe) (w 0x24762ae85450a61 0x2df63bc85c71005 0x25e40e5891d1451 0x1fc46c8a5f04b2))) (q (q (w 0x176427583230b1e 0x1c42682c58d08ba 0x34263858d078752 0x170c4254d0b8e36) (w 0x333e66787bc9a1b 0x14862c685211641 0x1ef4687c3b10f65 0x1c5a689c9811a23)) (q (w 0x344c68ac7010b8a 0x345e01e83749a27 0xf142fd82bd097a 0x7dc68283310a42) (w 0x72c4ed85370a62 0x297c12c897911b2 0x1fc22e85d909d6 0x14862c7858d0646))))))))) (q (q (q (q (q (q (q (q (w 0x12aa682c8911055 0x346626784d3023a 0x23640fb82bd19c2 0x2c2c0538d129a37) (w 0xb9416d84ab0536 0x158c2148d1b03f6 0x22c1e28331065e 0x72c48e8a29194a)) (q (w 0x297c12c897911b2 0x163c2c6832300fe 0x17e422e85d909d6 0x345c15e4d138a42) (w 0x72c0f981ef0a6a 0x14d401983749a2f 0xf1468b8d1303f2 0x1484514832f0ac6))) (q (q (w 0x25e446c81cb123a 0xc8c03f8a5f04b2 0x1764275858f0b1a 0x2ef44254d1388ba) (w 0x34425dec3b10ff6 0x345e32e864b060a 0x203c68dc3a90fd9 0x2ef668b8bbd1a3b)) (q (w 0x201419f8d170725 0xb0c5de882b0fe2 0x115c67b82bd099e 0x25e40e5835708c2) (w 0x236419184eb04b2 0x170c402445780fe 0x33de686880e977b 0x133c67a4d0d8752)))) (q (q (q (w 0x14d40fb82bd08b2 0xcc46898b2108ae 0x14842fc85631452 0x13ac4bc81cb123a) (w 0x297c2ec88d904b2 0x163403f832308ba 0x32c415e44578b1e 0x19b222ec9db0a62)) (q (w 0x1486420800f0012 0x33d6111821f0011 0x1e6c00780090e51 0x345e08282c09a27) (w 0x1e8268fc1a70429 0x5d410b4d21875a 0x64c007800902ee 0x34961d4883e9a47))) (q (q (w 0x2d5a683cd070e35 0x2d5e10c8217006a 0x344a693c3ab0f25 0x13044e14d138026) (w 0x34a608082bc9387 0x348a695cc5916ad 0x34ac15e4d238026 0xf42696c1c31a57)) (q (w 0x1942697c45907be 0x4c38a8009001e 0xfa42d74d318e2a 0x4c3954d338be2) (w 0x34d63db8009001e 0x34de2b0822116ad 0x34e60d180a904f1 0x235269dc56118e1))))) (q (q (q (q (w 0x85a69ec58f14a6 0xeac3d94d3f8ac2 0x350e2b085769a83 0x7f42b089fb0221) (w 0x351e0f685749a8b 0x1ecc6a4c3ab0f59 0x3536068814a9a97 0x1caa5b5c4bf16d6)) (q (w 0xaea6a7c0fd0202 0x1eba6a8c2c103d2 0xae219fc7b9067e 0x6bc10b4d5384c2) (w 0x34cc5e34d558366 0x2f2a699c2e70a92 0xf7c1e64d5785ce 0x279e4f385ae9ab3))) (q (q (w 0x76c1c485610aad 0x356e46d85f30be2 0x7b42ab856103b5 0x356c19a83e90bea) (w 0x357603d82789ab7 0x26da6afcd270f31 0x20fa6b0c21d038e 0xeac4004d638762)) (q (w 0x359e1d587fc9acb 0x35a63ff83ad10b9 0x1e626b5c54f1a75 0x278415e4d6d8756) (w 0x13044634d6f8386 0x35ce1c6804a9ae3 0x8526a9c2591aa5 0x16b26bac1b3035e)))) (q (q (q (w 0xeac4e545ad93ce 0x11c423986fa9397 0x12d40ab814a93cf 0x2dae0528b6a9aef) (w 0x9400e8d4d18d9 0x3f415b817704f2 0x29425f89550076 0x5ac21382a49af3)) (q (w 0x35f61d486e69af7 0x1fbc6bfc3a91041 0x1be420d86b29b03 0x209420d86c49b07) (w 0x361e652850e9b0b 0x15da5f9cbf30f41 0x17542c64d898abe 0x11cc36f4d8b8812))) (q (q (w 0x15042b94d8d8f32 0x181433c81729b1f 0x1816212896882e7 0x19e60ac84bf09a5) (w 0x347a4b4c3c9190d 0x3f464e4d919aea 0x299c1bb4c9d897e 0x14c0a6437788d2)) (q (w 0x365625f8d93816e 0x1fdc6cbc3ab1055 0x366e1d5882c9b33 0x196e224833d0cb5) (w 0x20d26cec3ab102d 0x2e44a54d9f9aca 0x368e0d182789b43 0x369614782950011)))))) (q (q (q (q (q (w 0x27546d3c9cb138d 0x36ae2b085671b53 0x284a6d6c5651899 0x27e41e84daf870a) (w 0x36ce08282bc9b63 0x1fba6dac05f0299 0x14b43504db78756 0x106c1d486c09b73)) (q (w 0x36f61d587fe9b77 0x11fc4134dbb9b76 0x36ee6dd88789b7f 0x279e4f38dbf0dd5) (w 0xaf26dfc3b110b9 0x37060808149006e 0x31be0a48c6f0575 0x31ba6e1c59f0be1))) (q (q (w 0xec43634c6f9b82 0x371e1d686c09b8b 0x1b026e4c3890aad 0x37363638dcb8756) (w 0x64a6e7c2e30571 0x7446d64dd18446 0x228e2b288a29b5b 0x2cc26e9c1d10a6d)) (q (w 0xeac3f64b318b2e 0x375e6db88169bab 0x376641083ad0fdd 0x12aa6edc3ab0f8d) (w 0x26526eec32f0662 0x3774268499593ce 0x313c03e85909bbf 0x17c46e485f29bc3)))) (q (q (q (w 0x378e22c8d589b93 0x37962048abf0179 0x17e40f681f3042d 0x171c14587009bcf) (w 0x7726f4c70d126e 0x35546f5c21b006e 0x37b60d981af030e 0x30e227ec4fd0ad9)) (q (w 0x2d8c3494c3985d2 0x140c2bc4b638a82 0x37c601e810a9bdf 0x15e26f9c50f0af1) (w 0xeac3854df58366 0x37e628285769bef 0x1c746fdc5bd0e2d 0x37fe2e287009bfb))) (q (q (w 0x1c02700c5410be1 0x16fc38e4e038b8e 0x2f9e5f384c69c0b 0x1132703c35b0e1d) (w 0x170c38b4e0986b6 0x12c45784e0b8e1a 0x383607d846495e3 0xf445b880070691)) (q (w 0x384617a85f29c1f 0x26ca709cbc11885 0x6f44564e15837a 0x385e0de8518915b) (w 0x1c6a70cc4710e1d 0x18cc3354e1b875a 0x387e23585f49c3b 0xe72710c03d0229))))) (q (q (q (q (w 0xbdc2fb439d873e 0x105c363439f96da 0x105441944178826 0x1b0a2fbc4170da2) (w 0x3062711c8050836 0x942712c0af1aba 0x389e12f858900fe 0x17de2fb8e231025)) (q (w 0x1fb2714c35b10b1 0x23ba715c6c1082a 0xd445644e2d9296 0x1a842ca4e2f880e) (w 0x38ce01b82169c63 0x34c271ac5650bf5 0x166a71bc2ef05d6 0x38cc10d459b83a6))) (q (q (w 0x17d40178d729c67 0x34c26b9c129025e 0x1c5a71cc295051e 0x2c464a4e3b8b6e) (w 0x40407e8e2c9c7b 0x331271fc0b911a2 0x4c00b4cc5865e 0xa3c41d8da5001e)) (q (w 0x10fc2ec4da5852a 0xccc277833909d6 0xaf40e78c7c9c83 0x40ce4e438576) (w 0x19f433f8627064e 0x627181ab0382 0x134a0cec48911c1 0xbc02541ab9426)))) (q (q (q (w 0x280a025c129025e 0xcd421f41c1884a 0xc94327443f865e 0x189e191876a89c7) (w 0x34ba327c3fd163d 0x13b42ac467d80fa 0x10b625b842c8ab3 0x32e233fc56512ad)) (q (w 0x12fc468476b8172 0x105e20b8e2291a3 0x288234dc3210d35 0x12fc47449578646) (w 0x1d3e2b1874e91d3 0x275a501c4bb151d 0x4c4bc49d7897a 0x288625c8aaa92f3))) (q (q (w 0x363a547c4bd192d 0x2ec6d14b1f8aba 0xe9625e83a4992f 0x2f0a442c4bd1109) (w 0x12f406b4bc38666 0x1d4625e875081af 0x34ca65cc3231c25 0x15942cd4d2f831a)) (q (w 0x22e600588b88b37 0x2bb253cc91314f1 0xc6c1dd4aed930a 0x16a619c85a88777) (w 0x2a22326c4e70c99 0x63c1cf4a898ace 0x2ace2598ab2873f 0x1d8a541c18f1505))))))) (q (q (q (q (q (q (w 0xca455d4763865e 0x5b60b681969577 0x35ea0cbc5610bf5 0x140314d3381a2) (w 0xfc1ba406180c2 0x2a42031c52f0a62 0x12e452c4a91895e 0x275e2af89d694b3)) (q (w 0x30524bcc19312f1 0x10ac06b4c15897a 0x35ee1258de081af 0x38fa649c00d1925) (w 0x12e43b14d8f897e 0x160e16885828ec7 0x267255dc32f1575 0xc8c5cc499d897a))) (q (q (w 0x368e0f685569733 0x378601e845b06f1 0x163a689c79b1a25 0x2d9a709ca530b66) (w 0x68c5dd4b678036 0x14003810a9c47 0x39162e1879c9c7f 0x2cd2010c0210295)) (q (w 0x310259ac14d000a 0xeac3734e4786d6 0x38cc0f681dc9c93 0x9ec6914e4b842e) (w 0x2c62727c2811c9b 0x13b40314b1986b6 0x13a4729c3371ca3 0xa0413d8b2e9cab)))) (q (q (q (w 0x13ac2768572965f 0x39661a4840c9caf 0x306272dc5610ae9 0xfc1d04c1981d6) (w 0x27ae25a89ea9cbb 0x1ffa72fc3ad0fed 0xea44154e61875a 0x20aa732c7f71cc7)) (q (w 0x12ec2fd4e678762 0x39ae4bf8b209cd3 0x75a736c0a5028d 0x39be298852f007e) (w 0x39c602b80510ca1 0x39ce29889db0ab5 0x33d400780131929 0x39d610f82230326))) (q (q (w 0x33d400780130ca5 0x1a7a73bc223043e 0x2114004800f0026 0x87c13d82851cf3) (w 0x35740a64e7b8366 0x2bc2fc820d0416 0x8361b68c408417 0x23bc3b584bf12a9)) (q (w 0xdac5604d5d8016 0x39fe2a785749cfb 0x432740c3e10811 0x1d405e4e8380ea) (w 0x2d2448085e09d0b 0x3a2625784669d0f 0x3a2e16d82d91a45 0xaea746c0750575))))) (q (q (q (q (w 0x6344c78ab5956a 0x37dc3884e8f85b2 0x3a4e2ae85749d23 0x147274ac2471a79) (w 0x153c2fa46858d0a 0x3a6625e8a169d2f 0x17ea74dc6a11c25 0x141c2bb4e9d896e)) (q (w 0x153c2d68bfa9d3f 0x3a8e0f682b89d43 0x284a752c4870be9 0x138c7274ea78936) (w 0x9c415c4e4f89d2 0xeb43fe4ea9842a 0x5ea756c85b1d57 0x13a4004800f0026))) (q (q (w 0x3ac611e89789d5f 0x3c759c01302e9 0x166442d4eb58326 0x11d4412459990be) (w 0x10cc2674eb78df2 0xaf401e810c9d73 0xfa45114ebb98b2 0x3af62c48de49447)) (q (w 0xd2e1a5831f0735 0x258a104c2090741 0xcac5d149638ace 0x11a25d1c3250642) (w 0xf142c64ebf8972 0x3b0e1e28abe9d83 0x119a762c08f0c05 0xdc45284ec781f6)))) (q (q (q (w 0xaf41728eb09d93 0x137c29a4ecb8582 0x3b3e12382b89d9b 0x17c2768c2650b1d) (w 0x19f42f94ed38b5a 0xd3c50446a38d46 0x2826204840f12aa 0xb6c0e58ecf1a5d)) (q (w 0x9841738d309dab 0x3b6622c83cc9daf 0x37247698c130b5d 0x3b6e22d8eba9827) (w 0xae4160803513c1 0x3b7e0f78e329dbb 0x1ad2770c5650a6d 0x7cc7694ee3815a))) (q (q (w 0x7cc2984ee59826 0x1d43284ee79ce6 0x112c59885e09dd3 0x3bae2df870c9663) (w 0x3bb613f82891d5d 0x1d5c2d883e1157d 0x1d5e17182ba8b63 0x27f256ecadd1519)) (q (w 0x134a777c03b007e 0x2dc64f4ef182a6 0x4c35b4c9f87de 0x1b2400486c9001e) (w 0x3bd658985909de7 0x316253bca770be5 0x240bb4ef78386 0x6bc0c98ef98026)))))) (q (q (q (q (q (w 0x384a77dc27904c2 0x3bf614282811d5e 0x3bfe25b84bd0fdd 0x4c00780090e65) (w 0x16f43294f018fea 0x3c162de87809e07 0x232a783c6331195 0x16f440e4f098c5e)) (q (w 0x3643754f0b9046 0x3c3e09b88bf1e1b 0x15c2788c5bd0f39 0x1bca789c4eb09da) (w 0xaa415581bd01b2 0x3c56787861911fa 0x205a78bc5e90af1 0x3c3278cc7f106b6))) (q (q (w 0x170461b4f0d81d2 0x4c004866d050a 0x13b44bc895f001e 0xa54147854f1d5e) (w 0x3c761ad8a809e37 0x194a78fc2df0571 0xa1461b8f218b8a 0x30da791c28f052a)) (q (w 0x3c9e1428f258b8a 0x17c2794c28f052a 0x3ca441c4f2b85be 0xa541478f230012) (w 0x3c8c677800e9e47 0xa3c14a8285186e 0x4c793883899df 0x33be147829519de)))) (q (q (q (w 0x2132791ce571a45 0x2443614f278b8a 0x2b0c2f84f298136 0x3c6c67782f10452) (w 0x1db40de87829587 0x1cf4239873a99df 0x3c00980090d1a 0x4c004873c9e37)) (q (w 0x3a436a4f2d801e 0x24c3bb4f2f81be 0x22fa794cf290d72 0x3cb2798c203115e) (w 0x243294f2d9052 0x20e4799c00f0026 0x148600985209e6b 0x24479bc199130d))) (q (q (w 0x3cee0de8f309e73 0xf145338a0908c9 0xd4c2164f3d896e 0xdb47174f3f86a2) (w 0x3b0c2c8807702f2 0x3cfc19d869b07d2 0x299c4f48f3d13fa 0x3d061e284b708ca)) (q (w 0xc0a7a1c49d099d 0x9045bc4897912e 0x3d1e0dc82009e8b 0x6fa7a4c01b028d) (w 0x6fe15482ab0056 0x18727a5c38d0ab5 0x29b45a44a2f945e 0x140431b869c9e9b))))) (q (q (q (q (w 0x1762280c25502e2 0x212231bc4ef09d6 0x81446587830332 0x385e29d8e168d3b) (w 0x3d3e15c8271042d 0xc94191832d15d9 0xb6c0e48ece9ea3 0xb5c23a8e869ea7)) (q (w 0xa4414c8f009d0f 0x3d5e12385909eab 0x76a7acc0770811 0x23927adc4e30a5a) (w 0x63450e4f5d82ae 0x307660e844c943b 0x200a723c5631c8d 0x3d860748f5f8b72))) (q (q (w 0x4d4045891504f1 0x190c0d7886b0c72 0x94c1628c2f054a 0x94e17f80c5053e) (w 0x99415281a902fd 0x11ac237846d0be6 0x172c3248673098e 0xb1c40a830905fe)) (q (w 0x1f2406282c30596 0x200c5968735100e 0x94c0628417100a 0x29a20bfc5cb1ec2) (w 0x3d840bf81a99102 0x12d40ac814882ff 0x19ac31088be84a7 0x2012162c44d053f)))) (q (q (q (w 0x31bc0a342c78762 0x11b632188d2882f 0x11be23d84770ca9 0x200a23bc597172d) (w 0xb1c407447b917e 0x31be0e78edc972f 0x4d276ec0f311dd 0x17144054f618116)) (q (w 0x3d960dc89b29ec7 0x11227b3c47f0dd1 0x3546134f698776 0x26e42e78a4a9ed7) (w 0x3dbe00e84a89edb 0x1dda7b8c0e9184d 0x3643744f639ec6 0x89411087369ee7))) (q (q (w 0x150c1b185329eeb 0x3de62a28c709eef 0x14cc2358539155d 0x150c1b38532955f) (w 0x3df61d4880e9ef7 0x26b47bfc86b117d 0x22fa7c1c2cb1f03 0x25627c2c63d0c12)) (q (w 0x294c1e64f8781aa 0xeac4024f898b2a 0x14542264f8b8fda 0x165c59e45158bc6) (w 0x25945984b3d8766 0xbbc39b4b31925a 0x3e3e31081369f1b 0x3e327c8c28f1189)))))))) (q (q (q (q (q (q (q (w 0xeb43f642eb85d6 0x37562608dd49f1b 0x15845cb4f938bf6 0x36423f86129f2b) (w 0x167c462461385a2 0xf641dd4f978be6 0x3e6e1648b2c9f33 0x29b421c4f9d81b2)) (q (w 0x6c600e81b09f3f 0xc027d0c4510b21 0xb2406c830190de 0x149428b880c9f47) (w 0x149629c84d706ae 0x35407484671005 0x163c29285ee9f4b 0x3e9e23987668a4b))) (q (q (w 0x1cda26ac43b09a9 0x3641554fa98a9e 0x2aa655484649f57 0xbe27d6c5030aed) (w 0x167c2f94faf83d2 0x3ece2f385d89f63 0x6dc2b08b1f1bd9 0x1cda7d4cfa9163f)) (q (w 0x9b41544fb585e2 0x272462042018402 0x802136c36b15a2 0xb2c23688890c72) (w 0xe2419d4201837a 0x2d2a7dbc5751322 0x10cc2694b4b8452 0x238647084851f73)))) (q (q (q (w 0x3eee268849b1f71 0x1dda7dec01b00bd 0xbb47da47778b8a 0x9b62b1826c9f6b) (w 0xcc419a897f1579 0x3f0649585f29f7f 0x3a4a7e1c07f0499 0x3ca43864e938a82)) (q (w 0x3ede1f18fb69f8b 0xb247d8849d0dd1 0x54c7dd4fc78586 0x202416486e91f93) (w 0x2cc27e5c4b50f96 0x286a7e6c47101d2 0x16d44084a1b8766 0x20442da88129f9f))) (q (q (w 0x3a448a8fcc9fa3 0x145628a82ac9f9b 0x3f327e9c5670bf5 0x234c32186450c72) (w 0x3f4c7eac4b91006 0x20143ca88150596 0x3f5e1ad8aea9fa7 0x3f6613f82890e6d)) (q (w 0x2b9a7e9cfd31f15 0x140c19d87370786 0x15dc2a285430a0a 0x3f6e3e588090aea) (w 0xc9e19386610839 0x14ca20ecfd30e19 0x3852330c1e703e6 0x2abc7d24fd38596))))) (q (q (q (q (w 0x21ac4d981370372 0x2abe16583070c86 0x20547e98aab1019 0x3f5420e87590f2a) (w 0x1c343ca88150596 0x1bc2804fa5900a 0xaac22585e107ae 0x186447e8965125a)) (q (w 0x3f5623880e9117e 0x13dc1c98357155d 0x38400c80030bfe 0x222432c8137040a) (w 0x21b432181bb10d6 0x1cd43e483071366 0x10743ac8fa50fda 0x22f42e5857b0e1a))) (q (q (w 0x3d8c13588150596 0x2efa001c55d0f2a 0x6ee2ba85770aa2 0x1d640018e151019) (w 0x1e5440a82cb083a 0x20147d287ed1efa 0x198427b8b8e8007 0x646128fd90b92)) (q (w 0x19644068137040a 0x190c0de886b1112 0x1f2418389b310da 0x1d647d287ed0e6a) (w 0x172c2bd870d083a 0x9ac40a82cb117a 0xc2fc87951ec6 0x3f547ed88028b93)))) (q (q (q (w 0x22f42e5857b0e1a 0x9ac40288150596 0xc2fc87951ec6 0x3f4c40640038b92) (w 0x10743ac80030b93 0x1fb47be8795102a 0x2ac2001c8051f4a 0x3d8c7ec82211332)) (q (w 0x11c445e8795102a 0x20140018e691006 0x6f4154441d902a 0x5f412a823b0bff) (w 0x17841c083db0c9a 0x191431c892d0bc6 0xb2c1838ac50c86 0x10743ac825588e2))) (q (q (w 0x201c3e48e691006 0x172c3ca8815100a 0x15ac001857b117a 0x15742e487588703) (w 0x20541c0841d8ac2 0x13042fd43818f2a 0x20147c980028b93 0x346a39acf950007)) (q (w 0x1d647e9880d0ac6 0x205440280030e6a 0xe1c0880f0f2a 0xe0640885bd1015) (w 0x22c43d40038006 0x201e045886c8e6b 0x31c2001c0030f5d 0x17c24ccc7370a9e)))))) (q (q (q (q (q (w 0x89458f4aaf84c2 0x2abe1328aae963f 0x2efe2a08d3b0e6e 0x17cc361845102fd) (w 0x964130827d0b22 0x26647b1879504ca 0x3f3c58f88130bf6 0x2de20bfc70d1026)) (q (w 0x5fc40749998d42 0x20442928a0a82ff 0xeac2da846b0fda 0x17dc3408673098e) (w 0x96413e86430c92 0x20147ba830904ca 0x2662292cf631026 0x3ea42ba499984b2))) (q (q (w 0x2c7c5df899918e3 0x5fc40985251f9e 0x5fe40780030f5e 0x3d8c13f8f7518e1) (w 0x5fe001817f101e 0x5fa292c09f11dd 0x2de20bfc759058e 0xb0c4d942c7847e)) (q (w 0x3f640f78e929333 0x2c7e2a08f631b86 0xfc0eb81e71cfd 0x2c7c26f89cd0a5e) (w 0x257a4e6c1fd0a82 0x190c4c5863915f2 0x2fec7ec4af9860e 0x2be4161898b0b3e)))) (q (q (q (w 0x2c7e3ca81bd1ec6 0x202c4e6880d0d42 0x1ebc00188bd172e 0x1a8457c417f82fe) (w 0x124c59049cd9016 0x262c2cf8fbf1f62 0x1a844e682c90dd2 0x6f43e588091016)) (q (w 0x158c68e4af9901a 0x3e540bf4bbf8aba 0x6f44e688bc98e3 0x20343ca8c710eb2) (w 0x2014001817f177e 0x2be24e6c2c30f5e 0x1e5440586a1163e 0x31c43ac89cd101a))) (q (q (w 0x1ebc4028bbf117a 0x1c320bfc17f0006 0x17ec25a84af08f6 0x234c321886b0f2a) (w 0x1ebc3ca881502fe 0x27360de8c2688f7 0x11b257cc64b11a5 0x2be43354b1f90d6)) (q (w 0x2ca6594846c95f3 0x3f625dfcf7f1005 0x1a8457b4c718a9e 0x3f2c798870c95ef) (w 0x26b45df87949a37 0x12bc25a870d0f5e 0x27925dfc5fb02fe 0x2edc57b49e586b6))))) (q (q (q (q (w 0x1f2c404859f15fe 0x2ede55d890695ef 0x1f2c4048fbf1641 0x3f1c1c04d1d8b3e) (w 0x11ec3d78795177e 0x133a23dc8bd02fe 0x10743d74bbf93b2 0x159c7c6441d902a)) (q (w 0x3dd62b18f8c9d27 0x3a4c3ac88cb101a 0x203c46986431112 0x1ebc3ca8815083a) (w 0x34741c0441d88f6 0xe062b084e30aca 0x136428e8f070d11 0x2bdc1ad81bd1022))) (q (q (w 0x31c43f6880b101a 0x5fc7b1855f0aba 0x1e54401841d08f6 0x6f468d89b289b3) (w 0x13644078f75101a 0x1e5445e83810eb2 0x107423d817f0f5e 0x29dc7ec43819006)) (q (w 0x202c7b1898b0b3e 0x10741c088bd090e 0x18ec156417f82fe 0x302a1c0c1bd1196) (w 0x338c3d6441d88e2 0x13662098dbc88f7 0x18ee2dc85bf10c1 0xeac41284b90ffd)))) (q (q (q (w 0x2bde2388a628eb3 0x2f9a605c4b9118d 0x12e46a44c7188e2 0x2e6e0e78b9a9a37) (w 0x1ffa68ec5b91049 0x16e43e04e938b72 0x3df61d58f009eeb 0x24007817504f1)) (q (w 0x3dfe75881930026 0x4b27c6c3b110bd 0x3e567658f9383d6 0x190c435813701aa) (w 0x1c7c73c82e50612 0x3e960b385b9108a 0x1ec27cac2e51f29 0x35407d813715ee))) (q (q (w 0x1f0469a84131f2a 0x3e943db87050f86 0x13642634af782ce 0x192c1848f7489b3) (w 0x12ec4ca84d90cee 0x33457b84c1029e 0x230e461827d050e 0xaec16081e905f9)) (q (w 0x4e4457820695ef 0x3e560f682bc915f 0x2cc430c4fa583ee 0x187e461861e9f53) (w 0x2b62461c4111495 0x11bc2634fbf8822 0x131c1fb8ab688df 0xfcc5d84fc79516))))))) (q (q (q (q (q (q (w 0x302a1f9cfc707e2 0x171c6744c0b8b8e 0x3f2e161886c99d3 0x21327eac4b91ac9) (w 0x91c7edc5c30b7e 0x3f7e23885e09fbb 0x187e30f828b19d1 0x1b9a2a5c54b0a65)) (q (w 0x28bc09c4fe185ae 0x16242c584569fc7 0x152e0e5854a9fcb 0x8727f3c4c11a91) (w 0x171c3bd4fe980ae 0x91c2df88309fd7 0xfc44b28b489fdb 0x36c6318fc70c32))) (q (q (w 0xfbc2e38b7d0dba 0x56c60589951252 0x318a701c1551c06 0x318a7e3c4c7111a) (w 0x11fc6b24fef8c42 0x1fda724c4d91c92 0x36c5324ff18756 0x380e1418e0294cb)) (q (w 0x187c1418feb0c3e 0x104c25c88248c3f 0x129a26cc4c709b2 0xaea7f5c14f0976) (w 0x59c7f9c123023a 0x59c7ee8ce882cf 0x380c0b3c61f1fd6 0x171c7f6877a9c07)))) (q (q (q (w 0x3fac18782ba9fd7 0x59c0ad84a708aa 0x36da0b3c61f1c06 0x231a30fc4c708e2) (w 0x59c0b484c10b8e 0x380e1d4885282cf 0x1ad27f5c61f1ac9 0x2561f78f29012a)) (q (w 0x59a7f6c093111d 0x3c77c41679fba 0x13b42f84ef98326 0x3fd62cf8b209fbb) (w 0x257c7fbca5f1d5d 0x3c0864ff98b3e 0x3aec2994ffb8026 0x12e42fc81cb0a92))) (q (q (w 0xb8c7964ebb8982 0x12f47b14ffd85ce 0x21742a088569fff 0xa1c13e8f7ea003) (w 0x3a8e1738ea2a007 0x17c275dc2e71d75 0x2992802c2e304ca 0x26144204a6588e6)) (q (w 0x40263048c62a00f 0xae27e7c2471f9d 0x3db4161862b15aa 0x3f3e40a84711f9e) (w 0x7b453b84550579 0x2ad415c500b85ce 0x17d422a82ba956b 0x167c7d08ade88ab))))) (q (q (q (q (w 0x148642085209f43 0x17e47578ef90a61 0x2e961738ba4a01b 0x272a7cac2e71f29) (w 0x14142b8500f8aea 0x404e1738e96a023 0x2dea80ac3a910b9 0x14ca294c03f0a52)) (q (w 0x3b4a5bdc5f906e2 0xaec4bc82471f2a 0x129448b4f959266 0x1eb280bc3370672) (w 0x11c4410501993f6 0x17e4807501b90be 0x386670c8720a01f 0x81280ec3ab19a9))) (q (q (w 0x2604321888904de 0xd4086426f8612 0x1bd406d8820a03f 0x25e477c82c0a043) (w 0x40961a4840aa047 0x190a813c3ab1235 0x11cc7cf48a7914e 0x40844108853026e)) (q (w 0x318a814c6f50e36 0x40b6239902b9f3e 0x40be77c8ffb0581 0x15d2453c8a70611) (w 0x11e432a50318bf2 0xb0c453447988fa 0x40ce2db882a88fb 0xeac41950359066)))) (q (q (q (w 0x40e606a8bf4a06f 0x1b9c40082d71ed9 0x12dc4ca87f10ffe 0x3a45a188bea077) (w 0xfce07483f29687 0x5fa81ecce902fd 0x1924184503f9c8a 0x410e2e18850a083)) (q (w 0x1b9a822c5bf0ded 0x31c2823c7ef01be 0x6d411650498826 0x412e3218308845b) (w 0x209c826c881117d 0x104c237504f8596 0x1ce43e68827184a 0x22fc09b88251032))) (q (q (w 0x190c324886b0ce6 0x413c43683070132 0x16e479d90008133 0x3e0416183b10bea) (w 0x104e68e83f308d6 0x1be27c0c5b91b79 0x130449b50018b72 0x41462e187b8a09f)) (q (w 0x6f43dd505382fe 0x415e8268efea0ab 0x415a7fcc9791ff1 0x16ec37c50578756) (w 0x12f46fb50598dba 0x12f4748505b897e 0x417e25e8d4aa0bb 0x4186401809b0ef1)))))) (q (q (q (q (q (w 0x1e023bbc5c30eed 0x1ddc44081390136 0x202a3bbc7771016 0x1dda831c98b1fb6) (w 0x41844c047778516 0x39e4824874aa0cb 0xa1c13e88a705ca 0xba44534d1d9a3a)) (q (w 0x13744628d1d114f 0x204c4538fce9a3b 0x13744628d1d1006 0x3a4a3bbc4b90eee) (w 0x130c3f68c0b0516 0x318a3bbc1310eee 0x302e32186dd10d6 0x34764c083090136))) (q (q (w 0x1b747e7d0092081 0x1ddc68e9064a013 0x260268ecfff0972 0x34743f687750136) (w 0x11e444080969a3b 0x1f34375809789b2 0x400223cc8190e72 0x19dc25c84791f9e)) (q (w 0x3f3c374447990fe 0x12e414584791006 0x19dc145809688f3 0x1fcc373844510fe) (w 0x130c3f687c50e62 0x4c43bb8d1d08f2 0xae47518ef8812f 0x13660bd8f8888f3)))) (q (q (q (w 0x3b72398c1c90579 0x1c086477781ee 0x3ac43ab4d1d800a 0x25e48174edd801e) (w 0x42408387329fff 0xaf40f58124a003 0xb94398502f85ca 0x25e1d580968e63)) (q (w 0x408e17182e72045 0x452820c25f12f1 0x40f2824c005000e 0x8b42b8503d812e) (w 0x40f2116c5f90aea 0x17e473f503d8516 0x410682085f2a0cb 0x2194833c47107e5))) (q (q (w 0x26449a5069904a 0x26fc42b40998972 0x2642098934937f 0x40f40bf84dd0972) (w 0x5fc81e8f81012e 0x12f466a4097812e 0x104e14580970133 0x66c07183db1431)) (q (w 0x4dc10285e109ee 0x222432c892d0f02 0x292c321864510d6 0x1de4238847d060e) (w 0x1374137877d0e4a 0x1e2c45390088337 0x66c25b826f0ef2 0xd220cdc4dd096e))))) (q (q (q (q (w 0xdd420588a7800a 0x104c0cd80969433 0x12f46de419b8516 0x3ac20cdc19b012e) (w 0x40ea209c5751f4a 0x6e476782e705ca 0x12a48018195112e 0x1fd42e585b50ffa)) (q (w 0x1ff281dc0ad097a 0x11f481d503d8b6a 0x40ee1738be288fb 0x12f42dd847d0ee9) (w 0x137404b819b0756 0x12dc82b87968337 0x41ae13784dc88fb 0x66c83590570ed9))) (q (q (w 0xbdc6e1506b812e 0x41343d2506d8a92 0x25c23e906b0516 0x16ec3bc447d8336) (w 0x415c2db879ca09b 0x25e04b819b08fa 0x20140cdc5c31055 0x28be517813688fb)) (q (w 0x20c482bc5bd1055 0x41be7c18834a0d7 0x25c66e828b2069 0x12e4260870e812f) (w 0x1c2c25d87eea0e3 0x247a838c3ab20e2 0x171c6ea5073812e 0x31326b8d0731ae2)))) (q (q (q (w 0x149c7354c4d8bf2 0x1e826eac5f10be6 0xa2c49b4e6b8752 0x41d63508d3ca0e7) (w 0x18ec7e85077848e 0x400a7e8d0770c77 0x2f8c1238d3d09d2 0x41cc0528fd10c76)) (q (w 0x1a847c44fd18516 0x12ec12382bb01fa 0x25c839828b0c76 0x41ee5f19002a0f3) (w 0xa2c83d8d2f2005 0x24cc83980a520f2 0x35c481f80971fa2 0x35c625f8d149a5f))) (q (q (w 0xa2c7e8ce3b0e3d 0x34bc6b89073897e 0x11c44284d2f812e 0x4400a86529ae3) (w 0x1fe429d87faa0f3 0x41fe1d48800a0fb 0x3d8a494c9291029 0x4c346508199d2)) (q (w 0x1e4a841c00f0012 0x25c82d4e6b9cd6 0xbd46895085a102 0x3db438f42f585ee) (w 0xb0c14587211c32 0x1ba2843c4bf096e 0x6544b05045a08a 0x422e14588bca113)))))))))) (q (q (q (q (q (q (q (w 0x91c8315087a10e 0x29480b9002a11b 0xb9c8398e0b0976 0x34bc04b908705d2) (w 0x12fc81f4d2fa10a 0x34be04b8d2f0e06 0x3c00480130ce9 0x2164238881ea07f)) (q (w 0xbec0fa8126a0e7 0x42160f78e7e83eb 0x16342c7807f11b1 0x16347e1858ea10f) (w 0x42461459080a11f 0x42442dc84c11b79 0x1c5c69782a702fe 0xa9c04b817f0b86))) (q (q (w 0x34be04b905b1a5e 0x25c38884bf08f9 0x7dc29840979a5e 0x36f617389789a5f) (w 0x1eba82dc0971a95 0x1ee482d84bd0b86 0x114c2fa4097812e 0x424645f8704a0b7)) (q (w 0x3c2609b8f090c39 0x1b82571c1bd15c5 0x334c3de509388e6 0x4256239843899a7) (w 0x1a160de868515d5 0x177284bc5b90f5d 0x79c77c50999202 0x3c120dac1b52137)))) (q (q (q (w 0x3c9c3c34f058b82 0x3c3c3874f279e0a 0xbc4750509d8f2e 0xb0416d8ef8a13f) (w 0x4dc6fb50a18576 0x3fbc33550a381aa 0x1fc456189c69fdf 0x25e40098f88938f)) (q (w 0x25c14b88c8a14b 0x1e7c45f8718a14f 0x42ae45f870aa153 0x39e2826d04d1049) (w 0x3722856c2f105da 0x28ba857c18d05da 0x11e422a50b181b2 0x25e47c444559266))) (q (q (w 0x9a6134858ea167 0x219437c8c5f1049 0x1ac285ac7a510ae 0x219437c871f01b2) (w 0x318c84e50b78f4a 0x42ee45f8720a173 0x12dc39b50bd8f4e 0xa0c85350bf9ffe)) (q (w 0x16f44244097812e 0x430625b881ca14f 0x3c3c85cd0b90dbd 0x20041d6885ea187) (w 0x431e2dd87a4a18b 0x17e46268e531df1 0x171c39b4e539d5e 0x4e406c872ea193))))) (q (q (q (q (w 0x3dcc3ca472f85a2 0x42a6854881e9ee7 0x205a865c2971189 0x169c6e450cd9e76) (w 0x250c08650cf831a 0x2b0c45e49438576 0x413e25e904ea1a3 0x434e26084bd1c15)) (q (w 0x3f3286ac4bd1179 0x170c40e50d791fa 0x1941ec8500a1b3 0x1d145a48a930bc2) (w 0x23f44b2892d0232 0xb4463186190c22 0x1de445f876c80cb 0x24cc809904087b3))) (q (q (w 0x1aec45f86b48e8b 0x16ec42e4a938d8a 0x171436550418f0a 0x1eba86ec6b921b7) (w 0x438625e90dfa0a2 0x153c2d382811cf1 0x11ac42e85f50be6 0x188433b84c70762)) (q (w 0xbcc04985b90272 0x169c1408736a1c7 0x203c2fa85f30a9e 0x439626383b108d6) (w 0x22fc09b90390f29 0x200c87286770c42 0x17dc179863b21c6 0x40e626281fd012e)))) (q (q (q (w 0x42ce0098eaf2165 0x4c00780090e75 0x1b0c2dc86d0a1c7 0x7f404b82852072) (w 0x40e625e84b9098a 0x12f481c8285126d 0x209453286f8a073 0x1ba45328802a1cb)) (q (w 0x1b42872d0e50b72 0x3f1a873c5b90126 0x1ba44018fc788e6 0xa142fb90e521ce) (w 0x12f426281fd012e 0x12f470584b92072 0x40fe41f903ea073 0x4382872c2291cfd))) (q (q (w 0xea47495039a072 0x43a62dc885ca1c3 0x3dcc09b50e1a1c2 0x42b42dc8fb4a1d7) (w 0x16e48728e789f6b 0x41961149064a1cb 0x43862fc90e521c1 0x1154872c2470c75)) (q (w 0xa1414090e088ab 0x153c40750e184f6 0x131c23583a90bea 0x3dcc09b886b0cde) (w 0x43843f6873708aa 0xa1414085f71f6a 0x7f404b84c304f6 0x6546394455898a)))))) (q (q (q (q (q (w 0x12a433b81b918e7 0x1ff404584c71d9e 0x3bfc2da8a6508e6 0x40a27b9c6e70ffe) (w 0x3dce25b8f730752 0x1ffa7dac16516b5 0x3dca814c6c10836 0x3ffc76a8fb51b76)) (q (w 0x12dc80b81fd012e 0xa0413d84c508aa 0x1b9c7e38efe9ee7 0x131c1d488aa9f6b) (w 0x3ed4861886b0cde 0x3a5c78d4fb5896e 0x21ac33784c708d6 0x12dc80b8fb52186))) (q (q (w 0xeac8144e97898a 0x25c7b98e971e37 0x9ec22a84c503fa 0x40b439d4e978502) (w 0x3c0048e53002e 0xbc478090830026 0x405c13d82811d2e 0x11562628455096e)) (q (w 0x3a5e3ff85b70fed 0x3dce3fb85bd0ff9 0x3f4222ac28508a9 0x1cda22ac455050a) (w 0x3f1e73c8fb58b72 0x124c2fa89cb0a9e 0x420e17984c50986 0x17d423c87451395)))) (q (q (q (w 0x21ac33784c708d6 0x3e5406a8933026e 0x4745ad447985e6 0x3be415c4745a026) (w 0xea443c874512f2 0x24cc7ca84792052 0xbcc26281fd012e 0x11e6140828504f6)) (q (w 0x3cca3a2c81b21c5 0x19bc263846b122e 0x1d1445f886b0b6e 0x272c8328e791a26) (w 0x1e92799d083096e 0x361454988bf0836 0x3e5683289ca9527 0x3e54779841b1cf1))) (q (q (w 0xa1414084791e66 0x13140fe809704f6 0x3c6c263445588aa 0x115622a8df688f3) (w 0x6dc2fc83a913dd 0x22fc3c649ef8366 0x40e422a8d489e67 0x2f4c79987b088ab)) (q (w 0x4dc3d780d5096e 0x3e547e34f338e86 0x9ec26084bf050a 0x40e677c8f1e9f2b) (w 0x3e52832c9331d62 0x115622a8fe70502 0x3e5685588bf209d 0x1cda7f3c4bd0f25))))) (q (q (q (q (w 0x2052841cf01097a 0x131c2388801097a 0x3e567ca886b0cde 0x3e547f3cfe70f29) (w 0x41a449a4f958756 0x413c834c3ef0b72 0x13147ca83ef0986 0x106c4324f95888a)) (q (w 0x12f478d50ab8da6 0x7f404b8f950bee 0x3f4278dc285098a 0x3e5633b8621117e) (w 0x3e5485cd0b90e05 0x430e33b8621088a 0x11142628995098e 0x12f48618478a1c3))) (q (q (w 0x13140fe80970bee 0x430e22284c5132a 0xeac871ceff0fd9 0x24dc3a186d0a1db) (w 0x19dc31083ef0b72 0xa147c090eca1df 0x41a44014f819e36 0x3e0425c84bd209e)) (q (w 0x361278dcf1b050a 0x3e0626285f7096e 0x427425b90eb0e19 0x12dc7b38814a1d7) (w 0x43aa7b3c4c5132a 0x3d9c26386770c42 0x25c7c090ef21d7 0x1aca877c4c503fa)))) (q (q (q (w 0x11fc40050f18e86 0x11c46b250f38dce 0x436440150f5898e 0x406e1d8901aa1b3) (w 0x43de26389cb0972 0x43e623c84712155 0x43ee36984151029 0x104e2fc8e570825)) (q (w 0xaec20982291ef9 0xfbc72484c301f6 0x9ec26290f721da 0x7f404b8f81050a) (w 0x104e1428f1b098a 0x104c7bed0f921e9 0xa1426281fd012e 0x3d7e7af88248827))) (q (q (w 0x131c7af84711231 0x104c25c84bd0bee 0x13140fe8097050a 0x16d44208f7e8827) (w 0x39e409c8e950116 0x1ffa87acd311d5e 0x79c807503da07a 0x43d485182bd1f4a)) (q (w 0x19dc142827b0c42 0xaea807cf1b0826 0x413c09b80d521ca 0x1884142900f097a) (w 0xa0478d84130cee 0x3c6e86190e08827 0xbbc4ca90ef098d 0xbaa807c4c50e8a))))))) (q (q (q (q (w 0x17dc80790e120d2 0x12dc7da42eba09e 0x39e420d841d0e8a 0x38dc3a58ef31a26) (w 0x13140fe809705de 0x43bc72490ea9c6f 0x13140fe80971f02 0xbaa71bce371e36)) (q (w 0x25c71b84b9097a 0x1482175c4c503fa 0x3abc73c8e950b6a 0x9ec14282eb05b6) (w 0x1bea175c2810826 0x36ec263441398c6 0xea47804e37898a 0x3a4c3f64e49a07e))) (q (q (w 0x3c6e82188149d27 0x1ba27c0c4150d95 0x22f27dac6f90b72 0xbae14282eb097e) (w 0x178a807d0e9101d 0x1ec2827c80120fa 0x1e343e18d1b083a 0x12f46a44d1b8e0a)) (q (w 0x346c20a8d498f5e 0x13140fe80970d7a 0xa68dc45505d6 0xbac68d84bf20a2) (w 0x2f4a001c4c508aa 0x11fc3d886e101f6 0x10547f64bd388e2 0x1c1435e84b70f5e)))) (q (q (w 0x346e26281fd012e 0x3cce7998c630dc1 0x131c20d827f0f81 0x1ec4799886b0cde) (w 0x1af43e18bd31a36 0x25c22a82eb0e0a 0x4aa5e9c4c503fa 0xaec15e816703d6)) (w 0x12dc17280fb0f5e 0x11c423f87b10dc2 0x59e3e184c508d6 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,8228085627016974958639),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(16,8191106557836413485191),(37,66498447197157976790245524),(48,113261375897743),(49,71939794188743398680805580),(50,2535598333874538718559335266623514),(65,85837127803408787347546131),(74,6715326495140123959319),(75,123160269013145),(76,122609976393806),(78,1013412731167121555),(107,9187568539678377894089),(110,9335174031210079281335),(135,981886983952629915),(136,1076465869292830766),(179,623989184498667166674700705856),(182,2089335797133173826439968242941962),(183,10994736881380184383498),(184,11289920813158069854226),(185,282281160255261575416230772770),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(191,117660630597718),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,107214464712872),(203,16175055023),(205,15033172055),(206,123709756276893),(210,95668787273862),(211,100066833784966),(212,391848903789723673),(213,68917073752784360724512928),(216,128105319817359),(218,1049464069583937707),(221,616566986126428274669580058797),(223,777516413555760094553181634604),(224,68917073748282960992985282),(235,837765199746654346),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(239,1053944579064422538),(250,41875144472763757057525538908229812372),(256,4612167939325604323375),(260,71939277553795348355735723),(261,8818367923283498885267),(262,1071977121730117771),(278,8892393615648496140460),(280,131954281685166),(281,864791196094308504),(285,277331515939669829996165742636),(294,837769598330101906),(295,1089971177462849682),(296,1089973376486105234),(297,1013416029702013070),(298,170161124192878029081595782913235718987823),(299,63140865398124028221031242144504447042),(302,116560246309013),(308,1094498966950027442),(310,8670987648569691291822),(311,35737819275295),(335,190771374809119),(337,136351657074840),(354,3394610777814538117146),(355,1139544311555612853),(358,14020088512500382261301),(373,9298163421981671432239),(378,9334903783892463099962),(384,292766963208503318),(403,297135835857889432578000699416),(415,963875878675734592),(417,8892330556458223648903),(420,113263121064070),(421,8781650097514397425866),(422,117661570228358),(431,12175328519691929477130),(434,68916594069877852527411339),(441,1053962173398221003),(442,981897982156300426),(443,70730351788228314701971594),(444,1053962173263995018),(445,1053962173398212746),(448,481918149437284378),(462,113813011087502),(463,76473561164692741804105885),(466,8781618568468245332103),(474,2028466291749516060031442563031050),(476,8412728726838417309849),(477,34458075595187426402336786),(486,981902380739747986),(487,1089988771796639890),(488,1089990970819895442),(489,1089990970954113170),(492,10552519497147425931295),(505,3579082731498989117471),(521,10552672603038190100511),(523,67102541172092063523791002),(526,4612122917624927969311),(529,8412692696941886718105),(532,9335174031210683580598),(534,1094495120471548102),(537,9187505493132019597506),(538,9187505488733100589209),(540,104576031414278396255133725),(542,76171514204269013838307544),(543,1008925627905581208),(554,9335056904625760763951),(555,9187577560622870315190),(558,623994324130717185555184304282),(566,226507784462395),(567,123323420671525002857349186),(571,133605830336563),(572,12987624833859011223644),(573,1080977173152276544),(574,15034138720),(595,1135030266232520860),(596,1094477526070509718),(618,1121520017038639257),(620,73450287285873046319087750),(621,990912328639307915),(622,1425454),(623,1982691),(625,16040878255),(638,1657391190910009447),(639,1657391190910009385),(640,36272091640008663909163026),(645,136355549880488),(646,131957033337000),(647,136355079848104),(650,63145348290970494991996903881989120026),(656,1089970077414260850),(658,64684283546847403920375894),(660,130305953980587),(671,968389382498336903),(677,8781708637711678005421),(682,1135039063399416012),(683,1080994218401956012),(684,1135037413930541228),(685,1135039063399170220),(695,1094498417932353582),(705,4612203982417885093917),(716,9298249016208954138736),(717,1062978716488294539),(718,1013428127551529110),(724,1139547611030290645),(726,9150688575525389566132),(727,1117027414004367540),(728,76171366630310925731004551),(729,1135043461982617780),(740,15973605535),(754,8458074324795364698291946002014234),(763,1117015867252736089),(766,76171219038350535756120285),(767,11585037196439035723823),(768,14942159955973048975366),(769,15089733908562725388294),(770,626466576952155204559931195552),(771,3023169),(772,3514655),(773,3547451),(774,1292601820317581404),(775,3449113),(776,3416349),(777,4612122900030191558685),(778,3547421),(779,3121473),(783,12987489725868378169432),(784,3547423),(785,76473561110659443088392348),(786,8228094636420488282251),(787,116009685147786),(789,1364693503376367647),(791,3481903),(793,3547439),(795,16711983320),(796,3383611),(797,16644980950),(799,3121467),(800,80273610948675),(805,3547457),(806,36272091640008665385680948),(807,119861331779735),(808,711649014735487006),(809,80273610948710),(810,1837523629186318402),(812,3383631),(813,7342218522535402266698),(815,12765628834750780817487),(816,1071985917487882413),(817,2842945),(818,23287029786),(820,3514715),(822,1089951383434608754),(825,3514721),(826,1080944184179867760),(828,1013428677844148383),(830,133055739748507),(831,1062978718233223343),(832,3383659),(833,3416427),(834,264948790484262715057731133471),(837,123709823844567),(838,702641815480746012),(841,1139544862318485724),(842,238052656554013),(845,1026942225639629000),(846,1360215742540636207),(847,1116972981198831736),(848,1917155),(849,76473708765672976156090523),(850,136355885326525),(851,1085491219147604103),(853,209463475404888),(854,8191318252860174885003),(856,94905289007684416478355482),(859,684627416971264024),(876,68917073721256414755258518),(877,1860037229746405402),(882,27808651491856697866313753),(894,3948013104425213354010),(895,76473745596118427655225504),(913,596759038582136555363808903362),(915,4503157976597392033060930657566774),(916,837749804301860922),(917,864771402066083904),(918,1013431976446238923),(919,4611951758295274070038),(920,842268248611438731),(921,927821796849270862),(922,1288112512663248927),(923,963869287847886934),(925,981864992377716826),(926,1008886590141939808),(928,623996742093050394455471390920),(929,157236001497113),(930,981883686357368922),(931,102266595106962),(932,1085498366912733360),(933,1135006073687965820),(935,1058467972115964102),(936,8966104026902922125513),(938,1139544858761240749),(939,1139513522210095258),(940,1117015311188238426),(941,7895918117511165567110),(942,6715326495144419672203),(943,8191178615430451503246),(945,8781636585065778094274),(946,2842689),(947,12765561280206010277917),(949,824246153117778006),(955,7896048723000072126550),(1002,76473708761184222620262600),(1027,83017490464799),(1059,15973752991),(1075,1117005965339533409),(1076,1117024664017289336),(1077,3383583),(1078,35738154688534),(1079,176473696845846),(1080,8781650092016033685643),(1081,1117015863091576921),(1082,9150670557828278419656),(1083,19260776508),(1084,9150666047626010296409),(1085,1288079525166702614),(1086,783720354011013254),(1087,3547201),(1088,2351169),(1089,103366643826715),(1090,1071975473000079495),(1091,8264979067335235330075),(1092,3383599),(1093,981886980193509403),(1094,2892063),(1095,436899747295649814),(1096,16106963041),(1097,131951999328286),(1098,100617260703894),(1099,292766964282376230),(1100,1058466873409683663),(1101,130857723322563),(1102,8781650092016101015691),(1103,584376615431939790232647909516),(1104,1071978770997665931),(1105,1058448728514674830),(1106,103366643630123),(1107,113263121064075),(1108,136355549806712),(1109,8855419025868775497821),(1110,227056332267567),(1111,211692274780987414),(1112,131953878376506),(1113,131956429242426),(1114,100617260548135),(1115,131954281029696),(1116,68916963040788673358667911),(1117,1753209),(1118,2031830),(1119,157236270161951),(1120,8191322730068435910791),(1121,977334451627892796),(1122,16644751542),(1123,113261912268854),(1124,2031798),(1125,166033436925999),(1126,8965991420966902775942),(1127,14630723674),(1128,968374535870169230),(1129,175930249584699),(1130,138555110105300),(1131,157233854013465),(1132,102266796662930),(1133,139104596893867),(1134,1445688469694529562),(1135,139104396075240),(1136,75264044999740254328471712),(1137,1139547611231568050),(1138,1013431975439237273),(1139,3121505),(1140,1013428124329910414),(1141,8191322730618527367321),(1142,8191286710067912761498),(1143,963850593868234838),(1144,23689961532),(1145,3481935),(1146,25569009724),(1147,3383643),(1148,190771777732696),(1149,2842939),(1150,3416379),(1151,2580767),(1152,3121499),(1153,1134987379708313724),(1154,76473450479740094625972418),(1155,9335079445721964413122),(1156,1139531116141191322),(1157,139103322202272),(1158,4362461222),(1159,1139536612692541596),(1160,878304192523108507),(1161,122060556427459),(1162,1414228693312036890),(1163,16980418780),(1164,138555109851260),(1165,136353267761230),(1166,1085496717980573866),(1167,117659959279646),(1168,819735405792378934),(1169,29058523174),(1170,869298093920985248),(1171,1139516820342284448),(1172,138552827887740),(1173,9335079443522806939842),(1174,3416445),(1175,136354475982944),(1176,8191286716664982528139),(1177,16980418748),(1178,136353804664890),(1179,136353804435486),(1180,136351656951838),(1181,8191142586633432547467),(1182,15973753047),(1183,133606032556210),(1184,16309330098),(1185,65893393987040002270527634),(1186,842270997189091467),(1187,8191340775807120490643),(1188,7084265876919165763648),(1189,67103315912804819283296390),(1190,842260551895662682),(1191,8781708627814328426662),(1192,8191142586083341156491),(1193,8191196638075298168971),(1194,122060220686486),(1195,1026942225236975816),(1196,932341340804694166),(1197,136354475720800),(1198,133053792575552),(1199,1139547611231699122),(1200,35738154819622),(1201,15101190319),(1202,3416411),(1203,1139547611231748312),(1204,73450434864344629054169222),(1205,2744607),(1206,1085473625686253728),(1207,1139543209829310624),(1208,71939277553793149131014278),(1209,117661167575174),(1210,16644874454),(1211,824256598411174023),(1212,1026919683100868776),(1213,1134992872366907451),(1214,837755299443515453),(1215,133605831188693),(1216,4362330134),(1217,8265123215508995563547),(1218,16309330130),(1219,25841073643542),(1220,8191327264458348347539),(1221,16242098279),(1222,837756402579324955),(1223,869297544702107818),(1224,1085498366644265136),(1225,3481969),(1226,1135030266030686301),(1227,1071985917487980717),(1228,103908211286058),(1229,132507124498601),(1230,1071974922706862215),(1231,136352328237229),(1232,105564995961004),(1233,130856783569091),(1234,131955757424726),(1235,1135037413930401964),(1236,8781650092012610896007),(1237,12550840474),(1238,27649384508),(1239,292766965087748122),(1240,175930249584669),(1241,35738154819626),(1242,562985691509022762),(1243,71939720181062681064751242),(1244,563013731270271036),(1245,21476384833),(1246,8265136746105329164440),(1247,9150639005139001606187),(1248,8191345281055680061599),(1249,932333094467453063),(1250,1071985919098314891),(1251,9335174020763376689248),(1252,1071985919098216587),(1253,16107815009),(1254,4612167939325604257818),(1255,131951596675096),(1256,999893136259145867),(1257,626466576841461225469628711106),(1258,131956429406286),(1259,1085485721589465289),(1260,1117027414004408500),(1261,1071985919098724522),(1262,8191345281055680061587),(1263,3481963),(1264,1071960626908471438),(1265,1071952929991499918),(1266,109411771653779054783848495),(1267,1135026963334570077),(1268,122060489121946),(1269,1013416029702013078),(1270,1139544860908855483),(1271,8228112640918157910080),(1272,14020088508102268911676),(1273,10551947485560669724697),(1274,8191327264457946112150),(1275,123709555335328),(1276,123709958037715),(1277,131954280882240),(1278,1094495120404332698),(1279,999912930287149198),(1280,68916704772862492213305538),(1281,986376289995956366),(1282,7084252354570109820987),(1283,999917328870465671),(1284,68916963067816319242567830),(1285,113813010899103),(1286,999912930287083655),(1287,8302034752697594962123),(1288,9150670558927857156296),(1289,8412728726839155589314),(1290,7084401006900703273116),(1291,16175055055),(1292,4422100148680546801350220403245206),(1293,63774785029306809934536746),(1294,136352328163480),(1295,7084387452663326171179),(1296,15772377295),(1297,5111783788315420822728589188989128),(1298,8412728729038447247554),(1299,864791196027125912),(1300,9187577558973133029576),(1301,8781650092015765151883),(1302,1085489569880162502),(1303,25841342079002),(1304,113812541137055),(1305,11678310534),(1306,824256600021844102),(1307,1121520017173307552),(1308,106115020226720),(1309,175926223003677),(1310,66801195268999683409158331),(1311,74960522106096258303393944),(1312,9298280542513307254996),(1313,131956025802831),(1314,1094477526070542490),(1315,869297544030929050),(1316,9039899997201130422428),(1317,436899747295928380),(1318,8966117539351138853014),(1319,414381199000608794),(1320,8191340772507713495179),(1321,133605831123122),(1322,355825057190371354),(1323,8966135555399117086874),(1324,129207314800838),(1325,1121530462063894697),(1326,71939720343215909902057670),(1327,136905573990569),(1328,999917328870744214),(1329,157786428899416),(1330,3579078226246335963158),(1331,999919527894032538),(1332,1288077324264357913),(1333,1094498968359362743),(1334,2842911),(1335,21139546138),(1336,9298244511517399384268),(1337,1292566082363932698),(1338,9187491980683735875734),(1339,139104597278893),(1340,70730351792736862400528588),(1341,123159128227894),(1342,986391685037965471),(1343,13356005721448725102666),(1344,3394610777814538117142),(1345,596759038582087010818897346733),(1346,134702725243050),(1347,1288061931101593622),(1348,7637771797866612899974),(1349,3579082731499056414746),(1350,1099011914909311159),(1351,968391031765778567),(1352,1058469622188753101),(1353,5801383230797183359310284326641695),(1354,8892402629997462372525),(1355,1950106469487820825),(1356,1080992568329224366),(1357,8966176068551893532811),(1358,1585333595798208537),(1359,8191327264457945694343),(1360,131956429209654),(1361,228704928890968),(1362,1058466323519676623),(1363,557140120994469069502086185154),(1364,86446387447727041670275094),(1365,15772401871),(1366,8191286701271417012363),(1367,16980476085),(1368,563009333223759931),(1369,581900735537845483117227868354),(1370,8633923006042299809964),(1371,194065882890262),(1372,563003285641371677),(1373,76473487400253688167121097),(1374,5132066196407620016681475903127746),(1375,999917878962176135),(1376,1071978770998050951),(1377,139104932995265),(1378,4612122917624928018491),(1379,73450877460088965743984778),(1380,67103352950441144154128578),(1381,75264635363107906382389448),(1382,1121520017173348567),(1383,5030592245946530158944270576828599),(1384,71939757254709658328088714),(1385,131953609793590),(1386,20268277807),(1387,1067476821644869837),(1388,226505905635416),(1389,7784962898852928225354),(1390,73450582312183786861117594),(1391,1139547611231781084),(1392,8781713157805322133643),(1393,94904624852840169098043423),(1394,1711502556964552764),(1395,1121529911972389045),(1396,8670969634721743126733),(1397,12765561280205473407007),(1398,9298276039463033012434),(1399,123709555220639),(1400,75263934274233217855324354),(1401,16175161566),(1402,113261912399926),(1403,76169411027718040785748122),(1404,190773656559675),(1405,123709958037664),(1406,869297544366383261),(1407,76473561164708137047490754),(1408,851278747542053002),(1409,123709823844559),(1410,1139544861915447469),(1411,1076448282543308939),(1412,27917541402),(1413,136904298954967),(1414,116010759078035),(1415,8633918497494601515146),(1416,539798683541831705747122258066),(1417,1053958323832209555),(1418,626471413208890032881827225804),(1419,1071978770997559371),(1420,37782916841612276182507549),(1421,1022417731398590602),(1422,104576695564619044209549341),(1423,157788307726395),(1424,9003105606939157643476),(1425,133597307232307),(1426,1053937981860438159),(1427,25568731162),(1428,562985691508891674),(1429,21542199322),(1430,35738154688538),(1431,869295345074798638),(1432,1032515441575152628765896966170),(1433,134156726722611),(1434,549711270762782792877912211591),(1435,1139540462862344379),(1436,1121520016971981005),(1437,1878069771875614780),(1438,74054491540395679445123098),(1439,1932094823784398874),(1440,123157516771382),(1441,414381199000559647),(1442,1058448728716075162),(1443,873792346357121158),(1444,12765709898993713274909),(1445,1085498367852159149),(1446,563013731270271005),(1447,563013731203162141),(1448,1139544860908806301),(1449,76171182144862937690120394),(1450,999917878962077719),(1451,71938244396500788295458962),(1452,157234122448925),(1453,1085473625619144864),(1454,15772426447),(1455,8855306450725860917420),(1456,8929206032956583764142),(1457,1139543212648267957),(1458,9335169527061367455961),(1459,999917328870269063),(1460,8781713157805590683853),(1461,7933045808232840503438),(1462,9335079443521531822237),(1463,14020088509751939129436),(1464,73148203422957272563351750),(1465,1085498367919333575),(1466,1139544311555875029),(1467,8191327264457341984921),(1468,1139544311555596466),(1469,8707921671313585160331),(1470,119861130215514),(1471,4612208489316651565116),(1472,8966104026352293486731),(1473,8670969634721742938251),(1474,76473192009122789901680778),(1475,1139516821147566234),(1476,3579082729848245280797),(1477,1135043461982617789),(1478,1585335794821431325),(1479,183632065585222),(1480,73146911988722182323912850),(1481,8929066404872709161106),(1482,76473450479736795956920521),(1483,131956429471830),(1484,42041764581562445830645806811278049468),(1485,846779546028187787),(1486,1058449279075721355),(1487,6369280803736230665563365718851643),(1488,132506721845357),(1489,9298240007917838819515),(1490,1139539910891774106),(1491,1058452027854921882),(1492,123709823836320),(1493,123709555400864),(1494,579423041886100374585972310154),(1495,1013431976714756297),(1496,3394610782210705539094),(1497,8412710713539151020189),(1498,8191327264457543041159),(1499,42041744306580179925009874519949164738),(1500,1139544862318362829),(1501,8929061901822569136274),(1502,123159664451680),(1503,74962440810697946293829812),(1504,9187505488733838868674),(1505,9298280542513911234761),(1506,9335124487215729164461),(1507,1139539913106481325),(1508,1139547609687875765),(1509,8929070911221921120426),(1510,132507124957353),(1511,8265136760399987286172),(1512,842273746773524627),(1513,552177781555670155897105547311),(1514,1139539913106366621),(1515,123709958062173),(1516,1121520016703463627),(1517,999912928475046027),(1518,73148314103421714820661446),(1519,4612122918174683832379),(1520,1121529913046409394),(1521,8966176069101918019757),(1522,1094498968963268755),(1523,53332488683585),(1524,1085497268139040939),(1525,1288059732078313497),(1526,1067475172176052429),(1527,626472924476817990714052501698),(1528,66497856851808571939332244),(1529,131955221282874),(1530,1094478076094898330),(1531,1504261105521385542),(1532,1121529911972421813),(1533,1139544862318100653),(1534,8966176086144348250251),(1535,8781708647057862017163),(1536,8966117537701804040339),(1537,1121529913046376658),(1538,1121529913046393045),(1539,8966117539350199099539),(1540,5111783787106199801156788100366530),(1541,11843629436221727883295),(1542,8966117537701803770003),(1543,1089990971155439762),(1544,15973703887),(1545,626472622208523650349258932396),(1546,8966090515553747280019),(1547,73449401725068866288173190),(1548,8191178615430451536019),(1549,14020088505352482938909),(1550,27808651491857247890653210),(1551,1058448728715903115),(1552,4464548965583463874585),(1553,4362461226),(1554,123615100291544634567647238),(1555,562985691508981786),(1556,122407096840658888262115334),(1557,8412728729037172129949),(1558,68917073752784910211891357),(1559,175926223003701),(1560,851283146058317978),(1561,102816485294234),(1562,226503757881373),(1563,819754099772031030),(1564,1139531114798727325),(1565,3579078226249758515226),(1566,133605831155925),(1567,8892402596458196713614),(1568,1071977121730609294),(1569,981904030141407378),(1570,1139544860908757171),(1571,15973671119),(1572,1094478076094881962),(1573,6899902026121131114550),(1574,71032730835103358228185226),(1575,1094478076094660755),(1576,139102986313901),(1577,601707171482019217629267410998),(1578,1121529913046163637),(1579,67103352950413653208907911),(1580,103366643761299),(1581,29058523178),(1582,66498447071048940483936394),(1583,94905289007702009469853725),(1584,589326561720601409641400811574),(1585,157236269932573),(1586,999912930018713742),(1587,131956429013022),(1588,309519165923766777377276010522),(1589,626466576841461225469494444186),(1590,67103352950434546278785162),(1591,8781492450084345192587),(1592,563003285842886721),(1593,238055474978858),(1594,292766965087682586),(1595,9298023808193931870364),(1596,9298023808193931911324),(1597,599230082440861471039386992786),(1598,873796744135131270),(1599,8966135548799832473746),(1600,71939720181062681064857742),(1601,1008925626428825756),(1602,8191322758109472145551),(1603,8191322758109472145542),(1604,67103463630903383629652102),(1605,131956429406304),(1606,1094498968963571890),(1607,1094498968963571893),(1608,73450582456316567458594962),(1609,8929066404873044705419),(1610,71938244391981243870298246),(1611,968374537145409671),(1612,1058469072633331791),(1613,1135039063399309484),(1614,968376734960574611),(1615,7932816107608877383704),(1616,73146875099734884410867846),(1617,1058467972115447947),(1618,1049460773398061206),(1619,16175194339),(1620,16175096030),(1621,75264635255000071962632344),(1622,8744666513181148037259),(1623,71032730830600308289519770),(1624,1135039063399170237),(1625,73146875099734884410867855),(1626,1053944579064422543),(1627,1080987065670254726),(1628,75264044968212307621019794),(1629,4908892835657731691631724427624587),(1630,963870386017198219),(1631,1089992620221554834),(1632,134156727959730),(1633,1008906378531954727),(1634,76171219020329538498928782),(1635,1139531665762648237),(1636,119311374540934),(1637,1121528814340243657),(1638,1121528814205788361),(1639,1080987069697228864),(1640,131956428636239),(1641,1080987068756779072),(1642,13825917006),(1643,562985690703675421),(1644,16107618416),(1645,15033172023),(1646,15033876576),(1647,131956429209679),(1648,131956429406390),(1649,1080969470195392576),(1650,8264961062281769508903),(1651,35737819144217),(1652,1491031),(1653,8264843975289668640829),(1654,1058469622188712090),(1655,8633913996085943459883),(1656,1876150),(1657,8191196629828961018006),(1658,8412584591307564245127),(1659,16107880560),(1660,113261912318030),(1661,1080987068085690422),(1662,1080987069697146934),(1663,131948241231951),(1664,131956428554319),(1665,7600896314770914394139),(1666,16107962470),(1667,1080987066475077662),(1668,1008919576832778270),(1669,1080987069696950302),(1670,131955757424719),(1671,123158188138560),(1672,131956429291584),(1673,837768498281513018),(1674,12215107614),(1675,986391134678106271),(1676,623989790068521253647528067227),(1677,552187453294164849930405412911),(1678,981871590655615111),(1679,55012618834602977764950150),(1680,131953878229050),(1681,71939498793112749145948328),(1682,131956764057679),(1683,113262180704314),(1684,846779545692659851),(1685,71938244450550581296488618),(1686,71938244450550581296488621),(1687,8781708649255677567146),(1688,810742502202261534),(1689,65592158678835423612248220),(1690,864790096045736000),(1691,72844938756707061037490322),(1692,824256600088977543),(1693,132506990272685),(1694,1135043461848514738),(1695,1085464278964977830),(1696,123158187860032),(1697,132506721845423),(1698,131404525854784),(1699,1085498363892572331),(1700,1004408276530151488),(1701,123159128309824),(1702,8191331737267623608462),(1703,7084391984856363483200),(1704,102816283992218),(1705,12550840490),(1706,130853629149353),(1707,76473487157030168680571050),(1708,995415378779332754),(1709,76473376688251951876759690),(1710,7195054434899507363926),(1711,123159128260666),(1712,71937949244090909535092874),(1713,16108003425),(1714,138552290541665),(1715,133054732320865),(1716,136355549659256),(1717,139104395583661),(1718,123157785206842),(1719,8781492448434943377550),(1720,1134963187700703323),(1721,76472675504789026187223188),(1722,96218677321870),(1723,1013397337601654926),(1724,64986662710822636237316249),(1725,1099011912359174291),(1726,927827292729384988),(1727,1080983763846643791),(1728,1080983771161567322),(1729,9150287705671201398812),(1730,9150566928848098377817),(1731,9150634521333335392406),(1732,132506722099376),(1733,75264598406566064974086294),(1734,8264979100320718872634),(1735,64986662710816038026526806),(1736,6715407572583371096198),(1737,8191322738864864575623),(1738,968370137823658119),(1739,15033221199),(1740,15034073190),(1741,128657893703759),(1742,123159932780623),(1743,138553499172988),(1744,67103315912809767085621382),(1745,1080994218401956011),(1746,1121524963029123178),(1747,131956429406287),(1748,16107962574),(1749,16040853679),(1750,71032730812578761746538634),(1751,71637267540893617756922050),(1752,8929237563652003487890),(1753,986391685037899935),(1754,549707643542602090121847193734),(1755,119860592648282),(1756,16040878251),(1757,74962256262181965846552665),(1758,76472970657206052846985384),(1759,136355548954721),(1760,8191201148272062488715),(1761,1139547611231781052),(1762,123155503783960),(1763,113259899133976),(1764,9335151511563211866284),(1765,113259899002904),(1766,123159127982104),(1767,1139513522210095274),(1768,7195099482442733838508),(1769,8781708649256550097071),(1770,626471413319574997075018350763),(1771,123159933730906),(1772,131956026753114),(1773,13826023521),(1774,1135028616763613340),(1775,76170628670473784838586524),(1776,1053963822531436699),(1777,995413179554291858),(1778,549710667370013839713662861458),(1779,1067475718978773158),(1780,117658348625950),(1781,589330187723269991831885406374),(1782,1071985366658310313),(1783,1121528814205739184),(1784,7490215850328657715346),(1785,9150670557825929183400),(1786,132506990739625),(1787,113260301656094),(1788,1121528814339752105),(1789,10604142622),(1790,16241639454),(1791,100066162171934),(1792,1139544862318485692),(1793,1080992560543703119),(1794,133051510874142),(1795,8043492043707663343646),(1796,12765628834750780792858),(1797,14362591262),(1798,8191345281055680061597),(1799,4908892835355574082264904849014984),(1800,1139544860908757149),(1801,9298276039463032750258),(1802,481920898283561007),(1803,109412398870107956040917039),(1804,9298140884736309698590),(1805,131951999180830),(1806,2842927),(1807,139104060145757),(1808,8043694749126906568850),(1809,73146875099735434166681735),(1810,8191178618729053544595),(1811,134704335896755),(1812,9298212923638247186507),(1813,7896134288640320413774),(1814,67102135172563114608607318),(1815,70428120319816607574114498),(1816,133606367969458),(1817,1071953480082833547),(1818,15772401839),(1819,106394622792125097779667036),(1820,1121502421631352862),(1821,10604191774),(1822,4827745858525349602308329156198534),(1823,837756402579759239),(1824,1121522216330772632),(1825,58639839069350577686372486),(1826,12482961466),(1827,129207314800782),(1828,8855364995871413698657),(1829,71939831077705953421156518),(1830,589328374592826512667405811880),(1831,8375691104809345474732),(1832,71939757268233653497479372),(1833,581899224122280501407271682186),(1834,1071985919300157646),(1835,132507124932784),(1836,67103352950438944727810182),(1837,132506990280879),(1838,8781650092013953073291),(1839,13825351782),(1840,136353267253361),(1841,123152886448207),(1842,123159127662694),(1843,15033311334),(1844,15973703839),(1845,1080977172749623354),(1846,8191178615430451511449),(1847,71939794188743396533059756),(1848,7637740263321761865758),(1849,76171182144862937689718954),(1850,71939498851661743459262606),(1851,8412584591307564245094),(1852,1116991675178483832),(1853,869295345276149880),(1854,8781708647058667856007),(1855,1139543212849234093),(1856,9039904513996642492566),(1857,8043492070650799120522),(1858,6715326496793754263686),(1859,37783211917454912755327005),(1860,1013430877135913114),(1861,589328374592853540312551121064),(1862,846779546229465235),(1863,70729281732942006387622062),(1864,123159128031262),(1865,136353804828750),(1866,9298276039463032807607),(1867,16644685902),(1868,16174997711),(1869,9298276039463569621170),(1870,15973703895),(1871,1085498365570318505),(1872,76473708765689468830515373),(1873,1139541010403442861),(1874,1139540463198101692),(1875,68917073748281861346967709),(1876,56826413428426639160983694),(1877,133054732320881),(1878,133057014775922),(1879,124806650757288),(1880,8412557571359201657000),(1881,564559297457987292910505246854),(1882,8412526040113757872262),(1883,9150566931049000927325),(1884,75264044999740254395662530),(1885,76473229064756467697295516),(1886,40712536546157403333479847677977100434),(1887,986403781008244890),(1888,1099011914909573335),(1889,8966117539351138852999),(1890,1012654900665982928595003260938),(1891,8191345281055143190685),(1892,8670969634171383144587),(1893,68915671624569631903293594),(1894,1090000867967975594),(1895,1094478076094898346),(1896,133605830860978),(1897,9335169527061367193780),(1898,76473708734137883092770989),(1899,9334903784442218922014),(1900,8154424767462272884882),(1901,547230857286301562250231775387),(1902,626466575550026989830371754123),(1903,8781501455634198216843),(1904,1058470170803429546),(1905,7932924197298468274200),(1906,626472622208523650349258932401),(1907,76171182144862937689759914),(1908,5829869268256850755614),(1909,117658348314654),(1910,136904432869548),(1911,1094495120404078731),(1912,1013431976445862045),(1913,810742502202212376),(1914,73753441168057331587858579),(1915,846779546028318867),(1916,1026919682631098536),(1917,564557786411420262863350186122),(1918,76171292622636806326075564),(1919,122609975640142),(1920,927840490828922958),(1921,80273610948723),(1922,1491059),(1923,238051448545327),(1924,481917598876033050),(1925,16242131034),(1926,981870484633411611),(1927,1288149350664855583),(1928,12483190842),(1929,16175186149),(1930,579421830598381365356782805023),(1931,9335156015712460841136),(1932,8265123242997524987979),(1933,16913186940),(1934,32342160285471893740576790),(1935,1139516821147631786),(1936,80273610948663),(1937,72846562092705195218010280),(1938,819754099772031079),(1939,1982646),(1940,963870386016215063),(1941,1139544861982597307),(1942,1008905284121591904),(1943,711654509138894875),(1944,409860004838195231),(1946,98967590600806),(1947,463901001343295510),(1948,463901001343295513),(1949,481935191867514911),(1950,8966144560948835467414),(1951,1094502817254269129),(1952,8966167083895043580058),(1953,1139534415682797725),(1954,1139544311555645621),(1955,166037731794982),(1956,8191075032088930541703),(1957,1135039063398908045),(1958,10588994098295986184221),(1959,71938023085115898131243178),(1960,138555110088899),(1961,8965986917367544127627),(1962,1121509568456892494),(1963,1099011913835569335),(1964,8191327264458147258515),(1965,1076485117055426698),(1966,1013431975439229081),(1967,136354073329754),(1968,157240296464410),(1969,14362787926),(1970,94012606742575),(1971,9298163401634934923350),(1972,57491423260008244302139953962296098834),(1973,698126666081722410),(1974,4612231007314788229180),(1975,8965959893568541810823),(1976,4612095881731566288927),(1977,16242032718),(1978,136352327458880),(1979,8892402629445827535018),(1980,1085498367852011693),(1981,8892402629446632841386),(1982,106394770402106484475043931),(1983,68915671624575129729958038),(1984,684603224963620951),(1985,562999985562935327),(1986,173179188764703),(1987,932341340804661275),(1988,8966135553199758000274),(1989,123159665295446),(1990,138554572243041),(1991,29058392090),(1992,117660697673909),(1993,66497856833793073716871316),(1994,1589907018507575355),(1995,9335146996967126040758),(1996,34458075595186876176310290),(1997,292766413452714010),(1998,35738087579677),(1999,86744375574962615928217629),(2000,76473745663678469447049394),(2001,292766413452714006),(2002,130304678666394),(2003,12765583798204147130397),(2004,710651031360953757292124667930),(2005,11584825526706189361181),(2006,1121528814339956912),(2007,7084401006900703223964),(2008,1139547611231649980),(2009,9335174027911947329752),(2010,136353804419100),(2011,72846562308902719162171568),(2012,75264044999740253321838752),(2013,75264044999740252650471581),(2014,927837190884548746),(2015,226513958740060),(2016,76473561128674390548431036),(2017,950361788171845811),(2018,7896026205551489368087),(2019,1117010367413059752),(2020,75264044999740252650463389),(2021,103908211154966),(2022,8458542304514273450104985848602655),(2023,50032141393949),(2024,16644292638),(2025,563008781655957551),(2026,1135029716341719137),(2027,104576031414278396255363103),(2028,1121513967241756758),(2029,1982551),(2030,139104597352636),(2031,14020088509750865256508),(2032,7600761188634916823101),(2033,25841342078998),(2034,9187573052623585460403),(2035,1004404977257005114),(2036,8781582520427289559175),(2037,12987642854858214350936),(2039,190771374579741),(2040,13825261665),(2041,995398333932773533),(2042,76473745663672971553325268),(2043,9187577551825501847724),(2044,626472924476817989062301679784),(2045,564566551012904980684949651611),(2046,9335061411529963667552),(2047,564566551271195428713596698780),(2048,8080601748622762098766),(2049,8412557571358731739286),(2050,139104060137653),(2051,15369650290),(2052,6715317454404288167967),(2053,76473561169208987493032109),(2054,71335294353921087464898728),(2055,136355549724784),(2056,1121528814340243625),(2057,1139543211641364653),(2058,1117024657037074511),(2059,1139536614840287388),(2060,131955221332032),(2061,1135039062123225181),(2062,13825917025),(2063,8043492070650799079567),(2064,8855419025868774957083),(2065,9335079425928473149594),(2066,65289927305010855409795206),(2067,136353267761249),(2068,9150512885652569923662),(2069,3948017612972643049501),(2070,3948040130970779901981),(2071,6899861494274374975636),(2072,132506990665904),(2073,15033376864),(2074,16644833376),(2075,136354475212879),(2076,626466575771405937512113602728),(2077,9335147005211651268781),(2078,136355683876942),(2079,1080962878159519856),(2080,136355549462640),(2081,16912449623),(2082,133055269535772),(2083,8043708243427744768027),(2084,981886983952621703),(2085,3375169),(2086,136354073067610),(2087,940910601039015841510602686524),(2088,12885614656),(2089,117660630597696),(2090,8633940952812857188395),(2091,15033327712),(2092,136351656935452),(2093,9335115473419337556156),(2094,1008928926507188254),(2095,1008928926507466816),(2096,8043744286519219970071),(2097,1982678),(2098,626455997486016870419141066920),(2099,4612122917624860860447),(2101,16242180192),(2102,9335174031210683146397),(2103,76170591209462256254803999),(2104,122602056794142),(2105,9298212975316300472413),(2106,1135043461848580274),(2107,9298276039463569678519),(2108,13087326310),(2109,601709891897159250223108923542),(2110,8855491110951476633678),(2111,1135020364117450849),(2112,1753270),(2113,8228058599376661692494),(2114,1139543212849340589),(2115,1099011914909302966),(2116,91813583487023),(2117,14362796185),(2118,117660295028915),(2119,9003105606937009897652),(2120,10552402388157844684859),(2121,7084252339178893434944),(2122,104576031436796394391986205),(2123,117660630065216),(2124,1562817797959811164),(2125,1026919682966642856),(2126,10552519497145816154202),(2127,76473708765689469166059693),(2128,68915893003518413156712602),(2130,601707776203323071159241900200),(2131,15704416362),(2132,10552591572333919191146),(2133,9298275989428407902297),(2134,9335169500120178032760),(2135,9335151511563211907253),(2136,265738219356938269),(2137,73450656238788712510881960),(2138,6369300612288459218998474782474287),(2139,6369300612286688061334925932847151),(2140,10552519497145816154170),(2141,10552672604137701728315),(2142,10552672619533146488923),(2143,4624941567414025805824533147648086),(2144,122609975738458),(2146,138554572914812),(2147,136351924568119),(2148,963869287847886903),(2149,117660697673881),(2150,67707889160773311794634783),(2151,9335147007963584495797),(2152,139104395903169),(2153,14966972446),(2154,16644825295),(2155,1032515439619671655611281924127),(2156,14631485530),(2157,10200997912),(2158,12215058456),(2159,14362869824),(2161,1004415972641783886),(2163,1116976276310319127),(2166,1004415973111578710),(2168,10552240255272455757852),(2169,9298086840441269624910),(2173,9298122867041077305433)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577123,get4 s2577123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb9415d80d514d1 0x19dc37082470c42 0x24c2638a6512ba 0x346c6a487b1082a) (w 0x1c145e98d3502ce 0x13140fe80970d7a 0xe001845505d6 0x49409583eb0109)) (q (w 0xc25f90de824b 0x4142001c45505d6 0x1efa0b3c45505d6 0x1eb223fc7b90b7a) (w 0x59c3d784bd13de 0xe001845505d6 0x272a0b3c5c31fe1 0x170c44842eb8452))) (q (q (w 0x217a0b3c167142e 0xc0b34455a0fe 0x25e44af416785fe 0x27be0c6909e92bb) (w 0x12a25e9c2db17c5 0x9ec77c4d1b8036 0x2b0c4f78eb10572 0x2d4a6a4c2df1266)) (q (w 0x3cce23384690b16 0xf1446a83e50811 0x34f413988bd1d82 0x3fb657986a1050a) (w 0x2b22834cc3d15d9 0x272a83fc33107ca 0x3fb617f80031fda 0x29e283fd07f11a9)))) (q (q (q (w 0x427e46a833507d2 0xbfc0018a171349 0x10b41ca8462934b 0x428e1e28c3d12fe) (w 0x1a84851828515d9 0x269455583c50bf6 0x59c17f80031fda 0x2034579880e934b)) (q (w 0x18644b28e090752 0x1fb40748471117e 0x1e5640188150f2a 0x3fb62fd855d1395) (w 0x20e2851c2ff0006 0x25e473c90c38b6e 0x21ac3378feaa1c3 0xdcc65680d5026e))) (q (q (w 0x9c197857902f2 0x131420883fb0886 0x209c6c2861e86e7 0x128c096461f9efa) (w 0x5e41a48043065e 0x154402381fa995b 0x141a281df0676 0x188409b80d5195a)) (q (w 0xdcc206861f0cee 0x13140fe82ef00c2 0x42d20efc229031e 0x21ac47e866f153a) (w 0xdce26289950c32 0x42e484e80e91515 0x13144ca83731526 0x42f44134373818a))))) (q (q (q (q (w 0x2146c381de9527 0x9ec138827321c2 0xdcc2b486a11a7a 0x3141d983c9077e) (w 0x428c1428f510bf6 0xc4d281670f2a 0x2b220efc1fd05fe 0x1a845768331187a)) (q (w 0x428c1428f5103be 0xc0b389a50f2a 0x131a0efc28105fe 0x3a44134373a036) (w 0xec443c47958f4e 0x22442db885c953b 0x131454e4cad8762 0xc50b4a9d818a))) (q (q (w 0x3fae0ef8f7d85fe 0x1e9254eca9d06e5 0x3c1c80dc79d0b6e 0x2a7433b86212152) (w 0xc5558feb134a 0x77e14281df05fe 0x3bf24d2c3350885 0x3bf65e98a9d84f6)) (q (w 0xa1474d4feb848e 0x3a6e1238feb1d1e 0x3fae05980bb02f5 0x77e0fe8e9b03bd) (w 0x272a74dc46b14c5 0x213284ec5fb0ac6 0x215a851c5b50b6e 0x16f47f850bda16e)))) (q (q (q (w 0x219430986f8a1c3 0x6f442c50e58f4a 0x16f442750e98f4e 0x9465050eb90c2) (w 0x43aa877cb0d1776 0x8f474750eba146 0x43d614290ea9d1f 0x16f442541df83be)) (q (w 0x215287cc85b21ef 0x16f442850fda14e 0x4e474d85f4a1ff 0x2b0c8568e790a9e) (w 0x153c70f8a8a9d37 0x207400780e905e2 0x13bc2db879d0ca6 0x16542c78c8d0766))) (q (q (w 0x22f405d80b304e6 0xb1c0458e9b1586 0xbfc00185fb194e 0x153c11485789c3f) (w 0x204c73c8d871d37 0x2451a51019586 0xb1c74d910392f2 0x17ec5618d87194e)) (q (w 0x17c417984a49d37 0xcdc27689171d82 0x43445ba8e9b09de 0x329c26281fd1c3e) (w 0xa0417f80030bf6 0x47422c8d1c9c3f 0x2d6c2a78b3721a3 0x2c3401d817703b6)))))) (q (q (q (q (q (w 0x29ac78f82bb0646 0x329c70f824705be 0xc57981fd0bf6 0x247594b5b85fe) (w 0x43aa0c9c00f0326 0x2d6e0ef8b5b1586 0x36126a4c2811a91 0x165423584f51436)) (q (w 0x9cc2fa88af191a 0x39e4880854f0116 0x40a41638281215a 0x17ec2af8ca710e6) (w 0x26fc42b84c50bee 0xc5798ac303fa 0x13d656190eb05fe 0x3546c283b30df9))) (q (q (w 0x40a415d8c8d0b2a 0x17ec50b8247194e 0x215c27a82df1a92 0x2d6c20d85f715e6) (w 0xbfc00184c51586 0x59e0ef8167018a 0x32b20efc7551b91 0xbc458244f5850a)) (q (w 0x103c1a784428dfb 0xde450647558812 0xd1c6368443065e 0x59c27a4a0d800a) (w 0x154c1f08a7882cf 0x13d62f985f50b5e 0xbc42a485ad0df9 0x2c166c687969437)))) (q (q (q (w 0x16be4ec8e810b5d 0x14b416382811df1 0x3b3c499856917a6 0x43440bb4b5b85be) (w 0x440a59bcb370626 0x59c6fb4d498502 0x59c4494d859efa 0x2f8c83b41679b0a)) (q (w 0x7b403e8b369b0b 0x3b3c53582bb03ce 0x2cde16f82471ea6 0x40fa117c1f3045d) (w 0x36c3cb4d8d8762 0x209406c80649bef 0x19643287a50df2 0x387e36885b70d95))) (q (q (w 0x372a740c5b71121 0xa0c17f8003142e 0x59c14189cf02ce 0x273e1d487f682cf) (w 0x3ace543887b0dd5 0x3d4e42485c31019 0x203a7bec0050225 0x1ba2407c6cd082a)) (q (w 0x1ba2814c6f10b86 0x2142868c6b3082a 0x75a880c8650b6e 0x16e43b549d193a2) (w 0x16e471651058d3e 0x3064142869f220a 0x59c17f800302a2 0x4941778a9ca20b))))) (q (q (q (q (w 0x51c0a48273005a 0x3064141827b01da 0xbac189402d82a2 0x9ec4ba800905de) (w 0x441405a89c30502 0xbfc0018151005a 0xc4a175c28502ce 0x128c00482ef17e2)) (q (w 0x110c042832f0666 0xbac2068b67077e 0xa14141827b098a 0x51c0788c190502) (w 0x54405a814b003e 0xc0b3802d220a 0x16dc412402d85fe 0x2e445e42eb903a))) (q (q (w 0x22f25f8c28502ce 0x69413c82491296 0xa1417f800303fa 0x22f260ccbf10502) (w 0x27943735105850a 0x2002883c6eb0de6 0x306c42c882713ca 0x24b43378681220e)) (q (w 0x285c83f49e58ce2 0x2bcc3508ec1078a 0x27965d089e4a0ff 0x13144ca8d870c3e) (w 0x2bcc18882831b12 0x41fc5f882811b0e 0xa1460c8011220a 0x406c01682ff0006)))) (q (q (q (w 0x261479e4ba1850a 0x1bc2884c3c50206 0x42d415585b705a2 0x3e341b986770c16) (w 0x31a42db885686e7 0x21cc8558d8310f2 0x13c46880d506e6 0x44244ca909d1532)) (q (w 0x9e411b88b1117a 0x2fc460c8ba1034a 0xbfc00184c503fa 0xb4140828502ce) (w 0x279469343738506 0x41fc6c389950c3e 0x13145798a17117a 0x14fc84f48798016))) (q (q (w 0x2a62458c3c51d82 0x22c4089814d00aa 0x21e445e909d0d42 0xdcc0028007016a) (w 0xbfc00181fd0622 0xa04142828302ce 0x6947124373805a 0xd40894879800e)) (q (w 0x27961e28b669163 0x52c01a81131296 0x21e445e80b9028e 0xc0fe802d06e6) (w 0xa04142816705fe 0xbbc4b6402da1ea 0x21e4659814a86e7 0x269c2bc496d8172))))))) (q (q (q (q (q (q (w 0x2e861c18de0934f 0x39c25f8c1f91e95 0x12dc7614c1980b2 0x327e0538c9e9b07) (w 0x2526c3c4eb1e81 0x3dc398409584d6 0xbd617482f48e63 0x39da6aec0111ab9)) (q (w 0xfbc6c74de19072 0x389625a8f5c9b1f 0x3fa2738c5631eed 0x2b0c4f74e778ace) (w 0x286e0c68a1a93df 0x3a323b1c32b0ec5 0x8f456e4e8d80ee 0x2c5624a8b1495bb))) (q (q (w 0x8ea750c18d1d41 0x7a477d423b89ca 0x3b0e1258ef489cb 0xaf20ddc18f0375) (w 0x12fc4b64edb9db6 0x357600a8d5c92db 0x3eda58ac5a51629 0xe465d4ef59cae)) (q (w 0xae427689789df7 0x15a24c7c98f0a62 0x2bc0bb4f41873a 0x16dc4254f4b816a) (w 0x2eb27bbc85d1ebb 0xddc1e783df066a 0x252c02a8568975b 0x17ec15d8037048a)))) (q (q (q (w 0x3e3646880b9057a 0x31ee5b3801f18f5 0x2a7414282db1b09 0xb601690f5048e) (w 0x40e254ec1ed1df1 0x37c61d4d8592f2 0x3f46dc8f889877 0x91c76782bb020a)) (q (w 0xeac3fd4db985be 0x37040f381da9f6f 0x370616f8ecf0626 0xe247c6867d1411) (w 0x2e42d78ed30be6 0x19f616f893304f6 0x3f44a58a0d0ad1 0xaec01d8d5b020a))) (q (q (w 0x19f412384a91d9e 0x357405c82df0bf6 0x352233ec15507de 0x283616f89331daa) (w 0x2cd66428b35190d 0x352616f89331a91 0x35240c38e9b1d41 0x2bcc16f89331d1e)) (q (w 0xc3c7ee91029ab7 0x27bc13d85af0502 0x3b5630582aa93df 0xc3c74d84ef0c45) (w 0x2dd43aa83c50502 0x54426286a113de 0x2e46568af302aa 0xc016910502ce))))) (q (q (q (q (w 0xc3e14281fd05fe 0x3b4c18981f316bd 0x25b24f7c27b05be 0x27be4f7896d8502) (w 0x9ec05c8a0d1b81 0x17c41178312941b 0x9e4089858905e6 0x252c5b3801d078a)) (q (w 0x2e40a3814b006a 0x27bc50688790502 0x47c252422f8502 0x13b448b8ec10be2) (w 0x3a6c5ba84ef066e 0x25bc6ad8eaf12da 0x2e40a3827b045e 0x441418782850502))) (q (q (w 0x13140018167005a 0x20b2117c2ff03fa 0x3477d430f8a76 0x27be2438b2092db) (w 0x24cc5c382811539 0x37c2506c2df1da6 0x165423284630492 0x3706191858c96bf)) (q (w 0x1102702ce050e19 0xdd257dc4d315f6 0x3a6e76685310ac6 0x1bea77dc0b51385) (w 0x264c27e4f8d81be 0x3f763048f0e89fb 0x13fc16684e102e5 0x31a20b9c53b1c2e)))) (q (q (q (w 0x7dc73942cd81be 0xc4c0f3906489c3 0x13fe13d82df1d9e 0x3fa637880df1039) (w 0x13bc19c89ef122d 0x67c2b2894e93df 0x40e61228178929f 0x263e2b281d1131d)) (q (w 0x15940e88ba31a55 0x20cc872871e9747 0x42ae2db8f34a13b 0x3c8a85ac0511945) (w 0x137411385611472 0x11c42634a398502 0x249617789249e47 0x384a83bcaf320ed))) (q (q (w 0x3a3e12386a11d1e 0x439687582471dfa 0x440e18f832d159d 0x43aa882c33d16a9) (w 0x439471a86a11d2a 0x44260af84d2a1cb 0x3b02885c8f71691 0x177c40e910d8b2e)) (q (w 0x443e1688c1b08ea 0x3232888c15f1ccd 0x317c2ff881d046e 0xb4488786af0c16) (w 0x1a2434c8172a227 0x1cfc2bd82cf1e0e 0xab4223851a82e7 0x1a64347860b0d02)))))) (q (q (q (q (q (w 0x1734760856d103a 0x5cc4f885df0b2e 0x5ce0de853b0b6e 0x6f40b98c5b0d5d) (w 0x1e744248de109ba 0x1a8445e85b710a2 0x5ce13d90eb21ca 0x111e88788e71719)) (q (w 0x21cc22391110de1 0x443a28dc5b71056 0x1bc438b898d164e 0x1e7428d815f02b2) (w 0x111a28dc53b0b6e 0x427a223c82b10e6 0x3b0474e83c50ace 0x38244b187f68b9b))) (q (q (w 0x173440e8fe908ea 0x1aa43b088f7088e 0xbbc378910f2226 0x14ec28d83131e6a) (w 0x16dc428879d1092 0x439435088bd02e6 0xa04141827b21d6 0x443475b41739eba)) (q (w 0x1be41688c1b0bbe 0x146e0af88a8888f 0x22a40ac8b590e3d 0x385a3b0c7a50df2) (w 0x39ec2b684dd09e2 0x2e40a344f18a76 0x219435890b701aa 0x1ffa454c6f90f4a)))) (q (q (q (w 0x209406f8e0912c6 0x22a43b485cd1d6e 0x23dc3b08dbf1066 0x1abc35486210c16) (w 0x1e9445e86f9088e 0x219442e88570a76 0x1a0c34784f0888f 0x1374465862d1112)) (q (w 0xbbc28d83131cf6 0x111c13d82811cf2 0x217442787a510ae 0x1a84875817310ca) (w 0x8242994173a1ca 0x16dc72f42098aca 0xaac599876685df 0xbba223c63911ee))) (q (q (w 0xbbe7ae81731556 0x44a278c15f2065 0x35a228dc147160e 0x5ce17781731556) (w 0x2cc2177c3c508c5 0xb447d545cd88ea 0x1c3c23a82cc8d1f 0x1c6c38187190daa)) (q (w 0x43a47988826859b 0x214c79d88208ec3 0x22a631087348ed3 0x232e26e822f2065) (w 0x239e3cb8c630dbd 0x263440e8f850d61 0x2144424879d0de2 0x564593ce3b0b6e))))) (q (q (q (q (w 0x2d7c4bf8aec9667 0x5645998de1878a 0x22f457986a11196 0x43ac0b9907709ba) (w 0x13c626e822f09e2 0x1c7c465c0d914dd 0x57c0ac86f9217a 0x2bcc27887a51066)) (q (w 0x5cc83b84dd045e 0x41fc45844f1a1d6 0x35740a3814b10f2 0x137243cc3ef0172) (w 0xa0443c8de1164e 0x41dc57986a109e2 0x22c645e90eb02e6 0x219438f8eb700c9))) (q (q (w 0x9ac43c8de11162 0x41dc45e8af30d42 0x5cc278828121d6 0x21e68558e7880cb) (w 0xa04032837304f6 0x20b2032c17309e2 0x192278c711219a 0x36e2032c173032e)) (q (w 0x13fc59b81590cfa 0x76c53581870646 0xaec01d8aab0d42 0x17ec1238ecf16b6) (w 0x5ce03282df21d6 0xa04750827b20c9 0x356c6dc467d85be 0x2c340bb8b37016a)))) (q (q (q (w 0x165401d81db0646 0x91c76786a10576 0x5cc33e8af30bf6 0x3aa20b9c06505be) (w 0x3b4c5068a9d027a 0xb7c499827b0502 0x16dc730413d8622 0x22c64e5906a8cfb)) (q (w 0x57c086848709e9 0x17ec01a85671162 0x283454e8ef71d52 0x9ec1408ed320ca) (w 0xb7c499813d0622 0x253a09ec17300ca 0xb7c50d898f0446 0xc4c13d8ee48447))) (q (q (w 0x137c11182df027a 0x393209ec06502e6 0xa0411385611ad6 0x70c14090648447) (w 0x91c76786a116f2 0x5cc111813d1c6a 0x4f603282df1266 0x1be20b9c48716bd)) (q (w 0x88e26e89bf2162 0x16dc424898d1e11 0x5647e8901b0446 0x1374117903502be) (w 0x8dc57144f5827a 0x63c2ce89069163 0x37242f9832304e6 0x5ca4a7c58d0b1e)))))))) (q (q (q (q (q (q (q (w 0x1141c74173878a 0x241c4a583950aa6 0x167429f840f0db2 0x9242c4897912aa) (w 0x2072022c4ef04e6 0x16dc424838f9e76 0x5cc7e8901b0446 0x88e2db8d6882e7)) (q (w 0x88e1118e5f1095 0x13d627a83959556 0x3abc27689790b1d 0x27da2a9c6fd0be2) (w 0x1142ca83230c0a 0x42b2022c5fb09de 0x1144a782f12156 0x1a842b48281206a))) (q (q (w 0x17ec26e88bd045e 0x19427a827b21d6 0x37ac10b4045872a 0x3cbc786870e872b) (w 0x159c33e8e5e89eb 0x3822022c0450bf6 0x1147bb460581be 0x13741179034808b)) (q (w 0x1c5c54386f08cfb 0x57c0b990ea8db3 0x22f457986a102b2 0x4f426e804500ca) (w 0x25bc43c413d8cfa 0x19409e828104f6 0x1160228197008a 0x1c4209ec28109fd)))) (q (q (q (w 0xc8c8814173917e 0x67c71944ff8652 0x21e60bb8e728cfb 0x2cc2c883e50ea9) (w 0x253e1e48c010492 0x3a524a3c0b3128d 0x2b74709496f89c6 0x263e1238a9b0d42)) (q (w 0x263a506ca330951 0x2cc51a4a1b8202 0x4d47e84a6f848a 0x2b47164add8c42) (w 0x2c9e0bd8e9495c7 0x119a519ca3317a1 0xfc5468f890bd6 0x2a6c15d82c10d42))) (q (q (w 0xaf41738edc9667 0x2d7e5188c94966f 0x42401a8d751ff5 0x3b3c16082e305ce) (w 0x2cca6adc247039e 0x72476e4b33848e 0x345994b37966e 0xd04484833a9667)) (q (w 0xaec12281769ad3 0x91c7c44db9857a 0x149605685249bc3 0x1a3607e80ef0d19) (w 0x252a6f5c2c312c1 0x293a70bc0ff0ed6 0x2b8c35b4a4f81d2 0x61406282a495c7))))) (q (q (q (q (w 0xfbc27f8ae30302 0x2b8e84987b089ff 0x2342730c49308c9 0x9245f24e7b809a) (w 0x3b762358a4a97cb 0xf4419883dd1cb1 0x21c601f88709cb3 0x321a772ca6f09fd)) (q (w 0x25244684e599cb2 0x1f5419d4ef78e0a 0x3c261658f6c8fab 0x157c7f84f3188e2) (w 0x3d762db8cad0bf6 0x165233ec2250cf9 0x28427b6c249161a 0xe6c1978337070a))) (q (q (w 0x67c10b4f8594ba 0x34ea7d5c561044a 0x3465d4d3b8a8a 0x27a46d98db9007e) (w 0x2e160bc8b849b73 0x31127fdcb0d1941 0x263c593425f84be 0x1ee47848850931f)) (q (w 0x23ba593d01b0b6e 0x5a40254c4589fe 0xfbc0818e168097 0x2c9c6b8881c9c2f) (w 0x1f42ca4d718b6e 0x38243854f0980f6 0x329446f50658e32 0x2342835c55d0faa)))) (q (q (q (w 0x36e66dc8db3006e 0x3f3647e82cb1f99 0x14cc83bc35714a9 0x80c10281b909ee) (w 0x424e3328e08a0ff 0x2cc79e509f81d2 0x42b63248304a157 0x17fa85bc1530225)) (q (w 0xd8421950bd846e 0x6f446e8a3aa19b 0x97612e80d291bb 0x1032872c4610739) (w 0xf4429f5103804a 0x31ea886c007151e 0x151c57f4c7b800e 0x157c7c24aff865e))) (q (q (w 0x443e027839c9f0b 0x2d7a888c1031559 0xb025afc56700b2 0x16845655113839e) (w 0x445e1e48594a22b 0x25f470a51198492 0x1a8288dc8490f3a 0x42465d511d9556)) (q (w 0x109c31b4cbb801a 0xda61b48462a23f 0x4486191831f080d 0x119c1e380391295) (w 0x2e470b8c87029a 0x9e405282a4a247 0x6140c0817502f2 0x449e2a289a0a24b)))))) (q (q (q (q (q (w 0x1d0653884eb0e81 0xd22538c0b31911 0xc848664c8986a2 0x2ffe0278bfea19b) (w 0x29e24eec3c713b9 0x4044a2436986d2 0x32ea4a2cd8f048e 0x2547e24a7986da)) (q (w 0x21143f3833a812b 0xcea65dc427084a 0xf144c28a130ea2 0x44a621391209f8b) (w 0x27da895c341120d 0x288c514512d9426 0x44be57a87849447 0x105a1c0c2c90701))) (q (q (w 0x2c46064417820a 0x21e60c18878981b 0x21e2898c0a31385 0xb5c4f8487982f6) (w 0x297c513858ea267 0x6440c5829aa26b 0x30267898c08a26f 0x1e7c3d091330f4d)) (q (w 0xefc57851398dbe 0xf7c1f48592a277 0x3f40808674a27b 0x18dc1f48acaa27f) (w 0x73c5445141884e 0xc8c00a8c7ea287 0x1cc0425145864a 0x45260ea8176a28f)))) (q (q (q (w 0x270a22bc58908ad 0x98c043514b816e 0x1504031514d81a6 0x45460ca890ca29f) (w 0x26ba8a9c5bb0f05 0x31a43c2515592f6 0x455e3c587830dba 0x21644008e09104d)) (q (w 0x3e367c68826a2b3 0x456e3b685c50f39 0x1c143dc8f370edd 0x1d863b087209e6f) (w 0x457600f801b0819 0x6f443588bf103d 0x309e1838c270c86 0x1eb43e1853b1631))) (q (q (w 0x1ef437087b10f76 0x1bac70486f29633 0x259415682d10dce 0x3c34759861911fa) (w 0x1ccc78e873aa2bf 0x22c05d8651002e 0x190c4bd8306a2c3 0x3a4225516390d6)) (q (w 0x459e43d8a6d22cb 0x22c1d98fd105d6 0xd446528503080e 0x11ac78985fd1856) (w 0x22c1d99166a2d3 0x1dbc2e287b8a2d7 0x10348ae8348a2db 0x20728b7c0b911a2))))) (q (q (q (q (w 0x19aa8b8c7790b8a 0x41341ad84491e0e 0xb12783c91b1b36 0x1b9438842c581d2) (w 0x1dec41686c71e32 0x1fe479d87ee8dcb 0x171442451738e16 0x272c40b51758f06)) (q (w 0x2bac48089f0a2ef 0x20b478c87110596 0x45e63d9882f102e 0x217a8bdc6692159) (w 0x115441a517d8752 0x3c348b1813688ab 0x45fe3318e08a2c7 0x46061ad8f2f1839))) (q (q (w 0x460e06f82d11839 0x454c42b518586b6 0x461e1628710a2a7 0x1eb416586ab209d) (w 0x46265628ce28d57 0x1ec43dd8fd70e09 0x19bc32588f711a6 0x35fa8c5c4c70cee)) (q (w 0x3f5c38d518da312 0x2dc63e4fd79042 0x464611084dca31f 0x1b7c89c89011639) (w 0x1e62480c7a70f3e 0x16ec4904b1d8752 0x19ac3258a3aa273 0x2b241d987672327)))) (q (q (q (w 0x12c42358ddd0dce 0x3bc457787ad0fde 0x16dc42451958962 0x158426e519790ae) (w 0x1d9a8cdc5fb2333 0x46767e986f315f2 0x1b848cfc1bd2309 0x1ec28ced19d0f76)) (q (w 0x46748d0c81f1fa6 0x46542358ac90766 0x3774258819709ba 0xd6c4bd8c1ca33b) (w 0x209c3e18f8d21d2 0x4654235919d10b2 0xa9c258819709ba 0x465657784b11de2))) (q (q (w 0x46568ca84b115e5 0xecc204808b22bd 0x6f431e86690ece 0x1fe40cb84dd0d62) (w 0x1fbc38586e7208e 0x460231ec4b11002 0x23fc787515f837a 0x1b5247fcf0d0d62)) (q (w 0x182c85488bf0d62 0xecc225866b0c42 0x37741538f2f1592 0x12c40cb84dd08d6) (w 0x23fc37550a9a32a 0x1374854870f103e 0x23fe8ca84b1032e 0x382433586212175))))))) (q (q (q (q (q (q (w 0x209c7c6846b10b2 0x4654235863d11fe 0x273231ec4b115e6 0x1c2c3fc87ad01d2) (w 0x23fe26e88010fde 0xd6c7e982c50e09 0x3a41658c26858b 0x468416287190f76)) (q (w 0x13740af88ff0ec2 0x11ac8b4856109a6 0x21ba162c4b1054e 0x39423b0c3050122) (w 0x2454598486f89d2 0x465457982c491ff 0x952162c63d0962 0xcc425142559e62))) (q (q (w 0x15ec12a463d865e 0x1fcc16287f10ad6 0x65c26e87ef0f8a 0x366a3f9c7ad097e) (w 0x112248ac2cb1c2a 0x6f42ff851d1646 0x1a0447b863906b6 0x20b43ed82548d03)) (q (w 0x24b42f084e70d02 0x15ec46986430c8a 0xb1448a42558596 0x12fc0cb84dd0fe6) (w 0x9562b5825489cf 0x1fcc16284e71a81 0x1fce25f85fa89cf 0x3c1a273c4e70aba)))) (q (q (q (w 0x3cb248ac4dd008a 0xa3c14a8f010756 0x65c0a88373122a 0x2b241d984bf15e6) (w 0x18f4253846b09ce 0x2142273c4bf058a 0xb146cf49158b8a 0x234a273c4e7139b)) (q (w 0x309e7e68b238c8a 0x190c322863911fd 0x3a46cdc8d311ff 0xb2c2358e911ca3) (w 0x352a783c2c509ce 0x375a783cf07058a 0x38e2783cf07058a 0x8bc68a4e398452))) (q (q (w 0x38e43a4856109ba 0x3f44350897f0946 0x3c1c27382c50e22 0xa7e14f8e089e63) (w 0x232251cc02d1471 0x424c41650a9808a 0x42ee074846b0fe2 0x45a6113917309b9)) (q (w 0x13742e2822f0ee9 0x1fdc8b487490ac2 0x25fc25190bb0756 0x139c1628f310d42) (w 0xe2443a44e79e0e 0x128c727897e9e63 0x13741138d3b0e92 0x40d4464855d005a))))) (q (q (q (q (w 0xb616284e71e0e 0x139e1c186610e91 0x20ac14285c50ef5 0x34ee01682c51e0e) (w 0xeac3fb828519f1 0xb6783802d1a76 0xa541b9828f1e59 0x1c03b902499f3)) (q (w 0x393e2e287789a77 0x2734162802d1bad 0xa1469d88d8805b 0xb161ef83e90b22) (w 0x37748b78f7d0691 0x44924e6c0b9081a 0x52c0a3915d01da 0x12c405c89cd02a6))) (q (q (w 0xaac23b85e09e0f 0x1f042db87b888ef 0x1aa423b82cb1efb 0x459433588f70c16) (w 0x4102812cfd101d2 0x47462b50bb8752 0x16dc6804c578692 0x40544194d0193aa)) (q (w 0x27564ea8d0122d3 0x1022680c3a9102d 0x1ee239ac3b30e6a 0x38ec07488ff0606) (w 0x11ac4648c011e0e 0xc0e2db84b1054e 0x16dc18182cb0f71 0x38ee1658e508607)))) (q (q (q (w 0x3004783871f08d6 0x12c418187c11192 0x35c44154303854e 0xc0c43482a70b6e) (w 0x13a47094303805a 0xf2412648698322 0xc0c25890a89ae3 0x365c2db90368607)) (q (w 0xc0e17583031d2e 0x18dc6cbc4bf1f91 0x168c47581249e0f 0x45946834125897e) (w 0x334a475c46b0766 0x23dc7b44fc98596 0x46241ed88d30c86 0x178c2f0853d06b6))) (q (q (w 0xf541d383ba8a7b 0x14f435488f70892 0xaaa29ec35b2312 0x21ec29e860b00d2) (w 0x3a47e6866b0c32 0x15ec41e871b1fae 0x380c1f783a90f7a 0x12c477889cc80d3)) (q (w 0x1d9c46986e08a7b 0x1abc354864b11ee 0x28a41d985970bc2 0xb42358ddd15e2) (w 0x18dc6cb83030c6e 0xb2c8b6483d8606 0x303429e883d1b2f 0x1d1a29ec4b1054e)))))) (q (q (q (q (q (w 0x10242ca883d80ee 0x1cd48b24e038962 0x1abc354862111ee 0x1c2a39ac5970bc2) (w 0x14f423587ad1ca2 0x2bc459e8a289ca3 0x18dc2358ddd1e5e 0x23fc0748e1a967b)) (q (w 0x38ba7b4c46b11a6 0x45ae2588ca522d6 0x1c148b587350bb1 0x394459e8c2b1ed2) (w 0x18dc258802d08d6 0x382239ac53d0606 0x459a728c53b2132 0x2d0c3824f698116))) (q (q (w 0x14ac0308040a133 0x38d468c81cd0086 0x2afc701872b0bf6 0x42628b9c4b11802) (w 0x39443dd91730766 0x176414485971a6a 0x30ac3b7916b04fe 0x3a42e284970936)) (q (w 0x1ef438287b90dc2 0x1cd416582d10f5a 0xa9c23586370a7a 0x103229ec303005a) (w 0x12fc05c916f18ae 0x4940f489d08e6b 0x16145a98565097e 0x192c4698d10824b)))) (q (q (q (w 0x11ac2cb85e10d5e 0xcdc181802d1452 0x12fc56483df0946 0x1cd46cb853d0c7a) (w 0x274629e863d094e 0x11ac3d68e3b0e15 0x1a6034917896a7 0x6e415680e91a0d)) (q (w 0x23ac56485f90a66 0xe241c1860b11ee 0x178425186af0d52 0x1a431e859707d2) (w 0xb429e89d116a6 0x18dc514406988d6 0x18f4181806911d7 0x2d4c7e4802d0a7a))) (q (q (w 0x1a6016853d13a2 0x24946d2853b207d 0x1a229ec2950ad2 0x49429a46798cf2) (w 0x335406a835b22ea 0x11ac47b844b0892 0x4962c283b3054e 0xa5429e909b0a69)) (q (w 0x17842ee82c30626 0xe241c581250d52 0x165c251858512ae 0x23ac16287351592) (w 0x129c31e8151051e 0x12fc60685fb0cf2 0x18dc01682a708d6 0x163a092c30300d2))))) (q (q (q (q (w 0x19ac26b860b1162 0x3a41ad8e090d0a 0x163c1478d70858b 0x3eea29ec2850b1a) (w 0x24436e467982be 0x459c35982850d0b 0xb440b083b30daa 0x377459e84d31592)) (q (w 0x1a4258812508d6 0x12c4884802d0606 0x1a60168da900d2 0x4314034802d1bb1) (w 0x2e4464402d805a 0x146a034c2a7166a 0x17ec034864f0792 0x366a034c427054e))) (q (q (w 0x3df416580691e5e 0x133423582eb084e 0x2112034c02d084e 0x1a47538125a186) (w 0x932034c02d084e 0x1a2181c3c9008a 0x1a601684272152 0x2a8a28dd18d22f1)) (q (w 0x20cc38f88b19f9a 0x104476e49d18f82 0x1aac3f84a298f62 0xc3e187882e8d57) (w 0x322a551cd7f102d 0xb2c82a4b3da312 0x8dc23b84dd055e 0x34f430586a900a6)))) (q (q (q (w 0x232433588f7224a 0x52c06a80ed0896 0xabe350814f028e 0xbac15786a12049) (w 0x2bb41d9864f0792 0x1c2a157c4430d42 0xa9c59348b19162 0x21d48b48b27a066)) (q (w 0x2c9c4e84b5388d6 0xcdc5a98e9693a3 0x129c23582af0712 0xb41f184a30c7a) (w 0x182c85e42af80d2 0x165c33b84dd0b1e 0xb2c5bf84c7032e 0x1eb43fc86ab0c17))) (q (q (w 0x23ec2ff46ab8fe2 0x163c1d982370892 0x1aa42f085970b1a 0x20b4165835b0d02) (w 0x2b6c6c546818f66 0xd6c2e2876f0172 0x1a0412a87bb0f72 0x1a84355819709ba)) (q (w 0x10442358bde84ab 0x1aac12a8b3c91f7 0x104403482af0d42 0x2a8a12ac46b005a) (w 0x1ec440b881f0c16 0x104423586ab04aa 0x956350802d00d2 0x1fc43f788b10f59))))))))) (q (q (q (q (q (q (q (q (w 0x462c340919a855f 0x1a062358411055e 0x1ec440b860b103d 0x954157851b0d02) (w 0x1a4208846b0d42 0x2f7c3d64255805a 0x162c45a460b8fe2 0x3540a68c8512c2)) (q (w 0x234c3bd88ff0172 0x162e165882b0b8a 0x13742c58f650a69 0x11ac3d982cb1c6a) (w 0x1a062ae8ef48b17 0x2e4468811d0295 0x23ec5798ce28d57 0x11ac208860b0b16))) (q (q (w 0x128c1c4838304aa 0x95601683e300d2 0x9543d88bdf102d 0xb4034841108d6) (w 0x1ecc71d871084ab 0x1ec22c5c46b102e 0x188447d860ba122 0x162c40fc4c70cee)) (q (w 0x1a4208846b04aa 0x1144ad4255805a 0x162c67c8c8a8b17 0xd6c235918702a2) (w 0x129c40b87f1105a 0x22c685482548b17 0xdcc51c8f251e69 0xa3c4e588b5852a)))) (q (q (q (w 0xa143ba48fb82a2 0x19dc31081350122 0x1b0438580e9098e 0x336247fc41108d6) (w 0xeac47f4a398752 0x10bc2c584a711f6 0xa3c45a8d7e91f7 0x8bc1ec48b582a2)) (q (w 0x65c40e84dd0b8a 0x131c33b86211afe 0x23ec3f788b50e1e 0xa9c235858b1162) (w 0xb403484a70822 0x32643f8425584aa 0x9547f6806904aa 0x24941498eae80d3))) (q (q (w 0xbaa12ac15b051a 0x2bb404b825513a2 0x12fc208846b0886 0x132431e83f9094e) (w 0x95601683e300d2 0x15c435085d10b19 0xa4e28d82ae851b 0xabe3f888ff0fdd)) (q (w 0xaba1eccfd710a5 0xe2414682931b4e 0x17e41fc83e30946 0x954217846b0822) (w 0xb403484c9097e 0x1ecc7b88710851b 0x1044235881f102e 0xa3429981b9097e))))) (q (q (q (q (w 0x18f41fc89850d36 0x132425183890bf2 0xa4e01683e300d2 0x19cc2638173102d) (w 0x137410186310c12 0x10442358681044e 0xabe51c8cd482e7 0xa4c0b9828519c1)) (q (w 0x95414685330372 0x18f4251869b0712 0xfe426484bf130a 0xb41f180690bf2) (w 0xb4213910080d3 0x23e4575402d80d2 0x1a40168d9e82e7 0x102405c8c7e805b))) (q (q (w 0xb244d94069981a 0x446c2db86f9137e 0x9567be82a709ba 0xb24146c5b70df1) (w 0xa9c856829392fa 0x112c3348d450a37 0x44944a880d505d6 0x2e420685fb068a)) (q (w 0x1a41d988c904aa 0x11ac60682a70d42 0xa9c24e890f120e 0xa7c1754255805a) (w 0x3a5c7e88f0d232e 0xb424e846b04aa 0xa7e1a288b884ab 0x413482c860522a5)))) (q (q (q (w 0x229c206458b91ee 0x18168b780b90226 0x196c20646319192 0x23248cb80b906b6) (w 0xecc74b82eb08d6 0x3072034c6a100d2 0x6f406f86818592 0x207e41686ed1e32)) (q (w 0x1eea034c2a700d1 0x1dc2ca48a79e76 0x465a458c40918fe 0x3a5c2358fd1213e) (w 0x9546eb8069116b 0x9567ee90ac80d3 0xecc33b88a90815 0x22a60748a8b098e))) (q (q (w 0x22d603484bf1169 0x22d43f784b11b39 0x3da4206406980d2 0x2cfc28d48b58766) (w 0x37c1468fe88a37 0x2e420483b30a36 0xa3623588c91efa 0x46404183591f31)) (q (w 0x23dc308844b089a 0x1b2c18286430c8a 0x16dc41b86f112fa 0x20c7cc451b854e) (w 0x18641ac86110232 0x10240458eb31502 0x1be41648b430766 0xfbc28d88430da2)))))) (q (q (q (q (q (w 0xa9c14940838af6 0x102405680828527 0x3df474b8b430766 0xa3479788c91fa2) (w 0x127481a408388d6 0x20e041802d051b 0x20c28dc4b12069 0x1fbc5798a428107)) (q (w 0x1a404188170962 0x23e61978bce8107 0x23e41538c0d0c61 0x3f42318c083098a) (w 0xecc3188db71686 0x131423588f91592 0x9342c746318106 0x2db40c884e909de))) (q (q (w 0x41ac65647358e6a 0x2324199849f0172 0x1a41538c0d0e6a 0xcce01686310106) (w 0x15745ca8b731169 0x2ec5da47358a82 0x3d7439a8824916b 0x3f440928b6d195a)) (q (w 0xb423586310666 0x19da199c08300d2 0x150443a46319daa 0x33fa39ac4c511f2) (w 0x1cd443ad0150b6e 0x131401690171d2e 0x41fc0e984dc8e6b 0x18741ab862f0a66)))) (q (q (q (w 0x3fac43d8a8110e6 0x3a4464808b015a 0x4594161917a91f7 0x23ec20583b31732) (w 0x15045b980631152 0x3df47e88875098a 0xcec25f846b1d2e 0x12842fc886f093e)) (q (w 0x1a404183330e6a 0x1a60418db7005a 0x32c2c782732269 0x241c65286a10dfe) (w 0x20e2cf85d90c6e 0x1a8430288d90b1d 0x1c62199c59f181a 0x3c54387870b22be))) (q (q (w 0x8dc161819709ba 0x23ac5ba858f0c46 0xccc2cf846b0d42 0xb4034808311f2) (w 0xf243a34333854e 0x32943508e2f0b1e 0x18dc153833316da 0xb4034859f0bb2)) (q (w 0x17ec28f8aae8667 0x127e05c84290536 0x112c36a91930e09 0x1c3a28fcf2f22ce) (w 0x147c3d886eb1f46 0x1bfc04580cb093e 0x18dc2358907194a 0x147e2cf8a5f0bb2))))) (q (q (q (q (w 0x9842ae899705f1 0x23e431188eb12ae 0x18dc2cf82a70a3e 0x36a228fc3df0766) (w 0x147c24e8b6d0a06 0x176431b83331c5e 0xcce01680690b3e 0x147e201883d11c5)) (q (w 0x9644bc81ef0e91 0x2dd42c784a50c46 0x18dc47c86a111d6 0x12c42fc859f14be) (w 0x1fc416287108c0b 0x1c6a3a3c82d102e 0xb163fd8853058a 0xc24303c6070ad9))) (q (q (w 0x214c162882090a7 0x14e426e87470006 0x236c2f881df042e 0x9c412c897905ee) (w 0x140c350858f210e 0xa9c235860516da 0x176427d8a5f0c6e 0x17e401680690b3e)) (q (w 0xb1619984bf0962 0x265c1c189571431 0x15046e18aaf201a 0x297c31b88f911d6) (w 0x181625885f90b3e 0x205c3d98a4f0e21 0x3fe413f83b3055e 0x140c1a8840b20da)))) (q (q (q (w 0x147c162860516da 0x297c19984b1097e 0x1a42cf86370bb2 0x1a601682a708d6) (w 0x13a44c283030b1d 0x22ba157c9070322 0x22c2162c1990122 0x42a403443038d42)) (q (w 0xabc277833a8667 0x24e2157c4950932 0x454c82c891b205a 0x164228fd17712b6) (w 0x42ec48d46058bce 0x214e350897e8e8f 0x419243acf2f0555 0x19bc31088f71e1e))) (q (q (w 0xc81a48a98cee 0x395c73f8d22915f 0x23ee140822704f6 0x137425882ff115d) (w 0x1a42fc88c911f6 0x12c44ea802d0666 0x1bf435043338666 0x14f41478eaf0dfb)) (q (w 0x1a4199859f14be 0x241a034c02d054e 0x22a42634333884a 0x207e40f87b28a7b) (w 0x246c263858b0cdd 0x22a61ad8ada8b17 0x22be8cb8b351d2e 0x2b44578f2f0a79))))))) (q (q (q (q (q (q (w 0x1044235881f0b16 0x13741f188f90886 0x1a44878333032e 0x3cc229ec2a7005a) (w 0xb24514458b91f2 0x14f43d888170dd6 0x243c19984a50b16 0xb403483e3054e)) (q (w 0xa36016828d0a7b 0x465c74b88a91909 0x104423580b90d56 0x1aae7ca84c68b17) (w 0x23242c5841108d6 0xa3629e8069051a 0x162e2ae886f1209 0x12842c5828d05d5))) (q (q (w 0xa36034802d0a7a 0x275229ec90f0665 0xa9c016853d051a 0x3cec388481f80d2) (w 0x12741468c8a9153 0x272a40fc02d103e 0x40d2146c81f051a 0x12fc208846b0d56)) (q (w 0x1aae034828d0992 0x1aac3d88be7102d 0x1044235828d0992 0x1094157428d80d2) (w 0x1a415390350962 0xa32157c02d051a 0x89c77a46aba152 0xa3435585f9012e)))) (q (q (q (w 0x1a41f188f90886 0x147a40fc2af098a 0x207c85484bf0506 0x1a41f188f90886) (w 0x147e15784c5051a 0x89c26e80031191 0xbfc35585f91322 0xbcc4998b6d055e)) (q (w 0x1a428f802d051a 0xd6c07486da8d57 0x465c74b8fd10cde 0x1d1c02284bf1c6e) (w 0xbcc49984230d56 0x1a4235851f0942 0xa36157802d051a 0x147e1468735055d))) (q (q (w 0x147c250858b13a9 0xb415784c5051a 0x111a146c2eb00d2 0x292c3d842af81be) (w 0x147e5618d7e898b 0x1ecc06f84471359 0xb0c2cf84270dda 0xabc52586e0888f)) (q (w 0x104422384c70cde 0x271a157c2c30b3e 0x109c1578ac31396 0xb0c20884c4855f) (w 0xf8c31182af102e 0x109c235802d0b3e 0x205c28f8069051a 0x11ac31182af0fde))))) (q (q (q (q (w 0xb42cf842707c6 0x1eda157c069051a 0x24cc16182f31496 0x10ac1578b6d1052) (w 0x1a4208828d084e 0x2552016c46b005a 0xcb425284b104e6 0x12c489440698656)) (q (w 0xcac1968f510946 0x102c2088172851b 0x4418f832322c2 0xfbc6ae8709002a) (w 0x1f3c3ee835b0fa6 0x2b3c2fc852f0f8e 0xa342f3859f093a 0x45142ca858d00d2))) (q (q (w 0xc8c18f832d0642 0xa9c01683250652 0x1a14359402d88d6 0xabe46a8a8c80d3) (w 0x111e80d86a11192 0xf7c56444c5805a 0x129c2588ddd098a 0x147c1f184468a3f)) (q (w 0x3e7c2094447805a 0x200437d88590e42 0x147e7f088008827 0x162e25883df154d) (w 0x2832342c02d2035 0x2e4355c4a92206 0x1cd625888c90db7 0x2834335808b15b9)))) (q (q (q (w 0x291406a8d1d0896 0x23242fd82af0a5a 0x19fc258846b0e6a 0x133425583890706) (w 0x133456483b3094e 0x111c2c586850962 0x449239acddd094e 0x2e450d814b1ede)) (q (w 0x129c2588c9d1192 0x129c39a8baa8e8f 0x193c68e8a34903f 0x23542968591148a) (w 0x23242fd8247055e 0x19fc2588747103e 0x12ac1c483830d0a 0x377425384470b16))) (q (q (w 0x2d22223c2eb0e6a 0x3a3c46447359fde 0x111c03288c88e8f 0x2faa032c4a70962) (w 0x1a54335444781b6 0x1b7c3c6835b0892 0x1e5c3c9879f0f4e 0x33545fb91748d2b)) (q (w 0x1034333833d11e6 0x2bdc06a813b0896 0x12c40ab91350b12 0x1a8462a83b3084e) (w 0x22be48a878a903f 0x23cc09c91050725 0x112433586670c42 0x345466a917506b6)))))) (q (q (q (q (q (w 0xecc21384d3103e 0x207e8b884b115e2 0x2bdc355813b02c5 0x315440f82470516) (w 0x2bc41d98695032e 0xb421384d30d42 0x129c258806508d6 0x3d3485c46959bba)) (q (w 0x1e5c3d386df0e06 0x1b9c5a4870a903f 0x1bcc5a4871891f7 0x23fe22488fb06b6) (w 0x34c40dc82db03f5 0x15e40cc8505040e 0x81e71c87170e02 0x81c63180690271))) (q (q (w 0x23fc33586330c42 0x1a63508c550826 0x1de43878f390d89 0x207c1428069103a) (w 0x65c57781610ade 0xe2c57883b30d2a 0x44ec25584d30712 0x12c46ee802d08d6)) (q (w 0x1a603284a7084e 0x1e4c3c689010e05 0x2e44a28e2c840f 0x14ec8ba438b87de) (w 0x22bc209c5dd19b2 0x23dc1a486a9192e 0x35409d844b081a 0x18ce2588bf315ee)))) (q (q (q (w 0x61c10a82751a3d 0x103415c82fd03de 0x4341a480350076 0x18cc1038af71a3a) (w 0x109c47585970962 0x12c454c8af10766 0x109c47585890b46 0x11ac6ec8af10792)) (q (w 0x129c0328ddd005a 0x1aa4209420780d2 0x431447f841391ee 0x165c1d9828522e2) (w 0x81c57788eb15e2 0x3774235806909a6 0x129c03284270962 0x81e06d8a2e80d3))) (q (q (w 0x129c2588af300d1 0x1b742e286f08c67 0x23fe8b68cd70d2b 0x129c25886db1399) (w 0x1e2c0cc890c8db7 0x1b6c47f87c310a2 0x6666ee84a70ade 0x1b6e0ea810d15ed)) (q (w 0x1b7c3c68b4d0f4d 0xb423581990db6 0x318c68a41998372 0x1a542f086af0c42) (w 0x81c39046db9bb2 0xb0c36d88270df6 0x207c0ea810d0576 0x15bc0cc8aef050a))))) (q (q (q (q (w 0x14bc29a85650372 0x165c2d185890b0a 0x12ac1c4863311d6 0x162c1d983c912ae) (w 0x109c31b806915e2 0x11ac6ee84a700ca 0x70c4bc4065805a 0x3fcc15e80698482)) (q (w 0x37920ccc11d0246 0x2e6c60b42079eb2 0x35b42588196894f 0xaea2b7c02d0f26) (w 0x2c3a034c2bd00d2 0xecc32d458b919a 0x5da319c409081a 0x3b3c5fa803b01e6))) (q (q (w 0x1a844bf84c48cb7 0x3c02e8c94898b 0x89411080090026 0x12fc25183370e92) (w 0x15bc0cb8c550962 0x1314350897f0ac2 0x18cc04589808adf 0x12c42138ef10e06)) (q (w 0xd6c6af879308d6 0xb43c9879f0f1a 0xaea36dc4c500ca 0x5745fa8c4f1d7a) (w 0x134c68c85d90246 0x18dc6158ef10a06 0x23fe258849b084e 0x3354480c3ab19b9)))) (q (q (q (w 0x25fc48ac8ff121f 0x131436d80650d42 0xb940078b0e9323 0x1aac05d865b023e) (w 0xa242e985fd0bf2 0x26441238a8d17c2 0x315447f84a3066e 0x194262856f0db6)) (q (w 0xae2262c6a112fe 0x1d1417285d317d2 0x1de41238a8d0512 0x23fc25183890b8a) (w 0x1e5c40e82eb18aa 0xb4350897f098a 0x214c25144c580ca 0x89c2b084b10e92))) (q (q (w 0x1d1c342456f832e 0x44222b7c4c50ade 0x24546af84b1084e 0x15bc01686a112fe) (w 0x15bc14284c500ca 0x3cc0bd44c5898a 0x1b6e20184a88adf 0x1d1e3c98b1d0f41)) (q (w 0x233407981770571 0x1eb2253cb9b094e 0x15ba429c7f117ce 0xc3c41a456f81ee) (w 0x3dc079873291ff 0x23d647a89f0922b 0x1b1a4c8c731001d 0x91c5f049bf99ce)))))))) (q (q (q (q (q (q (w 0x112427e8666938f 0x1e943ce835b0a76 0x1e4c3cf87a70f42 0x3a5446444fd88d6) (w 0x25fc57683b309fa 0x13f601684c50d42 0xbaa4e6c0ef1b25 0x9cc65244fd89fa)) (q (w 0x165c2c785d911b2 0x112447b86a90bba 0x30ac70183b30792 0x1d1c23584b1084e) (w 0x1e9c3d0835b0a76 0x1a843cd87930f3e 0x354209844a91b3 0x44d42cb85890576))) (q (q (w 0xd1455f88b90766 0x104e31b86a1094e 0x11ac20981231f75 0x109c31b8c2b0936) (w 0x12c454c88af0962 0x131427e802d11b2 0x73c0bb441380ca 0x15a408f8a450937)) (q (w 0x22d488c85fb0cb6 0x30ac20989d18d42 0x236425884270c6e 0x194262802d09fa) (w 0x15a467a84a68827 0xb740af85fb0626 0x12c421386370826 0x19426288d918aa)))) (q (q (q (w 0x36a435084fd005a 0x27447274413898a 0x207425884271856 0x104c3cb881b098a) (w 0x340403284fd005a 0x104c26288210fde 0x104c2b2893c8827 0xe241c1867e894f)) (q (w 0xfa47ab88c8898b 0x129c26284a307be 0x104a253c6850826 0x15bc4c744fd95e6) (w 0x3a9c6158c01116a 0x23241238869055e 0x1a1403284b1092e 0xf7c1f18ac8892f))) (q (q (w 0xb842968e128cff 0x128a434c2bb0582 0x3aba46cc3370672 0x12a422181a104fa) (w 0x7547728feb0d56 0x3b3a4c7c54b0a66 0x263c434852d023e 0x128c15783890706)) (q (w 0x104c31e80650cfe 0xfa47ab42af848e 0x38dc388486987be 0x3544918a2f0cee) (w 0x12a4272819517ea 0x14cc20181b903aa 0x12fc04b84dd1e62 0x18f423582af0bf2))))) (q (q (q (q (w 0x128c1c1838911b2 0x104c43488d51eae 0x23241238efd048e 0x104c34284a7092e) (w 0x125e016915a855f 0x157466591271f59 0x13962138f06894f 0xaec29684571bc9)) (q (w 0x4740ae82bd189e 0x12c42fd84270246 0x109c31b84b11f76 0x104c157849709ca) (w 0x65c253445780ca 0x104c61587931a42 0xabc21380650c6e 0x5da253c02d0962))) (q (q (w 0x196c08f8a451536 0x300445a8679094e 0x109c31b8c2b08ae 0xabc20980650962) (w 0x2b242c288ea88af 0x104c5798ce0894f 0x34dc81744e588ae 0x297c12581991d5e)) (q (w 0xfa44bf8bf90b22 0x128c5e083df07d6 0x66646c81d1098a 0xfa45fc8a5f0535) (w 0x90444143eb87be 0x14147578a2f05c2 0x152c0dc85711a2a 0xe241c1852f0a66)))) (q (q (q (w 0x8b22c2c3eb0946 0x1a6c5e0854b0712 0x25c26e85850bf2 0x236431e80650332) (w 0x13942fc84bf22b6 0xb420982af08ae 0x3aba0ccc45719c2 0x14bc2a5822b051e)) (q (w 0x8b61c483830e92 0xdce5d3811d06e5 0xfa44bf8bf91fed 0x8b611684a307be) (w 0xe245fc822b2019 0x8b45e083f91dea 0x33842fc88d906e6 0x1942728199092e))) (q (q (w 0x6662098457055e 0x2a52116c55d09cd 0x102c1a4800506ea 0xf7c1f4859104e6) (w 0x344c2a2822d0946 0xb431e827f0512 0x141475743738aba 0x8b42b88ae70a5e)) (q (w 0x1a6c5e083f90712 0xabc2ae84fd06e6 0x66446c84130c7a 0xb43cc8e6b08ae) (w 0x3bb4297437388ae 0xe0c1c4855d045a 0x2ec8a48534892f 0x129e35584a71802)))))) (q (q (q (q (q (w 0x14b4767811f1489 0x1942fd84a7138e 0x13141c183890c7a 0x66443484a3092e) (w 0x19620982af08ae 0x17e4297854b1dd9 0x128c1c4838300ca 0x115c157837310d2)) (q (w 0x431a032c1990826 0xccc258876d0106 0x56485c411f8f36 0x19ac310811f09a6) (w 0x1e7c1d9835b0892 0x12c43cb846b0606 0x47e3cd8333093a 0x6663c98af31a41))) (q (q (w 0x194258811f005a 0x1e4c6b6802d0f26 0x40ac3dd411f805a 0x4e438042af8dc2) (w 0xdce25f89cc8607 0x104e16f8b111e3d 0x14ba22bce070e31 0x2dd425283830712)) (q (w 0x3d142938aae892f 0x20e21380828947 0x37d21f5c3e307d5 0x1a844af89790a0a) (w 0x10446d38852894f 0x3ff2272c59f14be 0x139417382e31c92 0x17b417182e7094e)))) (q (q (q (w 0x11ac89b83eb0c46 0x2324041859f023e 0x36f431144e780ca 0x47c350867f12be) (w 0x23e403288c90b3e 0x152e757895c89fb 0x18dc52f829109f9 0x167c04184e7085e)) (q (w 0x1392273c0651192 0xb8c17390bf094e 0xfbc1f586230bda 0x405c25f859f08d6) (w 0x7cc69543eb8962 0x3ffc17381c31b86 0x10bc148809714be 0x12c425f901707d6))) (q (q (w 0x167c08f84e70bf2 0xafa1f5c0651192 0x370c05e85271a3a 0x1bfc0658cab093e) (w 0x38bc65283c91fca 0x109c48385d914be 0x10a4274859f023e 0x127e03288c907d6)) (q (w 0x214c6458a4b19c5 0x11ac57982c30822 0xb8c1738eaf14be 0x127c47c867f0c46) (w 0x167c1f58429023e 0x404224fc8c900ca 0xfe447144a78aba 0x14cc85f82b114be))))) (q (q (q (w 0x17b417182e70706 0x167c1f78623094a 0x139625f84b10bf2 0x23ac7ff82e717f5) (w 0xf7c1f18bf914be 0x12c425f88f909ca 0xfac21484e9093e 0x194464859f023e)) (q (w 0x347405e8ca487d7 0x127e2588159120e 0xc4c24f88f911d5 0x2a740ef8b8718b2) (w 0x297c14782970aa6 0x24cc1c48bc10bb2 0xfac56182df1e56 0x194464859f023e))) (q (q (w 0x140c24e8da883bf 0x167c2508bc10bb2 0x77c174893316da 0x47e032811f1192) (w 0x2fd476788b5168d 0x13bc35289070666 0x1a840efd119151a 0xfae342811f00ca)) (q (w 0x76c0868d791439 0x1a945fa8ecf0076 0x65c6539119151a 0xec767449f8bf6) (w 0x1a9462284e597ea 0x1a842b48a8d192e 0x127c2fd824707de 0x127e08f868507d6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,1004403328727646255),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(16,8191106557836413485191),(22,8966113035201688485947),(34,136354341593271),(37,37222846517228019213326998165016215700),(48,113261375897743),(49,71939794188743398680805580),(50,76171292748756839694975170),(52,73450656103665879947215002),(65,42041886288398863301695484351670141120),(74,7896026205551489114135),(75,123160269013145),(76,122609976393806),(78,1013412731167121555),(107,9187568539678377894089),(110,9335174031210079281335),(135,981886983952629915),(136,1076465869292830766),(143,73450397984372232077983926),(146,2031845),(158,9335146982121907085472),(179,869295344000442415),(182,2089335797133173826439968242941962),(183,10994736881380184383498),(184,11289920813158069854226),(185,29319845736440269612998687),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(191,117660630597718),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,1026919682631073959),(203,16175055023),(204,1058467972048699450),(205,15033172055),(206,123709756276893),(210,95668787273862),(211,100066833784966),(212,391848903789723673),(213,68917073752784360724512928),(216,128105319817359),(218,1049464069583937707),(221,75264524673627466696622253),(223,777516413555760094553181634604),(224,68917073748282960992985282),(235,837765199746654346),(236,1053944579064430763),(237,1053937981860438154),(238,1053944578930204810),(239,344406966321044208012376728748600874983607),(250,41875144472763757057525538908229812372),(256,4612167939325604323375),(259,549710667370013839715072196760),(260,71335294326890695084089519),(261,8818367923283498885267),(262,1071977121730117771),(273,16644964558),(278,1085496717645291693),(279,106115153797167),(280,131954281685166),(281,864791196094308504),(285,33853944816845430664478764),(294,837769598330101906),(295,1089971177462849682),(296,1089973376486105234),(297,1013416029702013070),(298,8043483013417389219871),(299,63140865398124028221031242144504447042),(302,65289816484909532983795862),(303,139102986346675),(308,1094498966950027442),(310,8670987648569691291822),(311,35737819275295),(326,9298253509369731408067),(329,1116978473857425467),(335,68916963040788673559994503),(337,136351657074840),(343,579413972580698003049355411487),(354,3800277003005015089177),(355,1139544311555612853),(358,4868357726708106529163214493966366),(373,16644784218),(375,8966117539901095993546),(378,1139514620849135674),(384,292766963208503318),(385,1288129559589732374),(391,8855491120847081283680),(403,297135835857889432578000699416),(409,76472970819354333613318338),(415,963875878675734592),(417,8892330556458223648903),(420,113263121064070),(421,8781650097514397425866),(422,117661570228358),(431,12175328519691929477130),(434,68916594069877852527411339),(436,70730351792736862400528523),(441,7932942221043364503687),(442,981897982156300426),(443,70730351788228314701971594),(444,1053962173263995018),(445,1053962173398212746),(448,3947895998188370501658),(453,601705962408625650961581490310),(455,8043262357376545972255),(458,71939720181063231424790694),(462,113813011087502),(463,76473561164692741804105885),(466,8781618568468245332103),(474,2028466291749516060031442563031050),(476,8412728726838417309849),(477,34458075595187426402336786),(486,981902380739747986),(487,1089988771796639890),(488,1089990970819895442),(489,1089990970954113170),(492,7018308004812538888719964559761467),(501,41210997074290028070192113700507861186),(505,3579082731498989117471),(521,626463553456856899838322901138),(523,67103463536317898333356191),(526,4612122917624927969311),(529,8412692696941886718105),(532,9335174031210683580598),(534,1094495120471548102),(537,9187505493132019597506),(538,9187505488733100589209),(540,104576031414278396255133725),(542,76171514204269013838307544),(543,1008925627905581208),(547,10551947467966604615705),(554,1135039062526771324),(555,8634058098081557733406),(558,623994324130717185555184304282),(566,226507784462395),(567,123323420671525002857349186),(571,7708093149182888012823166202634266),(572,12987624833859011223644),(573,1080977173152276544),(574,15034138720),(575,16241918016),(587,42041764581562143267176536923340202140),(589,7158178969948368552070),(591,2765623197962866540613107173532171987722666130),(593,9335147005211651252395),(595,1121528814206017705),(596,1094477526070509718),(610,1058467422225785007),(618,1121520017038639257),(620,73450287285873046319087750),(621,990912328639307915),(622,1425454),(623,1982691),(624,623994324130726197704858771626),(625,16040878255),(626,1094478076094898315),(632,70730425570672415227732015),(634,981871590654828571),(639,5030592245946530068857430998073478),(640,36272091640008663909163026),(645,136355549880488),(646,131957033337000),(647,136355079848104),(650,63145348290970494991996903881989120026),(653,136354408882272),(655,9298086840439994327101),(656,1089970077414260850),(658,6752197464743073595478),(660,130305953980587),(670,5132006769542709427399196428157084),(671,968389382498336903),(677,76473745663674068514472104),(682,1135039063399416012),(683,1080994218401956012),(684,1135037413930541228),(685,1135039063399170220),(695,1022419930287661190),(705,4612203982417885093917),(709,601709588411321238805166506118),(716,9298249016208954138736),(717,1062978716488294539),(718,1013428127551529110),(724,1139547611030290645),(726,9150688575525389566132),(727,74962440810696296556298390),(728,76171366630310925731004551),(729,1135043461982617780),(740,15973605535),(742,1032515441575152628214060523546),(754,8458074324795364698291946002014234),(763,1117015867252736089),(766,76171219038350535756120285),(767,11585037196439035723823),(768,14942159955973048975366),(769,15089733908562725388294),(770,9335147006313444819122),(771,176479200444520),(772,3514655),(773,10552519500444350283835),(774,1292601820317581404),(775,3449113),(776,3416349),(777,4612122900030191558685),(778,3547421),(779,3121473),(783,106394770402113085169139809),(784,3547423),(785,76473561110659443088392348),(786,8228094636420488282251),(787,116009685147786),(789,1364693503376367647),(791,3481903),(792,1589803657770450970),(793,549710667369743574253500489802),(795,16711983320),(796,3383611),(797,16644980950),(799,3121467),(800,80273610948675),(805,3547457),(806,36272091640008665385680948),(807,119861331779735),(808,711649014735487006),(809,80273610948710),(810,1837523629186318402),(812,3383631),(813,73449401725068868234485894),(815,12765628834750780817487),(816,1071985917487882413),(817,2842945),(818,23287029786),(820,3514715),(822,1089951383434608754),(825,3514721),(826,1080944184179867760),(828,75264044999740252650741917),(830,8892402600856377434251),(831,67103537417883530517086402),(832,227808473021317092718367973402),(833,3416427),(834,74962366929142210520268986),(837,123709823844567),(838,6899798441129537486876),(839,11585118260681968443421),(841,1139544862318485724),(842,12215091228),(845,1026942225639629000),(846,1360215742540636207),(847,1116972981198831736),(848,1917155),(849,76473708765672976156090523),(850,136355885326525),(851,1085491219147604103),(853,601705962445645242099201065110),(854,8191318252860174885003),(856,94905289007684416478355482),(859,684627416971264024),(876,10552249264671740616726),(877,73450471757835527735664806),(882,318541518243955759350364316440427875754043),(894,1139544861378617517),(895,76473745596118427655225504),(913,596759038582136555363808903362),(915,4503157976597392033060930657566774),(916,837749804301860922),(917,864771402066083904),(918,1013431976446238923),(919,4611951758295274070038),(920,102815948316811),(921,927821796849270862),(922,562999986703556637),(923,963869287847886934),(925,981864992377716826),(926,1008886590141939808),(928,76171477306280565729231048),(929,157236001497113),(930,981883686357368922),(931,1080987069697179706),(932,1085498366912733360),(933,1135006073687965820),(935,1058467972115964102),(936,8966104026902922125513),(938,614085967522769794793001386134),(939,1139513522210095258),(940,1117015311188238426),(941,7895918117511165567110),(942,6715326495144419672203),(943,8191178615430451503246),(944,2398346975798534291481),(945,1071977122200412365),(946,2842689),(947,12765561280206010277917),(948,72544183234950541930258463),(949,824246153117778006),(955,7896048723000072126550),(970,9298140900131283918875),(1002,626472622171621151705660981442),(1017,15973671071),(1027,83017490464799),(1031,8855401009271242760281),(1039,76170370253894177950154810),(1054,12483715223),(1059,15973752991),(1075,1117005965339533409),(1076,1094496219781619895),(1077,3383583),(1078,35738154688534),(1079,8781708650906891436236),(1080,1071978770997797003),(1081,1117015863091576921),(1082,94906506713487256108621874),(1083,19260776508),(1084,623994324130717167960246534278),(1085,1288079525166702614),(1086,783720354011013254),(1087,3547201),(1088,2351169),(1090,1071975473000079495),(1091,8264979067335235330075),(1092,3383599),(1093,981886980193509403),(1094,2892063),(1095,436899747295649814),(1096,16106963041),(1097,131951999328286),(1098,100617260703894),(1099,292766964282376230),(1100,1058466873409683663),(1101,130857723322563),(1102,8781650092016101015691),(1103,584376615431939790232647909516),(1104,1071978770997665931),(1105,1058448728514674830),(1106,103366643630123),(1107,70729244407042865610743839),(1108,67705675551484468796022831),(1109,8855419025868775497821),(1110,227056332267567),(1111,16912924796),(1112,601707171592830304607492587702),(1113,131956429242426),(1114,8191327264457543311495),(1115,131954281029696),(1116,68916963040788673358667911),(1117,1753209),(1118,2031830),(1119,157236270161951),(1120,8191322730068435910791),(1121,977334451627892796),(1122,16644751542),(1123,113261912268854),(1124,2031798),(1125,173177041051677),(1126,8965991420966902775942),(1127,14630723674),(1128,968374535870169230),(1129,175930249584699),(1130,138555110105300),(1131,157233854013465),(1133,139104596893867),(1134,32341164021669329054703642),(1135,139104396075240),(1136,75264044999740254328471712),(1137,1139547611231568050),(1138,1013431975439237273),(1139,10552519497145681133599),(1140,1013428124329910414),(1141,1121530463741739208),(1142,8191286710067912761498),(1143,963850593868234838),(1144,23689961532),(1145,3481935),(1146,4612194984015327404092),(1147,3383643),(1148,1008927827197239452),(1149,856716772695067061192363753550),(1150,3416379),(1151,9298240005718076661856),(1152,15033876559),(1153,1134987379708313724),(1154,76473450479740094625972418),(1155,9335079445721964413122),(1156,1139531116141191322),(1157,139103322202272),(1158,4362461222),(1159,15034073270),(1160,878304192523108507),(1161,122060556427459),(1162,7600900817820719300686),(1163,16980418780),(1164,138555109851260),(1165,136353267761230),(1166,1085496717980573866),(1167,117659959279646),(1168,819735405792378934),(1170,869290946961080477),(1171,1139516820342284448),(1172,138552827887740),(1173,9335079443522806939842),(1174,3416445),(1175,136354475982944),(1176,8191286716664982528139),(1177,16980418748),(1178,136353804664890),(1179,136353804435486),(1180,136351656951838),(1181,8191142586633432547467),(1182,15973753047),(1183,133606032556210),(1184,16309330098),(1185,65893393987040002270527634),(1186,73450176483814163774267526),(1187,8191340775807120760979),(1188,7084265876919165763648),(1189,67103315912804819283296390),(1190,842260551895662682),(1191,614091709994231467421266542739),(1192,8191142586083341156491),(1193,8191196638075298168971),(1194,122060220686486),(1195,1026942225236975816),(1196,932341340804694166),(1197,136354475720800),(1199,1139547611231699122),(1200,35738154819622),(1201,15101190319),(1202,3416411),(1203,1139547611231748312),(1204,73450434864344629054169222),(1205,2744607),(1206,599230082477750442390086344843),(1207,76171477315288311585497263),(1208,71939277553793149131014278),(1209,117661167575174),(1210,16644874454),(1211,824256598411174023),(1212,1026919683100868776),(1213,1134992872366907451),(1214,837755299443515453),(1215,133605831188693),(1216,4362330134),(1217,8265123215508995563547),(1218,16309330130),(1219,25841073643542),(1220,8191327264458348347539),(1221,16242098279),(1222,837756402579324955),(1224,8412557569709195894923),(1225,3481969),(1226,1135030266030686301),(1227,1071985917487980717),(1228,103908211286058),(1229,132507124498601),(1230,1071974922706862215),(1231,136352328237229),(1232,105564995961004),(1233,130856783569091),(1234,9150593986187239162008),(1235,76171219020335035855536300),(1236,8781650092012610896007),(1237,12550840474),(1238,27649384508),(1239,292766965087748122),(1240,175930249584669),(1241,35738154819626),(1242,562985691509022762),(1243,71939720181062681064751242),(1244,563013731270271036),(1245,21476384833),(1246,8265136746105329164440),(1247,8264825944946160099359),(1248,8191345281055680061599),(1249,932333094467453063),(1250,1071985919098314891),(1252,1071985919098216587),(1253,16107815009),(1255,113257281798241),(1257,626466576841461225469628711106),(1258,136355549806798),(1259,1085485721589465289),(1260,1117027414004408500),(1261,1071985919098724522),(1262,8191345281056015605907),(1263,3481963),(1264,1071960626908471438),(1265,1071952929991499918),(1266,8966117539351071154311),(1267,1135026963334570077),(1268,122060489121946),(1269,1013416029702013078),(1270,1139544860908855483),(1271,9335147001915733975254),(1273,10551947485560669724697),(1274,8191327264457946112150),(1275,123709555335328),(1276,123709958037715),(1277,131954280882240),(1278,1094495120404332698),(1279,999912930287149198),(1280,68916704772862492213305538),(1281,986376289995956366),(1282,7084252354570109820987),(1283,999917328870465671),(1284,68916963067816319242567830),(1285,113813010899103),(1286,8965959893570152480902),(1287,8302034752697594962123),(1288,9150670558927857156296),(1289,8412728726839155589314),(1290,7084401006900703273116),(1291,16175055055),(1294,136352328163480),(1295,7084387452663326171179),(1296,15772377295),(1297,623997044361407790160434364616),(1298,8412728729038447247554),(1299,864791196027125912),(1301,8781650092015765151883),(1302,1085489569880162502),(1303,25841342079002),(1304,113812541137055),(1305,6899906537966760255622),(1306,824256600021844102),(1307,1121520017173307552),(1309,175926223003677),(1310,66801195268999683409158331),(1311,74960522106096258303393944),(1312,9298280542513307254996),(1314,1094477526070542490),(1315,869297544030929050),(1316,9039899997201130422428),(1317,436899747295928380),(1318,8966117539351138853014),(1320,8191340772507713495179),(1321,133605831123122),(1322,355825057190371354),(1323,8966135555399117086874),(1324,129207314800838),(1325,1121530462063894697),(1326,71939720343215909902057670),(1327,136905573990569),(1328,999917328870744214),(1329,157786428899416),(1330,3579078226246335963158),(1331,999919527894032538),(1332,1288077324264357913),(1333,1094498968359362743),(1334,2842911),(1335,7932942225442417565830),(1336,67103463630903385844244614),(1337,1292566082363932698),(1338,9187491980683735875734),(1339,139104597278893),(1340,73148203427459772142018699),(1341,123159128227894),(1342,986391685037965471),(1343,13356005721448725102666),(1345,596759038582087010818897346733),(1346,134702725243050),(1347,1288061931101593622),(1348,7637771797866612899974),(1349,3579082731499056414746),(1350,1099011914909311159),(1351,968391031765778567),(1352,1058469622188753101),(1353,10552672637127211860092),(1354,8892402629997462372525),(1355,1950106469487820825),(1357,8966176068551893532811),(1358,1067478468093370536),(1359,8191327264457945694343),(1360,131956429209654),(1361,1080987070501699663),(1362,1058466323519676623),(1364,86446387447727041670275094),(1365,15772401871),(1366,8191286701271417012363),(1367,16980476085),(1368,563009333223759931),(1369,581900735537845483117227868354),(1370,8633923006042299809964),(1371,194065882890262),(1372,563003285641371677),(1373,76473487400253688167121097),(1374,5132066196407620016681475903127746),(1375,999917878962176135),(1376,1071978770998050951),(1377,139104932995265),(1378,4612122917624928018491),(1379,73450877460088965743984778),(1380,67103352950441144154128578),(1381,75264635363107906382389448),(1382,1121520017173348567),(1384,71939757254709658328088714),(1385,131953609793590),(1386,20268277807),(1387,1067476821644869837),(1388,226505905635416),(1389,7784962898852928225354),(1391,1139547611231781084),(1392,8781713157805322133643),(1393,8043645193034236928064),(1394,1711502556964552764),(1396,8670969634721743126733),(1397,12765561280205473407007),(1398,9298276039463033012434),(1401,16175161566),(1402,113261912399926),(1403,76169411027718040785748122),(1404,190773656559675),(1405,74961702850856956573515928),(1406,869297544366383261),(1407,76473561160204537420161218),(1408,851278747542053002),(1409,123709823844559),(1410,8265123232005697019962),(1411,1076448282543308939),(1412,27917541402),(1413,136904298954967),(1414,116010759078035),(1415,8633918497494601515146),(1417,1053958323832209555),(1418,76473524289237686672859340),(1419,1071978770997559371),(1420,5111761502069282085085689812615227),(1421,1022417731398590602),(1423,157788307726395),(1424,9003105606939157643476),(1425,228706807717947),(1426,1053937981860438159),(1428,562985691508891674),(1429,21542199322),(1430,35738154688538),(1431,869295345074798638),(1432,1032515441575152628765896966170),(1433,626471110313262249685237842059),(1435,76472970648196653763477643),(1436,1121520016971981005),(1437,1878069771875614780),(1440,123157516771382),(1442,1058448728716075162),(1444,12765709898993713274909),(1445,1085498367852159149),(1446,563013731270271005),(1447,563013731203162141),(1448,1139544860908806301),(1450,999917878962077719),(1451,71938244396500788295458962),(1452,157234122448925),(1453,5132051341127332960464877859037358),(1454,15772426447),(1455,7637740263871517638790),(1456,8929206032956583764142),(1457,1139543212648267957),(1458,9335169527061367455961),(1459,999917328870269063),(1460,8781713157805590683853),(1461,7933045808232840503438),(1462,9335079443521531822237),(1463,14020088509751939129436),(1464,73148203422957272563351750),(1466,1139544311555875029),(1467,8191327264457341984921),(1468,1139544311555596466),(1469,8707921671313585160331),(1470,119861130215514),(1471,4612208489316651565116),(1472,8966104026352293486731),(1473,8670969634721742938251),(1474,5132029044302060292531397067882630),(1475,1139516821147566234),(1476,3579082729848245280797),(1477,1135043461982617789),(1478,1585335794821431325),(1479,183632065585222),(1480,73146911988722182323912850),(1481,8929066404872709161106),(1483,131956429471830),(1486,1058449279075721355),(1487,6369280803736230665563365718851643),(1488,128657693171867),(1489,76171182131326297667141807),(1490,1139539910891774106),(1492,123709823836320),(1493,123709555400864),(1494,4908922547125553426963671872061578),(1495,1013431976714756297),(1496,3394610782210705539094),(1497,8412710713539151020189),(1499,42041744306580179925009874519949164738),(1500,1139544862318362829),(1501,8929061901822569136274),(1502,123159664451680),(1503,74962440810697946293829812),(1504,9187505488733838868674),(1505,9298280542513911234761),(1506,9335124487215729164461),(1507,1139539913106481325),(1508,1139547609687875765),(1509,8929070911221921120426),(1510,132507124957353),(1512,842273746773524627),(1513,8966176071850697089197),(1514,1139539913106366621),(1515,123709958062173),(1516,1121520016703463627),(1517,999912928475046027),(1518,73148314103421714820661446),(1521,8966176069101918019757),(1522,1094498968963309715),(1525,1288059732078313497),(1526,1067475172176052429),(1527,626472924476817990714052501698),(1528,138554573168781),(1529,131955221282874),(1530,1094478076094898330),(1532,1121529911972421813),(1533,1139544862318100653),(1534,8966176086144348250251),(1535,8781708647057862156427),(1536,8966117537701804040339),(1537,1121529913046376658),(1538,1121529913046393045),(1539,8966117539350199099539),(1540,5111783787106347402130975541002434),(1541,11843629436221727883295),(1542,8966117537701803843731),(1543,1089990971155439762),(1544,15973703887),(1545,626472622208523650349258932396),(1546,8966090515553747280019),(1548,932341339932188702),(1549,14020088505352482938909),(1550,27808651491857247890653210),(1551,1058448728715903115),(1552,4464548965583463874585),(1553,4362461226),(1554,123615100291544634567647238),(1555,73446855664506345747865631),(1556,122407096840658888262115334),(1557,8412728729037172129949),(1558,68917073752784910211891357),(1559,175926223003701),(1560,851283146058317978),(1561,102816485294234),(1562,226503757881373),(1563,819754099772031030),(1564,1139531114798727325),(1565,3579078226249758760989),(1566,133605831155925),(1567,8892402596458196713614),(1568,1071977121730609294),(1569,981904030141407378),(1571,15973671119),(1572,1094478076094881962),(1573,6899902026121131114550),(1574,71032730835103358228185226),(1575,1094478076094660755),(1576,139102986313901),(1577,601707171482019217629267410998),(1578,1121529913046163637),(1580,103366643761299),(1581,29058523178),(1582,66498447071048940483936394),(1583,94905289007702009469853725),(1584,589326561720601409641400811574),(1585,157236269932573),(1586,999912930018713742),(1587,131956429013022),(1588,309519165923766777377276010522),(1589,626466576841461225469494444186),(1590,67103352950434546278785162),(1591,8781492450084345192587),(1592,563003285842886721),(1593,238055474978858),(1594,292766965087682586),(1595,9298023808193931870364),(1596,9298023808193931911324),(1597,73148203422956718444896391),(1598,873796744135131270),(1600,71939720181062681064857742),(1601,1008925626428825756),(1603,8191322758109472145542),(1604,128106930692230),(1606,1094498968963571890),(1607,1094498968963571893),(1608,73450582456316567458594962),(1609,8929066404873044705419),(1610,71938244391981243870298246),(1611,968374537145409671),(1613,1135039063399309484),(1614,968376734960574611),(1615,968361341193633816),(1616,73146875099734884410867846),(1617,1058467972115447947),(1618,1049460773398061206),(1619,16175194339),(1620,16175096030),(1621,75264635255000071962632344),(1622,16644964449),(1623,71032730830600308289519770),(1624,1135039063399170237),(1625,73146875099734884410867855),(1626,1053944579064422543),(1627,1080987065670254726),(1628,75264044968212307621019794),(1629,8302012232500166361208),(1630,963870386017198219),(1631,1089992620221554834),(1632,134156727959730),(1633,1008906378531954727),(1634,76171219020329538498928782),(1635,1139531665762648237),(1636,119311374540934),(1637,1121528814340243657),(1638,1121528814205788361),(1639,1080987069697228864),(1640,131956428636239),(1641,1080987068756779072),(1642,13825917006),(1644,16107618416),(1645,15033172023),(1646,15033876576),(1647,131956429209679),(1648,131956429406390),(1650,8264961062281769508903),(1651,35737819144217),(1652,1491031),(1653,8264843975289668640829),(1654,1058469622188712090),(1655,8633913996085943459883),(1656,1876150),(1657,8191196629828961018006),(1659,16107880560),(1661,1080987068085690422),(1662,1080987069697146934),(1665,7600896314770914394139),(1666,16107962470),(1668,1008919576832778270),(1669,1080987069696950302),(1670,131955757424719),(1671,123158188138560),(1672,131956429291584),(1673,837768498281513018),(1674,12215107614),(1675,986391134678106271),(1677,8965959893569615552647),(1678,981871590655615111),(1679,55012618834602977764950150),(1681,71939498793112749145948328),(1682,131956764057679),(1683,113262180704314),(1684,846779545692659851),(1686,71938244450550581296488621),(1687,8781708649255677567146),(1688,810742502202261534),(1689,65592158678835423612248220),(1690,864790096045736000),(1692,824256600088977543),(1693,65289927305010855410032787),(1694,1135043461848514738),(1695,1085464278964977830),(1696,123158187860032),(1697,132506721845423),(1699,1085498363892572331),(1700,626455997449105366223542386838),(1701,123159128309824),(1702,8191331737267623608462),(1703,7084391984856363483200),(1704,102816283992218),(1705,12550840490),(1706,130853629149353),(1707,76473487157030168680571050),(1708,995415378779332754),(1709,5132051337498636936644635561001099),(1710,107214665932886),(1711,123159128260666),(1712,71937949244090909535092874),(1713,16108003425),(1714,138552290541665),(1715,133054732320865),(1716,5132014196578408429393584810639514),(1717,139104395583661),(1718,123157785206842),(1719,8781492448434943377550),(1721,76472675504789026187223188),(1722,96218677321870),(1723,1013397337601654926),(1724,64986662710822636237316249),(1725,1099011912359174291),(1726,927827292729384988),(1728,1080983771161567322),(1729,1094495120471548039),(1730,76472970675220451356410024),(1731,1094502817254269082),(1732,132506722099376),(1733,75264598406566064974086294),(1734,1080962878159519841),(1735,7932942225441410891910),(1736,6715407572583371096198),(1737,8191322738864864575623),(1738,968370137823658119),(1740,15034073190),(1744,67103315912809767085621382),(1745,1080994218401956011),(1748,16107962574),(1749,16040853679),(1750,71032730812578761746538634),(1751,71637267540893617756922050),(1752,8929237563652003487890),(1753,986391685037899935),(1754,549707643542602090121847193734),(1755,119860592648282),(1756,40213650109700279446599257560984936582),(1757,74962256262181965846552665),(1759,136355548954721),(1760,134156727894211),(1761,1139547611231781052),(1762,123155503783960),(1763,113259899133976),(1764,9335151511563211866284),(1765,113259899002904),(1766,123159127982104),(1767,1139513522210095274),(1768,7195099482442733838508),(1769,8781708649256550097071),(1770,626471413319574997075018350763),(1773,13826023521),(1774,1135028616763613340),(1775,76170628670473784838586524),(1776,73450582451812418142527634),(1777,995413179554291858),(1778,549710667370013839713662861458),(1779,1067475718978773158),(1780,117658348625950),(1781,103908211286054),(1782,1071985366658310313),(1783,1121528814205739184),(1784,7490215850328657715346),(1785,9150670557825929183400),(1787,8043618117555973234715),(1788,1121528814339752105),(1789,10604142622),(1790,16241639454),(1791,100066162171934),(1792,1139544862318485692),(1794,133055269552158),(1796,12765628834750780792858),(1797,14362591262),(1798,8191345281055680061597),(1799,4908892835355574082264904849014984),(1800,1139544860908757149),(1801,9298276039463032750258),(1802,481920898283561007),(1803,67103463630890739849977990),(1804,9298140884736309698590),(1805,131951999180830),(1806,2842927),(1807,16644243480),(1808,8043694749126906568850),(1809,73146875099735434166681735),(1810,123708548309145),(1811,134704335896755),(1812,9298212923638247186507),(1813,7896134288640320413774),(1814,67102135172563114608607318),(1815,70428120319816607574114498),(1816,133606367969458),(1817,1071953480082833547),(1818,15772401839),(1819,106394622792125097779667036),(1822,4827745858525349602308329156198534),(1823,837756402579759239),(1824,1121522216330772632),(1825,58639839069350577686372486),(1826,12482961466),(1827,129207314800782),(1829,71939831077705953421156518),(1830,589328374592826512667405811880),(1832,309520072839559989372977274906),(1833,581899224122280501407271682186),(1834,1071985919300157646),(1835,132507124932784),(1836,599230082440861468287386665094),(1837,132506990280879),(1838,8781650092013953073291),(1839,13825351782),(1840,9335052420824926757018),(1841,123152886448207),(1842,123159127662694),(1843,15033311334),(1844,15973703839),(1845,1080977172749623354),(1846,8191178615430451511449),(1847,71939794188743396533059756),(1848,1085496716705767594),(1849,76171182144862937689718954),(1850,71939498851661743459262606),(1851,932341341542989959),(1852,1116991675178483832),(1853,7932924206644854997131),(1854,8781708647058667856007),(1855,1139543212849234093),(1856,16107118689),(1857,8043492070650799120522),(1858,6715326496793754263686),(1859,37783211917454912755327005),(1860,1013430877135913114),(1861,589328374592853540312551121064),(1862,103366643605651),(1864,123159128031262),(1865,136353804828750),(1866,9298276039463032807607),(1867,16644685902),(1868,16174997711),(1869,599234314308468964192217809034),(1870,15973703895),(1871,1085498365570318505),(1872,9335169527061702738093),(1873,1139541010403442861),(1874,1139540463198101692),(1875,68917073748281861346967709),(1876,56826413428426639160983694),(1877,133054732320881),(1878,133057014775922),(1879,124806650757288),(1880,8412557571359201657000),(1882,8412526040113757872262),(1883,9150566931049000927325),(1884,75264044999740254395662530),(1885,76473229064756467697295516),(1887,986403781008244890),(1888,1099011914909573335),(1889,9003105611335123452051),(1890,1012654900665982928595003260938),(1891,8191345281055143190685),(1892,8670969634171383144587),(1893,68915671624569631903293594),(1894,1090000867967975594),(1895,1094478076094898346),(1896,133605830860978),(1897,9335169527061367193780),(1899,9334903784442218922014),(1900,8154424767462272884882),(1901,66800641758581733673123996),(1903,8781501455634198216843),(1904,1058470170803429546),(1905,7932924197298468274200),(1907,76171182144862937689759914),(1908,5829869268256850755614),(1909,117658348314654),(1910,136904432869548),(1911,1094495120404078731),(1913,810742502202212376),(1914,8892402621749917139120),(1915,532372252084256985996904103966),(1916,1026919682631098536),(1917,932345738918355079),(1919,122609975640142),(1920,927840490828922958),(1921,80273610948723),(1922,1491059),(1924,133605830647955),(1925,16242131034),(1926,981870484633411611),(1927,1288149350664855583),(1928,12483190842),(1929,16175186149),(1931,9335156015712460841136),(1933,16913186940),(1934,32342160285471893740576790),(1935,1139516821147631786),(1936,80273610948663),(1937,1585335794821455960),(1939,1982646),(1940,963870386016215063),(1942,1008905284121591904),(1943,711654509138894875),(1945,41875611087041695966602178139214209178),(1946,98967590600806),(1947,7084369466302363197462),(1948,463901001343295513),(1949,481935191867514911),(1950,8966144560948835467414),(1951,1094502817254269129),(1952,72544367774498360416125070),(1953,1139534415682797725),(1955,166037731794982),(1956,8191075032088930541703),(1957,7158160953350030549130),(1958,10588994098295986184221),(1959,71938023085115898131243178),(1960,138555110088899),(1961,15705227370),(1962,1121509568456892494),(1963,1099011913835569335),(1965,1076485117055426698),(1966,136354341003361),(1967,136354073329754),(1968,157240296464410),(1969,14362787926),(1970,94012606742575),(1971,9298163401634934923350),(1973,698126666081722410),(1974,1094498966547316883),(1977,16242032718),(1978,136352327458880),(1979,16644964464),(1980,1085498367852011693),(1981,8892402629446632841386),(1982,16644571200),(1983,68915671624575129729958038),(1984,684603224963620951),(1985,562999985562935327),(1986,74962293200714910062469318),(1987,932341340804661275),(1988,8966135553199758000274),(1989,123159665295446),(1990,9298140883638609731611),(1991,29058392090),(1992,117660697673909),(1993,66497856833793073716871316),(1995,9335146996967126040758),(1997,292766413452714010),(1998,35738087579677),(2000,76473745663678469447049394),(2002,130304678666394),(2003,12765583798204147130397),(2004,710651031360953757292124667930),(2005,1085468127255675049),(2006,1121528814339956912),(2007,7084401006900703223964),(2008,1139547611231649980),(2009,9335174027911947329752),(2010,136353804419100),(2011,131955220676705),(2012,75264044999740253321838752),(2013,75264044999740252650471581),(2014,927837190884548746),(2015,226513958740060),(2016,76473561128674390548431036),(2017,950361788171845811),(2018,601706869250690431258845610178),(2019,1117010367413059752),(2021,103908211154966),(2022,1032515439619671655611617468447),(2023,50032141393949),(2024,16644292638),(2025,563008781655957551),(2026,1135029716341719137),(2028,1121513967241756758),(2029,1982551),(2031,14020088509750865256508),(2033,25841342078998),(2035,1004404977257005114),(2036,981870487519322139),(2037,1022435325195247754),(2039,190771374579741),(2040,13825261665),(2041,995398333932773533),(2042,76473745663672971553325268),(2045,73147797450454318183530630),(2047,564566551271195428713596698780),(2048,8080601748622762098766),(2049,8412557571358731739286),(2050,139104060137653),(2051,15369650290),(2052,6715317454404288167967),(2053,76473561169208987493032109),(2055,136355549724784),(2057,1139543211641364653),(2059,1139536614840287388),(2060,131955221332032),(2061,16644522042),(2062,13825917025),(2063,8043492070650799079567),(2064,8855419025868774957083),(2065,9335079425928473149594),(2067,136353267761249),(2068,14362574876),(2069,3948017612972643049501),(2070,3948040130970779901981),(2072,132506990665904),(2074,16644833376),(2075,136354475212879),(2076,7158178974346951868550),(2077,9335147005211651268781),(2078,136355683876942),(2079,1080962878159519856),(2080,136355549462640),(2081,16912449623),(2082,133055269535772),(2083,8043708243427744768027),(2084,981886983952621703),(2085,3375169),(2087,940910601039015841510602686524),(2088,12885614656),(2089,117660630597696),(2091,15033327712),(2093,9335115473419337556156),(2094,1008928926507188254),(2095,1008928926507466816),(2096,8043744286519219970071),(2097,1982678),(2098,856725236946700783730016108570),(2099,4612122917624860860447),(2100,9298276039463033053394),(2102,9335174031210683146397),(2103,76170591209462256254803999),(2104,122602056794142),(2105,9298212975316300472413),(2106,1135043461848580274),(2107,914274159763382298),(2108,13087326310),(2109,601709891897159250223108923542),(2110,8855491110951476633678),(2112,1753270),(2113,8228058599376661692494),(2114,1139543212849340589),(2115,1099011914909302966),(2116,91813583487023),(2117,14362796185),(2118,117660295028915),(2119,9003105606937009897652),(2121,3948017612972643049498),(2122,104576031436796394391986205),(2123,117660630065216),(2125,1026919682966642856),(2126,623996741465626866982448988210),(2128,68915893003518413156712602),(2129,1982585),(2130,601707776203323071159241900200),(2131,15704416362),(2133,73450656243292862095245459),(2134,28723126332),(2135,9335151511563211907253),(2136,265738219356938269),(2137,73450656238788712510881960),(2138,1058467972115718283),(2139,557138910998504083376164716682),(2143,4624941567414025805824533147648086),(2144,122609975738458),(2146,138554572914812),(2148,963869287847886903),(2149,117660697673881),(2150,75264044999738604926918859),(2151,9335147007963584495797),(2152,7895909108658951888924),(2153,14966972446),(2154,16644825295),(2155,1032515439619671655611281924127),(2156,14631485530),(2157,10200997912),(2158,12215058456),(2159,14362869824),(2160,13825368161),(2161,1004415972641783886),(2162,8080624277618901082254),(2163,1116976276310319127),(2164,9298212957725321977899),(2165,2031858),(2166,1004415973111578710),(2167,73147797509002763210965142),(2168,10552240255272455757852),(2169,9298086840441269624910),(2170,16241926327),(2171,16107069552),(2172,16242311280),(2173,9298122867041077305433),(2174,16242262122),(2175,16912449651),(2176,16913465468),(2179,7342811698354348181614135569932316),(2181,15237573604870793191453),(2182,8929206034605582499975),(2183,932356186828955787),(2184,8191340770855560069259),(2185,842270998598467723),(2186,616567590663125065427240788168),(2187,1094498968694833299),(2188,1094498968694874259),(2190,15235530959),(2191,136904567431383),(2192,122060287959235),(2193,549711876443429938126468145286),(2194,614076899472173896322188918918),(2197,626466576952150699860255367362),(2198,68917073721254765286408352),(2199,131955221250102),(2200,932333094467477639),(2201,114852565058373786924490781),(2204,819735405792379001),(2206,1094498969097773234),(2207,8855279415932480438384),(2208,75264487721597473333616840),(2209,62568811067091976142807174),(2210,133603750527158),(2211,954879131560116373),(2213,968387730076852359),(2214,65289816399338940839149714),(2215,626470506440742849764356899020),(2216,11207712815),(2218,9297861610429571547162),(2219,41875550224940676663520618621694238746),(2220,856730678146176996341057290266),(2221,12483739706),(2222,999917878961627271),(2223,3205006987011381251101328037863471),(2225,9298140883634650308639),(2226,12765561280206010277919),(2227,3394610782212584628246),(2230,12886392896),(2232,14631223386),(2234,15704965226),(2235,1080987070502649946),(2237,23287308348),(2238,1135039055814991951),(2239,11843291631065303212058),(2241,37782326473734976247775261),(2242,309517351981630540618521722909),(2247,7932973748439779303562),(2248,132503030833198),(2251,16644915306),(2252,16175194158),(2255,309517351981630540618521763869)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x253c1e4809f190d 0x47c1f5849f000e 0x2fd4272810c813f 0x1a8488c8a8d0d4a) (w 0x47c342809f097e 0x287404b829e813f 0x139464b833b03b6 0xba432d8ecf1266)) (q (w 0x21a404f84a1093a 0x47c0328685048e 0x6660168199013f 0xb40cc84b11abd) (w 0x1eb4180870a8333 0x21ac09c8fd0853f 0x22c7be83070c86 0x22d435582c30716))) (q (q (w 0x241c1998ecf1802 0x24f471a84e90a5a 0x66404f806503be 0x353422141df823e) (w 0x12a450686ab003a 0x3f2c272438b8172 0x32b427f87b30e22 0x110c355808b0176)) (q (w 0x28321c5c38b129e 0x2b413e82870012 0x129419b84c50716 0x40ec43481df11f2) (w 0x66404f806515e6 0x28bc63341df823e 0x35407781b909ba 0xba471a8bf51d9e)))) (q (q (q (w 0x66457981df093a 0x77e032811f013e 0x3fac25481a11419 0x14cc80281d5217e) (w 0x12941c48383098a 0x21a41f79017092e 0x17e4032811f2076 0xa921c5c4bf0962)) (q (w 0x12a483d81a10946 0x21bc32d8ecf0176 0x17e41c584a105d2 0x19404f819903be) (w 0x12c46b6409f823e 0x27c3c980450333 0x47a0efc02d023e 0x44621f5c09f008a))) (q (q (w 0x91c20984978d42 0x104c7f9813c8827 0x19404f83eb097e 0x4f608f81df048e) (w 0x7442fd8af316b5 0x35221f5c2471e3e 0xe2c32d827b0176 0x4f45e981d107d6)) (q (w 0x77c12382df1e3e 0x27e08f8065013e 0xecc161917b0891 0x1a8433f858d0c46) (w 0x1e342cf846b11f2 0x1e4c3cb879f06b6 0xb4032809f0106 0x1a84139895e8107))))) (q (q (q (q (w 0x2db45e085d9194a 0x167c08f80830942 0xb43cd8065013e 0x20e01687930332) (w 0x22c05c89810e05 0x14f448385d9194a 0x4f63c6879b0b3e 0xe0c2ae8f650a65)) (q (w 0x77c46188ea83bf 0x188c25282c30bda 0x4f43cc88f90cfe 0xb43c6859f08d6) (w 0x47c0418e3509ba 0x344a09ec065013e 0x41b45b68a5b04fe 0x4f20efc79b0b3e))) (q (q (w 0x1e4c04181df0332 0x19404f811f005a 0x1a8481d8eec8107 0xa14041413d81ba) (w 0x19408f809f027a 0x54535913880cb 0xc94191800b0022 0xa342c6859f0fce)) (q (w 0x19419283230f22 0x19fc707402d805a 0x2182032c02d1592 0x1e22041c5bb0b82) (w 0x20e04187870b6a 0x9e464b80b302ed 0x47e6a98f7e813f 0x189209ec5f91aaa)))) (q (q (q (w 0x20c20ccc5f91dbe 0x10e484a846b1616 0x21344c588230ffa 0x77e4118fef21d6) (w 0x2f0c146ca2500c9 0x204425884271616 0x37021c5c7e31082 0x153419d83eb864a)) (q (w 0x104e48b8adf0b3e 0x25679480950e01 0x157c1a58f132199 0x9a24fc4af084e) (w 0x11d48c144a380c2 0x13161ad81bd094b 0x139e59085a32149 0x17642d181b32165))) (q (q (w 0x3eb4665850303e6 0x151454a44fd8c6e 0xf7c513859089ff 0x8cc2bc453d8b42) (w 0x6cc2ac85788467 0xd341aa4553830e 0x13f21a6c0b9016a 0x13a465389070866)) (q (w 0x125424c84871642 0x241a27ec59f07d6 0x109c31b85d90a06 0x13f62cf83eb09fa) (w 0x161637882d10f39 0x1c3c38c915f0e05 0x40ac36f46258e16 0x18f63cb87930f3e)))))) (q (q (q (q (q (w 0x133a342c91113d1 0x740d346ab944a 0xa541478d22834f 0x34fc0d8821890a7) (w 0x1942af87488363 0x12c489084cf0956 0x21a600d8c7a90c3 0x20c2437c26b1e4d)) (q (w 0x106432a48838756 0x230e132829a8cab 0x77c38e834d0c65 0x208c3fe885506b6) (w 0x1bdc6668abb0a06 0x11ac24e8907090e 0x14842a788411616 0xa243f184b104fe))) (q (q (w 0x21bc3c39063084e 0xf7c5058b6083bf 0x215605c840912ae 0x58a39ac3b30e69) (w 0x1cd420480ad050a 0x1bdc41188550e3a 0x2c2c2698c2d144a 0x77c4318bc30716)) (q (w 0x418c2e184b1084e 0x1e1c3f18841109a 0xa2c0b141df90de 0x21bc3c382850717) (w 0x21044838a228def 0x122406b47358fc6 0x1f8c4208b0b185a 0x134c37b84270966)))) (q (q (q (w 0x21b206bc4b3084e 0x35c83146f785ae 0x35c0ef8eac81af 0x21362138baa81af) (w 0x2c2c39a859d1d55 0x216c83184270172 0x35c437878703be 0x3bd426940d7a1d6)) (q (w 0x1cd6059898883bf 0xeee1ea83f10775 0xfc606b83b11061 0x2ec54f485590b6) (w 0x35c44148d9897a 0x11425e87fd8ffa 0x18ec43787870f7e 0x21bc3c387bf050a))) (q (q (w 0x23e60288d669107 0x244669d84bd0811 0x418c05d80b30cd9 0x14846b588549247) (w 0x21bc3c3828904fe 0x1e1c4918278929f 0x3294286492390de 0x216c2b38c3e8a1b)) (q (w 0x20c44aec3b11ace 0x9fc29081c501ae 0x23e443787870512 0x359a47cc0d71062) (w 0x262606b883100ae 0x8840dd84210e69 0x204425e83b110b6 0x17409c85670126))))) (q (q (q (q (w 0x9fc29087e30e3a 0x1e1c14586cf0512 0x21ac06b883110de 0x29c2367c66d0c86) (w 0x1646b34735896e 0x35c41889890d9e 0x1b3e441830911f2 0x14840e18e771acd)) (q (w 0x35c418828904fe 0x204643787870346 0x68c13f82511245 0x204443787870cda) (w 0x1482128c8f90cda 0x20c4144827f12ba 0x1b3c437878701ae 0x19b62b08c3e81af))) (q (q (w 0x175c1f88a8310b5 0x208c25b89470842 0x418c468871d01d2 0x8dc06a89230422) (w 0x190c31c82a9055a 0x70c3d182cb11a6 0x94406b81b903ce 0x253c43188f90d9e)) (q (w 0xa2413f85210fc6 0x35e441886f0f0e 0x43aa128c0fb1d95 0x3405f40d781ae) (w 0xac30142a9800a 0x81410180670032 0x21ac4448139026e 0x157c62390628033)))) (q (q (q (w 0x2c34643402b8ffa 0xac42a4067800e 0xfc6026866c8057 0x51a301c101183d) (w 0xd3c52c415582aa 0x19840f7905a8cdb 0x3b32367c5f90a92 0x54c67947a39db6)) (q (w 0x204608284668ffb 0x28d2411c4710891 0x1d4160485592ee 0x2594227485b848a) (w 0x6641388c6e90c7 0x1e41bb41998bf2 0x278c0074883820e 0x119a47cc1cf1ade))) (q (q (w 0x2ccc7c482fd0246 0x248e5fa82470d42 0x2e82001c0030f65 0x253e1d1839d0ac6) (w 0x31dc63c81871a3d 0x25de2828bcc92bb 0x9842f949898bf2 0x263e536844e9317)) (q (w 0x133a4e3c38306e9 0x20b24e6c55f051a 0x14472e48a99152 0x2f2a0ecc1d903ba) (w 0x6cc6c449d19aa6 0xb9c15e49e38a0a 0x21c4028804093e3 0x1a82020c36d1142))))))) (q (q (q (q (q (q (w 0x78c1564a0b8ac6 0x44843e541e583ca 0x286e71785d89433 0x226e3ee855d1135) (w 0x1ba2511cfb30af1 0x25ac1c94a29a1e2 0x263c45f496b8272 0x2f5c849498f81d2)) (q (w 0x290e2de8f349473 0x153c4f185ab0a42 0x157c4b385710bb2 0x257c2de852093c7) (w 0x293e75789791e6a 0x14142af8f130a9e 0x3c4c5274a6d93c6 0x293e2af89e30a0a))) (q (q (w 0x293c84285d30be1 0x293e2af89e314da 0x3c9a34ec69d22b5 0x188a536ca4f04fe) (w 0x3ec429e8b6d120e 0x98413f8fc114da 0x141452785ab0522 0x157c78989e30a06)) (q (w 0x1f2c2e187d88a7b 0x157c29e89a3097a 0x17bc281892a8a7b 0x411c08d49e38bb2) (w 0x46e3c986e7088a 0x46c4f18eff00c9 0x184433984c71c56 0x1fc418286450c92)))) (q (q (q (w 0xb0c173846b120e 0xa2c1cf8bfb0bde 0x1fd43e385d90a06 0xa2413f8f010a9e) (w 0x15841108d2c80cb 0x1942cf8f728237 0x14f466a853d0f5a 0x2e9401e89c680cb)) (q (w 0xe7e2fc8661178e 0xae2308c0f31f11 0x39d410d466185d2 0x170c3fb49e38bf2) (w 0x12c4536c7ed149f 0x21dc5344a718966 0xb9c6634a818596 0x2a5618387c29507))) (q (q (w 0x7fa1fbc3f70269 0x12c483141ff8c56 0x1f2c2df87e28c57 0x17e40e38d2e8fc7) (w 0x2a7e1b58ebe9533 0x2a9e4728c2b09a1 0x18f2567c08b0601 0x104455c4add960a)) (q (w 0x230e46185d895cf 0x69e10c81a7042d 0x79c0f98dc313a1 0x6342d58dc893a3) (w 0x2bbe5578ed28b57 0x1642553c15d154d 0x62412080691bc6 0x3c2476c4af19af6))))) (q (q (q (q (w 0xf32582c2bb0b2a 0x2c461ef845900fa 0x157465382691569 0xe6a134c241031a) (w 0xccc5b24b1d8706 0xc4c0d9909a964f 0x2cd617c85f49667 0xe841d1834f0d35)) (q (w 0x118c6f88464967b 0x2c2c213828c967f 0x3b3c87c4b438962 0x3be42d58f76968f) (w 0x20fc5a381d10386 0xb9c81f483f833e 0x20fe0cf883f05c6 0x2d4e0cf8261207d))) (q (q (w 0x1c6c5adcb2b1361 0x217c0d180d5227e 0x1bd416d87bd107e 0x43e25b0cb5305ca) (w 0x2d4c0f48b61148a 0x2d4c5fa90f896a7 0x3cc07b867496c3 0x2d4c0e18b4696cb)) (q (w 0x2d1e01d8b4696e7 0x35ec42e85991699 0x9ec132827f0f7a 0x208423a86f510be) (w 0x40fc5a38675020e 0x20fc42f819f16e6 0x2d845b286f516a6 0x7bc81f45998346)))) (q (q (q (w 0x20fe13082171aaa 0x16662cc84a921f1 0x444a595cb2b0611 0x2bc05a8675227e) (w 0x8d47194b478b32 0x9fc144903e96a7 0x3541804b619eee 0xae4160871b0586)) (q (w 0x1664139808b168e 0xa143de8b610386 0xb9c4b790f8968f 0x70c15c8b47107e) (w 0x166413a827316c2 0x1e1e2e387868b33 0x1b543758aeb0dbd 0x208407487a0907f))) (q (q (w 0x2bae1e28f2692df 0x2d1e30181d51721 0x15660fb85ed0ab1 0x3932223cf4d088d) (w 0xb6c7a74b618bf2 0x2d962fc821f0386 0xc6418e85170fb5 0x2dce2de802a8a2f)) (q (w 0x3b825c8c3b3089d 0xdda0e9c36f03a6 0x2c4e00681071626 0x159410c81ad1145) (w 0x2a429241ad83a2 0x228e03d901e8a4b 0x34a25cac2591665 0x21b43dc4b9983aa)))))) (q (q (q (q (q (w 0x15946e94b9b96e6 0x2e9e1d4873c9743 0x3f7a5d5cb7320f1 0x2a0a30bc3070c2e) (w 0x10d405f4a838932 0x1bdc37844359782 0x270237bc7b910a2 0x23fc2b649c18976)) (q (w 0x203c4174bb5905e 0x1ee44368716901f 0x2f3e1f083d09797 0x207438b902d0de1) (w 0x1e8a5e9cb7321fa 0x7240fd47a383aa 0x40841d4898297bf 0x25c25b80be97c3))) (q (q (w 0x2dcc5e9882a97cf 0x2fa670c871097a7 0x1fc43d686170fdd 0x33ac3d94bf79002) (w 0x42407b8994982f 0x25c25e80be983f 0x7544e2845c987f 0x318c401445d8bf2)) (q (w 0x4232622ce05208a 0x17e47894c57897a 0x1c5c849881c98f7 0x307c5b98f7321fa) (w 0x307e315810901aa 0x24742fc85751f4a 0xaf263fc1c909be 0x247463f81ef183e)))) (q (q (q (w 0x31ec4bc81c909be 0x91c11e828918ae 0xa141388b52923b 0x73c0cc813d0316) (w 0x20e209ec5f904e6 0x91c144897916e6 0x12c40014199847a 0x12dc5e94b538f5e)) (q (w 0x1cc48318f730962 0xc247ed8b5297a7 0x4247d28b7a983f 0x15f447d4b7b8392) (w 0x200428f90e317ee 0x2f8409b451f94e2 0x12c4622457d9a16 0x3f6c5a9851f0afa))) (q (q (w 0x21ac47b8b7b0056 0x13745e98c1f0c86 0x4f40cc8731050a 0x4f61238c57123a) (w 0x91c09e84bf20c5 0x147e1458e40827b 0x395a2bec24721e9 0x358c398c5f9044e)) (q (w 0x63c414822f165e 0x3be418682b891f7 0xa0413d8b6516c2 0x3cb41178b2e923b) (w 0x1a22597c28104f6 0x384c26b85191f1e 0x35447f85b51062 0x59c41687110372))))) (q (q (q (q (w 0x9ec8508b33027e 0xb6c15c81cb0502 0x15f447d891d165e 0x3fcc0b24167850a) (w 0x4fc14181ed0bea 0xa0413d90a11666 0x247459782db0572 0x59a09fc57d11f6)) (q (w 0x7b42fc813f0aea 0x2cbc16d82b903ce 0x4fe2be88fb123a 0xa1409f822f1065) (w 0x15f447d891d09ba 0x17c42d390a2827f 0x3a74623802c82cb 0x16b445d81678bf2))) (q (q (w 0x5962f885f502ca 0x25fc2c684511641 0x17e41868d2288a3 0xc343988d24861b) (w 0x12e43fa82f105da 0xbb4140830d202e 0x5960b282f105e6 0x17e469182271b19)) (q (w 0xc3602889ca85db 0xbb226bc00b1755 0x594276828104f6 0x8642a7830c85db) (w 0xc362fc821f03da 0x50c18690d500b9 0x17e410f81ed0432 0xbb46f381a3124e)))) (q (q (q (w 0x153c6df416582ca 0x27cc41242ed82ca 0xc3626084b90e3e 0x131c33b862110ce) (w 0x1b4409f87a510ba 0x17dc0b2881308d6 0x6342f885ad02ce 0xa0c17882ed0bea)) (q (w 0xbb610f82ed2062 0x594140827b1cf1 0x249473c416585da 0xc32176c27b0502) (w 0x12f440985f714c6 0x56c36883ab0ffe 0x1e943ac847105da 0xbb60b28865027e))) (q (q (w 0x1bc1eb85810a01 0xb442388c3b16fe 0x160c1d383ba861b 0x1b42037c84300de) (w 0x185408c8283018e 0x37c7d391670cd6 0x12f403787fe818f 0x427406382830bee)) (q (w 0x219416884710e3e 0x1be09f87a50df2 0x1bc25f82830bed 0x2e34186863080df) (w 0x2194168826b00de 0x4fc3d286f901be 0x1be0b2875905da 0xeac33b8a972105)))))))) (q (q (q (q (q (q (q (w 0x34c420d80e9098e 0x12fc7e340c79de6 0x1d2c2388283018e 0x1bc13d82811a26) (w 0x31e09f84dd02ca 0x41d208cc3ab1fcd 0x278c10c8271038e 0x87c0c7818d0bf2)) (q (w 0x1bc2dc811884f7 0x272a08cc13f09ba 0x87c18981f71cb6 0x9ec31d42818982) (w 0x59425f82810286 0x14e42ee88508287 0x19bc26385cf0aea 0x22fc30c886b125a))) (q (q (w 0x16dc10f85f91fa2 0x59403781431d02 0x187c25e891884f7 0x2a4c0ad886b0cde) (w 0x4fc13d8471132a 0x4fe222814302ca 0x1c5c4288fa9117d 0x16d42db827101ae)) (q (w 0x3cbc16181e9042e 0x4fc492831313ce 0x31c10f81190286 0x1bc0b285f9088a) (w 0x430445d40c789ba 0x12f47af40d78b6e 0x4662dc90ed0972 0x46209fc59b00b9)))) (q (q (q (w 0xa140fe806f018e 0x31e142903480df 0x8bc063406f80de 0x1bb2037c06f09ba) (w 0x20b441a87f1233e 0x31e4ca8799102e 0x2d2208cc9a30f8d 0x23dc43580db07ee)) (q (w 0x50e2e186430e2e 0x170c0a189b10f71 0x56e79d84dc8287 0x2f8c5fa86a10c21) (w 0x91c1f7902905ca 0x5960a184451fb6 0x4202117c1370e01 0x139a0b2c3ef02ca))) (q (q (w 0x294c27788d50512 0x213a13dc247151a 0x9ec2dc85c31dda 0x9ee1f78fdb0bb6) (w 0xa060d789ab1df1 0x11140b2827b19d1 0x42020b2c5c30f3a 0xfbc13dc8bd050a)) (q (w 0xbb60748a808507 0x22f4176828b0d95 0xa0c3dc83ef2102 0xc362e187170b86) (w 0x130447680750295 0x248c0a443d780b2 0x2f4439943f7807e 0x3322109c0530426))))) (q (q (q (q (w 0x14449044e787fe 0xa1402245198036 0x348c0cf83948afb 0x43641868850872b) (w 0xb44413430d8b86 0x2594155844d107e 0x3c34787861911fa 0x15f4538806e8b03)) (q (w 0x3db4243810c8afb 0x7b457785f517ea 0x384c0ab815d0392 0x426c2bc85d3143a) (w 0x61c2c78ecf03da 0x174c7094583848e 0x7dc17381ef0af2 0x160e123858f0b06))) (q (q (w 0xa240db8f171c25 0x2ad4780858f0366 0x9a4579857d0b06 0x1fd41238ca7032e) (w 0x1a922c1c5fb0abe 0x166e55a8a491f76 0x28747098a830771 0x1344269859b0baa)) (q (w 0x1f1c3fa858f0b06 0x65c2af8ca704d2 0x91c2be85fb15e6 0x2c1422c802c8773) (w 0xb9c2a785f517ea 0x160e1238a5314d6 0x3b3c0f6909b0af1 0x384c2c785d30fea)))) (q (q (q (w 0x61c1348ca70b06 0x17ec2af8197048e 0xb9487989b88b37 0x160c400859b0586) (w 0x157c3d683b90fe2 0x329c2c785970afa 0x3a5a1dcc2470bf6 0x9a41dc8f010512)) (q (w 0xee62fd855f032e 0x12a22c1c86d0e15 0x346a2cdc0250046 0x7a474645cf803a) (w 0x3abc49f461190b6 0x91c52281e90502 0x1c82140c261035e 0x4dc38786d50b9a))) (q (q (w 0x1856321864510d6 0x1f0c09b85cd0c31 0xc1438286e10f62 0xc8c53546158c2a) (w 0x3a34318c17702f6 0x3d6c53546899d9e 0x3442d80790c22 0x9e41408bf48da3)) (q (w 0x138c5064281848e 0x1c36882811e12 0x1eb46f58ece8da3 0x13743508aab0a5a) (w 0x6542fd857d09c6 0x3d02398c24704f2 0x3e2423087598a6a 0x7dc74a85d5081a)))))) (q (q (q (q (q (w 0xa0436882b505ce 0x242e7859b14d6 0x6bc2c7826509de 0x3e22230c24704f2) (w 0x91c3faca6b21ca 0x3472409c5cf0b36 0x22e46bc85f50942 0xf142ea82a51c26)) (q (w 0x2a742b4881311b2 0x242308ecf17c6 0xa042fd86d10b36 0x13bc5358279035e) (w 0x1186123858f04ca 0x2832250ce870e15 0x1cc41dc857d08c2 0x1fbc250880088c3))) (q (q (w 0x400437382e70202 0x3b3c0ba8eb5122a 0x8440d185670222 0x13bc132846103fa) (w 0x163c19183b30b2e 0xa040d7873114d6 0x1b44123857d04f2 0x190c4dd41118bf6)) (q (w 0x1eb4385813510d6 0x91c1728af701aa 0x11862be818d05ce 0x166c2e790e51a39) (w 0x1852250c6a114d6 0xc8c25081830212 0x11842b186a114d6 0x354161808b0da2)))) (q (q (q (w 0xb9c12382e515ee 0x1362230c57d031a 0x40408280b50172 0xb9c1728af708c2) (w 0x1b44123857d031a 0x180c01b83f688c3 0x29143188a45048e 0x40408284d887ef)) (q (w 0x2d405c826107ee 0x118436882470afa 0x19421fbc5fb0222 0x22c2be872b10da) (w 0x160c3d644d98da2 0x4247c486a11556 0x22c368857d09b2 0x17ec1fb81110586))) (q (q (w 0x2aac14f44d9848e 0x356c3ac429f8d42 0x163c20284ef0bd2 0xd417e829f14d6) (w 0x22c2be80f7007a 0xfdc1dc84610586 0x35412385fb04c2 0xa7e08884d9056a)) (q (w 0xa7c39583010ca1 0x17ec368857d01aa 0xfdc16181110116 0x2fc202839c853f) (w 0x163c2778ef9050e 0x73c350856914d6 0x18c401b803f1536 0x1184368829f148a))))) (q (q (q (q (w 0x9841fb83b90222 0x3a4a14fc2470bf6 0x2b1a1fbcf010512 0xfdc2b186a10fea) (w 0x166c00286d1048e 0x159c53643f78b9e 0x2ec13083f709b3 0x4442fd8461053e)) (q (w 0x2ec26c85fa853f 0x44414f84e50d12 0x294c58285f487ef 0x2ad47ad8e130a46) (w 0x91c0c481870512 0x3b42230cecf09ca 0x136650e82a51eb6 0x148e55a8aab1e01))) (q (q (w 0x128435080fb1f11 0x2d405d86d1048e 0x1b040d487ec8943 0x2f8c25087ad0e16) (w 0x118426c827f0a46 0x2a405d80b507ee 0x139476780d50d12 0x17ec088829f17ea)) (q (w 0x418c088c57d048e 0x17e42438eb8853f 0x2b0c1d5806487ef 0x155c0c68d5688c3) (w 0x1540a644a19b46 0xcc41de8c6a89b3 0x160e2828d428a47 0x41402980b50299)))) (q (q (q (w 0xcec5e088b48e63 0x119c25d8be68eb3 0x13b454e47f59d12 0xf2c1e280be9027) (w 0x210e3508c8c9063 0x19f220fc41f1975 0x12dc4a3467d8ac2 0x1a36080868c909f)) (q (w 0x3032177c4b705dd 0x167c2c6485b897e 0x196561806490bb 0x23b2408c4bb1021) (w 0x158413448678982 0x22e625b89dc84d3 0x2c52228c16708a1 0x1c53748ed866a))) (q (q (w 0x23fe25c911091f7 0x385a48ac56317fd 0x1c39a4919897e 0x24762608aac8e6b) (w 0x105a0e2c1c507e1 0x15747bd43f18976 0x1a262728688882f 0x31b226cc4c109b1)) (q (w 0x13a44f74923a242 0x15f62be8ef6924b 0x28ca19bc33715fd 0x136c1b44927800e) (w 0x136e002894486d3 0x461249fc4b914f1 0xcc48a0494588ea 0x13fe2ae84fe928f))))))) (q (q (q (q (q (q (w 0x220a4d1c4b3129d 0x159c0204883801a 0xe7e367839e8083 0x148a367c4b3187d) (w 0x3c4c2fe45238672 0x27767898a108bfb 0x10f24f1d1211591 0x4484717443d8c6e)) (q (w 0x27be198911493cf 0x19fa4f9c31f1ad1 0x15840d8467f8662 0x6de0db85528363) (w 0x6aa03fc07f1221 0x7bc4e841ab8962 0x128625085548aa7 0x448a2aac00512e1))) (q (q (w 0x4046dc4911896e 0x23e608088f893a3 0x2d1a508d13d1609 0x159c1094a33801a) (w 0x29262af8c088427 0x2732146d1210519 0x2e743d149cd8bf2 0x1b9637288168f47)) (q (w 0x298e0e885650431 0x2452273c02309cd 0x172c7ae49158982 0xcde195833694db) (w 0x1b3a020c4b90081 0x12dc29146cf8982 0x27be19c89ee8a47 0x453a33fc32d0cfd)))) (q (q (q (w 0x1dc03f4a6f8aba 0x25b6084896c80ff 0x19a4e8c4bb13a1 0x13447c40678166) (w 0x84e026821291f3 0x1e8a146c4b10519 0x10bc6c147a39732 0x2a060ae819c94f3)) (q (w 0x1642549c3611d11 0xb7c15d89ed1622 0xb9c1718eae952f 0x2ab60849112953b) (w 0x311a563ca9d0be5 0x36bc7444ac98ace 0x112577c487164e 0x364539406f80de))) (q (q (w 0x12c445e4a7396b2 0x116037804515ff 0x17ba037c3b722cd 0x13bc2768841005a) (w 0x29541fa88629083 0x24cc6c248638c32 0x39540074b0585be 0x37da58ac5f91ca6)) (q (w 0x1cbc38b4b279e1a 0x3f6a397c6f110a2 0x87c6e84b2f9b86 0x1161428044843f) (w 0xa1636580931795 0x1e721afc3a706bd 0x3172599c5c3061a 0x41cc4164b4782d2))))) (q (q (q (q (w 0xab487481bd08ee 0x4dc30c88fd125a 0x2d6641e859088ef 0x2d8605d80b30305) (w 0x189231ec63d0e05 0x265431e897b04aa 0x2d4c25f84b1097a 0x95625b804507de)) (q (w 0x189478686a108ed 0x12c44ca863d12f6 0x13741f78b53096e 0x11de25e84bf008a) (w 0x1141f790ad16a5 0x17d429c91068c4b 0x1a0c31282c30592 0x2b7478786190c12))) (q (q (w 0x12c40b384b7097a 0x189602283ef16a6 0x6f41ad84730d01 0x1c6436a87031e5e) (w 0x1a06385870f0e22 0x2d4c340862508ed 0x12c402284dd07de 0x11de25e84b7097e)) (q (w 0xb2437a8d7d0dd9 0x189625884bd060e 0x1ecc3d68ae3055d 0x190c31286818f62) (w 0x342c56e8f0f10d6 0x12c402284bf097a 0x458c31e4625896e 0x8e432685e08d07)))) (q (q (q (w 0x106c20c861305a2 0x1b143758779074e 0x1b9a11cc7cd0fde 0x435c16886f32126) (w 0x19bc8ac84c70472 0x21ac3728965125a 0x1a0478780450c32 0x18f478689950af6)) (q (w 0x8e674889950d06 0x184e25f84b120b9 0x25e20d6c9c90359 0x6b46d6425f84be) (w 0x18f6332844a835b 0x18a332c45d1b59 0x3b9c10c46838ab6 0x6d42b846e59392))) (q (q (w 0x6d64ed85430aea 0x184c84e85b70ded 0x93420580450116 0x271422e8349025a) (w 0x7dc0f68c4d000a 0x59c25f855b17e2 0x12c45ba8c05046e 0x18c1df858d07da)) (q (w 0x17e419a84bd096e 0x30f41988a5300fe 0x16dc397901a849b 0xd2484e840b0116) (w 0x3884002855b825a 0x17e429b8c4d0066 0x12dc25884bf097a 0x2714018855a8def)))))) (q (q (q (q (q (w 0x17e437b81d7000a 0x7f425884bf097a 0x9cc00f840a8063 0x67c33e821b02ee) (w 0xc426e82251f56 0x59c022824705f6 0x8dc6028b75065a 0x1fc1df858d07da)) (q (w 0x2c5461e833114a6 0xcd4031824d0a8a 0xc625b84bd0bf2 0x1fe36280910ef1) (w 0xc660280311191 0x2322126c7411c6d 0xd6c0b9432d980a 0x35c439885108e2))) (q (q (w 0x179433843ed8b6e 0x11c407482cb049a 0x406c1f6882510ca 0x3f447be8e97232e) (w 0x144db424d8bf2 0x102c1a4801f004a 0x40d41268097015a 0x17e41968045048e)) (q (w 0xcc425884bf097a 0x294c6028c3d066a 0xc41df858d0b2e 0x4ba018cb75096e) (w 0x43e08a810f005e 0x17d20fac1f50251 0x1e4a126c2e71d46 0xcb638587ef01d2)))) (q (q (q (w 0x4ba1f6c581103d 0x160623b855b82d2 0x1fbc3f88c270f25 0x1bde2388c208bcb) (w 0x1e8436f80db1ca1 0x1e4c3cb87a70f3e 0x3c348aa8b188e5f 0x1cbe4ca8d0b0e5e)) (q (w 0x2662588cdf0131 0x20843d08c270f79 0xe1c297474190be 0x19da40fc5f9071a) (w 0xa2477c487398b6 0x2a3462688d50396 0x23562fc8e5508ba 0x28bc49685dd0f29))) (q (q (w 0x265430982030c5a 0x207c29c89c5025a 0x1a0c73781d705f6 0x11426e81670bf2) (w 0x23542588097010a 0x12f401880992232 0x20fa341c1b9096e 0x18b45178965164e)) (q (w 0xd5c4ca86130406 0x7ac5688115025a 0x6e434181e9039a 0x12fc26e81670bf2) (w 0x23542588097010a 0x12dc01880992232 0xea419641cd897a 0x4312316c98312de))))) (q (q (q (q (w 0x184c31681370c1a 0x14e40fb812d132a 0x14dc29889c50066 0x23540e68e73189a) (w 0x12f42fc8097010a 0x12c40188167096e 0xce25f80992232 0x186449685dd08a9)) (q (w 0x115678788e6839b 0xa2406bc0d71049 0x2c5441f8b27089a 0x14c429781c706ae) (w 0x18640e689650a72 0x199425f84b10bf2 0x184c22a84b7097a 0x12dc01986650132))) (q (q (w 0x271408a41cd897a 0x12dc4ca81cc8c1b 0x2a6417d41cd8962 0x18b60b481f485f7) (w 0x59c2588085039a 0x12fc88c860d0062 0x12f425b86650bf2 0x73604c80450066)) (q (w 0x71c341c6e51899 0x734372c287162a 0x12f42fc80990066 0x1b948474033896e) (w 0x2662fc80970cca 0x11e20e6c5f90d05 0x297c81a8455111a 0x184c0e681c7162a)))) (q (q (q (w 0x1834022862d132a 0x59c2fc8665211e 0x26404283f9097e 0xc425e84b70962) (w 0xcc2cb858d0792 0x11e612388c8839b 0x21cc71b460d83ae 0x11481a862d132a)) (q (w 0x183422e89c5211e 0x39cc58a81b914be 0x2141fc858f0bf2 0x12f425b84b10132) (w 0x13742c683c90062 0x59c0198597039a 0x21ac22a460d897e 0x18b418486130c86))) (q (q (w 0x271484780450006 0x26404285f908ba 0xc425e84b70962 0x73426e858d0792) (w 0x12fc0b380330b2e 0x26541f6861288bb 0x4124568812d06ae 0x2c040c181cb03d6)) (q (w 0x734306845d189a 0xecc1e48099010a 0xfac2c7858d046e 0x12f42fc80330b2e) (w 0x59c25884bf096e 0xa242d940338062 0xd141aa4099951a 0xc4005833b1782))))))))) (q (q (q (q (q (q (q (q (w 0x18c2a28b150a0a 0xcc2fc8e55036a 0x1ada0e6c4b7097a 0x24843298651058a) (w 0xf241258594858b 0x19dc639802687db 0x100c66e861f00c2 0x73419d8aed068a)) (q (w 0x2641f682c50016 0xc462681d70372 0x6d40318545162a 0x12dc25e85f91caa) (w 0xcc26e84b1012e 0x141c5e64099897e 0xc404c80110676 0x6d40318545162a))) (q (q (w 0x12f401985f91caa 0x223422a4099896e 0x423c2c185b2839b 0x2640d682250062) (w 0x6d40318545162a 0x12f425b80331caa 0x73430942c58bf2 0x21481a804b0c3e)) (q (w 0xc40b38df9050e 0xbec88c84b1097e 0x89416281ad008a 0x18c2a28b150132) (w 0x12dc25e8e55036a 0x266a019c5f90066 0x406a031c5f90366 0xc243219197115a)))) (q (q (q (w 0x3a541ca84dd0006 0x61c02285f90512 0x1d0441740998316 0x73636d8a6a835b) (w 0x89620182730b29 0xcc25881b30131 0x177c1d4830e8133 0x308c32290e9125a)) (q (w 0xb0c0d68bf7060e 0x60c0218d0b0ab6 0x412431642c5863e 0x12fc25e8003058a) (w 0x11425b803302ce 0x446401880850962 0x86c00f8182858b 0xc7c16284dd1c66))) (q (q (w 0x1754145872f0816 0x163457689790b2e 0x12dc25e85f9130a 0x446401980310962) (w 0x73404c84bf008a 0x1892162c279046e 0x17e47198115168e 0x59c25884bf096e)) (q (w 0x12f425142fb808a 0xea42f2430f897e 0x26cc34c90e9176a 0x156c0d682c310fe) (w 0x189402280431a16 0x1374001830f0306 0xcbc042897905f6 0x23ac145863709f6))))) (q (q (q (q (w 0x59c25b84bd0bb2 0x446425880330062 0xc8c04c84bf008a 0xb14713840107f2) (w 0x227a0d6c279039a 0x7740f5818f06aa 0x38cc10b8e4b06f6 0x6b4152850b012e)) (q (w 0xb1419183f90802 0x12c425b84bd0bf2 0x114019803102ce 0x25a0d6c1cd0132) (w 0x17e415285751c96 0x5a40fa825483bb 0x1140b384b1097e 0x9562ea840a83d7))) (q (q (w 0x6ec191831f07d6 0x6b472b897903ba 0x12c401980310bf2 0x9e40e68099008a) (w 0x7c40f78580835b 0x1140b384b10442 0x309c69a41dd897e 0x344c3a28f2d1a62)) (q (w 0x2140ee42c58e96 0x7762588221012e 0x2140b4812f0c49 0x1140b384b1097e) (w 0x7c60ee81ef03e2 0x275217dc0350229 0xb140ee81f10516 0x12c425f84bd035a)))) (q (q (q (w 0x11425b80330062 0x6b60e680992232 0x11c0b4811518b9 0x8940d640438086) (w 0x12dc25e8238808f 0x165208ac4b1097e 0x4520d6c2770806 0xa2c2d941158066)) (q (w 0x163a0f8c031039b 0x4540f8822584e2 0x8940234115808e 0x27820e6c031039a) (w 0x4be09781f505f6 0x7c631b83f91309 0x1140218169025d 0x69482481ea825f))) (q (q (w 0x7c40c9812f09ba 0xcc0b384b70bf2 0x11c04c84bf0962 0xc40e68085022a) (w 0x37ac0964033a232 0x13740d280032092 0x1142fc8043025e 0xb2c37b4043832a)) (q (w 0x344c3a28d351cf2 0x40d4021874b1de6 0x4540e680850066 0x12dc01881670962) (w 0x26425f80452232 0x7fc6854033808e 0x79c26e85730006 0x3b3c0d181b903da)))))) (q (q (q (q (q (w 0x17e44c882e502ea 0x64c1238195008a 0x347463781a48087 0x64c2e98043021a) (w 0xa0427785b30646 0xcc546824714d6 0x446404c8047035a 0x12fc25b84bd0bf2)) (q (w 0x36a2019c0310962 0x46c021c4bd0962 0x26678482fa808f 0x456003800d00b9) (w 0x1c60428071222d 0x240208dce29104d 0x4be25e8cd50962 0x167c46440338066))) (q (q (w 0x73601981ada11e 0x17e42a781dd0ae9 0x77688c80330062 0x163c19d8e9f12f1) (w 0x40c42a685e907d6 0x15ec42085f903ba 0xcc25e84b70062 0x7c602282a483d7)) (q (w 0x59c25f804b08ed 0x7ac2588097008a 0x25c03890310a9a 0x210401885f9072a) (w 0x12dc25e857b0066 0x12e0e681dd0962 0x3c0f8852504f1 0x6cc0f5c19312f2)))) (q (q (q (w 0xcc42083ef0096 0x77425e84b70af6 0x296c4bc404b839a 0x12c4af859f0826) (w 0xc40b381cd03ba 0x12dc2bd80331082 0x38548cb404b897a 0x73602280032036)) (q (w 0x17e40e68ded09b9 0x3df4149901a839b 0x73416181691ae6 0x114258803302ce) (w 0xa1c0388187097e 0x25e20e6c2890062 0x257c7d88adf03ee 0x1a0443b845483bb))) (q (q (w 0x12f416182f71a16 0x12fc02284b1096e 0x182445f9176844b 0x342c3a38ccf215a) (w 0x4b43124239808a 0x17d40fc803100e2 0x7740f5804b044a 0xcc42081cd02ce)) (q (w 0x2641f784bd0af6 0x4aa018c4b7097e 0x1c60b3812d019a 0xc403882930d01) (w 0x11404c8d0b0e8e 0x8942fa81f90472 0x7340ee83ef03d6 0xcc025857b1082))))) (q (q (q (q (w 0x12dc25f84b102ce 0x25c50e4031897a 0x12c42fc80310432 0x17d40f98813008a) (w 0x7740f5804b044a 0xcc42081cd02ce 0xfbc25e84b70af6 0x29ba018c033035a)) (q (w 0x12dc4ea804b836a 0xc425885f9097a 0x12dc019857b1082 0xa240ee4071897a) (w 0x59c01880710852 0x12dc2bd80331082 0xfe452f4031897a 0x59c2cf885d03ba))) (q (q (w 0x12dc2bd80331082 0x6bc2544071897a 0x2660188403025e 0xc404c8a6b1191) (w 0x16ec61b409980e2 0x11e41268e7903e2 0x198485f40cd812e 0x69a095c9791df2)) (q (w 0x70c12385f503e6 0x334095824d05ce 0x210401880710132 0x17e42bd83ef0066) (w 0x12c425f84b7097a 0xc94023403182ce 0xdd2019c0311d5e 0x7e40178533070e)))) (q (q (q (w 0x1c61d88cdc808f 0xa6c5a5809999b2 0x25c1238eaf0bf2 0x1a8401880330962) (w 0x15d402140338062 0x2b1c0fb8c790bf2 0xb6c17281670b0e 0xce0188eaf0066)) (q (w 0x16441a482550b65 0x3a0c1e4832f066a 0x347401e817b06ea 0x72c15c82e5132e) (w 0x12fc25b84bd0bf2 0xcc6a88167049a 0x16ca019c0311d5e 0xcc350404387ca))) (q (q (w 0x235c36040338062 0x11448040cd8eea 0x12f466a84b10257 0x7dc56f412d808a) (w 0x17943d6412f9f62 0x1eb20d6c70b1002 0x6b20dac7931f9a 0xcc25b84bd1202)) (q (w 0x73625f84b1025a 0x1eb436082cb0ec1 0x7ae3ba832d0f26 0x3abc09784bd204d) (w 0x256c0b381cd0062 0x59c25881cd025e 0x40d20e6c0311d5e 0x11cc0b941f1825e))))))) (q (q (q (q (q (q (w 0x2f145ea83570de2 0x17e420d85b70d42 0x7e6258816703e2 0x7bc0b98e7f1b75) (w 0xd5c37c85f508e6 0x1a845e28bd50a92 0x7c409785f903f2 0x406c25e84b102ce)) (q (w 0x12dc06b8167025e 0x387c3098167025e 0x1b4a06bc167025e 0x1af436286bb184e) (w 0x309c6b241738d8e 0x7e6594883483e3 0x7c66a080e903e2 0x89625e84b101ae))) (q (q (w 0x2c8a11cc6450609 0x1fc440087ad036a 0x12f425880d7044a 0x6d625e84b11abe) (w 0x5c40df816d12c1 0x23c30086290c6a 0x234c32186390272 0x5c6165851103c2)) (q (w 0x258427b835f0725 0x19646c08f7909ba 0x195c0b88c2f0c86 0x2c7c09c808f184a) (w 0xb2c59480e101ca 0x209c3cb87b1103a 0x1ce43e688190fde 0x9ac2bd81b5102e)))) (q (q (q (w 0x35c35081730a22 0x17e425e84b70962 0x12fc25884bd1d22 0x6b40f88aa281af) (w 0x25c3508f79097e 0xcc09681cd01ae 0x12dc0188eaf0962 0xa2c80d85f9097a)) (q (w 0x3abc019812d01ae 0x272a070c031039a 0x35c04b86a11ef2 0x12c4019812d039a) (w 0x17e425e80311d5e 0x394070871081cb 0x2782070c4b1097e 0x17d464b81ef027e))) (q (q (w 0x38453b85490b0e 0x73406b80970d42 0x17e47578033025a 0x59c25884bf097a) (w 0x1dea018c0630062 0x3541404033937e 0x11c440040638116 0x38602288c881af)) (q (w 0x12f425880311b51 0x1ecc14880328063 0xc4388828f04fe 0x396258851b097e) (w 0x2d22096c3b3088d 0xa3c813413f8766 0x5c601884bd01ca 0x5ce01881671315))))) (q (q (q (q (w 0x39425e83ab0359 0x12c425b8171097e 0x6b41e48942835b 0x98412c81730b22) (w 0xc425f84b704ca 0x1b7c16b87a682e7 0x169c70841ad92f6 0x6fe12c8030836b)) (q (w 0x1fba087c10f0251 0x18f48b840d781ae 0x45c2094cbf90766 0x35409488af08e2) (w 0x345417088c90576 0x5cc0b381b5037e 0x12dc25f803101ca 0x246c7aa81ea8253))) (q (q (w 0x34540c683ab1002 0x5c40b98167036a 0x12dc25f803101ca 0x22ba094c129097a) (w 0x7fc7e8417188e2 0x6e40d184dd0006 0x6340c4811f0cb6 0x12fc25880450322)) (q (w 0x9e40ca827f0646 0x4a411f840304c2 0x5a408740038062 0x12c425f84b70006) (w 0x98c1e4827d008a 0x59c018812904c2 0x3df44bd88f08007 0xc4a1901b0c3e)))) (q (q (q (w 0x9fc13282610be6 0x59c25b84bd0792 0xc413e823f01ca 0xe25f8129008a) (w 0x8fc00182650b21 0x65c001c0310252 0x396451894e8063 0xfbc50c912b080d)) (q (w 0x119c65f8468821f 0x14bc4098536823f 0x59e2af88708253 0x1c8a0b9cbaf13b9) (w 0x1147b141bf87c6 0xdc45c0417f82fe 0x15244cb8dc2839b 0x7c62a184a683d7))) (q (q (w 0x31f403a817b0b29 0x2afc1b8840908ca 0x7fe00182ef078a 0x89603e807b11c5) (w 0xf943aa8feb1191 0xd9c2118bc11426 0x8dc64686a103fe 0x2e7c01e80d50556)) (q (w 0x1f6441c82ef08ca 0x360a11fc3c5096e 0x3fac0bc88c91782 0x3cf4533837100ee) (w 0x8dc15580d513fa 0x165c2c685910d42 0xf1411f846b0bc2 0x23f43ec8839096e)))))) (q (q (q (q (q (w 0x2e4771423f925a 0x1b54164887484ab 0x2afc774840884ef 0xd0444e89d6858b) (w 0x18fc15642db8abe 0x127c35542f78bc6 0xc165858e0a85f7 0x1c1460c8e1509b9)) (q (w 0x385438c42ff85fe 0x13742b3893c861f 0x157c58b431f861e 0x1c8436a82cd094a) (w 0x28944838c2b0e1e 0x1c640de87090e2a 0x14cc18f42cd8e06 0x30ac19d81ad0712))) (q (q (w 0x1c142aa8341120e 0xe440888703008a 0x306443e87090e2a 0x300446c86510072) (w 0x1274390431f8006 0xc3c05682cb02c6 0xc7c1cc8563081a 0x1143828c1909ba)) (q (w 0x30041c881110e06 0xc242be430f8006 0x1124335864b1bfe 0xecc1e4870f06ae) (w 0x101c216839d1346 0xc38b846b0722 0xb340888dfe865b 0x137438b832d0682)))) (q (q (q (w 0xe4400185670ac6 0xe8c1c18a00859b 0x1c5400182cd0742 0x251c18f42cd8e12) (w 0x158c68a8fd1084e 0x1c0c0d682fe863f 0x11408884970e0a 0x345438c83910006)) (q (w 0x30ac483831f05ff 0x1c543848a25005a 0x109c4a382cc863f 0xc3c380432d9fa2) (w 0x109438b81ab0b8a 0xcb418f832f0662 0x1c12187c7090e2a 0x1c042cb8045169a))) (q (q (w 0x1c5c7e885c50bb2 0x1c842128f3f0daa 0xb42438a250912 0x11ac3848715061e) (w 0x27dc146430f9c16 0x132c579431f884e 0x34c41148704865b 0x174c2d18b4d0af2)) (q (w 0xbfc16643498b2e 0x6dc1a48b21005a 0x1a844bf833b0712 0x289423584cd065a) (w 0x30ac36a89070e42 0xb366fe87150e12 0x1c54166831f1c15 0xb366fe830f1fa2))))) (q (q (q (q (w 0x15247fa8eed2101 0x21bc56942ff892a 0x1f2c2588a18863f 0x7bc0f98b2e865b) (w 0xd566e190628693 0x135c483835117ba 0x7cc6e18495031e 0xd7e628848703de)) (q (w 0x6a63d881a90e1d 0xd560f981ef06a9 0x1c5c18486630871 0x2dcc7b986f10f72) (w 0x1c5c4be8b9a86eb 0x39640458b730f72 0x127474d800d0f46 0x137c25884870932))) (q (q (w 0xdec1ba90fc86f7 0x121c785849d08d6 0x39641058b0c86eb 0x230c1a688471412) (w 0x134c18883751c4a 0x2dc44838341068a 0xd541f784b1065a 0x63c0c38dc306be)) (q (w 0x12540f381ef03e6 0x82e62884870932 0x9048678dd50571 0xd240dd431185c6) (w 0xa0481190031d42 0x22c83080d5050e 0x17e422a8139026e 0x12d43878495093a)))) (q (q (q (w 0x1f3c40d84b11006 0xc243d84345895e 0x20841a2886b0c86 0x12bc25987ef075a) (w 0xd2613180d2868b 0x1c740dc86050a65 0x4194156823706ae 0x9dc22683b3076e)) (q (w 0x1c143b380df0592 0x18e423586d50e06 0xed409a427791ee 0x4594797835d06b2) (w 0x1b5c37386df107e 0x12bc25984b50dde 0x23dc435849d08d6 0x4a09ac4b102fe))) (q (q (w 0x3b3c4cf434d8366 0x79e10581ef03ce 0x250a1aac1b31ffd 0x370c7ba43599d1a) (w 0xd763d785bf0f7e 0x8d212ec83d04b9 0xd7e0c5818f1e26 0x1f745d08a6f0461)) (q (w 0x1f1c7ce90930f22 0x36c19283210f56 0x27ec7e783448463 0x13f47be437594e2) (w 0x12cc3d682af1576 0x241c24e846b095e 0x8c41ba8fcf06f7 0x126423584af0966)))))))) (q (q (q (q (q (q (w 0x8c62fc835f068a 0x79c1aa808b0691 0x21ac7ed81350272 0xd1426484cb095e) (w 0xd7c25886e9096a 0x1b84825849d0bf2 0x30d209ac49d0462 0x1c1436a870304ee)) (q (w 0x34c42a9829c83cf 0xd640d9825904e6 0x3162118c1b31dae 0x8c41a4914d2136) (w 0x1c340f381b31dae 0x12d42fc835f026a 0x127425784b10966 0xd1426484cb092a))) (q (q (w 0x12d42588de8826b 0x9de2c88fda8463 0xa7618f88e30539 0xa741458e310b59) (w 0x236c0e3857514e2 0x8640d7819303da 0x21c03985f90436 0x24cc24a8263093a)) (q (w 0x6e429982ae838f 0x17e453882030612 0x9da14ec49d08d6 0x18bc321829d0bce) (w 0x12bc22a861d10d6 0x9de258817f093a 0x137410c8faf038d 0x1cc00689c704ee)))) (q (q (q (w 0x12cc2fc8263010e 0xd1424a849d095e 0x1eb41bd89fa80e7 0x2604043c7ab0f6e) (w 0x97403980d30116 0x132426584950966 0x8c409a849d068a 0x21e259808680e7)) (q (w 0x3547ed82810db9 0x4dc374808b0136 0x190c4358c630272 0x127425880870612) (w 0x1ce1a2823100e6 0xa2c1438975001d 0x26046f4408784fa 0x85c0f981ef06ba))) (q (q (w 0x17401b8275010e 0x4534045801b0186 0x17e40398061022a 0x125424e84b10966) (w 0x17625a84c90996 0x18606d8f2f0dbd 0x17402284b12195 0x3c34030879680bb)) (q (w 0xc4c1058a3e80e7 0x21e022818d05e2 0x2ec204dc045123d 0x26c022809508d6) (w 0x30e25a84b100ba 0x3d8c06183b70f0d 0x3e42061c4b1008a 0x2df2069c0450962))))) (q (q (q (q (w 0xa544624115808a 0x34c02289252166 0x132c264805d010e 0x30a09ac4b1095e) (w 0xa5451f8a3d00c2 0x26c0698115008a 0x125424c84cb00ba 0x12d425884af093a)) (q (w 0x1bc6894061826a 0x4d40308b050a42 0x21c04d80d3022a 0x12d40228f63012a) (w 0x132c23584af0962 0x28a2030c05d0992 0x14244b3406f98c6 0xb3425884c9126e))) (q (q (w 0x11c0fd4087896a 0x15245d281cb073e 0xb9c25784b30bf2 0x12c42dc870c808f) (w 0x40ec0f3409b896a 0x1c7c7fa829b0d42 0x1c3404390b30136 0x12bc25985f90e1e)) (q (w 0x17425a8061092a 0x12c43158925093a 0x3fd412388c4810f 0x125431582e71422) (w 0x11c35084b1095e 0x18ac49284af2166 0x3c7442b40478962 0x16e47af90e7126a)))) (q (q (q (w 0x1a847fa409b82fe 0x12542358a710136 0x11c258862b00ba 0xcfa061c4af010e) (w 0x115452a886b135a 0xb0c4cb835714e2 0x11c03980610bf2 0x42cc25a849d010e)) (q (w 0x18ac25784b1124a 0x370c45e40478186 0x42cc0618549008e 0x12bc258862b124a) (w 0x21e2cf8a5e808f 0x11c264862b15fe 0x30e2d38310808f 0x380444d85a7176d))) (q (q (w 0x64425784b30a82 0x3d8a069c511008e 0x34c06181159fb6 0x12c4257804705c6) (w 0x71e13f863a826b 0x12c406980c3026a 0x30e02382e3095e 0x11c25881c70229)) (q (w 0x9045788ab481a7 0xb8c06180d30b4e 0x11c0c8818d0962 0x79c04d8e928187) (w 0x1b1204dc17f08d6 0x26e0bf809b0352 0x13f404d8073126d 0x18425985f9219e)))))) (q (q (q (q (w 0x30c24e805d096a 0x98425784b1008e 0xbfc557405d808e 0x12bc258805d117a) (w 0x3f6c0bf4047808e 0x11e02380d280bb 0x1b2a030c5bf02fd 0x6f43fc409b8b86)) (q (w 0x176258805c8187 0x98417c812f1179 0x34e02e84b1008e 0x3ed449a8a3b20a1) (w 0x12bc22a886b0c86 0x34c7d884b102fe 0x382a069c05d008e 0x12d406981358962))) (q (q (w 0x4d625a813481a7 0x5fa0d4c5c302fd 0x34e06984b10506 0x71e02282f3147d) (w 0x4d4258874302fd 0x57c7d881c6826b 0x6d602381b505e6 0x190c4dd8fb11179)) (q (w 0x6d4828813510d6 0x11c0bf805d01a6 0x5fc2e186cb0962 0x135457f405d8962) (w 0x34c02e815d008e 0x34e043854a80bb 0x97c77c82f50571 0x4d615389171ffe)))) (q (q (q (w 0x3d8c53885c715a5 0x4d425882891312 0x11c25784b51792 0x4d625888bd00ba) (w 0x2a0c2588f970941 0xb9c2fa8bc72026 0x423402e8135008e 0x11c02e8135049a)) (q (w 0x1f8c21940478962 0x63c5e78a75099e 0x9cc62c8a771506 0xb9c2fa81ed0572) (w 0x244c1fb405d808e 0x63c02385fb00ba 0x6340238bbf1506 0x2e4072405d94ee))) (q (q (w 0x418c504810f07fe 0x12541e88a83031e 0xb9c62c82bd0572 0x17424e848703da) (w 0x43c83140e5808e 0x1742438927179e 0x17c44b185d5031e 0xb9c0c680e51da6)) (w 0x135808e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,16309280983),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,1053922586415644778),(12,15238852613418722279455),(16,8191106557836413485191),(21,1982578),(22,1094496220117393614),(24,133606837772463),(25,8264961083723387248671),(32,986402129592811659),(33,1135043461982658740),(34,1581239),(35,16980386015),(37,5132046388762565434281209823346868),(46,76473487328187845711421613),(48,14362820723),(49,1094477526069370903),(50,1139547611097399374),(51,8191322755908905582739),(52,73450656103665879947215002),(55,10552501466254229069855),(56,15033876593),(57,8043618172539943247899),(63,8043600154838469697559),(65,16644980918),(67,1139547611231617193),(74,963870386419859479),(75,123160269013145),(76,16107962550),(77,10201260056),(78,1013412731167121555),(79,532372856547274895651708911754),(97,8634004010904221769771),(99,5111746643766496111482519551737903),(102,10552465451750861160479),(105,76473745663674070930456748),(107,9298140911124588765262),(110,9335174031210079281335),(112,2031809),(114,626470808635259218830516740269),(135,5132014198392055453769906028953807),(136,1094496767792570446),(138,16242098358),(140,130856783470670),(141,9298212975317508284491),(143,73148203427459771806204050),(146,2031845),(148,8781708649256550039720),(149,15033966671),(150,63775449080547921094746137),(151,1139547611231649965),(154,626470808192456285272810037398),(158,76171514118675878886400139),(159,12766097227253968789533),(161,7084261361771176714269),(170,8191223650876633850006),(173,783685165141942303),(178,7084261361771176714298),(179,1085489569879908491),(182,2089335797133173826439968242941962),(183,10994736881380184383498),(184,1135007168165814363),(185,614091106047893550065505763543),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(191,14362820694),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(201,1026919682631073959),(203,16175055023),(204,1121499123834839212),(205,15033172055),(206,123709756276893),(210,95668787273862),(211,8781469930986696687784),(212,14362820711),(213,8412728725738905682080),(214,1135009371148263485),(216,8892380082308551925930),(219,1135039612953796777),(221,75264524673627466696622253),(223,596759038582136555364144447682),(224,68917073748282960992985282),(226,1085463729074856075),(230,8966176086146227085451),(233,1058470171138973835),(235,837765199746654346),(236,71939720343209861178556587),(237,1053937981860438154),(238,626472924476817994562544238760),(239,596759038323855116732902801568),(242,1414190210337841178),(245,76473745663679569763844269),(248,1121528814138663081),(250,5111711971772808855189187672096916),(252,76170591209447962200760346),(255,73450914502215694894686402),(256,4612167939325604323375),(259,549710667370013839715072196760),(260,71335294326890695084089519),(261,9335174021313803460781),(262,1071977121730117771),(265,591791862812775303649426530382),(271,878308042290372783),(273,16644964558),(274,1139547611231117459),(278,1085496717645291693),(279,1288129559589732378),(281,72846488539924877565919384),(284,27917819964),(285,33853944816845430664478764),(287,1032515443088190984919223599163),(295,1089971177462849682),(296,68916852234211894783967389),(297,1013416029702013070),(298,968374535332282392),(299,63140865398124028221031242144504447042),(308,1094507216642728117),(310,8670987648569691291822),(311,35737819275295),(317,1753281),(320,1094477526070411414),(322,58034269197232716896501791),(326,68917073748281311591252168),(329,1116978473857425467),(335,999916777571278926),(337,136351657074840),(340,963857191877664907),(354,549710667370013826519321886750),(355,1139544311555612853),(358,1013431425616298014),(365,8892330560856673296523),(373,16644784218),(374,37782289562227482516774937),(375,1094495670428688586),(379,37782916774041237999403034),(381,5050916747325275241641926897238210),(384,292766963208503318),(385,1288129559589732374),(386,1121520017038622750),(390,9298140915526728867899),(391,8966198607443301482526),(403,297135835857889432578000699416),(406,123709555236950),(409,76472970819354333613318338),(411,1139544861915750605),(417,8892330556458223648903),(421,8781650097514397425866),(422,1026919682966651027),(434,68916594069877852527411339),(436,8634076146574324023435),(441,7932942221043364503687),(443,70730351788228314701971594),(444,1053962173263995018),(448,3947895998188370501658),(453,9187343340451931603100),(455,8043262357376545972255),(462,113813011087502),(466,8781618568468245332103),(476,8966203109391379914830),(477,4206308057702352912402),(486,981902380739747986),(487,1089988771796639890),(488,1089990970819895442),(489,1089990970954113170),(491,932341340871843987),(492,7018308004812538888719964559761467),(501,16376553667),(502,1094498968694907027),(504,8080547705979137163423),(505,3579082731498989117471),(521,76473745663681218024734920),(523,1085496717511073962),(526,4612122917624927969311),(527,1013429227600052344),(529,8412692696941886718105),(532,9335174031210683580598),(534,1094495120471548102),(537,9187505493132019597506),(538,5050884557558932928429125058838662),(542,9298280542513307295960),(543,1008925627905581208),(552,1099011914909606109),(554,1288149352678916127),(555,8634058098081557733406),(560,1139547611097399393),(566,226507784462395),(567,123323420671525002857349186),(573,1080977173152276544),(574,15034138720),(575,16241918016),(587,1094503366741385363),(589,7158178969948368552070),(596,1094477526070509718),(610,37782879876059936313434141),(620,932332544376094855),(621,8966085996559346163851),(622,1425454),(623,1982691),(624,623994324130726197704858771626),(625,16040878255),(626,1094478076094898315),(627,14564253847),(632,70730425570672415227732015),(634,981871590654828571),(638,9335174031211086225629),(639,132506923385005),(640,36272091640008663909163026),(646,8855486616153982566550),(647,136355079848104),(650,63145348290970494991996903881989120026),(651,199027308986435),(652,62568626568112847784632374),(655,1121522216330772663),(657,9335038907827223019674),(658,824242854582894678),(660,130305953980587),(670,9335174030109896728768),(671,968389382498336903),(677,76473745663674068514472104),(683,1080994218401956012),(684,130307833176253),(695,1022419930287661190),(706,837755300987322429),(709,601709588411321238805166506118),(716,1080966727188471920),(717,1094484123408851079),(718,1013428127551529110),(724,1139547611030290645),(725,9335174029561348718773),(727,74962440810696296556298390),(728,76171366630310925731004551),(729,1135043461982617780),(740,15973605535),(742,1032515441575152628214060523546),(743,1094477526070321287),(763,1117015867252736089),(766,9298244511517399384285),(767,11585037196439035723823),(769,1058448728715944075),(771,176479200444520),(773,10552519500444350283835),(775,3449113),(776,842273747243294867),(778,5111768924872855162097508347772954),(779,4612208489316584267836),(784,3547423),(785,76473561110659443088392348),(787,116009685147786),(791,3481903),(792,73449143448125039587704966),(793,549710667369743574253500489802),(795,16711983320),(796,3383611),(797,16644980950),(800,80273610948675),(805,3547457),(806,36272091640008665385680948),(807,119861331779735),(808,711649014735487006),(809,80273610948710),(810,123314123386405014953541657),(812,3383631),(813,73449401725068868234485894),(815,12765628834750780817487),(820,3514715),(822,1058466323519627465),(825,3514721),(826,1080944184179867760),(828,75264044999740252650741917),(830,1085468127255666827),(831,999920627741270222),(834,8191340764260302307484),(836,8965964399369407094918),(837,123709823844567),(838,842260551895662620),(839,11585118260681968443421),(841,1139544862318485724),(842,12215091228),(845,1026942225639629000),(846,1360215742810079279),(847,1116972981198831736),(848,1917155),(849,76473708765672976156090523),(850,136355885326525),(851,1085491219147604103),(854,8191318252860174885003),(856,94905289007684416478355482),(859,684627416971264024),(871,8228180197664971964550),(872,1094506113641406611),(876,10552249264671740616726),(894,1139544861378617517),(895,76473745596118427655225504),(915,4503157976597392033060930657566774),(916,837749804301860922),(917,864771402066083904),(918,1013431976446238923),(920,67103463504789951357378695),(921,927821796849270862),(922,986406529720049811),(923,963869287847886934),(925,981864992377716826),(926,1008886590141939808),(929,157236001497113),(932,1085498366912733360),(933,1135006073687965820),(935,1058467972115964102),(936,8966104026902922125513),(938,614085967522769794793001386134),(939,1139513522210095258),(940,5050884559070496112407118083448967),(941,7895918117511165567110),(942,6715326495144419672203),(943,8191178615430451503246),(944,2398346975798534291481),(945,1071977122200412365),(946,2842689),(947,12765561280206010277917),(948,72544183234950541930258463),(949,824246153117778006),(955,7896048723000072126550),(970,9298140900131283918875),(977,73148720008355277063020683),(1002,626472622171621151705660981442),(1017,15973671071),(1018,544759813427459538689281114246),(1022,8302034735101583270038),(1027,83017490464799),(1031,8855446079355061403737),(1032,990912328102273183),(1033,130304208887976),(1041,12765709902292852555850),(1048,73450324165839400142561414),(1054,12483715223),(1056,9335083945472898482290),(1057,1094503367010082994),(1059,15973752991),(1062,136904298913952),(1063,986407080079843475),(1065,75264413948116581597175980),(1066,824256600021844111),(1069,1094493471136538771),(1070,1139547611231699154),(1072,41875570485078242154594045005084885148),(1073,86743785256627661680402458),(1075,932341340871843994),(1076,8929224050653896237191),(1077,3383583),(1078,35738154688534),(1079,1982519),(1080,1071978770997797003),(1084,623994324130717167960246534278),(1085,1288079525166702614),(1086,783720354011013254),(1087,3547201),(1088,2351169),(1089,70730351788226114403623059),(1090,1071975473000079495),(1091,8264979067335235330075),(1092,3383599),(1093,981886980193509403),(1095,436899747295649814),(1096,16106963041),(1097,131951999328286),(1098,100617260703894),(1099,292766964282376230),(1100,1058466873409683663),(1104,1071978770997665931),(1106,103366643630123),(1107,70729244407042865610743839),(1108,70730425300422352389496879),(1109,8855419025868775497821),(1111,16912924796),(1112,601707171592830304607492587702),(1113,131956429242426),(1114,8191327264457543311495),(1115,131954281029696),(1116,990912328974688403),(1117,1753209),(1118,2031830),(1119,157236270161951),(1120,8191322730068435910791),(1121,75264192533143952200892568),(1122,16644751542),(1123,113261912268854),(1124,2031798),(1125,173177041051677),(1126,8965991420966902775942),(1127,14630723674),(1128,968374535870169230),(1129,175930249584699),(1132,972895730905047175),(1133,139104596893867),(1134,32341164021669329054703642),(1135,139104396075240),(1136,75264044999740254328471712),(1137,1139547611231568050),(1138,1013431975439237273),(1140,1013428124329910414),(1141,1121530463741739208),(1142,9335147007963584798933),(1143,963850593868234838),(1145,3481935),(1146,4612194984015327404092),(1147,3383643),(1148,71939498824640145560690827),(1149,968376736504201363),(1150,3416379),(1151,986402128519151755),(1153,1134987379708313724),(1154,76473450479740094625972418),(1155,9335079445721964413122),(1156,1139531116141191322),(1157,139103322202272),(1158,4362461222),(1159,15034073270),(1160,66499000721096071256989830),(1161,122060556427459),(1162,129206509101195),(1164,8080642278820653785222),(1166,932332544376094859),(1167,117659959279646),(1168,819735405792378934),(1169,8191327264457341853834),(1170,1139544311757283542),(1172,138552827887740),(1173,9335079443522806939842),(1174,3416445),(1175,136354475982944),(1176,8191286716664982528139),(1177,16980418748),(1179,136353804435486),(1180,136351656951838),(1181,8191142586633432547467),(1182,15973753047),(1183,8929210537655454359691),(1184,16309330098),(1186,37782879876059936313393181),(1188,7084265876919165763648),(1189,67103315912804819283296390),(1190,842260551895662682),(1191,8191349778057432096910),(1192,8191142586083341156491),(1193,8191196638075298168971),(1194,122060220686486),(1195,1026942225236975816),(1196,932341340804694166),(1198,41874576557865098696580131602163679366),(1199,1139547611231699122),(1201,15101190319),(1202,3416411),(1203,1139547611231748312),(1204,73450434864344629054169222),(1205,355825057190371350),(1206,73148203427459770799480971),(1208,71939277553793149131014278),(1209,117661167575174),(1211,136905372844201),(1212,1026919683100868776),(1214,837755299443515453),(1215,133605831188693),(1216,4362330134),(1219,25841073643542),(1222,837756402579324955),(1223,409872651033993247),(1225,3481969),(1226,1135030266030686301),(1228,103908211286058),(1229,132507124498601),(1230,1071974922706862215),(1232,105564995961004),(1234,9150593986187239162008),(1235,76171219020335035855536300),(1236,8781650092012610896007),(1237,12550840474),(1239,292766965087748122),(1240,175930249584669),(1241,35738154819626),(1242,562985691509022762),(1244,563013731270271036),(1246,8265136746105329164440),(1248,990912328639144095),(1249,932333094467453063),(1254,596759340666003992883966312642),(1255,113257281798241),(1256,599229174639565999459586367622),(1257,626466576841461225469628711106),(1260,1117027414004408500),(1263,3481963),(1265,8191327264458147479752),(1266,8966117539351071154311),(1267,8597182656227613229262),(1268,122060489121946),(1269,1013416029702013078),(1270,1139544860908855483),(1271,9187573055373304324309),(1272,1139513521673158810),(1273,626466576730762747728709083290),(1274,8191327264457946112150),(1275,123709555335328),(1276,123709958037715),(1277,131954280882240),(1278,1094495120404332698),(1279,999912930287149198),(1281,986376289995956366),(1282,7084252354570109820987),(1283,999917328870465671),(1284,68916963067816319242567830),(1285,16040878287),(1286,8965959893570152480902),(1287,8302034752697594962123),(1289,8412728726839155589314),(1290,7084401006900703273116),(1291,16175055055),(1293,616567892230443133737568420034),(1294,136352328163480),(1295,7084387452663326171179),(1296,15772377295),(1297,76473745654669071034810544),(1298,8412728729038447247554),(1299,864791196027125912),(1301,8781650092015765151883),(1302,1085489569880162502),(1304,113812541137055),(1305,73148682898672905106964619),(1306,824256600021844102),(1307,1121520017173307552),(1308,557140121030885110659537952794),(1309,175926223003677),(1312,9298280542513307254996),(1313,98967590600819),(1314,1094477526070542490),(1315,869297544030929050),(1316,623997044324487271618218393794),(1317,436899747295928380),(1318,8966117539351138853014),(1319,13825138766),(1320,8191340772507713495179),(1321,133605831123122),(1322,355825057190371354),(1323,8966135555399117086874),(1324,129207314800838),(1326,71939720343215909902057670),(1328,999917328870744214),(1329,1058448728581857422),(1330,3579078226246335963158),(1331,999919527894032538),(1332,1288077324264357913),(1333,1094498968359362743),(1334,14899159137),(1335,76473450479738995181469900),(1336,15101321294),(1337,270248416054075421),(1338,9187491980683735875734),(1339,139104597278893),(1340,9187573043827760636039),(1341,123159128227894),(1342,986391685037965471),(1343,13356005721448725102666),(1344,123709756252313),(1345,1139534414541709485),(1346,134702725243050),(1347,1288061931101593622),(1348,7637771797866612899974),(1349,3579082731499056414746),(1350,1099011914909311159),(1351,968391031765778567),(1352,1058469622188753101),(1353,8302025745497736192154),(1354,1441290432109576252),(1355,76473561196225635710099634),(1357,8966176068551893532811),(1358,1139535512979595432),(1359,1058466323049865370),(1360,131956429209654),(1362,1058466323519676623),(1363,8412728729586524987545),(1364,86446387447727041670275094),(1365,15772401871),(1366,986391134678147211),(1368,563009333223759931),(1369,581900735537845483117227868354),(1371,194065882890262),(1372,563003285641371677),(1374,5132066196407620016681475903127746),(1375,999917878962176135),(1376,1071978770998050951),(1377,139104932995265),(1378,4612122917624928018491),(1380,14430101679),(1381,75264635363107906382389448),(1382,1121520017173348567),(1383,680079281887633434),(1385,131953609793590),(1386,20268277807),(1387,1067476821644869837),(1388,226505905635416),(1389,7784962898852928225354),(1391,1139547611231781084),(1392,8781713157805322133643),(1394,1711502556964552764),(1395,977349845126225949),(1396,8670969634721743126733),(1397,120410953375926),(1398,9298276039463033012434),(1399,42041866003511566182711364912953180314),(1401,16175161566),(1402,113261912399926),(1403,76169411027718040785748122),(1404,190773656559675),(1405,74961702850856956573515928),(1406,869297544366383261),(1409,123709823844559),(1411,1076448282543308939),(1412,27917541402),(1413,136904298954967),(1415,8633918497494601515146),(1416,121510397894811),(1417,70730351788226114403811475),(1421,1022417731398590602),(1422,8781650099712950902982),(1423,157788307726395),(1424,9003105606939157643476),(1425,228706807717947),(1426,1053937981860438159),(1428,562985691508891674),(1429,4362330138),(1430,35738154688538),(1432,1032515441575152628765896966170),(1433,9298140915528608497751),(1434,626468994619191868047584755868),(1435,76472970648196653763477643),(1436,1121520016971981005),(1437,1878069771875614780),(1438,71939498982288675325993102),(1439,549711876443407409131537268882),(1440,123157516771382),(1441,75264044999736405165408450),(1442,1058448728716075162),(1446,563013731270271005),(1447,563013731203162141),(1448,1139544860908806301),(1450,999917878962077719),(1451,71938244396500788295458962),(1452,1099011913835561111),(1453,562985689629827098),(1454,15772426447),(1455,7637740263871517638790),(1456,7932973750639742083210),(1457,1139543212648267957),(1459,999917328870269063),(1460,8781713157805590683853),(1461,7933045808232840503438),(1462,9335079443521531822237),(1463,14020088509751939129436),(1464,73148203422957272563351750),(1465,1982567),(1466,1139544311555875029),(1467,8191327264457341984921),(1468,1139544311555596466),(1470,119861130215514),(1471,4612208489316651565116),(1473,8670969634721742938251),(1474,5132029044302060292531397067882630),(1475,1139516821147566234),(1476,3579082729848245280797),(1477,1135043461982617789),(1478,1585335794821431325),(1479,183632065585222),(1480,1558361475654434842),(1481,8929066404872709161106),(1482,8412584595705744941216),(1483,131956429471830),(1488,1058470170803527855),(1489,76171182131326297667141807),(1490,1139539910891774106),(1491,8264798946442771046479),(1492,123709823836320),(1494,4908922547125553426963671872061578),(1497,8412710713539151020189),(1500,1139544862318362829),(1501,8929061901822569136274),(1502,123159664451680),(1504,9187505488733838868674),(1505,9298280542513911234761),(1511,1103514964244193426),(1512,842273746773524627),(1515,123709958062173),(1516,1121520016703463627),(1517,999912928475046027),(1519,71333560175304735051579531),(1521,8966176069101918019757),(1522,1094498968963309715),(1524,9298167939323516395550),(1525,1288059732078313497),(1526,1067475172176052429),(1527,626472924476817990714052501698),(1529,131955221282874),(1530,1094478076094898330),(1532,1121529911972421813),(1533,1139544862318100653),(1534,8966176086144348250251),(1536,8966117537701804040339),(1537,1121529913046376658),(1538,1121529913046393045),(1539,8966117539350199099539),(1541,11843629436221727883295),(1543,1089990971155439762),(1544,15973703887),(1545,626472622208523650349258932396),(1546,8966090515553747280019),(1547,8265006121920630620221),(1548,932341339932188702),(1549,14020088505352482938909),(1550,27808651491857247890653210),(1553,4362461226),(1555,73446855664506345747865631),(1556,122407096840658888262115334),(1557,8412728729037172129949),(1558,68917073752784910211891357),(1560,851283146058317978),(1561,102816485294234),(1563,819754099772031030),(1564,1139531114798727325),(1566,133605831155925),(1568,1071977121730609294),(1569,981904030141407378),(1572,1094478076094881962),(1573,6899902026121131114550),(1575,1094478076094660755),(1577,601707171482019217629267410998),(1578,1121529913046163637),(1580,103366643761299),(1582,66498447071048940483936394),(1583,94905289007702009469853725),(1584,589326561720601409641400811574),(1585,157236269932573),(1586,999912930018713742),(1587,131956429013022),(1588,309519165923766777377276010522),(1589,626466576841461225469494444186),(1592,563003285842886721),(1594,292766965087682586),(1595,9298023808193931870364),(1598,873796744135131270),(1600,71939720181062681064857742),(1601,1008925626428825756),(1603,8191322758109472145542),(1604,128106930692230),(1606,1094498968963571890),(1607,1094498968963571893),(1608,73450582456316567458594962),(1609,8929066404873044705419),(1610,71938244391981243870298246),(1611,968374537145409671),(1613,1135039063399309484),(1614,968376734960574611),(1615,968361341193633816),(1616,73146875099734884410867846),(1617,1058467972115447947),(1618,1049460773398061206),(1619,16175194339),(1620,16175096030),(1621,75264635255000071962632344),(1622,16644964449),(1623,71032730830600308289519770),(1624,1135039063399170237),(1625,73146875099734884410867855),(1626,1053944579064422543),(1627,1080987065670254726),(1628,75264044968212307621019794),(1630,963870386017198219),(1632,134156727959730),(1633,1008906378531954727),(1634,76171219020329538498928782),(1637,1121528814340243657),(1639,1080987069697228864),(1640,131956428636239),(1641,1080987068756779072),(1642,13825917006),(1644,16107618416),(1645,15033172023),(1646,15033876576),(1648,131956429406390),(1650,8264961062281769508903),(1651,35737819144217),(1652,1491031),(1654,1058469622188712090),(1655,8633913996085943459883),(1656,1876150),(1659,16107880560),(1661,1080987068085690422),(1662,1080987069697146934),(1665,7600896314770914394139),(1666,16107962470),(1668,1008919576832778270),(1669,1080987069696950302),(1670,131955757424719),(1671,123158188138560),(1672,131956429291584),(1674,12215107614),(1675,986391134678106271),(1678,981871590655615111),(1683,113262180704314),(1686,71938244450550581296488621),(1689,65592158678835423612248220),(1690,864790096045736000),(1692,824256600088977543),(1694,1135043461848514738),(1696,123158187860032),(1697,132506721845423),(1699,1085498363892572331),(1701,123159128309824),(1703,7084391984856363483200),(1704,102816283992218),(1708,995415378779332754),(1709,5132051337498636936644635561001099),(1710,107214665932886),(1711,123159128260666),(1712,71937949244090909535092874),(1713,16108003425),(1714,138552290541665),(1722,96218677321870),(1723,1013397337601654926),(1728,1080983771161567322),(1729,1094495120471548039),(1731,1094502817254269082),(1732,132506722099376),(1733,75264598406566064974086294),(1735,7932942225441410891910),(1736,6715407572583371096198),(1737,8191322738864864575623),(1738,968370137823658119),(1740,15034073190),(1744,67103315912809767085621382),(1748,16107962574),(1749,16040853679),(1752,8929237563652003487890),(1753,986391685037899935),(1754,549707643542602090121847193734),(1755,119860592648282),(1761,1139547611231781052),(1762,123155503783960),(1763,113259899133976),(1764,9335151511563211866284),(1765,113259899002904),(1766,123159127982104),(1767,1139513522210095274),(1773,13826023521),(1774,1135028616763613340),(1775,76170628670473784838586524),(1776,73450582451812418142527634),(1778,549710667370013839713662861458),(1783,1121528814205739184),(1785,9150670557825929183400),(1788,1121528814339752105),(1789,10604142622),(1796,12765628834750780792858),(1797,14362591262),(1798,8191345281055680061597),(1801,9298276039463032750258),(1802,481920898283561007),(1804,9298140884736309698590),(1805,131951999180830),(1806,2842927),(1807,16644243480),(1809,73146875099735434166681735),(1810,123708548309145),(1814,67102135172563114608607318),(1818,15772401839),(1822,4827745858525349602308329156198534),(1823,837756402579759239),(1825,58639839069350577686372486),(1826,12482961466),(1827,129207314800782),(1832,309520072839559989372977274906),(1835,132507124932784),(1836,599230082440861468287386665094),(1839,13825351782),(1840,9335052420824926757018),(1841,123152886448207),(1842,123159127662694),(1843,15033311334),(1844,15973703839),(1845,1080977172749623354),(1846,8191178615430451511449),(1848,1085496716705767594),(1853,7932924206644854997131),(1854,8781708647058667856007),(1857,8043492070650799120522),(1858,6715326496793754263686),(1860,1013430877135913114),(1861,589328374592853540312551121064),(1866,9298276039463032807607),(1867,16644685902),(1868,16174997711),(1869,599234314308468964192217809034),(1870,15973703895),(1872,9335169527061702738093),(1874,1139540463198101692),(1875,68917073748281861346967709),(1876,56826413428426639160983694),(1879,124806650757288),(1880,8412557571359201657000),(1883,9150566931049000927325),(1885,76473229064756467697295516),(1888,1099011914909573335),(1889,9003105611335123452051),(1890,1012654900665982928595003260938),(1891,8191345281055143190685),(1892,8670969634171383144587),(1894,1090000867967975594),(1895,1094478076094898346),(1897,9335169527061367193780),(1907,76171182144862937689759914),(1909,117658348314654),(1910,136904432869548),(1911,1094495120404078731),(1914,8892402621749917139120),(1916,1026919682631098536),(1917,932345738918355079),(1921,80273610948723),(1922,1491059),(1924,133605830647955),(1928,12483190842),(1929,16175186149),(1933,16913186940),(1935,1139516821147631786),(1936,80273610948663),(1937,1585335794821455960),(1945,41875611087041695966602178139214209178),(1946,98967590600806),(1947,7084369466302363197462),(1948,463901001343295513),(1949,481935191867514911),(1950,8966144560948835467414),(1953,1139534415682797725),(1955,166037731794982),(1956,8191075032088930541703),(1957,7158160953350030549130),(1960,138555110088899),(1961,15705227370),(1963,1099011913835569335),(1968,157240296464410),(1969,14362787926),(1970,94012606742575),(1971,9298163401634934923350),(1973,698126666081722410),(1974,1094498966547316883),(1977,16242032718),(1978,136352327458880),(1979,16644964464),(1982,16644571200),(1984,684603224963620951),(1985,562999985562935327),(1986,74962293200714910062469318),(1987,932341340804661275),(1988,8966135553199758000274),(1989,123159665295446),(1990,9298140883638609731611),(1993,66497856833793073716871316),(1997,292766413452714010),(1998,35738087579677),(2000,76473745663678469447049394),(2008,1139547611231649980),(2011,131955220676705),(2012,75264044999740253321838752),(2013,75264044999740252650471581),(2014,927837190884548746),(2015,226513958740060),(2017,950361788171845811),(2018,601706869250690431258845610178),(2021,103908211154966),(2024,16644292638),(2025,563008781655957551),(2026,1135029716341719137),(2028,1121513967241756758),(2033,25841342078998),(2036,981870487519322139),(2037,1022435325195247754),(2039,190771374579741),(2040,13825261665),(2042,76473745663672971553325268),(2045,73147797450454318183530630),(2051,15369650290),(2052,6715317454404288167967),(2053,76473561169208987493032109),(2055,136355549724784),(2060,131955221332032),(2061,16644522042),(2062,13825917025),(2068,14362574876),(2074,16644833376),(2075,136354475212879),(2076,7158178974346951868550),(2077,9335147005211651268781),(2078,136355683876942),(2080,136355549462640),(2081,16912449623),(2084,981886983952621703),(2085,3375169),(2087,940910601039015841510602686524),(2088,12885614656),(2089,117660630597696),(2091,15033327712),(2095,1008928926507466816),(2097,1982678),(2098,856725236946700783730016108570),(2099,4612122917624860860447),(2100,9298276039463033053394),(2102,9335174031210683146397),(2103,76170591209462256254803999),(2104,122602056794142),(2107,914274159763382298),(2110,8855491110951476633678),(2112,1753270),(2115,1099011914909302966),(2116,91813583487023),(2117,14362796185),(2121,3948017612972643049498),(2123,117660630065216),(2125,1026919682966642856),(2131,15704416362),(2133,73450656243292862095245459),(2134,28723126332),(2135,9335151511563211907253),(2136,265738219356938269),(2137,73450656238788712510881960),(2138,1058467972115718283),(2139,557138910998504083376164716682),(2148,963869287847886903),(2149,117660697673881),(2150,75264044999738604926918859),(2152,7895909108658951888924),(2153,14966972446),(2156,14631485530),(2157,10200997912),(2158,12215058456),(2159,14362869824),(2160,13825368161),(2164,9298212957725321977899),(2165,2031858),(2167,73147797509002763210965142),(2171,16107069552),(2173,9298122867041077305433),(2175,16912449651),(2176,16913465468),(2181,15237573604870793191453),(2182,8929206034605582499975),(2183,932356186828955787),(2188,1094498968694874259),(2190,15235530959),(2191,136904567431383),(2192,122060287959235),(2194,614076899472173896322188918918),(2198,68917073721254765286408352),(2199,131955221250102),(2200,932333094467477639),(2201,114852565058373786924490781),(2207,8855279415932480438384),(2209,62568811067091976142807174),(2210,133603750527158),(2211,954879131560116373),(2213,968387730076852359),(2216,11207712815),(2219,41875550224940676663520618621694238746),(2221,12483739706),(2222,999917878961627271),(2226,12765561280206010277919),(2227,3394610782212584628246),(2230,12886392896),(2232,14631223386),(2234,15704965226),(2237,23287308348),(2238,1135039055814991951),(2239,11843291631065303212058),(2247,7932973748439779303562),(2248,132503030833198),(2251,16644915306),(2252,16175194158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577123 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18445e7810f053d 0x3b4c2f885d5026a 0xb9c0c7818d01ca 0x11c1c8805d090e) (w 0x137c3d18e9a81cb 0xb9c54185490396 0x2f7a087c05d090e 0x4401784330416)) (q (w 0x4d61738a83031e 0x1240fd85d50415 0x15a40e182bd026a 0x11c76985f10bf6) (w 0x12741738a83031a 0x126072810f00ba 0x166475483ad0425 0xae413988470ad2))) (q (q (w 0x4d615e8c59021a 0xd42fd8ea90ad1 0x7cc0f68135057a 0x121c08780e50092) (w 0x11c173805d093a 0x3966f789068093 0x82c072912120c5 0x3a842a78bfb0baa)) (q (w 0x63c023805d0092 0x2a46bb404985ce 0x12742438a1d021a 0x18c42fa8dc30b9e) (w 0x13945fa86d103da 0xb9c02485fb1d9e 0xb2024c045008e 0xc4b4405d93fa)))) (q (q (q (w 0x15ec5e140e5800e 0x18dc130854a821f 0x17ea09acfb1010e 0x37417c41b58006) (w 0x71e163812f1f62 0x874544802518c9 0xcea0f3c4c100b2 0x11fa0f6caa50cda)) (q (w 0x27920fdc0b90502 0x23345a2420b896e 0x4d609781348427 0x15742a08b6914dd) (w 0x87616c8c488433 0x2a5c10e829512f1 0x23d4425421d8b3e 0x21447238849198a))) (q (q (w 0x121c5108a488463 0x2122126c4850906 0x93442588f51442 0x214416b87d908d6) (w 0x397c24486f1090e 0x214457285d8849b 0x140c1838645125a 0x934425885105ae)) (q (w 0x121451286f10866 0x20e43ec84870912 0x3d24501424d88d6 0x414212ec0f10976) (w 0x97e02287af008a 0x1362131c0e9089d 0x12e473e4277816a 0xb5c37842838ac6))))) (q (q (q (q (w 0x12e414f429590a2 0xe4414f429d8722 0x143c1a989f6853f 0xb6600d89a8855f) (w 0x378483142f18abe 0xbce14e80070d42 0x2f8c6a882e50219 0x418c123827f0012)) (q (w 0x1c00282890a3e 0x130425982f3117a 0x22086c29d053e 0x140868d610a3e) (w 0x6cc2b380570346 0x159c02b81a30436 0xe0c560421b84fe 0xa7e4548798853b))) (q (q (w 0x2142179cb3302fd 0x170c17ac79d1fa6 0xbca17fc17f1ea6 0x3fd459943118b3e) (w 0x5fc21b8ab30d42 0x127459943138016 0xc4c26984cf02c6 0x5fc14584b3008a)) (q (w 0x1a9c5ae83788627 0xcc419a843111d6 0xc4618880050626 0x249440d82ed0e95) (w 0x63c3cd86c90e2a 0xa2c18881910316 0x388a176c17f04be 0xbb48314311800e)))) (q (q (q (w 0xc4e21388d885db 0xbb477d90b704ed 0xbb61898007000a 0x258c26e88dd0f39) (w 0x170c8148f5312fa 0x9dc0a98a2101aa 0xbb40bf825f1df6 0x1b2a12fc313021a)) (q (w 0x42c404990291502 0x13740de85c31fc6 0x382c7a9879d12c6 0x288412f817f0b86) (w 0x97e189810d05da 0x172213bc55f1821 0x43417942ed8abe 0xc7e2eb85708627))) (q (q (w 0x24189853d0a9e 0x3c4c022827f0512 0xc4e17682770abe 0x2b045e08385063d) (w 0x3c4c18984bd11b2 0x2244189c55f0016 0x43425e8110863f 0x158c660410d8722)) (q (w 0x9c1d185d504e2 0x2ec1a384bd00aa 0xe3456f433f91b2 0x11540fa812718ba) (w 0x21ac33984c708d6 0xc2404286430c92 0x2a3c003800504fe 0x236421781690822)))))) (q (q (q (q (q (w 0xcfc824825f008a 0x43405d853f078a 0x4340bf833f1126 0xc7c18985c316e6) (w 0x15c4ce821a810b 0xa7a02bc25f0ace 0x303c40b810d067e 0x137412f8085000e)) (q (w 0x2ec29f88d900ae 0x4361b0839c80af 0x2dcc1e2874f00ad 0x2ec1a3853f1782) (w 0x20a400584bd11b2 0x2ef412f80851056 0x15e12f80851056 0x97c3d98313116d))) (q (q (w 0x14fa02bc057008a 0x29dc17c40858176 0x1e414041278be6 0x91c5358f8900fa) (w 0x7d62b18ae082d3 0x86e03c8075153d 0x97e00280512285 0xa7e16182bd0359)) (q (w 0x14c2189d069157d 0x11c269431f89c2 0xcfc1998ba8867f 0xcfe13588c88667) (w 0x30c21a2d17f1361 0xd2672188f9039e 0x36a20aac0a702a9 0xc401543559616)))) (q (q (q (w 0x194c0f9834c8063 0x329c0e68ccb0aee 0x9946c188b10d42 0x2ecc281842b0bb2) (w 0xf143ec88390006 0xc65488b0869b 0x8fc3384359878a 0x2144263858506bb)) (q (w 0x10442138bef1056 0x20e4153834d06b2 0x11ac46485c50fb2 0xac13585c71ec6) (w 0x7c484d434d8b82 0x168c19d87491ce2 0x7c62af8b590b42 0x8a426e82010f71))) (q (q (w 0x164a100c5c50442 0x8043a44221907a 0x16842d1833b1e6a 0x1a842fe85050442) (w 0xd0442881f122ea 0xc203840900ca 0xd34016855f0722 0x23242e288390fb2)) (q (w 0x3d8c2e0802b054e 0x1c5a0f8c26b0b8e 0x90c0bc804f083a 0x164c42882011e6a) (w 0x45c48ba86a110ba 0x20ac77a8b3d0822 0xc5e0829d084e 0x1f640df85d10a0a))))) (q (q (q (q (w 0xac1a6802d0abe 0x10ac2e288390b82 0x23240f885c71ec6 0x7d40eb420184d6) (w 0x804738822d0412 0x2f0434d8ef50712 0xa9c00181f10856 0x23242e287d91072)) (q (w 0x3d8c1a6802d0abe 0x1704015826b0b8e 0xa745e0888483af 0x459470e869c83e3) (w 0x13c028871709ba 0xcec73889570742 0x7c432982db10e2 0x75c1d983c9077e))) (q (q (w 0xd348b8802d0abe 0x171c7b1800308d6 0x20e415385c10056 0x9ac46485c50fb2) (w 0x171c74c8f6283af 0x20ac2e28ff104d6 0x171c7b18b0b0b8a 0x75e13588c903ae)) (q (w 0xcc421083bf13c5 0x273c66c42018006 0x1714415826b03ae 0x86c45086528413) (w 0x22c43508563153e 0xf140018a4d1b06 0x16141ae8b8c8437 0x21441778bb30de2)))) (q (q (q (w 0x10ac5e08bef06c2 0xa9c104821b0822 0x3d8c3ec88391192 0x1704015826b0b8e) (w 0x1b62104c5c51056 0x8fc3dc861902b2 0x12243788585169a 0x21440ff84d308d6)) (q (w 0x22c2cb859f0d42 0x109c53a8b591162 0x3d8c00183c50412 0xa9c2e0802b0b8e) (w 0x17143ec826b1192 0x8240168b0a8413 0x170401585c71ec6 0x3364731826b1192))) (q (q (w 0x9ac2e287f703ae 0xc88e90868437 0x86c15385c71ec6 0x23242e0802b0b3e) (w 0x7c405e422184d6 0x32c35081530ac6 0x134c6ee859d182a 0x109c5659087099e)) (q (w 0x82410d8d050006 0xa9c0eb88390fb2 0x171c7b185c10056 0x1714110826b1192) (w 0x8a6238882a83e3 0x3fa486e8beb0e2d 0x1ee40af829702b2 0x1abc325862111a6))))))) (q (q (q (q (q (q (w 0x133c269846b0bba 0x8242e38f630006 0x165c2e2822110a2 0xac13588c903e2) (w 0x75c448422d8b82 0x1714116882b0b8a 0x14cc71a887c845b 0x216c19d83630742)) (q (w 0x7d44428653182a 0x14e429d91750ac6 0x171c7b18003045a 0x1f6441c81d719b2) (w 0x171411088510436 0x9ac46481f10b42 0x45d2116c5c10056 0x19c44968b6f1556))) (q (q (w 0x109c4158471098e 0x7c42cb822d0822 0x45c410d822110a2 0x171466c88c90412) (w 0x9ac2e38f630006 0x75e0eb85c10056 0x240c00b8fd30e55 0x8267c0882a83e3)) (q (w 0x350a10dc1571cd9 0x351c0d84221844e 0xba4767422d8ac2 0xc7c7738ba2847f) (w 0x1342121c1d10aca 0xa7625788e5144a 0x3b1a18fc4af11c1 0x77c268434d8926)))) (q (q (q (w 0xd6629485f483bf 0x134a1aec8cb0d1d 0x304a1afc4b3167a 0xae45428eb10512) (w 0x353c0fd43639b92 0x3dd43d741fb808a 0xdee2438e8886eb 0x11405d80b30e55)) (q (w 0xe1e15985f4870b 0x1ae21c6c4271c3d 0x1ada1cac0450b8a 0x387a1cccc1505b6) (w 0x56435a439f9616 0x18844d881390d7a 0x2bcc0db43b58c96 0x1ad412a81590536))) (q (q (w 0x3c2402e41b78962 0x17ec1ab80bd194e 0x58c32e8393008a 0xcf46c186c1076a) (w 0xe34526808b085a 0xb424486b30962 0x168c52681b70262 0x2f0c26985d9005a)) (q (w 0x1b241cf828d0a06 0x387c369838d0962 0x9561cc8bc2836f 0xa36027839502c5) (w 0x216c0b1822700b5 0x2f641d0828d0d6e 0x27dc365833b10c2 0x95417d8b031856))))) (q (q (q (q (w 0x1afc1c6855f110a 0x387c36484b1036e 0xfa41ef859084ab 0x59c65582bc851b) (w 0x31f441e82731142 0xf7c1f48a75051a 0x2c0c25886bf04aa 0x6dc2af888513ee)) (q (w 0x1b2c5b98e1f071a 0x157c442839882cf 0x1a2c4838487005a 0x12c435f86c902ce) (w 0x2dcc3654167871a 0x36c20b3c167036f 0x103435b87310b36 0x12c44a9838d0812))) (q (q (w 0x2dca12ac6b90172 0x1ae436582551802 0x371a12ac4b1071a 0x436c12a428d92b2) (w 0xbee1a38dc684ab 0x2dcc86e859b0819 0x12c407e86b70d96 0x38b21cacc9f071a)) (q (w 0xe661f7915d11f6 0xe6435c885b10dd 0x95464f8395029a 0x1ada12ac4b1071a) (w 0x53412a83b5a2ba 0x327c1c684b1072a 0xe560278dc684ab 0x141ca8d8f21b9)))) (q (q (q (w 0x9560b386cd04aa 0x190c47b8bd70ecd 0xecc36286b31476 0x2344204810301da) (w 0x1aec35e90dd0172 0xe54258838d04aa 0x10221cac1670d9a 0x170435c840d21de)) (q (w 0x9541c684b10056 0x9560fe8395193e 0x13721dac85b0769 0x12c41da8255051a) (w 0x327c0b386cd071a 0xe5464f814d072a 0xbec35b42558962 0x1b34206840900fa))) (q (q (w 0x12c41c68c9f02ce 0x1aca03ec255072a 0xe3425882c91e86 0xe3426741678d7a) (w 0x1b140458a4c84ab 0xa3643588bf0272 0x1f435a88bf0d89 0x2aa217dc86b0d76)) (q (w 0x29343a8808b144a 0x1b2443582fb078a 0x1ad41c684b10d7e 0x1b4a17dc1b700fa) (w 0x190c469830702ce 0x59e35d86bd05f6 0x1aec03e828d0d69 0xa360db84b1071a)))))) (q (q (q (q (q (w 0xb424388d30da5 0xa343218167073e 0x59e35e86bb036e 0xe342588acf1499) (w 0xa3603e86b50d7a 0xb41c8811121b9 0x59c258828d05f7 0x122417d428d836e)) (q (w 0x1b020b3c1670962 0xd04045835712d6 0x293451289fd067a 0x1acc06d86c5085a) (w 0x1f435a86bf0d92 0x59c258838d01aa 0x1aca146c28d036e 0x1af414682d702ce))) (q (q (w 0x44b20b3c1b70da6 0x121c0db802d02c6 0x1b240b38499093a 0x12c412a807d0d7e) (w 0x138c760802c80fb 0x11486e41679592 0x1bf4843407d80fa 0xa3c022859f01a6)) (q (w 0x956214802a836f 0x27b2146cc8d0055 0x2e82147cb110b12 0x45217dc3250642) (w 0x167c1514115808a 0x432a151c04511b6 0x167c37e4321808a 0x634150828f10ba)))) (q (q (q (w 0xa8c15c8a47030e 0x11416f81150642 0x10a4293821c851f 0x1142cf8dc31b92) (w 0x2b0c14782df1266 0x1144628115043b 0x94c65e8fbc822b 0x1f2147c04513d6)) (q (w 0xaa150c0950122 0x121c48942a38b2a 0x169c8574321808e 0x12c421389e2871b) (w 0xe7e1918329072b 0xa921dac8e30055 0x39401543b7815a 0xfa600190de81cb))) (q (q (w 0x1fbc37381430fd9 0x424c40643f79002 0xfe606d814308ea 0x46c40a886318c5) (w 0x12bc00180db07f2 0x18c09c43f9808e 0x190c435813708aa 0xfe45be88271362)) (q (w 0x12bc02383f707d2 0x2952031c0030966 0xd6c27a898f07ea 0x1bac37d86f302ca) (w 0xc1fb80630dd2 0x18e02384af0966 0x1c3438781430e41 0xc03181438daa))))) (q (q (q (q (w 0x50a031c047095e 0x50e02384af0006 0xfa612389ab15ed 0x1ca1fac0032101) (w 0x11c25780d507d2 0x18520a1c3f50286 0x11c0e88ecf0586 0x12bc123814300c6)) (q (w 0x1d6c506406387ea 0xfa468e80630516 0xc1fa88bd05e6 0xa6a031c047095e) (w 0x17c40f98d2d012e 0xc942fc8eaf153a 0x25e0238003043a 0x50e0bf81691ec5))) (q (q (w 0xaa0e9c1d304d9 0x90401541f3878a 0x9062c7802a843b 0xaa136c58d0055) (w 0x233401543c58b22 0x93e2bd824e87d3 0xaa1e8c57b07a1 0x169401543f58b3e)) (q (w 0xefe1df802a87ef 0xf3a1e1c3c30055 0x15ec1e943cf8af6 0xf2e1e5802a87a7) (w 0xaa1e4c3c90055 0x91c01543f98b12 0xffe2d0802a848f 0xaa125c24b0055)))) (q (q (q (w 0x27f401542498492 0x100e2bd84de8803 0x2902205c57b13b1 0x29ac015441b8af6) (w 0x10a652b802a883b 0xaa21ccaed0055 0x2b7c01544479536 0x1156254802a889b)) (q (w 0x2dc222ec8ed0055 0x2dd401544778af6 0x11fe4bf802a88f3 0xaa241ca530055) (w 0x10b40154495980a 0x12665f7802a885b 0xaa24fcb210055 0x301c01544a19802))) (q (q (w 0x129661e802a8947 0xaa253c7510055 0x15ec65044a99922 0x132e647802a8993) (w 0xaa26ac57b1775 0x315401540dd81ba 0x137e2bd8c9289af 0xaa270c57b1965)) (q (w 0x15ec21e44f598a6 0x14166c5802a887b 0xaa283cc4f0055 0x257c01545099a7a) (w 0x143e74a802a8a17 0xaa28dce130055 0x3b04015451f9b06 0x14a6546802a8a43)))))))) (q (q (q (q (q (q (q (w 0xaa297cecf0055 0x2de401545319b86 0x150e7a8802a8a6f 0x304a2a2c57b0b61) (w 0x15ec351454f8af6 0x15567ab802a8aa7 0xaa2adcbf90055 0x2f8c01545739dde)) (q (w 0x15de6c3802a8aeb 0xaa2becf3d0055 0x15ec76645819d86 0x16167d8802a8b07) (w 0xaa163c2c70055 0x2cc401545879f12 0x16367d0802a8b13 0x418a2c7c57b0c75))) (q (q (w 0x15ec87545918af6 0x16562bd85ae8b27 0x40f22ccc57b1ee5 0x3ccc015459f8af6) (w 0x168e2bd896c8b43 0xaa2d2ca0d0055 0x27bc01545a79eda 0x16be88c802a8b5b)) (q (w 0xaa2d8cbe50055 0x15ec7fd45bb9f8a 0x17462bd88688b93 0x39622e9c57b2219) (w 0x356c01545d78af6 0x1796855802a8bbb 0xaa2f3c57b13a1 0x15ec49f44db89b6)))) (q (q (q (w 0x1806784802a8bd3 0xaa041c57b0105 0xbbc015402d805a 0x1396272802a85df) (w 0xaa302c65b0055 0x41b4015406980d2 0x183681d802a8c13 0xaa308d1450055)) (q (w 0x2914015458b8b16 0x18562bd8bac8c27 0xaa30fd0b30055 0x217401546259fea) (w 0xfae1f5802a8c57 0xaa316c9670055 0x104c01544fd89fa 0x18d65fa802a8827))) (q (q (w 0x28ca134c2690055 0x44401546378af6 0xee61dc802a8223 0xaa228c4510055) (w 0x18c401545cd8b9a 0x18ee2bd8aee8c63 0xaa140c2810055 0x15ec5c9463d8d12)) (q (w 0x195e2bd8c0e8c7f 0xaa32dc8430055 0x1b44015465d94f2 0x198e418802a8cc3) (w 0xaa2e7c5cf0055 0x166c01546659282 0x19b6601802a8b37 0xaa08fc57b023d))))) (q (q (q (q (w 0x4bc015430f861e 0x896112802a825f 0xaa0f5c1eb0055 0x34c015454b8a96) (w 0x7fe0ff802a81a7 0xaa02ec05d0055 0x21c01541dd83ba 0xe001802a810f)) (q (w 0xaa0e6c1cd0055 0xfb40154497892e 0x1a06613802a87db 0xaa0dac1b50055) (w 0x15ec188423f847e 0x4d609a802a8623 0xaa109c2130055 0x2934015468397fa))) (q (q (w 0xc4e189802a8d13 0xaa0e3c1c70055 0x5a401542018402 0x82e105802a82d3) (w 0xaa1b1c57b06c5 0x6dc015416782ce 0xe361c6802a836f 0xaa031c0630055)) (q (w 0x50c0154097812e 0x164c00188bc8057 0x15ee25f840c8287 0x68c2b3856119c1) (w 0x1a3c21388c88d1f 0x140d180251246 0xfec013468f897e 0xf4401684cf004f)))) (q (q (q (w 0x4142b3800713f2 0x14c05b868f1b26 0x29d4464469b897e 0x1a6e25f80b70d36) (w 0xacc15b893306c5 0x1a6c22a8c970092 0x158405b84bf1b26 0xa921b1c68f0aca)) (q (w 0x35d42868d330bb2 0x325c12c82b70a8a 0x15841b98d9308aa 0x52c47481590d1e) (w 0xd8c25f8053016e 0xd8e4fc83d084b3 0x23221b9c2591e09 0x9641b9802d06aa))) (q (q (w 0x364c08285670ac2 0x9c3aa4259897e 0x1fcc12c8daa804f 0x89c78f824284b3) (w 0x4045ab817902f6 0xbec0e8856501fa 0x23e4201821286e7 0x30cc2b282fb09d2)) (q (w 0x90a17dc1d106e6 0xdcc5c382fb15e6 0x74612c84bf03a2 0x1147458df91191) (w 0x90e2b082271cae 0x11442981c30361 0x20c2b082271cae 0x90c4cd80690442)))))) (q (q (q (q (q (w 0x15841138e57008a 0x159c12f8e3c80d3 0x964518805912b2 0x12fc0ac8a368443) (w 0x1a40708da90487 0x312a034c0450442 0x1a412c80450b82 0x135c2a181848443)) (q (w 0x364217dc17b071a 0x25541518145056e 0x5ec0228323043e 0x88425f819705f6) (w 0x74403480fd0202 0x11d4728421f84b2 0x3c7c12089030b2e 0x44fc10f849b02f2))) (q (q (w 0x2d7c3998221032e 0x1a344a6817b002e 0x1a406a80fd0202 0x1a612c84bf03a2) (w 0x312a0e8c4bf1b41 0x3f408081d11e42 0x7cc1bb421f84b2 0x48413380888443)) (q (w 0x102404080cf07ce 0x327412585070792 0x194c040c4bf0162 0x87c12c85c50b82) (w 0x33e0e889208113 0x48610f8f050101 0x9145e8820f0581 0x33c058814d0242)))) (q (q (q (w 0x87c12c84bf0112 0x25742f581668113 0x270480381230692 0x44034825903e6) (w 0x12fc49d8953009a 0xaf41608e7b09be 0x48610f8089039e 0x54c56481971b51)) (q (w 0x24ec026806912ba 0x39ec0e782bd0582 0x12fc12c821f0112 0x21046ba800e80d3) (w 0x48461984df1592 0x1a41738e7b009a 0x87c04481cf057a 0x11d41688514809b))) (q (q (w 0x3b44a8406981be 0x25544a881748113 0x1b82090c4bf1b26 0x59e3dd87ad128a) (w 0x83e2de8e6721ed 0x177a10fc0451e09 0xcbc4d242598a72 0x1dbc0ac83f084cf)) (q (w 0xb0c16882d70eda 0x16fc7b142fb8ee6 0x6760a9819c8693 0x9b21b9c07b0789) (w 0x3eec464438d8766 0x1dcc3bf84b502a6 0x3a4549877887cf 0x2d5443d43f181aa))))) (q (q (q (q (w 0x30ac24483410ef2 0x190c213886b099e 0x1dcc3bf88d32102 0x137e25983e70e02) (w 0x4202283c4b30cf1 0x137c3c5849d1616 0x1dcc3bf85070ede 0x137e3c28af50eda)) (q (w 0x3eea28ac04705e5 0x122401645df8962 0x12c421384cf0bd7 0x3c14346d0810cf3) (w 0x25dc28188c28d1f 0x1e2a34dcaa7185a 0x133420983f11652 0x1a6c21b84330862))) (q (q (w 0x141c2af876f1f76 0x1dfc26f868f0966 0x3c141f387010ee6 0x42021f8c8c90eda) (w 0x23243bf87730bbe 0x3c1434688c88827 0x137e21390808863 0x10c4259855f0d36)) (q (w 0x57c3b9877f1192 0x12cc566415f8826 0x3f8a218c8c92102 0x42041a08b55114a) (w 0x30ac2668123023a 0x1c043b9877f0862 0x1d34259841307ce 0x1e1457a83f112c6)))) (q (q (q (w 0x137c464411d82be 0xf9e25b840682bf 0xc1a1f8c1871be5 0x16dc3c044138c0e) (w 0x1dc2be44318f12 0x12a6254828d0c02 0x1dcc266cbc11191 0xc0f98a670efe)) (q (w 0xbec4dc876e89bf 0x3ee40658de502b2 0x121c36e878b0872 0x1dd41d5877b023a) (w 0xcec23584df094e 0x1dcc214846514ce 0x14842cb81f30006 0x1a84254828d0496))) (q (q (w 0xe1c53342fb8efe 0x284c21c848517da 0xa340f98003084e 0x18ac2184387894a) (w 0x2adc5c6442983e6 0x35438084290f16 0x383423289c10dba 0x7cc001840f0116)) (q (w 0x10b41c3877b0822 0x10a63b9877f0952 0x147c4908ec905f5 0x1dcc2be8a671782) (w 0xa3412581f30006 0x8ba17dc77f0952 0x131c337810510d6 0x42427a851f0822))))))) (q (q (q (q (q (q (w 0x7cc21c82fb01aa 0x11fc235877f0952 0x28243108f60845f 0x8bc263848f0cee) (w 0x147c20883870ef6 0x42408284f50e02 0x12a40f980030ee6 0x10c2117c46b0efe)) (q (w 0x35411742fb85f6 0xe1c53d422f85f6 0x42427a851f068e 0x12a411784650852) (w 0x7cc001877f0ee6 0xbee52a8774845f 0x1dfc3b983670999 0x8bc350851f05de))) (q (q (w 0xcec1b082fa8853 0xf1419e834f07ca 0x1ec380840f0d12 0x10a449080ff00ea) (w 0x11941ab80d5007a 0xc3bf877305de 0x7045a0407b83e6 0x1dd403d87730efe)) (q (w 0x22c058830285f7 0x116c1b6857d02f6 0x131c33b8621045e 0x1dcc3bf81c10ef6) (w 0xbec03d846b0822 0x3fc38043038416 0x354450813702f6 0x2cf410583030802)))) (q (q (q (w 0x19dc310822f0006 0x1dfc0e0877b098e 0x1ec23584110ee6 0x8bc17d8a0b05f6) (w 0x2a7c2b18c6085f7 0x147c11781f30d42 0xc0e00182fb0d12 0x1e2c24388df19f5)) (q (w 0x14e430c892d1836 0x1c0436e8533150e 0x40c0e685730eda 0x116c03a89211d92) (w 0x22c28f807b08d6 0xc0c4f387750d12 0x1d60f9800305f6 0x5ec058896b0e01))) (q (q (w 0x1d4200835706e2 0x10b419e851f045e 0xc17d86890116 0x8ba03ac3030eea) (w 0x2b4a03ac0750d42 0xc0c3ba8075194e 0x17542054075845e 0x8be022834880f7)) (q (w 0x130425f85bf1f15 0x28143e142fb896a 0x12d43fe4303835a 0x13ac2b08570869f) (w 0x447c40443e589da 0x64479a81250b86 0x5ba092c18f0316 0x43243bf41e383c6))))) (q (q (q (q (w 0x13a40c885290a42 0x290c0c784ef0316 0x102e0c8818f0316 0x211420d841118e1) (w 0x34d427583390b6a 0x62c3a581251052 0x102c40d8191031e 0x10a62948cf08817)) (q (w 0x102e27784e90816 0x6440c5818f1485 0x17fc31c904a8863 0xb2c2188665046e) (w 0x63c0c8818b1a6a 0x157441d84dd0f36 0x1d2c20583e51e26 0xf960c781910316))) (q (q (w 0x124c24f8e991081 0x10c42f7893305f2 0x13bc2748191054e 0xf942768339031e) (w 0x13bc27484288673 0xce619c879b0862 0x174a1f2c0bb0621 0xce46b1440b8176)) (q (w 0x1dfa092c1251052 0x3cd409280450b8a 0x4960c8818f0316 0xe42028a2d1125) (w 0x1e460c86cf0ca2 0xf4a0c5ce0b0036 0x63e1c881110bd2 0x2c2c16682db061d)))) (q (q (q (w 0x236432884bd1fa2 0x16f470583fd00f2 0xce663381918e2e 0x101425e818b0745) (w 0x157c70581910e22 0xd94516418b8672 0x64609284bd05b6 0x32b435082730a15)) (q (w 0x2d8411a821685b7 0x14431381770302 0x11403c83230ace 0x1e3210bc3fd11b2) (w 0x260411ac7b1114e 0x114045839b0ac6 0x12f41c8811109ba 0xff446c80ad0cc6))) (q (q (w 0x12f4516818b042e 0x74c0de90a6842f 0x74e20185bd0f3a 0x1142de89810f71) (w 0x85e0c5808b042e 0x11419cc9810e55 0x85e10b839c86cb 0x1ee411a85bd0221)) (q (w 0xd941b68981008a 0xe442b3856309ba 0xff446c82170746 0x22c03c818b097a) (w 0x8d401c8338846b 0x62c02280790116 0x62e10b83fd11b2 0x2a429285c30ca5)))))) (q (q (q (q (q (w 0x15c45e40a980f2 0x1e405480bf042f 0xcc435640a98316 0x62c84582a8846b) (w 0x422c05f40a98152 0x2a420280790046 0xf3419889728153 0xc0c0d6878c8317)) (q (w 0xaa60549080835b 0x7cc181c0a91e09 0x2a468a43398552 0x261c1d88cc286cb) (w 0x97c66c84dd07a7 0xefc0c883650116 0x2a419182a9080a 0xfd447541918606))) (q (q (w 0x456c8b3917084bf 0x10c623584298766 0x75c09a81710ef5 0x10a4464915b22e2) (w 0xd9418181910862 0x2a415483fd0672 0x75c8ad41718116 0x75e79089208323)) (q (w 0x137417883d319b1 0x22c0eb801b18ca 0x101425e80a900f2 0x5c6154817106ca) (w 0x1e400d8f210a31 0x101425e8c650152 0x283c1ce43038552 0x1cb41bc4339897a)))) (q (q (q (w 0xd9625e8339073a 0xc0c1b2801b00b5 0x5c4154840507fa 0xf4410987288607) (w 0xf7c4c7805b1d06 0xd5c0d584cf02ba 0x29643a7839b0e76 0x10141fe84bd0766)) (q (w 0x194405480bd0552 0x5c418185630036 0xe8c092832300f2 0x101425e83030ac6) (w 0x32c269405b8552 0x2a402d8005017a 0x12f41fe817100f2 0x1304498405b8552))) (q (q (w 0x13445128c42817b 0x3040ab8e2509a6 0x57609280790646 0x23242858087144d) (w 0x1a841e883830956 0x5041ef839d0672 0x134c267815902a6 0x1e405383fd080a)) (q (w 0x5c6840805b0982 0x101426981410745 0x158c16c815d07fa 0x57602d84c102e2) (w 0x5fc82885c30461 0x28942438111035a 0x11ac1ef8d59079e 0x134c26781530282))))) (q (q (q (q (w 0x130403c83230722 0x16c0ae80b9008a 0x43348924171824a 0x6ae092804506da) (w 0xa7c23588f50e95 0x61400b86751216 0x25243fa81830302 0x5140278141196a)) (q (w 0x139c2af81ab073a 0x39a4555819d12c6 0x310c1ee83cf0222 0x1e4191839102e2) (w 0x2e405a80450982 0x1daa00bc05b02ba 0x130403c817f031e 0xf320a0c05b0172))) (q (q (w 0x16464a8235041a 0x130403c83230ace 0x51602d80b9016a 0x5762e182ff0f71) (w 0xf3419883e111d5 0x5720b8c0790c9e 0xdb4081811f05b6 0x5040228cad02e2)) (q (w 0x2e4260818f09ba 0x51402d891500f2 0x32dc0a080170336 0x16c05a801700f2) (w 0x33720a0c05b05da 0x3c8200bc141002e 0x101426083a30072 0x157c02d8079016e)))) (q (q (q (w 0x57617880c0828b 0x16c2608079028a 0x28ac49041458282 0x130403c80b7080a) (w 0x5742af814100b6 0x16c2608079028a 0xec466c41458282 0x5e0a280170282)) (q (w 0x51619a83610799 0xdbc0aec5c71241 0x29c7b180a300f2 0x5c60a0805b002e) (w 0x13c26080cb0291 0x29c0a28379007a 0x5c403c805b002e 0xf41b6815c807b))) (q (q (w 0x29c7b180790146 0x5e0a0805b002e 0x50401ecaeb2101 0x1014011818a8147) (w 0x75a011c0a300f2 0x443a03cc14100f2 0x5e02d80170046 0x5c03c80b72101)) (q (w 0xb200bc14100b6 0x49419d402387a2 0x1e6092890680b7 0x24aa051c1250845) (w 0x4945094141824a 0x5760928aca828b 0x4a0b8c1250865 0x4940074013824a))))))))) (q (q (q (q (q (q (q (q (w 0x260928008801f 0x2af20c5c1251781 0x494482418f824a 0x6ae09284988337) (w 0x1bfa0ebc1251765 0x494616420d824a 0x8c60928b6c8427 0x31aa11ac12513a5)) (q (w 0x49465c429f824a 0xb660928eb08553 0x15f216dc1251411 0x4947dd42ed824a) (w 0xc0e0928ef885e3 0x2cda19cc1250fa9 0x4942f2433b824a 0xdbe09289f286cb))) (q (q (w 0x3a9a1c1c1251449 0x494615439b824a 0xf36092861e8747 0x9421e7c1251399) (w 0x4945534251824a 0xf4e0928b4287a3 0x18ea0c9c1250325 0x49421a43dd824a)) (q (w 0xf86092875887bf 0x34a202c1250a95 0x4940ee40d3824a 0x6fe09281be83bb) (w 0xd7a025c1250095 0x49414e435f824a 0x108e0928b94853b 0x7b218fc125063d)))) (q (q (q (w 0x4940db41ed824a 0xcce0928332836f 0x1772214c1251f71 0x4942834431824a) (w 0x10d609284a88867 0x7021c3c125070d 0xeac3e24125824a 0xc6c18c82628383)) (q (w 0xc6c18c882284c7 0x113c7c3870688b7 0x121618d831904c6 0x1f5a247c3ab0fa1) (w 0xea43e844998b8a 0x64613581908953 0x2c2a255c98f0e0d 0xe0437144cd805a))) (q (q (w 0x35408480f90f1e 0x12643b880450f52 0x16dc3eb43818fb6 0x139e4b5870689bf) (w 0x16ec04580b90f8a 0x7cc2d68b3914ea 0x137c3f285c30f92 0xc5418c83170ad6)) (q (w 0x1f5c24c8771095e 0x13a457987de89d3 0x9cc53a44e9895e 0x7cc14685b70fca) (w 0x1f5c25784990ee2 0x1f22274c4e90d42 0x13a63eb84e90b86 0x1f5a0c7c48b031d))))) (q (q (q (q (w 0x12a2245c7c90b86 0x3efa275c7df09d2 0x190409b84a110d6 0x35448c87071142) (w 0x226454f83a508d6 0x12643b8856306d6 0x7cc00184e90fa2 0xe9627587c50916)) (q (w 0xbc02083810ea5 0x214320836d0802 0x13ac3e283a5092e 0x12643b8848b03e6) (w 0xdb445084008703 0xe0600183810abe 0xe043e284e9091d 0xe962db87e48703))) (q (q (w 0x7fc1b387d70316 0x7021b3c2ef062a 0x1f4424c8771010a 0x19020e0c1f309d2) (w 0x1dc41b381c1092e 0x1b8a0e0c3810932 0x3d4208878f1712 0x1ea42508365020e)) (q (w 0x1f4424c8771008a 0xd9e235800309d2 0x115416d84910215 0x190450380bb05da) (w 0x7cc00184990ee2 0x7041b381c10702 0x7c641814a8383 0x1a24207891901e2)))) (q (q (q (w 0x7cc0e080b905da 0x12643b880450006 0x41414041c189d2 0x7060e0848a85b7) (w 0xfd409a8bb90315 0x23dc7df806486cf 0x11ac01684490722 0xc642db87e506ce)) (q (w 0x7043e6831b062a 0x1963e8848b0fae 0xe4c1dc88d30f1d 0x1143d48319062e) (w 0x122c00184990ee2 0x199c479866b0c96 0x1fa40e087cd08b6 0xe92032c7d100ca))) (q (q (w 0xc542af802d06ce 0x17ec24587d70382 0x112218ac48b0006 0x109c345846b15f2) (w 0x1143d4831b0632 0x7043e684990ee2 0xc543f480650916 0xe063eb878f074a)) (q (w 0x9a40168b0b0a35 0x4442fd86a10722 0xc541c0824715e6 0x1dc4245800300ca) (w 0x1332032c1c10932 0x1f7c25481c10722 0x1dc42fc811100ca 0x1a840b443158932)))))) (q (q (q (q (q (w 0x12643b881c1062a 0x109c55c87d0862b 0x10343f486e30822 0x9d4306857505ca) (w 0x1ea40d280250326 0x11418a85650bf2 0x1dc413f82890916 0x2e427341a58932)) (q (w 0x122c0d282790116 0xc6418b85f90222 0x6d424c8771048e 0x29c408841a58916) (w 0xc5626f87e484eb 0x13c25541a5834a 0x7043e6831b0632 0xc5e3e281a50f1e))) (q (q (w 0x1f142b181b50915 0x35446887068703 0x1a1c334844f04c6 0x6f4320851d062e) (w 0xc641c087db092e 0x6943c7831b063a 0x15c24581c10f9a 0xc5e3e284990ee2)) (q (w 0x19a437182c92159 0x1ea405c84850112 0x1f340d2878f008a 0x122c00187c50382) (w 0x1fa2044c4990ee2 0x145c53f85390a62 0x1f7c18e83190fb6 0x42b416190b500ca)))) (q (q (q (w 0x98c333866913be 0x1143d480890e0e 0x7043e681a50f1e 0x1d4c24580030f8a) (w 0x22624c8771062e 0x6960018e35092d 0x1d4c0d280890c81 0x12643b88057062e)) (q (w 0xeb418a848b0f8a 0x1f5a032c0650fbe 0x133a032c0650b7a 0x417c86f4089805a) (w 0x1940468ec4834b 0x7062de87b8811b 0x5fc131c02d06cd 0xa9c3d58f7d0b86))) (q (q (w 0x7043dc84450722 0x19e46a042c993f6 0xe447be85c302fe 0xb243e181670f72) (w 0x7042888391054e 0xa240044167837a 0xc5600184c28593 0x68422a8feb1179)) (q (w 0xc5e16480090a1e 0xfbc0018acf1c59 0x15bc328872b0b0e 0x3dc07d80f301aa) (w 0xc5c123804501de 0x8fc16182e105ca 0x14d2079c0f70a5e 0x2bcc65782bd1962))))) (q (q (q (q (w 0x119207bc1d506e2 0x3f8a11fc3bd0cfe 0x41446043178116 0xc6e02a899c8633) (w 0x1d5218ec36b0801 0x43621c0c40907c6 0x59482143a58006 0x12d402383b9861a)) (q (w 0x3f2a1d2c003074a 0xb2444a863d0116 0x3d8c38687af048e 0x61c0c483a502fe) (w 0xc13d8003096a 0x6262528624830f 0xe9600182892101 0x36d21f1c5c70d71))) (q (q (w 0x2bc075800d000e 0x7fc548814481d7 0x11c106444583e6 0x86610c8b62841b) (w 0xf32164c27f0591 0xc30282e105ca 0xb0c06a8588889f 0x116e12385751aa2)) (q (w 0x12a104c2091015 0x16c4477404b8432 0x8661f484f5051a 0x1d414685af02f1) (w 0x16f42e2821902fe 0xb646e742198b86 0x109c82044858012 0x41c08486748917)))) (q (q (q (w 0x1147cd87bc891f 0x1e8407f871b01aa 0x336407a86f5020e 0x336487b836481eb) (w 0x131a07ac0f519ee 0x2aac24b40ff9156 0x203c07f44978982 0x14dc15240ff905e)) (q (w 0x109c7bb44998a16 0x12a633085fa8943 0x1022255c04519b1 0x19412b44df8142) (w 0x139e032864c84af 0x5b2274c0651851 0x19411d416d80ca 0x13ae03286548477))) (q (q (w 0xc9a00cc0650031 0x194237432780ca 0xe440888cd880cb 0x3ce079861288df) (w 0x1194045846b111d 0x10440f9800305da 0x45c26344ed8a3e 0x21ac307866f0192)) (q (w 0x2443b08beb0c36 0x91c05d82788193 0x2ac29f8fb6822f 0x3ec37a80c90d9a) (w 0x12ac3de84ed01aa 0x1e1428f8411105e 0xc0f98a07022e 0x2ac18c871a8157))))))) (q (q (q (q (q (q (w 0x3eda055c0030416 0x123c33a846906da 0x7cc001882f0156 0x25ac3fd40ab81ea) (w 0xe0c1f384a7067a 0x11a42328357024a 0x7cc05580030fc2 0x147c05d848a8193)) (q (w 0x22c05580c9091e 0x1c6c05c8cd88193 0x111435040c98192 0x3243448387024a) (w 0x2ae00187e10156 0x32600184a10112 0x165c42f8b4f0de9 0x41040ae825f0426))) (q (q (w 0x3241c8859d04ea 0x208425587bd0fc2 0x32600184a10156 0x36a407ac00308dd) (w 0xb41aa40c98192 0x41042668cd0822f 0x2ae05580f50ff6 0x2e431e8fcb0e35)) (q (w 0x32404580ab0176 0xe72055c4ab0f7a 0x29d2064c025003a 0xa9c0bf40f58962) (w 0x1ee132807a8427 0x1ca12fc77702fd 0x12dc34440738262 0x86e25a821a84cb)))) (q (q (q (w 0x3562031c4b500c5 0xe7c1e940238046 0xa8609882a084eb 0x13920e3c045038d) (w 0xc28243198bce 0xe1e022912486ab 0xf72109c30d0425 0x12dc110430d8642)) (q (w 0x8fe25b823e8443 0x11a20b9c4b102e5 0x12e408188ff002e 0x2374424432186da) (w 0x1ee43788ca312fa 0x3e406a80450f3a 0x12e45ed84dd006a 0xe44088817f0b86))) (q (q (w 0x39121cec4b903e6 0x382c0bf90291f3a 0x414a1cfc17f20a2 0xe44088836d0802) (w 0x13721e9c0450972 0x3104723856705fe 0x119c24983d30802 0x12e41c8811106da)) (q (w 0xe4408882fe87bb 0x168442a42ff89ba 0xf7402882ff0ac6 0x9dc05484010926) (w 0xdb4233846907a6 0xe7a054c3210972 0x2a41c88111008a 0xc8425c836d0802))))) (q (q (q (q (w 0x10e41c584288153 0x2cfc0228011090e 0xe44088800d01f2 0x1a84198832f0642) (w 0xe7401a8e470972 0x32b481a42ff8152 0xbfc256862b0717 0x391c1d0855f0d42)) (q (w 0xd41b6832f0662 0xe7400680f9167e 0xc841c881110152 0x23d43cf42ff8972) (w 0xe863c687a10f4e 0x190c35485e11529 0x8dc1d082ab0c72 0x157c13682a30b2e))) (q (q (w 0x2fb40fa88a10d42 0x3459f846b01aa 0xbfc11a81ad0642 0x114008839d06da) (w 0x3e425c83910222 0x328c35041f58152 0xd40fa805b08fe 0x3407c8b3f05fe)) (q (w 0xe4408880a9073a 0x2a600884b90642 0x7d638b898d1659 0xbfe3d98b2d0e21) (w 0xc863e18b2d0e41 0x1c1438181d318e9 0x40c06a80a9008a 0xf4e06a8b2c873b)))) (q (q (q (w 0x96429943dd873a 0x1eec496857f0ac6 0x4dc0de861906ba 0xf743c686e114e6) (w 0x2a41b68321073a 0xec06a8045035a 0x10426e42598206 0x26ca017c02f04b2)) (q (w 0x42c2020c0a903a6 0x1043c686e103a6 0x13746fd80a9008a 0x6b4054804f00a2) (w 0x23440fa4041808a 0x7042df85bd02fe 0x1040548045035a 0x5c264402f805e))) (q (q (w 0x1425c84690083 0x74e054836d001a 0x14625c805113fd 0x3e40e941f586da) (w 0x43fa017c02f03ea 0x429c87b8d0f11ea 0x7240cc859283eb 0x1140fa82c3057a)) (q (w 0x5c0028a3508d6 0x7d62ce83828333 0x100c07b82770331 0x119c528801703ea) (w 0x17a425c810906da 0x14400880a9005e 0x62c2c9402f86da 0x148c00b836f081a)))))) (q (q (q (q (q (w 0x17a40848a511212 0x2a41b680110972 0x6660e980f7805e 0x12e40a08341129d) (w 0x74c020846283a7 0x3400880050972 0x3dc01780a906da 0x2a40308199006a)) (q (w 0xbe1b6805101ee 0xdb425c803d08d1 0xd4723403d805e 0x10d48404035807a) (w 0xd435080419e0a 0xbe017803d0212 0xd62578fd51069 0x10d201ec1f308c9))) (q (q (w 0xa243a5405187da 0x170c01888148153 0x16dc432403190a2 0x115484484dc81ef) (w 0x240c2e780b514c6 0x1f0c123860301fa 0x1c820ccc613008a 0x190c4358199026e)) (q (w 0xb0c0f780d50616 0x1f0c0e585750c26 0x3541904199808a 0x91c0c682e515ee) (w 0x74e1618131008a 0x74c88082610151 0x11461187c28153 0x2a429781b909ba)))) (q (q (q (w 0x209c1dc88148153 0x200408884b9097a 0x2e420e9c131008a 0x196c64388270236) (w 0x115440a81a30006 0x190c045809311ee 0xb0c06a830b0602 0x70c0cc82b90c26)) (q (w 0xa2c144874b0da6 0x91c1c8910104fe 0x74c05480450f86 0x3bb40cc86a08153) (w 0xc01a81692202 0x5a42ea840c8007 0x240c350859b0a52 0x1c84140810101fa))) (q (q (w 0x1d2c0cc80030152 0xe880828904fe 0x240c172810115ed 0x11405780b50c7a) (w 0xb6c001411b848e 0x9fc144874b0236 0xe05487212202 0x2a608080ed0359)) (q (w 0x1f0a08dc1570539 0xc3ca80451656 0x157442387210f16 0x3cec390419984d6) (w 0x216441380030f4e 0x74e01884dd0332 0x1bec0d68f8d11b9 0x3da0fac7c30f4e))))) (q (q (q (q (w 0x1fac0fa815305e2 0xc426e81d3096a 0x114428819910b2 0x125c07240318006) (w 0x12bc28a40f7815e 0x5a20ccc4b1096a 0x22f20e9c6a10b22 0x18c07981cb0592)) (q (w 0x12bc02281d30b22 0xe320e5c1990962 0x13ac79141d38b2e 0xb3c0f285e283eb) (w 0xb7421182bc83cb 0x143212cc0ef15fa 0x1eea13bc62d010e 0x845af42cf943e))) (q (q (w 0x4a675781288043 0x194c31885c51241 0x2e9a16dc6530b7a 0x16dc0bf87e7072a) (w 0x158439986750b86 0x5dc19183290ace 0x194216ec2db0ca6 0x170c6ae8e2d062e)) (q (w 0x13742de86110ca6 0x6e42fc82db05ba 0x1f9a16dc65302ee 0x170c2db88ef072a) (w 0xb7632983230652 0x170c2de81b511dd 0x1a1216dc2db0ca6 0xb6a18bc9130926)))) (q (q (q (w 0x27e04f8c97002a 0x12fc25b85990629 0xc861d584b1097a 0xca63d880e90f19) (w 0x12dc25e90570629 0xc562588321097e 0x1b1a190cca70a35 0x27a48c7407d80fa)) (q (w 0x6fc11582ae86bb 0x2ea40ef8425084e 0x6fe18a89f70abe 0xe440df855f0231) (w 0x107c1964119862a 0xdca0dfc32b07de 0x5e428d41df8792 0x195c207422b82f6))) (q (q (w 0x10e2157c3150af6 0x10bc09a432b8d42 0xdb618a8b76865b 0xf1210ac21509b9) (w 0x101a1b7c3bf07fe 0x16741a08373802e 0xd0402d438d862a 0xc541ae8d16872b)) (q (w 0xe760c2822a86bb 0x7621dcc5470899 0x6c66c481b1045a 0x3d8a0ecc04522e9) (w 0x17da116c31504fe 0x1b1c208831508c2 0xc5487d8dc5101e 0x12e46e643dd8d8e)))))))) (q (q (q (q (q (q (w 0x9fc409852e87cf 0x26ac588855a87ff 0x2a742f883ff012e 0x40e204bc451062a) (w 0x1140b2413d827a 0xc5436186b520ce 0x1b1c36286c307c6 0x372a1eec31507ba)) (q (w 0xf9c36383dd0982 0x70e0e184dc87bb 0x5fc5d2825f1d75 0xc542c843e3862a) (w 0xcee084833a87cf 0x4bc1ffc3f5012d 0x5fc144827f0e6e 0x8e220fc3151ec6))) (q (q (w 0x113c86882d70b9a 0x1ebc3e584c300ae 0x1cdc6a880d5008a 0x3d8c123828904fe) (w 0x17dc20f90fb02fe 0xf7420a83151006 0x116c32289b08473 0x8e407790d10d42)) (q (w 0x1ebc401816908e2 0x9fc39b8d51008a 0x5fc7b182470512 0xf7420a841f21f6) (w 0x2d3211cc3150bee 0x15548688f670b2e 0x43ec11c845f01f6 0x1ebc39b8d51083e)))) (q (q (q (w 0x11413f82470512 0x17dc20a8f6302fe 0x8e61f383dd062a 0x8e440285c30411) (w 0xffc09a4209862a 0x3ec60b83008473 0x91c3d98d5101aa 0xd425d8711008a)) (q (w 0xf7618a858e8603 0xc1c321886b00dd 0x1143d786e905ae 0x1cdc6a8825f062a) (w 0x1c3440a8289027a 0x5fc3e5822d1006 0x12bc25a8047062a 0x16fc10481cb07ba))) (q (q (w 0x18a023c3150692 0x114037c1cb089e 0xc547b1817f0f96 0x664104422d895e) (w 0xf342b78d508333 0x9fc123816900c6 0x61c18a80450396 0x33a41164063895e)) (q (w 0x66403184af030e 0x11e02382090286 0x18e165809310d9 0x1ba20a8c15104b1) (w 0x354412f81879572 0x12cc02b8805027a 0x5fc7b18143008e 0x4f618a88150f96))))) (q (q (q (q (w 0x299402b844f0dd1 0xa2411688050986 0x4c40a180471006 0xc543e5817f1ec6) (w 0xa0416480be8333 0x163422f83cb2016 0x91c0a183f5076a 0x72e18a8f6302fe)) (q (w 0xc547b18fd90285 0x354407d81868413 0x20140e580030412 0x4c40238199095e) (w 0xc547b1817f048e 0x4f41f186a08333 0x4c40b484c300ae 0x5fc7ec8289045a))) (q (q (w 0x4f618a8f630286 0x72c07d81870005 0xa241168805027a 0x1ebc0cc808b0502) (w 0x11c18a8f6302fe 0x4f61f381310286 0x20aa0c3c27f0285 0x11ac43f8677098e)) (q (w 0xbcc0a18047025e 0xc540d28187079a 0xa2409e85c30262 0xc5428a814307ce) (w 0x89462141998262 0x72e18a8239076a 0x26540b284c7102d 0x21ac33781cb0006)))) (q (q (q (w 0x113c6a880d514d2 0x130c0c38057079a 0xa2409e8131008e 0xc9412382a70286) (w 0xf9c18a819902d2 0x6640b4832500de 0xf9c0a183150512 0x50c13f840480df)) (q (w 0x6661448142830f 0x114c22881eb0d41 0xfd40cc8187025e 0x3cd20c3c1430bf2) (w 0x1e720ccc14304fe 0xf0c336406380c6 0x694031813c8397 0x170c0c38035095e))) (q (q (w 0x18e03783e7027a 0x170c0a182890331 0x19bc5c690288333 0x35407d8a6910d6) (w 0x91c0cc83011aa2 0x12bc0c3803500c6 0xf9c023831500de 0x420201ac13d0126)) (q (w 0xd601a8063862a 0xd418a82fb1dd5 0x11240e985e080df 0xc5401a8e0a8127) (w 0x69451d879c827b 0x18242e1864b2052 0x131c350817f0cee 0x4bc2358451012e)))))) (q (q (q (q (q (w 0x50c023831507ea 0x170c562879c812f 0x3c8c338845b02fe 0xf340238f1b08e2) (w 0x50c1d2831504fe 0x23dc4968092825f 0x19bc338835b0596 0x11c479187f70f3a)) (q (w 0xc547a98f1b0b86 0x1a8401581690d42 0x41c418a8047025e 0xf3401a8097034a) (w 0x50c1d2831504fe 0xae09e84b500de 0x12d4015831508f9 0x12ec705402b827a))) (q (q (w 0x18c01a83150056 0x231a015c03521a6 0x9ec0154035808a 0x26c361402b862a) (w 0x205a015c02b062a 0x1145504047910e 0x4204145802a80c7 0x44ca015c143062a)) (q (w 0xac0cb406f925a 0x25e0158e348127 0x297204dc2c31659 0x2aaa097c02b163a) (w 0x3e7436e413d8056 0x25e04b84dc8287 0x61e2da90370b3d 0x17ea032c4eb00c9)))) (q (q (q (w 0x5ec14641978056 0xc5c2a1419982f2 0xc4426e41a58056 0xe8c1cd838c83a7) (w 0x406c07482ea83d7 0x124c01e88bc8413 0x36406a88650df2 0x39844c642258056)) (q (w 0x22ec2db81f310a2 0x406c112802b01aa 0x8262c981310412 0xce2112c02b14d9) (w 0x1a8423c8f850682 0x285a116c02b0abe 0x5e414642398056 0x16c401781f3010a))) (q (q (w 0xfdc1a1833884b3 0x157c151826d02f2 0x824595425f8056 0xcf483b82ee8413) (w 0x38fc530840f03ae 0x1e947c1882483af 0x3a4467426d8412 0x2ca480d427ba036)) (q (w 0x9b6104826d04f6 0x1a7c24683710655 0x7ac2f5427b8df2 0x8942db898d1056) (w 0x100401e80bb04f6 0x6940f9836505da 0x36445e802b01aa 0x4c413685930bb6))))) (q (q (q (q (w 0x4ca13dc2092036 0x75c6434133963e 0xe44099808b05da 0xac0f98131034a) (w 0x10442cb8b7e8267 0x226413281df08d6 0x1a847f5869f063a 0x1ffc0178259010a)) (q (w 0xb2c09881a50266 0x11ac2f0408583e6 0xf143508597088a 0x24b41558237051a) (w 0x2c24099c1f311fa 0x4c40d280851066 0x4cc59140858596 0x6942db82251056))) (q (q (w 0x22f404282cb0262 0x8242c9901b04f6 0x16a042c8c904da 0x12b2099c0a313ea) (w 0x73459f84170cfe 0xac0f9800d0ae6 0x119424486e0834b 0x36601580d501b2)) (q (w 0x7e2042c0851ef9 0xcb2023c799008e 0x1a840c441d7805a 0xfcc23581350d26) (w 0xfac131817f1c8a 0x349c3408d6507ea 0x3920efc08521c2 0x77c6db40b38166)))) (q (q (q (w 0x16641d490f681cb 0x1a0440041df81ca 0xee40c5813483f3 0xea43f0885f0413) (w 0x8240fc426d8d02 0x7e6016826d0f8e 0x293a136d06722f9 0x39ac0fc817f1a1a)) (q (w 0x7e60ef80e5010a 0xf620eec28903b9 0x11c41d4813122f6 0x9fc0ee917d0596) (w 0x9ee0168e6b0d42 0x200406b907d1561 0x9fc016827b03ba 0x4d206bce6b0d42))) (q (w 0x9b440041898312 0x419c1f9846b0312 0x1a8473580d702fe 0x77c072808503f2) (w 0x11a06bc0e51b02 0x170c0bf802d0412 0x20ac3e980850b7a 0x4781ae))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,36271648864107700827897895),(1,1135009922716500082),(4,98967590600839),(7,98967590600843),(9,98967590600851),(11,14161666199),(12,1860211499386290207),(16,4503207492083601522874104759304330),(17,8154442781860782784658),(19,337597330872685196375414577780280005869703),(21,223),(22,995415378846400626),(23,14698537099),(24,76171218979794941218095218),(25,8264961083723387248671),(26,113262650466358),(30,8191345281056015335538),(32,124259512303798),(33,1135043461982658740),(34,1581239),(35,4766920919889800492339812534591519),(36,1139534413333717165),(37,76473450493254742402875598),(38,118210050777247),(40,8338914727844826472562),(43,136903090692231),(45,116561924391106),(46,8154429267762761384050),(48,14362820723),(49,131956429299766),(50,123323420671525002857250841),(51,8191322755908905582739),(52,940939013525403961419945697309),(55,126035128889809106790522909),(56,15033876593),(57,981886983817388059),(58,986406528108871734),(60,1139534415615557826),(61,16443449459),(62,118207701319704),(63,8043600154838469697559),(64,7932942212246935855218),(65,16644489331),(66,136352328269855),(67,1139547609419292786),(68,68010268689595098570801266),(70,15089589791725851959306),(73,1974447),(74,963870386419859479),(75,1925166),(76,16107962550),(77,103908211154970),(78,1013412731167121555),(79,64986515114354248252702858),(81,977399330331181209),(84,9298023791699646570557),(85,1080982120619196528),(89,968387181864444018),(94,932347937941610635),(97,8634004010904221769771),(99,5111746643766496111482519551737903),(100,113813010833543),(102,10552465451750861160479),(103,7932816104309470052406),(105,9335174016363585175666),(107,539804123892523447705498296351),(108,557139214115542261926719643675),(110,9335174021861613166706),(112,2031809),(117,67102983871424687523471507),(121,842273747042017394),(122,1121520016703504534),(123,968374535870111858),(127,871582331471207838678326116464),(134,986402131606552718),(135,9298280541962477576307),(136,999901933895303246),(138,139102583791803),(139,9187559532479123144818),(140,8892344071655555342496),(141,1013430325702025369),(142,123707273224246),(143,67103463626397585247453299),(144,64986219916900675764797586),(146,8302030249098034733250),(147,76473561092630749182853276),(148,8781708636060934045864),(149,15033966671),(150,63775449080547921094746137),(151,8781704142909217562822),(153,549710365027864972912273596566),(154,1139547609688113266),(158,1925327),(159,12766097227253968789533),(160,1139532216458084546),(161,6715317440110234353695),(162,1013429227600052418),(168,106115422740637),(170,8191322748760469225625),(173,783685165141942303),(174,9187577558972931694792),(175,15101272246),(178,7084261361771176714298),(179,58032387354604975325405231),(180,8338910223695779127410),(182,255045873156951779398740230154),(183,10994736881380184383498),(184,1121520016837673154),(185,74962293218737005623214295),(186,873790146729820294),(187,873792345753075846),(188,873796743799586950),(189,124804368777350),(191,14362820694),(192,873791246241448070),(193,873793445264703622),(194,873797843311214726),(195,136354475917427),(196,76473745587108479353143410),(197,1121515618656944322),(199,5132066196407619976145230966096066),(200,1523767),(201,98967590600871),(203,238),(204,66196621597631243743182962),(205,9335137998014409965762),(206,123709756268701),(210,343044673616599911954116883166103008796786),(211,8781469930986696687784),(212,14362820711),(213,76473745555581632492617842),(214,1135012671697158205),(216,4888650044669104147354062966620335),(218,15973671026),(219,9335174016364457705586),(221,75264524673627466696622253),(223,123709488128120),(224,12885844032),(225,102815948431406),(226,1085463729074856075),(227,76473745587108477003858034),(229,1121520566727778418),(230,8670956121169920614514),(232,7932924197847889428614),(233,6863013036624194723886),(235,76473745551076932749303922),(236,15705055338),(237,1053937981860438154),(238,76473745587108477004054642),(241,10994750418568285085706),(242,114859537981668596111482906),(243,8781582524275915833503),(245,8302030246898340216989),(246,8670956122272788218050),(248,623992509044486440081238220847),(249,120410953375858),(250,1010265462141132823407605940249),(253,7932942225441410826304),(255,71032509456158976296632434),(256,1121514519011115122),(259,549710667370013839715072196760),(260,76473745627640875797987442),(261,986406525491798130),(262,1139547610023477408),(263,16107962483),(265,1135026967227383867),(266,792727004046802990),(267,117661637206151),(268,8338914716297001484391),(269,1013410532143874201),(270,102816485367922),(271,1581171),(272,70730241089747271422132338),(273,16644964558),(274,991329),(276,1008875042853593179),(277,623996740358795194363834056818),(278,5132063720829772855785838547058802),(279,14362878067),(280,1139532215182966941),(281,72846488539924877565919384),(282,76472749431397803013767362),(284,1974479),(285,4132561623150076985388),(287,986406530190000282),(288,134155586650226),(289,1121520016703365279),(291,102816619585650),(292,100617327632498),(293,102816350888050),(294,9187491980134247612481),(295,819754100241612915),(296,8080516178031825715357),(297,1013416029702013070),(298,9335174026812032729202),(299,7707625170669437038700102800842828),(300,68312389450518565513257074),(302,986376289995956359),(303,344406966280479384271048040388509100490866),(305,626472924402985976223178965106),(306,986407080079573106),(307,1117015867454496920),(308,1085498914386649202),(311,35737819275295),(314,1121520016703471816),(315,626472924366110503024628777074),(320,842273745968218226),(321,129207314800775),(322,58034269197232716896501791),(326,1017933926738837618),(327,557137702810698355130053640344),(329,1116978473857425467),(330,1134992874849968189),(334,1013430325702033561),(335,76472749431397802879500442),(336,8301854571868054609943),(337,124258908258418),(340,9187460452737296728210),(343,65894390160749132589973619),(354,549710667370013826519321886750),(355,1139534962821079154),(356,136901479989383),(358,1013431425616298014),(359,8633941019883402027051),(364,842273747646120104),(365,94018043199622),(366,8301962681904719282310),(374,986406526230118514),(375,990912328974811250),(376,9187491980682326179997),(377,1135026967227613342),(378,9297996741511022649391),(379,37782916774041237999403034),(383,8265006123018195795994),(385,98967590625448),(386,1121520017038622750),(390,626472621581239766906922287219),(391,8855450586803382140958),(393,623996741539576004203577925746),(395,9335052420823920361630),(396,66195625441946408410243206),(397,1071974922707001479),(399,1121520016971808928),(400,76171477306281111860953202),(403,36271464338121268625244184),(404,8043645209524696244251),(409,1139534415212855456),(411,1139544861915750605),(413,9335038892432046751883),(415,2031671),(418,309517351981630540618924269594),(420,14362787955),(421,8781650097514397425866),(422,9335052420824390131869),(423,1013412731167154326),(426,9187496480434736513138),(428,9335043406478376927403),(430,542282723869648829649492566154),(431,8781663610511832645774),(433,8302034752147503071347),(435,76473745654662473562210418),(436,8634076146574324023435),(438,972895730301067417),(439,1121514519010885746),(441,8191327264457946087575),(442,136353804714048),(443,70730351788228314701971594),(444,1053962173263995018),(445,1139534415481356442),(448,614085967522796818040033050774),(449,1013431426891710658),(450,968374535333167168),(451,74960558977053760920043654),(453,16644964576),(454,1013428677844263113),(455,8043262357376545972255),(458,7933054828629255053506),(460,4503229787094304829219331107840138),(462,76171477094560799264915570),(463,963875885857095836),(464,623994323982949556184922161210),(474,1139547609016713330),(475,74961333780850449789026455),(477,4206308057702352912402),(479,118211795902578),(484,118211661160562),(485,120410684416114),(487,72846599188877318785925314),(488,1013431974969450649),(489,85216513720351),(491,932341340871843987),(495,616559731316978837805251838086),(496,616561242880162815798276448391),(498,7932937721842857205875),(500,7158178972145177116786),(501,16376160370),(502,1017931725836279922),(504,9150670557825929183405),(506,139104933027954),(508,134704335839346),(513,1859699),(517,8043748803868984664179),(521,508966138500620348),(525,9298280537014675341427),(526,1017928977057505394),(532,9187491980682997547168),(534,986407080079966322),(536,626454183912765950797248815218),(537,9187491972435989242013),(542,9298280537015010918515),(543,1008925627905581208),(547,8670811988389457387634),(550,1139547610761887858),(554,842273746773524594),(555,8634058098081557733406),(558,9335133493865563725938),(566,226507784462395),(571,67103426741923787801411699),(572,1139534964968824946),(573,1080977173152276544),(575,124259646742642),(577,124259109585010),(578,76471457997162163891142791),(586,1121520566459342962),(587,7933032297433958342770),(588,76472896883735608283037810),(589,7158178969948368552070),(591,9003029041347177382002),(593,8191340768108660023410),(594,124259378307186),(596,999901933895573618),(610,37782879876059936313434141),(612,56221802904120042653270131),(613,1017933926738862194),(614,9187491978484712587378),(618,6863013045421294633075),(619,1121520564580032626),(620,932332544376094855),(621,7932942225441410867314),(622,1425454),(623,8191327264458147045523),(624,56221802904120042653343859),(625,16040878255),(627,4427745561524495286324),(628,14942272545964605792262),(632,70730425570672415227732015),(638,9335174030110500823154),(639,132506923385005),(640,36272091640008663909163026),(644,1135043460707270770),(645,1139547610090455154),(646,8855486616153982566550),(647,9298276030114566692978),(655,986407080079450226),(656,1099002568590942322),(660,1099002566443196530),(663,846779546565165170),(664,1139547610761625714),(670,9335174030109896728768),(674,76171366540235082543718515),(679,626472622134709627167352127603),(681,76473708626048742719709299),(683,1080994218401956012),(684,130307833176253),(685,1121511768487010418),(697,986406527370879090),(698,8670816494190054449266),(699,1049459124130234482),(701,972895730300870806),(704,9003065053099081228402),(705,1062978718233084019),(706,1139547609687883890),(709,579414578187675272741955616882),(711,16644751475),(712,1753203),(713,2031731),(714,74962440720620453369135219),(716,13825368142),(717,896319142465953906),(718,1013428127551529110),(721,67103463626389338171990131),(722,6899906537966760149106),(723,1017914132777820274),(724,1139547611030290645),(725,9335174029561348718773),(728,1017933924591100018),(729,1135043461982617780),(740,63777699997721508306796659),(742,1032495794575179479080858001434),(743,842273745229897842),(744,8191336271652905345139),(747,549711271832905615036749234291),(757,8302030246898272804978),(766,9298244511517399384285),(767,11585037196439035723823),(768,124255217016946),(769,1058448728715944075),(773,10552519500444350283835),(774,9335110950026084720754),(777,842273747041992818),(778,4746633558828518346236402448023667),(779,4612208489316584267836),(785,76473561110659443088392348),(786,76473745587107379573063794),(789,1139547610090717298),(791,3481903),(793,549710667369743574253500489802),(794,846779546565034098),(795,71031291804385585078034547),(796,3383611),(798,6936818045460558168178),(799,6899902032168378056819),(808,711649014735487006),(809,80273610948710),(812,3383631),(813,1053962723757801586),(814,9187464955233519591538),(815,12765628834750780817487),(816,1076463127560872050),(820,3514715),(825,3514721),(830,1085468127255666827),(833,8670956105778502656114),(837,123709823844567),(842,12215091228),(847,1116972981198831736),(848,1917155),(850,136355885326525),(856,94905289007684416478355482),(915,4503157976597392033060930657566774),(916,837749804301860922),(917,864771402066083904),(920,67103463504789951357378695),(921,927821796849270862),(922,986406529720049811),(926,1008886590141939808),(929,157236001497113),(939,1139513522210095258),(942,6715326495144419672203),(943,8191178615430451503246),(945,1071977122200412365),(946,2842689),(948,72544183234950541930258463),(1018,544759813427459538689281114246),(1027,83017490464799),(1032,990912328102273183),(1054,12483715223),(1059,15973752991),(1062,136904298913952),(1063,986407080079843475),(1075,932341340871843994),(1077,3383583),(1078,35738154688534),(1084,623994324130717167960246534278),(1087,3547201),(1088,2351169),(1089,70730351788226114403623059),(1090,1071975473000079495),(1092,3383599),(1093,981886980193509403),(1099,292766964282376230),(1111,16912924796),(1113,131956429242426),(1114,8191327264457543311495),(1116,990912328974688403),(1118,2031830),(1122,16644751542),(1123,113261912268854),(1124,2031798),(1128,968374535870169230),(1129,175930249584699),(1132,972895730905047175),(1138,1013431975439237273),(1141,1121530463741739208),(1143,963850593868234838),(1145,3481935),(1146,4612194984015327404092),(1147,3383643),(1149,968376736504201363),(1150,3416379),(1157,139103322202272),(1158,4362461222),(1159,15034073270),(1160,66499000721096071256989830),(1164,8080642278820653785222),(1166,932332544376094859),(1167,117659959279646),(1168,819735405792378934),(1169,8191327264457341853834),(1172,138552827887740),(1174,3416445),(1175,136354475982944),(1179,136353804435486),(1180,136351656951838),(1182,15973753047),(1186,37782879876059936313393181),(1189,67103315912804819283296390),(1193,8191196638075298168971),(1201,15101190319),(1202,3416411),(1205,355825057190371350),(1208,71939277553793149131014278),(1214,837755299443515453),(1216,4362330134),(1219,25841073643542),(1225,3481969),(1226,1135030266030686301),(1228,103908211286058),(1229,132507124498601),(1232,105564995961004),(1235,76171219020335035855536300),(1239,292766965087748122),(1240,175930249584669),(1242,562985691509022762),(1244,563013731270271036),(1246,8265136746105329164440),(1249,932333094467453063),(1265,8191327264458147479752),(1267,8597182656227613229262),(1269,1013416029702013078),(1272,1139513521673158810),(1275,123709555335328),(1277,131954280882240),(1281,986376289995956366),(1283,999917328870465671),(1290,7084401006900703273116),(1293,616567892230443133737568420034),(1294,136352328163480),(1297,76473745654669071034810544),(1306,824256600021844102),(1308,557140121030885110659537952794),(1313,98967590600819),(1316,623997044324487271618218393794),(1317,436899747295928380),(1331,999919527894032538),(1337,270248416054075421),(1341,123159128227894),(1342,986391685037965471),(1345,1139534414541709485),(1349,3579082731499056414746),(1351,968391031765778567),(1358,1139535512979595432),(1366,986391134678147211),(1368,563009333223759931),(1377,139104932995265),(1378,4612122917624928018491),(1386,20268277807),(1387,1067476821644869837),(1388,226505905635416),(1389,7784962898852928225354),(1395,977349845126225949),(1396,8670969634721743126733),(1401,16175161566),(1402,113261912399926),(1403,76169411027718040785748122),(1405,74961702850856956573515928),(1409,123709823844559),(1411,1076448282543308939),(1413,136904298954967),(1415,8633918497494601515146),(1416,121510397894811),(1417,70730351788226114403811475),(1421,1022417731398590602),(1426,1053937981860438159),(1429,4362330138),(1430,35738154688538),(1434,626468994619191868047584755868),(1436,1121520016971981005),(1437,1878069771875614780),(1448,1139544860908806301),(1453,562985689629827098),(1454,15772426447),(1459,999917328870269063),(1461,7933045808232840503438),(1470,119861130215514),(1473,8670969634721742938251),(1474,5132029044302060292531397067882630),(1477,1135043461982617789),(1478,1585335794821431325),(1479,183632065585222),(1483,131956429471830),(1500,1139544862318362829),(1524,9298167939323516395550),(1529,131955221282874),(1541,11843629436221727883295),(1547,8265006121920630620221),(1550,27808651491857247890653210),(1563,819754099772031030),(1564,1139531114798727325),(1569,981904030141407378),(1573,6899902026121131114550),(1583,94905289007702009469853725),(1587,131956429013022),(1588,309519165923766777377276010522),(1594,292766965087682586),(1595,9298023808193931870364),(1600,71939720181062681064857742),(1601,1008925626428825756),(1603,8191322758109472145542),(1604,128106930692230),(1611,968374537145409671),(1613,1135039063399309484),(1614,968376734960574611),(1618,1049460773398061206),(1619,16175194339),(1630,963870386017198219),(1639,1080987069697228864),(1641,1080987068756779072),(1642,13825917006),(1644,16107618416),(1645,15033172023),(1646,15033876576),(1650,8264961062281769508903),(1651,35737819144217),(1652,1491031),(1654,1058469622188712090),(1655,8633913996085943459883),(1659,16107880560),(1662,1080987069697146934),(1665,7600896314770914394139),(1668,1008919576832778270),(1669,1080987069696950302),(1672,131956429291584),(1674,12215107614),(1675,986391134678106271),(1683,113262180704314),(1692,824256600088977543),(1701,123159128309824),(1708,995415378779332754),(1711,123159128260666),(1714,138552290541665),(1738,968370137823658119),(1740,15034073190),(1748,16107962574),(1753,986391685037899935),(1773,13826023521),(1775,76170628670473784838586524),(1778,549710667370013839713662861458),(1789,10604142622),(1796,12765628834750780792858),(1797,14362591262),(1802,481920898283561007),(1804,9298140884736309698590),(1805,131951999180830),(1814,67102135172563114608607318),(1823,837756402579759239),(1839,13825351782),(1841,123152886448207),(1842,123159127662694),(1844,15973703839),(1858,6715326496793754263686),(1867,16644685902),(1870,15973703895),(1874,1139540463198101692),(1883,9150566931049000927325),(1892,8670969634171383144587),(1910,136904432869548),(1921,80273610948723),(1922,1491059),(1928,12483190842),(1933,16913186940),(1937,1585335794821455960),(1946,98967590600806),(1947,7084369466302363197462),(1948,463901001343295513),(1955,166037731794982),(1957,7158160953350030549130),(1961,15705227370),(1969,14362787926),(1970,94012606742575),(1973,698126666081722410),(1982,16644571200),(1993,66497856833793073716871316),(2017,950361788171845811),(2024,16644292638),(2025,563008781655957551),(2036,981870487519322139),(2039,190771374579741),(2052,6715317454404288167967),(2055,136355549724784),(2060,131955221332032),(2061,16644522042),(2062,13825917025),(2074,16644833376),(2076,7158178974346951868550),(2085,3375169),(2087,940910601039015841510602686524),(2091,15033327712),(2098,856725236946700783730016108570),(2103,76170591209462256254803999),(2112,1753270),(2123,117660630065216),(2131,15704416362),(2134,28723126332),(2156,14631485530),(2158,12215058456),(2159,14362869824),(2160,13825368161),(2164,9298212957725321977899),(2171,16107069552),(2181,15237573604870793191453),(2199,131955221250102),(2200,932333094467477639),(2211,954879131560116373),(2213,968387730076852359),(2216,11207712815),(2219,41875550224940676663520618621694238746),(2221,12483739706),(2222,999917878961627271),(2230,12886392896),(2232,14631223386),(2234,15704965226),(2237,23287308348),(2248,132503030833198),(2251,16644915306),(2252,16175194158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577123 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x205c01681dd20dd 0x1a8482b81a904fe 0x35c3cc882b008e 0x15042264047810a) (w 0x3374023901c81af 0x10844f14047808e 0x43a072c02b077a 0x20f417641dd8856)) (q (w 0xfd40d58a1a83bf 0x10b20fcc02b03e6 0x2ec1ef896b067a 0xbb453383570116) (w 0xac0f9813108d2 0xcf45c782ee84db 0x694350427b8922 0x77c05d828d0e66))) (q (q (w 0x1f1c0fc80b305da 0x7e440082cb07a6 0xaae3c987c70262 0x413a16bc9e70bb1) (w 0x1ccc30c81cd125a 0x22c05d846b0272 0x35468182ed007a 0xb2c596802b0262)) (q (w 0xaac0fc87931002 0x6a43e380850166 0x11c87083ab0fee 0x73606a82fe807b) (w 0x6a2155c03d20ad 0x9b2175c7d303f2 0x1fc43e980b3039a 0xbac41a82cb0262)))) (q (q (q (w 0x21402382ab1056 0x20ac0d4803d0f32 0x100c020403d807a 0x4202098c03d008e) (w 0xac26741cd80ea 0x5860b0829c8557 0xd602280350ef5 0x134214ec02b15d1)) (q (w 0x1342175c02b0706 0x64403142ef8056 0x89c2b081b085f7 0x1dd401581b1808a) (w 0xbec02281910756 0x1040ad877885ff 0x1a840ec82ff0322 0xac17d8af3008a))) (q (q (w 0x1148ad804519ba 0xdcc01581328083 0xac02d83410146 0x1140c881cc8147) (w 0x2d740204133843e 0x42040af808882b7 0x1140ad8133043e 0x4202044c02b0082)) (q (w 0x766464815b899a 0x158c4fb876303d9 0x2bec1a985fc83db 0x27dc18f890b09a2) (w 0xac2af81610232 0xac04481b082c3 0x1140c8811c8363 0x258c26e42fb8082))))) (q (q (q (q (w 0x22bc23a8c6905ff 0x57c8b881b70dba 0x64466c915b22ea 0x1040228f051192) (w 0x4cc17d80730112 0xc060c8912e836f 0x6de0db8311808a 0x4bc1af83970695)) (q (w 0x157c08c89f709a2 0x57c51c41198056 0x6443c187790eea 0x2b0c16888ae862b) (w 0x1b7467788c914e6 0x6c426e81910eda 0xbec0db80450112 0x4cc17d8073062a))) (q (q (w 0xac0448041008a 0xf5c0108c808083 0xac2b3886700b2 0x139c0be823a8043) (w 0x79c01d802080b3 0x455a010c56710ce 0x420201dc6dd01be 0x157c022821f036a)) (q (w 0x47a031c19100c6 0xac006810306e2 0xac1e384de8113 0x40e01582d681bf) (w 0xd2099c4f30409 0x18aa01ac19100c6 0x2bca031c50b1f86 0x1a440e417d8056)))) (q (q (q (w 0x6c6015840c80d3 0x101a0dac02b081d 0xac26941b78056 0xb46015846683cf) (w 0x5320a5c02b0295 0xac204414d8056 0x51e015814685af 0x1c9a0a4c02b0291)) (q (w 0xac4b842fb8056 0xc76015894a862b 0x11da195c02b140d 0xac5c1432d8056) (w 0xd0601584a28673 0x8d21a1c02b15ad 0xac14f42358056 0xd2e0158922853f))) (q (q (w 0x37921a9c02b1949 0xac64343578056 0xd960158e2c86bf 0xdda1b9c02b1bbd) (w 0xac76443778056 0xe5e0158b668707 0x15121cdc02b11c9 0xac17843a38056)) (q (w 0xe96015859485e3 0x168a1dcc02b15f5 0xac2e843c38056 0xf3601585d6878b) (w 0x254a1b4c02b06d1 0xac10343d38056 0xf5e0158632840f 0x22d21ecc02b22b9)))))) (q (q (q (q (q (w 0xac30a43dd8056 0xf8e015850c87bf 0x28e2033c02b00cd 0xac44143e78056) (w 0xf4601583d087e7 0x4421fbc02b1625 0xac39841118056 0xf8601583e087ff)) (q (w 0xb1208fc02b023d 0xac18942c58056 0x1006015875e8627 0xe62202c02b0851) (w 0xac01343998056 0xd8e0158362804f 0xe021a6c02b0699 0xac07543818056))) (q (q (w 0x101e01584a881d7 0x9da0aac02b02a9 0xac18b42778056 0x1144cd81a68057) (w 0x6f426e8561044e 0x1e417741a78372 0x89e704884880f3 0x89a18bc02d05dd)) (q (w 0xc5a113c81d1fd2 0x10dc175440982b2 0x58408c42eb93ee 0xc7c1b982cc8233) (w 0x13720b0c2f105de 0x68c26e419f833e 0x14e02984dc8347 0x76a02fc1fd00bd)))) (q (q (q (w 0x73c26e41db83fa 0xb360fe8568839f 0x1372177c56709b9 0x7f418a42118422) (w 0x10360fe89a0862b 0x1322207c4e309b9 0x7f451a441583fa 0x107e0fe84e0882f)) (q (w 0x1372211cd3909b9 0x7f42c04429992e 0x10d60fe8b24885b 0x169a21bc1fd0b49) (w 0x7f447d443983fa 0x11360fe85c8888b 0x1372227c1fd1709 0xf4c26e44518cfa))) (q (q (w 0x24e04984dc87a7 0x162a229c1fd161d 0x27c26e445b83fa 0x19e0fe8066813f) (w 0xfda0e2c1c509b9 0x2ab426e43f783fa 0xffe1ff84dc88bf 0x1372230c1fd0fe9)) (q (w 0x10c426e44639b2a 0xa3e0fe828e8863 0x13721ccc1fd0731 0x48426e44658936) (w 0x13602684dc8243 0x3aa233cc8109b9 0x8426e40eb83fa 0x7f61f284dc8043))))) (q (q (q (q (w 0x65c2b1804515e9 0x5f402281910f0a 0x5643b9820c87cb 0x38401a80410e02) (w 0xea106c191008a 0xbac010877908ea 0x1db4106878b0622 0x56408e86dd0ee6)) (q (w 0x11402081910e02 0x861f280e1006a 0x1e2c0d389450ef1 0x464561831f0eea) (w 0x3841f287830042 0x47436e87730eda 0x1040c8870102b2 0x3444010c035008a))) (q (q (w 0x8240fc802c806b 0x1060a982f08077 0x95a08cc63908d9 0x39402d41a78476) (w 0x9d202dc18b021e 0x13f406b40e583ba 0x776010901881af 0x6da0c7c331031d)) (q (w 0x63e0c5818f072a 0x63c19783610469 0x37e21780de831f 0x142c031825b0b55) (w 0x6de01682aa80c7 0x582104c1f904c5 0x46440dd41618e12 0x1d8c52441bba332)))) (q (q (q (w 0x5c13b420d8abe 0x8ee1778196846b 0x21601080851fa1 0x105a0f3c16303cd) (w 0xb3a057c0af0492 0x847be425b8042 0x3b41498c7484c7 0x2e4067891d01aa)) (q (w 0x406c45e81bd092e 0x465c2c980850322 0x8ec09e88c904c6 0x9c1bc80c884c7) (w 0x44c0a7815304ce 0x22f446c8a8f04b2 0x2d402a84d91386 0x98c00280070016))) (q (q (w 0x4f435080850b26 0x3c1403140279192 0x6443c580270d42 0x1dbc09e87831fa6) (w 0x8ec0c880210eda 0x702064c23900ab 0xf1c32941138042 0x15c2c885bd031e)) (q (w 0x324013813d005e 0x429c2de82f4829f 0x4f411d8113029e 0x1e4401581f08227) (w 0x840178113002a 0x9c06480570476 0x16f41c74113827a 0x3c4411d813d214e))))))) (q (q (q (q (q (q (w 0x16a2089cdfb0226 0xac10c414f894a 0x16c4394865303e2 0x15c11d8021005e) (w 0x4f435080270192 0x95c263402b8226 0xebc339892d031f 0x8662b686970d22)) (q (w 0x19bc35483af031d 0x22cc1d884f0831f 0x1da411d813d0056 0x4f411d802b1166) (w 0x356409a425998ce 0xf2c1da42639886 0x5e412042498492 0x15c017824902f6))) (q (q (w 0x5720bcc3f507d6 0x18ac24f80170b3a 0x5ee1fa845d0d42 0x6b417b424982f2) (w 0x109c581846b03d6 0x1f0c194853b05e6 0x1eac3de87bb04b6 0x92411d80210f1a)) (q (w 0x32409e82590226 0x43a212dc02b004e 0xc1c63a86451676 0x165c0d680730742) (w 0x2c0c475846b03d6 0x8421381bf071a 0xbcc11d80270b96 0x4f412c81130492)))) (q (q (q (w 0x96c01580270192 0x9244da87208057 0x1c1438c81bd0226 0x8412c802b0e06) (w 0x8ec09e80c9004e 0x5e40a786248057 0xae11c802a80e7 0x1e0c7e980630f15)) (q (w 0x644010876f0eda 0x1a8410780270476 0x3b40b54063827a 0x9dc48e8b07085e) (w 0x65c21c80b9019e 0x8ec0c8802100e6 0x1ce01380570056 0x1e5c05484710741))) (q (q (w 0x13c017817f11a2 0x1e643d387290b86 0x15c01580210f3a 0x1a840318073004e) (w 0x26ba064c20f027a 0x105c06a80a9046e 0x13c01a80b911a2 0x1cc06481f10056)) (q (w 0x15c09e820f0d42 0x8411d802700c6 0xb2c11488f4809f 0x3d4c78d90d90b86) (w 0xbc027817f19ee 0x8ec01080c903e2 0x18c039802700ae 0xd4107813d0d42))))) (q (q (q (q (w 0x83c0318057015e 0x8e401580270476 0x2e422682d6806b 0x3c1402b8591084e) (w 0xd401580270476 0x105c1fc815c809f 0x109c05c838d01ea 0x1204000406380ae)) (q (w 0x2ac444b86f106fe 0xb2c0de80410826 0x1e743ec87b90a76 0x3d4c67b85c31e36) (w 0x154124806302fe 0x644010804f027a 0xac01385cb0476 0x36a4013c239006a))) (q (q (w 0x1cd448c81208057 0x2e426a83cd0172 0x33a01ac02703fa 0xa7c16883c70072) (w 0x30c3c9404f8282 0x9c5f94055804e 0x1ce01381dc80c7 0x71a054c0b503a5)) (q (w 0x10ec09a40af890e 0xac01384cc8187 0x3b601382228193 0x33da089c46303a1) (w 0x5fc2e187f7075a 0x50601383008243 0x53e3dc824d1615 0x842c985bd0b22)))) (q (q (q (w 0x6b459d41798056 0x4dc07c846b0c32 0x1f0c1c285971616 0x994136810301b2) (w 0x109c0f9873503f2 0x1eb43dc85c302fe 0x9c010878d0e0a 0x170c14240d9810a)) (q (w 0x1614145817f0586 0x1224013802103f2 0x2c2c0904103810a 0xac01380850912) (w 0x9940d688068243 0x9c010842703f2 0x3640428021073e 0x484015814102f2))) (q (q (w 0x48418783048243 0x4860158179010a 0x5e6010860b0f19 0x6fe2de888b1655) (w 0xfd424e809b0be5 0x21486c821301d2 0x1cc0df80c88137 0xe7a064c121010a)) (q (w 0x6fc03180c90136 0x1cc090802b0042 0x382c2de811680c7 0x48404280630e2e) (w 0x5416e4063804e 0x9c031800b0022 0xe402f40638056 0x280c12e814708c2)))))) (q (q (q (q (q (w 0x1ce0a9848901e2 0xabc1e6802509a9 0x26e01380b900ce 0x109c05c82650999) (w 0x9c2de85c302fe 0x26e04d85908193 0x18c07680c91cbd 0x212c013802b0282)) (q (w 0x50401580ed0192 0x18e049802b80c6 0xf402381310399 0xf601381910042) (w 0xf4023c28b0edd 0x11a074c1910042 0x1db2023c1910042 0xa2c1e881910286))) (q (q (w 0x11e04280e9008e 0x3a601080271a95 0x17ac24e85030879 0xac0138b0b04ea) (w 0x43c13a40ed884e 0xf8413d81b4821f 0x7cc07c872b070a 0x1ac40d287ba81f3)) (q (w 0x23cc07c86e10216 0x4dc30c861d11fa 0x1eb43c6826d01aa 0x6443b780b30402) (w 0x1ee42de82090f86 0x18c01e80210056 0x69a07cc085004e 0x131c0f283a70832)))) (q (q (q (w 0x11c447e892d0cde 0x1ec430c886b02ce 0x1f0c07c81790652 0xac2b585bd0412) (w 0x1eb43da878d0b96 0x1ee402386bd0f66 0x2140138063007a 0xf43dc81a90042)) (q (w 0x840a7403d8042 0x157402580e481f3 0x207444583e71092 0x100c2cc85bd01f2) (w 0x12e213802b004e 0x1d4045886d01b1 0x3b401681ad04ca 0x109c02582090d16))) (q (q (w 0xac04281910042 0x1644025c03d004e 0x40c4698f1a81b3 0x190c3ce908101b2) (w 0x1ee4365874310d6 0x5fc023803d0b86 0xc7c0b180210096 0x11c01e8021010a)) (q (w 0x13f43508188808f 0x36402382f301ae 0x214015803d0096 0x11e14586b4807b) (w 0xbb414e84911c7d 0x69432880bb07c2 0x214100802b0412 0x9c0c887010166))))) (q (q (q (q (w 0x3dac0ef404b83e6 0x1a8438c828d037a 0x82439080630096 0xac01387170b7a) (w 0xf43828703010a 0xe9c02c404b8042 0x2b1455889b90832 0x1662b585110596)) (q (w 0x26e4059c4190a01 0x307403582cb158a 0x1c6422b81bd0bfe 0x1c3c70c811900b2) (w 0x82439082cb0096 0x1c0c2e587110b7a 0x9c38580210e0a 0x1c0403180470e2e))) (q (q (w 0xac042803d0322 0x58407681628097 0x3140258dfb0412 0x840158027008e) (w 0x2140c8803d0e02 0x19201ec03d1c16 0x64453d4047874e 0x89439e404b804e)) (q (w 0xf040dd801280b3 0x2e401a835f04fe 0x12c0548289004e 0xf42c9802b0082) (w 0x10402540138b22 0x105201ac593007a 0x18401380eb0172 0x186009803d006a)))) (q (q (q (w 0x107c0a680f10135 0xd40758061016a 0x4e01e80270026 0x2ee43398b8d10a1) (w 0x10440c5807b215a 0xcac468857b08b2 0x105426a841f004a 0x1ee44be86f11056)) (q (w 0x16f404d80b900ce 0xac01380210b22 0x3c142c980630026 0x3e404d4013807a) (w 0xf400985910b7a 0x4e78280630b26 0x3a5a01ac00d00bd 0x18681a80270756))) (q (q (w 0x10c2a68a1d1669 0x14842658125028a 0x840ce811b04ca 0xac009817d0d42) (w 0xfc2021c03d0172 0x15342fa82f9142a 0x1960158021058e 0x24b42db80690de1)) (q (w 0x190c3228eb70c72 0x42b44698ab10cd2 0x465c8cc81730a72 0x847be901b0526) (w 0x51421280650062 0xb418b81530d16 0xf40be86a1004e 0x18445e80430026)))))))) (q (q (q (q (q (q (q (w 0xa4c70a88c90056 0x22f4021831702a6 0x5f48cb8f7d2036 0x9c01088c900c2) (w 0xb6009803d0056 0x10e41a8fd31059 0x1860c880130399 0x12c009802703b1)) (q (w 0x7cc1aa404b80c2 0x170c6cc40618172 0x39a4653806102fe 0xac009804b004e) (w 0x119a032c02d007a 0x33c08980530346 0x12c01e817d0322 0x357a029c02b2332))) (q (q (w 0x98c3154069804e 0x329c23f862480f7 0x8241fa8197024e 0x4c13f80270042) (w 0x216025802b005a 0x8240cb8ca700f5 0xb4009802b004e 0x185c03580b28137)) (q (w 0x4642ff82ad158a 0x1fbc3fc80550d82 0x359416585cb0322 0x19403180eb0136) (w 0x12c016803d02fa 0x1a4013802b0026 0x12c14583ab01d2 0xac0be8043005a)))) (q (q (q (w 0x3ac04d806901d2 0x12c01e802700c6 0x1144007404380ca 0x3dc029400f838a) (w 0x14e0258013007a 0x1fdc3ce917b044d 0x9c029817f0b86 0x2140d6899501d2)) (q (w 0x9fc00780210086 0x12c016817d00ca 0x31a007c02b007a 0x10c03280851a4e) (w 0xac007802702fa 0x1fe408c8c5e80a7 0xeac37388010fde 0x3c06380e900a6))) (q (q (w 0x10c0328085004e 0x1e72007c02b02fa 0xb401e800f0192 0x3243dc40438096) (w 0xb40258021001e 0x38547a94053807a 0x1840d6804300a6 0x847348ca7015e)) (q (w 0x18c007804102fa 0xac016803d0096 0x131437840218026 0x3243fb881d1092) (w 0x5f401380310086 0x21400980630096 0xf400780410042 0x376a007c02b005a))))) (q (q (q (q (w 0xb7400787d3004e 0x3c008800b002a 0x3e153800b804e 0x2a008c23d0015) (w 0xb8c0054013843a 0x86170800a802b 0x2a013c1d50015 0x424005402b87d2)) (q (w 0xc6083800a805b 0x2a01ec0fb0015 0x4040054043820a 0x14e15b800a8097) (w 0x2a02ac2b30015 0x3f4005406181de 0x19615c800a80c7 0x2a034c2bd0015))) (q (q (w 0xaec005406b857e 0x26e174800a810b 0x5ba054c2c10015 0x91c00540af801e) (w 0x2ee0e1800a8167 0x2a063c1cf0015 0x92c00540c985be 0x366122800a81af)) (q (w 0x2a074c2b10015 0xb9c00540eb8392 0x3be172800a81db 0x2a078c2b50015) (w 0x107400540f785f6 0x27604e800a81f3 0x2a07dc4470015 0xce400540fd88aa)))) (q (q (q (w 0x40e1a0800a8203 0x2a082cc4b0015 0x135c00540dd81ba 0x4266d9800a820f) (w 0x2a085cc390015 0xb640054113993a 0x4661c1800a822f 0x2a090c5290015)) (q (w 0x156c00541258a5e 0x4c63ab800a824f 0x2a0a0c5750015 0xf0c0054143885a) (w 0x54e21b800a829f 0x2a0b0c4450015 0x113c00541678a1e 0x5ce1e9800a82df))) (q (q (w 0x2a0bccaf70015 0x114c005415182a2 0x62622d800a82ff 0x2a0c8c6130015) (w 0xfcc00541a58c06 0x6a6128800a834f 0x2a0d6c8110015 0xfdc00541bb8c6a)) (q (w 0x6fe134800a837b 0x5920e1c6370015 0x2a0c0054165801e 0x71e45c800a838b) (w 0x2a088c1110015 0x2a7400541c988be 0x74e1ff800a839f 0x2a0eac2810015)))))) (q (q (q (q (q (w 0x18fc00541d98c7a 0x77e53e800a83bb 0x2a0f2c6610015 0x166c00541eb8b9e) (w 0x126024800a83e3 0x2a0fcc3ed0015 0x1a0c00541fd96a2 0x5a60b4800a8403)) (q (w 0x2a08ac1150015 0x7ec005420f89b6 0x84e306800a83f7 0x2a10ec4310015) (w 0xc6400542239a2e 0x89e1cc800a844b 0x78a114c4650015 0x204005400f801e))) (q (q (w 0x136026800a8103 0x2a05ec0bd0015 0x40e400541e3869e 0x3ce079800a846f) (w 0x2a11ec34d0015 0x1214005424593e2 0x926203800a848f 0x2a001c0030015)) (q (w 0xcec00540ab8156 0x2e1ae800a8497 0x26c11e849306b1 0x8f611d8da88137) (w 0x14426583130455 0x11fc1b4405183e6 0x14840f980510b66 0x3b412340518996)))) (q (q (q (w 0x68c0f5821481db 0x8f20d1c18303de 0x16434f422b8126 0x2ec13f830280b3) (w 0x13445e423d8512 0x26e04d810a849b 0xc0a085c04d2101 0x860d4802101de)) (q (w 0x88c1398173046d 0x5a2077c1d3047a 0x153a0b9c6a10b22 0x26c43c541d381d2) (w 0x1dbc128c11d0dba 0x9065c5824084b3 0x90403240e981d2 0x25421382648483))) (q (q (w 0x109c28f425b8116 0x10f41a8832c84bb 0x109c13a8b0b0662 0x1014065820684c7) (w 0x2ce40f982ed051a 0x103c84080cb884e 0x8ac4648f05032e 0xac12e908084d3)) (q (w 0x103c15584590546 0x8ac4648f05032e 0x8ac0af8269005a 0x97417f815a84bb) (w 0x42c11588c91e0a 0x56e1b983b88217 0x2ca12ec1170151 0x22f20e9c01103a6))))) (q (q (q (q (w 0x4c4181819f013e 0x2ec04b810b03a6 0x120c0744131818e 0x42c2c980b30376) (w 0x3a609880970d42 0x42c07485930321 0x4c611e810a81d3 0x109c11f83e30835)) (q (w 0xe41388214833f 0x7bc0cf811f07be 0x36413981170092 0x64414480690152) (w 0x67e024825c81b3 0x67c0ddc2630b21 0xa24098819101b2 0x8ec085822b01d2))) (q (q (w 0x9841db40d9812e 0x362074c04504f2 0x108c22040d98126 0x10a419783350686) (w 0xc475282290aae 0x14c05d80970216 0x2ee11580d901e2 0x5a40cb8211013d)) (q (w 0x1a8408580bb0b26 0x36402980c7012e 0x14c2c9816680a7 0x24c04b86a10216) (w 0x5d40c080e880a7 0x180410e88bd0852 0x164c059812501e6 0x42c02980d90d42)))) (q (q (q (w 0x120c1204093812e 0x42c04985930166 0x14e02980970d42 0x9fc52140938262) (w 0x194a04fc2890092 0x98a018c031005a 0x16f421480310476 0x42c115809f0b22)) (q (w 0x492018c05301b2 0xa2c0f340bb8346 0x2ec0e48169084e 0x142c079860105fa) (w 0x1140188125020e 0x8ac06c80970d42 0xc6049810b00a6 0xf40b1884d0b21))) (q (q (w 0x2cc14580d9008a 0xc4085822b00a6 0x45c17f80490376 0xa2411580310166) (w 0x934018c10b00a6 0x3bc04b81728093 0x42c018804d0092 0x1262388ad88063)) (q (w 0x3d8c494816516f9 0xdc40138582809b 0x1f61d4807c80a7 0x962049c41107ad) (w 0x326a04bc11d1816 0x9c029806903ee 0x398a013c101005a 0x14e87b85990b7a))))))) (q (q (q (q (q (q (w 0x57205dc0450381 0x109c13f83dd0746 0x27c13180271e06 0x14c2c9803102c2) (w 0x65a029c5911e0a 0x14c04fc031059a 0x31e21e8b0a80a7 0x366213856d09f6)) (q (w 0x2b5200ac0150b55 0x35432182451112 0x9fc59583091e6a 0x2ec2de80e98512) (w 0x412a077c0311e0a 0x21fc33b80470032 0x2144415828b0d96 0x16642de873f106e))) (q (q (w 0x3942c840198176 0x3c1401880ef0032 0x1044024401980a6 0xd6c1c983d70cb2) (w 0x37ec00c8592808f 0x2024c13d0033 0x3c8c1d786cb0832 0x3642b6882b0516)) (q (w 0x3a4428853b121a 0x9ac43f86770d32 0x194c017881d0b96 0x2ec425805702c2) (w 0x16f40188049214e 0x8e42c880191e0a 0x66fd85930032 0x76a00cc17703b9)))) (q (q (q (w 0x5fc0ee824f031a 0x64058814c8093 0x40e1803100be 0x2ee2e0810480a7) (w 0x2e448e816103a1 0x39602b80d98062 0x407285bf172d 0x23ba072cf051b52)) (q (w 0x18c0e880e98b7e 0x3c1402b80e50096 0x15e2c980011b52 0x16e04d849100b5) (w 0x2c402fc05f0299 0x3961a4800d801a 0x6600081c30031 0x15e2077c17d00ad))) (q (q (w 0x13c0d985ed06a6 0x9ac05c88d11222 0x5bc112824b0b22 0x13e0008031037a) (w 0x5340a38c83044d 0x13c00280b507be 0x6f478280570136 0x13e000803101de)) (q (w 0x48c0b5828b030d 0x51c01c8225035a 0x9ac05c88d1019e 0x9cc111409b837a) (w 0x47c0a7803f029a 0x26e0de809b07be 0x16c0108f930351 0x269a010c2890592))))) (q (q (q (q (w 0xa9450e83530366 0x451c01082670886 0xef400880d102d6 0x5fc0a68147044e) (w 0x1405a837707be 0xc40de804f0136 0x3bc78280570002 0x13e05c83cc8043)) (q (w 0x53400f82af0b21 0xd4027405b816a 0x44688031006b 0x26e2c88f050042) (w 0x8404d800700b5 0x1a2010c0011e0a 0x8e402b405b83b6 0x2dac1c040218042))) (q (q (w 0xf141d285530be6 0x9413c801100aa 0x12c0678043055e 0x4605c806304d6) (w 0x184008828b02d5 0x33c02183c50296 0x2e4031826b0096 0xd1442840118002)) (q (w 0x1664853881d0de2 0x444ca81c10b7a 0x84021806101aa 0x16440778f050002) (w 0x405d80208023 0x442af80010636 0x102c0e8402580ae 0x18c021804b004a)))) (q (q (q (w 0x9600880010042 0x94782821701d1 0x8402580630022 0xdc0ee40118002) (w 0x4610f80108043 0x62010c0210091 0x40e3810103a2 0x5f40138364804b)) (q (w 0x121c02980b9109e 0x41f78145004a 0xd24012c01119da 0x2a47a5805e804f) (w 0x940448027046e 0x2342012c0010062 0x40188053006a 0x211a012c0250b22))) (q (q (w 0x4400080250ac6 0x2144cc876e804b 0xc400a824f0b82 0xaaa00ac1dd0372) (w 0xf3c281840d1446 0xc42138197002a 0x77407580830022 0x56018802502de)) (q (w 0x9e01882cd1d39 0x98a01ac427018d 0x109c0878011004e 0x20c00a80250022) (w 0xc400080e50692 0xe41bd804e802b 0x234400680b9063a 0x6c46448034801b)))))) (q (q (q (q (q (w 0x342c980b9084e 0x400880150b22 0x364000400d8062 0x360068f050b22) (w 0x20c00ac42707b1 0x4400080b7029a 0x1642012c349001a 0x2d40a68015802a)) (q (w 0xabc6768144804f 0x5340088031044e 0x1c002858f0002 0x9c05a814d003e) (w 0x4008800d004a 0x287463b805a806b 0x89c1578279061a 0x7c0f18007000a))) (q (q (w 0x163c05a814d003a 0x340128027006a 0x1e00880010062 0x55c0a380a70691) (w 0x4400080070436 0x64089822e800f 0x94c00d8159008a 0x36008800113d6)) (q (w 0x94c4f580b10041 0x440008031008a 0x1dc0bf4019801a 0x3400c80c1197a) (w 0x94c00d80450062 0x36008800113d6 0x40068155045d 0x12c7814007800e)))) (q (q (q (w 0x36000800700c6 0x3c1405a80150295 0x360088001001a 0x4ec1b180f50b21) (w 0x10c0318011001a 0x62c98001000e 0x25466789811a15 0x54a003c0010076)) (q (w 0x92401d82c9017e 0x3600080310426 0x49c2938b1100d5 0x73c14d85f10026) (w 0x9541fa8087026a 0x1c21f819a8023 0x4006803b0022 0x1c19b8170800f))) (q (q (w 0xfd4006803b0022 0x3646480078002 0x4dc04580d503a9 0x442008c0010272) (w 0x4006817d13f6 0x21ac0088fd08027 0x4c1848643002b 0x2432003c007001a)) (q (w 0x190c43580cd19ca 0xc48b68d0b0612 0x3cda006c0010156 0x1c143b786bd0122) (w 0x42040be800c8027 0x1dbc1508f36801b 0x190a00cc0310e0a 0x45c41d986dd2216))))) (q (q (q (q (w 0x96c07a811d04a2 0x42044c0808b0542 0x1c00088c9115e 0x1e68a800d0032) (w 0x42006c3a90155 0x5f480c40199102 0x7e1d68110803b 0x64000817d0e36)) (q (w 0xc2003c007003a 0xea401940138026 0x8600082090156 0xbb411081a70eb9) (w 0x23240108cd4804b 0x13dc4c340218026 0x2b6c0da402792d6 0x11c1eb833d0822))) (q (q (w 0x11c41ad80270116 0x339c03a878122e2 0x45d44578cdd21ba 0x8466a80010062) (w 0x868408013000e 0x9e00082091a15 0x1b52006c0010019 0xb401e82c515ce)) (q (w 0xeea012c1f3004a 0x3c8c832844900da 0x943878be908ae 0x192447b8673074e) (w 0x9c39083090c86 0x1c4c00380011272 0x8400987110e16 0xc2009c021123e)))) (q (q (q (w 0x40243bc402184de 0x40108075023a 0x3454840801322da 0x11ec1048f7c8027) (w 0x1ecc86f80258002 0x435080dc8067 0x190c1848032806b 0xce009801110d6)) (q (w 0x382c01980271fa1 0x11c432f40278066 0x3e414683b30f62 0x1eec35081110166) (w 0x9c00180070f66 0x4430c89650002 0x437c00980190026 0x4443586430612))) (q (q (w 0x3408840338026 0x1d94224400d8002 0xecc3878be908ae 0x65c65380f9051a) (w 0x1c4400681110166 0xcc3828e0b0002 0x1e0098007004e 0x3f40a981a10325)) (q (w 0x5141fe8321038a 0x120c011868b1616 0x329c0df80f9051a 0x2cc01881970492) (w 0x7c055400d8002 0x4c00fc001001a 0x6486f8007800e 0x1e0038e0b0026))))))))) (q (q (q (q (q (q (q (w 0x13f45dc81710269 0x372009c00107ea 0x8e00082131dda 0x10c1118f4b03a9) (w 0x1422013c0010166 0x3f40d086a10932 0xce05980b903f6 0xde00e800d013d)) (q (w 0x6fc0b4804302f1 0x40640208013194e 0x40598847006e 0x740199096806f) (w 0x45b46a580370f82 0x2a00ec0070002 0xbb408c80b705b6 0x2e02181f30102))) (q (q (w 0x10c08485730441 0x400590808067 0x13344874037800e 0x232484080370002) (w 0x65c01882cd006f 0x15dc2ac82328073 0x6fc0218b0b0066 0xdc01c9081032e)) (q (w 0xde4878001000e 0xcfc03a4039918a 0xde01b80010072 0x420401cc0010999) (w 0xde4648037121e 0x10d40d689bd0291 0x77c07d81e9007e 0xc402180270446)))) (q (q (q (w 0x401b80b3000e 0x91c4448f468077 0xc240ca81a10c86 0x2e4033831d01fa) (w 0x84c05981a50062 0x8c1c5403d8002 0x6bc24c4047806e 0x1c05c80fd0d42)) (q (w 0x12600080370166 0x12480783a9125d 0xdc0888047006a 0x305c2e640478002) (w 0x13e1d486ed102e 0x35403083090c8a 0x2cc05c80ab03aa 0x14e00080030222))) (q (q (w 0x1924339804f01fd 0x35403083090c8a 0xc08880b303aa 0xec02380530002) (w 0x13e003801d006e 0xb0c0258f650321 0x13c05a81d91636 0x1c023805302d2)) (q (w 0xc40008037003a 0x1a9423040478076 0x77c0ea8005007e 0x37402180270446) (w 0x1a840f2812102d2 0xc40be81970092 0x401b80b3000e 0x14242ea834a800b))))) (q (q (q (q (w 0x5d435081f10242 0x2e40bf80fd00c6 0x40598031041e 0x5a46538196807f) (w 0x1c0be803f0076 0x401b8047000a 0x4940d080ec8077 0x5a405a852d01fa)) (q (w 0x8c01e8027070e 0x40f280b3034a 0x740038197059a 0x3f2011c031006e) (w 0xc405c803da2a2 0x2c6c01e40478002 0x694013804702d2 0x9e00080310166))) (q (q (w 0x7a4039826105f9 0x2cc11181df037a 0xf601380310002 0xfc01e86a102d1) (w 0x1c0008023004e 0x7601d8037003a 0x5a4021819d02f1 0x140cb8ca7037e)) (q (w 0xdc0598007001a 0x1600e803b0002 0x4448b64007827a 0x7600080050722) (w 0x11ac23981fd0d29 0x161411886228047 0x45c40118a4b0586 0x1044215801d19ba)))) (q (q (q (w 0x148400b817b04ee 0xe4408883f50c56 0x1c3508479000a 0xe4408888c90002) (w 0x4ba013c001000a 0xd9c31581ab07f6 0xde000855f0a7a 0xa3412f83970055)) (q (w 0xdc116802f03e6 0x401386a103f2 0x4448408007000a 0x9e00080050722) (w 0xdac081828310f1 0x9c2b1802f0002 0x82c086403b800a 0xd5c015818b068e))) (q (q (w 0x4440f981f9051a 0xf601780010722 0x44401d86a12102 0xee00080050722) (w 0xa0c0c281810251 0xbc1b584ff0206 0x83201fc0010abe 0xfc35081cb007a)) (q (w 0x9c00280010076 0x44467390dc8077 0x80a01fc0010722 0x22242b68629001e) (w 0x190c27980e709d2 0x1a64184890d1656 0x244392878110fe 0x260403f90dd011e)))))) (q (q (q (q (q (w 0x144401d83910222 0x7400080ab000a 0xe440888d150062 0x2432023c001000a) (w 0x191c4c9856d09e6 0x339c3c0853b0612 0x4448ba88af21ba 0xc400080050722)) (q (w 0x420405580471a2a 0x141c88111003a 0x81a023c0270002 0x1261df836f0842) (w 0x2bc23882d50bc5 0x474101877b001e 0x190c36e86291112 0xc2407380db09d2))) (q (q (w 0x21fc35787251656 0xc42888981011e 0xfc8b890dd115e 0x44400e80270076) (w 0x3e00080050722 0x1b7408e81f50ef5 0x1c9407380db011a 0x19dc4c08b2b0efa)) (q (w 0x3c524837d10fe 0x22bc86e9171007e 0x74023803b004e 0x141c881110092) (w 0xe440888d150002 0x44484080050002 0x232400080050722 0x400283910222)))) (q (q (q (w 0x9e26c816e801f 0xbe0188043005e 0x2a2c06a891d004d 0x45c42088cdd0046) (w 0xbc03d817b04ee 0x18ac0a183b3002e 0xe44088803107ea 0x8e00082390d42)) (q (w 0x8e41c881110131 0x23d2013c001000a 0x104585829508d6 0x22bc84085c5004e) (w 0x8e466c801d0046 0x4440039175001e 0xbe00080050722 0x1b74322846b00dd))) (q (q (w 0x9c08e82591616 0x22bc66c9175005e 0x8e400e80232102 0x141c88111000e) (w 0x444464800f0002 0x1600080050722 0x7e2003c07d0d81 0xd5c742805d0a56)) (q (w 0x114132851f03fe 0x3e00081f3000a 0x2aa00ecf390061 0x8e000817d1a12) (w 0x3994011801d000d 0x33f4000817d0156 0x4204002817d008a 0x6da003c005008a))))) (q (q (q (q (w 0x1c49e8427001e 0x1402288c90002 0x1e00280452102 0x7cc29085d506ad) (w 0x12007c1f9008a 0x3c01c401d8256 0x42043508001000a 0x1c0028045003a)) (q (w 0x2324002804519aa 0x9da003c005008a 0x18ac1c480170552 0x3242c28531007a) (w 0x158c35081f90abe 0x40028115032e 0x3e003800501c2 0x1c11c80450131))) (q (q (w 0x4b440e4017800a 0xf41ab87170de2 0x43740af85c503f2 0x5c2199081115e) (w 0x4f4350800f008a 0x5e00280070002 0x109c1ab813f0ef1 0x1c0400081f9007a)) (q (w 0x14022811d0dba 0x747f786dc803b 0x1de41d8877b023a 0x1e2c3c29081007a) (w 0x4f435080170e02 0x1c00280450472 0x1402288c9001e 0x2c5ae8316800f)))) (q (q (q (w 0x2e002800102b2 0xc402181ed051d 0x3e0ad800502b2 0x337400280452039) (w 0x2aa00bc005008a 0x8e466d80010762 0x140229081002e 0xcc0648050802f)) (q (w 0x62200ec0450002 0x27ac1298cbd0036 0x1402280010062 0x11412190808037) (w 0x7418b4023800a 0x76350800102b2 0x2f4199914b0739 0x4089800b003a))) (q (q (w 0x2e011800502b2 0x6e00d804302b5 0x56408a8151001d 0x6c011800b000a) (w 0x564005811502a2 0x1c00b8023000a 0x2ac11c88c68017 0x114000877b0762)) (q (w 0x114840800b000a 0x1d4204400f800a 0x1c00780010016 0x3da00bc005008a) (w 0x44c00b83912296 0x3c0ac800b008a 0x1148408007000a 0x15242984005800a))))))) (q (q (q (q (q (w 0xa4404380d3039e 0x12003c0050002 0x4640cc400b8516 0x1432e81f301be) (w 0x2c007d0810002 0x334a00dc8c9002f 0xb0c00a86430616 0xa1c13e80090282)) (q (w 0x804124817d00b2 0x400b801b0222 0x10bc8404009800a 0x140008255000e) (w 0x403880aa802b 0x23240048015009a 0xe4400c8cce8013 0xe4468580010222))) (q (q (w 0x5f400080090222 0x400382548013 0x56010916c800f 0x47436e80db16b5) (w 0x45b400a87790f16 0x1421d800f000e 0xb5a003c8c90012 0x400283c90142)) (q (w 0x1e0038d148013 0xb0c045886d2031 0x6e40ca812501fa 0x18743178203040a) (w 0x3e08883910022 0x5f470d80310002 0x1e00080070222 0x5e00080150399)))) (q (q (q (w 0x1ec217823503ad 0x4285862b01ae 0x2224099401b800a 0x11c429d8219031e) (w 0x43c2801b0f16 0xc43bc877d0b96 0xdc0eb401d8f02 0x428580d700f6)) (q (w 0x13e2010c007000a 0xb4c071851302da 0xf542f0844b0892 0x3c8c193825707b6) (w 0x19dc33d86af09f6 0x15c4014833d0cd6 0x1544490831510fe 0x157c051888506fa))) (q (q (w 0x125461b81e1203a 0x33a421780090532 0x843c584712102 0x1a843c08107003a) (w 0x1dbc3bd87830ef2 0xc400b80150efa 0x172c0038005018a 0x264648d150002)) (q (w 0x1f042dc80250f5d 0x408883910f66 0x1c0048019006a 0x4059865a802b) (w 0x5c1848374802f 0x4443586430016 0x760058008802f 0xd6c23880ad0125))))) (q (q (q (q (w 0x1eec3d883751e46 0x5c00e80190f66 0x21ac33780150006 0x44400380050022) (w 0x3f42001c0010012 0xe00480030016 0x2600280010185 0x6a008c02d0195)) (q (w 0x23240098009090e 0x2600180070d42 0x197414680110055 0xc8408001000a) (w 0x25a003c0070d42 0x45b4003917104de 0x232401880090006 0x400780079a2a))) (q (q (w 0x3445e40098062 0x408883910012 0x2600180070016 0x40888391003d) (w 0xc003800b126e 0x8e448740038012 0xe6c03c40078132 0x14001800702ae)) (q (w 0x46c18b90808013 0xc00381570002 0x18417e400b800a 0x60c0c280a900ca) (w 0x44c405e802b02ee 0x27400080090016 0x14001800702ae 0x3441b688bc800f)))) (q (q (w 0xe1c0f581f10802 0x754145804b00c6 0x40018007014a 0xa5c0024001800a) (w 0x402288c90002 0x2001c3250003 0x3e43b940058646 0xc00285bd0b8a)) (w 0x87d90002 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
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
  intro h6 h7 h8 h16 h24 h59 h92 h95 h115 h125 h128 h136
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u7 := negOk (f:=f) (i:=7) (fun eq => h7 ((cell (p:=z) (x:=6) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := negOk (f:=f) (i:=136) (fun eq => h136 ((endpointIff z 7 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u4 := (R (R (R (R u8 (R (R Z374 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u40 := (R (R (R (R u8 (R (R Z377 u6 6) u7 7) 8) u16 16) u24 24) u136 136)
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u36 := (R u40 (R u34 (R u4 Z1812 4) 34) 40)
  have u104 := (R u40 Z2011 40)
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u68 := (R u4 Z141 4)
  have good : Claims4 f s2577123 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4113,(R u1 Z11 1),(R u1 Z11 1)⟩,(R (R (R Z1151 u24 24) u31 31) u55 55),Z2207,Z3325⟩,⟨Z455,(R u92 Z1425 92),Z2348,Z3801⟩,⟨Z658,(R (R (R (R Z1627 u16 16) u24 24) u28 28) u31 31),(R Z2671 u36 36),Z3964⟩,⟨(R u82 Z901 82),(R u40 (R u34 Z1917 34) 40),Z2922,(R Z4044 u115 115)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4129,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1212,Z2252,Z3467⟩,⟨Z542,(R u92 Z1444 92),Z2375,Z3857⟩,⟨Z709,(R u98 (R u65 Z1692 65) 98),Z2729,Z3980⟩,⟨Z951,(R Z2008 u104 104),Z2994,Z4061⟩⟩,⟨⟨⟨Z244,Z4148,Z244,Z244⟩,Z1268,Z2273,Z3613⟩,⟨Z562,(R (R Z1499 u95 95) u125 125),(R u127 Z2428 127),Z3928⟩,⟨Z755,Z1777,Z2781,(R Z4006 u115 115)⟩,⟨Z1048,Z2094,(R u63 (R u59 Z3031 59) 63),Z4077⟩⟩,⟨⟨⟨(R Z350 u72 72),Z4165,(R Z350 u72 72),(R Z350 u72 72)⟩,(R u92 (R u82 Z1325 82) 92),Z2320,Z3726⟩,⟨Z630,Z1532,(R u34 (R u18 Z2551 18) 34),Z3946⟩,⟨Z822,Z1880,(R u127 Z2841 127),(R Z4028 u115 115)⟩,⟨Z1076,(R u98 Z2151 98),(R (R Z3200 u61 61) u64 64),Z4096⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4117,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1158,(R Z2219 u123 123),Z3337⟩,⟨(R Z511 u66 66),(R u92 Z1429 92),Z2359,Z3809⟩,⟨Z664,(R (R (R (R (R Z1631 u16 16) u24 24) u28 28) u31 31) u64 64),Z2693,Z3968⟩,⟨(R u82 Z907 82),(R u98 Z1948 98),Z2948,Z4048⟩⟩,⟨⟨⟨Z194,Z4134,Z194,Z194⟩,Z1223,Z2256,Z3524⟩,⟨Z546,(R (R Z1469 u31 31) u61 61),Z2379,Z3873⟩,⟨Z720,(R u98 Z1730 98),Z2736,Z3986⟩,⟨Z970,(R u40 Z2019 40),Z3003,Z4065⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u72 72),(R Z4153 u115 115),(R (R Z295 u66 66) u72 72),(R (R Z295 u66 66) u72 72)⟩,Z1277,(R (R Z2297 u47 47) u61 61),Z3618⟩,⟨(R (R Z588 u16 16) u28 28),Z1503,Z2462,Z3933⟩,⟨(R Z774 u95 95),(R Z1795 u115 115),Z2788,Z4014⟩,⟨Z1057,Z2106,(R u59 Z3042 59),Z4081⟩⟩,⟨⟨(R u1 Z420 1),(R u82 Z1332 82),(R Z2328 u125 125),Z3739⟩,⟨Z634,Z1536,(R u98 (R u82 Z2577 82) 98),Z3950⟩,⟨(R Z828 u72 72),Z1887,(R Z2855 u115 115),Z4032⟩,⟨(R u82 Z1107 82),(R u98 Z2160 98),Z3221,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4121,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1168,Z2223,Z3452⟩,⟨Z518,(R u92 Z1436 92),Z2364,Z3827⟩,⟨Z668,(R u92 Z1649 92),Z2700,Z3972⟩,⟨(R u82 Z914 82),Z1958,(R (R Z2961 u123 123) u125 125),Z4052⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4138,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1232 u72 72),Z2261,Z3542⟩,⟨Z551,Z1478,(R u127 Z2414 127),Z3881⟩,⟨Z724,(R u98 Z1736 98),(R Z2748 u125 125),Z3993⟩,⟨(R u82 Z1000 82),(R u40 (R u8 Z2031 8) 40),Z3016,Z4069⟩⟩,⟨⟨⟨Z342,(R Z4157 u115 115),Z342,Z342⟩,Z1286,Z2303,Z3633⟩,⟨(R u92 Z610 92),Z1510,(R (R Z2485 u104 104) u128 128),Z3938⟩,⟨Z806,(R u98 Z1828 98),Z2795,Z4019⟩,⟨Z1064,Z2115,Z3111,Z4085⟩⟩,⟨⟨(R u65 Z440 65),(R u92 Z1369 92),Z2332,Z3759⟩,⟨Z648,Z1541,(R u59 Z2596 59),(R Z3955 u115 115)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1898,(R (R Z2906 u104 104) u128 128),Z4036⟩,⟨(R u82 Z1114 82),(R u59 Z2173 59),(R (R Z3225 u125 125) u128 128),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4125,(R u1 Z102 1),(R u1 Z102 1)⟩,(R Z1179 u95 95),Z2236,Z3462⟩,⟨Z530,(R u92 Z1440 92),Z2369,Z3832⟩,⟨(R Z694 u16 16),(R u34 (R u1 Z1666 1) 34),(R (R Z2722 u55 55) u61 61),Z3976⟩,⟨Z935,Z2003,Z2966,Z4056⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4142 u115 115),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1236,Z2267,Z3589⟩,⟨Z557,(R (R Z1495 u95 95) u125 125),(R u127 Z2422 127),Z3923⟩,⟨(R (R (R (R Z749 u7 7) u16 16) u31 31) u47 47),(R u98 Z1742 98),Z2753,Z3997⟩,⟨Z1023,Z2077,(R u63 (R u59 Z3024 59) 63),(R Z4073 u115 115)⟩⟩,⟨⟨⟨Z346,Z4161,Z346,Z346⟩,(R u92 (R u82 Z1316 82) 92),Z2309,Z3680⟩,⟨Z621,Z1527,Z2499,Z3942⟩,⟨Z813,Z1854,Z2804,Z4023⟩,⟨Z1071,(R u34 Z2126 34),(R (R Z3118 u123 123) u128 128),(R Z4092 u115 115)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z1393 u95 95) u123 123),Z2342,Z3774⟩,⟨Z653,Z1547,(R Z2617 u55 55),Z3959⟩,⟨(R u82 (R u65 Z864 65) 82),Z1903,(R (R Z2911 u104 104) u128 128),Z4040⟩,⟨(R u82 Z1121 82),Z2197,(R u127 Z3260 127),Z4109⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4114,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R (R (R Z1153 u7 7) u24 24) u31 31) u55 55),Z2209,Z3327⟩,⟨Z460,(R u92 Z1426 92),Z2356,Z3803⟩,⟨Z659,(R (R (R (R Z1628 u24 24) u28 28) u31 31) u64 64),Z2690,Z3965⟩,⟨(R u82 Z902 82),(R u98 Z1936 98),(R u59 Z2928 59),Z4045⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4130,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1213,Z2253,Z3488⟩,⟨Z543,(R u92 Z1445 92),Z2376,Z3861⟩,⟨Z713,(R u98 (R u65 Z1694 65) 98),Z2730,Z3982⟩,⟨Z960,(R Z2009 u104 104),Z2995,Z4062⟩⟩,⟨⟨⟨Z281,Z4149,Z281,Z281⟩,Z1271,Z2275,Z3614⟩,⟨Z564,Z1500,Z2430,Z3929⟩,⟨Z759,Z1779,Z2782,Z4008⟩,⟨Z1051,Z2096,(R u63 (R u59 Z3035 59) 63),Z4078⟩⟩,⟨⟨⟨(R Z351 u72 72),Z4166,(R Z351 u72 72),(R Z351 u72 72)⟩,(R u92 (R u82 Z1328 82) 92),(R Z2323 u125 125),Z3733⟩,⟨Z631,Z1533,(R u34 (R u18 Z2557 18) 34),Z3947⟩,⟨(R Z824 u72 72),Z1881,(R u127 Z2846 127),Z4029⟩,⟨(R u18 Z1083 18),(R u98 Z2154 98),(R (R Z3201 u61 61) u64 64),Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4118 u115 115),(R u65 Z27 65),(R u65 Z27 65)⟩,Z1162,(R Z2220 u123 123),Z3339⟩,⟨Z512,(R u92 Z1430 92),Z2361,Z3816⟩,⟨Z665,(R (R (R (R Z1632 u16 16) u24 24) u28 28) u64 64),(R Z2695 u115 115),Z3969⟩,⟨(R u82 Z909 82),(R u98 Z1949 98),Z2958,Z4049⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4135 u115 115),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1226,Z2257,Z3536⟩,⟨Z547,(R (R Z1470 u31 31) u61 61),Z2380,Z3874⟩,⟨Z721,(R u98 Z1731 98),Z2738,Z3988⟩,⟨(R u18 Z974 18),(R u40 (R u8 Z2020 8) 40),Z3004,Z4066⟩⟩,⟨⟨⟨(R (R Z296 u66 66) u72 72),(R Z4154 u115 115),(R (R Z296 u66 66) u72 72),(R (R Z296 u66 66) u72 72)⟩,Z1280,(R (R Z2299 u47 47) u61 61),Z3619⟩,⟨(R u92 Z597 92),Z1504,Z2465,(R Z3934 u115 115)⟩,⟨(R Z775 u95 95),(R Z1796 u115 115),Z2789,Z4016⟩,⟨Z1058,Z2109,Z3071,Z4082⟩⟩,⟨⟨(R u1 Z423 1),Z1341,Z2329,Z3741⟩,⟨Z645,Z1538,(R u98 (R u82 Z2583 82) 98),Z3951⟩,⟨(R Z829 u72 72),Z1892,Z2859,Z4033⟩,⟨(R u82 Z1108 82),(R u98 Z2161 98),Z3222,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4122,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1174,Z2229,Z3456⟩,⟨Z519,(R u92 Z1437 92),Z2365,Z3829⟩,⟨Z669,(R (R Z1656 u95 95) u128 128),Z2706,Z3973⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R (R Z1984 u7 7) u47 47) u55 55),(R Z2962 u123 123),Z4053⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4139,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1233 u72 72),Z2262,Z3543⟩,⟨Z554,Z1479,(R u127 Z2416 127),Z3918⟩,⟨(R (R (R Z746 u7 7) u16 16) u47 47),(R u98 Z1737 98),(R Z2750 u125 125),Z3994⟩,⟨(R u92 (R u82 Z1007 82) 92),Z2064,Z3017,Z4070⟩⟩,⟨⟨⟨Z343,Z4158,Z343,Z343⟩,Z1288,Z2304,Z3639⟩,⟨(R Z613 u68 68),Z1513,(R (R Z2486 u104 104) u128 128),Z3939⟩,⟨Z807,(R u98 Z1839 98),Z2799,Z4020⟩,⟨Z1065,Z2116,(R u92 Z3112 92),Z4086⟩⟩,⟨⟨(R u65 Z441 65),(R u92 Z1370 92),Z2333,Z3762⟩,⟨Z650,Z1542,(R u59 Z2603 59),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),Z1899,(R Z2907 u128 128),Z4037⟩,⟨(R u82 Z1115 82),(R u59 Z2180 59),(R (R Z3226 u125 125) u128 128),Z4106⟩⟩⟩,⟨⟨⟨⟨(R u65 Z125 65),Z4126,(R u65 Z125 65),(R u65 Z125 65)⟩,(R Z1180 u95 95),Z2242,Z3463⟩,⟨Z531,(R u92 Z1441 92),Z2370,Z3848⟩,⟨(R (R Z695 u6 6) u16 16),(R u34 (R u1 Z1668 1) 34),(R (R Z2724 u55 55) u61 61),Z3977⟩,⟨Z936,(R Z2005 u104 104),Z2978,Z4058⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4144,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1259,Z2268,Z3591⟩,⟨Z558,(R (R Z1496 u95 95) u125 125),(R u127 Z2424 127),Z3924⟩,⟨Z751,(R u98 (R Z1745 u66 66) 98),Z2755,Z3998⟩,⟨Z1037,Z2088,(R u63 (R u59 Z3025 59) 63),Z4074⟩⟩,⟨⟨⟨(R Z347 u72 72),Z4162,(R Z347 u72 72),(R Z347 u72 72)⟩,(R u82 Z1319 82),Z2311,Z3684⟩,⟨Z622,Z1528,Z2512,Z3943⟩,⟨Z815,Z1866,Z2805,Z4024⟩,⟨Z1072,(R u34 Z2131 34),Z3177,Z4093⟩⟩,⟨⟨(R u65 Z449 65),(R u92 Z1421 92),Z2343,Z3792⟩,⟨Z654,Z1548,Z2647,Z3960⟩,⟨(R u82 (R u65 Z866 65) 82),Z1904,Z2912,Z4041⟩,⟨Z1126,Z2198,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),Z4110⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4115,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R (R Z1154 u7 7) u24 24) u31 31) u55 55),Z2211,Z3328⟩,⟨(R Z509 u66 66),(R u92 Z1427 92),Z2357,Z3806⟩,⟨Z660,(R (R (R (R Z1629 u16 16) u28 28) u31 31) u64 64),Z2691,Z3966⟩,⟨(R u82 Z903 82),(R u98 Z1937 98),Z2946,Z4046⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4131,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1215,Z2254,Z3496⟩,⟨Z544,(R u92 Z1446 92),Z2377,Z3866⟩,⟨Z718,(R u98 (R u65 Z1695 65) 98),Z2732,Z3983⟩,⟨(R Z966 u115 115),Z2010,Z2997,Z4063⟩⟩,⟨⟨⟨Z283,Z4150,Z283,Z283⟩,Z1273,Z2276,Z3615⟩,⟨Z565,Z1501,Z2435,Z3930⟩,⟨Z761,Z1781,Z2783,Z4010⟩,⟨Z1052,Z2102,(R u63 (R u59 Z3036 59) 63),Z4079⟩⟩,⟨⟨⟨(R u1 Z414 1),Z4167,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u92 (R u82 Z1329 82) 92),(R Z2325 u125 125),Z3735⟩,⟨Z632,Z1534,(R u34 (R u18 Z2560 18) 34),Z3948⟩,⟨(R Z825 u72 72),Z1882,(R u127 Z2847 127),Z4030⟩,⟨(R u18 Z1094 18),(R u98 Z2157 98),(R Z3202 u61 61),Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4119,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1165,(R Z2221 u123 123),Z3341⟩,⟨Z513,(R u92 Z1432 92),Z2362,Z3823⟩,⟨Z666,(R u92 Z1643 92),(R Z2696 u115 115),Z3970⟩,⟨(R u82 Z910 82),(R u98 Z1950 98),(R (R Z2959 u123 123) u125 125),Z4050⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4136,(R u65 Z221 65),(R u65 Z221 65)⟩,(R Z1229 u72 72),Z2258,Z3538⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),Z2381,Z3875⟩,⟨Z722,(R u98 Z1732 98),Z2739,Z3991⟩,⟨(R u82 Z997 82),(R u40 (R u8 Z2021 8) 40),Z3013,Z4067⟩⟩,⟨⟨⟨Z340,(R Z4155 u115 115),Z340,Z340⟩,Z1282,(R (R Z2300 u47 47) u61 61),Z3620⟩,⟨(R u92 Z603 92),Z1507,Z2474,Z3936⟩,⟨(R Z776 u95 95),(R Z1798 u115 115),Z2793,Z4017⟩,⟨Z1059,Z2112,(R u59 Z3073 59),Z4083⟩⟩,⟨⟨(R u1 Z424 1),(R u59 Z1356 59),Z2330,Z3756⟩,⟨Z646,Z1539,(R u98 (R u82 Z2586 82) 98),Z3952⟩,⟨(R u18 (R u1 Z833 1) 18),Z1893,(R (R (R Z2881 u24 24) u55 55) u64 64),Z4034⟩,⟨(R u82 Z1109 82),(R u98 Z2163 98),Z3223,Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1176 u95 95),Z2230,Z3458⟩,⟨Z522,(R u92 Z1438 92),Z2367,Z3830⟩,⟨Z670,Z1659,Z2710,Z3974⟩,⟨Z917,Z1996,(R (R Z2964 u123 123) u125 125),Z4054⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4140,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1234 u72 72),Z2265,Z3560⟩,⟨Z555,Z1481,(R u127 Z2418 127),Z3919⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u98 Z1739 98),(R Z2751 u125 125),Z3995⟩,⟨(R u82 Z1009 82),Z2065,(R u63 (R u59 Z3019 59) 63),Z4071⟩⟩,⟨⟨⟨Z344,Z4159,Z344,Z344⟩,(R u18 Z1297 18),Z2306,Z3641⟩,⟨Z618,Z1515,(R (R Z2487 u104 104) u128 128),Z3940⟩,⟨Z809,(R (R Z1850 u68 68) u104 104),Z2800,Z4021⟩,⟨Z1069,(R u34 Z2119 34),(R u92 Z3113 92),Z4090⟩⟩,⟨⟨(R u65 Z443 65),(R u92 Z1375 92),Z2339,Z3763⟩,⟨Z651,Z1545,(R u59 Z2609 59),Z3957⟩,⟨(R u82 (R u65 Z859 65) 82),Z1900,(R (R Z2909 u104 104) u128 128),Z4038⟩,⟨(R u82 Z1119 82),(R u59 Z2184 59),(R (R Z3227 u125 125) u128 128),Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),(R Z4127 u115 115),(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1181 u95 95),(R Z2247 u36 36),Z3464⟩,⟨Z539,(R u92 Z1442 92),Z2371,Z3849⟩,⟨Z701,(R u34 (R u1 Z1669 1) 34),(R (R Z2726 u55 55) u61 61),Z3978⟩,⟨Z941,(R Z2006 u104 104),Z2989,(R Z4059 u115 115)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4145,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1262,Z2269,Z3595⟩,⟨Z559,(R (R Z1497 u95 95) u125 125),(R u127 Z2425 127),Z3925⟩,⟨Z752,Z1746,Z2761,Z4000⟩,⟨Z1038,Z2091,(R u63 (R u59 Z3029 59) 63),Z4075⟩⟩,⟨⟨⟨(R Z348 u72 72),Z4163,(R Z348 u72 72),(R Z348 u72 72)⟩,(R u82 Z1322 82),Z2313,Z3688⟩,⟨Z625,Z1529,(R Z2537 u115 115),Z3944⟩,⟨Z816,Z1867,(R u127 Z2834 127),Z4025⟩,⟨Z1074,(R u98 Z2145 98),(R (R Z3198 u61 61) u64 64),Z4094⟩⟩,⟨⟨(R u65 Z450 65),(R u92 Z1423 92),Z2344,Z3793⟩,⟨Z656,Z1552,Z2652,Z3962⟩,⟨(R u18 Z894 18),Z1905,(R u59 Z2915 59),Z4042⟩,⟨Z1129,Z2200,Z3317,Z4111⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1155 u7 7) u31 31) u55 55),(R Z2217 u123 123),Z3335⟩,⟨(R Z510 u66 66),(R u92 Z1428 92),Z2358,Z3808⟩,⟨Z663,(R (R (R (R Z1630 u16 16) u24 24) u31 31) u64 64),Z2692,Z3967⟩,⟨(R u82 Z906 82),(R u98 Z1938 98),Z2947,Z4047⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4132,(R Z139 u68 68),(R Z139 u68 68)⟩,Z1217,Z2255,Z3498⟩,⟨Z545,Z1447,Z2378,Z3868⟩,⟨Z719,(R (R u34 (R Z1729 u2 2) 34) u36 36),Z2733,Z3984⟩,⟨(R Z967 u115 115),(R u40 Z2013 40),Z2998,Z4064⟩⟩,⟨⟨⟨Z293,Z4152,Z293,Z293⟩,Z1274,Z2285,Z3617⟩,⟨Z569,Z1502,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3931⟩,⟨(R Z773 u95 95),Z1790,Z2787,Z4012⟩,⟨Z1053,Z2103,(R u63 (R u59 Z3037 59) 63),Z4080⟩⟩,⟨⟨(R u1 Z417 1),(R u82 Z1331 82),(R Z2326 u125 125),Z3738⟩,⟨Z633,Z1535,(R u34 (R u18 Z2561 18) 34),Z3949⟩,⟨(R Z827 u72 72),Z1886,(R u127 Z2852 127),Z4031⟩,⟨(R u82 Z1103 82),(R u98 Z2158 98),Z3220,Z4100⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4120,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1167,(R Z2222 u123 123),Z3434⟩,⟨Z517,(R u92 Z1433 92),Z2363,Z3826⟩,⟨Z667,(R u92 Z1644 92),(R Z2697 u115 115),Z3971⟩,⟨(R u82 Z912 82),(R Z1955 u104 104),(R (R Z2960 u123 123) u125 125),Z4051⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4137,(R u65 Z225 65),(R u65 Z225 65)⟩,(R Z1231 u72 72),Z2259,Z3540⟩,⟨Z550,(R (R Z1473 u31 31) u61 61),(R u127 Z2411 127),Z3879⟩,⟨Z723,(R u98 Z1735 98),(R Z2747 u125 125),Z3992⟩,⟨(R u92 (R u82 Z998 82) 92),(R u40 Z2025 40),Z3015,Z4068⟩⟩,⟨⟨⟨Z341,(R Z4156 u115 115),Z341,Z341⟩,Z1285,(R (R Z2302 u47 47) u61 61),Z3632⟩,⟨Z604,Z1509,(R (R Z2482 u104 104) u128 128),Z3937⟩,⟨Z804,(R u98 Z1827 98),Z2794,Z4018⟩,⟨Z1063,Z2114,(R u59 Z3074 59),Z4084⟩⟩,⟨⟨(R u1 Z426 1),(R u59 Z1361 59),Z2331,Z3758⟩,⟨Z647,Z1540,(R u98 (R u82 Z2587 82) 98),Z3953⟩,⟨(R u18 (R u1 Z836 1) 18),Z1894,Z2892,Z4035⟩,⟨(R u82 Z1113 82),Z2170,(R (R Z3224 u125 125) u128 128),Z4104⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4124,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R Z1177 u95 95),Z2233,Z3460⟩,⟨Z525,(R u92 Z1439 92),Z2368,Z3831⟩,⟨Z690,(R u34 (R u1 Z1663 1) 34),(R (R Z2721 u55 55) u61 61),(R Z3975 u115 115)⟩,⟨Z924,Z1997,Z2965,Z4055⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4141 u115 115),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1235,Z2266,Z3561⟩,⟨Z556,Z1490,(R u127 Z2420 127),Z3921⟩,⟨(R (R (R (R Z748 u7 7) u16 16) u31 31) u47 47),(R u98 Z1740 98),(R Z2752 u125 125),Z3996⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2076,(R u63 (R u59 Z3023 59) 63),Z4072⟩⟩,⟨⟨⟨Z345,Z4160,Z345,Z345⟩,(R u18 Z1306 18),Z2307,Z3670⟩,⟨Z620,Z1516,Z2488,Z3941⟩,⟨Z810,Z1852,Z2802,Z4022⟩,⟨Z1070,(R u34 Z2125 34),(R u92 Z3117 92),(R Z4091 u115 115)⟩⟩,⟨⟨(R u65 Z446 65),Z1381,Z2341,Z3764⟩,⟨Z652,Z1546,(R u59 Z2614 59),Z3958⟩,⟨(R u82 (R u65 Z862 65) 82),Z1901,(R (R Z2910 u104 104) u128 128),Z4039⟩,⟨(R u82 Z1120 82),(R u59 Z2186 59),(R Z3229 u128 128),(R Z4108 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4128,(R u65 Z127 65),(R u65 Z127 65)⟩,Z1210,Z2250,Z3465⟩,⟨Z541,(R u92 Z1443 92),Z2374,Z3855⟩,⟨Z707,(R u98 (R u65 Z1689 65) 98),Z2727,Z3979⟩,⟨Z948,(R Z2007 u104 104),Z2992,Z4060⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4146,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1265,Z2271,Z3596⟩,⟨Z560,(R Z1498 u125 125),(R u127 Z2427 127),Z3927⟩,⟨Z754,Z1763,Z2776,(R Z4005 u115 115)⟩,⟨Z1046,Z2093,(R u63 (R u59 Z3030 59) 63),Z4076⟩⟩,⟨⟨⟨(R Z349 u72 72),Z4164,(R Z349 u72 72),(R Z349 u72 72)⟩,(R u82 Z1323 82),Z2315,Z3697⟩,⟨Z628,Z1530,(R Z2538 u115 115),Z3945⟩,⟨Z819,Z1877,(R u127 Z2840 127),Z4027⟩,⟨Z1075,(R u98 Z2148 98),(R (R Z3199 u61 61) u64 64),Z4095⟩⟩,⟨⟨(R u65 Z452 65),(R u92 Z1424 92),Z2345,Z3794⟩,⟨Z657,Z1606,Z2665,Z3963⟩,⟨(R u18 (R Z900 u2 2) 18),(R u40 (R u34 Z1916 34) 40),(R u59 Z2916 59),Z4043⟩,⟨(R (R (R Z1150 u7 7) u24 24) u31 31),Z2205,Z3323,Z4112⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
