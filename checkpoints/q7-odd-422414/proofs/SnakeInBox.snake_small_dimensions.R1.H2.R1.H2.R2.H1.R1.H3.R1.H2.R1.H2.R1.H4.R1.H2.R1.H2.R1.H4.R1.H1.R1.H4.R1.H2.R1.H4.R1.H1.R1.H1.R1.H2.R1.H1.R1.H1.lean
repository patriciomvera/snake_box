import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s2561523 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3375481) (lf 90119) (lf 90119)) (lf 7315267629) (lf 1679437) (lf 132507057873069)) (node (node (lf 96216999387271) (lf 1966192) (lf 96216999387271) (lf 96216999387271)) (lf 11289668611578937106450) (lf 63227757748243) (lf 1135043461982863540)) (node (lf 84628054252200188107210760) (lf 1116994424628641944) (lf 136903762026649) (lf 3490065)) (node (lf 56628540203047) (lf 47834058006599) (lf 133606435250403) (lf 3260743))) (node (node (node (lf 13355786375) (lf 3473791) (lf 13355786375) (lf 13355786375)) (lf 26941189316623) (lf 15906611405) (lf 1657386792527921200)) (node (node (lf 7674566190327676371080) (lf 138550679928886) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 7852171315) (lf 5973385299) (lf 66528305946681)) (node (lf 102814874558611) (lf 102816283967642) (lf 120960977617050) (lf 3260709)) (node (lf 1384489) (lf 127008023109831) (lf 1908841) (lf 3359067))) (node (node (node (lf 1138699) (lf 85772107743256) (lf 1138699) (lf 1138699)) (lf 3288719405) (lf 114363102478478) (lf 63228563054643)) (node (node (lf 12013723795) (lf 119861129461846) (lf 12013723795) (lf 12013723795)) (lf 1499191) (lf 16443416725) (lf 1711436585663037532)) (node (lf 121506572181645) (lf 103916399599773) (lf 139103053766869) (lf 3162419)) (node (lf 15637881001) (lf 13490512009) (lf 132506789159081) (lf 3359079))) (node (node (node (lf 7453250302387237781643) (lf 117658213859356) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 132503030849681) (lf 114912858316945) (lf 66528306159669)) (node (node (lf 47832446984211) (lf 136354877866086) (lf 47832446984211) (lf 47832446984211)) (lf 3825655849) (lf 5973401673) (lf 3187075)) (node (lf 270361) (lf 4094107681) (lf 6376104017) (lf 3350935)) (node (lf 102815948431499) (lf 12175328513094859710474) (lf 129758144315562) (lf 3309933)))) (node (node (node (node (lf 1204363) (lf 3539321) (lf 1204363) (lf 1204363)) (lf 11611234445) (lf 5167996941) (lf 139104396091565)) (node (node (lf 113811198697607) (lf 102266258800686) (lf 113811198697607) (lf 113811198697607)) (lf 102816485367955) (lf 12470512453668838203410) (lf 2040039)) (node (lf 6789122479188201341064) (lf 11584834534455804051498) (lf 51133398278219) (lf 3277079)) (node (lf 10847144907794660253702) (lf 56630687948871) (lf 1892455) (lf 3359055))) (node (node (node (lf 11208417415) (lf 85771570872336) (lf 11208417415) (lf 11208417415)) (lf 11142112670088899641358) (lf 44535523139599) (lf 132507057856689)) (node (node (lf 7674638256168252833928) (lf 126456320278586) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 7852236853) (lf 7852466261) (lf 1693419988130136120)) (node (lf 120409073885339) (lf 4094124061) (lf 1810525) (lf 3211559)) (node (lf 3825606697) (lf 1035941177416278150) (lf 66527500755017) (lf 3539291))) (node (node (node (lf 5033287691) (lf 117657945423896) (lf 5033287691) (lf 5033287691)) (lf 3288719377) (lf 5436465229) (lf 1666395090623021106)) (node (node (lf 14161436819) (lf 133055269191766) (lf 14161436819) (lf 14161436819)) (lf 11437260579666835947558) (lf 48934106488855) (lf 139104664527069)) (node (lf 8117288054694580748428) (lf 139100905906333) (lf 139103053766813) (lf 3359031)) (node (lf 32438747504683) (lf 15638143177) (lf 1117020816129196200) (lf 3506535))) (node (node (node (lf 95118293082253) (lf 131951865233436) (lf 95118293082253) (lf 95118293082253)) (lf 1080961229026328744) (lf 132505178579089) (lf 68727597867061)) (node (node (lf 100615582834835) (lf 136355146301546) (lf 100615582834835) (lf 100615582834835)) (lf 66524279136281) (lf 66526426882073) (lf 3260675)) (node (lf 10805805200) (lf 1441185969646010400) (lf 6241787937) (lf 3473729)) (node (lf 129204361715851) (lf 113813212455051) (lf 68727060930667) (lf 3408241)))) (node (node (node (node (lf 2617368583) (lf 3391869) (lf 2617368583) (lf 2617368583)) (lf 15906250925) (lf 7315628109) (lf 1080994218401956012)) (node (node (lf 1187857) (lf 102266795671606) (lf 1187857) (lf 1187857)) (lf 133603213631667) (lf 120410819158163) (lf 1990871)) (node (lf 7969822190145161576584) (lf 103916399648939) (lf 12765570287955624935450) (lf 3277083)) (node (lf 127005338443943) (lf 12027736546106405347334) (lf 1612345848116068390) (lf 3293523))) (node (node (node (lf 1122313) (lf 113259361976336) (lf 1122313) (lf 1122313)) (lf 97318524477583) (lf 12322848423588720590862) (lf 132506990739632)) (node (node (lf 3422740499) (lf 136351925076026) (lf 3422740499) (lf 3422740499)) (lf 16443154611) (lf 14832804051) (lf 16712016089)) (node (lf 981870491076804746) (lf 4094074909) (lf 6241869853) (lf 3326251)) (node (lf 7046766601) (lf 5973286983) (lf 13282160193960348811304) (lf 3408225))) (node (node (node (lf 11476770955) (lf 131951596797976) (lf 11476770955) (lf 11476770955)) (lf 3288670225) (lf 5436465169) (lf 134706483585203)) (node (node (lf 86321931657363) (lf 128657491050586) (lf 86321931657363) (lf 86321931657363)) (lf 12416639155) (lf 12617996332616565440534) (lf 139104597409980)) (node (lf 1318945) (lf 516155) (lf 1135028616360984732) (lf 3522871)) (node (lf 58827831894059) (lf 1663051) (lf 58830516477995) (lf 3342697))) (node (node (node (lf 1171471) (lf 1425454) (lf 1171471) (lf 1171471)) (lf 1466419) (lf 1080978823225868432) (lf 139104933028083)) (node (node (lf 118209782161559) (lf 138554572243056) (lf 118209782161559) (lf 118209782161559)) (lf 94300641405253634983526424) (lf 5973286937) (lf 3350935)) (node (lf 1417385) (lf 630857) (lf 1585318752055590944) (lf 3178821)) (node (lf 1053944578930204810) (lf 129207314800843) (lf 68726792478765) (lf 3359091)))) (node (node (node (node (lf 4765048839) (lf 3359103) (lf 4765048839) (lf 4765048839)) (lf 8707709976289488486540) (lf 13758980237) (lf 62129722695729)) (node (node (lf 97316510998665) (lf 126456051843126) (lf 97316510998665) (lf 97316510998665)) (lf 1089973376486105234) (lf 1089988771796639890) (lf 1761463)) (node (lf 50031738707987) (lf 103366643826858) (lf 121510733373595) (lf 3522845)) (node (lf 127005338427527) (lf 113812943986823) (lf 128108608413863) (lf 3473751))) (node (node (node (lf 92919001391241) (lf 131951059927056) (lf 92919001391241) (lf 92919001391241)) (lf 96768768688270) (lf 114912858267791) (lf 1085497268139327664)) (node (node (lf 10134659219) (lf 131955220676686) (lf 10134659219) (lf 10134659219)) (lf 12685058197) (lf 16443449557) (lf 68727329366109)) (node (lf 1286173) (lf 8389107741) (lf 8389369933) (lf 3457327)) (node (lf 15637749927) (lf 7047159881) (lf 132506789404873) (lf 3539297))) (node (node (node (lf 13624270987) (lf 1277980) (lf 13624270987) (lf 13624270987)) (lf 97318524526737) (lf 7583965257) (lf 1099011914909499570)) (node (node (lf 810733705035423890) (lf 138553095848026) (lf 810733705035423890) (lf 810733705035423890)) (lf 828762948696850582) (lf 14430134423) (lf 1139544861982818492)) (node (lf 2214830097) (lf 4228309039) (lf 6376087639) (lf 3473723)) (node (lf 10994736874783114616842) (lf 50033081278475) (lf 1630361895557480490) (lf 3457387))) (node (node (node (lf 43433863536647) (lf 1753174) (lf 43433863536647) (lf 43433863536647)) (lf 63225475784723) (lf 63228026200147) (lf 139104933028053)) (node (lf 963870385950048390) (lf 136901614280857) (lf 119311441764505) (lf 3514795)) (node (lf 1368103) (lf 1745097) (lf 63229100089443) (lf 3293509)) (node (lf 3020251149) (lf 981897982156300426) (lf 13429788191944845393964) (lf 3277173))))) (node (node (node (node (node (lf 141838208024582) (lf 3424633) (lf 141838208024582) (lf 141838208024582)) (lf 7315365933) (lf 5436448843) (lf 139104127639757)) (node (node (lf 113809185431687) (lf 1982578) (lf 113809185431687) (lf 113809185431687)) (lf 11289920813158069854226) (lf 63228026183699) (lf 1117027414004367540)) (node (lf 84628054252200188107194376) (lf 1116994424494424216) (lf 136903761928345) (lf 3277077)) (node (lf 56628003266567) (lf 56630151028807) (lf 15705358563) (lf 3162443))) (node (node (node (lf 10134610055) (lf 3506559) (lf 10134610055) (lf 10134610055)) (lf 25841409253391) (lf 15906480269) (lf 1657386792527724592)) (node (node (lf 7674638247921714299016) (lf 113262180548666) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 4094107701) (lf 7852433491) (lf 66527500640313)) (node (lf 120407060603027) (lf 1548349) (lf 120960977551514) (lf 3309861)) (node (lf 3288670247) (lf 118211393151111) (lf 66528037642343) (lf 3391835))) (node (node (node (lf 2885787659) (lf 1245208) (lf 2885787659) (lf 2885787659)) (lf 3288719401) (lf 114363102445710) (lf 1666395641519816786)) (node (node (lf 14161207443) (lf 126458199326806) (lf 14161207443) (lf 14161207443)) (lf 31339772796967) (lf 9003002018649834406036) (lf 1711436585663037500)) (node (lf 121508719730837) (lf 139100906021037) (lf 121510733455517) (lf 3277107)) (node (lf 15637749897) (lf 14564335817) (lf 1117024664621465800) (lf 3408231))) (node (node (node (lf 42333143965709) (lf 119857237147676) (lf 42333143965709) (lf 42333143965709)) (lf 132503030833297) (lf 132505178595529) (lf 68727329415253)) (node (node (lf 47832446984199) (lf 138553901154406) (lf 47832446984199) (lf 47832446984199)) (lf 3825655833) (lf 8120901719) (lf 3195139)) (node (lf 270353) (lf 4094042145) (lf 6376103969) (lf 3375425)) (node (lf 129205167038635) (lf 12175328519691929477130) (lf 1062978719843958954) (lf 3342701)))) (node (node (node (node (lf 9799024774) (lf 3187075) (lf 9799024774) (lf 9799024774)) (lf 15906218155) (lf 6241787981) (lf 132507057627309)) (node (node (lf 783705509597364358) (lf 117659421818926) (lf 783705509597364358) (lf 783705509597364358)) (lf 133603213615283) (lf 120410953392339) (lf 2040023)) (node (lf 7969714099905612644488) (lf 11584834534455804051482) (lf 51133398212635) (lf 3375385)) (node (lf 10847144912192706764806) (lf 47834057990151) (lf 57731273482311) (lf 3457359))) (node (node (node (lf 13355901063) (lf 1179664) (lf 13355901063) (lf 13355901063)) (lf 11142112669538808283150) (lf 43435743043599) (lf 132507057660081)) (node (node (lf 1204243) (lf 128655343566906) (lf 1204243) (lf 1204243)) (lf 12416622771) (lf 5973385237) (lf 1693419987324829752)) (node (lf 120409073868947) (lf 8389107771) (lf 6241869909) (lf 3162411)) (node (lf 7046832169) (lf 1035945575462789254) (lf 66527500754985) (lf 3244381))) (node (node (node (lf 2885902347) (lf 119856968712216) (lf 2885902347) (lf 2885902347)) (lf 7583703087) (lf 5436465225) (lf 16443662563)) (node (node (lf 7748434236364146507923) (lf 136353804124246) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 11437260579666835947542) (lf 12617996333166656897094) (lf 139104664395965)) (node (lf 8117414157133615939732) (lf 851282596235411612) (lf 139103053717661) (lf 3408183)) (node (lf 58827026571307) (lf 14564270217) (lf 1117024664621220008) (lf 3178857))) (node (node (node (lf 112710479126669) (lf 133051376877596) (lf 112710479126669) (lf 112710479126669)) (lf 1080961229026328720) (lf 132505178546321) (lf 13724918087124272185396)) (node (node (lf 118207768879251) (lf 138554169589866) (lf 118207768879251) (lf 118207768879251)) (lf 8120639541) (lf 8120901717) (lf 3285391)) (node (lf 10805772432) (lf 1441185969645944864) (lf 5973352481) (lf 3506497)) (node (lf 129205167022219) (lf 129207314784459) (lf 62129722712141) (lf 3441009)))) (node (node (node (node (lf 4764852231) (lf 3416479) (lf 4764852231) (lf 4764852231)) (lf 12684992653) (lf 14027432139) (lf 1135037413930401964)) (node (node (lf 82209907429036952849055752) (lf 113261912113206) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 133602945163411) (lf 120410953375891) (lf 1990839)) (node (lf 7969822190145161560200) (lf 103916399648923) (lf 12765570287405265141786) (lf 3293467)) (node (lf 100616656707719) (lf 12027736550504451858438) (lf 1612345298024710182) (lf 3342675))) (node (node (node (lf 84122371432583) (lf 119856431841296) (lf 84122371432583) (lf 84122371432583)) (lf 96218744414351) (lf 12322848423038629232654) (lf 1085497268139327664)) (node (node (lf 5570224147) (lf 138550948364346) (lf 5570224147) (lf 5570224147)) (lf 12685090997) (lf 16443416787) (lf 16712016057)) (node (lf 981886983818403986) (lf 8389107765) (lf 68725718605853) (lf 3359023)) (node (lf 11879653543) (lf 7047028807) (lf 13282196222757367775272) (lf 3440993))) (node (node (node (lf 13624254603) (lf 133051108442136) (lf 13624254603) (lf 13624254603)) (lf 7583703081) (lf 62127843434513) (lf 16309313747)) (node (node (lf 117108257235091) (lf 131956025983066) (lf 117108257235091) (lf 117108257235091)) (lf 12416639143) (lf 14564384979) (lf 139104597278908)) (node (lf 2214830105) (lf 516151) (lf 778331) (lf 3211577)) (node (lf 58827026554891) (lf 50033081294923) (lf 1630362445917470794) (lf 3359083))) (node (node (node (lf 43431850270727) (lf 1490998) (lf 43431850270727) (lf 43431850270727)) (lf 32439284441139) (lf 1728595) (lf 139104664576213)) (node (node (lf 963853893275631750) (lf 136355683172466) (lf 963853893275631750) (lf 963853893275631750)) (lf 101717107974297) (lf 8120901657) (lf 3416479)) (node (lf 1482921) (lf 696393) (lf 1585318751787155488) (lf 3195205)) (node (lf 1417261) (lf 120410416439435) (lf 68727060930637) (lf 3391859)))) (node (node (node (node (lf 9597689991) (lf 3383707) (lf 9597689991) (lf 9597689991)) (lf 1433647) (lf 14832771277) (lf 62129722499121)) (node (node (lf 114910844559501) (lf 128655075131446) (lf 114910844559501) (lf 114910844559501)) (lf 1482805) (lf 1089990970819895442) (lf 1117025763931635894)) (node (lf 50031738707979) (lf 103366643826842) (lf 120410684874907) (lf 3178789)) (node (lf 1035927981531660455) (lf 127008023060679) (lf 15504007335) (lf 3490135))) (node (node (node (lf 110511187435657) (lf 133050571571216) (lf 110511187435657) (lf 110511187435657)) (lf 96768768655502) (lf 113813078204559) (lf 1990771)) (node (node (lf 10403094675) (lf 133054732320846) (lf 10403094675) (lf 10403094675)) (lf 16443220149) (lf 14564368533) (lf 68727329366077)) (node (lf 85837127663781805736280084) (lf 95509714816837451367415836) (lf 6241755165) (lf 3506479)) (node (lf 12416589993) (lf 14027399367) (lf 132506789404841) (lf 3162467))) (node (node (node (lf 11476885643) (lf 100066027552796) (lf 11476885643) (lf 11476885643)) (lf 132503030849709) (lf 5436416017) (lf 2007157)) (node (node (lf 954862087519248530) (lf 128658296356966) (lf 954862087519248530) (lf 954862087519248530)) (lf 1515577) (lf 972895731106496662) (lf 778303)) (node (lf 270365) (lf 4228358201) (lf 6376087631) (lf 3506491)) (node (lf 10994736881380184383498) (lf 58829174300683) (lf 130307900137643) (lf 3506539))) (node (node (node (lf 9961593089371192508422) (lf 1785946) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 32439284424723) (lf 63227623530515) (lf 139104933028021)) (node (lf 1253401) (lf 136901614182553) (lf 136903762043081) (lf 3547567)) (node (lf 30239724216359) (lf 1745101) (lf 194620672491619) (lf 3342661)) (node (lf 7315234859) (lf 1053955576194228362) (lf 13429788193594314162220) (lf 3309941))))) (node (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (lf 11879686315) (lf 6241755211) (lf 139104127639725)) (node (node (lf 113811198713999) (lf 2031736) (lf 113811198713999) (lf 113811198713999)) (lf 11289920815357093109778) (lf 12470404365078758055954) (lf 1135043461982617780)) (node (lf 84122774184073) (lf 1531963) (lf 1117012018962530504) (lf 3162391)) (node (lf 56628540137479) (lf 56630687899719) (lf 16242229475) (lf 3244363))) (node (node (node (lf 11208351879) (lf 3539327) (lf 11208351879) (lf 11208351879)) (lf 11142112670088899674150) (lf 8707854109071898132620) (lf 1657386792259289136)) (node (node (lf 7674638256168252850316) (lf 117660227125306) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 3825639445) (lf 5704933397) (lf 1693419988130267224)) (node (lf 102814874558603) (lf 4094124085) (lf 990912328639266970) (lf 3326245)) (node (lf 3825541159) (lf 127007486173319) (lf 62129454243913) (lf 3440987))) (node (node (node (lf 1812062219) (lf 100065759117336) (lf 1812062219) (lf 1812062219)) (lf 26941189333009) (lf 113813011087502) (lf 1666395641519816754)) (node (node (lf 12013756563) (lf 128657222615126) (lf 12013756563) (lf 12013756563)) (lf 31339772796951) (lf 1761367) (lf 1711436585662906428)) (node (lf 121508719730829) (lf 139100906021021) (lf 139103053766861) (lf 3309875)) (node (lf 8560118009301034123400) (lf 15638077641) (lf 1117024664621465768) (lf 3424615))) (node (node (node (lf 86321394720907) (lf 126454307012636) (lf 86321394720907) (lf 86321394720907)) (lf 132503030800529) (lf 114912858284177) (lf 68727329415221)) (node (node (lf 10256632912558071889926) (lf 131957099724906) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 8120639543) (lf 5973401625) (lf 3219847)) (node (lf 88521223381137) (lf 3825606689) (lf 6241853521) (lf 3408193)) (node (lf 102816082649227) (lf 120410416455883) (lf 129207784521898) (lf 3285391)))) (node (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (lf 12685025453) (lf 7315529805) (lf 1135039063399416012)) (node (node (lf 927820697673220230) (lf 131953073193006) (lf 927820697673220230) (lf 927820697673220230)) (lf 133602810945683) (lf 118211795902611) (lf 2039991)) (node (lf 7969822190145161576596) (lf 11584834534455803985946) (lf 12765570287955625001034) (lf 3162395)) (node (lf 100617059377319) (lf 56630687883271) (lf 1612345848116297798) (lf 3490127))) (node (node (node (lf 13356032135) (lf 95667175669776) (lf 13356032135) (lf 13356032135)) (lf 97318524510375) (lf 12322848423588720623686) (lf 132506789224625)) (node (node (lf 5570207763) (lf 131953878499386) (lf 5570207763) (lf 5570207763)) (lf 12685058227) (lf 7852499029) (lf 16712114409)) (node (lf 120409073868939) (lf 68723570860085) (lf 6241869901) (lf 3244331)) (node (lf 3825541129) (lf 1646665) (lf 66528037642313) (lf 3318163))) (node (node (node (lf 5033385995) (lf 126454038577176) (lf 5033385995) (lf 5033385995)) (lf 62125695688721) (lf 62127843434569) (lf 16443662547)) (node (node (lf 1220629) (lf 138552827412566) (lf 1220629) (lf 1220629)) (lf 11437260579666835849238) (lf 12617996333166656897046) (lf 139104127525053)) (node (lf 8117414157133615939724) (lf 1135011022429913260) (lf 139103053652125) (lf 3424567)) (node (lf 58827831877675) (lf 15638012041) (lf 1925227) (lf 3211625))) (node (node (node (lf 918828891648401546) (lf 136349911810076) (lf 918828891648401546) (lf 918828891648401546)) (lf 1080961229026295952) (lf 1080978823360118984) (lf 13724936101522781667380)) (node (node (lf 100615582834823) (lf 133057014022256) (lf 100615582834823) (lf 100615582834823)) (lf 8120639529) (lf 5973385241) (lf 3293443)) (node (lf 368681) (lf 1441185969377509408) (lf 1585318752055656528) (lf 3522881)) (node (lf 837765199746654346) (lf 120410282221707) (lf 62129722712109) (lf 3457393)))) (node (node (node (node (lf 2617434119) (lf 3441021) (lf 2617434119) (lf 2617434119)) (lf 15906349229) (lf 14832738507) (lf 1135039063399170220)) (node (node (lf 97316511015053) (lf 117659958689846) (lf 97316511015053) (lf 97316511015053)) (lf 133603213598867) (lf 133605361344659) (lf 1892567)) (node (lf 1269787) (lf 103916399583387) (lf 121510733439179) (lf 3391773)) (node (lf 100617059360903) (lf 118211393167559) (lf 15638257863) (lf 3359063))) (node (node (node (lf 92919001325703) (lf 126453501706256) (lf 92919001325703) (lf 92919001325703)) (lf 792729753094504590) (lf 114912858300615) (lf 132506990543024)) (node (node (lf 5570256915) (lf 126457662455886) (lf 5570256915) (lf 5570256915)) (lf 12416622741) (lf 14295916693) (lf 1121530463204868280)) (node (lf 981886983818403978) (lf 4094009373) (lf 8389369941) (lf 3408175)) (node (lf 12416524455) (lf 5973352521) (lf 13282196226605859799080) (lf 3490145))) (node (node (node (lf 10403045515) (lf 136349643374616) (lf 10403045515) (lf 10403045515)) (lf 7583703057) (lf 7583965261) (lf 16309313715)) (node (node (lf 99516339658901) (lf 133055537627226) (lf 99516339658901) (lf 99516339658901)) (lf 12282388647) (lf 14564384967) (lf 139104060407996)) (node (lf 2214830105) (lf 516143) (lf 778327) (lf 3359035)) (node (lf 58827831861259) (lf 58829040082955) (lf 1630362445917470762) (lf 3391851))) (node (node (node (lf 43433863553039) (lf 1523770) (lf 43433863553039) (lf 43433863553039)) (lf 63225610018867) (lf 50033618231379) (lf 139104664576181)) (node (node (lf 963870386017198226) (lf 138554706460786) (lf 963870386017198226) (lf 963870386017198226)) (lf 101717107875993) (lf 103972048106303450790821912) (lf 3449251)) (node (lf 1482925) (lf 178126521466952) (lf 1585317652275527712) (lf 3227973)) (node (lf 3288703019) (lf 129206509461643) (lf 68727060930605) (lf 3424627)))) (node (node (node (node (lf 10134560903) (lf 3408255) (lf 10134560903) (lf 10134560903)) (lf 26941189349415) (lf 15906513101) (lf 62129454063665)) (node (node (lf 114910844690577) (lf 131953610063926) (lf 114910844690577) (lf 114910844690577)) (lf 3825639475) (lf 1089990970954113170) (lf 2039929)) (node (lf 10404224881745549475850) (lf 103366643761306) (lf 120960977617098) (lf 3195173)) (node (lf 1035923583082487942) (lf 118210990497927) (lf 15503777959) (lf 3539287))) (node (node (node (lf 110512261177481) (lf 136349106503696) (lf 110512261177481) (lf 110512261177481)) (lf 96218677297294) (lf 114363102478534) (lf 64329148555347)) (node (node (lf 12013707411) (lf 136353267253326) (lf 12013707411) (lf 12013707411)) (lf 16443154581) (lf 16443482325) (lf 68727329235005)) (node (lf 85837127663781805736280076) (lf 103916399665309) (lf 8389369885) (lf 3522863)) (node (lf 11879653513) (lf 14564270279) (lf 136905372803273) (lf 3309923))) (node (node (node (lf 13624369291) (lf 102265050841116) (lf 13624369291) (lf 13624369291)) (lf 97318524493969) (lf 7583965201) (lf 68727597867123)) (node (node (lf 1237015) (lf 131956831289446) (lf 1237015) (lf 1237015)) (lf 3825655861) (lf 1777753) (lf 25636356158)) (node (lf 2214797329) (lf 4228325425) (lf 6376054863) (lf 3522875)) (node (lf 102816082665643) (lf 58829979607051) (lf 129758144512202) (lf 3178861))) (node (node (node (lf 96216999387275) (lf 1884262) (lf 96216999387275) (lf 96216999387275)) (lf 63225878470707) (lf 63228026216531) (lf 136905641074869)) (node (lf 48932092846101) (lf 1116994424628740264) (lf 119311441666201) (lf 3383707)) (node (lf 56628540153895) (lf 14228750536) (lf 194621209362531) (lf 3162439)) (node (lf 4094042157) (lf 1053962173263995018) (lf 139104396091627) (lf 3342709))))) (node (node (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (lf 12684992683) (lf 7315497035) (lf 139104396091597)) (node (node (lf 113811198697611) (lf 2064508) (lf 113811198697611) (lf 113811198697611)) (lf 102816619602099) (lf 12470512451469814947858) (lf 2040051)) (node (lf 101715631349911) (lf 33539064487979) (lf 1794139) (lf 3211543)) (node (lf 10846928735012546469894) (lf 56629748359175) (lf 16242262243) (lf 3342667))) (node (node (node (lf 13355835527) (lf 83572547584016) (lf 13355835527) (lf 13355835527)) (lf 11142112670088899674126) (lf 1695823) (lf 132507057856721)) (node (node (lf 7674638256168252850312) (lf 119859250413626) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 7852204085) (lf 6241853525) (lf 1693419988130267192)) (node (lf 120407060603019) (lf 4094124077) (lf 120410617757850) (lf 3162407)) (node (lf 7046766631) (lf 963883583378350214) (lf 62129454243881) (lf 3490139))) (node (node (node (lf 2885804043) (lf 113259898847256) (lf 2885804043) (lf 2885804043)) (lf 62125695688745) (lf 1712209) (lf 1666395641519685682)) (node (node (lf 14161240211) (lf 131955757547606) (lf 14161240211) (lf 14161240211)) (lf 30239992635415) (lf 48934106587207) (lf 1711436585126035516)) (node (lf 6936696433977169445004) (lf 139100905971869) (lf 121510733389981) (lf 3326259)) (node (lf 1400875) (lf 14027399305) (lf 1080992019110232232) (lf 3457383))) (node (node (node (lf 112709673787531) (lf 128653330300956) (lf 112709673787531) (lf 112709673787531)) (lf 797232803100295312) (lf 132505178595473) (lf 68727597867093)) (node (node (lf 10256777027746147745798) (lf 133056611369066) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 66524279136297) (lf 66526426882121) (lf 3227907)) (node (lf 10805805208) (lf 1441185969646010416) (lf 6241853473) (lf 3440961)) (node (lf 129205167055019) (lf 129206509478091) (lf 1941613) (lf 3375473)))) (node (node (node (node (lf 1543626759) (lf 3375485) (lf 1543626759) (lf 1543626759)) (lf 11879686285) (lf 5436448781) (lf 1135039063399415980)) (node (node (lf 927837190347636870) (lf 136351119769646) (lf 927837190347636870) (lf 927837190347636870)) (lf 102816619585683) (lf 133605361361107) (lf 1990887)) (node (lf 7969822186296669536392) (lf 11584834533905444192282) (lf 12765570287955625000986) (lf 3244315)) (node (lf 96218610196615) (lf 12027664488512367419398) (lf 1612345848116297766) (lf 3162451))) (node (node (node (lf 7305658333200028598407) (lf 100065222246416) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 97318524510351) (lf 12322848423588720623630) (lf 132506990739664)) (node (node (lf 1812127763) (lf 133053390143546) (lf 1812127763) (lf 1812127763)) (lf 12148170901) (lf 14564368595) (lf 16712114393)) (node (lf 837755303000948874) (lf 68723570860061) (lf 8389369947) (lf 3309867)) (node (lf 7046897705) (lf 5436416071) (lf 66528037642281) (lf 3375457))) (node (node (node (lf 10403029131) (lf 128653061865496) (lf 10403029131) (lf 10403029131)) (lf 7583703085) (lf 7583965263) (lf 16443662515)) (node (node (lf 10182981059645284720658) (lf 126458467762266) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11437260579116744491030) (lf 12617996333166656798742) (lf 139104597410012)) (node (lf 8117414157133615890572) (lf 1135011022027194524) (lf 995415378645057692) (lf 3473719)) (node (lf 32438747488267) (lf 8560262142083443769480) (lf 59930565173323) (lf 3309929))) (node (node (node (lf 918828892453707914) (lf 138548935098396) (lf 918828892453707914) (lf 918828892453707914)) (lf 1080961228892078224) (lf 941365585509941392) (lf 13724936103172250435636)) (node (node (lf 118207768879239) (lf 136355548954736) (lf 118207768879239) (lf 118207768879239)) (lf 8120639513) (lf 8120901705) (lf 3326211)) (node (lf 160532187676712) (lf 1441184869865881632) (lf 1585318752055656480) (lf 3547567)) (node (lf 1053937981860438154) (lf 129206375243915) (lf 68726792478797) (lf 3482023)))) (node (node (node (node (lf 4764917767) (lf 3539325) (lf 4764917767) (lf 4764917767)) (lf 15906218125) (lf 15906480331) (lf 1974385)) (node (node (lf 114908697059469) (lf 119858981978166) (lf 114908697059469) (lf 114908697059469)) (lf 1089971177462849682) (lf 1089990970954121427) (lf 1892535)) (node (lf 50031738724379) (lf 102816351084699) (lf 121510733439131) (lf 3490077)) (node (lf 127005875364007) (lf 127007486189767) (lf 15638257831) (lf 3424599))) (node (node (node (lf 110511187370119) (lf 128652524994576) (lf 110511187370119) (lf 110511187370119)) (lf 96768768688294) (lf 114912858300559) (lf 132506722107568)) (node (node (lf 5570453523) (lf 128656685744206) (lf 5570453523) (lf 5570453523)) (lf 16443187381) (lf 14832836821) (lf 2072701)) (node (lf 981886983751221386) (lf 8389107757) (lf 6241820701) (lf 3440943)) (node (lf 11342766217) (lf 7047094345) (lf 136905372803303) (lf 3514795))) (node (node (node (lf 11476787339) (lf 138548666662936) (lf 11476787339) (lf 11476787339)) (lf 91882494582086001678942224) (lf 5436448785) (lf 16309182643)) (node (node (lf 117108525703317) (lf 136354072559706) (lf 117108525703317) (lf 117108525703317)) (lf 12282290327) (lf 14430134471) (lf 1139544861982818492)) (node (lf 2214830097) (lf 4228341815) (lf 778319) (lf 3391803)) (node (lf 10994520702001000833034) (lf 58829979639883) (lf 1630362445917274154) (lf 3441003))) (node (node (node (lf 43433863536651) (lf 1687630) (lf 43433863536651) (lf 43433863536651)) (lf 63225878454323) (lf 63227757764691) (lf 134706483601589)) (node (node (lf 963870386017198214) (lf 138555109113976) (lf 963870386017198214) (lf 963870386017198214)) (lf 136901614297241) (lf 136903762043093) (lf 3482023)) (node (lf 12081004712) (lf 1679561) (lf 1859683) (lf 3260741)) (node (lf 4094009387) (lf 129207314768011) (lf 13429734148749316948012) (lf 3473779)))) (node (node (node (node (lf 11208302727) (lf 3441023) (lf 11208302727) (lf 11208302727)) (lf 26941189349391) (lf 14027432077) (lf 1657386792527921232)) (node (node (lf 6493974569610265067656) (lf 136351656640566) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 4094074931) (lf 1744981) (lf 66528306077753)) (node (lf 10404368996933625331722) (lf 846779546229620890) (lf 990912328639266970) (lf 3227941)) (node (lf 1035927981128999046) (lf 127007083520135) (lf 1044962122311188646) (lf 3211609))) (node (node (node (lf 900812294115631238) (lf 138548129792016) (lf 900812294115631238) (lf 900812294115631238)) (lf 1450033) (lf 936862535504150670) (lf 64329148555315)) (node (node (lf 10403111059) (lf 138552290541646) (lf 10403111059) (lf 10403111059)) (lf 9002857885867424759956) (lf 14832803989) (lf 68726792364093)) (node (lf 121508719763613) (lf 139100906021045) (lf 105181121517887267174711324) (lf 3211569)) (node (lf 15637815465) (lf 15638012103) (lf 136905372803241) (lf 3342691))) (node (node (node (lf 13624500363) (lf 113260167282716) (lf 13624500363) (lf 13624500363)) (lf 132503030849705) (lf 132505178595533) (lf 66528306159701)) (node (node (lf 47832447000599) (lf 133056342933606) (lf 47832447000599) (lf 47832447000599)) (lf 66524279136309) (lf 5973401685) (lf 3162371)) (node (lf 2214797329) (lf 4094107697) (lf 6376104025) (lf 3277117)) (node (lf 129204361732267) (lf 12175256455500821782538) (lf 129758144512170) (lf 3244397))) (node (node (node (lf 113809185431691) (lf 1917034) (lf 113809185431691) (lf 113809185431691)) (lf 63225610002451) (lf 50033618214931) (lf 139104664330421)) (node (lf 84628054252200188107210772) (lf 1116994424628740248) (lf 136903762043033) (lf 3244303)) (node (lf 30239724199943) (lf 1630279) (lf 194621209395299) (lf 3211591)) (node (lf 3288702989) (lf 1053962173398212746) (lf 132507057873101) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20b612a824b1059 0x113c47cc5570859 0x23f61e1837c91f7 0x23fe22283bb0881) (w 0x1892480c0ef0015 0x206c3e04903905a 0x241640287368f83 0x2142483c81b0ec5)) (q (w 0x1102484c8ef09e6 0x2436042890b88c2 0x210a3b6c6fb0ed9 0x200a487c88509e6) (w 0x244e3b38911900a 0x1cca48ac4fd06f9 0x20143d949179036 0x15cc48dc8031233))) (q (q (w 0x247e12a8624923b 0x1fac43e882b0b46 0x24862d186a48fd7 0x248e37e88190db9) (w 0x2062492c81b1001 0x1b743d789279036 0x2002495c5731253 0x206c3aa492d8f82)) (q (w 0x237422e8834925f 0x220422e882a9263 0x1de43d687229267 0x24de1ba893582de) (w 0x164c49cc6f70f8d 0x249e49388009277 0x1cca49ec9210dba 0x24943a4493f920e)))) (q (q (q (w 0x25061f8851c924b 0x1f9a4a1c41311f9 0x251e40c89459036 0x2526230846506f9) (w 0xba4a5c91b0d51 0x1f7a1e3c437078e 0x17e438f894d8ffe 0x25343ba494f82de)) (q (w 0x1c024a6c3750bf2 0x79c11e47018f6e 0x254e0c0822492a3 0x1f9a4aac1c70639) (w 0x92c1b64957922e 0x256e41186dc92b3 0x257643881e710e9 0x21ea481c5a31205))) (q (q (w 0x744113495f8aa6 0x258e438887512c3 0x22261aa83511111 0x15cc4b2c6a30c49) (w 0x1d8c3d787e706da 0x25a614a800a92cf 0x1c6c3a0c80b0e81 0xb22141c16f0506)) (q (w 0xcac1b3496b85ca 0x81c10586d092db 0x25c6497876292df 0x17724b9c5fd0c5d) (w 0x204c3d849758bfa 0xd1418d49779022 0x25ee37e880e92f3 0xdaa4bec2f50211))))) (q (q (q (q (w 0x1edc3da497f86a2 0x1e2a4c1c76b1303 0x1edc3c6478b8fde 0x1d3239dc73b0f1b) (w 0x204c3b249858dea 0xd5c43a47659022 0x48c093800a930f 0x484092800a9313)) (q (w 0x263640d87a09317 0x1be43ad498f8f5e 0x1d5e40987568eb7 0x229a3adc75b0f4d) (w 0x203a4c8c98b1312 0x1f943904993931a 0x33e067816f0e06 0x148a381c81f0db9))) (q (q (w 0x245240fc54507ca 0x260c4bf491589f2 0x265e37b8738932b 0x4ca4ccc7690452) (w 0x1d22099c1350012 0x244c35441359036 0xb3409a87629337 0x267e4028796933b)) (q (w 0x20823cac81b0f29 0x1ce636e87390fde 0x1bec39e49a18452 0xdf24d1c2290e7b) (w 0x138c44249a58a8a 0x2254271889e934f 0x26a63ca87ae912b 0x15c24d5c8131021)))) (q (q (q (w 0x1d0a37cc6f90f6a 0x1ed639082850dd6 0x21ca4d6c77106e9 0x1c924d7c87106b2) (w 0x24d2378c16f0de2 0x21ca392c375054a 0x245c3d7493586a6 0x260c1b549178452)) (q (w 0x26ce0f2800a9363 0x17824dac1e7046d 0x1d5c3a549b783ce 0x252e4a585749373) (w 0x1e224ddc5810bbd 0x204c3d149bd9036 0x26fe1ca84428f47 0x1d324e0c0870885))) (q (q (w 0x50c06d4905920a 0x22a0a1c2b9097e 0x270e221843d00b2 0x8f24e2c3f30a39) (w 0xca443749c7832e 0x241c40c49c98656 0xce440cc6dd06d6 0x22a419488649397)) (q (w 0x273e1aa8870939b 0x21e24e8c5a30b21 0x15e443f49d38aaa 0x15d24ebc88313ab) (w 0x276642c88870a7a 0x18d431883c50b91 0x208e3db882293b7 0x18da4eec2870631)))))) (q (q (q (q (q (w 0x1fb24efc3c30792 0x138c44747ed8dee 0x16e41e7488b9116 0x8542f049e188c6) (w 0x206c3e949e3840e 0x110a4f3c80113cb 0x5cc17f49e9874a 0x9241b642ff8602)) (q (w 0x9244cc836c8603 0x11cc26d49998db6 0xc74062829693d7 0x20143fa49ed8632) (w 0x14402b809e93df 0x206e40d87f080a3 0x18dc318841d0c25 0x18da4f9c1c113e3))) (q (q (w 0xddc20e89f58b92 0x27e64ed89f78c26 0x241c3e949f393e6 0x135c222490786d2) (w 0x155c4af88770a4e 0x27f60dd826693f7 0xda24ffc3a3005d 0x26623b2c6c50eca)) (q (w 0x245426d4a018302 0x3ac29383e50876 0x28044154a038926 0x1c4044808310e2) (w 0x28162d1861e9403 0x22043f38a078bd2 0xdf43f884630dfa 0x111c239848b0c86)))) (q (q (q (w 0xe8c077844309b6 0x245434888830cba 0x282e03f800a9413 0x58c4154a0d8106) (w 0x21dc0418a01141f 0x4a41904a018aae 0x71c138827d10ea 0x1f4c3f885d90c8a)) (q (w 0x13cc35488010dfa 0xf441f28a091086 0x155c43b83a3088a 0x220c32e869910e6) (w 0x27944074a118d22 0x17a436085d31427 0xe5422184631102 0x1484294854306fa))) (q (q (w 0xfcc1f2800b0926 0x28444c489fb07a2 0x21f42ab887712be 0x1a44441865d0d2a) (w 0xc8443a4a1193a6 0x19140e3827104fa 0x1bf43e987f10bb2 0x210c27986a91002)) (q (w 0xf441f9800b1406 0x1a64439855710ee 0x220250ac6911106 0x111c1be8463140e) (w 0x135c4e14a078836 0x21c37e87e7140e 0x190c00587f100fe 0x148c23984930916))))) (q (q (q (q (w 0x21dc4c48a150a4e 0x1a44441865d0aae 0x286640d87e6942f 0x11cc2458a070c86) (w 0x19742938523087a 0x2202503c6911106 0x8fc12685e70c6a 0x1ccc3e982290ba6)) (q (w 0x122c1be4a1b8db6 0x13742d084db079e 0x1bf440086a90d4e 0xf441f284371436) (w 0x204c3a54a1b80e2 0x9f432282c90fe6 0x286c503812910ea 0x8c438882b0302))) (q (q (w 0xe8c04480830036 0x257c36d8a11142e 0x1a64439855710ee 0x220c32e869510fa) (w 0xc62508c9d30d22 0xb2419181c704e2 0x1cd43a586c50456 0x1fcc37e86f3101e)) (q (w 0x154250bc6db0fe2 0x136c28e84b70836 0x10f450b864308e6 0x1c1d18023025e) (w 0x1c44af80550116 0x274c34a887d0302 0x281c26b8526825f 0x1b144bd87f08aa3)))) (q (q (q (w 0x25ee13e832f0c8a 0x224041812f10e1 0x21d409580550016 0x1a44441885912f6) (w 0x221c4e9869910e6 0xe8c222412f92be 0x4ac097812d0016 0x1a5443e895f0aa2)) (q (w 0x197442c897b10ea 0x1a6443986911106 0x252a097c88713a6 0x210c22384f302aa) (w 0x21dc1d18a090886 0x1a44441865d0aae 0x18bc44045518a7a 0x4ac50a494b8bce))) (q (q (w 0x7041e74a07800e 0x285e40086aa9413 0x200c36286f51029 0xaac159831a9437) (w 0x287e1028176943b 0x28861b489710615 0x2662511c1bb02ed 0x2414164499982c6)) (q (w 0x1b6c13e81d10456 0x289610381ee920b 0x2892513c31b0642 0x289618d832100ae) (w 0x1c6c514c80b0dbd 0x74c515c16f0006 0x197c3544a2d8396 0x5bc2f685b4945f))))))) (q (q (q (q (q (q (w 0x12940b081029463 0x169c2fd86630c86 0x28bc518816d0362 0x17641ea837509da) (w 0xc07381d30baa 0x1f2c3ee86e30e12 0x1b94375871b0ee2 0x1df43bf87810dc2)) (q (w 0x164c1d98017071e 0x1d343e282cd0b1e 0x1c2c40087d50fe6 0x1cdc37e86f30dea) (w 0x155c36d87330e6a 0x2a081c5790aaa 0x21dc415812b0106 0x21d4190805512be))) (q (q (w 0x34516416d8aae 0xc8402a821b0116 0x91443a81c704e2 0x8a40e3816d0122) (w 0x9fc13a81030456 0x9c403886db120a 0x1aa20b6c87f1106 0x1a444e941b189e6)) (q (w 0x22120b6c16d048b 0x1a2c322838f8cba 0x274c44389d71106 0x1d2c37987f3048a) (w 0x5b636d816d0592 0x25ec0978a0710e9 0x197400588590a7a 0x220c04480871422)))) (q (q (q (w 0x221c43f8871110a 0x1a2c4af855710ee 0x1fca097c9d30d22 0x275c09742459026) (w 0x5b4097c9d30d22 0x191440d880082db 0x5b40c0812e87ab 0x5b634a887c825f)) (q (w 0x21ca097c12f13a6 0x4be09784a58d32 0x274a372c1d10455 0x204c3e1412f825e) (w 0xb9409746eb8fe6 0x1cde3458884825f 0x23a2097c12f13a6 0xe3c443474d85ca))) (q (q (w 0x1a1c34588c8871f 0x23cc34888ca8f03 0x1a4444147818f02 0x89c49f836a8f97) (w 0x24fe25289d291e7 0x1b7c001412f825e 0xeec1d546df8dc2 0xba413e87808dc3)) (q (w 0x1fa23c0c2cd059e 0xac22147e99356 0x28c632e864692f7 0x1b8622286e10881) (w 0x1cd2519c20503e1 0x28cc11d47359026 0xb9442a4a35847a 0x25c41864a3785c6))))) (q (q (q (q (w 0x22c40e8888e92e3 0x1b1450985d8911f 0xc6c1908323038e 0x176419189549427) (w 0x1bd440787d70d8a 0x19143f887f50dfa 0x14a41e88a1304e2 0x15d24aac5210a4e)) (q (w 0x1bd429e81550f66 0x1aa4508880310b2 0x111c48a884305d2 0x1354222844307ca) (w 0x155c43b895f09ba 0x221432e869910e6 0x55634888830d16 0x2164191853d0d89))) (q (q (w 0x21d44aa81290632 0x21c226ac27104fa 0x5e40c08803847a 0x3741bf84da9423) (w 0x1d2c3e182cf0b26 0x19143f986f31422 0x1a6443986db09aa 0x220c34588850cba)) (q (w 0xcbc43a44d58d22 0x2c36288590256 0xe8c02d85291312 0xf4422289fb0a3a) (w 0x205426a81c70bb2 0x1a5443e895f0fae 0x221432e855710ee 0x55434888830d16)))) (q (q (q (w 0x1544174884289ab 0x111426d83e501de 0x4b400588590746 0x21d44aa812b0252) (w 0x1bd43fa864504fa 0x1a5443e895f09aa 0x1a64439855710ee 0x220c34588850cba)) (q (w 0x22020aac1550d22 0x15462e984d58bd2 0x1bd41be87d708c6 0x110c3fa83d107ca) (w 0x135c2458643088a 0x220c32e815508e6 0x21dc443887f110a 0x257c43e89d70aae))) (q (q (w 0x274c34586950d22 0x2240f6412f825e 0x148c4ec81291312 0x14a42b185610abe) (w 0x19743d7880f0d82 0x220c443868b110a 0x15c2ee820b0bce 0x21dc4af83f10bca)) (q (w 0x1a5434885850aae 0xdf20aac12f13a6 0x10f430a855f88c6 0x148c26b848b0842) (w 0x9f418745618a4e 0x60411545638db6 0x1d542b1895d0deb 0x1c40aa86fd0e66)))))) (q (q (q (q (q (w 0x21f434c88730db6 0x158408a81c71106 0x16142ee85e50416 0x4bc1f886950d22) (w 0x274c4af855710ee 0x1bee37d875c82ab 0x1b0443a88170ac6 0x147400585290256)) (q (w 0x16c22284d70746 0x71c2b0811502aa 0x179432e85e70416 0x21cc44288830bba) (w 0x1a5434883f10b0a 0x21dc44386990d16 0x155c09789d312be 0x55617481b0825f))) (q (q (w 0x17920d8c1810b25 0x11122b0c05b00ba 0xf14237473387e2 0x17923aac6310c6a) (w 0xdb23aec05700b2 0xb944cc47f585ca 0x25562fe85de902b 0x21da3c4c9450f11)) (q (w 0x257c1f889458aae 0x276632d86ce9333 0x27ee36d83291441 0x1b4a509c1e70471) (w 0x28e632d8a218646 0x221251dc5fd0d9d 0x274c3458a3d85ca 0x161249fc93f147f)))) (q (q (q (w 0x1612520c6890d0e 0x2692521c6930d2e 0x291628e89a58a82 0x291e09584930a4d) (w 0xdf237ac6db0de9 0xe54301851d0a82 0x161422285dd09ae 0x274c4a286950d22)) (q (w 0x29264af8999025e 0x2c500ca0110e5 0x257c49f85270926 0x179402b887d0d32) (w 0x1a5434885851492 0x2802525c99913a6 0x292443e8699127e 0x136a49fc9d30d2a))) (q (q (w 0xe5421e8a018786 0x14742a08a4d86fa 0x24fc0058493017e 0x177402b86031496) (w 0x1a5434885850bca 0x257c52489d3128a 0x25ba49fc12f1332 0x7c44ccc1750d06)) (q (w 0x149c28e812b0a82 0x292e25c86829493 0x7c426d817512de 0x1a44345812b017e) (w 0x1844368496f8926 0x136c06589df0622 0x28fc0ad8906949f 0x21fc43988590bb2))))) (q (q (q (q (w 0x21f44eb86990db6 0x274c348893f0d2a 0x257c09785490646 0xa243418a4e94a3) (w 0x294418d80c1017a 0x26640f881ef045e 0x25bc290854106fa 0x29241e883e50876)) (q (w 0x251449f812f038e 0x257c24986910d16 0x19840814a4993a6 0x28fc0c08a070452) (w 0x21cc442888310e2 0x22c054823f10fe 0x275c34586990db6 0x1a4449f869510fa))) (q (q (w 0xf2c21b80ab00e2 0x10ec19080c109b6 0xd0c037854106fa 0x4bc2a4816707ca) (w 0x292418e89451406 0x2c249812b0a42 0x1faa045c95f13a6 0x168c22e86ab1222)) (q (w 0x2214440882b147e 0x21f4345869910e6 0x22c04289d30d2a 0x136c26e83c90c5e) (w 0x150406086cd06fa 0x4ac2908321063a 0x29244e98493025e 0x10dc4af83e50016)))) (q (q (q (w 0x1482045c9450876 0x136a081c5491312 0xf3a3f5c91501d6 0x40435580310b42) (w 0x1d2437e870b1002 0x13cc0ac827d0596 0x2164415887505d2 0xdf443988851106)) (q (w 0x37405f85210a82 0x1a6409786db09b6 0x1fac42186910d16 0x280e4e9895f0926) (w 0x15d42e9845d1295 0x1bf437987af0faa 0xdb22bac7490e96 0x8fc36d894b8ec6))) (q (q (w 0x1e3c405871a940f 0x19240e6848502de 0x1bf43e987f10bb2 0x5e40be8237140e) (w 0xdf41e485750592 0x14a42a086610cbe 0x141c36d8521142a 0x1a2c44284dd07a2)) (q (w 0x9f4081885902b2 0x1a44441869910e6 0x15d408a89fa8aeb 0x21d4174815904fa) (w 0x221444188591056 0x1a642aa887f10e6 0x1a5443e89d70d16 0x40c4e98691127e)))))))) (q (q (q (q (q (q (q (w 0x10dc4af83e5025e 0x15d64218945010a 0x280a3e9c1811209 0x1f4c43880850aea) (w 0x2214441887505d2 0x1fac421887f10e6 0xf9421b843b0116 0x1a2c34c8945127e)) (q (w 0x1c434a887d0d22 0x124c0818a490156 0x4bc4af800b13a6 0x15042a28a4c8117) (w 0x22c293851d017e 0x274c097800b0926 0x1b4a045c94512be 0x40e18c89ed0562))) (q (q (w 0x1b54081820b03dd 0x1bd439a87f28aeb 0x21c413e81d10c92 0x21fc439888310ea) (w 0x179c4ec46f593ae 0x7ba3e9c6430e6b 0x60440a47f19332 0x21cc442882b10e2)) (q (w 0x251404580830112 0x1a5443e868b0d32 0xa5a045c07113a6 0x289418e87f3867e) (w 0x16429384730dea 0x2402a8057010e 0x24fc09780710116 0x1a4434c894512be)))) (q (q (q (w 0x22e4e9869510fa 0x289c3f887f30205 0x11141f9851b0a2a 0x1a6426b84930916) (w 0x110a081c6910d16 0x3041be83951402 0xc8429082970a82 0x1bd63488699103e)) (q (w 0xdf436784630c21 0x3bc06c47f38d06 0x241a06cc4db0986 0x21fc41585d302be) (w 0x36448a88430db6 0x1b3c2f3861108ce 0xf4434a887d13ae 0x257c22283e50fe6))) (q (q (w 0x1a4404583a30886 0x4bc49f89450d16 0x274c34c8873147e 0x71411f836681b3) (w 0x1d8c3e3858f0b42 0x1d243a786fd0dee 0xa400e82cd05fe 0x12e426d80dd01de)) (q (w 0x14643f98a3f01b2 0xe8c222844307ca 0x7bc37a812b0016 0xd1419f834302ee) (w 0x275c34586db0646 0x1a6443981810d22 0x40c34a887d10e2 0x274c4af89450116))))) (q (q (q (q (w 0x148200ec12f127e 0x2c2a080d98256 0xf941ca83a306fa 0x274c09784410886) (w 0xbfe045894512be 0x24543f5890109b5 0x257c4e983e5086a 0xe8c00546f5928a)) (q (w 0x274c29384450256 0x2056045894512be 0x148418e85410fe1 0x1fc428c85748fe3) (w 0x1a2c34c801d102a 0x251404581030d22 0x4bc49f89d312be 0x4b41f98526803b))) (q (q (w 0x24fc0978103003a 0x22c4a2895f13a6 0xe544d289c4803b 0x40e1f9844509ae) (w 0x111428e83951349 0x23a42d188e48aeb 0x1f543e385d30b1e 0x1d2c3a786f30dee)) (q (w 0x1b4451f85e7059a 0x4bc36d81750d06 0x1a5443e89d70d16 0x1a644398691127e) (w 0x55444746f793a6 0x1bcc40087d50bb2 0xb343a4874b0dfa 0x1844368865b147e)))) (q (q (q (w 0x1a2c09786db0dee 0x24fc43f869113ae 0x21c434c88730302 0xf4400e869510fa) (w 0x274c1ca844308c6 0x257c1f2837d0116 0xc220aac843128a 0x9f40e887811372)) (q (w 0xc8c36d888310ea 0x210c26d80dd02aa 0xe5422186f51286 0x1a442aa854106fa) (w 0x60449f887f0206 0x21f4438869910e6 0x15d41f2801d0d2a 0x257c09789d30116))) (q (q (w 0x1fbc3ec4155928a 0x158c2ec87590de7 0x454441887503a2 0x15d41e881550a42) (w 0x275c4a2895f025e 0x22c348869510fa 0x21fc4e9869910e6 0x7600e8871127e)) (q (w 0x66c0b881730fe5 0xf9428a837d078e 0x122c22284430016 0x7426c84d70926) (w 0x1a543458699127e 0x251404581030d22 0x7609789d312be 0x184436a82bb0d9d)))))) (q (q (q (q (q (w 0x5561be84630fe6 0x1a0c11c82110d9d 0x110c0aa81751332 0x135c245851502ab) (w 0x66e1f286910d16 0x1a2c1be839502a9 0x84411c41558d22 0x83411c43c78416)) (q (w 0xf1c36a8563840e 0x28d418a823c878f 0x136c05f800b0052 0x24fc36a86cf0972) (w 0x274c4a2808b0206 0x257c290801d025e 0x1b4c25c84da8deb 0x7c400583150052))) (q (q (w 0x18ac11c823b12de 0x40c21a86f50c22 0xf940aa819b0a42 0x24fc4e9894512be) (w 0x4bc045801d078e 0x1bd60d9823882ab 0xe8c51a81f1033e 0xf1c0aa844305fe)) (q (w 0x66c08186950d32 0x257c4a2808b003a 0x556097893f13a6 0x8f40d98029033d) (w 0xac434142ff8472 0x7c4528831b0da2 0xbfc0e389990c22 0x110c4a1846309b6)))) (q (q (q (w 0x150428c837d072a 0xf441f2819b02aa 0x1a543458699127e 0x251404581030d22) (w 0x7409789d312be 0x111426b8574803b 0x257c4a2808b003a 0x8f200ec12f13a6)) (q (w 0xaec341408b80b6 0xc2a081c6d50d9e 0x204c3ea412f84fa 0x66e259849882ab) (w 0xc2217fc4630885 0x16e431743c78df6 0x1bde4ab82268aeb 0x1e3a3a4c4bd0da9))) (q (q (w 0x1d3e3b8874b9016 0x22fa3acc80b0f05 0xefc0e247818cba 0x92441c47838782) (w 0x86c125878f911a 0x1e3e416878e8f8f 0xc823eac5e90d8d 0x17a431147d9838e)) (q (w 0x1f1640287c48fdf 0xdf21d0c3a10889 0x5d413747f1896e 0x18d40df85c88fe7) (w 0xef41be48058c5e 0x9b40b8826a902b 0x9b62d081c484d7 0x175a3e9c7d30ba5))))) (q (q (q (q (w 0x1bdc311482d8de6 0x1bf440786c68def 0xc51487708dfb 0x9ec515477186ea) (w 0xaec342488d84e6 0xa4419046858d96 0x223e25c86ce8d97 0xdf23c1c7830755)) (q (w 0x26c42b7403d807a 0x24161f8843c9203 0x14823dac7b502dd 0x1aa2483c527082a) (w 0x1974493c6dd124e 0x250e494856e927f 0x14344a2c7a31039 0x154c29789578dba))) (q (q (w 0x1a4434a858492bf 0xf4c1ec877092df 0xf6610a86ce87a7 0x148428e805d07f5) (w 0x26c619c83689333 0x26e615886510d05 0x184a4cdc99b06d1 0x1bf43d049d38842)) (q (w 0x196c35246fd8a1a 0x17a42e947a18b42 0x27ee2db863693b3 0x280626789a90ae5) (w 0x1dc623f84750ee1 0x1aac11f85a10c6d 0x274a501c2ef06da 0x281e31b862f0422)))) (q (q (q (w 0x285615882bb0631 0x168c279891d0d55 0x28962978510923b 0x270a37ac6f50479) (w 0x11024e1c443004a 0x15ba514c05d00aa 0x177251fc50f131e 0x29361f38a498c06)) (q (w 0x5da527c3230639 0x24642b74a518c02 0x113c30f47978f2e 0x294e03280609233) (w 0x67252ac44b0ae5 0x208c3cd4a578366 0x207436e48238dba 0x296e10581ec94b3))) (q (q (w 0x250a52ec53d1285 0x204c40e4a5f8a5e 0x1b04408c6dd1022 0x1dee3bd8374903b) (w 0x1aaa530c80f0d85 0x298e2d1858d125a 0x299630a820b0bc9 0x280606f81611401)) (q (w 0x20923cdc7b70f35 0x1b741878a678df6 0x1ee43b689b094d3 0x1d463b7875094d7) (w 0x29b636e82cb104a 0x10f2537c1611285 0xeac538c441004e 0x113c3114a73887a))))))) (q (q (q (q (q (q (w 0x29de153866c94eb 0x16324a3c9470db9 0x267c2664a798b46 0x1dd41ba47b38f66) (w 0x29ee01284428eeb 0x25323bcc77906e9 0x246c352494d8402 0x164c0d385b494fb)) (q (w 0x11d41e941a78b1a 0x1d3c1ba4a7f88fe 0x1e9e3db87a68e9f 0x1b72540c12d0a4d) (w 0x35c2614a6794ce 0x29ae535856e9507 0x177c2ee805f07f1 0x299e533830a950b))) (q (q (w 0x251636e89450a1d 0x23ea543c3890859 0x81c0f64a898712 0x3040054a8b8622) (w 0x1a1625e8684951b 0x28924f0c39713c1 0xd444b64a258aa6 0x25ae1a9896a92db)) (q (w 0x297a4b1c88912c5 0x154c51f4a5f8aa6 0x28062728a00947f 0xa376c6ed0005) (w 0x1b8c00146ef8dde 0x1b9e37380028dc7 0x5ba001c6e90005 0x1c740b746e98e36)))) (q (q (q (w 0x1c7638f816e8e37 0x5ba38fc72102dd 0x1dcc1ba416f8e46 0xdd63bb83748e43) (w 0x1b72391c8250db9 0x204c38a46dd9042 0x1c5e3db87168e2b 0x1eea38cc76f0e31)) (q (w 0x202c3be476f9016 0x1c1640587048ee7 0x1c9a386c80b0e19 0x202c39547279016) (w 0x1b8e40686e28e57 0x1c8238dc80d0e35 0x1ffc3734721901a 0x1c763ff871c8dcf))) (q (q (w 0xa3bac7ff0ee9 0x1f9438f40038fca 0xdd63f283748e3f 0x1e42389c7ad0e25) (w 0x1eb437647778f5a 0x1de63d687788ddb 0x1d1a398c7610e61 0x1d8437747478ec2)) (q (w 0x1d8625989b88ddf 0x27d23bec3d7150d 0x1e46309821102e2 0xd7c35347ad900a) (w 0x26ac40086210d86 0x1b7452c89230fda 0x1eee19483688f6f 0x24da3f2c4210c69))))) (q (q (q (q (w 0x16ac49b47ff876a 0x16c0f7480b8b52 0x240638a26901b 0x208649187629027) (w 0x1d12412c9470c45 0xf9453947458dda 0x10f402c83fc9373 0x84430949f58886)) (q (w 0x1842543c62f0c6e 0x1bc2547c6d3042a 0x1fa43614a91866e 0x20841b647e98c46) (w 0xdb448986aa9527 0x18bc11f85a1152b 0x73449b4a978c6a 0x281e2db8a069533))) (q (q (w 0x1482412c5e91049 0x2a7608a8a9b88e6 0xda254fc9ab0d89 0x264c2874aa18eda) (w 0x2a8e41083689327 0x1b0254fca9f14b1 0x26ac28686430b9e 0x141d584428b9f)) (q (w 0x29cc1fe8aa580b2 0x2aa625986d2954f 0x1852555c3450da5 0x29942ee4aad8416) (w 0x2abe012800a94cb 0xf4a50dca1b0d51 0x1f3a1e9c38b0702 0x17f45424ab18ef2)))) (q (q (q (w 0x17dc3bc87e09567 0x16c255ac2030fc3 0x276255bc71b0f9a 0x19742bc892113ce) (w 0x17d42f9893693cf 0x2ae64a3861e8beb 0x19e4547ca8f0d9d 0x2af633c86ce9577)) (q (w 0x1632532c3f114c9 0xaec36a4abf8712 0x2b0620a85dc8577 0x255a243c74f090d) (w 0x4c1c9474f87ae 0x2b0e0d785b092af 0x2b162a5854d06f9 0x223a563c6f10fc5))) (q (q (w 0x98c0bb488f896e 0x5841b44ac984ca 0x2b3622388049597 0x17da567c5e90d81) (w 0xddc54245f78fbe 0xefc1dd862e95a3 0x18d41e2863095a7 0x10bc4ab842c95ab)) (q (w 0x133c007843292af 0x29dc355438b8716 0x10142164a778d4a 0x3c3774ad78816) (w 0x2b66218842d0092 0x122256dc2ed02dd 0x2b7626584cf0166 0x2cc2448ad90f25)))))) (q (q (q (q (q (w 0xfea3c9c4cb099e 0x2b0c3544adf882e 0xb141404ac38d4a 0x2b861a38176858b) (w 0x48c0054ae38c0a 0x1dd43d5853e95cb 0x190c05b84848a7f 0xfac2ee44858c8a)) (q (w 0x1241f147ab8bfe 0x2a573c431085a 0x10444a64ae98926 0x25362d1861f0c4a) (w 0x15ba575c6f10fa1 0x1974567497792ee 0x2bb61e8842e959f 0x2bbe190834303dd))) (q (q (w 0x194636986510635 0x177a3d9c7b30add 0x4a418d464b8c96 0xc74156829695e3) (w 0xf244b94af38642 0x49418e4af58786 0x2a57cc1eb15ef 0x126257dc0ef01d6)) (q (w 0x25fa57ec523018e 0x132a57fc32b1042 0x1a843624b018712 0x204e06488129607) (w 0x17d4176825306cd 0x1b1c36286690cce 0x17ce2f9861e960b 0x31c583c3fb0a45)))) (q (q (q (w 0x2c264cc84990012 0x44408980b901b5 0x2c2e1a181768173 0x28e64938a3906d1) (w 0x2c362a3854306f9 0x17742f284211559 0x1c7439681d8955b 0x2b9c3ac89ac8e5b)) (q (w 0x1be637c895a95cf 0x1f4a2d9cab10b65 0x1484291847307a2 0x2ac62ff85dc8fa7) (w 0xdf2587c5bd06f9 0xdf227bc4fb09ee 0x23f227dc5030a02 0x1472280c4b70836))) (q (q (w 0x278c36a450395fa 0xcac1b448fd8c0a 0x2bf6195897e93c7 0x1b4a524c3eb1491) (w 0x2a588c67b067e 0x27bc3214b138256 0x16842c84b158e06 0x18141a486d4962f)) (q (w 0x2c6e01c81109633 0xf442f14b1d85f6 0x2c7e14381768bc7 0x2c02590c4470c6d) (w 0x208e4118b0188fa 0x18e2591c9ef0e05 0x105c28e4b2584c6 0x106c1be4b278842))))) (q (q (q (q (w 0x2cae034809e9653 0x140a596c6090da1 0x2cbe5328aad06f6 0x1cfa598c3e50a05) (w 0xf8212bc2570e36 0x19ba39fc9ad0eb2 0xa8632186490542 0x2502599c0e31455)) (q (w 0xdf24a0c4bd0966 0xdec5984abb9576 0x269455e837c9663 0x2cbe1f88b2e957b) (w 0x191259acb0d0a45 0xe4259bc66504ea 0xe4626684cb002e 0xfd42f280570881))) (q (q (w 0x2cee3b086d69673 0x32a558c3e71561 0x19743624b3d81a6 0x246e48d856e967f) (w 0x153a5a0c4550e41 0x94c3784b4386f2 0x5f42c74b45849e 0x4b40054b478b56)) (q (w 0xdfc2c64b498256 0x1de43fd866a9697 0x1b0415484a9169b 0x4ac2934b4f8d8e) (w 0xf9c4854b51892a 0x2d4e20b862e9217 0x157a5aac3e70879 0x16f4543455f88be)))) (q (q (q (w 0x14125abc37d08c6 0x18ca5acc37706f6 0x105c3c84b5b8bce 0x2d7640284410f23) (w 0x2012543cb53150d 0xa5419047918f22 0x2d7e138864896a7 0x15ca5b0c7790ff5)) (q (w 0xe942224b6389c6 0x7560ea85d896cb 0x40a53eca7d0ae5 0xdf25b3c37b0c0e) (w 0xdec3084b69883a 0x1aac30e836c96d7 0x260448887630ae6 0x2db64ad87031246))) (q (q (w 0x132a5b7c47d0999 0x19744cd4b7188fa 0x2dce4b4831a9337 0x27d23adc75b0619) (w 0x2dd61bb83bd15ea 0x1d1e14087470ef5 0xc325bbc6750da1 0x32424c4b798df6)) (q (w 0x19a433385f496f7 0x2dfe08b850e96fb 0x2e06374872b03b5 0x33a5c1c1e50639) (w 0x3f425582a5015a 0x4ec28781a903fe 0x26341b4897f027a 0x1ee43d7876d0e32))))))))) (q (q (q (q (q (q (q (q (w 0x12ac39240ad8652 0x4ec0d481ff081e 0x14f453540cf827a 0x4ee177889e81fb) (w 0x5da0ffc1e70641 0xda2152c341067a 0x1b12207c2eb0666 0x12ae1998369054e)) (q (w 0x1c6612082430dd1 0x1c96195897115f9 0x25c6120824302dd 0xc824bfc3e71219) (w 0xc72535c31d055a 0xd1436a4b858252 0x2e26040823a970f 0x17225c5c1e70639))) (q (q (w 0x16142f24b8d8372 0x165c316823a971f 0x2e4604384448b2f 0x2e4e37a819f0479) (w 0x8f25cac2ad0da5 0x31c28e4b97805a 0x12bc2904b998a46 0x196434d4b9b896e)) (q (w 0x104c1fe4b9d8b06 0x15bc4c7850c973f 0x177c20b83f8931f 0x2d8453b4ba18bca) (w 0xd14328852094ef 0x277a328c5490252 0xa5418d4b6184c2 0x110c20a88149747)))) (q (q (q (w 0x4840a548158882 0x21411d4ba5868a 0x29cc34585c8974f 0x2a522cac595077e) (w 0x67a539c24b0b46 0x24b42c84a958b3a 0x2ec0a7492d8d56 0x6e40cf4ba9829a)) (q (w 0x2eb60c882369757 0x2ebe18e80c50631 0x15ba5d8c20d0c69 0x84c0364bb38f5e) (w 0xdf25dac1490296 0x2a1cbc81f072e 0x2ee605f8bb780aa 0x14825ddc1790479))) (q (q (w 0xce442c4bbd934a 0x2f0611d8870977f 0x2f0e04380890015 0x17525e2c4630879) (w 0x1bac3214bc78bce 0xac414b46eb8b26 0x1e1638e87849793 0x2f2e0b8825b13b5)) (q (w 0xd3a5e6c41308dd 0x26741b64bcf855a 0x148c2588b28933b 0x5c40f84b298a4e) (w 0x16c51a8b93033e 0x2e7c2214bd19726 0x2f4e0fb8a2a973f 0x28d25eac1e515e5))))) (q (q (q (q (w 0xb8c4ce4bd7832a 0x2f66068810c933b 0x296e2f28a5b0bb9 0x164a5edc3c10215) (w 0xeec5944bdd86fe 0x17925efc4450882 0x11cc3244be187e2 0x2f962bc864297c7)) (q (w 0x191a5f3c72b0dd1 0x1cf41124be9848a 0x2fb613e82c897d7 0x18525f7c3d10bb1) (w 0x9143244bf1842a 0x924195836a97e7 0x2bbe577831a97eb 0x2a0424c84b10a45))) (q (q (w 0x2fe6258849897ef 0x2ef217fc39905fd 0x2aa61bc85411552 0xd5c139832d0611) (w 0xd5e2bc88d0865b 0xeaa5fdc3bf0755 0x15e43224bfd877a 0x30062de862e97ff)) (q (w 0x300e2ef84170bc9 0x301643b80751055 0x221a603c4530c49 0x15ba604c87b0a5e) (w 0x18042ef4c0b8a7a 0x303e0ad8858981b 0x300c2ef8bf10639 0xf1e1e3872297e3)))) (q (q (q (w 0x1bb43974c118656 0x261e4c388728e5f 0x9402a8baf0015 0x304e18e8239046e) (w 0x1545574c1583ba 0x126a557c239046e 0x5da28bc5170962 0x12f43414c1783ba)) (q (w 0xc6260cc6d50da2 0x21d4102820d05a2 0xb4c11b42d182ee 0x21d40bb81dd05a2) (w 0xf561ea86a685a3 0xbcc4e7835105a1 0x1baa168c93505ea 0x1aa2375c38908fa))) (q (q (w 0x324293491b9236 0x307615983189837 0x307e0dd81b5046d 0x1a0a610c34313d9) (w 0x18245e547498e92 0x77c30285de9847 0x7742b1831c984b 0x30761558c1c8ac7)) (q (w 0x22e2340c7490d01 0x21ba3a4c45108ba 0x2102613c52f0a62 0x2472614c86d09e6) (w 0x10ba48ec15f08ba 0x17f43184c2b937a 0x1bc43df857c985b 0x30c61eb842c985f)))))) (q (q (q (q (q (w 0x241e293890707f5 0x30ce50e82970635 0x309c431853d11b1 0x30d63c088ba984f) (w 0x1974330880b11c5 0x30e632e88e6986f 0x1b4261dc6db1235 0x1e5c5b74c3d8ce2)) (q (w 0x30fe2bc88988f2f 0xc62620c4210c21 0x79c5d04c43867e 0x31160f385e49743) (w 0x1b4a5cec68f1739 0xadc620c6d11882 0x8dc0f389f0988f 0x312e0c78b889893))) (q (q (w 0x7740f2800b02ee 0x20403e800a989b 0x31366268239189f 0x9740c780810469) (w 0x314e2f0887e98a3 0x89c21781c707ae 0x315643889cf00ea 0x315e01180290475)) (q (w 0x5da62cc20b02ed 0x317612f8c5b84b6 0x2b1420d89a50a9d 0x84460a4c5f897a) (w 0x77c6064c61842a 0xa8c20587fe98c7 0x1b0430f81fd0352 0x148a3ffc6210d86)))) (q (q (q (w 0x319e1fb8c65824e 0x7c2634c44f0ae1 0x1882635c23b00ae 0x31be1258c6d8b46) (w 0x2e12638c03b0215 0x2c41624b85868a 0xaec51d42c5853a 0x317c36a42bb8bfa)) (q (w 0x16dc3184c5f8da2 0x26f45768c548b6f 0x15c43dc87af0e7a 0x96c4388c0502c6) (w 0x21dc00e8447047e 0x1d54235882b08c6 0x14a4231846b06ee 0x1be23aac6090daa))) (q (q (w 0x21ec2a4885902b2 0x182436a85290eaa 0x11ac415801d088e 0x5641068ad482b3) (w 0x96c4e741598c12 0x566304815915aa 0x23cc0e888fd10fd 0xc8c2378bcd0836)) (q (w 0x55c1a1887506a2 0x924602834910b2 0x18240ac8c5f1056 0x148c5cc8aae8eab) (w 0x26042b8853110f6 0x11bc5e6841b12b6 0x111c3aa8871003a 0x21d41a8820d040e))))) (q (q (q (q (w 0x216441581570686 0x18240ac8c5f0692 0x21e42718a7c88df 0x276c32d87558d2a) (w 0x150455e86cf110a 0x742af845f088e 0x250a22fc6310b42 0x14c408b8571015a)) (q (w 0x7422f887b015b 0x5c4415815708de 0xd2442c820d088e 0x317c1a1887506a2) (w 0x2b20abc60902b2 0x1a5443c40ad82b6 0x16843aa445f89c6 0x196c442863113b6))) (q (q (w 0x21ec55e85410d9e 0x741be815b015a 0x21641a8815708d2 0xd0c1a4820d10ea) (w 0x5c4223815918be 0xcfc36840ad8c12 0x27bc32441578cf6 0x11f449a82710e06)) (q (w 0x21e444189d7057e 0x1a3434586870d66 0x12fc344887d0c6e 0x21ec00e85070a9e) (w 0x18dc2de89a5158a 0x2c44210833f0cf6 0x24aa0acc1570bfa 0x24d4421816109ca)))) (q (q (q (w 0x1a3434582f910f2 0x189c28086b5003a 0x13945d9446f888e 0x24d4421892302c2) (w 0x29ba25fc01d05f2 0x210c3aac01d06a6 0x1ad426e88fd89f6 0x1a2c4398879097e)) (q (w 0x12fe294867b0d1a 0x108423781590c52 0x56633d8b1102ae 0x18dc36481bb0d69) (w 0x23f2237c5bf0c5e 0x1374280862f0c0e 0x268a47ec5290b7e 0x15c42af87b9180a))) (q (q (w 0x1ad40b181810cf2 0x6ec4158871135e 0x16fc11f8ac918ba 0x1d524d1c44710e6) (w 0x1ad417d884309ca 0x11bc4d186310d92 0x21cc43c887d11fa 0x74346868b0d12)) (q (w 0x1b4a237c5bf0a52 0xbec089837d0982 0x210c23583450072 0x56c0b0882b10b2) (w 0x69a3aac15102c6 0x1fe43e782a1098e 0x129c27083750ef2 0x1d542b8892b080a))))))) (q (q (q (q (q (q (w 0x1bcc12287af0ba6 0x1b7452c89231272 0x1a7430b86b7126a 0x10742f384470d1a) (w 0x220c4eb86370c62 0x16fc616887f0d0e 0x21e42aa868910fa 0x24e45ee41a78d16)) (q (w 0x181c1be86dd079e 0xa864b9862f13ae 0x2e41c48a011085 0x157c5c3887702d2) (w 0x7415084470c56 0x26bc35a81810cf2 0x31740dd81bd10e2 0x11bc2df81a71592))) (q (q (w 0x21e434688730d0e 0x2e6344887d0d16 0x740ad82e31545 0x13ec42c89351086) (w 0x1b4c3038323068a 0x21cc05c86af0d9e 0x20aa05cc46f0d1a 0x2c8c32241a78492)) (q (w 0x56405c81768543 0x220c4eb82a08173 0x17c62e81ec82b3 0x17f42ef85dd185a) (w 0x21cc43e827d02b2 0x5cc3468a410d12 0x19c4441865b0b7e 0x1a344c380b910ea)))) (q (q (q (w 0x29b20acc01d0172 0x220c421827d01be 0x1a1c16d82fb10f2 0x21d40ac86b50d16) (w 0x16fc346898710e6 0x12fa0acc01d0172 0x1b4436982a18c0e 0x12fe33d86b50566)) (q (w 0x275c338c5fd0da1 0x27bc18586490646 0x2dfc3d487a50df6 0x21ec42c847d022e) (w 0x220c29489a5158a 0x29642398bf28eab 0xae4303837d0986 0x28ec36986cf13ae))) (q (q (w 0x9f444185550eaa 0x21cc4c388791106 0x16f4346868b0d0e 0x19ec344887d097e) (w 0x2e443a815902ee 0x18ba25fc6b102b3 0xa8436844c38d9a 0xa8628084c30cf6)) (q (w 0x564150846f02ed 0x6044ce42a1897e 0x37c415887102c6 0x261c11f8ac918ba) (w 0x1a3443e863710e6 0x13ec43c88430d12 0x1abc367860709ee 0x58c4ca857288df))))) (q (q (q (q (w 0x137462f8323003a 0x18ac41583c3088e 0x11bc43a823f1592 0x18ae34688728987) (w 0x1ee43b6836905c6 0xc8c1a881610ae6 0x210c00e86790da6 0x18c430384fb06fa)) (q (w 0x111c26e88750986 0x56405c846f0786 0x1b3a237c2a1097e 0xb8c53644bf8cf6) (w 0x21cc44180df04fa 0x741a8868d0d0e 0x13dc27d88791086 0xa8423784bf0c0e))) (q (q (w 0x2e605c887502b2 0x21640ad82ef1545 0x1b4c191834706a2 0xd44537415990ea) (w 0x210c0ac852909d2 0x56643c888510ea 0x14a443c84e914dd 0x210c19f88850da6)) (q (w 0x21ea150c0b902b2 0x1964441446f87ae 0x130e4eb887c897f 0x27942ea86970d26) (w 0x13a40b0856f0f5e 0xc640e3887f0a52 0x17f41508935050e 0xcfc36986d10bce)))) (q (q (q (w 0x2e4442887902b2 0xf5c28841599086 0x13de34c89348543 0xcfc369852914dd) (w 0x11ac1be46af89e6 0x2e435788848d63 0x5660ac84f71086 0x2ae227bc1290a41)) (q (w 0xd1c36946af8bd2 0x1e960e885d48eab 0x18d23d4c3f70015 0x1ff433640ad815a) (w 0x23f602e81368f9f 0x11024c3c68d1109 0xd2436c499587e2 0xb8c549499d958a))) (q (q (w 0x24ec36e49a382c2 0xb44086493b8af2 0x280634c8878935f 0x29f627184e510a9) (w 0x1fa255cc4f31091 0x2ae44654aed8bd2 0x15c11b4ab994fa 0x2dfe0c681769647)) (q (w 0x22145c3c4e310f1 0x8ea5d9c68d0d32 0x1a3c4414b239646 0x6fc0dc823a979b) (w 0xddc1fe88fe97bb 0x30b62df89f097e7 0x16ca398c7310f0d 0x14c03743818702)))))) (q (q (q (q (q (w 0x315606a81128b67 0xdf2639c65b057d 0xbe462a4c758cfe 0xf340894c7789f6) (w 0x145a63cc5c90792 0xb454a4517818e 0x31ee2318c00952b 0x1df25b7c55916dd)) (q (w 0x156c580477d8ab6 0x2dd61e18b749603 0x1c92411c55b1045 0xd545fa472586a2) (w 0x205625b881497eb 0xe02616c1711859 0x15741c543818712 0x26e61bb89b88717))) (q (q (w 0x2bfa479c35511e5 0xd446084aff86a2 0x268e1a989a29823 0x29ca61bc65f186d) (w 0x1c07b4a7386aa 0x15645b840f581ea 0x15662ab8c6881ef 0x1d3a5b8c00917a9)) (q (w 0xca440c474f8ab6 0x31a6105861097ab 0x31f602e851907f9 0x163a63fc203126d) (w 0xfc45ef4c818af2 0x32162f589369907 0x166601685991755 0x321e45f8451107d)))) (q (q (q (w 0x3226414845110bd 0x17c105c20b03e1 0x2c8c1054c8b8bb6 0xe242c8420b846e) (w 0x22fc1c488e2991b 0x65c0c689da991f 0x238c2d188f69923 0x325634988829927)) (q (w 0x7b264bc0850885 0x7b62ef85dd00be 0x2a0c3c729030d 0x2f5c0054c99832a) (w 0x2f5e22083f307e2 0x25ea64dc0870015 0x3dc43d4c9d8112 0x328634b887c993f))) (q (q (w 0x300c30a4ca38712 0x168c4744ca58bbe 0xfd43704ca791b6 0x19744664ca9800a) (w 0xf5c2ec4cab9192 0x32c257810e995b 0x79c60940d381a6 0x2b630480ac995f)) (q (w 0x8da658c0bf0261 0x108c0374cb383be 0x32de0c682d8996b 0x18d465cc4370bb9) (w 0x32f605f831a9977 0x1c05f819d05b1 0x330630486d4997f 0x2cb2661c47d0c85))))) (q (q (q (q (w 0x10c2340c6090d02 0x197447647898f12 0x28643104b2d91e2 0x28662bc85a30c8a) (w 0x1d7a662c68b10f1 0x197444f475f8e3e 0x33261c78882998f 0xafc0f280bb0261)) (q (w 0x4c2665c3190636 0x33365d7831d00ba 0x21e443e89d7157d 0x2ebc3438296957f) (w 0x168c3534ccf8632 0x4ac60d831a99a3 0x2d960448b649837 0x1612669c28b1105))) (q (q (w 0xc3884cd58332 0x335e09485228e23 0x1c1e371870701c9 0x3326349868d1991) (w 0x8e266cc3f71501 0xd0458f4cdb84c2 0x8f266ec321063a 0x97458f4cdf8102)) (q (w 0x65404082d90476 0xa4418c4ce181da 0x318452185de99c7 0x33961a8887503ce) (w 0x2a673cc5d139d 0x8c5dc4ce98102 0x1b4c34686829773 0x5cc308837b0842)))) (q (q (q (w 0x2e3a675c69302e2 0x1c421783d10d2e 0x26f467581e712a2 0x1b6c22986230fce) (w 0x24d40c68693047e 0x97c440835110ea 0x2f0a5c7c5e7139e 0x21d40f38951175e)) (q (w 0x2e3c43b8ceb06a2 0x273c12f8935031a 0x79c5218ca4971f 0xd4443a8b8f0c1e) (w 0x273c12f893502e2 0x190c25087fe971f 0x1f9c40786a50d4e 0x1f5c4f2891113de))) (q (q (w 0x17a44eb85a30baa 0x2a3ebc88310fe 0x1f5c44247ff98ae 0x1f5e443868d1992) (w 0x179c2d186311101 0x1bcc40085d50d56 0x1e6644287990f2a 0xe3c2d181591101)) (q (w 0x21d436d86a90d56 0x221416882db06a2 0xe141ba4159856e 0xa0440587430b1a) (w 0x190c32280b708ee 0x1b44443838f0be2 0x17642ea85e7080e 0x20043e089e51036)))))))) (q (q (q (q (q (q (q (w 0xa6c15b82b302b2 0x7740e3835302ee 0x21f44eb888310fe 0xd4443a81e70d2e) (w 0x22142748693139e 0x21e416888430d1a 0x247a0acc9350d32 0x2e9c21e882b088e)) (q (w 0xdfc40388770fda 0x168c53186ab157e 0xf442f386311102 0x1f044f285d90baa) (w 0x21d44da89d710fe 0x15ca1bac87d06a2 0x328c43b8ba7141e 0x111c34c88790db6))) (q (q (w 0x4ac5e143858c6e 0x11cc43d88770a4e 0xe1426580f70862 0x220c1a888750db6) (w 0x1c434c88790d26 0xe1631b84470476 0x1e341c2843707f5 0x181c2f385d50fb6)) (q (w 0x168c44086310c6e 0x200435486ab1992 0x275c3cc83750f5e 0x26d4591823b10fe) (w 0x21d40e081bb139e 0x21f416982db06a2 0x21e427486930d2e 0x221416888430d32)))) (q (q (q (w 0x273a0acc1c702b2 0x56460e8303183e 0xd4443a89350d1a 0x262c42c415985a2) (w 0xb4e2748b6e85a3 0x310460c8b6b0d05 0x19121c2c2b706eb 0x317411b44c38986)) (q (w 0x1e6634689348e87 0x1b6c2998993167d 0x201e19f8b0a8fb7 0x220c23e87db110e) (w 0x21ec3498879031a 0x4ac34c82d910b2 0xc8c08a80bf0242 0x22140ac8baf0642))) (q (q (w 0x21d449a828f0f32 0x11f43ed481b86a2 0x206e40d89ce8fb7 0x49448fcc99139d) (w 0x264e49a835110ea 0x1f6c43d812d123d 0xc8c3cc8885110e 0x21e43498883022a)) (q (w 0x264c42c89350d32 0x206c1a888750642 0xcfc1a18b7e8fb7 0xd4443a87db139e) (w 0x8c5db47db926a 0x247c11e89ce923f 0x24d40ac87db05b2 0xd4443a83211036))))) (q (q (q (q (w 0x8d403e882a8fb7 0x1e2248fc23f04aa 0x20ac603838908a6 0x8fc12e85a310ee) (w 0x21f443c80711786 0x1a5c34c823d046e 0x2c7c0c687431102 0x1e6444286db0686)) (q (w 0x1f6c49a82871036 0x314a3c4c35110ea 0x114c3f485e70bd2 0x247c02c807d1056) (w 0x1fa640d8bc310ee 0x9542298aed10fd 0x3144521882b17e2 0xc4c19187e90016))) (q (q (w 0x220c3c4838f110e 0x1d0c44087990522 0x21d449a87db050e 0x206c5e1887706a2) (w 0x2c7c106823688a7 0x21d449a87db08a6 0x17a450c445386a2 0x254443e823f10fe)) (q (w 0x220422989c7046a 0xa1c13888850e86 0x220c3c4838f110e 0x21d449a87db0522) (w 0x2202229c79906a2 0x24e42c785a31796 0x8544eb86450fee 0x65c58f887d19ca)))) (q (q (q (w 0xe3c2298179031a 0x9c43cc88850f12 0x24d43ed82911106 0x24d2229c35110ea) (w 0x114c4e747438d2e 0x1e2601182d888a7 0xd4443a8c5d1825 0x21d23edc9cf08a6)) (q (w 0x114c49a835113ba 0x168c44087db8fb6 0xc623f4c799110a 0x247e1a8887508a6) (w 0x264e1ba82111831 0x26d665282110bbd 0x2abc12e8b8f1055 0x24d46728b1f0bbe))) (q (q (w 0xd4443a831d1036 0x61a4e3c9cf08a6 0x17b400c81878e36 0x24e450c858f14f2) (w 0x1fdc1ae82eb05da 0x21fc4eb864507aa 0x247c1388355138e 0x16143f487db1102)) (q (w 0x1e6444282c10b12 0x24d42298ce31106 0x24d4650835110ea 0x271c4c98aae86bb) (w 0x185c4e787430b0a 0xc64143831d1036 0x338c441835d071e 0x21d449a84530f32)))))) (q (q (q (q (q (w 0x2abc4e7435d86a2 0xa1c1ae888119ce 0x206c2298319063a 0xd7649a835110ea) (w 0xf561e8852710f5 0x71c44083750fad 0xd4443a81e703ba 0x1a5c43e868d06ba)) (q (w 0x6c0e24453926a 0x2c2298ce70476 0xa1c1478b1f05aa 0x7940ee893502b2) (w 0x6e1a8887506ba 0x8ec3a1cbb905b1 0x5640bb8ce7031a 0x21d41ae81dd126a))) (q (q (w 0x8cc3a1479986a2 0x8ce1ae893502b2 0xe241e8844510ed 0x1e544f284cf0bb2) (w 0x1d0e1ae81c70db6 0x3fc35480cd18e5 0x5743a1870b1002 0x210c41582ef09d2)) (q (w 0x37401580ed04c2 0x5640ca82d90476 0x273c0f3887f126a 0x3361ae835110ea) (w 0x1bac33f855f10ed 0x8b432d89f10c6e 0xb6443d8ccb02f2 0x2c05f81210256)))) (q (q (q (w 0x24d40ac8799019a 0xd740f381e503ba 0xd4443a831b0466 0x330c43d40ff939e) (w 0x2c3e1812b048a 0x24d40bc81950b1e 0xd4443a835d03ca 0x1aa43a1880082bb)) (q (w 0xac42182ef09d2 0x2fc137800b19c2 0x57416c823b01ba 0x168c0b98c410cb6) (w 0x3fc44084530fae 0x56400d831b0466 0x21fc0f281dd038e 0x21e434688851106))) (q (q (w 0x1a5c43e89d70d32 0x21d44e781e7126a 0x57200dc35d06a2 0x4ac16c8ccb0cb6) (w 0x33400580bf0242 0x8cc5ee85c502ee 0x77449a81590636 0x21d41ae89cf03ca)) (q (w 0x1684442887d06a2 0x3fe2f38804819b 0x55421885d5088e 0xe243e487c30f1a) (w 0x2240388877157e 0x114c0058bdd0b82 0x334143828f163e 0x21e44eb801b0b42))))) (q (q (q (q (w 0x1a5c346869910fa 0x7740e389350db6 0x273c0f3887f03ca 0x220c1ae835110ea) (w 0xe3c1a288588037 0x20041b786a902a6 0xbbc27487430ec6 0x221411f884313ae)) (q (w 0x8c01580ed10fa 0x1a5c34680dd18ae 0x65434c82d910f2 0x79c43f893502b2) (w 0xc441918883139e 0xd4443a835d0036 0x1d8c1bf8742819b 0x54c440836f14c6))) (q (q (w 0xd1419f885919ce 0x21d44e781e710fe 0x8fc191835d06a2 0x1a3444284e905de) (w 0xb4c43d415d926a 0x14a440080d90f2a 0x221c6648a1b0d52 0xbbc274815d0467)) (q (w 0x30c074823b1086 0xc8c44180dd05ae 0x794066800b0036 0x21d44e781e713ae) (w 0x1a34442835d06a2 0x27dc648415d926a 0x5dc19f87d71102 0x7740e3818d045a)))) (q (q (q (w 0xd741a8887503ce 0xb5e49a868d0b12 0x13a41a8823310e9 0x8ce49a868d110a) (w 0x17621b7c3d10a4d 0x1e544f282d307aa 0x9b2169c35d038e 0x200408086ab0062)) (q (w 0x5dc0a982d30e16 0x8cc1a2833f10b2 0x210c11782ef09d2 0x37406180e902ba) (w 0x1a3444282d705b2 0x21fc0ee893502b2 0xc5418883231106 0x794066800b0036))) (q (q (w 0x21d44e781e713ae 0x21e4650835d06a2 0x24d434989350d32 0x15c02f84408037) (w 0xa4414383748063 0x4064088b3e819b 0x54e4eb85a30b1d 0x566271869110f1)) (q (w 0x21da0aec12b155d 0xe243c942338712 0xb4e343888284db 0xc6a16bc27d0595) (w 0xf64369435d867e 0xf660ee8bae87ab 0xdf2229c579119d 0xd445f644e988d2))))))) (q (q (q (q (q (q (w 0x1bae08b88588db7 0x1c2e113873b085d 0x238239dcbeb0e45 0x18da3a1c89f0302) (w 0xd4436e479388ce 0x8940238bd28f33 0xd4453347c38452 0x1f5e0ee8a228f93)) (q (w 0xb3a3edc24b06d5 0x108c30a47e984f6 0x694153816e8847 0x2840de82688c2b) (w 0xb9454941bd814a 0x1d6e3ad85108fef 0x204610b82110149 0x1b0a40dc18f0475))) (q (q (w 0x14d43bc491f8402 0x27761778aca938f 0x2e124f2c3331521 0x11542f949f783ce) (w 0x286610a8c128be7 0x202a50dcb450ff9 0x11c0ed4a238a72 0x299e12e817694c7)) (q (w 0x14d43bd4a9184b2 0x286c3354a938a72 0xfdc2f242a7854e 0x89453182289437) (w 0x29562778a5494c7 0x30ba4e3c539138d 0x1dea55fc65d0cd2 0x440c54acb8b5a)))) (q (q (q (w 0xc6a0c5c225044e 0x540c44aed8512 0x2cfe090800a9617 0x51a243c0b5090d) (w 0x48418d4b6b80ca 0x1a9c35d862096ff 0x1ba4393818a971f 0x2ede0e38bee8317)) (q (w 0x15c25dcc6f30ba9 0x65411d4bd38a5e 0x250a5f6c08917d7 0x2a4c491880f1606) (w 0x103c1b48a550de2 0x248c3b189230f5e 0x2fbe1f88a709607 0x2ede1908bb70a45))) (q (q (w 0x2fc603f83f30881 0x1c8a2fbc71d0bed 0xf9c2f0471d96f2 0xfac2f043e78bfe) (w 0xec1be4b798bfe 0x20141df862e980f 0x2f4e22e8bd2985f 0x1dea629c0d101f1)) (q (w 0x2b544d24c7389d6 0x2eae0128baa9923 0x1ba2337c4a30cdd 0x196c51d47278e4e) (w 0x4be1a8812e9933 0x16d2650c5af1455 0x328e2c785930766 0x18d44ef842106f9))))) (q (q (q (q (w 0xb9c0bd82c89987 0x33862bf858e9997 0xf1a671c4ef0ad9 0x157a1e3c35103a2) (w 0x19bc3244ce58cf2 0x1ff42bd866f8c8a 0x339e37486f10ede 0x5bc2bd86610c89)) (q (w 0x724112457b8f7a 0x33ae33986d28f7b 0x330a676c5fd0c69 0x16c5ef4cc3896e) (w 0x25c2677c5e50eba 0x1e7c27a4cf1938e 0x8442f044f58e42 0x182c587479f840a))) (q (q (w 0x1ac2305c6350c6e 0x182e30586b188d2 0xf8c1c1844b0859 0x292216c7870ef6) (w 0xacc3684b0f80d2 0x15e43244cf3856e 0x18d456a8c5e99eb 0x33e6074800a99ef)) (q (w 0x19b22bac46b0ae9 0x12a635386ab0952 0xbb4563cac70bf5 0x33f620385fa99f7) (w 0x1ea67fc3d1087d 0x176203dc6e70dfe 0x1bfe2bc8a5902aa 0x340637887d11945)))) (q (q (q (w 0x248a681c24b15fd 0x17041be4d0586a2 0x34261798c549a0f 0x21be435865d10dd) (w 0x27c2685c2e510b5 0x9243fa4d0d83ba 0x2bde0f28af68feb 0x15c427184511179)) (q (w 0x81c1a74d0f8ade 0x1b1a688c31b0642 0xb744b88779081a 0x3456044823a9a27) (w 0xdb268bcaaf10e1 0xcea128c2e104a2 0x14bc362433b8ebe 0x34661c481b08ebf))) (q (q (w 0x16da66fc1e719bd 0x182a2dbc215041a 0x22411e460b84c6 0x15bc271883c9a37) (w 0x32245b14d0f9a1e 0x321c5b14d1d90da 0x343c68e853d11ee 0x20c4227883896c7)) (q (w 0x14bc54f47498e92 0x16fc13286369063 0x96411c4a9f88ce 0x211268ec1dd1a1f) (w 0x210a09dca370276 0x63411d40df81be 0x92c40c484584ba 0x251e4a38624946f)))))) (q (q (q (q (w 0x2b141be86070da9 0x26860c089a09a3f 0x24ea690c0ed19f1 0x3302691c1810712) (w 0xb944174d258686 0xda41248d27907a 0x170431b4d2986d6 0x2c862d08b209a57)) (q (w 0x2b7e02f85db15bd 0x36a53ac24b14e9 0x20ca696c0bb0982 0x23c2419c83f0a5e) (w 0x25c2697c8690672 0x14dc3bd4d318ef2 0xbac6984d338a76 0x34de19c81009a6b))) (q (q (w 0x144428680b50dbd 0x10a603c80770852 0x21f2178c75305e1 0xd246604753979a) (w 0x34e61d78adc9983 0x34ee45c8ced116d 0x34f64348ced10cd 0x221443982e51545)) (q (w 0x1b142068ab49547 0x98c5874ab58d82 0x1e8c2018510961f 0x34fe2968a590df2) (w 0x4c26a0c0690299 0x34ba098c005000e 0xd726a1c36912b2 0x2a4a6a2c177163e)))) (q (q (q (w 0xd246a04d4793ca 0x352627d81129a83 0x23f62128ba911f9 0x150c6a5c0d70291) (w 0x353e06a81089a9b 0x43258dc2f51635 0xedc5a64d5181aa 0x2dfe1478b7e969b)) (q (w 0x354e13285c10f25 0x2b126aac29b12e1 0x355e08681090796 0x8626acc0650141) (w 0x180603481e30c02 0x1f2247ec8fd0299 0x1c3c08e4d5b84fa 0x220205ac0b50dce))) (q (q (w 0x58c414411d8c42 0xa444414d5d82b6 0x357e0c0887c8523 0x3232671c44b19c5) (w 0x138c3554c8d8302 0x14040a44d6185ca 0x342e685886c9ac7 0x224e44982e51179)) (q (w 0x19226b2c5490da9 0x2f526b3c27d08fa 0x1c40524d6982b6 0x14bc4684d6b847e) (w 0x84c0a448d191d6 0x194005434d869a 0x2b610680ac9adb 0x46608c811b0dd9)))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220453289410566),(13,63),(14,95),(24,114363102224523),(30,954875282531164297),(40,6494024117452704669832),(61,2877773149089082458118),(69,788221204657979531),(86,139104395698349),(90,3062420740409147867142),(92,139104932995244),(102,5132063720527541265758797658742956),(103,386576056749472643801173466243810168381466),(105,527418073891008798754985894024),(108,990912328639144083),(111,83568722632727),(122,117659959230615),(123,12618090910408166268998),(126,37782400247193874932695069),(127,9150670554527931367533),(128,37783396492988639789695036),(129,9335169527061367455956),(140,1824007880823758854),(142,1657456611516284976),(151,11585073225236054728730),(152,119857237680263),(153,119859250954395),(154,3383607),(157,136351656902713),(161,121508719665298),(169,108207790133549827401506854),(170,3416427),(171,1139547610761617589),(172,16308445273),(174,8080516174183870578843),(182,1761382),(183,222104838832168),(195,16322417233370934451429382),(197,50180425800181033961131493015947657256),(205,1103514963975757970),(211,9664077871),(216,13208332681418425950255),(222,594274089419844137426158207116),(234,13355924648406880313355),(246,8707921672960638042284),(255,1058448728716075162),(261,8744810635517526139046),(281,113256610586695),(290,3416435),(296,11806195460590331494417),(299,33851841631294956146851856),(309,131953275027600),(310,465561775529117577133050984819696410951759),(321,34456378341592113233592338),(328,102816619585650),(336,104576031423286146071388186),(338,103916399558813),(339,36272091640024608841080881),(349,1139543212648267957),(354,1378133375638200343),(360,102814740168732),(361,2039922),(363,93695994050526330485137430),(376,118479157797546218477649944),(383,1085481323139809415),(384,11806195461140489961489),(406,11585118260682304167978),(413,37478951172067865624117276),(422,5111711970866114490478215791067284),(427,8634058074443668545626),(430,1139513522210095258),(439,120410617364555),(442,626472622208523650349258932396),(448,297137346941367964621597106216),(450,5132063722038993922395282962063532),(453,103375480398456633684475911),(455,138555109056627),(456,6937391252185562137352696987500616),(459,76473081472792229632860314),(464,1040449725315760270),(483,3948026603128125538351),(489,27506272508047443628711954),(490,139104597278893),(492,846779546028318867),(499,1085496716705767594),(519,11806479223652149010464),(529,1135039063398908045),(532,7890714018740836649791160720941071),(534,67797402372312750812764709444739760138),(553,8486484121854260568154),(559,15503138905),(567,119853948723275),(578,916177787583101432530488442964),(579,34457559077345613054541851),(594,1761334),(596,931043344219167655751412285492),(597,114859759342597480827494432),(607,1099002567986659442),(609,111834567592453638510764082),(618,131949784834155),(628,1085484072456224913),(634,36271058496239748084465688),(635,990912328639144093),(637,136903761952921),(640,14832836817),(641,8929215044004330766538),(651,133055739748507),(671,37480131907821365445066780),(680,13356523642002942476362),(684,1585329197416046624),(687,132505379938511),(688,129207784136843),(689,842269349196808334),(698,1085497268072161425),(701,8195009592078595304595239553302568),(714,8597119600884155211944),(715,8892380109248801398926),(716,128106460790951),(729,918845935957803149),(731,1121528813870096557),(743,567652471836953652352421959925243681923154),(753,1062978719843696715),(761,1657393389933232205),(762,37783101318056363772248104),(763,33853944816841031007174696),(768,596758130264273693579135918225),(773,1121528812594897041),(778,1819518574713471015),(789,2039862),(805,1103515515208163498),(808,1139544311085883549),(823,921139219441970303187357696050),(824,1139544862318485692),(832,76473708765689468830515373),(834,136355885326525),(855,37783101309060161110409278),(856,132505379938449),(869,1094477526070542490),(877,11437499272096421175334),(878,28454928446),(879,213856219643910),(880,8486466158039661658246),(881,216055242899462),(882,91277847263391892178780174),(883,218254266155014),(884,213308745809960),(885,85768014356507),(886,222652312666118),(887,224851335921670),(888,224853617901608),(889,3481963),(890,96218677321870),(891,279807092827383838476777897998),(892,423388947876921376),(893,3547451),(894,309517654286876930768894509116),(895,34760565381074806249078826),(896,3514641),(897,28186492990),(898,3186967),(899,1992356458997280227334),(901,1906744597028558015456429025345550),(902,3186971),(904,155582103371782),(905,3318043),(906,3416349),(907,3514653),(908,213308745850927),(909,216057524879400),(910,3468267142023601274906),(911,220455571390504),(912,216059672625224),(913,28991799358),(914,4611951757196500664346),(915,162181455118376),(917,3186987),(918,32038452888361113923944458),(919,164378196393990),(920,2711851),(921,1058466322848465038),(922,139102985822317),(923,1761400),(924,20334755902),(925,3468267135425726201894),(926,3547439),(927,32039633624114613744893962),(928,3186995),(929,9150620988537844391975),(930,168776242905094),(931,207996898847108949220239237138),(932,131955220938833),(933,3187027),(934,1117021357562339383),(935,3948017612972844769342),(936,3547447),(937,933990),(938,1139544860908757149),(939,3416379),(940,3187019),(941,1906774311216278323433512003518490),(942,129207784038539),(943,1711436585662898236),(944,136355885244595),(946,37783211921947516931080224),(950,3547457),(951,3187043),(952,27506272503542194532073478),(953,3187015),(954,218258695880776),(955,3318099),(956,222656742391880),(957,224306009833544),(958,100949254004974105169363023),(960,9298086821201158496334),(961,569517102945257209550647640198),(962,181972664418344),(964,6789226075724599910535),(965,3481935),(966,3514703),(967,131953073455153),(968,623996742093032377856596467912),(969,1085495067438088337),(970,3383639),(971,284754622187009192525402734614),(972,28454928443),(973,3514711),(975,129206173704365),(976,1693488165703065688),(977,3416411),(978,13355929156955920621615),(979,3514715),(980,1058466322579603590),(981,1085496717980950733),(982,623996742093032377856596476104),(985,28413151358217949630693398),(986,34456525915544702910005266),(987,309521584107542002496432750654),(989,11806195462790361382941),(990,91276187042908412123127846),(992,3383655),(993,50179614501320403205255507223513284614),(994,3449191),(995,131951059410991),(996,423371354281492506),(997,1761394),(999,15053101674829869383732),(1001,7505387898412236316570225952514146),(1002,14020088508102268911676),(1003,6899915548466362048683),(1004,102816283836459),(1005,11806425148020893278240),(1008,33853944816845430664527916),(1010,1085489020191482032),(1012,93694038682141518159069203),(1013,7933045819780329840787),(1014,3481969),(1015,13577366650333239574576),(1016,121510599164104),(1017,1080963428250878096),(1018,96718529960489588309098513),(1019,4464535438291236159520),(1023,792729751819272330),(1025,93469629595694),(1026,9150670557827942711496),(1027,139100906021032),(1029,36573880323514957748928556),(1030,1053937981860438171),(1032,8744693534779314937998),(1033,1053958323832209555),(1034,995414828620832910),(1036,423372453860212768),(1037,792729753027199111),(1038,4612208495364099768382),(1039,1139531116141191322),(1040,21542715454),(1041,34760417753075723381891134),(1042,37783101309054662612598832),(1046,1914089222441615402),(1048,4612208487667316801596),(1049,1135026962529230864),(1058,824254950418817166),(1079,9298248970029465772060),(1092,12483674175),(1093,1117010367009726510),(1094,17833685210871661313736710),(1095,139104060383445),(1097,1117005969499996217),(1098,1117010367546597430),(1128,1135035763588415581),(1145,2213825487468602064910),(1148,1504246261309063238),(1149,1504264403250921542),(1150,39216688545572550453213186462837874828),(1151,113813011112078),(1152,28413151358204204259082272),(1153,111227595520068409375907920),(1154,1058466322915647686),(1155,8634062630277010899082),(1156,1117024659184681049),(1157,1058459725644046478),(1158,932357836364963985),(1159,16644243545),(1160,3449209),(1161,3088705),(1162,119311441690777),(1163,13023680565607273906190),(1164,1657386792527921231),(1165,36574286111356581564579872),(1166,36574175471425633317494801),(1167,14020088509748381884461),(1168,13872496542763753201752),(1169,27716730942),(1170,3088695),(1171,4464634535077439062072),(1172,23690199102),(1173,423386748853665824),(1174,36573843430029008950460454),(1175,3383611),(1176,1080990364070625361),(1177,16107307089),(1178,1491007),(1179,3099395317540793450536),(1180,3481959),(1181,34760565381074805980643366),(1182,36574286196931022201487422),(1183,37783396492988639521259576),(1184,1103511116020621519),(1185,423388948413792288),(1186,3468402267056396288026),(1187,4169432586702020919344),(1188,116562259992721),(1189,1855517135095595040),(1190,61147003124512628533347499552801423432),(1191,37480722275684918531293224),(1192,1058448728514674830),(1193,91277699689437103546294314),(1194,1139543212648317098),(1195,6775131975356348764950071230414920),(1196,11806425148020624842784),(1197,28723363902),(1198,129204092354606),(1199,562999986703908926),(1200,91277847263391892245962766),(1201,11142671185715952746510),(1202,111225640025567413313937456),(1203,1020099166546584232057370968096),(1204,1094477525801844870),(1205,1396182408629731366),(1206,1441220604195176496),(1207,1859799),(1208,222104838873135),(1209,1139543212648366288),(1210,1139543212648317130),(1211,1715923141249400864),(1212,1139513522008596634),(1213,936862532081139847),(1214,55314591967526261657600136),(1215,1058459725644292241),(1216,3514721),(1217,2892097),(1218,3449143),(1219,1499256),(1220,120407060603014),(1221,102814874558598),(1222,3383643),(1223,28413151371729298268962848),(1224,707150362641645626),(1225,626472622208523650349258932401),(1226,1058466322915647630),(1227,3481903),(1228,8634067138824709456076),(1229,309521584070535899066608844832),(1230,9335151509361906786461),(1231,3449175),(1232,31133308122215975332732942),(1233,51680737886233),(1234,139103053766856),(1235,16643727447),(1236,2892119),(1237,3416445),(1238,213310893555784),(1239,7969714099905612644415),(1240,11806479191216153165853),(1241,842269349062525062),(1242,9298240006267967250602),(1243,1062978718233223343),(1244,8486488679886492393677),(1245,1094504467595583658),(1246,3383631),(1247,968388282987126926),(1248,936862535235526795),(1249,7674777888649368625296),(1250,990912328639307915),(1251,222659493994568),(1252,138548934582331),(1253,4612109390880442679325),(1254,1035930179346415677),(1255,1425471),(1256,13208413754460270542886),(1257,1135037413930541228),(1258,128650578813027),(1259,133056611278947),(1260,13356005721448725102666),(1261,9150670557827942449320),(1262,1441218405373280281),(1263,132505715417264),(1264,8892371093803075444872),(1265,11806479191216354689056),(1266,224858516987944),(1267,309521584070648513799190675530),(1268,1040445877024571527),(1269,972895730300797011),(1270,8929070911221921120426),(1271,3449203),(1272,9298244509318241452204),(1273,623996742093032377855052742828),(1274,8634058125577939419334),(1275,9335110967618539217053),(1276,623996742093032377854448730280),(1277,1121528813870252208),(1278,833263249520951440),(1279,64987400504012844940984455),(1280,1499222),(1281,7626978365443625745080110457028633),(1282,13577348635934797389904),(1283,76171514199766513923891408),(1284,65289669010057027776749704),(1285,932325396946477190),(1286,113809252556943),(1287,1179681),(1288,765690008891220007),(1289,1058448728581857422),(1290,134702725243050),(1291,1855549573910167608),(1292,8744598960837414461610),(1293,1058470171944239243),(1294,102816753819802),(1295,98967926169768),(1296,139104597278781),(1297,309521583701668588630869180460),(1298,1558314196654440474),(1299,8633918497494601515146),(1300,114363102093451),(1301,1918659564040838266886),(1302,32340684347767820887670790),(1303,13872496542212319518776),(1304,13651153631026661179442),(1305,1053944579265749130),(1306,8633913992245169733770),(1307,4169387533112218869792),(1308,6490997537323797552339409334370336),(1309,1139544862318485724),(1310,16643465271),(1311,3394610785512663023642),(1312,2040035),(1313,1859767),(1314,1139531116342493384),(1315,986406529451647123),(1316,1139539913509396685),(1317,1117027414004408500),(1318,1139539913509298381),(1319,102815746965565),(1320,1085497818096238760),(1321,61057026490673648194666635),(1322,12987052815128784871456),(1323,1035925232752582790),(1324,27918057534),(1325,8670987639222433071242),(1326,4612109405175033364509),(1327,562999987106463776),(1328,1855551773738893372),(1329,6126025544605040431963892701560870),(1330,76171182131347190535807180),(1331,810745251451207825),(1332,3468267141473241481242),(1333,102816485294234),(1334,3468267139824309649430),(1335,423388948413792281),(1336,114363102478471),(1337,36574175471422334782791712),(1338,1657386792527716399),(1339,7626493056676983223126425174900808),(1340,13208413754460270772294),(1341,936862535235461255),(1342,136349643120727),(1343,27506272503543844001349638),(1344,986403780672577675),(1345,73752592536779443454320793),(1346,8707921672962785788108),(1347,9298244509318241714379),(1348,12322934004626561294410),(1349,851278747542053002),(1350,98416425255046),(1351,9335151511563212128460),(1352,98967926202513),(1353,224308761436232),(1354,109413622153383),(1355,596758433233301074223443673120),(1356,264944558653512676857186967592),(1357,120960977158227),(1358,120960976576539),(1359,1121528812259319953),(1360,1950092727538876448),(1361,9150404767373326778400),(1362,69521130771167260804972683),(1363,579425459663930110651060027592),(1364,1139531116543705242),(1365,1139544860908806301),(1366,9298240006267967611082),(1367,792729753094414482),(1368,1085496717980852429),(1369,76473450479738995181469900),(1370,7707625169460437423097580949741640),(1371,33853797224871843798024232),(1372,136353804386393),(1373,76473745650166570851860680),(1374,9335174027361318961352),(1375,37783396502000237560561704),(1376,1062978719844114637),(1377,931039717331005828323848421448),(1378,139103053611165),(1379,37480832969660159670714408),(1380,132503232192657),(1381,15053088161831360036940),(1382,9150670557827942645841),(1383,114852565094406983399596124),(1384,8707921672962785788105),(1385,132506990485703),(1386,132506990485680),(1387,12322848430735546228806),(1388,1012735900909727103666564030482),(1389,1819520773736792108),(1390,6937420966373282454330931436748870),(1391,130305953980587),(1392,1139514621117661341),(1393,9335119983614021140637),(1394,986374640459923590),(1395,55497418992198156086805039802011418694),(1396,986406530055225478),(1397,198465338834984),(1398,846779546430816403),(1399,76473192009122789901680778),(1400,986391685037965469),(1401,8929066404872709161106),(1402,1139543212648243401),(1403,846779546028187787),(1404,1058449279075721355),(1405,118207768879242),(1406,1441220604195110944),(1407,563001634427633696),(1408,103367400792108542938767439),(1409,2535600810358637490783528912486432),(1410,7708107968796173888456230609338428),(1411,70730278001249820706291850),(1412,599233709292125307270466224332),(1413,10847144907794660253719),(1414,121510733349021),(1415,72845455256526777952116878),(1416,1139547609687875765),(1417,986391133134340230),(1418,4280162592940142247998),(1419,1612416766616059942),(1420,1139539913106366621),(1421,65288746528717261354746001),(1422,75263602025646816876478609),(1423,842273747646120104),(1424,132502963167313),(1425,96768768655499),(1426,8892393620597372199057),(1427,130306826453197),(1428,986403230916870298),(1429,53199119357155448965939336),(1430,9298249016208954138736),(1431,623994928667413969166757707983),(1432,8929215044004330725581),(1433,215418191484335433024773701642),(1434,986399382491603098),(1435,13651153627726985224245),(1436,1058470171206344843),(1437,76473708738656327737770163),(1438,64383048328715367900954771),(1439,842259452384067718),(1440,1769976781601382472),(1441,995415378108162204),(1442,224857711607857),(1443,13208413748962376736809),(1444,120409073868934),(1445,1612398074985767010),(1446,297140974715045566830726447156),(1447,7707625170669437038695704552898632),(1448,1094495119531794579),(1449,1094477525197996179),(1450,1058460275534569670),(1451,76171514199766512648708300),(1452,136354006221005),(1453,1085495067505197165),(1454,5111781311226121239401238533570702),(1455,1666430276136091730),(1456,1085486820698218641),(1457,7140032177226189398194071794278432),(1458,1040445326933483655),(1459,9335169527061703000269),(1460,130306356682952),(1461,56825417187140972093513867),(1462,36574175430889938539184160),(1463,12618090910408166268950),(1464,8929066404873044705419),(1465,8965964399367460831366),(1466,9335137988668561154249),(1467,1139544312226742453),(1468,1085496717511073962),(1469,1089988771796639923),(1470,37783396502006285545832488),(1471,846779546565058707),(1472,32038674276311596202786826),(1473,846779546028163211),(1474,1139531114798727325),(1475,14362288217),(1476,792729752825897095),(1477,1058449279075868826),(1478,1117020816129196199),(1479,7627097172625338603273428251639856),(1480,932356186829086859),(1481,8486322025257252274310),(1482,1139544860908757171),(1483,896312544523829383),(1484,120960977551507),(1485,120411087610010),(1486,614092012926716688527107997874),(1487,70730204160228680669446282),(1488,71032730812578761746538634),(1489,1094478076094660755),(1490,76472675500278829288685715),(1491,932341891634348177),(1492,8117414157133615882380),(1493,1049465169229701263),(1494,1040428282691272873),(1495,103366643761299),(1496,1085497266528559277),(1497,1499225),(1498,544755278406032920444406988938),(1499,896335087443210298913547182178),(1500,1914089222441812010),(1501,96218677100583),(1502,1139531116342476954),(1503,10470006845),(1504,96768164479022),(1505,113811198722191),(1506,1085481323207401670),(1507,1630433364417462314),(1508,1103514961828012178),(1509,9150670557827942441133),(1510,1892466),(1511,1135011021960085660),(1512,579425458483194356600140841094),(1513,106390084321064235808587793),(1514,3468267141473107181597),(1515,542280608987406337786405601422),(1516,65288783381671362860073107),(1517,65289410746611903719719060),(1518,128104850071694),(1519,986402131404865678),(1520,1058470171944542378),(1521,1666447868322136114),(1522,13651113095330943262802),(1523,164380478373928),(1524,1878064824006098994),(1525,824255500577259655),(1526,932345739992227975),(1527,1058466322915647623),(1528,986402681496150155),(1529,8634058125027780444298),(1530,11806479189566281744401),(1531,599229175598864247485581377675),(1532,1089992620221554834),(1533,1049465171377447046),(1534,1035947225669755014),(1535,13651113095330943262770),(1536,1121528814205796553),(1537,129207784546474),(1538,113259361722383),(1539,954875281457422473),(1540,16913219677),(1541,12987070829527897997341),(1542,1085496717980573866),(1543,1277985),(1544,563001634427650090),(1545,846779546095444138),(1546,846779546095444141),(1547,842272098110234792),(1548,9335169527061367193780),(1549,986399381686542483),(1550,102816753819818),(1551,101716571013289),(1552,76473487157030168680571050),(1553,9335169526511208620205),(1554,1139539913509036205),(1555,138553096110173),(1556,1116978479696125980),(1557,15237433987234829778958),(1558,9298280541963685331113),(1559,9150670557827942711495),(1560,100949253964441708053258310),(1561,73146948904731627220058258),(1562,9298248997517256466510),(1563,623991297499098549949783703596),(1564,8929278042715825545322),(1565,36574286102347181608861728),(1566,1139547611231781052),(1567,8486321992267675230262),(1568,9335151511563211866284),(1569,1139513522210095274),(1570,1058470170803527855),(1571,76473413581726355199271084),(1572,623994626140594960057253593254),(1573,792729753027223687),(1574,6899893028269067485329),(1575,96217066512527),(1576,788223404620783751),(1577,64684246671374755394920582),(1578,65288783476248604570755208),(1579,96768768532615),(1580,130304208887976),(1581,1085466478122492072),(1582,132503232192687),(1583,1139540462124204220),(1584,130304678682797),(1585,1085496717980590253),(1586,990912328102027403),(1587,1058466873409249419),(1588,1080994218401956011),(1589,70729023428980979902275750),(1590,13577348635934797389872),(1591,13577348635934797389871),(1592,65289410570967669760229521),(1593,1837535174393954376),(1594,1139545409590984885),(1595,75263159357832243644145800),(1596,614088687900872197106937569428),(1597,1121528814205788361),(1598,1053963822531436699),(1599,32946327979816186408239144),(1600,13208386729564038815782),(1601,1058466322848104590),(1602,279807396055062014500664606760),(1603,1135020365459718225),(1604,927827294809628700),(1605,130305752514731),(1606,108202698242195238399959087),(1607,9298194954321929101383),(1608,9335137998564434337968),(1609,9298276032309361516649),(1610,1499250),(1611,936862535235526801),(1612,1139543212648267893),(1613,932341339932188806),(1614,936862533691826311),(1615,12618554794363924963398),(1616,299615645535516606649866469382),(1617,891425031574052344718489354278),(1618,9298240006267967209642),(1619,9150639029324163661929),(1620,8671005660219421343883),(1621,9298249001915302977622),(1622,13355924648408021327914),(1623,1058449279075877039),(1624,981870491076845706),(1625,1058442681200779430),(1626,1067447680156934282),(1627,6789226075725204103318),(1628,8707921672962181816463),(1629,72846488553454369823391887),(1630,846779546229465235),(1631,569508035411287266775788642451),(1632,1139543211641249949),(1633,1085489020795486384),(1634,2039894),(1635,9150404784419448447030),(1636,16912932981),(1637,93696215411453015573782569),(1638,8043694750228364476572),(1639,9187325328253854843050),(1640,13872496542763753201720),(1641,102816485367922),(1642,1089995916138832007),(1643,990912328102273181),(1644,1058466323049701515),(1645,1085463728873414798),(1646,6899906535768945041562),(1647,8670811983992216232071),(1648,108211921663782136115421222),(1649,12987052815129657335881),(1650,9335174032310597722319),(1651,61479310120983581885907971940762877992),(1652,788210208870621322),(1653,1139544311153205436),(1654,1139543212648169648),(1655,8670987648569691422859),(1656,4612104892778642022447),(1657,139104060121269),(1658,13651108587333000773682),(1659,1139543212715114672),(1660,824242854582894726),(1661,307045703881379257363108102188),(1662,13429788193594314154028),(1663,936862535235256395),(1664,7261399777570449922909246547361830),(1665,4612194976866287083552),(1666,27716730939),(1667,1085495617529675945),(1668,65288746582760457151651976),(1669,1116992773615460380),(1670,623994626214584604382704558251),(1671,788225053955334286),(1672,9298001285247925452954),(1673,517249968773450285720801596761107111223343),(1674,932341891634348167),(1675,792727003308638254),(1676,108202661326189092844003375),(1677,932341341542989959),(1678,842269349196734606),(1679,9335137985368885264541),(1680,100615582834826),(1681,2332742054721657404951923406594095),(1682,1139543211641364653),(1683,1116992772810154000),(1684,792356585258722878209776803872),(1685,1085481872895901865),(1686,1103480875222524053),(1687,1135039057962598461),(1688,3099395317540793491503),(1689,224306613780509),(1690,36573105438660073663897647),(1691,37783396492988639789695005),(1692,56831352556529929865878990329846833225),(1693,76472232863998246252265550),(1694,76472232728879262314872860),(1695,3468397755758845100058),(1696,76472675437228434505547921),(1697,792357796324418848584519508000),(1698,9334894775044209442970),(1699,563001085544341544),(1700,75263159371343042257780872),(1701,66498779112442267255906444),(1702,66196547657538609962229900),(1703,55617266144289887205113992),(1704,65288783476248604570755222),(1705,1085481323140030609),(1706,222113495916591),(1707,626464459819058608748285313172),(1708,62870046285209169762017416),(1709,4243174508307478405146),(1710,10470162465),(1711,126447528566823),(1712,1693419987324821559),(1713,65591937173778705698422924),(1714,1139540462795194525),(1715,111829881506892948957519927),(1716,423372453793103901),(1717,7674566190327541407759),(1718,707145415577936006)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2561523,get4 s2561523 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2561523 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d3c2b684490ee1 0x1c421f411b99c6 0x149623985248ee3 0x133c26580b30e0d) (w 0x17640e9811a8e0f 0x138c1eb852f0716 0x1c0c4cf89230f5e 0x1b743c58a5902aa)) (q (w 0xe2e0df8a1e8237 0x236a6b7c1811901 0x19126b8c8b71602 0x249a6b9c27d071e) (w 0x258c43f4d7589c6 0x35de227888092c7 0x35e643d853110b1 0x1bde0e385e70ded))) (q (q (w 0x22f26bdc1611085 0x209a423c84709e6 0x211c228883d09e6 0x23da6bec56f0ae2) (w 0x21b26bfc85709e6 0x14bc6434d818a7a 0x23326c1c5730ade 0x23da42bc85709ca)) (q (w 0x113c4844d819b02 0x211e2b78571108e 0x2426415815f1085 0x23344658cab0d89) (w 0x36161f88a5a9197 0x29da26ac4d510fd 0x17f40f64a77895a 0x1d763ae8ca89b0f)))) (q (q (q (w 0x13dc18d8aa916f5 0x24aa554c1290a92 0x114441d4b7b889e 0x24fc4764d899176) (w 0x7444754d8b91e2 0x362c4774d8d9166 0x1ebc2288c2a9b17 0x363e0f585e49857)) (q (w 0x168c50bc923142d 0x364e2dd89f09b23 0x200422a845914ed 0x248c4958943127a) (w 0x1e6c5b74a778b46 0x365e016819c9b2b 0x2ffa4a3c5a3128d 0x366647688e5165a))) (q (q (w 0x1fba61cc5e91871 0x15e43e94d9b88ba 0x36762f4881c8fa7 0x140a6cfc53d159d) (w 0xfae1bd83eb155a 0x321e643853d1911 0x2182644c9431256 0x20426d0c84109ca)) (q (w 0x183e307860d083a 0x32d2408c41518f9 0x85c2114c7d842e 0xaf615e8d2c842f) (w 0xc32185c3510615 0xd44187430d86a2 0xc261a88308861f 0x30c2211c35112c1))))) (q (q (q (q (w 0x30465e49618ab6 0x29562ab8a549863 0xc025e9c55317a5 0xd4c128430186aa) (w 0x1806131860084a3 0x32fa340c1750d01 0xd443ad4cb5818a 0x1fd61aa87f48eb7)) (q (w 0x29a24d0c3591341 0xd4c3fb4a6986a2 0x1c761a8871c8fef 0x348a3cbc5530f2d) (w 0xd145544cbd8aba 0x2f561a88bd49553 0x2f5a2aac55516c5 0x156c2144b639786))) (q (q (w 0x2a8e00d8aa28853 0x256216bc35105ad 0xd64665495986aa 0x2f5e2ab8ce29787) (w 0xa82300c3410c01 0x154c41842a18ab6 0x3f60ad80fc8aa7 0xfaa2adc3591979)) (q (w 0x155c21643eb8f56 0x9b62ae826c885b 0x155e4778d9911b9 0x1264258837b160d) (w 0x31b4469455d920e 0x2c1e32f89369063 0x26943698b6718e9 0x32fe10281ee997b)))) (q (q (q (w 0x173e3d182450b9d 0x17c423b82771015 0x1e9458a86450bde 0x1b74379865d0af2) (w 0x21f213bc70313de 0x36544ad42338466 0x338e10a8ca49997 0x348e4328117119d)) (q (w 0x250a696c28f0015 0x138c4524d959812 0x221c32e8882914b 0x21ba6ccc87d127a) (w 0x21be36386c30a7a 0x21726d1c0871951 0x233242ec8b314ba 0x54c43e4da589c6))) (q (q (w 0x15e447541539102 0x233c41888d69b4f 0x21f400d893c9063 0x8da46bc881110a) (w 0x21140bb4c6b98d6 0x23bc27188c69b53 0x36b645288b09b57 0x202a6d7c661160d)) (q (w 0x1bac43d4db18cc2 0x36ce0c68b228dd7 0x8926dac2ef14e5 0x6c6cc4db78496) (w 0x25c440c4d999102 0x250c54989c713ca 0x1a4c5d98d989b73 0x36ee2718a009b33)))))) (q (q (q (q (q (w 0x1d7a6dec3f11731 0x32a23afc52f12ee 0x251c43e497780fe 0x3706125856b1b7f) (w 0x370e18e83431a89 0xd1457b8b7f0015 0x370c0f08d4496ff 0x31bc2f386d69a8b)) (q (w 0xe5440f837c9b87 0x21e4665887a872b 0x1cd46374ccb9106 0x14a448887ed1242) (w 0xdac48087670ed2 0x34b418d47358646 0x196c2948dc28ecf 0x248c49e89430fce))) (q (q (w 0x92c43e873510e2 0x36ec00d8d9910e2 0x7ac0f080cc8e6b 0xd1418e831b0ece) (w 0x1cd40ad8d9910b2 0x220439a815b05a2 0x11cc29487b2819b 0x1102168c5270a46)) (q (w 0x31fa1fac07f07ea 0x11543d9c2ed05d6 0x1f9c4b3895918de 0x92c4918a370ec6) (w 0xec5628d409203 0xdf263fc0a1037a 0x11942308ac51a96 0x31fe032807f18fe)))) (q (q (q (w 0x31fc43b844f1b7d 0x56c6bd8a0f10b2 0x1cd40a888710496 0x52a63fc01b1b32) (w 0xec5628d4115c2 0x197c49e4ae18072 0x116448084eb14ee 0x422480c24b128e)) (q (w 0x2b8253bc0d102ca 0x3a453b8d4b81a2 0x2c6bd8a0f10b2 0x168c0a88a1705b6) (w 0x56c43e89470ad6 0x366463f824b0e6a 0x1b5a2b5c01b10e2 0x6f4106803b158a))) (q (q (w 0x111c2f380a50142 0x248c3f3894718da 0x1de456d89588e6b 0xc9c192852b08b2) (w 0x250c4958d3f0ec6 0x233c56dc923146e 0x15ac48088a9022a 0x366435b801b10e2)) (q (w 0x273451b4c7f819a 0x240463f8127139b 0x6c43880cd0ad6 0x31fe6dd8d990d6e) (w 0x21c44808adb1151 0x48c4e64adb8d6e 0x2c6dd8adb119e 0x15ac08a86b71202))))) (q (q (q (q (w 0x6c4388d99019a 0x196c39a490198fe 0x283c099887d11ae 0x544438824b1af6) (w 0x366400d80cd1202 0x4ce2b58055009e 0x216239acdc110e1 0x1cd40ad8133024e)) (q (w 0x4ce00d856b1202 0x144428784a30e7d 0x2164091887a8e7f 0x73c0e8873f0016) (w 0x115422c87a70e3a 0x256c1b08569089e 0x21d446b8d91128e 0x45439a813310fa))) (q (q (w 0x24040ad88710496 0x220400d80cd0ad6 0x20641018c6c819b 0x12b43bd8b450de2) (w 0x364449e82ed05d6 0x286a099c9230fce 0x1164099456b83d2 0x36ec495894308aa)) (q (w 0x5dc16d8cb68267 0xd74191834306d2 0x2124147876719f2 0x5940a347358016) (w 0x6c099887c8e7f 0x79c14783208267 0x235e5bf8c0e9093 0xabc0a88b6b181d)))) (q (q (q (w 0x332a480c299055a 0x1d7443b49cd89c6 0x5e42c8838902a6 0x148256dc58505b2) (w 0x27342398b6b8a92 0x240456d80dd099a 0x21e42718c0f141e 0x1f144ad879b0d26)) (q (w 0x364416d85a30e06 0x235c34c887909c6 0x1d9a46bc00b10fa 0x2b8453b4901868a) (w 0x21e42718d9105b6 0x303c507869901a2 0x21f40a88d7b01d2 0x33400d8d9911ae))) (q (q (w 0x49460740cd8266 0x37434989cc91af 0x355c0a74ae190f2 0x2b6c14c82ad055e) (w 0x303c6bd800902a2 0xb6c570869310f2 0x168c43c84e31b22 0x21f434c87030f8a)) (q (w 0x13c46b8c0f024e 0x235e59f8c0e809f 0x223c3698ae302a5 0x1a4c0bc8505158a) (w 0xb6408680390076 0xb6c32d869914ee 0x1c0c3e28d91127a 0x303c5078d7b02a2))))))) (q (q (q (q (q (q (w 0x2fc05d8dbb10fa 0x334027800b018a 0x2204099801b1b32 0x2084180404f910a) (w 0x2d9c4fa40cd86aa 0x302407b837f0eba 0x250c3cd84470a52 0x208c43b895b1256)) (q (w 0x21ec43c888309c6 0x1a4c2c2801b10fa 0x2f1a099c699009e 0x10343a34153838e) (w 0x173c40e86450906 0x232c6d28cab0666 0x203c38189ef14b2 0x3062241c8c91246))) (q (q (w 0xd1418e817302a6 0x336a2e7c5791a8a 0xe4051488f80fa 0x218c6138d369197) (w 0x15e4241486391b2 0x13ac27788c3118a 0x309c4a186f909c6 0x250c27188c895b7)) (q (w 0xa3c5778c2715b6 0x2b8618282c10016 0x19241d786610e8d 0x11f426580ab162a) (w 0x23d4471800b0af2 0x14ac29688d1119a 0x1e6c4a1892b14be 0x1d1e38189ef12b6)))) (q (q (q (w 0x14bc2bc84830df1 0x369446188c9118a 0x1d1c27184eb09de 0x33d23a3c2c10907) (w 0x24043a34ae388fa 0x273c34c830515c2 0x34d41b447478266 0x132c19183af1032)) (q (w 0x233447a876708fa 0x24ac52f852b0a5a 0x1d8c4ad879b1286 0x2ad437c4ae19246) (w 0x13bc6d28cab0a5e 0x21c457084e309d6 0x34f255ac923101e 0x14c42238819047e))) (q (q (w 0xc8c5c389431256 0x173455a89010ece 0x273c02786170e8e 0x2a3a3c1330d32) (w 0xb6c3c14ab59092 0xda412f818d13ea 0x5dc3b6844710be 0x1c8c49588230646)) (q (w 0x21ac432876706ba 0x14c45b3828f10c2 0x308c4a185290016 0x6c16083050906) (w 0x1d1c099804f156a 0x2ad400d84831202 0x1d1c16083050266 0x13cc41087348f07))))) (q (q (q (q (w 0xb04241878309c6 0x1d1c55a801b060a 0x7f41b441338266 0x14b447a8c3706da) (w 0x297c50b89270ec6 0x4ca39ac9231286 0x36e2099c6930d32 0x103c35282ed0b52)) (q (w 0x1c0c488865d127e 0x20123a3c9230ec6 0x4cc43d478386f2 0x208658088768267) (w 0x2d9c4fa8ae190fa 0x1e6c44180f706fe 0x256c49584470a52 0x138c52f8943110e))) (q (q (w 0x2c06027801b10f2 0x2b1c101850b0e39 0xbb42bc87a50bb2 0x1cd446888e305d6) (w 0x5544598d8d11ea 0x250c2968a5f14b2 0x1cd634c8b008a17 0x23d44358b191b0d)) (q (w 0x138c2c28b3915c2 0x1e6c2948531088e 0x256c52f89431256 0x1cd434c887909c6) (w 0x4ce02781330036 0x24ec410837f1381 0x8f239ac87f1106 0x20840bc80870062)))) (q (q (q (w 0x256c3cd88830e6a 0x138c495887d088e 0x4cc00d869910f2 0x368c4948d828e6b) (w 0x221a3d2c87909c6 0x1a643d248d194be 0x1cd40f48955111e 0x13c2c2801b0266)) (q (w 0x21dc3a7887e8267 0x4ce349813283d3 0x25ca39ac5fd185d 0x14a42238a3b0f42) (w 0x1c0c4a1892b1222 0x1e8612f8db28e9f 0xdfc3d2c0f71105 0x81c340492993ea))) (q (q (w 0x30ea4e0cd8712aa 0x1974297875f06b6 0xd6e1a888af1166 0x10f41bb84171009) (w 0x280c072475f93ea 0x5c1d789ad0e0a 0x111c1608b6f01ee 0x14b400588830156)) (q (w 0x1d8c400879b0a56 0x248c4ad89431256 0x21e4271801b009e 0x32ec11d40f78266) (w 0xfe4099c25f031a 0x177415d8b6702ee 0x1a6407b4ae18bfa 0x297e00d8a5e81ef)))))) (q (q (q (q (q (w 0x202a07bc69301ed 0x103c35286c30402 0x14d432e832b15fe 0x248c40788010ec6) (w 0xd4449589430816 0x97c0c682369603 0x3de07b887a9633 0x25c46dc87771a71)) (q (w 0x2bfc29a840f0486 0x1d8c271892b1286 0xd444ad879b1246 0x2dfe1d785909673) (w 0x28e649187631471 0x2f1e4aa82071b0d 0x30be02f800917ed 0x2fda5c1cb830ecd))) (q (q (w 0x21264248ab507ee 0x36e2581cb031869 0x24ac58186a5076e 0x206412182411002) (w 0x248c3b1836905d6 0x30de64784ca986b 0xc8c61a8c3b919a 0x1e6c1f9805f063a)) (q (w 0x11cc409800b12b6 0x250c29485210a46 0x2c7c1904c3590e2 0x16402f87a10ac6) (w 0x2d6a5fbc00917ee 0x2d6e35286c30b42 0x2c2eb828f0fb1 0x2d6c32e86b911ce)))) (q (q (q (w 0x20044078155047e 0x248c52c8819088e 0x148c1e889431256 0x3dc5c18323009e) (w 0x31fe29489428fb3 0x5545db47d98fb2 0x296414785790a52 0x238c47a88eb1286)) (q (w 0x30d45fb87d90016 0x1f6607b804f0036 0x2ede3b38c2f0639 0x148c5ad83f11605) (w 0x203c11f82410486 0x206429484471002 0x21c44a1892b1246 0x11cc1f88c369607))) (q (q (w 0x14a43cd85210a46 0x2c0c466894312b6 0x21244e78bb70646 0x1f6607b804f0fb2) (w 0x1f62581c56302ed 0x33c440c47d98d32 0x32ac20783230d8a 0x13bc2718da5176e)) (q (w 0x1a64491880f0ec6 0x1f6407b89cf10e2 0x14a454d8b148d8b 0x32ac46281010af2) (w 0x1a646d288c31192 0x1b145c183230036 0x1f663ec84e301ee 0x1b1455a81e71435))))) (q (q (q (q (w 0x1b1607b85850fb2 0x34ea3eccd2d15dd 0x19242bc86f1085a 0xc84138887d1106) (w 0x141c02083f300be 0x11cc24c849f0f1a 0x20ec4658852885b 0x20ec58386469077)) (q (w 0x10b4245837d075a 0x206411f82410492 0xc74190832304e2 0x351402c805f00a6) (w 0xbac17682ef0016 0x2d9c51c84731026 0x111c4f785210a46 0x256c38185290816))) (q (q (w 0x21c430b89431256 0x13c07b86c5139e 0x1b1402789cf0e9e 0x111c67688c4885b) (w 0x34cc24286f90af2 0xbac38c86f10e96 0x1d8c4f783690d42 0x1c0c11f82410486)) (q (w 0x218419188191246 0x2edc55488c31192 0x13bc27584e30a0e 0x10b44e788710d32) (w 0x10b602786c501ee 0x34aa242c6cd1921 0x12441fd837d0abe 0x1214290852316ce)))) (q (q (q (w 0x5dc12f87a10016 0x2e0c19f86991092 0x3dc362842d1846 0xde43c8442d809e) (w 0x1a6449584470932 0x10b4444804f0012 0x363437f88ea8d8b 0x103c67847a18e8e)) (q (w 0x20ee45488e315fa 0x1e844578b3911e9 0x21e426583af1076 0x1e6c3b1892b1286) (w 0x1b14574892312b6 0x1484291847307a2 0x21c428389430a52 0x1b1607b842d1112))) (q (q (w 0x20ec1c487471175 0xfc42658c8f075e 0x14a4290852308e6 0x250c49587630f36) (w 0x21c443c892312b6 0x124c3d447a19112 0x1e8463f85210a46 0x3dc21688890d8a)) (q (w 0x247c40c46c59b76 0xedc54989e50de2 0x203c17582ed0d4a 0x250c495893f1002) (w 0x6c3d0c65d1246 0x5e45bf89c69077 0x71c0e6823702de 0x1ae434f83d10bae)))))))) (q (q (q (q (q (q (q (w 0xda45ad852305da 0x5542948447081e 0x1d8c400880f0f8a 0x29644a1892b047e) (w 0xcac57f89230e06 0x20ec45788df11ce 0x33ec1b4483b8036 0x174c3308307039a)) (q (w 0xf4458a86490bb2 0x102c290852308e6 0x1d8c4f781550a52 0x29644a1892b0af2) (w 0x22cc47589230e06 0x6c41d88e311ea 0x301c53b483b8c2e 0x2c6c480c30922))) (q (q (w 0x214c16d83f707e2 0x27741b485210a46 0x29743b1852910d6 0xcac49189431256) (w 0x16143d587a1115e 0x30ea3d0c83b0036 0xfdc1f8800b0926 0x14a4290852308e6)) (q (w 0x1e844ad89430f36 0x10b4362883b0036 0x10b66dd804f01ee 0x21fa362c2b11729) (w 0x21f444187a18fa6 0x250c4f781550a52 0x6c3818a590e9e 0x10b434c887909c6)))) (q (q (q (w 0x43a07bc0f7009e 0x3da216c3bd0782 0xf41e740f78d26 0x157c21e403d8b82) (w 0x309c6dd89428e9f 0x250a3e9c125139e 0x4844e7883b984e 0xd5456d48498016)) (q (w 0x222c4c588c11192 0xb0434c884909c6 0x3dc3e9830501ee 0x23543a388d88fa7) (w 0x21c46dd850b119e 0x13c30b87d31112 0x1b8400d8c888a17 0x16c092888f0d32))) (q (q (w 0x142c07b805d00aa 0x26444314747809e 0xc1400d848311aa 0xb043a384838d32) (w 0x6c4e5474781ee 0x1a642718da510c2 0x16c0928aaf047e 0x1d1c28580f70012)) (q (w 0x120e07b82c10906 0xd6e1a8835b114d 0x229a285c48311a2 0x233c46a88d91602) (w 0x120e6dd84830a16 0x7446c68a5d10cd 0x142e42e89c90e3a 0x24ac64484471451))))) (q (q (q (q (w 0x6c2858871111e 0x142e08a805b024e 0xa0c443865d16b5 0xa7411f81a903ea) (w 0x1f2440c871d06d2 0x200440784471392 0x248c42e892b0ec6 0x6c00580ab0246)) (q (w 0x2d2408a82c10a16 0x3dc02784831b76 0x2c090883a8157 0x6c5c385850ac2) (w 0x2c4c07b80ab0d32 0x2ac2c280f70ac2 0xa0c1ad8d948507 0x21bc443435b9b76))) (q (q (w 0x7d414e82ed0bee 0x1c7440c87c906d2 0x1d8c407840b1392 0x248c4a1892b10ba) (w 0x45400581230b9a 0x36ec2c285610036 0x185c055828306b6 0x250a055c0f7009e)) (q (w 0x494141c01b1af2 0xa0a14ec0f70016 0x36ec07b829d0242 0x22d2141c0f71692) (w 0x35c4410851307ae 0x24a214ec88308fa 0xa743af83ab06ee 0x111c4ad87a70f36)))) (q (q (q (w 0x36ec08a887b1256 0x21e402780f70036 0x33cc16c429d8d32 0x4cc4ed822d02ee) (w 0x2fc5708415150a 0x17745e5800b018a 0x17f44aa89c10ac2 0x2ac2c280f7053a)) (q (w 0x2062099c283009e 0xc8c1a587791aaa 0x1b3c36983af0c12 0x11cc0cd849f0996) (w 0x174093851d0a06 0x1e6c29488790016 0x250c495840b12b6 0x18dc5c6820a853b))) (q (q (w 0x1b4c1918819047e 0x26641bc84b3100a 0xa744388b631612 0x24ac294844716ce) (w 0x13c07b801b1286 0x82e14180ab0266 0xb640dc8a570c6d 0xb6c05f80c5196a)) (q (w 0x80456340c59472 0x21fc42c85d31ad2 0xbb443a887d13ae 0x2c640bb829b1472) (w 0xf440628c2303e2 0x554223840b1732 0x250c52c892b0a52 0x82c00481230036)))))) (q (q (q (q (q (w 0x13c35b80f70c2e 0x31614180ab0266 0x6e602e80550dc1 0x3166dd86990189) (w 0xaec36a81230695 0x17745e585190016 0x3142fe89c10ac2 0x161405582830266)) (q (w 0x2ae34980f7009e 0x21da062c43707f1 0x21f44eb887f0236 0x21da07bc87b110e) (w 0x21e208dc87f0542 0xec55240f781ee 0xc403f80a100c2 0x303c03280f708ce))) (q (q (w 0x21c40a88d7b141e 0x2ac027800b139e 0x220c2e7887e81ef 0x29640aa8c0f10fa) (w 0x2ac07b87d9139e 0x2841e083aa81ef 0x4ce233807f0ebe 0x21f4441882310ed)) (q (w 0x194099820b90f6 0x13c0a88a0f181e 0x222443c84e30156 0x32a07bc00b01ee) (w 0x2c52099c28f1026 0xef45ed4283871e 0x82c233875f0756 0x21e407480d109c6)))) (q (q (q (w 0x35ec5078c0f139e 0x2ac0a8804f01ee 0x12bc58d817681ef 0x1d9c065833d092e) (w 0x3440748601051e 0xe3c1958552853b 0x21ec441888710ea 0x2c14e89c10697)) (q (w 0x21e4271820b12ee 0x16140a8804f01ee 0x273c6078a0f1af6 0x235a07bc6990156) (w 0x42a14ecc0f024a 0xeac1de83c10176 0x27040dc875f0016 0x82c06e834b08ce))) (q (q (w 0x54443c89cd09c6 0xa745078d7b0b0a 0x13c07b8699139e 0x2cd205dc6930156) (w 0x40444340f787da 0x13dc19183450a52 0x1a644418499176e 0x2c0328d4d139e)) (q (w 0x303c0a88d7b141e 0x119c1f9843c8697 0xd6e1bf838910ee 0x164c1b2863d0d51) (w 0x1c1c00781830452 0x138c1ad84cf0996 0x1f1439e8a010082 0x1c0c3918801133e))))) (q (q (q (q (w 0xd2c44188751a0a 0x283c02782c10016 0x21c443e8d7b01f6 0xd2e05580bb139e) (w 0xdf413289df1635 0xcf424880e902ee 0x1d9c065860107d6 0xa3c34c81331202)) (q (w 0x242c28a0f02a2 0x303c6bd80d101d2 0x1f840f981ec8267 0x21fc29a85390bce) (w 0x16a413b81010d86 0xe3c44386a50656 0x341440788010c2e 0x9de271887510e2))) (q (q (w 0x220c2a489c10f41 0xd6c13b8a0086b7 0x1c0c52c89ef02aa 0x16141a581331106) (w 0x273c43e8c0f009e 0x262434980ab0176 0x2ee05580bb181e 0x2d845ac84af06f9)) (q (w 0x4ce07489af0d32 0x4cc44189d70505 0xa3c48080cb08e6 0x21f45078151156a) (w 0x35ec00580d101d2 0xec1d54133981e 0x2142338443014e 0x35ec0a888790416)))) (q (q (q (w 0x82e00d8a0f04c2 0x82a13bc08519b5 0x2ac6dd86990d26 0x13a2105c04f0176) (w 0x1446a680a50076 0x984447806500fa 0xa0c34981328507 0x82c6bd8a0f181e)) (q (w 0x13c05581510176 0x21423384428267 0x1b0c0fd8a228697 0x304417584770202) (w 0x35d435286470656 0x203c400838f110e 0x280438189ef1a0a 0x3a4065827116d6))) (q (q (w 0x6c43a888301a2 0x303c0a882830016 0x13c05d8d7b141e 0x2ac105887d0266) (w 0xe241a588768267 0x124c43c84cb06fe 0x1c0c4cf813308e6 0x21f40a882830016)) (q (w 0x2ec6bd8a0f181e 0x2ac105801b009e 0xa4c06541339b76 0x3a40688133092a) (w 0x54402782830016 0x303c5078d7b0176 0x303c4c480ab0416 0x2fc2055c0ab0416))))))) (q (q (q (q (q (q (w 0x6ec13740bb88ce 0x6540448a3481d3 0x8ec3eb823c8267 0xa4e4f388808417) (w 0x21c21a5c19b151d 0x2eec438435b8472 0xdec20b8502875f 0x11de0f38266877b)) (q (w 0x1472241c49301b1 0x21c224bc99907ee 0x142e2ef84e983ce 0x20aa2e7c6db10e9) (w 0x37c43c45f784aa 0x180611b887081bf 0x179231ec3390fa9 0x123c4cc4707999a))) (q (q (w 0x83c037474786f6 0x11da3b3c0a1014e 0x177c31781bf040a 0x18f446644778c6a) (w 0x1e8643088c5118e 0x36a3e9c1e51725 0x36e0858111056a 0x21ea20ec41d0bb9)) (q (w 0xd444f141e983d2 0x1d461585708faf 0x8aa3ecc01d08a2 0x1ce600e81810e72) (w 0x18dc31a85bf14a1 0x1e7c20d87e49027 0x98411d47e5882a 0x344075810a9043)))) (q (q (q (w 0x21262fe8ad49077 0x21da429c3771685 0x92c1b3485d9aee 0x21be53c887c90c7) (w 0x1f6a444cbbf110d 0xa2c60b47db86aa 0x229e0b88d929117 0x2d2457caf716e5)) (q (w 0x1434150804500e6 0x1ebc4de898d085e 0x741eb84510ae2 0xc74445831a80e7) (w 0xa862758486816b 0x22ba243c1991711 0x304a286caf7167e 0x222e1b4823f0646))) (q (q (w 0x22be46e81811139 0x2512445c88b06d9 0x11bc43f48bb803a 0x17f462f880488df) (w 0x231667981769183 0x132a463c01d1235 0x742b944cb803a 0x15be00e856e8ae7)) (q (w 0x143a288c01d0a21 0x742b8450f803a 0x15b600e856c8ae3 0x1342267c01d099d) (w 0x7426644d1803a 0x144e00e8512899b 0x10ba464c01d12cd 0x74218442f803a))))) (q (q (q (q (w 0x10ce00e84328863 0x1bf2465c01d1395 0x744a146fd803a 0x234600e893e919f) (w 0x248a46ac01d14d9 0x7449348d7803a 0x1ede00e87b691b3 0x1c0a391c01d0e45)) (q (w 0x7452c4703803a 0x240600e895a91bf 0x255a36ec01d0db9 0x7456c491b803a) (w 0x248e00e8a68923f 0x2b5a493c01d15b9 0x745734929803a 0x250e00e8d04927f))) (q (q (w 0x2bfa1c8c01d0721 0x744954945803a 0x255e00e8c109257 0x24ea357c01d0d5d) (w 0x7458a493b803a 0x247600e891c92b7 0x268a4b3c01d14dd 0x745ea4977803a)) (q (w 0x1be600e86f89323 0x1c2a49ec01d1279 0x7440e470b803a 0x40600e8100903b) (w 0x1d6a3e4c01d0f91 0x743fb475b803a 0x1e6600e87988fef 0x20921e3c01d078d)))) (q (q (q (w 0x746814825803a 0x206600e88189347 0x1cea37fc01d0dfd 0x74551473b803a) (w 0x268600e89a0935f 0x1c7207ec01d01f9 0x746be471d803a 0x211e00e8846938f)) (q (w 0x356a4e4c01d146d 0x746c849cb803a 0x273e00e8d8a939b 0x302a4f1c01d1b39) (w 0x7450b49e7803a 0x286e00e8a5c942f 0x332055c01d0155 0x7402740cd803a))) (q (q (w 0x288e00e8b7a809f 0x251a51bc01d16d9 0x741684947803a 0x28e600e8a3885a3) (w 0x240200ec01d131d 0x1e6c267498f8f4e 0x37e06f887294a3 0x1d6a10ac2150c69)) (q (w 0x940cf475b822e 0x2c8c046823a94af 0x2eac11c4a59833e 0x79c3834a5d846e) (w 0x29a603281488e0f 0x13b627684f10ef5 0x13c61b689830ae5 0x1f9c2b884110c45)))))) (q (q (q (q (q (w 0x15c2536c4550f5e 0x1f52537c4490a5a 0x2b140a74a9b8a52 0x2a960948cdc9547) (w 0x3ce002800901e5 0x2ec2112c1a50449 0x8940c54aaf8c12 0xb7419283668317)) (q (w 0x7240e786ed02de 0x8a4113817b02fe 0x8961a9876d0e7a 0x138c48089810ad9) (w 0x2b66280811295af 0x14040544adb8292 0x26c0a74add8216 0x1db44078b048137))) (q (q (w 0xd44195872311ae 0x2b8603f8d58829f 0x2092573c9ab11bd 0xd544e44ae98036) (w 0x2bbe0e889229393 0x310a062c4130189 0x254257ec177163e 0x346c64d4aff832a)) (q (w 0x2c165cf84449603 0x2c1e09580c3120d 0xc0a54dc3231535 0x11f445d4303943a) (w 0x11ac2348abc962b 0x2ce623e85129647 0x23a259fc0b91109 0x97c4384b438af2)))) (q (q (q (w 0x105620a83f89693 0x1104051805318f9 0x2d8660e89ec96b7 0x18dc30385bd154d) (w 0x27ee676863513f6 0x1ad2553c07119fd 0x290c5ce4b6385f2 0x17f44cc4b6d8cb2)) (q (w 0x11436f4b738c0e 0x2dfe3048c0096f7 0x44c088802918a5 0xbec01c868b038a) (w 0x2e0e2df868d04ca 0x252a5c4c3d50171 0x108c43f494b91ae 0x143e23e850e971b))) (q (q (w 0x2e25cac1750171 0x1ab431486d1155e 0x2e2356c68b13f6 0x1ab431789fb8c12) (w 0x2e7623e84d08d5b 0x26e44fd8c7b1579 0x1ab6344868b0d5a 0x1be24fdc47d12b5)) (q (w 0x283c5cfc01b088e 0x2e225d5c6ad08ce 0x1ab45d5852919ca 0x2e262fe8c5e8d5b) (w 0x2a125d5c4e51255 0x30525d8c5dd0826 0x81c36a4bb784b6 0x1f9630489550fca))))) (q (q (q (q (w 0x1b3a5ddc6ad10ed 0x1fb436e4bbf96e6 0x105602e84149797 0x25925eac1bf0b89) (w 0x259636e894b0fda 0x7661f0873103b1 0x237a1f0c1df1a1d 0xa2c66a473197d2)) (q (w 0x119c31a428b99be 0x2a86550872297b7 0x29a5f4c3f10a4d 0x1b725f8c0810066) (w 0x3b44be482d905a 0x14bc2b74035806a 0x2fde011810a92fb 0x18da603c0971ac5))) (q (q (w 0x11a40544c0b8b76 0x3440a44c1180d6 0x5cc0ba8268982b 0x9e01383a6982f) (w 0x29821d3c6f30db9 0x8da530c5e911ae 0xa5a52bc23914ae 0x11742b84c2b8192)) (q (w 0x30d605887b4985f 0x1e8261bc1e71115 0x1e8643088cd0a7a 0x21860ba867b1881) (w 0x167a466c2551b35 0x10e611d86370872 0x1b42580cb010479 0x255261dc33f142a)))) (q (q (q (w 0x6ac55b4c4383ce 0x167c1dd8026956f 0x16ec0c88c0b0476 0x18c450c89f0804f) (w 0x314e1618ca29433 0x20b262fc78d1201 0x203418c482d87ae 0x343450c480d8636)) (q (w 0x11f41eb85129433 0x21dc43d887f1106 0x31fe57386c68a27 0x1dea644c40307bd) (w 0x1df2647c4df09c2 0x2004501477d98be 0x161c2cf4a038ec6 0x14f437c468f8d1e))) (q (q (w 0x294652889009923 0x2645514c9b8712 0xcac63f40998076 0x207632e881c9547) (w 0x26b24dbc5fd136d 0x164a63fc45708b6 0xc820c1c57f0306 0x1e9c59c457f85aa)) (q (w 0x40600d81009947 0x220a655c01b11bd 0xe9c2ec428d851a 0x32d617288b0874f) (w 0x252a65bc7f71109 0x32dc4394cbb8036 0x19463288aa8996f 0x193418d86850a41))))))))) (q (q (q (q (q (q (q (q (w 0x21c2326c6870c9e 0x71c4ab464f84b6 0x5c430489da8d0b 0x2aa652b887093b7) (w 0x167a665c27d1245 0x97c5d6439f873e 0x13442508488975b 0x12b43354489899e)) (q (w 0x203c1958aa30d86 0x250451d44a191ae 0x19ae231855f134a 0x43a66ac3f119dd) (w 0x5946384cdd806e 0x33b40df897298e3 0x33961f888fe837f 0x2542677c3451ac9))) (q (q (w 0x8e60f382390366 0x1fc2678ca410bbd 0xf2e084810d0796 0x51a062c0590189) (w 0x27404d47f18242 0x11a45ed8a848137 0x330a04ec5fd19da 0x316c11b4cc38a02)) (q (w 0x130a62dc2871632 0x130e4418cab048a 0x2e723f7c24b0fdd 0x10642d94b9d8712) (w 0x28c10481ee8b67 0x33e65ff886699eb 0x1be267dc3551201 0x34bc1b54cff8a62)))) (q (q (q (w 0x17861f785e09a07 0x303c507812514d1 0x79c2ef4a6982a2 0x343612586249a0b) (w 0x343e3b689591101 0x6e2697c02d1609 0x104c22141b9800a 0x365c53d4d35888a)) (q (w 0x11cc265419d833a 0x240e481888494f7 0x57269bc5451661 0x5d46104d39862a) (w 0x248627189209843 0x18466348c210c21 0x2241d183e50889 0x34f6271856e9a77))) (q (q (w 0x2ef269fc4e30ae5 0x18da6a2c3790916 0xbd416c4d558b7e 0x59a17ac0ed0326) (w 0x355e05280a30066 0x303a6acc08305fd 0x25644384d5b96d6 0x2bc61a28af09ac7)) (q (w 0x2d9a0f1c1e31819 0xd644a94c0d8a8a 0xef621083bc92a7 0x2c1a210c9c5092d) (w 0xd443dd44978012 0x27161aa8db68f77 0x333a583cc611a09 0x29241f54c618d1a))))) (q (q (q (q (w 0x29261a88aa287d7 0xf2306c6110c19 0x6c0f4403d86f2 0x18460b28b8283d3) (w 0x9a551c3551a51 0xde4236402784be 0x2e0e1aa8d4288db 0x344a141c1650505)) (q (w 0x1a740554ccf86be 0xd661ac87388157 0x11b201ec46b0079 0x49c141446d86f6) (w 0x1ce61cc837c8507 0x206a326c64d0cb1 0x138c46346598112 0x133e11984ce9037))) (q (q (w 0x2ada463c2e510e5 0x260c69e4d058482 0x2da42204d1386d2 0x11f45184b6991fe) (w 0x21f2518c87b110a 0x6344384d29928e 0x215c6488da0831b 0x2eac4134d439256)) (q (w 0x209e48488190492 0x233a484c2330995 0x212a5d5c92b190e 0x15c427288570a5e) (w 0x5da643c4c50ae6 0xe2c3174d658d8a 0x300c2ff8bb10c6a 0xd361a6814a8717)))) (q (q (q (w 0x295a2ffc3450a19 0x1641ff41df83be 0x1c004808c87ff 0x24d460486f8811b) (w 0x30244c7811a9763 0x206249ac93510f6 0x534607498f8036 0x231c4424d6982a2)) (q (w 0x224665a88909ae3 0x32d644e82e511dd 0x24726bac38b1565 0x210c440882b05d2) (w 0xba643e8873110a 0x211e42389811201 0x220248ec2e50fad 0x3ac53b45f78bee))) (q (q (w 0x35e648a883a9aef 0x1d52065c0eb0195 0xe2426547558cea 0x148c5fc85268997) (w 0x177462c85e497f3 0x355612f8d5498b3 0x35f647c8405127d 0x15bc2b9844b1525)) (q (w 0x12c0fa872c8adf 0x2212549c30b0612 0x33a6c1c84305de 0x307c08440cf876a) (w 0x30606080bd0622 0x21e423e808503d1 0x140448a887b014e 0x220c29485490a9a)))))) (q (q (q (q (q (w 0x30c42ff8ba50216 0xd14657800701a2 0x2a446078c4d183f 0x30c60a88d7b0072) (w 0x159c5a28acb142d 0x1d8c3ea83670a72 0x235c33486671356 0x6c43f8a611956)) (q (w 0x257411b4acb9102 0x7044428c491596 0x86c16d82fb036a 0x8de443830502e2) (w 0x313414e80c103fd 0x2a4401c8a130102 0x35c456540c182a2 0x21f43448c0b110a))) (q (q (w 0x21e426e8c071936 0x35dc08980dd1a42 0x221c00d823714ee 0x34409080090072) (w 0x21443b8151181e 0x22146b889cc9427 0x286427d887d1102 0x2f7426e841f0322)) (q (w 0x2114053809f0476 0x31340688a130226 0x30460780390036 0x30c40a88323046e) (w 0x217441240c19522 0x284c1b186351102 0x21443f88870036 0x25c040807d0016)))) (q (q (q (w 0x3440a5814713a6 0x20403e829d0016 0x32bc0a88c0f02e2 0x6d456c814a812f) (w 0x313411d812101a2 0x25c5488039014e 0x2a446188c0f0182 0x2db4441409782a2)) (q (w 0x6d628688828183 0x25a11bcabf0ba9 0x26d204bcd7b02e6 0x2a4418c800b0516) (w 0x32bc57c8baf04c2 0xa2e182821b12ba 0xd8441285690fa9 0x42406e82cb06ca))) (q (q (w 0x1c0c01989ab130a 0xaac439800b11be 0x54413882870512 0x21f2286c0d50036) (w 0x175c4eb83d116ca 0x20b40aa88770baa 0x26d643f801b11be 0x2e3c43c847f1941)) (q (w 0x1a4445d8363066e 0x1a4c60488c71596 0x175c1ee8687110a 0x235c0aa87ed1002) (w 0x21fc00d88df0dba 0x221c26a88810536 0x303c04b82a50516 0x2c4da800d10f6))))) (q (q (q (q (w 0x454094812110f6 0x143418c831b038e 0x21fc443888109aa 0x25c1528af70516) (w 0x24d21eecd7b181e 0x2fc411d8467032a 0x454094898b0102 0x1ffc1e5447f84c2)) (q (w 0x28740a5806b0512 0x98423f81470636 0x35ec0a880d507ba 0x303c1528af70516) (w 0x33a430743cb812e 0x1a410c83d9176e 0xf2c548817703ba 0xa94145815115ee))) (q (q (w 0x1fc210ccc0f012e 0x35c446c428b81a2 0x42432d84dd01da 0x221400d82bf0226) (w 0x21840ba8c47057f 0x42406e88d48797 0xaac1eec8731ae2 0x2c1e58271050e)) (q (w 0x35457b801b0242 0xf721e5c2a510c2 0xd7450e8271050e 0xa9400d88610796) (w 0xa466f43cb81aa 0x2ebc60e800b0212 0xf2c182821b12ba 0xa9457b82610132)))) (q (q (q (w 0xcc15f409981aa 0xac415b835d1316 0x3104657886101aa 0x3e2084ccaf02ea) (w 0x34245f88c1f15f6 0x330c358803b18e2 0xac606a854b158a 0x19fc00586b117e1)) (q (w 0x4241588aab174a 0xa9457b80d50132 0x2040198b2a8133 0x5dc1ec800b0213) (w 0x86457b80991522 0x35ec04b8c0f054a 0x17dc40c409782a2 0x8664d58caa8133))) (q (q (w 0x23a2152c70710e1 0x168c2d385a5190a 0x220a158c6250c46 0xf5c21742b7987a) (w 0xe242bc8a78857f 0x44415a810a8797 0xf660e8871c856b 0x220a1eeccaf10e1)) (q (w 0x26223fc87b13f6 0x8cc43740998036 0x1d8c3e08881110a 0x169612586228a1b) (w 0x83e10780a104d5 0xb8438c87bd0dd1 0x1dc1ac460f85ba 0x3843f44687839e))))))) (q (q (q (q (q (q (w 0x100c20685d28d23 0x6bc0d2858e8807 0x1ef62a58cea8e0f 0x25b21c5c7ab0715) (w 0xf1c39d87630586 0x1f0619581d111ae 0x1fa645585791151 0x24aa3f8cc3f1135)) (q (w 0x218644287ff89c6 0x1792437c1d112a5 0x1e3421948bb92de 0x33b40df8266926b) (w 0x26d6044887092bb 0x2aca4e9c96903fd 0x25724fdc5fd1582 0x1792509c5fd1972))) (q (q (w 0x2b5a37bc5dd0dee 0x57c4954abf8a5e 0x16845a5415f88a2 0x2b2e0448afe9583) (w 0x28740948d5d1295 0x8ec11f82db0416 0x13c617784f095b3 0x213a57bc84d11c2)) (q (w 0x2bdc37f88e909e2 0x111c1e88a0f14fa 0x3b40158c9d088a 0x71c00d828705b2) (w 0x22411d823f1a36 0x6543468acb0d2e 0xc5c01582d889e3 0x2243498bf9088a)))) (q (q (q (w 0x238a427c1951a36 0x21fc2eb86ff0bd2 0x6c16c83111326 0x2bde34b868d038e) (w 0x189465386ff10f9 0x1bcc57b8c9d088e 0x220446b86dd0fce 0x6c278817704be)) (q (w 0x8fc68d81dd038e 0x2b2c34b80890476 0x220c0ca868d0d26 0x6c56c884f07a2) (w 0x21e43498089032a 0x80c3c283de89e3 0xcd44324785880e 0x1e142ea85790316))) (q (q (w 0x89c39d8049034a 0x1b7437987230e7a 0x24a0d2c2a30036 0x32241ef88350812) (w 0x28b43c38707035a 0x9c432484810dde 0x71c2e881d30632 0x91436e8939034a)) (q (w 0xc8c4a582a311be 0x3574441801b1032 0xc642408b5e8127 0x1bfc38381c7145a) (w 0x91436e89390af2 0xa8c43e81a591be 0x220c40c83231296 0x21e46ae809310f2))))) (q (q (q (q (w 0x24e00d85070252 0x21e40c581a51105 0xc740e381ef03e6 0x252c40c82a30646) (w 0x1c8c39e88710582 0x24c5fc83d1141e 0x33ec380800d0582 0x6c27888710d2e)) (q (w 0x21c40d384270d26 0x11c2049c87f09e2 0x220437b807119ca 0x92446588870cd6) (w 0x16141f5882b10b2 0x4a42238d5d0d2e 0x24c1f88bf914e2 0x1a4c00d84f110e2))) (q (q (w 0x26944a086d28127 0x17945978b69062a 0x2fe42c284670bba 0xfc434b899519ca) (w 0x29120c5c0830d26 0x69e4d286930696 0x2a3a0d6cdab1255 0x358a1a5c46708c2)) (q (w 0x43c01782db032a 0x24ac55c80ed0066 0x130427b8c0f035a 0x20c1a5819b0972) (w 0x1a4c391876d088e 0x269455d89490036 0x11940c5846708c2 0xd2c21a81a68697)))) (q (q (q (w 0x118423284670316 0x43c17b8d80834f 0x1e84076803309c6 0x147466b84b51a86) (w 0x137437c88d7101e 0xbde48089810ae6 0x169415181fb0561 0x25644e2824b1392)) (q (w 0xbc0bc819510e2 0x6b455c80ed0066 0x1c8c39e876d0d1a 0x15cc24f88d70fce) (w 0x23820d6c9011302 0x6b446184e30d1a 0x20c2b982f7086a 0x119c4a489011302))) (q (q (w 0x6b600d8697088e 0x13dc06b84af0215 0x35ec60780ed0066 0x6b64a481ad02a2) (w 0x14a45868c0f0df1 0x111c23281a7035a 0x15420d3c18b0036 0xa1c1e886f31592)) (q (w 0x289c5fc80a70dba 0x25c43f89d7110e 0x35ec43e81290066 0x20c00d8151181e) (w 0x69c349818b0d2e 0x32fc67a41ad8126 0xb6c58f82d88563 0x299c65f42f79296)))))) (q (q (q (q (q (w 0xc8c16c831d050e 0x1a44a5881905b6 0xac05380a1047e 0x20c221802d0042) (w 0x8fc4a5434b8036 0xac452789c887bf 0x347453343eb90e2 0xa1c2ab83eb0476)) (q (w 0x237c122808304e2 0xc0a204c01b0d2e 0x289c16c823b04ba 0xb4010802b0812) (w 0xd2c0b2868d0886 0x1e42181c6930106 0x2fe41818d590d1a 0x1a4c0c586970252))) (q (q (w 0xc0e0d68093034e 0x20c6ac868d16b9 0xce4432434b8d2e 0x30e463744b991c6) (w 0x69447488eb1242 0x203c40087e70f42 0x14f431e41a591ae 0x13c6473886b11ea)) (q (w 0x13c415181a50971 0x91443885571392 0x235c46f8d1b101e 0x1eb420483170626) (w 0x3400d81ad0606 0xf944f486930316 0x69c53880210732 0x1400380930106)))) (q (q (q (w 0xb416c82710d1a 0x2d6a0d2c02b05b6 0xfac1898c191326 0x2b245ad43eb8c2e) (w 0xfac4404409900a 0xc444c943eb8436 0xfac4388d1b0476 0x19443b381510812)) (q (w 0x1a3416c8287034a 0xe6401680210056 0xf944f4818b0d26 0x20c0d382db14e2) (w 0x110c00280070126 0x20c0d38a7107a2 0x69600280070126 0x8fc5c18beb10e1))) (q (q (w 0xd2c391894b0eda 0x20c00d81ad0606 0x140c581a7034a 0x343c43841ad800e) (w 0x355c03782091a36 0x20c607894b047e 0x34dc00281a7034a 0x1c00d8723035a)) (q (w 0x31a467743038d26 0x1c0c58303170a 0x62e34981ad1a6e 0x31f460783df1aad) (w 0x356434688050ca2 0x694041801b0316 0x1c0028697034e 0x64c0ce418b835a))))) (q (q (q (q (w 0x1a5c0d3818b032a 0x1c0028093000e 0x5dc2ed8c1c8127 0x2f141fe81e308ee) (w 0x141bb839908c6 0x6965f688708317 0x24c0c5868d0b91 0x1a5c0e086930b0a)) (q (w 0x62c34685c48317 0x4720c5c6970382 0x89c0e385df0bce 0x235c038873d0fce) (w 0x1e3c22189f50e46 0xddc1cc83c510e2 0x17142e18bd50cb2 0x1a4c2c2801b0d1a))) (q (q (w 0x1d0463f411d8b42 0x2dbc571865f058a 0x21ec23f830110c2 0x21f44eb88851766) (w 0x20ac43c888310fe 0x1db4480879b141e 0x21c446f82450e46 0x2fcc2e48bdd034f)) (q (w 0x1a3434983050036 0x6b604980050d2e 0x6c0d68089034d 0x1a5c3468693060a) (w 0x28c444341a78126 0x237c1228883035b 0x2a2c17a8826858b 0x111c5c485c90646)))) (q (q (q (w 0x2554509895d05fe 0xc0e00d8871000a 0xf142e482f5190d 0x1e221a5c093088e) (w 0x9c41a584431386 0x24044c08303058a 0x62c08e81e30d1a 0x1a4c34b85850126)) (q (w 0x283c00d81a71596 0x6c162430390f2 0x255454588c0858b 0xb1443c434b800a) (w 0xb64138834b058b 0xc0c1cc802d0056 0x47434681a71596 0x1a4c34b85850126))) (q (q (w 0x1694440411d8316 0x283c4a5418b8bce 0x69e16d801b0f8e 0x346c11d81dd01d1) (w 0x69c4388089032a 0x264c66484c281d3 0x5cc16c82710622 0x774582826f0056)) (q (w 0x346c565823b0d1a 0x1a4c0028089032a 0x69e07486970126 0x21f443d8ae310fd) (w 0x237c122887904df 0x220c04986970036 0xac58243038d26 0x34ba1a5c0050046)))))))) (q (q (q (q (q (q (q (w 0x9c41a582d9004a 0x3a404980050606 0x71c0c585de804b 0x64c0ce873b088e) (w 0x1a4c2c282d902f2 0x235c3f3878f10e2 0x283c40c418b8036 0x6763c7801b0646)) (q (w 0xc741e881151671 0x840e243038bca 0x6b20e2cc59088a 0x220c0e285db1832) (w 0x71c113807110f2 0x237c12287230e7a 0xc0c44141ad8036 0x177c2f388791062))) (q (q (w 0x21c4074811d035a 0x24043d3826b0f1e 0x1a3400d88d70fce 0x67416a828704e2) (w 0x1a5c2c281a7004a 0x21f20cec0930d26 0x110c22388811206 0x6740c580230056)) (q (w 0x235c3f380250d1a 0x1a5c00d80e9034e 0x3a655c892a804b 0x110c2238a0f0d1a) (w 0x6c01180ed0056 0x230c69f88e08317 0x283c223892a833b 0x1a3443c89a70036)))) (q (q (q (w 0x9c434982c4834f 0x1a340d981bf05b2 0x105c4fe826707fa 0x29c431b862f0422) (w 0x24c002818b034e 0xbda08ec025023a 0x8fc68d81dd0036 0xac0ca823b04be)) (q (w 0x2240498005160a 0x9408e8acb141e 0x111c6bd80e8804b 0x12b46d840898036) (w 0x252c35488ed03fa 0xbbc3558db513ba 0x235c40087230eda 0x221449588cf0816))) (q (q (w 0x11643d940e98036 0x14ac4e48c6f146e 0x3a4425885510a2 0x1f9c49588cf0816) (w 0x35ec049801b11ae 0xbbc51b40e99572 0x3a447088dd109a 0x21c400d8d7b1572)) (q (w 0x235c50140e98d26 0x210c6bd8ab90036 0x22604480e9110a 0x33ec3cd84e30f49) (w 0x119c221837f110a 0x24c43d80250106 0x3a6349887110f2 0xbc5ac84bb0e71))))) (q (q (q (q (w 0x9a40d980351636 0xcc07680a7041e 0x11643bc411d8106 0x31bc206820302de) (w 0x127c68184b9128e 0x242c2ed837d1832 0xe6466688850562 0x9a40d081b3005e)) (q (w 0x235c3f380ed10e2 0xa8c1918c1702ca 0x8fc1b68a711032 0x1a4c391876d000a) (w 0x4740a8801b0126 0x94041803301d2 0x814666418b8112 0x20641918a710316))) (q (q (w 0x54400d8093047e 0x94074811d02ca 0x16cc538418b8112 0x84c104831c834f) (w 0x4c40c580a3034e 0x3a4049811d02ca 0x22401280830066 0x22141258d288113)) (q (w 0x224223811d9102 0x1a5c00d887101d2 0x6c6bd82f68113 0x211411d823f1a3a) (w 0x24c0028b050056 0x20c044819519be 0xbcc16c4093804a 0x3b4074ca1f163e)))) (q (q (q (w 0x211411d8d1d0126 0x20c04481951a36 0x25ea012c68d004a 0xbcc6a740898046) (w 0x42c25b809a8127 0x834050894901ae 0x1412098cb2b00d2 0xbc06b818b8732)) (q (w 0x5dc0c980351636 0x1a6460780930262 0x54450780830066 0x1d7a01ac0ed0d1a) (w 0x1409941318abe 0xe6401b83ce8267 0xd601a8d7a8327 0x69e00280870fa5))) (q (q (w 0xfa4033803100c1 0x2922033c07f1452 0x6b64a286f90c36 0x6ce0ff8bcf1715) (w 0x252a0e2cc5710e1 0x5cc3f942098496 0xf340e185ca841f 0x236425386c08387)) (q (w 0xd9c4f2877b0cce 0x16b446b880f0ec6 0x84646b87e70c42 0x177a109c01b0ec9) (w 0x2c1c652426799c6 0x221c357888084d3 0xac63fe84a084d7 0x17544ab8b450c7e)))))) (q (q (q (q (q (w 0x1e6437985e9065a 0xcac53087230df6 0x2d1415842c586a2 0x2d3431042b186a2) (w 0x17544ab82c50c7e 0x1e6437987ed065a 0x298425687230df6 0x292420583510656)) (q (w 0xedc54c42c58bd2 0x1884170840b058a 0x1e643f6896d104a 0x298425687230eda) (w 0x17a452483510656 0x9a60f38268858b 0x30ba16ac4e313cd 0x3612126c24d122e))) (q (q (w 0x2c8c67642ef99aa 0x152466b42f38bfa 0x2a8438b80ce85ef 0x14f44808a1b1922) (w 0xc0e206894e819f 0x16ec0c8825f0871 0xa401189508323 0x10c03181d88697)) (q (w 0x4f4186851103f2 0x10e38a87570f46 0x2852031c44f1921 0x121451d413d83ce) (w 0x7e64248b8883b3 0x33fa186c50911f1 0x17c582435182b6 0xb94550405f888a)))) (q (q (q (w 0xaa449b439993ca 0x1a9c0fe83b509d6 0x1c0c4888369142e 0x2aa1e6c8d70ec6) (w 0x110a0cbc195032e 0xf8a1f4c23b0b32 0x1d641c9891b0002 0x25344d6893f0ee6)) (q (w 0x15c452a84eb0a76 0x26f43f689810ae6 0x113c3b187690ed6 0x7e60fc8cec8003) (w 0x29721c9c3e90c6d 0x2a6c18e43e38c52 0x17541e881c70a46 0x19221f4c5e913b2))) (q (q (w 0x1b7c3ba827908f6 0x17ec56387dd0fbe 0x4c10081ab0c32 0x8ac39d83b30092) (w 0x24e4391873d1902 0x101c46f82450dba 0x21c2115c579074e 0x6c49e42318462)) (q (w 0xfae32e8a6084f3 0x2a82204cc5f12c1 0xcbc3e444398276 0x14ac29689ac865f) (w 0xc36186856c88ef 0x10cc1eb818314fd 0x15a44d6876f0852 0x24e4186844b0892))))) (q (q (q (q (w 0x33ec36e87a71302 0xe2423a847d06aa 0x1b6c10e83088307 0x179c524430d84fa) (w 0x332c54e873086ab 0xe14620442984fa 0x10ce00d892a870b 0x43c2168021007d)) (q (w 0xefc098403f89b6 0xc22098c5c906f2 0x190416943bf911a 0x11ee32586ce885b) (w 0x79c53582391605 0x8e65a9888283cf 0x11fe6b885f71975 0x70c2e581c10225))) (q (q (w 0x18941b28a168383 0x235c3f385ad089a 0x7fe0ff88708387 0x2a226cd5510e1) (w 0x25b443a44a181a2 0x2f2c31244a7910e 0x13c652c88708977 0x10ba282cca711c9)) (q (w 0xb7454943d387a6 0x32ca0d4c1a904fa 0x1f4529450984b6 0x14ae4dd88828a3b) (w 0x220a14cc63b0531 0x19d4441452d8cee 0x15b62c088828aa3 0x220a2c0c63b0d05)))) (q (q (q (w 0x18ec2c345b392d2 0x16ee32988828b0f 0xa5a2e1c6551105 0x18ec24d42978c76) (w 0x171633988828937 0x1262247c48f1105 0x18ec24e44998c76 0x125624a8882893b)) (q (w 0x1a6a2e8c6571105 0xa5444145fb8c76 0x66e31d819a852b 0x292a2c2c63b0b09) (w 0x18ec081463d8c76 0x18fe31d8b088207 0x220a281c63b0a05 0x18ec5b3464196a2))) (q (q (w 0x194e31d8b708c97 0x220a28bc63b0a2d 0x18ec61946559746 0x19ce31d86808caf) (w 0x306233ac63b1659 0x18ec1ba46778c76 0x1a0631d89ce86eb 0x155a341c63b1979)) (q (w 0x18ec4e045578c76 0xef631d83bc8d27 0x220a34dc63b1819 0x2d444146af8e8e) (w 0x1b2e3658882816b 0x2d822aec63b0ab9 0x18ec4f646f78c76 0x1c5631d8bc88e03))))))) (q (q (q (q (w 0x2cc2289c63b0a25 0x18ec30647178c76 0x1ce631d8d368c1b 0x130a3a3c63b15e5) (w 0x193444144c38c76 0x1d6631d8c208c9b 0x220a3afc63b17f1 0x1d5444145ff8bfe)) (q (w 0x5660ac88828eab 0x220a3b2c7bd1105 0x18ec615476793a6 0xe1631d83848ed3) (w 0x220a31dcb771105 0x15e4656447b88f6 0x19544d9831c8edf 0x1dce32e86a68cab))) (q (q (w 0x252a3bac4470ae1 0x181c63a47858276 0x2ee2303c6d50da6 0x22dc3c3c6dd0af2) (w 0x17523c4c01b116a 0x1b74379882d08a6 0x6c48044538036 0x220449986228f1f)) (q (w 0x2ea409b814c8f23 0x1e662d18c80826f 0x19ba3d0c01b12b5 0x9f446a47a38ff2) (w 0x1eb613e8aee8f4b 0x145e26d85170f95 0x2dbc3d9c99f0e05 0xace15982fc8f7b)))) (q (q (q (w 0x1be23e3c52f0df1 0x105c21f47d38d72 0x1e4c5ed85990c26 0x10fe042823b08ce) (w 0x196c44282e51035 0x98c1068d5d0da2 0x2b542a485290c12 0x1f2c4d2860910f2)) (q (w 0x1f765e689da8b33 0x18242cc86d5041a 0x111c600459985a6 0x1d44d047df8df2) (w 0x1d611f825b10e2 0x182429487df1349 0x11ac59247df86a6 0x1fb46ae87de8fdb))) (q (q (w 0x152430489a50b7a 0x2a8416186448fbf 0x22a445587e91902 0xd4c38189ef0f8a) (w 0x191c08a85248fe7 0x1fca323c27d1396 0x182c20986471aba 0x27bc32d8cc1155e)) (q (w 0x2af42d083530e06 0x81c2c289550b7a 0x182436a83230b6e 0xf5433c85991a4a) (w 0x1b5410686310fbe 0x209c6090fbe 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,53337788649276247779979082429871947805),(1,220453289410566),(13,63),(14,3394610785512663367712),(18,963884132261617799),(19,72846304045474638944657577),(24,114363102224523),(26,113811735502881),(30,72845750544066088493457553),(31,4381532852081048213366829793575056),(33,4649849668905177246855952763819621033412083729),(39,1117024664419754118),(40,6494024117452704669832),(47,8634058125027579355278),(49,4612194968620151078941),(51,936862535705043083),(57,264946977058585752973116407825),(58,72844311558362866643296273),(61,2877773149089082458118),(68,114363102060679),(69,788221204657979531),(70,113259563843727),(73,55315034689386229911437448),(75,102816082436129),(76,131951059501088),(77,66498631664601462463430801),(78,76473450479738995181224081),(85,126456119214201),(86,139104395698349),(90,6936818041063652671602),(92,139104932995244),(93,1085487920612253835),(96,74962403881174953736159346),(98,119860794843279),(101,64987511238522682488291475),(102,30789479956497),(103,37781219529465219518799898),(105,527418073891008798754985894024),(108,990912328639144083),(109,534854175943384603354314457224),(111,117659959230487),(116,3793263735438554786575352534868118),(121,117657945956491),(122,117659959230615),(123,8080597252170094690443),(126,562998336094142493),(127,9150670554527931367533),(128,563016481593065532),(129,9335169523761758765171),(132,435807790716356108556700885127),(140,1824007880823758854),(141,12766200854575686836250),(142,9150666050919712931887),(151,11585073225236054728730),(152,614091105900306089425457766568),(153,8634008573885799587975),(154,3383607),(155,544759510679549847462585925770),(157,136351656902713),(158,1103511113872875695),(161,121508719665298),(167,4612231016110881308731),(169,1630433368712503394),(170,3416427),(171,1139547610761617589),(172,8121106521),(174,8080516174183870578843),(175,396360202078855185),(182,1761382),(183,222104838832168),(193,6774579850774060124983600370540577),(195,16322417233370934451429382),(197,74961407666921881160179847),(198,100616656707630),(200,8892371099300633370793),(201,70125667467950870095929479),(203,100617059360889),(205,1103499570611110003),(206,106394622747093496196890656),(210,932345739991900206),(211,8486434621845811880075),(212,6368961373794408245402899765927982),(214,4612194975766976880672),(216,13208332681418425950255),(217,76170997447705630625464474),(218,6936818041062914310258),(220,1035945575932190859),(222,594274089419844137426158207116),(223,1139543212648169641),(224,614090803631881119930512515220),(225,36574175403863393710882849),(226,96767157788718),(234,13355924648406880313355),(236,76473561187229983072297136),(239,71032878224385271357874344),(241,1085496717980688557),(243,1058448728514576526),(244,1053962173397303378),(246,8707921672960638042284),(252,1139543212648005808),(255,1058448728715903022),(260,508940846511808544),(261,6899915548466227757198),(263,131953543487632),(264,2535600816102105108160787746521128),(265,4612208486565724749856),(266,1085481872090595501),(267,138554573168781),(268,381),(274,130868396936808676827742222),(277,20605366681673887102344423472401563686),(280,97317987409966),(281,126457662332999),(283,60150102410084754279964678472482504744),(284,842266599142613106),(290,3416435),(294,279802256459955033813559681038),(296,1441182120080048145),(299,33851841631294956146851856),(307,9298240006267967348906),(308,9298240006267967332527),(309,9298239935891034996798),(310,56831271426894235342291427456484769871),(311,111834272426527463511351346),(315,1085481321395208337),(316,544999334170386520),(321,72845861093901949281116299),(325,56826413324833400894414988),(326,99517816004722),(328,102816619585650),(329,594249002253475527738933313610),(330,102816350888050),(331,819754100241612915),(332,837768498751094899),(334,102814740168737),(336,299615947176828843780154654747),(338,71032730812568866141732910),(339,36272091640024608841080881),(344,309521281802300122541280624689),(345,1116996623853338792),(346,7969808679346279465096),(347,1139547610761625714),(349,1139543212648267957),(350,134700644655253),(351,12322906976431257542670),(354,309521281765379585857793982512),(360,66196141802109452939427862),(361,2039922),(362,12987070844371237863453),(363,11437499272096421175318),(372,9150666050926558773392),(375,8670987648569691291822),(376,118479157797546218477649944),(377,76473745654670720167706769),(378,824256599686324359),(379,1139531115805499549),(383,1085481323139809415),(384,1441182670238515217),(385,37480722275687667310362664),(388,1414163272303001642),(389,1414163272303001626),(390,6369444173129812637842476311650351),(391,1414162721943142426),(406,11585118260682304167978),(407,562982392370012186),(413,37478951172067865624117276),(421,1058448728514551943),(422,623988277582909994478114914452),(424,50033148280861),(426,130300517253179),(427,8634058074443668545626),(428,463901001343385614),(429,96768432914478),(430,1139513522210095258),(439,120410617364555),(442,626472622134709627167352127603),(448,297137346941367964621597106216),(450,626472622134709627167687671923),(453,8892389113699075989684),(455,138555109056627),(456,846849518089030855946956030024),(457,72845455409661261185933454),(458,76472638732920062094139546),(459,76473081472792229632860314),(460,123617277286583903965216800),(463,8560329705973458714759),(464,1040449725315760270),(467,481939041164967978),(471,93468018196519),(478,1067473522573025395),(479,6368825186185023938097789209231366),(483,481918149437308975),(485,886401642377635721902182555727),(486,2454429078053575511944207574302752),(489,6774550139004043850762386988482574),(490,139104597278893),(492,481918149437284378),(494,1058449279075876910),(495,97310940266528),(496,1058442131310518414),(497,72846525437937515333279914),(499,1085496716705767594),(500,7708211984171665776226566818062434),(501,37783396492999086156791868),(506,1058460275534078091),(511,1053962173398212751),(513,1630361895557537869),(516,3948013103325702045758),(519,11806479223652149010464),(521,9335174030110097776695),(522,995415378242396315),(526,1058470171273437386),(528,990912328639283339),(529,11142315338119512449038),(532,544759810254353795049513738282),(534,136895842115635),(535,1504246261309063182),(536,1504246261309030414),(537,5906235424),(540,9150404799259163983904),(543,5111763977948954719381432126767249),(550,1121528812326428718),(553,69521277926230652866912298),(559,15503138905),(566,131955691233486),(567,128657490829387),(571,213311497658440),(573,9335115480016474161266),(575,1117024661198209056),(577,990912328974688403),(578,9335137990317962666160),(579,1040428282691068039),(580,846853145309220564801958363154),(583,120410819158130),(586,120410684416114),(587,8634062628076712550547),(588,963886882650996851),(589,981901281160478835),(590,981902380672106611),(592,707149264137044102),(594,1761334),(595,1441290431706366000),(596,931043344219167655751412285492),(597,114859759342597480827494432),(604,1135033560404377661),(605,508963937866727472),(607,1099002567986659442),(609,1053968764427460658),(613,12618036865563303231567),(614,1540279456911474710),(615,12618608887587232473110),(616,1540278906820018198),(618,131957099831405),(628,129205167022126),(630,224306345377817),(632,569514684466392648589430013998),(634,36271058496239748084465688),(635,990912328639144093),(637,136903761952921),(640,14832836817),(641,8117553798412569755763),(642,9150666053128802877545),(644,1085496714558021798),(645,1062978719843835950),(646,97025447690124919439114327),(647,12765664863547799822362),(648,1558296054712582170),(649,104580717454789895864901658),(651,8154433776309922652310),(654,61057211016662830317445259),(658,990912328102002771),(661,1062978720179241074),(662,134704470073458),(671,37480131907821365445066780),(680,139104664068210),(681,563013731203137596),(682,871585959134056323021737222176),(683,7505115550093174195750185911320626),(684,1585329197416046624),(685,34760565381070958293868591),(686,579422134970316159343226077299),(687,132505379938511),(688,129207784136843),(689,842269349196808334),(693,1058470171944280203),(694,129208120270962),(695,15054128499941211496480),(696,193520221159456),(697,193519952724000),(698,1085497268072161425),(701,8195009592078595304595239553302568),(703,842273747042099354),(704,1117027411990839411),(706,15436898419),(707,15705333875),(714,8597119600884155211944),(715,8892380109248801398926),(716,9335137989215363416119),(722,1657386792527724591),(729,842271545871089778),(733,15235440754),(737,15235178610),(738,139104664330354),(743,11437819058456290058278),(744,14161436786),(752,1062978718434410635),(753,1062978719843696715),(761,1657393389933232205),(762,37783101318056363772248104),(763,16107307057),(765,1117019165787865203),(767,9334894770645156020338),(768,96768433111086),(771,9335137989766931775669),(773,1121528812594897041),(774,72544293987523164351414387),(775,960732746672498006682182737958),(776,75264524574524632911257745),(778,1819518574713471015),(789,2039862),(797,1139540460714762354),(798,1117027412326383731),(799,579422437386274564424498511987),(800,986399381619105906),(805,9335169526510537777267),(806,68312389427989571186147442),(807,132503030833198),(808,1139531116610805917),(809,6899902034917157068915),(810,6936818041062712983666),(811,56826413437437135541125235),(812,932341891634372743),(821,9335137998014544224463),(823,921139219441970303187357696050),(824,1139544862318485692),(825,9335169526508390031475),(826,9298239943588489093232),(827,9335169523759611019379),(832,623996742055602896474280017976),(833,626472622171535567917967384691),(834,94016633266226),(835,3800385095994014294027),(839,1053969871657287846),(840,93694961032858202682998803),(841,626472622171607639805522198643),(845,9335169526510470668403),(854,139104932995279),(855,8634067138824910782578),(856,132505379938449),(866,139102986346675),(869,842273747041992818),(877,11437499272096421175334),(878,3473470),(879,213856219643910),(880,8486466158039661658246),(881,216055242899462),(882,91277847263391892178780174),(883,218254266155014),(884,213308745809960),(885,119857236893723),(886,222652312666118),(887,224851335921670),(888,224853617901608),(889,3481963),(890,96218677321870),(891,6936818046562150465651),(892,50582904094752),(893,3547451),(894,37782916774058281973399612),(895,4243233078743140909098),(896,6936818044912748806259),(897,3440702),(898,3186967),(899,1612345298024603689),(901,198094285300995605387404460046),(902,3186971),(904,155582103371782),(905,3318043),(906,1103481976277581939),(907,8117553798412234236019),(908,213308745850927),(909,216057524879400),(910,32989308600346),(911,220455571390504),(912,216059672625224),(913,3539006),(914,4611951757196500664346),(915,162181455118376),(917,3186987),(918,32038452888361113923944458),(919,164378196393990),(920,522480784197009458),(921,1058466322848465038),(922,76473708761182573487063239),(923,1761400),(924,9335038907277064642675),(925,279249568330498086),(926,3547439),(927,56825306493165181198278796),(928,3186995),(929,9150620988537844391975),(930,168776242905094),(931,6899902032168378056819),(932,131955220938833),(933,3187027),(934,1117021357562339383),(935,1085484072322023622),(936,3547447),(937,933990),(938,1139531664151781490),(939,3416379),(940,9334894774494520754291),(941,27808651491857247890653213),(942,8671005666816961405067),(943,8080637785666051260531),(944,136355885244595),(946,1139527816330846322),(947,71031291772857637833588850),(948,950359589014364275),(950,3547457),(951,109412029908202684592807978),(952,936862535504150543),(953,13872514559911175979064),(954,193528072994848),(955,3318099),(956,222656742391880),(957,224306009833544),(958,32342566113845914806902846),(960,9298086821201158496334),(961,9150670557827942752464),(962,9150404799259163885600),(963,4243237584543737692202),(964,70730646877534465519370282),(965,3481935),(966,3514703),(967,428),(968,1657456613932236848),(969,1085495067438088337),(970,3383639),(971,34760011924706101771370518),(972,108203325485551235583762470),(973,3514711),(975,129206173704365),(976,63779392733266),(977,990463861641951598581708652594),(978,4243030392569445408790),(979,3514715),(980,1058466322579603590),(981,1085496717980950733),(982,4243233054552609906714),(985,2809918),(986,34456525915544702910005266),(987,37783396497502685851615294),(989,1441184320109936669),(990,4243161012903638188054),(992,37782879745444551734984751),(993,50179614501320403205255507223513284614),(994,3449191),(995,562999986569592864),(996,32989308665882),(997,1761394),(999,15053101674829869383732),(1001,4612212999512543182880),(1002,14020088508102268911676),(1003,1441220604195176480),(1004,3394556734618204373009),(1005,1441214007192444960),(1006,9335169526507584725106),(1008,33853944816845430664527916),(1010,9335137998015013953709),(1012,8634112156672665083962),(1013,7933045819780329840787),(1014,8892393620596902437009),(1015,13577366650333239574575),(1016,8634112154473641828406),(1018,11806461172968749006865),(1019,66524144861216),(1023,544983389036855328),(1025,93469629595694),(1026,9150670557827942711496),(1027,139100906021032),(1029,36573880323514957748928556),(1030,8633923006042299809964),(1032,128657693171867),(1033,9187564045424129376432),(1034,995414828620832910),(1036,34088887386144),(1037,4464634533977860276256),(1038,4612231017211466842174),(1039,1139531116141191322),(1040,1085463728604979342),(1041,34760417753075723381891134),(1048,911198831170329092483483123760),(1049,1135026962529230864),(1053,65289927079803932852248712),(1059,74962256181087481713115168),(1060,1139543212648112304),(1065,121510666248348),(1067,1135024764043100249),(1070,16107814993),(1072,1116940541712908320),(1073,11806425148020893351983),(1079,91277847448039477437923375),(1092,16912711741),(1093,96720965439677298788204576),(1094,17833685210871661313736710),(1095,1085463728873414795),(1096,1116994974383554617),(1097,1117005969499996217),(1098,1117010367546597430),(1106,963872582959571002),(1107,9298244509318174343337),(1111,8855473083357954695207),(1117,129207046324394),(1120,76473708761182573486997692),(1122,1139540460513362088),(1123,12214804537),(1124,124523824041323385225347104),(1125,562984041503260701),(1126,1657393389933256721),(1127,50583440965664),(1128,4612231017210124419128),(1130,279253966913945622),(1131,3383358),(1132,544999332492329016),(1135,3407934),(1145,2213825487468602064910),(1148,1504246261309063238),(1149,1504264403250921542),(1150,39216688545572550453213186462837874828),(1151,113813011112078),(1152,3506238),(1154,1058466322915647686),(1155,8634062630277010899082),(1156,12618608887587232473170),(1157,1058459725644046478),(1158,932357836364963985),(1159,16644243545),(1161,3088705),(1162,119311441690777),(1164,1657386792527921231),(1166,11806479223651947700256),(1167,123624987840968476690931730),(1169,32438948806682),(1170,3088695),(1171,846853145309220565352855535686),(1172,1504253408134668358),(1174,36573843430029008950460454),(1175,3383611),(1176,1080990364070625361),(1177,16107307089),(1178,1932087675817869326),(1179,3099395317540793450536),(1180,3481959),(1181,4243233078742872473638),(1185,3383355),(1186,68723436552224),(1187,4464621029225822404656),(1188,116562259992721),(1190,61147003124512628533347499552801423432),(1193,11142297321521979711530),(1194,1139543212648317098),(1195,68723436568618),(1196,1441214006924009504),(1199,562999986703908926),(1201,11142887365099632590862),(1202,36574175408367542355755040),(1203,50583440965657),(1205,1396182408629731366),(1206,1441220604195176496),(1207,1859799),(1208,222104838873135),(1209,1139543212648366288),(1210,1139543212648317130),(1211,3691380761),(1212,1139513522008596634),(1214,1585335794418778144),(1215,1058459725644292241),(1216,3514721),(1217,2892097),(1218,3449143),(1219,1499256),(1220,120407060603014),(1221,102814874558598),(1222,3383643),(1223,4026925088),(1224,32438814507037),(1226,1058466322915647630),(1227,3481903),(1228,8634067138824709456076),(1229,309521584070535899066608844832),(1230,9335151509361906786461),(1231,3449175),(1232,463901001410535438),(1233,563012079788089376),(1234,139103053766856),(1235,16643727447),(1236,2892119),(1237,3416445),(1239,136351656149024),(1240,11806479191216153165853),(1241,842269349062525062),(1242,113809051148334),(1243,9335137998013403193519),(1244,8486488679886492393677),(1246,3383631),(1247,968388282987126926),(1250,1360149213027319846),(1251,106394622638973023098208288),(1252,62126433886240),(1253,517946946456313882),(1254,4464621029226359275576),(1256,13208413754460270542886),(1258,128650578813027),(1260,13356005721448725102666),(1263,132505715417264),(1264,8892371093803075444872),(1265,4612208498113751253054),(1266,224858516987944),(1269,972895730300797011),(1271,3449203),(1272,9298244509318241452204),(1273,623996742093032377855052742828),(1275,9335110967618539217053),(1276,623996742093032377854448730280),(1277,76473450479738995382894798),(1279,64987400504012844940984455),(1280,1499222),(1282,13577348635934797389904),(1283,76171514199766513923891408),(1284,65289669010057027776749704),(1285,932325396946477190),(1286,113809252556943),(1287,1179681),(1288,765690008891220007),(1290,134702725243050),(1291,544992735422562360),(1292,76171219020335034714685615),(1293,562998336093945885),(1294,102816753819802),(1295,98967926169768),(1296,139104597278781),(1297,508955141706596384),(1298,1558314196654440474),(1299,8633918497494601515146),(1301,1918659564040838266886),(1302,32340684347767820887670790),(1303,13872496542212319518776),(1305,1053944579265749130),(1306,8633913992245169733770),(1307,4464621020978277187616),(1308,76472675203001665087537184),(1309,1139544862318485724),(1310,16643465271),(1311,3394610785512663023642),(1312,2040035),(1313,1859767),(1314,1139531116342493384),(1315,986406529451647123),(1316,68726725247035),(1318,1139539913509298381),(1320,396364600662540310),(1322,1585333594590093344),(1323,8486322025807343861928),(1325,8670987639222433071242),(1326,8597218666330316988586),(1327,68725584363552),(1328,4612208498113751007292),(1329,6126025544605040431963892701560870),(1330,76171182131347190535807180),(1332,990894732291956769),(1333,102816485294234),(1334,1855545174051389472),(1335,1585317101915709472),(1336,114363102478471),(1337,36574175471422334782791712),(1338,1657386792527716399),(1339,55616380669045303061651592),(1340,13208413754460270772294),(1341,1540347076943732806),(1342,136349643120727),(1344,986403780672577675),(1345,73752592536779443454320793),(1346,8707921672962785788108),(1347,9298244509318241714379),(1348,12322934004626561294410),(1350,98416425255046),(1351,9335151511563212128460),(1352,98967926202513),(1354,109413622153383),(1355,596758433233301074223443673120),(1359,1121528812259319953),(1360,34088887451680),(1361,96723215973965194959642656),(1362,8080516178031825715357),(1363,936862535234707471),(1364,8486322025807008301102),(1365,1139544860908806301),(1366,9298240006267967611082),(1368,1085496717980852429),(1369,76473450479738995181469900),(1370,71031291808897980798419078),(1371,33853797224871843798065196),(1372,136353804386393),(1373,76473745650166570851860680),(1374,9335174027361318961352),(1375,4612231004015917924414),(1376,1612416773058781282),(1377,931039717331005828323848421448),(1378,139103053611165),(1379,37480832969660159670714408),(1380,132503232192657),(1382,9150670557827942645841),(1383,114852565094406983399596124),(1384,8707921672962785788105),(1385,132506990485703),(1387,544986138285834302),(1389,4239479217460481894408915371786376),(1390,4482848325663525781442146834940040),(1391,130305953980587),(1392,62871780292669494613074056),(1393,111829881547431942942285874),(1394,986374640459923590),(1395,3121214),(1396,563012083009585200),(1397,198465338834984),(1398,846779546430816403),(1400,1139531114798792861),(1402,1139543212648243401),(1405,118207768879242),(1406,9334894775044209459368),(1408,932341341542989970),(1410,8634058125027579117706),(1413,10847144907794660253719),(1414,121510733349021),(1415,72845455256526777952116878),(1416,1139547609687875765),(1417,986391133134340230),(1418,4243165518152533000218),(1419,1612416766616059942),(1420,1085468127255675049),(1421,65288746528717261354746001),(1422,75263602025646816876478609),(1423,842273747646120104),(1424,132502963167313),(1427,130306826453197),(1428,986403230916870298),(1433,215418191484335433024773701642),(1434,986399382491603098),(1435,13651153627726985224245),(1437,76473708738656327737770163),(1438,64383048328715367900954771),(1439,139104395559032),(1440,1769976781601382472),(1441,9150638968851158327395),(1442,224857711607857),(1443,13208413748962376736809),(1444,132503030800430),(1447,7707625170669437038695704552898632),(1450,1058460275534569670),(1451,76171514199766512648708300),(1452,136354006221005),(1457,9187577554574280925337),(1461,1139531116342124698),(1463,12618090910408166268950),(1465,76473450488742895968469198),(1466,9335137988668561154249),(1468,1085496717511073962),(1469,1751915099662180358),(1470,37783396502006285545832488),(1471,9335174030109359808685),(1472,32038674276311596202786826),(1473,96723363809133159824875552),(1474,1139531114798727325),(1475,14362288217),(1477,1058449279075868826),(1478,11142887295272188502030),(1480,932356186829086859),(1481,8486322025257252274310),(1482,139104932995253),(1483,896312544523829383),(1484,120960977551507),(1485,120411087610010),(1486,103367400792108542871592982),(1487,14026506272),(1488,71032730812578761746538634),(1491,932341891634348177),(1493,76169927396920718954840096),(1494,1085494515534741673),(1495,103366643761299),(1496,1135026965079261216),(1497,1499225),(1498,544755278406032920444406988938),(1501,139104932995150),(1502,1139531116342476954),(1503,76473561187221736735260878),(1504,96768164479022),(1505,11437526291494759424041),(1507,76473450479738993235148974),(1510,1892466),(1512,579425458483194356600140841094),(1513,12987070839973459787793),(1515,1585333595462557769),(1516,65288783381671362860073107),(1517,1085497266461343889),(1518,128104850071694),(1519,986402131404865678),(1520,1058470171944542378),(1521,1666447868322136114),(1522,13651113095330943262802),(1523,164380478373928),(1524,1058466323049865370),(1527,1058466322915647623),(1528,62870636662092568835793031),(1529,8634058125027780444298),(1530,11806479189566281744401),(1531,65287897906425678936473735),(1533,1049465171377447046),(1534,1035947225669755014),(1535,13651113095330943262770),(1537,129207784546474),(1538,113259361722383),(1540,16913219677),(1543,1277985),(1544,72845344589573134576918664),(1545,846779546095444138),(1546,66496823744058005826723980),(1549,986399381686542483),(1550,102816753819818),(1553,9335169526511208620205),(1554,1139539913509036205),(1555,138553096110173),(1556,1116978479696125980),(1558,9298280541963685331113),(1559,1585329197415661585),(1562,34456525915544702910005271),(1563,96722736381154319212675104),(1565,1139540460647653546),(1568,9335151511563211866284),(1569,9335137998015013806255),(1570,1058470170803527855),(1573,792729753027223687),(1575,96217066512527),(1576,788223404620783751),(1577,59822521210098784730594229708680224808),(1578,65288783476248604570755208),(1581,72844680538322124993282214),(1582,132503232192687),(1584,1121499673859096746),(1585,1085496717980590253),(1586,990912328102027403),(1587,1058466873409249419),(1589,8633913992795529773222),(1590,13577348635934797389872),(1592,65289410557456870878118033),(1593,1837535174393954376),(1595,75263159357832243644145800),(1596,614088687900872197106937569428),(1597,1121528814205788361),(1598,130302598029450),(1600,13208386729564038815782),(1601,1058466322848104590),(1605,130305752514731),(1606,108202698242195238399959087),(1607,224306345467980),(1608,562993938047434781),(1609,9298276032309361516649),(1610,1499250),(1611,936862535235526801),(1612,1139543212648267893),(1613,3800425643785434152982),(1615,12618554794363924963398),(1617,15827824379233561034778),(1620,8671005660219421343883),(1621,416),(1624,981870491076845706),(1626,1117024661197946937),(1627,136351656050720),(1629,3758489632),(1632,1139543211641249949),(1633,132505983983792),(1634,2039894),(1635,9150404784419448447030),(1637,517946396431958042),(1639,63140865328790318081152537017725624367),(1640,13872496542763753201720),(1641,102816485367922),(1642,1058470171944542347),(1644,1058466323049701515),(1645,1085463728873414798),(1646,65289410679054060817121415),(1648,108211921663782136115421222),(1650,1058466322848489614),(1651,61479310120983581885907971940762877992),(1656,136905037275306),(1657,139104060121269),(1659,1139543212715114672),(1660,916146356987535491015058538524),(1661,3506223),(1662,13429788193594314154028),(1664,7261399777570449922909246547361830),(1666,33853797224871843798065199),(1667,1085495617529675945),(1668,65288746582760457151651976),(1669,1116992773615460380),(1670,1657386792259289135),(1672,9298001285247925452954),(1673,36573400636099351561044000),(1674,932341891634348167),(1675,792727003308638254),(1676,108202661326189092844003375),(1679,9335137985368885264541),(1680,100615582834826),(1681,8486484144393913065499),(1683,1116992772810154000),(1685,1085481872895901865),(1686,842273747645841542),(1687,70730204160208885702017159),(1688,3099395317540793491503),(1689,224306613780509),(1690,113813212414094),(1692,8080525187430506422427),(1693,8080642292017880490119),(1694,1585333595462623264),(1695,1585333595127021600),(1696,76472675437228434505547921),(1697,76170222544830295817306144),(1698,1139531116678127770),(1699,563001085544341544),(1700,75263159371343042257780872),(1701,626446022704158281875865084041),(1702,66196547657538609962229900),(1704,65288783476248604570755222),(1705,1085481323140030609),(1709,1139531116342100001),(1710,10470162465),(1711,126447528566823),(1712,1693419987324821559),(1714,1139531664017686696),(1715,111829881506892948957519927),(1716,990895282450432033),(1717,7674566190327541407759),(1718,707145415577936006),(1719,108203104088588605979025455),(1720,16644489273),(1721,111834936590322284357967927),(1722,76473450479738995181469876),(1723,64986551913254707258335368),(1724,64987289796530653948436616),(1725,1245217),(1726,6774587279018832520536411041497158),(1727,1135043455740772441),(1729,16644243513),(1731,76473450479738993033724076),(1735,1058470170803527819),(1743,114852565094406983399596061),(1744,963856092365529116),(1746,1135024762164027481),(1747,9298212923639857995875),(1748,6752319075129433923726),(1750,1117010367815032890),(1751,36574323099411523991601192),(1758,1058466873409659027)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2561523 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x104c056c0ad0ce5 0x229446c44138b32 0x37446a827d1162 0x5d417e8353021a) (w 0x5446bd81710582 0x40c1a488528b33 0x16de1bc86090ce6 0x98c31a46478826)) (q (w 0xdf44ce8d5d08d2 0x11a630481750b02 0x303a2c0c15b10d9 0x11a426087df933a) (w 0x11a630485990c8e 0x11a432d86090fbd 0x19ca234c4130b6e 0x83433944c18692))) (q (q (w 0x2d641be83c90c72 0xf543048501096e 0xf260ba84690c7a 0xf560ba83430ced) (w 0x303a1e4c6090792 0x98c3ee44698692 0x1f2a1e4c3c9141e 0x35c41e484690ce6)) (q (w 0x16f43f643c98582 0x11a45628cc088d3 0x303c50784698c12 0x2dfc56243c98792) (w 0x14a437c44b79982 0xd4c1e484b7088e 0x130626084b79982 0x34f4280c7cb10f1)))) (q (q (q (w 0xb941ef87dc8b33 0x12dc1a984c10792 0x168464688788b6f 0x2f6c3f688bd0f96) (w 0x21bc19d463d84c6 0xc04124825105ba 0x1f1431e8aa3107a 0x1c8c381876d0e7a)) (q (w 0x16dc47488e11a3e 0xb0435b8c2310e2 0x12dc09c83c903e6 0xd2430484c10eca) (w 0x9462608bcd06a6 0x16842c789390db9 0x1f6445e855f0c5e 0x1fdc470883d0e86))) (q (q (w 0x21c44aa852b0aee 0x98c12d8a1f07a2 0x9440fc879f047e 0x5c40ba82c106a6) (w 0x14a43b284b70792 0x18241a484c10daa 0x1f44629866e84a3 0xb8438f86f10ff2)) (q (w 0xc8c67b430185ba 0x185c18083df1542 0xf2430481f30d6e 0xd4c38189ef0f8a) (w 0xf7e1218d008693 0x12de0b881dd14ad 0x13063f286ad1565 0x33dc3058075106d))))) (q (q (q (q (w 0x1b4433c8bbb0c12 0xd242bc87e90686 0x1614260869d0c12 0xc8c55040758826) (w 0x182433983d51122 0xd0c03a887c8687 0x1d61a983c90582 0x348c43283291395)) (q (w 0x25541ab83008687 0xc241728117038e 0x185c19487bb025e 0x16141e481f30d6e) (w 0x1c8c37d876d04fa 0xd4c38189ef0f8a 0x104c12880750686 0x4be2bc8866822f))) (q (q (w 0x19cc32d84c119f1 0xc021a4c6090da2 0x2a844aa82e5025e 0x45c1a48323040e) (w 0x1c0c3e289ef0686 0x185c2c2807504fa 0x9441e481f30d6e 0xda203ac41306a6)) (q (w 0x2b208bc6a71226 0x45a03ac0750d12 0x1d43ee40ad85ca 0x201208bc07505a6) (w 0x214c15b841b179a 0x1b4425e854f00ea 0x45c10686d50826 0xb2203ac2510c12)))) (q (q (q (w 0x1ef208bc2cb1616 0x29dc43c84dd01ba 0x33cc31d8d7718aa 0x4be1a3803b02a2) (w 0x11cc23e828d0181 0x4bc2fe86c903d2 0x152443d801b0a52 0xec63b8d7910f2)) (q (w 0x35ec0a88a0f158a 0x25431b40c18a9a 0x2fc0a386e10262 0x31dc5ba82b513c2) (w 0x182436683fd02ee 0x152400480070bfa 0x35e4068854b0d62 0x2b146a9854d0076))) (q (q (w 0x98c4628c78812b 0x15d45ed862f18f6 0x2b140a88d53012a 0x3442a58a0f0d62) (w 0x2a204ac0c11af6 0x34aa05fc26300d2 0x25405f817704ca 0x35ec56286b10076)) (q (w 0x303c2a58151141e 0xb341cd8d5e812b 0x1c8c015875101f2 0x1fec3368ac28183) (w 0x60c39087790f9a 0x2004224847d08ea 0x2b5c3c6887703d2 0xa6c67d8b7511ae)))))) (q (q (q (q (q (w 0x1adc1308ac910e2 0xeb443d801b0c2e 0x21e457a84dd141e 0x14a44ef8d7b09fa) (w 0xec05f8b3f0a92 0x1ac42a6837d1af6 0x5446078a0f0a96 0x313c5fb808e825f)) (q (w 0x29c0a08065141a 0x3041e7408f8152 0x35c406e8cf30c52 0x342415a8c5510e6) (w 0x23c1308ac910e2 0xec05f80b9025e 0x5445078d7b0d62 0x15341be80950036))) (q (q (w 0x2732047cc0f0a96 0x11f41c8409589c6 0x2fc46b680a48183 0xabc05e8296825f) (w 0x28fa05ec31b0296 0x26a42b941318a62 0x60e17283688283 0x81e391876d06cd)) (q (w 0x1e1a106cae70fa9 0x7ec0ed42518bd2 0x4ce09980aa851b 0xade17284e3146d) (w 0x29f2165ca0b141d 0x261a1a1cd210d1a 0x13321a4c0ed0156 0x3cc1a183538f66)))) (q (q (q (w 0x11cc06e801b0692 0xd4a079c69710f2 0x21e41a1c88509c6 0x3ce26c80f28693) (w 0x5221a9c2091159 0x21f2029c05300ba 0xd5e439887f1ade 0x1ad416d80cd1055)) (q (w 0x1c0c3e283570b42 0x2d8c1058a3486af 0x18b468a420b8d6a 0x283c1ab88710416) (w 0x8c014800501ea 0x3d427d801b01f2 0xde423887330336 0x8c69a80890932))) (q (q (w 0x3cc06180f90056 0x82c5ee85c686af 0x5d414b420b800a 0x7be3a38a2703de) (w 0x41c1a68c0f1705 0x41e35a8b6305b6 0x21f447288af1901 0x7bc08385a11a1a)) (q (w 0x1f9c3e2820b10e2 0x1c8c46b87030eda 0x12d41ab84671576 0x6c24c819b06f2) (w 0x111c3998029000a 0x111428a851b0112 0x8c69a80f509f6 0x3cc06180f90056))))) (q (q (q (q (w 0x369447b410785a6 0x138c0a084cc8417 0x6c1a1414191d2 0x41c43c847301ba) (w 0x119c547826a820f 0x9ae2d084470036 0x175c21486bb0611 0x82c6d681d104fa)) (q (w 0x1bec0aa84cd112a 0x240439188df0f36 0x189c43881ef0d9e 0x50413584710b2e) (w 0x1a2422388790036 0x35720a0cbcd078a 0x5440e08467176a 0x66c25784b50282))) (q (q (w 0x1a245e683c50932 0x146c28a81070d1e 0x2242228d3507a2 0x1407a847301ba) (w 0x8c01587330052 0x8e07980c301f2 0x6c06e82d30691 0x30c011849d08e6)) (q (w 0x278c443402389b2 0x14c60740899812 0x35c4104405382a2 0xfcc5ef40c39102) (w 0x3d611a887081e7 0x41e43989a110f9 0x21da0a0cab10715 0x6c06f887d1936)))) (q (q (q (w 0x206425682a68337 0x706530820d1542 0x283a0f7c3d30861 0x25c6ae4235812e) (w 0x9ae1958182812f 0x60c11f832303f1 0x2b2153c2e506da 0x16841918ac51932)) (q (w 0x17f431881f91092 0xd0e0fb8b80815b 0x2ad21abc5411575 0xd9e0ca856b1626) (w 0x18d21c5c33d15d9 0xdfc4f543918d62 0x2fba1d6c58d0c92 0xf2653283f1083a))) (q (q (w 0xa5a1e7c4490ae1 0x146436a43d38d8a 0x104e2468b3c87ab 0x14a4421890f12cd) (w 0x5c60b881de883b 0x1fda0efc25d10e1 0x23bc44e883902c6 0x92c1218ac68853)) (q (w 0x9ac45644318402 0x9ae478889d11de 0x11c603c80770dbd 0x16a42c683b10d49) (w 0x127600d870288eb 0x2182257c9fb0575 0xec420444bd8036 0xec600d856508ee))))))) (q (q (q (q (q (q (w 0x18da204c4af1ae9 0x1f442d8425f84be 0x1306035873e895f 0x133600d8cb50d01) (w 0x6c49d82c709a1 0x14562bc88e4858f 0x89a114c01b0451 0x6c1b642278036)) (q (w 0xdae00d836a86db 0xda2166c01b0599 0x6c46443698036 0xb2600d82c88a57) (w 0x232a167c01b059d 0x6c46745418036 0x153600d895e8a97 0x23422a7c01b1361))) (q (q (w 0x6c46a45658036 0x163e00d88d68aeb 0x1eda2dbc01b11b1 0x6c39145c78036) (w 0x182e00d86dc8c13 0x208a313c01b152d 0x6c25546298036 0x103e00d840e8957)) (q (w 0x24ea317c01b1335 0x6c37c463b8036 0x191e00d8a628c7b 0x1f0a340c01b0e15) (w 0x6c37f468f8036 0x1b7600d873a8da3 0x3f22a9c01b0aa5 0x6c4e640fd8036)))) (q (q (q (w 0x1bfe00d8a168df3 0x288a381c01b1435 0x6c51b470b8036 0x1c8e00d89468e43) (w 0x222a39dc01b1471 0x6c58a47438036 0x1ece00d8ad68f3f 0x25923dbc01b1039)) (q (w 0x6c64d47bd8036 0xe9e00d83a68f87 0x32423e6c01b186d 0x6c3be47d58036) (w 0x1f6600d8a508efb 0x350a3eec01b1a25 0x6c5d547df8036 0x1cc600d87308fcb))) (q (q (w 0x2a823f6c01b108d 0x6c34847f38036 0x183e00d860e8d23 0x93208ec01b0239) (w 0x6c104424d8036 0x6b600d81ac8413 0x8423fdc01b157d 0x6c3e042118036)) (q (w 0x57e00d815e8f83 0x18a067c01b019d 0x6c1a840638036 0xf3600d83cc86a3) (w 0x12ea115c01b0455 0x6c21c44bb8036 0x1ffe00d87fe8873 0x218a1f5c01b07d5))))) (q (q (q (q (w 0x6c0e148198036 0xe6600d83988387 0x1e12061c01b0185 0x6c15b47858036) (w 0x60e00d8182856f 0x94204ac01b0129 0x6c04442518036 0xd2600d83488113)) (q (w 0x1f1a3d2c01b0f49 0x6c10647c78036 0x1e1e00d8786841b 0x81a372c01b0dc9) (w 0x6c08b42078036 0x1f4e00d87d2822f 0x7021a9c01b06a5 0x6c15341c18036))) (q (q (w 0x2b600d80ac854f 0x9aa20ec01b0839 0xcdc405401b8036 0x13140dc875e84d7) (w 0x6e664a83f30012 0x21c4415824912c5 0x1a5c0dc8a00898b 0x2f7c66a8bd08373)) (q (w 0x141d081a712de 0xe8604381b907e6 0x2e442ce808b17bd 0x1404383a10dc2) (w 0x1f74442408787e6 0x24cc31e408b9ae2 0x1400482ca8743 0x16ec66a459d81e6)))) (q (q (q (w 0x14a45cf843c8fbb 0x135c2ce83f30a46 0xb4226bc3f30a4e 0xb4c06d80df14fa) (w 0x16741cb8bfd0782 0x6e400280f910f2 0x12c426b80090ebe 0x148c2a489a50a4e)) (q (w 0x60412640db87e6 0x21cc440882b10fa 0x5a406d874f179a 0x1c404388710a92) (w 0x6e42ce80f300fe 0x14a426b80090ebe 0xfcc29385230962 0x281c56983aa81b7))) (q (q (w 0x2d3c442874f0bce 0x138c223893308ae 0x152c31e880f09c2 0x36c41588870b1e) (w 0x1674079807f000a 0x135c004875f10f2 0x149c29184b10a52 0x149c3af87dd07e6)) (q (w 0x1fe1f9800909ae 0x16c1f988bb1951 0x221a02dc07f00aa 0x291406dc8590faa) (w 0x1b84223855f0916 0x2ec6ae88ff0882 0x15409383f3000a 0x3c24440bb80fe)))))) (q (q (q (q (q (w 0x1ba4446874b071a 0x7f43cd824710f2 0x1b743e5829f04f6 0x248c1ec878f06b2) (w 0x22040e881810f5a 0x21cc43f887d10ea 0x10402d80bb0a0e 0x45404388710372)) (q (w 0x1065e6807f025a 0x221c2bb8be31489 0x21fc19789ef19aa 0x21d43d6827d093a) (w 0x21c4439804110b2 0x4b40938115010e 0x1fc02a83f311fe 0x36f400540418372))) (q (q (w 0x24a464740558082 0x16e07084c9123e 0x32ec19b82ed0dd1 0x163c3b1840f131e) (w 0x21e040882080ff 0xc2a05dc3db03a9 0x1cfa079c3090096 0x15207cca9101aa)) (q (w 0xbec6a441b997de 0x35ec0a8812e83ab 0x4be5078c4f181e 0x1e6c6b8856504d9) (w 0x138c3fd878f0f1a 0x283c358812e848f 0xb5c1b08308825f 0x127430489850df6)))) (q (q (q (w 0x8ac3c3424d84fa 0x9b62b3879e8457 0x33e19c80cf131d 0xb461c489350f1d) (w 0x181a17dc565110d 0x1cea185c347158a 0x101431e432f8a52 0x1e3c3c68449085e)) (q (w 0xf0629787b6872f 0xad21edc259141d 0x4ba1f9c0ef0066 0x26840b6412f84c2) (w 0x5dc1ce8a08880b 0x1226035806906fa 0x1a2c0dd869905f9 0xcc1f981110152))) (q (q (w 0x35ec50780ef02a2 0x42c06b84888963 0x283c01983f30222 0x5442588d7b01de) (w 0x1a640834489981e 0x20411f88710d2a 0x1ac05080a900e2 0x24546078a0f0066)) (q (w 0x41e6bd848902a2 0x122650780331af5 0x6ec625811d10e1 0x111c34c868b05fa) (w 0x1ac434a811107e6 0x544077810b01ae 0x283c6078d7b0912 0xd9425d40ef820e))))) (q (q (q (q (w 0x111c0b685a30df2 0x220427f888509ba 0xbf650784f90d62 0x3be6bd80ef020e) (w 0x21fc0a6832307d5 0x5440328c67024e 0x147a083ca0f181e 0x2a0a6c4930246)) (q (w 0x303c077814d18ca 0x1c411f8404829b 0x4bc05080a910e2 0x2c03281510d62) (w 0x35ec01d8c0f01de 0x1a14030412f941e 0x194125840500e2 0x3e2030ca0f181e))) (q (q (w 0x71c02883090646 0x220403088710a3a 0x9f430486fb025e 0x2c032887502a2) (w 0x35ec01d8c0f01de 0x2c342a184a5141e 0x2c093814d0f96 0x31c2030cc0f01de)) (q (w 0x3ac0688b0d122a 0x35ec0a6854700c2 0x221a030ca0f181e 0x303c24981231ab6) (w 0x221c2a4852281f3 0x18407c800b024e 0x442030cc0f01de 0xec04f81bb09b2)))) (q (q (q (w 0x350448a837d02ee 0xfb421080d501ae 0x194029812700b2 0x3e4443800b0a92) (w 0x303c6bd80ef02a2 0x2202029c061141e 0x111c358823f15d2 0xdf401d80a1013e)) (q (w 0x1641f68d4d10fe 0x35ec0a8806507ee 0x35e204fca0f181e 0x3e62a38b0d0076) (w 0x3e40a582ad0699 0x2c06884930196 0x35ec0778151013e 0x262435b8a0f181e))) (q (q (w 0x3bc607806100a6 0x1864a4844080a7 0x43408580390565 0x3e637589ca813f) (w 0x126a085c76d0c11 0xdec20d841f182a 0x20ec0638d4a8247 0x3bc34a83a8824f)) (q (w 0x31c24d412f8776 0xbf46bd41238246 0x21c403e8820829b 0x22144b581790302) (w 0x1d4434a868b10fa 0x21cc3e5827d0c12 0x1e9203eca0f0d32 0x126c17284db01ba)))))))) (q (q (q (q (q (q (q (w 0x1f2c345846d110a 0x1f434c887300a6 0x4bc0a680ef0016 0x48c1be407d90ea) (w 0x136c01d87cb091a 0x53403e80eb1076 0x35ec0298151025e 0x27a03eca0f181e)) (q (w 0x2b1436c8a830046 0x53c2f3865b110e 0x159c277861f19a2 0x163c37f87e71002) (w 0x22140278d710b46 0x35ec06b8a0f02a2 0x1a2c43e8881181e 0x252448a869501de))) (q (q (w 0x21d4230846708ca 0x1f42238d7b141e 0x1f613b88708047 0x336a04fc08510e1) (w 0x48e04288051916 0xaac06581151995 0x43434c848d10e6 0x25fc06a837d0f96)) (q (w 0x2bec5198a1f0016 0x8f412e81c70062 0x303c07781510476 0x8c507808510ea) (w 0x48c44089d102f2 0x214220844306fe 0x8c507849d0f8a 0x1f2a018c87d110a)))) (q (q (q (w 0x1a6443981810db6 0x3ac068810d05b6 0x3bc0a882cb0247 0x21f43048751181e) (w 0x544091412f90e2 0x2ac439412390e2 0x29443f823f10de 0x48c005806507ea)) (q (w 0x1d440188871025e 0x3bc0a886090e7a 0x21d46078023141e 0x2a018c87d110a) (w 0xddc01d8ae11af2 0x3bc0a88c0f0062 0x2aa018c023141e 0x300a091c88501de))) (q (q (w 0xd642c981c70aee 0x242c5aa807106fe 0x4be0c0849d0f8a 0x21fc4378d6b0dc9) (w 0x48c4398181025e 0x54443886090e7a 0xdf4035887d10ea 0x8c50784fd09f2)) (q (w 0x221a091c031181e 0x5dc1a387cb0526 0xe413083db026e 0x29440a887f07a2) (w 0x2144bf890d0142 0x14c0a880670246 0x1ac442887d09ba 0x283c27e84f906fa))))) (q (q (q (q (w 0x35ec0188c0f0046 0x19e62788708063 0x2f62091c65d0b8d 0x2a141f7800b15f6) (w 0xb6c09185e70bba 0x3bc0a885a319a2 0x200460785851af6 0xc443e80530b1e)) (q (w 0x2012091c8850cba 0xcac361412f95a2 0x4bc44041378cba 0x179c2c280230246) (w 0x163c4078887026e 0x21d402988850062 0x191418385528247 0x55443f85790ede))) (q (q (w 0x221432e8cab048a 0x98413181ec825f 0x9e42d088810c72 0x8c09184dd0d4a) (w 0x179c32e8a0f0b0a 0x22144078137025e 0x21f42c78801110e 0x14c43d803110ee)) (q (w 0x36bc322412390ea 0x1a64439827d168e 0x17ac2f68a790706 0x4be24e87c50af2) (w 0x2bec1d4812709b5 0x2a141f783770016 0x303c07781510bba 0x4bc2e94127941e)))) (q (q (q (w 0x2462097c57907ae 0x4bc43f81270bce 0x221443d85850b46 0x9140aa858f0fce) (w 0x48c43b887d1956 0x14c0188d7b10ea 0x1e0c08141279102 0x15e41eb85d30bce)) (q (w 0x23c3258ab310fe 0x32ac0aa887b0b0a 0x292097c87710fa 0x10941a383ff1522) (w 0x7442f3887111fa 0x15e41eb876f0ba6 0x21ec43a815110fe 0x303c507806b10ee))) (q (q (w 0x4dc3018102826f 0x13e427e8915158a 0x554091812f024e 0x14c607887d1956) (w 0x8e6bd80310046 0x2a4403889a110e1 0x41405480a1047e 0x1f2a018c06501aa)) (q (w 0x8e34a868b0046 0x21c2029c88f10e1 0x98443841059522 0x2a40dd81108247) (w 0xcf40a341278072 0x78418e412f81aa 0xd04145800b024a 0x8c077815100d2)))))) (q (q (q (q (q (w 0x1a65078c0f1af6 0x304209bc31d0045 0x179c1e0414d84ca 0x21fc07b85e110f6) (w 0x22140a6888107d6 0x54427e84ff122a 0x5dc01c81250f96 0xc8c5078d7b00d2)) (q (w 0x303c0118345110e 0x179c10c86c281ef 0x19741f5887f0bc2 0x53444087cb0e6e) (w 0x1a40bb8d7b0072 0x5360a88c0f141e 0x221a078c0f11635 0x404442414d829a))) (q (q (w 0x54453481d50a52 0x53e5078d7b0072 0xe6c093803110f9 0x35c1be88730776) (w 0x53444380f1029e 0x4dc191834501ee 0x283c3e5806902ee 0x35ec6078125025e)) (q (w 0x21ea018c1510046 0x1f2c08381010a5e 0xc401e87371102 0x53c06b814306fa) (w 0xd1444380f7029a 0x1f2c50781370646 0x49409781770012 0x5440118d7b181e)))) (q (q (q (w 0x6040b6400980d2 0xf0c07888730dba 0xc65078d7b02a2 0x35a41a28ae9110d) (w 0x35c018837d0836 0x6ec2238adb1102 0x21fc050823f04ca 0x7ac02b805110e2)) (q (w 0xe400481c703ca 0x544092812f02ee 0x283c6078d7b0046 0x6ec56e400980d2) (w 0x5240bb80391aee 0x48407580d1025e 0x3bc0a880090016 0x283c6078d7b0046))) (q (q (w 0xa24209400980d2 0x31c401c837d02ee 0x35e409080eb01a2 0x194035800b122a) (w 0x303c50780690012 0x8c07781511af6 0x17428d83fc8013 0x15a40fe86c68047)) (q (w 0x1de430f862102de 0xc633385f316fa 0x11643d986b90c3d 0xb9c16f86a50062) (w 0x1bfc4d587e71002 0xc62718cab0b1e 0x183c0e482c30611 0xd8411284710dd2))))) (q (q (q (q (w 0x1cf41b282e105ba 0x10cc59086fe807b 0x44009863a80a3 0x12c02683a68023) (w 0x15e0ee88708097 0xb3a032c56310e1 0x1a60c08d19085a 0x189a035c32f0a95)) (q (w 0xcac31740a1888e 0x3ae3a1887081af 0x21d2077c1e710e1 0x1f3443840f18f9a) (w 0x21dc314887a81ef 0x1272083c87910fa 0x31144384125933e 0x4be1af81a8824f))) (q (q (w 0xe2a09bc2f91aa1 0x8fc02841438242 0x35c439088808293 0x96c25b414d910a) (w 0x5b622c8432829f 0x6a613e83630611 0x6ee4428d710129 0x1f5a03fc71900fd)) (q (w 0x163c3b18945025e 0x3c20eaccab0eae 0xcac0e040f1923a 0x5c612c81708383) (w 0x6b2018c5a30061 0xd1c33841dd9812 0x9841c841e18aa2 0x7ae42e80da83cf)))) (q (q (q (w 0xdac1b482551a4d 0x45e393811683db 0x2141308b0f087d 0x117429541fd88ce) (w 0x14e42b8421984aa 0x12cc5de423b8892 0x7e4424837d03b2 0x260469f41d98d36)) (q (w 0x6227876b0002 0x6e211ec23b191d 0x2d1212ac66b134a 0x15ba12ccd330662) (w 0x8ec52a877b09d6 0x9760e6830884b7 0xf3a131c4530f11 0x5bc37887791a66))) (q (q (w 0xca43ad42778662 0x13ac4a642798a62 0x113c385855914aa 0xa4e08a8c828517) (w 0x7360e685f10ba9 0xe9a099c13310e1 0x19bc18385d519fa 0xc9c37887e30ffa)) (q (w 0xaae24e89ef064a 0x31b431282030605 0x168c17582ed06be 0x100c2f5861e855b) (w 0xb2e29481008567 0xdf217cc55f0885 0x12a217ec949137e 0x2b32181c6f10ffa))))))) (q (q (q (q (q (q (w 0xcbe0558d3f05fe 0x6e20f3c1e710e1 0x34f469f8529088e 0x20604088708373) (w 0x2f6a1a3c5c51475 0x102c4a6426184c2 0x139c0e1434d86e2 0xdb20e1c00910f2)) (q (w 0x36a21b8c2e104a6 0x8140fc437787c2 0x8165e389551b0e 0x238a1c1c1d511d5) (w 0x13b4178438b92ae 0x2c9c36742f18e36 0x192432d8473151e 0x1524607439b8c8a))) (q (q (w 0x11145cb8b928753 0x11541a6863c8777 0x5b6277816c869b 0xf06004803110f1) (w 0xf0e23380850725 0xd362c787e70699 0x21424a858514b5 0xfc45f48c83141a)) (q (w 0x14a431e40858082 0x22045e98886879f 0x24121ebc87b1056 0x19ac12a85fd15a6) (w 0x15641c48d7c84ab 0xf6e27084df089e 0x18f21f0c85d0979 0x2ffa1f6c85d1812)))) (q (q (q (w 0xfbe45a88bd0f02 0xe9a1f9c85d0865 0x27bc324847306de 0x57c42f436f893a) (w 0x57e42088291852 0x57c6bf853d138d 0x3741d6415f8fca 0x1d444ea827d05ae)) (q (w 0x12744f787c50c12 0x21f44ea8d72875b 0xfd624e89ef10ea 0x14921fbc5e70bc5) (w 0x2764324811507a2 0x27bc4ea827d1396 0x21fc6558155093a 0x6560ca887087ff))) (q (q (w 0x21c20ccc19910e1 0x794438418f831e 0x8be117887083cb 0x21c2116c22d10e1) (w 0x165c43844058dea 0x104e5d388708817 0x21c220dc65310e1 0x304c438441f9846)) (q (w 0x109662e88708843 0x21c2216cc5110e1 0x318c438443f9742 0x117666d887088b3) (w 0x21c2230cbdd10e1 0x86c0de446593ee 0x5760ae8870837b 0xbba236c21b0d25))))) (q (q (q (q (w 0x2c6443842ef8436 0x81610d82048913 0x21c2246c56b10e1 0x6d443842838506) (w 0x2d605a8870836b 0x21c2243c48710e1 0x2e2c438449b94ba 0x12a610d880c894b)) (q (w 0x21c2258cc2510e1 0x9c43844b39886 0x12de50c8870804f 0x21c225dc9b710e1) (w 0x34e443844d7975a 0x138662d887089bf 0x21c2273cd3b10e1 0x2c0443844ed8cb2))) (q (q (w 0x426084887089f3 0x21c227fcc4b10e1 0x644438413d827a 0x14763b388708323) (w 0x21c20d3c1a710e1 0x6cc438426984d2 0x147e68a88708367 0x21c21a5c34b10e1)) (q (w 0xe4c43843e387c6 0x14962ff88708727 0x21c2284c50910e1 0x26cc4384197832e) (w 0x53e0a788708a57 0x21c229cc65510e1 0x8d4438453d98d6 0x25e04b8870846b)))) (q (q (q (w 0x21c21b3c36710e1 0x86c262425f84be 0x3c607888708437 0x21c2043c08710e1) (w 0xddc43843c38786 0x131664b887086ef 0x21c21ddc3bb10e1 0x7f4438417182e2)) (q (w 0x986130887083fb 0x221a2a3c00910f1 0x359c2b643c18782 0x1e9c3c745638aee) (w 0x93c154816e8ad7 0x1a9c0c1834d0ef2 0x13ac277836d06e2 0x1be43b188010a8e))) (q (q (w 0x168c43a8943012a 0xb046b886b71102 0xd362e6888510fa 0x5f4193811902dd) (w 0xc24187829b030a 0x4d449784250db6 0xa9c42c8763015a 0x98443d8a0f04f2)) (q (w 0x2b613e85fd04aa 0xa9c0ec8123141d 0x250c6658763022a 0xf440e380ad0812) (w 0x161423689750bbe 0x35c443e888510ea 0x2b61a685fd0582 0x283c0f08ac90721)))))) (q (q (q (q (q (w 0x23c1a385fd181e 0x2b42c78763054e 0x1fca056c885069a 0x21d4443832b0782) (w 0x1fcc2b385648233 0x21d4443832b0202 0x22141608d71015a 0x1f2c0dc88788203)) (q (w 0x22143eb876b1302 0x2b9209ac8751ae2 0x283c233808517de 0x2160208135181e) (w 0x22e195808b0a01 0x199c2d4840d0fc1 0x1fec37f8a490402 0x138c19582070aa6))) (q (q (w 0x21ec604808b0a8e 0x21f444285cd010a 0x220443a88871ae2 0x15a41aa8632810b) (w 0x16dc2518247088e 0x358427184cb0b42 0x20043cd8547047e 0x163c3c787f3040e)) (q (w 0x2204080808510ee 0x2b4443832b0232 0x21d4442887d1ae2 0x1e5453d40858582) (w 0x1ccc3d78a4506fe 0x138c1f881b919ca 0x93c19283028117 0x1fdc3f9880104a6)))) (q (q (q (w 0x34fa056c2e50b1e 0x1eca050c4e30142 0x28ec4b98529088e 0x16dc37f865b0b42) (w 0x1cd4221410189c6 0x4d619587f28233 0x81a0f0c6910079 0x17da100c3370482)) (q (w 0x8fc2e781790826 0x95630487511976 0x27c2c58995193d 0x15cc3c88621088e) (w 0x1f8c647866f0bf2 0xc9c38f86f10ff2 0x22040978a6d131e 0xb7443a827d10fa))) (q (q (w 0x1a2c43c825505c2 0x1d5c35b869d0b9a 0x1f9c3d78cab048a 0x2143c7879b0b1e) (w 0x9164da800a825f 0x4be042812f05a5 0x2e7212ac68b0109 0x1c2c2ac83db00b6)) (q (w 0x21f4440887710ba 0x1ebc2e6825510f2 0x1e3c3cd878d0b1e 0x4be04282d3025e) (w 0x5da12ac1150a45 0x2842130c137163a 0x37412682cf038e 0x27c48584fb04c2))))) (q (q (q (q (w 0x9f4304875102a2 0x6a431142618962 0x17942ee81c70bce 0x21dc42e8a8907a2) (w 0x283c2a3858504c2 0x1d5c60788751af6 0x1e342c787e71956 0x4bc43e88810f1e)) (q (w 0x4be04282d3010a 0xb3c34880e30d1d 0x21d40d4c3070302 0x1cf412589c9138a) (w 0x22040c086090ea2 0x6042e782e105ba 0xb4c345887910fa 0x21409786090ea2))) (q (q (w 0x254c023834284c3 0x331213cc8a91342 0x38c36f405b80b6 0x6042e743038d22) (w 0x2c4397430790fa 0x11c00781f703b6 0x254c36d82c9059a 0x339a0edc1811342)) (q (w 0xc9c36d832502f6 0x20640ed88a904fa 0x1284089430f8496 0x6f401d819318fa) (w 0x1ad433c8a0f06fa 0x169431084470b42 0x71c2ef85e70c0a 0x5444d0895300e2)))) (q (q (q (w 0x44e52684fb0496 0x64e18481c919cd 0x35ec08988a904fa 0xb6c1b082e105ba) (w 0x1d8c35b85cd061e 0x1d4439e858f0fce 0x12744f786090df6 0x161413080090eba)) (q (w 0x2204042869d025e 0x2062089c08505a6 0x2a220dec24b03b6 0x76e4518a7507ee) (w 0x1a440e48b33059d 0xb8416e81db04fa 0x254c02381c7037a 0x16142e681811342))) (q (q (w 0xb740c941db8496 0x9f4187836105c2 0x1a742e681db1152 0x64e2a386b7010a) (w 0x22bc45c81e10db5 0x1d8c1608193115a 0x1d4439e858f0fce 0x1e3c3c686090df6)) (q (w 0x151c097849d13de 0x212089c11304c2 0x44c169412f85a6 0xb7413c4113810a) (w 0xd4c12589c906e2 0x1cf42c78763115a 0x75444341938c12 0x44c0edc5cd03ab))))))))) (q (q (q (q (q (q (q (q (w 0x2ab402a41e190ea 0x221a02ac3f10792 0x64c08988811346 0xfda0c9c5cd03c2) (w 0x255c2a68a49038e 0x151c43d847d1812 0x35a20f0c27d110e 0x179c10b8a490a52)) (q (w 0x71c08a85df04ce 0x221c19589571396 0x1614089887504fa 0x76a089c12f0326) (w 0x64e04281130d5a 0x154c1da8663199d 0x47c6048bb114be 0x1ba405781390e1a))) (q (q (w 0x272c07c80f3059e 0x604120824305ba 0x21f44a287d70656 0x9f40c982ef110e) (w 0x203c3b182c110ea 0x182437d87510b1e 0x21408985850d5a 0xb840d440f9825e)) (q (w 0x263c65d89530546 0x4be30487510e7a 0x177c1e885e70df9 0x37c3cb41938bca) (w 0x6a643c84dd09f6 0x283c0edc1230785 0x7860f08874842f 0x161435682ef0b0a)))) (q (q (q (w 0x44c04280f9042e 0x3e604282d30582 0x287c191867b0ce1 0x71c42483091692) (w 0x1eac2fe8955157a 0x173430486fb03aa 0x21443a827d0b0a 0x15a447c42178226)) (q (w 0x17942f383d11492 0x1e344ab81c70bbe 0x48c179878f110e 0x283c43b838904fa) (w 0x85c2a3887d10ea 0x161407c8113010a 0x17340ea8874842f 0x44c2c282170812))) (q (q (w 0x85c20481e101f2 0x7562c280f90226 0x47a0f0c0750171 0x3cc07080e30e22) (w 0x182437d85750f92 0x2140ea82d2842f 0x183c18182ce83ab 0x21dc0c087d70d0e)) (q (w 0x163c3b1887d110e 0x21e430487510e7a 0x3e443a827d0d16 0x44c2c28205010a) (w 0x604348411383aa 0xc1c43e8877007a 0x151c30486fb0ea2 0x44c07c81d510ea))))) (q (q (q (q (w 0x53201ec08505a6 0x21e4042c88509c6 0x44e34a82c101f3 0x68c08b41d5807a) (w 0x32ec36d8327064a 0x9f430487510fe6 0x1c6c19380f2822f 0x173c0c487290dc6)) (q (w 0x38c07085af0cc2 0x1bfc2db87570ea2 0x9f465586090aea 0x151c2c4818989c6) (w 0xb0444288c703aa 0x68e01e88751102 0x21e4050c9830141 0x221c2fe8695054e))) (q (q (w 0x2214463845f01ae 0x28415340d78582 0x138c08082fa8143 0x231c06b85470203) (w 0xf443a82c1110a 0x11466540d78346 0x8940b782230dda 0xc9c19286db1786)) (q (w 0x81c3a880e301c2 0x9f430485750a8e 0x220443a82090496 0x5be1608885118e) (w 0x1d4437d830d12d9 0x35a0d1c32b0eda 0x2474443416f82de 0x250c3b18885054e)))) (q (q (q (w 0xb3a0eac16f10ea 0x15ea112c0e302fe 0x47c09c85811786 0x89437386ed0e1e) (w 0x1f2418480f30392 0x120432d86710646 0x27bc32485630c8a 0x182424e87510df6)) (q (w 0x9f42a385890b9a 0x21d406b82050aee 0x5be01e816f03aa 0x72630481a3110d) (w 0x35c160816f1ae2 0x35e01e8bcd10ea 0x35a0b7c24b0c41 0xeb201ec03d0d12))) (q (q (w 0x220443c84dd0b46 0x21d46b88085029a 0xf4160888510fa 0x35e1bc8356810b) (w 0x131c4c8861d0b19 0x152431e854b10b2 0x22043e2839b0a52 0x12744f789d50c92)) (q (w 0x6b429483fe829b 0x22040a688870656 0xf443a827d10fa 0x536042868b10f2) (w 0x33120eac3d10881 0x9f40a6808504de 0xf424e89ef10ea 0xb141b28216810b)))))) (q (q (q (q (q (w 0x197433288810656 0x27bc2bc86451ace 0x5362a3827d093a 0x53444383a90735) (w 0x9f409c8d6710f6 0x21f443a8c0f0af2 0x27bc042854710fe 0x236a042c03d093a)) (q (w 0x239447488b70516 0x5362c787e70f5e 0x2212130c51511b9 0x163c3b182678306) (w 0x1c7c13f87a284f3 0xd7c36d428b945a 0x9f41e3818110de 0xa8e13e81d10716))) (q (q (w 0x45a162c7391575 0x1a2408bc589147a 0x2202177c08510ea 0xb044428d710312) (w 0x21d42a380850b12 0x626042868905de 0x214061c6890185 0x1262042c1890582)) (q (w 0x2dac0a584b501a2 0x5ec51540d18a92 0x2714192832701c2 0x1eb41e38045049a) (w 0x1cf443f8b8d03a2 0x18243a8827d044a 0x22041258547007a 0x116042818910ea)))) (q (q (q (w 0x7cc620408585a6 0x52e19186b70676 0x2b20c4c4550421 0x21d443e88850b46) (w 0x84644080450d6e 0x21f2112c4ad1015 0xb040ddc5470376 0x2202108c8810422)) (q (w 0x2f3410841bb8376 0x2f32042c085008a 0x324c0564211808a 0x11451e88850fae) (w 0xb042c787630036 0x6e089808510ea 0x2f3400d82c10375 0xe1c2c8401b808a))) (q (q (w 0x17d430c88db030a 0x70429a872d077e 0x1bec0d6824f0562 0x251424e87c50c12) (w 0x1f5c17082dd0656 0x221a056c58f0ec6 0xb0c6704113810a 0x3cc30c87bf11b6)) (q (w 0x2b41588b450382 0x12743e286090df6 0x1f5c16e832b128a 0x44c440858f0ec6) (w 0x1a7401e8875008a 0x238a056c2110036 0x92c4d188eb10de 0x21d4304873d1102))))) (q (q (q (q (w 0x84401e80ad010a 0xac41398216815b 0x15a42978ae906ca 0xcac0ad85e9041a) (w 0x21fc44388810a8e 0x21d4042801b0d3a 0x6e056803d008a 0x221a022c17f0599)) (q (w 0x2b651e8085826a 0x39a022c0e30089 0x1ba4028870509c6 0x9e43fb8327047e) (w 0x18243a8896b002a 0x5600d827d0aea 0x48c2d08793177d 0x283c0478d6104de))) (q (q (w 0x11cc05980150a8e 0x19842bc817d0c92 0x21fc261887d0cb6 0x20041608d710aea) (w 0x25ac24e89ef0b1e 0xf400d86090ea2 0x39e43a827d110a 0x45c50781230a79)) (q (w 0x18243a8896b02f2 0x9f4442803d0036 0x25dc27981488227 0x1d408980e702c2) (w 0xb046b888750036 0x56403540e7910a 0x45e6b888850227 0x1d4a09ac0e70582)))) (q (q (q (w 0x1ac4357887b0efa 0x1bfc2d08637088e 0x138c09181db10ee 0x35c44428a0f011e) (w 0xb0409a887f0a8e 0x39e073801b007a 0x2bc02884f30029 0x1d4444287ad05ae)) (q (w 0x21d43f983250c12 0x35c465d8243047e 0xf400d887f0582 0x1c4053401581ce) (w 0x243c01d835902ca 0x1ac68f86b110fa 0x8fc00a8765179a 0x32ec41588590646))) (q (q (w 0x35c43fa87bb0fe6 0x21d40e888850582 0x39c43f858f0ec6 0xf1a00ac03d0036) (w 0xee43f827d1442 0x21dc1e8825508dd 0xc8c3c985d707b2 0x1b3c3698ac90bce)) (q (w 0x168432d803b0eaa 0x23c2718d610b6e 0x542a38c0f141e 0x74444282c11ae2) (w 0x2004655815510ea 0x6c073887f0b1e 0x138c0354015807a 0x14657585b48077))))))) (q (q (q (q (q (q (w 0x29e0e5824112a5 0x2cfa057c25d0601 0x78400d40e780ea 0xaac0574015802a) (w 0x1f1430486fb0af2 0x27bc13e8cab02aa 0x3ca057c2e1093a 0x1a4409786df06be)) (q (w 0x183c345887901c6 0x1d4439e8181059e 0x3ce13e86090df6 0x4be01e801507e9) (w 0x179c35f87750c69 0x30b455481c70f0e 0x1d8c1b48cbb047e 0x238a09ac58f0f5e))) (q (q (w 0x30b455440af815e 0x25144ab823f038e 0xb041c18085015e 0x21d413e869d0c2e) (w 0x4bc01e80150036 0x32ec19983de810b 0x1f142c7876306d2 0xb8468040af893a)) (q (w 0x60405380af05ba 0x22ac3f488a91166 0x182439e801b0c2e 0xf400a849d0f8a) (w 0x236c07981a2815f 0x21405782a311d6 0x1cf43a8812f0d3a 0x21601e80150c12)))) (q (q (q (w 0x272c30a8713023d 0xe2419582170c76 0x192443b84810176 0x4e40fe81cd0c8a) (w 0x303c507857915c6 0x6c160888710fa 0x21443f854702a2 0x32ac0aa849d13de)) (q (w 0x21d413e803d002a 0x1cf43a888750546 0xf443f80150c12 0xccc1218c34810b) (w 0xda465d82c9059a 0x18243a8858f0ec6 0xdfc58b8a86815f 0x2ee2af82f90882))) (q (q (w 0xb4c056c0150159 0xb4a079c875010a 0x26e45ab4085810a 0x15a4524411f8abe) (w 0x199c12b82470be2 0x21dc0d585b70cd2 0x2446b084e312da 0x21f44428d7103fa)) (q (w 0xb046078a0f110e 0x163c40087630c2e 0x6c43f854702a2 0x21d4079803d002a) (w 0xb340078b7a81e7 0xd641ec827b0e32 0x1f044ab832d0302 0x221c43e8d710656))))) (q (q (q (q (w 0x182437d87510582 0x5443a80f303a2 0x3e042803d10fe 0x27c2042c0ad10e9) (w 0x1aa4334825703e6 0x358427185a10356 0x163c400861702c6 0x221c253823f0a8e)) (q (w 0x1d8c1608d71110a 0xf400a801b0b1e 0x6ac36e40ad810a 0x3ce173817b0dfe) (w 0x2adc3bb83b3124d 0x12ba097c24112e2 0xdcc3e7414993ca 0x9cc1208d050de2))) (q (q (w 0x19b20acc3c7040e 0x1f443fe85b106e6 0x56419383250de2 0x82c6b086a901e6) (w 0x744172858f1002 0x12c02283be82b3 0xf6437887bf0afa 0xcac19682410486)) (q (w 0x7440e481590f82 0x162430b82e510ea 0x182437d8751001e 0x151c00480150036) (w 0x21401e887f015a 0x1a240074015910a 0xab44c7400f802a 0x21e43f3823f012a)))) (q (q (q (w 0x13c34c8943034a 0x220443e888510ea 0x173435b800f10e6 0x21d40ee8886802b) (w 0x161400a80551102 0x21cc0998884802b 0x5600a801b801e 0x540078c9510e5)) (q (w 0x3c34b8872802b 0x21ca00ac015007b 0x1a3400a4045801e 0x26941624015808a) (w 0x1561bd80d68097 0x3c4398035009d 0x3c439868d002a 0x2fcc1d54015807a))) (q (q (w 0x1bac0214085960a 0xc8c29487b110b2 0xaec197830b10f6 0x109c2fe808b1182) (w 0x10944da82ff0b9a 0x2ac043882b034a 0x21ea021c885032e 0x221c52f87250526)) (q (w 0x138c11f81c70086 0x21e40d289b51006 0x5434c80ab032e 0x1a3443a8885008a) (w 0x114346801b008a 0x2aa00ac0450d2e 0x10e442801b806a 0x3c00a808b90e6)))))) (q (q (q (q (q (w 0x1a3400788730d2e 0xab200ac00f10e6 0x2724104858f0fce 0x221443a887d1346) (w 0x10c2e680151102 0x127c0c54095808a 0x5943bd802f0222 0x5b401980ed13fe)) (q (w 0x17ac038804f1266 0x216437881790846 0x1b743f3873d02de 0xc9c16d8d8305da) (w 0x168c3918991064a 0x8240e8858f0c12 0x21fc43e824b1392 0x54440888510ea))) (q (q (w 0x1140218045012a 0x111c08c8c08805f 0x21e43ff8d3d0372 0x1e3c4c088850d32) (w 0x10e017800f10e6 0x2fd44438a430409 0x21d402180831056 0x54055858f0ec6)) (q (w 0x3c4398885005e 0xf4407f85d68087 0x21e43ff844714e2 0x32ac0aa869905fe) (w 0x21cc442802f0156 0x10c43f81d1001e 0x86a017c875002a 0x10c01780710106)))) (q (q (q (w 0x2214304873d0156 0x22c00a800f10e6 0x11200ac03d001e 0x5600a802f8d1a) (w 0x2802021ca870881 0x54007887307c2 0x3d2022c00f0c56 0x65c084837703e2)) (q (w 0x1c0028067020a 0x21cc07680330126 0x13c08e8151001e 0x35ec6078a0f10ba) (w 0x54022800f10e6 0x16017803d110a 0x10ca022c197010d 0x2fc22380679766))) (q (q (w 0xa6400282f502ee 0xcc0768093000e 0x21cc055800f10e6 0x21cc64a8885001e) (w 0x3c4398697001e 0xc9422482248067 0x152c2db86ff0482 0x221465d87f30866)) (q (w 0x21f448780ab008a 0x3c4398885000a 0x360c00a887710ea 0x21cc34b80330107) (w 0x5940414033801e 0x21ca019c03d0066 0x21dc228800f00ce 0xcc033c82b002a))))) (q (q (q (q (w 0x11602280aa8067 0x2214007887300ce 0x3c4398697000a 0x152c2248c7280cf) (w 0x1bc452a8d330c7a 0x260417582ed0482 0x221467d87f3131e 0x5443b88750652)) (q (w 0xce033803310b2 0x22140028045141d 0x1a5c019800f10e6 0x1c72002c00f10e6) (w 0x89c1688363009a 0x1c2400181cf00ee 0x1cf426580b301ca 0x33ec30487c30f36))) (q (q (w 0x138c0068547001e 0x3c43988850156 0x151c00a887710ea 0x3ec43e80050066) (w 0xbc01e80331af6 0x1623480b88007 0x22fa007c2eb0861 0x152a00ac85f0e06)) (q (w 0xc14001402f89c6 0xf628c83d28067 0x6ac351838109e9 0x14ec29b86230766) (w 0x23ec385855901f6 0x4ec685844f1232 0x1e2c07b8cb51126 0x182c3b187af0fce)))) (q (q (q (w 0xf441f880030b1e 0x303c28585e70bca 0x13a42c28269170a 0x407b40458006) (w 0x8fc607898e8003 0xc8419184df0252 0x13600184e90632 0xfc41dd86410489)) (q (w 0x19e00184e9034e 0x442c408390ee 0x1734283887305ca 0x2e1435b88850006) (w 0x20c001888109d2 0x1142748b85181e 0x14341b540018006 0x137c094823f181e))) (q (q (w 0x21e418c83210646 0x9a42bb87cb0b86 0x13a402280670002 0x77c3a440018006) (w 0x1343f38b1f0c46 0xc11f88810b1e 0x12c42f3860107e2 0x142c1b382690bca)) (q (w 0xc00084e90b0a 0x19a000c001192a 0xfc40938585192a 0xf43a340458006) (w 0x1b3406c403d8006 0xc01e8baf0192 0x2c2168176807b 0xc27488f90e92)))))))) (q (q (q (q (q (q (w 0x1d8c4de88770466 0x137c095823f06d6 0xc641908323067e 0x303c3458879007a) (w 0x17942588b8507a2 0x16142858269091a 0xc022800109d2 0x4346800105a6)) (q (w 0x152436283748003 0xf6001834515e2 0xf4449886d1106d 0x30bc223843d098a) (w 0xe5408185290c7a 0x1ebc40f8d450c1a 0x13600185fb0b1e 0x111430685190205))) (q (q (w 0x19fc1d189b509ce 0x4ac62083750016 0xc0f28057062a 0x101c1988ac680cf) (w 0x1e1c0c18335074e 0x21a44728261168e 0x1d8c44e88dd11de 0x20e30589390b1e)) (q (w 0x17ec01e8067009a 0x40e380570d6e 0x183436c404d8006 0x15245b5881f0ec2) (w 0xc094834515e2 0x156444987f280cf 0x40c18d85290646 0x1e1c1b785e704e2)))) (q (q (q (w 0xc2c787af0af2 0x24e12c85588117 0x22d43fb818314aa 0x22c44c88e110ca) (w 0x163c3d787631a8a 0x2bec48a8cdc8117 0x291429485450fda 0x179c1e884730206)) (q (w 0x15e43c383a70c86 0x21f40e3849d13de 0x2c32d867f057a 0x4ac1c28c4106ea) (w 0xf4041808b062a 0x3e400186b7038e 0x2cea01ec6b7029a 0x2bc42a48b6b15be))) (q (q (w 0xc094834505ee 0x24e04987f68117 0x15c000804d0079 0x22a01ec00303ca) (w 0x401e8c0f00ce 0x1e6404f83ae807b 0x86444c889b105e 0x22140758cb505ca)) (q (w 0x182c49c858f0ec6 0x61a026c003181e 0x1fcc0c1825305d6 0x30ec3808323131e) (w 0x163c3b185e70bda 0x224c1e640678006 0x187c636891904a6 0x29e4159801900ce))))) (q (q (q (q (w 0x163c3f385a30f32 0x15e430586f31272 0x22d404981828033 0x5b400c889910ca) (w 0x163c3d78763110a 0x9da00cc003170a 0x2954035833509d6 0x32d41308183168e)) (q (w 0x22e446e88ef10d2 0x1ebc3b18019113a 0x53430589390b1e 0xc5c28c0f0d6e) (w 0x401e8b85009a 0x291c12240198006 0x29e41e8837f088a 0x182c49c8579074e))) (q (q (w 0xf600181e5038e 0x19e470825111ed 0x23ac282874d0ee5 0x163c400889b11d2) (w 0x5b46a38ace80d7 0x226447183710306 0x203c3b18067007a 0x24da01ec1c70b1e)) (q (w 0x103c5a383370bde 0x60c27584ef0f0e 0x237447788f104c2 0x1ac01e889d099a) (w 0x24e42c787630bf6 0x17ea01ec1c70c16 0xf601e80938012 0x22d204ac251110d)))) (q (q (q (w 0x220404a88e300c6 0x2fe03388ee815b 0xfac44c83711a8d 0x5b44438251159e) (w 0x35e2c7880f0ec6 0x35c13086750f41 0x2164094890708e6 0xc03580bf015a)) (q (w 0x21f41e5888081af 0x2fc06b854710ee 0x71c0f2803d00d6 0xf6001860b1272) (w 0x35e1f581831141 0x13e40bc87990971 0xc8c18e8baf0252 0x24e42c7876301ae))) (q (q (w 0xf4442806b0c16 0x642fd80090002 0x32d407540e58006 0x1d8c2fd800901ca) (w 0x64000803d0b1e 0x4a444440e58006 0x1d8c06b8323063a 0xc035803d0b1e)) (q (w 0x21dc1e5887c807b 0x182c49c803d0a8e 0x394440888500d6 0x241a00cc0010032) (w 0x29ac190841b0ed2 0x14a41d0403d8006 0xf4447f8503013e 0x71c43f887d0da2)))))) (q (q (q (q (w 0x1944607804b00aa 0xc00c80010d16 0x220404a887c8097 0x71c000887f00ab) (w 0xa1c001404b8096 0x3961448002812b 0xa07accd30005 0xcf400140fb867e)) (q (w 0x40e274800281ff 0xa082c5b30005 0x4ac0014109825a 0x46609480028223) (w 0xa093c3170005 0x48400141298626 0x4ae18c80028243 0xa096c31d0005))) (q (q (w 0xc6c0014133863e 0x5661a28002829b 0xa120b0c3210005 0xcc14041658066) (w 0x5f601981d682df 0xa0bfc2910005 0x794001405780ae 0x61e14a8002830b)) (q (w 0xa0c5c28f0005 0xd0400141a38622 0x6b618a8002834b 0xa0dcca150005) (w 0x36400141c19622 0x72611c800281b3 0xa0e6cbaf0005 0x106c00141cf9502)))) (q (q (w 0x75e210800283a3 0xa0eec6570005 0x19400141e1887e 0x55e0ab800280cb) (w 0xa0f2c4f70005 0x287400141f1970a 0x7f660e800283e7 0xa102cb1f0005)) (q (w 0x306c001420d99b2 0x85e01986468423 0xa10dc4650005 0x574001422586ba) (w 0x89e019833a82bb 0x11cc8070005 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1080993118622015534),(1,186),(2,1139547611096916113),(4,1761313),(7,37481165011053486778228783),(8,517972787932028935),(10,9298086840440665522208),(12,74962256289210712449769518),(13,1035941726030602273),(14,3394610785512663367712),(17,1053958324973297819),(18,963884132261617799),(19,72846304045474638944608302),(23,66526628208672),(24,37783396483986388001677345),(25,59),(26,113811735502881),(29,1139477232017145888),(30,579422134675060176569446064174),(31,4381532852081048213366829793575056),(32,14698537099),(33,76171219020335036124225678),(34,1058472370967797806),(37,594280740172216622603809218606),(38,41210936227062727718877371156229152814),(39,1117024664419754118),(40,36271907132028932963270696),(41,1085460978416574510),(42,9298240003511738523690),(43,11611234350),(45,827019205306400296361320177687),(47,8634058125027579355278),(48,954876934013198478),(49,563012081130143773),(50,95118091730990),(51,623996741686690534649171370026),(52,59489240974877389944358554225391034390),(53,623996742056138889707431813226),(57,264946977058585752973116407825),(58,139104395567159),(61,2877773149089082458118),(62,1085481321059459118),(63,14315236417675976892448),(64,79724190687278),(65,337599989572097857916297614040440932483104),(66,579425459663930110096941596806),(67,1085458779393286190),(68,1135026960650346603),(69,9335169514414970069149),(70,113259563843727),(71,139104395960353),(73,1117019163639832609),(74,12282405043),(75,102814806556705),(76,131951059501088),(77,66498631664601462463430801),(78,76473450479738995181224081),(79,113809185431598),(80,5132046388158102042512308176347168),(83,11142315362309238022189),(85,126456119214201),(86,5111761500859913133738988623101981),(87,2535583468316906537168282895826976),(90,6936818037214422122542),(92,139104932995244),(93,7261726632733512506316498951528486),(94,544750443698991235197847158899),(95,623996742056120814831286444074),(96,6937391256114866212516770131591240),(97,1080990916376125472),(98,119860794843279),(101,64987511238522682488291475),(102,30789479956497),(103,68721624457242),(104,5131991912145547659635698408038515),(105,527418073891008798754985894024),(107,6490995049958923789829221466472480),(108,120960977617043),(109,138548934737952),(111,117659959230487),(114,12148170899),(115,139104395132983),(116,3793263735438554786575352534868118),(117,11806758473766678151200),(119,1058448727105191982),(120,792352654146776720171770167328),(121,4464508412844644319273),(122,12148170866),(123,11806974655894640771104),(124,1117024663346004000),(125,16980091061),(126,68725382774813),(127,12685058205),(128,8892389055968607658040),(129,15771983918),(130,98415552807026),(131,8486484176286730051672),(132,14698111115),(133,321),(136,14698111123),(137,1139477233829085216),(139,1139547057381326880),(140,14698127515),(141,12766200854575686836250),(142,1117024664418910255),(143,5111783787106199810167836115632335),(144,10537361555),(145,132503030603822),(146,343),(147,12013887643),(148,12685041819),(149,12617924778),(150,12617859226),(151,3813582616319374351706124861669393568429908015),(152,3357703783264471457818),(153,103366039781530),(154,23021427558810024320355401677541132165160907423776),(155,75263602079690012673384598),(157,136351656902713),(158,1103511113872875566),(160,1085496717980836020),(161,102816485187731),(164,37783064406563713448386600),(165,5132053817007226410688518497304604),(166,12617924762),(167,8892366574258851520558),(169,1630433368712503394),(170,3416427),(171,139104932954293),(172,16980091037),(174,986385086827159598),(175,871585959134056323022274560032),(176,11946770586),(178,1378164161628233746),(182,66528037380128),(183,1378131176279400466),(184,8671005642624953622574),(190,1342097980676988938),(191,12282388594),(193,1441218405239021600),(194,11476754478),(195,12013690994),(196,309521583996839005209410011176),(197,12282388627),(198,100616656707630),(199,92919940833326),(200,8892371099300633321518),(201,581900129045392941349270601788),(202,100616522227758),(203,100616522113070),(204,127004801294382),(205,69521130762146314231414871),(206,106394622747093496196890656),(209,12685041835),(210,12684992669),(211,8486434621845811585070),(212,5050857321971374231285266408759328),(214,12684976283),(216,13208332681418425950255),(217,76170997447703980284264494),(218,6936818031165765992494),(220,16443154602),(221,1117024664419745825),(222,53175408126124311449108911534423597103),(223,1139543212648169641),(224,139104932823221),(225,544997682620997665),(226,96767157788718),(228,93468824330354),(230,12617859219),(231,120410617757835),(232,819739803905843246),(234,114363101986891),(235,103365905563694),(236,626472622171607635956560248947),(237,1085481321864765486),(238,6936809037711749038195),(239,97318121644078),(240,8670987648019867975726),(241,1085496717980688557),(242,120960977617053),(243,1085497266796634158),(244,1053962173397303378),(245,1135039061318402080),(246,96723215973965198516518944),(247,826971452515142071626267508750),(248,139102919147677),(249,12416622746),(252,1139543212648005808),(254,12416622762),(255,1058448728715903022),(256,68723235217453),(258,100617327837352),(259,4026990640),(260,62126165450784),(261,1135043459901522009),(262,129207314825355),(263,131953543487632),(264,120410080772243),(265,4612208486565724749856),(266,1085481872090595501),(267,91284894117780385517895718),(268,1855549574513688593),(269,1139539913039126574),(274,139100369076378),(275,4575067278447493840924),(276,1360113478899384334),(277,307043890308155370335036063782),(278,97318256042030),(279,97318255845422),(280,97317987409966),(281,126457662332999),(282,12549734433),(283,60150102410084754279964678472482504744),(284,16980091048),(285,1585335793613381664),(286,123323420671518954872234016),(296,4612203994514123972650),(301,15054128499943426088992),(303,1085495067505139758),(304,8855491124144945102947),(305,579425459663894030720105799722),(307,1441288224227385376),(308,9298240006267967332398),(309,309521583701668583682530058292),(310,4243161013453393764378),(311,111834272426527463511351346),(321,72845861012834956428271662),(325,33798608172834084827045338062267115496124772057094),(326,10994750418568285085706),(331,819754100241612915),(334,102814740168737),(336,299615947176828843780154654747),(338,71032730812568866141732910),(339,96723400707168341942788128),(346,7969808679346279465096),(347,544997683157721120),(351,12322906976431257542670),(355,6936868843000473018281953585455155),(356,1396146674501828646),(357,995364245246730300),(358,1396146674501730326),(359,1396146124410372118),(360,463918595677175822),(361,2039922),(362,12987070844371237863453),(372,9150666050926558773392),(376,8275520250800713672496026367655976),(379,1139531115805499549),(382,7933054828629254611086),(383,1085481323139809415),(420,136353803812886),(421,1058448726903808046),(424,6107562013),(428,463901001343385614),(429,96768432914478),(435,71032730817071915744944174),(436,175925887434784),(437,175925887369248),(438,175925618933792),(439,66194370739048437453832234),(440,1441214006856851488),(442,626472622134709627167352127603),(450,626472622134709627167687671923),(455,138555109056627),(457,72845455409661261185663022),(459,43435876941838),(460,15089999668771979329568),(463,8560329705973458714759),(467,58830449360938),(472,14315155337492139024463),(477,69520872489714884996612142),(478,1067473522573025395),(485,886401642377635721902182555727),(487,14831714336),(490,9335115471219240435867),(491,12987642866953647947808),(494,1058449279075876910),(495,59485386977857125768472550465236992038),(497,72846525437937515333238830),(499,1085496716705767594),(500,7708211984171665776226566818062434),(501,4612231017211802509372),(502,1135039062124118048),(503,7505115550092805134704699698167858),(505,131955220480032),(513,1630361895557537869),(514,93469830922286),(516,9335137998015014060238),(517,8892380109248801128494),(519,1441220608355901472),(521,932341891030196270),(522,995415378242396315),(526,16644808856),(527,9335169526511208603694),(530,132503232192558),(532,9150666024535729242160),(534,765704855117422638),(535,1504246261309063182),(537,5906235424),(540,1116992773347049504),(550,1121528812326428718),(553,69521277926230652866912298),(556,1085496717980573742),(558,1085460978416599086),(560,128104447197230),(567,128657490829387),(568,1751943688910684175),(570,113652235457531251960594505),(571,213311497658440),(573,9335115480016474161266),(575,1117024661198209056),(577,990912328974688403),(578,9335137990317962666160),(579,1040428280677720110),(580,1085468126920122414),(582,1058470171943985198),(583,120410819158130),(586,120410684416114),(587,8634062628076712550547),(589,8597218666330316947502),(590,420),(594,1058449279075696686),(596,8633923006042299793455),(597,14020966716625668972576),(601,9335137998015013806126),(603,76171219020335034714685486),(605,9335137998013403193390),(606,136345280970784),(607,1099002567986659442),(608,61964384938171274156474513),(609,1053968764427460658),(610,936862535235280942),(613,12618036865563303231567),(614,76171477301746171789574232),(615,12618608887587232473110),(616,1540278906820018198),(618,131957099831405),(619,1085494515199189038),(623,8080525187430506258478),(624,72844680538322124657705006),(630,932341891231440942),(632,569514684466392648589430013998),(634,36271058496239748084465688),(636,932338592495321134),(637,136903761952921),(639,792726452881645614),(644,1085496714423746606),(647,12765664863547799822362),(648,1558296054712582170),(649,104580717454789895864901658),(651,8154433776309922652310),(654,71031291678273249297186862),(655,932341891030114350),(658,9334894760748007702574),(661,842267148361449518),(662,134704470073458),(668,6936818029516498550830),(671,37480131907821365445066780),(672,68722698223645),(675,704545),(677,6174736416),(678,68725584314442),(679,1441220603993653277),(680,139104664068210),(682,871585959134056323021737222176),(683,7505115550093174195750185911320626),(684,1585329197416046624),(685,34760565381070958293868591),(686,579422134970316159343226077299),(687,132505379938511),(688,129207784136843),(690,563016481593032760),(693,347),(695,15054128499941211496480),(703,842273747042099354),(706,15436898419),(707,15705333875),(711,413),(714,8597119600884155211944),(716,1585333596939059232),(722,1657386792527724591),(731,66528238829624),(733,15235440754),(737,15235178610),(744,14161436786),(765,1117019165787865203),(768,96768433111086),(772,432),(773,424),(774,72544293987523164351414387),(776,75264524574524632911257745),(797,517972787932479526),(798,6174670880),(799,579422437386274564424498511987),(806,68312389427989571186147442),(807,132503030833198),(825,9335169526508390031475),(826,9298239943588489093232),(827,9335169523759611019379),(832,24181431311148993462222862),(833,626472622171535567917967384691),(845,9335169526510470668403),(854,139104932995279),(856,132505379938449),(869,842273747041992818),(872,517972787932512298),(878,26391433527334),(884,213308745809960),(886,222652312666118),(887,224851335921670),(888,224853617901608),(889,3481963),(891,6936818046562150465651),(895,66527433523256),(896,6936818044912748806259),(899,1612345298024603689),(901,62128313196576),(906,1103481976277581939),(907,8117553798412234236019),(908,213308745850927),(912,544997683224838176),(917,3186987),(920,63779392602162),(924,9335038907277064642675),(926,3547439),(928,3186995),(930,168776242905094),(931,6899902032168378056819),(932,131955220938833),(936,3547447),(940,9334894774494520754291),(948,950359589014364275),(950,3547457),(951,109412029908202684592807978),(952,936862535504150543),(957,224306009833544),(962,1116992773346951200),(963,517973337956999210),(966,3514703),(967,428),(969,1085495067438088337),(972,108203325485551235583762470),(973,3514711),(975,517964540790104090),(976,63779392733266),(979,3514715),(980,1058466322579603590),(985,66526628208720),(986,34456525915544702910005266),(990,4464621021529240895520),(994,3449191),(995,68725584298016),(997,1761394),(1001,563014282167058464),(1004,48384350666774),(1005,1441214007192444960),(1007,9298122869241979469856),(1010,9298086840444423700512),(1013,7933045819780329840787),(1015,13577366650333239574575),(1016,8634112154473641828406),(1017,4026990624),(1018,11806461172968749006865),(1019,66524144861216),(1021,563016479982411856),(1023,66526292607008),(1025,93469629595694),(1032,128657693171867),(1033,9187564045424129376432),(1036,1441214007192518703),(1037,4464634533977860276256),(1048,911198831170329092483483123760),(1049,1135026962529230864),(1067,1135024764043100249),(1070,16107814993),(1107,9298244509318174343337),(1117,129207046324394),(1123,12214804537),(1126,1657393389933256721),(1145,2213825487468602064910),(1155,8634062630277010899082),(1156,12618608887587232473170),(1170,3088695),(1174,36573843430029008950460454),(1177,16107307089),(1180,3481959),(1188,116562259992721),(1193,11142297321521979711530),(1194,1139543212648317098),(1196,1441214006924009504),(1205,1396182408629731366),(1208,222104838873135),(1210,1139543212648317130),(1212,1139513522008596634),(1214,1585335794418778144),(1216,3514721),(1218,3449143),(1221,102814874558598),(1222,3383643),(1223,4026925088),(1227,3481903),(1228,8634067138824709456076),(1231,3449175),(1232,463901001410535438),(1235,16643727447),(1237,3416445),(1239,136351656149024),(1242,113809051148334),(1244,8486488679886492393677),(1250,1360149213027319846),(1251,106394622638973023098208288),(1252,62126433886240),(1258,128650578813027),(1260,13356005721448725102666),(1263,132505715417264),(1266,224858516987944),(1271,3449203),(1272,9298244509318241452204),(1273,623996742093032377855052742828),(1276,623996742093032377854448730280),(1280,1499222),(1282,13577348635934797389904),(1286,113809252556943),(1287,1179681),(1295,98967926169768),(1298,1558314196654440474),(1301,1918659564040838266886),(1302,32340684347767820887670790),(1303,13872496542212319518776),(1312,2040035),(1322,1585333594590093344),(1327,68725584363552),(1333,102816485294234),(1335,1585317101915709472),(1336,114363102478471),(1337,36574175471422334782791712),(1350,98416425255046),(1354,109413622153383),(1359,1121528812259319953),(1361,96723215973965194959642656),(1362,8080516178031825715357),(1363,936862535234707471),(1365,1139544860908806301),(1372,136353804386393),(1376,1612416773058781282),(1378,139103053611165),(1380,132503232192657),(1383,114852565094406983399596124),(1400,1139531114798792861),(1405,118207768879242),(1406,9334894775044209459368),(1410,8634058125027579117706),(1414,121510733349021),(1428,986403230916870298),(1434,986399382491603098),(1435,13651153627726985224245),(1439,139104395559032),(1440,1769976781601382472),(1441,9150638968851158327395),(1443,13208413748962376736809),(1444,132503030800430),(1457,9187577554574280925337),(1463,12618090910408166268950),(1465,76473450488742895968469198),(1468,1085496717511073962),(1475,14362288217),(1482,139104932995253),(1484,120960977551507),(1485,120411087610010),(1496,1135026965079261216),(1497,1499225),(1504,96768164479022),(1505,11437526291494759424041),(1510,1892466),(1515,1585333595462557769),(1517,1085497266461343889),(1519,986402131404865678),(1520,1058470171944542378),(1522,13651113095330943262802),(1523,164380478373928),(1529,8634058125027780444298),(1533,1049465171377447046),(1537,129207784546474),(1538,113259361722383),(1540,16913219677),(1543,1277985),(1555,138553096110173),(1558,9298280541963685331113),(1565,1139540460647653546),(1568,9335151511563211866284),(1584,1121499673859096746),(1600,13208386729564038815782),(1610,1499250),(1615,12618554794363924963398),(1617,15827824379233561034778),(1621,416),(1624,981870491076845706),(1626,1117024661197946937),(1627,136351656050720),(1629,3758489632),(1633,132505983983792),(1634,2039894),(1635,9150404784419448447030),(1640,13872496542763753201720),(1646,65289410679054060817121415),(1656,136905037275306),(1659,1139543212715114672),(1661,3506223),(1664,7261399777570449922909246547361830),(1666,33853797224871843798065199),(1667,1085495617529675945),(1672,9298001285247925452954),(1675,792727003308638254),(1680,100615582834826),(1686,842273747645841542),(1687,70730204160208885702017159),(1688,3099395317540793491503),(1690,113813212414094),(1694,1585333595462623264),(1712,1693419987324821559),(1714,1139531664017686696),(1719,108203104088588605979025455),(1720,16644489273),(1725,1245217),(1735,1058470170803527819),(1743,114852565094406983399596061),(1744,963856092365529116),(1747,9298212923639857995875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2561523 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa122c98b0005 0x6d40014247853a 0x3ae0758002836b 0xa05ac0b50005) (w 0xcc039424d9a22 0x93e6c7800280e7 0xa129c6cb0005 0x1c0400142558dee)) (q (w 0x966152800284af 0xa12ec4a50005 0x125c00141ff83fe 0x9de552800284e7) (w 0xa13ccc3b0005 0x12cc001427b8952 0xa061ee800284fb 0xa142c4b70005))) (q (q (w 0x3dc00142878976 0xa262bf800281ef 0xa147cc610005 0x120c00142918c1a) (w 0xa5657880028527 0xa14cc4df0005 0x1d1c001429d89c2 0xa9601987b48547)) (q (w 0xa0f1c1e30005 0x1d6400142ab8c9a 0xac65558002855b 0xa09ec13d0005) (w 0x69c00142b38a3a 0x9a61348002834f 0xa074c0e90005 0x9400141b38366)))) (q (q (q (w 0xaee1a58002804b 0xa15ec3e90005 0x149400142c394d6 0xb5e2958002858b) (w 0xa3205ec0bd0005 0x53c001428d8066 0xb9e29c8002829f 0xa11ac2350005)) (q (w 0xd9c0014097812e 0xbbe696800285d7 0xa0a1c1430005 0x3bc00142f385ee) (w 0xbd657e800281df 0x52a001c9790005 0xcc057414b8066 0x2be000887e8067))) (q (q (w 0xf4436a81ad0a45 0x1e1c29483a70bce 0x21dc43e85590af2 0x12c0e3858f0f5e) (w 0x2bc02a8881015e 0xbcc443404b838e 0x21f4368825107a2 0x12c440887f181e)) (q (w 0x5da025c001038e 0x27c04c4055880a 0x95c1918055015f 0x1a2c39c829102ae) (w 0x7dc4c74157855a 0x10b404c41f583ea 0x70412b81770646 0x21dc00585590a52))))) (q (q (q (q (w 0xf408481111102 0x7c41568c0f02ae 0x15204cc58f0f5e 0xf441dd406580ca) (w 0x15e441589d9013e 0x21f4443887f119a 0x1bcc2c787e71102 0x6402580990c16)) (q (w 0x18c45b41578002 0x7aa031c8eb10ce 0x2640ab803d0232 0x55e00080190096) (w 0x221c08c85790579 0x220443f8c0f10fa 0x64025809902ae 0x163c305880f0de6))) (q (q (w 0xb5442d40198002 0x3e2025c89f1142 0xb4c00c80998f96 0x77c27f40198032) (w 0x56385801482af 0x21f44408031110d 0xc64398547110a 0x9200cc2350031)) (q (w 0x70602780258d32 0x1c0c286990ab9 0xe1416c41eb809e 0x3b455c83f283e3) (w 0x49c0d6869903e2 0x13c0ca805703d6 0x82c6cf806683e3 0x1a6442c801500c6)))) (q (q (q (w 0x203c0f881eb0232 0x32540e388810b1e 0x5600c80010382 0xbbc005811102c1) (w 0x2802031c041004a 0x200c0408749097a 0x54031804f032a 0x5600c868d0032)) (q (w 0x221c19183eb1929 0x4644408295029a 0x18a033c885181e 0xf2c1b78877038e) (w 0x19c138817f0af2 0x46443f8881110a 0x151c3058939181e 0x400c801510fa))) (q (q (w 0x1212000c0190d1a 0x17ec0bb82931692 0x97a00ac14f01f6 0xa4c58684630b82) (w 0x97c2488d068033 0x14a422380d90e2e 0x21e44428d3d0ffe 0x53c07f81770032)) (q (w 0x662c787af05ae 0x18e24980cb0871 0x18c43c82670095 0x1ebc00c824d0572) (w 0x54191858f0ec6 0x56000814d05ae 0x110c2908447079d 0x13b200cc3a30916)))))) (q (q (q (q (q (w 0x642fd404b9692 0xbfc5ef83e506fa 0x560008015136a 0x18e43c89a71211) (w 0xfec5a484850a45 0x40c07d869b02ee 0x8fc4c74067830a 0x228466386428197)) (q (w 0xc8c133417f8fe2 0x19c0bf858f0ec6 0x241c239849d13de 0x40a7814d002a) (w 0x221a00ac103030a 0xad2067c859019e 0x5a457d803709fa 0x61411f81230f0a))) (q (q (w 0x21f45f2887e806f 0x136c36984730cb6 0xdc0e289df0a2e 0x12744f78683073a) (w 0x4640c281110016 0x42fd8103035a 0x21f43c3887e82ff 0x71c0bf86770bce)) (q (w 0xdb20bfc103035a 0x33a0e0c23f1ae2 0x5408a811902fe 0xbfc4dc837c802b) (w 0x18a0bfc9b50abe 0x123c005817f024a 0x41558473092a 0x160c00a87cb030a)))) (q (q (q (w 0x14b425f41258206 0x12c0bf8177091e 0x1b245b9417f8f96 0x15440bb8b4919ee) (w 0x48c0ab89f883d7 0x11cc25f81eb0aaa 0x6b43e5887900c6 0x1e6c2c787af0232)) (q (w 0x444005817f0f1e 0x160c00a8185024a 0x560818001029e 0x136c21d84350725) (w 0x241c21285fb1986 0x324072821101b2 0x61400082d7151a 0x40c00a81a3024e))) (q (q (w 0xf9400c837c80c7 0x1b44474401997be 0x18e2092c7ff033a 0x1ebc09284470382) (w 0x40c0e3858f0ec6 0x5cc2e4801910f2 0xbfc341861307a2 0x40c00382970346)) (q (w 0x18c4da8bdf07ca 0x40a78015024e 0x111c04080a48033 0x337431e8167138e) (w 0x13640378529006e 0x359434d868309a6 0x5cc0d181dd0116 0x15744838297055e))))) (q (q (q (q (w 0x1ebc0938185000e 0x238201bc1030b1e 0x369c471406f9686 0x192401b806f0cba) (w 0x11cc24e873113de 0x53c0318019120e 0x9c40c281030002 0x241a00cc015024e)) (q (w 0x41405a804b0ba2 0x5409381a30032 0x560008103030a 0x58419180cb0531) (w 0x4fc05440198256 0x6ca01bc34f028a 0x6dc01b86b10a86 0x10940bb80d90c02))) (q (q (w 0xa8c161808d0192 0x57a01bc0ef04ba 0x163c26e87af007e 0xaec15785fb0fca) (w 0xa5c12a81231692 0x4a40ae851b0016 0x6401b81190222 0x161413e848d0bca)) (q (w 0x11400a8001029e 0x12e3b6836a807f 0x21e402587b90aa9 0x48c5a482390f96) (w 0xc8c08c8299047e 0x93a031c12b02c2 0xacc3d4820d0b76 0x5dc3008d17031e)))) (q (q (q (w 0x18c07a8187084a 0x40a78045007e 0x10dc12f403f802a 0x5dc02a85270936) (w 0xb0c0b080c9084a 0x18e0a782a3007a 0x702037c0fb02ed 0x574045c58f0ec6)) (q (w 0x540008063011b 0x17440e7403f807e 0xd6c0c7800b00b2 0x61c21281770c02) (w 0x5401f801901ea 0xaca00ac001029e 0x117404081ff006e 0x283c08c821b0506))) (q (q (w 0x40c0228d7b181e 0x5200cc001029e 0xdc0ff4015846a 0x37c26740378206) (w 0x1e7435a84dd09f6 0xd3c02581b903fa 0xfe08188790646 0x1ad426e84fb0335)) (q (w 0xfc12a812b0e2a 0x464088815d047e 0x6413e83e3006e 0x40c0228b7919e2) (w 0x29043458879029e 0x6600a800105a6 0xae40b4810d0fbd 0x51c3ef403781fe))))))) (q (q (q (q (q (q (w 0x534157810f02d6 0x67c014801f006e 0x2ca435984371782 0x18d43188177088e) (w 0x76c345814f185a 0xa6191898e803f 0x1f6442b85411b41 0x43c06f816b028e)) (q (w 0x84014814d055e 0x110c1bf8bfb0056 0x7cc33e86b50c5a 0x8fc5a4822f143e) (w 0x2e6c309806d003e 0x1ab408f837906f6 0x1a2c43c814f00c6 0x76c02082d30032))) (q (q (w 0x2e200fc001002a 0x4640678021829e 0x54000801f022a 0x7e00081db141e) (w 0x18c45cc84170c7d 0x5dc5a485bf090a 0x534169868b044a 0x79c1de837c8057)) (q (w 0x30b414284f10b7a 0x324248802b000e 0x1a2c0e8855d120e 0x32c003c14f05a6) (w 0x1574064814d0646 0xb4c34581d1120e 0x6400f80150002 0x46405c80ce8057)))) (q (q (q (w 0x40a7802b022a 0x48c003402b802a 0xac6078a0f0232 0x400a8019003e) (w 0xa742c282ea800f 0x5608181ff04a6 0x2c15d819505b1 0x4ac11c834f03fa)) (q (w 0x4440ae864f040a 0x122413b80150212 0x2ac44240158206 0x7e3468019804a) (w 0x8442ae402b800e 0x1a6c0c2806707f6 0xdc1448600806f 0x54346841f0d32))) (q (q (w 0x27cc0c682d8806f 0x15740c5827313f2 0x5402b81850d32 0x180201fc0370d1a) (w 0x1a3401f8885032e 0x814014814c807f 0xfc11f864f1692 0x19743d04029992a)) (q (w 0x241c01b8473110e 0x21f414181230af2 0x21fc6bd8c0f141e 0xac64a8029110a) (w 0x1c00080150d1a 0x96012800a8053 0x27cc015c03b10f1 0x71416c888505b6))))) (q (q (q (q (w 0x49c16b81950d32 0x4646078d1700ae 0x5434680290222 0x107201bc001000e) (w 0x32ec16d82d901da 0xb5c34183790c7e 0x303c0d6822d143e 0x42408880250232)) (q (w 0x81411f80150052 0x1a6c01b8b490c9e 0x1c00086990d1a 0xdc5a4864f05ea) (w 0x3a200ac001000e 0x163c3d7815f1a42 0xec191812a8077 0x2d2410280150196))) (q (q (w 0x303c01b864f0246 0x2c0ca80250232 0x1a3401481090222 0x1c64a80070002) (w 0x17ec3f582e88003 0xa8c04f843b0ed2 0x3bc0ff85e50586 0x1e2c281031806)) (q (w 0xbf44a484190145 0x2bec01c80d300c2 0x7b416d813b013e 0xc8c041817706d2) (w 0x1adc0a68003044a 0x71c304876d03a2 0x3941ba400380ae 0x1c02b80030346)))) (q (q (q (w 0x147a001c0f905ae 0x21200ac9b51a5e 0xc0048a0f013e 0x400381d1002a) (w 0x2f2012c08b0007 0x5446078159158a 0xc1178bf3004a 0xe000800703a2)) (q (w 0xc09681590099 0x1dbc43d4003800e 0x71c43f887710fa 0xc0f0860b0de6) (w 0xe00081d10b0a 0xc8c0ac8c0f135d 0x2272001c003025a 0x2262003c0d70306))) (q (q (w 0x20fa012c79912d6 0xb5a014c833159e 0x77c1d1817701ca 0xa404f8413160a) (w 0x155c10c802502f2 0x1c191814d04e2 0x1db403580bf0bf6 0x163c40786090ea2)) (q (w 0x12744f7860b1272 0x71c0c280570002 0x962c2800304d2 0x1a9c275840304d5) (w 0x98447887c704ea 0x19d465a8557099a 0x200446e88d3113a 0x27bc30586f30b1e)))))) (q (q (q (q (q (w 0x1db40358007093a 0x27c50740298c12 0x138c64f837f160a 0x942a3887f017e) (w 0x614000878f0f36 0x16140018269038e 0x14fc3b788e2804b 0x114c27584110bd2)) (q (w 0xfbc385855902da 0x1bcc2c787af0aae 0x2fc24e89ef0c16 0x22841b88226806f) (w 0xdc14f85e90bda 0x1db405680070052 0x1ac13180bf0c12 0x9a40e380250376))) (q (q (w 0x9600085850006 0x1db400383230259 0x9a403588850c12 0xc01281bb0b0a) (w 0x1e19189ae8007 0xb9c05a815708fd 0x55c05a4025800e 0x303c50782c502b2)) (q (w 0x262012c003004a 0xe01280310006 0xb0c00589b500c9 0x104c41a40258392) (w 0x5cc32d8a9519a2 0x31c26d83751882 0x5412282d71962 0x1fdc390823f09ba)))) (q (q (q (w 0x6b402b81a705ca 0x40c2c782191002 0xa643982b710f2 0x1fdc122823f0029) (w 0x69c014889d0106 0x221435b8103038e 0x222014c0030002 0x40c43f8881071e)) (q (w 0x6ec04c80010052 0x1314294809a8053 0xabc418802d0a22 0x8fc27c800b041e) (w 0x96409581cd04ae 0x1c3f387a70502 0x179c0d3858f0f1e 0x16142f283d10bbe))) (q (q (w 0x8c46974031822a 0x7340eb84f90016 0x401881a7000e 0x10ca001c0290006) (w 0x5c422384290f7a 0x26d401680550886 0x8fc07a810509f2 0x1c140812b039a)) (q (w 0xa40018885034e 0x13e44da8d2e805b 0x1c09581cd020a 0x69c0008003005a) (w 0x1b5a001c1bb0052 0x1a9c31e865b0a52 0x163c40086190c36 0xa63fb82e50bce))))) (q (q (q (q (w 0x21ca016c56103c1 0xa450240318fee 0x1c439887d10ba 0x2214440858f0fce) (w 0xc00083ed0006 0x24cc1a84003846a 0x56404f887b10b2 0xa6081812d01de)) (q (w 0x45443d8ca30f1d 0x40c2f283d10052 0x17a014c8790b0a 0x5341bf8323015e) (w 0x11f413882c702c2 0x21cc43f887b04de 0x1e3c3cd887910fa 0xde014849d13de))) (q (q (w 0x14c432d82b110b1 0x11f43cf87a10a52 0xdc08a887b13aa 0x1a2c43c802910fa) (w 0x7440f0402985a6 0xb4c520802d805a 0x11c0fa817c806f 0x1bcc3b7872b057e)) (q (w 0x182c16983b10f1a 0x21ec219863d0f1e 0x21dc43e885d10fe 0x40018029006e) (w 0x174c04f81d48053 0x13541eb89d5088e 0x21f44438bb110fe 0x182c379858f0f5e)))) (q (q (q (w 0xa4000858504d2 0x2ec2001c00305a6 0x4014800310ba 0x3140df4003846a) (w 0xa1c13c817700aa 0x3c2014c1030bfa 0x1b0440b8d710eda 0x16142ef838f0bce)) (q (w 0x221c4398103110a 0x21e201bc14f0052 0x289469e83d11176 0x1d8c3b5898d1302) (w 0x9408a8d7101e2 0x21ec6048887006e 0x69c081888510e6 0x4001814f0052))) (q (q (w 0x210c09e8b62804b 0x7419184e5051e 0x221c23e81a90326 0xf8c1e8887b1812) (w 0x1a2c67885e510f2 0xf9c01282d31482 0xc0a780290206 0x1f4507401d8002)) (q (w 0x760818003003a 0x170c23d841503fd 0x25542fe82870b0a 0x161401640258206) (w 0xb943b680f68053 0xb645088f70c12 0x22146b8810b01e1 0x74012802d10e6)))))))) (q (q (q (q (q (q (q (w 0xa416980010006 0xaca012c001003a 0x14c22e8081048a 0xa40128c0f141e) (w 0xc0008103003a 0x3ac0a98cf6803b 0x1db43798323047e 0x182430589af0fee)) (q (w 0x221443f8d7113aa 0xc00e887310fa 0x53c05c8025822e 0xe643bd40298006) (w 0x17bc5a3847509d6 0xe3c4ea897d0d82 0x21fc43d8c09110e 0x203c49c887d110a))) (q (q (w 0x163c30587af1002 0x21cc000801d0052 0x6d46138598805b 0x60c11f8323002a) (w 0x1ebc304876d0fee 0xa40d388850b1e 0x21cc0168001003a 0x105c2ca843c802b)) (q (w 0x53c4f886350c26 0x11e427a4037889a 0x1534200803988fa 0x4ca01dc3d107fa) (w 0x39442c83230242 0x2c2a0898f045e 0x5dc11f8a710882 0xb8c22680370076)))) (q (q (q (w 0x4d42a5845b088e 0x3024443882b1762 0x69c43d887d10fe 0x5434e800103b6) (w 0xc0a7801d0052 0xcdc4f282f08017 0x111c01b823f131e 0x1f1c22b87070956)) (q (w 0x20bc09a8a5f0a5e 0x226c44b87f11142 0x203c49c800b1132 0x18242c7860b0eda) (w 0x5434e800103b6 0xb4c001801d0052 0xc0ed8a0f002a 0x2f5c53782a08017))) (q (q (w 0x7a408d854b1a7a 0x221443d8c0910ee 0x1e3c3d787a7005a 0x2c00080250b1e) (w 0xb8c01c4015803a 0x7a42a5823b0896 0x221c43b8bb1026a 0x21f443f887b1812)) (q (w 0x163c3d7869d10e6 0x400a802105a6 0x8d400e800b0006 0x41a005c0190007) (w 0x44428699170e 0xc64a800b0006 0x10c56084428003 0x1a34000400b8af2))))) (q (q (q (q (w 0xb0c03240018006 0x1e003814c8007 0x231c443854f10b1 0xce43f94015910a) (w 0x2214463888710b2 0x761c784c28033 0x8d4010c69501f1 0x11842e540258002)) (q (w 0x26d4221859f078a 0x5da014c199074a 0x110a016c2ad0586 0xe944da859f0816) (w 0x138c07e40378332 0x21646b88885110e 0x161c0c881770286 0x1a5443c80570206))) (q (q (w 0x5dc112803705ae 0x40c2c380010322 0xb5c0728057004a 0x40c88177006e) (w 0x40c2c38057004a 0xee5a488a68073 0x61400086950ab9 0x16e41cf403f8206)) (q (w 0x14a401788848083 0x1a5443c80271aca 0x161c02b80250002 0xbe00380390206) (w 0x302443b80731055 0x21c09c887f10f6 0x39401f82d70332 0x4012803b02ee)))) (q (q (q (w 0xe4017800700ae 0x8d401780190206 0x14242cd8458800f 0x9426b82c302ee) (w 0x852017c0070002 0x14cc10940398c9e 0x21ec443838f10b2 0x1c0b0403b9ae2)) (q (w 0x149c21b8038807f 0xb0c001876902ee 0xe26b803d025a 0xc8c0bb81a50075) (w 0x135c016812d0586 0x1a5400040038006 0x40038002805b 0x8d4012802f007e))) (q (q (w 0x2001c001179a 0x48460740078042 0x161c000802905ae 0x46460740218206) (w 0x1e3c3d38513004b 0x45400385470042 0x62010c1030006 0x10401381770d06)) (q (w 0xb5c0cc8695006e 0x15c00081190222 0x40c2c38003035a 0x138c09840198042) (w 0x221443d885908fa 0x6434a8879022a 0x161c01b82d70242 0xc00080210206)))))) (q (q (q (q (q (w 0x21e42b58512804f 0xc08a80010d2a 0x6601380190206 0x19746b88c091035) (w 0xb5a013c885110e 0x283c0908123090e 0x40108019181e 0x660008bcd0006)) (q (w 0xa010c06f03ad 0x82014c019011a 0x1c26b82ad0116 0x21e2003c0010032) (w 0x1c014802d004e 0x861228096800f 0x6644018081141d 0x6400180010042))) (q (q (w 0x1a5c0008bcd000e 0x14a42a540038002 0x43448002800f 0xe13881328003) (w 0x7dc00ccbe7042d 0x9e0e3812c8043 0xc8c43e887312a6 0x182c4cb89c90496)) (q (w 0x2f9c14640298002 0xa4440402d83f6 0xbe3b888768053 0xde13a82dd0591) (w 0x265c44080271389 0x60460781590c16 0x1b1a01cc87310fa 0x11c01685a50ad2)))) (q (q (q (w 0x2714114836105c2 0x6040de824b006e 0x21cc2e6887d110e 0x1d8c65589ab1102) (w 0x182c4cb858f0fce 0xb6000849d130a 0xdfc1198447154d 0x1fbc12589d90452)) (q (w 0x221c4ea81810c76 0xe4016887d10fe 0x182c0aa87e7132e 0x151c0008cab0b1e) (w 0xa6014888110e6 0x303c6bd815901a1 0x272016c00902a2 0x1d8c11f8aa303b2))) (q (q (w 0x1614000858f131e 0xa42fe86770646 0x263c00783688073 0x179c20386770646) (w 0x1d8c35b8787074e 0x71c001400f8b1e 0x3c16483230007 0x231c4d789d50302)) (q (w 0x21f4439888510fe 0x401c849d130a 0x1a7407388728073 0x52201cc0290072) (w 0x60c35386a90772 0xee17287631002 0xd643c9847110ed 0x9fc01ec133038e))))) (q (q (q (q (w 0x1a9c4b585a104e2 0xccc40089850dd2 0x8fc120882b0646 0x1fcc0d0858f093a) (w 0x5dc0c08031019a 0xe3c4428887118e 0x78c01c800110fa 0xfe43985850052)) (q (w 0x10613a82df0591 0x442f880491455 0x10e1ac8787074e 0x1a8c31b84470865) (w 0x5c4d082cd047e 0x9fc0218a2d0026 0x6c432280410b42 0x27540c08d6f168e))) (q (q (w 0xe3c442887f110e 0x2614305893910fa 0x4e000849d13de 0xe4014803f10e6) (w 0x21dc5f08bb0807f 0x179422383d1085e 0xd6411f81c71026 0x9a021c87d1342)) (q (w 0x9241b586dd0646 0x2a7c415858f0ec6 0x18f402d8432804f 0x21dc5648813088e) (w 0x78c0bb8027180a 0x1e3c3c680430302 0xa401c803f10fa 0x2cd2022c0010b0a)))) (q (q (q (w 0x36c5d881610bb6 0x204c318844708d6 0x9c40138c051592 0x26140218045059e) (w 0x16fc3c7849d0f1a 0x78c43e81770302 0xfc01c85850002 0x72c02840278052)) (q (w 0x10e4d083590356 0x1f4c29084730f41 0x2ec406d85d30a86 0x2c222844707a2) (w 0x182c37989390176 0x21f44ea888710fe 0x8cc662404580e2 0x2cdc0218045808a))) (q (q (w 0x35bc0d8837f0766 0x21fc44389d50302 0x127449c89ef10fa 0x185c00080270c16) (w 0xa401f869d0072 0x13ec308402790e6 0x5045078c0f1af6 0x16140f181770126)) (q (w 0x28b42b2822a8073 0x231c16680e10992 0x182c49c8041168e 0x18ec1c6849d130a) (w 0x119c507403f8302 0xdc02180710886 0xecc43b837f007e 0x27546b7855b0c76))))))) (q (q (q (q (q (q (w 0x24e44c2803910fe 0x21f40c0860b093a 0x4013854710e6 0x2712013c0290c2e) (w 0x27244ac82e10042 0x22040c080218496 0x1d8c013829b10fa 0x430589970b1e)) (q (w 0xb0a01cc8730b9a 0x2cc3244041838e 0x44516827f059e 0x169c12589c51342) (w 0x21fc4ea81811ade 0x265c14d887d1102 0x27bc4c2860b1272 0x401c8873093a))) (q (q (w 0x60436e4039804e 0x4020c0410093 0x119c2ed84408097 0x384662404d97b6) (w 0x21dc238827f059e 0x71c1ac8071009a 0x92438c882b0586 0x9c14d804b047e)) (q (w 0x12744c281810072 0xf2025c00110fa 0x9c413f882b0b42 0x3fc353823f0e32) (w 0xe3c65b896b0fea 0x12c4428d71002a 0x60401c80270536 0x26142c788010ec6)))) (q (q (q (w 0xf6000887d093a 0x7e40e3823f0091 0x21f401e80fb12aa 0xe401385850002) (w 0xdfc022403d90e6 0x6044d0887f0c76 0xf4009800110fa 0x90468040458072)) (q (w 0x1a7402289d50486 0x185c013829b0026 0xf430589390072 0x4e000887d0302) (w 0x9c41648b951ae1 0x261402481c70266 0x11607d8181093a 0x8ac13f80171459))) (q (q (w 0x35c431d896b059a 0x2e54121887f167e 0x60400986b7008a 0x9c14d817510fa) (w 0xf424e89850072 0x21f2009c8730002 0x9c43980010082 0x130427d81368073)) (q (w 0x40407f80d5110a 0xb3406e80df181e 0xd9424e882b130a 0x443e81810492) (w 0x151c0048151004e 0xf601c801310e6 0x604053803f07bd 0x24e443e887f13aa))))) (q (q (q (q (w 0xe401e860b132e 0x151c013829b0002 0x4e30b801310e6 0x197401d40278052) (w 0x21ec60485108053 0x4542f28be107a2 0x20aa01cc585004e 0x8fc1248071009a)) (q (w 0xe40e3804906b2 0x5201cc87d0002 0xb4408c88790d16 0x300c2f283d107f2) (w 0x9c2b08359038e 0x21dc2c787630b0a 0x21f467d87a70072 0x1a426840158002))) (q (q (w 0x1bbc11e856e807b 0xf46b8403f81c2 0x604119803f059a 0x1bb201ec87710fa) (w 0x35c44b882c904fe 0xf443c868b196e 0x21dc00a807700f2 0x24e44c280370072)) (q (w 0x12743cd87a71302 0x221c0c08cfb0c16 0x56439800110fa 0x92c1b883370031) (w 0x22040c080370fb6 0x1d8c2e6887d110e 0x261430589970b1e 0x21cc0008015093a)))) (q (q (q (w 0x25d40d683d4802b 0x6620489550bfa 0x22040f182a7167d 0x265c4c280370042) (w 0x163c305849d0ec6 0x443e81810b9a 0x5643980150b0a 0x2d1c322827f1459)) (q (w 0x2cdc1ac80430cba 0x18ec1d9849d13de 0x182c49c8d6f0302 0xff40f280da8043) (w 0x111c02e88110046 0x231c00b82cc8047 0x2cdc4c280430042 0x18ec1d9849d13de))) (q (q (w 0x182c49c8d6f0302 0x34d401184428043 0x1a2c65b4023888a 0x10ac43c85d9043e) (w 0x1c401188770466 0x275437986170042 0x18ec1bf860b110e 0x8643e818110fe)) (q (w 0xf442158447005d 0x92c4ec87ef1342 0x18ec1bf80211102 0x21fc4ea88870302) (w 0x163c3f3802710fa 0x400a860b0de6 0x8e115863a8043 0x1fdc65d81af0515)))))) (q (q (q (q (q (w 0x35bc4f78011043e 0x8c0e5849d0f8a 0x18243a88181006e 0x9fc00b86ec8023) (w 0x10c172896b059a 0x44114824b12e2 0x18243a8873d006e 0x35bc1d9802303a6)) (q (w 0x60431d849d0f8a 0x1adc43e887f13aa 0x21cc00a80010042 0x5600080c30023) (w 0x1a246b886950055 0x540088075167e 0x90c014401790e6 0xa634480108043))) (q (q (w 0x22142c78021196d 0x221c00a86170052 0x5c00885890002 0x5634b801190e6) (w 0x220443b8bb30e15 0x8140a640178022 0x23cc2238323037e 0xf440e3823f0d02)) (q (w 0x25d44aa801903b2 0x8620481e30002 0xa6330865f1a61 0x8a015c2050449) (w 0x42011c21f0442 0xac564402f8d1a 0x840ec8c0504ca 0x21dc00880190812)))) (q (q (q (w 0x16140f1802f0002 0x96a00cc017002a 0x90412180218de2 0xcdc17680208057) (w 0x103c015898f1976 0x26043b68019110e 0x443b878f0c12 0x152a00cc02f110a)) (q (w 0x11cc4cc85291766 0x8643e89d50f42 0x221452a83970051 0x8443b878f1302) (w 0xbc00c80170d36 0xa60008011002a 0xc8c35080070da5 0x196c014898f1976))) (q (q (w 0x54008869b0042 0x5c00c802f110a 0x11bc1688a00800f 0x21dc00c8011000e) (w 0x3202003c01510fa 0x130c007869f0446 0x19cc13d8271012a 0x8c4c78cbb0646)) (q (w 0x4400b8887000e 0x275443f802f110a 0x400c849d0f8a 0x1fa003c01510fa) (w 0x1e8405b816f0e82 0x1adc32e840f003a 0x18244ea876d000e 0x21f401788850032))))) (q (q (q (q (w 0x441608001002a 0x1c00a801e800f 0x1a3402740078022 0x1c012802c801f) (w 0x35c427185648023 0x444438689110a 0x7ba00ac0070a8e 0x28bc070847708e2)) (q (w 0xd240e184e30f66 0x200434488851ae2 0x11f43c7858f0f1a 0x24439801510f6) (w 0x444080070a8e 0x5634b885d10ee 0x46443d826d020d 0x5e2a38009022a))) (q (q (w 0x188a00cc68d004d 0x304101877f1682 0xaa4008887b044e 0x28bc2d785ad110e) (w 0x358440c85650d52 0x92c0ad88731ae2 0x18243b6878f0f36 0x42c788010fce)) (q (w 0x151c44284e3084e 0x543448697000e 0x47200ac8810b12 0x303c42e80170032) (w 0x6600a8001000e 0x1ec2b380e116dd 0x11c43d800d0a1e 0x12408a8119048e)))) (q (q (q (w 0x303c43980271342 0x1e9c3cd824b02c6 0x151c00088810f1e 0x109c00a887d000e) (w 0xd4007400d8032 0x1c00a8019001a 0x3e04782b0801b 0x159435488870cb6)) (q (w 0x5434b88c6802b 0x2004344888509c6 0x3460785470b1e 0xb2c0f24019800e) (w 0xd840088473110e 0x138c00a81070996 0x5c013868d110a 0x34607800910ee))) (q (q (w 0x163c400878f0f36 0x1c2a3801910fa 0x21fc506800a8013 0x21cc00980390242) (w 0x1e9c607868d000a 0x21f424e87c50f1e 0x3400484670032 0x52002c007141e)) (q (w 0x2214271801b1ae2 0x163c4008009000a 0x151c607800d0032 0x1e64a8005800e) (w 0x1f2a004c00505a5 0x145e6400b800a 0x461208032801b 0x52410340139976))))))))) (q (q (q (q (q (w 0x21cc0508884802b 0x4401840178bfa 0x4643980050002 0x220444284e314e5) (w 0x2c43c8d7110fa 0x66004800d0002 0x5c0c08013110d 0x40028d7110fa)) (q (w 0x2400c800b10f2 0x1464a8873001a 0x1aac49282cc8017 0x17f404786d4801b) (w 0x254c023807a8027 0x3841c4873d0452 0x34496880901c6 0x138c0c085a31ac2))) (q (q (w 0x2f3443e8d710496 0x2444280131102 0x14607800102b2 0x151c4398a0f0122) (w 0x804152400d8016 0x19a44b582cd0162 0x1bfc2db89850b56 0x22146b884e3093a)) (q (w 0x2f3443e81810012 0x4439800d110e 0x1c0058547000a 0x35c400281128017) (w 0x1aec11b400d910a 0x87412081550076 0x163c104817b0302 0x4401889af1956)))) (q (q (q (w 0x35c44398001110e 0x34005887f110a 0x52a003c0070012 0x220440c85af0552) (w 0x163c3b18c0f0272 0x35c437f85b70cb6 0x2214271800b0002 0x3c00385470012)) (q (w 0x35c460785b70cb6 0x151c004888509c6 0x16bc0c4400d800e 0x220426a824b0fde) (w 0x1f9c2a384e30dfe 0x3ca007c87f0b1e 0xedc0a48bc30006 0x81c19186bd0f66))) (q (q (w 0x42838119025e 0x267c4c286ff000a 0x16dc3348667093a 0x38c3a2400389c6) (w 0xb34058816503a6 0x40bd8bc301e6 0x4624e8985000a 0x1fec1db8d050029)) (q (w 0x1bfc607800310f6 0x19a4008800f0c2e 0x138c00688870b6e 0x21cc00488851ae2) (w 0x151c005887f0002 0x2c41524003800e 0x604053896b059a 0x265c33480110006))))) (q (q (w 0x127430585b7130a 0x35c4271800d110e 0x144398009110a 0x4003887f0a8e) (w 0x28c950016 0x0 0x0 0x0)) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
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
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2199 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2210 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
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
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2941 := (m.upC 56 1 [57, 58, 40] (by decide))
  have Z2942 := (m.upC 56 1 [57, 58, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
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
  intro h15 h55 h61 h79 h95 h96 h112 h123 h128
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u59 := (R u123 Z3018 123)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u119 := (R u127 (R u123 Z3257 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3961 u15 15) u79 79)
  have u81 := (R (R Z3962 u15 15) u79 79)
  have u32 := (R (R (R Z3966 u15 15) u79 79) u96 96)
  have u33 := (R (R Z3967 u15 15) u79 79)
  have u97 := (R (R Z3968 u15 15) u79 79)
  have u48 := (R (R (R Z3972 u15 15) u79 79) u112 112)
  have u50 := (R (R Z3973 u15 15) u79 79)
  have u114 := (R (R Z3974 u15 15) u79 79)
  have u64 := (R u63 (R u48 (R u32 Z3274 32) 48) 63)
  have good : Claims4 f s2561523 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3858,(R u1 Z8 1),(R u1 Z8 1)⟩,(R u18 Z1089 18),Z1905,Z2783⟩,⟨⟨Z332,(R (R Z3977 u15 15) u79 79),Z332,Z332⟩,(R Z1256 u17 17),Z2080,(R Z3013 u114 114)⟩,⟨Z590,(R Z1445 u96 96),Z2265,Z3397⟩,⟨Z935,Z1751,Z2525,Z3647⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3884,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1135,(R u98 Z1948 98),(R (R Z2881 u55 55) u64 64)⟩,⟨⟨Z401,Z4049,Z401,Z401⟩,(R u18 Z1297 18),(R u34 Z2119 34),Z3087⟩,⟨Z650,(R (R Z1499 u95 95) u125 125),(R (R Z2325 u111 111) u125 125),Z3493⟩,⟨Z970,Z1789,Z2647,Z3733⟩⟩,⟨⟨⟨Z194,Z3918,Z194,Z194⟩,(R u32 Z1184 32),(R (R Z2008 u111 111) u119 119),Z2932⟩,⟨⟨(R u65 Z446 65),Z4114,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1341,(R u98 Z2163 98),(R (R Z3198 u61 61) u64 64)⟩,⟨Z715,Z1534,Z2361,Z3553⟩,⟨(R u82 Z1011 82),(R u98 Z1829 98),Z2692,Z3784⟩⟩,⟨⟨⟨Z244,Z3950,Z244,Z244⟩,Z1218,Z2041,Z2969⟩,⟨⟨Z528,Z4156,Z528,Z528⟩,(R u32 Z1399 32),(R u48 Z2228 48),Z3318⟩,⟨(R u48 (R u32 Z796 32) 48),(R u32 Z1618 32),(R u48 Z2437 48),Z3613⟩,⟨Z1057,(R Z1875 u33 33),(R (R Z2750 u119 119) u125 125),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3864,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1108 82),(R u34 Z1912 34),Z2794⟩,⟨⟨Z345,Z4018,Z345,Z345⟩,Z1267,(R Z2089 u33 33),(R u127 (R u123 Z3049 123) 127)⟩,⟨Z612,(R Z1469 u61 61),Z2281,Z3427⟩,⟨(R Z940 u17 17),Z1763,Z2594,Z3680⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3896,(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1154 u55 55),Z1962,Z2898⟩,⟨⟨Z405,Z4059,Z405,Z405⟩,(R u18 Z1306 18),(R u34 Z2131 34),(R (R Z3094 u59 59) u64 64)⟩,⟨Z654,(R u32 Z1503 32),Z2329,Z3500⟩,⟨(R u18 Z981 18),(R Z1795 u97 97),Z2655,Z3741⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3929,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u32 Z1190 32),(R u48 Z2013 48),(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u65 Z452 65),Z4121,(R u65 Z452 65),(R u65 Z452 65)⟩,(R Z1363 u59 59),Z2179,Z3220⟩,⟨Z719,Z1546,Z2365,Z3572⟩,⟨Z1025,(R u98 Z1839 98),(R Z2697 u114 114),Z3791⟩⟩,⟨⟨⟨Z287,Z3957,Z287,Z287⟩,(R Z1230 u96 96),Z2053,Z2978⟩,⟨⟨Z541,Z4160,Z541,Z541⟩,Z1404,Z2233,Z3323⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),(R (R u32 Z1629 32) u64 64),(R u48 Z2450 48),Z3617⟩,⟨Z1065,Z1882,Z2755,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z3874,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1115 82),(R u34 Z1922 34),(R Z2802 u114 114)⟩,⟨⟨Z353,Z4034,Z353,Z353⟩,Z1274,Z2097,(R u127 (R u123 Z3056 123) 127)⟩,⟨Z616,Z1478,(R Z2300 u61 61),Z3446⟩,⟨Z950,(R Z1769 u33 33),(R (R Z2619 u55 55) u59 59),Z3704⟩⟩,⟨⟨⟨Z141,Z3906,Z141,Z141⟩,Z1161,(R Z1983 u55 55),(R (R Z2907 u119 119) u128 128)⟩,⟨⟨(R u1 Z420 1),Z4063,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1323 82),(R u98 Z2148 98),(R u123 Z3105 123)⟩,⟨(R Z666 u79 79),(R u32 Z1512 32),(R u48 Z2333 48),Z3525⟩,⟨(R u18 Z986 18),(R u34 Z1801 34),(R Z2670 u50 50),Z3759⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3936,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u32 Z1199 32),(R u48 Z2020 48),Z2948⟩,⟨⟨Z486,Z4128,Z486,Z486⟩,(R u123 Z1371 123),(R Z2196 u59 59),(R (R Z3225 u125 125) u128 128)⟩,⟨Z777,(R u63 (R u32 Z1557 32) 63),(R Z2381 u112 112),Z3579⟩,⟨Z1038,Z1852,Z2719,Z3800⟩⟩,⟨⟨⟨Z300,(R (R Z3963 u15 15) u79 79),Z300,Z300⟩,Z1235,(R Z2063 u112 112),Z2992⟩,⟨⟨Z548,Z4164,Z548,Z548⟩,Z1418,(R u48 Z2241 48),Z3328⟩,⟨(R u82 Z906 82),(R u34 Z1719 34),(R (R u48 Z2459 48) u64 64),Z3632⟩,⟨(R Z1074 u81 81),Z1892,Z2762,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3880,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1126,(R u98 Z1938 98),Z2872⟩,⟨⟨Z391,Z4044,Z391,Z391⟩,(R Z1286 u81 81),(R Z2114 u97 97),(R u127 (R u123 Z3063 123) 127)⟩,⟨Z637,(R (R Z1495 u95 95) u125 125),Z2311,Z3458⟩,⟨Z962,Z1779,Z2630,Z3721⟩⟩,⟨⟨⟨Z184,Z3914,Z184,Z184⟩,(R (R Z1179 u95 95) u119 119),Z1991,(R Z2911 u128 128)⟩,⟨⟨(R u65 Z434 65),Z4110,(R u65 Z434 65),(R u65 Z434 65)⟩,(R u82 Z1331 82),(R u98 Z2157 98),Z3194⟩,⟨Z671,(R u32 Z1516 32),(R u48 Z2343 48),Z3540⟩,⟨(R u82 Z1000 82),(R u34 Z1813 34),Z2679,Z3764⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z3940 u15 15) u79 79),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1211,(R u48 Z2028 48),(R Z2963 u125 125)⟩,⟨⟨(R Z506 u66 66),Z4132,(R Z506 u66 66),(R Z506 u66 66)⟩,(R Z1388 u95 95),(R u123 Z2212 123),(R Z3229 u128 128)⟩,⟨(R u48 Z792 48),(R u63 Z1571 63),(R u63 Z2394 63),Z3594⟩,⟨(R Z1046 u17 17),Z1867,(R (R Z2726 u55 55) u61 61),Z3806⟩⟩,⟨⟨⟨Z319,(R (R Z3970 u15 15) u79 79),Z319,Z319⟩,Z1245,Z2070,Z3003⟩,⟨(R Z564 u79 79),Z1436,Z2253,Z3337⟩,⟨Z917,(R u98 Z1736 98),Z2499,Z3639⟩,⟨(R u18 Z1082 18),(R Z1900 u97 97),(R Z2778 u50 50),Z3847⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z3860,(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33)⟩,(R u18 Z1094 18),(R u34 Z1906 34),Z2787⟩,⟨⟨Z333,(R (R Z3978 u15 15) u79 79),Z333,Z333⟩,(R Z1259 u17 17),Z2083,(R Z3015 u114 114)⟩,⟨Z591,(R Z1446 u96 96),Z2269,Z3417⟩,⟨Z936,Z1752,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3661⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3885,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1141,(R u98 Z1950 98),(R (R Z2883 u55 55) u64 64)⟩,⟨⟨Z402,Z4053,Z402,Z402⟩,(R u18 Z1299 18),(R u34 Z2125 34),Z3091⟩,⟨Z651,Z1500,(R (R Z2326 u111 111) u125 125),Z3495⟩,⟨(R u18 Z971 18),Z1790,Z2652,Z3735⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z3919 u15 15) u79 79),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u32 Z1187 32),(R (R Z2009 u111 111) u119 119),(R (R Z2933 u59 59) u61 61)⟩,⟨⟨(R u65 Z447 65),Z4118,(R u65 Z447 65),(R u65 Z447 65)⟩,Z1343,Z2166,(R (R Z3199 u61 61) u64 64)⟩,⟨Z716,Z1535,Z2362,Z3559⟩,⟨(R u82 Z1012 82),(R u98 Z1836 98),(R Z2694 u114 114),Z3786⟩⟩,⟨⟨⟨Z262,Z3951,Z262,Z262⟩,Z1224,Z2043,Z2971⟩,⟨⟨Z532,Z4157,Z532,Z532⟩,(R u32 Z1400 32),(R u48 Z2229 48),Z3319⟩,⟨(R u48 (R u32 Z797 32) 48),(R u32 Z1620 32),(R u48 Z2439 48),Z3614⟩,⟨Z1058,(R Z1877 u33 33),(R Z2751 u125 125),Z3817⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z3866,(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,(R u82 Z1109 82),(R u34 Z1916 34),Z2795⟩,⟨⟨(R Z347 u79 79),Z4023,(R Z347 u79 79),(R Z347 u79 79)⟩,Z1268,Z2091,(R u127 (R u123 Z3050 123) 127)⟩,⟨Z613,(R Z1470 u61 61),Z2285,Z3432⟩,⟨(R Z941 u17 17),Z1764,Z2597,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3897 u15 15) u79 79),(R u65 Z129 65),(R u65 Z129 65)⟩,(R Z1155 u55 55),Z1971,Z2901⟩,⟨⟨Z406,Z4060,Z406,Z406⟩,(R u82 Z1316 82),(R u34 Z2132 34),(R (R Z3096 u59 59) u64 64)⟩,⟨Z663,(R u32 Z1504 32),(R u48 Z2330 48),Z3517⟩,⟨(R u18 Z983 18),(R Z1796 u97 97),Z2656,Z3745⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3930,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u32 Z1191 32),(R u48 Z2016 48),(R u123 Z2940 123)⟩,⟨⟨Z455,Z4122,Z455,Z455⟩,(R Z1364 u59 59),(R Z2191 u59 59),Z3222⟩,⟨Z720,(R Z1547 u96 96),Z2374,Z3574⟩,⟨Z1027,(R u98 Z1840 98),(R Z2699 u114 114),Z3793⟩⟩,⟨⟨⟨Z288,Z3958,Z288,Z288⟩,(R Z1232 u96 96),Z2056,(R Z2989 u50 50)⟩,⟨⟨Z542,Z4161,Z542,Z542⟩,(R u32 Z1407 32),(R u48 Z2235 48),Z3324⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),(R (R u32 Z1630 32) u64 64),(R u48 Z2453 48),Z3618⟩,⟨Z1069,Z1886,Z2756,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z3875,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1119 82),(R u98 Z1932 98),(R Z2804 u114 114)⟩,⟨⟨Z379,Z4038,Z379,Z379⟩,Z1277,Z2103,(R u127 (R u123 Z3057 123) 127)⟩,⟨Z617,Z1479,(R Z2302 u61 61),Z3447⟩,⟨Z951,(R Z1770 u33 33),(R (R Z2620 u55 55) u59 59),Z3706⟩⟩,⟨⟨⟨Z172,Z3908,Z172,Z172⟩,Z1167,(R Z1984 u55 55),(R Z2908 u119 119)⟩,⟨⟨(R u1 Z421 1),Z4064,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1325 82),(R u98 Z2151 98),(R u123 Z3106 123)⟩,⟨(R Z667 u79 79),(R u32 Z1513 32),Z2339,Z3536⟩,⟨(R u82 Z997 82),(R u34 Z1802 34),(R Z2671 u50 50),Z3760⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3937,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u32 Z1200 32),Z2021,(R u123 Z2952 123)⟩,⟨⟨Z489,Z4129,Z489,Z489⟩,(R u123 Z1376 123),(R u123 Z2199 123),(R (R Z3226 u125 125) u128 128)⟩,⟨(R u32 Z789 32),(R u63 (R u32 Z1560 32) 63),(R u63 (R u48 Z2385 48) 63),Z3582⟩,⟨Z1039,Z1854,(R (R Z2721 u55 55) u61 61),Z3801⟩⟩,⟨⟨⟨Z307,(R (R Z3964 u15 15) u79 79),Z307,Z307⟩,Z1236,Z2064,Z2997⟩,⟨⟨(R Z560 u79 79),Z4165,(R Z560 u79 79),(R Z560 u79 79)⟩,Z1423,(R u48 Z2242 48),Z3331⟩,⟨(R u82 Z907 82),(R u34 Z1720 34),(R (R u48 Z2460 48) u64 64),Z3633⟩,⟨Z1076,Z1893,Z2767,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3881,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1129,(R u98 Z1942 98),Z2875⟩,⟨⟨Z395,Z4045,Z395,Z395⟩,Z1288,(R Z2115 u97 97),(R u123 Z3068 123)⟩,⟨Z638,(R (R Z1496 u95 95) u125 125),Z2320,Z3488⟩,⟨(R Z965 u81 81),Z1780,(R u123 Z2635 123),Z3722⟩⟩,⟨⟨⟨Z185,Z3915,Z185,Z185⟩,(R (R Z1180 u95 95) u119 119),Z1997,Z2912⟩,⟨⟨(R u65 Z437 65),Z4111,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1332 82),(R u98 Z2158 98),Z3195⟩,⟨Z694,Z1525,(R u48 Z2344 48),Z3542⟩,⟨(R u82 Z1007 82),(R u98 Z1826 98),Z2680,Z3765⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3944,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1212,(R u48 Z2029 48),Z2965⟩,⟨⟨(R Z510 u66 66),Z4153,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1394,(R Z2218 u111 111),(R u63 Z3246 63)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u32 Z1607 32),(R u63 Z2396 63),Z3595⟩,⟨(R Z1048 u17 17),Z1868,Z2736,Z3808⟩⟩,⟨⟨⟨(R Z322 u15 15),(R (R Z3971 u15 15) u79 79),(R Z322 u15 15),(R Z322 u15 15)⟩,Z1247,Z2074,Z3004⟩,⟨Z565,Z1440,Z2257,Z3339⟩,⟨Z922,(R u98 Z1739 98),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3641⟩,⟨(R u18 Z1083 18),(R Z1901 u97 97),(R Z2779 u50 50),Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u82 Z1103 82),(R u34 Z1910 34),Z2788⟩,⟨⟨Z336,(R (R Z3979 u15 15) u79 79),Z336,Z336⟩,(R Z1260 u17 17),(R Z2086 u33 33),(R Z3017 u114 114)⟩,⟨Z593,Z1447,(R Z2270 u112 112),Z3422⟩,⟨Z937,Z1754,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3665⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3886,(R u65 Z126 65),(R u65 Z126 65)⟩,(R Z1151 u55 55),Z1955,(R (R Z2884 u55 55) u64 64)⟩,⟨⟨Z403,Z4054,Z403,Z403⟩,(R u18 Z1302 18),(R u34 Z2126 34),(R (R Z3092 u59 59) u64 64)⟩,⟨Z652,(R u32 Z1501 32),(R Z2327 u125 125),Z3496⟩,⟨(R u18 Z972 18),Z1791,Z2653,Z3737⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3923,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1188,(R (R Z2010 u111 111) u119 119),(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u65 Z449 65),Z4119,(R u65 Z449 65),(R u65 Z449 65)⟩,Z1344,Z2170,(R (R Z3200 u61 61) u64 64)⟩,⟨Z717,Z1536,Z2363,Z3560⟩,⟨Z1021,(R u98 Z1837 98),(R Z2695 u114 114),Z3787⟩⟩,⟨⟨⟨Z275,Z3955,Z275,Z275⟩,Z1227,Z2044,Z2972⟩,⟨⟨(R Z533 u15 15),Z4158,(R Z533 u15 15),(R Z533 u15 15)⟩,(R u32 Z1401 32),(R u48 Z2230 48),Z3320⟩,⟨Z814,(R u32 Z1623 32),(R u48 Z2446 48),Z3615⟩,⟨Z1063,Z1880,(R (R Z2752 u119 119) u125 125),Z3823⟩⟩⟩,⟨⟨⟨⟨Z88,Z3868,Z88,Z88⟩,(R u82 Z1113 82),(R u34 Z1917 34),(R Z2800 u114 114)⟩,⟨⟨(R Z348 u79 79),Z4030,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1271,Z2094,(R u127 (R u123 Z3051 123) 127)⟩,⟨Z614,(R Z1471 u61 61),(R Z2297 u61 61),Z3441⟩,⟨Z948,Z1766,(R (R Z2615 u55 55) u59 59),Z3686⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3900,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1156,(R Z1979 u55 55),Z2904⟩,⟨⟨(R u1 Z415 1),Z4061,(R u1 Z415 1),(R u1 Z415 1)⟩,(R u82 Z1319 82),(R u34 Z2134 34),(R u123 Z3099 123)⟩,⟨Z664,Z1507,(R u48 Z2331 48),Z3521⟩,⟨(R u18 Z984 18),Z1799,Z2664,Z3756⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3934,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1192,Z2017,(R u123 Z2941 123)⟩,⟨⟨Z459,Z4123,Z459,Z459⟩,(R Z1366 u59 59),(R Z2193 u59 59),Z3223⟩,⟨Z721,(R Z1548 u96 96),Z2375,Z3575⟩,⟨Z1032,(R u98 Z1841 98),Z2700,Z3794⟩⟩,⟨⟨⟨(R Z296 u66 66),Z3959,(R Z296 u66 66),(R Z296 u66 66)⟩,(R Z1233 u96 96),(R Z2058 u112 112),(R Z2990 u50 50)⟩,⟨⟨Z546,Z4162,Z546,Z546⟩,(R u32 Z1412 32),(R u48 Z2236 48),Z3325⟩,⟨(R u18 Z890 18),(R (R u32 Z1631 32) u64 64),(R (R u48 Z2456 48) u64 64),Z3619⟩,⟨(R Z1070 u81 81),Z1887,Z2757,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3876,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1120 82),(R u98 Z1936 98),(R Z2805 u114 114)⟩,⟨⟨Z382,Z4039,Z382,Z382⟩,Z1280,Z2109,(R u127 (R u123 Z3061 123) 127)⟩,⟨Z618,Z1481,Z2307,Z3452⟩,⟨Z960,Z1777,(R u123 Z2628 123),Z3716⟩⟩,⟨⟨⟨Z175,Z3912,Z175,Z175⟩,(R Z1176 u95 95),Z1985,(R (R Z2909 u119 119) u128 128)⟩,⟨⟨(R u1 Z424 1),Z4108,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u82 Z1328 82),(R u98 Z2152 98),(R Z3123 u128 128)⟩,⟨(R Z668 u79 79),(R u32 Z1514 32),(R u48 Z2341 48),Z3538⟩,⟨(R u82 Z998 82),(R u34 Z1810 34),(R Z2673 u50 50),Z3762⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3938,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u32 Z1202 32),(R u48 Z2025 48),(R u123 Z2953 123)⟩,⟨⟨Z497,Z4130,Z497,Z497⟩,(R u123 Z1382 123),(R u123 Z2204 123),(R (R Z3227 u125 125) u128 128)⟩,⟨(R u48 Z790 48),(R u63 (R u32 Z1562 32) 63),(R u63 (R u48 Z2388 48) 63),Z3589⟩,⟨Z1043,Z1862,(R (R Z2722 u55 55) u61 61),Z3803⟩⟩,⟨⟨⟨Z310,(R (R Z3965 u15 15) u79 79),Z310,Z310⟩,Z1239,Z2065,Z2998⟩,⟨⟨(R Z561 u79 79),Z4166,(R Z561 u79 79),(R Z561 u79 79)⟩,Z1428,Z2247,Z3333⟩,⟨(R u82 Z910 82),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R u48 Z2461 48) u64 64),Z3635⟩,⟨(R u18 Z1077 18),Z1894,Z2768,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3882,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1130,(R u98 Z1943 98),Z2878⟩,⟨⟨Z399,Z4046,Z399,Z399⟩,(R u18 Z1290 18),(R Z2116 u97 97),Z3071⟩,⟨(R Z639 u15 15),(R (R Z1497 u95 95) u125 125),(R (R Z2323 u111 111) u125 125),Z3489⟩,⟨(R Z966 u81 81),Z1781,(R u123 Z2640 123),Z3724⟩⟩,⟨⟨⟨Z186,Z3916,Z186,Z186⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2005 u111 111) u119 119),Z2920⟩,⟨⟨(R u65 Z440 65),Z4112,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1334 82),(R u98 Z2160 98),Z3196⟩,⟨Z695,Z1532,(R u48 Z2345 48),Z3543⟩,⟨(R u82 Z1008 82),(R u98 Z1827 98),Z2690,Z3773⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3945,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1214,(R u48 Z2031 48),Z2966⟩,⟨⟨Z512,Z4154,Z512,Z512⟩,(R u32 Z1395 32),Z2223,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64)⟩,⟨(R u32 Z794 32),(R u32 Z1611 32),(R u63 Z2399 63),Z3596⟩,⟨Z1051,Z1872,(R (R Z2747 u119 119) u125 125),Z3810⟩⟩,⟨⟨⟨Z329,(R (R Z3975 u15 15) u79 79),Z329,Z329⟩,Z1248,Z2076,Z3007⟩,⟨Z581,(R Z1442 u96 96),Z2258,Z3341⟩,⟨Z926,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3642⟩,⟨(R u18 Z1087 18),(R Z1903 u97 97),Z2781,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u82 Z1107 82),(R u34 Z1911 34),Z2793⟩,⟨⟨Z342,(R (R Z3980 u15 15) u79 79),Z342,Z342⟩,Z1262,(R Z2088 u33 33),(R u127 (R u123 Z3045 123) 127)⟩,⟨Z597,Z1452,Z2276,Z3424⟩,⟨(R Z938 u17 17),Z1756,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3670⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3895,(R u65 Z127 65),(R u65 Z127 65)⟩,(R Z1153 u55 55),Z1958,Z2897⟩,⟨⟨Z404,Z4055,Z404,Z404⟩,(R u18 Z1303 18),(R u34 Z2128 34),(R (R Z3093 u59 59) u64 64)⟩,⟨Z653,(R u32 Z1502 32),(R (R Z2328 u111 111) u125 125),Z3498⟩,⟨(R u18 Z974 18),(R Z1794 u97 97),Z2654,Z3739⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3928,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1189,Z2011,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u65 Z450 65),Z4120,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1355,Z2172,(R (R Z3201 u61 61) u64 64)⟩,⟨Z718,Z1545,Z2364,Z3561⟩,⟨Z1023,(R u98 Z1838 98),(R Z2696 u114 114),Z3789⟩⟩,⟨⟨⟨Z277,Z3956,Z277,Z277⟩,(R Z1229 u96 96),Z2047,Z2977⟩,⟨⟨(R Z534 u15 15),Z4159,(R Z534 u15 15),(R Z534 u15 15)⟩,Z1403,Z2231,Z3321⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),(R (R u32 Z1628 32) u64 64),(R u48 Z2448 48),Z3616⟩,⟨Z1064,Z1881,Z2753,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3873,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1114 82),(R u34 Z1918 34),(R Z2801 u114 114)⟩,⟨⟨(R Z352 u79 79),Z4032,(R Z352 u79 79),(R Z352 u79 79)⟩,Z1273,Z2096,(R u127 (R u123 Z3055 123) 127)⟩,⟨Z615,(R Z1473 u61 61),(R Z2299 u61 61),Z3445⟩,⟨Z949,(R Z1768 u33 33),(R (R Z2616 u55 55) u59 59),Z3697⟩⟩,⟨⟨⟨Z139,Z3901,Z139,Z139⟩,Z1158,(R Z1982 u55 55),(R (R Z2906 u119 119) u128 128)⟩,⟨⟨(R u1 Z417 1),Z4062,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u82 Z1322 82),(R u98 Z2145 98),(R u123 Z3100 123)⟩,⟨(R Z665 u79 79),Z1510,(R u48 Z2332 48),Z3524⟩,⟨(R u18 Z985 18),(R u34 Z1800 34),Z2665,Z3758⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3935,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u32 Z1197 32),(R u48 Z2019 48),(R u123 Z2942 123)⟩,⟨⟨(R Z483 u2 2),Z4127,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1367 u59 59),(R Z2195 u59 59),(R (R Z3224 u125 125) u128 128)⟩,⟨Z723,(R Z1552 u96 96),(R Z2377 u112 112),Z3577⟩,⟨Z1037,Z1850,Z2706,Z3799⟩⟩,⟨⟨⟨(R Z298 u66 66),Z3960,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1234 u96 96),(R Z2059 u112 112),(R Z2991 u50 50)⟩,⟨⟨Z547,Z4163,Z547,Z547⟩,(R u32 Z1413 32),(R u48 Z2240 48),Z3327⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R (R u32 Z1632 32) u64 64),(R (R u48 Z2458 48) u64 64),Z3620⟩,⟨(R Z1072 u81 81),Z1888,Z2761,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3879,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1121 82),(R u98 Z1937 98),Z2859⟩,⟨⟨Z383,Z4040,Z383,Z383⟩,(R Z1285 u81 81),(R Z2111 u97 97),(R u127 (R u123 Z3062 123) 127)⟩,⟨Z628,Z1490,Z2309,Z3456⟩,⟨Z961,Z1778,(R u123 Z2629 123),Z3719⟩⟩,⟨⟨⟨Z176,Z3913,Z176,Z176⟩,(R (R Z1177 u95 95) u119 119),Z1988,(R (R Z2910 u119 119) u128 128)⟩,⟨⟨(R u1 Z426 1),Z4109,(R u1 Z426 1),(R u1 Z426 1)⟩,(R u82 Z1329 82),(R u98 Z2154 98),Z3177⟩,⟨(R Z670 u79 79),(R u32 Z1515 32),(R u48 Z2342 48),Z3539⟩,⟨(R u82 Z999 82),(R u34 Z1811 34),Z2678,Z3763⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3939,(R u65 Z232 65),(R u65 Z232 65)⟩,Z1205,(R u48 Z2026 48),(R u123 Z2954 123)⟩,⟨⟨Z498,Z4131,Z498,Z498⟩,(R u123 Z1387 123),(R u123 Z2210 123),(R Z3228 u125 125)⟩,⟨(R u32 Z791 32),(R u63 Z1566 63),(R u63 (R u48 Z2390 48) 63),Z3591⟩,⟨(R Z1044 u17 17),Z1866,(R (R Z2724 u55 55) u61 61),Z3805⟩⟩,⟨⟨⟨Z316,(R (R Z3969 u15 15) u79 79),Z316,Z316⟩,Z1242,Z2067,Z3001⟩,⟨⟨(R Z563 u79 79),Z4167,(R Z563 u79 79),(R Z563 u79 79)⟩,Z1430,Z2252,Z3335⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1735 98),Z2488,Z3637⟩,⟨(R u18 Z1081 18),Z1898,(R Z2776 u50 50),Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3883,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1132,(R u98 Z1944 98),(R (R Z2880 u55 55) u64 64)⟩,⟨⟨Z400,Z4048,Z400,Z400⟩,(R u18 Z1293 18),Z2117,Z3086⟩,⟨(R Z640 u15 15),(R Z1498 u125 125),(R Z2324 u111 111),Z3491⟩,⟨(R Z967 u81 81),Z1782,(R Z2643 u119 119),Z3726⟩⟩,⟨⟨⟨(R Z190 u66 66),Z3917,(R Z190 u66 66),(R Z190 u66 66)⟩,Z1182,(R Z2006 u111 111),Z2921⟩,⟨⟨(R u65 Z443 65),Z4113,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1337,(R u98 Z2161 98),Z3197⟩,⟨Z713,Z1533,Z2354,Z3546⟩,⟨(R u82 Z1009 82),(R u98 Z1828 98),Z2691,Z3774⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3949,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1215,Z2040,Z2968⟩,⟨⟨Z522,Z4155,Z522,Z522⟩,Z1398,(R u48 Z2224 48),Z3317⟩,⟨(R u48 Z795 48),(R u32 Z1617 32),(R u48 Z2436 48),Z3602⟩,⟨Z1053,(R Z1874 u33 33),(R (R Z2748 u119 119) u125 125),Z3813⟩⟩,⟨⟨⟨Z330,(R (R Z3976 u15 15) u79 79),Z330,Z330⟩,Z1251,Z2077,Z3010⟩,⟨Z588,(R Z1443 u96 96),Z2259,Z3385⟩,⟨Z934,Z1746,(R (R (R Z2513 u17 17) u33 33) u50 50),Z3644⟩,⟨(R u18 Z1088 18),(R Z1904 u97 97),Z2782,Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
