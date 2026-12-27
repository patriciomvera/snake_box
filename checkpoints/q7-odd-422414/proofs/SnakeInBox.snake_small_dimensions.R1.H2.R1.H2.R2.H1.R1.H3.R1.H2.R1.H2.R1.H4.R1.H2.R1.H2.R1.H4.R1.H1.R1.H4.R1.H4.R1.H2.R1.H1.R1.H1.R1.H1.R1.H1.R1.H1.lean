import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2332530 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 7583703085) (lf 12765570287955625001034) (lf 3178785)) (node (lf 13892706439) (lf 8389107741) (lf 15101264032) (lf 3375457)) (node (lf 7969822186296669536392) (lf 981897982156300426) (lf 68726792478797) (lf 1245208)) (node (lf 160532187676712) (lf 1744981) (lf 139104933028053) (lf 160532187676712))) (node (node (lf 13355835527) (lf 16241819827) (lf 68725987057755) (lf 3506479)) (node (lf 792721505079378060) (lf 56630687948871) (lf 1612345298024710182) (lf 3309929)) (node (lf 981870491076804746) (lf 1695823) (lf 132507057627309) (lf 1884262)) (node (lf 15436406918) (lf 48934106587207) (lf 136905574121688) (lf 15436406918))) (node (node (lf 2885902347) (lf 3825623079) (lf 121510733389981) (lf 3350935)) (node (lf 14161436819) (lf 1035945575462789254) (lf 13282196222757367775272) (lf 3359091)) (node (lf 8117414157133615939724) (lf 53331750412361) (lf 132507057856689) (lf 126458870415456)) (node (lf 1400875) (lf 1777753) (lf 139104127525053) (lf 1400875))) (node (node (lf 95118293049483) (lf 136901614182553) (lf 6510338135) (lf 3490127)) (node (lf 118207768879251) (lf 58829174317131) (lf 59930565173323) (lf 3375485)) (node (lf 53328528777233) (lf 12470512451469814947858) (lf 134156727763122) (lf 53328528777233)) (node (lf 90673421238059478307651596) (lf 119311441666201) (lf 3187075) (lf 90673421238059478307651596)))) (node (node (node (lf 9799024774) (lf 132503030800529) (lf 121510733439179) (lf 3293473)) (node (lf 26939175854089) (lf 103915929829532) (lf 194621209362531) (lf 3539297)) (node (lf 1946378259) (lf 6241755211) (lf 68726792233005) (lf 113260167282716)) (node (lf 12081004712) (lf 7852466261) (lf 1117027414004367540) (lf 12081004712))) (node (node (lf 7305658333200028598407) (lf 4094107701) (lf 53332555767837) (lf 3424567)) (node (lf 5570224147) (lf 12027736546106405347334) (lf 1044962122311188646) (lf 3441003)) (node (lf 51131384569883) (lf 12322848423588720623630) (lf 1135039063399170220) (lf 2031736)) (node (lf 7046832169) (lf 12617996333166656897046) (lf 136904768684216) (lf 7046832169))) (node (node (lf 13624254603) (lf 170428060811302) (lf 139103322218701) (lf 3227973)) (node (lf 117108525670547) (lf 7047028807) (lf 132506789404841) (lf 3506547)) (node (lf 10805797007) (lf 62127843434513) (lf 16175136944) (lf 138553498501216)) (node (lf 352267) (lf 53332287348761) (lf 139104060407996) (lf 352267))) (node (node (lf 918828892453707914) (lf 4094058523) (lf 6376054863) (lf 3424599)) (node (lf 14429642899) (lf 12175328513094859710474) (lf 1630362445917274154) (lf 3383707)) (node (lf 10805813393) (lf 118211795902611) (lf 66528306159701) (lf 10805813393)) (node (lf 12685025453) (lf 136903762026649) (lf 3326211) (lf 12685025453)))) (node (node (node (lf 2617434119) (lf 434227) (lf 120960977617098) (lf 3260709)) (node (lf 44533509529617) (lf 178126521466952) (lf 16242229475) (lf 3342691)) (node (lf 6107127819) (lf 7315628109) (lf 139104396091627) (lf 128653330300956)) (node (lf 6912548903) (lf 16443416787) (lf 66528306077785) (lf 6912548903))) (node (node (lf 110511187435657) (lf 12685058227) (lf 105181121517887267174711324) (lf 3277113)) (node (lf 10403094675) (lf 127008023060679) (lf 66528037642343) (lf 3178861)) (node (lf 121506840682651) (lf 13893189830) (lf 62129722695729) (lf 126457662455886)) (node (lf 11342766217) (lf 119311441748119) (lf 68727329366077) (lf 11342766217))) (node (node (lf 11476885643) (lf 1515577) (lf 139103053652125) (lf 3162439)) (node (lf 954862087250813074) (lf 14564270279) (lf 136905372803273) (lf 3309941)) (node (lf 10403111055) (lf 62128917192777) (lf 63228563054643) (lf 131957099724906)) (node (lf 11544125578) (lf 66526963769369) (lf 25636634718) (lf 11544125578))) (node (node (lf 5301723147) (lf 172627352502298) (lf 106390194929471084095537232) (lf 3359067)) (node (lf 31338296188951) (lf 113813212455051) (lf 129758144512202) (lf 3506559)) (node (lf 15100813457) (lf 133605361377491) (lf 13724918087124272185396) (lf 15100813457)) (node (lf 15906349229) (lf 136903761928345) (lf 3482023) (lf 15906349229)))) (node (node (node (lf 11208302727) (lf 942131) (lf 120410617757850) (lf 3359023)) (node (lf 97317584773261) (lf 14228750536) (lf 56631493189671) (lf 3457383)) (node (lf 14698127515) (lf 15906611405) (lf 139104127639725) (lf 1687630)) (node (lf 6912532487) (lf 14564368533) (lf 13872528070710125068344) (lf 6912532487))) (node (node (lf 1138699) (lf 12416622741) (lf 123709890977949) (lf 3473723)) (node (lf 12013723795) (lf 127007486173319) (lf 66527500754985) (lf 3285391)) (node (lf 121508719730837) (lf 113813011087502) (lf 13577380161132188991536) (lf 131955757547606)) (node (lf 15637815465) (lf 972895731106496662) (lf 14020102025498824900668) (lf 15637815465))) (node (node (lf 42333143965709) (lf 8120639529) (lf 9298167940976811278492) (lf 3359055)) (node (lf 5838675991) (lf 14564270217) (lf 1080992019110232232) (lf 3424633)) (node (lf 87971266216078) (lf 63227623530515) (lf 1666395090623021106) (lf 138554572243056)) (node (lf 7315234859) (lf 123709622509769) (lf 8658034801) (lf 7315234859))) (node (node (lf 113809185431691) (lf 4094074909) (lf 123709890961569) (lf 3490139)) (node (lf 101715631349911) (lf 129207314800843) (lf 1941613) (lf 119856431841296)) (node (lf 123705863905425) (lf 1089990970954121427) (lf 136905641320661) (lf 123705863905425)) (node (lf 166029477363726) (lf 9150593986187708924056) (lf 3211535) (lf 166029477363726))))) (node (node (node (node (lf 1138823) (lf 7583703081) (lf 12765570287955625000986) (lf 3211553)) (node (lf 927820697673220230) (lf 11658900734476825231388) (lf 1859683) (lf 3440993)) (node (lf 7969822190145161576584) (lf 1053955576194228362) (lf 68726792478765) (lf 113259898847256)) (node (lf 1417385) (lf 6241820755) (lf 139104933028021) (lf 1417385))) (node (node (lf 11208417415) (lf 1482805) (lf 53332555816989) (lf 3522863)) (node (lf 792721505079378056) (lf 47834057990151) (lf 128108608643271) (lf 3342697)) (node (lf 1286173) (lf 44535523139655) (lf 139104127393965) (lf 1917034)) (node (lf 3825541159) (lf 48934106587159) (lf 136905574121656) (lf 3825541159))) (node (node (lf 5033385995) (lf 3825623063) (lf 139103053766813) (lf 3547567)) (node (lf 7748434236364146507923) (lf 1646665) (lf 13282196226605859799080) (lf 3391859)) (node (lf 8117414155484147122316) (lf 44535523123217) (lf 16175169768) (lf 128657893703776)) (node (lf 368683) (lf 53332287348821) (lf 139104597410012) (lf 368683))) (node (node (lf 95118293082253) (lf 101716906541208) (lf 6510338127) (lf 3539279)) (node (lf 10268893319) (lf 58829979623499) (lf 59930564976683) (lf 3391869)) (node (lf 53328528744465) (lf 12470512453668838203410) (lf 133605831098546) (lf 53328528744465)) (node (lf 11879686315) (lf 136903762043033) (lf 3195139) (lf 11879686315)))) (node (node (node (lf 1543626759) (lf 97318323159184) (lf 121510733439131) (lf 3178789)) (node (lf 26940249612303) (lf 138551150149804) (lf 194621209395299) (lf 3162467)) (node (lf 1946378251) (lf 7315497035) (lf 13429734148749316948012) (lf 119857237147676)) (node (lf 1368103) (lf 7852499029) (lf 1135041812513849524) (lf 1368103))) (node (node (lf 84122371432583) (lf 7852204085) (lf 68725987057741) (lf 3473719)) (node (lf 3422773267) (lf 118211393167559) (lf 127558852591782) (lf 3457387)) (node (lf 51131384602653) (lf 12322848423588720590862) (lf 1974385) (lf 2064508)) (node (lf 7046897705) (lf 12617996333166656798742) (lf 1121530463204868280) (lf 7046897705))) (node (node (lf 10403045515) (lf 170428060811286) (lf 123709890863261) (lf 3260741)) (node (lf 99516339658901) (lf 5973352521) (lf 136904835915977) (lf 3539315)) (node (lf 1319067) (lf 62128917192781) (lf 132506990739632) (lf 128658296356966)) (node (lf 876587) (lf 66526426882073) (lf 1139544861982818492) (lf 876587))) (node (node (lf 1171471) (lf 4093992987) (lf 1843297) (lf 3473751)) (node (lf 14429642887) (lf 12175328519691929477130) (lf 1630361895557480490) (lf 3408255)) (node (lf 15100813469) (lf 133605361361107) (lf 66528306159669) (lf 15100813469)) (node (lf 11879686285) (lf 136904298930377) (lf 3350935) (lf 11879686285)))) (node (node (node (lf 4764917767) (lf 7717953587) (lf 990912328639266970) (lf 3309861)) (node (lf 97316511015053) (lf 1679561) (lf 16242262243) (lf 3359079)) (node (lf 10404368996933625331722) (lf 14832738507) (lf 132507057873101) (lf 131951865233436)) (node (lf 319495) (lf 14295916693) (lf 66528306077753) (lf 319495))) (node (node (lf 900812294115631238) (lf 12148170901) (lf 123709890978005) (lf 3359035)) (node (lf 12013707411) (lf 118210990497927) (lf 62129454243913) (lf 3244397)) (node (lf 86322065875085) (lf 113813011087502) (lf 62129722499121) (lf 131955220676686)) (node (lf 15637749927) (lf 119311441649815) (lf 68727329235005) (lf 15637749927))) (node (node (lf 13624369291) (lf 3825639449) (lf 9298167940976811344076) (lf 3162443)) (node (lf 954862087519248530) (lf 15638012103) (lf 136905372803241) (lf 3342709)) (node (lf 1269911) (lf 62128917192721) (lf 1666395641519816786) (lf 136355146301546)) (node (lf 128654404575370) (lf 123709622509781) (lf 8658067577) (lf 128654404575370))) (node (node (lf 5301723143) (lf 172627352436762) (lf 106390194929471084095537184) (lf 3391835)) (node (lf 48932092846103) (lf 129207314784459) (lf 129758144512170) (lf 3539327)) (node (lf 88521223381137) (lf 120410953375891) (lf 13724936101522781667380) (lf 88521223381137)) (node (lf 15906218125) (lf 9150593986187843240136) (lf 3514795) (lf 15906218125)))) (node (node (node (lf 13355786375) (lf 7717937171) (lf 1810525) (lf 3408175)) (node (lf 6493974569610265067656) (lf 1630279) (lf 1612345848116297798) (lf 3506535)) (node (lf 120407060603019) (lf 14832738445) (lf 130307900154029) (lf 1753174)) (node (lf 127004935774343) (lf 16443482325) (lf 13872528070709319761976) (lf 127004935774343))) (node (node (lf 1812062219) (lf 16443187381) (lf 139103053766869) (lf 3506491)) (node (lf 14161207443) (lf 127008023044231) (lf 66528037642313) (lf 3375473)) (node (lf 6936696433977169445004) (lf 53331750412365) (lf 13577312604388730732592) (lf 123159932829786)) (node (lf 12416524425) (lf 118761685926038) (lf 14020102025498824769596) (lf 12416524425))) (node (node (lf 86321394720907) (lf 8120639513) (lf 9298154428528259072156) (lf 3408207)) (node (lf 5838659603) (lf 15638012041) (lf 1117020816129196200) (lf 3449251)) (node (lf 1318945) (lf 63228026216531) (lf 134706483716307) (lf 1318945)) (node (lf 4094042157) (lf 136904298930391) (lf 8658034785) (lf 4094042157))) (node (node (lf 9731956871) (lf 8389107765) (lf 15101296856) (lf 3539291)) (node (lf 6789122479188201341064) (lf 120410416439435) (lf 68727060930667) (lf 123154966773776)) (node (lf 1008894837687255184) (lf 981902380739747986) (lf 136905641320629) (lf 1008894837687255184)) (node (lf 166029477330958) (lf 1794139) (lf 3375385) (lf 166029477330958))))) (node (node (node (node (lf 1204359) (lf 7583703057) (lf 12765570287955624935450) (lf 3244321)) (node (lf 1187857) (lf 139100905971869) (lf 63229100089443) (lf 3490145)) (node (lf 7969822190145161560200) (lf 1053962173263995018) (lf 68727060930637) (lf 131951596797976)) (node (lf 1482921) (lf 7852433491) (lf 139104664330421) (lf 1482921))) (node (node (lf 13355901063) (lf 4094074931) (lf 68725718605853) (lf 3359031)) (node (lf 1204243) (lf 56630151012359) (lf 127558852821190) (lf 3359083)) (node (lf 33537319477275) (lf 43435743043599) (lf 1080994218401956012) (lf 1966192)) (node (lf 7046766631) (lf 48934106488855) (lf 136905573990584) (lf 7046766631))) (node (node (lf 9597722763) (lf 3825524759) (lf 139103322218709) (lf 3178821)) (node (lf 86321931657363) (lf 5436416071) (lf 136905372803303) (lf 3424627)) (node (lf 8117414157133615890572) (lf 62128917192783) (lf 132506990739632) (lf 131956428636256)) (node (lf 7181017131) (lf 53332287348809) (lf 139104597409980) (lf 7181017131))) (node (node (lf 112710479126669) (lf 136351858458792) (lf 6376087639) (lf 3162451)) (node (lf 14429659287) (lf 58829979639883) (lf 1630362445917470794) (lf 3416479)) (node (lf 1297054836503805968) (lf 120410953392339) (lf 2007157) (lf 1297054836503805968)) (node (lf 12684992683) (lf 136904298930389) (lf 3260675) (lf 12684992683)))) (node (node (node (lf 2617368583) (lf 131953275011240) (lf 121510733373595) (lf 3195173)) (node (lf 44532435656719) (lf 630857) (lf 133606435250403) (lf 3260771)) (node (lf 6107144219) (lf 6241787981) (lf 13429788191944845393964) (lf 123155772080156)) (node (lf 335911) (lf 14564368595) (lf 1135043461982617780) (lf 335911))) (node (node (lf 92918464454791) (lf 7852236853) (lf 68725987057693) (lf 3522871)) (node (lf 5570256915) (lf 127007486189767) (lf 127008761233574) (lf 3506539)) (node (lf 85837127663781805736280076) (lf 12322848423038629232654) (lf 70926084186217) (lf 119860592590926)) (node (lf 11879653543) (lf 12617996332616565440534) (lf 2072701) (lf 11879653543))) (node (node (lf 11476787339) (lf 170428060712982) (lf 139103322218653) (lf 3293509)) (node (lf 117108525703317) (lf 7047094345) (lf 136904835915945) (lf 3178869)) (node (lf 1319063) (lf 53331750395921) (lf 1990771) (lf 131956831289446)) (node (lf 7181000715) (lf 66526963769429) (lf 1139544861982818492) (lf 7181000715))) (node (node (lf 1140973575) (lf 3422904347) (lf 53332555735073) (lf 3490135)) (node (lf 963853893275631750) (lf 120410416455883) (lf 130307900334283) (lf 3441023)) (node (lf 10805780625) (lf 120410819158163) (lf 68727597867093) (lf 10805780625)) (node (lf 15906250925) (lf 123709622395033) (lf 3416479) (lf 15906250925)))) (node (node (node (lf 4765048839) (lf 63225475784723) (lf 120960977617050) (lf 3326245)) (node (lf 97316511015049) (lf 1745097) (lf 1892455) (lf 3408231)) (node (lf 10537361555) (lf 15906480331) (lf 132507057873069) (lf 136349911810076)) (node (lf 843815) (lf 14832836821) (lf 13872528070710125199448) (lf 843815))) (node (node (lf 900812294652502150) (lf 16443154611) (lf 123709890977997) (lf 3391803)) (node (lf 14161191059) (lf 127008023109831) (lf 62129454243881) (lf 3309933)) (node (lf 103914386186389) (lf 13893189774) (lf 62129454063665) (lf 136353267253326)) (node (lf 12416589993) (lf 118211661586583) (lf 68726792364093) (lf 12416589993))) (node (node (lf 13624500363) (lf 8120639541) (lf 8265136760400524181660) (lf 3244363)) (node (lf 1237015) (lf 13490512009) (lf 132506789159081) (lf 3252619)) (node (lf 1269903) (lf 1728595) (lf 1666395641519816754) (lf 138554169589866)) (node (lf 1417261) (lf 136903762043093) (lf 8658067569) (lf 1417261))) (node (node (lf 9961593089371192508422) (lf 172626681348122) (lf 106390194929471084095471648) (lf 3440987)) (node (lf 48932092911641) (lf 120410282221707) (lf 129758144315562) (lf 1179664)) (node (lf 123705863938201) (lf 133605092909203) (lf 13724936103172250435636) (lf 123705863938201)) (node (lf 2886000655) (lf 8265118743802991411352) (lf 3547567) (lf 2886000655)))) (node (node (node (lf 10134610055) (lf 133602810945683) (lf 53332555817045) (lf 3440943)) (node (lf 720655664502898824) (lf 47834058006599) (lf 1612345848116297766) (lf 3539303)) (node (lf 14698111123) (lf 15906480269) (lf 139104396091597) (lf 1785946)) (node (lf 11275657350) (lf 16443416725) (lf 136905641238745) (lf 11275657350))) (node (node (lf 2885804043) (lf 12685058197) (lf 121510733455517) (lf 3522875)) (node (lf 12013756563) (lf 963883583378350214) (lf 66528037642281) (lf 3457393)) (node (lf 8117288054694580748428) (lf 62127843434573) (lf 13577380161132188794928) (lf 131956025983066)) (node (lf 15637881001) (lf 118761685827734) (lf 14020102025498287898684) (lf 15637881001))) (node (node (lf 95117487743115) (lf 11511308765289616048152) (lf 9298167940976408625308) (lf 3440975)) (node (lf 5838659591) (lf 1044953874296258696) (lf 1117024664621220008) (lf 3187075)) (node (lf 18143888220177) (lf 63227757748243) (lf 134156727894226) (lf 18143888220177)) (node (lf 7315267629) (lf 123709622509721) (lf 8657969249) (lf 7315267629))) (node (node (lf 13892722831) (lf 4094009373) (lf 123709823844512) (lf 3244381)) (node (lf 7969714099905612644488) (lf 129206509461643) (lf 62129722712141) (lf 131951059927056)) (node (lf 368681) (lf 1089988771796639890) (lf 139104664576213) (lf 368681)) (node (lf 166029074677774) (lf 51133398278171) (lf 3277083) (lf 166029074677774))))) (node (node (node (node (lf 1204363) (lf 132503030833297) (lf 12765570287405265141786) (lf 3277089)) (node (lf 44531361898509) (lf 139100905906333) (lf 194620672491619) (lf 3514795)) (node (lf 1269787) (lf 1679437) (lf 68727060930605) (lf 1277980)) (node (lf 1482925) (lf 6241853525) (lf 1135043461982863540) (lf 1482925))) (node (node (lf 13356032135) (lf 7852171315) (lf 68725987057749) (lf 3408183)) (node (lf 3422740499) (lf 56630687883271) (lf 127558852821158) (lf 3391851)) (node (lf 51129505521691) (lf 12322848423588720623686) (lf 1135037413930401964) (lf 1982578)) (node (lf 3825606697) (lf 12617996333166656897094) (lf 1121530463204868280) (lf 3825606697))) (node (node (lf 10403029131) (lf 3422871575) (lf 123709890928797) (lf 3195205)) (node (lf 99516339626131) (lf 5973286983) (lf 132506789404873) (lf 3473779)) (node (lf 10805797015) (lf 53331750412305) (lf 16175169712) (lf 136354475212896)) (node (lf 7181017131) (lf 66526963769431) (lf 139104597278908) (lf 7181017131))) (node (node (lf 112711552966797) (lf 4094058539) (lf 6376087631) (lf 3408215)) (node (lf 118207768879239) (lf 58829979607051) (lf 1630362445917470762) (lf 3359103)) (node (lf 10805813401) (lf 133605092925651) (lf 68727597867123) (lf 10805813401)) (node (lf 15906218155) (lf 123709622493337) (lf 3293443) (lf 15906218155)))) (node (node (node (lf 4764852231) (lf 1466419) (lf 120410684874907) (lf 3227941)) (node (lf 44533509398543) (lf 696393) (lf 15705358563) (lf 3309923)) (node (lf 6107127827) (lf 7315529805) (lf 13429788193594314162220) (lf 126454307012636)) (node (lf 6912548903) (lf 14832804051) (lf 2039929) (lf 6912548903))) (node (node (lf 92919001391241) (lf 12416622771) (lf 68725718556701) (lf 3211577)) (node (lf 10134659219) (lf 113812943986823) (lf 1908841) (lf 3539307)) (node (lf 103914654638235) (lf 113813078204559) (lf 62129722695761) (lf 123159127523406)) (node (lf 12416524455) (lf 119311441748167) (lf 68727329366109) (lf 12416524455))) (node (node (lf 13624270987) (lf 170427658059798) (lf 139103053717661) (lf 3342661)) (node (lf 810733705035423890) (lf 7047159881) (lf 128108608430249) (lf 3277173)) (node (lf 1319055) (lf 62127843418129) (lf 64329148424243) (lf 138553901154406)) (node (lf 7181000715) (lf 66526963769417) (lf 1056863) (lf 7181000715))) (node (node (lf 5301739535) (lf 172627352502314) (lf 53332287299617) (lf 3539287)) (node (lf 1253401) (lf 129206509478091) (lf 130307900137643) (lf 3473791)) (node (lf 15100813465) (lf 133604958691475) (lf 68727597867061) (lf 15100813465)) (node (lf 12684992653) (lf 136904298930329) (lf 3449251) (lf 12684992653)))) (node (node (node (lf 10134560903) (lf 417811) (lf 120960977551514) (lf 3457325)) (node (lf 97317584773263) (lf 1745101) (lf 57731273482279) (lf 3424615)) (node (lf 10537361547) (lf 13758980237) (lf 139104127639757) (lf 138548935098396)) (node (lf 6912532487) (lf 16443449557) (lf 13872528070710125199416) (lf 6912532487))) (node (node (lf 900812294652559497) (lf 12685090997) (lf 139103322218715) (lf 3440955)) (node (lf 10403111059) (lf 118211393151111) (lf 66527500755017) (lf 3342701)) (node (lf 121506572230797) (lf 13893157006) (lf 13577380161132188991568) (lf 138552290541646)) (node (lf 11879653513) (lf 118761685926086) (lf 14020102025498824900700) (lf 11879653513))) (node (node (lf 7453250302387237781643) (lf 3825541145) (lf 9298167940976811344028) (lf 3342667)) (node (lf 47830433718291) (lf 15638143177) (lf 136904835670185) (lf 3375481)) (node (lf 1237135) (lf 63228026200147) (lf 1666395641519685682) (lf 136355548954736)) (node (lf 4094009387) (lf 119311441764505) (lf 8658067553) (lf 4094009387))) (node (node (lf 9731956875) (lf 1548349) (lf 106390194929471083827036192) (lf 3473755)) (node (lf 84628054252200188107210760) (lf 129206375243915) (lf 129207784521898) (lf 113259361976336)) (node (lf 123705863938193) (lf 133605361344659) (lf 139104933028083) (lf 123705863938193)) (node (lf 166029477363750) (lf 9150562459341049888920) (lf 3383707) (lf 166029477363750)))) (node (node (node (lf 11208351879) (lf 12081062034) (lf 53332555817037) (lf 3457327)) (node (lf 792713258540826760) (lf 56630151028807) (lf 1612345848116068390) (lf 3211625)) (node (lf 14698111115) (lf 1062970472097464460) (lf 139104396091565) (lf 1835104)) (node (lf 15436415143) (lf 9003002018649834406036) (lf 136905641238713) (lf 15436415143))) (node (node (lf 5033287691) (lf 16443220149) (lf 139103053766861) (lf 3309885)) (node (lf 14161240211) (lf 1035941177416278150) (lf 13282160193960348811304) (lf 3482023)) (node (lf 8117414157133615939732) (lf 44535523155985) (lf 13577380161131920359472) (lf 138553095848026)) (node (lf 15637749897) (lf 118211594469526) (lf 139104664527069) (lf 15637749897))) (node (node (lf 112709673787531) (lf 136901614280857) (lf 6510338139) (lf 3457359)) (node (lf 10268893331) (lf 1663051) (lf 1925227) (lf 3219847)) (node (lf 53328528777241) (lf 63228026183699) (lf 134156727894194) (lf 53328528777241)) (node (lf 7315365933) (lf 136903762043081) (lf 3162371) (lf 7315365933))) (node (node (lf 13892706443) (lf 8389107757) (lf 15101296800) (lf 3318163)) (node (lf 7969822190145161576596) (lf 129207314768011) (lf 62129722712109) (lf 136349106503696)) (node (lf 434217) (lf 1089990970819895442) (lf 139104664576181) (lf 434217)) (node (lf 1450033) (lf 51133398212635) (lf 3522845) (lf 1450033))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1bd23adc371076d 0x118c193475d840a 0xa6c1db475f868a 0x1d8e36d861c8ec3) (w 0x1d5c3a283d10e09 0x1d9636d86d88e0b 0xa623b3c48d0949 0x1b6c341476987c2)) (q (w 0x12c42ca46838db2 0x17dc37385d08db3 0x1db637486d68ed7 0x1a04373c6e90dcd) (w 0x1dc623b876f8ba2 0x1a623b9c6e90c65 0x1b9c36b47758be2 0x18923bbc5d10dcf))) (q (q (w 0xbe4208476d8eda 0x1dee0d984dc8ef3 0x223bec01d066d 0xaac15b829905e2) (w 0x192436a86b28eff 0x7da286c2910a1a 0x1bc42e84781832a 0x241bb83048de3)) (q (w 0x39e07383bc8f07 0x16e23c2c1cb03f1 0x1e1e2e9856f04f6 0x1e2610184bd0a71) (w 0x17123c5c22f043d 0x1caa3c6c1e503ce 0x1e3e38e871f086e 0x15823c8c5110a85)))) (q (q (q (w 0xfb424047938aee 0x1e5e26885a08f2b 0x197a342c6870d09 0x1a1c330465f8d7e) (w 0x19c2310c6210cc3 0x1e6634086718dd2 0x18d22f9c5f30c75 0x17cc33c463b8dca)) (q (w 0xa442f5864e8be7 0xad4198479b8c2a 0x1bb637685d08f3b 0xf9c14c844908fd) (w 0xa623cfc48107da 0x1c623d0c449088a 0xbb420b47a385f6 0xf5c3b447a5887e))) (q (q (w 0x1e9e2f8861e8ed3 0x1ea638f84610e35 0x4743d5c11f0011 0x1ebe37486248f5b) (w 0x19a23d8c43708fd 0x1afc37746698db6 0x7ec30fc5d10c3e 0x188e2fa86228f67)) (q (w 0x19723dac66f03f6 0x10fc14c47b78cd2 0x1eee37286e28f73 0x60431786df0c19) (w 0x1ef632282908c5f 0x17ae0c085eb0c29 0x105230ac2fb082d 0x15dc2d247bf8176))))) (q (q (q (q (w 0x1f0e1da83388f83 0x1f1638c807f0011 0x93c138863b0c4d 0x1f262bb855e8f8f) (w 0x19623e5c48d09e5 0x1b9433946598dd2 0x100c3e6c6670ce7 0x1f462e987288f9f)) (q (w 0x1f4e26887a108f5 0x13143ac47d58b52 0x1a5c24f47598e9e 0x1f662bb85a08faf) (w 0x1f5a3edc5d90e51 0x176c39447d78bde 0x1dd433547dd8e3e 0x1d8e3b186288fbf))) (q (q (w 0xa623f0c24d03f6 0x1f8e23f83310626 0x10423f2c6db0cb9 0x12c424f47e785f6) (w 0x114414381428fd3 0x1fb629085428fd7 0x1fbe1eb83690775 0x1fc60d681b30a91)) (q (w 0x1af23f9c2d70a91 0x109439d47f58be2 0x13d23a4c70d0e92 0x1a923fbc1e503e2) (w 0xae419b46e98dd2 0xa040e582728ff3 0x1ff61aa84188ff7 0x18dc3ffc6db0d89)))) (q (q (q (w 0x200627c85448c6f 0xcda401c1bd0a91 0x61c1324805856e 0x6d410542658306) (w 0x202615b8028900f 0x22405c6d70b35 0x1b82406c0eb01d2 0x1d8c12447af8f5e)) (q (w 0x203e10c81cb03fa 0x182c408c6dd0bbd 0x734409c1810002 0xf442cc41c5838a) (w 0x205637286c2839b 0x1a5240bc1cb03f9 0x2361c6c30dca 0x155a2efc5e10bbe))) (q (q (w 0x2240fe45e18ace 0x17bc2fd861d01ee 0x93431286290bee 0x22606c825b0796) (w 0x93207bc6e50c35 0x1340e845ef832a 0x17d62fa863c8bf7 0x73230dc48309e1)) (q (w 0x65425041cd84b6 0x18f63b986e08c53 0x13da40cc5f10c55 0xce240dc05100a6) (w 0x13c27b481d85f2 0x12c4405481f809a 0x2086258859a9017 0x170a411c51109e5)))))) (q (q (q (q (q (w 0x9dc2e348258aca 0x14442e148278aca 0x1ee621d87b89053 0xe5c2c4482b8822) (w 0x20be0ca880e905b 0x106c418c5650b8d 0x20d635f86aa9067 0x8fc2e148378c72)) (q (w 0x206434c48398b92 0x206610c82708d33 0x9ca41dc1cb09d1 0x170a41bc4e9106e) (w 0x1b94353483d89f2 0x22420c627107f 0x1aa2421c0e301be 0x1394362c6c50db6))) (q (q (w 0x17d413748458aa6 0x21262638542908f 0x1a9a254c18b0951 0x13ac0fc80f781ee) (w 0x212e0ca82488d4f 0x1992426c39b0b91 0x1662332c6450dba 0x1b74329484f8aca)) (q (w 0x20862e788208ca7 0x1eaa428c4fb0b79 0x214e2088417017e 0x10d414c82ad0341) (w 0x1ea401388530866 0x1c74234871905f2 0xbe4198871b08ca 0x119438e84690e32)))) (q (q (q (w 0xcc438c48558e36 0x168242bc71b08d2 0x150c3924859895e 0x21760a7848090b7) (w 0x10cc21a829905a2 0x215c01387ad082e 0x1ea438d84650e3a 0x1c6c2348719066a)) (q (w 0x218612d872890bf 0xa0427c85c90e55 0x218e13984e904ee 0x11a438c8027066d) (w 0xab425248658e36 0x1e0c1b684930532 0xdb617d800905da 0xa643c1c2ad066d))) (q (q (w 0x6cc1b684150866 0x1eb4176819d0342 0x217c42a87a910ca 0x119438e84690e32) (w 0x1d74353436d8e36 0x72c25287250906 0x6840ce81b30fe2 0x1ac040807d065e)) (q (w 0x1c6c234871906da 0x217c16f88550e46 0xaac1e9829886db 0xef2353c3bf0776) (w 0x11ea42ac3d90556 0x1a9c14c838d071e 0xdc420c46a790aa 0x219627d853c90bf))))) (q (q (q (q (w 0x1a5a433c4790775 0xad419c46db8db6 0x21ae21a841690d3 0xa62025c04b0669) (w 0xa04383486d886a 0x21c615a81a090df 0x21ce0118027077d 0x106243ac3950531)) (q (w 0x21de38e88730f5a 0x21e61b6879d0341 0x21ee00f80270665 0x119c43b487990f2) (w 0x21de1b688790e32 0x1f1243cc2ab0661 0xce23e2c7190102 0x9c1de487d90e2))) (q (q (w 0x1c643e2887d0046 0xda41e9871d08ce 0x21f643b836d06ca 0x1c643ce887b0341) (w 0x6c416e487b86da 0x6840ce82b10366 0x214c21a829907b2 0x21ec233871d10fa)) (q (w 0x171c395487f86da 0x9c42b2856704ee 0x17b436b86350b32 0x92431286270bee) (w 0x10d420b81070432 0x1c04394829904b6 0xf041ee83db07b2 0x1c9c43e818b0b9e)))) (q (q (q (w 0x21ec233871d06e2 0x9c1de836d10ee 0x17b61b6887f0046 0xdcc312c7c50669) (w 0x117c231871d0e32 0xdb443b85ed0e3e 0x9c438836c8bdb 0x219e43384148c6b)) (q (w 0xd9400482f50531 0x684158886706e6 0x21c601387ad02b2 0x15942b385a10e51) (w 0xa64219841490ef 0x203417a81a10562 0x1c743d68871076a 0x1c6423184670e3e))) (q (q (w 0x9c2f6836d0c6a 0x21c601381a08c6b 0xa6443dc3130829 0x21c415883bb07a6) (w 0x1c74406811d06e6 0x2423184670e3e 0x18d4197804f0e32 0x18d62f6836d004e)) (q (w 0x21c61b980e9077d 0x129243ec63506da 0xda414c82ef0926 0x6741df81b306ea) (w 0x1c742338719101a 0x13c004863510fa 0x215243fc36d0bda 0x117c180871f101a))))))) (q (q (q (q (q (q (w 0xa4c2f6836d07f6 0x2204438871c9103 0x2431a836d10fe 0x6860d085ed009e) (w 0x119c438c3370e31 0x68431a887d0e3a 0x102423d487d8012 0x1c7c1ec8635076e)) (q (w 0x119c38e836d08c6 0x68431a88710bda 0x118c3d1871c90e3 0x18d419b47a388be) (w 0xeda0d0c1a110ff 0xbd414c836507a6 0x18d41b684670e3a 0x21f43d1871f10e2))) (q (q (w 0x68438c48718bda 0x7c43f41a190e2 0x1bc40748718342 0x96c17986f50e46) (w 0x1c0414c872902e2 0xf641ed81590e4e 0xd94207837107ba 0xdb40c58873077a)) (q (w 0x8c00f86350bda 0x1c74231871f0342 0x686438871908ce 0x166c41084af10b5) (w 0x218a1b6c5f70dae 0x136a2f6c6330d4a 0x18ce2a185470372 0x13a427c84fb0e4a)))) (q (q (q (w 0x9cc31c85f10d56 0x52c23f45f18502 0x117c352c71f0c6b 0x1c72407c2ed0e3a) (w 0xbbc179871908ce 0xf4c1ec82989043 0x1c7c38d83bb10b7 0xc042318469081e)) (q (w 0x1c7a431c0530e32 0x119422f871b0d4e 0x208443182f90e3a 0x1c6423186a490c7) (w 0x1a96189880f0626 0x1ea41df82b70f59 0xc14207840d0c6a 0x218c02986a50606))) (q (q (w 0x103e15b83be881b 0x1c82352c16b08fd 0x1c8c249882f095a 0x1ca414c825b1042) (w 0x11ec1ed83d9075e 0xd94204806f0e4e 0x1bd4380886706e2 0x1c6c0ac817102de)) (q (w 0x119c234871f0e3a 0x203e20681a108c6 0x241de82d91011 0xd941b9877f0532) (w 0x10523bfc2ed05f6 0xb44404c299072a 0x6843bf83bf0776 0x203c38c82ed081a))))) (q (q (q (q (w 0x9343b181f68eff 0x22606c825b0112 0x159412687af0b75 0x1ca42d485a104a2) (w 0xb4c39081950112 0xa641408337055a 0x106c219878f08f2 0x56c23083fb0b9e)) (q (w 0xfac14c476381b2 0x208616882988f5f 0x105419b847b071a 0x1bd438081cb0ec6) (w 0x5ac0b8816f0e0e 0x1dfc38d87a902b2 0x103417c82ed0e46 0x213a3b1c80f0e32))) (q (q (w 0x1cac2fb85c30dae 0x1ca42f885ed04b6 0xf041ed82b50396 0x43423d83370e46) (w 0x1c04189831505de 0x5ac0b786a70e0e 0x1c6c38f885502b2 0x1d8c38e846508be)) (q (w 0x173c206880f0e32 0x53c3f1440d85be 0x10341978293052e 0x1c74232871b0d4e) (w 0xee642d83b88bdb 0x2222f8c85d0819 0x12ac39081cb032a 0xfac380872902ba)))) (q (q (q (w 0x1bd42f882d707da 0xa641dc871b00fa 0x102421c84330e0e 0xbb4206832f0342) (w 0x2262f682f90e46 0x2240d0c14f08fd 0xdcc3e24089881a 0xefc1dcc45f0e3a)) (q (w 0xcbc04487a90e3e 0x682044c40d0642 0x1c7c20683bf0812 0x1c6c233871d08c6) (w 0x686044871908d2 0xdcc1dd887b10b5 0x68401087ad0012 0x118c38f840d009e))) (q (q (w 0x11a438d84670e3a 0xef2044c0890e32 0x52c20b41a190b6 0x103623f8089065f) (w 0xce22f6c4f50e45 0x118c1b987190f8a 0x10343d4871f077e 0x22419843398112)) (q (w 0x1c74233840d8e32 0xe3c14c43398672 0x1c7421a81a08be3 0x103423184670e3e) (w 0x68604488570672 0x16842d4823b0b15 0xcd401087ac8673 0x103638e81a10112)))))) (q (q (q (q (q (w 0x11ea3b1c0890821 0x68438e8763075e 0x103438c84690e36 0x1dfe219886c8ec7) (w 0x1c6c3d682b30ec6 0x684206871908d2 0x8642ab440d8e3a 0x1b842fb86c10ec7)) (q (w 0x21dc2e782810b76 0x217c1dd872706aa 0x10e4383841b0112 0xa640d082d305a2) (w 0xcd22fbc433086a 0x1c6c234871910ba 0x10d414c82d10bee 0x684044878f0866))) (q (q (w 0x105c206871d08d6 0x1036044871d081a 0x11fc2fbc14f0669 0x119c38c80890d83) (w 0x13cc39147e3881a 0x12840e081cb0906 0xdb430c869303fa 0xc64380872904b6)) (q (w 0xf0442d83dd07b6 0x1ac0a781950902 0x68414d85cf066a 0x119c38c879d0e42) (w 0x22420684650e36 0xf2c2cc436d8fc6 0xcd41dc8418881b 0x1c7404482b70f5a)))) (q (q (q (w 0x1c7c231871908be 0x2261b687a90342 0x20343d1807f0f85 0x22438f84630e32) (w 0x20343d1811f0832 0x1c8a0d0c0890e3e 0x12021b6c721090a 0x10d442d83b9829a)) (q (w 0x2222e7c0890342 0x203404446198772 0x47c2e784148d27 0x53423e46938d26) (w 0x2241d885cf0342 0x1a6412641a18d26 0x1c7a349c49f0b9f 0x68438e845f0c32))) (q (q (w 0x1e8e2b285a08c33 0xcca3e1c22f04c5 0x18641d9885b05e2 0x203422f871f0e32) (w 0x1c7407484670f8a 0x13620d0c0890342 0xece2d085a5037a 0x22230cc1530111)) (q (w 0x20d427447e3829a 0x20be0ab8336901f 0x2243f1848105a2 0x1c6417684330532) (w 0x186420a87a908d2 0x68438d84650e3a 0x943e283368c33 0x210c30c80bb01da))))) (q (q (q (q (w 0x1c74234871905f6 0x2240d0871b08ca 0x22405d862481db 0x68438d84690e32) (w 0x94199461981da 0x10620a8c7ad02a2 0x1c6404481510c32 0x1c6c232871d08d2)) (q (w 0x1912044c0ed0342 0x3b614880011022 0x54610882171025 0x17220d0c79b0301) (w 0xe5c2e1461984ee 0x19162eb872a8c4b 0x11623cdc2d10579 0x11da22bc457052e))) (q (q (w 0xdc41dd445986a6 0x10fc17984168f53 0x39e3b480e68fc7 0x1054408c39b0ab9) (w 0xbe4198484386d6 0x215621c8414909f 0x169242bc4370b8d 0xeea42ec5a1037a)) (q (w 0x1062431c3bf05a2 0x1b9c2cc486790f6 0x21c62b386e78ba2 0x1baa439c76f08e5) (w 0x1744200887b8ce6 0x117c2eb842110fb 0x2206246855c90ff 0xc0a441c1f10b85)))) (q (q (q (w 0x221620a841100a6 0x1562443c3190a4d 0xd2444c4eb04da 0x6ec445c01b05aa) (w 0x223e2628548911b 0x22461f683e70531 0x1eba449c4af0a91 0x7b444347af87ca)) (q (w 0x19da443c5490a86 0x13ac20086ab0d7e 0xefa44ac2e50d57 0x10842024897856a) (w 0x12e029804a9133 0x19e42a986870d91 0x22760dd80329137 0xba42f486410cad))) (q (q (w 0x145c278489f8002 0xcda451c2ef1143 0xd4429b48a580fa 0xd1429b44b38966) (w 0x22a61a08476914f 0x21ca455c6eb0ba1 0x1b9437548ad8842 0x16dc371c5d10dc6)) (q (w 0x193e32782908dcb 0x1742375c6e10b71 0x1af435f86ef8dde 0x19b2457c5370d7b) (w 0x5bc23e466d8d0e 0x22ce0bc84809163 0x9d445ac5f50de5 0x1ddc36c42758ba2)))))))) (q (q (q (q (q (q (q (w 0x18b6321862c916f 0x22e62e8824b0de6 0xeea45dc0d904b6 0xcc2012c3b7004a) (w 0x11c245ec3350042 0xa0413848bf8ede 0x230e0ad847e9183 0xeda462c62d049d)) (q (w 0xb02463c025057e 0xeca464c331117a 0xf6c23d48cb87b6 0x233e18c847a919b) (w 0x133425381af0b51 0x1926324829091a3 0x22fa469c07d0669 0x9c15e48bf868a))) (q (q (w 0x235e25288d5894e 0x1dee252877b0959 0x170a46cc4c50b41 0x13419a48db8aee) (w 0x232246fc4f511bb 0x238e14c88e185de 0x239617984350821 0x1632326c64d0521)) (q (w 0x239e2ae8563046a 0x20aa3bbc7770b35 0x77428648e985e6 0x1a0e34185948a1b) (w 0x126c25081a50985 0x19963328290834b 0x150a475c3e90b49 0x23be24d88ed895e)))) (q (q (q (w 0x98a33cc6870cf1 0x23c6240868782de 0x22d613888b50ba1 0xc02479c14b0829) (w 0x23d627984f100aa 0x170a34bc7e50d2d 0x100a3f2c57d088a 0x120243dc5d110f6)) (q (w 0x151247bc47f072a 0x1e842e148f9895e 0x23f6150832691f7 0x74247fc2a10ebd) (w 0xad41db490183ca 0x241626285429207 0x1fba36cc5d90db1 0x19c3f547ef81c2))) (q (q (w 0x7362ed81cc80cf 0x1e223f5c45f1131 0x177422c47898bb2 0x226622f88ac88b3) (w 0x22f3c5e70001 0x178c00045e98bd2 0x62f280008bc7 0x6022f2c60b0301)) (q (w 0x183c0c0460b8c1a 0x183e30881808c1b 0x7820c0c6130301 0x191c14841e18c2e) (w 0xa4632582908c23 0x7822e8c6f30ba1 0x190c2ff41e18d7e 0x184e36e868a8bff))))) (q (q (q (q (w 0x178a30bc6dd0ca1 0x1b7c30545e38dbe 0x184636f86108c17 0x1922306c6d50c19) (w 0x1ae434646438daa 0x635c80008c8f 0xa42307c6b90c1d 0x19fc30442918d72)) (q (w 0x179e33f85e68c13 0x17a2324c67f0c99 0x175c44c45e98c82 0x192e3ef849a8c83) (w 0x1692326c31308f5 0x61c10f46518f16 0x1a2e17288fc8cff 0x1522346c6730cb5))) (q (q (w 0x149c0f6818309b6 0x1afe08688c08d73 0xcd236ac44b08fd 0x3042af46dd8626) (w 0xc642a346df86f6 0x1f7e28e86328de7 0x12de25b84b90341 0x13a235ec6bd0a79)) (q (w 0xbd420b489984d6 0x20461c78810915b 0x23062af83910ac5 0xc1247ec7cd080d) (w 0x241e19b8331009e 0x150c2a481ed0a4d 0x242e118821e9213 0x24362e381f10a49)))) (q (q (q (w 0x243e151829d01d9 0x1a42488c4830ac5 0x5dc23f49138bd2 0xd542b049158896) (w 0x56248cc20f122f 0xd54488491b81aa 0x13144434911841e 0x1af627d86bc910f)) (q (w 0x172426481e90415 0x247628e85430a8e 0x247e08383550829 0x2332490c315065d) (w 0x1b8c2dd4923886a 0x249e0a683ba924b 0x126c20086790d35 0xcda494c2e50542))) (q (q (w 0x24ae02780030582 0x24be464892d860a 0x16ec35f854f0805 0x24ce0f385289263) (w 0x3641d4493589ee 0x24e632486a0926f 0x23d249dc5e90d45 0x192435a493d8a22)) (q (w 0x121a285c1df0a16 0x20d433546b59226 0xa8424283a709ca 0xc1249fc35b05ca) (w 0x20724a0c33700fe 0x14140d049438536 0x13ec29b41a18a0e 0x243648685c2928b)))))) (q (q (q (q (q (w 0x16042e149478b02 0x109408689309293 0x252e1f2847a9263 0x16224a6c23f0b91) (w 0x1ffc33a423f847e 0x226e44d8400929f 0x5140a080b101a1 0x254e01083be92a3)) (q (w 0x8fe2e1823f0b91 0x21f21b0c66506c1 0x6ac25f487d85ca 0x255e07283ba92ab) (w 0x256622784510531 0x10024adc4830ab1 0x17ac35b495d86aa 0x18961ca86248d6f))) (q (q (w 0x69c2cb495f847e 0x16da4b0c4bd0a7e 0x2ec1bf496389f6 0xac44b2c3bd076e) (w 0x25a626384a492cf 0xa544b3496b8562 0x25b615884a492cf 0xa6c4b7c0e50779)) (q (w 0x25ce169854292e3 0x239a4bac1e303a1 0x2c1964977891a 0x13c2151c2a30756) (w 0x8ac2b94979891a 0xd9c2ae497b8b36 0x25ec2ca497d8afa 0x25fe15884aa92f7)))) (q (q (q (w 0x22124c0c57f0abd 0xc9a4c1c5110a3a 0x17a24c2c30d0612 0xcac193803f0016) (w 0xeac0548362930f 0xbfc20b40a9874e 0x16624c4c11b06c7 0x10c24aac59512aa)) (q (w 0x121a218c6430cfa 0xbcc278467d8d1e 0xfc175498b8a26 0x2724c6c32b064e) (w 0xc44286498f862e 0x264625885370a7e 0x1a8a4c9c29b0779 0x16fc2a149958bd6))) (q (q (w 0x266615883b6932f 0x258a4cdc1ad0339 0x46c42f49638ace 0x267611a821e8237) (w 0x267e25682d3094d 0x12344bc831311e9 0x268e15d83bc9343 0x1e424d2c973076d)) (q (w 0x14444d289a785ae 0x23d42ad85c4934b 0x105c05f837c9353 0x10d417988e51357) (w 0x1fc40ce49ad852e 0x26c60b58480935f 0xe9a4aec2df12b9 0x141429b49b38542))))) (q (q (q (q (w 0x11ea19ec33d136b 0x131c48449b787b2 0xd542ab49b98526 0x26f64d384809377) (w 0x105a4dfc51d047d 0xdf400380bf0606 0x131c24849c1910a 0x270e288879111ea)) (q (w 0x40c08280af01a5 0x110421e8298815f 0x13dc18c8932938b 0x3ac4d1493389e2) (w 0x272607583bc938f 0x24123b7c76f08e9 0x194c3de49cb8a22 0x9c4d74653931a))) (q (q (w 0x131425284a7131b 0x273649c84c0935f 0x12924e7c0270339 0x14742e1498d931a) (w 0x129c4e784a493a3 0x9441e085a4939f 0x23641c8833893a7 0x23444e749d5898a)) (q (w 0x2766289854293af 0xa624edc4d10531 0x7424eec3df07aa 0x13c427b851b00a2) (w 0x277e26584a48a37 0x11c24b6c4cb12d9 0x235a4f0c4270786 0xa624f1c4a505a2)))) (q (q (q (w 0xce21f4c3f107d2 0x131446c83f18736 0xa54268833893cb 0x26ae4d5841093cf) (w 0x22824f4c5170531 0x10dc23d48a185e6 0x27b625784a493d7 0x17224f7c4af093d)) (q (w 0x27ce28c89f1850e 0x16a24fac5810b41 0x14442698545036a 0x27e6257879093ef) (w 0x23324fdc1e30415 0xd6c4d949fd8626 0x275e24689d69367 0x152a4ffc7b911b5))) (q (q (w 0xc542084a01840e 0x10fc46d4a038632 0xdc450189dc940b 0x25161a28944940f) (w 0x28164ee8a071409 0x171204dc0630135 0x147446d4a078a3e 0xdac3dc8a098532)) (q (w 0x1b7e36f855c9417 0x24c2506c48d12d9 0xad425249318502 0xcc416888c8941f) (w 0x284e1c687789423 0xa6250ac2ed1355 0x79c0e84a1785de 0xad441783bc9433))))))) (q (q (q (q (q (q (w 0xadc3be83bc9437 0x287607483ba8efb 0xa6450fc5810765 0x287e14a8a1e9443) (w 0x15d2511c2370511 0x28962a98559044e 0x24da513c5810531 0x251c14c49378792)) (q (w 0x79c2fd8334928f 0x17ee17c84f109ee 0x25263dc89490531 0xaa2514c9c5082d) (w 0x4e1d483a70026 0x8fe14c8517047d 0xaa614a82ab12c9 0x28ae17e88dd09ed))) (q (q (w 0xcc2509c3951425 0xbe43ce4a2d855a 0x28c600f819c945f 0x1152519c5670b75) (w 0x64424e4a35852a 0xb7c19a41918972 0x19243688570946f 0x28ee14d88a49473)) (q (w 0x12aa51ec31310e9 0x19e42024a3f895e 0xd5443f4a418de2 0x291603583349487) (w 0x291e11683891471 0x1572524c2fd0669 0x291c2db4a4b8af2 0xbbc19a4a478b7a)))) (q (q (q (w 0x293e18a8542949b 0xeea528c2ef0661 0xa4c4704a5386ea 0x2956312829891c3) (w 0x152252bc511134e 0x7a42e24a59836a 0x297628f8a5b8a8e 0x250615a89410f39)) (q (w 0xfce149829707e5 0x18cc19a83150d71 0x293e52789088d73 0x16822f8c3130be1) (w 0x19243684a5f8996 0x234426289ce94c3 0x29961c6837e94c7 0xad41de80bb1205))) (q (q (w 0x29a60d684aa94cf 0x29ae25282d70ef5 0x1b22341c68308ed 0xa5c4df4a6d8cda) (w 0x133413085a8937f 0x277e15689de94df 0xea2157c2af066d 0x1da44b74a7186b6)) (q (w 0x29ce08a815892df 0x14fa53ac35b074d 0xdd41db4a778962 0x1dac4054a798556) (w 0x17ce2f982729017 0x285253dc1ad0415 0x15344f34a15886a 0x29fe0a7833694fb))))) (q (q (q (q (w 0x1ebc1ed84351355 0x8fe3d0823e9503 0xa4c16889a7120d 0x2a162df85a09507) (w 0x1692543c4d10a86 0xfac3d04a898b06 0x9ca545c48108fe 0x18b41264a8d8bea)) (q (w 0xa6418c8542951f 0x1a6634c849a9523 0x14742a1859d0b85 0xa641c688849527) (w 0x2a5e1cb858a952b 0x2a662b7856d0341 0x1dea54dc10d0805 0x2ec0044a9d891a))) (q (q (w 0xf741de40bb8046 0x2a8624684f6953f 0xa62551c2810b79 0x11ec552c44b088e) (w 0x22340df85a8954f 0x7c4cd488d9116 0xe5c1c6855c9337 0xdea555c48d1553)) (q (w 0x8c42e34aad871a 0x29d41ad87ce955f 0x21b61ca886c8f9f 0x2ac620b80bf0821) (w 0x1002559c9d90f5d 0x26ca3ccc4730f32 0xe9a47ec35b11fa 0x25ea55ac4070f9a)))) (q (q (q (w 0x6dc445497b94c2 0x512445c09d0142 0x24d2058c1410162 0xa620a2c979091a) (w 0x2aac4f1893585ae 0x16442db4a61891a 0x2ade17084e88b23 0x1fea55cc1e90a8d)) (q (w 0xab414c4abb821a 0x23be3ba88ee957b 0x127255fc7b90829 0xfc42d04ac18db6) (w 0x2b0e361855287e3 0x1952562c5650b4d 0x2ec1de4ac78c1a 0x29941de4ac9876e))) (q (q (w 0x2b3605c80089597 0x26762b1899d0ab9 0xafa2dcc5030b71 0xefc1dd8acf85a2) (w 0x2b4e1b8856295a3 0xdc42ae82350ac5 0x75e0eb881295ab 0xdc456a821f0ac5)) (q (w 0x2026433880895ab 0x129425681b30339 0x2b6618a833495af 0xadc207838d0779) (w 0x2b6e24184ea856f 0x246a3fcc0810ff1 0x218c404491b80d6 0x2b7e1b98add8776)))))) (q (q (q (q (q (w 0x13c2570c2b115ad 0x13a250cc4f71432 0xb5c2554ae381ee 0x2b9e15a84ac95cb) (w 0xcd2574c29b0941 0xac414c4aeb85f6 0x2bbe15a8ad695db 0x65e0cb818f1025)) (q (w 0x171c2e2831908a9 0xb7c27c84f495e3 0xa64155896e95e7 0x155e40a855695eb) (w 0x92257bc62303ed 0xad419b4af98432 0xb5c16983bc95f7 0x2b7e08e8ade95fb))) (q (q (w 0x169442e823704c5 0xeec0108ace95ff 0xf044c94acf877e 0x7c01084ac9327) (w 0xeec15888089603 0xac41de4809877e 0x46422184169607 0x2c1e1c7837c960b)) (q (w 0x2424584c2d3066d 0x2c2e26284a69213 0x2c36108827b04dd 0x1e82587c3ef0901) (w 0xb4c1604b11855a 0x2c5626885429627 0x24d63c589350b45 0x157c2ae80c10ca2)))) (q (q (q (w 0x242c2e24b178aee 0x2aa458b4b198a2e 0x15740608b190ca2 0x24d258bc5770abe) (w 0x2aa42af855d0182 0x13cc18a84f6926b 0x2b5c1d782bc9633 0x13640e880031456)) (q (w 0x61c0c282930a26 0x13660608b19043e 0x136427882f703a1 0x87c3c581870b46) (w 0x157406089351632 0xbcc43544d98abe 0x30426c865090d7 0xca226cc55f0aba))) (q (q (w 0xd1438c4935868a 0x17744534b1b8a6e 0x211e42385d0914f 0x102e205838f06fd) (w 0xaf258ec6130915 0x12342564b1f933e 0x1c84150871a9643 0x2c9624684a69647)) (q (w 0x1622593c38f06f5 0x1cca2c3c587109a 0x1c5a399c34706a6 0x1222426c4210846) (w 0x2cae2f58b298d22 0x2b42596c2e5064d 0x219c1814b2f86ea 0x10b439f4b318832))))) (q (q (q (q (w 0x1712385c84d0e16 0x13c42f484d8aee 0x149618c85249667 0x245a59ac02f0145) (w 0xa5422d49178aca 0x1c2c3a44b378526 0x171429285c68e17 0x1d261a284748a4b)) (q (w 0x2ce6554881108f5 0x2cee11d822f0abd 0x129a59ec4b10a71 0xc9a59fc4d50fe2) (w 0x20a25a0c3a70f6e 0x15124a6c511129a 0x128c1db4b43898a 0x2d1e3ff8558968b))) (q (q (w 0x10125a4c5110b89 0x1a5c24d4b4b85ca 0x2b0e561849a8d2f 0xdfc4b28005057d) (w 0x175427d88ae857f 0x2d3614285c6915f 0x139a5a7c9dd1559 0xb443b34b518396)) (q (w 0x13744e74b5385ae 0x141bd4b558306 0x18840fd4b57857a 0x144c263829896b3) (w 0x2d76265829896b7 0x1c7a5afc2f90669 0x43452046458c8a 0x2d861ad8a9a9483)))) (q (q (q (w 0x1b0e24d86c30ab1 0x231a5b1c6bb0a6d 0xba25b2c3b705a6 0x29b42ac42e9958e) (w 0x2422536c35b14e2 0xb4c2d449098526 0xa744e64ac7876e 0x273628b85c8853b)) (q (w 0x11fa5b3c04900d1 0x216c2404b698872 0x16162c2829896d7 0x11fa5b6c3d910d9) (w 0x2fc2054b6f82e2 0x21962ea88648817 0x2142519c5d31465 0x119453848518baa))) (q (q (w 0x1a2e233868a94e3 0x26ca4f0c46113c1 0x17743a449b388ce 0x2b1e1ef8ac68e93) (w 0xa724a2c5dd1289 0x176445b429d8542 0x21c62e98870916f 0xa8a44ac4671129)) (q (w 0x177445f42a388d2 0x25862ec8960917f 0x2ad247ec46711f9 0x177458d4ab588ca) (w 0x2d062348b409637 0x2a02341c5db0d05 0x11a44944a8187ca 0x12ce2ee84b29253))))))))) (q (q (q (q (q (q (q (q (w 0xcf24f0c5d713c1 0x118449b433d8baa 0x29d62328a74926f 0x24d25b8c3df0551) (w 0x118c3a4493588c6 0x258e2ec89628e93 0x21f245fc463117d 0xa4c4e1487d88ce)) (q (w 0x1f3e23287ce9387 0x264249fc469127d 0x1bc19549918bb2 0x118623082a1068e) (w 0x1636460858d0abd 0x23524a9c01d12a5 0x127246ac767091a 0xa4c2934b73890a))) (q (q (w 0x2dd6150849e8a4f 0x2dde39b82a10e9d 0x1c1a26dc52709b5 0x267c26e415f82be) (w 0x1540e84527894e 0x25d25bcc4f309e2 0x25d63e5897900aa 0xaba4cac9950981)) (q (w 0xd2439742af8102 0xa0451946fb8df6 0x106c5b0878e96f7 0x12b658f84ac96c3) (w 0x17b616f82e50bd9 0x13aa58fc2e5080d 0xe441dd4b7d85ca 0x2e0616d803496ff)))) (q (q (q (w 0x281a034c31d00d1 0x216a2c3c51f0b0e 0x1ebc23d4a078896 0x2e1625885969707) (w 0xeec1df82d110e9 0x2e261a48864970f 0x28ca26dc4db0a91 0x16ea371c5d30dc6)) (q (w 0x1b84201c403122e 0x245e378876b0cf2 0x22125c2190495 0x220c2e34a6794ce) (w 0x7dc07b8b509107 0x72c571878481ef 0x2d44362855495c7 0x168a362c219090a))) (q (q (w 0x72c41b4b8b8aee 0x1cbc172873a906f 0x2d4442082488e77 0x210610c8485032a) (w 0x130c18583851271 0x15642aa82c90352 0x7dc24e84a109d6 0x1e9c24281cb1082)) (q (w 0x205431588350eea 0x65410c82490c4e 0x1a4e0ca86928c4f 0x1dba420c0d50775) (w 0x176c3b849398bb6 0x7e43108328971b 0x2bde57b85d0971f 0xdc456e4b91832a))))) (q (q (q (q (w 0xb4c16b875a9727 0x2e5e226847a972b 0x75a5ccc5d50ddd 0x75e0fd81f7007a) (w 0x7da566cacd0775 0x85c1274b9b8382 0x19142c187dc973b 0x4ec0328452973f)) (q (w 0xd6c3b14ba1827e 0x2c3e0b78b0e8ec7 0x1d2a5d1c75d0e49 0x1d2e0fd8785032a) (w 0x87a5d2c4fb16a1 0x6dc1064ba7800e 0xcaa5d4c0a1013a 0x5bc3ca4bab8542))) (q (q (w 0x2ebe2f98404975b 0x2ec60f981ed0141 0x26d25d9c4270c91 0x109c32749b58696) (w 0xbfc27b4bb58856 0x22a61e788a8976f 0x17aa5d9c42b1765 0x16442384bb98386)) (q (w 0x96412a85ea8b23 0x12725dec5071777 0x20d42734bbf832a 0x2f0e21084749783) (w 0x2ea5e2c2f91561 0xbe445e42fb85f6 0x2f2626285a2978f 0x2f2e27d8bc11731)))) (q (q (q (w 0x2002546ca8d0ba1 0xbbc27a4801895e 0x5bc2404bcd8a26 0x158c460837a979f) (w 0x1eec339840297a3 0x285614b8a148807 0x2f0e2ea83531785 0x2a6a5e9c51f0a8d)) (q (w 0x15944dd4bd58846 0x2f5e26885489377 0x17925ecc5770b8d 0x17645c24bdb84fa) (w 0x2f76211876e970b 0x16a25efc48316a1 0xc6414c4be18996 0x2f962a387f317c7))) (q (q (w 0x2f9e12c818d0491 0x11c25f4c48b0939 0x72c4234beb879e 0x2fb63d78480908f) (w 0x11fc240844b0f5d 0x1794309848697df 0x2fce288854697e3 0x2c5a5fac51d0531)) (q (w 0x13fc5a84bf7891a 0x121c2b5855489ff 0x7da2b5c68f0302 0x30410f4bf98386) (w 0x2ff62be85c697f7 0x14f429c82cd0981 0x1a920efc1db03be 0xe545f244c1889a)))))) (q (q (q (q (q (w 0x2ffe0ad8a8a97cb 0x2fba4fcc9f90939 0x7b427a4c0182d6 0x14844ed4c0383c6) (w 0x9ba602c5470a92 0xd041934c078396 0x195c32782eb053e 0x302603180a08caf)) (q (w 0x302e11d82370b89 0x303620d82770b99 0x20ea35bc6b70a1d 0x2a0c496483b85ca) (w 0x5e60bc847e981f 0x304639586410e39 0x1522609c29b0955 0xa843144c158992))) (q (q (w 0x135e26b85a8982f 0x1bf260cc2db0065 0x1bde39986f7068a 0x168c1ca82d707e9) (w 0x108449243f58b4a 0x134c10485488dfb 0x218643087008e67 0x24962c1825f0b49)) (q (w 0x1eca60dc5770dbd 0x6b44e747b3832a 0x307e1048188983b 0x1bc37a4c21840e) (w 0x30960fd8c238e32 0x2eaa613c5df0d61 0x22d25acc19516b2 0x4343844c29841e)))) (q (q (q (w 0x6b42a24c2b8e5a 0x30b626285a88a8b 0x16dc2dd830f0a15 0x142e1038c08861f) (w 0x4f2031c0630281 0xa1c0314c0980ca 0x30be0e5875280c7 0x2fa20d6c1ad0145)) (q (w 0x82460a4be98c26 0x30ce10c88b49863 0x16925f5c34117d5 0x2dd261ac25f0af6) (w 0x33407f4b75832a 0x8641ad8558986f 0x1bfe10386fe9873 0x7be14581ef0279))) (q (q (w 0x179a61dc0c10f15 0x229a61ec10f0222 0x9724f6c29b13da 0x108c383462f8c5e) (w 0x310628e8904987f 0x622621c2d50205 0x311e0dc8c4583c6 0x149a624c19516e5)) (q (w 0x1b844284c4b833a 0x313e2428b50989b 0x1c0e38183d10e69 0x1c12628c0b301a1) (w 0x11cc23a8703068a 0x1bc37c470388d6 0xe2c4bd46f98e5a 0x314e2888b788e0b))))) (q (q (q (q (w 0xef262ac3450ee1 0xa5c1fc4c5794d6 0x315e15a8c5698b3 0x240c4b382fb0f39) (w 0x149c15a8a6b0ef6 0x149e15a83bc85f7 0xeec1df82d107f1 0x20b45bf85888ef7)) (q (w 0x1dac2d78b62905b 0xd1425888b7117e 0xd2c1a8870496c7 0x2e3443988b70dae) (w 0x22382c4b10ed6 0x81429f48b78096 0x1b925bfc4b106a6 0x24cc4d546e589f6))) (q (q (w 0x2e4a62dc29705e6 0x6fc5c04c5d823e 0x1a60f980689703 0x2cb20f9c4691755) (w 0x117c5ea446988ce 0x26d62ea89b4965b 0x2cf2454c4631151 0x117c5e14b3d8bb2)) (q (w 0x2f0e2ed8bea9757 0x161a5bfc5d916fd 0x5f40ef4587830e 0x77e2eb86fc82fb) (w 0x21ca37ec08916c1 0x176c2c84b618bae 0x22a62ed88a88b23 0x2d2a5e1c4631785)))) (q (q (q (w 0x1194536446788ce 0x1af62ea86bc88cb 0x77a536c2071809 0x262c62d41df88be) (w 0x118e231865688bf 0x2b2a32bc3470651 0x622565c9530042 0x43438b41e783ce)) (q (w 0x1e243c38b2a8e2f 0x151a3c3c4fb174a 0xffc27444db89b6 0x15b421785b68f13) (w 0x9c448c8a9a8b6f 0x231a48cc7730ce2 0x2cae1b888e510b6 0x2b9c62b81b305f5))) (q (q (w 0xdc420842fb941e 0x26664cc82989697 0x1e125bdc42516f5 0xd140f94bd580de) (w 0x30160b186f497d7 0x1c022e5c4f90b95 0x5cc07d4c57980a 0xa140c44c5b818a)) (q (w 0xc44ac8063027e 0x1582017c0c5005e 0x5cc09d406386ce 0x30fe61f871c82e7) (w 0x1c6262fc4430829 0x2c7e391871d163e 0x21020a1c2330285 0x15446e4c618782))))))) (q (q (q (q (q (q (w 0x318e3ef829891bb 0x314c41181e50b0d 0xa4c18a863298cb 0x314a633c9070662) (w 0x25ba634c82303ca 0x17042a34c6b8536 0x8d611a8aae8b83 0x1c1a557cb230e31)) (q (w 0x1c9a636c72b085a 0x313e3918721189e 0x2f605e80bf0ac5 0x31be6318afd0f21) (w 0x1bd2638c81108a5 0x65a0b0c70702c2 0xbb43d741978426 0x286415c849098e7))) (q (q (w 0x207600182f9103a 0x1415b837f081d 0x103e0028aca856f 0x2b2e149851711f5) (w 0xaa2031c57d00c5 0xe4c07e42a987b2 0x185608f861498eb 0x31de14b83151355)) (q (w 0x22b263cc2fd0011 0x1fc52448ad823e 0x221417f84109493 0x18de31b881898f7) (w 0xb743f880190339 0x250263ec4c70956 0x2cda4a0c79d0626 0x31fe0ba80f90f82)))) (q (q (q (w 0x8fc42d837111c9 0x56c2404c8187a6 0xa5c1b588849907 0x321e03f8158990b) (w 0x32261188375043d 0x22529c0e914a5 0x32362478c8b8ff2 0x2bf2615cc2b04e5)) (q (w 0x47c1b14c8f829a 0x32460a78b5e86c7 0x157a649caed0eb5 0x32562d2885d0f86) (w 0x11fa64bc4c513c5 0x240c4654c998efe 0x232e1ed838f0736 0x2672481c77f1909))) (q (q (w 0x34a642c8c7091a 0x326e07e81030472 0x1d5439b84670e7d 0x1c5e38b873e8e6f) (w 0x1cfe010801d0779 0x32762e985d50ead 0x1c0438f83d10eed 0x327e04488610e52)) (q (w 0x2240868281175d 0x9ac4284ca185ca 0x19e437084e908ce 0x2e64378876b106a) (w 0x9ae04484fb0baa 0x119a428c06f171d 0x1ba433882e51132 0x22461489169133))))) (q (q (q (q (w 0xc64408845a922f 0x2672614c9a1091a 0x22ac1aa883f15b6 0x328e086891695b7) (w 0x1c8c38381cb1941 0x1cac38c841b0e3a 0x134c4fd4ca59362 0x276431984f50a8e)) (q (w 0x116c0b888cf0626 0x30a4463838f0902 0x329665289b1166e 0x329e149829508a5) (w 0x301c27589110801 0x19c43b982e50396 0x2362338c0890dd2 0x2b6c43f46e98af6))) (q (q (w 0x1c7c17281cb0112 0x1914529871d0e46 0x32123b9c719194a 0x7fc5c8491194a6) (w 0x151c3908adb8382 0x114c18c89a109ea 0x329c488838f0be2 0x1dcc0448ca50c8a)) (q (w 0x187c0fe47738e56 0x31c230fc089032a 0x24464d0848d0632 0x1bca5c8c3190c65) (w 0x1c8a638c3131806 0x224455867308ce 0x1c8c172826a990b 0x1dcc38c826b8e4a)))) (q (q (q (w 0x321438c4ca58836 0x32a6652871c990b 0x1c92651c2811945 0x328c3834cab8ee6) (w 0x1dcc64e841b195b 0x64658e8190995f 0x2a941618a990f7a 0x14142b689a10e42)) (q (w 0x106c2de85bb09f2 0x22ac3dd84df0a9a 0x2c7604486ed0db6 0x2244bb895d0289) (w 0x394621896e92bb 0x17aa621c25110c2 0xe2432787bd0322 0xcf4621880b0b2e))) (q (q (w 0xb0c4ae87210962 0x2c7413d827f154a 0x1c6426f854d0836 0x1aec45586731952) (w 0x1bb436d876b0dae 0x111c6558773193a 0x224657816b0896 0x6444d887148323)) (q (w 0x1dcc64e841b1946 0x1d045e18a988323 0x30f40cc87e8867b 0xcf454c8181053e) (w 0x231c1aa840105d2 0x1414283856f0222 0x80c29f41998112 0x12f438c871f068a)))))) (q (q (q (q (q (w 0x16f42dd87250332 0x22ac3dd8673122e 0x1dac35d86f10d0a 0x66604486ed0db6) (w 0xf340d085b112c1 0xd1445f8bc3114e 0x1c94390871f0962 0x1b5c0cc827b0e32)) (q (w 0x1bc43b586850d76 0x24443948c9d0112 0x1dcc20d8191194e 0x64638e8ca909be) (w 0x24420ccc0770011 0x32945068c29154a 0x300438341a18322 0xcf620d8ca305d3))) (q (q (w 0xb7c1d9855b1265 0x106c46383550802 0x329c65288ab0ce6 0x1dcc0c881a1067a) (w 0xb3c4ca41918112 0x219423889450352 0x22641a286810d76 0x1c94391871f09f6)) (q (w 0x22413d827f0e32 0xcf605c878a8343 0x6441d9c5d50e49 0x128c2ae41918ee6) (w 0x64438e44478b42 0x1f4465641918e56 0x64420d871d07b6 0x1c8a225c191140e)))) (q (q (q (w 0x56403584bd8f0a 0x188c083816701ca 0x22432285d1190a 0xfe448884570836) (w 0x112c5f281ff194e 0x1c641358191072a 0x1c7422589110836 0x19c4626872484d7)) (q (w 0x1c6438e81a10e46 0x2444135858f110e 0x112c322841b092a 0x9ae0e884f48343) (w 0x1c7c3928b630e41 0x1dce04486450782 0x1dcc3ab88bf0e8d 0x1c641e0841b0c66))) (q (q (w 0xe542298ca70632 0x1d1e0d0844b0322 0x16ec2b28a430ab9 0x1dce17286710dc2) (w 0x2e842b1823318a1 0x58c08383550dea 0x2d84642887d02b6 0x1c8c38086450e3e)) (q (w 0x1c8c3b982770112 0x123c38c86450e3e 0xf8c0d0839508ae 0x6441e0844b0e8e) (w 0x1c92119c71d0836 0x2b6c27a4457917e 0x115c044872117ca 0xf0432287190e3e))))) (q (q (q (q (w 0xc4c0d082330836 0xe5422584530632 0x13ec41d41918322 0x6460c8872a8343) (w 0x5341de82b10f41 0x2a6c38842338902 0x2672225c08910fa 0x19cc225471194a6)) (q (w 0x1c74225c0891156 0xac463e474786aa 0x13ac24c81fc8ee7 0x20d40e582e5065a) (w 0x19dc39186230cbe 0x1bd454d806f0cf6 0x126604487210e0e 0x123c24c83550e21))) (q (q (w 0x106c240823302e2 0x1f6c3924233889a 0x226615980e68fb7 0x64438c82330e39) (w 0x2446044876a8467 0x255a48bc7dd193d 0x150c25789170e8e 0x1d1e20d87dd0632)) (q (w 0x245e04488611171 0xeec4ab820f01aa 0x1d1c22a838f00c6 0x25623a3c7190fba) (w 0x64411987470ee6 0x1dce43e87228e8f 0x25163ee841b0e3a 0x1c623b9c41b0ee5)))) (q (q (q (w 0x1c441aa8945928a 0x1d1e1198747091e 0xa6c389875f0e19 0xd5423383b7021a) (w 0x1bc422586730cc2 0x1c8c04482e51156 0x25763ee87190e3a 0x1cbc3968b2d0e11)) (q (w 0x8cc20d895c8e13 0x1f743b9472d8e8e 0x1144227899906aa 0x1cb4119871d0e32) (w 0x8cc4a2472d8322 0x1cb4247871106aa 0x267405c85628467 0x31407080fc8e5b))) (q (q (w 0x25f457082988e5f 0x268424689c70632 0x26f464787908e8f 0xd543b087e88ee7) (w 0x1c1c3928a9b032a 0x19cc04487210e52 0x22437686db1156 0x112422282990ee6)) (q (w 0x64411987470836 0x1dcc3d047618e3e 0x6443b087dd0fb6 0x113438f47618466) (w 0x11523b0c7610322 0x2684246831912fa 0x1d863b0871c8ee7 0x2a6c3a48c630e25)))))))) (q (q (q (q (q (q (q (w 0x1bc433986850e32 0x231c1aa838f1156 0x22423587dd0836 0x25761498a34928b) (w 0x1dcc4ae89450e39 0x1d8423581910466 0x1c040728c6e928b 0x1ca41a283d10e4a)) (q (w 0x106c439876f0e32 0x1d1c227846b0fba 0x25143b082330112 0xe3c22a49458322) (w 0x25863d088c71722 0x26844b089bd12b9 0x12043b949618a22 0x1f6c22689609333))) (q (q (w 0x143429f49bd8fba 0x22fc25883cd114e 0x1c4c3878bc3068a 0x19e454d87090e2a) (w 0x1dac37886810d76 0xc1c38e808908d6 0x231c1aa838f08aa 0x106c4b0899912ba)) (q (w 0x56c4de84df0b5a 0x11ac0c88233128a 0x41462b450d8ec2 0x6240da81b70412) (w 0x26a41428139050e 0x144414c89a517e6 0x4e6227845102b6 0x65464f8c6b093d)))) (q (q (q (w 0x1c8439487250962 0x1bb436d845108d6 0x4e43a3815b137a 0x8cc4a287610a1a) (w 0x325209cc0890322 0x2bf42478a8b18fe 0x15dc2d087a10996 0x8dc07282628a1b)) (q (w 0x18c2518af1077a 0x16843e0878b0f92 0x18e529857710ba 0x18c247878b0abd) (w 0x14343e0857714a6 0x1e2a031c1910272 0x123c5b2855f06ea 0x1f0403189590996))) (q (q (w 0x64409c85770b42 0x2bf40a68a8a80c7 0x14362bb85a10f42 0x17c411b87f70511) (w 0x15dc286895d15e2 0x1c92286c38f0f82 0x1bdc3b785f18bba 0x1c7a384c0890e3e)) (q (w 0x16c384870f98ae 0xa1411c81170276 0x3ac0a682630012 0xb4c57e837512de) (w 0x1134228895909a2 0x18c5fb8b650a1a 0x168442e87c10836 0x18e0c881390aee))))) (q (q (q (q (w 0x62209cc3d90f41 0x15942bf85950dfe 0x12bc26484a30aba 0xf045f28c630a86) (w 0xd1c1aa83bf072a 0x1b5c23887190896 0xf04378876b0d0a 0x1c7c22a83190fba)) (q (w 0x25741fc80e50836 0x18c0c88139072a 0x1dcc5c842398112 0x8e438e444b92ba) (w 0xe5409c84550896 0x2e1a11cc19100c6 0x13ac1aa84830e5a 0x72c38c82e510fa))) (q (q (w 0x22ac41f841b0e46 0x113422887dd0112 0x295c38e82390322 0x18c0c8823908a2) (w 0x112e22b87188473 0x8e41e0841b0e3e 0x8e603181910272 0x1cec08681cb175d)) (q (w 0x2241ed87430e1a 0x1f24644855c88af 0x15dc5788905091e 0xe5422a83190322) (w 0x1436031823907b6 0x1a042fa86711855 0x1c92338c1cb0d12 0x1bfe38c8689868a)))) (q (q (q (w 0x1c2604485f108e2 0x143438486710e45 0x2bc413b84570782 0x8e41ed8577072a) (w 0x115e20d819100c6 0x1c72286c10d1231 0xf7c0c8895908ae 0x1c7a22bc0630472)) (q (w 0x17cc54d467187b6 0x15841aa8707021a 0x1fdc0c481c10462 0x15dc3c884d309ea) (w 0x14322f9c08904ee 0x1c2434087070112 0x15dc1e086710be6 0xc4c38e850d84ee))) (q (q (w 0xe5457884550632 0x106c0c884570aee 0x2564031823907b6 0x644031823907be) (w 0x6463e8872a80c7 0xcb211cc3dd0901 0x1c8c37a82e500de 0x214222bc0890e32)) (q (w 0x1c9437a82e50692 0x17ce0448ba30e46 0x28621d9c3b30e55 0xe5446346718906) (w 0x7fc5cd4709871e 0xc4c18c86f309ea 0x120c2578ac08e1b 0x1c3427885430c3a)))))) (q (q (q (q (q (w 0x255a30ec3130632 0x5c4240470d8ed2 0x1c564ab87008e27 0x150a396c08910f5) (w 0x1c2415f473b89a6 0x1afa384c063118e 0x259a31ecb7b0c7a 0xe9a3a3caa5140e)) (q (w 0x22423b43a78112 0x11ce044847288ef 0x1002202c0890809 0x22423a44018112) (w 0x11c6044847088eb 0xeb21d5c0890755 0x2241d443ad8112 0x101e04484068753))) (q (q (w 0xcaa194c0890651 0x224193432b8112 0xcb6044832c864f 0x11623b0c08910e5) (w 0x22443844598112 0x1dce04488b88ed7 0x1b9a3e8c0891175 0x2242e846e78112)) (q (w 0x1bb604486ec8ba3 0x1bc2428c0891155 0x22437746f18112 0x21c6044889a8ddf) (w 0x9d2439c089130d 0x22405442758112 0x21ee04489308153 0x194a44dc0891309)))) (q (q (q (w 0x22435546538112 0x4e04480128d57 0x29023b8c0890ee1 0x22454d48ab8112) (w 0x22be04488ae9173 0x1dba341c0890d05 0x2245c7476f8112 0x1b8e04486e29177)) (q (w 0x2eba45ac0891169 0x2245c649198112 0x24e604489389263 0x2f2a4a2c0891731) (w 0x22442349618112 0x1af604486bc908f 0x1642201c0890805 0x2245ee45918112))) (q (q (w 0x261e0448af6930b 0x2d623d9c0890f65 0x22454649998112 0x1c0e04487029353) (w 0x1c124dec0891865 0x22440547058112 0x1b9604486e49017 0x1dda32bc0890cad)) (q (w 0x22458f47778112 0x28d60448c54941b 0x2322044c0890f31 0x1c223ccc319120a) (w 0x6d43e147098efe 0x123c2628bc90a92 0x231434e4a418a26 0x1c8424d819501b2))))) (q (q (q (q (w 0xf6c55787010e36 0x1a76241820f07de 0x1a72521c66d0755 0x150c24784af11c6) (w 0x15743d78a41120a 0xfbc1f583db0ac2 0x192e32583a68d3b 0x1c82520cb770e9e)) (q (w 0x12bc38d8aaf0c96 0xf042478ab311c6 0x192e24183eb07b6 0xb9438e8635082d) (w 0xea4335883509ca 0x1c04391871901b2 0x11fc04b88068c6b 0x152438d8635066a))) (q (q (w 0x123427c8521062a 0x192c48284c51792 0xf6c1e084830f5e 0x18d634e835507de) (w 0x134c33f81710415 0x282418a8a4f0a8e 0x1ebc23f83eb0182 0x11fc3d7898b065e)) (q (w 0x18d436f869d0abe 0x5ac383432f87b6 0x1e1452284568c6b 0x1ab438e86230cc2) (w 0xa6c2738a030d5e 0x12ac0e584830ab6 0x6243f88209094e 0x293c2a481ff0e46)))) (q (q (q (w 0x28242bd854309f2 0xcbc2ce87af07d6 0xcbc2ce87af0fda 0x6543da83aa8ab7) (w 0x1bd4037864b81b2 0x1c043908aaf0e32 0x6240ff82090e36 0x293c2a185211422)) (q (w 0xf6c1e087af0a92 0xfac504855b07de 0x2acc197859d0af6 0x2822197c32f0b3a) (w 0x622290c5770f2e 0x16842d4857b036a 0x2f5c58a84d103da 0xa8434b832c8ab7))) (q (q (w 0xcbe197847a8cff 0x1a7628a8c030a8d 0xcbe393894b065d 0x16842a1857917c5) (w 0x16943e185608f2f 0x115a3dac579071e 0xa845ba869b0cc2 0xc4c30e88c90e32)) (q (w 0x5bc0ca87b50532 0x134c262872102e2 0xcbc3938797095e 0x1876240871b0e3a) (w 0x1c8c3838281180d 0x26c459b47978e56 0x1c0230ec32f0c3a 0x1c8438c82a10c96))))))) (q (q (q (q (q (q (w 0x5c09081588f87 0x27401a8003000a 0x1c6c3e1806b1846 0x28f4508831b0782) (w 0x134c5f281ff120a 0xfac55283ef0a86 0x18743d7831908f2 0x294c3e24017865e)) (q (w 0x1a9a18dc321066a 0x120418d89fd029a 0x1c9c00b83db00c6 0xfac2ad4017865e) (w 0xcbc39380170efe 0x1e843d7855a802f 0xcbc00b814d8892 0x1bcc22d431b8e4e))) (q (q (w 0xbb43ce432f88f6 0x103e00e840e8ab7 0x98a30ec4390e8d 0x72c45d423b8476) (w 0x68c0fb46a785ca 0x1f0e28f8ab88e8f 0x223a3f6c58111b1 0x3f20f6c90503da)) (q (w 0x4dc04e48bb8fe6 0x11c44888680826f 0x4ce099809c9297 0x252a4d8c4af16e9) (w 0x11fa2edc5db078e 0x45c09e494b889a 0x61426e4a0980b6 0x294e0e58274948b)))) (q (q (q (w 0x213a546c4a30661 0x29c438e4a9b85a2 0x15644a784069583 0x2b86241889495b7) (w 0x7ce0f987b71365 0x1ada3dbc35b0e59 0x171a129c25304ae 0x95e2c185a5046e)) (q (w 0x1d8a57bcc0b0b49 0x121449446378c6e 0x2acc24989e29253 0x19146008190963b) (w 0x6446398717163f 0x89c0e24b598c8a 0x154c2ac818f01ae 0x1ffc24e84eb14e2))) (q (q (w 0xa9c3ba88350cd2 0x101c55a86770cea 0x1d641ad848516b2 0x1d54527871d095e) (w 0x5c16f82ef18e6 0xf6c38d83c10a56 0x6443d783ef0e02 0x2a5a06bc3b30c8a)) (q (w 0x201c10585a3030a 0x232426281ed111e 0x153423c8b6f01ae 0x6441f583db002e) (w 0x1e6206bc3b30c8a 0xf6c06b847f0626 0xecc0c887af07d6 0x1c5c3e740d78c8a))))) (q (q (q (q (w 0xc6438e890516ee 0xf0400b841b10da 0x1ebc1ed871b07d6 0x2c7c32283b30322) (w 0x264105418f81ae 0x151c18f84d303d6 0x6443d7847f0a86 0x1c7204cc6450766)) (q (w 0x144c3aa893f1502 0x15343a7809909f2 0xf6c38d83c1002e 0x1ebc0c780d70e32) (w 0x26632283b30322 0x153404c84c51639 0x6441ed83b3002e 0x143a04cc0d70c8a))) (q (q (w 0x76401e818f984e 0x20fc15184e509d6 0x1a6c34a86610cda 0x290424d867f06ba) (w 0x1d542428543095e 0xc1c1e0852b002e 0x2ddc3a782df0e32 0x1ebc04c8315120a)) (q (w 0x6441ed871b0766 0x23f201ec0d70c8a 0xf44d6871d0e2e 0xb7c18a89050e9e) (w 0x2c7c06b87190132 0x1c6c1e080170a9a 0xecc0c887af07b6 0x18d423f403d8c8a)))) (q (q (q (w 0x35e20d84250133 0x19cc06b88b905d1 0x238c38c89b30cce 0x1c74262835b0e42) (w 0x5c2a689ad1566 0x1c6c1f283eb0782 0xecc0c887af07b6 0x129a0e2c03d0c8a)) (q (w 0x13140f6888f14f6 0xb7c17287191422 0x29c20ecc17107b6 0xfbc38083c101b2) (w 0xecc00b83db0e36 0x2322151c6450322 0x76438c847f110e 0x19cc20082df05ca))) (q (q (w 0xfac06b82a30cce 0x714249803d0e46 0xf6c38d835b0a9a 0x19140c883b3002e) (w 0x35e5b78c22807b 0xfac01e871d0efe 0x19fa0ecc6450322 0x2a0416f831511da)) (q (w 0x1534390848503b2 0x1c8c1ed871b002e 0x1ebc01e871d038a 0x1c6432283b30322) (w 0x71424983db192e 0x6441d980170a9a 0xf438e8a150c8a 0x5c2a683db0f5e)))))) (q (q (q (q (q (w 0xf632281910766 0x20620e2c3130601 0x22e4140867b0bea 0xd6c3958707021a) (w 0x19140c883b3002e 0xf423d841b0e3a 0x1dfa0ecc6450e36 0x153423d81d913ce)) (q (w 0xecc01e8645002e 0x1914240816b0322 0x222420341d9807a 0x196c339883f102a) (w 0x249a151c2e5090a 0x191423d8481071e 0x1a223cc03d03b2 0x12619a809f0092))) (q (q (w 0x23c404b8187100d 0x162c0c3820a80d3 0xcd403480970b4a 0x11e4197829913fa) (w 0x1c242408aa70efe 0x11ec1f884d313ca 0x5c2a681d913ce 0xecc0c8803d0c8a)) (q (w 0x40405a80d2802f 0xf60bd895701ca 0x3a403380b50775 0x2c12034c1150312) (w 0xdfc493409785da 0x5c01e8069012e 0x2c445b403d973e 0x1b12034c4510282)))) (q (q (q (w 0x1c9c380862704a6 0x14ac2d687210e46 0x5c41181d5060e 0x7ac03480af0922) (w 0x6240f1803d0f86 0x2e7c3be82990066 0x169426884d30aca 0x1f543e085a9185a)) (q (w 0x241a019c0170b1e 0x29e443c82ab18f2 0x10dc22487a10552 0x1f7401ec47b0efa) (w 0xaa43d04069802e 0x25e23d8437029a 0x147c2d08b9f0311 0x27e00b8b1509a2))) (q (q (w 0x296c03488070065 0xa6428e85430b3e 0x5c04b81b5013e 0x2fd2019c0690066) (w 0xcc2a4854709a2 0x1c7a019c01700d2 0xcc01e80978be2 0x2bfc2e34033802e)) (q (w 0x120429385a501f2 0x25c50f85811196 0xf614a80170fb6 0x1714057c7c30311) (w 0x169442e85111816 0xf403480170b02 0xe3c4ab82628163 0x160442e85a5046e))))) (q (q (q (q (w 0x1c9a069c01700d2 0x3e639087230c4e 0x62428f80d30b85 0x16042d2885d046e) (w 0x5c019803d00d2 0x16041c785c681a7 0x92a080c01700d2 0x1c8c39384850d32)) (q (w 0x9442d084af0e42 0xedc14d80d50b4a 0x25f406981010776 0x16043f680b1091e) (w 0x5c019803d00d2 0xf63e1820a8067 0x16742698a5d0415 0x277428e85470a86))) (q (q (w 0xcc1ed8097002e 0x1e8448e829880d3 0x1f6c1e983d918c6 0x5c01980690fba) (w 0x1e844b98a7e8067 0x1f743ed847b0902 0x2f3c3804069802e 0x19d433483a70796)) (q (w 0x106c39487071172 0x241c14d871d089a 0x5c23d8449086e 0x1c9a058c71b0fba) (w 0x1c6c1ad80d38dbe 0x1114058871d091e 0x112421b8907055a 0x1f7400b847b0f42)))) (q (q (q (w 0x1a428885bf0066 0x1f6c3ee801708f6 0x78c46e81d280d3 0x134418288c88163) (w 0x151c2a488dd0a3a 0x16840344101911e 0x1c6c1ad878e82f7 0x6462f880170b5a)) (q (w 0x6941d680111275 0xb9c3ba866d0942 0x154c35586c70d92 0x1cf43a8874d090a) (w 0x14b45e040118e72 0x12142a98ac30d8e 0x64400887230e42 0x1f64393817b0aca))) (q (q (w 0x2c4c00482c3014a 0xc1414d88bd1192 0x7042c788dd120e 0x25c23d84490836) (w 0xcc03480b10202 0x8dc0c44011802e 0x241a0bdc5a5014b 0x112400881a59622)) (q (w 0x2c4080809708f6 0x460348033002e 0x160c0e881830d0d 0x29fc16985a10b52) (w 0x120446e80690f42 0x2c604b801708f6 0x1e342e2885d02f5 0xa6448288e08203)))))))))) (q (q (q (q (w 0x1604080417b962a 0x1444019806902f6 0x4600880170162 0x24ba058c4d314b1) (w 0x223c2a4851d09a2 0x292080cbf30a8e 0x17120e9c0170f86 0x76608085410b3e)) (q (w 0x7642a1851f0415 0x5c019810103a6 0x16a20ecc0690162 0x20e405742538a82) (w 0xc4c154c0170b92 0x134c4958823060a 0x24142a188c90922 0x7643e08253162a))) (q (q (w 0x1a401980170202 0xb4c3d041d98022 0x112403485a9120e 0x5c0ec809708f6) (w 0x1e845f0849084a7 0x44129851909e6 0x1f040ec809708f6 0x1e82008c01700d2)) (q (w 0x1a4008818909ae 0x76404b847b002e 0x4600b80691512 0xeb4337862d0bdd) (w 0xab439387210322 0xb743ec80d90536 0x9840dd81bd0e02 0x1c6c008825100d2)))) (q (q (q (w 0x11ec00b87a10066 0x2c220c8c1d9012e 0x1e9c0fd85a100d6 0x1d740ca824d0c56) (w 0x4412880690e42 0x11ec00b87a10e4a 0x36452f81d9012e 0x6242c1825f0e02)) (q (w 0x1c6c00880690322 0x11ec00b87a10066 0x25a0c8c1d9012e 0x61c00881d911e2) (w 0x292008c1910306 0x171c42e85a51106 0x64600b85810876 0x16a20ecca870f71))) (q (q (w 0x134404f82538162 0x14844d582ed0532 0x64400b89eb03b2 0x6444f580968323) (w 0xcc0348011002e 0x1f6c1f580968023 0x1fcc0ff8ae280d3 0x1ac16b854309f2)) (q (w 0x1c8c16f8069066e 0x64600882d1109e 0xb763ee80b103a5 0x1a419881911505) (w 0x646008801705a2 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,220453289410566),(8,118761148514433),(9,846849518089030855946956030024),(11,2064513),(18,118761685926023),(23,626446022704158281875865084041),(25,118211392700545),(30,9335137972722957877392),(36,71636492556932600411832456),(37,13892804747),(49,1094496220117393614),(51,9334975834338937225364),(52,131955959603329),(68,316941969902793790644325793824),(75,16107962497),(76,15101296668),(77,53199119357155448965939336),(79,75264524610579271406387329),(82,103916265373864),(84,846853145309220565352855535686),(87,1139543209560932520),(88,136905372410025),(93,116009685147786),(94,133605830647955),(105,9003029041347177382002),(107,123709823762447),(115,968386083359498375),(118,3099395317538511470598),(123,3984978658960683122726),(124,8929278100440118853688),(128,76473745654661373983580336),(141,8966104026352293486731),(153,48362825760364177378099336),(155,66799055198962212339302536),(156,1139534415615697111),(161,66497856869826268782346380),(162,76171292834334579537576138),(166,9335174031211086225629),(168,229707772936142854),(175,85768416796697),(176,85771571437601),(185,56825306493165181198278796),(188,123709823328401),(189,75264524664632913168072911),(190,911232676960712175905661231149),(192,222104838832168),(199,307042983687456023622700843014),(200,113812943536257),(203,34760417572907545809534986),(204,80274080784518),(208,13356005721448725045327),(210,626468390562259068386314674380),(214,6235751686022261489800),(226,995415378242396298),(230,1693419988130209817),(233,1085471426461630593),(235,747734221765796387574675292166),(236,9335174030110232371416),(239,563013731606028348),(240,128452353101016640017219596),(243,130304208887976),(246,136905372786861),(247,623988277693590458920372224148),(249,284757342233196325944519417870),(281,614091710363161846947312754894),(282,139102986346675),(284,123709487841433),(285,134702590918808),(287,76473708765686172778922184),(293,170432020283414),(297,1121528813937426601),(299,1139547609688113333),(306,16644513965),(309,1062978718233100426),(314,70372099964954),(328,220457719136328),(334,297137346941367964621597106216),(337,101251780625803937663565903),(340,1085497267333693569),(343,13893181575),(347,8929206034605582499975),(351,4908912642396202648349303235002568),(366,1085490668183691393),(372,16711950364),(381,74962330121229603585056975),(391,63140926257732844179407098236942032968),(397,136905372737650),(403,1504246261309063238),(404,1504246261309063182),(405,1504246261309030414),(406,1504245711217672206),(412,9298280542513307254996),(414,12416606359),(432,34457559077345613054541842),(433,129207382007947),(438,128658296430691),(467,1540279456911474758),(468,1540279456911474710),(469,1540279456911376406),(470,1540278906820018198),(476,15101264023),(500,136903761952921),(505,1117015867454570701),(506,75264635291046463315312792),(512,1558296054712647754),(513,8458366497383761163934009743867930),(514,1558296054712582170),(515,1558295504352788506),(517,133055739748507),(518,113643749955257344492765209),(519,1089990971020664967),(536,37480131907821365445066780),(547,75264635376620353927921863),(549,1080977166776893528),(555,12323478996810147258438),(556,12987016787981636993041),(559,76171255918323485374070989),(560,12322888965331752706065),(561,67797402372312750923445173886997069834),(562,34760233285634986286137366),(563,12765628834750780792858),(564,12322906976431257542726),(568,12987084341976316444752),(569,12987084341976316444704),(570,12987084341976316379168),(571,12987084341976047943712),(588,579425457376218529757699653711),(596,1044962122311188519),(598,8523413693231168536710),(601,13577312604388663763017),(603,36573880323514957748928556),(606,166041959661582),(608,16980385949),(620,1121530463943221474),(621,623996742093032377854448730280),(639,1630365194696540205),(645,8892109854235006476430),(646,23112771413865797096608316941458128043909694849115),(653,1058470171004977307),(658,9335151511563211866284),(674,1085497268139008167),(683,1878064824006098994),(685,1040451924875927757),(693,8195009592078595304595239553302568),(706,1139545409590984885),(707,9335169527061702738093),(710,9298276039463032750258),(712,7708187196958688130282974519984208),(731,114852675792889122365546525),(732,114852675792886373519163437),(736,1139543211708489904),(741,1139544860908814445),(743,197366095593494),(744,3539072),(749,544988887400505424),(751,213856219643910),(752,13651153631026661179442),(753,216055242899462),(754,213308745809960),(755,222652312666118),(756,224851335921670),(757,224853617901608),(758,1062942976655351883),(760,16107184225),(761,8855491076864334225450),(762,3547451),(763,13893189793),(765,129207784661199),(767,3547421),(772,3318049),(773,216057524879400),(774,218256548134952),(775,220455571390504),(776,216059672625224),(777,3187043),(778,120960977592459),(779,3187015),(780,139104060407869),(781,129758144315491),(782,8929264586899236511901),(783,70375656734734),(784,2744623),(785,3547439),(786,139104060383445),(788,196819494387782),(790,3547447),(791,4427475311459307946008),(793,1117025214578606280),(794,15100813340),(795,4280162589091381608474),(797,3416379),(798,4612231017210325647389),(800,563003285842886688),(801,218258695880776),(803,3285347),(804,222656742391880),(805,31133086873885327839404046),(806,123709555318987),(807,224306009833544),(808,1121530462130823314),(809,6774587278111916776881606179225670),(811,12322861933837510909966),(812,3383631),(815,3481935),(816,3514703),(818,186372858675272),(820,3449175),(822,3514711),(824,129206173384803),(825,3416411),(828,3514715),(830,222108463186019),(833,36574286156395326617550880),(834,3514721),(836,131947905556559),(837,100949254004974105169363023),(838,2842959),(841,468430990793441302),(843,1508763056686776390),(846,132506923385005),(850,15101296797),(851,3948013103325701865486),(858,3911169165215450349574),(859,37480832969660159670714408),(860,623996742093032377856529334414),(862,563012083009585200),(863,1414199008578387997),(864,123709823770826),(865,34760454700612563551961138),(866,522480785942208615),(874,123708816752797),(876,13872496542763753201752),(877,3449191),(878,121509928083598),(879,9003105606939157643476),(881,563016481593065532),(882,4722929496602325114972),(883,576527280542253112),(884,9187573055923462799541),(885,15200693646216236204092),(886,3440768),(887,3473536),(888,3506304),(889,132505983885488),(891,1080977169931051089),(892,981897978128842767),(893,8265069165717538734161),(894,104580237416055585389600797),(895,131955220553809),(897,7140022271288023457899419850735648),(898,2596455474971368998528150712025120),(900,69521536658088626178605256),(901,1135030266030686301),(902,118211594518681),(903,123155504037921),(904,1094498968762245330),(905,15101264017),(906,118761685925912),(918,576511335945879578),(919,65289927079803932852248712),(921,136905372278929),(923,856730678146176996341057290266),(925,136905372827817),(927,118761685377159),(931,1360118426768850985),(932,12987016787981905813536),(933,1360215745761771534),(941,1094495120471548102),(942,9664602161),(943,12322934001327489499206),(944,576514084792107040),(945,1666395641519759447),(946,3449209),(947,1094503917638443206),(948,119311441690777),(949,563016481593032760),(950,3088695),(951,576514084792041504),(952,576514084523606048),(953,70372502683670),(954,3481959),(955,576527279736946744),(956,1058466873409683663),(957,74961665925842512922214550),(958,118761685901447),(959,123709890977992),(960,166033168400426),(961,127007486189710),(962,166033436835854),(963,63145794622824019616750662465285308460),(964,109411771653780155100643355),(965,12416606354),(966,139104596893867),(967,121504357154906),(968,139104396075240),(969,1139547611231568050),(970,123708548317337),(971,1414268837164187698),(973,977398780709625990),(974,127008023109834),(975,139103321718937),(976,139103322218696),(977,136904768684149),(978,1139531116141191322),(979,3481903),(980,1094495120471548054),(981,120406926311558),(982,14698111110),(983,136904298930380),(984,139103322202272),(985,70375656783886),(986,75264598384044768167788696),(987,4722884447410435317786),(988,139103053766856),(989,3416445),(990,213310893555784),(991,990912324880752787),(992,1139547611231617208),(993,139104395698349),(994,9799065678),(995,270243467983274006),(996,1139547611231699122),(997,1094504467595583658),(998,2842967),(1000,576527278595784729),(1001,9335174030111037726936),(1003,1896072624640409638),(1004,1139547611231748312),(1005,16644964481),(1006,16644833409),(1007,9335169526511208865992),(1008,252227969962131470),(1009,1139539913039519898),(1010,1139544312227045589),(1011,990912328639307915),(1012,13208413754460270542886),(1013,12765709902292852490266),(1014,9335174030110903435477),(1015,118211795427475),(1016,16174620839),(1017,132505715417264),(1018,3481969),(1019,129206173802669),(1020,15503843463),(1021,1414199009651957786),(1022,120410080493651),(1023,3449203),(1024,132502963200105),(1025,132503567728809),(1026,118211392684167),(1027,101716705247376),(1028,8523382168583801094294),(1029,4722911480553876947000),(1030,14429642890),(1031,1914089222441615402),(1032,133605831188693),(1033,1918659564040838266886),(1034,3416435),(1035,166033436753934),(1036,172631043571738),(1037,129207784136843),(1038,8929282597998270988423),(1039,129207784038539),(1040,119311240364231),(1041,1139543212648317098),(1042,139104060407925),(1043,139102985822269),(1044,1139544862318485724),(1045,1139531116342493384),(1046,9150688575523980214422),(1047,13893157015),(1048,139102986403957),(1049,139100838338653),(1050,3481963),(1051,486447588594647066),(1052,139104060407989),(1053,1630362445917413455),(1054,139104597278829),(1055,3416427),(1056,118761685925911),(1057,1094498968963555482),(1058,35063092006408789468790858),(1059,70375925317682),(1060,132506990731465),(1061,170431214977074),(1062,1139547611231781052),(1063,129207314800838),(1064,3408000),(1065,120960977551494),(1066,1013430326775750810),(1067,1139544861244612796),(1068,136905573990505),(1069,123709622509772),(1070,136905573990569),(1071,1094495120404332698),(1072,16644243513),(1073,118211594494102),(1074,13577366650333239574576),(1075,120410617782426),(1076,1040449725315760270),(1077,1058469622188712090),(1079,10470006845),(1080,35063091961364546388115530),(1081,123624987840968476690931730),(1082,121510599164104),(1083,1044953869195321459),(1085,940939013525417482116043333661),(1086,4722848418613416312911),(1087,563003285842837578),(1088,1099011915513651410),(1089,139104597278893),(1090,8634067138824709456076),(1093,7342524800849396482188),(1094,1121515067826962569),(1095,136905372786864),(1096,123709622419609),(1097,16174678121),(1098,32342381650910976496230442),(1099,1040449725517127830),(1100,968386083560824967),(1101,1504253408134668358),(1102,900821639964467334),(1103,32039412254177976394006534),(1104,1139539913509396685),(1105,1139539913509298381),(1106,13893157009),(1107,13577312604388730871887),(1108,12987052816778052313120),(1109,576511335945814045),(1110,120960977576075),(1111,563012083009781840),(1112,123709823844505),(1113,123709554892945),(1114,70372771119130),(1116,1558296054712647709),(1117,596747853951963501626255376520),(1118,13893189767),(1119,508960090381549647),(1120,133605831123122),(1121,15101296673),(1122,238047623168022),(1123,8486475169637500305608),(1124,1035945575932575944),(1126,136904298954967),(1127,130307229155533),(1128,1121523315976634537),(1129,13893189777),(1130,73450914556265487358607560),(1131,8560329705974331457736),(1132,1121530463808970968),(1133,1139547611231781084),(1134,13892935819),(1135,1062978718568890507),(1136,1058472370632253645),(1138,1058469622188753101),(1139,9298276039463033012434),(1140,9335110967620082966728),(1141,1121530461929537689),(1142,16175169641),(1143,15680817959912600256582),(1145,120960977617057),(1146,8707921672962785788108),(1147,15101239456),(1148,132506990280809),(1149,1139544861982859464),(1151,100949475365906288218857546),(1152,12684976266),(1153,73450877631245545411035336),(1154,136905372827879),(1155,1053962173465329862),(1156,9298244509316563935374),(1157,12685041810),(1158,9335151511563212128460),(1159,26297235985448724523532298),(1160,3383424),(1161,195164521971718),(1162,123708816728209),(1163,1116976279061938198),(1164,3394610777814605316122),(1165,87971265175567),(1166,9335137995815588044944),(1167,120960976576539),(1168,1067474072664383649),(1169,1121520016971981005),(1170,1139547609419391129),(1171,118761685926049),(1172,2332742055024220923773504356761679),(1174,579425459663930110101102878920),(1176,544988887132012576),(1177,9298240006267967611082),(1178,12322934001327489499150),(1179,1540284404713799705),(1180,544988887400448032),(1182,76473450479738995181469900),(1183,284758853980834210783664201807),(1184,8634116679520659103951),(1185,1058466322848006215),(1186,28455182449),(1187,76473745650166570851860680),(1188,9335174027361318961352),(1189,139103321718941),(1190,1139543212648267957),(1191,3039579),(1192,544757697290793403921059741836),(1193,118211594018951),(1194,7627077366491404415415201427030088),(1195,118761685926041),(1196,139103053611165),(1197,1666456664415027250),(1198,1008927827197239452),(1199,9335169527061367455961),(1200,563012083009732650),(1201,114852565094406983399596124),(1202,8929206035155875692742),(1203,8929264583050610270409),(1204,1085494518957547718),(1205,1085494518957662409),(1206,1121523315976626377),(1207,118211191816345),(1208,118761685459015),(1209,132506990485703),(1210,1094504467595583665),(1211,76171477315286115515269330),(1212,1094504467595583690),(1213,62476312257366017395436919340032163912),(1214,1139544311555875029),(1215,1044962121573015718),(1216,1139544311555596466),(1217,76473450488742895968469198),(1218,4722803382066648186909),(1219,70371965747238),(1220,1058466873409249419),(1221,1085496717980950733),(1222,1085495069049110695),(1223,7564079388915934544008),(1224,61147003124512628533347499552801423432),(1225,118207567044679),(1226,36271648864101102147436584),(1227,1139545412074275037),(1228,3800421136337515970574),(1229,11879637135),(1230,133605831098514),(1231,127008761258150),(1232,73450951463264434129682638),(1233,1040450275608019079),(1234,9335137998014275797193),(1235,1139543212648243401),(1236,70372771053594),(1237,8929215044004330766538),(1238,8929282601297611768013),(1239,136905372786914),(1240,1612416766616199247),(1241,103367400792108542938767439),(1242,13577366650333038387277),(1243,123709823836361),(1244,1135039612953878729),(1245,1666466566462398514),(1246,70376462188570),(1247,9335169527061703000269),(1248,599233709292125307270466224332),(1249,76473487400253688167121097),(1250,121510733349021),(1251,127008090284167),(1252,118761685827719),(1253,1139547611097555175),(1254,1139539913106628796),(1255,127558852821160),(1256,1139544862318362829),(1257,136905572950073),(1258,76171514204273961841918163),(1259,9187573052624995147992),(1260,132506923630797),(1261,1121528814004502732),(1262,136903762043084),(1263,1121523315976560841),(1264,12987070831177098764368),(1265,8560329705974532849870),(1266,76171514204273961841959128),(1268,1139541013624946888),(1269,139103322202328),(1270,911193692718559914615343013959),(1271,1612416766616059942),(1272,1139540462862180509),(1273,1139539913106366621),(1274,1139547610493419733),(1275,9335174030111171870889),(1276,108208195993507317894889510),(1277,97318256050320),(1279,9335174031210750632136),(1280,1085497268139040913),(1281,130306826453197),(1282,9335174031209609765079),(1283,1013431426757615773),(1284,8117288054694178070667),(1285,76473745663681217957617864),(1286,12766200861180406939674),(1287,1044962122311327951),(1288,1035947225669820618),(1289,1058466323519676623),(1291,1058462474557808840),(1292,129207784521866),(1293,127008090284239),(1294,118761685926035),(1295,9335174029561080512725),(1296,76473745650164371560169672),(1297,103916265373852),(1298,921139219441970303187357958226),(1299,1139547611365736648),(1300,986399382491603098),(1301,129207784562827),(1302,127007486197961),(1303,1058472920723677391),(1304,11275657359),(1305,14020088512500852293692),(1306,4722875442959758254112),(1307,13892698187),(1308,36272091640008665385730100),(1309,13892722759),(1310,121510599155912),(1311,127006881923177),(1313,1932092624492609558),(1314,1117024664621220021),(1315,63140926257734053179022696360545189960),(1316,15772278923),(1317,1121529913046376658),(1318,129206509478030),(1319,1135039612953886923),(1320,129206509478086),(1321,70375925235738),(1322,1139540462661107912),(1323,1139543212648243404),(1326,139104597450925),(1327,1121530463137759433),(1328,73450914551754191149842636),(1329,1121528813870399704),(1330,1089990971155439762),(1331,8523368657784717525126),(1332,1044962120431968425),(1333,9150666051479267909830),(1334,1121528812594897041),(1335,1121523315305160857),(1336,12618090910408166268950),(1337,720662262109593742),(1338,12618090910408166268998),(1339,111225898316026437949849648),(1342,9298280541962477576307),(1345,9335137988668561154249),(1346,9335174027911947329752),(1348,1139547609419415733),(1349,139104932864160),(1350,1049465722005741770),(1351,238048025821206),(1352,1085495068377907400),(1353,9335174030110165246157),(1354,70730278001255868154872008),(1356,37783396502006285545832488),(1357,1058466323519627465),(1358,74962367014719950362837190),(1359,1013428126947156118),(1360,1094503917571096746),(1361,14020102025498287898653),(1362,123709890822301),(1364,133605831155925),(1365,1094503917571219669),(1366,981904030141407378),(1367,126458200178759),(1368,120960977551507),(1370,27506309415048039130251290),(1371,13355929156954645700650),(1372,132506990387373),(1373,1414199009652465693),(1374,1040448076048335047),(1375,1139531116342476954),(1376,12618554794363924963350),(1377,35063091988392191936053318),(1378,1121523865061097589),(1379,1121514518809747640),(1380,972895730300936330),(1381,1139544861915750605),(1382,7969961829223145488518),(1383,8486470663288824971407),(1384,8486470663288824971398),(1385,1094498968963571890),(1386,1094498968963571858),(1387,127008761233542),(1388,130306021105806),(1389,34760233285631686878838810),(1390,986406529988247702),(1391,120410952876179),(1392,68610488280743178509344810),(1393,486447588594548750),(1394,1040450824424702118),(1395,1040455773166624934),(1396,1612398074918617126),(1397,120410415939723),(1398,1040449725651321031),(1399,1040455773166624902),(1400,76473561110659443088392348),(1401,129204025663563),(1402,968390482010407065),(1403,9335174031760506421429),(1404,170432020283430),(1405,127008023109774),(1406,128107534688406),(1408,127008760782983),(1409,1040450275608436886),(1410,139102919409821),(1411,1089992620221554834),(1413,1121528813870399654),(1414,172631714603050),(1415,16711950489),(1417,1049465171377447046),(1418,136905372827849),(1419,1139547611231772898),(1420,129207784546474),(1421,13577731441903123890273),(1424,1094503917571063974),(1425,126458199138375),(1426,1094503917638443174),(1427,995415378779332754),(1428,224308023312483),(1429,601709891971112877298493800648),(1430,1558298803491717149),(1431,73450730012249808406995078),(1432,8634062630277010899082),(1433,8966104026349072146571),(1434,6494015110253986848910),(1435,1135028616763613340),(1436,133605831221461),(1437,133605830893749),(1438,13577348635934797389872),(1439,1085494518957547689),(1440,26599578134329822517215302),(1441,1121528814205984944),(1442,8597223194671640666322),(1443,1896078671618916402),(1444,1139544862318485692),(1445,1094495670428688586),(1446,1139544860908757149),(1447,9187460452737296728210),(1448,199018853261410),(1449,1094503917571219657),(1450,9150666051479267770541),(1451,65894353330339971014918343),(1453,8892398125847945208020),(1454,1121524415823773900),(1455,129207314800782),(1458,8597218685024632193230),(1459,918845935957803149),(1460,123709756276893),(1461,123709488201888),(1462,1013431426891849943),(1463,15101296785),(1464,9187568539678377894089),(1465,13208386729564038815782),(1466,1612345848116207695),(1468,129758144512172),(1470,13355924648408021327914),(1471,13577348635934461796369),(1472,128103306305670),(1473,136904298954956),(1474,13872496542763753201720),(1475,995413729243398294),(1476,111225787599529898527817745),(1477,1139547611231748280),(1481,1094495120403939478),(1482,1094502817254269129),(1483,139103322177693),(1486,170426852622355),(1487,134705208270977),(1489,16107307057),(1490,1630371792169033826),(1491,12081062027),(1492,8855211862487154671756),(1493,106390084321065885076029457),(1494,15101141145),(1496,1067448230181216398),(1497,1824026575072108616),(1498,1837537373954220104),(1499,1058470171944239243),(1500,224853617893416),(1501,224858248519724),(1502,15089999668775872208953),(1503,196819561537634),(1504,1914089222441812010),(1506,1058466873409659027),(1507,129207314800775),(1508,1121530463808970936),(1510,1085496716705767594),(1512,8966135553199758000274),(1513,139104395591853),(1514,1360145916639969297),(1516,1139547611231649980),(1517,1747430194014388253),(1519,199026839224427),(1522,132505983983792),(1523,170432422887465),(1524,117581244339748101895807014),(1525,100949475365906288218857486),(1526,136904298823840),(1527,136904298463389),(1528,3911169165217732329512),(1529,139104396075184),(1531,1139547611231772903),(1532,166029477388326),(1533,14161445043),(1534,1139544311153205436),(1535,139104932864033),(1536,16711950493),(1538,79171347030041),(1539,172630506700850),(1540,66498483964537087903039633),(1541,139104060121269),(1542,1139544861981777981),(1543,42041724006837904197098694317402849483),(1544,1135026959375073312),(1545,127558852329543),(1546,132506654736553),(1547,1612345298024849487),(1548,1049431081818857606),(1549,76473745663672971553325268),(1550,1044962122311016615),(1551,1085466478122467473),(1552,132503232192657),(1553,13825605647),(1554,1360200346827620390),(1558,1121528813870317752),(1559,136355146301483),(1560,132506654679185),(1562,1121529912375025817),(1563,65289853400915678606860438),(1564,1666395090623094871),(1565,14161486003),(1566,222657211752454),(1567,119857237205085),(1568,1139547611097522381),(1570,98967926169768),(1571,128105185681579),(1572,1612351895698735207),(1573,9150666051479267508358),(1575,1630436121720438892),(1577,1139543212648317100),(1580,9150593986187239162008),(1581,55616380669045303061651592),(1582,1094495120403906699),(1583,1139531116342124698),(1584,118211593576471),(1585,9335169526511208923336),(1586,9335169527061703123170),(1587,74962293200719308108980422),(1588,1139543212648317117),(1590,138548934877277),(1592,1085496717645291693),(1594,65289853522512868277403784),(1595,8929291605748087439565),(1597,8117553796213143863435),(1598,1085494518286459078),(1600,626472621950201671078523887816),(1601,15101263905),(1603,932333094131908747),(1605,127007485739146),(1606,1053967121267179658),(1608,129207314800801),(1609,73450766923757856256327884),(1611,75264524642109967430238414),(1612,123709756604576),(1613,534854175943384603354314457224),(1616,37782879880570134352707613),(1617,8965694149300797005853),(1619,1135030266232520905)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2332530,get4 s2332530 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2332530 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9dc08388370e45 0xe342e384f9157e 0x1ee414c83970c4a 0xb7c00b81910022) (w 0x157a173c2f905da 0x22b46468289046a 0x2f64565812f0a46 0xa6423f89ff0aee)) (q (w 0xf9420b8ab11356 0xcc3ed8097086e 0xb9c00b81910022 0xe34505837c865f) (w 0xcc3dc882b1562 0xb9c00b81910022 0x2ac4004432f865e 0x1f7421b88bd0c2a))) (q (q (w 0xb9e00b82e7065e 0x64400b87a10d81 0x201c5e4432f8fba 0x7b428e8299072e) (w 0xb9c4648101120a 0xcc0088191065e 0x17dc545432f802e 0xcbc04b87db002e)) (q (w 0x20d40e584ea865f 0x154a1d9c4850d8e 0xd6c24283b3104a 0x1ebc18a88db0e4e) (w 0x1c6c16f8017012e 0x28f4173871d0066 0xece0c88011065e 0x1674269803d0b99)))) (q (q (q (w 0x5c28e81010a86 0xf617380110066 0xf401982e71259 0x441978191147a) (w 0xf626f87210766 0xf43ed87df1259 0x644019801709be 0x25a01ec32f05ce)) (q (w 0x295c14c87db07ca 0x644008801705de 0x14b42724101865e 0xf439143b38936) (w 0xb742e3403d8202 0x147414c83971792 0x1f7404b8905147a 0xcbc0c88011002e))) (q (q (w 0x43431a43f1807a 0x1c6c1ad8ab50877 0x158411a821e88f3 0xa6c23c8727071a) (w 0x1c47b804f066e 0xb9c38e8297060a 0xf0419782df0202 0xe5400b83f10066)) (q (w 0x5a182c011072e 0x224451e87db123a 0x644008803307ee 0xc141f8803d065e) (w 0xd6c0868ab4860b 0x129414d871b0132 0x170c24987270b3a 0x1ebc18a871d11b6))))) (q (q (q (q (w 0xfc41828a3d0202 0xb9c19782df007a 0xcc00883c10322 0x212452a4011802e) (w 0x104416f88368067 0x2dbc008403d89f2 0x1054083803c8133 0xd5451d83a6807b)) (q (w 0xf460741018782 0x139435486690202 0x277438d8a1105be 0x121413b851d09f2) (w 0x8d424787c90e4e 0x2f2439085110e46 0x6245cf85c705ba 0x1ccc00b82a90a3e))) (q (q (w 0x2643ee8011012e 0x2e7c2e382dd0b4a 0x1ccc154851f0312 0x4404c87dd012e) (w 0x2e7c57b403d802e 0x5c2a382070312 0x1f7400880970e66 0x150403e80488133)) (q (w 0x241c2d08925111a 0x147428885bf0312 0x7644ac80990a3e 0x1ccc01e8017013e) (w 0x1263ee8011012e 0xcdc16f806b15c5 0xa6439182d10662 0x5c27c851d0a22)))) (q (q (q (w 0x1245f2839503fe 0x234a04cc097007a 0x12404c8b15147a 0xf400887dd012e) (w 0x1e8454187128093 0xf402484370022 0x1a43894099802e 0x111422480990532)) (q (w 0x4400b803d0092 0x19aa01ec7190023 0x24fc4d984f911de 0x2df2024c4850542) (w 0x126c34a883f0396 0x2b6a04cc485007a 0x63a04fc35f0436 0x119a080c1cf038e))) (q (q (w 0x19e40c7c273181a 0x2df435786ad0bea 0xb942d6809f0202 0x1ffc1c585528323) (w 0x2df41ab86a9112a 0x43c2ef81010f7a 0xa7c15281910222 0x14ac00b85ad0132)) (q (w 0x266242803d012e 0xff4512838b1089 0x40627286a90ffe 0x63e08881cf031d) (w 0x100204fc10f013d 0x193c1ab84070202 0x63c04f85e90da6 0x127424d8015053e)))))) (q (q (q (q (q (w 0x1ab42fa86db0cf2 0x26427286af0d52 0x14742a184af0b3a 0x12438d89dd060e) (w 0xf0400b85ad090a 0xb943ee858f012e 0x18c4e84015807a 0x15dc55486df13ba)) (q (w 0x5c38e80150e4e 0x5604b87dd0022 0x3043c582d70b45 0x15dc3e4855d1416) (w 0x168c12880f88093 0x54024852b0b1e 0x25c24787210e46 0x2a5204cc0170fba))) (q (q (w 0x26204fc7b91526 0x2c541ef89c10b7e 0x27c149829505ae 0x1c8c24780150092) (w 0x25c3ee8011002e 0x143455640158e42 0x7442488561000e 0x13d4278871d0462)) (q (w 0x1ee463885c50512 0x167420d84510626 0x295c28887911526 0x4400b8015134e) (w 0x270200ac0970fba 0x3da024c5770b7e 0xb44255818b0396 0x74c2e383950532)))) (q (q (q (w 0x124c2bb8b8b036a 0x1c8c4ee89e30906 0x1e440ff84f90a3a 0x54262888f120a) (w 0x25c3ee8011002e 0x1f2461d855c802b 0x1c8a04cc7dd002e 0x9dc63482730396)) (q (w 0x9c204fc097002e 0x139435785f50876 0xb9447b8aa90906 0xf400888850e3a) (w 0x9dc3f284f90e46 0x158410783950b8e 0x5c14b8a57072e 0x1c02060c38d002a))) (q (q (w 0x10ec20340f781b2 0xb9447b86670ce6 0x1c9c1ad8723007a 0x1c741e9871b0182) (w 0xa5c1c68a57110a 0x5400b8011072a 0x40621d883681f3 0x1c9c07c80f714e1)) (q (w 0x1c6c442871d0182 0xe541c683e714ae 0x4400b829707a6 0x278a060c0150782) (w 0x3e614c885b05ae 0x10020c7c4371381 0x13e4339895f0836 0x26cc49f835b0cce))))) (q (q (q (q (w 0x1c6c0c7871d05ca 0xf0400b885b0e42 0x1c8c0088719002a 0x64622489be831f) (w 0x295c0c7849301f1 0x30400880170322 0x1ebc0c7c0150e4e 0x112454941b5802a)) (q (w 0x540c78017036a 0x5c24a8c62831f 0x63c2a6831b0182 0x2ba0dac2d7002a) (w 0x20e40da87210992 0x2be2a180170b92 0x1f820dac2a10c95 0x6d439084ab0316))) (q (q (w 0xb5c00887190782 0x2184060829905a2 0x224442d871b01ee 0x540c7854d0636) (w 0x2bc28e88910e02 0x1fca0dac015002e 0x4406b81b503fe 0x2bc28e80c10532)) (q (w 0x7da057c015002e 0x139435786230396 0x13e424181ff0316 0xcc07c87f30956) (w 0xb9416882d70182 0x112439184370e3a 0x5c05787a1134e 0xce00880150e32)))) (q (q (q (w 0xcc24789970dbd 0x10dc09c89a705ae 0x3040c780af0f42 0x17ca019c015002e) (w 0xf9414c844916de 0x5401980690fb6 0x2be26f81cb002e 0x197c014829b064d)) (q (w 0xdc3e386390316 0x3dc0c182191032 0x1bd414480090692 0x2dbc0a38149023a) (w 0x1c9c392871b07de 0x20e44d582f505be 0x219c097810704ee 0xf6c63b85c908fe))) (q (q (w 0x1f6c1f282990892 0x5c00a803300d2 0x2aba01bc0af0e3a 0x1bd41a48b41094a) (w 0xdf4002879b16de 0x170c2ce803706aa 0x124c4d58c7705be 0xf6c38d83c10022)) (q (w 0x1f6c1f282990892 0x1c7426f801500d2 0xcc3928017015e 0x236c4908a8a806f) (w 0x1f6c1f282990892 0x5c00a803300d2 0xde057871d006e 0x3dc241821908c9))))))) (q (q (q (q (q (q (w 0xd240f9872113c6 0x445b786f51846 0x1c9438d83ef0782 0x1c742e1859d0e4e) (w 0x112428b88db135a 0xf9414c83db002e 0xdc39180690fb6 0x5600a8033007a)) (q (w 0x5a019c0111849 0xde04b801513d6 0x1a600a847b012d 0x2be0088c230655) (w 0x1d740e08c2303f1 0xeca060c01109ea 0x30439182e5090a 0x1974311883f0db6))) (q (q (w 0x16fc05786630cb6 0xa6c16983490b42 0x1c9c4b287210dea 0x111403189670e26) (w 0x5400880170f42 0xdc38e8725012e 0x2ba06bc0690fb6 0x1bd41a480c10c42)) (q (w 0x1c8c151868a8183 0x443908aaf0182 0xd6c39286f50692 0x1c7406b871b0e4e) (w 0x253c3b140c1806e 0x1c1c2d085650dfa 0x16b43d0844d0996 0x1f6c2f88015002e)))) (q (q (q (w 0x3e601b871d012e 0x159413b810d0c6d 0x1c1c00b85c30b92 0x25c00a847d02d6) (w 0xdc38e872701f2 0x35c38d80c101f3 0x1e842df8a5e8183 0x1f6c00a801700d2)) (q (w 0x125c29d4069812e 0x1aec3ae80330aa6 0x196c32c8623102a 0xd242b280af0cc6) (w 0xce27c835b0dea 0x196435d875d0a75 0xcc2d084af015e 0x13e40348721155e))) (q (q (w 0x5400887270182 0x1c6c01b871d0fb6 0x1c9437a834901ae 0x2bc24186968067) (w 0x287c3908aaf1836 0x1bd41a480370022 0x543ec84af0e4a 0x23ea057c0170fb6)) (q (w 0x132c3d08947119e 0x1f642bb80af17ee 0x1f6c00a80170066 0x25c38980d7012e) (w 0x1a342004033802a 0x306150835b064e 0xc9c0ca8a8f0cc5 0x2b1c14d80d504a2))))) (q (q (q (q (w 0x30438d896515a2 0x1c743ed854d06fe 0x5438986f50692 0x1e8420d82df0e4a) (w 0xc00b8097088a 0x4401b81c5000e 0x2ba019c4950066 0x1254019872700c6)) (q (w 0x25c38980370022 0x3e438d4033802a 0x132c3ec896700d2 0x1f6c3d080330e42) (w 0x5c00a8097006e 0xce00a809708f6 0xee201bc08302b1 0x9442e74069802a))) (q (q (w 0x6542428ac70942 0x124c5318721118e 0xa6c2a680110e46 0x541dd80d5076e) (w 0x30b42c18262812f 0x26944fb88c711b2 0xeec03487dd012e 0x4400b871b12ae)) (q (w 0xd6c1aa8033002a 0x2be5b285a080d3 0x10ec24040c191b2 0x231a06bc0150fba) (w 0x269404b40f9920a 0x54008801701f2 0x13d40038300812f 0x20a43c6878b18e2)))) (q (q (q (w 0x123c11781890a22 0x157426984c50ac2 0x1c9c3e087d90aee 0x3e600a8011002e) (w 0x12bc43080f70d25 0x54240816f0f22 0x115a097c7dd002e 0x4421d84050d1a)) (q (w 0xb9400a87dd0902 0x1c4c09781478e46 0x212439082a10836 0x11ec031871b0f42) (w 0x1f740198015002e 0x3e4393801107f6 0xcc1aa83fb00d2 0x2cc11a80ce825f))) (q (q (w 0x11142be839f0ac2 0x106c38981468167 0x543ee851108f6 0x1a407c8017025e) (w 0x33e019835507f6 0xa6c1508c7d0e41 0x2e5c0598299019e 0x54240816f0e4e)) (q (w 0xfec03480f90fba 0xcc097851d06aa 0x249c38d40b3802e 0x3e43ee84810166) (w 0xcc00a83fb00d2 0x10dc479406986aa 0x5c3ee871d0902 0x1f0c14440b3802a)))))) (q (q (q (q (q (w 0x260c00b88390b92 0x5c00884150232 0x33c58a87b8819f 0x2cc00b871d025f) (w 0x2a14019835500d2 0x1c7406787b909a2 0x5c1aa80690166 0x1f72034c033002a)) (q (w 0x2a1400b8033025e 0x5c06787b909a2 0x2ce3ee8033002a 0x1c842b284851089) (w 0xa541be896b0b42 0x124c393872309f2 0xb7c3ee80150fb2 0x144428e8303000e))) (q (q (w 0xa62067c011002e 0x5428e80cf13ea 0x16aa067c0170fba 0x1ee42c085c71446) (w 0x2c143ee80150532 0x542d0412f802e 0x1b1439041478fba 0x51c2b2804912d6)) (q (w 0x124c067812f052a 0x5400887d90e4e 0x147428f84f90fba 0x12600b85110e46) (w 0x1c6c15082190d85 0x1c841b28727090a 0x134426282991416 0x14443918049095e)))) (q (q (q (w 0x1f7403480330a3a 0x65a024c0b3002e 0x127427580ab0086 0x1dd441a809f04de) (w 0x72c36586c70bea 0x9dc24281d50aa6 0x1c9c2b287230312 0x27444c588390b92)) (q (w 0x1ee450584910e42 0x134426984c51292 0x150c00b87dd095e 0xcc03480b30092) (w 0x27e2a180328093 0x1604055c2bf06f1 0x4400b88db0b86 0x13142688049002a))) (q (q (w 0x2ce3ee8033013e 0x2ac3e081d31099 0x134c26280b3071e 0x4400b809f09a2) (w 0x1243ee8033002a 0x5c04c87c0813f 0x30f204cc7dd002a 0x1b4424d8407054a)) (q (w 0x1ab42ba86db0cf2 0x121427288450d52 0x160411180990e4e 0x624390848f0702) (w 0x134426984c50532 0xcc00b85ad095e 0x1c8c17287dd0b1e 0x12143d188448133))))) (q (q (q (q (w 0x543ec872705ca 0xde2055c0170fba 0x1fb425282990562 0x1f6424980ab0e42) (w 0x147428887230132 0x5c04f84f90a3e 0x1f740348033002a 0x298a04cc0490e3a)) (q (w 0x5c48285110926 0x26407c854d002a 0x27e01980490fba 0x24f4189873b0551) (w 0x1f74008801709e2 0x7a447c8ac28167 0x1c6c2b281890542 0x25c2e485c31072))) (q (q (w 0x1c8c2428069002e 0x1c842a684910166 0x1f7404c80f9013e 0x1f7439d80330092) (w 0x216449440cf8066 0x25c438871b0aca 0xb9424280cf0836 0x1a400a80b30e46)) (q (w 0x27c24887210e3a 0x1f7404c80f90a9a 0x1c6a04bc0330092 0x1b6c24d82a10182) (w 0x139425785650d52 0xb9424280ab108a 0x25c27c85110e46 0x26407c809f0e42)))) (q (q (q (w 0x5c3ee80490e3a 0x1a401980150022 0x1f4c542847a8093 0x12400b80150066) (w 0x1243e980330a86 0x25e00b80150066 0x151c3e184d50415 0x139427c85c50a86)) (q (w 0x1243898033090a 0x19dc41a8017002a 0x26603482e50802 0xeb4126829b0951) (w 0x259c38d886101ee 0x19a404c8721098e 0x100433d86750c5a 0x270c391849305ca))) (q (q (w 0x1a4008841b0f42 0x54019848102de 0x1c742a68049002e 0x4042404099812e) (w 0x9dc17280150092 0x170c2e3872309f2 0x5c01980991052 0x35c20340998e3a)) (q (w 0x12142a986c90cf2 0x124449e872305ca 0x6440348011092a 0x5c01980490a9a) (w 0x2642b280970e3a 0x16fc42487a0813f 0x27c39080ab88f6 0x5c0198049002a)))))))) (q (q (q (q (q (q (q (w 0x5c00a89eb0132 0x2b8436f40998092 0x106c21b84450e3a 0x5400b847b0156) (w 0x1c9c0e5804900d2 0x2fca04fc0330132 0x11ea055c51112ea 0x1c8c04f8b930466)) (q (w 0x441dc814b0156 0x5401980490902 0x25c04c8727002e 0x10dc24c871c812f) (w 0x2e5c034847b0836 0x5c00a80490e26 0x3dc1d6409f812e 0xa8424d869b0cda))) (q (q (w 0x24f403184830e36 0x1e4421b8449095e 0x25c390809f08f6 0x1a400880990e4e) (w 0x54019848102de 0x235a008c049002e 0x147c4f84015898a 0x23444fb8492802f)) (q (w 0xf2019c4d30fb2 0x7b40c440118022 0xf646c85830066 0x147c05885830311) (w 0x1262a185a90b42 0x124269851f0311 0x1bb436d8bbe80d3 0x134c0c440978022)))) (q (q (q (w 0x1b7414c40998092 0x1ac2e285c90b02 0x4437787a70e96 0x208c02481ff09a2) (w 0x78c3e1884d0922 0x1a603485470132 0x313a04cc3131179 0x13e40088851107e)) (q (w 0x1ee42e3409f8a22 0x169404f8c0a8157 0x2bc204fc0690b06 0x2f643da89590f42) (w 0x169411b80ab013e 0x134c0348583124a 0xf601e804909a2 0x208c63881e50b91))) (q (q (w 0x1ffc37640498a3e 0xf438c40698aaa 0x27e3fa86ee807b 0xeb2058c4251945) (w 0x155c42840b38cda 0x33e17c84188183 0x11fa06bc80f0ddd 0x195a07cc795154a)) (q (w 0x31409e410185ca 0x51e25185a0825f 0x5262d0823b0b51 0x1baa0c7c8350ddd) (w 0x64627d85d51222 0x1e7a0cbc3e90f81 0x1f45af41b582de 0xcdc1768abc839f))))) (q (q (q (q (w 0xd4c23a41d3866a 0x7ce1f688b283b3 0x11da0fcc1790f42 0x108c202421b868a) (w 0x61c2c185248467 0x3e60ba80f88477 0xa20bac6610de1 0xb9406b42638056)) (q (w 0xf0c1e2864e81af 0xa7e0ba868a84e7 0xa8e2eb842d0edd 0x1bc2119c10d0465) (w 0x28f2154c2a11486 0xafe19a833705a2 0x1c2216bc3d91901 0x13aa16ec8cd07b6))) (q (q (w 0x23142e8418f831e 0x9d610c827485cf 0x261a176ca570079 0x144c0bd42f58022) (w 0x314c0f18bf282f7 0x79427941e39046 0x2dc3df41e58b92 0x2fcc0dc87908607)) (q (w 0x3fc16c8874860b 0xfb411f40fb81f6 0x4c409b430787ce 0x160441085a88263) (w 0x121403441378b46 0xc6e1a286bc80d3 0x1c6a197c31716cd 0x4437843579582)))) (q (q (q (w 0x16941c8837e86bf 0x1bec3a2437994ca 0xbf424943918dee 0x2821d6cae710d2) (w 0xd24195405d80ba 0xb1416485368767 0xf9606c83aa8773 0x1a439343e78792)) (q (w 0x1a600887230e42 0x2aa1f6c3c70db1 0x11ca055c2950b02 0xd9455f43f1878e) (w 0x132c3dc4423852a 0x115e2bb855c8877 0x282221ac4351159 0x17740ec446582d2))) (q (q (w 0x86e2ee821a83b3 0x31ea23cc5d30b6d 0x109465044998fce 0x12a614988988937) (w 0xc1a22fc8a108bd 0x1754372430787de 0x1356008891687df 0x28d226bc5d91015)) (q (w 0xf6c16b44e58bba 0x171c18c884c85af 0x47415d80088a1b 0xdc462e8b93077e) (w 0x271c15d8a6a8a43 0x149613f85b88a47 0x111a19ec33d0ac1 0x14a447a44478af2)))))) (q (q (q (q (q (w 0x151c62385428a4f 0x4fa296cb190a26 0x151425341ef83de 0x96c373453b8992) (w 0x154e5d381d08a8b 0x155e5ec81f111b5 0x162e19489350df5 0x1cba070c0e118b5)) (q (w 0x15fc5a6459f8ed2 0x16de15083a68b57 0x16e620b8b070831 0x79e27881e709ed) (w 0x14d4199829b093d 0x187c3c0819500d6 0x13c64db86328667 0x2a4227bc3731439))) (q (q (w 0x1a2423845cf872a 0x175e1aa83a88ba7 0x46a0b0c1610e3d 0x23440f3411b85fe) (w 0x15ec26c45d9891a 0x17be17989dc8bbb 0xeec20a80b70011 0x2d2c1b8802505fe)) (q (w 0xac0b680fc816f 0xc9c18486528be3 0xc9e2ee81e68613 0x11cc23b83411769) (w 0xa6428e85c88be7 0x36c40945f792b2 0x2daa30ac25901ba 0x173c4f24621922a)))) (q (q (q (w 0x86431e4625898a 0x1bc10289988c4f 0x1c8453b87288c57 0x21f231ac0110e4a) (w 0x4442846378022 0x18f600887b68c73 0xcb2322c0111155 0xca2325c6ef0cbe)) (q (w 0x147c424432985ca 0x196626587a08caf 0x26a232dc57710b9 0x209c3b1465d8396) (w 0x198e40a863b1032 0xa6c55784cf0ecd 0x199e42d8966899f 0x1e7419b804f14cd))) (q (q (w 0x2e8c5c4466b8efa 0x22e2337c7250dea 0x19d61ad8a710f9a 0x187a33bc005165d) (w 0x2e7233dc1c900e2 0x68c24e467f81b6 0x14640f241a38356 0x5ee14b817a83cb)) (q (w 0x2f643e0865b0149 0x196e24680bc814b 0xf5e1b383d70775 0xac45a98ac9133d) (w 0x2aa45664687891a 0x2ff2344c3671182 0xf1c3b8468b889e 0x1a4e0e587808d1b))))) (q (q (q (q (w 0x1a565098a9b0531 0xcb234bcaa50d49 0x440ba46998cc2 0x1b6c4d885488d37) (w 0x1c943d986ed03fe 0xa84008869b0766 0xddc08e80ce8767 0x20a34dc7190f8a)) (q (w 0x20345c946a59602 0x44591864a8d53 0xa64267864a8d57 0x123425688431462) (w 0x106416f86a90d56 0x243d6837710ce 0x1ac008807b00ee 0x1a9435544ad8642))) (q (q (w 0x1a6c190806b095a 0x305a267ca1905be 0x123439086ed0db6 0x4400184cf0906) (w 0x192e38d80050f8a 0x133e246881f099d 0x1c1c3218479148d 0x13d421c865509f2)) (q (w 0x13438f878f05d6 0xd1c19f83430072 0x106c19585b70012 0x1984336835506ee) (w 0x1bc420c84170dc2 0x2c8c35582df1222 0x55432584cf0e42 0x137c2a6806b0e36)))) (q (q (q (w 0x12b437a83fb0022 0x2ccc35440398d36 0xe41b889530f5a 0xbae1d986f48073) (w 0xc5438f82dd09e1 0xb7c180887f0526 0x58c60842dd8e3a 0x39c42d87010e3e)) (q (w 0x1cac16e84f50a26 0x7040ff8ba317e6 0x44035861f0f66 0x7c59087210006) (w 0xe4031807b0dea 0x741de83c10102 0x764a983550042 0x1f1400e82eb0e35))) (q (q (w 0x1c84002806b00f6 0x7600f80211642 0x1dfa0b1c37112a5 0x155c05241f383e6) (w 0x1ddc1d2824c814b 0x127424586911776 0x174431686ef0eea 0x1f043d783f485bb)) (q (w 0x30620cbc577032e 0x2d4c14c42eb837e 0x10842ed433f9556 0xece17289188687) (w 0x5621fac3d11261 0x50220cc07b01c6 0x1c02d80d1047a 0x1c945d1886481a3))))))) (q (q (q (q (q (q (w 0x27e04f853e88f3 0x143207ec38d01f9 0xbbc50c44ad8aee 0x13c633683a8899f) (w 0x1c7c37a84590e49 0x3f61c980fc88b3 0x237a286c7f704d5 0x237402b42fd85fa)) (q (w 0x1e402582f100be 0xb6c0df84dc8097 0x45c03b815880af 0x1e603e8afa80bf) (w 0x6fe3a98c2f0765 0xb6e56b83b51339 0x19ac4a08b531479 0xcc603182b50662))) (q (q (w 0x15e41dd833d0b49 0xece14c833d86ce 0x2f34177869d03a1 0x94e26982528c97) (w 0x241ba80e9112d 0x134e57d808100fe 0x219c07580e90f55 0x50a32ac3710a42)) (q (w 0x17a0a1c21f1216 0x51c1db405f82d2 0xa6422383b6828f 0x128c388444793ba) (w 0x2e41df466b876e 0x128e2ae85610946 0x19ae251859d0cd5 0x3262310c1770c41)))) (q (q (q (w 0xf1c1d5469b8f2a 0xb7c3f546a58542 0x1aae12d824c8d53 0xf92151c3450545) (w 0x6e453443e58796 0x1ab608687068373 0x190c10a83590ab1 0x1adc35886b30bbe)) (q (w 0x7740d485310a1e 0x261c164803f001e 0x17443118b7303fa 0x214440a86ef0eea) (w 0x3e242818f0616 0x15520fec2810dc5 0xb263ff82158432 0xc2e1cd838f0ac1))) (q (q (w 0xcc20bac17508d1 0x1f621acc47b086e 0x22d2234c0a50cb2 0x2f7a287c5d50502) (w 0xff406045d589f2 0x159c10c86e3137a 0x1abe59087268c87 0x1ac620e841f0f79)) (q (w 0x342359c0d108c9 0x34608b84650732 0xeca1ccc4ad0e4d 0x19444543b393ba) (w 0xa6415588a4895b 0x1af658b87268d6f 0x302360cad30e4d 0x1b0e10c8275123e))))) (q (q (q (q (w 0x11fa0d2c4370349 0x1c6a09cc4810272 0x319c03146c586b6 0x158c39346c78eb6) (w 0x1b2648187268ac7 0x158a365c15104dd 0x15461aa84830aa2 0x1c9a36ccc1d094d)) (q (w 0x106c33146dd9342 0x1b7e16884aa8cc7 0x236a371c7930e4d 0x132c36f46e580c6) (w 0x1bae4ee8a888dbf 0xcb2315c3490c55 0x19dc39346f185ca 0x69622481a48cef))) (q (q (w 0x1ba60f686e90311 0x15c26e81bd0209 0x27e008809e820b 0x6f60f581e912a1) (w 0x9d410c81f505cd 0x1f2c39341f58022 0x137624685dc85cf 0xf442a288330ec1)) (q (w 0xdc439346f78022 0x87610e872686e3 0x1c9a2bdc57b0e4d 0x157c393457f8afe) (w 0x15762ae87268abf 0x1c9a2b0c5610e4d 0x15342c4448d891a 0x124e2a684928b13)))) (q (q (q (w 0x11da1bfc54d06fd 0x4423944778022 0x15de2bb872688e7 0x16622bec57d0e4d) (w 0x442cd45998022 0x165600885948b37 0x1c9a2cbc0110b2d 0xdac393436786ce)) (q (w 0xdbe1b7872686d7 0x1c9a1bec54d06f9 0xdd4393437786ee 0x14f6008853c86eb) (w 0x16f229bc0110a6d 0x4429c45bd8022 0x11d600884748a73 0x16ea238c01108e1))) (q (q (w 0x153411045bb8022 0x15e62bc87268443 0x1c9a29fc0110a7d 0x153424846fb90be) (w 0xce62a683388923 0x1c9a37ec0110ec1 0x239c39347119086 0x1cbe00887728e2f)) (q (w 0x1f4239cc8db0e4d 0x1f94393473b8022 0x1d164bb87268e7b 0x1c9a3a7c97d0e4d) (w 0x4448847518ece 0x1b9e00886e68ea7 0x17423aac01112a9 0x4437645d18022)))))) (q (q (q (q (q (w 0x1bbe00886ee8ddb 0x1c9a3acc8110e4d 0x4443d475d9182 0x1d9e2a689e48ec3) (w 0x259a3b9c9790e4d 0x44523477d8a9a 0x1d6e3ad87268f17 0x26aa3c8ca050e4d)) (q (w 0x275c39347938a9a 0x8fe2a6823e8f2b 0x1c9a3ccc54d12bd 0x15345b8479b953a) (w 0x1e9e55587268f47 0x1c9a3d5cad50e4d 0x443b844d989b2 0x5160a287268ee3))) (q (q (w 0x1c9a3dac01112f5 0x153420547b794c2 0x1efe59c87268817 0x1c9a3e0cb3b0e4d) (w 0x163439347c78f92 0x1f2646a87268b1b 0x161a3b7c0110edd 0x213439345878a9a)) (q (w 0x1f364c087268f97 0x1c9a206c0110819 0x267439347cf9716 0x1f4e00888b48fa3) (w 0x1c9a3eacb930e4d 0x4442347db972a 0x1f864ba87268fbb 0x1c9a3f2cbd10e4d)))) (q (q (q (w 0x1c9a201c0110806 0x444c247e797ee 0x5f6008817c8fdb 0x1eca3f9caa10e4d) (w 0x4418747b38022 0x1fde00889a8861f 0x26f2381c0110e05 0x44382480b8022)) (q (w 0xbee2a682fa8e0b 0x1c9a407c54d1059 0x2cac39348119102 0x1dde0088776902b) (w 0x117a40cc0111545 0x1534632445f8a9a 0x103e2a6840e9043 0x207215bc54d056d))) (q (q (w 0x44044481d8a9a 0x2f605e87268113 0x187a031c0630e4d 0x324c393461f8022) (w 0x1cb6008872c904b 0x2c639380110161 0x1c9a413c54d13a9 0x1f64393445788ae)) (q (w 0x5360a687268fb3 0x1c9a13ac01104e9 0x44154482d964a 0x63e008818e8553) (w 0xa7a06bc01101ad 0x441f8429f8022 0xde62a6837887e3 0xee2034c54d00d1))))) (q (q (q (q (w 0x153453243b98022 0xc1e2a683069067 0x302290c5210e4d 0x15341d640c18022) (w 0x14960088524875b 0x16e241aca4b0e4d 0x155c39345b98a9a 0x174e00885d28aaf)) (q (w 0xcca05bc0b70e4d 0x176439343338022 0x199e2a686668bb3 0x1c9a2d5c5ab0e4d) (w 0x4452945dd8bba 0x15160088544906f 0x1c9a2f9c0110be5 0xc9c393411b8236))) (q (q (w 0x19ee008867a864f 0x1c9a198c3310e4d 0x1a1c393468b8d16 0x65e0cb87268d0f) (w 0x1972312c54d0c49 0x196c393465d8022 0x128e25187268cb7 0x1c9a19fc33f0e4d)) (q (w 0xe439344d389a6 0x111e22387268073 0x1c9a00ec01d0e4d 0x29439342db85b6) (w 0xcf619e8726814b 0x1c9a344c6890e4d 0xf5c39347a98f52 0x195632a872687af)))) (q (q (q (w 0x1c9a335c66b0e4d 0x4416e416382c6 0x15362a6861c85bb 0x3a30ec0110d19) (w 0xc2c393400f8022 0x5d600881748617 0x1c9a1acc3590e4d 0x44321446988d2)) (q (w 0xece1d987268c87 0x1c9a008c0110d85 0x1b94393468d8d8e 0x1b1e37487268d87) (w 0x1c9a372cc350e4d 0x7cc0bc44dd89ba 0xebc16c802882f3 0x18d2014c77b07f2))) (q (q (w 0xd5450641f38dfe 0x18d61b88b3087f3 0x47608e83731011 0x161230cc41b0c31) (w 0x16162e485c70a3a 0x121637784851781 0x1c8c38c849b0e0d 0x1ba610c80688937)) (q (w 0x1c9e3908c490e45 0x202638c86ff02e9 0x20da421c2190e5d 0x159437348458432) (w 0x43431e48478ac2 0x214620d86fc909b 0x7f242cc29318b1 0x10fc3c9485f885a))))))))) (q (q (q (q (q (q (q (q (w 0x1e4a21fc29705e6 0xdf23c9c411071a 0x19a43764865816a 0x304c1d5486994e2) (w 0x21c60f4828a90db 0x52243ac20f0ac1 0x1dba43cc25309a2 0x1e8438f487b8842)) (q (w 0x21f629d89cf098e 0x58437e83c70e51 0x21244ac888188d6 0xcc42a3871b040e) (w 0x21f643e85770836 0x155c3e581e90b81 0x17063ed85428aaf 0x1a0c38c83470de9))) (q (q (w 0x150c257871f078e 0x1c7c1e386fc8d07 0x106c10381610e52 0x1c6c2a384370886) (w 0x147c3dc85c10a3e 0x1f6e3e185c88b83 0x147c2ab851f0b82 0x170628f8b148aaf)) (q (w 0x221e0ff806f0f65 0x1f6a444c5c10f71 0x161a444c8890a3e 0x155c444888d8f86) (w 0x222614385868aaf 0x1d94448c8ed0b2d 0x1ac3d948958dda 0x17142b288949133)))) (q (q (q (w 0x2f4a44ac7290a3e 0x112414c48ab840e 0x147c55c8894915b 0x2bf44b9882e912b) (w 0x18c19886330a86 0x20be28f85870b92 0x161c3f284f5091d 0x2564026804f1092)) (q (w 0x18410f814102b2 0x13628f8187022e 0x1342c3c8ab02c1 0x56c2ab882f0012) (w 0x19c07d813e809b 0x22ac0b080c5022a 0x56c44a886104a2 0x1c641a385da80cf))) (q (q (w 0x5c20d8959055e 0x1c6c37a81610e52 0x3ee38f8557105e 0x1ec015809b0241) (w 0xc07d82070832 0x21842ab8067009a 0x172026c89502b6 0x1d2a02ec20700ee)) (q (w 0x188c046809105fa 0xaa42e885db0e32 0x106c4ac88490e42 0x45c0308141078e) (w 0x17437a81610e52 0x35407180df0012 0x1c6c430851f009a 0x225438f8557105e))))) (q (q (q (q (w 0x56c430879f02b6 0x2802026c7c3112a 0x256400b405d89a2 0x20da02ec51f00ba) (w 0x152a030c141020e 0x1df4362406789a2 0x19c44387210182 0xfa401e85c50aca)) (q (w 0x1bd438e845112b2 0x17410c8c050e02 0x1f0c3e585570b0e 0x2d0a01ec04d0a3e) (w 0x1c8c374806103d6 0xf42e689f30aca 0x161c28f87cb0432 0x1c7c0ad804d0f86))) (q (q (w 0x256201ec04d17fe 0x25a200bc0170b82 0x1a4c390404d92e6 0x18600b888880bb) (w 0x1c6c03182ab0d19 0x17dc37e83f10782 0x1d4c340868b0e3e 0x1842e4841b089a)) (q (w 0x155c01e82870a3e 0x5e00b8729002e 0x147c34588490bed 0x5e0308017050e) (w 0x1b6c033cbbf0e41 0x150c04dc4af0dda 0x3114411848305ce 0x60c0c3801717e6)))) (q (q (q (w 0x1ba200bc51f00c2 0x9dc41185c50aca 0x43413a880b0382 0x12442ab851f0e3a) (w 0x1c72030c0170e0e 0x147c48240fb8d5a 0x6fa030c061111a 0x43638c871d0d06)) (q (w 0xf40868a8d10f9 0xc4c638841b040e 0x18cc198871b0a86 0x1154030895d0f96) (w 0x17242ab85c50736 0x5c28f8bd303d2 0x43600b855701f6 0x436086856514b9))) (q (q (w 0x16410b806d113d 0x10143d988870392 0x1743c0812d04e2 0x1c1c07d87210dea) (w 0x17fc2fa86730e3a 0x155c2e886390c46 0x7fc20d8017007a 0x1e8201ecbd3040e)) (q (w 0x1f6c086803d0cae 0x2244394403d8a3e 0x17142b286ed0eca 0x147c01e82770f96) (w 0x2eb4430405980c2 0x1843e587a100b2 0x147c01e82770b92 0x176440871a80b3)))))) (q (q (q (q (q (w 0x17141cd87df08a9 0x17242ab805912ba 0xf413b87cb002e 0x172086c0610a3e) (w 0x106c38f810d0662 0x155c02c8547040e 0x9dc3e580170b92 0x5e030851f007a)) (q (w 0x11c201ec5090b79 0xf1c26b40598696 0x1861688ae480bb 0x21a2086c08d0f09) (w 0x4b6125871d01ea 0x3dc096862d0ba1 0x4b622187010e36 0x18dc2ac86710e45))) (q (q (w 0x714406886306aa 0x1ffc38c871d0836 0xb641db41bf8dda 0xdfc0f4c09d1116) (w 0x6fc003807700b6 0xa6460286b70432 0x11340ad87010e3e 0x4b42288443089e)) (q (w 0x1c040af871e825b 0x1c6c07b867482bf 0x1bd438983c110b6 0x1c1c380878f02ba) (w 0x1124235841b0b5a 0x22b2096c12d02be 0x584222812d175a 0x2f405c87d4837f)))) (q (q (q (w 0x21d205cc7ab0d82 0x124c36c41eb8aca 0x4a143c88f098a 0x44413a42af86b6) (w 0x886118822085a3 0x302019c0330291 0x325c53e42e786b6 0x21bc3954015802a)) (q (w 0x18f42d980c08833 0x111610c835b1016 0x2b5a059c0b306bd 0x1024593444d891a) (w 0xd5406a80b28813 0xed61da871b0536 0x113e2468a2b0011 0x55e0ab83b5066d))) (q (q (w 0x17421dac37f00c5 0x11041da44518c46 0xd1c19544d1852e 0x177c13c8bda89af) (w 0x86408581090fba 0x14260c68193108a 0x136a28fc0d90d55 0xd5437144db9006)) (q (w 0x1cbc336820f0752 0x2922a5c0d906be 0x161e1e085578836 0x17ea2e0c9dd1435) (w 0x143e845c5891a 0x12343df45cd891a 0x2d6c3f085468bef 0x17dc1bd86870f36))))) (q (q (q (q (w 0xc00287510b9a 0x167432682988b9b 0x136426583270af2 0x1d440d9848d0b9a) (w 0x1f420d9c44d0d5e 0xac4180800706f6 0x2c643f98299055a 0x11ea226c1b3091a)) (q (w 0x1d6458c85cd867e 0x1f42226c48d089a 0x18c06945ff891a 0x34e23d87590b7e) (w 0x15f4408836f089d 0x34c15c82ad0532 0x6cc28b833f091a 0xae61d78b5681a7))) (q (q (w 0x1722227c2ad142d 0x15422786dd1202 0x6cc069873d0ee6 0x16743e440d3889a) (w 0xae42ae8745119a 0x11ec06981b3091a 0x23d436e82930573 0x1dcc0d9848d089e)) (q (w 0x273a227c48d0f7e 0x157610f848d030a 0x113c14c83190571 0x26340a242b98bee) (w 0x1234149899f05a6 0x113c27780d30366 0x28ac26740d3889a 0x34c15c848d0532)))) (q (q (q (w 0x132c0a440d38bee 0x21a42b289d2828b 0x63a0d9c0c10e5e 0x197215cc4df06da) (w 0x1c1c07d86450c32 0x6a440942d387f6 0x113e2a38724889b 0x13e431c883f0342)) (q (w 0x65417a81ff01ae 0x1722277c7210396 0x1b2c38d827700c6 0x1c942998203053e) (w 0xc8433d83fb0a8e 0x17442fa861f00e6 0x7fc06b81dd09f2 0x1cac390819505ea))) (q (q (w 0xb940e582b909de 0x1cac17282d2853f 0xc8426f81cb0936 0xae427c80d68573) (w 0xbe437d40d78396 0xb4e1e886fc8573 0x215224dc48d0b19 0x239442d44ef8232)) (q (w 0xcfa299c371016e 0x16fe24687a91142 0x17de14c833f1605 0x1c7404484210e55) (w 0x27ec2a340898e3e 0xb7c044815b131e 0x2c643cd85130ee6 0x1362044c0d3091a))))))) (q (q (q (q (q (q (w 0x31a42e4459d8b3a 0x16743cd80890a22 0x66c1aa8371076a 0x1d4435783bf0032) (w 0xf043d3833f15f6 0x268c15d8b010d0e 0x662468003000a 0x2de4149804916a9)) (q (w 0x145c3b982ef0d86 0x12343a785bf0bee 0xdd434487448093 0x1572044c48d000e) (w 0x312a0cdc21f148a 0xa4c0cd858d030a 0x12343e883670bee 0xeea0cdc0190112))) (q (q (w 0xbbe19f85f706ce 0x1dcc17785130335 0x64044800900aa 0x15624682ef1632) (w 0x1f441d785dd0bb1 0x6400382f715ae 0x12402a848d05de 0x6740c185528113)) (q (w 0x19ac2b1882d043a 0x154044800906ea 0x12341778b190032 0x1c42ef40498092) (w 0x5a4539405580e6 0x89411682e68113 0x83c2b2855e8337 0x8961e48476843b)))) (q (q (q (w 0x1152116cafd12fd 0x1aba177c0630096 0x6600c80230576 0x562011c4510f09) (w 0x12217bc16d00fa 0xd544ad43af81d2 0x147a22acaef08a3 0x7ac3974477832a)) (q (w 0xed459341eb8dce 0x6f60c381bc876b 0x3fa2a9c3210b15 0xe341c980fd113a) (w 0x1fe03f8aea81fb 0x157603f8bc50011 0x5622c5c3710829 0xbf4325458d9036))) (q (q (w 0x226c13942fd8a26 0x167606d83a510e6 0x1cbc1af854f09e1 0x13c612d80d90a8a) (w 0xbd435d84970a71 0x45c20c454f8ea6 0x17260b7869a8b7f 0x106137804104e1)) (q (w 0x31f22eccbc70ab9 0x37c04442ad855a 0x31445d82988bef 0x1a641af40df81be) (w 0x476074811c8c33 0x161224bc4970aa9 0xa62142c28512b2 0xf5419e4585819a))))) (q (q (q (q (w 0x2be4078824e867b 0x7240a840f18432 0x17d413887f70386 0x189c38343d58ba2) (w 0x18ce24689ce8c4f 0x191664d8c750775 0x192e3b58c610495 0x1552326c0d50499)) (q (w 0x1d0a32bcbe717e2 0x58c03140238046 0xf8c39f40838106 0x74080872282c7) (w 0x1ac38e871f0dea 0x19ae4498776803b 0x103c1af86610039 0x154c227401d8e32))) (q (q (w 0x50433080cb10e2 0xc5c1af8799027a 0x1f5451482df062a 0x1c640b084d1003a) (w 0x1cfc0738953153e 0x2040b181550952 0x14035807b0042 0xefa00ec15b01d6)) (q (w 0x135a065c3bd1066 0x39e38f86f51846 0xd7c33080cb0536 0x201438c800502c7) (w 0x740ac81610232 0x39a227c15b01d6 0x39e38c835f0cc2 0x12450644d18536)))) (q (q (q (w 0xd7c33c83bf06aa 0x101c28985ec89af 0x2e8c0e0871d141a 0xd7c33c87b30c3e) (w 0x1be419284068aa7 0x39c26b87210aa6 0xefc1aa835f0cf2 0x113c1eb829909a2)) (q (w 0x41c38c81610232 0x7440284a902b2 0x1c22073c15b01d6 0x12a41ee88b1138e) (w 0x17c40998644889f 0x39c0158159000a 0x3ac00e8805089e 0x19404e413382b6))) (q (q (w 0x13d428981f28953 0x70438f86930e46 0x188c3a986bb0f02 0x7fc4c787210ba2) (w 0xf8c3b4815b0146 0x113c073802b0266 0x482099c01d100a 0x1400185210952)) (q (w 0x113c073802b02b2 0x4cc4e38769100a 0x39e075815b003a 0x30413b88310831) (w 0x102c08c82191016 0xefc1aa80e70196 0x56408381330576 0x3ac002815b003a)))))) (q (q (q (q (q (w 0x46423f815e803b 0x39e0ad81590816 0x12bc43087770e51 0x7c38784ab07b6) (w 0xf0400e80e700f6 0xaec06583bf138e 0x1a9a00fc00501d6 0x1c9438e87230692)) (q (w 0x2e8c03587c50dea 0x2834339863881cf 0xd540838155100a 0xaec1df83710092) (w 0x1c3a099c01f01d6 0x1ec040808308fe 0x56c00f813302b2 0x7e00e80eb0006))) (q (q (w 0x844e483d91931 0x7403d870f02b6 0x21143914021881e 0x4ce5b684808107) (w 0xc310812108fe 0x41c04141f3800a 0x56c075802102b2 0x32c15986968107)) (q (w 0x102e07580050232 0x103e37a815d0e0d 0x7438787010816 0x56c075802102b2) (w 0x32c25683008817 0x102c0f9815f0232 0x56440280831432 0xc0ad84910042)))) (q (q (q (w 0x7c00e80eb000a 0xd54203871c8043 0xc04032888b077e 0x19e4083800305be) (w 0x740af811906be 0x1ec402815903e6 0x168a041c15b01d6 0x144c2a0848f0f82)) (q (w 0x6f40c4820d0af6 0x274050831f005a 0x67a016c06510b2 0xa6401482d9035a) (w 0x7c002802d169e 0x7cc0af811900c6 0x56c4028159003a 0xefc1c6808300f6))) (q (q (w 0xa60758021077a 0x1584107884b0e41 0xcf40128861072e 0xb62e8862d06ce) (w 0xacc01684a90531 0x7cc0af80290036 0x3ac0ad807b02b2 0xa6010801f003a)) (q (w 0x2dac23f809900c5 0x74014870f0042 0x123c38b402d82b6 0x2db429983db07a6) (w 0x4e401687a906e2 0x7c01080290e1e 0x760ad80eb003a 0x2dba00fc0e915bd))))) (q (q (q (q (w 0x1c040ae86f50266 0x2da40ad87070472 0x74004402182b6 0x201c26d4029803e) (w 0x40c1c8881f04ca 0xac416a832b0922 0x25bc19c86610536 0x11041f08afd06be)) (q (w 0x1c6458284171452 0x17c035804f06ca 0x3943ea815915ba 0x272016c15b00fe) (w 0x218412885a91702 0x271406840839086 0x654390808300c2 0x174431680f10316))) (q (q (w 0x17c06a805b00ee 0x1860ad87010e1e 0x123c41282d90139 0x46c21e8441138a) (w 0x16c030858b0172 0xa4016870f00ee 0xa6010815b003a 0x584072819902b1)) (q (w 0x7c00e802902be 0x743d6802102b6 0xcb417287228043 0x35c39140298e3a) (w 0x195a016c71d0cb6 0x2bc42b285890446 0x70c13b84190e52 0x9d410c88451016)))) (q (q (q (w 0x1bb431687ff005a 0x1c6456884950ba2 0x1fbc0838021003a 0x202a016c0bf02be) (w 0xc5405e87990832 0xcd4526848f057e 0xa641f1802d00f2 0x55443187ef12ae)) (q (w 0x41c0af80e502c2 0xb60108121017e 0xefc1d7829b0051 0x27a2014c3750cee) (w 0x1c8c0e084f510c6 0x9d420c82df06aa 0x202c1198b2d08ce 0xa43838c3f01f6))) (q (q (w 0x1fbc1af86610cf2 0x1ac38f80090e3a 0xb417b81590e32 0x584010801d02b6) (w 0x1c32014c15f01ca 0x2cb427a83550a2e 0x16fc33c87070e46 0x144029880b06be)) (q (w 0x1cda016c107108a 0x1c2c37086790b7a 0x14743a9835f0832 0x13e45d88ba90a26) (w 0x2740188299063e 0xb41eb82ef066a 0x14c08380210e3a 0xa403b8159008e)))))))) (q (q (q (q (q (q (q (w 0x56c0af80e502c2 0x22400440298e3e 0xc61e08a1a805b 0x1c62023c20f0fb9) (w 0xa6c38e87230de2 0xda40044051877e 0x741af866100a2 0x56c0ac806b0042)) (q (w 0x14408a800880a3 0x4fa028c029003a 0x2b3c5c383af0442 0x4541b480c90186) (w 0x203402880090112 0xa5c014801d02b6 0xde444583b680a3 0x92c26a825113ba))) (q (q (w 0x14e14b815b0432 0x11940a1839d0ac1 0x18b4029806306ce 0x16c06a80e50ba2) (w 0x1c08b805f00ee 0x146014802100a2 0x218439483d103d5 0xeb43904053867a)) (q (w 0x14c078818b032a 0x203438085d10c5a 0x1c7c06a80e502ae 0xb2029c05100fa) (w 0x1f4029802d80be 0x146014801d00a2 0xb603e801d0059 0xb4406804b0d6d)))) (q (q (q (w 0x2840db8034805b 0x45c3594035813a 0x4b465380348097 0x1dc02d804b00c6) (w 0x740ad80e5101a 0xf0448285d280a7 0x1c8a030c3bb0ef6 0xd5431b85590c36)) (q (w 0x3c40ca872100c2 0x1bb4340862d0ffe 0xc6410c87530ba2 0x1c0420d81c500c6) (w 0x1862030c71d0e32 0x1c8a03cc06b05be 0xa2c28b851d1012 0xa6c03c831f03e2))) (q (q (w 0x4f411e80b5077e 0x1c640aa80610282 0x56c38e80350012 0xb4029805f003a) (w 0x194149802100a2 0x45409740618052 0x740ad800900f3 0x1c8a041c06500be)) (q (w 0x143404cc2190fba 0x454062817304ee 0x71403183190012 0x17c00e80610106) (w 0x84028802d00a6 0x2d1a030c02900ca 0x26450c86ed0906 0x2d410c813f04ee))))) (q (q (q (q (w 0xa64431835506ea 0x84180815b022a 0x218c14c408380be 0x2f6010837f0133) (w 0xb400e80830011 0x144016805300be 0x20e03080290042 0x2f408a802f0b3d)) (q (w 0x20c0318453025a 0x56c016805300c2 0x1c7c02880290042 0xbe08b8c86805b) (w 0xdd42498a510ed1 0x225c5778a1b056a 0x1c3c00e87b30e42 0x1bcc17580de80a3))) (q (q (w 0x1440ff8ba30a92 0x4540ac87ef00d6 0x740ad802f0012 0xda028c70f01ca) (w 0x2400e815b022a 0xde38780e5003a 0x1c6401b800702c5 0x1c3c072805100c6)) (q (w 0x145c28e80e680a3 0x8f400381f10516 0x564022813d0282 0x84028870f01ca) (w 0x56c0168037022e 0x114027831f0052 0x14438780e502b2 0xb401b81170042)))) (q (q (q (w 0x2e8a027c02902b6 0x1c843d981ff0a92 0xa644b78afd0562 0x11409e80cd009e) (w 0xdc08b815900d6 0x14438780e502b6 0xde0108029005a 0xeec15580fd0531)) (q (w 0x39400e815b12de 0x151c5d140458ed2 0x226419a404f83fe 0xc743ce8721009e) (w 0x1140048079062e 0x3940288037005e 0x56c014802d0e1e 0x103a014c021003a))) (q (q (w 0x12041ee87010daa 0x56c5b5802902b6 0xf74641402d8052 0x56c031847e805f) (w 0x1ca40fe872a806f 0x106c50380458e0e 0xf6c0ad81391186 0xd201bcc83006e)) (q (w 0x56c1ec885b062e 0x1f44698481003a 0x84017815b006e 0x158200ec02d0052) (w 0x41c13a40218af2 0x12c458d871e8053 0xbe02a85e4805b 0x127418084af13b1)))))) (q (q (q (q (q (w 0x14440e8848309ea 0xde0ca801718a6 0x101c25082df0ce1 0x941de83550536) (w 0x1b6c1af867901d6 0xdc37f404f8dda 0x13c1e08c110ee2 0x1bb414f86db0e46)) (q (w 0x1c7c38c871d032a 0x41c402801d092a 0x5a407581590232 0xfe201bc00900f6) (w 0x19e406583bf0032 0x3ac390835f0576 0x5640838119006e 0x3ac03d880502d2))) (q (q (w 0x145c39c40378012 0xc040e28c08809f 0x19418c813c80a3 0x151c2a48afd0532) (w 0x1c7414f872280a7 0x2d40288a190e32 0x1433b8ad10922 0x1f408a8169003e)) (q (w 0xcaa030c0e90112 0x1c6437f84e51326 0xd7c330801d0e3e 0x1ac03dc72500f3) (w 0x20e074808900fa 0x8c39482d30e01 0xc6431280e109ea 0xa6420d8959046e)))) (q (q (q (w 0x4f409d81d10312 0x24c1048207045a 0x14c0ff80951336 0xda405a80510106) (w 0x5a400f801d06ea 0x22403e806b022a 0x8e01b806101d2 0x19461082310275)) (q (w 0x307a028c09900a6 0x3243bd888f14da 0x1522029c0c5018e 0x4f411080930946) (w 0x1441ca8397027e 0x2240b480530186 0x1ec07483bb022a 0x1f403580610046))) (q (q (w 0x8e01b80e90112 0x52201ac1e90069 0x2745c085a90376 0x218406a8842806f) (w 0x146011805f01ca 0x5a423283930095 0x1441b883b48097 0x1c0ab804b071e)) (q (w 0xd4011805f01ca 0x16c03b800302d2 0x12e011805f01ca 0xc0b483b10069) (w 0x17c072805b00ee 0x5a401b804a806b 0x39402d80770006 0xe011803500be))))) (q (q (q (q (w 0x8e16e87d70dd9 0x60423681db0b79 0x2a6432485370a72 0x14da01ac56d136a) (w 0xd41a885db0b5e 0x1b5c12c82550b2a 0x1d4c3bb87bb0d76 0xa4201ac3c70c72)) (q (w 0x18bc318827f007a 0x8ac2dd403784ba 0x209201bc0370452 0xf64ee8447052a) (w 0x1b442b982270e5d 0x69c3a3404b8c92 0x29421d87d880a3 0x16e324868e80a7))) (q (q (w 0x305c127820f0aa1 0x185c3584061832a 0x19b453a82c5055e 0x1961af86fd0ee2) (w 0x109c1a086650151 0x1dc4334865f1136 0x1de37686ef0dfa 0x12bc2cd876d15f1)) (q (w 0x1cc4272874c80f7 0x24e1a887708107 0xd204ac3c70e09 0xa4c15e40358962) (w 0x27618d87188133 0x2a63a483f10e69 0x1fda05ec9130915 0xc438d40bf8382)))) (q (q (q (w 0x171c142880e8063 0x2a0c15640c392b2 0x62c03d40c792b2 0x286c5738a0f0782) (w 0x3260bb894a80f7 0xf1c065ca1b0e35 0x17ac13940cd8782 0x267c2c2810481a3)) (q (w 0x37e19f848d105a 0x38619d842b08e9 0x1d12073c2d708f5 0x123421989330812) (w 0xdac32d85fe81d3 0x1732075c48d0e22 0x3c624684371142 0x10dc3c784191465))) (q (q (w 0x11ac1fd841b0872 0xfc4054875681fb 0x41613985f28153 0x45618889ed1135) (w 0x22a432783cd0be5 0x156c3b4411781c2 0x1ee50d807b10c2 0x139c08dc4830abd)) (q (w 0x71c29285030aca 0x4be2bf85608243 0x2642099c483031d 0x4ee35d83cd079e) (w 0x19041e683cf061d 0x1d4c370842110f6 0x71c28184e6827b 0x11cc165830e8283))))))) (w 0xaac631414388ea 0x556247874f18ce 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,220453289410566),(1,123159732002961),(7,307043890381960378622180409382),(8,990912322330320938),(9,846849518089030855946956030024),(10,623997044324473768516387455091),(11,16980517037),(12,1058472920454586482),(14,1761313),(15,14698602643),(16,1121513419297931378),(17,299615947804099218075426324518),(18,118761685926023),(20,10402816042),(22,111229440473698957228081255),(23,2914819775018672734223),(24,127007485272150),(25,76473745654669071705899160),(26,37783396483986388673028129),(27,7707625170668625273859073011679256),(28,129207314276466),(30,75264155653179249926963314),(32,172627352502283),(34,1135043456009134172),(35,12013363260),(36,1058472920454709362),(37,307044495029234029039094005782),(38,1085497268072366281),(39,9335174026811630264434),(40,166030081343529),(41,9335174024612539990130),(42,213860313350159),(43,136355549880457),(44,12987016787981905887309),(45,195168951697480),(46,4464621029226963460152),(47,86321730297995),(48,108210298300753607003856918),(49,995415378846400626),(50,284757040223115862520848039968),(51,196828017262690),(52,1053968764427460658),(59,2535583480105187805648709883576352),(60,72543814286609952011067406),(61,614088083290546089031308877939),(63,14698537099),(65,72544035606949261717733408),(68,707147614735442062),(73,508960090112991264),(74,307045703955184262902547406880),(75,6980165730),(76,963883583713894534),(77,15638249570),(78,7600621570451344990256),(79,62129386946608),(82,1139547609688113266),(84,871584749913088770774127009824),(85,1139547609620979900),(87,75264635318065312367788238),(88,68727127891997),(89,47834259308566),(91,8670960626972531286130),(92,124259512541298),(93,116009685147786),(94,4206335084793312657414),(95,11476107290),(96,63779392602162),(97,5132063720829071798431397528649843),(99,76473450461721847892926621),(100,139103321694353),(101,127008090218582),(102,1040445321497026649),(103,1058466323049865370),(104,29319735037954830299922472),(105,1058472921126355058),(107,85769088360527),(111,41210936229538909918150507829535121522),(112,12987070831176561827872),(115,9335110970919289053399),(116,343045836792535510081774765780566616981618),(117,1058472920723660914),(118,3099395317538511470598),(120,9335110974218159480946),(123,10201260055),(124,15100780697),(125,14631010331),(126,14020538927446150291571),(128,100949253977952506867752974),(130,1010265462141119307110360383520),(134,11142315350214140239889),(138,7464753747913861870062463093432397),(139,123323420671536547729367072),(141,134152364900451),(142,127008291610771),(144,114861309107808598112428077),(150,1139532211961094177),(151,1139526166593814642),(152,8154168030943002083464),(153,124801751007274),(155,9335174025161289031864),(156,139103322169504),(157,68457757101329665834318440583970627664),(158,309521584107537497796823965728),(160,1630371791766306861),(161,63145469517484062153582065170546065440),(162,9187518998982025347224),(163,75264635322574959376261330),(164,1121523865060966552),(166,9335174030110500823154),(168,229707772936142854),(170,5132063720829772909830683879923826),(171,14161666199),(175,123155772538913),(176,123155772473377),(186,481935193277063238),(188,123709756219537),(189,9187564045424532250829),(190,111234457600773039487164461),(192,222104838832168),(199,58830449360938),(200,563013732679901244),(203,76473745564587181741637746),(205,517963990765641781),(208,13356005721448725045327),(209,1612345298024603689),(210,9335106470618532126927),(217,75259875432023019672190998),(218,16980385945),(220,127006882013353),(223,9335047882586253582369),(230,1693419988130209817),(231,129207314800785),(233,1040451924674601102),(235,747734221765796387574675292166),(236,12987016787981905428497),(239,563013731606028348),(240,128452353101016640017219596),(241,139104396075234),(242,1139539913509404845),(243,1058470170803470504),(245,7748177509190992330774),(246,136905372786861),(247,76170444013849974603464852),(250,63223663607823),(252,139103321661585),(266,203417436708962),(269,12987016787981637378080),(270,124252666609715),(274,12986944724889504055321),(278,1040449724912812182),(282,139102986346675),(285,9335174029561348718773),(287,76473708734155476956676211),(293,170432020283414),(297,136905372663977),(299,1139547609688113333),(305,59847953079089831810809991),(309,1062978718233100426),(313,1837521980254511180),(314,7717863450),(322,1139543210299138205),(323,1121528814071767155),(328,220457719136328),(334,297137346941367964621597106216),(335,126451018588239),(337,4612194978516896579613),(340,463919145969901590),(347,8043748803866770071667),(348,8670956121173276180594),(356,231454983217250),(360,63228025847819),(365,69823804979423094368157810),(371,522480784801194034),(372,16711950364),(374,9335174030111171772494),(378,3221569574),(379,932329795529916561),(381,74962256293718162583183475),(382,132506923425997),(385,120960977133715),(386,139104396075177),(387,9335110970919087186035),(388,6774587279018832520536411041497158),(389,121510330515570),(397,4612194984015663063088),(403,9187537018878160076914),(404,12322906976431257542670),(407,111611974221965),(408,1040453024588947570),(409,886456349665575017100266315818),(412,9298280537014675341427),(414,136903627808882),(415,1058472920589369458),(417,4612231007314721300560),(427,12618554848791562485782),(428,9335092956520511103090),(431,428),(432,34457559077345613054541842),(433,129207382007947),(438,128658296430691),(439,117112149532786),(440,120410953375858),(443,120410684416114),(446,963886882650996851),(460,1139547608681250930),(467,1540279456911474758),(468,1540279456911474710),(469,1540279456911376406),(471,1058472920454684786),(473,1121514518407086194),(476,1657386792527667271),(490,32988033400838),(491,968391028141899890),(498,1540297598853234713),(499,1540284404713701401),(500,136903761952921),(502,113643491678320666228826199),(503,563013732679901276),(504,12987052816778924843040),(505,1117015867454570701),(506,544988886594748441),(512,1558296054712647754),(513,1032495794575179479632694444058),(514,1558296054712582170),(518,13872496542762007986201),(524,16912711741),(529,1139531116678127770),(536,37480131907821365445066780),(538,123709756645515),(541,9335174025712856965339),(543,9335110967620351402099),(546,563013181447528474),(549,1080977166776893528),(550,31736221446968253834412038),(552,1666456670857748530),(554,916145452470314473285120581682),(555,1139547610090717298),(556,12987588814957059964960),(559,8670987648570161209459),(560,12322888965331752706065),(561,67797402372312750923445173886997069834),(563,12765628834750780792858),(564,9335174024612942643314),(568,1585320401323098192),(569,1585320401323098144),(571,1396182411851259929),(572,13577884581334025592912),(578,517973337956999210),(582,129208120270962),(584,15436898419),(585,15705333875),(587,111829918476949987696984103),(588,990912328639283339),(589,76171477279255116050219122),(601,13577312604388663763017),(603,36573880323514957748928556),(606,166041959661582),(608,16980385949),(615,1058470171139219594),(617,127008023109746),(618,136349642801174),(620,1121530463406276722),(622,1121525515335147634),(626,508960090113040416),(631,123709756686493),(632,544998782736719897),(635,120411020517523),(639,1630365194696540205),(644,63229099565085),(645,8892109854235006476430),(647,563012079183962138),(653,1058470171004977307),(655,1396182410777116697),(656,1040451924875460722),(657,9150666051479267893383),(658,1711436585663029293),(659,623994324019996184319509495980),(662,1085496717980836020),(665,8670983145520625279090),(667,1657386792527921232),(668,1657386792527921200),(669,1085497268072366249),(670,1657386792527724592),(671,1657386792259289136),(674,66528238829593),(677,76473745082632744527659033),(678,8523409193480435769459),(679,4169450606049607680042),(683,1139547609418842205),(686,1058466873409659014),(688,134154512908402),(689,124258908258418),(693,8195009592078595304595239553302568),(699,139104933027954),(700,136905641074802),(702,139104664330354),(703,139104664068210),(707,1139547602573566041),(710,8670987616130272706699),(712,7708187196958688130282974519984208),(714,1693419988130267224),(715,1693419988130267192),(716,1693419988130136120),(718,826973266125254944301039345687),(725,1139531664151781490),(731,12618036865563303231567),(732,8080637785666051260531),(733,1711436585662906428),(734,1711436585126035516),(736,1121523315238363340),(738,1058472920723611762),(740,15101288601),(741,1139544860908814445),(743,1085495068377948360),(744,432),(746,199027511287915),(747,1540347076943732758),(748,129207382008015),(749,544988887400505424),(750,1121525514999603314),(751,213856219643910),(752,13651153631026661179442),(753,216055242899462),(755,222652312666118),(756,224851335921670),(757,224853617901608),(759,9187537015030876397771),(762,3547451),(763,707149264002883726),(765,129207784661199),(767,1058472920119132274),(772,3318049),(773,216057524879400),(774,218256548134952),(775,220455571390504),(776,216059672625224),(777,3187043),(778,36573216033545127012261898),(779,3187015),(782,544988887064903712),(783,6912557070),(785,3547439),(786,76171514199764863985188979),(787,702630269467648091),(788,196819494387782),(789,508963388580814865),(790,3547447),(791,4427475311459307946008),(793,1058473471284412530),(794,70730241089747271422132338),(795,481935743771099215),(796,416),(797,3416379),(798,517964540790104090),(800,563003285842886688),(801,563016481593057340),(803,3285347),(804,222656742391880),(805,93699684065910105492578360),(806,170434436202534),(807,224306009833544),(808,1121530462130823314),(809,6774587278111916776881606179225670),(810,1040451924875911282),(811,61483082651646043738691925549800374316),(812,9335174025712856998109),(813,1058472916428152946),(814,7181139994),(816,3514703),(817,126039851265291479042154522),(819,69823768099480934096117875),(821,1085464275340427320),(822,3514711),(823,13577884581334025592911),(828,3514715),(829,6912860171),(830,222108463186019),(831,170430141087763),(834,3514721),(837,1139527816330846322),(841,166033437286448),(842,1058466323519627468),(843,15101132957),(846,132506923385005),(850,103367622153040725921095702),(852,12766061198457352970266),(855,1058472919313989746),(856,1747449987975569480),(858,3911169165215450349574),(860,623996742093032377856529334414),(862,1139547610694828146),(863,1414199008578387997),(864,1017933926738837618),(867,9187564043225642893426),(868,70730462468694406227099762),(869,94902890647218711393550342),(877,3449191),(879,1121523315372531878),(881,1139547609016713330),(882,1121515066619011186),(883,66528238829624),(885,9335174015815440072885),(886,420),(887,424),(891,9334899244553942073369),(894,53332488683552),(895,131955220553809),(897,871584749913088801011032358944),(898,307045703955184262902547415072),(901,1135030266030686301),(903,123155504037921),(906,118761685925912),(915,1612417324895068264),(918,50583642456090),(919,3758506006),(921,136905372278929),(924,1139547610761887858),(925,66526292361241),(930,76171477279255118197964914),(932,12987016787981905813536),(937,413),(938,931039717331005828323848421448),(941,986407080079966322),(942,124259109585010),(943,12322934001327489499206),(944,114860719424487788796141597),(945,1666395641519759447),(947,76171514199764863985320051),(948,119311441690777),(949,563016481593032760),(951,53332488618016),(954,3481959),(955,66527433523256),(956,1058466873409683663),(959,123709890977992),(961,127007486189710),(962,166033436835854),(963,63145794622824019616750662465285308460),(964,109411771653780155100643355),(965,7707625170669437038695704552898632),(966,139104596893867),(967,121504357154906),(968,9335174018015335997554),(969,8117553800061971415155),(970,9187537022178641510514),(971,1414268837164187698),(976,139103322218696),(977,9187460451637516640371),(978,1139531116141191322),(982,14698111110),(983,136904298930380),(984,139103322202272),(986,7626493056676983223126425174900808),(987,71032915275520298536501362),(988,139103053766856),(989,3416445),(990,213310893555784),(995,1139547610090455154),(997,1139547610761625714),(998,1139534962686836850),(999,1139547610493157490),(1000,124258907996274),(1001,4026941466),(1004,1139547610493419634),(1006,7181140018),(1009,1139539913039519898),(1010,8338910223695174844530),(1011,1139547610694869106),(1012,13208413754460270542886),(1013,12765709902292852490266),(1014,436899197002973213),(1016,16174620839),(1018,3481969),(1020,15503843463),(1021,1414199009651957786),(1022,120410080493651),(1023,3449203),(1024,132502963200105),(1029,7718010906),(1030,14429642890),(1032,1099007517198532722),(1033,1918659564040838266886),(1034,581901340000777810079152406642),(1035,166033436753934),(1036,1711436585126035485),(1037,129207784136843),(1038,8670956116770867437683),(1040,9335169526511544582259),(1043,76171514199764863649734771),(1044,1139544862318485724),(1045,1139531116342493384),(1046,1058473471284396146),(1050,1121520566325100658),(1051,7181058074),(1052,139104060407989),(1053,1630362445917413455),(1054,139104597278829),(1055,3416427),(1056,118761685925911),(1058,7718395930),(1059,7748434218219788238904),(1060,132506990731465),(1062,517964540790104093),(1063,129207314800838),(1064,121502545149984),(1065,120960977551494),(1067,1139544861244612796),(1069,123709622509772),(1070,136905573990569),(1071,563016481593106461),(1072,16644243513),(1073,118211594494102),(1074,963886882651021427),(1075,120410617782426),(1077,1058469622188712090),(1078,103371717906723774963310614),(1083,1044953869195321459),(1084,1121528812863561880),(1085,563003285842821152),(1087,563003285842837578),(1089,139104597278893),(1090,8634067138824709456076),(1099,1040449725517127830),(1104,1139539913509396685),(1105,1139539913509298381),(1106,13893157009),(1107,13577312604388730871887),(1108,12987052816778052313120),(1111,563012083009781840),(1112,123709823844505),(1119,508960090381549647),(1128,1121523315976634537),(1129,13893189777),(1136,1058472370632253645),(1140,9335110967620082966728),(1141,1121530461929537689),(1149,1139544861982859464),(1151,100949475365906288218857546),(1154,136905372827879),(1156,9298244509316563935374),(1158,9335151511563212128460),(1159,26297235985448724523532298),(1165,87971265175567),(1166,9335137995815588044944),(1167,120960976576539),(1169,1121520016971981005),(1170,1139547609419391129),(1176,544988887132012576),(1177,9298240006267967611082),(1178,12322934001327489499150),(1179,1540284404713799705),(1180,544988887400448032),(1185,1058466322848006215),(1186,28455182449),(1187,76473745650166570851860680),(1188,9335174027361318961352),(1190,1139543212648267957),(1196,139103053611165),(1200,563012083009732650),(1201,114852565094406983399596124),(1205,1085494518957662409),(1206,1121523315976626377),(1208,118761685459015),(1220,1058466873409249419),(1221,1085496717980950733),(1224,61147003124512628533347499552801423432),(1226,36271648864101102147436584),(1229,11879637135),(1234,9335137998014275797193),(1239,136905372786914),(1242,13577366650333038387277),(1244,1135039612953878729),(1245,1666466566462398514),(1251,127008090284167),(1253,1139547611097555175),(1254,1139539913106628796),(1255,127558852821160),(1256,1139544862318362829),(1261,1121528814004502732),(1262,136903762043084),(1263,1121523315976560841),(1264,12987070831177098764368),(1265,8560329705974532849870),(1271,1612416766616059942),(1276,108208195993507317894889510),(1281,130306826453197),(1283,1013431426757615773),(1292,129207784521866),(1293,127008090284239),(1296,76473745650164371560169672),(1297,103916265373852),(1299,1139547611365736648),(1300,986399382491603098),(1302,127007486197961),(1303,1058472920723677391),(1307,13892698187),(1308,36272091640008665385730100),(1309,13892722759),(1311,127006881923177),(1316,15772278923),(1319,1135039612953886923),(1335,1121523315305160857),(1338,12618090910408166268998),(1367,126458200178759),(1371,13355929156954645700650),(1373,1414199009652465693),(1374,1040448076048335047),(1378,1121523865061097589),(1381,1139544861915750605),(1387,127008761233542),(1388,130306021105806),(1396,1612398074918617126),(1398,1040449725651321031),(1401,129204025663563),(1402,968390482010407065),(1404,170432020283430),(1410,139102919409821),(1413,1121528813870399654),(1414,172631714603050),(1415,16711950489),(1417,1049465171377447046),(1418,136905372827849),(1421,13577731441903123890273),(1428,224308023312483),(1430,1558298803491717149),(1434,6494015110253986848910),(1435,1135028616763613340),(1438,13577348635934797389872),(1439,1085494518957547689),(1442,8597223194671640666322),(1444,1139544862318485692),(1446,1139544860908757149),(1448,199018853261410),(1454,1121524415823773900),(1455,129207314800782),(1458,8597218685024632193230),(1463,15101296785),(1466,1612345848116207695),(1468,129758144512172),(1470,13355924648408021327914),(1471,13577348635934461796369),(1473,136904298954956),(1474,13872496542763753201720),(1483,139103322177693),(1489,16107307057),(1490,1630371792169033826),(1493,106390084321065885076029457),(1497,1824026575072108616),(1498,1837537373954220104),(1499,1058470171944239243),(1500,224853617893416),(1501,224858248519724),(1502,15089999668775872208953),(1507,129207314800775),(1514,1360145916639969297),(1522,132505983983792),(1523,170432422887465),(1524,117581244339748101895807014),(1525,100949475365906288218857486),(1526,136904298823840),(1527,136904298463389),(1532,166029477388326),(1533,14161445043),(1536,16711950493),(1539,172630506700850),(1544,1135026959375073312),(1546,132506654736553),(1547,1612345298024849487),(1553,13825605647),(1558,1121528813870317752),(1560,132506654679185),(1563,65289853400915678606860438),(1564,1666395090623094871),(1566,222657211752454),(1567,119857237205085),(1568,1139547611097522381),(1572,1612351895698735207),(1583,1139531116342124698),(1590,138548934877277),(1605,127007485739146),(1608,129207314800801)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2332530 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d241e0841b016d 0x86c3a640b78436 0x17620aec3c70d4a 0x1ae20b1c3f10836) (w 0x106c2dd41739212 0x158424785650a66 0x1eec138820f0d82 0xae408383710c76)) (q (w 0x139409d893882ef 0x218c40a413b8ea6 0x2bcc2de419986e2 0xc344c8419f880a) (w 0x94c36341ad851a 0x13c4ee80a4836f 0x18941ef8766809f 0x105c2f78826814b))) (q (q (w 0x105a0ddc0a5082a 0x1e4405741bd9266 0x288a057c3710aee 0xe7c28c85a5026a) (w 0x1604055842306ca 0x25b43dc82991292 0x23a44ee41359142 0x15941aa814707be)) (q (w 0x120c24985550ab2 0x22844ee8134838b 0xc0c24c8008826b 0x51c1dd80250736) (w 0x2d7419c402586ca 0x196c20a4025804a 0x248c01e41c78fa2 0xd94576403d86e2)))) (q (q (q (w 0x23aa0edc3bb077a 0x28fc3bb41e98af2 0xd5400941f18316 0x33e1aa80ce8027) (w 0x7ce2638b3f0c65 0xcfa0edc76903b5 0x16c24341fd87e6 0x1a54413877880b7)) (q (w 0x28bc516817b0c4a 0xd54423417b85f2 0x7ce24681f2840f 0x1234075898b0531) (w 0x8361aa81ea8413 0x546101820102a1 0x6b61a581ad0edd 0x24a110c19515d1))) (q (q (w 0xd438d4093879e 0x9ec3ee4035803a 0x12240a042138426 0x1d4c35d81ac8283) (w 0x1d42f185f8835b 0x1ad461c40758016 0xadc22a422381ba 0x354111871b112e)) (q (w 0x1d72113c219092a 0x1d40e9803f0266 0xc84123881700d6 0x72c04285d10c46) (w 0xc2099c217041e 0xd7c34286fd07e2 0x3e00786288453 0x30427485650b95))))) (q (q (q (q (w 0x20fc20d83fd07fe 0x23c30f42338c72 0x4f2047c1cb0d26 0x30f433e413d8ace) (w 0x78211bc4451872 0x1e1c3c2827f010e 0x1d241508308810f 0x7861e283c3068a)) (q (w 0xa211cc3c709c9 0x148c00440298382 0xbfc2dc401f803e 0x192a11ec007023e) (w 0x1c6c24386911776 0xb9c2aa827f06aa 0x12542b386430bc2 0x1ffc2e8862d0432))) (q (q (w 0xc0c1dd425d8dda 0x3c5a8426586e6 0x4240178816801f 0x2114284827904fa) (w 0x174431182190fba 0xf340d687bc805f 0x3b20d6c0930e0a 0x36c06e83830cf6)) (q (w 0x57404185b70676 0x19b41e3861d0152 0x20e1af86851152 0x2f406e80610165) (w 0xa8460b867b0cfe 0x174431684df032a 0x1c0a030c6ed0db6 0x195407288850836)))) (q (q (q (w 0x2e41b8848f0a42 0x13942c3876e8153 0xb7c424882a8167 0x123c5a8818f09f2) (w 0x72c05c83710906 0x63a0aec639107e 0xc8c150868f0912 0xf1c1f880771766)) (q (w 0xd7c34288a90c3a 0x9c6216881880ef 0x2fec22b427989f6 0x1764385427d8f8e) (w 0xd7c34284730836 0x12140ff88008517 0xa560e586931892 0x159c57c84970b2d))) (q (q (w 0x198c31e42a18432 0x11fc50384808557 0x7ae2eb81ea855b 0x96c2a2840d0061) (w 0xabe00e871a8063 0x236048808d03f5 0x6e051801b1625 0x1de20d9c35b0365)) (q (w 0x1f4a0fdc5fb08a2 0x9ba093c12b024e 0x95432b81c304fe 0x1dac31685f50ffe) (w 0x4ae10c85d10dda 0x49641b81250fb9 0x11e13f80470241 0x1e1a086c0910219)))))) (q (q (q (q (q (w 0x30e42464121808e 0x26418042b18906 0x32a04cca1915ae 0x7c2065c3c10792) (w 0x1bc19441f18536 0xabc09d406f8692 0x12442fd405d80ba 0x65414d87e88567)) (q (w 0x14dc1a986f5114a 0xad625884f309f2 0x2dfc30f8075049d 0x9d4088810f032a) (w 0x18b436d82b50382 0x1d4c2e886ed0d76 0x1c7c392871d0432 0xacc19084910e42))) (q (q (w 0xfc30a40758e52 0x77447f86a517d6 0x19b445382af04aa 0x27c02e86bb0cc2) (w 0x1d4c1af84b10276 0x1c7c39286ff0e32 0x1d42d684df0e42 0x17624888210e52)) (q (w 0x1bb40d686db17d1 0x1d62d684df0962 0x188c0e1820103ed 0x65425885d10046) (w 0x1c940ca8075055e 0x137c39087290e3e 0x1b6c4fc402380ba 0x6540f184830dda)))) (q (q (q (w 0x1bd2011c0230e42 0x2dfc02ec49f1476 0x12c43fa8775032a 0x1c7c392872b128a) (w 0xa8203ac0230e42 0x2ed429b80b7177a 0x1a0436b862d0ffe 0x24c49c87f50e36)) (q (w 0x20c3a985d10dda 0x12c443d89450e3a 0x1c9437f872b0e32 0x1d401187210e3e) (w 0x1c9401a872a80eb 0x1d401187210e3e 0xf5c57a40358e52 0xa2c08c82b880eb))) (q (q (w 0x1d438083d11822 0xa8412682fd01aa 0x18b43a986d70e3e 0x1cac37687ff0ba2) (w 0x17ec38e4083832a 0x137c248813d0277 0x39417e8074827b 0x304203ac08310c2)) (q (w 0x1d438d83c702c6 0x14ac3a98681027a 0x1cac38f8721006a 0x12e45dc40358046) (w 0xa94005849f0c3e 0x93405382110bd2 0x1b6c2e8862d0492 0x2e33d81950dda))))) (q (q (q (q (w 0x9bc03982170bd1 0x2eec0e1827f0c3e 0x17d408b867b0016 0x1c643a985d10d02) (w 0x1c8438f872b006a 0x1ac30f400b8046 0xd6083826d02b2 0x1644301834d02c9)) (q (w 0x16c42d984b70c16 0xd41ea827f0502 0x15b42b780d501ba 0x1b9c12682490972) (w 0x6541e3815b0eee 0x11dc3a986e10d02 0x1d615785d10c5a 0x20e24886430275))) (q (q (w 0x172053c03916bd 0xd0c0ef808d0b26 0xabc04180a70e3a 0x1b6c2e88623032a) (w 0x165202ec7210dda 0x278421585b3096e 0x180c0b2808d0bb6 0xf1c13f82810c16)) (q (w 0x1d4c36b8681055e 0x9ba041c5d10c46 0x37412188130386 0x17438c82a90cf6) (w 0x1d412c82550106 0x18b42fa84770cfe 0x1c8439581950ba2 0x2c15783c70046)))) (q (q (q (w 0x922005c7290e3e 0x2e1457c8023843a 0x174431687530dae 0x12c40ca849d0906) (w 0x218202ec6ed0db6 0x1c84392805d036a 0x1c840ca89f880eb 0x1b6c03a81e30906)) (q (w 0x67a041c00b0dda 0x1c7407d8425017e 0xd7c33c87530dc2 0x3dc38d408d8e0e) (w 0x29e0b582ad01f2 0x3dc38d81770331 0x29c20c808d0b92 0x18e4150824d01aa))) (q (q (w 0x174431687530dae 0x1cac39086ed0ffe 0x172420c808c817f 0x65405f886101f2) (w 0x20c00587210e56 0x26ec5b2400b8e52 0x18a041c5a90b4a 0x2882027c04f015e)) (q (w 0x15d2057c7a313ba 0x8ac06e85df0d9a 0x19fc08884010716 0xd6c3b18249049e) (w 0x1c7410c81950556 0x18b431c85ad0e42 0x1ffc1af86790ba2 0x292450c82df0dda))))))) (q (q (q (q (q (q (w 0x228c057871b017f 0x2c2c784910bf6 0xf044528458815f 0x127414d84af0fb2) (w 0x1a0439081950c52 0x120c37686db0ea6 0x4ee00580af0d7a 0x167412880830e35)) (q (w 0x1d24124824f0782 0x1bfc10c819509ca 0x1c8438f87250e32 0x174431687530d02) (w 0x1bb43ff835f0cc2 0x1c840308718827b 0x13c0bbc71b00c3 0x4ee005813b027a))) (q (q (w 0x163c24885fb017d 0x2fe09d82af0016 0xfa4128854b0e01 0xabc3ec87cf0782) (w 0x2384241809b027b 0x7400580bf0d7a 0x163450c40bf8276 0x93c16f806b01aa)) (q (w 0x8640ca88ff17d6 0x1c8438f87250e32 0xd7c33085d10c5a 0xabc0ad81998922) (w 0xaba0cfc0bf0276 0x2fc0cf81ad80c2 0xf6c04140bf8276 0x3dc0fc86f48107)))) (q (q (q (w 0x944041871b0c56 0x1c640ca8af9049e 0x174431687210e4a 0x2bc10c86ed0ffe) (w 0x19a057c00b017e 0x120c3d787d9095e 0x2bc2bb86bd1596 0x2c05f86ed0db6)) (q (w 0x3042578ac480cf 0xeec14d8355093e 0x18b412780d5077a 0x2be37686db0ba2) (w 0xbe45e389330ab9 0x40c0158008817f 0x5a402f80890e02 0x94406a80f300fa))) (q (q (w 0x2be412787070dea 0x6543b083c11756 0x1c943958c110e3a 0x19c2fd82190e42) (w 0x1d4c37086810922 0x19e42e885f50c5a 0x2bc38d405f86be 0x2be41e081e104a2)) (q (w 0x1bfc0ca84e510f6 0x1c84392872b0e32 0x18b43a986810432 0x17c1af86610ba2) (w 0x19c00584df0e3e 0x21fc16f8a1880bf 0x17ec524871d06b6 0x1cac0cc80898922))))) (q (q (q (q (w 0xabc0ad80670e3e 0x1afc174405f80be 0x17ec39580c18e3a 0x1c6c58780f681e7) (w 0x93c12880f30106 0x864390819515f2 0x18b402f849100ce 0x1bb43ff85d10bea)) (q (w 0x2dc38d405f8016 0xe44a18628816f 0x3ce2fd84830e42 0x4ee37686db00be) (w 0x1c9403080b70e31 0x1d4c340871f00be 0x14bc24f40b78276 0xd2c452878b0536))) (q (q (w 0x21ec21086f506a2 0x304438e81951756 0x1a0439087250e56 0x1bb436d87530dc2) (w 0x1bfc43d871c8333 0x2dc0cc819f8e56 0x2c033858f0e3e 0x120c11040b780be)) (q (w 0x1c6c1ed80b90eb6 0x1bb436d872100c2 0x17c05b813b0016 0x236046872a8333) (w 0x66460081dd8832 0x2de0058067016e 0x120c250829b109d 0x1820ccc1950bf6)))) (q (q (q (w 0x2dc157805f0276 0x15840ab80348277 0x18ba0f0c20f0806 0x37405e822b0346) (w 0x93c020824901b2 0x16f42b2850703c2 0x1d4c370863903be 0x108437686db0bea)) (q (w 0x174431681950cfe 0x41c3548334817b 0xabc06a80f705ee 0x11c206cc07d0e3e) (w 0x18bc16f80f50666 0x99c13480510fd6 0x1d4c340824f049a 0x19e42e8862d0c46))) (q (q (w 0x65437686db06be 0x3d613d827f0842 0xd4c0eb84b50a7d 0x37406c86f51746) (w 0x19fc05e827b01ea 0x1c94395871d032a 0x163c26f87210e3e 0x1d4c35d82af02b6)) (q (w 0x19e42e8862d0c46 0x2dc02f806706be 0x17c030813b0016 0x23205ec0b7055e) (w 0x106437686db01e6 0x2c02f80bd1802 0x17c030406780ce 0x17e03380b7055e)))))) (q (q (q (q (q (w 0x94405780890e35 0x1cac6088af90782 0x8640f185fb032a 0x18b402f87210e3e) (w 0x19e248800b0ba2 0x23619088a305d9 0x66205bc1c905a1 0x1caa05ec6ed0db6)) (q (w 0x17c19082fd05da 0x2bd443c40d98016 0x3ce19e89dd0766 0x13642578483012d) (w 0xf0c0a185650b42 0x1c7460884210782 0x137c390871f017a 0x1d4c37086810a56))) (q (q (w 0x1c6c06c832105da 0x17c03382fd01e6 0x276c2d440678016 0xaba05ec3e903d2) (w 0x1244046872b0112 0x1c7c005805f00ce 0x1f4372870e8113 0x2d7c129869d0312)) (q (w 0x8206cc2f90d2a 0x2c54396829906aa 0x3541078515006a 0x97c12682490312) (w 0x65405e825104c2 0x8639085d10c5a 0x1c043878a3b07cd 0x10841af866d0042)))) (q (q (q (w 0xabc0ad872b0e3a 0x8606c832105da 0x13642d084830135 0x145458a82990af2) (w 0xfa4130825f0312 0x25c3a04035817a 0x13b42a184af0042 0xcd40c485dd0906)) (q (w 0x57c399807d0a16 0x22417e80350e1e 0x2c02f806702b6 0xd607d880a8043) (w 0x2342fd8c010832 0x2c02f80210922 0xc2c002865080cf 0xcdc22d82c10af2))) (q (q (w 0x32440a78c01166e 0x1ebc5f682ed08f6 0x8403382fd01e6 0x86005805f0642) (w 0x37408980010bf9 0x1cbc3e9804101b6 0x412033c5d10bea 0x38433f80dd0bd2)) (q (w 0x27744c58c108113 0x22438d80af0782 0x19ec1278af904a2 0x1c643958219032a) (w 0x1d4c34087210e3e 0x2c01085d10c5a 0x22602f849103c6 0xa3414786bf08c5))))) (q (q (q (q (w 0x1a8c30384c302ca 0x6ac06e85e90002 0xf9c57c824f0cfe 0x65433d846116ea) (w 0x1c643958aaf0432 0x17d431687210e3e 0xd7c33686610ba2 0xabc00e86ed0db6)) (q (w 0x137c24881e30112 0x8402f852b0b1e 0x54c43340018016 0xa6c3ad83bf13ba) (w 0x2e41b884830c52 0x1bd2044c6ed0db6 0x2c41a387070006 0x1cac044871d10f6))) (q (q (w 0x18438c871b009e 0x401087210e3e 0x8400081ad0016 0x29c2e481dc8003) (w 0x944041871b01ee 0x1c840ca8af9049e 0x124402f81e30002 0x1bb43ff85d10c5a)) (q (w 0x13e10c800b0042 0xf6c23d808900c5 0x2c02781770e42 0x192000c0010042) (w 0x1ca438f871d078e 0x1c9411c87188017 0x2e5a010c7290e3e 0x6fc458404f860e)))) (q (q (q (w 0x1e202fc30703f2 0xf44611870101ca 0x1c7c0018459019a 0x58c00540618e4a) (w 0x1ca41e3802109ca 0x98a031c7250e3e 0x240358c230576 0x1ee40fd836300f2)) (q (w 0x1c9437687ff023a 0x8a437f4079845a 0x1c1c38e8c3f0fda 0x1c0437f83f48107) (w 0x8b43dc807903f6 0x1cbc57c80d50316 0x1ffc2e8862d0432 0x1c1c42f872b0dda))) (q (q (w 0x1d4c34080610106 0x13d203cc0010e3e 0x145c3f182f30052 0x1e443080e503b6) (w 0x1c1c42f872b0106 0x1a04031871b00c2 0x1254394871f0ea6 0xd8c00f40298002)) (q (w 0x9742aa871d0906 0x1534260872b0ace 0x1ffc394821909be 0x7e01480010dda) (w 0x178438e835509dd 0x1c04027872b04ba 0x137c00f871b0e76 0x1ffc39480290432)))))))) (q (q (q (q (q (q (q (w 0x11ea00fc0010dda 0x18e3d0823f07a6 0xa4c33380fd01cd 0x1c72031c72900c6) (w 0x1784287841b123e 0x11639580450c4e 0x1ca4014821900c6 0x1bb43ff87530dc2)) (q (w 0x7c38380010e4a 0x1c7420d884c80c7 0x1e618387b108fa 0x1cec380816f008a) (w 0x7c38380630e36 0x1ca439286ed0ffe 0x24d200fc0290432 0xd5438c83a91236))) (q (q (w 0x110c20a82df05f2 0x88a014c119160a 0x1c741ab80db016e 0x112a022c2af003a) (w 0x1c1c0b08127039e 0x18e157871f078e 0x1cac044c5670255 0x1140318029011b)) (q (w 0xabc26f871f078e 0x19b433082190e4a 0x56c37687ff06be 0x13e027805e80c7) (w 0x1a3c0e481930bcd 0x121c07e8011049e 0x155438e835d0746 0x159c12e85e10256)))) (q (q (q (w 0x1c04031804f0e56 0x1cec370862d0ffe 0x8643a985d10dda 0x424a84df0e52) (w 0xd200fc01f055e 0x2d244ac87b904ee 0xd542b289a51052 0x78c24185590aaa)) (q (w 0x1c5201ac6ed0ffe 0x4ac0e683550782 0xd439585670bc2 0x864000849509be) (w 0x1bb43ff87530dae 0xc144a68188809f 0xfc420d808d002e 0x1a04027871b078e))) (q (q (w 0x7c24a84df0ea6 0x13e38f80010e52 0xd8c02fc9c70011 0x1c741e080fd023a) (w 0x1cac2b3825d0256 0x424a84df006a 0xd63a986e10432 0x1c1c12e80790e55)) (q (w 0x5bc2e480f90e3a 0xd438d873b0e02 0x4394801f09be 0x13e02780358432) (w 0x2072031c1191451 0x64c12740798102 0x2f9c2b5408181ba 0x70c04085e70e52))))) (q (q (q (q (w 0x2d2413b826f0082 0x15642aa835d0aca 0x1bb431685f50ffe 0xabc24a84df0ba2) (w 0x13c0f184830432 0x22200fc001003e 0x137c38f872b078e 0x125400f8729055e)) (q (w 0x7e01a804f0002 0x6402483af05b5 0x4c4084019891a 0x1ac433685650c2e) (w 0xd7c04986fd0dce 0x125419085fb0e3a 0x1c9401083c7091a 0x1c6c38f848d03c6))) (q (q (w 0x4e000801f0032 0x62c29a8bf91775 0x59c06f87b50c9e 0x107420f86d70c46) (w 0x174404980830dfa 0x228c38e861d0ea6 0x78c39285ad0bf6 0x6438d83c7091a)) (q (w 0xd64308001003e 0x38c1d5829b15ad 0xd4010404981aa 0x12340f1871f0026) (w 0x7c00080190e36 0x3c406940138e52 0x4e00f80010026 0x1c7c60885c50041)))) (q (q (q (w 0x1c7c00c871b078e 0x1ca40098001003e 0x30440f98208806b 0x6438d871f078e) (w 0x61410f849a809f 0x1d142638377139e 0x22624680eb0412 0x400f804f0069)) (q (w 0x59c61b40358026 0x1d7410786bf0e0e 0xd601a8728809f 0x286417987b708f5) (w 0x1d141bb80e906c6 0x34c2e280eb0112 0x12340098019006a 0x8a009c01f0002))) (q (q (w 0x8e2e886e70c5a 0x1ddc0c584af1059 0x273a011c48d0046 0x123402b882d0362) (w 0x21840248102806b 0xd7c011866d04a2 0x56c394871f078e 0x12340f18035055e)) (q (w 0x4009801d03fa 0x1ec40694057803e 0x56c00f800100ae 0x3141bd40578026) (w 0x2c402787070e8a 0x3fc01a80890e3a 0x94443080490206 0xf1c2fa866d0046)))))) (q (q (q (q (q (w 0x1c7c39585d106be 0xabc0ad848d0e52 0x4c00e81fd00ae 0x11fa011c01f0002) (w 0x2243a2837701d2 0x15c01180d301d6 0x7c009815b003a 0x139438c40138002)) (q (w 0x249200fc3c10d2a 0x10ec0a4402387d2 0x228c2e0403584ae 0x13e28c89488093) (w 0x243a02bc1c50269 0x7d403884310212 0xf141e181150b3a 0x13943a4875f126a))) (q (q (w 0x286438c86ff05be 0x1a041fd85ad0bf6 0xd7c33087530d76 0x1bb43ff80570e36) (w 0x400982190e4a 0x89434a86fe8113 0x6240118701006a 0x168442e84cb009e)) (q (w 0x120c2aa8565003e 0x1c6c21f823d0112 0x1bb434087ff00ae 0x439282190ea6) (w 0x278c468401f8026 0x95c0c44035899a 0xf0420d88d103ca 0x89a027c4e50e92)))) (q (q (q (w 0xaac0d9810f0222 0x13c38c80490e36 0x1bb431c86810ffe 0x1c9438e82190ea6) (w 0x126009800109be 0x129c25281af026d 0x289c3c6404f899a 0x273c27983130996)) (q (w 0x60c28c81e503ce 0x7c0244057830e 0x11640018c3e8093 0x15940a383c10dfa) (w 0x15642aa871b06aa 0x1bb434087ff0562 0x438e82190ea6 0x7c02484830026))) (q (q (w 0x400989cb0e3e 0x13e458d8724803f 0x132c3a989490d76 0x13c2fd89cf095e) (w 0x14da024c01d08be 0x137c392804508de 0x1d4c35d8001092a 0x1bb43ff835f0cda)) (q (w 0x145c02789cf095e 0x4c0008b7909f2 0x4009804900ae 0x4b45a64045803e) (w 0x1262c1802302be 0xf041f4802902bd 0x8642aa856510ba 0x120c157815b0e4a))))) (q (q (q (q (w 0x1ffc1af866d0cc2 0x10fc00980450dda 0x4b2014c01f003a 0x15e44185a107d2) (w 0x132c02b85650429 0xa40c485191292 0x120c00e843f0092 0x7c02286ed0ffe)) (q (w 0x1c72014c0130002 0x12615780010562 0x12202bc2c90dd9 0x11437687ff0052) (w 0x4c4e5871f003e 0x19642d0401f8002 0x13c0c4858304ae 0x145c5bc40298f5e))) (q (q (w 0x19644e740298052 0xa6014818303ca 0x95c41c85170f5d 0x1ebc0118144808b) (w 0x62402284490f42 0x1162b280568047 0xa424187af10ba 0x1260008013003e)) (q (w 0x11244e684c10511 0x7c0118049030a 0x7a011c0010026 0x1682024c0131706) (w 0x1243d084cb008a 0x7c01484830f5e 0x220a024c0010026 0x8c0248449008a)))) (q (q (q (w 0x400f80290906 0x14a45bc401f8026 0x22014c01f0047 0x27740dd82651036) (w 0x129400a8027014a 0xa42628b0b02f6 0x56000801f0026 0x262c179851b0379)) (q (w 0x1ff200ac01f002a 0x86413a8559020e 0x169a013c6ed0ffe 0x9442b28355168a) (w 0x86412585550ab2 0x1ffc2e8862d0906 0xbe413540298dda 0x2774012404580fe))) (q (q (w 0x243c21588be804b 0x24d43af80710742 0x1c7c39587250e32 0x15542ac838506ba) (w 0x74427a82df0432 0x19843ff8045047a 0x14a4241835f0dda 0x7c00a80250e36)) (q (w 0x1042022c0010026 0x112024c8270ece 0x13e0008013120a 0x67409880050b71) (w 0x1fc4105899b08ba 0x2f941ca86df05b2 0x13b402487930b9e 0x1142628025009e))))))) (q (q (q (q (q (q (w 0x54000801f0026 0x13d40e08026804b 0x9417980150906 0x1ffc10c8558808b) (w 0x11450183550dda 0x5601280150906 0xd544ee88410051 0x1ffc10c84830ab2)) (q (w 0x67c38f40258dda 0x1f42fb80088053 0x1bd43808a490ff2 0x2eac0658707008b) (w 0x1c9438e8c110d7e 0x174434085f50e56 0x438f82190ea6 0x8dc38e4049803e))) (q (q (w 0x18b43ff80810e56 0x86415785d10dda 0x125426f8049009f 0xa2024c01f0002) (w 0x13c02bc049003e 0x7c000849509be 0x97c0c44089802a 0x2361f48c2d14de)) (q (w 0x52204bc01f0e55 0x94c616818904be 0x1c7c38e86410782 0x4c0008097098a) (w 0x13a044c089002a 0x224027c49509be 0x5600f8001002a 0x156403c87ad019d)))) (q (q (q (w 0x17ec24186ed0ffe 0x7b402480798432 0x12600a80010026 0x16a02fc4f700bd) (w 0xd5438d8559078a 0x262408c841500be 0xe1c3ff841b0856 0x1bb43b787070782)) (q (w 0x1c6437f82a309ca 0x137c38f872b0e4a 0x7c0008219092a 0x4c0f680570092) (w 0x27a024c0150002 0xde01b81a70356 0x6344ca89b50ca5 0x1cbc124827b074a))) (q (q (w 0xf141e4803700ce 0x18b437086bb117e 0x27841af86610ba2 0x219201bc7530d02) (w 0x106c20a81ef0726 0x137c0918119006e 0x540ea81870b1e 0x1c7c1fd801d02b6)) (q (w 0x7c39582190e32 0x4c02482af00f2 0x9ca01bc001092a 0x112c08485e90a0a) (w 0x1c1c40580410b7a 0x20401b841918da 0x1744370862d0bea 0x1c9437f82190ea6))))) (q (q (q (q (w 0xabc00f871f0e56 0x4c0f680790092 0x200ac0150002 0x54024801f009e) (w 0x271c5db8008802b 0x1dfa012c4f7004a 0xd5443b84150996 0x1a3c24385590aaa)) (q (w 0x9438d80810bce 0x41c0e0886b0f5e 0x202c13780410212 0x137c60084190e0e) (w 0x1cac00a8001092a 0x17d43168219003e 0x4c37687ff0ba2 0x8642e885f50182))) (q (q (w 0x4c00a801f0e56 0x7e1b78834802b 0x1c1c1a980cb0089 0x1c74058887b1822) (w 0x123405f872b0e4a 0x400987e70e3e 0x2ec0ac4025802a 0x71c4c481670d5e)) (q (w 0x106c38081190536 0xe438383c50ca6 0x1d2443d822513c2 0xa415184e501c2) (w 0x1cac39287190dfe 0x1d4c340848d09be 0x1c6c38f835f0cc2 0x543f380250032)))) (q (q (q (w 0x1e5200cc0010026 0xbcc3db82990996 0xf405f8035064e 0x1f9c00c80d301d6) (w 0x540008013091a 0x7c26782988033 0xa5c011401f800e 0x1f9410f837b030e)) (q (w 0x2fc4ef801f0bfe 0x6f200fc48d0fce 0x8a012c2ff023e 0xa6426586330306) (w 0x3ac0128a1905e6 0x149a011c48d0fce 0xdec10f8297030e 0x9624685ff0fca))) (q (q (w 0x9400280070131 0x7400f8023091a 0x400987e70032 0xcfc0db4005802a) (w 0x123400284dd0a5a 0x60008013002a 0x2d42002c1710271 0xdb439386930a62)) (q (w 0x188c39087250e46 0x20fc37686db0ba2 0x1352003c0010c72 0xbec0da871b01ee) (w 0x1384013871c8027 0x1d7c0ba82df09c6 0x1aec16782c7114e 0x1c941af86610ea6)))))) (q (q (q (q (q (w 0x6606a81b2802b 0x74a008c5650021 0x2c03e84310702 0x1164032830d0252) (w 0x334114871b1262 0x1a0424a832105f6 0x1c7c39480930ea6 0x184383400b8e4a)) (q (w 0x1c64010802f0e36 0x124c3948be70016 0x18b43a98681000e 0x1c8c3ee88450ba2) (w 0x251a005c2190002 0xbda00fc7b90f4a 0x286c380871b0032 0x7641e080cb0dea))) (q (q (w 0x7c38e82330dfa 0x1d4c340849313be 0x6608387230e4a 0x4a421884fd156d) (w 0x1d2400a83870466 0x6438c86ff0436 0x1a04003871f0016 0x16b431c883f0ea6)) (q (w 0x9dc42281cb0e4a 0x86400087230fba 0xbc26087068017 0x1ca40098be70e32) (w 0x1c8c2e8862d0926 0x7c07d40138432 0x5608389df1802 0x4621b801110ad)))) (q (q (q (w 0x3ec03780c90de9 0x5438c80110e3a 0x1f7413b800b0026 0x1c9439181cb108a) (w 0xd7c33080070926 0x317a005c2190002 0x11e2008c0ab06fa 0x5639286f506a6)) (q (w 0x38410d820301a1 0x1c6c4698719013a 0x1a0438f80150006 0x17d43cb87530d76) (w 0x1f7413f82130ba2 0x13ec27482df0432 0x72c392800b0e56 0x43918639107e))) (q (q (w 0xd54209871c8033 0x258c2f0841b07fe 0x1ca200fc2df020e 0x640b5801f17de) (w 0x72c42284fb09d2 0x1c94391872b0f2e 0x17442fa87530dc2 0x18e441f86ed0ffe)) (q (w 0x2e00582190002 0x4fc1c980c506f9 0x1ef200cc44318be 0x1642ef8569058a) (w 0x43c3b18a750bb6 0x6438e81110466 0x1a041e3873b0e02 0x1ffc1af866d0ea6))))) (q (q (q (q (w 0x8e08382190dda 0x18fc350817d0505 0x4fa012cc3d0336 0x110c62f8011016a) (w 0x16b439480250e3a 0x463838277020e 0x163c01180130e3d 0x20413b87070022)) (q (w 0x72c42287dd024a 0x125439287230432 0x18b43a986bb000e 0x740ad80010ba2) (w 0x592003c00b055e 0x604008c3e70c12 0xb844f081a9053a 0x1c6437f8b1b0636))) (q (q (w 0x21439284fb055e 0x1a0400a88d3002a 0xd7c33687530d76 0x2fbc38f401385be) (w 0x13a400f87290026 0x84c27d879704fe 0x72c42287dd024a 0x1c94391872b0432)) (q (w 0x17442fa87530dc2 0x18e441f86ed0ffe 0x1c005815b0002 0x9f4118823a800f) (w 0x2e00380010f8e 0xfbc37e83890ae1 0xf044b8871a8027 0x1c1404a87e910c2)))) (q (q (q (w 0x1c7c394819500ba 0x1bb436d85ad0e42 0xea200fc725000e 0x20dc2b98243070a) (w 0x204c5dd803b0da6 0x96412a8201054e 0x187c1e387e90cfe 0x65402e83ed0d26)) (q (w 0x16b4390871f0e52 0x18b431187530dae 0x1b6c1af866d0ba2 0xabc00381cb0dda) (w 0x1c94000801f0e46 0x148403f880c803f 0x1c03080830152 0x41af8685003e))) (q (q (w 0x1ed2011c7290e3e 0x13a41d3852f0706 0xcd419b82df0536 0xfc422c834b00fa) (w 0x1c6c1e3861d0042 0x1ca40e580930046 0x16b400387230e3e 0x1b5c1af86850cda)) (q (w 0x431c883f0ea6 0x2b642e140218e4a 0x1f43c18959121a 0x14f420d883c8047) (w 0x2e8c37a810d0bb6 0x322a011c2af0046 0x1e0c2fb829905e2 0x21b2012c07d066a))))))))) (q (q (q (q (q (q (q (w 0x2e8c17a818b048a 0x165438084af004a 0x15942be81cd0b32 0x1d4c36b86bb0046) (w 0xd7c33685d10c46 0x1c7c1e387230396 0x122427f4023855e 0x180430286130c1a)) (q (w 0x9e1028bd4804b 0x20ec27482e10861 0x36c02a40298396 0x14c402587bd0f0a) (w 0x12ec1c5802909fa 0x174431187770dce 0x592014c639107e 0x14412d8255004a))) (q (q (w 0x1c6445f80270052 0x174431181230046 0x1c8c0e58639107e 0x1c7c1e385ad092a) (w 0x4cc38e4023855e 0x19e43368b2d0752 0x14c42ca402586be 0x120c2b282f516a2)) (q (w 0x211c2b185610482 0x18e441f87530dae 0x542014c20f0396 0x1c6440b82f500e2) (w 0xea401280dd048e 0x1c1c092802906aa 0x1c7c1e3802302c2 0x19b42e88623055e)))) (q (q (q (w 0x1ca439181cb06be 0x40108007003e 0x155c0ec401f8e4a 0x1c7c22c86f50782) (w 0x1c6437f80b28043 0x1f451b84ea8047 0x1c9439180210396 0x18e4342883f0906)) (q (w 0x7c005800706be 0x8c38f40218002 0x1c00f80210e4a 0x1f45d184bc8043) (w 0x56c0ab815900d6 0x1b8c32e81070c46 0x1f2c13b8c07041e 0x18e441f8b5109f2))) (q (q (w 0x17d4391800b0906 0x7c00080210ba2 0x14c38e4021800e 0x1c6445f82e50782) (w 0x106c01087250e3e 0x20fc5a884f90e72 0x1c8c0e58639031e 0x7c0058483091e)) (q (w 0xcca00fc0070002 0x22bc01684e905be 0x1cac39484b109f6 0x174431186bb0e42) (w 0x18e441f86ed0db6 0x1d4c39181cb0e4a 0x1ca2010c001003e 0x8424a872b0242))))) (q (q (q (q (w 0x1b8441f87250e46 0x1c3a986390d76 0x4a010c001003e 0x6043078bb30d9e) (w 0x12cc58682030402 0x258435d85f50a9e 0x1c39087530ba2 0x13ec38f80210b1e)) (q (w 0x72c392801f0e56 0x18a011c0010e46 0x10845d9871d0586 0x1c1c16f86cf0026) (w 0x2c34274868f0c8e 0x17d441f848904f2 0x174431c89610dc2 0x12540e584fb0ea6))) (q (q (w 0x842c780070046 0x1cac00087230e4a 0x42009c71f003e 0x8044098181054e) (w 0x153c33f803f0406 0x18b415781950c3e 0x461af866d0ba2 0xfbc02c83851471)) (q (w 0x24dc1f383b91766 0x1a3c30481650792 0x13a404280110912 0x20fc00a8279161a) (w 0x1aec37085f50cda 0xd7c31c89610d02 0x4c15787530ba2 0x1cac38f84fb0396)))) (q (q (q (w 0x7c00387250e46 0x46010858f0002 0x2b62009c1f107c9 0x11fc2e1890d029e) (w 0x401881a50aca 0x35c3c740158022 0x9c37a80c916de 0x6d438080150e32)) (q (w 0x1c94391872900ea 0x4400085ad08d6 0x1d4c2e886d70c46 0x11e459e8086802b) (w 0x13ec0e58ba30dea 0x218402e8120803f 0x1c640d0871d02f2 0x13a416f801f11a6))) (q (q (w 0x1c394872b09f6 0x1b8435d86ef0022 0x18e441f85d10c46 0x1d4c39181cb0e4a) (w 0x1c8a00ac001002a 0xfac47d84f916a2 0x15dc241848f08d2 0x20fc00880070016)) (q (w 0x2e00080150c72 0xd3c036810b01d9 0x10bc3c28539059a 0x1bd432e85bd042e) (w 0x1e5c3838ba308f2 0x4460088d30832 0x188c3a986e10d76 0x13a416f85d10bea)))))) (q (q (q (q (q (w 0x2c39584fb0396 0x18e441f87250e46 0x64200fc001002a 0x2fbc20c8797043a) (w 0x7c38c866f02e2 0x1c8c3958ba50906 0x1aec00380110e4a 0x20fc2e885f50ea6)) (q (w 0x2c00080150c72 0x1ec0b38018800f 0x8cc094871d0e0e 0x1ca414a87210452) (w 0x1b6c2e886230396 0x211408384930dda 0x1c10c87dd04ee 0x30a005c0010e46))) (q (q (w 0x1c72008c0e512d6 0x1c6c00c83f10466 0xa543904015820e 0x1c1c0b380150022) (w 0x72c0058719005e 0x1b6c311835f0d0a 0x18b45f384930dda 0x9dc42287290ba2)) (q (w 0x1c8c00382190fba 0xb8c327400b8002 0x15a42ed85e9058a 0x43c0888a750802) (w 0x1c741ad87630466 0xf1c04087070032 0x56c00e82af024a 0x19b40e587290016)))) (q (q (q (w 0x1744316835f0cf2 0x211408386ed0ffe 0x1c8c10c87dd04ee 0x12bc253400b8002) (w 0x62c0ca87770e42 0x21843808af907a2 0x18b439484930016 0x1c62005c0010ba2)) (q (w 0x1c74391829f02aa 0x1c6461181008023 0x1c7437a801109a6 0xd7c330815d0006) (w 0x2c00380010e46 0x1ac59a40158e3e 0x23c30f81ff0dea 0x129a00cc1cb0d26))) (q (q (w 0x13243f885430baa 0x16ac0c480190e42 0x1c6c30e83f10836 0x1ca400b8167002a) (w 0x1744311835f0d0a 0x1c3918639107e 0x5638f800b0002 0x4426980d70e31)) (q (w 0x1c8c003815d0e3a 0x6638f800b0002 0x284015832f10a5 0x1bd4035816d0146) (w 0x1a4c047861f03fe 0xddc20a401f8396 0x1fe403f87ad0012 0x1d540bf85728013))))) (q (q (q (q (w 0x1ed4367869f097e 0x1c6445482910c22 0x10a400f87210012 0xfc4186841b187e) (w 0x6438d83c70c3a 0x16b429580150e0e 0xd7c3428729002e 0x174431187530dae)) (q (w 0x2c00080070e46 0x6c45240158e3e 0x15438c80198a92 0x22c37a81650c02) (w 0x187c33f81ff00d6 0x72c39081950d26 0x6e157801d02b6 0x197200fc4430011))) (q (q (w 0x170c13b84f90f12 0x20fc0e5857d0d16 0x2af40dc40218c72 0x176c0108c15123a) (w 0x62461886f5021a 0x7c38e80c70b56 0x7e15785d10c46 0x62424184f90a75)) (q (w 0xb7c2d5818f09d2 0x18e441f8b050886 0x14ec14281888043 0x2df427c8483009a) (w 0x1c64010871d1076 0x5c091801b003e 0x174431686230396 0x81a00dc639107e)))) (q (q (q (w 0x1c6415485b70486 0x187c0ff806b0032 0x72c39487210d26 0x4ba00fc20f0e46) (w 0x30c4012818906aa 0x205a010c20f002e 0xea41d38247064a 0x15842418355031e)) (q (w 0x30c40c4857f0f9a 0x83c00f80210e32 0x6c0b08707024a 0x56c00e82af078e) (w 0x1ca400b80ef002a 0x188c1af866d0396 0x400387230ba2 0x24da00ac71f0016))) (q (q (w 0xf4415780f7041a 0xec00685e88037 0x1e140fb864f042e 0xb341c587dd0cba) (w 0x1bf413b81ff061a 0x6c37b866b1262 0x1c041e881cd0eee 0x1c7c005801510c2)) (q (w 0xd7c33681cb0e52 0x174431187530dae 0x2e00080070e46 0x2be405385090e0d) (w 0x362e8862d0496 0x11dc38d815d0021 0x174431687290e42 0x6d4430800d0e02))))))) (q (q (q (q (q (q (w 0x1c00087230016 0xcc448e885a8023 0x40ae8359000a 0xf2c0f54005800e) (w 0x44002871b01ee 0x6d44308701001a 0x1ca41af866d0016 0x62002c0010e46)) (q (w 0xc0b4800b80fa 0x2d44107811a8007 0x170c13b84f90fba 0x1bac0cb40118b8e) (w 0x8bc11882350732 0x3a00ac7c704fa 0x1c841b681cb032a 0x18e441f86db0e46))) (q (q (w 0x16b4000800f8dda 0x424780150033 0x21440084015800a 0x18e441f87230e3e) (w 0x124c2bb87d90782 0x400a84c5135e 0xa1a008c005000e 0x6e00380050002)) (q (w 0x5343e3823504f9 0x1c000848f0032 0xca00cc011000a 0x131462087af011a) (w 0x1c00b80110032 0x6c00a4011800a 0xa4c2e789d0802f 0x5c2bb87d9027a)))) (q (q (q (w 0x140088015098a 0x16c45a84005800e 0x1a41b6800f0fba 0x86431c883f0e46) (w 0x27bc527400f8002 0x4619b83350536 0x19ec5ba80730899 0x1c6c33f80110e32)) (q (w 0x1b8424780b9008e 0x1bb436d862d0ea6 0x188c3498639107e 0x17442fa8b0d032a) (w 0x72c30f806b0e56 0x400287210e46 0x1bd2008c00f000e 0x23c38c87070006))) (q (q (w 0x1c7443d829f1576 0x17d4003871f0022 0x1c8434981ff0e56 0x142e886230e46) (w 0xb6424040038002 0x5c438e877f0146 0x1c64611829f16de 0x3ec32e401580d6)) (q (w 0x5cc60080110832 0x7fc0358003002a 0x1c840e586930c3e 0x174431180070e46) (w 0x204a001c001000a 0x2dd403981a9008e 0x1bd400587190cf6 0x187c0ff867f0116))))) (q (q (q (q (w 0x72c3498195161a 0x3c00387210e56 0x18b431187530dc2 0x1bb436d85d10bea) (w 0x56c0028639107e 0x439182af003a 0xb343aa40038006 0x1c6406689310b2a)) (q (w 0x14942f586a3022e 0x14ac10c856717ce 0x1a040018495000e 0x18b43a986e10dae) (w 0x17442fa81cb161a 0x22005c0050e56 0x3341148c110836 0x1932007c003000a))) (q (q (w 0x17ac5dd8521031a 0xfec03b80470e36 0x18e441f862d0dc2 0x17442fa81cb161a) (w 0x463a98681022e 0x18dc1b080ad08cd 0x304421083cd078e 0x38445480110e3a)) (q (w 0xc005800f0e32 0xd7c33c87530d02 0x1e5a005c0050e56 0x3410c886101f2) (w 0x22006c001000a 0x106432e80fb0efe 0x1400189b90d2e 0x18d2004c0070002)))) (q (q (q (w 0x11fc21a83f70296 0x1b243bf829908f6 0x1a5c06b400f8b92 0x2438c800f0e3a) (w 0x2c38f89b9001a 0x17442fa80030e52 0x400280070e46 0x16d404885da8017)) (q (w 0x182427484bd02ca 0x204c0c080430076 0x1f745f380810a4a 0x178442f84f1015a) (w 0x1b8442282190ace 0x1ffc31686230ea6 0x2c3431c883f0dda 0x17442fa87230396))) (q (q (w 0xf1c002872b0002 0x2c15787290e3e 0x1ddc0d482f48023 0x183200ac259031a) (w 0x180430286130282 0x37416283aa802f 0x1b2c2b681810c92 0x176c2dd85030a02)) (q (w 0x10b43fd82710216 0x19b43a986e10502 0x17442fa8b0d06be 0x660e583c7002a) (w 0x18b412d80130a3d 0x4e1af866d0ba2 0xb7c2f58b29031d 0x106c08c8417008e)))))) (q (q (q (w 0x4341a185db0e3a 0x64383801302ca 0xf1c0088015002e 0x1b8400184950e3e) (w 0x18e441f86230ea6 0x2c34394800b055e 0x17442fa87230396 0x46002872b0002)) (q (w 0x3e438083cb0025 0x1c64007871d01ae 0x444dc800d0012 0x17d400187230e52) (w 0x400280070ba2 0x2412002c00b055e 0x26bc2418b5109f2 0x1c3918639107e))) (w 0x280030002 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  intro h32 h55 h59 h61 h79 h95 h97 h104 h114
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u31 := (R u95 Z1553 95)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u95 Z3252 95) 127)
  have u125 := (R u127 (R u95 Z3256 95) 127)
  have u123 := (R u127 (R u95 Z3259 95) 127)
  have u119 := (R u127 (R u95 Z3261 95) 127)
  have u111 := (R u127 (R u95 Z3262 95) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u96 := (R u127 (R u95 (R u79 Z1589 79) 95) 127)
  have u93 := (R u127 (R u95 (R u79 Z1595 79) 95) 127)
  have u91 := (R u127 (R u95 (R u79 Z1598 79) 95) 127)
  have u87 := (R u127 (R u95 (R u79 Z1599 79) 95) 127)
  have u17 := (R (R Z3987 u32 32) u96 96)
  have u81 := (R (R Z3988 u32 32) u96 96)
  have u23 := (R (R (R Z4019 u32 32) u87 87) u96 96)
  have u27 := (R (R (R Z4035 u32 32) u91 91) u96 96)
  have u29 := (R (R (R Z4050 u32 32) u93 93) u96 96)
  have u33 := (R (R Z4065 u32 32) u96 96)
  have u50 := (R (R Z4071 u32 32) u96 96)
  have good : Claims4 f s2332530 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u23 Z1186 23),(R Z2297 u61 61),Z3469⟩,⟨(R u79 Z344 79),(R u29 Z1510 29),(R (R (R Z2486 u104 104) u111 111) u128 128),Z3758⟩,⟨Z615,(R Z1900 u97 97),Z2761,(R (R Z3925 u32 32) u96 96)⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2117,Z3003,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z127 65),(R (R (R Z1283 u81 81) u91 91) u93 93),Z2332,Z3542⟩,⟨(R Z403 u104 104),Z1763,(R (R Z2620 u55 55) u59 59),Z3799⟩,⟨(R Z669 u93 93),Z1958,Z2795,(R (R Z4073 u32 32) u96 96)⟩,⟨(R (R (R Z969 u81 81) u87 87) u91 91),Z2172,(R (R Z3118 u123 123) u128 128),(R (R (R Z969 u81 81) u87 87) u91 91)⟩⟩,⟨⟨(R u1 Z211 1),(R u27 Z1343 27),Z2364,Z3613⟩,⟨(R u65 Z452 65),(R Z1796 u97 97),(R Z2671 u50 50),Z3833⟩,⟨Z721,Z2016,Z2898,Z4135⟩,⟨Z1023,Z2223,Z3223,Z1023⟩⟩,⟨⟨Z281,Z1440,(R u63 Z2388 63),Z3686⟩,⟨Z542,Z1855,Z2706,Z3873⟩,⟨Z792,(R Z2088 u33 33),(R (R Z2961 u123 123) u125 125),Z792⟩,⟨Z1100,Z2258,Z3318,Z1100⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1227,Z2307,Z3473⟩,⟨Z359,(R (R Z1547 u93 93) u96 96),(R (R (R Z2512 u17 17) u33 33) u50 50),Z3764⟩,⟨(R u29 Z624 29),(R u34 Z1910 34),Z2773,Z3949⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u34 Z2131 34),(R Z3015 u114 114),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z139,(R u18 Z1299 18),Z2342,Z3575⟩,⟨(R u1 Z421 1),(R Z1769 u33 33),(R Z2643 u119 119),Z3805⟩,⟨Z681,(R Z1982 u55 55),(R Z2805 u114 114),(R (R Z4077 u32 32) u96 96)⟩,⟨(R u18 Z983 18),(R Z2193 u59 59),(R (R Z3122 u123 123) u128 128),(R u18 Z983 18)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R u27 Z1363 27) u31 31) u59 59),Z2369,Z3635⟩,⟨Z492,(R u34 Z1802 34),Z2680,Z3840⟩,⟨(R u79 Z752 79),Z2021,(R (R (R Z2910 u104 104) u119 119) u128 128),Z4140⟩,⟨(R u29 (R u23 Z1037 23) 29),Z2230,(R (R Z3227 u125 125) u128 128),(R u29 (R u23 Z1037 23) 29)⟩⟩,⟨⟨(R Z298 u66 66),(R u29 Z1453 29),(R u63 Z2399 63),Z3719⟩,⟨(R u79 Z551 79),(R Z1875 u33 33),(R (R Z2724 u55 55) u61 61),Z3881⟩,⟨(R u79 Z805 79),Z2094,Z2968,(R u79 Z805 79)⟩,⟨(R u82 Z1113 82),Z2265,Z3327,(R u82 Z1113 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u29 (R u27 Z1236 27) 29),(R (R Z2323 u111 111) u125 125),Z3493⟩,⟨Z373,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3774⟩,⟨(R u29 Z638 29),(R u34 Z1922 34),Z2781,Z3956⟩,⟨(R u27 Z926 27),(R u98 Z2151 98),Z3085,(R u27 Z926 27)⟩⟩,⟨⟨Z185,(R u82 Z1319 82),Z2354,Z3585⟩,⟨(R u65 Z437 65),Z1780,Z2652,Z3810⟩,⟨Z701,(R (R (R Z2005 u104 104) u111 111) u119 119),Z2872,Z4108⟩,⟨(R u82 Z999 82),Z2200,Z3195,(R u82 Z999 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1394,Z2375,Z3642⟩,⟨(R Z509 u66 66),(R u98 Z1827 98),Z2690,Z3848⟩,⟨(R u79 Z761 79),Z2028,Z2932,Z4158⟩,⟨(R (R (R Z1070 u81 81) u87 87) u93 93),Z2242,(R u63 (R (R (R (R Z3247 u31 31) u55 55) u59 59) u61 61) 63),(R (R (R Z1070 u81 81) u87 87) u93 93)⟩⟩,⟨⟨(R u23 Z316 23),(R (R (R u29 Z1470 29) u31 31) u61 61),Z2456,Z3733⟩,⟨Z571,Z1882,(R (R Z2747 u119 119) u125 125),Z3885⟩,⟨(R u79 Z812 79),Z2102,(R Z2989 u50 50),(R u79 Z812 79)⟩,⟨(R u82 Z1120 82),Z2269,Z3335,(R u82 Z1120 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u29 (R u27 Z1248 27) 29),(R (R Z2328 u111 111) u125 125),Z3536⟩,⟨Z393,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),Z2610,Z3789⟩,⟨(R u79 Z648 79),(R u98 Z1948 98),Z2788,(R (R Z4067 u32 32) u96 96)⟩,⟨(R u27 Z937 27),(R u98 Z2158 98),(R Z3094 u59 59),(R u27 Z937 27)⟩⟩,⟨⟨Z194,(R u82 Z1328 82),Z2359,Z3594⟩,⟨(R u65 Z446 65),Z1791,Z2656,Z3823⟩,⟨Z716,(R (R Z2010 u111 111) u119 119),(R Z2881 u55 55),Z4120⟩,⟨(R u82 Z1009 82),(R Z2218 u111 111),(R Z3199 u61 61),(R u82 Z1009 82)⟩⟩,⟨⟨Z262,(R u27 Z1403 27),Z2379,Z3680⟩,⟨(R u27 Z522 27),(R u98 Z1840 98),(R Z2696 u114 114),Z3860⟩,⟨(R (R u79 Z772 79) u111 111),Z2074,(R (R Z2938 u59 59) u61 61),Z4164⟩,⟨(R u18 Z1083 18),Z2254,(R u63 Z3269 63),(R u18 Z1083 18)⟩⟩,⟨⟨Z330,(R u29 Z1506 29),Z2474,Z3739⟩,⟨Z597,Z1892,Z2753,Z3908⟩,⟨Z821,(R Z2111 u97 97),Z2994,Z821⟩,⟨(R (R (R u23 Z1153 23) u31 31) u55 55),Z2275,Z3384,(R (R (R u23 Z1153 23) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u23 Z1189 23),(R Z2299 u61 61),Z3470⟩,⟨(R Z349 u87 87),(R Z1526 u32 32),Z2488,Z3760⟩,⟨Z616,(R Z1901 u97 97),Z2762,Z3928⟩,⟨(R u82 Z906 82),(R u34 Z2122 34),Z3004,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1288,Z2333,Z3543⟩,⟨(R Z404 u104 104),Z1764,Z2623,Z3800⟩,⟨Z671,Z1959,Z2799,(R (R Z4074 u32 32) u96 96)⟩,⟨(R u18 Z972 18),Z2174,(R (R Z3119 u123 123) u128 128),(R u18 Z972 18)⟩⟩,⟨⟨(R u1 Z212 1),(R u27 Z1344 27),Z2365,Z3620⟩,⟨Z455,Z1799,(R Z2673 u50 50),Z3835⟩,⟨Z722,Z2018,(R (R (R Z2906 u104 104) u119 119) u128 128),Z4136⟩,⟨(R u29 (R u23 Z1025 23) 29),Z2224,(R (R Z3224 u125 125) u128 128),(R u29 (R u23 Z1025 23) 29)⟩⟩,⟨⟨Z287,(R (R Z1441 u91 91) u96 96),(R u63 Z2390 63),Z3688⟩,⟨(R u79 Z543 79),Z1860,Z2710,Z3874⟩,⟨Z795,(R Z2089 u33 33),(R (R Z2964 u123 123) u125 125),Z795⟩,⟨(R u82 Z1103 82),Z2259,Z3319,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z1229 u87 87) u96 96),Z2309,Z3488⟩,⟨Z361,(R (R Z1548 u93 93) u96 96),(R (R (R Z2513 u17 17) u33 33) u50 50),Z3765⟩,⟨(R u29 Z626 29),(R u34 Z1911 34),(R Z2776 u50 50),Z3951⟩,⟨Z917,(R u34 Z2134 34),(R Z3016 u114 114),Z917⟩⟩,⟨⟨Z172,(R u18 Z1303 18),Z2343,Z3577⟩,⟨(R u1 Z423 1),Z1777,(R (R Z2645 u119 119) u123 123),Z3806⟩,⟨Z687,(R Z1983 u55 55),Z2859,(R (R Z4078 u32 32) u96 96)⟩,⟨(R u18 Z985 18),(R Z2195 u59 59),(R Z3123 u128 128),(R u18 Z985 18)⟩⟩,⟨⟨(R u65 Z231 65),(R (R (R u27 Z1364 27) u31 31) u59 59),Z2370,Z3637⟩,⟨Z497,(R u34 Z1810 34),Z2681,Z3841⟩,⟨(R u95 (R u79 Z753 79) 95),Z2025,(R (R Z2911 u104 104) u128 128),Z4153⟩,⟨(R u29 (R u23 Z1038 23) 29),Z2233,(R Z3228 u125 125),(R u29 (R u23 Z1038 23) 29)⟩⟩,⟨⟨Z300,(R u29 Z1455 29),Z2435,Z3721⟩,⟨(R u79 Z556 79),(R Z1877 u33 33),(R (R Z2726 u55 55) u61 61),Z3882⟩,⟨(R u79 Z807 79),Z2096,Z2969,(R u79 Z807 79)⟩,⟨(R u82 Z1114 82),Z2266,Z3328,(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u29 Z1242 29),(R Z2324 u111 111),Z3495⟩,⟨Z382,(R u98 Z1735 98),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3784⟩,⟨(R Z640 u15 15),(R u98 Z1936 98),Z2782,Z3957⟩,⟨(R u27 (R u23 Z934 23) 27),(R u98 Z2152 98),Z3086,(R u27 (R u23 Z934 23) 27)⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1322 82),Z2356,Z3589⟩,⟨(R u65 Z440 65),Z1781,Z2653,Z3813⟩,⟨Z702,(R (R Z2006 u104 104) u111 111),Z2875,Z4110⟩,⟨(R u82 Z1000 82),Z2205,Z3196,(R u82 Z1000 82)⟩⟩,⟨⟨(R u65 Z238 65),(R u27 Z1397 27),Z2376,Z3661⟩,⟨(R Z510 u66 66),(R u98 Z1828 98),Z2691,Z3849⟩,⟨(R u95 (R u79 Z762 79) 95),Z2031,(R (R Z2933 u59 59) u61 61),Z4160⟩,⟨(R (R Z1074 u81 81) u93 93),Z2250,(R u63 Z3265 63),(R (R Z1074 u81 81) u93 93)⟩⟩,⟨⟨(R u23 Z319 23),(R (R (R u29 Z1471 29) u31 31) u61 61),Z2458,Z3735⟩,⟨Z575,Z1886,(R (R Z2748 u119 119) u125 125),Z3886⟩,⟨Z814,Z2103,(R Z2990 u50 50),Z814⟩,⟨(R u82 Z1121 82),Z2270,Z3337,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u29 Z1254 29),Z2329,Z3538⟩,⟨Z400,Z1746,(R (R Z2615 u55 55) u59 59),Z3791⟩,⟨Z653,(R u98 Z1949 98),Z2789,(R (R Z4068 u32 32) u96 96)⟩,⟨Z953,(R u98 Z2160 98),(R Z3096 u59 59),Z953⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1329 82),Z2361,Z3595⟩,⟨(R u65 Z447 65),Z1792,Z2664,Z3826⟩,⟨Z718,Z2013,(R Z2882 u55 55),Z4124⟩,⟨(R u82 Z1010 82),(R (R Z2219 u111 111) u123 123),(R Z3200 u61 61),(R u82 Z1010 82)⟩⟩,⟨⟨Z275,(R u27 Z1404 27),Z2380,Z3682⟩,⟨(R u27 Z528 27),(R u98 Z1841 98),(R Z2697 u114 114),Z3861⟩,⟨Z777,Z2076,Z2946,Z777⟩,⟨(R u18 Z1087 18),Z2255,(R u63 Z3270 63),(R u18 Z1087 18)⟩⟩,⟨⟨(R u79 Z331 79),(R u29 Z1507 29),(R (R (R Z2482 u104 104) u111 111) u128 128),Z3741⟩,⟨Z612,Z1893,Z2755,Z3909⟩,⟨(R Z829 u96 96),(R Z2112 u97 97),Z2995,(R Z829 u96 96)⟩,⟨(R (R (R u23 Z1154 23) u31 31) u55 55),Z2276,Z3432,(R (R (R u23 Z1154 23) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u23 Z1192 23),(R Z2300 u61 61),Z3471⟩,⟨Z353,Z1545,Z2499,Z3762⟩,⟨Z617,(R Z1903 u97 97),Z2767,Z3936⟩,⟨(R u82 Z907 82),(R u34 Z2125 34),Z3010,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z129 65),(R u18 Z1293 18),Z2339,Z3572⟩,⟨Z406,Z1765,(R (R Z2641 u119 119) u123 123),Z3801⟩,⟨Z674,Z1971,(R Z2802 u114 114),(R (R Z4075 u32 32) u96 96)⟩,⟨(R u18 Z974 18),Z2179,(R (R Z3120 u123 123) u128 128),(R u18 Z974 18)⟩⟩,⟨⟨(R u65 Z221 65),(R u27 Z1349 27),Z2367,Z3632⟩,⟨Z486,(R u34 Z1800 34),Z2678,Z3837⟩,⟨Z723,Z2019,(R (R Z2907 u119 119) u128 128),Z4137⟩,⟨(R u23 Z1027 23),Z2228,(R (R Z3225 u125 125) u128 128),(R u23 Z1027 23)⟩⟩,⟨⟨Z288,(R (R Z1442 u91 91) u96 96),(R u63 Z2394 63),Z3697⟩,⟨(R u79 Z545 79),Z1866,(R (R Z2721 u55 55) u61 61),Z3875⟩,⟨(R (R Z798 u15 15) u32 32),Z2091,Z2965,(R (R Z798 u15 15) u32 32)⟩,⟨(R u82 Z1107 82),Z2261,Z3323,(R u82 Z1107 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z1230 u87 87) u96 96),Z2311,Z3489⟩,⟨Z362,(R u34 Z1719 34),Z2525,Z3771⟩,⟨(R u29 Z628 29),(R u34 Z1916 34),(R Z2778 u50 50),Z3952⟩,⟨(R u27 (R u23 Z922 23) 27),(R u98 Z2145 98),(R Z3017 u114 114),(R u27 (R u23 Z922 23) 27)⟩⟩,⟨⟨Z173,(R u18 Z1306 18),Z2345,Z3579⟩,⟨(R u1 Z424 1),Z1778,(R (R Z2646 u119 119) u123 123),Z3808⟩,⟨Z695,(R Z1984 u55 55),Z2870,Z4104⟩,⟨(R u82 Z997 82),(R Z2196 u59 59),Z3177,(R u82 Z997 82)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R u27 Z1366 27) u31 31) u59 59),Z2371,Z3639⟩,⟨Z498,(R u34 Z1811 34),Z2682,Z3842⟩,⟨(R u95 (R u79 Z756 79) 95),Z2026,Z2912,Z4154⟩,⟨(R u23 Z1039 23),Z2235,(R Z3229 u128 128),(R u23 Z1039 23)⟩⟩,⟨⟨(R u23 Z306 23),(R u29 Z1464 29),Z2450,Z3722⟩,⟨(R Z562 u91 91),Z1880,Z2732,Z3883⟩,⟨(R u79 Z808 79),Z2097,Z2977,(R u79 Z808 79)⟩,⟨(R u82 Z1115 82),Z2267,Z3331,(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1245,(R (R Z2325 u111 111) u125 125),Z3496⟩,⟨Z385,(R u98 Z1736 98),Z2594,Z3786⟩,⟨(R u79 Z645 79),(R u98 Z1937 98),Z2783,Z3959⟩,⟨(R u27 (R u23 Z935 23) 27),(R u98 Z2154 98),(R Z3092 u59 59),(R u27 (R u23 Z935 23) 27)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1323 82),Z2357,Z3591⟩,⟨(R u65 Z441 65),Z1789,Z2654,Z3816⟩,⟨Z703,(R (R (R Z2008 u104 104) u111 111) u119 119),Z2878,Z4112⟩,⟨(R u82 Z1007 82),Z2211,Z3197,(R u82 Z1007 82)⟩⟩,⟨⟨(R u65 Z239 65),(R u27 Z1398 27),Z2377,Z3665⟩,⟨Z512,(R u98 Z1829 98),Z2692,Z3854⟩,⟨(R u95 (R u79 Z764 79) 95),Z2064,(R (R Z2934 u59 59) u61 61),Z4161⟩,⟨Z1076,Z2252,(R u63 Z3266 63),Z1076⟩⟩,⟨⟨(R Z322 u15 15),(R (R (R u29 Z1473 29) u31 31) u61 61),Z2459,Z3737⟩,⟨Z584,Z1887,(R (R Z2750 u119 119) u125 125),(R (R Z3903 u32 32) u96 96)⟩,⟨Z816,Z2106,(R Z2991 u50 50),Z816⟩,⟨(R u23 Z1141 23),Z2271,Z3339,(R u23 Z1141 23)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1271,Z2330,Z3539⟩,⟨(R Z401 u104 104),Z1751,(R (R Z2616 u55 55) u59 59),Z3792⟩,⟨(R u79 Z657 79),(R u98 Z1950 98),Z2793,(R (R Z4069 u32 32) u96 96)⟩,⟨(R (R (R Z964 u81 81) u87 87) u91 91),(R u98 Z2163 98),Z3111,(R (R (R Z964 u81 81) u87 87) u91 91)⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1331 82),Z2362,Z3596⟩,⟨(R u65 Z449 65),(R Z1794 u97 97),Z2665,Z3829⟩,⟨Z719,Z2014,(R Z2883 u55 55),Z4129⟩,⟨(R u82 Z1011 82),(R (R Z2221 u111 111) u123 123),(R Z3201 u61 61),(R u82 Z1011 82)⟩⟩,⟨⟨Z276,(R Z1420 u32 32),Z2381,Z3683⟩,⟨(R u27 Z532 27),(R Z1850 u104 104),(R Z2699 u114 114),Z3866⟩,⟨Z788,Z2080,(R (R Z2959 u123 123) u125 125),Z788⟩,⟨(R u18 Z1089 18),Z2256,(R u63 Z3272 63),(R u18 Z1089 18)⟩⟩,⟨⟨(R u79 Z335 79),(R u29 Z1508 29),(R (R Z2484 u111 111) u128 128),Z3745⟩,⟨Z613,Z1894,Z2756,Z3914⟩,⟨(R u18 Z890 18),(R Z2114 u97 97),Z2997,(R u18 Z890 18)⟩,⟨(R (R (R u23 Z1155 23) u31 31) u55 55),Z2283,Z3446,(R (R (R u23 Z1155 23) u31 31) u55 55)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z1224,(R Z2302 u61 61),Z3472⟩,⟨Z357,Z1546,(R (R (R Z2511 u17 17) u33 33) u50 50),Z3763⟩,⟨Z618,Z1905,Z2768,(R (R Z3946 u32 32) u96 96)⟩,⟨(R u82 Z910 82),(R u34 Z2128 34),(R Z3013 u114 114),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z130 65),(R u18 Z1297 18),Z2341,Z3574⟩,⟨(R u1 Z420 1),Z1766,(R (R Z2642 u119 119) u123 123),Z3803⟩,⟨Z675,(R Z1979 u55 55),(R Z2804 u114 114),(R (R Z4076 u32 32) u96 96)⟩,⟨(R u18 Z981 18),(R Z2191 u59 59),(R Z3121 u123 123),(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z225 65),(R u27 Z1355 27),Z2368,Z3633⟩,⟨Z491,(R u34 Z1801 34),Z2679,Z3839⟩,⟨(R u79 Z751 79),Z2020,(R (R (R Z2909 u104 104) u119 119) u128 128),Z4139⟩,⟨(R u29 Z1032 29),Z2229,(R (R Z3226 u125 125) u128 128),(R u29 Z1032 29)⟩⟩,⟨⟨Z293,(R u29 Z1452 29),(R u63 Z2396 63),Z3718⟩,⟨Z547,Z1872,(R (R Z2722 u55 55) u61 61),Z3880⟩,⟨(R u79 Z804 79),Z2093,Z2966,(R u79 Z804 79)⟩,⟨(R u82 Z1109 82),Z2262,Z3325,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1235,Z2320,Z3491⟩,⟨Z363,(R u34 Z1720 34),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3773⟩,⟨(R u29 Z637 29),(R u34 Z1917 34),(R Z2779 u50 50),Z3955⟩,⟨(R u23 Z924 23),(R u98 Z2148 98),Z3071,(R u23 Z924 23)⟩⟩,⟨⟨Z184,(R u82 Z1316 82),Z2348,Z3582⟩,⟨(R u65 Z434 65),Z1779,Z2647,Z3809⟩,⟨Z700,Z1997,Z2871,Z4105⟩,⟨(R u82 Z998 82),Z2198,Z3194,(R u82 Z998 82)⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R u27 Z1367 27) u31 31) u59 59),Z2374,Z3641⟩,⟨(R Z506 u66 66),(R u34 Z1813 34),Z2683,Z3847⟩,⟨(R u95 (R u79 Z758 79) 95),Z2027,Z2922,Z4157⟩,⟨(R u29 Z1043 29),Z2240,(R u63 Z3235 63),(R u29 Z1043 29)⟩⟩,⟨⟨(R u23 Z310 23),(R (R (R u29 Z1469 29) u31 31) u61 61),Z2453,Z3724⟩,⟨Z565,Z1881,Z2736,Z3884⟩,⟨(R u79 Z810 79),Z2100,Z2978,(R u79 Z810 79)⟩,⟨(R u82 Z1119 82),Z2268,Z3333,(R u82 Z1119 82)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R u29 (R u27 Z1247 27) 29),(R (R Z2326 u111 111) u125 125),Z3531⟩,⟨Z387,(R u98 Z1739 98),Z2598,Z3787⟩,⟨(R u79 Z646 79),(R u98 Z1938 98),Z2787,Z3960⟩,⟨(R u23 Z936 23),(R u98 Z2157 98),(R Z3093 u59 59),(R u23 Z936 23)⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1325 82),Z2358,Z3593⟩,⟨(R u65 Z443 65),Z1790,Z2655,Z3817⟩,⟨Z706,(R (R (R Z2009 u104 104) u111 111) u119 119),(R Z2880 u55 55),Z4113⟩,⟨(R u82 Z1008 82),(R (R Z2217 u111 111) u123 123),(R Z3198 u61 61),(R u82 Z1008 82)⟩⟩,⟨⟨Z244,(R u27 Z1402 27),Z2378,Z3670⟩,⟨Z516,(R u98 Z1839 98),Z2693,Z3858⟩,⟨(R u95 (R u79 Z767 79) 95),Z2070,(R (R Z2935 u59 59) u61 61),Z4163⟩,⟨(R u18 Z1081 18),Z2253,(R u63 Z3267 63),(R u18 Z1081 18)⟩⟩,⟨⟨(R u79 Z328 79),Z1500,Z2460,Z3738⟩,⟨Z590,Z1888,(R (R Z2752 u119 119) u125 125),Z3906⟩,⟨Z818,Z2109,Z2992,Z818⟩,⟨(R (R (R u23 Z1151 23) u31 31) u55 55),Z2273,Z3341,(R (R (R u23 Z1151 23) u31 31) u55 55)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z1282 u81 81) u91 91) u93 93),Z2331,Z3540⟩,⟨(R Z402 u104 104),Z1752,(R (R Z2619 u55 55) u59 59),Z3794⟩,⟨(R u79 Z659 79),(R Z1955 u104 104),Z2794,(R (R Z4070 u32 32) u96 96)⟩,⟨(R (R (R Z965 u81 81) u87 87) u91 91),Z2166,Z3112,(R (R (R Z965 u81 81) u87 87) u91 91)⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1332 82),Z2363,Z3603⟩,⟨(R u65 Z450 65),(R Z1795 u97 97),(R Z2670 u50 50),Z3830⟩,⟨Z720,Z2015,(R Z2884 u55 55),Z4132⟩,⟨(R u82 Z1012 82),(R (R Z2222 u111 111) u123 123),Z3220,(R u82 Z1012 82)⟩⟩,⟨⟨Z277,Z1436,(R u63 Z2385 63),Z3684⟩,⟨(R u79 Z539 79),Z1852,Z2700,Z3868⟩,⟨Z790,Z2083,(R (R Z2960 u123 123) u125 125),Z790⟩,⟨(R u18 Z1094 18),Z2257,Z3317,(R u18 Z1094 18)⟩⟩,⟨⟨(R u79 Z341 79),(R u29 Z1509 29),(R (R (R Z2485 u104 104) u111 111) u128 128),Z3756⟩,⟨Z614,Z1898,Z2757,Z3916⟩,⟨(R u18 Z891 18),(R Z2115 u97 97),Z2998,(R u18 Z891 18)⟩,⟨Z1182,Z2285,Z3458,Z1182⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
