import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2457767 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 16241279072) (lf 286727) (lf 286727)) (lf 15906250925) (lf 16443416787) (lf 3547567)) (node (lf 3422773267) (lf 100617327796375) (lf 68725987057741) (lf 3309941)) (node (lf 12550660251) (lf 11953940565911115726914) (lf 129758144512170) (lf 128653330300956)) (node (lf 811043) (lf 14027432139) (lf 3162371) (lf 12482797626))) (node (node (node (lf 1400973) (lf 133056611369066) (lf 1400973) (lf 1400973)) (lf 62125695672337) (lf 119311441748119) (lf 3408207)) (node (lf 47830836387863) (lf 12416622745) (lf 63229100089443) (lf 83572547584016)) (node (lf 8117414157133615939724) (lf 127008023060679) (lf 62129454063665) (lf 128653464518686)) (node (lf 127005875314855) (lf 1504246261309030414) (lf 3457297) (lf 786496))) (node (node (lf 1171471) (lf 133602945179827) (lf 14564384969) (lf 3318163)) (node (lf 48932092846101) (lf 103366643761306) (lf 1892455) (lf 133050571571216)) (node (lf 87421510402190) (lf 15638012103) (lf 133605898215603) (lf 16241279011)) (node (lf 12416589993) (lf 62128917192777) (lf 3490079) (lf 117661569302606))) (node (node (lf 82209907429036952849072136) (lf 12148170901) (lf 121510733439131) (lf 3359083)) (node (lf 1269787) (lf 103916332548268) (lf 62129453998121) (lf 133051108442136)) (node (lf 53330676293661) (lf 129206509478091) (lf 843831) (lf 1425532)) (node (lf 15772016811) (lf 133605361361107) (lf 3326259) (lf 14362214486)))) (node (node (node (node (lf 1543626759) (lf 15705350250) (lf 1543626759) (lf 1543626759)) (lf 97318524510375) (lf 16443482325) (lf 3293509)) (node (lf 29138736029715) (lf 100617260679318) (lf 121510733389981) (lf 3252619)) (node (lf 981886983952629915) (lf 1745101) (lf 68727060930667) (lf 11678236702)) (node (lf 10773348927599370633250) (lf 14832771277) (lf 3260675) (lf 12483035194))) (node (node (node (lf 1663119) (lf 16241361010) (lf 1663119) (lf 1663119)) (lf 97318524493969) (lf 118761685926038) (lf 3162451)) (node (lf 47832447049751) (lf 33539064487963) (lf 133606435250403) (lf 100065222246416)) (node (lf 18144022454287) (lf 126458200129735) (lf 1657386792259289136) (lf 1425443)) (node (lf 126456052383911) (lf 114363102478478) (lf 3326229) (lf 917568))) (node (node (lf 1216014781417381894) (lf 133053122248883) (lf 14564270233) (lf 3473761)) (node (lf 84628054252200188107210772) (lf 35738222026797) (lf 13208337187768711561254) (lf 11678187544)) (node (lf 35736342749213) (lf 14027399305) (lf 133605831098546) (lf 1425472)) (node (lf 1400875) (lf 114912858284177) (lf 3227941) (lf 15369617486))) (node (node (lf 114910844690577) (lf 12685058197) (lf 120960977617050) (lf 3506539)) (node (lf 32437539397651) (lf 35737953509409) (lf 15638012073) (lf 11678220316)) (node (lf 53330676293649) (lf 15772262603) (lf 2007257) (lf 113261912113206)) (node (lf 3288703019) (lf 133055538430163) (lf 3391803) (lf 14630559834)))) (node (node (node (node (lf 9740205152083120300038) (lf 16242221170) (lf 9740205152083120300038) (lf 9740205152083120300038)) (lf 792729753094504590) (lf 5973401683) (lf 3342663)) (node (lf 117108525703317) (lf 35737953558553) (lf 121510263619740) (lf 3219847)) (node (lf 121506840682651) (lf 47834058006599) (lf 68727060930637) (lf 10603749406)) (node (lf 1482925) (lf 14832738445) (lf 3482023) (lf 128655343566906))) (node (node (lf 909820593553129612) (lf 32439284441139) (lf 53332287348821) (lf 3424599)) (node (lf 118209782161559) (lf 1414163272302936090) (lf 827491) (lf 113259361976336)) (node (lf 1288047087694561294) (lf 4899528713) (lf 7852679219) (lf 548899)) (node (lf 3288670217) (lf 53331750412365) (lf 3375389) (lf 14362001475))) (node (node (lf 96217938927759) (lf 7852171315) (lf 51133398212635) (lf 3162467)) (node (lf 119307280507029) (lf 68723570860077) (lf 127008828350631) (lf 10201096216)) (node (lf 53328528793625) (lf 50033081294923) (lf 13724904574675183108148) (lf 14631157850)) (node (lf 102816082665643) (lf 114912656949392) (lf 3309863) (lf 133054732320846))) (node (node (lf 7674638256168252850316) (lf 3825655859) (lf 1810525) (lf 3375473)) (node (lf 50031738740763) (lf 1441187618913386528) (lf 58830516477995) (lf 10469531676)) (node (lf 88521223381137) (lf 15772377291) (lf 1777849) (lf 12214640694)) (node (lf 7315267629) (lf 7852433491) (lf 3326269) (lf 14630649946)))) (node (node (node (node (lf 109962438246537) (lf 15435956326) (lf 109962438246537) (lf 109962438246537)) (lf 96768768655502) (lf 5839151127) (lf 3244363)) (node (lf 1237015) (lf 12416639157) (lf 1585320401323032608) (lf 3473789)) (node (lf 121508719730837) (lf 56630151012359) (lf 130307833233612) (lf 10603986974)) (node (lf 1368103) (lf 44535523139599) (lf 3424519) (lf 548928))) (node (node (lf 13758505101) (lf 63225878437907) (lf 53332287234073) (lf 3473755)) (node (lf 117659959230615) (lf 102816351084699) (lf 1876195) (lf 15369109520)) (node (lf 720663361889681550) (lf 5973286921) (lf 7718199347) (lf 786467)) (node (lf 11879653543) (lf 62128917192783) (lf 3359007) (lf 15704342595))) (node (node (lf 13892837519) (lf 4094074901) (lf 1558296054712647706) (lf 3359079)) (node (lf 7969714099905612644488) (lf 68723839311901) (lf 127008761233574) (lf 10201333784)) (node (lf 35736342732825) (lf 12175256455500821782594) (lf 942183) (lf 15436464230)) (node (lf 129205167038635) (lf 63228026183699) (lf 3326251) (lf 14362124374))) (node (node (lf 1812111379) (lf 11437233557518980268054) (lf 53332555816989) (lf 3482023)) (node (lf 120407194837147) (lf 680003) (lf 1630361895557480490) (lf 10469769244)) (node (lf 88521156264080) (lf 7315497035) (lf 1711436585663037500) (lf 12214730806)) (node (lf 12684992683) (lf 7852499029) (lf 3440961) (lf 1876064))))) (node (node (node (node (node (lf 1161964990027153414) (lf 1015904) (lf 1161964990027153414) (lf 1161964990027153414)) (lf 12684992653) (lf 14295916693) (lf 3178821)) (node (lf 5570256915) (lf 101167352135846) (lf 68725987057693) (lf 3342709)) (node (lf 14698143899) (lf 1679561) (lf 129758144315562) (lf 10469900316)) (node (lf 368675) (lf 14832738507) (lf 3187075) (lf 113262180548666))) (node (node (node (lf 1663117) (lf 15704490090) (lf 1663117) (lf 1663117)) (lf 62126769446953) (lf 119311441649815) (lf 3457359)) (node (lf 47832447000599) (lf 12416524441) (lf 106993846205060452603936802) (lf 85771570872336)) (node (lf 8117414155484147122316) (lf 127008023109831) (lf 1657386792527921232) (lf 10604118046)) (node (lf 127005875364007) (lf 1504245711217672206) (lf 3522833) (lf 1876032))) (node (node (lf 17043571204103) (lf 133603213615283) (lf 119311441666201) (lf 3375457)) (node (lf 48932092846089) (lf 102816283967642) (lf 7047274595) (lf 9664692240)) (node (lf 1318945) (lf 13490512009) (lf 134156727894226) (lf 1015843)) (node (lf 15637815465) (lf 62127843385361) (lf 3522847) (lf 119860592590926))) (node (node (lf 114910844559501) (lf 16443154611) (lf 121510733373595) (lf 3391851)) (node (lf 17044376608787) (lf 103915929829532) (lf 13282128667113555558440) (lf 10201563160)) (node (lf 35736342700049) (lf 13893214411) (lf 712759) (lf 102266795671606)) (node (lf 15772115115) (lf 133605361377491) (lf 3359031) (lf 133055269191766)))) (node (node (node (node (lf 4764852231) (lf 917605) (lf 4764852231) (lf 4764852231)) (lf 97318524510351) (lf 14832803989) (lf 3342661)) (node (lf 10182981059645284720658) (lf 1515577) (lf 121510666338508) (lf 3342711)) (node (lf 51131384569883) (lf 1876173) (lf 62129722712141) (lf 100066161770526)) (node (lf 1417385) (lf 15906513101) (lf 3293443) (lf 12483076154))) (node (node (lf 1400987) (lf 97318457409704) (lf 118761685827734) (lf 3277139)) (node (lf 84023517546404981246148614) (lf 33539064422427) (lf 128658297356515) (lf 102264245534736)) (node (lf 17044242358287) (lf 1646665) (lf 1990771) (lf 12214255651)) (node (lf 126456052433063) (lf 114363102445710) (lf 3277079) (lf 16241279040))) (node (node (lf 10671497359) (lf 133053390684339) (lf 977398781112287384) (lf 3490145)) (node (lf 84628054252200188107210760) (lf 35738222026781) (lf 128108608643271) (lf 100065759117336)) (node (lf 53328528793629) (lf 15638143177) (lf 2007157) (lf 1425475)) (node (lf 58827831877675) (lf 114912791199944) (lf 3260709) (lf 126457662455886))) (node (node (lf 6493974569610265067656) (lf 16443220149) (lf 120960977551514) (lf 3539307)) (node (lf 50031738724379) (lf 11806208974138999439392) (lf 1049465172316979368) (lf 100066027552796)) (node (lf 88521357631641) (lf 129207314800843) (lf 2007225) (lf 117659958689846)) (node (lf 4094009387) (lf 133055538446547) (lf 3473723) (lf 15369715802)))) (node (node (node (node (lf 9740205152083657170950) (lf 1015909) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 96768768688294) (lf 5973401671) (lf 3424585)) (node (lf 117110136316053) (lf 35737953542169) (lf 53332555735073) (lf 3375485)) (node (lf 121508719730843) (lf 56630151028807) (lf 68727060930605) (lf 113260301500446)) (node (lf 1876141) (lf 15906480269) (lf 3514795) (lf 12483166266))) (node (node (lf 1155085) (lf 63225878454323) (lf 53332287348809) (lf 3211609)) (node (lf 118209782210711) (lf 1414162721943142426) (lf 860261) (lf 117657408552976)) (node (lf 1288046537603203086) (lf 5973352521) (lf 64329148424243) (lf 13825064995)) (node (lf 7046832169) (lf 62127843434573) (lf 3391773) (lf 14630469699))) (node (node (lf 113810124972175) (lf 4094107701) (lf 50033349713947) (lf 3195235)) (node (lf 101715631349911) (lf 68723570860061) (lf 127558852821190) (lf 113259898847256)) (node (lf 35736342749201) (lf 58829174317131) (lf 16443662549) (lf 1425504)) (node (lf 11745468587) (lf 1728595) (lf 3162411) (lf 13825441870))) (node (node (lf 7674638256168252850312) (lf 3825655847) (lf 53332555817045) (lf 3408241)) (node (lf 50031738707987) (lf 1441187618644951072) (lf 1630362445917470794) (lf 113260167282716)) (node (lf 88521290514584) (lf 1053962173398221003) (lf 15638143161) (lf 15369420854)) (node (lf 7315365933) (lf 5704933397) (lf 3350935) (lf 133055537627226)))) (node (node (node (node (lf 109962438312073) (lf 133056342933606) (lf 109962438312073) (lf 109962438312073)) (lf 96218677297294) (lf 5839052823) (lf 3293515)) (node (lf 17044108140563) (lf 101717107875993) (lf 1585320401054597152) (lf 3506557)) (node (lf 6936696433977169445004) (lf 98531217821732469624815622) (lf 130307833233580) (lf 10604027934)) (node (lf 10846928731713944436742) (lf 43435743043599) (lf 3211529) (lf 13825065024))) (node (node (lf 11611119757) (lf 92487031301390908245950482) (lf 12691760790363645214744) (lf 3490139)) (node (lf 117659959279767) (lf 846779546229620890) (lf 1908965) (lf 126453501706256)) (node (lf 87971601793174) (lf 99135754527527676485877768) (lf 134706483716307) (lf 15435874339)) (node (lf 12416524455) (lf 53331750412305) (lf 3408159) (lf 917571))) (node (node (lf 13892968591) (lf 7852236853) (lf 1558296054712582170) (lf 3211625)) (node (lf 7969822190145161576596) (lf 95509714816837451367415836) (lf 1908841) (lf 126454038577176)) (node (lf 53328528777241) (lf 12175328513094859710530) (lf 942167) (lf 15704899690)) (node (lf 15772000427) (lf 102158438002440724053245970) (lf 3162419) (lf 15369683030))) (node (node (lf 5570207763) (lf 101717107957927) (lf 68725718605909) (lf 3506545)) (node (lf 12550643867) (lf 811075) (lf 130307900334251) (lf 10469810204)) (node (lf 319523) (lf 6241787981) (lf 1711436585662906428) (lf 133053121708086)) (node (lf 15906218155) (lf 7852433429) (lf 3473729) (lf 15435874400))))) (node (node (node (node (node (lf 1006706695) (lf 15435874405) (lf 1006706695) (lf 1006706695)) (lf 15906349229) (lf 14832836821) (lf 3195205)) (node (lf 5570453523) (lf 101167352135830) (lf 105180088500219139439820828) (lf 3162487)) (node (lf 120409073901723) (lf 1745097) (lf 129207784521898) (lf 133051376877596)) (node (lf 434211) (lf 15906480331) (lf 3195139) (lf 117660227125306))) (node (node (node (lf 1269903) (lf 16241279088) (lf 1269903) (lf 1269903)) (lf 62126769446929) (lf 118211661586583) (lf 3490127)) (node (lf 47830836371475) (lf 833265998702641304) (lf 106994141352965631956762658) (lf 86871082516496)) (node (lf 8117414157133615890572) (lf 117661570236615) (lf 1657386792527921200) (lf 133051511095326)) (node (lf 100067236446375) (lf 114363102478534) (lf 3424531) (lf 15435874368))) (node (node (lf 43432789811215) (lf 133603213631667) (lf 14564384921) (lf 3408225)) (node (lf 84626873552489231146975240) (lf 1548349) (lf 7047274567) (lf 85772107743256)) (node (lf 18144022470681) (lf 14564335817) (lf 134156727894194) (lf 12215238710)) (node (lf 15637881001) (lf 62128917192721) (lf 3178789) (lf 13825212494))) (node (node (lf 97317584773257) (lf 12685090997) (lf 120960977617098) (lf 3441003)) (node (lf 32437673631771) (lf 35738222010417) (lf 15638257865) (lf 86871887822876)) (node (lf 53328528744465) (lf 129207314784459) (lf 1684408939645157430) (lf 12214337590)) (node (lf 1053944579064430763) (lf 119861130461395) (lf 3522871) (lf 14362312790)))) (node (node (node (node (lf 79187223900077411688054791) (lf 1876080) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 97318524477583) (lf 9003002018649834406036) (lf 3162439)) (node (lf 10182981059645553156114) (lf 35737953558581) (lf 121510666338460) (lf 3449251)) (node (lf 85837127663781805736280084) (lf 125358554317000) (lf 68726792478797) (lf 102265185058846)) (node (lf 1482921) (lf 14027432077) (lf 3326211) (lf 15369453626))) (node (node (lf 1663131) (lf 97318323159184) (lf 118211594469526) (lf 3342675)) (node (lf 100615985504407) (lf 1414163272303001642) (lf 133056343867619) (lf 9664200720)) (node (lf 1288047087694594070) (lf 5973286983) (lf 7852679267) (lf 12482723875)) (node (lf 1384489) (lf 113813011087502) (lf 3424537) (lf 1015872))) (node (node (lf 11745239183) (lf 1482805) (lf 1794139) (lf 3514795)) (node (lf 84122774184073) (lf 68723839311931) (lf 128108608643239) (lf 102264782405656)) (node (lf 18144022437905) (lf 8560262142083443769480) (lf 68727329415253) (lf 13825851470)) (node (lf 1342104577746755618) (lf 114912791199888) (lf 3309861) (lf 128656685744206))) (node (node (lf 7674566190327676371080) (lf 9002857885867424759956) (lf 990912328639266970) (lf 3244397)) (node (lf 32437673615379) (lf 1441187618913452080) (lf 1925227) (lf 102265050841116)) (node (lf 88521357631633) (lf 14698537163) (lf 1908953) (lf 119858981978166)) (node (lf 4094042157) (lf 1744981) (lf 3506491) (lf 126458467762266)))) (node (node (node (node (lf 92919001391241) (lf 1876092) (lf 92919001391241) (lf 92919001391241)) (lf 792729753094504590) (lf 5973401623) (lf 3162443)) (node (lf 116560313385109) (lf 35737953443865) (lf 1585320401323098192) (lf 3391869)) (node (lf 121508719763613) (lf 43435608825863) (lf 110016824868412175078228012) (lf 117658348077086)) (node (lf 1876149) (lf 8707854109071898132620) (lf 3547567) (lf 133053390143546))) (node (node (lf 10537279629) (lf 32439284424723) (lf 53332287348761) (lf 3359067)) (node (lf 100066162573463) (lf 103916399648939) (lf 893029) (lf 119856431841296)) (node (lf 88521357615255) (lf 7047094345) (lf 7718330451) (lf 14362001443)) (node (lf 7046897705) (lf 53331750412361) (lf 3490077) (lf 786499))) (node (node (lf 113811198713999) (lf 3825639445) (lf 1558296054712647754) (lf 3309923)) (node (lf 119307817394327) (lf 68723839311925) (lf 127558852821158) (lf 117657945423896)) (node (lf 53328528793617) (lf 58829979623499) (lf 16443662517) (lf 1425509)) (node (lf 129204361732267) (lf 63228026200147) (lf 3244331) (lf 119861129461846))) (node (node (lf 7674638256168252833928) (lf 3825655831) (lf 53332555817037) (lf 3441009)) (node (lf 10671595675) (lf 581699) (lf 1630362445917470762) (lf 117658213859356)) (node (lf 88521290514576) (lf 1679437) (lf 134155989614776) (lf 126456051843126)) (node (lf 7315234829) (lf 7852466261) (lf 3375425) (lf 14630748250)))) (node (node (node (node (lf 1171597) (lf 15436054630) (lf 1171597) (lf 1171597)) (lf 1450033) (lf 12617969311018801217558) (lf 3342667)) (node (lf 17044108140551) (lf 12416639145) (lf 12986944727638820388896) (lf 3539325)) (node (lf 8117288054694580748428) (lf 118211393167559) (lf 130307430383788) (lf 15369224222)) (node (lf 100617059377319) (lf 1504246261309063238) (lf 3293449) (lf 14362001472))) (node (node (lf 13758603405) (lf 92487031319405306755432466) (lf 14564384981) (lf 3539291)) (node (lf 1253401) (lf 103366643826858) (lf 1941733) (lf 128652524994576)) (node (lf 87971601793166) (lf 14027399367) (lf 134706483716275) (lf 15704342563)) (node (lf 11342766217) (lf 62127843434513) (lf 3440927) (lf 16241279043))) (node (node (lf 113811198828687) (lf 12416622771) (lf 1558295504352788506) (lf 3309929)) (node (lf 7969822190145161576584) (lf 103916399665309) (lf 62129454243913) (lf 128653061865496)) (node (lf 35736342732817) (lf 12175328519691929477186) (lf 942135) (lf 1425520)) (node (lf 12550791339) (lf 120410953392339) (lf 3277107) (lf 126458199326806))) (node (node (lf 3422740499) (lf 101717107957911) (lf 68725718605853) (lf 3539313)) (node (lf 14698127515) (lf 598083) (lf 129207851638955) (lf 15369207836)) (node (lf 352291) (lf 5436448781) (lf 1711436585126035516) (lf 12214829110)) (node (lf 12685025453) (lf 14564368595) (lf 3506497) (lf 15704342624))))) (node (node (node (node (node (lf 4764803079) (lf 15436914790) (lf 4764803079) (lf 4764803079)) (lf 15906218125) (lf 16443449557) (lf 3227973)) (node (lf 82814444134824463330082835) (lf 101167352037526) (lf 121510733455517) (lf 3211639)) (node (lf 14698373275) (lf 1876169) (lf 1941613) (lf 10469998620)) (node (lf 368681) (lf 13758980237) (lf 3227907) (lf 119859250413626))) (node (node (node (lf 1400975) (lf 1015920) (lf 1400975) (lf 1400975)) (lf 97318524526737) (lf 118761685926086) (lf 3539279)) (node (lf 30238650327047) (lf 1531963) (lf 106994141370980030466244642) (lf 11678122000)) (node (lf 1302559) (lf 126457663258823) (lf 1657386792527724592) (lf 10604216350)) (node (lf 126455515512999) (lf 936862535504150670) (lf 3277077) (lf 15704342592))) (node (node (lf 43432789794823) (lf 102266796671155) (lf 14564368537) (lf 3440993)) (node (lf 84628054144109948558278664) (lf 35738222026805) (lf 6913024071) (lf 86871619387416)) (node (lf 18144022470673) (lf 15638077641) (lf 134156727763122) (lf 12483674170)) (node (lf 15637749897) (lf 114912858316945) (lf 3195173) (lf 13825253454))) (node (node (lf 114910844559497) (lf 12416622741) (lf 990912328639266970) (lf 3457387)) (node (lf 50029859676187) (lf 35738221944865) (lf 15638257833) (lf 10469269532)) (node (lf 53330676293657) (lf 14698520779) (lf 2007273) (lf 12214362166)) (node (lf 1417261) (lf 133055269994707) (lf 3359035) (lf 14630518874)))) (node (node (node (node (lf 40133852209159) (lf 16241279077) (lf 40133852209159) (lf 40133852209159)) (lf 96218744414351) (lf 1761367) (lf 3211591)) (node (lf 99516339658901) (lf 35737953558569) (lf 121510666272924) (lf 3187075)) (node (lf 85837127663781805736280076) (lf 1630279) (lf 68726792478765) (lf 10603724830)) (node (lf 1876137) (lf 15906611405) (lf 3350935) (lf 126456320278586))) (node (node (lf 1663147) (lf 1466419) (lf 1777753) (lf 3359063)) (node (lf 118208171548823) (lf 1414163272303001626) (lf 133056612303075) (lf 9664225296)) (node (lf 1288047087694594062) (lf 7047028807) (lf 7852679251) (lf 524323)) (node (lf 3825606697) (lf 1712209) (lf 3522841) (lf 13825065027))) (node (node (lf 13892722831) (lf 3825639475) (lf 51133398278171) (lf 3539297)) (node (lf 101715094462613) (lf 68723570860085) (lf 128108608413863) (lf 10201071640)) (node (lf 35736342749209) (lf 1663051) (lf 68727329415221) (lf 14362722390)) (node (lf 1342130966025822242) (lf 114912791167120) (lf 3326245) (lf 13825343566))) (node (node (lf 7674638247921714299016) (lf 1499191) (lf 120410617757850) (lf 3285391)) (node (lf 50029859659795) (lf 1441187618913452064) (lf 59930564976683) (lf 10469507100)) (node (lf 88521357598865) (lf 15772278987) (lf 1908921) (lf 12214599734)) (node (lf 3288702989) (lf 5973385299) (lf 3522875) (lf 128657491050586)))) (node (node (node (node (lf 110511187435657) (lf 128658296356966) (lf 110511187435657) (lf 110511187435657)) (lf 96768768688270) (lf 5839151175) (lf 3195211)) (node (lf 116560313417877) (lf 101717107974297) (lf 1585320401323098144) (lf 3416479)) (node (lf 121506572181645) (lf 47834057990151) (lf 130307900154029) (lf 119857371365406)) (node (lf 125356406571176) (lf 1695823) (lf 3383707) (lf 12483264570))) (node (node (lf 11611021453) (lf 63225878470707) (lf 53332287332377) (lf 3391835)) (node (lf 117658348617879) (lf 103916399648923) (lf 958565) (lf 9664462864)) (node (lf 720663361889681550) (lf 7047159881) (lf 7718330419) (lf 14630469667)) (node (lf 7046766601) (lf 62127843434569) (lf 3522845) (lf 15435874371))) (node (node (lf 11745353871) (lf 7852204085) (lf 12765561280206010400794) (lf 3342691)) (node (lf 101715094462601) (lf 68723839311917) (lf 127558852591782) (lf 119856968712216)) (node (lf 53330676293663) (lf 58829979639883) (lf 1103514964915290292) (lf 1876142)) (node (lf 12550774955) (lf 63228026216531) (lf 3309867) (lf 14362083414))) (node (node (lf 1543675923) (lf 3691405335) (lf 68725987057755) (lf 3457393)) (node (lf 102815008792731) (lf 614467) (lf 1630362445917274154) (lf 119857237147676)) (node (lf 88521290481808) (lf 6241755211) (lf 1711436585663037532) (lf 128655075131446)) (node (lf 11879686315) (lf 5973385237) (lf 3408193) (lf 827488)))) (node (node (node (node (lf 1269901) (lf 15704391786) (lf 1269901) (lf 1269901)) (lf 62126769446957) (lf 119311441748167) (lf 3359055)) (node (lf 30238650343447) (lf 12416639129) (lf 1859683) (lf 3383707)) (node (lf 8117414157133615939732) (lf 127007486189767) (lf 62129722499121) (lf 126454441230366)) (node (lf 127005338443943) (lf 1504246261309063182) (lf 3244303) (lf 14630469696))) (node (node (lf 112710479126669) (lf 102816619602099) (lf 119311441764505) (lf 3244381)) (node (lf 48932092846103) (lf 103366643826842) (lf 2007269) (lf 9664593936)) (node (lf 87971601760398) (lf 14564270279) (lf 134706483585203) (lf 917539)) (node (lf 15637749927) (lf 62128917192781) (lf 3473695) (lf 1015875))) (node (node (lf 82209907429036952849072140) (lf 12685058227) (lf 121510733439179) (lf 3342697)) (node (lf 7969822190145161560200) (lf 103916399599773) (lf 62129454243881) (lf 10201464856)) (node (lf 53328528777233) (lf 120410416455883) (lf 843863) (lf 16241770610)) (node (lf 129205167055019) (lf 133605092925651) (lf 3309875) (lf 128657222615126))) (node (node (lf 5570224147) (lf 101717107859607) (lf 68725987057749) (lf 3277173)) (node (lf 120409073885339) (lf 696393) (lf 129758144512202) (lf 126454307012636)) (node (lf 417827) (lf 7315628109) (lf 14020088509751603462204) (lf 12482773050)) (node (lf 11879686285) (lf 14832804051) (lf 3522881) (lf 917600))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d22415c3e3084d 0xe72416c6a7044a 0xd14186482f8772 0xeb419e83a89063) (w 0x196634f86589067 0x17d441ac69f0b71 0x17d241cc12d106f 0x20dc178483b8d3e)) (q (w 0x4b241fc12d107b 0xf1c1d4484181e2 0x17fa422c0551087 0x164c2fe45ff8b2a) (w 0x1e22423c5c105e6 0x12a4269484981e2 0x2136221830c9097 0x1e3a427c1570935))) (q (q (w 0x190a428c7ed01e2 0x21560988853906a 0x179a42bc853109d 0xf1435d48598d3e) (w 0xf14352485b9032 0x19042e6485d8e46 0xc0442fc1890c12 0x218e1b5846490c3)) (q (w 0x1192432c28b0509 0xe04418486787c6 0x19c2435c3ab10d3 0xf24186486d8d3e) (w 0x20cc194486f878e 0x16542e14871875a 0x181c344866c8b87 0x86a28ac3010a2a)))) (q (q (q (w 0x14ec27f466d83be 0x91415e487388ca 0x21de04c828490eb 0x55c43cc0f1025d) (w 0x21ae43583ac90f7 0x21f60ab81530d6d 0x8ec2e2868f0bb5 0x2cc0a045db8312)) (q (w 0x220616682ec90ff 0x220e19e83450855 0x221610b80290a05 0x17d2443c25d048d) (w 0x222e156888990b2 0x22360ab82cd05de 0x1bdc379836b0e01 0x22461fe8868911f))) (q (q (w 0xc0431f86890c0d 0x68c26a4485890a 0xbc441b81308c7f 0x1a5434b86449127) (w 0x225e057813e912b 0x1d3c44cc0af0275 0x2bc3b5489b8e12 0x1f0244ec13b015a)) (q (w 0x4ec09e80af00ba 0x228602e813c913f 0x1a4a451c0570e89 0x193432548a58b2e) (w 0x1264454c5fd114f 0x188e33c86229157 0x1262312c64d0c49 0x1a5c2fb48ad90a6))))) (q (q (q (q (w 0x1a7c31a48af8d2a 0x17b2459c6431163 0x1a5c2f448b58b26 0x18ea45bc5bb0bd3) (w 0x22c434948b5916a 0x22ee45582f09173 0x6242d3866f0b95 0x163c305408b8116)) (q (w 0xe9245ec5cf0602 0x10fc42648bf8646 0x178e34f85e2909b 0x18c2460c22f055d) (w 0x1a7c31746318d1a 0x230e43685b88c5f 0x23163ce85630ec9 0x231e38585630e29))) (q (q (w 0x1df2464c1d3042d 0x68c14448cb8ac6 0x233e3178642919b 0x1702468c6970d29) (w 0x17410b45938b26 0x234e3ed81968b83 0x65a46ac6030601 0x163c2e748d7902a)) (q (w 0x95442f458f8312 0x16c10d45cf8602 0x2366012821a90bf 0x74416082bd04f6) (w 0x23761b6846a91b7 0x151246fc0570279 0x238e25c88e1897e 0xafc472c02b0579)))) (q (q (q (w 0x4f401382c291cf 0x22a417848e98202 0x23b602b814091d7 0x140a477c0590f35) (w 0x1740a048f183be 0x23d62b1876e91e7 0x1402452c8a50c3d 0x1a7c30f48f78952)) (q (w 0xe8447dc64311f3 0x23fe34b863691fb 0xe84480c6230b7d 0x102c08c80969207) (w 0xa41d2440b84d2 0xdb423249058756 0x24260d184d6920f 0xbc485c1a30435))) (q (q (w 0xeac1d48329121b 0xb2c383490f80b6 0xb2c3ca4911859a 0xb643b049138e0a) (w 0x211c09849158dd2 0x1be407387e6908f 0x24660ee8216922f 0x15643f1491b80b6)) (q (w 0x164433b491d8abe 0xb428184ae923f 0x200c23e87e69243 0x81428149238df2) (w 0xe2c28e492583f2 0xc241e84927897a 0x1a7c3304929860a 0x2bc0b5813a9257)))))) (q (q (q (q (q (w 0x24be41d8660925b 0x1a4a498c8af05dd 0x99415f49339256 0x2224157493584ba) (w 0x160249cc2ef126f 0xc2e2893b8d1e 0x1604001493d8312 0x198427a45818b06)) (q (w 0x198427b45838b2e 0x24fe46886728cc3 0x1242330c5970cc1 0x2224158494187fe) (w 0x16562ca85ee9113 0x1a4a256c4b90959 0xb428245ef90b2 0xa428249438056))) (q (q (w 0x21b430f4945804e 0x16462c885fa8c3f 0x85a436c1c90435 0x164433b494783be) (w 0x19de33c86668b23 0x25260fc81fd042d 0x86a4a5c1b9042d 0x8dc157494d8056)) (q (w 0x253e10b8744846f 0x18a2331c6970cc5 0x1852314c6030d1e 0xd6430186158d1e) (w 0x20b43ae49518602 0x2556284857c92a7 0x10b4214833f064d 0x256618e842a92af)))) (q (q (q (w 0x149a4adc3e308dd 0xc8c1d6495d8a12 0x258601283a892bf 0x1bba4b1c31d0619) (w 0xac09e496585a6 0x10141864967842e 0xe24441842912d3 0x25b602e83a892d7)) (q (w 0x11a24b7c02b042d 0x64411649718706 0x2246448842a92e7 0x86a4bac3ff0619) (w 0x1741d6497783c2 0x25ee0dd81a692f3 0x165e2cb86930af9 0xc04001893b0c05))) (q (q (w 0x8c411a893c9277 0x25fe025813c92fb 0xb0a4c0c2450511 0x12e42554983848a) (w 0x261619f83248957 0x123a4c3c8eb092d 0x126a246c48d0612 0xb41d6448f878a)) (q (w 0x262e326867a9313 0x150a4c6c3e30851 0xf84234898f8812 0x4b442984969323) (w 0x256c23280e108e2 0x25c4237499387c6 0x2656050812c92e3 0x12b24cbc2450a91))))) (q (q (q (q (w 0x1a5c2dd499989a2 0x26761a8893a9337 0x267e1a3833d09ad 0x11924d0c8b70561) (w 0xbba4d1c469005a 0x165c31a49a585b2 0x108c206459788aa 0x23ec24a440d884a)) (q (w 0x13ca4d3c3b9073e 0x105424b49a98a12 0x1d94166877c9357 0x18de4cd8636935b) (w 0x266e078845b1082 0x26be1ab80e708b5 0x115433386790c71 0x98c13582bc8ccf))) (q (q (w 0x26ce429849a9363 0x39409649b5825e 0x26e6191842c936f 0x86a4ddc47708b5) (w 0xb44b0494b9296 0x26f6459849692c3 0x14c1d549bf88b2 0x270e0b7813e9383)) (q (w 0x262c32549c580a6 0x210e1af88429317 0x10ea4e3c2450a89 0x1a5c2fb82ef0526) (w 0x62416a857d0d2a 0x190434885cd0c66 0x272618086090c0a 0x272e24c82e70af9)))) (q (q (q (w 0x273626e83c10a45 0xbca4e7c0f70279 0x1d241118525036a 0x22f24e8c6710bea) (w 0x274424b818907ea 0x190c3aa87290e96 0x273a45ec3c1077e 0x50c0ab870900a6)) (q (w 0x1d8445e8576939f 0x95c17748bd8d26 0x1a4c2fa82d50afe 0x1d243b08499117a) (w 0xf8c3a8457f8c86 0x12c0b78136917b 0x274e47d839c93a3 0x26cc09649d58936))) (q (q (w 0x275e1dc85229367 0x276638480f50dd1 0xc24edc15102b6 0x78c4c149dd806a) (w 0x2786322849693bf 0x13aa305c60b0601 0x9f42ba851d0316 0x154c21e85470852)) (q (w 0x14f414149e38612 0x278e3ab89e293cb 0x221c0c684eb0ae9 0x15843a249e7848e) (w 0x5024f5c75913d3 0x22bc2be49ed80b2 0x27c602c83ac93df 0x1d3a4f1c9e313d5))))))) (q (q (q (q (q (q (w 0x1d644f189f38abe 0x272e4e5852693c7 0x15f24fac55f0eb1 0xb4c15789f78bde) (w 0x38411781070e8e 0x4b24fcc0fd0dd2 0xdbc19349fb90a6 0x17fc4d249fd884e)) (q (w 0x18042f249ff8c9e 0x1b2414f85748bcb 0x27fe4ff84969403 0x1d3a501c2d3055d) (w 0x262c24a49f593ea 0xaf43a34a058a46 0x28262a98542940f 0x109a4f1c9e30952))) (q (q (w 0x14c3844a0b864e 0x283e19483a4941b 0x55424c8853025d 0x1c2435380f1078a) (w 0xea40208059009e 0x3c44d948538e8e 0x2cc364870902a2 0x10b421784450132)) (q (w 0xc9c508c747084e 0x214c4f9874d0772 0x1d643ae89eb048a 0x25844ef4a1388ee) (w 0x6f403a485390a6 0x65c14e8283105a 0x149c0a1821d0aaa 0x214c3a683b90932)))) (q (q (q (w 0x1a5c322867313d2 0x151c2a585770d2a 0xe2c1c285071426 0x1d643ae83930a2e) (w 0x278c186876108ee 0xa0a0dec7530eae 0x11943a84a13834e 0xc341c78385037a)) (q (w 0x91a0dec75713c6 0x139c26a81a103c6 0x15242828263032e 0x145c0de84a90a86) (w 0x1d5c4f1830d070a 0xb344fb82ac837b 0x1d1c0e4874913c7 0x8bc2a082450a0a))) (q (q (w 0x12624fbc1bd0a0e 0x55c22c8a159166 0x55c3844a1781e2 0xf9432280b30932) (w 0x15dc14286950d2e 0x11dc226854b0ad6 0xb345034a198e92 0x136c5004a07858a)) (q (w 0x1264291842f02ce 0x1a5c3228673092a 0x13ec503857d0d2a 0x27dc3a48a190a8a) (w 0x27ac429874d0772 0xc241c5876108ee 0x1a563ae81bd0a0e 0x214e18683df13e5))))) (q (q (q (q (w 0x1d640de87570d2a 0x27ae16087468d2b 0x214a34ac6950ea5 0x6f43ab8695070a) (w 0xf8c4f946958eb2 0x1d640de86950ea2 0x194434786028d2b 0x70414346038602)) (q (w 0x15d413d88868ca3 0x15dc0f1854b0a8a 0x1354326841f0d36 0x125426d864b09a6) (w 0x11dc3a683b9140a 0xe2c2828761117e 0xf8c1868751070a 0x6f4283875707be))) (q (q (w 0xf9213dc6950952 0xd3c28248538802 0x14744fbc59703f6 0xf943a38309059a) (w 0x1d244298545048a 0x141c3ab844d08ee 0x1d3c2b1874507a6 0x1414015846a9403)) (q (w 0xc341c2838f1433 0x1d8250dc4a907c2 0x9ec50d87511402 0x1a5425481bd0eae) (w 0xfd44e4427b8eba 0x15dc19b821f0366 0x19ec34d85230a4e 0x272624c864b0c9a)))) (q (q (q (w 0x1b240578027027d 0x50c0ab81670e12 0x1d341dc87491392 0xe141c58505117e) (w 0x1d3c1ef830d06ea 0x1d5c3aa87290e96 0x1a5425481bd0a0e 0xb344fb49c988ee)) (q (w 0x9042738747032e 0x1d242a28575048a 0x1d14364829f10a6 0x27242078563086a) (w 0x141c3ab844d08ee 0x1a5425481bd07a6 0x158c3a24853885e 0x6f43ab8a1a9393))) (q (q (w 0x214c3b041bd8d2a 0x6f43a8875d04f6 0x68426a41bd8ea6 0x151234ac4e704f7) (w 0xc02429c5550482 0x24fc2bb46078c0e 0xc9426949f78a46 0x286e26d85229403)) (q (w 0xea250ec26b057d 0xdbc2828a1f804e 0x26cc3844a218952 0x26405980e113b6) (w 0xc9c508842d13be 0x282c22286c9085e 0x28463ac85610e8a 0x288e15682cd0e91)))))) (q (q (q (q (q (w 0x6b42ed808508b1 0x65c16882cf0552 0x151c2a585550af6 0x1a6c31a8a23045e) (w 0x190c326869f0bda 0x1ca423b84950c96 0x158429587570eaa 0x1d1c1d483af0ec2)) (q (w 0x7240f181db004e 0xaa63ac83610a06 0x11dc325c6430931 0x21042dc87610d3e) (w 0x1d1c1d48151075e 0x78c01387090d92 0xd8428180b30162 0x5a43a445b98132))) (q (q (w 0x16e44f44a238d4e 0x6f4154842f0852 0xee450842a98eb2 0x1d5c18682a90e9a) (w 0x2644c942a98eba 0xc9c081842d0e12 0x1b240ad8a0b085e 0x1ba44b08a0b088a)) (q (w 0xd9423284890712 0xc34154875112e2 0xaa64fa87530eae 0x15ea2dcc1bf09d5) (w 0x9042a349938a96 0x152c2bb4a118aaa 0x289e078845a944b 0x150a304c6090601)))) (q (q (q (w 0x276444d4a29893e 0x103c0a1815702c2 0xe7c47d849893b3 0xc02515c04511f7) (w 0x23f424d46298c52 0x54434f864a945b 0x1d4c3b085e708ee 0x1c2436480f10566)) (q (w 0xea405980b1075e 0x9c0e4874713ce 0x282c4fe850303c6 0x8bc3ab843d0852) (w 0x18ee326863a8bcf 0x151c0de85e713e9 0x11ba2f3c2a90aa6 0xac237464b820e))) (q (q (w 0x1a7e21e89fd0a06 0x27ca4f3c1430931 0x6f42f387510d3e 0x18d2154c2a90eb2) (w 0xbc27f45e79076 0x109a34fc5010c6b 0x17bc2bd483b8646 0x23dc254863493eb)) (q (w 0xaa60de82a90c6b 0xe824fec045025d 0xa441794a2f861e 0x114481812e9463) (w 0x155e25f85569207 0x1472275c4bb09d5 0x12f428c451d897a 0x146e25e851a8a33))))) (q (q (q (q (w 0xc6a0e7c17d039d 0xbdc1ae431b85ea 0xd6e17b835a86bb 0x138a1acc2f706b1) (w 0x12dc2a844e38966 0x8f60bf823c8aa3 0x66a11dc17f0475 0xbe41ed417b82f6)) (q (w 0x7360be81cc8337 0x128a1edc1810949 0x60425344a38302 0x129602b89768303) (w 0x2672253c17f0bb5 0x162c00145db85ee 0x16362c680028b17 0xa2c2c5850005))) (q (q (w 0x162400145878b0e 0x362cc800c8007 0x622043c5a5010d 0x171c0c445898b8a) (w 0x16962e481888b33 0x6222e2c5cb0311 0x181418041898b9a 0xcee309833a8603)) (q (w 0x15922e3c6870ac9 0x1a142b245c98d16 0x16ce34b85b28acb 0x322d6c68d0b59) (w 0x1a34043400d8d1a 0xcee346833a810f 0x16d22d0c6790b41 0x18042d145b58c9a)))) (q (q (q (w 0x16be30085ae8b47 0x18322dbc6010b6d 0x1a3c2e945cb8d1e 0x159634785648b9b) (w 0x185a2e9c6910ca5 0x1a442c246018d22 0x166634885988b0b 0x161a180c6910601)) (q (w 0x1a242d245878d12 0x181634486068b4b 0x1712001c66f0005 0x19042ce45c58cde) (w 0x181e320861a8b3b 0x18222c5c6410b15 0x17cc2d446098c82 0x17662f985d88b53))) (q (q (w 0x17c22f0c5f30bc1 0x17cc2c645f18be6 0xf6e17d83da8b1b 0x602251c2fb0945) (w 0x12c41ed418185f6 0x128e25884a287b7 0x12ba0c0c4b10301 0xac49044af8972)) (q (w 0x17ce0de86348963 0x280a306c8ff0c41 0x9f4443461381d6 0xabc2f785788c2f) (w 0x190616582ee8c37 0x149a155c2ab09ed 0x162c2ef464d8b22 0x194e1af8a0e8bbf)))))))) (q (q (q (q (q (q (q (w 0x1522337c3ff131d 0x4ba33cc5450802 0x38409e46859202 0x1a260e48a068d0f) (w 0xbc2345c2d70b1d 0x116a346c82d122a 0x11f4075857d1172 0xc4449d468f85a6)) (q (w 0x16441784317862e 0x11f44d74691859a 0x24861e98a288d2f 0x149a4c7c6771351) (w 0xc8c482499d923e 0x280e24f89a8935f 0x283e1ed858d0cad 0xbc2514c2c50af9))) (q (q (w 0x914473464d8c9a 0x28d61e985469467 0x1a141cf4a37845e 0x28e602283bd0d0b) (w 0x219251dc4cd0505 0x3fc3a34865845e 0x269417786e9059a 0x176e1ec85da947b)) (q (w 0xe7251fc60d08a9 0x22e422c4a41861e 0x15dc452839c9487 0x165a452c50906ae) (w 0x1162522c50906ae 0x290c2bd4a478c6e 0xe72521c2d301d6 0x1c22524c5230c3e)))) (q (q (q (w 0x29042134a4b825a 0x29360fd851c9483 0x10aa527c4ff0a0a 0x8bc43b4a518132) (w 0x294e304865c90ef 0x268a52ac36b08d5 0x11f45214a5787ba 0x144c28888609487)) (q (w 0x296e468857894b3 0x184a52ec5090a45 0x11f429c852f13ea 0x297e070846a93eb) (w 0x293a530c34f08c9 0xf4c2144a4f86d6 0xbcc2c8852894c7 0x39c23e845894cb))) (q (q (w 0x29a604a812494cf 0x66a535c757032d 0xd5c22a46298c52 0x2c18d4a6d87a6) (w 0x29c6453849494df 0x1152539c0af0851 0x12a41e984ff069e 0x17fc3134a758552)) (q (w 0xe743078a6e94ef 0xbba53cc301073e 0x27643644a7b82ce 0xc3c1e9842693b3) (w 0x29fe417845514fb 0x1162540c3e9084d 0x2a160708a8387a6 0x2a1e384889b14e6))))) (q (q (q (q (w 0x134a4ecc16713b1 0x29bc1ce4a898642 0x27643a44a6f873e 0x2c0418a0e9517) (w 0xe7c22d845509e6 0x23e4458892b073a 0x283e1ab84950c86 0x183c0cd82ff14dd)) (q (w 0x20c00185850c56 0x116c22a800b0b0b 0x23e4458839d073e 0x13fa546c4950c86) (w 0xc842154a8f8952 0x2a4e058842a9523 0x2a561bd83770739 0x3f454bc37108d5))) (q (q (w 0x4f4014846a9533 0x2a7607e846a9537 0x268a54fc35d0739 0xddc2794aa187c6) (w 0x163c32f4aa386fe 0x256c07e8490954b 0x2aa644a8496954f 0xd2c2134aab8af6)) (q (w 0x2ab615483211096 0xdc41818305154d 0x256a553c3e30552 0xc0c28e4aaf81fa) (w 0x2a3c28281bd03f6 0xd0426a4ab18952 0x3fc15f4ab389b2 0x2ade04c842c956b)))) (q (q (q (w 0xb0c160825f0491 0x2aee456812c9573 0x78c55ec0fb0581 0x151c07088c0957f) (w 0x1a343a44ac188d2 0x1a9c374874902ba 0x2b0e284875a8d1b 0x1d1a562c5110a45)) (q (w 0x2645314ac793be 0x2b261a7846a94c7 0x37a565c2450505 0x298c22c4097812e) (w 0x291e523812c94c7 0x1ba2566c58f0d05 0x121c1864acf81f2 0x3e44bf4ad18912))) (q (q (w 0x5840b486e90d4e 0x2b4e0a187090e92 0x13fc282838f1499 0x2b562ad875e949b) (w 0x2b5e2d285d5039d 0x2a5a56cc5590eb1 0x2b6e3848a978206 0x1114568804b02f1)) (q (w 0xe84187842b0882 0x1d5c09d887f0082 0x15743a281030166 0xee424c864311f2) (w 0x11c4384875f0eba 0x1d4c56a874f15b6 0x12c0b286a695b7 0x1c2444d813d0d92)))))) (q (q (q (q (q (w 0x2b4c56d489b8286 0x185446a4ad38ea6 0x2b4c3a84adb953e 0x294e52984e295a7) (w 0x20b41cf861f0a4d 0x5041a7816d0082 0x2b7607c846b0276 0x23442be89150e91)) (q (w 0x1ba424184990c8a 0x1d3c3a280b315ba 0xee4284855b0aba 0x1d443b0875b0eba) (w 0x22542be4add8e12 0x120c1698adf8932 0x1d4c56e875e95c3 0xee43ae4add95a6))) (q (q (w 0x2a6e07c8a9a95c7 0x2a6c37481610e91 0x1d4456e81430e12 0x9741254a9b8ea6) (w 0x1ba256ec289050e 0x7341958ae115a2 0x13d432f85d509c6 0x153c296858f0b4a)) (q (w 0x15dc2be81b303da 0x1d5c28485230a4e 0x190c49587290eaa 0x19144688649123e) (w 0x226a572c4710932 0x156c3ae8ae50206 0x1d6c38484c115c6 0x10aa573cad90ec2)))) (q (q (q (w 0x2a6a574c3210882 0x1d4c3af8ad315ce 0x1045174a9b8ea2 0xc32569c1410856) (w 0x2a22573c441087a 0xd9450c4a8989ca 0x28663ab8a89061a 0x12c43a3850715c1)) (q (w 0x11ac54e86e9020e 0x1d5c52b8a1906e2 0x1d3c3a983b90ea2 0x1d743a481570ab6) (w 0x1d8454d87530ebe 0x11fc21884949433 0x134c19f8a0095d7 0x1124223830c95db))) (q (q (w 0x1d7c50c8ad895df 0x10141c488309433 0x2bc60ab87489063 0x29061a7845f1481) (w 0x281c16689f913d5 0x13ec28e857d124a 0x11c43b08507071e 0x14c42bd44fb949a)) (q (w 0x78c3a382cd055a 0x290427d85030392 0x23442ad874f0e92 0x190c322859511f2) (w 0x1d7c57884990c9e 0x1d741dc84710ec2 0x874013807089f7 0x5cc346891505e2))))) (q (q (q (q (w 0x1b2428181510e92 0xd941c783910912 0x1d3c2ff8ae7088a 0x20c424a855b0c9e) (w 0x1d7c3ab84fb085e 0x1d741dc8471024e 0x1d4454d8a190ea6 0x1a361f3846489f7)) (q (w 0x294a492c2cd05dd 0x148c29383370366 0x27e61b38a9c93d7 0x1ba448a848315bd) (w 0x1d24186815713f2 0x156c3a78a571512 0x1d5c3ae83b90a12 0xbc2503c7610ebe))) (q (q (w 0x29844ea4a19859a 0x295e217830f083e 0x2b643ad84af140d 0x2a6c3a987510ebe) (w 0x2b943ae4a0789f6 0x1d7c2608ae315e2 0x1d7c56c87610eb6 0x1d4c3a884fb140e)) (q (w 0x92415e44fb9536 0x1d244168a188493 0x16242e681cc940f 0x298626d84d28b9b) (w 0x2cc2148a8515a5 0xb1455f8914950b 0x4b254dc7610afa 0xc3c4174a6394c6)))) (q (q (q (w 0xf4c2298ad3884e 0x2b960f1850295bf 0x3c43a38a9b0a0e 0x298c56f8455069e) (w 0x15743a28a850e12 0x170c47c88b111a2 0x126432786430c8a 0x1d743a483b913b2)) (q (w 0x11dc3af8ad50e9e 0x2a6e3a984fb0ec2 0x2a1256ac26b0aad 0x372542c8f91162) (w 0x1a442944adf802a 0x2bc649589a88d23 0x148c4fb86710a5a 0x136c3ae83b90a12))) (q (q (w 0x11dc3ad83570ebe 0x14b427949f789f6 0x20bc310866315e7 0x1d64269830f114a) (w 0x1d742ac83b90a12 0x1d7c3b0847713ee 0x2a6c3ad8357095e 0x176a452c75309f6)) (q (w 0x94c04645db87aa 0x39c09480cb018e 0x4a604c80b30e12 0x27de04c80b31495) (w 0x169c46a83310251 0xc2c0842d0af6 0xf4c29783d507b2 0x26ec22a830f0016))))))) (q (q (q (q (q (q (w 0x22c4468839d073e 0x190c32285af11f2 0x1d2c3aa84950c9e 0x156c3a784770e52) (w 0x10bc3af855d0e8a 0xc54270833a8253 0x161c30285a5001e 0x144c16781cf0baa)) (q (w 0x114c2bb857b0566 0x14bc1ea83d90a72 0xd5c394874b0eaa 0xc561668986801f) (w 0x226c0b68749105a 0x1ba438480b30276 0x116407080eb01e2 0xdd42ae8745001e))) (q (q (w 0x1114364875715ce 0x191c3af855b0e9e 0x190c458864f0b2a 0x11dc24a864511a2) (w 0x3e452842f09f6 0xa1c21684d109fd 0x114c2bb89f70a0e 0x156c3a783d30a5e)) (q (w 0xcc61a7855d0e8a 0x140c16085071451 0xcc422c80e103c6 0x1d2400781670e8e) (w 0x193c2e185710eba 0x191446886431162 0x1d6c1a7842f092a 0x11dc571812906ae)))) (q (q (q (w 0x2b9c1ba84450d92 0x1d5c3af855b0e9e 0x1d4c3b084fb114a 0xaa2007c75f15b2) (w 0x12a419f8aed083e 0x22c422a41299096 0x13fc321834f0663 0xa141dc8541092a)) (q (w 0x10bc23b85710eba 0xf4c0de85610e8a 0x1d3c22082a90842 0x15b409487590abe) (w 0xaa445e8397001e 0x1d642af874f0882 0x3c1cb856d0252 0x13940de869e8253))) (q (q (w 0x3c456342a98952 0x2a143848a6301c2 0x190c2e188b10677 0xee44ec84990c9e) (w 0x4a4007875d0e92 0x15843a2876108ee 0x27cc00782a90eb2 0xaa600782a90eb2)) (q (w 0xaf21eac9310af5 0x1d1c229c24503b2 0x3a270c2c5059a 0x17ca19dc8b10676) (w 0x15843ac884b0642 0x190c2e1833b0e8a 0x3c4ec84990c9e 0x192433889ca8677))))) (q (q (q (q (w 0x188c47c850711a2 0xd3c417869f0c42 0x212c2548ab1061e 0xcec3a7855f0eb2) (w 0xaa43ae87490772 0x1d84094800f08ee 0xaa65538aa08253 0x157c3ac83711561)) (q (w 0x4a43a882a90e9e 0x2812094c00f0ea6 0x2a3219dc3b90a12 0x14ac394874b15c6) (w 0x2bc432144fb801e 0xee419d84950986 0x169e0b383148b4b 0x103c27d85a50eb9))) (q (q (w 0x11dc217875b06ae 0xee42848a0e89f7 0x1d3c2af875d08ee 0x1ca43a5876109f6) (w 0x1d6c3a9800f0a56 0x115227dc42f0252 0x23e4458882f082e 0x105e1dc84950c86)) (q (w 0x169647c88b114fd 0x276424c85d58c86 0xd5c3ae87490772 0x17ce3b084770eb6) (w 0x104c2088a3f105d 0x17cc3a7875d082e 0x1d6c1ab876108ee 0x105e094875309f6)))) (q (q (q (w 0x13ee2a882ff09c5 0x12ac33f865b0982 0x7b42a185c50b32 0x15f40d9854b04b6) (w 0x247c46885270aee 0xcec24a86490c8a 0x17ce29583b90a12 0x1d6c39487550eba)) (q (w 0x1d8400783e3085e 0x136c19d875c8c8f 0x1d1c1228ab48677 0x15f2452c2cd122a) (w 0x24ac46884f50d12 0x12542a086430c8a 0x127c1dc85090be6 0xcec576875d0e92))) (q (q (w 0xe5c39487550ec2 0x1d64217800f0eb6 0x1d44323874f0abe 0xcee3a98129082e) (w 0x10bc52b8ab71365 0x544571846901c2 0x11a436480f90e12 0xf6a323c3e3088a)) (q (w 0x26a418886038c06 0x472188c5091492 0x229c334468981fa 0x272e0b3849a9263) (w 0x19a422488a70d92 0xd3c1b389a9061a 0x268c1fe80fd08d6 0x15b45768749093e)))))) (q (q (q (q (q (w 0x1d6c1cb87570772 0x1d3c2af8759085e 0x11c424186e90c8e 0x4a420b87510676) (w 0x1d843ae800f0ea6 0x256c07e89148677 0x23e44688a410afa 0x276424c86430c8a)) (q (w 0x1d841dc85090e92 0xc32224caa108e2 0x11243ae46478712 0x11c42be44498eb6) (w 0x1d1c1a782cd08ca 0x151c24f82451352 0x3c2b387490a86 0x19cc46886711256))) (q (q (w 0x1d7428483b90a46 0x10d44e549f389b6 0x272e14f86c90e92 0x297a502ca3b0a89) (w 0xb342be82af08e2 0x281411782450e8e 0xd3c4e585670e92 0xf8418683750622)) (q (w 0x229c4688aeb13e6 0x19ec33985951256 0x1424291867d0ce2 0x136c272875d0772) (w 0x14ac3a587550eae 0xafa188c759001e 0xb141668747048a 0x59c2ff82ef147a)))) (q (q (q (w 0x272c36487490c9e 0x272e007828b053e 0x20bc4f5c35313d5 0x10c420988f9123e) (w 0x15dc2f986930d32 0x1d2c3aa89a308e2 0xee43a7855f0e52 0x17ce2a5875b0a12)) (q (w 0x20bc20e8aeb13d5 0x23e4317891f114e 0xee434986990d36 0x239c3a3462f8a12) (w 0x18bc2bc82c5059a 0x134c142830f0132 0x17cc1e9853b0a7e 0x272c2ba854b0e92))) (q (q (w 0x1d2c3aa83b90a12 0x158c3a283110eb2 0x3c224874f0abe 0xcec3ae875b0ec2) (w 0x1d4c09484170ea2 0x4a61dc8a5c801f 0xc462aa82430a8d 0x284a19dc3e50a85)) (q (w 0x12a45444417848a 0xea40a88a0c8893 0x2b9c22283610d92 0x5b409e45f38eae) (w 0x1ba44e5c0530c5f 0x38407880eb0e12 0x27ce2ad874e93d7 0x56c3848acf1135))))) (q (q (q (q (w 0x22fc56c4a0582a2 0x28363ab8ae706c2 0x226a507c32309a5 0x2b6244dc15113b6) (w 0x3c3a689f3141e 0x284e029813c93b7 0x1a3244dc40f1135 0x78c3a3468d86be)) (q (w 0x1b2441685030b4e 0x28341b083c70716 0x1d3c2578ae7088a 0x1d343ab855b13b6) (w 0x1d24217875f001e 0x1d4c2b687610eba 0x276e1b783ac8b4f 0xc8c5408929009e))) (q (q (w 0x18541ad4a0d889a 0x215424c4a2991aa 0xeb450283af0082 0xdb43648709074a) (w 0x10ac04c80b10166 0x1d3c3ac87450646 0x1d342ad85590aba 0xc243464855801e)) (q (w 0x22fc01483aa8d1b 0x283c48f8a1a940b 0x1d6c25786490a12 0x26bc1d78a0d0932) (w 0x276456c87510ea6 0x169c3a9800f0e9a 0x1d7c3b087490eba 0x1d4c42a875f13e6)))) (q (q (q (w 0x149a2d3c5a70ebe 0x2b4423548559316 0xc1418e8a8093b3 0x2836117828493e7) (w 0x286e10f82230b1d 0x6f622481bd14e9 0x1d1a51dc24f094d 0xb141668915157e)) (q (w 0x15d251ec7610af6 0xa1414181bf0842 0x105e12284170a8e 0xb3415789f71419) (w 0x105c3a38a0713d6 0x170c2ff800f0e9a 0x29aa20bc7490b2a 0xa6414e82ef09c2))) (q (q (w 0x28f42a584170516 0x1d642b087490e8a 0x1d841548751037a 0x22c432785ff0b4e) (w 0x138632288d10c86 0x6f655681bd1179 0x1d743a98a8b09c1 0x22f61b78ab089c3)) (q (w 0x1d3c4f5c55f0eb2 0x169c007874d09c2 0x540d3828689c3 0x69e14f80b101ba) (w 0x27de3ac85610e8a 0x27da503c34f0751 0x226c2f986c9135e 0x125c0a1800f0e9a))))))))) (q (q (q (q (q (q (q (q (w 0x12541e286a7075e 0x17ce3ae875309c2 0x1d3c2af8a210eb1 0x138424a83af0be6) (w 0x3c3a685a70ea6 0x26a4490845489c3 0x197c34184fa8be7 0x149c0d981ed0b1e)) (q (w 0x26ba27dc25b0a46 0x1d5426084fb075e 0x192448f852b0e52 0x191446885770afa) (w 0x2cc4f6465f8a12 0x26fc07080f10e12 0xf8c12287510e8e 0x150c2a2874507a6))) (q (q (w 0x197c3ac84ab0ac2 0x191446885770a96 0xea2490c75b0a12 0x28361a789f7809e) (w 0x22943a445f38be6 0xf1435385f30ea2 0x158c27d8745075e 0x1d54490874f0abe)) (q (w 0x14ac007874d0e52 0x247c321892b1162 0xb142bb854b0c92 0x142432288d10afa) (w 0x1d1a2f9c7610eb6 0x1d241668915139e 0x130427d83c50d4e 0x15dc29587290eaa)))) (q (q (q (w 0x142432288d10afa 0x22963b08649123e 0x116422280f1150d 0x226c3a887470d92) (w 0x1d141e983e3048a 0x15842a185450e9e 0x22943ac84ab0abe 0x15dc2a585f30286)) (q (w 0x190c32288b111a2 0x1d6c284800f0e9a 0x1a042a845f38ec2 0x50c0d346818c12) (w 0x27a444d86c9088a 0x3c3a689af0eb2 0x1b2405689c4834f 0x1d240ab81670e12))) (q (q (w 0x3c3a689c90e8f 0xf1435381a70e9e 0x17cc24b8495075e 0x1d742d3875309c2) (w 0x13861c18968834f 0x22c432f81bd0eb5 0xefc34041bd8c86 0x15f42bb84fb04b6)) (q (w 0x1d544f5875b0a12 0x3c3a687290e96 0x247c3b0875d0a56 0x10c432288d10c92) (w 0x1d740de874f0866 0x3c3a687610982 0xebc5458498837b 0x1d1c51144fb935e))))) (q (q (q (q (w 0x26a232fc4990be7 0x19541ed8a0d0cce 0xf141df86a70c12 0x1d2c3aa865f075e) (w 0xb5c2be465f8a56 0x19dc49586990afe 0x26a22bfc7490ec2 0x18541ed857f06b2)) (q (w 0xefc30488d50caa 0x1d1432f85f30932 0x1d2c3aa85630822 0x10c421984c10a56) (w 0x3c3a684fb0e9e 0x22f43ad87610a12 0x3c3a681bd0eba 0x13ee5668550837b))) (q (q (w 0xbcc16a82d70446 0xfd420b828b05de 0x1d543a48a3d0a96 0x17fc3b0852b0e52) (w 0x1d3c32288d10c9e 0x15843a285f30abe 0x15fe007874d0eb2 0xfd426f81ed09f5)) (q (w 0x15dc291852704b6 0x15fc3ad85090afa 0x1d8429587290eaa 0x2344324891f0eb2) (w 0x96c177457f8c8a 0xfd420b86810516 0x14ac3a587550a96 0x1d3c2b087450bfe)))) (q (q (q (w 0x105e3a487590abe 0x105c2bb8a3d1585 0x15fc19983bf0e92 0x1d84007874d0be6) (w 0x1d1432288d10c9e 0x1a0220bc7590ac2 0x289212dc25b07ea 0x1d6c25585430a12)) (q (w 0x105c3a882a907c6 0x1d843ae855f0e9e 0x169c0d381bd0eb2 0xaa632288d10ea6) (w 0xe9220bc10713bd 0xdbc1d443a58682 0x1a9c30ac04f0aff 0x17cc24c83af078a))) (q (q (w 0x199e1ef8a088cbf 0xea41d5836312c5 0xebc1e286a7009e 0x17ce3ab85f30932) (w 0x96e2be825b0aed 0x197c25586670be5 0x15842af87450e9e 0x6f415487590eba)) (q (w 0x169c3a9800f0e9a 0x264c19d41a7834e 0xaa6016813c837b 0xc7448245a7875a) (w 0x197e12f82468be7 0x126a353c38312e9 0x13ca394c5231316 0x27e4186435986b2)))))) (q (q (q (q (q (w 0x11c407e88dc8e8f 0x11dc3a884830dd2 0x1d343a981a70ec2 0xff41f4400f801e) (w 0x1ba64c58528834f 0xea23a6c36d1065 0x22d4158475386da 0x1d5e18e882a8eab)) (q (w 0x123a3acc22f0505 0x4fa3adc3c510aa 0x72427a476180a6 0x226e075845890ab) (w 0x1d12452c0f50279 0xb043b148bd80a2 0x11dc3be4915858a 0x1d1445182169243))) (q (q (w 0x24844c34963843a 0x264e16082c512eb 0x25d218ac4770629 0x1db44c98763135a) (w 0x25d410e894e92eb 0x253e017802d06da 0x272c2848ae10dd5 0x78435487630eee)) (q (w 0x258c112891b0056 0x7741604975843a 0xb143b181011327 0x1d144ba82f11432) (w 0x193c3bc877d0bfe 0x253c1d483af0936 0x78c3bb494f80b2 0x1d8c28481010582)))) (q (q (q (w 0x149c16289ad0efa 0x11c42bd497585e2 0x129c23585310efa 0xa4c07580e90eda) (w 0xb2c17782b1055a 0x5bc3b186eb0d96 0x1aa409e81dd02da 0x9c015802f0e8a)) (q (w 0x89410f82230392 0x247c468897512c6 0x192432285ff0b2a 0x1dc41dc849b0c9e) (w 0x1de4074c94f0ed2 0x95403d808a92eb 0x6bc0f780c107ee 0xbc4087810d08b2))) (q (q (w 0x17fc2db88b105de 0x1ee165864f0c86 0x1da4045c3b90ef1 0x12641d789610183) (w 0x1db423c897500f6 0x40408186eb0ec6 0x1dc439580e101ea 0xdf41fb85ce80f7)) (q (w 0x43c08681af03de 0x1c2c45e88a483df 0x5840ab86a90dd6 0x1dda12ac14302d2) (w 0xfde28385090a06 0x16de1788a191229 0x173e1d084130935 0x261a45ec48313fd))))) (q (q (q (q (w 0x1dda48ac2d90906 0xc3c516497583be 0x26b6214842d085e 0x28624e2c1df0585) (w 0x1ea4e4c4771156 0x141203dc76504aa 0x1ec3b749cf8952 0x27a6169857c80f7)) (q (w 0x1d14284897507ed 0x25d610d874487ef 0x1d124f5c9ef1431 0xb0a4f7c2c103ba) (w 0xefc31449f983c6 0x104404185350782 0x11544d4895d07de 0x22c4495891f1376))) (q (q (w 0x16dc23b85f50bf6 0x1db43bc877d12c6 0x1d9c017836d129e 0x1ec09e81430ee2) (w 0xd3c3b787651146 0x1dda2dbc8a30752 0x16de45185b70afe 0x1ec09e8143129d)) (q (w 0x253e3b787651146 0x258e11284831175 0x5bc0b586a90dd6 0x29642be49ff8286) (w 0xbbc17881af0526 0x193c32285ff11a2 0x1dc439587670932 0x1dbc4ff86cb0286)))) (q (q (q (w 0x228c03d813d0eca 0x11dc46e876c941b 0x23763b7807b08e2 0x1b2c21c84371419) (w 0x1dbc3bc813d13fe 0x27fe3b2807b1146 0x27be16689ef0ec5 0x253c46e89ff058a)) (q (w 0x16dc1d7876500f6 0x16444ae45b78efa 0x8943bb82f111bb 0x5b423586a906e2) (w 0x120c23b86eb0eda 0x50c07489ff08e2 0x1d94451807b027a 0x16dc3b487790772))) (q (q (w 0x1df2074c77d0ede 0x1d9407482c513de 0xb740cb407b80f6 0x3b42c640e985be) (w 0xbbc12b857a8b6f 0x222450c48a385aa 0x15410b4889859a 0x27be077858a929f)) (q (w 0x115e24c88b308ad 0x27fe163829305dd 0xb0a506c3611089 0x65a510c2c104be) (w 0x127c5304a238ee6 0x101c1fe8542944b 0x28f60f08030880f 0x101a51fc1df0581))))))) (q (q (q (q (q (q (w 0x16c1d644078952 0x292e1fe83e49483 0x295e4a581a90435 0x266252cc085094d) (w 0x22542bc49998a56 0x67c26a4a5f8936 0x298e03d870a94c3 0x1152535c05d0755)) (q (w 0x29fe24b8a759166 0x1512542c1bf0351 0x84a543c2430aaa 0x39c0974a8b833e) (w 0xc7e18f830c951b 0x11a254dc15f0dc9 0xcfc4b8830d080a 0xb8a553c42d0852))) (q (q (w 0x2ac60fe8aad84be 0x11bc23583ff0c8d 0x91a55ac33d0c8f 0x2ade2a4854304c6) (w 0xeaa561c29f0509 0xf8c2a448919122 0x150c1318548958f 0x91c2a44acd87c6)) (q (w 0x2ae2567c3e3159a 0x237450c4ad983ba 0x87410b48dd844a 0x2bae0d1828695c7) (w 0x25e2576c38908cd 0x6ec01781a90646 0x25e602e8219042e 0xea4191802f14ad)))) (q (q (q (w 0x1642d34af18756 0x13640df81a48b4f 0x59c36b41a589a6 0x2bde1c7851c95eb) (w 0xea257cc32309b1 0x4f255ac3ad156a 0xc841864afb8206 0x2bfe19181a495fb)) (q (w 0x12764ae898b0939 0x201a580c38907a1 0x2c0e25c84bb141e 0xc8c4af88911371) (w 0x2c161b183a89123 0xc2583c4eb0ae9 0x1472584c1fb040e 0x220c2f94b0b840a))) (q (q (w 0xf9c1ff846a9107 0xebc5034b0d8c96 0x2c3e238846a940f 0x11ac237838f1281) (w 0xe142824b118a06 0xef429443858a02 0x1ca61dc87289627 0x1ab258ac2d90df1)) (q (w 0x2c5e3d0870f02aa 0x54438b81010275 0x4ea58cc1430dae 0x1c1c0a8872701ee) (w 0x2c6423b84790dc6 0xee424a849b0286 0x1c4c07286f29633 0x120c24b4b1b8f06))))) (q (q (q (q (w 0x1db42b187d4963b 0x2c861dc839e963f 0xe142808b0b0581 0xd141a385749617) (w 0x7342c585d69647 0x2c9e4088196964b 0x85a594c78d032d 0x2cb61608b2b804a)) (q (w 0x1c740cb8b2f83a2 0x236e0fe88da9663 0x65a599c71d032d 0x15c3a44b358f46) (w 0x2ce65598324966f 0xaf259dc4a909a9 0x6ec1094b3d84ca 0xffc1f24b3f8382))) (q (q (w 0x7444a482c09683 0x2cf612e8b3c9687 0x2d161dd83c50f9d 0x2d1e23b84790e0d) (w 0xf6a5a4c94d0281 0xe725a5c58f0cae 0xd5c1cf4b4d86ae 0x2d460dd8218969f)) (q (w 0x2d1c37b84830fe9 0x4f401382c0968f 0xa44ad4b538202 0x28d62a58a3496ab) (w 0x12e418384bb1401 0x248e5a38922860f 0x85a5abc5090e41 0x2d6e0ee8b59809a)))) (q (q (q (w 0x8040c581911661 0x2a643724b31840a 0x11c423b84830e2e 0xf3418183ce96bb) (w 0xf3e1dc8498879b 0x6ec59f80270431 0x1c0094b5f8382 0x18424d83a10672)) (q (w 0xd5c22d40078776 0x2d8607f84688027 0x212a5b1c4770e2d 0x13521a5c34b067e) (w 0x7843844b6589ce 0x2da61b883e496cf 0x8044a282170e11 0x2dae25481db0a02))) (q (q (w 0x7240f189e30e19 0x1c3c283838516ba 0x2dac34f851d0e32 0x278e39384a9045e) (w 0xe14186832116d1 0x19e42a4871d0a0a 0x278e5b384a913c6 0x76c0d288531665)) (q (w 0x12a426c81bf03c2 0x91a0edc9e31096 0x1c240c881a31662 0x1474272830d0cf2) (w 0x278c26c884b0e3a 0x12a40ed83850a02 0x1c261b583a883b7 0x92a425c0550751)))))) (q (q (q (q (q (w 0x13aa29fc2630a7e 0xd5c41149e3868e 0x109c1a08a0a9663 0x1b8421a880096bb) (w 0x2da602b887e96cf 0xa0a5b5c0270425 0x16c5784b6d8496 0x22160f0888495e3)) (q (w 0x1c925b5cb6b0431 0x2dc638f8b6f83b6 0x6fe0e181bf0431 0x24625b9c10110fd) (w 0x11a44914b7580ae 0xd0c00c4b7788e2 0x1a940b4871896f3 0x724281487d90fa))) (q (q (w 0x2df604780de96f7 0x22ee16581611175 0x16e25bfc4211495 0x21f458b45b98976) (w 0x12c625c84b090fb 0x1a02314c2f90c51 0xbdc5144681896e 0x2c5e0be8b249453)) (q (w 0x194a48ac1611229 0x11044f946538606 0x27d616989f493e7 0x1262c3859f0091) (w 0x2a122c3c1f310c1 0xeec361459f899e 0xd5c3474a858fa6 0x2e061e98956964b)))) (q (q (q (w 0x25525c1c3270855 0x2e1e3228b8591a2 0x2e2612081d31669 0x21c25c5c50909e9) (w 0x56c3774b8d805e 0x2e460158b2a971f 0x259a5c9c0571149 0x1504256496780ae)) (q (w 0x2e5e056813a972b 0x1f12552caa509c5 0x12ba5ccc6b7077a 0x9041414b9b8482) (w 0x14041c2851c973b 0x2ce659c84d8973f 0x2ad25d0c36f10e1 0x15042374ba386da))) (q (q (w 0xd5c22e4ba5895e 0x2ea60ef8b2c974f 0xa125d5c1d50425 0x12e40cb4bad8162) (w 0x2ec611f8196975f 0xe925d9c4010aad 0x1dda1d2c4eb068e 0xf8c2a14ba99752)) (q (w 0x2e1e5c383ce976b 0x2742c64bb78906 0x2eee07f846a9773 0x192a5dec36f0a09) (w 0x2bdc2814bbf86e2 0x255449f895c9783 0xb0416f8bb0927f 0x8fc15d4bc38586))))) (q (q (q (q (w 0x286c3054bc585ba 0x10b419f8968978f 0x8fc2ab433f8852 0x944a44969848a) (w 0x3ec5e24bc98586 0x2f265e482bc978b 0x2f2e5cf82010a01 0x15ea5e6c1a30505)) (q (w 0x1c7a51ac459146a 0x1c825e7c70b0ac2 0x2baa5e8c72503b6 0x2cfc5d74bd38166) (w 0xa745d74bd5967a 0x28744e34bd78532 0xac017895a943b 0x117e22f842697b3))) (q (q (w 0x2c4a5edc41b0261 0x16fc481891f098a 0x1141de887901e2 0x2f763e481969207) (w 0x1f9a5efc0e50ded 0x2f7a5f0c7c506ae 0xd5c4cd4bdf81e2 0x2f960e4821297c7)) (q (w 0x1b525f3c5611035 0x1b925f4c0a9013e 0x1bb25f5c0eb01e2 0x2843c24bed81ce) (w 0x1daa5f7c6cd0e1a 0x2fa65f486cb0142 0x65a5f8c7f9032d 0xd3c27b4bf3900e)))) (q (q (q (w 0x2a9e1f18aa697eb 0xd1619e83451055 0x78c2828b950585 0x271a5cac64b020e) (w 0x53c1774bf78ad6 0x144c2bc4bf98522 0x151432b854b0b1e 0xab25fdc49f0302)) (q (w 0xa6405a4bfd839e 0x17843414bff8542 0x1786128823b0aa2 0x30062ae85630fc5) (w 0x116a601c2450a8d 0x8040384c058eaa 0x11c40904207840e 0x1f043298a4e980f))) (q (q (w 0x194e3f083af0772 0x293e27f836b0f81 0x3026056804b027d 0x1a2a605c47f0c11) (w 0x2f2c596468b85aa 0xb14166878503be 0x1bd402888a4981b 0x5a40b087150d66)) (q (w 0x1aca607c14302ae 0x55c0b487151812 0xefc5624c098286 0x2f2c1028b2c958b) (w 0x30460ef8501173e 0x7245fa4c138e9e 0x15410b83a917eb 0x305e50d8682982b)))))))) (q (q (q (q (q (q (q (w 0x50c0ab8b530e29 0x2d4e17682f3058a 0x30664eb891b0f81 0x2d4e4408b530f09) (w 0x25fa60dcc0f0e9d 0x6f260ec6f501ee 0x1f54304847707da 0x14a456286530782)) (q (w 0x1f8c0c084c30caa 0x1f643d882cd0ab2 0x1e743eb84c1093e 0x23443ef87e10fca) (w 0x6f62fd891f0bee 0x6f41f6cc130f09 0x28620dec7df093e 0xfb43f286099836))) (q (q (w 0x1f7c3eb879d037a 0x2a7c52741bd893e 0x11dc283851f0faa 0x9442bd83ed8af2) (w 0x181c2ec8a1b17fa 0x131c56286550cae 0x234448f81810986 0x17ec42c88f90ab2)) (q (w 0x1cd43ec85f50bee 0x1e14606821f0fae 0x1f840de874f1822 0x1f9424f87df0f3a) (w 0x2b141f688a28ca7 0x216448f86230d26 0x93c12b8bfd0bd6 0x195c30385d91436)))) (q (q (q (w 0x130c26381810caa 0x1e1432982ef0ab2 0x1d3c6068c11181e 0x1f643ef81bd043e) (w 0x1e743eb849f0e6a 0x25520c0c7e10fca 0x17d41668a190926 0x6f6338895d0d26)) (q (w 0x3054113822911a5 0x59c60486d487db 0xb1451987848927 0x17fc24982f11432) (w 0x130c3b585250cfa 0x14243ce87d70ac2 0x12843f187e10fca 0x95c34044938302))) (q (q (w 0x15e4177848108fe 0x182a303c50912aa 0x3052329c48108fe 0x148c527c7c1075e) (w 0x17ec495891f0252 0x1542562c5090bea 0x15e423f8257182e 0x19cc45388d10932)) (q (w 0x305233dc5230cf6 0x181c3e086931256 0x19ec1d783c10772 0x1cd43ec87b105de) (w 0x1acc5628c0f0a12 0x181e10e874f044a 0xb343c281dd1659 0x1d3c2618607058a))))) (q (q (q (q (w 0x6042508493043a 0x1f843f2879d0fae 0x79c0e48b9e8303 0x2e7a0f3cbfd055a) (w 0xdc4282449383c2 0x19ee0f189b08943 0x1a7a4d8c4811815 0x3d444e4c098a0e)) (q (w 0x234c0ea8500913b 0x15e40d685071817 0x8c42a5855517f6 0x14dc3f185c70a8a) (w 0x1f643f081e7045e 0x174c3ef849f0e6a 0x60425186570bb2 0x17dc46885f510b2))) (q (q (w 0x6445cf41e78e9e 0x8bc15682470392 0x79c3c245378a8a 0x1f5c3c282cd0c12) (w 0x1c5460e86b28c13 0x50c0ab816902c2 0x1f7c24f8c12973f 0xb340f346098c12)) (q (w 0x2fee2958b6c83cf 0xa343b585c70346 0x93460782ef0516 0x1f5c3f08a1b0e9e) (w 0x30563ee87350fb2 0x1bd260bc1a316d5 0x305244ec715113a 0x304c3c282cd03ce)))) (q (q (q (w 0x128c32b85d30c12 0x79e0c0849f0fbe 0x14941e081b51549 0x1cd43ec8b5312ba) (w 0x293c24c44a38a12 0xf043014609879e 0x2574240847f0a5a 0x234448f89550af2)) (q (w 0x303c17885f70bf6 0x14240c087d90f62 0xcdc3014a4f83ce 0x126c240847f0a5a) (w 0x229c29089550af2 0x17dc2fe8ac511a2 0x14240c087d90f62 0x95c5a54603843a))) (q (q (w 0xcdc24d4ac58a5a 0x30525a5c3c10a46 0x11fc5a586530602 0x247c45386090902) (w 0x1a4c34c869b1256 0x180c1778ac50af2 0x87c11282230d66 0x1f5c6078a4f043a)) (q (w 0x60439a87d90f62 0xb340f387e10a12 0x3002609c74f0f0a 0x18fc1f6876b150e) (w 0xf1426d87c10d66 0x257429283af0772 0x17d42fd892b123e 0x14240c087dd093e)))))) (q (q (q (q (q (w 0x271c3b543ed8fae 0x14b456287e3051e 0x127c39a87d90a96 0x2fd41604ac58302) (w 0x11dc3ea80ff08d6 0x2344562857708e2 0x128c33886731256 0xb5c37a83ed16a6)) (q (w 0x293c16282d505b2 0x1f8428481810fae 0x30621f6cc1303ce 0x2d2c4d8865d09c6) (w 0x24ac48f88a70c12 0x15e434986990d36 0x1ec430182ef158a 0x8740f385090fb2))) (q (q (w 0x1f5c5cf8223043e 0x304c1f682250d66 0xa0a0f3c7e10302 0x68c301cbb10ade) (w 0x15743b586950c7e 0x286c0e8865707b6 0x79c16282d5165a 0x1f6c3ec83ed043a)) (q (w 0x6043ee849f0e6a 0x6063a78c130fc2 0x8bc15681c91779 0x227436a41e78a8a) (w 0x50c0ab816102ce 0x6060c087e487db 0x135426d8c090a49 0x6060c0879c8c13)))) (q (q (q (w 0x234a304c1a30c11 0x15ac2aa8283033a 0x754156822f0a8a 0x152c0f346738392) (w 0x141c59085790f82 0x14142808041069e 0x24743398bcb042e 0x234448f86090fba)) (q (w 0x17dc2fd885911f2 0x30343c282f10bea 0x1f5c60787e51822 0x16c43684f483cf) (w 0x14943388b391256 0x182631f81a309b6 0x120423f83b912a1 0x25744e6867388ee))) (q (q (w 0x234448f89a912aa 0x6f42fb85fb1256 0x1b5628482cd1432 0x234c436c1dd1791) (w 0x9145fb8283033a 0x1b543c2891d150e 0x1f7c28486090fba 0x1f5c3f28c0f03ce)) (q (w 0x1e740c087d90f62 0x141c0cf8c0a83cf 0x159c2aa857909aa 0x30043ee85370a96) (w 0x17dc42c88d10ac2 0x30343c282f10bea 0x303c3f2876b1822 0x2d2c33945378fae))))) (q (q (q (q (w 0x247c453895512ba 0x17f44d4860991a2 0x286449585f70bf6 0x1f643d882cd037a) (w 0x1f9428487d70302 0x17ec30485fc8ce7 0x182628482f10bee 0xb6416080fb0de9)) (q (w 0x724304c609058a 0x1f643d889a909ea 0x1e142848c0f0302 0xa3416b8aa48dab) (w 0xbc45a58525051e 0x17fc453867116a6 0x1b5433586691256 0x303c39a87d90982))) (q (q (w 0x15843ee46d58a12 0x14dc3ef86730daa 0x1dac3eb87e5181e 0x18a20f3c79d03ce) (w 0x15ec1f8852f0106 0x1f5423b89bb08aa 0xf041dc87c106d6 0x17d4458834f0fb2)) (q (w 0x2952041c5f711a2 0x79c3a7453781fe 0x1b5602d866c83cf 0xea244ec1e110bd) (w 0x1acc02a890b09fa 0x1bd227ec3af078a 0x11dc24187d50a6e 0x154359453788e2)))) (q (q (q (w 0x25461d783c50756 0xa2404680990189 0x8cc11c81b5036e 0x2ff4271843b045e) (w 0x175c32e85a90c66 0x11fc4d886530602 0x144428983370906 0x1a44293849b0932)) (q (w 0x247c2fc85ad059a 0x28642fe88a70bf6 0xee427e87c0811b 0x8042738602818b) (w 0xd3c18788f11212 0x1f040208b210742 0x77c36a866d0426 0x303c062808d0f0a))) (q (q (w 0x247425681a30fae 0x1f6c3ec87b10fc6 0x1d3c3ef88f910b2 0x15d40ea8bd6811b) (w 0x1f041b588730a06 0x10bc238847f15b6 0x137426285070a22 0x126c24c87d509b6)) (q (w 0x1ec44e486910a4e 0x17ec48f87dd0fb2 0x303c50c85fd114e 0x3163ef84a90fae) (w 0x20c3e0884b0d65 0xebc1df83b9078a 0xb3450c80c50107 0x3163ef87d7181e))))))) (q (q (q (q (q (w 0x11fc29b8adb0f81 0x1374262851108ee 0x1ec429485270932 0x229c04187df0fb2) (w 0xbc42fd85fd123e 0x1e140ef8875058a 0x1f743eb8c0f018a 0x1f7c47c808d0952)) (q (w 0x12a43ee40838e9e 0x1daa046c5611802 0x1f943ef808d0106 0x1f5a041c1e70f3a) (w 0x1e143a78673181e 0x1f5c5cf8608818b 0x26a428484f50392 0x1f940c087d90f62))) (q (q (w 0x1e744958083018a 0xb6455f86f48107 0x28641788785058a 0x2343eb87e507da) (w 0x17d40f3879d0fbe 0xb5c25140c58106 0x1e145cf82f105aa 0x17d43eb87e5037a)) (q (w 0x13b425584c10ce2 0x1e740f38083018a 0x316028813c8107 0x85a0dec37f0a29) (w 0x8ce4a281e783c2 0x2acc26c80550649 0x147c24c43ed8432 0x87411944a38afa)))) (q (q (q (w 0x1daa119c74f0fbe 0x874119808d182e 0x236041874f0fbe 0xdc402680351479) (w 0x120c3ea86f501fa 0x229c251423388ee 0x128e2fb85fd11a2 0x15f427ec5071109)) (q (w 0x254418784c88a2b 0xf3c24c87c10a42 0x1a4c34d8659114e 0x2dac0cc82330a2a) (w 0x604166808d0fba 0x1f7c11286b3043a 0x1d3c3eb8c0f0fca 0x2d62046c79d0106))) (q (q (w 0x874046878503be 0x20c11286b30e9e 0x11aa046c7df0f3a 0x1f541a781c91656) (w 0x11c423b89a909ea 0xbbc2fa84a31256 0x1f946078509059a 0x1d3c10e81810fae)) (q (w 0x606046879d0106 0xbfc19b855114bd 0x2a9429082338d06 0x157414686071436) (w 0x1f5c3f2876b0a12 0x1f6426083ed0346 0x88c10f821d0e6a 0x23411286b30e9e))))) (q (q (q (q (w 0x1e7404182e905ca 0xfb602688c885ff 0x2dac0ce885311a6 0x1f742b0891d0ed6) (w 0x1d3c10e818105fe 0x1e7404182250d66 0x286c1198aa485ff 0x148460b876b051a)) (q (w 0xb9417485090c0e 0x13040c087d70fca 0xbfc25784ab0a56 0x87c10e87350fb2) (w 0x1e74041874f0446 0x1e12046c08d09da 0x1d3c359808d16b6 0x1e74041821d044a))) (q (q (w 0x23623b84988107 0xc6a0c0c05b042d 0x2e52119c58d0c22 0x296c2fb42e586e2) (w 0x68c145875885d3 0x128e07a897e85ff 0x2d92041c0830fc1 0x3844794515833e)) (q (w 0x14861128b128a3f 0x14de2a4867907c9 0x16a646888ff1469 0x2322d6c643079d) (w 0x72410a408d878a 0x17e60238580842b 0x1dc00483331275 0x12642bd837d07f6)))) (q (q (q (w 0x434097812d092e 0x164c4538693021e 0xabc2f688590b6a 0x1de16980e50906) (w 0xdf607884771575 0x226a2dac3bf178d 0x9c4157460388f2 0x2c041d4460785de)) (q (w 0x3b42c046099066 0x149419a84e28c23 0xcd60f681f30a4e 0x16a2339cbe90e29) (w 0x2ce233cc47701e2 0xac55a46838952 0x19e2359c505128a 0x289a33cc0f11182))) (q (q (w 0x18cc21d46d586ae 0x804281443b8602 0x20451d463383ee 0xe7239ac2b1055a) (w 0x182c1ae8313076a 0x136c31f461d8c3a 0x210443b82ae8e9f 0xbc42fa883510b2)) (w 0x71413d475981e2 0x97c1328282838b 0x1f061278a5884f7 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134342),(3,3925385817382702699704222881551757502893400078),(6,127242025229758921382625287),(7,174),(9,12765628834750780792858),(36,23576488605835282576695302),(59,20771215915279992755492794126762762269),(61,12215115830),(65,1753174),(67,127242468005662085500534803),(69,819708463931842614),(70,106390084321065885076029457),(75,534854176828936409132123234440),(96,927841585306673206),(98,788217906391629969),(116,1026924631440031901),(148,111225787599529900205940815),(189,1324087979945549830),(192,113811266068650),(196,14905419600110310195234),(205,12470512451469814947858),(210,1040455772025569454),(211,133055538471123),(222,2515288693821595332952751874785324),(223,128104850071694),(226,1040455771153162409),(230,163831125213227),(231,163834346438699),(237,1094503917570736158),(243,129204428857486),(247,212523165492200682788326650029407069528578917757329434),(259,8744693534779314937998),(266,792729752825872427),(281,252565762575990229080561827846),(283,11585073225236054728730),(285,11289920813158069854226),(286,11289920815357093109778),(292,8929070911221921120426),(298,819708462857895969),(301,63140865383266934065693321275441217602),(317,103916131229862),(340,111611168940174),(341,109411771653769707727052827),(370,129208053096635),(372,1445724207648178236),(383,1040432130981044275),(384,14499591248083033849922),(387,127008962691278),(392,133604757168309),(394,309514329630174497402702397472),(395,2028456387322359838346025126608914),(397,12027736550504451858438),(399,8523422699330979070151),(408,1860037229746470986),(410,111234457569241792030023720),(413,9003105606939157643476),(415,8412710711340798935190),(418,1094495120404390089),(421,1094503917571219657),(428,896368328807712184897381187660),(429,1486246156383649867),(430,1486246157188956235),(446,309514329630138465305336471574),(450,129207784546474),(466,1049465170907709608),(486,14027440272),(487,12987016787981905813536),(490,37783211921949166198521888),(493,194621209362531),(502,96768768712849),(507,61057653792546199937327158),(515,1094503917571219669),(517,14832607381),(518,73752592532275843088703636),(523,1094503916765667511),(541,247614909629780805311978291224),(548,1094503917571203273),(553,8966176069101918019757),(555,240188176272891670371462545434),(559,8154447287659701821638),(578,2028478672963555933725056765018140),(582,14832844956),(583,12987016787981636993041),(585,129207784300716),(590,2535581007247682056356713288040480),(592,129207784661162),(593,87971601817745),(594,129204361674911),(595,282280554095039643588122443794),(597,15705358563),(598,16242229475),(599,16242262243),(600,133056746512539),(624,1026942225639629000),(625,1621353597059530792),(629,128108541313192),(637,289712427268365146958739079202),(638,129204428857453),(650,127008761045161),(652,15906717900),(653,15906717868),(654,15906472108),(655,932341340804661275),(656,13577312602188029632529),(667,1094498968896454834),(671,134704335896755),(680,1675403390463148084),(683,134706416484532),(690,1751962934055714870),(703,129206576603278),(704,1751936541212688390),(705,1860046026913366058),(706,3724379633863331451581623626217549261437100038),(707,18112759891526742782501747786997104674),(708,14315123789751604543522),(709,1823994135250616326),(710,1842008533760098310),(711,15089887040847405711394),(712,3023169),(713,3514655),(714,3547451),(715,37782916774058281973399612),(716,14499591230488700059682),(718,3318025),(719,128106460790951),(720,3481873),(721,3547409),(722,8377170021389043374715695199281226),(723,113812742340767),(724,1032515441575152628765896966170),(726,15200626076827052007456),(727,3547417),(729,3416349),(730,153824247165813226898073070772647151149090),(731,123615100291544634567647238),(732,128108541313191),(736,932341891634380959),(737,3547423),(738,14794739135668052885538),(739,1765473732937826358),(740,1837531326975754294),(741,3187015),(742,30225285546889652440727586),(743,871610736541905742518072639502),(745,3219811),(746,7160225445169943149278860122120266),(748,3350827),(749,2332724719933924086383570313297926),(751,1382641371768307718),(752,4317051569788667977746),(753,3383607),(754,3547447),(755,2842945),(756,3416379),(759,3121467),(760,3350845),(761,118211460325577),(764,117570950840342602533978127),(767,3547457),(768,3219787),(769,12765583798204147130397),(770,14647165200672710262850),(771,792376528217830102324822147098),(772,995409330659524750),(773,15052993570294320398402),(774,2842959),(776,117570471193471488694116358),(777,11585118278274758623261),(778,129206576603281),(779,102266997989527),(781,37783211994004011390222362),(782,555396320233986056471815510634630555992130),(783,3023183),(785,3481935),(786,3514703),(788,282280555275775397087943393298),(791,716158662750642318),(792,3449175),(793,129206173704365),(794,133606502392039),(795,2842911),(797,3514715),(799,1044962122311065775),(800,11806208973589243494429),(803,8412701700842472407194),(805,120410617757883),(806,34156139261156903793066016),(808,824256049930616982),(809,123315045737123898500644930),(812,3383655),(815,103916332564659),(816,1860046026913169450),(817,3416427),(819,133605831139541),(822,1058448728514674830),(823,133605831188693),(825,7896026205551489368087),(827,3481963),(828,8458542304514273450104985848602655),(829,134705946517685),(832,35365286459720864111280180),(833,8966176092743230144678),(834,24181431311140196295327758),(835,87971601694747),(836,8117553768722064375948),(837,123617277192009961460531234),(838,8929215044004330725581),(839,4612172457219889520669),(840,309519165813032273038830600224),(842,127008761110697),(843,104576695564619044209549341),(847,15839617250),(851,1026942225236975816),(857,8670996659618042208458),(874,104576031414278396255363103),(884,1589832797848731696),(900,1058466322915647630),(916,34156139369260888915304480),(922,52174511276858908223245567086349860904),(931,8412706209940329005213),(934,120410416423054),(935,1040455771018879081),(937,120410483581070),(938,1562782060006162458),(939,8966104026902922125513),(940,3732416480631746550397719739105311),(941,34156139337730741036646417),(944,932333094467453073),(992,282280555164973319511150526504),(1045,1094495120471548102),(1046,95667176218673),(1047,12322934001327489499206),(1048,125359158403281),(1049,113813011112078),(1050,3383583),(1051,2629919),(1052,1445673074652561430),(1053,1040450275608510671),(1054,1292568831210160160),(1055,19647258394216945615585302),(1056,10551947470165694996502),(1057,986402131606118542),(1058,932357836364963985),(1059,19647110820264355939139598),(1060,837722313356206107),(1062,1026940026482163865),(1063,12986944725439260139551),(1064,8486484160886587252763),(1065,133605830877365),(1066,1630397080600928354),(1067,10588867995857018429471),(1068,3383611),(1069,1035907085978312785),(1070,711647912471961630),(1071,113811198918822),(1072,2028448957264014187371642338213922),(1073,1058466873409683663),(1074,100615380738099),(1075,1094495670428688586),(1076,1026940026280878283),(1077,8412692695292820635790),(1078,102816284008621),(1079,1026937277300465809),(1080,1035945575932575886),(1082,1094478076094898346),(1084,10551947470165694996494),(1085,86441775180659589822799886),(1086,10604380193),(1087,968374535870169230),(1088,11806479192865622130736),(1089,118211393167510),(1091,102266998014131),(1092,37781330205425513064038426),(1093,1445688469694595114),(1094,309514328670813196232205615135),(1095,7490080713748104462364),(1096,8523422700980246069390),(1097,19647258394216945615552526),(1098,3121505),(1099,968361891486441614),(1100,968361891486449817),(1101,12765561280206010277917),(1102,129206509232294),(1103,52896408282400626865520718),(1104,932341340871843994),(1105,114859759342597481028821024),(1106,87971601817742),(1107,3514721),(1108,2892097),(1109,1445708812874547232),(1110,1292586425543950368),(1111,3121473),(1112,3383643),(1113,2892123),(1114,2842939),(1115,2580767),(1116,3121499),(1117,29319845686888028321480733),(1118,37782510927659966457446429),(1119,1040449725382910154),(1120,1414228693312036890),(1121,3023135),(1122,14362787904),(1123,117659959279646),(1125,12214829143),(1126,1040432131183337622),(1127,2892119),(1128,3416445),(1130,14315123807345938333762),(1131,98967590600828),(1132,96218677297307),(1133,6899915550115629490349),(1134,309519165923712737481087778833),(1135,96218006151322),(1136,133606032556210),(1137,16309330098),(1138,103366643826843),(1139,12617998514),(1140,102816283885727),(1141,1589806406616612896),(1142,96217939001494),(1143,87420771614784),(1144,1062978718233223343),(1145,932341340804694166),(1146,12214599767),(1147,1094504467595583658),(1148,3383631),(1149,29319845686895725909377038),(1150,1589814654229069838),(1151,3416411),(1152,2744607),(1153,2292167328366708793777896890294289),(1154,13960339654),(1155,120960977617103),(1156,1044962120432017583),(1157,1040432130981970062),(1158,1040443126635159694),(1159,7896143326083057901743),(1160,85766269542459),(1161,8929061886975671803965),(1162,4612122915974116933661),(1163,981870487116439579),(1164,102816149790862),(1165,113812004274351),(1166,16242098279),(1167,3481969),(1168,819708464737247286),(1169,14631010397),(1170,11806479192865622130720),(1171,15906513068),(1172,14295900304),(1173,3383659),(1174,968361341596418201),(1175,2974017),(1176,2974049),(1177,3121515),(1178,102816753819802),(1179,1445688469694595098),(1180,19647258443769736931311642),(1182,247607957051759260403119570950),(1183,37783101309053563100954672),(1184,121510196510876),(1185,15772434587),(1186,15772434575),(1187,1058448728581857422),(1188,103915594293390),(1189,96218677321870),(1190,96218408771726),(1191,932341891634380945),(1193,11678122033),(1194,14020088508102268911676),(1195,1035946125889749142),(1196,972895730905194646),(1197,1094495120404332698),(1198,13577366650333239574576),(1199,1040449725315760270),(1200,13960339611),(1201,2535581004224740196409047903346705),(1202,702630265642000443),(1203,96768768606367),(1204,1103498469489172659),(1205,8412710711340798976150),(1206,936862535503962271),(1207,96768768565390),(1208,120410617782426),(1209,99517681959056),(1210,819748601811025974),(1211,129204361674894),(1212,64987400589598832329089183),(1213,126456253759655),(1214,2028404386284037923462673126932486),(1215,87971601793169),(1216,1094477526070509718),(1217,1094477526070542490),(1218,119311374598343),(1219,29319845722916825407553568),(1220,113812742299790),(1221,3023201),(1222,1094495120471548054),(1223,15680295474736128606282),(1224,1094498968963555482),(1225,103366643802266),(1226,10551929440923711389721),(1227,1094498968359362743),(1228,124807925784691),(1229,27808651491856696322809878),(1230,1914091971287842864),(1231,127007620407462),(1232,1292566082363932698),(1233,14765744338),(1234,11806479192865420607517),(1235,34155733486843123370377230),(1236,13356005721448725102666),(1237,12986944727638752886807),(1238,532377691032703401500782886926),(1239,127008023118031),(1240,122408351372412926619615298),(1241,29319698112917294823981078),(1242,29319698112917294823981070),(1243,10551803340134145040406),(1244,1040449725517127830),(1245,12765709902292852490266),(1246,1562802403186245664),(1247,29319845736440270149648410),(1248,936862535235395729),(1249,716156463458951310),(1250,1058448728716075162),(1251,1099011914909311159),(1252,309514329630138468605683433504),(1253,932332544577454225),(1254,13577312604388663763017),(1255,1094503917571096746),(1256,716157013416132753),(1257,1589814654229102662),(1258,29319698112943136233275424),(1259,13577312604388730871887),(1260,8412701696994047139994),(1261,129206509420686),(1262,7453250304037310570638),(1263,1094503914618151066),(1264,1873550777474809888),(1265,128108541386920),(1266,9039999095634050605222),(1267,1585355586030764112),(1268,14020088505352482938909),(1269,309517654212968340240143351840),(1270,113810125045910),(1271,122407096840658888262115334),(1272,113813011087519),(1273,1089990971021189321),(1274,4612203982417885093917),(1275,114363102478481),(1276,129205167079578),(1277,1589788262728417302),(1278,10551893412126692425745),(1279,11806208973589042167833),(1280,8560329705974331457736),(1281,13356465095208189386826),(1282,1040449725382910150),(1283,113808983597131),(1284,133605831123154),(1285,8486475169637500305608),(1286,1058459725644292241),(1287,1044962122311327951),(1288,133604757135541),(1289,932333094467485841),(1290,1562802403186180128),(1291,240188176272891670370858786847),(1292,11806479192865622065184),(1293,123616834470152191827386402),(1294,73450582312183786861117594),(1295,114363102478507),(1296,102816485294234),(1297,819754099772031030),(1298,127006881423459),(1299,12765561280205473407007),(1300,32040223946947669793529928),(1301,240188175867049786649616834577),(1302,29319698112943135964528654),(1303,1504311682318065678),(1304,11806208971389683367961),(1305,133603280773303),(1307,134156726722611),(1308,34155069322960886986653713),(1309,282280554205729115229634494482),(1311,1058449279075868826),(1312,113813011087535),(1313,4612208486017445355549),(1314,309519165923766794971811274812),(1315,27808651527870649867649046),(1316,34156139369251542462447686),(1317,119861331804371),(1318,129207784677578),(1320,118761685827607),(1321,259998239548057189669654773800),(1323,1035927981598785678),(1326,13577366650333239771216),(1328,1044962122311000233),(1329,12214255646),(1330,34155991687204313848217632),(1331,12765709898993713274909),(1332,544757697290793403921059741836),(1333,936862535235526815),(1334,12766097217358431739983),(1335,827042477460455760500823244872),(1336,1932097572630626384),(1337,972895731106177177),(1338,1589821252104241226),(1339,2744641),(1340,454634191891773956306766173656031850725442),(1341,11806353092076122865689),(1342,118761684885575),(1343,29319845736440270149992480),(1344,8929206035155875692742),(1345,1558361475721682970),(1346,927820696397815889),(1347,133605830910133),(1348,127008761372873),(1349,1040428282691272873),(1350,10551947455322220896270),(1351,1094504467595583690),(1352,1040450275608436886),(1353,972895730301067417),(1354,1504253408134668358),(1355,129207382007967),(1356,129207382007965),(1357,5829873742162616893457),(1358,120960977551517),(1359,827043686533867342118183862342),(1360,133605428519127),(1361,1630361895557636173),(1362,259998239548003133278107533346),(1363,8966144560948835467414),(1364,1715924790516842528),(1365,37783211944482009621430304),(1366,103915862720668),(1367,1094495120404332701),(1368,103915862761628),(1369,127008761258150),(1370,8412701699742960402574),(1371,1094498968359354550),(1372,1089973926376063130),(1373,29319845686869884500394006),(1374,103366643761309),(1376,777500098112323837167787278395),(1377,100617260572822),(1379,1094498968963571890),(1380,120960977158219),(1381,1094477526137757862),(1382,1094498968963571893),(1383,8966135553749580988598),(1384,1026942225773822109),(1385,827009236169938983353821290570),(1386,134706416484541),(1387,32040223802813787805122594),(1388,1089973926376104090),(1389,454634856505781752285016908601761049657410),(1390,1089973376687325334),(1391,65288783422205408773849233),(1392,37782916796570231252451357),(1393,96218677100593),(1394,129758144315579),(1395,125358889951436),(1396,127008023060630),(1397,1040432681274695830),(1398,8080619775119255486618),(1399,125358889861273),(1400,968388282986971311),(1401,13355969693751284949066),(1402,8043465016613079097377),(1403,15906611372),(1404,1040455773166624934),(1405,120407261962382),(1406,8523422700980582056135),(1407,8523413693780991590574),(1409,125908511481958),(1410,114363102503054),(1411,9003047054645235482792),(1412,1067464173972308110),(1413,1058470169796755610),(1414,8929210537655118815386),(1415,120410080493661),(1416,8670956114023967588506),(1417,13577312602188029493265),(1418,702630267789516861),(1419,2435231450700189941766),(1420,7139947978865406967813683114868815),(1421,7600896314770914394139),(1422,12987070831177165439005),(1423,119861130215514),(1424,12322934001327489499150),(1425,134154445988024),(1426,37782916841612276182507549),(1427,1089970077414260850),(1428,837768498281513018),(1429,96768768688283),(1430,846779546095444138),(1431,846779546095444141),(1432,1053910488633172043),(1433,810742502202261534),(1434,98967590600768),(1435,10671480896),(1436,1040455773099507878),(1437,1094503917638443174),(1438,102816753819818),(1439,101716571013289),(1440,121510666354899),(1441,842269349196808334),(1442,113256207884305),(1443,119857237205085),(1444,788221204926480526),(1445,111234162421339913628229664),(1446,12322906976431257542726),(1447,12322906976431257542670),(1448,833262699832221838),(1450,1094495120403939471),(1451,8633787863964255625246),(1453,102816149790865),(1454,8597218685024632193230),(1455,12416573609),(1456,990912328639144093),(1457,8043492053604476100638),(1459,1089954680358510679),(1460,968374536943952026),(1461,11812593830),(1462,8929061902373466046630),(1463,1058472916629209118),(1464,1058432781501906974),(1465,968376736504078478),(1466,102816149790879),(1467,115459191160925),(1468,109412682432649),(1469,129758144315435),(1470,65288783476248604570755208),(1471,119861331779735),(1472,1035946125620854867),(1473,8486475169637231820950),(1474,15385147569556775731260),(1475,309519165923789313519502458912),(1476,73448995856160252103032896),(1477,13356005721448725102634),(1478,1035945575932321934),(1479,702614872478982169),(1480,11812593819),(1481,96218006151325),(1483,824246703410593945),(1484,927820695659610193),(1485,1053967119656853683),(1486,1094475876803190950),(1488,1058472370632253582),(1489,1026941125456511118),(1490,8634098664021563957402),(1491,12765628834200420999194),(1492,56826413423923039533088822),(1493,1058442681200779430),(1494,968375087236792473),(1495,124806650757288),(1496,8412557571359201657000),(1497,134706416476340),(1498,1099011914909573335),(1499,309519165923789306371401580573),(1500,123615100178952994213257234),(1501,990912328102273181),(1503,129207314825403),(1504,1058467422024335530),(1505,68915671624569631903293594),(1506,842273747780321437),(1509,129207784317098),(1510,1040432681274720431),(1511,126456052301854),(1512,1040418382992457758),(1513,8523364137141049614495),(1514,8375664084311025746090),(1515,124806986391724),(1516,133605361377451),(1517,10551929462364255281166),(1518,927840490828922958),(1519,981870484633411611),(1520,981897975645864011),(1521,264946977058585753522872246294),(1522,96768768655403),(1523,133056342933559),(1524,963870386016215063),(1525,711654509138894875),(1526,6862891406993494630427),(1527,7896044219949998620695),(1528,98967590600800),(1529,1035926881885814886),(1531,1094498966815842487),(1532,11806208974138932191257),(1533,6863017558368784269427),(1535,101716973568151),(1536,16242098231),(1537,1099011913835569335),(1538,27808651491857247890653210),(1539,6936696433977169379421),(1544,129207784399023),(1547,127005875372207)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457767,get4 s2457767 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457767 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2b223ebc19d16d9 0x177c11e47d988e2 0xb7416f8a22847b 0x212e0ee8abc8bbf) (w 0xafc16181f905c5 0x21de10c800e90e7 0x66610e80410332 0x2060bf80810479)) (q (w 0x26fc24b841913f5 0x104420a8a46847b 0x16c4a5423d847a 0x232623b857a910b) (w 0x1afa28bc5170a05 0x234e5a286b10772 0x1dd249dc4e709ad 0x85a4a8c5630abe))) (q (q (w 0x288e0e889fb844e 0x103c5f480a30d8d 0x8a40ce82188147 0x28f61b88502946b) (w 0x291e1e7898b13ad 0x1ba61dc86e9079d 0x1ad2527c3571375 0x1c9a52ac6c308ee)) (q (w 0x11c40914a5996c6 0x297e2e18a8c94b7 0x2db211ec0f10479 0x166c0034abd8342) (w 0x166e16a8080800f 0x37a55fc0f10ec5 0xb41ca4ac595de 0x121c048811c9603)))) (q (q (q (w 0x2d4e23b823c968b 0x181a14dc29b15bd 0x16ec41a85e90bea 0xa5c1208bac8c0f) (w 0x2d6601a806c95bf 0x1a8a580cb010241 0x2dc25b1c16102d2 0x11625b2c5610aba)) (q (w 0x1f3a2edc45b0bb6 0xf3a5b6c7cd0a12 0x232c3f24b719152 0x1f742b0876a9197) (w 0x156c40d476b92a2 0x27423eec91d0fba 0x11dc3f7491d81ea 0x80c08e49519046))) (q (q (w 0x11c4236420385c2 0x27460a586ee88db 0x15da5cac4790ddd 0x7dc0cb4b9f9172) (w 0x2f1e2ae870a977b 0x15643ba4bc98e4a 0x2f9c3bd47758aba 0x297c31e4be78eea)) (q (w 0xd5c0738a3894bf 0x11e44568a8c9473 0x52c0aa86a297eb 0x297e52f869697fb) (w 0x2a6e5fe8a9b0d49 0x26da5fec559102d 0x2d943854c098296 0x30360a386f89817))))) (q (q (q (q (w 0x303e36f81670f51 0x304e0ab81510d9d 0x30560ab81670d8d 0x306636585610db5) (w 0x306e0a8814b0d89 0x306c363815b0dc9 0x307640681969837 0x65a60fc7eb032d)) (q (w 0x7ec54746b98d72 0x120c3e94c21939e 0x440634c238de6 0x1f542af87ec8023) (w 0x1f942af881c818f 0x30965258a108fab 0x15f2613cb6d0fa5 0x1e9a614c7d316da))) (q (q (w 0x30861a783571842 0x10b2615c3830061 0x3c43fa4c2d89a2 0x3f42334c2f8f2e) (w 0x1f441dd86c09863 0x30d603483949867 0x206255ec18d1579 0x30e64128c378ab2)) (q (w 0x30ee3e585590fa1 0x10aa61ec9270a05 0xc8c4354c3f8646 0x310e21189849883) (w 0x1bda622c3c512b9 0x1352623c9b71082 0x65a26ac1a10386 0x157c3ef4c498dfa)))) (q (q (q (w 0x10d43f04c4b902e 0xf143814c4d8dbe 0x25543f84c4f8d46 0x20642af87e098a3) (w 0x1bfc2af86f48fc3 0x1b3421a878498a7 0x1b1421a86f48f0b 0x315e0258afa98ab)) (q (w 0x146c28c838b040d 0xaa602582a8840f 0x12c28cc0b3027d 0x316e02c889098b3) (w 0x1ac03883490035 0xd26012813e8037 0x317e0598c5d8276 0x28a1f6c22707d9))) (q (q (w 0x5b425140a384de 0x287611f8a1c8947 0x1732259c4b31549 0x12d40de45cd82fa) (w 0x51e0a38a38837b 0xcd203bc14b00ed 0x5fc4be4335830e 0x12d6254854282ff)) (q (w 0x2fd245ec1611179 0x7ec0cb497d8296 0x28e628487fc83f7 0x1c5c35a814d0dad) (w 0x1adc6068718829b 0x16c5d04a9b9536 0x5160a286f8954b 0x29425fac0450fa1)))))) (q (q (q (q (q (w 0x13744304a51861e 0xf1452a44df89be 0x30360e482b090c3 0x22c41578a371135) (w 0x6343eb4a3790b2 0x318607282ae8faf 0x3d409d4c6385a6 0xaee07d82ba8277)) (q (w 0x11e41e788b30025 0x5542474c6581d6 0xa0c10482bc891f 0x31a60e8819698cf) (w 0x30f61b78c3d0afd 0x256a635c04f0755 0x6745b54c6d86e2 0x85c5958b5498df))) (q (q (w 0x1340f34b5597b2 0x304c60a870e83cf 0x1bc01a817298e3 0x594356406f80e6) (w 0x1dfc0b386cc80e7 0xea4100892682cb 0xdbc02d82170a06 0x15c09f492783c2)) (q (w 0x270e02889c298e7 0x31d623b8aa91191 0x1b9263bc2810435 0x1b3a63cc10101f6) (w 0x2744387407380e6 0x3d405686c493a3 0x11641f88a2898f7 0x7842504a2988b6)))) (q (q (q (w 0x31f610e8b2a8943 0x1b925cacb950f3d 0x27464e8816102ae 0x31fe3cd81570e25) (w 0x32063d281570e3d 0x48a641c01700d9 0xb1c26f4c8584c2 0x247c17885290592)) (q (w 0x137e41a85f50b7e 0x2e5a306c60d1699 0xff45c14c8782d6 0x287a644c3e9060a) (w 0x85c0074a1f805e 0x32360ee800e9917 0x2f2c10b4c8f8586 0x15643d54945928a))) (q (q (w 0x32244ab4bcb8f4a 0x25160f089449913 0x3246016802510e1 0x324e0b481670d41) (w 0x122a64ac0fb13a1 0x57c3564c978cde 0x1e8a5b1cb630dde 0x19e238ec71d02ae)) (q (w 0xaba64cc5e9059a 0x17f42f682ef10ca 0x86c0e08c6890cb 0x40c4f64c9b8432) (w 0x327e0ee82c2993b 0x2c32650c0950245 0x107c2324b0d820e 0x329646e87869947))))) (q (q (q (q (w 0x1c4c3798c630f05 0x32a60158466994f 0x19825f2c21d17c9 0xdb458646618392) (w 0x28e0518672961b 0x24fa339c0af1385 0x2e142fb4cab844a 0x2bf657e882a970b)) (q (w 0x295a656c50909ed 0xcf42134caf83ba 0x208446e87949963 0x8943554cb38d82) (w 0x32de1488a64996b 0xbb265cc2d91955 0x38415742ed8b22 0x32ee485800e8b23))) (q (q (w 0x4a65ec21d1915 0x4c3fa460d8c1a 0xdca65fc8230fa6 0x31443f74cc18706) (w 0x23fc65f845918a3 0x237c0074cc391a2 0x18ac0d785c4998b 0x286445181e9096e)) (q (w 0xbbc2bd83f10336 0x1eb42848b248c57 0x1bbc3cf87a70f36 0x2143154b258f52) (w 0x33260788458998f 0x3322665c0450d85 0x1e92666c8410c6e 0x2e0a667c7650ac2)))) (q (q (q (w 0x5a424c4cd18166 0x1f12669c8030f5a 0x55c3d34c7f98fe 0x55c3cf4cd58ffa) (w 0x1836078860c99af 0xa4435886730da5 0x17fc45382ef011a 0x30a434e869b001e)) (q (w 0x1f0c3cd8769059a 0x32aa66cc7c50f9e 0x1ff435b82cd1732 0x1af2655c7a10ffe) (w 0x1f42534cdb82d2 0x87c1278275094f 0xbbc42082af035e 0x17fc2e185951432))) (q (q (w 0x3c41668c290d3a 0x1f1c3e787c30f36 0x22e44aa4cdd8e26 0x2f8438c82cd144e) (w 0x1e843ff87e70ffa 0x338631d886499bf 0x335c38b4ce38132 0x335666a872099af)) (q (w 0x3012672c0f51989 0x3a602c0eb05a6 0x2bc62e4ce780ae 0x333a674c14318bb) (w 0x1e7a675cc1902ce 0x50c6724af595ea 0x1a6c453849719cb 0x1f4c3cd82cd1852))))))) (q (q (q (q (q (q (w 0x1ea41dc849c99db 0x143c27d449d862a 0x6bc39f880b07e2 0x24944aa88c90afa) (w 0xaaa1f8c2cd1146 0xfc43d489550a12 0x4c1ab8455093a 0x24ac458864f0bfe)) (q (w 0x125c32288d10c86 0x1e7c1668c5087e3 0x29c6538869a893b 0x33be3f8849d0772) (w 0x3372518c2251461 0x18aa66ec7d318fe 0x332416682b100fe 0x1cf43d380f11082))) (q (q (w 0x22c446883f10e42 0x19142ff85c30b2a 0x18ae24b864f0c86 0x1c8c1dc8a7112a9) (w 0x1252538c2cd02ae 0xee45138cf19166 0xd5c53887a90e1e 0x18ae677862b19aa)) (q (w 0x1b563f886d50e45 0x22c41ab82ab0025 0x27c41c4a719256 0x23042d44cf397f2) (w 0xc0c182848a99eb 0x5ac057813a99ef 0x128c66d87fc8277 0x1b640b186b699b7)))) (q (q (q (w 0x3d45cb4c939926 0x158440e4cf982d6 0x2a1466986c299f7 0x165439a4a859006) (w 0x1f9a669c5ff124a 0xe3c64b4cfd99ae 0x151a31ac6350952 0xffc20485951182)) (q (w 0xe3c2be848b0d3a 0x33d2460c4710a0e 0x325e2fa85f710b2 0x33d607887551991) (w 0x73a67fc5610ed9 0x73e15982af03d6 0xace3cd82cd1851 0x109c47c830f1699))) (q (q (w 0x29144aa83d30d26 0x19141e74d018772 0x34160d1800e9a07 0x12ca683c0270279) (w 0x10e43694d09866e 0xfbc1aa8a730c52 0x116422d808507a6 0x1f1c295840f055e)) (q (w 0x50c44f86d286ab 0x342e4928a7b113f 0x1ec66c8291113d 0x1f142078d0b16d2) (w 0xacc34e85ff0f36 0x22c41aa80e1001e 0x33b434e86930b2a 0xd563e287cd0566))))) (q (q (q (q (w 0x115c1fa83b50d01 0x2e4a22bc35707e2 0x151c1e984570286 0x14342a587ff0f76) (w 0x15ec4aa822f04a2 0x1a4c00782af0afa 0x4c31e88b10b2a 0x331c15744578a56)) (q (w 0x19142ca8cc30562 0xf3c44a83cf0c9e 0x207c3fe8cdb113f 0x14ac64b84570e7a) (w 0x18a61da862888af 0x22c445384550932 0x13ea663c5f50bfa 0x249450c88a3035e))) (q (q (w 0xd5c1f883f5198e 0x15f42bd850d0a1e 0xfbc1d886288a1b 0x22c445384550932) (w 0xfc428686930d36 0x226460743ef86ae 0x1cfc40583ef0286 0x2ada286c40f0ffe)) (q (w 0x10a44d480b3093e 0x291434983d31256 0x14ac1ab850d12aa 0x15c317450d854e) (w 0x89400786bd0a1f 0x59c67486dc8c53 0x1ff41dc86291392 0x384079850d103e)))) (q (q (q (w 0x1e8222bc40f08ae 0x115c3d487a71a02 0x6cc684435586aa 0x19c44ae84950252) (w 0x142453883b90c86 0x1e6c3d487a70f42 0xb3416782d10e5e 0x115e260835505a3)) (q (w 0xfbc2ca807d055d 0x55c31e85bb1082 0x1c8c36a80f11932 0x1ea4295873f1016) (w 0x227a1f7c40f1a02 0x1c840788157192e 0x14ac39e881f0f4e 0x4a41878a248a1b))) (q (q (w 0x24ac48f8b4d09e6 0xee4349869911f2 0x13ce1ab89550a12 0x33741f7c3ef0a19) (w 0x18d4168845719be 0x11c420784c1091a 0x15843b444578a56 0x15843bb472f8f96)) (q (w 0xb34667473d902e 0x14245cf80129133 0x272411286ba913f 0x1162512c14302da) (w 0x289468380e10eaa 0x1fec40c87a50772 0x1ec28185610392 0xe3c1e9847106aa)))))) (q (q (q (q (q (w 0x282c1ff848b0706 0x123467b8cd10e5e 0x115c668889908ae 0x45c038435599ee) (w 0xebc369817101b6 0x10404c80bf0d62 0x23424c828b043a 0x286443d8841092e)) (q (w 0x325c2dd8645124a 0x31fc16680f11932 0x1f143e7879b0e26 0xfbc66f411788e2) (w 0xa7c5d643ef881e 0x193c1118cd28d63 0x87c1dc83cf1392 0xee43588c711392))) (q (q (w 0x1c8c38d871916ca 0x7242a08cf51816 0xe3c1c1850309fe 0x282c1e983ff0916) (w 0x115c295847107de 0x12341aa811719ee 0x255445c801287df 0x1a9c5bd8cf48e37)) (q (w 0x1c6c2868a0b07a6 0x1c3c3d080f11182 0x103c1f787a30f52 0x45c67b845708e2) (w 0x1a021f7c48d06aa 0xfd4245831306ea 0x18ac337860d113e 0x14ac23884ab0f4e)))) (q (q (q (w 0x1ea41dc87a50f32 0xdd638780f10f42 0x190c3588c13079d 0x332452688b10a82) (w 0xdd450583d30d4e 0x1e943d085610eca 0xb3c3d187a90e1e 0xd5408b83ef059a)) (q (w 0x103c22b848d19ee 0x17a433c411788e2 0x1c8a1bac5bb06ab 0x15843bc43ef96ae) (w 0x158435443f59032 0x2bd4057891c88af 0x229c35a83cf19ae 0x1fbc49f869b044a))) (q (q (w 0x1f9c31a83b9093a 0x1fc43e18471091a 0x143608b879f059a 0x88c10f8b7b0e69) (w 0x234450c8925093a 0x19142b085ff0b2a 0x1fc43f484990c9e 0x2e0a33cc79f059a)) (q (w 0x19e466b8af5015e 0xffc353848b071e 0x1fac29584711416 0xee467b850d0fda) (w 0x45c3f887c30fce 0x55c50a8a26822f 0xbcc148877c8a1b 0x89400785ff16d2))))) (q (q (q (q (w 0x279c37186c30c9e 0x3d40a1816b02da 0x208c1ab850d0e4e 0x1fd440187d30772) (w 0x4e405786e28cf3 0x2a141e7804b02ce 0x3d433c85a50c86 0x208c1ab850d0e4e)) (q (w 0x123440186350772 0x1eb43fa87d308e2 0x1df22d2c117104e 0x19e640e8cd10ac2) (w 0xf4c33c8a170e4d 0x33dc4018a0b0772 0x1eb43e987f508e2 0x45e2d28117104e))) (q (q (w 0x3a2d2c62b19bd 0x59c554462b95d6 0x1f143cd86d30566 0x19e651c87fe8567) (w 0x1a1a3aaccef0fcd 0x1ff438d816d00a2 0x303a343c7ff1956 0x29ea44cc3f109e6)) (q (w 0x193c2ff87a70522 0x207c36e83b9092a 0x2f4c03d86871132 0x1d54168800f0ae2) (w 0x18d422282b30b4a 0x14ac238840f0982 0xb4608b848d085e 0x1c4c63f8c9913c1)))) (q (q (q (w 0xb34343800e9133 0x316467546878f42 0x18a245cc1431926 0x207c10e89670222) (w 0x3c45c83f1130e 0x10bc2958471059a 0x10428c4629888a 0xfc44d3814319d6)) (q (w 0x18a43d387a906ae 0xacc246852b0d0e 0x45c217844505a2 0x11c4159875508e2) (w 0xace08b8445085e 0x1f143e188990f35 0x11c420782b30b4a 0xace08b842f0a56))) (q (q (w 0xb4600781e10a05 0xfc615682710e69 0x2cc43f8111027d 0xe0c16882b28223) (w 0x45c202848b071e 0x146604c8b808567 0x16963e183b90fe1 0x26a2314c6d5103d)) (q (w 0x33fc3f6468786ae 0x55c4de8a268dab 0x3241f9819a8eab 0x1df404c862d0522) (w 0x2c43f842d0b1a 0x269c4178041061e 0x115439383d3104e 0xd5c07080f101e6)))))))) (q (q (q (q (q (q (q (w 0x14ac2078823197e 0x1fd43e987bf0e86 0x22c447c864f0b5e 0x1b8c0b384970c86) (w 0x3ce238842f088a 0x3cc67b84e105a1 0x1014245838f0f5a 0xacc08b88151006)) (q (w 0x45e165886481e7 0x1c62159c5d5079d 0x27443d086f90292 0x10b660b800e87e7) (w 0x242400745d5843a 0x324c03987a09133 0x22e62b0876e80e7 0x21922d6c8b10b59))) (q (q (w 0x29b42a148c1914e 0x2476255873d0e5e 0x305a4d3c0eb146d 0x33ec3be49bd843a) (w 0x278602b803093a3 0x28aa4f3c24318d1 0x3dc46f43bb8776 0xb044f382be942f)) (q (w 0x22e645c87fa93cf 0x1a1a496c0f71259 0x207a512c6390cee 0xb9c4ae4a278772) (w 0x24ac4538671079e 0x732173c3b90cd2 0x13dc1ed86570bb2 0x142416b82e71352)))) (q (q (q (w 0x1e4c3c4835709e6 0x1e0c3c887970efe 0x45442541cd8982 0x87c2e645d9942e) (w 0xbbc17884f5051a 0x1a4c0d685ff1256 0xb7c6148baf0d3a 0x127c188884b058a)) (q (w 0x1f4c5b687cd0f8e 0x7242c141ad8f9e 0x44c61482c30d26 0x6b42a0884b058a) (w 0x1f345b6876918fe 0x176424f87d30f36 0x6b6238852b039a 0x1ffc343893312a9))) (q (q (w 0x2d6a2c1c8030ffa 0x1c8c1dd86bf0452 0x326c2ba42b38566 0x4c446480410a96) (w 0x193c32285c311a2 0x208c390881f079e 0xace25c82b306ae 0x31c4151801501bd)) (q (w 0x2ebc2c182b310fa 0xb1408c82df022a 0x26442584d10996 0x11c41888429084e) (w 0x327a08cc5d9093e 0x150442582b38226 0x176408c81ac8bb3 0x466238852b039a))))) (q (q (q (q (w 0x13d416b82230b99 0x234445182ef05e6 0x190c32285ff1256 0x59c14884970c9e) (w 0x2db43e787690da6 0x1f1c3e9879b0f9a 0x3dc4f041ad8f8a 0x10446989ac8b9b)) (q (w 0x2d463880310452 0x44c0cb85831516 0xb1416f82b50b9a 0xe442a381ad1096) (w 0x10bc2228ae70ad2 0xc4425c849f0232 0x11c429581cd0bb2 0x68c2b58aca8227))) (q (q (w 0x7342ec81131806 0x24ea089c4710a56 0x14540cb4119833e 0xc2c42582df035b) (w 0x44c3378a870916 0x3cc2958471039a 0x289a089c48d1982 0x7361d183a106ae)) (q (w 0x200a089c113001d 0x127c42a430b8cf2 0x67c28a892b0426 0x24fc60f8693043a) (w 0xb1416e82df18a2 0xee43f785091096 0x1e1c3f387510fe2 0x11c408987c30fea)))) (q (q (q (w 0xeea089c48d01e6 0x15843b143bb82aa 0x44602b81108b07 0x24ac41784c70d0d) (w 0x55c1e7864311f2 0x3c2c181110e1a 0x1e441ab84710efe 0x1e243cb87930f06)) (q (w 0x7742e641118f1e 0x1a4c33082c08b9b 0xd5c44f857701c2 0x190c58c45778a12) (w 0x24745bf88b11172 0x176621784ab0a86 0x1e8232bc0b512ad 0xf4c32b466185e2))) (q (q (w 0x152c2bb82c5148a 0x1cf44e883f50bb2 0x13146404577888a 0x190c5a685230932) (w 0x14241dc891f0c46 0x11541fa86391162 0xf4c45c873d06ae 0x17342bb8a0b13a2)) (q (w 0x1cbc1c88cf71982 0x444255866f0916 0x11c4246811301e6 0xacc5194391801e) (w 0xe4400782b3848a 0x44c079848d0222 0x12341598cfe8223 0x3cc08887870fda)))))) (q (q (q (q (q (w 0x3ce08887510226 0xbbc10e82c51659 0xffc2028a0a8223 0xace2c1878e8227) (w 0xb421c8c1e1001d 0x44c2458383071e 0x3ce67b80f30c6a 0x114168c225108d)) (q (w 0x44608882f2880b 0x46a246c84b001d 0x44c1f4457781f6 0x24e2089c0f31416) (w 0x2bac144828b045e 0x28c38545838346 0x11f460240a397d2 0x1bfc169878e8b9b))) (q (q (w 0x18d645a889a8bb3 0x195e096884117d9 0x12ca33cc0450261 0xd7c45f475183e6) (w 0x1b0404f82d090ab 0x69453580551792 0x59c1488825095e 0x21a437083610082)) (q (w 0x111457388011882 0x30041918811087a 0x1e521b0c26f17ce 0xbc442082c51326) (w 0x14a433e85ff0b86 0xbc215809915c6 0x136c0d2802d0052 0x20943f984af141e)))) (q (q (q (w 0xd841b78905075e 0x9bc5f38c010646 0x52408e870490d3 0x8c01688690286) (w 0x100c4f988110d4e 0xd8441d83231502 0x1a9e600826f17ce 0x1b840a1821d196d)) (q (w 0x1c9405788df042e 0x209448283af0d4e 0xb4014802f0856 0x283c26d8323034a) (w 0x2f9c1b0836f095e 0x1eac1b68c0104de 0xc8c520875e834b 0x30041378be7034a))) (q (q (w 0xd8616c857a834b 0x4c42c480e30bf1 0x38e13a828d025a 0x17e613b82751271) (w 0x244c0728607136e 0xe82353c7950e0a 0x114202886994a2 0x120c38281710d82)) (q (w 0x17f447c88a70932 0x1eac60084450bea 0x20041dc88290286 0x226e0d287d1104a) (w 0x89438281710d81 0x1eac44d82f3134a 0x226e41488250286 0xa3c24188ad01c5))))) (q (q (q (q (w 0x190c2cc800681c7 0x20d416b85a10c46 0x89433c88930b7e 0x87c4754007808a) (w 0xb6424180e30932 0x1c36081710e0a 0x226c13a828d051e 0x2f43a087bd101e)) (q (w 0xee441481430f56 0x6943e888251002 0x1b0416c89628b33 0x1c940b5816f0e0a) (w 0x209441483b90b32 0x6943e881431002 0x24b438245998f56 0x2864178879505b2))) (q (q (w 0x11fc19b8ada9137 0x126424d808d0a22 0x229c290895d0a4e 0x17ec2fe88f9123e) (w 0x203c112889b0bea 0x10ac18787ab0f7a 0xee46008445015e 0x3a288c1a50fa2)) (q (w 0x144436085219386 0x20044128c01015e 0x10451186c08a23 0x24941d082250f2a) (w 0x190c2ff88f905e6 0xf743a3489b8c9e 0x120c23b87050fe6 0x65c44d849908e2)))) (q (q (q (w 0xc3c408828b0546 0x209400783b90642 0x9bc3d58be71802 0x2daa3a3c1a50fa2) (w 0x167c0cb8019044e 0x1d1c06e8575038e 0xc842cc88111766 0x1114214800f0856)) (q (w 0x71e1378be71802 0x23c13488e70d4d 0x71c15080db04c2 0x16643d58c01088a) (w 0x71e13785111792 0x1f441778b711049 0xaec3ca4269834a 0xb1416c82cd0e0a))) (q (q (w 0x1fcc01d86888577 0x11c424184770e0a 0x1e5401d85768b3f 0xb1416c82cd0e0a) (w 0x33c0cb859f04d2 0x204414582a10546 0xee0e385990f56 0xb34382884b0f29)) (q (w 0x264a067c2c505b2 0xa3c003457785ba 0x11c401a82690d82 0x1d04407811f0236) (w 0x33c04c8599017a 0x14445e48825001e 0x1eac0e381a50fa2 0xd408e459f84de))))))) (q (q (q (q (q (q (w 0x139400c8ad10d13 0x1fcc2cf826b0aea 0x20442bb879506fa 0x3c1dc81c70132) (w 0x14445e48be7104a 0x6340d287d104de 0x16645be808f049a 0xee60084450076)) (q (w 0x3f455d84770fe5 0x14445e4803b01c2 0x20941dc81c70132 0xee0d287d104de) (w 0x1924289821f1339 0x120c13483cf01c6 0xee43a087bd101e 0x2082071c1a50fa2))) (q (q (w 0xbc44aa821d03ce 0x1c2ff88d10d82 0xa34147864f0c8a 0x1d044078269079e) (w 0x3c0678099017a 0x1f442888bc9104a 0x9bc3d581c7034a 0x89c1148196800f)) (q (w 0x474066806b017b 0x224a134c035009a 0x1b04289c045044a 0x11dc3f980fd04d2) (w 0x1c1401d800708e2 0x209400780cf01c6 0x1f4440881c70132 0x2f242cc87ab034a)))) (q (q (q (w 0x20a4400826f0a22 0x166462e8c00800f 0x2f240ab88008077 0x9bc3d580070076) (w 0x10dc21c860a800f 0xf3c34583770077 0x190c1cf8bf90936 0x20d411186230bea)) (q (w 0x27c09888470b7e 0xea067c2910772 0x126c1e7868b152a 0xee42fa864317f2) (w 0x288c126819681c7 0x9e40bf87950102 0x38c41a85e3025a 0x88c0cc8219033e))) (q (q (w 0x2f9c408821d043e 0xa4420286c1001e 0x33c0238041013e 0x209441487ab18e2) (w 0x1d0400386e11002 0x6943e8880f0f7a 0xea071c26f1792 0x208447887950b6e)) (q (w 0x149c4ae850706f2 0xd3c3a087bd101e 0x229c096849b0cfa 0x17d42fe85ff106a) (w 0x166c13c41c785e6 0x17945fc8925025a 0x38c31385ff0b86 0x27c1cd81c70332))))) (q (q (q (q (w 0x11c00782910772 0x20a43d58c71019e 0x1c3708801104a 0x1f4440787bd0e82) (w 0x38e1378bc9034a 0xb540cc808104f1 0x2fe449282f3025a 0x27c2ff85c30bca)) (q (w 0x120453c40818522 0x126c1e784370872 0x38c04086270c9e 0x31c41dc80cf008e) (w 0x200441288290f56 0x1d043de880f1792 0x1f442b1856104de 0x20600386e1034a))) (q (q (w 0x183c07c8ac914dd 0x11dc18087050fe6 0x10e423884830902 0x193c24d83cf086e) (w 0x158c2b087bd101e 0xee404080070dc2 0x1b02067c1a50fa2 0x1c1411280f70c5e)) (q (w 0x24944d282f30f2a 0x20400386e10522 0x17fc07bc7ab01c7 0x20044148041019e) (w 0x10407b8828819f 0x33e06786270bfe 0x2bec0ee816d1225 0x1b0410e8051042e)))) (q (q (q (w 0xbbc51882f3001e 0x1b843d582910102 0x40c3ec40f7800e 0x17f445383cf0102) (w 0x3dc2fa88f9073e 0x200406781a50fa2 0x1f441dc880081ef 0x7d423981bc8333)) (q (w 0x2341e7832f06ae 0xe841cf852700be 0x23e448f85a1114e 0x17d42fd85fd14ca) (w 0x71e1488a31044a 0x3c2ff805101c5 0x20a423b83cf0c9e 0x1fcc40081c70d82))) (q (q (w 0x1f443de87ab01ee 0x2040cc80070dc2 0x2002040c0cf034a 0x1b8404087ab02ce) (w 0xbc2003c825000e 0x164c43240818baa 0x38e07d8120819f 0x12ba07bcb6b001d)) (q (w 0x11dc414419983c2 0x71e4008abb034b 0x1d420d2c1a51001 0x149c2948253036a) (w 0x17fc48f82f305e2 0x69424c864f0c92 0x17540aa87410f56 0x1c3bd8825078a)))))) (q (q (q (q (q (w 0x6dc52942699002 0x14a4030849906fe 0x247c2d086430a4e 0x55409885bf106a) (w 0xdb45764155878a 0x24a41f3899f07a2 0xac5fa87dd0ea6 0x10400781a31216)) (q (w 0x175413487f302aa 0x20043de880f0d82 0x1f74003877b104a 0x242c0cc8b3882ab) (w 0x1c3bd800f0346 0x120c55d41998fba 0x3f4414870507e6 0x20044088ab501c2))) (q (q (w 0xdb43a983af0e4a 0xb7416f8b26836f 0x24406f811b002a 0x39c3828171006a) (w 0xf2455d830d01c2 0x200440883af078e 0x1424162859684d3 0x287c1a788210582)) (q (w 0x9a41d4857f12c2 0x20a40ab823d0f2a 0x6dc3f981a50f56 0x1dec14f88250822) (w 0x10c420a8155000e 0x157c400843316ce 0x6962178725081e 0x6de40081570f55)))) (q (q (q (w 0x2ec43ca8a191051 0xa0c10e82270452 0x1eac14f81a3182e 0x1d7c40880070ef6) (w 0x6dc09888350bea 0x1040d28198836f 0x157c3928155036e 0x105440084310866)) (q (w 0x5565b3840f0fba 0x19c424c837f0a4d 0x12620ccc3bf0c86 0x2eca0d2c3b108ea) (w 0x6de142842904c6 0x247c0cc85870a4d 0x16fc41a8293052a 0x55c09888471126))) (q (q (w 0x6de0db85748333 0x190c03080c30935 0x20d411284050b42 0x1b0461987d10b7e) (w 0x104026805b0262 0x2a8a030c7ab1002 0x137a061ca95098e 0x1264061803b1436)) (q (w 0x20d433186230c86 0xee421b85bb0b7e 0x8f626289d68187 0x24ac3128671073a) (w 0x142c1a984f70cd2 0x4b402385b70c16 0x10e41dc80c30262 0xdf43f940c3886e))))) (q (q (q (q (w 0x20cc1d788290c8e 0x204406187d1143e 0x20043a087bd101e 0x724412881b0f56) (w 0x30e126802f0056 0x26cc07886470fe5 0x204450f8833075e 0x2c9c061802f0056)) (q (w 0x1e540f0882103a6 0x2dac0ce821703ba 0x2004638882500c2 0x2cc39280b10dc2) (w 0x1dec60b80990fba 0xb344144269800e 0xc2ee823b055a 0x170c2ca8131008e))) (q (q (w 0x213c4d9864f01da 0x30c13487d10772 0x1e544108b27049a 0x7240ee81e103a6) (w 0x1ef45b5819d042e 0x1eac63880610e82 0x1c9405886e11002 0x1dec60b87dd0166)) (q (w 0x30e4128099000e 0x48c349847112a9 0x1dc156870510b2 0x724010802b059a) (w 0x251410b88291042 0x1e54125825f04c2 0x20043a087bd101e 0x8bc41284ad0f56)))) (q (q (q (w 0x1dec60b80c3050a 0x1c1211dc919000e 0x20845e184711972 0x32244148b0b08d6) (w 0x1c3bd87ab1022 0x9a641287dd095a 0x1fcc2508cb31051 0x89413487951206)) (q (w 0xa43608c330fa2 0x9c026805b004a 0x209440d84ad0476 0x30c143819d182e) (w 0x1eac0ab80070ef6 0x2404590423b9002 0x1744b788f284d3 0x32240818b6884f3))) (q (q (w 0x30c11d872504f2 0x1c3bd8c170fba 0xebc23c88ba8187 0x322407a89610e0a) (w 0x21fc3ca81030fe6 0x2bac10687dd16e6 0x1dec3d58801050e 0x4f2106c21d000e)) (q (w 0x2ce44b6822d00d2 0x7dc015802f0a2a 0x15c252821b095e 0x83405987dd0346) (w 0x83606180070ef6 0x211403380691589 0x2acc05b822d121e 0x92c257895f04c2))))))))) (q (q (q (q (q (q (q (q (w 0x7740f0802f157a 0x68c485828303ee 0x30c003877b1022 0x15d211dc05b041a) (w 0x98c2118279874a 0xbc3eb824b075a 0x16c141821b03ba 0x7fc031822c85ab)) (q (w 0x1e52031c0310752 0x20a416182bb0eb2 0x874031836d0fe6 0x1eac106872502ae) (w 0x1dec0ce805b1002 0x18e0618209000e 0x2aec3f98471120d 0xeb41d78425038e))) (q (q (w 0x18c070802d12c2 0x8ec3ee82d50502 0x55c003877b00b6 0x20043d5820d0e4a) (w 0x30cc42b40638132 0x242c020804d0262 0x68c59c84af03c2 0x1dec3f187dd02aa)) (q (w 0x1eac3928157000e 0x1a4441441559002 0x18fc26d83b9038f 0x7740f08795095e) (w 0x87441280611216 0x1eac39281570186 0x2c437087d11002 0x83404c806302aa)))) (q (q (q (w 0x1e52030c0070ef6 0x19f463385ff1432 0xee44ae81ff84c6 0x209441485571042) (w 0xc142ba894515aa 0x108c193842516ba 0x30c10e80070ef6 0x20043d5872502ae)) (q (w 0x26403181550fa2 0x8ee03084ad041a 0x2ecc4ae8ad503fd 0x109c41488210802) (w 0x1c3bd8575128a 0x1c940ab80c3043a 0x83404c81550f56 0xee411d8061095a))) (q (q (w 0x7fe03187d11002 0x162c2ce80790021 0x11c0f984dd0312 0x149c2948253052a) (w 0xbc417981310cf2 0x17fc2e185af123e 0x26cc427864f0c92 0x1e52008c3b902ae)) (q (w 0x3843828577038e 0x2c9c178812d0216 0x19f411385ff0b86 0x11429486e90d82) (w 0x7fc0cc84db0386 0x4421784370872 0x1d043de880f0772 0x1c940ab80c3043a))))) (q (q (q (q (w 0x1b843e888010f56 0x26403181550162 0x206c003877b041a 0x296a008c82500c2) (w 0x1fcc01a895501fa 0x17dc3ac870511a2 0x208450c82cd00ee 0x8b43ca89451052)) (q (w 0x64411f825f04c2 0x8743a087bd101e 0x83439281570186 0xa1c0ce88010f56) (w 0xa141178aeb095a 0x2094003877b0022 0x136c21781b680c3 0x247c45385290936))) (q (q (w 0x1c12031c5fb0bfa 0x92c425882905b2 0x18c17881fd050a 0x2c9c11386c1078a) (w 0x2094143819d00c2 0x1dec0088aeb0fba 0x55c061821d000e 0x1eac400820d0e4a)) (q (w 0x18604d858c8023 0xa7414c81d3164d 0x18e00880070ef6 0x1b043e88227129d) (w 0x30e23b808d079e 0x149c65985071479 0xfb43608225078a 0x247c45380c30fe6)))) (q (q (q (w 0x1e5449285fb0bfa 0xa7414c8b270516 0x1dec14f86e102ce 0x443d58801000e) (w 0x42e0318829104a 0x1b020aac0ff1785 0x20843e8870900aa 0x25541e783af078a)) (q (w 0x1c1416c84830932 0x229c06187f302aa 0x4442fb85fd11a2 0x209441480630216) (w 0xa7c59386e102ce 0x441458299053a 0x1dec3d588011022 0x7043eb4007800e))) (q (q (w 0x1e003875e8023 0x4b2031c1b50965 0x1e604d80c900f2 0x30e08e883101bd) (w 0x140a085c10113f1 0x13c5ac41998716 0x71e0ef894a836b 0xbba0ffc5c30261)) (q (w 0xee4516420d8522 0x8fe23b84548477 0x1a5a12fc61f0741 0x77c52b4263944a) (w 0xaee1628954852b 0xf4216ac1a309b1 0x2ac410b435380d2 0xdfe498868686ef)))))) (q (q (q (q (q (w 0x2e321f3c63708b9 0x11620f2c1e500b6 0xd3c1d2440581c2 0x287c02d8030894b) (w 0x3a263c36d12c2 0x86c00744d99656 0x142e02d800e89bf 0x27f2288c63f001d)) (q (w 0x1e1a2abc39f1202 0x33ca2bbcc470cae 0x1e843b786d9122e 0x161e23884988aff) (w 0x4422ccc14f19e5 0x894293411183be 0x167623e85a88b37 0x26522cfc1d513f5))) (q (q (w 0x17fc04045a1829e 0x177620c812c8b53 0x125a2f1c36b08dd 0xd5c1dd45e588ee) (w 0x1f7c2b187768777 0x6340c8822a8c1f 0x4b407089e68457 0xbcc1788275058a)) (q (w 0x4ba317c5ff0b86 0x28bc26b4637906a 0x2a2c10d81c30082 0xd7c18f4657833e) (w 0xc7e43783a90756 0x126a345c3c50931 0x11e422d46978772 0x1a9e1128c4488b7)))) (q (q (q (w 0x1b0621884330c15 0x182a2abc0450aad 0x126a370c3b70766 0x3ac22d4709886a) (w 0x7b412c893c88b7 0x1e406481b1000a 0x1609880cb05e6 0x2ec460e82650509)) (q (w 0x252203cc19d101a 0x17d441a812f0082 0x524142828b134a 0x38415b81010e46) (w 0xb7c38187a9104e 0x260c61c40c980f2 0x68c03c81f90192 0x30e2064c99300f3))) (q (q (w 0x74403c88750346 0x32c5d888e48197 0x32403c819d101a 0x3072064c28700f3) (w 0x9941098b3f03fa 0x32606481dd00f2 0x32410d80251325 0xbba03cc07903ba)) (q (w 0x40464f4005800a 0x32e0e08b6a8193 0x2dac10d804d0459 0xbba0f6c1dd0363) (w 0x52441f42599072 0xb14595821d0f52 0x3ec38180e10e46 0x1e404c80c90586))))) (q (q (q (q (w 0x1c8c0a988928193 0x87402b86bf0f52 0x86c1098041009a 0x26416280c90502) (w 0xa0446c40c980f2 0x1e406482bd0582 0x3c43c9407983ba 0x304c3d040c98fe2)) (q (w 0x1afe45b8c62856f 0x1172392c559000d 0x784282474187a6 0xdac359474786de) (w 0xa4404f88468d67 0x1d4e10e88768ea3 0x1d7e235894108dd 0x1dee112883d13f9))) (q (q (w 0x1aea3cac1530a25 0x1c9461d87a50a26 0x144c392871e8a27 0x2641228993058a) (w 0x13443e805b004a 0x1472289c07900ae 0x15d428189690612 0x46427384af1886)) (q (w 0x9140c585130a2a 0x16c01481dd04fa 0x2dac0fe81ec84fb 0x9413e82811326) (w 0x1c640a782b683db 0x232213ecc710db2 0x1a15bc2f1115e 0x1eae04185138ab6)))) (q (q (q (w 0x1e7203cc0790eb9 0xe040cc475d8ab6 0x2b9c57780b68333 0x1f4662687fe8f7b) (w 0x1c623ecc40107d1 0x3ec34447e394b2 0x1fce0a183f310fa 0xa040ee81ed0435)) (q (w 0x200658a87a083db 0x1ffa38ec71d0ff1 0x21f2407c8d31732 0x3a408c14300d6) (w 0x3ec49141ed83da 0xdbc257481b820e 0x1fea410caf912be 0xdc00d48258e4a))) (q (q (w 0xde0ef85008037 0x299a1ddc4770775 0x22c441a80e70bba 0x14040ed83ee8a03) (w 0x17d42fb88d10afa 0x1c7c16c847d0a26 0x157c2fa85010e1e 0x103c04088c683b7)) (q (w 0x1714040872a8bbb 0xfec25b85510cfe 0xd84451857d03ea 0x16c4349810f021a) (w 0x158c2ee80e70a02 0xbc40d7847d0ab6 0x13ea2a8c9a505b2 0x228c2be81f507f6))))))) (q (q (q (q (q (q (w 0x1a4c087810d06c2 0x201407385010b62 0x6bc2a8873b0e3e 0x156c16c89a505e2) (w 0x1dfa086c47d0abe 0x7241a789c70b9a 0x43e47b8a8f0952 0x43c3d385090f51)) (q (w 0x15f42bd85070a96 0x28cc3bf410f88fa 0x1a4c08782c505a6 0x1d9438787a50a02) (w 0x144c2b181db021a 0xeec3d0410d8abe 0x2d4c3d0410f8f36 0xa740d08aca83b7))) (q (q (w 0x239c16e8b3483eb 0xd8416f8a3286c3 0x76c3bf824503ea 0x1bbc3b2870f0f4a) (w 0x4342af85130ac6 0x914436800e83b7 0x279c00741f58a26 0x18641ad436181c2)) (q (w 0x96c30284550a12 0xefc1e084310822 0x1a7424c8497079e 0x1d9c2ad863d0c9e) (w 0x96e23b85630ee2 0x96c2e183610259 0x64c0c585130ef2 0x43437582df0e16)))) (q (q (q (w 0xd6e2b181f50ede 0x105420c8361137d 0x144c3b7847706b6 0x1bac16f81930316) (w 0x7d6086856303ea 0x6b21adc3bd0741 0xaec4c941ad950e 0x26ac070864511a2)) (q (w 0x96c2e18131025e 0x1de42b1876f08ee 0x144c0d684a90eee 0x158c3b9840f0ed6) (w 0x96e2b1870b001e 0x17fc17882c51095 0x8740e48b8b0cd6 0x127c10c821b0eee))) (q (q (w 0x144c0d6819f038e 0x1dac3bc80410ee6 0x67e0078563081e 0x96c0cf85df0919) (w 0x14da0cfc5630dd6 0x2f5c56541ad848a 0xaee6828c5284b7 0x6b412d840f01f6)) (q (w 0x65a12dc40f0a26 0x260a1b0c1bb126a 0x7d40cf825b191a 0x76c086844d0a26) (w 0x15546128574833f 0x2f5c0d084cd175e 0x46c418896083eb 0xf406a80d1024a))))) (q (q (q (q (w 0x1ef412dc78d016e 0x139c3c684d71886 0xeec4f285748777 0xb840cb84e7050e) (w 0x7d45eb878d173a 0x158c141876283eb 0x242c02d87828777 0x305c10e81f70dd2)) (q (w 0x136c3c48477001e 0x1e4c2b187630aea 0x157c3c785130a7a 0x19f402081fe877f) (w 0x8740fb85251216 0x1d8c26d800f182e 0x1c342af878f0ac6 0x193c16285a887f7))) (q (q (w 0x1ef423b849704b6 0xfec26b8c430f12 0x1d8c3c6840f0132 0x157c3c787930ac6) (w 0x14241df862b085e 0x158c3b183bb0f26 0x1e3c28984a90f22 0x16bc002425b8abe)) (q (w 0x125c32785ff0b86 0x1e0439684770f0a 0x3a002c6cd0f16 0x143c443bb919a) (w 0x96c14f8bef0516 0x11342b1876303ea 0x434376870d0a26 0x76c0cf855f0f1e)))) (q (q (q (w 0x158c3b18d05081e 0x160cf855f0f1e 0x305c0fb805b1215 0x157c3c785630ec6) (w 0x4344298b28821b 0x158c3b186950a26 0x436007855f0f1e 0x3c0edc1a31671)) (q (w 0x1e3c002810d03eb 0x158c207819f0ec6 0x2d4c3fd40058abe 0x4362af871f0abe) (w 0x2a940cfc1e11215 0x324212dc05d0166 0x25821dfc02b1216 0x65a1fdcb9100d2))) (q (q (w 0x43440e441998de 0xeaa086c55f018e 0x26da218c3ad0702 0x14cc46444fb8d7e) (w 0x133c2dc45019992 0x14ce0f682868a27 0x3a2a8c02f1569 0x21b40cb45a99236)) (q (w 0x1f24122897b0532 0x91413f83bb0376 0xbc463e800e8777 0x52409688350bea) (w 0x3ec08086f30e26 0x1e6c12282c301c2 0xb1464685af8132 0x239c12283bb050a)))))) (q (q (q (q (q (w 0x32c00743bb848a 0x9942d781f917ba 0x260456588e7058a 0x271a065c2450776) (w 0x2b2c0fc856b17ae 0x16743d643bb9466 0x1e7c377812d0b76 0x9426f45af8e1e)) (q (w 0xeee12283bb0586 0x8742d8cb91001d 0x17362fa85c585e2 0x17142fb859d0e4d) (w 0x20d40968c790e2e 0xb1412283f30b9a 0x40407d80e11466 0xfcc2d745cd820e))) (q (q (w 0x3ec08081070b9a 0x91451982c501c2 0x10944cb45af8132 0x17361d688710956) (w 0x151450e84bf032d 0xeb42e681a109a2 0x277c0fc8027005e 0x9141dd85af1306)) (q (w 0x2ebc47041a19466 0x9144c181f906c2 0x25ea0fcc2650376 0x2fdc2688baf10da) (w 0x7e40168025075a 0xa2414281bb04ca 0x32c1228a330342 0x68629982828197)))) (q (q (q (w 0x2da0ddc4bd03f5 0x30b425541f987c6 0x1d420fdcac707c6 0x62c00d414f829e) (w 0x5f60be8ad68037 0x28a2144c025077d 0x11dc2794361896e 0xefe45386968777)) (q (w 0xbcc10e85c1001d 0x13ce0838c9e896f 0x301a134c2690261 0x14ce22e845501c2) (w 0x1c9a1a0c3410a25 0x142457045139996 0x1c7c2af87148b5f 0xdce1c083728b9b))) (q (q (w 0x1e3a00dc0250035 0x151a2eec55f021a 0x10d44ea467f8c2e 0x5960b28788886b) (w 0x51660d81450db1 0xdd6166837510f5 0x1afe36b809f0ed9 0x426084801f0249)) (q (w 0x2a2a101c203023d 0x3a38aca610386 0x16b422c47519446 0x1c9c4e4870e8b5b) (w 0x2e9a3c2c7170e1a 0x115c35d482981e2 0x6e60dc865088af 0x1fd2328ccc30bed))))) (q (q (q (q (w 0x4841f948399662 0x5dc092483d8286 0x2e642ab4125812a 0x1c643e287ff0d6e) (w 0x1f9c3e287fd06ae 0x211613a8924907f 0x79a42bc2cd0b31 0x894352486d844e)) (q (w 0x1e1444dc70f0e46 0x22b623b87d28f0b 0x22ea45ac8570f41 0xb643cb48c98b4a) (w 0x47a46cc9110dda 0x22b43e141098212 0x14941dc8c26915b 0xb344f548e18a52))) (q (q (w 0x22760d1889c91cb 0x6ee27f81bb0a09 0x50c1cb88ef1149 0x1ab40af86ef10fa) (w 0x57435b415f8f42 0x5765b186f90f42 0x13fe3d483b90f35 0x140a452c371155d)) (q (w 0x13ac0c5851d0056 0xc343af84090aea 0x293425c8ad10952 0x287c28144eb86d6) (w 0xdac275838f0712 0x13ae1dc879286d7 0x219a0eac1d50a2d 0x7840d8451786e2)))) (q (q (q (w 0x126c1da86528363 0x7c42c443b5892e 0xbbc0d7857d1146 0x2bcc2bc41f185e2) (w 0x31b2477c8d10cc6 0x12ac11782af01c2 0x15ec2a585430a8e 0x17a41f18aa108e2)) (q (w 0x7a40be48f391a2 0xccc0f74901855a 0x89c1148b3283df 0x15f42f782b09207) (w 0x10ac2678286920f 0x1dda267c0b1053e 0x1de437586a9028e 0x37413380d8828f))) (q (q (w 0x244e026800e81b3 0x1bb248bc5f50c81 0x3a073c0e717d6 0x39c3c34919947e) (w 0xa443cf40e797be 0xa41ca491b8dae 0x54e0a9877a923b 0x1c0a3bdcabf0ed9)) (q (w 0x149a0a4c7230292 0xef42cd42ed85da 0x12640f784968b37 0x17d432182f105de) (w 0xb2c2dd88350b66 0x16ce4ad80f283df 0x24b61ef843f0851 0x592454c8a90101)))))))) (q (q (q (q (q (q (w 0x1b3a0b2c2f31102 0x220636286d902c2 0x24c645384710d15 0x8ca028c051001d) (w 0x115400583d707b2 0x23e44588b4f073a 0x15b4269423386ae 0x101c1a5830c87af)) (q (w 0x101e078845c8697 0x1f7c39085a10db9 0x207416c86fe8adb 0x1f7e2b781a08b43) (w 0x20de49288371081 0x3a2eec5dd0105 0x24e623589338512 0x3a49dca41001d))) (q (q (w 0x2a94007493d8e8e 0x250602d8cae927f 0xd8c01c8a1f0061 0x1baa4a7c04f12c2) (w 0x87459749638ac6 0xbcc16288d9001e 0xc8c37f496985de 0x18ae0f6862a92db)) (q (w 0x91431587250dfd 0x1bca4b7cc8f0c57 0x25ee1d783b912c2 0x325463c881b1576) (w 0x1be44b780e10202 0x18ac14280990e06 0x50c1a483f28c57 0xabc42c85f50b8a)))) (q (q (q (w 0x1bbc46c8285045e 0xd26070862b0dda 0x40c62a8923092d 0x4b437280ad0166) (w 0x17d42fe8835114e 0x1bbc46c86f90b8a 0xd2404c80e10c56 0xfcc0b38c7a92df)) (q (w 0x1bbc37c834912de 0x59c5cb88808693 0x5024b7c14307e6 0xd24056899599ce) (w 0x65c12087aa933b 0xa0c37e8a3507da 0xd24025887f0576 0x2c3c37b4283801e))) (q (q (w 0x27240148c55130e 0x313c09e8c5f044a 0x267414181790d46 0x1bb446c87070e06) (w 0x1bbc1a4896f0c56 0x2c4437b42838df2 0x89446e89c90e02 0x1c0c37c86a3189e)) (q (w 0x9c48986ef0e0e 0x32f43ac42bb8052 0xc401c875f0dee 0xa0c37282bb11b2) (w 0xd2437c86ef12de 0x1c92018c62b0dda 0xe637f84ab10a6 0x2f34040822f1115))))) (q (q (q (q (w 0xfb40f081970072 0xaec46c86fd146a 0xd2437c86ef12de 0x3c0e4862b0dda) (w 0xf8c50840318062 0x1d6439286f718a6 0x242c0cb821d0dfe 0x3c51a83ed042e)) (q (w 0x236437e8031005e 0x25bc14186e50576 0x1bb41a486f90dde 0x24c423540318c56) (w 0x1c0437b85fd06e2 0x89446e87591432 0x1c0c01886a3189e 0x18ac37688d90e0e))) (q (q (w 0x1be4377834912de 0x15da018c2830dca 0x17dc2dd892504ea 0x1bdc2ae870506aa) (w 0xa9c01886eb0df2 0xe63778707059a 0xa0e4e28aad147d 0x158c2b0896d0105)) (q (w 0x1be41d78c4f18d6 0x57215dc0310dd6 0xd260a183f31426 0x158437f83231275) (w 0xc437585630106 0x190c1e983308c57 0x248c57384991076 0xdb41b183490dee)))) (q (q (q (w 0x1bfc315834f005a 0xaec2b185610106 0xc437586f90dfa 0x26ec2c284548577) (w 0xd9c573882a8663 0x1bdc49183308693 0x2c84187800b0692 0x1bf447c88b1073a)) (q (w 0xee438386f10dce 0x2e1a787050df2 0xcc65a383e316ed 0x50c1f982a902b9) (w 0x190c19883cf0553 0x1c0c37c802d0016 0x20c2b082bb0de6 0x1bac2ae87050ac6))) (q (q (w 0x12c44b43318062 0xfcc0b3815d1102 0x273c38043498286 0x1bdc070802b0026) (w 0x16160258c57027a 0x3c376821d16e9 0x1b14148892505e6 0x1c14383858502de)) (q (w 0xcc42b086ff0aba 0x190c458864f0bfe 0x158c0418349079e 0x1c0c37780310dd6) (w 0x5be37c82bb0de6 0x2d6c10e82290c5d 0xe42e2895a8b0b 0x3c2c288d90dda)))))) (q (q (q (q (q (w 0x1c1437e816f0dca 0x193c2ff83310aba 0x158c0418349079e 0x1c0c37780310dd6) (w 0xe637c82bb0de6 0x1a9c2838a8f0e01 0x247c01c86a30b36 0x1bcc38383cf0c92)) (q (w 0x157438287030576 0xd2419885610dfe 0xc437585630106 0x2d1a01cc6f90dde) (w 0xcc401c847110ce 0x158c2ae80830e0a 0xc601886eb0df2 0xd2414f89630de9))) (q (q (w 0x1bbc37c81671102 0x25ec37c40398062 0x2d6c351416f8e06 0x874112800f0dda) (w 0x1c1c38182f3124a 0xaee018828b0dde 0x1bcc1d789f7189d 0x17f445383cf0932)) (q (w 0x1c0c37c80390576 0xd264aa87008663 0x50c1f98c5702b9 0x161619886f9168e) (w 0x20c11b88670e09 0x16ac01d86c10156 0x2403e80030b1a 0x4bc09682af109e)))) (q (q (q (w 0x17f441a8859114e 0x236437682bb0bea 0x40c083816f0dca 0x1bbc37886e70df6) (w 0x11ac07087070902 0xcc423886f9168e 0x141c32640038b0a 0x5be01680028157)) (q (w 0x3c624804116a1 0xbcc4b4812f043a 0xa2c37785ff0b86 0x10431b42378062) (w 0xcc64b48b430bea 0xb0438081c91959 0x1c0c19882e30506 0xd3c14586ef0e0e))) (q (q (w 0x24d411b866b0006 0x3c372803102de 0x2e400586f282df 0x158c2ae856106da) (w 0x5040f680d30dd6 0xc0188703027a 0x1a9c351400b820a 0x2c84379888f00a6)) (q (w 0x21cc005834f0082 0x247c4dd86f7020a 0x17d42fd88f91162 0x1bbc38387030df2) (w 0x5bc15d8003069e 0x2c01689348017 0x3a005c0030062 0xb0417180539686))))) (q (q (w 0x24d4001802f0052 0xc401c800b01c2 0xdbc49183488017 0x29ba018c70706da) (w 0x172c4d481290986 0x104c1b888d50e02 0x2d1c240847f065a 0xee41e7882f0d2e)) (q (w 0x247c45380310de6 0x17f447c892b11a2 0xaec2fa85f70bf6 0xd3c00588d90552) (w 0x1c0c38386ef0006 0xe37886fb0df2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1277980),(2,5829734127279257632800),(3,1982578),(6,127242025229758921382625287),(7,174),(8,8929061901823307538601),(9,12765628834750780792858),(13,6494033124652630605969),(27,1062978719843836079),(29,123314123386405014953541657),(36,23576488605835282576695302),(40,10671497359),(41,102815948292238),(48,123615100178952994213257222),(49,31738066224965565326655522),(55,62870636585526976587088008),(57,10201727009),(59,2535548817783202240660741470543901),(60,12550856816),(61,12215115830),(64,11806956639297712128032),(65,1753174),(67,127242468005662085500534803),(69,819708463931842614),(70,106390084321065885076029457),(75,534854176828936409132123234440),(81,963870386419859479),(85,71633024136651145304473632),(94,1026919682966675601),(96,927841585306673206),(97,37887237359087562859652910133361606792),(98,788217906391629969),(99,126458468679770),(100,981886980864598043),(101,133603213631566),(103,710632896440371636154793197594),(108,7969808679346279465096),(113,8117414171977224265868),(115,8043618172539943247899),(116,1026924631440031901),(121,1094496220117393614),(123,1441958),(132,544759510679549847462653173908),(133,129205167079583),(134,69521278372114502424944672),(135,62264291878107022088200209),(136,96722736381154319414001696),(137,69521389070625237620080840),(139,1059731987518848873124778450970),(140,127006881996969),(146,4462655056206179555914122150412428),(157,118208171581593),(162,711654513232322591),(163,579410950266383153657041829919),(164,711654510548230177),(166,8043492068451037167649),(167,2398324453952106733582),(169,34155069282443883503108113),(170,68916852234211894783967389),(174,10470162465),(175,113809117675553),(178,96720928442581621129281584),(189,1324087979945549830),(190,3911160132179417456680),(191,247607957310063223078939590662),(192,113811266068650),(196,14905419600110310195234),(204,129206643695786),(205,12470512451469814947858),(207,1058472918307430542),(208,102816686727334),(210,12986944727088460570656),(211,133055538471123),(214,8966135553199758074039),(216,1058442131243597990),(218,7674777867757506666632),(219,73148572348830995663216790),(220,100617193595030),(221,1058470170803470504),(222,307042076882487431396084695084),(223,128104850071694),(226,1040455771153162409),(227,1058448728514699406),(230,100953939450947229094297614),(231,11585897409256630927386),(234,1058458625931337901),(237,8523413693231168676015),(242,70730646913613845308473515),(243,129204428857489),(247,390660774542806199975480254115423709274138),(248,64475265903537215234865257122017591328),(250,1040455773099507895),(252,8966104024150317400215),(253,73450877604221746274427030),(255,1950076232918024206),(257,66497783078335928956305556),(259,1067481765285863566),(262,11806208974138932199449),(266,792729752825872427),(277,12148154542),(281,562165579976300144974562315531499812175906),(285,34155733468823776454246414),(286,111225344855151933546684487),(287,12765709902292852555850),(292,8929070911221921120426),(298,819708462857895969),(300,19647258430245742634549270),(301,8670902060383414247575),(303,1661872248266997774),(305,309519165923793816569373777949),(308,279803768244540444497489870862),(316,73752961471657618573820072),(317,103916131229862),(318,10604445729),(324,963884131993116827),(330,8671005645374336917646),(333,65288746528717261354746001),(341,109411771653769707727052827),(345,126456320933946),(347,309520072249192106574746091552),(360,279794095989244148338743451662),(362,1040455772025577647),(370,129208053096635),(371,7362824205291480153206371719323709),(372,1445724207648178236),(374,34156139261156903793131568),(383,1040432130981044275),(384,14499591248083033849922),(387,127008962691278),(389,15704367200),(392,133604757168309),(394,309514329630174497402702397472),(395,2028456387322359838346025126608914),(397,12027736550504451858438),(399,69823878784447326914224270),(410,13578424996245335941165),(413,9003105606939157643476),(415,8412710711340798935190),(416,15637995687),(418,1094495120404390089),(421,8966176092744169758924),(425,941364485729689761),(426,1032515439619671655611281924127),(428,896368328807712184897381187660),(429,12322933991431280402446),(430,1486246157188956235),(432,7018003432872599576237763172302874),(437,601709891639044460724153286840),(441,1053962173599563979),(442,601676641603635984366515249166),(443,6973675500414187045006),(446,309514329630138465305336471574),(447,106692315775975040398090319),(450,129207784546474),(456,1925291),(466,1049465170907709608),(474,8276094665860160089353458796740640),(477,571966081251154743316013768764),(479,15827815375332908326944),(486,14027440272),(487,12987016787981905813536),(490,37783211921949166198521888),(491,127008761389254),(493,194621209362531),(499,1292583126337929242),(502,11745468561),(503,1053929182612791326),(504,6368958896100940945220405467365416),(505,10604478497),(506,15436529776),(507,61057653792546199937327158),(509,932341340938920081),(514,1558330689396105298),(515,12765556771658043711519),(517,14832607381),(518,73752592532275843088703636),(523,1094503916765667511),(524,8412539555311223431340),(534,15503646896),(536,113813212414094),(538,240186664709775268365698596889),(541,247614909629780805311978291224),(548,1094503917571203273),(553,8966176069101918019757),(555,126456052187152),(557,12765583798203610259485),(559,8154447287659701821638),(566,986403780672307293),(578,2028478672963555933725056765018140),(582,12617998493),(583,12987016787981636984849),(585,129207784300716),(590,114856586921469712085499963),(592,129207784661167),(593,10671595665),(594,1049465170907430987),(595,282280554095039643588122443799),(597,15705358563),(598,16242229475),(599,16242262243),(600,133056746512539),(601,31738066224962816010682402),(602,1099011915513651410),(603,96721703286916201920790560),(611,986402681496395916),(615,8597223188624259342489),(618,1040455771018895529),(620,11812552859),(623,11409866894),(624,1026942225639629000),(625,1621353597059530792),(629,837722862441324602),(633,120409074057391),(637,37781108803955435071840278),(638,129204428857453),(639,113256207884352),(640,517286689366230118061172669833153459150879),(645,1695887),(646,240188176272882659873069162527),(647,788217356501598353),(648,127558852821175),(649,711647914283884559),(650,127008761045161),(651,1094503916833038551),(652,1035946125620305943),(653,15906717868),(654,15906472108),(655,932341340804661275),(656,87421443293329),(665,856711332602670283501880361034),(667,1094498968896454834),(671,134704335896755),(680,8412701699740880027790),(683,24181431311140196295327761),(690,1751962934055714870),(694,708172432527603088907829780506),(699,86446239720617418101612566),(703,539796869009287016404792639519),(704,1751936541212688390),(705,4685689757393953241241532473016346),(707,1585388571379499040),(708,14315123789751604543522),(709,1823994135250616326),(710,1842008533760098310),(711,15089887040847405711394),(712,1414215499172503602),(713,3514655),(714,3547451),(715,37782916774058281973399612),(716,2398346975798534291481),(717,13577312604387052888081),(718,1032515441575152628214060523546),(719,1058442131310518414),(720,1035913683047817277),(721,3547409),(722,981897974974726225),(723,113812742340767),(724,13893066928),(726,279803768724232379098615513114),(727,309519165923789306921090285597),(728,1441947),(729,8966113033551817031834),(730,153824247165813226898073070772647151149090),(731,123615100291544634567647238),(732,128108541313191),(736,932341891634380959),(737,3547423),(739,1765473732937826358),(740,1837531326975754294),(741,3187015),(742,126458199785502),(743,871610736541905742518072639502),(745,3219811),(746,15503646769),(748,8486340029207381065789),(749,57491443542417847953778846112267059206),(750,8486484176285388226592),(751,6973711533059362496566),(752,4317051569788667977746),(753,1058466323049865370),(754,12987070831177367224352),(755,2842945),(756,3416379),(759,3121467),(760,3350845),(761,118211460325577),(764,19647258443769185967489047),(767,3547457),(768,3219787),(769,12765583798204147130397),(770,14647165200672710262850),(771,86742825904327642453377050),(772,995409330659524750),(773,15052993570294320398402),(774,264946977058590268120166260767),(775,128657223237738),(776,117570471193471488694116358),(777,11585118278274758623261),(778,129206576603281),(779,102266997989527),(781,37783211994004011390222362),(782,555396320233986056471815510634630555992130),(783,3023183),(785,3481935),(786,3514703),(788,856725237389422652494229135419),(792,3449175),(793,129206173704365),(794,11621863147636018077725),(797,3514715),(799,1044962122311065775),(800,11806208973589243494429),(803,8412701700842472407194),(805,120410617757883),(806,34156139261156903793066016),(808,794828235425369800535599185946),(809,123315045737123898500644930),(811,100953829121806994521063503),(812,3383655),(815,103916332564659),(816,1441204661343617056),(817,3416427),(819,133605831139541),(822,1058448728514674830),(823,133605831188693),(825,968370137823649937),(827,3481963),(828,10551893412126692392977),(829,134705946517685),(831,9003105598140916899991),(832,35365286459720864111280180),(833,8966176092743230144678),(834,24181431311140196295327758),(835,109412398870107956041179215),(836,8117288054694580748433),(837,12987016787981905428497),(838,8929215044004330725581),(839,4612172457219889520669),(840,309519165813032273038830600224),(842,127008761110697),(843,12987016787981637378080),(847,15839617250),(851,111225787599529899735916561),(856,118209782366361),(857,1058471271926030543),(860,810742502202146832),(863,8043600154838469697559),(864,123314123386405015691821122),(874,126458468417626),(880,123314603015258981840576578),(884,34155991763780352463994912),(900,12986944724889504055321),(906,1040455770481967273),(909,309519165923766794971609792538),(910,15369224225),(916,34156139369260888915304480),(919,126457663111246),(922,52174511276858908223245567086349860904),(926,128658296979562),(928,1558361475654434842),(931,129207784562863),(934,120410416423054),(935,1040455771018879081),(936,102815948218510),(937,11141234737),(938,240188176272918688670088126495),(939,8966104026902922125513),(940,3732416480631746550397719739105311),(941,34156139337730741036646417),(942,14362239040),(944,932333094467453073),(949,15436791990),(954,15436529779),(957,8043618185727237677083),(962,539798078008857579082884579358),(970,34155069282443883503075345),(990,1026940025743589527),(992,282280555164973319511150526504),(1000,117657945636953),(1002,15436791932),(1003,8929061902373466005673),(1004,134706416533715),(1006,16242229462),(1007,128105655492774),(1008,15436791920),(1009,119857371389982),(1017,990894732963119137),(1024,85770296361021),(1031,13825605713),(1032,6493965560761608634401),(1037,12550627421),(1040,8929264581400738447502),(1042,16242229344),(1044,104576031409769848825667615),(1045,1094495120471548102),(1046,95667176218673),(1047,12322934001327489499206),(1048,125359158403281),(1049,113813011112078),(1050,3383583),(1051,309512515282083774287235506198),(1052,1053962167894270027),(1053,1040450275608510671),(1054,8117414156033902870561),(1055,579421832443497172223551340570),(1056,10551947470165694996502),(1057,986402131606118542),(1058,96718677547955176427749399),(1059,19647110820264355939139598),(1060,837722313356206107),(1061,103366643802269),(1062,1026940026482163865),(1063,12986944725439260139551),(1064,8486484160886587252763),(1065,133605830877365),(1066,8523382168583667310797),(1067,37781330205429360616488985),(1068,3383611),(1069,1035907085978312785),(1070,711647912471961630),(1071,113811198918822),(1072,8043428996612623147089),(1073,1058466873409683663),(1074,1059731987518848873676346228762),(1075,1094495670428688586),(1076,100953275899579284265820174),(1077,8412692695292820635790),(1078,129204361732241),(1079,1026937277300465809),(1080,1035945575932575886),(1082,1094478076094898346),(1083,11812520078),(1084,10551947470165694996494),(1085,86441775180659589822799886),(1086,10604380193),(1087,968374535870169230),(1088,85772107784216),(1089,118211393167510),(1090,113811198918825),(1091,102266998014131),(1092,37781330205425513064038426),(1094,309514328670813196232205615135),(1096,8523422700980246069390),(1097,19647258394216945615552526),(1098,3121505),(1100,127558852591799),(1101,86871082672158),(1102,1058472919918108847),(1103,309520072839559989372977274906),(1104,932341340871843994),(1105,114859759342597481028821024),(1106,1094503916765896861),(1107,3514721),(1108,13024441748162542534688),(1109,1445708812874547232),(1110,981897974974750798),(1111,3121473),(1112,3383643),(1113,2892123),(1114,37782473903561930608689177),(1115,2580767),(1116,15436529760),(1117,29319845686888028321480733),(1118,4612122915974116999197),(1119,1040449725382910154),(1120,874040981626041832441477595162),(1121,3023135),(1122,14362787904),(1123,117659959279646),(1124,4422075354212095461017783814717469),(1125,14362787964),(1126,1040432131183337622),(1127,2892119),(1128,3416445),(1129,113259362132049),(1130,14315123807345938333762),(1131,98967590600828),(1132,102265050898493),(1133,6899915550115629490349),(1134,309519165923712737481087778833),(1135,96218006151322),(1136,111229809408576032768532528),(1137,16309330098),(1138,37782916774043986778521632),(1139,12617998514),(1140,102816283885727),(1141,1589806406616612896),(1142,96217939001494),(1143,126035128898816856807784508),(1144,1062978718233223343),(1145,1032515443494037418418909970491),(1146,12214599767),(1147,1094504467595583658),(1148,3383631),(1149,29319845686895725909377038),(1150,1589814654229069838),(1151,3416411),(1152,6368939089060312379133258705018920),(1153,6641625099887354978334),(1154,13960339654),(1155,37782916774041237999403034),(1156,1044962120432017583),(1157,1040432130981970062),(1158,1040443126635159694),(1159,7896143326083057901743),(1160,85766269542459),(1161,1187983),(1162,4612122915974116933661),(1163,15200409883151800991773),(1164,129205234262170),(1165,981868287690743863),(1166,8707854109071897649292),(1167,3481969),(1168,819708464737247286),(1169,14631010397),(1170,11806479192865622130720),(1171,15772278959),(1172,14295900304),(1173,3383659),(1174,1094492921246458006),(1175,2974017),(1177,117661637206171),(1179,1445688469694595098),(1180,8117553798412234211511),(1181,13893189830),(1182,15772434639),(1183,129208053055695),(1184,1035941726299537583),(1185,15772434587),(1186,15772434607),(1187,1058448728581857422),(1188,103915594293390),(1189,96218677321870),(1190,96218408771726),(1191,114363102503057),(1192,1053962166686457949),(1193,11678122033),(1194,14020088508102268911676),(1195,1035946125889749142),(1196,972895730905194646),(1197,1094495120404332698),(1198,13577366650333239574576),(1199,1040449725315760270),(1200,13960339611),(1202,702630265642000443),(1203,96768768606367),(1205,8412710711340798976150),(1208,120410617782426),(1209,99517681959056),(1210,819748601811025974),(1211,129204361674894),(1212,64987400589598832329089183),(1214,3579078221848289452046),(1215,87971601793169),(1216,1094477526070509718),(1217,1094477526070542490),(1218,119311374598343),(1219,29319845722916825407553568),(1220,113812742299790),(1221,3023201),(1222,1094495120471548054),(1223,15680295474736128606282),(1224,1094498968963555482),(1225,103366643802266),(1226,10671571094),(1227,1094498968359362743),(1228,124807925784691),(1229,27808651491856696322809878),(1232,1292566082363932698),(1233,14765744338),(1235,1022612225890252600466699935773),(1236,13356005721448725102666),(1238,532377691032703401500782886926),(1239,127008023118031),(1240,122408351372412926619615298),(1241,29319698112917294823981078),(1242,29319698112917294823981070),(1243,10551803340134145040406),(1244,1040449725517127830),(1245,12765709902292852490266),(1246,127005875363889),(1247,29319845736440270149648410),(1248,936862535235395729),(1250,1058448728716075162),(1251,1099011914909311159),(1252,309514329630138468605683433504),(1253,932332544577454225),(1254,13577312604388663763017),(1255,1094503917571096746),(1256,15436529788),(1257,1589814654229102662),(1259,13577312604388730871887),(1260,8412701696994047139994),(1261,129206509420686),(1262,7453250304037310570638),(1265,128108541386920),(1267,73450656103665879947215002),(1268,14020088505352482938909),(1270,113810125045910),(1271,122407096840658888262115334),(1272,113813011087519),(1274,4612203982417885093917),(1276,129205167079578),(1279,11806208973589042167833),(1280,8560329705974331457736),(1281,13356465095208189386826),(1282,1040449725382910150),(1283,113808983597131),(1284,133605831123154),(1285,8486475169637500305608),(1286,1058459725644292241),(1287,1044962122311327951),(1288,133604757135541),(1290,1562802403186180128),(1292,11806479192865622065184),(1293,123616834470152191827386402),(1295,13960339627),(1296,102816485294234),(1302,29319698112943135964528654),(1305,133603280773303),(1306,824254950418817166),(1309,282280554205729115229634494482),(1310,129758144454826),(1311,1058449279075868826),(1312,113813011087535),(1313,4612208486017445355549),(1314,309519165923766794971811274812),(1315,34156139369260889183739936),(1316,34156139369251542462447686),(1317,119861331804371),(1319,104576695564622343550132250),(1322,981863890114289680),(1323,1035927981598785678),(1326,13577366650333239771216),(1327,309517351944682983435171766286),(1329,12214255646),(1332,544757697290793403921059741836),(1337,972895731106177177),(1338,1589821252104241226),(1339,2744641),(1342,118761684885575),(1343,29319845736440270149992480),(1344,8929206035155875692742),(1345,1558361475721682970),(1347,133605830910133),(1348,127008761372873),(1350,10551947455322220896270),(1351,1094504467595583690),(1352,1040450275608436886),(1353,972895730301067417),(1355,129207382007967),(1356,129207382007965),(1357,86871888756769),(1358,120960977551517),(1359,827043686533867342118183862342),(1360,133605428519127),(1363,8966144560948835467414),(1365,37783211944482009621430304),(1368,103915862761628),(1370,8412701699742960402574),(1371,1094498968359354550),(1372,1089973926376063130),(1373,29319845686869884500394006),(1376,777500098112323837167787278395),(1377,100617260572822),(1379,1094498968963571890),(1382,1094498968963571893),(1383,8966135553749580988598),(1384,1026942225773822109),(1385,827009236169938983353821290570),(1388,1089973926376104090),(1389,454634856505781752285016908601761049657410),(1390,1089973376687325334),(1391,1094492919233421465),(1392,37782916796570231252451357),(1394,129758144315579),(1395,125358889951436),(1396,127008023060630),(1397,1040432681274695830),(1399,125358889861273),(1400,968388282986971311),(1403,15906611372),(1404,1040455773166624934),(1406,601708682971479263127449272524),(1407,8523413693780991590574),(1408,584374197137547170308611612812),(1409,125908511481958),(1410,114363102503054),(1411,9003047054645235482792),(1412,1067464173972308110),(1414,1089991520709894331),(1417,13577312602188029493265),(1419,2435231450700189941766),(1421,7600896314770914394139),(1422,12987070831177165439005),(1423,119861130215514),(1425,134154445988024),(1426,8634058124475004092475),(1428,837768498281513018),(1434,98967590600768),(1435,10671480896),(1436,1040455773099507878),(1437,1094503917638443174),(1438,102816753819818),(1439,101716571013289),(1440,121510666354899),(1441,842269349196808334),(1442,66196547657538609962229900),(1444,788221204926480526),(1445,111234162421339913628229664),(1446,12322906976431257542726),(1447,12322906976431257542670),(1449,37782510941182860168790047),(1450,1094495120404119727),(1452,7674566196924947480712),(1453,102816149790865),(1455,12416573609),(1456,990912328639144093),(1460,968374536943952026),(1461,11812593830),(1462,1053955570891857998),(1463,1058472916629209118),(1466,102816149790879),(1468,109412682432649),(1470,65288783476248604570755208),(1474,11843372707404541820988),(1475,309519165923789313519502458912),(1476,73448995856160252103032896),(1479,702614872478982169),(1480,11812593819),(1481,96218006151325),(1482,981870487184056384),(1485,1053967119656853683),(1488,1058472370632253582),(1489,1026941125456511118),(1490,8634098664021563957402),(1492,56826413423923039533088822),(1493,1058442681200779430),(1495,124806650757288),(1496,8412557571359201657000),(1498,1099011914909573335),(1499,309519165923789306371401580573),(1500,123615100178952994213257234),(1501,990912328102273181),(1502,1026919682966642856),(1503,129207314825403),(1504,1058467422024335530),(1505,68915671624569631903293594),(1506,842273747780321437),(1507,100066162270238),(1509,16242229312),(1510,1040432681274720431),(1511,126456052301854),(1512,1040418382992457758),(1514,8375664084311025746090),(1515,124806986391724),(1516,133605361377451),(1517,10551929462364255281166),(1520,981897975645864011),(1521,264946977058585753522872246294),(1522,96218407903275),(1528,98967590600800),(1529,1035926881885814886),(1532,11806208974138932191257),(1533,6863017558368784269427),(1534,128658296430698),(1535,101716973568151),(1540,10551974491763392094230),(1542,1414224295265525786),(1544,129207784399023),(1546,711652310518341665),(1547,127005875372207),(1548,126456052252696),(1552,73450766716523544792621120),(1553,927827291655610446),(1556,14020579451587936239676),(1557,8154384211972057055372),(1559,981886981669904411),(1560,990912328639266973),(1562,584374197026853189020225249420),(1563,15435980912),(1565,133056343687246),(1566,1058459723429658766),(1567,1040450275608486038),(1568,69823878775441777262977166),(1569,119310837670039),(1573,128658297241706),(1577,126458199769116),(1580,968374535937319057),(1581,8523422700980246143126),(1584,11584825526706189361181),(1585,11585118260681968443421),(1586,279806791223248854758038175773),(1589,114363102445713),(1593,96218006151318),(1594,37783211944481459865616416),(1595,6752314571529672384654),(1597,6752224488540732620824),(1599,113260301500449),(1600,1035914782559707169),(1601,62871558931738411075223692),(1602,66497856869826268782346380),(1603,824246153520562329),(1604,8929260079450915717270),(1605,11812552846),(1606,1532075),(1607,12550815898),(1608,126458200187035),(1614,120410416078998),(1616,544757697290793402271590973580),(1617,8117553800062038524103),(1618,36225235722844402671085378305479933969),(1619,777488611213829415970521333810),(1620,990912328639266987),(1624,972895731106586825),(1626,6862837375893064073265),(1629,127005875323022),(1630,11409670193),(1633,1032512722968162813316231036954),(1634,10738720922),(1636,12765561280206010277919),(1638,27808651527885493341773846),(1642,128653464518689),(1648,859185701154617269142688104474),(1649,859185698018648258062359674903),(1650,10671595553),(1651,1302671),(1653,1035927980054683681),(1656,1562802403186245712),(1659,14832845001),(1660,100615985537177),(1662,119857371365409),(1665,15348200029416728420384),(1666,15503646887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457767 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3a005c18d12e5 0x24dc49240319282 0x1c8c46e870e8073 0x14c41fc85e081a7) (w 0x1de428489550af2 0x216446882af00fa 0x41616685f50bee 0x4a650c82250ef1)) (q (w 0x17d40944105820a 0x416082812d106a 0x41430385f90259 0x25140074105859a) (w 0x5be2b484b48253 0x7b635e82250f4d 0xe211bc2cd0c0d 0x8dc420827704ea))) (q (q (w 0x10c41864039859a 0x30642228a728507 0x15840a5815b0e3e 0xaa613785630106) (w 0x176415dc8f30c89 0x10f41ef8a0a8663 0x32c45054349860a 0x836166820c896b)) (q (w 0x11c424483310929 0x2b9c1b2881d10ce 0x1f2c1dc8807085e 0x2adc25583f50ac2) (w 0x157400382a707c6 0xcc613785630106 0x282c18188a50921 0x2adc25583310a2e)))) (q (q (q (w 0x158c04183e3054e 0x1fec2ae800704de 0xe244b043318ac2 0x12ac18688630bc6) (w 0xf8c4038ab70eae 0xaa415d8b1c892b 0x219c56886ff0bb2 0x1104573835f103a)) (q (w 0xa9c1988495085e 0x158c04183e3100e 0x1fec2ae800704de 0xdac43142a98ac2) (w 0x26342a384ab0c2e 0x10f42a983490cce 0xf8c15382a9060a 0x157400385630106))) (q (q (w 0x17fc10687a48553 0x148435d42bb8c9e 0x32046758169015e 0x158c04187fb0f4a) (w 0x2402198c56104de 0x228c4aa822304e2 0xfd416689c905de 0x1b5423b8561100a)) (q (w 0x23443d2826f0552 0x193c32285ff0b2a 0x11dc19883cf06d7 0xfd440e87fb0772) (w 0xaa42b087cb0daa 0x33ac3fd433184de 0x158c04184450ac2 0x2114420449584de))))) (q (q (q (q (w 0x3c41aa82370bee 0x1574003871f1902 0xb3413782a90daa 0x16162b0881d0f4a) (w 0x15d22d5c0f513d9 0x221c2cb818d094a 0x2adc2a283d3048e 0xfd439e84ab0a12)) (q (w 0xa9c19887fb08ee 0x157400382a90daa 0x207413787a5059a 0x63413c44a58ac2) (w 0x216a0c6c247110e 0x1bfc29180e11396 0x22c44d3891f08b2 0xfd42be86930d32))) (q (q (w 0x1fec2c286d508ee 0x157400382a90662 0x207413787a5059a 0x16421842798ac2) (w 0xac4f64523884a 0x9e428385030a46 0x136c1d284e9061a 0x158440387fb0b0a)) (q (w 0x151c1ef83d3094a 0x20c1538331031a 0x1574003826f0ac6 0x5844d3891684f3) (w 0x16ac21289f0874b 0x15d414583a50dfe 0x11dc0c6854704f2 0xcc43fd85850daa)))) (q (q (q (w 0x157400382a70552 0x1e9416685630106 0xdbc2b0881d04de 0x30620c6c331094a) (w 0x111424a84970576 0x1fec23b818d085e 0xaa436a85630106 0x6362b0881d04de)) (q (w 0xc3213cc0591609 0x1fec2c282790be6 0x158440385630106 0x1c0c685530662) (w 0xf4c66442798aba 0xdac24c42bb9162 0x9e43fd8477075e 0x207413782a90daa))) (q (q (w 0x5a43d242a98ac2 0x21bc3fd84570552 0xcc42b0880704f2 0x1c137818d0aa6) (w 0x3ac362418d8aba 0x9c448d8291055e 0x193c2ff859505de 0x248c59284971222)) (q (w 0x20c222842f01d7 0x157400384a90ac6 0x1646204279831a 0x40c4b842a98972) (w 0x197c642433187c6 0x15a42a3436b848e 0xf407a836b0842 0x2b9c198827901e6)))))) (q (q (q (q (q (w 0x63421e82a90972 0x158c041855d000e 0x265224ac26f054e 0xcc413c84a581ea) (w 0x10f415484b915ce 0x1c2b18083031a 0x1b0a13cc4950aba 0x24941798827044a)) (q (w 0x1b7446e86a0892b 0x125414886df0dc6 0x26ec15583ba892b 0x1e6c3cf850906ae) (w 0x12543d487ad0f4e 0x190c2ff88b11256 0x634407849b0c9e 0x2c0c02e8c408557))) (q (q (w 0x5bc20f83d6892b 0x3ac25182aa82df 0x1584567849502de 0x634153855d000e) (w 0x20c21e8445085e 0x3c13c826f0ac6 0x1adc46e87a081d7 0x1be42518279901e)) (q (w 0x2f84401830b0d1e 0x2b3c3f3800f092a 0xa9c2ae80070ac2 0x1ff43ff843d031a) (w 0x3ac13785630106 0xaa413c87fe8557 0x200c15587fd087a 0x3ac2b18083031a)))) (q (q (q (w 0x142434786f90946 0xaa45f087ff1006 0xcc43f387fd087a 0x6343fc8ae70556) (w 0x20c075855d000e 0x12a40b740eb8ac6 0x1c2b1808301d6 0x2512075c18d0aba)) (q (w 0x237435b416f8952 0x248c2518279901e 0x1f9c3ff87c5148a 0xc8c21842a9859a) (w 0x1ff43d0830d0552 0xa0a154c7f91006 0x1ad2141c3231606 0x23742d786f70946))) (q (q (w 0xb340c683b90776 0x7241f889248557 0x88c65e85ff0b2a 0x30a4472869d043e) (w 0x142415587c7115a 0x1574003818d02de 0x19cc46942ab859a 0x190c10684990dbe)) (q (w 0x115431e88b10bfe 0x1fc43e7847706ae 0x8362b180830556 0x11dc1ab8a75079d) (w 0x8343d4879b0f3e 0x10942b384d2841b 0x3d41b581410a8a 0xc346328003007a))))) (q (q (q (q (w 0x1f4c41388150fea 0x2adc1e982a9041a 0x15c14180f302de 0x2b3c2b08a890cce) (w 0x158c04182a7031a 0x5062ae800704de 0x259c0b686030e01 0x190c10e81ed1162)) (q (w 0x1e9c1dc83cf1392 0x207c41189510fde 0xaa414181410f9a 0x2a240b7856100ae) (w 0xf4c333818d159e 0x20c2ae8007156e 0x506153826f0ac6 0x7b641d83df0505))) (q (q (w 0xf32106c67f0ae9 0xc340cb83950452 0x146c10685530aaa 0x74c017802101e6) (w 0x132c5b5821b17b2 0x109c41d832109a2 0x2d22155c4b90852 0xcc602b84d1084a)) (q (w 0x269c468849d0fe9 0xb2c32085f50bee 0x48c4918003164a 0xbc01089790b66) (w 0xa2c1f182090056 0xa94133826509ae 0x2d7c198842b015e 0x15c155853b0aea)))) (q (q (q (w 0x6340a082a702de 0x1c13785630106 0x2322104c0eb0aba 0x2c941548911074a) (w 0x1a40328af1069a 0x87414583df07a6 0x128c00183e31246 0x6441048217045a)) (q (w 0xcc421580af054a 0xaac29d857516be 0x5040b782a700ae 0x1574003818d01d6) (w 0x19613785630106 0x2c94488865105d5 0x19406285a701c2 0x87411684a31246))) (q (q (w 0xa940c88209042e 0xf4c2ba828b16be 0x10ac057853b07c6 0x5bc02b82ab0662) (w 0x3ac0c68141054e 0x158c041855d000e 0x30d409e406584de 0xbc010851b045a)) (q (w 0x86c07981d30056 0x13340f6830d16d6 0xcc4032811909ca 0x15c15583e307be) (w 0x15840b781410972 0x1c075818d054e 0x1962b180830aba 0x1842062c61f1625))))))) (q (q (q (q (q (q (w 0x10e098812d0086 0x11a41a7847111f5 0x161c23240eb88de 0x1a1441a834f0c86) (w 0x3ae07580e1025e 0x50604782a104d9 0x2baa0b7c25d1199 0xbc1d64209815a)) (q (w 0x186030803a842f 0x99e50c85e71375 0x2f3415e81fd17a9 0x2ec2150c1a30426) (w 0x84c3d181c111b6 0x68c0d081df0346 0x271415089428553 0x8b2150c1df0552))) (q (q (w 0x2cfc0d182130c66 0x242c014804d179a 0x80447b42a983c2 0x305c0e18bbd166a) (w 0x68c3d18b3b0482 0x68c0d842ab8552 0xbac0c8824a85d7 0xa8415580110552)) (q (w 0x305a125c749182e 0x1e7a150c7490416 0x9f423783b906fa 0x109438787ad0f42) (w 0x1e6c59c887f0162 0xaa604c82d50346 0x1ea41548af90eb9 0x68c12584af000e)))) (q (q (q (w 0xac0178add0e92 0x1d240d1877f0542 0xad415c89928543 0x2daa150c7490542) (w 0x68c3d18299177a 0x12bc1508bcd038a 0xd6a0e2c7490496 0x1e6c35680c5818a)) (q (w 0x136c3d4805b009a 0x12bc16a830f0c7e 0x87448580410496 0x1d240d181c50426) (w 0xa8602d8748838b 0x2f6a154cc170e91 0x1e7c415879d10fa 0xc3c2e188f9169e))) (q (q (w 0x2c4c062867d0ce2 0xef438784db0ae6 0x1eb2062c6ad0f52 0xd6c47c867112ba) (w 0x8740628909061e 0x71402b824b0f4e 0x1e6c3d483bd0e92 0x31615486ad0542)) (q (w 0x189c2e1887d0cf1 0x1e6c1de870f0cae 0x82c57580990f52 0xa8402b80c5182e) (w 0x1e72105c7490d5a 0x256c1ad848f0826 0x20d43cf86230c86 0x9a433c8c210b7e))))) (q (q (q (q (w 0x82c59a87a110fa 0x90404c80250052 0x1ea40628bcd15d6 0xa843cd80570e1e) (w 0x31635681c50e92 0x82e1cb8c430ae9 0x1eb421785090eb5 0x1ab43d0815f0aea)) (q (w 0x14f4105879b02bf 0x70c0e08909179a 0x1ea411684d50372 0x7dc0e2824b0f4e) (w 0x31410c821d1216 0x1e6a062c7490346 0x6e45c4420b808a 0x86448581c5119a))) (q (q (w 0x2612150c7490346 0x14f42a0820d02be 0x70408c87a9179a 0xa8411684d50386) (w 0x71412587a703ba 0x86410e890b03ee 0x1d240d180c50082 0x1c3c191820a82bf)) (q (w 0x6e40e180b31212 0x8b40d180410432 0x242c10c81f702be 0x68c35680c50082) (w 0xa645e640c58e92 0x89c1148b350482 0x2dac06281c50e92 0x3a062c7490346)))) (q (q (q (w 0x19e20afc21d03ce 0x23520dcc04510d2 0x11520e1c47308ea 0x71631088ff0822) (w 0x50c60a8b930d91 0x2702105c6d91102 0xa86437830d063a 0x12242438ae715f9)) (q (w 0xaae56380068553 0x1a15ac20b0d9d 0x1143b442b986aa 0x152400342eb8d52) (w 0xd361a78a408663 0x2f3460b82411205 0x1c340b180d286ab 0x1b1c38787270d4a))) (q (q (w 0x1ad465287f081a7 0x5363cf87f5029a 0x58e07882cd055d 0x27721adc2dd175d) (w 0x52c2d7436b809a 0xdb45688c308297 0xad4339871e877b 0x1bfc2d7815b0296)) (q (w 0x20744938817077a 0x21bc1ee864b0f1e 0x21c41d48833075e 0xdb402788070ff6) (w 0x1a0adc00f1032 0xf8c00343bd91ee 0x906120800687c7 0x1a121c243000d)))))) (q (q (q (q (q (w 0x151400343f18aaa 0x104e2a180068823 0x1a20fc547000d 0x14ac25744878952) (w 0x125629e8006891f 0x1a254c541000d 0x14ac1f444af8a76 0xf7e1ef800687d3)) (q (w 0xfaa1f0c3e1000d 0x91400343eb8a56 0x134e2a98006848b 0x1a258c52b0961) (w 0x14ac25644d592b6 0x13a64cb8006895b 0x1a291c991000d 0x2844003453b9302))) (q (q (w 0x15062958a808a7b 0x1a2a1c66f000d 0x112400345458cce 0x151e54780068893) (w 0x1a2a4c82b000d 0xcec00345539582 0x15563ab80068677 0x1a2b3cacf000d)) (q (w 0x14ac56e4573959a 0x161e54380068b0b 0x1a2cbc52b15b1 0x271c00345ab976a) (w 0x176643a80068b8b 0x1a188c311000d 0x2f6400345e1956e 0x114e22980068be7)))) (q (q (q (w 0x1a2fcc98d000d 0x2a9c0034345868a 0x185e42980068c0f 0x1a29bc537000d) (w 0x2b7c003461f939e 0x18be29587dc8c57 0x1f5a31bc52b1875 0x14ac5e546418a56)) (q (w 0x197e2958c888ca3 0x2c32333cb55000d 0x3cc003466f8a56 0x19e6433800681e7) (w 0x1a33fca33000d 0x2bf4003469993ce 0x1af64c180068d43 0x6da008c52b0021))) (q (q (w 0x14ac12441b78a56 0x1a36295868c8493 0x1a362c52b1049 0x167400340cb8196) (w 0x1b1e2958ab88b3b 0x1a0d3c52b034d 0x7e400341fb83f6 0x1b26295882083f3)) (q (w 0x1f6236ec8e3000d 0x2824003452b8a56 0x145e28b80068dcb 0x1a2d9c5b3000d) (w 0xdd400346e7914a 0x1bce550800686eb 0x1a1d2c3a5000d 0x834003434b8696))))) (q (q (q (q (w 0x7b60f68006841b 0x1a20bc417000d 0xd2400346f5925a 0x6b60d680068693) (w 0x1a341c683000d 0xd5400342a98552 0xd562af8082800f 0x200c18582cd05d9)) (q (w 0xcbc5a646fb8ffe 0x190c52388f90466 0x1ddc3be84990a12 0x1dbc3b4876d0ef2) (w 0x15642ae87670e56 0xcbe21785748467 0x128c5ba894b0459 0x15c08082c105be))) (q (q (w 0xb0c02b837703ba 0xdde08081dd0582 0x23b2309c6350c25 0x564001463581ea) (w 0x2e4c057888102b3 0x1c060a18c730286 0x1702382c5951819 0x1c9602e895f005e)) (q (w 0x16d23a4c5590f1d 0x59c10543c18782 0x16d659a8bf10417 0x15e23abc0470265) (w 0x2d6c354475b8a0e 0x1df448a821d044a 0x1de43b786eb085e 0x5f23aec00f0eca)))) (q (q (q (w 0x2344156821f12aa 0x153c29887790b2a 0x2aac0d7864f0c8a 0x120c45e8915163a) (w 0xb2c217877102c2 0x1df43ae87630dd6 0x20a156c7650ede 0x98415f475d8ab6)) (q (w 0xab407f811f012a 0xe1c573411f87fa 0x47c16e8095023a 0x1dcc5dd8b6107fa) (w 0x2b4208fc2ad01fe 0x1dcc3ae811f0882 0x47e3ae8445055a 0x2ea2130c4450eb9))) (q (q (w 0x3c3bc800b0d4e 0xafe3b2877d0d52 0xab415f803f01c5 0x2b9c2f28649123e) (w 0x10bc08f876d0efa 0x254a071c7730ede 0x8cc175805f11e2 0xfc45f86a9101e)) (q (w 0xcc1c38393071a 0x11dc15680e314d2 0x179432785a30eea 0x1df421e877315ce) (w 0x156c0418151085e 0x1dbc08f876d0d96 0x1de41a783f68067 0x31d42be852f14fe)))))))) (q (q (q (q (q (q (q (w 0x19144688477058a 0x2b94119405f8bca 0x22fc3bc87690772 0xcc418838f0706) (w 0x11dc3ba8ae700be 0x5442ad80830efa 0x47c3b682610d96 0x1c2c3b7842f0ee6)) (q (w 0x17e0fe82e08067 0x38e3b782550ec9 0x28fa08fc22f083d 0x141c47241518bbe) (w 0x20d447c81b88467 0x95614588468373 0x60215fc4871821 0x2e3c3d0418183a6))) (q (q (w 0x2b9a0acc2b502b2 0xad61f189710ee6 0x38c04589d30931 0x155418787690ede) (w 0x11c41a782b50a92 0x11a426a8971061a 0x1dcc25583e30a46 0x159c08384688117)) (q (w 0x2efc04542b587c6 0xf8c4b88ae70d42 0x4b2045c7730ace 0x41c2b342e18132) (w 0xbac2a1808a85d7 0x152c08f408b856a 0x1d8c1698aab055e 0x384083877d01c6)))) (q (q (q (w 0x2b4427086eb0b66 0x193c2ca847107c6 0x1dcc379876f0d2e 0x47e071842f0ed2) (w 0xcfc221807b0169 0xf8c379811f0606 0xdb408fc7790ee6 0xad44b084d4856b)) (q (w 0x47c37987731062 0xebc55d870a823f 0x178c07089610206 0x38c41d84ab0ede) (w 0x1bcc238808b07c6 0xad608f85f90132 0x16ec46889e90ef9 0x1bac28189b70a0e))) (q (q (w 0x1b9c2f987630e16 0x38c2318bbf0206 0x17e404c86f308e2 0x1352175c3e3023e) (w 0x1de2175c2eb06e2 0x15ec34d88a7079e 0xad43b4847101c6 0x2b4437582d30ede)) (q (w 0x22c25583210efa 0x1bcc3b9811f0a92 0x8bc03b8a62856b 0x1d8c15a854b083e) (w 0xf8c3b3872b0ee2 0x1df43b78ad10dd6 0x152404584ab0642 0xbac3798773023e))))) (q (q (q (q (w 0x17cc0148974856b 0x12ac26882b50c96 0x152404583e305d6 0xa2c492408b823e) (w 0x156c5738082823f 0x8745ad42b58ee6 0x247c1dc877712ba 0x1da43bc86970c92)) (q (w 0x3ec0a842d381c6 0x23e416981df0cae 0x1de41dc86970c86 0x1df407187690eea) (w 0x154620877482a3 0x10bc225817702a2 0xc0c3b782ad0ee6 0x9843a282b50612))) (q (q (w 0x14e40e740338066 0x175c4908cc90026 0x26c2ca88b10b16 0x1a5c4d9864f0c86) (w 0x1da402387790772 0x1d9c39580411882 0x3c4184877301c6 0x1d7422286cb0eea)) (q (w 0xad438580330ec6 0x31020a8c42f0ede 0xf143b486a900aa 0x5444da87790772) (w 0x38c21780f10eea 0xad4184876f0ee6 0xcc3b1870b0e8a 0x215406041518eba)))) (q (q (q (w 0x28643b241cf875e 0x1d6c1ca426181c6 0x1ddc48083650a62 0xd3c65142d38ee2) (w 0x142424788ef07ae 0x1aa401f82d309da 0x27fc1668223044a 0x1b2c3be82610eca)) (q (w 0x16541568489088a 0x17fc3bc864511a2 0x1d740e7849b0c9e 0x1dbc21780e3056a) (w 0x1d8c0a8876d0eea 0x3f432340338066 0xc0c3b980330702 0x5443b682b5055a))) (q (q (w 0x6fc0cb403380f6 0xa7414c8196807f 0x25943d64151860e 0xddc00741bf91b2) (w 0x986450800e839f 0x63c0c9855917e5 0x15743b9863f032a 0x1b72156c4bb0972)) (q (w 0x1ae215ac195048e 0x5a438e85b50ce6 0x64c0ca818f166a 0x124c00741698ff2) (w 0xcba169c1930972 0x229c49284970516 0x255434e869b0bfe 0x16ac3f5847702d2)))))) (q (q (q (q (q (w 0x12e45f9855f0fb6 0x20343fc84bb097e 0x63c59a88d7059a 0x20243c68193032a) (w 0xad20b4c2ad05a6 0x12e415681690c7e 0x1bf20b4c00f0976 0xeec16282d91096)) (q (w 0x283c3f587c911ae 0x15843ed88070b56 0x20242e287730ac6 0x12e40078037055a) (w 0x2cd425e84bb097e 0x1fe40c98195031e 0x21f201bc169101a 0x19bc1f54169809e))) (q (q (w 0x24a20c7c3970196 0xc14487829f000e 0x3c2e683eb07ca 0x1c1448550800f) (w 0xdc2e6805b1216 0x24ea003c00f016e 0x3414364419386da 0x1c7c4d783d1009e)) (q (w 0xc1418483df0ab2 0x29d424c4195800e 0xdc4378c6a855b 0xad442e80d2856b) (w 0xb41f487210d7a 0x1c641b6836f005e 0x1c21281950162 0x1e00384251276)))) (q (q (q (w 0x656027886f074d 0xad642080f107cd 0xf7c30b848b0249 0x18f42e185770ab2) (w 0x5dc29942d390fa 0xbae1e9845d01ce 0xad417582d30f1d 0x532169c87d07a6)) (q (w 0x1fbc3f685590196 0x5361d780b1072e 0x15644a48617032d 0x21f415a82d30f1e) (w 0x15d2169c03707a6 0x53416980cb0a56 0x22144f180230862 0x86c13f84ab0756))) (q (q (w 0xdb41b7802f1216 0xd3c058800f0842 0xe5c04c80071276 0x137a0a6c93b0052) (w 0xbc0a6804f04fe 0x16e42ba42d39276 0x100421084df1976 0xb4c1d5886f0792)) (q (w 0x24ec017814d009e 0xb408e414d806e 0xa0429b42d38046 0xfac485821b0956) (w 0xa4017836f029a 0x6520a6c93b001e 0x64c0a64195806e 0xdb42858ab4829b))))) (q (q (q (q (w 0xdb449c803708c2 0x1a220c9c14d084a 0x32c2bb417182e2 0xe5c09680e102e2) (w 0xc1e1cb80ca85d7 0x1e1c11788d9055d 0x132c22c85370f3e 0x39c14f85751246)) (q (w 0xc1e183893302e2 0xc1a1c1c93302e1 0xca4200840307a6 0x2d041f583e5060a) (w 0xac65d43079496 0xbac1f98171070f 0x100c183863d0b86 0xf941828329009e))) (q (q (w 0xfca183cb4107d6 0x17b42c982eb0706 0xfac2018b41060e 0x243c00742eb87ca) (w 0xf9417583051252 0x2dc00380990326 0x1dfa003c14d084a 0x2ea0a6c1bf11b2)) (q (w 0x142c4ed4193800e 0x1e220dfc193084a 0x1dd2175c499199a 0x109449d430795f2) (w 0x2f3a194c36d0326 0xb0c3c24383800e 0xd1c50784a910fa 0x257c141802f005a)))) (q (q (q (w 0x21bc1d784c10e32 0xca4285803707be 0x64c1c18425140a 0x1e5a141c007178e) (w 0x1d8a1c1c7f5056a 0xe4e2ae876d056a 0x6ae2cb8aff0355 0x5c40d583f30725)) (q (w 0x13c1d6834f005a 0x26405a89051252 0x123c141800707a6 0x15041ff8403037e) (w 0xca40c98421084a 0x50c16983f28357 0x64c0d583068727 0x6ae00381bf091e))) (q (q (w 0x283c183c4a90585 0xeb40f6802f068e 0x2bfa1d3ca050982 0xe9c02d8027060e) (w 0xc1c0128988860f 0x10940d584210062 0x1b52183c0070326 0x3a1d3c2b3199a)) (q (w 0x22c422a834d869a 0x1622175c2eb0c86 0x10c0d98221059e 0x234452e895d12aa) (w 0x191461785c3123e 0x126455d864f0c92 0x1f9c35a87870fe2 0x1ecc39b87e90fde))))))) (q (q (q (q (q (q (w 0x28141d7886f05d6 0xdc1ef83d3074e 0x295446e879e8087 0x1fc4502886f0fea) (w 0x1fbc3f387870daa 0x6ac183804307be 0x10940df83290506 0xdc04c80070326)) (q (w 0x8861a682b48367 0x8843c484770f2d 0xc1c02183d30366 0x6fc19482830356) (w 0x2640038193084a 0x1dbc23b89d08367 0x26bc15986d5031a 0xc1c02181b3075e))) (q (q (w 0x6fc19482830356 0x2640038193084a 0xf7c437887c8087 0xdc02181930356) (w 0x8c641830c8367 0x656027819506c6 0x6ac1ef81b310fa 0x50c05a8193084a)) (q (w 0x1e01b80070086 0x10e01b886f0329 0x7920c9c18d0565 0x170410c81810346) (w 0x2e8c1f2419580ba 0xd4c48741ab806e 0x6540d583050612 0x96c0c78289027a)))) (q (q (q (w 0x17600380b300ba 0x1ea43bf85af0f59 0x1bbc09ec7a10f4e 0x126c467841c831f) (w 0x17602e800e832b 0x280c54441ab91ea 0xf7c3fd830d1006 0x17d4495855d0ac2)) (q (w 0x1dba0d9c037096e 0x6cc3ff41bf8aba 0xdbc1b1802f0ffa 0x1b6414881ab0106) (w 0x174003876f0f42 0x158c04141ab869e 0x1c941a988de8367 0x7965078aff068e))) (q (q (w 0x252c00582a51645 0x7b4150800f0e4a 0x79424784af07be 0xdc02c84c1135e) (w 0x25744c5808c83cb 0x115c41689d1011b 0xeac01b83af10de 0xfd43ba83df14ae)) (q (w 0xbc0f2873d0daa 0xdb41b7802d06c6 0x1c210842500b2 0x17405c81ab00ba) (w 0x20c2b1807a8357 0x6ac057805d03cb 0x10940f241ab800e 0x6ac4f8805d000e))))) (q (q (q (q (w 0x10942d341ab800e 0x6ac0a1805d0172 0x2bc0d940b9800e 0x6ac07180070172) (w 0xf14046400780ba 0x108c21f886a80bb 0xdf43be408d806e 0x38c3b7876d0ec6)) (q (w 0xfa407940b98e16 0xf461581208357 0xc2424481aa807b 0x7b601b830c83cb) (w 0x25aa110c0371099 0xdc435425b806e 0x65e01b81968507 0x2b42144c03715cd))) (q (q (w 0xdc57742a1806e 0xb3e01b8890854b 0x2ec2175c0371569 0xdc5e14307806e) (w 0xca601b833e861b 0x316a19fc0370c0d 0xdc4ec4347806e 0xd4e01b8698869b)) (q (w 0x30a1d3c0370d41 0xdc0aa40c3806e 0x3a601b80e882ab 0x21ba1d5c0371779) (w 0xdc35943c9806e 0xf9e01b841887cb 0xc7a1f5c0370f79 0xdc1a5431f806e)))) (q (q (q (w 0xaa601b82a88697 0xfa05ec0370179 0x23c08d4037806e 0x1c3c44d82f0807f) (w 0x20ec0038c3e87ef 0x101a200c28907fb 0x1d2a201c2f905ee 0xbdc11f437786ee)) (q (w 0x26455d423f85f2 0x147c388425b84b6 0xbe417b840308ba 0x1c440ab87b4880f) (w 0xdb417544198f32 0xc8c24383d68843 0x26a43d787b907fa 0x18e43118677105e))) (q (q (w 0xbdc17a87bf047e 0x1ec42ae87bb05f6 0xf5e2b087b70ac6 0xafe24382bf0acd) (w 0xff402a88430511 0x20bc35387af0d5e 0x19a449586250ce2 0x1e6415f87b91352)) (q (w 0xbd41eb87b30f7e 0x1eec13782fb05ee 0x1edc2b187b10aba 0xafe3da874b0ac2) (w 0x321a1ebc48707c9 0x1bc4368876118f6 0x5840b384190d5e 0x19c404086a70286)))))) (q (q (q (q (q (w 0x26a4335892b0bfe 0x1e6417d82f7059a 0x1efc3dd82bf0ece 0x32c3c083d70f72) (w 0x1ed415f87670f5e 0x59e3d8855f0f6e 0xbec1ebc9a90f7d 0x1ed441786210cc6)) (q (w 0x1b9220cc2f505ee 0xdc40dd442387c2 0x121c34a86170377 0x59c20c87b9087f) (w 0x1d9c3d8855f0f6e 0x6ea0b3c7bb057e 0xf8c29e84870d2a 0x1bc20ddc2bf0ece))) (q (q (w 0x1b9c38887811812 0x255c04c80b3082e 0xafc3b383e30f6a 0xf5e1eb87b8882f) (w 0xe5c0b382fb082e 0x188433186270b86 0x1eec17b87b5105e 0x6ec1eb441785ea)) (q (w 0x198c0b382fb082e 0xbdc3da882f0c42 0x96a0ddc2f50f76 0x1d2a12dc471075e) (w 0x1c441f9825b098e 0x384081801f01fa 0x1ebc1b689a309aa 0x1ed40b383e30376)))) (q (q (q (w 0x6ee23889a282cf 0x96e17c82f70559 0xab611f847719e1 0x1ed41dc820b0869) (w 0x1eec3cc82f705ea 0x11dc12d44178da2 0x1ed43df83b90416 0x1ecc3cc86b10196)) (q (w 0x1d9c12287bb02ce 0x714156420b857e 0x1efc41783b908ee 0xbdc17a80cb0f6a) (w 0x1d9c3dd81670f66 0x71610587b1057e 0x65a105c4870e8d 0x185c02d890b03a6))) (q (q (w 0x96e15f87670d2a 0x125420e8037065d 0x2f3431880990482 0x13e45eb866515d6) (w 0x16c48581c903a6 0xbe417d82f705ea 0xafc3b3855f0f6e 0x1edc10587b904b6)) (q (w 0x1ebc3a587b10abe 0x18ec08b86f08417 0x101c31a80e10286 0x1e640598b69027e) (w 0x59c3d981c50f02 0xafc3b3820b0f5e 0xbec17b83d6822f 0x18e433b89270f76))))) (q (q (q (q (w 0x1e0408b87110806 0x1ebc0b387b3038a 0x1ebc3a5805b0e96 0x82e10b890a822f) (w 0x18e4311882f0f69 0x1ecc17b82f50806 0x45c0e2878102ce 0x2b409b42178f76)) (q (w 0x21fc3d8841702d6 0x117430180e10de2 0x1ed4417862111fe 0x1e0417c82f705ea) (w 0x45c0b387b3038a 0x1d9c10b87110f76 0x8fc3df4137857e 0xe8c31088ff0f6a))) (q (q (w 0x1ecc08b81370082 0x45e17b82f502ce 0xafc3b38b690e95 0x156c3d8413781ea) (w 0x45a09bc117026e 0x29dc04041678ab6 0x1e0416587bb105e 0xbdc17a87af06ee)) (q (w 0x1bc40b085590f6e 0xafc3b38799026e 0x1edc1a381170f6a 0x1ec405981170ab2) (w 0x4de15f876702ce 0x1eda0b0c2cb18c1 0x14a20b5c1170ab2 0x198c33884f917ca)))) (q (q (q (w 0x20bc1dc862111f2 0x1ec419187bb0f5e 0xbec17b82f50ab6 0x136c16a81a30f6a) (w 0x45c276848f0c7e 0x5ac3a582bf0ece 0x16c1d187ae838b 0xbd40f0890b0082)) (q (w 0x189c15f876705ee 0x7143dc816b0e96 0xbd441787ba842f 0xee4294423f85ee) (w 0xbcc12687bb00c6 0x8741d582f10592 0x19b410c87810022 0xbf439880411216))) (q (q (w 0x13043cc871102ae 0x85c2ff81c50f72 0x68c11f88f90ce2 0x4dc3da874b02d6) (w 0x8fe08b82bf0ece 0xbcc0cb821d1755 0x2bac145825d053a 0x8fc0988099119a)) (q (w 0x1e6409b871102ae 0xafc3b381a30f6a 0x7143dc816b0e96 0x8fe10b85c30bfe) (w 0x2bac14581110b09 0x4dc3888157022e 0x1d2c0d187b50f32 0x1ee415f876702d6))))))))) (q (q (q (q (q (q (q (q (w 0x44610b85ff038a 0x4c43d880410d91 0x1ebc088809902ce 0x68c10b85c3047e) (w 0x1c440ab81170e96 0xafc3b38799026e 0x3a088c16b0f6a 0x12444d14117841e)) (q (w 0x44404d8bb8826f 0x59e1ad83528137 0x65a0b5c3dd03d9 0x77c0e38b431442) (w 0x5b60b68c58838b 0x77e24583ff0651 0x2002107c9a10259 0x85e16288031096))) (q (q (w 0x2a4211fc85d0f09 0x10a2126c1ed0696 0x9361a5824d07be 0x121c12683910709) (w 0x96e31385ce849b 0x185212ec111062d 0x11141fe42ad8792 0x5260a487a8857f)) (q (w 0xbc417781af0e69 0x13ea165c5ff0b2a 0x52639187030292 0x58660488b702c1) (w 0xbd623b88ab1249 0xbde3c980c910ad 0x163217cc1110b15 0x44430242fb8222)))) (q (q (q (w 0xc5e08888d485fb 0xc02197c1110c15 0x4442c043018222 0xd2e0888680868f) (w 0x12121adc11115b5 0x4444f743778222 0xf5e08885b68747 0x26c21eec111162d)) (q (w 0x44432943ff8222 0x1de08880768807 0x5fa203c1110c39 0x444308417f8222) (w 0x6f608881bc882f 0x10ea01dc1110075 0x44436044198222 0x10d608886e0883b))) (q (q (w 0xf02024c1110091 0x4441da43c18222 0x7be08881ee876b 0x1820e1c1110385) (w 0x3ec35e40618222 0x64e13781928223 0x39a0a2c1270289 0x6ac5a040e7824e)) (q (w 0x43608680828357 0x26e20a2c1450afd 0x11ba0d3c3fd034e 0xdb40818c9d000e) (w 0x110e1f189328877 0x1d32210c50b0841 0x3a225c421004a 0x268c00f8389098e))))) (q (q (q (q (w 0x6a22bc4210886 0x5cc61e86090c66 0x12ac5d083290162 0xac22b81ed0a86) (w 0x268c225836d004a 0x10ec210844301fa 0x108401580251976 0x1aac57086a28037)) (q (w 0x1aec46e881c82e7 0x1d2461b855917fa 0x131c49383af0ca2 0xac00d800f1216) (w 0x56a00fc01f004a 0xac00d890b0ab2 0xfcc00f800f004a 0x44116401b8206))) (q (q (w 0x6e00d84208023 0xdb400fc05b05d5 0x6e007801b01fa 0x6c083801f001d) (w 0x15743b2401b86da 0x257c0158a56803f 0xbac00d805b06da 0x34a0adc05b06da)) (q (w 0x374051856d025a 0x17d42b4856b106a 0xc0a6813d05e2 0x91c20881751536) (w 0xe2400c868d0016 0xebc41981ed0792 0x41c07e80e10752 0x252c00d81030176)))) (q (q (q (w 0x13441f28b91043a 0x21c4520802b0436 0x661b6805b02b6 0x20d4051812d118d) (w 0x362069c2f10bea 0x53409e80d3054a 0xfec03380bd07e6 0xebc00c83091252)) (q (w 0x2ec08380e10752 0x3f4001801b0206 0x13441f28b91043a 0x21c4520802b0436) (w 0x661b6805b02b6 0x1d8c3be88dd0d51 0x6e3bc87770eca 0x1bac3be814b0edd))) (q (q (w 0xbaa05dc7770ec6 0x661b6805b0032 0x1de43b7868b0d51 0x1dd42b3876a81a7) (w 0x6600c800e81b3 0x11a209ec0990261 0x156440e414b87c6 0x1eb40ab880282b7)) (q (w 0x1044a3800e848f 0x91408542eb825e 0x42c17587268217 0x38417785f5106a) (w 0x114c35e82c503fa 0xcc2085c7ad03b2 0x251c25588390e82 0x23fc2fa82f1043a)))))) (q (q (q (q (q (w 0x942dd88350fea 0x1af4070812d09e6 0x2f3404c81dd058a 0x1eb412282850cfe) (w 0x20e43a041d9801e 0x1f940fd89570fea 0x284458853b119a 0xbbc12c85f50132)) (q (w 0xaf435e82c501c2 0x235c37181d10216 0xa2c14c829f053a 0x1eb4122839703b2) (w 0x323a050c0cb001e 0x91405087270202 0x50c12288e88143 0x28605082470e4e))) (q (q (w 0x42e08080f50299 0x2cc14085590a6d 0x12ac40e8103027e 0x74601580571216) (w 0x200c491868b0d85 0x229c4138617017a 0x50c09a88650ab2 0x86c07084ab03a2)) (q (w 0x15c485881d0216 0x3d45c887ad0056 0x74608087970206 0x90409a82990509) (w 0x2e442818201175e 0xb428284ad1296 0x4d601580571216 0x4fc059855f0fc9)))) (q (q (q (w 0xac02b890b103a 0x19209ac1d1026a 0x1eb43be88cb0e02 0x40609a81010f2e) (w 0x4d60d781e91475 0x784319836b0459 0x74624385e0835f 0x7663bf81570e19)) (q (w 0x77639381570f59 0x7a615182a501bd 0x7ee047829704d9 0x291a116c3b901d5) (w 0x78451e42478a12 0x15c5848af684db 0x2a5c13683710206 0x94c19b806280af))) (q (q (w 0x190c17882f30d2e 0x5bc57542538bea 0x17c40c282da82df 0x11dc23a803b00c2) (w 0x172c18b4185813a 0xe841cf831b06a2 0x61424c864311f2 0x2fc17982ef043e)) (q (w 0x170c43c8131013a 0x25f421c84370bfe 0x6f44eb41858772 0xa5e111821f09c6) (w 0x14a429381f304a5 0x42fa829705e2 0x196c097831b106a 0xc0423b84510b96))))) (q (q (q (q (w 0x2d3c0d28499062e 0x193c33e83a1073e 0x10e421b81850c4e 0x6f429340018772) (w 0x616313867d169a 0xa4c05f884105b5 0x17fc2e182f105e6 0x230c09641a5830a)) (q (w 0xbec27180ef0a52 0x6940c181870136 0x172c2f8865b0636 0x11d40e1803b0602) (w 0x10e421b847708f2 0x60e00080470772 0x61e24c88b30bb5 0x21e04480870b79))) (q (q (w 0x3a044c09b0259 0x27403041a58b3e 0x7342d283a0837b 0x1e7c078877e839b) (w 0xa5e113887c83e7 0x236167808d07f9 0xd3214bc297001d 0xda431942a386ce)) (q (w 0xaf60578520854b 0x1fea109c213001d 0x7643c442db9902 0x86c0e083aa83b3) (w 0xc6e00782eb8432 0xfca114c229001d 0xdac0074329953a 0x38c0588ae8869b)))) (q (q (q (w 0x16cc2ac855d05b6 0x9f4150801901fa 0x200a194c32907e6 0x2f400741dd83ba) (w 0x484047805e86a3 0x117c1b5c03502e2 0x5c036806b067a 0xd9c5a2822103da)) (q (w 0x9f40a180350052 0xca407e887d07e6 0xd9e672832987e6 0x574057804b0271) (w 0xca40a1836702b2 0x572025c3290206 0x2be6728159057a 0x23fc41487e308a9))) (q (q (w 0x4e65a683570c42 0x5c215ec30907d1 0xaf40f681df0122 0x9f4058887d07e6) (w 0xca401283868653 0xebc09c8cd5049a 0x31fc0258cfd03b2 0x2c419e8327061e)) (q (w 0xca61e980af04fa 0x2c419484450851 0x9f2194c0af04fa 0xe2c1e54367888a) (w 0x9c066881086db 0xe240cc817106d6 0x50c34f84b10796 0x21f41f9803504fa))))))) (q (q (q (q (q (q (w 0xca41b6842503a2 0x9e057833d064e 0x10a412682bd0795 0xd9c19e8327004e) (w 0x5fa013c0af0096 0x72c3ab82ed0446 0x1c6418587ff04e2 0x26ec15782b10fee)) (q (w 0x1c8a0bfc357059a 0x5fc078844f12aa 0x23fc46884290132 0x18841e985c30b2a) (w 0x33545a681390c4e 0x7741668367004e 0x12c67e81d9075e 0x38c18780af18fe))) (q (q (w 0x2bc1b340278652 0x6661ef842682ff 0x2ffc5be41d18aba 0x335215ec0bd00ce) (w 0x8441ab81a9077a 0xe2c070802b08ba 0x5c06683cb023a 0x13415e806b002a)) (q (w 0xd463f827d0286 0x2f42108c87d07e6 0xbb639187e3148a 0xd1c0e582230b11) (w 0x8c411a8cd50df6 0xac4015861f04e2 0x474169875702c6 0x18f406685c30b2a)))) (q (q (q (w 0x13415e821100d6 0x1ce43fb87ff001e 0xb34176815701e2 0x15040d5819303ba) (w 0x12c67e83af0286 0x9f454980e318fe 0x76443e83f3006a 0x109c1e9842b0132)) (q (w 0x74401380af02fe 0x9c0bf8a9301c6 0x7a013c0af04fa 0x12c1f484290162) (w 0x183423b81dc803f 0xe2c00f854719aa 0xcf419381ed0702 0x76413e83af061e))) (q (q (w 0x12c3d08c7f19fa 0x5fc05780270e1e 0x151c5228cd4803f 0xb4c084838b058a) (w 0x1ac00b80cd03da 0x4cc0078041057a 0x11dc664863d0b86 0x33f40ec814303ba)) (q (w 0x1c3c0f987a118fe 0xfcc01a80270f52 0x3cc057827d10fa 0xf4c21580990096) (w 0x63400f817f084e 0x7c54980e303b2 0x1504057827d02fe 0x7e025817f003e))))) (q (q (q (q (w 0x7c18283090795 0x2c40c680e2803f 0xff41e481d90dea 0x21f413e83c70442) (w 0xb6c2ac801f015e 0x21f41e3822107fa 0x7e057801f04fa 0x1d2013c007084d)) (q (w 0x23c099c0cd06a2 0x940384157806a 0xd4084817100be 0x55e0a1815682e3) (w 0x1d4036802506d5 0x55c215417f806a 0x5a40128327023a 0x5fc00b8035088a))) (q (q (w 0x7c43e827d07e6 0x5c20abc0af0286 0x6a4066821b0456 0xac1938a930856) (w 0x55c038836b12c2 0x12c0bf8015002e 0xfcc01a827d088a 0x2bc0a1801f10fa)) (q (w 0x102406b8b06819b 0x6d40f681df002a 0x33467b8113129e 0x111443e83f30096) (w 0x2bc0a1801f04fa 0x6dc1a08584819b 0x35e0588a93053e 0x3cc089c55d01c6)))) (q (q (q (w 0x55e066804b07fa 0x2c414f84cf036d 0x5c6206819882d3 0x5c40f682070729) (w 0x65c135826501b6 0x187c00a801703fa 0x94015806d00e2 0x50c08e83930212)) (q (w 0xd4066804b003e 0x55c057887d07e6 0x50c099404b8226 0x23c43e8035003e) (w 0x36e05783f30096 0x5403a81c101b9 0x81448e807080eb 0x7b403a819700be))) (q (q (w 0x50c06d842b0642 0x21f401a80cd003e 0x12c048808f02ae 0x2c0203ac0af07e6) (w 0x5c0cb81ed0402 0x940368071002a 0x23c0488075107a 0x21f401a81570096)) (q (w 0x7c057814307e6 0x7e057827d088a 0x5c1a2802916b1 0x3fc0a584d50542) (w 0x21f41f9827d0286 0x3cc0904017803e 0x50c07d82ad006a 0xd341f9404b803e)))))) (q (q (q (q (q (w 0x71c007407190fa 0x65c038802900eb 0x5c02582df05ba 0xfcc07d81e310fa) (w 0xdbc5e0404b803e 0x1fcc08d80f305be 0x50c0f1804b0122 0x7c07d801704fa)) (q (w 0x12e43e83f3006a 0x7c43e80fb0699 0xb7408d407187e6 0x323400f408f811e) (w 0xf2404880c2815f 0x1b403583730382 0xc740f64015802a 0xf407980910086))) (q (q (w 0x65c16f81210236 0x2bc0388029002a 0x3ec01a804b011e 0x9f400f8143002e) (w 0xb0200ac87d07e6 0x7c16f80fb03ae 0x1b1c00a401787e6 0x5600f83f301f6)) (q (w 0x65c00a80b10535 0x50c13e887d002e 0xfcc07d808f06ce 0x32340a1801f04fa) (w 0xfcc43e8035003e 0x3a00ac01f039e 0x24543f3401780ca 0x7e37b879f0fea)))) (q (q (q (w 0xbc201ec119001d 0x71400740438592 0x59c16f83528097 0x1ae0ce800e80cb) (w 0x12036cbcd001d 0x1f9a038c12716a6 0xbac575408f9092 0x30e14f8208815f)) (q (w 0x20d42e1864304b5 0x105420d8a2c819b 0x68c0b780ae81b7 0x26406ec041015f) (w 0x1e24527879081e7 0x42604c858281ff 0x17a441b82ff02c5 0xb3408488410b76))) (q (q (w 0x934041410981e2 0x3a054c0990152 0x46e40181138212 0x26408ec0af001d) (w 0x44c41141338082 0x59e08987d282af 0xc8c007805b0415 0x26cc07989b480b7)) (q (w 0x5be026819e81e7 0x5c61dc82530a51 0x5c450d841d0b91 0x17d404082c9058e) (w 0x16fc41a8475123e 0x13044208abb1366 0x5fe1dc80f104de 0xd5c34280dd001d))))) (q (q (q (q (w 0x12a44d640dd81e2 0xb3c04680b48353 0xfa046c00f00aa 0xac01a80b704f6) (w 0x86448580af017a 0x21f400780550346 0x161201ac0150286 0x120424c403f8346)) (q (w 0xec1da41ab8762 0x6d60d582930b1e 0x6c20b8c67102e1 0x10c0b841918322) (w 0xa8c0b540438bea 0x16120b5c0fd08d2 0x2644db4171884a 0x394241858303de))) (q (q (w 0xd41f941b7859a 0x70611b812c806b 0x10400785f31215 0x7163c183e301d6) (w 0xc7a053c0a70261 0x1fa42c4405580aa 0x58a0e3c0f1082e 0x216445888d10a02)) (q (w 0x74616685f50bee 0x18b20ebc2e905dd 0x32f20cdc19b05f6 0x11c428b41d98392) (w 0x88c0be41dd879e 0x58c50c824f043e 0x16ec41a85e90bea 0xb3441b8841041e)))) (q (q (q (w 0x1f409a417d81e2 0x58c15889251432 0x16ec41a85e90bea 0x255a03ec0f1059a) (w 0x25640f641358132 0x6740cb41df8442 0x67614282870482 0x11dc1be8a071335)) (q (w 0x7be247851083c7 0x200c3ff82cd02a5 0x1e243e2808f0d6e 0x10412a8bfa82a7) (w 0x2dac0cf821d0016 0xfe0d1803f0132 0xfe01f848f0c7d 0x286c1ec8239010d))) (q (q (w 0xcbc03083470112 0x61c0c184750386 0x10e40008437008e 0x209c08987928003) (w 0x74404040878772 0x1e0c3e988ad059a 0x21e2d280870113 0x46e3c4811b0fcd)) (q (w 0xbca0c1c9bd0a51 0x18c25981878446 0x1cb42608183066e 0x60a031c08105ae) (w 0x10411d418389b6 0x2424247830f033e 0x3c03181830c7e 0x17fc48f88d11146)))))))) (q (q (q (q (q (q (w 0x126432786490c8a 0x1e1c3cb879308ee 0x746089882680c7 0x5a437142018fe2) (w 0x1d0c079842f0002 0x103c26081091026 0x4c2000c00f01e2 0x4261eb809b008e)) (q (w 0xec08482e10b05 0x1fa439b81690dae 0x213c0d5800f085e 0x17d42fe8835114e) (w 0x43fa82cd0102 0x1f0a000c0630402 0x43ae403b8112 0x608d80870076))) (q (q (w 0x1d8a01dc55d0181 0x15743be40638aba 0x10a44588a82810f 0x126404c80330c86) (w 0x11dc1be855d0106 0x71a044c0f116a6 0x15743b64169851a 0xec03180870112)) (q (w 0x1e0a000c001037e 0xee40b3403b89d6 0x18e2d2803b03a2 0x121c374874f001d) (w 0x1a1c45187911436 0xf6c2ff892b11a2 0x174c32786430c8a 0x142e385c90932)))) (q (q (q (w 0x1e5c3c1879308ee 0x1304093878b0e5a 0x10e40e1408784de 0x26cc55d86e31026) (w 0x3c404c80b106fa 0x93406e81568113 0x9bc26085650112 0x3cc0074089881e)) (q (w 0x2240bf8083082a 0x44c3e988130e86 0x21e04381d101e2 0xcb419b8a5d153d) (w 0x4b2044c6010602 0x10540238317082e 0x2242e3825b0866 0x213c24c81ab08fe))) (q (q (w 0x20d447c891f114e 0x17d42fd85fd0bfe 0x1fd43f882cd0102 0x1e1c39b87e90f86) (w 0x9bc08d8063010e 0x2492031c0010982 0xe6413a89bb0bce 0x209c11b887b1082)) (q (w 0x2492043c0f10772 0x2a413a8c29115e 0xb3407882371082 0xec04388ad0fa6) (w 0x61a043c0c10b4a 0xcd40f84089851e 0xe8c1a3865d0312 0x29a06ec0ef1146))))) (q (q (q (q (w 0x2a455d40a7808e 0x22405380dd01fe 0x170c458891f11a2 0x190c32486450bfe) (w 0x1d8c23b84990c9e 0x1cb43cb87830f26 0x1dda044c4c10f16 0x11dc38d8083049a)) (q (w 0x1de404c82cd16a6 0x49c05c877d0ed2 0x9d41be40b981e2 0x7841c240dd85ea) (w 0x121c224854503da 0xe0c53e839c81e7 0x188c00780f31072 0x21044d985bf085e))) (q (q (w 0x4e207fc0dd01e2 0x10a421583d3061e 0x27c41186e3088a 0x49c07f80990152) (w 0x1f4c06e88cb01ba 0x21c04480b901ba 0x126444a849c8113 0x11c00686748173)) (q (w 0x71c19683391696 0x2fe414682730832 0xcba006c2cd124a 0x247c0538b4b07ae) (w 0x342fa85fb106a 0x29c0b4400d909e 0x193c2ff85c3124a 0x120423f81c1001a)))) (q (q (q (w 0x1934111821f0172 0x3c07987ef0a12 0xb343f887e90e6e 0x32f2006c40f0f0e) (w 0x9dc44681c9009a 0x193400786b504ea 0x2a43f7850911ba 0xb343f8876d001a)) (q (w 0x1f0c3fa8b1f0f0e 0x18c00080870112 0x200c01c876e8003 0x43c487e7011e) (w 0x264460400180c6 0x38410180e6801b 0x18e19583268073 0x186030842b0832))) (q (q (w 0xee41e7800d06f9 0xb3423b8c37010f 0x18dc3a480f102b6 0x210428c88288113) (w 0x222053c8351162 0x15643f640898002 0x4c2044c0010112 0x23e432785c310d2)) (q (w 0x136c37440a98c86 0xa640f08575197a 0x167c51a8b2907e2 0x6e405486ab0082) (w 0x3763c983cf0c86 0xd3c04c81d50339 0x39a079c39f0262 0x672073c0e1035e)))))) (q (q (q (w 0x79c1b480e705c2 0x114355859f146a 0xa242b880f30082 0x190c2e188f901ba) (w 0x1e5c23b83cf0c9e 0xec00785dd0f26 0x79a06ec1270f06 0xdd41cc8267043a)) (q (w 0x3c440783b9104e 0xe84283823c81cf 0xd3c48f86230a06 0x3c443d86850b7e) (w 0x170c1cd818481e7 0x2aec1c18439086e 0xf4c37188411366 0x14f431582c90132))) (q (w 0x2f5c5d78759033a 0x144c2cf8a35197a 0x7844a280f30082 0x207441380f1024e) (w 0xae4322849881e7 0x39c07982cd08ee 0x1cf 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,69823509791004754385829919),(1,1277980),(2,5829734127279257632800),(3,14161666199),(5,12148154512),(6,874040978490072821361149165591),(7,174),(8,56221802917644587175641203),(9,12765628834750780792858),(10,1761313),(11,87415134281760),(12,1794255),(13,70729023455985529061294112),(15,981870486714253360),(19,972895730905170071),(24,126457730261174),(25,119309226369078),(26,1040445325658275873),(27,1049437680969285774),(28,544759510605735849569378623515),(29,927843784329928762),(30,15503769769),(31,38552297574950013277496175481359433759),(33,68457533947777467473525530541443792928),(36,2877845207782699163654),(37,129205166882958),(40,10671497359),(41,102815948292238),(42,8523382166934332498065),(43,129207314538655),(45,127008023109815),(46,309519165923789312967666040849),(47,103916332548273),(48,1410057547626918881480703334561397729353493509468185616390),(49,126457663250505),(50,68613440133636077340803186),(53,12282306727),(54,127005942538418),(55,62870636585526976587088008),(56,4612122917624860639263),(57,10201727009),(58,129205167005838),(59,309515236545769524621889232925),(60,12550856816),(61,12215115830),(62,390664928725113805696076414406416201408535),(64,11806956639297712128032),(65,1753174),(67,16717318927370858894821081348775711359776567058458),(68,4422075381114052367472281363152927),(69,986406528108871734),(70,8523364149785366085777),(71,981886979790856219),(75,534854176828936409132123234440),(77,1841990941372784663),(80,102816619135090),(81,963870386419859479),(83,68626060768981602343293321738493100063),(84,874050957662197947152369704974),(85,71633024136651145304473632),(87,1040432130981806222),(92,4746623626894130250691623292198944),(93,579412160151487515409336680479),(94,98967926202513),(96,927841585306673206),(97,1040432130981879961),(98,15503646784),(99,126458468679770),(100,981886980864598043),(101,102816619053134),(102,86744006617557096286388238),(103,710632896440371636154793197594),(105,12987327562194717425696),(107,7969961816029274513523),(108,1035952173807517878),(109,29319661219454985995214862),(110,2620650656830557004603150159114474778632912927),(113,12214255649),(115,11802361321571164431568623860364708785355761695664688937041951),(116,103916399558813),(117,542281209391555010140188172302),(123,1441958),(128,96217939009660),(130,3691708065215589379378009461702673),(132,8296213653474466247241273599811609),(133,10671579197),(134,8486484176283508367392),(135,62264291878107022088200209),(136,842273747042017394),(139,11476983951),(140,127006881996969),(142,127005875159182),(143,11806749441829015871520),(146,4462655056206179555914122150412428),(148,1925346),(153,127005874118671),(154,1035946125889749015),(155,986404880721215644),(157,118208171581593),(158,1288112508703596558),(160,9002857884217955819673),(162,65893172486485231494725663),(163,579410950266383153657041829919),(164,47758325821940379813298198),(165,990912328974418034),(166,12483526717),(167,2398324453952106733582),(168,8523359645636184432812),(169,65894058065304360327847967),(170,8080516178031825715357),(172,10470228001),(174,10470162465),(175,15771770929),(176,29318849468124207614500886),(177,94905288935630121780789279),(178,96720928442581621129281584),(181,990912328974794909),(182,968374535870193809),(183,1058472918307430545),(184,64987548226604016281632883),(185,3772914467097409416087126382215184),(189,1324087979945549830),(190,20771479608898037984471063192915927062),(192,113811266068653),(193,111229772627716363705524304),(198,15435522103),(199,8633913981794037268512),(200,1058445429979807910),(201,15436562487),(202,240186967199498103152342990870),(203,12081004712),(204,972895731307823218),(205,34457559077345610235527174),(206,6789226074075735179378),(207,1058472918307430542),(208,102816686727334),(210,129204227285134),(211,8523377664983972364403),(212,37721205541689645991482902957818904590),(214,8338910223695779127410),(216,1058442131243597990),(217,1753143),(218,3925101312742167678799194081404364583195639833),(219,2575985186202271056415448535821469049728262173),(220,1022603762376443580140264611857),(221,14698561629),(222,247617327592064447123070066711),(226,2576034193510890738608342881747517362900566047),(230,827014676446789690431554240526),(231,1532063),(235,37783211994006760236449824),(236,9529860139),(237,8523413693231168676015),(238,7139990078500473355283763900833824),(239,7933054828629254676630),(241,4198810400709563766922617561538582),(242,8154429270511809306781),(244,7527032778381721763976),(246,14228750536),(247,1053969871657164915),(249,981886977643372571),(250,1040455773099507895),(252,8080624250677779161202),(253,73751411796522344006262937),(255,1950076232918024206),(262,73753035258635561605455986),(263,18136064199188913963876374),(265,11812552870),(266,792729752825872427),(267,102816082034749),(272,119311441690777),(276,11879653521),(278,542281209981927381692559122446),(281,71633466912552109795049504),(285,34155733468823776454246414),(287,65893320069440622446247966),(288,100617462112370),(289,102816485367922),(290,102816619585650),(291,309519165923820841466545692704),(292,6936818044912748806259),(293,129208119910464),(300,19647258430245742634549270),(302,247614305093061503704348508178),(303,1661872248266997774),(304,113810192195738),(305,309519165923793816569373777949),(307,2535541388329872973888874172645402),(308,279803768244540444497489870862),(310,129758144454831),(316,4178532942866659605908065830264864),(318,10604445729),(321,977397681265098894),(324,14564384972),(330,8671005645374336917646),(331,97318390186017),(336,121510733349021),(338,129206375030957),(340,8523391177982414659698),(341,1017933926738837618),(345,126456320933946),(346,27506087995559712257204246),(347,309520072249192106574746091552),(348,1032479775902164654429017956383),(349,15237960914989107077151),(351,127008023109785),(357,71946777714161043026866710741162213408),(360,279794095989244148338743451662),(362,1040455772025577647),(365,126454441230369),(370,129208053096635),(371,7362824205291480153206371719323709),(378,309514329630138468605683499040),(379,539798076791228337436114542617),(380,222653386473478),(381,224852409729030),(382,1787984033285242952),(387,842273747646120104),(389,15704367200),(390,6899906535768945041562),(392,115461271756914),(394,309514329630174497402702397472),(395,1747451636638908488),(397,101716906524814),(407,1837523629186318408),(408,124258908258418),(413,9003029041347177382002),(415,986406526230118514),(420,1035946126091075698),(421,4317051569790144544820),(424,12081045649),(426,1753191),(428,896368328807712184897381187660),(429,55497419007053436558229603100800909382),(430,1486246157188956235),(432,7018003432872599576237763172302874),(442,309519467786282299260091490318),(443,247617025508246573941046968348),(446,309514329630138465305336471574),(447,106692315775975040398090319),(449,539798076754199746246133145622),(456,1925291),(466,40543766306322926686809543506871648285),(467,69823546729544850863652978),(469,98967926169768),(477,571966081251154743316013768764),(479,15827815375332908326944),(480,2292159902540046377447467346436130),(484,116562259992721),(486,14027440272),(487,12987016787981905813536),(490,37783211921949166198521888),(491,15089702383366206349318),(493,194621209362531),(494,261232970529128454),(496,120410819158130),(497,120410953375858),(499,824257699667894444),(501,119310703116439),(502,11745468561),(503,1053929182612791326),(504,16443154546),(505,10604478497),(506,15436529776),(507,11806627855084101566494),(509,932341340938920081),(510,127008090284239),(511,14942425704640249831496),(512,127008023109836),(513,15053106169082507141192),(514,1558330689396105298),(515,67797402372312751034157166825516425292),(517,14832607381),(521,134155586912370),(523,14351832620417824284678),(524,30226429398166602210934808),(526,15052993577442018517068),(527,134154512908402),(529,124259512524914),(534,15503646896),(536,113813212414094),(538,15053052125886106181711),(543,1058472920723415154),(557,12765583798203610259485),(566,986403780672307293),(579,129208120270962),(582,12617998493),(583,15705333875),(586,134705409581170),(592,129207784661167),(593,10671595665),(594,10671595670),(595,282280554095039643588122443799),(596,124808731189362),(597,15705358563),(598,15436898419),(599,134705409843314),(602,8486475169637500330190),(617,16443416690),(620,11812552859),(623,11409866894),(628,1017928977057505394),(633,120409074057391),(638,129204428857453),(639,113256207884352),(645,1695887),(646,240188176272882659873069162527),(647,788217356501598353),(648,127558852821175),(650,127008761045161),(653,15906717868),(654,15906472108),(656,87421443293329),(670,115461003321458),(671,134704335896755),(674,124259244089458),(676,986407080079966322),(681,777500097263769101223275757627),(683,24181431311140196295327761),(691,8338914727845095194738),(697,1017933926738862194),(706,837770147146154099),(707,124257364779122),(712,1414215499172503602),(714,3547451),(716,2398346975798534291481),(717,13577312604387052888081),(718,1032495794575179479080858001434),(719,1058442131310518414),(720,1035913683047817277),(722,981897974974726225),(724,13893066928),(725,1099002568590942322),(726,279803768724232379098615513114),(727,309519165923789306921090285597),(728,1441947),(729,8154429267762761384050),(732,128108541313191),(737,3547423),(742,126458199785502),(746,15503646769),(748,846779546565165170),(750,8486484176285388226592),(754,12987070831177367224352),(756,3416379),(759,3121467),(761,120410953048178),(764,986407080079573106),(767,3547457),(769,12765583798204147130397),(772,995409330659524750),(774,264946977058590268120166260767),(775,128657223237738),(777,37782326473739374294351901),(779,124257096343666),(781,37783211994004011390222362),(785,3481935),(786,3514703),(788,856725237389422652494229135419),(791,15436791923),(793,129206173704365),(795,126457662562382),(797,3514715),(799,1044962122311065775),(800,6863017558368448749683),(806,34156139261156903793066016),(808,15435980864),(812,3383655),(815,8486484176836486152307),(816,1441204661343617056),(819,986406527706718322),(828,990912328974811250),(829,134705946517685),(833,8671010163818981802098),(834,24181431311140196295327758),(835,109412398870107956041179215),(839,4612172457219889520669),(840,309519165813032273038830600224),(843,12987016787981637378080),(851,111225787599529899735916561),(856,118209782366361),(862,842273747041992818),(863,8043600154838469697559),(866,15435980896),(867,842273197286178931),(874,126458468417626),(883,1058466323385000050),(889,120960977657970),(890,968391028141899890),(898,1950152650922614810),(900,12986944724889504055321),(906,1040455770481967273),(909,309519165923766794971609792538),(916,34156139369260888915304480),(919,126457663111246),(926,128658296979562),(932,126456320385082),(936,102815948218510),(937,11141234737),(938,240188176272918688670088126495),(940,3732416480631746550397719739105311),(942,1753203),(949,15436791990),(954,15436529779),(957,8043618185727237677083),(970,34155069282443883503075345),(992,282280555164973319511150526504),(1000,117657945636953),(1002,15436791932),(1007,128105655492774),(1008,15436791920),(1009,119857371389982),(1031,13825605713),(1037,12550627421),(1044,104576031409769848825667615),(1049,113813011112078),(1050,3383583),(1051,309512515282083774287235506198),(1052,1053962167894270027),(1055,579421832443497172223551340570),(1056,10551947470165694996502),(1058,96718677547955176427749399),(1064,8486484160886587252763),(1066,8523382168583667310797),(1068,3383611),(1069,1035907085978312785),(1071,113811198918822),(1072,8043428996612623147089),(1074,1059731987518848873676346228762),(1078,129204361732241),(1080,1035945575932575886),(1083,11812520078),(1084,10551947470165694996494),(1086,10604380193),(1087,968374535870169230),(1089,118211393167510),(1092,37781330205425513064038426),(1097,19647258394216945615552526),(1100,127558852591799),(1101,86871082672158),(1102,1058472919918108847),(1103,309520072839559989372977274906),(1107,3514721),(1108,13024441748162542534688),(1110,981897974974750798),(1112,3383643),(1114,37782473903561930608689177),(1116,15436529760),(1117,29319845686888028321480733),(1119,1040449725382910154),(1122,14362787904),(1126,1040432131183337622),(1128,3416445),(1134,309519165923712737481087778833),(1136,111229809408576032768532528),(1138,37782916774043986778521632),(1139,12617998514),(1141,1589806406616612896),(1146,12214599767),(1148,3383631),(1150,1589814654229069838),(1155,37782916774041237999403034),(1156,1044962120432017583),(1157,1040432130981970062),(1158,1040443126635159694),(1161,1187983),(1164,129205234262170),(1167,3481969),(1169,14631010397),(1170,11806479192865622130720),(1171,15772278959),(1172,14295900304),(1173,3383659),(1175,2974017),(1177,117661637206171),(1181,13893189830),(1182,15772434639),(1183,129208053055695),(1186,15772434607),(1189,96218677321870),(1190,96218408771726),(1194,14020088508102268911676),(1195,1035946125889749142),(1198,13577366650333239574576),(1200,13960339611),(1208,120410617782426),(1211,129204361674894),(1215,87971601793169),(1218,119311374598343),(1219,29319845722916825407553568),(1223,15680295474736128606282),(1226,10671571094),(1228,124807925784691),(1233,14765744338),(1236,13356005721448725102666),(1238,532377691032703401500782886926),(1241,29319698112917294823981078),(1242,29319698112917294823981070),(1245,12765709902292852490266),(1247,29319845736440270149648410),(1252,309514329630138468605683433504),(1254,13577312604388663763017),(1256,15436529788),(1270,113810125045910),(1274,4612203982417885093917),(1276,129205167079578),(1280,8560329705974331457736),(1286,1058459725644292241),(1290,1562802403186180128),(1292,11806479192865622065184),(1293,123616834470152191827386402),(1295,13960339627),(1296,102816485294234),(1306,824254950418817166),(1313,4612208486017445355549),(1314,309519165923766794971811274812),(1316,34156139369251542462447686),(1326,13577366650333239771216),(1327,309517351944682983435171766286),(1329,12214255646),(1348,127008761372873),(1350,10551947455322220896270),(1356,129207382007965),(1368,103915862761628),(1373,29319845686869884500394006),(1377,100617260572822),(1385,827009236169938983353821290570),(1392,37782916796570231252451357),(1396,127008023060630),(1403,15906611372),(1404,1040455773166624934),(1421,7600896314770914394139),(1435,10671480896),(1436,1040455773099507878),(1438,102816753819818),(1439,101716571013289),(1445,111234162421339913628229664),(1447,12322906976431257542670),(1449,37782510941182860168790047),(1460,968374536943952026),(1461,11812593830),(1462,1053955570891857998),(1463,1058472916629209118),(1468,109412682432649),(1474,11843372707404541820988),(1475,309519165923789313519502458912),(1482,981870487184056384),(1485,1053967119656853683),(1490,8634098664021563957402),(1495,124806650757288),(1499,309519165923789306371401580573),(1506,842273747780321437),(1507,100066162270238),(1510,1040432681274720431),(1511,126456052301854),(1512,1040418382992457758),(1515,124806986391724),(1520,981897975645864011),(1521,264946977058585753522872246294),(1528,98967590600800),(1529,1035926881885814886),(1533,6863017558368784269427),(1534,128658296430698),(1547,127005875372207),(1553,927827291655610446),(1556,14020579451587936239676),(1563,15435980912),(1573,128658297241706),(1577,126458199769116),(1585,11585118260681968443421),(1595,6752314571529672384654),(1605,11812552846),(1606,1532075),(1608,126458200187035),(1616,544757697290793402271590973580),(1619,777488611213829415970521333810),(1620,990912328639266987),(1626,6862837375893064073265),(1629,127005875323022),(1630,11409670193),(1633,1032512722968162813316231036954),(1634,10738720922),(1636,12765561280206010277919),(1648,859185701154617269142688104474),(1649,859185698018648258062359674903),(1651,1302671),(1660,100615985537177),(1665,15348200029416728420384),(1666,15503646887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457767 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x17dc50c81e11979 0xb341ba82b90082 0x39e00780e70fa6 0x3ce0418b530fa9) (w 0x22400080dd01ce 0x1264261837e81bb 0x1e443cb8477048e 0x1e3c3c187930076)) (q (w 0x2f41f683e681cf 0xf4c3118ad281ff 0x44e42083830b7e 0x10bc089809900c1) (w 0x103c05386430d2e 0x11d402387431026 0xee4286868508e6 0x3c44118839104e))) (q (q (w 0x18a46718be2814f 0x21c0788127103e 0x3c405382cd08ee 0x93c253408781ce) (w 0x1654492884102c6 0x88c10f85ff0b86 0x2db44aa88e50d3a 0x1f1c3e988ad059a)) (q (w 0x9bc04387cd0f9e 0x37407380f301ce 0x13f2043c0890002 0x234450c857d043a) (w 0xf3c32786450bfe 0x32f434840a7859a 0x15d426d81e1009a 0xbf206ec3f10532)))) (q (q (q (w 0x188c30c83a10626 0x4c413485bf06ba 0x167c51a819681cf 0x374073804101e7) (w 0x13b43f487950d6a 0x6f436b40dd859a 0x2a425486971586 0x37404c812b135a)) (q (w 0x39e3f887e90e6e 0x170c47c8109080d 0x1a5c36b864f0c86 0x1cdc073842f088a) (w 0x39e27687f10fd2 0xc3c312806306b5 0x37404c842b10ca 0xb3427687e90fda))) (q (q (w 0x1f0c053847f0902 0x344d940638fea 0x39c031842f0d2e 0x120416685a50fda) (w 0x1f0c3f880a708fe 0x49c08689450fea 0xd2a006c00f0f0e 0x15e45a5892504ae)) (q (w 0x20d4468891f0bea 0x4c405485bb0b7e 0x13c42644063859a 0x19f433882cb0cb2) (w 0xc4c4e6817b1492 0xbe418b85d109ba 0x193410f8223082e 0x2d2c20c40a781da))))) (q (q (q (q (w 0x18c0548671013a 0x73411d842f11f2 0x18e20780470632 0x190c05881b50dad) (w 0x4b412c8835019e 0x27616687e90e6e 0x229c34b842f00c1 0x29c04e809910ca)) (q (w 0x1934111821f00c6 0x2e4284848108fe 0x9bc20787f5059a 0x16943e187f10f0e) (w 0x1fbc3f687370fd2 0x22404380c7001a 0xa640ce400d8002 0x1042cf8a3517e2))) (q (q (w 0x26403e8879001e 0x1564401815302fa 0x1e2413784ed0ffe 0x1f9c3fb80010ff6) (w 0x88c3e04061801a 0x72c2f4875902c6 0x83c15a85bb0516 0xb341378841106e)) (q (w 0x20a403f819a80c7 0x219443c863b008e 0x11ec031809900fa 0x9bc40182cd0e36) (w 0x1f1420787f70e72 0x1ffc1aa8be10fce 0x23c03087fd0d8a 0x400687890ff6)))) (q (q (q (w 0x340008774801b 0x11dc15c8d0280c3 0x1cbc1fa89d1059a 0x403086d50566) (w 0x400688b9001a 0x2dac31981b08003 0x68c0b8811906e2 0x363c9822d001e)) (q (w 0x104030c19f001d 0x360008783001a 0xb540c1830f04bd 0x1fe00780638c7e) (w 0x5c4015846d048d 0xb54485890d09b6 0x10400781a30c7e 0x1e44247879700fe))) (q (q (w 0xec3c98783001a 0x7d2006c75d0002 0xa7c0fc407f890e 0x8b42548bcd119a) (w 0x7ea031c12700c6 0x53459c8ba507e2 0x2dc01580ff058a 0x24343a986ab0c9a)) (q (w 0x10402280af1216 0x1e0c09381a300c6 0x1fc3c887970a12 0x3c3c9803b038a) (w 0x22a2006c001001a 0x11c415083cf029a 0x15bc0c88bfa80c7 0x3c0d1807f89ce)))))) (q (q (q (q (q (w 0x203c0b7800e810f 0x27602080ea8113 0x68c484819f02e2 0x40438089001e) (w 0x119c020890c810f 0x87407e82a11126 0x6dc5b580990e06 0x202c4138585059a)) (q (w 0x2260d184e50e7e 0x189c21485c30279 0xee411d83a1085e 0x242c4868ca8814f) (w 0x22403180a70082 0x68c16a830f02e2 0x400784e5091e 0x21c0f78087001a))) (q (q (w 0x14c465340878eba 0x11c415080898af6 0x2a654c8b1a814f 0x2a409781330259) (w 0x20d409384e5014e 0x17dc46885f510b2 0x2a63e982cd0102 0x152c26b827f0ae9)) (q (w 0x15ec220832115d2 0x29e3e98471014e 0x29c54c8c230111 0x17dc42c88d10152) (w 0x1f4c16680810bea 0x153c1e04089824e 0x15e452e88e108fe 0x234448f84db1852)))) (q (q (q (w 0x3c2fb85fb0c7e 0x1f4c16685090102 0x1f1c044848f0f9a 0x21c3ae87330f9e) (w 0x3a043c00d0002 0x1cfc4058827036e 0x18e15480630e06 0xc0c1828441074d)) (q (w 0xf8c03189a28113 0x203c04e40638112 0x76c113890b0952 0x2f3412081970756) (w 0x226273856f182e 0x3c04483251211 0x4006808700c6 0x261c20a88928113))) (q (q (w 0x209c1668b6b043a 0xee447e83ce813b 0x2e945e6409d813a 0x8640fb80fd02a2) (w 0x274020890d1216 0x68c04184710922 0x233414f80b6813b 0x2744d184a9179a)) (q (w 0x49c31f8909061e 0x3c27283050606 0x21c031843f0112 0xd62031c001001a) (w 0xbf432a861907b6 0x2d2c240847f07fe 0x234448f88a71852 0x17dc2fd85fd1256))))) (q (q (q (q (w 0xb345b680810bea 0x1f343e387cf0fa6 0x34043843f00c6 0x36000844d0982) (w 0x1b6c2a7829303ad 0x110420180d71436 0x1902031c16b0656 0x11c40314087853a)) (q (w 0x16bc5c3864d0dfe 0x2ff440e82cd0a12 0x43a484ad0942 0xee42ac873b100a) (w 0x18bc007800d186e 0x18e0068637001a 0x12d405e834300dd 0x2c41f581ed0a92))) (q (q (w 0x14f41a4833f12e2 0x6ec55d406f87c6 0x38409a808987c6 0x10402286ab00de) (w 0x157c04183e3045a 0x49c3c787930076 0xf8c29e80fe80df 0x41f180eb101e)) (q (w 0x17cc63b409d80c6 0x124437384ab0556 0xd24234833f12e2 0x5ca053c04107c6) (w 0x203c361826d0a0e 0x2a602080f30dce 0x58404483b90e05 0xf8c4ab809901fa)))) (q (q (q (w 0x12ac155822f01c2 0x27402280a70152 0x18c03783e30a7a 0x4c204ec001001a) (w 0x2aa057c0db019a 0x2ae0f0826d197a 0x8bc2a580e10c35 0x2e6198841308d2)) (q (w 0xf5c12e841d0329 0x2f602380ed0256 0x286c2f4824f055d 0x4b412c841d0b76) (w 0xefc43240cd9366 0x2f40668099082a 0x11fc24080b907a6 0x14245c3864d08e2))) (q (q (w 0xb3405584ab102e 0x1cec05780410faa 0x1f842af83b9100a 0x34037809d0106) (w 0x1be007800100c6 0x16ec37388d11851 0x52c04c84710262 0x49c0708b1b067e)) (q (w 0x2ae333800e813b 0x20d42fa82f1043a 0x1f4c166809d025e 0x29c007409d8f06) (w 0x2aea067c0e1014f 0x1b9c40780991846 0x1041f180f312ae 0x15ec2f782ae81af))))))) (q (q (q (q (q (q (w 0x2e42a5822f08e2 0x12ac5b685ab0662 0x3a06dc7d307c6 0x27406780db01ae) (w 0xf8c29e87d3059a 0x1bc3e583550f06 0x36000800d00c6 0x68c03f816f007d)) (q (w 0x149450d8434807f 0x136c2a6854f14ba 0x123c185863f0af2 0x1fdc39c803f0ffa) (w 0x247c2fb88d10f8a 0x200c16680810bf6 0x3c00687ff0f12 0x318a01fc00d0d8a))) (q (q (w 0xecc1a5837704a2 0x2572031c3f9076e 0x25542bc80630baa 0x17ec42c88d1123e) (w 0xb3404085f50bee 0x1ff43ff88030616 0x1fdc3c4844d087e 0xa9457b40638f8a)) (q (w 0x199c13689a30922 0x852037c3e30dce 0x1adc1658281009a 0x874112821f12ae) (w 0x11c42bc88e50d3a 0x16ac15580b90a96 0x9bc03784ab0616 0xd241f187ff0fee)))) (q (q (q (w 0x3c3c48803059a 0x18c3fd835500c6 0x36000800d007e 0xfe11281b90085) (w 0x109c020899912ed 0x1472021c48f045a 0x1c12026c26d10da 0x1bac281864f01ca)) (q (w 0x11c40f2838f079e 0x141c13640638ed2 0x11ac07e86eb15c2 0x10c026836500c6) (w 0xfc354877d059a 0x1cac01987790182 0x123c26087630ed2 0x2ec150816a807f))) (q (q (w 0x3c01f8a890942 0x3400087790182 0x36201fc75d0aba 0x34000803f095a) (w 0x25c40708088807f 0x132c10684d3074e 0xf8c2fc85490132 0x26ca026c5670087)) (q (w 0x18e4b8809f01c2 0x10bc22282890d9a 0x22c1f1803b009a 0xf5413881488077) (w 0x83423882a90a96 0x152404c84cb1346 0x209c16683e30bf2 0x25c40708598809b))))) (q (q (q (q (w 0x111414486df00df 0xf8c41382cd009a 0x18c371404d824e 0x10c21784450512) (w 0x21144d9406387c6 0x25c432780e10bfe 0x10c21782890d2e 0xf8c02683b900c6)) (q (w 0x25c42ca8590809b 0x75c1d3869d04e2 0x8342a584d30af2 0xf8c2fc85490996) (w 0x1bc3694063859a 0x2db403184450512 0xec02687d3059a 0xf8c0458567090e))) (q (q (w 0xee01f800d0002 0x136c2ff811f0ae9 0x105434b87290c9e 0xf4c25780bd019a) (w 0x11c423f84811346 0x183c2848b870c9a 0xb343958771090e 0x2bc3b187790efa)) (q (w 0x1363b480c10106 0x100c26d832b1401 0x29420a82fb0e52 0x2e41e980bd019a) (w 0x1934238847f0902 0x12843078509170e 0x1df4166872b0ee2 0x3c02387630ef2)))) (q (q (q (w 0x1da40608083015e 0x87c0ec82ca80df 0x142434b864d0c9e 0x121c026860f085e) (w 0x20c057804100de 0x1df416680c10ee2 0x158c3b187690ef2 0x34000803b0106)) (q (w 0x22c3b5403b807e 0x11f42988612809b 0x16b43bc406f9486 0x2261e9877d08ee) (w 0x27601983fd0eb9 0x3c432786bf03fd 0x6ca052c9b50936 0x2e607180af802a))) (q (q (w 0xc74110802703bd 0xe2433c402783da 0x19a205dc85506be 0x89c00740bd877e) (w 0x3360e9800e8183 0x3a067c94b001d 0x2cfc00740d7941a 0x37651a800e81b7)) (q (w 0x3a072c927001d 0x145400740e796d2 0x3b6279800e81d7 0x3a079c3fb001d) (w 0x227400740ff87ce 0x44e42f800e8213 0x3a08cc1b1001d 0xdc007411b8e2a)))))) (q (q (q (q (q (w 0x47e0c0800e806f 0x3a093c94d001d 0xa54007406580ca 0x4d610b800e8267) (w 0x3a09cc50f001d 0x40400740118022 0x30e061800e8203 0x3a02bc057001d)) (q (w 0x21c007407f80fe 0x4f6486800e810f 0x3a0a4c19d001d 0x15400740a98152) (w 0x15600a8082801f 0x4a0a9cbaf1671 0x27d40374013942a 0x55e37a802680df))) (q (q (w 0x56e1ba804103c5 0x1dfc3c4803f0e19 0x59e265842682c3 0x1520b4c23f0e31) (w 0x13c356416b8ab6 0x1e7c1be81e3078a 0x5be3d087ad0f52 0x1e220b8c4871279)) (q (w 0x4a20b9c77f0076 0x64c2ae817b890e 0x1c9c16683f682fb 0x13c65a814e82ff) (w 0x10f414186cd0082 0x5cc1fe8323088a 0x158c04187930efe 0x10020a7c26f0566)))) (q (q (q (w 0x1640b9c3230862 0x1bb407c814a8303 0xeec23884830f0e 0x17fc0b24183970e) (w 0x8942cd82910cfa 0x128c09d86ab0d9a 0x6043c18183029a 0x15743c4814f0e1a)) (q (w 0x1e4c3cb85090efe 0x158c041817d0f22 0x4ee057826f0566 0x5ba07cc0f90271) (w 0xafc05d86cf013e 0x27c4d941398802 0x10bc22280e10d9e 0x159c15480430296))) (q (q (w 0x11dc009404384de 0x63c021879f03e6 0x1c3c09c879b09fe 0x9bc0c98017118a) (w 0x5f43d3813b0aba 0x2312009c7a10f5a 0x4e1378013002a 0x27c02082d10d85)) (q (w 0x1b8c218808d0522 0xec15f84010646 0x1d52021c26f0e4e 0x218445f86b5069e) (w 0x10405283af078a 0x2ec218808d085e 0xafc200832307fa 0x64c009855d0076))))) (q (q (q (q (w 0x5c13785630106 0x2340b4409f8276 0x64c2ae84010176 0x5c13785630106) (w 0x2f44d4408d8276 0x127c031834f085e 0x11c43f185670cf2 0xfbc0468713170e)) (q (w 0x10c166809f17a2 0x64c009855d02fa 0x158c041813b002e 0x2ec17b404384de) (w 0xec15f84010dbe 0x20c02188270e46 0x15740c980170ac6 0x22d2021c0130276))) (q (q (w 0x100436c80bb011e 0x200c09d855d057e 0x25c407088b4811b 0x18c22282890db2) (w 0x234000856707c6 0x20c00b818d0e32 0x10c185880311ea 0x5f409d855d04de)) (q (w 0x155a009c0af0026 0x1c9c3e986c31072 0x10e009807a802f 0x11dc48381d911c9) (w 0x142400c87ed10a2 0x1e943c7881d059a 0x1aec42d88dc80c7 0x1fec38f8063009e)))) (q (q (q (w 0x15643c787a5103a 0x18e0728bfd186e 0x1fb4252806f0005 0x1564059878f103a) (w 0x1dd403180190c5e 0x35c0ab86ca80c7 0x24942f280d3017e 0xae404c85f70c8a)) (q (w 0x22c3b6815b08ee 0x1c2c3b780630ed6 0x1d943b1877d059a 0x214664406f8026) (w 0x1654458804902c6 0x21e434e86930012 0x11dc082807d12aa 0x3643b6877b03c6))) (q (q (w 0xe5c03784ab0eee 0x1de43b8872b00c6 0x1df4166870b0ede 0x2600987650ec6) (w 0x1dac4e4808b0ed9 0x13c3548225078a 0x1de43b7877d0012 0x18c00987650ec6)) (q (w 0xd4402e86aa8013 0x47c07f4049843a 0x1e24024878680df 0x1263c887930f2e) (w 0x1ee49188bb0e0d 0x48c0bb8091004d 0xd8c28684710242 0x9e1a7802d0046)))))))) (q (q (q (q (q (q (q (w 0x10a42dc853f0ae9 0xa7c0588445050e 0xe34092807d8d62 0xea4304892907a2) (w 0xf1403d80271066 0x9e3d687f50d86 0x1e9c356805d0f3d 0x1fbc35386b480f7)) (q (w 0xde41998360810b 0x272415b88e512aa 0x11dc0788267062a 0x22c4468891f010a) (w 0xb342fa85f70bf6 0xe5c013807b1432 0x13bc472402782d2 0x32423b82671112))) (q (q (w 0x1ea440f87f1104e 0x1b62013c169004e 0x11ec19782590136 0xf0c145829f06f6) (w 0xb343ac864d11ca 0xc2c401808f0d6e 0x1ffc39c87f70fce 0x5a402480270f42)) (q (w 0x1bc10e805f06a2 0x39425580190c2e 0x642ee800900c6 0x9e02180098a16) (w 0x220c079807d02f1 0x2cc43f813f094a 0x122c650404980b2 0xa0420f817909a6)))) (q (q (q (w 0xd4426f8007015a 0x8c1b189ed00be 0x3244662806f005e 0x12ac30b804910e2) (w 0x164013801901ca 0x272004c0630012 0x424011c0090026 0x111c06f40278012)) (q (w 0xa7c049806700d2 0x2dc1d580110792 0x32ec43b80cd143e 0x123c57c8087023a) (w 0x8c013850b1a0a 0x1a400840278012 0x21dc0668261143e 0x8c6828cbb024e))) (q (q (w 0x46004802700b2 0x154c1a7898f0bd5 0x1dc37582a108ca 0x108c20f849f045e) (w 0x1cac18284d307c2 0xf1400d40238ee2 0x6e00987790d52 0x1c43b68023001d)) (q (w 0x6c02781730106 0x1d8c3b2877d059a 0x5c43bb876f0ef2 0x298c00980090022) (w 0x143c3400f8026 0x53410740058f2e 0x34406a80390246 0x5a43048495041a))))) (q (q (q (q (w 0xd4402f803701d6 0xa7c0368241032e 0x3344998021016e 0x4f404c80070392) (w 0x1408e8cbb10ee 0x341400c805b0106 0x142c0088009001e 0x25402f8122800b)) (q (w 0x24a4005860902f2 0x98450f802100d2 0x49c26f8877027a 0x341400280590186) (w 0x24fa002c009001e 0x3312003c005002a 0x2600a81431922 0x185c0cb8297023d))) (q (q (w 0x21f402780dd02d6 0x38c00380090956 0x38a003c013000a 0x982004c013006a) (w 0x34140048ce7024e 0x140a180e3000e 0x5431740058026 0x1c2c01f876e800f)) (q (w 0x2600280130eca 0x2e004824b0ca1 0xe84187807f1131 0x1842fa804111f2) (w 0x156438f8d050102 0x1c6439383b9059a 0x58400687130e46 0x2e0058009000a)))) (q (q (q (w 0x1dbc000803b0099 0x1400987650e16 0x8b402280a88003 0x157c04183e30a7a) (w 0x143cd870f0f52 0x412587a50f42 0xaec4ab400f8016 0xdf41e780990c86)) (q (w 0x3c086879f08ee 0x1e6c3d087ad09fe 0x1dfc12587a90e1e 0x3e0058001000a) (w 0x2ac1a885ff02fd 0xf8c0ee853d0c9e 0x14389870d0b9a 0x2722008cb6f0e46))) (q (q (w 0x4438b823f02be 0x1c8c38c87270772 0x14006870d0e26 0x2e007800b0002) (w 0x3e00480c50ca1 0x8742ac842d0e3d 0x1c9c1f782cd0c9a 0x1c6438983b902c2)) (q (w 0x2c007800d0e46 0x29a004c009000a 0x1e6c1f1822d01fa 0x1400680c50f42) (w 0x91c262860c801f 0x20c007879f08ee 0x1e943d6818f0abe 0x1e843d384ff018a)))))) (q (q (q (q (q (w 0x343bf87a90f36 0x2400080050016 0x17346828876801b 0x1f8c10e89130de6) (w 0x2e1c32686a508e2 0x1c9c1f782cd11ba 0x1c8c38c87210772 0x34386870f0e26)) (q (w 0x2400080050016 0x2652004c0430003 0x2e32f80b30206 0x2a006c0ad0a41) (w 0x1405985851a0a 0x3e1c88c8a8017 0x4004800b0eb9 0x1d9405984a48017))) (q (q (w 0x40c43f40118026 0x40098765166e 0x190c45886028037 0x2e544ab83cf07a6) (w 0x44377801b0f3e 0x1e6c3bf80010166 0x4c3b280c5000a 0x1d9406287a506aa)) (q (w 0x339c08e40118026 0x861f189568037 0x255c1e9840501cd 0x190c45880238166) (w 0x1e1c23b83cf004f 0xbe00287830f2e 0x248c2818cbd0465 0x1294016802b0202)))) (q (q (q (w 0xae0598ce701ce 0x229c01183cf0f85 0x38449188650c76 0x1407384a50216) (w 0x14010802f0166 0x2c00480b30022 0x24059801b0002 0x1440d240238002)) (q (w 0x89414586bb0292 0x15c3f689c905ea 0x1f543c787cb0772 0x1404180110abe) (w 0x400580230012 0x314c07c86ba805f 0x14241dc8ae111ba 0x312c3ea878f0f96))) (q (q (w 0x20c00880050abe 0xd601780010046 0x1f2c1668477170d 0x312c3ea80c70f1e) (w 0x1401780350abe 0xbe01180830022 0x237462984a30d75 0x3a01ac50915c2)) (q (w 0xd41788c4b043a 0x339c384864f0bfe 0x1f2c36d82cd0772 0x2b42af87d50f1e) (w 0x440008005005e 0x3e00480230106 0x4668280050d05 0xdc10689850079))))) (q (q (q (q (w 0x90425484950756 0x32ec0668bd700da 0x6c59c8ce701ee 0x8c004800f1a0a) (w 0x260058001000a 0x1c0c142828b0749 0x129425484af08ee 0x844ab87f10252)) (q (w 0x1f8441382cd0166 0x44059801a801f 0x1ea40058005001e 0x4c00487790f26) (w 0x9c24c400f8002 0x338422d401188ee 0x5b443f870301c2 0xb34008880f00a2))) (q (q (w 0x843f88357104e 0x1ea43f087cf0166 0x4c3bc80010f26 0x3c40f80050016) (w 0x2e9403640118012 0x33418a81510fe2 0x32ec09e8127043a 0x209c59c8ce701ee)) (q (w 0x6c06180b30fa2 0x1400780111a0a 0x1de400087930f52 0x1fea004c0130012) (w 0x9e2007c00906aa 0x2f8434786f902da 0x200c01587fd0616 0x82008c7ff0fce)))) (q (q (q (w 0x1e2400780110166 0x1dbc00080050f42 0x3e00580130012 0xc2c50c892f09e9) (w 0x32ec10e81c91006 0x339c07b87fd093e 0x6c05986831672 0x143d087891a0a)) (q (w 0x4c004876f0002 0x562000c00f0016 0x50c006897f01ea 0x1542af82da8013) (w 0x2006c0010017 0x4645cd400f90fa 0x2ce414b822902a6 0x14682842d00da))) (q (q (w 0xa7c007800d002a 0x4c00080e304fa 0x57467c8072800b 0x1400980e30012) (w 0x1615380018002 0x2004c0310001 0x90c000400d85ca 0x4616e8000801f)) (q (w 0x2009c1070001 0xb04000401b81f6 0x8e16180008043 0x2013c2450001) (w 0xb7c000402b991a 0xc62d48000805f 0x201ac4e90001 0x161c000403791ce))))))) (q (q (q (q (q (q (w 0x1600283dc8073 0x201dc0530001 0xc1c000403f967a 0x11618680008087) (w 0x2024c5d90001 0x2f14000404d8622 0x14e3a8800080a3 0x202ac48d0001)) (q (w 0x92400040578d7a 0x16e48c800080b3 0x202fc9f90001 0x3a4000406182aa) (w 0x19e03c800080c7 0x2034c0750001 0x3b4000406d8196 0x1c60d0800080df))) (q (q (w 0x2039c6c70001 0x19ec00040759036 0x1e60e7800080ef 0x203dc7df0001) (w 0x2884000407d835a 0x196032800080ff 0x2040c1110001 0x12c00040858266)) (q (w 0x21e09a80008097 0x65a000c0a10001 0x1fc01d808b819e 0x65c1a181e88077) (w 0x7b401781150a92 0x2d420581370512 0x8419f814b12e2 0x15cc211801307c6)))) (q (q (q (w 0xac3ba800d0956 0x543b5408d8ed6 0xa740358070811f 0xb145db881c80d7) (w 0x2ff437f80130042 0x19c00685590c6e 0xac00c806b00c2 0x1ba006c6c5011a)) (q (w 0x2c046800d004e 0x160f580048017 0x4c407080410095 0x6a402f400d825a) (w 0x6604c80e10256 0x6409780410109 0x126432785c3001a 0x274436a83b908ee))) (q (q (w 0x4a41fa876b0e5e 0x3600580090eea 0x13dc02380ef0009 0x22c44958b4f1376) (w 0x12645c3864311f2 0xee4284835708ee 0x1cbc39e89d10daa 0x245e7800d07ea)) (q (w 0x1645c808f0016 0x10c01589330045 0x26035804f00a6 0x8742d08b8505e1) (w 0x2074015803100a2 0x13c029400d8f4a 0x1aec112805c8033 0x11dc0068bf30032))))) (q (q (q (q (w 0x2ff43f6881d0f4a 0x12b4094806b0ab2 0x2443e400d80ce 0x2c002800d002a) (w 0x65c14c80708013 0x3603580cd022e 0x1152004c0090d89 0x190c34388b10a6a)) (q (w 0x11dc5c383cf05ce 0x1fb440e87a506ae 0x19c2ac863717fa 0x12b409480090016) (w 0x1e00386c5000a 0xbc4004c0411979 0x167438b879f025e 0x193c32285ff0b86))) (q (q (w 0x3841628923079e 0x12404080010006 0x9c036839100be 0x330c681403180ce) (w 0x20407082c51246 0xf4c01580570092 0x2c01884ab006a 0x1c033806d072e)) (q (w 0x245464031800a 0x16742fb85bb05e2 0x400180e1058a 0xe4402f80490102) (w 0x1d45224009804e 0xf4c066808700ae 0xe401a8bf10002 0x1e8400484ab0ffa)))) (q (q (q (w 0x2c01887190fce 0x1c033806d00d6 0x6c0324001800a 0x400a83f300fa) (w 0x2c002806b000e 0x7f426c400180f2 0x1ab4087879e800b 0x1a2003c7a70f5a)) (q (w 0x2e1c3b74009804a 0x1de43bb877d0ed2 0x56296889e8017 0x2d2013c02b00e5) (w 0x1a92018c1a7057e 0x1c64390871700ba 0xd639187271136 0x51c52f804100a5))) (q (q (w 0x1df43b686eb0ed2 0x15745e381970eee 0x4c018875c8083 0x2eba018c0270002) (w 0x4a402c8009000a 0x102002c02b004e 0x14247811b0036 0x9c00980310002)) (q (w 0x2240b340058056 0x1da43b780830aea 0x15742ad80330eda 0x3840948077007e) (w 0x11f400a82628013 0x1df43b686eb0ed2 0x15745e387790eee 0x4c002801b0012)))))) (q (q (q (q (w 0x401380e10062 0x13c04540058056 0x5ac00240098032 0xa242d98394800b) (w 0x36c24a8575130a 0x146c075803d09ce 0xa4010802f00c6 0x142c48983cd003a)) (q (w 0x56000803b0046 0x109c0f684a91511 0x6614480010332 0x1344190854503d9) (w 0x42d983950032 0x2e2b1800a8033 0x9e041846b08e2 0x20c01389230015))) (q (q (w 0x2ac410282130032 0x741e6801505c6 0x5ec28589130052 0xec01082c50046) (w 0x2e00280010056 0x15200ac0250115 0x940b94019805e 0x2aec0438144803b)) (q (w 0x15a42b580970146 0x24a42688b790676 0x1d401a893b075e 0x44c009802d12c2) (w 0x62c00c8175003a 0x140bd8009002a 0xac00580e10002 0x126416c88ea8013)))) (q (q (q (w 0xd441f8017000e 0x304407801300ea 0x5426c80e1043a 0x40bd801b0006) (w 0x14004802b0016 0xac03f40038172 0x26fc33040078006 0x330c21785f7003e)) (q (w 0x134426683ad0aea 0xfc26f821d058a 0x942d8803700ea 0x6c0158013005a) (w 0xfc400780390002 0x1c02680e107a6 0x4002817b0006 0x9f40088140800f))) (q (q (w 0x3c1f8800707e6 0x2ac2001c0050006 0x1602f805b008a 0x14247807b0a21) (w 0x3402b806b0426 0x341403882990636 0xc6c01280030002 0xc68280710532)) (w 0x790002 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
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
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h23 h59 h69 h73 h95 h97 h124 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u5 := (R u69 Z194 69)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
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
  have u120 := (R u128 (R u127 (R u124 Z3295 124) 127) 128)
  have u112 := (R u128 (R u127 (R u124 Z3296 124) 127) 128)
  have u96 := (R u128 (R u127 (R u124 Z3297 124) 127) 128)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2457767 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4138 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z1115 82),(R u98 Z2151 98),Z3620⟩,⟨(R u1 Z423 1),Z1381,Z2343,Z3848⟩,⟨(R u69 Z658 69),(R u34 (R Z1729 u2 2) 34),(R (R Z2748 u119 119) u125 125),Z3956⟩,⟨(R u18 (R u1 Z840 1) 18),(R u98 Z1932 98),Z3317,Z4051⟩⟩,⟨⟨⟨(R u69 (R u65 Z226 65) 69),Z4159,(R u69 (R u65 Z226 65) 69),(R u69 (R u65 Z226 65) 69)⟩,Z1198,Z2200,Z3682⟩,⟨Z519,(R u124 Z1436 124),Z2499,Z3895⟩,⟨Z721,Z1780,Z2878,Z3976⟩,⟨Z952,(R (R Z1983 u47 47) u55 55),Z3395,(R (R Z4070 u96 96) u112 112)⟩⟩,⟨⟨Z300,Z1265,(R u124 Z2257 124),Z3756⟩,⟨Z581,(R (R Z1497 u95 95) u125 125),Z2594,Z3915⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1828 98),Z2958,Z4011⟩,⟨(R u82 Z1007 82),Z2028,Z3465,Z4103⟩⟩,⟨⟨Z378,(R u82 Z1322 82),Z2309,Z3801⟩,⟨Z618,(R (R Z1548 u96 96) u126 126),Z2666,Z3937⟩,⟨Z793,Z1881,(R u63 (R u59 Z3036 59) 63),(R (R Z4033 u23 23) u126 126)⟩,⟨(R u69 Z1065 69),Z2096,Z3561,(R Z4120 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4144,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1156,(R u98 Z2160 98),Z3639⟩,⟨Z462,(R (R Z1393 u95 95) u123 123),Z2364,Z3854⟩,⟨(R Z667 u73 73),(R u98 Z1739 98),Z2755,(R Z3963 u23 23)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1942 98),Z3323,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u69 (R u65 Z233 65) 69),(R Z4166 u126 126),(R u69 (R u65 Z233 65) 69),(R u69 (R u65 Z233 65) 69)⟩,Z1214,(R (R Z2219 u111 111) u123 123),Z3697⟩,⟨Z531,Z1453,Z2525,Z3901⟩,⟨Z726,(R (R Z1796 u67 67) u97 97),(R (R Z2884 u55 55) u64 64),(R Z3981 u23 23)⟩,⟨(R (R Z967 u67 67) u81 81),(R (R Z2008 u111 111) u119 119),Z3420,(R (R Z4075 u96 96) u120 120)⟩⟩,⟨⟨(R (R Z323 u5 5) u23 23),(R (R Z1285 u73 73) u81 81),(R u124 Z2269 124),Z3761⟩,⟨Z588,Z1502,(R Z2617 u55 55),(R Z3922 u23 23)⟩,⟨Z780,(R u98 Z1838 98),(R (R Z2964 u123 123) u125 125),(R (R Z4019 u23 23) u96 96)⟩,⟨Z1023,Z2044,Z3491,Z4107⟩⟩,⟨⟨Z399,(R u82 Z1331 82),(R (R Z2325 u111 111) u125 125),Z3808⟩,⟨Z624,Z1623,(R u124 Z2693 124),(R Z3943 u23 23)⟩,⟨Z797,(R u69 Z1888 69),(R u128 (R u124 Z3109 124) 128),Z4038⟩,⟨(R u18 Z1077 18),(R (R Z2115 u73 73) u97 97),Z3591,Z4125⟩⟩⟩,⟨⟨⟨⟨(R Z164 u2 2),Z4148,(R Z164 u2 2),(R Z164 u2 2)⟩,(R Z1176 u95 95),(R u59 Z2173 59),Z3651⟩,⟨Z498,Z1400,(R (R Z2381 u112 112) u126 126),Z3868⟩,⟨Z701,Z1751,Z2767,Z3967⟩,⟨(R u82 Z910 82),(R u98 Z1949 98),Z3335,Z4060⟩⟩,⟨⟨(R u69 Z244 69),Z1236,Z2224,Z3719⟩,⟨Z548,(R (R Z1471 u31 31) u61 61),(R u34 (R u18 Z2551 18) 34),Z3906⟩,⟨(R (R Z749 u31 31) u47 47),(R u34 Z1803 34),(R u59 Z2916 59),Z3989⟩,⟨(R u18 Z982 18),Z2013,Z3451,Z4081⟩⟩,⟨⟨Z334,(R u18 Z1297 18),Z2285,Z3765⟩,⟨Z595,Z1509,Z2636,Z3926⟩,⟨Z784,Z1854,(R Z2989 u60 60),(R Z4024 u23 23)⟩,⟨Z1051,(R (R Z2063 u112 112) u120 120),Z3505,Z4111⟩⟩,⟨⟨Z403,(R u59 Z1345 59),Z2329,Z3826⟩,⟨Z634,(R (R Z1630 u31 31) u64 64),Z2719,Z3947⟩,⟨Z814,(R u69 Z1898 69),(R u128 (R u124 Z3116 124) 128),Z4042⟩,⟨(R u18 Z1089 18),(R u34 Z2125 34),Z3604,(R Z4129 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4154 u120 120),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1180 u95 95) u119 119),(R u59 Z2186 59),Z3665⟩,⟨Z512,(R u124 Z1424 124),(R (R Z2459 u47 47) u64 64),Z3877⟩,⟨Z716,Z1765,(R (R Z2800 u120 120) u126 126),(R Z3972 u112 112)⟩,⟨Z917,Z1962,Z3343,(R Z4065 u96 96)⟩⟩,⟨⟨(R u69 Z277 69),Z1254,Z2241,Z3738⟩,⟨(R (R Z562 u67 67) u73 73),Z1490,(R u98 (R u82 Z2577 82) 98),Z3911⟩,⟨(R Z772 u111 111),(R u34 Z1814 34),(R u59 Z2928 59),(R Z3999 u112 112)⟩,⟨(R u82 Z997 82),Z2019,Z3460,Z4093⟩⟩,⟨⟨(R u69 Z341 69),(R u18 Z1305 18),(R (R Z2299 u47 47) u61 61),Z3784⟩,⟨Z613,Z1516,(R (R Z2646 u119 119) u123 123),(R Z3931 u112 112)⟩,⟨Z789,(R Z1874 u5 5),(R u63 (R u59 Z3029 59) 63),(R Z4028 u23 23)⟩,⟨Z1058,Z2083,Z3525,Z4116⟩⟩,⟨⟨(R u1 Z411 1),(R Z1362 u31 31),Z2333,Z3830⟩,⟨Z648,(R u34 (R u1 Z1668 1) 34),(R (R Z2726 u55 55) u61 61),(R Z3952 u112 112)⟩,⟨(R (R Z829 u96 96) u112 112),(R u34 Z1911 34),(R (R Z3199 u61 61) u64 64),(R Z4046 u120 120)⟩,⟨(R u82 Z1107 82),(R u34 Z2134 34),Z3616,(R Z4134 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),(R (R Z4140 u112 112) u126 126),(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,(R u82 Z1119 82),(R u98 Z2152 98),Z3632⟩,⟨(R u1 Z424 1),(R (R Z1389 u95 95) u123 123),Z2345,Z3849⟩,⟨(R u69 Z659 69),(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),(R Z3957 u120 120)⟩,⟨(R u18 Z886 18),(R u98 Z1936 98),Z3318,Z4053⟩⟩,⟨⟨⟨(R u69 (R u65 Z227 65) 69),(R Z4161 u126 126),(R u69 (R u65 Z227 65) 69),(R u69 (R u65 Z227 65) 69)⟩,Z1200,Z2205,Z3684⟩,⟨Z522,(R u124 Z1440 124),Z2511,Z3896⟩,⟨Z722,Z1789,(R (R Z2880 u55 55) u64 64),(R Z3977 u120 120)⟩,⟨Z961,(R (R Z1984 u47 47) u55 55),Z3399,(R Z4072 u96 96)⟩⟩,⟨⟨Z305,Z1268,Z2258,Z3758⟩,⟨Z585,(R (R Z1499 u95 95) u125 125),(R u59 Z2596 59),(R Z3917 u126 126)⟩,⟨Z777,(R u98 Z1829 98),(R (R Z2959 u123 123) u125 125),(R Z4015 u126 126)⟩,⟨(R u82 Z1009 82),Z2030,Z3467,Z4104⟩⟩,⟨⟨Z395,(R u82 Z1323 82),Z2311,Z3803⟩,⟨Z619,(R (R Z1552 u96 96) u126 126),(R Z2671 u60 60),(R Z3939 u126 126)⟩,⟨Z794,(R u69 Z1882 69),(R u63 (R u59 Z3037 59) 63),Z4034⟩,⟨(R u69 Z1069 69),Z2102,Z3572,Z4121⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4145 u120 120),(R u1 Z101 1),(R u1 Z101 1)⟩,Z1158,(R u98 Z2161 98),Z3641⟩,⟨(R Z483 u2 2),Z1394,(R (R Z2376 u112 112) u126 126),Z3857⟩,⟨Z681,(R u98 Z1740 98),Z2756,Z3964⟩,⟨(R u82 Z906 82),(R u98 Z1943 98),Z3325,Z4057⟩⟩,⟨⟨(R u69 (R u65 Z237 65) 69),(R (R Z1230 u96 96) u120 120),(R (R Z2221 u111 111) u123 123),Z3703⟩,⟨Z536,Z1455,(R (R Z2537 u81 81) u97 97),Z3902⟩,⟨Z735,Z1799,Z2912,Z3983⟩,⟨(R (R Z969 u67 67) u81 81),(R (R Z2009 u111 111) u119 119),Z3427,(R Z4076 u96 96)⟩⟩,⟨⟨(R u69 Z328 69),(R (R Z1286 u73 73) u81 81),(R Z2271 u112 112),Z3762⟩,⟨Z590,Z1503,Z2623,Z3923⟩,⟨Z781,(R u98 Z1839 98),Z2965,(R Z4020 u23 23)⟩,⟨Z1032,(R (R Z2058 u112 112) u120 120),Z3493,Z4108⟩⟩,⟨⟨Z400,(R u82 Z1332 82),(R (R Z2326 u111 111) u125 125),Z3809⟩,⟨Z628,(R Z1627 u31 31),(R Z2696 u120 120),Z3944⟩,⟨Z804,Z1892,(R u128 (R u124 Z3110 124) 128),Z4039⟩,⟨(R u18 Z1081 18),(R (R Z2116 u73 73) u97 97),Z3594,Z4126⟩⟩⟩,⟨⟨⟨⟨(R Z165 u2 2),(R Z4151 u126 126),(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1177 u95 95) u119 119),(R u59 Z2178 59),Z3654⟩,⟨Z501,Z1406,Z2450,Z3873⟩,⟨Z707,Z1752,Z2768,Z3969⟩,⟨(R u82 Z912 82),(R u98 Z1950 98),Z3337,(R Z4061 u120 120)⟩⟩,⟨⟨Z247,Z1242,Z2228,Z3726⟩,⟨Z557,(R (R Z1473 u31 31) u61 61),(R u34 (R u18 Z2557 18) 34),Z3907⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 Z1810 34),Z2922,Z3993⟩,⟨(R u18 Z983 18),Z2014,Z3452,Z4083⟩⟩,⟨⟨Z335,(R u18 Z1299 18),Z2294,Z3767⟩,⟨Z597,Z1510,(R (R Z2641 u119 119) u123 123),Z3928⟩,⟨Z785,Z1855,(R u124 Z2994 124),(R (R Z4025 u23 23) u112 112)⟩,⟨(R u69 Z1052 69),Z2064,Z3517,(R Z4113 u126 126)⟩⟩,⟨⟨Z404,(R u59 Z1350 59),Z2330,Z3827⟩,⟨Z637,(R (R Z1631 u31 31) u64 64),(R (R Z2721 u55 55) u61 61),Z3949⟩,⟨(R (R Z826 u96 96) u112 112),(R Z1899 u97 97),(R u124 Z3117 124),Z4043⟩,⟨(R u18 Z1094 18),(R u34 Z2126 34),Z3613,Z4130⟩⟩⟩,⟨⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4155,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2190 59),Z3668⟩,⟨Z513,Z1428,(R (R Z2460 u47 47) u64 64),Z3878⟩,⟨Z718,Z1770,(R (R Z2801 u120 120) u126 126),Z3973⟩,⟨(R Z938 u23 23),Z1971,Z3352,(R Z4067 u96 96)⟩⟩,⟨⟨(R u69 Z281 69),Z1259,(R Z2247 u60 60),Z3739⟩,⟨(R (R Z564 u67 67) u73 73),(R Z1494 u95 95),(R u98 (R u82 Z2583 82) 98),Z3912⟩,⟨(R (R Z773 u95 95) u111 111),Z1824,Z2946,Z4005⟩,⟨(R u82 Z998 82),Z2020,Z3462,(R Z4095 u120 120)⟩⟩,⟨⟨(R u69 Z342 69),(R u18 Z1306 18),(R (R Z2300 u47 47) u61 61),Z3794⟩,⟨Z614,Z1525,Z2647,Z3934⟩,⟨Z790,(R Z1875 u5 5),(R u63 (R u59 Z3030 59) 63),(R Z4029 u23 23)⟩,⟨(R u69 Z1059 69),Z2088,Z3553,Z4117⟩⟩,⟨⟨(R u1 Z415 1),Z1369,Z2335,Z3831⟩,⟨(R u69 Z652 69),(R u34 (R u1 Z1669 1) 34),Z2733,Z3953⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),(R (R Z3200 u61 61) u64 64),Z4047⟩,⟨(R u82 Z1109 82),(R u34 Z2137 34),Z3617,(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z89 1),Z4141,(R u1 Z89 1),(R u1 Z89 1)⟩,(R u82 Z1120 82),(R u98 Z2154 98),Z3633⟩,⟨(R u1 Z426 1),(R (R Z1390 u95 95) u123 123),Z2351,Z3850⟩,⟨Z660,(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3958⟩,⟨(R u18 Z887 18),(R u98 Z1937 98),Z3319,Z4054⟩⟩,⟨⟨⟨(R u69 (R u65 Z231 65) 69),(R Z4162 u120 120),(R u69 (R u65 Z231 65) 69),(R u69 (R u65 Z231 65) 69)⟩,Z1202,Z2211,Z3686⟩,⟨Z525,(R Z1441 u96 96),Z2512,Z3897⟩,⟨Z723,(R (R Z1794 u67 67) u97 97),(R (R Z2881 u55 55) u64 64),Z3978⟩,⟨(R (R Z964 u67 67) u81 81),(R (R Z2005 u111 111) u119 119),Z3405,(R Z4073 u96 96)⟩⟩,⟨⟨Z309,Z1274,(R u124 Z2259 124),Z3759⟩,⟨Z586,Z1500,(R u59 Z2602 59),Z3918⟩,⟨Z778,(R u98 Z1836 98),(R (R Z2960 u123 123) u125 125),(R Z4017 u23 23)⟩,⟨(R u82 Z1011 82),Z2031,Z3488,(R Z4105 u112 112)⟩⟩,⟨⟨Z396,(R u82 Z1325 82),(R (R Z2323 u111 111) u125 125),Z3805⟩,⟨Z621,Z1617,(R u124 Z2681 124),Z3940⟩,⟨Z795,Z1886,(R (R u59 Z3042 59) u60 60),(R Z4035 u96 96)⟩,⟨(R Z1071 u81 81),(R (R Z2112 u73 73) u97 97),Z3579,(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z113,(R Z4146 u120 120),Z113,Z113⟩,Z1161,Z2166,Z3642⟩,⟨(R Z484 u2 2),Z1395,(R (R Z2378 u112 112) u126 126),Z3861⟩,⟨Z694,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2761,Z3965⟩,⟨(R u82 Z907 82),(R u98 Z1944 98),Z3327,Z4058⟩⟩,⟨⟨(R u69 (R u65 Z238 65) 69),(R (R Z1234 u96 96) u120 120),(R (R Z2222 u111 111) u123 123),Z3706⟩,⟨Z544,(R (R Z1469 u31 31) u61 61),(R (R Z2538 u81 81) u97 97),(R Z3903 u96 96)⟩,⟨(R (R Z747 u31 31) u47 47),(R u34 Z1801 34),(R u59 Z2914 59),Z3985⟩,⟨Z970,(R (R Z2010 u111 111) u119 119),Z3434,(R (R Z4078 u96 96) u126 126)⟩⟩,⟨⟨(R u69 Z329 69),Z1288,Z2276,Z3763⟩,⟨Z593,Z1504,Z2624,Z3924⟩,⟨Z782,Z1850,Z2971,(R Z4022 u23 23)⟩,⟨(R (R Z1044 u5 5) u23 23),(R (R Z2061 u112 112) u120 120),Z3495,Z4109⟩⟩,⟨⟨Z401,Z1337,(R Z2327 u125 125),Z3813⟩,⟨Z630,(R (R Z1628 u31 31) u64 64),Z2700,Z3945⟩,⟨Z805,(R u69 Z1893 69),(R u128 (R u124 Z3114 124) 128),Z4040⟩,⟨(R u18 Z1087 18),Z2117,Z3595,Z4127⟩⟩⟩,⟨⟨⟨⟨Z184,(R Z4152 u126 126),Z184,Z184⟩,(R Z1178 u119 119),(R u59 Z2180 59),Z3661⟩,⟨(R (R Z509 u66 66) u73 73),Z1411,(R (R Z2456 u47 47) u64 64),Z3874⟩,⟨Z713,Z1753,Z2778,Z3970⟩,⟨(R u82 Z914 82),Z1955,Z3339,Z4062⟩⟩,⟨⟨(R u69 Z275 69),Z1247,Z2230,Z3733⟩,⟨(R (R Z559 u67 67) u73 73),Z1478,(R u34 (R u18 Z2560 18) 34),Z3908⟩,⟨Z751,(R u34 Z1811 34),(R u59 Z2926 59),Z3995⟩,⟨(R u18 Z985 18),Z2016,Z3456,(R Z4085 u112 112)⟩⟩,⟨⟨Z336,(R u18 Z1302 18),(R (R Z2297 u47 47) u61 61),Z3773⟩,⟨Z598,Z1513,(R (R Z2642 u119 119) u123 123),Z3929⟩,⟨Z786,Z1860,(R u124 Z2995 124),(R Z4026 u23 23)⟩,⟨Z1053,Z2070,Z3521,Z4114⟩⟩,⟨⟨Z405,(R u59 Z1351 59),Z2331,Z3828⟩,⟨(R u69 Z646 69),(R u34 (R u1 Z1663 1) 34),(R (R Z2722 u55 55) u61 61),Z3950⟩,⟨(R (R Z827 u96 96) u112 112),Z1905,(R u124 (R Z3121 u123 123) 124),Z4044⟩,⟨(R u18 Z1095 18),(R u34 Z2131 34),Z3614,(R Z4132 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z221 65) 69),(R Z4157 u126 126),(R u69 (R u65 Z221 65) 69),(R u69 (R u65 Z221 65) 69)⟩,Z1182,(R Z2192 u47 47),Z3670⟩,⟨Z517,(R u124 Z1429 124),(R Z2461 u64 64),Z3879⟩,⟨Z719,Z1777,(R (R Z2805 u120 120) u126 126),Z3974⟩,⟨Z948,(R (R Z1979 u47 47) u55 55),Z3357,(R Z4068 u96 96)⟩⟩,⟨⟨(R u69 Z282 69),Z1260,(R u124 Z2252 124),Z3741⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),(R u98 (R u82 Z2586 82) 98),Z3913⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1826 98),Z2947,Z4007⟩,⟨(R u82 Z999 82),Z2021,Z3463,Z4097⟩⟩,⟨⟨Z346,(R u82 Z1316 82),(R (R Z2302 u47 47) u61 61),Z3799⟩,⟨Z616,Z1532,Z2653,Z3935⟩,⟨Z791,(R Z1877 u5 5),(R u63 (R u59 Z3031 59) 63),(R (R Z4030 u23 23) u120 120)⟩,⟨(R u69 Z1063 69),Z2091,Z3559,Z4118⟩⟩,⟨⟨(R u1 Z420 1),Z1370,Z2339,Z3832⟩,⟨(R u69 Z653 69),(R u34 Z1714 34),Z2745,Z3954⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1918 34),(R (R Z3201 u61 61) u64 64),(R Z4049 u126 126)⟩,⟨(R u82 Z1113 82),(R u98 Z2145 98),Z3618,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z92 1),Z4142,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1121 82),(R u98 Z2157 98),Z3635⟩,⟨Z429,(R (R Z1392 u95 95) u123 123),Z2362,Z3852⟩,⟨(R u69 Z664 69),(R u98 Z1737 98),Z2753,(R Z3960 u126 126)⟩,⟨(R u18 Z890 18),(R u98 Z1938 98),Z3321,Z4055⟩⟩,⟨⟨⟨(R u69 (R u65 Z232 65) 69),(R (R Z4164 u120 120) u126 126),(R u69 (R u65 Z232 65) 69),(R u69 (R u65 Z232 65) 69)⟩,Z1211,(R (R Z2217 u111 111) u123 123),Z3688⟩,⟨Z529,Z1447,Z2513,(R Z3900 u23 23)⟩,⟨Z724,(R (R Z1795 u67 67) u97 97),(R (R Z2883 u55 55) u64 64),(R Z3980 u126 126)⟩,⟨(R (R Z966 u67 67) u81 81),(R Z2006 u111 111),Z3417,(R Z4074 u96 96)⟩⟩,⟨⟨Z318,(R (R Z1282 u73 73) u81 81),(R u124 Z2265 124),Z3760⟩,⟨Z587,Z1501,(R u59 Z2608 59),Z3919⟩,⟨Z779,(R u98 Z1837 98),(R (R Z2961 u123 123) u125 125),(R Z4018 u23 23)⟩,⟨(R u82 Z1012 82),Z2041,Z3489,Z4106⟩⟩,⟨⟨Z398,(R u82 Z1328 82),(R Z2324 u111 111),Z3806⟩,⟨Z622,Z1620,(R u124 Z2682 124),Z3941⟩,⟨Z796,(R u69 Z1887 69),(R u128 (R u124 Z3108 124) 128),Z4036⟩,⟨Z1076,(R (R Z2114 u73 73) u97 97),Z3589,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z150,Z4147,Z150,Z150⟩,Z1167,Z2170,Z3644⟩,⟨Z497,Z1399,(R (R Z2379 u112 112) u126 126),Z3866⟩,⟨Z695,Z1746,Z2762,(R Z3966 u96 96)⟩,⟨(R u82 Z909 82),(R u98 Z1948 98),Z3328,Z4059⟩⟩,⟨⟨(R u69 (R u65 Z239 65) 69),Z1235,Z2223,Z3716⟩,⟨Z545,(R (R Z1470 u31 31) u61 61),(R (R Z2539 u81 81) u97 97),Z3904⟩,⟨(R (R Z748 u31 31) u47 47),(R u34 Z1802 34),(R u59 Z2915 59),(R Z3987 u96 96)⟩,⟨(R u18 Z981 18),Z2011,Z3439,Z4079⟩⟩,⟨⟨(R u69 Z330 69),(R u18 Z1290 18),Z2283,Z3764⟩,⟨Z594,Z1507,Z2630,(R Z3925 u96 96)⟩,⟨Z783,Z1852,Z2972,(R Z4023 u23 23)⟩,⟨(R (R Z1046 u5 5) u23 23),(R (R Z2062 u112 112) u120 120),Z3496,(R Z4110 u120 120)⟩⟩,⟨⟨Z402,Z1341,(R (R Z2328 u111 111) u125 125),Z3823⟩,⟨Z631,(R (R Z1629 u31 31) u64 64),Z2710,(R Z3946 u96 96)⟩,⟨Z808,(R u69 Z1894 69),(R u128 (R u124 Z3115 124) 128),(R Z4041 u112 112)⟩,⟨(R u18 Z1088 18),(R u34 Z2119 34),Z3596,Z4128⟩⟩⟩,⟨⟨⟨⟨Z185,Z4153,Z185,Z185⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2184 59),Z3663⟩,⟨(R (R Z510 u66 66) u73 73),Z1423,(R (R Z2458 u47 47) u64 64),Z3875⟩,⟨Z715,Z1764,Z2789,Z3971⟩,⟨(R u82 (R (R Z916 u66 66) u81 81) 82),Z1958,Z3341,(R Z4064 u126 126)⟩⟩,⟨⟨(R u69 Z276 69),Z1248,Z2236,Z3735⟩,⟨(R (R Z560 u67 67) u73 73),Z1479,(R u34 (R u18 Z2561 18) 34),(R Z3909 u112 112)⟩,⟨(R Z771 u95 95),(R u34 Z1813 34),(R u59 Z2927 59),Z3997⟩,⟨(R u18 Z986 18),Z2017,Z3458,Z4091⟩⟩,⟨⟨(R u69 Z340 69),(R u18 Z1303 18),(R Z2298 u47 47),Z3774⟩,⟨Z599,Z1515,(R (R Z2645 u119 119) u123 123),Z3930⟩,⟨Z787,Z1866,(R Z3016 u126 126),(R Z4027 u23 23)⟩,⟨(R u69 Z1057 69),Z2076,Z3524,(R Z4115 u112 112)⟩⟩,⟨⟨(R u1 Z408 1),(R u59 Z1357 59),Z2332,Z3829⟩,⟨Z647,(R u34 (R u1 Z1666 1) 34),(R (R Z2724 u55 55) u61 61),Z3951⟩,⟨(R (R Z828 u96 96) u112 112),(R u34 Z1910 34),(R (R Z3198 u61 61) u64 64),Z4045⟩,⟨(R u82 Z1103 82),(R u34 Z2132 34),Z3615,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u69 (R u65 Z225 65) 69),(R Z4158 u120 120),(R u69 (R u65 Z225 65) 69),(R u69 (R u65 Z225 65) 69)⟩,Z1197,Z2198,Z3680⟩,⟨Z518,(R u124 Z1430 124),Z2488,Z3881⟩,⟨Z720,Z1778,Z2875,Z3975⟩,⟨Z950,(R (R Z1982 u47 47) u55 55),Z3385,(R Z4069 u96 96)⟩⟩,⟨⟨Z288,Z1262,Z2253,Z3745⟩,⟨Z575,(R (R Z1496 u95 95) u125 125),(R u98 (R u82 Z2587 82) 98),(R Z3914 u120 120)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1827 98),Z2948,(R Z4009 u120 120)⟩,⟨(R u82 Z1000 82),Z2025,Z3464,(R Z4101 u126 126)⟩⟩,⟨⟨Z377,(R u82 Z1319 82),Z2307,Z3800⟩,⟨Z617,Z1534,Z2654,(R Z3936 u120 120)⟩,⟨Z792,Z1880,(R u63 (R u59 Z3035 59) 63),(R Z4031 u23 23)⟩,⟨Z1064,Z2093,Z3560,Z4119⟩⟩,⟨⟨(R u1 Z421 1),Z1375,Z2341,Z3847⟩,⟨Z654,(R u34 Z1720 34),(R (R Z2747 u119 119) u125 125),Z3955⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1922 34),(R Z3203 u64 64),(R Z4050 u96 96)⟩,⟨(R u82 Z1114 82),(R u98 Z2148 98),Z3619,(R (R Z4137 u112 112) u120 120)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
