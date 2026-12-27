import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s2082665 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 11879686315) (lf 7718215763) (lf 139104127525053)) (node (lf 1187857) (lf 1482805) (lf 14832803997) (lf 3162407)) (node (lf 1269787) (lf 68723839311917) (lf 129758144315562) (lf 3342697)) (node (lf 105563922038928) (lf 7047159881) (lf 134156727894194) (lf 131951865233436))) (node (node (lf 13355835527) (lf 792729753094504590) (lf 14832836821) (lf 14093889000144529899582)) (node (lf 7674638256168252850312) (lf 16443220149) (lf 133606435250403) (lf 3391803)) (node (lf 33537051025421) (lf 139101174472885) (lf 130307900154029) (lf 3309941)) (node (lf 1384489) (lf 15772246155) (lf 139104933028021) (lf 1982578))) (node (node (lf 2885902347) (lf 62126769446953) (lf 1777753) (lf 3293443)) (node (lf 14161240211) (lf 136902151184537) (lf 1908841) (lf 3293509)) (node (lf 8117414157133615939724) (lf 1581121) (lf 909415) (lf 3359103)) (node (lf 12416524425) (lf 14027432077) (lf 113643749955258445950943320) (lf 131956831289446))) (node (node (lf 918820095555379338) (lf 132503030833297) (lf 1810635) (lf 3326235)) (node (lf 1253401) (lf 103366643826858) (lf 136904835670185) (lf 3318163)) (node (lf 4362346513) (lf 1745097) (lf 132507057856689) (lf 133050571571216)) (node (lf 129204361715851) (lf 663629) (lf 8255266875) (lf 129204361715851)))) (node (node (node (lf 9799024774) (lf 12685025453) (lf 16309199059) (lf 139104060407996)) (node (lf 88520417992845) (lf 7852204085) (lf 139103053717661) (lf 3326251)) (node (lf 3959644179) (lf 95507501207548606221221916) (lf 68727060930667) (lf 3539307)) (node (lf 1482925) (lf 15638012103) (lf 68727597867123) (lf 1425454))) (node (node (lf 7305658333200028598407) (lf 96218677297294) (lf 14832803989) (lf 8658067521)) (node (lf 1812127763) (lf 35737953542169) (lf 1892455) (lf 3277117)) (node (lf 85837127663781805736280076) (lf 139100905971869) (lf 139104127393965) (lf 3408249)) (node (lf 3825606697) (lf 7315497035) (lf 1117027414004367540) (lf 126456320278586))) (node (node (lf 13624254603) (lf 91882494582086001678942224) (lf 729113) (lf 3514795)) (node (lf 99516339658901) (lf 1116994424494424216) (lf 13282160193960348811304) (lf 3342667)) (node (lf 1288047087359016974) (lf 96718788228421268019740704) (lf 62129856946281) (lf 3473791)) (node (lf 1400875) (lf 8707854109071898132620) (lf 136905641238745) (lf 131957099724906))) (node (node (lf 3154255887) (lf 132504104607889) (lf 1728715) (lf 3359007)) (node (lf 119307817394327) (lf 102816283967642) (lf 1925227) (lf 3473761)) (node (lf 2214830097) (lf 598087) (lf 132506990543024) (lf 1245208)) (node (lf 1053937981860438154) (lf 663569) (lf 68727732019293) (lf 1053937981860438154)))) (node (node (node (lf 1543626759) (lf 15906349229) (lf 1744981) (lf 1056879)) (node (lf 97316510998665) (lf 12416622771) (lf 1585337443753328720) (lf 3522863)) (node (lf 10537361555) (lf 106115557187741) (lf 13429734148749316948012) (lf 3375473)) (node (lf 1324114368224616454) (lf 14564270217) (lf 13724936101522781667380) (lf 128654538260526))) (node (node (lf 92919001391241) (lf 26941189333009) (lf 5973270551) (lf 1056881)) (node (lf 5570256915) (lf 66524816023577) (lf 108203214782563297027211302) (lf 3440961)) (node (lf 86322065875085) (lf 9298010295745849426076) (lf 1135039063399170220) (lf 3539321)) (node (lf 7046897705) (lf 7315628109) (lf 8121147495) (lf 136351925076026))) (node (node (lf 11476885643) (lf 106114751783081) (lf 136903762026649) (lf 3293449)) (node (lf 954862087250813074) (lf 67623924883483) (lf 132506789404873) (lf 3539279)) (node (lf 1318945) (lf 106115490054320) (lf 62129856716849) (lf 85771570872336)) (node (lf 10994736874783114616842) (lf 7449747471) (lf 136905574121656) (lf 133057014022256))) (node (node (lf 122887) (lf 1466419) (lf 1810525) (lf 3490079)) (node (lf 119307280490633) (lf 35738222026781) (lf 109412288176133265261412394) (lf 3162467)) (node (lf 4362346513) (lf 127007083520135) (lf 64329148555315) (lf 128653061865496)) (node (lf 4094009387) (lf 7583965201) (lf 114852675792889672658419804) (lf 4094009387)))) (node (node (node (lf 11208302727) (lf 91277957943850287122169870) (lf 7852499029) (lf 1007679)) (node (lf 6493974569610265067656) (lf 12685090997) (lf 1585337443484827680) (lf 3326259)) (node (lf 12550627475) (lf 103916399599773) (lf 132507057873101) (lf 3506545)) (node (lf 95668787273862) (lf 7181279307) (lf 139104664576213) (lf 1572928))) (node (node (lf 1138699) (lf 62125695688721) (lf 1540295949653000262) (lf 3187075)) (node (lf 10403111059) (lf 136902151184565) (lf 127558852821158) (lf 3547567)) (node (lf 121508719730837) (lf 532543) (lf 7584210991) (lf 3391869)) (node (lf 15637749927) (lf 15906480331) (lf 974951) (lf 131954281152576))) (node (node (lf 86321394720907) (lf 132504104607919) (lf 136354006204568) (lf 3522833)) (node (lf 204823) (lf 103916399648939) (lf 128108608430249) (lf 3424599)) (node (lf 270365) (lf 869298094524989600) (lf 111225898279995991999184944) (lf 105562780467216)) (node (lf 102815948431499) (lf 1504262754050588686) (lf 8389615723) (lf 138555109113976))) (node (node (lf 79174434898054) (lf 133602810945683) (lf 6241755165) (lf 3227941)) (node (lf 7969822190145161576596) (lf 68723570860061) (lf 130307900137643) (lf 3506535)) (node (lf 106113677861009) (lf 5436416071) (lf 134706483716275) (lf 102265050841116)) (node (lf 7315267629) (lf 114912656949392) (lf 114852675792886373586534460) (lf 7315267629))))) (node (node (node (node (lf 1138823) (lf 12684992683) (lf 5704933395) (lf 139104597410012)) (node (lf 82209907356971112272592904) (lf 3825639475) (lf 16980353229) (lf 3326247)) (node (lf 1946378259) (lf 68723839311901) (lf 1062978719843958954) (lf 3359083)) (node (lf 160532187676712) (lf 5973286921) (lf 134156727763122) (lf 133051376877596))) (node (node (lf 11208417415) (lf 96768768688294) (lf 16443449557) (lf 8658067577)) (node (lf 7674638256168252833928) (lf 16443154581) (lf 15705358563) (lf 3506491)) (node (lf 51131384569883) (lf 106115557073053) (lf 139104396091597) (lf 3342709)) (node (lf 3825541159) (lf 128656552321162) (lf 136905641074869) (lf 2031736))) (node (node (lf 5033385995) (lf 62125695639569) (lf 729173) (lf 3326211)) (node (lf 14161436819) (lf 136901614182553) (lf 66528037642343) (lf 3342661)) (node (lf 8117414155484147122316) (lf 35738222010417) (lf 7449927727) (lf 3383707)) (node (lf 15637881001) (lf 15906611405) (lf 113643749955258445950943288) (lf 133056342933606))) (node (node (lf 918828891648401546) (lf 106114751733905) (lf 1810587) (lf 3391773)) (node (lf 84628054252200188107210772) (lf 103366643826842) (lf 1080992019110232232) (lf 3375457)) (node (lf 270353) (lf 1745101) (lf 132506789224625) (lf 136349106503696)) (node (lf 129205167022219) (lf 7583965261) (lf 2072701) (lf 129205167022219)))) (node (node (node (lf 1105927) (lf 11879686285) (lf 14295916691) (lf 1139544861982818492)) (node (lf 88520417992841) (lf 4094074901) (lf 139103053652125) (lf 3359023)) (node (lf 3959644171) (lf 95509714816837451367415836) (lf 68726792478765) (lf 3244397)) (node (lf 12081004712) (lf 14564335817) (lf 68727597867093) (lf 102266258800686))) (node (node (lf 9740205152083657170950) (lf 1450033) (lf 16443416725) (lf 8658034801)) (node (lf 3422740499) (lf 66524816023605) (lf 57731273482311) (lf 3350935)) (node (lf 85837127663781805736230924) (lf 139100905906333) (lf 1135039063399415980) (lf 3424633)) (node (lf 3288670217) (lf 6241787981) (lf 1135041812513849524) (lf 128655343566906))) (node (node (lf 10403045515) (lf 106114751783085) (lf 8120901657) (lf 3547567)) (node (lf 117108525703317) (lf 1531963) (lf 13282196222757367775272) (lf 3359055)) (node (lf 1288063580436119574) (lf 106115557171377) (lf 62129856946257) (lf 3506559)) (node (lf 32438747504683) (lf 5436432455) (lf 136905641238713) (lf 133056611369066))) (node (node (lf 139279) (lf 8855301943827497320616) (lf 1728667) (lf 3408159)) (node (lf 101715631349909) (lf 1548349) (lf 67627280851019) (lf 3490145)) (node (lf 4362346525) (lf 6912811079) (lf 132506722107568) (lf 102264782405656)) (node (lf 1053944578930204810) (lf 7583965201) (lf 68727731888189) (lf 1053944578930204810)))) (node (node (node (lf 2617434119) (lf 15906218125) (lf 5973385299) (lf 1056831)) (node (lf 97317584773261) (lf 12685058227) (lf 1585317652275527712) (lf 3211569)) (node (lf 102814874558603) (lf 139101174472891) (lf 13429788191944845393964) (lf 3408241)) (node (lf 96218610196615) (lf 15638012041) (lf 139104933028083) (lf 131953073193006))) (node (node (lf 110511187435657) (lf 62125695688745) (lf 7986683927) (lf 8657969217)) (node (lf 10403094675) (lf 11511056563710483300376) (lf 128108608643239) (lf 3473729)) (node (lf 103914386186389) (lf 9298023808193998979228) (lf 7584211051) (lf 3187075)) (node (lf 11879653543) (lf 6241755149) (lf 991351) (lf 138550948364346))) (node (node (lf 13624500363) (lf 97318524493969) (lf 136903761928345) (lf 3244301)) (node (lf 954862087519248530) (lf 94905178124558541550665770) (lf 132506789404841) (lf 3162451)) (node (lf 2214830105) (lf 106115490054304) (lf 62129722499121) (lf 95667175669776)) (node (lf 10994736881380184383498) (lf 7449665551) (lf 136905573990584) (lf 136355548954736))) (node (node (lf 385039) (lf 1378164161628233746) (lf 8389369941) (lf 3522847)) (node (lf 119307817394313) (lf 68723839311931) (lf 109412288176132714901618730) (lf 3359079)) (node (lf 88521223381137) (lf 15436677319) (lf 111830139851395719213367378) (lf 131951596797976)) (node (lf 3020251149) (lf 132505178579089) (lf 114852675792889672658419772) (lf 3020251149)))) (node (node (node (lf 13355786375) (lf 91277957943850287122137102) (lf 7852433429) (lf 974959)) (node (lf 7674566190327676371080) (lf 12416622741) (lf 1859683) (lf 3211577)) (node (lf 12550627467) (lf 139100906021037) (lf 132507057873069) (lf 3539313)) (node (lf 126455515512999) (lf 7181262859) (lf 139104664576181) (lf 1884262))) (node (node (lf 1006739467) (lf 35737416605713) (lf 1540295949653000214) (lf 3195139)) (node (lf 12013723795) (lf 136901614280857) (lf 1044962122311188646) (lf 3178821)) (node (lf 6936696433977169445004) (lf 4228341807) (lf 7449960551) (lf 3416479)) (node (lf 12416589993) (lf 13758980237) (lf 2039929) (lf 136352327729216))) (node (node (lf 112709673787531) (lf 132503030849681) (lf 136354006106264) (lf 3424537)) (node (lf 188435) (lf 103916399648923) (lf 136905372803273) (lf 3490135)) (node (lf 2214797329) (lf 696397) (lf 111225898279995991998988336) (lf 126453501706256)) (node (lf 129205167038635) (lf 1504262754050555918) (lf 8389615675) (lf 129205167038635))) (node (node (lf 95667176464522) (lf 133603213598867) (lf 8389369885) (lf 3260709)) (node (lf 7969822186296669536392) (lf 35738221977629) (lf 129207851638955) (lf 3539303)) (node (lf 88521156264080) (lf 4899528713) (lf 134706483585203) (lf 105563585773596)) (node (lf 4094009357) (lf 131955422757008) (lf 139104664527069) (lf 4094009357))))) (node (node (node (node (lf 1204359) (lf 11611234445) (lf 7718199315) (lf 139104597409980)) (node (lf 82209907429036952849072140) (lf 7852171315) (lf 14832738461) (lf 3162411)) (node (lf 1946378251) (lf 68723570810909) (lf 129207784521898) (lf 3391851)) (node (lf 1417385) (lf 14027399367) (lf 133605831098546) (lf 136349911810076))) (node (node (lf 13355901063) (lf 96768768688270) (lf 14564368533) (lf 8658067569)) (node (lf 1543675923) (lf 9002857885867424759956) (lf 16242229475) (lf 3522875)) (node (lf 51131384569869) (lf 139101174472877) (lf 139104396091565) (lf 3252619)) (node (lf 2751782921) (lf 1679437) (lf 139104664330421) (lf 2064508))) (node (node (lf 5033517067) (lf 62126769446929) (lf 729161) (lf 3350935)) (node (lf 7748434236364146507923) (lf 864792845361676440) (lf 66528037642313) (lf 3162443)) (node (lf 8117414157133615890572) (lf 96718788228421268288241696) (lf 909359) (lf 3408255)) (node (lf 15637749897) (lf 14832738445) (lf 113643749955258445950812216) (lf 136354877866086))) (node (node (lf 918828892453707914) (lf 132504104607913) (lf 14832787659) (lf 3490077)) (node (lf 84628054252200188107210760) (lf 103366643761306) (lf 1117020816129196200) (lf 3408225)) (node (lf 532513) (lf 14228750536) (lf 132506990739664) (lf 138548129792016)) (node (lf 837765199746654346) (lf 663625) (lf 68727732084829) (lf 837765199746654346)))) (node (node (node (lf 1006706695) (lf 15906250925) (lf 16309182611) (lf 1056891)) (node (lf 114908697059465) (lf 7852236853) (lf 1135028616360984732) (lf 3457327)) (node (lf 10404224881745549475850) (lf 106115557187765) (lf 68727060930637) (lf 3309933)) (node (lf 1368103) (lf 15638077641) (lf 68727597867061) (lf 105564793733166))) (node (node (lf 84122371432583) (lf 35737416622125) (lf 9003002018649834406036) (lf 1056889)) (node (lf 5570224147) (lf 35737953443865) (lf 108203214782563847118798918) (lf 3375425)) (node (lf 103914654638235) (lf 7084401006900703232156) (lf 1080994218401956012) (lf 3449251)) (node (lf 7046832169) (lf 7315529805) (lf 1135043461982617780) (lf 131953878499386))) (node (node (lf 11476787339) (lf 97318524526737) (lf 8120901705) (lf 3383707)) (node (lf 117110136316053) (lf 67624059232299) (lf 13282196226605859799080) (lf 3457359)) (node (lf 1288063580436119566) (lf 106115557105825) (lf 62129856913489) (lf 3539327)) (node (lf 32438747488267) (lf 7449747527) (lf 136904835801273) (lf 136355146301546))) (node (node (lf 3154255887) (lf 8855234388183685070992) (lf 1663131) (lf 3440927)) (node (lf 119307817394325) (lf 35738222026805) (lf 67627146371115) (lf 3514795)) (node (lf 2214797329) (lf 843847) (lf 1990771) (lf 105563317338136)) (node (lf 1417261) (lf 7583965261) (lf 68727329235005) (lf 1417261)))) (node (node (node (lf 9597689991) (lf 8707709976289488486540) (lf 6241820755) (lf 1007735)) (node (lf 114909770817673) (lf 12148170901) (lf 1585337443753328672) (lf 3244337)) (node (lf 10537361547) (lf 103916399665309) (lf 13429788193594314162220) (lf 3457393)) (node (lf 127005338443943) (lf 8560262142083443769480) (lf 136905641320661) (lf 136351119769646))) (node (node (lf 110512261177481) (lf 35737416622097) (lf 5570617367) (lf 1056833)) (node (lf 12013707411) (lf 11511308765289616048152) (lf 128108608413863) (lf 3506497)) (node (lf 121508719763613) (lf 4362592315) (lf 7584211047) (lf 3219847)) (node (lf 12416524455) (lf 14027432139) (lf 7986896999) (lf 126456722931776))) (node (node (lf 7453250302387237781643) (lf 132503030849705) (lf 136354006204616) (lf 3457297)) (node (lf 1237015) (lf 94905178124558541550665754) (lf 136904835915977) (lf 3342675)) (node (lf 2214830097) (lf 106115489988768) (lf 62129454063665) (lf 1179664)) (node (lf 102816082665643) (lf 1504262754050588742) (lf 136904768684216) (lf 138554572243056))) (node (node (lf 96216999387275) (lf 102816485367955) (lf 6241820701) (lf 3178789)) (node (lf 119309428072601) (lf 33539064504349) (lf 130307900334283) (lf 3424615)) (node (lf 106113677893785) (lf 13423403142) (lf 111830139851395719213367346) (lf 138548666662936)) (node (lf 4094042157) (lf 132505178546321) (lf 114852675792889672658288700) (lf 4094042157)))) (node (node (node (lf 10134610055) (lf 91277957943849737030778894) (lf 14564368595) (lf 974911)) (node (lf 7674638247921714299016) (lf 16443187381) (lf 63229100089443) (lf 3277113)) (node (lf 1286173) (lf 139100906021021) (lf 139104127639757) (lf 3359091)) (node (lf 126455112851590) (lf 1486246156249423882) (lf 134706483601589) (lf 1917034))) (node (node (lf 1812062219) (lf 62126769446957) (lf 1540295949652901910) (lf 3227907)) (node (lf 14161207443) (lf 106115288604825) (lf 127558852591782) (lf 3195205)) (node (lf 8117288054694580748428) (lf 516155) (lf 909419) (lf 3506557)) (node (lf 11879653513) (lf 14832771277) (lf 66528305946681) (lf 138551351017536))) (node (node (lf 95118293082253) (lf 106114751766673) (lf 1117012018828214424) (lf 3522841)) (node (lf 188423) (lf 103916399583387) (lf 136905372803241) (lf 3539287)) (node (lf 4362346521) (lf 178126521466952) (lf 111225898279995991730552880) (lf 128652524994576)) (node (lf 102816082649227) (lf 1504262753647902734) (lf 8255332459) (lf 102816082649227))) (node (node (lf 95667176464518) (lf 102266662445202) (lf 12839492372788570325020) (lf 3309861)) (node (lf 7969822190145161576584) (lf 68723839311925) (lf 129758144512202) (lf 3211625)) (node (lf 105563922071704) (lf 5973352521) (lf 133605898215603) (lf 126454307012636)) (node (lf 7315365933) (lf 131955422724240) (lf 139104664527037) (lf 7315365933))))) (node (node (node (node (lf 1204363) (lf 15906218155) (lf 1522279351851835410) (lf 139104597278908)) (node (lf 82209907429036952849072136) (lf 4094107701) (lf 16980353181) (lf 3244331)) (node (lf 3959660571) (lf 68723570745373) (lf 1941613) (lf 3506539)) (node (lf 1482921) (lf 14564270279) (lf 2007157) (lf 138548935098396))) (node (node (lf 13356032135) (lf 96768768655502) (lf 16443482325) (lf 1056893)) (node (lf 1812111379) (lf 1515577) (lf 16242262243) (lf 3244349)) (node (lf 85837127663781805736280084) (lf 139101174472861) (lf 132507057627309) (lf 3375481)) (node (lf 7046766631) (lf 6241755211) (lf 1135043461982863540) (lf 105565599039546))) (node (node (lf 11476770955) (lf 91880723694654925561987088) (lf 991321) (lf 3482023)) (node (lf 86321931657363) (lf 1116998273120764072) (lf 66528037642281) (lf 3244363)) (node (lf 1812127759) (lf 96718788228421268288176160) (lf 1974385) (lf 3441023)) (node (lf 8560118009301034123400) (lf 15906480269) (lf 113643749955258445145505848) (lf 138553901154406))) (node (node (lf 1171471) (lf 132503030800529) (lf 14832787611) (lf 3522845)) (node (lf 119307280507029) (lf 846779546229620890) (lf 1117024664621220008) (lf 3440993)) (node (lf 2214830105) (lf 1630279) (lf 132506990739632) (lf 85772107743256)) (node (lf 1053944579064430763) (lf 925777) (lf 68727732084797) (lf 1053944579064430763)))) (node (node (node (lf 2617319431) (lf 12684992653) (lf 133055135768722) (lf 1056887)) (node (lf 114909770817679) (lf 7852171285) (lf 6241853521) (lf 3506479)) (node (lf 102814874558611) (lf 106115557187757) (lf 68727060930605) (lf 3342701)) (node (lf 56628003266567) (lf 15638143177) (lf 13724918087124272185396) (lf 126455514972206))) (node (node (lf 110511187370119) (lf 35737416622121) (lf 7986683975) (lf 8658034753)) (node (lf 3422773267) (lf 66524816023593) (lf 108203214782563847118569510) (lf 3408193)) (node (lf 121506840682651) (lf 9298023808194401697964) (lf 1135037413930401964) (lf 3506553)) (node (lf 3825541129) (lf 5436448781) (lf 8121147507) (lf 133053390143546))) (node (node (lf 13624270987) (lf 132503030849709) (lf 8120901657) (lf 3211529)) (node (lf 954848893111279762) (lf 67624059232283) (lf 136905372803303) (lf 3490127)) (node (lf 1288063580436086798) (lf 106115288670369) (lf 62129856913457) (lf 83572547584016)) (node (lf 58827831894059) (lf 5436399631) (lf 136905574121688) (lf 138554169589866))) (node (node (lf 122891) (lf 8855301943827363070096) (lf 120960373571738) (lf 3473695)) (node (lf 101715094446217) (lf 35738222026797) (lf 109412288176133265261609002) (lf 3539297)) (node (lf 4362346521) (lf 581639) (lf 67627817787475) (lf 126454038577176)) (node (lf 3288703019) (lf 7583965257) (lf 68726792364093) (lf 3288703019)))) (node (node (node (lf 10134560903) (lf 1433647) (lf 6241853525) (lf 1007727)) (node (lf 114910844559497) (lf 16443154611) (lf 1585337443753263136) (lf 3162419)) (node (lf 12550643867) (lf 139100906021045) (lf 139104396091627) (lf 3482023)) (node (lf 127005338427527) (lf 1663051) (lf 136905641320629) (lf 1523770))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 7986536471) (lf 3162371)) (node (lf 14161191059) (lf 106115288703129) (lf 127558852821190) (lf 3522881)) (node (lf 103914386137229) (lf 4362592303) (lf 925807) (lf 3375485)) (node (lf 11342766217) (lf 14832738507) (lf 974963) (lf 128655746220096))) (node (node (lf 9887797121270329483274) (lf 106114751783057) (lf 119311240331416) (lf 3490065)) (node (lf 1677910035) (lf 94905178124558541550600218) (lf 136904835915945) (lf 3359063)) (node (lf 4362346525) (lf 106115221553312) (lf 111225898279995991999184976) (lf 102264245534736)) (node (lf 129204361732267) (lf 1504246260973486094) (lf 8389615731) (lf 138554706460786))) (node (node (lf 96216999387271) (lf 133603213615283) (lf 8389369933) (lf 3195173)) (node (lf 6789122479188201341064) (lf 33539064438813) (lf 130307900334251) (lf 3457383)) (node (lf 106113677893777) (lf 1646665) (lf 134706483716307) (lf 1277980)) (node (lf 3288702989) (lf 131955422757064) (lf 114852675792889672121417788) (lf 3288702989)))) (node (node (node (lf 11208351879) (lf 97318524510375) (lf 16443416787) (lf 909375)) (node (lf 7674638256168252850316) (lf 12685058197) (lf 194620672491619) (lf 3359035)) (node (lf 33537051025429) (lf 106115557138589) (lf 139104127639725) (lf 3424627)) (node (lf 126455515504774) (lf 15772262603) (lf 139104933028053) (lf 1966192))) (node (node (lf 5033287691) (lf 35737416572945) (lf 1540295949250248726) (lf 3285391)) (node (lf 12013756563) (lf 136902151184553) (lf 127008761233574) (lf 3227973)) (node (lf 8117414157133615939732) (lf 516143) (lf 7449960495) (lf 3539325)) (node (lf 15637815465) (lf 15906513101) (lf 66527500640313) (lf 128658296356966))) (node (node (lf 112710479126669) (lf 132504104607917) (lf 1810643) (lf 3244315)) (node (lf 10134634630) (lf 102816351084699) (lf 132506789159081) (lf 3244381)) (node (lf 270361) (lf 1679561) (lf 132507057856721) (lf 131951059927056)) (node (lf 129205167055019) (lf 1712209) (lf 8255332411) (lf 129205167055019))) (node (node (lf 95667109314694) (lf 133052988022930) (lf 16980353237) (lf 3326245)) (node (lf 7969822190145161560200) (lf 35738221912093) (lf 129758144512170) (lf 3309929)) (node (lf 105563922071696) (lf 7047094345) (lf 134156727894226) (lf 128653330300956)) (node (lf 7315234829) (lf 1728595) (lf 139104664395965) (lf 7315234829))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f6e11c82450f19 0x1f6c3a982370eb1 0xf9c29b83d48ea7 0x1f761c583648fb7) (w 0x1e3e3e085390f1d 0x1e3c29a85430f25 0x1bce3a186f28f1f 0x1ab43efc7430cd1)) (q (w 0x1f8e3a186ac8fc3 0x1ad235bc64b0d6d 0x1f9633883490c92 0x1ac43f3c72d0e55) (w 0x1fae25084b68fd3 0x1b9a3f6c7430d15 0x1264395c72b0e5a 0x12623f8c5c50fdf))) (q (q (w 0x16c42e047f382ca 0x1f7c37147f58986 0x18823fcc14f0fef 0x1c9a3fdc64d0e82) (w 0x1d0c37147fd8e86 0x20063a187408fff 0x1264401c6210dc6 0x1a7e3a1869e900b)) (q (w 0x12c437bc6470ded 0x200640087268963 0x1f72403c7e30d15 0x1d0c3884809876a) (w 0xf241b2480b8e82 0x203e3258672901b 0x1c943854811829a 0x144e1ae85130d7e)))) (q (q (q (w 0x8a232bc6ed0cad 0x724172470b83be 0x53410c81011027 0x19a632686690d16) (w 0x1c42345c57709f9 0x8dc1a448158fda 0x20663a58620902f 0x19cc310864b0e99)) (q (w 0x1a3438b866e8ce7 0x207617887809037 0x5b61f8816d0931 0x1f0240fc33b0f19) (w 0x1f12410c5330a76 0x1e8a411c5b30b72 0x73c10c48258b66 0xcdc19a878a904f))) (q (q (w 0x12642df855c9053 0x1ab437187110692 0x20ae13d80088b7f 0x9cc33a87330d2d) (w 0xa742d646978306 0x8940278500905b 0x20c640d814c905f 0x1812419c29104f9)) (q (w 0x1ab241ac203040e 0x19ec0c148378d3e 0x145c2b2463f8c7e 0x20e62c985828cf7) (w 0x53a41dc51709f9 0x20f619c83470fc2 0x20fe3de83110f65 0x92c420c2b70315))))) (q (q (q (q (w 0xc743d34843857a 0x1b9241fc83f064e 0x173a422c7390e76 0xaf40c5484789b6) (w 0xc7c425c3231093 0x213e19a8346909b 0x1ad4428c6ed0dd5 0x1b3638b86cc90a7)) (q (w 0x62a367c6ed0d9d 0x82413288558642 0x125a42bc35706a6 0x1cec35748598fee) (w 0x454004485b8e72 0x1cec350485d8222 0x1b0a42fc66b0d43 0x218633f835d0c8a))) (q (q (w 0xd523a3c7470c41 0x218e1928609041a 0x1a32432c2bd1081 0x1fa42e2468d8c8e) (w 0x21a605c80de90cf 0x19b436cc72d0db1 0x1b5a436c43d10d7 0x192c34846d78e86)) (q (w 0x21be12583548d23 0x120c1b24871864a 0x21d622387a290e7 0x1ce243bc6d70dc5) (w 0x192433848798e76 0x21f60dc818a90f7 0x60c34d87350ced 0x1924375849690ff)))) (q (q (q (w 0xc34128818a8c93 0xd4c10487970f12 0xc3c432488186ae 0x2216125818a9107) (w 0x17d2443c8830f2d 0x1aec1ae48898bae 0x60c322867e9117 0x19fe02582288c8b)) (q (w 0x2212446c5930ba5 0x804170488584a2 0x21f2447c30f06a2 0x21f62e985d50b2e) (w 0xb8a33bc6770305 0x14417048918626 0x1fb4371489385c6 0x225e4298346912b))) (q (q (w 0x140244cc1df0445 0x21fc15a489b83be 0x227612c835090ff 0x13fa44fc5930b01) (w 0x1d0c36548a18942 0xf6c452c6e31147 0x1f1c26787d4914f 0x22ae2c985ce9153)) (q (w 0xf6c456c6cd0cdd 0x18d431687ba915f 0x65426984bc9163 0x22d631687a29167) (w 0x62a45bc6350f31 0x97c1aa48b9837e 0x10a409c80d29177 0x22bc0a74139853e)))))) (q (q (q (q (q (w 0x22fe436814e917b 0x230619f833d0f15 0x230e17982f10f0d 0x18841a387e30e81) (w 0xce419f878c8fc7 0xce43f2814e8f1b 0x77433f82e48fcb 0x231614a80d28cff)) (q (w 0x892463c4850279 0xe3427248c983ba 0x1f22465c5690ace 0x1df229ac53b0a6a) (w 0x1d2a466c7a9020e 0x53a338c6710dda 0x18b43e946738ce6 0xe3c2b5474b8c62))) (q (q (w 0x191c38a48cf8716 0x1f2429f879291a3 0x14e4299879091a7 0x844280479191a6) (w 0xefc29848d38406 0x235e3a1870291ab 0x236617c81cf05ad 0x236e0c281890591)) (q (w 0x9fa46ec2350691 0xb8446fc2e5017e 0x238e40a855891c3 0x26238fc72d0e3d) (w 0x1c72472c047009a 0xefc297471d8e86 0x239e2b585670e87 0x62416348e98386)))) (q (q (q (w 0x216c1a248eb830a 0x23be14c833091db 0x23c6148829905c5 0x62a394c8790e51) (w 0x1ccc31b48f38402 0x60c000867511eb 0x23e6115856891ef 0x201e10c8807068d)) (q (w 0x18de31c86370001 0x18e6326870309dd 0x7aa326c8790e25 0x1c0e11482270402) (w 0x1e52389c83705ad 0x204a3cac7b1039e 0x192c352481385d6 0x15a41c683f88c97))) (q (q (w 0x145c27f46a58ace 0x191e32386b2906f 0x89247dc027044d 0x191c38a48fd83be) (w 0x161c17586068c8f 0x23fe28b86028e2b 0x862439c47f10e5 0x161c30348e391c6)) (q (w 0xa84301490188e2 0x83411249038c12 0x8241124905840e 0xa842d449078406) (w 0x1c12484c6090c06 0xa4c13e47058e76 0x243620f840e9217 0x1822487c29704fd))))) (q (q (q (q (w 0x1592488c2eb0a0e 0x205410c491389a2 0x24562838564902b 0x1b4a48bc4270c11) (w 0x246635d86d38e66 0x1b1248dc5870b89 0xc4c30346c58e66 0x1e4c11a875e923b)) (q (w 0x247e10b82370f27 0x17da3c9c7530f25 0x1b5c38849218a12 0x2496284855a9247) (w 0x1dea37ac72d0de9 0x1ff4365492785f2 0xb94149827e8d97 0xa742d547fd85d2))) (q (q (w 0x1712494c5cf0baa 0x9c4174492b8896 0x13042c385ce925b 0x174c0e184e2925f) (w 0x84429649318b9e 0xd52499c6030c0e 0x1aea49ac3570532 0x1aee1ae800111ea)) (q (w 0xd541a981bb0591 0x24de18782e491eb 0x180a430c8610305 0xd41b249398846) (w 0x189c31a87bc806b 0x24f61c383749277 0x126244bc8970929 0x1bb438c493f87e2)))) (q (q (q (w 0x12c00f80089283 0x183422484949287 0x173c0e185d2928b 0x1e240348754928f) (w 0x52c435843a9293 0x108c2d6494b8c2a 0x253e06c814a929b 0x200631088010b89)) (q (w 0x12f2401c8030929 0xb5a4a8c38d070a 0x217e083894f10be 0x62a4a9c2110c05) (w 0xc0c1a249558422 0x15ec2d449578c52 0x219c1a24959852e 0x9942b348678c5e))) (q (q (w 0x2576267856a92b7 0x257e21e88770931 0x183e30784330929 0x15aa4b0c17506a5) (w 0xd242e3822b0982 0xa8417049638562 0x1fdc24c4965852e 0xfa44b4c14d12cf)) (q (w 0x41c0a5496b80d6 0x1fbc2e3496d867a 0x1124436496f889e 0x1d9a4b8c94f01b2) (w 0x1e620aac74f02aa 0x19c40a6497382ca 0x1baa338c0730c42 0x6e40cc46eb9282))))))) (q (q (q (q (q (q (w 0xf524a0c4b7097e 0x52a4bac499114a 0xf9c2ab497792ce 0x21b6436814a92f3) (w 0xd5a4bdc3e50931 0x1d14310497d84c6 0x260623d880292ff 0x1d124c1c31112c1)) (q (w 0x1ce631087390e76 0x2582361c6c306b9 0x216c2fb4745864e 0x124442285f090b7) (w 0x1d043ff849092c3 0x1b6e37686da8e83 0x255a3ffc1e31055 0x5324c2c6ef0d6e))) (q (q (w 0xf9c2ad49878fee 0x155c49184389313 0x248e31883e706da 0x1c82405c80b0c41) (w 0xd742c886c10dc2 0x1b9c36c843a8b23 0x12e40da85d49317 0xa440c5498d89ae)) (q (w 0x1afe35f835c931f 0x264639284450886 0x264e25c802706e9 0xb6413e4995896e) (w 0x266626785ce932f 0x138a4cdc5930c05 0x6e4271499d837e 0x26862c385f4933f)))) (q (q (q (w 0x16b2360c6c106b9 0x268e2bf8585052e 0x15a24d2c72b0b81 0x1c842c749a787e6) (w 0x1d063a086209353 0xd724d5c4dd0315 0x229c24c49199232 0x26be26084ac935b)) (q (w 0x12524d8c47f0c05 0x97c0c54985930a 0x8ac26085669367 0x26de1b687da936b) (w 0x15924dcc4c10b81 0x40417449bb899e 0x26fe1588866937b 0x5324e0c06b0299))) (q (q (w 0x2312457c06b115e 0xd043c948c5816a 0x18ae31587f48f27 0x5b23f9c6350fe5) (w 0x18c449f416d8c62 0x23662ed88d88feb 0x225a42fc33d10bd 0x18bc2df48978c6a)) (q (w 0x248e2dc89228b7f 0x2320c6410001 0x18ec00046438c86 0x631e80008c77) (w 0x60a31ec6750305 0x19f40c146758cf2 0xd7635e835c8307 0x188233cc74d0c41))))) (q (q (q (q (w 0x1cec33146218e92 0x196e396865a8cc7 0x199232ac7170ca9 0x1ae432c46658dda) (w 0x197635c865c8cb3 0x1bc2333c6b90ccd 0x1ccc340467d8e66 0x1a1639986848d03)) (q (w 0x19da31dc7350c75 0x1cd41ae46778e6a 0x6392800086bb 0x1afa33ac7250ce9) (w 0x1b8432846b98e4a 0x190637086408ca3 0x198235ec6e10d81 0x1aac34146618d56))) (q (q (w 0x1a2635586888d07 0x190a34cc6ab0d31 0x107c4ac46438d56 0xcee19d88d88d57) (w 0x25aa35fc15310bd 0x57c4b846c182c6 0x1bb617883448dc3 0x7a2378c3c30ad1)) (q (w 0x1fec356471780a2 0x1cb635b83468e4b 0x62a399c80b0ab5 0x1cee12f873584ca) (w 0x1d262c0841f0b09 0x14ba3a6c8ad0299 0x14be2b2856b041a 0x53c06e80db0c85)))) (q (q (q (w 0x217e18086449017 0xd5246cc5951331 0x1ac1ec493f8646 0x216e42d834692b3) (w 0x17ca4b5c5ad0b05 0x270e2ad89718c9a 0x1fa61a487e90b8d 0x15a42b2822b0982)) (q (w 0x271e32186d4938b 0x62a4e4c18d0979 0x1d341ec49cb89ae 0x216a3a6c06b07d6) (w 0x15942b585070456 0xc4c304485b899e 0x1cce2848732939b 0x52a4e7c3ff0875))) (q (q (w 0x17d24e8c81910f6 0x1adc1a249d390f2 0xae415f818a93ab 0x2766392834493af) (w 0x14c24edc31d0c0d 0x277e28289dd840e 0x1c024f0c6bd0dfd 0x1c542e247018c86)) (q (w 0x1adc39389e3868a 0x1c324f2c6dd0dae 0x258a288c5110d7a 0x19b43ef87e70d5a) (w 0x279e18f818a8e1b 0x21824f4c25f04ca 0x9b24f5c50f0a1a 0x27b61ab83530412)))))) (q (q (q (q (q (w 0xd52285c50b10c1 0x155a4f7c25f061e 0xa640c549f18a12 0x27d6267899493e7) (w 0x18224fbc36d0959 0x2cc06849f98542 0x225a068c1450282 0x1c435d49fb82d6)) (q (w 0x14dc1f3874093fb 0x27fe0d884c88e83 0x1226244848b06c9 0x1c3a500c84906ad) (w 0x108449c470f8c8a 0x280e26884b69273 0x17042f884c11229 0x281614b82e2922b))) (q (q (w 0x1592503c26906a9 0x159a504c389070a 0x15aa505c569071a 0x12844d14a0d84d2) (w 0x284625084fc941f 0xf52509c59b0b01 0x190a50ac3ab074e 0xf6c1ea803f0022)) (q (w 0x10f40568406942f 0x285c36a4a198872 0x10e421e80ad080e 0x286e1dc83a2815b) (w 0x171250ec3710011 0x1bf44ffc5c113fe 0x2f4004435d86ba 0xc84131818a817b)))) (q (q (q (w 0x1ae436f847c8dfb 0xaf4431818a88fb 0x14641cf84fc8dbf 0xf5401f839c943f) (w 0x211424a4a2187b6 0x214c24a4a238bea 0x1bc3214a25868a 0x28a614b818a944f)) (q (w 0x28ae08d83a108dd 0x9f2516c4f7096d 0xe2425c4a2f852e 0xc4c1724389897e) (w 0x181c2bd82e29463 0x28d602983a29467 0x17fe2c185ff05c5 0xb8a4c5c98b0929))) (q (q (w 0xbc44fd4a37822e 0x145c34588fe93f7 0x28e642c814a8d17 0x28ee1c5838f0cf5) (w 0xd2251ec1b50315 0x44c1724a3f8d5a 0x1c94427411383c6 0x9c0cc472585e6)) (q (w 0x290e1ff84389483 0x14c22dec5bd0be9 0x291628284fd03b6 0xc3c523c1db05c9) (w 0xf8c28685569493 0xd7c268852e9497 0x21e43f389148a5f 0x2936268867a922b))))) (q (q (q (q (w 0xd12527c31b0315 0x294640087158e2a 0x293a51aca3505d1 0x11ec24b4a53862e) (w 0x1214240836494ab 0x2966134835694af 0x13f428283c313b9 0x296e2c385d093bb)) (q (w 0x21e41a285f5054e 0x125c37786e50d6e 0x74242dc85b07be 0x216a0e8c6750d0e) (w 0x1b144454687899e 0x206252eca2110b7 0x278426546498c92 0x278642285f68997))) (q (q (w 0x297e23d82f9092e 0x12da530c5230c05 0x1262520c4b91482 0x11042e94a638882) (w 0xd1440182a714cb 0x29a6061827e94cf 0x10fa535c98d1481 0xd92536c40501b6)) (q (w 0x110c2484a6f89b6 0xe1c4ca4a7188e6 0x11441b24a73896e 0xa5c2d54a7588a6) (w 0x29e6160835694ef 0x1f7621083bd0fb9 0x29ee1b084db1251 0x175253ec2c30315)))) (q (q (q (w 0x133c5354a7f8582 0x2a06179834494d7 0x1822541c2f3109d 0x181a542c51f0636) (w 0x2a262d08a87862e 0x272545c1190011 0x3644af4a8d80ca 0xe344944a8f82be)) (q (w 0x190c3644a9186c2 0xf6c510806f00e2 0x15042da836d14da 0x2a5626084b69527) (w 0x155a54bc3df12b9 0x1ba446885f1125e 0x16aa497c6e510f2 0xcac3044a998542))) (q (q (w 0x62a54ec51f1537 0x13840c54a9f8b42 0x2a8e1ef856a9543 0x17d2552c0251279) (w 0x10342c248ed91da 0x2aa6439899a954f 0x14ba555c2f30d0d 0xbac4ea4aad8716)) (q (w 0x2abe26784a293ab 0x12624f3c32313cd 0xf9c4f84ab190a2 0x165c13b858293e3) (w 0x2ad629286049567 0xd9255bc30f06a1 0x19dc3494ab98a32 0xd842cf89308d27)))))))) (q (q (q (q (q (q (q (w 0x2aee28f86049263 0x2af628d82610ad1 0x2afe0a681051015 0x2b0614b82a105c5) (w 0x17c2561c6eb0ab5 0x16bc2c485c10a92 0x1b9448a86e68a93 0x28ec49c8454922b)) (q (w 0x1f9c2a44ac58a2e 0x1b9437387fb10f2 0x15262d784910dc6 0x153e2e3854f0691) (w 0x7de0fb803b11ed 0x1252444c5891111 0x97437e472b8e56 0x215237ec35706a6))) (q (q (w 0x1ca42e04ac7864a 0x15242a5854d0be2 0x5322a4c5af0b12 0xa0c34b454b8202) (w 0x1a5e0bb83528507 0x15fa394c6bd1351 0x24e41b249a98b2a 0x115249cc5171476)) (q (w 0xd52564c35f06c6 0x2b2e12f85690422 0x2102566c27b05d1 0x1bac24c4acf84ba) (w 0x1262569c55715a3 0x133c5204ad5888e 0x26964d2849895af 0x242256cc29d0315)))) (q (q (q (w 0x1752484c3630a46 0x14b256dc4d70586 0xd8c2964add830a 0x171c2aa834895bf) (w 0x1f9c35685558932 0x20643a387fb10a2 0x1bae375855c95c3 0x219a571c3230315)) (q (w 0x174a572c5890b5e 0x16843034ae78b42 0x2bae2cd860495d3 0x1592576c64b05ad) (w 0x275a577c3650786 0xafc2ea4af18a4a 0x180c2e4856495e7 0x8343024af58a46))) (q (q (w 0x2be6115835095ef 0x2bee23d89e10929 0x16aa57ec30d0315 0x2c062e88aff8846) (w 0x1fd61f88ac30fe9 0x2b0e131825d0315 0x187c30c86131385 0xeee1dd80629387)) (q (w 0x1e8205ec0230179 0x11ec3d24b038afe 0x14f43ce4b058eee 0x261623d8984960f) (w 0x225a584c5830f41 0x1dda585c30308f6 0xac43d14b0d8606 0x2c460ef82e8961f))))) (q (q (q (q (w 0x1dda589c2450f3d 0x12842824b159302 0x2c6617c85f6962f 0x27aa58dc44f0f45) (w 0x2492263c4c5098e 0x176449049258a66 0x191e32389249243 0x27ae22782b11449)) (q (w 0x1d52512c5d90f39 0xc540c54b1d84b6 0x42c3214b1f8632 0xbf41a24b218212) (w 0xa242fa4b238556 0x18f2592c2fd068a 0xd12593c22d045e 0x60a176c2ed0552))) (q (q (w 0xba2594c22d045e 0x1d52595c2e50526 0x96c2488b2d87d2 0x184422088cf122a) (w 0x15143c4861b0c2e 0x1e7c33d87a50b12 0x1fac3d0838b0a6e 0x15043cd853d0f3a)) (q (w 0xb9248ac38f070e 0x1e5c3bb8b2f822e 0x1a1c55582eb0606 0x96410f879902de) (w 0x29d425e8769119e 0x187c30889150f46 0x1e6c1c3835f0c2e 0x1e942a287890a82)))) (q (q (q (w 0x1e7429b879f0cf6 0x24561c7838b0a7a 0x126406c806b0ff1 0x1e643aa816f07d2) (w 0x1da4467825904b6 0x187c308844114ea 0x1e2429b879f06be 0x1fbc1ae4b318a8a)) (q (w 0x11dc239817107d2 0x14dc2a0861b0c22 0x96412d87990eaa 0x15143c483770882) (w 0x2cc43d18589122a 0x14dc3cf867b0f4a 0x1e743f587a10716 0xe1c2a0879b0a7a))) (q (q (w 0x14dc3cf856b071e 0x21221aec38b071e 0xc7c2b483570422 0x1e643bb826906aa) (w 0x5940ac87690eaa 0xdde0a8815f02c6 0x15cc2e0849b1529 0x108420e846e8ae7)) (q (w 0x13d436083650202 0x159425b87550a32 0x11044ae84cf04b6 0x2c1c1ae861f0c22) (w 0x15143c485410f36 0x212608086c08fdf 0x96c27a875508de 0x18442b58565096e)))))) (q (q (q (q (q (w 0x1e242a0879b0c3e 0x13e449649158a8a 0x11bc2b485750f2e 0x40412d849f0216) (w 0x5343aa867d1016 0xf441f4888b0d86 0x125424c847707ca 0x1cbc407871d10a2)) (q (w 0x13042e087310e4e 0x1044210841d122a 0x1fbc3d184550b12 0x15042a283770f12) (w 0x185c30f86110882 0x2c1c274835d0c36 0x1fbc56243778f42 0xdde1bb87a5160e))) (q (q (w 0x127e211841d0afd 0x19f62508a1f06ca 0xd7433e85410f35 0x1e7a1bbc377160e) (w 0xdde1bb87ef8a6e 0x159a48ac077044d 0x115210fc4bd043e 0xed4280821f099e)) (q (w 0xddc1ae8363077e 0x14dc3cf85410f36 0xd5210fc5450f12 0x11ec3cc8777063e) (w 0x62c42884910fe6 0x89c2e0808f0e5e 0x130426984b30b12 0x13f450885670f42)))) (q (q (q (w 0x1e6c1ef861b0c22 0x15143c4825b0a82 0x28b2496c5370f3e 0x1e6c0eb892d0abe) (w 0x1e2429b879f0a82 0x444237492d8a8a 0x2584516c47b0eee 0x1dc3d080090b12)) (q (w 0x89428384a100ea 0x184449685010a0a 0x15043cd83df0c2e 0x1e7c2a2878904b6) (w 0x28b4555492d8a6e 0xb8400481650f2e 0xa6414880750f32 0x13dc0c582250572))) (q (q (w 0x159c0ca81970a36 0x133c2e884b7097a 0x1e9412d892d0f46 0x184422088ff07f2) (w 0xddc3ee86170c3e 0x14dc3cf85410f36 0x107421185450f12 0x24b61ae821f06ca)) (q (w 0x26e24b0c1590eed 0x13e43d185670b12 0x19c3b4822508a2 0x1844220814d129e) (w 0x257a4dcc61b0c3e 0x186c30883d3028e 0x1e8c2c48572828f 0x36421a876908a2))))) (q (q (q (q (w 0x26e40a3814f07ae 0x203c451871d0fce 0x126437786e30dce 0x186c30b861f0c22) (w 0x15143c4825b072e 0x108c47f87a507f2 0x15043cd867d0f42 0xd9449685370f3e)) (q (w 0xf7c3ee835d043e 0x4fa0a3c44106ee 0x5943bb879913ce 0x22cc0a3815102b2) (w 0x10942a2878908da 0x1e7c2a0879b125a 0xd7410f83650a6e 0x8920a3c3770fba))) (q (q (w 0x77c172421f84b6 0xf5e250849e86ef 0x159a2b9c24f0449 0x51c583467d920a) (w 0x1c761498606828f 0x1fca482c1950315 0x9143aa492d90ee 0x28b630487a49373)) (q (w 0x1e8254ac3290c0d 0x36445f427984f2 0x2a0c1758a2c9557 0x126437786b7068e) (w 0x1d543cc879702e2 0xfcc11582591136 0x159c1ef87dd076a 0x184422085191376)))) (q (q (q (w 0x133c2a287890c3e 0x14dc3cf85410f36 0x89a516c53d0f3a 0x2cce1fc8b3184b6) (w 0x2ccc4dd84f70451 0xdd44ca8021004e 0x51c1ae84cf145a 0x15043cd853d0f3a)) (q (w 0x15143c485370f3e 0x77c42482e4804f 0xd1c54182eb0f2e 0x5c424c86ef0d6e) (w 0x96c3cc875507d2 0x15ac0b8c22b04b2 0x1844220867b0f4a 0x1e7c29e879d0c3e))) (q (q (w 0x21262a287890a6e 0x51c1ba802111f5 0x15143c4825b06ba 0xd741fc85370f3e) (w 0x65425c48499092 0x28b6010893c91f7 0x21240b884b5044e 0x108421188ff0f4a)) (q (w 0x187c308844106ca 0x14f43ce814706ba 0x14dc3cf85410f36 0x9c56485450f12) (w 0x51e18b818a804f 0x1e7a0b8c2550315 0x9dc170435d8ace 0x212645283d8896b))))))) (q (q (q (q (q (q (w 0x116622c836108b5 0xd5a22dc5db0e49 0xd52392c263057a 0xd4a452c353159e) (w 0x2cce18f8acf856e 0xb8a49fc25d127d 0x43c09f4b3584f6 0x18d440c4b37863a)) (q (w 0x6e40ce4b398672 0x2cf623d87769677 0x277e50884a113bd 0x29cc59fc38f06c9) (w 0x2a9a1ebc4a107ae 0x1602553c0091056 0x88a5a0c2770b2e 0xc3c57e4b43832a))) (q (q (w 0xb9405f82e095fb 0xe5c30f8958968b 0x45c3bb49599146 0x2564371849708f6) (w 0x7c11149598c26 0x8ac11c8789044a 0x1e7c1f58754968f 0xf541d485569693)) (q (w 0x1c4437c86cf07c6 0x63425f43a98de6 0x2d2e13f82e287c7 0x232a5a6c5070ab5) (w 0x8625a7c185049e 0x2d4e0e48b518d22 0x205649281cf1029 0x213a5aac3b507f1)))) (q (q (q (w 0xa4c19947138e26 0x1614517857e96af 0x2d660f888f6945f 0x191e12286471505) (w 0x12f25adc3c30a61 0x25c42ac4b5d871e 0x17542e984c10b0e 0x2d7e1a2879892e3)) (q (w 0x12fa5b0c2110a61 0x1bba5b1c01f0042 0x73447b4b5396a6 0x133c25c41cb8396) (w 0x14a62948608839b 0x173a55cc8cf1571 0x2cfc2e849af935e 0x265c2814b3f9066))) (q (q (w 0x180c30283b70526 0x117c30349978a3a 0x20cc234850505b2 0x265c1b2838f0ba2) (w 0x164c2c0857f0186 0xc6c3024997893e 0x20cc148818b0a3e 0x30c4cb85d3128e)) (q (w 0x265e2c985810afe 0x2d9627f83b90a09 0x238e319823711c5 0x238e47189230f69) (w 0x248e04e80670f3e 0xdb42dc8159117d 0x1e043af87c100da 0x22fc03988e2917f))))) (q (q (q (q (w 0x35407480e70276 0x1e34491807b0052 0xf1c3c4845706e6 0x11041ff84fd0a0e) (w 0x15fc24f83650982 0x138c0df81c5133e 0x1572073c78f071e 0xe7c07340e987d6)) (q (w 0xb7c3ff82d906a2 0x17340e481df03c6 0x9f40df849f06ca 0x30c1c784e3030e) (w 0x2b4a073c5810afe 0x19ca3ffc63107ce 0x212424c48bf80e6 0x2d92424c63107ce))) (q (q (w 0x127c1c7836501ce 0x14840ed850281cf 0xe7c22b82c30316 0x2912281c29106be) (w 0x127c4cb850308d2 0x30c07385d11066 0x2502073c5810afe 0x140e0f28003127a)) (q (w 0x1e023ffc5370ffd 0x1252471c7ad020e 0x1ffc3cf492388f6 0x9400d80f702a2) (w 0x7840048197097e 0x62c13b82950a06 0x13042e684d708ae 0x29cc283852106be)))) (q (q (q (w 0x11a450889df0a0a 0x16042bf80c3132e 0xfda281c49f0882 0x15fc23484fd077e) (w 0x39e28180e70716 0x233c281c1bb0ba1 0x76c0c5836509c2 0x11a459f85051682)) (q (w 0x30c24f80e7143e 0x13fa073c5810afe 0x10241b2499f8a36 0x2b4e11b879e948b) (w 0x76c28284690afd 0x174c148818b1066 0x15fc06180e7128e 0x18942ab40e78b02))) (q (q (w 0x2d9e19f8788967f 0xf625afc6b716bd 0x18c44bc4b6987ce 0x13fc5b082e492f3) (w 0x2d140044b6196ca 0x88c00f804b16d7 0x7545b6c2e5044a 0x8944a1822296df)) (q (w 0x62c1878b6e9287 0x2dc65b382bd056e 0x2dc419ec33d0f2d 0x1e62421cb671086) (w 0x109c2d44b718672 0x2dd63048b738c0a 0x250a5bbc1d50315 0x1d244164b79849e)))))) (q (q (q (q (q (w 0x210c5b84b7b8b02 0x1cae39585c49087 0x2df6174820305c5 0x2dfe0da8291058d) (w 0xdd240fc81f0f4d 0x128425f4b818712 0x2e161b687b49707 0xb825c3c4a10971)) (q (w 0x6d41114b898532 0x2dcc5424b8b8376 0x23825b9c31b0a3e 0x245c2d44b8d8636) (w 0x2e3e28f84fe922f 0x241c1724b9183ae 0xa445c44b9383aa 0x169e48b85a69713))) (q (q (w 0x26b240fc829103d 0x20a630f861307d2 0x159a31cc6390dc5 0xc640c549178a2e) (w 0x2d2e4788b4a972b 0x2e5e30e86130e55 0x18125ccc1bb11e5 0xdb43cd4b9b8b26)) (q (w 0x2841e08064973b 0xf0c29643c18132 0x181c30281df173f 0xa745d1cb891743) (w 0x1da44218880974b 0x2dc45b382170596 0x2ea64428226974f 0x14125d5c5850f41)))) (q (q (q (w 0x2e2c0c54bad83be 0x2ec60ef8b8a975f 0xd5a5d9c40d0b05 0x9ec3d04bb5857e) (w 0x18145cf8606976f 0x85c1658880973f 0x1fd25dccb7116ce 0x77c3ce8509089e)) (q (w 0x2e9c30f86131712 0x1d5411582b90f46 0x2dc412c879f04ae 0x2e8c3d24bbb96ce) (w 0x9643aa815b1776 0x6245d38b6704ae 0x2dc41868bb9053a 0x2e8e5b8830d06aa))) (q (q (w 0x171c28384c706b9 0x1b9c43c87e70bee 0x12542c5858d0dca 0x184c227847b172e) (w 0x239a1aec61d0c32 0x1e8a263c22303be 0x2ed40e1815306ba 0xbac1888afd0eee)) (q (w 0x2dc45d382a706aa 0x2d9c10b82cb1102 0xc4c1aa435d96e2 0x22145b8835d0f4a) (w 0xd765b88b671746 0x22061868ba506a5 0x2e5e5b18197044d 0x225d1c1931229))))) (q (q (q (q (w 0x2e9e03b8ba580ea 0x94c0c980770441 0xe342af83f68443 0x81c0c54bb9877e) (w 0x954127818a9777 0x2efe4398608977b 0x2dba5e0c203040e 0x267a5e1c211041a)) (q (w 0x14e42ae4bc583ae 0x19463288182978f 0xfee1fd835f07f9 0x88a1fec36307f1) (w 0x125a5e4c207041a 0x1340f54bcb87ce 0x6145c58bcd844e 0x62a5e7c1bb036a))) (q (q (w 0xc745974bd184ce 0x2f4e1898350965f 0x23441a389110ab5 0x126437786e90d6e) (w 0x2f5630b86190c1a 0x27e628b89f911fd 0x18125ebc4cf0acd 0x2f4a5ecc5a1062e)) (q (w 0x17743fd4bdb857e 0x2f7e1fa836497bb 0x12e25f0c1cf09dd 0xe840044be389ae) (w 0x1604061827c97cb 0x12844cb4be78afe 0x2fae238860897d3 0x2fb6313862d0fb1)))) (q (q (q (w 0x177424e84b10c41 0x1e8c22587688963 0x2fc61c684e697df 0x15a25f9c3930139) (w 0x1341114bf592aa 0x20be0f0882e97ef 0x2ae25fbcbf7044d 0x175447385d10846)) (q (w 0x6fc0dc82269573 0x2fee26e88e697f3 0x128a4fdc33513f5 0x23c40c54905920a) (w 0x17a42ad4bfd836a 0x1b8c38886210922 0x2ffe31888a30d9a 0xe7434680450431))) (q (q (w 0x222c2f486c50c42 0x1b22362ca710922 0x1141ce81d30d12 0x1a443fd82190bb6) (w 0x143c36286ef0dc6 0x1a26318855b0a1a 0x11423b885b0739 0x214410c8a710922)) (q (w 0x1a2438d87190d22 0x2ffc1ec83db06d2 0x132a022c3e70c62 0xc441a944cb86d2) (w 0xc4413e46898582 0x2592362c0b5118a 0x1ccc022485b83be 0x1161f385390bb6))))))))) (q (q (q (q (q (q (q (q (w 0x1dda5ffc3e70f3d 0x168c1b24c01820e 0x1e82602c4db1807 0x32407f4c079142) (w 0x16962d283649813 0x209a605c7eb0f41 0xaec60448278a7e 0xd8c22b4c0d94ea)) (q (w 0xcf2608c35f181f 0x1241dd4c1386ba 0xeee0ba8b328093 0x1a22599c1790e49) (w 0x16644d8468982ea 0x2a0e3148a829363 0x25e2492c6251249 0x188c4444c158a6e))) (q (q (w 0x248631289209113 0x1b122b9c1d70ae5 0x14dc52546c5852a 0x2c8e3118b229497) (w 0x2da2176c33505d9 0x18c45e54b698a6e 0x2dce0c48b729797 0x2f82074c53701d1)) (q (w 0x18644a54be18bc2 0x27c631889f09297 0x2122547c449151d 0x18cc32348498a6e) (w 0x22060c488808c8f 0x2fea585c16b1615 0xdb42654bfb830a 0x1d0631887408997)))) (q (q (q (w 0x23b252fc5db14bd 0x18b44f548ed8c52 0x1fd631887f493d7 0x201a592c6291649) (w 0xcd422d4807866e 0x116e29d84b0866b 0x2052258c62d1349 0x18bc4e2453b8a7e)) (q (w 0x269631789e4902b 0x24ba386c62f0e19 0x18944b8492f8c4a 0x258e317896292e3) (w 0x1f2022c6250089 0x29c203dc07b0006 0x1894525407d8c4e 0x27962db8a6c938b))) (q (q (w 0x27c2525c53f17c1 0x14dc3a649f18a7a 0x297e3138a5e8e9b 0x25e24f5c16f13d5) (w 0x18a419a45398a72 0x116e2da845a866b 0x152229dc6250a75 0x18d434345498c22)) (q (w 0x1a1e2db8bdc8c23 0xf6a4bcc2070a59 0x29b61b683e900da 0x1e1a538c8db156d) (w 0x16b42c04bdd82b2 0x23043384be18e92 0xc0c47648c18f16 0x305e1cd863691db))))) (q (q (q (q (w 0x264e3f584a11325 0xd4260ccbf90315 0x9645a44c1b91b6 0xb2c19e4c1d84ae) (w 0x30864288494983f 0x2bee30c861315f5 0x1d42611c3e90ec9 0x303c1fc4c2587d2)) (q (w 0x309e1b687c6981f 0x2482614c08f0ad1 0x13ba615c6e510f2 0xe242734c2d8a12) (w 0x1a6c1594c2f8972 0x14c0f242b38cee 0x174233bc4ff09fa 0x2d94298469b8542))) (q (q (w 0x2e0425f4c3189fe 0x162c2c6850a9703 0x17d42fb836b0732 0x228c43c83db07b2) (w 0xfa424b86e30dca 0x187c30c861308f6 0x142e0ef8b6c86d7 0x140ea8b7905c9)) (q (w 0x89c04780788b17 0xb240e181b50ad6 0x210c17288f103ba 0x125c28389e096f3) (w 0x2bea4f0c3e90ace 0x2bf43d284dd1636 0x96444e8bd305d6 0x2fdc0dc89e095f7)))) (q (q (q (w 0x2fe24f0c6190c26 0x17dc283856700f2 0x11ec4f086190c26 0x2f4c3d281750eee) (w 0x210c44e82eb15fa 0x54419e81790eaa 0x125a4f0c2591826 0x1cf44288b1b87d2)) (q (w 0x1ddc23d861313c2 0x210c5e987a502ea 0x54419e81790eaa 0x1e6a4f0c2591826) (w 0x134c3ce87a306d6 0x131c0ef806709ba 0x27840c98223044e 0xbac57e87a50342))) (q (q (w 0x2adc5e987550eee 0x210c0bc8175113a 0xcf4609815104b2 0x304c188817a86d7) (w 0x181a4f0c33d06d6 0x113c3f88587090e 0x15ac26383df02f6 0xa9c4eb81c30f46)) (q (w 0x89c03b89e1113a 0x187430981850326 0xcf4609815104b2 0x5ea4f0c36b0ed2) (w 0x181c4788c33825e 0x25ba61ac29d098e 0x25be30e861307d2 0x1dc3aa8c350982)))))) (q (q (q (q (q (w 0x1da46098151044e 0x275c16487a3054e 0x22741b582590b16 0x30d619e89e115fa) (w 0xfd461bc8730c0d 0x2a3261cc56b11ce 0x30e4272855f06be 0x18e22afc8cb02f6)) (q (w 0x184c41484990956 0x113c1f4861f0c32 0x5dc3aa806b12de 0x7240ef879d0abe) (w 0x1e6c46582250a0e 0x30d40cb801f0032 0xc3b48c1302a2 0xb2414e87a3054e))) (q (q (w 0xdac12c858b13ae 0xcf44f08afd113a 0x1961e380648957 0x43c44e82bf16f1) (w 0x2460982590622 0xf1e255833d03ba 0x70c0c5811911e1 0x141c6148bf88abf)) (q (w 0x157c44e8afb15fa 0x304c0a8825902f6 0x241b58769067a 0x11ba2afc7770956) (w 0x17ec1b281190816 0xefc0bd8c3907ea 0xcf447385670ad6 0x239c1df83130746)))) (q (q (q (w 0x9642af85670ad6 0x240ea836b1826 0xe8e255833d03ba 0x22740c582b916f1) (w 0xe8c188810f078e 0x9640ee81d50012 0x43e255833d1826 0xe8e19e804b05c9)) (q (w 0x12ac19e831116d6 0x239a1e3c259044a 0x28c457e830f0372 0x88c19e804b0746) (w 0x12e12c810f044a 0x157c59d84cf14e1 0x12c03c808f0ad6 0x43c1118225078e))) (q (q (w 0xdac19e8c1304b2 0x6e457e404b8956 0x23c004856b168a 0x88c2558c1300ea) (w 0xcf402581df044a 0x77c1e3817b04b2 0xdac609833d0096 0x43e27b85668097)) (q (w 0x2ad21b5c5250c11 0xb821d1c5250b4e 0x12c5b343c7840e 0x12ae1258ab68097) (w 0xc2633a86a70611 0x1d543b484490fe9 0xc1c3bb817702ea 0x54430f81f50a1e))))) (q (q (q (q (w 0x12c3cf833d06ba 0x11240b6430796e2 0x143e31f86a882db 0x17c4121828d0611) (w 0x18643098509124a 0x2d3444d4243983e 0xb940048959168e 0x1e740ef8113168a)) (q (w 0x13c43ce42438486 0x11bc0e481df072e 0x11c42f7811705ca 0x90c175861f0c32) (w 0x112406c843b07fe 0x1b5c46b88d110f2 0x5b437186e90dca 0x184c3aa876907e2))) (q (q (w 0xd045b3861f0c3a 0xbac025879f02a2 0x1ddc0ba8177060e 0x5b619e835d16e2) (w 0x16243d1424388f6 0x2d9a184c7a1051b 0xd422afcb71183a 0x1e722c5c2bf04a2)) (q (w 0x17be28385091136 0x156a2fdc4c30b85 0x2da41cb85ef15f2 0x5ec3aa884300d6) (w 0xbac5b3861f0c26 0x228c1f3816d023a 0x2f2c37488d10dc6 0x90c19e835d02a2)))) (q (q (q (w 0x17be5b8804b0f3e 0x156c0d68693048d 0xf9c30f8613182a 0x1424285879c848f) (w 0x17bc0408257048e 0xbac1a0833f16ce 0x23440b68305060e 0xd740a88bcb0dd2)) (q (w 0x12c3cf8243067a 0x464566416d96e2 0x2d0c0c984a50012 0xd340c58223105e) (w 0x2dc41ae830f061a 0x2d9c19e81df09fe 0x90c23682e48487 0x14243ce81df1136))) (q (q (w 0x1e7c19e8b670a0e 0x25c2121cb710096 0xd740a8861914c6 0x1c64428833d02da) (w 0x1e7c30f82430ab6 0xc243098b710096 0x157c0c589c304ee 0x8ac1a7824b04a2)) (q (w 0x2dc4025879f06ba 0xb845b3824302da 0x21145e54247867a 0xc443bb847b0bee) (w 0x54430c861316da 0x90c0b6879f06ba 0xcf45b8804b16ce 0xc141a68246860b))))))) (q (q (q (q (q (q (w 0x91e19e835d16e2 0x544182cc2b1795 0x2dc4025879f06ba 0x91c0ef879d02da) (w 0x1262183cb67067a 0x184c39e88510892 0x251c4c785d28613 0x157e220844f0f46)) (q (w 0xe5c23780d9139d 0x1b8c36b88d709e2 0x17cc2c3855f0932 0x1da417183f10612) (w 0x5dc0ba81170eaa 0x11c423d87770622 0x187430c8613060e 0x1e7c1ae81510c3e))) (q (q (w 0x90c0b68b710096 0x77c3ce81d50392 0x5b65b3833d048e 0x90e490864d1249) (w 0x4aa123c0770451 0x2b7c2d4405780ae 0xa74095cb9f16ea 0xe341c585d4860f)) (q (w 0xcf61048bf68613 0xd76095820d16e9 0xe36618820d09fd 0x188c2eb87391111) (w 0x13c61288b4287e3 0x2b22afc1191285 0x2bfc2ea40ad86da 0x16a615f84d70ba2)))) (q (q (q (w 0x2eba278c1df09e1 0xc5c17145ef9712 0x187421b814e8c27 0x18e64a986068c3b) (w 0x6bc1c1844310c1 0x1fcc24b83b303f6 0x21404383470692 0x1f7c32a86ad0dc6)) (q (w 0xd420d7c6350cde 0x14fc3df41fb84ca 0x15842e843838a86 0x7ec54f83510c0a) (w 0x62a0fdc35104be 0x2b1c0fd4561864a 0x1a4e2fe895a8c9b 0xb5a353c5930ba1))) (q (q (w 0xfcc1b246a98bc2 0x137434981fa8e33 0x13742e841fb8c9a 0x2bc40fdc1fb0c9a) (w 0x1a4e18982e08c9b 0x7ea414c3130c09 0x172c55a482f93ae 0xc9412f81fb0ace)) (q (w 0x1eaa0fdc64d105e 0x19222e5c5df0bba 0x18b4402464d8c5a 0x7c0f58224905f) (w 0x3643b548618006 0x256606c876892a7 0xd4a4adc8950431 0x1514460496f90aa))))) (q (q (q (q (w 0x1cc1ee478b8f16 0x284a460c54306da 0x76c5c7497184ee 0x273e11b83469387) (w 0x1c8a4f0c4d715e5 0xa14139858f0d32 0x12542c38a6484e7 0x1d4c3dc46998bea)) (q (w 0x209c3ce4723923e 0x247e2848a4a8ea7 0x27c04d81bd04d5 0x284e12b835484d7) (w 0xd52531c2bb14f9 0x15041ed4a6584ba 0x9a42b44a7186da 0x11cc35e4a8d8a2e))) (q (q (w 0x217e17e885e953f 0x62a55ac1df165d 0x1ca256fc24d04a6 0xd1423b84730512) (w 0x14242ec89210be6 0x11dc23986c28513 0x2bc61d085049243 0x2a7a226c44d12f5)) (q (w 0xe0424c497b88ee 0xe0630d83ef0aae 0xfbe25c8bf9185d 0x23442ad85e9092d) (w 0x2a7e35a88510d66 0x8921d8c3b10a25 0x1d4464451383c2 0x176429987329193)))) (q (q (q (w 0x1cce5b18b808a67 0x1fec39b85bd1005 0xd1422686451242 0x1ab43fd86e31646) (w 0x42c31b45bd8ff6 0x2cee26785d095f7 0x12845a3c19517c5 0x2f5c10388e6969b)) (q (w 0x2bb6576867896d7 0x1c4439b83810511 0x1c1c46b86b710a2 0x18a428484ef0e12) (w 0x5944ec42898c36 0x13be12280e88703 0xeec1aa884b06ad 0x212e5e68b428e13))) (q (q (w 0x2de62cb82b90ba5 0xd925c7cb210d85 0xfcc1fa8a7511b2 0xdf435d4baf92ba) (w 0xec20d80a50022 0x125424b85f5075e 0x4a4093814d0296 0x199443d88510e6e)) (q (w 0x11ec16a86a30d3e 0x176c60f82f9020e 0xa4444e40118c4e 0x117c2c1403b8526) (w 0x49e1d786ba814b 0x175216ac51717ad 0x148c26e837d94ea 0x164c30343af8586)))))) (q (q (q (q (q (w 0x70c48b8bce8837 0x19e435b8a668ccb 0x233c1e183648d3f 0x42457d46a38ad2) (w 0x2bee15c835294cf 0x2aa25f1c22b0431 0x30562298a750a3a 0x307650589b10e31)) (q (w 0x15a2614c1790141 0x10843514c2b8a2e 0x206e40d8218986b 0x16f261cc4a11701) (w 0x18d460f8335045a 0x14022dec2f30bb6 0x29ba61dc201041a 0x149e2b4856b0a4e))) (q (q (w 0x149c537c3f317bd 0xb4c057828297bf 0x1812057cc1f05ae 0x95433242838532) (w 0xa0e14e828285a7 0x2672332ca0b177d 0x267644686a7071e 0x14525dfc0d501f5)) (q (w 0xfd42b545158e1e 0x324197470f89a2 0x2ae655c8566987b 0x14d641085350f7d) (w 0x2012410c235112d 0x1e741f485d90a7a 0x77c620c7a5187f 0x20945b882251887)))) (q (q (q (w 0x311649d887502a2 0x88c1728195163d 0xfa453881df0f36 0x2dc437188a3187e) (w 0x2c7c1f48498963f 0x45c3d280671276 0x5446228875104a 0x204c10c4b1f82fe)) (q (w 0x1adc3488813868e 0xfa42a284990dde 0x1e6411a8069188b 0x311e08b8b711276) (w 0x54458f878910ea 0xbac3964b1f82fe 0x77c24c82e50dde 0x8ac4128c3f07d2))) (q (q (w 0x1cb65b88799022e 0x1e6403481171889 0x2dc43d2872d0f12 0x54458f88750456) (w 0x1cb63aa817f1276 0x2c7e2ec853d1005 0x31163bb879d08f6 0x8945a282211749)) (q (w 0x111c1298c4503be 0x61c0c283330f4a 0x15241f84c4596e2 0x1a543d082490bae) (w 0xc0c5858119159a 0x1ddc004867508f6 0x1e82124c2ab055e 0xbac57283f19056))))) (q (q (q (q (w 0x92454582e505d2 0x754112807700ea 0x2dc404081ed049a 0x2c7c3ce4249842e) (w 0x9dc23d82e903be 0x37406d81f68a93 0x4040a6814b0252 0x21e444487a10a92)) (q (w 0x1bbc372880f0cce 0x11ec1818b0b092a 0xa0422382af0eee 0x15264c2877683ef) (w 0x24ec124818b03ee 0x7de2238b71104a 0xb8c17482030665 0x31140fb87a48493))) (q (q (w 0x1e8c0fbc8251276 0x199e396817302a2 0x37406d81050c81 0x203c039814f029a) (w 0x8b415586ef0306 0x2c2c4c28495045e 0x19d6223877708f6 0x6000865f0219)) (q (w 0x197e5b886750f49 0x1e6433387890f46 0x1cb40b9893b02a2 0x14fc2ec88028ccf) (w 0x1cb610382e48d2b 0xe8446948898422 0x2b960f182e50666 0xda422683e5114d)))) (q (q (q (w 0xa9c2238548963f 0x15263cc88431276 0x1e92421c8f10491 0x5322a4c7a30a92) (w 0x9c2e947e18fc2 0x62c26e879e988b 0x11042a885d51893 0x21441a38495092e)) (q (w 0x17d439f873d0d6e 0x3122622cc450b0e 0x312e01385d50a6e 0x101c08686610da9) (w 0x312c3fd410d8162 0x17d42c3869e8cc3 0x2cb424c4c4d988a 0x1d541228c48989f))) (q (q (w 0x313c22085d518a3 0x198435686e3068e 0x19ac43c86988cc3 0x313234cc7df0dc6) (w 0x313a39ccc450e72 0x2a7c1a34c458dc6 0x185c5968c511892 0x252411a8806953f)) (q (w 0x1d543ce81df0f12 0xeb42884c4d8392 0x17e424b81f90aa6 0x185c2ec8c4c83f3) (w 0xbac18a83190cc2 0x144619c82e905c6 0x29d22a9c4dd0ad5 0x17542bc8b61143e)))))))) (q (q (q (q (q (q (q (w 0xb9418c8a9f0ba2 0xce43d0879d189a 0x175c2ec86170a22 0x1144207846e8bf3) (w 0x9d40a185d30092 0xc540648277052e 0x1adc46e4a9f8312 0x1a743778789056a)) (q (w 0x1e7431f849703be 0x16ec0d08755165a 0x31360ed879c96c3 0x17ac1728b610316) (w 0x17e4175830105fa 0xce407085d9153e 0x2b5c1c14c4f8a22 0x8d43aa4c518f22))) (q (q (w 0x15e462887e318a7 0x3b406585d30b56 0x76c10287890286 0x61418c82e503aa) (w 0x313c28883390cc2 0x144454f815102e6 0x54449d866702e6 0x14d40ef878e81db)) (q (w 0x9c2ea8adb09ba 0x1e240ef8bfa8cc3 0x8ac12288dd0f3e 0x19843fd86ad0692) (w 0x68431f869d056a 0x201215ac5bb01c2 0x1104013863f965a 0x14fc5a886788cc3)))) (q (q (q (w 0x1e244a4879d046a 0xa5c0c581d503b6 0x1d5415a86610ba6 0xc0417e82e50392) (w 0x144462780ed05d6 0xce40b9893b02a2 0x8fc1a440ed8cce 0x3b608b80ec8a23)) (q (w 0xe5c36b8a4308dd 0x1a7624c89750dc6 0x76c3c4853f0f39 0x62a29fc18b03aa) (w 0x2e541728143040a 0xaec16180eb022e 0xf6a075c66701da 0x1b8c40788a30c3a))) (q (q (w 0x22f2076c61b0dde 0x3b424c8433085e 0x186c596806b01db 0x544075861d8eaa) (w 0x3ae19c81731276 0x30c2185c50f0615 0x174c2ea857909ba 0x143c26e85348a1f)) (q (w 0x1e923c7c5d515b6 0x1a441e40eb81d6 0x3ec2ca88c4917b 0x14842804a438ba6) (w 0x151458a85d90f3a 0x2742290c44114ea 0x14146288a9f944a 0x174c521857901aa))))) (q (q (q (q (w 0xb412387890a42 0x1e24126855e96a3 0x2d440118a430a42 0x11b416f81010316) (w 0x2d4601680bf04fe 0x1e3c52180d5153d 0x1e7a3c7c1850a1e 0x2c2c28082370a32)) (q (w 0x2c542ec87770f3a 0x1e3c2208a750a8a 0x4045a882210f12 0x2fc13f846d05be) (w 0xc143ce478f805a 0xc0c3088b170f3e 0x16e43bb879b08f6 0x1e3c00443058c2a))) (q (q (w 0x2fc16f827f060a 0x1ffc3e8478f88da 0x1f2c28085070a32 0x2c5254fc5d90bae) (w 0x1e8258ac441004e 0x2a7c53a4b518b6e 0x11042608b51162a 0x9dc14b85d30ba2)) (q (w 0xb7c19c846d0f1e 0x24ec0a8811b0f1f 0x2a7e33380eb02fe 0x1e7c1a38551092d) (w 0x1cf435b87fb10a2 0x1cf62fa873f0e6e 0xf7c3bf847b1471 0x744e8809d0bb2)))) (q (q (q (w 0x1e4429080fb01aa 0xb45d780d30f12 0x2425185951286 0x40418285850b06) (w 0x1e246288670860b 0x614080855f0a43 0x2e5623688d30412 0x2e542ec85d70f95)) (q (w 0x234c1828b51094e 0x46c236846b0232 0xb84199820f0412 0x1cf2182c3391276) (w 0x1cf61008bdf161a 0x2c363bb83030e71 0x2ae239ecb3d0e7a 0x8ac11b879f1892))) (q (q (w 0x1e240398807172b 0x1ddc3ce830303be 0x176430b81c9189a 0xa243cf473d8e7a) (w 0xc0c25086110f3a 0x16e43bb879b08f6 0x161c2ca873d0c2a 0x15b42c285830936)) (q (w 0x1482144c1c90b76 0x6140ea81db094e 0x2cf4586452196a2 0x2ae2290cb510a42) (w 0x175c3d0473d89ba 0x11ac1448521161b 0xce4080893b060a 0x52c1518bbe8513)))))) (q (q (q (q (q (w 0xb458a86990ba6 0x2cf43bb80090606 0x4645598b51161a 0x2a7c144811b08d6) (w 0x404333893b02a2 0x1e9419c80eb02fe 0x36c0378126860b 0x52c0a68129092e)) (q (w 0x1ad43ef866310a2 0x111422186ad0d5e 0xc0c4c289570016 0x4643bb800908f6) (w 0x49e3d281010236 0x24ec0a88305054e 0x262a094c33901d6 0x2acc2e983ff0882))) (q (q (w 0x2e4c3c443058b2e 0x1a6603380730a43 0x110c2e9858703f1 0xd1c24a8441088a) (w 0x1f7c43c86ad0dc6 0x1c400041f98cd6 0x77c123498b80de 0xa404483c8848f)) (q (w 0x9c34f402987e6 0x18443cf40898ba6 0x2a7e2a085370f36 0x2244bf858713a5) (w 0x6a411e887e8113 0x21e44ab8347164a 0x2f2c37786e50d6e 0x16e43cd86110f3e)))) (q (q (q (w 0xce42dd8a9f0112 0x2263bb830308f6 0x1e240c581df0441 0x53a110c0730d32) (w 0x39a0fcc33903f2 0xe7c237857b0afa 0x7e406a8a4314ea 0x9ec004802d0442)) (q (w 0xc0c23d824915ca 0x1e842ec879d0eee 0x38449d80890bae 0xdcc01484e28c23) (w 0x114c0798a750336 0x77c27b81e30012 0x174423484a101aa 0xc141748bb30ba6))) (q (q (w 0x9dc2cb8ab31682 0x1e743d08611030e 0x22430a85d90bae 0x3840a8877708f6) (w 0x5fc09486671276 0x2a7c1c0402981d6 0x2af43cf41298672 0xf7c2ec83e70f3a)) (q (w 0xa3c08280568337 0x1ae4394814b0ca6 0x4a41d685b70866 0x125c0cd85f70bea) (w 0x1f7c331887910a2 0x110c35686af0d6a 0x26144ab81ed088a 0x1ddc0c5847b0606))))) (q (q (q (q (w 0xa415382bb0586 0x54419c817f0102 0x3ac33385bb1276 0x1a7c39b89a08053) (w 0x29d42e940578ff6 0x13fc1cf85790103 0xb94199821111a6 0x13842ea40eb8492)) (q (w 0x8245eb430586ca 0x94c5d143738422 0x11141f2895e875b 0xa43d245f786d2) (w 0x194e1308bde8053 0x22f2014c0290f31 0x151445f4663846a 0x1ddc5968a548ccf))) (q (q (w 0x1e942a287fb0dc6 0x1ae63c4861d0d3f 0x17d40c582eb0b15 0x11042e98587052e) (w 0x1ca63fd88030e6e 0x174a45ec44113c1 0x5443308c4b052e 0x22fe16084ab02f2)) (q (w 0x1ddc3d2847b0e51 0x1ae4255861d117e 0xb040bc817502a2 0x1ca631387a48d73) (w 0x151432646b98d72 0x1e8c3d28b2d08f6 0x1d8a326c8250eee 0x22fe58d8495088e)))) (q (q (q (w 0x26863c28c2515a9 0x11ec3ec8c2315a9 0x2bf245fc8bf1342 0x77c3cd82e509e2) (w 0x270461f85410202 0x1fec43a87a50eaa 0x22fc37786e3101e 0x5d40a8864d0f12)) (q (w 0x1ae44128bed02f2 0x1e6c267879e8d73 0x19242a085371343 0x5443308b2d14fe) (w 0x54430e8b0502f2 0x1cf24e9c17902ea 0x1ca44e9473d84ca 0xde1c9803693a7))) (q (q (w 0x30fa1c9c64d0f11 0x310c17449e183be 0x21d43aa86c10202 0x20945f681510726) (w 0x5e40ba86b913a6 0x29244e587ea8d73 0x29b408083670f36 0x203c451814d07b6)) (q (w 0x9dc24b86ef0dc6 0x2cb43ce87a108f6 0x274e03987770eaa 0x110401d89ab14fd) (w 0x26ae24b84951692 0xf643cd8397162d 0x1e840358a7103be 0x228c3aa8b2d0f3a))))))) (q (q (q (q (q (q (w 0x143c0c54a558dc6 0x12640ef82770882 0x11ec612877f0f06 0x1e242558a551356) (w 0x18342ec85d713a6 0x143e3d282c10c2e 0xb8c3f584d715f9 0xf6c080879b06ce)) (q (w 0x203c45189c114da 0x1e8424b86ef0dc6 0x1cc3aa8b2d0f3a 0xc3426e8bf49357) (w 0x110412c889d14fe 0x125c24a83df1692 0x77c4de49d38582 0x203c3aa879d1382))) (q (q (w 0x26ac3c489d30dde 0x185c30685d90bae 0x143e2878b050f4a 0x1ae40bc817502a2) (w 0x1fac0dc84be9357 0x1e6c1b3818b0942 0x40453883db1492 0x1e84360806b04ee)) (q (w 0x21d43aa8b2d0f3a 0x185c30685d90bae 0xc342508be0937b 0x40453882e30f36) (w 0x1e743d086c100d6 0x26f443a8755165a 0x228c3d285d90bae 0x18340a888bf0dc6)))) (q (q (q (w 0x5e40ba86b91356 0x5b60b687a48d73 0x80449b46b98d72 0x10c41ed49ab956e) (w 0x201433986cf137b 0x1ae401449d39032 0xe0c2bc8b3a8053 0x53a1c1cc510f22)) (q (w 0x19bc37486210c1e 0x129a307c2190d1a 0x183a1c1cc510706 0x1a411a8383144a) (w 0x6140ea81db0f12 0xbf415a43838392 0x12f215ac7390602 0x187415a473989ae))) (q (q (w 0xad61c182770316 0x19842e9842714ed 0xad623882b516a2 0x17e418082fd16c1) (w 0x176430a80e10316 0x109e13b87a085fb 0xe0c15a85d705fa 0x1e9415ac75508e2)) (q (w 0x2dc449d81510f32 0x5fc09a812f05ca 0x27843c442fd8052 0x24ec0a88875188e) (w 0x4d409782e516e2 0xbf4412802902fe 0x1e6217ec7550f4a 0x5cc07081510112))))) (q (q (q (q (w 0x8dc351879e8707 0x201c21087dd0456 0x77c06a87891486 0x88407581f90392) (w 0x9ec5728009005a 0x1e843ce830304ee 0x17642eb87990eee 0x11c40a883830c2e)) (q (w 0xbf40b984631276 0x1e22075c7a50052 0x1e645b8867503ee 0x1e94110c7a31276) (w 0x54417e817301d6 0x4d409782e281d7 0xbf6586808884f7 0x1e9407081510f32))) (q (q (w 0x92422f893b1566 0xa4075827b08c6 0x7dc32f87888493 0x9243cc82210fb2) (w 0x9ec0bf893b02a2 0x1e92075c02901d6 0x8d430781f78bb2 0x76c3c489490f3a)) (q (w 0x1d540c5853f03aa 0x4d409782e50392 0x11c40a8817f0f32 0xaec0148b711276) (w 0x4a209ac0eb0586 0x53c24b84330336 0x1ab435a87df10a2 0xc0c4ab89850d32)))) (q (q (q (w 0x4a63cc87770316 0x4d40b984630f4a 0x2dc449d847102a2 0xb0c15d82a70052) (w 0x2c4c1a4413581d6 0x1bbc3c486b7098e 0x1d5443a8495188e 0x11c40a881730f32)) (q (w 0xa9c0148b711276 0x70c0dd8b7f11d6 0x3ac09a8291058e 0x4d407581510a92) (w 0x9ec2318842826b 0x1ae401480eb026a 0x3ae2dc879a8053 0x1744210838f08ad))) (q (q (w 0x99c2b541358ba6 0x892110c4dd0337 0x9ee0ea8249849a 0x1da21c1c30917e5) (w 0x8bc0c844c7961e 0x1044608219043a 0x1b0c00086830086 0x11cc23b83e5029a)) (q (w 0x201443d86cf0d22 0x36c40c86791006 0x199c2a2807301ba 0x1526039814e8a7f) (w 0xaec2e9460f81b2 0x147403146618b42 0x1c06381e90286 0x106c304827f040e)))))) (q (q (q (q (q (w 0x231405d80fa8ceb 0x251c446859f04fe 0x1a0e33080310586 0x62a34cc41508f9) (w 0x3ea351c6610d06 0x62a35cc0310586 0x15a2421c593128e 0xbfc0c149498a4a)) (q (w 0xf1e18d83c693c3 0x2a2433ac67505c5 0x2cbc243831d022e 0xbac20d4a4382fe) (w 0x1c6c35b8873068e 0x223426084530ab2 0x15662c985070ba2 0x81c31c846305c9))) (q (q (w 0x156253bc31b14ab 0x174426e879f046e 0x29dc351818b01ea 0x5cc0a8859304ee) (w 0x62410388de8ab3 0x1c0f48b4491bf 0x237c5cf85a104fe 0xee4061846e953f)) (q (w 0xb6c300852d04fe 0x2a7e54f831b062e 0x149455bca750d45 0x5cc2ac8a9f0a46) (w 0x156601487890a8a 0x156428f851d156d 0x2ada2acc02902e6 0x2e6c4cd831b0906)))) (q (q (q (w 0x19242ee87a0956f 0x3134019809d07be 0x11c44398201040a 0x2d4418d860905ca) (w 0x2b961f38bd495ab 0x71c115879f0fc6 0x2d144a082eb033e 0x145a884a703d2)) (q (w 0x20242b2839f000e 0x21cc301846f0b92 0x3d449e818b14ea 0x1104229845101e6) (w 0x30c03f8ad50d46 0x9fc00280070232 0x5442ac8bd9156e 0x1e24521854502e6))) (q (q (w 0x224c0f440f38052 0x298c2e840f585c2 0x1acc46885390982 0x2020cfc237068e) (w 0x67c3cf852314fa 0x3d417583170bfa 0x14e61e385070f12 0x745dc81bf0139)) (q (w 0xc435c85d510d2 0x167c0698a750586 0x19454486070316 0xb8c44984630232) (w 0x1e7a2acc51d078e 0xbac2fe819f833e 0xf1c29c85170ab2 0x290c0b981510a0e))))) (q (q (w 0x1ae607980290f12 0x182455bc46305c5 0x164c052899a95ab 0x156c275879c814b) (w 0x234403983e716d2 0x1f8c35686b31146 0x13ae5a88237068e 0x1ace26e82670acd)) (q (w 0x13ac582c79f0316 0xf6c218849889d7 0x214403983e7029e 0x1ab435a87df1146) (w 0x2c14587c237068e 0x2f6456a82eb0636 0x15140a880f30d72 0x3ce01487891486))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2139948428184489377798),(8,562982392370036765),(19,1777775),(20,138551015776409),(26,954875282531164297),(27,1049431081818857606),(29,1085473625216540847),(34,2535593388461131463064145382203406),(36,111611974123661),(37,16174817343),(43,338942507636790561756902382390168183603232),(50,1067447680156934282),(61,11678122127),(62,193522435792976),(64,1121530461325557913),(68,5050775600396552849974463899631640),(82,1139547611231781042),(86,6937411064062631950746548752253008),(87,6368978707372809879956005964824616),(94,116009685147786),(104,544757697290793403921059741836),(115,1121530463943221474),(116,13577380161131920097297),(117,1884279),(118,38690017048197620100759566),(121,5050795416808053780673652912037950),(122,8633923006042299809964),(134,34457485285851971472023562),(135,8892389116999019921579),(137,1058449279075721355),(147,5111630256848739711187397963612192),(148,186341460845054829354718504309372748569826491514683424),(149,626472622208523650349258932396),(154,1121530462466408600),(156,121508719665298),(163,1139514622124327080),(170,702645114417455128),(182,2064447),(184,1085466478122492076),(193,222104838832168),(205,1085495067505139857),(207,2776774932687506243909183085332225387552694304),(215,5821249646301647271733280102293518),(229,17833574512392270791196678),(230,1121528813870399654),(232,32038452888361113923944458),(251,16912441451),(252,338951812293615708991761769362599494991886),(253,139104932995265),(271,1085463728873414798),(272,1121528812326428817),(289,37783101309053563100954672),(291,8670811983992216232071),(292,788225053955334286),(309,4868293345967603203088656224075916),(313,4427745561524495081490),(316,99517816004722),(317,842269349196734606),(321,139104060121269),(324,188591534015339481140268637795224595067196712583438368),(326,136347831410803),(345,2361439975203838165016),(346,12656163629487167464760737174231399464059239252318472150433824),(361,9335137971074227364009),(362,9335174030111171993776),(374,96718788228419618550841369),(382,5050919209904623722569332305428504),(386,9187451442788792991913),(387,5132063722038993922395282962063532),(388,136903225057464),(389,37478951172067865624117276),(410,37783285789990254262222880),(413,94905289007684416478355482),(414,851276548451647627),(430,626472622208523650349258932401),(437,1139543211641372845),(441,1121528813870096557),(443,1058449279075868826),(446,1121523864255791257),(448,316949526648482629656758419512),(449,616564566909531805778621612172),(452,127008761258150),(454,9298240006267967250602),(457,623996739620817343923809140768),(465,76473708765689468830515373),(468,108505815185863076087439430),(470,96218610016391),(471,9335174030111305703577),(472,37480722275694266527842348),(477,106115020071065),(480,435806883542358030672054009992),(483,1139541010403442861),(491,1094503917571219660),(497,127008761233447),(503,74962256293718159898493070),(504,842271545871089778),(509,16107839632),(510,117112015749264),(525,1139547611231649980),(531,102816485367922),(550,1585337445699362848),(556,16644776088),(557,38689869460746876463071270),(574,4575211411229903487004),(580,139103053611165),(591,133605831155925),(597,869297544769167533),(600,36574359997418665274900512),(602,1094478076094881962),(611,136349642924089),(613,4427691501835755511848),(629,186346028584113248775759570443181103408620535403634720),(631,13577380161131920236561),(632,8671010152272834715817),(641,1121530463204548777),(645,1058449279075877039),(647,41875732665117537464702536202840424480),(648,792320313167227027617246085137),(649,1058442681200525451),(650,37480832969660159670714408),(656,842268248410013742),(659,9187564032779745624237),(660,1139531665762648237),(663,9298244509318174605513),(665,316950433342860874518473719856),(666,131957100691567),(668,2821383228234703004132643420114640166816563232),(669,2535581007247054731934273276076046),(671,174245343525700784697303449963313028661276),(676,1288063581442801686),(677,1288114709740126222),(679,4192975680023518348150649494665010227723042848),(681,1121528812326486185),(682,4193019268068098111408330784772874802242715680),(684,42041886273543883696509113625249783953),(687,842269899086971035),(688,1139516821281865896),(697,1085496714558021774),(709,1121502422705234089),(712,37481017459623294560436276),(722,1139545409590984885),(723,9150688575525389566132),(724,76171514204268461733347497),(734,2535600817613336120114123280547872),(735,8356652372350208324825991883391008),(741,128655343706227),(759,842274846889312426),(763,576525628388671510),(764,12656163604045072885915941559803556389653726951051724524584992),(765,930969599633477189230731780152),(767,76473524203656097062863002),(775,1288063581442801689),(776,188591534327556720065577413555512097645078797819060256),(777,1139513522210095258),(782,648588723071991840),(784,15643415502336132235326),(789,13872496542763753201752),(795,213856219643910),(796,139104597278893),(797,216055242899462),(798,213308745809960),(799,356565421441954226524744302624),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,309519165923712737481087778833),(804,316949526648482644501373370400),(805,3547451),(806,623996738956680501976082276384),(808,145688780701736),(809,1121528812594897041),(810,3481873),(811,3514641),(812,3547409),(813,3449113),(814,3547417),(815,623979813995133839024043974688),(816,1139547609419391129),(817,38688024574639534145454097),(818,1139543212715114672),(819,38690127764680962765750294),(820,8377100688284251818003275201118222),(824,316949526648482628006484115482),(825,316949526648482628005477400590),(826,2821383225409160522248533676345436646933733520),(827,8707921672960638042284),(828,15938563407515485061182),(829,1139543212648366288),(830,8892375575410322546830),(831,846779546028261515),(832,3186983),(833,626472923480473106860110717073),(834,3186987),(835,15237587128865694507070),(836,1121502422637977753),(837,76473524293741835720483018),(838,3481903),(840,3547439),(841,1139516821147631786),(842,2596457949944494855576855834386464),(843,869298094524833937),(844,4575211410680147673116),(845,1121523863249158325),(846,4462511437025447545106936149622816),(847,5111553500938530407594025671843872),(848,3416379),(849,626472923480473108509378158737),(850,1085497266260017296),(851,1139547611231748280),(852,94904624722236330264051738),(853,136355885244595),(857,1121528814205477009),(859,3547457),(861,3099395317538511470598),(862,222656742391880),(863,4501275802401184653337),(864,576509134976008209),(865,224306009833544),(866,954869236559667349),(869,3088719),(870,3481935),(871,3514703),(873,3187027),(875,3383639),(876,3449175),(877,3514711),(879,76472675527314172491858073),(880,531463243097653273),(885,106692426456441132325404720),(886,792320313167227029267520159773),(888,1085489020191482032),(889,3383655),(890,3449191),(891,3481959),(894,1139516820946157713),(896,198463056855046),(897,8633913992245169733770),(898,3416427),(900,869291495844454553),(901,1058448728514674830),(902,47690942924517967695585740366639530009),(903,1085494517279621265),(905,21270122547481245141431124632495456282),(906,6490997537324055910326588313894944),(907,1053937981860438171),(908,1085484072456224913),(910,1139544860908757171),(911,3449203),(913,8855301942176215605295),(914,869287647553724561),(916,2064513),(917,316949224417054762442380738592),(918,1067456478330593434),(921,127008760971407),(922,1085473625149415596),(924,1121523314097201318),(925,132504104632497),(926,76171514199743970781003945),(928,4501537040869742018622),(929,1135037413930442924),(930,1139516820946133145),(931,15495841549746455822398),(932,133605831123122),(933,16644964481),(934,4169297461117792239633),(937,91282532736386614472073230),(965,460566287610230685530836959258),(966,12886327359),(967,188591533959583533924284696537614807740584049202700320),(968,131957100232815),(969,1080959577744744497),(970,9150422825756194070571),(1005,183626025746502),(1006,14832836817),(1007,3383583),(1008,1445689567394086926),(1009,2596450522304369702148164972576800),(1010,38688024556625685391785998),(1011,3449209),(1012,21270102396305980408161660853905915936),(1013,1094503917638443206),(1014,3383599),(1015,1966191),(1016,316949224417054760242820612128),(1017,193519952724033),(1018,34156213174246631775928337),(1019,2892063),(1020,1589804755469910030),(1021,15237587132714522099774),(1022,1089973925570625682),(1023,508966138500808736),(1024,2596450523211359444474287360557112),(1025,316949526648482644501910241312),(1026,316949526648482642302350114848),(1027,2596420795723314992150918662979598),(1028,119311240405195),(1029,15090724715874849243146),(1030,71334740879533037279838348),(1031,3547423),(1032,1950092725659582478),(1033,3568530323937968405806847481974025154759753742),(1034,40047780536706683168036730033771315232),(1035,792320314938127972791786790944),(1036,15790989454925808648254),(1037,86744486120295427717021710),(1038,8855139778499468304443),(1039,105565599940671),(1040,227807565994897478170924285969),(1041,16644882551),(1042,2031735),(1043,91277847263391892245962766),(1044,1139544861982597307),(1045,1094477525801844870),(1046,1135043461982617785),(1047,302093943945603175346266947616),(1048,1364624774101417998),(1049,102266997989522),(1050,139104596893867),(1051,1139543212648317098),(1052,1139547611231568050),(1053,1139543212648317130),(1054,38688024574640083901267982),(1055,851266649557827642),(1056,869296444452176025),(1057,9335174031209408135340),(1058,3121505),(1059,1121530463808848073),(1060,508955141370806286),(1061,579425760714622238660811366566),(1062,869298644347756697),(1063,96718788228420168709439520),(1064,3514721),(1065,2892097),(1066,1139516821281800360),(1067,1139543209829400736),(1068,1292603467974180896),(1069,1103511113872875695),(1070,10537361542),(1071,1842040971433844776),(1072,70729023428980979902242951),(1073,1139531664957218976),(1074,106115288629401),(1075,2454463750953219159591777213022240),(1076,10403111046),(1077,2810143),(1078,35666558620874594459009046),(1079,869298093920985248),(1080,1139516820342284448),(1081,16980353224),(1082,2031705),(1083,2892119),(1084,3416445),(1085,3514655),(1086,9187573042176412975271),(1087,4427475311459307946008),(1088,76473413397078220452782240),(1089,869298644482203801),(1090,106114953126063),(1091,869298644347723834),(1092,130304678666394),(1093,213310893555784),(1094,1139547611231617208),(1095,869297544769192109),(1096,1139516821147631770),(1097,103366643826827),(1098,2892079),(1099,27808540770861508565794848),(1100,1058448728581857446),(1101,1062978718233223343),(1102,1085473625686343855),(1103,1139547611231699122),(1104,1094504467595583658),(1105,3383631),(1106,7121289981551547981969),(1107,1589831146970595342),(1108,9298280537558256320614),(1109,1139547611231748312),(1110,2744607),(1111,33248411833740156756770833),(1112,16644571265),(1113,1085494517078286505),(1114,2031745),(1115,1572993),(1116,128105185681580),(1117,1085473625686253728),(1118,1121523313761656921),(1119,106394770402078996147732512),(1120,183625354657839),(1121,1134992872366907451),(1122,116560246309013),(1123,7563885732483294199948),(1124,842269899086766219),(1125,9150670557827942449320),(1126,1035930179346415643),(1127,132505715417264),(1128,3481969),(1129,129206173802669),(1130,1135039063399211180),(1131,3383659),(1132,9187573055923462799573),(1133,136351858401432),(1134,792320313167227027617648738321),(1135,8929291588153753624749),(1136,1089974476467503274),(1137,1080966175620202523),(1138,6494024117452704669832),(1139,9298244509318241452204),(1140,76171219020309195453202601),(1141,136352328261805),(1142,2535603292888287698282354818940957),(1143,9298010295746184970396),(1144,102816753819802),(1145,98967926169768),(1146,9150454358654194024600),(1147,1918659564040838266886),(1148,132506990542897),(1149,1044962122311000233),(1150,1058448728581857422),(1151,1139544862318485724),(1152,139100838338653),(1153,139104060407989),(1154,8634098642579275219111),(1155,103915594293390),(1156,9335169527061703000269),(1157,103916332540050),(1158,134706416476306),(1159,134706416214162),(1160,139102985756733),(1161,1085497268072218825),(1162,792729752825897095),(1163,1139543212648366256),(1164,186372858675272),(1165,113648066524898540779143224),(1166,1139544860908855483),(1167,109412398870107956040917039),(1168,224308761436232),(1169,12987084357369210339357),(1170,13577366650333239574576),(1171,7084252354570109820987),(1172,9298280542513307254996),(1173,113643749955258445950550041),(1174,188572150399041),(1175,58657236168828602562477806541983154256),(1176,9335174029561080512725),(1177,9335151511563212128460),(1178,106115020226720),(1179,869297544030929050),(1180,1139543212648243404),(1181,16913006721),(1182,14564253830),(1183,869289846577012881),(1184,1040455772025503878),(1185,792729753094414482),(1186,1585334694973800473),(1187,136905573990569),(1188,1139543210835968173),(1189,4538295403981882736662),(1190,1135043461982658740),(1191,1288063580436119577),(1192,127007620407462),(1193,102264782405655),(1194,130304812941480),(1195,96718677547956825762299933),(1196,1245207),(1197,106691762143936809099673614),(1198,1121528813870252208),(1199,38689980055630281416376342),(1200,1277985),(1201,511837853857498579794586723521869685981209),(1202,134702725243050),(1203,1292603467705745440),(1204,38688873214947163669479438),(1205,76171477315273469722001586),(1206,1288061931168702486),(1207,9334921797191729479840),(1208,1139544311555645621),(1209,1572897),(1210,38689684907725102332297248),(1211,38688873214947163669479446),(1212,1080994218401956011),(1213,222659493994568),(1214,869295894494970001),(1215,15348267597156779409470),(1216,2596457951153826584625899911774237),(1217,869297544769020057),(1218,316950432235840032573164355613),(1219,1589804755469942798),(1220,13577380161132323242032),(1221,261224173362364431),(1222,1121523315976634537),(1223,101716839465128),(1224,26642948172),(1225,1094503917638443208),(1226,127558852821192),(1227,1139547611231772898),(1228,1121530463808970968),(1229,1139547611231781084),(1230,76473745663680668939780273),(1231,1085496717980573866),(1232,136904834941030),(1233,9298276039463033012434),(1234,56995782313638183568806603753196552224),(1235,1085497266327126161),(1236,1121529913046376658),(1237,869297544769151130),(1238,38689684907725102063550478),(1239,7261719205999306652567473989894214),(1240,139104530301141),(1241,1085473625149415592),(1242,132506989699121),(1243,183626025984074),(1244,79172421034033),(1245,1121528814205984976),(1246,12322920486130627567630),(1247,2454463750953219159591777212825625),(1248,1288063580436119569),(1249,1139539913509134509),(1250,1657393389933232205),(1251,186368428949510),(1252,127558852591655),(1253,1121524415823511724),(1254,1139540462862344379),(1255,792320314938127972792055226400),(1256,316949526648482628005477433366),(1257,316949526648482637903095398414),(1258,130873193419039960964988960),(1259,136902151184556),(1260,2596450522304369702148164972642336),(1261,1139544860908806301),(1262,9298240006267967611082),(1263,76171292834334579537576138),(1264,14905261979071691423773),(1265,4192975700794713765601940419760218110746361888),(1266,188024206442515),(1267,106115557032093),(1268,1085473625753395357),(1269,4464526432741718720537),(1270,72542670448848202592682128),(1271,1085473625619144864),(1272,1657393389933256808),(1273,103916265373864),(1274,1121528813870399688),(1275,13208400242012188368994),(1276,1139543212648267957),(1277,3394597262067853819933),(1278,3099395317538511511562),(1279,62481017786297585044886326282075963464),(1280,7121253957153380892825),(1281,1085494518957547718),(1282,1103485275349622938),(1283,1085473625686147217),(1284,132506990485703),(1285,132506990485680),(1286,1085495067505336465),(1287,76171477315286115515269330),(1288,1094504467595583690),(1289,869298093920878737),(1290,1504262754923028550),(1291,123624987976077015267860498),(1292,103375628107532056193040454),(1293,130307833028746),(1294,1040442028197036170),(1295,132506923581645),(1296,100957481284364422888390726),(1297,316950433490448329661231890464),(1298,15704498299),(1299,224851335962630),(1300,134702188298408),(1301,1058466872805515403),(1302,14564253839),(1303,1094498968359354514),(1304,1139516821147566234),(1305,76473524199153047258488986),(1306,8633995072433034772634),(1307,103366643826845),(1308,38689020788899753345892374),(1309,1139543212648243401),(1310,101716906573991),(1311,124524082079557739037982752),(1312,1044962122310992040),(1313,626472922595065422868185817232),(1314,133604824416456),(1315,1058449279075852442),(1316,1058452027854921882),(1317,13355929156955920621615),(1318,9335137998015349522633),(1319,1139514622124392616),(1320,29232854090355425501013096226804478292142166835232),(1321,139100906021032),(1322,9335151509910857408685),(1323,14832697501),(1324,1085473625417711761),(1325,136904768422005),(1326,826977195613761515915609440326),(1327,4612172451171568713757),(1328,1139544862318362829),(1329,136901614207129),(1330,869298093786661009),(1331,213858971246598),(1332,133055068405939),(1333,9187564043226314375342),(1334,1504262755593871377),(1335,132505379938449),(1336,183625354706958),(1337,127558852821209),(1338,136903761952921),(1339,1139544862049657005),(1340,1121502421899804825),(1341,9298280542513911234761),(1342,1121498024121827481),(1343,1121523865061171353),(1344,792320315380849830561017430048),(1345,11806479192865622065184),(1346,1139539913106481325),(1347,1139544860908806325),(1348,1139547609687875765),(1349,102814740201606),(1350,9335137998013805895825),(1351,576525628858744857),(1352,9298280542512233455817),(1353,103375480520064270594605132),(1354,1139544860908757149),(1355,1121528813869989969),(1356,1135041812513849533),(1357,1139540462862180509),(1358,1139539913106366621),(1359,5132066197012304327957767091806382),(1360,1121524413810245804),(1361,132506721845329),(1362,14564253847),(1363,1094498966815457414),(1364,1139547611231781064),(1365,35666558620874594459000846),(1366,9298244509318174679241),(1367,1121528814071783651),(1368,1932114614792355872),(1369,1121529911972421813),(1370,1139539910891790493),(1371,121508652867762),(1372,76171514199765411257778348),(1373,1139544861915447469),(1374,1085496716772614289),(1375,15090724715874849366030),(1376,134702725243034),(1377,106114953126033),(1378,1139547061341741273),(1379,139101174472872),(1380,16644776141),(1381,1085481872359006368),(1382,1094477525197996179),(1383,869298094323531929),(1384,1661898637150126112),(1385,131945757810735),(1386,1139540460714811570),(1387,9187564043226314031272),(1388,134702590951592),(1389,1121523315305160857),(1390,1080994218401956009),(1391,98967926202513),(1392,174244845044919963307646137267223982964768),(1393,869298644012302493),(1394,626464155336889220976882352160),(1395,1139547609419415733),(1396,1139547609687883957),(1397,1139544312226742453),(1398,2596450522304369688636266511679514),(1399,8892375600151817486536),(1400,129207784259723),(1401,1121523865061171369),(1402,76473745654662473696542925),(1403,1139544858761240749),(1404,106115490054193),(1405,1121502422705283232),(1406,106115557187752),(1407,1135041812513890484),(1408,76171514204269013099806900),(1409,134155586912370),(1411,1917039),(1412,134154512908402),(1413,4612082370932885553181),(1414,16241369211),(1415,316946806270037927929129066528),(1416,1058448728716075162),(1419,1094503917571096746),(1420,940873120095352194018654511133),(1422,132503030849552),(1423,4722911478902595780622),(1424,224854087524358),(1425,96718677800160054565314592),(1427,1747432393037717551),(1428,1819489987075645487),(1429,102816485294234),(1430,1179729),(1431,139100771664029),(1432,1085463728604979342),(1433,106114214731921),(1434,1094478076094660755),(1435,76472675500278829288685715),(1436,1927607718643613761),(1437,1121530463808970936),(1438,10470006877),(1439,111225787599531549741875280),(1440,1121529913046163637),(1441,1040428282691272873),(1442,103366643761299),(1443,1121523315976298665),(1444,16107307089),(1445,8929070911222122234002),(1446,9187573052624927580329),(1447,9150670557827942441133),(1448,1982583),(1449,106694012862894280427298830),(1450,114912589840528),(1451,9298023808193931870364),(1452,18438037404183536125165574),(1453,1135039063399309484),(1454,1040450824424702118),(1455,130873304099502753820639264),(1457,127008760782983),(1458,129207784546474),(1459,1425471),(1460,183626025746446),(1461,623997044324487282614945054891),(1462,846779546095444138),(1463,846779546095444141),(1464,1572927),(1465,9335169527061300076717),(1466,9335169527061367193780),(1467,842272098110234792),(1468,1121529912375124149),(1469,9298276039463032791218),(1470,102816283992218),(1471,1116998273120755879),(1472,127008760971398),(1473,1094503917571063974),(1474,126456722677824),(1475,1094503917638443174),(1476,102816753819818),(1477,101716571013289),(1478,9335142475223274987690),(1479,3099395317541263073286),(1480,1139539913509036205),(1481,842269349196808334),(1482,623997042221315230835688218671),(1483,1040455770549117063),(1484,101716906614955),(1485,1139547611231781052),(1486,1884231),(1487,9335151511563211866284),(1488,626471413208682846405227020459),(1489,792729753027223687),(1490,788210208870621318),(1491,96217066512527),(1492,869293695874416782),(1493,124258908258418),(1494,1058470170803527855),(1495,75264598474125004569256081),(1496,1058448729185837225),(1497,134156727500947),(1498,1121502421899878560),(1499,102816350888050),(1500,15906709713),(1501,130304208887976),(1502,132503232192687),(1504,139101644103851),(1505,130304678682797),(1506,1085496717980590253),(1507,111225898279992691584794671),(1508,130303873360038),(1509,193521630543904),(1510,70729023428980979902275750),(1511,1053944579802652841),(1512,1085466478122467473),(1513,1139516821147680944),(1514,5131994360519796498250867707084832),(1515,1121528814205984944),(1517,9335174003719671251113),(1518,138548935098401),(1519,9187564032777598115985),(1521,91280430023736642897264654),(1522,129206240559238),(1523,1099011914909302964),(1524,1139547611231772903),(1525,139104060145757),(1526,16913465473),(1527,16644243545),(1528,1117024664621293736),(1531,96768768655499),(1532,128104850071694),(1533,9298280541963685331113),(1534,842274846687944858),(1535,1966161),(1536,10469466139),(1537,1121531011081502901),(1538,9187582063122851659957),(1539,1062978720179241074),(1540,65288783476248604570755208),(1541,1058473471284658290),(1542,75263159357832243644145800),(1543,977396031527518352),(1544,14564303000),(1545,1310783),(1546,9335174031210683506841),(1547,1751959083952521222),(1548,1049437680969285774),(1549,9150454358653925695640),(1550,76473524293742384737812625),(1551,516155),(1552,1932114615060856864),(1553,138548129792081),(1554,85771571306524),(1555,138553901154375),(1556,62871263855890825760325768),(1557,1139543212648169648),(1558,896306371875992797412019945514),(1559,9150666051479267508390),(1560,9298240006267967209642),(1561,995384038738034832),(1562,1085489020795486384),(1563,139104597115068),(1564,1094503917570801798),(1565,129206173704365),(1566,623979815212880184710983262357),(1568,623992506683177070364226486289),(1570,1855562219904499744),(1571,623979815138962557840079978513),(1572,1121524412400894064),(1575,1544941849211288894826338770401785253565138635195467440160),(1577,79169199677487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2082665,get4 s2082665 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2082665 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e6235cc31b148d 0xc6c46f40f381e6 0x1cb618d872c948f 0x7244adc95b092d) (w 0x2c1630482e508e2 0x2c4e11a806d100d 0x1cb417282010cc9 0xc6c1b54b158636)) (q (w 0xebe1d786b286d7 0x2c5658a846306d5 0x198458dc45310e5 0x2c540c58b259512) (w 0x18d431887b9075e 0x3ce01480f31486 0x7a2410c2eb1041 0x1cb4237805309f2))) (q (q (w 0x181c17186090d56 0x2cbc243831d022e 0x111c5ff88048e5b 0x2b92521c8250f46) (w 0x290c3cf8ae5846e 0x2b943f14a43888e 0x290a58ac79f046e 0x1fb410c4a4388c6)) (q (w 0x1cc11b83e70b7e 0x16fe17281c90f3e 0x16fc17586011629 0x20943d184471486) (w 0x20044808802962b 0x181c355846e9203 0x2d862608aa28d57 0x1b8c2e082670932)))) (q (q (q (w 0x1f7c2c3818b0fce 0x53430389650cda 0x2efe080846305be 0x1bbc04e869117c5) (w 0x21cc24a803307ea 0x11c02686ab08e2 0xb940e481e900a6 0x1e2407a8073177e)) (q (w 0x2ce2023c447104a 0x160c43d87a10bba 0x40423582db029a 0x11d455f86c2813b) (w 0x2014401880f07c2 0x29142bf46ab8cf2 0x291626f84d30946 0x2ca408281030c81))) (q (q (w 0xd141a3814d0556 0x1bbc1b786b7101e 0x15ac1ef87f30d3a 0x1aac2ee87a1148a) (w 0x1cc1338b1f013a 0x18043bb879d0316 0x11c17583170bfa 0x145c29187a3088e)) (q (w 0x1e242a28b150a4a 0x2f52023c72d104a 0xf9c3f1889708e2 0x16fc175879f046e) (w 0x15143d184471486 0x26d42e0409d904a 0x72434887e70432 0x125417286ef0dce))))) (q (q (q (q (w 0x181423884630b0e 0x228c53841038c12 0x134c3f9879b0dc6 0xdbe2b4856707be) (w 0xc6c18b818b04ce 0x1e8c22380730206 0x544023809d0a8a 0x5fc3cc88250f12)) (q (w 0xa407988b10e5a 0x14c27c8a1a81e7 0x1824486846f0b7f 0xc7408b86070836) (w 0x262234ecb2f090e 0xe84280490d846e 0xf9c2ee89d2936b 0x3ce3c680f29437))) (q (q (w 0x1bae1f386eb1795 0x1baa3c6c5790a09 0x10ac4624a45846e 0x2d24391895a962b) (w 0xef41fc495b8f12 0x205a597ca0b0ad2 0x255a429cbcb10a6 0xc5450249578fc2)) (q (w 0xb94407854a940b 0x256c24b81c90dde 0x19d4172495b9692 0x19a43564675863a) (w 0x11d436146698692 0x1b8c2268bbf88f2 0x53415787df0c8a 0xbec17f81230cd2)))) (q (q (q (w 0x2f56039854505d6 0x4140098643177d 0x53410d844d0152 0x1ad43ef87ed10a2) (w 0x2f541a3883d0d5a 0xcd25eac0730a8a 0x1e5c3aa87a5046a 0x24ee49d861d0a8a)) (q (w 0x141c0cf4bd982a2 0x106c4cd88ff05d6 0x1e743d08a9d0b26 0x2cb44e985e10bbe) (w 0x121c2a280730c3a 0x5fc3cb8635033f 0x1e2440f8bd902a2 0xa9c4ab417f81e6))) (q (q (w 0x1cc2ed8089020e 0x255e3cb87a50eee 0x1f243e58baf0f7d 0x22341f98a74975f) (w 0x2f663e087c31856 0x2f645f482d50fa1 0x29c23e8cbaf05ab 0x1e7416a8c2b07be)) (q (w 0xb563cf85e10bbe 0x16e42db81cf0fa1 0xa9c16a8b3905ae 0x213c1a2822b046e) (w 0x21ec35086cd0d5a 0x534335866f0fbe 0x1ddc03982f1020e 0x3844ab85450f2e)))))) (q (q (q (q (q (w 0x18d40b9878902a2 0x5fe079881f02fe 0x1b0416882cf1625 0x1d54596887513a6) (w 0x5443cb80730a8a 0x207c3c488251162 0x30aa16bc17f01e6 0x19145df47d1983a)) (q (w 0x125415782ab045a 0x1ab43718345109e 0x41c58f814d0fbe 0x1ddc2a2807305e2) (w 0x22c43cb87a310ea 0x5fc16b81731163 0x3cc40f878902a2 0x110c36140f38f32))) (q (q (w 0xf8443d880b0d56 0x274c40c810507ca 0x1e2403985450f16 0x12541f28bbe820b) (w 0x21ec4288abf0fe6 0xbfc0d1887e82ff 0xd1c1a4821b05f6 0x53216bc68f0d6a)) (q (w 0x11dc06e83e5171e 0x19cc4e9887b08e6 0xbcc2ed881900ae 0x1aae3fc849480af) (w 0x299c593478b81aa 0x37440782ab029a 0x16cc33386790702 0x1f4628b87d08703)))) (q (q (q (w 0x2d523fccc151119 0x145c2808c2b1416 0x2c4e26785d4903f 0x68c0f8828710fd) (w 0x125428b8bea83e3 0x2e3e43a879f0f3a 0x62a1e3c3c70315 0x2f1a46fc3c711be)) (q (w 0x110424785d50982 0x106c46f8608891f 0x2ebe13b80f491bf 0x4ec2e983c514e9) (w 0xaec18a8a05027e 0xb404c43c58192 0x2cd40ec82010012 0x281618c805d05ca))) (q (q (w 0x219a5ecc05f0135 0xb925f0c5eb0bca 0x1740a041d983b2 0x256c184852697c7) (w 0x504238848114ae 0xc6417282050402 0x2fae08b83c50316 0x2d244e985f90f49)) (q (w 0x1cc2a281650c6a 0x1e922fcc3390f12 0x8ac52b87e3189e 0x13742ea8ab908a6) (w 0x45c3c485450bf2 0x18d419c861d030a 0xad462745f982ca 0xb9459687a513a6))))) (q (q (q (q (w 0x18742fc82eb05c6 0x1e242a2807317d6 0xf1419c863502ca 0x4ea15ac0f3022e) (w 0x17e618c82e5040a 0x256a0ecc31903b1 0x5042388a571416 0x222417282050402)) (q (w 0x1d52102c1170632 0x1e8c0b28447188e 0xad63c482b512b7 0x1cb42438a890ce9) (w 0x8140c54675822e 0x1cc2a281650c6a 0x23c416183390f12 0x19d415a895b022e))) (q (q (w 0x28a102c78901e6 0x5041008a570612 0x62c18c805d05ca 0x2215ac117005a) (w 0x62c2fc81d9018e 0x21fa15ac117056a 0x19a440382870602 0x18d419c82e50392)) (q (w 0x104000430182ca 0x36c35687df029a 0x16ec5ca83008ceb 0x37433a43018f4a) (w 0xce4403883d068e 0x2e5433ac1650c6a 0x6140d0830105d6 0xb2c07083c5056a)))) (q (q (q (w 0x45c08e80730a8a 0x2f7c3cf42b58f12 0x32c1008237078b 0xc642fc82e50cd2) (w 0x62c0b286350672 0x23c416180730a8a 0x45c3c482b5054e 0x1a740638b36856b)) (q (w 0x28a15ac2b5090e 0xb400f84a312a2 0x20ac50289a306ca 0x76c100845f090a) (w 0x50406580c704fe 0x17e40ec82e305ca 0x62c08b831900ba 0x3dc220878a83b3))) (q (q (w 0x3e22fcc0c91812 0xcc016845501be 0x9d423884810bf2 0xc5406482e3027e) (w 0x30843474275822e 0xce433a82190bd6 0x1caa18ac1650c6a 0x18d41a185eb0bce)) (q (w 0x402188c08bf3 0x5340a781910152 0x1a4440788a3043a 0x1a0424a86ef0dc6) (w 0xce45948b2712f6 0x1cc2a281650c6a 0xaac2c688668323 0xc542fc81910b1b))))))) (q (q (q (q (q (q (w 0x21d43d1853f163e 0x18d417281c90f4a 0x1cc2a282cb02ca 0x45c08e83390f12) (w 0xc56005872d104a 0x74c37780411021 0x6444bd8685092a 0x18d419c8b29164e)) (q (w 0x646116807302ca 0x14fc58f85d90b1a 0x1e9443a87a30cea 0x18d4005831505d6) (w 0x1cc2a282cb02ca 0x209408e83390f12 0x44c415400b8e5a 0x374355411385c6))) (q (q (w 0xce4594819112f6 0x163403981650c6a 0x1e7408982eb0cea 0x2c7c2eb85d90f42) (w 0x1e9443a87a30a7e 0x18d40ec81a10016 0x1cc2a282cb02ca 0x45c08e83390f12)) (q (w 0x2e15a872d104a 0x1cc0b2863504ea 0x81415a83390f12 0x23c4005411381e6) (w 0x45c07982050226 0x44e42f89208017 0x8641a381f10435 0x59431a83390cd2)))) (q (q (q (w 0xd1c17580730a8a 0x18d419c8755046a 0x19bc34685bb02ca 0xd1a0c8c7df0d5a) (w 0x8d446e81af050e 0x18d419c87651846 0x1f7c356807302ca 0x74e54488de835f)) (q (w 0x1cc08081910299 0xb5a0c8c1650672 0x11ec11a849710a2 0xce43bb8755165a) (w 0x1cc2a281650c6a 0x49424b41d98b76 0x1ddc3aa8b2d010a 0x201c347865710a2))) (q (q (w 0x59431a83390432 0x314c092c0730a8a 0x7c63c482e50392 0xba43d28293149d) (w 0x59431a88070392 0x294c3b2420585d6 0x6440f88205046a 0x1e240ec80730a8a)) (q (w 0x72439182188323 0x9fc29c82e10a2e 0xce43c4841b0c12 0x159a0f8c1650c6a) (w 0x1e4c26e881f0a72 0xb6c16e83470456 0x1a3435681f105d6 0x53433787df035e))))) (q (q (q (q (w 0x18d408084630232 0x1e24039854502ca 0x4920d7c1870672 0x5fa092c2e50392) (w 0x228c3bb8b2d137a 0xd1c41e86ad0d6a 0x6bc629812505d6 0x151407081d90322)) (q (w 0x18d419c878900e6 0x19e20c8c00b02ca 0xa245598b51161a 0x18d419c85e30f1e) (w 0x74c3d241af82ca 0x294c3d241d988c6 0x14e20ecc1d903e3 0x106c304827f0ab2))) (q (q (w 0x46423186350f4a 0x203c0d781d9030e 0x5940398101029a 0x1e242a2846b0236) (w 0xebc3cf42058672 0xbac1998347046e 0x7640c38185040a 0x1f7c40786ad035e)) (q (w 0x404235811b029a 0x1cc2a281650c6a 0x64400583390f12 0x18d45128088835f) (w 0x62c0ed81d982ca 0xbf2102c2e501c2 0x18d4070820504ee 0xc02102c2e302ca)))) (q (q (q (w 0x8140c381850342 0x3842f180730a8a 0x184423088d2840b 0x7642f181650316) (w 0xb4004427581c2 0xba45d980f703c6 0x78e14982a1053e 0x78c199818504e9)) (q (w 0x11ec3d081f901aa 0x1ddc0ec85d70bb2 0x178c10282eb0112 0x1cc0b2863501c2) (w 0x7661e2818a8113 0x1e740ec8a1b0f41 0x22240ed82011736 0xb9403985450316))) (q (q (w 0x74c23f8b2503b3 0x59431a83390f4a 0x63462481c683c7 0xb5c10e822b046e) (w 0x1a0c220817f0d1e 0x61401887770f4a 0x18d419c80e1030e 0x16ec039854502ca)) (q (w 0x71e17281c905c6 0x1e9435383e71341 0x7e65a880ed0b72 0x1cc0fc81c703c5) (w 0xce431a81650a8a 0x3124353827e838f 0xb5c07b82370176 0x1104228817f118a)))))) (q (q (q (q (q (w 0x18d419c80e10d46 0x16ec039854502ca 0x245c29c41e38eee 0x1e7c62486b304ce) (w 0x294c01881e3161e 0xbac3d283170636 0x3cc0d78089038e 0x1e242a281650c6a)) (q (w 0x2260c8800b0672 0xd1417581d3024d 0x118c0a687df0d5a 0x59431a83390202) (w 0xce459e8128824f 0x762094c1650c6a 0x6be3d281d308fe 0x3ac0768a970f3d))) (q (q (w 0x19a40d7822b046e 0xb0c093812903e2 0x18d404482a70576 0x1e24039854502ca) (w 0x2260c8800b0672 0xce43aa88750d81 0x23e2093c1010c6a 0x290c5ea83df008e)) (q (w 0x1e8c24a87f30cbe 0x1b8c093877710ea 0x18d4080814d0fbe 0x1e24039854502ca) (w 0x49e044800b0672 0x8d40928bd51041 0x1ddc3aa88750f46 0x59431a83390f12)))) (q (q (q (w 0x8ac1b78a52824b 0x11c409809d0206 0x5fc32f86b50d1e 0x4943bb88750f46) (w 0x15140b28635024e 0x2c19c878900e6 0x15a2005c089104a 0x3f2023ca0b16aa)) (q (w 0x176c3d640898882 0x2f64606409d8faa 0x174a081c009005a 0x303453a80331806) (w 0x4942458606824b 0x49e15d85a10652 0x3f404d801d01bd 0x5fe55083648253))) (q (q (w 0x29d42ea85d30b3e 0x6be1958be28323 0x83407e83c914e9 0xb404d80a3003a) (w 0x17ac2b187d48137 0x2641158347091e 0x11042ea80fd003a 0x3b424b87f31672)) (q (w 0x18d419c809b07be 0xb4039854502ca 0x2ce42f587d48137 0x32c076849717be) (w 0xbac051814507be 0x205c1a483450456 0x24016809b054e 0x15140b286350672))))) (q (q (q (q (w 0x1eca04dc05d00e6 0xd1c24a82cd0bd6 0x3f411584410432 0x1fc016801d0146) (w 0x15140b2863504d6 0x71e19c878900e6 0x3e407f801710d1 0x5e02f813114ea)) (q (w 0x128a076cbff01d9 0x16ac2c2818b15b6 0xa840a2413184fa 0x11042e981310192) (w 0xfdc3f9850106c6 0x71c1ef830911aa 0x18d407980ed1672 0x118c088893b0a8a))) (q (q (w 0x1a3443d846d08d6 0x1f7c37186ad0cde 0x1e240398101029a 0x2c0f281650672) (w 0x136c2ea41c7822a 0x174a0e9ca7506ca 0x2f4405141318262 0xf2428c813101e2)) (q (w 0xcbc0a280cb03a6 0xb400e80f68263 0x4c406481030012 0x4c626e85d48207) (w 0xfcc0928a750316 0x11ac00b81c70206 0x1f7c35686e30136 0x53443d866f11a2)))) (q (q (q (w 0x118c23680730202 0x59449d81150222 0x3cc19c87890016 0x118c079809b14c6) (w 0x19bc468887b08da 0x5343ef86e30d5a 0x45408880730202 0x1e2400581651276)) (q (w 0x2b4c1a340178672 0x59431a83390d6e 0x7404487f28137 0xb4051809907be) (w 0xcc027880c8113 0x3f2081c0a3013e 0xed42208055011a 0xf7c18483f70fe6))) (q (q (w 0x22406f80090206 0x80c065809b0dde 0x4f417582110412 0x4a2044c05d0282) (w 0x295c53a80330612 0x32c5ef408d890a 0x50409e80890412 0x1752044c05d011a)) (q (w 0x29d41048a570706 0x1fc463813b027a 0x2240028007018e 0x10c40a7408980ba) (w 0x228c42883db0fe6 0x1ab435a83df0fbe 0x82407783450146 0xce40a0813d05d6)))))))) (q (q (q (q (q (q (q (w 0xa9c02e81650c6a 0x1f5402b87ac811b 0x59431a833901da 0x1204429865300af) (w 0x224153808d08e2 0x1cc2a281650c6a 0x4f2044c3390f12 0x5fa046c141187a)) (q (w 0xcbc2ea813f0196 0x23402f812514ea 0x15c2608a44811b 0x120453a81d30baa) (w 0x18d40468471090a 0x298c039854502ca 0x3cc49d80170112 0xce4005878902ca))) (q (q (w 0xce40cf8796802f 0x1e7a02bc1650c6a 0x141c2928089921a 0x151431a832b0c12) (w 0x18d42838088811b 0xbac27540898a8a 0x18d419c86090a02 0x148c04440ed82ca)) (q (w 0x22453e81908113 0x20e404681e501da 0x53433788d104fa 0x454088846b08da) (w 0x1cc2a281650202 0x121c19c81270f12 0x62c0df80a2811b 0x22340528bb901e2)))) (q (q (q (w 0xe7c27540a58d4e 0x294207808908de 0x504175809b0e36 0x6441b1805f118e) (w 0x59431a833904fa 0x121c0d781270a8a 0x17c53a80fe8113 0x31c0c5813d0062)) (q (w 0x2241d7818a8137 0x121c0d781270136 0x49c04681af14fa 0x3cc00b848700ae) (w 0x4f200bc00b0f12 0x14a202bc4810196 0x1e22044c32b0916 0x59431a833912ae))) (q (q (w 0x1b0421888ae811b 0x2cb417881070cc6 0x18d419c87770eaa 0x19e204dc54502ca) (w 0x8dc15382d503f2 0x1ab416b83450456 0x1f7c43d880f0d9a 0xbc4083814d0cde)) (q (w 0x1cc3cb809b0eee 0x38404685e30a8a 0x59431a83390f12 0x5e00b85bb0016) (w 0x15140b283350f49 0x1e8c2de87a4811b 0x1e5c2a2808d045e 0x23641281650f12))))) (q (q (q (q (w 0xbac1f38827171d 0x1f8c40288510d22 0x18d419c8b390cf2 0x1cc43a882502ca) (w 0x37406d81ca8137 0x68441e88070556 0x161c0c582eb10ce 0x145c47f89f90c12)) (q (w 0x2b943ce879f153a 0x18d419c809b0bc2 0x1e8c43a882502ca 0xd0c480409b80e6) (w 0x18d419c838105d6 0x1e72052c07302ca 0x177c2f087a10fa2 0x8d43cf8755014a))) (q (q (w 0x1e8c04d822b046e 0x1e5c243854510ea 0x22c404688250f12 0x5c0b283390f12) (w 0x15143c4400b8016 0x23628b8664802f 0x26e0e181b50971 0xf62052ca7314d5)) (q (w 0xa5c30240ed89da 0xb0c09840ef96ea 0xaec2cb85d281e3 0x40e28c89a681e7) (w 0x2b645186d70159 0x4963ea85d90f91 0x1e72093c4470b8d 0x1e7c45083e70486)))) (q (q (q (w 0x1f0a094cb5101d6 0x202098c5b90b6e 0x19da040c5fd0a3a 0x20ca0bfc4ff0406) (w 0x30e2bf85810186 0x2920c8c5971675 0x84427f40a5899e 0xe5c238846e833f)) (q (w 0x17420e3c3d90922 0xffc23741cb8b2e 0x2e005879883a7 0x63c0d387010999) (w 0x116c256839b07ca 0xdb44608a7113ca 0x188437b86cd093a 0x16d42a187470db2))) (q (q (w 0x100435d41a78bba 0xe641f2818f03b3 0x279422d84390736 0xdb422388c114e2) (w 0x1d1c36c86210d9a 0x63e2d885dd0a86 0x5fc0f1c4610c11 0x5643bd41f189fa)) (q (w 0x27c41cc84ca83f3 0x1c445b483db00fa 0x1c1c46b86cf10a2 0xf9c29d891f0466) (w 0x8ce2da879a840b 0x2014121c1590ef1 0x1cc5a484410ea6 0x8ac0df826314fe)))))) (q (q (q (q (q (w 0x7ec1a98357064e 0x1e242a286790d22 0x1cc5a489d284d7 0x25ba13ac15102f2) (w 0x9d41a9826b064a 0x1e242a2800b03f6 0x2a24470426b8262 0x86432481c908e2)) (q (w 0x5440bc80731692 0xc4c5e983530456 0xa2633c869103f6 0x1e242a2800b04d6) (w 0x17843e5426b8262 0x2c1215ac5cb0f5e 0x168454f827f017e 0x9fe3c48b9f01ea))) (q (q (w 0x9fc0c4820111c1 0x5440bc80731692 0xc4c5e983530456 0x2c0fd826b056a) (w 0x1ea2135c7890a8a 0x1d4c3d187ab031e 0x1e841ab822b00e6 0x4c42a286790d22)) (q (w 0x1e8c223863e84ff 0x5440bc81310a8a 0x118c303427f84fe 0x28c434988e1052e) (w 0x8ac03982190392 0x1a4413f831317a6 0x9fe09885450cf2 0x118c24a8b531461)))) (q (q (q (w 0x1cd409542d588e2 0x83407a82970626 0x111c16a89cd0c0e 0x8ac0a880730f46) (w 0xad41898bd306a6 0x1514005826b04fe 0x7ec3cf412b8f12 0x2c135c8b50c62)) (q (w 0x1cc0c7412b8256 0x1e843ce879b0f46 0x9fe19283a2831f 0x4ac16088b5031d) (w 0x69a095c7890016 0x1e9424e891f00e6 0x25fc38287970f3a 0x16ec0988545056a))) (q (q (w 0x69e3cd818f0f42 0x2a640c4829701e9 0x29fc2e8845115fe 0x1e7424e89f685ab) (w 0x1e6c2a287470dea 0x17743e742d78262 0x1e8416b82db8bae 0xb563c482d50982)) (q (w 0x9c4175888f01e9 0x162423d85750bea 0x12743d187a50eee 0x1c7c3fd873705aa) (w 0x1e7409885450e8e 0x2c09581a71306 0xa41a942718f12 0x11ec2fa82eb05af))))) (q (q (q (q (w 0x1f143e3877d0b12 0x15143fd873704e2 0x69c4c182d50262 0xb6c00587890256) (w 0x63a098c7a10256 0x1e2400581310582 0x412095c12b0e52 0x532082c77902b2)) (q (w 0x63e0ac8131820e 0xf6c1ef8c291659 0x2e0439983670036 0x874115818d097e) (w 0x1e5c0e780730432 0x188434886cd0f3a 0x1e242a2800b0cf2 0x2d4415a812b094e))) (q (q (w 0x21941d1835c8037 0xd541a982c1056e 0xb0414441a78626 0x8644328af884e3) (w 0xb8c0e480ef148e 0x9c42a583131462 0x1cc33c8691101e 0x5443ce85dd16a2)) (q (w 0x1e242a2800b034e 0x23cc47040ef8036 0xd541a982bd056e 0x63445c84b8834f) (w 0xd5a138c22b0436 0xc3413882899106 0x1e240d38073061e 0x19e434880290016)))) (q (q (q (w 0x3bc3ce8b510bba 0x129c3c485450036 0xf8c10e401b8256 0x6e00d87a081df) (w 0x1f3c3e481fb0f99 0x2c135801a834f 0x2fb405287d484d7 0x129c13586270c62)) (q (w 0x138a00dc01b0256 0x1a9c2298be7030e 0xb040fd888d0b26 0xd5415e89b2814b) (w 0x15844d983548257 0x9ae42b82bd056e 0x9c63d184471001 0x5d4193812b0e89))) (q (q (w 0x1cc0c7412b8776 0x9c20c7c7ab0efe 0x2cb441742719046 0x1e5a15ac7a3088e) (w 0xb6e0c782d58bc2 0xb763df8a6d0eb9 0x17843d48a6d0ead 0xb6c33786cd05ba)) (q (w 0x5440bc82b505bb 0x208c2a2812b04d6 0x1ec2095c4a3014a 0xbf63d487ad0bf6) (w 0x2f9c153858704e1 0x1e242a283bb0e8a 0x30a138c4a3014a 0xd5c22382a71236))))))) (q (q (q (q (q (q (w 0x1cc3a9822b0f46 0x1c9c2518789020a 0x208c33c86910ff6 0x208c2a2827104ea) (w 0x6c09584a3014a 0x1b7a095c00b0f12 0xeec0ba8745090e 0xb5616a879c84e3)) (q (w 0x128c05288b50256 0x2b1a052c01b0016 0xb04353835309ae 0xc062a282b48257) (w 0x5440bc8315904a 0x1e2400581fb04d6 0x110430e8804865f 0x2d2418a82c1111a))) (q (q (w 0xcce2a2815102f2 0x1cc18088270485 0xaf41ab822b04c6 0x4ac1938ac7031e) (w 0x6c052832f0666 0x19e440786910016 0x1d72121c7890a8a 0x19240b18757039e)) (q (w 0x11c40398b490432 0x8ac0c5886304ba 0xd4c1aa82bd056e 0x151433c86910486) (w 0x1e2400d832f0666 0xccc09588250016 0x6c3c4800b065e 0x6cc25c4243814a)))) (q (q (q (w 0xaf41ab832f837e 0x1ec42f087cc8667 0xcd4160888c866b 0x1d421a1c441088e) (w 0xb6a1aec15902c6 0xdbe5a4835d12ce 0xdbc3928ac71149 0xd0c138878904d6)) (q (w 0xb6c3ef8c448703 0xd0c1c0815102f2 0x1e24005824304e2 0x4ac3a542438036) (w 0x1a34077412b84d6 0x534457866f06ce 0x1e543b183e9020e 0x1cc31687b10f0a))) (q (q (w 0xc845cf40ef8f12 0x164c5f382718312 0x1e242a280ef03f6 0x18c42f1862d034e) (w 0xe64118851481df 0x13cc10c82f505ee 0x1c1434686a91496 0x534335866f0d42)) (q (w 0x1e143ca8763020e 0x1e24039860d0f62 0x2b1c241841a8463 0x1a9c44684d714ea) (w 0x3bc24d82310582 0x4ac0a8817502f2 0x90c318862d034e 0x1e242a2800b014a))))) (q (q (q (q (w 0x24da052c5e30036 0x2194431820108c6 0x3be189835306aa 0x4ae12f8baf0e75) (w 0x21942928b2f06d5 0x69e189812b17a6 0x110407d80d50ccd 0x3b410c4231900a)) (q (w 0x1bbc37186911146 0x3b443a849881db 0x8c43ce80730a8a 0x2e7c1368b15037a) (w 0x544189854501ea 0x8ac5a4878902ea 0x69c5e9899d1046 0x6c05280ef02f2))) (q (q (w 0x118c4e642318016 0x8c4121c9ab041a 0x8c6052800b17a6 0x164c5cd8a77173d) (w 0x9b42bc832e85eb 0x8c412180f5173e 0x5e40d3831317a6 0x2c00d80a501de)) (q (w 0x15fc23588888463 0xf1c56a42439052 0x1e8c22387f085ef 0x128c12185871046) (w 0x295441442439692 0x225410e43218626 0x85423881c9092e 0x1f4a10ac313139a)))) (q (q (q (w 0x1c6c39885570b86 0x141c44481011022 0xd7c0018061042a 0x1304273818d0332) (w 0x161c2bc8a41185e 0x90c17b88250642 0xaf415b834f10ca 0x2d2411882a70582)) (q (w 0x5d40bc8073034e 0x1e242a280ef02a2 0x2c05283130036 0x69c0bc835480c3) (w 0x1d2a077c3130256 0xc4c03080ef05ea 0x18600d800b014a 0x1cec2cb82930b01))) (q (q (w 0x128c0c8818a814b 0xd4c132825f014a 0x1602052c2c114f2 0xc02077c2930542) (w 0xb6a0c8c78906ba 0xd740d3c8bf0fee 0x62c1dd88250322 0xd5c104826504d2)) (q (w 0x294030878906a6 0xcea10ac00b0036 0x1ec43ec8785020e 0x203c0c781270463) (w 0x25fc33c87270d42 0x2f72093c5450ff6 0x21440c784990bb2 0x171c398872f101e)))))) (q (q (q (q (q (w 0x20940938335088e 0x15a42b383df0982 0x97c1aa83230422 0xa9c15e82b70316) (w 0x1e2400580a5042a 0x3ba093c0610036 0xd3419888e7155e 0x20140768498842b)) (q (w 0x3b607585450f3a 0x1a54121c5db0f55 0x308c612847b1006 0x174c075844101da) (w 0x1cd217ac5451676 0xd4411582f50b2e 0x1cc0ba8151042a 0x856160878902f2))) (q (q (w 0x3ac2a282dd0d3d 0x85412f835106e6 0x544030801b0582 0x2c093817902ea) (w 0x69c18a42158f12 0x5d40bc8215034f 0x1e24005812702a2 0x133c4e4412780c2)) (q (w 0x19bc3468c27043a 0x41c457814d06ce 0x1e1c3b28c2300e6 0x2940a8817502f2) (w 0x2fb43d987cf039e 0x151400581270c4e 0x296030801b0f12 0x1a443a981630ead)))) (q (q (q (w 0x1e2403985450cf2 0x17842ec883e824f 0x1e7422080ed024e 0x6fc5a4807314fe) (w 0xd04075818b04c6 0xeec104822b0f12 0x49e5618a7881db 0x188437186cd038d)) (q (w 0x71e3c480730ff6 0x1d5c3ae82050ec9 0x58c62042058a8a 0x15140e38125040a) (w 0x71e3c480731692 0x81630e81630ea9 0x9407b8133038e 0x174425e857706ea))) (q (q (w 0x6cc24d844108a6 0xccc56d84d7037a 0x16ec076812713da 0x294160835314f2) (w 0x2c00d83bb00c2 0x25c04883c8804b 0x17842ec87b28123 0x203c40c818f012f)) (q (w 0x151421d86dd0db6 0x1e9459e812881db 0x24407b80d501da 0xffc53a846908be) (w 0x27b42e985830882 0x61c2cb8293053e 0x6c3c480250662 0x14ac0f382eb0456))))) (q (q (q (q (w 0xb041a98a790412 0x9603080a50016 0x24631886270fa9 0x16b4215842301fd) (w 0x3fc55280f681db 0x15450e8364824f 0x1b142c184690792 0x31c0998139026e)) (q (w 0x128c25e81270196 0x3b41a983bb17ce 0x6fc0d983fb00f6 0x14ac5718263037a) (w 0xeec1a9832303ce 0x51202ac00b0e12 0x50203dc13b08c6 0x9f44b5846b08be))) (q (q (w 0x82c03d80cb018e 0x15415e818b0696 0x15600583bb0e12 0xf9c48f8bdd105d) (w 0x4140e78aed11c6 0x203c0c78231088e 0x25fc33c86a10e0a 0xb5404887890a8a)) (q (w 0x32e061807b8936 0x12f400384a3145d 0x540cc837500fe 0x139c1fb809f0146) (w 0x20b420f836106c6 0xdba065c8250196 0x1e240c88335088e 0xcc410780ca81db)))) (q (q (q (w 0xd541ab893505d6 0x32e048882501da 0xbac198807b01dd 0x1ec420835280f7) (w 0x3b439280cb04ba 0x6c005882500aa 0x1840528091004a 0x15141b78804804b)) (q (w 0x17a43b240559692 0x2f1c2ab84970472 0x19bc3ef88d10dc6 0x2442a2812505b6) (w 0x29fc260869f1692 0x187404880550882 0x5d40bc81a70122 0x294048802502a2))) (q (q (w 0x9603087890016 0x15649a830d0255 0x27bc02a87351401 0x18400d80290016) (w 0xc34567401b804a 0x1ee432898280ab 0x2012052c28906a9 0x1874344835d0a1e)) (q (w 0x2d241ae8a7f0882 0x2440c58263037e 0x1a242a280a500aa 0x32e1608353061e) (w 0x23443d289250f39 0x22fc32686e9024a 0x62c1318b4906ba 0x8ac02a809100f6))))))))) (q (q (q (q (q (q (q (q (w 0x9400d80cb014a 0x1ee005878900c2 0x45c1ae8987117d 0x80403982e50202) (w 0x32c03d830f04ba 0x943c4800b014a 0xa4030801b0122 0x9b200dc061004a)) (q (w 0x2962012c1870312 0x2ac4347406182f2 0x6e5b3801a80f7 0x32e4128b3b01d5) (w 0x274c076c5db0f49 0x4163cb875507d2 0xcc4150835d0196 0x27a41a983570412))) (q (q (w 0x2d9c3c4806100e6 0x2c1a9826b06ae 0x1514005826b0e52 0x18c43cf40cb8f12) (w 0x49e37e800a824b 0x11042238a7f0f45 0x4a63ef86e30932 0x2d243bb80730262)) (q (w 0xd5c0df874506ba 0x49c4f681250f2e 0x2c5b387890196 0x3ac25080ee824f) (w 0x156c3e0412b96a2 0x72428084bd0a0e 0xf6c10c839706ce 0x1a444688a6d07b2)))) (q (q (q (w 0x206433c86210d9e 0x25844e9413780da 0x2ffc076809100e6 0x4ae1dd812b0f2e) (w 0x11428684470995 0xf6c03e855b0aba 0x214446887650ebe 0x206431081370d9e)) (q (w 0x1e5c10285db0122 0x6cc5a480730f4a 0x62c0d08725037e 0xd4c104801b0256) (w 0x1e242a283570456 0x32c048800b16ce 0x5644b64045824e 0x1442bb846e80fb))) (q (q (w 0xfe40f288ff1212 0x282c27d820310e6 0x7ec40f8c2b06a2 0x2542065c51703e2) (w 0x79448980030332 0x21cc2cd8501094a 0x1824302818b08c2 0x32c1a6826504be)) (q (w 0x234a065c51703e2 0x412023c51b008e 0x5e45b3878900e6 0x2d9c30e81510016) (w 0x32c005817902a2 0x2c00d804502f2 0x2ae42678c26820b 0x1942093c351008e))))) (q (q (q (q (w 0x6941bd802b0502 0x86c0c581f3001e 0x97c04280870432 0x1a34093822b04ca) (w 0x534457866f0caa 0x1d946118787020e 0x4143138bed0f66 0x54400d80e10196)) (q (w 0x1140bc807302ea 0x3e0058b670f12 0x1b02043cadb0315 0x7c408384a5117a) (w 0x1fe404087830ec2 0x1f4c11c80e88103 0x105c22384cb0ec6 0xf6c24b8499074e))) (q (q (w 0x234436686e307b2 0x41c0a6866f0fbe 0x2b1c0d080810eee 0x2d9c5a487890bbe) (w 0x6c30e82750f2e 0x1e24039817502a2 0x1140bc800f16ce 0x3c092800b06a2)) (q (w 0x9b40df81288103 0x125c23886090a3e 0x2d240a887df0dc6 0x1e5a065c34d02f2) (w 0x544065814d1802 0x2d9c3c4807302ea 0x204092800b0036 0x274a040c045001e)))) (q (q (q (w 0x2445a480730c3a 0x3a607687968197 0x54400780810196 0x2d9c3c4804502f2) (w 0x3e3c485450016 0x62c40f8a0b1781 0x145c1358179069e 0xd52022c2b7057a)) (q (w 0x20943104081909a 0x32e03983d90d9a 0x2af446983df072e 0xd54160808111de) (w 0x1f5a076c17904d2 0x1eba082c5df0bb6 0x41608287b30bae 0x80c4cf88cb0942))) (q (q (w 0xd54076818b0a36 0xaf4160817904d2 0x20419840ed856e 0x11e15b8355008e) (w 0x11c0ba81510725 0x1e241608bed01da 0x6c5b3800f008a 0x284408240478016)) (q (w 0x15a450588cb16aa 0xaf4023818b0a36 0xb045f680ed056e 0x2d9c3c4800f008a) (w 0xadc39d800b0036 0x1e242a2800b001e 0xed401983f6808b 0x25aa023c09f0132)))))) (q (q (q (q (q (w 0xfdc252846906c2 0x28c5f883b5097a 0x7c00a802104fa 0x11c027807f000a) (w 0x84410788d302fe 0x5e41aa8ac70316 0x11415b82bd0036 0x11e005800f0582)) (q (w 0x1f9c17e8c01130d 0x1d2c5a484970dce 0x169c250882300e6 0x182430284710b0e) (w 0x5d40c5851f03e2 0x6c563835502a2 0x1e2415b82bd054e 0x3c160804516ce))) (q (q (w 0x1d3203fc0470016 0x1f543b28787020e 0xd7406587970bb6 0x2063a585451692) (w 0x62c19188d3072e 0x209415a40998f12 0xd540a8854501d2 0x6c023807f0132)) (q (w 0xadc15e8b670f12 0x2c00782c1008a 0x11842368140808f 0x30ec105834b069e) (w 0x11415b8ac304da 0x11c005800f057a 0x1184431407f8036 0x30ec1cb807f0102)))) (q (q (q (w 0x11c1a78ac304da 0xb0415e82b7008a 0x2d9c3c4801b001e 0x27bc0c5400f8016) (w 0x1160bc872500aa 0x2f4c43281db103d 0xa41ab4045808a 0x2c5c4654045808a)) (q (w 0x76c28d846d11c2 0xadc443818b1492 0xb2c02282c1057a 0x62c14b8ad4808b) (w 0x97c18985170c0a 0x6c007804504ca 0x2bf416b40478016 0x3c0228265008e))) (q (q (w 0x97c432800b0036 0x3c005801b008a 0x29242368c3a808b 0xd4c1a8817904da) (w 0x3c005801b15fa 0xa41aa4047808a 0x118c2368a851876 0x11c57e88411492)) (q (w 0x11e007800b0036 0x3dc07e84250d89 0x53c08080d505d2 0x244094407f829a) (w 0x864220807a8103 0x1fc06a81c901fa 0x2041ab822b029e 0x15141ab81bd037e))))) (q (q (q (q (w 0x2d241898091057a 0x260c1ae80291666 0xc4c5998073057a 0x3c0228b670f12) (w 0x181a03dc00b008e 0xb84231846d0f1a 0x2c1203fca3111c2 0x5342ad81010a0e)) (q (w 0x2d241a981510f3e 0x1fb4388868f10f6 0x1cc03f81c90432 0x8ac5b387890a8a) (w 0x61c014812506a2 0xaf4599807b06a6 0x6c0078045008e 0x166c5cf400b8016))) (q (q (w 0x97c1a8400f8312 0xa609a86068037 0x1160b2815f0ed9 0x11e0af81590ecd) (w 0x1e0203dc36d0f81 0x1dd203fc7d508f6 0x5dc5da40818892 0x57c3a7409184c6)) (q (w 0x11243b7409982c6 0x1dcc0b387808197 0x3f604b824281db 0x1a5a093c177140d) (w 0x138422b4129864e 0x4ae353888d093e 0x9fa09bc36d1555 0x1cc09b41398312)))) (q (q (q (w 0x25c07e87ce826f 0x3f61f38804812f 0x117209dc177127d 0xc9400d416786c6) (w 0x5de57b8b9e8037 0x62a0bfc3251575 0x9b20c7c35d0776 0x279c1ac4191841a)) (q (w 0x5e44be41a182ea 0x69e4188218834b 0x6f6611847b1849 0x3b20e3c4490ee5) (w 0x22ea0f2c8030e82 0x84c03241e78646 0x7c610b872280cb 0x4e20f9c63309dd))) (q (q (w 0x16cc495413983f6 0x83e0c385a8840b 0x2c6210ac633102d 0x14dc1d442178bb6) (w 0x8c629b86ea843b 0x1fc211cc5451219 0x56400842438c5a 0x9ae31a88528023)) (q (w 0x2bb2136c6271309 0x7ec39e4275983e 0xa26250857e84ff 0x852025c04b16e1) (w 0x18b42264215866e 0xb5e1c58a90856b 0x8e2118c6310461 0xcfc30742398c66))))))) (q (q (q (q (q (q (w 0xb76312853285b7 0x9b2135c33704d5 0xcfc333426d82d6 0x2b62dc80ac85eb) (w 0x29c217ec3e907b1 0xd841fe430187d2 0xc862d98762862b 0x1ea2197c20103d1)) (q (w 0x17843b5433186da 0x3644b643338ee2 0xcee3668a70866b 0x1e1a0adc15b0ea1) (w 0x54c0ad434382a6 0x15043e0415582aa 0xcd43c0415b8a6e 0x21ba1a5c7ad0ee6))) (q (q (w 0x75c11243238646 0xd3e1258350869b 0x88a1acc5410f8d 0x111c3e9436f979a) (w 0xe0622387b086f7 0x29921c1c25106ad 0x1d42894325864a 0x179c2f288968717)) (q (w 0xe665688bc68727 0x3de063817301ed 0x2bc20d7c173035d 0x1f9c2a743a383c2) (w 0x186c37786e70d6e 0x15442a687e88753 0x2b8430d83a90932 0x7e60b281f88753)))) (q (q (q (w 0x3da1d7c1650f69 0x1d410f43b58062 0xabe1578510843f 0x29421e2c51b169d) (w 0x288a1e3c7fb0d5a 0x15043d443e38b12 0xfe614b871c87ef 0xe521fdc53d0f7d)) (q (w 0xcc201ac4df006a 0xfea198cc270bb6 0x3042c243958a82 0xcc38c40c1817e) (w 0x1d44728057013e 0xce12d821f00b2 0x1c0a02bc40503b1 0x6ec5bb4059803a))) (q (q (w 0xba204fc2270452 0x8943c441d983ba 0x1d540f9879e85d3 0x12e40d98bfa83e7) (w 0x1e5a1fdcad7099e 0x1f221fec7550c8e 0x1d52202c53d0a6e 0x1ac3aa440f9382)) (q (w 0x107e0358750882f 0x1eda212c06b0ec9 0x307c540444d82ca 0x117618f8afa88b7) (w 0x2702240c5971331 0x1bc2247c3e910b2 0x15043da449f877a 0x279c0938754897f))))) (q (q (q (q (w 0xedc61d849e824f 0x117622e818a876f 0x62c1c1c2bd0705 0x5d424fc3bb0646) (w 0x1592266c00b0997 0x96c38743bd877a 0x138628b8a0a89bf 0x2a273c2ab0c79)) (q (w 0x20743dc44eb8446 0x13be19b89ce89db 0xb94171827716ed 0x14060cb891489e7) (w 0x88a286c1950e71 0xbac5b6450f837e 0x1f92288c3450456 0x1ac2289c06b048a))) (q (q (w 0x14441a445158cb6 0x14a60dd899c8a23 0x1e8a295c4dd0ac9 0x14f43e645338b5e) (w 0x14ee29e87ce8a73 0x1e2219ec33d0cfd 0x7c0ce453f813e 0x2c0426e8af2803f)) (q (w 0x7ec0c384dd057e 0x152e36d843c8a87 0x2f4c18982b911c1 0x7544eb8bd28a9b) (w 0x1ac0a7454d8a9a 0x154614e82c48a9f 0xf6a2abc36707b5 0x22b45b4455980e6)))) (q (q (q (w 0x15d610981428ac3 0x259a2c4c81b029d 0x38a2c6c54907ce 0x2d6228ac2150a2a) (w 0x2a402080130346 0x53c0a6821b0432 0x4e143880f0d22 0x1064dd820d12b9)) (q (w 0xd1a0d1c51b17ad 0x4e35b83490026 0x35c07180a70295 0x1ab438a8204814f) (w 0x183433687df0fce 0x278a06bc2b10c32 0x19b43ef87e70d5a 0x191210cc6190c1a))) (q (q (w 0xfb42c841ef83de 0x13141c98419051e 0x171c2e28499092a 0x1ac435a87e710a2) (w 0x18bc15882150a2a 0x26b210dc237066e 0x8240f1428f87ce 0x9ea0f1c51f1876)) (q (w 0x1f6c3dc433780ea 0x175418484568727 0x159c12a81bb0016 0x1cc29f43ed89ba) (w 0x140c2b5441980ce 0x3bc3d0450389ba 0x14fe53a80f08a2b 0x174c2c8c2990c0d)))))) (q (q (q (q (q (w 0x2a240c5459f8b42 0x16a62678a728b4f 0x19f22b9c5730315 0x80c0c545ab849e) (w 0x16f65c488e08b6b 0x17422e1c3f904f9 0x131c3cc45cb871e 0x1e6c24e879c8bcb)) (q (w 0x17a60ae82da893b 0x28fa2f5c5251535 0x102c21645f98ff6 0x2dba2fdc29f0012) (w 0x2e242e9460f849e 0x18760ef85108c23 0x12de4ca8385096d 0x30bc3998bf90971))) (q (q (w 0x9260eb82488973 0x160a21fc6db087d 0x67a312c2a10526 0x3642a7419f83ae) (w 0x12cc111463d8ece 0xb405045638ac6 0x70c07b402d80ee 0xaf44c140f78062)) (q (w 0x191e269856a8c7f 0x1f9c35686e30aa9 0x4f22aac66d0fbe 0x10a4069464d818e) (w 0x195e14c869a8ca3 0x754187824b16d9 0x72e15c81ca8cb7 0x115a32fc02106e9)))) (q (q (q (w 0x15442ea46638016 0xdcc30745518b9e 0x19960ca82268c1f 0x6fc03385570979) (w 0x155e0ca8b430452 0xb8c333c46b0b09 0x88a077c27701de 0x16f200fc225003e)) (q (w 0x19a6100820d1736 0x226a335c3e70931 0x181233ac51d073e 0x20da18bc31712ca) (w 0xe1432f467783be 0x65432382270976 0x145c38b438589a6 0x12ee1418b8911e2))) (q (q (w 0x197a33eca3308dd 0x2414459822712a2 0xadc44e465f8316 0x110c22286c28cff) (w 0x1ab439389628d03 0xd545cc83528d07 0x1a260fd87a48d0b 0x1a36313847b0c91)) (q (w 0x2062347caeb0f41 0x15041b6854b8a96 0x17762ee879c8d23 0x1a5660f85df0ff5) (w 0x1b2207ec53701f9 0xd6c2018a21142e 0x228c36b80ad0872 0x126440286e30bc2))))) (q (q (q (q (w 0x2b660f836d0a82 0x340fa828b11ed 0xd2405380e30356 0x139a0fac14f01ca) (w 0xd1c1a2823b047e 0x126432a86e88477 0x24422e423f810a 0x55c37640918276)) (q (w 0x7d41a241578672 0x8a403a826e83eb 0x186c616426f97ee 0x9545a1428b8c2a) (w 0x24d444080248807 0x69c1678806804b 0x213a0d3c6170c1a 0x69c16682d10fc2))) (q (q (w 0x3ea0d3c60d00e6 0x6fc33d402f805e 0x177c3cb42cd9856 0x1bba22ec7a105a3) (w 0x183411b8bcb0026 0x139e03986170c32 0x77c11281b30e15 0xc5e18b818a8cab)) (q (w 0x22e07d808b01f1 0x1d3a33dc7dd1869 0x190c34046978892 0x1a760ef84fe8d37) (w 0x125234fc45f0afd 0x10bc1ed46a18dc6 0x1aa61f381c68d47 0x1aae3d981310f0d)))) (q (q (q (w 0x1ac63d485db0f8d 0x236459d84510589 0x6140c486530b2a 0x108c46784568d67) (w 0x1e8235dcb3b1626 0x2d442a546c5959a 0x185430c81368a97 0x98c4b2818a826f)) (q (w 0x9a40bb825d065e 0x6245c641778626 0x18ae223862a8dbf 0x1252375c1970711) (w 0x15c21c46ed888e 0x2afc0378071079e 0x17743d046f1977e 0x1e9c2f087b68def))) (q (q (w 0x3408f80008dfb 0x39407182cf007a 0x19741a2814f014e 0x10ec36e86b7101e) (w 0x185430c860d1296 0x21ca006c0d902ba 0x10242c140e389aa 0x59437e40e58b32)) (q (w 0x1d5c2f0875c823f 0x1de42f0877e82bb 0x2c1938a128e03 0x58c199870102ba) (w 0x54408f815f02b2 0xc7451b411f812e 0x284c0bb8354863b 0xb8c08d835d03f2)))))))) (q (q (q (q (q (q (w 0xc740fc831302a2 0xeb4004417785aa 0x3d45098154863b 0x1a141008117056e) (w 0xd4c1aa82e305c2 0x54c3b8415582a2 0xc9e3bf818b057a 0xc4444183430ee9)) (q (w 0xd0c2ec83268687 0xc44187830d02ee 0x5a43ae432785aa 0xd0e3bf818b04c6) (w 0x62c13181690ec9 0xd5c1a185d90f0e 0xc341878311064e 0x55416a817702a2))) (q (q (w 0x5943de415585aa 0x11320bbc15502ee 0x5560aa81770bb2 0x15fa0bbc04b0f3d) (w 0x76c4cf43118b26 0x54e0a98334864f 0x152219ac6271245 0x120c4844343867e)) (q (w 0x116e314845a889b 0x1562277c63309dd 0x307c09845498a8a 0x1566318866a8263) (w 0x1a72157c62f055d 0xafc13f457f9786 0x3b6076834a84ff 0x123a1a5c6310731)))) (q (q (q (w 0x18b4395416382c6 0x123e31985128733 0xa3a289c33f0b11 0x16e4348428f8a6e) (w 0x12ee0c484ba8b13 0x19a20d3cc1f034d 0x189c4c046298412 0xf8e31183e28c67)) (q (w 0x163201ac3610069 0xa842fd458d8c62 0xe1612a83848543 0xca1d4c6350751) (w 0x185410c403382e6 0x155631785548433 0x4a273c16509cd 0x18bc1e340138672))) (q (q (w 0x86e227821a878f 0xd1a056c5b90159 0x1ab4227c341116e 0xce619c814f0fbe) (w 0x123a13fc18504fd 0x18c4147416182c2 0xf8e2eb83e2851f 0xd207ec63101f9)) (q (w 0xcfc2c6403587ea 0xce08a8032867f 0x1e7210dc6150435 0x133c55c41f783ee) (w 0x25743598742891f 0x135c251458d97ae 0x188e4d2843a8bf7 0xb8c48e84670b05))))) (q (q (q (q (w 0x111c1cc462f8626 0x7dc1898ab68c6b 0xcbe442832e8cd3 0x2ea425e80211515) (w 0x2eec07a81b50386 0x2f4c33489cd040e 0xb8c02884a3065e 0x18bc2cd86930626)) (q (w 0xb8c33381f70dee 0xb5437b81f70626 0x36225800c81eb 0x119c1e1897905cd) (w 0x133c52986071736 0x164c45589470946 0xb540fb86f7113e 0x76608d81d885cf))) (q (q (w 0xd9430383c31735 0x164c26b84d514a6 0x181c23382e2865f 0x1bdc0fb82d50b26) (w 0x12f41c384568ccf 0x199c52981b50586 0x128c20e832f0d4e 0x1bdc3d1889f05ce)) (q (w 0x7a2173c2d503ee 0x224c1708185032a 0x128c0fb84bd05ee 0xe1c1c786f70b0a) (w 0x15862b0814e8ccf 0x2b52334c2530a01 0x11ba335c2f715ba 0x118c2ff4691946a)))) (q (q (q (w 0xb9c41c87a28bff 0x2412173c1f70dee 0xdd408c84bd16fa 0x9143aa85010012) (w 0x1adc26083470456 0x15641f386ef0962 0x55430a86190c1a 0x7dc2c1859b0b0e)) (q (w 0x111c37b85850946 0x1a4e16a81d905ce 0x62c26982550acd 0x1a4c3cf852306d6) (w 0x17941b284a30016 0x166c2cc858501ea 0x1bdc0fb82d50b06 0x3d43cc82e70b76))) (q (q (w 0x24334875486d7 0x40408c818b0d82 0x76417082e303aa 0x111c1b582eb0016) (w 0x3d430c860d0bca 0x7dc16a859b0946 0x161417385bb0b06 0x148c40a436b8dee)) (q (w 0x90c1ef83e70f3e 0x185430c879910ea 0x5541b2836b0b76 0x160c2cc858701ea) (w 0xdae37b81f705ce 0x19ac17b80350ea9 0x86417589c10cce 0x55430a861910ce)))))) (q (q (q (q (w 0x46400483710202 0xdac1af86910236 0x128c0fb82d50b36 0x1bdc2c185870b0a) (w 0x16ec43a403585ce 0x86401a87988433 0xbda01ac2e701ea 0x65c25e84d914a6)) (q (w 0xdc401a85e50016 0x1a4408d81190012 0xb5407a836b06be 0xb9c2dd85830b36) (w 0x1bdc2c284a303ee 0xb540fb86f70bfe 0xbde17582e2806b 0x1c521b5c45f0069))) (q (q (w 0xf9c37782430d6e 0x22cc3cf43718ab2 0x2c33e8a5306e2 0xdb43cd846908d6) (w 0x26944ac843906ce 0x185430c860d0c46 0xb540fb81550dee 0xdac01a83ff05ce)) (q (w 0x16ec43a80f50f32 0x294c303437185ce 0x37406d8c1689b3 0x228c2a7823b07b2) (w 0x1b8c35b880f05ee 0x1b043f981010dde 0x185c30c860d07d2 0x8663aa821900d6)))) (q (q (w 0x19f40ec831d14a5 0x1034234846b0016 0xb541b5879d0432 0x16ec2f286f702aa) (w 0xdc40fb803501ea 0xd607a879905ce 0x19c039834d0f11 0x92c483835481eb)) (q (w 0x7662848a5e82ab 0xdcc247421987ce 0x12b419887fa85cf 0x62a17bc6f30b72) (w 0xe34112431d87f2 0x69b 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2139948428184489377798),(5,1425561),(6,4538444022771800801305),(7,9335147007963584495797),(8,68723436568605),(9,1072094763705943442779546058766),(11,1425519),(13,1139543209829400749),(15,1035924683063902376),(18,76473413397078220452659344),(19,1777775),(20,9335174031757284933784),(22,62870636662092568835793031),(23,65289410679054060817121415),(25,8892118859784725340299),(26,15704932475),(27,1049431081818857606),(29,1085473625216540847),(32,1121528813870252205),(34,12886147105),(35,10470228001),(36,111611974123661),(37,1974335),(42,869297544567718041),(43,4243124977508542398470),(44,70729023424472431063023751),(48,1085473625417654417),(50,130302598029450),(61,131956831289415),(62,157234122432534),(63,1135039057962598493),(64,138548666663001),(67,9187518998980616093849),(68,139101979648157),(69,65288783350142316842197135),(70,1139543212648005808),(72,1121502420826038417),(75,138554170097787),(76,10201727009),(77,127008761127081),(78,1135039059975954544),(79,6899915548466227757198),(82,869297544232173721),(83,708186330525516752222779809811),(86,316947108243342007241455960087),(87,6368978707372809879956005964824616),(94,116009685147786),(96,133605830647955),(97,1099011914909302969),(101,126454038577241),(104,544757697290793403921059741836),(107,710654055225020304798582571033),(113,1139547610560651485),(114,139104530112690),(115,1121530463943221474),(116,16912957563),(117,1884279),(118,10552618576337484054640),(119,133605830910133),(120,1121528812863299737),(121,1121529912375025817),(122,129204428840975),(123,70426164699198327459307665),(126,4501537040869473370144),(129,1085496716571312273),(130,138554706968699),(134,34457485285851971472023562),(135,8892389116999019921579),(137,4612104892779514535976),(143,128655343706145),(146,1966209),(147,1085473624343945232),(148,1139516820946133137),(149,76473745663672969271255192),(152,1288061931168702478),(154,1121530462466408600),(155,4538362961275834859545),(156,1139543762806513837),(157,106114483200145),(163,1139514622124327080),(169,157234122432537),(170,869290946961080462),(171,11806492703664504242205),(173,16108011631),(174,1053944577050763280),(176,508942495779045393),(177,576511333999263761),(179,1117012018358452376),(182,2064447),(184,1085466478122492076),(187,917567),(191,1139544861915488429),(193,222104838832168),(199,7121217923957040218145),(200,8855504605810728960144),(205,1085495067505139857),(207,1058470169931014317),(208,7121271971551621914777),(209,9187564045425672847533),(210,869295894494912657),(211,4538191808547143409696),(215,76472675437226785036771473),(222,1134992877668769873),(227,131951596798041),(229,1121529913448865973),(230,1121528813870399654),(232,32038452888361113923944458),(233,120959836307539),(236,37783101309046964621672477),(241,139103992946861),(242,39880004305818107918220658503009894462),(243,1085473624679514269),(247,1842000838185541672),(248,1080969473349263407),(249,1657456613932204097),(250,3568508561318233475046334236066302561083375626),(251,16913350779),(252,12886179873),(253,139104932995265),(258,13872528070710124806169),(263,9298280542513239957673),(266,11806425149669892284448),(267,114852675792881974466011165),(268,4612194984013112541213),(269,2495035997197217640109443784056854),(270,13245338767805148405830),(271,1085463728873414795),(272,1121528812326428817),(280,508963938671919136),(281,15436013683),(284,1657386792527601711),(285,7870367246532081400369504906903569),(287,316939249376784114384988389388),(289,36574359997409868644810784),(291,8670811983992216232071),(292,1058442131310518414),(309,4169378527561963135008),(310,4612082370932885618717),(311,594269253753459172555980325003),(312,9335151511563211907253),(313,4427745561524495081490),(314,316949526648482626907777875994),(316,99517816004722),(317,842269349196734606),(319,136905372475561),(321,139104060121269),(324,1099011915513651410),(325,109412398897132852944322602),(326,136347831410803),(327,508955141102370830),(336,66498890031615083761713286),(343,96718529974004235079254033),(345,2361439975203838165016),(346,193522167259168),(358,1139543212648169641),(360,12483256435),(361,9335137971074227364009),(362,15704998011),(363,1135044011537080521),(365,157233317150745),(366,37783285803524144297918512),(371,76171514199764861837574320),(372,96768432914478),(374,96718788228419618550841369),(378,4722915986898524831766),(379,68626507019125040004354816914691473470),(382,1504262753647468558),(384,183625354190862),(386,9187451442788792991913),(387,5132063722038993922395282962063532),(388,136903225057464),(389,37478951172067865624117276),(392,1139547611231699154),(394,14295900304),(395,9335115453624973869224),(398,1139531664017686696),(400,136349106495504),(401,869290946961080477),(402,1139516820207960209),(403,1085496717980688557),(407,76473745663676820716421307),(408,1135033562417815623),(409,1053944577587634200),(410,1585335794216992797),(411,842269349196734603),(412,2398346971950310670350),(413,233653133770766),(414,842269349196906635),(415,508955139558866966),(417,157233317150742),(421,34155991723241356667510816),(422,76171182131347187582713998),(423,869298094524981421),(428,138553901154415),(430,10470162465),(439,8633913992795529773222),(441,1121528813870096557),(443,1058449279075868826),(445,136355548889177),(446,1121523864255791257),(448,136351924822074),(449,869290946692645017),(450,1085494518957334697),(452,127008761258150),(453,1058442681200550027),(457,12323506010706632294464),(458,15705358447),(460,36574359997412068204937248),(465,129207784300683),(468,2474753588802491892892814755168288),(470,96218610016391),(471,126456722931745),(472,37480722275694266527842348),(474,55616823408919120069157009),(475,1085496717645291693),(477,106115020071065),(478,1085497268139434189),(480,435806883542358030672054009992),(482,9150670557278186627245),(483,344402311568627399013821169843479637327904),(491,1094503917571219660),(497,37783396492987540009615392),(502,9187564045974153863337),(503,74962256293718159898493070),(504,842271545871089778),(507,126456320352314),(508,139102986346675),(509,76171514199766513923932334),(510,460557220555862572927285731360),(513,1085494515534741673),(514,16108044399),(519,1288108662426173466),(523,1179663),(524,842274847224807439),(525,1139547611231649980),(527,85771570872335),(530,138548129792015),(531,102816485367922),(543,1932109116831481878),(550,1139547061408899277),(551,11806208975238779502624),(556,16644776088),(557,11806479192865622130720),(558,16241868923),(574,4575211411229903487004),(576,9187573055923462799541),(580,139103053611165),(590,128658296430691),(591,869290946088640665),(597,869297544769167533),(600,36574359997418665274900512),(602,1094478076094881962),(603,127558852821201),(604,9150666051479267565734),(605,9335137971623983227054),(607,126456723005504),(611,136349642924089),(613,106114617417881),(614,12953297049),(620,1139544860908806312),(623,1085494517279613073),(624,1139543212648112304),(627,554004882748088367),(629,96768433111193),(630,8855301932278463569979),(631,11806425149670160719904),(632,8671010152272834715817),(633,8965964399368870363290),(640,1040428282691068039),(641,1121530463808782505),(645,1058449279075877039),(646,1121523314097250473),(647,1049434931854647462),(648,6490834115640004345507510917464096),(649,33247231138525652799635470),(650,124257498996850),(656,842268248410013742),(659,9187564032779745624237),(660,76473745663680668939722921),(661,1121528814205796521),(663,9298244509318174605513),(665,16643973235),(666,131957100691567),(668,136355146301551),(669,138554169589871),(671,1121528812057993369),(673,1121529364297031849),(676,183623811121199),(677,599201669141852719512117821462),(678,76473745659151227903410351),(679,1288063580436086801),(680,9187523502581048737944),(681,1121528812326486185),(682,5821351173405017512844111217360928),(683,100953829121806994521309264),(684,193521630511136),(687,842269899086971035),(688,4169297461117792206862),(689,72846377854976078946623658),(697,8892389088408227872910),(698,71636972226331059042861204),(703,1058470169796796589),(708,4722915978654939332630),(709,1121502422705234089),(710,5111783787710920992413176739266705),(712,1139544860908789941),(719,1139547609688113333),(722,1139545409590984885),(723,9335174018563078193320),(724,1121528813870399705),(725,1085495065290580110),(730,103915929821352),(734,1089974476467544234),(735,15906463915),(737,1139531664487506066),(741,1121530462198112440),(750,15704481907),(754,136352327991353),(756,157234525233177),(757,1139543211641249949),(759,842274846889312426),(763,576525628388671510),(764,2596450522304369702148164704141344),(765,1121524965713928361),(775,9187564043223696793773),(776,9187577545776241746090),(777,1139513522210095258),(782,6490952961510737668298525853024288),(784,15643415502336132235326),(785,344402311548337552701957018775595346296854),(786,133604757184693),(788,9335174000421002158253),(789,1693419988130340967),(791,9335151513209727836338),(793,309521886412770360651747164189),(794,4464643554371590094880),(795,213856219643910),(796,139104597278893),(797,216055242899462),(798,86443952171178213740085265),(799,869297543762387097),(800,222652312666118),(801,224851335921670),(802,224853617901608),(803,1085494517749383337),(804,316949526648482644501373370400),(805,3547451),(806,66496823744058005826723980),(808,995394484165582994),(809,1121528812594897041),(810,1058448728514699406),(811,136904768463029),(812,3547409),(813,106115422871725),(814,3547417),(815,4888640140242279976045529305309356),(816,1139547609419391129),(817,119311240331438),(818,1040428282691264654),(824,316949526648482628006484115482),(825,316949526648482628005477400590),(826,1139539912099848367),(827,9335137998015013806255),(828,15938563407515485061182),(829,132505983983792),(831,8892199941622327533721),(832,27381145676),(833,68460130358657278209707725683519914009),(834,869298094256513184),(835,15237587128865694507070),(836,136905372475516),(837,76473524293741835720483018),(838,309521886412770356253700653085),(839,1139540460714762354),(842,15237587130515297517627),(843,83572548116496),(844,4575211410680147673116),(845,400862149485871110),(847,134156727894237),(848,1855553421395558432),(849,12322961030072750440462),(850,1085497266260017296),(851,1139547611231748280),(852,131951596609617),(853,708177871660764664016010477582),(856,1135033562417815654),(859,3547457),(860,1139539910891774106),(861,9187564043223495475352),(862,222656742391880),(863,4501275802401184653337),(864,576509134976008209),(865,224306009833544),(866,842266599142613106),(869,3088719),(870,3481935),(871,3514703),(873,3187027),(875,3383639),(876,3449175),(877,3514711),(879,1139543759182471338),(880,531463243097653273),(885,1040455772226838663),(886,1585337445699518496),(888,3813816731584939756020185656430785905677303837),(890,3449191),(891,16242262139),(894,1053947878404218944),(896,1053944577856069660),(897,8633913992245169733770),(901,1058448728514674830),(902,47690942924517967695585740366639530009),(905,21270122547481245141431124632495456282),(931,15495841549746455822398),(932,133605831123122),(933,16644964481),(968,131957100232815),(1005,183626025746502),(1006,14832836817),(1007,3383583),(1009,2596450522304369702148164972576800),(1011,3449209),(1013,1094503917638443206),(1015,1966191),(1017,193519952724033),(1018,34156213174246631775928337),(1021,15237587132714522099774),(1022,1089973925570625682),(1023,508966138500808736),(1024,2596450523211359444474287360557112),(1025,316949526648482644501910241312),(1026,316949526648482642302350114848),(1028,119311240405195),(1029,15090724715874849243146),(1031,3547423),(1034,40047780536706683168036730033771315232),(1036,15790989454925808648254),(1041,16644882551),(1042,2031735),(1045,1094477525801844870),(1049,102266997989522),(1050,139104596893867),(1052,1139547611231568050),(1053,1139543212648317130),(1057,9335174031209408135340),(1058,3121505),(1059,1121530463808848073),(1060,508955141370806286),(1061,579425760714622238660811366566),(1063,96718788228420168709439520),(1064,3514721),(1066,1139516821281800360),(1069,1103511113872875695),(1070,10537361542),(1072,70729023428980979902242951),(1074,106115288629401),(1077,2810143),(1078,35666558620874594459009046),(1080,1139516820342284448),(1081,16980353224),(1082,2031705),(1083,2892119),(1084,3416445),(1085,3514655),(1086,9187573042176412975271),(1088,76473413397078220452782240),(1090,106114953126063),(1093,213310893555784),(1094,1139547611231617208),(1096,1139516821147631770),(1099,27808540770861508565794848),(1100,1058448728581857446),(1101,1062978718233223343),(1102,1085473625686343855),(1105,3383631),(1107,1589831146970595342),(1108,9298280537558256320614),(1109,1139547611231748312),(1113,1085494517078286505),(1114,2031745),(1115,1572993),(1119,106394770402078996147732512),(1121,1134992872366907451),(1123,7563885732483294199948),(1124,842269899086766219),(1125,9150670557827942449320),(1126,1035930179346415643),(1127,132505715417264),(1128,3481969),(1129,129206173802669),(1131,3383659),(1133,136351858401432),(1136,1089974476467503274),(1137,1080966175620202523),(1139,9298244509318241452204),(1140,76171219020309195453202601),(1141,136352328261805),(1142,2535603292888287698282354818940957),(1144,102816753819802),(1146,9150454358654194024600),(1149,1044962122311000233),(1150,1058448728581857422),(1151,1139544862318485724),(1153,139104060407989),(1154,8634098642579275219111),(1155,103915594293390),(1156,9335169527061703000269),(1157,103916332540050),(1159,134706416214162),(1160,139102985756733),(1163,1139543212648366256),(1164,186372858675272),(1166,1139544860908855483),(1168,224308761436232),(1171,7084252354570109820987),(1172,9298280542513307254996),(1174,188572150399041),(1175,58657236168828602562477806541983154256),(1176,9335174029561080512725),(1177,9335151511563212128460),(1178,106115020226720),(1179,869297544030929050),(1180,1139543212648243404),(1182,14564253830),(1184,1040455772025503878),(1185,792729753094414482),(1186,1585334694973800473),(1187,136905573990569),(1188,1139543210835968173),(1190,1135043461982658740),(1191,1288063580436119577),(1193,102264782405655),(1194,130304812941480),(1196,1245207),(1198,1121528813870252208),(1199,38689980055630281416376342),(1200,1277985),(1202,134702725243050),(1204,38688873214947163669479438),(1206,1288061931168702486),(1208,1139544311555645621),(1209,1572897),(1210,38689684907725102332297248),(1211,38688873214947163669479446),(1213,222659493994568),(1220,13577380161132323242032),(1221,261224173362364431),(1222,1121523315976634537),(1223,101716839465128),(1224,26642948172),(1225,1094503917638443208),(1226,127558852821192),(1227,1139547611231772898),(1228,1121530463808970968),(1229,1139547611231781084),(1232,136904834941030),(1233,9298276039463033012434),(1234,56995782313638183568806603753196552224),(1236,1121529913046376658),(1239,7261719205999306652567473989894214),(1240,139104530301141),(1242,129758144053387),(1243,183626025984074),(1244,79172421034033),(1245,1121528814205984976),(1247,2454463750953219159591777212825625),(1248,1288063580436119569),(1249,1139539913509134509),(1250,1657393389933232205),(1251,186368428949510),(1253,1121524415823511724),(1254,1139540462862344379),(1256,316949526648482628005477433366),(1258,130873193419039960964988960),(1259,136902151184556),(1260,2596450522304369702148164972642336),(1261,1139544860908806301),(1262,9298240006267967611082),(1263,76171292834334579537576138),(1264,14905261979071691423773),(1266,188024206442515),(1267,106115557032093),(1269,4464526432741718720537),(1272,1657393389933256808),(1273,103916265373864),(1274,1121528813870399688),(1275,13208400242012188368994),(1276,1139543212648267957),(1277,3394597262067853819933),(1278,3099395317538511511562),(1279,62481017786297585044886326282075963464),(1281,1085494518957547718),(1283,1085473625686147217),(1284,132506990485703),(1286,1085495067505336465),(1287,76171477315286115515269330),(1288,1094504467595583690),(1289,869298093920878737),(1290,1504262754923028550),(1291,123624987976077015267860498),(1292,103375628107532056193040454),(1295,132506923581645),(1296,100957481284364422888390726),(1299,224851335962630),(1300,134702188298408),(1301,1058466872805515403),(1302,14564253839),(1303,1094498968359354514),(1308,38689020788899753345892374),(1309,1139543212648243401),(1310,101716906573991),(1318,9335137998015349522633),(1321,139100906021032),(1323,14832697501),(1325,136904768422005),(1326,826977195613761515915609440326),(1328,1139544862318362829),(1329,136901614207129),(1331,213858971246598),(1332,133055068405939),(1335,132505379938449),(1336,183625354706958),(1337,127558852821209),(1338,136903761952921),(1339,1139544862049657005),(1340,1121502421899804825),(1341,9298280542513911234761),(1343,1121523865061171353),(1345,11806479192865622065184),(1346,1139539913106481325),(1347,1139544860908806325),(1348,1139547609687875765),(1350,9335137998013805895825),(1351,576525628858744857),(1353,103375480520064270594605132),(1354,1139544860908757149),(1358,1139539913106366621),(1361,132506721845329),(1363,1094498966815457414),(1364,1139547611231781064),(1365,35666558620874594459000846),(1366,9298244509318174679241),(1369,1121529911972421813),(1370,1139539910891790493),(1375,15090724715874849366030),(1376,134702725243034),(1378,1139547061341741273),(1380,16644776141),(1381,1085481872359006368),(1386,1139540460714811570),(1388,134702590951592),(1389,1121523315305160857),(1391,98967926202513),(1395,1139547609419415733),(1396,1139547609687883957),(1399,8892375600151817486536),(1402,76473745654662473696542925),(1405,1121502422705283232),(1406,106115557187752),(1409,134155586912370),(1411,1917039),(1412,134154512908402),(1413,4612082370932885553181),(1416,1058448728716075162),(1417,1121528813870317752),(1418,134702188167317),(1419,1094503917571096746),(1421,1139547609755230361),(1422,132503030849552),(1424,224854087524358),(1425,96718677800160054565314592),(1429,102816485294234),(1430,1179729),(1432,1085463728604979342),(1433,106114214731921),(1434,1094478076094660755),(1436,1927607718643613761),(1437,1121530463808970936),(1439,111225787599531549741875280),(1440,1121529913046163637),(1441,1040428282691272873),(1442,103366643761299),(1443,1121523315976298665),(1444,16107307089),(1445,8929070911222122234002),(1446,9187573052624927580329),(1448,1982583),(1450,114912589840528),(1451,9298023808193931870364),(1453,1135039063399309484),(1454,1040450824424702118),(1455,130873304099502753820639264),(1456,132502963167313),(1457,127008760782983),(1458,129207784546474),(1459,1425471),(1461,623997044324487282614945054891),(1462,846779546095444138),(1463,846779546095444141),(1464,1572927),(1465,9335169527061300076717),(1466,9335169527061367193780),(1468,1121529912375124149),(1469,9298276039463032791218),(1470,102816283992218),(1471,1116998273120755879),(1473,1094503917571063974),(1474,126456722677824),(1475,1094503917638443174),(1476,102816753819818),(1477,101716571013289),(1480,1139539913509036205),(1481,842269349196808334),(1483,1040455770549117063),(1485,1139547611231781052),(1486,1884231),(1487,9335151511563211866284),(1488,626471413208682846405227020459),(1489,792729753027223687),(1490,788210208870621318),(1491,96217066512527),(1493,124258908258418),(1494,1058470170803527855),(1496,1058448729185837225),(1498,1121502421899878560),(1499,102816350888050),(1501,130304208887976),(1502,132503232192687),(1503,224306613780509),(1506,1085496717980590253),(1508,130303873360038),(1509,193521630543904),(1511,1053944579802652841),(1513,1139516821147680944),(1515,1121528814205984944),(1517,9335174003719671251113),(1518,138548935098401),(1520,20771682470137715919815539130504773664),(1522,129206240559238),(1523,1099011914909302964),(1524,1139547611231772903),(1527,16644243545),(1534,842274846687944858),(1538,9187582063122851659957),(1539,1062978720179241074),(1541,1058473471284658290),(1543,977396031527518352),(1544,14564303000),(1545,1310783),(1548,1049437680969285774),(1549,9150454358653925695640),(1551,516155),(1553,138548129792081),(1554,85771571306524),(1557,1139543212648169648),(1560,9298240006267967209642),(1561,995384038738034832),(1563,139104597115068),(1564,1094503917570801798),(1565,129206173704365)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2082665 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d0a191c1750645 0x1121b5c8fb037e 0x7a1b8c151176a 0x1c03c438d83ae) (w 0x25544cd448f800a 0x5943dd45858836 0x106c108899a82cb 0x1e2403386548b33)) (q (w 0x241442545ff829e 0x1eca333c1850946 0xc0e46187790606 0x10e2334c59b1529) (w 0xeec1ae466b86da 0x2eec282467d8132 0x5f41e044fd89fa 0xd24115867a8783))) (q (q (w 0x5bc4a286ef0d6e 0x24e422986fd0666 0x1a9c0fd88ab054e 0x11c422e86190c1a) (w 0x62a0b7c4db06be 0xd8432983f50336 0x29d453f419b89b6 0x10843ee8aee8693)) (q (w 0x12341e183bc87eb 0xfd42e78a570b2a 0xedc0c543bd88ba 0x11742ca859706ca) (w 0xede1de84dd012e 0x61c32b8be909c5 0xf0e4c78838877b 0xcb21fac66b0f35)))) (q (q (q (w 0xa0c0c582bf090e 0x176c3b542838c02 0x12b4358448d8eea 0x185430b849b0942) (w 0x30ec00f44e3812e 0xb0c15d818b03ae 0x2e6a282c0970016 0xf0a300c51f11a6)) (q (w 0x1a462c9888d128e 0x7c413589fb0f01 0x28c5c587890f32 0x1c5cd806509ee) (w 0xa0c294837102fa 0xa9c1e182bf1066 0x1f7453a8391026a 0x128430086910882))) (q (q (w 0x164c34f879708e2 0x5bc2308483090e 0x117422f883910e6 0x29d406c833280cb) (w 0xf9c08388ab1472 0x128c3e4870109aa 0x21cc0b78065023e 0x164c34f84870906)) (q (w 0x117423886190c1a 0x1f52032c7970bc2 0xa4461183e70336 0x123409a8457151e) (w 0x1e5c2ed86150c1a 0x25c14483310b06 0x1084032845d08be 0x2f7417b86a08147))))) (q (q (q (q (w 0x29d42e884850982 0x183422080a30a0a 0x176c23886170c32 0x1a7c24d84610f2e) (w 0x25c22e82890d62 0x1a82051c06508be 0x123404082f702be 0x174c2e785050982)) (q (w 0xa2424d86b10146 0x185c30c860d0d3e 0x1e5c2ed845d08e2 0x194230845f012e) (w 0x295c26a87ea8147 0x10f43c383670662 0x1b8c40786d700fa 0x3640af84950dde))) (q (q (w 0x1854306848d0102 0x176c04b845d08e2 0x13f2040c0650f2e 0xeda08fc4a1131a) (w 0x5be051806509b6 0x288424889910d8d 0x1be410e86e30d9e 0xf9c24d84e305ee)) (q (w 0x13040b7809d13ba 0x1ac419885050baa 0x185c30c860d023e 0x1e5c04b85e108e2) (w 0x28c2cb806508c2 0x28e20b7c08108ba 0x1ac408383e7015a 0x264c3c38bdd013a)))) (q (q (q (w 0x11042e48485076e 0x2040b78a7508a6 0x176c03280970146 0x186430684710f2e) (w 0x154a032c45d0ada 0x1464295408184aa 0x28e2cb80e6813b 0x29720b7c15f026d)) (q (w 0xef20bec3d5074e 0x195c01a838f0a2e 0x106c4cd859f07f2 0x2fe05f846e8337) (w 0x107427a883904fa 0xe3c2e684570256 0x251c4cd851d14ea 0x1942cc819b0316))) (q (q (w 0x7c622e80e90b26 0x13d441c80bf1065 0x7c4353899b132e 0x2fe22e80e900ca) (w 0x256421d8b5f0db9 0xafc05f83ff008a 0x29d40f886a7054e 0x185430c860d0a3a)) (q (w 0x110420d82eb1336 0x16640cd818b128e 0x1174074859300ca 0x18344c4406585aa) (w 0x21dc33540bf8c2e 0x784137419b8ab2 0x12641f2892083e3 0x142459f421d892a)))))) (q (q (q (q (q (w 0x9be529837684d7 0x17fa13ec593128d 0x17e43cc428385b6 0x1cc17442f7916e) (w 0x197c2b542e980ce 0x1e2426988fb04aa 0x6140c38545072a 0x206443d840e8663)) (q (w 0xdc622586828667 0x191a1c8c1950971 0xcc4202426584ca 0xede14e85908663) (w 0x186c21e83cd0fe5 0x1f7c371866d0db2 0x15a42b184fe877b 0x15b453d43c38ace))) (q (q (w 0x1bdc13b803487ab 0x2f5c1df895c84ef 0x223413e89f2877f 0x111c402427d8836) (w 0x108600f800a881f 0xfa4035833b0cdd 0x1b3c1ee433b8a9e 0x112e4158b1087bb)) (q (w 0x9f222ec80b0d01 0xc3425a427d8b32 0x62c2948bda8907 0x71401b448d8906) (w 0x62c5d1882a806f 0x9ec01a86f704ee 0x4a0e2c8c911fa 0xd2a009c23500d2)))) (q (q (q (w 0x111c4df4069846e 0xd2e36b8438846b 0x12465888b5706ed 0xfbe5b1819707dd) (w 0x129225ac57f1861 0x964442834d0906 0x62a271c1df11fa 0x12d2282cafd0cfe)) (q (w 0x2bec34244b583be 0x8bc15685f88a53 0xdb4223843c8a57 0x158e11583388aa7) (w 0x160e011801d0e15 0x17421bec2bb06f9 0x16460ef8b8912ca 0x17260c281b906dd))) (q (q (w 0x1a022e6c1d50dbd 0x4322edca17142a 0x146c1e1410d807a 0x100c269810e8bc3) (w 0x133c25b410f870a 0x95408744038082 0x17fe2678b6a821f 0xe0a300c42b0ae9)) (q (w 0x6cc25e460d82ea 0x65c12341b3837e 0x91e2d9840e837f 0x1e8437b85af0cf1) (w 0x16be2e4856a881f 0x17262508a1f07ad 0x1e8232fcb830f41 0xc1c5cf4691932e))))) (q (q (q (q (w 0x1a4e08b817a860f 0xb240e1856b011e 0x275c1aa862f053a 0x2db416f83510cb6) (w 0x8143d1469d8626 0x52433687e70e96 0x19c1aa8151054e 0x1a745cf85870202)) (q (w 0xd4432d89d70a16 0x5263b489590626 0x1e7c2c383eb0485 0x5441a882a7173e) (w 0x2aaa102c31306aa 0x81402588b3173a 0x20945f787a30eaa 0xd540a8876913ae))) (q (q (w 0x2e8c010831306a2 0x52444884f31056 0x2db40ee850b00ce 0x18ba0a4c3130cb6) (w 0x6d416f818b0b36 0x52411341dd97fa 0xd4432d8b6d03ba 0x1ac3b141498626)) (q (w 0x119c2bd891c83bb 0x196c4328148840b 0x2e820a4c31306a2 0x92c0c584830b36) (w 0xc4c0a4825904a2 0xfae3fa87548293 0x24745cf846306ed 0xaca233c2590626)))) (q (q (q (w 0x6c411f87f503fe 0x1e8c3aa84170732 0xd0419981770462 0x5440bd80e110ea) (w 0x5245a88471025e 0xfac0bb41ff8202 0x273428388750666 0x2d445a4874b03fe)) (q (w 0xa0412b822b0292 0x16842c3888102a2 0xa5c1718101006a 0x216c12c84050626) (w 0x5de128818b08ce 0x7fe4788463076d 0x5ec24781171695 0x6d42b58227011e))) (q (q (w 0xc1c0ff818b0386 0x15342de886503be 0xc4c0bb835106aa 0x23e0a485cd0292) (w 0x1b8c03d88a30a91 0x5260f284930c62 0x5240e386310c91 0x1aa409281e48293)) (q (w 0x21cc24383890292 0x2d9c3c484710f22 0x1bdc2538b51011e 0x1a140a881db0272) (w 0x81c5ba82c1139a 0x2d2c00281990312 0xc4c36f820106a2 0x2b520a4c185011e))))))) (q (q (q (q (q (q (w 0x52416f8313040e 0x164c60d41498dbe 0x5de18988350402 0xd4c1aa862911e9) (w 0x306a0ccc1890626 0xc4c4e6841b0322 0x23c0054191830a 0x97461981908387)) (q (w 0x6640478bd30036 0x5240e18177126e 0x1bbc407894e8037 0x173c22084950ed2) (w 0x2d9c238847f065e 0x5fc2518125011e 0x106c10283110b26 0x6140c482c903f6))) (q (q (w 0x54400d89370202 0x70c0bb82e10332 0x123200dc3130292 0x2e7c5f4899709ee) (w 0x6c18985931736 0x121c0bd414983f6 0x6c0c58bdb04c6 0xc4c0a488e10d0a)) (q (w 0x4d20bfc5a102ef 0x5de0bf81770522 0x33e21480b3019d 0x5ea0c8c2b90549) (w 0x6440c58bdb04c6 0xb84294812f019e 0xc4c0bf817705c6 0x1a4c17140cf8036)))) (q (q (q (w 0xc4c0a488e10d0a 0x2a240c58bdb04c6 0x11ba097c01b019e 0xb7c00381e909f2) (w 0x2384097890f14d2 0x33c48e89cd1512 0x6c04783130292 0x23c4231891c819f)) (q (w 0xc4c1a988f5053a 0xcfc3cf412f819e 0x2564097815117de 0x5de067808f0f12) (w 0x12c3c4816f0b11 0x25640478bef02ee 0x1e6c3b480cf116a 0xdb41f4895e82df))) (q (q (w 0x23d425d802482ef 0x18b424c402586a6 0x1b8c17e83cb02f7 0x2aac33787df0d9a) (w 0x5445b389590a9e 0x33c3d18bef104a 0x1e2403685450ed2 0xc4c3aa8025011e)) (q (w 0x62a012c0cf011e 0xd441ef84bb04ca 0x1e7c37182690932 0x25641a1833f0fbe) (w 0x940978151116a 0x23c1898bef0f12 0x2c0b780cf0036 0x189c344401b811e))))) (q (q (q (q (w 0x9645a88b7024a 0x62a036c299058d 0x2cac32a808f9726 0x151433840cf83be) (w 0x135c5394125804a 0x164c34f827d0b0a 0x4be032827703ee 0x10f461b89d50db9)) (q (w 0x1e6425e8367070e 0x25641628045036a 0x174415384410016 0x28b404f416f804a) (w 0x181204fc1950a1a 0x27c0c58a5314ee 0x17440fb814902de 0x19413b86150c32))) (q (q (w 0x27e01a812f0af2 0x13540fb887309b1 0x19404f84d702df 0x27e01a812f0af2) (w 0x27c2e7894702dd 0xd4097857900ca 0x4ac0dc84ea813f 0xd1c153822b0d4e)) (q (w 0xfd436e86b7068a 0xb64220879903f2 0x9f42c289db05d6 0xc4434f83ff0c0e) (w 0x7dc01281490b26 0x128c30c861504ee 0x27e01a8065013e 0x54402380910131)))) (q (q (q (w 0x2c022800b008f 0x11602380448123 0xe0c1258257031d 0x1144b9815114f2) (w 0x95c53c40458122 0x2f5c28d84a6808f 0x824068409193ea 0x167414440998416)) (q (w 0xf444af40d1941e 0x11241de814f07a6 0x9430d861f01b2 0x5260ac81d8825f) (w 0x1e82051c4a10145 0x166c3d0416f8b2e 0x63e2c087a082ff 0x129a0c8c4a10f41))) (q (q (w 0x15f43d041998ada 0x7662bb87a08387 0x12520f2c0250931 0x164c3d041e9804a) (w 0x81601285c483ff 0x1702105c0250b8d 0x10243d04231804a 0x98e20687a084bb)) (q (w 0x17c214bc0250ab5 0x942f942a5804a 0xb1e01284968567 0x1e82164c0250be9) (w 0x941a242d98b2a 0xbf6012855c85bf 0x1e82183c025109d 0x94339434190fa)))))) (q (q (q (q (q (w 0xd1e2b684a4868b 0x24a21a9c02512bd 0x9440143898ada 0xfae4d187a08797) (w 0x1b02204c02512e9 0x944bb440d804a 0x10a601287fa8837 0x27fa233c0251001)) (q (w 0x9433c447f804a 0x123601287468907 0x1882249c0251031 0x1d243d04495804a) (w 0x12664d887a0892f 0x1e82250c02513a1 0x1a2c3d044a59422 0xb5e2b682d6894f))) (q (q (w 0x242225dc025151d 0x9417644d98ada 0x39e07387a085db 0x1e82275c0251009) (w 0x2d043d044f993be 0x146e55387a08a1b 0x2dca294cb350f41 0x2dec3d045498ada)) (q (w 0x156e01286868a9b 0x19222aec9930f41 0x15b41074577804a 0x15e635387a0841f) (w 0x1e822bdcab30f41 0x2aa43d0457d945e 0x16164b887a08b03 0x1e822c9c0250fc5)))) (q (q (q (w 0x2fa43d04595911a 0x166e58b87a08b2f 0xbd22cecb4d0f41 0x9413a42f5804a) (w 0x170601285f684eb 0x23822e2c025117d 0x30c3d045c78ada 0x17365f387a08187)) (q (w 0x1e82007c00f0f41 0x15b408242898512 0x4e62b68138820b 0x85a095c12b0f41) (w 0x15b42264217804a 0x30606087a0889b 0x14420b1c02502c5 0x13cc3d04511804a))) (q (q (w 0x120624087a089e7 0x16f22a1c56d0a85 0x942fc45bd8ada 0xc4618887a08be3) (w 0x1e822f9c8ab0f41 0x940ab45f596f2 0x3be07787a082af 0x1e820fac02503e9)) (q (w 0x9411d45f7970e 0x162601285888477 0x1e8211fc025047d 0x18943d041cb8396) (w 0x1816012861c8bf3 0x2b230cc0250d29 0x9437640ad804a 0x15b4012854a8c3b))))) (q (q (q (q (w 0x16362c687a08a97 0x1e8230fc69f0f41 0x15b43fe432f865e 0x39607287a08c43) (w 0x1e82312c56d0dbd 0x944b446279352 0x16662cc87a08c53 0x1e82199c0250665)) (q (w 0x47c3d0462d9086 0x18be33487a0823f 0x872318c02513b1 0x94295421d804a) (w 0xf5e1eb87a08a57 0x1e8213ec27d0f41 0x94009444b8896 0x192601287128027))) (q (q (w 0x1e82123c025048d 0x9420746559872 0x17243d0440f8ada 0x9601281768b93) (w 0x1e82079c0f30f41 0x15b4048409f813e 0x34606887a08123 0x1eb2051c0a30f41)) (q (w 0x5cc463417789da 0x964173889c89db 0x61447442e783f6 0x77c310844a8adb) (w 0x101426783948897 0x19c6115844e8cd3 0x182430385230b49 0x16963ff89a08a47)))) (q (q (q (w 0x307c3cb801b16e1 0x2eec2e3467382da 0xc4c4e68a890b16 0x59e1af81668627) (w 0x3f22c5c0fd0f3d 0xad437846798ce6 0x1b6c0f284790b6e 0x17742078493101e)) (q (w 0x19cc01387a3158a 0x103e22087770b6e 0x1622342caf51271 0x29d4343c79b12b2) (w 0x17740cc8af50b52 0x19cc3cf840f0d0a 0x11040f283df08e2 0xec2207c4410ab2))) (q (q (w 0xbf414b82ff098a 0xda45df42ff889e 0xaac0338645051e 0x1e2430281df044a) (w 0x8ac11b8241047a 0x2b143cf83e705fe 0x178c01384410f46 0x8f600d879908ea)) (q (w 0x2d0c0338a710f35 0x8dc3c481df044a 0x244414b42378456 0x9061f38237089e) (w 0x27428c836307d9 0x62c120879f1272 0x1e6411e8a89150a 0x23443cb85dd0036)))))))) (q (q (q (q (q (q (q (w 0x228c30c84290ab6 0x1bbc37186e90d6e 0x16dc3398027081e 0x1ddc0ac877708e2) (w 0xb440ac83ca813b 0x1ddc01384410036 0x8f604e85b70ce6 0x58c44b8121047d)) (q (w 0x1e7c5a48417048a 0x4c3c486751272 0x7a437780270eaa 0x22009c44102d6) (w 0x2d143cd811b037e 0xbf417584c306ee 0x1ba44688027112e 0x4860ef844103d2))) (q (q (w 0x8ac11b81470a15 0x1e240ef86250242 0x1e7c3d183e709ce 0x1b8c451893914ea) (w 0x1774168801303d2 0x9c2db816b0796 0x27411e87990882 0x9ba009c7770ce6)) (q (w 0x25644a782830202 0x177433a80130ed2 0x16dc33983cb05a2 0x7a4377880f004e) (w 0x1ddc11e879902d6 0x1da2009c09d0882 0x4c3c4800b05b6 0x5ac0f486ef101e)))) (q (q (q (w 0x1ddc220823d0f32 0x5643194013813a 0x1e942eb87770882 0x9c33985b70026) (w 0x27600d87a48027 0x1f7c090c6e303c9 0x56616d81478892 0x127a0b1c15f0ed1)) (q (w 0x25cc0b5c96102a2 0x64430f41bf8016 0x58e0df8162846f 0x1e9407482f30c61) (w 0xaca0dfc79702c6 0x2a0c17986af10f2 0x161c0ff87a50a12 0x64425a423d82c6))) (q (q (w 0x90608081d2847f 0x3ea122ca091405 0x75400f4037806e 0x19f44b94297830a) (w 0xbf626a85f28557 0x2eaa17fc38716b9 0xa8c58a80d3016e 0xcfc3c440b78856)) (q (w 0xda6032849481a7 0x124c2bb86cf02f9 0x21d4221844500ca 0x307c0b185b9015a) (w 0xe1e1f385370f2e 0x1b8c41288750695 0x13e42038bcb0d22 0xe741d2835b074e))))) (q (q (q (q (w 0xe5c01f86c90daa 0x58c3ed83db142e 0xf9c29b854709d2 0x10cc1b4403f8322) (w 0x1b34371855910ea 0xe1c3cd803f1146 0x307c27481630a6e 0x28f4589403f8f2e)) (q (w 0x73624081cd0806 0x1bc50c886b0299 0x222c59086430da6 0x36c06e8c1f0d86) (w 0xd9452687a48697 0xf7c1a5841108e6 0x187415a81e50756 0xd6e0c88a1f02c6))) (q (q (w 0x145c24c824506c9 0x1572122c191143e 0x8c41f584c106c2 0xffc1448587048a) (w 0x1b9c36b87e70872 0x209443a835b0dc6 0x6442e481cd0f46 0xad41f0834a839b)) (q (w 0x58c3d18875048e 0xd2e60f849310a2 0x189c16c849b135d 0x104412e834b08a2) (w 0x307c24686f512b2 0x105c1ed435b8a82 0x15941b4c3df07e6 0x146424d84ad0982)))) (q (q (q (w 0x19aa1c3c541143e 0x21d41a5861d082a 0x214436d81630f46 0xd2e60f85410926) (w 0x17543cc82a708b5 0x136c53a81630692 0xd6c1c383650696 0x123436786b70dea)) (q (w 0x1e9407484930906 0x15040758959183e 0xfc3cf81cd0f36 0x211a1a4c79701b6) (w 0x145c2c081ff1476 0x1e640d3878886b7 0x1d54115826904b6 0x2b41ef83e91856))) (q (q (w 0xd241ad88750696 0x1e7c0e6879b01d6 0x36c3cb8163007e 0x58c07480fc807f) (w 0x182a0d3c797183e 0x63c23282631216 0x141c2c384a50512 0x1e8c1f387ff0962)) (q (w 0x58c3cf81a70b2e 0x13040c88431086e 0xd9c1b6879b1816 0x2f144a0418f807e) (w 0xa242be8a29000a 0x13441b2825d092e 0x302c0dc818f143e 0xdb43cd81910cbe)))))) (q (q (q (q (q (w 0x11fa01fc03f06ce 0xdfc35e818f8dfe 0xeac23987e70462 0xa341e5848d09d6) (w 0x12a41fd87a30a66 0x178c013844102c6 0x69e0cc879f0bae 0x58c1ef85b709d5)) (q (w 0x1a1a0dcc0270882 0xa9c17b41cd8882 0x257459d822b04d2 0x6e41b28423039a) (w 0x1d541f3879f14ea 0x16dc0b184eb07d2 0x44a0e6c0270882 0x1e243cc844f0a56))) (q (q (w 0x257426f8a0d0456 0x1a1c21486ad02c6 0x1e7c3aa81cd071e 0x6e41f383e907ca) (w 0x11040b184eb0796 0x29d43b485b7004e 0xfd4200847c8227 0x1e7c49c81990b52)) (q (w 0x47422083e707ca 0x1e941d585b70026 0x13ac24686d90226 0x9c0b184410796) (w 0x283417b41138b6e 0x13243aa81ad0362 0x58c1f383e90f3e 0x6b626083df0952)))) (q (q (q (w 0x8c20e6caf50899 0x6b41df87a3051a 0x25ec0d386ff04b6 0xf2c23881cd0f4a) (w 0x1d541ef848d0fce 0x1e7c01384eb07d2 0x69e220816301fa 0x1e8c4bd828d031d)) (q (w 0x137c0058458831f 0x63c23e841106ca 0x47425481a70226 0xeac24687e70026) (w 0x1d5407e879f0796 0x11040b184eb07d2 0xf9427541a7804e 0x9c0b18441034e))) (q (q (w 0x63c3d241a78b6e 0x69c3f383e51272 0xf2c24684eb0226 0x58c25484410096) (w 0x12e2a385b7004e 0x139400480d501ed 0x233c2b5802d0b12 0x12c019825b0f36)) (q (w 0x3f41f4879f0eaa 0x58c27580130016 0x6e401384410b6e 0x2cb2016c11308b2) (w 0x4c22c802d02e6 0x11042db816309d6 0xb63398113004e 0x7f40d882870615))))) (q (q (q (q (w 0x8e410a84ef00d2 0x234437786b707ce 0x1e62025c5590dd2 0x1e7c3c4804b0036) (w 0x175c3d28939156a 0xb416885df0bba 0x4c08e81630882 0x1e9455a8662805b)) (q (w 0x4c16885dd0bae 0x12e016836306be 0xb41b1835f0cc5 0x3de564802c80d3) (w 0x122c189817502cd 0x304c3cb816d16e2 0x1a40168013183e 0x476260826a8227))) (q (q (w 0x1d540b3c25b077d 0x13ac1f383e90f3e 0x9c0b184410b6e 0x44c034804b005a) (w 0x1d5412d8568834f 0x3f41f483b90f3e 0xfd408b83ff08de 0x13ac23886d907be)) (q (w 0x69c11983cb091a 0x9c0b1844101ee 0x1a4025802d0026 0x7ac00f41a78226) (w 0x194c04081670206 0x1e7c3aa803304b6 0xd8c0b180fd07d2 0x69c034801307be)))) (q (q (q (w 0xb41b1835f08ae 0x44c0b185b709d6 0x4e013804b0882 0x14242608a5b0565) (w 0x21e437488d113e2 0x4c07b402d8dca 0x1a612d895c8097 0x4d42e886391395)) (q (w 0x3de1b9818a8103 0x1d946118169058d 0x44e0b1858a81fb 0x12da0b4c3230315) (w 0x133c046895d0332 0x16440cc40f781ee 0x43c0cc8384834f 0x6c62238538835b))) (q (q (w 0x6e622a83bf06c9 0x7361ef895d1691 0x233c4ae83150371 0x2c4c56c89988373) (w 0x15420fec255049e 0x98435d42158096 0x27d42d483d48463 0xd8426a83888473)) (q (w 0xa1e1f481e484d7 0xace18189270f79 0x1eea17bc43f0925 0xc0c3d3430b848e) (w 0x24b421d42b38566 0xd42e180968607 0x183443281a08627 0x5d60ba81e704b2))))))) (q (q (q (q (q (q (w 0x1f9c29c81b10415 0x68637186e70852 0x104c05889c7080d 0x1c41b6858905ee) (w 0xf61a284a1007a 0x4fa058c32f0945 0x6c608882630bf2 0x96417381a313ad)) (q (w 0x82e57e850a83cf 0x16144e1836b0315 0xbde0c8823f03be 0x18540cd856f0961) (w 0x9ca0cdc3e70986 0x23b44b680ab0886 0x1ddc008833508f6 0x21440b687a50f2e))) (q (q (w 0xb7c35686b50fbe 0x5b4159879903f2 0xf9c020879e8157 0x1da4224841b07be) (w 0xb04083818b12b2 0x1e5c3bb82b9057e 0x5b6339882501d6 0x2f142a68a290185)) (q (w 0x9140f3810f0322 0x14f43cf879b0f3a 0x552139c5370a82 0x4c4432817900ce) (w 0x1284199880f12b2 0x4943c482730906 0x19cc3cb8777020e 0x5e403c412582da)))) (q (q (q (w 0x8441d0819706aa 0x301c2cd8223044a 0x2c12581d7003e 0x2b7a0aac18511b6) (w 0x15a20b6c2e91656 0x228c090424b94de 0x65c1a3432387b2 0xcbe3858009175a)) (q (w 0x17da199c1850719 0x29cc4c6434989ae 0xd5626e834b8322 0x56c5a4806509d5) (w 0x8f611e879e86c3 0x4ae09585fb0af1 0xa921b1c4490ed1 0x143c2ea42a5908a))) (q (q (w 0x6145d881df0682 0x3440bf82888683 0x175426081f281a3 0x125446885f1054e) (w 0x2e141c941f38ce6 0x19424a86cd03e6 0x25cc1cb846d06ee 0x93461d824f0412)) (q (w 0x19cc07583330456 0x6fc0ea851086d7 0xda435243738ce6 0x93c32985271792) (w 0x27c4257879f031a 0x174c2ea82d90982 0x1e941b68373054e 0x2c220879b0f3a))))) (q (q (q (q (w 0x1b34468848d0dea 0x27c24186b7092a 0x1e64339804501d6 0xda6220800b06d6) (w 0xda413e845f0621 0x1104005836b0946 0x17541f3811c86d3 0x62c07882c30f3e)) (q (w 0x1254468879d0f4a 0x3cc31680eb013e 0xfc01e411d8ce6 0x1e6c0c5834100ca) (w 0x47433980eb02c6 0x110400580f306d2 0x13fc2ba80aa823b 0x67c1538065016a))) (q (q (w 0x17541f8800903ae 0x2eac26a86eb1452 0x11a423682d906ca 0x39c1d1839f08c2) (w 0x2ae2cb8191023e 0x28a40eb8b910699 0x241318b031756 0x6441f783a300f2)) (q (w 0x47e223817a81cf 0x1ddc1a0c1310f2d 0x1bbc407875500d6 0x1e8c223835d03ca) (w 0x123c004434d965a 0x26d41118225032e 0x62c0eb851f03c6 0x120c0ad840515b6)))) (q (q (q (w 0x2c330827d0b6e 0x11ec20f43698ce6 0x10bc1ed836b884a 0xda403f85370906) (w 0x794163844108e2 0x19cc368835d1692 0x120c35181e480ff 0x62a1b4c6730da2)) (q (w 0x2c4c0fe82bb0346 0x3c429d83590347 0x1df40d1877e86b3 0x1104078835908f6) (w 0x29c40f283690a7a 0xd66368836b037a 0x1efa07bc1fd01ed 0x3dc0c58347178a))) (q (q (w 0x2c078866104fa 0x110459681e481ef 0xd7429e854101ee 0x298453a40f7869a) (w 0x120c2db81ff04fa 0xd74238835901ee 0xd34032807f0016 0x93c4a440f78ce6)) (q (w 0xd6607886610316 0x16dc2b8854113ed 0x15942c7875b0982 0x141c16482851376) (w 0x3f410b82f90022 0x1d5c35e872106b2 0xf7c61283e907c2 0xb1c22084450886)))))) (q (q (q (q (q (w 0x1cfc03f80f703d2 0x16ec005835d0df6 0x4c2008c34d00ca 0xfa43ab807f882e) (w 0x11740f240f7984a 0x11dc3bc814d0216 0xb1c1b586ab08f6 0x44407835d01ee)) (q (w 0x193c01540f78ce6 0x214041863b0356 0xecc054810b01ba 0x11f403589c10a9e) (w 0x203c07087790ea2 0x3dc2f180110cb2 0x7942218445058e 0x1a6a015c67306ba))) (q (q (w 0x4c406e80db00de 0x1ac55f407d80fa 0x19cc03e87570d02 0x794163802b08f2) (w 0x46008880f06ba 0x114c53a887315e9 0x441ef8b4906b2 0x461a6800b01ee)) (q (w 0xae3ab807f0ea1 0x203c015806b0681 0x1ddc1ae80110dde 0xae339863c8023) (w 0x1ac2a7813112a5 0xd74015c02b0ce6 0x11240f2407d8022 0x1f7c37183e900ff)))) (q (q (q (w 0x43c2d082c48107 0x2664589877503ce 0x11ec3c48771038e 0x14f429b84410196) (w 0x7941638a710a8a 0x1ac04183e906d2 0x19bc366880f00ca 0x4403e87df0dc6)) (q (w 0x1fc3b3408386ba 0x1f7c3718083184a 0x1f6008835d00fa 0x20e23d82f907c5) (w 0xd74377880f0055 0x1f45f782870022 0x572015c01106ba 0x11fc241858711fe))) (q (q (w 0x1d8c4368553079a 0x106c1f283e70642 0x19c40e6407d8ce6 0x16243ac875b05e2) (w 0x1bfc03e806503f6 0x11c40de84750d7a 0x1b6435686e303d2 0x2d241f283e10fce)) (q (w 0x106c33687df101e 0x1d4408380d902a6 0xac34b874f0eae 0xae339835d0022) (w 0x99c0c5865715d1 0x1f6020895d099e 0x1afc22782ad03dd 0x2efc178815705da))))) (q (q (q (q (w 0x11c40fd807d0f6a 0xc1c3de40858ce6 0x2574506822b0566 0x19404287c71152) (w 0xac06c85890f3e 0x1ab41f283e707be 0x1f7c371833503d2 0x1eca042c67300ca)) (q (w 0x16243d487ad00fa 0xcd423880d9010a 0xac3ef86e303d2 0x19cc1f383df00ca) (w 0x2334034878880fb 0x254c4a782db0b12 0x3b40a9867300ca 0xf9c1ef802b00fa))) (q (q (w 0x1dfc1ad82b280d3 0x144c0e783390b6e 0x1e24097807305ea 0x8ac134825b0ef6) (w 0x3642c4877d12ba 0xac03487790f02 0x19cc1f383df00ca 0x11c44fc877080d3)) (q (w 0x27ec32481cf0eea 0x1e240c582f11616 0x96c13382610eda 0x1f6339822b04d2) (w 0x203c5df8a270261 0x120c1e580dd01b6 0x1dbc2dc85410b12 0x1dcc083807d12ba)))) (q (q (q (w 0xf94034876b0ece 0x19401583df07ce 0x54c3cb40698ce6 0x794377880f0eee) (w 0x11a034c0690ed2 0xba4098404782f2 0x9d443d822b0392 0xbc408384930b26)) (q (w 0x95c3dc407d8ce6 0x19cc03d86e0810b 0xb7c0d480ae8153 0x19cc35b864b060e) (w 0x152c1e784ea815f 0x19cc22740cb8ce6 0x3b6339814a81c3 0x53207bc673029d))) (q (q (w 0x19cc1a240fd8ce6 0x52e339894e8263 0x225a0a6c6730795 0x19cc206414f8ce6) (w 0x55e33986e082a7 0x10a20aec6730835 0x19cc23341a98ce6 0x6f633984828357)) (q (w 0x124a0e3c6730919 0x19cc24a41cd8ce6 0x79e3398814839f 0x26920f7c6730941) (w 0x19cc38642178ce6 0x99e33989ea84c3 0x13aa134c6731645 0x19cc55542758ce6))))))))) (q (q (q (q (q (q (q (q (w 0xa1e3398b0a850b 0xb72159c6730aed 0x19cc13642c98ce6 0xb7633983a884db) (w 0x153a16fc673078d 0x19cc05342f18ce6 0x7d633981f4814f 0xaba17cc6730d05)) (q (w 0x19cc11d42af8ce6 0xc1e33985888477 0x1a32190c6730aa9 0x19cc2b043418ce6) (w 0xd363398622868b 0x18c21acc6730c51 0x19cc141435b8ce6 0x8d633982348507))) (q (q (w 0xcea1b5c67317c1 0x19cc123433b8ce6 0xdc63398370848f 0x44a185c6730615) (w 0x19cc0df41138ce6 0x68633981a0837f 0xd8201ec6730079 0xbdc20243618ce6)) (q (w 0x16e4335437382b6 0xe1e2d9863486ff 0x154a1c6c1870ccd 0x62404c438f8b62) (w 0x4be0af812e8133 0xdba0acc15f02b1 0x3ac1fa415f90c2 0x962dc80248727)))) (q (q (q (w 0xdc2141c0d90505 0x16dc06543718b66 0x1e941fe879e8197 0x1e921cec7990f3a) (w 0x1e743cb87770292 0xf3c21e41498f3e 0xe962ee809e8743 0xea60808067019d)) (q (w 0x2121d8c3df0811 0xcac0a2408584b6 0x112414243b380ba 0x1b8c0bd43b986da) (w 0x7321dfc4470fbe 0x15042dc836d07ba 0x7860f089b4878f 0x806100820905c9))) (q (q (w 0xb7a130c3df04c1 0xe9c15942df88e2 0x73436783e107b2 0x5c4323818a8567) (w 0x5ae0b5800a82e3 0xf2e14e82911611 0xece06383b30315 0x1a0421e837903c9)) (q (w 0x2c821bcc4771242 0x1b8c19a43d580e2 0x173c2d1838887b3 0xe9454280648713) (w 0x36c2188a1687b7 0x19d45d8830487bb 0x11ac47885d2860b 0xbd21f1c57b02de))))) (q (q (q (q (w 0xb943c481db074a 0x45e08b831909e6 0x23c20edc3df0441 0x8862cf8ae708c6) (w 0x38e13e80e30be5 0xbd408080670a41 0x174a13ec1ef0262 0x1842172c8f11582)) (q (w 0x5c17ac1df10b6 0x53218cc3890cd2 0xd0c3c442df85be 0xbac3778377101e) (w 0x11c4231826703d2 0x32e06581308687 0x1bbc3c4880f05b5 0x15bc1e7824287d7))) (q (q (w 0x85c1a680f7087a 0x1e942ee834301ae 0x1e641b182b10bae 0x1e943d182d10036) (w 0xd8c4ac80cb0bae 0x7d21a6c1630a66 0x42c35b880f0cba 0x7d603f815d0dde)) (q (w 0x5721b8c3df06e1 0x1e5c0838157079a 0x22744f38afd0eee 0x15043c4879b035a) (w 0xa9c2f281130a8a 0x14cc1a689590c2e 0x2154046415786c6 0xfa409341398272)))) (q (q (q (w 0xa3404182430eee 0x6b412c81390f4a 0x14f43c4879b0f3a 0x44c3cc85450a82) (w 0x4bc3cb86170a66 0x55c1b1834d0f46 0x4e6097834c824f 0x1e740d682590415)) (q (w 0x150429e87890f36 0x185c08987990a8a 0x14cc1b181270272 0x872093c163069a) (w 0x1ab437182ed0c8a 0xce43ef822d045e 0xbcc06c807305b6 0xb3c091810c80e7))) (q (q (w 0x1054407814b01ee 0x81411a83990e62 0x341ff82890b0e 0x3606c82b10b66) (w 0xac2c3848711fd 0x79c1ef8a6f0486 0x85a086c5170932 0x2a4471843d090e)) (q (w 0x36415885b300f6 0x91c0d4837080f7 0x179c1c340a98b66 0xac42d9836b04ce) (w 0x6ac2f6835a8247 0x16cc1588123029a 0xb6c13081588247 0x2a416e87d48273)))))) (q (q (q (q (q (w 0xbe2054c12305be 0xe3c1a986d707be 0x2743cc415786da 0x4341f3807a82b3) (w 0x2a40df81f5001a 0x20940938363098e 0x363cb87a312b2 0x3dc3bb8129082d)) (q (w 0x1bbc0ae880f020e 0x9143cf855907ce 0xf54490407b8f2e 0x3a40a6813103de) (w 0x41e2e087970f4a 0xf7c1f38a8d0f3d 0xdb401284bb0eaa 0x26c56c80c2821b))) (q (q (w 0x1e6c0c8807b11b6 0x49c0068799021a 0xd8c4128959020e 0x4c436d83a0801b) (w 0xb5403dc275039a 0x25644128363001a 0x4041378788801b 0x35c0a585e90506)) (q (w 0xd0c09180a90f4a 0x25644128363098e 0x12dc132409b8f46 0x2a6193818b09a6) (w 0x2a43cf823f01a5 0x2a600d819101de 0x1e241f380850389 0x4dc25d875500ce)))) (q (q (q (w 0x1e6c1b680250772 0x49c04d87990152 0x20944ac807b001a 0xc6c5b7402586c6) (w 0x2165de88b30316 0xa1403381c5082d 0x1e245de808506ce 0x2162f181590272)) (q (w 0x19c04dcadf0389 0x86c07b87550f12 0x1e6a061c32102c2 0x30c3cf8157010a) (w 0x178c00d81590bca 0x1ec01281f704ee 0x209409383630f46 0x2272006c00d12b2))) (q (q (w 0x2f14139818b0a2a 0x1e6c08781910152 0x15142a087990f12 0x185c5838113025e) (w 0x20940938363001a 0x363b4816312b2 0x36400680650195 0x1ae2012c3630b6e)) (q (w 0x2161d283db08c6 0x32a054c3a90f11 0x11c42d340c381b2 0xb6c05440d7928a) (w 0x2a606c814b01ee 0x21406b82cd0f3d 0x1fc1ef83630ab2 0xe9405487df0dc6))))) (q (q (q (q (w 0x23c409a40d7801a 0x3454485a108c6 0x9406b80c2820f 0x32a012c3630b6e) (w 0x36401287a50bae 0x262012c3630b6e 0xac0c083150fba 0x8c402086bb1626)) (q (w 0x29c4c54099801a 0x203c32e845b01ee 0x1fc0ae86ef0d6e 0x166203fc26d01b2) (w 0x7d2053c2c5026a 0x140c59d83df054e 0x121c31789330316 0x3641b1879700d2))) (q (q (w 0x30e006859703fe 0x14b44ed83c10371 0x842c088730006 0x6ec25e82ff127a) (w 0x4ac26b81b50382 0x1e6406181070316 0x38c608859703fe 0x86012800d01d6)) (q (w 0x840c48185014d 0x86012800d03fe 0x2cec3cf802d0ab1 0x1e7a053c00d06c6) (w 0xf9c0c0809312ba 0x117c0a1813f07be 0xa6414d807f08d6 0xbcc05382a70796)))) (q (q (q (w 0x18541b1879700d2 0x5bc01087a50f32 0x3401280a30f3a 0x135432b409381d6) (w 0x11ac12e836505c6 0xf8c2bd84271822 0x94075800d0126 0x8ac12a823c8127)) (q (w 0x2f3c1c6879d0ba2 0x1cc3c4859d168e 0x135c30a83630f2e 0x34a053c0eb001a) (w 0x2ab417f879f032a 0xb64608845707ae 0x135c1b185d10baa 0xa3c3cf40c3801a))) (q (q (w 0x106425e856d06ce 0x30c0da81bb0692 0x341b184d7014e 0x742053c0eb01b2) (w 0x2bc08582ad0552 0x1bbc016815d00fe 0x1cc3cf855907ce 0xd8c3cb809905e6)) (q (w 0xb140758615001a 0x1e94053818b03da 0x943cc80d90042 0xc24607402d8126) (w 0x3402082311626 0x3dc10082e880e7 0x1e24407810103aa 0xf9c19f86ef02ba))))))) (q (q (q (q (q (q (w 0xb4039879f0ab2 0x24c05382c50316 0x3ac3cc80210f4a 0x8606c802506c6) (w 0x340ff831b0051 0xb6032807a8053 0x23c42e5407f81b2 0x15ec20e846b08ae)) (q (w 0x24e006816f07c6 0xd8c03d40a78316 0x1e7c1aa879a815f 0x1b8c21e855906da) (w 0x2a433687df0db2 0x34e06c800d06c6 0x27a06bc4d70695 0x36405380af01a6))) (q (q (w 0x94006802100fe 0x36413e40af86c6 0x1f7c1ec8776821b 0x341b180a9022e) (w 0x1e94054c18501b2 0x24c0c282c50052 0x1fc057810d013e 0x9400683630042)) (q (w 0x3426782148043 0x8241704029830e 0x75419e822307e2 0x186c30b811280ff) (w 0x841b180290127 0x62c16280988053 0xd8c0148093035a 0xa601080170042)))) (q (q (q (w 0x24e26781a70471 0x77c44d846d1655 0x62404984050a62 0x41c18c8c11002e) (w 0x183c0c54093801a 0x24c00687ef035a 0x8400b80210052 0x24e09784be8053)) (q (w 0x2c1a014c0210052 0xa4010800d0146 0xe7c1eb80aa8133 0x16ec06b819109fa) (w 0x62c16280728157 0x3405584050662 0xa40108099002e 0x1e92010c0210126))) (q (q (w 0x2862014c5d7010a 0x285423983e51232 0x53413a86d90d9a 0xcca039c1c7039e) (w 0x58c0104085849e 0x24cc24381248043 0x19407180811822 0x7fc00d859704e2)) (q (w 0x206010800d03f6 0x26843ce85090b49 0x12a40e580a30982 0x196c1f583348127) (w 0x341b180690eee 0x51c17840998042 0xafc06140af87d2 0x4ec04c40c3801a))))) (q (q (q (q (w 0x2bc3aa80c30316 0x256400683630126 0x9404087a50042 0x1942eb809c804b) (w 0x2564006836300f6 0x6c016408181d6 0x3ac4ac800d06c6 0x27c07580d2805b)) (q (w 0x29a049c00d00ca 0x19404f80930152 0x3ac040807b001a 0xb43d2836312b2) (w 0x19a2012c021004a 0x5a016c1cb0146 0x44c00682b905ce 0x9430d861706c6))) (q (q (w 0x9fc3f740178042 0xb5c0484081801a 0x1fbc0fd804104be 0x3400b80810316) (w 0xcc200bc021004a 0x644583404181ae 0x1040c581130806 0x341b18017005a)) (q (w 0x9430d86170042 0x227418f8068802f 0x7c4eb818b03be 0x9fc3c48259178a) (w 0xd1c1ca815b0a8a 0x94010800d06c6 0x974584402d802e 0xec46784570083)))) (q (q (q (w 0xccc0c585f502de 0x151413f878904b2 0x5c016839502b6 0x58c0128021001a) (w 0x10c1e3400d8ed2 0xdfc02b806f01fa 0x1b643668a1507ca 0x53413a80dd101e)) (q (w 0xc1c0de81c7039e 0x5e1b685410b6e 0x148c31b80390541 0x1494208818b1116) (w 0x1364280856906ca 0x1d543d2825b09be 0x151c0d683e9031e 0x1e8c089804b056a))) (q (q (w 0x3741ef84710756 0x32c13a814d01b6 0x1b8c254800d0016 0x21d429981a90e4e) (w 0x11c44fc81708043 0x5ec30e879f07be 0x105a012c6e30ab2 0x3b407b810102da)) (q (w 0x145c18b402d83be 0x77c2eb87a5035a 0x2a1a01cc5dd05a2 0x62c42d8b2b08c6) (w 0xe43cf83e70aae 0x77c2a480251146 0x1e942ee82d10f46 0x21d4006800b0bae)))))) (q (q (q (q (q (w 0xa742b940218042 0x3d2012c9991626 0x34330818b03c6 0x299c4e2888a8073) (w 0xee26087970f3e 0x6a4388818b0712 0x16dc098807103de 0x8ac0f940438f4a)) (q (w 0xe4021824901ea 0x16dc0988067004a 0x1e92021c00d15b6 0x1c401c8b2106f2) (w 0x10c3dc87a71796 0x1b6c0d486e3004a 0x7bc0068adb039a 0x962db813100ce))) (q (q (w 0x133c0fe84b712b9 0x1ddc23881ae8073 0x105c3cf807d1796 0x6a4371800d0f2e) (w 0x62c0f781010262 0x10e2db800d0cc2 0x1e94135803b1329 0x2b6c0d487110086)) (q (w 0x66401c81ef001a 0x16dc0988071004a 0xb9404740258f32 0x40403380250077) (w 0x2b6c2db81ef0262 0x2b6c0d14025801a 0x5f45e54043801a 0x13a4021879f07ce)))) (q (q (q (w 0xf9c2ed8bca80af 0x15c0cc80390f3e 0x1114012843101b6 0x1b3c0d486e30886) (w 0x2c22085b7039a 0x2a8a012c00d0042 0x44c3f984cf03fa 0x3400587990096)) (q (w 0x16dc0d486e30042 0xbd40c54025804a 0x1e9433a8a7515b6 0xe9403285d70052) (w 0x340058021004a 0x54c58e402182c6 0x123a012c1010abe 0x2ec05a806d0116))) (q (q (w 0x33c58883770c42 0x12c00681df004a 0x60c177823a804b 0x3dc06e86410c6e) (w 0x1bbc35b880f055e 0x54c0bd81090216 0xa620b875507d2 0x3dc1e883d306a5)) (q (w 0x31202bc61b077a 0xa74148842d08c6 0x1a6205800d019a 0x1ddc61580830f49) (w 0x3e407d8173012a 0xd9400480cd00d2 0x137c280838b0206 0x34140802904b6))))) (q (q (q (q (w 0x75c2f040698096 0x354034818b049e 0x6b4012879700ae 0x21d458387990226) (w 0x185c006800b0f46 0x1e7a012c0210c36 0xe420240578086 0x12c29b80570332)) (q (w 0x57412083028073 0x15e28e89028097 0x8400680390015 0x1882010c163004a) (w 0x2eb423680cf091e 0x961a3879703be 0xe63cd8875002d 0x8401280698bbe))) (q (q (w 0xec2012c00d0016 0x41441d8c2b072e 0x1ec4223836d002e 0x1b61a383f70f52) (w 0x7c05d8b7f0769 0x1dc58884910896 0x19dc47e88990abe 0x96c1d1800d03be)) (q (w 0x84034406f878a 0x96c037806d00d3 0x2c0108347004a 0x66c00b4025801a) (w 0x1ea43d884470f5a 0x19c424879e80db 0x11b43d180cf088e 0x2c0368bad072e)))) (q (q (q (w 0x840128347001a 0xdb450a8a9280db 0xdec3e28bcb07ce 0x1b3c33c806f888e) (w 0x1c611981cd0db6 0x1c403780170f81 0x8cc0e686db0d9e 0x1b42ef86190dc6)) (q (w 0x84119802502b6 0x30142e9402589d2 0x29d40c582bb06fa 0xc02036c00d0a7e) (w 0x1e6c037c755082e 0x1b2038c1cd0d9e 0x2c0128bc5143e 0x2060108347001a))) (q (q (w 0x2f2c1f383a71525 0x1e6c3cf8083936e 0x1b6c36781a90dc6 0x13a40108233039a) (w 0x94040815b00ca 0xc140c5408f8042 0x11845448a751262 0x15fc5d684b516ca)) (q (w 0x94040808f03be 0x841a3800d0016 0x2061c08016804b 0xdb45388b61095d) (w 0x19c26085aa811f 0x93c1b6808f095e 0x1e6c0348080811f 0x1a601080250bba)))))))) (q (q (q (q (q (q (w 0x175459882a3006d 0x298c0c5819d0ba6 0x2c220806901e2 0x1c06f8021001a) (w 0x74a026c04d0006 0x1340a6839308e2 0x73436d805100a6 0x942ee80210466)) (q (w 0x32401b85d4809b 0x1a4078818b0576 0xc00380df0882 0x2c026821f0056) (w 0x9540ce4007801a 0x11bc02782250452 0x5341c9847107fe 0x87c0158115000e))) (q (q (w 0x340058003009a 0x8411981cd0db6 0x1c0a003c0250bba 0x16201bc19d00f2) (w 0x64114404d8046 0x13400cc0fb002a 0xdc0c582bb0192 0x3c400f825b0056)) (q (w 0x34005844100d2 0x9400381eb0042 0x7c12d8036809b 0x14612a85ae806f) (w 0x6202cc5dd0071 0x32402c82bb0026 0xdc12d818b0056 0x3541ef8051003e)))) (q (q (q (w 0x7ac026807b04ea 0x8cc006800b000e 0x1e01285dd0042 0x1bd40e686cf011d) (w 0x29c2009c5dd038e 0x4c0c6822700ce 0xf7c0e686cf0f36 0x93c21082070ad2)) (q (w 0x340058007030a 0x8cc01283950bba 0x19c01d40078042 0x21ec07681310202) (w 0x13041c44013839a 0x12740c584ad0442 0x71c37a80130862 0x1e6c22085dd0466))) (q (q (w 0x2c220805901e2 0x5c3cd4013801a 0x4c01080250bba 0x4e00380250042) (w 0x2c009824f052d 0x1e0108007001a 0x8400380250729 0xe6c4fe8a70800f)) (q (w 0xf9c0418a1513ca 0x1e7c5e5836d136e 0x1e6c00b8443088a 0x1b6c36781a90dc6) (w 0x8cc0038535039a 0x58c01285dd0042 0x8440eb83c2800f 0x5e415b8a070316))))) (q (q (q (q (w 0x43c12c800d00c2 0x4c10580108027 0x340ba8259021e 0x21d40894013800e) (w 0x62c1928105002f 0x2ccc0bc8047126a 0x16dc006801104ae 0x132c0064019800e)) (q (w 0x3ec22083588043 0xcbc2c18067002a 0x46c5a48009052a 0x2d14170810108da) (w 0x82c1868b2b04ae 0x196c278818b0bde 0x4c010801903be 0xd72009c007001a))) (q (q (w 0x5441c182ab02d2 0x58c0094015801a 0x19fc0ea85c68027 0x16f2012cafd0a0a) (w 0x1c255830f03aa 0xf7c43a81e4806f 0x62c2608acb0342 0x11c15382b7132a)) (q (w 0x4403084df02f2 0x17740cc85b7001a 0x940d680070042 0x96003800d035a) (w 0x2d2416483410f01 0x1541a881790456 0x16dc006830d056e 0x83c1c8403b800e)))) (q (q (q (w 0xdc3d2803b0316 0x9420280190036 0x1e742ee81990042 0x340b58013000e) (w 0x4e006800b000e 0x80c46582c1069d 0x964210818b1776 0x5e449a800d0016)) (q (w 0x3400582591666 0x4c00381750056 0x62012c00d0016 0x3400580070996) (w 0x16d42104019804a 0xe0c12b8a13126a 0x340058151002a 0x14142a18038802b))) (q (q (w 0x175c006800b006e 0x5400c801b0f4a 0xea012c0070026 0x175c003800d0776) (w 0xe401b818a8073 0x2c1a384b50f3a 0x1e94012815b001a 0x4c00a80190036)) (q (w 0x18fc3bb4037800e 0xaf40d28b490682 0x175c012815b006e 0x5400c801b0f4a) (w 0x4c00385b7001a 0xaec0b78b3a800f 0x3a009c007001a 0x18bc194817f046e)))))) (q (q (q (q (w 0x29d417e4015800e 0x342cc80890912 0xe341c24019800e 0x187c303402584aa) (w 0xde003851502fe 0x92a01ccb490739 0x96c5cb403b84b6 0xe8c131800907de)) (q (w 0x2c003819101a2 0xc74020404d801a 0x15ac439817f14de 0x1060c4800711ce) (w 0x7e43cb807d0eed 0x2c1c028c8250f32 0x12cc01b8055812e 0x137c12d836f0082))) (q (q (w 0x44026800b0312 0xd40284041801a 0x25c02840598526 0x1042028059001e) (w 0x340088007009a 0x10626085a4801f 0x522028c2870eed 0x2402d83c907be)) (q (w 0x2c0c30f846904c6 0x8ac1b7815f0966 0x141c2c087a500a2 0x114c53a85d10082) (w 0x5bc00982bb0882 0x62400780a301e6 0x3400884a90016 0x3e003879903f2)))) (q (q (w 0x245d580bb0115 0x23ac5c880b7129a 0xe8c1f784690492 0x13f40c58bc50b9a) (w 0x4400580070322 0x126401d4041801a 0x2c00385250077 0x1660c58051801a)) (w 0xb5402dc825002d 0x44020805500b2 0x20c00f001a 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2139948428184489377798),(3,115),(5,1425561),(6,152),(7,8523260555448997445788),(8,102265051619472),(9,136905372786869),(10,1139542662623699101),(11,136355548971126),(12,1139547610425958557),(13,16980123835),(15,1035924683063902376),(16,12953444509),(18,8892384612846885265577),(19,1777775),(20,43525794014544993297268768),(21,12483526800),(22,10552596058890377101334),(23,65289410679054060817121415),(25,8892118859784725340299),(26,15704932475),(27,16980394165),(28,76171182126824896995655712),(29,9335137998561346723954),(30,36876591443318422854959126),(31,129205099446295),(32,9150625497639460077724),(33,9187564045425673175215),(34,2039841),(35,1121502421832638609),(36,111611974123661),(37,544754672393285821876427554838),(38,1117021915707777169),(40,139104395567249),(43,1139539913106628789),(45,16644964474),(50,16711630971),(54,136905372565676),(55,22415540327),(56,1035907087320662126),(57,309521886412788387146629693472),(61,4501537039220205682710),(62,36876591425279282381062173),(63,6899870508621059113074),(66,1085496718249025709),(67,9187518998980616093849),(69,65288783350142316842197135),(70,1139543212648005808),(75,138554170097787),(77,6899893027717298372731),(79,136904902140018),(81,1121525515335147634),(82,869297544232173721),(85,75264303281162388734599282),(86,34458186284656867280158743),(88,626472924144799119783128162418),(94,116009685147786),(95,1657392290421637168),(96,124255217016946),(104,9150643533480057020530),(112,1441187618913386528),(113,1139547610426310770),(114,139102516559986),(115,614090803705735636476402729074),(116,16912957563),(117,1884279),(118,157232310468630),(119,124257364779122),(120,1121528812863299737),(121,1121515066619011186),(123,157232310435854),(129,1085496716571312273),(135,1085496718316134569),(137,131949583581272),(142,75264118638059821265174617),(143,193522167316512),(144,226505301557280),(146,58337533818452978791497760),(152,4501537039216447504398),(166,4501537039220474576928),(167,3394597262067920928800),(169,5905793041),(170,9150643512587658305650),(173,16108011631),(174,396360749821411350),(175,8633913992795529773191),(177,33),(178,136352327729185),(179,9187564043224904753297),(182,6899870506970986455055),(183,136905640812658),(187,8855301948774091194429),(191,139104664068210),(200,129208120270962),(207,1058470169931014317),(212,227057339383918),(216,66497598520821549441900658),(217,127006882013353),(220,9187564043225710067856),(222,237502699847790),(225,124808731189362),(230,235303676592238),(236,134705409843314),(237,1121528809708986449),(238,136349106503695),(240,129758144094347),(241,139103992946861),(242,193519952724000),(244,193520221224992),(248,594282250333222840224126910603),(252,12886179873),(268,4612194984013112541213),(285,117277610963797497126060049),(305,14161174642),(308,11806479223652350337056),(314,4501537039220206075936),(315,128655411290235),(316,99517816004722),(317,842269349196734606),(325,109412398897132852944322602),(338,13023964333070359560284),(343,11806461178465904492561),(345,4501537039219467485198),(346,193522167259168),(355,193520221159456),(358,1139543212648169641),(361,9335137971074227364009),(362,15704998011),(371,9187564043224099520687),(376,157232310435857),(379,8855495628299160641650),(387,67077122228246),(389,74960484915330946347565088),(392,1139547610090717298),(393,1053963271567196283),(401,4058680056968741388302),(408,15704858735),(409,1058472368081854637),(411,842269349196734603),(413,56626996494353),(416,37783433399996381378379805),(418,508947441970757646),(420,9187537021624724537458),(432,616566683599636277260087656480),(436,130576975575707475440304142),(439,8633913992795529773222),(441,1080966726651101295),(453,1058442681200550027),(455,188024609366038),(457,188031924109394),(458,15705358447),(465,129207784300683),(470,96218610016391),(471,126456722931745),(473,5131994377749018893908951772061841),(475,139102986379445),(479,157788039413792),(485,115461137539186),(494,15090940915049067839511),(504,842271545871089778),(508,139102986346675),(513,1121528813870399661),(514,16108044399),(523,1179663),(531,102816485367922),(583,9866182799),(588,139104060350578),(595,76473450479735696176791666),(604,9150666051479267565734),(613,106114617417881),(614,12953297049),(623,1085494517279613073),(624,1139543212648112304),(625,76170997641370311213834382),(630,61963241226527355190780044),(638,1058470170803470504),(640,1040428282691068039),(642,72844901917263208792785049),(646,1121520564580032626),(650,124257498996850),(653,1017916329385050226),(660,846779544618819698),(663,9298244509318174605513),(684,193521630511136),(687,842269899086971035),(689,6530440169056456851470),(700,1139547610493157490),(702,1017928976990093426),(703,1058470169796796589),(704,1139547610761724018),(710,5111783787106199814656589785342066),(714,1139547609419415666),(716,1139547609687761010),(725,1085495065290580110),(735,15906463915),(738,12987642871347533709344),(740,1085496718316478578),(742,1099002566376063090),(757,1139543211641249949),(764,115461405974642),(767,76171514199766513923522731),(768,606662256222175263997708968090),(777,1139513522210095258),(789,1693419988130340967),(791,1139531664151781490),(795,213856219643910),(799,869297543762387097),(800,222652312666118),(803,1085494517749383337),(806,66496823744058005826723980),(808,995394484165582994),(810,1058472917166243954),(813,106115422871725),(818,1040428282691264654),(829,132505983983792),(832,27381145676),(839,1139540460714762354),(844,4575211410680147673116),(859,3547457),(866,842266599142613106),(869,3088719),(871,3514703),(875,3383639),(877,3514711),(897,8633913992245169733770),(1007,3383583),(1028,119311240405195),(1031,3547423),(1041,16644882551),(1042,2031735),(1064,3514721),(1069,1103511113872875695),(1070,10537361542),(1077,2810143),(1080,1139516820342284448),(1081,16980353224),(1082,2031705),(1100,1058448728581857446),(1105,3383631),(1107,1589831146970595342),(1124,842269899086766219),(1126,1035930179346415643),(1128,3481969),(1131,3383659),(1153,139104060407989),(1155,103915594293390),(1163,1139543212648366256),(1175,58657236168828602562477806541983154256),(1177,9335151511563212128460),(1178,106115020226720),(1185,792729753094414482),(1209,1572897),(1228,1121530463808970968),(1243,183626025984074),(1244,79172421034033),(1264,14905261979071691423773),(1272,1657393389933256808),(1295,132506923581645),(1301,1058466872805515403),(1323,14832697501),(1329,136901614207129),(1338,136903761952921),(1358,1139539913106366621),(1378,1139547061341741273),(1391,98967926202513),(1411,1917039),(1412,134154512908402),(1416,1058448728716075162),(1421,1139547609755230361),(1429,102816485294234),(1433,106114214731921),(1436,1927607718643613761),(1444,16107307089),(1450,114912589840528),(1453,1135039063399309484),(1470,102816283992218),(1477,101716571013289),(1480,1139539913509036205),(1490,788210208870621318),(1491,96217066512527),(1499,102816350888050),(1501,130304208887976),(1508,130303873360038),(1509,193521630543904),(1522,129206240559238),(1548,1049437680969285774)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2082665 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x93400380510b19 0x1662028c00d0016 0x1c00680e31636 0x1e7410c879e80ab) (w 0x1543d287970eee 0x62c02080ab00a2 0x34008800b001e 0xdba007c00703f2)) (q (w 0x65412983ad0caa 0x340058007030a 0x34008800f0083 0x50c50f8062801f) (w 0xe8c235845f01ce 0x644068804d0a2a 0x3240c4800b000e 0x121c317404d801a))) (q (q (w 0x21d401487a280ab 0x25cc014c7990f2e 0x6c400440598502 0x137c12d8a5702be) (w 0x62402c81730066 0x34005800f0192 0x25c00b4059800e 0x13402c8015104a)) (q (w 0x11ac2fc404d801e 0x5cc02f84ed028a 0x5452b80450072 0x3cc009845314ea) (w 0x3c064804d0146 0x16b2009c007001a 0x13fc23684610c02 0x75c2e6819f1722)))) (q (q (q (w 0x2c003819109fa 0x5a00ac18b001a 0x136412848f0626 0x5cc1d989430281) (w 0x1343048bbb001a 0x2eec1068213044a 0x121c19585eb0c12 0x14ba02cc00d0016)) (q (w 0x11c452b82c707be 0xa413487a280bf 0xa641281bd0d6e 0xa43ac83e90615) (w 0x24088864c8053 0x174019850100be 0x734014885102e6 0x1e94412800f160e))) (q (q (w 0x34005824f012e 0x16404b801712e6 0x4c00a818b104a 0xa9402f4015801e) (w 0x1e4027846f08e2 0x250c0cb858703b2 0x123c2838bc91332 0x16ac2b381b90bfe)) (q (w 0x2c20184cf049e 0x1c02287a5001a 0x11403280390032 0x64006800b0156) (w 0x4c0c5800f000e 0x29d44974033802a 0x342388485058e 0x241c0638ba4809f))))) (q (q (q (q (w 0xf9c0278141027a 0x1e743cf885d0a12 0x17400681730016 0x9342808051080a) (w 0x2ac03280450066 0x643d2800d0016 0x4c0c5800f000e 0x121c3014013802a)) (q (w 0x64408784b8802b 0x340058195000e 0xd7c0ec89328033 0x454029837508de) (w 0x13438182290006 0x3c0208007090e 0xdbc0d980250972 0x2c0ca81850032))) (q (q (w 0xa2007c013001a 0xcc400787a5012e 0x4c02089730032 0x942bc8038801f) (w 0x3c1a482c309ae 0x4c0ca804112e6 0x3e006800b000e 0x111c3e2833b0ec5)) (q (w 0x1ed2009cb490096 0x4c012c7590676 0x4cc07c401392e6 0x1e4237801d025a) (w 0x7845aa8c19094e 0xb342708917011a 0x2b1412a82d30a2e 0x2a740c5800d0016)))) (q (q (q (w 0x1c01584870c5e 0xa64dc80e0803b 0x214407b811f03b9 0xce35686b50fbe) (w 0xbac01980290049 0x1243cf80c70286 0xfc009846d17ca 0x3c4118007001a)) (q (w 0x965a4802b12e6 0xbac03385630f31 0x13ec30482290446 0x64c234857d09ea) (w 0xfc0128013000a 0x3c411800d0016 0x18bc54e818b12e6 0x74003802b090e))) (q (q (w 0x1c28b803a800b 0x2c22009c00d0016 0x7c4004826304f2 0x2c003818902fe) (w 0x78c199401d801a 0x72012c00d0016 0x76012818b033a 0x1ba40bb88d1017d)) (q (w 0xbc22081e9029e 0x7c114822b0046 0x1a3c14a850709ee 0x21cc2fc83cb1612) (w 0xdc0bf847108be 0x7403b80250316 0x1e640fc800d0016 0x1c002801300b6)))))) (q (q (q (q (q (w 0x1b5c1c94023801e 0xbc07084410d5a 0xd941ff80bd0456 0xbac14f801f0452) (w 0x181c27b80e51612 0x240c02b83b707f2 0x1c0bf800d0016 0xc012818b006e)) (q (w 0x1dc0fc87990046 0x2c0078013003a 0x62c02a8005001a 0xe0078025000e) (w 0x3b43d1838f1199 0x1bbc4078007007e 0x11ba00ec6e30dae 0x98c2df84f70182))) (q (q (w 0x11042ac401f800e 0x11bc05980b90116 0x11c40038263001a 0xe5c1a240239796) (w 0x7e400e803f0046 0x2e2c1128067000e 0x2f2c2388609003e 0x24009879f003a)) (q (w 0x141d682530716 0xcb40fc800d0016 0x3c0128003030e 0x6d440480fe803b) (w 0xd1403382270142 0x2c12980070932 0xe5c00681730062 0x17f427a85cc803f)))) (q (q (q (w 0xfc00f4023800e 0x11bc01180130f3e 0x31c0b9813f04c6 0x94c1c580090222) (w 0x2c00283ad000e 0xc0c38487001a 0x1b2c4db401f803a 0x7c0b283af0c56)) (q (w 0xe5c009800f0f3e 0x11bc01180150b0e 0x31c0b9813f04c6 0x94c1c580090222) (w 0x2c00283ad000e 0xc0c38487001a 0x3a41834003803a 0x1c01f88750f36))) (q (q (w 0x1602001c003001e 0x16542298a750a3a 0xda2002c007001a 0x1ac3ef880f0dc6) (w 0x1200ac3e905e2 0x16006802514c6 0x194220802700f5 0xfc007800301d6)) (q (w 0x2140c5401d800e 0x1c079800b01e2 0x4741b0401f801a 0x3400e801f02b6) (w 0x3c00180eb000e 0xccc081806c803b 0x7e006800b04b6 0x7c0ad811d00f5))))) (q (q (q (q (w 0x3ac032800d003a 0x1c01f800f0006 0x150408e8306803b 0x3401f801d075e) (w 0xc032800f000e 0x111c01e87c48007 0xf8434c401d80f6 0x5341c98073056a)) (q (w 0x1e8c1b6807d015a 0x1e6c3cc879710ea 0x73400e86db10a2 0x208c0018395000e) (w 0x58c00182d5001e 0x7e45381e4803b 0x1e9403d843500e5 0x4741c983ff0622))) (q (q (w 0x1b6c2518007001a 0xc1ca80eb039a 0x58c00e8065001e 0x1fc2fc818a8007) (w 0x12cc13181190a52 0x14042b5851b0012 0x1d5412d88c90c8e 0x5c13a83df07d2)) (q (w 0x34005800710ea 0x62a004c003104a 0x64400c857f01de 0x3e006800b000e) (w 0xc0078b070011 0xfa41df82f08013 0x26a00cc7a30eaa 0x1d41f8401d974e)))) (q (q (q (w 0x8e003809b00ee 0x34005801d0031 0x2401a8bb704ee 0x660018007001e) (w 0xabc11d82fb13c1 0x1adc31b80010c82 0x47c19186ef0736 0x1d5420b83e902a6)) (q (w 0x21d43d1879d003a 0x6406d80dd0f32 0x185c13b8035176e 0x3400580070012) (w 0x6001800f0596 0x1c17b85c90085 0x1d52004c00d0016 0x4c200ac61b002a))) (q (q (w 0x27c00a8b07082e 0x1c00080030012 0x157c1f88b7c8033 0xcdc13d824d00ee) (w 0x34005800703aa 0x340798086804b 0xa2c3d24027800e 0x3bc21386130936)) (q (w 0x2b7c3324029800e 0x724014802f8316 0x235c07b806702da 0x1bbc3718101101e) (w 0x1e7c1f3855902ba 0x9c2208a7502ce 0x34005879d004a 0x110401340298012))))))) (q (q (q (q (q (w 0x27c583802500f6 0x6401480070012 0x7a00cc0010006 0x1a0200fc433086e) (w 0xacc13a86cf07ba 0x105c1f4801f1672 0x27c43d240298eaa 0xaec2e884c10162)) (q (w 0x1c00680ef02de 0x1ba403388d1005e 0x44c1f38559003e 0x114453a81670f3e) (w 0xa401280270882 0x643cc8b070f3a 0x2404f800d0016 0x600380010006))) (q (q (w 0x2c1c7886b0059 0x4c3d24009801a 0x1c00b80730052 0x1b8c08f401390ea) (w 0x1bc3aa88a307d2 0x2cac2358b08802f 0x77c003842710b6 0x1b1200cc00d0016)) (q (w 0x4c00c801d0232 0x2c00381df0012 0xdb42a080eb001a 0x263d1879b002e) (w 0x94c1d688c90a35 0x2425180ef0316 0x1e8c3cd8017004a 0x3400580070f32)))) (q (q (q (w 0x482004c0010006 0x1bc3aa88a307d2 0x7408c8b108027 0x643d280730046) (w 0x340058007000a 0x76c0c5400581d6 0x27c28682750226 0x4c00280250946)) (q (w 0x1e6c2a0836d023a 0x40758007001a 0x60b180090006 0x55443880970249) (w 0x5e449a83570316 0x1c00882571666 0xe000800d0016 0x2c12b81790149))) (q (q (w 0x1412002c001001a 0x1b8c0d483730662 0x1e742ec80050b8a 0x6c32d800f0f4a) (w 0x2c01080070006 0x260008825001a 0x3e20b801f0029 0x27c00783410eed)) (q (w 0x2d2400d82f70f4a 0x11c173802b06e6 0x1c01080090582 0x26000800d0016) (w 0xc00084cd0019 0x11c265802a8007 0x4006800b0006 0x2d6c33d80fa8007))))) (q (q (w 0x7840e18a2b0ca2 0x2c4403c80df0746 0x22642af8193036e 0x2e2c31f8251091e) (w 0x640ef818b09c6 0x196c00d8009000e 0x14006800b0002 0x18fc2e2400f8006)) (q (w 0x17640e6818b10a2 0x128c3ce839501de 0x240758007001e 0x14006800b0cb6) (w 0x4001801b0f4a 0xe5404f80708003 0xc0028001001e 0x58c003800901d6)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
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
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h91 h95 h109 h111 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u47 := (R u111 Z2382 111)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u111 Z3258 111) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have u112 := (R u127 (R u111 (R u109 Z2411 109) 111) 127)
  have u107 := (R u127 (R u111 (R u109 Z2420 109) 111) 127)
  have u103 := (R u127 (R u111 (R u109 Z2422 109) 111) 127)
  have u79 := (R u127 (R u111 (R u109 Z2424 109) 111) 127)
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u39 := (R (R (R Z4038 u27 27) u91 91) u103 103)
  have u43 := (R (R (R Z4039 u27 27) u91 91) u107 107)
  have u48 := (R (R (R Z4041 u27 27) u91 91) u112 112)
  have good : Claims4 f s2082665 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1103 82),(R u43 Z2067 43),Z3223⟩,⟨Z353,Z1288,(R u109 Z2362 109),Z3498⟩,⟨Z618,Z1515,(R (R Z2750 u119 119) u125 125),Z3800⟩,⟨(R (R Z828 u79 79) u112 112),(R u34 Z1813 34),(R (R Z2960 u123 123) u125 125),Z3957⟩⟩,⟨⟨(R u65 Z127 65),(R Z1176 u95 95),(R u98 Z2154 98),(R u63 (R Z3247 u47 47) 63)⟩,⟨Z404,(R u82 Z1332 82),Z2525,Z3591⟩,⟨Z679,Z1539,Z2789,Z3848⟩,⟨Z970,(R u109 Z1898 109),Z3004,(R (R Z4047 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z211 1),Z1200,Z2223,Z3325⟩,⟨(R u65 Z450 65),Z1439,Z2647,Z3639⟩,⟨Z721,Z1606,(R u63 (R u39 Z2823 39) 63),Z3880⟩,⟨(R u82 Z1010 82),(R u98 Z1944 98),Z3092,Z4154⟩⟩,⟨⟨(R Z295 u66 66),Z1224,(R u111 (R u109 Z2304 109) 111),Z3449⟩,⟨Z565,(R (R Z1495 u95 95) u125 125),Z2693,Z3756⟩,⟨(R u15 Z785 15),(R u98 Z1736 98),Z2898,Z3915⟩,⟨Z1065,(R u48 (R u39 Z2013 39) 48),(R u63 Z3139 63),Z1065⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z1113 82),(R u109 Z2096 109),(R (R Z3227 u125 125) u128 128)⟩,⟨Z381,(R u18 Z1303 18),Z2374,Z3525⟩,⟨(R u15 Z630 15),Z1521,Z2755,Z3809⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2966,(R (R Z4017 u27 27) u91 91)⟩⟩,⟨⟨Z139,(R (R Z1181 u95 95) u119 119),(R u98 Z2161 98),(R u63 Z3268 63)⟩,⟨(R u1 Z417 1),Z1406,Z2594,Z3602⟩,⟨Z695,Z1545,Z2799,Z3859⟩,⟨(R u18 Z981 18),(R u34 Z1911 34),(R Z3015 u114 114),Z4059⟩⟩,⟨⟨(R u65 Z227 65),Z1205,(R u48 (R u43 Z2230 43) 48),Z3337⟩,⟨Z497,(R Z1444 u91 91),(R Z2670 u50 50),Z3670⟩,⟨(R (R u15 Z746 15) u47 47),Z1631,Z2860,Z3884⟩,⟨Z1023,Z1955,Z3111,Z4158⟩⟩,⟨⟨(R u15 Z308 15),Z1228,(R u111 (R u109 Z2313 109) 111),Z3460⟩,⟨Z598,(R (R Z1499 u95 95) u125 125),Z2700,Z3761⟩,⟨(R u48 Z792 48),(R u43 (R u39 Z1751 39) 43),(R (R Z2909 u119 119) u128 128),(R (R Z3923 u27 27) u91 91)⟩,⟨(R Z1072 u81 81),(R u48 (R u39 Z2020 39) 48),Z3185,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1120 82),Z2117,(R u63 Z3234 63)⟩,⟨Z391,(R u82 Z1316 82),(R u48 (R Z2456 u47 47) 48),Z3543⟩,⟨(R u109 Z651 109),Z1529,(R Z2776 u50 50),Z3826⟩,⟨(R (R Z941 u17 17) u27 27),(R u98 Z1840 98),(R Z2990 u50 50),Z4029⟩⟩,⟨⟨Z184,Z1188,(R u43 Z2179 43),(R u63 (R u48 Z3272 48) 63)⟩,⟨(R u1 Z424 1),Z1413,Z2620,Z3616⟩,⟨Z702,Z1551,(R Z2805 u114 114),Z3864⟩,⟨(R u18 Z985 18),(R u34 Z1922 34),(R u63 Z3023 63),Z4063⟩⟩,⟨⟨(R u65 Z237 65),Z1213,Z2265,Z3357⟩,⟨(R Z509 u66 66),Z1467,Z2679,Z3688⟩,⟨Z777,(R (R Z1654 u95 95) u128 128),Z2869,Z3896⟩,⟨(R Z1046 u17 17),(R u39 Z1968 39),(R (R Z3119 u123 123) u128 128),Z4162⟩⟩,⟨⟨(R u39 (R u15 Z318 15) 39),Z1235,Z2329,Z3465⟩,⟨Z606,Z1503,Z2724,Z3765⟩,⟨(R u48 Z797 48),Z1782,Z2921,Z3935⟩,⟨(R u18 Z1081 18),(R u48 Z2031 48),Z3198,(R u18 Z1081 18)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1153,(R u34 Z2134 34),(R u63 Z3240 63)⟩,⟨Z400,(R u82 Z1325 82),(R u48 (R Z2460 u47 47) 48),Z3561⟩,⟨(R u109 Z663 109),Z1534,Z2782,Z3831⟩,⟨(R (R Z964 u81 81) u91 91),(R u39 Z1855 39),Z2997,(R (R Z4035 u27 27) u91 91)⟩⟩,⟨⟨Z194,Z1192,(R (R u43 Z2191 43) u47 47),Z3318⟩,⟨(R u65 Z443 65),Z1433,(R (R Z2642 u119 119) u123 123),Z3620⟩,⟨Z716,(R u63 (R u15 Z1563 15) 63),(R u63 Z2815 63),Z3874⟩,⟨(R u82 Z1000 82),(R u98 Z1937 98),(R u63 (R u43 Z3035 43) 63),Z4075⟩⟩,⟨⟨Z275,Z1217,(R (R Z2272 u107 107) u112 112),Z3399⟩,⟨(R u43 (R u15 Z519 15) 43),Z1478,Z2683,Z3719⟩,⟨(R u48 (R u15 Z781 15) 48),(R Z1658 u128 128),Z2881,Z3903⟩,⟨Z1057,(R (R u39 Z1982 39) u47 47),(R u63 Z3126 63),Z4167⟩⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z1271,(R u48 Z2344 48),Z3491⟩,⟨Z614,Z1510,Z2736,Z3791⟩,⟨Z820,(R u34 Z1800 34),Z2947,Z3945⟩,⟨(R u18 Z1089 18),(R (R Z2059 u103 103) u112 112),Z3203,(R u18 Z1089 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u82 Z1107 82),(R u43 Z2068 43),(R (R Z3224 u125 125) u128 128)⟩,⟨Z375,(R u18 Z1290 18),(R u109 Z2363 109),Z3506⟩,⟨(R u15 Z619 15),Z1516,(R Z2751 u125 125),Z3801⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1814 34),(R (R Z2961 u123 123) u125 125),Z3958⟩⟩,⟨⟨(R u65 Z128 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),(R u63 Z3265 63)⟩,⟨Z405,(R u82 Z1334 82),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3595⟩,⟨Z681,Z1540,Z2793,Z3849⟩,⟨(R u18 Z972 18),(R (R Z1901 u97 97) u103 103),Z3007,(R (R Z4048 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z212 1),Z1201,(R u48 (R u43 Z2224 43) 48),Z3327⟩,⟨(R u65 Z452 65),Z1440,Z2652,Z3641⟩,⟨Z722,Z1617,(R u63 Z2824 63),Z3881⟩,⟨(R u82 Z1011 82),(R u98 Z1948 98),Z3093,Z4155⟩⟩,⟨⟨(R Z296 u66 66),Z1225,(R u111 (R u109 Z2306 109) 111),Z3452⟩,⟨Z588,(R (R Z1496 u95 95) u125 125),(R Z2696 u114 114),Z3758⟩,⟨(R u48 (R u15 Z786 15) 48),(R u98 Z1739 98),Z2904,Z3916⟩,⟨Z1069,(R u39 Z2014 39),Z3177,Z1069⟩⟩⟩,⟨⟨⟨Z88,(R u82 Z1114 82),(R u109 Z2097 109),(R Z3229 u128 128)⟩,⟨Z384,(R u18 Z1305 18),Z2375,Z3536⟩,⟨(R u15 Z632 15),Z1525,Z2762,Z3813⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),Z2977,Z4018⟩⟩,⟨⟨(R Z165 u2 2),Z1182,(R u98 Z2163 98),(R u63 Z3269 63)⟩,⟨(R u1 Z420 1),Z1407,Z2597,Z3613⟩,⟨Z697,Z1546,(R Z2801 u114 114),Z3860⟩,⟨(R u18 Z982 18),(R u34 Z1916 34),(R Z3016 u114 114),Z4060⟩⟩,⟨⟨(R u65 Z231 65),Z1210,(R u43 Z2233 43),Z3339⟩,⟨Z498,Z1447,(R Z2671 u50 50),Z3680⟩,⟨(R (R u15 Z747 15) u47 47),Z1643,Z2862,Z3885⟩,⟨Z1025,(R u39 Z1959 39),Z3112,Z4159⟩⟩,⟨⟨(R u39 (R u15 Z309 15) 39),Z1230,(R u111 (R u109 Z2315 109) 111),Z3462⟩,⟨Z603,Z1500,Z2708,Z3762⟩,⟨(R u48 Z793 48),(R u39 Z1752 39),(R (R Z2910 u119 119) u128 128),Z3924⟩,⟨(R Z1074 u81 81),(R u39 Z2021 39),Z3187,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1121 82),(R u34 Z2119 34),(R u63 Z3236 63)⟩,⟨Z393,(R u82 Z1319 82),(R u48 (R Z2457 u47 47) 48),Z3546⟩,⟨Z652,Z1530,(R Z2778 u50 50),Z3827⟩,⟨Z949,(R u98 Z1841 98),Z2992,Z4030⟩⟩,⟨⟨Z185,Z1189,(R u43 Z2180 43),(R u63 Z3273 63)⟩,⟨(R u65 Z437 65),(R Z1415 u27 27),Z2624,Z3617⟩,⟨Z703,Z1552,(R u63 Z2808 63),Z3866⟩,⟨(R u82 Z997 82),(R u34 Z1923 34),(R u63 (R u43 Z3024 43) 63),Z4064⟩⟩,⟨⟨(R u65 Z239 65),Z1214,Z2269,Z3375⟩,⟨(R Z510 u66 66),Z1469,Z2680,Z3697⟩,⟨(R u15 Z778 15),(R (R Z1655 u95 95) u128 128),Z2875,Z3900⟩,⟨(R Z1048 u17 17),(R u39 Z1977 39),(R (R Z3120 u123 123) u128 128),Z4163⟩⟩,⟨⟨(R u39 (R u15 Z320 15) 39),(R (R Z1259 u17 17) u27 27),(R u48 Z2341 48),Z3467⟩,⟨Z609,Z1504,Z2726,Z3784⟩,⟨Z814,(R (R (R Z1793 u97 97) u103 103) u107 107),Z2933,Z3936⟩,⟨(R u18 Z1082 18),Z2053,Z3199,(R u18 Z1082 18)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1154,(R u34 Z2137 34),(R u63 Z3241 63)⟩,⟨Z401,(R u82 Z1328 82),Z2488,Z3582⟩,⟨(R u109 Z664 109),Z1535,Z2783,Z3832⟩,⟨(R (R Z965 u81 81) u91 91),(R u39 Z1868 39),Z2998,(R (R Z4044 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z195 1),Z1196,(R (R u43 Z2193 43) u47 47),Z3319⟩,⟨(R u65 Z446 65),Z1436,(R Z2643 u119 119),Z3632⟩,⟨Z718,(R u63 Z1568 63),(R u63 Z2817 63),Z3875⟩,⟨(R u82 Z1007 82),(R u98 Z1938 98),Z3071,Z4077⟩⟩,⟨⟨Z277,Z1218,(R (R Z2274 u107 107) u112 112),Z3434⟩,⟨(R u43 (R u15 Z525 15) 43),Z1479,Z2690,Z3722⟩,⟨(R u15 Z782 15),(R u34 Z1723 34),Z2883,Z3912⟩,⟨Z1058,(R (R u39 Z1983 39) u47 47),(R u63 Z3128 63),Z1058⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z1280,(R u48 Z2345 48),Z3493⟩,⟨Z615,Z1512,Z2745,Z3792⟩,⟨(R (R Z825 u79 79) u112 112),(R u34 Z1803 34),Z2948,Z3946⟩,⟨(R u18 Z1093 18),(R (R Z2061 u103 103) u112 112),Z3220,(R u18 Z1093 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u82 Z1108 82),(R u43 Z2080 43),(R (R Z3225 u125 125) u128 128)⟩,⟨Z377,(R u18 Z1297 18),(R u109 Z2364 109),Z3517⟩,⟨(R u15 Z620 15),Z1519,(R (R Z2752 u119 119) u125 125),Z3803⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),(R (R Z2964 u123 123) u125 125),Z3959⟩⟩,⟨⟨(R u65 Z129 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2158 98),(R u63 Z3266 63)⟩,⟨(R u1 Z408 1),Z1337,(R (R (R Z2538 u81 81) u97 97) u114 114),Z3596⟩,⟨Z691,Z1541,Z2794,Z3854⟩,⟨(R u18 Z973 18),Z1905,Z3010,(R (R Z4049 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z213 1),Z1202,(R u48 (R u43 Z2228 43) 48),Z3328⟩,⟨Z455,(R Z1441 u91 91),Z2664,Z3661⟩,⟨Z723,Z1629,(R u63 (R u39 Z2826 39) 63),Z3882⟩,⟨(R u82 Z1012 82),(R u98 Z1949 98),Z3094,Z4156⟩⟩,⟨⟨(R Z298 u66 66),Z1226,(R u109 Z2307 109),Z3456⟩,⟨Z590,(R (R Z1497 u95 95) u125 125),(R Z2697 u114 114),Z3759⟩,⟨(R u48 (R u15 Z787 15) 48),(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128),Z3917⟩,⟨(R Z1070 u81 81),(R u48 (R u39 Z2016 39) 48),Z3183,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R u82 Z1115 82),(R u109 Z2109 109),(R u63 Z3232 63)⟩,⟨Z386,(R u18 Z1306 18),(R Z2381 u112 112),Z3540⟩,⟨(R Z643 u45 45),Z1527,Z2767,Z3816⟩,⟨Z917,(R u98 Z1837 98),Z2978,Z4019⟩⟩,⟨⟨Z172,Z1184,Z2166,(R u63 (R u48 Z3270 48) 63)⟩,⟨(R u1 Z421 1),Z1411,Z2615,Z3614⟩,⟨Z700,Z1547,(R Z2802 u114 114),Z3861⟩,⟨(R u18 Z983 18),(R u34 Z1917 34),(R Z3017 u114 114),Z4061⟩⟩,⟨⟨(R u65 Z232 65),Z1211,(R u48 Z2240 48),Z3341⟩,⟨Z501,Z1456,(R Z2673 u50 50),Z3684⟩,⟨(R (R u15 Z748 15) u47 47),Z1646,Z2865,Z3886⟩,⟨Z1037,(R u39 Z1964 39),Z3117,Z4160⟩⟩,⟨⟨(R u39 Z310 39),Z1231,(R u111 (R u109 Z2317 109) 111),Z3463⟩,⟨Z604,Z1501,Z2720,Z3763⟩,⟨(R u48 Z795 48),(R u43 (R u39 Z1763 39) 43),Z2912,Z3925⟩,⟨Z1076,(R u48 Z2025 48),Z3196,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1126,(R u34 Z2122 34),(R u63 Z3237 63)⟩,⟨Z397,(R u82 Z1322 82),(R u48 (R Z2458 u47 47) 48),Z3547⟩,⟨(R u109 Z653 109),Z1532,(R Z2779 u50 50),Z3829⟩,⟨Z950,Z1850,Z2994,Z4032⟩⟩,⟨⟨Z186,Z1190,(R u43 Z2185 43),(R u63 (R u48 Z3274 48) 63)⟩,⟨(R u65 Z440 65),(R Z1418 u27 27),Z2630,Z3618⟩,⟨Z713,(R u63 Z1557 63),(R u63 Z2811 63),Z3868⟩,⟨(R u82 Z998 82),(R u98 Z1932 98),(R u63 Z3029 63),Z4073⟩⟩,⟨⟨Z244,Z1215,(R (R Z2270 u107 107) u112 112),Z3395⟩,⟨Z512,Z1470,Z2681,Z3706⟩,⟨(R u15 Z779 15),(R (R Z1656 u95 95) u128 128),Z2878,(R (R Z3901 u27 27) u91 91)⟩,⟨Z1051,(R (R u39 Z1979 39) u47 47),(R (R Z3122 u123 123) u128 128),Z4164⟩⟩,⟨⟨Z329,Z1267,(R u48 Z2342 48),Z3488⟩,⟨Z610,Z1506,Z2732,Z3787⟩,⟨Z815,(R (R (R Z1794 u97 97) u103 103) u107 107),Z2934,Z3939⟩,⟨(R u18 Z1087 18),Z2056,Z3200,(R u18 Z1087 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1155,(R u98 Z2145 98),(R u63 Z3243 63)⟩,⟨Z402,(R u82 Z1329 82),Z2499,Z3585⟩,⟨Z671,Z1536,Z2787,Z3833⟩,⟨(R (R Z967 u81 81) u91 91),(R (R Z1877 u33 33) u45 45),Z3001,(R (R Z4045 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z205 1),Z1197,(R (R u43 Z2195 43) u47 47),Z3321⟩,⟨(R u65 Z447 65),Z1437,(R (R Z2645 u119 119) u123 123),Z3633⟩,⟨Z719,(R u63 (R u15 Z1569 15) 63),(R u63 (R u39 Z2820 39) 63),Z3878⟩,⟨(R u82 Z1008 82),(R u98 Z1942 98),Z3087,Z4078⟩⟩,⟨⟨Z287,Z1222,(R Z2275 u112 112),Z3439⟩,⟨(R u43 (R u15 Z530 15) 43),Z1481,Z2691,Z3724⟩,⟨(R u15 Z783 15),(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2884,Z3913⟩,⟨Z1063,(R (R u39 Z1984 39) u47 47),(R u63 Z3135 63),Z1063⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R Z1282 u81 81) u91 91),(R Z2354 u45 45),Z3495⟩,⟨Z616,Z1513,(R (R Z2747 u119 119) u125 125),Z3794⟩,⟨(R (R Z826 u79 79) u112 112),(R u34 Z1810 34),Z2958,Z3955⟩,⟨(R u18 Z1094 18),(R (R Z2062 u103 103) u112 112),Z3221,(R u18 Z1094 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1109 82),(R (R Z2089 u33 33) u45 45),(R (R Z3226 u125 125) u128 128)⟩,⟨Z378,(R u18 Z1299 18),(R u109 Z2365 109),Z3521⟩,⟨(R u15 Z621 15),Z1520,Z2753,Z3808⟩,⟨(R u82 Z907 82),(R u98 Z1827 98),Z2965,Z3960⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1180 u95 95) u119 119),(R u98 Z2160 98),(R u63 (R u48 Z3267 48) 63)⟩,⟨(R u1 Z411 1),Z1394,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3601⟩,⟨Z694,Z1542,Z2795,Z3858⟩,⟨(R u18 Z974 18),(R u34 Z1910 34),(R Z3013 u114 114),Z4050⟩⟩,⟨⟨(R u65 Z226 65),Z1203,(R u48 (R u43 Z2229 43) 48),Z3335⟩,⟨Z486,(R Z1442 u91 91),Z2665,Z3665⟩,⟨(R u15 Z735 15),Z1630,Z2859,Z3883⟩,⟨Z1021,(R u98 Z1950 98),Z3096,Z4157⟩⟩,⟨⟨Z300,Z1227,(R u109 Z2309 109),Z3458⟩,⟨Z595,(R Z1498 u125 125),(R Z2699 u114 114),Z3760⟩,⟨(R u48 Z790 48),Z1746,(R (R Z2907 u119 119) u128 128),Z3918⟩,⟨(R Z1071 u81 81),(R u48 (R u39 Z2019 39) 48),Z3184,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u82 Z1119 82),(R (R Z2114 u97 97) u107 107),(R u63 Z3233 63)⟩,⟨Z388,(R u18 Z1308 18),(R u48 Z2446 48),Z3542⟩,⟨Z650,Z1528,Z2768,Z3817⟩,⟨Z936,(R u98 Z1839 98),(R Z2989 u50 50),Z4028⟩⟩,⟨⟨Z176,Z1187,(R u43 Z2178 43),(R u63 Z3271 63)⟩,⟨(R u1 Z423 1),Z1412,Z2619,Z3615⟩,⟨Z701,Z1548,(R Z2804 u114 114),Z3863⟩,⟨(R u18 Z984 18),(R u34 Z1918 34),(R u63 Z3019 63),Z4062⟩⟩,⟨⟨(R u65 Z233 65),Z1212,(R u48 Z2242 48),Z3352⟩,⟨(R Z507 u66 66),Z1457,Z2678,Z3686⟩,⟨(R (R u15 Z749 15) u47 47),Z1649,Z2866,Z3895⟩,⟨Z1038,(R u39 Z1965 39),(R (R Z3118 u123 123) u128 128),Z4161⟩⟩,⟨⟨(R u39 (R u15 Z315 15) 39),Z1234,(R (R u109 Z2327 109) u125 125),Z3464⟩,⟨Z605,Z1502,Z2722,Z3764⟩,⟨(R u48 Z796 48),(R u43 (R u39 Z1764 39) 43),Z2918,Z3934⟩,⟨(R u18 Z1077 18),(R u48 Z2028 48),Z3197,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1129,(R u34 Z2128 34),(R u63 Z3238 63)⟩,⟨Z398,(R u82 Z1323 82),(R u48 (R Z2459 u47 47) 48),Z3553⟩,⟨(R u109 Z654 109),Z1533,Z2781,Z3830⟩,⟨Z962,Z1852,Z2995,(R (R Z4034 u27 27) u91 91)⟩⟩,⟨⟨(R Z190 u66 66),Z1191,(R u43 Z2190 43),Z3317⟩,⟨(R u65 Z441 65),Z1432,(R (R Z2641 u119 119) u123 123),Z3619⟩,⟨Z714,(R u63 Z1562 63),(R u63 (R u39 Z2814 39) 63),Z3873⟩,⟨(R u82 Z999 82),(R u98 Z1936 98),(R u63 (R u43 Z3030 43) 63),Z4074⟩⟩,⟨⟨(R Z270 u2 2),Z1216,(R (R Z2271 u107 107) u112 112),Z3397⟩,⟨(R u15 Z513 15),Z1471,Z2682,Z3716⟩,⟨(R u15 Z780 15),(R (R Z1657 u95 95) u128 128),Z2880,Z3902⟩,⟨Z1053,(R (R u39 Z1980 39) u47 47),(R u63 Z3125 63),Z4166⟩⟩,⟨⟨Z332,Z1268,(R u48 Z2343 48),Z3489⟩,⟨Z612,Z1508,Z2733,Z3789⟩,⟨Z817,Z1799,Z2946,(R (R Z3944 u27 27) u91 91)⟩,⟨(R u18 Z1088 18),(R (R Z2058 u103 103) u112 112),Z3201,(R u18 Z1088 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1156,(R u98 Z2151 98),(R u63 Z3245 63)⟩,⟨Z403,(R u82 Z1331 82),(R (R (R Z2511 u17 17) u33 33) u50 50),Z3589⟩,⟨Z677,Z1538,Z2788,Z3837⟩,⟨(R (R Z969 u81 81) u91 91),(R u109 Z1886 109),Z3003,(R (R Z4046 u27 27) u91 91)⟩⟩,⟨⟨(R u1 Z207 1),Z1199,(R (R u43 Z2196 43) u47 47),Z3324⟩,⟨(R u65 Z449 65),Z1438,(R (R Z2646 u119 119) u123 123),Z3635⟩,⟨Z720,(R u63 (R u15 Z1573 15) 63),(R u63 Z2821 63),Z3879⟩,⟨(R u82 Z1009 82),(R u98 Z1943 98),Z3091,Z4153⟩⟩,⟨⟨Z288,Z1223,(R u111 (R u109 Z2303 109) 111),Z3445⟩,⟨(R (R (R Z564 u79 79) u91 91) u107 107),Z1490,Z2692,Z3745⟩,⟨(R u48 (R u15 Z784 15) 48),(R u98 Z1735 98),Z2897,Z3914⟩,⟨Z1064,Z2011,(R u63 Z3137 63),Z1064⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R Z1285 u81 81) u91 91),(R u109 Z2361 109),Z3496⟩,⟨Z617,Z1514,(R (R Z2748 u119 119) u125 125),Z3799⟩,⟨(R (R Z827 u79 79) u112 112),(R u34 Z1811 34),(R (R Z2959 u123 123) u125 125),Z3956⟩,⟨(R u18 Z1095 18),Z2064,Z3222,(R u18 Z1095 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
