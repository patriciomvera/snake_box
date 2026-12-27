import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s1305694 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 15435874339) (lf 155655) (lf 155655)) (lf 96218878664843) (lf 120410953375891) (lf 16980484317)) (node (node (lf 43433863553039) (lf 131955220676686) (lf 43433863553039) (lf 43433863553039)) (lf 1089973376418857106) (lf 1810525) (lf 3440943)) (node (lf 10671546515) (lf 1630279) (lf 127008761233574) (lf 3391851)) (node (lf 86441664234464075638292494) (lf 14832771277) (lf 65428794531923) (lf 9664659472))) (node (node (node (lf 4765048839) (lf 117659421818926) (lf 4765048839) (lf 4765048839)) (lf 15906218155) (lf 16443482325) (lf 3162371)) (node (node (lf 113811198828687) (lf 128657491050586) (lf 113811198828687) (lf 113811198828687)) (lf 11584834534455804051498) (lf 9298154428528259072156) (lf 3522875)) (node (lf 17044376608779) (lf 127007486173319) (lf 1630362445917274154) (lf 3359091)) (node (lf 18143888220177) (lf 12322848423588720590862) (lf 66528306159701) (lf 16107044888))) (node (node (node (lf 5033287691) (lf 15369453626) (lf 5033287691) (lf 5033287691)) (lf 97318524510375) (lf 119311441748119) (lf 3522833)) (node (node (lf 114910844559503) (lf 16913309820) (lf 114910844559503) (lf 114910844559503)) (lf 16980091067) (lf 63229100089443) (lf 3440975)) (node (lf 102814874558603) (lf 14027399305) (lf 110016824881924623227781164) (lf 3187075)) (node (lf 1466531) (lf 62127843385361) (lf 7986896999) (lf 133051376877596))) (node (node (node (lf 95117487743115) (lf 15704342595) (lf 95117487743115) (lf 95117487743115)) (lf 11879702701) (lf 1794139) (lf 3260709)) (node (lf 12013723795) (lf 811075) (lf 65427989127267) (lf 3473755)) (node (lf 51129237069837) (lf 129207314800843) (lf 70926084186161) (lf 9663873040)) (node (lf 3288670247) (lf 1728595) (lf 1990891) (lf 131951999451166)))) (node (node (node (node (lf 1335431) (lf 16107044899) (lf 1335431) (lf 1335431)) (lf 129204227498123) (lf 8929206032956583854226) (lf 1139544861982818492)) (node (node (lf 113809185431691) (lf 119861129461846) (lf 113809185431691) (lf 113809185431691)) (lf 11363716799950764785684) (lf 68725718605853) (lf 3162419)) (node (lf 118208171532423) (lf 47834057990151) (lf 62129454243881) (lf 3539307)) (node (lf 86441664369572064459407374) (lf 14832738445) (lf 63228563054643) (lf 286744))) (node (node (node (lf 11208351879) (lf 126455514972206) (lf 11208351879) (lf 11208351879)) (lf 12684992653) (lf 52232775721043) (lf 3293443)) (node (node (lf 7600842271574581174410) (lf 138553095848026) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 12685107371) (lf 6376054863) (lf 3178821)) (node (lf 32437539397643) (lf 8486466154191170060422) (lf 15772442827) (lf 3506547)) (node (lf 10805829777) (lf 114912858267791) (lf 64329148440629) (lf 86871887822876))) (node (node (node (lf 9597722763) (lf 133053390143546) (lf 9597722763) (lf 9597722763)) (lf 96768768688294) (lf 972895731106496662) (lf 3490073)) (node (node (lf 7674638256168252833928) (lf 15436021862) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 1135011022429847708) (lf 8634112179769926238370) (lf 3162451)) (node (lf 120407194820755) (lf 1663051) (lf 130307900154029) (lf 3416479)) (node (lf 1417379) (lf 132505178595529) (lf 70926621122649) (lf 10940039198))) (node (node (node (lf 918820095555379338) (lf 16241279043) (lf 918820095555379338) (lf 918820095555379338)) (lf 11879686289) (lf 12765570287955625000986) (lf 3211559)) (node (lf 14161436819) (lf 1859779) (lf 13208400238713586335814) (lf 3514795)) (node (lf 121508719730843) (lf 8634058123378647646346) (lf 13577380161132188991536) (lf 10939924496)) (node (lf 10920940892388331929608) (lf 63228026216531) (lf 1925307) (lf 11677319203)))) (node (node (node (node (lf 1597579) (lf 983075) (lf 1597579) (lf 1597579)) (lf 8633913991695749628042) (lf 7852466261) (lf 974943)) (node (node (lf 113810124972175) (lf 128657222615126) (lf 113810124972175) (lf 113810124972175)) (lf 12013854871) (lf 14832853197) (lf 3375413)) (node (lf 13745439023113) (lf 98531217821735768159698950) (lf 66528037642281) (lf 3342701)) (node (lf 87971601793174) (lf 44535523139599) (lf 13651122102529593851954) (lf 548888))) (node (node (node (lf 13356032135) (lf 11677925422) (lf 13356032135) (lf 13356032135)) (lf 1433647) (lf 48934106488855) (lf 3449251)) (node (node (lf 44533509398543) (lf 15705350250) (lf 44533509398543) (lf 44533509398543)) (lf 33539064504349) (lf 14832836769) (lf 3342661)) (node (lf 50031738707987) (lf 5436416009) (lf 68727060930667) (lf 3252619)) (node (lf 1319069) (lf 114363102478478) (lf 112434676557187076642734132) (lf 13087506460))) (node (node (node (lf 13624270987) (lf 13826023502) (lf 13624270987) (lf 13624270987)) (lf 1450033) (lf 1777753) (lf 3359007)) (node (node (lf 3422740499) (lf 15704457322) (lf 3422740499) (lf 3422740499)) (lf 1432179320012783646) (lf 860261) (lf 3359063)) (node (lf 120409073868939) (lf 50033081278475) (lf 139104127393965) (lf 3359103)) (node (lf 56628003282983) (lf 16174948557) (lf 13872528070710259515480) (lf 13087522846))) (node (node (node (lf 17043571204107) (lf 16912449603) (lf 17043571204107) (lf 17043571204107)) (lf 1466419) (lf 14832853203) (lf 3424553)) (node (lf 10470203538) (lf 1745091) (lf 128108608643271) (lf 3342691)) (node (lf 8117414157133615939732) (lf 6241755211) (lf 132507057660081) (lf 113259361976336)) (node (lf 58827831877675) (lf 102158438002440724053245970) (lf 70926889558109) (lf 1597603)))) (node (node (node (node (lf 1105927) (lf 102266258800686) (lf 1105927) (lf 1105927)) (lf 7315365933) (lf 16443416787) (lf 8658067577)) (node (node (lf 113811198697611) (lf 138552827412566) (lf 113811198697611) (lf 113811198697611)) (lf 34638710399019) (lf 14832803997) (lf 3359035)) (node (lf 10330573015638421454868) (lf 127008023060679) (lf 59930565173323) (lf 3441009)) (node (lf 1318945) (lf 12322848423588720623686) (lf 133605898215603) (lf 14630469656))) (node (node (node (lf 40133852274697) (lf 113262180548666) (lf 40133852274697) (lf 40133852274697)) (lf 11142112670088899674150) (lf 103367511405016791359471638) (lf 3383707)) (node (node (lf 82209907429036952849072140) (lf 16242221170) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 68723570860061) (lf 14765719712) (lf 3424585)) (node (lf 102815008792731) (lf 15638012103) (lf 68727060930637) (lf 3449251)) (node (lf 417827) (lf 44535523155985) (lf 138554908639444) (lf 15369207836))) (node (node (node (lf 7453250302387237781643) (lf 14631329882) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 62125695688745) (lf 66526426767385) (lf 3490079)) (node (node (lf 82814444134824463330082835) (lf 138554572243056) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 12617908384) (lf 1908965) (lf 3490135)) (node (lf 8043618172539944263818) (lf 120410416455883) (lf 9298240007367613317292) (lf 3473791)) (node (lf 11745419399) (lf 14027399313) (lf 2072819) (lf 10604027934))) (node (node (node (lf 25839664226311) (lf 13825253454) (lf 25839664226311) (lf 25839664226311)) (lf 11289920812058490978322) (lf 14832853147) (lf 3244331)) (node (lf 47830433718291) (lf 1745101) (lf 127558852821190) (lf 3457383)) (node (lf 1302559) (lf 7315496973) (lf 132506990543024) (lf 126453501706256)) (node (lf 58827831861259) (lf 118211795902611) (lf 14020102025498824900668) (lf 14362632278))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436374118) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 129204361732267) (lf 133605092909203) (lf 16980484285)) (node (node (lf 43432789794827) (lf 133054732320846) (lf 43432789794827) (lf 43432789794827)) (lf 4094074931) (lf 51133398294557) (lf 3457327)) (node (lf 118208171532435) (lf 47834058006599) (lf 1908841) (lf 3441003)) (node (lf 86441664369572614550798358) (lf 15906513101) (lf 64329148555347) (lf 138548129792016))) (node (node (node (lf 9597689991) (lf 119858445107246) (lf 9597689991) (lf 9597689991)) (lf 12685025453) (lf 14832803989) (lf 3187075)) (node (node (lf 6420178585566483398790) (lf 131956025983066) (lf 6420178585566483398790) (lf 6420178585566483398790)) (lf 11584834534455804051482) (lf 6376087639) (lf 3309887)) (node (lf 32437673631771) (lf 127008023044231) (lf 1630361895557480490) (lf 3391859)) (node (lf 10805829789) (lf 12322848423038629232654) (lf 66528306159669) (lf 16241279000))) (node (node (node (lf 5033385995) (lf 126456320278586) (lf 5033385995) (lf 5033385995)) (lf 97318524477583) (lf 119311441649815) (lf 3490067)) (node (node (lf 6493974569610265067656) (lf 128658296356966) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 12684992669) (lf 106993846205060452603936802) (lf 3457359)) (node (lf 120407060603019) (lf 15638143177) (lf 139104396091627) (lf 3219847)) (node (lf 1859747) (lf 14027448525) (lf 7986896983) (lf 10469965852))) (node (node (node (lf 95118293049483) (lf 15705071722) (lf 95118293049483) (lf 95118293049483)) (lf 132503030849709) (lf 51133398278219) (lf 3309861)) (node (lf 14161207443) (lf 1630403) (lf 57731273482311) (lf 3490139)) (node (lf 51131384569883) (lf 120410416439435) (lf 70926084153425) (lf 85771570872336)) (node (lf 2751782921) (lf 50033618231379) (lf 1990875) (lf 133051511095326)))) (node (node (node (node (lf 1597575) (lf 16107462768) (lf 1597575) (lf 1597575)) (lf 129204361715851) (lf 1744981) (lf 1056887)) (node (node (lf 87420906365063) (lf 14362124374) (lf 87420906365063) (lf 87420906365063)) (lf 1466535) (lf 68725718556701) (lf 3277107)) (node (lf 14429708439) (lf 56630151012359) (lf 66527500755017) (lf 3178861)) (node (lf 88521357615247) (lf 15906480269) (lf 13651122103080490647634) (lf 1335320))) (node (node (node (lf 13355835527) (lf 128654538260526) (lf 13355835527) (lf 13355835527)) (lf 15906349229) (lf 48934106587207) (lf 3326211)) (node (node (lf 7600842271574581174406) (lf 15435874405) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12550824091) (lf 6376054815) (lf 3195205)) (node (lf 50031738724379) (lf 1646665) (lf 15772442795) (lf 3539315)) (node (lf 1319071) (lf 113813078204559) (lf 68727597867093) (lf 10940022812))) (node (node (node (lf 10403029131) (lf 12483231802) (lf 10403029131) (lf 10403029131)) (lf 96768768688270) (lf 118761685926038) (lf 3522841)) (node (node (lf 1204243) (lf 138553901154406) (lf 1204243) (lf 1204243)) (lf 4228341807) (lf 8929260084949279064226) (lf 3277139)) (node (lf 102815008776331) (lf 50033081294923) (lf 139104396091597) (lf 3441021)) (node (lf 1876141) (lf 16174948559) (lf 66528306077785) (lf 95668115193886))) (node (node (node (lf 918828891648401546) (lf 16241942642) (lf 918828891648401546) (lf 918828891648401546)) (lf 16174686381) (lf 12765570287955624935450) (lf 3309863)) (node (lf 15944596496403) (lf 11953940565911115726914) (lf 13208400238713586335782) (lf 3162467)) (node (lf 121508719730829) (lf 8634058124478159274122) (lf 13577380161132188794928) (lf 95667175669776)) (node (lf 1400875) (lf 50033618214931) (lf 1794235) (lf 11678277678)))) (node (node (node (node (lf 1335443) (lf 1335416) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 7852499029) (lf 974911)) (node (node (lf 113811198713999) (lf 131955757547606) (lf 113811198713999) (lf 113811198713999)) (lf 11946737814) (lf 16980353243) (lf 3391797)) (node (lf 48929945346069) (lf 118211393167559) (lf 132506789404873) (lf 3285391)) (node (lf 87971601793166) (lf 44535523106831) (lf 16309313747) (lf 1597464))) (node (node (node (lf 7305658333200028598407) (lf 138550143057966) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 26941189349415) (lf 52232641470535) (lf 3482023)) (node (node (lf 44531361882121) (lf 16107044965) (lf 44531361882121) (lf 44531361882121)) (lf 68723570860085) (lf 14832771233) (lf 3211591)) (node (lf 50031738707979) (lf 99135754527527676485877768) (lf 62129722712141) (lf 3375481)) (node (lf 1319057) (lf 114363102445710) (lf 139104664576213) (lf 113260167282716))) (node (node (node (lf 11476885643) (lf 14362001475) (lf 11476885643) (lf 11476885643)) (lf 26941189365777) (lf 66526426882133) (lf 3408159)) (node (node (lf 5570224147) (lf 138554169589866) (lf 5570224147) (lf 5570224147)) (lf 1548465) (lf 893029) (lf 3408215)) (node (lf 6862900449933387776138) (lf 58829174300683) (lf 9298240007368016167116) (lf 3383707)) (node (lf 56628003266567) (lf 14027432081) (lf 13872496543863466164312) (lf 113260301500446))) (node (node (node (lf 25839664226315) (lf 16913031292) (lf 25839664226315) (lf 25839664226315)) (lf 63225878454323) (lf 121510733439131) (lf 3522857)) (node (lf 14228299922) (lf 1679561) (lf 128108608643239) (lf 3359079)) (node (lf 8117414157133615939724) (lf 7315497035) (lf 132506789224625) (lf 117657408552976)) (node (lf 32438747488267) (lf 102158438020455122562727954) (lf 68727329235005) (lf 13825064995)))) (node (node (node (node (lf 4764803079) (lf 11677491246) (lf 4764803079) (lf 4764803079)) (lf 11879686315) (lf 14832836821) (lf 8658067569)) (node (node (lf 96217938911367) (lf 14630559834) (lf 96217938911367) (lf 96217938911367)) (lf 33539064487963) (lf 16980353229) (lf 3391803)) (node (lf 10330573015638421454856) (lf 118210990497927) (lf 59930564976683) (lf 3457393)) (node (lf 18144022470681) (lf 100948774286038799349235726) (lf 1099011914909499570) (lf 1875992))) (node (node (node (lf 13422895238) (lf 117660227125306) (lf 13422895238) (lf 13422895238)) (lf 11142112670088899674126) (lf 103367511432038939215052822) (lf 3391755)) (node (node (lf 82209907429036952849072136) (lf 983141) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 68723570810909) (lf 14765654176) (lf 3342667)) (node (lf 120407194837147) (lf 13490512009) (lf 68727060930605) (lf 3473785)) (node (lf 811043) (lf 44535523123217) (lf 8121147507) (lf 126454307012636))) (node (node (node (lf 15944059559947) (lf 1876163) (lf 15944059559947) (lf 15944059559947)) (lf 62125695688721) (lf 14564384981) (lf 3522847)) (node (node (lf 10134659219) (lf 16241328242) (lf 10134659219) (lf 10134659219)) (lf 581699) (lf 1941733) (lf 3359067)) (node (lf 8043618171440365453450) (lf 129206509478091) (lf 1974385) (lf 3506559)) (node (lf 15503581351) (lf 132505178546321) (lf 2072811) (lf 15369224222))) (node (node (node (lf 43431850270727) (lf 15369617486) (lf 43431850270727) (lf 43431850270727)) (lf 12550824083) (lf 14698569931) (lf 3309867)) (node (lf 17044108140551) (lf 1876173) (lf 127558852821158) (lf 3506535)) (node (lf 17044242358287) (lf 14027432139) (lf 132506722107568) (lf 128652524994576)) (node (lf 90067113590792198824411146) (lf 133605361361107) (lf 14020102025498824769596) (lf 14630469667))))) (node (node (node (node (node (lf 1138823) (lf 15704342563) (lf 1138823) (lf 1138823)) (lf 102815948431499) (lf 8043744303020015894674) (lf 16980353213)) (node (node (lf 43433863667727) (lf 13825409102) (lf 43433863667727) (lf 43433863667727)) (lf 7852171315) (lf 68725718605901) (lf 3506479)) (node (lf 14429642899) (lf 56630687899719) (lf 66528037642343) (lf 3457387)) (node (lf 86441664369572614550798350) (lf 14027432077) (lf 64329148424243) (lf 10469212184))) (node (node (node (lf 13355786375) (lf 11677769774) (lf 13355786375) (lf 13355786375)) (lf 11879686285) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 7600770206283894702214) (lf 133055537627226) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 11584834534455803985946) (lf 6376087631) (lf 3350935)) (node (lf 50029859676187) (lf 7896134315035445444742) (lf 15906726115) (lf 3424627)) (node (lf 10805829789) (lf 114912858300615) (lf 68727329415253) (lf 983064))) (node (node (node (lf 5033517067) (lf 128655343566906) (lf 5033517067) (lf 5033517067)) (lf 96218744414351) (lf 118211661586583) (lf 3375385)) (node (node (lf 7674566190327676371080) (lf 131956831289446) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 16980091053) (lf 106994141352965631956762658) (lf 3490127)) (node (lf 120409073885339) (lf 14564270217) (lf 132507057873101) (lf 3375485)) (node (lf 368681) (lf 132505178595533) (lf 7986798679) (lf 138548935098396))) (node (node (node (lf 112711552868493) (lf 16107044931) (lf 112711552868493) (lf 112711552868493)) (lf 11879702673) (lf 51133398212635) (lf 3326245)) (node (lf 12013756563) (lf 1663171) (lf 57731273482279) (lf 3539291)) (node (lf 85837127663781805736280084) (lf 129206509461643) (lf 70926084153393) (lf 86871082516496)) (node (lf 7046766631) (lf 63227757764691) (lf 1990843) (lf 10604183582)))) (node (node (node (node (lf 1204363) (lf 16241279011) (lf 1204363) (lf 1204363)) (lf 6862972516324592599178) (lf 7852433491) (lf 1056863)) (node (node (lf 96216999387271) (lf 15369683030) (lf 96216999387271) (lf 96216999387271)) (lf 1466519) (lf 68725718491165) (lf 3309875)) (node (lf 14429642887) (lf 98530627489893313900199942) (lf 66527500754985) (lf 3260781)) (node (lf 88521357582479) (lf 8707854109071898132620) (lf 13651122103080490647602) (lf 11677319192))) (node (node (node (lf 11208417415) (lf 131953073193006) (lf 11208417415) (lf 11208417415)) (lf 15906218125) (lf 48934106587159) (lf 3350935)) (node (node (lf 7600842271574514024582) (lf 15436914790) (lf 7600842271574514024582) (lf 7600842271574514024582)) (lf 846779546229620890) (lf 6375989279) (lf 3260741)) (node (lf 50029859659787) (lf 7047028807) (lf 1062978719843958954) (lf 3178869)) (node (lf 10805813393) (lf 114363102478534) (lf 68727597867061) (lf 95667980976156))) (node (node (node (lf 10403045515) (lf 138550948364346) (lf 10403045515) (lf 10403045515)) (lf 96768768655502) (lf 118761685827734) (lf 3391773)) (node (node (lf 3422724115) (lf 131957099724906) (lf 3422724115) (lf 3422724115)) (lf 4228341791) (lf 8929278099347788546210) (lf 3293523)) (node (lf 120407194820747) (lf 58829979623499) (lf 139104396091565) (lf 3473789)) (node (lf 15302230178) (lf 14027448465) (lf 113643749955258445950943320) (lf 102265185058846))) (node (node (node (lf 918828892453707914) (lf 983107) (lf 918828892453707914) (lf 918828892453707914)) (lf 16174686353) (lf 12765570287405265141786) (lf 3326247)) (node (lf 29139004497941) (lf 1646787) (lf 13208400238713586106406) (lf 3260771)) (node (lf 6936696433977169445004) (lf 1679437) (lf 13577380161131920359472) (lf 102264245534736)) (node (lf 32438747504683) (lf 63228026183699) (lf 1135040162709586106) (lf 12482723875)))) (node (node (node (node (lf 1597587) (lf 16912449571) (lf 1597587) (lf 1597587)) (lf 7315234859) (lf 14564368595) (lf 778303)) (node (node (lf 96217938911371) (lf 133055269191766) (lf 96217938911371) (lf 96217938911371)) (lf 1531963) (lf 14832853149) (lf 3506485)) (node (lf 48930482233367) (lf 127007486189767) (lf 128108541542600) (lf 3375473)) (node (lf 87971601760398) (lf 52232104534087) (lf 16309313715) (lf 13825064984))) (node (node (node (lf 13745036271623) (lf 12482797626) (lf 13745036271623) (lf 13745036271623)) (lf 34637770743847) (lf 103367511432038939215151174) (lf 3514795)) (node (node (lf 44533509398537) (lf 16108003440) (lf 44533509398537) (lf 44533509398537)) (lf 33539064438813) (lf 14564335777) (lf 3293511)) (node (lf 87421711769747) (lf 14027399367) (lf 68726792478797) (lf 3408249)) (node (lf 319523) (lf 113813011087502) (lf 138554908754148) (lf 117658213859356))) (node (node (node (lf 13624369291) (lf 14362894422) (lf 13624369291) (lf 13624369291)) (lf 62125695688749) (lf 66526426882073) (lf 3440927)) (node (node (lf 3422773267) (lf 133057014022256) (lf 3422773267) (lf 3422773267)) (lf 1548449) (lf 958565) (lf 3424599)) (node (lf 8043492070650799079562) (lf 58829979607051) (lf 8855504637150434525356) (lf 3408255)) (node (lf 10846892702916925472774) (lf 132505178579089) (lf 13872528070710259417176) (lf 117658348077086))) (node (node (node (lf 43431850270731) (lf 117661569302606) (lf 43431850270731) (lf 43431850270731)) (lf 63225878437907) (lf 14832853195) (lf 3162411)) (node (lf 1237015) (lf 1745097) (lf 128108608413863) (lf 3408231)) (node (lf 8117414155484147122316) (lf 7315529805) (lf 132506990739664) (lf 119856431841296)) (node (lf 58827831894059) (lf 120410953392339) (lf 68726792364093) (lf 13825761358)))) (node (node (node (node (lf 1543626759) (lf 13087653934) (lf 1543626759) (lf 1543626759)) (lf 12684992683) (lf 16443449557) (lf 8658034801)) (node (node (lf 113810124955783) (lf 15369715802) (lf 113810124955783) (lf 113810124955783)) (lf 33539064422427) (lf 14832738461) (lf 3473723)) (node (lf 1269787) (lf 127008023109831) (lf 1630362445917470794) (lf 3482023)) (node (lf 18144022470673) (lf 12322785372643846045710) (lf 2007157) (lf 15435874328))) (node (node (node (lf 1138699) (lf 119859250413626) (lf 1138699) (lf 1138699)) (lf 11142112670088899641358) (lf 103367511432038389123694614) (lf 3457291)) (node (node (lf 97317584773263) (lf 1876088) (lf 97317584773263) (lf 97317584773263)) (lf 12685107373) (lf 14497218720) (lf 3359055)) (node (lf 102814874558611) (lf 14564335817) (lf 62129722466349) (lf 3506553)) (node (lf 1368227) (lf 62127843434513) (lf 8121147495) (lf 128653330300956))) (node (node (node (lf 24740957921293) (lf 15435874371) (lf 24740957921293) (lf 24740957921293)) (lf 62125695672337) (lf 14564384969) (lf 3178789)) (node (node (lf 10403094675) (lf 138554706460786) (lf 10403094675) (lf 10403094675)) (lf 614467) (lf 2007269) (lf 3391835)) (node (lf 33537319477275) (lf 113813212455051) (lf 70926084186217) (lf 3539327)) (node (lf 15503515783) (lf 16174948497) (lf 2072795) (lf 126454441230366))) (node (node (node (lf 25840603766799) (lf 126457662455886) (lf 25840603766799) (lf 25840603766799)) (lf 16308986035) (lf 14698569883) (lf 3359023)) (node (lf 47830836387863) (lf 1876181) (lf 1044962122311188646) (lf 3539303)) (node (lf 34636696870927) (lf 14832738507) (lf 1085497268139327664) (lf 131951059927056)) (node (lf 90068884532266470469812234) (lf 120410819158163) (lf 14020102025498287898684) (lf 14631067738))))) (node (node (node (node (node (lf 1204359) (lf 15704809578) (lf 1204359) (lf 1204359)) (lf 129205167038635) (lf 8929188018558074372242) (lf 139104127525053)) (node (node (lf 87420906365067) (lf 138552290541646) (lf 87420906365067) (lf 87420906365067)) (lf 7852171285) (lf 51133398229021) (lf 3522863)) (node (lf 10671546503) (lf 56630687948871) (lf 62129454243913) (lf 3506539)) (node (lf 86441664369572614550765582) (lf 15906611405) (lf 65428660052019) (lf 10603446296))) (node (node (node (lf 10134610055) (lf 15369355310) (lf 10134610055) (lf 10134610055)) (lf 15906250925) (lf 1761367) (lf 3227907)) (node (node (lf 7600842263877932630150) (lf 14630715482) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 11584834533905444192282) (lf 6376087583) (lf 3547567)) (node (lf 50029725442067) (lf 8486430125394151096454) (lf 15906726091) (lf 3473779)) (node (lf 10805829777) (lf 114912858300559) (lf 68727329415221) (lf 16912449560))) (node (node (node (lf 80396297311661228071944203) (lf 131953878499386) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 792729753094504590) (lf 118761685926086) (lf 3424537)) (node (node (lf 7674638256168252850316) (lf 133056342933606) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 16980091037) (lf 133606435250403) (lf 3539279)) (node (lf 102815008776339) (lf 15638012041) (lf 132507057873069) (lf 3391869)) (node (lf 10773348927599370633250) (lf 14027448521) (lf 66528440393833) (lf 10603487262))) (node (node (node (lf 774704907479523466) (lf 16107724912) (lf 774704907479523466) (lf 774704907479523466)) (lf 16174686383) (lf 12765570287955625001034) (lf 3162407)) (node (lf 14161240211) (lf 1728707) (lf 57731273252903) (lf 3318163)) (node (lf 85837127663781805736280076) (lf 8043708269824413548682) (lf 13577380161132188991568) (lf 9663963152)) (node (lf 7046832169) (lf 63228026200147) (lf 1925339) (lf 138549069316126)))) (node (node (node (node (lf 1335435) (lf 16241680498) (lf 1335435) (lf 1335435)) (lf 8633913990596238000266) (lf 5704933397) (lf 1056831)) (node (node (lf 96217938927759) (lf 126458199326806) (lf 96217938927759) (lf 96217938927759)) (lf 1368215) (lf 14832853205) (lf 3326259)) (node (lf 963857191810515078) (lf 98531217785703672605851654) (lf 66528037642313) (lf 3309933)) (node (lf 720663361889681550) (lf 1695823) (lf 13651122103080490516530) (lf 12482723864))) (node (node (node (lf 13355901063) (lf 133052584837166) (lf 13355901063) (lf 13355901063)) (lf 8707709976289488486540) (lf 52232775721031) (lf 3416479)) (node (node (lf 44531361898509) (lf 15704342629) (lf 44531361898509) (lf 44531361898509)) (lf 1548349) (lf 14832836817) (lf 3293509)) (node (lf 50031738740763) (lf 4899528713) (lf 1941613) (lf 3342709)) (node (lf 10805813393) (lf 936862535504150670) (lf 112434528969722038816768052) (lf 102265050841116))) (node (node (node (lf 11476787339) (lf 13825065027) (lf 11476787339) (lf 11476787339)) (lf 96218677297294) (lf 118211594469526) (lf 3522845)) (node (node (lf 1812127763) (lf 133056611369066) (lf 1812127763) (lf 1812127763)) (lf 4228243487) (lf 827491) (lf 3342675)) (node (lf 120409073901723) (lf 58829979639883) (lf 132507057627309) (lf 3539325)) (node (lf 1368103) (lf 132505178595473) (lf 13872528070710259515496) (lf 10603749406))) (node (node (node (lf 1171471) (lf 1597560) (lf 1171471) (lf 1171471)) (lf 1080961229026328720) (lf 121510733439179) (lf 3375401)) (node (lf 46731190542357) (lf 1679555) (lf 13208400238163494748198) (lf 3309923)) (node (lf 8117288054694580748428) (lf 5436448843) (lf 132507057856721) (lf 13087408144)) (node (lf 58827026571307) (lf 102157552558725185994768402) (lf 2072701) (lf 12483584058)))) (node (node (node (node (lf 873787397950750854) (lf 16912769148) (lf 873787397950750854) (lf 873787397950750854)) (lf 4094042157) (lf 14832804051) (lf 1720445434319323198)) (node (node (lf 113810124955787) (lf 14362280022) (lf 113810124955787) (lf 113810124955787)) (lf 34638710399027) (lf 16980353237) (lf 3522869)) (node (lf 48929945346057) (lf 113812943986823) (lf 131957033566408) (lf 3408241)) (node (lf 87421510402190) (lf 43435743043599) (lf 16309182643) (lf 14362001432))) (node (node (node (lf 22541666230281) (lf 13087752250) (lf 22541666230281) (lf 22541666230281)) (lf 34637770711055) (lf 103367511432038939215151126) (lf 3547567)) (node (node (lf 82209907356971112272592904) (lf 16241279077) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (lf 68723570860077) (lf 14765719760) (lf 3342663)) (node (lf 87421711769739) (lf 14564270279) (lf 68726792478765) (lf 3424633)) (node (lf 352291) (lf 1712209) (lf 134706416615636) (lf 119857237147676))) (node (node (node (lf 13624500363) (lf 14630469699) (lf 13624500363) (lf 13624500363)) (lf 26941189333009) (lf 66526426865689) (lf 3473695)) (node (node (lf 5570453523) (lf 16107110512) (lf 5570453523) (lf 5570453523)) (lf 1450145) (lf 1876195) (lf 3473751)) (node (lf 8043618172539944263826) (lf 99739700883462732043010058) (lf 9298226494919463764140) (lf 3441023)) (node (lf 10847144904496058220550) (lf 16174948553) (lf 13872528070710125199448) (lf 119857371365406))) (node (node (node (lf 17043571204103) (lf 119860592590926) (lf 17043571204103) (lf 17043571204103)) (lf 11289668610479358230546) (lf 121510733373595) (lf 3195179)) (node (lf 17044108140563) (lf 1876169) (lf 127008828350631) (lf 3424615)) (node (lf 8117414157133615890572) (lf 7315628109) (lf 132506990739632) (lf 15369109520)) (node (lf 58827026554891) (lf 133605092925651) (lf 14020102025498824900700) (lf 14362001443)))) (node (node (node (node (lf 2617368583) (lf 113261375242286) (lf 2617368583) (lf 2617368583)) (lf 11611234445) (lf 14564368533) (lf 1729453183732744304)) (node (node (lf 113811198697607) (lf 126458467762266) (lf 113811198697607) (lf 113811198697607)) (lf 32439015923739) (lf 16980353181) (lf 3506491)) (node (lf 17044376608787) (lf 118211393151111) (lf 1630362445917470762) (lf 3539313)) (node (lf 18144022437905) (lf 12322848423588720623630) (lf 68727597867123) (lf 15704342552))) (node (node (node (lf 1006739467) (lf 12483076154) (lf 1006739467) (lf 1006739467)) (lf 11142112669538808283150) (lf 119311441748167) (lf 3457297)) (node (node (lf 114909770817679) (lf 16912449637) (lf 114909770817679) (lf 114909770817679)) (lf 12685107357) (lf 1859683) (lf 3408207)) (node (lf 120407060603027) (lf 15638077641) (lf 110016382146554406048989228) (lf 3539321)) (node (lf 1400995) (lf 62127843418129) (lf 8121147479) (lf 131951865233436))) (node (node (node (lf 42333143965709) (lf 15436636262) (lf 42333143965709) (lf 42333143965709)) (lf 62125695639569) (lf 119311374647496) (lf 3195173)) (node (node (lf 10403111059) (lf 16912449656) (lf 10403111059) (lf 10403111059)) (lf 680003) (lf 1892455) (lf 3440987)) (node (lf 33537051025421) (lf 120410282221707) (lf 70926084186193) (lf 3309953)) (node (lf 1035923583015338118) (lf 8855378520966094717072) (lf 2072763) (lf 128653464518686))) (node (node (node (lf 43432789811215) (lf 128656685744206) (lf 43432789811215) (lf 43432789811215)) (lf 16308920467) (lf 990912328639266970) (lf 3408175)) (node (lf 47830433718279) (lf 1026937276964864194) (lf 127558852591782) (lf 3359083)) (node (lf 86440483642843358226989070) (lf 15906480331) (lf 1990771) (lf 133050571571216)) (node (lf 102816082665643) (lf 133605361377491) (lf 16980549853) (lf 1876131))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13a2470c3ff088d 0x13aa471c2db05c2 0xbfa472c1b50376 0x16f427448e7867a) (w 0x23ae03e823a91d3 0x1942476c7530de5 0x13c05148ef8ea6 0x173c319873a91e3)) (q (w 0x1ce432a48f38df2 0x1ce439b48f58dee 0x1cdc39c871891ef 0x13e247dc56d11f3) (w 0x1d4c33e48fd898e 0x23be47787328cfb 0x23fe28285bd0b99 0x240631c87510c2d))) (q (q (w 0x1742481c7530e65 0x1d42482c6310e6e 0x23b439949078ea6 0x141447f84e91213) (w 0x1d4c34c490b8b7a 0x243e31986f8921b 0x244e39d891189de 0x185c483c9070e65)) (q (w 0x245e47984ea922b 0x239a48cc0270765 0x24761d9891b86f6 0x1d4448fc7530e29) (w 0x24861ae82fe8ea3 0x196a491c6350e79 0x19f438a49258c6e 0x185a494c239124f)))) (q (q (q (w 0x18dc3ae492b8eb6 0x195a32dc65b0c2e 0xa4a496c6830e3a 0x16fc447492f839e) (w 0x171444b49318b7a 0x612498c9311192 0x16fc4104933825e 0x24741da49359062)) (q (w 0x24de0fa823a923b 0x1a2249cc7cb0f9a 0x71c13c865d0e82 0x24ee08581968d13) (w 0x24f619c84f50a29 0x17e249fc35d0759 0x250630c85ad0566 0x250e2bd83830aed))) (q (q (w 0x251612c85110ad1 0x251e19a833d0899 0x159c379c91f0de5 0x1864298850509da) (w 0x23e42b449498b7a 0x14c4282894b8baa 0x253e2de8619129b 0x6524a8c92d0309)) (q (w 0x150c2ba49538356 0x25560ed84fa8a87 0x5a4abc3cb0979 0x1d124acc8550ff2) (w 0x1c74361495b8c72 0x257e1eb84bc92bb 0x1a14362c6e90d89 0x258e4ad865092c3))))) (q (q (q (q (w 0x1b6a4b2c4a30fad 0x18d434f46db8ea6 0x25a63a4869a92cf 0x259c371496b8ca6) (w 0x21643fe801692cf 0x25b636d87448ffb 0x25be45484a31131 0x25c640b8873002d)) (q (w 0x1fbe41b87ef002d 0xbac4b9c62d0d61 0xf1c17f49758cca 0x12f424d849712ef) (w 0xc741d649798972 0x25de248897692f7 0xbfa3abc7570c2d 0xb624bec49b092e))) (q (q (w 0x76c124497f844e 0x208c05088769303 0x129425488889307 0x1ff404b8876930b) (w 0x26263198682930f 0x19f43a2498b847a 0x5640068156931b 0x5661e182fe82af)) (q (w 0x263e3f384ab1131 0x26463e984ab10e9 0x264425684a90fa9 0x2234251889c9323) (w 0x1ffe3ff80169327 0x248c2e8499585fe 0x1b5639c86d49247 0x266621d89978caa)))) (q (q (q (w 0x1ccc368c7530da1 0x237a4cdc5d10876 0x19424cec8990b7e 0x1c743ac4651923e) (w 0x1a0e30b8683133f 0x18dc34349a1847a 0x248e49186d88d0f 0x92a4d1c6d50d81)) (q (w 0x98416c49a58402 0x1d1a4d4c2c5134f 0x18d432c49ab8e92 0x20cc13081cc935b) (w 0x1a124d7c8c1102e 0x18d632c823d0c6a 0x1fe644687f90399 0x7324d8c6a905d5))) (q (q (w 0xb6240bc8c1102e 0x16fc42549b3858a 0x16fc3f249b59076 0x18b433249b78faa) (w 0x1004225462d838e 0x6f40e082928ccb 0x52c0a387fc9373 0xb9c22749bb829e)) (q (w 0x2840cb49bd85c6 0x27064ad86bc937f 0x1b724e1c7530d79 0x271e36989c58e92) (w 0x18643f349c988d2 0x273618e83b29397 0x25f24e7c3e908d1 0xf2c1eb885110f6)))))) (q (q (q (q (q (w 0x235c133883093a3 0x23624e9c61b0c32 0x195a4eac83304ce 0x27661d089d792ba) (w 0x10ec276890f0dad 0x277613582d893b7 0x12ac41049df858a 0x14405149e18f96)) (q (w 0xca24f1c3b3075a 0x12ac44649e585c6 0xdf417f49e78fb6 0x27a625d83ad05ca) (w 0x27a24f5c999030d 0x55c02c49ed8786 0x20624f7c37d0922 0x1f324f8c7cb059a))) (q (q (w 0x27c64f882cf0596 0x27ce45e85bf1119 0x27d640f84ad0f95 0x22224b2c9650fa9) (w 0x25964b284ab094e 0x21524fbc1db09fd 0x93a4fcc7d10956 0xba428049fb83b6)) (q (w 0x88412449fd85c6 0x27fe1e582630af2 0x28063f284a7114d 0x2212501c50509d9) (w 0x225a502c7e5095a 0x5a503c7e50956 0x5a3f5c7eb103a 0x5a4dcc9bd1372)))) (q (q (q (w 0x1f7a3fac8510fea 0x14b2504c7e30982 0x15261ad82030a92 0x77a505c3f90895) (w 0xcfc28a41df837a 0x2252506c5790aee 0x1eea507c5c50b82 0x284642187dd0246)) (q (w 0x19643adc6e90eb5 0x284e32d81868cb3 0x285619e83430af5 0x156238dc6330e35) (w 0x1bfa2acc4db0706 0x28663998a178ea6 0x159c50dc8f90ba9 0x287e19083b2943b))) (q (q (w 0x288615c81f50549 0x1bfa392c7390e49 0x288e2b486ff923e 0x147a3a9c7530e41) (w 0x285c3a24a258dfe 0x28a63a98714944f 0x1752390c95b0e41 0x1bfc290495b8e66)) (q (w 0x18c43a54a2b8ad6 0x155a39bc7370bf6 0x141450e4a2d89b6 0x1cd2517c60d0a62) (w 0x28ce2fb8a319356 0x197451ac7410c41 0x7dc51bc1c70006 0x2443b641ef83de))))) (q (q (q (q (w 0x1f9251cc8390f9a 0x1d243914a3b8b3e 0x28fe3a98732947b 0x7d411f4a418b1a) (w 0x1c8c3a486f49487 0x28ee51d87e68e47 0x188631186210005 0x1d2a311c33513c9)) (q (w 0x26ac38b4905920a 0xec2523c5fd148b 0xd8c311c3b50c46 0x292e10d820e9493) (w 0x1a6c526c7490cfd 0x212c0fa8830949f 0x294e1e482fe94a3 0x1eda31bc6370d41))) (q (q (w 0x135c26546a18572 0x24343a244cb8386 0x295e04e819494ab 0x1af252cc5050ba9) (w 0x286c2b6491f923e 0x14c027819294b7 0x297e20e85b694bb 0x1a74530c71d0e09)) (q (w 0x874111824a94c7 0x299e0fa852094cb 0x29a62908a630549 0x147a535c7490e01) (w 0x15ea531c2a514c6 0xf241d94a6d85ae 0x15562b8855494df 0x8ea150c6370541)))) (q (q (q (w 0x29343804927924e 0x1854291823b149b 0x29ce297857494e3 0x642364c7410d91) (w 0x167c4434a758356 0x25de247897694ef 0x12da53cc4b9097a 0x2843f54a7b8796)) (q (w 0x140c2ea4a7d813a 0x2a061a280c894ff 0x2962541c2510ad5 0x17f252cc6110c1a) (w 0x116c17f4a858a62 0x2a1e227844b0626 0x2a2622e83130899 0x1bdc291839509dd))) (q (q (w 0x1a0431786310e02 0x13040fa823f0cfe 0x15aa318c6150c22 0x1ce437b47018a62) (w 0x2a2e18e83b48def 0x113a546c49105fd 0xbfa547c02d0062 0x251c2258a918836)) (q (w 0x13042774a938702 0x2a5e05083b0952b 0x1af254cc3130759 0x14542ba46bd9206) (w 0x116c22e82fe9207 0x2a7618f844e9537 0x11341bd833505fd 0x2a6c2244a9f896e))))))) (q (q (q (q (q (q (w 0x2a8613882928893 0x11261be846f0891 0x1132551ca3f0b1d 0x24242754aa59536) (w 0x105c17f4aa794b2 0x8e4272851e9553 0x1c5433f87050ad2 0x1a7431c862f0c66)) (q (w 0x14c415286990d36 0x7d430a860d0572 0x18ce2478a8c8c5f 0x298a31cc4550ba1) (w 0x1bcc27646998c2a 0x1a6e308860d0ada 0x562531c4e50ad1 0x249c2b54159878e))) (q (q (w 0x29f4298825b03ea 0x21cc431883700de 0x17742f385eb076a 0xf341e5876f10ce) (w 0x5417183ad076e 0x2aae30a860d0022 0x14c411d898d0bf9 0x2ab630a860d03ea)) (q (w 0x2abe1e68091075d 0x25fe2ac822b12fd 0xeb2558c0a10769 0x42c4de4ab38796) (w 0x21642518ab590aa 0x1ff42518958956f 0x2aee0ef82929573 0x2af6080819101ca)))) (q (q (q (w 0x1e2e3c9878b002d 0x2afe43d84a51139 0xbac0018a350d51 0x3ac01c80350d53) (w 0x68408c811b01de 0xb0415f84a0946b 0x112c20b84b89583 0x1ff425287f49587)) (q (w 0x2b1e1eb82fe958b 0x1a62564c10b0321 0x12943cc4acb83ea 0xe0425c4acd8f2a) (w 0xbe422f8acf897a 0x128c43a4ad185e6 0x254a569c98510ee 0x21ea56ac19301be))) (q (q (w 0x64256bc88d0952 0x2b6e0a48ad98202 0x2b763fa84a912b1 0x13aa4bac975038d) (w 0xcf425c4adf8a12 0x12a44484ae18976 0x12a43b84ae390fe 0x41c3fa4ae58ee6)) (q (w 0x207c254882095cf 0x224c254888095d3 0x20ec251883c95d7 0x222409587b495db) (w 0xb945558ab695df 0x208425188229557 0x1e5c2518798956f 0x2bce24485fc95e3))))) (q (q (q (q (w 0x228a57ac60d0a62 0x64a57bc8930946 0x132257cc0870352 0xcdc19244c989ae) (w 0x2bf61b083ac95f7 0x2bfe25580fd0305 0x194a580c4f70995 0xf4c25d4b038e92)) (q (w 0x241c2e84b058366 0x16ec2cf89078c2e 0x2c264e28754960f 0x46a585c61708ce) (w 0xd443544b0d806e 0x25ac15243518696 0xf7a587c12315fe 0xbd425b84b9035e))) (q (q (w 0xe1c2ab4b1185f2 0x2c4e298851c8aaf 0x96012833b0075 0xcee09782cd0305) (w 0xcec36ecb030db9 0x1aa2581c12f08d6 0x2b1a1f1c3eb07c6 0x49423543eb87a2)) (q (w 0x89c2ab4ac7869e 0x1b8258ac57b0aea 0x119c382c7050e3a 0x14b258bc34f0a46) (w 0xcf448d82ff0706 0x179c2f084089633 0xb3409181829637 0x1d840ce8784963b)))) (q (q (q (w 0x31c011803a963f 0xc7422740238192 0xecc01489e29643 0x15402683b09647) (w 0x185c32c8184964b 0x162c37487288cb3 0x265c0c34b278dc6 0x26640c14b29886e)) (q (w 0x185c3ad86d89333 0x2cae3aa86168eb7 0x1d563a387490ea9 0x2cbe2fb8b2d8c2e) (w 0x1be2358c6b105d5 0x23a437cc617133e 0x17524cfc82d0a0a 0x2cc628288e91212))) (q (q (w 0x2cce2b386f309d1 0x17f236cc6e90db1 0x1d7259ac6170eaa 0x185c1538b378c6e) (w 0x2cee52a85fc9673 0x2cf647f88f90acd 0x2cfe414882d0a0a 0x159a5a0c2b90f59)) (q (w 0x4342254b43876e 0xec401583ac968b 0x2d261db84b6968f 0x1d5630b87550bf1) (w 0x2d1a5a5c2b90545 0x1d1c2fe4b4d8796 0xc9c22347478e92 0x11442234b4f968a)))))) (q (q (q (q (q (w 0xeb45a3832896a3 0x2d4e0d589f08653 0x27c248ac91511fd 0xe0c25b4b5584fa) (w 0x6ac3e54b57870e 0x1d463a8861696b3 0x10da5adc50511d1 0x29142fb4b5d8daa)) (q (w 0xc41924b5f8ace 0x13e25b0c4f909f6 0x35c2344b638a2e 0x2d9e09782a696cb) (w 0xca25b4c5d91065 0x6ac25e4b6b86b6 0x2dbe0d584b896db 0x1daa5b8cb6d0702))) (q (q (w 0xedc1de84bb035e 0x2dd603f87ca96e7 0xbaa5bbc12f08d5 0x25cc33646af8d5e) (w 0x1ba4371497385d6 0x2cde59b86168dc7 0x267a48ac9151059 0x24524cfc8290b7a)) (q (w 0x1e3248ac8290b7a 0x2dee48a8b7988aa 0x2d3a5bec3cb1205 0x2dfe40e8ae908b6) (w 0xa8a5c0c1070329 0x2d6c4164b83966e 0xedc2b64b859052 0x2c242344b8784a2)))) (q (q (q (w 0x106c25e4b098c2e 0xc1c1cc4b898976 0x2e3618e84469717 0x2d525c7c0290525) (w 0x1fc0c24b9196e2 0xe825cac1251727 0x1c7422686c30602 0x185c509875901ea)) (q (w 0x27640c246c380fe 0x1fc3b54b9780fe 0x132e17484ca9733 0x1322580c2e31601) (w 0x70414044c98386 0x101617384048503 0x13322dbc4dd0b6d 0xb8c19244cd8386))) (q (q (w 0x10261738408864b 0x83a106c1bf0419 0xb941b3420f837e 0x101e173840686cf) (w 0xc9a49ec4d91279 0x13742da432785c6 0x16e626e85b88b6b 0xda2108c1bf0421)) (q (w 0xb941b5436985ca 0x246e172891a86d7 0x154a28bc4d90a2d 0x136428a455389b6) (w 0x29f604b8a7c8a2b 0x292a26ec4dd14bd 0xb8c57d4a4b837e 0x2bee1738b1a94bf))))) (q (q (q (q (w 0xc4247fc61d11fd 0xb741ab431185b6 0x7f60db81fc86af 0x16ba2d8c4d50b61) (w 0x6e413c45af89aa 0x9de0dc827684f3 0x15020eac1b503a9 0x134c29f454189a6)) (q (w 0xfce16f83f28a7f 0xfc21f7c2df07dd 0x6dc0fd43f185be 0x75e0da81d683f7) (w 0xc32187c2db061d 0x6ec262430d85b6 0x130e0dd84c2898b 0xcea2aac4db0aa9))) (q (q (w 0x18744a2433b894e 0x242e30e890a928b 0x2a4a344c1b90d11 0x12645884a93937a) (w 0x24e64f889389623 0x2a1a4f7c49d13dd 0x18445174a87937a 0x7be0db81ee945f)) (q (w 0x2c3a1a8c2dd06a1 0xb942244b0f859a 0xb7e16f83e28893 0x27b21f1c4ad172d) (w 0x67c19d49ed85e6 0x18a631480029637 0xa315c62b0005 0x189c00146258c4a)))) (q (q (q (w 0x189e31e80468007 0x362023c63b008d 0x19740e340d98c86 0x18f632f81c68c77) (w 0x71a321c661038d 0x19c40f441c78cc6 0x197e33781e88cbb 0xa220f4c67303d1)) (q (w 0x1a4414446618d26 0x19be34a82888cc7 0xb42144c6970511 0x1aac17542d18d46) (w 0xbae35682ea8ce3 0x185a199c6b90665 0x1d6430b46738eba 0x187e3af861e8c2f))) (q (q (w 0x11a326c7490c99 0x1d2433040478e92 0x191e39c86468cc3 0xcca32ec7390cb9) (w 0x1c7431f43338e72 0x189e38e86268c7f 0x362324c6e90c91 0x1a9c32040d98dd2)) (q (w 0x192e353864a8c83 0x7a2327c6a70c9d 0x1a9c14441e98d4e 0x1a463a086ea8513) (w 0x19d2333c7410ccd 0x1d0c33b46758e82 0x18963a186248cef 0x19c231ec7430c79)))))))) (q (q (q (q (q (q (q (w 0x1cc400146718e86 0x1a4e38986ec8007 0x190a34ac7130e19 0x1c4c17546438e26) (w 0x1a5e37386b485d7 0x18a2351c6e70d99 0x1b9c35746298dce 0x19b6352866c8d4f)) (q (w 0x18aa347c6a50d1d 0x6f400b462b8d4a 0x70e0e18016837b 0x5a0dfc1bf002d) (w 0x72400b41c18382 0x1a963e480168393 0x5a355c803002d 0x202c00b46ad901e))) (q (q (w 0x1ad63d580168d5f 0x5a35cc813002d 0x1da400b46cd900e 0x2600481cc802f) (w 0x732007c00f0399 0x1fc40e640138026 0x131617084c4839b 0x1312261c2e10985)) (q (w 0x133c26144c5899e 0x1b9e42d87fe8987 0x1332374c2e90991 0xba40e144cd89ae) (w 0x73642d81cc8387 0x1a922aac3830aa9 0x217c35546a58fa2 0x1ab643586ac8d57)))) (q (q (q (w 0x1ad2357c8670d5d 0x21bc35c46b58f62 0x1b3643186cc8d73 0x288200bc76f002d) (w 0x129c58146eb8596 0x1c361c489ee8ddb 0x27b2389c19b161d 0xc041d6471d85f6)) (q (w 0xc840ee85008e63 0x9f613e8b528e73 0x2da23a0c34f1715 0x20ac28285670a62) (w 0x20b441887438bc2 0x1d0c2988a468e93 0x1afa3acc5e11056 0x1d04235875d938a))) (q (q (w 0x20b41e5881f069e 0x178441583b70eb2 0x12f413e8b828eb3 0x1eb409582b90eb2) (w 0x9c4240841b0932 0x141450d47598b8a 0x25d23afc5c50e86 0x16b4285850d0426)) (q (w 0x12142e885d50012 0x474026846b0382 0x10ec07a89530322 0x1b044e286d511ee) (w 0xd3c18387410d7e 0x1d7c41683cb103e 0x12ec22883b704fe 0x20745aa8b530972))))) (q (q (q (q (w 0x1fa440d8825104e 0x171441985e11056 0x1f2c0958afe8ebf 0x1e340d881ab0f5a) (w 0x1d0c1db84bb0332 0xf2c3a0881e8ed3 0x14542bd476f876e 0x240c3d5ca2d044e)) (q (w 0x1da4416876f0f63 0x24ac4ae871b135a 0x20c43ac875f0c2e 0x207441382ff0816) (w 0x20cc2f0882b1046 0x20842e28ab71032 0x4ac5a547599052 0x1da60858b548ebf))) (q (q (w 0x17f4416852f16f9 0x2434595874515ea 0x4ac15c82a312d2 0x209c24084990f5a) (w 0x1f2641488310b7a 0x1f2c38f89251635 0x1dac3c681a50e86 0xedc1e680f1105a)) (q (w 0x12dc25c842514f6 0x178441588310f92 0x38407a82711052 0x116c2258b4f0ed2) (w 0x208c41382ff0eb2 0x20642ec88330b36 0x178440e84c90bca 0x1f2630c88308eb3)))) (q (q (q (w 0x1d662ec88330eb2 0x2dea3f8c5e516a5 0x2adc30b895d0ede 0x20a42de88231042) (w 0x1ffe25b88330c32 0x129c401c10b0f95 0x14c42b387151202 0x2d3c53d882d0a0a)) (q (w 0xedc3f887ff0896 0x12dc25c85bd0c32 0x16cc21088331062 0x20a43ac859d083a) (w 0x208c40e882705fe 0x1d222d9c5e11056 0x185c4ae871b0ede 0x20842e285e11056))) (q (q (w 0x207441382ff07ee 0x2da23a4c3b71052 0x6c43d647598c32 0x20c2403c4890fff) (w 0x1fc43a487598eb2 0x105c41184b70972 0x16cc1fb8ab7082a 0x178c40e882705fe)) (q (w 0x29f401583268b67 0x117c3b48195089e 0x2e4413e8b5504fe 0x178440e84c90b36) (w 0x27c213ec5b305f2 0x39c2f287f10322 0x2dc44f8474981c6 0x2e3c3f547698bca)))))) (q (q (q (q (q (w 0x27c40ca8191009a 0x11042f285970fe2 0xbe413e8749080a 0x70213ec5b30ed2) (w 0x2bfa3a4c00f0012 0x6943c687cb025e 0x1d0c41647698332 0x12ec3a1c3b707a2)) (q (w 0x1eb424e87691017 0x1c6c4d689690ebe 0x2adc30b892b1656 0x203e2de88231042) (w 0x6343e584a71425 0x6641ae83b100de 0x3d407087eb0786 0x112c5a28b4f159e))) (q (q (w 0x127440540e1903a 0x1c6c4b4875f0f5a 0x202e2de86171656 0x6540c880e514f9) (w 0x1f2c1e189e90886 0x202c25284a7103e 0x202e13882f9104e 0x2cac4b4875f0ffd)) (q (w 0x1ffc2538b588fff 0x206440780e11016 0x17642f282711066 0x16cc40e84c90b36) (w 0x16f413e85e11046 0x120425d40e19052 0x1ffe5b887ca8993 0xd241a783af103d)))) (q (q (q (w 0x4bc0c2846d00de 0x4ac3d6480b96b2 0x203e240849d08d2 0x66422f843f1015) (w 0x1d0c40784bb096e 0x24ac38d89ad0dc6 0x178441582f90c2e 0x1d0e1f088310b7a)) (q (w 0x10fc222837d153d 0xf0c53e83b30762 0x129c40f84030f96 0x20643a184a5156e) (w 0x207441880e10bca 0x16cc17c8829104e 0x2aea070c27d1046 0x9f600380e301d2))) (q (q (w 0x16e2070c75901c1 0x16ce2d982f90bb2 0x25d23a1ca3111fd 0x382405c50b0a1a) (w 0x1a8c34640e18b66 0x17ea2d9c27907e2 0x120424e86a39682 0x204e3a8856a901f)) (q (w 0x1a3214ec29d0a41 0x117c25b485b8c52 0x3862f180e090bf 0xe8a4f4c3590651) (w 0x152c48149ed9346 0x286e4eb818493df 0x271c2364a218746 0x1f2c08e8192948f))))) (q (q (q (q (w 0xe7c563846b00de 0x185c495895d0dc6 0x6143e54a9f869e 0x2c0e028836895eb) (w 0x207a587c3b3075a 0x129455b8b4b971a 0x15ec1138a2c96ab 0x298430b4b598aea)) (q (w 0x2da6415882d1626 0x201e3a288070bed 0xfee1fd83f7156d 0xb7c07a8b79086d) (w 0xc0c0378075032a 0xe641cf876b0612 0x27c425e83b707ba 0x208449a8b2b0fe2))) (q (q (w 0x2dee41887e9104a 0x1f2c0d480af0ed5 0x12f40cc86ed02ce 0x3d41cc83a3076e) (w 0x2dec223844b0602 0x17f42988535105a 0x193c4ae86d50e8a 0x1b8436f89c50db6)) (q (w 0xae4095846b0dca 0x106c24c84170f5a 0x2be1a788190902 0x4ac2fe896d08d5) (w 0x13fa5bdc2b90912 0x1bc2818195051e 0xe641cf85670602 0x1c1c53586c50e2e)))) (q (q (q (w 0xac01781948e0f 0x2c4c25f8b6314be 0x207c41389f10e0e 0x2d8a5bec82d0a62) (w 0x12fc1cc8b8b8602 0x209c4958b690d8a 0x2da43f88b7c96d3 0x2dcc588845b126a)) (q (w 0x20b42988b7b0f5a 0x207c057834f1032 0x176441985e31046 0x207441382ff0bca) (w 0x2c462f0882b01c2 0x1e3424480fd0dd9 0x6c40d587ad0f96 0x2e3e4108b7d8332))) (q (q (w 0x1b1c492833b1005 0x112c18080f50732 0x6645c783f7088e 0x2e3e25b84b9076e) (w 0xfc18483030d51 0x59c1cc839f01d6 0x1b84327895d02ca 0x4ac0d0846b0dca)) (q (w 0x6f201fc2b90912 0xa4c026813503ba 0x5ba5c8c9530322 0x2e5e09b81930092) (w 0x2e4408381010385 0xb0c16c4b918b2a 0x7042b980091737 0x2e442cd8b6104fe))))))) (q (q (q (q (q (q (w 0xfa5cec4bb172e 0x2e743d68b7b0a6a 0x12ec1db83dd0ed6 0x209c40e87f113e2) (w 0x3843f4881b104a 0x179440c85d91066 0x178c411881f069e 0xfe41085e11056)) (q (w 0x11ac236848505bd 0x1f2c0c9811d173b 0xc0c037807f00ea 0xe641cf876b0612) (w 0x209425d83b707ba 0x1b145be80758fd2 0xfc595892b138a 0x107441089350f1a))) (q (q (w 0x2e3c22d841f082a 0x207c1a780af1622 0xbfc20585e11056 0x1764419881d104e) (w 0x178c41185e51032 0x115407f8a34807f 0x20c4287878d05be 0xedc1e685670ed6)) (q (w 0x206c41287f1097a 0x24d459540af8fd2 0x1b6c38d8469015e 0x1d143a689ab0c96) (w 0x20b429885fd0e9e 0x2e34410812b0572 0x2be4158355069a 0x13c42cd82711705)))) (q (q (q (w 0x12f45ac89350fe2 0xd2405783cb1566 0x105c5c684210902 0x1eb409588330572) (w 0x2df425e40af8932 0x2dec298882d0796 0x1eb45c68821015e 0x20cc4158499082e)) (q (w 0x2bfc4b185fc815f 0x1e3415c84890256 0x6c40d587ad0f96 0xfdc5c649638332) (w 0x14c44b188211623 0x12e453d87f1105a 0x2be419882b015e 0x3b4288850f12e9))) (q (q (w 0x59c0b2856700ba 0x1d3c3a6864f0e36 0x122409581a10bfa 0xc843f54b838572) (w 0x2e442cd8b6304fe 0x1fc4413881d172e 0x2e3e2f289f101c2 0x1eb45bd834d1705)) (q (w 0xedc1e6876b171e 0x206c41287f10976 0x208c2f288190fd2 0x20b429888310bc6) (w 0x176441985e11056 0xabc24285fc9707 0x97431682d90d62 0x1dac288850f04a2))))) (q (q (q (q (w 0xedc1e685670ad6 0x1fa440d88250976 0x26ac38a894112c6 0x14c45c18b2b1202) (w 0x20cc2f0882b105a 0x208c2f288190bb2 0x256a12ec8310bc6 0x2e0e28184859202)) (q (w 0xf2c25d8b590fe2 0x1e34418893504ba 0x107c20a841d1042 0x2bc228845b0836) (w 0x102c07085e1007e 0x176440e882705fe 0x178c41185e51032 0x129422d8b4a807f))) (q (q (w 0x208c01f83fb156e 0x209c17f80e10bc6 0x5f45ce403f903a 0xe7c18483030106) (w 0x24d45b440838732 0x5f64e28b2a815f 0xedc1ee8b99073d 0xfee2448ac684bb)) (q (w 0x3ca202c0e30809 0x5be0c8816f01b6 0x12741e981af0975 0x2da652285f89697) (w 0xd241a7897b103d 0x4c00487ea971f 0x286c1cf4b99801e 0x2e76085844c9437)))) (q (q (q (w 0x286e03f83bd1435 0x2bfa5cfc06f0309 0x1e343d68ba1824a 0x2b425d1c1990362) (w 0x3842f0882b171e 0x42c5684ba58702 0x23dc53f8b14974f 0x11ac29886df105a)) (q (w 0xe045d287ad16f6 0x20ac4138481093a 0x20c42ec88330bc2 0x47456784510c26) (w 0xfc40c8ba70322 0x29fe2f289f10fe2 0xac0ad8b9116c5 0xf441e180a7000e))) (q (q (w 0x13453f84bb160a 0x27c45d381950322 0x384413881d0fe2 0x1fc62f28461007e) (w 0x20ac41685311669 0x2cd65d2803e94ff 0xa4c34481cf0cbd 0x59407a80d10222)) (q (w 0x1dac3c681a1146a 0x9b40fc82710b5a 0xa8c407850304a2 0x1d1458a8579054a) (w 0x20b4325864f0c6e 0x14dc29886e50db6 0x209c59a8b7b08d6 0x15fc3f4881b104a)))))) (q (q (q (q (q (w 0x20c42f0882b06da 0xe041c384810fe2 0x12743d682b90256 0x176441985e51032) (w 0x44601f8acf08a2 0x20844b1851b0e25 0x6ac3e582b9171e 0x2e4c40f465f8f1a)) (q (w 0x2084372897b124a 0x1dac32f8b7d08d6 0x6640d581b30f96 0xe043d6812b0222) (w 0x384240837d093a 0x20cc2f0882b007e 0x1fc42f288190bb2 0x197e0cf8a1a8223))) (q (q (w 0x12fc053802b16c5 0x6540b78b13026e 0x1c1e29887070216 0x1c1c3e5812f0cbd) (w 0x2bc3d681b10f1a 0x207c298834f16f6 0xf441e1876b105a 0x209c1db83d3070a)) (q (w 0x20ac01f82f901c2 0x20642ec88330bc2 0x2be08887f10bca 0x17844158b8f08bd) (w 0x12dc01f82f901c2 0x15e232fc111015e 0x14c4416870785ae 0x6c43d68b7b0a5e)))) (q (q (q (w 0x44405784bb0cbe 0x176441985e11056 0x2d72057c5e51032 0x204a088c65508aa) (w 0xf8421b465f8a62 0x41408687ea8fe3 0x2bc2f188229027 0x258e201844e815f)) (q (w 0xc741d98a7d0206 0x129c40f87cb0786 0x2cd64118ab7094a 0x2cd25aec323089d) (w 0x38401f80af0bc6 0x1c842fb403f8eb2 0x16ec26085310b16 0x26b40c140af8b3e))) (q (q (w 0xabc16c40e19256 0x17ea59ac2510eb3 0xc2c1d04b7d9356 0x1d74233407b80f6) (w 0xd3c25283e90ede 0x1bd2185c3cb103e 0x14c45c285f71356 0x200c543476f8982)) (q (w 0x25b64b684689007 0x3f423489c7086d 0x2e3e2dd83e908aa 0xd3c2fb89c10731) (w 0x3d421e49c18a62 0x1f2c5b181910602 0x162c08e8125097e 0x16ec41383e908d2))))) (q (q (q (q (w 0x2d544114b919062 0x2bfc36e846896ab 0x6ac3e5878d024a 0x23dc2e74ba58332) (w 0x17ec5d5c74b1753 0x20ac2f488190572 0x20a42828b5f0a62 0x2d7e416859f0b76)) (q (w 0x20ac2668b8b1381 0x20c42cf8827103a 0x17ea4e0c82d105e 0x2e2e15c812b12da) (w 0x1b4436d87531721 0x20ac29885f70e8a 0xfa45c588190bd2 0x2e4641688310b3e))) (q (q (w 0x24045d6c10b13e1 0x206415c85fb0e8a 0x207c4e085e9175f 0x2e444108b8d0896) (w 0x12041db84b316be 0x20bc418859f0b76 0x17a440c4b91807e 0x2bc5c58bb19056)) (q (w 0x167c3b740af8b3e 0x2caa3b7c829105a 0x20645a982b916fa 0xc043b7882b0bd2) (w 0x2bc1f48821088e 0x20b42cf85bb1052 0x1b445bc8434815f 0x2d8c2fb83010e8a)))) (q (q (q (w 0x17a441584cd0a62 0x20741f48b8b1032 0x20c42cf85bb104e 0x2df6416803f105e) (w 0x27040d983bd0ed5 0x20b401f8b530bd2 0xae42988bb09767 0x24025d8c5fb0bee)) (q (w 0x20845c6881f1766 0x2e4425e80af16fa 0x20b45d887450b76 0xfc41788310b3e) (w 0x200c5bf40af8902 0x2bc55b84a716aa 0x12643d684170836 0x125c419848f1046))) (q (q (w 0x2be40e882705fe 0x1c94297874b0bed 0x1304185858b1206 0x2e2c40c85e91056) (w 0x167c2dd882707d2 0x20a401f882f1062 0x200e28a8b588617 0xec419d818d0f95)) (q (w 0x200c2f485271032 0x6642fb874f124a 0x3d448184bd0a5e 0x20845a78a870796) (w 0x105c20d84810616 0x123c41184990f5a 0xfc41788310b3e 0x209c17f84971066))))))))) (q (q (q (q (q (q (q (q (w 0xb42185c0af103a 0x17dc18185350d4e 0x25743a2839904ba 0x2a7c23386e10db6) (w 0x12cc1e5881f069e 0x16ec40d8825076e 0x167c41083e91716 0xb4601f882f0902)) (q (w 0x119c2c585190bed 0x1b6c3a985199356 0x16ec54fc7330e6a 0x2de42e64b7d8b3e) (w 0xb445ac850316fa 0x2e2c40c85e91056 0x1204205882107d2 0x123c41184990f5a))) (q (q (w 0x20bc418859f0b76 0xbfc24b8833007e 0xb46057881d104e 0x2de62cf85bb175d) (w 0xb6403782510171 0x5740af82af0326 0x11ac2fd87cb023a 0x19044e289ab07f6)) (q (w 0x1dac1cc86c70d7e 0x12041db84b307ba 0x25741d1415d869e 0x1dac370807f1723) (w 0x42c3e581b307f6 0x20ac0ae84bd069e 0x207c1808b790bd2 0xb445c684470896)))) (q (q (q (w 0x105c20d84810616 0x123c41184990f5a 0xfc41788310b3e 0x209c17f84971066) (w 0xec20aec0af103a 0x240c4018a7d0a4e 0x2a1c3e583cb0206 0x2adc2538b5516fe)) (q (w 0x125c20d80af02ba 0xbfc2478823082e 0x11a2057c81d104e 0x5762fd875f0b0a) (w 0x2cac3a28969138a 0xb4609582b91202 0x2e3a185c5470af1 0x3f40704527824a))) (q (q (w 0x2dfe4cb818096ab 0x3d40704baf886e 0x14444ba4bb38896 0x2ede5b18828976b) (w 0x2ee60d58ba30f95 0x20a25ddc0f50899 0x3f40884bbd96c2 0x1f2c2dd83e91746)) (q (w 0x2cfa088c78d0356 0x2ef259fc59f0a62 0xa40de4ba38a06 0x1cde39b85d0977b) (w 0x2efe184830306a1 0x115407e819f1651 0x1f2c24485269783 0x1e340d881ab0f5a))))) (q (q (q (q (w 0x1fc0928bae8a4f 0x1eb43e5876b01fa 0x6640d881ab0366 0x20b25d7c78d08aa) (w 0x22c0ca4b3f967e 0x23fc50c8b129787 0x2d3a50cc59f0982 0xc1c5db4bc587ea)) (q (w 0x20a25dbc8270602 0x1fc5e04bc78982 0x9744eb8b929793 0x3825e5c3dd0ed6) (w 0x12ea5e6c0fd0336 0x67c57f4bcf876e 0x129c5b787ca97a3 0x6ac4f04bd39046))) (q (q (w 0x16ec1f48bae97ab 0x20cc2448b78975f 0x20ac5bcc5db0bd2 0x195c4ae839b069e) (w 0x1f2c03f81250302 0x6c40d5876b0f5a 0xc0407a81990366 0x2ebc41084470896)) (q (w 0x177c419439b903e 0x444293cb530a4e 0x20cc244876e975f 0x2d4c2f485df1056) (w 0x1eb43e581251766 0x6642dd81b10356 0x20842238301171a 0x12e41cd8a7b175e)))) (q (q (q (w 0x12e21cdc4b7076e 0x1d7412e476f975e 0x20ac419834f07f6 0x1b0c5a985e90bbe) (w 0x1dac1ef87ad0f96 0x16ec0d981b10356 0x12dc1db84b90332 0x2bc418876f1042)) (q (w 0x97640f803f105e 0x167c244896d1761 0xc745e38b848d87 0x1bdc07a844d0602) (w 0x20ac5a9875701c2 0x1b0c41985db0bbe 0x6ac3d687cb024a 0x20b40cc85bb0362))) (q (q (w 0x1dbc410825d14f6 0x20bc418839b07c2 0x97605784b9007e 0x1eb43e581231725) (w 0x6cc0d881ab0ed6 0x19cc492839b8332 0x2d042fc46c38b76 0x14c448087450362)) (q (w 0x1b0c40f8a7b105a 0x20645a988330b3e 0x179c2f585dd1056 0x2bc25c825d1046) (w 0xfc41788310b76 0x25744e2808284bb 0x20cc36b86d3069e 0x17a42ef84371056)))))) (q (q (q (q (q (w 0x20943e589f101fa 0x12245c540838fd2 0x162c25f8bb68daf 0x1ccc3688753086a) (w 0x207c41885bb0ba2 0xc0c07c83508edf 0x10dc03a896d8612 0x270c36886db086a)) (q (w 0x20943b785d10e66 0xfa440f840b0fd2 0x116c410878d015e 0x114440e882705fe) (w 0x20bc2cf85bb04ba 0x65203ac831007e 0x2d06037876f81ea 0x257436a839f086e))) (q (q (w 0x5c25c2c6e10dbe 0x47409587ad058e 0x20641a78b8508da 0x20cc2ed85df1056) (w 0x20c42dd808300ea 0xedc3c6841f08a2 0x20841f480af0976 0x209c17f825d08b6)) (q (w 0x207c01f882f103a 0x20e2dd875a80eb 0x64408e8b8508d9 0x3f407c87cb06a2) (w 0x10dc184830301ea 0x16ec3f48825086a 0xc0e40f882107d2 0x102c18180750105)))) (q (q (q (w 0xedc3c684511062 0x97422d80af0976 0x20bc40e882705fe 0x1ccc2e84075807e) (w 0x3f449184368107 0x167c1f485bb0f96 0x14ec29c89748607 0xa4c04e81de8a73)) (q (w 0x12fc138895316c6 0x162c2c7830101ea 0x1b443a98435086e 0x16ec2cf83030106) (w 0xfa43c684511062 0xbfc12e845b1042 0xfc417881d104e 0x2bc25d80750796))) (q (q (w 0xea414781948107 0x14144148b6309f6 0x20b441888270a06 0x20a418286b08607) (w 0xd541a68b630c56 0x11b418080f901fe 0x1b4436d8435086e 0x1fa440d8825104e)) (q (w 0x47407a81908a77 0x256c368853b086e 0x20ac26689f10606 0x20c41985db0bbe) (w 0x114441885bb0816 0x116c41083e90f1a 0x207441382ff04ba 0x1d41e5803f105e))))) (q (q (q (q (w 0x2d8a041c0af0976 0x176c4148301099a 0x1b544198505086a 0x24043ab8b0712b6) (w 0x20c42dd8827103a 0xf2c041882d105e 0xfc41783e900ea 0x97422d882108a2)) (q (w 0x12ec40e882705fe 0x145c5b04075815e 0x20e418881d167e 0xfc41785bb0ba1) (w 0xe845a0843a8607 0x254c0a680a68a77 0x14040ee828f0322 0x14ec18083071052))) (q (q (w 0xc0c39989c30da2 0x16ec4f8808307ba 0x20bc2cf83b71042 0x241c40f8831007e) (w 0xfc417859f0b76 0x5243f540839062 0x67c0704303829a 0xc0c3e589f101fa)) (q (w 0xe94190847f023a 0xf2c3b58b3f16c6 0x13344198083079a 0x179c2f585dd1056) (w 0x12ec1db80751046 0x20bc41885bb015e 0x208420a8451007e 0xbfc12e878d08b6)))) (q (q (q (w 0x208a03ac81d104e 0x2d4c29380838bd6 0x1f2c0918bcc8a77 0x20640d881ab0f5a) (w 0x14ec5d788230bd6 0x116c410878d00ea 0x207441382ff04ba 0xfc41788310b76)) (q (w 0xc84181847e80eb 0x20cc59f8b63074a 0x17741e5882b099a 0x2adc4f08ae90bce) (w 0x114422d8415076e 0xfc41784b90976 0x2bc40e882705fe 0x2f4a12ec0751062))) (q (q (w 0x209c17f8ab708b6 0xc0e03a80af103a 0x14c428284c11665 0x29ec5c6882d1052) (w 0x111c18081ab13ea 0x12dc1db8bd507ea 0x116c5ea43218b76 0x177441588330642)) (q (w 0x1d412e83030bce 0xbfc01f882f1062 0x1d6057881d104e 0x2be13582bd05b1) (w 0x208212ec7510acd 0x29542fd430387d2 0x12242c385810ebe 0x14ee1f0844a8643))))))) (q (q (q (q (q (q (w 0x576244812b02b9 0x112a2c0cb690acd 0x122423445878216 0x2b3c03a4751824a) (w 0x248e13e84089037 0x2e543b54b3f969e 0x2dc40d989250f96 0x1eb40cc85bb0ce6)) (q (w 0x2f243c64b418362 0xe625b4c1af0ed6 0x14c418088071386 0x209c4168b63077a) (w 0xfc417859f069e 0x2ea436f48079062 0x1eb428187ff07f6 0xf4425b849d162a))) (q (q (w 0x20cc59f859f100e 0x1dac410882b099a 0x6cc29385e90bbe 0xbe4413881d16a6) (w 0x20c42dd881f00ea 0x208c40d803f105e 0x207c03a881b1682 0xfc41788311046)) (q (w 0x1ffe08888208a4f 0x3ca403cb2708cd 0x2e8a06ec17301ba 0x2df440385cd0982) (w 0x17a441584cd069e 0x20841f486d71032 0x167c2dd881f103a 0x24144074807905e)))) (q (q (q (w 0x167c2dd85e91032 0x140c58a882c901f 0x23dc3a285cd1762 0x17bc41386df0db6) (w 0x2e9c0c8481b8902 0x2b1c23587cb023a 0x203c415834f1036 0x120424e83810f5a)) (q (w 0x16ec411881f00ea 0x20bc2cf852708a2 0x113a407c831007e 0x1bc1f083a10602) (w 0x20644f881951716 0x1d142f48b791386 0x201c5af8bb11382 0x20bc2cf881f0912))) (q (q (w 0x5da403c82d1062 0x206e4f882bf01ba 0x6544e0c02b089d 0x4dc2048bad0fd6) (w 0x206c0b781350272 0xf4440387ad15a2 0x203c25d83b7070a 0x208c03a82f9007e)) (q (w 0x113a0b7c52708a2 0x29c003802b0812 0x2e9c0c88195009a 0x12ec4f883d315a2) (w 0x5bc419849b0bbe 0x5be03a82f9007e 0x23dc2e685030ae9 0x20c23f5c4670dbe))))) (q (q (q (q (w 0x114401f882f160e 0x20a4282895a900f 0x1b141cc830116c6 0xd3c416892b1202) (w 0x20ac26683b707a2 0x209c40e85db0976 0xfc41788310b76 0x201c41980750936)) (q (w 0x1144411881f02de 0xdec3f5416f8a4e 0x209c5cc437b8692 0x201e1a78b0a8fd7) (w 0x1ada407c4c10a39 0x16ec49546b78c56 0x1c4631687109037 0x17da585c54d0fd5))) (q (q (w 0xf842234b278a62 0x176c4154b3f8602 0x94416382d89683 0x111c071840896bf) (w 0x140c5394b79889a 0xb62539c5cd0bee 0x133427c4b7d84da 0xfc636583f0970b)) (q (w 0x2e2e19c83350ae9 0x2e562bc833f0aed 0x20ba5ccc26d0af5 0x741d14ba38bc2) (w 0x18aa5d3c3090876 0xe841cc8041003a 0x10ec06983f30d9e 0x178c417401d886a)))) (q (q (q (w 0xfce2ee883281a7 0x20aa5d6c1ad05b1 0x35c1f74baf8bce 0x2d725d9c58d0b16) (w 0xdc428e4b5d821a 0xc64223437186ee 0x2c9e2cf8b2686ef 0x2ede280833909f5)) (q (w 0x11325e3c66703a9 0xc6c17f4bc98646 0xcf41a185428637 0x6945b487ca8a87) (w 0x2f361f584ba96d3 0x163c234829b0bf5 0x2cac39289c51356 0x1b0c5e6429b8eae))) (q (q (w 0x20c4413881d05f2 0x120424a86a297a7 0x2f561a18b588d47 0x2f4c03a83d7096e) (w 0xb625e9c5e7105e 0x1eb45b981b11506 0x14c42fc82af0572 0x20bc2cf8bd3105a)) (q (w 0x2cac4d588311066 0x179c41586170e36 0x2cac4d586a3126a 0x20cc417859f126a) (w 0x120414d46a39062 0x1eb45b4816f15c2 0x1a8c41183e90dae 0x20c41c7882f0b3e)))))) (q (q (q (q (q (w 0x206449a88211066 0x20741cd8bcc8537 0xa6a351c2f5104e 0x178414d4a838bc6) (w 0x1da45ea84bc96d3 0x206441086a30942 0xfac541882305e6 0xfc17a8827103a)) (q (w 0x2da433989250536 0xa7423546a3926a 0x20ac53f834f0a62 0x208c40c883316d2) (w 0x2cac53589c51506 0xa7649a86a3105a 0xe6c14e848115c1 0xa6c01f8673124a))) (q (q (w 0x217a14dc9351032 0xa7603a83d105f2 0x124441183e9100d 0x17a4415829d0902) (w 0x20bc49a882100ea 0x20740888bcc853b 0x1a8e17a8831104e 0xa6a3b4c5e90535)) (q (w 0x1204351485f8bd6 0x217c41183e9100e 0x208414e87691056 0xa76417829b126a) (w 0xa6a351c3070869 0xa7614e87698bca 0x149a42fc0fd1425 0x1d417c85eb08be)))) (q (q (q (w 0x20c2541c29b071e 0x20aa5b4c8210222 0x2b842408b270bd2 0x2a0c2f5882316d2) (w 0x20b459589ab0536 0x20cc4178935053a 0x131214dc7691062 0x116c25c429d8d22)) (q (w 0xf4403a4691979a 0x2de23b4c4b707ae 0x257a49ac2f5066a 0x2de2541c16f08ba) (w 0x2d625b4c2f50632 0x14ea5b9c2f30a26 0x12443b4453b81ea 0x20625e9c0750a4e))) (q (q (w 0xe6e1cd8bd78bd6 0x16ec5ecc92b135a 0xa6c3488831105e 0x29ca5edc81d104e) (w 0x194c32a89ab11ee 0x208c24481251726 0x1dac3d687cb17b6 0x2c140cc81b10356)) (q (w 0x16ec413881d0d22 0x20c4419882f0b3e 0x2f4c228807507a2 0x2a0a539c38f0536) (w 0x2f4c53984910962 0x29ce14d838f00ea 0x257c0d88bd90941 0xbcc17a845d0ed2))))) (q (q (q (q (w 0x20bc2dd829b14e6 0x114458347699062 0x24ac4d6839b0972 0x20cc41788310b76) (w 0x1eb42448bb08737 0xe6c411816f0362 0x2cac4d5859f071e 0x20c42dd8769105a)) (q (w 0x149a539c833105e 0x29cc248816f0962 0x208a293c38f00ea 0x1dac5c9839b024a) (w 0x6ac0d987ad0f96 0x26b457081990362 0x20bc41885bb1256 0x2c9c5d7439b8a4e))) (q (q (w 0x2cac4d5839b0902 0x20c42dd8769105a 0x12f23b4c833105e 0x12840d88a73926a) (w 0xbd422e839b0ed2 0xe6e14d852705e6 0xd444ad84570f19 0x149e3f488250262)) (q (w 0x149c40c8ac105b1 0x119c03d856d04a2 0x2714362871b08d2 0x2cac49586171202) (w 0x208c24085bd0a0a 0x42c5ba839e80f7 0xd3c23386e112ba 0x1ec41488fd1056)))) (q (q (q (w 0x111c1f083ff1046 0xf6419a89470ed6 0x120441683b7067e 0x20c425c895f097a) (w 0x117419582f505e6 0x1ee14d839b007e 0xf8432989c50ea1 0xcd409284471726)) (q (w 0x11742f184b71046 0x178c2504527807e 0x1eb43e5876b0a4e 0x6640d881ab0366) (w 0xfc17982f500f6 0x1ee419829b0736 0x5be57085dd02dd 0x114c14dc30906a1))) (q (q (w 0x64407a8437087a 0x47409281270f96 0x1b544e2846908ce 0x20941f487571656) (w 0xcac41885bb0fd2 0x208422e8a728613 0x124c3d688230612 0x5bc240897d093e)) (q (w 0x1ec1c78827103a 0x1b0c40c416f905e 0x20bc418807b0bbe 0x275c1cf416f82de) (w 0x1ec2ec816e8613 0x5be037819280f7 0x7741a8c2810525 0x4345e4439b820e)))))))) (q (q (q (q (q (q (q (w 0x106c1c088e68a4f 0x1b0e2a285748703 0x1da605d8117030d 0x1aea335c6290cd5) (w 0x19d40fd48e78c56 0x1c942c546758c76 0x6ac25d48fd8eae 0xbd417c807494e7)) (q (w 0x2b0650b8b129507 0x1a8a5bac34f1681 0x1b0a351c5c107d2 0xedc2bc46c387d6) (w 0x2ec61128176975f 0x12e25e9c3e1169d 0xd243984bd98362 0x57615c815c8e63))) (q (q (w 0x1b6c21a873108cd 0xc7427c4bdb8da2 0xeb419b832897bb 0x1bc53e8af497bf) (w 0x20a426084e895eb 0x2f861d6897b0602 0x246618f89190899 0x2de25f1cbdd1051)) (q (w 0x2f9e17a8be58626 0x17ea5f4c1051641 0xf842274beb8b3e 0x2fbe33886b297db) (w 0x2f6a5f8c2c50fd5 0xc042744bdb87d2 0x2a461be8a9097e7 0x18ea3f8c0f50fe1)))) (q (q (q (w 0xd941d84bc7978e 0x100c082844a97eb 0x2fe61bf857497ef 0x294a5fdc35b0759) (w 0xa342cd43c5878a 0x2a661e48a9894a7 0xeca5b5c2f316d5 0x2c0e18e897b1606)) (q (w 0x64a5fec5bd1201 0x2c3a5ffc3b500aa 0xdfc3d54c018626 0x300e13587ea8f57) (w 0x8ac16c4c058af2 0x30261358579180f 0x240a5fccbf916b1 0xce45ac47ab8f56))) (q (q (w 0xbcc2f185e1161e 0xdf45544c0b8792 0x303e180843a981b 0x304622783ab08fd) (w 0x2e32609c4150811 0x305618e844d01c6 0x305e07380df1641 0x2d8a60cc5db06d1)) (q (w 0x1f2a60dc4f90686 0x47457a81850292 0x1c6c2b34af580de 0x307e1f48436983b) (w 0xd2418e830308d9 0x10d2181c3b10766 0x17944174c2187d2 0x271423383e91847))))) (q (q (q (q (w 0x1bb40c388190ca6 0x1bb641087cb01fa 0x20bc612c59f1229 0x11442f085291836) (w 0x2a0c0ac83ad1062 0x2074413807b103e 0xd0c19b8b0f1732 0x2d2c25d8075092a)) (q (w 0x207c5418159097a 0x20cc40e882700f6 0xfa459441af835e 0x12ea594c5c301fa) (w 0x207c54181590362 0x2d2e40e882700f6 0x29f45ccc13515b1 0x208c24086ed14fb))) (q (q (w 0x1bc24a8a9b0f1a 0xcdc1d683490766 0x2d2c24e8075097a 0x1ec40f8a8302b2) (w 0x1f2a613c81d104e 0xecc613819f14fa 0x56425e83370f1a 0x209c03d881f1506)) (q (w 0x1d40d7876b103a 0x278a0d7cb4b093a 0x6ba48cc3131232 0x1d6c61041af8362) (w 0xeb41ad84cc94fb 0x30925a5c2f316c6 0x56418e88311206 0x209c03d881f1506)))) (q (q (q (w 0x29f2612c451103a 0xc0461288210b86 0x1284179871d070e 0x56425e84bb08a2) (w 0x209c03d881f1506 0x6bc4198823103a 0x245418e8b4a94fb 0x1ec40f8a8302b2)) (q (w 0x2d2e418881d104e 0x2f4591818d1641 0xdec2bc850107c2 0xd6c1bf87ab099a) (w 0x2cba1bdc3b3075a 0x2d2c1bd8c250a5e 0x2a6c41885bb0b3e 0x207c541815908ba))) (q (q (w 0x15fc40e882700f6 0x1eb441988230912 0xdee2288a7d035e 0x2d2e41083e91749) (w 0x20cc411848906f6 0xdee53e81af0f5a 0x17a44158b271061 0xb4459588191356)) (q (w 0x20cc4118489105a 0x25ec41485c10f5a 0x12dc0d784a106fa 0x209c541815906f6) (w 0x2e9603d881f103a 0x12242f482d11031 0x5644bd88290b82 0x207c40e88271506)))))) (q (q (q (q (q (w 0x1be45f042d180f6 0x15d428182d11056 0x25ec41485c1174a 0x2d5c41188330f5a) (w 0x12dc0d784a106fa 0x209c541815906f6 0xb4603d881f103a 0x2d2a1bdc9670549)) (q (w 0x208c2448a7d05a2 0xb4641981af0f5a 0x10fc23f865b15e9 0x12ec1d683b10332) (w 0x20c424883590b76 0x207c54181591536 0x1be640e882700f6 0x117a4b3c4750759))) (q (q (w 0x2bd65418a7d85e6 0xcdc1d683611709 0x245457a80750686 0x2a0c0ac88310b3e) (w 0x2074413807b103e 0xb4437c84510afe 0x2bf45ac49159066 0x56403a8343066e)) (q (w 0x29f440e88271506 0x207c54186f9122a 0x111a37cc2d100f6 0xc4c48ac3ad08de) (w 0x1ec40f8a8302b2 0x124403a881d104e 0x29fc15c8bd694fb 0x12040d787ad0bce)))) (q (q (q (w 0x12dc53e88210b86 0x20744138a8302b2 0xb4437c807b103e 0xc544b34a7d9066) (w 0x11241b1881292cf 0x2a0c0ac8313075a 0x2074413807b103e 0x1732224c49100ea)) (q (w 0x23dc474858b0856 0x13043ab86f70e4a 0x2dcc58a88290a06 0x20c42cf85e71056) (w 0x29f422488210b86 0x1be425b849100ea 0x207c541815905a2 0x20cc40e882700f6))) (q (q (w 0xd240d586ec85a3 0x1e341d983ad00de 0x12ec22e83370332 0x208c2508489096e) (w 0x1ec40f8a8302b2 0x1eb4419881d104e 0x20bc01f82f3035e 0xb4441785e305a2)) (q (w 0xb461898446835f 0x267a224c5db035d 0xc0c18088290982 0x207c54181590766) (w 0xc0e40e882700f6 0x5640d7897d14e5 0x207c40e88271506 0x1bc18146ed80f6))))) (q (q (q (q (w 0x1bb43e58125030a 0x12ec0cc81b10f5a 0x207c541815912fa 0x6bc40e882700f6) (w 0x24ac3718673124a 0x2c3a181c8310b76 0xc0c17986ed866e 0x2a0c0ac84491056)) (q (w 0x2074413807b103e 0x2c8a181c82f1046 0x140405e84498356 0x5642bc831d0766) (w 0x1ffc40e88271506 0x152c25d84cd1206 0x56403a897d0bb6 0x6bc40e88271506))) (q (q (w 0x20bc418807b103e 0xcdc2a18b0e8df3 0xc0c37c854385e6 0x1ec40f8a8302b2) (w 0x208c0d7881d104e 0x208c5f38b4a8607 0x20bc4be8481097a 0xc0c25b849f0f5a)) (q (w 0x20744138a8302b2 0x17640d7807b103e 0x1ee0d785dd035e 0x1d020d7c8330f92) (w 0x2d8441486a31346 0x20742ed882b099a 0xc0e4178821103e 0x1be6416861d1061)))) (q (q (q (w 0x152c60247c980f6 0x12ec08888211536 0xd0c01f897d105e 0x1ffe4188827103a) (w 0x1ffe3ff8b0b0ae9 0x194c4e28ac71681 0x1eb43b581251726 0x6c40d984810f96)) (q (w 0x12f425b81990356 0x6bc40f88230ffe 0x2fc430447ff8f92 0x107422d83030ade) (w 0xfac24b83b708a2 0xf5c01f8827103a 0x4945ba8bca8607 0x6ac0d887cb0f5a))) (q (q (w 0x125c18184b90332 0x6bc3e487ff07d6 0x207c4118827103a 0x1f2631b82a48607) (w 0x240c18e8b230a01 0x2a6c2ed854b099a 0xfc41781111042 0x6bc4118827103a)) (q (w 0xf2c25d81b30356 0x20c4181861d105a 0xf2c2a1897d00f6 0x2074418861d105a) (w 0x6bc181807b104e 0x11ac398843a807f 0x194c32a89c50daa 0x208422a8bb901fa))))))) (q (q (q (q (q (w 0x1e343e581251232 0x1eb441881ab0366 0x12dc240897d093e 0x25e4411807b0c16) (w 0x20740d78827007e 0xf2c37c403f8606 0xfe181807b007e 0x1ec418861907e5)) (q (w 0x2e8c415403f807e 0x4462f489f080f7 0x1cda0d7c2c30fd5 0xc0e309860f0b3e) (w 0x14e21f9c59f1845 0x175237cc5ad0b56 0x1ffe309860f0a22 0x6f2409c12b08d1))) (q (q (w 0xe8248cc02d01c6 0xae42fe499f9386 0x113420a891c94fb 0x14e253fca9d063e) (w 0x1a2229cc50f0a22 0x2641d84af581aa 0x127424c82fe95fb 0xdd42a04b0b896e)) (q (w 0x2d062e0890086eb 0xed25a5c2630495 0xfa44e44b618132 0x106c54649c99842) (w 0x934525824e951b 0x27ae07e89ea9497 0x2dd609c81a50325 0x256a202c4150809)))) (q (q (q (w 0x27b43514b858da2 0x291c35149ed860e 0x271c21a4a4787d2 0xf3425d49c788da) (w 0x2e961348b9a9747 0x13b2062c0250189 0x8a484c5d51212 0x11321a3c0c9068e)) (q (w 0x184c39b4bb98056 0x2f2e1c389028e6f 0x1baa5ebc5c3183d 0x129c0c24be18256) (w 0x10642db4c05824a 0x30960e7824e983f 0xa92613caa1054d 0xae43d44c29855e))) (q (q (w 0x2b2e15c8aca9857 0xae43758a551509 0x30b62ee87aa94ab 0x11fa617cbd50f55) (w 0xeb41da8381009a 0x28a42b34c3186c6 0x2a860e78aa09453 0x162a1e4c3c90759)) (q (w 0x246422647238e46 0x179c2664c33888e 0x98c5064c358a02 0x13ac119851e986f) (w 0x1c6c4878a610ad2 0x249a119c6110c1a 0x1d32493c70103ea 0x7640194c398466))))) (q (q (q (q (w 0x30ee609844c8067 0xc9a61ec0e50525 0x113c2258c3f866e 0x93a621c4011883) (w 0x2ac2622c1bf037a 0x2ffa558c2e305ca 0xb2416c4bff812e 0x15c64bf85470ae2)) (q (w 0x1132527ca4f0549 0x311e18f8a9d082a 0x14825c0c09d1701 0x40c0c84a4d949a) (w 0x312618e85008207 0xbfa625c14d0325 0x42c0ca4c4d8632 0x31460ef8350989f))) (q (q (w 0x2f8424482b91675 0x74451b4b3b8c1a 0x13042c54c5383a6 0x315e12d876c98ab) (w 0x8e411e807903dd 0x2fbc18641ef8c2a 0x1a1c11c4bef85b6 0x13645ee88ac98b3)) (q (w 0x10fc48e4c5b89ae 0x239c1ab4c5d882a 0x2e2c1a1844c91cf 0xce42264c5f8aea) (w 0xac61f4c618686 0xd4261fc44f0896 0x1402631cc510052 0x3002632c0290056)))) (q (w 0x2562633c2f3128e 0x17e2634c1070202 0xc5c5374a319462 0x29be2948368862f) (w 0x259250fc09d143d 0x4c55c4c6b8356 0x636c9930012 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,14647012050793696149510),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(14,255945292865768858280432829399615958363880511261655074),(17,7674746351356409421964),(18,1630345),(25,7305698865596674932871),(31,95663820357678),(35,126033247002113479417102347),(58,918844286824349742),(61,95665162895406),(65,102816014876718),(87,132503701921952),(98,7674741838959682371724),(105,120408201117742),(108,129660319644891343849947155),(110,66498742345056558871912588),(112,316948316837003108563388940310),(129,968361891486449811),(136,129204294500415),(171,981886983952629915),(172,1026937277300465858),(174,517286693199637728055689100903967705489437),(183,87971601793039),(190,1562819447361355838),(215,103915527053358),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873793445264703622),(230,1597612),(234,1324083581899038726),(235,1324114368224616454),(239,126455515504774),(244,15975348768584749072392),(247,3367558182448443195681854095914055343915810833),(253,10994520702001000833034),(254,10994736881380184383498),(262,837765199746654346),(263,1053944578930204810),(264,1053944579064422538),(281,8620303888645783627377463232553007),(302,316948317538186588533857845310),(315,1378133375302656018),(316,1378164161628233746),(318,126457998590099),(320,133053390676114),(324,15975402818378152689684),(333,16617195862012337906097615703833329682),(334,213862662848611),(336,15975159623998677336106),(360,972895731106570441),(367,2028466291749516060052333485178886),(373,14794739153262386675778),(385,37783396492987540009639996),(388,10588854480660022771726),(389,1085496716772638893),(390,12027664488512367419398),(391,12027736546106405347334),(392,12027736550504854511622),(395,1085481323139809415),(397,68916704772860842610278535),(400,21270183528423599750179586658758254621),(402,963883583378350214),(403,1035941177416278150),(404,69521130771167260737863874),(409,127243279833567804797796360),(413,10551947470165694996502),(419,8597119583838905966732),(424,1089973375546343570),(427,12175256455500821782538),(435,981897982156300426),(436,1053962173263995018),(437,1053962173398212746),(440,1630361895557636173),(442,13429788193594314203180),(443,1040450275608510665),(445,12802319643320634392602),(448,1026942225639678146),(461,8929264565454598455431),(482,8892357580805304344770),(484,1085481323207401670),(497,198094285153421644000561152017),(501,1085492868750647490),(503,12470404365078758055954),(504,14757908716609799348242),(505,6899865978630132637742),(509,856692290065372727563801321501),(514,981904030141407383),(515,1089988771796639890),(516,1089990970819895442),(548,62871780463815627778564240),(578,38690090871215908245405758),(609,194620672491619),(610,194621209362531),(612,13959954525),(613,16242229475),(614,133056612294850),(622,16443654361),(650,15638249672),(651,16108036296),(652,38094512531770451473069501516647638381518255775826),(659,127008090284167),(668,20771641885508748347590385332159676450),(669,118761684885527),(671,13429734148749316948012),(672,13429788193594314162220),(673,76473450403172853042766025),(676,8670987641972487217325),(681,1135039063399416012),(682,1067481768574460076),(683,9298226494919463903404),(684,1135039063399211180),(696,76171071450873400214683804),(704,316950433269073898775002087484),(707,118761685926047),(727,13724918087124272185396),(728,13724936103172250435636),(729,34457559077345611443757074),(730,16913441010),(731,16443654356),(732,16913440980),(779,1909596618668884030),(783,1819525176280154224),(784,14351864145614343323654),(785,8486466158039661658246),(786,14499438098204019736582),(787,128451098641342737766514699),(788,14942159955973048975366),(789,15089733908562725388294),(790,15089887040847405711394),(791,20771479611374824904953459660200058906),(792,2332742054721694262400277683683342),(793,1026942225773822146),(794,10588710347877613092878),(795,3547451),(796,113643749955258445950803993),(797,14315123789751604543522),(798,14499591230488700059682),(799,3481873),(800,3547409),(801,14794739135668052885538),(803,3449113),(804,3514649),(805,3547417),(806,3416349),(807,3547421),(808,3023135),(812,316948316837003108563388940302),(813,1292603469719126078),(814,15532626910815719833608),(815,2596457949944716284063034502529072),(816,15385107008019447037972),(817,15200639567282351521812),(818,986407080079573139),(819,3186983),(821,10883876259756947619846),(822,3350823),(823,15790935377641057173524),(824,14499591248083033849922),(825,1945625415687847998),(826,2028384577127457100133599765872650),(827,3219755),(830,3383599),(833,1364661063757054014),(835,3547439),(836,34458075442046894512341010),(839,3350835),(840,8892357585203753402528),(841,3285347),(842,3285357),(843,3318087),(844,267427390867306544109615136794),(845,279805884750263087619675389990),(848,8043483046404751335483),(849,846785747288966696202599587919),(850,711649014735487006),(851,14942313105852063088706),(852,2028448957264014187361744988487686),(853,1035908187906162790),(854,1089951383434608754),(855,1080944184179867760),(856,15052993570294320398402),(858,702641815480746012),(859,12064467880474358923270),(860,80273610948728),(862,3088719),(865,72846451646456523369586882),(866,3514703),(868,3187027),(870,1053922586415644778),(872,3383639),(874,3449175),(875,316950433268988321034756644893),(876,3514711),(877,3383643),(878,2842911),(881,3514715),(883,125903880405126),(884,15705358563),(885,94905289007684416478355482),(886,70730204205267426326708425),(889,3023207),(891,3449191),(892,20771641895413477735266988153133924386),(895,3023211),(896,111225898334040836727767088),(898,2974043),(899,132506990543009),(902,66800715536541482602315915),(904,13466573562360965169186),(905,26296350451642499535708185),(909,3481969),(910,954876934214959264),(912,3121523),(913,13245293733458880512082),(914,3449203),(920,114363101438023),(923,316950433453554841513812811836),(924,127008761307271),(928,826976288808761382545797021775),(929,14056963983500848717912),(931,15385161086952794718268),(932,1026927379682263186),(936,104576695506072249255059485),(937,3383667),(938,316950433342874385868051169340),(939,1891582220159402046),(940,11812470845),(941,1544805048851873854),(942,2842959),(943,94905288935628472513347613),(948,3189376806225323373304488776745499767196491790),(951,87971601694743),(965,80273610948632),(981,623994626214575619725585899720),(984,623994626214575619725585907912),(996,15975159623998677270554),(1013,11678351406),(1015,837749804301860922),(1016,103370942783158321096097879),(1018,927821796849270862),(1020,14362706006),(1022,981864992377716826),(1023,13872496541112807710761),(1025,76171219020333936612573384),(1027,2596440615458919240968511177744446),(1029,20106703344301110340738612848971055138),(1031,13355960682703672369226),(1033,104575551798932480008347677),(1035,16912842876),(1037,15790989454375851376702),(1069,11326598117525976858630),(1071,2596440611529651937663506589097998),(1136,1094495120471548102),(1137,1612353544764842051),(1138,1612353544764842019),(1139,1825610005947136739023415943446534),(1140,13208413749512468447302),(1141,91276186993368266130579473),(1142,3383655),(1143,3088671),(1144,6420237140058287759494),(1145,13245338772204134760552),(1146,2941215),(1147,3449209),(1148,3088753),(1149,13909421554458692288560),(1150,316948317648898574874971881534),(1151,13872496542763753201752),(1152,1860057022767808574),(1153,8892393619499203035336),(1154,14056995511447355031640),(1155,38690090871222505315172414),(1156,316949224417000725294166360102),(1157,36574286196931022469922886),(1158,3383611),(1159,3481959),(1160,15680263944040574664742),(1161,13909376512964457709606),(1162,66801232180508277658476742),(1163,316949224417054769040457482278),(1164,950366185211486346),(1165,1026940026280878283),(1166,68916778559838786648817806),(1167,3023183),(1168,68916594069877852527411339),(1169,8929260079450714431662),(1170,3547423),(1171,21270183513565901021192847237761589262),(1172,13613976375965979590694),(1173,1927611017178366014),(1174,2482463),(1175,11946606631),(1176,15436791927),(1177,708130115585585138057680773134),(1178,8929206035155875668169),(1179,91277847263391892245962766),(1180,747772005199160331514836926478),(1181,118208171557006),(1182,15637995687),(1183,936862535705477259),(1184,14020088512500382261301),(1185,132506722082992),(1186,13577348635934796931113),(1187,118211527385238),(1188,309521583996834513706021339174),(1189,316949224417041260440665653296),(1190,2596457950851595143243489612595248),(1191,37783396483988588098945072),(1192,91579599102934788543299598),(1193,10671538318),(1194,127558852821167),(1195,132505648357536),(1196,963850593868234838),(1197,15200693644017347133528),(1198,3481935),(1199,132505648308384),(1200,2744623),(1201,1094492920239800467),(1202,119861130018911),(1203,8523391177981945307337),(1204,3416379),(1205,2580767),(1206,16617195862012337906097615151594414103),(1207,1135026967227105375),(1208,1134987379708313724),(1209,10884029409635961733186),(1210,2028448957264014187371642338213922),(1211,8412710713539755106498),(1212,9335079440773222514848),(1213,1040449725382910154),(1214,1139536064882999490),(1215,1135039063399211168),(1216,127005405601962),(1217,8043496567099238236206),(1218,119861129502799),(1219,65892323891216899329704014),(1220,3481903),(1221,15680011712221449338894),(1222,3121455),(1223,1135024764445753439),(1224,117661569892447),(1225,125908712865887),(1226,64080595611984007657504902),(1227,2810143),(1228,19608019702233996015977962838052519958),(1229,2596448046424512622935184345972758),(1230,138552827412599),(1231,15237433987234829746190),(1232,316948316837003117360555802638),(1233,2810191),(1234,792729753295634571),(1235,103365838479520),(1236,139099966382240),(1237,3416445),(1238,3514655),(1239,138550344384558),(1240,14315123807345938333762),(1241,139100033491104),(1242,117660227395642),(1243,117658348347422),(1244,968356393055764614),(1245,842260551895662682),(1246,14430003350),(1247,932341340804694166),(1248,968389378673074311),(1249,3383631),(1250,3416411),(1251,2393557093464592176565495817355290),(1252,2393609087853084119218301054795802),(1253,1134993976173994014),(1254,1040449725382910094),(1255,104576326571191325424279578),(1256,1139543211708653646),(1257,97315437125678),(1258,1135004421198839854),(1259,2744607),(1260,10588854480660022738958),(1261,2393581855892376708450113976320022),(1262,132503769030816),(1263,139104395567264),(1264,963865988372881454),(1265,62871780463815627174445190),(1266,1035945575462789254),(1267,125908443971679),(1268,569518614656042153484305891522),(1269,19608019702233996015977962838052511758),(1270,2332732148481149351820365128089614),(1271,76473450457222095885148360),(1272,102266259619903),(1273,15369683063),(1274,927837191353917486),(1275,127558852591791),(1276,117660831694943),(1277,127005338452110),(1278,15503745190),(1279,1085481321395232934),(1280,119857371611231),(1281,108203325499062034197168166),(1282,113260301844575),(1283,117658348355679),(1284,8929278060856559296542),(1285,972895731307430035),(1286,1085497268005273776),(1287,133055269232743),(1288,8486340030308973068315),(1289,316948316837003108563388907534),(1290,132505715417264),(1291,3383659),(1292,309521584070648513799190675530),(1293,2292145041819039744150326808363025),(1294,316949224417041260440665653328),(1295,1040445877024710791),(1296,1906742119637174596216205915406350),(1297,13392912720395093475376),(1298,1661887643309064234),(1299,3121515),(1300,13688060625574446301264),(1301,316946806196440112715184603178),(1302,1135037413930401964),(1303,309521583996834513707028119632),(1304,13909421561056567590972),(1305,13909421561056567591004),(1306,381132868086438622483239765877504878977034),(1307,2028404384168011861222355525255174),(1308,6862832853051513225232),(1309,1134993975368638494),(1310,3416435),(1311,3088755),(1312,13909376520112424370226),(1313,91277847263391892178780174),(1314,3121521),(1315,2332732148481149351820365128089626),(1316,69521315265629591570571398),(1317,8633913992245169733770),(1318,1364650067902414890),(1319,11179006164834193850394),(1320,837765196256469035),(1321,1099011914909499543),(1322,2596457948433337581042625440620570),(1323,932333094467453063),(1324,13872496541113814605912),(1325,316949224417041258240568590384),(1326,94018982895755),(1327,977398780709625990),(1328,3481963),(1329,911162558709718156508953706535),(1330,103915594293390),(1331,13355929156954310008879),(1332,267427389981714209783853432858),(1333,3416427),(1334,132506722107553),(1335,1022436975872401546),(1336,264948790594866604011866636302),(1337,14765654175),(1338,10671571094),(1339,9298086821201158496334),(1340,8412701704691098599584),(1341,132505916866767),(1342,114852675792881974466011165),(1343,68916704750337343626526855),(1344,65591900464948588764602508),(1345,117109666349102),(1346,114852675792884724251983932),(1347,8412683686994054316182),(1348,118211393167510),(1349,1040449725315760270),(1350,8412710713540291920066),(1351,118211594215559),(1352,8412710712439840768194),(1353,8412710711340798976150),(1354,108203214805083494522863654),(1355,936862535503962271),(1356,1085485721589465289),(1357,1026940026482163906),(1358,968389382498336903),(1359,513167079500301150925557523556396165718098),(1360,10066747431),(1361,13909376520112424239154),(1362,8412683683694915371158),(1363,2454463750047115261847743436095526),(1364,8412710709141372993730),(1365,113812541005919),(1366,20771479611372406942638275606601916430),(1367,932356186828955793),(1368,113812541137055),(1369,132505044336838),(1370,13087531094),(1371,981902378188660782),(1372,8043744266731232739423),(1373,1035925782508257414),(1374,8486285988213157945478),(1375,125908712800351),(1376,15237573616967099367498),(1377,972895731307511958),(1378,8043708237934213775455),(1379,856686849419560108616812060701),(1380,118208238706842),(1381,2535568627847326109536965464662042),(1382,119860592631832),(1383,14497194144),(1384,14362976416),(1385,119861130412127),(1386,87971601735822),(1387,125908444364895),(1388,87971601793171),(1389,120407261962387),(1390,7896134285344537362527),(1391,108203214796074095909085222),(1392,14765596832),(1393,1053959974374162527),(1394,963883579619401744),(1395,7600774713732014096462),(1396,963883581632667694),(1397,1080981572138434655),(1398,981902378993967162),(1399,8043744272225300602907),(1400,119861129502744),(1401,114852675792881974398910493),(1402,34458075442046894512341019),(1403,1080983771698561119),(1404,87421510361227),(1405,129206845071506),(1406,936862535503962251),(1407,86441406115155582617075737),(1408,133056142303399),(1409,70730683825120790760251596),(1410,14765629585),(1411,38690238458685344117882942),(1412,316948316837138248991225921562),(1413,8412688189493700214941),(1414,84628054184646193696653329),(1415,8634058125577939419334),(1416,8966158070098450620623),(1417,13356005721448725102666),(1418,76171219020335037466517712),(1419,264948790558054204299589312554),(1420,581900735574752482063663251626),(1421,86441553675596823252877329),(1422,86441664356061815668711446),(1423,702640708921843736),(1424,1040449725517127830),(1425,62871780463815627778539664),(1426,114363102093451),(1427,940873120095347694268727517276),(1428,19109559211242595657995519003260559374),(1429,1873567821649920062),(1430,1715941834691952702),(1431,316950433342874385868051415102),(1432,316949224417041257691483930694),(1433,2596440617272824533274312479211590),(1434,10737918001),(1435,1418704259285499966),(1436,316948316837003123408071114778),(1437,309517654766505787482681237533),(1438,2596448045819939095722619451408464),(1439,118761684885575),(1440,15237587128865224638526),(1441,13577744960948678787176),(1442,118761685926023),(1443,114363102478471),(1444,14765719633),(1445,1085463729074946190),(1446,132505044336775),(1447,69521204589670402503540930),(1448,118211594469465),(1449,102266259644479),(1450,2596440611529651937663506589106201),(1451,15906570445),(1452,9298244509318241714380),(1453,13208413754460270772294),(1454,127008023134343),(1455,139098959618097),(1456,932356186829086859),(1457,8855477612254001168582),(1458,104575551798932477927702547),(1459,94904034426425421198606367),(1460,8929264583050610270409),(1461,71032878368518053767520450),(1462,14497218719),(1463,14765719711),(1464,14497194143),(1465,9298244509318174605513),(1466,102815008792718),(1467,104575551798932479471476767),(1468,8929206035155875692742),(1469,316950432973840415854866948125),(1470,132503768924305),(1471,103668857163972541377855502),(1472,113810192195719),(1473,70424651904035451478671422),(1474,12655042961845429010520),(1475,13577744987887720341608),(1476,14295892128),(1477,132506990485703),(1478,1040450275608510671),(1479,2454456316664039130489589294383129),(1480,15680155844453767626766),(1481,708130115142863265445177409553),(1482,132506990485680),(1483,8117288055794293702795),(1484,87971601817747),(1485,96768634388637),(1486,118761685827743),(1487,86443472294623518904279066),(1488,708129208743646459652649230361),(1489,120960171901073),(1490,95118494507153),(1491,6937411064061893981895611870953479),(1492,15532735037344119160936),(1493,14056995511447355031656),(1494,103365905457297),(1495,132506990280785),(1496,66497856851808571939332244),(1497,7505328436485266815150815311478868),(1498,164715443065075300034506988143020549177378),(1499,127008761258150),(1500,972895727079514247),(1501,118761685827607),(1502,873790146729861258),(1503,2028466291749552967052931537059858),(1504,20106966993339108022553485737348702222),(1505,720663361621205127),(1506,569518614729860658275137683650),(1507,247603725590029680316829155334),(1508,1040450275608019079),(1509,72846267160997539205456072),(1510,8892357585203552075936),(1511,14765260881),(1512,86441406115155032525709329),(1513,69521204589668203077582931),(1514,76171219020326789786992841),(1515,103367400751576146292432918),(1516,14765719709),(1517,68625614536136685305107811785943744599),(1518,1044962122311327951),(1519,69521241478653850850771138),(1520,94905289007702009469853725),(1521,70126036434357539866198062),(1522,73148055839996933675016393),(1523,8929206035155875651785),(1524,1040449725517127827),(1525,114852675792889122835365948),(1526,118210788769875),(1527,247614002861602096447494873094),(1528,139100905914414),(1529,13208765037980051890274),(1530,1058460275534053515),(1531,133605160050835),(1532,9298244509318241714379),(1533,1058460275534569670),(1534,15237587132163759521854),(1535,932353985255563403),(1536,70730204196260227071967433),(1537,132503030841390),(1538,86441553689108172293513230),(1539,130303940468896),(1540,132505111208096),(1541,1135040712935071945),(1542,8412710709141305884866),(1543,103370499912668569821437974),(1544,544759813907237043329574289551),(1545,1089990971155439762),(1546,1040450275608486035),(1547,1040449725315375251),(1548,1139530566184034442),(1549,8855477612254001307846),(1550,15680308985535077875792),(1551,16443654355),(1552,846786654426053264943509856326),(1553,102816015073326),(1554,96218677100583),(1555,94906801834354894711373850),(1556,11585406492707991666714),(1557,5829873757557658968094),(1558,596757829582529963340015952072),(1559,5111763977949803476796947828408523),(1560,564566854609590104025751634059),(1561,7969961822627082592394),(1562,8929264583599157952678),(1563,8892393619499202764973),(1564,7727877866085110128723784175968303),(1565,73148055835491134084399250),(1566,91269868208275),(1567,8486470663288824971407),(1568,8486470663288824971398),(1569,69521315270132641979064454),(1570,7158124910807975280774),(1571,968391031765778567),(1572,1040455773166624934),(1573,986376289995833483),(1574,69823878766432928203858114),(1575,118208238706830),(1576,73148498426724169733521542),(1577,17115838850114959986196219847254360074),(1578,111829992268435379989569618),(1579,6862837375892594237487),(1580,15975159617400802197542),(1581,125908511481958),(1582,68916778573351785158164622),(1583,8892393611251523592342),(1584,128107534688406),(1585,73148498426724169733521551),(1586,127008760782983),(1587,8634058129426230091926),(1588,963857741566263382),(1589,119861130043487),(1590,981902378054795359)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1305694,get4 s1305694 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1305694 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x259408381011571 0x31c61158c6c98df 0x64407282311575 0x2742518985130e) (w 0x25945698c6f032a 0x22942cf88a898e7 0x25f263ac5e10bb6 0x13e43048c77862a)) (q (w 0x176416c84cd044e 0x1bac152896f055e 0x140c63a88a103ea 0x11542e885d50b3a) (w 0x23dc57888a718da 0x8f433f868112d2 0x264c30886150c1a 0x2bb408e806f10b2))) (q (q (w 0x73c09a87b71376 0x6440728c730526 0x2742518985130e 0x25945698c6f032a) (w 0xf2c6388578930f 0x94412d8af705b2 0x6540488775130e 0x128c4b28ad318de)) (q (w 0x31b64828b26930f 0x261e4b281ab130d 0x15ac310853d0c75 0xefc01a80ed01d6) (w 0x183451a811b0232 0x31563088c548a7b 0x3a638c33913c9 0x14c42fc4c73845e)))) (q (q (q (w 0x128c22a88a698f3 0x125c614860898f7 0x1be4450896f03ea 0x17442878c750b3a) (w 0x15b42b5852f114e 0x26ec1db815915da 0x1cf40c9811d164a 0x14f43228649121a)) (q (w 0x184430a860d18f6 0x215c3fd889b1326 0x1dbc01e800510b2 0x2b4c4c3809718d6) (w 0x96c0d089650946 0x189433481d68a7b 0x3ac01a81ef121b 0x46408d88a101da))) (q (q (w 0x183422a85d118ea 0x215c3fd889b0c22 0x137c45381a10946 0x23dc0c980550c46) (w 0x1c7c38c86870c96 0x1dbc01e80050a7a 0x2b4c4c3809718d6 0x7be12d89650946)) (q (w 0xec420d83371241 0xf2c1d984bd0976 0x192439e85d48a7b 0x229c22a8b0d0a22) (w 0x7bc25186110c1a 0x216429e8af70342 0x25c635876f1326 0x25942518ad3130e))))) (q (q (q (q (w 0xf340628aae83df 0x15402581ef0eea 0x261c04b84a30326 0x1e646358ad312ca) (w 0x4dc0c940c58946 0x25c63580c50f6e 0x128c5698965130e 0x14c4fd89e4818b)) (q (w 0x7be0c9800517fe 0x260c55b819518de 0x128c4c28965018a 0x1ff229ecad3078e) (w 0x14f41d98b25005e 0x260c0ca819301be 0x3144b289850946 0xbe4b281ab15a6))) (q (q (w 0x31602d805d146d 0x49e09380eb02c9 0xf8a29ec4c10b19 0x2143b24649877a) (w 0x1f43b8473d8102 0xfa3b7c73d0fa6 0xc1c1d047fb93ea 0x21661de856c90af)) (q (w 0x1eca44dc0851425 0x248641c87d30246 0x211c3f081230f7d 0xa8615086729307) (w 0xe8427682371201 0xc1c2e289c311da 0x7ec314867a846f 0x3c00486ac8b8b)))) (q (q (q (w 0x984004467b9172 0x92410e820e930b 0x3c00487ee930f 0x1d741cf49bb9082) (w 0x30a630a8aaf88d6 0x922635c34f077a 0x3c00481bf037a 0x1345de4c75839a)) (q (w 0x26ea5dec24b0492 0x4c63a49bb8026 0x31ee20b840898eb 0x3c3524c7d88e6) (w 0xe7a63fc7db0012 0xef41a78701123e 0x1f6c0098c7e9903 0x282451d891698ff))) (q (q (w 0x183c2f485e50fc6 0x173a641c7e50c26 0x28c42e74a419482 0x321e309860f190b) (w 0x322630a860f1901 0x322e124828b0559 0x321e2988505190d 0x15dc2bd83831459)) (q (w 0x32362cf86d68707 0x934100809b037d 0x77a647c2630492 0x65452b81df8142) (w 0x77e01481de9923 0x1b5a192cbb70649 0xc0428046d787d2 0x93c1018a4a9927)))))) (q (q (q (q (q (w 0x325e2a68c36992b 0x32660e585471419 0x4a64dcb5d187d 0x56a64ec1471082) (w 0x42c4a94c9f87fe 0x328e0ed80a69943 0x2c840ef4ca5987e 0xf4c03280c883bf)) (q (w 0x327454d806584d2 0x19403a4ca79082 0x183c65382cb0fd6 0x942258337137a) (w 0x30fc0ed8ca50316 0x3941498ca103be 0x42c4dc80e7089e 0x194026895280cb))) (q (q (w 0x318428a40658216 0x77e1f5857a8317 0x196085806514e9 0x295c0ca85971935) (w 0x1c14983510356 0x254a52bc10b00ca 0x1940858a570052 0x295e4e1839e80cb)) (q (w 0x1312653c0350189 0xe62654c62d0de2 0xd3c1cf4399869e 0x12ec1c281769957) (w 0x51c0814cad893a 0x23c04a80168207 0x2e443704caf8136 0x32c608589b89723)))) (q (q (q (w 0x42c043808b1371 0x29de53b88828117 0x1dfa659c59f119d 0x304a65ac7830b3e) (w 0x40c227844d0bca 0x6440a781950056 0x42603281ab0212 0x32de25c8acf0941)) (q (w 0x424658814b1591 0x42603281ab0206 0x11aa564c0811911 0x12825c8c6151722) (w 0x114425e4c898836 0xd3c1de8a2a9963 0xbd42504a2b8c1e 0x32ee5708cb985e6))) (q (q (w 0x12ec228848118d9 0x167c309860f097a 0x120422884b898db 0x15ac47c85d0997b) (w 0x31b425c83b708a2 0x32fe29886130c1e 0x17a42f284cd09f5 0xf4c1ec82fe9983)) (q (w 0x9c016824c9987 0x14b42f084ca998b 0x33261db84bc998f 0x2642665c5050ad1) (w 0xfac5b94ccd889e 0x1f52667c2f505da 0x1b141cf4cd187d2 0x334e252834f1036))))) (q (q (q (q (w 0x11aa66ac3eb096d 0x108465b4cd7869e 0x14c45994cd98972 0x170439184e899b7) (w 0x186c298825c8e47 0x33761a1851684bb 0x30aa66fc1f50a3d 0xdc4ba417582ea)) (q (w 0x24c1d84c2b8072 0x179c3ef4ce1879a 0x2c3a671c5310fae 0xca619489e506fa) (w 0x244626089110c2d 0x339642584550f1d 0xf7a673c3e91025 0x30ca674c0a1011e))) (q (q (w 0xcfc28b4ceb8062 0x9142b88cc699db 0xd3c149889103b6 0x21d456c8c2901ca) (w 0x2844ac8c6906ce 0xedc037809b012a 0x91a2b8c0651112 0x9941ef4247851e)) (q (w 0x33be029824704ce 0x254c0c98c6903de 0x123c24c8aef0ae2 0x223442a82ff12fa) (w 0x15c614a80650902 0x223655881ef1889 0x33bc0b4847902b5 0x64c0808107111a)))) (q (q (q (w 0x12e456784bd12a6 0x115435c416988a2 0x8ac506488d8f16 0xb240ed8cef8396) (w 0x2b6407281350526 0x99c302888d0202 0x254050808f07be 0x2b3c25e81690136)) (q (w 0x22320b4c4510972 0x7bc4a98101020e 0x99c13283df0142 0x1942b8816905b2) (w 0x12e456784bd052a 0x804123416988a2 0xa3c10e824883df 0x31fc13082d90896))) (q (q (w 0x105c3f284550faa 0x1f443ed878705fe 0x12e456782cd02d2 0x11c4223416988a2) (w 0xb143ea8cb9048f 0x1f9463f84550586 0x31fa2b8c45105b2 0x1e1c2b88cf184c2)) (q (w 0x26c08380328ae3 0x9844d98cba8067 0x2b6400981350292 0x9840f749b385ee) (w 0x7be04a800f12a6 0x26cc0f7888d12b1 0xd042b880650066 0x12e40b482f7066a))))))) (q (q (q (q (q (q (w 0xb3414a8451097a 0x40461e8ad88067 0x5240a681bc80cb 0x6ac0d8815682d3) (w 0x25620abc033052a 0x11543f245719372 0x2cca61ec7870faa 0x12dc2988301076e)) (q (w 0x1f9c50487df088e 0x178c2f3847d08f2 0x99c3f085dd0a0a 0x23b450484ea99e7) (w 0x159c180871511c2 0x14143ef85311292 0x1f74679824a99eb 0x1f94029804d13f6))) (q (q (w 0x39c2254cf38356 0x30f46798153020a 0x11440ab81ab0362 0xb34309860f052a) (w 0x41435241578066 0xd4261ec44b168a 0x100435281d9021a 0x1f82200cc3d07fe)) (q (w 0x282466a87230a0a 0x17742f384711476 0xd4418081db0fba 0x1f943ed87d1089a) (w 0xfd41f08401001a 0x1f82679c3ff0fc6 0x12dc66a83b719ea 0x17742f384710fce)))) (q (q (q (w 0x1f741fa87db0fa2 0x17e267ac1cf03b6 0x14c460e47218e42 0xedc3f087270a0a) (w 0x282425b8cd50b16 0x11c43f38a3b0fbe 0x184c30785dd0bce 0xf843f287db0fa2)) (q (w 0x1f7260ec2cd0fc6 0x111467a8c1d186a 0x183c1ff83f519e6 0xb343f287d10c26) (w 0xd7c23f4c1d852a 0xef45994c358922 0x1f8450485050a62 0xc4c5ac87dd0fa6))) (q (q (w 0xc0419a83190672 0x93a679c7df0fce 0x123c23f805700a2 0x178c2f38cf305fe) (w 0x30d43ed87d10bba 0x33d60d987650fca 0x123c67bc36308fd 0x179c67982ff169e)) (q (w 0x33d40ed85dd0bc6 0x100460e8447186a 0x11543ea81b30eca 0x183c14a84510fca) (w 0x1f440ab80330c26 0x55e16687870fb6 0x13ac2f385e31411 0x111c19c8b4e8803))))) (q (q (q (q (w 0xcc0d58156983b 0x33ce0d5803282af 0x173a67ac04f0491 0x59c02f805d176a) (w 0x1d3c3a5864f11ee 0x1f3c3e38a3b17d6 0x1f9422b84590fb2 0xfc4409405d8fce)) (q (w 0x193c36d82eb024e 0x2dec3a78745069a 0x17843ef8531150a 0x1f3c30a860f0fc6) (w 0xae424482cd0fb2 0x3b4139828885d7 0x28ec5f5805d0e9e 0x4ac309860f05d6))) (q (q (w 0x1f9422b845908aa 0xb343f382b90912 0xa260ed8a0c80bb 0x87411582eb8492) (w 0x27fc10080a487e3 0x149c0ed824d0492 0x6f404c87d2976b 0x9241a78bf70052)) (q (w 0x1f7c2f68b7b0496 0x30dc64c852f0442 0x1f9c02e87e1176a 0x1f6c3e8819908a2) (w 0x6c43d481b30eca 0x1f5463f82d70fae 0x33cc3c387e508aa 0x1854166803302ae)))) (q (q (q (w 0x325a02ec2950c1e 0x1b8c4094b7b976a 0x13ac22586fb07c2 0x185430981cf051e) (w 0x30f460f8608976b 0xc9a100c2010442 0xa4147844d0752 0x24d4100824b0492)) (q (w 0x31aa100c5d9096e 0x2f9c12687d300de 0x804240897d176a 0x1f443ee85051412) (w 0x1f943eb812b0fb6 0xb342ed87df0bb2 0x2da428b84fa8403 0x176c266820103b6))) (q (q (w 0x1f8463f87d10bb2 0x2cfc2364201859a 0x1745bd8200967f 0x1f9463f84550faa) (w 0x1d943d482d705aa 0x1f6c3c381b30362 0x1144019815719e6 0x42c4a34033859a)) (q (w 0xbfc41884551042 0x6ac5418b71097a 0x1e34413881d08a2 0x183c14a803313e2) (w 0xb0c63f40338596 0x55e67a824c80bb 0x1dba100c26b18fd 0x322a5b8c3cb07ba)))))) (q (q (q (q (q (w 0x1fd25bdcc7503fe 0x1cca5dac1bd1562 0x2a325fec8ff17fa 0xba42664c1f88ba) (w 0xbe213802e899b 0x24622aac2270aa9 0x1104202491985ce 0x30f60738c7c880b)) (q (w 0x31a22abc4db0aad 0xb945484c698216 0x30361738c0c9523 0x1c025bbc4a716ed) (w 0x4c3a447018c36 0x2fae30c8bea8e93 0x2f5a542c61b1509 0x72c64b4bd78946))) (q (q (w 0x2b1e2528ac698d7 0x1d423a0c4a50e81 0x12b45c94751894e 0xfee25283fa9727) (w 0x24ca49ac33d1269 0x12943514933894e 0x30862e18c208d47 0x150a5d0c19b1741)) (q (w 0xbe438e4543867a 0x2e3e2518b8e8e3b 0x29521cdc0070735 0x6dc2e24a558c36) (w 0x1cde30787368b8b 0x326a62ec2e718b9 0x18745fe4c7d804e 0x2c1e30c8b0697fb)))) (q (q (q (w 0x2e9a58bc4a5162d 0xbcc4f44ba78952 0x286e2568a1a93d3 0x2f02190c60b0641) (w 0x12945234bc18956 0x271e25189c6948f 0x1be229cc4d10a71 0x129c59446f989a6)) (q (w 0x30c60088c309653 0x314a53fc00b14fd 0x13444054c53836a 0x27ae25589ea9017) (w 0x256a645c0291949 0x14055495b8c3a 0x7343a440a98152 0x1d2616689328157))) (q (q (w 0x2c9a499c4a31841 0x72c61b4b278c3a 0x201e25288069843 0x2f02190c2b90641) (w 0x128c4e44bc18b7e 0x27b625489ec9393 0x249a488c5c11221 0x12a411b49278c36)) (q (w 0x128e2518bda846f 0xa1413b804310b5 0x11a423380cf01fe 0xfa45eb85910b16) (w 0x10e30a86130982 0x2702233c8411375 0x26b40c2485b804e 0x27060ec83509377))))) (q (q (q (q (w 0x1faa5edc48917d5 0x15e426c822b18ea 0xb2c16c8c378af6 0x153463a4c97876e) (w 0x3296110820e9937 0x3292679c1ab192d 0x1f5a652c24902ae 0x1f6c63a4cf58bc6)) (q (w 0x27c42bc82cd0a8e 0xbcc5164cf9852a 0x33f611582c899f7 0x335439a84810e8d) (w 0x1f9417a83430baa 0xcc309860f0a2a 0xae429785030fb6 0xb343f381b10f52))) (q (q (w 0xa544f88ca503b6 0x4400a86a48e8f 0x33e465281d90e8e 0x15e42bd8c97059a) (w 0xedc14a8cf313e2 0x27c43ed85791936 0xedc166829519e6 0x27b61a789ec992f)) (q (w 0x92c0e582211419 0x64a64dc24d03b6 0x326c63a4cf38356 0x33fe2ea883099f3) (w 0x1754680c5030aed 0x68c0d782d89a07 0x136426d85768347 0x1452682cc75035f)))) (q (q (q (w 0x9242bb8b9503b6 0x31d4683c21d0456 0x1332685c1af1a13 0x232a686c2030b2a) (w 0xb62687c887060e 0x1d2685cd0b0356 0x42461b8ad107ae 0xb2c30781ab05b2)) (q (w 0x180c2bb4d0b9a16 0x16741f0859a8c07 0x13bc2e884351412 0xa2c47b86d50dee) (w 0x329436086e9039e 0xc1c50683a10a8e 0x1854309860f09be 0x1bc3f28c970066))) (q (q (w 0xb343ed8c751936 0x10d614a8d0b13e2 0x29416c80bf0af1 0x9240ab821d0442) (w 0x10d43ee8c9783b6 0x1f6c63a8c9b0fa6 0xa5468589f1059a 0x13341d48500886b)) (q (w 0x80c110827f0af2 0x34460ed82490526 0xb641e587470af5 0x283463585470456) (w 0x26435280151a22 0x31d464d87d5086a 0x342c4f882cd0fb6 0x10546194435852a)))))))) (q (q (q (q (q (q (q (w 0x32941d483c5089e 0x28340c585470af6 0x26435289bd1a22 0xc9c22647478fb6) (w 0x345654d83d71a27 0x294008818b0af6 0x8ac2a782d90366 0x326c21a8747141a)) (q (w 0x342c4f887db18ea 0x1d1c64b8295059a 0x1f6c63a8c9b086a 0xa5468589f1059a) (w 0x1d1e2ca8c64886b 0x92414982211842 0x10d400381d91382 0xb343ed8c751936))) (q (q (w 0x10d614a8d0b13e2 0x2fc64bc9ff0149 0x87411082d90af2 0x9c147824902ae) (w 0x1f6c63a8c9b086a 0x342c166829513e2 0x342e1e580a4886b 0xa4a67dccfb0a29)) (q (w 0x14c5de4d1784fe 0x185430989da9a33 0x346e29584cc93b7 0x2ede27d8bb70a2d) (w 0x2edc26b8d0d18e9 0x343612484350526 0x10ec281830113ed 0x1c0c47b86d50baa)))) (q (q (q (w 0x17643f385310a3e 0x80c25f84cd0fbe 0x1f9463f87d5176e 0x6fc08081050fc2) (w 0x7ac68680f5004e 0x27f4126824902ae 0xb3430a86130c1e 0x31d24fbc4350066)) (q (w 0x92426b86e90406 0x31fc04d86e69a1b 0xd3c67a46e798ea 0x175439989c3073e) (w 0x1f7c3e98505077a 0x1d943f087e50fba 0x183c046809b013e 0xcc16686150c26))) (q (q (w 0x1cca046c06f086a 0x17541de8307133e 0x32bc28287f512b2 0x1abc3558ab10212) (w 0x2340df86b90d4a 0x184c30786e70406 0x10d401982cd0c2a 0x10840ba408d80de)) (q (w 0x1f7c3f385b9190e 0x87410f85d90b3a 0x31fc3ee859b0406 0x38c06d87e10fca) (w 0x9fc149810101be 0x93421a82cd011a 0x27dc68681570492 0x10dc1f28670811b))))) (q (q (q (q (w 0x4140ea87d50cd2 0x46c35281e3065e 0x185430980f5004e 0x1f643e780330596) (w 0x1f5a06dc021059a 0x16442ee844f19a2 0xa4c1a8827101d2 0x1f9c16c819901b6)) (q (w 0x148c28f83730a62 0x23b450b875309d6 0x1cfc399864b0da2 0x141459885d50602) (w 0x1f743f18a090fbe 0x183c3f087e50f0e 0xcc16682950c26 0x39453a40db886a))) (q (q (w 0xa54146828101c7 0x10ec18387f482eb 0xa4c07a810118d2 0x175439986d102ea) (w 0x1854309860f0a0a 0x38c14941758066 0x5d435580e38202 0x5d407186b882eb)) (q (w 0x5d407186ae82eb 0x87406d809b0142 0x55c4fb84350406 0x23412481eb049a) (w 0x31fc07186e6811b 0x55c12682cd011a 0x14145c2843a811b 0x1854309860f060e)))) (q (q (q (w 0x5d60d9876481b7 0x2f3a10fc12b08d5 0x117401142818902 0x1d9416c844d0452) (w 0x12ea338c3b7077a 0x1f7c58c852d1522 0x117422d87e70a62 0x26f4226821d058a)) (q (w 0x1b9e29787db05b2 0xc1c3ea86710ace 0x12fc39d871b0c1e 0x23b4276830109d6) (w 0x141430981cf0e66 0x1f7421a87e10fca 0x23463f828f03b6 0x1be439b4671859a))) (q (q (w 0x1f5c3b2848904be 0xc143d487e70126 0x1741628a650802 0x1b9c16c87d5055e) (w 0x1f1c3e7856d0ace 0x13ac25f873b0e36 0x1ccc47684ed0602 0x1f4c63f828f039e)) (q (w 0x1f8428285d50ce2 0x2340ed87dd086a 0x184c3f280330c1e 0x32ec5484093859a) (w 0x12f402e82c508ea 0x1f6c16c84bb075a 0x19c43e98093076e 0x23b4276830118fe)))))) (q (q (q (q (q (w 0xcc30785d50e66 0x1f942828613039e 0x76c3ee84350fc2 0x237a049c2cd011a) (w 0x12f2200c8cb0a0a 0xbb417883df08be 0x13404781bd15a2 0x19c66488191032a)) (q (w 0x12ec25e86051911 0xb644d98ad107be 0x64409a81491922 0x7640ed81090ce2) (w 0xa3c0ca808f086a 0x2422047c093011a 0x280a049c6130c1e 0x6ac04746058c26))) (q (q (w 0x28242ed8a3a8ce3 0xf7c25b46e78fc6 0x267e17a82f9082e 0x1f742ed85d91411) (w 0x122467149b383b6 0x1cd44d585fb0bf2 0xcc166860f11fe 0x1f5c2448a8493ef)) (q (w 0x1b9c2f085e30fbe 0x26cc3f382b913ee 0x26ac0d884eb0f52 0x1754399873511da) (w 0x1f843f287dd0a0a 0x73c0ed808f0ce2 0xb34309860f011a 0x34a046c4350066)))) (q (q (q (w 0x32ec57084810606 0x4241578ad100ea 0x17bc0d582d90346 0xa544f880330c1e) (w 0x23e165808d1062 0x1ac2069cbf105b1 0x2d4c06941a38b42 0x20cc165808d052a)) (q (w 0x236165808d011e 0x19ba047c21b0419 0x34e13982b101da 0xa6431d829d0a3d) (w 0x26ac2fe8941164e 0x1c0438a8717142e 0x234128860f0a62 0xa6616588250fd2))) (q (q (w 0x174414b83e91545 0x179c2cf83031046 0xcc30985e1105e 0x2b8424088211062) (w 0x183c0848ad100ea 0xa544f882cb0356 0x20bc2f18b0e852f 0x12f4636881f066e)) (q (w 0x20ac14c83b7077a 0x120441884df052e 0x424568807515c2 0x27c416581ab0c1e) (w 0x133427c4297852a 0x272418085db0533 0x208c09585d9105e 0x20cc24f84930f5a))))) (q (q (q (q (w 0x1d45708481052e 0x20c44108ad10a22 0x84c134876b0212 0x140c04680330c26) (w 0x183c14a89f10356 0xa5e16587eb0596 0x23414b8c031059 0x183c67f42978596)) (q (w 0xa7616580330c26 0xeb460d847514dd 0x12f425d833717fe 0x207c56883b700ea) (w 0x20b438d88590ada 0x9a4135873b0ed6 0xb5c3f58109053a 0x27c404682510c1e))) (q (q (w 0xb2c14b8827052a 0xb2c601808c852f 0x1784251882e886b 0x2c3c01982cb0c26) (w 0xedc40f84bd066e 0x2b842b688590902 0x1ccc39d80750e36 0x14143b5829d15a2)) (q (w 0x42441882691042 0x94430782d70fd6 0x20a414a89f1011a 0x208c21a882d052e) (w 0x253c03d429d8596 0x1eb441982b90606 0x2b8424084950926 0x424568883100ea)))) (q (q (q (w 0x10d4416829d0356 0x23412880330c1e 0xa5c414829513e2 0x41c622407b8596) (w 0x28455889530202 0x2b540838016852f 0x19214ec1ab12a6 0x6ac14e8caf0486)) (q (w 0x90c07187f4853b 0x2b9a071c09b0142 0x6ac14b895315aa 0x23414e83bd01c6) (w 0x1ec046826500f6 0x21ec1de877681c7 0x64c02a8a9703de 0x99404a83b70356))) (q (q (w 0x38e046807b01c6 0x7be04f80990d49 0xa5e03d8cf10119 0x2faa071c2cd01c6) (w 0xb3414b429d8572 0xb2e2f388a6852f 0xb36463850511b5 0x261400780131889)) (q (w 0x1aaa21ac261039a 0x9844c2800f0026 0x184c3078a5a8cdf 0x38c04682510066) (w 0x38e456866e8067 0x2400780130d71 0x1b9e1308671917a 0x232192c3250a01))))))) (q (q (q (q (q (q (w 0x2aa3f4c07b0dce 0x76c14984fb09ae 0xcc281850501c6 0x23403d82610fd2) (w 0x17ec37c85fc904b 0x26ce37c8af2904f 0x22624fbc28f1049 0x1fa252dc8950b3e)) (q (w 0x38c04640338066 0x1fa4019850500f6 0x135c00781c28067 0x9844fb8033176e) (w 0xa5c4128101020e 0xce03d808d0ab6 0x99c45a89850d5d 0x98445a800f0026))) (q (q (w 0xd3c291429784ce 0x1ec14b808c8fd3 0xedc3a040338066 0x23600986ae80f7) (w 0x140c2bd80bf1a15 0x73c0ed87dd1906 0x924014804d0bbe 0xb540ff8c9b16f6)) (q (w 0x1f3413381af18ea 0x106422542978066 0x6bc0578c748e83 0xcc3e6829704ce) (w 0x6bc16a8b7a852f 0x80c124482584ce 0x99c0d78c75051e 0xa3c1338579194a)))) (q (q (q (w 0xf2c0528cf8930b 0x26140d98267035e 0x341338cc5104a 0xd3c18440df81be) (w 0x342416c43098302 0x1fba412c267035e 0xa3c124815703fe 0x33140d7803318ea)) (q (w 0x37e41280df04ce 0x26161338231186d 0xbcc2a385eb161d 0x15e428a893d18ea) (w 0x27de0ed8267035e 0x27dc5bd804d0149 0x99c0d7856f130a 0x134685498583b2))) (q (q (w 0x26142bd81d916f6 0x92412581af0512 0xaf463a498584ce 0x27dc0d9898493ef) (w 0x26164128267035e 0x6bc4c281ff18e9 0x11d453d498584ce 0x285458789f7875a)) (q (w 0xf2c2bd87b1127a 0x3f44ed4a6f835e 0xcc3c7830719ca 0x2a8e0c5883a93b7) (w 0xcc421850313b6 0xe844d1843893b7 0xf841838ce501fa 0x14468a847f1076))))) (q (q (q (q (w 0x2942598011009a 0x276c2bd83b7017e 0x210c0d786150c26 0xcc41c806f0f1e) (w 0xc1c551857a8873 0xd3c6148b91076e 0x10e441e81250912 0x73c3d78a6f1072)) (q (w 0x2114426806f1086 0x151c2a781b10066 0x31d464d8c6b1842 0x99c0d781d903b6) (w 0x261406f8297104a 0x34441108c20852f 0x1fbc13381af18ea 0x9341248033013e))) (q (q (w 0x270221cc26702ae 0x2fc05280070e8e 0x8841498579141a 0x20940d7843918ea) (w 0x934124898501be 0x37e133829702ae 0x9ac10082cf0fd5 0x37c088429781be)) (q (w 0x1fac1678c7e8223 0x37c4f880af0873 0x10e606f8438904b 0x128403a8a15096d) (w 0xfac2bc854d0a9e 0x72c30781b11506 0xa5c06f82cf103a 0x148a4c2c439104a)))) (q (q (q (w 0xd3c52b47058e0a 0x28ec2e787d30e66 0x140c1db83cb16e2 0x17942bb85790fc6) (w 0x1854309860f0bbe 0x1f943ef87cb13e2 0x32ac3e949a38fae 0x2d641db83cb16e2)) (q (w 0x270c47b85cf0a06 0x28ec2fb87450e96 0x184c30785e50fc6 0x1f9c3f287df0c2a) (w 0x15342a787e70912 0x6c43d489a30a5e 0x10e4412829713e2 0x1f5c08880df0f96))) (q (q (w 0xb3c4194111930a 0x17ac08842978fce 0x2f8a06fc0df13e2 0x173c40f85030a0a) (w 0x1d2c36d88f7158e 0x2e3c2fb88210e8a 0x208c2988489024a 0x17a42f5882b099a)) (q (w 0x20b42bf86130c1e 0x27c43e5829701be 0x27c461181b10f5a 0x31b41db87008223) (w 0x1794415882f0873 0x20b439d871b0bd2 0xaf416c825101be 0x330240fc9f10fd6)))))) (q (q (q (q (q (w 0x2b3c03a8947051e 0x14144108829097a 0x173c22884550a06 0x183c088881f0ba2) (w 0x37c41689f10c26 0x2162088c81d052e 0x4443c6481f8a0a 0x4942448b8e8223)) (q (w 0x162c2318b26904b 0x446088883088c7 0xa5c08883f31061 0x167c460411193e2) (w 0x19ea14bc8bd1172 0x4c35c89710b3e 0xfce14b8009001e 0x147c07d83550b89))) (q (q (w 0x1b8c535818108d6 0x1bf437d86f5124a 0x8ba2e2c0330c2a 0x154e2a986fb80d2) (w 0x141c0e386a706da 0x13042e284eb0a12 0x1bc29884891192 0x234445381cf03b6)) (q (w 0x17ac08e82490496 0x32c13d82ad0bd2 0x7fc10986130d72 0x1f0c436881111ae) (w 0xaf41308b7a930b 0x440068bbc9347 0x15a432e871893b7 0xde307825f006e)))) (q (q (q (w 0x1a9c22c83c11439 0x16ac2988037038e 0x1dfc46787a30b5a 0x21a440688db059a) (w 0x1354309860f11aa 0x169c4c287a4806f 0xdc51d859f0b4a 0x76c2f4855306da)) (q (w 0x37c12481cf03b2 0x6c40cc821309aa 0x268c4ed82d90366 0x98415e81ff052e) (w 0xde08885e507e6 0x3f4228844b14b5 0x249439981810baa 0x130427586fd11da))) (q (q (w 0x100446585e911a6 0x73c0ed828f01ce 0x183c04f824912e2 0x1bc08e86150c26) (w 0x16963d388dd11be 0x294003800b1779 0x1f9c46c85a50cbb 0x268c4ed824b006e)) (q (w 0x7fc16c81990366 0xa5c1f98261057a 0xde08885e501be 0x268c4ed865d0495) (w 0xb640d981ff0396 0x169615e811104c2 0x173c29884891465 0x233c46e87c1114a))))) (q (q (q (q (w 0x183c46a88db059a 0x12243dd465d8c26 0xc040498985913e 0x12dc228845f089e) (w 0x1cc423540938902 0x2c9c46188a10c0a 0x1ccc47686db0c2a 0x261250ec7351356)) (q (w 0xca2049c0930a0a 0x2872194c4b70896 0x2a5446640938126 0x232a4c2c613118a) (w 0x23b44c286050126 0x184c30785d10e66 0x14c42e284ee8127 0x234445384890982))) (q (q (w 0x237c3d287c31192 0x24c3f288d710da 0x114422f844f0602 0x32c073865d0652) (w 0xbe417783c302aa 0x17a42a985eb05e6 0x9240e781db051e 0x6cc03785a5013e)) (q (w 0x4744ed81990362 0x7fc4d182d90496 0x72c1098261057a 0x4442f280df0c26) (w 0x1b9c63a4093806e 0x90c21a4155917a 0x130448b432998ea 0x22e445688b10a0a)))) (q (q (q (w 0x183c0e78329116a 0x2c4a194c1550c26 0x285c3a989ab08c6 0x13042e787330e6a) (w 0x227445688b10a0a 0x183c45a88b91182 0x30f422344638c26 0xea408782ad08a2)) (q (w 0x6fc4a78c6d197e 0xa4c33d86af0d9a 0x26bc16984350cde 0x3c009825105ae) (w 0x118c63a80090156 0x179406f85e90652 0x24c0aa81cd006e 0x17a423143298222))) (q (q (w 0x994052843488c7 0x118c63a8009001e 0x179419480df02aa 0xde04980370222) (w 0x2400780130385 0x17ac01b415589ae 0xca60ed8bb6806f 0x55408880df006e)) (q (w 0x4c0de40378126 0x2352049c1cd001e 0x229a088c8d90b3e 0xeb2231c7c30912) (w 0x12d42a9cbdf05c6 0x171628285ce8b4b 0x47e090811f0c55 0x2a14302ca450e01))))))))) (q (q (q (q (q (q (q (q (w 0xafc09e82ac8cbb 0x147c5d487028cdf 0x184c3078a090a0a 0x290248bc7df0a62) (w 0x10e24c2c6130c1e 0x1ea40d882d904a2 0x26ac38d8b270912 0x37c3f087350e76)) (q (w 0x12e40d9899e8873 0x112c0738c3d0812 0x2edc145828f055a 0x14143ea87dd17ba) (w 0x173c22884550a06 0x28ec3eb84390ba2 0x17ac3ef84cd0fce 0x17943f185e90bbe))) (q (q (w 0x1f843c386130c1e 0x31fc15e87e501be 0x1f4a4d1c0330f9a 0x1d9418e825b1456) (w 0x140c0d984f90faa 0x17442e787dd08aa 0x167c2988439122e 0xb643f387e30fae)) (q (w 0x177c2f285eb1a36 0xcc3e686130c1e 0x1f9406f87e10f0e 0x1ea221cc7df03d6) (w 0x1f2a48bc7d70912 0x7fc10d82070872 0x1f3463f82bd1346 0x11545eb42078066)))) (q (q (q (w 0x268e2a785788873 0xe0a4edc25b0ec9 0x15c1d8438399f6 0x2cb45f54a1d809e) (w 0x14142754a2b8c32 0xedc1d04a339412 0x29161e5857a9483 0x72515c5bb1455)) (q (w 0x30e42fc401d860e 0x14c430d859f0a0a 0x1c86390858c94af 0x331c0f58a4f0475) (w 0xae40958aad0f3e 0x1d84081825b0f1e 0x25c04887a10f16 0x2d1c1d8890300de))) (q (q (w 0x1e344bd86150f36 0x1e142538787152e 0x2a6c5488387093a 0x1e645668af108ba) (w 0x12c424087930f36 0x2b643c54a6f895e 0xecc23b8363013a 0x1e5425587870aa6)) (q (w 0x2e3223bc7970952 0x25dc1d68a9b08de 0x1e5c3cc831d0922 0x1e4c3cd84ab094e) (w 0x105c5c68af088df 0x1e6c0ac89770702 0x30543c54a958f26 0xecc1be80971536))))) (q (q (q (q (w 0x1e4c3cd831d12f6 0x11bc3c38a95143e 0x12444b382fe86fb 0xdf4578846f891e) (w 0xdf63c9879b152a 0x1e5c2558b6d0f0d 0x12c419b847692cf 0x123c17f837d12ce)) (q (w 0x11de24887930f36 0x11dc1898a9b1229 0x1e4c3cd848f05fe 0x29bc5b644778922) (w 0x11dc3cc84a70f0e 0x11740d58978922b 0x1e1c48a87a712fa 0x11dc3cc8af1094e))) (q (q (w 0x1e8a23bc7930f36 0x19745f5879f0bc2 0x167c2f287a2922b 0x245415c878f0b9e) (w 0x1c5c38c89ab11ee 0x2456308860d0ada 0x2b5401680531769 0x92c12681950326)) (q (w 0x94412d878d0142 0x1e943c38505122a 0x1e643d38785094e 0x25f43d084990ec2) (w 0x5641e684b312ee 0x11dc1db83c70796 0x1e6c1c7837d0f3a 0x29d2016c4810f26)))) (q (q (q (w 0x11cc2568787088a 0x1e542548797159a 0x124454d8b9d005a 0x1e5c3c9879b159a) (w 0x1e5425484ad0f0e 0x1e1c54d8587005a 0x12a425684910f2e 0x1e6c0168795159a)) (q (w 0x4c3c5402d8f26 0x1e6c004879b001e 0x3c00486cc86fb 0x6fa239c8b10026) (w 0x1fd223bc0130012 0x21ec009800f0012 0xfc01988188b0f 0x206609187b68f37))) (q (q (w 0x18d448ac1850e92 0x7d452689368c6b 0x1a1c49b49678066 0x20f44f6883a943f) (w 0x27b642288491086 0x293601981f514d1 0x2d1240cc12f1031 0x1fba534c00b1552)) (q (w 0x84437d4a6f82ae 0x1bee04088828423 0x182416b84dd0971 0x1aa54ac5d90aee) (w 0x1ae0bb81710096 0x5c616b85550975 0x2a8e002800b19d5 0x2aa6095812f0f51)))))) (q (q (q (q (q (w 0x2ab625284a70fa5 0x1e3c3e680fd1075 0x194c5358520959b 0x1ff40fa8749069e) (w 0x119c2c38c7f16e2 0x3c009800908e6 0xf2c0d58c750fd6 0x5c42bd82d90332)) (q (w 0x2a5426d852f0a9a 0x5c62ee85df0bb6 0x1d22301c2d30c05 0x24b6019823b125a) (w 0x2aba54ac00f002d 0x1ddc1a7812b0102 0x25f455f889d0f72 0xf2c1eb849f13a2))) (q (q (w 0x1fac23981cd08ce 0x12042ed85dd0bbe 0x15dc135826704da 0x5c43008575076e) (w 0x2435541718c06 0x22b4301c00f0026 0x19ee009867a955f 0x258611d8961073d)) (q (w 0x24b2573c4551651 0x31643394af180fa 0x287e50f867295e7 0x238258cc3cf0af5) (w 0x288219ec335067a 0x186c30b48e1895a 0x69c16c4a218066 0x2cc620e85b8834f)))) (q (q (q (w 0x81a5a3c6dd0ea1 0x1a3c3974b53859e 0x16be14282790b5e 0x1a3e027804918e5) (w 0x17fe25c85ff19b1 0xb62397c53119bd 0x9a416c4b7b84ca 0x186c1de865e970b)) (q (w 0xdee1bd846a971f 0x2eda51bc01b146d 0x1f40c24b91839e 0x2bc25dac12f173b) (w 0x16b46544af183ea 0x7c0eb4bdf8b3e 0x25625f1c2390476 0x199c5f1413d827a))) (q (q (w 0x298428f46678c76 0x24661b1891897e3 0x1ed2601c50309f5 0x2fc45104c238246) (w 0x1f243394bf18a62 0x289e51385f88f93 0xd844b24c378a3e 0xf3425e4c399322)) (q (w 0x17f428d846a98b3 0x2f3e5e7870098db 0x27a2639c2c30ff1 0x25ac0c44c838786) (w 0x2882648c033054a 0x1b745634c9b8e36 0x10342d84cab9726 0x5de20f8176881b))))) (q (q (q (q (w 0x12ec30485db0aa9 0x16c632d8b928aab 0x293232dc2c50ff1 0x14d44054caf869e) (w 0x28541c382fe997f 0xd1c2be4cc18af2 0x2c661368b18868f 0xa8601981f50541)) (q (w 0x33464a9806f0479 0x2b4a66cc2590df1 0x4ec09a8959013a 0x4ee53a8953009a) (w 0x10362c6840d0b21 0x71c26185a30b19 0xf7425d44c38dde 0x6cc5d14ce38352))) (q (q (w 0x330620d8cc09747 0x2252675c4c117e1 0x1c442a04cf18b76 0x144c1ed857a8a83) (w 0x63c08e8c2687b7 0x24dc11c806f039e 0x1a1c31b81f50066 0x2cac5358522831f)) (q (w 0x15a2388ca0f0982 0x2143a44a0f8b8e 0x299e1a78a66984f 0x293e0fa8a4f126d) (w 0x33d63e0859f0f89 0x33e62df85c311b5 0x33ee183891111a1 0x191267fc9c50ea1)))) (q (q (q (w 0x3c23b46458da2 0x47c3584477839a 0x342e2dd86729a13 0x232233dc8b90cf5) (w 0x228a67dc8db19f6 0x2902686c7bf024a 0x4ac3d94a418602 0x13442e64d1190ee)) (q (w 0x50409e4d1589aa 0x240098a94827b 0x50c09f87f4952b 0x347e52888d09a3b) (w 0x2382690c5bb1105 0x15b2470c2db05ba 0x33c444b4d238a72 0x543554cf199f2))) (q (q (w 0x14c44404cf98022 0x4c35a4d2590fe 0x201a35ac00f0012 0x2321ccc3990856) (w 0x25d2046c00f0012 0x10ae40488b310ca 0x4c609881330c51 0x2d9a099c1cf1925)) (q (w 0x1c145bb480783ea 0x8ac2bb470583ea 0x2dde67d888496cf 0x324e3e988570fb9) (w 0x1a8e43f86a31185 0x173a67dc1230309 0x286a693c7e51476 0x1dea50dc34f024a))))))) (q (q (q (q (q (q (w 0x34a642287df176a 0x34ae3e98bb50ee1 0x230c46685c511a1 0x211c2e2884a9a5b) (w 0xb143384d2f9086 0x324e64987d49a63 0x229a4edc9db0fc1 0x234446f87c317c2)) (q (w 0x48c3754d339096 0x237c3e187e51a6b 0x24dc43f4d379096 0x7d44664d399072) (w 0x1d243f34d3b908e 0x96c3c14d3d909a 0x1f9c49387e09a7f 0x315c4234d418f9a))) (q (q (w 0x220412d877098af 0x1af635e839e9a87 0x22126a2c6870475 0x48c3b14d478b7e) (w 0x35264c1825b0eda 0x352e28181cf09fd 0x2282611cc231075 0xd543134d299a52)) (q (w 0x353615e8b848c4f 0x17ec066840f0b5d 0x5943af875102ba 0x19344b489c51356) (w 0x1f40ce8c050ca6 0x309c3c340cd8572 0x103e3ca87990f1e 0x16be16c82690ce1)))) (q (q (q (w 0x4c00780090ff9 0x16fc07e87a49a9f 0x354e09180e09aa3 0x1dd2046c8b50119) (w 0x24326aac76d184e 0x15b411e8511036a 0x22746a7490d84b6 0x249432087689a9f)) (q (w 0x69e13481a68ed3 0x69a54ac7771529 0x1f40c34d57858a 0x1f43b04d5981fa) (w 0x1f5257fc18515fe 0x5926adc773173a 0xf2c2bc41138226 0x357e2df87f89abb))) (q (q (w 0x1f1444380851809 0x22645d087c49ac3 0x351c43a4d638f4e 0x229c2df88889a8f) (w 0x1f0c2df87b49acb 0x1ed45f088909acf 0x21dc04087749ad3 0x34cc2df8d689ad7)) (q (w 0x35a66b2899d136a 0x235a6b6cb070cf5 0xe7a6b7c8930b7e 0x35c623588771ad6) (w 0x34964438d250bf9 0x226444b8a5b0bf5 0x5cc21180f29ae7 0xb0c5d6416d82da))))) (q (q (q (q (w 0x108e161867a82e7 0x5ce3de817308e5 0x33c25d6c2c31a9d 0x10742254d758bb2) (w 0x60c04289209aef 0x70c60d4d79830e 0xc745c681051862 0x22a2618cb5d1642)) (q (w 0xdfc2bc4d3d9a7a 0x9b46bdcb0312f6 0x306c22643cf879e 0x6b60d68ba49afb) (w 0x319c5d2c59316c5 0x137c590831d18b6 0x96c3ba4d7f8bc2 0x5ec097823b1146))) (q (q (w 0x36063438637054e 0x3602694cb531a51 0xd142264d8183ea 0x1db21a2c03b004a) (w 0x60c03e8775025e 0x4340e14183830e 0x35b43384d83820a 0x16f44634d6d902e)) (q (w 0x2d4c6bc4d858b76 0x34de69b88d09af3 0x1dcc6c3c07d1425 0x170446d4d8999e2) (w 0x33ae2e08cea9b17 0x1e026c6c34908fd 0x21da6c7c77f0b76 0x36465a988391a56)))) (q (q (q (w 0x2c8c22684150789 0x137c590831d18b6 0x14429643c5937a 0x15dc16a84f30186) (w 0x1841048547045e 0x18613681af001e 0x24f417f83f9089d 0x151c2bc857707aa)) (q (w 0xd1403081bd0026 0x6bc4de81dd07b6 0x2c1c44a406184da 0x236458388d4868b) (w 0x220c583888687ab 0xc7462d8d7c9643 0x21340fa88d29afb 0x2da448c897a9b27))) (q (q (w 0x306c5b18ced171a 0x137c18e8c5b17ba 0x33ac46b4919976e 0x236c46488d11a3e) (w 0x15c2675c84b11be 0x35f26cac35103ba 0xc46284d7d89be 0x1134018c27d06a2)) (q (w 0x2fb26ccc44b1b2f 0x362c4644bed8602 0xa3c5db4d859b0a 0x2c8659088849b17) (w 0x235a1eac3d511ad 0x22126cdc8d50b76 0x17044624d219a42 0x48c15245c191aa)))))) (q (q (q (q (q (w 0x36764258d1f0f86 0xf1662483cf0789 0x226a1e7c5050909 0x13e244dc8811b36) (w 0x26b440d4d9f99ba 0x246648c8d7c9b43 0x16de26e87410b6d 0x30c23a0cb231891)) (q (w 0x1dbc49c4b2387fe 0x1f5a618c23113b6 0x1f45274d7d8bba 0x260c3df877d0572) (w 0x2d4c46c8847119a 0x3696113826e9b47 0x2fc457984bf1721 0x308c6ad4bf183ea))) (q (q (w 0x49441e4da796a6 0x36a60c289150f5e 0x15aa6d5c5bb0cb1 0x48c0664d239a46) (w 0x212c3c087c3114e 0x2cdc69b40cd91be 0x1f467d4b3796a6 0x2334088853c9b5b)) (q (w 0x14c4659453d91aa 0x230c2cf8c789967 0x31e646288cb118e 0x36be58e833b0f6d) (w 0x2cba6d8c5dd1079 0x254411d4db38a62 0x1ad63dc86b492a3 0x17ea6dac5bf1121)))) (q (q (q (w 0x29741064db78b8e 0x29760438c4a841b 0x313a5e1c1071785 0x299c3d94c4b8116) (w 0x13f26dcc7b70f7a 0x165c14944fd8b32 0x9ac5b382d88b33 0x29c60b89b896cf)) (q (w 0x1c55e4c17809a 0x36f6026815a9b77 0x30c06383410075 0xa3c0e18bb68077) (w 0xcc24240c38202 0x1abc6dfc5050683 0x370635586b90fde 0x1fbc4b88033160d))) (q (q (w 0x229a6e1c6ad0d72 0x237c3e188db02ba 0xb0c4ee4dc59096 0x64460b819493bb) (w 0x18c0b64dc78216 0x30c5db813702aa 0xcc6b64063851e 0x1240b682c308ce)) (q (w 0x2e646e181370326 0x36ec63181949b93 0x27f40e44dcb8216 0x22126e6c101051e) (w 0x1dfa6e7c7810102 0x25c0cb46fb8df6 0xa4c15581969ba3 0x302a155c1dd18ca))))) (q (q (q (q (w 0x2840f74c0b8bb2 0xa8e01982a283df 0xa9a152c0330549 0xcc3af42a78066) (w 0xbde17b8cce8ebf 0x215a49bc033126d 0xbbc4f448578952 0xc86019832093d3)) (q (w 0x2daa361c2fb0d85 0xcc5a04b6b85de 0x27262e189c89683 0x332a31cc5bf0c71) (w 0xbbc6414ccb8c3a 0x293e0198a4e9907 0xda506c1af1419 0x10544cf403796a6))) (q (q (w 0x19d60db8674933f 0x2f7a493c033124d 0xcc48a41bb8376 0xdee019837a922b) (w 0x286a5dac2cf1769 0x35244ed4a1b833a 0x1506269854097bf 0x2ce2667c1071b99)) (q (w 0x18646424b398066 0x1f2601987c8990b 0x572484c5bd1211 0x170c251415d8066) (w 0x170e2608a568947 0x1da22d8c4ad0b61 0x81c6a04769833e 0x14f62de853c94af)))) (q (q (q (w 0x348a1ccc4a90731 0x16ec2614d238c32 0x10e01980428987 0x1b0a56ac1ab15a9) (w 0x129466b46c385de 0x6ee26a81ba894b 0x201a5dac4a71769 0x186c32f48078066)) (q (w 0x33060d78cc08cbf 0x26e200ec4a90039 0x40c0c882ab0296 0x4040df42ab8216) (w 0x29dc47f4cd7820e 0x23126a0c88110fa 0x70229ec8d70a7a 0x24cc4294d49812e))) (q (q (w 0x18e216dc2db10d2 0x1e8446b88930222 0xb64112826e9b9b 0x4e415f8b9902da) (w 0x375615e81a69ba7 0x30ee42d802b1875 0x15e26ebc22108ed 0x16fc3b94dd98a9a)) (q (w 0x376e6a38dcf0102 0x1e026dacdb511a1 0x19c26eec7730b7e 0x62c0b84d5f9abe) (w 0x271451e85189bbf 0x1734271858a8a33 0x1b443a988f71266 0x138e1f487450e96)))))))) (q (q (q (q (q (q (q (w 0x9441db85030af9 0xc1c49b885709d2 0x247c42b4de18102 0x9de15d8276923f) (w 0x167c03e885f0f4d 0x378e5a98a3b196a 0x1e843be8d590fc1 0x1f442f4d5996a6)) (q (w 0x37963b1878510bf 0x14c459381630bf1 0x379e2f588a882c7 0x33c45a98de3120d) (w 0x37ae2f3883c9bd3 0x1f8c3bf885f0f45 0x37a66788b531bd2 0x2d4c6f483451131))) (q (q (w 0x1e9442f8896868b 0x2d4c42fc7e50f02 0xd161a28ded99e2 0x48c3cc85eb19c9) (w 0x249457f8c051bdf 0x1e1c3b0807d0ce6 0x37c65a984550f0a 0x3ec1df8d091ab5)) (q (w 0x19cc6c48769124a 0x115c22c807d04b6 0x1ed43ea87731126 0x1e5c3fb888b10a6) (w 0x2d4c6f683451be2 0x5743eb434599e2 0x1d446f78afe9a13 0x24ac21689ad0dc6)))) (q (q (q (w 0x11543b0807d1426 0x1b5e36b8798885b 0x1e143c3842d0f4d 0x33c45a98de908aa) (w 0x36265a98b06885b 0x12342c782771ae5 0x1b3c358868d07de 0x484091811f0c52)) (q (w 0x115c22c8d5b180a 0x3dc4d687450e4a 0x24043ab8d8901f6 0x1dcc03e8a131256) (w 0x296c3da87d5112a 0x22643fb888b10a6 0x33c45a9842d0f2e 0xfbe2f38dc484ef))) (q (q (w 0x6c40d9827710bd 0x6ac5a9819919e2 0x1f345f087d6885b 0x1f7c346c5e50bc6) (w 0x19cc31b85e10fce 0x1db2367c7a916a6 0x26b40c3807d0bca 0x179456647259256)) (q (w 0x26b457f81230e4a 0x1b3c5a9892b1bca 0x6ac21681b10366 0x11543d347258332) (w 0x222e2f28da690bf 0x1c945a9892b135a 0x10b40d581990d9e 0x34da367c1b30362))))) (q (q (q (q (w 0x61c32989690bca 0x17845a985bf1aa2 0x178c6b4472580fa 0x178432989690bca) (w 0x26dc6ee87251116 0x10b40d881b30d9e 0x35f2216c1ab0332 0x1f8c49586d917ae)) (q (w 0x37843e946cf96a6 0x1d9412889db1aba 0x23f418281a28e4b 0x1aec1ab83e91266) (w 0x8ec04080730c56 0x337c29783730e4a 0x1f3c3e38a090e22 0x1e1c22a87650fb2))) (q (q (w 0x24ac36c86c50faa 0x298448786730d0e 0x7d45a987e30c2e 0x95c0f440738fbe) (w 0x71c28181cf065e 0x1404314862b0d62 0x120c15a82b109f2 0xc043ee8355069a)) (q (w 0x1cc23688130f92 0xfa4554893303ea 0x17742ef87d70f9a 0x1b8c36780f901fe) (w 0x1f7c49586730db2 0x1f1c2168b53099a 0x6c43d487d90f9e 0x1e1c22a81b30eca)))) (q (q (q (w 0x6ac3f187d50fca 0x10b42ec842d0bb6 0x68e48f885880e7 0x1db20f4c5df0859) (w 0x48c56683059b0e 0x369c57f8de5065f 0x7a41aac92b135a 0x2d4c0cc81b10366)) (q (w 0x2bfa039c0730356 0x24ac6f289ad065e 0x35d403941e996a6 0x8d42754073885a) (w 0x2c7211ac4c10a3e 0x12045a4432f81fa 0xd565a98354885b 0x1dea315c2b9149d))) (q (q (w 0xa940fa8d3b04b6 0x1b3e157865312d2 0x1c4603e825b149d 0x23b450b82351201) (w 0x8d62988ccb0e2a 0x26ac3de8bdb1141 0x23fc2828735046a 0x138c5f547258b3e)) (q (w 0x1c943df88a30912 0x128c43e44e38b3e 0x1d1432e83b7077a 0x230c44f8c790912) (w 0x138c3bc87bb118a 0x1c96282823489c7 0x1e743d0888b8f3e 0x128a271c4e308aa)))))) (q (q (q (q (q (w 0x228435185f5076e 0x14144a78ccb0ada 0x122459344a38da2 0x128c3dd88c3113e) (w 0x1cd439d89ab0e36 0x128e2cf85d10e66 0x128c22a888b0f39 0xfa42448a9e8947)) (q (w 0x23343df88a31b9a 0x33c42cf84e30946 0x47413882ac8947 0x1b6c3a984690b22) (w 0x2e241db856b0e2a 0xbfc1f485310982 0x229c23188c911a2 0x72c251886f11ae))) (q (q (w 0xb64128826f0436 0x374c65d8ad119e2 0x128e11880730bd6 0x11542448303160d) (w 0xdf435a86711a9e 0x128a271c2af057a 0x374c2f584e30bd2 0x23ea251c23100e6)) (q (w 0x222e5c485d5076e 0x100417f825b08aa 0x237c3c187a711b2 0x222a47dc8c110e6) (w 0xbfc22a825b059a 0x1e8c46d877f11aa 0x23ec25188b910d6 0x17ac6788dd31976)))) (q (q (q (w 0x128e0398ad10462 0x141411a85e91121 0x1dcc447889304b6 0x128c44c8897112a) (w 0x2e2422f423599e2 0x254a445c4bd0947 0x13ec27c828f0752 0x32ec28b888b07be)) (q (w 0x8d42f484cd1ba6 0x1cc1188ad10bd6 0x23ee1ef888a846b 0xcc3ad491f95a2) (w 0x1e9c42688a90872 0x28844c489368eb7 0x212446e88d5119e 0x224c3928890953f))) (q (q (w 0x2c1a5edc899111e 0xabc5158d51997a 0x94462b82d90066 0x37345a087329ab7) (w 0x17b26bac847118a 0x11541a04d7d846a 0xd063d3884d0802 0xe9c6dd815b0325)) (q (w 0x86c1d3c52d06ca 0x8741d34d8984de 0x25fc6c482d90592 0x2b4465d888b07be) (w 0xd9c5c081c8874f 0x5b409b852d05ca 0x9bc6d282250436 0x2c1c40b436785b2))))) (q (q (q (q (w 0xdf4338803308aa 0xd9c1618c7308ce 0x2b446be83a71732 0x8c4265823500e6) (w 0x210c392884486cf 0x1e7c6648700874f 0x241c38d845108aa 0x167c1d380331442)) (q (w 0x34fa1a0cbdb0682 0x33c467583411ab6 0x20ea1a0c2311aea 0xcc18183a799ca) (w 0x179c1a043039456 0xd0611a807306ce 0x115401982cd0909 0x225446d884911aa))) (q (q (w 0x8d467883410f46 0xd9e6c58a748683 0x534392c88d1b85 0x25625c0c39b06ce) (w 0x2b6c1b38b81029a 0xd9e26685ed0736 0x333c65d809711f5 0x2b440c98a7502da)) (q (w 0x1e1247dc2d9044a 0x1b5e22a8ce50dae 0x2e063ad859f1336 0x212c1f480331611) (w 0x237c584c8a708c6 0xa3c27f83011702 0x32ec0ca851701ea 0x4742f38137009a)))) (q (q (q (w 0x5725c0c39b0e4a 0x1ed437186370e8a 0x4dc49586731202 0x20ec44489590066) (w 0x33c447d8b811132 0x9bc1b385e70736 0x1cc11a834105b2 0x12244e7415d8462)) (q (w 0x1ccc3d7883d0db6 0x167c58385d10066 0x1b5e2cf86d691f7 0x262c51048fb91f6) (w 0x23ec46b884b0066 0x268601989a09317 0x28aa4e7c251109a 0x2f6e15c8b818912))) (q (q (w 0x20ec44487b50066 0x1bc4e7898b112e 0x2e6456a811d039e 0x9440ae8ad900ca) (w 0xd9c2f38cf105b2 0x57603982350682 0x55448f82c31975 0xa3c0618bb7012e)) (q (w 0x5f2061c19314ea 0x23ec584417d8066 0x23ec3ad88de91f7 0x56c026819501ea) (w 0x4dc446475b823a 0x2e023adc75b1b92 0x222463987b50066 0x247e44c88971076))))))) (q (w 0x96c4d0498b855e 0x1bc3c1884d11b2 0x2e6456a81cf11f6 0x4744c5875b00ca) (w 0xe6c678815d0186 0x8d41a083670bce 0xc380e6 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,14647012050793696149510),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(14,31243321883028425265602334552935341232991144263714),(17,7674746351356409421964),(18,1630345),(22,14831837208),(23,14630510679),(24,73148498539327906729279638),(25,516155),(27,138551015751743),(29,6493974569610265067654),(31,95663820357678),(33,276898478962457506218146157910980581873304173252198425),(35,126033247002113479417102347),(46,103914453311518),(48,72846451641945773896286353),(49,4868350289999967943584164521066630),(50,91270203826323),(53,544755279439118145865691332752),(57,963858839534026799),(58,918844286824349742),(61,100953017158786137765634127),(65,102816014876718),(69,968361340858146959),(70,16107536496),(71,837766849148313738),(73,125355869659270),(84,927837191354318991),(85,15302287532),(87,132503701921952),(97,41875590804624835955757636408509710383),(98,16616688715103144019930474951534026758),(102,2810190652146528888636525638670177915852152863),(105,129359342861336818607169561),(108,129660319644891343849947155),(109,299615645461891783585207672854),(110,66498742345056558871912588),(111,16174530623),(112,316948316837003108563388940310),(113,126455716896870),(129,968376734960574611),(132,14429708351),(136,9298249016208954138736),(137,5760432135305116150217077826986007),(143,123615100178952994481725446),(147,703177750965524787600633831443),(152,122407096840672632358789126),(153,127008760193063),(157,7895922622210169888854),(158,7896048723000072126550),(170,1859756),(171,96768768655499),(172,1026937277300465858),(177,63140926257734355484296113056148332571),(180,8080547694432385982598),(182,6936696433977169428620),(183,87971601793039),(184,16980517096),(185,1053939079559594012),(186,88521289482256),(187,66498926925102680015872140),(190,1562819447361355835),(193,47524322875161557932398246693529968662),(197,128108541436054),(199,1072104436920664117441204715567),(209,21269940102366527826526793113729638414),(211,103365704147089),(214,11611119761),(215,16175112368),(221,37783396502000237560561704),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(227,14905419600110310195234),(228,873793445264703622),(230,1597612),(234,1324083581899038726),(235,1324114368224616454),(239,8892375604000108069040),(244,2386432932579183183576818050589804025302220831),(247,932341339932188702),(253,10994520702001000833034),(254,10994736881380184383498),(256,132503030710302),(259,10603716638),(262,6862972516324592582815),(263,1053944578930204810),(264,321265438430319699119964784956359499186314),(271,104575551798932479471476765),(281,8620303888645783627377463232553007),(282,41875590804624836988842867327620595759),(283,1022577161913338461127598268463),(291,995415928669397190),(302,309520677302469803284835729470),(315,343044839344005356263528799137420965961760),(316,1378164161628233746),(318,126457998590099),(320,10738180177),(324,8892393618396201476263),(331,138554707320949),(332,1089999768255258822),(333,16617195862012337906097615703833329682),(334,114852565094406981989916701),(336,316948317316762585062955171887),(337,1414163272303001626),(338,1414163272302936090),(339,1414162721943142426),(341,8523413693779649233055),(357,15771566170),(358,1089997561312190569),(360,972895731106570441),(365,12618662935181008764995),(367,2028466291749516060052333485178886),(373,8892393618396201476266),(379,1135039612953878729),(385,529894556476985855123976323132),(386,253194009689542956831192558909989601927190),(388,17780331215455261638169468966365478926),(389,1085496716772638893),(390,12027664488512367419398),(391,12027736546106405347334),(392,12027736550504854511622),(395,1085481323139809415),(397,68916704772860842610278535),(400,37783322706010695080042525),(402,8523413693231168536710),(403,1035941177416278150),(404,131956899332271),(407,708130115437997659825648148505),(409,127243279833567804797796360),(413,10551947470165694996502),(414,1094495120404390089),(416,41875590804629673688245505824635207727),(418,343044839871486655847777896477364146528288),(419,72846488431829688939323532),(424,1089973375546343570),(426,291312613840232322213967047191135502204959),(427,12175256455500821782538),(435,41875590804630883241502140031332245598),(436,1053962173263995018),(437,1053962173398212746),(440,1630361895557636173),(442,13429788193594314203180),(443,1040450275608510665),(445,232760536037143348928926007322),(446,1409048),(448,1026942225639678146),(449,76171219033846935994106028),(460,454638512247895626048990677272497998127166),(461,1089998115900219527),(467,117660227149882),(482,40047740028864455664509108767893471382),(484,1085481323207401670),(487,316949224417041257691215495230),(490,76171255940778802958499902),(493,1085494517279621265),(497,198094285153421644000561152017),(501,1085492868750647490),(503,4237612590693947576737298283598975930479657022),(504,8892357568158705770669),(505,138554706854005),(509,104576695564619044209549341),(512,1135033558256984169),(514,119861331779735),(515,1089988771796639890),(516,1089990970819895442),(518,7545972485668620737230982064013362),(519,708167596529302829295919693848),(529,133053591822450),(533,594245071879327059109264850984),(534,14496276561),(538,125356205269134),(540,103367622207080622914215958),(548,62871780463815627778564240),(561,981870489063325789),(563,12483657786),(567,69823878793458374527279298),(569,15704883306),(571,15302230187),(578,38690090871215908245405758),(593,977398780843851936),(594,12765628834750780792858),(609,549957784193497929607120731413282958934050),(610,194621209362531),(612,13959954525),(613,16242229475),(614,16242262243),(622,16443654361),(625,539798985773187504920960155735),(638,73450803871286449283686566),(650,15638249672),(651,16108036296),(652,567612258207651305079697460745479079551058),(659,127008090284167),(668,2535600816102142132265419658395682),(669,118761684885527),(670,916151800327122249307646722098),(671,13429734148749316948012),(672,307042983687456028022492430370),(673,9335137988668561154249),(676,8670987641972487217325),(681,8486479672687237652682),(682,9335151500565008490656),(683,1135037413930541228),(684,1135039063399211180),(696,675620217716523094),(704,316950433269073898775002087484),(707,13825835086),(716,133604824105110),(722,8486479672687170502817),(727,103364831617144),(728,316948316283600786352102391825),(729,34457559077345611443757074),(730,16913441010),(731,134706416509078),(732,16913440980),(736,1090003066655006832),(737,2535600816706752625042970483589167),(738,113643749955258445951017063),(767,1103501769970024604),(769,126459139424358),(770,14056981996249687916592),(779,1909596618668884030),(783,1819525176280154224),(784,14351864145614343323654),(785,8486466158039661658246),(786,14499438098204019736582),(787,1052281375515744511888757719051),(788,14942159955973048975366),(789,309517350763951759375514943502),(790,15089887040847405711394),(791,20771479611374824904953459660200058906),(792,2332742054721694262400277683683342),(793,1026942225773822146),(794,296752145807676171141139627360238258348046),(795,3547451),(796,13872528070710125060121),(797,14315123789751604543522),(798,14499591230488700059682),(799,3481873),(800,3547409),(801,14794739135668052885538),(802,2810137),(803,3449113),(804,279798327746256742143903350801),(805,3547417),(806,3416349),(807,3547421),(808,3023135),(812,316948316837003108563388940302),(813,139102583758934),(814,37783101309053563100954672),(815,309520677302469797786337919024),(816,15385107008019447037972),(817,15200639567282351521812),(818,986407080079573139),(819,411078048925834402188981232981037143097378),(821,10883876259756947619846),(822,3350823),(823,842270998262947987),(824,1409144),(825,1945625415687847998),(826,247605539200129040543652315146),(827,3219755),(829,16241754226),(830,3383599),(833,1364661063757054014),(835,3547439),(836,34458075442046894512341010),(838,777499792744494537431679483933),(839,8707890126871854178443),(840,8892357585203753402528),(841,3285347),(842,3285357),(843,3318087),(844,267427390867306544109615136794),(845,279805884750263087619675389990),(848,8043483046404751335483),(849,6937163509908092047330395982331991),(850,711649014735487006),(851,14942313105852063088706),(852,2028448957264014187361744988487686),(853,1035908187906162790),(854,1089951383434608754),(855,1080944184179867760),(856,15052993570294320398402),(858,11544002588),(859,12064467880474358923270),(860,80273610948728),(862,13909268413927742062606),(865,1085496718383546573),(866,3514703),(868,3187027),(870,1053922586415644778),(871,47690922706501800334697931714337300506),(872,3383639),(874,3449175),(875,36225235799601219242824927694023237719),(876,3514711),(877,3383643),(878,2842911),(881,3514715),(883,11879702648),(884,15705358563),(885,94905289007684416478355482),(886,70730204205267426326708425),(889,3023207),(891,3449191),(892,2535600817311215543840439949131810),(893,8929151952371149299727),(895,3023211),(896,13577366650333239574576),(898,264948790484262715057731133471),(899,132506990543009),(902,66800715536541482602315915),(904,279806789858045660521390358545),(905,26296350451642499535708185),(909,3481969),(910,113813212414112),(912,2596457949944827000563971568140338),(913,35063091988392191936053318),(914,623994926674764740455073300567),(919,109412398870107956040917039),(920,114363101438023),(923,37783396497491139637010492),(924,127008761307271),(926,711647911263723535),(928,4685796232328730441991036960227472),(929,14056963983500848717912),(931,1094501715057696903),(932,10551947470165694996494),(936,12765709898993713274909),(937,3383667),(938,316950433342874385868051169340),(939,1891582220159402046),(940,11812470845),(942,2842959),(943,11585118278274758623261),(948,71946372038738822674740844661039046670),(951,927828394320977935),(965,80273610948632),(973,102266259095598),(981,623994626214575619725585899720),(984,623994626214575619725585907912),(996,38689980082640883326205978),(1012,13355924648408021327914),(1013,11678351406),(1015,837749804301860922),(1016,103370942783158321096097879),(1018,927821796849270862),(1020,14362706006),(1021,927837191353647150),(1022,981864992377716826),(1023,13872496541112807710761),(1025,76171219020333936612573384),(1027,94904624852840169098043423),(1029,2454431560583041301546289728946210),(1031,13355960682703672369226),(1033,104575551798932480008347677),(1035,16912842876),(1036,981870484633411611),(1037,15790989454375851376702),(1039,911162559004888579685101207569),(1042,309521584070549423607439925273),(1043,517250467903359839219810658547481989939234),(1067,12322888959833724805134),(1068,111225898279992691517685777),(1069,118211594018951),(1071,1134975283939188823),(1093,117661704454304),(1094,657601420891725911),(1101,329433212197835304964426115233759835185174),(1136,23878757080335574443966478),(1137,1612353544764842051),(1138,1612353544764842019),(1139,1825610005947136739023415943446534),(1140,13208413749512468447302),(1141,91276186993368266130579473),(1142,3383655),(1143,3088671),(1144,6420237140058287759494),(1145,13245338772204134760552),(1146,2941215),(1147,3449209),(1148,3088753),(1149,36225235799601219242811416895141109786),(1150,316948317648898574874971881534),(1151,13872496542763753201752),(1152,1860057022767808574),(1153,8892393619499203035336),(1154,14056995511447355031640),(1155,38690090871222505315172414),(1156,38690090808164963303604262),(1157,36574286196931022469922886),(1158,2256059431077121500592624726825008893746603904951939842054),(1159,3481959),(1160,316947410622438425180156444710),(1161,13909376512964457709606),(1162,708167594684214036332414230542),(1163,8043492070648785379358),(1164,8929305122594753274063),(1165,1026940026280878283),(1166,68916778559838786648817806),(1167,5111707026661854429009845317976124),(1168,7600896314770914394139),(1169,8929260079450714431662),(1170,3547423),(1171,309519165923712734181814820878),(1172,13613976375965979590694),(1173,1927611017178366014),(1174,225322920576877649162462814222),(1175,11946606631),(1176,15436791927),(1177,12618090910408166268998),(1178,1089990971021205705),(1179,11142315338119512449038),(1180,747772005199160331514836926478),(1181,118208171557006),(1182,15637995687),(1183,936862535705477259),(1184,14020088512500382261301),(1185,132506722082992),(1186,13577348635934796931113),(1187,118211527385238),(1188,309521583996834513706021339174),(1189,316949224417041260440665653296),(1190,2596457950851595143243489612595248),(1191,37783396483988588098945072),(1192,1906700021816972425492386522808334),(1193,10671538318),(1194,127558852821167),(1195,132505648357536),(1196,963850593868234838),(1197,15200662117170352554072),(1198,3481935),(1199,132505648308384),(1200,1906744597028558015456429025345550),(1201,1094492920239800467),(1202,119861130018911),(1203,32644945066125572801159182),(1204,3416379),(1205,2580767),(1206,16617195862012337906097615151594414103),(1207,1135026967227105375),(1208,1134987379708313724),(1209,10884029409635961733186),(1210,2028448957264014187371642338213922),(1211,8412710713539755106498),(1212,9335079440773222514848),(1213,1040449725382910154),(1214,1139536064882999490),(1215,1135039063399211168),(1216,127005405601962),(1217,8855274911783164182555),(1218,36574286205938771480272946),(1219,70729134154481968390389898),(1220,3481903),(1221,623987674153058401978740883542),(1222,3121455),(1223,1135024764445753439),(1224,117661569892447),(1225,125908712865887),(1226,64080595611984007657504902),(1227,2810143),(1228,19608019702233996015977962838052519958),(1229,2596448046424512622935184345972758),(1230,138552827412599),(1231,1080981022718935184),(1233,1085481873164337325),(1234,792729753295634571),(1235,103365838479520),(1236,139099966382240),(1237,3416445),(1238,3514655),(1239,138550344384558),(1240,14315123807345938333762),(1241,34712091304462940674445777229089105203582569037853),(1242,117660227395642),(1243,117658348347422),(1244,968356393055764614),(1245,129660762420795607546544142),(1246,14430003350),(1247,932341340804694166),(1248,8929061897423448850567),(1249,3383631),(1250,3416411),(1251,292181355580764792915323568154),(1252,34760011924706101771681818),(1253,1134993976173994014),(1254,1040449725382910094),(1256,1139543211708653646),(1257,97315437125678),(1258,1135004421198839854),(1259,2744607),(1260,10588854480660022738958),(1261,8855148803289835233310),(1262,132502762291357),(1263,139104395567264),(1264,963865988372881454),(1265,62871780463815627174445190),(1266,1035945575462789254),(1267,125908443971679),(1268,8486488679886492393677),(1269,2393542236974530736983432948293646),(1270,40213893525859272070707472436092682254),(1271,76473450457222095885148360),(1272,102266259619903),(1273,15369683063),(1274,927837191353917486),(1275,8892317050607614156998),(1276,117660831694943),(1277,127005338452110),(1278,15503745190),(1279,1085481321395232934),(1280,119857371611231),(1281,108203325499062034197168166),(1282,113260301844575),(1283,117658348355679),(1284,8929278060856559296542),(1285,972895731307430035),(1286,132506990723248),(1287,911162559004915608981729017904),(1288,8486340030308973068315),(1289,316948316837003108563388907534),(1290,132505715417264),(1291,3383659),(1292,309521584070648513799190675530),(1293,279806791001833873330267201553),(1294,114363102224523),(1295,2596440615458919105842927888621582),(1296,15643401989337891192891),(1297,13392912720395093475376),(1298,1661887643309064234),(1299,13392912726992700145724),(1300,13688060625574446301264),(1301,37783396492988639789695036),(1302,1135037413930401964),(1303,309521583996834513707028119632),(1304,13909421561056567590972),(1305,59487861733902764436764260410608369694),(1306,381132868086438622483239765877504878977034),(1307,16616790161817110524716516138742267913),(1308,6862832853051513225232),(1309,1134993975368638494),(1310,3416435),(1311,3088755),(1312,12323366402967816757262),(1313,91277847263391892178780174),(1314,132506722099376),(1315,284757342233196325944452268058),(1316,69521315265629591570571398),(1317,8633913992245169733770),(1318,32644945066126123295170586),(1319,32340979549718945017839630),(1320,837765196256469035),(1321,1099011914909499543),(1322,309519165923766777377276010522),(1323,41875550106091177529371455989481717774),(1324,13872496541113814605912),(1325,9298249001915302977622),(1326,986376289995858059),(1327,977398780709625990),(1328,3481963),(1329,911162558709718156508953706535),(1330,103915594293390),(1331,109411771653779054783848495),(1332,68916926151810173283926151),(1333,3416427),(1334,132506722107553),(1335,56221544654215406439940154),(1336,264948790594866604011866636302),(1337,14765654175),(1338,10671571094),(1339,9298248997517256466510),(1340,8412701704691098599584),(1341,132505916866767),(1342,114852675792881974466011165),(1343,8412683685340961161351),(1344,65591900464948588764602508),(1345,117109666349102),(1346,14020088508102268911676),(1347,8412683686994054316182),(1348,118211393167510),(1349,1040449725315760270),(1350,8412710713540291920066),(1351,118211594215559),(1352,1026942225639629000),(1353,8412710711340798976150),(1354,11543904272),(1355,936862535503962271),(1356,1085485721589465289),(1357,1026940026482163906),(1358,968389382498336903),(1359,343044839871536181910427961314478802722830),(1360,10066747431),(1361,118761685573767),(1362,8412683683694915371158),(1363,2454463750047115261847743436095526),(1364,711654509138894875),(1365,113812541005919),(1366,113260301639771),(1367,15436447846),(1368,113812541137055),(1369,132505044336838),(1370,13087531094),(1371,981902378188660782),(1372,8043744266731232739423),(1373,1035925782508257414),(1374,8486285988213157945478),(1375,125908712800351),(1376,15237573616967099367498),(1377,972895731307511958),(1378,8043708237934213775455),(1379,104576031414278396255133725),(1380,2535581007247460636867287574765585),(1381,2535568627847326109536965464662042),(1382,963872585442344983),(1383,14497194144),(1384,14362976416),(1385,119861130412127),(1386,10671513742),(1387,125908444364895),(1388,87971601793171),(1389,120407261962387),(1390,7896134285344537362527),(1391,108203214796074095909085222),(1392,14765596832),(1393,1053959974374162527),(1394,963883579619401744),(1395,2454456315757160167703254554320910),(1396,963883581632667694),(1397,1080981572138434655),(1398,981902378993967162),(1399,8043744272225300602907),(1400,264946673646399610962649014289),(1401,316948316837003117360555835430),(1402,34458075442046894512341019),(1403,1080983771698561119),(1404,87421510361227),(1405,129206845071506),(1406,936862535503962251),(1407,5801125701788658704429713451114522),(1408,133056142303399),(1409,70730683825120790760251596),(1410,14765629585),(1411,4612231017210527285310),(1413,8412688189493700214941),(1414,84628054184646193696653329),(1415,8634058125577939419334),(1416,8966158070098450620623),(1417,13356005721448725102666),(1418,76171219020335037466517712),(1419,32342381650910976496230442),(1420,132506722099345),(1421,86441553675596823252877329),(1422,86441664356061815668711446),(1423,702640708921843736),(1424,76171255787646519620517950),(1425,73451099019200975894929615),(1426,114363102093451),(1427,114852565094406983399596124),(1428,2332702436106670082195404007612430),(1429,1873567821649920062),(1430,1715941834691952702),(1431,316950433342874385868051415102),(1432,16913440985),(1433,2596440617272824533274312479211590),(1434,10737918001),(1435,41875428411633557427346043898807697455),(1436,38689980082640332966412314),(1437,309517654766505787482681237533),(1438,2596448045819939095722619451408464),(1439,856719797112265680298453819418),(1440,15237587128865224638523),(1441,13577744960948678787176),(1442,118761685926023),(1443,10588994098295986184221),(1444,14765719633),(1445,1085463729074946190),(1446,132505044336775),(1447,69521204589670402503540930),(1448,118211594469465),(1449,10603716655),(1450,2596440611529651937663506589106201),(1451,15906570445),(1452,9298244509318241714380),(1453,13208413754460270772294),(1454,127008023134343),(1455,139098959618097),(1456,932356186829086859),(1457,8855477612254001168582),(1458,104575551798932477927702547),(1459,132506721820832),(1460,8929264583050610270409),(1461,8671005660219488985293),(1462,14497218719),(1463,14765719711),(1464,1085482419764977679),(1465,9298244509318174605513),(1466,102815008792718),(1467,40213893525855642120111413594191020070),(1468,8929206035155875692742),(1469,103365838373009),(1470,132503768924305),(1471,103668857163972541377855502),(1472,309521584070562936607425921053),(1473,70424651904035451478671422),(1474,103365704155281),(1475,13577744987887720341608),(1476,14295892128),(1477,132506990485703),(1478,1040450275608510671),(1479,2535593388461832583465130476830737),(1480,131956899332135),(1481,86441110967250403264249873),(1482,132506990485680),(1483,8117288055794293702795),(1484,87971601817747),(1485,96768634388637),(1486,708130114515606412944642097169),(1487,86443472294623518904279066),(1488,86441553801714655652192281),(1489,14765645969),(1490,73451099019200975357935814),(1491,846851936530965895563809734663),(1492,15532735037344119160936),(1493,14056995511447355031656),(1494,119859452289114),(1495,132506990280785),(1496,66497856851808571939332244),(1497,7505328436485266815150815311478868),(1498,86441553675605619815735313),(1499,131956899332262),(1500,972895727079514247),(1501,118761685827607),(1502,7158129430352400441490),(1503,2028466291749552967052931537059858),(1504,299607786669183913019509448718),(1505,87971601719431),(1506,569518614729860658275137683650),(1507,247603725590029680316829155334),(1508,1040450275608019079),(1509,72846267160997539205456072),(1510,8892357585203552075936),(1511,111229292692582983715872816),(1512,86441406115155032525709329),(1513,69521204589668203077582931),(1514,76171219020326789786992841),(1515,12618090910408166268950),(1516,14765719709),(1517,309521584070562936607425912861),(1518,1044962122311327951),(1519,594267439737468380210417491995),(1520,94905289007702009469853725),(1521,747804643539526401888490962984),(1522,73148055839996933675016393),(1523,8929206035155875651785),(1524,1040449725517127827),(1525,14020088512500852293692),(1526,118207566995527),(1527,247614002861602096447494873094),(1528,2676403866000893250071642149899439083457216559),(1529,13208765037980051890274),(1530,1058460275534053515),(1531,133605160050835),(1532,9298244509318241714379),(1533,1058460275534569670),(1534,36574286196931022201487422),(1535,932353985255563403),(1536,70730204196260227071967433),(1537,127008760971369),(1538,86441553689108172293513230),(1539,130303940468896),(1540,132505111208096),(1541,133606837706953),(1542,1026942225236975816),(1543,103370499912668569821437974),(1544,544759813907237043329574289551),(1545,1089990971155439762),(1546,1040450275608486035),(1547,571993284332815051387739168902),(1548,1139530566184034442),(1549,8855477612254001307846),(1550,70428415467721786926940354),(1551,8412710713540292042946),(1552,1085497268004839597),(1553,7896044218846057586715),(1554,96218677100583),(1555,86441553765684210439553055),(1556,227808473242741080245412249614),(1557,16617053857904990317674203731435069449),(1558,596757829582529963340015952072),(1559,5111763977949803476796947828408523),(1560,6125881973788204061160757061345310),(1561,7969961822627082592394),(1562,986403780873633931),(1563,316950433269051380226706604074),(1564,1058463573800632415),(1565,73148055835457595490033799),(1566,133055739748507),(1567,8486470663288824971407),(1568,8486470663288824971398),(1569,69521315270132641979064454),(1570,7158124910807975280774),(1571,968391031765778567),(1572,1040455773166624934),(1573,968361891486384273),(1574,69823878766432928203858114),(1575,118208238706830),(1576,73148498426724169733521542),(1577,2089335797133173826439968242941962),(1578,111829918476951087208980562),(1579,8855274904080005603375),(1580,118761148645521),(1581,125908511481958),(1582,8412692696942356586638),(1583,8892393611251523592342),(1584,128107534688406),(1585,73148498426724169733521551),(1586,127008760782983),(1587,8634058129426230091926),(1588,87421308977238),(1589,1139543212312354989),(1590,517286689427102108695301729244003095109658),(1591,981902376645509215),(1592,1049465171377447046),(1593,117660429033558),(1594,125356138160300),(1595,76473081513329574081519810),(1596,63143441566239147381290725659529494588),(1597,1089992620489990290),(1598,968389382431170695),(1599,11544018974),(1600,21270183513565901537832296685938810894),(1601,1035948325181448397),(1602,37783396506511534373797948),(1603,309521584107542001946609573948),(1604,9298154428528594616476),(1605,532377693099054028217438560394),(1606,2596457950851484377201856932700189),(1607,72844938756707060769087634),(1608,232750863449850680044907839502),(1609,6774894324722861316086288248717326),(1610,6862977020473640075402),(1611,4888494045785969184280601190023302),(1612,1085496718249033901),(1613,13614260141229840515131),(1614,774706557485211706),(1615,601703846640862854327546560650),(1616,14429708430),(1617,69823066893483515380318342),(1618,8744810635517526139046),(1619,136123913954124955811270482328714163101705),(1620,282281160255261575416230772770),(1621,17780290650635751476184418908645834769),(1622,923341288442667156),(1623,267427390608980069483643527194),(1624,13959954521),(1625,73148645725928042867335277),(1626,9298248963432396005392),(1627,9298140916629864972444),(1628,1135028616763613340),(1629,1135026966354985116),(1630,10738180185),(1631,170161290244953076288807293888605725229090),(1632,8892326058356624605360),(1633,1026937277300359313),(1634,96768768532615),(1635,1062978720112394410),(1636,14496825425),(1637,13577348635934797389872),(1638,7748560361343505580127),(1639,1040426632349933706),(1640,91279766121093974515376166),(1641,2596448045517486203315688227454990),(1642,8892357585203820658882),(1643,873792346625597578),(1644,20771641895413477735140884063891873826),(1645,21270183525947115799089427287791763526),(1646,16108036313),(1647,13355929156955920621615),(1648,113813010899089),(1649,132505916399761),(1650,102260554784826),(1651,856689267271199337875698573341),(1652,72543260834744847966658703),(1653,5111766455643418359922185607250014),(1654,16108036305),(1655,1085493966718501037),(1656,16242098295),(1657,10671571086),(1658,9298248970029465772060),(1659,8117553796213210562699),(1660,126456924520550),(1661,708130114515660456140170567694),(1662,1135037410910355612),(1663,15385147557460469604381),(1664,132506990280809),(1665,931003756030893654834108350552),(1666,132502963740844),(1667,1085471425857708205),(1668,4237612590693257766804506510498540937380347933),(1669,15938563406965527789630),(1670,8855419025868774957083),(1671,9298194954321929101383),(1672,8043708243427744768027),(1673,69521204589668203077222534),(1674,13872528070710259392600),(1675,133601804075155),(1676,7158129430351393734795),(1677,16242204843),(1678,8080601732130087682126),(1679,1053944579064004651),(1680,133054732361806),(1681,61147023406922231373257586619848196130),(1682,7707939643711617773674649356976188),(1683,931007077698989341285574049822),(1684,47524647472956074956047890093449797664),(1685,389317258583422336307220360116642202902560),(1686,931003453725894969261653131370),(1687,931003453578122858288372416570),(1688,16980091000),(1689,777502515631912647754544775215),(1690,94905289007684416478371869),(1691,777502515631768517173306130479),(1692,6125867118507732276264404146053134),(1693,8855491099955487432747),(1694,708177872841491411418101317646),(1696,7626810005901695470844333410418766),(1697,8855364976073895190575),(1698,15975159617400802197518),(1699,117661569572942),(1700,62569069307989413369864326),(1701,127006881423399),(1702,102815948341393),(1703,14631141466),(1704,48361645015602377515573310),(1705,2596440611528729586949022229438486),(1706,5801308944721869797232466093924368),(1707,139099832049809),(1708,5801363405621117765306787350044704),(1709,39880612797918093910871897825685676079),(1710,132506990534832),(1711,14362706039),(1712,47525012526609311545001972842673471519),(1713,708177872693782332145691770911),(1714,119861129699418),(1715,117658214129692),(1716,6369300608056628536522515455860783),(1717,8043708236831480209423),(1718,9298248978823746617406),(1719,131955757604976),(1720,471006295509478222088051828111751963336730),(1721,940910601112712702931940065340),(1723,1103500120501665942),(1724,47524079486250547640262190856686264342),(1725,596757829619378413292138127536),(1727,73451099019195478068289686),(1728,589408940768860818863183612919642048421911),(1729,124808999395466),(1730,16242229367),(1731,2596440611528729532905826700935185),(1733,131956899332247),(1734,990912328638873675),(1735,133050571612176),(1736,47524322924691855586471973741706731552),(1737,9298212957725321977899),(1738,73148535320199122744590422),(1739,599232500218713724002093088918),(1740,73148498561854700959154326),(1741,133057014063216),(1742,6369256027706480852733513970450463),(1743,1080990919330308294),(1744,10589007625589757820990),(1745,343044507442723927354699666677722037739551),(1748,5801308944722312586652475870928910),(1749,2596448045517006457338991084781582),(1750,5801001898112290524254821591261201),(1751,708167594684214036332414230550),(1752,139100703899706),(1753,2596457949944826991556222289412158),(1754,128657222721642),(1755,940873120095347696467213779004),(1756,7342811698354348181614135569932316),(1757,1035923582545551507),(1758,8043618171440365453455),(1759,316949224417041257691215495227),(1760,39881505288314141569794032974124793944),(1762,4237612590693947576732160348865613756487155774),(1763,69823398966410836710654086),(1764,5111766439320189357230263588601944),(1765,73148498557335157607760031),(1766,113648325292791357617733744),(1767,927820696128970767),(1768,932332544376094859),(1769,72542449042875624618958992),(1770,102815948333201),(1771,15906668715),(1772,1139543210835968173),(1773,7896134284243749953551),(1774,117657408823312),(1775,1139543212312682646),(1777,23021349393213127761513445756307079437508191576096),(1779,138551015473242),(1781,129205099249722),(1782,4908873010178401498950701697851424)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1305694 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14443a282b91365 0x240448387c10a1e 0x11540198dc9090a 0x236c42488dd11aa) (w 0x21a440687a3112a 0xd9c2f380c3114a 0x1cc11a83410736 0x138c3fc40c399e2)) (q (w 0x57615e82bf102e 0x1c6c1288481179d 0x1cec23982d90a32 0xfa42f4815d0e6a) (w 0x19c46a787f90c72 0x205c1be808d07e6 0x1cc2f58cf10cf6 0x1f120aec0c31baa))) (q (q (w 0x12243d742358256 0x21846914341907a 0xcc510865f0e36 0x5f60be881286cf) (w 0x229c231884b07d2 0xcc22a890689c7 0xdf41f986710ff2 0x370228cccf108ce)) (q (w 0x69c28c475b911a 0xe8414d839e911b 0x185c242895d0a1e 0x22a444384550066) (w 0x237c3d3884d11b2 0x102c47d8815117e 0x32c56c82ff023a 0x2441db8725002a)))) (q (q (q (w 0xec011806f010e 0x72c0d682291976 0x2b445e18cf10a32 0x574446898b05a6) (w 0x2562048c0730186 0x2f0c52e8adb0e4a 0x16b429c8a7c8537 0x240448384850e8a)) (q (w 0x115401984890816 0x235445287c105fe 0x225446d884911ba 0x21a4435880d0f46) (w 0x6b414d8cbb0122 0x2b440ae85190396 0x24667880730186 0x4e423484890d69))) (q (q (w 0x10e407a8a75023a 0xfa439986d10db6 0x19c46a787f90c72 0x19ec40b837d07e6) (w 0x1462061c0af0bd6 0x24406182d904d6 0x134053413980e6 0x1f0c27188de82bb)) (q (w 0x241c01983408537 0x138e2cf86d70606 0xcc36bcd010909 0x138c3d3884d08aa) (w 0x14644ee822b0536 0x128a392c2af19e2 0x1c9448f44a3942a 0x8ac36b4725855e))))) (q (q (q (q (w 0x212433d84550066 0x1c943d1889511b6 0x2440618cf105a6 0x11fa09cc13900e6) (w 0x12e402886d7882a 0xfac0a6848f0326 0x11fa392c8370fde 0x22360a6819300a2)) (q (w 0x222a47dc5e708e5 0x247e25e857d0686 0x340a181cd510605 0xc0c3d3889908aa) (w 0xd2436b84b89343 0xfac1cf814d091e 0x373c44286b90daf 0x1ccc4ae89a110de))) (q (q (w 0x1c9401989010c2e 0x268648f83cb076e 0xe6c4d9cc6312a5 0x257436b49cf820e) (w 0x21ac35686fb1106 0xedc67889a10c2e 0x247c39280330796 0x8ac48f89cf07ba)) (q (w 0x72c13582d9055e 0x30c09c8adb0a32 0x24603982310122 0x1002061c27b0cdd) (w 0x37b209cc485160e 0x1e043d287e5033e 0x28ec5e887a68cdf 0x2f443f146d7960e)))) (q (q (q (w 0x296c65a86d70f46 0x30c0b6811d120e 0x12ec5c484510942 0x24ac4d68ad1097a) (w 0x358c45446d799e2 0x67c3bd47258fce 0x197c3ef89a18f3e 0x33c41a285e90e4a)) (q (w 0x2bfa4e7c3b716a6 0x1a943c58017033e 0x50408e8b53027a 0x12640bb84b8827b) (w 0x19a433b81fc82ef 0x35c40eb80450a36 0x1dbc240823b047a 0x5dc17f815915c2))) (q (q (w 0x47409e800b0032 0x14144e780c302da 0xedc2b6856b0a22 0x89410d866f0dae) (w 0x8c413781cb0426 0xb641288ad1052a 0x262459589c50e2a 0x24ac4d6861712ba)) (q (w 0x33c448087331b9a 0x66039809116a6 0x1fe409ec0fd0871 0x353c33d837d0ce2) (w 0x1b5400c826918fe 0xb645a98cf10eae 0x1e6200cc0730122 0x7f63eb8775033e)))))) (q (q (q (q (q (w 0x22543f18ba10f81 0x67c3b1451b8f46 0x12243d487850ad7 0xd140fe851b1456) (w 0x24ac4d687250cde 0x1ad21a2cb5319e2 0x353c1be87f91742 0x26b415e82bf18fe)) (q (w 0x2d4c678892b0032 0x67460240198122 0x22a43e2867780fa 0x1b5e5a987e70f06) (w 0x1dfc45286770f81 0x348a33bcb530fc6 0x1e443c4878b876e 0x115422982b3097a))) (q (q (w 0x2c1c181845119ca 0x1e2607e8b1a88a7 0x1e0c3d3884d1152 0x1e465a984530fce) (w 0x20ec444819f1769 0x273e3cb87d50ee6 0x1dfc42487891149 0x273c3c887a30fc6)) (q (w 0x373428c82690cde 0x6403982d904a2 0x26b448087330e2a 0x2445a98cf11256) (w 0x1e4616185188f13 0xabc0488019068a 0x4f41be43458f12 0x1b54164805d175a)))) (q (q (q (w 0xc0c392413d8eae 0x24ac4d6813d035a 0xb0c338413d855e 0x2d4c4c5813d0536) (w 0x2294211851a827b 0x26b43c48345027a 0x2d4c67880731256 0x293a00cc0910032)) (q (w 0x2c7c3c3413d825e 0x1f9c0cd87c4868b 0x1f840cd87be8847 0xdf422a87f88f13) (w 0xb64134898b9ada 0x2bfe15e867094bb 0x1e2a584c5eb0031 0x20ec25e84570566))) (q (q (w 0x11443cb87f710a6 0xace1818b0708a6 0x1e9c0cf8de30c71 0xacc3f388990f06) (w 0x1c5416c82511b9a 0x2d4c67889010e66 0x108c1aa42b38cde 0xc0c16187e70f4e)) (q (w 0x19bc15982af0a32 0x2445848b5319e2 0x108c19742b380e6 0x22643d3884d0f8a) (w 0x146418181ad0fce 0x24ac4d68a5d055e 0x2445848b5319e2 0x2c72181c0730566))))) (q (q (q (q (w 0x6b433843558336 0xd54337c7c308a7 0x1e9442587e501fa 0x26b41598303112e) (w 0x2d4c5848cf11256 0x2ec403542b38122 0x107c3c882d914ba 0x125425c8ae108be)) (q (w 0x2b4407e83550f82 0x225446d87e31092 0x6403982b30f46 0x2c24678892b135a) (w 0x19c200cc09116a6 0x64057806b9316 0xace039809116a6 0xc0e16c826b00d5))) (q (q (w 0x1743d481a104ed 0x1e2e04887870eca 0x15ae1a2819b0ad5 0x23ea13bc09104ee) (w 0x125425d8b71126e 0x19ea3c8c46704a2 0x3f43c88bad0872 0x1e2c13b8c7306fa)) (q (w 0x9b411180730122 0x67c6c342238032 0x1e943f2878101fa 0x1b541368223112e) (w 0xacc30b89890eae 0x2d4c00c830319e2 0x1e2a111c0730122 0x67c0f4427784ee)))) (q (q (q (w 0x225c3d287e50f02 0x8ac48f83dd04ee 0xc0c111851913ba 0x2d4c67880730566) (w 0x12f200cc0190122 0x2461ee826d0946 0x14141de823712b5 0x543ad885483d3)) (q (w 0x339c3d942238022 0x227a11bc87710ea 0x9de21d8bd7060e 0x1e7c3ce807b0f31) (w 0x1ee2288455097a 0x5764a9815d14e9 0x23246e783b710ad 0x9dc228807b097a))) (q (q (w 0x35640cf87e084ef 0x2282159c77d0f42 0x1ec4f689370d46 0x1dbc11d8d391a3e) (w 0x88a03dcb530462 0x26b448a43038016 0x30425d44a39256 0x204c07a848112a6)) (q (w 0x2e8463f83e90872 0x176c23940c18066 0x353c09587c903ea 0x1a8e23386b50bba) (w 0x3042aa849f0d69 0x26b436c86e30b3a 0x1154019881b120e 0x1fe41be84671a9e))))))) (q (q (q (q (q (q (w 0x33c4338826f0cf6 0x10c24085548183 0x1b4436d875309ba 0x175441c873312f2) (w 0x212416c850503d2 0x1fb441b88351096 0x31dc2aa40438066 0x5744bc84dd1836)) (q (w 0x210c5db839b051e 0x211441e876d0086 0x1e3c41b884719ca 0x33c401989f11076) (w 0x8c416c84cd0bbe 0xc0427c88428087 0x175449985030a0a 0x212c4238ce5107a))) (q (q (w 0x13742aa41e99076 0xcdc5ff46d98972 0x9dc11b478b92f2 0x7243c5897c846f) (w 0x3d408382370446 0x127c2408dbb1366 0x185c4ae8b2b138a 0x1ccc3ab86d503d2)) (q (w 0x72c13480431202 0x8c406085db099a 0xb642ef86d90926 0x88e678801900e6) (w 0x8de0e7828f19a1 0x25f4252878b10e9 0x22246348aef1122 0x1941a8822310aa)))) (q (q (q (w 0x127c2408237176e 0x185c4c48b2b138a 0x1ccc3ab86d503d2 0x72c13480431202) (w 0x8c406085db099a 0x177c12886d90926 0x33c400c807305b2 0x25e40ac86ec8447)) (q (w 0x9de24b849312fa 0x1b54568807b0606 0x185c4ae89890eae 0x124c49589ad139e) (w 0x218c13b407b99e2 0x2bcc11e81f50ede 0x88c03d8bb7039e 0x1ccc2668ad103d2))) (q (q (w 0x26243ab86d51202 0x176c13480430c2e 0x124c11880c10396 0xb642ef82510db2) (w 0x1ee678801900e6 0x233c13b86fb126d 0x262403d886b1092 0x176c13480430c2e)) (q (w 0x33c411880c10396 0x177c36c849315a2 0x1cc00c82d904a2 0x1140db86a88087) (w 0x3e407f87c9090e 0x4ac16d881308da 0x1b5422a83e90872 0xcc59589c50eae))))) (q (q (q (q (w 0x1ec2ee8d4e80f7 0x241c268850f0b42 0x1ad422a8033090a 0x19ec046837d08ce) (w 0xb141638d310cb6 0x6402182af0582 0x5f4233404399e2 0x353c35a83e90bbe)) (q (w 0x1b642408493093e 0x1ee4ef867b05b2 0xabc16082c70d45 0x10c4ef87f900f6) (w 0x66039801919e2 0x2f8c1b782e112e5 0x7d4380872f0a42 0x11ca021c0330a62))) (q (q (w 0x143c2d580430bc2 0x298426885110a0a 0x1214483871b1312 0x119c22a80331442) (w 0x19c43fc808d06fa 0x1a9a03dc019102e 0x6ec0e38b13069a 0x26ac54285f70576)) (q (w 0x1c5c1a087af142e 0x1c0420581770e2a 0x20d441f83b702b2 0x20f429887ed106e) (w 0x12f4376888a8183 0x2b2441c80c101f3 0x21144258ad1107a 0x144428785e30066)))) (q (q (q (w 0x2114298894f1296 0x20ec67288471096 0x21342f080330eda 0xefc4ba40c18066) (w 0x16b42d585110a1e 0x211431c85d50cbe 0x1fb44238ce50eda 0x212c426883f106a)) (q (w 0x2404399883b0f1e 0x143c2d5804281ff 0x345420085110a0a 0x1ccc38a8485120e) (w 0x26245958a6b1202 0xedc32f417d8c2e 0x114422a84bd0f4e 0x298c39741b782fa))) (q (q (w 0x6dc46f88c90a62 0x240438a81f515e6 0xf3a0dbcb2b14d6 0x1e7c46181e988aa) (w 0x332a0dbc1b711a2 0x223c44882238a62 0x1c540db8899112e 0x133c65441b79202)) (q (w 0x14c439789451282 0x140c60784fe85b7 0x1d5c36a8455090a 0x63c07a889905c3) (w 0x1e9c3c1807d0fce 0x1d1438a867305b6 0x137c5958a6b1202 0x73c30b8989126e)))))) (q (q (q (q (q (w 0x6d60fa8af3036a 0x6d60da8bf111bd 0x71c69183bf0d4d 0x16b42d585110a1e) (w 0x22bc22a8639090a 0x1dec40288610f3e 0x6d446888d31122 0x24043998715036e)) (q (w 0x139c196830e836b 0x7940e3843b0d2e 0x16b407a808100f2 0x63c49b8af3090a) (w 0x233469d84550c72 0x22cc3d082b30efa 0x235c46c88931012 0x26244d680ff036a))) (q (q (w 0x24ac33987330daa 0x1e648087570c2e 0x9a411280c10bc2 0x15fc03d81cb0426) (w 0x1cc16c85e504a2 0x2b4407c40c18032 0x1c7c31b8d6881f3 0xedc0ac870102ee)) (q (w 0x26744f985e301f2 0x3fe2f0889110aa 0x376c0dac3bd124d 0x224407f81e59a8e) (w 0x37742f0899d136a 0x1c7c31b8d3281ff 0xedc0ac870102ee 0x234443785e301f2)))) (q (q (q (w 0x16fc46881e50bc2 0x26744da89f301fe 0x8946b78ddd0bc2 0x9440608d5f04d2) (w 0x6403982d90bca 0x166c3f882928183 0x254c03e820081ff 0x3fc055828d0eee)) (q (w 0x26240e7893700de 0x185c579859d0daa 0xcc0fa89070eae 0x1fe4233847308aa) (w 0xdf43388d5f02aa 0x2df416c825104d6 0x1cc06085e10bca 0xa8446640c18032))) (q (q (w 0xedc44540ff908e 0x21341a08cbb0cba 0xa3616980c083cb 0x141404083bd0345) (w 0x211c3b688431072 0x209a0d1c83b1096 0xace1958ae10902 0x211c15785e303c9)) (q (w 0x179423382c3108a 0x79600c80c100e6 0x178c4d583411509 0xc0e42685d50e6a) (w 0x1d140dd834f1581 0xec54287371472 0x178c5e1883d0682 0x213411882cf13e2))))) (q (q (q (q (w 0x71c1b886a6861f 0x16b42d581bb150a 0x2cac483874514d6 0x1414287830f1202) (w 0x315c12d82590606 0x84c161822903ca 0x211c233884519ca 0x213441f88350fda)) (q (w 0x1794157883b1096 0x640608073051a 0x1e601980788377 0xb6a0dbc033036d) (w 0x8a0f2c2a10372 0xd9c28883b70566 0x11542d685ab090a 0x2014430879f0c72))) (q (q (w 0x1ccc38a81e51122 0x2cac53589010e8a 0x178c69941e58066 0x6dc26f81e48567) (w 0x1bc0c987e6836f 0xa9449b8713023a 0x234c6c987a70f8a 0x6dc15941e59132)) (q (w 0x8a4109857f00f2 0x262403d82c303ca 0xcc59589690c2e 0xa3400c85e50376) (w 0x1e603980c1055e 0x24dc08e816f1305 0x1e44668d3b054a 0x25a4157807b0586)))) (q (q (q (w 0xcc30b89891656 0x30403985e50376 0x7a416d40798032 0x1dcc3b387610ef6) (w 0x29ac48087450e2a 0x1a2203dc0331656 0x1cbc4a080d5099e 0x14c415081f5054a)) (q (w 0x6de2468a7c82df 0x71c28785390d4e 0x11542d685ab090a 0x22bc0b9879f0c72) (w 0x5bc448880510c2 0x24043a2873300f6 0xcc5958a6b12d2 0x19c416182b280f7))) (q (q (w 0xa1457a416f8bca 0x1e9c31c82a1054a 0x22fc44c88d31b26 0x96412a816f00f6) (w 0x1ccc157857f04b6 0xcc59589691202 0x1ee00c80c10bca 0x35424281e70d11)) (q (w 0xa9410984550b5a 0x3fc04687a10c72 0x236444988b31a76 0x25a403c807b11ae) (w 0xcc4808b2b0e66 0x1794157857f0376 0x1e600c80c1051a 0x3594577848914a9)))))))) (q (q (q (q (q (q (q (w 0x48c4a8407b8f6a 0x22442f1807a81ff 0x295203dc99d136a 0x3594231816f8256) (w 0x16fc46885e30f86 0x35bc4ce89b500f6 0x179403c8d5f0586 0x8a03cc0190182)) (q (w 0x1a9a03dc4bd1502 0x1e20b9c1c7091a 0x175203cc0190bc2 0x20f4281834f0d7a) (w 0x20e404085e316ce 0xedc1ee83cb0eda 0x119c672822b123e 0x26d4425884505a6))) (q (q (w 0x17942f080c11076 0x6ee00c807900e6 0x2b446778a2d1419 0x1e403980190bc2) (w 0xc920f2c0c105a6 0x240078013037a 0x34420f3c155039a 0x1f246b58aef0732)) (q (w 0x25744c481f5126e 0x1e7a0f4c0330c2e 0x1d8212ac89108aa 0x2bbc344845504ae) (w 0x7a414287c901aa 0x120412a82a103ea 0x173c22884d50972 0x2d9c6998503090a)))) (q (q (q (w 0xf2c0f3821313ba 0xbdc048888b076e 0x25a40f285e3035e 0x15fc4808b2b0e66) (w 0x178403985e5055e 0x6ec019801900f2 0x36d2060c0c105a6 0x376c4ae839f069e)) (q (w 0xedc1e5869d1a8e 0x178c4458d651ad2 0x357c17b809113ba 0x17942f080c11262) (w 0x1ce00c807900e6 0x2400780130eb5 0x124c25d40798ff2 0x642ec80728123))) (q (q (w 0x332c47c88fe8033 0x30651888fe80e7 0x30da0ddc12516fd 0x224444785310982) (w 0x296c44c88951126 0x14ac16b824883cb 0x7a60ed8bb703cf 0x332a12cc037007d)) (q (w 0xa162608531144a 0xa363ce87a30f4e 0x226444a8285111d 0xb32142c28d08aa) (w 0x1e72146c4850272 0x2292159c88f08aa 0xc0e392859f0a36 0x11543d1859f0f4d))))) (q (q (q (q (w 0xacc28285cf14b6 0x24043998dcd051a 0x6ac6788037061f 0x7fc037824a8657) (w 0xb5c01b806b1426 0x225c3d287e501fa 0x33c400c82590656 0x31e2035c1ab0332)) (q (w 0x226212cc8cb0572 0x2d0c1d6432b90be 0xd2439d83010e36 0x286447f899b1072) (w 0x14c42cf850501b6 0x211c4218acd19ca 0x211441d884d1092 0x33c41878cf10066))) (q (q (w 0x3f40198d5281b7 0x1e9442587e50f86 0x33c403580db112e 0x1ae0d581b10332) (w 0x1ccc3688bd71bd5 0x2b3422a859f11fe 0x213442488471086 0x36e425878f1076)) (q (w 0x1e9a181c5e70605 0xc3e3c287a3053a 0x36c0198cf10519 0x37344778bd0865b) (w 0x1df43d089830fc2 0xc0c2e743679126 0x24044958733135a 0xd9c19682b30a0a)))) (q (q (q (w 0xc0e06d803319e2 0x1f943e1812316a9 0xcc18188970f4a 0x33c403585e901b6) (w 0x6cc0d581b10332 0x36e328870080d7 0x20cc3d688250105 0x20c43cd87cb105e)) (q (w 0x133419488210f1a 0x17a40f4879a8107 0x6c40d5806b0106 0x23fc557406b8032) (w 0x11542fc874b11ee 0x205c046837d0a62 0xaf423987f907e6 0x167c0604083855e))) (q (q (w 0x211c421853119ca 0x211441d884d1092 0x13042188b5a8183 0x1e143c387a3163a) (w 0xcbc3df41e988aa 0x228a181c7a10fc2 0x343c488432d8bce 0x225a1b3c8d31196)) (q (w 0xe0c506439996ee 0x2acc49e857a8707 0x13405283690796 0xa2c2f5854f055a) (w 0x92c2f4828903b2 0x6ac63a81ff0492 0xb5413381af0366 0x30842668c648863)))))) (q (q (q (q (q (w 0x27fc1108203014a 0x1346124824d02ae 0x2854559847519a9 0x1ec449e82ed05ea) (w 0xbb60d783cb0af6 0x231a273cb830af5 0x20344348895003a 0x2c1c59086d512ba)) (q (w 0x102c67887570c2e 0x33c427383b707d6 0xd9c44c401d835e 0xae43c2436791ba) (w 0x20ea273cce508aa 0x139e27387b50572 0x296c2cf84550f45 0x24043a284e70bf2))) (q (q (w 0x441b38399003a 0x17b423082ed014a 0x8842a785470496 0xa240ec81db0a5e) (w 0x33c463a84d1039e 0x99c0d781b30362 0x6ac06f803f0862 0x27aa00ec06b0032)) (q (w 0x1e9c4438d0f00fe 0x115444c87e70f06 0x76c2668bb680d7 0x14621ccc5e906cf) (w 0x55419444d184c2 0x17ac65d451b84c2 0x2b4400c853980ea 0x11544a745a1803a)))) (q (q (q (w 0x26bc1be808d0ff2 0x17a437380e308e6 0x16842dfc26104a2 0xe6429c45a18032) (w 0x7400c8ad10b42 0xdc1348dd28a73 0x16fa2d0c03f0fd6 0x6429c85a10732)) (q (w 0x17a40414539803a 0xaf43f586710732 0x7400c853905b2 0x20c268879a8107) (w 0x179c27143998032 0x20ec42688490182 0xf52060ccf10066 0x138e67884d1851a))) (q (q (w 0x35cc6728455061d 0x114425c8481165a 0xabc0608cf109c6 0x2b846748a648183) (w 0xcba271cad10976 0x120427187e50336 0x26b42f388d1150a 0xa6c480892b0e8a)) (q (w 0x1e9442587c30066 0x236c44b88df11ae 0x33c428c82c30182 0xabc00c80830f36) (w 0x30600e839905b2 0xca40ed8d1b0491 0x20c3cd83990182 0x99c68240838032))))) (q (q (q (q (w 0xfc43cd40c18fd6 0x72c13580af05b2 0x6400e80830182 0x14c405a8566803b) (w 0x1c6c422811b129e 0x1cfc39d85e10c96 0x1db467285050baa 0x211c421878f159a)) (q (w 0xcc425883b109a 0x10b454240839262 0x114427380b584ba 0xf3c28282550656) (w 0x1eec19787dc8537 0xcae44788430f3a 0xc0e4498303108d 0x212c3e1832f0fc9))) (q (q (w 0xa6c1ccc8970f4a 0x1d144d6832b0606 0x6cc04189011256 0x17942f081b10356) (w 0x20e00e89310332 0x28da1f8c3c10d4d 0x18e421d812d050e 0x60408c811b0ffe)) (q (w 0x249432588f70daa 0x14c428f87090e06 0x1e3c1d38845107a 0x211c41f88350fda) (w 0x81c425883b109a 0x1e1a096c0330c26 0x284c3ea87e505c2 0xae40d88d668303)))) (q (q (q (w 0x35944db812f1922 0x4b40c0899d136a 0x3314667810f0196 0x12fc2ca829301ea) (w 0x7ac10782130652 0x934124815700de 0xb5c04181db0bc6 0x17943cd85e10332)) (q (w 0x159a041c01d0032 0x1c6c1578a850502 0x1cd439d82d91356 0x14c44a785d504a2) (w 0x213442586130a0a 0x178442283a7108e 0x179404180331086 0x874233412d803a))) (q (q (w 0x146c0ed82d90492 0x17943cd8033025a 0x4b60418019003a 0x38c0c0cb9b00f1) (w 0x84c0b94281915a 0x1eec37c807914fa 0x200442e88ad1086 0x144428785ad0b56)) (q (w 0x34542ea85d1079e 0x24c448087450e66 0x5ce096801d0bca 0xb8653e85e308c5) (w 0x212c46887c30a62 0x5cc14d82b2885b 0x24043a285e1085a 0x742f2812d1262))))))) (q (q (q (q (q (q (w 0x237c14d88ca82e7 0x24043a285e102e6 0x4b400e85e51262 0xa06498828082e7) (w 0x95425e83b704b9 0xa0428283cf08a2 0xa0649880190f36 0x24c445e86e70301)) (q (w 0x100422a84848303 0x60414088990f4e 0x17943cd85e102e6 0x4b4041801d0032) (w 0x14d40db41739262 0x16b42d582131016 0x1efc31c80790baa 0x24c448087450e66))) (q (q (w 0x22d44328809025a 0x233442388c511b2 0x115400e85e50bc2 0x5cc44988d70f42) (w 0x60616189a6825b 0x5cc45a812d00f2 0x7400c85e50f36 0x261a096c9310106)) (q (w 0x146c0ed82d902ae 0x1784041812d02e7 0x7400c85e50f36 0x4b60d580de8107) (w 0x6de41d8acd086d 0xf2c0db89151925 0x166c2bd83e1076e 0x241c242859d0a06)))) (q (q (q (w 0x185c4ae87570daa 0x17f20dbc92b135a 0xe9c2738915122e 0x6ac1cc8d3d036e) (w 0x24044958745135a 0x1ba44988199025a 0xa2c603806f04ce 0x14bc1108ca50496)) (q (w 0x99c0d78c75141a 0x4b40d889dc825b 0x1e6c2f182670706 0x20c2f080190bca) (w 0x345c647412d803a 0x1d1c14941b799ae 0x99c0ed824d198a 0x2fc0db8c970503))) (q (q (w 0x15e4107821d05b2 0x9244fe8157049a 0x1e6c13381db194a 0x178400c812d0bca) (w 0x2ff200ec01d0106 0x15b465983b71962 0x1e82041c5051996 0x108c3d3412d8f12)) (q (w 0x20e5a9812d0106 0x7245678a690971 0x52c22881cb1976 0x644268826f029e) (w 0x42c55a81091896 0x4b66c284271b76 0x14f446282831015 0x197c29a880910ca))))) (q (q (q (q (w 0x28ac2e78d2d0bee 0x1b5c33b82130b3e 0x105c5a78c5904de 0x32ec65b82f10816) (w 0x12e41db84810bd6 0x28f44d68451097a 0x24ac26887330e8a 0x4b401b89011656)) (q (w 0x94400e82d71b0a 0x221404e81c8825b 0x6540c88b8f0296 0x21bc6dd810b0212) (w 0x12f460f88a68537 0x26b41db8c050976 0x1f94495865f00fa 0x1e040d0829b006e))) (q (q (w 0x23443e186710b5e 0x21bc46f88d70f4a 0x3614169812d117a 0x4b600e82d704a2) (w 0x15a414dcba90e31 0x20ac28285310b3e 0x20c44198829105e 0x2dd2159cd85105a)) (q (w 0xbc66e98dbb0116 0x230445a8db31161 0x2de417182ff052e 0x120424c8495126a) (w 0x10b656784bd0972 0xbfc06180f31959 0x35b445e886f0436 0x114422d845d09a2)))) (q (q (q (w 0xafc1788037085a 0x94416b82b3025a 0x612096cd85003a 0x1eec3ee807d02c6) (w 0x14142e588c30ef2 0x32cc2e742b3859a 0x1ccc38a82b30ad2 0x24ac4d689010e8a)) (q (w 0x845f742b39b0a 0x21641df8b5b09d6 0x130422c84570ada 0x232c3d384010f06) (w 0xacc46e88bf11a6 0x1d5c37b89010e2a 0x14ec50942b39b0a 0x1df4260807d11fa))) (q (q (w 0x44446688c50fc2 0x32d42e242cd91aa 0xb34159825b0ef2 0x2404268873308a2) (w 0x6c40d581b3006e 0xbc60cc8d85084e 0x74c08f86bb06ad 0x301458983bf03ee)) (q (w 0x197c11d823d030a 0x1f45358989135a 0x185c495825b171e 0xdc3f287811656) (w 0x6ac0d984c10f86 0x235c46488d10362 0x236c408886d11be 0x361400e819905e2)))))) (q (q (q (q (q (w 0x74e0848b52823f 0x14c42fc87451202 0x23440b847307e6 0x47c16c82af057a) (w 0x47e0968d85003a 0x4b601f8109006d 0x102208fc01d023e 0x22c61f814f133e)) (q (w 0x6ac4a98a750206 0x47a0fbc01d0216 0x7da08fc5e50bd2 0x42c0d581950142) (w 0x13ba0fbc11f003a 0xedc18087010de6 0x1c82178c3b1076a 0xc221abc59f0982))) (q (q (w 0x7dc01b4309824a 0x11cc111808c806f 0x1f72111c25101c6 0x88a271c7e11466) (w 0x1414557422384c2 0x361404683f30b9e 0xab40738bbc89cf 0xa3c14589bd0896)) (q (w 0x1c5400e82230492 0x7fc15e84d108a2 0xdc480873309ce 0x2eea28cc11f1b0a) (w 0x130447481870602 0x10043f3819900de 0x237446c88d31196 0x146413082d90496)))) (q (q (q (w 0x114427382bd03fe 0x7dc08f801d09a2 0x24043998673124a 0x361401b87570dee) (w 0x33c07d8002857b 0x1bc33c8185030e 0x92c0cc804503f6 0x7fc16c8b130a3e)) (q (w 0x2bfc26085310426 0x234437387e50ce2 0x237c46b88c90f4a 0xaf446d881110da) (w 0x19cc595892514d6 0x8c414a81f7006e 0x17a42f28d85023e 0x23464d82228007))) (q (q (w 0x9841188467135e 0x210c12c87ba806f 0x20c15982cc819f 0x139c2168269019e) (w 0x1c54399874508a2 0x372c4f8890109a2 0x7421380370f36 0xb5c1288d850006)) (q (w 0x20c3738cea8107 0x4244f840838006 0x14841b786a6823f 0x159c22c81f5038e) (w 0x1e8c4678849128a 0x13542cf85ad1966 0x7444ba41f78822 0x116428f84eb0a66))))) (q (q (q (q (w 0x1e9c6c985a30982 0x10440fb88dd11a6 0x238c47285cf09aa 0x6c421641d18a0a) (w 0x9cc65f8cde83ef 0x211c2e784c108ae 0x44446687a10a7a 0x2354404886511b2)) (q (w 0x84c0fb80cf03a2 0x28f437b845109ce 0x1c54399874514d6 0x2404595875709a2) (w 0xc00e879b023e 0x11433a41d19b0a 0x147428f8ccb03c2 0x23b450b871b09d6))) (q (q (w 0x2614399873b0506 0x130464382131a5e 0x119c2cf85050a62 0x211c41f88451086) (w 0x3614019884d1092 0x2d415c8cf4808b 0x159c1db84bd0362 0x167c65988cf1092)) (q (w 0x134422887450e2a 0x361448087330b9e 0x42c1aa8a3a83f7 0xc0467a844d01ea) (w 0x21342608b5b03ee 0x7ec46e88d30f4e 0x249400e85050b9e 0x1bdc48087330ce6)))) (q (q (q (w 0x11426884510eae 0x361400181d10462 0x1d140fb80ce83f7 0x7fe2288d851202) (w 0x1efc29a848d165d 0x115c13981f71016 0x1e8429e88470b9e 0x219446c8111119a)) (q (w 0x7fc0fd88d51012 0x28f422884e70426 0x240459584d10e66 0x740e88231008a) (w 0x25d2022cd850006 0x17e41b884130b4e 0xb620e8c2b914fa 0x7443e182c30362))) (q (q (w 0x21b440885090a0e 0x84c26085311176 0x28845308b410e8a 0x13ac0e7824883a3) (w 0x298428f81eb03a2 0x288429884c1121e 0x212c4688ceb0ce2 0x236c46f88d71192)) (q (w 0xc6c28083008a 0x17f42f18340808b 0x7462f1889e8107 0x33220fbca7d0912) (w 0x14141e7856d08a2 0x10a0fdc9010e2a 0xb6c22c8457038a 0x210c461879d02fa))))))))) (q (q (q (q (q (q (q (w 0x7ec40088ab1196 0x1a1c38a874514d6 0x47c33989011656 0xc00e80370f36) (w 0xb5c12880450afe 0x18dc5f081d0806f 0xa9a021c1f70e9e 0x178c44f813116ca)) (q (w 0x4c642e88010be6 0x4c42fb8cbd0bad 0x131402086ef0c52 0x285c47b8cdf0a42) (w 0x144438a87190db6 0x8e400f8667128a 0x15fc3438637126e 0x7d4455885d1002))) (q (q (w 0x10615b85311282 0x104384871f05b5 0x106400857f056e 0x285c15284650a41) (w 0x227c38f87150c6e 0x17e42e385e30ad2 0x16f43098041150a 0x1bc2020c1f50a62)) (q (w 0x25142628be30cda 0x1a1c50b871b19be 0x1043a787450e9a 0x38c298879b03ea) (w 0x16f446588431186 0x94416b80370c26 0xde022857f0006 0xf84020ca530895)))) (q (q (q (w 0x16742f1883d0ea2 0x1c6436d88f70b9e 0x253c66584510e2a 0x17da098c5310a0a) (w 0xfc20bec5ab0916 0xd3423541c5877e 0x178c358883d024a 0x173c2ea85f308b2)) (q (w 0x1c5438c86db11ee 0x71c31681c50ace 0x20d441f85310576 0x1f34098825f0fda) (w 0x1ebc0be80830356 0x14140d981b10eda 0x119c109878f0a62 0xabc16180828263))) (q (q (w 0x1ba400e813105b2 0x119c2988037008a 0x7140e340838006 0x12f40d9876d04be) (w 0xedc2d585ad08a2 0x15a42b385cf0baa 0x1d343a5871b11ee 0x1fb423382130106)) (q (w 0x1414001883f106a 0x2c43a440838a62 0xae43db87630f52 0x6ac05a81b30362) (w 0x1144019825d0332 0xedc2b485e3097a 0x1c6c492874508a2 0x19cc48083cf04ba))))) (q (q (q (q (w 0x14c404180331442 0x44a041c505008a 0x2aa46d782b90912 0x6ac0d887df0f7a) (w 0x166a058c8a10332 0x1ef41fb875f04e2 0x2b3c25c82c30942 0x178c45080b105b2)) (q (w 0x1ccc22885cf0b3a 0xf3c492864f0c6e 0x11cc01986731202 0x7404188450f3e) (w 0xdc02280030dd2 0x269462240838a0a 0x20cc44380f514fe 0x1b5c037807f1b5e))) (q (q (w 0x6c469e87e70f06 0x23040cc81ab0366 0x102058c84d10e6 0x12e416184a107ee) (w 0x178c05882d9159e 0x11442e78bf70b3a 0x24041e789250e66 0x213440b80330ce6)) (q (w 0x1ba400e85050106 0x10601b80450006 0x6c416c82c30c05 0x24043a281f70f76) (w 0x210c46180330a62 0xc02088cb115a 0x92a020c037008a 0x614152806f03d6)))) (q (q (q (w 0x20a449286370107 0xae40fb80430e9e 0x6ac3dd87dd1422 0x210c30981990362) (w 0x17fa021c5310b7a 0xf842cd85b9083a 0x2c63af881304e2 0x1b6c2f1889f0912)) (q (w 0x7dc3a787450c6e 0xb6455782c30f76 0x210c46185310086 0xdc02085bd1196) (w 0xde02280030dd2 0x12240958c6d0f91 0x236415c85e31146 0x27144808745119a))) (q (q (w 0x1f82020c0331656 0x24dc037807d189e 0xb6412882610f36 0xb0c0d6877d0362) (w 0x19cc34380410f7e 0x211c04685bd0066 0x7401b88cd118a 0x1f0a01bc0450006)) (q (w 0x1394579404185c2 0x15a43cd8d1f0e5e 0x6c416c825104c2 0x1d1402086710586) (w 0x2884480871b14c2 0x2344298884b0066 0x3672021c8df11ae 0x6ac3f281230106)))))) (q (q (q (q (q (w 0xae4019819905ae 0x20e42588df0f86 0x15a43cd84e10e5d 0x2d629882510dce) (w 0x178c23180b1114d 0x249431b86db0106 0x1f0c020874f0e8a 0x235c46885311096)) (q (w 0x32843f2404191be 0x2d2041c06f00fa 0x19fc33e8a6b0e2a 0x1b9c3cd8083126e) (w 0x1e040d882d904a2 0x10433882c3035a 0x232442588d10086 0x11401b88df11ae))) (q (q (w 0xde001801d0dd2 0x1df2020ccf50b9d 0x10e3f089831726 0x1efc51584890659) (w 0x2fb43a840458572 0x73c147883d09da 0x47c10182490bce 0x1ccc36d88ed1202)) (q (w 0x14140d58d2f0f9a 0x210c3d784670b3e 0x361401b801d1092 0x19da058c2d70006) (w 0x1de205ac59f0bce 0x14143ee8a11173a 0x6ac0d980b50b9e 0x1ccc33989250332)))) (q (q (q (w 0x227a05acd851202 0x280c46387bb191a 0x112c22683e10602 0x9242f381cf051e) (w 0x139c05a879b0406 0x240448784510e66 0x2c40198a21051a 0xc6c28037003a)) (q (w 0xcc02240b185ae 0x2c446a88470f7e 0x2faa022c003006e 0xb642f382af0682) (w 0x24044d5811f04c2 0x167c69787330e6a 0x2c66c2884908ce 0x173c2b68cd90acd))) (q (q (w 0x2d628288e311ca 0x231c3dd82b91455 0x12041878459016a 0x114425e84b9076e) (w 0x24043a2873309a2 0x2884487871b0066 0xc01b80450162 0x21f2089cd85003a)) (q (w 0xc041d583a31406 0xa3c296844d0692 0x924115806f039e 0x98410182d90496) (w 0x257448781130f36 0x134422884cb1442 0xcc480873309ce 0x7401b80450162))))) (q (q (q (q (w 0x28aa089cd850006 0x12e415c81318902 0x114408988d50f7e 0x74058803309a2) (w 0x1140018d85006e 0x2c6101824a808b 0x614037807d1066 0x6cc3f387830246)) (q (w 0xcc0cc82d70356 0x22a41a4821e8227 0xb6410e85e70a5a 0x25fc240856d04a2) (w 0x44c25e84b9076e 0x1c542288925138a 0x2d0409c86731656 0x1f1440b88dd0066))) (q (q (w 0x23644658401109a 0xc2658d85008a 0xedc05a4045806e 0x1c5439986f7097a) (w 0x24043ab845108b2 0x12f205ac5bd079e 0x44e22e8cbb067a 0x6640d581b30085)) (q (w 0xdc2f080448087 0x1e6c08f80b4808b 0x210c3c784670302 0x2de417182fe816b) (w 0x125424c81cb126a 0x2b3c25e84b909ce 0xa3448084510e66 0x6c46c280b50066)))) (q (q (q (w 0x2d600e8003008a 0x1f425e83b70ed1 0x134433987e108a2 0xb643cd8dcb04a2) (w 0x6b43be81b10302 0xcc04687a10586 0x11400e80b5108e 0xb6205ac0031b0a)) (q (w 0xb0c0d884bd170e 0x1ccc2ea84e708a2 0x213446e8b410e2a 0x2d446c88cb0802) (w 0x11602280031b0a 0x2a6c24e80dd1959 0xdc2f08044816b 0x18dc1f78036808b))) (q (q (w 0x271448087450ce6 0x212c0198d851656 0xb2a06ec0450006 0x1f9403e819f0e92) (w 0x6043c0879b1b96 0x6c433887a5035a 0x3614339892501ba 0x212c0198037003a)) (q (w 0xdc2f080450006 0x1d945c787d28007 0x284c01bc7df13b6 0x36c0c340458ede) (w 0x233c3f1825b077a 0x1142dd8d8f1a42 0x58c3b140458ede 0x36e3bf877b196a))))))) (q (q (q (q (q (q (w 0x96c06ecb910479 0x1d1401b818501b6 0x19cc4808687124a 0x229209cc76f099a) (w 0x1f043f18a1b0bd6 0x16ec6c78d21119e 0x6ac0d981398272 0x133448c819903a6)) (q (w 0x3ec090890c82c7 0xef4343871501ee 0x19cc4808a130b62 0x16ec39e87e70f06) (w 0x221c3d381ab0366 0x58c43887c511ba 0x66426f812d03a6 0xc2f484cd1232))) (q (q (w 0x17ac6864121803a 0x19cc4928b9302c7 0x6cc5a987e10efa 0x366c440882d0356) (w 0x133448c81990242 0xca400e80030bd2 0x48600185e9099a 0x21620becd090f51)) (q (w 0x26ac38d85fb0b8e 0xae432986570912 0x1f0433b88a504b6 0x16ec6c78d211092) (w 0x7162dd84a28303 0x74642688dd0fce 0x2c1c05d81170f3d 0x36c54f83bd171e)))) (q (q (q (w 0x1d140c28bdf1242 0x240401b89250c82 0x6d206dc76f0ce6 0x233c424811784b6) (w 0x36c2dd8d8f1a42 0x16c2022c76f008a 0x1e0c06dc1230b76 0x1f1446e88870fce)) (q (w 0x133448c8045109a 0x1a3c1c28068808b 0x5541178a8b075a 0x246429585290a4a) (w 0x1a626f831d18b6 0x1da20bec17d0f99 0x128c6aa8c57077a 0x36442078b0702fa))) (q (q (w 0x18dc3a289c50cee 0x19cc4808b2b124a 0x7440bec1810ede 0x1142f380690ede) (w 0xb5c16a81ab0366 0xc00e879b023e 0x1332034c1210332 0x6060ed832903ce)) (q (w 0x1962034c00300d2 0x260c3f0877d00fa 0x6643cd81ab0366 0x366c0c088470066) (w 0x1a6001812100d2 0x1d943e983bd14ad 0x4863b787df13b6 0x60615c81230545))))) (q (q (q (q (w 0x1ea43eb848902dd 0x17da0b7c7cd0fbe 0x195c4d5871b141e 0x14c403e8c050ca6) (w 0x315c3b68341107a 0x2e320dac7af108a 0x278c25a83c7174a 0xc7462d8d7f021a)) (q (w 0x2e720e8c5e309be 0x6cc34f877d135a 0x23344c187e10dd6 0x25420f3c8470f7e) (w 0x6cc3c1825b00fa 0x4820fbc7e70246 0x7ee3ed816f1646 0x7440da8b8f1071))) (q (q (w 0x211462b876d0bc6 0x1e6c0fd811f0332 0x2f7c37541ff8bc2 0x1dbc29889371b72) (w 0x21642448db6843f 0x21fc45082b904b6 0x24ac10f87bd0ef6 0x29ac4d5871b1312)) (q (w 0x194c32b89ad12d2 0x178c0e8876f122a 0x6640d981fb03fe 0x1e6c0d5811f0bc2) (w 0x7400180690bca 0x17840cc81ab03ce 0x1a42f2811f0f36 0x6ac0fb41d1803a)))) (q (q (q (w 0x236442687c51b26 0x6643cd811f03a2 0x7403485e50bc2 0x16546c1829283a3) (w 0x76c16b832902ae 0xc00e806903a2 0x1ea45c087d680d3 0x2f220e8c7e70fc6)) (q (w 0x53c60b8c7d1826 0x40c0c881951896 0x16ec01b41e78216 0xde3f087e70fc6) (w 0x4e601b856b0271 0x2b3c25e894707bd 0xf5444d845101ea 0x1e0c50d8de683ef))) (q (q (w 0x4e446987c5110e 0x74c01b856b03ee 0x133448c81e7025a 0x7400180690bd2) (w 0x12046d988168273 0x11cc22885bb0972 0x35b433d808d07e6 0x4b40e981391a9a)) (q (w 0x4e6034801d0bd2 0x371c62581490bd9 0x7ee1cd810b0322 0xdc2b5804503ed) (w 0x1d52022c4cd1232 0x14c42dd8a3b0572 0x1f343ef87e30f52 0x293a0ffc7e10fce)))))) (q (q (q (q (q (w 0x119c15c8123010a 0x9a435a84730b0e 0x2a6c561422384a2 0x8be1e989bd1986) (w 0x8a40e5807b1b16 0x1e6c11182d90592 0x1f2211cc4cd1232 0x16ec13482598eb2)) (q (w 0x23746c988170246 0x7fc11c884d0f8a 0x1a400181fb008a 0x4e43cd801d023e) (w 0x7fe1148022808b 0x72c13481a7045e 0x112c65d84511ada 0x6546e3808b01ce))) (q (q (w 0x1a41cd810b0322 0xc2f38139023e 0x2a92045c045003a 0x13fc38e82e9051e) (w 0x137c18e8c5b1232 0x1ea415c81d0834f 0x237211cc7e70f9a 0x7dc0be884d038a)) (q (w 0x69c3b782390ad6 0x5f62f38cbb0a2e 0x19ec2338bdb1a9d 0x27641aa425d8d6a) (w 0x1e8c3e088831092 0x1bc25c84811456 0x13fc01d83010886 0x8bc07a828f021a)))) (q (q (q (w 0xabc114807b076e 0x9740e5826905b2 0x16ec04284a284bf 0x237444387a70336) (w 0x69c12f884d0f8a 0x8e40be8cbb0a2e 0x47c02285e70116 0xc00e81390f36)) (q (w 0x5bc3f0404580d2 0x316438e8c888117 0x216a09cc31d1746 0x5f60268007193e) (w 0x113c27b8b310b35 0x100c0328bf704fe 0x654026817d0ae2 0x5f6213810b0322))) (q (q (w 0x2c8c27f828f1afd 0x97e26f831d18b6 0x1dec18081230c91 0x87c69c84ff0f7a) (w 0x195c4b48a6b1312 0x284c6bc81b50ca6 0x2e3a10fc08b0ede 0x211441c876d036a)) (q (w 0xa4c2ca8bb6836b 0x22c6d1821f01ea 0xb643678914843f 0xa361288c5717be) (w 0x87c0da81cf0c69 0x22c2b5828d1b46 0x286c45441b58ede 0x1f143f388870f06))))) (q (q (q (q (w 0x6d60da88d911a6 0x20e441e819b0611 0x87e3d788450f1e 0x26ac4ae83a11a49) (w 0x622146c6530cae 0xc0410f828d1032 0xfdc25c84470902 0x2b40088cc31536)) (q (w 0x3d4086803b00de 0x1ec1db83d3045e 0xabc16482290396 0x47c045822305b2) (w 0x25a4152403b8f36 0x358416c8653055e 0x22a409182690846 0x364c40b87e70f4e))) (q (q (w 0x6d401d884d0f8a 0x44c28b825f0bc6 0x17943cd811f02fa 0xc00e80450bc2) (w 0x874164404580d2 0x146c16c82490552 0xc034804503b6 0x1a62dd8b8e808b)) (q (w 0x5c3fa86cd0d5e 0x5dc2048b5d0d5a 0x16ec0cf85b08117 0x237444387a70f06) (w 0x4740a281410116 0x89410d80c302da 0xb64128826f006e 0x6c409681e716a6)))) (q (q (w 0x10b2045c2bf0bd2 0x19ec6b685bb08a2 0x2d4c04581ad015b 0x24640d881e7025a) (w 0x742f485e5099a 0x130a045c0450006 0x7b414f85110c52 0x8ec0c285cf03e6)) (w 0x28f407d80f7126e 0x284c34389250e66 0x167c33989011656 0xc38b76)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,1135039062928785502),(4,15302230151),(7,15302230155),(9,15302230163),(11,657604719695413264),(12,117656334876719),(14,138552827445342),(17,7674746351356409421964),(18,1630345),(22,14831837208),(23,14630510679),(24,73148498539327906729279638),(25,516155),(27,2810223328227624451739917795625834541903896606),(29,12656126863815968151604494541328346735575424908587819860992094),(31,95663820357678),(32,7626810005898595958426058768580636),(33,708174244883328355722165084222),(34,9298239962830680825950),(35,126033247002113479417102347),(46,103914453311518),(48,72846451641945773896286353),(49,4868350289999967943584164521066630),(50,91270203826323),(52,20771641890461717504311473008957325329),(53,23021215664975488893561380620701917209317658066969),(57,36574286196933771584536624),(58,918844286824349742),(60,4868347826211139938935301833932894),(61,936845490254913676),(65,968339893736579087),(69,76171181915145815012089950),(70,16107536496),(71,837766849148313738),(72,139102919458976),(73,125355869659270),(84,927837191354318991),(85,15302287532),(86,2810223328227624474027070333589289333148074046),(87,132503701921952),(88,1058442681200779406),(90,4624926720597215809274543045058700),(96,16174645294),(97,431410574768766036772551789967078814856974078173808753606012577193998),(98,16616688715103144019930474951534026758),(102,2810190652146528888636525638670177915852152863),(103,517271073310631095347533885830887205970022),(105,129359342861336818607169561),(108,129660319644891343849947155),(109,21270102388870783426819057847156056081),(110,747788327800960173447234052110),(111,16174530623),(112,316948316837003108563388940310),(113,126455716896870),(124,8634058128876541436064),(127,15619686605959621389879377383380983822),(129,968376734960574611),(132,14429708351),(136,9298249016208954138736),(139,309519165923708230582120095758),(143,118209983660095),(144,41875550224947931325540235127925628958),(147,703177750965524787600633831443),(152,66797763764725472429588540),(153,127008760193063),(156,623991603309663207251439222929),(157,7895922622210169888854),(158,264946673683342639256731639822),(170,1859756),(171,96768768655499),(172,1026937277300465858),(174,7600842272124739649670),(177,8855279414280326471707),(180,8080547694432385982598),(182,6936696433977169428620),(183,4746623645332499790841330591457310),(184,16980517096),(185,8855491124699466162336),(186,88521289482256),(187,959370085461631116),(190,623995230566737385510539616412),(192,11585118260681968443421),(193,47524322875161557932398246693529968662),(197,128108541436054),(199,1072104436920664117441204715567),(209,39881505357656919428002014874460094511),(211,73148867568802567227564192),(214,11611119761),(215,16175112368),(219,4929222279425650857263751677337738),(221,849255280063983366013995630606),(222,873790146729820294),(223,873792345753075846),(224,873796743799586950),(225,124804368777350),(226,296752146497424191516590739272011906015246),(227,14905419600110310195234),(228,873793445264703622),(230,1597612),(232,41875590750138549154942233575560806430),(233,14428921903),(234,1324083581899038726),(235,1324114368224616454),(239,8892375604000108069040),(242,343044839871536195212153815002792698806314),(243,599232802413234593920376373407),(244,267913531156577724585225308373372198041014014669447200),(247,932341339932188702),(251,188590895143629148915043280215934296441049668674387999),(253,5111766453829918882481805177651359),(254,981871589849776161),(255,62871522168867299112779921),(256,132503030710302),(259,10603716638),(262,6862972516324592582815),(263,1053944578930204810),(264,321265438430319699119964784956359499186314),(279,8412683686441143943313),(281,8620303888645783627377463232553007),(282,9297861642867312123931),(283,11142585609073675599919),(284,41875590750147011709624153107134398494),(291,995415928669397190),(298,1053959968669909081),(300,435803255584136401238161178650),(302,4908882922162229663066973006446654),(303,8966198611292263735503),(315,626468390451560581848026857632),(316,1378164161628233746),(318,126457998590099),(320,1094507216105758855),(322,41875590779866033767957858173535518762),(324,8892393618396201476263),(331,138554707320949),(332,1089999768255258822),(333,13614273653678325792872),(334,114852565094406981989916701),(336,316948317316762585062955171887),(337,1414163272303001626),(338,1414163272302936090),(339,1414162721943142426),(341,8523413693779649233055),(360,972895731106570441),(367,2028466291749516060052333485178886),(373,8892393618396201476266),(374,5111763977949803436259053355270311),(376,281787365697842301269304666085021188489254),(379,1135039612953878729),(385,5801363422547628973613456795877408),(386,253194009689542956831192558909989601927190),(388,17780331215455261638169468966566805518),(389,1085496716772638893),(390,12027664488512367419398),(392,12027736550504854511622),(395,1085481323139809415),(397,68916704772860842610278535),(400,37783322706010695080042525),(402,8523413693231168536710),(403,1035941177416278150),(404,131956899332271),(405,5801338663746843266007958142304288),(407,708130115437997659825648148505),(409,127243279833567804797796360),(413,10551947470165694996502),(416,8043618171438351753274),(418,711654512695451672),(419,72846488431829688939323532),(424,1089973375546343570),(426,86441664356061265778647062),(427,21270183533376267487242149000875835442),(435,1090003066924359855),(436,1053962173263995018),(437,1053962173398212746),(442,13429788193594314203180),(443,1040450275608510665),(445,232760536037143348928926007322),(446,1409048),(448,1026942225639678146),(449,9298244509318107234476),(460,708166386865487349834184376352),(461,1089998115900219527),(467,117660227149882),(482,40047740028864455664509108767893471382),(484,1085481323207401670),(487,316949224417041257691215495230),(493,1085494517279621265),(497,198094285153421644000561152017),(501,1085492868750647490),(503,4237612590693947576737298283598975930479657022),(505,138554706854005),(509,104576695564619044209549341),(514,119861331779735),(515,1089988771796639890),(516,1089990970819895442),(518,7545972485668620737230982064013362),(529,9297870667660967288857),(533,594245071879327059109264850984),(536,132503701938337),(538,125356205269134),(540,103367622207080622914215958),(548,62871780463815627778564240),(553,10537279608),(561,981870489063325789),(563,12483657786),(567,69823878793458374527279298),(569,15704883306),(571,15302230187),(578,38690090871215908245405758),(593,36224627257985444034218001570703073294),(594,12765628834750780792858),(610,194621209362531),(612,13959954525),(613,16242229475),(614,16242262243),(622,16443654361),(625,59487861748781018520331858116547493918),(638,73450803871286449283686566),(650,15638249672),(651,16108036296),(653,131956898930863),(659,127008090284167),(671,13429734148749316948012),(672,307042983687456028022492430370),(673,9335137988668561154249),(676,8670987641972487217325),(681,8486479672687237652682),(682,9335151500565008490656),(683,1135037413930541228),(684,1135039063399211180),(693,711654512695451679),(696,675620217716523094),(704,316950433269073898775002087484),(707,13825835086),(716,133604824105110),(722,8486479672687170502817),(727,103364831617144),(728,316948316283600786352102391825),(729,34457559077345611443757074),(730,16913441010),(731,134706416509078),(732,16913440980),(736,1090003066655006832),(737,2535600816706752625042970483589167),(770,14056981996249687916592),(779,1909596618668884030),(783,1819525176280154224),(784,14351864145614343323654),(785,8486466158039661658246),(786,14499438098204019736582),(787,1052281375515744511888757719051),(788,14942159955973048975366),(789,309517350763951759375514943502),(791,20771479611374824904953459660200058906),(792,2332742054721694262400277683683342),(793,1026942225773822146),(795,3547451),(797,14315123789751604543522),(798,14499591230488700059682),(799,3481873),(800,3547409),(801,14794739135668052885538),(802,2810137),(803,3449113),(805,3547417),(806,3416349),(807,3547421),(808,3023135),(814,37783101309053563100954672),(816,15385107008019447037972),(817,15200639567282351521812),(818,986407080079573139),(821,10883876259756947619846),(823,9731768348),(824,1409144),(825,1945625415687847998),(827,708174850526816272957429399599),(829,16241754226),(830,3383599),(833,1364661063757054014),(835,3547439),(836,34458075442046894512341010),(838,777499792744494537431679483933),(840,8892357585203753402528),(841,3285347),(842,3285357),(844,267427390867306544109615136794),(845,279805884750263087619675389990),(848,8043483046404751335483),(850,711649014735487006),(851,14942313105852063088706),(853,1035908187906162790),(854,1089951383434608754),(855,1080944184179867760),(858,11544002588),(859,12064467880474358923270),(860,80273610948728),(865,1085496718383546573),(866,3514703),(868,3187027),(870,1053922586415644778),(872,3383639),(874,3449175),(875,708177872841365309530366246959),(876,9335142493365753749664),(878,2842911),(881,3514715),(884,15705358563),(885,94905289007684416478355482),(891,3449191),(895,3023211),(896,13577366650333239574576),(898,264948790484262715057731133471),(899,132506990543009),(902,66800715536541482602315915),(904,279806789858045660521390358545),(905,26296350451642499535708185),(909,3481969),(910,113813212414112),(913,35063091988392191936053318),(919,109412398870107956040917039),(920,114363101438023),(924,127008761307271),(926,711647911263723535),(928,4685796232328730441991036960227472),(929,14056963983500848717912),(932,10551947470165694996494),(936,12765709898993713274909),(937,3383667),(939,1891582220159402046),(942,2842959),(951,927828394320977935),(968,50183245443869013043221637676206891055),(973,102266259095598),(981,623994626214575619725585899720),(996,38689980082640883326205978),(1012,13355924648408021327914),(1015,837749804301860922),(1018,927821796849270862),(1020,14362706006),(1021,927837191353647150),(1022,981864992377716826),(1025,76171219020333936612573384),(1027,94904624852840169098043423),(1031,13355960682703672369226),(1035,16912842876),(1036,981870484633411611),(1039,911162559004888579685101207569),(1069,118211594018951),(1093,117661704454304),(1094,8117553796210056487051),(1136,23878757080335574443966478),(1137,1612353544764842051),(1138,1612353544764842019),(1139,1825610005947136739023415943446534),(1140,13208413749512468447302),(1141,91276186993368266130579473),(1142,3383655),(1144,6420237140058287759494),(1145,13245338772204134760552),(1146,2941215),(1147,3449209),(1150,316948317648898574874971881534),(1151,13872496542763753201752),(1152,1860057022767808574),(1153,8892393619499203035336),(1154,14056995511447355031640),(1155,38690090871222505315172414),(1156,38690090808164963303604262),(1157,36574286196931022469922886),(1160,316947410622438425180156444710),(1161,13909376512964457709606),(1162,708167594684214036332414230542),(1164,8929305122594753274063),(1165,1026940026280878283),(1166,68916778559838786648817806),(1168,7600896314770914394139),(1169,8929260079450714431662),(1170,3547423),(1171,309519165923712734181814820878),(1172,13613976375965979590694),(1173,1927611017178366014),(1174,225322920576877649162462814222),(1175,11946606631),(1176,15436791927),(1179,11142315338119512449038),(1180,747772005199160331514836926478),(1181,118208171557006),(1182,15637995687),(1183,936862535705477259),(1185,132506722082992),(1187,118211527385238),(1188,309521583996834513706021339174),(1190,2596457950851595143243489612595248),(1192,1906700021816972425492386522808334),(1193,10671538318),(1194,127558852821167),(1195,132505648357536),(1196,963850593868234838),(1198,3481935),(1199,132505648308384),(1200,1906744597028558015456429025345550),(1201,1094492920239800467),(1202,119861130018911),(1203,32644945066125572801159182),(1204,3416379),(1205,2580767),(1206,16617195862012337906097615151594414103),(1207,1135026967227105375),(1208,1134987379708313724),(1211,8412710713539755106498),(1212,9335079440773222514848),(1213,1040449725382910154),(1214,1139536064882999490),(1216,127005405601962),(1217,8855274911783164182555),(1220,3481903),(1222,3121455),(1223,1135024764445753439),(1224,117661569892447),(1225,125908712865887),(1226,64080595611984007657504902),(1227,2810143),(1228,19608019702233996015977962838052519958),(1231,1080981022718935184),(1232,1053921484755705887),(1233,1085481873164337325),(1234,792729753295634571),(1236,139099966382240),(1237,3416445),(1238,3514655),(1240,14315123807345938333762),(1241,73148498426724170337534098),(1244,968356393055764614),(1245,129660762420795607546544142),(1246,14430003350),(1247,932341340804694166),(1248,8929061897423448850567),(1249,3383631),(1250,3416411),(1251,292181355580764792915323568154),(1252,34760011924706101771681818),(1253,1134993976173994014),(1254,1040449725382910094),(1256,1139543211708653646),(1257,97315437125678),(1258,1135004421198839854),(1259,2744607),(1261,8855148803289835233310),(1262,132502762291357),(1263,139104395567264),(1264,963865988372881454),(1265,62871780463815627174445190),(1266,1035945575462789254),(1267,125908443971679),(1268,8486488679886492393677),(1269,2393542236974530736983432948293646),(1271,76473450457222095885148360),(1272,102266259619903),(1274,927837191353917486),(1275,8892317050607614156998),(1276,117660831694943),(1277,127005338452110),(1278,15503745190),(1279,1085481321395232934),(1280,119857371611231),(1281,108203325499062034197168166),(1282,113260301844575),(1283,117658348355679),(1284,8929278060856559296542),(1285,972895731307430035),(1286,132506990723248),(1288,8486340030308973068315),(1289,316948316837003108563388907534),(1290,132505715417264),(1291,3383659),(1292,309521584070648513799190675530),(1293,279806791001833873330267201553),(1294,114363102224523),(1295,2596440615458919105842927888621582),(1297,13392912720395093475376),(1299,13392912726992700145724),(1300,13688060625574446301264),(1301,37783396492988639789695036),(1303,309521583996834513707028119632),(1306,381132868086438622483239765877504878977034),(1309,1134993975368638494),(1310,3416435),(1311,3088755),(1312,12323366402967816757262),(1313,91277847263391892178780174),(1314,132506722099376),(1315,284757342233196325944452268058),(1316,69521315265629591570571398),(1317,8633913992245169733770),(1318,32644945066126123295170586),(1319,32340979549718945017839630),(1320,837765196256469035),(1321,1099011914909499543),(1322,309519165923766777377276010522),(1324,13872496541113814605912),(1325,9298249001915302977622),(1327,977398780709625990),(1330,103915594293390),(1331,109411771653779054783848495),(1333,3416427),(1334,132506722107553),(1335,56221544654215406439940154),(1336,264948790594866604011866636302),(1337,14765654175),(1338,10671571094),(1339,9298248997517256466510),(1340,8412701704691098599584),(1341,132505916866767),(1343,8412683685340961161351),(1345,117109666349102),(1347,8412683686994054316182),(1348,118211393167510),(1349,1040449725315760270),(1350,8412710713540291920066),(1351,118211594215559),(1352,1026942225639629000),(1353,8412710711340798976150),(1354,11543904272),(1355,936862535503962271),(1356,1085485721589465289),(1357,1026940026482163906),(1358,968389382498336903),(1360,10066747431),(1361,118761685573767),(1362,8412683683694915371158),(1363,2454463750047115261847743436095526),(1364,711654509138894875),(1365,113812541005919),(1366,113260301639771),(1367,15436447846),(1368,113812541137055),(1369,132505044336838),(1370,13087531094),(1371,981902378188660782),(1372,8043744266731232739423),(1373,1035925782508257414),(1374,8486285988213157945478),(1375,125908712800351),(1378,8043708237934213775455),(1379,104576031414278396255133725),(1381,2535568627847326109536965464662042),(1382,963872585442344983),(1383,14497194144),(1385,119861130412127),(1386,10671513742),(1387,125908444364895),(1388,87971601793171),(1389,120407261962387),(1390,7896134285344537362527),(1391,108203214796074095909085222),(1392,14765596832),(1393,1053959974374162527),(1394,963883579619401744),(1395,2454456315757160167703254554320910),(1396,963883581632667694),(1397,1080981572138434655),(1398,981902378993967162),(1400,264946673646399610962649014289),(1401,316948316837003117360555835430),(1403,1080983771698561119),(1404,87421510361227),(1405,129206845071506),(1406,936862535503962251),(1407,12685107320),(1408,133056142303399),(1409,70730683825120790760251596),(1410,14765629585),(1411,4612231017210527285310),(1413,8412688189493700214941),(1414,84628054184646193696653329),(1415,8634058125577939419334),(1416,8966158070098450620623),(1417,13356005721448725102666),(1418,76171219020335037466517712),(1419,32342381650910976496230442),(1420,132506722099345),(1422,86441664356061815668711446),(1425,73451099019200975894929615),(1426,114363102093451),(1427,114852565094406983399596124),(1428,2332702436106670082195404007612430),(1429,1873567821649920062),(1431,316950433342874385868051415102),(1433,2596440617272824533274312479211590),(1434,10737918001),(1435,41875428411633557427346043898807697455),(1436,38689980082640332966412314),(1437,309517654766505787482681237533),(1438,2596448045819939095722619451408464),(1439,856719797112265680298453819418),(1440,15237587128865224638523),(1441,13577744960948678787176),(1442,118761685926023),(1443,10588994098295986184221),(1444,14765719633),(1445,1085463729074946190),(1446,132505044336775),(1447,69521204589670402503540930),(1448,118211594469465),(1449,10603716655),(1451,15906570445),(1452,9298244509318241714380),(1453,13208413754460270772294),(1454,127008023134343),(1455,139098959618097),(1456,932356186829086859),(1457,8855477612254001168582),(1459,132506721820832),(1460,8929264583050610270409),(1461,8671005660219488985293),(1462,14497218719),(1463,14765719711),(1464,1085482419764977679),(1465,9298244509318174605513),(1468,8929206035155875692742),(1469,103365838373009),(1470,132503768924305),(1474,103365704155281),(1476,14295892128),(1477,132506990485703),(1478,1040450275608510671),(1480,131956899332135),(1481,86441110967250403264249873),(1482,132506990485680),(1483,8117288055794293702795),(1484,87971601817747),(1487,86443472294623518904279066),(1488,86441553801714655652192281),(1489,14765645969),(1491,846851936530965895563809734663),(1493,14056995511447355031656),(1494,119859452289114),(1495,132506990280785),(1497,7505328436485266815150815311478868),(1498,86441553675605619815735313),(1499,131956899332262),(1500,972895727079514247),(1503,2028466291749552967052931537059858),(1504,299607786669183913019509448718),(1506,569518614729860658275137683650),(1507,247603725590029680316829155334),(1508,1040450275608019079),(1509,72846267160997539205456072),(1510,8892357585203552075936),(1513,69521204589668203077582931),(1514,76171219020326789786992841),(1515,12618090910408166268950),(1516,14765719709),(1518,1044962122311327951),(1519,594267439737468380210417491995),(1522,73148055839996933675016393),(1523,8929206035155875651785),(1524,1040449725517127827),(1525,14020088512500852293692),(1527,247614002861602096447494873094),(1529,13208765037980051890274),(1530,1058460275534053515),(1531,133605160050835),(1532,9298244509318241714379),(1533,1058460275534569670),(1536,70730204196260227071967433),(1537,127008760971369),(1538,86441553689108172293513230),(1540,132505111208096),(1541,133606837706953),(1542,1026942225236975816),(1544,544759813907237043329574289551),(1546,1040450275608486035),(1548,1139530566184034442),(1549,8855477612254001307846),(1550,70428415467721786926940354),(1552,1085497268004839597),(1553,7896044218846057586715),(1554,96218677100583),(1555,86441553765684210439553055),(1556,227808473242741080245412249614),(1557,16617053857904990317674203731435069449),(1558,596757829582529963340015952072),(1559,5111763977949803476796947828408523),(1560,6125881973788204061160757061345310),(1561,7969961822627082592394),(1562,986403780873633931),(1564,1058463573800632415),(1565,73148055835457595490033799),(1566,133055739748507),(1568,8486470663288824971398),(1569,69521315270132641979064454),(1571,968391031765778567),(1572,1040455773166624934),(1573,968361891486384273),(1574,69823878766432928203858114),(1576,73148498426724169733521542),(1577,2089335797133173826439968242941962),(1578,111829918476951087208980562),(1579,8855274904080005603375),(1581,125908511481958),(1582,8412692696942356586638),(1583,8892393611251523592342),(1584,128107534688406),(1585,73148498426724169733521551),(1586,127008760782983),(1587,8634058129426230091926),(1588,87421308977238),(1589,1139543212312354989),(1591,981902376645509215),(1592,1049465171377447046),(1593,117660429033558),(1594,125356138160300),(1597,1089992620489990290),(1599,11544018974),(1600,21270183513565901537832296685938810894),(1601,1035948325181448397),(1602,37783396506511534373797948),(1605,532377693099054028217438560394),(1608,232750863449850680044907839502),(1610,6862977020473640075402),(1612,1085496718249033901),(1614,774706557485211706),(1617,69823066893483515380318342),(1618,8744810635517526139046),(1619,136123913954124955811270482328714163101705),(1621,17780290650635751476184418908645834769),(1622,923341288442667156),(1623,267427390608980069483643527194),(1628,1135028616763613340),(1629,1135026966354985116),(1632,8892326058356624605360),(1633,1026937277300359313),(1635,1062978720112394410),(1638,7748560361343505580127),(1641,2596448045517486203315688227454990),(1642,8892357585203820658882),(1645,21270183525947115799089427287791763526),(1646,16108036313),(1647,13355929156955920621615),(1648,113813010899089),(1649,132505916399761),(1654,16108036305),(1657,10671571086),(1659,8117553796213210562699),(1660,126456924520550),(1661,708130114515660456140170567694),(1662,1135037410910355612),(1663,15385147557460469604381),(1666,132502963740844),(1667,1085471425857708205),(1669,15938563406965527789630),(1670,8855419025868774957083),(1673,69521204589668203077222534),(1676,7158129430351393734795),(1677,16242204843),(1678,8080601732130087682126),(1679,1053944579064004651),(1680,133054732361806),(1681,61147023406922231373257586619848196130),(1683,931007077698989341285574049822),(1684,47524647472956074956047890093449797664),(1685,389317258583422336307220360116642202902560),(1688,16980091000),(1690,94905289007684416478371869),(1691,777502515631768517173306130479),(1692,6125867118507732276264404146053134),(1693,8855491099955487432747),(1696,7626810005901695470844333410418766),(1697,8855364976073895190575),(1698,15975159617400802197518),(1700,62569069307989413369864326),(1701,127006881423399),(1703,14631141466),(1707,139099832049809),(1709,39880612797918093910871897825685676079),(1710,132506990534832),(1718,9298248978823746617406),(1721,940910601112712702931940065340),(1723,1103500120501665942),(1724,47524079486250547640262190856686264342),(1725,596757829619378413292138127536),(1728,589408940768860818863183612919642048421911),(1729,124808999395466),(1730,16242229367),(1734,990912328638873675),(1735,133050571612176),(1737,9298212957725321977899),(1738,73148535320199122744590422),(1739,599232500218713724002093088918),(1740,73148498561854700959154326),(1741,133057014063216),(1743,1080990919330308294),(1744,10589007625589757820990),(1748,5801308944722312586652475870928910),(1749,2596448045517006457338991084781582),(1750,5801001898112290524254821591261201),(1751,708167594684214036332414230550),(1752,139100703899706),(1757,1035923582545551507),(1758,8043618171440365453455),(1759,316949224417041257691215495227),(1762,4237612590693947576732160348865613756487155774),(1763,69823398966410836710654086),(1765,73148498557335157607760031),(1768,932332544376094859),(1771,15906668715),(1772,1139543210835968173),(1775,1139543212312682646)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1305694 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15c2089c1b10089 0x42c5cc8191026e 0x20e2096c4270736 0x2124422876d00d2) (w 0x22942dd861680d3 0x7d449b892d1312 0x233c061879e8283 0x5044028861115e)) (q (w 0xd3c69086168187 0x14c449b89671312 0x1a406181fd1342 0x1dfa034c76f16a6) (w 0x1a4061cd5b04b6 0x1df40cf81f680d3 0x96c49341418f42 0x2c1c424877f119e))) (q (q (w 0x12e425d8451076e 0x1dbc5a98069092a 0x96c50f40698f36 0x213446e87830b76) (w 0xdc0a0806911a6 0x137c26689190ede 0x74022812d16a6 0xc04581130f36)) (q (w 0xeb467681a6806f 0x1a618e89190a52 0x5165678b6905fd 0x2c1c112845102ee) (w 0x1743f18c7f05b2 0x309a02ec7db0fa2 0x1e8c42488a5033e 0x185c2dd8d8f1a42)))) (q (q (q (w 0x69e3428989135a 0x8940bb80b50289 0x135c0aa82c305b2 0x8f20a2cbb713fa) (w 0x2d4c0a281cf0186 0x69c0a0879b025a 0x1dbc2f38b5300ba 0x4b43cd803700d2)) (q (w 0xc022808b0226 0x4bc2d8405d803a 0x1e0c45485bb033e 0x23743f388870f4e) (w 0x179c034805d109a 0x44c0968b53006e 0x1e6c00e8003008a 0x2d4c05640378116))) (q (q (w 0x740018113025a 0xdc0d6808b0f36 0x4540c4405d808a 0x19cc0428925184e) (w 0x16ec483812f0b0e 0xfcc6a7837d1232 0x179c0aa867b08ce 0xdc0d68c7f00ba)) (q (w 0xc00e812d16a6 0x44c045879b008a 0x337427e8292806f 0x216c5e481dd0646) (w 0x64409b81950ae2 0x176213810b1732 0x24b2034c1210fc1 0x1e9c3c188a9033e))))) (q (q (q (q (w 0x2c0a056c84d1b26 0x97c28b8ced05e6 0x178426f8c5b1646 0x20e4640883c8187) (w 0x11ca09bc8450eda 0xabc1618bad027a 0x2a6c1bb82fe827b 0x27f40798593195a)) (q (w 0x3ce1478105176e 0x26f42268acf1899 0x5dc07989bd016a 0xb6413782250396) (w 0x178c3b78137027a 0x7402e80c300d2 0x2d63cd80030bc2 0xabc298812f195d))) (q (q (w 0x96c16c877b0eea 0x2d41288c571a86 0x17406180690bc6 0x1e6c00185e1003a) (w 0x1e0c12d80ac816b 0x1a42f1876f016a 0x178400e805d0186 0x2bc2056c79b0006)) (q (w 0xb0c0cf82d904a2 0x2343d0877d1146 0x1a40568847119a 0x17843cd80c30bc6) (w 0x2b600e800300ba 0xd3c5268b3512cd 0x353c2988085025e 0x23440b84730b0e)))) (q (q (q (w 0x31fc06185e308ce 0x178402e80ad035a 0x22c3cd8113006e 0xde0228003003a) (w 0x1334295851b0491 0xc022c1db0652 0x55c6c1408b806e 0x1794149817305ae)) (q (w 0x22c056c4c70b2a 0x7401b81db0652 0x57c32e40378006 0x19045c980b902c2) (w 0xef4380871f124a 0x2d4c3b7878104b6 0x6ac0d987c30fca 0x22e44281990362))) (q (q (w 0x1c0438f868701b9 0x23443c0825b077a 0x20c404288d70bd2 0x2bfc2d740b5910a) (w 0x79c3f28b53016a 0x133446889190116 0x22e41888d70bd2 0x25a44e289ab07dd)) (q (w 0x25440c28d1f0ca6 0x1e04091825b0106 0x6ac0d987c30fca 0xcc46b81990362) (w 0x237c418808b1096 0x2d601b801d0006 0x120407a822f0975 0x19bc0918a551922)))))) (q (q (q (q (q (w 0x45c3c085af055e 0x24643f28885010a 0x13340fd88d11a3e 0x212c41888d7117a) (w 0x371a06ec8df0116 0x73c0a240f38736 0x26ac4c48dc5047a 0x194c32b8969138a)) (q (w 0x1f94097819f030a 0x96c04187a501e6 0x212c01988d70f02 0x179c45388df0116) (w 0xc41880b501ba 0xb22089c037003a 0x8bc1698cbb03fe 0x33fa096c10b025a))) (q (q (w 0x61425186530642 0x1e9209bc12f0066 0x221404281370336 0x236c46f87c30272) (w 0x4b43f288a71096 0x7400188bd0b5e 0x179c0898453006e 0x7404580b501ba)) (q (w 0xdc41888df0006 0xd244bd88848117 0x249c4b38117076e 0x2d6298825b0106) (w 0xea02ec05d02f9 0x6cc02e80c30bc6 0x234442580b50f02 0x20c446f88d70bc2)))) (q (q (q (w 0xc04585e5006e 0x2d43c08453003a 0x17842f288d11096 0xc00e88310116) (w 0xde01b88d711be 0x2edc0568003008a 0x74001803703b6 0xa0c0a881d08007)) (q (w 0xf41028c53055a 0x41418086a51222 0x84c2258447168a 0xb544838c7f08a2) (w 0x162c13880d707c2 0x1f3c51d8a090b1a 0x1f743ef87d90fc6 0x17a401f8b2b147a))) (q (q (w 0xc00e80df1b0a 0x153c6008514806f 0x35742bd83830bd6 0x2a8c149403b8796) (w 0xf842c782711576 0x167c58384510896 0x1142f58676808b 0xec3b78a1301ea)) (q (w 0x26b40cc803705ae 0xfc5958a3d1256 0x6ac06f8d850bd2 0x1b5a01bc003003a) (w 0x24ac4d680370bd6 0x36140d580df007e 0xde0d981b10006 0x35b42b884511771))))) (q (q (q (q (w 0x6440ca81d30296 0xee213810b0206 0x23f44ab895f17a5 0xfcc55784510982) (w 0x35b40e684730cf6 0x30401d80df008b 0x742f48037015e 0x363201bcd850006)) (q (w 0x23f4291811d07c2 0x18dc26081f50dd6 0xcc5958a6b0ce6 0x1f7c11c82b90262) (w 0x167c3e687dd0f52 0x61c5b8857a8077 0x22c07a8d988117 0x173c22885030076))) (q (q (w 0x2404399859f160e 0xee3cd892b135a 0x21244678d350fc5 0xb5c01d808b8f82) (w 0x37c3cd86730c6e 0x1e0a056c1990362 0x21343e287e71b5a 0x26b40d881b3015a)) (q (w 0x37c0cc879b1256 0xb5c64c825c815b 0x361405685e70362 0x7400181ab01be) (w 0x1f425140b5806e 0x2d442687e70f06 0x2b42f381b10366 0x740cc81ab01be)))) (q (q (q (w 0xdc3cd8d850006 0xae40988690815b 0x1f6c3e887e30fce 0x11ca05ac7cd0f52) (w 0x9ac23386b51a6a 0xee06f879b0076 0x1f044248d35119d 0x30c2b5803a8187)) (q (w 0x4c425d403b8f36 0xec5be83dd055e 0x19cc31b879b0186 0xee6e580df016a) (w 0x32ec28a8b6704b9 0x37c6c2803b0bce 0x2b400e8dcb0006 0x2c64443403b806e))) (q (q (w 0x1f4042818b0f06 0xd54211818501ea 0x21343e287a70246 0x24ac4d680b50076) (w 0x372c00180df1b0a 0x7405680370f36 0x3614022801c8077 0x248a022c00313ba)) (q (w 0x257c25c8b4f0932 0x179c6b6845112ae 0x7346e580df008a 0xec4ee801d006e) (w 0x212a01bc003015a 0x301409188a70bd6 0x24ac04189ad030a 0x1f0c06f87e50f02))))))) (q (q (q (q (q (q (w 0x6640d881ab0366 0x19c201dc003003a 0xfbc59b4045815e 0x19c2056c84b0066) (w 0x18dc05680d793ba 0x24ac33987450dc6 0x212c6e580331682 0x20c446d803b008a)) (q (w 0x746c280371192 0x27343b740378006 0x21da01dc06f16e2 0xe8459787b30912) (w 0x15dc18083b70a5e 0x140c5ee84f90af6 0x1b5c2cf82d70b9e 0x1ccc4d686c50cee))) (q (q (w 0x2aca056c9011256 0x44e1a480dd863a 0x2714563846b1106 0x22943298489024a) (w 0x1f0446787e30cee 0xec05685bb11ba 0x13342f581ab0366 0xc01b81d30bd2)) (q (w 0xf2c22440ad803a 0x37a08bc31d1892 0x6c405641098212 0xc00e8109007e) (w 0xd422c8332815b 0x1a9c1db85030602 0x15e42bb85010c52 0x123429781cf038e)))) (q (q (q (w 0x35413981290916 0x8fc128825304ae 0xa843758a2b0bf2 0x1d9415c81f5126e) (w 0x1f1c3e787870fbe 0x1d5c3e687a90fb2 0x18dc34389010e8a 0x77a06ac59f0ce6)) (q (w 0x140c225810987ea 0x241c2e781af08a2 0x284c07a89bd05ae 0xec0cc859f01aa) (w 0x37c48087330366 0x1f1467d87e681ab 0x3540454129909a 0x19cc31b84cd0bda))) (q (q (w 0xec49589ad0252 0x22e0cc80df0366 0x22c2f38da90471 0x37c0cc892b135a) (w 0x16ca045c1b30076 0x1d442fd85ab0b5a 0x179c4528489024e 0x27144d580c30302)) (q (w 0x614329864d12d2 0x21243f182b90246 0x30e46e87a30f82 0x35618e83cb0e81) (w 0x22a096c4890539 0x6cc01d80c30b76 0x7421381ab01be 0x1e6c0cc8003006e))))) (q (q (q (q (w 0x2212045c1b1015a 0x27141fd846b0226 0x118c0928c050ca6 0x17a42f588d1114e) (w 0xfbc69b40ad8f86 0x194c4b489c51356 0x2b44258123030a 0x1f0c06f87e50076)) (q (w 0x20c40d881ab0366 0x740cc808b11be 0xaaa045c003006e 0x192056c5e9099a) (w 0x7ec0798d9500c2 0x6440ca804d015a 0x353a030c4270216 0x26b463f86b5180a))) (q (q (w 0xea098c0df1256 0x28ac09882af16fa 0x31fc1be819b01be 0x205c2f58d4f0912) (w 0x2bc33d85bb0d6a 0x2d9c238825c8263 0x114428184b90896 0x4a42cf8b070b9e)) (q (w 0x284c39989ad01ea 0x30c2dd89011256 0x2d4213803b0ad6 0xb2205ac0df0262) (w 0xf740118579045a 0x8e5be826d07b6 0x22c0308131016a 0x2d6001801d006e)))) (q (q (q (w 0x1ccc0e78c030b9d 0x9444808687047a 0xb642dd8d0b0076 0x13341f9867b16fa) (w 0x37c00e85e9057e 0x1a42061c00313ba 0x73424a8791035e 0x2c1c08a837c8253)) (q (w 0x24ac4d687490312 0x330208ac12f0b76 0xec25e84bb04da 0x4a46a7413196e2) (w 0x37c33981150d0e 0x16ec4ee846718fe 0x73433d88170262 0x18405a89dd0186))) (q (q (w 0x7400180370116 0x124417b82fe816b 0x332061c5e7091e 0x30c24080450046) (w 0x22f4437801d0d22 0x2d43f280d70006 0x22c03080df007e 0xde001801d006e)) (q (w 0xae40fa8aa90f91 0x1f9c3ef87d70b7a 0x1163e687dd0f52 0x1ebc3b6807d1809) (w 0x2dc45364061907a 0x3d40c58061122a 0x7449589ad0306 0x6ac06f81b30332)))))) (q (q (q (q (q (w 0x25ac5da408b8006 0x1de444f86eb016b 0x230c42187bb1422 0x22c06bc5bd1196) (w 0x6cc0d58199008a 0x17943cd85e10bc6 0x26ea045c1b1006e 0x1e04091869f0106)) (q (w 0x6cc3e18d370fca 0x212c01981b10356 0x742f081990116 0x22e01b85e50f36) (w 0x6546dd85e31b79 0x1d8a08ac10b0322 0x245403e817b0dd6 0x1b5c694818300c2))) (q (q (w 0x24ac33989ad0c6e 0x116022856b01ae 0x9b41ee8cfd0af1 0x1e6c02280d796fa) (w 0x22c08a85e301be 0xdc00185e50bc2 0x35c0664045803a 0x11446f87e508c6)) (q (w 0x7408a80df0bc6 0x22c01b85e50f36 0x94412c40458006 0x42c0c8818f023a) (w 0x336019867303ea 0xecc25e84430525 0x1bc5b8876f039e 0xb64128893715e6)))) (q (q (q (w 0x1f2413882af16fa 0x7d4001812f100e 0xcc33986370d0e 0x353a06bc01d019a) (w 0x33463f80d70bc6 0x19c42398aaf0b7a 0x22c02289dd08ce 0xdc2f085e50f36)) (q (w 0x34aa022c003003a 0x26b41a4834f01ba 0x2aa4244869f06f6 0x1f5c0fa82b90d1a) (w 0x1f343d487e70fbe 0x11ac08988388117 0x49432989c507f6 0xd043d7884500c2))) (q (q (w 0x75a06bc84d107a 0x18f434486690002 0x134c66f40018372 0xa0c0f08001099e) (w 0x201c152823f042e 0x1a2a000c1f5126e 0xa1c13c853f0d2a 0x17f42fd81ed06f2)) (q (w 0xa940b38165024e 0x1e7c15c81810912 0x37600088d30f7a 0x22a445086eb0f6d) (w 0x26ac4c4881901ba 0x195c326896914d6 0x35e06b89150ca6 0x156c0d9803b0116))))) (q (q (q (q (w 0x6643cd84df0afe 0x3762f081ab01be 0x25a453589890001 0x372000c6530cae) (w 0x55463240dd8362 0x4d402689dd0ae2 0x42c0c8819502fa 0x6840454113884e)) (q (w 0x22e3d487870eca 0xec045856b01ad 0x137c2bf855b0046 0x178c06e879b0bc2) (w 0x4bc000402381be 0x13142fa87048003 0x1a2c128869312ce 0xabc141827905b2))) (q (q (w 0x7d440382a501a2 0x4cc1d1408b825e 0x1a744c4895d047e 0xf142c3834f0116) (w 0x4bc000818901ea 0x7346a781f50262 0x31fc40b815508e6 0x37c01189dd08ce)) (q (w 0x178c3cd80dd0226 0x178402284df0bca 0xc00e80370afe 0xde00184310047) (w 0xc01b80af0181 0x310201bc0230462 0xbb44de818b0212 0x32942a781d9051e)))) (q (q (q (w 0x28340d785ed0706 0x326463a404584ce 0x8c13381af008a 0xde01b801d0006) (w 0xbfc1fb8d770b35 0x26f40c5857b128e 0x153c652828f0516 0x179437483831842)) (q (w 0x6bc00e80370bc2 0xde001802304ce 0x3194045c1ab0149 0x2fa2068cd1b1892) (w 0x6dc0df80a50806 0xb6405f80d10502 0x31d46eb821d0af2 0x9244fe824d02ae))) (q (q (w 0x99c0d7803703b6 0xe00e80030046 0x16142e7401d8bbe 0x2064282880708d2) (w 0x19c433d8c7f1a9e 0x119c0468473155e 0x28c1da40239b0a 0x2c171801105ca)) (q (w 0x1f7a01bc49b04ee 0x245403040d19272 0xdc3b780d10ad6 0x127c01181cb04d2) (w 0x23dc36c84810926 0x26b437186870c6e 0xb4c49586730eae 0x94416b8dcb13e2)))))))) (q (q (q (q (q (q (q (w 0x36143cd80190006 0xe5c5f74023803a 0x61407d84d30a66 0x2d6c291845708b2) (w 0xf3c091835519be 0x31fc35a81f50982 0x2abc338837d0cf6 0x26b4233808d08e6)) (q (w 0x1bdc5958a6b1256 0x2fba01bcd850eae 0x7c22b84590a66 0xf3c49c8cdf16b6) (w 0x1e1c50484e313b6 0x1f943e687d90fbe 0x19cc343879b0fc2 0x1d5c37b8b2b14d6))) (q (q (w 0x29fc55d401f9b0a 0x3604251827100de 0x1e6c0c1806101ea 0x35e49589ad0ce6) (w 0xe3c06b801f0fb9 0x24ac4d68d29084e 0x18200fc79b1b0a 0x7c3b78c310946)) (q (w 0xdc0e585dd1a52 0x1a1c0d581b10366 0x47c4958673135a 0x1e6c00c84270006) (w 0x7e0cc801d1b0a 0x31fc35a819b006d 0xb1c16289f106fa 0x8c00f82d91b96)))) (q (q (q (w 0x1e6c00c84270006 0x7e00185db003a 0x1e04091808312a1 0x96c3cd8d1f0f86) (w 0x8e3cd88d70f02 0xd143d481a10ec9 0x176400f40378ad6 0x11546df401f8006)) (q (w 0x119c0468671155e 0x20e4d4837d0ff2 0x7c00e80030356 0x6c5e340d79262) (w 0x46c21d84eb01da 0x1b444768b0d0232 0x1cfc39982130c96 0xe9c3b685d500f2))) (q (q (w 0x6cc3d7878f159a 0x211426085050362 0x211c41f87ed1086 0x212c420883b1092) (w 0x7c118801d0066 0x6e0cc80d71262 0xc0c1cc83cf0655 0x1adc18640799262)) (q (w 0x16c407d80f700e2 0x2c7448a845916b6 0x1e5c2ee84c11846 0x22543ea87b50ee6) (w 0x95447188e503d2 0xcac03c8505074e 0x6c40d983030732 0x24ac3ab89ad0dee))))) (q (q (q (q (w 0x24c400e80030036 0xc2ed819901ae 0x1e60dd84388037 0x20c00185d90035) (w 0x7c00e80031262 0xc0426088e88037 0x164455084ee8107 0x112c22683e10602)) (q (w 0x3ac01e866a81af 0x2c3408c87ef03aa 0x8407a810d020a 0x1d4c5ad84eb01ae) (w 0x1cfc399864b11da 0x1fb441a85050baa 0x211442484c10462 0x154430440218bb6))) (q (q (w 0x1374084c2c501bb 0x842588a9b08ce 0x20dc3c787af0eda 0x6cc0d881991082) (w 0x2aba010cdbf0006 0xd440de80e3134a 0x12dc225815907f2 0x29fc4de8a8912fa)) (q (w 0xe419940e3915a 0xf9c4d8850f0782 0xec41b6834908da 0xc4407184b51536) (w 0x227c31286210d66 0x6142ee806f00e2 0x21f44d686e3137a 0x1d5c07a80f701f6)))) (q (q (q (w 0xcc07085b11256 0x1e743ee8a110ef2 0x22ac45688c71086 0x109c010880110ba) (w 0x6cc0d881ab0332 0xc00f801b1b0a 0x73c5254021803a 0xec4180835d09de)) (q (w 0x12d422d8a9b123a 0x61406b806f0073 0x26b451e86f701ea 0x2cac3ab80e1110a) (w 0xcc09185b11256 0x1f943e187810982 0x232446d88d11096 0x361401088bd10de))) (q (q (w 0x7c00d85db003a 0x6c40d581990006 0x8600185d90366 0x434082828f14dd) (w 0xc042978b328227 0x44c2db844d0c12 0x130423382c504c2 0x44e2ed88451092)) (q (w 0x2f9c4be84b7076e 0x45641b88410bba 0xd3c61484810225 0x21142ee883d024a) (w 0x1fc0d887af0bb6 0x20e41de81ab0f9a 0x842288d85022a 0x1db4001801f0036)))))) (q (q (q (q (q (w 0x36c2089c01d0366 0x20e4089811f9436 0x1f343d7876d022a 0x6cc0d881ab108a) (w 0x176c6c2802108a2 0x74001801f0036 0xed402b824e8227 0x41418086a503de)) (q (w 0x35c0e78b5b021a 0x15e3f184e31412 0x280c0e782d70499 0x1bc07a844d0602) (w 0x177402b84a31b5e 0x28f449589ad0332 0xcc3ab86f71656 0xd3c59f8b5a80af))) (q (q (w 0x1f5c50487d31552 0x3a449741158fbe 0x267c18084091406 0x36bc07a844b089a) (w 0x1bdc02b85dd022a 0x24ac3ab89ad0dc6 0x66428281130066 0x11440d981b10356)) (q (w 0x6c2ed8d850042 0x38a02bc003003e 0x3d443e89ad173e 0xcc07085b11256) (w 0x210c3ee8a110ef2 0x1bdc07a80d681c7 0x2cac3ab80e1147a 0x1f0c26080330246)))) (q (q (q (w 0x236c468884b0fca 0x746c280e300ae 0xc00f801b0bb6 0x6cc0d881ab0332) (w 0xc2ec802108a2 0x124c24b84088043 0x113422384b9020a 0x2d6c242830108a2)) (q (w 0x1414239867b0982 0x119c01987570dee 0x2abc33885d90b7a 0x176c00e80211352) (w 0x86001801f0036 0x1bc4de803901ad 0x2c740c2888101ea 0x1f843df89830086))) (q (q (w 0x22d40cc81ab0362 0x233426088470066 0x10e4d4808c8073 0x17642ed88d50072) (w 0x1d5c4d68a3d0dee 0x16f4019892b1656 0x8446b88c5108e 0x74001801f0036)) (q (w 0x7e18287cc8037 0x34a433b85030105 0xf2c2ee817113c6 0x6ac0cc85db0f36) (w 0x1982010c1b30362 0x168c13982b101da 0x337c29183730a82 0x2824129825703ea))))) (q (q (q (q (w 0x1f1c3ef87870eca 0x35e406887a90fc6 0x156c2f780210ede 0x6c40d581990f36) (w 0x8653585db0366 0xe63ee8b1d0f75 0x843f28b1d0f85 0x1a1c37b801f0072)) (q (w 0x1d5c07a810d135a 0x377c49586731656 0x6643cd80191b0a 0x6ac06f81b30362) (w 0x8603087cc803f 0x6c00185d9003d 0x110c55d401f803a 0x161c4ab8ab3169a))) (q (q (w 0x353c403834f04e2 0x130429183490bba 0x11cc0fa8aaf0cf6 0x29ac63f85d90bb6) (w 0x19cc59580cd0c6e 0x119c33880330b7a 0x7c4ef8aaf08e6 0xc3cd80190bb6)) (q (w 0x341200fc01b003a 0x6c00f826718d6 0x47c41c401b8006 0x21143e687af0eda) (w 0x16ec341401f908e 0xe63f287e31862 0x1a1c0c28bdf0475 0x15e4958673135a)))) (q (q (q (w 0x363c3e0825b01fd 0x8c02b8d9b0b76 0x1dbc4f881f50072 0x36c3bd40238f36) (w 0x233c43f87df0f7a 0x7c011c02311a2 0x6c2ed84cd1232 0xc0d981b10332)) (q (w 0x1e6c00c81ab13e2 0x7600185d9003a 0x19c433d85bb0199 0x312c6ab8c9d08e6) (w 0x6408580f314ea 0x6c00185db0f36 0x9a424f801e8073 0x119c16282d90db2))) (q (q (w 0xb1c36c82d8803f 0xb145c24057893e 0x48c0cd8daa80c3 0xdf463f867b010a) (w 0x20e33885870d6a 0x20c03080370045 0xe44f8801f00ae 0x1e6c00c84cd1232)) (q (w 0x6c2ed801d0bbe 0x7600185d90006 0x176c00e85d906cd 0x8200ec0030036) (w 0x7e42588491b42 0x9cc535854114cd 0x2cac1dc825704a6 0x334c6858d451672))))))) (q (q (q (q (q (q (w 0x1d943eb812b0b76 0x1ea43f187c70fa6 0x3762011c1f50fca 0x73c04185011482) (w 0x26244ae8251047e 0x2064690865712a2 0x7d401184a3122a 0x37c00f855b0bde)) (q (w 0x233c0e287de8047 0x7c06a802311a2 0x6c40d980df0076 0x13342ee81990356) (w 0x1e6c00c85db0bb2 0xc00d801d0bbe 0x7344be8690803f 0x1e6c00c801f13be))) (q (q (w 0x5c428984d90bbe 0x6600d801d0006 0xac05f83a90115 0x55c12689df1bb2) (w 0x99c0ed8c750a02 0x5c426684d90032 0x6c2ed801d0bb2 0x5a40c940038006)) (q (w 0x6e08286648033 0x7613d81051575 0x331c1d882270ab1 0x82c1b280990496) (w 0xa4c0748350803f 0x52463489b88047 0xbd420a8d128057 0xbfa01ccc410812)))) (q (q (q (w 0xdfc481403b93de 0x2c3c1d682f305f6 0x22e13e8c508107 0x15602a804d0c45) (w 0xae213814d0055 0x179c1a880271495 0x1c00285e30bd6 0x2744a940bf83b2)) (q (w 0x144b28ad318de 0x1f7c2558890813b 0x1cbc2988a22819b 0x12b443b40d58c1a) (w 0x26ca06bcaad0fae 0x178c1cd835103b2 0x101a06dc107000e 0x53c53a40df933e))) (q (q (w 0x36e08380db01c3 0x25a46298275054d 0xd4c33f82b50562 0x13045388937149e) (w 0x263a071c63103ea 0xc5c61640d581aa 0x170a079cb4d0796 0x1ea42ee898f0572)) (q (w 0x1f8c3e685e7019a 0x15c4ed80d481ff 0x3fc24a81b11746 0x1f743f185050982) (w 0x33450387cd0fc2 0x35606d89910bce 0x17744c782b903c9 0x20ec2f3860d0f6a))))) (q (q (q (q (w 0xedc517898e81ff 0x29e425d805708a2 0x7d407f84950362 0x12ac447883b1126) (w 0x279c00580f301aa 0x179c06689e1140e 0x1ce42f180db1322 0x26442f385e3099a)) (q (w 0x178c1a840d581b6 0x1c06a8029004e 0x10bc39140d5817e 0x14c403940db8852) (w 0x3562f580d480e7 0x3ce1ac8c63075d 0x130429882330e75 0x230414b850511fe))) (q (q (w 0x22b445888b9116a 0x183454d8075117a 0xf0c079407588a2 0x178c005800700ea) (w 0x43418f844d1512 0x27c525407581aa 0x1d6002807503b2 0x3ce3ed84ad10f5)) (q (w 0x2d1422683f50635 0x21f207fc00b1536 0x1ca083c7dd095a 0x220453b88871a86) (w 0x2c1403484ad10fe 0x365c5a2407388a2 0x41c502810d00e6 0x3fc24889c113ea)))) (q (q (q (w 0x1c2ee807501e6 0x1ce2f180d5021a 0x1f2c3f389db1299 0x184430687e10fbe) (w 0x1f84256888080eb 0x1ce2f580728227 0x26c1a8814f1275 0x26e086800703b2)) (q (w 0x318c547847d1275 0x26c086800706a2 0x178c03985eb01aa 0x2a7423d8b4c80e7) (w 0x250a04dc0d5021a 0xbe45e6818b05ae 0x3cc08680ff0922 0x1cc04d80d50016))) (q (q (w 0x43400389b28017 0x35405f800b0bc6 0x354086800b01c2 0xffc26685008017) (w 0x2c0ee8b5d0646 0x274005c5e701aa 0x96c40c862e80e7 0x20f43db88a90eea)) (q (w 0x1d425388a31142 0x227c25387dc80eb 0x4342cc8a9c8137 0x129c3f3409d80e6) (w 0xa462e40d59152 0xc7c2268a9d013a 0x2a742048073021a 0x2c06b8c47000e)))))) (q (q (q (q (q (w 0x227204ec073021a 0x274070c7db094e 0x166442d409d8016 0x1cc08689530052) (w 0x1c61d40ff813a 0x2c07f8953000f 0x2e04e8073021a 0x1fd2039c14d1ba1)) (q (w 0x221a04ec6a5095a 0x33ca07fc7e7095a 0x31bc04b805580aa 0x45656989650016) (w 0x25c0508abd02b5 0x6ac4a98a750276 0x259456981150bca 0x1ff208ac02f0016))) (q (q (w 0x1f8208fc6a5094e 0x1c42094c8a3094e 0x208c41e87751032 0x1f2a098c4a71142) (w 0xeb2099c823094e 0x116c221813782b2 0x4f602883b28273 0x4de1fb8445026d)) (q (w 0x129c09886a11079 0x4cc0d881b302de 0x4409e81368283 0x441fb8159088a) (w 0x110c49f8a9a826f 0x2640a0413d8022 0x93c0a0414581ae 0x1284210859b0522)))) (q (q (q (w 0xc4c58581450e1a 0x4f422384b7097a 0x17842f28011143a 0x38409b85d901aa) (w 0x35c0058105023e 0x2694007413d8216 0x3840a08435028b 0x12e42108a52829f)) (q (w 0x2a6c22383a9029e 0x4dc09e83c302b2 0x17642f080d50dd2 0x4409480e10bca) (w 0x41408580d7023e 0x4f62f181150016 0x1f344ed8aa9149d 0x4a409887d70fbe))) (q (q (w 0x127403a41318266 0x4cc09481410976 0x25f425b407581aa 0x5641fb8a868283) (w 0x116c2dc414f8786 0x9fc2018bf70b36 0x2aec1ae8afc82a3 0x26f41fb859705fe)) (q (w 0x264044807482ab 0x11441ae8a010762 0x47c0aa844b150e 0x17642f086e902a2) (w 0x26c070814f0bca 0x4f454489bd0016 0x254a03ac5e3022a 0x5442b88089812e))))) (q (q (q (q (w 0x1d42ec85e10dd2 0x45409e802f0016 0x2544a940758bc6 0x100c2b885971576) (w 0x4f403a80d71882 0x2c2f1802f022a 0x223c25587dc80eb 0x224c25587e0822b)) (q (w 0x10cc3a98c54827b 0x36c47f890b0e66 0x14143f18a091476 0x5560668a070956) (w 0x2d420afc4511691 0x31542e6830107c2 0x23b43a988f716b6 0x184430687450e96))) (q (q (w 0x1f7a0b0c5050982 0x1dd20b3c8a1094e 0x5845934169894e 0x230414b88bd02df) (w 0x5de45a88b91162 0x21fa0bdc4ad1105 0x1f8a0c0c7df095a 0xf8462a417b82f6)) (q (w 0x315451f88fe8307 0x63e2288a050b3e 0x17da0b7c59f02dd 0x1414308860d1756) (w 0x6b622e8be6834f 0x1f8a0c1c183088d 0x2d0a0dac8a5094e 0xd2439d85530e36)))) (q (q (q (w 0x18342288a1911fe 0x32120dbc5050a62 0x29e40d887b50572 0x296c44a883b036e) (w 0x281c0aa85310a0a 0x45409e80cd131e 0x18444fc89e71322 0x17742f385eb00ea)) (q (w 0x23b43998a58822b 0xeb40aac30116b6 0x237454d84c106b2 0x179c43988d31182) (w 0x24220ddc4510bba 0x26e40728293039e 0xc0421f847f009a 0xd641d88139075a))) (q (q (w 0x1144005860d1536 0x2864398890a838b 0x22e445882970982 0xb8c17283ac83a3) (w 0x6ec0e881c503a7 0x141422885dd0bce 0xa5c2988b3c8377 0x141430688b11182)) (q (w 0x5fc3288566838b 0x14c40cf806f023a 0xed423f801701ea 0x218c3e888730f26) (w 0xb8c0088015137a 0x7140ac891b05ce 0x14140dd83b7079a 0x179c00586150c1a))))))))) (q (q (q (q (q (q (q (w 0x6ee22d84510bba 0x5fc58980fb11cd 0x1bf437a892514d6 0x73c34c84ef03f2) (w 0x3943e182930572 0x13435c80cb027e 0xc0421f847f023a 0xec409c83ad00de)) (q (w 0x12ec1b683590332 0x14c40ac8a9b0982 0x21bc46d87a51096 0x23443f2881110da) (w 0x18540dd88bd11be 0x17ac230800b0c22 0x116c1c785dd0bce 0x23040e888bc81f7))) (q (q (w 0x12bc1d682e3151a 0x17742f380fb08ea 0x174207dc45d08a2 0x39414981cf1226) (w 0x10fc608804d1372 0xec41d681390602 0x18443068a9b06b2 0x6ee0e984510016)) (q (w 0x71600880150d5d 0x71454681590375 0x233408888d50982 0x2c07d88b511ae) (w 0x117422d85dd0bce 0x4fc48280ce81f7 0x10fc608804d1372 0xd641d883ad0272)))) (q (q (q (w 0x2c308860d1536 0x22b422885e70bd6 0x232c03a88c70b3e 0x2a340ac81d30bba) (w 0x3ec46488ad19f2 0x1d4005845b08ba 0x6c40a940fb822a 0x54e1258a82827f)) (q (w 0x5fc2b6807d04a2 0x1bf447689250e2a 0x23743c184c116b6 0x141430a860d0fce) (w 0x18dc3758a828377 0x1c7c12788490f82 0x2ccc2b381cf0982 0x18340dd85311292))) (q (q (w 0x16020ddc5050c22 0x96c0a941d18c1a 0x2a0a0a9c60d04a2 0x2494127817f00fa) (w 0x15b434d871f039e 0x6ec3ef877b02a6 0x17ac30a860d0a0a 0x13a20ddc5dd0bce)) (q (w 0x756308860d11e6 0x190c3a986cb1765 0x1a64139874503e2 0x184430683570bf2) (w 0x1d4c33141d78982 0x1b2413980ed1766 0x14dc29a89b10856 0x754286850b03ae))))) (q (q (q (q (w 0x235442382b90982 0x1e84466811111b2 0x1efc40488651166 0x4fc0a180530376) (w 0xe941d4847f023a 0x112c22380f50602 0x1d4308840b07ea 0x17742f385eb08c2)) (q (w 0xedc08a801b084e 0x12e40cc84b7079a 0x6c43dc411181f6 0x141429881d10572) (w 0x22c44608841052e 0x4440ac413f916a 0x12e425b83b7027e 0x17ac2f385dd01f6))) (q (q (w 0xb8c223411180ea 0x5dc17f413f85ce 0x123c23884470626 0x17742f384810922) (w 0x30945414177827e 0x1f0c0a98acb05e2 0x6c41d4811d00a6 0xd8c1fa844708fe)) (q (w 0x1e040ac85310982 0x234446d884b0d72 0xf3445e88df11ae 0x5dc25b84b90222) (w 0x1d400586110c1a 0x6c2ee85e70bd6 0x44608a80fb027e 0x14c06781530c09)))) (q (q (q (w 0x111c23f83a90286 0xf340ac877907ea 0x17ac30684b7076e 0x179c46188ad027e) (w 0xd8c2ee88cb118a 0x11c416882fe82ef 0x1aac0bb8491091e 0x4fc08888c9115a)) (q (w 0x1d400580fb0036 0xae43d940fb822a 0xd2423f88391a3a 0x242c50c83e1072a) (w 0x167c2608451031e 0xc043a981828223 0xedc2b38b330e2a 0x12042fc8111096e))) (q (q (w 0x167c0b7853102c2 0x3fc50285050982 0x41c089818102f6 0x1844306811501f6) (w 0x179c2f580750016 0x73c55340fb8bba 0x141430884050046 0x41408f411188a2)) (q (w 0x2594005893f089e 0x5640aa811581ae 0x114407080d71536 0x59c260811108b6) (w 0x26c2ef81b50bb6 0x5408f411192ca 0x2fec0b341558022 0x25941f0843f18aa)))))) (q (q (q (q (q (w 0x1524009416181ae 0x5de006800b0146 0xd6c1a883b10366 0x13040e781670bd2) (w 0xc04221890b1406 0x23b43a98161022a 0x3542cf85cd0e66 0x2a6c0ac81110976)) (q (w 0x1844306845108b6 0x38406b89650996 0x14140058155036a 0x1bfc2b341118136) (w 0x182208ac60d0a3a 0xd2408a852f05aa 0x130425c83b70a0a 0x26c0da85db02ce))) (q (q (w 0x12dc0ac84470832 0x2c070815501ae 0x259403a81290222 0x337c010411581f6) (w 0x8cc38a8657142e 0xabc304852f0ace 0x4a430a860d0262 0x1bc0d8813302ce)) (q (w 0x47c08a8b61076a 0x113422381050832 0xf341db850512ca 0x55406b84b702b2) (w 0x12e40cc80e10016 0x13042ef81290222 0x1d40da85db02ce 0x3a08ac0fb0136)))) (q (q (q (w 0xc408f860914ca 0x2c1fc84450832 0x1dd2018c0e112ca 0x96c62b89db0676) (w 0x4c40a28a828263 0x112c07a8105023e 0x1c542b682510062 0x1bf4476852f124a)) (q (w 0xc041d48b5b1666 0x176c0b384c1022a 0x2594308860d0bbe 0xedc04d8505036a) (w 0x35c25b8159079a 0x664070800b02aa 0x3ec09481110972 0xa6c2b3403180ea))) (q (q (w 0xed44788cc70a5e 0x18342f68365003e 0x26c282800b0c22 0x44425b83cd076e) (w 0x3542cf80d70252 0x1d407d81b50062 0x14c45148c54822b 0x111462841318c1a)) (q (w 0x59c2f4801f022a 0xf841fc811f0262 0xedc04d850512ca 0x4a408884b702b2) (w 0x384005815501ae 0x6d401880d50b3e 0x276a08ac07501f6 0x516094825b02d2))))) (q (q (q (q (w 0x4cc0a2829b0ad9 0x184430685ed003e 0xf341db809b0a0a 0x3542cf80d7096e) (w 0x41408f81b50062 0x44408a844b0016 0x3ec4b280750252 0x59c2608cda82c3)) (q (w 0x111c18081610bd2 0xedc01880d5022a 0x18443068111096e 0x141403a81b512ca) (w 0xc607d809b0252 0x5dc670808f0191 0x331c02781bf004a 0x1c741c383890762))) (q (q (w 0x12bc2588a9b1522 0x91466340258016 0x41413e8b570046 0x105c57d83b105fe) (w 0x69a027c5e9181a 0x28741b28cc70a5e 0x13c2258105023e 0x59c2f480250b3e)) (q (w 0x25f406a848102de 0x6b400581550062 0x35c09480e1036a 0x132c07d89650136) (w 0xae4020408f80ea 0x26ac47b802117d6 0x1c7c38b8719124a 0x7c09981450ada)))) (q (q (q (w 0x112c082811f006e 0xf340ac84170932 0x17a4012808f076e 0x25f406a816f02ce) (w 0x183428280310902 0x26c26586110c2a 0x6b40da80e10252 0x55403a896501ae)) (q (w 0x3ec500800b01f6 0x4040a48a74803f 0x225c2548884804b 0x1ab42cf81b68063) (w 0x1abc35c86cd0d56 0x10cc098404192e2 0x12dc06d890b076e 0x1042cf85050982))) (q (q (w 0x1ae436686ab0d5a 0x1064b886af12b2 0x2922012c025003d 0x2c0128041012e) (w 0x1d42ee85e7003e 0x130406d87428083 0x167c29885f70a0a 0x1ae436686ab0d5a)) (q (w 0x18344b886af12b2 0x26e0808a74811f 0x11d43118097011e 0x179c020848108f2) (w 0x177400f80750016 0x23e2588c108083 0x15c40c8827d0036 0xac03989bf032e))))))) (q (q (q (q (q (q (w 0x2c02084270216 0x1446794041803e 0x53457c80df08fe 0x7c03a800b15ba) (w 0x53467940738082 0x2c0128add003e 0x207c6a040c98082 0x2bac3068285019e)) (q (w 0x23dc38a803115c6 0x19fc340867d1356 0x68c57181f5126e 0x17ac57485e704b6) (w 0x2b94064806f012a 0x1cc0a68af9092a 0x1834575802515ba 0x177400f80750016))) (q (q (w 0xac53a40258082 0x94020c10b0063 0x152012c01f0016 0x15600f80970016) (w 0x6ac4a980a11579 0x2c4ac80738016 0x94017805518d2 0x1cc4dc4055803e)) (q (w 0x7c02a810b0016 0x7c02a810b0112 0xe40738a7480ab 0x154569810b1882) (w 0x2c03a801f004a 0x169461c8c2e803f 0x25941e589e913ce 0x2a3461c8bd4804b)))) (q (q (q (w 0x27e44ab84bb0aa6 0x25941e589e913ce 0x31c401289f68073 0x179c2ee8b590072) (w 0xf2c005896513d2 0x117401d4025803e 0x13645fc403988b6 0xf2c01c40558f56)) (q (w 0x111c09b811e8073 0x2a241898be7020a 0x7c1e580390282 0x2c0aa80e1004a) (w 0x240c1c3880280e7 0xe0a03ac0830626 0x39455d82930486 0x153c608804d1372))) (q (q (w 0xec409c8903087e 0xbec17784911566 0x2c22e880300aa 0x179c012801f0796) (w 0x136417f40898bba 0x123c23a8b591532 0x22453d813f0922 0x7c1e585e70bba)) (q (w 0x2ac55d4089804a 0x2541338382812b 0x4e42a2854f00e6 0xf2c22e890306fe) (w 0x554070801f1536 0x256012800b0112 0x38401283cb00e9 0x25453d808900e6))))) (q (q (q (q (w 0x151c0074073803e 0x47c50e83650a5a 0x6b4027844b020a 0x29ec03985e10996) (w 0x2240708155012a 0x7c1e5800b004a 0x13e2498a72804b 0x1ce00f80250796)) (q (w 0xd8402a834317f1 0xeb423a8a7b0aa6 0x1cc2f38b5918e2 0x7c1e5800b1906) (w 0x1ce0d580f880ab 0x9400f83cb0bb6 0xbcc5ac407580aa 0x2260418c7113ca))) (q (q (w 0x12c420d8b990941 0xd9455c409594e6 0x6ac4ab8553012a 0xf2c005808916d6) (w 0x1d402a8025003e 0x22c047844a80ab 0x17ac49d89bf0322 0x42c005802b0bc6)) (q (w 0x15d2015c02500aa 0x50203ac4d909b6 0xe61e580750072 0x70400e81510bd9) (w 0x2a5c1d88abb012e 0x240c2a2837f0dd2 0x1d4015800b1536 0x42c54480390796)))) (q (q (q (w 0x1540128427156a 0x9f46a4401d803e 0x303454b83b11576 0x1d400e8a7b0896) (w 0x109c0858ab51512 0x2c1e5802500aa 0x13c569401d803e 0x2642012c01d1322)) (q (w 0x6ac4c8402b94e6 0x2c541a188028073 0x2b4c01c84bb0922 0x7c01285e715ae) (w 0x26445b6801d15a6 0x5456e4025803a 0x223456e404f8022 0x2c25a841515b6))) (q (q (w 0x156569848f1322 0x941f5848f16de 0x2b4c4c88ad7009e 0x9600e801f0016) (w 0x5fa044c1051885 0x20e449086eb12d6 0x162045c7d30f66 0xd441c182410486)) (q (w 0xd7c61a844118a2 0x1ea407187cc811f 0x94425687d90f9e 0x6cc3b783830116) (w 0x664083801f0c2a 0x178c0bd818101fe 0x1144fa801d01ae 0x11f40a18c4101ea)))))) (q (q (q (q (q (w 0x2a6c00f808f023a 0x22404e801101e6 0x7406b85e30016 0x153c1c585eb004a) (w 0x2a6c01d89030a8a 0x12dc25d845b08ba 0x27400880f3003e 0x7401280d70112)) (q (w 0x307458a403b8016 0x124454d85e708e2 0x274008803b0926 0x2c07980d70112) (w 0xee012801d003e 0x116012800b0082 0x317a047ca730075 0xc9a04ac97d0c02))) (q (q (w 0x12f422681a51972 0x11745e58a9a8143 0x2afc04780950142 0xec0858ab5008a) (w 0x109c00e801f0016 0x2a6c5e2403b804a 0x22404e801107d6 0x7400580f301ae)) (q (w 0xec1e883d7004a 0x11f455f4045803e 0x113425a8a9b0322 0x1140858ab51882) (w 0xec1eb83d1064e 0x7c00e8025084e 0xae4526401d8016 0x12ac611883b0f6a)))) (q (q (q (w 0xae45138520803f 0x1f8c3d481f51476 0x263c306801f0f9a 0x9620a845e803f) (w 0xee1b18b2508fd 0xec41a481b1003d 0x6cc4c889e10146 0x9401d8329003f)) (q (w 0x33460d8531062a 0x179c2f1898f099a 0x4f44f3800b0bba 0x25944c8801d0bd6) (w 0x259423784bb096e 0x744c889e713f2 0x7c2978706808b 0x9401d85eb019a))) (q (q (w 0x12ec2f385dd16e6 0x740228a7b0bc6 0x7e005899112ca 0x27fc10782670491) (w 0x9401d801f03b6 0x17ac2ee85e716e6 0x264453d8965003a 0x30e41e4401f808a)) (q (w 0x123c17f82f7062a 0x11400f84930922 0x26444b289f913ce 0x96539801f803a) (w 0xb8c18a809b1329 0x11e41d883ad012e 0x124400e800b08ea 0x9600f8025091e))))) (q (q (q (q (w 0xee0128073003d 0x222a022c09717e9 0x11455c8b991972 0x12ec005803b0bb6) (w 0x7e012801f0356 0xe425e8a5f1b3d 0x742f185e7099a 0x96005801f15a6)) (q (w 0x942ee80c30055 0x7c5698ad7009e 0x312200fc01d0016 0xc7460a8c330386) (w 0x70c6c18962804b 0x2f408b402b899a 0x1a4462481db1af6 0xd645fd802b16c6))) (q (q (w 0x9422e8a9b1522 0xc741d982e500a2 0x137c0058c5b12f6 0x20e2015c01f003a) (w 0x24843d98d430c56 0x6040898121095a 0x27201dc0ff0ede 0x2d8a00ac011002a)) (q (w 0x1161ff843f099a 0x17ac01d83290ff5 0x6c40d985e3099a 0x1ce015801d0c2a) (w 0x22641c84ad0f99 0x179c25d85dd00e5 0xbfc18c824680e7 0x12442478a9b011f)))) (q (q (w 0x2c079801500e6 0x104015801f003a 0x35a020c01f0016 0x1ce015804114e6) (w 0x340748ca30525 0x30f420b84091276 0x2c0d484b10896 0x10406b810b003a)) (w 0x26e039801f0056 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,47688366808428672603910637177354313742),(1,1048670),(3,8929206034601757237383),(4,15302230151),(5,1106015),(7,15302230155),(9,15302230163),(10,927848736226328671),(11,657604719695413264),(12,66195846712790655993757830),(13,120411020517523),(14,1884255),(15,14363000927),(16,47524322875165791460532466453152391200),(17,1089987120783999126),(18,69823436044572409723961478),(21,13960339551),(22,14831837208),(23,14630510679),(24,986406526565662854),(25,516155),(27,86871888756769),(28,117661569917023),(29,41875550224947931325540241727076163631),(31,95663820357678),(32,131956093878367),(33,1139542658865430640),(34,4868357730638665244166069329486024),(35,126033247002113479417102347),(39,963883583042273375),(42,8006850815422218485855),(43,139104462569629),(46,623995230898850852376012914847),(48,139099832058001),(49,4868350289999967943584164521066630),(50,91270203826323),(52,5111761502068839273137235732848670),(53,23021215664975488893561380620701917209317658066969),(57,131956160987231),(58,16175112400),(60,164715775148945458607670569150975611944974),(61,936845490254913676),(65,72846414743955678869184710),(68,927843788423684154),(69,2297229951785060643962605348218120253865115662),(70,16107536496),(71,4685801185902682181845446974603458),(72,139102919458976),(73,125355869659270),(74,626470506071744911847397539990),(77,1090003065178955871),(78,7600770207383070752863),(84,927837191354318991),(85,15302287532),(86,8929264581399396221087),(87,132503701921952),(88,1058442681200779406),(90,95206265867811681332355089),(95,14698274951),(96,16174645294),(97,76171219006822039091372226),(98,16616688715103144019930474951534026758),(102,1053959971152937055),(104,747786512751789650465547075598),(105,129359342861336818607169561),(106,1135026963469008991),(107,119860593147999),(108,129660319644891343849947155),(110,9335151500566149431469),(121,125907907100767),(124,8634058128876541436064),(127,1135020366399242335),(129,968376734960574611),(132,1139544860908953773),(147,703177750965524787600633831443),(148,1080983767940464735),(150,114852565094406981922807837),(153,981880386882363438),(157,7895922622210169888854),(158,1080981568917209183),(159,14497276099),(162,72543592668941800184356911),(167,73450656225275166661820566),(169,64381572427037340669976593),(170,981891931754774623),(171,96768768655499),(172,1026937277300465858),(174,7600842272124739649670),(175,14764679249),(177,8855279414280326471707),(182,6936696433977169428620),(184,16980517096),(185,8855491124699466162336),(186,88521289482256),(189,1089984370125455455),(190,623995230566737385510539616412),(192,1053955573106425951),(197,128108541436054),(214,1089990971021189321),(215,16175112368),(218,1089990967195222111),(222,873790146729820294),(226,131954482659440),(227,14905419600110310195234),(228,873793445264703622),(230,1597612),(233,13960339651),(239,8892375604000108069040),(253,5111766453829918882481805177651359),(256,132503030710302),(259,10603716638),(262,6862972516324592582815),(264,321265438430319699119964784956359499186314),(282,9297861642867312123931),(283,11142585609073675599919),(298,1053959968669909081),(324,8892393618396201476263),(332,1089999768255258822),(337,1414163272303001626),(338,1414163272302936090),(339,1414162721943142426),(367,2028466291749516060052333485178886),(373,8892393618396201476266),(379,1135039612953878729),(385,5801363422547628973613456795877408),(388,17780331215455261638169468966566805518),(389,1085496716772638893),(402,8523413693231168536710),(404,131956899332271),(407,708130115437997659825648148505),(413,10551947470165694996502),(419,72846488431829688939323532),(424,1089973375546343570),(436,1053962173263995018),(437,1053962173398212746),(442,13429788193594314203180),(445,232760536037143348928926007322),(446,1409048),(448,1026942225639678146),(449,9298244509318107234476),(461,1089998115900219527),(467,117660227149882),(497,198094285153421644000561152017),(501,1085492868750647490),(509,104576695564619044209549341),(515,1089988771796639890),(516,1089990970819895442),(518,7545972485668620737230982064013362),(533,594245071879327059109264850984),(540,103367622207080622914215958),(561,981870489063325789),(563,12483657786),(569,15704883306),(571,15302230187),(594,12765628834750780792858),(612,13959954525),(614,16242262243),(622,16443654361),(650,15638249672),(659,127008090284167),(673,9335137988668561154249),(682,9335151500565008490656),(683,1135037413930541228),(707,13825835086),(730,16913441010),(731,134706416509078),(736,1090003066655006832),(783,1819525176280154224),(784,14351864145614343323654),(787,1052281375515744511888757719051),(793,1026942225773822146),(795,3547451),(797,14315123789751604543522),(799,3481873),(802,2810137),(803,3449113),(807,3547421),(824,1409144),(835,3547439),(840,8892357585203753402528),(851,14942313105852063088706),(855,1080944184179867760),(858,11544002588),(865,1085496718383546573),(874,3449175),(875,708177872841365309530366246959),(878,2842911),(885,94905289007684416478355482),(891,3449191),(896,13577366650333239574576),(905,26296350451642499535708185),(909,3481969),(926,711647911263723535),(932,10551947470165694996494),(942,2842959),(951,927828394320977935),(973,102266259095598),(1012,13355924648408021327914),(1020,14362706006),(1021,927837191353647150),(1027,94904624852840169098043423),(1031,13355960682703672369226),(1035,16912842876),(1136,23878757080335574443966478),(1141,91276186993368266130579473),(1146,2941215),(1147,3449209),(1154,14056995511447355031640),(1162,708167594684214036332414230542),(1164,8929305122594753274063),(1165,1026940026280878283),(1168,7600896314770914394139),(1170,3547423),(1172,13613976375965979590694),(1179,11142315338119512449038),(1182,15637995687),(1192,1906700021816972425492386522808334),(1193,10671538318),(1194,127558852821167),(1195,132505648357536),(1196,963850593868234838),(1198,3481935),(1199,132505648308384),(1200,1906744597028558015456429025345550),(1202,119861130018911),(1204,3416379),(1205,2580767),(1206,16617195862012337906097615151594414103),(1207,1135026967227105375),(1211,8412710713539755106498),(1212,9335079440773222514848),(1213,1040449725382910154),(1214,1139536064882999490),(1216,127005405601962),(1217,8855274911783164182555),(1220,3481903),(1222,3121455),(1223,1135024764445753439),(1224,117661569892447),(1225,125908712865887),(1226,64080595611984007657504902),(1227,2810143),(1228,19608019702233996015977962838052519958),(1233,1085481873164337325),(1236,139099966382240),(1237,3416445),(1238,3514655),(1240,14315123807345938333762),(1244,968356393055764614),(1249,3383631),(1250,3416411),(1251,292181355580764792915323568154),(1252,34760011924706101771681818),(1253,1134993976173994014),(1256,1139543211708653646),(1257,97315437125678),(1258,1135004421198839854),(1259,2744607),(1261,8855148803289835233310),(1262,132502762291357),(1263,139104395567264),(1264,963865988372881454),(1265,62871780463815627174445190),(1267,125908443971679),(1269,2393542236974530736983432948293646),(1274,927837191353917486),(1276,117660831694943),(1277,127005338452110),(1278,15503745190),(1279,1085481321395232934),(1280,119857371611231),(1282,113260301844575),(1285,972895731307430035),(1286,132506990723248),(1290,132505715417264),(1293,279806791001833873330267201553),(1306,381132868086438622483239765877504878977034),(1310,3416435),(1313,91277847263391892178780174),(1314,132506722099376),(1315,284757342233196325944452268058),(1317,8633913992245169733770),(1320,837765196256469035),(1325,9298249001915302977622),(1330,103915594293390),(1331,109411771653779054783848495),(1333,3416427),(1334,132506722107553),(1337,14765654175),(1338,10671571094),(1341,132505916866767),(1347,8412683686994054316182),(1348,118211393167510),(1349,1040449725315760270),(1352,1026942225639629000),(1353,8412710711340798976150),(1354,11543904272),(1357,1026940026482163906),(1362,8412683683694915371158),(1364,711654509138894875),(1365,113812541005919),(1368,113812541137055),(1369,132505044336838),(1370,13087531094),(1371,981902378188660782),(1375,125908712800351),(1378,8043708237934213775455),(1382,963872585442344983),(1385,119861130412127),(1386,10671513742),(1387,125908444364895),(1388,87971601793171),(1389,120407261962387),(1390,7896134285344537362527),(1391,108203214796074095909085222),(1392,14765596832),(1395,2454456315757160167703254554320910),(1398,981902378993967162),(1400,264946673646399610962649014289),(1403,1080983771698561119),(1407,12685107320),(1408,133056142303399),(1414,84628054184646193696653329),(1415,8634058125577939419334),(1416,8966158070098450620623),(1418,76171219020335037466517712),(1419,32342381650910976496230442),(1422,86441664356061815668711446),(1425,73451099019200975894929615),(1428,2332702436106670082195404007612430),(1437,309517654766505787482681237533),(1443,10588994098295986184221),(1445,1085463729074946190),(1447,69521204589670402503540930),(1449,10603716655),(1455,139098959618097),(1456,932356186829086859),(1457,8855477612254001168582),(1459,132506721820832),(1463,14765719711),(1464,1085482419764977679),(1468,8929206035155875692742),(1469,103365838373009),(1470,132503768924305),(1476,14295892128),(1477,132506990485703),(1478,1040450275608510671),(1480,131956899332135),(1481,86441110967250403264249873),(1482,132506990485680),(1483,8117288055794293702795),(1484,87971601817747),(1488,86441553801714655652192281),(1489,14765645969),(1491,846851936530965895563809734663),(1495,132506990280785),(1498,86441553675605619815735313),(1503,2028466291749552967052931537059858),(1504,299607786669183913019509448718),(1515,12618090910408166268950),(1516,14765719709),(1522,73148055839996933675016393),(1529,13208765037980051890274),(1538,86441553689108172293513230),(1540,132505111208096),(1541,133606837706953),(1546,1040450275608486035),(1548,1139530566184034442),(1555,86441553765684210439553055),(1557,16617053857904990317674203731435069449),(1562,986403780873633931),(1566,133055739748507),(1577,2089335797133173826439968242941962),(1581,125908511481958),(1584,128107534688406),(1586,127008760782983),(1587,8634058129426230091926),(1588,87421308977238),(1589,1139543212312354989),(1593,117660429033558),(1594,125356138160300),(1597,1089992620489990290),(1599,11544018974),(1605,532377693099054028217438560394),(1610,6862977020473640075402),(1612,1085496718249033901),(1618,8744810635517526139046),(1619,136123913954124955811270482328714163101705),(1621,17780290650635751476184418908645834769),(1632,8892326058356624605360),(1633,1026937277300359313),(1635,1062978720112394410),(1638,7748560361343505580127),(1642,8892357585203820658882),(1646,16108036313),(1647,13355929156955920621615),(1649,132505916399761),(1654,16108036305),(1657,10671571086),(1659,8117553796213210562699),(1667,1085471425857708205),(1670,8855419025868774957083),(1676,7158129430351393734795),(1678,8080601732130087682126),(1679,1053944579064004651),(1681,61147023406922231373257586619848196130),(1683,931007077698989341285574049822),(1688,16980091000),(1691,777502515631768517173306130479),(1692,6125867118507732276264404146053134),(1693,8855491099955487432747),(1701,127006881423399),(1703,14631141466),(1710,132506990534832),(1721,940910601112712702931940065340),(1725,596757829619378413292138127536),(1734,990912328638873675),(1737,9298212957725321977899),(1751,708167594684214036332414230550),(1763,69823398966410836710654086),(1772,1139543210835968173)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1305694 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ec296821b0419 0x76c5808c8b03f6 0x113c4dc80650206 0x2a444be83870712) (w 0x117454d8c3d009a 0x26c25e8191032a 0x2ad40858abf0016 0x109c015804101ae)) (q (w 0x26e039801d003e 0xac02081ab01ad 0x26e4081805c8143 0x65422e804d12fa) (w 0x26c05084bd0322 0x2ad40858abf0016 0x109c015804101ae 0x106039801d003e))) (q (q (w 0x654073804d1589 0x13d4032405d8322 0x17b422789b90d86 0x2b454d8c3d009a) (w 0x12f45c48191032a 0x254061800b0356 0x10403a8a730216 0x7400f8427156a)) (q (w 0x165c27a829280e7 0x5f204dc44b089a 0x26c2588a9b093a 0x1cc2f085e5162a) (w 0x42c55a8a73012a 0x7403a801f084e 0xe2c02c40738082 0x8fc12881eb0af2)))) (q (q (q (w 0x173439f8687047a 0x30d421f84f90a06 0x281430886150c1a 0x12dc54d835f08a2) (w 0x1d400f800b002a 0x1cc06b8041003a 0x13d453640598056 0x1dbc02c847d199a)) (q (w 0x73c0ed89f50152 0x3fc2cf800d06a2 0x6cc2f384cd02f6 0x35c2f585dd140a) (w 0x1cc00a801f0d22 0x7403a800b0056 0x268c00940598082 0x1a4402c809d05ae))) (q (q (w 0x2c00a84b71536 0xac039801f00ea 0x1a1c11f40598082 0x27d439f876f03ea) (w 0x140c0e781db0b9a 0x16422184f90a02 0x60426680890366 0x185430685eb0bce)) (q (w 0x167c22886910c22 0x5425b85dd01fe 0x10400e80750016 0x5ec00f8a0501ae) (w 0x35c2f180730056 0x30a00fc02b00e6 0x35c00a801f0926 0xac020807500e6))))) (q (q (q (q (w 0x112a00fc01d0016 0xf5c17f83f5051e 0x541e88a9b01ae 0xf2c07989910016) (w 0x4746c6402b803e 0x18dc4e186eb073a 0x1ea4693873f0e66 0x27d45b8808b095a)) (q (w 0x13ec281857302ae 0x184430a860d0056 0x66400d809d076e 0x112c07a848f0972) (w 0xbfc1fa84470602 0x541e88a9b07ae 0x5ec07989910016 0x17ac04485dd01fe))) (q (q (w 0x742f384cd0302 0x6c400f83cb01ae 0x123c4c88a9b0972 0xf4407983d705fe) (w 0xf2c06b800b002a 0xf2c06b85e3003e 0x33b44aa401b803e 0x7430a803b0ff6)) (q (w 0x179c26685eb0036 0x6cc0d880d7003e 0xec2568d1c8057 0x255201dc0d700d2) (w 0x11fc01d87fb19ba 0x116c022891b1986 0x13340158ae10972 0x7430a85eb0bce)))) (q (q (q (w 0x3cc4c8801b003e 0x1774005801501ae 0xae06b85e301ae 0x12bc248848f011d) (w 0x3cc06b80150056 0x7c00e800b1322 0x179c2668918802b 0xae00a801d0036)) (q (w 0x1c6c11e8d4b0ad9 0x183439587270d0e 0x7c1db801d0c2a 0x162c2cf8a008077) (w 0x1bc09981450076 0x13342948a8b16c2 0x941f08919097e 0x6d406a8a9b171a))) (q (q (w 0xc74015812902aa 0x137c005861118b6 0xf0c1e6801d0036 0x1c02012c01f002a) (w 0x1dca015c6151252 0x4f412d89db0956 0x10625587cc8077 0x7400d8b910055)) (q (w 0x20ea022c01f076e 0x7d402240418082 0x7c00a83cd0076 0x116020801b027a) (w 0x27ec525805308fd 0x76c28083a9074a 0x5400f804513c2 0x13340668965003a)))))) (q (q (q (q (q (w 0x1660878022808b 0xec0fa802b039e 0x4f41e683b70016 0x5641fe80410036) (w 0x279c00a801f13f2 0x76c02c403b92ca 0x1141fe803b13c2 0x17ac2f38159019a)) (q (w 0x25944fc89e7131e 0x5400f800b004a 0x25dc63d4025803a 0x316c60a8b8d027e) (w 0x7c257801d09be 0x27e44f389768077 0x5400f803b12ca 0x24642ed84cc8077))) (q (q (w 0x9400a801b003a 0x17744b240418076 0x9601d80250082 0x316c012801b1645) (w 0x6e00a801d09be 0x5540ac8a9b1621 0x137c0058c5b0036 0x7c00a83c3003a)) (q (w 0x178c4b24015804a 0xc200ac025002a 0x6e00a810b0016 0x1340ed80651589) (w 0x330c0c881951b8e 0x7c005845b096a 0x542138ab50216 0x172012cabf003a)))) (q (q (q (w 0x6ac018c0150016 0x42c00d80250896 0xc74552401b802a 0x2ad400d83c318b6) (w 0x7426f84270216 0x11fa00dc015003e 0x246c2038add029a 0x2c25a805515b6)) (q (w 0x2b4c56b8015003e 0xe425c403b8036 0xa6201cc03b0036 0xbfc19f83350bce) (w 0x2b4c01c8491091e 0x740058ad7009e 0x33da01cc01b003e 0xee4ca8407029a))) (q (q (w 0xea400c8cdd09f5 0x2c01d82fd16c6 0xf1c00e83cb0036 0x179c26680390786) (w 0x5400f84b515b6 0x96c0fa802a8033 0x218c41b8017039e 0x2ac443981c5103a)) (q (w 0x2b6c00c801113fa 0xf2c1db800b096a 0x542ee801f079a 0x179c2f5801d0072) (w 0x265200bc01516de 0x11e40c98aab012e 0x5c259848f15b6 0xf0c1e380150016))))) (q (q (q (q (w 0x4b200bc01f0072 0x176c4b78a5b120a 0x33b414784fb099a 0x64c3da814b15da) (w 0x183404b8b97032a 0x114444a88890c22 0xf1c17f84b9083e 0x6ac42a88970786)) (q (w 0x5400f83cb003a 0x5c01789930072 0x26ac09640198036 0x8f42ed867f12de) (w 0x2adc27c825b099a 0x76c576806f0752 0x51c0ca87b5039e 0x337456c813500ca))) (q (q (w 0x225c00c895918d2 0x222400586150972 0x6ac44a83cd0ee6 0x5c57b801d005e) (w 0x7c01c83cb0036 0x3b46914019802a 0x1d34327871b02ca 0xae46b988970e9e)) (q (w 0xb40a98aed0342 0x64c08e80530296 0x1fdc1db860d012e 0x102c1e6877310a6) (w 0x541e58af70356 0x1ed44be896f0902 0x215417f80190932 0xe41e18993078e)))) (q (q (q (w 0x5c017801b003e 0x35cc4c682368057 0x2bb455b82b904b6 0x2b64032814703b6) (w 0x25bc3da802b12b2 0x64240897d0932 0x21543b982ff0356 0x5c017899315ee)) (q (w 0xf2c1e683c70786 0x1854306801b0072 0x5400f801d0016 0x2dba00cc5e3002f) (w 0x5400c8ad3004a 0x42c62d814e8037 0x4ec6398062804b 0x2adc59d87b51732))) (q (q (w 0x25bc0d5853102e6 0x2224449889115da 0x176400d83cb004a 0x137c00585e10bca) (w 0xbc55a8017003e 0x2e00e80150032 0x2b4c08580311525 0x12cc00c8015157e)) (q (w 0x2ada00dc01f0016 0x12643da8b3b02e6 0x2bb44b781590a62 0x264c44488931122) (w 0x12cc00d83cb004a 0x17842f285d90016 0x5c00c802f156a 0x7426f801f002a))))))) (q (q (q (q (q (q (w 0xb941ad8a9a8017 0x22f443782fe802b 0x3b408c401788ba 0x46c0768c2a8033) (w 0x186446c401b8232 0x8d4454401d8c3a 0x9630c8002803f 0xae30c861b11ad)) (q (w 0x11a2016c00b0006 0xcec36e800b025e 0xd3c554837a805f 0xae41bd40318016) (w 0xe61a7800b0256 0xc2001c00b0005 0x1b74252403183ea 0x7600e88de8077))) (q (q (w 0x9600580251109 0x2202020c3d90979 0x2332022c8850c3a 0x228a027c8d10c3a) (w 0x1f82029c8a70c3a 0x10202ac7e50c3a 0x187446240418366 0xef43c040599192)) (q (w 0x2aa4151405d8c3a 0x1a622e897c80c7 0x72039c1251955 0x2d1c010401d8056) (w 0x20f442687af0f9a 0x2c01d81848043 0x22600581868077 0x622045c00b0309)))) (q (q (q (w 0x2c235408f8016 0x25e0058468812b 0x10f204dc00b0875 0x2c21b409d8016) (w 0x2a6005846c8143 0xe82056c00b073d 0x2c58e40bd8016 0xfe005803e8187)) (q (w 0x2452064c00b12c1 0x2c3cd40cd8016 0x356005837a819f 0xc2206bc00b12a1) (w 0x2c6d740db8016 0x386005830281bf 0x1e2071c00b065d 0x2c4cc40798016))) (q (q (w 0x3964e280948017 0x183c30580fd0015 0x35609580d48017 0x13b204ec9970139) (w 0x1fc04440e791ea 0x1e013800681d3 0x3261a781f50191 0x2f2076c1051415)) (q (w 0x48c04540f393ae 0x3fe0068d1881f7 0x5e45a9825b11d5 0x40e3ae80ac8203) (w 0x2a2047c09d011d 0x2494045409d8dba 0x3cc07441078d8e 0x2322074c60f00fe))))) (q (q (q (q (w 0x3ce46888db101e 0x182c1f4812b138d 0x86410a82a48217 0x3a607e80e8821f) (w 0x44605689d71725 0x3a2083c1070159 0x2743a440e9860e 0xedc056409d825e)) (q (w 0x12044ae84b70227 0xd3c045803b0cae 0x45e4b582a4822b 0x28622a80fd0141) (w 0x25f424b851303bd 0x48630c8896823f 0x2a2094c9cb0fc9 0x1f7c3f183e9069e))) (q (q (w 0x442096c7d30fae 0xf5c319411180fe 0x4ce19b8a908263 0x7209ac3b10766) (w 0x22d4433813792fa 0x1b4c07280528273 0x224c00e809b0926 0xe4c1c8813908ba)) (q (w 0x120422881351102 0x12ec25e80f5023a 0x22d40d5895319e6 0x26e037860b076e) (w 0x2dec1258a6508ed 0x2143be882d04ca 0x39603788b500fe 0xecc25d81330979)))) (q (q (q (w 0x22d407288810762 0x343400540e580de 0x235c00e84550926 0x6c40cc83131126) (w 0x219c09b83010f42 0x260a099c7e1116a 0xdd209ac7e102c6 0x18dc535851d021e)) (q (w 0x1c2c27786fd0dea 0x292c31084c1039e 0x177c06588d5108e 0xd7446686af0bb2) (w 0xc7c462801d0056 0x224c18e8a9b002a 0x12dc22881350016 0xecc1a483010266))) (q (q (w 0x1dc41688810762 0x1e8403e807100fe 0x6640d981b10efa 0x219404d87e101ca) (w 0xedc45a88671012 0x72005c06f0c16 0x1a400e40158926 0x12ec25e88b510ce)) (q (w 0x13e426088c48137 0x34ec2668881162e 0x176c46680f90bbe 0xd0c19b8481105a) (w 0x22d443384bb12fa 0x176446a83e9097a 0x7402188a31126 0xedc04d84bb002a)))))) (q (q (q (q (q (w 0x28d40f88626802b 0x3bc19880b30856 0x2c3408c811b06da 0x202443284511536) (w 0x10e45a88671166 0x125c4be8be51101 0x22d443384b7022a 0x64021409b9146)) (q (w 0x1e4449809b08a2 0x211c4c188a3119a 0x191c2ef85dd0bb6 0xedc04486550cae) (w 0x1efc46b801d11aa 0x66307800b0fc2 0xb5426e80dd0119 0x26c021c4b11536))) (q (q (w 0x17742ed8983119a 0x6407e88930bbe 0x1e843f088b510ce 0x6cc3be801d0bb2) (w 0x2c0cc81ab0362 0x12da005c3b70c1e 0x2c00a40199536 0x5601688d88017)) (q (w 0xb600185df0039 0x26e082810d0d5d 0x182200ac5dd0029 0x92c4be80b38442) (w 0x3840378c670b6e 0x1bf44408925019a 0x22d443384ef07c6 0x235426085c10066)))) (q (q (q (w 0x17b40bc88cd118a 0x37642388a3025e 0x22d443380430899 0x195436a80a08087) (w 0x10c44980e107d2 0x6cc3be80dd0602 0x9844d481990362 0x2c04687a1058a)) (q (w 0xa3c0bc81cf11ae 0x54451802d0bda 0x5600188d50b82 0x10e46984890f79) (w 0x28611586070aad 0x306206ec54d1419 0x186446d40e18bba 0x257408984ba81cb))) (q (q (w 0x35e03e80d681df 0x2372082c3811981 0xda2086c5e30982 0x1022087c4930936) (w 0x3ec3f341138832 0x22208cc84d0f8a 0xd3c083411b81fa 0x4ce0e98850820f)) (q (w 0x609780010115 0xc940028c651929 0x183c001413583b6 0x1ed403e811a826f) (w 0x46e3d487630f0a 0x4e6046861d0ce1 0x18600e81b300c2 0x347c080413b8006))))) (q (q (q (q (w 0x314c02c4101807e 0x22cc04d8919007a 0xdcc28f413d90ca 0xf942c4801b0a46) (w 0x4f444984551782 0x176446a84cd04ea 0x9c40e7829301ea 0xa94153823f0506)) (q (w 0x25a453586471312 0x3ec32986550cae 0x13c0d887bf1306 0x22cc423880902f2) (w 0x176c69d88d710ca 0x743d0819f00fa 0x5062ee8052827b 0x4f416c825115e2))) (q (q (w 0x84c16287a1033e 0x13c423808d0efa 0x4f600e803f0bb6 0x26b40cf8bb50281) (w 0x1e0408086850f4a 0xfc09e861d1096 0x15a080c01d0bb6 0x26a433840578362)) (q (w 0x13ac0f18ca6827b 0x157c2ae80bb0172 0x147c14182750ac2 0x130430582a5054e) (w 0x26c42d480d28283 0xd3401a8621018a 0x158c07980bb0172 0x15942ae85090a0e)))) (q (q (q (w 0x73c0de84eb0196 0x92c1248099013e 0x204445d860b04c2 0x236c260886f10da) (w 0x7ac0fc86710c3a 0x29ac37b863f0282 0x195432b89ad12d2 0x204445d87490ca6)) (q (w 0x187446d812f10da 0x1ca204cc19f0bb2 0x3dc075859101b2 0x4bc305827507da) (w 0x10341588062813f 0x18e51e89690c16 0xd242ae8bf30769 0x29ac30585230a3e))) (q (q (w 0x2e632a86f70ca6 0x93c31d81cf15bd 0x9cc05c81eb03e2 0x194c32a86f700c6) (w 0x1cb4260861d0c16 0x16dc059824a80c7 0x34c42ec82d70ce2 0x225c544897d027a)) (q (w 0x18c06f8ba101ea 0x1c403b809f0c42 0x67c3e1809900de 0x21bc46d84c10f4a) (w 0x22ec408886d0f02 0xac30e884b117a 0xca402c8053009e 0x176402b85db099a)))))))) (q (q (q (q (q (q (q (w 0x5e400e81010bba 0x16dc03481088057 0x224c2258a870026 0x3d407e802306a2) (w 0x4e45a88670f42 0x55c304809b0b6d 0x17641628261194a 0x224c0d6897d011a)) (q (w 0x30c32a86d50872 0x23540ce87a10026 0x235c433877d002a 0xac3df88b5108e) (w 0x14c266832900ae 0x176c08085dd0bb2 0x1a407c4013803a 0x176426e8555095e))) (q (q (w 0xb644bc85db0bba 0x219c04682c5002b 0x8e00e81ab116a 0x22f4698886f0029) (w 0x1540d580230c3a 0x4dc022801d0026 0x2912009c13b0006 0x412884df0a2a)) (q (w 0x234c454807d15e2 0x229a000c84d0f06 0x212c3c08d37016a 0x17842f180010c32) (w 0x6094857f1816 0x34dc16b830b0ce1 0x1f407d865312d2 0x186442587810f86)))) (q (q (q (w 0x4a40d881b30332 0x151c40b40238356 0xae1e582d70af2 0x232c5e0897b1131) (w 0x148426085890692 0x9442bc852f19be 0x234c6c98937054e 0x25a453589890056)) (q (w 0x48c08c86530cae 0x23743d387c500fa 0x8c46f884d0f06 0x6c40d581290002) (w 0x61e581990366 0x19c4011c619102d 0x3304022c26b0057 0x4cc00089570976))) (q (q (w 0xc00981370796 0x15e07d811a8003 0x609b8001007d 0x2b3202cc0e511b9) (w 0x28a02bc08900ae 0x48c06b406398ca 0x1c607083b080d3 0x12ec5d181ab13c5)) (q (w 0x18a03bc10f0756 0xa4c25d8ba3031a 0x2acc19c897d0a2a 0x3c049807100ee) (w 0x15342a580ab0012 0x17642668a450af2 0x52004c3cb00ea 0x1d400482d705a6))))) (q (q (q (q (w 0x150c4be40098796 0x1d44bc80910976 0x2bc444840158796 0x342031c7d50ee6) (w 0x1c63438925019a 0x1c455486e5012d 0x2ca2031c06307d2 0x1e3c3e6883b074e)) (q (w 0x22031c03f00c6 0x42ed83cb0266 0x17c35340018026 0x174c01a8459016e) (w 0x140c01e859d0c42 0x5c420582110c12 0xedc1f583d113a2 0x21e44418dd904ea))) (q (q (w 0x1fcc427887b10a2 0x23dc3ca8771110a 0x34e4128863f0caa 0x1f4c07d86571312) (w 0x20e40d887b30332 0xfc0d981ab0ede 0x161c2ec854d026e 0xabc141863b038e)) (q (w 0x201c1298257054a 0x21e443f8d3903ea 0x4c001860b0fe6 0x194c4b489210ee2) (w 0x1f4c07d86571312 0x20e40d887b30332 0xfc0d981ab0ede 0x17740008877026e)))) (q (q (q (w 0x277c2c340098bb6 0x2600080130012 0x2401ac025110d 0x319405240018002) (w 0x9340ab84cd0013 0xa240d981ab0bb6 0x15344ef85d901ba 0x6bc0128c75110e)) (q (w 0x17e009800104ce 0x20c23a8a1514f5 0x76c2a38ab30a2a 0x29144ff8579127a) (w 0x99c0d78c750796 0x4c000805f00e3 0x2009c5df0003 0x8c57f405f805a))) (q (q (w 0x942ef88868047 0x9602f800100e2 0x22a444c807d15cd 0x1c646f87830f4e) (w 0x1f41f48125011d 0x1e943e188a701fa 0x1c430c81210f02 0xc0419c85151af6)) (q (w 0x153c2a385eb161e 0x182c1e58a451aba 0xb5c0d881b30332 0xc01581ab0252) (w 0xfc0098059006a 0x17c0008137004a 0x73400a40138006 0x4c057802b0b0e)))))) (q (q (q (q (q (w 0x179402f80010006 0x285466a40018002 0xbe4361401385fe 0x5e22d8016802b) (w 0x3fa012c19b01c5 0xcc07d40118022 0xe62448038806b 0x8a02fc1af0209)) (q (w 0x4fc5a740238582 0xce01980c880eb 0x1e203bc19f01d1 0xdc08d407981fa) (w 0x865a9802080fb 0x6a038c2cf00e1 0x13cc296401b8342 0x2d2c0288cc70aee))) (q (q (w 0x98c10182490a8e 0x1e60cd80788107 0x1cf203ecb5300f9 0x48c08b408d8082) (w 0x12c4094808d006a 0x15f2047c1990356 0x23c25e834305a6 0xfc00082af0142)) (q (w 0x246001801d0c1e 0x11600e804505b1 0x314c2f1827500b1 0x43466f403d807a) (w 0x125401e82110a5e 0x234c307803f0922 0x124c42688bf10e2 0x1ae0358898807b)))) (q (q (q (w 0xa9c11f803d0055 0x9444b48a6b1312 0x1a409186530cae 0x1e0c15a82b1006a) (w 0x12c40478129011a 0x1140cc81ab0366 0x44268d930122 0x12543e2860f007e)) (q (w 0xbfc17b88cb0262 0x21cc248848f1182 0xc249801d0c32 0x183c305806a807b) (w 0xf2034c6190f4e 0x23c022403d8bd6 0x212c68f82b90122 0x1f0c17f81310bd6))) (q (q (w 0xf445e886f11be 0x123c3078001007e 0x124c00e8491092a 0x39c012403d8006) (w 0x17ac44b884b060e 0x4a40e7828f18c2 0x8840d582490f4a 0x257c28188c90706)) (q (w 0x17c0ef82f7172a 0x443787c30c66 0x6bc24a848f0c16 0x124c00e803d04ce) (w 0xa3c0c540258006 0x6640d580690492 0x257c02083830442 0x17c0ef82f7172a))))) (q (q (q (q (w 0x9430c88730c66 0xe3c01e8267035e 0x124c00e848f0002 0x6cc03440258006) (w 0x9201ec1990356 0x57c4f540258bce 0x183c305830700ee 0xfd403a404180fe)) (q (w 0x225c1fa801280bf 0x144020854f08fe 0x29446483830022 0x92412581db0512) (w 0x20c44e981eb017e 0x194c4b48d37054a 0x212c15c80350246 0x1e0403f85e70bd6))) (q (q (w 0x6cc3d281290f86 0xe3c0cc81ab0362 0xc00e80250002 0x4646f886f117a) (w 0x2b8428a8b670ce1 0xc00e8011004a 0xc94147815c8027 0x1c4c3f280418736)) (q (w 0x277409a87c31a3e 0x179c2f184cd0056 0x2bfc3d2884b0026 0x11444b83dd055e) (w 0x21bc00886910976 0x94000838f117a 0x1f9a008c003003a 0xfc6c987130082)))) (q (q (q (w 0xac4ee81350f8a 0x22641ee82af0f4e 0xe3c34884bb008a 0x2304012860f0002) (w 0x18642f5884d10e6 0x179c2f184cd0022 0x337a009c003003a 0x174c5e0803f0b06)) (q (w 0x140c54d8899026a 0x15e42bd852f0a9e 0x183c305838f04d6 0x186442688731182) (w 0x106000807f08a2 0x146128893713a9 0x29ac47b8041102d 0x1fc01a86530caa))) (q (q (w 0x1e9c09487c50f06 0x6ac0d881b3096a 0x213400080130332 0x4430c88d30bd6) (w 0x178c02c85e7099a 0x8fa009c003003a 0x73c0ed803f1b26 0xf8c4c483010a02)) (q (w 0x1fc01a81230cae 0x6ac3e287830252 0x2f641db83dd0332 0x133400984b70972) (w 0x17ac2f385e3109a 0x74012860f0002 0x4e00180110c32 0x12e417a805f0079))))))) (q (q (q (q (q (q (w 0x2304000838f19aa 0x1e9a01ac61910e6 0x12ec44c83b700ee 0x10643988c10d22) (w 0x12ec02083dd0f05 0x156c02881de8083 0x145422d88731182 0x26241c7803d08ba)) (q (w 0x1f14091808b0cae 0x1fc0cc884d0362 0xd402081b30f06 0x9400e80131196) (w 0x183c00080110c32 0x5446940518006 0x2a6c22e851500a2 0x41c78041007a))) (q (q (w 0x186446588731182 0x740088013006a 0x205a00ac003004a 0x1454008861916ce) (w 0x6ac009802515c2 0x543f38003003a 0x17ac00180110c32 0x4e02e800a8023)) (q (w 0x563c0861d0ef9 0x15e2008c5dd0021 0x1f6c17f854b0402 0x5c41a184b50fa2) (w 0x290a012c1ab0252 0x73c0ed803f0102 0x1f7418086870a02 0x4b4523810b0dca)))) (q (q (q (w 0x1144012845b0faa 0x13341038175071e 0x1f7c1a785d90fc6 0x1f3409580010bb6) (w 0x443eb81290bbe 0x960d581b10f52 0xa9c05485890fd1 0x1afc31b89c514d6)) (q (w 0x2040fa80ad0d8e 0x241264035869e 0x33c1448a0d02ae 0xedc2b78573006a) (w 0x1f340958025096e 0x5c426687e30fbe 0xe3c2ec85db0bbe 0x1f5c3ed81b30002))) (q (q (w 0x6c43d481750022 0x260d580030252 0x961338c6b18e9 0x2e2c3f18b7900c5) (w 0x18042ec85db0bbe 0x944133803f0102 0x6cc0d881990002 0x81c0ba80110fae)) (q (w 0x1f444be84b10902 0xc09484970fb6 0x283201ac0090356 0xd4020c11f0c02) (w 0x1f4400480030252 0xa004c1ab0fb6 0x260d5800900aa 0x1f0c45383fb11a1))))) (q (q (q (q (w 0x1794426403591be 0x1c4469805914ce 0x29ac01a86191152 0x18644534051938a) (w 0x21403e86d7180a 0xab442540558c1e 0xa2c066804d007a 0x1bc01480a503b6)) (q (w 0x15401f824b0492 0x6640088001071e 0x240d981b10356 0xf2014c0030c1e) (w 0x14401a803f1302 0x8ac0148653138a 0x44000838f0442 0x240d981b10332))) (q (q (w 0xc00e826b0c1e 0x3f45d780da8053 0x1e0c44c88d300fe 0x186445487a70f8a) (w 0xd60d981b10332 0x229c231807311a1 0xf646f87c30f02 0x7413580290069)) (q (w 0x24001860f007a 0x440cc81b10366 0x268c54d40298002 0xdd401440358396) (w 0xeec353870f006a 0x4442438483096a 0x1fc1a7803b022a 0x1f143c188d3024a)))) (q (q (q (w 0x21c445f88731152 0x44000803d0c32 0x240d981b10332 0x9ac109855b0c1e) (w 0x2262014c003003a 0x237c3d387c500f2 0x3f41f4802e806b 0x1e9444b84631096)) (q (w 0x22a2017c0350c32 0xfa01ac8a70c32 0xf603780850162 0x1f143c185c90035) (w 0x6e407a88df0f4e 0x16441a884d50be2 0x25c25f84f30b16 0x271451e86470a5a))) (q (q (w 0x194c32a83490696 0x2aa4613809d11c2 0x8241f0803f0042 0x3c40e484250106) (w 0x4fc1f5840b01da 0x12cc01e802f0a4e 0x16d42bc85e9096a 0x151c64c857700b2)) (q (w 0x84c13580290bc2 0x6ac0cc80010396 0x182c00481b30362 0xc01a801d0c1e) (w 0x120c35340218022 0x840154029890e 0xac00140218006 0x1e0c30c8780807b)))))) (q (q (q (q (q (w 0x16c0fc8046809b 0xeec2ef82df1092 0x11540888ba7090e 0x203445b834f0076) (w 0x1dfc46788950f46 0x49430580010bb2 0x257432a86d50ca6 0x11e3078c050cae)) (q (w 0x22443cf8bc10ef5 0x271402380a9069e 0x40928c050ca6 0x17643e040478c1e) (w 0x1562ec88a480a3 0x6640088051008e 0x8400481b30362 0x1462ed8020808f))) (q (q (w 0x11e01085db008d 0x156010801100a9 0x9441338af1007d 0x15e43bf88cf1092) (w 0x6cc0cc85d90bbe 0x15430780210012 0x21ac300801880b7 0x2a6c08a40198bb2)) (q (w 0x233c3e0886b024a 0x16c2a5801880bb 0x22e200cc0470042 0x176402e405b8bb2) (w 0x6c40cc801907a2 0x16c02a860f0012 0x660008021008e 0x343400581071199)))) (q (q (q (w 0x4400080190017 0x183c00481b10332 0x842ed861d00aa 0x1ad403c837c8033) (w 0xe32023c7f91a9e 0xdac03384b50a96 0x2aa408a8a9b0082 0x11cc0e6800f08ce)) (q (w 0x41c78d4f008e 0x6c40d581990022 0x13642ef80090366 0x3e16b802102e2) (w 0x112c49280f50111 0x106405e86c7064a 0x27f428083eb0602 0x1061db860f071e))) (q (q (w 0x8fc12a81f5074d 0x195c47b89890ba6 0x24f422380570caa 0x340208113039e) (w 0x1824108859d000a 0x376425a84b307a2 0xb5c007854d01ba 0x6640088001007e)) (q (w 0x240d981b10356 0x144266860f0c16 0x140c2ef80190afe 0x16010817109b2) (w 0x93409a80070149 0x940ed800f02ae 0x41c7800504ce 0x183c0d981ab0022))))) (q (q (q (q (w 0x642bf8051099a 0x840b884d90bbe 0x2c029400585aa 0x430e8051000a) (w 0x240d881990022 0x176c02740058c1e 0x183c46b8a1b000f 0x1e0400888a70002)) (q (w 0x143e180090366 0xa2005c0210362 0xd3c01d81110776 0x176c468400d824a) (w 0x2c2ad861f001a 0x22ec3e18781114e 0x4307800510da 0x6cc0d881990022))) (q (q (w 0xc01085ef0012 0x9340ed80dc800b 0xc00a826718ea 0x21403f876b0eee) (w 0x24010800500de 0x302002c0010366 0x14026801513be 0x18453280c08013)) (q (w 0x1fc01f800916f6 0x1bc0028001010a 0x12c0ad40098c1e 0x31fc1638cf315aa) (w 0x31c114802b0046 0x1841ee826d16fa 0x2a52005c0050022 0x2c00080c10102)))) (q (q (q (w 0xfa006c06f0012 0x114040821d1696 0x400689df009a 0x24005860f000a) (w 0x26a409c400d80de 0x5400e8081007e 0x183c004800b001a 0xc03780050002)) (q (w 0x176c01884728013 0xac240849f08ce 0x400184bb0046 0x353c5be82af07ba) (w 0x3600280c10022 0x5ac1c4808700d9 0x338c001807b0016 0x2df41ee800d02f2))) (q (q (w 0xd1a005c00504da 0x2df400582290456 0x2e00283dd04da 0x234c6c9834f01a9) (w 0x294401c400d8f8a 0x3430c87c311a2 0x1864426400d8462 0x2efc05e400f9096)) (q (w 0x1b84327895d024e 0x225c1f480970dca 0xd2429684f1088e 0x25200ac8bb1022) (w 0x4ac00a80198206 0x563d287c30342 0x1b7c07a86d50871 0xfa4032809706a2))))))))) (q (q (q (q (q (w 0x111c01788990252 0xd2429684f309e2 0x1f1400f81a10032 0x16400a86190f4e) (w 0x2c026821d0bc2 0x102c240800f006a 0x12bc5068b67082e 0xedc00183d10942)) (q (w 0x277c05782af1812 0x4008800913ba 0x1413582d90456 0x34175803e802b) (w 0x72c0008481002a 0x8ac10e82af13ba 0xd4307826b05b2 0x2bc001800f0022))) (q (q (w 0xb62006c00513be 0x56002826b1a0e 0x226400d86450871 0x22fc46f87a70f8a) (w 0x19145eb4021902a 0x1e943e188970036 0x8430c88111176 0xdc01781288037)) (q (w 0xd2c00d4021806a 0x18643e1401b85ba 0x7e01a812b003e 0x16142e9846311bd) (w 0x17845b380590a06 0xa8c05481f50086 0x18dc4e288f7054a 0x6436386bf0d82)))) (q (q (q (w 0xabc0048001015a 0x30241db826b05b2 0x12e422880350c16 0x183c00a803f001a) (w 0xc057800f003e 0x4400289dd13be 0x27244b6801a802b 0x178444b840b00b2)) (q (w 0x118c468801707d6 0x21bc40888bb0f4a 0xf4410981cb0c32 0x1144005804d1812) (w 0x3c00f800d0972 0x541a789dd015e 0x144ef8003006a 0xd42007c0010022))) (q (q (w 0x6c01080f500ca 0x102c5b3805909e6 0x1a4464c85e10a5a 0x3c43988d307d6) (w 0x114400a8349069e 0x13401a800d0972 0x2c00480010006 0x2bc4ef82130396)) (q (w 0xb64115821d13ba 0x440028c0904d6 0x3ba007c03d001b 0xa9406a869d0902) (w 0x132425240158256 0x24dc1db867f138a 0xb6412880178066 0xd3c0fa8015055e))))) (q (q (q (w 0x119c2ed812b08e6 0x3c6a786b50bbe 0x3406080090022 0xaa007c001000a) (w 0x4001801716be 0x3c6a780c10012 0x5600680050022 0x5e00685db0079)) (q (w 0x29c163804902d9 0x29d400180270056 0x4bc63f8b9919e6 0x5c2398015023a) (w 0x2c000838f08ce 0x3c6a780c10462 0x2e00680050022 0x3400585df0079))) (q (q (w 0x212a006c02d0017 0x1a007c8470c3a 0xb6406782510066 0x3c09c82c51352) (w 0x184029801d0026 0x24005800d0006 0x8011000a 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1980 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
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
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2308 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2319 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2975 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h55 h91 h92 h96 h112 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u28 := (R u92 Z1394 92)
  have u90 := (R u96 (R u92 (R u91 Z1421 91) 92) 96)
  have u84 := (R u96 (R u92 (R u91 Z1425 91) 92) 96)
  have u76 := (R u96 (R u92 (R u91 Z1426 91) 92) 96)
  have u124 := (R u96 (R u92 (R u91 Z1427 91) 92) 96)
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u95 := (R u127 (R u125 Z3256 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s1305694 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z4005,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1052,Z2103,(R u125 Z3211 125)⟩,⟨⟨Z310,Z4110,Z310,Z310⟩,(R Z1286 u90 90),Z2329,Z3539⟩,⟨(R u91 Z550 91),Z1746,(R (R Z2646 u119 119) u123 123),Z3803⟩,⟨Z746,(R u98 Z1942 98),Z2915,(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4023,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1109 82),(R u98 Z2160 98),Z3317⟩,⟨⟨Z346,Z4128,Z346,Z346⟩,(R Z1469 u61 61),Z2380,Z3596⟩,⟨Z620,Z1791,(R (R Z2724 u55 55) u61 61),Z3833⟩,⟨Z788,(R Z1983 u55 55),Z2968,(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4058,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1156,Z2200,Z3399⟩,⟨⟨Z389,Z4152,Z389,Z389⟩,(R u96 Z1530 96),Z2499,Z3683⟩,⟨Z652,(R u98 Z1838 98),Z2779,Z3866⟩,⟨(R u82 (R u65 Z864 65) 82),Z2030,(R u63 Z3029 63),Z3958⟩⟩,⟨⟨⟨Z276,Z4093,Z276,Z276⟩,(R u96 Z1210 96),Z2276,Z3493⟩,⟨(R u65 Z446 65),(R u34 (R u1 Z1669 1) 34),Z2596,Z3738⟩,⟨Z680,Z1892,Z2874,(R Z3895 u76 76)⟩,⟨(R u18 Z971 18),Z2064,(R u127 (R u125 Z3161 125) 127),Z3977⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4009,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1059,Z2115,(R Z3229 u128 128)⟩,⟨⟨Z330,Z4114,Z330,Z330⟩,(R Z1311 u28 28),Z2339,Z3553⟩,⟨Z556,Z1764,Z2654,Z3809⟩,⟨Z750,(R u98 Z1949 98),Z2932,(R Z3920 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4028,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1119 82),Z2171,Z3325⟩,⟨⟨Z350,Z4132,Z350,Z350⟩,(R u125 Z1482 125),(R u63 Z2399 63),Z3632⟩,⟨Z626,Z1796,(R u125 Z2743 125),Z3840⟩,⟨(R u112 Z812 112),Z1991,Z2975,Z3940⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4062,(R u65 Z221 65),(R u65 Z221 65)⟩,(R (R Z1177 u95 95) u119 119),(R Z2218 u111 111),Z3437⟩,⟨⟨Z405,(R Z4156 u124 124),Z405,Z405⟩,(R Z1551 u90 90),Z2537,Z3697⟩,⟨Z657,Z1852,Z2789,Z3875⟩,⟨(R u82 Z902 82),Z2043,Z3083,Z3962⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4097,(R Z295 u66 66),(R Z295 u66 66)⟩,(R u96 Z1222 96),(R Z2299 u61 61),Z3500⟩,⟨(R u65 Z452 65),(R u98 (R u65 Z1695 65) 98),(R Z2615 u55 55),Z3763⟩,⟨Z707,Z1903,(R Z2881 u55 55),Z3899⟩,⟨(R Z995 u28 28),Z2076,(R u127 (R u125 Z3165 125) 127),Z3981⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4013 u124 124),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1075,(R u34 Z2131 34),(R u63 Z3242 63)⟩,⟨⟨Z335,Z4119,Z335,Z335⟩,(R u91 Z1381 91),(R u112 Z2357 112),Z3563⟩,⟨Z567,Z1772,Z2665,Z3817⟩,⟨(R (R Z773 u95 95) u111 111),Z1962,(R Z2938 u61 61),(R Z3926 u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4032 u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1129,Z2179,Z3333⟩,⟨⟨Z363,Z4144,Z363,Z363⟩,Z1506,(R u112 Z2474 112),Z3641⟩,⟨Z637,(R u34 Z1812 34),Z2755,Z3854⟩,⟨(R u112 (R u96 Z819 96) 112),(R (R Z2008 u111 111) u119 119),Z2991,Z3948⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4080,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1182,Z2223,Z3460⟩,⟨⟨(R u1 Z420 1),(R Z4160 u124 124),(R u1 Z420 1),(R u1 Z420 1)⟩,(R (R Z1574 u27 27) u32 32),(R u34 (R u18 Z2557 18) 34),Z3716⟩,⟨Z664,Z1867,Z2799,Z3880⟩,⟨Z924,(R u112 Z2051 112),(R Z3094 u28 28),Z3968⟩⟩,⟨⟨⟨Z302,Z4101,Z302,Z302⟩,Z1235,(R u125 Z2308 125),Z3510⟩,⟨(R (R (R Z506 u66 66) u76 76) u90 90),(R u98 Z1732 98),Z2623,Z3774⟩,⟨Z720,(R u34 Z1910 34),Z2901,Z3906⟩,⟨Z1032,Z2088,Z3189,Z3992⟩⟩⟩,⟨⟨⟨⟨Z88,Z4018,Z88,Z88⟩,(R u18 Z1094 18),(R u98 Z2151 98),(R u63 Z3265 63)⟩,⟨⟨Z342,Z4123,Z342,Z342⟩,Z1449,(R u112 Z2368 112),Z3589⟩,⟨(R Z588 u28 28),Z1780,Z2706,Z3828⟩,⟨Z777,(R Z1979 u55 55),Z2958,(R Z3930 u76 76)⟩⟩,⟨⟨⟨Z159,Z4053,Z159,Z159⟩,(R Z1151 u55 55),Z2194,Z3341⟩,⟨⟨Z377,Z4148,Z377,Z377⟩,Z1510,(R (R u112 (R Z2484 u111 111) 112) u128 128),Z3654⟩,⟨Z647,(R u98 Z1828 98),Z2767,Z3861⟩,⟨(R u18 (R u1 Z838 1) 18),Z2015,(R (R Z3017 u90 90) u124 124),Z3954⟩⟩,⟨⟨⟨Z244,Z4084,Z244,Z244⟩,Z1189,Z2243,Z3465⟩,⟨⟨Z429,Z4164,Z429,Z429⟩,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R u98 (R u82 Z2583 82) 98),Z3722⟩,⟨Z668,Z1880,Z2805,Z3884⟩,⟨(R u91 Z960 91),(R u112 Z2055 112),(R u127 (R u125 Z3151 125) 127),Z3973⟩⟩,⟨⟨⟨Z306,Z4106,Z306,Z306⟩,(R Z1259 u27 27),(R u125 Z2312 125),Z3521⟩,⟨Z516,(R u98 Z1739 98),(R (R Z2641 u119 119) u123 123),Z3789⟩,⟨Z724,(R u34 Z1924 34),(R (R Z2909 u119 119) u128 128),Z3912⟩,⟨Z1043,Z2094,(R Z3199 u61 61),Z3996⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4006,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1053,Z2106,(R u125 Z3212 125)⟩,⟨⟨Z315,Z4111,Z315,Z315⟩,(R u18 Z1293 18),Z2336,Z3540⟩,⟨Z551,Z1751,Z2647,Z3805⟩,⟨Z747,(R u98 Z1943 98),Z2920,Z3917⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4024,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1113 82),(R u98 Z2161 98),Z3318⟩,⟨⟨Z347,Z4129,Z347,Z347⟩,(R Z1470 u61 61),(R u63 Z2394 63),Z3611⟩,⟨Z621,Z1792,(R (R Z2726 u55 55) u61 61),Z3835⟩,⟨(R u96 Z806 96),(R Z1984 u55 55),Z2969,(R Z3937 u76 76)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4059,(R u1 Z212 1),(R u1 Z212 1)⟩,Z1161,Z2205,Z3408⟩,⟨⟨Z400,Z4153,Z400,Z400⟩,(R u96 Z1540 96),Z2511,Z3684⟩,⟨Z653,(R u98 Z1839 98),Z2781,Z3868⟩,⟨(R u82 (R u65 Z866 65) 82),(R u112 Z2039 112),(R u63 Z3030 63),(R Z3959 u124 124)⟩⟩,⟨⟨⟨Z281,Z4094,Z281,Z281⟩,Z1212,Z2281,Z3495⟩,⟨(R u65 Z447 65),(R u98 (R u65 Z1689 65) 98),Z2597,Z3739⟩,⟨Z681,Z1893,Z2876,Z3896⟩,⟨(R u18 Z973 18),Z2065,(R u127 (R u125 Z3162 125) 127),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4010,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1065,Z2117,(R u63 Z3233 63)⟩,⟨⟨Z331,Z4116,Z331,Z331⟩,(R u92 (R u91 Z1369 91) 92),Z2348,Z3559⟩,⟨(R u91 Z557 91),Z1765,Z2655,Z3810⟩,⟨Z752,(R u98 Z1950 98),(R Z2933 u61 61),(R Z3921 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4029,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1120 82),Z2172,Z3327⟩,⟨⟨Z351,Z4141,Z351,Z351⟩,(R u125 Z1492 125),(R u63 Z2401 63),Z3633⟩,⟨Z628,Z1799,(R u125 Z2744 125),Z3841⟩,⟨(R u112 (R u96 Z813 96) 112),Z1997,Z2977,Z3942⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4063 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R Z1179 u95 95) u119 119),(R (R Z2219 u111 111) u123 123),Z3439⟩,⟨⟨Z406,Z4157,Z406,Z406⟩,(R u63 Z1568 63),Z2538,Z3703⟩,⟨Z658,Z1854,Z2793,Z3876⟩,⟨(R u82 Z912 82),(R u112 Z2045 112),Z3085,Z3963⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4098,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u96 Z1223 96),(R Z2300 u61 61),Z3505⟩,⟨Z460,(R u34 (R Z1729 u2 2) 34),(R Z2616 u55 55),Z3765⟩,⟨Z717,Z1904,(R Z2883 u55 55),Z3900⟩,⟨Z1023,Z2077,(R u127 (R u125 Z3166 125) 127),Z3982⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4014 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1076,(R u34 Z2134 34),(R u63 Z3243 63)⟩,⟨⟨Z336,Z4120,Z336,Z336⟩,(R (R (R u91 Z1393 91) u95 95) u123 123),(R u112 Z2358 112),Z3564⟩,⟨Z569,Z1777,Z2679,Z3823⟩,⟨(R (R Z774 u95 95) u111 111),Z1965,(R u125 Z2955 125),(R Z3927 u76 76)⟩⟩,⟨⟨⟨Z139,Z4033,Z139,Z139⟩,Z1130,Z2181,Z3335⟩,⟨⟨Z366,Z4145,Z366,Z366⟩,Z1507,(R u112 Z2476 112),Z3644⟩,⟨Z638,Z1824,Z2756,Z3858⟩,⟨(R u112 (R u96 Z823 96) 112),(R (R Z2009 u111 111) u119 119),Z2997,Z3949⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4081,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1185,Z2226,Z3462⟩,⟨⟨(R u1 Z421 1),Z4161,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 (R u92 Z1643 92) 96),(R u34 (R u18 Z2560 18) 34),Z3718⟩,⟨Z665,Z1868,Z2800,Z3881⟩,⟨Z936,(R u112 Z2052 112),(R Z3095 u28 28),Z3969⟩⟩,⟨⟨⟨Z303,Z4102,Z303,Z303⟩,Z1242,Z2309,Z3515⟩,⟨(R (R (R Z509 u66 66) u76 76) u90 90),(R u98 Z1735 98),Z2624,Z3784⟩,⟨Z721,(R u34 Z1911 34),Z2904,Z3907⟩,⟨Z1037,Z2089,Z3196,Z3993⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4020,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1103 82),(R u98 Z2154 98),(R u63 Z3266 63)⟩,⟨⟨Z343,Z4125,Z343,Z343⟩,Z1453,(R u112 Z2369 112),Z3591⟩,⟨(R Z590 u28 28),Z1781,Z2710,Z3829⟩,⟨Z778,Z1980,(R Z2962 u123 123),(R Z3933 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u76 76) u84 84),Z4054,(R (R (R Z191 u66 66) u76 76) u84 84),(R (R (R Z191 u66 66) u76 76) u84 84)⟩,(R Z1153 u55 55),Z2195,Z3363⟩,⟨⟨Z378,(R Z4149 u124 124),Z378,Z378⟩,Z1519,(R (R u112 (R Z2485 u111 111) 112) u128 128),Z3670⟩,⟨Z648,(R u98 Z1829 98),Z2768,Z3862⟩,⟨(R u18 (R u1 Z840 1) 18),Z2018,(R u63 Z3019 63),Z3955⟩⟩,⟨⟨⟨Z249,Z4090,Z249,Z249⟩,Z1192,(R u112 Z2250 112),Z3467⟩,⟨⟨(R u65 Z434 65),(R Z4165 u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2586 82) 98),Z3733⟩,⟨Z669,Z1881,Z2859,Z3885⟩,⟨(R u91 Z961 91),Z2056,(R u127 (R u125 Z3152 125) 127),Z3974⟩⟩,⟨⟨⟨Z307,Z4107,Z307,Z307⟩,(R u91 Z1273 91),(R u125 Z2319 125),Z3524⟩,⟨Z517,(R u98 Z1740 98),(R (R Z2642 u119 119) u123 123),Z3791⟩,⟨Z735,(R u98 Z1932 98),(R (R Z2910 u119 119) u128 128),Z3913⟩,⟨Z1044,Z2096,(R Z3200 u61 61),Z3997⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4007,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1057,Z2112,(R u125 Z3213 125)⟩,⟨⟨Z320,(R Z4112 u124 124),Z320,Z320⟩,(R u18 Z1297 18),Z2337,Z3542⟩,⟨(R u91 Z554 91),Z1754,Z2652,Z3806⟩,⟨Z748,(R u98 Z1944 98),Z2922,(R Z3918 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4026,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1114 82),Z2166,Z3319⟩,⟨⟨Z348,Z4130,Z348,Z348⟩,(R Z1471 u61 61),(R u63 Z2396 63),Z3613⟩,⟨Z622,Z1794,(R u125 Z2731 125),Z3837⟩,⟨(R u112 Z807 112),Z1985,Z2971,(R (R Z3938 u76 76) u124 124)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4060,(R u1 Z213 1),(R u1 Z213 1)⟩,Z1167,Z2211,Z3432⟩,⟨⟨Z401,Z4154,Z401,Z401⟩,(R u96 Z1541 96),Z2512,Z3686⟩,⟨Z654,(R u98 Z1840 98),Z2782,Z3873⟩,⟨(R u18 Z890 18),Z2040,(R u63 Z3035 63),Z3960⟩⟩,⟨⟨⟨Z289,Z4095,Z289,Z289⟩,(R u96 Z1216 96),Z2285,Z3496⟩,⟨(R u65 Z449 65),(R u98 (R u65 Z1692 65) 98),Z2598,Z3741⟩,⟨Z694,Z1894,Z2877,Z3897⟩,⟨(R u18 Z974 18),Z2067,(R u127 (R u125 Z3163 125) 127),(R Z3979 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4011,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1070,(R u34 Z2125 34),(R u63 Z3235 63)⟩,⟨⟨Z332,Z4117,Z332,Z332⟩,(R u92 (R u91 Z1370 91) 92),Z2349,Z3560⟩,⟨(R u91 Z558 91),Z1768,Z2656,Z3814⟩,⟨Z755,Z1955,(R Z2934 u61 61),(R Z3922 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4030,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1121 82),Z2174,Z3328⟩,⟨⟨Z352,Z4142,Z352,Z352⟩,(R Z1494 u95 95),(R u63 Z2402 63),Z3637⟩,⟨Z633,(R u34 Z1802 34),(R Z2749 u119 119),Z3842⟩,⟨(R u96 Z817 96),(R (R Z2005 u111 111) u119 119),Z2978,Z3943⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4064,(R u65 Z231 65),(R u65 Z231 65)⟩,(R (R Z1180 u95 95) u119 119),(R (R Z2221 u111 111) u123 123),Z3452⟩,⟨⟨(R u1 Z414 1),Z4158,(R u1 Z414 1),(R u1 Z414 1)⟩,(R u63 Z1569 63),Z2539,Z3704⟩,⟨Z659,Z1860,Z2794,Z3877⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u90 90),(R u112 Z2046 112),Z3092,Z3965⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4099 u124 124),(R Z298 u66 66),(R Z298 u66 66)⟩,(R u96 Z1228 96),(R Z2302 u61 61),Z3506⟩,⟨Z471,(R u98 Z1730 98),(R Z2619 u55 55),Z3771⟩,⟨Z718,Z1905,(R Z2884 u55 55),Z3902⟩,⟨Z1025,Z2083,(R u125 Z3175 125),Z3985⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4015,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u18 Z1083 18),(R u98 Z2145 98),(R u63 Z3246 63)⟩,⟨⟨Z340,Z4121,Z340,Z340⟩,Z1447,(R u112 Z2359 112),Z3569⟩,⟨Z572,Z1778,(R (R Z2697 u84 84) u124 124),Z3826⟩,⟨(R (R Z775 u95 95) u111 111),Z1969,(R u125 Z2956 125),(R Z3928 u76 76)⟩⟩,⟨⟨⟨Z146,Z4051,Z146,Z146⟩,Z1140,Z2191,Z3337⟩,⟨⟨Z372,Z4146,Z372,Z372⟩,Z1508,(R u112 Z2479 112),Z3649⟩,⟨Z645,(R u98 Z1826 98),Z2761,Z3859⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z2010 u111 111) u119 119),(R (R Z3013 u90 90) u124 124),Z3950⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4082,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1186,Z2233,Z3463⟩,⟨⟨(R u1 Z423 1),Z4162,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 (R u92 Z1644 92) 96),(R u34 (R u18 Z2561 18) 34),Z3719⟩,⟨Z666,Z1872,Z2802,Z3882⟩,⟨(R Z938 u27 27),Z2053,(R Z3096 u28 28),Z3970⟩⟩,⟨⟨⟨Z304,Z4103,Z304,Z304⟩,Z1254,(R u125 Z2310 125),Z3517⟩,⟨Z512,(R u98 Z1736 98),Z2630,Z3786⟩,⟨Z722,(R u34 Z1917 34),(R (R Z2906 u119 119) u128 128),Z3908⟩,⟨Z1038,Z2091,Z3197,Z3994⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4021,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1107 82),(R u98 Z2157 98),(R u63 Z3269 63)⟩,⟨⟨Z344,Z4126,Z344,Z344⟩,Z1455,(R u112 Z2370 112),Z3594⟩,⟨Z618,Z1789,(R (R Z2721 u55 55) u61 61),Z3830⟩,⟨Z779,(R Z1981 u55 55),Z2965,(R Z3934 u76 76)⟩⟩,⟨⟨⟨Z194,Z4055,Z194,Z194⟩,(R Z1154 u55 55),Z2196,Z3366⟩,⟨⟨Z387,(R Z4150 u124 124),Z387,Z387⟩,(R u96 Z1528 96),(R (R u112 (R Z2486 u111 111) 112) u128 128),Z3680⟩,⟨Z650,(R u98 Z1836 98),Z2769,Z3863⟩,⟨(R u82 (R u65 Z859 65) 82),Z2021,(R u63 Z3023 63),Z3956⟩⟩,⟨⟨⟨Z261,Z4091,Z261,Z261⟩,Z1198,(R u112 Z2254 112),Z3488⟩,⟨⟨(R u65 Z437 65),Z4166,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2587 82) 98),Z3735⟩,⟨Z674,Z1882,Z2870,Z3886⟩,⟨(R u91 Z963 91),(R u112 Z2057 112),(R u127 (R u125 Z3153 125) 127),Z3975⟩⟩,⟨⟨⟨Z308,Z4108,Z308,Z308⟩,(R u91 Z1274 91),(R u125 Z2321 125),Z3536⟩,⟨Z519,(R u98 Z1742 98),(R Z2644 u123 123),Z3792⟩,⟨Z738,(R u98 Z1936 98),(R Z2911 u128 128),Z3914⟩,⟨Z1048,Z2097,(R Z3201 u61 61),Z3998⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4008,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1058,Z2114,Z3223⟩,⟨⟨Z328,Z4113,Z328,Z328⟩,(R u18 Z1308 18),Z2338,Z3543⟩,⟨(R u91 Z555 91),Z1763,Z2653,Z3808⟩,⟨Z749,(R u98 Z1948 98),Z2928,(R Z3919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4027,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1115 82),Z2170,Z3321⟩,⟨⟨Z349,(R Z4131 u124 124),Z349,Z349⟩,(R Z1473 u61 61),(R u63 Z2398 63),Z3620⟩,⟨Z625,Z1795,(R u125 Z2734 125),Z3839⟩,⟨(R u96 Z811 96),Z1988,Z2972,(R Z3939 u76 76)⟩⟩,⟨⟨⟨Z218,Z4061,Z218,Z218⟩,(R Z1176 u95 95),(R (R Z2217 u111 111) u123 123),Z3434⟩,⟨⟨Z403,Z4155,Z403,Z403⟩,(R u96 Z1542 96),Z2525,Z3688⟩,⟨Z656,(R u98 Z1841 98),Z2783,Z3874⟩,⟨(R u18 (R Z900 u2 2) 18),(R u112 Z2042 112),Z3073,Z3961⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4096,(R Z294 u66 66),(R Z294 u66 66)⟩,(R u96 Z1217 96),(R Z2297 u61 61),Z3498⟩,⟨(R u65 Z450 65),(R u98 (R u65 Z1694 65) 98),Z2604,Z3756⟩,⟨Z695,Z1900,(R Z2880 u55 55),Z3898⟩,⟨(R u18 Z983 18),Z2070,(R u127 (R u125 Z3164 125) 127),Z3980⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4012,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1074,(R u34 Z2126 34),(R u63 Z3236 63)⟩,⟨⟨Z334,Z4118,Z334,Z334⟩,(R u92 (R u91 Z1375 91) 92),(R u112 Z2356 112),Z3561⟩,⟨(R Z560 u76 76),Z1769,Z2664,Z3816⟩,⟨(R Z771 u95 95),Z1958,(R Z2935 u61 61),(R Z3924 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4031,(R u65 Z129 65),(R u65 Z129 65)⟩,Z1126,Z2175,Z3331⟩,⟨⟨Z357,Z4143,Z357,Z357⟩,Z1500,(R u112 Z2472 112),Z3639⟩,⟨Z634,(R u34 Z1803 34),Z2753,Z3849⟩,⟨(R u112 Z818 112),(R Z2006 u111 111),Z2989,Z3945⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4079,(R u65 Z232 65),(R u65 Z232 65)⟩,(R (R Z1181 u95 95) u119 119),(R (R Z2222 u111 111) u123 123),Z3458⟩,⟨⟨(R u1 Z417 1),Z4159,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u63 Z1573 63),(R u34 (R u18 Z2551 18) 34),Z3706⟩,⟨Z660,Z1866,Z2795,Z3879⟩,⟨Z917,Z2047,(R Z3093 u28 28),Z3967⟩⟩,⟨⟨⟨Z300,(R Z4100 u124 124),Z300,Z300⟩,(R Z1231 u84 84),Z2307,Z3508⟩,⟨Z472,(R u98 Z1731 98),(R Z2620 u55 55),Z3773⟩,⟨Z719,(R u34 Z1906 34),Z2897,Z3905⟩,⟨Z1027,Z2086,Z3177,Z3986⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4016,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u18 Z1087 18),(R u98 Z2148 98),(R u63 (R (R Z3247 u55 55) u61 61) 63)⟩,⟨⟨Z341,(R Z4122 u124 124),Z341,Z341⟩,Z1448,(R u112 Z2367 112),Z3570⟩,⟨Z574,Z1779,(R (R Z2699 u84 84) u124 124),Z3827⟩,⟨(R (R Z776 u95 95) u111 111),Z1971,(R u125 Z2957 125),(R Z3929 u76 76)⟩⟩,⟨⟨⟨Z158,Z4052,Z158,Z158⟩,Z1146,Z2193,Z3339⟩,⟨⟨Z375,Z4147,Z375,Z375⟩,Z1509,(R (R u112 (R Z2482 u111 111) 112) u128 128),Z3651⟩,⟨Z646,(R u98 Z1827 98),Z2762,Z3860⟩,⟨(R u18 (R u1 Z836 1) 18),Z2011,(R (R Z3015 u90 90) u124 124),Z3951⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4083,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1188,Z2239,Z3464⟩,⟨⟨(R u1 Z426 1),(R Z4163 u124 124),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u96 (R u92 Z1649 92) 96),(R u98 (R u82 Z2577 82) 98),Z3721⟩,⟨Z667,Z1874,Z2804,Z3883⟩,⟨(R Z941 u27 27),(R u112 Z2054 112),(R Z3097 u28 28),Z3971⟩⟩,⟨⟨⟨Z305,Z4104,Z305,Z305⟩,(R Z1256 u27 27),Z2311,Z3519⟩,⟨Z513,(R u98 Z1737 98),Z2636,Z3787⟩,⟨Z723,(R u34 Z1922 34),(R (R Z2907 u119 119) u128 128),Z3911⟩,⟨Z1039,Z2093,(R Z3198 u61 61),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4022,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u82 Z1108 82),(R u98 Z2158 98),(R (R Z3290 u32 32) u48 48)⟩,⟨⟨Z345,Z4127,Z345,Z345⟩,Z1464,(R u112 Z2371 112),Z3595⟩,⟨Z619,Z1790,(R (R Z2722 u55 55) u61 61),Z3832⟩,⟨Z782,(R Z1982 u55 55),Z2966,(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4057,(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1155 u55 55),Z2198,Z3395⟩,⟨⟨Z388,Z4151,Z388,Z388⟩,(R u96 Z1529 96),Z2488,Z3682⟩,⟨Z651,(R u98 Z1837 98),Z2776,Z3864⟩,⟨(R u82 (R u65 Z862 65) 82),Z2027,(R u63 Z3024 63),Z3957⟩⟩,⟨⟨⟨Z262,Z4092,Z262,Z262⟩,Z1201,(R (R Z2273 u76 76) u124 124),Z3489⟩,⟨⟨(R u65 Z443 65),(R Z4167 u124 124),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u34 (R u1 Z1668 1) 34),Z2594,Z3737⟩,⟨Z679,Z1887,Z2873,Z3891⟩,⟨(R Z966 u84 84),Z2060,(R u127 (R u125 Z3154 125) 127),Z3976⟩⟩,⟨⟨⟨Z309,Z4109,Z309,Z309⟩,(R u91 Z1277 91),(R Z2324 u111 111),Z3538⟩,⟨Z521,(R u98 (R Z1745 u66 66) 98),(R (R Z2645 u119 119) u123 123),Z3801⟩,⟨Z745,(R u98 Z1937 98),Z2912,Z3915⟩,⟨Z1051,Z2102,(R u125 Z3209 125),Z4004⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
