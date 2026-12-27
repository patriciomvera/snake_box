import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s2396177 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1015904) (lf 90119) (lf 90119)) (lf 1035920284480454790) (lf 4058707078566841499718) (lf 909375)) (node (lf 43432789811215) (lf 62126769446953) (lf 972895731106496662) (lf 86871082516496)) (node (lf 118208171548823) (lf 1116994424494424216) (lf 860261) (lf 15369224222)) (node (lf 87421510402190) (lf 1876173) (lf 62129856716849) (lf 827450))) (node (node (node (lf 9597689991) (lf 16107143280) (lf 9597689991) (lf 9597689991)) (lf 15637881001) (lf 62127843434513) (lf 3350935)) (node (lf 113810124955783) (lf 132503030800529) (lf 136903762043093) (lf 9664692240)) (node (lf 101715094446217) (lf 35738221912093) (lf 127558852821158) (lf 1335386)) (node (lf 53328528777233) (lf 1646665) (lf 531487984525656114) (lf 12885835840))) (node (node (lf 900812294652502150) (lf 12684992683) (lf 1728595) (lf 3195205)) (node (lf 114910844559501) (lf 12685058197) (lf 423388398255423514) (lf 126454038577176)) (node (lf 50031738740763) (lf 4228243487) (lf 132506789159081) (lf 113261375242286)) (node (lf 725166411895472272) (lf 1663051) (lf 7986896983) (lf 1597564))) (node (node (lf 42333143965709) (lf 97318524477583) (lf 16443416787) (lf 3309923)) (node (lf 14161240211) (lf 31339772715033) (lf 6510338127) (lf 15369207836)) (node (lf 121508719730829) (lf 581699) (lf 68727060930605) (lf 14362001462)) (node (lf 1417385) (lf 7315496973) (lf 136905573990584) (lf 14362230870)))) (node (node (node (node (lf 1335431) (lf 933989) (lf 1335431) (lf 1335431)) (lf 3825541159) (lf 114912858300559) (lf 8658067569)) (node (lf 96216999387275) (lf 132503030849709) (lf 1777753) (lf 9664151568)) (node (lf 711652314142883974) (lf 279256166205636634) (lf 1908965) (lf 136350046027806)) (node (lf 35736342749213) (lf 98531217821732469624815622) (lf 132507057856721) (lf 933946))) (node (node (lf 10134610055) (lf 32438747504683) (lf 53331750363153) (lf 3178789)) (node (lf 7600842263877932630150) (lf 8855234388183685070992) (lf 136903762043033) (lf 10939990040)) (node (lf 6789122479188201341064) (lf 106115557073053) (lf 1908841) (lf 16107462768)) (node (lf 53330676293657) (lf 7047028745) (lf 68727329415253) (lf 14362894422))) (node (node (lf 5033385995) (lf 11879686285) (lf 102158438002440724053245970) (lf 3342661)) (node (lf 7674566190327676371080) (lf 34638441930775) (lf 68725987057755) (lf 10201563160)) (node (lf 86871888846986) (lf 4722659250934311747616) (lf 1941731) (lf 11677769774)) (node (lf 352291) (lf 12175256454401242972170) (lf 7986667575) (lf 15369617486))) (node (node (lf 95118293049483) (lf 96768768688270) (lf 16443482325) (lf 3309933)) (node (lf 99516339626131) (lf 66524816023593) (lf 6376087583) (lf 136349911810076)) (node (lf 8117414157133615939724) (lf 1630403) (lf 132507057627309) (lf 1876022)) (node (lf 1876141) (lf 13758980237) (lf 576529479565672540) (lf 827482)))) (node (node (node (node (lf 1597579) (lf 1015909) (lf 1597579) (lf 1597579)) (lf 11879653543) (lf 114363102478478) (lf 8658034785)) (node (lf 113809185431687) (lf 106114751783057) (lf 53332287348761) (lf 117657408552976)) (node (lf 3246879176145877778452) (lf 35738222026805) (lf 61029942616163) (lf 475171)) (node (lf 53328528793625) (lf 118210990497927) (lf 132506990739632) (lf 113262583201856))) (node (node (lf 13355901063) (lf 11745452171) (lf 132505178595529) (lf 3326245)) (node (lf 79724190736521) (lf 92487031319405306755432466) (lf 1117012018962530456) (lf 105563317338136)) (node (lf 7969822190145161560200) (lf 4362592311) (lf 108807456308923179341512744) (lf 16644333688)) (node (lf 106113677910173) (lf 13490512009) (lf 136905641074869) (lf 1597536))) (node (node (lf 11476770955) (lf 8707709976289488486540) (lf 1744981) (lf 3244363)) (node (lf 1204243) (lf 4353710855362368028694) (lf 68725987057741) (lf 10469425180)) (node (lf 33537319477275) (lf 106115557105825) (lf 1941675) (lf 11677876270)) (node (lf 1400995) (lf 13893197963) (lf 4722911483303528562744) (lf 136353267253326))) (node (node (lf 112711552966797) (lf 35737416622125) (lf 4353854988144777773126) (lf 3285391)) (node (lf 1237015) (lf 136901614280857) (lf 4722803383716721393744) (lf 10603642910)) (node (lf 18144022454295) (lf 11953940565911115726914) (lf 7584210991) (lf 16643981366)) (node (lf 30239724216359) (lf 15906611405) (lf 1056887) (lf 933978)))) (node (node (node (node (lf 2617319431) (lf 136354877866086) (lf 2617319431) (lf 2617319431)) (lf 12416589993) (lf 53331750412365) (lf 8657838145)) (node (lf 96217938911371) (lf 132504104607917) (lf 66526963769417) (lf 126453501706256)) (node (lf 119307280507029) (lf 68723570860085) (lf 128108608643239) (lf 13825761358)) (node (lf 18143888220177) (lf 127008023044231) (lf 64329148424243) (lf 12885729344))) (node (node (lf 92919001325703) (lf 7315234859) (lf 132505178546321) (lf 3326251)) (node (lf 114908697059465) (lf 7852236853) (lf 51133398212635) (lf 10201284632)) (node (lf 50031738724379) (lf 4228341807) (lf 136904835915977) (lf 11677417518)) (node (lf 88521223381137) (lf 15638143177) (lf 8121147495) (lf 933955))) (node (node (lf 13624270987) (lf 61026049810471) (lf 7852466261) (lf 3318163)) (node (lf 14161191059) (lf 66524279136309) (lf 14832795804) (lf 113260167282716)) (node (lf 86322065875085) (lf 106115490054304) (lf 1663147) (lf 12885426230)) (node (lf 10773348927599370633250) (lf 6241755211) (lf 136905641238713) (lf 14362124374))) (node (node (lf 1171471) (lf 62125695688721) (lf 119311441748119) (lf 3187075)) (node (lf 47832447049751) (lf 136901614182553) (lf 1859683) (lf 113260301500446)) (node (lf 720663361889681550) (lf 1679561) (lf 13503521126143398363182) (lf 13825065018)) (node (lf 96218610196615) (lf 1695823) (lf 974959) (lf 15435874400))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15436914790) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1035923583015338118) (lf 4058707078566841499662) (lf 778303)) (node (lf 43433863553039) (lf 62126769446929) (lf 118761685926038) (lf 10939924496)) (node (lf 118207768879239) (lf 1116998273120665752) (lf 893029) (lf 126454441230366)) (node (lf 1318945) (lf 1026937276964864194) (lf 4722875450107926216784) (lf 1876026))) (node (node (node (lf 10134560903) (lf 16643981426) (lf 10134560903) (lf 10134560903)) (lf 15637749897) (lf 62128917192781) (lf 3326221)) (node (lf 113811198697607) (lf 132504104607889) (lf 119311441764505) (lf 85772107743256)) (node (lf 119309428007061) (lf 68723839311917) (lf 1044962122311188646) (lf 1335392)) (node (lf 53330676293661) (lf 5436416071) (lf 2007157) (lf 136352327729216))) (node (node (lf 900812294652559497) (lf 11611234445) (lf 63227757764691) (lf 3227973)) (node (lf 97317584773257) (lf 16443220149) (lf 1810525) (lf 131951596797976)) (node (lf 87421711769747) (lf 1581121) (lf 8855486620552901755048) (lf 117659421818926)) (node (lf 864779649745617040) (lf 50033081294923) (lf 7986896951) (lf 117661569302606))) (node (node (lf 9887797121270329483274) (lf 96218744414351) (lf 14295916693) (lf 3342691)) (node (lf 1220629) (lf 66524279136297) (lf 6510338079) (lf 126454307012636)) (node (lf 6936696433977169445004) (lf 614467) (lf 13429734148748914294828) (lf 737334)) (node (lf 1482921) (lf 14027432139) (lf 136904768684216) (lf 136353804124246)))) (node (node (node (node (lf 1597575) (lf 1876082) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 114912858267791) (lf 8658067553)) (node (lf 113809185431691) (lf 106114751783081) (lf 53332287348821) (lf 105562780467216)) (node (lf 963853893275631750) (lf 279256166205571098) (lf 1941733) (lf 10604216350)) (node (lf 53328528793629) (lf 118211393167559) (lf 132507057660081) (lf 16643981370))) (node (node (lf 11208351879) (lf 10994466657705893576714) (lf 62128917192721) (lf 3195173)) (node (lf 1187857) (lf 8855301943827363070096) (lf 136903762026649) (lf 95667712540696)) (node (lf 7969714099905612644488) (lf 105565801316524) (lf 66528037642343) (lf 933923)) (node (lf 53330676293649) (lf 14027399367) (lf 68727329415221) (lf 737347))) (node (node (lf 5033517067) (lf 15906250925) (lf 118211795902611) (lf 3211591)) (node (lf 7674638256168252850316) (lf 65424767508519) (lf 53332555816989) (lf 86871887822876)) (node (lf 85772310036618) (lf 4722659250934311682080) (lf 15906660555) (lf 15369355310)) (node (lf 417827) (lf 13893214411) (lf 2039929) (lf 126457662455886))) (node (node (lf 112710479093899) (lf 96768768655502) (lf 16443416725) (lf 3342701)) (node (lf 99516339658901) (lf 66524816023577) (lf 6376054863) (lf 10469998620)) (node (lf 8117414155484147122316) (lf 1663171) (lf 1080994217999302828) (lf 15435874358)) (node (lf 1876149) (lf 14832771277) (lf 576529479565672508) (lf 1876058)))) (node (node (node (node (lf 1335443) (lf 1876092) (lf 1335443) (lf 1335443)) (lf 12416524455) (lf 114363102445710) (lf 8658034753)) (node (lf 96217938927759) (lf 132504104607919) (lf 66526426882073) (lf 9664413712)) (node (lf 3246879176145877778440) (lf 35738222026797) (lf 61029808365639) (lf 1335354)) (node (lf 35736342749201) (lf 127008023109831) (lf 132506990543024) (lf 117660629778496))) (node (node (lf 13356032135) (lf 783720904639398026) (lf 114912858284177) (lf 3162407)) (node (lf 97316511015053) (lf 12013813906) (lf 1117012018962432152) (lf 13087473688)) (node (lf 1269787) (lf 4362592303) (lf 136905372803303) (lf 1015843)) (node (lf 88521357598865) (lf 14564335817) (lf 136355885383892) (lf 1876163))) (node (node (lf 13624254603) (lf 1433647) (lf 5973385299) (lf 3342667)) (node (lf 3422724115) (lf 4353710854812276670486) (lf 68725987057693) (lf 10469457948)) (node (lf 51129505521691) (lf 106115288670369) (lf 1859787) (lf 136351119769646)) (node (lf 1466531) (lf 927853687049044106) (lf 4722911483303528431672) (lf 13825441870))) (node (node (lf 774704907479523466) (lf 35737416622121) (lf 4353854988144777773078) (lf 3309941)) (node (lf 30238650343447) (lf 106115288604825) (lf 4722803383716721393696) (lf 10603675678)) (node (lf 88521357615255) (lf 1646787) (lf 7449927759) (lf 1015862)) (node (lf 30239724199943) (lf 14832738445) (lf 1056879) (lf 16643981402)))) (node (node (node (node (lf 4764803079) (lf 15436054630) (lf 4764803079) (lf 4764803079)) (lf 11879653513) (lf 53331750412361) (lf 3162371)) (node (lf 113810124955787) (lf 132503030833297) (lf 53332287234073) (lf 131951059927056)) (node (lf 101715094462601) (lf 68723570860077) (lf 128108608413863) (lf 14362001443)) (node (lf 35736342732825) (lf 7896134315035445444742) (lf 531488535422451794) (lf 15369502784))) (node (node (lf 92919001391241) (lf 4094042157) (lf 1080978823360118984) (lf 3162419)) (node (lf 114910844559503) (lf 12685090997) (lf 423388948615282762) (lf 10201333784)) (node (lf 32437673615379) (lf 4228341791) (lf 136904835915945) (lf 105564793733166)) (node (lf 106113677893785) (lf 14564270217) (lf 8121147479) (lf 1597554))) (node (node (lf 11476885643) (lf 4058562945784431853606) (lf 7852433429) (lf 3162467)) (node (lf 10403111059) (lf 35737953558569) (lf 14832730268) (lf 117658213859356)) (node (lf 103914386186389) (lf 106115489988768) (lf 129757540335786) (lf 548918)) (node (lf 1384611) (lf 7315497035) (lf 136904835801273) (lf 15369683030))) (node (node (lf 25839664226315) (lf 62126769446957) (lf 119311441649815) (lf 3219847)) (node (lf 87421443301523) (lf 864792845361676440) (lf 13060754226330580041762) (lf 117658348077086)) (node (lf 87971601793174) (lf 1745097) (lf 1974385) (lf 14362001466)) (node (lf 127005338443943) (lf 61028331806795) (lf 974943) (lf 16107044960))))) (node (node (node (node (node (lf 1138823) (lf 16107044965) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 4058707078566841466894) (lf 576525630872207422)) (node (lf 43433863667727) (lf 106114751783085) (lf 118761685827734) (lf 95667175669776)) (node (lf 118208171532435) (lf 33539064487963) (lf 958565) (lf 131951999451166)) (node (lf 18144022470681) (lf 1630279) (lf 4722875450107926216752) (lf 15435874362))) (node (node (node (lf 11208302727) (lf 1015922) (lf 11208302727) (lf 11208302727)) (lf 8560118009301034123400) (lf 53331750395921) (lf 3178773)) (node (lf 113811198828687) (lf 7084346957107568115856) (lf 136903762043081) (lf 86871619387416)) (node (lf 119307817394313) (lf 68723839311901) (lf 127558852591782) (lf 15436374118)) (node (lf 35736342700049) (lf 5973286983) (lf 68727597867123) (lf 12885917760))) (node (node (lf 2885787659) (lf 15906218155) (lf 63228026200147) (lf 3260741)) (node (lf 114910844690577) (lf 9002857885867424759956) (lf 53332555817045) (lf 10201481240)) (node (lf 87421711769739) (lf 35738222010417) (lf 9150634525732254580904) (lf 11677679662)) (node (lf 864779649611399312) (lf 50033081278475) (lf 7986798679) (lf 13825163342))) (node (node (lf 9887797121271134789642) (lf 792729753094504590) (lf 14832836821) (lf 3211625)) (node (lf 10182981059645553156114) (lf 66524279136281) (lf 6376087639) (lf 131951865233436)) (node (lf 8117288054694580748428) (lf 680003) (lf 16175177933) (lf 786486)) (node (lf 1876137) (lf 14832738507) (lf 1121530463204868280) (lf 14362312790)))) (node (node (node (node (lf 1204363) (lf 16643981413) (lf 1204363) (lf 1204363)) (lf 7046832169) (lf 113813078204559) (lf 8658067521)) (node (lf 87420906365063) (lf 97318524493969) (lf 53332287348809) (lf 13087408144)) (node (lf 963857191810515078) (lf 279255615845777434) (lf 2007269) (lf 11678277678)) (node (lf 18144022437905) (lf 127007486189767) (lf 132506789224625) (lf 1015866))) (node (node (lf 13355835527) (lf 96218878664843) (lf 132505178595533) (lf 3227941)) (node (lf 2951623176328392572936) (lf 1466419) (lf 136903761928345) (lf 10200989720)) (node (lf 7969822190145161576596) (lf 103915929829532) (lf 66527500755017) (lf 1335410)) (node (lf 88521357631641) (lf 14564270279) (lf 112434528969722038816768052) (lf 1597530))) (node (node (lf 9597722763) (lf 12684992653) (lf 116562394103954) (lf 3162443)) (node (lf 7674638256168252850312) (lf 4353710855362368127014) (lf 68725718605853) (lf 10940022812)) (node (lf 86871821664394) (lf 4722659250934043246624) (lf 15906660523) (lf 126455514972206)) (node (lf 811043) (lf 113813212455051) (lf 66527500640313) (lf 131955220676686))) (node (node (lf 95118293082253) (lf 96218677297294) (lf 1761367) (lf 3211631)) (node (lf 117108525703317) (lf 106115288703129) (lf 6375989279) (lf 10940039198)) (node (lf 8117414157133615890572) (lf 1728707) (lf 7584211047) (lf 16107044918)) (node (lf 1026919682631073954) (lf 15906513101) (lf 576529479565541436) (lf 15435874394)))) (node (node (node (node (lf 1597587) (lf 131956831289446) (lf 1597587) (lf 1597587)) (lf 11342766217) (lf 113813011087502) (lf 8657969249)) (node (lf 113810124972175) (lf 132503030849681) (lf 66526963769429) (lf 9664462864)) (node (lf 84122774184073) (lf 35738222026781) (lf 4353927054535982366758) (lf 12886237248)) (node (lf 53328528793617) (lf 118211393151111) (lf 132506722107568) (lf 12885639232))) (node (node (lf 7305658333200028598407) (lf 3288703019) (lf 132505178595473) (lf 3309863)) (node (lf 114908697059469) (lf 7852171315) (lf 1117012018828214424) (lf 113259898847256)) (node (lf 32437673631771) (lf 4362592287) (lf 132506789404873) (lf 1335420)) (node (lf 106113677910169) (lf 15638077641) (lf 134705476960436) (lf 15436636262))) (node (node (lf 10403045515) (lf 61026184060971) (lf 7852433491) (lf 3162451)) (node (lf 10134659219) (lf 1515577) (lf 14832795852) (lf 105563585773596)) (node (lf 3394471143134332141588) (lf 869298094524989600) (lf 1859755) (lf 11677958190)) (node (lf 1859747) (lf 1679437) (lf 4722911483302723125304) (lf 14362034262))) (node (node (lf 918828891648401546) (lf 35737416622097) (lf 4353854988144777674774) (lf 3342709)) (node (lf 47830836387863) (lf 136902151184553) (lf 4722803383716721328160) (lf 105563719991326)) (node (lf 88521357582479) (lf 1679555) (lf 7449927727) (lf 12885426234)) (node (lf 56628540203047) (lf 15906480269) (lf 1056863) (lf 1015898)))) (node (node (node (node (lf 2617434119) (lf 16107061360) (lf 2617434119) (lf 2617434119)) (lf 15637815465) (lf 62128917192783) (lf 3187075)) (node (lf 113811198697611) (lf 106114751733905) (lf 66526963769369) (lf 9664610320)) (node (lf 119307280507017) (lf 68723570860061) (lf 127008828350631) (lf 14362632278)) (node (lf 53328528777241) (lf 8486430125394151096454) (lf 531488535422451762) (lf 126456722931776))) (node (node (lf 110511187435657) (lf 7315365933) (lf 941365585509941392) (lf 3350935)) (node (lf 97316510998665) (lf 12416622741) (lf 423388948615282714) (lf 10201374744)) (node (lf 32437673615371) (lf 4228309039) (lf 136905372803273) (lf 11677491246)) (node (lf 106113677893777) (lf 15638012041) (lf 8121147447) (lf 16644595832))) (node (node (lf 13624369291) (lf 4058562945784431820814) (lf 14564368595) (lf 3195235)) (node (lf 14161207443) (lf 35737953558553) (lf 6510338139) (lf 10469720092)) (node (lf 103914386186381) (lf 106115221553312) (lf 1941613) (lf 1597494)) (node (lf 1417379) (lf 6241787981) (lf 136905574121688) (lf 126458199326806))) (node (node (lf 25839664226311) (lf 62125695672337) (lf 118211661586583) (lf 83572547584016)) (node (lf 118207768879251) (lf 1116998273120764072) (lf 1035953273856082082) (lf 10603937822)) (node (lf 87971601793166) (lf 1876169) (lf 62129856946257) (lf 737338)) (node (lf 127005338427527) (lf 61028331806791) (lf 974911) (lf 933984))))) (node (node (node (node (node (lf 1204359) (lf 16108003440) (lf 1204359) (lf 1204359)) (lf 3288670247) (lf 114912858300615) (lf 8658067577)) (node (lf 87420906365067) (lf 97318524526737) (lf 118211594469526) (lf 9664118800)) (node (lf 118208171532423) (lf 279256166205636650) (lf 1876195) (lf 10604134430)) (node (lf 18144022470673) (lf 56630687948871) (lf 4722875450107657584688) (lf 16107044922))) (node (node (node (lf 13355786375) (lf 16644014200) (lf 13355786375) (lf 13355786375)) (lf 1400875) (lf 62128917192777) (lf 3277077)) (node (lf 6420178585566483398790) (lf 8855301943827497320616) (lf 119311441666201) (lf 10200834072)) (node (lf 119309428007049) (lf 106115557138589) (lf 127008761233574) (lf 16107044899)) (node (lf 53328528744465) (lf 5973352521) (lf 66528306159701) (lf 13826023502))) (node (node (lf 2885902347) (lf 12685025453) (lf 63228026216531) (lf 3293509)) (node (lf 6493974569610265067656) (lf 65424767508531) (lf 53332555817037) (lf 136349643374616)) (node (lf 86871888846994) (lf 4722659250934311747632) (lf 9150666052578913616040) (lf 11677728814)) (node (lf 319523) (lf 12175202411205714526218) (lf 7986798647) (lf 13825212494))) (node (node (lf 86321394720907) (lf 96768768688294) (lf 16443449557) (lf 3244397)) (node (lf 86321931657363) (lf 66524816023605) (lf 6376087631) (lf 10469916700)) (node (lf 8117414157133615939732) (lf 811075) (lf 16175177901) (lf 827446)) (node (lf 1482925) (lf 15906480331) (lf 68727329235005) (lf 786522)))) (node (node (node (node (lf 1335435) (lf 16644874360) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 114363102478534) (lf 8658034801)) (node (lf 96216999387271) (lf 132503030849705) (lf 66526963769431) (lf 113259361976336)) (node (lf 1253401) (lf 1548349) (lf 1892455) (lf 1335350)) (node (lf 35736342749209) (lf 127008023060679) (lf 132506990739664) (lf 13087801408))) (node (node (lf 11208417415) (lf 11745468587) (lf 114912858316945) (lf 3309861)) (node (lf 2951695242168969052168) (lf 63225878470707) (lf 977398781112287384) (lf 10201022488)) (node (lf 7969822190145161576584) (lf 4362592315) (lf 66527500754985) (lf 16643981347)) (node (lf 88521357631633) (lf 15638012103) (lf 112434676557187076642734132) (lf 786499))) (node (node (lf 10403029131) (lf 15906349229) (lf 117661905731730) (lf 3195211)) (node (lf 7674638256168252833928) (lf 4353710855362368126998) (lf 68725987057749) (lf 95667980976156)) (node (lf 1286173) (lf 106115557171377) (lf 1941707) (lf 131953073193006)) (node (lf 1368227) (lf 13758980235) (lf 4722911483303528562776) (lf 13825359950))) (node (node (lf 112710479126669) (lf 1450033) (lf 65426915254355) (lf 3244399)) (node (lf 954862087250813074) (lf 136902151184565) (lf 53332555800657) (lf 95668115193886)) (node (lf 1302559) (lf 1859779) (lf 7584211023) (lf 933942)) (node (lf 1368103) (lf 14027432077) (lf 576529479028670524) (lf 16107044954)))) (node (node (node (node (lf 873787397950750854) (lf 15435972710) (lf 873787397950750854) (lf 873787397950750854)) (lf 15637749927) (lf 1712209) (lf 8657969217)) (node (lf 113811198713999) (lf 106114751766673) (lf 53332287332377) (lf 15369109520)) (node (lf 101715094462613) (lf 68723839311931) (lf 128108608643271) (lf 1597603)) (node (lf 53330676293663) (lf 127007486173319) (lf 1085497268139327664) (lf 12885688384))) (node (node (lf 84122371432583) (lf 3020251149) (lf 132505178579089) (lf 3244331)) (node (lf 97316511015049) (lf 4094107701) (lf 51133398278171) (lf 117657945423896)) (node (lf 50029859676187) (lf 4228341815) (lf 132506789404841) (lf 11677384750)) (node (lf 106113677910161) (lf 14027399305) (lf 8121147507) (lf 16107724912))) (node (node (lf 11476787339) (lf 61026184060967) (lf 6241853525) (lf 3211609)) (node (lf 10403094675) (lf 35737953558581) (lf 121510263619740) (lf 13087506460)) (node (lf 3394471143134332141580) (lf 106115490054320) (lf 15235375275) (lf 475190)) (node (lf 434221) (lf 5436448843) (lf 136905641238745) (lf 14362083414))) (node (node (lf 918828892453707914) (lf 62126769446959) (lf 4353854987594686316566) (lf 3252619)) (node (lf 47832447000599) (lf 136902151184537) (lf 4722803383716452892704) (lf 13087522846)) (node (lf 720663361889681550) (lf 1745091) (lf 7449731119) (lf 1597498)) (node (lf 88859811084653856798556166) (lf 8707854109071898132620) (lf 1056831) (lf 1876064)))) (node (node (node (node (lf 4765048839) (lf 136355548954736) (lf 4765048839) (lf 4765048839)) (lf 12416524425) (lf 53331750412305) (lf 3326211)) (node (lf 96217938911367) (lf 132504104607913) (lf 103972048106303450790821912) (lf 136349106503696)) (node (lf 119309428007063) (lf 68723839311925) (lf 127558852821190) (lf 737315)) (node (lf 35736342732817) (lf 8486466154191170060422) (lf 531488535422320690) (lf 131954281152576))) (node (node (lf 900812294115631238) (lf 11879686315) (lf 1080978823225868432) (lf 3178821)) (node (lf 114909770817677) (lf 16443187381) (lf 423388948615217178) (lf 15369175064)) (node (lf 50029859659787) (lf 4228309023) (lf 136905372803241) (lf 13087653934)) (node (lf 106113677861009) (lf 8560262142083443769480) (lf 7986896999) (lf 1015875))) (node (node (lf 13624500363) (lf 97318524510351) (lf 14832804051) (lf 3228003)) (node (lf 12013756563) (lf 66524816023607) (lf 6510338135) (lf 10469769244)) (node (lf 103914386137229) (lf 869298094524989600) (lf 68727060930637) (lf 13825065014)) (node (lf 1482915) (lf 7315529805) (lf 136905574121656) (lf 131955757547606))) (node (node (lf 43431850270727) (lf 35737416572945) (lf 118761685926086) (lf 85771570872336)) (node (lf 87421443301511) (lf 1116998273120764056) (lf 827491) (lf 10603986974)) (node (lf 87971601760398) (lf 1745101) (lf 62129856946225) (lf 786490)) (node (lf 783718705347707014) (lf 61028197556295) (lf 909407) (lf 16643981408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x20a634a82790e8d 0x20ae13c82830e75 0x20ac34282770d15 0x15b42b787ca9057) (w 0x1d3404b8698905b 0xe0a417c56d0ae2 0xeac20848318766 0x15c43a64833882a)) (q (w 0x15d43a74835902a 0xd3241ac8350ada 0x14ac3ff483784ea 0x127436048398ff2) (w 0x1fec24e86c29077 0x10bc208483d903e 0x1fe2420c097107f 0x1dfa41dc8191076))) (q (q (w 0x129c1c148438282 0x211e27184f6908b 0x5043c24849832e 0x10ac34c484b8fda) (w 0x10ac340484d902a 0x85c2a3484f8e0a 0x214e014841290a3 0x104c42ac3e31061)) (q (w 0x21660d584f690af 0x10ce21784330705 0xd3242dc38508e1 0x132c372485d84ee) (w 0x50c0be485f8fde 0x218e18a86e490c3 0x173a432c2d50ba5 0x69c27b48678a52)))) (q (q (q (w 0x40c24248698856 0xcbc198875690d7 0x137426f87d490db 0x1f5c27287e690df) (w 0x17243b8486f90de 0x16f43b048718b76 0x1052438c8710fc6 0x16f43b5485790ae)) (q (w 0x171c40c48738b72 0x1bf2439c8730ee2 0x1bfa43ac4dd09c6 0x21de43a87e709d2) (w 0x64e0cb81930d29 0x161a43cc48f09ed 0x19e431d487b8b9a 0x21f61e6840e8c77))) (q (q (w 0x21fe2ca83ed0b21 0x1452440c0250081 0x14ac2ea48838a56 0x221e2998590910b) (w 0x7b2444c4a90bc5 0x4040bf488b85da 0x223e080817a911b 0x1d82448c6ef0e86)) (q (w 0x1f0a449c17b0202 0x5ec0be8101014a 0x225e052817c912b 0x22663d4871d002d) (w 0x226e39b80a50ebd 0x1d743878099002d 0xcbc1a5489d8e6e 0x228614f835c913f))))) (q (q (q (q (w 0x1bca451c4e309e9 0x183440048a5866e 0x1eb43908016914f 0x223e447886e8e43) (w 0x22a639a87c1002d 0x1c563c78715002d 0x1c8e39187b1002d 0x22ae3bb8713002d)) (q (w 0xcb2456c143028a 0x22be1ac835d048e 0x18c41b886210c91 0x22ce1c9840e9163) (w 0x2112445c2f31115 0x2943e248458946 0x26c3e248b58e8a 0x26c3e348b78e42))) (q (q (w 0x26c00b48b98e46 0x137c3d4871d0f86 0x13ac3eb48bb9172 0x3ec08088bb09c2) (w 0x22ee0da817d02f6 0x22f63e380a50e8d 0x51e0a4800d028d 0x5263fb84dd0fd5)) (q (w 0x22fe40084dd0fe9 0x5a460c2af05a5 0x9a2387c75d0e1e 0xa141ad48c3845a) (w 0x1d8416f87e2918b 0x123c3b848c78f26 0x1782464c7650ec2 0xb7c3ff48cb8952)))) (q (q (q (w 0x5f2466c7650f2e 0x29413448cf8136 0xcf4142873891a3 0x1c4c3c187571116) (w 0x1f6c38e81ec8e27 0x222e31f83708e3b 0x1cd6409873503d9 0x234e382856f0df1)) (q (w 0x23563cf856f0f21 0x18860ec86210c61 0x5ea318c09902f9 0x137439048d781f6) (w 0x2640c048d98e46 0xda41b6848691b7 0x237e052818091bb 0x23863d185b70f41))) (q (q (w 0x238e3b285bd0ffd 0x1ad2472c29306ad 0x13d2473c6ab014a 0x14cc41048e989be) (w 0x111c25e48eb9036 0x1f7c29987dc91db 0x182c30387fe91df 0x7ec29b852491e3)) (q (w 0x23d614c835a91e7 0x104c2078059014d 0x23e61b4839e91ef 0x23ee38185730df1) (w 0x23f618b83150dd5 0x23fe3c283150dc5 0x240637383150f11 0x1cec481c5770f21)))))) (q (q (q (q (q (w 0xda41b78526920b 0x242619a834c920f 0x242e386873f002d 0x24363e185730fb9) (w 0x1c663d38719002d 0x120a1a0c34104b9 0x2446251890f8896 0x164c2c883b50a89)) (q (w 0x142428685de9227 0xecc1dc8594922b 0xecc1f1843e922f 0x1d4a48cc413082a) (w 0x1f9a48dc743091e 0x247636f8801099a 0x247e28583ed0ad5 0x24861bd837f087d))) (q (q (w 0xbfa491c3970825 0xc0217fc30303c6 0x20da181c1e103ce 0xc22492c6030bea) (w 0x6b40bd4927855e 0x79c17e49298202 0x864152492b83c2 0x2544928692925b)) (q (w 0x13743e28795116a 0x12742e948b589c2 0x24be157859c924b 0xefa498c14302f5) (w 0xaec19643bf8442 0x41c08280169267 0x24de18e830a926b 0x24e63e384e70fcd)))) (q (q (q (w 0x174249dc6790c35 0x1694384493d8a52 0x22ec17286ba927f 0x97245dc7ff119a) (w 0x7d41ae894184de 0x251605b81289287 0x1c2a1ddc3bb007d 0xc742f6493f927e)) (q (w 0x187430d8002928f 0x18761d588f88c37 0x17b2492c2e51249 0xc420949498b4a) (w 0x253615783069297 0x10424a7c2dd05a1 0xc2a30ec4150c3a 0xd2a4a8c269044e))) (q (q (w 0xb7c363495384de 0xcb41ab495585ba 0x255e0f081e3053e 0x24e426e84e10f89) (w 0x256617285d29273 0xc324adc4310705 0x13f24aec603055e 0x5fa27ec1d50a0e)) (q (w 0x251c36f495f8142 0x1dfc3918143123a 0x258643b88010bea 0x161a4b1c2df0699) (w 0xabc166496584f2 0x25a6215858692cf 0x1ef24b5c2df0de9 0x9724b6c78f05be))))) (q (q (q (q (w 0x3cc167496f83ea 0x12024b9c2e512e3 0x120600a884501fa 0x9a24bac0f105a1) (w 0x9a24bbc241048e 0x11042d049798422 0x25f614e80c692f7 0x22da4bfc5350b1d)) (q (w 0xfe405088b909ba 0x13743bf48b79272 0x13743f648b98efa 0x19e432a49818ff2) (w 0x19e432646558c7e 0x260e2d287d28c9b 0x261605080a51215 0x20ac3a782750d35))) (q (q (w 0x17ec2fa88849057 0x262617287a2930f 0x262e050802f0301 0x10524c6c0f105a5) (w 0x13743cb498f8726 0xc7436a49918f2a 0x265623283829327 0x120a4cbc0a50821)) (q (w 0x8742a24999875a 0x121a4cdc58f0b26 0x16942cd499d872a 0x26862ae85e8933f) (w 0x16d24d1c0a10829 0x26962ee85e3057e 0x11fa4d3c2af0b3d 0x14a428a4407880e)))) (q (q (q (w 0x178411085429353 0x8c413649ab8bba 0x26be0528414935b 0x1aa635986a9002d) (w 0x26c61ae82bb06b5 0xdc4001893b0c7d 0x1a419481628c7f 0x76e0ed801680d3)) (q (w 0xd6c1ac82190601 0x177428689a49277 0x26d6043817c9367 0xd62458c8b103b1) (w 0x17b24dbc35d048e 0x4e436d49b98b46 0x18643d249bb8faa 0xeb41cd49bd8c16))) (q (q (w 0x13641bf84da937f 0x136e21584f689b3 0x21aa4e0c09b02fd 0x8842f0486b908a) (w 0x266424349c38bba 0x24962de89249333 0xc224e2c51d09f9 0x18124e3c33b062e)) (q (w 0x182c30249c98b6e 0x18fa4e6c4dd1397 0x14921e1c3c3078a 0xd221e2c3b50756) (w 0x6a43b2463f8c26 0x274630b8604939f 0x1024e9c29f0b21 0x16524eac0270762))))))) (q (q (q (q (q (q (w 0x6ec1ac49d78a66 0x276e0a084be93b3 0x21541c183ed0ab5 0x107c27b49dd8766) (w 0x32c010804093bf 0xe4c24349e1819e 0x279626484be93c7 0x10424bcc97904d9)) (q (w 0x18124f3c05d00aa 0x87c01f49e98aee 0x27ae04a8412843f 0x5da4f6c1b302fd) (w 0x13ca4f7c0870366 0x51436749f18996 0x27ce0c8819d0dde 0xd724fac4c909e5))) (q (q (w 0x64435549f7853a 0x27ee26485e893f3 0x18124fec4d309e5 0x19241b849ff8ae6) (w 0x280601b81288c93 0x25c2501c11b018d 0x26c0c04971867e 0xc5c0d48348940b)) (q (w 0x282620b84f4940f 0x13ca505c4c909e1 0xc741844a0d832a 0x28460bd86ee941f) (w 0xc22509c18302f9 0x120a50ac31d0272 0x103a50bc47f0062 0x5044e34a19882e)))) (q (q (q (w 0x1044016840e938f 0x287620b84f09437 0xd724acc49312b1 0x8841ae4a1f85aa) (w 0x285c1ce847e9443 0x289604a86ee9447 0xe7e2078a1b073d 0x12f250dc48909e1)) (q (w 0xe1c2384a278282 0x28ae26e84ba9453 0x13c2516c3c10975 0x84c2f14a2f883a) (w 0xdc2518c53b0a42 0xcc1cd46438c86 0x149a519c51f0a42 0x21442934a35872e))) (q (q (w 0x14cc2ee48518a3e 0x28ae2648a2a946f 0x1bba51cc4c909e9 0x24d407e89f993f2) (w 0x28ee39f870d002e 0x181251ec3cb073d 0x85c2a14a3f906a 0x191e32383709483)) (q (w 0x173a521c4e90c09 0x291629585b90c1e 0x5fc0a1808d002d 0x1b3c3428145126a) (w 0x68c0d588910dde 0x1cfc3868183032e 0x1834302470d88da 0x195632a8370926b))))) (q (q (q (q (w 0x1ce2523c139097d 0x25421f4a49866e 0x293611383069497 0x11fa527c30f06ad) (w 0x14cc2c74a518726 0x5ec02a817e94a7 0x295e1c2840494ab 0x13f252cc2dd0699)) (q (w 0x85444044fd86de 0x27161b489c49103 0x80a0ffc1cf03fd 0x14342d94203839e) (w 0x16d628685b48b67 0x11321cdc3690735 0x744119444d86da 0xf4e1b583d28467))) (q (q (w 0x802227c36d089d 0x74c1594201839e 0xace1b4839c83a7 0x21521cec82f1059) (w 0x14242a1482f86d6 0x151e28485468a87 0x15122b5c50b0ad5 0xd0c41545458a12)) (q (w 0x215645b88769057 0x26fa45bc09b1309 0x724115498586d2 0x14c628085308457) (w 0xe22424c6191091 0xd8c1e4436186c2 0xf1e1b183c68713 0x16b21e4c5050b5d)))) (q (q (q (w 0x72c15845ad8a0a 0xac628185628397 0x7da224c3650891 0x73427d41f7838e) (w 0x13ee07e8910839b 0x26b22b1c6111249 0x13744f245af8132 0x21a630a88689223)) (q (w 0x136a447c88f10ed 0xcdc16944db8c2a 0x21d645a8874924b 0xb3a45ac33f12e5) (w 0x137c23a4973867e 0xf0e1b183c2937f 0x277a4f2c61909e5 0x13744fa44ed89da))) (q (q (w 0x297626e84bc94b7 0x281a52fc5c90c09 0x187c0014a07865e 0x187e31481d88007) (w 0x762314c62b03b1 0x18bc0ec462b8c5a 0x18b6320837083b3 0x15e21b8c64506e1)) (q (w 0x19b42bc462f8cde 0x190633c865a8af3 0x1972319c6790c65 0x19ec32746458cf6) (w 0x18a633d86288c9f 0x197a316c67b0c59 0x19dc315465b8cee 0x190e33b86428c57)))))) (q (q (q (q (q (w 0x191a1b8c67106e1 0x18f431146478cb2 0x18e631e86388c47 0x5a001c63d0005) (w 0x77c00b41cf839e 0x7560ea801683bf 0x5a0e8c1d1002d 0x1bb400b41dd83ba)) (q (w 0x196639280168c7b 0x5a32ec72d002d 0x1b3400b465f8e52 0x19be39880168cdb) (w 0x7b200bc683002d 0x3c0f640098012 0x4e00981ec801f 0x7320f6c71703d9))) (q (q (w 0x7520e6c4ff06ce 0x1ecc0f641d586de 0xd9e37b863c83db 0x197231ec7b50cb1) (w 0x1edc32f46598f76 0x197e36b866c8cbb 0x5a336c7bd0cdd 0x13a44ed40178d1a)) (q (w 0x13b60ca84ec89d3 0x23b2337c60b14b5 0x182c521467189ca 0x19e616280128cef) (w 0x164a33dc3370e6d 0xe9c458468387e2 0x14b429788b08d9b 0x14be18b889e8a5b)))) (q (q (q (w 0x11ca376c1410611 0x3e44b9471781ee 0x1ca617583488e4b 0x592396c3230c41) (w 0x1cc60a2817d009a 0x3ba3d9c32906b5 0x5940b480d50582 0x2448548ed82f6)) (q (w 0x290e00789db8026 0xd6c17982ed0532 0x52a52dc74b06b2 0x254c2ca4a61800e) (w 0xb545274a638a66 0x26864d0899a949f 0x290a532c2d506b1 0x299e3a582ef05ea))) (q (q (w 0x73a33dc67b0e71 0x15bc3024a698056 0xac4323866894d7 0x14c2536c23d0cd3) (w 0x28a2314c6290cca 0x1644854a29888e 0x29c6046817e94df 0x41c20a805d1215)) (q (w 0x22dc0be817f08fa 0x29d6266894694e7 0xa6414f832713b5 0x276e3a5835d06b2) (w 0x157e2b0855f1161 0xd741ac82470551 0x15864e487528553 0x22c617583170c7d))))) (q (q (q (q (w 0x120a53bc58d06b9 0x168c2f04a798882 0x29f61578a1494f7 0x3ba53fc5b714d5) (w 0x2a060b6816901ae 0x163a541c02d090d 0x1d2c521486790ce 0x112632a84489487)) (q (w 0x13c232aca2f0e9d 0x28be30284bb07f6 0x14c253fca7f0ea5 0x111c517420f841e) (w 0x28be08084828a63 0x290a542c223025d 0x6a43554a878536 0x2a2e38686aa9513))) (q (q (w 0x121423f80dd0899 0x1c3452d873a951b 0x17b411e82b08e1b 0x60c27a4a5b8bd2) (w 0x2a4627c859c951f 0x16942f6830f0e19 0x199c52d4a9389ea 0x1d2420c8a958c86)) (q (w 0x2a3c5494a978e7a 0x1d3c3aa85a5152e 0x246c24a849914fe 0x2a3e3a9849d0d56) (w 0x12ea549c2a306b5 0x296c3338643088a 0x16941fd841b0832 0x1cf43a4875509e2)))) (q (q (q (w 0x2a3c2b08a7f0ea6 0x199e0d48a8a8ac3 0x1d5252dc1cd0b39 0x16422b0c5610992) (w 0x121253fc593076a 0x15843a84a8b8202 0x2a3e15185948ac3 0x19942e7820f0ba5)) (q (w 0xc9c521420f8c5a 0x2a5e193800e8ccb 0x28ec083810313f1 0x15862b0874493f3) (w 0xd7a51dc00106c1 0x644423435f8546 0x18d40fb4a99883a 0x149c1d785208c6b))) (q (q (w 0x2a7620e84f69537 0x121254fc2d50691 0xc142f64aa18732 0x165a182c59f097a) (w 0xeac5464aa38aba 0xe3c5464aa586f6 0x11042cf438f86f6 0x15862b08746954f)) (q (w 0x2692554c1330611 0xa8c1ae4aab86f6 0x1a1435582f7155b 0x68c0d0819d0e76) (w 0x28245314aaf8306 0x18ac31b822a94c7 0x2ac60838aa08c6f 0x1a12559c41d09e9)))))))) (q (q (q (q (q (q (q (w 0x1aac0438ab5834e 0x5ec448817d13f2 0x22460c187430dde 0x27fe3a685bf13fd) (w 0x181455bc5c30e6d 0xcc0ff4ab98ea2 0x242a55dc5210a3e 0x2af650b8483020a)) (q (w 0x10f2417c45d105d 0x16442c78219150e 0x2afe29e8382950f 0x2b0625284a10705) (w 0x147a561c05b0465 0x122c2784ac58a72 0xeb45194ac7899e 0x12ac1c14ac98a3e))) (q (q (w 0xbdc1ae4acb895a 0x2b3e23489a4959b 0x20c2568c533146e 0x2692418c46507d6) (w 0x163a569c37b0a7a 0x8645214ad58aca 0x2b6617b85e295af 0x2b6e1bd83b51349)) (q (w 0x290a2cdc5a90b35 0x16c454382f90ace 0x28dc56989a50bc6 0x15bc3a6874f0a66) (w 0x16a61fc874b0ae6 0x1d3c1bf85331349 0x15cc2b785a90e9a 0x1aac2b086050e96)))) (q (q (q (w 0x1d5426485310922 0x1d1c3a887450b82 0x2b7616185b48b53 0x15242b38a311485) (w 0x178c2d8837f150e 0x1d2c2998a37134a 0x1d3c2b78ab8950f 0x16a43a1838f150e)) (q (w 0x1d444ff856107f2 0x2a1e544873a8b53 0x2a262a181e30b69 0x2a3a55bcab70ea1) (w 0x69c39d8685086e 0x12a4355866f0352 0x1d3c3a185331582 0x1d2c39f8a6b0a62))) (q (q (w 0x16a424487510ac2 0x195256fc7450992 0x1d1426484890a66 0x279232ac5a90ac2) (w 0x2a3c39d81a90912 0x1d3c34284a90d56 0x13c420b841d083e 0x2b7c2e087430caa)) (q (w 0x12243a887450992 0x1bba2b0c5610b52 0x15843aa45a98282 0x16fc51445618e8e) (w 0x1d442b089fe8cab 0x27fe18b8a628ac3 0x1992423c489108d 0xbc454346658652))))) (q (q (q (q (w 0x2b5a514ca4314ce 0x299e2c785950ace 0xe4c1e58a1d081d 0x16fc3a1874d1582) (w 0x1d443a5873f0b82 0x2a1e2b087410912 0x1aac20881911449 0x1cfc56084a90796)) (q (w 0x2a1c3024a258e96 0x8fc02b8232950f 0x20d42b285930ab6 0xf2c459841109fa) (w 0x1cfc5608a1d15af 0x15843a084890e96 0x6bc0be4a87950e 0x1bbc3678adf812a))) (q (q (w 0x12f409981410272 0x2b8639c84470e82 0x276c1c183cd073d 0x1b3c3a784ab0a66) (w 0x68421586ab0e76 0x2b8434281a70356 0xee42ed874b0e7e 0x1d0c279818309e2)) (q (w 0x2a1c50e84890e82 0x1d143a884890ac2 0x289455a45db8e8e 0x12a435584890cde) (w 0x15843a08489143a 0x28962b2838293b7 0x1d3c25684ab0b1e 0x1cfc0d3842b0d56)))) (q (q (q (w 0x2b8434244ad8e96 0x122427984f1095a 0x15844ed8743143a 0x12b63a287510912) (w 0x5fa3a7c3930a3d 0x1a144f9809513f2 0x6440d386ef1122 0x2540be48918306)) (q (w 0x27ce223847093b7 0x1d543a385db0959 0x176e2368890895b 0x26e2448c6ab09e6) (w 0xbdc1ac85e1061e 0x176c33386ab0e76 0x15843a0866f0306 0x110455e86ee9373))) (q (q (w 0x27e648884bb0282 0x16641e3804b0619 0xf5c4458a950c9a 0x2a1e0a084e9097a) (w 0x2a1c3778105116d 0x15843a0873d0e92 0x12f445b85a8950f 0x2a1c24184410896)) (q (w 0x114420884f5074e 0x1d04207838b0706 0x16a639f874b0ac2 0x1cec36786650e19) (w 0x176c3338aaf0d56 0x15b429f85a90306 0x1d04459874d106a 0x17822d4c7390ac2)))))) (q (q (q (q (q (w 0xf444fc46658b62 0x1d4439c85a90782 0x15843a08ad70eaa 0xe5442984848b53) (w 0x26e42d486048ccf 0x299c41a45a98eaa 0x16c42308a510c0a 0x16a42ee85e3134a)) (q (w 0x16a62b087410e96 0x1c363558ad90e75 0xe0a3a6c08b0829 0x22c485485388c2) (w 0x28b420a48b78122 0x28dc490890b916e 0x110454684610896 0x1cea4dcca510726))) (q (q (w 0x176c0d586ab159a 0x1a142c68a090306 0x27e62b08741086a 0x28242ed81ab0e19) (w 0x20d421a868513f2 0x1d0455b85a91372 0x2ae425687470ac2 0x222c32683c68b53)) (q (w 0x3c40b88a108c9b 0x4cc207838508ee 0x1b434241718306 0x3b439d81630356) (w 0x270c36782f71452 0x168c18781510bc2 0x2b6c2f485ef0706 0x4cc3a5873f0eaa)))) (q (q (q (w 0xf040b846cf8306 0x1d0427a84bb097a 0x166c3214171888e 0x196c2bc81cd084e) (w 0x1241e386510c9e 0x1d2425d84bd07ae 0x111c2b081710e7a 0x1b3a0b8c7550a1e)) (q (w 0x12432683d507b6 0x124425d84bd0d56 0x2b1c27a84f1091a 0x1d1c39e87490eaa) (w 0x5c420b8751088e 0x16a43a186050ea2 0x1d1c2568561156e 0x2b4c516839e8093))) (q (q (w 0x15843a0874b0e7e 0x181441a8751088e 0xbdc53b41718e86 0x6ac355873b15b2) (w 0x1a1427a8183034e 0x20d40b88417086a 0x2adc2d486050092 0x1d1c25685610e82)) (q (w 0x5c624887168093 0x13d2024c0490e89 0x29bc20943db8342 0x12b61c988b30cce) (w 0xf2c2cdc8451121 0x1d043a5873f1166 0x103a2d4c4890ac2 0x1d0c244864f90b6))))) (q (q (q (q (w 0x16a43a18447145a 0x1243a985b70e8e 0x196e3a885610e82 0xe4c25680dd0909) (w 0x28b432744ad94a2 0x12b43a1891b088e 0x1d4c2db87470cb6 0x1d442b087410092)) (q (w 0x193e20b8a1a895b 0x2a34490844b1215 0x1d1452883930882 0x196c48d84f08cb7) (w 0x1d0425684170c9e 0x1d1402487470ac2 0x193e4e48750895b 0x1d4c2db84ad147d))) (q (q (w 0x16a2256c7510092 0xc122d4c489143a 0x16dc39c87550b4a 0x16a45288441060b) (w 0x1d443a285610e82 0x1cfc56b859a8b53 0x193c50e84890e96 0x15843a087530912)) (q (w 0xdec1c58a8c8b37 0x16943a589a08c9f 0x196e3a887530eaa 0x1bbc27d8a73145d) (w 0x60c2ed81950d56 0x10b434283831412 0x1d2c39f865b086a 0x193c2cd85610e82)))) (q (q (q (w 0x1d043a985a90b36 0x111c18245618ac2 0x1d1425685610e86 0x1d4402487530e8e) (w 0xc161bd84d68093 0x9ee13d82810c41 0x1694278857d0bd1 0x135e1e08410895b)) (q (w 0x158632386730b59 0x26522cdc2f713b1 0x11642b045a987ca 0xf4420842b98572) (w 0x17bc15c85e88b5b 0x176e1e5883e8573 0x14cc45983e70b1d 0xf2c207465b885a))) (q (q (w 0x1a16216895a8ce7 0x1652367c3791479 0x1740be46ef8432 0xd6a38bc4150e1b) (w 0x14dc4e947398362 0x1cf6299874e8e77 0x105239fc0b7007d 0x11742264741872e)) (q (w 0x121406e8a508e93 0x36c4f1474b8726 0xee4428475381c2 0xbe42f1483f8a3e) (w 0xe34562485b8a76 0x242e10881fe9123 0x103a48dc3ed0705 0x13243a2495b87ce))))))) (q (q (q (q (q (q (w 0x1263a380490eaa 0x2a2a4cac44708e5 0x50c0bc49a1908a 0x270e19381629373) (w 0x1d524fcc5c113e5 0x12fa3aac7470c16 0x4e43384a098996 0x286e22384ba9423)) (q (w 0x163a024c7550091 0x24923aac38307e2 0x14cc28f4a1d855e 0x28b617a85e29453) (w 0x17841ac846915b9 0x28fe23385b4947b 0xb0c2ef4a678bbe 0x29ce26985ec94df))) (q (q (w 0x151a53bc09502fd 0x1d2543c3b9043a 0x29ec2f64a8b87d2 0xbc06e81ce952b) (w 0x2ad62bb875e955f 0x1c3a55bc4c913c9 0x2af602a8ab98286 0x226a4f2c4d313c9)) (q (w 0x1dc2562c56f0ae2 0x4043564ad785d6 0x2b8e26584f495c3 0x1d92572c05b03a1) (w 0x12743374ae789ee 0x232424e8ae095d3 0xa441354ae18ee2 0x2bb6209875e95d7)))) (q (q (q (w 0xe54242845d10ad 0x51455c4aef933a 0x124426f84f69573 0x254e4a9826895e3) (w 0xe09d813d0005 0x2bce13882730c3d 0x9c6138827303b1 0x1c3a420c3cb1081)) (q (w 0x2bd63b48013001e 0x2b162b78ac515d9 0x13c4576c41f0d0d 0x17cc2448917052a) (w 0x1d942bb87370bfe 0x277a57bc56f0eda 0xa543ac86870352 0x1ab43b289170526))) (q (q (w 0x12243b4875d1596 0x1db41bc85ff0be6 0x2be62bb87370ade 0x17cc26884cf041d) (w 0x1d942b785730bf2 0xe8424487670eb6 0x2be43b885a515ee 0x1d8a107c76f0ee6)) (q (w 0x1d6e3b983a18992 0x25c343842b09e1 0x17fc2f985710e6e 0xac130890a95ef) (w 0x165457b876c84c3 0x1dac292875f04c2 0x1d7c1d984890826 0xeb41dc875b041e))))) (q (q (q (q (w 0x1bc450686869217 0x1d7442b889b012e 0x17fc2f984890ed2 0x83c3af83ad06f6) (w 0x242c2ba87370eb6 0x132c52e420f8eca 0x28360048af49217 0x164c1ae824f05e6)) (q (w 0x1b44151835b064e 0x62c35686870eb2 0x1da40c88195032e 0x2b545604af58306) (w 0x14c43b587610a66 0x12243b4875d0ae6 0x17fc2fc86010be6 0x16942f989fa95ab))) (q (q (w 0x15743b9876513f7 0x16944334af78ede 0x17cc244886795ee 0x2bde3b9876f0bf2) (w 0x132456a86730ebd 0x2bdc3b88ac10eca 0x1dcc3b787690eba 0x1bc42ba889a95ab)) (q (w 0x13cc2998af50ed6 0x103c209854f0b1e 0x17cc26485310ebe 0x1dcc2ff85f90c02) (w 0x2bd62b9875e8a9f 0x1dbc244854f0ec9 0x1dc22a7cad50ec2 0x12243b9854f10ce)))) (q (q (q (w 0x1d8c3b785f90be6 0x1d940ca89f48a9f 0x1d8c04b86f10d0e 0x1d7c2098ac50ee6) (w 0x1db42b8856f0e6e 0x17fc2f984890a9e 0x219e27c899e8a9f 0x282a4cfc08f04d5)) (q (w 0x105c4fac5ff0be6 0x17cc2448864958b 0x2b9a432c7710bf2 0x1694432835d0306) (w 0x17fc2f984890ee2 0x13242984865882e 0x1d7442287650ec2 0x18042f984890ed2))) (q (q (w 0x2192298c5ff0bf2 0x1cdc2b7876d0526 0x273c45848658aee 0x18043b888650eb2) (w 0xa5413448658d5a 0x273e42c87589163 0x1dca56ac55904d1 0x17cc2448a0b9416)) (q (w 0x282a573c4170bfe 0x153a505c5ff0be6 0x1cda2a7c76515ce 0x153c3b14ae78ae2) (w 0x2bde14482688a9f 0x121c08381050e1d 0x2bee04e841495f3 0x2bf64bc820104d9)))))) (q (q (q (q (q (w 0x153c1c2848913e5 0x1d8257fc5ff0bf2 0x12243b5839313e6 0x153c1c285ff0bf2) (w 0x27ea4f9c7630ede 0x83c3b4899b0aba 0x1d845608ac50ee2 0x12243b4875d15fe)) (q (w 0x15b43b6850f0ede 0x1dcc3b1876513e6 0x156c12f859293f7 0xf2c21685650822) (w 0x13f43b6873713f6 0x27cc287856d0aea 0x27ee019826c93e7 0x10dc14989cf0d0d))) (q (q (w 0x15945298591082e 0x1cdc2ff85f30912 0x1dac29987650aee 0x1d7c2b7876d0ae6) (w 0xa5413549cf93e6 0x9b257fc43d158b 0xcc57f8a530a9a 0x2b041cd8a33005a)) (q (w 0x1da43ae8533139e 0x15cc3b5854f041e 0x15dc39b856f0eda 0x21624e7c9f30ebe) (w 0xa543ac8687083e 0x12242ca88598526 0x15bc3b685ff0be6 0x27cc3af85770e6e)))) (q (q (q (w 0x2c060fd852095ff 0x1dbc3b1853110c9 0x1d7c3b989cf0eae 0x1dba298caff13e6) (w 0x26143ab884510ca 0x1cdc2a7826b011e 0x1da43b989cf0aee 0x10f44f9875f0eba)) (q (w 0x15dc39b820f10b2 0x146c24485f30bfe 0x15cc3b585310a9e 0x27cc3af856f0eda) (w 0x99c2a88592841f 0x14c442c851b041e 0x153c2ff85f30912 0x15bc3b685730ed6))) (q (q (w 0x27cc3af85770e6e 0x1db42b28592841f 0x17fc2f988590ade 0x15bc3b685770e6e) (w 0x105c50587628a63 0x27cc3af820f0a62 0x104a107c7650912 0xdec2594531814a)) (q (w 0x1da450644b18962 0x153e179835c8967 0xbb41ac4859853a 0xa5c3d94865864e) (w 0x27ce19c8604939f 0x2752505c32706b1 0x275606480cb0436 0x283619483270965))))) (q (q (q (q (w 0x2bfe0b480d702d9 0x33c11183bd13c1 0x2c1610b82009607 0x2c1e048808b0e1d) (w 0x99a584c1b706b9 0x107c3b24b0b83f6 0xfc44cd4b0d8d0e 0x226c0498aec961f)) (q (w 0x17044ca4aed8e6e 0x59c1268074932b 0x10843434b1182ca 0x279c3874b138eda) (w 0xbcc2594b1581b6 0x6843654b1785da 0xe5404884129633 0x2b3e56785dc9637))) (q (q (w 0x26964d28a891355 0x1212544c431081d 0x244a58ec47f155e 0x161a58fc1e10512) (w 0x29449c48399072 0xb7435d4b2190ee 0x17d416e83489647 0x1212592c3150c06)) (q (w 0xe544ce8b278e92 0x2cae08387229653 0x2cb643b810710dd 0x26bc4bc83930401) (w 0x2cbe02e805b0b5e 0x6044378939000a 0x2bf2598cb2110ee 0x24e43d881cf0ea6)))) (q (q (q (w 0x21dc598818110de 0x20bc2424b339642 0x26744d7882f8826 0x24dc45f499d872a) (w 0x4cc3bf86df0c06 0x73c59982270286 0x1ec459887f7133a 0x24e459088770302)) (q (w 0xd4c33c493790de 0x168c3cb828b06a2 0x8fc45f89610a5e 0x9b406f80d704de) (w 0x267449b872304d6 0x6040bf81831662 0x2c843fb88770bea 0x19e6437877f1272))) (q (q (w 0x150c3fd85e31071 0x714145829306a6 0x9bc08085ff0bea 0x26bc23d838b0726) (w 0x17c4cb80c5082e 0x9b402d817d04d6 0x2cb443781050e46 0x2c8443b89390cf2)) (q (w 0x24de52c89909073 0x5f40c188390362 0x9ac136826f00b6 0x40435d86030bea) (w 0x21dc08287230eca 0x2c8433c8b2d10de 0x258615787fc9073 0x17ec0788b21924a))))))))) (q (q (q (q (q (q (q (q (w 0x1d943bf883903de 0x2cbc0be46798cf2 0xeb61d682b29073 0x14ba596c4870906) (w 0x16942b14b2f8506 0x7440e7826c9663 0xda41b589ae9667 0x294083899c966b)) (q (w 0x25764ae87f0933b 0x1c843a9855915f9 0x2674052818100ba 0x13743f584df0faa) (w 0x2cde43b89390cf2 0x2bf4113895d0ec5 0x26bc1c9877d0266 0x6043f5899d166e))) (q (q (w 0x1f5443b8939014a 0x257633c84df09ba 0x2bf20e2c2930389 0x104c208839300be) (w 0xafc2c685dc966f 0x86417f82fb0556 0x296217fc0c506a6 0x40435c86030bea)) (q (w 0x1f544ae88770ec6 0x2ce633c84df09ba 0x1fcc172849d130d 0xa4c3f785430bc6) (w 0xbfc59c89910516 0x17c4d7838b08f6 0x1ae44c08afd045a 0x9bc0c187630202)))) (q (q (q (w 0x25740828721166e 0x137c3ea87eb133a 0x137443b8939014a 0x246455242ff8cf2) (w 0x2cdc0628293087e 0xe4c4d783cd014a 0x2574082872105fe 0x1fac26f87d5133a)) (q (w 0x24e443b867909ba 0x180c2fa826f126e 0x25743b181010d72 0x19e426e84df0faa) (w 0x1fc217fc18310ee 0x9ac3be81ef1182 0x2942fd860305fe 0x13744ae876301e2))) (q (q (w 0x20e443b89390cf2 0x26744ae81050e42 0x24e405287eb0faa 0x21dc33c84df09ba) (w 0xe2e04d871685ff 0xf3608381050e41 0x5fc0bd875310a9 0xe4c43b838b079a)) (q (w 0x7fa33cc86f1272 0x1c5e28f8527042e 0x5e407081450e41 0x1b7404a8101145e) (w 0x6a40d186930d72 0x38442a48398356 0x12a40bf8483126f 0x1ae43f98101111e))))) (q (q (q (q (w 0x21bc43b82dd05be 0x1df459286dc911f 0x4041e686b9028a 0xd0c43a817f02fa) (w 0x1a4c23d8a7690eb 0xe5443a81ab1072 0x21d40d486b89073 0x24dc24348758202)) (q (w 0x20e443a817f02f6 0x21bc49c8877111e 0x180c4a148398fce 0x1fc243ac7450bfe) (w 0xb54166888f855e 0x180c03c88b910ea 0xbfc3a281f50bf6 0x20e44c886791302))) (q (q (w 0x223c49248398ec6 0x20e40bf80f10efa 0x19e44c0876303ea 0xbfc43b85fb0e8a) (w 0x1dfc2fd8b208cf3 0x1d1c0fa867909ba 0x20e617f867909ba 0x20a429485950ff5)) (q (w 0x180c12e851504de 0xbfc3a385fb0bfe 0x38424383850816 0x5ec03c8855012a) (w 0x2584184482982fe 0x3c441448758c06 0x21bc49c81f51072 0xbfc33c84dd0e8e)))) (q (q (q (w 0x1d4c0bd482990ee 0x41c0bf4839820a 0x20e442a8723111f 0x24e443b83930716) (w 0x215633c84dd10de 0x1d9249bc3850a29 0x137442a89811052 0x4140bd46798cf2)) (q (w 0x1adc08286a89053 0x250e1c9852690ab 0x22fa4aec3930e2d 0x1d8c30182af141e) (w 0x1df40a286dd0266 0x1fc443b88d909ba 0x29f43fe496189ba 0x21d43b249878c06))) (q (q (w 0x1b7c09988bf063a 0x236443b877f028a 0x261c3f3487592c2 0x258636f87651002) (w 0x22fc18e89270fe1 0x1d8c26e81330c06 0x50c4b084dd0dba 0x21d643b88751172)) (q (w 0x21d446e814915dd 0x5ce33c887702e6 0x21d60b9818110ed 0x1d8a45cc3eb087d) (w 0x137434948bf89ba 0x137435c49278d2a 0x13743a249618d76 0x1d3c40147458e8e)))))) (q (q (q (q (q (w 0x1d923a3c5070a12 0xbfc3a248bf917e 0x263c41789e28e8b 0x13743f7482f8726) (w 0x13743f949878ff6 0x7d428a48bb9176 0x17fc1c283931302 0x14a43a288bf0bf6)) (q (w 0x283e1e884149323 0x41c08288d91322 0x21da4c8c87710ea 0xb5417285e31176) (w 0x29f61c985249177 0x1d140f781f51302 0x180c4c888bb05a2 0x3c40b988bf0bf6))) (q (q (w 0x21d4083810112c2 0x11ec507417390ee 0x41c08288d902e6 0x12120b9c87710ea) (w 0x24e243ac3b9075e 0xb41d6417382e6 0x164a1d6c4870906 0x9e44c3842d12b6)) (q (w 0xe0a45dc74504de 0x9e445d8987122e 0x1d140a488dd04de 0x117449c8095124e) (w 0x5cc0ba8485090e 0x9740a4c67910ee 0x17fc30188bf03ea 0x26040b9874500f2)))) (q (q (q (w 0x261c4d485949177 0x7d412e826f04f2 0x1e42fd85ff0c06 0x24e404a89270e8a) (w 0x260445f887702e6 0x24e445d840b070a 0x161c4c345fb82e6 0x19cc0a48417085a)) (q (w 0x117429488750706 0x278c2928747090a 0x17d42fd850f0726 0x19e40ba88dd0bfe) (w 0x17d643b81731272 0x97449c83930291 0x7bc03c85ff0c06 0x80c0b987450bea))) (q (q (w 0x21dc05085f505fe 0x42a0a4c1731272 0x135a0b9c005001a 0x14cc2904203882e) (w 0x5260a4886e84bb 0xd2a17fc0a11245 0x245c51245f584ea 0x19e61d788f88bf7)) (q (w 0x163a3a2c14502f9 0x19bc3e2486f8a7a 0x19bc3ca48758fa6 0x22ee30a8a9c90ef) (w 0x1e5c37a81950d15 0x5c62e48170917f 0x23663b185c90fa9 0x161420e82770f21))))) (q (q (q (q (w 0x180c50449278b06 0x1a7414887a09273 0x3c004865892b7 0xa1400449619016) (w 0x74413349818516 0x73c0f6800f0012 0x22aa4c3c00f0012 0x26463c1800f0012)) (q (w 0x5fa4d4c3371155 0x1c3a504c0ff013e 0xcdc3b149a99352 0x22943784a0f8efa) (w 0x289619e8a48914b 0x28943ab83390e6d 0x1dbc2d28a749493 0x1dc436887730bee))) (q (q (w 0xd6c19482f70eae 0x261e0f6898694eb 0x9a4133805514d1 0x2a762238a5c94d3) (w 0x2c8619f833b0ead 0x6d458b8a75141d 0xf6a53acb21114a 0x24c3bc8689083e)) (q (w 0x180c2fb8269014a 0x1b4c2698b21114a 0x6d41ad83290482 0x26421edcb21114a) (w 0x1e341ed8b258026 0x29d419b87830efe 0xf6e17982ed1492 0xce458b82850e6d)))) (q (q (q (w 0xf6e1ed8713066e 0x261a389cb211149 0x111c2cf49878026 0x2cde22f844c94eb) (w 0x1c04004800f06cd 0x1c5259cc7010026 0x1e6c004800f0026 0x26404f87149677)) (q (w 0x2cfe20f84f4967b 0x1dd254dca9b0735 0xf6c5a0c759066e 0x864109826687b7) (w 0x2d160d98a709687 0xf6a5a3c09f0301 0x10ac3e643db90da 0x132c3754b49883e))) (q (q (w 0x12743514b4b8992 0x127435c4b4d8dd2 0x17dc4ef4b4f8fe6 0x4e448549df8c06) (w 0x2d4e4368b4096a3 0x2d5604f80991351 0x2d4c0bf835304d5 0xcdc2594b5796aa)) (q (w 0x41c5ab49919322 0xa14132822d1352 0xbbc17a8b551322 0x132c3694b5796a6) (w 0xcdc3c14b598efe 0x99a5adc0130966 0x2d6c1428b5d845e 0x2d4c17782f516ae))))))) (q (q (q (q (q (q (w 0x120c24489de96af 0x4e426584bc93bf 0x1d944ef8441141e 0x180c0c181b10da2) (w 0xcdc44d810516a6 0x6644ef876496bf 0x5ec55e80e10da2 0x24c44d868716be)) (q (w 0x94c003810504d2 0x2d541344b5f866e 0xf6c3568b5f96be 0xbd419b84b3050a) (w 0x6025b0cb5305de 0x2d8e0e8802f0296 0xcdc259822f16c1 0x2d865a982ef05ea))) (q (q (w 0x2d965ad822f04d1 0x2644134822d16c5 0x6c417a82ef16ca 0x2d4c1a98b570eee) (w 0x2b8c5074b6396c2 0x2d8c0528779083e 0x6dc36986890efe 0x180c2fb81830362)) (q (w 0x1dfa5b1cb6116a6 0x1b4c070819913be 0x4145ad832902f6 0x2d541ad87790d12) (w 0x2d4c13080a50126 0x26a414288c284c3 0x5fc082802f1322 0x2d843578b6304c2)))) (q (q (q (w 0xbbc17a83db16ae 0x21a2130ca4916a6 0x1dc43018765093a 0xa4c14886870eda) (w 0x41c4d4805b04d2 0x2d4c0bf817d020a 0x1cdc13083db0d5a 0x2be2461c3370672)) (q (w 0xa4c3b6842114ae 0x180c30082bb06b6 0x226c04c807916a6 0x2274082817b01c2) (w 0x230c0498687013e 0x277e19b83390e6e 0xc04145832d06b5 0x4140bd8abd13be))) (q (q (w 0x2d4c461809f113a 0x1cdc13083db0606 0x283a44ec3370672 0x6c436885f713e2) (w 0x60c5a98765093a 0x1ab41308771113a 0x2276301833707b6 0x99c04f82130401)) (q (w 0x2cc43c448c384d2 0x9843c587570f1a 0x9861ed889d0d5e 0x1dfa414c1431051) (w 0x5a130c89d04c2 0x227604f80930132 0x2d2c36e84d30fe9 0x260e4c187ce93bf))))) (q (q (q (q (w 0x295e35085a50d39 0x31c06683ef00ed 0x2be62158a38957b 0x58c0b383f300e9) (w 0x2d5e017817e9697 0x24725b0c0f7137d 0xbd41ae491d93be 0x2d960fe826a96c7)) (q (w 0xd9a5b3c1f9133d 0x9aa5b4c08f0112 0x156a5b5c029005e 0xf743664b6d89fa) (w 0x160c11d820b056e 0x18242c285eb0bd2 0xade26485ec8477 0x10f22c1c5710b0d))) (q (q (w 0xf4095458586fe 0x2dbe27389c88d9b 0x16825b8c5c30de1 0x10e41c14b73888e) (w 0x2ade0a48ab696eb 0x1bf22a3c3b90a8d 0x278c3814b778992 0x2de638288d30ada)) (q (w 0x18125bdc53b0a41 0x182c15b4b7d8ae2 0x20043088826856f 0x229c3cb48f191e2) (w 0xf6c09648a7937a 0x87412384b2937b 0x178c1ac835d0586 0x12443b082610bc2)))) (q (q (q (w 0x2dfe38984890eca 0x9bc14989690ed9 0x25a60db86870eca 0x9842f082c30659) (w 0x2e0619b87130ec2 0x2d7a5c1c0331639 0x25a41ab8b810482 0x1d8413085e30a52)) (q (w 0x2dfc0d887650922 0x1d6430085f70912 0x1c4c19c8737065e 0x12743b24969866e) (w 0xcdc35689690ee2 0x123c24986ba92d3 0x1b1c24887fe8927 0x127435b44938926))) (q (q (w 0x12743524b5f8fae 0x150c2c6826896ff 0x2d7c3f143b5876a 0x12443e145438926) (w 0x12443fe4b5f8d6a 0x15c1334b818d8a 0x26f42f08ae0970b 0x1d9425982c10586)) (q (w 0xa1414583590912 0x2d4c1ed81b506ba 0x25a419b83390e6e 0x25a419d88a492d3) (w 0xca41938b388677 0x26f65c2826a92d3 0x2e1617a82ef1671 0x178c2ef84670bf5)))))) (q (q (q (q (q (w 0x87410b826a8bf7 0x194e31c8652842f 0x1bfa5c3c3b1007d 0x64e0c986810356) (w 0x2e2614f82990965 0x1d7a4f8c18b13e1 0x12ca5c5c76d083a 0xc225c6c297053a)) (q (w 0x4c25c7c31d026a 0x168c1624b9181d6 0xc242f680e3055a 0xd2a071c31d02aa) (w 0x2e420aac3150346 0x1c3a156cacb05e2 0x2aba5c9c0fb01fe 0x38459b4aaf86da))) (q (q (w 0x14e0298a8a966f 0x22da520c5091481 0x64c45f48b7812e 0x21960dd88648327) (w 0x16a245fc1bf10b1 0x183429745a986d6 0x10c6218886e9517 0x2652437c6071291)) (q (w 0x3fc5a2494989ca 0x2d565aa8712968b 0x26425cac22f15ed 0x137c563499196b6) (w 0x2a961d98aa4958f 0x2b4a273c4e70ca9 0x1854559465586fa 0x21ae005886a9567)))) (q (q (q (w 0x1122503c60b140d 0x14142b0444986ca 0x19361b1864c8ac3 0x2792569c617165d) (w 0x17244ac49e58346 0xab60f582ac92b3 0x29aa597c6071391 0x18342f64a6b8c2a)) (q (w 0x157e281855e96b7 0x1302394c6110e51 0x137427a4b9789ca 0x29ce3058a729733) (w 0x2962493c615124d 0x2c5774b9b8662 0x2e76197860495df 0x11c2296c5010a59))) (q (q (w 0x184427b447189d6 0x2e86199885c973f 0x27fa256c5ff0959 0x1374279432f865e) (w 0x2b1e3058ac693ff 0x27e20b8c4df02e1 0x129432749f989ca 0x2ace2708ab28c9f)) (q (w 0x2c7a45dc4e11175 0x13845354b1f83d2 0x14be30c852e89c3 0x249a394c1a90e51) (w 0x18345ce49278ae2 0x13962728a1a94d7 0x12b230bc6171741 0x186419744ad8be6))))) (q (q (q (q (w 0x286e30c8a62865f 0x298e400818b0dd5 0x2a0a592c7831649 0x13344374a838052) (w 0x1d943ad84f0973b 0xcdc19d86030bee 0x2e864bb89908677 0xc9c07481431695)) (q (w 0x4e454e4b4b801a 0x145304a9d8996 0x2e8e2ac826c94c3 0x2c4a5d2c4170822) (w 0x1d92589c2910526 0x2c4c1354ba7883a 0x1cdc5a98ba50ebe 0x2e9619d83370672))) (q (q (w 0x2e9e19b8ba70675 0x26444d881b71619 0x16541348245042e 0x2c4c5d3876d0b26) (w 0x1c4c19c873716a6 0x91619d8417066e 0x2c36019851b1609 0x6dc343842b0ec9)) (q (w 0x26c41098ba09627 0x1db4589835d06b6 0x104c5868b530b2a 0xcec20b83390e6e) (w 0x1c4c19b82450ebe 0x2c540be4ba1974a 0xa4c3b68b1302fe 0x1d7c20980331742)))) (q (q (q (w 0x1c4c5a98ba5048a 0x105c19b83390e6e 0x2bb43b242458676 0xce4389833b048a) (w 0x107c3504245866e 0x107c36c43378fa6 0x17dc27843398cfe 0x142c2c8433b8c06)) (q (w 0xe1c238450b8a12 0x180e159848488e3 0x2bb620883c1172d 0x29a2589c19d0da9) (w 0x2643a24b1580b6 0x2e96126835a9743 0x2e9e18e85a514e5 0x1f1a5d4c1b11415))) (q (q (w 0x2e5a5d5c6950842 0x2741b34b97888e 0x28c4a54bad8146 0x2ec6075816c975f) (w 0x3c5d9c0131665 0xa1414581ed1302 0x3c009866c9303 0x149a5dac80f0012)) (q (w 0xf4430e4a9b9536 0x13243d2461d800a 0x26fe1c289be976f 0x2ee63f085a50fc9) (w 0x23925ddc0db0211 0x16944094bbd861e 0x2582407c80f1016 0x4c33688a90b4a)))))))) (q (q (q (q (q (q (q (w 0x203e4078009001e 0x24007801303a9 0x4c0e748138a0e 0x2f0623085b4977f) (w 0x2f0e34e84210f9d 0x1b9c5e2c4cd0fe1 0x2f262d28770978f 0x1d02234c4691349)) (q (w 0x134c55947418146 0x2f2e0de835a934b 0x2c2a5e6c86f0e11 0x28fc2f14bcf8516) (w 0x2f4617a853b0bbe 0x204a5e9c2f50bbd 0x2f4e2ef8bd305de 0x21ba5eac2450d5d))) (q (q (w 0x41c42a4bd7861e 0x15bc473485588da 0x4c35448e78ae2 0x1afc00486bf001e) (w 0x4c00481d097b3 0x3c004871897b7 0xc2a5eec7c90026 0x19ec0244bdf848a)) (q (w 0x2f8609a86dc8cf7 0x24925f1c5331575 0xcf43ab4be581ee 0x5045f04be7848a) (w 0xa4c285898697c3 0x12444a44a439486 0x25c25f5c0f717d3 0x1f8435b87610b86)))) (q (q (q (w 0x2fbe2e3881697db 0x2fc607c80f30d6d 0x2fce15785c3059d 0x1c8a5fac6110c09) (w 0x2fde00780130012 0x2fe632f81a1002d 0x2fee0d0819d0cf9 0x5b40b3804f00e9)) (q (w 0x9142e1896697fb 0x259e122896697ff 0x2e0e002800b1705 0x300609c81410d95) (w 0x2fc435680f50ec1 0x6340c8869497e3 0x301600780169807 0x13c25fbc7f717ed))) (q (q (w 0x127430884f18292 0x4c004863c980f 0x2582604c803001e 0x52430249618026) (w 0x303621a85949817 0xc22607c1b706b5 0x63c1a44c11848a 0x14ec5164c1385ba)) (q (w 0x15dc0428340982b 0x119e23385b28683 0x59c0b1806f09a9 0x305e2ba86048b67) (w 0x1f824d3c447134d 0xfa60cc5c30b92 0x35c09583b70172 0x2e607d817f02f6))))) (q (q (q (q (w 0x306e28685090bb9 0xd6a153c219054d 0x24c4584c1d8522 0x307e14b835a9163) (w 0x30861c385730809 0x2262396c31f0e59 0x133c3244c23828a 0x13243ea4c2589a2)) (q (w 0x96e114825a984f 0x7da51ac1fd1469 0xb64310401d803a 0x19c0b141f785c6) (w 0x30a60a188d685b3 0x30ae3f08bb9125d 0x5f2491c0911245 0x8c41344c2d8126))) (q (q (w 0x30c604e8268985f 0x26d2619c2111575 0x4f430d49b5828a 0x30d61378a8a827b) (w 0x1f8261bc5330bbd 0x231c31f494d929a 0x65c18b82450fc6 0x7ec5bd4c398f26)) (q (w 0x30ee122834896f7 0x1f5261ec3170c1a 0x91460546ed8dda 0xd22620c60d187f) (w 0xb1c1844c438c1a 0x1bb612286ec858f 0x1f8415786fb062e 0x31163b087930ef6)))) (q (q (q (w 0x4cc4dd81ad1129 0x1b6a184c2450612 0x6940cf86b71852 0x27c04c86911132) (w 0x26e244ac1830126 0xb7c61e4c4781f6 0x1f742b983089893 0x1f7c2b783089897)) (q (w 0x1f542648c4b1436 0x1f5c0a48317048a 0xb7435b814914d6 0x30643c98c3d118e) (w 0xc263b087e1055e 0x60c44a8aa902f9 0x31143f082af0612 0x1d841228793062e))) (q (q (w 0xca438e43098ef6 0xca4179871c912b 0x6ec432835b06ba 0x2aa615e8bfc94d7) (w 0x99a4a8c24512a1 0x2d8c44a4c4583de 0x1932625c35b1362 0xfec1eb8445074e)) (q (w 0x12f427984f50096 0x1f64264830d1222 0x17cc3b082af048a 0x3042626c1410bfe) (w 0xa1438e4c4f855e 0x314653588650516 0x1f5a629c609187d 0x306412281491396)))))) (q (q (q (q (q (w 0x29341344c558ec2 0xc9c44a4a4d848a 0x1f5462687d6912b 0x31363bd87e10df6) (w 0x24cc16682411889 0x31161ad835d05aa 0x313462acc550ef5 0x1b6c62886b6989b)) (q (w 0x1bec3eb818b0322 0x2be2626cc4d0612 0x1f543eb8af98c12 0x1a4414987df0bfe) (w 0x302a628c3090522 0x3c44924c578c12 0x314462b4c5983de 0x91414987df1832))) (q (q (w 0x3146184877b0ec2 0x230a62bc22f0e39 0x315c180824f110e 0x311262bc7df0e3a) (w 0x17e4535c24514d6 0x31163bd87e1055e 0x148c62dc3ab0735 0x88439d85950a9a)) (q (w 0x1f7c62b82131686 0x27c3e1890d0ade 0x17cc59f490d814a 0x29322ffc4d30bfe) (w 0x17fc3e18c57814a 0x1f5c34886db063a 0x17fe15781b70362 0x3114187890d1499)))) (q (q (q (w 0x17fc1ad835d1362 0x1dec3b087e1055e 0x31546288c4d0612 0x1b6c0d087d68bff) (w 0x69c3eb490d90ca 0x311634886b7149b 0x9ac0498a4d0d21 0xd6c1ae88950426)) (q (w 0x1a42526c6b70306 0xcb40cc89770126 0x66635b8a4d0db6 0x6660cc8a6b0ef5) (w 0x1a4438e890d1889 0xc241458291050a 0xabc0cc490d8bfe 0xd6c4d887e11832))) (q (q (w 0x31342ff8183121a 0x6663b0877b0612 0x2f2a184c245171d 0x138c51c45ff8522) (w 0x39c08644e38c16 0x28e630c834a921b 0x552526c02b1609 0x11541e441558c32)) (q (w 0x1156319861e8793 0x1042163c2c70691 0x153a319c8331172 0x28ec1c448b9836a) (w 0x6660cc87e48713 0x28ee12285c7182d 0xcba535c2771515 0x15d43ef87dd184e))))) (q (q (q (q (w 0x30d43f24b8f8ae2 0x2f2e3c986fb032e 0xc5c3068245153d 0x1e4c37d8197153f) (w 0x23bc2fd8886982f 0x1f743d487db0fbe 0x2f2c60b8a3b14d6 0x5243eb81971872)) (q (w 0x1e4c30687430ec2 0x6643bd86fb0fca 0x2d140a18c228f53 0x1b6c35b869115be) (w 0x1f6e0d181a90356 0x9143f283171885 0x311c44c48ef8ef6 0x248c04a841107a2))) (q (q (w 0x1b6c35b8691086a 0x60c0d181a90356 0x1f7c3ee87c311de 0x1d0c2b885750aee) (w 0x21c446386050fae 0x1e4c3068199048a 0x5243d487e50ef6 0x1f0c3ed8b8e8d23)) (q (w 0x1f923edc7430aee 0x294a463c245126a 0x231a477c565086e 0x1f5c34887db1832) (w 0x6643b0877b0292 0x1a463d487930fca 0x1f823c9cb030b2d 0x25323d4c973055e)))) (q (q (q (w 0x1f6e3bd8761048a 0x9642fc89670fc1 0x1d0c3bd87610fb6 0x73461548c78332) (w 0x8a40fb89358cc6 0x1c6c3ec88c70fb6 0x15d42fc877b0ec2 0x8a63f181990e86)) (q (w 0x1adc5f882e50f51 0x1f8c2fc87610376 0x1f6431089348f53 0xc6c2ba85f90e36) (w 0xb323edc7e50632 0x1f8415787db03e2 0x17e43b0877b048a 0x8a43f181990e86))) (q (q (w 0x1b6c3d4830f14ca 0x1bec3f28229063a 0x259a114c77b0d22 0xc1a3d4c2570bf2) (w 0x1f6e1578307848a 0x296a463c2a31819 0x188461b86630b46 0x1adc5f682e105aa)) (q (w 0xc3c18d83190b36 0x1f8415783090db6 0x1c6c3f287610fba 0x1f8415786ed0fb2) (w 0x15c42ba87df0452 0x1d0c3b0877b0bf2 0x8a637d86910332 0x181209dc13b0279))))))) (q (q (q (q (q (q (w 0x1f5c30582291832 0x1f943b082450292 0x4d4627413d8ef6 0xb8618e8c4e8453) (w 0x6c436d831d14e5 0x158c35b459b8fae 0xa404d889901f6 0x259a376c17b02fa)) (q (w 0xc3c12c835905aa 0x1bb40998c4f061a 0x1f5c12285770f86 0x2ee42cd87e1055e) (w 0x21c430287e50fc6 0x6643a18761048a 0x524348813d0ef6 0x166e3f287d70c16))) (q (q (w 0x1c74376c2ef06b1 0x312c14f8299112a 0x1f0e0d889ba8e37 0x26ec38d8b7d0fbd) (w 0x30643e1860b048a 0x1f8462781490fae 0x1f7c2b88c528f87 0xc7436d81b10e36)) (q (w 0x1dec2cd8c190f86 0x1f940cc87430ec2 0x73209ec691027a 0xf242d041998c82) (w 0x190433a81cd0b3a 0x25fa1e4c61f0c42 0x2fc437d43c5878a 0x19d61878c108b37)))) (q (q (q (w 0x127a348c30f189d 0x2afa24fc62d0cae 0x15a62c985950ad2 0x15a432bc43716e9) (w 0x1d0e03680ca8e37 0x10e629a84390b29 0x2f7a29ac52b0b05 0x17ec2c84583862e)) (q (w 0x1f0e16f83488bf7 0x23a23ebc8770f49 0x13cc24787d1083e 0x209c26487f28fb3) (w 0x21de33787628fc7 0x168244ac27512c5 0x3c44a445138a26 0x23a629b8c0c9133))) (q (q (w 0x9c432383df0bdd 0x1094324427185ae 0xd3249ac48d0916 0x25e24a6c2db04fe) (w 0x17243924967813a 0x93c12388868e4b 0x25fe051826c92f3 0x1f64279848f0d3d)) (q (w 0x1ba419c88788fb3 0x209c19b88789377 0x1f663ec89bb09a6 0x1a6a1dec3bd007d) (w 0x21e65a4868f083a 0x15dc4ddc5750f95 0x14ee29d85249477 0x1daa304c6090ff5))))) (q (q (q (q (w 0x26ea532c5c90b8a 0x1f124ddc60513d2 0x13cc27b84c9083e 0x14fc150859493d3) (w 0xa1c1344abf886a 0x255456b86ac9693 0x25544c486b095af 0x2fc407b86a49313)) (q (w 0x3c5ed4b7588da 0xbc42f04b7d83da 0x2ee607c8948971f 0x27e24b7c57512dd) (w 0x202c4b04bcb870a 0x15dc2b887cc92c3 0x1a7c16f868697b7 0x15062a0859497db))) (q (q (w 0x1a4a60bc4c91731 0x10f2611c6a10992 0x2ddc3854c2787d6 0x1bc43e1870896ef) (w 0xc2c12a889e8f87 0x17e453a430b8282 0x1f1409c86d8913f 0x181418b830a94eb)) (q (w 0x141428085ce8617 0x30ae29985e28a0b 0x1f563ea80f90ec5 0x29b249ac6211269) (w 0xf7e2f485ed07be 0x29b61b783690a3d 0xb423a1c29b0e85 0x123c337425784ae)))) (q (q (q (w 0x310e01d80c69873 0x3012622c72d1849 0x1b9a602c0090026 0x1c0a64c4b89a6) (w 0x10d43a14c4d800a 0x31460a087568e87 0xae2629c06f02c9 0xb2c1a04c5589de)) (q (w 0x2c1b487168597 0xa844744c5d86de 0xcd4306830a91d3 0xcd603380c88617) (w 0x1c6262fc5a316b5 0x6ac33f4c6181fe 0x16c45c74c638346 0x3fc046817698cb))) (q (q (w 0x31a6418816498cf 0x1d82635c2c30bc1 0x1d8653287dd0b8e 0x3c00480130cbd) (w 0x27be0a289ee94cb 0x12ae25580ed0259 0x1972636c0ed02d9 0x31be00780090026)) (q (w 0x2dca638c1a30db1 0x23843024c73855e 0x31de0c586d498eb 0x2f2a63cc4cb0da9) (w 0x93c2c84c7b8912 0x31fe1e0891098fb 0x2df2640c1b506b1 0x170c32c423f847e)))))) (q (q (q (q (q (w 0x12cc004800f0026 0x2dc65b887069907 0x32162e185bf0ed5 0x2fbe6428bef0edd) (w 0x2222643c18b0da5 0x65433f4c8985ee 0x6fc1ad4c8b8316 0x18543058820991b)) (q (w 0x298e531870a991f 0x1a02648c1bf1559 0x1b7a58ccc8b1632 0xc745ef4187830e) (w 0x1b0c0d4879e9927 0x65c0c886b0992b 0x65c0d486a4992f 0x3c00487209933))) (q (q (w 0x62c3514c9b8026 0x6743654c9d8322 0x31ba64ecc9d0d4a 0x12743e84c6f900e) (w 0x5043c54c9f8d6a 0x1fac64d4ca18fe6 0x328e24e878a9937 0x107c34f849d0cf9)) (q (w 0x329627984f5193e 0x3012653c297181d 0x69c33f4ca98d2e 0x209a5fdcbfb0d46) (w 0x1aba655c6c9093a 0x134c3744ca39946 0x13cc2648336995b 0x12443524caf89ee)))) (q (q (q (w 0x32942648caa9963 0x1b2424887e49967 0xa5c1518c6e996b 0x32b66568826996f) (w 0x2d8a657ccb3195d 0x1a92659c29d037a 0x19f265cc195034e 0x32e665c86810322)) (q (w 0x1b6265dc4910d81 0x1b2265ec6b5033a 0x308c0d386b90992 0x1b0c0ce86e4997f) (w 0x330e2d884ae9983 0x33160de829706a9 0x2ab2663c32712c1 0xc9c64d4aad837a))) (q (q (w 0x6f45494cc98652 0x33362648ab29997 0x308c3fa8b4f13d1 0x29724f4cca5195e) (w 0x3312652c4c90282 0x5043fa4caf8652 0x6f44e74cc58f1a 0x33461bf84b4999f)) (q (w 0x1a72669c329152d 0x1d3266ac7cf083e 0xe3c428474d87a2 0x143c1c98747107e) (w 0x29442308a8c907f 0xe4c2424cd78726 0x7b40048bbe99b3 0xdac42b4bbf801e))))) (q (q (q (q (w 0x336e5ac877c90af 0x261266ec1bd02cd 0x30124c2c03108f6 0x654645869710ca) (w 0x6ec66983548d2f 0x215e42b8414980b 0x2992645c1bf13ed 0x134c19c4a658dc2)) (q (w 0x12443ef4339866e 0x104c43c4cdf8d86 0x5144674ce1882e 0x1abc248877a99c7) (w 0x1a8c24886da99cb 0x1c36043870c99cf 0x31f614c8c7d06b5 0x31c06583b70081))) (q (q (w 0x23d619488f4876f 0x2eb2674c14502f5 0x40442a4bad814a 0x32de14e8cb690ab) (w 0x2852186c2450619 0x13ac6104a15848a 0x30860d68c4689d7 0x1b3a4dac1af1369)) (q (w 0x79c5a546cf86ea 0x2f460f18bd09697 0x2be2609c3311825 0xccc41b4af989ba) (w 0x2536198894c906f 0x2b6a489c50b1225 0x140c3344adb86fa 0x2e600380b88a07)))) (q (q (q (w 0x2252334c4dd13e1 0xcf44b748958666 0x184630885d292df 0x258a4f8c6070ba1) (w 0x7a42b449638662 0x1c6e0f4871a8ad3 0xb4a4cac4dd1329 0x16e42ea4c47867a)) (q (w 0x137626e8ae299d7 0x38a26fc4df0fb1 0x142c2fd40e3848a 0x1f0e45287c28bf7) (w 0x2d2a3ecc1b51119 0x9145f94ae38362 0x2b6e1d98ada9697 0x22524d3c5c9134d))) (q (q (w 0x172463948958c26 0x556122815497e7 0x1c6a309c61312c5 0x62c26e471b8536) (w 0x9c6306827089bb 0x1612306c41f09d5 0xb4593458586f6 0x132c33f49639506)) (q (w 0x69c3574a838d26 0x8e41834b278d12 0x33b64da872298e7 0x1b4a677c31d1739) (w 0xd52678c77d099a 0x10842754cf3864e 0x33de50a87e699eb 0x1dfa54dc1cf1535)))))))))) (q (q (q (q (q (q (w 0x1f323bdc77b091e 0x20b641688150ae6 0x1f1a67cc48f1291 0x1f4a67dc7f90ae6) (w 0x61c37f4cfd8ae6 0x1f920c3cb190d2a 0x23123f2c801091e 0x61436f48c58652)) (q (w 0x33fe57c8688830b 0x97e5b6825f0821 0x3406194828506ad 0x12b211dc55f0475) (w 0x15c43fd455f8992 0x34166778c9a9a07 0x206a683c30f17bd 0x29c20a4cfd99fa))) (q (q (w 0x2c1b4801106d6 0x1e1c2b687849a13 0x1fec2b687f89a17 0x343e11383069a1b) (w 0x1c745da848f17ed 0x1f7c24787fa9a23 0x1dec3c54d13903e 0x3456145835c8ef7)) (q (w 0x345e6008be10df9 0x206268cc29d06a9 0x30ba68dc81f0ada 0x14ac6754c2f8112) (w 0x9a412183b69a3b 0x325c64c86f48487 0x34860d3868a9a3f 0x348e59e81ab1139)))) (q (q (q (w 0x1aba692c317056d 0x247a693c7750352 0x9a45b684110496 0x34a611883d1013a) (w 0x34ae32e856d0c79 0x2cca4f6c09313d9 0x6e416c4d2d966a 0x16b604585ac85b3)) (q (w 0x4a2690cd210d61 0x1bd2697c0e70372 0x6e40b14c7798ee 0x13dc2c0834c9a63) (w 0x31e663c87948b03 0x1b2a2c0c5810c09 0x181663b81a3032e 0x31de3c881970df1))) (q (q (w 0x34ce3ce81970e05 0xeee09683bb0251 0x34d638a819706cd 0x180a69bc41d1145) (w 0x2cb4226837b08ba 0x28661e08a188c07 0x2c7a69cc66f0f19 0x15cc3bc4b1f8ace)) (q (w 0x6e40964d3b8f0a 0x34fe342840e9a7b 0x19f26a0c4d316b5 0x16b26a1c1ab0352) (w 0x68c32f4d45886a 0x1b540d0868a9a8f 0xf447c4d4998c6 0x2ca60038b289a97))))) (q (q (q (q (w 0x34b24b1c00712c5 0xdac2074d2d814a 0xda423f4d4d86d2 0x7544a14d4f86da) (w 0x35461c9874b163a 0x2d2a6a9c2d51695 0x154c4c74d5581e6 0x166e5ba859a9aaf)) (q (w 0x22cc5bac3d11aa1 0xa645be4d598cce 0x11a623489aa9ab7 0x1dcc3438ad30ead) (w 0x29c60838a709357 0x257a6aec10113d9 0x84c1ae4d5f81fe 0x317e62f85dc9ac3))) (q (q (w 0x178a564c5331591 0x28c429985b105f6 0x26c32e4a31946e 0xd6c18189329ac7) (w 0x3dc5a5430386ba 0x261a6b3c2e51acb 0x1b4a6b4c9b116c6 0xc026b5c6af0336)) (q (w 0x26243ac4d6d9362 0xb401484849313 0x289e0a48a269adf 0x12ea6b8c26f0a5d) (w 0x14bc37a44bb8292 0x1aec60186fe9ae7 0x1a5c5fb4d759972 0x31de63b87c69aef)))) (q (q (q (w 0x1f9c6bcc1970f29 0x1e440d5868e9af7 0x52427a4d7d8f8e 0x35e66bc86fc9aff) (w 0x291a6c0c3270dd9 0x5242794a478292 0x360e1778ba889e7 0x13526c2c5c71815)) (q (w 0x2cfa6c3c37906f6 0x69434a4b3f8292 0x2d8a0d2cd430d76 0x35e43f34d43853e) (w 0x14fc2b38b389b13 0x2a526c5c5950b26 0xfac3414a9585aa 0x1e442b9879c8d07))) (q (q (w 0x1f142b987ec9b1b 0x36464d88bf69b1f 0x1642587c3eb161d 0x36045fb4a219442) (w 0x326a6c9cd4311ea 0x5244e54d958a7e 0x2b4e56986929397 0x5a6cbc28b16c5)) (q (w 0xbcc68a4d998106 0x219446288131a2b 0x171c3b94d9b8376 0x12f60a484bc9b3b) (w 0x31d26cfc39110d5 0x2d4436c4c758292 0x1b7c0c486fe9b43 0x10e20c4c6050f2e)))))) (q (q (w 0x3f40954da3852a 0xc5461d4da581ce 0xc161bc83049877 0x369e3ca81a30db9) (w 0x1e5a6d4c0891a69 0x1d92690c1a51a42 0x30746ba4dab8b8e 0x31c43c84dad8306)) (q (w 0x218e431879e98e3 0x36be36c84e10dc9 0x267a4f4c14913d1 0x36ac3fc499f83fa) (w 0x1f1c30587d29b57 0x14ee0fd853a9b63 0x36ce1cc81fd0a4d 0x4ddc1491375)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,123615100291544634567647238),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(14,10847144907794660253719),(36,95663820357678),(41,111611974123661),(52,58337054090517623562469515),(92,65289705754905495026737299),(113,31240590312485579380233181888745021466),(157,117570471193471488694116358),(158,1753174),(163,10604478619),(164,95),(170,436884901942657053),(184,436896998114123801),(185,117657945956491),(194,702614320642777113),(195,86871888756769),(196,105563720744993),(201,105563720646689),(204,26106183779),(210,83572547919905),(226,72844311567401956903420048),(229,11289920815357093109778),(230,23757373539),(231,873790146729820294),(232,873792345753075846),(233,1466514),(234,124804368777350),(236,14905419600110310195234),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(246,107214464712872),(251,123617129618052973334986786),(255,95668787273862),(256,126455112851590),(257,113808983597131),(263,14563532854),(267,128104850071694),(271,900821639964467334),(276,4243021385370123362333),(277,1342097980676988938),(281,95669055742090),(285,93546701936190281051610632972559879971672774001623074),(287,1026919682966642856),(289,3570137421548684402711922130141318),(290,516155),(299,292187399250492547794767044630),(301,33247747701406211737231398),(302,1121528813870399654),(303,71335109796399563205386415),(304,118209916428351),(312,93545240200359732375862656399881901963303197692256290),(317,123616834470152191827386402),(339,8855301948225745174700),(340,72542670448848202592682128),(342,616555801939071663091001532552),(344,1639371844329504812),(345,1035941177416278150),(347,563013731606028348),(348,174245343485126068015606331356558073069634),(355,2596443078644095970021955156049946),(357,35968457975834282608156703),(364,56825306493165181198278795),(368,4612203964823819755546),(383,1040445877024710791),(385,9150454352055782047896),(386,14832705692),(387,32989308665898),(388,562982392370028573),(389,2535593382718844513869897874538527),(390,32438948806682),(407,41377110001486067257503549450413891616),(410,62870046285209169762017416),(411,927820696397815889),(412,7600761199081552584785),(413,436899747296051263),(416,355810761995763743),(431,8892199941622528737425),(432,12027736550504451858438),(435,711649014735487006),(440,14794739153262386675778),(452,6694002336941594509299493257150535),(453,932353985255563403),(455,127008090284233),(461,963883583378350214),(462,1035906536960811024),(463,69521130771167260737863874),(464,68725987057718),(470,8486470663288824971407),(474,70428415436174596618125454),(475,435805674616520401644369838214),(477,455612715245090992391564951686),(478,1049431081818857606),(479,65289669010057027776749704),(481,2028466290842674116885172300431366),(482,1085497268072161446),(483,1486230763086635018),(484,168799994806331341887158093083520920780834),(486,968361341193633882),(489,113263389532298),(493,12416393279),(495,21270183520995053152184531856938041410),(515,7969961829225159319755),(536,1121528814205788361),(537,8412670175645416308881),(540,1085494517279621265),(548,282280555275775397087943393298),(550,14228807826),(551,14363025554),(554,10884029392041627942946),(563,16645005529),(564,75264487744119320163844296),(568,4353895520541424107599),(576,68916704763853643288092819),(585,136349643120727),(591,2434136767347830231678982132613144),(597,75263491412736369298186390),(598,309521584070648515997811310680),(600,136354006220952),(601,98967590600758),(605,50583642456138),(606,50583642456090),(619,114363101986891),(620,1810588),(621,4169401061505165950993),(622,4722803382066648178717),(623,614080524921291509471438888992),(624,531486884946894910),(625,4612122917624390877215),(626,517964540790104138),(627,4243215057748501389391),(628,414381198463688735),(629,463918595744325646),(630,4722803380417313628177),(632,576514084792107088),(633,576514084792107040),(637,118211795427475),(638,1884387),(641,33853944717761840547381292),(642,576527280676577368),(645,16175112368),(649,35667554929724702841167922),(662,2454431560583041301546289728946210),(663,4612122903329330561056),(664,936862535235526815),(666,38690090848697359412887599),(669,1121523314097250473),(672,1085481872895901865),(673,136353804386393),(674,1117020816129196200),(675,1117024664621359272),(679,869291496448458905),(687,309521584070648515997811302488),(688,297140974714950986839901093940),(689,544999333096251417),(692,75264524556531677361733805),(693,131957301805228),(700,14462751817976295047214),(704,21270041536695653661576773987719381024),(705,562985691508981786),(706,117112015798416),(717,963857191876878359),(724,1026942225639629000),(726,114363102011531),(727,96218408804491),(729,64080005136009323428872337),(730,16443408564),(749,113813211979918),(762,38688024583653881232490513),(765,9187564043773922443440),(767,869298093920854161),(769,8486470661086043586694),(770,864778000343506977),(772,131950053400672),(774,3800466176182080118798),(776,4464643554371925901368),(777,544971292731113504),(779,508942495779250208),(781,14351864145614343323654),(782,1035945575932084363),(783,14315123789751604543522),(784,15089887040847405711394),(785,3350797),(788,2271889873848535090615370251567138),(789,14647165183078376472610),(790,14499591248083033849922),(791,14610325770565971460142),(792,788217906391629963),(793,8855432564711244300430),(794,14905428604010761609222),(795,247603725590029681966163705866),(796,3350827),(797,3186995),(798,1035908187906162790),(799,4464404833902378024992),(800,3187043),(801,14647165200672710262850),(802,3219811),(803,14942313105852063088706),(804,15052993570294320398402),(806,30226244894692669982834698),(807,136903627759817),(809,2711851),(810,136905372664009),(811,8892357580805304238225),(812,80273610948722),(813,9187564043225576104141),(814,1080944184179867760),(815,702641815480746012),(818,1121515068766748853),(819,972895730972352647),(820,4722803382067185049629),(822,1116972981198831736),(823,563003285842886688),(824,517964540790104090),(825,114363102503110),(826,103907808657434),(827,37783285790007848595865631),(828,1049465171377447046),(829,11677712430),(833,132505983885488),(834,8892357580805304344770),(840,851243555451494426),(843,477896845173195353846318374943),(852,684627416971264024),(870,65289410570967669760229521),(871,1035945575999725773),(886,1121502422705283232),(887,1085495067505270953),(902,914318695957930123),(903,80273610948662),(905,1294399),(906,864771402066083904),(907,1040455772025503878),(908,927821796849270862),(909,9187564032778806075537),(910,963869287847886934),(912,80273610948698),(913,80273610948704),(914,391843957598208031),(916,4464548950739855573017),(918,123617277192009961460531234),(920,8117288055794293702795),(922,98967590600828),(924,869298093987979421),(925,1085497268072095913),(926,9187564043226314367183),(927,7379494858986439647366),(928,1040445326933483655),(929,72845418363038630533013646),(930,720663362090942603),(931,125908511481958),(932,14564352146),(933,1040450275608486035),(934,113812742217867),(935,1044962122311327951),(937,1040449725315375251),(938,596757225045801650684908077250),(941,6510321718),(944,15436791927),(957,136353803870266),(969,596758433233548811791408177292),(980,34760712756848120325087279),(985,869291496716894365),(993,74959230563730791508213790),(1002,117653784223767),(1003,864744460675186720),(1004,968380033428299918),(1005,517946946456313898),(1009,136347495702621),(1010,117656066662489),(1031,1116991675178483829),(1033,124806650757288),(1044,968361891486474387),(1045,1080959577744744497),(1046,131956832059503),(1047,8523422700980246069390),(1048,1026942225639678146),(1049,113813011112078),(1050,131956831797359),(1051,4722659247634904252433),(1052,8523364149783889698963),(1053,1117019161626460249),(1054,1117024659184681049),(1055,9150666051479267893455),(1056,113813212225681),(1057,52782665293851),(1058,8412692696941886718105),(1059,8006463442073931743263),(1060,436897547735801887),(1061,126450682552347),(1062,8855473062466563088465),(1063,8855148803293056737310),(1064,74962256293719262832951494),(1065,9039931532844889342146),(1066,968361341193633816),(1067,8412692695292820635790),(1068,869287647553724561),(1069,1121523315305160857),(1070,38689795484596856347287584),(1071,1080949679992873053),(1072,720663362090983566),(1073,8855301932278463569979),(1074,106115020071065),(1075,8375384825945931014226),(1076,4169401061505165893649),(1077,8412683683694915035271),(1078,532543),(1079,563016481593065532),(1080,16644751479),(1081,16644882551),(1082,927794855458488352),(1083,563003285641281568),(1084,1080977169931051089),(1085,316949224232560298457716695088),(1086,936862535705477259),(1087,132506722082992),(1088,109962371203209),(1089,36574359983911165934223398),(1090,38690090871220856651710520),(1091,1121528814205984944),(1092,1121523864993988761),(1093,14315123807345938333762),(1094,968361891486441614),(1095,968361891486351495),(1096,1121523315976560841),(1097,5903674260600472125494),(1098,4464404830053214715921),(1099,932341340871843994),(1100,680106771759169623),(1101,716150961068228654),(1102,788217355763310608),(1103,4280162600086766542898),(1104,1085473625417785504),(1105,4722803382616404000799),(1106,10603716638),(1107,1572993),(1108,80273610948732),(1109,80273610948666),(1110,716158662817660986),(1111,869295895233167516),(1112,1085463728873529489),(1113,1040449725382910154),(1114,4464643520833666670617),(1115,932325396946477102),(1116,869291496448450713),(1117,508960090113040416),(1118,716150962276384814),(1119,106114214731921),(1120,35667554709024130031992854),(1121,8486335536606225973407),(1122,869290946961080477),(1123,1085495067438227601),(1124,136353803870262),(1125,1121530462063755417),(1126,136352327532601),(1127,932333094467485835),(1128,932341891634380959),(1129,1080977170870689822),(1130,1080977173152391232),(1131,720663361889706131),(1132,14362271834),(1133,788217356300238987),(1134,14430003350),(1135,932341340804694166),(1136,136352327721024),(1137,16643973216),(1138,1085473625686343855),(1139,5866749241205663326232),(1140,1085494517682217105),(1141,1121524408642306150),(1142,544757696257681158551681302668),(1143,1121528813870227601),(1144,2031745),(1145,1085494517078286505),(1146,1085473624679514269),(1147,62871780463815627174445190),(1148,1035945575462789254),(1149,1035941174596984862),(1150,85766269542459),(1151,1035913683047817277),(1152,85769557909565),(1153,927847083804196911),(1154,927847088032440384),(1155,15503745190),(1156,4722659247634971361311),(1157,436899197137166362),(1158,64683361227659217336443014),(1159,972895731307430035),(1160,563003285842771994),(1161,9150670557827942449320),(1162,16711983288),(1163,132505715417264),(1164,8855414550312466382990),(1165,8744783628215627874498),(1166,1278045),(1167,131957301846188),(1168,131955691233424),(1169,1040445877024596103),(1170,4353697344013394558998),(1171,62266763768843845466071087),(1172,968361341596418201),(1173,136352328261805),(1174,7084382987553988771984),(1175,4353954082180724908087),(1176,720663362091008147),(1177,103916265373852),(1178,136129065463174158265326177157794008154129),(1179,7342335626572550955046),(1180,3579078218551902052378),(1181,9150454358654194024600),(1182,8596759265629327753272),(1183,1116979576859156510),(1184,6530642832140206915598),(1185,1040455773166624934),(1186,455615435328185125307208048783),(1187,4722929496600915435549),(1188,517963990832963606),(1189,936862532081139847),(1190,4722659247084745785361),(1191,35665710034614558912618518),(1192,6494042121949904592922),(1193,433330398336668531378723717152),(1194,1116976274834137143),(1195,1085473625417785500),(1196,4722911482202070376473),(1197,797233348962942992),(1198,8523413693780991524998),(1199,932333094467453063),(1200,98967590600818),(1201,118207567487111),(1202,38689795687281930933755921),(1203,932341341543014539),(1204,7121294485151041167390),(1205,7084261359569871495198),(1206,1116999922856960055),(1207,463901001410535438),(1208,4353683833214512390169),(1209,4353683833214512390166),(1210,5571448169104933314598),(1211,103915594293390),(1212,1121528813870096557),(1213,950324400279535666),(1214,58336906516558436010918024),(1215,932341341542989959),(1216,8412584591307564245134),(1217,113257818792014),(1218,119310837670039),(1219,8412526042313250930856),(1220,1116998270905221177),(1221,932336942758183047),(1222,5571448169104866164774),(1223,1040449725315760270),(1224,98967590600767),(1225,7084252354570109820987),(1226,4243188036150737166358),(1227,936862535503962271),(1228,118211594494102),(1229,74962293209726508034818248),(1230,8412683685342639022215),(1231,1040428282691068039),(1232,68916704736828746720600217),(1233,932356186828955783),(1234,4612194978516896579613),(1235,4280162589091381600311),(1236,80273610948671),(1237,648580473110839328),(1238,96218408665227),(1239,932356186829086879),(1240,106115020226720),(1241,136904768684244),(1242,87421711687819),(1243,106115221528736),(1244,5903674262249538740366),(1245,8486430085806295597103),(1246,96768768655499),(1247,7342335619424651501590),(1248,932333094467453067),(1249,58337349238422802915295372),(1250,15235342503),(1251,4612095881731566354463),(1252,4722911481653858385982),(1253,563014831990120510),(1254,4612217503663067455550),(1255,869289846577012881),(1256,4353940568632795340862),(1257,1085497268139204777),(1258,62871485144761566481203340),(1259,1121528813870252208),(1260,869298094524833945),(1261,932333094467485841),(1262,68917110623752861074866346),(1263,10469777501),(1264,515043509127709532471063355532),(1265,1040449725517127830),(1266,4612122919274195460125),(1267,114363102093451),(1268,74961001559291693955293216),(1269,936862535235395729),(1270,788217356233130129),(1271,5866771764703841624203),(1272,4612231018861271253048),(1273,4722897968105123176495),(1274,4612185971318447603792),(1275,869295894494970001),(1276,517963990832963654),(1277,896312544523829383),(1278,38690238350587407785787421),(1279,4722803382617142657056),(1280,55616491349509745386070151),(1281,458091013175300982749267083404),(1282,932332544376094859),(1283,4612122903329330626585),(1284,788217906391621767),(1285,869295895300276381),(1286,869298643206905910),(1287,737343),(1288,4243165518152532975645),(1289,87421510336545),(1290,562999985160208413),(1291,118761685926023),(1292,113812741693515),(1293,41377110001477604666076760561070604320),(1294,4353949547791886106646),(1295,106114684551225),(1296,8892393599154747941024),(1297,69521204589670402503540930),(1298,11677458487),(1299,414381199000559647),(1300,1121528813870399686),(1301,563003285842837578),(1302,1121523865061171369),(1303,972895731106177177),(1304,616566985868164852638690050200),(1305,70126220951341723301773506),(1306,1040455772629491847),(1307,1121530463808970968),(1308,3578961118364319481888),(1309,126457662529583),(1310,9187473962985214902432),(1311,16443449524),(1312,1080992019110232231),(1313,8892199937223676985390),(1314,544999334170386520),(1315,414381198463688733),(1316,1425471),(1317,72543260848257847549747343),(1318,128108541042831),(1319,106114683740217),(1320,1040450275608510671),(1321,1121528814205984976),(1322,87971601760395),(1323,79172958330896),(1324,38688024583651132520529945),(1325,13060826292721785028658),(1326,436899747497394202),(1327,4722861930511541452855),(1328,10470252679),(1329,86871888592929),(1330,810742502202245148),(1331,1121523865128206516),(1332,7158129430352400441490),(1333,4612194960923368480800),(1334,15571148995),(1335,1121523863249158325),(1336,968361891486376071),(1337,563013731605774365),(1338,927827290380263451),(1339,932333094467453073),(1340,118761685434451),(1341,136903694680181),(1342,1044962121573064870),(1343,132506990485680),(1344,544757697290793403921059741836),(1345,702640713217318928),(1346,70427898814747242860322966),(1347,1117024664621359281),(1348,1085481323207401670),(1349,562985691509030944),(1350,118761685942470),(1351,1085495067505336465),(1352,1022381994384711730),(1353,1085473625686147217),(1354,75263601840979986606424121),(1355,68915893012521213693763723),(1356,38689795628726339617677337),(1357,571996610354788225285119623302),(1358,4243188036150669828125),(1359,833234654902837280),(1360,1040450275608019079),(1361,1085495067505197165),(1362,14430118089),(1363,950324400346783794),(1364,4462635249165735560861499163648144),(1365,1121523865866666185),(1366,1085473625417687185),(1367,116009685147786),(1368,1040450275608092807),(1369,508960090381475872),(1370,113257147187247),(1371,4612122917624928018464),(1372,716158662817660982),(1373,1044962122310992040),(1374,435806883542358030672054009992),(1375,1121528812259319953),(1376,9187505488733838868674),(1377,95669055742107),(1378,1085463728604979342),(1379,563003285574426704),(1380,616566985868164853188513087682),(1381,9187505488733100589209),(1382,1121502421899804825),(1383,1121523865866707160),(1384,9187564043226448634072),(1385,43525941701101317956001824),(1386,111612242813070),(1387,136349642924089),(1388,1121523865061171353),(1389,16711819465),(1390,16443408573),(1391,932332544577454225),(1392,9150301215920327696438),(1393,7121258451406152687760),(1394,873792346357121158),(1395,95665095827510),(1396,4612231007314720849945),(1397,869290946491195534),(1398,62871780211568413543907354),(1399,8412683685340961161351),(1400,4722803379867624931353),(1401,117269494144196338226946082),(1402,113257147588662),(1403,1085463729074946190),(1404,4612194978517701885969),(1405,932356186829086859),(1406,1035924132972314758),(1407,8117414157133615882380),(1408,1044962122311000233),(1409,70427603630808318149271692),(1410,128108541042822),(1411,932325396946477110),(1412,869295894964723857),(1413,1040428282691272873),(1414,15637995687),(1415,74962293182703810289180872),(1416,544755278406032920444406988938),(1417,7084252339176946802713),(1418,7158129430351393734795),(1419,869296444452053046),(1420,711654512695975969),(1421,968388282986668167),(1422,7969961822627082592394),(1423,1117025214175502509),(1424,516127),(1425,684599924280991799),(1426,98967590600762),(1427,684626314707550241),(1428,118211392749703),(1429,7932816107058786025568),(1430,8486470663288824971398),(1431,4612231017211601076286),(1432,4612231017210728341529),(1433,7158124910807975280774),(1434,113812541137055),(1435,14832787611),(1436,810742502202261534),(1437,864790096045736000),(1438,7084337941660231131200),(1439,4722803382616336891921),(1440,12885426239),(1441,101716571013289),(1442,87421443252359),(1443,788217356300238983),(1444,788225053955334286),(1445,517946396499173398),(1446,9150287705671201398812),(1447,1116976276981891161),(1448,436899197137412125),(1449,1572927),(1450,96217066496063),(1451,752189109372567687),(1452,85768148836410),(1453,563013731270271036),(1454,96768768712870),(1455,7896134288640320413774),(1456,35666890743346460969328665),(1457,1121502421899878560),(1458,1040428282691043463),(1459,792729753027223687),(1460,6457072074813548388382),(1461,96768768532615),(1462,129757808771242),(1463,38690090857708407696777278),(1464,10604175390),(1465,4353949569234779168818),(1466,69823436044572410328400006),(1467,86867928915998),(1468,72543482222672238823202846),(1469,1121523315976298665),(1470,1026919682631098536),(1471,5829855740962542395422),(1472,83570534850647),(1473,118761685573767),(1474,9187347845151808798750),(1475,896308694488260742),(1476,1085473625149415478),(1477,1080977166776803382),(1478,869293696008462390),(1479,1121530462130839705),(1480,65288783476248604570755208),(1481,716156463526002742),(1482,132502896615566),(1483,517963990765748250),(1484,4722803382617142591520),(1485,4722659247085215547417),(1486,4612231017210325729309),(1487,4464548966684519170080),(1488,788217906391654539),(1489,111612175630478),(1490,869291496716894349),(1491,4612231017210728374301),(1492,869295895300268189),(1493,927820695659610193),(1494,932341339932188702),(1495,936862533691826311),(1496,66497856869815823421874316),(1497,4624869764775942602002249773301894),(1498,1116991675178483832),(1499,864744461010952256),(1500,4243161012903638130719),(1501,711653963477475462),(1502,1085473625417834557),(1503,1026919682631073959),(1504,16443400372),(1505,927820695726858321),(1506,68727127908381),(1507,85770296508509),(1508,1116961434917298230),(1509,896279553872953431),(1510,74959230550247482564509726),(1511,1040437628540108969),(1512,136904701386921),(1513,9187577554575019221164),(1514,10201063448),(1515,851249057170874460),(1516,810742502202212376),(1517,131955220668463),(1518,927840490828922958),(1519,32989308600346),(1520,85765866643483),(1521,9187564043226314031272),(1522,35666521677843004056191001),(1523,516143),(1524,4243188036150669549590),(1525,4243188036150669795353),(1526,1116971876787626000),(1527,1884279),(1528,117657944973335),(1529,4243192539750297198647),(1530,4464643551073391067198),(1531,98967590600800),(1532,47153494062834282639663137),(1533,702645114417979425),(1534,544755279439118145865691332752),(1535,517946396499173414),(1536,711654509138894875),(1537,79167052046361),(1538,564558995374124356240726499467),(1539,544988887400448025),(1540,1035926881885814886),(1541,70376663924798),(1542,1085495067438088337),(1543,869298093987979409),(1544,32989308665882),(1545,4722659249834464370713),(1546,1121523315305357481),(1547,4722929486155488034848),(1548,14362271799),(1549,16711983320),(1550,869298093920878737),(1551,869298093786661009),(1552,716158662683549838),(1553,79171347521552),(1554,123315045737123898500644930),(1555,995410430440046736),(1556,720663362091032723),(1557,1121528813870317752),(1558,788217906391629969),(1559,96768768483467),(1560,932341891634380939),(1561,8560329705971848167591),(1562,797205857883873312),(1563,1121530463808970936),(1564,4612231007314721300512),(1565,4722659249284775673885),(1566,562985691509096480),(1567,70376663924795),(1568,563014831989858363),(1569,53198971783200660266270860),(1570,20771215915288153484462613428554760226),(1571,4353679326865904680982),(1572,4612230989720387510304),(1573,702630268997738589),(1574,10604470407),(1575,517946946456313882),(1576,50031403196443),(1577,66498483964537087903039633),(1578,1427417853830152749183847250940367220729512002),(1579,62568405207188355544473650),(1580,6161892629037869097010),(1581,963885233048445062),(1582,15503745198),(1583,75264192533107112520720444),(1584,62265546463902608049389646),(1585,702640713217089569),(1586,1121515068766724249),(1587,5903674260600472608903),(1588,4624926718783162843926515575586956),(1589,1121515067156136117),(1590,66498779238544706291048588),(1591,1080962878159519856),(1592,7600923335265207566369),(1593,490925348692049965),(1594,9150449822064519413822),(1595,927847086958428193),(1596,864776896872423488),(1597,977390528264626263),(1598,1085495066498539680),(1599,914299450343251994),(1600,869298094524850329),(1601,1026919682631073911),(1602,15436013683),(1603,702614872076328991),(1604,1121523864994062489),(1605,869295894494912657),(1606,869298093987930257),(1607,16107184225),(1608,1085473625417654417),(1609,562982391833141274),(1610,8855301930079440609313),(1611,864774697848676383),(1612,711652310518341665),(1613,98967590600794),(1614,711654513232846881),(1615,9150512885652569923662),(1616,136347495161883),(1617,1116976276981882938),(1618,4612122917624525316127),(1619,869298093786652817),(1620,810742502202146832),(1621,1116976278793887833),(1622,1116978477548707933),(1623,869295894763380881),(1624,5829855727767865974814),(1625,1121502421430018193),(1626,963853891463290969),(1627,869293696008462448),(1628,711652313672720417),(1629,8486186877131357364311),(1630,7600761203479598972961),(1631,684626314707836961),(1632,8855139800492855271457),(1633,75264672153005564112576664),(1634,8321753115),(1635,7121294487350735511666),(1636,869298643206905946),(1637,1085473625686122641),(1638,4612194978517702271008),(1639,106114483200145),(1640,1117012018358452376),(1641,8412584596254762442891),(1642,927820695726727249),(1643,1103508916796055759),(1644,1040450275608486038),(1645,10469744698),(1646,66498041368780108440174737),(1647,8855401009271242760281),(1648,8855328947281171587153),(1649,932333094467510411),(1650,963853889651286074),(1651,7895909108658951888924),(1652,720663362091008139),(1653,4722911475606074622008),(1654,5866771760855215292512),(1655,4612231017210325721117),(1656,85770296336442),(1657,7121271974300937879709),(1658,4169428079254035374094),(1659,563002733939277853),(1660,4464630033127280664598),(1661,126457662529632),(1662,126457662636143),(1663,43525941701105167991521312),(1664,869295894897729693),(1665,131948845203503),(1666,445710404151649353266199224349),(1667,103907808591898),(1668,932352336927637648),(1669,131956831281210),(1670,131956831281248),(1671,94012271190066),(1672,9150548929847785488473),(1673,1117024663345430617),(1674,869290946692645017),(1675,86871888060443),(1676,7121289990348245041297),(1677,1117024664419237999),(1678,4722911480553876947000),(1679,864778000075071521),(1680,105563317993505),(1681,58034896418080613427060769),(1682,4612208489316584267835),(1683,864774697848881185),(1684,1080990368299081867),(1685,8855473063568490938479),(1686,7637740263871517638790),(1687,55616380669045303061651592),(1688,56825306493165181198278796),(1689,8486367051903113371681),(1690,58034269170230913495998497),(1691,38689795628728538640941087),(1692,436899197540057120),(1693,126457662529594),(1694,65288783368158364753363089),(1695,72846193301955953345216706),(1696,4612208489314839396381),(1697,1121528811319795872),(1698,132505043869835),(1699,47153494035810483368894497),(1700,864776900026572833),(1701,69521130730605173451858054),(1702,13960339651),(1703,14497276099),(1704,69823436044572409723961478),(1705,833229156942012438),(1706,4243016880121228550169),(1707,1040456322922438798),(1708,8523368657784785199298),(1709,72846193216372715340259496),(1710,968370137823649937),(1711,932333094467477639),(1712,869291496448516256),(1713,72543186845076880935141488),(1714,4243142982560129671193),(1715,4464630027627574779929),(1716,75264044855599774532206752),(1717,702645109116059681),(1718,74960522092582160081092760),(1719,118761685377159),(1720,6530710405377279090720),(1721,475416732267583703443721945118),(1722,86871620321313),(1723,477899263172476094639711199263),(1724,864777996384026657),(1725,105559156334623),(1726,927847086018904097),(1727,576514084792041504),(1728,1121502422235349149),(1729,1121502422235340957),(1730,576521232355672119),(1731,1810633),(1732,105563720204321),(1733,75264524538501884481355806),(1734,1035941176878686272),(1735,126457662529626),(1736,7121235940555579719776),(1737,9187564022331163779168),(1738,9187564044322738634842),(1739,1121502421832769696),(1740,44131105699797614385815567),(1741,1022423230030520473),(1742,8322474087),(1743,8412683683695116361863),(1744,62265435531203597015040059),(1745,1085494517279613073),(1746,65289927079803932852248712),(1747,864776896872398881),(1748,3894655970672827581642032573849633),(1749,15436013664),(1750,7121289985399704453153),(1751,72543149938062538383540252),(1752,13825482830),(1753,1040455773166362759)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2396177,get4 s2396177 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2396177 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x36d640a81f50ed9 0x182664786091001 0x323e35c82d512e1 0x24226dbc11702c5) (w 0x5245fa4db98506 0x31c663887c697eb 0x36ee37281a30ff5 0x36f63ff81970e11)) (q (w 0x36fe3b281970de1 0x1f426adc29f1ab5 0x170c41149839306 0x16dc3b84dc18b7a) (w 0x13d26e1cdc10ede 0x52425f814907f6 0x13de0a484f689eb 0x12fa434c14910d1))) (q (q (w 0x52423a44bf8292 0x11de0a4847688eb 0x1302239c14908e5 0x52420144c18292) (w 0x10160a484048807 0x136a200c1490801 0x52459744db8292 0x297e0a48a5e965f)) (q (w 0xcba4e4c1491391 0x52450d432f8292 0x1260a480489437 0x27ca4f2c14913c9) (w 0x5245cf49f38292 0x19ee0a4867a973f 0x2742185c1490615 0x5244fe49d18292)))) (q (q (q (w 0x5260a4858093fb 0x28b22c0c60b1049 0xbbc3324dc58a7e 0xbd45338dc48ccb) (w 0x1bc2533c1e30a7e 0x2b222cdcbf10b36 0x291a514ca2906d2 0x7d462344cd899a)) (q (w 0x15a614c85689593 0x12f25f8c02b0401 0x261a623c447026e 0x9a26e3c2f505de) (w 0x11da526c267149a 0x105c4514dc9888e 0x1d2c24281091246 0x30641c98b710be2))) (q (q (w 0x19a43f84dcb97de 0x2dc42f88dcb0912 0x372c69b87ce9b97 0x6fc3fe8b710dce) (w 0x60c2f881b7037a 0x14a40f785249a6f 0x21fc552843c9b97 0x21fe29982930b2a)) (q (w 0x360c2d189470dcd 0x221c14c8c8317a6 0x299c2f8880b0a92 0x2fbc3c488250a66) (w 0x22c443f49479b82 0xa4c44385510e7a 0x2fbc4a38a6717c6 0x258a39ecc191b82))))) (q (q (q (q (w 0x154c293487f8052 0x30641c98b29005e 0xf2c560494797de 0x30646e087bb1016) (w 0x2a96264882492c7 0x258c4a387bb16e9 0x278a4a3cbef1832 0x1284254844d0212)) (q (w 0xdfc51b843e92c7 0x22c4b18a8d19ae 0xe4c002800d0136 0x2fbc4a3898f1166) (w 0x258e60c8dc10c9e 0x1a725bacd6f1aa1 0x1b14217881d10d2 0x12a456087fd1a7e))) (q (q (w 0x1eec40584890942 0x251c45983931b82 0x2dd2434cc1917de 0x251c4c7886912c6) (w 0x21a65f78c190f76 0x9bc13b8acd0f41 0x258e1618c82928f 0xb2e13b82cb0c2d)) (q (w 0x17c434e8bc312c9 0x1ff230bc8690bf2 0x17c42c34965883a 0x25944a385878bf2) (w 0x21a43e78617037e 0x30ac40e8ad90a52 0x2fbc60c84a905ee 0xa144b149479b82)))) (q (q (q (w 0x2fbc60a8acd06b2 0x306425482f70bc2 0x13743f849639b82 0x2f0c3fe8b710dce) (w 0x258c0df81b50376 0x30ac40e89470092 0x17f42f8880b05ee 0x3064254886917de)) (q (w 0x132c3f844dd9b82 0x17f42f882c6928f 0x1e243738901026a 0xf6422b849e858f) (w 0x100c4248d7f074a 0x33545b88081080a 0x6e40d687fd0d3a 0x17e42f887b91012))) (q (q (w 0x21a43e785c90b7a 0x60c26e87a1021e 0x137416387a0893f 0x107c4a38d7e858f) (w 0x1c1c0d9869d0ffa 0x17c424f86e7058e 0xb1e0c188690f9e 0xa0c24fca8b0f11)) (q (w 0x1e82480c4dd0f42 0x12224fc4dd093e 0x1a7424f827713da 0x13743d085fd1202) (w 0x2f0213bcc190202 0x127e51b8c2b057e 0x2fbc5178277103a 0x9de6e08c190952)))))) (q (q (q (q (q (w 0x24062fe85f10691 0x24044b1c3170f11 0x240626e87a105aa 0x207420e84e30fe1) (w 0x9dc5b88bef1856 0x12a448088690f9e 0x1fc213bcdc11832 0x2f0645189018992)) (q (w 0x9de41282770ff9 0x5ec07080550cb1 0x2ac40808a2f02fe 0x370460c84a917de) (w 0x65c3fe42c7858e 0x1e8413b82c716e2 0x3114412427789ba 0x105c6bf88490936))) (q (q (w 0x9bc13985951826 0xb2c40e89090a66 0x17c439587b91012 0x21a43e78bef1b82) (w 0x9dc362818f05ba 0x15345a142738ffa 0x30ac51885b105f6 0xfb45608383146e)) (q (w 0x368c14a88870b2a 0x37043dd880b0a66 0x12413b83431832 0x2fbc2fe8b7104e6) (w 0x63c2f88846858f 0x1922165c2770d8a 0xd3226ec4970936 0x211e0c785fd0be2)))) (q (q (q (w 0x17c43968c251afd 0x10742f88c13104a 0x211c395818f0502 0x1b1416e87fd103a) (w 0x1ee443487cf04ee 0x1b143fe849b1012 0x207420e84f704ee 0x21a43e785f1058e)) (q (w 0x1ff413b86c5031e 0xafc17d428196e2 0x28dc615853b058f 0x207420282cb070a) (w 0x1a7466a80811b72 0x1ff413980490502 0x17c41a182dd031e 0x2fbc6e085f90bfa))) (q (q (w 0x1b145b888690f9e 0x24046bf427384ee 0x1f3c2f8841f0503 0x6343fe882510d2) (w 0x320a165c2770d8a 0xe0c56086650ace 0x2a3c21c8887086e 0x299c165869d0546)) (q (w 0x37043dd880b0a66 0x10ea165cbef1832 0x9cc3d082cb10d2 0x267c1db443996e2) (w 0x1e4042804912b6 0x192c1c440858d3a 0x126c321862d0ca2 0x2acc27b84cf0992))))) (q (q (q (q (w 0x17e42f884050806 0x312c69b43898322 0xe2404284cf837a 0x10e41ea83ef0ffa) (w 0x1ee4404841715b6 0x1f3c2e485c70bfa 0x207413b86c510d2 0x305434e8b710596)) (q (w 0x9cc3d08bef1b82 0x2c0c5554085904a 0x2b741aa438993c2 0x320c17786650bc2) (w 0x9dc4058389174a 0xe265f78dc1182a 0xbbc2f185290b0d 0xe2413782971906))) (q (q (w 0x2fbc6e08c151016 0x1f3c165881d12ca 0xe263d0869d10d2 0x2141c484cf0ff9) (w 0x1e84165881d104a 0x21634e8b7104e6 0x2142448a990ff9 0x1b1443487cf0be2)) (q (w 0x1e84165881d04ee 0x192042cb7104e6 0x6c05780ad04fa 0x188c32583610002) (w 0x126c1ec86490c5a 0x13dc559814f092e 0x1ee440487fd0382 0x621080ab0d8a)))) (q (q (q (w 0x1b9c4628d811905 0x1ff40008ab3128e 0x171c2f8880b0a76 0x100c5f785c91b82) (w 0x1b140c68405070a 0x214210808104ee 0x9cc3d082cb103a 0x21a43e785f916e2)) (q (w 0x185c6e583408003 0xe14000875104f2 0x2ac0408421080a 0x1e84165881d010a) (w 0x1f3c5f785f904e6 0x2aca000cb7110d2 0x6e43487cf1202 0x5fc08381050cb1))) (q (q (w 0x2092032c1b10e8a 0x1ff200dc7fd0036 0x333c64140818352 0x1a743738d831966) (w 0x1e843fe81a7033a 0x3704405801b0102 0x6e00082770d8a 0x20943f884c90e79)) (q (w 0x600d881d0002 0x2074264832f0f11 0x6a45f78dc10036 0x9dc36280010f42) (w 0x63fe87f1104a 0x112200dca8b1049 0x1e22040c45308de 0x14f442940858036))))))) (q (q (q (q (q (q (w 0x35fa056c5e30bc2 0x92c4eb40af882e 0x159c443418d94a6 0x6000876e84e7) (w 0x9de0bd81430cb1 0x196213cc9ef168a 0x13c213ec08d010e 0x195c06442cb882e)) (q (w 0xd862b88c0a8683 0x1b9c0d582790d39 0x1c1c0d486c50346 0x302a13cc183032e) (w 0x3b41a043898002 0x26d432c4341822a 0x1a7413c80fb01fe 0x6ac38386c50dce))) (q (q (w 0x9e60cb81a90346 0x25844b78bd1102d 0x360c1ac826f048e 0x2fd441182f7159a) (w 0x15dc524876f0002 0x69c3a887cf0d8a 0x1a7403c80990136 0x1e840c189b50e8a)) (q (w 0x3ec32c43d584f2 0x2404412440381fe 0x248c20b8c06880b 0x18541728885102e) (w 0x108600084e10f9e 0x32cc6538d8312c1 0x2a4c40e84211046 0x1f845c0876f0d8a)))) (q (q (q (w 0x1963c4824500ca 0xc9c0ae897d12c1 0x8c20280650652 0x60c13e865902fa) (w 0x69c34e82790f42 0x8e1ea84030d8a 0x1960b180b3181d 0xb2c2948aa30bdd)) (q (w 0x208c40e82e50baa 0xa74659860b09c2 0xca41938961104a 0xcf40008065061e) (w 0x2b7c3e780930ea2 0x1dbc0be8b81080a 0x41406a80db0fc2 0x1b140d3869d0046))) (q (q (w 0x1e840c183d50806 0x280c648402384f2 0x15c43a840658546 0x2b34411826917ea) (w 0x18541b042cb8002 0xd860008245067b 0xb2c148833d0ea1 0x1e241228065103a)) (q (w 0x21c0be805b009e 0x684362869d0806 0x401186e7033a 0x8e13c87a10306) (w 0x256c063811b06b9 0x2582032c69d0f42 0x3ac0638caf053a 0x2072165c115022e))))) (q (q (q (q (w 0xcf63d082a306c2 0x31c01d811b1809 0x1e240328751067a 0x1e84405806700aa) (w 0x2582032c69d0d8a 0x13843e7433d85da 0xcf6179833c86c3 0x1b9c06d80650299)) (q (w 0xf5619e835c80cb 0x16cc373440580da 0xc9c5c88cdd08ca 0xa7405e896101d6) (w 0x1b9c036833d080a 0x258414e8c42880b 0xb2c0b18329064e 0x4c2165c6e7080a))) (q (q (w 0x270a202c1651062 0x2cc14e896101d6 0x36dc65743d587aa 0xb2c1ea806d0652) (w 0x1b1434e86e700ca 0x1c1c0c881950316 0x9e43d081830046 0x207421783608047)) (q (w 0x9141d986570706 0xec3c4812f019e 0x3b40758961053a 0xcf400087bb1016) (w 0xec6634065939e 0xcf4032812902c6 0x34644b04065939e 0xcf4075815f0597)))) (q (q (q (w 0x2f4679896086c3 0x1941b081290076 0x1a7437389cf067a 0x5ec38381950316) (w 0x8c13c87a10306 0xec432896080cb 0xb2a1b0c33d0252 0xcf41b0815b01d6)) (q (w 0x4ac41880ce8597 0x1b9c66782ca86c3 0x60c0ca818b0d3a 0x19401182790f42) (w 0x44e588248597 0x9143a887cf0aee 0x19643c4809f0142 0xf560bf80550286))) (q (q (w 0xa5c56688f11815 0x9143a885770002 0x3244270881c8843 0x1e241228421067a) (w 0x1a744f680950f9e 0x5fc1ea86e70342 0x403282cb0e0e 0x8c13c87a10306)) (q (w 0x50c13e817e80cb 0x1c1c34e86e702f6 0x1b140c881a7033a 0x8e0c1802300ca) (w 0x302a032c0c102d9 0x22c19a42798aee 0x9f60068b148117 0xb2e033814502c9)))))) (q (q (q (q (q (w 0x2742011c0230ff9 0x6d40bd43358666 0xcd62b8833487ab 0x1e5a210c49109e5) (w 0x41438a44398992 0xabc3924449820e 0x91c12680ce88a7 0x125e0f18a3e88df)) (q (w 0xc3224dc3c109c9 0x245d944cf8266 0x161e5ca853d801e 0x1a141c18a530d9d) (w 0x2fac35844318862 0x14fc37745b38eb2 0x190e15787868c2f 0x12230bc6170bc5))) (q (q (w 0x14cc536464b84da 0x1ac407b87588ca3 0x8f411c8bde8ddf 0x8f656b89888473) (w 0x1d6218ac315189d 0xabc186472b989e 0x14cc5368a328e5b 0x4bc017890c8e7b)) (q (w 0xec44482250262 0x89629f82a105f2 0x302a423c1410981 0x22165a98853914e) (w 0x8aa43dc87b0699 0x302a1e3c3c70ca6 0x8bc5a4465397b6 0x251e21a8592921b)))) (q (q (q (w 0x259604780370199 0x31a2438c8711815 0x14dc2ca40b5816a 0x1bc21b80ce92fb) (w 0x270e07381649313 0x35fa4e7c2bb14dd 0xb41cd49d18856 0x177416385e2805b)) (q (w 0x9a45f88266858f 0x83610686288737 0x9ac29183ab0059 0xb629b81fb12fa) (w 0x18fa291c2e50c21 0x9143ab453785be 0x122c24686488c53 0xd6410c823e93c3))) (q (q (w 0x182c4fe49ef86b6 0x280e2658a4693fb 0x1dc2518c5731815 0x27c4474a3390de) (w 0x28fe53c84bc911f 0x26f413680890555 0x1e2c16f8774948f 0x1fbc0a0878694df)) (q (w 0x2a6664b879694f3 0x1bfa551c8e31815 0x170c61f4aab8e4a 0x2b761478b0a9567) (w 0x2c0e05285590821 0x2c34585c5590829 0x294581858d04d6 0xed458685308b1b))))) (q (q (q (q (w 0x294299858d04da 0x2bc435743b583c6 0xecc21f458d8efe 0x2c0e2b284308767) (w 0x228a58ac48f09e5 0x11da50cc4e91432 0xcfc4524b4381f2 0x17fe2ff869c867f)) (q (w 0x2d2614c829f12c1 0x25c2366c1b90d99 0x3140324b9585ba 0x2e960df80ce80cb) (w 0x1c0c3fc81910d81 0x1bfc0c78a989767 0x2f0e68f818f8d76 0x2d0233ec4910cf9))) (q (q (w 0xcce4538c0b0666 0x17845f8c4610899 0x2ddc37f4c078e92 0x21e45d587fa9827) (w 0x2eae149850a90f3 0x1df260ac1b506b9 0x30663c3878d19fe 0x1e9a621c60b0e15)) (q (w 0xa441ae4c459a9a 0x31a632887b69897 0xcfe0b7833f1815 0x2d863578ce516c1) (w 0x1e2c3c68b9d0f11 0x9141ac830f139e 0x42c1988b4105da 0x9b457e8b0d131e)))) (q (q (q (w 0x9f402d86d31302 0x36c0188b330e8a 0xcc45a0889702fe 0x283c4d780a5166a) (w 0x1dfa5cec2450f06 0x60c0d88cdb1afe 0x2d042fb8245173a 0x22944cb84170662)) (q (w 0x29840d8895e973b 0xf44455898b005e 0x336c6bf498b848a 0x1e1c3bf842b0bee) (w 0x60c0d882450d12 0x2d0414882931907 0xbc4554c978662 0x325c44b817f00ba))) (q (q (w 0x2aa264bc0a5048a 0x225c0a58ba9064e 0x41c2c6813c9553 0x29843bf88df0856) (w 0x2aa40c181b1036a 0x9b402f88ab0796 0x260414285f7192e 0xa4c3c380a50f06)) (q (w 0xcc45a082910d12 0x36c0bf405f848a 0x1df2554c0a5112e 0x24e612281331272) (w 0x237c0828ce509ed 0x2aa40da89399272 0x1dfc369842b0342 0xf042fb805f15c6)))))))) (q (q (q (q (q (q (q (w 0x1e1c05287831302 0x2d0414886890526 0x5f202fc2450662 0xa4414980a51906) (w 0x1df2641c3311682 0x130c6418133097e 0x17e12283c100be 0x9ac198898b1681)) (q (w 0x16524c5c0a500be 0x104c3c38c83961a 0x1b4c49c84170856 0x6dc0d881b50d12) (w 0x262c554877f0306 0x2e741e0805f04d6 0x22942fb8245014a 0x9143bc83311682))) (q (q (w 0x225a02fc629144a 0x2cd40db829104fa 0x17e590805e914b 0xdac20a49399816) (w 0xf8c209498b86d2 0x8441544a25882a 0x19d41ab42a986ba 0x2c8667b88008ceb)) (q (w 0xada53bc1b714ed 0x5046088a270b32 0x25c2094b9d8992 0x146e28d8a40992f) (w 0x1842520c53f0b29 0xbcc1aa4cc7891e 0x170c4344cd7853a 0x335e0df8cd690d3)))) (q (q (q (w 0xb2a13ec01104f9 0x6b461442cb835e 0x185630a89d099b7 0x220a4e8cd4f1639) (w 0xde46cf48838ada 0x33762e48b42963b 0xe7a511cd4f1445 0x306c567439f9a9a)) (q (w 0x33ce6a78d58959f 0x302a587c379161d 0x7b429e4cf78b82 0x2fd62dd8bf48a7b) (w 0x2b20e4c1c90c6d 0x170423a40ad86da 0x836280820c8c6f 0x28c2280c5c71591))) (q (q (w 0x183c29a45c58b8a 0x8960dc82248a6b 0x10ea016c28f0059 0x18640a44a3186f6) (w 0x90e0f082428293 0x31d227ac5f309e9 0x306c2344ac9914e 0x6e60dc834088d3)) (q (w 0x156a138c34504e1 0x1645b685910a32 0x8bc133856715ee 0x229c1a540598512) (w 0x16e444143418686 0xdf61be8b1c9107 0x2c3a57bc60f1a39 0xdfc51843818702))))) (q (q (q (q (w 0x90e14382429463 0x22564cb411591 0x17ea587c2f305da 0x3fc5a34b1d8a66) (w 0x306e4688048968f 0x10424b5c96b0de1 0x1b7a419c8331236 0x25dc1ad491b8272)) (q (w 0x93c3c94977850a 0xebc28d4793849a 0x206c18487028a37 0x30fc3bf4c758dc6) (w 0x13dc4e58cb499ff 0x2c763288b1c9a33 0xce627b833909e5 0x124465a84c90d71))) (q (q (w 0x347623684f71afe 0x1aea693cd270efd 0x2eca0c2cc9d030a 0x1fe40c18d331a2a) (w 0x1b242b187729a6f 0x5b26cfc801104e 0x51e0a68147009e 0x302a6d1c1bb1189)) (q (w 0x35cc3854db78b7a 0x5043bc4d738de6 0x347a6dcc6f90f8a 0x63a6e0c18316c6) (w 0x63e0c18dc116c6 0x1d943bf85c7187d 0x8bc1cd4dc18ff2 0x1c0c6c286f09b97)))) (q (q (q (w 0x310c37f4dcd8e26 0x1d8c33b87729887 0x206a33bc7130de2 0xa0c43d4d9d9b3a) (w 0x36f66de87a290f7 0x1d5a4b5c96b0e11 0xb7c40f4a6f94de 0x207a6e7c76d0f3e)) (q (w 0x37463e887ff1176 0x1e12057c0af0b29 0x1b2a6e9c7570b8e 0xb745034dd5942a) (w 0xa0c3404a078d4a 0x35ce6b986f50e0a 0x3692697c0fd1a5d 0x20f45cf4dd7908a))) (q (q (w 0x13243e9483d903e 0x376e244866e9bb3 0x1e326eec20104d5 0xc9647e86d3064a) (w 0x1f120a3c14702cd 0x15cc40c48fd9bb2 0x21940c34dd98fa2 0x214a6f0cd751bbf)) (q (w 0x69c27b48539682 0x1c540178ba29bc7 0x5fc55489af0716 0x21a450e4ba3814a) (w 0x16bc3ba81ef0f42 0x1d645d180310e2a 0x2940bf80f11552 0x1e7c2b6879c90d3)))))) (q (q (q (q (q (w 0x37962b6881a9747 0x2b625e3cbc71049 0x20c43aa4de79596 0x67c34a475588ca) (w 0x67e6a486df0f2e 0x5fa6a4c41d0f0d 0x37a60c180ff0042 0x37ae0c18d150325)) (q (w 0x291a520c28f1481 0x8d40e44a478462 0x11e6088307008e 0x9b211acdeb1ae9) (w 0xabc50a4deb83fa 0x14cc3aa8ad09bdb 0x24f649e85948eab 0x2f5e3848bd706b5))) (q (q (w 0x4aa6f7c2ed06a9 0x1b4a6f8c12f057a 0x2f843be81371802 0x2f8627c8bf2826f) (w 0x293e5a58a4f189d 0x130626083ff08ed 0x300635c82dd0f29 0x28fa628cc510ec5)) (q (w 0xff44244df39bb6 0x187a1fec5f908ea 0xb5c16d8af304b6 0x221c1f689d684b7) (w 0x2c0e1bf8b029093 0x1a8c35d81a30d61 0x66e0cd86de8d47 0x1c52555caab0ec9)))) (q (q (q (w 0x28126fac0fd0206 0x3ec57249e793ce 0x27b461688b11412 0x2b962bb8b2e940b) (w 0x1c526fbc49d0c21 0xef26fcc17b0286 0xf4457d42238446 0x2bee6a88393077b)) (q (w 0x227e2d282af113d 0x5a25b2c09f16c9 0x3403380ef0582 0x378e20f8de281df) (w 0x2e7a49cc3f91271 0x11740954dfb891e 0x37fe237832a9bfb 0x1dfc3fd8a6b1001))) (q (q (w 0x252e014894a9c03 0x380e40d8575187d 0x3816381830b0fd9 0x1c412883f102d1) (w 0x37f62318dfc84a3 0x13ca6c2c56d1b09 0x8541004e078bce 0x2a9c2414e09804a)) (q (w 0xba42e6823a954f 0x2cbc374423b85ce 0x1b4449786d285cf 0x1ba42db883f09f2) (w 0x1b8c2bd856f0db2 0x227c36e42e98ada 0xba436986d10db6 0xb9e37485a505ce))))) (q (q (q (q (w 0xba6305857f0bdd 0x15fe0a2808702f1 0x22e6c095105d 0x50c33646db8b86) (w 0x4041ea492f828a 0x21540d380169c17 0x97242ac105020e 0x148212ecbbf1026)) (q (w 0x28941c14c339866 0x185e29f86169c1b 0x15fa707c10513c5 0x1d1c706457f835e) (w 0x6c43a24e0d8726 0xc9c19480129c23 0x32ee65d87f89c27 0x5f4318809f1155))) (q (q (w 0x385e59f86889c2b 0x10862fb819d0841 0x27c07f8a6102ed 0x386e0da8c4a9c33) (w 0x386c34481a109e5 0x1abc1ed8a490bee 0x1c4c12284c90842 0x31ac4574e1b96a6)) (q (w 0x386c244877b06b2 0x108435783db036a 0x13245a98713048a 0x1aba210c46d029e) (w 0x31ae3ab81b50ac6 0x9841ac830f14e5 0x1e243c585a50e26 0x1e2c2d28c6b048a)))) (q (q (q (w 0x29ce12287890e26 0x17dc0c181b71c2d 0x1324122871300be 0x122426d4c6b96a6) (w 0x1e1c34485e10342 0x22bc14982910586 0x29cc635835d06b2 0x53c5248b53048a)) (q (w 0x108409e871304c2 0x174c1648948829f 0x17dc3c5877b0b4a 0x9143ab813d0bfa) (w 0x2f444628b2484c3 0x9143c482611b06 0x1c4c5a981b11492 0x53c12286d30f0a))) (q (q (w 0x5fc08389a88593 0x20a470a8b55028a 0x53c16486d30362 0x29245a98713048a) (w 0x6040d88a60829f 0x22aa164c10702fe 0x2d541648afd0462 0x3845964421848a)) (q (w 0x1c02f83f90302 0x2cfa539c713020a 0x17c26485f70342 0x31ae0d88828965b) (w 0x24c3448b2d0da6 0x1c4c122842114e6 0x53c2878a4916a6 0x24c30686888843))))))) (q (q (q (q (q (q (w 0x183602f824500f2 0xf0a275c4eb00bd 0xe1c3008401158e 0x123427343c380be) (w 0x107c275807f0786 0x6dc6b4407f80be 0x8bc03f86890522 0x1c4c130860d15fa)) (q (w 0x1c440a7850f1492 0x4f412287830f02 0x3440038b530842 0x9ac6b0820080ff) (w 0x1c1488093036e 0x17f41228b6084c3 0x91403f87888787 0x4c411185e480ff))) (q (q (w 0x360c16082c31c32 0x1dec56683591302 0xcec0da87830912 0x2ac20f83c307b6) (w 0x9143ab84c90e26 0x53c210813d070e 0x2d4c03f8b5500be 0x26c4592414f9492)) (q (w 0x30bc13589a903f2 0x1a2414881b7121a 0x91403f8b55029e 0x1dfc5248b530e26) (w 0x12243a5407f848a 0x16946638611027a 0x19620a7cae90d8a 0x7e653889b51052)))) (q (q (q (w 0xcee04f80990cb1 0xe241c3c2450f11 0xf0e10d835c8713 0xe221edc6ed13dd) (w 0x16043fe44018b02 0xe1c00082788843 0x1b14172814e89cf 0x208c41289b1037e)) (q (w 0x275c2b389610cb2 0x251c21a88e91246 0x207440b82a31a8a 0x1dbc00085710aea) (w 0xe1c0008c0b0046 0x1ff421087510f9e 0x2a9450c414f8fe2 0x8e428144eb8726))) (q (q (w 0xf5c246848b0572 0x244433784e3162a 0x50440487b90992 0x205c27587e1104a) (w 0x65460585710aea 0x4383814f0d3a 0x1fc43c48751070e 0x53e3e787fd0842)) (q (w 0xa645a485b117a5 0x2f8c2a488870862 0x1eec4058bd10a66 0xae458a88228573) (w 0x15c42ba881d102e 0x11b441284c90712 0x1ff421087f10ea2 0xb2215cc7cf0046))))) (q (q (q (q (w 0x1174707446d8142 0x34fc04d8b750cb2 0x11b44ae8553131e 0x15d440e88170726) (w 0xae43f083890ae2 0x1eec40587cf029e 0x1d4413c84210ea2 0x53e1c380010842)) (q (w 0xe2215cc4e70ea1 0x419a44e7914e 0xcd60a787a10ea2 0xae60a788a70571) (w 0x1f82273c14f09cd 0x13cc2448b8119e6 0x10d42738575102e 0x207455282b90f9e))) (q (q (w 0x1d441c382dd10ba 0x1e8436281a9114e 0xae63b787f1029e 0x30dc61584970549) (w 0xbac41189d7031a 0x205c0a787a105aa 0x105c41b87510aea 0x1e8436281a9114e)) (q (w 0x207415c869d029e 0x2092152c751066a 0x6a445382a50502 0x139c0a787a10d8a) (w 0x21604287a0854b 0xae6412830b0f11 0x3362152c2a50ff9 0x415c42eb8206)))) (q (q (q (w 0x53c3d080230ea2 0xe1c1a542b98fe2 0x9de2018276866b 0xa945a281b3136a) (w 0x1e82152c2b90e0e 0xd2c24bc14f12c6 0x10d434e82750697 0x15c42bb881d0f9e)) (q (w 0x8c4538751070e 0x139c412814f0f42 0x8c1c3834a89cf 0xd2e0a788a70f42) (w 0xe1c15285f50d39 0x1e8401188a70ea2 0x135a152c497029e 0x15dc3e784cd012a))) (q (q (w 0x9d434e87891816 0xa9437387f10696 0x229c3a883870002 0xae4383814f0f42) (w 0x2bea0a7c82509ce 0x122424787e105d6 0x9da152c14f0f76 0x53c0d68a091742)) (q (w 0x9ac56281c484ef 0xae614a881c838b 0x183c3e7856f0711 0xc458582eb9046) (w 0x53c014826d0052 0x4242d786588697 0x263a1a5c14f0696 0x8c41758afd07a2)))))) (q (q (q (q (q (w 0x42432c810b0676 0xbae0a7834b005e 0x4d418e8951029d 0x1e2441286e70e0e) (w 0x9bc18e83348697 0xd445e380e2866b 0xcd43d0898106a6 0x60c0a7880b0696)) (q (w 0x1c1c09a8421104a 0x1ff2071c7890dce 0xcd60c18bc70c2a 0x8ac15886390cd5) (w 0x17bc11b804500c2 0xcd45e2822b82ae 0x2f7c12980970d3a 0x53c210831d026a))) (q (q (w 0xcd60c188250dce 0x18c15886230cd5 0x8ac11b804507c2 0x15bc5e381570bde) (w 0x2f7c12983350f9e 0x302c412831d026a 0x108437387070306 0x38c0a783870002)) (q (w 0x89c4a940638f12 0x53c18e838717be 0x4d609c87f081c7 0x1b9c210818301c6) (w 0x18c05288250f12 0x320c20940e3829e 0x1ff45e38d7f082e 0x38c3d0829304d6)))) (q (q (q (w 0x53c05284210306 0x1852071c81d00c6 0x2a2c4ad87fd09a6 0x1b9c1378183029e) (w 0x1841e3422b904a 0x2f7c25f8237008a 0x4d45ef404582ae 0x38c1158269044e)) (q (w 0x1b9c18e814f014a 0x18603188250f12 0x127428181d70ac1 0x17bc20d841908b2) (w 0x134c6bf89fd0bda 0x1ff43e781830f72 0x272a071c6c50dce 0x33546bf41578ade))) (q (q (w 0x134c0ab80e30366 0x60c1c380010ffa 0x1843e786e7063a 0x1084412878900c6) (w 0x38e2b68c3e80c7 0x1ff42b1849d1c0d 0x371c19e88230d8a 0xc5c3d088e50ede)) (q (w 0x53c4058bdf061e 0xbac0bf41578842 0x8ae2c187a083af 0x207421584210501) (w 0x1ff40a7829312b6 0x10ac2ff42378686 0xc743738d7f029e 0x1ff42108bdf061e))))) (q (q (q (q (w 0xc02140c7fd1202 0x7846808da304e6 0x8dc0a7815703ce 0x1b9a140c281103a) (w 0x372a140c2811926 0x55c0a782b183c2 0x20720abc281046e 0xa0440b815701c6)) (q (w 0x209411584210002 0x127415286c481c7 0x8ae07c876e82af 0x1f8211bc2931829) (w 0x9dc0d78b8103f2 0xa060dd8d1483f3 0x10ac3e78c970d39 0xa9620b814f083a))) (q (q (w 0xbae1358b0d0825 0x53c66a841d0571 0x162c48f42b987f2 0x265c4e2855b0496) (w 0x280c3f84335935e 0x29413683350782 0x5543d0433d829e 0x1f3c2b7881d0526)) (q (w 0x9bc200814f067a 0xcf65cd87a082ab 0x75a1a5c0230035 0x360c0d8881d15c6) (w 0x1e8414982911302 0x53c40580a50696 0x554373827704de 0x75e01180e3044e)))) (q (q (q (w 0x2074149801b0f41 0x75c00dc7cf0ade 0x9bc2008023029e 0x6c452c87a083af) (w 0xe1c44b81350dce 0x9bc2c08023029e 0xd2e3c481d70266 0xd2c3e782b909ed)) (q (w 0x1dbc36287e11702 0x160401180fb020a 0xae446f801a8573 0x9bc2008023029e) (w 0x6e3c481d70266 0x9dc11881550dcd 0x6c19d81810806 0x53c3c481d70266))) (q (q (w 0x1b9c0d8833c82ab 0x55436281350ede 0x4cc00d833b02fa 0x53c137878903ae) (w 0x1dba00dc5810046 0xe1c00080f1129e 0x29413581ef0d8a 0x38a0aac14f0036)) (q (w 0x1e2411380230266 0x1e820ebc14f11a2 0x237c44b81b102aa 0x55600d814f03ae) (w 0x1b9c09ac13501c5 0x89c011878902aa 0x55600d814f11a2 0x1fc20ebc2eb0b29))))))))) (q (q (q (q (q (q (q (q (w 0x8c299882315d2 0x7e466a42b9904a 0x160401184f31afe 0x7e641281551202) (w 0x160401182dd1875 0x1dbc0fc86e70d8a 0x4d6113813485d7 0x6c011814f04ce)) (q (w 0x258219ec1f90dce 0x18c15c8c7d1362 0xbac3d0833d03f6 0x1b1400d814f03f2) (w 0x15cc40b856f103a 0x1e240aa84010f9e 0x294030817e82ab 0x6c13e840304ee))) (q (q (w 0x35fa030c155029e 0x27b40308cd5178e 0x8c0a7827d0806 0x55413b801b0b02) (w 0x3ec031817a80c3 0x9dc0a782690676 0x1b9c00d8023026a 0x1843c4815504ee)) (q (w 0x9a411380e28037 0x2092030c023029e 0x18404b869d15f2 0x1c1c011814f0282) (w 0x1fc43c4881d0036 0x208c20b89d680c3 0x19bc26481571afe 0x20943f885810046)))) (q (q (q (w 0x5043c4406180c2 0x20943f884c909ea 0x100401180610f9e 0x2ba030c01b0e0e) (w 0x5040718227149a 0x8c3c487f10992 0x209400d87070b02 0x18440b856d103a)) (q (w 0x212030c14f0802 0x53c011826f0526 0x8c27b406180c2 0x8ac23a40638b02) (w 0xa941c283930fc2 0x6c383800100c6 0x15b440b856f0f9e 0x62008061103a))) (q (q (w 0x15f4211842718a9 0x20942c088090f72 0x15bc3e7800102ae 0x18440e856d102e) (w 0x8c5e040018802 0x209400d87070b02 0xe3454440018002 0x87410885248037)) (q (w 0x600087fc8047 0x21ba030c1c302c5 0x1b0a031c15302a2 0x173a042c6b50ade) (w 0x302a057c5a50c0e 0x2a5461e40e38b86 0x12dc2cf4135862e 0x1694157886f189e))))) (q (q (q (q (w 0xa54606414f8b7a 0x1aa40a18ade82a3 0x1ad421a8d451246 0x15d42bb86c30d82) (w 0x1ad20a9c6ab0ae2 0x9b4361856f1616 0x2dac0178031052a 0x24c0bf80db0d52)) (q (w 0x54e0a98ba1185a 0x55624482c70925 0x55e0a2814303a1 0x222a0e1c25b17fd) (w 0x1aa20fcc4c5098e 0x8464da8a711052 0xb2a115c3430665 0x297c35b40ef81de))) (q (q (w 0x60c5ea86ad0422 0x38e071800084b7 0x54c64c861904b5 0x1aec64c83430d46) (w 0x27520a9c183034a 0x96e2178a2500de 0x2f6213bc5c31881 0x182c36442a59966)) (q (w 0x2f5407186ac8573 0x1b0c2b886aa81c7 0x1b0a163ca93183a 0x15dc2b886b51a8a) (w 0x1aac1488a6885d7 0x5f402d80e305d6 0xae435986a9010e 0x2071ca710d76)))) (q (q (q (w 0x1b6c4f942eb989e 0x1ad42bb82b90d5a 0x5fc04980950d56 0x327407181050d5e) (w 0x1aec0a986b10306 0xae615c86ba81c7 0x1c2434f81950ffd 0xcee16a87248667)) (q (w 0xcf626d8a8309e5 0xd2e5fb860b0e69 0xd463fc860b1035 0xe1e350860b0d29) (w 0x1dca1c4cbeb0fe9 0xae21e3c7650c16 0x3e407b8c431902 0x1e321f0c3c7114e))) (q (q (w 0x1b7a200c77f0c16 0xe0a201c6eb0c16 0x35d220cc6650caa 0x251a1afc18306be) (w 0xabc200441b8546 0x10762fb85f105a6 0x10863fa860b0fcd 0x11663d8860b0f81)) (q (w 0x9045b684071445 0xe0c2ec846106ae 0x29fc44385930b22 0x10641a582990ace) (w 0x229c22c8ac11b8a 0x269c3fa44078a1a 0x182c4d387e68833 0xf1c00084010832)))))) (q (q (q (q (q (w 0x101e203813d0b46 0x229c17a82ef0695 0xabc18487f48833 0x100c62184011292) (w 0x12242578865036a 0x101c1bf8379078e 0x124e453813d0002 0xf1c20ec1f50839)) (q (w 0x4f41f08c2b06a2 0x4f41f084930832 0x106416183590002 0x2a444ee43e1914e) (w 0x2f8c1a844938be2 0xabc24985550a02 0x94c2c785e30802 0x14342d18459078e))) (q (q (w 0x4203856506fe 0x24dc54644978832 0x14cc1a881f5095f 0x17c424b85290bae) (w 0x101c1bf83c70be6 0x12ba24bc34b07c2 0xd440fa85f30be2 0xf1c29485d70a66)) (q (w 0x180a257c40706fe 0x8cc5f18005001a 0x100415784930aaa 0x12bc2c785e3085a) (w 0x41f0849701e2 0xf1c12984190696 0xdfc28685a308b2 0x16d21f0c4070aca)))) (q (q (q (w 0x274a249c37f03ce 0x159424983e10a7e 0x177a1f0c8a7080e 0xd42203c3e10832) (w 0x10641e38c37083a 0x36c220ec00107c2 0x4f4218844708e2 0x14241a884590be2)) (q (w 0x108400085650912 0x106461b840706fe 0x6dc1c3443187c2 0x229c03c808302fe) (w 0x229c1518b08870f 0x250433a88a688e3 0x7d42fb85f3070e 0xe1e09c83c7055e))) (q (q (w 0x10b44f3807307ed 0x11c41c38db10796 0x360c20184d90802 0x232c15c80f31886) (w 0x159400084210862 0x106461b8351078e 0x229c29f834b07c2 0x1ce20e80f1080e)) (q (w 0x2b2c09e80f70571 0xf1c20e80731582 0x1784203850908b2 0xae2039c3e10832) (w 0x2b04565813d17ca 0x17c400082af0bc2 0x7d40f483e108b2 0xf8c20083c706a2))))) (q (q (q (q (w 0x221c1ab824116da 0x1cc14c85670b26 0x2ffc000434b914e 0x7d41a582d50802) (w 0xa642b3888706a2 0x182445383c700e6 0x4dc25e407391e2 0xd460f789248697)) (q (w 0x18221c3cb4b0001 0x17dc03980490526 0x25e41cd43e1914e 0xd741ad8d431b8e) (w 0xf8428588f1114e 0x17dc03980490c12 0x275c56d843c8807 0x255a203c8f11092))) (q (q (w 0x2344203839b1186 0x100c62181b1036e 0x1cc02483e10c12 0x17ea1f0c8a70bee) (w 0x23c4526839b05ea 0x17dc03980490526 0xb5458e4403914e 0xae407982d1080f)) (q (w 0x100c29988491bce 0x142c1f088f10be2 0x124149826703de 0xf1c45385f700e6) (w 0x8bc15cc60908b2 0xf862fb80730092 0xf1c15c82270fb5 0xd5c18780010802)))) (q (q (q (w 0x229c14983e10832 0x18242fb80730092 0x194c024407391e2 0x1cc43842b980e6) (w 0xf860398938878f 0x30fa200c0731815 0x1cc13c440380e6 0x2a64462818484f3)) (q (w 0x1ac220cc16f0306 0x1fc3c6441d82a6 0x2ce203fc245141e 0xa4456644218d2e) (w 0x11660398a5e8863 0xaec0b683ef17f9 0xc5c6274471857a 0xcfe039833e8927))) (q (q (w 0x82c15782d7008d 0x3d424883fc808f 0x82e1448b5c81eb 0x2cfa24bc3171739) (w 0x1cc55944af80e6 0x12fe6cc8718896f 0x1d7c3b684e10ec9 0x135e03989ba899b)) (q (w 0x36da26dc9830c21 0x2dfc38444e780e6 0xd36039834c89d7 0x13da1a3c073068d) (w 0x1cc27944f780e6 0x140603985d289e7 0x173a281c0730ba9 0x1cc2e8450d80e6))))))) (q (q (q (q (q (q (w 0x158603985e88a7f 0x17aa2bec0730bdd 0x1cc6bf458180e6 0x13c603984f08b07) (w 0x228a1a4c0730691 0x1cc484458b80e6 0x13b603984ec8b3f 0x27222e7c07312b1)) (q (w 0x1cc5cc45d180e6 0x175603989fe8ba7 0x1f0a2ebc07316dd 0x1cc33445d980e6) (w 0x141603985048bbf 0xf7a2f2c073106d 0x1cc4a643df80e6 0x137e03984de8bd3))) (q (q (w 0x27a22f5c07319d5 0x1cc67b45ed80e6 0x1636039858c8bdf 0x28622f8c0731875) (w 0x1cc57845f380e6 0x171603985c48beb 0x34722fbc0731629 0x1cc68c45fb80e6)) (q (w 0x17fe0398cfe8bfb 0x21ea19cc0730671 0x1cc49e460180e6 0x18260398aa28c0f) (w 0x3702305c0731b99 0x1cc701460d80e6 0x18660398c168c1f 0x378a311c0731b09)))) (q (q (q (w 0x1cc09a463980e6 0x1ce039833c826b 0x1e5a19ecbed0d15 0x60c1a646539c02) (w 0x2540a1819e8cb3 0x19960c1817f02f6 0x2c72334c0a5105d 0x15bc2ff466b8526)) (q (w 0x27c16445ff8ff6 0x1a5e0d88ba08ceb 0x2d0234ec91d09e5 0x20b420043318662) (w 0x1aae2e184008d47 0x1002359cc850801 0x9bc1a046b78b8e 0x1b9e2d2853e8d8b))) (q (q (w 0x1bb6241844b1365 0x1e5a3a5c4af0ebd 0x24c21c868b095e 0x19a43c887a50302) (w 0x37b436a44398f36 0x1e5421c81430002 0x10e622487750f4a 0x8c09280c30085)) (q (w 0x9ac01a85250772 0x7f41cc8ab102fe 0x112421c8715167a 0x1e5450a86d48087) (w 0x1dd415788db028a 0x1b6c3d282af131a 0x10c2d781ef0eea 0x2bf2021cb530002))))) (q (q (q (q (w 0x30e00280990462 0x160a092cd8d0801 0x25d446d4399882e 0xcc41a6826f04fa) (w 0x35aa1dcc1ef0b86 0x5fc5d0810117fe 0x7bc04c83b90306 0x16c32c86308773)) (q (w 0xee44de826d04de 0x1b121dcc3310132 0x10e60a2827d064a 0x2212257c5190b5d) (w 0x19662b785198686 0x236c08082dd0d86 0xd0c1dc82dd0d6a 0x1aba345c8db0202))) (q (q (w 0xcc407881011182 0x60c21c46c58b86 0x7bc362818102fe 0x2641dc852105ba) (w 0x1a2a198c3430662 0x7bc136894300b6 0xcc4157853305a6 0x8f435486af0132)) (q (w 0x4140788db305ba 0x170c43683430202 0xee45a588aa8663 0x4140788db30662) (w 0x83c2f743318686 0x1f9c24787f28773 0x1a2e074816a8873 0x1002362c2d51779)))) (q (q (q (w 0x5340b447519b86 0x6fc625414d95fe 0x1e260d481528edf 0x1de23cdca7119d9) (w 0x1e863c3877f1176 0x18e455c8a710d0d 0x13ca182c765060a 0xc1435647b9833a)) (q (w 0x1ab2182c489094e 0x122426184a90f72 0x1ee42e887708f73 0x1ee6368820f0eca) (w 0x21fc4ea86390d0d 0x1dc425486ad090e 0x1d943dc8ab90ba2 0x1d7c314838307e6))) (q (q (w 0x1d74418820f0912 0x2cdc24184650ed2 0x2cdc3af8483060a 0xc142f7813c860b) (w 0x13ca182c20f0c52 0x6744fe44658912 0x1d5c6e184028c73 0x1eee1bc8cd08f73)) (q (w 0x1d9424486390ee5 0x2e9c3b946398da2 0x18e435684a90ee2 0x18e636887570eca) (w 0x18e409e86290771 0x18e638984008773 0x1d923e1c6290801 0xd62232c4c308ca)))))) (q (q (q (q (q (w 0x65c356875905ee 0xec5d247cf8322 0x5841938a0d171a 0x1f3c35687590d0e) (w 0x11940c88197032a 0x20c437887650772 0x83c3a887690eba 0x283460741618c52)) (q (w 0x6a437887591966 0xadc3b144658322 0x1f6e0c18acc8f9f 0x7ec146809304d5) (w 0x1f866678b16851b 0x1c3a3f8c19d0ec9 0x20265388c6b136a 0x202e34381a10ec9))) (q (q (w 0x1d9240bc1a30ec9 0x26d45c9481d8316 0x3240338b929047 0x2d1455c482582f2) (w 0x1bc40ca8764906f 0x21b60d5876490bb 0x2b9c3b648718eb2 0x21ee5848c910522)) (q (w 0x1f0a442c7db1b85 0x222e14b8b1710f6 0x15bc2b88c1b0ebd 0x10d455a87369147) (w 0x1004451876d1162 0xd746078b170482 0x222e0c186291116 0x46c2c98a770999)))) (q (q (q (w 0x303c58b846f049e 0x222c0c1862906ba 0x2c5c43d840088df 0x11be314846f052e) (w 0x46e183b90bc1 0x2e3458b83590586 0x11bc4428183052e 0xee43f886ac8773)) (q (w 0xee6368880b0da2 0x1b441dc881d0de1 0xd7409380ce8773 0xee440b8758824f) (w 0x21945c643b98da2 0x4a45c98dbf0eb2 0x1d62237c3b90306 0x2e3441284cd9b7e))) (q (q (w 0x19c23780eb02b2 0xee40c180c9019a 0x1d646338dbe88df 0x56407383550e1e) (w 0xee4033818302be 0x36fc1ae875882bf 0x60c0af81291726 0x30606083b900ce)) (q (w 0x2e4a3f8c3271719 0x1fc43ac8dbf0596 0x4c4094883100ca 0xee40c1875d0ed2) (w 0x36fc41b8a128597 0xb2c0758b8d0eb2 0x60c23780c1018e 0x23438742cb8772))))) (q (q (q (q (w 0x22fc506446f810e 0x11bc6df875906aa 0xee416580bb01ce 0xa438740bb8306) (w 0x4a4405c05501b6 0x1da406080bb080a 0xb2c1dc81830eba 0x33c3f88d308177)) (q (w 0x384a060c3b90306 0x3040598355117e 0x1c3c06d8dbf0eb2 0x2ec1dc87691726) (w 0xb2c0c181290052 0x5940b080008167 0x2cc043806700aa 0xb2c1dc81830262))) (q (q (w 0x3065c684cc8167 0x2ec0c1815f019d 0x3ac06040bb8166 0x39c23780bb0772) (w 0x2ce1dc82cb0166 0x2e34506836102d9 0x1d743b482ed05e6 0x48c08f83b90306)) (q (w 0x32432b82a68177 0x20a423740c1818e 0x24ac6df89ed0182 0x211403780bb0eb2) (w 0x1d743b484a30952 0x2cc08f83b90306 0x2d415d8dfe819f 0x47c0a181791a62)))) (q (q (q (w 0x1d743b48dbf0246 0x1d6405983b90306 0x20c41238064816b 0x11bc06380c90182) (w 0xdfc05a8dbf13da 0xee40c1875d0ed2 0x1d640598123023e 0x2d656583c680cb)) (q (w 0x18a43ae876900ca 0x2d2032c0cf041e 0x1d743b4806500de 0x33c10783b90c52) (w 0x2c5c03680ba80cb 0x19605983b900ca 0x39c0ac8c670e1d 0x1940c18b930256))) (q (q (w 0x1d646df83b900ce 0x2cc1dc806d162e 0x2ee123832a816b 0x3061dc88231b7d) (w 0x2834063880b02c5 0x60c17682f3171a 0x1d62067c1170772 0x2d405980cf0182)) (q (w 0x2d40bf8dbe816b 0x11bc6df40c18306 0x2d409580e70182 0x1961dc80650306) (w 0x1943ac87e10165 0x21bc00040658772 0x942059c773061e 0x39c1c1870f00ae)))))))) (q (q (q (q (q (q (q (w 0x1d743b4816301da 0x1d6c05983b90306 0x2ca02bc7710eca 0x3ac69881650986) (w 0xee40c180570966 0x1f841aa40578ee2 0x2ae46df8759141a 0xf41dc818300ae)) (q (w 0x2c405b803b006e 0x2ae446b405780ca 0x1f6c3ac8dbf08de 0xdc1dc818300ae) (w 0x5f202bc065016e 0x28343ac8dbf1572 0xec01b83b90306 0x2e4a058c05700ca))) (q (q (w 0x2ae40bc811505b2 0x19401b83b90306 0xd6202bc0b100ae 0x15c6df87590236) (w 0x2ce03280b10306 0x1d640b087e10259 0xee405980571b7e 0xd52059c0010306)) (q (w 0x60c0758121171a 0x2c5c1aa40b58772 0x2cc0b6806d017a 0x15c6df8759016a) (w 0xee40c180650162 0x86c5c9812880af 0x283442e88b90e62 0x1a1c1dc818306b2)))) (q (q (q (w 0x1ce442e406580ae 0x2c5c194816d0492 0x1a1c1dc818300ca 0x15c343887100ae) (w 0x15c438868680cb 0x2ae4467870e8163 0x336c0c180b39abe 0x1a1c3b281950de2)) (q (w 0x1daa05ac3b900ae 0x1db43b88cf517a2 0x283445c829f17ea 0x1e4026857702c6) (w 0x5143a287371126 0x1bc40c186291742 0x1d9405a875f032a 0x15c34383b90162))) (q (q (w 0x4ac182800080f3 0x1c3c0bd817f0042 0x336c05a80791726 0x1943b281950de2) (w 0x15c34383b90306 0x2fd4550813c8043 0x21e429a87650ed6 0x9bc5c487710eda)) (q (w 0xd6439c82f70246 0x15dc07580570c52 0x39c3878a090e6e 0x5ec010815b0ebe) (w 0x21c41dc8b930306 0x1a1a032c0570d0e 0x1f3a03cc05710da 0x1dac000885b1792))))) (q (q (q (q (w 0xa7c3b2876d19ea 0xd641ae830f141a 0x46408b80790eb2 0x1cdc041817b1126) (w 0x60c0328ba1028a 0x15c34383b90ee6 0x1a1c42e875f0042 0x2cc378406580ae)) (q (w 0x39c0328765032a 0x60c02b86870042 0x15c420040218772 0x41d0886e80af) (w 0x119449d8771061e 0x69c3ac8687171a 0x1dcc0c187650352 0x19601086ad0772))) (q (q (w 0x1d6437883270e71 0x1ab41dc81a90322 0x2fd203cc0650042 0x60c404813d0c52) (w 0x6443788d830ee2 0x1cdc2b883b900ca 0x1a1c151876d0522 0x1ab40d48759034e)) (q (w 0x1963b280790042 0x100203cc1831361 0x68c3bf40838aea 0x2f8a058c7750da6) (w 0x2ce0f088870512 0x1f9a05ac48909ed 0x4e43f940b79236 0x7416640c18dd2)))) (q (q (q (w 0x37840c9401d859e 0x4469a87b0819f 0x546eb41158016 0xbb4179800e8243) (w 0x1c8c0c5865e82b3 0x1c8c0ca801682bf 0x946081872282c3 0xcfa153cd151671)) (q (w 0x5bc0c242cb8ae2 0xb66593877e830b 0x20a44da8a710e29 0x5fc42a8722860b) (w 0x2caa195c1830592 0x6a40cd4361820a 0x66c58987968337 0x327437f419b883a))) (q (q (w 0x2f5416384008743 0x32a40d08a64858f 0x1b4c0d086888773 0x11965ed8400878f) (w 0x4400a815f0ded 0x170c165415f8016 0x11be2e180568597 0x1b8a266c0570091)) (q (w 0x14d63fc879d0346 0x13da314c57710a5 0x122443b4731882e 0x1cde3b9876500ca) (w 0x14f239cc2951091 0x348c391475b842e 0x1e1a3e7c099013e 0x17fc3e347db8ade)))))) (q (q (q (q (q (w 0x1f862d285ce8bff 0x1fc62e08a111b5d 0x25243fa8b2f0fe5 0x2b94363480981ee) (w 0x173a405c6b50d92 0x20242bb87d11306 0x205e1788b249013 0x111c25d83fb13e9)) (q (w 0x20762b786e487f7 0x269a411c56f0ed9 0x242c36c48258b4a 0x21266a38714906f) (w 0x5c39181ab0e29 0x1e1c5a886e490bb 0xe601c812890db 0x2e440b28d87007d))) (q (q (w 0x144116800f01d6 0x21ee04f8dea90e3 0x1a52442cb5f0f8d 0xafc12e467d8cfa) (w 0xa3c1448c2b146e 0x1dc1bc88809117 0x9ac12183b7157a 0x1f8c3ff43b7933e)) (q (w 0x224e3f086ba9103 0x1cf639e8a290ca9 0x30bc1348157076d 0xa44049828d133e) (w 0x22b467884bc876f 0x4cc3be878d088e 0x313c39b48a39412 0xbdc1ac85e1061e)))) (q (q (q (w 0x209c17086e8914f 0x22ba170c8a70ee2 0x2ed2453c3590586 0xb8445382ed05ee) (w 0x341453242e19a2a 0x17fa453c2ed0e6a 0x1fc62e0891d0fe2 0xcd43f88a1d0ec5)) (q (w 0x16bc118805d03de 0xeec07880db0296 0xd6411b88af0582 0xb84453835d0ede) (w 0x345450481330b82 0x34b454d40db8cf6 0x366c0a28cdb03da 0x282468a80db10ca))) (q (q (w 0x4f433d807f1146 0x1c5424988a881b7 0x4cc0a28ab90286 0xc944c987a485c3) (w 0x91612287828edf 0x50462747f18802 0x229e2e187689147 0x1fdc40782b70fd5)) (q (w 0x79439a8b3b062e 0xd1a3fbc1eb03d2 0x9143fb891505aa 0x79439a8b3b062e) (w 0x142c13781eb03d2 0x123c0a443478f06 0x15b43f8450b85be 0x7ac0f281e91812))))) (q (q (q (q (w 0x13323fbc347100e 0x13361a38807048a 0x1b8438082e111bd 0xb4c50a80f101f2) (w 0x1fac3e487470e3a 0x1da415787f10ade 0x147c0f78033099a 0x91428485070a42)) (q (w 0x1cd43c18347100e 0x143c0f581e903ca 0x2122c0010fee 0x91612282e1914e) (w 0x12455d85751811 0x7a40f2850703d6 0x2eac12243478a12 0x6c406d88de899b))) (q (q (w 0x3e407b87010d7e 0x285416986e101e2 0x1d3c290871d03de 0x15bc3f588030f92) (w 0x94c26688070ada 0x1cd42848507068e 0x7ac0f4899105c2 0x1da400082af03ca)) (q (w 0x26442008783048a 0xb840f581e903ca 0x7a669a872283cb 0x18f20f5c48f137d) (w 0x1dfa122c57507a2 0x1e7a170c7e7108e 0x20ac1a04347832e 0x141e3f28826899b)))) (q (q (q (w 0xc963b783250ee9 0x14263f7856d0fd9 0x160a290c0dd089d 0x252a35fc6951846) (w 0x1c0626486e18732 0x1b8238ec29315a9 0x1e32370c6ff16ee 0x301a3a3c8470e02)) (q (w 0x1df45a78b4b05aa 0xb8427b87470ec6 0x11e4333841701e2 0x11f401484150782) (w 0x3740848d750dc2 0x1d3e00084410a42 0x160c5db88950fc5 0x79416a80ad119a))) (q (q (w 0x1e5c5db8582815b 0x1d9430c87728ed3 0x1da413a859f015a 0x2b612988f7082e) (w 0xd2a13ac1bb02c9 0x289c3bf434b923a 0x12e462747698b06 0x12e63b282e10efe)) (q (w 0x1dcc6628c4f0f19 0xc3c3b484b90992 0x2b41a581bb028e 0x94c47b84170d7e) (w 0x13242f940ad8882 0xef439188a91156 0xfe402f80ad0092 0x2a3422f846306fe))))))) (q (q (q (q (w 0x1c5c43387f2815b 0x10042ba87ed146e 0x1fd41de85c30092 0x17c05687210ec6) (w 0x2b65f8844107f2 0x32141e88d2b0801 0x2b44908d59081e 0x2a341b683f900be)) (q (w 0xf441cc840e815b 0x2b437f8b7706ce 0x1540268274815b 0xd9a026c3d1082a) (w 0x61c026827582c2 0x1d3c08180ad0326 0x2a3422f846301ba 0x148423c847d0002))) (q (q (w 0x132451388aa809b 0xd9c39187211152 0x148406e84410206 0xd2e41a8400815b) (w 0x342c2b688470fdd 0x1fe21f0cc8507c2 0xf843f6881b0e02 0xf040268b1b086a)) (q (w 0x1b8423e8029082a 0x406e80ad0212 0xb821f0c4410a42 0x15c432542e18e8e) (w 0x1d8c3f785c30802 0xf844a1855705c2 0x11041fc805f0dc2 0x2c6c21a8aaf0002)))) (w 0xa420a83c1009a 0x11f406e80ad0212 0x2e18a42 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,114),(1,123615100291544634567647238),(4,1026919682631073927),(7,1026919682631073931),(9,1026919682631073939),(11,657604719695413264),(13,1085494517682487497),(14,5963320608152758503055371069145128),(16,10268098593),(17,127006882013353),(22,72846304045474638944657577),(28,55616823422429918951276679),(33,571993284996987914976263331872),(34,15287967843937247033138886589693509649),(35,2332724712075057618579200745545774),(36,11677450286),(38,950373331433087120),(41,111611974123661),(43,64878769848367),(44,132502896615563),(47,639039),(48,3894688157114254870436146949783692),(49,4612231017206433161243),(50,442401),(52,58337054090517623562469515),(57,5756032731472638705696),(60,106115020226593),(63,63),(64,294664187425529203101050404882),(65,64878098759727),(66,1080977170468036632),(69,62871780292669494613074056),(86,950346393062662282),(87,4612231018861204144216),(88,105563585724449),(89,9187564045975429071021),(90,119303521828896),(91,85768349900827),(92,65289705754905495026737299),(93,105565801316529),(96,1116978477548396571),(97,126455582548107),(103,99516406693921),(109,38385799291841472165642629893172650030),(113,7932802596809591758872),(119,4462655047742924050855373231497355),(122,33551270554512861903970329),(138,878307491057909793),(144,564565645203929936007949082760),(146,8486430120990667702334),(147,537328848313710933980807831692),(154,75263601827451043970506784),(155,86871887831067),(157,117570471193471488694116358),(158,1753174),(163,66497856775239131735425170),(164,292188005004818560955529494560),(166,66497856775239131735359626),(167,37783396492986988374745143),(168,1085495067438080145),(169,83567246057496),(170,8560154033698865094743),(171,7158106903557298151558),(172,8412584594056007590027),(175,107212988186657),(176,5387097863744825597983),(184,436896998114123801),(185,117657945956491),(194,85772107784223),(195,86871888756769),(196,105563720744993),(198,1121528813870252205),(199,9187271275161110904865),(201,105563720646689),(204,26106183779),(205,105563586494497),(207,105563586428961),(210,83572547919905),(220,40047618242778414478615080542409965708),(225,528137343345048567517703436395255072866338),(226,72844237739893265418879118),(228,30225064158939170161885194),(229,11289920815357093109778),(230,23757373539),(231,873790146729820294),(232,873792345753075846),(233,1466514),(234,124804368777350),(235,8892267506061763010702),(236,14905419600110310195234),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(242,229),(244,7084261373319203307553),(245,7342349141769009684502),(246,107214464712872),(251,123617129618052973334986786),(252,117269494288334069109948482),(255,95668787273862),(256,126455112851590),(257,113808983597131),(261,132502896615590),(262,277330306866150144393750085666),(263,14563532854),(264,64985666478548567813398552),(267,128104850071694),(271,900821639964467334),(273,128102769434758),(274,616566985314505793359047762065),(276,4243021385370123362333),(277,64878568546351),(281,95669055742090),(282,788222854126764065),(283,8892199939422901493913),(284,59927343505434),(285,11419330894641985979234930961501726854521219915810),(286,136352327991353),(287,1026919682966642856),(289,52896887902249042893193350),(290,69520872494198690998509615),(296,7932789085461021802592),(299,292187399250492547794767044630),(301,62569475050789542951002254),(302,75264524642111064458494120),(303,71335109796399563205386415),(304,8486371564852415193233),(312,11419096704145475143537921923813695223855988465698),(313,1121528813869990061),(314,5829828732011913723937),(315,4612203992862037598263),(316,64876488146991),(317,123616834470152191827386402),(318,96768768565387),(320,869290946692620441),(326,1040427732532715665),(338,616552476876518354750654259224),(339,477899263283174577329709195294),(340,72542670448848202525573264),(342,616555801939071663091001532552),(344,126455649788077),(345,1035941177416278150),(347,563013731606028348),(348,1080977171944489022),(355,58337607492837085465722904),(356,968380033428209799),(357,517976083245948959),(364,83572547862561),(368,7785458331099849637920),(371,74959156763271189135605788),(372,37783101327070711194812465),(373,32989308706842),(383,1040445877024710791),(385,9150454352055782047896),(386,64986847074673984699244608),(387,32989308665898),(388,562982392370028573),(389,309520676490623888115099762719),(390,32438948806682),(394,4243043903368260198426),(402,12886179901),(405,532372553430232144223904284705),(407,5050916748228279694518374927654944),(408,4685796232327512740683547532599351),(409,1116979578671136801),(410,62569364446896191171780767),(411,927820696397815889),(412,7600761199081552543776),(413,833213763510747167),(414,1116998270368292880),(415,64878568464415),(416,292768064666468384),(419,8855301908088200896543),(420,292768064666533920),(421,1080990366084022334),(422,292768064398032928),(424,6161743977814304374806),(431,72844901921771755282825249),(432,968361341193633888),(435,711649014735487006),(440,14794739153262386675778),(446,118210990121095),(448,1117025214175879373),(451,32439351566358),(452,4575310497569269276697),(453,932353985255563403),(455,127008090284233),(460,114905475416096),(461,1035924683063902376),(462,1035906536960811024),(463,8486466158589753508040),(464,711654513232322590),(470,8486470663288824971407),(473,1080983221607956624),(474,75264524651106718908276895),(475,4685716997515906472973493886714001),(476,54408008319310177917214753),(477,455612715245090992391564951686),(478,113812742463627),(479,65289669010057027776749704),(481,869295894494969993),(482,1085497268072161446),(483,702640713217032225),(484,168799994806331341887158093083520920780834),(486,968361341193633882),(489,113263389532298),(490,869282149592932502),(493,9187505475537887125664),(495,2535588436399185723618892452528194),(509,2535585960216765017494091863875663),(510,274852008419498889360626147350),(512,7919747134),(513,7919747131),(514,310372248648528833011484091986929035346056),(515,1121528813869989945),(524,6457139632101057110047),(525,1085497266461483153),(526,105563317084184),(528,3914950763908924189811467533164577),(536,9187347839653445312657),(537,8412670175645416308881),(540,136345482371159),(548,7932964730244871307328),(550,14228807826),(551,14363025554),(553,4243142982560129671199),(554,10884029392041627942946),(556,60478978506807),(562,1080977168185933871),(563,16645005529),(564,9187559539076595646664),(566,968387732291444871),(567,517976083715776559),(568,544756790485752738703819907216),(569,531473140380483606),(570,531473140380385302),(571,531472590289027094),(576,68916704763853643288092819),(585,4612203968122623287322),(587,37783175050993310903001119),(589,914293952449568855),(591,1121528813870317779),(597,75263491412736369298186390),(598,309521584070648515997811310680),(599,8597223194668888744075),(600,136354006220952),(601,98967590600758),(603,63229301055543),(605,50583642456138),(606,50583642456090),(607,62265066808017147323080719),(608,292187400320543330503789592598),(614,72541969292369486036828192),(615,85216110985258),(619,1035941171912228911),(620,1810588),(621,614080523629902313678424358968),(622,123314123386405014953541657),(623,74961001577306090384318496),(624,531486884946894910),(625,4612122917624390877215),(626,517964540790104138),(627,66527835963447),(628,414381198463688735),(629,9150296712870456139806),(630,436897547668414481),(632,53332488683600),(633,53332488683552),(634,33551270577037458050121754),(635,53332220182560),(637,118211795427475),(638,1884387),(640,545000433883217976),(641,545000433077911608),(642,66528373153880),(643,136353804157017),(644,131956831281242),(645,2454463750046856935354973307723808),(646,545000433883349080),(649,35667554929724702841167922),(652,7919747137),(653,131957033328807),(656,14363025559),(657,36574359997414816983998489),(662,2454431560583041301546289728946210),(663,4612122903329330561056),(664,936862535235526815),(666,1035933477881298977),(667,4464404833902378016800),(669,1121523314097250473),(670,8412526041763293757582),(671,545000433883349048),(672,1085481872895901865),(673,136353804386393),(674,1117020816129196200),(675,1117024664621359272),(679,869291496448458905),(687,309521584070648515997811302488),(688,68727262249052),(689,544999333096251417),(692,75264524556531677361873069),(693,131957301805228),(700,14462751817976295047214),(702,68726725247036),(703,716158662482206859),(704,68727262249020),(705,53332488618016),(706,117112015798416),(707,72846193220876314833387662),(709,436899746758787103),(710,684594977485307936),(717,117658348617751),(719,292764765326147615),(724,1026942225639629000),(726,114363102011531),(727,96218408804491),(729,58034047669667897658761280),(730,16443408564),(738,56630687948862),(742,69823878766430176404488337),(743,544999332425162777),(744,66528171900990),(745,436899747497377824),(746,436899747497443360),(747,4464630040274106179646),(748,9150296665039216836638),(749,113813211979918),(751,436899197539835933),(754,292764765259038737),(756,292764215100571665),(757,544992736429408312),(758,9150512885655724105760),(759,63229301284926),(760,292766415130460189),(762,436896997979717657),(763,544988887400505376),(765,684600475513389088),(766,529884280349215164251612102688),(767,131955220725856),(768,2454451369739474537410875690844177),(769,8486470661086043586694),(770,864778000343506977),(771,72845455270016133740003384),(772,136346824605758),(773,126454441295902),(774,15435939936),(775,1035896091935465519),(776,4464643554371925901368),(777,544971292731113504),(778,508960090381090833),(779,1121528812863619241),(780,563003285842821152),(781,14351864145614343323654),(782,1035945575932084363),(783,14315123789751604543522),(784,15089887040847405711394),(785,62129319690295),(788,864756004943298607),(789,14647165183078376472610),(790,14499591248083033849922),(791,14610325770565971460142),(792,788217906391629963),(793,8855432564711244300430),(794,14905428604010761609222),(795,517962341498273814),(796,10604167278),(797,3186995),(798,1035908187906162790),(799,4464404833902378024992),(800,3187043),(801,1080927140004159539),(802,3219811),(803,14942313105852063088706),(804,15052993570294320398402),(806,30226244894692669982834698),(807,136903627759817),(808,136905372786883),(809,1080969470128021536),(810,136905372664009),(811,8892357580805304238225),(812,64878769987649),(813,9187564043225576104141),(814,1080944184179867760),(815,702641815480746012),(818,7637816825065451446305),(819,972895730972352647),(820,69823878766430177478303894),(821,9187564043224099520687),(822,1116972981198831736),(823,563003285842886688),(824,517964540790104090),(825,114363102503110),(826,968380034502090887),(827,711633619693346870),(828,1049465171377447046),(829,1425454),(830,684626314170916880),(833,132505983885488),(834,8892357580805304344770),(837,66497856869814173953056908),(840,851243555451494426),(843,869290946021531787),(846,85768417247264),(849,1080990368231505982),(852,684627416971264024),(853,63229301080119),(857,126451555614782),(859,60480052248631),(866,1085473624812920889),(870,65289410557456870878118033),(871,1035945575999725773),(877,974903),(883,4612231018861204144184),(886,9187523502582592094355),(887,864774697177841687),(902,914318695957930123),(903,80273610948662),(905,1294399),(906,864771402066083904),(907,1040455772025503878),(908,927821796849270862),(909,9187564032778806075537),(910,1085479123579953294),(912,80273610948698),(913,80273610948704),(914,391843957598208031),(916,4464548950739855573017),(917,7084067673450014531610),(918,517946396431958042),(920,114905475383328),(922,98967590600828),(923,1777718),(924,9187564043224904753297),(925,1085497268072095913),(926,9187564043226314358990),(927,7379494858986439647366),(928,1040445326933483655),(929,72845418363038630533013646),(930,720663362090942603),(932,14564352146),(933,7600495458113349222417),(934,113812742217867),(936,16643899454),(937,1040449725315375251),(938,75264524642111067210186946),(941,8597209658031483486350),(944,15436791927),(957,136353803870266),(964,83569393803297),(969,596749970051835241733584781457),(973,64985666478548567410745440),(976,1080977166172635168),(980,34760712756848120325087279),(985,869291496716894365),(988,16643899446),(989,136354006147224),(993,7919747126),(999,7084337941660231131169),(1002,117653784223767),(1003,864744460675186720),(1004,968380033428299918),(1005,131948845064250),(1008,4612231017210057252889),(1009,136347495702621),(1028,5030547647761664174536994545066009),(1029,74961001559275746607095832),(1033,124806650757288),(1035,9187311809207695777850),(1038,1080949679925616668),(1041,131948845064246),(1042,37783396492986990186684471),(1044,968361891486474387),(1045,1080959577744744497),(1046,131956832059503),(1047,8523422700980246069390),(1048,1026942225639678146),(1049,71637267482341324170477710),(1050,131956831797359),(1051,62265435531203597015040026),(1052,8523364149783889698963),(1053,1117019161626460249),(1054,74962255937871111938244640),(1055,9150666051479267893455),(1056,113813212225681),(1057,52782665293851),(1058,8412692696941886718105),(1059,409872651033993247),(1060,58034195383254618657792033),(1061,126450682552347),(1062,8855473062466563088465),(1063,8855148803293056737310),(1064,74962256293719262832951494),(1065,105561036013632),(1066,64985629549024475609833505),(1067,8412692695292820635790),(1068,869287647553724561),(1069,1121523315305160857),(1070,7084207329024163233825),(1071,1080949679992873053),(1072,720663362090983566),(1073,8855301932278463569979),(1074,106115020071065),(1076,7637816833862215655488),(1077,8412683683694915035271),(1078,8855139778501616033874),(1079,563016481593065532),(1080,20828807062923710276628337308005247032487503290502),(1081,16644882551),(1082,927794855458488352),(1083,563003285641281568),(1084,131955220938833),(1085,1040427732599824519),(1086,936862535705477259),(1087,14429577351),(1088,16643981405),(1089,544997684231585830),(1090,963883580156223566),(1091,1121528814205984944),(1092,1121523864993988761),(1093,75264524642111066874454191),(1094,968361891486441614),(1095,968370137890807943),(1096,1121523315976560841),(1097,45943793376373119300329527),(1099,932341340871843994),(1100,680106771759169623),(1101,716150961068228654),(1102,788217355763310608),(1103,309521584070639497802768932919),(1104,1085473625417785504),(1105,4243160997508596293663),(1106,7637821337461775802507),(1108,80273610948732),(1109,80273610948666),(1110,716158662817660986),(1112,1085463728873529489),(1113,1040449725382910154),(1114,4464643520833666670617),(1115,932325396946477102),(1116,869291496448450713),(1118,716150962276384814),(1119,106114214731921),(1121,8486335536606225973407),(1122,869290946961080477),(1123,1085495067438227601),(1124,136353803870262),(1125,1121530462063755417),(1126,136352327532601),(1128,932341891634380959),(1129,1080977170870689822),(1130,1080977173152391232),(1131,720663361889706131),(1132,14362271834),(1133,788217356300238987),(1134,14430003350),(1135,932341340804694166),(1136,136352327721024),(1137,16643973216),(1138,1085473625686343855),(1139,5866749241205663326232),(1140,1085494517682217105),(1141,1121524408642306150),(1142,544757696257681158551681302668),(1143,1121528813870227601),(1145,1085494517078286505),(1146,1085473624679514269),(1148,1035945575462789254),(1149,1035941174596984862),(1150,113256207982670),(1151,1035913683047817277),(1153,927847083804196911),(1154,927847088032440384),(1155,15503745190),(1158,96218878451854),(1159,972895731307430035),(1160,563003285842771994),(1161,9150670557827942449320),(1163,132505715417264),(1164,8855414550312466382990),(1166,1278045),(1168,131955691233424),(1169,1040445877024596103),(1171,62266763768843845466071087),(1172,968361341596418201),(1174,7084382987553988771984),(1175,9150301219222755262584),(1176,720663362091008147),(1177,103916265373852),(1178,136129065463174158265326177157794008154129),(1183,1116979576859156510),(1185,1040455773166624934),(1186,455615435328185125307208048783),(1187,1085497266461343889),(1188,517963990832963606),(1189,114363102060679),(1194,1116976274834137143),(1195,1085473625417785500),(1198,8523413693780991524998),(1199,932333094467453063),(1202,62870636662092568835793031),(1203,932341341543014539),(1204,7121294485151041167390),(1205,1116998271307816990),(1206,1116999922856960055),(1207,463901001410535438),(1208,4353683833214512390169),(1209,4353683833214512390166),(1211,869290946961080462),(1212,1121528813870096557),(1213,950324400279535666),(1214,1085494517749383337),(1215,932341341542989959),(1216,8412584591307564245134),(1217,136353267228750),(1218,119310837670039),(1219,8412526042313250930856),(1220,72845344589573134576918664),(1221,13893132430),(1223,1040449725315760270),(1224,98967590600767),(1226,4243188036150737166358),(1227,936862535503962271),(1228,118211594494102),(1229,74962293209726508034818248),(1230,8412683685342639022215),(1231,1040428282691068039),(1232,68916704736828746720600217),(1233,932356186828955783),(1234,4612194978516896579613),(1235,4280162589091381600311),(1237,648580473110839328),(1238,96218408665227),(1239,932356186829086879),(1240,106115020226720),(1241,136904768684244),(1242,87421711687819),(1243,106115221528736),(1244,5903674262249538740366),(1246,96768768655499),(1248,932333094467453067),(1249,66496823744058005826723980),(1251,4612095881731566354463),(1254,4612217503663067455550),(1255,136904768463029),(1256,972895730300936330),(1257,1085497268139204777),(1259,1121528813870252208),(1260,869298094524833945),(1261,932333094467485841),(1263,10469777501),(1264,123314123386405015691821122),(1265,1040449725517127830),(1266,563003285641371677),(1269,936862535235395729),(1270,788217356233130129),(1272,4612231018861271253048),(1275,869295894494970001),(1276,517963990832963654),(1277,896312544523829383),(1280,55616491349509745386070151),(1282,72844938756699913473695889),(1283,391234996207448426106092707870),(1284,788217906391621767),(1285,869295895300276381),(1290,562999985160208413),(1291,118761685926023),(1293,5050916748227246654317405447618592),(1294,4353949547791886106646),(1295,106114684551225),(1296,8892393599154747941024),(1298,113813212414094),(1299,414381199000559647),(1301,563003285842837578),(1302,1121523865061171369),(1303,972895731106177177),(1304,131955691233486),(1305,9150148073741452017718),(1306,1040455772629491847),(1307,1121530463808970968),(1308,3578961118364319481888),(1309,126457662529583),(1310,9187473962985214902432),(1311,7969961796231957798938),(1312,1121528812326477993),(1313,8892199937223676985390),(1314,544999334170386520),(1315,72542633514826559015665803),(1316,1425471),(1317,72543260848257847549747343),(1318,1049465168827113642),(1319,58337164568266199873568790),(1320,1040450275608510671),(1321,1121528814205984976),(1322,87971601760395),(1323,79172958330896),(1325,13060826292721785028658),(1326,436899747497394202),(1328,10470252679),(1329,86871888592929),(1330,810742502202245148),(1331,136905372475561),(1333,4612194960923368480800),(1334,15571148995),(1335,136352327221305),(1336,968361891486376071),(1338,927827290380263451),(1339,932351236409311377),(1340,131948911779867),(1341,136903694680181),(1342,1044962121573064870),(1344,544757697290793403921059741836),(1346,70427898814747242860322966),(1347,1117024664621359281),(1348,1085481323207401670),(1349,562985691509030944),(1350,118761685942470),(1351,1085495067505336465),(1353,1085473625686147217),(1355,68915893012521213693763723),(1358,4243188036150669828125),(1359,833234654902837280),(1360,1040450275608019079),(1363,65289927034746493618511922),(1364,932341340871843987),(1365,711621523521601586),(1366,1085473625417687185),(1367,116009685147786),(1371,4612122917624928018464),(1373,1044962122310992040),(1375,1121528812259319953),(1376,9187505488733838868674),(1377,95669055742107),(1378,1085463728604979342),(1380,136352327647296),(1381,9187505488733100589209),(1382,1121502421899804825),(1383,136904768725208),(1384,9187564043226448634072),(1385,43525941701101317956001824),(1387,136349642924089),(1388,1121523865061171353),(1389,16711819465),(1390,1085494515534741673),(1391,932332544577454225),(1392,9150301215920327696438),(1393,7121258451406152687760),(1397,869290946491195534),(1398,62871780211568413543907354),(1399,8412683685340961161351),(1401,117269494144196338226946082),(1402,113257147588662),(1403,544997684231733304),(1404,4612194978517701885969),(1406,1035924132972314758),(1408,1044962122311000233),(1409,75264524628592570807197890),(1410,128108541042822),(1411,932325396946477110),(1413,113812742430862),(1414,15637995687),(1415,8412584594056007590023),(1416,544755278406032920444406988938),(1420,711654512695975969),(1421,968388282986668167),(1423,1117025214175502509),(1424,52780517965853),(1425,684599924280991799),(1426,98967590600762),(1428,118211392749703),(1431,563016481593212990),(1432,4612231017210728341529),(1433,7158124910807975280774),(1434,113812541137055),(1436,810742502202261534),(1440,12885426239),(1441,4353823459647710224415),(1442,87421443252359),(1443,788217356300263559),(1445,517946396499173398),(1446,9150287705671201398812),(1448,436899197137412125),(1451,752189109372567687),(1452,85768148836410),(1453,563013731270271036),(1455,7896134288640320413774),(1457,1121502421899878560),(1458,1040428282691182727),(1459,792729753027223687),(1460,6457072074813548388382),(1461,96768768532615),(1462,129757808771242),(1464,10604175390),(1465,4353949569234779168818),(1467,86867928915998),(1468,72543482222672238823202846),(1469,1121523315976298665),(1470,1026919682631098536),(1473,118761685573767),(1474,9187347845151808798750),(1475,896308694488260742),(1477,1080977166776803382),(1479,1121530462130839705),(1482,4353724365611158724633),(1483,517963990765748250),(1486,37783175050993310567456799),(1487,544988887132012576),(1488,788217906391654539),(1489,1080990367291924544),(1491,4612231017210728374301),(1492,869295895300268189),(1494,932341339932188702),(1495,936862533691826311),(1496,66497856869815823421874316),(1497,1035914785915191329),(1498,1116991675178483832),(1500,4243161012903638130719),(1501,711653963477475462),(1503,1026919682631073959),(1505,105563720712225),(1508,1116961434917298230),(1509,896279553872953431),(1510,74959230550247482564509726),(1511,1040437628540108969),(1512,136904701386921),(1513,9187577554575019221164),(1515,5030515479759418154709768444018718),(1516,810742502202212376),(1517,131955220668463),(1518,927840490828922958),(1520,8375339773454902059063),(1521,9187564043226314031272),(1523,516143),(1524,4243188036150669549590),(1527,1884279),(1529,4243192539750297198647),(1530,544996034561630270),(1531,98967590600800),(1532,47153494062834282639663137),(1533,702645114417979425),(1535,517946396499173414),(1536,864774697379110967),(1537,79167052046361),(1538,564558995374124356240726499467),(1540,1035926881885814886),(1542,1085495067438088337),(1544,32989308665882),(1545,10603962398),(1548,1080943081916153888),(1550,869298093920878737),(1551,869298093786661009),(1552,716158662683549838),(1554,123315045737123898500644930),(1555,995410430440046736),(1556,720663362091032723),(1557,1121528813870317752),(1558,788217906391629969),(1559,96768768483467),(1560,932341891634380939),(1561,1044962122311016622),(1562,797205857883873312),(1563,1121530463808970936),(1564,4612231007314721300512),(1566,562985691509096480),(1568,563014831989858363),(1570,13960241230),(1571,4243165518152532746269),(1572,4612230989720387510304),(1573,869295894897623185),(1574,10604470407),(1575,517946946456313882),(1576,3624132635),(1577,66498483964537087903039633),(1579,62568405207188355544473650),(1580,6161892629037869097010),(1581,963885233048445062),(1582,15503745198),(1583,75264192533107112520720444),(1584,62265546463902608049389646),(1585,702640713217089569),(1586,1121515068766724249),(1587,5903674260600472608903),(1588,136904701403248),(1589,968380033428332691),(1590,66498779238544706291048588),(1591,1080962878159519856),(1592,927847086824210465),(1593,490925348692049965),(1594,8486213928416270835762),(1595,927847086958428193),(1596,864776896872423488),(1597,977390528264626263),(1598,1085495066498539680),(1599,914299450343251994),(1602,15436013683),(1603,702614872076328991),(1604,1121523864994062489),(1605,869295894494912657),(1606,869298093987930257),(1607,55918427498849244778217503),(1608,1085473625417654417),(1610,8855301930079440609313),(1611,936862535235526801),(1613,98967590600794),(1614,711654513232846881),(1615,9150512885652569923662),(1616,136347495161883),(1617,1116976276981882938),(1618,4612122917624525316127),(1619,869298093786652817),(1620,810742502202146832),(1621,1116976278793887833),(1622,1116978477548707933),(1623,869295894763380881),(1624,5829855727767865974814),(1625,1121502421430018193),(1626,963853891463290969),(1627,869293696008462448),(1628,711652313672720417),(1629,1035911484024758359),(1630,7600761203479598972961),(1631,684626314707836961),(1632,8855139800492855271457),(1633,75264672153005564112576664),(1634,8321753115),(1635,4464643554371925893176),(1636,869298643206905946),(1637,1085473625686122641),(1638,4612194978517702271008),(1639,106114483200145),(1641,8412584596254762442891),(1643,869298093518168209),(1644,1040450275608486038),(1645,87421711753363),(1646,391858252256043039),(1647,8855401009271242760281),(1648,8855328947281171587153),(1649,932333094467510411),(1650,963853889651286074),(1651,7895909108658951888924),(1652,720663362091008139),(1655,4612231017210325721117),(1660,4464630033127280664598),(1661,126457662529632),(1662,126457662636143),(1664,869295894897729693),(1665,131948845203503),(1667,103907808591898),(1668,932352336927637648),(1669,131956831281210),(1670,131956831281248),(1671,94012271190066),(1672,9150548929847785488473),(1673,1117024663345430617),(1674,869290946692645017),(1675,86871888060443),(1677,1117024664419237999),(1679,864778000075071521),(1680,105563317993505),(1682,4612208489316584267835),(1683,105563317288993),(1684,1080990368299081867),(1685,8855473063568490938479),(1686,7637740263871517638790),(1687,64986551913254707258335368),(1689,8486367051903113371681),(1690,58034269170230913495998497),(1691,8486290496760520163361),(1692,436899197540057120),(1693,126457662529594),(1694,65288783368158364753363089),(1695,72846193301955953345216706),(1696,4612208489314839396381),(1697,1121528811319795872),(1698,132505043869835),(1700,1080917242319331386),(1701,69521130730605173451858054),(1702,13960339651),(1703,14497276099),(1704,69823436044572409723961478),(1705,833229156942012438),(1706,4243016880121228550169),(1707,1040456322922438798),(1708,8523368657784785199298),(1709,8892357570357997478059),(1710,968370137823649937),(1711,932333094467477639),(1713,72543186845076880935141488),(1714,4243142982560129671193),(1715,4464630027627574779929),(1718,74960522092582160081092760),(1719,118761685377159),(1720,6530710405377279090720),(1721,72542633438249967421751326),(1722,86871620321313),(1723,477899263172476094639711199263),(1724,864777996384026657),(1725,105559156334623),(1726,927847086018904097),(1728,1121502422235349149),(1729,1121502422235340957),(1731,1810633),(1732,105563720204321),(1733,75264524538501884481355806),(1734,1035941176878686272),(1735,126457662529626),(1736,7121235940555579719776),(1737,9187564022331163779168),(1738,9187564044322738634842),(1739,1121502421832769696),(1742,15436054647),(1743,136349643407476),(1744,62265435531203597015040059),(1745,869290946961055897),(1746,65289927079803932852248712),(1747,864776896872398881),(1748,3894655970672827581642032573849633),(1749,15436013664),(1750,7121289985399704453153),(1753,1040455773166362759),(1754,1080990361922691111),(1756,113260301500443),(1757,1080949679992610849),(1758,1116998271308333089),(1761,2031735),(1762,1121528812863496361),(1763,75264044855604722401665196),(1764,4353949565386219896854),(1767,1117024661869035577),(1768,9150666037728257966112),(1769,15436013626),(1770,47758325821928834941206558),(1772,1117019165250486383),(1773,977349845126438944),(1774,8486295003659353833606),(1775,7121258450856128413729),(1778,126452159619183),(1779,75264192587193745604616345),(1780,716156462586454049),(1782,4612203982416274448413),(1783,7121289988699447361689),(1784,7969808679346279465096),(1785,532359556223071984975559786522),(1786,7932964726946336424000),(1787,4464643554371925639193),(1788,475417337985142373782020735040),(1789,544988887064903712),(1790,7859263322892843270280),(1794,4665345435675584131636193162289184),(1796,15436406921),(1797,968380033428308121),(1798,571993285735001815661434486886),(1800,869282149794168971),(1801,8412584596254762442899)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2396177 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15644bf89430695 0x170c1fc805f0aa6 0x1bcc0c886ae87c3 0x1bf40c886b88973) (w 0xa41f084148be7 0x2b40848b1b086a 0xb8403280dd009a 0x1484000847d155e)) (q (w 0x148423e804d0e9a 0x1e143118786809b 0xb8623e838a815b 0x22a21f0c5fb0fcd) (w 0x1242e38575139a 0x3544696870f0c7a 0x11e41e88361079a 0xfe402f8521020e))) (q (q (w 0xdb602680dd06da 0xf3620a80290e2d 0xe1423e84770279 0x2e8223bc44101e2) (w 0xe642084479835a 0x1dcc38784c90136 0x11dc46c85c90eca 0x37423e8031027a)) (q (w 0x75223ec36d009a 0xf3420a80290136 0xdb423e89af01ba 0x1adc3874029809a) (w 0x374014863d0aea 0xdb423e89af0092 0xa61fc805f009a 0xdb423e809b0829)))) (q (q (q (w 0x268c01443cd809a 0x11f41b6804d079a 0x34b404180488053 0xfe402f804d01ba) (w 0x18f44ae844e8107 0x7540268d2d0106 0xa403286db01ba 0x134083844e8107)) (q (w 0x5ca041c08301ba 0x20c014818305c2 0x60c1c540dd809a 0x4f42e4808308ee) (w 0x19402680dd0202 0x26c70840298052 0x31c10a8c04809b 0x1440dd8291137a))) (q (q (w 0x1460f2822d02b2 0x5640288d1510e1 0x294457e805b045a 0x27401481bb000a) (w 0x128c42b405183ca 0x144041c1e508f6 0xa423f4051813a 0x1dac165881481bb)) (q (w 0x220c3c5422d8e06 0x14a41578ad90f0e 0x1f0c0fa851505a6 0x1dca116cc85045a) (w 0x1943b2876309c6 0x15431942cb8de2 0xa5c0b1816d0532 0xd6c08b81590492))))) (q (q (q (q (w 0xb860f281bb13b2 0xa7c41a822d0001 0xca40ac800f06ba 0x3741c2886505c2) (w 0x14402481bb01e2 0x294408483f900be 0x794002810d0052 0x101443e405187a2)) (q (w 0x79403580110376 0x17c02a808280bf 0x46408f811d108a 0x434008805108f6) (w 0x1460f280050212 0xfac14e8a97028d 0x1ac65780c9018e 0x202fc1e500aa))) (q (q (w 0xaa45ed85250d66 0x219454389810092 0x154389805f06ba 0x4442284a90376) (w 0x20b4359405f83ca 0x1c4c000835d0046 0x58c1938329001e 0x44422806b0376)) (q (w 0x47c08e805f03ca 0x42408689850232 0x4c2011c051000a 0x6ec1e1405f8786) (w 0x1ae00281090236 0x276406ec1e519a5 0x42408d806b021b 0x1a40ac406b800a)))) (q (q (q (w 0x4240dd806b0262 0x1a60f28023000a 0x370a035c1bb136d 0x1245ed840115b2) (w 0x3c10e828b1492 0x1440dd835500d6 0x1a407581170046 0x4660f280050212)) (q (w 0x21e416586db0801 0x3454389804917b6 0x1408480510376 0x374645811901ba) (w 0x42403481170232 0x56402f4069800a 0x6ec19480dd02b6 0x21944c0405f83ca))) (q (q (w 0x7945ed804904d2 0x15402d87130c72 0x14084805100d2 0x42417b8dc280a3) (w 0x17c4ec8051000a 0x14084802300d2 0x14617988a08047 0x23d40ac405f8376)) (q (w 0x6ec011805f021a 0x160f280050212 0x8e0f28da3130d 0x17e0818d4f03b9) (w 0x164a034cb4b0ef9 0x5ac1a983ef07ea 0xdfc226410d82ce 0x4662b28912822f)))))) (q (q (q (q (q (w 0x46e110856513a5 0x1d9408ec8770ee5 0x2f9c405880900ca 0x28f208fc5430cf6) (w 0xe045b68d5b05de 0x7942b283e50d06 0x79419383da843b 0xd5417b8a80845b)) (q (w 0x356c5be832900e2 0x8b60f2837f045a 0x302400484bf12dd 0xa760f284b30026) (w 0xa741938d830299 0x9bc14982a30cf6 0xf2c1f185930ad2 0x8b45b683e9079e))) (q (q (w 0x15941ba837f1b8a 0xa4c561414d843a 0x79c193811902d2 0xf8c5b683ef03c6) (w 0x7942b283791336 0x356c51089128233 0x266c1f18b6d0232 0x15941bc821d029a)) (q (w 0x15dc2eb411983ca 0x2f742c982930cf6 0x1c842ad83cb07c6 0x204c0048bb50002) (w 0x2df400780131322 0x23d40f285650e76 0x10dc238414d8232 0x79c341859306aa)))) (q (q (q (w 0x11c41ac4169864e 0xa8c19381e707d6 0x2a3408f813c843b 0x156c28b811f8ce6) (w 0x5b402780530466 0x282c17682bd021a 0x163c151832706fe 0x79c1498001043a)) (q (w 0x159408c814d02d2 0x4361bf811e80a7 0x43428b8ac30ab5 0x79c17682bd02c6) (w 0xfcc1f28359064e 0x410e858f00a6 0x53419381690526 0x26ca029c5650232))) (q (q (w 0xdfc08c80530a66 0x4360f2838280a7 0x120208cc1e51089 0x794435411f83ca) (w 0x5a60f28850829b 0x4a10ec1e510ad 0x794007401383ca 0x260f28008801f)) (q (w 0x2b02116c1e515a1 0x794418423383ca 0xaa60f28aca853b 0x267215ec1e51341) (w 0x79457742e183ca 0xe060f2882e86db 0x16a21c1c1e50d09 0x7944c343cd83ca))))) (q (q (q (q (w 0xf6e0f28980879f 0x34fa1f1c1e516f9 0x7942c343e983ca 0xfd60f2865687e7) (w 0x6e2202c1e50a79 0x7946e341b983ca 0x8fe0f2823e886f 0x2efa219c1e50865)) (q (w 0x794419444f83ca 0x11ee0f28b0e88ef 0x2c0a23ec1e51bcd 0x7943aa448183ca) (w 0x9760f2825c8967 0x173225fc1e51c25 0x794334451583ca 0x4860f281208a43))) (q (q (w 0x1d6a0acc1e502b1 0x794445452583ca 0x8a6114877e83cb 0x14f635285f50df5) (w 0x6ec6d18865054d 0x164c1f38118854f 0x33621f3cd591166 0x8cc014ca510052)) (q (w 0x8a2c3c65b0ad3 0x8e149828110ca 0xa4c3358273086d 0xd941b18a2a8503) (w 0xd96051836c86c7 0x1ebc3d583630f7d 0xdb6147826a86c7 0x22ca09ac4890269)))) (q (q (q (w 0x43214ec029053a 0x163e1b4838d0796 0xdb2092cb410249 0x18a43c8436d83f6) (w 0x17362d8810c8b53 0x175e08381051151 0x22cc43f8435014d 0x10d458d4629931e)) (q (w 0x18e612083e28c67 0x192e6d18c8f1a01 0x10dc1ab8bd11991 0x345c2b687ed0c96) (w 0xabc5278a790282 0x5408a464b8bf2 0x1e3c0d5868c8caf 0x238c2ff465b8f62))) (q (q (w 0xd2e129834a8cd3 0x46433987310ff5 0x4f466c83930912 0x3c407980f90d86) (w 0x167a335c76d0f6e 0x1db4115866b04ae 0x95e1a583431b9e 0x38322cfc1af1371)) (q (w 0x128628780290942 0x10022e2c07f0b89 0x1fc22c440180fe 0x19ae65d87dc88b3) (w 0x17f419c841f0cf9 0x16144d945fd80fe 0x6fc218467d93ae 0x10c603f86b2837f))))))) (q (q (q (q (q (q (w 0x1fea167c07f059d 0x1a0e3cf8705032e 0x1002342c2910f3d 0x62c3fd468d8aea) (w 0x17ba359c6e50e0a 0x1fc35145ef80fe 0x1ade03f84648d47 0x12fa35fc2dd1aa9)) (q (w 0x1b860dd89d91a2a 0x1b8417982ed18dd 0x6cc04a81788dc3 0xb5c19089348df7) (w 0x13342f484f30b06 0x12440287270bca 0x217c03f83630d36 0x60c0d686e50ff6))) (q (q (w 0xf543cf86fb11ae 0x11943ef876d01f6 0x1db43ef85c90092 0x217c2c1432180fe) (w 0x6b4232c7fb10f2 0x237c4f6817b0306 0x1192190c0fb0642 0x27b40bd89290306)) (q (w 0x119619080fb11be 0x1e1a15cc07f0572 0x1ec03e861b0386 0x205441a8db512de) (w 0x1c9c068800119b2 0x1db402480fb100a 0x179203dc36300fe 0x12a43fd8dcf0356)))) (q (q (q (w 0x1bec34d882b00f6 0x119402486db0572 0xf543cf876d0642 0x2082024c07f01f6) (w 0x21e42c1407b942a 0x1fbc6f6800080fb 0x1db437288210f0e 0x30b2024c0490286)) (q (w 0x5c43b641c3835e 0x1f7c22380490d86 0xae63fd87ef0002 0xc86627831d1041) (w 0x20a40bd86e50266 0xae43c381050002 0x4e419043d58eda 0x4e63c387ef0dca))) (q (q (w 0x1e7c16e8c3d1041 0xf540c1813918d6 0x402486c30f0e 0x1b92024c76d0572) (w 0x60c414407b80f6 0xae636d84008273 0xb3a190c07f0a6d 0x170c3c383d5855e)) (q (w 0x13365ed833e88cb 0xd021a6c07f0699 0x1fc168434180fe 0xd2603f834885a3) (w 0xb4a166c07f0599 0x1fc31f42d380fe 0x179603f8b2e8a6f 0xdc2270c07f09c1))))) (q (q (q (q (w 0xd8c323437186c6 0x18fe1b186488bd3 0x186a316c3630c59 0x1fc2e8461b86c6) (w 0x191e03f8a1a8ba3 0xa324c07f0e51 0xd8c296400386c6 0x1c061b18c248a5b)) (q (w 0x9c209dc3630275 0xd8c1ef427186c6 0x52603f814887bf 0x1372389c07f17e9) (w 0xd8c4f044dd86c6 0x1d1e03f8a388e53 0x139a300c07f0c01 0x1fc30444e780fe))) (q (q (w 0x188e03f86228c13 0xb9a11dc3630475 0x1fc13c42e780fe 0x7e61b181f884f3) (w 0x135a02bc07f00ad 0x1fc285436380fe 0x7603f801c89af 0x11ba056c07f0159)) (q (w 0x1fc355446f80fe 0x1aae03f87508a17 0x95a1a5c07f0695 0x27432e407f80fe) (w 0x4de0b7813684af 0xe82002c00d0009 0x12bc27e4185830a 0x12be2dd8cc68743)))) (q (q (q (w 0x135a238c1e708e1 0x1d244f144d78b76 0x17bc09e44fd8052 0x1d3643984008e93) (w 0x1d62395c72b0ee9 0x4b23a7c76d1356 0x11742318dfd043e 0x118e07c8a1c843f)) (q (w 0x1db43b286150d0d 0x1d4628580648c2b 0x10022dfc5bf0801 0x60c0bf475599fa) (w 0x1fd448e8c468eb7 0x15bc41047698dd6 0x44fc87f48edf 0x1cd23c1c3850912))) (q (q (w 0x1e0c51b86170b62 0x6343e0838d021a 0x147c2a5840e8c2f 0x20844758a530c2e) (w 0x2a241cf451f8a1e 0xcdc0d584f68c2f 0x79433e40ab8156 0x271c35c43378a66)) (q (w 0x15cc200467d8d92 0x1eae69d84008f07 0xb4a3d7c56f0801 0xe0409e47b781e2) (w 0xabc232872501e2 0x313c3c344658f0e 0xc5c410472594f2 0x15f23dfc7870e4a)))))) (q (q (q (q (q (w 0x297211cc31b0472 0x72c09f84c70b32 0x189c31d861b06e2 0x34c22d80e50c4a) (w 0x44c08883a90032 0x140c16882b50322 0x127407989710ac6 0x1a640d386c08033)) (q (w 0x1f4417286b481a7 0x4464d883ce81cb 0x2f3c39d854d1601 0xd744d883010442) (w 0x15cc33d86c10526 0x88418041138aee 0xa4c1ae89b10b2a 0x2d9c04f8cb88397))) (q (q (w 0x24c052868e856b 0x338c5ab8d2c86e3 0xea61b8868f1552 0xa4c47a89b11951) (w 0x15bc069869b03f6 0x34845fd83a90ae6 0xea60d3810f0306 0x1e3c4cf815702f9)) (q (w 0x9a41fc89b11b1a 0xa341f9445b8126 0x43c6c68c950f1e 0x15bc1fc80930352) (w 0x7ec556881487e7 0x8bc1e7454d8426 0x9a422d83f30a9a 0xea404981a90306)))) (q (q (q (w 0x1a121f9c56f0ae6 0xedc0be445b852a 0xfcc36b86d50dc6 0x60c2b9856f08b6) (w 0x24c0d4819d021e 0xbc69643b78752 0x2aa445283f394ee 0x43c0c186d5197a)) (q (w 0xfca0cec1a9033a 0x332a1f9caa919c6 0x20b4063817702ba 0x24c0fe8025005e) (w 0xc020bbc3f30522 0xd744d88213086e 0x24c14881770486 0xfce434879082ef))) (q (q (w 0xea41db819d02ee 0x5de0d4810f0306 0xa4422d856f07e5 0x6760c1809304d6) (w 0xea60188559135d 0x2aa46718d2d02fe 0x60c1b8868f04da 0x5dc0ce8bfb034e)) (q (w 0x316a1dbc10f0352 0xad444e88f318d6 0x72c4d8826b079e 0x1a6c10582810526) (w 0xfe42b9856f01a6 0x6746908bfb076e 0x69c087818302ee 0x154439d41778352))))) (q (q (q (q (w 0x234c47d8ccb097e 0x9ac1338b69012e 0x7ec4b4419d8522 0x82e46988fb1996) (w 0x7f40fd82430221 0xa441058097021e 0x26c46c581ca8487 0x2ecc2b68705086a)) (q (w 0xa440ce820b0486 0x5dc5e18d75030a 0x5de0c8810f0306 0x24fc38482e50c0d) (w 0x10d4151806513ae 0x35d437c87051766 0x43c2fc8bc30e0e 0x19ec2ba85710aee))) (q (q (w 0x1f4c4c18580833b 0xc0439d88e90aba 0xbd412e420b821e 0x2ab44d8830f0416) (w 0x82e15188f51996 0x4f466f89490001 0x197407881070fde 0x1f340248ce314ee)) (q (w 0x15c42bb810f0416 0x574065420b8cf6 0x332c04a8adf086a 0x82c41a87cb0546) (w 0x82e33d85750aee 0x176c065879300ed 0x10d41518a931a8a 0x82c65e8cc1012a)))) (q (q (q (w 0x15c42bb810f0306 0x6440bb819d0cf6 0xbfc430871480ef 0x1e7404a84351a8a) (w 0x1dc482819b0f3e 0x15c40d4810f0306 0x5dc0ce867b0aea 0x2fa409e40778322)) (q (w 0x5fc34980f110aa 0x43c5fd8ce3034e 0x295c2e7420b8306 0x32a414f8b630d3e) (w 0x5c6358ae3027a 0x23d4000820b0142 0x1a3c34d806519c6 0x67403b8d2117f6))) (q (q (w 0x5dc33d85770ae2 0x60c08781a70322 0x1ae444f82d880ef 0xa7c5b186c70d92) (w 0x23d409e80130002 0x1aa43618c6b15c6 0x60c671806500ee 0x227c336410f8ae2)) (q (w 0x227c5da4177959a 0x22a40bb829f04ba 0x219447a88ab0e42 0x4f42b8865d0002) (w 0x336c31e81d512ba 0x43c33d857519c6 0x43e33d818300ca 0x40998cbf0ce1)))))))) (q (q (q (q (q (q (q (w 0x41c0be86b9027a 0x43c6af80a112be 0x25fa087c0770306 0x5fc696802f0752) (w 0x338c08780a51552 0x26c45ec410f8306 0xdb414988f502ef 0x15bc33d86c10d86)) (q (w 0x67635a85770ae6 0x7ec1178865079d 0xf6a0d3c26b04d2 0x8c41681a710ca) (w 0x3844630817e834f 0x69c610867b0aee 0x15bc32e419d833a 0x27c66d81a78e32))) (q (q (w 0x22e20fdc0230132 0x23d44328bdd053e 0x7ec33d857717b6 0x1b04140811283f7) (w 0x1b0c2bb85730cf6 0x6740fd88e70d6a 0x43e03b8183021e 0x23d443280510841)) (q (w 0x1c12089cd750306 0x32a20fdc69b032a 0x65443288c51a2a 0x15c433d8d750306) (w 0xa9c087811303f6 0x44c0fd85710cf6 0x1a4a087c10f1aea 0x1a84000820b99de)))) (q (q (q (w 0x2121c67f0d3e 0x68437486eb0dce 0x31f429483c70486 0xb5417682f70772) (w 0x43c5fd80510bf2 0x7ac1c542438306 0x3ec0808bf9027a 0x30dc1dd86e901e2)) (q (w 0x60c36c86e31abe 0x1a7a0f5cbfb1632 0x1a8461b80010416 0xf1c0f581a10d32) (w 0x15d41dc82c30582 0xd6433d82990aee 0x144121823706ba 0x2c645fd85f90306))) (q (q (w 0xcd413e41eb821e 0x2fe402e805b135a 0xdc46af8aa9112e 0x15c42b7867b0d1e) (w 0x2c645fd81830d36 0x36a02dc1eb021e 0x43ec820b92ee 0x1b8c36c80a5112e)) (q (w 0x15c42b6856f0cf6 0x7ac02d81a10dca 0x60c0878b1917f6 0x15bc1f9867a80b7) (w 0x34b2087c79f0ae2 0x7ae6718d5f1552 0x11e45048c29002d 0x8de0cf81930306))))) (q (q (q (q (w 0x357c00b80fb0cc9 0x67c0c9818319c6 0x13e45f98000802f 0x15dc00b868e8487) (w 0x1dc20e82370cf6 0x199438a401780b6 0x9f65048df8846f 0x64c0c1890508f2)) (q (w 0x357c11b42b5833e 0x64c0c182b51382 0x338c23c8904846f 0x8dc07f80fb0e2a) (w 0x64c0cf80170356 0x1dc0c1805b083a 0x43c5028904802f 0x3ec4f640ff8f1e))) (q (q (w 0x15dc49886d8846f 0xad607d82370cf6 0x439681330385 0x2ccc113875d0eee) (w 0x15dc33d80931162 0x1b62161c65f0e32 0x281433d8577136a 0xad416180110306)) (q (w 0x68c5a2841d0306 0x5c03b841d01fe 0x15bc63842b58306 0x2e840d342c39b76) (w 0x19ec11b82c31412 0x60c07f82b517b6 0x3fe03b841d002e 0xad60c180950e89)))) (q (q (q (w 0xf04161cb970001 0x1054099813d0fde 0x19741cb8c67057a 0x19ec2b88049056a) (w 0x2542ed898b03d6 0xcd461742b58306 0x77c2d782310e1a 0x24341468a09080a)) (q (w 0x36ec2b8867b1552 0x10740c1810f056a 0x5c04a898b00ee 0x4cc161410f81fe) (w 0x369c42480fb0df6 0xbfc03b841d1a8a 0x4f404a84110782 0x43c21a89eb0726))) (q (q (w 0x167a15ac0ff002e 0x27e400042bd81f6 0x1c840ed825d1a22 0xad43a182bd03be) (w 0x27ac1c28393027a 0x43c6a2843505fe 0x60c07f80951316 0x3fe03b841d002e)) (q (w 0x351421a89231a69 0xad61a38704821f 0x40c09e8be10a4d 0x7f403280351af2) (w 0x1dc20e8397006e 0x15c433d86f30e0e 0xb0e07f8017056a 0x90c2ad890d0ad5)))))) (q (q (q (q (q (w 0xe4c6bc813d00ca 0xd9c1de823107a2 0x15c433d86f30586 0x176c07f810f056a) (w 0x372400042c3802e 0xe4c09e80f91af2 0xbfe07f85f9070a 0x13e41578b730279)) (q (w 0xd429387750206 0x35e401b81fd0002 0x19417f83bd1a6a 0x10742fc82c3032e) (w 0xad42b8867b00ee 0x22dc07f8017021e 0x5c08782b50ae2 0x23c6d4403581fe))) (q (q (w 0xa546178d34821f 0x19ec00b856f056a 0x3fc01a8c770aee 0x19ec15a8295133e) (w 0xd463b85770ade 0x1bca01ac0ff002e 0xfea161c775032e 0x65c3d242ff8992)) (q (w 0x123c17f43478e16 0xaa409842ff868e 0x12dc032413185f2 0xdc60338d3485f3) (w 0x347c0c180cb12ca 0xe5e0c9810f0c0a 0x28dc11285b104b9 0x15cc2dd8402844b)))) (q (q (q (w 0x334161843518ee 0xddc07681311b7a 0x64c01d86051312 0xea614781831a3e) (w 0x35e400082ff0bc9 0x4f41a3809718ee 0x262407681311b7a 0x64c14786050076)) (q (w 0x4c60c18d1f06ee 0x4c41b683a91a65 0xdc40634131827a 0x484095810f0206) (w 0x262407681310946 0xa3c3028d1f0076 0xe5a063c1830326 0x43e0c9811507ea))) (q (q (w 0x541fa85410219 0xec4c480c7021e 0xa3c0c98d1f0c0a 0x60437b40c78306) (w 0xb4c26780f101f2 0xabc2e1822703de 0xda4293410f83a2 0x40e881d5021e)) (q (w 0x241a087c8ab0e1e 0x43e0e8810f04c6 0x149c0f787b711b9 0xabc38b810f027a) (w 0x22ac1b481d50b86 0x40e8875d03a2 0x45607c8cf8821f 0x18f433d85750b7d))))) (q (q (q (q (w 0x1d72098c001021e 0x74445584030db6 0x105c30c87ac8303 0x105404b8017188a) (w 0xdac1b488a90e46 0x60409881d10f4e 0x6063b084008263 0x100431e85c70eb9)) (q (w 0x43c31e81310ae6 0x190c3b6410f83a2 0x74600a810e8263 0x1e42131c8d30801) (w 0xa3e18b814109ea 0xbfe3e2856f0fdd 0xdc6410856f0fa5 0xbfc264876f11f9))) (q (q (w 0xea640e86d8872f 0x14da1dbc2af1169 0x7bc16643b9862e 0x89c1ab826705aa) (w 0xabc627830d061e 0x328c29186ae859b 0x83429f43578f16 0xa844be420d869a)) (q (w 0x1e540a087748543 0xa1c142819287e7 0x94607e825087f7 0x107608180371be1) (w 0x1bca210cc4f00c9 0x228c357445b990e 0x1dc20044cf861e 0x19ea29bc0650db6)))) (q (q (q (w 0xae403245419896 0x16ee23780648a9b 0x2f64177832706bd 0x63c0bb435f94ce) (w 0x5de6ba81830522 0x5dc0c7c5bb0cf5 0x35d4667835f0d86 0x32740c18d8082ef)) (q (w 0x14dc64e8d75054a 0xa9664e8d75199e 0x16f400084cf058d 0x35d435282a50d8e) (w 0x14dc35c80650306 0x38e0718bfa854b 0xae2163c05b0801 0xa94071821100b6))) (q (q (w 0x38e03281830a6e 0x1c8a108c8290f35 0x20a4026836112be 0x1c8c43f832a809b) (w 0x60c1088829028a 0x15dc2a642a581c6 0xd845d0867b0657 0x1343e382a502f6)) (q (w 0x1ff2026c0e30306 0x2dc36f831d189e 0x194152c8010efe 0x192026c0e3009a) (w 0x33bc173435f89ce 0x1ffc172838686c3 0xe1e3bf86bb1966 0x133e6c98d6d1559))))))) (q (q (q (q (q (q (w 0x263c41f855704d1 0x1fe404b825b0ad2 0x142c2b7856d0f8e 0x133c00087fb0f62) (w 0x1bfc14880f3070e 0x1940c18d75030a 0x96e02680e30d76 0x38c0c18ccf1b21)) (q (w 0x18245e8860c870f 0x2ab43fd44cf81c6 0x19ec07184cf0ae2 0x1fe2267c38704b6) (w 0x15dc2ba87c714fa 0x88410982b90a6f 0x38c0328387099e 0xae2110c25b0cf6))) (q (q (w 0x88415187fb0ae2 0x96c33d80e300ca 0x1346ba804d030a 0x38e2e186a2809b) (w 0x88637582e70dc9 0x7b212dc5c30999 0x7b64328ccf117e 0xb9e081800503b5)) (q (w 0xe1e0c188590099 0xbaa266cc8d0099 0x25a46648b250282 0x133418783270652) (w 0x2802175c38700ca 0x119c16244cd8206 0x12a40b180df058b 0x3f4697812d017a)))) (q (q (q (w 0x74c16240bd81d6 0x77c002812d0952 0xbb407584cd017a 0x37e2dd8000817b) (w 0x7b405e80eb996e 0xa4433d8183009a 0xc9c07540bd85d6 0xbac148867b017a)) (q (w 0x2ce40c58bf6817b 0x25c48640eb94ca 0x60c60f41d38cf6 0x2f40268cd701d6) (w 0x116c5d3800083db 0x13417b870914c6 0xb1605e86cb0dfe 0xb140c1829706b9))) (q (q (w 0x60c4fb8b3885d7 0x3aa162c2c505d6 0xb4a075c0bd070e 0x8a436f41ef83de) (w 0x99c58689d08453 0x10042bb867b00b2 0x128c114818b0db2 0x251c2c9859107ea)) (q (w 0xb14187815f009a 0x90414b80650b86 0x7b407580bd049e 0x1b940df818e80b3) (w 0x2f4026818b0442 0x1941148059058a 0xb140f6830f017a 0xbb464840598002))))) (q (q (q (q (w 0x162075c04d00b2 0x37c359405980f2 0x164148867b01d6 0x1346ef8059817a) (w 0xe04041802880f3 0x540b086f68107 0x2205ec00b0022 0xe6081847b0072)) (q (w 0x3ae0c182350775 0x13407e800504e9 0x25a20afc059030e 0x61c19482f31aee) (w 0x62e2b6840282c3 0x57c02c80eb0099 0x9d46d1801281d7 0x5840b3816d009e))) (q (q (w 0x1340c180eb05e6 0x63e03c8059030e 0x60c0c78da30071 0x1e402c8187009a) (w 0x4a410d8354831f 0x2e1c08f41bf85e6 0x6fc00980710242 0x31340af827501c2)) (q (w 0x60c0b3816d009e 0x1e402c8187009a 0x1c600b8536809f 0x13c25f82f30785) (w 0x60c0268059030e 0x16f40388400823f 0x4b425480718666 0x9d406e8159042a)))) (q (q (q (w 0x19ec0328223023e 0xca401c815f031e 0x1e402c8187009e 0x4a208fc183009a) (w 0xe40af811f02c2 0x1340c1804f0652 0x13e03c8059030e 0x47e25383b10909)) (q (w 0x3ac25480710cf5 0xfc1798215025a 0x1940c18223023e 0xfe0af8059009a) (w 0xfc094816106b5 0x13402c807902be 0x44c5fb40718306 0x19ea075c1870532))) (q (q (w 0x2fdc3fd83fb01be 0x4a4179807101d6 0x1340c1815f007e 0x13c206fc05900f2) (w 0x130c14e8af7109a 0x179427087d28227 0x16c0fd81130002 0x16f403880eb01be)) (q (w 0x122425383cd0666 0x4ac16a82f305ee 0x60c0af803f0252 0x16405e804d00ca) (w 0x58a01fc04f00f2 0xe41948249189a 0x1640c3818300f2 0xca41ad804d007e)))))) (q (q (q (q (q (w 0x61c03c803f0072 0xe602c804d0306 0x9d201fc29f01d5 0x153c007c009001e) (w 0xe40738183007e 0x1e402c8187009a 0x1e401f81830f66 0x2a12027c059030e)) (q (w 0x12a456c82f705ce 0x1214013822280e3 0x1402f4027825e 0x2b64038800f004e) (w 0x2f40c184a905ee 0x13401c80e700f2 0x57a013c059030e 0x3a02fc04d0206))) (q (q (w 0x15c3fd406b80d6 0x1942de82c70b7a 0x39c03c806a80e3 0x16402681870072) (w 0x9c038833280d7 0x1ac68a867b00b2 0x9e0278183009a 0x39c24180ed0899)) (q (w 0x9c0918059030e 0x9e02f804d0072 0xe64ec815b0775 0x4a42538de90e7d) (w 0x26c41ac82c1025a 0x9c0808183111a 0x13e02682ed03c6 0x336c06b832d037d)))) (q (q (q (w 0x15408081e103b6 0x251202cce0b111a 0x164196803902b6 0xd74123888d11ba) (w 0xe6705810106b2 0x166206840b07ed 0x105c1fa84f10cd1 0x122448e80a9024e)) (q (w 0x313c1e3877e80bf 0x93402c805f1aba 0x154187834f049e 0x4c17b8133111a) (w 0x4027803905e6 0x434243848300ca 0x4044cc88dd09f6 0x336c70580e109b2))) (q (q (w 0x17e0138183009a 0x92414280590151 0x17c1ad8ca70496 0x2664243810d09b2) (w 0x336c00980e109f6 0xbcc705888d00aa 0x23740c1804f0072 0x16602680270202)) (q (w 0x17942568cb700b5 0x12f422084830912 0xd6c39087230992 0xbdc33688a90266) (w 0x164000804f0072 0x382c0c1888d00aa 0x17e02680270202 0x15439082b70e45))))) (q (q (q (q (w 0x17c187806b8b4a 0xbdc02c88a90cda 0x60c44680550072 0x402680271c16) (w 0x21fc4464039809e 0x60c02680270072 0x1a840d58800804f 0x9e46be40398f4a)) (q (w 0x19433d86db004e 0x60c050808d1412 0x136083818302fe 0x9c3ad808d1a41) (w 0xefa026c107009a 0x1b408680090722 0x322004c00b00de 0x64c0c180371ade))) (q (q (w 0x9c5e1804d004e 0x9c5e1404f809a 0x3b40044055809a 0xdc20e812f0256) (w 0x13c02a81030326 0x62402680270306 0x1fe2004c04d004e 0xb0c3bf404f9a66)) (q (w 0x12a41af8dbc80ab 0x23c33d857700b3 0xdc064809118ee 0x2c08c806f0306) (w 0x2401381930312 0x1340138bc3009a 0x17e01381928013 0xdc5e1406d809a)))) (q (q (q (w 0x1b6026802700da 0x9ac1368219047d 0x285c08b810c80e3 0x4ac076800706fa) (w 0x2f0c03681830206 0x2c013804d0312 0x1a0c2b78058800f 0x64c2198c7707ea)) (q (w 0x2400384a30016 0x1e02680271786 0x31c2004c3471001 0x27b433d80950656) (w 0x9c0cd8101033e 0x66c080818302fe 0x10cc208404d804e 0x1b6244802880b3))) (q (q (w 0x1e60c182110099 0x9c08087890891 0x14a4493865c811b 0x157430185dd17c6) (w 0x43c0ef855b05fa 0xec225846103aa 0x4ac096867b145e 0x60c4f684a301da)) (q (w 0xf4c1bb8007004e 0xc12047c08d06fe 0x9c0c1808f0f12 0x1344da8079009a) (w 0x2a64da808c811f 0x19ea03cc079009a 0x18f436d80bd8d1a 0x14542cf8d2d01af))))))))) (q (q (q (q (q (q (q (q (w 0x23c04a80790afe 0x1e60268065000e 0x22b433d85750805 0x167c696863d0db6) (w 0x60c2bf851502f2 0x2a404a8065000e 0x32c10d8040811f 0x51407740418192)) (q (w 0x361c1f580408153 0x21c03380a909aa 0x1c0c18101011a 0x19ec2bb82b88083) (w 0x1c5438c878913da 0x19400380270272 0x1e4020857f011e 0x1340c18211009a))) (q (q (w 0x1c09c885c8083 0x4040c18ce9004e 0x13402080271a42 0x13618b814e8083) (w 0x69c03cc8b10cf5 0x21e38c810f0aee 0x1132046c105121d 0xdfc1f583ef1386)) (q (w 0x36f40a78000811f 0x9c0048bc30952 0x15402680008153 0x10400480651b12) (w 0x159c112404d804e 0x3261f6810d0876 0xafc0a380bb110d 0x2b3c2ee80ed1462)))) (q (q (q (w 0x2f0c0c189b31112 0x2ee02080270312 0x2ec29987af0d05 0x31dc07e80010b86) (w 0x2a40268dbd0192 0x36240328009062e 0xeac00382b300aa 0x2f0c0c4819306d2)) (q (w 0x113205dc041004e 0x10ec1bf808f01c2 0x36f405d8483093e 0x6245e18183009a) (w 0x2a41d580070566 0x36240328009062e 0x136020802700aa 0x36f2047c56f0d05))) (q (q (w 0x9c5e184a909ce 0x23c02080650153 0x128c63b819307ea 0x23e01380411786) (w 0x422f8691028d 0x6e40a083f500ca 0x121423f86ff0ff6 0x13c33d80350112)) (q (w 0x60c2b785730aee 0x31dc6c480551786 0x19c32b808f009a 0x64c0c4800703d2) (w 0x19ea033c0270082 0x19c15c408984ca 0x3f4242406780ca 0x2f0c026808f00ce))))) (q (q (q (q (w 0x13601380410cae 0x9c3cf856f05f1 0x13463b80550002 0x10432b819307ea) (w 0x36342df4067804e 0x23e0208027009e 0x51c18780270e55 0x62437a83f30306)) (q (w 0x174205dc0270082 0x2ec1168dbd006a 0x13ec02080270f2e 0x2f0c07684a3011e) (w 0x402080270312 0x19c1bd837f0876 0x15b4200404d809a 0x862e3802080cf))) (q (q (w 0x13c01080670569 0x23e0138bc30052 0x84047818b0ff5 0x10d408c8029009e) (w 0x64c02a8657085e 0x13402080271786 0x13604b867a8043 0x25c2ca82170a89)) (q (w 0x15d4341867b052a 0x8402f84010ada 0x1040278dbd0b72 0x4840f4408f804e) (w 0x23c1bc803d0116 0x1c01381830312 0x2f0c020802100be 0x1e0a01ec041004e)))) (q (q (q (w 0x9c6de804f0b72 0x9c020803d18ee 0x1c6c1788012807b 0x3f407384fb025a) (w 0x16b40f4405f8952 0x11a455f805f0117 0x64c0c480070c9e 0x60c5e184a90cae)) (q (w 0x15cc3a8405f804e 0x402f808f98ee 0x13a02fc027009e 0x2ee013808f811e) (w 0x120c08680e118a5 0x22c07e80e709f6 0x62400380bb0c9e 0x2f0c25486570326))) (q (q (w 0xf4013818300be 0x1e00080410042 0xbf42ad85170dd9 0x58c15d80130482) (w 0x1214096803b01c2 0x1c0c18da50906 0xf601380e701fa 0x12242cb85290a19)) (q (w 0x15bc054405f8b6e 0x1a0c14a805e8117 0xa7463b80650116 0x9c6de80090b4a) (w 0x19ec2bb85e480bf 0xf42548dbd00be 0xf9414e8c770002 0x434004806f07e2)))))) (q (q (q (q (q (w 0x540108041004e 0x1b32010c00709f6 0x1084000403d894e 0x4cc187805f80aa) (w 0x84037816502da 0x9c0c1803d021a 0x13ec07e80150082 0x104013819301ce)) (q (w 0x8602080270312 0x504020802700bd 0x2402a83171b12 0x19201ec0270082) (w 0xf437f803504ee 0x4004802100aa 0xf60138041000e 0xf43cb803505f1))) (q (q (w 0x9c02a80210002 0x19ea003c041000e 0x1c5e14021852a 0x1c3a003c0270082) (w 0x257406b40278572 0x29c40ea870f1a5a 0xd40438026806b 0x6bc5388829136a)) (q (w 0xd600b8400804f 0x19ea01ec2f71855 0x168c55340419552 0x104c1c2863680bf) (w 0x13da037c41709de 0x1c0439484750746 0x1694257408789a2 0x2c1451682008117)))) (q (q (q (w 0x169430840a99706 0x1fd44f287e68177 0x28da064c6dd0f2a 0x19ea06bcc2b057e) (w 0x2a7c61540df8512 0x211c1ff8b4281cf 0x3ae3f987d1088e 0x2d0a077c53b0cf5)) (q (w 0x17a433041078a26 0x265403487628227 0x45e0e5867a80d3 0x329208fc9950ef9) (w 0x38143074121888e 0x4a608f877e824f 0x4ae61b8cc31855 0x1f1a096cadd04b9))) (q (q (w 0xa2415841398b8a 0x56e14282b082b3 0x19ea0afc59b1329 0x210c3f341619482) (w 0x11e1a2804682c7 0x50440681f90979 0x10e4247848d088e 0x135c3f74165827a)) (q (w 0x62e174874682f3 0x1dcc0c7c4c9062e 0x54629981508373 0x34e20dfcaf50ed5) (w 0x1c220e5c77d0ef6 0x78e24785070242 0x1bd44b581490e09 0x2a2c0238c3c83d3))))) (q (q (q (q (w 0x1e2a0f6ca6b008f 0x12f2075c5f901d6 0x1e820fdc13716b2 0x4c00742118ef6) (w 0x85612d8064801f 0x85e3b6856d0ed5 0x8663fc80670ff5 0x1db20acc1591a15)) (q (w 0x86e3af86d1134a 0x1762111c4590279 0x72114c6f5062e 0x9a433d401d88aa) (w 0x906282880c847f 0x209a123cc491001 0x92e3d187710926 0x9363ff888109e9))) (q (q (w 0xc7c19184990419 0x16942648b5b0c22 0x1dd43c58a6f0f1a 0x15ec287877f0e22) (w 0x81c00e420d8bf2 0xc4c188834d17fe 0x1dcc15782df189e 0x13d426487331022)) (q (w 0x760a085770bf2 0x2004103c4930ec9 0x13d200ec141003a 0x1e5c3d2825b8992) (w 0x8340a0824d003a 0x1302106c6ab0a1e 0x111c0a0806501f2 0x834003813d00aa)))) (q (q (q (w 0x83635585f902de 0xd22125c1410495 0x96c3b9424d864a 0x83400042658eca) (w 0x1d8c62487f4841b 0x9a63f9877d04cf 0x9d618b83210ec5 0x8343ca8d7b04d1)) (q (w 0x1b6036813c841b 0x1f443af8c490fa5 0x103a134c7910ef2 0x13dc1e084171796) (w 0x2aaa13bc447108e 0x232424782af05be 0x2ee413b87648513 0x1d7a14bc16f0512))) (q (q (w 0xa7e3e98317189e 0x5bc3c887791b72 0x1224337877e8567 0x1dec33742b58052) (w 0x1e3415a82b78efe 0x19ca15ac20d0566 0xb0625181190706 0x1ac2161c7c10d92)) (q (w 0xb0c249878f0582 0xa41c9820f076e 0x227c3d242c18bf2 0xa5e09e82970eb2) (w 0xad40a0824b0582 0x83610686ab0566 0x34220e7c1cf1285 0x2159cd4d086a))))))) (q (q (q (q (q (q (w 0x99c3f9420d841a 0x836106877d0f2a 0x1546de88250011 0x35ec003813d02de) (w 0x26000820d00ca 0x370c3bc87af0f0d 0x99e2b78402841b 0x174215acdc3103e)) (q (w 0x2428782b5003a 0xad6141834c803b 0x8340a0801d053d 0xbfc200401d8012) (w 0x760048dc3003a 0x83624480290ef5 0x123c14fc0290279 0x11442c742c18912))) (q (q (w 0x18bc13f862a858b 0x25c34d8403069a 0x19ec23283130622 0x29e403f8dcf189e) (w 0x1db43c38727100a 0x741fc80090a1e 0x5243bf407f9b86 0x122420182c794de)) (q (w 0x370c00e87490052 0x83416342e780fe 0xbb615783c885d7 0xc4417682db0699) (w 0x143c14183410626 0x16840cc81648507 0x370c09e84471772 0x5963b882af0ffe)))) (q (q (q (w 0x370c03f824b05d5 0x37ec09e4199803a 0xcf439b842b0052 0x522125c2df119a) (w 0x1a5426b806d80da 0x370c12582b50d0e 0x1b440768d3c8497 0x2bb45a880f10866)) (q (w 0x4f446484471292 0x2b5c46687370106 0x262c0a082d505be 0x1cdc07883d48107) (w 0x1d9215ac0290702 0x4f41448bb90292 0x92c04b8083056a 0x15c433d82eb0332))) (q (q (w 0x740b7807f05ce 0xb7c036407f9b86 0x1fbc3f3876309ae 0x74004807f0fe6) (w 0x260c4d3401d9b86 0x194466845280db 0x65c09e816f00aa 0x1e4200ec01d000e)) (q (w 0x2d4014407f8f5e 0x46420b86728107 0xa41c980838106 0xedc3588115027a) (w 0x1e543c787970eb2 0x1e5a05ac07f0eea 0x3e4003813d19f2 0x2d4003813d00ca))))) (q (q (q (q (w 0x1e543d188e10f3e 0x260008009003a 0x95a00ec2eb0f0d 0x122439840b58146) (w 0x66619283208233 0x1e7a125c8230ebd 0x2bc3c6407f80fe 0x95e0998492815f)) (q (w 0x1d32144c04b0619 0x1fa430f42b58012 0x1daa09dc1410276 0x9a418b85730642) (w 0xad469d8cfd1bb2 0x2e743f942698012 0xb6e3c58827062e 0x12542bd83df0b05))) (q (q (w 0x29bc26486110932 0x1df42d2878110e6 0xb6c004878d05cf 0x13cc2448a3e85d7) (w 0x25c3198ddc85db 0x764102827f0d42 0x14b42f584990bd2 0x9bc17684c7098a)) (q (w 0xc4418980f10c26 0xabc16f8c4f059e 0x15d433d82970ee6 0x206c66288110e66) (w 0xb6c00488730fea 0x7661758269056a 0xb6c0ec849704e9 0x58c10341d985d6)))) (q (q (q (w 0x7660ec877f1002 0x125424c823b0a7d 0x342c29585a5148a 0x1e2c3c3878d0f0a) (w 0x81643987810e22 0x21cc40d80671041 0x8ee68d8400840f 0x1fa43f781ed0ec5)) (q (w 0x814103849703db 0x76410c81d90012 0x1e940ecc00910e6 0x81e5d18400840b) (w 0x72210cc1d907e5 0x244429f804b05c6 0xe9c1ef41c9861a 0x722134c58309e6))) (q (q (w 0xc6418d859d0a22 0x1e643ac82af1822 0x1e742ba85a50eea 0x81443982190f2a) (w 0x240ec82b50f46 0x1d5a0e4c1d90f2e 0xd9433d41d9815a 0x7260e48000840b)) (q (w 0x23fa10cc4c91be5 0x4f213ac8630ada 0x15cc36c427f9872 0xb6e6c68402852f) (w 0x1324271820309d1 0x25946a58c968407 0xa5421a8097019a 0x15d46868cfb0cf6)))))) (q (q (q (q (q (w 0x13c5e18193056a 0x1c0c1800902de 0x332171c1c9032e 0x25c14a8ac51c12) (w 0x15d40c984350cf6 0x1e7415a8ba31b1a 0x240e4818305c6 0x24b461541c982de)) (q (w 0x294c2b28233066e 0xa56328818d13ae 0x20043e984ed0d41 0x161439b89b2856b) (w 0x170c2e0813d052a 0xb8e20081c90a66 0x159412e823301ad 0x19440c68a530542))) (q (q (w 0x35c20b82ca81af 0x5bc2e185c1027a 0x417184010392 0xa862e1851881af) (w 0xb8e3b285c30cb1 0x1fea175c50b1715 0x1d5a171c7c705c6 0x18643c642ed8a16)) (q (w 0x142c3b942f98efa 0x138c150876285fb 0x35c17182eb05fa 0xa866a4877881af) (w 0x2001c0030c7d 0x35e000843101ae 0x8b625984a50459 0x2a2c61e826f080d)))) (q (q (q (w 0xbae32a810c85c7 0x1dca17ec4a50ca9 0x422073c73701ce 0x5446e8d4f0952) (w 0xc6c09d41098016 0x14cc54786868277 0x1d7c20b8b8b083e 0xae43b287b90596)) (q (w 0x17c465430582de 0x4f435a82f70952 0x170c07880f901e6 0x73a02fc779055e) (w 0x262c25041cf83aa 0x1cdc014874883ab 0x4182c3050a16 0xf742f48634863f))) (q (q (w 0x13cc22183a3003e 0x11cc120847509ee 0x2be057878a803f 0xe8c1ee80030619) (w 0x2e7c2fb825903e6 0x11cc221846308ea 0x123c15780f90bf2 0x118c104801e8007)) (q (w 0x7e15780f912e6 0x9063e3856f0ff5 0x7dc18d8c730b01 0x1f6c3bc41f792e6) (w 0xc8e011867a8637 0xabc0fb866314b5 0x476464811c83ef 0xcae3f78115103d))))) (q (q (q (q (w 0x7c21c848f02c9 0x4f408e832b0ae2 0x20c361401f8bf2 0xe4c014881f076e) (w 0x278a041c83f06de 0x73a08ec5f912f6 0xeca081c0fd0206 0xa44c788b3012e)) (q (w 0x1fd42d287f282cb 0x7bc53e432b8b3a 0x5942ab8bcf0a8e 0x47407881030f76) (w 0x20c2b8867b077a 0x83c1b784f9055e 0x7c0148393107e 0x7e18f85f90a1e))) (q (q (w 0x1e1c041c55f0f19 0x7c3c5877d041a 0x1d8a00fc001063e 0x4f43ab88c904ee) (w 0x1ae41728068823b 0x4dc0a0848f0046 0x3e41498a4f1942 0x1fa400187f280d3)) (q (w 0x10e2001cbb90e3e 0x1a433d800303c6 0xc7c00f811d02de 0x83408f4003827a) (w 0x4f408e80f90006 0xfa42a5841a8007 0x1174006895d014e 0xe044f184fd1652)))) (q (q (q (w 0x1fd2006c3930052 0x1a63f986b91662 0x1f8c26482e50585 0xf0403484e9059e) (w 0x1a7400286290206 0x5bc159800d01e2 0xabc24483930bf2 0x7c18f8029041e)) (q (w 0xf9c25a40a78006 0x278c46e845d0706 0x1a208ec029122e 0x1a7452780230282) (w 0x29c149811d01e2 0xa41078489003e 0x40a053c31f0006 0x169434e8357000a))) (q (q (w 0x17e40b7800d0f1a 0xa41078489003e 0x1e2c3bb831f0006 0xb9400c41e3814e) (w 0x177c36980230d5e 0x1c443c5877d03c6 0x122410780a70f02 0xc7c2fc80030052)) (q (w 0x2f72001c001003e 0x6ec43288f500a2 0xc3412c82d28033 0x36e43bc85f9003f) (w 0x21d2053c16f0aee 0xc18f867b0aee 0x51c01d80dc83c7 0x87c6fe845f0e32)))))))) (q (q (q (q (q (q (w 0x14c08684fb01da 0x20dc24187a70376 0xe3c55084830882 0x29c07881e30912) (w 0x4541db813d0d6a 0x1f443e28db9055e 0x15dc5ed87790ebe 0xc7c2fc816f0cf6)) (q (w 0x3144132403b8006 0x37618f875f0ec6 0x13d43e684ad0fa5 0xbfc0a08dd1072e) (w 0x3aa076c31f0006 0x141b040eb891e 0x120c50b80fd0e32 0x1f4c64f84bd0882))) (q (q (w 0xe5c27a87d10f9a 0x3b424480eb027a 0xbfc06e816f0282 0xc7c18d831f0006) (w 0x50416640eb8006 0xb32076c5f900d2 0x17e40768023026e 0xc06e831f0526)) (q (w 0x4da076c03b01d6 0x169427a83570046 0x1df43bc878d0992 0x37407580ed0f16) (w 0xc18f85f90076 0x15c43fd80038002 0x7da01dc31f0cf6 0x1fa43f987f50b4a)))) (q (q (q (w 0x179c40040dd8e3e 0x111c5138c4f134e 0x143c07c80dd0282 0xc7c00187650bf2) (w 0x1b7c002825081bb 0x20041db8cef0d76 0x4f400687e70ffe 0x5bc15985f901ba)) (q (w 0xc7c001803b0eca 0xee00080030efe 0x7341ec84570225 0x211c51383a509fe) (w 0x111c5dc8b430b42 0x3ae15780dd8fce 0x110435d825113c5 0x13e43ff85a1076e))) (q (q (w 0x4f41c9883f077a 0x17e428782af01d6 0xc7c00187650076 0x293a075c0030efe) (w 0x472076c0f902c6 0x1f9c0a08a4f01e2 0xc3b280ed027a 0x1dfc01d80eb0526)) (q (w 0x5a201dc0010006 0x3ae1b7837306d2 0xc7c01d80030481 0x200467786de81db) (w 0x19ec35d80230227 0x1f9c3ff8577076e 0xc7c2fc87c70eca 0x1dfc076803b0006))))) (q (q (q (q (w 0x2082001c0010006 0x1cc4339403b8242 0xa41c985690912 0x1fbc3c3803b027a) (w 0x19ec2b88c690ff6 0x1324338813c8077 0x1d8c62887730052 0x3b618f820f0eca)) (q (w 0x10ac36e88650bf5 0x1fd43498c9b0612 0x1da208ac2af0fde 0x48465a873510ca) (w 0xa1406e81151772 0x4f407c864b0522 0x37615785f902de 0xa1425f868b0025))) (q (q (w 0xc240798a4f0dbe 0x13dc0b188010d76 0x28c20b81cf0ea6 0xef433983ef07d6) (w 0x193c0ea84890952 0xa41c981090ad2 0x5bc07682af01ba 0xc7c01d8bd10a1e)) (q (w 0x219459240138006 0x111c67281fb1b46 0x1df409e80f90252 0xa2051c77f0eae) (w 0x1dfc3c680a31bb6 0xec5e880130efa 0x21e2009c003063e 0x17c325858b0522)))) (q (q (q (w 0x5bc120839709ea 0x5045ed867b0496 0xc18f801305fe 0x4e18f80130636) (w 0x1d943b181210ee5 0xc3409d83068077 0x7cc0f887f50b56 0x2fcc2ce81c704b2)) (q (w 0x4f401d82af08c6 0x19442c3403b8bf2 0x33942cd811e80bf 0x120401d847d0efe) (w 0x2aec27c805f027a 0xc7c0b782810cf6 0x4c53386510a66 0x322435a403b8006))) (q (q (w 0x29c07c80f3027a 0x15dc3bc875f055e 0x29e140867a8147 0x4c299803b0146) (w 0xe0008003063e 0x2522009c0070445 0xc142b887ef1a26 0x1c09e806501f2)) (q (w 0x4ba01dc67b0006 0x9401584ab043a 0x2f842938717005e 0x5dc17b8cdd070a) (w 0x1fec35984470322 0xc7c2b887870fde 0x1c09e818302de 0xec33d800300ca)))))) (q (q (q (q (w 0x4c403d87ee804b 0x33c007402b8f0e 0xd741458291050a 0xa441e7403b8306) (w 0x23144328d15001e 0xcec01d400f8306 0xabc003813d02de 0x20c3bf407b80ca)) (q (w 0x1e2c3be820d0f0e 0x94001830500f6 0x10641a783ce80f7 0xbdc17a82ef1b5a) (w 0x5bc1a1807b0076 0xa012c0250006 0xb3203dc025042a 0x194003813d0b92))) (q (q (w 0xa4417f81410107 0xc7c18d824100b6 0x94001807b0cf6 0x207c2b787d0804b) (w 0x964683835480f7 0x28e5a5846305aa 0x326c6648def0be5 0x60c0b7814102c6)) (q (w 0x17240c180a2819f 0x194003813d01f2 0x28c06781368147 0x23a415189470ace) (w 0xc012854d0cf6 0x28c432803e819f 0x35d40c3801702c6 0xc012854d02de)))) (q (q (q (w 0x36e4051403f8cf6 0x15dc01f82a3019e 0x942a6816f0cf6 0x354c01d403f8006) (w 0x19407c816f007e 0xfe0018007027a 0xf6244803d0ef5 0x231c4eb8529015d)) (q (w 0xc7c2bb8779086a 0x1a2433d82a3007a 0x116c25c8195001e 0x17240b7803f0efe) (w 0xc0328007027a 0xa4c1664003804a 0xe0018000804b 0xf620a89fb15f9))) (q (q (w 0x10c201fc0070301 0x1424051c0010006 0xe72057c0030282 0x1324101858b0856) (w 0x34aa067c56d1036 0x3cc1b286c30dc2 0x37610b882d01e2 0x82418c862109b9)) (q (w 0xb4c11c84f30d86 0x2d41eb80fd173a 0xb3c2c584e90432 0xc2437280dd0406) (w 0x1c9c40288210992 0x17e40ad8d29019e 0x85c1578d0d105a 0x16b))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,114),(1,15503728671),(2,869281600038428811),(3,1761313),(4,136354945564703),(6,4888632707765603047995567110340758),(7,7121231429258632699937),(9,7382425633),(11,79172287078433),(12,8892258491164651626574),(13,1085494517682487497),(14,5030631862747575147218224495935520),(15,292187399139807577003968905238),(16,132503030603822),(17,1085473624813707417),(18,596745436063241612139308703770),(19,118208171581585),(20,127008090284239),(21,131951865258096),(22,72846304045474638944657577),(26,79172756840481),(28,105562780958753),(29,869295894897606689),(30,8486434630091679285390),(31,15435939873),(32,932333094467428398),(33,571993284996987914976263331872),(34,15287967843937247033138886589693509649),(35,309519770128300570470527647776),(36,131952066846832),(38,113809185431598),(39,1035933478015516705),(40,1085473624411078809),(41,8892303533760411074717),(42,105563719942177),(43,7919771695),(44,7822351843439410290830),(45,869273900369584161),(47,1121528813870309583),(48,3894688157114254870436146949783692),(49,4612231017206433161243),(50,442401),(51,7919771751),(52,9150269670931726811191),(53,383805543247256175342202544188),(54,614080523408419782105741353015),(55,512550097373931790394121134102),(56,833264898855452814),(57,5756032731472638705696),(59,61029405171737),(60,1085460979356147758),(61,1117024662808625263),(62,8855364976075170611232),(63,1080977173152448576),(64,294664187425529203101050404882),(65,58337164838512964109869082),(66,1080977170468036632),(67,8275532638966704342385802854268950),(68,792727004046802990),(69,4612231017210728603704),(70,972895731307503763),(71,8486430120993352474657),(81,12952911903),(83,1121528813870129198),(84,9187514495383337705639),(85,7600617058054349266961),(86,131956830847031),(87,1080970017400676379),(88,105563585724449),(89,9187564045975429071021),(90,2676402519328159365457565816822338342822862874),(91,85768349900827),(92,65289705754905495026737299),(93,37783396506510983879655480),(94,11677909095),(96,1116978477548396571),(97,126455582548107),(99,72844864969728566370246689),(100,105563585986648),(105,8486186900221437157409),(107,7600923309974292267039),(109,38385799291841472165642629893172650030),(111,132503030833198),(113,1080990368231481399),(114,9150512885651294593079),(115,75264524642021446139691040),(117,136355549864131),(119,1121523314097201198),(122,33551270554512861903970329),(127,8523260540600892268577),(129,69823399115048315708956810),(131,2393609092991424662932397465419807),(132,136903627661470),(134,116561924391106),(135,94018043199622),(136,7121235942205115662496),(137,5755929149780653727803),(139,74962293083605372939468846),(140,119311038160928),(141,1085480223091663017),(144,37783175050993312379396127),(146,1035941176878743616),(147,569500174995040708601531719712),(148,517962341498175510),(149,616566985868110800645122334872),(150,75264524642084675843883178),(152,131949113770035),(154,75260244371409191861444640),(155,10469236763),(156,113256610660439),(158,1753174),(164,35667481079689765741592608),(166,968386083359498375),(167,37783396492986988374745143),(168,9187564043225038971025),(169,83567246057496),(170,8560154033698865094743),(171,7158106903557298151558),(172,1035924133173387322),(173,126456790638765),(175,529886094992345701206498934871),(176,1121528812326428718),(177,6442704923),(178,72544072541027537325211823),(184,436896998114123801),(185,117657945956491),(188,594247792442099596583349182496),(194,86871888822305),(196,105563720744993),(197,309519166071363266108239347744),(198,1121528813870252205),(199,309519166071363265558483525664),(201,105563720646689),(204,7084252352371153625120),(205,105563586494497),(206,510089632760047341365120327704),(207,105563586428961),(210,83572547919905),(211,8855364977177434046575),(220,279808000149068461690631667744),(223,126457662529590),(225,788217356501598353),(226,72844237739893265418879118),(228,16644571167),(229,1117010361842090016),(230,23757373539),(231,69823399115048315239088262),(232,107213860454534),(233,113811064496174),(234,9187518998432672448654),(235,8892267506061763010702),(236,16108011578),(237,873791246241448070),(238,873793445264703622),(239,873797843311214726),(242,9187564043225642967215),(244,5030631850958740291778450752274462),(245,7637740264422146023577),(246,72540161380859617403691040),(252,14315123814493904920648),(255,95668787273862),(256,126455112851590),(257,512550097742866670766921089055),(258,968387729405567022),(259,1080990367291981888),(261,314456467798772767621180136366521556295726),(262,1117019715073155130),(263,14563532854),(264,9150666042132075593760),(267,131956831281206),(269,72543149938066386674171936),(272,1117024659453141020),(274,41377110001513574599895724425747832977),(276,74960485077468777860562974),(277,64878568546351),(278,9187564043225978822850),(281,1121515618656944322),(282,788222854126764065),(283,788217356233105553),(285,1117024664419238006),(286,136352327991353),(287,96768432914478),(288,131955220668512),(289,1022367149031120951),(290,69520872494198690998509615),(291,4464544447140026834976),(293,131955220668470),(294,864776894724636704),(299,5719053676029663469623),(301,37783027477040722165891098),(302,9187564043223227007144),(303,71335109796399563205386415),(304,8486371564852415193233),(305,1080977170870747166),(307,64878769987643),(308,309520072802634978777012797472),(312,1393932703142758196232656447911020923403493410),(313,1121528813869990061),(314,594280739175862720002720768059),(316,7919493167),(317,123616834470152191827386402),(318,3894655971277770160843957770207296),(319,7895769480028073189408),(320,1121528813870129327),(321,21101812698522364347945674052783810550073349373969),(324,337802411001462795),(326,1040427732532715665),(327,280424574350328184339796261733082950008863),(330,616566985868115308644272701584),(331,927827292595216412),(334,8523391175782854901954),(335,127008090218582),(336,1080977166776803386),(338,10469769271),(339,7121231429258632699934),(340,1121515617918664857),(342,616555801939071663091001532552),(344,126455649788077),(346,927820696397742111),(347,9150548899605779005472),(348,901175),(350,5866771764703640297614),(352,1040445321497026649),(354,1040445327000789077),(355,614076292278830675086572732448),(356,968380033428209799),(357,10603855926),(359,531455546046693398),(360,531455546046595094),(364,83572547862561),(365,8486430120990667702331),(368,968387731083485319),(369,75264524642054431891218464),(371,41210956499557323235437636020962017312),(372,37783101327070711194812465),(373,9187564034979037544642),(374,7718420538),(380,53331683131424),(382,136905372655817),(383,131955220668506),(385,9150454352055782047896),(387,32989308665898),(388,562982392370028573),(389,309520676490623888115099762719),(390,32438948806682),(394,4243043903368260198426),(397,131955220668474),(400,544971293066715168),(401,1085473623605714990),(402,12886179901),(405,9150116548544463323186),(407,5050916748228279694518374927654944),(408,4685796232327512740683547532599351),(410,62569364446896191171780767),(411,75264524642104469133582480),(412,7600761199081552543776),(415,64878568464415),(416,35738154827808),(420,35738154893344),(421,131956831338543),(422,35737886392352),(424,6161743977814304374806),(427,74959009157793950749638711),(432,614065412204744604099581534267),(433,126457662586927),(435,711649014735487006),(438,1085494515534733454),(440,131955220775023),(449,1085484072456282306),(452,4575310497569269276697),(453,932353985255563403),(455,127008090284233),(459,1080977167716458589),(460,114905475416096),(461,1035924683063902376),(463,8486466158589753508040),(464,1049463519492432011),(468,1080977170736472092),(470,8486470663288824971407),(474,75264524651106718908276895),(476,4612230989720387518496),(478,113812742463627),(482,1085497268072161446),(483,702640713217032225),(487,810744701695393960),(493,869293696008708238),(495,309520072802634976027696832584),(496,684596627222691872),(497,98967590625448),(505,105557411487771),(509,797233352923136033),(510,274852008419498889360626147350),(512,966766),(513,7919747131),(514,810744151738220686),(536,15435980910),(539,9187347845152077373612),(551,98967590600871),(556,7382687799),(557,711654509541539873),(566,968387732291444871),(567,63229502349359),(568,66498631651092862805975184),(571,8744711567872341065870),(572,788217356501590155),(574,9187523495984113393817),(576,9187564033879190380738),(587,37783175050993310903001119),(589,914293952449568855),(591,1121528813870317779),(598,309521584070648515997811310680),(599,544999333096513592),(600,136354006220952),(601,9187564043225978699970),(603,63229301055543),(604,711652310518284321),(605,50583642456138),(606,50583642456090),(619,36574175444400187866800160),(621,614080523629902313678424358968),(623,74961001577306090384318496),(625,4612122917624390877215),(626,517964540790104138),(628,414381198463688735),(629,9150296712870456139806),(634,33551270577037458050121754),(635,53332220182560),(637,118211795427475),(640,545000433883217976),(641,545000433077911608),(643,136353804157017),(644,131956831281242),(645,7718420535),(653,131957033328807),(655,616563962704980013679150760023),(656,8523364149784896331926),(657,36574359997414816983998489),(658,1049437680969285774),(662,299613227610234533879222730786),(663,4612122903329330561056),(664,936862535235526815),(666,1035933477881298977),(670,64683361205110428108324894),(672,869295893890867246),(673,136353804386393),(688,68727262249052),(689,544999333096251417),(692,9187518998432672481474),(693,131957301805228),(700,14462751817976295047214),(702,68726725247036),(705,53332488618016),(706,117112015798416),(710,684594977485307936),(724,927847084273958959),(727,96218408804491),(729,58034047669667897658761280),(730,16443408564),(738,6912925775),(742,9187582042779671871669),(743,544999332425162777),(745,436899747497377824),(746,436899747497443360),(747,968361341193633916),(758,9150512885655724105760),(759,7718420567),(760,292766415130460189),(762,436896997979717657),(763,544988887400505376),(766,291315936869647061775662711910073249685536),(767,131955220725856),(768,299615645720150700367538290705),(771,72845455270016133740003384),(773,126454441295902),(774,15435939936),(776,4464643554371925901368),(778,1080943081580576800),(779,72846267097939997529555142),(780,563003285842821152),(782,1035945575932084363),(785,7584145463),(790,1769969634775760968),(792,788217906391629963),(796,103915929821352),(798,1035908187906162790),(800,3187043),(802,3219811),(803,616566985867583820107105140768),(804,544988885588344857),(806,30226244894692669982834698),(807,136903627759817),(808,136905372786883),(809,1080969470128021536),(810,136905372664009),(813,107215269789729),(814,1080944184179867760),(819,972895730972352647),(821,1035945572240769113),(822,1116972981198831736),(823,563003285842886688),(825,114363102503110),(826,968380034502090887),(827,711633619693346870),(828,1049465171377447046),(829,1425454),(830,5608102964822431490072),(833,1080969474289303585),(838,7919689775),(843,869290946021531787),(846,85768417247264),(849,131956832059510),(859,131955220725807),(863,4243043903368260214809),(866,1085473624812920889),(871,1035945575999725773),(877,974903),(887,864774697177841687),(905,66527836250199),(906,864771402066083904),(908,927821796849270862),(910,1085479123579953294),(912,80273610948698),(913,80273610948704),(914,8854955130914410520607),(922,98967590600828),(923,1777718),(924,9187564043224904753297),(926,9187564043226314358990),(928,1040445326933483655),(929,72845418363038630533013646),(932,14362239086),(933,7600495458113349222417),(934,16644882542),(935,1080969473349304352),(936,7718420513),(937,1040449725315375251),(938,126457662636150),(944,15436791927),(964,83569393803297),(976,1080977166172635168),(980,34760712756848120325087279),(981,126457662586938),(991,8854955130914746064927),(999,7084337941660231131169),(1002,117653784223767),(1003,864744460675186720),(1008,4612231017210057252889),(1033,124806650757288),(1035,9187311809207695777850),(1038,1080949679925616668),(1044,968361891486474387),(1046,131956832059503),(1050,131956831797359),(1052,8523364149783889698963),(1053,1117019161626460249),(1054,74962255937871111938244640),(1055,9150666051479267893455),(1056,113813212225681),(1059,409872651033993247),(1061,126450682552347),(1062,8855473062466563088465),(1063,8855148803293056737310),(1065,105561036013632),(1069,1121523315305160857),(1074,106115020071065),(1076,7637816833862215655488),(1078,8855139778501616033874),(1079,563016481593065532),(1084,131955220938833),(1085,1040427732599824519),(1087,14429577351),(1090,963883580156223566),(1091,1121528814205984944),(1094,968361891486441614),(1095,968370137890807943),(1096,1121523315976560841),(1097,45943793376373119300329527),(1099,932341340871843994),(1100,680106771759169623),(1101,716150961068228654),(1103,309521584070639497802768932919),(1108,80273610948732),(1109,80273610948666),(1110,716158662817660986),(1113,1040449725382910154),(1118,716150962276384814),(1121,8486335536606225973407),(1123,1085495067438227601),(1124,136353803870262),(1128,932341891634380959),(1129,1080977170870689822),(1130,1080977173152391232),(1131,720663361889706131),(1133,788217356300238987),(1135,932341340804694166),(1138,1085473625686343855),(1142,544757696257681158551681302668),(1143,1121528813870227601),(1145,1085494517078286505),(1146,1085473624679514269),(1148,1035945575462789254),(1149,1035941174596984862),(1150,113256207982670),(1153,927847083804196911),(1155,15503745190),(1158,96218878451854),(1164,8855414550312466382990),(1166,1278045),(1168,131955691233424),(1172,968361341596418201),(1175,9150301219222755262584),(1177,103916265373852),(1183,1116979576859156510),(1189,114363102060679),(1194,1116976274834137143),(1195,1085473625417785500),(1199,932333094467453063),(1202,62870636662092568835793031),(1203,932341341543014539),(1204,7121294485151041167390),(1206,1116999922856960055),(1211,869290946961080462),(1212,1121528813870096557),(1215,932341341542989959),(1221,13893132430),(1226,4243188036150737166358),(1227,936862535503962271),(1231,1040428282691068039),(1239,932356186829086879),(1240,106115020226720),(1241,136904768684244),(1251,4612095881731566354463),(1255,136904768463029),(1259,1121528813870252208),(1261,932333094467485841),(1263,10469777501),(1269,936862535235395729),(1272,4612231018861271253048),(1276,517963990832963654),(1282,72844938756699913473695889),(1283,391234996207448426106092707870),(1284,788217906391621767),(1290,562999985160208413),(1295,106114684551225),(1298,113813212414094),(1299,414381199000559647),(1305,9150148073741452017718),(1306,1040455772629491847),(1307,1121530463808970968),(1309,126457662529583),(1313,8892199937223676985390),(1315,72542633514826559015665803),(1317,72543260848257847549747343),(1318,1049465168827113642),(1321,1121528814205984976),(1322,87971601760395),(1328,10470252679),(1331,136905372475561),(1334,15571148995),(1335,136352327221305),(1338,927827290380263451),(1339,932351236409311377),(1341,136903694680181),(1349,562985691509030944),(1353,1085473625686147217),(1358,4243188036150669828125),(1364,932341340871843987),(1371,4612122917624928018464),(1373,1044962122310992040),(1375,1121528812259319953),(1378,1085463728604979342),(1380,136352327647296),(1385,43525941701101317956001824),(1389,16711819465),(1392,9150301215920327696438),(1397,869290946491195534),(1401,117269494144196338226946082),(1404,4612194978517701885969),(1406,1035924132972314758),(1411,932325396946477110),(1413,113812742430862),(1414,15637995687),(1416,544755278406032920444406988938),(1423,1117025214175502509),(1424,52780517965853),(1425,684599924280991799),(1426,98967590600762),(1433,7158124910807975280774),(1434,113812541137055),(1436,810742502202261534),(1442,87421443252359),(1443,788217356300263559),(1445,517946396499173398),(1446,9150287705671201398812),(1448,436899197137412125),(1455,7896134288640320413774),(1458,1040428282691182727),(1461,96768768532615),(1464,10604175390),(1465,4353949569234779168818),(1467,86867928915998),(1468,72543482222672238823202846),(1469,1121523315976298665),(1474,9187347845151808798750),(1477,1080977166776803382),(1479,1121530462130839705),(1482,4353724365611158724633),(1483,517963990765748250),(1486,37783175050993310567456799),(1488,788217906391654539),(1489,1080990367291924544),(1491,4612231017210728374301),(1492,869295895300268189),(1494,932341339932188702),(1495,936862533691826311),(1496,66497856869815823421874316),(1497,1035914785915191329),(1500,4243161012903638130719),(1501,711653963477475462),(1505,105563720712225),(1508,1116961434917298230),(1510,74959230550247482564509726),(1512,136904701386921),(1513,9187577554575019221164),(1515,5030515479759418154709768444018718),(1517,131955220668463),(1521,9187564043226314031272),(1527,1884279),(1529,4243192539750297198647),(1536,864774697379110967),(1537,79167052046361),(1540,1035926881885814886),(1542,1085495067438088337),(1544,32989308665882),(1545,10603962398),(1548,1080943081916153888),(1550,869298093920878737),(1555,995410430440046736),(1556,720663362091032723),(1557,1121528813870317752),(1558,788217906391629969),(1559,96768768483467),(1560,932341891634380939),(1561,1044962122311016622),(1562,797205857883873312),(1563,1121530463808970936),(1564,4612231007314721300512),(1566,562985691509096480),(1568,563014831989858363),(1572,4612230989720387510304),(1575,517946946456313882),(1576,3624132635),(1579,62568405207188355544473650),(1580,6161892629037869097010),(1582,15503745198),(1583,75264192533107112520720444),(1585,702640713217089569),(1586,1121515068766724249),(1589,968380033428332691),(1590,66498779238544706291048588),(1594,8486213928416270835762),(1595,927847086958428193),(1596,864776896872423488),(1597,977390528264626263),(1598,1085495066498539680),(1599,914299450343251994),(1602,15436013683),(1613,98967590600794),(1615,9150512885652569923662),(1617,1116976276981882938),(1621,1116976278793887833),(1622,1116978477548707933),(1624,5829855727767865974814),(1626,963853891463290969),(1634,8321753115),(1636,869298643206905946),(1638,4612194978517702271008),(1645,87421711753363),(1647,8855401009271242760281),(1648,8855328947281171587153),(1649,932333094467510411),(1650,963853889651286074),(1651,7895909108658951888924),(1655,4612231017210325721117),(1661,126457662529632),(1662,126457662636143),(1665,131948845203503),(1669,131956831281210),(1670,131956831281248),(1671,94012271190066),(1673,1117024663345430617),(1674,869290946692645017),(1680,105563317993505),(1682,4612208489316584267835),(1683,105563317288993),(1685,8855473063568490938479),(1686,7637740263871517638790),(1691,8486290496760520163361),(1693,126457662529594),(1696,4612208489314839396381),(1697,1121528811319795872),(1702,13960339651),(1707,1040456322922438798),(1710,968370137823649937),(1711,932333094467477639),(1713,72543186845076880935141488),(1714,4243142982560129671193),(1715,4464630027627574779929),(1720,6530710405377279090720),(1721,72542633438249967421751326),(1729,1121502422235340957),(1731,1810633),(1734,1035941176878686272),(1735,126457662529626),(1738,9187564044322738634842),(1739,1121502421832769696),(1742,15436054647),(1743,136349643407476),(1744,62265435531203597015040059),(1749,15436013664),(1750,7121289985399704453153),(1753,1040455773166362759),(1761,2031735),(1769,15436013626),(1770,47758325821928834941206558),(1772,1117019165250486383),(1773,977349845126438944),(1778,126452159619183),(1786,7932964726946336424000),(1787,4464643554371925639193)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2396177 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1422067c84d0b05 0xa2432640b5816a 0x211c51384ff07b2 0x111c245848d0b42) (w 0xabc05a813d1772 0x20b41fc82170bf2 0x28c0578d0d0a12 0xae2057c0010006)) (q (w 0x2d600180af106a 0x37600188350861 0x1d8c5c586191b39 0x2040688b0681db) (w 0x108c2138615144e 0xb2c26482030cde 0x1d943b3816f0ee6 0x100407687630eda))) (q (q (w 0x20d405a876501ba 0xfa040c003015e 0x1c4c09e40af8006 0xa4404140b5800e) (w 0x20d428481410002 0x20400180a300b6 0x20c686833e8107 0x19400380030ec2)) (q (w 0x25c0eb40818102 0xb942804083886a 0x2392068c49d0b4a 0xa4c53384371992) (w 0x56c09b802300d2 0x404081410006 0x1b6c012808081bb 0x314406ec00101ba)))) (q (q (q (w 0x1d7c2b9867681db 0xc642876b02de 0x21bc362861081fb 0xf7c2cc830c822b) (w 0x1094222864d0096 0x138c51384e90852 0x20c34387730992 0x15ec3b180fd07f2)) (q (w 0x3743b380810526 0x212a025c00101da 0x100433d80dd8aea 0x23d460440ed8db6) (w 0x31d40dd886500a2 0x5bc20085750d82 0x1b6c33d80f3055e 0x3f6001804b0102))) (q (q (w 0x3b407e801f0801 0x1b6c025867b055e 0x10c200fc0010006 0x433d876b0aea) (w 0xc025801f01db 0x92025c163003f 0x7c3b280031b56 0x36ac05e804b0102)) (q (w 0x4001801f0ff2 0x20c2e286b4803f 0xf3c69b823505e6 0xa4c01d815b1362) (w 0x1c09e818302de 0x374057801e804b 0x7c0c880250cf6 0x23e2025c0030102))))) (q (q (q (q (w 0x104c06683af006e 0x1a641518435118e 0x2be00381831766 0x19e430b8c7f0fd9) (w 0x231c05780911036 0x16c51d8575086a 0x9433d804b007e 0xc0b781950322)) (q (w 0xfe00f80070102 0x9460180830271 0x1fe4003813d0526 0x19ec2ba860c804b) (w 0x7c01f87f9004a 0x1de200fc0810006 0x7c0ec402584f2 0x10dc3c5403f8006))) (q (q (w 0x158418785a511ca 0x105c2c9855d0afa 0x1df43c684c90b06 0xfc14980010efe) (w 0x28c2ba867b02b2 0x12e001801f0f0a 0xa8c0fa8a1f05a1 0x3c07c86890cf6)) (q (w 0x4f40ca845b0972 0xfc0258183000e 0xc6e9878502de 0xe00f877f0eae) (w 0x1eaa007c2170801 0x1b6c3d5401f990a 0x12e1498302807f 0x15044d882130809)))) (q (q (q (w 0x25c148826b121a 0x336c391405b84a6 0x1c2a040cd5f19c6 0x1bf4340870515f2) (w 0x2aa40618d2c8123 0x28e24785d4812f 0x15c433d805b0121 0xc3c5e640918e0a)) (q (w 0xa4c1ae835b086e 0x1c0c2ba867b02b6 0xa041498bd6815f 0x40c35240bd8e16) (w 0x1b2c006800501a2 0x1bcc13f86fd19de 0x32c2002c0030dfa 0x4f424085d508fa))) (q (q (w 0x14384805f0a66 0x1c2c37e80af017a 0x304c00080030122 0xc37f86db0802) (w 0x13542388ba8800b 0x2dac4908a2507b6 0x5fc0a58baf0062 0x2aa402d80c3012e)) (q (w 0x3641a8897014a 0x28d2048cd57107d 0x36c085887b0aaa 0x2aa444b82530122) (w 0x246052817f12ee 0x16bc1e882310669 0x10144d88d830296 0x2aa44bb809117a2)))))) (q (q (q (q (q (w 0x1972048c897014a 0x2be1c9846d0716 0x1b946af8ce30cb9 0x2bc2ea8a1519be) (w 0x1e1c3f781310992 0x15c402487fb1042 0x400680910cf6 0xa4c5b5817e801b)) (q (w 0x18f2057c0a5012e 0x1b8a05ecce318d6 0x3363f68785142a 0x18f205ec46d0179) (w 0x19ac6af80db99b6 0x33467180bd0baa 0x1fe42648785055e 0x15d440d80010fda))) (q (q (w 0x2f600680af0cf6 0xa4c4bb836d0221 0x20e40e740dd814a 0x2c4207ec3930716) (w 0x5ec25880d500a6 0x22a40a18cdb13b6 0x175426189df19c6 0xe0a029c7f50a0e)) (q (w 0x2f4c28f87350b62 0x14cc5f1848118fa 0x3f42bd805317a2 0x19b461c872080a7) (w 0x3c44ca80688207 0x50c66d817b0a86 0x1a609e8ce30206 0x1df43f98ba70db9)))) (q (q (q (w 0x285461c86e881e3 0x1a407882b7055e 0x173412e4069827a 0x31f45e98549078a) (w 0x14cc5f1848103fe 0x1a402940f197a2 0x14e00280fd027a 0x1f8436f80810d75)) (q (w 0x1f9c40087ff19de 0x4f407880530efe 0x2f406e800101fa 0x1b6c2008005001a) (w 0xf045cb83e080a7 0x5f420a84170266 0x284018894b027a 0x14c2368d5f12be))) (q (q (w 0xa7a002c0050002 0x1002029c7370b82 0x3600186f1001a 0x345f780530001) (w 0x1bc405780ec801b 0x1a6002800d0006 0x14cc240847d0d59 0x13242ea88c90922)) (q (w 0x343b187650ee6 0x1439b8029027a 0x36071800580d2 0x23d443280511671) (w 0x2e9c2b186cb0d4a 0x1a63858709127e 0xd7206ec8fb0801 0x38e0ad8293086e))))) (q (q (q (q (w 0x2baa076cca30f41 0x23ec30540f18126 0x20a408740fd8006 0xd741ad88c31266) (w 0x30c0ad82930cea 0x3f42858a3b0cf6 0x38c44f8dd881fb 0x28ec67e8d8f0cf6)) (q (w 0x3f409e850b1a76 0x36002800d01fb 0x40e2e1800304c5 0x672085ca090cd9) (w 0x5f443c814b0bea 0x69c0fe809f01e2 0xb22088cbdb0cf6 0x31642d7411d90fe))) (q (q (w 0x1b6208fc1a714aa 0x31ac2b787d3142a 0xabc33d811f0092 0x142c17f831b17b6) (w 0xc2e18263023a 0x285466d86d8823f 0x15bc3e985d516be 0x264105412f8092)) (q (w 0x44452a81730c62 0xe5c157867b025e 0x142c17f831b17b6 0xc131811f027a) (w 0x17fc002800d0b86 0xcaa04cc5c3000a 0x44615785c317e6 0x1b2c08a802309d5)))) (q (q (q (w 0x24fc2bb8cef0cf6 0x1c2c37e8c130e12 0x170c00186f30df2 0x1c642bb8a42823f) (w 0x4be0ed81dd03be 0x38424184890d39 0x4bc635810502f6 0x327c07284da81c3)) (q (w 0x12a072c5c30fa2 0x3942bb867b0d2e 0x4740708a550202 0x1404c850b023e) (w 0x3861498b648097 0x1f143e888fd0145 0x8c50284de8147 0x44427c802d0602))) (q (q (w 0x19ec149835d1362 0x4f40e580a30aee 0x14285811f0096 0xd62016c00d0132) (w 0x31f412e82ef139e 0x4f2025cd430a66 0x1aec39185cf18d6 0x19ec07080230d2e)) (q (w 0x33bc28586df0aee 0x1f1c40087ff0b4a 0xb437f877f0fce 0x1400180990096) (w 0x230c1ae400d801a 0x18e41ad40238526 0xb614980231362 0x204cc0c30215))))))) (q (q (q (q (q (q (w 0x2dc4200400d801a 0x1dcc66687628147 0x343b2876d0ebe 0x2e403540e5800a) (w 0x1ab40bd817f00a2 0xc3c24e8ae10c0e 0xd741ad811505aa 0xa4c07087711792)) (q (w 0x15dc3b5867b0096 0x1bc43af84010ae6 0x1d8c26487370006 0x32140258dc280a3) (w 0x1dcc000876500a2 0x16006800501ca 0xdcc6a68a4b1315 0x69c15c400d86ea))) (q (q (w 0x540058011001a 0x14600280030dee 0x162453680bd0801 0x1b6c1b5836f0ab6) (w 0x4408780030dee 0x1446a680150016 0x26c4227406b800a 0x3174483829311e6)) (q (w 0xdbc2ad856701fa 0x44087836b06d2 0x14400280150016 0x13aa00ac00100d6) (w 0x1c241b084ad0376 0x35406c8b7880a3 0x2eb414e875302d6 0x24641e5867307de)))) (q (q (q (w 0x14f401483930ad2 0x6ec0de8969109e 0x1c0c2b8867b0dfe 0x2f446ea87050ada) (w 0x1c0c3858b7700a2 0xabc37e850b0ada 0xc37986ff0e0a 0x134c2564051802a)) (q (w 0x1ae3c3878d0f16 0x2e63f98d670d71 0x1aa05ec54300e5 0xa441d406b9946) (w 0x15b403980d58912 0x1fba05ec50b017a 0x2f440f882119de 0x1ae285822100d6))) (q (q (w 0x4f405ec64f03a9 0x342c344842b0b1a 0x33e4ef80ce81b3 0x124465a8a150d71) (w 0x175436e40e199ce 0x4f4070807281cb 0x36415780cf017a 0x15c42b6867b014a)) (q (w 0x6d4035802b0a16 0x5402881b1036e 0x1b7c1578b208057 0x1440d8802b0efe) (w 0x3437b402b802a 0x19ea006c0030056 0x34081402b932e 0x6c44ef858280a3))))) (q (q (q (q (w 0x5402881b710f2 0x342e185ff001a 0xc051400d8002 0x24fc275852280a3) (w 0x1ae3528b710e12 0x10dc4728a6712d1 0xa4c00a81bb00d6 0x15d433d815b001a)) (q (w 0x1ae00180510e06 0x1c2c3658cef0df9 0x28e687839a80e7 0x1cc38482f712ae) (w 0x1ac36581c1063a 0x1c2c3798015055e 0x23ec33d82930106 0x1443818575001a))) (q (q (w 0x1c22035c0010006 0x1c1c3858b7101a2 0x12442ea40738d4a 0x1bf45bb80cf827a) (w 0x19ec2bb86f900be 0x6ec35280730502 0x1ac028800d002a 0x285437e40518006)) (q (w 0x1c1c15780510d96 0x14600186f30e16 0xc7433d829318ad 0x32ac5a682af0aea) (w 0x6d40068ca31076 0xd5a035c0150362 0x1ce3c6878b0b4a 0x6c415c806b0d39)))) (q (q (q (w 0x1b8a035c01500a2 0x33f46ec8ba7052e 0x6c40da807300d6 0xae436d801500a2) (w 0x2940e2406b8002 0x15d406cc67b01a3 0x6d467287850152 0x206a07ec4890362)) (q (w 0x34433d8575019a 0x2a60d881b50152 0xabc05480e10279 0x6d4006848901fa) (w 0x1ac00a80510362 0xe2436440a98572 0x6c4054869c81a3 0x3682054c01500a2))) (q (q (w 0x5d41d685730882 0x19ec15781c5019a 0x28ec67e8d3b1b1e 0x299c08e82010572) (w 0x1440d881b5001a 0x386054806b002a 0x3f619c85fd1109 0x23944ab830f0145)) (q (w 0xabc149815b086e 0x3f451d8d3b0cf6 0x3405480e1027a 0x1440d881b7036a) (w 0x403586db002a 0x6d406a869c80d7 0x2e2051c50f0362 0x4f42a180e5153a)))))) (q (q (q (q (q (w 0x170c0da80730146 0x6c403589df0002 0x972039c051002a 0x221c1a982990256) (w 0x2aec2a985490036 0x14cc1408bd100be 0x1ac00a81b500e6 0x209a00dc051001a)) (q (w 0x17b2039c6c91ace 0x6c00a81b7036a 0xe64529401b80a2 0x2f4455d89df0a92) (w 0x1ac00d85330502 0x3400a80510362 0x6e14988d0801b 0xc37f81b10549))) (q (q (w 0x225a006c015001a 0xae200ac09714c2 0xa4433d4051905a 0x28e118867a80d7) (w 0x19ea054c22f0cf5 0x27c33d40b983fa 0x356135867a813f 0x19ea070c2930cf5)) (q (w 0x94c41a40e584da 0x24e049867a81fb 0x19ea04ec09d0cf5 0xa1c33d40a5814a) (w 0x42e4d7867a8207 0x19ea087c5af0cf5 0x2bf433d41159082 0x47e170867a823b)))) (q (q (q (w 0x19ea095cb330cf5 0x282433d412f966a 0x4e646f867a826f 0x19ea09dcb6b0cf5) (w 0x259c33d41438a62 0x58e4bf867a828f 0x19ea0b4c25f0cf5 0x2c7c33d416f91b6)) (q (w 0x5d6617867a82e7 0x19ea0bbcdad0cf5 0x2dec33d4181983a 0x6466d9867a830f) (w 0x19ea0cac99f0cf5 0x30b433d419d949a 0x6f6202867a8377 0x19ea0e0c8d10cf5))) (q (q (w 0x259433d41c59a2a 0x72e44b867a838f 0x19ea0e7cd5d0cf5 0x30c433d41d5876a) (w 0x7664bb867a83af 0x19ea0edcb470cf5 0x291c33d41dd90d2 0x78e130867a83bf)) (q (w 0x19ea0f7ca050cf5 0x2e8433d41f1958a 0x7d61298c3283e7 0x19ea0fbc3350cf5) (w 0x149433d41fb88f2 0x7fe38e867a83fb 0x19ea0f2c1e50cf5 0x28d433d42038a42))))) (q (q (q (q (w 0x82e198867a8413 0x19ea10ac28d0cf5 0xef433d42198e72 0x87e1d0867a843b) (w 0x19ea021c0430cf5 0x21ec33d40c38186 0x88e696867a8443 0x19ea117c7cf0cf5)) (q (w 0xac433d4231854e 0x70e0e1867a846b 0x19ea11cc3370cf5 0x9f433d415182a2) (w 0x1c6038867a84a3 0x19ea12cc3fb0cf5 0x31c33d415b82b6 0x5660ac867a818f))) (q (q (w 0x19ea0f5c1eb0cf5 0x8dc33d412d825a 0x97e447867a846f 0x19ea129c25318b9) (w 0x8c33d40838106 0x26604c867a8047 0x19ea00dc01b0cf5 0x25c33d40f181e2)) (q (w 0x5960b2867a812f 0x19ea130c7410cf5 0x38c33d403d807a 0xee01d867a81c7) (w 0x19ea02dc05b0cf5 0x24433d40af815e 0xb6016867a8123 0x19ea00ac0150cf5)))) (q (q (q (w 0x440e842639b2e 0x1c09e400b8016 0x4e009800c8023 0x15d447d805b002d) (w 0x172420087030306 0xc37f800d0022 0xc458580e480b7 0x29404b817f005e)) (q (w 0xc602d800d0306 0xc601880fd0025 0x4a04dc09b0c39 0x6f2018c031105a) (w 0x15040a58213064e 0x78c07880930302 0x746061815b0376 0x164c127815d0659))) (q (q (w 0xa8c54989b10196 0x32e04a89db086a 0x2bc00885c90d19 0x16c00681830062) (w 0x357c06d86e2815f 0x1fe434c80d30342 0x60c04d80cb015e 0xc402d800d000e)) (q (w 0x60c1b181d0815f 0x16c00680110b92 0x361c47640d3815e 0x27c21e858502ae) (w 0x46c038811700ea 0x24cc00581c50426 0xb41ae835b1362 0x3840b980c30046)))))))) (q (q (q (q (q (q (q (w 0x8c51d84588047 0x34008818301a6 0x8e057803100b6 0x98c00a8d830379) (w 0x38c35180a502b6 0x3400885c90306 0xd8a00ac02300b6 0x442e48015015e)) (q (w 0x18c6084015801a 0xc3c11886cb0e16 0x5c03b81810d4a 0xabc008818308b2) (w 0x61419481768047 0x8c38482f7170a 0xc37986ff0076 0x113a011c001001a))) (q (q (w 0x24c07889b103b2 0x22aa016c21500d6 0xf1c09b8cdb03e6 0xc60c1877f05b2) (w 0x4dc0f58323034d 0x1b7c35d81f319b6 0x16943f38cef0b9e 0x4c00b87ff1002)) (q (w 0xb401880010022 0x340118183002a 0x442e480348063 0x2442ff8183005a) (w 0x60c0118031014e 0x400680110b92 0x15c43894023802a 0x1a4382402d8022)))) (q (q (q (w 0x340c18709005a 0x1c1c37f86f30046 0x15c382402d8006 0x17240c1802d0096) (w 0x54011800d0022 0x226453b402d8006 0x1fbc3fd8d13002e 0x34008800717b6)) (q (w 0x4c2b8802d0002 0x32c00b40318046 0xd60c1877f0ef2 0x1dc06580190d69) (w 0x224a00cc183002e 0x1ffc40087c70102 0x340c180110032 0x32c03687c48033))) (q (q (w 0x1ffc08987e68077 0xd400c803b002e 0x60c00985770062 0x4011800d0022) (w 0x2d1432e4019805a 0x276c36186e5028a 0x208400b8077142a 0x1e1c3fd80490262)) (q (w 0x4c2b88bdb0fde 0x60c00080190096 0xb40118015001a 0x1d5c5f78402801b) (w 0x14c2014013801a 0x343ab80130002 0x154458685908027 0x6c07081ff082a))))) (q (q (q (q (w 0x85c2ba889b01b2 0xfe40da81b10ed6 0x5401480ce802b 0x6d43568013041e) (w 0x1b443b287630996 0x1943ae80050362 0x1d2c00680030de2 0x1b443b287630996)) (q (w 0x140db86870362 0xc37880650eba 0x53c37e4003801a 0x802002c70b062e) (w 0x13401081f1038e 0x10d42008575018e 0x1a9411481830326 0x1c0c38486ff0c92))) (q (q (w 0x1bd4379870b062e 0x37400181c90e0a 0x72436d87030c46 0x1b6c103400d8006) (w 0x342c3a640138006 0x6bc670883c802b 0x3540bf8033035a 0x9d41a6826f0276)) (q (w 0x15b40248d2b0642 0x29468682df0006 0x6636d840101fa 0x6b40998275189d) (w 0x20ec080888d0272 0x205426b8149027a 0x343406180a50032 0xc00a840101fa)))) (q (q (q (w 0x5616f800d0db6 0x343404b8d5f0f11 0x6b40f5401981fa 0x8e0e786888037) (w 0x4aa016c0fd0571 0x357c0d24031845e 0xc201ac1dd012e 0x7bc09b8c631852)) (q (w 0xc60c181a902a6 0x5600080150025 0xee36d800310a5 0x2d200ac01500a1) (w 0x12e00187971746 0xae400cc1830031 0x14400680150096 0x37da00ac6db0476))) (q (q (w 0x1b540d686b1047a 0x1e5400085a519de 0x1b6c01d857503ba 0x1e943cb879d001a) (w 0xc09280030eea 0x1094296403b8db6 0x1a842d384f70a06 0x6c0138d9f1956)) (q (w 0x313c19283130622 0xc2eb81390266 0x12e3c6873305be 0x14616f85f10dd5) (w 0x3dc2fa806f0bed 0x4f4028801b0d92 0x1e3405286db0096 0x30c01d80011036)))))) (q (q (q (q (q (w 0xc173404b801a 0x312402580150002 0x206a025c03b0096 0x1e12028c6db0d1a) (w 0x12c0288c490d1a 0x1d52025c03b0db6 0xfc624804b0db6 0x1dfa01fc03b0096)) (q (w 0xfe01d803f048e 0xc400580790cb5 0x912025c0c30063 0x25420882bd1abe) (w 0x15d451d8535086a 0x60c36d8401002e 0xec02581a902a6 0xc0068015007e))) (q (q (w 0x1c8c614819e8077 0x1ec40c1813703de 0x10d401989ea80a3 0x6ec3e380d502ae) (w 0x171403c80210126 0x30c02881a50336 0x1ec43cb80110306 0xec3fc868d0ff2)) (q (w 0x3436d8003007e 0x30f44134033802a 0xfe02080988077 0x1a7c3f980c10089) (w 0x1ba4656803f0366 0x10046ec85730036 0x209c18b88190ffe 0x1b6c025803b12aa)))) (q (q (q (w 0x1e2c3ff8015001a 0x1a3400180330f46 0x3636d80331032 0x4dc12880fb0e29) (w 0x1c0c2b68704802b 0x13c03386828067 0x11616e8d64807f 0xc5c0f684c90315)) (q (w 0x1efc6f280031746 0xae46868ba30066 0x206a019c0ad0006 0x76a029c56d031e) (w 0xb74361801b0296 0x20840248d2b187a 0x2e8c416850900a6 0xcc06182b91a1a))) (q (q (w 0xb60168003015a 0xb436d8003007d 0x1a2445681c28067 0x349c05881ab026e) (w 0x60c001877f0eea 0x6600c84b6807f 0x1bac45480930579 0xe60c181370072)) (q (w 0xe2029c0fb045d 0x68c0d481531882 0x5f402981a48073 0x313c09981bb02f6) (w 0x20b401c8801062e 0x30c01f80130032 0x60c36d80030066 0x4e36d834b005a))))) (q (q (q (q (w 0x2a2c174827b010d 0x200cc34905ae 0x4d433740138026 0x152c208402d8992) (w 0xe61ca814c8067 0xf2029c4fb1156 0xf61e8809d0146 0x7c202bc4170c31)) (q (w 0x1d4030405b809a 0x120c15d8bbb00b6 0x3a42d8844b0bc2 0x199c1008b251156) (w 0xb74126805702c2 0x8cc08680530d5e 0xc3ba877f0eee 0x164a029c77d0f1a))) (q (q (w 0x159421683cb02d2 0x56401e805280af 0x1e142ba805705fa 0x14e00680130572) (w 0x160c20b849b073d 0x4a426484890caa 0x14c09e80f90efa 0x4c3bf878d0de6)) (q (w 0xe44544053801a 0x2e54364405b89f6 0xc3d2870b00b6 0x1c546fa820480b7) (w 0x1c8c24b836680c3 0x13ec03080390e42 0x18635f867c8073 0x18e37a8a070dfd)))) (q (q (q (w 0xb3c16a8a7b04d1 0x1e5435884c901e6 0x18400187990f2e 0x16c01c8063055e) (w 0xbf4119810d08a2 0x15ec36d80030212 0x4c02b8053055e 0x41a01cc03d001a)) (q (w 0x1c2c40d87f5088e 0x1e5201ec2af0db6 0x16e37a87970242 0x17842f185b11b29) (w 0x1861bb86b90552 0xbaa031c0df0469 0x1eb4030c2a900c2 0x2d2c16a89c70d72))) (q (q (w 0x19e15780f90d7e 0x1a61138d710339 0x4f424482a902bd 0x1ac0348c5e80d7) (w 0x1bfc60986fd060e 0xc5c03180670dee 0xe409e803d00b6 0x4c15c800300ae)) (q (w 0xe602982af001a 0xe42ba81270f39 0xae436d800300a6 0x50c20b85d28073) (w 0x88a01eca6111f2 0xf409c81db01f6 0x3dc094403d8036 0x1dfc09e86af19ca))))))) (q (q (q (q (q (q (w 0x6c5a886ea80a7 0x20043fa844701a2 0x1b5400d85b280d3 0x30f400d8b2280d7) (w 0x432036c7970dbe 0xbf41198223011a 0x1e32038c12f023e 0x195401e406980d2)) (q (w 0x1df402984c90552 0x4f4034812f0efe 0x184600403d80e2 0x1e5461e82d505ba) (w 0xbc0724061825e 0x4cc1138139023a 0x1ac18b8c4f060e 0x1b41578a15014a))) (q (q (w 0xf41578061142a 0x18c038813d00d2 0x4c00180c300ae 0x14ba017c039001a) (w 0xabc18b830704aa 0x1e143ce87f91036 0xae4001802f0aea 0xd40c9402f8002)) (q (w 0x8404140358306 0x15d43a84035806a 0xab201cc003009e 0xaf4604863d006e) (w 0x14d40a986cf0e86 0x2afc04a879d0f6a 0x5c2ba8077086a 0xe404d81830572)))) (q (q (q (w 0xc009800d006a 0x1fe2006c02f000e 0xd436d800d0d1a 0x40018013005e) (w 0x1bcc69d80d6801b 0xb6a00bc0030eea 0x271c67e402f8006 0xbc20088fb1b1e)) (q (w 0x3436d8017055e 0x5e0068003011e 0x7a017c1b303dd 0x30a438c401f801a) (w 0x285436c81ad026e 0xde16e8c3c806b 0xd615780350d6a 0x6b409b8c290c79))) (q (q (w 0xe401b86c08073 0x33f401a8573019a 0xabc2008d8d1b1e 0x3436d8003003e) (w 0x363200fc0170186 0x7c15c8cfb0096 0x340098003002e 0x1b6c00683630002)) (q (w 0x4e16e8348801b 0x5e001801d0ee9 0x1c2437f848f03d1 0x7e0f486fe803b) (w 0x47c10181050255 0x122410e801f014a 0x17d200fc0290726 0x6c35886ef00de))))) (q (q (q (q (w 0x1e5424785d518f2 0xd605287a30f2e 0xde3f381790fe5 0x21b45a884d70dd1) (w 0xde09e8037088e 0xdc36f80b70629 0x8f461e8068806f 0x7401a80370036)) (q (w 0x2436d8017027a 0x7a00bc003001a 0x2436d801701d6 0x8a00bc003001a) (w 0xb1c07682110c02 0x1e1c00187750f16 0x1bcc18d877f0542 0x5200ec0030012))) (q (q (w 0x1e4200ac1fb035a 0xdc200fc79f04ce 0x142c03d82df187a 0x1b6c00b801d003e) (w 0x58a00bc00d0006 0x88c13080b90ab2 0x30a40d3401d8082 0x1c2200fc1f3026e)) (q (w 0x1bd43798005800a 0x8e001800d0012 0x28c08781f703ad 0x760e5801d00ba) (w 0xd628580ff0481 0x60c011801d0006 0x22b200bc00d002e 0xd5c0d68929026e)))) (q (q (q (w 0x4f200ec77f0db6 0x1e2c3bf801d095e 0x1b4a00ec00314de 0x169400e83251a82) (w 0x1dfc3c587750f1a 0x22c09e401d8006 0x8f201bc0430f4a 0x563d18037002a)) (q (w 0x5436a8ba70f49 0xc00687a30f2e 0x22a200ac023003a 0x24a412f882904ae) (w 0x175a01bc1ad03f6 0x17b41018393043a 0x9c12380371892 0x4dc61488a8806f))) (q (q (w 0xee403981ad03f6 0x66401b813d05be 0x8c00e8003001a 0x235c3364037802a) (w 0x6b40fd8137125e 0x18b201cc03b12aa 0x15e40158143058a 0x109420f84290fa2)) (q (w 0xbc34f8583082e 0x209c6568c3d12aa 0xdc40687ff0072 0x143c00e80150802) (w 0x5c2bd800d0db6 0x3fc56440158046 0x6540ab401d8f2e 0x348401080790376)))))) (q (q (q (q (q (w 0x7cc00e803100a2 0xbc0cd401d8306 0xc00a801d033e 0x560118017001a) (w 0x29b42d2852913e1 0x544b687bd0f82 0x56001800d0db6 0xb7c1a687a9096d)) (q (w 0x3fc6814017802a 0x240c16087d6803b 0x1e8c00a87970572 0x1e32011c003001a) (w 0x1dfc3bc820d0176 0xc6001878b14de 0xa42448ab70fe5 0x2a2a01bc5770fa2))) (q (q (w 0x160a01cc64115e6 0x734088403b84e2 0x4f461e82d70072 0x20343ff8827006e) (w 0x143c01880170e5e 0x15dc011800d0db6 0x100200ac0150572 0xc02a877f01fe)) (q (w 0x1bd407f8796802f 0xc612187e68047 0x3fc400889f0fcd 0xae40118011000a) (w 0x2400a86db002e 0x1ffa002c003001a 0xae4002870901fe 0x54001800d0012)))) (q (q (q (w 0x2601d8340800b 0x216a002c0050001 0x90200ac0ef18f6 0x3428584a90052) (w 0x1e5c5ca86bb000a 0x170c3bf82af0006 0x1dd41218794802f 0x35c37940238006)) (q (w 0x173201bc0030eea 0x8421e40398a72 0x86529888715b6 0xde0018055006d) (w 0x30ac51b82bf1025 0xff4357848910b6 0x1de437980f501f2 0x3400187750efe))) (q (q (w 0x104111403b800a 0x1df426484e4807b 0x1e92025c77f0f1a 0x33145cb404f80b6) (w 0x1fd2028c70b0fea 0x1f5400c405796e6 0x1fbc3f486fd0e3e 0x6618b813d0b86)) (q (w 0x1f9a02dc13d0486 0x15c02d86ff138e 0xabc09e85c3009e 0x108c2c1405b89f2) (w 0xfe425e813f0c9a 0x15601f805480bb 0xbc42f180390bc1 0x1abc1548015164a))))) (q (q (q (q (w 0x15a409e844702e2 0x143bb877f0efa 0xdac0b24015801a 0x14742ad40398ad2) (w 0x51c1e8821d03be 0x2c2ad406d8146 0x3192005c36f06d6 0x1ae464d806f8552)) (q (w 0x271c60984ba80e3 0x1440228071088e 0x2c0028003009e 0x322028c2af0ad6) (w 0xe1428d815513f2 0x3140d782370826 0x3940e080410556 0x43402880a50446))) (q (q (w 0x15640c382091122 0x4f400583c10aa6 0x15ac03680050072 0x14600a8003001a) (w 0x2e3a038c04500e1 0x34440040738552 0x1144e386a480eb 0x16c4038807300ea)) (q (w 0x22442ad810d07c6 0x2c02d804f030e 0xabc01c813d0ad6 0xc94687823e80b7) (w 0x10fc02081af018a 0x2940158223071a 0x1b4002805b0216 0xabc28580030ad6)))) (q (q (q (w 0x340288261002a 0x216c03781bc802b 0x2f0c02680590552 0x540c1803d0326) (w 0xc036805104c2 0x15ac0058005001a 0xae18d82ec802b 0xe5c147818b0e49)) (q (w 0x9041b888d511a6 0xac001850b05fe 0x7e0d6801e807b 0x69c10f820b02dd) (w 0xe3c62f810d011a 0x207453a40518466 0x4f40228085003e 0x4cc113822100a2))) (q (q (w 0xc5c50a8c4f060e 0x9041b888d5072e 0xabc01e850b05fe 0x3400280030056) (w 0x2e00a856b0016 0x12dc18d803f006d 0x234a01fc0150016 0x90446a819701fe)) (q (w 0xc00a800b007e 0x30643bf400b801a 0xc6b986fe802b 0x22cc08c8016807f) (w 0x1f9a00bc00d0052 0x1a8200cc7f50032 0x1ccc40888210506 0x4f40278019138e))))))))) (q (q (q (q (q (q (q (w 0xc285803f002e 0x170c00285cb001a 0x45400a82af0796 0x2b4c3ca40518016) (w 0x16e035879680b3 0x392037cd0f0ab5 0xc5c03785550a3a 0x12402c8a1500b6)) (q (w 0x4f403680690446 0x29408580bd08ee 0xc00a82af00a2 0x4541ba837f000a) (w 0x3400583cb04c2 0x348400d819e80a3 0x454028801b8326 0x1fd2005c00b0006))) (q (q (w 0x212023c7e9008e 0xc5c03e81cf0026 0x142c1208371072e 0x7c1d440518086) (w 0xdc450a8045010a 0x4f403f80470a16 0xac01e82af00a2 0x7e2e1800d0006)) (q (w 0xae00188d50bdd 0x1d44120819711a5 0xd4015c0110056 0x34001800b003e) (w 0xd623787868017 0x20843f7830b0e09 0xd428585710f3e 0x2201ec5c30006)))) (q (q (q (w 0x17542458c3d091a 0x358a004c4c9062e 0x2409e80bd0142 0x1e7c02488210fde) (w 0x142c2b88727100a 0xc329803d006a 0x1a0a01ac005001a 0xf600187510ae2)) (q (w 0xd401e801d0a15 0x1adc00ec00d0006 0x2a01ec5c3006b 0x205a005c5c3006a) (w 0x14c1548c2b10b6 0x2c328805f0902 0xcba01ac00d000a 0x15c03386ff1826))) (q (q (w 0x13c2bc8645039a 0x170c28780030a16 0x194424083f90af6 0x2c002805f027a) (w 0x11e01a82af001a 0x15e432281cd17e5 0x11c03480610a16 0x15ec2878003006a)) (q (w 0x4f4328848107f2 0x34005800500be 0x3400181510036 0x59a00dc0050016) (w 0x275c235816b017e 0x4340f28a370472 0xbf4328822d0466 0xdfc6ed89b2808f))))) (q (q (q (q (w 0xc941878533008e 0x11e00184c90c8e 0x11c09e803b0e79 0x3401b84f50266) (w 0xc3ba800b000a 0x1dfc264801b0ef2 0x88201bc77d0f1a 0x11c45681910aaa)) (q (w 0x1dfc2648647064a 0xee00187750f1a 0x19bc01784890471 0x1df401b803b00a6) (w 0x2c328877f0f1a 0xbe00d800d000a 0x1e543c883f304b5 0xc37a87970f4a))) (q (q (w 0x8e411289b2806f 0x86415a403b8a66 0x1b2401d84890552 0x331427a8b95123a) (w 0x1c2c40087d30fea 0x3400586510b86 0x142c01b802f055e 0xff2023c0050036)) (q (w 0x1224254813d0faa 0x1afc36e86b90076 0x1bf43f387c50612 0x13241974049855e) (w 0x1444e386fe80a3 0x142c01b80470092 0x6c002800d0016 0x221a01bc02f055e)))) (q (q (q (w 0x19bc2a4848903ca 0x1e9402187950e7a 0x5d42eb40478f2e 0x79424f82390906) (w 0x86405586a08093 0x194402484890466 0x90c39e40499002 0x1fd40248053827a)) (q (w 0x6c01b8047005e 0xc00680050016 0xa5408c82388093 0x273c5d84059804e) (w 0x4b40d683ef00b7 0x155435c8a530042 0x4f439e80450a92 0x144261891d00b2))) (q (q (w 0x8e2028c533065e 0x1aea02cc1cf0952 0x14c18b80590026 0x11c02480510fce) (w 0x34001802f006e 0x4e00d80050016 0x62410c82a90075 0xbe32881931786)) (q (w 0xfbc690805b033d 0x1e40968adb184e 0x15242aa8a530042 0x60c003873d005e) (w 0x14cc001801b0026 0x4e002800d0016 0x30ac42d82f104b9 0x1e5200dc6510552)))))) (q (q (q (q (q (w 0x22010c7970b66 0x1ae435d86bd0d4e 0x6c03a8021008a 0x17c2408035027a) (w 0x1400586510006 0x8aa004c013001a 0xc3d287d30aee 0x8600480130b86)) (q (w 0x842d482e30049 0x1400680030012 0x26009800b0b86 0x2540fa803314a5) (w 0x2f0c6908c0d086a 0x14cc32884810036 0x23bc3444021800e 0x1dfc69381ab0036))) (q (q (w 0x3fc63b401b8006 0x6c018850b0aee 0x44010873d0046 0x2c0098009000e) (w 0x1e002800d0006 0xf2c004c017007d 0x342b48043022a 0x2e001878f000a)) (q (w 0x4f40278a1500d5 0x1e943ca82af0016 0x2e00187750f2e 0x12c246848b00b9) (w 0x1bcc09e84470baa 0x40c08a81c10072 0x1e343be80150992 0x343c087870efe)))) (q (q (q (w 0x4e00380a9000a 0x29402684090011 0xe4c05e80390ce6 0x7e2004c005001a) (w 0x2ee432084bd091a 0x1c2c22381cd0282 0x170c40887f500ae 0x271c00c4015855e)) (q (w 0x74c6b94017855e 0x1c2878015002e 0x170c0058401027a 0xc00680090026) (w 0x200400b86fe802b 0x2c2e18401002a 0x70200ac0090026 0x4f400a8069186a))) (q (q (w 0x2a400580130012 0x1dfa004c01d000e 0x240c6841705f2 0x2e003800d000a) (w 0x8c54582430fe9 0x2cc137813d0016 0x242b3827300be 0x26003800d000a)) (q (w 0x2e004803d003d 0x12a409e834d0045 0x16d461b82d505f6 0x9bc14d85851366) (w 0x6342b382730166 0xc004800b0a66 0x7840f3800d000a 0xc02a4009800e))))) (q (q (q (q (w 0x964026823e8017 0x142a009c0a90326 0x4e009801581fe 0x13407c83510111) (w 0xc0c982590dfe 0x4600580a90022 0x88402081f30255 0x285436f8011117a)) (q (w 0x4c3d888010fce 0xc054800b055e 0x60c00385c3001a 0x67a005c3f90012) (w 0x9242598d2118da 0x25e456d8383086a 0x94c00e818d04e6 0x3400280030016))) (q (q (w 0x2e0048183000e 0xc01580150bfd 0x2c00485c3001a 0x26cc0918c368023) (w 0x67c2c2816d0b6a 0xa6c12484b31a42 0x634139897915b6 0x2c00886510a66)) (q (w 0x1c0f380090306 0x400680050006 0x1d8a003c00f000b 0xa409e87731872) (w 0x1d943b880098e6e 0x3214003400b800a 0x6e43a440078002 0x1d9439b80290ec6)))) (q (q (q (w 0xc3ac87570eda 0x1d3a003c007000a 0x2006c0050006 0x1e0028065000e) (w 0x1dcc18b8b9d0ec5 0xc3ac87570de2 0x3e00080050eca 0x1d643ab83171465)) (q (w 0x4626480050006 0x4462f81d503f9 0x1cdc05280070992 0xc3ac8757062e) (w 0x1d8c0318765000a 0x1400780010ee6 0x39c003400f800e 0x143ab80030eb2))) (q (q (w 0x1e007800b001e 0x1a005c02d0ec5 0x1d32003c00500ca 0x1c002876b0aea) (w 0x1d9400287710012 0x2c0028065000a 0x143ab80030eb2 0x143b280050ee6)) (q (w 0x35a003c00500ca 0xc3ac86f10496 0x1d62004c007000a 0x86a001c0050006) (w 0x143b9800d004e 0x92c3a48009000e 0x1d92004c007000a 0x1940008009000a))))))) (q (q (w 0x140324009800a 0x1c00281be8017 0x360028756800f 0x1400680e70005) (w 0x2f2469240098012 0x1d5c3b287630ee6 0x10c2001c003000a 0x1c001800b0012)) (w 0x4001800b0012 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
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
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1964 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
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
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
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
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h91 h95 h112 h117 h125 h128 h143
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u126 := (R u127 (R u125 (R u117 Z3152 117) 125) 127)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u109 := (R u127 (R u125 (R u117 Z3164 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2396177 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4140 u112 112) u126 126),(R u1 Z8 1),(R u1 Z8 1)⟩,(R Z967 u91 91),(R Z1979 u167 167),(R u63 Z3245 63)⟩,⟨Z309,Z1200,(R Z2218 u111 111),Z3897⟩,⟨Z545,(R Z1444 u91 91),(R u34 (R u18 Z2557 18) 34),Z3974⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 Z1740 98),Z2869,(R Z4057 u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4164 u126 126),(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1011 82),Z2021,Z3328⟩,⟨Z344,Z1227,Z2252,(R Z3917 u126 126)⟩,⟨Z605,Z1514,(R (R Z2642 u119 119) u123 123),(R Z3998 u109 109)⟩,⟨Z792,Z1799,(R (R Z2938 u61 61) u185 185),(R Z4076 u121 121)⟩⟩,⟨⟨(R Z191 u66 66),(R u82 Z1107 82),Z2064,Z3633⟩,⟨Z395,(R u82 Z1331 82),(R (R Z2302 u61 61) u173 173),Z3934⟩,⟨Z634,(R u63 Z1573 63),Z2692,Z4022⟩,⟨(R Z825 u112 112),Z1852,(R u63 Z3030 63),(R Z4102 u126 126)⟩⟩,⟨⟨Z262,Z1161,(R u98 Z2151 98),Z3773⟩,⟨(R u65 Z450 65),Z1402,(R u63 Z2390 63),Z3954⟩,⟨Z717,(R u34 (R u1 Z1663 1) 34),Z2768,(R Z4039 u91 91)⟩,⟨(R u82 Z906 82),(R u34 Z1924 34),(R (R Z3120 u123 123) u128 128),(R Z4121 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4147 u121 121),(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z972 18),Z1988,(R u63 Z3266 63)⟩,⟨Z329,Z1212,Z2223,(R Z3902 u93 93)⟩,⟨(R Z559 u91 91),(R (R Z1470 u61 61) u157 157),(R u98 (R u82 Z2583 82) 98),Z3979⟩,⟨Z780,Z1770,Z2897,(R (R Z4062 u93 93) u121 121)⟩⟩,⟨⟨(R u65 Z125 65),Z1025,Z2029,Z3488⟩,⟨Z349,Z1231,Z2259,Z3921⟩,⟨Z612,Z1540,Z2647,Z4010⟩,⟨Z796,(R u34 Z1815 34),Z2971,Z4082⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1114 82),Z2088,Z3641⟩,⟨Z401,Z1347,Z2332,(R Z3939 u126 126)⟩,⟨(R (R Z668 u93 93) u109 109),(R Z1629 u160 160),(R u125 (R u117 Z2731 117) 125),Z4026⟩,⟨(R u18 (R u1 Z836 1) 18),(R Z1877 u53 53),(R u63 Z3037 63),Z4107⟩⟩,⟨⟨Z281,(R (R Z1179 u95 95) u119 119),(R u98 Z2160 98),Z3816⟩,⟨Z491,Z1412,(R u63 Z2398 63),Z3959⟩,⟨Z721,(R u98 (R u65 Z1689 65) 98),Z2795,(R Z4043 u91 91)⟩,⟨(R u82 Z912 82),(R u98 Z1938 98),(R (R Z3198 u61 61) u190 190),(R Z4125 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4151 u126 126),(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z997 82),(R (R Z2008 u111 111) u119 119),(R u63 Z3270 63)⟩,⟨Z333,Z1216,Z2230,Z3907⟩,⟨(R Z588 u140 140),Z1501,Z2595,(R Z3985 u93 93)⟩,⟨Z784,Z1781,(R (R Z2907 u119 119) u128 128),Z4067⟩⟩,⟨⟨(R u65 Z129 65),(R u117 Z1065 117),Z2043,Z3496⟩,⟨Z380,Z1260,(R Z2272 u112 112),Z3925⟩,⟨Z617,(R u63 Z1560 63),Z2670,Z4014⟩,⟨Z806,(R u98 Z1829 98),Z3007,(R Z4086 u112 112)⟩⟩,⟨⟨(R u65 Z226 65),Z1126,Z2117,Z3665⟩,⟨Z406,(R Z1366 u155 155),Z2343,(R Z3944 u91 91)⟩,⟨Z674,Z1646,(R u125 (R u117 Z2735 117) 125),(R Z4031 u121 121)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u117 Z1894 117),(R Z3093 u188 188),Z4112⟩⟩,⟨⟨Z293,Z1184,(R Z2191 u171 171),Z3823⟩,⟨Z512,Z1436,(R Z2456 u176 176),(R Z3964 u91 91)⟩,⟨Z725,(R u34 (R Z1729 u2 2) 34),(R u63 Z2815 63),(R Z4048 u91 91)⟩,⟨Z922,(R u98 Z1948 98),(R u63 Z3233 63),(R (R Z4130 u109 109) u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4156,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1007 82),Z2013,(R u63 Z3274 63)⟩,⟨Z340,Z1223,Z2240,Z3912⟩,⟨Z595,Z1507,Z2624,Z3994⟩,⟨Z788,Z1792,Z2922,Z4071⟩⟩,⟨⟨Z175,(R u18 Z1083 18),Z2056,Z3525⟩,⟨Z386,(R u18 Z1306 18),Z2285,(R Z3930 u109 109)⟩,⟨Z628,(R u63 Z1568 63),Z2681,(R Z4018 u93 93)⟩,⟨Z814,(R u98 Z1839 98),(R u63 Z3023 63),(R Z4097 u121 121)⟩⟩,⟨⟨(R u65 Z233 65),Z1142,(R u34 Z2131 34),Z3756⟩,⟨(R u65 Z441 65),Z1398,(R (R (R Z2378 u109 109) u112 112) u126 126),Z3949⟩,⟨Z702,(R (R Z1655 u95 95) u128 128),(R u125 (R u117 Z2746 117) 125),(R Z4035 u91 91)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1910 34),Z3112,Z4116⟩⟩,⟨⟨Z300,Z1192,Z2200,Z3866⟩,⟨Z531,Z1440,Z2488,Z3969⟩,⟨(R Z772 u111 111),(R u98 Z1735 98),(R Z2829 u53 53),(R Z4053 u93 93)⟩,⟨Z949,Z1958,(R u63 Z3241 63),(R Z4135 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4142,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z969 u91 91),(R Z1982 u167 167),(R u63 Z3246 63)⟩,⟨Z310,Z1202,(R (R Z2219 u111 111) u123 123),Z3899⟩,⟨Z547,(R Z1445 u91 91),(R u34 (R u18 Z2560 18) 34),Z3975⟩,⟨Z777,(R u98 (R Z1745 u66 66) 98),(R Z2880 u184 184),(R Z4058 u93 93)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4165 u121 121),(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1012 82),Z2025,Z3380⟩,⟨Z345,Z1228,Z2253,Z3918⟩,⟨Z607,Z1515,(R Z2643 u119 119),(R Z4000 u112 112)⟩,⟨Z793,(R u34 Z1800 34),Z2965,Z4077⟩⟩,⟨⟨(R Z193 u66 66),(R u82 Z1108 82),Z2067,Z3635⟩,⟨Z396,(R u82 Z1332 82),Z2329,Z3936⟩,⟨Z645,Z1606,Z2696,Z4023⟩,⟨(R Z828 u112 112),Z1854,(R u63 Z3031 63),Z4103⟩⟩,⟨⟨(R Z270 u2 2),Z1167,(R u98 Z2152 98),Z3774⟩,⟨Z459,Z1403,(R u63 Z2392 63),Z3955⟩,⟨Z718,(R u34 (R u1 Z1666 1) 34),(R Z2776 u53 53),(R (R Z4040 u91 91) u109 109)⟩,⟨(R u82 Z907 82),(R u98 Z1932 98),(R (R Z3122 u123 123) u128 128),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4148 u121 121),(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),Z1991,(R u63 Z3267 63)⟩,⟨Z330,Z1213,Z2224,Z3903⟩,⟨(R Z562 u91 91),(R (R Z1471 u61 61) u157 157),(R u98 (R u82 Z2586 82) 98),(R Z3980 u126 126)⟩,⟨Z781,Z1777,Z2901,(R Z4063 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1046 u53 53),Z2031,Z3489⟩,⟨Z353,Z1234,Z2265,Z3922⟩,⟨Z613,(R (R Z1548 u93 93) u126 126),Z2652,(R Z4011 u121 121)⟩,⟨Z797,(R u98 Z1826 98),Z2972,(R Z4083 u109 109)⟩⟩,⟨⟨(R u1 Z213 1),(R u82 Z1115 82),Z2094,Z3644⟩,⟨Z403,Z1350,Z2333,Z3940⟩,⟨(R (R Z669 u93 93) u109 109),(R Z1630 u160 160),(R u117 Z2732 117),Z4027⟩,⟨(R u18 (R u1 Z838 1) 18),(R u117 Z1881 117),Z3071,Z4108⟩⟩,⟨⟨Z282,(R (R Z1180 u95 95) u119 119),(R u98 Z2163 98),Z3817⟩,⟨Z497,Z1413,(R u63 Z2399 63),(R Z3960 u126 126)⟩,⟨Z722,(R u98 (R u65 Z1692 65) 98),(R Z2805 u126 126),(R Z4044 u91 91)⟩,⟨(R u82 Z914 82),(R u98 Z1942 98),(R (R Z3199 u61 61) u190 190),(R Z4126 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4152 u126 126),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z998 82),(R (R Z2009 u111 111) u119 119),(R u63 Z3271 63)⟩,⟨Z334,Z1217,Z2233,(R Z3908 u109 109)⟩,⟨(R Z590 u140 140),Z1502,Z2606,(R Z3986 u93 93)⟩,⟨Z785,Z1789,(R (R Z2909 u119 119) u128 128),Z4068⟩⟩,⟨⟨(R u65 Z130 65),(R Z1070 u93 93),Z2044,Z3498⟩,⟨Z382,(R (R (R Z1287 u91 91) u93 93) u121 121),(R Z2274 u112 112),Z3927⟩,⟨Z618,(R u63 Z1562 63),Z2678,(R Z4015 u126 126)⟩,⟨Z808,(R u98 Z1836 98),(R (R Z3012 u121 121) u126 126),Z4090⟩⟩,⟨⟨(R u65 Z227 65),Z1129,(R u34 Z2119 34),Z3670⟩,⟨(R u1 Z414 1),(R Z1367 u155 155),Z2345,(R Z3945 u93 93)⟩,⟨Z675,Z1649,(R u125 (R u117 Z2743 117) 125),Z4032⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1900 u109 109),(R Z3094 u188 188),(R Z4113 u126 126)⟩⟩,⟨⟨(R Z294 u66 66),Z1187,(R Z2193 u171 171),Z3848⟩,⟨Z518,Z1437,(R Z2458 u176 176),(R Z3965 u93 93)⟩,⟨Z751,(R u98 Z1730 98),(R u63 Z2823 63),(R (R Z4049 u91 91) u126 126)⟩,⟨Z934,(R u98 Z1949 98),(R u63 Z3234 63),(R Z4131 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z4157 u126 126),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u82 Z1008 82),Z2016,Z3317⟩,⟨Z341,Z1224,Z2241,Z3914⟩,⟨Z599,Z1509,Z2630,Z3995⟩,⟨Z789,Z1794,(R (R Z2933 u61 61) u185 185),Z4072⟩⟩,⟨⟨Z184,(R u18 Z1087 18),(R Z2058 u112 112),Z3553⟩,⟨Z389,(R u82 Z1325 82),(R (R Z2297 u61 61) u173 173),(R Z3931 u112 112)⟩,⟨Z630,(R u63 Z1569 63),Z2682,Z4019⟩,⟨Z815,(R u98 Z1840 98),(R u63 Z3024 63),(R Z4098 u121 121)⟩⟩,⟨⟨(R u65 Z237 65),(R Z1151 u151 151),(R u34 Z2137 34),Z3765⟩,⟨(R u65 Z443 65),Z1399,(R (R (R Z2379 u109 109) u112 112) u126 126),Z3950⟩,⟨Z703,(R (R Z1656 u95 95) u128 128),(R (R u117 Z2749 117) u119 119),(R Z4036 u91 91)⟩,⟨(R u82 Z901 82),(R u34 Z1911 34),Z3117,Z4117⟩⟩,⟨⟨Z303,Z1197,Z2205,Z3868⟩,⟨Z539,(R Z1441 u91 91),(R Z2511 u53 53),Z3970⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 Z1736 98),Z2859,(R Z4054 u93 93)⟩,⟨Z950,Z1961,(R u63 Z3242 63),(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4145,(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,(R Z1983 u167 167),(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z320,Z1210,(R (R Z2221 u111 111) u123 123),Z3900⟩,⟨Z551,Z1453,(R u34 (R u18 Z2561 18) 34),Z3977⟩,⟨Z778,Z1746,(R Z2881 u184 184),(R Z4059 u93 93)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4166 u121 121) u126 126),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1021,Z2026,Z3412⟩,⟨Z346,Z1229,Z2257,Z3919⟩,⟨Z609,Z1516,(R (R Z2645 u119 119) u123 123),Z4006⟩,⟨Z794,(R u34 Z1801 34),Z2966,(R Z4078 u126 126)⟩⟩,⟨⟨(R u1 Z200 1),(R u82 Z1109 82),Z2070,Z3637⟩,⟨Z399,Z1337,Z2330,(R Z3937 u121 121)⟩,⟨Z646,Z1617,Z2697,(R Z4024 u109 109)⟩,⟨(R Z829 u112 112),Z1867,(R u63 Z3035 63),(R Z4104 u109 109)⟩⟩,⟨⟨(R Z272 u2 2),(R Z1176 u95 95),(R u98 Z2154 98),Z3794⟩,⟨(R Z484 u2 2),Z1404,(R u63 Z2394 63),Z3957⟩,⟨Z719,(R u34 (R u1 Z1668 1) 34),(R u117 Z2782 117),(R (R Z4041 u91 91) u112 112)⟩,⟨(R u82 Z909 82),(R u98 Z1936 98),(R Z3123 u128 128),(R Z4123 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4149,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z983 18),Z1997,(R u63 Z3268 63)⟩,⟨Z331,Z1214,Z2228,Z3905⟩,⟨(R Z564 u91 91),(R (R Z1473 u61 61) u157 157),(R u98 (R u82 Z2587 82) 98),Z3982⟩,⟨Z782,Z1778,Z2904,(R (R Z4064 u93 93) u126 126)⟩⟩,⟨⟨(R u65 Z127 65),Z1052,Z2040,Z3491⟩,⟨(R Z375 u136 136),Z1235,Z2269,(R Z3923 u91 91)⟩,⟨Z614,(R (R Z1551 u93 93) u126 126),Z2655,(R Z4012 u121 121)⟩,⟨Z804,(R u98 Z1827 98),Z2989,(R Z4084 u109 109)⟩⟩,⟨⟨(R u65 Z221 65),(R u82 Z1119 82),(R (R Z2115 u109 109) u121 121),Z3661⟩,⟨Z404,(R Z1363 u155 155),Z2339,Z3942⟩,⟨(R (R Z670 u93 93) u109 109),(R Z1631 u160 160),(R u117 Z2733 117),Z4028⟩,⟨(R u18 (R u1 Z840 1) 18),Z1882,Z3091,Z4110⟩⟩,⟨⟨Z287,(R (R Z1181 u95 95) u119 119),Z2170,Z3820⟩,⟨Z498,Z1432,(R u63 Z2402 63),Z3962⟩,⟨Z723,(R u98 (R u65 Z1694 65) 98),(R u63 Z2811 63),(R Z4046 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1943 98),(R (R Z3200 u61 61) u190 190),(R Z4127 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4154,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z999 82),(R (R Z2010 u111 111) u119 119),(R u63 Z3272 63)⟩,⟨Z335,Z1218,Z2235,(R Z3909 u112 112)⟩,⟨Z593,Z1503,(R Z2619 u179 179),Z3988⟩,⟨Z786,Z1790,(R (R Z2910 u119 119) u128 128),(R Z4069 u109 109)⟩⟩,⟨⟨Z139,(R u18 Z1077 18),Z2047,Z3505⟩,⟨Z383,(R u18 Z1297 18),(R Z2275 u112 112),Z3928⟩,⟨Z621,(R u63 Z1563 63),Z2679,(R Z4016 u126 126)⟩,⟨Z809,(R u98 Z1837 98),(R (R Z3016 u121 121) u126 126),Z4092⟩⟩,⟨⟨(R u65 Z231 65),Z1133,(R u34 Z2125 34),Z3697⟩,⟨(R u65 Z434 65),Z1394,(R (R (R Z2376 u109 109) u112 112) u126 126),Z3946⟩,⟨(R Z694 u142 142),(R Z1653 u95 95),(R u125 (R u117 Z2744 117) 125),(R Z4033 u126 126)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1905,(R Z3096 u188 188),(R Z4114 u109 109)⟩⟩,⟨⟨(R Z296 u66 66),Z1190,(R Z2195 u171 171),Z3849⟩,⟨Z519,Z1438,(R Z2459 u176 176),Z3966⟩,⟨Z755,(R u98 Z1731 98),(R u63 Z2824 63),(R Z4050 u93 93)⟩,⟨Z935,(R u98 Z1950 98),(R u63 Z3235 63),(R (R Z4132 u109 109) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4162 u121 121),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1009 82),Z2019,Z3318⟩,⟨Z342,Z1225,Z2242,(R Z3915 u121 121)⟩,⟨Z600,Z1510,Z2636,Z3996⟩,⟨Z790,Z1795,(R (R Z2934 u61 61) u185 185),Z4073⟩⟩,⟨⟨Z185,(R u18 Z1094 18),(R Z2059 u112 112),Z3613⟩,⟨Z391,(R u82 Z1328 82),(R (R Z2299 u61 61) u173 173),Z3932⟩,⟨Z632,(R u63 Z1571 63),Z2690,Z4020⟩,⟨Z817,(R u98 Z1841 98),(R u63 Z3025 63),Z4100⟩⟩,⟨⟨(R u65 Z238 65),(R Z1154 u151 151),(R u98 Z2145 98),Z3767⟩,⟨(R u65 Z447 65),Z1400,(R u63 Z2385 63),(R Z3951 u109 109)⟩,⟨Z705,(R (R Z1657 u95 95) u128 128),Z2753,(R Z4037 u91 91)⟩,⟨(R u82 Z902 82),(R u34 Z1916 34),(R (R Z3118 u123 123) u128 128),Z4118⟩⟩,⟨⟨Z306,Z1198,Z2211,Z3895⟩,⟨Z542,(R Z1442 u91 91),(R Z2538 u121 121),(R Z3971 u109 109)⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 Z1737 98),Z2862,(R (R Z4055 u93 93) u109 109)⟩,⟨Z962,Z1964,(R u63 Z3243 63),(R (R Z4138 u112 112) u121 121)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4146,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z971 18),Z1985,(R u63 Z3265 63)⟩,⟨Z328,Z1211,(R (R Z2222 u111 111) u123 123),(R Z3901 u91 91)⟩,⟨Z556,(R (R Z1469 u61 61) u157 157),(R u98 (R u82 Z2577 82) 98),(R Z3978 u121 121)⟩,⟨Z779,Z1763,(R Z2884 u184 184),(R Z4061 u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4167 u126 126),(R u65 Z118 65),(R u65 Z118 65)⟩,Z1023,Z2028,Z3417⟩,⟨Z347,Z1230,Z2258,Z3920⟩,⟨Z611,Z1538,(R (R Z2646 u119 119) u123 123),Z4009⟩,⟨Z795,(R u34 Z1810 34),Z2968,Z4080⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1113 82),Z2076,Z3639⟩,⟨Z400,Z1345,Z2331,Z3938⟩,⟨(R (R Z667 u93 93) u109 109),(R Z1628 u160 160),Z2699,(R Z4025 u112 112)⟩,⟨(R u18 (R u1 Z833 1) 18),(R Z1875 u53 53),(R u63 Z3036 63),(R Z4105 u112 112)⟩⟩,⟨⟨Z275,(R (R Z1177 u95 95) u119 119),(R u98 Z2157 98),Z3813⟩,⟨Z486,Z1407,(R u63 Z2396 63),(R Z3958 u121 121)⟩,⟨Z720,(R u34 (R u1 Z1669 1) 34),(R u117 Z2783 117),(R Z4042 u91 91)⟩,⟨(R u82 Z910 82),(R u98 Z1937 98),Z3196,(R (R Z4124 u109 109) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4150,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R (R Z2005 u111 111) u119 119),(R u63 Z3269 63)⟩,⟨Z332,Z1215,Z2229,Z3906⟩,⟨Z565,Z1500,Z2594,(R Z3984 u91 91)⟩,⟨Z783,Z1780,(R (R Z2906 u119 119) u128 128),Z4066⟩⟩,⟨⟨(R u65 Z128 65),(R u117 Z1053 117),Z2041,Z3495⟩,⟨(R Z378 u136 136),Z1248,(R Z2271 u112 112),(R Z3924 u93 93)⟩,⟨Z616,(R u63 Z1557 63),Z2656,Z4013⟩,⟨Z805,(R u98 Z1828 98),Z2991,(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1120 82),(R (R Z2116 u109 109) u121 121),Z3663⟩,⟨Z405,(R Z1364 u155 155),Z2341,Z3943⟩,⟨Z671,Z1643,(R u125 (R u117 Z2734 117) 125),Z4030⟩,⟨(R u82 (R u65 Z859 65) 82),(R u117 Z1888 117),(R Z3092 u188 188),(R Z4111 u121 121)⟩⟩,⟨⟨Z288,Z1182,Z2173,Z3821⟩,⟨(R Z509 u66 66),Z1433,Z2446,Z3963⟩,⟨Z724,(R u98 (R u65 Z1695 65) 98),(R u63 Z2814 63),(R (R Z4047 u91 91) u121 121)⟩,⟨Z917,(R u98 Z1944 98),(R (R Z3201 u61 61) u190 190),(R Z4129 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4155 u121 121),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1000 82),Z2011,(R u63 Z3273 63)⟩,⟨Z336,Z1222,Z2236,Z3911⟩,⟨Z594,Z1504,Z2623,Z3992⟩,⟨Z787,Z1791,(R Z2911 u128 128),(R Z4070 u112 112)⟩⟩,⟨⟨Z172,(R u18 Z1082 18),Z2053,Z3521⟩,⟨Z385,(R u18 Z1299 18),Z2283,Z3929⟩,⟨Z622,(R u63 Z1566 63),Z2680,(R Z4017 u91 91)⟩,⟨Z811,(R u98 Z1838 98),(R u63 Z3019 63),Z4096⟩⟩,⟨⟨(R u65 Z232 65),Z1136,(R u34 Z2128 34),Z3726⟩,⟨(R u65 Z437 65),Z1395,(R (R Z2377 u109 109) u112 112),Z3948⟩,⟨(R Z695 u142 142),(R (R Z1654 u95 95) u128 128),(R u117 Z2745 117),(R (R Z4034 u91 91) u93 93)⟩,⟨(R u18 Z894 18),(R u34 Z1906 34),Z3111,(R Z4115 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),Z1191,(R Z2196 u171 171),Z3854⟩,⟨Z522,Z1439,(R Z2460 u176 176),Z3968⟩,⟨(R Z771 u95 95),(R u98 Z1732 98),(R u63 Z2826 63),(R Z4052 u93 93)⟩,⟨Z940,Z1955,(R u63 Z3236 63),(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4163,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1010 82),Z2020,Z3327⟩,⟨Z343,Z1226,Z2247,Z3916⟩,⟨Z601,Z1513,(R (R Z2641 u119 119) u123 123),(R Z3997 u109 109)⟩,⟨Z791,Z1796,(R (R Z2935 u61 61) u185 185),Z4075⟩⟩,⟨⟨(R Z190 u66 66),(R u82 Z1103 82),(R Z2063 u112 112),Z3632⟩,⟨Z394,(R u82 Z1329 82),(R (R Z2300 u61 61) u173 173),Z3933⟩,⟨Z633,(R u63 Z1572 63),Z2691,Z4021⟩,⟨Z820,Z1850,(R u63 Z3029 63),(R Z4101 u126 126)⟩⟩,⟨⟨(R u65 Z239 65),Z1158,(R u98 Z2148 98),Z3769⟩,⟨(R u65 Z449 65),Z1401,(R u63 Z2388 63),(R Z3952 u112 112)⟩,⟨Z714,(R Z1658 u128 128),Z2767,(R Z4038 u91 91)⟩,⟨(R u82 Z903 82),(R u34 Z1917 34),(R (R Z3119 u123 123) u128 128),Z4120⟩⟩,⟨⟨Z307,Z1199,(R (R Z2217 u111 111) u123 123),Z3896⟩,⟨Z543,(R Z1443 u91 91),(R u34 (R u18 Z2551 18) 34),(R Z3972 u112 112)⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 Z1739 98),Z2863,(R (R Z4056 u93 93) u112 112)⟩,⟨(R Z964 u91 91),Z1970,(R u63 Z3244 63),(R Z4139 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
