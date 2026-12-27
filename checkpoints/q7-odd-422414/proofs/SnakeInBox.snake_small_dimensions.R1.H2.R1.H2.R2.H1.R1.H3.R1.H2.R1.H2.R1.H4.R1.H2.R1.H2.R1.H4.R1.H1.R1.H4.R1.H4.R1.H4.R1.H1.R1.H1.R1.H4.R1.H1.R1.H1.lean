import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s2573631 : Store4 := (node (node (node (node (node (lf 90119) (lf 3825606697) (lf 128656552321162) (lf 139104664395965)) (node (lf 96217938927759) (lf 96768768655502) (lf 14564368533) (lf 3350935)) (node (lf 32437673631771) (lf 12685058197) (lf 139103053717661) (lf 3187075)) (node (lf 10671571086) (lf 103916399665309) (lf 68727060930605) (lf 1523770))) (node (node (lf 13355835527) (lf 58827026571307) (lf 183623811153990) (lf 3482023)) (node (lf 7674638256168252850312) (lf 106114751783081) (lf 53332287348809) (lf 3408207)) (node (lf 102814874558611) (lf 12349530278) (lf 15101304993) (lf 123154966773776)) (node (lf 53328528777233) (lf 1441187618913452064) (lf 1657386792527724592) (lf 131956025983066))) (node (node (lf 9597722763) (lf 1053937981860438154) (lf 123709085524113) (lf 3359007)) (node (lf 945853788618653843) (lf 1466419) (lf 1558296054712647706) (lf 3375457)) (node (lf 8043618171440365453450) (lf 864792845495992472) (lf 127558852821190) (lf 86871887822876)) (node (lf 88521223381137) (lf 1630279) (lf 134156727894194) (lf 88521223381137))) (node (node (lf 95118293082253) (lf 11879686285) (lf 133605092909203) (lf 3309867)) (node (lf 1253401) (lf 1089973376620322962) (lf 68725987057749) (lf 3539307)) (node (lf 6936696433977169445004) (lf 102816283967642) (lf 59930564976683) (lf 128653464518686)) (node (lf 12081004712) (lf 15638012103) (lf 942135) (lf 12081004712)))) (node (node (node (lf 1204359) (lf 11879653543) (lf 7315529805) (lf 2072769)) (node (lf 783705509597364358) (lf 35737416622121) (lf 1761367) (lf 3506497)) (node (lf 50029859659795) (lf 1499191) (lf 9298167940976811344028) (lf 3416479)) (node (lf 35736342749213) (lf 139100906021021) (lf 132507057873069) (lf 128655746220096))) (node (node (lf 92918464454791) (lf 10994736881380184383498) (lf 1712209) (lf 3244301)) (node (lf 5570207763) (lf 132504104607919) (lf 12691760790363645214744) (lf 3162451)) (node (lf 120409073885339) (lf 35737953558553) (lf 194621209362531) (lf 1179664)) (node (lf 53330676293657) (lf 12953559225) (lf 16175145169) (lf 131956428636256))) (node (node (lf 10403045515) (lf 4094009387) (lf 1008921229187940496) (lf 3522847)) (node (lf 99516339658901) (lf 100617462112403) (lf 121510733439131) (lf 3514795)) (node (lf 85837127663781805736280076) (lf 33539064422427) (lf 127008761233574) (lf 119857237147676)) (node (lf 123705863938193) (lf 127007083520135) (lf 2007157) (lf 123705863938193))) (node (node (lf 1171471) (lf 15906218125) (lf 1089990970819895442) (lf 3506479)) (node (lf 119309428007061) (lf 7852171315) (lf 123709890978005) (lf 3375473)) (node (lf 8117414155484147122316) (lf 35738222026781) (lf 1630362445917274154) (lf 105564793733166)) (node (lf 127005338443943) (lf 14027399305) (lf 1684408939645157430) (lf 127005338443943)))) (node (node (node (lf 2617368583) (lf 12416589993) (lf 14832738507) (lf 138554573062336)) (node (lf 79724190736521) (lf 62125695688721) (lf 5839151127) (lf 3195205)) (node (lf 50031738707987) (lf 3691405351) (lf 1843297) (lf 83572547584016)) (node (lf 53328528793625) (lf 139100905906333) (lf 132507057627309) (lf 119861129461846))) (node (node (lf 110511187435657) (lf 102815948431499) (lf 7583965257) (lf 3211543)) (node (lf 5570256915) (lf 132503030833297) (lf 123709622509721) (lf 3293529)) (node (lf 120407194820747) (lf 106115288719541) (lf 16242262243) (lf 102264782405656)) (node (lf 106113677910173) (lf 12953526433) (lf 7852679251) (lf 131957099724906))) (node (node (lf 13624369291) (lf 7315267629) (lf 1728595) (lf 3260709)) (node (lf 17044108140563) (lf 133602810945683) (lf 120410617757850) (lf 3178857)) (node (lf 121506572230805) (lf 1414162721943142426) (lf 1621353597059530792) (lf 131951865233436)) (node (lf 8265006124671624773776) (lf 1646665) (lf 139104664576213) (lf 8265006124671624773776))) (node (node (lf 3154255887) (lf 1360113478899417102) (lf 5973385237) (lf 3326259)) (node (lf 972865490711117960) (lf 7852236853) (lf 139103053766869) (lf 3539313)) (node (lf 1288047087694594070) (lf 68723570860061) (lf 129758144512202) (lf 128655075131446)) (node (lf 127005875364007) (lf 8560262142083443769480) (lf 1711436585662906428) (lf 127005875364007)))) (node (node (node (lf 9597689991) (lf 15637881001) (lf 15906513101) (lf 3227907)) (node (lf 6493974569610265067656) (lf 62126769446929) (lf 14497276102) (lf 3342661)) (node (lf 87421711769747) (lf 101167352135846) (lf 1585320401323032608) (lf 102264245534736)) (node (lf 18143888220177) (lf 9298010295745849426076) (lf 1135039063399170220) (lf 138552827412566))) (node (node (lf 1006739467) (lf 129205167055019) (lf 62128917192777) (lf 3375389)) (node (lf 14161191059) (lf 132504104607889) (lf 1008925627905638600) (lf 3490139)) (node (lf 6862900449933387776138) (lf 101717107875993) (lf 6912794663) (lf 128653061865496)) (node (lf 123705863954585) (lf 1679561) (lf 13651113095330339110962) (lf 138554572243056))) (node (node (lf 9887797121271134789642) (lf 12684992683) (lf 118211795902611) (lf 3211559)) (node (lf 30238650327059) (lf 133603213598867) (lf 68725987057755) (lf 3359083)) (node (lf 103914386137229) (lf 846779546229620890) (lf 128108541313192) (lf 105563719991326)) (node (lf 160532187676712) (lf 7047094345) (lf 134706416484532) (lf 160532187676712))) (node (node (lf 87420906365067) (lf 96218744414351) (lf 16443416787) (lf 3473723)) (node (lf 7969822190145161560200) (lf 16443154611) (lf 139103053766813) (lf 3252619)) (node (lf 87971601793166) (lf 95509714816837451367415836) (lf 1941613) (lf 119859250413626)) (node (lf 1035923583082487942) (lf 120410282221707) (lf 16980549821) (lf 1035923583082487942))))) (node (node (node (node (lf 155655) (lf 7046832169) (lf 128657491845258) (lf 1139544861982818492)) (node (lf 96217938911371) (lf 96218677297294) (lf 16443482325) (lf 3375425)) (node (lf 50029859676187) (lf 16443220149) (lf 139103053652125) (lf 3219847)) (node (lf 1318945) (lf 139100906021045) (lf 13429734148749316948012) (lf 138550948364346))) (node (node (lf 13356032135) (lf 58827831877675) (lf 183623811153934) (lf 3514795)) (node (lf 7674638256168252833928) (lf 97318524493969) (lf 53332287348761) (lf 3457359)) (node (lf 120407060603027) (lf 12282380454) (lf 15101272225) (lf 126453501706256)) (node (lf 53330676293661) (lf 1441187618913386528) (lf 1657386792259289136) (lf 1785946))) (node (node (lf 10403029131) (lf 1053944578930204810) (lf 132505178546321) (lf 3408159)) (node (lf 10182981059645284720658) (lf 63225878454323) (lf 1558296054712582170) (lf 3408225)) (node (lf 8043618172539877081226) (lf 864792845495894168) (lf 127558852821158) (lf 102265050841116)) (node (lf 106113677893785) (lf 12027736550504451858438) (lf 134156727763122) (lf 106113677893785))) (node (node (lf 112710479126669) (lf 15906250925) (lf 133605361344659) (lf 3359023)) (node (lf 31337759301653) (lf 1482805) (lf 68725987057741) (lf 3244397)) (node (lf 8117288054694580748428) (lf 1548349) (lf 58830516477995) (lf 131951999451166)) (node (lf 1368103) (lf 13490512009) (lf 843863) (lf 1368103)))) (node (node (node (lf 1204363) (lf 12416524455) (lf 5436448781) (lf 1974497)) (node (lf 783713206178758790) (lf 62125695688745) (lf 5973401683) (lf 3522881)) (node (lf 32437673615371) (lf 3825655859) (lf 9298167940976811278492) (lf 3506557)) (node (lf 53328528793629) (lf 106115557138589) (lf 139104127639757) (lf 131954281152576))) (node (node (lf 110510650499207) (lf 102816082665643) (lf 6510223437) (lf 3293453)) (node (lf 1812127763) (lf 132503030849681) (lf 123709622509781) (lf 3293523)) (node (lf 102815008776339) (lf 35737953542169) (lf 133606435250403) (lf 138548129792016)) (node (lf 53330676293649) (lf 12953559217) (lf 16175145137) (lf 1835104))) (node (node (lf 11476787339) (lf 7315234859) (lf 1080978823225868432) (lf 3178789)) (node (lf 117108525703317) (lf 133602945179827) (lf 120960977617098) (lf 3539297)) (node (lf 85837127663781805736230924) (lf 1414163272303001642) (lf 1908841) (lf 123155772080156)) (node (lf 106113677861009) (lf 127008023044231) (lf 68727329415253) (lf 106113677861009))) (node (node (lf 1140973575) (lf 8707709976289488486540) (lf 5973385299) (lf 3522863)) (node (lf 119309428072601) (lf 4094107701) (lf 123709890977997) (lf 3457393)) (node (lf 8117414157133615890572) (lf 68723839311931) (lf 1630361895557480490) (lf 131953073193006)) (node (lf 100616656707719) (lf 15638143177) (lf 2072701) (lf 100616656707719)))) (node (node (node (lf 4764852231) (lf 11879653513) (lf 15906480331) (lf 3162371)) (node (lf 114908697059465) (lf 62126769446957) (lf 5839052823) (lf 3227973)) (node (lf 50031738707979) (lf 3691405335) (lf 53332555800657) (lf 85771570872336)) (node (lf 35736342749201) (lf 9298023808194401697964) (lf 1135039063399416012) (lf 128657222615126))) (node (node (lf 900812294115631238) (lf 129205167038635) (lf 7584096337) (lf 3293463)) (node (lf 5570453523) (lf 106114751733905) (lf 119311441666201) (lf 3359067)) (node (lf 120409073901723) (lf 101717107974297) (lf 1892455) (lf 105563317338136)) (node (lf 123705863954589) (lf 869298094524989600) (lf 7852679219) (lf 1917034))) (node (node (lf 13624500363) (lf 7315365933) (lf 12470512451469814947858) (lf 3309861)) (node (lf 17044108140551) (lf 102816619585683) (lf 1810525) (lf 3211625)) (node (lf 121506572230797) (lf 103916399648939) (lf 132506789404873) (lf 1277980)) (node (lf 368681) (lf 5973286983) (lf 139104664576181) (lf 368681))) (node (node (lf 2080497675) (lf 1360113478899384334) (lf 7852433429) (lf 3211577)) (node (lf 972878685320454292) (lf 12416622771) (lf 121510733455517) (lf 3359091)) (node (lf 1288047087694594062) (lf 68723839311925) (lf 129758144512170) (lf 1490998)) (node (lf 127005338427527) (lf 1663051) (lf 1711436585126035516) (lf 127005338427527)))) (node (node (node (lf 11208302727) (lf 15637749897) (lf 15906611405) (lf 3293443)) (node (lf 7674566190327676371080) (lf 106114751783085) (lf 14430126278) (lf 3211591)) (node (lf 87421711769739) (lf 101167352135846) (lf 1585320401054597152) (lf 105562780467216)) (node (lf 35736342732825) (lf 9298023808193998979228) (lf 1974385) (lf 123159932829786))) (node (node (lf 1812062219) (lf 129204361715851) (lf 62128917192721) (lf 3391773)) (node (lf 12013756563) (lf 8855301943827497320616) (lf 1008925627771322520) (lf 3539291)) (node (lf 8043492070650799079562) (lf 106115288703129) (lf 128108608643271) (lf 131951596797976)) (node (lf 106113677910161) (lf 1745097) (lf 134706483585203) (lf 1982578))) (node (node (lf 86321394720907) (lf 11611234445) (lf 133605361361107) (lf 3309863)) (node (lf 30238650327047) (lf 837769598330101906) (lf 53332555816989) (lf 3391851)) (node (lf 121506572181645) (lf 103366643826858) (lf 131957033337000) (lf 119857371365406)) (node (lf 1417385) (lf 7047159881) (lf 138554908508340) (lf 1417385))) (node (node (lf 96216999387275) (lf 792729753094504590) (lf 14295916693) (lf 3506491)) (node (lf 1269787) (lf 12685090997) (lf 123709890928797) (lf 3277175)) (node (lf 10738720922) (lf 106115557187765) (lf 68727060930667) (lf 123157785346106)) (node (lf 3288670247) (lf 129206375243915) (lf 16980484317) (lf 3288670247))))) (node (node (node (node (lf 141838208024582) (lf 7046897705) (lf 1679437) (lf 2072817)) (node (lf 96217938911367) (lf 1450033) (lf 14832803989) (lf 3408193)) (node (lf 50031738724379) (lf 16443154581) (lf 9298167940976811344076) (lf 3375485)) (node (lf 18144022470681) (lf 103916399599773) (lf 13429788191944845393964) (lf 119859653066816))) (node (node (lf 891803995215036551) (lf 58827831894059) (lf 183623811121166) (lf 3547567)) (node (lf 1204243) (lf 132503030849705) (lf 53332287332377) (lf 3490127)) (node (lf 102814874558603) (lf 1515577) (lf 1013430876934635680) (lf 128652524994576)) (node (lf 35736342700049) (lf 1441187618644951072) (lf 16175177961) (lf 138553095848026))) (node (node (lf 11476770955) (lf 1053944579064422538) (lf 132506252353681) (lf 3473695)) (node (lf 86321931657363) (lf 11289920813158069854226) (lf 1558295504352788506) (lf 3473761)) (node (lf 1286173) (lf 864792845361676440) (lf 1044962122311188646) (lf 105563585773596)) (node (lf 123705863938201) (lf 127008023060679) (lf 1099011914909499570) (lf 123705863938201))) (node (node (lf 112711552966797) (lf 12684992653) (lf 981902380739747986) (lf 3408175)) (node (lf 101715094446217) (lf 3825639475) (lf 68725987057693) (lf 3309933)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 1630362445917470794) (lf 1294366)) (node (lf 10847144912192706764806) (lf 14564335817) (lf 843831) (lf 10847144912192706764806)))) (node (node (node (lf 9799024774) (lf 11342766217) (lf 7315628109) (lf 1974465)) (node (lf 1187857) (lf 35737416622097) (lf 5973401671) (lf 3547567)) (node (lf 50029859659787) (lf 3825655847) (lf 9298154428528259072156) (lf 3539325)) (node (lf 18144022437905) (lf 106115557073053) (lf 139104127639725) (lf 1572928))) (node (node (lf 110511187370119) (lf 96218878664843) (lf 7583965261) (lf 3457297)) (node (lf 3422740499) (lf 106114751766673) (lf 119311441764505) (lf 3342675)) (node (lf 120407194820755) (lf 35737953443865) (lf 15705358563) (lf 85772107743256)) (node (lf 88521357631641) (lf 12953559201) (lf 1085497268139327664) (lf 138553498501216))) (node (node (lf 13624270987) (lf 4094042157) (lf 1080987069898653840) (lf 3195173)) (node (lf 954862087250813074) (lf 102816485367955) (lf 120960977617050) (lf 3162467)) (node (lf 121506840682651) (lf 1414163272303001626) (lf 62129454243913) (lf 126454307012636)) (node (lf 123705863905425) (lf 117661167575174) (lf 68727329415221) (lf 123705863905425))) (node (node (lf 25840603766799) (lf 1433647) (lf 6241853525) (lf 3162419)) (node (lf 119309428007049) (lf 3825639445) (lf 139103322218715) (lf 3482023)) (node (lf 1302559) (lf 68723570860085) (lf 130307900334251) (lf 1425454)) (node (lf 127005875314855) (lf 14564270217) (lf 1711436585663037532) (lf 127005875314855)))) (node (node (node (lf 2617434119) (lf 15637815465) (lf 13758980237) (lf 3187075)) (node (lf 97316510998665) (lf 62126769446953) (lf 118761685926086) (lf 3260741)) (node (lf 85231410240267290920763402) (lf 3691307031) (lf 1585320401323098192) (lf 86871082516496)) (node (lf 53328528793617) (lf 9298023808194401697948) (lf 1135039063399415980) (lf 131955757547606))) (node (node (lf 900812294652502150) (lf 129204227498123) (lf 6510223377) (lf 3244315)) (node (lf 10403094675) (lf 132504104607913) (lf 123709622493337) (lf 3391835)) (node (lf 120409073868947) (lf 106115288719529) (lf 7047274567) (lf 119856968712216)) (node (lf 88521357598865) (lf 696393) (lf 64329148424243) (lf 138554169589866))) (node (node (lf 7453250302387237781643) (lf 7315234829) (lf 120410953392339) (lf 3326245)) (node (lf 30238650343447) (lf 133603213631667) (lf 53332555817045) (lf 3309929)) (node (lf 121508719730843) (lf 103916399583387) (lf 132506789404841) (lf 138548935098396)) (node (lf 434217) (lf 7047028807) (lf 134706483601589) (lf 434217))) (node (node (lf 2080497671) (lf 1360112928808026126) (lf 14564368595) (lf 3359035)) (node (lf 972878684850651272) (lf 12685058227) (lf 139103053766861) (lf 3309941)) (node (lf 1288047087694561294) (lf 68723839311917) (lf 129758144315562) (lf 105565599039546)) (node (lf 127005875298439) (lf 7181393995) (lf 16980549869) (lf 127005875298439)))) (node (node (node (lf 13355786375) (lf 8560118009301034123400) (lf 15906480269) (lf 3326211)) (node (lf 7674638247921714299016) (lf 97318524526737) (lf 1777753) (lf 3342663)) (node (lf 102815008792731) (lf 12349530290) (lf 12986944727638820388896) (lf 117657408552976)) (node (lf 53328528777241) (lf 1581121) (lf 1657386792527921232) (lf 126458467762266))) (node (node (lf 2885902347) (lf 129205167022219) (lf 123709085556881) (lf 3490077)) (node (lf 14161240211) (lf 8855234388183685070992) (lf 1794139) (lf 3244381)) (node (lf 8043618172539944263826) (lf 106115288604825) (lf 128108608413863) (lf 1245208)) (node (lf 123705863954577) (lf 1745101) (lf 133605898215603) (lf 2064508))) (node (node (lf 95117487743115) (lf 15906218155) (lf 133605361377491) (lf 3326247)) (node (lf 47832447049751) (lf 1089971177462849682) (lf 68725718605909) (lf 3457387)) (node (lf 121508719730837) (lf 103366643826842) (lf 1925227) (lf 123155906297886)) (node (lf 1482921) (lf 14027399367) (lf 942183) (lf 1482921))) (node (node (lf 87420906365063) (lf 96768768688294) (lf 14832836821) (lf 3522875)) (node (lf 17044376608787) (lf 12416622741) (lf 123709890863261) (lf 3309943)) (node (lf 87971601793166) (lf 106115557187757) (lf 62129722712141) (lf 128655343566906)) (node (lf 3825541159) (lf 129207314768011) (lf 16980484285) (lf 3825541159))))) (node (node (node (node (lf 1138823) (lf 7046766601) (lf 6241755211) (lf 2072801)) (node (lf 711647915559436422) (lf 35737416622125) (lf 16443416725) (lf 3473729)) (node (lf 32437673615379) (lf 9002857885867424759956) (lf 8265136760400524181660) (lf 3391869)) (node (lf 18144022470673) (lf 139100906021037) (lf 132507057873101) (lf 123158187999296))) (node (node (lf 84122371432583) (lf 58827026554891) (lf 183623408467982) (lf 3383707)) (node (lf 1543675923) (lf 106114751783057) (lf 53332287234073) (lf 3539279)) (node (lf 120407060603019) (lf 35737953558581) (lf 1859683) (lf 131951059927056)) (node (lf 53328528744465) (lf 11806208974138999439392) (lf 16175177905) (lf 128657893703776))) (node (node (lf 13624254603) (lf 3288703019) (lf 1080987069898653896) (lf 3490079)) (node (lf 99516071190675) (lf 102816619602099) (lf 121510733439179) (lf 3490145)) (node (lf 85837127663781805736280084) (lf 1531963) (lf 127558852591782) (lf 117658213859356)) (node (lf 106113677893777) (lf 118210990497927) (lf 133605831098546) (lf 106113677893777))) (node (node (lf 774704907479523466) (lf 15906349229) (lf 1089988771796639890) (lf 3457327)) (node (lf 119307280490633) (lf 4094074931) (lf 105181121517887267174711324) (lf 3285391)) (node (lf 8117414157133615939724) (lf 35738222026797) (lf 1630362445917470762) (lf 138549069316126)) (node (lf 100617059377319) (lf 15638077641) (lf 712759) (lf 100617059377319)))) (node (node (node (lf 1543626759) (lf 15637749927) (lf 14027432139) (lf 1843393)) (node (lf 82209907429036952849055752) (lf 62126769446959) (lf 5973401623) (lf 3178821)) (node (lf 50031738740763) (lf 3825655831) (lf 9298167940976408625308) (lf 3383707)) (node (lf 35736342749209) (lf 139101174472861) (lf 130307900154029) (lf 138551351017536))) (node (node (lf 92919001391241) (lf 129204361732267) (lf 6510223433) (lf 3293461)) (node (lf 3422773267) (lf 132504104607917) (lf 123709622509769) (lf 3211609)) (node (lf 102815008776331) (lf 11511025036863824265240) (lf 16242229475) (lf 86871619387416)) (node (lf 88521357631633) (lf 12953526449) (lf 1990771) (lf 1884262))) (node (node (lf 11476885643) (lf 3288702989) (lf 1080987069898621072) (lf 3227941)) (node (lf 954862087519248530) (lf 133603213615283) (lf 120960977551514) (lf 3309923)) (node (lf 103914386186389) (lf 1414163272302936090) (lf 62129454243881) (lf 128653330300956)) (node (lf 8265006124671624773784) (lf 126457260597382) (lf 1675403390463148084) (lf 8265006124671624773784))) (node (node (lf 2080514063) (lf 1360113478899417126) (lf 7852466261) (lf 3309875)) (node (lf 828750302635262088) (lf 7852204085) (lf 123709890977949) (lf 3506545)) (node (lf 17044242358287) (lf 68723570860077) (lf 130307900137643) (lf 105565330604086)) (node (lf 100617059360903) (lf 15638012041) (lf 1711436585663037500) (lf 100617059360903)))) (node (node (node (lf 4764917767) (lf 12416524425) (lf 14832771277) (lf 3195139)) (node (lf 114910844559497) (lf 62125695639569) (lf 14497276114) (lf 3293509)) (node (lf 85232590957988797898440714) (lf 101717107957927) (lf 1585320401323098144) (lf 95667175669776)) (node (lf 53330676293663) (lf 9298023808194401632412) (lf 1135037413930401964) (lf 1753174))) (node (node (lf 1138699) (lf 102816082649227) (lf 7583965201) (lf 3293467)) (node (lf 12013707411) (lf 132503030800529) (lf 123709622395033) (lf 3473755)) (node (lf 120409073868939) (lf 106115288719513) (lf 7047274535) (lf 123155503644696)) (node (lf 106113677910169) (lf 178126521466952) (lf 7718199347) (lf 1966192))) (node (node (lf 9887797121270329483274) (lf 11879686315) (lf 133605092925651) (lf 3162407)) (node (lf 47830836387863) (lf 133602945163411) (lf 53332555817037) (lf 3342697)) (node (lf 121508719763613) (lf 102816351084699) (lf 1080992019110232232) (lf 102265185058846)) (node (lf 434221) (lf 5973352521) (lf 138554908754132) (lf 434221))) (node (node (lf 3154370575) (lf 97318524510351) (lf 14832804051) (lf 3391803)) (node (lf 972878685320454280) (lf 12148170901) (lf 121510733389981) (lf 3342709)) (node (lf 88521357615247) (lf 68723839311901) (lf 129207784521898) (lf 117660227125306)) (node (lf 819750800968704134) (lf 129207314784459) (lf 16980549853) (lf 819750800968704134)))) (node (node (node (lf 11208351879) (lf 1400875) (lf 8707854109071898132620) (lf 3350935)) (node (lf 7674638256168252850316) (lf 132503030849709) (lf 53332287348821) (lf 3359055)) (node (lf 120407194837147) (lf 101167352135846) (lf 15101305049) (lf 119856431841296)) (node (lf 35736342732817) (lf 1441187618913452080) (lf 1657386792527921200) (lf 128657491050586))) (node (node (lf 5033385995) (lf 837765199746654346) (lf 132505178579089) (lf 3522845)) (node (lf 14161436819) (lf 8855301943827363070096) (lf 1558296054712647754) (lf 3318163)) (node (lf 8043618172539944263818) (lf 864792845495992488) (lf 127008828350631) (lf 138548666662936)) (node (lf 123708011454623) (lf 14228750536) (lf 134156727894226) (lf 123708011454623))) (node (node (lf 95118293049483) (lf 12685025453) (lf 120410953375891) (lf 3162411)) (node (lf 84023517546404981246148614) (lf 1089973376486105234) (lf 68725718605853) (lf 3506539)) (node (lf 121508719730829) (lf 103366643761306) (lf 59930565173291) (lf 126454441230366)) (node (lf 1482925) (lf 14564270279) (lf 942167) (lf 1482925))) (node (node (lf 96216999387271) (lf 96768768688270) (lf 16443449557) (lf 3277117)) (node (lf 17044376608779) (lf 16443187381) (lf 139103322218653) (lf 3342711)) (node (lf 10738720910) (lf 106115557187741) (lf 62129722712109) (lf 131953878499386)) (node (lf 7046766631) (lf 119860459298954) (lf 16980353213) (lf 7046766631))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1da23dfc45d0929 0x1c6a3b4c2910532 0x1c5e3b48717051e 0x1eac3b4c4330841) (w 0xf941df47c18f6e 0x1f1638786408f87 0x1c3c34147c78d06 0x1f2e3e383a28f93)) (q (w 0x65c3e6c10f02e1 0x1f3e3d187650f02 0x1a22345c6250d15 0x1f4632383a50c46) (w 0x15023e9c3e50975 0x12cc1df47d58a56 0x1f6638786628faf 0x5d43edc7c50d81))) (q (q (w 0x19d638786748fbb 0x1f2433147df8d82 0x1f86192831c8cc7 0x1f0a3f1c20f0ab5) (w 0x1c3c37447e5881e 0x1fa620f83be8fcf 0xc8a3f5c2d70639 0x1fb616b85c70a7e)) (q (w 0x1b8a324c6250c91 0xedc2c286930df2 0x1fbe11c82828b0b 0x1ba23f8c2d50639) (w 0xa3c1d247f38fb2 0x199c37686448feb 0x1ebc2f187968fef 0x1fee09684cc8ff3)))) (q (q (q (w 0x65c3fec10f02e5 0x20062f387728fff 0x17943d748038f2e 0x12426748058ee6) (w 0x20261128270900f 0x202e0cb81930e41 0x32406c1f30a8d 0x6f40bf480f85b2)) (q (w 0x192c380866c9023 0x16fa336c1d9058a 0x204e22b849708fe 0x176a40ac36b073d) (w 0x198c40a481785fe 0xd240cc28f04de 0xf9424c481b8036 0xf741e743e587ba))) (q (q (w 0x207e0268574903b 0x1fdc0b9482184fe 0x64406a81749047 0x209e33a8682904b) (w 0x65c1b583a10696 0x20ae1d8817e9053 0x5d2416c1f10a85 0x1b0a417c3a30f8e)) (q (w 0xd72418c7070e12 0x1b2436348338712 0x146441bc689106b 0x1a8a41dc3a31073) (w 0x1b2435246a38dda 0x109441ec6690d4b 0x1f6c28c483f84e6 0x1c1c38486849083))))) (q (q (q (q (w 0x48c093800c9087 0x211e38786b2908b 0x188c33d48498d82 0x213638486769097) (w 0x212c35c484f8c86 0x211642287789097 0x214609081250019 0x211c3824845908a)) (q (w 0x215608d800c90a7 0x187c34c48578232 0x1f5a42cc655076e 0x20dc1d147d7895a) (w 0x199e310866690b7 0x1c1242ec68704e6 0x2c09e485f8fb2 0xb041a6413d827e))) (q (q (w 0x19063f38640827f 0x9fa335c6250cd5 0x7c41914861845a 0x219627a83be90c7) (w 0x191a383c7090e0d 0x1c0c32646238c46 0xeda323c1d90ce6 0x12c440146738d1e)) (q (w 0x76430f865490cf 0xedc17686990c3f 0x34024828285db 0xd7c1ad80bb062e) (w 0x4ac0bd46558456 0xd74027835a90d3 0x21b6025836090d7 0x9cc437c7d90d81)))) (q (q (q (w 0x21ce22f849690e3 0x4bc43ac12b0019 0x21e611c827c90ef 0x4bc43dc0830301) (w 0x21fe11c857490fb 0x15ca28ec8310a39 0x21741d148818a56 0x2216096817a9107)) (q (w 0x1b04443c70f0d3d 0x1ad2445c4251113 0x1a8c322488d8e12 0x151a448c425111f) (w 0x33a449c1e90aaa 0x576180848502ba 0xa0a44ac1f10a8d 0xda43aa489783e2))) (q (q (w 0x1f440ba489986d6 0xcbe323832e9137 0x58a323c2f7019d 0x40c3cd489d89ee) (w 0x1fdc0ba489f8e96 0x116424b48a184e6 0xb1c1ad48a3895a 0xb4c18e48a586f6)) (q (w 0x22a631086ea914f 0x22ae02885750a61 0x1d2c3d684df0f35 0x9641338574915b) (w 0x22c620c8598915f 0xd3a459c70f0db1 0xd0245ac371044a 0xe921a0c34303ba)))))) (q (q (q (q (q (w 0x12c04c434390ba 0x1f9c36c48b7808a 0x1bca45cc5670b3e 0x6b40bd46f38e1e) (w 0x1b663e486d88e1f 0x22ee0ed81df067d 0xe8245ec1570735 0x4640bd48439086)) (q (w 0x230610c83f0917f 0x230e17982fb06b9 0xd32462c1b102f5 0x184a463c3a1104e) (w 0x1432588c98e02 0x88411388cb83b2 0x233611282748443 0xe8a467c3ed0065))) (q (q (w 0x12468c2710cc6 0x90a309c6150c26 0x1c24332461584ae 0x143a46ac67711a7) (w 0xca439e450f88ee 0x235e413834e8653 0x23663c082250ed9 0x17ca312c6250cf9)) (q (w 0x19d4382467d8af2 0x13c028857691b7 0x87c2bc857291bb 0x12c026857691bf) (w 0x1a7e3f3869e91c3 0x188637586210d0d 0x1bae027804b02f9 0x1332278c4f110c9)))) (q (q (q (w 0x1bb436e47e7826a 0x9fa471c67910cb 0x9fa472c25904be 0x8942b448e78412) (w 0x15a4471834e91d3 0x23ae38486da91c7 0x1b6a3f9c7f304e1 0x1c0435446db91a6)) (q (w 0x6fc0bd46a98d1e 0x23b6096800c91a7 0xa3c3b5828d0e4d 0x15ec2f9476b84da) (w 0x23c622e84d091df 0xefa479c57b0b41 0xdc43a248f589d6 0x9fc027817c91ef))) (q (q (w 0x23ee011849a91f3 0x125c47ec47d077d 0xafa47fc41707ca 0x12bc1df42bf83be) (w 0x2f40a049018956 0x241616083229207 0xefa483c1db0689 0x13a447a490988ee)) (q (w 0x19dc38486a09217 0x243611d82828cef 0x7e2487c7f30b41 0xc8c488c31d0416) (w 0x24560bd80bb1227 0x189e31387050be5 0xedc00288c90d1d 0x232618185da8d1f))))) (q (q (q (q (w 0x1e40be49178c02 0x246e16a83229233 0xd7a48ec2d506c1 0x21640ec491f86fa) (w 0x1e40de817c90b3 0x216e42d85169243 0x142628483bd0a15 0x1bba285c43b0a35)) (q (w 0x117424b46ef8d92 0x13d41fb84ce9247 0x249e3eb8498924b 0x1334494c4830b7d) (w 0xf7c24b492b88b6 0x1044266492d8936 0xb542e3492f89a2 0x24ce29f852e9263))) (q (q (w 0x151a49ac7090c85 0xd3a49bc3e707ba 0x1442004939909e 0xe8249dc4cd0996) (w 0x16ec2ec493d86ee 0x106c2cb45d985f2 0x12fc31386b2927f 0x108c44485148c4f)) (q (w 0x15ec2b249418866 0x741f180349287 0x1ad649a86b4928b 0x24d608784c30f9a) (w 0x12d625b84b5077d 0x12de1fa81030985 0x12fc36e86ed0d6d 0xd6a36ec3f50ad6)))) (q (q (q (w 0x146a4a3c2f90606 0x252e0b989498fb6 0x5c24a6c06f086a 0x6401a494f8202) (w 0x130a4a8c0a3013e 0x239c141495389b2 0x183c303839a91cf 0x255e424851692ab)) (q (w 0x162c2b849598982 0x25760da817e92b7 0x1702363c6ef0d8d 0x10cc2d046ef85aa) (w 0x2586219851892bf 0x258e03c81b502f1 0x259628d88890841 0x24724b3c94902e1))) (q (q (w 0x15542a14969847a 0x1b0c28b496b83da 0x7ac19c832092db 0x1a6634c83b692df) (w 0x5ea4b8c02701dd 0x1a2c49e49738306 0xd324bac5170d96 0x11fc24b497786e2)) (q (w 0x171c17c85da92f3 0x25f6295897b8b7e 0xc824bfc8490a31 0xcd418d49818422) (w 0x26160f685429307 0xf32349c693076d 0x15044c3c5430046 0x262e36085149313))))))) (q (q (q (q (q (q (w 0x1f8e2a087e30a91 0xd724c6c54b0b39 0xfcc2ba498f8606 0x43c1a84991843e) (w 0x2656013809a9327 0x265e1fb84eb0995 0x130a2abc20f0aad 0x1a5c1db4999821e)) (q (w 0x108c44485188d2f 0x6544cec06f1337 0x1aa41db499f886a 0x2686445851a8d53) (w 0x134235cc6c90d71 0x1f2435949a3826e 0x1f2625584968d67 0x15cc2b8805307fd))) (q (q (w 0x269e46d85f0934b 0xc8a4d4c06f02e5 0xf0421249ab8046 0x1bc4488172935b) (w 0x206e106881a9123 0x245a323c0b70c8d 0x20c48649178906 0x186e30d8004921b)) (q (w 0x1230ec61d0009 0x186400246178c2e 0x186632581d8800b 0x762325c64d03b1) (w 0x19440ec464d8c9e 0x76632981d88c9f 0xeda328c691076d 0x1bec2f443b78d2a)))) (q (q (q (w 0x1a4637e85e88ca7 0x18ea2f4c6ff0bd1 0x1bb4316463b8e12 0x18f6364863c8c5b) (w 0x1b3231fc68d0c7d 0x1c0432b468d8e02 0x197e380865e8caf 0x192a30bc7030c2d)) (q (w 0x1c0c328464b8e06 0x1637c80048ca3 0x1a4a326c6f90c99 0x1b9c32746938df2) (w 0xede37383b68c9f 0x18ba315c6bf0c55 0x1afc319462f8d7e 0x18de35f86368c67))) (q (q (w 0x1ac234ac6bf0d55 0x1afc30d46ab8d7e 0x1a5e35f86968c37 0x19c232ec6810cb9) (w 0x1a0430e46718d02 0x176623c85d88c3b 0x2532340c04f1155 0x223435046b1832a)) (q (w 0x1b26426834c8d7f 0xc8a366c10512ed 0xfd426246e7803e 0x1be61b483a08ddb) (w 0x90237dc3f51269 0x2448946fd809e 0xd7412c82408dff 0x2c05e870186c2))))) (q (q (q (q (w 0x1c261a485688e07 0x22ae1d186210b41 0x24a2364c6c90c85 0x11e42e3492988ee) (w 0x223c0b944798b82 0x13124a6c427126b 0xdd430f49778d6a 0x17cc42984c2935f)) (q (w 0x26c61b884df020a 0x171a4d9c4df096d 0x7d419049b58a4e 0x26e60258240936f) (w 0x16824ddc4510b85 0x24d421149bd886e 0x26fe0048140926b 0x270603784371269))) (q (q (w 0x26d616084511369 0x270e2bd83f51361 0x125a4e2c2c10fc1 0x118424d49c78962) (w 0x272e1e5849a9393 0x13024e6c68b0741 0xfd431349cf90a6 0x273c2f849d18af6)) (q (w 0x109a4e7c371020a 0x1a2c1d349d38d46 0x16d426043a78e1a 0x16624eac5f10d9a) (w 0x27662bb89d784ba 0xc724edc01f0019 0x1a5c37249dd8582 0x1f40bf46e58b06)))) (q (q (q (w 0x27860dc817e93bf 0x16724e7c4df139d 0x269c36649e38af6 0x16c626f85b70b62) (w 0x16de35d86250d99 0x27961f980fb099d 0x27524f3c451092d 0x168a4eac4df020a)) (q (w 0x13024f4c3a50c42 0x1bfa4f5c10309be 0x2d406646ff817e 0x126a4f6c16b02ce) (w 0x68c42d49ef8042 0x1aa6354845293e3 0xefa4f9c0130785 0x1a9a280c5010a06))) (q (q (w 0xfd44b249f58d16 0x27e60d483a093ef 0x27ee1e084510929 0x160a4fec769097e) (w 0x154c2a045838dc6 0x114426046e3878a 0xf2c0fa854893ff 0x108c4f984209403)) (q (w 0x280e295857093e7 0x16fa502c3c50931 0x151a503c5d108ae 0x174c2e04a09878a) (w 0xc82505c2cb0ba7 0x1af42734a0d83da 0xfdc2b844e78d26 0xe2c0f046bd8b0e)))))) (q (q (q (q (q (w 0x105620a809a941f 0x101e20684070ac9 0x1252508c61f0dad 0x20c428b4a13878a) (w 0x27343654a158be2 0xff426749cd86d6 0x87250cc137142f 0xfcc2114a1b805e)) (q (w 0x7d41e48548943b 0x15241f085428793 0x280c20889a4943f 0xf2c24c4a218a56) (w 0x289642081709447 0x8f4513c12506bd 0x28ae05d831c9453 0x28b62a583c10a81))) (q (q (w 0x1c0a517c0fb027d 0x8cc1af4703817e 0xb544354a3186fa 0x28d620084ce9467) (w 0x24ec233800b017a 0x28e616a831a946f 0xefa51dc61f0ded 0x28fe27b8a3d89e6)) (q (w 0x15c42bb841b13ad 0x29061e3849893af 0x290e211869f0b41 0x1464418c8310be5) (w 0x7da522c4e506e2 0x291e2a185410046 0xc8c19082f305bd 0xe92525c1f51493)))) (q (q (q (w 0x1a44d64a4d864a 0x2912527c1810932 0x105c3e14a518af2 0xdac1d047c388fa) (w 0x295609184cc94a7 0x256a52bc36b0745 0x2ec16e495b87ee 0xc8a16ec35b06be)) (q (w 0xbc07b4a5985a6 0x297642584c094b7 0x216a52fc2c70639 0x210c2f84a6186d6) (w 0x298e23185c69087 0x27f2532c3490ad5 0x27f63608887108e 0x299e20d84130995))) (q (q (w 0xd72534c417077d 0x10cc4f14a6b85aa 0x29be030809894db 0x1302538c6a70849) (w 0xdc44ea416f82de 0x29ce12e823e93ab 0x133a53ac6c70b41 0x114424d4a77947e)) (q (w 0x29ee1dd850694f3 0xa4e14982950c3d 0x19b214ac0fb02e5 0x1bd42e74a7d85ca) (w 0x104447e46f58d2e 0x28ee51d85ce94ff 0xbc6178846f0de9 0x17b2540c461092d))))) (q (q (q (q (w 0x12e2178c5f305e2 0xd8225cc3b9077a 0x10444844a8385b2 0x2a1616085c09213) (w 0x2a1e2ce86c70a35 0x11a2544c46314a9 0xfac3f14a8b88ea 0x1b1c2d14a8d8a82)) (q (w 0x2a3e407835c8d8f 0xc6a425c84b069d 0x1a9436f4a918582 0x10ec53a850a9527) (w 0x1b1e363851a94eb 0x2a561f582150ab5 0x1f8a54bc1050981 0x7cc2964a998a56))) (q (q (w 0x9fa54dc2390502 0x298254ec5750b4e 0x279c2604a6189b2 0x11c41764a9f908e) (w 0x51c100824f0816 0x22fc006424f8292 0x5fc03c807d05db 0x2a8608c800c88e3)) (q (w 0x146a551c4b10931 0x25d2246c425091a 0x222c28a497589ca 0x2a9e1368088954b) (w 0x126c24e83c11341 0x8e41b04aa9892e 0x221c4d684989557 0x136441c8a56935b)))) (q (q (q (w 0x2ab629585769073 0x130a557c3710be5 0x6cc0bf4ab187ea 0x2ad60c1817e9567) (w 0x23ca55bc23d06c1 0x9442f946218c42 0x2ae62cb85ac84a3 0x1872331c66304e1)) (q (w 0xe8255dc1070216 0xbbc2f84abd86e6 0x1862177c3730742 0x295a55fc2870512) (w 0xefa46bc36b11ae 0xe82560c4fd09f6 0x762561c3650656 0xd82562c2870512))) (q (q (w 0xd7a563c35f05ea 0x11d42df4ac98252 0x1fc1404acb88fe 0x2b3e155827e959b) (w 0x20e2568c23906bd 0x2b2a569c1ab051a 0x11f447a4ad58a56 0xa0430a828291eb)) (q (w 0x2b66155828095af 0x15aa56dc1e90a85 0x212425f4add87ea 0xb3c1ad4adf8a2e) (w 0x15cc20983fe95c3 0x22242114ae38aee 0x2b9616c835c9113 0x5aa507c38d141d)))))))) (q (q (q (q (q (q (q (w 0x2762573c167016a 0x12624ecca030a56 0x2bae0bf8ae98042 0xd6a576c1e904f9) (w 0x145a577c35f0176 0x41445a4af18d82 0xcec19e81e095e7 0x2bde081817295eb)) (q (w 0x23ba57cc1a10e81 0x22d61b888b511b6 0x147621d851d11dd 0x1fce47982250fe5) (w 0x236e1df847d0999 0x126257dc2f50735 0x11dc5344afd9516 0xb6a534c4d1099e))) (q (q (w 0x2bfe2e385bf05f2 0x125c580c3df079d 0x2c1622f8b038936 0x171a583c45d0b8d) (w 0x2c2622e85bf05f2 0x171a124c2491195 0x232e22e8b0905b6 0x295a46dc92f11b5)) (q (w 0xc82310c2990c42 0x83c0fb4b0b83e2 0x1662586c5410a92 0x23541a54b0f8836) (w 0x15dc53985709623 0x2c4e36d856894e7 0xefa58ac3eb0a8d 0x197c30c4b17878a)))) (q (q (q (w 0xfac1f084988c33 0x2c6e1b887509633 0x2c7612e826900a9 0x126c24b80211601) (w 0x2c7e13385989603 0x1522590cb1104e9 0x236a591c01f0042 0x236e24d8497078a)) (q (w 0x125a592c0bf092d 0xa3452b4b278976 0xd2c0f18a909653 0x2a46335862504de) (w 0x782482c1e31209 0x104c2bb4b2b84d6 0x1dc38a4b2d8ae6 0x10dc2d14b2f80e2))) (q (q (w 0x2a1e2198a869663 0x146a599c4370e41 0x28a444c4331112 0x65438d4b3580c6) (w 0x133a59bc7870eb2 0x5ea59cc3f709d6 0x139428b4b3b823a 0x2cfe2c48572967b)) (q (w 0x1a9c5a0c4330845 0x15cc58f835e9687 0x1dc3ac4b1f965a 0xa8414d81e0968b) (w 0x2d26042817e968f 0x130c5a5c6bf0845 0x2d3e0248086969b 0x9fc13e804913b5))))) (q (q (q (q (w 0x2d46097835e93b7 0x2d4e1af8aef13b5 0x1326264847708d1 0xfd4479869f0845) (w 0x137c1d388ee8d3f 0xc8a1d3c377033e 0x11e440b4b5583de 0x2140064b578b82)) (q (w 0x2d6e095818096b3 0x2d625aec08316b1 0xa7c13e8281045a 0xbcc18b833e96bf) (w 0x287c1e6433f8416 0x2d8e295854896c3 0xd6a5b2c52b0a85 0x82c13e4b6785f6))) (q (q (w 0x6d44ef4b698422 0x2db623b846496d7 0x1006268892f0801 0xc8a016c02d01e1) (w 0x8bc56b4b6f8176 0x2240c04b718506 0x2dd62c6857296e7 0x2dde11588e506bd)) (q (w 0x9ea5b3c2f316cd 0x1d5213dc2110416 0x5025bcc4d909b6 0x10cc28d4b7b88ba) (w 0x11261de844896fb 0xc8a2accb190ab1 0x221c2114b7f85e6 0x10861fa84209703)))) (q (q (q (w 0x2c0a5c1c3f50845 0x8c57e4b8588c2 0x274c35b4b8791f6 0x324e9c4bf0782) (w 0x27ba5c4c07900fa 0x345c5c02115fa 0xd7a5c6c12f0266 0x11a45934b8f8266)) (q (w 0x1e92593c3b9077a 0x1e965bc874909ca 0xd6a5bcc04d11e1 0x8e45714b918706) (w 0x26ee2e489ba95c7 0x2e4e1dc83bb0a19 0x170a3d2c7a51159 0x1d82456cae5017a))) (q (q (w 0x7cc1404b958af6 0x1ec0064b979646 0x11041df4b9980fe 0x8bc59f4b9b887a) (w 0xff409384ce973b 0x15cc0298570973f 0x11261dd84489743 0x113622683b9089d)) (q (w 0x113e0e5803101e1 0x9fa52ec10514b9 0x14409c4ba380d2 0x110e22183be974b) (w 0x156a5d3c1290999 0x2eae10c8ba987d6 0x19bc0f281d50589 0x44057861b0cb6)))))) (q (q (q (q (q (w 0x9bc138834b069e 0xe7c34187d90cea 0xec1a741d5844a 0x1a0c3ec867504e2) (w 0x756112839f03aa 0x1f52337c2250acd 0x16b25d6c3eb07be 0x156c5234baf8aaa)) (q (w 0x2ece0ed822f1763 0x11925dac2190641 0x325dbc3cd0012 0x2d5c18e4bb988c2) (w 0x2ef619082da9777 0xefa5dfc3bd07fd 0x176a5e0c5870aa6 0xe5a5e1c5c108f2))) (q (q (w 0x156a1cac39503be 0x7bc012439787ce 0x128c3d54025810a 0x2dbc0bd43e78e7a) (w 0x16ec05f82de96df 0xf9c3cb4bc585f2 0x2f1e025827c87cf 0x20825e4c3cf0931)) (q (w 0x2f1c14048218476 0x8541078280978f 0x2f3643b81809797 0x14b45e7c1e903c1) (w 0x154432886d297a3 0xca5eac1ff17a7 0x6ac3ae403387c6 0x15d21f1c80b0e2a)))) (q (q (q (w 0x32407c480b843e 0x2f5e03b817481f3 0x20ea5ecc07702e5 0x23d241dc3690346) (w 0x2f426448f5895e 0xf8e1f18b368993 0xd12525c0091495 0xb644564b3781d6)) (q (w 0x16c61b885b0915b 0x29221d3c299074d 0x2409c4bdb83de 0xddc4214139800e) (w 0x1f54295898697bb 0x26fe00389be930f 0x90a5efc4350e25 0x2f8613e8bc704ba))) (q (q (w 0x2f8e19a833103c1 0x23ba5f2c2f50639 0xc8a5f3c6c30e0e 0x15ec2b34be985ae) (w 0x27de21989f697d7 0x276a5f6c19d0e89 0x287c2ad4bef809e 0x28ac0bd4bf18a86)) (q (w 0x20c08d817c9457 0x23e604188f897e7 0x8fa5fac5bd0a5d 0x2fde2b9857100a6) (w 0x2042508ca110aa1 0x2cb42cc48118102 0x2d842a44bf98ae6 0x2fee2bd8a7496c3))))) (q (q (q (q (w 0x9f22eac5d50b89 0xdec0f04bfd845e 0x1bf41ae4bff86fa 0x1bf61bd81df114a) (w 0x2e02452c2d516ad 0x7b42964c0187ea 0xb5451c8c039786 0x301e27e8900980b)) (q (w 0x782604c43711e5 0x137c3d14c0b858e 0x193c33f4c0d8ea6 0xd7c028813a8c9f) (w 0x8e45a9467f95de 0x304622e85be981f 0x3f607f80fd0c39 0x1a6407fc0d30c39))) (q (q (w 0x305609484ce9827 0x302a60bc3fd1345 0x30661b0835f070a 0x306e15682b31815) (w 0xd6260ec2d506b5 0xa4c34c4c1f8242 0x126c1ef88fc9843 0xf2c2a348fd892e)) (q (w 0x309641a8b7c9847 0x2392613c01f0641 0x30a61ad83610092 0x30ae5fc82630ae5) (w 0x302a616c2910e29 0x30be18e832103da 0x26ee26089bb0be1 0x276a618c2a115d9)))) (q (q (q (w 0x2da40f04c33826a 0x263c3774b6996ce 0x13c02988f0931f 0xe7e42e839e986b) (w 0x5cc3fe81010e91 0x8945898808986f 0x238e11288e29627 0x1c4229cc5390849)) (q (w 0x1dca61cc1a1033a 0x30f63dd8c3b8bc2 0x30fe082810f0e81 0x310613887f70ff9) (w 0x108a437c86f04e1 0x3102621c271107a 0x23f42664c4580da 0x1efa623c45d125e))) (q (q (w 0x125a624c3e107d6 0x13344788c4914fe 0x1dc3ee4a7f88ba 0x1dc2134c4b92c2) (w 0x15d42fd84ca989b 0x313e22e8c3507fa 0x1242ba85fb099d 0xd82628c3fd0096)) (q (w 0x4dc11e857717ea 0xb3c2e94bf59346 0x2dd61198b7498a7 0xe8a62ac2331839) (w 0x169c6154c57851e 0x7c41545a78ae6 0x1662415c31d0646 0x7fc2a8441d883a))))))) (q (q (q (q (q (q (w 0x1dc4504c598a6e 0x175e23f85d69143 0x5940b080630a09 0x173c33886f698b7) (w 0x2caa162c2e9058a 0x1e2a338c04b0082 0xaea3b5c76b0e2e 0x84c15d4b2b8422)) (q (w 0x9f262ec09f0136 0x307262fc35b062e 0x170a630c37d0462 0x77c4834c6385aa) (w 0x319642584c2920f 0x319e1348263013d 0x1a5a634c11f02f5 0xdcc4d74c6b89c2))) (q (q (w 0x31b6040817e935f 0x298a37bc2930ded 0x10cc4794c6f85b2 0x138c270869898e3) (w 0x2a162e48a8489c3 0x1fc2639c3fd0aed 0x138c6354c75914a 0x2c46588826e98d7)) (q (w 0xf762a083dd1311 0x9bc138801103c9 0x484166835c8023 0x16741ed851a8a83) (w 0x22a463844398872 0x86458549898d0e 0x20b641681f117e2 0x31c62a18bcb17e1)))) (q (q (q (w 0x2ed62a18bb517e1 0xe8a614c2371851 0x11bc28b49899312 0x31e6040817c98ef) (w 0x9fa2c2c40d0b09 0x31f64708c7b8476 0x146263fc07b10c1 0x1a741e14c8189b2)) (q (w 0x2fd2642c61d1907 0x8245234bf587fa 0xa02643c5ab0a86 0x2462644cc2703de) (w 0xb0441449198236 0x322e0fa891a9053 0x2312646c01f1235 0x19342c14c8f823a))) (q (q (w 0x193614c8b308b07 0x32462e3847908c9 0x26ee383888d1375 0x184a640c43b1901) (w 0xc3c1d0461381b6 0x3c1eb868e9927 0x102c01c8473014e 0x5c428b85190be2)) (q (w 0x1c140a4814702e6 0x19d431e8623106a 0x404272834d0cf6 0x1ad425b400f86e2) (w 0x20ea053c9a90073 0x1f144d4440b8866 0x1a3e14c83a30d06 0x1ff264ac4db152d))))) (q (q (q (q (w 0x4041a64ba39746 0xe84185834c992f 0x9bc188834a9933 0x326e2bc866e8623) (w 0xc463ec86750621 0x2054185830d1621 0xc2e1b583110d06 0x17c2188c0d90c25)) (q (w 0xa44479461389b2 0x2c460e583b2902b 0x26ea64ec7f704e1 0x319264fc4d9021e) (w 0x14ac5b04ca187ea 0x43c09f8c9e9947 0x32961fa8998993f 0x15d2653c22f0ae9))) (q (q (w 0x2622654c25704c6 0xb124c4c36b051e 0x10fc22142c58166 0x110e112834a887f) (w 0x1bd40eb82e90dca 0x17cc2f8840908de 0x1a141eb86750e0e 0xe8c41c8a610d06)) (q (w 0x29f20ebc4d906d6 0x2be1a7834b015e 0x25821a5c061013d 0x27741a6440989b2) (w 0x43c1d186830cea 0x1b9610c898488df 0x2df237ac52b1415 0xbec18d4839893a)))) (q (q (q (w 0x1dc3fe42f585ea 0x23a61fa88e8930b 0xd3a4eec53704e5 0x2356112880911aa) (w 0x9c207cc33301f1 0x1eea530c28d00e2 0x13643d14cab8bbe 0x1f7428d4cad8f7a)) (q (w 0x289e11b8a268fbb 0x151a657c1251831 0x9641cd4cb18782 0x45a659c35d06c2) (w 0x1eba65ac0050c6a 0xa043b64cb78bba 0xde632783789973 0x15d2327c04502d1))) (q (q (w 0x2ddc3b6458f8b1e 0x32f601e82749977 0x1c9a2c7c2330b1d 0x9fa65fc4350866) (w 0x330e1158cc1853a 0x1e32662c3290ee5 0x78c65843298652 0x332606b8bd6998f)) (q (w 0x332e15181e70501 0x3336146807111a1 0x15d24afc28f12bd 0x10cc3c54ccf87fa) (w 0x1cac26c871e99a3 0x3356243864699a7 0x1a0c3ec831504e5 0x1d441bb87b899af)))))) (q (q (q (q (q (w 0x258441b87f499b3 0x336e2698518906f 0x2b4a66ec64915ed 0x178c3914ad3886a) (w 0x3386112878899bf 0x338e0f183250641 0x33961d1834904e1 0x338e1398ce30749)) (q (w 0xd2a673c36b193d 0x1840b3434b8562 0x1c004813a99d3 0x33b6017809899d7) (w 0x33661d087f519b1 0x1382677c4290145 0xbe40f04cf1935e 0x1c004814299e7))) (q (q (w 0x33de1b1826a99eb 0x58a67cc06302c5 0x13ce2798cfb8196 0xc8267ec0c901dd) (w 0x23643d94cff841a 0x340e55d84e09a03 0xc36186830f1141 0xe9466bccd71135)) (q (w 0x1c1e74d05861a 0x34261c38c549a0f 0x37a52dc33914b5 0x1a0c64c46318c62) (w 0x326632187c5109a 0xccc685c2cb0639 0xccc06480f29a1b 0x32687ca5b03c2)))) (q (q (q (w 0x16241354d118242 0x452689c0610466 0x1605880050c6a 0x2c60d181ab0e25) (w 0x3208accab0f2d 0x3456296863583ea 0x5e268bc2cf06b9 0xe040f0417980fa)) (q (w 0x46c4b14d19870a 0x1ed426c879e92c7 0xe4c13281628f3f 0x33fe67f80f69a37) (w 0x264a68ec18b0e89 0x136c25b4993844a 0x347e12b81e0896f 0x62c690c10102e5))) (q (q (w 0x337666e86ba9a47 0x1dc692c4b70316 0x1d3c03b8d229a4f 0x30da691c77d0ec2) (w 0x1d6c3a480770316 0x8943d94d298ef2 0x210457b4d2b8f02 0x8242a1484189b6)) (q (w 0x6543894d2d842a 0x7dc5f84d2f8316 0x5cc616876283ef 0x30b6335864904e6) (w 0x1ef43a98af30f45 0x34a2579c7810f66 0x1ff43b34d3195ee 0x33744d94d338f06))))) (q (q (q (q (w 0x34bc57c871499bb 0x34d603b875695f3 0x2102590c2251641 0x34c43a14d378866) (w 0x243a69dcc371a73 0x1d2a487c21f0af2 0x1b343ab4d3d830e 0x34cc28c8bdf1a62)) (q (w 0x213431188351a52 0x9cc59786650cd2 0x1b2461b4bdf965e 0x227c3d6874b06e2) (w 0x1e945ef877b0eba 0x210438f46c9965e 0x21043d0489f8e26 0x337c38e4bdf8ea2))) (q (q (w 0x65c0c887328e3b 0x65c0d4872e99bf 0x6440c5872c9a63 0x1cbc0ce87409a67) (w 0x10cc4a4419d9a66 0x1dc69b4d339992 0x1e5c69987b69a6f 0x34ce28883e70e7a)) (q (w 0x34fe38c89850e3d 0x35063bf89850f41 0x1e8c6a1c10f0f01 0x1e8c4c287809a8b) (w 0x146421a87289a8f 0x1cb40d387129a93 0x9745014c399872 0x34d469c4d4b955a)))) (q (q (q (w 0x13943a94d358eae 0x13643de4d398f7a 0x2bda6a7cd491a9b 0x1eda57bc75500ee) (w 0x354e28c8d518866 0x1ca43db851d0f65 0x355618b8bf08a3b 0x69c39a84d90e7d)) (q (w 0x69c3944d5799a6 0x354428a4d598e7a 0x2204579867b106a 0x2bce28887a50ff2) (w 0x2ac26adc11d06bd 0x33235ac1730d6a 0x12160b08167090a 0x12243b2860d1a65))) (q (q (w 0xab41d94d3381c2 0x6443b24d5d838e 0xa445fd4d339a66 0x1364669879f0f42) (w 0x14ac63a479f8bd6 0x357e1be8c5497f7 0x25f260dcc1b0639 0x11746b0c52b1026)) (q (w 0x126c0118b029ac7 0x11746b18d658642 0x25ea6b3cd330f2e 0x248c24d853f1596) (w 0x25ea6b4c45d0642 0x35a42968c1112f2 0x34cc6b3879708ba 0x2b2e56584ba9acf))))))))) (q (q (q (q (q (q (q (q (w 0x2aa24bcc979102d 0x1846b4cb2f197e 0x12ec51f848102d6 0x126c5818139078e) (w 0x14440f08923188e 0x120c49d448188ba 0x23f26b5c817077a 0x10c265826b0836)) (q (w 0x346238c3500a2 0x35ac2e181e105ae 0x117424089cb1ac6 0x1e5c1d883af0752) (w 0x3843068d670662 0x1e5a240cd330322 0xcd45064d639a66 0x117419a8d651acf))) (q (q (w 0x1fca240c4811ac6 0x358e036843b0522 0x1b044b0860d0f29 0x1ddc26c89850f8a) (w 0x34a23bbc7910f32 0x1b2c3248d350f9a 0x1e4628887a51aa6 0x9cc69f82911a81)) (q (w 0x1e56365866b0c92 0x211c69d816f1a51 0x354c36586c10c92 0x5be28887a50f22) (w 0x1b043c8cd4f0f45 0x71c59781730f8a 0x5a60b4816b01f6 0x1e665978cbf1341)))) (q (q (q (w 0x34a615681c712a1 0x34a45978cbf0849 0x1b043f188870782 0x141420b8d530772) (w 0x3402f816909a6 0x3345f8838d03ea 0xc7416585bd03c2 0x1ddc22b84610a22)) (q (w 0x1834228816f1a66 0x34a607081910902 0x12ec0b483b90a09 0x14fc006849900be) (w 0x14445ab832303ea 0x118422b8331019a 0x17c2de8d5480bf 0x34a419883a903c2))) (q (q (w 0x1ddc070845102de 0x18340c88d330902 0x5a61c68d5c80bf 0xc84694c53f0935) (w 0x34d41e28aca9a6b 0x2b2e288849b092e 0x35a24bcc9790b85 0x164c22386710142)) (q (w 0xf144a284bb077a 0x346b0849b092e 0xebc1d4897905ae 0x272c56583310762) (w 0x1ddc070851100be 0x18340c88d330902 0x1b2c3248d4680bf 0x7840b486718f22))))) (q (q (q (q (w 0x25e6306819102de 0xb2c4bc84511ac9 0x34cc2408777063a 0x19c24bcc05f0322) (w 0x319c13546718322 0x13c0248505082e 0x18462d816b0286 0x5bc0f080cd0ce2)) (q (w 0x1444228846108ae 0x34cc240877701c2 0xec4198860d0322 0x19c64bc83a9075e) (w 0x1e641de84470141 0x25141e3849d0976 0x2c0424d84970782 0xec41d786711606))) (q (q (w 0x1444306805f12f2 0x34cc240877701c2 0x11fc2e2405f8322 0x264458881e888f) (w 0x1e422e2c05b0146 0x2f22338cb2f0f2a 0x16c05183e50fa6 0x18340b78671038e)) (q (w 0x8242288457001a 0xb5c0f1820d03d6 0x144418e83211aca 0x1ddc02f8d67066a) (w 0x1204699819101c2 0x1edc640872880bf 0x14120b7c7bd0f46 0xef425d4417882e)))) (q (q (q (w 0x77460189828903 0x357c5f1831c8ce3 0x2ee424d477785aa 0x318448d853f03ea) (w 0x1e5c5e1852d03c2 0x1e5616a87770dfa 0x1bf43ca83351809 0x9b402f82d50eee)) (q (w 0x40445a405f9a66 0x1b040b746fd89ca 0x3c3a9416f8f8a 0x22223bbc7810f7a) (w 0x358c3db479580ee 0x1e043de87290f66 0x1e0c11287b48f33 0x22c665b87ba903f))) (q (q (w 0x1a7451f83d10785 0x40455d84cf0ea6 0x109406987a301f6 0x221c0ba898502e6) (w 0xfcc36586c10c92 0x1dc21987950a36 0x340a1e1c5330322 0x5d40b98d5301a6)) (q (w 0x1a9c44386490d82 0xf0403b8433084a 0xf0c24e84a70932 0x6443c087bd0f6e) (w 0x18d631a8a488787 0x34cc30683c30f2d 0x1a7602f88b08787 0xf0453c43c38786)))))) (q (q (q (q (q (w 0x1dc21987dc916b 0x288c5d585448fbb 0xc5c118800d0796 0xc5e1ae835f05a6) (w 0x34d22a2ca3103c1 0x1442bb893315fa 0xb1c11e8545026e 0xb4c19081f5001a)) (q (w 0x247c6174545863a 0x30b413a80fb043e 0x32fc28d86cb0cd6 0x24ce19081e3165e) (w 0x9ac09b8b270b25 0xab4118805d123e 0x151449981e106fa 0xb1c16981f5001a))) (q (q (w 0x176288831d0642 0x3ec5188531062d 0x146c365864902e6 0x78403b87b70866) (w 0x1e5c02e83310752 0x34cc02f83c30c1a 0x17634e80e10322 0xc5e2728be70a2d)) (q (w 0x71e1bf81c70765 0x22c419a81db185d 0x17602f83c300ba 0x151636084351701) (w 0x21143518a1d099d 0x136469c86450f46 0xd1c625817509a6 0x1a7621980770f7a)))) (q (q (q (w 0xdc422c45f0019 0x139426c8cb50f46 0x192436081731aa6 0xf0421286a7110e) (w 0x34406984970932 0x288c03b84330d3a 0x14443de83e70f6e 0xf0c1a3819101c2)) (q (w 0x22c4306805d093a 0x8f42bb405d80be 0x38603b8b2080bf 0x1e521e1c7810f66) (w 0x182402e469d87ea 0x1e8c69b875280bb 0xf7c25d49338f6e 0x324bcc4970936))) (q (q (w 0x14d421249839446 0x1743b24a1d8b46 0x29e66aa8b5680bb 0x229255dcc9b04d5) (w 0x21c2452cc550a5a 0x142e036850b0522 0x3a438cd0b03c1 0x5a45e1872d0582)) (q (w 0x142c388887103be 0x1cc42958bf103c6 0x2b2e306873b0e7e 0x1cb457ec16910e1) (w 0x1ce46b186fd0e22 0x1cec39f87311596 0x1cee506805d0c1a 0x1c445068afd0339))))) (q (q (q (q (w 0x67602e873b032a 0xeca39dc2630579 0x782565c1c3141e 0xa445ef4afd9a1a) (w 0x32fc59786c9113e 0x1444136873b1596 0x1b241568b108d93 0x352c5e183fd0582)) (q (w 0x2e8457e81df04ce 0x14ac5f881e3001a 0x1b264db87eb0c1a 0x1e62007c00f0ea1) (w 0x674364873b8c1a 0x1ecc37e8752913f 0x2bf40ce46fd8f6e 0x18942218d229623))) (q (q (w 0x3c5be86cb0c92 0x1b24306831d0582 0xab41d9836302d2 0x67444f81cb1622) (w 0x1df418b8742801f 0x1b24306800f0efe 0xab41d9836302d2 0x67444f81cb1622)) (q (w 0xd3c612867a801f 0x1ee43aa82250202 0xd8c00787830f6a 0x2c440b482ad0766) (w 0x1834364889f0396 0x98c1d9400f833a 0x345d08afd04ce 0xc5e4db87eb0a56)))) (q (q (q (w 0xa1465f8b2f0fe5 0x1cac38c87271596 0x18340ca8d2f0e4a 0x17b2395c183062e) (w 0x1724269826f10be 0xc6c183816b03c6 0x3241c5805b050a 0x34565857b0596)) (q (w 0x34043db87b303c2 0x2bf218dc16904da 0x78c07047b982d2 0xd8c18e83210582) (w 0x34340f082ad0766 0x1cac3dc874f0e86 0x3c0c1818b062e 0xe641d9400f833a))) (q (q (w 0x3e506800e81c3 0x6763a181030ef1 0x1d4a1c6c38d03c1 0x142c39443998316) (w 0x142e19081e30f6e 0xfec027841b0ae9 0x25431a816102d6 0x343c07782c90fae)) (q (w 0x7840648115063a 0x48c00642c9941a 0x142c0b482c88e57 0x283c0e1860d0766) (w 0x174007873d141a 0x283c16483b28ef3 0x1ca40b481c3141a 0x17439e8779032a))))))) (q (q (q (q (q (q (w 0xb043bb42c9801e 0xb241cc8779863a 0x109451685a28593 0x19a43ec86a50dd2) (w 0x1edc03b843304e6 0x2fc40f183b3050a 0x283c0e18a0d0a62 0x174007873d141a)) (q (w 0x1de4007c60d0592 0x1de2007c00f0732 0x17439e42c995f2 0xc5e50683168ef3) (w 0x3cc59280c905bd 0xc5c3dcc115063a 0x1b2242fc49d0386 0x1de418b8183141a))) (q (q (w 0x1de442f82c8862f 0x11ec32346c9801e 0x45418e849701e6 0x217c18b86c90396) (w 0xc5e007849d0ef2 0x1fac0e5831b0f79 0x72c24e8a5b136e 0x1ef437e87808637)) (q (w 0x1e643bc831b0d93 0xc6e18b860d001e 0x1b240e5849d0f71 0xc5c18d87990e7a) (w 0x3e02e800f0c1a 0x19ac443853904e5 0x2cc418bc6f10dd2 0x35943fc431b8522)))) (q (q (q (w 0x95c2d385398b7a 0xc7450783b3057a 0x1ca212bc1c304da 0xaf6306850b032a) (w 0xaf424e8cff04ad 0x3c30687790386 0x95e00788b10592 0x78215ecb2f04e1)) (q (w 0x22dc2e242c98596 0x25bc01782b3001a 0x5a40e587eb10e2 0x62c3bb450b8c1a) (w 0x14e42b945c58ea6 0xab41d9825904ce 0x95c0e5831d10e2 0x38229cc779001e))) (q (q (w 0x14e40ee81db0566 0x95c3bc81cb0a16 0xf0a070c00f1162 0xb041b1832103c6) (w 0x21c415986710766 0x3840e1873b02d2 0x183436441698ef2 0x22c2070c0e102d2)) (q (w 0x3e3b280e1001e 0x17400783370e79 0x1f343a4400f8c12 0x49449940e1929e) (w 0x30bc118891f026e 0x229c4db800d0c1a 0x5a60078779066e 0x5a445883370fe1))))) (q (q (q (q (w 0x71a0b4c00f0ef2 0xcdc3a987291836 0x5a40c581950e7a 0x247a007c00f00ba) (w 0x150a02ec231024a 0x9c20b4c1ed042a 0x70c1d942579046 0x3c3b243c386fe)) (q (w 0x142e0038140801f 0x89454888f31635 0x1c4c21d87508a73 0x1d342f187468ce3) (w 0x1bf62bd8a448d93 0x1d3c3a882910a71 0x16dc64a45398e26 0x1bac11f45b78f46))) (q (q (w 0x14e633885388dd7 0x14e428ec3710a39 0x145c36586c51152 0x1ef461c87811a72) (w 0x1cee613800c8a73 0x1d1e0bd817f0236 0x1edc3d988a91029 0x146c3de86c50e52)) (q (w 0x1d1a3bccd590ea3 0x1e6600787eb0362 0x6040f080511a95 0x7d40f6800d11c2) (w 0x1fac18e83210596 0x9ba3dcc00f0a56 0x20561488a7511be 0x1c643898a970e3d)))) (q (q (q (w 0x1b043358847102a 0x16f43d285170d96 0x78c6b2845108ba 0x1fe43db831d0642) (w 0x1ee43cc8c390a22 0xb042db48238c1a 0x359418e892308a2 0x1ef43a9878107ce)) (q (w 0x14443dc8823093a 0x32fc3a845b78f32 0x16dc3cc860d1872 0x1e443ef86cc8b6f) (w 0xc7449182c10f46 0x1ef43a9878107ce 0x30e428885b7093a 0x22fc3a345b78f32))) (q (q (w 0x6023a3c00f0362 0x9cc2bc80690d02 0x1a0640a829114ea 0x1a0469a80bf0c69) (w 0x78c3358729102a 0x145c18e83210d96 0x3c3db81151a72 0x32fc52846358c1a)) (q (w 0x2c9429f800d1742 0xf9c18e83210932 0x12743de87530f02 0x292c30685110c6a) (w 0x18d63a38c390b6e 0x354c39480711115 0x139424c83c1197e 0x12743de875307ce)))))) (q (q (q (q (q (w 0x1d1c61c86350a72 0x16dc458860d0a22 0x14441f38af28a73 0x18d603c817e8b6f) (w 0x1a0603c813102f9 0x319a3a3c9b70019 0x16562ca85930832 0x5fa3ccc5df0f2d)) (q (w 0x6ec51587b99712 0x1cea29cc539001e 0x5ec0bf80491456 0x3c29c81b70e77) (w 0x3c0d882ec8a73 0x205608d817a8fbf 0x32fc3bc48238362 0x29e23bcc51107ce))) (q (q (w 0x1de43fc885f8a56 0x1e7c4ac87a28ef3 0x13043d1479f8f7a 0x14543608871908e) (w 0xffc539879f1aae 0x115c2de84bb0772 0x12644f7849d08a2 0xc8c3068cbf0ef2)) (q (w 0x3ec08f801f0042 0x208c3ef817b02fe 0x3c288826d0362 0x1de629c8335066e) (w 0x126c4bc853f088d 0x1e7e0988c46888f 0x1f7e22e8d6b1821 0x1472411c3b10a71)))) (q (q (q (w 0x1d4433887bd1a72 0x14441f3885f0f02 0xcdc3bc8c39066a 0x22228ec60d0a72) (w 0x2dec4e546718092 0x5fc02486710012 0x3c136851d02f6 0x2dba28ec8230ef2)) (q (w 0x27ba0fcc00903f2 0x504006875188ba 0x1fe40bd817f0092 0x1de4411851d03f2) (w 0x14e419a800f04da 0x22fc48c800c8a3b 0x222e0dd84708ef3 0x1a0634088850019))) (q (q (w 0x22de0dd889f93be 0x205c1de85930b6d 0xb5c0bd80bd0b86 0x277c1368245001a) (w 0x147444588b70376 0xcd4306885f001e 0xd2122c539066e 0xfa604c809f07d2)) (q (w 0x14740dd86350489 0x111c5b74245801e 0x1ee416b84611502 0x14e419b8511048a) (w 0x916007851d0376 0x6ec12281f90f71 0xcd4007826d0a3a 0x27543d141f98a72))))) (q (q (q (q (w 0x111e0fc8114848b 0x14760bd867102fd 0x5f4020838d0909 0xe3645f800d0236) (w 0x3c1368a4b0a39 0x7e4458882303f2 0x6ec4ef838c83f3 0x12746a88aa4871b)) (q (w 0x2f424d84970782 0x5fc44280690f4a 0xe3422387b902f6 0xcd40fc81bb0c1a) (w 0x144429c8331066e 0x1c439441f9801e 0x1076134841c871b 0x1502223c26d0ed5))) (q (q (w 0xa7463f451d8702 0x15060d688be8a73 0x263a2c9c1af1231 0xac468945b7858e) (w 0x1dae17d8be48ce3 0x16fa411c1dd1809 0x6dc0bf485f8a56 0x19c61c286709117)) (q (w 0x210245bc1a312e9 0x10d421148418316 0x5ec5c6817e91bf 0xec43f8491990d2) (w 0x11dc1de8a34923f 0x452233c40108ce 0x45248fc1f9123e 0x32499c1f90fe2)))) (q (q (q (w 0x31840bd812b1056 0x24cc08a82d517c6 0x20ae0fc800f123e 0x3402583ad06bd) (w 0x60418e82d3184e 0x4cc5c38bcc923f 0xc74169891f02ee 0x7e400783b10642)) (q (w 0x20ac0fc89191056 0x7d443a4177801e 0xdf463088a506ba 0xb5448d831d17c6) (w 0x3e00781f902ee 0x3a0bbc25d03c1 0x3e30787ab0c12 0x133426582d71749))) (q (q (w 0x28ac3a341f98b8e 0x20ae2c9800c84bb 0x1fca43ac37f1591 0x99c5fc47f3886e) (w 0x1d34082879c9233 0x1e760f388788e9b 0x2fc243cc2d30019 0x2c2c3b6491f83e2)) (q (w 0x1c8469e875c9267 0x3c3b6494f95f2 0x25d626c8516801f 0x21624c7c2d51161) (w 0x1eaa2a6c54f0a9a 0x240424b454f8eee 0x1fca3bbc45d132e 0x117426548598522)))))))) (q (q (q (q (q (q (q (w 0x26de26f89ba932f 0xefa4eac371192d 0x12744f34a0d9426 0x7e4494897a93cf) (w 0xc0f24a1388ba 0x7ec325866d0cb2 0xd3c13a824d05ce 0x199c11288091326)) (q (w 0x43c3218645109a 0x7ee26d87a28007 0x136c4b088491561 0x2612173c105049b) (w 0x782001c0770006 0x22945f1464b8456 0x22c430487f10752 0x2f8c1158c5e9093))) (q (q (w 0x212458583af0752 0xa6c1644849801e 0x3c458831d0542 0x32043ed87fc8593) (w 0x20c62387650f46 0x8b413f89db00d2 0x1edc3c0872903c2 0x2f1c0f387f90f7a)) (q (w 0x183416b82cb001a 0x60c0078c891092 0x182445882c90766 0x14e40f047db863a) (w 0xc7416b82cb001a 0x22c43ed832103ce 0xb2600782c91912 0x283a3edc1e7178d)))) (q (q (q (w 0x276c5bc48a583ce 0x327a4c9cc3504fe 0x320436586c30c4a 0x1edc3c087290eca) (w 0x344c987a30f7a 0x183430488b10fd6 0xeac64483631092 0xeb43fc873b001e)) (q (w 0x22941904a2b8592 0x183c39d8a2b129e 0x229616483ad001e 0xfa2515c07b18f5) (w 0x1ec13f804515fa 0x22c43f5800d0a72 0x32241d6832103ce 0x229400782c90756))) (q (q (w 0x3c585860f0f56 0x170c23f89788593 0xeb62308a8105ae 0x8b43d18ba30ec9) (w 0xebc006899311f2 0xcd419881e10762 0x1cf439481a702de 0x18243fc800d1326)) (q (w 0x14e41d783370c1a 0x22c43fc83ad001a 0x3c307878103c2 0xcd419b83311092) (w 0x1f7c3fc416f8592 0x1714296848519ea 0x7843b2822f04b6 0x292419180850582))))) (q (q (q (q (w 0x240f7828104fa 0x2124007860902de 0xcdc1d883af0662 0x5be16483a9066a) (w 0x8465f898d1129 0x1ba45f4800d00fe 0x1ecc2bd85671166 0x8bc29887bd0f6e)) (q (w 0x9f42938be3043e 0x7c448f8bc70502 0x3c306860902de 0x1eac1648335075e) (w 0x16f44e5400f8c1e 0x337c698875882df 0x1dd40d487308593 0xcd62db8bc28663))) (q (q (w 0xcde16a89690a5a 0xea616a89111235 0x5ea2b3c12f066d 0xb4c48945b7835e) (w 0x1f7e61286888b8b 0x2572424c1b510d1 0x2fc52448a58102 0x180426748f98646)) (q (w 0x14b402986ef1922 0x18064b4835d06c2 0x7840f3827b1471 0xd841c183870092) (w 0x9ee16a8237183a 0x180600582d50c01 0x2342488c3a91161 0xd841ae821f06c6)))) (q (q (q (w 0x4bc0928740923f 0x3140e080ee92bb 0x28b668e8758931b 0xd8251ac4db12c1) (w 0x291611b898f931e 0x276a528c23b18e5 0x7040b04a75850a 0x8e4169836094f3)) (q (w 0x2f458187f89523 0x68c0cb8740954b 0x13e42664a2d945a 0x3cc46780ee9593) (w 0x2bce680834e919f 0x1db414784db0815 0x14dc41f440b8f02 0x10ec18d85358a6a))) (q (q (w 0x164c0c0872900d2 0x14de007878d051e 0x191445486a31439 0x20fe219898500ee) (w 0x1e0414785370eca 0x102c3a987af0eda 0x3c3c689110f46 0x1fe44588c470f6e)) (q (w 0x22c416b89128817 0x102e205800d0a6f 0x79c0f04911948a 0x246c461822b143b) (w 0x3445888a71506 0x1532488c40b1222 0xe8c2d1836706ca 0x1b14345854d9152)))))) (q (q (q (q (q (w 0x2c0a522c51b0d96 0x2584360884713fe 0x15411d87b293ff 0x114426283f307ea) (w 0x1ca44238b0300b6 0x2be628d86b10d82 0x1f14341854d0c89 0x129c5618c208a9b)) (q (w 0x126440e809e9623 0x16c588873d0382 0x153414282990e52 0x10cc3d787c50d06) (w 0x344254481d893a 0x194434c86af0c3a 0x1d424c83cf07a2 0x127440e87cf0ffa))) (q (q (w 0xdc007878d15f2 0x135c21987af0bc6 0x27fc26d875309aa 0x102c43d8765021e) (w 0x1edc48887810ff2 0xa642a640758f46 0x1a403d87fd0e52 0x27fc26b84d500ea)) (q (w 0x1edc3d18433021e 0x1e04007878d0f5e 0x1fe443d87651222 0x1fe44588c470816) (w 0x1abe16b8a6280eb 0x79c17e80e90689 0x1fac54083230182 0x1fe445882d708c2)))) (q (q (q (w 0x102c03a8911801a 0x180419b4075801e 0x136c4ff87f88817 0x49409b87530f46) (w 0x180603a80fb0f6e 0x20fe3b6828f107d 0x3ec3fc89ff0f45 0x1eba4ffc7b700ea)) (q (w 0x46c3b28781107e 0x1e8c4ff84db0ea6 0x3c3c680750c02 0x1afc210483f8f6e) (w 0x126422883c1098a 0x1e04522849d092e 0x1afe3d183f50866 0x1e043e7881d12cd))) (q (q (w 0x1afa3e7c4330eca 0x1ebc3d9883f14ea 0x1fe4027800b01f6 0x1edc007878d0c02) (w 0x27fc03a84d709aa 0x15344c246bf8f46 0x1e8c3c0828f0866 0x344609454d8eca)) (q (w 0x10cc39e8a45094e 0x79c0f087cf1a1a 0x9fc14182851952 0x22c435f854d0eda) (w 0x135c3a9811b0eca 0x1e8c4ff84d509b6 0x14401b80fb0f5e 0x1fe43c0804f0092))))) (q (q (q (q (w 0x3c3c680750c02 0x13d447e454d8f6e 0x22c422e8a1303f2 0x313c30841f98a5a) (w 0x49c0fc85770a5e 0x18043fc854d0262 0x3c2888051009e 0x2a9400641f980ea)) (q (w 0x1d9203ac07503f2 0x65c3a987290ef2 0x1d40c181a30356 0x2f2203ac00f0f1a) (w 0x7e623483bb08ea 0x60443d83a91602 0x1ec56744758016 0x153614f81e089eb))) (q (q (w 0x32300c5c50019 0x181419a46bf9522 0xb541b082390a5a 0x7e60fc8b02866b) (w 0x31f23bcc2a50fb5 0x2c0a3e7c23b0b4e 0x2e143fc46ff8dfe 0xa940f3827c8fb7)) (q (w 0x20fe03b8808903b 0x324ffc369069d 0x120c40b4337866e 0x284e16b87eb0b86) (w 0x23b2522c60500e9 0x2f42e348ed8262 0x13c54e4a638176 0x1c4253ac0510092)))) (q (q (q (w 0x1412548c1ab0352 0x68438d4a9d9252 0x102a058c0b10e8a 0x18143de41a188ea) (w 0x6843c081d70817 0x1ca414688b10b5e 0x1e8c4b980750b36 0x3c3c6876d001a)) (q (w 0x11d603c81808343 0x3443d800d0342 0x2c48885370343 0x6020d0c00f0342) (w 0x1fe229bcb8f0096 0x6844588911988e 0xe2469387528343 0x25a416a87b306ba))) (q (q (w 0x339a4b4c00d066e 0x190c2058aa5909a 0x1e8c4b48781130a 0x6843b2819700ea) (w 0x22c43b6800f0f1a 0x1ca2488c8b11222 0x192410f89a909ea 0x2ac41fa86bb18ca)) (q (w 0x1b0c3c84969821e 0x1ecc11d8aa509ea 0x65c3d184d912d2 0x18143de836b0eca) (w 0x1d4007878d0f02 0x14b458481e089eb 0x23c44c983fd053e 0x22c419a84f50ff2))))))) (q (q (q (q (q (q (w 0x1d400689110ef2 0x1f6c45841a18342 0xd320d0c1a1066b 0x1a2433d83a1138a) (w 0x1de6011849889eb 0x76c18f8c2f05bd 0xb7e2ad8bab03ba 0x110a18fc0091715)) (q (w 0x1e0459488271132 0xd823edc7290f7a 0x21840f04911846e 0xb2c2ea4861968e) (w 0xb5c23085c68bab 0x238446e818092d3 0x2b3e1fc84ca938b 0x60257cc47b01e1))) (q (q (w 0xa3c42e4b118176 0x117c3f3485d8fea 0x2b3e567893a8fcf 0x255258dc28f0b3d) (w 0x4bc4364b2184ce 0x275a436cbcd05aa 0x2426494897b1212 0x2162310c4370c41)) (q (w 0x67c388485980e2 0xef422d893a964b 0x66c0d28712964f 0x2c96592872c9653) (w 0x285a3fdc4630ff5 0xa644de4a178262 0x2d1e1bb88ee937b 0x30225bccb170f7d)))) (q (q (q (w 0x15ec2b44b7b8532 0x1dfc5a387829703 0x3325c3c7430efa 0x4bc4904b8b8172) (w 0x3dc17e80ce971b 0x21c43414b8f81e2 0x2e8644b876c90e3 0x1eda592cb291649)) (q (w 0x9fc3b68ba3851e 0x66c3a14ba5850a 0xca43b747318e62 0x2ee63458c928edf) (w 0x1e143c489c30f1d 0x1c4a4e1c78b0e8a 0x1302389c1930312 0x2ba41e74bc9821e))) (q (q (w 0x105a5e6c1810932 0x65c3c644178892 0x1e9c0cb878897bf 0x1c960d5872497c7) (w 0x20c25f2c0ad0cd9 0x1d82418c57b06d6 0x1acc5584be397c6 0x1c1447787b68d67)) (q (w 0x66c3a44be7908e 0x6143ac4bf98e6a 0x1cb20c2c7450e66 0xdc46324c03831e) (w 0x1ce21b8c3f5020a 0x9ca39cc7890352 0x1c245584c05998e 0x1c26459884707ea))))) (q (q (q (q (w 0x5ec4b18b6b1541 0xcc40d5871912c7 0x1db2550c7750306 0x24a42864c09853e) (w 0x3046510852b0836 0x26ea1b8c22506e1 0xeec282413f827e 0x26d425f4c138772)) (q (w 0xfd411284430ad6 0x110e45988470cea 0x1a0c22181d70f4d 0x75e1b585af14ae) (w 0x1e9a044cae90111 0x151428c44438e4a 0x1c9621a80710a8b 0x1a2441a8d4f0f55))) (q (q (w 0x6024daccc514a6 0x30860a68c1b96ba 0x14245a4885502f5 0x14246108c259502) (w 0x6b46124c219502 0x182c6104c258a12 0x319407d817a9843 0x1ecc1b583f5044a)) (q (w 0x75c1468729035e 0x166c2698c210eda 0x75e3d1860b0a12 0x2a4439b81a50e41) (w 0x60c6128c6d1523 0x5fc08d80889843 0x30e60c18c2d82f6 0x313e3d98d011941)))) (q (q (q (w 0x3ec3d18c5b868e 0xdac0eb8c2112e6 0x75e3c6860b09a6 0x15c41e785bd16a9) (w 0x141420d84111442 0x304c24b849908ee 0x309661287a3136a 0x26aa616c1ad1859)) (q (w 0x28842b883cf0b7a 0x11dc282841b0822 0x26ae60984970932 0x309461689b50f45) (w 0x324d5c9ab0a12 0x6bc2c9c59315d6 0x2a0430585091356 0x164c61c41d783ae))) (q (q (w 0x14240eb81831842 0x18343c68a810c16 0x164e0d787b883af 0x2a720ebc1d70f79) (w 0x26ae510852b0836 0x1a0c3428675027d 0xd344138a52827f 0x1ae427a8772904f)) (q (w 0x1bec5588a53061e 0x1eac55287b30d0a 0x1bee1b58765021e 0x1d944dac1970f55) (w 0x1bee26986fb153b 0x1e32610c0770ed9 0x212c5e446fb8df6 0xdac3b2884b821e)))))) (q (q (q (q (q (w 0x10442ba821f0f1a 0x114423b85050836 0x75c26986fb092e 0x1ef430687a30c16) (w 0x1886310872883af 0x2c5a37dcbe71561 0x1d4c24a84fb09fa 0x15ec4e889b108a2)) (q (w 0x1edc1b587b307ea 0x26c60eb84d30f1a 0x13ec27e8a05077d 0x2f3428583ce984b) (w 0x2152285c4991726 0x6cc0bf817b15d2 0x2a142f8450b8a16 0xdac3c64855869a))) (q (q (w 0x211c312870510aa 0x1d940878bc90d76 0x1144230850b150b 0x26c4296892912f6) (w 0x26c63d1834709a6 0x125444383c10841 0x274447784510e0a 0x1eac3db87b30866)) (q (w 0x2bae0a68aea892b 0x1d943d98be71949 0x75c4d886109727 0x28425f3c60f1363) (w 0x167447983db0406 0x1c2436086e90a2a 0xdbc21985330af6 0x20143db87b306da)))) (q (q (q (w 0x2f9c00784950f56 0x1e8c4d881d709a6 0x11441f986268407 0x288450689d90af2) (w 0x2a7c382436d89a6 0x804071832e86df 0x51c52b82ef0b02 0x62455780e114a6)) (q (w 0x1d94324863f0e0a 0x2a5c28586bb108e 0x11442308309027e 0x1d4c24b8805020a) (w 0x80c1a384d31822 0x1e341b581d70f6e 0x1f341008be481c3 0x9aa071ca5314ae))) (q (q (w 0x244c0ae815b053a 0x3c407c83c703c2 0x1cf40188aa314b6 0x60c0c9818f0e52) (w 0xd3416082e901c6 0x1aec10f86490c4a 0x125c2288bc91096 0x2a041848ac10b5e)) (q (w 0x134c1b5810f027e 0xd3c4c884c281c7 0x1c343828625108e 0x15e42c080e30be2) (w 0x38e087836b09a6 0x43c071836f0be5 0x2014540850b0eca 0x38427d84fd06da))))) (q (q (q (q (w 0x134c3db878d06d6 0x38610181d7068e 0x38e5e68aeb00e9 0x2a940cb86c312c1) (w 0x1e3440280e30eca 0x304c4d587ab0f6e 0x75c26980e10a12 0x38e30780e18406)) (q (w 0x26ac07cc00f1009 0x80c07080e3027f 0x10bc35440e18f46 0x2ac2071c46b0856) (w 0x327a0ebc8ef10a6 0x9ae3218203909a 0xba60c880d51895 0x26521b6cb950ec5))) (q (q (w 0x3843de436f95d2 0x65c4bf899881c3 0x142e5aa876c892b 0x300a2c0c51f01c1) (w 0xdac62d459d8312 0x46c0068b490f1a 0x15040d6817b01f6 0x2a940cb896c8c4f)) (q (w 0x18fe3c687ab0eca 0x1424269849d0c4e 0x304c23e84bb1356 0x189e3d180e10b02) (w 0x1db41a8836b19c1 0x1c1404282c110aa 0x211c0068bbb0c4a 0x46c26088050d76)))) (q (q (q (w 0x6b40bd817f01f6 0x14b4542484b8a5a 0x114423087a31096 0x212e25d852d12f6) (w 0x1bac07783231175 0x16f40428019003e 0x12c0a88b01001a 0x15c42ba817b02fe)) (q (w 0x12ec1a381ad0a82 0x1274269863f08fa 0x212c3d184110836 0x1414609850909a6) (w 0x189c2c080e108fa 0x6040a6817e82a3 0x3422889ee8a83 0x18343db46278982))) (q (q (w 0x211c36085150866 0x46c08c87a30c4e 0x70c445817b01f6 0x18fe30681508c4f) (w 0x15ec21987091315 0x18fc3db87b31726 0x304c23e84bb0c4e 0x160428481510f56)) (q (w 0x1e8c26980e1093a 0x189e2bd88e881c3 0x5440708581027d 0x4fe1fa894281c3) (w 0x5460cb89571331 0x1d4a070c0e10f79 0x201427a858186d2 0x38231fc4c10d72)))))))))) (q (q (q (q (q (w 0xf1c49346eb8c0e 0x1e340d187528e13 0x1262429c7ab1097 0x21565e681411a0e) (w 0x274a445c60501c1 0x15041fa849900d2 0x1e9a45dc4d30f66 0x22ec3d147398e72)) (q (w 0x1ecc17387aa9177 0x1d4a474c7b70ea6 0x23a43d149579076 0x23a644586eb10a6) (w 0x1eac1fa89fd12c1 0x23a24b6c7b70f66 0x22ee24b84511176 0x1e1c3a581890eb9))) (q (q (w 0xf043e0497f945a 0x2ac435b84990d46 0x1d943d9810f07ea 0x2f7c3b247c189a6) (w 0x1d944da878c9317 0x22ec37587c09323 0x3c2375c7a31116 0x17ec51047c1818a)) (q (w 0x18fc08287529177 0x22ec3c6849708a2 0x265637580e109a6 0x3844ccc4ff0f55) (w 0x281c2834995932a 0x26c6510852b0836 0x3844ca86070f35 0x27f61dc8a7a932b)))) (q (q (q (w 0xd1c42aca8110a9 0x38437589b113fa 0x1e32506c9950a22 0x28343d18c3f0c7e) (w 0x134c4d8849708a2 0x265428886eb01c2 0x181457480748c7f 0x283645d88050a82)) (q (w 0x2912510c8bb01c1 0x288440285011482 0x265437580e10c7e 0x265611d876c8c7f) (w 0x384510c6070f55 0x1e140d18748948b 0x22ec4fe88548e93 0x384375863f145a))) (q (q (w 0x28345228511068e 0x262c07086eb148a 0x1b0231fc63f148a 0x182431f46eb9802) (w 0x8bc0f0463f81c2 0x2156686896f0aea 0x21543b6828f12ad 0x1e343db80750866)) (q (w 0x23a44d887ab100a 0x27f425d888b09a6 0x147c28384110836 0x215631f847d01c2) (w 0x185a45dc0e11332 0x4c34d81130222 0x211c3b489f31562 0x250428a86c1110e))))) (q (q (q (w 0x1edc29983f50866 0x1d92009c8050f66 0x1d41fa802502a2 0x44644a87b30f1a) (w 0x145442d834910dd 0x111c65f8a9112b2 0x23f40348b8908a2 0x1d92089c4d30a82)) (q (w 0x145c3658649130a 0x54626981131a62 0x250403485411689 0x5443c4878b07ea) (w 0x4c1d681110eda 0xf441f583ed07be 0x127426984890976 0x222c31f87d708fa))) (q (q (w 0x38442a850309fe 0x943b640139176 0x211c5e487650226 0x145447e86c108a2) (w 0x1edc1d680750866 0xf7c5d688050f1a 0x127426984bb07da 0x22ec00987d708fa)) (q (w 0x140c27f888b0c7e 0x4e3d180e110aa 0x4a012ccc50749 0x29a009c0e10c12) (w 0xa78206 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,2312459644815663473045342135779359),(2,25087350714439489479065606),(7,1581239),(8,747804643539490373091471999016),(9,1094496220117393467),(18,11806735945873540644896),(22,7969898751338826858631),(25,896308694488260742),(28,10588913034053053308957),(46,869297544030822539),(47,1058470170803527819),(58,1080990366688133217),(68,7969961809429587419274),(83,32342160285446053338259473),(87,6368958884011645846577117779017768),(88,864776900026572833),(113,34457964928234882538807314),(124,1884353),(126,1841989291971141638),(127,15089576277628300705802),(138,1982678),(156,837756402579759239),(158,981886983952629915),(159,13356005721448725102683),(174,121508719665298),(180,1040455771018895529),(183,8966158076145764294791),(187,130304208887976),(188,720663361889640583),(194,7084261378817700397089),(206,8043618171433854951451),(208,1035928529945018465),(227,7121285486749087408273),(234,18943669410322057190275958781503733807),(235,37783101309053563839152154),(236,222104838832168),(251,72544072590553387317395590),(252,8929260079450915225734),(253,119853277749277),(257,1032515439619671655611281924127),(272,32340684347767820887670790),(290,940939013525822806082506416157),(292,18438037404183536125165574),(294,34156102444244241811218458),(295,386576056749472643801173466243810168381466),(296,14020088496554242351149),(299,14508844018487257410519054),(302,8523224525001301680266),(309,710651029405472784137509625887),(317,9335146978823103701131),(329,1842034374364004401),(330,1288114707726852110),(350,11142545068429752524842),(351,8855301946026721869968),(354,4317051569790614159411),(356,864778000075071521),(366,8929070911221921120426),(367,4908937405731013590832472214782098),(371,34156102444244243623182365),(372,34155733486824979280683033),(374,720663362090909830),(375,114859759342597481028821024),(376,940872212995096054234085949512),(378,103916131229862),(389,37781330205429361757511722),(390,2103176548773827706911),(392,1751930493697449994),(395,13614161041142954975246),(397,34155991790795351010713614),(399,1089990971020664967),(404,105563317280823),(407,2103172047373022330904),(408,7084387477404552478753),(410,15436243078),(411,623995230529717794923883937926),(415,105565532872871),(416,105565532897432),(417,19647110820272602746191886),(421,72845455256526777952116878),(438,8855491084563197567006),(439,534855084408654759800486330503),(440,37782879880570133010571293),(444,37478951172067865624117276),(454,9664061455),(458,1135012671898730652),(459,131957033410728),(460,85768416796703),(463,19647258430254539801411598),(467,309519165923762277076787503121),(468,8966153550553756844166),(475,220457719136328),(481,7121285486749087408281),(484,1040455772226904199),(494,1044962122311319761),(497,1008911880251637793),(498,14430118089),(499,123159664853081),(500,435805674616520401644369838214),(512,1053962723422060682),(515,1630361895557636173),(516,12987070839973862924320),(517,1974396),(522,62871706699349633019265160),(523,9298167940976811319440),(526,138554573168781),(528,1504261105521393734),(540,111234162421339913628229664),(543,132505379938449),(545,8634085111984552419361),(547,1080969473349263407),(548,123159598211216),(550,131956429430928),(551,7969898769480768716945),(563,73148646149317537614151818),(567,3732416480631746550397719739105311),(568,87971601817745),(570,87421510361227),(572,133605831123122),(576,1008925627301560472),(578,465519862336850895076083253388),(582,106397794988025603334340622),(586,240188176272882659873069162527),(602,123709622419609),(603,12765628837499559469085),(604,123159866687693),(612,133055739748507),(624,1837537373954220104),(627,37480131907821365445066780),(632,139103053766856),(633,66196547657538609962229900),(634,129361814499863264477052954),(640,139103053611165),(644,1135030266232520860),(645,100617260425262),(647,9298167940976341516444),(654,102816485187731),(666,3874280170224311721998),(667,8080520683829738029195),(668,96218878451851),(674,29319845686892974311612430),(678,1085466478122492072),(679,76170591614821955839197215),(683,1080992019110232231),(684,128108541436072),(691,76171292789272191763210379),(704,85766269542459),(705,33853944816841031007174696),(706,37480722275694266527842348),(711,1058458625931436205),(713,87421711696017),(714,76171182140358783877128334),(718,702645109115854879),(723,1135036313881682090),(728,4612203982417885093917),(731,87421711761553),(738,8486344547653704114310),(745,1139544311555596466),(746,8966135550450710536373),(747,138554908754137),(748,16443400371),(756,1837531326975754294),(768,8486344547653704040582),(777,14020088509750865256508),(778,1053944579265749130),(779,216055242899462),(780,164380478373928),(781,222652312666118),(782,224851335921670),(783,224853617901608),(784,43525941701110663804837920),(785,3514655),(786,3547451),(787,109412398870107955571154991),(789,3318029),(790,3481873),(791,3318037),(792,118477903405421912725274630),(793,3318039),(794,87971601719435),(795,3318043),(797,3416349),(798,3514653),(800,3023135),(803,116560246309013),(804,3547423),(805,842272098110234792),(806,1657386792259166225),(807,66497856824778177679360139),(808,216059672625224),(809,1801502529956790326),(810,56826413437437686706446470),(811,3186983),(814,3350823),(815,3186987),(817,1445681871819456526),(819,3481903),(821,3547439),(822,34456378341592113233592338),(823,13355929156955920621615),(824,8892389092256384262289),(825,213310893555784),(826,3383611),(827,2744635),(830,1711498158918041660),(831,65893947393870761792094364),(832,986376289995858054),(837,3547457),(838,3187043),(839,34154552751076428336021521),(840,1819516928466272310),(841,218258695880776),(842,3318099),(843,222656742391880),(844,224306009833544),(846,279806791223248859705035194399),(847,37783101309053013345042446),(849,3481935),(850,3514703),(852,34457559077345613054541842),(853,3318105),(855,1094498968963309715),(856,436897544447148049),(857,1445714310432776218),(858,32342160285446053338234894),(860,3514715),(862,1085496717980950733),(863,71031291808897980798419078),(867,34155991763778153507848224),(868,126458199769116),(870,11585118278274758623261),(876,2974017),(877,2973999),(878,3948044635120968810538),(881,1085494518957662409),(882,1040455771153162409),(883,100617260490887),(885,1589829498441433102),(886,1558304301049856026),(887,1099011914909311159),(889,3383667),(890,9335147005214604058805),(891,1679904787778666545),(892,11806208973589243494429),(893,72540161344831921641193498),(894,309519165923789306921090285597),(895,8486470648443270488198),(896,8633918497494601515146),(897,1053958323832209555),(899,3416445),(900,968386083560824967),(903,87421711761561),(905,702640711069343775),(907,864786795631353905),(910,126458199670800),(914,3579082722150455705617),(917,986374640459923590),(920,6862891440529069260833),(924,8634085138375918829601),(925,101167351988383),(931,1040432681274458250),(932,8043645193034236903457),(934,8486484144393913065499),(936,1094495120403849351),(949,12685074613),(951,864791194214334521),(955,1094503917168582871),(956,118761685573767),(968,12987642854854053601312),(970,34155733468821026131673119),(972,1753203),(974,8670811988390934077609),(975,1094495120403980427),(978,1135030266030686301),(988,87971601727633),(991,1094495120471548102),(992,7969714102104837218440),(993,14832836817),(994,3383583),(995,2629919),(996,123709488275666),(997,1292568831210160160),(998,10551947470165694996502),(999,1135036313881665675),(1000,1292568830941724704),(1001,1008925627771396248),(1002,1094503917638443206),(1003,119311441690777),(1004,3383599),(1005,5111627780968255217481633575067680),(1006,34155733468806181718056982),(1007,1445717609303179296),(1008,12282380345),(1009,1080990919330169030),(1010,119311240405195),(1011,990912328974688403),(1012,71334740879533037279838348),(1013,133603012305043),(1014,8966158066798841749651),(1015,1058448728514674830),(1016,133603213639863),(1017,309519165923618152542258733070),(1018,11806425149669892284448),(1019,2482463),(1020,1884374),(1021,1094495670428229779),(1022,10551947470165694996494),(1023,86441775180659589822799886),(1024,1491031),(1025,1753270),(1026,1884342),(1027,990912328101912715),(1028,11142315338119512449038),(1029,129758144315435),(1030,1044962120431952007),(1031,1094477525801844870),(1032,123706803478673),(1033,133605831139541),(1034,87971601817739),(1035,138554908508345),(1036,309519164374091654748703113254),(1037,109962371203209),(1038,1085468127255675049),(1039,9298212957725321977899),(1040,1062978716488294539),(1041,76171292807286590339997865),(1042,10551974489564368805902),(1043,309504657079788838461712367642),(1044,443220316574990212290379595807),(1045,716158662213771398),(1046,1080990919330029743),(1047,19647258394216945615552526),(1048,106692315775975039995224123),(1049,1139513522008596634),(1050,3514721),(1051,34155733486830477442932768),(1052,1585386373430124576),(1053,29319845686888028321480733),(1054,2744623),(1055,11142315338119512449055),(1056,3579078221848289452046),(1057,37783211921949166198521888),(1058,986406530055225478),(1059,3383643),(1060,842260551761551505),(1061,105563586043937),(1062,3416379),(1063,2580767),(1064,102814874558598),(1065,123158188490785),(1067,87421711769734),(1068,4612194984013112664081),(1070,34154552733070276633559054),(1071,1099011915513651410),(1072,7121253956603356496011),(1073,127005875388591),(1074,3481963),(1075,123709622239385),(1076,102815075917971),(1077,103366643826827),(1078,8965959893569145757830),(1080,1445775333328044058),(1081,120411020517523),(1082,986394433816969373),(1083,102815008776326),(1084,842273747645841542),(1085,96217939001483),(1086,102816082550923),(1087,1062978718233223343),(1088,1094504467595583658),(1089,19647258394225192422604814),(1090,120407261962387),(1091,3383631),(1092,4169401058205691543566),(1094,3416411),(1095,2744607),(1096,2951794321361710825489),(1097,1085494517078286505),(1098,1044962120432017583),(1099,1040432130981970062),(1100,1134992872366907451),(1101,19647110820264355939139598),(1102,66196252509633430609363084),(1103,120407261962385),(1104,1771099121151472033814),(1105,118211795427475),(1106,96217938993297),(1107,102816686727315),(1108,3481969),(1109,34156139261156903793066016),(1110,1099011912359174291),(1111,129206173802669),(1112,1982694),(1113,3383659),(1114,14429085767),(1115,4612122915974116999197),(1116,34156139382775536758947882),(1118,76170480961397262013268129),(1119,87971601817747),(1120,65289669010057027776749704),(1121,102816753819802),(1122,106113543676058),(1123,19647258443769736931311642),(1124,138554908508349),(1125,73450582456316567458594962),(1126,11142315338119445266446),(1127,55616786528941771397922950),(1128,19647258394225192691040270),(1129,123708011438234),(1130,32340979549718945017839630),(1131,37781330205425513064038426),(1132,102266259202091),(1133,1040451924875952282),(1134,129207784136843),(1135,1504255606821888014),(1136,129207784038539),(1137,32644945066126123295170586),(1138,103915594293390),(1139,96218677321870),(1141,3416427),(1142,120407194820742),(1143,14020088508102268911676),(1144,1094495120404332698),(1145,13577366650333239574576),(1146,1013431426891849943),(1147,7084252354570109820987),(1148,1089987120784138406),(1149,118211594215559),(1150,121510464995532),(1151,121510464995537),(1152,123709622509772),(1153,8043730777923791315082),(1154,12281339943),(1155,105565532823704),(1156,76171292834334579202171080),(1157,123709890977992),(1158,1058442130840871051),(1159,71635164107590728847581198),(1160,842270998598467723),(1161,1035928531555958918),(1162,69519986919886462005698694),(1163,16443482301),(1164,76171182140359338062487722),(1165,133603213631654),(1166,1094477526070542490),(1167,463043377573595008880301309966),(1168,1013397337668722827),(1169,133605361385687),(1170,1139539913039519898),(1171,118211191816345),(1172,133605831188693),(1173,1094498968963555482),(1174,14430126281),(1175,120410617782426),(1176,1094498968359362743),(1177,127005942538286),(1178,2951812335760220307470),(1179,127007620407462),(1180,1292566082363932698),(1181,1053963273782313164),(1182,11806479192865420607517),(1183,1135037413930541228),(1185,13356005721448725102666),(1186,109412682498185),(1187,134702725243050),(1188,1292586425275514912),(1189,29319698112917294823981070),(1190,2730433392477196206094),(1191,1008893188419747873),(1192,515043509127709532471063355532),(1193,12765709902292852490266),(1194,1013413832088191132),(1196,29319845736440270149648410),(1197,1139539913509396685),(1198,842258351797813276),(1199,13577312604388260847663),(1200,1585329197751697440),(1201,720663362091032721),(1202,3579064711052293357600),(1203,29319698112917294823981078),(1204,1094498968694874259),(1205,1085494518957400233),(1206,594281949282544228503365836832),(1207,100616656593031),(1208,6789122479188067098759),(1209,10671570977),(1210,12987070831177367224352),(1211,1292583126337929242),(1212,1008924528259776664),(1213,1135040711928479954),(1214,9298253517067185193170),(1215,1008911880251736097),(1216,100617193595046),(1217,1040450275607986314),(1218,10551947470166701637663),(1219,8966176093294126874824),(1220,309519165923789298674753200160),(1221,105563720261665),(1222,6789108968389117878408),(1223,1035930730914726042),(1224,123158188507169),(1225,73450324183863695800156299),(1226,129204093018158),(1227,1094495670428688586),(1229,3579082725450802528270),(1230,29319845686892974311727121),(1231,436899746356125713),(1232,3579064711052024610830),(1233,986403780672577675),(1234,1062978719844090060),(1235,1418702609883824188),(1236,1288047087694594065),(1237,76171292811814381907845338),(1238,1860105407788875790),(1239,1842040971433844776),(1240,5132051339615880619121600573923484),(1241,12765709907790410276893),(1242,123149664657439),(1243,1032515441575152628214060523546),(1244,1053937981860438159),(1245,1032515441575152628765896966170),(1246,1657386792527601681),(1247,981886983818403975),(1248,4169297444625050714129),(1249,623994323983066653078063677499),(1250,129207784169611),(1251,123709488251033),(1252,133605092802707),(1253,127008023134343),(1254,13023964301730452537376),(1255,4612208486017445355549),(1256,37783101309053563839332412),(1257,7342218522535402225678),(1258,11585118260681968443421),(1259,9298240006267967611082),(1260,76171292834334579537576138),(1261,792729753094414482),(1262,11142306355109513519118),(1263,87971601719431),(1264,123705729687694),(1265,13577366650333239771216),(1266,120960976511003),(1267,14429134931),(1268,34155991687204313848217632),(1269,12765709898993713274909),(1270,544757697290793403921059741836),(1271,118211594018951),(1272,29319845722916825407553565),(1274,2744641),(1275,34156102444244245569650720),(1276,11806353092076122865689),(1277,118761684885575),(1278,1008927827197239452),(1279,11584848044703789326362),(1280,1040455773166428295),(1281,1094504467595583690),(1282,127008090284233),(1283,1139544311555875029),(1284,1044962121573015718),(1285,1139544311555612853),(1287,106115557032093),(1288,3874275662226906251304),(1289,9298253509369194274963),(1290,37783211944482009621430304),(1291,1058466873409265803),(1292,1058466873409495179),(1293,70124486732194071539032209),(1294,824257699600760999),(1295,127008761258150),(1296,2072672),(1297,127008090284167),(1298,29319845686869884500394006),(1299,846779546028187787),(1300,1058449279075721355),(1301,1058442681200550027),(1303,1414228699687387195),(1304,1058452027854921882),(1305,1094478076094898315),(1306,12987016787981838319645),(1307,73148646153823890047664332),(1308,1094477526137757862),(1309,4317051569788533702696),(1310,995415927863967901),(1311,121510733349021),(1312,118761685852295),(1313,4169450593403546238990),(1315,8560329705972183711912),(1316,1089973376687325330),(1317,1089998115900416135),(1318,1441253589946597408),(1319,12323397936965664063568),(1320,1058470171944280203),(1321,11806479192865622130720),(1322,990912328638898323),(1323,11806479192865622065184),(1324,102816619479187),(1325,7969817691493806317713),(1326,11621863147636018077725),(1327,102816686727349),(1328,1360122824748253201),(1329,133605830647955),(1330,109411734719749163661615131),(1331,130306826453197),(1332,986403230916870298),(1333,1094478076094898330),(1334,13577366650333239771233),(1335,53199119357155448965939336),(1336,237499880882190),(1337,8670987639222433071242),(1338,1085496714557874315),(1339,986399382491603098),(1340,56825306493165181198278796),(1342,34456489031063754745643026),(1343,1094502817254269082),(1344,133605160050835),(1345,1094477525197996179),(1347,4169450606599229603872),(1348,1094495670428213395),(1349,1089990971155439762),(1350,1080990919330308294),(1351,8965964399367460831366),(1352,1008889889078911009),(1353,2974031),(1354,131957033476273),(1355,12765561280206010277917),(1356,8966198612941531054278),(1357,68613440138143526198296711),(1358,123155906043937),(1360,58035302246456279263821857),(1361,123709488152729),(1363,648596970684858415),(1364,7933045760948537917454),(1365,1058448728716075162),(1366,1094503917571096746),(1368,1558304301117038618),(1369,123705729720462),(1370,10671472673),(1371,1058448728715903115),(1372,623994626214584615929455706284),(1373,60151380338080115905612708876753788975),(1374,11806479192865420779552),(1375,1747432393037717551),(1376,123709890822301),(1377,11806208973589042167833),(1378,1819489987075645487),(1379,102816485294234),(1380,1139531116342124698),(1381,7121271971551621914777),(1382,792729752825897095),(1383,1053963273782313099),(1384,1058449279075868826),(1385,37782510941170765541007377),(1386,1094503917571219669),(1387,8633913992245169733770),(1388,1085463728604979342),(1389,1044962122311000233),(1390,1630361895557619754),(1391,29319845736440270149992480),(1392,1094478076094881962),(1393,8670987648018593210506),(1394,1094478076094660755),(1395,8117414157133615882380),(1396,118761685377159),(1398,1040428282691272873),(1399,103366643761299),(1400,1855536378965327904),(1401,94909310753740078514135066),(1402,106115288629401),(1403,708177870553815886262413033503),(1404,7969952822572371615880),(1405,9298023808193931870364),(1406,1094475326309073049),(1407,8966135548799832473746),(1408,126458267320463),(1409,126458267320454),(1410,1035948325248065670),(1411,1094498968963571890),(1412,1094498968963571893),(1413,127005942538415),(1414,8523413684433464967302),(1415,1135039063399309484),(1416,98416962199694),(1417,32644945066125572801159182),(1418,1040450824424702118),(1419,1040449725651321031),(1420,15638126793),(1421,13577312604388730609711),(1422,8744666513181148037259),(1423,76171182131347188388020378),(1424,1067476819429982364),(1425,127008760782983),(1426,702645114417717281),(1427,1094503367077224661),(1428,702640711069343769),(1429,8855301948225745174700),(1430,129207784546474),(1431,86871082655759),(1432,1657386792259026961),(1433,1008885488952279121),(1434,62871706577752443885592712),(1435,8006751720835307077793),(1436,1058469622188712090),(1437,102815075917981),(1438,12987070831177165439005),(1439,1085496717980573866),(1440,1504264404458881038),(1441,1945617167941189646),(1443,114852565058373786924490781),(1444,96218006151303),(1445,190770636734478),(1446,3394610781114079592462),(1447,711653962940539014),(1448,846779545692659851),(1449,846779546095444138),(1450,100617260753031),(1451,1135040711928258738),(1452,788217355763310730),(1453,102815008710798),(1454,96217938935951),(1455,8892118868581690892434),(1456,1040455773099180166),(1457,1094503917571063974),(1458,1094503917638443174),(1459,102816753819818),(1460,842274846889312426),(1461,87421443252359),(1462,995415378779332754),(1463,824250002012627091),(1464,6862977020473640075402),(1465,6420183094663736017030),(1466,1139539913509134509),(1467,842269349196808334),(1468,73450766923757856256327884),(1469,13577366650333239451665),(1470,1585329197751664672),(1471,101717107974310),(1472,13356005721448724906026),(1473,1504261105521393678),(1474,1094501167717834886),(1475,7707939643711617683618049972248634),(1476,87420973490319),(1477,954879131560116373),(1478,1013412731167056011),(1479,65289816399338940839116936),(1480,1139513522210095274),(1483,1040455770549117063),(1484,96217066512527),(1485,123709286916241),(1486,1085496717980590253),(1487,1058466873409249419),(1488,1040432130646196270),(1489,131945757810735),(1490,1080957378587271217),(1491,990912328639144093),(1492,131957033476264),(1493,131957033476281),(1494,1094503917571219657),(1495,8892393620047616409769),(1496,72544072590563283458965672),(1497,594282251772298576948570202283),(1498,1080990919330029734),(1499,8043744303020015943879),(1500,15975173134797290864663),(1501,1135040711928242354),(1502,6863017556719449718930),(1503,119861063278730),(1504,8892398125847945208020),(1505,1135040711928217778),(1506,134704335896755),(1507,96768768655499),(1508,12765561280206010277919),(1509,128104850071694),(1511,1040430481714544807),(1512,8634098642579275219111),(1513,3874275668825586860072),(1514,3874275668825586860071),(1515,1288055334098952214),(1516,1288055334098952218),(1517,8929061901823173083271),(1518,37783211921949165929889821),(1520,8744810635517526139046),(1521,8634085138376321482785),(1524,133602945056915),(1525,13356005721448725102634),(1526,7084252339176946802713),(1527,792729752087707787),(1528,1080990919329906854),(1529,788217906391654539),(1530,1058472370967634059),(1531,8707921672960638042284),(1532,8043483061248158343201),(1533,9298253517067184988343),(1534,1058442681200779430),(1535,106115557187752),(1538,91282459710525253729247246),(1539,1013431426757615773),(1540,132503030833198),(1541,842273747646120104),(1542,119857237434461),(1543,1058449279075877039),(1544,76171292811814381706494108),(1545,1135030266232520905),(1546,990912328102273181),(1547,1058466323049701515),(1548,6899906535768945041562),(1549,96217939001490),(1550,1094478076094898346),(1551,6936818042713054355603),(1552,11677196303),(1553,1044962121572728967),(1554,8523409193480503353501),(1555,101167351849095),(1556,842270998598623371),(1557,9298240006267967250602),(1559,1040434330609311916),(1560,1040437628540108969),(1561,8080516174183870578843),(1562,1094495120404078731),(1563,86446239585456102966550542),(1565,1491059),(1566,1982646),(1568,225322920576877649162462814222),(1569,2951812344557387202574),(1570,225322920576877649162462814225),(1571,133605361377434),(1572,1094502817254269129),(1574,1504242962169978911),(1575,579412159856051367757862101018),(1576,1139539913039011979),(1577,1139544311555645621),(1578,8966176069101918019757),(1579,11806425149670160719904),(1580,197919140020263),(1582,4868293345967603203088656224075916),(1585,1099011913835569335),(1588,120407261962397),(1589,1824026575072108616),(1591,1094498968963342483),(1592,8855477611151066710158),(1594,1135040711928275127),(1595,12987034802380415344672),(1596,788217906391629969),(1601,15053002578592818323462),(1602,30830781564451929039388678),(1603,8892371099298955665582),(1605,1094501715594895495),(1606,1094477526070321287),(1607,106115422740637),(1608,8966135553199758000274),(1610,12765583798204147130397),(1612,86742825904327642453377050),(1614,1292559484488859662),(1617,8966176092743229816966),(1619,1062978718233125037),(1620,129206173704365),(1621,1982551),(1622,138553095626845),(1623,6899906535768945041547),(1624,127558852329543),(1625,76169411027718040785748122),(1627,1884275),(1628,96768164479022),(1629,842268248410013742),(1630,11142045110595588571147),(1631,131951059804241),(1632,788225053955334286),(1633,842269349196734606),(1634,100065759207481),(1636,10551929449170115747865),(1637,824254950418817166),(1638,2398346971401226027025),(1639,1062978719373934731),(1640,1080969470195408960),(1641,9298140877039728304144),(1642,134702188167317),(1643,6510814431904284138174343830298638),(1644,792357796324418850233786949664),(1645,1585388571379499040),(1646,37782879876034095910985742),(1647,864774697848676383),(1649,792372905793825371783038238734),(1650,6491118808599484406086204083363854),(1652,66497856833787026402918545),(1653,981871590655615111),(1654,53198971783200660266270860),(1655,6493974569610130817105),(1656,37782510950181813489213480),(1657,134702188298408),(1658,981886983952621703),(1659,8707655931444491026493),(1660,66498483964537087903039633),(1661,66498779112442267255906444),(1662,6789217058629136621704),(1664,128655344123947),(1666,19647073926784454924427278),(1668,9335147005211651268781),(1670,133602945179801),(1672,842259452384067718),(1674,8634098644228005576842),(1675,1094478076094881946),(1676,103916399558813),(1677,41875144472763757057525538908229812372),(1679,98967926169768),(1680,10551803340134145040398),(1682,3948040130967558660110),(1684,1040456322922463399),(1685,128655343083563),(1686,127008761061545),(1688,711652310518341665),(1692,138548934877277),(1697,102260688543771),(1698,119859249930267),(1700,1585346240181927968),(1702,138544975421531),(1705,1585399016740061216),(1709,846779545692659869),(1714,1035946125889568951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2573631,get4 s2573631 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2573631 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4fa070c60b0a11 0x1144459897b0a4e 0xddc5c389d10e0a 0x1e0c3a187750efe) (w 0x2d1c3a941118efa 0x1c1c3de87b30f6e 0x1e3466283a10d0a 0x5464dd86848227)) (q (w 0x3ec1b68077123d 0x1a1438389bb0be6 0xd263db828f0746 0x1ed43b3803915ed) (w 0x40c0eb40398eaa 0x1e2c3c487450eb2 0x1c4201cc0390692 0x66c0cf800d171a))) (q (q (w 0x25744908b288693 0x5b41a4872d001a 0x1cbc0cd87408693 0x5fc03e8b2486db) (w 0x1e344348349075b 0x6142ce836c8693 0x288c43b817a830b 0x1d4c1bb87bc86db)) (q (w 0x134c3c6811307db 0x30a417a89548227 0x1db217ac86b03e2 0x21ac1b182f50072) (w 0x2a0451182d5001a 0x384088836d0226 0x147c29084d30026 0x31d408940398a12)))) (q (q (q (w 0x38408880390a5a 0x61201cc4d30026 0x142429080390692 0x134c00980e10222) (w 0x5ec57488768073 0x44e25881b913c2 0x1eca17ac5210a11 0x1d4a1a4c7bd0df6)) (q (w 0xfb43b283490206 0x142408984d30f1a 0x38400981110072 0x11dc47e403989a6) (w 0xe601c80e1877a 0x1e02088c4770f91 0x1de41d441138026 0x323400643499236))) (q (q (w 0x20142b3817f06db 0xc7440243ed90d2 0x4ec1ae89551186 0x15d42c785bd047a) (w 0x182c24b846113ae 0x143420d84110226 0xe42848c110222 0x304408983ed0a3e)) (q (w 0xe617a85090072 0x1e8a088c3251615 0xe6284860f0072 0x1c9217ac87b0019) (w 0x1db438c877b07ea 0x1c9439443ed8efa 0x1db43d983f50f56 0xbd65408a2305ea))))) (q (q (q (q (w 0x1426609847d0975 0x6bc28482f50f45 0x5340c184d3035a 0x192a17ac0390c16) (w 0x10d44ce450d859e 0x1506511880e8a43 0x159e3c08a2706ba 0x159a2ceca27151d)) (q (w 0xe40a681570026 0xf2c44981e08acf 0xd742ce822b059e 0x16f424b463f86be) (w 0x78234dcc870c97 0x1504118893f175e 0xd7416782d50d36 0x134c20b83ed06be))) (q (q (w 0x5340ab81830026 0x2afa20bc0390c16 0x1c141d2854185de 0x1aec423868d0d16) (w 0xfd436e84bf0a52 0x1e342288cc50f66 0xd7410f82d5092e 0x105c0e0878106be)) (q (w 0x14cc00985af09a6 0xe40a681570306 0x105e3d185670eda 0x55c009863f0f01) (w 0x1eaa2b3c039029a 0x19a441a863f8a2e 0x9c414687288d37 0x1e3434d835f043e)))) (q (q (q (w 0x1db424e84d307da 0x159c3b68b2f0f46 0x4c20b85090382 0x182c0a681570306) (w 0x55e3de82f50072 0x2ac401d806b0009 0x221c4238423097e 0xfd421a85190d82)) (q (w 0x1eca002c7610e2a 0x14394852107ea 0x14341ae40058f56 0x134c002403b86be) (w 0x55c0898b3b028a 0x1600980390c16 0x170a035c1f31599 0x2f1c1a9800d08c2))) (q (q (w 0x245c0f081e915da 0x21442ce83850702 0x140a2c2ab00d6 0xf8a17ac0390226) (w 0x44c59d82f5028a 0x1e8c01c860b02ae 0xbd64078700828b 0xfb602d80610481)) (q (w 0x12fc21180e30a2d 0x1f1444686a30d82 0x274a071c6430c8a 0x105e24b849908a2) (w 0x9cc34587070a81 0x145c34d86cb0d86 0xc541888417093a 0x4243b980e317ae)))))) (q (q (q (q (q (w 0x1ecc1fa86b5021a 0x16bc244876500ee 0x55c59d876d0f56 0xe40a281130c16) (w 0x38e3de878d09a6 0x3074535804f1a21 0xadc10b80988213 0xd840f089b91046)) (q (w 0x5541c0815f070a 0x38c16a8c8b0212 0x140a281570072 0x1d5a002c7a30226) (w 0x1dd43bd81971542 0x43630587aa81c7 0x262c01c81571675 0x4c30580e3021a))) (q (q (w 0x2014002c039000a 0x14b4009878118ea 0x4743874005800a 0x16306800481c7) (w 0x51635b8865027d 0x1eca0abc51f1849 0x16f41ad821f0dba 0xfd4444415f88a2)) (q (w 0x184218ac7b30f6e 0x142601c800502ae 0x2032286c4330f61 0x7cc2a4451f8796) (w 0x34442ce45218796 0xfd42864541944e 0x9c2286c427084a 0x422286c50d107a)))) (q (q (q (w 0x214417a45679916 0xd742de89ee85eb 0x2f2c10c83b3029a 0x14842a3855b0542) (w 0xdfc2a083cb03e6 0xf04286459d8f02 0xa14159849b165e 0x11f425d833d0786)) (q (w 0xd742de87ab092e 0x1db41bf835f043e 0x14360c1896c88fb 0x121419e8d2d0785) (w 0xbd41af804515ca 0xdfc428835d059e 0x70c25d850c890b 0x134c23e8929090a))) (q (q (w 0x8c40f08c8f10a2 0xd7416782f506be 0x16743c0837f10a2 0x4c002860f1826) (w 0x126a17ac0390a12 0x149c26983cb02be 0x304c1e5837f0fc6 0xe430780130f02)) (q (w 0x1e8c17a80050a12 0x1e0463a8804800b 0x1600980050a5a 0x32009c33d0785) (w 0xd8c5a9415f846e 0x2b8a17ac3a1050a 0x289c1ad84970b7a 0x192c1b0447d8472))))) (q (q (q (q (w 0x240423e8155163e 0x8e401c84fd0c16 0x104443f4155800a 0x318c402447d8836) (w 0x11f428284770906 0x44c00281551356 0x24246038a0482ab 0xe400288050a56)) (q (w 0x214419b44858c16 0x301c5608a811482 0x1401c848517f6 0x26ac40240398226) (w 0x2bf219bc0050072 0xd2448d84bb03d6 0x163c2ba823d0c02 0x384282841b0822))) (q (q (w 0x1600289ab1826 0x38623b848318c5 0x55401c8005066d 0xe630380058226) (w 0x2b7a0aac6050009 0x10cc24e8965116a 0x1edc429896d07ea 0x134c3d187ab0f66)) (q (w 0x26c20aac1550072 0x55440280050c0e 0x1d040cf871482ab 0xbd617a83a4866f) (w 0x1d94147830d106d 0x2cec54e44118f6e 0xfac511441b8306 0x1eda241c5410a3e)))) (q (q (q (w 0x10440718329106e 0x1404241876d0f56 0x181427f838909a6 0x5540898773000a) (w 0x106c0894411900a 0x140aa84ff0822 0x17ec1ff887e82ab 0x10461c48503144e)) (q (w 0x1430481550f19 0xfd45a584be82ab 0x1184645800c8837 0x21ac3778c630a5a) (w 0x44c16a85ff0bee 0xd22241c155000a 0xce40f043498976 0xd24686831d090b))) (q (q (w 0x27f44d8850708fa 0x342407082d50072 0x5540898483000a 0x111c12b87648073) (w 0x7c04c83e3165e 0x1db448d8b2b0036 0x5340a987f1043e 0x42460e80fb023a)) (q (w 0x13fc1c4841114d6 0x44c68486050072 0x3c00281550906 0x1c4c19b400582aa) (w 0x3862a787648073 0xc8c19282c1118d 0x44e0f88b0b0213 0x5d20a6c27f0ed9))))))) (q (q (q (q (q (q (w 0x335c3fa415380de 0x1dc147830d051e 0xc361bb85f082ab 0xcde189830f118d) (w 0x58a1a4c8a50ed9 0x129c34c441180b6 0xc94499447d894a 0x1092241cc570742)) (q (w 0x188c27a44a59962 0x11ac24586a889ff 0x141603b842488d7 0x141e21584d70a31) (w 0x3062284c0d10c39 0x32740ba450d8252 0x163e0fe826e8a9f 0xf400a81fd0491))) (q (q (w 0x5cc13982710156 0xbac324866b02ea 0x155419c8a1a8493 0x2437f459d83da) (w 0x17fe1028a108bef 0x1a2c1d282490745 0x1a2c3358ce28493 0x3c43e180a28c03)) (q (w 0x192e0978ab68c47 0x166420e826702d5 0x1a6e0058bee883b 0x39e0b180e70145) (w 0x8e447346a980c6 0x1bfe0ee855a8df7 0x2682389c0771299 0x6dc0bd47198866)))) (q (q (q (w 0x1d060d98b3a836f 0x244a3aac133099d 0x1ec66146e78dce 0x5160a289b28eaf) (w 0x15222a2c4350a89 0xd5c141476183e2 0x2d9c16e43578646 0x94c125834e85bb)) (q (w 0x1da6662876e8ecf 0x1dbe1f980fb1269 0x1de608789770ff9 0x32423bec28f13d1) (w 0x8bc66047b18242 0x12462488170845f 0x267a27ec4fd19f1 0x1dc23dac4d907ea))) (q (q (w 0x34123b8c7930bce 0x77c15d479380ee 0x3ec01d47c983ba 0xe8c187836302e2) (w 0x1f8e3458649074a 0x8ac1be829b16a5 0x20de26f81d68537 0xa3c3fa80770cc5)) (q (w 0x85403484a48cc7 0x12960f48aed0506 0x130a41ec43b0a31 0x128434c44c389b6) (w 0x41426144a1893e 0xe0c1c381e08987 0x121619984848d33 0x1d4a429c193105d))))) (q (q (q (q (w 0x1dfa42ac78d0312 0x1e1a3bfc7a1021e 0xa3c13747a199be 0x216e1528aec84df) (w 0x100220ac40f0829 0x1c0e00581350e06 0x582437c3891ab5 0x8f45a8487f8242)) (q (w 0x222e1998a5e9113 0x2296142828f1971 0x143e267850f09a1 0xb1c40e854d04f9) (w 0xaf622382bc916b 0x1e8218dc4370635 0xb2439b875d031e 0x1d7614788f28593))) (q (q (w 0x31323d0c2830ed9 0x1ea2447cbd7111e 0x1e923d4ccbf1666 0x1d2a45dc137024a) (w 0x1e6c3d387ad06e2 0x1ee21b8c7a50ef6 0x12444f547ad837a 0x124642387c50206)) (q (w 0x28ea3dcc6830eca 0xbbc143847388e6 0x1c143b68147061a 0x40c2488b0b0c72) (w 0x177c2f387650ee6 0xe8c100832509be 0x11ca463c93d06ee 0xc3417785f304aa)))) (q (q (q (w 0x18e43828149028e 0x231c3af81030922 0xddc49e83a30402 0x1e3426f85e30bbe) (w 0x1ed43c341038f72 0x956389876c8293 0x1ec2186c21f15b9 0xe1462a8a6b0a5a)) (q (w 0x32ac16a84890d92 0x1d4c1c2856688e7 0x32ac08184bd08e6 0x124614e876c88e7) (w 0x17fa2b3c4370849 0x1dca1ecc59f07b2 0x1d4a239c5e708e6 0x178c3d781f510a2))) (q (q (w 0x7822cfccab1236 0xc742f1c20b1186 0x200416a859f1236 0x1e040818cab08e6) (w 0x11ce05d800c8207 0xd345e485b50c25 0x190c426888d0e0e 0x167e26c87fd021e)) (q (w 0x246a29ec53d0aad 0x9642f145578046 0xc741918a6b123a 0x1f145ec45b585aa) (w 0x184e03787288bc7 0x2c1c22e8d290a59 0xacc19e83b28c73 0x1d640c3871a8d93)))))) (q (q (q (q (q (w 0x2cfa01cc0390e8a 0x72c36441878466 0x16de08c85b68d93 0x1672389c0091609) (w 0x72427e42b7856e 0x167600485c489fb 0x1c222e2c00710d9 0x2448a47098772)) (q (w 0x14de09785368ebf 0xc6a354c1c10d51 0x2c4c9431b80e2 0xb7e1f582de8f63) (w 0x1b414687cb02e5 0x1ee619d81e087d7 0x1c3a2cbc2670b2d 0x1f7c3fa47cb823e))) (q (q (w 0x21b609b89108fbf 0x126c09683cb0019 0x1e7e22e879f188e 0x231e51183cb1519) (w 0x1d4c3d189b30f65 0x29c3d948e78f7a 0x1d4c39487a3181a 0xf8429e40a78f7a)) (q (w 0x14f622b849687c3 0xe8a198c3310ef5 0x9ac3ff415182a2 0xa140a8426b86d6) (w 0x4f4021816a82a3 0x346c0b2413d8286 0x2b6c10a8aec8fff 0x1bb608786ec91d3)))) (q (q (q (w 0x67661b819d02e5 0x171a479c8dd0285 0x260247ec46105b2 0x1240a149098412) (w 0x1de61fa87789223 0x244e004800b010d 0x24560c1816712fd 0x19064c2864112bd)) (q (w 0x95e597844704ad 0x15922edc47f0bb5 0x245e3d187b307ea 0x108e2b28a930845) (w 0x79c3ce82111471 0x1eac18a87a28acb 0x1a2c1d2878c862b 0x22cc48b479d8d96))) (q (q (w 0x1e0a48bc5190d82 0x1e0e44c874306ee 0x153209ec13d02c9 0x6bc4ef454d854a) (w 0x15c40bb85769133 0x2740e0894482ef 0xa9410e491f813e 0x67c390421d83d2)) (q (w 0x2c6058874b0f0e 0x145c28d842f09c1 0x17cc2bc85ac833f 0x117453f84cd09a6) (w 0x93e1eb824e89c3 0x21fa1ebc8fd16c1 0x1461e487f818a 0x3dc17e80f09243))))) (q (q (q (q (w 0x1a3e0c9868e9253 0x24fe3c281930e3d 0x2506401896b0ff1 0x30724a6c28f0b41) (w 0x145a12dc26504b6 0xe8c1d08519049e 0x1f1431d86830d82 0x2882132c3690c86)) (q (w 0x23c400249558346 0x1eac0d5872892af 0x25b60048b8492bb 0x26063a981af0e51) (w 0xa024c5c2d710c5 0x218a4c9c69b16b2 0x264c15281e10596 0x200c0f8811516be))) (q (q (w 0x1fe4401898b0ff2 0x14ac5314993822a 0x1be40348ab49333 0x19d4333868304ea) (w 0x2664680834f0cf2 0xc8c192836903c6 0xb5c08c87eb0ea6 0x1e0407d81150ff2)) (q (w 0x1db4401800f0f1a 0x1a0c55a86f885af 0x1d4c1b4834f0cea 0x34192811b0092) (w 0x1fe4191831d03ea 0x3c3c6878101f6 0x267668082d71006 0x7b40f085291575)))) (q (q (q (w 0xc84346804f0086 0xa141928abf0e8e 0x66c46b86f91586 0x1fe42998753072a) (w 0x1e0407d81150b5e 0x1db4401800f0f1a 0x7521cac7bd05ae 0x22641928729051a)) (q (w 0xe5408d800d0e8e 0xc2430287bd06d6 0x3c3c685af0a66 0x1ecc16b876d0ff2) (w 0x219408a88030596 0xd4433a86830cf2 0x340407d899d0582 0x2ac20eac7811326))) (q (q (w 0x182c3d187ab195a 0xe5630280fb0f96 0x182c5b580b10fb5 0x19e63c68131001a) (w 0x122c0c189750f55 0x12454b817f13c2 0x19e43d18141181a 0x1ef439e83950ea6)) (q (w 0x1ae441a860503aa 0x267416083510cf6 0x3ec00787b31a02 0x1db440187970f02) (w 0x1c920eac99305ae 0x1eac0c181ad1a72 0x2784302817f0e52 0xc8c165834516d6)))))))) (q (q (q (q (q (q (q (w 0x1d1c1f981f51646 0x23744a08a73001a 0x1db416b81d50a56 0x3c08a87f91326) (w 0x1b945f841d59006 0x1fe440181d50e8e 0xb5e0fa8bb483ab 0x14ac46e800d1006)) (q (w 0xe563fc81151332 0x87c626867706a1 0x2e7459f83f30eda 0x175416081e102ee) (w 0x1af41df845b08f2 0x1d9447983951282 0xf042ab878103aa 0x340fa8a1f0a92))) (q (q (w 0x200c29588dd1332 0x75607d81150ff2 0xd4622b84ad092d 0x10cc077818312c9) (w 0x2eac30387ab12f2 0x2dc0f08adb0436 0x171c11f849d05f2 0x11845d9849710be)) (q (w 0xf2c00688fd12d2 0x14ac1dc8a990782 0x2204501805307e6 0x2eb424c423f8f6e) (w 0xca44fc42f9878a 0xc2a194c73d0f1a 0x68c3994395844a 0x1d2a245c72d0e6e)))) (q (q (q (w 0x269c1a744ad8336 0x17561bd8d168a93 0x15da1bdc37b15c1 0x1d8a2b8c571121e) (w 0x15de3c587270326 0x19de56a8bad077d 0x334180c30102cd 0x92233cc00b00b6)) (q (w 0x1d6a036c28d00da 0x864605467b927e 0x1d92372c3210646 0x2f6a393c73d031e) (w 0xa1467b472d8012 0x33f23a5c3a50742 0x9a4301475b8666 0x1b1a134c39102d6))) (q (q (w 0x2f42da4391851e 0x1b1e16a89311922 0x1db23b1c8550ec9 0xa3c0a6478b8106) (w 0x77415f47db850a 0x17f4028835e857f 0x1e0a2fec881155a 0x1e0a432c3631466)) (q (w 0x150a46bc36306be 0x7cc59182810b56 0x2c8c0f98c70921f 0x150c10c8bf09263) (w 0xfbc10d855a927f 0x11843f6849a87df 0x25063d289588fdb 0x2e465988c301e5))))) (q (q (q (q (w 0x31c6594959817a 0x602060c9590182 0x31e04281ef06ae 0x5c21abc9190ae5) (w 0xdac3b98c99066e 0x1eec3cf8804866f 0xc242f387970bc2 0x1e7e62787808ae7)) (q (w 0x8fa48cc4bb1445 0x217c4be85f50c0a 0x204c00683bf08c2 0x1e5c4708b2305f2) (w 0x17843dd852b0bce 0x60211fc309100a 0x6b448c45f594c6 0x50417c800d0366))) (q (q (w 0x17d40bf818111ba 0x15cc57f84570a56 0x2014295823f0bea 0x179c3cb85e10f76) (w 0x11444a045f58612 0x148c24d86050f56 0x288c1e588c7093a 0x60c07d8877023a)) (q (w 0x8fc2fa817f0302 0x1eec2f387970a56 0x15cc3d188050bc2 0x2cf43d5423f8612) (w 0x18143a985230f7a 0x17d624e8183023a 0x5040d981ad0975 0x131442386c10bea)))) (q (q (q (w 0x126c371845108ae 0x2451183cb118e 0x1eec2f38797000e 0x15cc3d188050bc2) (w 0xca242fc0fb0612 0x6ec0da878d06d2 0x1b0428c84350e52 0x130c35d88470d16)) (q (w 0x1ecc1fa818309b6 0xca62b987a3047e 0x1da460686b30df1 0x6fc4f087bd0f1a) (w 0x1d4c19487ab0c0e 0x217c43b878110ae 0x60407d817f0306 0x1e8c11f87b307ea))) (q (q (w 0x2e0a359c3090ae6 0x352237cc43700e2 0x6bc3c68769139a 0xca43a981b1035a) (w 0x5fc3de81830612 0x6be2b98605195a 0x288c42386c10be9 0x60407d88771562)) (q (w 0x1e8c65681af0f02 0x181411f87b30ae6 0xc242f38797100a 0x1ef20d7c10d02fe) (w 0x1ca41d381b18c0e 0x6f43c687690ea6 0x1e8c0df89e10366 0x8fc3d983090ae6)))))) (q (q (q (q (q (w 0x1f6a0dfc1af0f6e 0x1b043ce88b3061a 0x1da43c687b71aa6 0x15cc3d184db0612) (w 0x1acc293823f0f66 0x6fc3d58183035e 0x164103808e861b 0x1b4c31480370aa2)) (q (w 0x1944349857f001a 0x101c2d08a231502 0x18b424e846d094e 0x146c41e88b31152) (w 0x943ce86830d0e 0x260421d829913d2 0x179439e8769061a 0x17843dd85e70f2e))) (q (q (w 0x149c11f87b3100a 0x60c0d787b70d66 0x1e3418481bf0f56 0x1d4c07d824c804b) (w 0x15cc3d181ad0302 0x6bc3db823f0f66 0x1660df87ab0306 0x23e02c86090049)) (q (w 0x1ecc2bd843b122d 0x1ca40dd8024835b 0x23c3de8cad035a 0x60c0df87ab00b2) (w 0x1acc293823f0ae6 0x960bf81af0f6e 0x21bc3a981a31469 0x182456e878d043e)))) (q (q (q (w 0x1a8444388eb0d82 0x15cc3d183f51682 0x94034823f0f66 0x2aa202cc6070f56) (w 0x215c230817b0306 0x23640418085001a 0x23ac2618add0ea6 0x10cc5a086a1111a)) (q (w 0x181c3d580590f02 0x1e5c01283f500d2 0x1e8c11f87b30bce 0x1662f087bb0ae6) (w 0x5ec0c186070629 0x345408a63093a 0x15cc0128069047e 0x1e5c02c85270b36))) (q (q (w 0x23e2f087bb0bce 0xa44521855f1885 0x6b6394876d086e 0x6be03480790106) (w 0x23c290807d0359 0x1a402c8527035e 0x1e5c402802507ea 0x1e8c11f87b30bce)) (q (w 0x1eda02cc3090ae6 0x16602c808f8c0a 0x1eac0d58cad15bd 0x1ca4306860b0f1a) (w 0x288c03e8451093a 0x1e5c01283f513de 0x1e8c11f87b30bce 0xc2440280590ae6))))) (q (q (q (q (w 0x4346568544835b 0x1ecc01283f500d2 0x1642b987a3047e 0x1e3407d81b68377) (w 0x69c0d58b4d0e7a 0x182c3d58cad086a 0x941fa80690376 0x15cc3d1823f0f66)) (q (w 0x3ec4b941a780b2 0x223436089530a2e 0xf0421386a1110e 0x105c230849d0936) (w 0x1e43d5800d195a 0x6b40d387290c16 0x1eec01283f500d2 0x1ecc2f387970bc2))) (q (q (w 0x1ef42b987a3047e 0x23f43c041a780b2 0x23ac4a186270a4e 0x126c1e084270d42) (w 0x1e43b6800d08c2 0xfd4034808100fa 0x1e5c2f087bb004a 0x1e8c11f87b30bce)) (q (w 0x1edc02c87bd0ae6 0x3ec4624079834e 0x114c25f84c5181a 0x154400683b5014a) (w 0x1a5436889e3010a 0x2234374878d0eda 0xa6414886cf0d1a 0x6bc3508887052e)))) (q (q (q (w 0x108c5c18a430a52 0x15ec03c8729086e 0x1643de81a70f6e 0x1ecc012806907ea) (w 0x1d942b987a3047e 0x962f085e70bca 0x133448084d30c7d 0x43c41a87a3125e)) (q (w 0x295c19b868901f6 0x127418485e70f2e 0x1ca43c6840b0326 0x69c3b282ab0552) (w 0x18343c64059850a 0x1ef4052c39500f3 0x1db43d982850c0a 0x6ae2f087bb0a56))) (q (q (w 0x1e8c08783370815 0x1ca43c6845d0326 0x6ac15582a900b2 0x1d9418485e70f2e) (w 0x1662f087bb034e 0x24bc26683c51479 0x1d4c3d1845d0f7e 0xcdc07d8101021e)) (q (w 0xaa4394878d0326 0x1d942f387970556 0x1642f087bb034e 0x16618486050f7a) (w 0x1ef402c80a50ed9 0x1eec29587b30c0a 0x43202cc2850bc2 0x169c68040a5832a))))))) (q (q (q (q (q (q (w 0x2c243d1410d843e 0x1ca40f080a5188a 0x1e3415c82b5055e 0x18143de810d0616) (w 0x17843dd85e70f2e 0xa140d38765068e 0x1ef2052c76d00b2 0x26a43028c9906d6)) (q (w 0x2c240c987a3021e 0xaa439481e10f1a 0x29415582a5053e 0x1eec2f3879700b2) (w 0x1660d387650bc2 0x209a052c36b1931 0x2943e68313061e 0x43c306878d06d6))) (q (q (w 0x1ef40d387650f46 0x182c3068990821b 0x6ac302810c8357 0x13320d6c1a7021b) (w 0x6b422e88cb14c6 0x1eec18485e70f2e 0x16b20d6c3470bc2 0x24ec29d87e514ce)) (q (w 0x14ac491849b164e 0x179c3cb845d0996 0x6b408685e10f76 0x1382086c1a700b2) (w 0x189438385c3145e 0x285436586c30b92 0x1eac3de836b0a2e 0x183430586050f1a)))) (q (q (q (w 0x11742698059093a 0x179c3cb810d000a 0x1449185e10f76 0x1eec2f38797021a) (w 0x1422e88ff0bc2 0x1eec2f38797021a 0x20140d381ab0bc2 0x3543e640598612)) (q (w 0x69e0b68024821b 0x7c45b080c71495 0x340428ad68357 0x6be0d988be835b) (w 0x32420dbc1b902f5 0x23740a041bb8596 0x1dca0a0c52b1332 0x182c3db41bf804a))) (q (q (w 0xfd43d589c1040f 0x1e043d181a1021e 0x1ca448e88f10326 0x34026807b0092) (w 0x14b43d9878d12d2 0x8fe3dd800f0eca 0x8fc041896d0019 0x64c3bc423f8f76)) (q (w 0x1ca43c084510f46 0x32344f787510eca 0x1a411f808500fe 0x1ecc3dd800f0f1a) (w 0x7bc48d8ad6847f 0x1bb43d1424d800e 0x19b458380b3052f 0x88c16082e50402))))) (q (q (q (q (w 0xd3c1a683a30742 0x1f14426888d0d06 0x1e3418487bb0c86 0x1ecc00787650a5a) (w 0x114422e82968167 0x93427a8b030d72 0x1d943c680770eda 0x5cc03487b3001e)) (q (w 0x22c43b285af0166 0x181403a87aa8167 0x1e341b587bd0c0e 0x2b244bd4223801e) (w 0x1d4c3d1845d1256 0xa5e07d8101021e 0x12c429c8a5b03c1 0x264439387291a1a))) (q (q (w 0x3c3c681830326 0x2f8430142a98eca 0x1d4430a8bc5000a 0x2d540f7823f1602) (w 0x16bc1118007049a 0xdac3de8363068e 0x1d9429682970166 0x1ee2059c00f0f1a)) (q (w 0x30ac60742238026 0x305211fc23906ae 0x704073424d89f2 0xfcc269899a81cf) (w 0x132a14bc4d1099a 0x1f141f986c119b6 0xa5c07d8173126a 0x27544278d20855f)))) (q (q (q (w 0xae61798862856b 0x1e32185c50908f9 0x13b4267430d801e 0xc5656b876c8627) (w 0x5ea194c8690019 0x11a424b4337825e 0xe9e29e87ba86af 0x19ca1dacb630f75)) (q (w 0x11c2203c4d509ae 0xe742458d310306 0x1eea211ca910e6e 0x19dc491443b960e) (w 0x80e10187ba88e3 0x1eaa245c49d1295 0x6563b28729032a 0x1eea253c0d50e79))) (q (q (w 0x312448544bf8b8e 0xdec43044c3800a 0x239c25b8a20898b 0x12de3d987530f46) (w 0x12dc42a87e30d75 0x7a455684c50f1a 0xa0c3b98c3d050a 0x4dc02488970d36)) (q (w 0x4bc3b28051024a 0x30340a8869a896f 0xaa43c687bd06c6 0x3c13d8c1d05aa) (w 0x12dc40288b10ff2 0x4dc092812f0f46 0xcd4006415181f6 0x201445882d516aa)))))) (q (q (q (q (q (w 0xcd64c5836c8553 0x1edc3d4819313d1 0x22d4394854b1546 0x1d941928b69120e) (w 0x309c5aa807f0a8e 0x29640068021010a 0x9f41428335022a 0x3c44b81f1061a)) (q (w 0x2ba219ac1510552 0xa0c2d582151752 0x344ed81f30a3e 0x17e423f88c8842b) (w 0x2ec57784970b86 0x30f4401821508c2 0x5460a882a9066a 0xd84006816f0a41))) (q (q (w 0x54461e88031506 0x97c568416f8552 0x2d5429889091816 0x9f452c800d0a42) (w 0x5bc48e81f1022a 0x19520b7c1510552 0x242458581e104be 0x9f41b08007058e)) (q (w 0x8560b7815103e2 0xeac39488530f19 0x9f4034807b050a 0x29a19ac3630506) (w 0x1d5c3d888551042 0x97c1c2838704ce 0xbd2053cbff03c2 0xc3c0c984a513ea)))) (q (q (q (w 0xcd43c68729086e 0x7a415082a30f6e 0xd7c0538aed10b6 0x30f44018025158e) (w 0x5bc0a882150ee6 0x29c4c78804814f 0x54611c80a782a2 0x22c20b7c08510ed)) (q (w 0x5bc16985b510c6 0x6fc0418085001a 0x118c08a416f82da 0x2c09a840108be) (w 0x1344d1421582a2 0xa863a8845d010e 0x8dc0068277172d 0x54429880a71162))) (q (q (w 0x8545cc82a105eb 0x45608a82a182de 0x29c400823706d9 0xa843cb8115061f) (w 0x81c3d54115842a 0x1a945c188df086e 0x14842938add0dbe 0x3418782a90f2e)) (q (w 0x29c17a821f046e 0x4543d183f500d2 0x23448981510f66 0xe0460f408d82de) (w 0xa9c0f08855059a 0x1d9413b829d0546 0x59a10acb9902de 0xc40488d191582))))) (q (q (q (q (w 0x13f425a87c1005e 0x21543938121018a 0x2e640b787650f1a 0x71a048c60f0306) (w 0x6443a9873d0446 0x2443d589911a4a 0x1a410a80a70456 0x5bc3b281510f66)) (q (w 0x23439481150f46 0x71e52c8c3c8123 0x1e5a10ac96d0f75 0x109c24983c11392) (w 0x1b7c32486a502ea 0xf5c2938add0dc2 0xaa410f8279038e 0x1ec5cc8091014e))) (q (q (w 0xfd4046872900fe 0x1ecc03481150f46 0x1ee0b7876502a2 0x11e457285f91191) (w 0x23616c8a630b82 0x33ea048c4230e65 0xffc0238b9b00a2 0x270c3ba40a7887a)) (q (w 0x98412f89ec822b 0x1c540c7871082df 0x6940c9872e831f 0xdac1a6418f831e) (w 0xa7c5fe41c7821e 0x9de1b5859e8447 0x1eea14ec18b0df9 0x183c3d5429f9102)))) (q (q (q (w 0xaa622e87ba8543 0x1eea165c2cb0f75 0xb443dd42cd859e 0xb462e087ba859f) (w 0x1eea16cc5bf0f75 0x14ac3dd42f58b86 0xcd640787ba861f 0x1eea1b6c5af0a61)) (q (w 0x16bc23443878b7a 0x108e2e887ba87af 0x1eea213c4570f75 0x118c3dd445788b6) (w 0x117623087ba88b7 0xb82230c5bb0f75 0xb543dd42e18b5e 0x118e40987ba85ab))) (q (q (w 0x1eea234c5af0a5d 0x25ec3dd44a59256 0x12de48d87ba896b 0x1eea262c97d0f75) (w 0x1f543dd44cb940e 0x13863f587ba89a3 0x1eea23cc4790f75 0x1efc3dd44ed9406)) (q (w 0x14862d78a368a13 0x1eea295c5af1495 0x1fc43dd452f9502 0x14ee54c87ba8a63) (w 0x1eea29eca890f75 0x16bc52445459196 0x15ce4ec87ba8abf 0x1eea264c5af0991))))))))) (q (q (q (q (q (q (q (q (w 0x2d5c3dd457f915a 0x16ee5e187ba8b3f 0x1eea2dec9870f75 0x1bbc3dd45bf9246) (w 0x170e60e87ba8b83 0x1eea2e3ca390f75 0x174c3dd45c99046 0x174e63187ba8ba3)) (q (w 0x1eea2f2caff0f75 0x31543dd45e7986a 0x185653f87ba8beb 0x1eea314cc470f75) (w 0x31bc3dd462d98a6 0x194637a87ba8c7f 0x1eea32aca0b0f75 0x2ab43dd466d9376))) (q (q (w 0x1a365dd87ba8ce7 0x1eea349cd0d0f75 0x284c3dd46958eee 0xea61d487ba8d43) (w 0x1eea352c9690f75 0x16bc18f46af8d5e 0x1ace2d788f8863f 0xb7a0fcc5af03f1)) (q (w 0x31d43dd42df8b5e 0x9ee13d87ba8d77 0x1eea368c7b10f75 0x298c3dd45c58b8a) (w 0x1600287ba8da7 0x1eea377cc8b0f75 0x2c9c3dd45418a82 0x1c464cb87ba8deb)))) (q (q (q (w 0x1eea38aca330f75 0x34243dd403b8076 0x1d5e5bc87ba8e5f 0x1eea3b4c7fb0f75) (w 0x16bc2334777923a 0xb762d782dc88cf 0x1eea3bccb650f75 0x16bc2eb479d94d6)) (q (w 0x1ec64db87ba8baf 0x2a2a2dac5b50f75 0x18e43dd47b98b5e 0x1efe64687ba8c73) (w 0x1eea2abc5570f75 0x23f43dd47d592ae 0x96e12d87ba8fc7 0x1eea2b2c5650f75))) (q (q (w 0x17f43dd426b84d6 0x1f9643287ba8bfb 0x1eea17cc2f90f75 0xdec3dd45d58baa) (w 0x6ee0dd87ba86f7 0x1eea3f5c9990f75 0x19dc3dd47ed8fda 0x5060a087ba8cef)) (q (w 0x1cb2059c0b30f75 0x16bc0d5472d8b5e 0xd461a887ba8357 0x1eea3f8c98b0f75) (w 0x2fa43dd46c78d8e 0x1d463a887ba8ff7 0xd5a407cca30f75 0x11c43dd43578b5e))))) (q (q (q (q (w 0x130e26187ba88e3 0x1eaa046c08d0f75 0x5b40df41fb83f6 0x21dc063c0c70b5f) (w 0x204e15484008f77 0xb4c52c827906c1 0x69c00681810ee6 0x31e43e87bb018e)) (q (w 0x4b6096845f11b5 0x21ea13cca5d0d99 0x13c32746cd8236 0x2b9c0a181668c9f) (w 0xf661ec85a08287 0x12023ddc43312c9 0x128c4a444818772 0x2ec17a44a39992))) (q (q (w 0x208e5cd85249043 0xeca413cae91005 0x2484401483d95ea 0x8fe187823e90a7) (w 0x1d4a42ac0590f01 0x1e3242fc78d12aa 0x68c3bd486192ba 0x1e8a3a1c7750e86)) (q (w 0x28a082c753020a 0x2c52158c2b100c2 0x6a425643df87be 0x6a45f687868353) (w 0x2e425f40918122 0x121c1828cd5019e 0x15143698628819f 0x121e30384b48353)))) (q (q (q (w 0x94c10282eb06f1 0x257c3fa8c570722 0x22a4365868b0866 0x1092129cb7d0d8a) (w 0x2c2a1bcc887180a 0x32b43d54391949a 0x3c16e83b2895b 0x12d61e0871885bb)) (q (w 0x1e3a2a2c3f50f45 0x8a2362c78311ee 0x1cb403a477b8496 0x1f34087897690c7) (w 0x10460e0841090cb 0x1dd2437caf30f01 0x2db2362c6c50f06 0x83456544c7898e))) (q (q (w 0x70c1538bc70132 0x8b61168af5008a 0x30ea1ebc3d70009 0x13dc1eb4783801e) (w 0x26bc1d044f7877a 0x28fc091816490f7 0xc3c35e84708247 0x11c610f8b2c82cb)) (q (w 0x18b45ba88e903c1 0x8fe187823f0472 0x133a316c30f0352 0x329a43ec3fd11ba) (w 0x20740f048818b12 0xa9414048819102 0x1afc09a800c915b 0x131235fc1ef14a2)))))) (q (q (q (q (q (w 0x14ec24c83bb08ca 0x24187860b151a 0xffc2b948b18c0e 0x181c3e7855b0772) (w 0xed4268820f0c16 0x22c6458830f161a 0x163429d83bb0989 0xb6425f8cf3167e)) (q (w 0xed4268820f061e 0x2cfc29d48c5853e 0xeec21381bb03c2 0xed4268820f061e) (w 0x11920ddc8b1118a 0x19dc46281bb0932 0x6ee005830f165a 0x2f042ad83b90ae5))) (q (q (w 0x5dc165865508f2 0xc3c0dd805309da 0x22c41da84d1041e 0x1b1c1ff8a728377) (w 0x2a342ad84990772 0x7c4268820f061e 0x182c0dd83b51162 0x119430384c48377)) (q (w 0xefc1e283ff0016 0x6ec1878b2d0ce6 0x76c2ad85bc841f 0x1c1e644658b32) (w 0x2cb4339842707fe 0xc3c10783bb0376 0x182c24b84648b33 0xeec5968677053e)))) (q (q (q (w 0x181c2cc830f041e 0x166622e800c841f 0xee42628bb70796 0x181c0dd830f134a) (w 0x16f610784ed00a6 0xc3c2de83bd1349 0x15ce30585728b7b 0x16f42b78607077a)) (q (w 0xb2c5234655841e 0xb6a458c30f03ba 0x1de4458817703da 0x7745de48b1861e) (w 0x22c41f0855b127e 0x7745d843e1861e 0x8f41f085bb0d1a 0xf2c22e800d0f9e))) (q (q (w 0xefc2c384c5176e 0x15bc30381bb061e 0x6ee32a820f0b7a 0x15bc30383b90ae5) (w 0x6ee0dd820f0b7a 0x22b2068c0d101fd 0x16dc2c940ff83d2 0xf5401f8c84841f)) (q (w 0x1c644a580ab002e 0x10cc03b87950fba 0x254412f82ba807f 0x2a542a3880487c3) (w 0x6401087bf0146 0x494006831f003e 0xe4c62e81210252 0x9b41f081dd03b6))))) (q (q (q (q (w 0x181c0e480630772 0x1f244a843e18c16 0x182c1f089ed03ba 0xef41dc826d0392) (w 0x7ac25b43e180c6 0xe041c2885103c2 0x1f440b9456f8b86 0x1a2c45283908ae7)) (q (w 0x2df44a586cb00d2 0xe4621981f1061a 0x115453b83f7077d 0x288c4e581f507be) (w 0x164e22a83be87bf 0x7822dec07d0301 0x8e437d8b77158e 0x1bee49c81708cab))) (q (q (w 0x1ccc38d818d0eb1 0x16dc5b9418d831e 0x46608c800b0012 0xc3c2df895b0ced) (w 0xefc33b8a04831f 0x125c51185988eb3 0x1e8c6a68ade8b33 0x5fc1f147d18f56)) (q (w 0x18343e88183082a 0x14ec2c384ed07e6 0xaa429d86050376 0xed424d801b08a2) (w 0x2c8c17c849d0cee 0x6e1878a230796 0x18145d98bcf17ed 0xee43028bb285f3)))) (q (q (q (w 0x1eac3dd87b68a77 0x86c10c80ef0306 0x1de429d81e10aaa 0xb3c05b83c105f2) (w 0x1f8c35284bf0936 0x34240849d08ba 0x13b41f983fb0b32 0x6ec1dc8b2d0b16)) (q (w 0xc3c265818f0eb2 0x118c26240b78036 0x22c20c7c30f08ba 0x7da10cc2db0dfe) (w 0x8ec10c85bb03ba 0x1d641dc8b2d0826 0x3418785e5084e 0x1d620fbc01b031e))) (q (q (w 0x7da10cc677074e 0x161c006841300be 0x6c0c78219061e 0x2cbc2b8877e80bf) (w 0x2743d4844704ae 0x22c40b4821b122a 0x6ec2dd81e10726 0x3c3b6830f11c2)) (q (w 0x1fdc0ce409d8eca 0x2454327807704ea 0xb440f188c9060a 0x2740ee82cb17e2) (w 0x17c00781810eca 0x1143ea876d0b0e 0x8f4276841911c2 0x13c029823b046a))))))) (q (q (q (q (q (q (w 0xef400d818f001a 0xc3c10c8b2d043e 0x10ea022c0b70376 0x1142f3862908e6) (w 0xc3c00d8219165a 0x2a341c3849a808b 0x123202fca230796 0x302c5c8409d8d4e)) (q (w 0x2c6450440b783c2 0x1f0410b80f282d3 0x63e06284b1038a 0x19cc1878051163d) (w 0x8040574051847a 0x1a2c31283a30742 0x6763598aa8815f 0x1db20e2c5d10689))) (q (q (w 0x15bc3bb41f787d6 0x8661eb8b6c842f 0x5ba10dc23d0bf9 0x644251416f83be) (w 0x8d60fa855e83bf 0x105212bc2a90999 0x14d42d142cf804e 0x178c34142db862e)) (q (w 0x8041238a7c85f3 0xc1603f8ad8848f 0x32a42ad83b907fd 0x151c30589090dca) (w 0x8e43df827d08d2 0x840f7800715c6 0x2411a81ba862f 0xe9e18b872c846b)))) (q (q (q (w 0xf5e0c68aa30ff1 0x2e2c29187ff0ea5 0x126400282b5084e 0x1d943de849b1546) (w 0xb2c1eb87f90f02 0xe9c19186070582 0x3c18b8cf5046a 0x1fc010806903de)) (q (w 0xed43fc4235810a 0x8d401081ef0ea2 0x5440f780090abe 0xc8410881e082a3) (w 0x1c5b88b7f0502 0x5443f7832103de 0x10cc157415183de 0xad611d8cce846b))) (q (q (w 0x20c58e85fb161d 0x285c15a83fd0262 0x87610e876c8107 0x2df417583db0bfd) (w 0x1a0c36083a3074a 0xae615c8b0a856b 0x26bc0ec8251105d 0x1c1c3e2868305de)) (q (w 0x18c20ecc1750c86 0x9c49442518c2e 0x1dcc0c880248583 0xbcc17a4191801e) (w 0x64439e42f385fe 0x21aa0c8c60f0f56 0xe2c02d816105ee 0xc5e1878a4685ef))))) (q (q (q (q (w 0x1e0428a82030d85 0x1d9465687bd0f46 0x103c53485e10f56 0x127425987d70852) (w 0x3dc0ae815901ce 0xe3c4c680ef029e 0xbc19e801306c6 0x64430782b30d92)) (q (w 0x4e0c1800f0ee6 0x28403183e5077d 0x4f406580e50132 0x3a4574402f8766) (w 0x266030800d02d6 0x20f4073c013141d 0x262077c1910306 0x9c3848a6f147e))) (q (q (w 0xf94051414f801a 0x59c0b08a3f01ca 0x3bc030814f024e 0x60c07383b30322) (w 0x48c259844e81cb 0x64407380e5018a 0x3b424b40e58306 0x50c53c8623017a)) (q (w 0x2c06281e100c2 0x125c23b8218818b 0x1f0c59a40e7827a 0x4f407387d701da) (w 0x244467481e081cf 0x3a424b8219005e 0xcec06280e70196 0x60c0c8802f8766)))) (q (q (q (w 0x4c50780e50026 0x9c18f8a6e818b 0xdfc16e8231001a 0x29bc002809881cb) (w 0xf0c072800d004e 0x21fc0a7837f00ba 0xcec0f0806100ba 0x64406283c306fe)) (q (w 0x78202ec0130306 0x49417b4099855a 0xcec0648971001a 0x17400981830132) (w 0x14740f040998322 0x17415680130132 0xc1c2eb80048133 0x2b9c0b085030176))) (q (q (w 0xc404a87d70246 0x256064898d01e6 0x1417085d7060d 0x5ac25981270a02) (w 0x3402d80f302c2 0xcec0648971012a 0x64404c81e1001e 0x17415680130306)) (q (w 0x125a009c013141e 0x6fa02ecb8f15f2 0xe641504095801e 0x183c0ca80950026) (w 0xb6259802c8027 0x208204ac3f914ed 0x3c2d7409988ba 0x9a2009c0130177)))))) (q (q (q (q (q (w 0xc8407481e108c2 0x1dcc4b7875b0646 0x7c00c8183004a 0x23543c040c58162) (w 0x334c20d871e81cb 0x110c072828d0e42 0x16b459f842900f2 0x15641b1825f04b2)) (q (w 0x1942c88b2302d6 0xc840f0838701d2 0x60c4b7875b0646 0x249c00f801900d2) (w 0xc7c4f784510162 0x4c0108aa30c22 0x38c18f80c5037e 0x27bc05884f70f96))) (q (q (w 0x3ec5518499124e 0x5b4004801302f6 0x1f40c18b490eda 0x1ee424d40658042) (w 0x1940bf40798932 0x13240bd40658306 0x1c6c0cc874480fb 0x60c4ef40c5964a)) (q (w 0x1e340d2872881c7 0x4c03280e30e7a 0x6341f0831480cb 0x1c25889010d2a) (w 0x95c47d87510b7e 0x1940098763174e 0xb3c3eb40e38552 0x1c4407182c907c6)))) (q (q (q (w 0x16fc03280130306 0x12cc16440e38ea2 0x16fc0718c07147e 0x38e03280130ec6) (w 0xb244bf8709147d 0x2a8a072c0650026 0x13bc4858185078e 0x396032801301ca)) (q (w 0x1db406683e11139 0x26c051807f0f92 0x18c255860b0012 0x12c40c2818d1202) (w 0x4c0c180e50a4a 0xc0427e40e780ca 0x1acc61d40e980c6 0x3a409489450936))) (q (q (w 0x206c4a8816f03c2 0x63403180e70052 0x12ac2578901030a 0x4c0c185250962) (w 0x264407280e300ca 0x2302071c01300ca 0x1841df81e1078e 0x2ba404d40e580c6)) (q (w 0x3b60c1836e81cf 0xf8c29287091581 0x194009818301da 0x2b0401580e681db) (w 0x3b4164818d0a4a 0x39e03280130306 0xac1f883570985 0x149427d8ac1078e))))) (q (q (q (q (w 0x4c0c182c9031a 0xae07180650012 0x1494560815b0059 0x3c406580e4805b) (w 0xf8c01382c101ee 0x60c073802b005a 0x172015c0650026 0xac0c28039004e)) (q (w 0x19400480130306 0xb600989908057 0x396032802b0962 0x1f241f080cd09f9) (w 0x26c051807f0eda 0x18c60384ab0012 0xac480860b031a 0x3940c281830592))) (q (q (w 0x107a03fc0650026 0x33d43f784030b2a 0x5bc15d81e101d2 0xa440d801912a2) (w 0x301c031860b00fe 0x181c25584af1202 0x3941648185031a 0x4c0c180e30056)) (q (w 0xf8a00cc065000e 0x194009818d1546 0x12ac24c4029803a 0xa401382c91736) (w 0x640328013003a 0x109c5118cb6803b 0x6345cd84ab092e 0xa600c80650026)))) (q (q (q (w 0xa0414182111a3d 0xaf440587b28057 0x109434f86a70cd6 0xac3b68717165e) (w 0x106465b85bf0cf6 0xf0401183bf081e 0x2a8c3848ae90f7a 0x24a407b84290c0e)) (q (w 0x32c5cd85771446 0x740c184b101e2 0x194014860b0032 0xa4258805d0026) (w 0xb400e80090306 0x76006801980ca 0x103c5cd83e50895 0x149456784cf08aa))) (q (q (w 0x60c30581270962 0xb400e84ef173e 0x19e423d8ace8047 0x8c0c6805b02c6) (w 0x13bc00e8127173e 0x7601680130306 0x7600e80130ec5 0x117c00989c70309)) (q (w 0x8c2778a548047 0x76016801d08be 0x644b981310019 0x7600e8183110a) (w 0x8e3d580131095 0x26c04f82130069 0xd649683be8053 0x205400c818305d9)))))))) (q (q (q (q (q (q (w 0x8e011805d8306 0x19600980c50e79 0x27840bd80491205 0x1740c18065138e) (w 0x3202ec023003a 0x645cd849708b2 0x271a03fc4b100cb 0x1fc292800500fa)) (q (w 0x1e3203ec1830962 0x4c45f87530336 0x1cf400c800d0306 0x2404032407d80fa) (w 0x7403e4065887a 0x18d2011c05d0046 0x8e02e80230306 0x4c02ec7270f19))) (q (q (w 0x20643db407d8046 0x1db43d98781044a 0x157c192889703c6 0x1ef407983cf0f1a) (w 0x64009849906a2 0xe5203fc1830196 0x1dcc3d98781174a 0x25c17d8cfc8137)) (q (w 0x181c29c869b0726 0x2e6c27d80cb0822 0x1ef404d878c812f 0x15d403f80970eda) (w 0x104420e8049009e 0x13ec06580a7027a 0x8c00e80130306 0x2e6c0058441088a)))) (q (q (q (w 0x1f4303843d1202 0x19401180130ec6 0x1f60c9872880cb 0x1e34011876500ca) (w 0x8c00989910026 0x1fe33c816280cb 0xa410a800d1222 0x12ac257890100c6)) (q (w 0x7400c80050a4a 0x6340c2818300ca 0x32dc00980230592 0x25e011802c8053) (w 0x1404b84b10a49 0x740c18029196e 0x12c44c8401d80ca 0x2a8c01987c08053))) (q (q (w 0x55c3b14033831e 0x8c00981830a4a 0x4c4c8801d00ca 0xaac3b6401d8046) (w 0x4c014801c80cb 0x4c011805d0046 0x3040188ac0803b 0x2fc05c852501e2)) (q (w 0x228c24b8b9b017a 0x181c00e80130306 0xb400c800d0962 0xe4019800c8047) (w 0x4c0c184b10046 0x4c02e802d0032 0x12ac603807e8047 0x11ec5cd402980b6))))) (q (q (q (q (w 0x862019c52502c6 0x125c01984ef09f6 0xa602d80290067 0x60c092805b0065) (w 0x12c4011800b003a 0x4c3c64033805a 0xe403e87648073 0xe401980288073)) (q (w 0x2c00e8183024a 0x4c3b1802d0046 0x60c19b801c8027 0xca400940238026) (w 0x8c00c8183003a 0x68c4b1874e8027 0x1e245f187390886 0x1dc200cc1830a22))) (q (q (w 0x660098019001e 0x1db200ec2010b1d 0x8ac3b640238536 0xb61b383a28053) (w 0x67a019c9310ed9 0x1a0c3608ac30c3e 0x20bc3e282870512 0xdac06b80771992)) (q (w 0x1f632a876c8073 0x2c2a03fc23f0ed9 0x74446740978056 0x14640188cee8137) (w 0x27e0e084d3147e 0x1f1432486c10139 0x1be21a815300de 0x28e24784931341)))) (q (q (q (w 0xa1c05740a7886a 0x2fe089876c8173 0x25e0f882b9012d 0x3060348ad90c25) (w 0x32e30282770f79 0x32a066c1f10182 0x1e04066876d00ee 0x30ec3d187ab1322)) (q (w 0x32065c16d0f1a 0x3360358bc70ff6 0x287c022890f0799 0x35e18781f10ec2) (w 0x1ecc25680c10d69 0x38e03480968183 0x1dcc0f880d70181 0x215406586051a86))) (q (q (w 0x1e3413587bc8183 0x39e022879681cb 0x1dc3c080e50f55 0x32c060876d0c0a) (w 0x3063d1816d1322 0x302065c0130f31 0xdac08940c18c16 0x37407340e9821e)) (q (w 0xaac0f880cc81cf 0x25c034819c819b 0x3b6219879903e2 0x92c15a40ef8f6e) (w 0x22a433385a304e2 0x1f14219828f0c82 0x1dc4c287b70c8a 0x1eac29980ef0eda)))))) (q (q (q (q (q (w 0x3c607487bc81df 0x3043c080ef0f45 0xf542ff40ef9876 0xd9c1b288a90c9a) (w 0x224434786450ae6 0x1ca43fe8299086e 0x120a091c10f0c26 0x1db41b589850f8e)) (q (w 0x1edc30380f10f7a 0x30ec07780c10f02 0x3be3c680cb0f46 0x168a078c0c10f6d) (w 0x17a20a1c433056a 0xd940a182930942 0x22a4341848306ce 0x259c32287c509ae))) (q (q (w 0xc2429987cd144a 0x1db20a7c433021e 0xc49a80e381c6 0x43c184853307ea) (w 0x55e04b876c8007 0x1e5c051806900ee 0x53c00187b3008a 0xe3c087ab0866)) (q (w 0x16c11d88e100a9 0x219400688f307e6 0x6c24b845108ba 0x108202ac16d061e) (w 0x1543d986ed13f6 0x127444686a30ea6 0x259c321864509b6 0x200c3d587cd144a)))) (q (q (q (w 0x2df202ac781021e 0x1a8c360842107a6 0x114c37686b7108e 0xc4430e84070d5a) (w 0x125449a84d500e6 0x36c06c87b307ea 0x5543b6805501ce 0x200429987730246)) (q (w 0x1e0408787ab0866 0xc3c41640038006 0xe00187a280ab 0xa039c0550ed9) (w 0x6c2001c0f101de 0x28e3c0800301d2 0x295c6208607103d 0x28c3b6828f00ee))) (q (q (w 0x6ec07887c50d06 0x28e3c080ef0006 0x28c4c280e30ff9 0x6c2051c7a30f02) (w 0x208a052c773014a 0x1cf443381cd06a2 0x1dcc09180a5021a 0x214c3c0810f1006)) (q (w 0x3c400180a30f46 0x3402001c0ef0a66 0x1e32051c069012e 0x6ec3d540038006) (w 0xb142f740d9832e 0x1ae438281c70dda 0x1b8436f88b30c4a 0x1db44168527027e))))) (q (q (q (q (w 0x15ec0eb88e309ba 0x181c1fa87bd06d6 0x65c3d587b70f66 0x1e0406c810f0612) (w 0x30600180ef0182 0x3663b6828f107d 0x4c40180c10f45 0x163414f40038006)) (q (w 0x7b413781e1043e 0x1e32060c65103c6 0x44c0fb40038006 0x1db206dc10106d2) (w 0xf14365889500da 0x134c51f85190aa6 0x127407d86b080db 0x2e7c0068a2307be))) (q (q (w 0x117c06d875300da 0x1eac3098435055e 0xc3cc87290f02 0x87c414832280db) (w 0x2c2c13e87bd064a 0x36e15581f10c0a 0x134c071c67d0ae9 0x22c0258b9f07fa)) (q (w 0x10ac27185188097 0x3be23e819e81d3 0x3c6074832b0c3e 0x1841a584f3087d) (w 0xb8c0f080618382 0x3c439e832f056e 0x1ef41b58a530096 0x33943028289050e)))) (q (q (q (w 0x1c1c33386830d82 0xc2432186450f8a 0x220a086c0fb0eda 0xcb419581e5158a) (w 0x3a4185819e8247 0x48c5298689106a 0x34430b861b0cb2 0x27a091c36b01a6)) (q (w 0x12c5cf870b106a 0x1f5a020c08b0082 0xc40798a7707ee 0x7843ad83330192) (w 0x220c142804100c2 0x94415b81c1002a 0x1ef41b581230e7a 0xf7c08681750c0a))) (w 0x40408581070ea6 0xc24299816d01f6 0x1e6406d876d0bbe 0x63)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1040451373576437791),(2,121510666362994),(7,1581239),(8,747804643539490373091471999016),(9,1761313),(12,128649974784033),(13,1058472920454586482),(14,1360118426701742121),(17,106115422855214),(18,450590),(20,102815948431406),(21,833264898855452814),(22,11806208973588706730016),(23,2431073901546828881389447290776287662224646289),(24,180359078414867258712341548168885461406868401903853582),(25,1080990919329636398),(26,118211728785612),(28,20771155045774608175299122567978410009),(29,6936818041063652671602),(31,2292172283452076152651161182404639),(34,129208120172658),(40,76171182131349937166835826),(42,8855495628298892206194),(44,16173719607),(46,105563720712225),(47,8855477605104020938866),(48,596753294007457792766359249038),(50,132503030603822),(53,1040428282691068039),(54,2687559700233847884176570316612524841678143519),(55,3579060181061500846097),(57,8855495628298891706414),(58,1080990366688133217),(60,981902929555505267),(61,12550791311),(62,1058448727105191982),(63,8855495628299160141870),(65,8855495621701285437579),(68,7969961809429587419274),(70,124257364500594),(71,2072688),(72,1008911880117485601),(74,8080597252170094690443),(75,127005875363982),(76,1098996516981465202),(77,37222278560234260733345524104972861574),(78,130576975463104840372322318),(81,8634116660276855398415),(82,86748729411873682852413466),(83,3579060181060963934222),(87,8782565628357388804040473824280608),(88,1008911880117420065),(89,4746653364659077254964210093744160),(91,9334894775044209459368),(92,71946777627503729082699564317621436448),(93,1581215),(95,571983608904440034286702428186),(96,50183488872411938757207944012799418415),(98,7084252369418885275673),(99,12550791327),(101,942113),(102,8892371075658985644146),(103,1103506163989913714),(104,1841989291702673418),(107,8892389116446311309426),(108,91280319356807739741790239),(109,4888632698093015678728650686423071),(112,76170591614823062464512032),(113,114856623742925006692909116),(114,623979812445467708750915952654),(115,8671010108833265868823),(116,1585335794821341216),(118,571984519952754291402007650336),(119,123323420671523352180162585),(120,7139717694814058793411867662614553),(124,1884353),(126,1841989291971141638),(127,1085494515534733454),(129,58034269075629479643529248),(130,119857236893723),(132,458093129016449870434077507610),(136,127005875363897),(137,571983612962746249051568865306),(138,623994323983066653080077697088),(140,95668183212179),(150,1040451924875534483),(156,837756402579759239),(158,4462669911486872350414054800654482),(160,71032915280008501645238386),(161,8357263914729320231337805423673376),(162,37783101309056862373797917),(164,554655170651359818974784380945),(166,96768432914478),(168,1058469619772547207),(169,1288047087694561297),(170,4169256924873861890079),(171,127005875093550),(175,842269349062525062),(178,8892389116448727556210),(180,127008023060646),(187,1058470170803470504),(188,720663361889640583),(195,1085496717980688557),(207,15054128499941815549984),(208,1035928529945018465),(211,1302583),(212,8338914727845095194738),(213,69823804974937088873193587),(214,70729023424472431599960202),(215,123705729720467),(216,1843324),(219,123705729695897),(221,1058472921126355058),(226,626465971271593633750669525106),(227,94905288935630121780789279),(234,15772336283),(236,67964975687496516790511507003754594318),(239,3579060207450853728281),(252,8486484176832459489395),(253,123159932805149),(257,1032479775902164654429017956383),(259,1843312),(263,10671595665),(266,126458266804338),(267,842273747042017394),(269,9335110974215608688754),(270,72846340961464289342849070),(272,32340684347767820887670790),(273,1085496714558021798),(278,477897751978258548609990639755),(279,1058442131310518414),(282,66196436765371991681392654),(290,940939013525822806082506416157),(291,34456489031063755081211922),(292,130868618266211813188427790),(294,1139531115805499549),(295,47189460052425859396275059923991371802),(297,2515298594621383673889181499916316),(298,6419800242508404088858),(299,990912328974418034),(301,842273747243212914),(302,8523224525001301680266),(306,710606902395427608525661249562),(311,11142342363015744405542),(316,37782326473739374294351901),(317,9334894775044410531954),(330,1288114707726852110),(331,66196436950019579624816654),(334,309519165923789306921090277405),(340,120410953375858),(343,66196436693305051794628622),(344,72845455256526777952116872),(347,8892371075658583056529),(348,127005875413167),(351,1080969475833340048),(356,1008911880251703329),(357,100617462112370),(358,102816485367922),(360,134155586650226),(362,102816619585650),(363,1080990919330029703),(364,134155586912370),(365,4169428075403664547854),(367,594281647309348227890413715571),(371,34156102444244243623182365),(372,34155733486824979280683033),(375,114859759342597481028821024),(376,940872212995096054234085949512),(377,115461137539186),(378,134154512908402),(380,1445681321056919578),(386,1085463728604979335),(390,1499200),(391,129208120270962),(393,1139534415481356442),(395,71032952232041246404968562),(397,508963939410108433),(407,2103172047373022330904),(408,8265006138415116664865),(410,842271545871089778),(415,105565532872871),(416,105565532897432),(417,19647110820272602746191886),(420,87421443252270),(421,72845455256526777952116878),(424,118211795427442),(438,15705333875),(440,623992510225402346361575964719),(444,1022629754909434637268208181262),(445,869297544567799922),(451,124808731189362),(454,9664061455),(456,4685689757392588326310657392893978),(459,131957033410728),(463,19647258430254539801411598),(468,8486344547653704007794),(470,48362899551845720439398433),(474,1058472919313989746),(475,220457719136328),(484,1040455772226904199),(492,911158025053400114022767263788),(494,1044962122311319761),(495,581901642010853752857947226247),(499,123159664853081),(500,435805674616520401644369838214),(502,8633859946850014077069),(503,16108036233),(512,1053962723422060682),(516,12987070839973862924320),(517,1974396),(523,7969961764346053345294),(529,139104664330354),(531,118211795902578),(540,111234162421339913628229664),(541,1017933926738837618),(543,132505379938449),(547,1080969473349263407),(548,123159598211216),(550,131956429430928),(555,120410819158130),(557,120410684416114),(558,118211661160562),(562,5111761502976603751697256352907378),(563,70730241085215083955568755),(564,15436898419),(565,4206258514807447158802),(567,3732416480631746550397719739105311),(568,129207784546347),(570,87421510361227),(572,124259109585010),(576,123159866613912),(577,96722588789153246367678496),(578,101717107900569),(579,1017937225072656498),(581,65587804742749496837095438),(584,97318390079534),(592,1837521980254511180),(594,1017933926604423282),(595,83566574952471),(598,138553499271261),(602,7342313101426514198542),(603,102816619479154),(604,123159866687693),(610,9298217486069867888754),(611,995413179554685074),(616,1058473471284658290),(624,101167351881842),(627,37480131907821365445066780),(632,139103053766856),(634,129361814499863264477052954),(639,86747179358447586068660250),(642,1504246260704862239),(643,1585320401255899168),(644,986407080079966322),(645,100617260425262),(646,8080516178031825715357),(647,76170591763467142023053466),(655,1044962121572802695),(656,70730278001254219290083443),(661,1040433780785995891),(663,118761685409906),(664,102816686727282),(667,986391685037809803),(670,990912325082046578),(672,6936818041062914310258),(674,14630608971),(676,37783211921946417352228890),(678,132503232192687),(679,14508844018487257410486286),(683,896319142465953906),(687,837770147146121331),(690,8670811988390866919538),(691,1504264402646474766),(696,581900130225930512271197724686),(697,19647110820264355939172366),(703,1098981675721973874),(704,85766269542459),(705,33853944816841031007174696),(706,37480722275694266527842348),(713,986406530055766216),(715,1135037413930401981),(718,1035930730914758803),(719,1135031363327901810),(723,1135036313881682090),(727,1491103),(728,4612203982417885093917),(730,102816619380850),(731,87421711704209),(733,1135031362992357490),(734,87421510361223),(735,120411020517490),(736,1099002566443196530),(737,846779546565165170),(738,842273746303672434),(739,842274297670320242),(740,76170960554222431746990194),(745,1098993770350174322),(746,869297544567668850),(748,16443400371),(749,138554908549300),(755,986406527370879090),(756,1837531326975754294),(762,8670816494190054449266),(763,1035946124077547667),(768,130872971774374953070362638),(777,9663930383),(778,1049459124130234482),(780,164380478373928),(781,222652312666118),(783,224853617901608),(784,43525941701110663804837920),(787,109412398870107955571154991),(788,120410952908914),(789,3318029),(790,594282251772267059997515833458),(791,3318037),(793,3318039),(795,3318043),(796,8634062633023911026802),(797,3416349),(798,3514653),(799,1017933924859535474),(803,116560246309013),(804,3547423),(805,1058448728715944075),(809,1801502529956790326),(811,3186983),(814,3350823),(815,3186987),(817,34154552733070276901994527),(819,3481903),(821,3547439),(822,1032495794575179479632694444058),(823,13355929156955920621615),(824,8892389092256384262289),(826,3383611),(827,1058472920589369458),(831,65893947393870761792094364),(832,986376289995858054),(837,3547457),(838,1135031363193684082),(839,4169256927621567168529),(840,1819516928466272310),(841,100617461899378),(842,1058469622188793970),(843,222656742391880),(844,139100906021032),(846,279806791223248859705035194399),(847,37783101309053013345042446),(848,9298154424128265937010),(849,3481935),(852,4462667441652123926058495919726737),(853,3318105),(855,1017933924591100018),(857,950361788238839923),(858,32342160285446053338234894),(860,3514715),(861,1135031363462160498),(862,1085496717980950733),(863,71032730817071915745009831),(866,1135012671697158205),(867,8338910223695779127410),(870,96217939026059),(872,8080642274973436698738),(873,124255217016946),(876,2974017),(877,2973999),(878,3948044635120968810538),(881,1085494518957662409),(882,1049441529796853926),(883,1035928531555958927),(885,1589829498441433102),(887,1040434330541809778),(889,3383667),(890,1053963273782337650),(891,1679904787778666545),(892,12322934006825852723217),(893,18136064199188913963876374),(894,309519165923789306921090285597),(896,8633918497494601515146),(897,1053962721878720659),(899,3416445),(903,87421711761561),(904,990912328974811250),(905,126458535796883),(906,846779546564911218),(908,4169401058205423108110),(910,126458199670800),(914,3579082722150455705617),(917,986374640459923590),(918,837770147750010995),(919,9335110950026084720754),(920,6862891440529069260833),(925,101167351988383),(928,123707608785053),(929,8265006138415385100321),(931,1040432681274458250),(932,8043645193034236903457),(933,792352958149339777467081490464),(934,8486484144393913065499),(936,986406525491798130),(938,990912328102273183),(939,69823546729544850863652978),(942,111225787599529898595065903),(943,8486326528306452881555),(944,1040455772025577647),(945,105563720744993),(947,1414190210337841178),(948,990912325216264306),(949,12685074613),(951,7490076195850933231630),(955,842273747041992818),(956,1058473471284396146),(957,10994750418568285085706),(958,34155991687204313848209440),(961,1581171),(965,87420772114478),(968,12987642854854053601312),(969,2398324453953180532767),(970,34155733468821026131673119),(972,1753203),(974,846779546565034098),(975,70729023419928145478254618),(976,93469629595694),(978,1135030266030686301),(980,131956428898385),(982,123705729630353),(984,1032495794575179479080858001434),(986,4612167956919937654801),(991,842273745229897842),(994,3383583),(999,1135036313881665675),(1001,1008925627771396248),(1003,119311441690777),(1004,3383599),(1005,765690009562390577),(1006,34155733468806181718056982),(1007,34155733468816078933450784),(1008,12282380345),(1009,1017931725836279922),(1010,76169078846690581281251389),(1011,990912328974688403),(1012,71334740879533037279838348),(1013,1058472916428152946),(1014,1040449723704696946),(1016,1040432130981781618),(1017,309519165923618152542258733070),(1018,11806425149669892284448),(1020,1884374),(1025,1753270),(1026,1884342),(1027,990912328101912715),(1028,11142315338119512449038),(1030,1044962120431952007),(1031,8671010163816297185394),(1032,123706803478673),(1033,8634062633022300176498),(1035,138554908508345),(1038,1085468127255675049),(1042,10551974489564368805902),(1043,118759470784647),(1045,716158662213771398),(1046,1080990919330029743),(1047,19647258394216945615552526),(1048,106692315775975039995224123),(1049,1139513522008596634),(1050,3514721),(1051,37783101309053012002709530),(1052,1585386373430124576),(1053,29319845686888028321480733),(1056,3579078221848289452046),(1057,37783211921949166198521888),(1058,986406530055225478),(1059,3383643),(1060,842260551761551505),(1062,3416379),(1063,2580767),(1064,102814874558598),(1066,16174759991),(1067,87421711769734),(1068,4612194984013112664081),(1069,1085494515534741673),(1070,34154552733070276633559054),(1071,139101107093537),(1072,123158188392481),(1073,72544035516921804625961057),(1075,123709622239385),(1076,102815075917971),(1078,986391134678147211),(1079,11585609222868661927962),(1080,1445775333328044058),(1081,120411020517523),(1082,986394433816969373),(1083,102815008776326),(1084,842273747645841542),(1085,123624471534788698534379552),(1086,1058470172011749515),(1088,72846451511323793389117610),(1089,19647258394225192422604814),(1090,120407261962387),(1091,3383631),(1092,1058449279075737739),(1093,102816619602073),(1094,3416411),(1095,2730433400723600564246),(1097,1085494517078286505),(1099,1040432130981970062),(1100,87421711687815),(1101,19647110820264355939139598),(1103,120407261962385),(1104,1771099121151472033814),(1105,118211795427475),(1106,747675611052908593),(1107,102816686727315),(1108,3481969),(1109,34156139261156903793066016),(1111,129206173802669),(1113,3383659),(1114,72844680538322124993282214),(1115,4612122915974116999197),(1116,34156139382775536758947882),(1117,9298167922280885215325),(1118,76170480961397262013268129),(1119,87971601817747),(1121,102816753819802),(1124,138554908508349),(1126,11142315338119445266446),(1128,19647258394225192691040270),(1129,123708011438234),(1130,32340979549718945017839630),(1131,9297924710858509262909),(1132,102266259202091),(1134,129207784136843),(1136,129207784038539),(1138,103915594293390),(1142,120407194820742),(1143,14020088508102268911676),(1146,1013431426891849943),(1149,118211594215559),(1152,123709622509772),(1154,12281339943),(1155,105565532823704),(1156,12282372265),(1157,123709890977992),(1158,1058442130840871051),(1159,1085494518957334663),(1167,515043206896254627164032450700),(1170,1139539913039519898),(1172,972877036053012616),(1174,14430126281),(1177,127005942538286),(1178,2951812335760220307470),(1179,127007620407462),(1182,11806479192865420607517),(1187,134702725243050),(1189,29319698112917294823981070),(1190,13577312604387119996975),(1191,1008893188419747873),(1200,1585329197751697440),(1203,29319698112917294823981078),(1205,1085494518957400233),(1209,10671570977),(1210,12987070831177367224352),(1212,1008924528259776664),(1216,88521356574736),(1217,1040450275607986314),(1218,10551947470166701637663),(1220,309519165923789298674753200160),(1224,123158188507169),(1226,129204093018158),(1233,986403780672577675),(1238,1860105407788875790),(1239,1842040971433844776),(1242,123149664657439),(1244,1053937981860438159),(1246,1657386792527601681),(1247,981886983818403975),(1248,4169297444625050714129),(1250,129207784169611),(1253,127008023134343),(1255,4612208486017445355549),(1259,9298240006267967611082),(1261,792729753094414482),(1262,11142306355109513519118),(1263,87971601719431),(1264,123705729687694),(1266,120960976511003),(1267,14429134931),(1269,12765709898993713274909),(1271,118211594018951),(1272,29319845722916825407553565),(1275,34156102444244245569650720),(1279,11584848044703789326362),(1280,1040455773166428295),(1282,127008090284233),(1290,37783211944482009621430304),(1291,1058466873409265803),(1292,1058466873409495179),(1294,824257699600760999),(1295,127008761258150),(1296,2072672),(1297,127008090284167),(1298,29319845686869884500394006),(1300,1058449279075721355),(1301,1058442681200550027),(1304,1058452027854921882),(1311,121510733349021),(1315,8560329705972183711912),(1319,12323397936965664063568),(1321,11806479192865622130720),(1323,11806479192865622065184),(1324,102816619479187),(1328,1360122824748253201),(1330,109411734719749163661615131),(1334,13577366650333239771233),(1336,237499880882190),(1337,8670987639222433071242),(1338,1085496714557874315),(1339,986399382491603098),(1347,4169450606599229603872),(1354,131957033476273),(1357,68613440138143526198296711),(1363,648596970684858415),(1365,1058448728716075162),(1369,123705729720462),(1372,623994626214584615929455706284),(1374,11806479192865420779552),(1375,1747432393037717551),(1378,1819489987075645487),(1379,102816485294234),(1383,1053963273782313099),(1385,37782510941170765541007377),(1388,1085463728604979342),(1390,1630361895557619754),(1393,8670987648018593210506),(1396,118761685377159),(1400,1855536378965327904),(1402,106115288629401),(1405,9298023808193931870364),(1408,126458267320463),(1409,126458267320454),(1416,98416962199694),(1417,32644945066125572801159182),(1419,1040449725651321031),(1420,15638126793),(1421,13577312604388730609711),(1424,1067476819429982364),(1425,127008760782983),(1431,86871082655759),(1432,1657386792259026961),(1435,8006751720835307077793),(1436,1058469622188712090),(1438,12987070831177165439005),(1441,1945617167941189646),(1444,96218006151303),(1447,711653962940539014),(1450,100617260753031),(1453,102815008710798),(1454,96217938935951),(1459,102816753819818),(1460,842274846889312426),(1461,87421443252359),(1462,995415378779332754),(1463,824250002012627091),(1469,13577366650333239451665),(1470,1585329197751664672),(1472,13356005721448724906026),(1473,1504261105521393678),(1476,87420973490319),(1484,96217066512527),(1487,1058466873409249419),(1488,1040432130646196270),(1489,131945757810735),(1492,131957033476264),(1500,15975173134797290864663),(1503,119861063278730),(1509,128104850071694),(1512,8634098642579275219111),(1513,3874275668825586860072),(1514,3874275668825586860071),(1515,1288055334098952214),(1518,37783211921949165929889821),(1525,13356005721448725102634),(1528,1080990919329906854),(1529,788217906391654539),(1530,1058472370967634059),(1531,8707921672960638042284),(1532,8043483061248158343201),(1540,132503030833198),(1541,842273747646120104),(1542,119857237434461),(1546,990912328102273181),(1547,1058466323049701515),(1549,96217939001490),(1552,11677196303),(1553,1044962121572728967),(1555,101167351849095),(1559,1040434330609311916),(1560,1040437628540108969),(1561,8080516174183870578843),(1565,1491059),(1574,1504242962169978911),(1576,1139539913039011979),(1579,11806425149670160719904),(1580,197919140020263),(1588,120407261962397),(1589,1824026575072108616),(1595,12987034802380415344672),(1596,788217906391629969),(1601,15053002578592818323462),(1610,12765583798204147130397),(1623,6899906535768945041547),(1624,127558852329543),(1627,1884275),(1628,96768164479022),(1629,842268248410013742),(1630,11142045110595588571147),(1637,824254950418817166),(1638,2398346971401226027025),(1640,1080969470195408960),(1644,792357796324418850233786949664),(1646,37782879876034095910985742),(1653,981871590655615111),(1654,53198971783200660266270860),(1656,37782510950181813489213480),(1664,128655344123947),(1666,19647073926784454924427278),(1674,8634098644228005576842),(1680,10551803340134145040398),(1682,3948040130967558660110),(1685,128655343083563),(1692,138548934877277),(1698,119859249930267),(1714,1035946125889568951)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2573631 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb0c020c0f1065d 0x294c1a68289050e 0x18143de836b14ae 0x1f1442686830d82) (w 0xc2401881730c86 0x1db403b80db0eda 0xc3c087ab01b6 0x4441d0403180da)) (q (w 0x54c1b587c50d06 0x30ea025c7290f7a 0x1ba40a140318062 0x13341ef884480db) (w 0x3b43b6409f973e 0x3ec0b980770193 0x1b43e28799013e 0xd9c1b4875309f2))) (q (q (w 0x1d9a04fc7b70a66 0x10342c284e70202 0x25845be83db08da 0x19d445488350b46) (w 0x22ac34186870d12 0x157425e809f0906 0x27e3db84330bd6 0x1edc04f828f0191)) (q (w 0x30ec3c080310006 0x27c0188610813f 0x27e416876c8063 0x32f2018c0310f55) (w 0xfcc5a140c983ca 0x36e14785710492 0x1ca4287805b123d 0xa1414683fd11c2)))) (q (q (q (w 0x78c0fa8883001a 0x154c50f84d107ba 0x1abc35e84a5077e 0x18140b2830f12d6) (w 0xdac03b81d500b7 0x181406b87bd0eda 0xc4001878102ca 0xc400181651006)) (q (w 0x1edc21980da81af 0xc3c02a876d00ee 0x1b206bc0d70062 0x200a016c683005a) (w 0xc06b806d8352 0x1e343d58031061e 0x240443989828063 0x242a06bc3f707fa))) (q (q (w 0x348206dc003140a 0x120c03b86830f8a 0x1d4c44b83690eda 0x133c5cf804f0092) (w 0x21cc511800d01b6 0xc01880d70f02 0x120c17c876c809f 0x1ef407d836b0226)) (q (w 0x13c47a8607099e 0x1e0406b860b0f6e 0x30ec3cc80030062 0x35e3058030809f) (w 0x13a44eb84c70989 0x76c5fb40db861e 0x7d450f8bf108ca 0x114539800d07ee))))) (q (q (q (q (w 0x15602a830f0d5e 0x35c30380db10fa 0xc01880450d5e 0x1b2018c04f061e) (w 0xc0278031061e 0x13e4da80318f1a 0x152036c0cb0061 0x4c40140d78c0e)) (q (w 0x2e7c30580d701b7 0x624027875309de 0x1e3403680030062 0x13e37187988063) (w 0x1522036c36d09e2 0x4042d981131a02 0x5b43de875301c2 0x1e0403686c501af))) (q (q (w 0x1b626980310006 0x99469087611841 0x1eac3a983c50202 0x1bf43de40e18f32) (w 0x1ecc3a9843309e2 0x1e043db80e10f56 0x134c018836d00da 0x13a036cc3b0006)) (q (w 0x1db2027c03106da 0x1ef41e289890ec2 0x1e643db87ab0f66 0x13c61d878106da) (w 0xc03684f9147e 0x13e0b689910062 0x1b1406b8d390f55 0x1b601887810c0a)))) (q (q (q (w 0x35e1dd86e30a41 0x49c26680950b25 0x272c39584cc81c3 0x2804070884501db) (w 0x13c036836d0f32 0x35a036c0030062 0xdb4001806d0772 0x13e61d804f0062)) (q (w 0x19d469080a3069d 0xda424186830f8a 0x9c2036c7810202 0x1dc147802d0fb2) (w 0x1e043d587b71a02 0x14cc41680a38eda 0x30ec027803106da 0xaba027c78d0196))) (q (q (w 0x35e3948613086a 0x31ac2f88c77076d 0x1b2c38686530d22 0x10bc2158287015e) (w 0x340403b82af11a2 0xdac06b80cd0eda 0x1e5c15486050f7a 0xc243d587810a66)) (q (w 0x3484427886e81c3 0x3ce3c0810106d2 0x1ca430980a70095 0x107a025c781019a) (w 0x28fc37a83bf00c6 0x15e41f985ad0aa6 0x274337856b0852 0xa1c05786cb0dc2)))))) (q (q (q (q (q (w 0x23443948753050a 0x340403b8ccd01e6 0x1ef41b5804b0eda 0x1ecc3d587810c0a) (w 0x264429380e10612 0xc018804f02da 0x128434b81d880c7 0x29e247849f0a26)) (q (w 0xfcc01388070115 0x7842b582b10696 0x70436782e30a52 0x1cf42698c6b0c3e) (w 0x29c01c8517033e 0x2740748429085e 0xa2405786cb0dc2 0x3cc4688753050e))) (q (q (w 0x340466680770e52 0x1ef4025836b0eda 0x1e04299816d0c0a 0x18c4b583090f66) (w 0x2644001804f01c2 0x9e01887ab02da 0xe61548acf01d9 0x1ca4025cb99012d)) (q (w 0x18e3cb848f00de 0x133c24183f314c9 0x1b0407d868b1166 0x18c5be83910d96) (w 0x13e4293853d0072 0x1b43a98611105a 0x14cc01387b70146 0x5b44c8804f0006)))) (q (q (q (w 0xc43d987ab0f02 0x9c42a8772804f 0x259c5dc86ca80c7 0xda42df849d16fa) (w 0x1dcc3c087530202 0x1ef2037c8030866 0x134c27c89611062 0x1e04401806f0072)) (q (w 0x18c3db87b30f56 0x5b44c8804f0006 0x18a2013c0270062 0x9c3c6403981f6) (w 0x23441b581b0804f 0x1db46808077051e 0x1e0430587b7105a 0x1e34018802706da))) (q (q (w 0x18e3058026809f 0x1d5a037c607004d 0x25e27484eb11ea 0x26f4394804b01b1) (w 0x13bc29e87d91152 0x15ec3a986830d0e 0xdac3d9806d0906 0x1bc3c087b70f7a)) (q (w 0x13c013803100c6 0x32c027c78d0006 0x2c4c4f288d480c7 0x15ec3b68077051e) (w 0x1ca43d9836b0096 0x14f43de87810f6e 0x181c305819309de 0x9c02780630ec6))))) (q (q (q (q (w 0x1e34018816d0006 0x16fa025cc3b0063 0x2940b884a710ce 0x1dcc04b825701f6) (w 0xc401388030f02 0x36c3c680030096 0x9e65b80038062 0x1fe2018c10f0f45)) (q (w 0x1ef43a984f904ae 0x35143c0810101f6 0x2ba2025c0270006 0xaa027c0690916) (w 0x7bc5aa83210596 0xa3c03b82da8057 0xac3b640638f6e 0x10cc027806300db))) (q (q (w 0x13e3db87af00ea 0x20143fc86051442 0x12c01380030f7a 0x13e02787aa8097) (w 0x18e3db82350f55 0xc942708a2b0019 0x1db41558a530056 0x1a403b86130d0a)) (q (w 0x182c3d580e50406 0x1be1b587a30bd6 0xbec17e81c90279 0x1f6c4f5846f0ea6) (w 0x1ae411d81e108a2 0x13d40068ccb1606 0x1a43b68151045e 0x85427f8173130a)))) (q (q (q (w 0x1edc027868f0e52 0xdac001816d00de 0x1e043d1810f0096 0x91a027c027000a) (w 0xd3c5298a57015a 0x1f144268683038e 0x1be087836b0c86 0x1fe4001804f1009)) (q (w 0x1bc4c2404f8006 0x2cc46c876d0df6 0xdac184816d0f46 0xc3c080310f66) (w 0x1fe4013804f0096 0xc600188050006 0x9c00180390ff1 0xfcc12a40398062))) (q (q (w 0x28fc1e087110056 0x24b4580849b0272 0xaa40b686291606 0x9c00180390ff2) (w 0x9e00188050062 0x1b0426089e712e9 0x136432187c5111a 0xc841658a1c8057)) (q (w 0x9c3c64031863a 0x4c00187f8804f 0x4c3fc4003804e 0xe64d686c0804f) (w 0x133a025c1f51845 0x49c04a404f93ae 0x256053851680df 0x273c26f85b304f1))))))) (q (q (q (q (q (q (w 0x289430484ac8147 0xba052c7ab0866 0x7a4116824304b2 0x1db4153828104fe) (w 0x1ca403480770386 0xb9c4e089350ea6 0x3543d9873d07ea 0x351421980a501ce)) (q (w 0x200c3c087a30f6e 0x5b400787ab10aa 0x3c3b9402f8c1e 0xbe3c1802f014b) (w 0x125c24c8455162d 0x1d4c3958812814f 0xa9c14e86d100d6 0x18b421980d70f66))) (q (q (w 0x200c3db87bd0552 0x1eac3068609001e 0x1ae3c0860f005e 0x16440182a900c5) (w 0x1ac3b680770f02 0xbc2f0860f001e 0x29a017c00f0ee6 0x12e433b40598fae)) (q (w 0x78c2a58cb080c7 0x1ae1398b310ace 0xba00cc0190f4d 0x3c402800f01b6) (w 0x1c44ee402f804a 0x1dca053c31b0522 0x1ef2017c00f005e 0x1db2056c781048a)))) (q (q (q (w 0x8e43b640af83ce 0x3360f7876c8167 0x1db206bc1f30ed9 0x2143b640d9901a) (w 0x38613e876c810b 0x902072c2a50ed9 0x8dc3b640e784da 0x3ce0f8876c81db)) (q (w 0x22a040c0810ed9 0x7a43b6408b84da 0x41e151876c8203 0x1db2085c8e50ed9) (w 0x9b4523410d921a 0x446449876c821f 0x1db2089ca9b0ed9 0x2b8c3b6412393b6))) (q (q (w 0x4e65e5876c824f 0x1db209ec8110ed9 0x2da43b6413f97a2 0x53e619876c8287) (w 0xea20a9c26d1371 0x9b43af415984da 0x57640e876c82b7 0x1db20b0c26d0b39)) (q (w 0x1f3c3b6416394ea 0x5ae2a0876c82cb 0x1c0201dc03b0ed9 0x9b41f6416d84da) (w 0x5c628f876c82df 0x1b9a0c2cc790ed9 0x9b42fb418984da 0x63e555876c831b))))) (q (q (q (q (w 0x1db20c8c26d0e05 0x21b43b6419390b6 0x65e45a876c832b 0x1db20ccc54d0ed9) (w 0x9b43cf419b8aca 0x68e0d5876c833b 0x1db20d4cad90ed9 0x2fcc3b641ab835a)) (q (w 0x6fe487876c835b 0x1db203dc07b0ed9 0x88c3b641c184f6 0x2261368088838f) (w 0x1db20afc15f0ed9 0x31c3b641c99836 0x746366876c818f 0x1db20ebcb5d0ed9))) (q (q (w 0x1afc3b641d99102 0x3fe07f876c83b7 0x1db208cc26d0231 0x20c3b641e78fe2) (w 0x7a6618876c8107 0x1db20f7c3050ed9 0xae43b641f19692 0x7de136831683e7)) (q (w 0x1db20a8c1510ed9 0xc43b6420190c6 0x80e396876c8063 0x28a108c0130f2d) (w 0x2a5465c40a38b62 0x288c06b808502e2 0x20e0968083001a 0x84e34488350f21)))) (q (q (q (w 0x86605883490121 0xfbc3bc820d021d 0x82c0f0410f861e 0xff4098804e841b) (w 0x15ec1ba83d8809f 0xbc00180248447 0x27e1b6809e804b 0xe01780030ec9)) (q (w 0x16f4115c899137d 0x116c3508768845b 0x2e605c86ca845f 0xcc43a188570e1d) (w 0xbc428b4237805e 0x88e17582228473 0x2a1a11dc2a90469 0x127425a403f807e))) (q (q (w 0x1a424b849b0f6e 0x80407981570d66 0x1dca100cc3b0f32 0x23b40e4423f804a) (w 0x157c07981f90e26 0x8043d541c98406 0x34628818083f3 0x2712100c12d11da)) (q (w 0x157c00680790a7e 0x20ea101c52b0402 0x80c08c875303f6 0x184429587810402) (w 0xc11f81f9005e 0x157c588832283f7 0x9bc13881e300d2 0xb43ec81fb1a56)))))) (q (q (q (q (q (w 0x17742198781051e 0x7e4017878d196e 0x293a0fcc23f0006 0x180453841fb9072) (w 0x1edc0fc87988403 0x21403641f98f56 0x6aa042c07500db 0x3cc0f381570f16)) (q (w 0x7e411f808500e6 0x75c0ab40738006 0x55e017878c810b 0x359424e83250fbd) (w 0x6020d5c2a90b7e 0xb6c034838d0456 0xa3c0d584330f5e 0x7e4402807502ae))) (q (q (w 0x6ae3fc80730006 0xaa431489cb11d9 0x740ff877c83af 0x19743ec801104de) (w 0x1e042f48d2b005a 0x55c14780450866 0x14cc03981f9004a 0x27fa008c4890356)) (q (w 0x5fc0c0898101f6 0x19d44048a6100d2 0x34ac3d9802d0fb2 0x304407401d851e) (w 0xbc187861105ae 0x1e0401687d9003a 0xc147853303f2 0x6ac0088157047e)))) (q (q (q (w 0x11d2008c7b700e6 0x443d5401d8262 0xb60f380848023 0xa3c52b86d90c4d) (w 0x6b40f8800c80e7 0xd12060c1b3035e 0x2bc0a6831d057e 0x26540b2838713c2)) (q (w 0x181c581878b021a 0x8540178151001a 0x18840d840af827a 0x4f4057810d8f66) (w 0x1fe43c687b70f02 0x32dc008802f100a 0x6f444f40af8006 0x12ac29684868263))) (q (q (w 0x59615485bf0d2a 0x1eca0d5c1b318d1 0x2404404827108e2 0x343418ae90fb2) (w 0xc9408d8387074a 0x5ec03481891602 0x440d98ab30e76 0x32dc3fc82150f02)) (q (w 0x1edc1478003100a 0x46e017878d015e 0x220a053c0a70e51 0x1d34038834d120a) (w 0x1f6433a80a70e46 0x46c2c08c570d06 0x8540b2828f0f5a 0x1fe43c687b70f02))))) (q (q (q (q (w 0x2bc008802f196e 0x972053c8050006 0x6e40db817f0092 0x181c0278054815f) (w 0x29c008830f0376 0xda408280be809f 0x1e643c087530106 0x304053830d013e)) (q (w 0x8fc01680110006 0x1d4a02ac003014e 0x20e098820f015a 0x20c394838d00d5) (w 0x221c42387071152 0x1a1434387d90cea 0xa3c3de8a570d06 0x8fa035c6070f02))) (q (q (w 0xc0ab806b009e 0x13e00880a700aa 0x1e8c3d980730361 0xc0ab87810262) (w 0x434027801100aa 0x440ab8781009e 0x21643c740118f6e 0xbc3ba871b0f12)) (q (w 0x1560138010809f 0xd240c288570121 0x20aa035c18313be 0x32c00840738b6e) (w 0xd3c42f86c48107 0x8944668665109a 0x78c04181410032 0x1240068b6f110a)))) (q (q (q (w 0x5ec0bf80fb00d2 0x1cc017823700d6 0xc02a818313be 0x6601280110ee6) (w 0x4c410885df0375 0x4400180550032 0xe7c0f18b6e80d7 0x454362800d051e)) (q (w 0x181c0348049064a 0xbc0db817f015e 0x4c40c189df00e6 0xc02a8019027a) (w 0x1ac01280110ee6 0x414606819c813f 0x2fe430386c50f7a 0x1ac04f81570e62))) (q (q (w 0x1cc00c8131027a 0xc0c1802f13be 0xbc43040198022 0x212035c0190022) (w 0x27e0c180f316de 0x1e043de87f30f65 0x841da86070e52 0x124553852b03ea)) (q (w 0x60c0db817f00d2 0x154035809f088e 0x4401287730006 0x6ea053c02f0032) (w 0x181c02740ad8356 0xbc39980c5015a 0x69439e404f8022 0x29c041804f0e52)))))))) (q (q (q (q (q (q (q (w 0x15400c806b013e 0x9400887730006 0x6630280118f6e 0x1dca027c0e901dd) (w 0x9404081a901e6 0xf3202ac0030022 0x16b4224893712f2 0x155419c896b0ada)) (q (w 0x7840cc815d0222 0x71c49981f30d66 0x1ae079852b0022 0x125c0f98b3716dd) (w 0x68c0e489330d66 0x3cc035836d12d6 0xc01780551876 0x1a0202ac011196e))) (q (q (w 0x74006406b836a 0x32dc2958799025a 0x157a040c0031876 0x220c3cc81e3025a) (w 0x1ca41c6836b051a 0x18140ab87810f7a 0x2040018c3b0022 0x102a040ccb700aa)) (q (w 0x1e043d187530146 0x1cc04080838022 0xc65b8c3b0a56 0xa3421a8200813f) (w 0xf0410040a380e2 0xa3421a811900f2 0x1e643948083071a 0x30ec040805502ae)))) (q (q (q (w 0x182c3d5809f0006 0x6b400640558022 0x60c00181f1117e 0xc01782188103) (w 0x60c63440818102 0x32c02a40838006 0x47c31487f880ab 0x1aa04fc00300aa)) (q (w 0x3ec084406b96d6 0x18a46b28b0311f6 0x1e043fc85810552 0x154017809f0f1a) (w 0x8b4039409f900a 0x1b400640738006 0x1b6001805503a2 0x1ca43de8ad30f45))) (q (q (w 0x1e04017878d0032 0x1fe410a806d041e 0x201402a8003013e 0x2a4217846a814f) (w 0x3254283851912ea 0x18f435c8835028e 0x1d4c3d1810509ea 0x160400c87a50f7a)) (q (w 0x1e343c087ab014e 0x201402a802f013e 0x21200cc0110c16 0x1540088605045e) (w 0xff4287409f8006 0x23840c040a791ba 0x13843a3830f0282 0x62054c00300aa))))) (q (q (q (q (w 0x34aa042c003010a 0x1ca41c68ccd00b6 0x8bc08f8085041e 0x1e04017878d06d6) (w 0x6402a86050f7a 0x16e001823f0022 0x29c1df83c90019 0xc3c0ea86bd094a)) (q (w 0x216302822f03ae 0xf9c59e80b913e1 0x34ac666872900d6 0x27c3a98d39010a) (w 0x1e043c6836b00b6 0xbc0eb87ab0f7a 0x6402a8605004a 0x16e001823f0022))) (q (q (w 0x6402a81e700d9 0x2b4c3c0406d847e 0x1ef43d187290f56 0x1cc0368157010b) (w 0x1b602d80110c0a 0xb600180550059 0x21419f822d101d 0xc3c05480450b3e)) (q (w 0x4402a8605005e 0x21601681570006 0x1e043d181050339 0x1b143d2802d010a) (w 0x8fc302805b00da 0x182c0088019005e 0xb604180198022 0xb4058806b0121)))) (q (q (q (w 0x182c00c8003005e 0x1cc430402d8022 0x16e00c802d005e 0x1b143d2819d0e91) (w 0x56c302814106e2 0x5fc07d8049001a 0x16c058822d02f6 0x60c008802f0102)) (q (w 0x1dcc02a8003005a 0x4430580250032 0x2012008c3470007 0x1a643084019861a) (w 0x201465b85c30336 0xc0598019073a 0x960c587648033 0xa016c8750005))) (q (q (w 0xb34001402f858e 0x16e1c1800280ab 0xa035c3810005 0x8f4001406d8466) (w 0x206059800280e7 0xa041c3350005 0x4d40014085826e 0x29e0948002813f)) (q (w 0xa054c1330005 0x49400140ad825e 0x2c608e8002815f 0xa059c12b0005) (w 0x48400140b986fe 0x3061ad8002817f 0xa062c35f0005 0xe2400140ef86ba)))))) (q (q (q (q (q (w 0x4261b08002820b 0x8a2086c3590005 0x4408b41158022 0x46616a8002822f) (w 0xa014c0290005 0xdf400140ed81da 0x47616980028237 0xa08fc3530005)) (q (w 0xe1400141218462 0x4a61aa8002824b 0xa095c4b70005 0x2864001412f928e) (w 0x4ce51480028263 0xa09ac5310005 0x44c00141379462 0x4f64d180028227))) (q (q (w 0xa0a0c8770005 0x49c001414796b6 0x55e2bf8002824f 0xa0b2ccbb0005) (w 0x21a4001418594b2 0x66646180028317 0xa0cecb670005 0x305c00141a39816)) (q (w 0x6ae2e08002834b 0xa0d6c67f0005 0x171c00141af8b86 0x6ce2e480028363) (w 0xa0dac5d30005 0x30bc00141b997ea 0x7262fa8002838f 0xa0a1c1430005)))) (q (q (q (w 0x53c00141d18c7e 0x7563388002829f 0xa0ebc8510005 0x229c001415982b2) (w 0x5860b0800283cf 0xa0f8c6bb0005 0x1bbc00141f39092 0x5ae0b5800283f3)) (q (w 0xa100c7150005 0x5b4001403b8076 0x80e60a800282db 0xa107c7770005) (w 0x63c00142118c96 0x8662868002831f 0xa112c7550005 0x64400142298f3a))) (q (q (w 0x8e01180028323 0xa081c0110205 0x2224001422b995e 0x8be3f38002845b) (w 0xa0cac1950005 0x65c00142318d32 0x8ce2da8002832f 0xa11bc8bb0005)) (q (w 0x222c0014187830e 0x8fe3df8002847b 0xa120c5570005 0x96c00142438fc6) (w 0x66e0cd8002848b 0xa10dc21b0005 0xdec00142478baa 0x956372800284a3))))) (q (q (q (q (w 0xa12dc6c70005 0x234001425d8b8a 0x9965638002811b 0xa03dc07b0005) (w 0x70400142698e5e 0x9ae29b80028383 0x94a0afc15f0005 0x443bd42538022)) (q (w 0x31e06380028023 0xa136c7410005 0x76c001407f80fe 0x9de43c800283b7) (w 0xa10bc2170005 0x1f4001424d849a 0x2de05b800280fb 0xa028c0510005))) (q (q (w 0x2e043de40039066 0x10ec3fc42798f66 0x20142968cb70232 0x11a40ed40198032) (w 0x2040c7820f032e 0x340668318832f 0x304118839b033a 0x27c0a78c090346)) (q (w 0x57410c8197010a 0x7c2066c00f0102 0x3342968cb70c0a 0x1eca00cc019100a) (w 0x49a066c2790a8a 0x238403e414f91ba 0x642348127029e 0x205c5df81d8824f)))) (q (q (q (w 0x2f418e81b505f6 0x8c43088163001a 0x66c0d7821719d6 0x2040938119041e) (w 0x49e402800f0032 0x3410081c11191 0x6ac23c850b042a 0x14b465b811904b6)) (q (w 0x31c4028019024e 0x1ac09281e08033 0x1e8410481e0824b 0x49e1328165029a) (w 0x53604082150245 0x238208dc11b0189 0x63c107827708d2 0x201400c815100fa))) (q (q (w 0x214006407d8102 0x5440b1c09f02bb 0x54603e88050032 0x53412f81430061) (w 0x53c23481af0ff2 0x1f4040880502a2 0x6630380188063 0x201400c8cb703e1)) (q (w 0x32e200cc0310a5a 0xeac2dd813f00f6 0x3bc0c78609048e 0x1e8c26d86dc8063) (w 0x200c3d587b31026 0xbd416884510a4e 0x184400185f90ea6 0xc407780ed031e))))))) (q (q (q (q (q (q (w 0xe10f80291876 0xc9c26e86f70b9d 0xe8c3b988ef0bde 0x22cc34587050742) (w 0x1e8c1fa85690dc2 0x1ef43d988130af6 0x181c401878d0f6e 0xd8c0c780ed0006)) (q (w 0xa461d803101de 0xe08480db043e 0x30ec041805f1005 0xe001801901da) (w 0xc018c07b024d 0x1c6c0a487848007 0x44202fc7890f1e 0x200a03ec0ff0042))) (q (q (w 0x30ec04080ed1026 0x16a403387e88223 0x5c40f785530b4a 0x1174213815f01ae) (w 0x64035830305ea 0x872033c0ed0052 0x165c1a085ad0126 0xbd446483bd1146)) (q (w 0x1f4043815f08ba 0x78407f855501ca 0x1814306800500ce 0x3bc01480030032) (w 0x20407684031876 0xea033c1111006 0x6408f808300fa 0xc61d806701da)))) (q (q (q (w 0x4e45d440038062 0xc62df875102e2 0xc04f815f1006 0x168a01dcc3b0032) (w 0x24d43748069114a 0x10cc56e83f51166 0x1e343d587b30f46 0x5c4293854b0eca)) (q (w 0x1e8a033c0d70066 0xf043d587b313ee 0x2f424b849b093a 0x3ec3db806702be) (w 0x18240408003043e 0x200c01d80190c0e 0x27c018815e8077 0x1a408940318032))) (q (q (w 0x22e4324828502e6 0x1ecc5f5857b0dc2 0x149c2a587650f7a 0x20410f803302e2) (w 0x1ecc0a287a28067 0x149c3b280678f7a 0x57c0b586d30ea6 0x3ec3db80310066)) (q (w 0x6404080030252 0xc6401803b1876 0x1d440b885ab0225 0x27c0af8803037e) (w 0x6461d80310006 0x1eac01581728067 0x1a43b287bd0f46 0x6fc0b885ab0226))))) (q (q (q (q (w 0xc09480fb02d6 0x30ec01886050c16 0x1eaa01dc0330032 0x1d943d987a31a4a) (w 0x77404d81a900d2 0x176c29f88170976 0x24b424b849b08fe 0x1b4c05e80b502ae)) (q (w 0xec675813b0ea6 0x204001812901da 0xc4302860b0c1a 0xc601980191876) (w 0x200a019c4d915e1 0x943d540318062 0x963b187530c1e 0x126a018c0db0061))) (q (q (w 0x16ac06c403b817a 0x94401181e080d7 0x200a011c01903d2 0x48c369853f0076) (w 0x6461d803101c2 0x19c3db403b8006 0x304168805b0a4e 0x12440f08055025e)) (q (w 0x1d940eb8753020e 0xc0b180310076 0x16e00c8c3b00fe 0x180c2ec84230069) (w 0x200c2268005083e 0x30413182610c0e 0x4040f0810b035a 0x8c01d82bf0f42)))) (q (q (q (w 0x58c0eb805b169e 0xc461d80030032 0x1e341bb8836806b 0x1edc3de87b30f46) (w 0x75c0b18753006a 0xc4011800301f6 0xd661d801900fe 0x842a38a95104d)) (q (w 0x2406b81230f42 0x640188003006a 0xc3c2d38122806b 0xe8a02dc0190fd6) (w 0x65411b805f10e2 0xd8c22880bd001a 0x4bc3b280c105ea 0x19460481e100aa))) (q (q (w 0x8c07d803b050a 0x181402d860b0326 0xc461d8019006a 0x8403540238006) (w 0x2406b81230f42 0x75c012403b8032 0xc401a803b0046 0x9542a140038006)) (q (w 0x3cc040802906da 0x2e82011c0190006 0x64001802300f6 0x6400180f30256) (w 0x18640084003818e 0x1f641bc40118496 0x1fd43be86830a96 0x249402c4019851e)))))) (q (q (q (q (q (w 0x4600883d88047 0x19840f281d30229 0x15cc01e861b0cb6 0x96147866310ba) (w 0x4c2014c22104e9 0xe4006896109a6 0x8d422f84331446 0x3f41e88c828063)) (q (w 0x93401187530976 0x252c00b83f301f6 0x12743ee87190f2a 0x10cc11a84550062) (w 0x8e3cb85330006 0x7d451182df0095 0x8a018c11d04ee 0x1edc3d5800300ee))) (q (q (w 0x4cc4c140238bbe 0x94c0f38105093a 0x6442083250ea6 0x1dc219878d0f46) (w 0x1eac00185eb001e 0x1e643db80231876 0x8e61d800f0c22 0xd600681f50645)) (q (w 0x6640f6806d03c1 0xee18e83230212 0xd0a01ec30d1875 0x6140f381e3064a) (w 0xc9403b885c8097 0x6143db81e703c6 0xc6018803480ab 0xdcc1ba81fd0021)))) (q (q (q (w 0x20bc450854f1136 0x1dc14782490de2 0x2ac00a80248023 0xa3c03b85730686) (w 0x8ac1bb8752804b 0xc840f181ed1106 0x1ef40088025064a 0x14cc2ae8309051e)) (q (w 0x1edc03b8073006e 0xc01e80550062 0x1e6461d80230c0e 0x2f4a008ccb70eca) (w 0x11b42be820507b6 0x146c28c894d0b46 0x10cc36586f10032 0x1dc3d987ab0492))) (q (q (w 0xc3465b8533051e 0x1edc00880031876 0x220c111885c8033 0x26bc2f74023851e) (w 0x7fc5ea86d70b96 0x2c6c218842d18b2 0x1ef42bd875d0046 0x1bc438687b30c0e)) (q (w 0xf414780770c02 0x440018c3b0a66 0x1d943db8cb70032 0x66026808a8023) (w 0xa1c14480f110f5 0x8e34186c1009e 0x3440f2822704e9 0xa2012c0d30cba))))) (q (q (q (q (w 0xa2455f865703ca 0xa41958abc8053 0x9402786cb0d16 0x2f5c05580d30512) (w 0x1dc01187c502e6 0x322012c0230fb2 0x2b1455f861b0cae 0xcbc49e40298512)) (q (w 0xc669c875305de 0xadc11e81e103aa 0xa2401187290e7a 0x1e341848287051a) (w 0x1c1c30287bd001e 0xd63e286830c86 0xbac1ba81fd0081 0xe941d18273006f))) (q (q (w 0x199c34186c1006a 0x1e3418486450f8a 0xd630287bd001e 0x400a811504e9) (w 0x2ac55f80290cbe 0xf7c0064015850e 0x134c69c84ad0262 0x14fc0c340298f56)) (q (w 0xc9424c81c70642 0xdcc50a8843093a 0x172c254403d8b9a 0x145c2c1842f0bda) (w 0x20d401180e90a32 0x199433487d90e0e 0xa2456280150d56 0xd8c0714015850e)))) (q (q (q (w 0x1cc62680c507e6 0x288c24c800d0782 0x1b2c3868517093a 0xf400a86010d4e) (w 0x3ec01d811d0052 0x157401a8bd702e6 0x1dc299859b0612 0x1e343cc85df0006)) (q (w 0x18143de87ab001e 0xfd453b87a2802b 0x12641e0888f07e6 0x67c49e849d0ea6) (w 0x1b04341861f065e 0xa603b81750f8a 0x12b40308019099d 0xbbc0f084d31a72))) (q (q (w 0x1ef43d5802905c6 0x1f1434186430e0e 0x1cf4001807702ea 0x1e8c0c8815c8033) (w 0x1ca400c80fb0056 0xa1c1468289004a 0x3c3c685330612 0x1ecc30287bd0f56)) (q (w 0xdb450086e312d6 0x30ec3cc8011002a 0x66001807702ea 0x228441780371135) (w 0x5d43e286c10032 0x1e3400180770612 0x18143de87ab001e 0x45a00ccc3b0022))))))))) (q (q (q (q (q (q (q (w 0x52a014c4d909ca 0x1a142e5863b0186 0x235c49e8bdd00ae 0x16410c8117080a) (w 0xca01ac0fb097a 0x313420b8887093a 0x782019c07707ea 0xd4006823d0242)) (q (w 0xa401987a30322 0x18dc06f8001002e 0xcbc315862f0c66 0xa1c1b68a01158a) (w 0x9439e8289051a 0xc243d987bd0a66 0x32000c0ab0006 0x8bc267821900a6))) (q (q (w 0x1eac2698d39095a 0x16e42b18c4c802f 0x78c22883c104ea 0x1bcc19084970932) (w 0xb9424e866b110e 0x28543868705064a 0xdcc00b85f11086 0x1dc07d80010b9a)) (q (w 0x1ecc3de87ab0006 0xc2000c36d1402 0x64402c800d00de 0x1f143d187070d06) (w 0x40b9802b0c86 0xa1c14480250e7a 0xc03b85330612 0x28043d987bd0f56)))) (q (q (q (w 0x15842f9400186da 0x29dc3a9837711a2 0xcc62687a307e6 0x145c24e84990782) (w 0x1a9c3de87ab002e 0x1dc300870d0d96 0x5cc01587a2802f 0x3400b80fb010a)) (q (w 0x280400c80010096 0xdb43d9896b0dc6 0x1e343d587bd002a 0x181400785df0f32) (w 0xc03b8c3b0022 0x1d9465b80110c16 0xf2c03c40018196 0x5655381808023))) (q (q (w 0x5e0348ba30c01 0x2c0f98aa7028d 0x1eac21981fa8033 0x60400b86a70d96) (w 0x1e3400080030f32 0x32da012c7b71876 0x1e6405480b30022 0x4605680b3001a)) (q (w 0x960658001004a 0xff450b88af1179 0xec006802f04d6 0x32014c17b025a) (w 0xc014818d0372 0xefc0b48cb68053 0x2ba422a80eb0902 0xa4613801f13de))))) (q (q (q (q (w 0x40c0860502f6 0xa63cc8c3b004a 0xc8419282130741 0x2384116853f06c6) (w 0x47413b80791712 0x18140c0830d0076 0x943cc80010342 0x1e62015c0291876)) (q (w 0x240c0802100f2 0x4014802b0063 0x181401240298f56 0x180438685f28057) (w 0x1c941468ccd0ac2 0x1eac39487bd0f66 0x9ac112836309a6 0x3400e8069009a))) (q (q (w 0x760c88181061a 0x241c58c89091571 0x12043e984bb068a 0x11540178c2701d6) (w 0x5b40c0817b0112 0x1c2de840108ce 0xc0c8802b003a 0xa461d80250002)) (q (w 0x1eac0518728803b 0xc3403c8b890782 0x7843b5810c8057 0x79c483896b01ce) (w 0x2c08e8019031a 0x400181810056 0x30ec014801d06da 0x740188799004a)))) (q (q (q (w 0x39c06240198002 0x40088018803b 0x15d200cc7830196 0x8b402682651642) (w 0x5ec0de8aa700e6 0x6400080030302 0x9600c800104da 0x2c0c581bd0029)) (q (w 0x1ecc37c87a28017 0x5c35387290f6e 0x2e2418683130c0a 0x604005800d009a) (w 0x1ca45bd87b6802b 0x5c37887b30f7a 0xc8448381a2802f 0x32dc0f1896b0646))) (q (q (w 0x1d4c14683771106 0x5400b87290f7a 0x2c13680691712 0x30ec1b68181061a) (w 0xc0008019004a 0x560de81788017 0x22403c8b391201 0x40c080190006)) (q (w 0x5400480070f32 0x6400581810042 0x2bec00e40098002 0xc841918607120e) (w 0x60400f826d000e 0xc0058c3b0012 0x62003c0190002 0x1e0038001036e)))))) (q (q (q (q (q (w 0x2600088d30031 0x4400480cb000d 0x11440240018002 0x32003c8030002) (w 0xc3c10d808d05ae 0x83a004c0010c0a 0x198c2b9821f01f6 0xa3c000876500ee)) (q (w 0xc9409a400b8006 0x1edc000800b0023 0x56164800b8f1a 0x40b980fb0465) (w 0x5200bc00300ee 0x5600386050c0e 0x1e1c3998cd103bd 0x402288028033))) (q (q (w 0x418781f0803b 0x860008134803f 0x87c13a81e30255 0xc941d08363035e) (w 0x1f1433386830042 0x403b80170c8a 0xb243c687650006 0x1fd43db4025800e)) (q (w 0x1f143418021064a 0x2a014c003002e 0x9c00380250c16 0x2e00a8007003e) (w 0xf0424e85090f09 0x56282851b1706 0x663cb86050031 0x5600080150005)))) (q (q (q (w 0x1edc00181550ee5 0x963c682c90c0a 0x1cf401187c51049 0x1ef43b980770f26) (w 0x1e3416480030f56 0x81a011c765004a 0x1e343b9800302aa 0x8e3b280db0046)) (q (w 0x1dc00a860519a1 0x1b0432286a30006 0x1e2400c80170f8a 0x8c00580030f0e) (w 0x78c0d840158592 0xa3c3fa8273064a 0x23c00cc0010006 0x1f143338683002a))) (q (q (w 0xc00b80770c8a 0x563b282c90046 0x1243d883e90e3d 0x83c07d80850086) (w 0x9d40e78753043e 0x6c40d981e3024a 0xe8c1928285051a 0x3410083630742)) (q (w 0x1ef408c81f90fda 0x199c3e286830c86 0xc03b80170c8a 0x1a32012c2c90002) (w 0x2c3c680250a5a 0x8c00080150232 0x80c029816c804b 0x1e8c2698217014e))))) (q (q (q (q (w 0x2cf44ba85170ea6 0x1b0401283e70f56 0xc00580170f8a 0x543de82c90232) (w 0x2e3b280010046 0x1f1433386830031 0xc00b80770c8a 0x2c02e8207002b)) (q (w 0x2e3b2878d0046 0x6600080a90465 0x8e3b981a70015 0x96000809704ad) (w 0x9e01180190015 0x2dc3ec821f04dd 0x1fd40f181eb0d06 0x6343db800d0256))) (q (q (w 0x46410880030fc2 0xae004800104d2 0xbcc2b68b6d0c05 0xd1405b823105fe) (w 0x4ac18e816103d6 0xac12d87ab00ea 0x2c00182690012 0x401181190f1a)) (q (w 0x82c0e24009804e 0x4ac18e80b31a2a 0x2c001825d02da 0x2400080230232) (w 0x2c44b940098c22 0x2c00480278122 0x22dc336879a8013 0x24f41bb849d0d0a)))) (q (q (q (w 0x9043d287530932 0x8cc0ac80fb0162 0x1ef408c80030fc2 0x7c3fc80190002) (w 0x2cc68a859e8033 0x9740b6812b063a 0xae00081190006 0x18143c6800b0032)) (q (w 0x2c01380230012 0x217200cc6070013 0x1eb40f18325071a 0x1edc0c6812b063a) (w 0x9e00081190006 0x1f6413980710e39 0x33640de8683088e 0x6240f1832502fe))) (q (q (w 0x9c095826d063a 0x40018119003e 0x1e3400580190056 0x22013c0090046) (w 0x8fc0bf40098c16 0x84400f815b001a 0x7e00081190006 0x8a40be825902a5)) (q (w 0xae0008003041e 0xac05883ad0281 0x9c0c18019003e 0x2c3c680230012) (w 0x72005c6090013 0x2200cc009001e 0x154200cc01901f2 0x31ac2d086d50516))))))) (q (q (q (q (q (q (w 0xba42198a6d0872 0x1f1436086451152 0x762bd80d517ae 0xe4204823b0e69) (w 0x4244803f093a 0x7e219800300ee 0x763d5801d0f79 0x1cfc39b857b003d)) (q (w 0x183429987b7003a 0x200c00180090f66 0x2400c800b001e 0x2c30780088017) (w 0x1d94004800f0ee6 0x69c004800f100a 0x3c06d8009014a 0x69404140098012))) (q (q (w 0xc3c154843b0036 0x2014401800b8002 0x6c121800c8033 0x4d200dc001061e) (w 0x9a40048001090a 0x763088001000e 0x1b42c4874b0619 0xce419981e1048a)) (q (w 0x1f143418021064a 0x740008009002e 0x2012003c765000e 0x1c00080190376) (w 0x66000852e800f 0x724133874b0f19 0xccc0f0824500da 0x1a0c01083250672)))) (q (q (q (w 0x400480170f8a 0x36c003c0070eca 0xc74349820c803b 0x46410b806d0256) (w 0x1d8c00e80090002 0x18a43cb4007800e 0x5543db401d81ba 0x7e3b980030f1a)) (q (w 0xa5400e40218c0a 0x134c2bc8238803b 0x1c1c30a82570b5a 0x8e3e286c10c86) (w 0xddc59e824f1279 0x3ec05387531a72 0x18ec34186c10046 0xa143de86430f8a))) (q (q (w 0x745eb40238852 0xabc215842f0046 0x1e343d5879300ee 0xaa400f80210006) (w 0x763b988030002 0x105c21f86a90fad 0x1d4c39480fb06a2 0x34943da86b5050a)) (q (w 0xc03b879307ea 0x1ef426c80090002 0x1e343d587b30f46 0x7400f8001000a) (w 0x1dcc40180070042 0x54047401d8eca 0x4aa00ac01d0f1a 0x7e00081190c72))))) (q (q (q (q (w 0xe841448cf10129 0x2742178011074a 0x1eac074878d0f2e 0x1b043418649003e) (w 0x403b80170f8a 0x40c3cb40118006 0xe843f2800c803f 0x14b40fa81d70132)) (q (w 0x8cc1a88325102e 0x1a4c18e85bb0256 0x8600081190012 0x1e34010801f0f45) (w 0x1a0c00a87bd0022 0x7400380170f8a 0xce40d940118eca 0x4200ac0090002))) (q (q (w 0x5e30380119322 0x9200ec4471a09 0x12c4511801902ba 0x6600888030012) (w 0x1e8c3de80770d3d 0x1edc214828f0f66 0xc0e6860b0a4a 0x143c68017000e)) (q (w 0x6400880090962 0x182c00e40178002 0xc00b8b2f0ee6 0x2014401878d0022) (w 0x1e3200bc0db0eca 0x8a200cc0170052 0x9c200ec0a7024a 0x1edc14780cd0db6)))) (q (q (q (w 0x5410f801d0f1a 0x643b18607042e 0x1dc00380110c16 0x1d9400080170006) (w 0x1fe2008c5af000f 0x7d40bf80eb0932 0x2cc006823f0482 0x4ac119831d015a)) (q (w 0x400380110232 0x4630480078012 0xebc0fb83970141 0x240e580f7067a) (w 0xc000860d021e 0x4da00ac007001e 0xcf457a81770ede 0x1d9400480f71252))) (q (q (w 0x2cbc007860d021e 0x41878b23002a 0x191a00bc003000e 0x33c16882d908ae) (w 0x40e183b101ea 0xb200cc0070012 0x5c57a894f00da 0x543d4801901ee)) (q (w 0x34031810f1646 0xc3c028800b03a2 0x4400780090006 0x2e00080070c1a) (w 0x11c0f083ab19d9 0x91c062811b009a 0x3404285e7027a 0x64400082a91396)))))) (q (q (q (q (w 0x2400381cb0006 0x1c005800f1006 0x21414b87aa802b 0x4c15489cb001a) (w 0xc597800b0322 0x1c30680150f52 0x1c00788030002 0x2e003800f100a)) (q (w 0x4028801b1005 0x2014003800f0022 0x1a009c007001e 0x4e00980158c1a) (w 0x1dc3de8cdd0f45 0x4400987b30006 0x5e3b287530016 0xc062816f02cd))) (q (q (w 0x1c05c80090396 0x127434e87a28013 0x2bc05f800d1446 0xc3db80050012) (w 0x1d943d988030002 0x1c007800b0026 0x3c40287ab002e 0x3c00a80db000e)) (q (w 0x1bac2044001800e 0x1edc3d587bd0f46 0x4c3d9800b0022 0x43d48003165e) (w 0x36a000c0070c1a 0x60038001001e 0x183c00080bb000d 0xe)))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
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
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h39 h59 h60 h75 h95 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
  have u123 := (R u59 Z3018 59)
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
  have u2 := Z3893
  have u66 := Z3894
  have u17 := (R (R Z4013 u60 60) u124 124)
  have u81 := (R (R Z4014 u60 60) u124 124)
  have u33 := (R (R Z4099 u60 60) u124 124)
  have u97 := (R (R Z4100 u60 60) u124 124)
  have u50 := (R (R Z4149 u60 60) u124 124)
  have u114 := (R (R Z4150 u60 60) u124 124)
  have good : Claims4 f s2573631 := ⟨⟨⟨⟨⟨(R u1 Z8 1),(R u18 Z981 18),(R (R Z1901 u97 97) u103 103),Z3222⟩,⟨Z334,(R (R Z1180 u95 95) u119 119),(R u98 Z2158 98),Z3613⟩,⟨Z621,(R u82 Z1331 82),Z2374,Z3866⟩,⟨(R (R (R Z776 u75 75) u95 95) u111 111),Z1532,Z2768,(R (R Z4063 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z127 65),Z1027,(R (R (R u39 Z1979 39) u47 47) u55 55),Z3335⟩,⟨Z404,Z1213,Z2228,Z3682⟩,⟨Z650,(R (R (R Z1392 u75 75) u95 95) u123 123),(R u128 Z2477 128),Z3909⟩,⟨Z792,(R (R Z1629 u31 31) u64 64),(R (R Z2883 u55 55) u64 64),Z4129⟩⟩,⟨⟨(R u65 Z221 65),(R Z1072 u81 81),Z2055,Z3460⟩,⟨(R Z455 u75 75),Z1235,(R (R Z2299 u47 47) u61 61),Z3758⟩,⟨Z669,(R Z1443 u124 124),(R (R Z2641 u119 119) u123 123),Z3940⟩,⟨Z814,Z1746,(R (R Z2960 u123 123) u125 125),Z814⟩⟩,⟨⟨Z287,(R u82 Z1114 82),Z2106,Z3524⟩,⟨Z565,(R Z1287 u81 81),Z2341,Z3809⟩,⟨Z718,(R (R Z1499 u95 95) u125 125),Z2710,Z3976⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1828 98),(R u63 (R u59 Z3031 59) 63),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u82 Z997 82),(R u34 Z1917 34),(R u128 (R u127 Z3294 127) 128)⟩,⟨(R Z349 u103 103),Z1187,Z2170,Z3618⟩,⟨Z631,Z1341,Z2378,Z3875⟩,⟨Z780,Z1536,Z2783,Z4074⟩⟩,⟨⟨Z173,(R Z1048 u17 17),Z2011,Z3375⟩,⟨(R u1 Z415 1),Z1217,(R Z2247 u60 60),Z3697⟩,⟨Z654,Z1400,(R (R (R Z2512 u17 17) u33 33) u50 50),(R (R Z3916 u60 60) u124 124)⟩,⟨Z796,(R u128 Z1645 128),(R u128 Z2902 128),Z4137⟩⟩,⟨⟨(R u65 Z231 65),(R u18 Z1081 18),(R Z2059 u103 103),Z3467⟩,⟨Z497,Z1264,Z2309,Z3763⟩,⟨Z695,Z1455,(R (R Z2646 u119 119) u123 123),Z3951⟩,⟨Z818,Z1782,Z2965,Z818⟩⟩,⟨⟨Z300,(R u82 Z1121 82),(R Z2115 u97 97),Z3542⟩,⟨Z607,(R u18 Z1297 18),Z2356,Z3826⟩,⟨Z722,Z1503,(R (R Z2724 u55 55) u61 61),Z4019⟩,⟨Z950,(R u98 Z1838 98),(R (R u59 Z3042 59) u60 60),Z950⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u82 Z1007 82),(R u98 Z1936 98),(R u128 (R Z3316 u124 124) 128)⟩,⟨Z380,Z1192,(R u59 Z2186 59),Z3633⟩,⟨Z637,(R u59 Z1356 59),Z2435,Z3895⟩,⟨Z784,Z1546,Z2795,Z4114⟩⟩,⟨⟨Z185,Z1057,(R u39 Z2017 39),Z3424⟩,⟨(R u1 Z424 1),Z1224,Z2256,Z3730⟩,⟨Z659,Z1421,(R (R (R Z2539 u81 81) u97 97) u114 114),Z3924⟩,⟨Z806,(R u128 Z1651 128),(R u59 Z2915 59),Z4158⟩⟩,⟨⟨(R u65 Z238 65),(R u18 Z1089 18),Z2064,Z3493⟩,⟨Z513,Z1271,(R (R Z2328 u111 111) u125 125),Z3793⟩,⟨Z704,(R (R Z1473 u31 31) u61 61),(R (R Z2671 u50 50) u60 60),Z3957⟩,⟨Z827,Z1799,Z2997,Z827⟩⟩,⟨⟨(R u39 Z310 39),(R (R Z1153 u31 31) u55 55),(R u34 Z2132 34),Z3561⟩,⟨(R Z613 u75 75),(R u18 Z1306 18),Z2361,Z3832⟩,⟨(R (R Z747 u31 31) u47 47),Z1510,(R (R Z2747 u119 119) u125 125),Z4045⟩,⟨Z961,Z1850,(R (R Z3200 u61 61) u64 64),Z961⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u82 Z1011 82),(R u98 Z1943 98),Z3321⟩,⟨Z400,Z1202,(R (R (R Z2221 u75 75) u111 111) u123 123),Z3641⟩,⟨Z645,(R (R Z1388 u75 75) u95 95),(R (R Z2459 u47 47) u64 64),Z3902⟩,⟨Z788,Z1551,(R Z2805 u114 114),Z4123⟩⟩,⟨⟨(R u1 Z195 1),Z1064,Z2028,Z3451⟩,⟨(R u65 Z441 65),Z1228,(R Z2270 u124 124),Z3739⟩,⟨Z665,Z1428,(R u59 Z2614 59),Z3935⟩,⟨Z810,(R u98 Z1735 98),(R Z2937 u61 61),Z4164⟩⟩,⟨⟨(R Z272 u2 2),(R u82 Z1107 82),Z2094,Z3500⟩,⟨Z524,Z1280,Z2332,Z3801⟩,⟨Z714,(R Z1494 u95 95),(R (R Z2697 u114 114) u124 124),Z3966⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u34 Z1811 34),(R (R Z3015 u114 114) u124 124),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨Z328,Z1167,(R u98 Z2151 98),Z3594⟩,⟨Z617,(R u82 Z1323 82),Z2365,Z3854⟩,⟨(R (R Z771 u75 75) u95 95),Z1525,Z2753,Z4055⟩,⟨(R Z966 u81 81),Z1887,(R u128 Z3216 128),(R Z966 u81 81)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u18 Z983 18),(R (R Z1904 u97 97) u103 103),(R Z3228 u125 125)⟩,⟨Z340,(R (R Z1181 u95 95) u119 119),(R u98 Z2160 98),Z3614⟩,⟨Z622,(R u82 Z1332 82),Z2375,Z3868⟩,⟨Z777,Z1533,(R Z2776 u50 50),Z4064⟩⟩,⟨⟨(R u65 Z130 65),Z1032,(R (R (R u39 Z1982 39) u47 47) u55 55),Z3337⟩,⟨Z405,Z1214,Z2230,Z3684⟩,⟨Z651,(R (R (R Z1393 u75 75) u95 95) u123 123),(R u128 Z2480 128),Z3912⟩,⟨Z793,(R (R Z1630 u31 31) u64 64),(R (R Z2884 u55 55) u64 64),(R (R Z4131 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1074 u81 81),Z2056,Z3462⟩,⟨(R Z483 u2 2),Z1242,(R (R Z2300 u47 47) u61 61),Z3759⟩,⟨Z670,(R Z1445 u124 124),(R (R Z2642 u119 119) u123 123),Z3945⟩,⟨Z815,(R Z1770 u33 33),(R (R Z2961 u123 123) u125 125),Z815⟩⟩,⟨⟨Z288,(R u82 Z1115 82),Z2109,Z3536⟩,⟨Z568,Z1288,Z2343,Z3813⟩,⟨Z719,Z1500,Z2719,Z3977⟩,⟨Z917,(R u98 Z1829 98),(R u63 (R u59 Z3035 59) 63),Z917⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u82 Z998 82),(R u34 Z1918 34),(R u128 (R u127 Z3298 127) 128)⟩,⟨(R Z352 u103 103),Z1189,(R u59 Z2173 59),Z3619⟩,⟨Z632,(R u59 Z1345 59),Z2379,Z3878⟩,⟨Z781,Z1538,Z2787,Z4075⟩⟩,⟨⟨Z174,Z1051,(R u39 Z2013 39),Z3378⟩,⟨(R u1 Z417 1),Z1218,Z2250,Z3704⟩,⟨Z656,Z1406,Z2525,Z3917⟩,⟨Z797,(R u128 Z1647 128),(R u128 Z2903 128),(R (R Z4139 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z232 65),(R u18 Z1083 18),(R Z2060 u103 103),Z3488⟩,⟨Z498,Z1265,(R (R Z2323 u111 111) u125 125),Z3764⟩,⟨Z697,(R (R Z1469 u31 31) u61 61),Z2647,Z3952⟩,⟨Z820,Z1792,Z2971,Z820⟩⟩,⟨⟨(R u39 Z307 39),Z1126,(R u34 Z2119 34),Z3543⟩,⟨Z610,(R u18 Z1299 18),Z2357,Z3829⟩,⟨Z723,Z1504,(R (R Z2726 u55 55) u61 61),Z4030⟩,⟨Z951,(R u98 Z1839 98),Z3177,Z951⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u82 Z1008 82),(R u98 Z1937 98),Z3317⟩,⟨Z386,Z1197,(R u59 Z2190 59),Z3635⟩,⟨Z638,(R u59 Z1357 59),Z2446,Z3896⟩,⟨Z785,Z1548,(R Z2800 u114 114),Z4119⟩⟩,⟨⟨(R Z190 u66 66),Z1058,(R u39 Z2019 39),Z3428⟩,⟨(R u1 Z426 1),Z1225,Z2258,Z3733⟩,⟨Z660,Z1423,Z2594,Z3925⟩,⟨Z807,(R Z1653 u95 95),(R u59 Z2916 59),(R (R Z4160 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),(R u18 Z1094 18),(R Z2088 u33 33),Z3495⟩,⟨Z517,Z1273,Z2329,Z3794⟩,⟨Z706,Z1478,Z2679,(R (R Z3959 u60 60) u124 124)⟩,⟨(R u18 Z890 18),(R u34 Z1801 34),Z2998,(R u18 Z890 18)⟩⟩,⟨⟨(R u39 Z315 39),(R (R Z1154 u31 31) u55 55),(R u34 Z2137 34),Z3582⟩,⟨(R Z614 u75 75),(R u82 Z1316 82),Z2362,Z3833⟩,⟨(R (R Z748 u31 31) u47 47),Z1513,(R (R Z2748 u119 119) u125 125),(R (R Z4048 u60 60) u124 124)⟩,⟨Z962,Z1852,(R (R Z3201 u61 61) u64 64),Z962⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u82 Z1012 82),(R u98 Z1948 98),Z3325⟩,⟨Z401,Z1210,(R (R (R Z2222 u75 75) u111 111) u123 123),Z3644⟩,⟨Z646,(R (R Z1389 u95 95) u123 123),(R (R Z2460 u47 47) u64 64),Z3903⟩,⟨Z789,Z1552,Z2859,Z4124⟩⟩,⟨⟨(R u1 Z205 1),Z1065,Z2031,Z3452⟩,⟨(R u65 Z449 65),Z1230,(R Z2275 u124 124),Z3741⟩,⟨Z666,Z1432,Z2623,Z3936⟩,⟨Z811,(R u98 Z1736 98),Z2948,(R (R Z4165 u60 60) u124 124)⟩⟩,⟨⟨Z275,(R u82 Z1108 82),Z2096,Z3505⟩,⟨Z529,(R Z1282 u81 81),Z2333,Z3803⟩,⟨Z715,(R (R Z1495 u95 95) u125 125),(R (R Z2699 u114 114) u124 124),Z3971⟩,⟨(R u82 Z906 82),(R u34 Z1813 34),(R (R Z3017 u114 114) u124 124),(R u82 Z906 82)⟩⟩,⟨⟨Z329,(R Z1176 u95 95),(R u98 Z2152 98),Z3595⟩,⟨Z618,(R u82 Z1325 82),Z2368,Z3855⟩,⟨(R (R (R Z773 u75 75) u95 95) u111 111),Z1527,Z2755,Z4056⟩,⟨(R u18 Z971 18),Z1888,(R u128 Z3217 128),(R u18 Z971 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u18 Z985 18),Z1905,(R u128 (R u127 Z3292 127) 128)⟩,⟨Z343,Z1182,(R u98 Z2161 98),Z3615⟩,⟨Z628,(R u82 Z1334 82),Z2376,Z3873⟩,⟨Z778,Z1534,(R Z2778 u50 50),Z4069⟩⟩,⟨⟨(R Z139 u75 75),Z1038,(R (R (R u39 Z1983 39) u47 47) u55 55),Z3339⟩,⟨Z406,Z1215,Z2236,Z3686⟩,⟨Z652,Z1394,(R Z2483 u111 111),Z3913⟩,⟨Z794,(R (R Z1631 u31 31) u64 64),(R u128 Z2896 128),Z4132⟩⟩,⟨⟨(R u65 Z226 65),(R Z1075 u81 81),Z2057,Z3464⟩,⟨Z486,(R Z1259 u17 17),(R (R Z2302 u47 47) u61 61),Z3761⟩,⟨Z671,(R Z1446 u124 124),(R Z2644 u123 123),Z3946⟩,⟨Z816,Z1780,(R Z2962 u123 123),Z816⟩⟩,⟨⟨Z293,(R u82 Z1119 82),(R Z2112 u97 97),Z3538⟩,⟨Z605,(R u18 Z1290 18),Z2345,Z3816⟩,⟨Z720,Z1501,(R (R Z2721 u55 55) u61 61),(R (R Z3979 u60 60) u124 124)⟩,⟨(R Z941 u17 17),(R u98 Z1836 98),(R u63 (R u59 Z3036 59) 63),(R Z941 u17 17)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u82 Z999 82),(R u34 Z1922 34),(R u128 (R u127 Z3299 127) 128)⟩,⟨Z353,Z1190,(R u59 Z2178 59),Z3620⟩,⟨Z633,(R u59 Z1350 59),Z2380,Z3879⟩,⟨Z782,Z1540,Z2788,(R (R Z4077 u60 60) u124 124)⟩⟩,⟨⟨Z176,Z1052,(R u39 Z2014 39),Z3395⟩,⟨(R u1 Z420 1),Z1222,Z2253,Z3706⟩,⟨Z657,Z1411,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3918⟩,⟨Z804,(R u128 Z1648 128),(R Z2908 u119 119),Z4140⟩⟩,⟨⟨(R u65 Z233 65),(R u18 Z1087 18),(R Z2061 u103 103),Z3489⟩,⟨(R Z509 u66 66),Z1267,(R (R Z2325 u111 111) u125 125),Z3765⟩,⟨Z701,(R (R Z1470 u31 31) u61 61),Z2653,Z3955⟩,⟨Z821,(R (R Z1794 u97 97) u103 103),Z2972,Z821⟩⟩,⟨⟨Z308,Z1129,(R u34 Z2128 34),Z3553⟩,⟨Z611,(R u18 Z1302 18),Z2358,Z3830⟩,⟨Z724,Z1507,Z2733,(R (R Z4032 u60 60) u124 124)⟩,⟨Z952,(R u98 Z1840 98),(R (R Z3198 u61 61) u64 64),Z952⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R u82 Z1009 82),(R u98 Z1938 98),Z3318⟩,⟨Z391,Z1200,(R (R Z2217 u111 111) u123 123),Z3637⟩,⟨Z639,(R u59 Z1361 59),(R (R Z2456 u47 47) u64 64),Z3897⟩,⟨Z786,Z1549,(R Z2801 u114 114),Z4120⟩⟩,⟨⟨(R Z191 u66 66),Z1059,(R u39 Z2020 39),Z3445⟩,⟨(R u65 Z437 65),Z1226,Z2262,Z3735⟩,⟨Z663,Z1425,(R u59 Z2602 59),Z3930⟩,⟨Z808,(R u34 Z1720 34),Z2922,Z4161⟩⟩,⟨⟨Z244,(R u18 Z1095 18),Z2091,Z3496⟩,⟨Z518,Z1274,Z2330,Z3799⟩,⟨Z707,Z1481,Z2680,Z3960⟩,⟨(R u18 Z891 18),(R u34 Z1802 34),Z3001,(R u18 Z891 18)⟩⟩,⟨⟨(R u39 Z318 39),(R (R Z1155 u31 31) u55 55),(R u98 Z2145 98),Z3589⟩,⟨(R Z615 u75 75),(R u82 Z1319 82),Z2363,Z3848⟩,⟨(R (R Z749 u31 31) u47 47),Z1515,(R (R Z2750 u119 119) u125 125),Z4050⟩,⟨Z963,(R u39 Z1866 39),(R u128 Z3214 128),Z963⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1021,(R u98 Z1950 98),Z3327⟩,⟨Z402,Z1211,Z2223,Z3651⟩,⟨Z647,(R (R (R Z1390 u75 75) u95 95) u123 123),(R Z2461 u64 64),Z3907⟩,⟨Z790,Z1606,(R (R Z2880 u55 55) u64 64),Z4127⟩⟩,⟨⟨(R u1 Z211 1),Z1069,Z2052,Z3456⟩,⟨(R u65 Z450 65),Z1231,Z2276,Z3745⟩,⟨Z667,Z1437,Z2630,(R (R Z3938 u60 60) u124 124)⟩,⟨Z812,(R u98 Z1739 98),Z2958,(R (R Z4167 u60 60) u124 124)⟩⟩,⟨⟨Z276,(R u82 Z1109 82),Z2102,Z3506⟩,⟨Z531,(R Z1285 u81 81),Z2335,Z3806⟩,⟨Z716,(R (R Z1496 u95 95) u125 125),Z2700,Z3972⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),(R u63 (R u59 Z3029 59) 63),(R u82 Z907 82)⟩⟩,⟨⟨Z331,(R (R Z1177 u95 95) u119 119),(R u98 Z2154 98),Z3596⟩,⟨Z619,(R u82 Z1328 82),Z2370,Z3856⟩,⟨(R (R Z774 u95 95) u111 111),Z1528,Z2756,Z4060⟩,⟨(R u18 Z972 18),Z1898,(R u128 Z3218 128),(R u18 Z972 18)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u18 Z986 18),(R u34 Z1910 34),(R u128 (R u127 Z3293 127) 128)⟩,⟨(R Z348 u103 103),Z1184,(R u98 Z2163 98),Z3617⟩,⟨Z630,Z1337,Z2377,Z3874⟩,⟨Z779,Z1535,Z2782,Z4070⟩⟩,⟨⟨Z172,Z1039,(R (R (R u39 Z1984 39) u47 47) u55 55),Z3341⟩,⟨(R u1 Z408 1),Z1216,Z2241,Z3688⟩,⟨Z653,Z1395,Z2488,Z3914⟩,⟨Z795,(R Z1632 u64 64),(R u128 Z2900 128),Z4136⟩⟩,⟨⟨(R u65 Z227 65),(R u18 Z1077 18),(R Z2058 u103 103),Z3465⟩,⟨Z488,Z1262,Z2307,Z3762⟩,⟨Z694,Z1447,(R (R Z2645 u119 119) u123 123),Z3950⟩,⟨Z817,Z1781,(R (R Z2964 u123 123) u125 125),Z817⟩⟩,⟨⟨(R Z294 u66 66),(R u82 Z1120 82),(R Z2114 u97 97),Z3540⟩,⟨Z606,(R u18 Z1293 18),Z2354,Z3823⟩,⟨Z721,Z1502,(R (R Z2722 u55 55) u61 61),Z3980⟩,⟨Z948,(R u98 Z1837 98),(R u63 (R u59 Z3037 59) 63),Z948⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u82 Z1000 82),(R u98 Z1932 98),(R u128 (R u127 Z3300 127) 128)⟩,⟨Z379,Z1191,(R u59 Z2180 59),Z3632⟩,⟨Z634,(R u59 Z1351 59),Z2381,Z3881⟩,⟨Z783,Z1542,Z2789,Z4078⟩⟩,⟨⟨Z184,Z1053,(R u39 Z2016 39),Z3418⟩,⟨(R u1 Z423 1),Z1223,Z2254,Z3726⟩,⟨Z658,(R Z1418 u60 60),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3919⟩,⟨Z805,(R u128 Z1650 128),Z2912,(R (R Z4156 u60 60) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),(R u18 Z1088 18),(R Z2062 u103 103),Z3491⟩,⟨(R Z510 u66 66),Z1268,(R (R Z2326 u111 111) u125 125),Z3773⟩,⟨Z703,(R (R Z1471 u31 31) u61 61),Z2654,Z3956⟩,⟨Z826,(R (R Z1795 u97 97) u103 103),(R (R Z2989 u50 50) u60 60),Z826⟩⟩,⟨⟨(R u39 Z309 39),(R (R Z1151 u31 31) u55 55),(R u34 Z2131 34),Z3560⟩,⟨(R Z612 u75 75),(R u18 Z1303 18),Z2359,Z3831⟩,⟨Z735,Z1509,Z2736,Z4035⟩,⟨Z960,(R u98 Z1841 98),(R (R Z3199 u61 61) u64 64),Z960⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),(R u82 Z1010 82),(R u98 Z1942 98),Z3319⟩,⟨Z398,Z1201,(R (R (R Z2219 u75 75) u111 111) u123 123),Z3639⟩,⟨Z643,Z1369,(R (R Z2458 u47 47) u64 64),Z3900⟩,⟨Z787,Z1550,(R Z2804 u114 114),(R (R Z4122 u60 60) u124 124)⟩⟩,⟨⟨Z194,Z1063,(R u39 Z2021 39),Z3447⟩,⟨(R u65 Z440 65),Z1227,Z2267,Z3738⟩,⟨Z664,Z1426,(R u59 Z2603 59),Z3931⟩,⟨Z809,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),(R u59 Z2928 59),(R (R Z4163 u60 60) u124 124)⟩⟩,⟨⟨(R Z270 u2 2),(R u82 Z1103 82),Z2093,Z3498⟩,⟨Z519,Z1277,Z2331,Z3800⟩,⟨Z713,Z1490,(R Z2696 u114 114),Z3965⟩,⟨(R u18 Z894 18),(R u34 Z1810 34),(R (R Z3012 u114 114) u124 124),(R u18 Z894 18)⟩⟩,⟨⟨(R u39 Z320 39),Z1158,(R u98 Z2148 98),Z3591⟩,⟨(R Z616 u75 75),(R u82 Z1322 82),Z2364,Z3849⟩,⟨Z752,Z1516,(R (R Z2752 u119 119) u125 125),Z4054⟩,⟨(R Z964 u81 81),Z1886,(R u128 Z3215 128),(R Z964 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1023,Z1955,Z3328⟩,⟨Z403,Z1212,Z2224,Z3680⟩,⟨Z648,(R (R Z1391 u75 75) u123 123),(R u128 Z2473 128),Z3908⟩,⟨Z791,(R (R Z1628 u31 31) u64 64),(R (R Z2881 u55 55) u64 64),Z4128⟩⟩,⟨⟨(R u1 Z212 1),(R Z1070 u81 81),Z2053,Z3458⟩,⟨(R u65 Z452 65),Z1234,(R (R Z2297 u47 47) u61 61),Z3756⟩,⟨Z668,(R Z1442 u124 124),Z2636,Z3939⟩,⟨Z813,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2959 u123 123) u125 125),Z813⟩⟩,⟨⟨Z281,(R u82 Z1113 82),Z2103,Z3517⟩,⟨Z536,(R Z1286 u81 81),Z2339,Z3808⟩,⟨Z717,(R (R Z1497 u95 95) u125 125),Z2707,Z3975⟩,⟨(R u82 Z910 82),(R u98 Z1827 98),(R u63 (R u59 Z3030 59) 63),(R u82 Z910 82)⟩⟩,⟨⟨Z332,(R (R Z1179 u95 95) u119 119),(R u98 Z2157 98),Z3602⟩,⟨Z620,(R u82 Z1329 82),Z2371,Z3857⟩,⟨(R (R (R Z775 u75 75) u95 95) u111 111),Z1529,Z2757,Z4061⟩,⟨(R u18 Z974 18),(R (R Z1900 u97 97) u103 103),(R u128 Z3219 128),(R u18 Z974 18)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
