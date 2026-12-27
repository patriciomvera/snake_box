import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s2576109 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 11677859886) (lf 90119) (lf 90119)) (lf 11879653543) (lf 8707854109071898132620) (lf 3162391)) (node (node (lf 3422740499) (lf 128657222615126) (lf 3422740499) (lf 3422740499)) (lf 62126769446959) (lf 119311441649815) (lf 3211591)) (node (lf 7969822190145161576584) (lf 100617260679318) (lf 133606435250403) (lf 3277175)) (node (lf 35736342749209) (lf 1679555) (lf 1990771) (lf 128653330300956))) (node (node (node (lf 79187223900077411688054791) (lf 12214829110) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 58827831861259) (lf 62128917192777) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 917600) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 63225878437907) (lf 14564384969) (lf 3342675)) (node (lf 85231410240267290920763402) (lf 1414163272303001642) (lf 6913024071) (lf 95667175669776)) (node (lf 88521357598865) (lf 127008023060679) (lf 2007157) (lf 15369224222))) (node (node (node (lf 95118293082253) (lf 14362001472) (lf 95118293082253) (lf 95118293082253)) (lf 3288702989) (lf 120410953375891) (lf 3457327)) (node (node (lf 47830836387863) (lf 15436054630) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 120960977617050) (lf 3514795)) (node (lf 1286173) (lf 68723570860085) (lf 1049465172316979368) (lf 86871619387416)) (node (lf 434217) (lf 13490512009) (lf 2007225) (lf 1335363))) (node (node (node (lf 1187857) (lf 1876163) (lf 1187857) (lf 1187857)) (lf 26941189349391) (lf 16443416787) (lf 3326269)) (node (lf 118209782210711) (lf 16443220149) (lf 121510666338508) (lf 3309933)) (node (lf 1288047087694594070) (lf 1441187618913386528) (lf 62129722712141) (lf 10201563160)) (node (lf 100617059377319) (lf 6241755211) (lf 3260675) (lf 16241279011)))) (node (node (node (node (lf 155659) (lf 12214337590) (lf 155659) (lf 155659)) (lf 12416589993) (lf 183623811153934) (lf 3293467)) (node (node (lf 5570453523) (lf 14630518874) (lf 5570453523) (lf 5570453523)) (lf 62126769446929) (lf 972895731106496662) (lf 3162443)) (node (lf 17044376608779) (lf 35737953558553) (lf 827491) (lf 3219847)) (node (lf 53330676293663) (lf 1876169) (lf 64329148424243) (lf 10603487262))) (node (node (node (lf 110511187435657) (lf 117660227125306) (lf 110511187435657) (lf 110511187435657)) (lf 102816082665643) (lf 14027391120) (lf 3326245)) (node (node (lf 86321931657363) (lf 15436914790) (lf 86321931657363) (lf 86321931657363)) (lf 100617462112403) (lf 51133398212635) (lf 3277145)) (node (lf 120407194837147) (lf 103916399648923) (lf 128108608413863) (lf 9664225296)) (node (lf 1335331) (lf 5973286983) (lf 16443662549) (lf 133051511095326))) (node (node (node (lf 1140973575) (lf 15435874368) (lf 1140973575) (lf 1140973575)) (lf 11879686315) (lf 8043744303020015894674) (lf 3162419)) (node (node (lf 47830836371463) (lf 16241279088) (lf 47830836371463) (lf 47830836371463)) (lf 4094107701) (lf 53332555817045) (lf 3309923)) (node (lf 121508719730843) (lf 68723839311917) (lf 1630362445917470762) (lf 102264782405656)) (node (lf 1417385) (lf 6107537483) (lf 1777849) (lf 14630469667))) (node (node (node (lf 82209907429036952849055752) (lf 15705071722) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 1360113478899384334) (lf 14564368533) (lf 3440961)) (node (lf 31337759301641) (lf 3825655847) (lf 53332555800657) (lf 3408241)) (node (lf 87421577519247) (lf 614467) (lf 68727060930605) (lf 95667980976156)) (node (lf 819750800968704162) (lf 5436448781) (lf 3482023) (lf 100067235512366)))) (node (node (node (node (lf 13020446866) (lf 119858981978166) (lf 13020446866) (lf 13020446866)) (lf 8560118009301034123400) (lf 6510223437) (lf 3522845)) (node (node (lf 12013707411) (lf 128657491050586) (lf 12013707411) (lf 12013707411)) (lf 97318457409680) (lf 53332287348821) (lf 3342667)) (node (lf 50031738724379) (lf 101717107974297) (lf 1876195) (lf 3473789)) (node (lf 53328528777233) (lf 1026937276964864194) (lf 134706483716307) (lf 102265185058846))) (node (node (node (lf 5033271307) (lf 15369453626) (lf 5033271307) (lf 5033271307)) (lf 837765199746654370) (lf 63228026183699) (lf 3326247)) (node (node (lf 117108525670547) (lf 1876080) (lf 117108525670547) (lf 117108525670547)) (lf 133602810945683) (lf 1558296054712647706) (lf 3490139)) (node (lf 102815008776339) (lf 103366643826842) (lf 127558852591782) (lf 9664462864)) (node (lf 811043) (lf 7047094345) (lf 942167) (lf 12214255651))) (node (node (node (lf 2080497675) (lf 1015872) (lf 2080497675) (lf 2080497675)) (lf 12685025453) (lf 7852433491) (lf 3522871)) (node (lf 100615582834835) (lf 7852236853) (lf 68725718605909) (lf 3309929)) (node (lf 6936696433977169445004) (lf 103916399599773) (lf 129207851638955) (lf 117657945423896)) (node (lf 1876141) (lf 7181262859) (lf 1711436585663037532) (lf 1335397))) (node (node (node (lf 7674638256168252850316) (lf 16241942642) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 96768768688294) (lf 5973401671) (lf 3547567)) (node (lf 84628054144109948558278664) (lf 3691307031) (lf 1585320401323032608) (lf 3506545)) (node (lf 87971601793166) (lf 1663171) (lf 130307430383788) (lf 10469531676)) (node (lf 3288670247) (lf 15906480331) (lf 3424519) (lf 13087653934)))) (node (node (node (node (lf 2617368583) (lf 126456051843126) (lf 2617368583) (lf 2617368583)) (lf 58827831877675) (lf 7584096337) (lf 3473695)) (node (node (lf 14161207443) (lf 827488) (lf 14161207443) (lf 14161207443)) (lf 32439284441139) (lf 53332287234073) (lf 3490127)) (node (lf 50029859659787) (lf 12416622745) (lf 1892455) (lf 83572547584016)) (node (lf 53330676293657) (lf 4899528711) (lf 134156727894226) (lf 117658348077086))) (node (node (node (lf 2885902347) (lf 133053390143546) (lf 2885902347) (lf 2885902347)) (lf 1417261) (lf 118211795902611) (lf 3309867)) (node (node (lf 1237015) (lf 1876092) (lf 1237015) (lf 1237015)) (lf 133603213598867) (lf 121510733373595) (lf 3408225)) (node (lf 837756402579759250) (lf 35738222026805) (lf 62129453998121) (lf 9664593936)) (node (lf 1859747) (lf 99135754527527676485877768) (lf 712759) (lf 524323))) (node (node (node (lf 96217938927759) (lf 14631329882) (lf 96217938927759) (lf 96217938927759)) (lf 15906349229) (lf 5973385237) (lf 3473723)) (node (lf 118209782161559) (lf 12685090997) (lf 53332555702301) (lf 3457387)) (node (lf 8117414155484147122316) (lf 35738221944865) (lf 1062978719843958954) (lf 126454038577176)) (node (lf 30239724216359) (lf 128656552321218) (lf 3162371) (lf 15704342563))) (node (node (node (lf 1543675923) (lf 14362083414) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 5839052823) (lf 3260741)) (node (lf 6789122479188201341064) (lf 100617327796375) (lf 63229100089443) (lf 3342709)) (node (lf 18144022470681) (lf 630857) (lf 1657386792527921232) (lf 10469769244)) (node (lf 3288670217) (lf 14027432077) (lf 3522833) (lf 11677769774))))) (node (node (node (node (node (lf 155655) (lf 133052584837166) (lf 155655) (lf 155655)) (lf 12416524455) (lf 5436432399) (lf 3424537)) (node (node (lf 5570224147) (lf 14362214486) (lf 5570224147) (lf 5570224147)) (lf 62125695688721) (lf 118211661586583) (lf 3260743)) (node (lf 7969822190145161560200) (lf 1515577) (lf 8634112179769926238370) (lf 3342711)) (node (lf 53328528793625) (lf 1745091) (lf 7852679267) (lf 10469900316))) (node (node (node (lf 40133852209159) (lf 12482773050) (lf 40133852209159) (lf 40133852209159)) (lf 90067113590792198824411146) (lf 62128917192721) (lf 3227941)) (node (node (lf 29138736029715) (lf 16241279072) (lf 29138736029715) (lf 29138736029715)) (lf 92487031301390908245950482) (lf 119311441666201) (lf 3359063)) (node (lf 85232590957988797898440714) (lf 1414163272303001626) (lf 6912794663) (lf 100065222246416)) (node (lf 88521223381137) (lf 117661167575234) (lf 68727329415253) (lf 126454441230366))) (node (node (node (lf 112710479126669) (lf 14630469696) (lf 112710479126669) (lf 112710479126669)) (lf 7315267629) (lf 133605092909203) (lf 3506479)) (node (node (lf 47832447000599) (lf 15704391786) (lf 47832447000599) (lf 47832447000599)) (lf 3825639475) (lf 120960977551514) (lf 3539297)) (node (lf 85837127663781805736280084) (lf 68723570860077) (lf 1925227) (lf 10939990040)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 16443580601) (lf 1597603))) (node (node (node (lf 26940249612303) (lf 15435874371) (lf 26940249612303) (lf 26940249612303)) (lf 26941189316623) (lf 14295916693) (lf 3350935)) (node (lf 819742003801809042) (lf 9002857885867424759956) (lf 121510666338460) (lf 3342701)) (node (lf 1288047087694594062) (lf 1441187618644951072) (lf 68726792478797) (lf 86871887822876)) (node (lf 127005338443943) (lf 7315497035) (lf 3293443) (lf 16241680498)))) (node (node (node (node (lf 9518817198302440800262) (lf 12214362166) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 11879653513) (lf 183623811121166) (lf 3375389)) (node (node (lf 82814444134824463330082835) (lf 14630559834) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 91882494582086001678942224) (lf 118761685827734) (lf 3195211)) (node (lf 32437673631771) (lf 35737953542169) (lf 860261) (lf 3375485)) (node (lf 35736342732825) (lf 1745101) (lf 7718330451) (lf 10940039198))) (node (node (node (lf 109962438246537) (lf 119859250413626) (lf 109962438246537) (lf 109962438246537)) (lf 129204361732267) (lf 1728595) (lf 3162407)) (node (node (lf 99516071190675) (lf 15704342629) (lf 99516071190675) (lf 99516071190675)) (lf 133602945179827) (lf 50033349713947) (lf 3359067)) (node (lf 102814874558611) (lf 103916399583387) (lf 127008828350631) (lf 13087408144)) (node (lf 319523) (lf 7047028807) (lf 16443662517) (lf 10604216350))) (node (node (node (lf 2080514063) (lf 15704342592) (lf 2080514063) (lf 2080514063)) (lf 12684992683) (lf 8929206032956583854226) (lf 3277107)) (node (node (lf 47832447049751) (lf 1015920) (lf 47832447049751) (lf 47832447049751)) (lf 3825639445) (lf 53332555817037) (lf 3342691)) (node (lf 103914654638229) (lf 68723839311901) (lf 1630362445917274154) (lf 10201071640)) (node (lf 1482921) (lf 7181279307) (lf 15638143161) (lf 14631067738))) (node (node (node (lf 88520417992841) (lf 917571) (lf 88520417992841) (lf 88520417992841)) (lf 1360112928808026126) (lf 16443482325) (lf 3473729)) (node (lf 48932092846103) (lf 3825655831) (lf 53332555735073) (lf 3441009)) (node (lf 720663361889681550) (lf 680003) (lf 110016382146554406048989228) (lf 100066027552796)) (node (lf 1035923583082487970) (lf 7315628109) (lf 3514795) (lf 102266258800686)))) (node (node (node (node (lf 1006706695) (lf 12214599734) (lf 1006706695) (lf 1006706695)) (lf 1400875) (lf 7583965261) (lf 3359007)) (node (node (lf 14161191059) (lf 14630649946) (lf 14161191059) (lf 14161191059)) (lf 97318457376912) (lf 53332287348809) (lf 3359055)) (node (lf 32437673615379) (lf 12416639157) (lf 1908965) (lf 3506557)) (node (lf 53330676293661) (lf 1630279) (lf 134706483716275) (lf 10603724830))) (node (node (node (lf 1812062219) (lf 126456320278586) (lf 1812062219) (lf 1812062219)) (lf 1053937981860438178) (lf 102158438002440724053245970) (lf 3162411)) (node (node (lf 99516339658901) (lf 16241279077) (lf 99516339658901) (lf 99516339658901)) (lf 102816619585683) (lf 1558296054712582170) (lf 3539291)) (node (lf 120407194820755) (lf 103366643761306) (lf 127008761233574) (lf 15369109520)) (node (lf 1368227) (lf 7047159881) (lf 942135) (lf 12215148598))) (node (node (node (lf 25840603750407) (lf 14362001475) (lf 25840603750407) (lf 25840603750407)) (lf 11879686285) (lf 5704933397) (lf 3211577)) (node (lf 118207768879251) (lf 12416622771) (lf 68725718605853) (lf 3342697)) (node (lf 8117288054694580748428) (lf 103916332548268) (lf 129758144512202) (lf 119856968712216)) (node (lf 1876149) (lf 99740291233316286277107722) (lf 1711436585663037500) (lf 1876131))) (node (node (node (lf 7674638256168252850312) (lf 1015875) (lf 7674638256168252850312) (lf 7674638256168252850312)) (lf 96768768688270) (lf 5973401623) (lf 3178821)) (node (lf 84628054252200188107210772) (lf 11437233557518980268054) (lf 1585320401054597152) (lf 3539313)) (node (lf 87971601760398) (lf 1728707) (lf 62129722695729) (lf 13087506460)) (node (lf 3825541159) (lf 13758980237) (lf 3211529) (lf 117659421818926)))) (node (node (node (node (lf 4764852231) (lf 128655075131446) (lf 4764852231) (lf 4764852231)) (lf 32438747488267) (lf 6510223377) (lf 3490079)) (node (node (lf 12013756563) (lf 1876064) (lf 12013756563) (lf 12013756563)) (lf 63225878454323) (lf 12691760790363645214744) (lf 3539279)) (node (lf 50031738740763) (lf 12416524441) (lf 7047274595) (lf 85771570872336)) (node (lf 53330676293649) (lf 6912925767) (lf 134156727894194) (lf 119857371365406))) (node (node (node (lf 5033385995) (lf 12483264570) (lf 5033385995) (lf 5033385995)) (lf 3288703019) (lf 133605361361107) (lf 3326251)) (node (node (lf 17044108140563) (lf 128658296356966) (lf 17044108140563) (lf 17044108140563)) (lf 6863008549520194945170) (lf 120410684874907) (lf 3440993)) (node (lf 981871590655615122) (lf 35738222026797) (lf 13282128667113555558440) (lf 133050571571216)) (node (lf 368675) (lf 14027399367) (lf 1684408939645157430) (lf 1335360))) (node (node (node (lf 10604380303) (lf 786499) (lf 10604380303) (lf 10604380303)) (lf 15906218125) (lf 7852433429) (lf 3506491)) (node (lf 100615985488019) (lf 12416622741) (lf 68725987057693) (lf 3506539)) (node (lf 1302559) (lf 35737953509409) (lf 129207784521898) (lf 128653061865496)) (node (lf 30239724199943) (lf 128657491845314) (lf 3187075) (lf 15704809578))) (node (node (node (lf 1812111379) (lf 14362124374) (lf 1812111379) (lf 1812111379)) (lf 35737416622125) (lf 12617969311018801217558) (lf 3293509)) (node (lf 7969714099905612644488) (lf 101167352135846) (lf 106993846205060452603936802) (lf 3162487)) (node (lf 18144022470673) (lf 696393) (lf 1657386792527921200) (lf 10469810204)) (node (lf 7046832169) (lf 15906611405) (lf 3424531) (lf 15369355310))))) (node (node (node (node (node (lf 286727) (lf 11677958190) (lf 286727) (lf 286727)) (lf 11342766217) (lf 5033746447) (lf 3522841)) (node (node (lf 3422773267) (lf 133055269191766) (lf 3422773267) (lf 3422773267)) (lf 62126769446957) (lf 118761685926086) (lf 3342663)) (node (lf 1269787) (lf 35737953558581) (lf 8929260084949279064226) (lf 3449251)) (node (lf 35736342749201) (lf 1679561) (lf 7852679251) (lf 133051376877596))) (node (node (node (lf 9740205152083657170950) (lf 12482797626) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 90068884478223274941366282) (lf 14027423944) (lf 3260709)) (node (node (lf 10182981059645284720658) (lf 1015904) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 92487031319405306755432466) (lf 14564384921) (lf 3178841)) (node (lf 87421711769747) (lf 1414163272302936090) (lf 128108608643271) (lf 102264245534736)) (node (lf 88521290514584) (lf 126457260597442) (lf 68727329415221) (lf 128653464518686))) (node (node (node (lf 112161730035853) (lf 786496) (lf 112161730035853) (lf 112161730035853)) (lf 7315365933) (lf 133605361344659) (lf 3522863)) (node (node (lf 47830836371475) (lf 133056611369066) (lf 47830836371475) (lf 47830836371475)) (lf 4094074931) (lf 120410617757850) (lf 3162467)) (node (lf 85837127663781805736280076) (lf 68723570860061) (lf 59930564976683) (lf 95667712540696)) (node (lf 1417379) (lf 15638143177) (lf 1908953) (lf 14362001443))) (node (node (node (lf 82209907429036952849072140) (lf 15436636262) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 1360113478899417126) (lf 14832836821) (lf 3375425)) (node (lf 963857191877664914) (lf 1499191) (lf 121510666272924) (lf 3285391)) (node (lf 1288047087694561294) (lf 1597507) (lf 68726792478765) (lf 10469269532)) (node (lf 127005875314855) (lf 6241787981) (lf 3326211) (lf 1015843)))) (node (node (node (node (lf 1335443) (lf 13087719478) (lf 1335443) (lf 1335443)) (lf 15637815465) (lf 183623408467982) (lf 3391773)) (node (node (lf 10134659219) (lf 15369715802) (lf 10134659219) (lf 10134659219)) (lf 97318524526737) (lf 118211594469526) (lf 3244363)) (node (lf 50029859676187) (lf 35737953443865) (lf 893029) (lf 3391869)) (node (lf 53328528777241) (lf 1876173) (lf 7718330419) (lf 95668115193886))) (node (node (node (lf 109962438312073) (lf 12483035194) (lf 109962438312073) (lf 109962438312073)) (lf 129205167038635) (lf 63228026200147) (lf 3211559)) (node (node (lf 117108257235091) (lf 15705350250) (lf 117108257235091) (lf 117108257235091)) (lf 102816485367955) (lf 1558296054712647754) (lf 3391835)) (node (lf 120407060603027) (lf 102816351084699) (lf 127558852821190) (lf 117657408552976)) (node (lf 352291) (lf 4899528713) (lf 1103514964915290292) (lf 11677319203))) (node (node (node (lf 3154255887) (lf 917568) (lf 3154255887) (lf 3154255887)) (lf 11611234445) (lf 1744981) (lf 3309875)) (node (node (lf 84023517546404981246148614) (lf 16241361010) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 7852204085) (lf 68725987057755) (lf 3178857)) (node (lf 121508719763613) (lf 95509714816837451367415836) (lf 1630361895557480490) (lf 10201096216)) (node (lf 1876137) (lf 7181393995) (lf 134155989614776) (lf 786467))) (node (node (node (lf 6493974569610265067656) (lf 1597552) (lf 6493974569610265067656) (lf 6493974569610265067656)) (lf 97318524477583) (lf 1761367) (lf 3506497)) (node (lf 48932092846101) (lf 3691405351) (lf 1585320401323098192) (lf 3457393)) (node (lf 720663361889681550) (lf 811075) (lf 110016824868412175078228012) (lf 102265050841116)) (node (lf 1035927981128999074) (lf 14027432139) (lf 3547567) (lf 11677466670)))) (node (node (node (node (lf 4764803079) (lf 12214640694) (lf 4764803079) (lf 4764803079)) (lf 32438747504683) (lf 6510223433) (lf 3408159)) (node (node (lf 10403111059) (lf 133055537627226) (lf 10403111059) (lf 10403111059)) (lf 97318323159184) (lf 53332287348761) (lf 3408207)) (node (lf 50029859659795) (lf 12416639145) (lf 1941733) (lf 3539325)) (node (lf 35736342700049) (lf 5839069255) (lf 134706483585203) (lf 10603749406))) (node (node (node (lf 2885804043) (lf 128655343566906) (lf 2885804043) (lf 2885804043)) (lf 1053944578930204834) (lf 120410953392339) (lf 3195179)) (node (node (lf 954862087519248530) (lf 16242221170) (lf 954862087519248530) (lf 954862087519248530)) (lf 133603213631667) (lf 1558295504352788506) (lf 3318163)) (node (lf 120409073901723) (lf 102816283967642) (lf 1908841) (lf 126453501706256)) (node (lf 1400995) (lf 5973286921) (lf 843863) (lf 12482723875))) (node (node (node (lf 2080497671) (lf 14362894422) (lf 2080497671) (lf 2080497671)) (lf 15906250925) (lf 6241853525) (lf 3359035)) (node (lf 100615985504407) (lf 12685058227) (lf 68725987057749) (lf 3359083)) (node (lf 8117414157133615939732) (lf 103915929829532) (lf 129758144512170) (lf 10201333784)) (node (lf 1026919682631073954) (lf 129207314784459) (lf 1711436585662906428) (lf 15435874339))) (node (node (node (lf 7674638256168252833928) (lf 1597564) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 96768768655502) (lf 5839151175) (lf 3195205)) (node (lf 84628054252200188107210760) (lf 101717107957911) (lf 12986944727638820388896) (lf 3277173)) (node (lf 87421510402190) (lf 1859779) (lf 62129722499121) (lf 117658213859356)) (node (lf 7046766631) (lf 14832771277) (lf 3195149) (lf 119858445107246)))) (node (node (node (node (lf 2617434119) (lf 12214730806) (lf 2617434119) (lf 2617434119)) (lf 58827831894059) (lf 7583965201) (lf 3522847)) (node (node (lf 14161240211) (lf 15435874400) (lf 14161240211) (lf 14161240211)) (lf 32439284424723) (lf 14564384981) (lf 3162451)) (node (lf 50031738707987) (lf 1531963) (lf 7047274567) (lf 86871082516496)) (node (lf 88521357631641) (lf 5839052807) (lf 134156727763122) (lf 10603986974))) (node (node (node (lf 1155085) (lf 548928) (lf 1155085) (lf 1155085)) (lf 4094009387) (lf 133604958691475) (lf 3359023)) (node (node (lf 17044108140551) (lf 15435956326) (lf 17044108140551) (lf 17044108140551)) (lf 8929043885775664726162) (lf 120960977617098) (lf 3473761)) (node (lf 981886983818403986) (lf 35738222026781) (lf 15638257865) (lf 9664692240)) (node (lf 434211) (lf 14564270279) (lf 2007273) (lf 548899))) (node (node (node (lf 11678122127) (lf 1597536) (lf 11678122127) (lf 11678122127)) (lf 8707709976289488486540) (lf 14564368595) (lf 3522875)) (node (lf 118208171532435) (lf 16443187381) (lf 121510733455517) (lf 3539307)) (node (lf 18144022454287) (lf 1441187618913452080) (lf 1941613) (lf 10201464856)) (node (lf 56628540203047) (lf 1679437) (lf 3195139) (lf 917539))) (node (node (node (lf 5570207763) (lf 15369683030) (lf 5570207763) (lf 5570207763)) (lf 35737416622121) (lf 119311441748167) (lf 3342661)) (node (lf 7969822190145161576596) (lf 101167352135830) (lf 106994141352965631956762658) (lf 3211639)) (node (lf 35736342749213) (lf 11953940565911115726914) (lf 1657386792527724592) (lf 15369207836)) (node (lf 7046897705) (lf 14832738445) (lf 3277077) (lf 126455514972206))))) (node (node (node (node (node (lf 548871) (lf 102266795671606) (lf 548871) (lf 548871)) (lf 15637749927) (lf 183623811153990) (lf 3244315)) (node (node (lf 5570256915) (lf 14362312790) (lf 5570256915) (lf 5570256915)) (lf 62126769446953) (lf 118761685926038) (lf 3424585)) (node (lf 17044376608787) (lf 35737953558569) (lf 8929278099347788546210) (lf 3187075)) (node (lf 53328528793617) (lf 1745097) (lf 7852679219) (lf 10469998620))) (node (node (node (lf 92919001391241) (lf 13087752250) (lf 92919001391241) (lf 92919001391241)) (lf 90068884532266470469812234) (lf 14027423888) (lf 3309861)) (node (node (lf 10182981059645553156114) (lf 15435874405) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 102816619602099) (lf 1794139) (lf 3211609)) (node (lf 102815008792731) (lf 1414162721943142426) (lf 128108608643239) (lf 9664200720)) (node (lf 88521156264080) (lf 1646665) (lf 13724904574675183108148) (lf 10604118046))) (node (node (node (lf 1171471) (lf 1876032) (lf 1171471) (lf 1171471)) (lf 7315234829) (lf 8929206034056162730178) (lf 3211569)) (node (node (lf 30238650327047) (lf 15704490090) (lf 30238650327047) (lf 30238650327047)) (lf 7852171315) (lf 1810525) (lf 3195235)) (node (lf 121506840682651) (lf 68723839311925) (lf 1630362445917470794) (lf 100065759117336)) (node (lf 1482915) (lf 1663051) (lf 1908921) (lf 14362632278))) (node (node (node (lf 82209907429036952849072136) (lf 15704342595) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 1360113478899417102) (lf 16443449557) (lf 3408193)) (node (lf 1253401) (lf 3825655859) (lf 121510263619740) (lf 3375473)) (node (lf 88521357615247) (lf 581699) (lf 68727060930637) (lf 10940022812)) (node (lf 127005875364007) (lf 7315529805) (lf 3350935) (lf 1335420)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 15637881001) (lf 1712209) (lf 3490077)) (node (node (lf 10403094675) (lf 126458467762266) (lf 10403094675) (lf 10403094675)) (lf 97318524493969) (lf 1777753) (lf 3293515)) (node (lf 32437539397643) (lf 11511025036863824265240) (lf 958565) (lf 3416479)) (node (lf 35736342732817) (lf 1876181) (lf 7718199347) (lf 100066161770526))) (node (node (node (lf 1006739467) (lf 12483076154) (lf 1006739467) (lf 1006739467)) (lf 129205167055019) (lf 63228026216531) (lf 3309863)) (node (node (lf 99516339626131) (lf 917605) (lf 99516339626131) (lf 99516339626131)) (lf 133603213615283) (lf 12765561280206010400794) (lf 3473755)) (node (lf 120409073885339) (lf 103366643826858) (lf 127558852821158) (lf 119856431841296)) (node (lf 417827) (lf 5973352521) (lf 942183) (lf 11678277678))) (node (node (node (lf 25840603750411) (lf 16241279040) (lf 25840603750411) (lf 25840603750411)) (lf 15906218155) (lf 5973385299) (lf 3359031)) (node (lf 87421443301523) (lf 4094074901) (lf 53332555816989) (lf 3211625)) (node (lf 121508719730837) (lf 103916399665309) (lf 130307900334251) (lf 13087473688)) (node (lf 1482925) (lf 6107521035) (lf 68726792364093) (lf 1335392))) (node (node (node (lf 7674566190327676371080) (lf 16241279043) (lf 7674566190327676371080) (lf 7674566190327676371080)) (lf 96218744414351) (lf 5973401683) (lf 3522881)) (node (lf 84626873552489231146975240) (lf 3691405335) (lf 1585320401323098144) (lf 3482023)) (node (lf 87971601793174) (lf 1630403) (lf 130307900154029) (lf 10469507100)) (node (lf 1384489) (lf 14832738507) (lf 3383707) (lf 11677491246)))) (node (node (node (node (lf 1543626759) (lf 15369420854) (lf 1543626759) (lf 1543626759)) (lf 58827026571307) (lf 7583965257) (lf 3440927)) (node (node (lf 12013723795) (lf 14630748250) (lf 12013723795) (lf 12013723795)) (lf 1466419) (lf 53332287332377) (lf 3457359)) (node (lf 32437673615371) (lf 12416639129) (lf 2007269) (lf 3383707)) (node (lf 53328528744465) (lf 6912811079) (lf 133605898215603) (lf 13087522846))) (node (node (node (lf 5033287691) (lf 12483166266) (lf 5033287691) (lf 5033287691)) (lf 1053944579064422562) (lf 133605092925651) (lf 3244331)) (node (node (lf 954862087519273109) (lf 1015909) (lf 954862087519273109) (lf 954862087519273109)) (lf 133602945163411) (lf 121510733439179) (lf 3375457)) (node (lf 120409073868947) (lf 1548349) (lf 62129454243913) (lf 128652524994576)) (node (lf 1466531) (lf 7047028745) (lf 843831) (lf 12483584058))) (node (node (node (lf 3154370575) (lf 14630469699) (lf 3154370575) (lf 3154370575)) (lf 12684992653) (lf 7852466261) (lf 3391803)) (node (lf 118208171548823) (lf 16443154611) (lf 68725987057741) (lf 3391851)) (node (lf 8117414157133615939724) (lf 35738222010417) (lf 129758144315562) (lf 15369175064)) (node (lf 1368103) (lf 119860459299010) (lf 1711436585126035516) (lf 15436374118))) (node (node (node (lf 1204243) (lf 119861129461846) (lf 1204243) (lf 1204243)) (lf 96218677297294) (lf 5839151127) (lf 3227973)) (node (lf 119307817394325) (lf 101717107859607) (lf 1859683) (lf 3309941)) (node (lf 1318945) (lf 598083) (lf 62129454063665) (lf 119857237147676)) (node (lf 3825606697) (lf 15906513101) (lf 3457297) (lf 11677728814)))) (node (node (node (node (lf 4764917767) (lf 133053121708086) (lf 4764917767) (lf 4764917767)) (lf 58827026554891) (lf 62128917192781) (lf 3178789)) (node (node (lf 14161436819) (lf 15704342624) (lf 14161436819) (lf 14161436819)) (lf 63225878470707) (lf 119311441764505) (lf 3277139)) (node (lf 50031738707979) (lf 33539064422427) (lf 7047274535) (lf 10939924496)) (node (lf 88521357631633) (lf 98531217821732469624815622) (lf 133605831098546) (lf 10604027934))) (node (node (node (lf 9887797121271134789642) (lf 1597504) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 4094042157) (lf 133605361377491) (lf 3408175)) (node (node (lf 30238650343447) (lf 133056342933606) (lf 30238650343447) (lf 30238650343447)) (lf 8929061900174174208146) (lf 990912328639266970) (lf 3490145)) (node (lf 981886983952621714) (lf 68723839311931) (lf 15638257833) (lf 85772107743256)) (node (lf 368681) (lf 15638012103) (lf 2007257) (lf 1597475))) (node (node (node (lf 11678236815) (lf 1597541) (lf 11678236815) (lf 11678236815)) (lf 1433647) (lf 14832804051) (lf 3277117)) (node (lf 118209782145171) (lf 12685058197) (lf 121510733389981) (lf 3244397)) (node (lf 17044242358287) (lf 1441187618913452064) (lf 68727060930667) (lf 133051108442136)) (node (lf 88859811120682653817520134) (lf 5436448843) (lf 3227907) (lf 1335408))) (node (node (node (lf 1812127763) (lf 126458199326806) (lf 1812127763) (lf 1812127763)) (lf 35737416622097) (lf 119311441748119) (lf 3162439)) (node (lf 7969822186296669536392) (lf 101167352037526) (lf 106994141370980030466244642) (lf 3252619)) (node (lf 53328528793629) (lf 1646787) (lf 1657386792259289136) (lf 126454307012636)) (node (lf 7046766601) (lf 15906480269) (lf 3326229) (lf 128654538260526))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fda467c43f0909 0x15b2468c7310506 0xa243f648d38a1a 0xa0439348d58506) (w 0x101a46ac8d50e42 0xf0c1c848d78832 0x236638b86128787 0x23760b088db8cca)) (q (w 0x58246fc7170cc9 0x17b433748e18236 0xd8c2f5866c8cdf 0x46c41648e38c36) (w 0x239e280852c91cb 0x18f2474c4a30721 0x62427948eb8e2e 0x23be46c86b691db))) (q (q (w 0x1c5c32a48f182ca 0x18f646f863c8cab 0x1b9a479c30305f9 0x17b430e48f58e2e) (w 0x19dc37f86de91ef 0x9da2b6c37d0ada 0xad417e48f9845e 0x23f647586e691f7)) (q (w 0x1e0a47fc28106c5 0x1862480c893099e 0x1e0a481c6410dde 0x2540b84905867a) (w 0x2e417e490782e6 0x242e09984c09213 0x624486c11b02c5 0x244610e8266921f)))) (q (q (q (w 0x244e0c481850e61 0x24560db82b90021 0xa8c30f87070c91 0x3840ba46498386) (w 0x246619f835c922f 0x199248dc2d30575 0x79c297491d8caa 0xd8446d8164923f)) (q (w 0x1c3438786b89243 0x5ba492c4f11247 0x1e343f9892781ae 0x21543e380109253) (w 0x20343d980109257 0x24b62f7870a8f67 0x19b4497c6c10d7d 0xd84499c4f11263))) (q (q (w 0x1a5e3778696926b 0x190c34cc6c10d31 0x24e6134840b126f 0x199a49dc8ef09e1) (w 0x4249ec70d0e1e 0x1c5c355493f825a 0x196a4a1c6b71283 0x1c3c32b49458bd6)) (q (w 0x1ac24a4c615128f 0x24fc4154945928a 0x4249fc8270f6e 0x4ac3e5c8590f96) (w 0x1c2a49fc93f025e 0x1ae4278494b9282 0x1f9c43a8010929b 0x20fc3dd8010929f))))) (q (q (q (q (w 0x1f3c42e80108f77 0x209c3db80108f9f 0x18924a8c1250f6f 0x2940e185fd0dca) (w 0xdf42f3867c814b 0x127c47449538c52 0x2556498836091d3 0x9a4320c5e90c81)) (q (w 0x1f4c00849578cd6 0x12f24acc3910fa7 0x193a4adc37106e6 0x35c495464f8e2e) (w 0x257e14b832292bb 0x184a351c7170d45 0x17b4379461391ea 0x16e440449618afe))) (q (q (w 0x16e43cc49639082 0x17b432249658f1e 0x25a62dc882092cf 0x1ada4b5c1e70601) (w 0x1c3c38646a38d46 0x17ae2f5861a92db 0x70c32987090c41 0x21f43e381d48c37)) (q (w 0x1f1e339837c8ca7 0x1f9e45c87e703a9 0x179e0e185e70c51 0x18a61be82cb0cfa) (w 0xccc197809b0021 0x33c0b7496f8452 0x166a4b9c13112e3 0x25de28889758a2e)))) (q (q (q (w 0x5d24bcc8eb0d6d 0x1104243497b826a 0x6cc0db830092fb 0x4d409887ca92ff) (w 0xdbc1b9848c9303 0x261611785569307 0x261e42085b1109d 0x1a4a4c4c5b91025)) (q (w 0x14042aa492d925a 0x26364ab83609317 0x1a4a4c7c13302dd 0x264e35b89918e2e) (w 0x265e27889958816 0x167a4ccc70f0d59 0x1a5c30c499b8a02 0x267e0b2840b133b))) (q (q (w 0x9da4d0c1e70a61 0xcf43c349a383ce 0xcf441c49a5867e 0xd2c40249a78f0a) (w 0xdd429949a98ed2 0x238c0b249ab86de 0xc3e30d830e935b 0x186e3d787f10021)) (q (w 0x25fe4c1897f0021 0x26be28885170b31 0x26c6134890302c9 0x127c4d9c439090d) (w 0x7ae0d981ea936b 0x26de2da85af1109 0x3444dcc2b305f9 0x26f62f486ec9377)))))) (q (q (q (q (q (w 0x134c44449bf8afe 0x155a4e0c779114a 0x1b524e1c24b04b2 0x255c1b147178e2e) (w 0x271e0ce816e938b 0x237c36a49c981ae 0x273615983309397 0x1c2a4e7c93d06bd)) (q (w 0x4940b749d18e2e 0x275606e801093a7 0x275e16982d90661 0xd7c4ecc91d0645) (w 0x277638385d893b7 0x277e0e1800b0c3e 0xcc24f0c217043e 0x18f41b049e3866e))) (q (q (w 0x176400549e584ce 0x1b542a545d98bb6 0x1b564b686e88bb7 0x1f3a2edc5ef0bb5) (w 0x92411a49e78266 0x195c387863e846b 0x27a648e83248caf 0x14122f6c5ed0cb9)) (q (w 0x1c2a282c1b90a22 0x15742aa465d8caa 0x1a4a4f5c5d30426 0x17a4335469391ea) (w 0x4dc26045e98dda 0x1b6637786d88ddb 0x23d6125825104e5 0xc8a4f6c20104e5)))) (q (q (q (w 0x8742a5429f853e 0x1b5e38786d693df 0x131247ec8fd04cd 0x1a724f8c37106e6) (w 0x1a2234ec6730e0e 0xefc10846898e0e 0x9fc39c49f38782 0x97c14089f59002)) (q (w 0x27d646a89f493ef 0x13124fcc55f0bad 0x157c2be49fb887e 0x27fe1a2876e93fb) (w 0x5d2500c4650721 0x117c1c84a038266 0xa4c0e48290940b 0xa4e47e857c8523))) (q (q (w 0x7aa322c9610c89 0xc044b0c2fd0406 0x36c0b7809b140f 0x1d3c3a180109413) (w 0x17bc38585d68e87 0x2c4ee86728bdf 0xa744ef49dd86fa 0xad4180429d8532)) (q (w 0x283615a83349417 0xc8a4a9c9530385 0x14442814a0f8bda 0x28461de83a28a07) (w 0x1392509c95509dd 0x13ca271c4e30716 0x1b0437844e58846 0x285e21f8486942b))))) (q (q (q (q (w 0x130450cc46b0b31 0xfbc2604a1b8876 0x3040b04a1d898a 0x288615a859e943f) (w 0x1852511c52b0a09 0xf3c4ee4a258e1e 0x25241924a278792 0x28ae1ec84bc9453)) (q (w 0x1aaa516c34b06bd 0x13b22f7c4ad0bde 0x28be20c84091326 0xb2518c55f0a8d) (w 0x11cc2774a338782 0x202419f8820946b 0x1ab651286ac946f 0x289608d84b311c2))) (q (q (w 0x28e61e6810d0965 0xb8616b82e1065d 0x58c51dc8ef09e5 0x28fe0858160947b) (w 0xdc41c8843507ad 0x290e26684b29483 0x13ba4f6c9ed04ed 0x5ca522c4b11286)) (q (w 0x285435f4a478342 0x285615a859a8d7f 0x292627883590bad 0x5c2525c4190af9) (w 0x10642784a4d8252 0x294621f87f4949f 0x13cc529c993080d 0x295e51d816094ab)))) (q (q (q (w 0x1fa252cc4190af1 0x16d43f94a5b8b6e 0x297e0c1874494bb 0x166233ec67d06f9) (w 0x298e2808a618b52 0x175a532c59305f5 0xcfc0cc835f127a 0x29a624e848494cf)) (q (w 0x2972524ca490af9 0x1ff43f883a514d2 0x29ae1d2848494d3 0x582536c65d0bad) (w 0x19bc5164a6f91de 0x19c43284a718d86 0x1d1418b85cc8ca3 0x29c653884ee94e7))) (q (q (w 0x13b253ac3450645 0x1faa53bc5790d7e 0x298c5344a79865e 0x9e4038872094c7) (w 0x18e023806302ee 0x58a534ca5b0ff9 0x46c52b48ef91de 0x3843a2878d0306)) (q (w 0x123424784a50172 0x1fc41d287eb090a 0x29a415a8a5d0832 0x1d253dc7fd1002) (w 0xc5417d88d5040a 0x5dc13c85ab03aa 0x296c20c84f10afa 0x1c3438786b90dd2))))))) (q (q (q (q (q (q (w 0x29ec2ce85a10ba2 0x15bc1fb855d0f5e 0x13343fe880107fe 0x1fc45318391100a) (w 0x245411843f78ff6 0xfde1fb87f687ff 0x1fd20f5c1eb05f5 0xfec1f883f7097a)) (q (w 0x1fec3f88a630722 0x167c1ff855a87ef 0xfc42b783f70a02 0x1fec3d78a630722) (w 0x29b419043f78fe2 0x1fac10987ed067e 0xa5c2cb82b50ab6 0x13c21ffc3f70aba))) (q (q (w 0x624258856f9286 0x6243c64a638236 0x112435c80e109e2 0xbf438680990e1e) (w 0x1fc42d085c10ba2 0x29b63f684cd094e 0x29e619b833f14f1 0x123c0cc853514e5)) (q (w 0x1ba427684f10af2 0x175c386870f0d72 0x29b42cd854f14f2 0x29a420c83ff0fda) (w 0x15741c58805099a 0x29721ffc80107ee 0xffc2a7c391086e 0x1ff41fb87f10ff6)))) (q (q (q (w 0xfc42a743ff8fee 0xfdc3f887fb07fe 0x32c0b043ff8ffa 0x1fd421f8a5c8a9f) (w 0xffe3fe83f707fe 0xdf436287070ce5 0x1b1610482fe8ce7 0x1fc43d784430021)) (q (w 0x26417e4a6987ee 0x16542e0844914db 0xf1c2ad4a7388c2 0xcfc2b885ef049e) (w 0xad422487eb0716 0x1fb4539859b013e 0x1fc43fd84a7099a 0x16e43f4842b0aba))) (q (q (w 0x11140084a738fe6 0x1fd4539880494f7 0x1fc43d78a6914f6 0xfde1ff850107ee) (w 0xffe3f887af14f5 0x14ba1fbc3f70fed 0x166a534c53f03ca 0x13b2539c5ab0556)) (q (w 0x19dc1be4a7b8832 0x1c3c35c8a7a8cef 0x1b542e8470d8e1a 0xe8c2964a7b8af2) (w 0x34c52f878c94fb 0x1fc43d7801113aa 0x297e06f861a93ab 0x1fa43f883a5091a))))) (q (q (q (q (w 0xc9a53fc7fd0b6e 0x29fc52e4a818236 0x81c2a04a7f8ffa 0x16ac155859c9507) (w 0x2a1e08d84b2950b 0x167233dc67b06f9 0x4940084a898b56 0x64c494878d0ed2)) (q (w 0x1fc43d781770312 0x18740b2492988da 0x13c230ec6710172 0x12c545c4091326) (w 0x2a3e20d8187151b 0x13ca34ec69d06f9 0x1b043584a91932a 0xd7c46f86aa8d63))) (q (q (w 0x237e1eb85528d57 0x42549c1d705f5 0x16f453e8487012e 0x167c2cc87f10b7e) (w 0x19742ea47af8f5e 0x29fc28087ae952b 0x29fe02581628f5f 0xd8a54bc3930815)) (q (w 0xdd42824a998612 0x816102802c8a0b 0x140a511c36f1445 0x6dc15f45038372) (w 0x7a60d981e8857f 0x16b2224c3730891 0x6e428345ad8a2e 0xe8e1b783a28a0f)))) (q (q (q (w 0x112a15ec1b70579 0x6d4118444b86e6 0x8ce0da82328463 0x111a1ebc37107ad) (w 0x6cc0f6444786e6 0xe961b783a483db 0x8da15dc1b70575 0xdc41ec4237836a)) (q (w 0xf6e1b883da87b3 0x15c22a0c5130a81 0x6dc48d45718a2a 0x8d60da82349237) (w 0x892508c36f1421 0xd9c1cf4225835a 0xf4e1b483d2873f 0x14ea113c1ad044d))) (q (q (w 0x143c2d3453b8a16 0xa960d782a48b4f 0x15aa151c1af0545 0xdac219456b8a1a) (w 0x88e0d682228867 0x13f20efc1ab03bd 0x6c427d44fd8362 0x6c60d884fe89f7)) (q (w 0x192227fc0d31369 0x6b44f04649835e 0x27861b48a26936b 0x2a4b7c1c512dd) (w 0x179400545e38bc6 0x17762ee800a8bcb 0x2a2efc5df0015 0x17c4010400b8bc2)))))) (q (q (q (q (q (w 0x22e2fd808a8043 0x70a2f0c61f0385 0x188c0e145f18c42 0x187e31281c28bf7) (w 0xdf20e1c6270385 0x19e41be46218cea 0xee634383b886fb 0x16ea311c7010b75)) (q (w 0x1c0c2dd46258dfa 0x16ee37d85ba8c4f 0x180a306c70f0c19 0x1c1401046038e0a) (w 0x22e382808a8043 0x17da1dcc7050771 0x1b0430745f78dde 0x17e633885f88c1f))) (q (q (w 0x1842302c6710c09 0x1c1c33f46118ce2 0x180638386008ce3 0x18ca315c7070c55) (w 0x1c1c2dd46338e0e 0x19d638486c68b77 0x18d22fac7090be9 0x1c2434546358e12)) (q (w 0x177638485dc8cf3 0x18822f8c7090be1 0x1bfc2ef46218e12 0x17ee37f85fa8bbf) (w 0x1a0a33bc6ff0ced 0x1b94005467f8dca 0x187e372861e8017 0x18221bec6e506f9)))) (q (q (q (w 0x1ad434746098d6a 0x178e35a85e28d07 0x17fa33dc6b50cf5 0x198c31845ff8cc6) (w 0x18ee331863a8c63 0x1792330c6630cc1 0x6cc00845e58cc6 0x71e0e380108367)) (q (w 0x420dcc1b90021 0x6d400841a98352 0x6de0db8010836b 0x420e2c1c50021) (w 0x1f4400846638f82 0x1a2e3c580108d0f 0x42347c7d70021 0x1f7c00846b58fc6))) (q (q (w 0x1b1e3b380108d83 0x42372c7db0021 0x340ea40118e3e 0x7563e181d4801b) (w 0x13ea27ec36d09f9 0xdb40d844fb86da 0x13f628484fc8363 0x6c227dc50909f5)) (q (w 0x21843e941b18a12 0x1bee1ba85028ddf 0x6e2283c5110a0d 0x1efc0d441b986ea) (w 0x198e1b286628353 0x752343c85f0d0d 0x1e5c34541d590c2 0x1a3e432868e8d17))))) (q (q (q (q (w 0x1b0235ac8710d69 0x1dcc36346c190da 0x1b9643486e48d8f 0x1a52008c72b0021) (w 0x44453a46fd9332 0x1c0617a891a8dff 0x1976191865d0ba5 0xd7a381c3cd0969)) (q (w 0xf345124705867a 0x1c2604c8a068e0f 0xcd4198824b0465 0x152a38fc09d0e1f) (w 0x17a42be431f863e 0x178c326472b86c2 0x1e2e0eb82fe8ecf 0x167a3e0c45f1431))) (q (q (w 0x58a3e1c59b08c2 0x1f4e20687d1933a 0x12d23ebc10502e1 0x84c53c47db8d5a) (w 0x32406285e48fbf 0xd242f347e382ca 0x23544d4836090bf 0x175c4a584b29237)) (q (w 0x28661a284d30222 0xe761ce839513b9 0xd82512c0db0371 0x28e2513c33f0bd2) (w 0x2642244a3989a6 0x29e604f844894eb 0x1b2a54dc4f70b3d 0x175a54ec4fd0bca)))) (q (q (q (w 0x3430d4a9f866e 0x2a8e215859c9543 0x1022552c41d0af9 0x12c20e87d18fa2) (w 0xa5c2158a9a954f 0xadc06d82fc9537 0x2aae29382fa9553 0x2ab62af83cd1431)) (q (w 0x1faa479c29711e5 0xd7c3b4833f025e 0x25b42ea4aaf945a 0x278621889e09563) (w 0x12b2559c4b10966 0xe4c2034ab58dfa 0x2ae64a584b0956f 0xf342e8892d080d))) (q (q (w 0xf342f7492d8abe 0x1ab425845ef8abe 0x2aee2d787fc8d5b 0xd140888ab90ba9) (w 0x2af634b840c9573 0xd7a55fc3cd0959 0x2b0e0b08ac191b6 0x2b162bc8693080d)) (q (w 0x1212563c1610f19 0x93c2b84ab7956e 0x122a565c55b1593 0xa5c4844acd8172) (w 0x2b3e33d86d09213 0x9142b5867b0dc1 0x1b8604a861a8ad7 0x1b842604ad1890e)))))))) (q (q (q (q (q (q (q (w 0x10d621a8ad3890e 0x254a55cc4d31571 0x186a4a9c5690ace 0x25b42e94ad58266) (w 0x2b662af857895af 0x163c2c28a950dfd 0x17b437f4adb89a6 0x2b7e08284c295bb)) (q (w 0x10ac2434ae1878e 0xd8c2f4857e95c7 0x43426984b095cb 0x1c2604f870895cf) (w 0x284a550c7fb1541 0x1a742194ae98326 0x2afe2158abe8d3b 0x13b2575c01b073d))) (q (q (w 0x35c2434aed925e 0x154c1e384ac95df 0x2bc63d785010856 0x2baa579c66f0d35) (w 0x188420484070d02 0x2bde0cc835e95eb 0x1d1257cc55f0ba1 0x10ac24249299252)) (q (w 0x235c2568afb8726 0x121404c844a95fb 0x5c5594aff8916 0x10ac2584ab382c6) (w 0x2382581c1051603 0x24a2559c11b1566 0xe8429649298332 0x2c1e1c288de960b)))) (q (q (q (w 0xbf2584c0d70915 0x2bac20343118622 0x2c1c5784aeb8812 0x2c1e25387f10a02) (w 0xcc00d80871539 0x102425984ad0a8e 0x26444a08717080e 0x2a761e684ed0d6e)) (q (w 0x1a04219837b15d5 0x21c00585dd0d3e 0x12cc25680330036 0x26444a084070812) (w 0x154a2eec4ed0d6e 0xe842454b0b8a02 0xf941f08406961b 0x2c3e220861a87cb))) (q (q (w 0xdc1e94b11897a 0x2b4a01bc40b080e 0x179c3694ad3887e 0x175449184ee9627) (w 0x2c5e49884ee962b 0xe8447383c50909 0xf1c2044b198f5e 0x33c30d4b1b808e)) (q (w 0x93c1c28570963b 0x1404585855b07ee 0x2c8615b861a963f 0x2c8e29983bf0a5d) (w 0x237a574c33d15d1 0x2c962808b0b07de 0xcd419982d50579 0x2ca649d8160964f))))) (q (q (q (q (w 0x254595c09b05f9 0x2cbe1c9852c965b 0x13042ce810512bd 0x1c7e04f871e9663) (w 0x1fb40c7891b0fd9 0x15c2390c7210ed2 0x246e2ad8553045a 0x104c599c5670af1)) (q (w 0xe1c1d08afe966b 0x2ce605c8ae2966f 0x12c259dc2b505f5 0x1ab40b04b399672) (w 0x2cf62f386f88d5b 0xe4259fc30306bd 0x5ba5a0c4df09ba 0x64c3b48129163a))) (q (q (w 0x2c760bb878d0fda 0x154c2ad83fb1591 0x2d0e2d888029593 0x2d162fd86370449) (w 0x1da40948b0f0981 0x245a5a3c4f109b6 0x1fa456a84c31636 0x2d1c35b89910b66)) (q (w 0x200c40084190f1a 0x27540b74b1b900a 0x2c6c56a817713ab 0x2c3c2464b1b8f1a) (w 0x245c023840b0726 0x16cc3f48ad501c2 0x106427886b71322 0x131c3c688031002)))) (q (q (q (w 0x1fdc5a187f31636 0x66458e874495ab 0x27543c64b1b8fda 0x2b524eac1770fe6) (w 0x1f1a56ac7f71636 0x1fd2344c0370d12 0x2b3c29d4ad595aa 0x13c449185d6959f)) (q (w 0x2c7626d83451637 0xafa5a3c1e90a5d 0x2d2618082ff05a6 0x1da25a5c4191001) (w 0x88c1d38b1d1682 0x1b4c31b83d10a76 0x179c2fd8a310a92 0x7ec11f85a50b06))) (q (q (w 0x15e42be85d10bae 0x1fe43fd87f10abe 0x26f435b87170f5a 0x13c435c896d0d7a) (w 0x12842454b4d898e 0x11c54b4b4f8742 0xe4254bc1750916 0x2c125a8c4a1093a)) (q (w 0xf545884b058a7a 0xe84220848496a7 0x1fc41ea83910c36 0x1fd421a8b110ff6) (w 0x2d4c5a844358fe6 0x1fc42d887f3086a 0x10d63fa88030ff6 0x2c4626a849109d9)))))) (q (q (q (q (q (w 0x2d4e29683bd14f9 0x10d640184351575 0xf0e23283f50785 0x2ada5aac1890fd9) (w 0x131255bc3c7096e 0x1fcc55b8b0f15a2 0x13c435b89910b62 0x1064263880316aa)) (q (w 0x17c0384b0f9002 0x26a41b0827916af 0x60c3f681a50e42 0x12941fe84df0e8a) (w 0x1b0c3f9866f16a2 0x123c1e184ed0b62 0x200c3fd87f1161e 0x200420c84c702b6))) (q (q (w 0x1fd456a84350fee 0x10d619f835e87fb 0x15f41d981fb159d 0x14a417f47218af2) (w 0x4b42604b0f8916 0x2d6e30d844116b3 0x1da44d484db1635 0x1fcc3f6818916b6)) (q (w 0x200420c855f0b62 0xd824d4c8051006 0x26a43ff4b1b867e 0xff456a87f70fea) (w 0x2d545a688009353 0x1ffc40185191696 0x26a44018abb100a 0x2b543fb87f507fa)))) (q (q (q (w 0xccc04d82bc87fb 0x14d429649a9865e 0x121c5818a9695ab 0x14a42e64b0381c2) (w 0x121c24582ff08c2 0xee25a6c0d9062e 0x15cc07484050932 0x2acc521835f0bae)) (q (w 0xcfc58d88e1121e 0x23dc33786bb0236 0x25b435b89410d86 0x133420c84f10d72) (w 0x4144e6861a81d3 0x175c2c283370962 0x16cc3f488050ba2 0x273659c81608ae7))) (q (q (w 0x2ace242839311ad 0x28259cc42b0956 0x10e405880df0566 0x1d1407487eb0c36) (w 0x1fc41c8844d169a 0x2cdc3d687f90ff6 0x4142d787fd094e 0x1e344e6810d0ed2)) (q (w 0x23dc2d987e91606 0x250440189910d86 0x200420c84f10d6e 0x24a41fe8805099a) (w 0x1fdc5a187f30fda 0x3a615983008163 0x14ac30d844d81be 0x2bfc2b9855d0aa6))))) (q (q (q (q (w 0x2c408d838b0fd6 0x273459c84ad078e 0x1ff43f48b030f1a 0x25044b685af0b66) (w 0x1adc35c88f71322 0x106449484f10d86 0x2d0c3f988010fda 0x20142668803094e)) (q (w 0x2c0a058c7f707fa 0x12c22b9c9911282 0x289c2bf4b03928a 0x2cde38b8a30944f) (w 0x15e453d86e70b06 0x14d440084190abe 0x13343ff83cd1006 0x160c2a34a7b87fa))) (q (q (w 0x235c34a86d71673 0x1ff42968393125a 0x20042d784190abe 0x200c40284cd14f6) (w 0x1ffc1e687f10a0e 0x2c63fb83fd0162 0x29a496c42d13c1 0x57407a80f10592)) (q (w 0x2e4070878d021a 0x2e40708ac681e3 0x1f1c1d680f082bb 0x176424685d50bfa) (w 0x161421684310016 0xe4c00d80330856 0x101c2048a43095a 0x18144c8894112da)))) (q (q (q (w 0x13b436186b70d72 0x13343d687ef0ff2 0x16cc3f485b10fe6 0xee2005c48f1006) (w 0x17ec01183990a72 0x89431b85df0cee 0x175419385690682 0x10c42c784ab0ba2)) (q (w 0x1fbc3fc8585085a 0x8e1e783cd0f5a 0x2354078c33f1425 0x5bc4ea819f0fda) (w 0x46c3b4878d01c2 0x8c25881050222 0x2d441ee85b30fd2 0x12943a287f10ff6))) (q (q (w 0x1aec40185b10fe6 0x1adc4a086c30bda 0x133427686b912da 0x8e058848f07fa) (w 0xbfc246852b0aa5 0x12ac2e8815d0aba 0x16c43f9842b0b0a 0x5761e385b30fd2)) (q (w 0xbf40f282a71541 0xe661168a5f05fe 0x155c199855d153d 0x57425881050732) (w 0x1fb401181990fd6 0x1b0c47b85c91002 0x1ae44b686b71282 0x1ffc1e3848f09da))))))) (q (q (q (q (q (q (w 0x1fa45a5800b079a 0x12943a284cd0b66 0x16c43f98b5107ba 0x2c43f887fb1006) (w 0x250c259400b87fa 0x1fdc00588048047 0x5ba005c8031576 0x11f43d740b1820a)) (q (w 0x239c28083bd16a6 0x2504256415d8fe2 0x13b42a986b7078e 0x200417e84190b2e) (w 0x1fa424784cd0b92 0x11fc21583f70b6e 0x16d43f984a10f5e 0x2c2e2815d0ffa))) (q (q (w 0x1fcc25087af14a2 0x17140ae87fd0b6a 0x18c278415d8016 0x26f435c84090afe) (w 0x26641f983ed0d2e 0x10641e388df0d5e 0x200458f83f715e2 0x129c3f885010a7a)) (q (w 0x18e29a8805099a 0x1fac15a8a5f05f9 0x15cc3c689cd0236 0x1b0c35b88f71282) (w 0x1fb420c892909e2 0x57400585c71002 0x16dc3f48805099a 0x297400580630ffa)))) (q (q (q (w 0x18e00580630ffa 0xbf21ccc9cf0ba9 0xcc452f8337167e 0x41408d87eb056a) (w 0x2c2b9878d139a 0xfdc58343ad9282 0x16dc3fe88e70742 0x23dc4a083ad0fd2)) (q (w 0x13c436186b70cde 0x29221d6c00b1252 0x15744b686bd0dce 0x237c34a86971322) (w 0x29f41e3838511ae 0x239c2808b1f0726 0xeb43f985b50ffa 0x18c40087ed0832))) (q (q (w 0x2c3f884a7099a 0x296a031c80502ba 0x2c6424387fd14be 0x11142cf43ad887e) (w 0x140430d8b210773 0x16e42da87e90ffa 0x18c3fa83ad0fe6 0x2c3fb880502ba)) (q (w 0x10642af8a7680c7 0x1fbc5a585dc82bb 0xeb600585810f5a 0x13b428d8b370d6d) (w 0x1aaa1fbc41902ba 0xfdc40043fd867e 0x1ffc1e6846d075a 0x2a721d6c4cd091e))))) (q (q (q (q (w 0x200426684190abe 0x20141d687f30b6a 0x2c2c087ad0fde 0x123c03187ff0fee) (w 0x235c23a84ac875b 0x13b435b89911282 0x1afc27843f78832 0x26444a08afc885b)) (q (w 0x13c429cc6b70957 0x20043f684191252 0x201426687ff079a 0x11bc55a88d68ae7) (w 0x1fcc40083f708e2 0xf3440284cd0ae6 0x18c3fb83ad0ffe 0x169c1bd853a875b))) (q (q (w 0x140c37a86cf0a32 0x8fc2cc861f0be2 0x175c0fd85a105a2 0x26f44b6857d0ba2) (w 0x57427686bd0d72 0xfde2c084190abe 0x1ffc3d687f91002 0x2c21f87f1091e)) (q (w 0x5744004503900a 0x1f7c2eb415d8a6a 0x1ae438b896d0a92 0xfdc27685970d6e) (w 0x1fb427b84190abe 0x20140ae8b531002 0x1ffc3d687f90fe2 0x16d43fe848f0016)))) (q (q (q (w 0xeb43fa85030fe6 0x13f20aec7f700c6 0x28c41ca85038ce6 0x186a1cac55f158a) (w 0x24bc36d4573825a 0x15ce2b984c08bbb 0x15ca2fec19909e5 0x131c26d876907fe)) (q (w 0x1fdc1d687f502ba 0x27ea0aec8050016 0x1adc4c88ab715a2 0x10643f6892909e2) (w 0x15ce56984c7087e 0x200230dc3f50721 0x131c2eb45738ae6 0x1fac1e3833f097a))) (q (q (w 0x167427b82b51462 0x2c2de87ed0b32 0x1ba44b686e70e2e 0x20042af84190af2) (w 0x12542fe46738a6a 0x17f618b87450fda 0x2b7a355caab0b35 0xcfc2eb8323098e)) (q (w 0x1aac14b82b50fd6 0xf1c2fe85bd0fda 0x10ec1c883dd072a 0x24bc4b68b110ce6) (w 0x1bc437485ed0e2e 0x157c2bc86f30dce 0x14d429e88010832 0x1fbc3fc87fb0fe2)))))) (q (q (q (q (q (w 0xe563fe800b0b02 0x1fac339c2b50661 0xd7c5578337067e 0x1fb436181990cde) (w 0xc0c18b85fd0e8a 0x1b8417e45fd8016 0x13041c28a7d0b26 0x1c82355c7f11456)) (q (w 0x26444de88d70796 0x1c2c388849108e2 0x1aac26385d107ee 0x1eb43f787f90fe2) (w 0x16d43fe85b90fd2 0x1ffc2af84190fe6 0x17f42e683ff0b42 0x16e43f483950832))) (q (q (w 0x2c2b987f30b6a 0x57440087ff100a 0x1fdc03183ad0fea 0x18e20c8ad88017) (w 0x5762d582af0b39 0xe562cc8a790b35 0x2c121d6c2b503d5 0x1a6c20543cb8a02)) (q (w 0xffe0cf817087ef 0x191a2b9c24f0461 0x1732145c28b0be2 0x1afc2be45fd8606) (w 0x1aae5a084c28c8f 0x179a056c0ad0141 0x59235dc285050e 0xb0c32446e18196)))) (q (q (q (w 0x19ec37b85a68e43 0x1d161f78a008def 0x1bda3b4cb3d0b4d 0x121a168c2d108ae) (w 0x29823c6c44301be 0xb442e847ad886e 0x4dc26242d18bae 0x110c24347af888a)) (q (w 0x1fae2d0859c8fbf 0x28123f8c2b90669 0x1afc27947f787de 0x11145ac47f98af2) (w 0x1ff622e844a8ff7 0x7a23ffc22113bd 0x1afc2bf48018402 0x237e21184e5100b))) (q (q (w 0xcc2494c8e91611 0x36c0b749cd922a 0x27564a28324939f 0x13924f0c29705f5) (w 0x13ca323c4230c8e 0x3540b94805900a 0x29264de8a4a940b 0x1522528c4190afd)) (q (w 0x4442584a5b8426 0x297e4978a4e94bb 0x293a530c0990365 0x136c4104a7789b6) (w 0x33c3d94a7989e2 0x6643c7874714f7 0x266c40f4a9d8312 0xf3440d85b1153f))))) (q (q (q (q (w 0xf1c40c84c51022 0x264420584090736 0x2072550c4f30d6e 0x12545508aab8832) (w 0x25c067880f0e8e 0x5a43d9809901ba 0x201a550ca9d008e 0x2ad619b8aaf8666)) (q (w 0x3c255bc4cd1041 0x133450940f1899a 0x29251bca371042 0x3b422c82cb00fa) (w 0x50c25881f70482 0x25041af8361028a 0x1b0c35b866f0c22 0x2aac278407d867a))) (q (q (w 0xb0c1638398814b 0x192c21782a31042 0x113c577837d101e 0x12c404483df0856) (w 0x19544a083230966 0xebc24788151016 0xfa422c862881db 0x5140a181f70482)) (q (w 0x182c1af83610483 0x202c08880ed0cca 0x3b61d788150f62 0x1e3c3d98a9d13a5) (w 0x5dc0c981890ed6 0x10be09287b28597 0x11661b08b1b1569 0x18462178a7b02dd)))) (q (q (q (w 0x84c1334629833a 0x1166337896708b2 0x13ca325c2831039 0x1b0c53dc40b08e2) (w 0x49c3b54a9d8d36 0x2c6c1b088070696 0x2ad61658a9d0cde 0x18455dc25f00b9)) (q (w 0x208420c8ab4958b 0x207255ac81d1026 0x2ad655a8ac78502 0x2aba538c4db14e1) (w 0x99c19b833d0426 0x1b0c337896706c2 0x1d1c3b5849509e6 0x10640b781a1033e))) (q (q (w 0x207414082cb1542 0x2b143918047156a 0x136c5094aa19026 0x2c2c40d4aaf8696) (w 0xa24323855d0abe 0xf1c40c881f103a 0x264420485b50b62 0x106c16584f30d6e)) (q (w 0x1daa55ac8211026 0x19bc31483610696 0xb2c24a8a9d0e8e 0x207440984230512) (w 0x1c8c0238ab51042 0x202455087e900b2 0xcfc19888068c53 0x4943b54aa1866e))))))))) (q (q (q (q (q (q (q (q (w 0x2ad60bb819102de 0xd2c26d8ac71425 0x2b1e0cf876b1012 0x25b440f87eb0ba9) (w 0x13bc52286b915b6 0x204440384db068a 0x26c098809d0ed6 0x5bc08281250266)) (q (w 0xb2c40447eb958e 0x37456287230fd6 0xb2e4108629101e 0x106422c86c309e1) (w 0x133c40e88210502 0x202455d819f0ed6 0x11040b7881102ee 0xb2c2478487013a))) (q (q (w 0x18a440780dd008e 0x265a165c7b31026 0x204424684cf0726 0x494099809d0ed6) (w 0x37455a841b008e 0x1643918629101e 0x116616587e90f66 0x123424783931521)) (q (w 0x8bc19a47eb890e 0x28dc144881c932f 0x123c40d8997100e 0x26442048a97079a) (w 0x110440888090d6e 0x106c55a87eb013e 0x116402380590e46 0xb2c3f487b301ba)))) (q (q (q (w 0x13c222cc629101e 0x11044088459156e 0x11c20d8ab50fd6 0x1ecc06e80590e46) (w 0x18a440782cb0fd2 0x2c6c40442cb9026 0x13344998b1a88b3 0x1eca51bc8210c53)) (q (w 0x14042ad4a97812a 0x2b162678812956b 0x1fa4192821304e5 0x17b440e8281158f) (w 0x201c19e8279020a 0x5cc404819f0ed6 0x2b4639182cb152e 0x20842ba84db0bad))) (q (q (w 0x201c19e8813103a 0x5cc404819f0ed6 0x1c5439182cb152e 0x12ca53cca7915a2) (w 0x1b0c53c4ad3879a 0x5dc3d9813115a2 0x5cc0cf876b1026 0x29e639182cb152e)) (q (w 0x123c24a8487101d 0x20444038ac515d2 0x204c0998131013a 0x1dac0d087471012) (w 0xb2c54b8173033e 0x29e63d98a790e46 0x9e432585ed158d 0xcf42778ae90d86))))) (q (q (q (q (w 0x3b403e84f08c97 0x201c562833d0c96 0x4c43b581a71022 0x20543d881250266) (w 0x29e403081050596 0x241c3d940618f66 0x204c40482cb00c2 0x1dac0c7880880c3)) (q (w 0x18653c8061085e 0x131c266890b1021 0x1840ba80991026 0x2a7c40c407d8596) (w 0x2a82076c5b50b62 0x203a325c80900c2 0x33c06e8747092a 0xa2426d893494f3))) (q (q (w 0x203c04c80ec926b 0x1840ba809701ba 0x27e440d40ed8596 0x25b404b864b01da) (w 0x208403e84ef0d72 0x5c40bb817514f2 0x207440982cb00c2 0x1f62f489fc80c3)) (q (w 0x175a030c0610f65 0x45c2f240ed8486 0xd1c1af42cb8226 0xd7c16685d48c97) (w 0x9f42f04a79868e 0x27a458d4a9f84f6 0x4642f14aa1867e 0x250c2574ac5822a)))) (q (q (q (w 0xc2c1af44af89e2 0x9f40e14ac78672 0xb5419a4ad184f6 0x343d94adf8666) (w 0x9b44004ae9902e 0x200627b8ad484db 0x2b56233845d0b31 0x13b2578c22f0665)) (q (w 0x2b52011c11b0046 0x11742244ad58a02 0x2c1e044864895fb 0x9da511c5811445) (w 0x12f211ac275046a 0x174a584c4c3013a 0x14ba58cc4f31246 0x117453a4b1f83c6))) (q (q (w 0x2c861e6854c94eb 0x2cde27789430959 0xf5a59ec1310f65 0x156c59fc55507e2) (w 0x264e4c984089687 0x28ca5a5c2b90661 0x82e03780710416 0x28ce58585011595)) (q (w 0x20343d989150771 0xabc2d5859a9597 0x2d4e0f18270969b 0x2d56199809b065d) (w 0x122a5acc10d02c5 0x1d525adc2ff0b92 0x9a25aec309094a 0x29842454b5f83ae)))))) (q (q (q (q (q (w 0x25c0db4b61890a 0x1916322826896c7 0x23f64fe821d11f9 0x2d961c884650981) (w 0xd82501c0dd1405 0xb541aa49e993d2 0x117c30d4b6784a2 0xaea30dc4c50986)) (q (w 0x2da62cf859905ae 0xe924c7c0dd131d 0x2dae2468487077a 0x10fc2cf4b6d8882) (w 0x166416b859e96df 0x8f44ef4b71887e 0x2dc415d859e96e7 0x28745b24b71887e))) (q (q (w 0xa2403e8b1a96cb 0x2dd60f382fe80fb 0x2dde0da81b304ed 0x14b4299820703d1) (w 0x2dee0cc875296f3 0xc825aecb5d1025 0x15cc2a94b7d8cae 0x3740b745738ab6)) (q (w 0x2e0606e874296ff 0x13d25c1c3a10721 0x1c9227ac9fd0d7e 0x18cc2f04b858506) (w 0x2e261408a98970f 0x122a31ec63d04c9 0x15c25c5c3c5077e 0xe845b24b8d84b2)))) (q (q (q (w 0x2d964c1848d090e 0x2e3e099809902e9 0x5d45c8c0db1255 0xbfc5b182fa9727) (w 0x2e5e04c859c972b 0x156a015c1cb0055 0x21225ccc55507e2 0x16d445e4b9b8b6a)) (q (w 0x16dc4044b9d9106 0x16dc44e4b9f9092 0xe6c2054ba19026 0x2e8e20e857e8737) (w 0x2e9640e85b71179 0x1cc23fcc4190ff1 0x264c2794ba7883a 0xa044d649938832))) (q (q (w 0x2eae1a587789753 0x21143c981870e4d 0x1e642da87a2830f 0x2ebe2db880e975b) (w 0x16e440c4bb18b6a 0x5ba5d8cbb110fe 0x1d4c0c1879b1302 0x49c0b74bb382ee)) (q (w 0x1d843c381830f56 0x5dc5d984cd099e 0x2ece20c84ed09e6 0x20dc3d3810b0f05) (w 0x2ede26d84ee976b 0x21da5dcc0bf1359 0x1e8a5ddc8110b72 0x2efe3c78bbd8b6e))))) (q (q (q (q (w 0x23045e0c5b71041 0x2f1620c84089787 0x2e341994bc78d36 0x1e4a5c6cb990aaa) (w 0x178c31c4bc980ae 0x4d419a4bcb8446 0x25c60998970979b 0x6d45e7c1b304e1)) (q (w 0x343db4bd183aa 0x2f565aa8bce97a7 0x2f525e8c00d17a1 0x1e845e88bd78452) (w 0x1a4c2044bd18f2e 0x1a2a5ecc3cd13fa 0x1eea5edc7a1001a 0x211c1148bdd801a))) (q (q (w 0x2f764238bdc97bf 0x13125f0c1310f75 0x2c8c1d14be3813e 0x2f96280852e9647) (w 0x9c25f3c2d9065d 0x14ca5f4c2090406 0x28741ec4beb8726 0x26c1804bed898a)) (q (w 0x2fc602e817497df 0x2fce11488f50665 0x1e1a5f3c2d317cd 0x15fa5fac4cd099e) (w 0x1064279442d885a 0x2fe64c8840897ef 0x2fee2f386cb09f9 0x10225fec3cd080d)))) (q (q (q (w 0x4945bf4bff879a 0x300e2218b6a9803 0x425bfc13116fd 0x11045f64c0580b2) (w 0x4d44f88c07836a 0x2af43574c09845e 0x25fa55ec4ad0726 0x4d41994c0b81c2)) (q (w 0x1ddc26d8896981b 0x2d8c1984bf597ea 0x2d0e1178b42981f 0x2702551c5a11545) (w 0x2742ce49c197ea 0x157c3d24c119696 0x305607184869827 0x9540e481cf17a1))) (q (q (w 0xe142144bd184b2 0xa407d4427884e 0xed400a80248853 0x106c03384f30816) (w 0x960888b02802b 0x1ea4581c5b30f1d 0x30662dc878e982f 0x2bfa60dc5af0f45)) (q (w 0x7041514aff874a 0x178c317864d03be 0xc841928019010a 0x23ac32a826504ce) (w 0x70610e835d0cca 0x195413380330649 0x70433282a391d6 0xa8a0e0c21d06ba))))))) (q (q (q (q (q (q (w 0x8742a442a3843a 0x1936266879a8c5f 0x30761e283bd11cd 0x24545ed81e30ae5) (w 0x1e5c2cc859f0b56 0x14fc2974c1f8a02 0x308e221868a9843 0x30961eb84450d15)) (q (w 0x28ca613c93704d1 0x308c1d18385184a 0x14fc60f852e9847 0x1404585824f17b6) (w 0x78c48a8230983f 0x1e5c5ed853f0a5e 0x2b7434d4c258a02 0x1e740ac88d70ec6))) (q (q (w 0xe4c345809b0122 0x92c1168791052e 0xfcc3cd87a7184a 0x307c1e383d507de) (w 0x1e843cb83911732 0x14042cf85ab0b52 0x1a2c15b8c188123 0x167c04883a10f32)) (q (w 0x2463d585011846 0x1a2a1f9c5c705fd 0x16642cd8add813e 0x24628080911833) (w 0x306628085ab1831 0x16542e182fd16f1 0x81c60c8bdb0456 0x2442998a6111ce)))) (q (q (q (w 0x2b742cd87970a02 0xadc5bc45958a02 0x16542cf45c38d16 0x30645ed822b0b86) (w 0x239c2808533040e 0x2f4415d45958122 0x1f0c2e181cf03ce 0x1e5c2b8853d0722)) (q (w 0x24429988e70f42 0x14042ca8b990aaa 0x2b7629e83908b87 0x1e5c04f85990b52) (w 0x2e6404888e70f42 0x170e2e185010b2a 0x2e642e187c315b9 0x140404888e70b2a))) (q (q (w 0x273a048c7a10f2e 0xafa2cac0db17de 0xf3446345c3813e 0x2f464bf892a95bb) (w 0x29aa5edc0df0d15 0x1d6a5f7c485077e 0x228a60cc89f092a 0xafa60fc75f092a)) (q (w 0x308e17f82fb012e 0x1ea2612c3a50915 0x30ae3d18c298122 0x2f42616c0dd16ed) (w 0x30be07089170262 0x27024dcc0db1371 0x77a618c4c70982 0x1b3c3158621000e))))) (q (q (q (q (w 0x142c0fa853b0d9a 0x25cc4ae816e800f 0x1c740cd879c92bb 0x84c2ab49139226) (w 0x30d602b81649867 0x2982283c3750a0d 0x11fc53a4a6186e6 0x29d62898a8288ff)) (q (w 0x61a541c0e11721 0xdc43a241879226 0x1fde1b987f68e8b 0x2e4a489c00d036d) (w 0x256c5154b91922e 0x1a761b5869c9457 0x186a37bc50f0ded 0x6b45e5461b93e2))) (q (q (w 0x2abe0c98aae9727 0x154a4a9c50d12a5 0x75448943d787ae 0x2f2e15c8c109227) (w 0x2f4a56dc34515b5 0x16d44194bd39062 0x30de1d188e69823 0xbf261cc00f0f75)) (q (w 0x10ac5b54c3b85aa 0x1ae44b689f8987b 0x310609289ce987f 0x310e06d82b70601) (w 0x7145ee4c458f76 0x30e661c82ab056e 0x2f12623c18d0edd 0x2cac4e74c49878e)))) (q (q (q (w 0x3540b74b2b81b6 0x313611885549897 0x2e52589cb130a75 0xaac17d4c4f8366) (w 0x15545cc857098a3 0x31560068b7698a7 0x260a591cb230a65 0x4ea62bc92b1506)) (q (w 0x2540714c59812a 0x3176115827098b7 0xbf262fc0950661 0x340dc4c6181b2) (w 0xa9c4894c638a22 0x319e00681b298cb 0x1cea230c4610b59 0x187c32f45ad883a))) (q (q (w 0x4dc5f183308cbf 0xdc41c0891a97c7 0x248c527491b86ea 0x31ae21f859898d3) (w 0x179261fcc3f149d 0x4bc2614c6d817a 0x27e436a89fc98df 0xccc1a88c648dab)) (q (w 0xad41974c71866a 0x260c1de8a0098e7 0x2fda500c487091a 0x9542aa4c75925e) (w 0xbea63ccc5318ef 0x37c17e4c7b854e 0x31fe0f382fa98fb 0xbf417f81e518c9)))))) (q (q (q (q (q (w 0x12c455185d49903 0x320e2d887989547 0x1e92642c137179d 0x2dd2643c7a90122) (w 0xc546314c8981c2 0x255c1ae4c8b8626 0x323e23c8164991b 0x6d25aac22916a9)) (q (w 0x16bc40c4c91801a 0xbea64ac81f1927 0x16bc4474c978552 0x326e2d788329933) (w 0x102a64ec3cd1111 0x16bc45d45238a46 0x32862d98ae8993f 0x22fa651c21304e1))) (q (q (w 0x325664a85b30b6e 0x329606580bf0ea1 0x1d62653c5b710fd 0x16dc4474ca98b6e) (w 0x32b62d988109957 0x1f3a657c5b31025 0x4343b64cb1801a 0x1e4406088289967)) (q (w 0x3044074cb58e92 0x32c2652cca50e8e 0x25e41334cb19136 0x22a4006868e92f3) (w 0x32e600686b4996f 0x24de13389370811 0x130265dc3c70a95 0x32f621f8a1d1402)))) (q (q (q (w 0xf161df83c5119d 0x1f04467852517dd 0x27ec1e283910e8a 0x10fc2608a1d13e2) (w 0x293c02b88f0878b 0x32fe02b840c97df 0x111419a85511441 0x2852660c1370f5e)) (q (w 0x8b46394cc38b82 0x331e02b879c998b 0xd82664c21304c9 0x6041af4ccb8502) (w 0x15a42e94ccd8612 0x166c36585a10bce 0x892667c4f70362 0x334619083230072))) (q (q (w 0x334e15b8b9705f9 0x14ea5cbcb63172d 0x26c266ac51f03ea 0x16e44424cd780ae) (w 0x23544264cd98b66 0x246442548d593ee 0x157c3174cdb918e 0x337e04b848699bb)) (q (w 0x27542594ce1813e 0x33961e6887699c7 0x2f42673c4191105 0x313a504c0d51412) (w 0x135433d4b2b9656 0x217e1a3885e99d3 0x20a41178c7917a9 0x33ae42a8337067e))))) (q (q (q (q (w 0x1cb402c89071255 0x5dc0c4819b0f32 0x624504879899db 0x303e607816e9413) (w 0x5dc5044cef824e 0x26ee4dd892a9413 0x2cca673cce70afd 0x9645ea4b33883e)) (q (w 0x8bc2aa8c5318f2 0x32ee1098cba99e3 0x1dd2679c6bb0df1 0x6240c9879919de) (w 0xd741b1833702ee 0x15ec2f48cef90aa 0x33de15c83b899eb 0x33be48c8cef1051))) (q (q (w 0x25763ba812712b9 0x220c43c851b19cd 0x89a673c66b137a 0x28245d74cf9806a) (w 0x2c6c0cc8ced0ea2 0x23ea504c8870a32 0x28845d7cb3b14c2 0x20a42db89b7101e)) (q (w 0x339c67783031412 0x221c420887909ee 0x13342ba80369413 0xb1c2ea8ce78ba6) (w 0x1a0c31d86bb19a2 0x148459986c90d96 0x25b44de81b10a36 0x19ac32a89910b5e)))) (q (q (q (w 0x1f1443d86650cce 0x20a4675828510f2 0x282414087f319e2 0x13dc44088411106) (w 0x29e267dc88710aa 0x1a5c3858b3319ce 0x334432c8655137a 0x18ec35d82c3059a)) (q (w 0x6c436486cb0d06 0xd7c2d7851b0a42 0x33c4676882919f6 0xa0414287f319d6) (w 0x1f1443d88811412 0x210443c84f710aa 0x27e20d8c883110e 0x199419f8b1b09d6))) (q (q (w 0x13ae37389fd0e16 0x19f232cc41913f9 0x18a341c4d709aa 0x169a599c66b137a) (w 0x174c26a82cd19e6 0x1ba4497896d09e2 0xd7c20c85790de2 0x33b42af87c510f6)) (q (w 0x339e14087f31666 0x2ebe5108cc3175d 0x203c673833f1052 0x221450485b70a36) (w 0x21e427b81b109f2 0x6c644188871082 0xc8411c821318a5 0x33e413444f999a2)))))))) (q (q (q (q (q (q (q (w 0x135c6744a0984ca 0x21dc4b8892a99d3 0x24aa679c5d5099a 0x8ac2aa4cf99882) (w 0x33f62ae8cfb8ca6 0x16ac66785d303de 0x18942cd82990b42 0x13e414b858d110a)) (q (w 0x13dc3e2887b1106 0x1b2c31d86751102 0x199432a81b109f6 0x7be3f9866712da) (w 0x16342c189eb0641 0x25b4332865509ee 0x73c62942998cce 0x27c19082bb0426))) (q (q (w 0x13e62cd8599052e 0x15740eb8cc90aa9 0x16842de85d30a5e 0x221431282e509f2) (w 0x19544b681ef0532 0x13dc332866711d6 0x13ec33a888110fe 0x203a14cc8290362)) (q (w 0x2df413249eb99f2 0xba42f3821516fb 0x27ac1738305060e 0x64c3f987990eea) (w 0x2c6c0bb8ced0312 0x20a419f829919de 0x13ec36587c510f6 0x194a14cc8790362)))) (q (q (q (w 0x282411681d71842 0x13dc2ae85690aaa 0x1b2c31d888110fe 0x220c18e81b109f6) (w 0x15f42108ce8999f 0x1d444ae879899f3 0x5dc0cc81890326 0x203c4dd875092bb)) (q (w 0xd242f38307061a 0x33bc1818361068e 0x33fe4ae87c510f6 0x282418982a71525) (w 0x203c2e98569199e 0x1b2c31d85b30b06 0x220c18e81b109f6 0x13dc4408cf10fe6))) (q (q (w 0x33e42eb42a790aa 0xa9c4428b4d199e 0x214c4418cf10fe6 0x220427b885510f6) (w 0xa9e0d884fb0d92 0x203c66785c718f5 0x75c0ec8cf50a5e 0x179c50481f303ea)) (q (w 0x33c41a383490fe6 0x25b44de82a71106 0x1994333866b11d6 0x21e414c831d19fe) (w 0x13dc42a87c510f6 0x1b2c31d888110fe 0x1fca14cc1b109f6 0x21544418cf10502))))) (q (q (q (q (w 0x7bc1408882854f 0x308a0f7c299067e 0x18940f38a938b02 0xd7c1818305101e) (w 0x1aec3f982c119da 0x21ec43c88830502 0x1dd263dc87f0f8a 0x31ea4f5c79913d6)) (q (w 0xa9c414833f03de 0x13ec36586750532 0x7be0d884f71102 0x15ec21081fd1625) (w 0x1f1443d8cef13fa 0x640ef42998abe 0xcc2153c26504ce 0x140a27dc12b055a))) (q (q (w 0x135c26a85830842 0x26f44fc85d313fa 0xd84333866b12da 0x21ec4298ced199f) (w 0x33d60f7855f0362 0x13542c183b30a05 0x27e42e984f309ae 0x2ccc4b6892f0aee)) (q (w 0x21ec42986670cda 0x2fea281c55f0362 0x13ca166c583059a 0x108621085790766) (w 0x1084341862118f5 0x24bc52784d709aa 0x174c3888713137a 0xa1c281835f059a)))) (q (q (q (w 0x21e46768cf5050a 0x6c43e2887b10a6 0xcfc0f788830abe 0x17943134b339052) (w 0x642c682ed010a 0x24441328321064a 0x13ac47586550546 0x6c43e2885310f2)) (q (w 0x7bc10e8281067e 0x220c4148b330fe6 0x19ac4de86588033 0x203a2c6c8790547) (w 0xb344428307142a 0x1f1443d85a10b06 0xcca166c1b109ee 0x21dc09784c31976))) (q (q (w 0xb342e884c7099a 0x1b9c374871712da 0x1dd42c68cef0532 0xcdc1a3834b0692) (w 0x6c443c8cf50b1b 0x640f788830abe 0x1b4429d8a588cb3 0x24bc527842119d2)) (q (w 0x174c3888713137a 0x214c281835f059a 0xa140f7855f10f6 0x196443c895d050e) (w 0xb3644181b10032 0x140e63285c705f5 0x203c534891f03ce 0x8a436584fd0b66)))))) (q (q (q (q (q (w 0xcdc1a38bd50d76 0x21ec32c8279059a 0x13dc42a87c510fa 0x6444181b110fe) (w 0x16342af8cce859b 0x21ec429887912ba 0x640f7855f0362 0x220c16687f30502)) (q (w 0x6240c989ea8033 0x6444341b182ee 0x7be02b87988033 0x2e5200cc0191081) (w 0xb3648f81e70b8e 0x16ac17d81e10ca5 0xc8414b859b0b82 0x31222c6c2130456))) (q (q (w 0x9cc2ad8659808e 0x21fc4db858d18f2 0x199432a8991059a 0x33c4675882906c2) (w 0x21e4676888710aa 0x1ba60f38b22859b 0x26da4f5c2a31635 0x21fc4f58829175e)) (q (w 0x33b416688810dd2 0xb364208879110e 0x14bc2ae81e319f5 0x16842de85ab0ba6) (w 0x16dc66c887f09f2 0x1994333865512da 0x33c4675882906c2 0x33b4443880f10aa)))) (q (q (q (w 0x27ac43c4b3390f2 0xa8c1b049eb910e 0xcdc48a832e8547 0x21542a482130546) (w 0x20a42af8ced0032 0xd245894baf99b2 0x10842bd8307060a 0x24bc3738cef06c2)) (q (w 0x1b7436d87170cde 0x1f1443d8519175e 0x27ac653855f19da 0x221c6768b331102) (w 0x24aa599c80f10f2 0x2cca5d7c3310256 0x7ba166c841059a 0x279408280471722))) (q (q (w 0x21fa0f7c33f1542 0x75c29a851f0a5e 0x26f41328a511667 0x84c332866b11d6) (w 0x26da5fdc55d0aaa 0x99415381d71676 0x254a624c2e511d6 0x1adc2778499092e)) (q (w 0xc342f0862b1892 0xd1c2e789bb0ea2 0x2fec67783610606 0x155410981ef1052) (w 0x21ec429855d0ad2 0x21e40d887f30f8a 0x292433541ef85ca 0x4bc521887692a7))))) (q (q (q (q (w 0x156c5c683c7020a 0x18ac62449bb90f2 0x84c13281f30bc2 0x21ec47589411376) (w 0x13ba4ddc3030f8a 0x33a433d85d108ae 0x15f40fe841f0386 0x1b9c38584210af6)) (q (w 0x20a43ba89bb0d6e 0x2c6c1a3834b0692 0x7bc4a98cef06c2 0x21ec42988790362) (w 0x210417287f30f8a 0x2fec67741ef859a 0x1554109826505d2 0x254e47588790aba))) (q (q (w 0x7240eb8cc918a5 0x20a24ddcb470a5e 0x19bc1b0895d09f2 0x14d42de857b0de6) (w 0x23ac32a89531376 0x21fc66c88790fe6 0x24aa2dec80f0b6e 0x16842cd8599013e)) (q (w 0x6243a8879919e6 0x33bc1b0830902ee 0x33642de86650e16 0x2eba2dec879101e) (w 0x20a43ba8cd9122a 0x16f419b833f0696 0x7bc407888110aa 0x7be16688411102)))) (q (q (q (w 0xccc3ba812f19c9 0x16f615183370696 0x6451885490426 0x6c44f588290abe) (w 0x31ca4a9c2e510f2 0x2c4c13289b70426 0xcdc1a383491666 0xd842bd842103fa)) (q (w 0x259c49786e719de 0x1b7436d87170cde 0x6c44f5882912a6 0x157c3e2887b10f2) (w 0xb343f9884105ca 0x25742de495383de 0x152441482130b7b 0x157c00c8a3119ba))) (q (q (w 0xa641a483609377 0x33bc414830512ba 0x1c5c33786e709d6 0x16dc43c89bb0dba) (w 0x21040f78953101e 0xa9a0f7c2cd0fe6 0x221a153c5e10c56 0x2e40b041ef83de)) (q (w 0x29c05c80ee859b 0xa840fe81ff0602 0x14ec24d82970536 0x1b442ff86a719a2) (w 0x33a434186210c72 0x15a41d984db09aa 0x15f427984f10ace 0x19a4301833f144e))))))) (q (q (q (q (q (q (w 0x19b4497866b137a 0x14fc28140a79636 0xe4c4c289a104aa 0x11c5e2840b078e) (w 0x20a411788f904e2 0x21e46768419014e 0x22144db850503ce 0x195443e887b10a6)) (q (w 0x29e3f988811322 0x159c077c4d50d11 0x15f427885370a3a 0x21ec4298629144e) (w 0x19ac4de887f03ff 0x33b458d866d125e 0x1064440850110f2 0x1334077425590f2))) (q (q (w 0x13c429b851d0ace 0x21ec429857f0afa 0x19b44de892f0832 0xcdc1b080ef8cd6) (w 0x954414822f18e6 0x140443f887919da 0x1fcc4408991014e 0x3364280887e814f)) (q (w 0xf4c57542558b6e 0x99434686710436 0x135400386770f8e 0x13cc27885670766) (w 0x214c3148a270afa 0x26f44c888eb10f6 0x2c6c336892f0cd6 0x29c20c88790362)))) (q (q (q (w 0x95443c89b7101e 0x18e4504429b9102 0xecc26a8ce9000e 0x13cc27885670ad2) (w 0x26f4497857f0afa 0xda1e9c66b0cda 0x133426b86830752 0x21ec42984f309e2)) (q (w 0x411345038d22 0x18ac5048c4903be 0x7f42fd85e10c6e 0x140c35e89bd0afe) (w 0xd8c1a383490606 0x214c1e98cff06c2 0x264447587c510f6 0x20a443c81b1101e))) (q (q (w 0x26dc43c829b0832 0x220412a880f014e 0x26f44c881fe814f 0x2c6c336892f0cd6) (w 0x21e40d8887f0832 0x220412a80a70a02 0x23ec62f81b883ff 0xd841b183370606)) (q (w 0x7fc41480ef056a 0x140443f88790362 0x9544078991014e 0x7bc42088871102) (w 0x3be22286ec814f 0x1fcc4f58ced10f1 0x20a4443801919ba 0x84c2de887883ff))))) (q (q (q (q (w 0x64518855f0a92 0x1c5c05381ff110e 0x173c27840a79082 0x6c41b084190afa) (w 0x220412a8879110e 0x1adc33281ef1082 0xa620d8c0a70dce 0x25741b083470692)) (q (w 0x21e444384eb1052 0x1bec28c86e70cca 0x7bc05381b10a86 0x1640b840a79082) (w 0x7be1f5856c8363 0x16842d58cfd0ba5 0x79c4078cd909f2 0xc744438b2303c6))) (q (q (w 0x199c4b686650caa 0xc8464589e083ff 0x79c13882130456 0x19540ff8255101e) (w 0x1fec3ba41ff8cca 0x131c26684db10ee 0x175c2ba84f08533 0x24bc38582990537)) (q (w 0x18dc668865b0caa 0x336417383050bf6 0x2c8c0f3892b101e 0xa1c14287c510f6) (w 0xa043f9887919da 0x308a1e9c887067e 0x203c0f3892b192e 0xc0c1e982550a02)))) (q (q (q (w 0x220413c81ff06be 0xa043f9887919da 0x210419f831d014e 0xa642eb41ff910e) (w 0x16342aa892b0aba 0x1994333865512da 0x167a1e9c88710f2 0xc0c49582b714da)) (q (w 0x21e467683d306be 0x24aa1e9c887067e 0x24bc14d44eb8532 0xa6e333866d12da) (w 0x17542d08cd30371 0xa6c1af830318d2 0x26dc40783d309d6 0xcfc0ff887f0b6e))) (q (q (w 0x21e467688871102 0x210405382810fe6 0x13c408288ee83ff 0x141420c82990fe2) (w 0x1640f387990372 0x9c4139880f008e 0x20a4678822f04aa 0x21e44438ced03fe)) (q (w 0xa043f9827910aa 0x210405382890e5a 0x108456741ff9102 0x26f449784d709aa) (w 0x339c335866d0536 0x157c19f85b306be 0x21e4443880f19da 0x214c28c8b2303ce)))))) (q (q (q (q (w 0xa043f9828710f6 0xf4e0ff8841014e 0xa642a48213179d 0xd7c332829b0e2e) (w 0x221c676855f067e 0xf4c43f89b710f2 0x1fcc13c801910aa 0x7fc42080a70502)) (q (w 0xecc2d38b188033 0x15dc1bdc6f906f6 0xc1467386bb1626 0x221c407855f0b66) (w 0x146459181e710f2 0xa1c14287c510f6 0xd5c0ff82810fe6 0xf4e42080a706b6))) (q (q (w 0x24ac14c892513f1 0x21e44438ce70aee 0xf4c43f89b70b5e 0x29c00c835706b6) (w 0xa6a00cc1ff1082 0x33b419f835f09d6 0xa043f98879110e 0x642838841014e)) (q (w 0x2e5214dc1ff0a86 0xdec58943d383ce 0xf4c40783050d76 0xd6c2af8ce70aee) (w 0x21e4443830306ae 0x1bec2c085190536 0x1f1443d80190a0e 0x1fcc143828510aa)))) (q (q (w 0x150c42080a70502 0x2743f8401983fe 0xae4329859f0452 0x79c4078cd9169a) (w 0xa6e591892b03c6 0x330c47d8a611729 0x16dc4db880f1442 0xa6e42a829b10fe)) (w 0xd2c198812b0ee9 0x357866e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,31738066279019207557824551),(5,1425454),(6,1026919682631073939),(8,9799073808),(10,479173073410974450646344410554907928698894),(12,117655328178235),(16,127242025229758921382625287),(17,240188176272918691969226989599),(18,11621863147636018077725),(21,109963310661769),(27,100957481266341228285886534),(48,12215115830),(49,13577366650333239771233),(62,309519165923712737481087778833),(69,127242468005662085500534803),(72,1094503917570736158),(82,12987327536356194172960),(83,117655328178224),(86,64383048328715367900954771),(88,87971601760283),(116,842273746773524627),(118,14020088496554242351149),(119,1094495670428459155),(120,309514329630174497402702397472),(174,133604757168309),(195,10604380193),(212,1196067),(216,788217906391629969),(217,13020487826),(218,13020520594),(219,13020586130),(220,1859730),(224,1271288134118283426971757827006145081196797986),(225,14905419600110310195234),(226,13020536978),(227,13020602514),(234,107214464712872),(239,10847144912192706764806),(244,100067236446375),(245,8486331036855090659496),(246,126456052383911),(247,2515288693821595332952751874785324),(255,117655328342102),(258,109962371203209),(261,62871485144761566481203340),(273,10994520702001000833034),(274,10994736874783114616842),(275,10994736881380184383498),(280,102266259734699),(281,128654538801323),(282,1053944579131490446),(283,128655344124075),(288,212523165492200682788326650029407069528578917757329434),(298,1058470721363820599),(310,100067437764751),(325,2271877479334687806636249575604240),(328,11879694480),(329,34156139261147557071765518),(332,73450139410150141262012502),(333,1017931176080695382),(334,16616688732438838669006218255830958086),(335,11585073225236054728730),(337,309519165923789298674820317216),(338,11289920815357093109778),(339,411078048925814595148352666896638757109794),(349,837769598330101906),(350,1089971177462849682),(351,1089973376486105234),(357,123615100291544634567647238),(358,1288112508703596570),(360,63140865383266934065693321275441217602),(368,134702725243050),(391,247605237042488134778759692312),(392,824258249557745814),(399,109411771653769707727052827),(427,529894860663912729681815150653),(446,14794739153262386675778),(458,9003105606939157643476),(460,37783211921949166198521888),(461,1504258906229702670),(462,2028456387322249135360833805762570),(463,12027736550504451858438),(465,14362935495),(466,15436677319),(470,73450729886136926427529384),(476,1094498968963268755),(481,1026942225639678146),(482,8966167083895043580058),(485,1094503917571203273),(489,1040438178900009135),(491,1062978719844090060),(492,15705145547),(493,15705260235),(498,183624683593798),(505,128105386918038),(507,237499880882190),(510,12802603372845937917984),(511,716158662750642318),(528,111234162421339913628229664),(531,1712272),(532,65289410570967669760229521),(534,34155991763780352531103776),(535,819742553893199926),(537,12470512451469814947858),(538,11806479192865622130720),(547,1089990970954121427),(548,981902380739747986),(549,1089990970819895442),(550,968376736504135827),(556,96720780746995556891885600),(560,134706416476340),(575,119861331779735),(597,1022603762376592208827599511626),(599,240188176272891670371462545434),(625,14832844956),(626,12987016787981636993041),(634,2535581007247682056356713288040480),(637,846779546430840979),(638,194621209362531),(639,118211795427475),(642,16242229475),(643,16242262243),(657,1504258905759604750),(668,874050957662346575839704604746),(669,1621353597059530792),(672,128108541313192),(679,10551929453568162258970),(693,2271899778577775247328590166507581),(695,1562802403186180128),(696,15906472108),(697,1058470170803519662),(714,824250002012627091),(723,1675403390463148084),(726,1089950282312196177),(733,1751962934055714870),(737,1089987120784113843),(748,14351864145614343323654),(749,1860046026913169450),(750,2974049),(751,14647012050793696149510),(752,14315123789751604543522),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,3023169),(757,3514655),(758,3547451),(759,37783101309053563839332412),(760,14499591230488700059682),(762,3219725),(763,3481873),(764,3547409),(765,14647165183078376472610),(766,134155989614649),(768,3186967),(770,3547417),(772,3318043),(774,3416349),(775,3514653),(776,6715335506192367820854),(777,3023135),(781,8412701700842472407194),(782,1950141653927059470),(783,14794739135668052885538),(784,14499591248083033849922),(785,1801502529956790326),(786,1765473732937826358),(787,1837531326975754294),(788,309514329630138468605683433504),(789,3186983),(791,13355929156955920621615),(792,3350823),(793,3186987),(794,3219755),(797,3350827),(798,1445681871819456550),(800,3481903),(802,34155991687194967395319822),(803,34156139337730741036646417),(804,282280554095039643588122443794),(805,11806479192865420779552),(806,8043492053604476100638),(807,3383607),(808,3547447),(810,3383611),(811,2580783),(812,1504313885569458273),(814,37783211994004011390222362),(815,11695686131284848214050),(816,3350845),(817,1196099),(823,3547457),(824,3187015),(825,1094478076094898330),(826,3219811),(828,3219787),(829,14942313105852063088706),(830,15052993570294320398402),(831,3285319),(833,123315045737123898500644930),(835,1196133),(836,55497419007053436558229601451265015874),(837,10604396574),(839,15436234854),(841,3023183),(843,3481935),(844,3514703),(846,282280555275775397087943393298),(849,2892119),(853,68916852301775236653883546),(854,27808651527870649867649046),(856,3514715),(858,16241541234),(861,123616834470152191827386402),(863,3023201),(864,1196144),(866,824256049930616982),(867,10470178844),(874,37783101309053563100954672),(875,3416427),(876,3481963),(880,10551929453568162258958),(882,15704670314),(884,1040455773099319471),(886,990912328639144083),(887,1876114),(891,35365286459720864111280180),(893,15705358563),(894,2842959),(895,11585118278274758623261),(896,837771247530205330),(897,1558304301049856026),(898,11806208973589243494429),(899,32342160285460896812359702),(900,1035943925054292115),(902,1715933586945441880),(903,1053945129088696474),(907,3383659),(911,1053958323832209555),(912,282280554205729115229634494482),(917,34156139261156903793066016),(929,10201743384),(930,1026942225639629000),(947,11326598117525976858630),(948,289712427268365146958739079202),(965,101167351906343),(966,1094493471136735379),(982,133605831139541),(983,1094495119531794579),(985,12215009334),(987,12483444794),(989,1196096),(992,133605831188693),(993,133605831123122),(995,14315123807345938333762),(997,14630928474),(999,1196128),(1000,2951812335760220307470),(1001,2730433392477196206094),(1003,87971601694747),(1005,1292583126337929242),(1007,1094493471136465043),(1009,8296213655892576140887563882840074),(1011,98967590600828),(1013,64987511112390551940628494),(1016,1094477525197996179),(1019,1026942225236975816),(1020,4169450606599229603872),(1021,1094495670428213395),(1022,1089990971155439762),(1023,145657469730894100294040714567449183404038),(1024,127006881423459),(1026,34155991763778153507848224),(1071,123617277192009961460531234),(1127,1094495120471548102),(1128,783705507583754289),(1129,13429788191944845393964),(1130,95667175694383),(1131,1504264404458881094),(1132,3383583),(1133,2629919),(1134,1445673074652561430),(1135,34155991763778151360233489),(1136,10551947470165694996502),(1137,1292568830941724704),(1138,837722313356206107),(1139,1094503917638443206),(1140,8412692696941886718105),(1141,3383599),(1142,12986944725439260139551),(1144,1589788262728384526),(1145,100615380738099),(1146,103915594293390),(1147,3547423),(1148,1058448728514674830),(1149,1094477526137757846),(1150,309519165923712734181814820878),(1151,11806425149669892284448),(1152,981870488190722141),(1153,2482463),(1154,702623118883528763),(1155,87971601735822),(1156,101167351095319),(1157,990912328638914707),(1158,10551947470165694996494),(1159,86441775180659589822799886),(1160,11142315338119512449038),(1161,1026919683100868776),(1162,133603683426483),(1163,968374535870169230),(1164,11806479192865622130736),(1165,15772180667),(1166,2629947),(1167,1044962122311065775),(1168,19647258394216945615552526),(1169,3121505),(1170,1715924790516776992),(1171,968361891486449817),(1172,68916704736828746720600217),(1173,14362493014),(1174,284756435538809090376894529542),(1175,3514721),(1176,2892097),(1177,1445708812874547232),(1178,2535581004224740196409047903346705),(1179,2951812344557387202574),(1180,2951794330158877687822),(1181,1292586425543950368),(1182,3121473),(1183,86322065391674),(1184,3383643),(1185,2892123),(1186,2842939),(1187,3416379),(1188,2580767),(1189,3121499),(1190,1873550777474744352),(1191,1196156),(1192,837756952402681914),(1194,1589806406616612896),(1195,1445681871819423758),(1196,954875284611940498),(1197,14765744323),(1199,1414228693312036890),(1200,8486326530506415726742),(1201,14362787904),(1202,117659959279646),(1203,3547439),(1204,12214829143),(1205,1040432131183337622),(1206,3416445),(1207,873801694353678509),(1208,986376289995923603),(1209,842261101920067731),(1210,133606032556210),(1211,16309330098),(1212,1589797059895312398),(1213,986391133402873998),(1214,986407080079573139),(1215,118209782136978),(1216,102815008776282),(1217,14430003350),(1218,1062978718233223343),(1219,16242098240),(1220,12214599767),(1221,1094504467595583658),(1222,19647258394225192422604814),(1223,986406526632845459),(1224,3383631),(1225,4169401058205691543566),(1226,194069171585038),(1227,1058448728716075162),(1228,3416411),(1229,1094503917571162290),(1230,2744607),(1231,2951794321361710792718),(1232,1044962120432017583),(1233,1040432130981970062),(1234,85766269542459),(1235,8929061886975671803965),(1236,8929070911221921120426),(1237,15503745190),(1238,19647110820264355939139598),(1239,16309330130),(1240,14508844000472858901004302),(1241,972895731307430035),(1242,2170465435547780508135207559380998),(1243,16242098279),(1244,842274297670262931),(1246,3481969),(1247,1914091971019407408),(1248,14631010397),(1249,129206173802669),(1250,19647110820272602746191886),(1251,716158662750707862),(1252,968361341596418201),(1253,2974017),(1254,1094481374696923290),(1255,824246703410593939),(1256,3121515),(1257,720663362091008147),(1258,1562782060006162458),(1259,102816753819802),(1260,1445688469694595098),(1261,19647258443769736931311642),(1262,2028448957264014187361744988487686),(1263,2028404384168011861222355525255174),(1265,102816283836477),(1266,19647258394225192691040270),(1267,120407194820704),(1268,19647258443765338347929626),(1270,96218677321870),(1271,13355929156954310008879),(1272,14698438810),(1273,7416487435123968778406),(1274,95667175825457),(1275,79169199677487),(1276,14020088508102268911676),(1277,1094495120404332698),(1278,13577366650333239574576),(1279,702630265642000443),(1280,8412710711340798935190),(1281,986406526565638286),(1282,824246703410585742),(1283,1035928531555958934),(1284,747805852612901954708832616486),(1285,1094477526070509718),(1286,1094477526070542490),(1287,1950091627960090650),(1288,14564376775),(1289,29319845722916825407553568),(1290,1099011914909311159),(1291,1094495120471548054),(1292,4612172457219889520669),(1293,1094498968963555482),(1294,120410617782426),(1295,10551929440923711389721),(1296,1094498968359362743),(1297,124807925784691),(1298,124806851977367),(1299,309519165813032273038830600224),(1300,1292566082363932698),(1301,1053963273782313164),(1302,11806479192865420607517),(1303,4169401060405654667278),(1304,13356005721448725102666),(1305,1094503917571113162),(1306,12986944727638752886807),(1307,3691638735738239548982752413351968),(1308,12765709907790410276893),(1309,1292586425275514912),(1310,29319698112917294823981070),(1311,10551803340134145040406),(1312,8412683687543608795336),(1313,12765709902292852490266),(1314,29319845736440270149648410),(1315,716156463458951310),(1317,1657386792527863856),(1318,986376289995956366),(1319,1585329197751697440),(1320,1657386792259428400),(1321,194069171617862),(1322,3579064711052293357600),(1323,29319698112917294823981078),(1324,1657386792527921249),(1325,1630397080600928354),(1326,12765561280206010277917),(1327,1932106369059225632),(1328,14161338519),(1329,240188176272891670370858786847),(1330,9039999095634050605222),(1331,309517654397557380915957006361),(1332,127008761110697),(1333,8486475169637500256450),(1334,950360688727310483),(1335,1589788262728417302),(1336,37782510927659966457446429),(1337,133605830877365),(1338,128108541313191),(1339,12987070839973862440989),(1340,114859759342597481028821024),(1341,106397794988025603334340622),(1342,8560329705974331408578),(1343,1288047087694594065),(1344,11584965138294637936671),(1345,100615985487958),(1346,133604757135541),(1347,12765561280205473407007),(1348,133604757119154),(1349,3579082725450802528270),(1350,29319845686892974311727121),(1351,436899746356125713),(1352,3579064711052024610830),(1353,6863017558368784269427),(1354,1418702609883824188),(1355,100065961238582),(1356,11806208971389683367961),(1357,133597307232307),(1358,15938423776683032313870),(1359,117269494144196338226946082),(1360,37781330205425513064038426),(1361,7708172377343631389729685710012442),(1362,1657386792527462417),(1363,4169297444625050714129),(1364,1094475876803010707),(1365,100062068351030),(1366,4612194984015260246045),(1367,4612122915974116933661),(1368,1878069771875614780),(1369,100953275899650754803933258),(1370,1094503917571096746),(1371,819708464737247286),(1372,4612208486017445355549),(1373,9664847919),(1374,7342218522535402225678),(1375,1558361476728324187),(1376,1292568831210225696),(1377,19647258430245742634549270),(1378,122407096840658888262115334),(1379,11806208973589042167833),(1380,129207784677578),(1381,8966135553747701907510),(1382,118761685827607),(1384,122105197422654854925770786),(1385,1558304301117038618),(1386,1094503917571219669),(1387,1878069771875745852),(1388,13577366650333239771216),(1389,4612203982417885093917),(1390,128651182694475),(1391,102816485294234),(1392,120960976511003),(1393,118761685434451),(1394,34155991687204313848217632),(1395,12765709898993713274909),(1396,819754099772031030),(1397,100957333674372041076719688),(1398,1932097572630626384),(1399,972895731106177177),(1400,1058449279075868826),(1401,2744641),(1402,55497337877413813025728291033219399746),(1403,11806353092076122865689),(1404,14020088509751939129436),(1405,118761684885575),(1406,981904030141407378),(1407,73148498570862451916177608),(1408,1558361475721682970),(1409,100066162270238),(1410,127008761372873),(1411,282280555164959807612756787240),(1412,120960977551507),(1413,1094504467595583690),(1414,1040450275608436886),(1415,70428452361209932601024662),(1416,12987070831177098764368),(1417,259998239548003133278107533346),(1418,37783211944482009621430304),(1419,1445708812874612768),(1421,11806479192865622065184),(1422,37782916796570231252451357),(1423,1044962122311000233),(1424,1630361895557619754),(1425,127008761364646),(1426,73450951463264434129682626),(1427,8929066404872709161106),(1428,29319845686869884500394006),(1429,873799495061864607),(1430,101167351947411),(1431,127558852821063),(1432,777500098112323837167787278395),(1434,1657393389933232205),(1435,29319845736440270149992480),(1436,13355969693751284949066),(1437,1094477526137757862),(1438,842273196547989558),(1439,1058470171877400746),(1440,8412710713539151020189),(1441,1058470171877269679),(1442,2150183021712667094620374800023562),(1443,8560329705972183711912),(1444,8929061901822569136274),(1445,1094478076094660755),(1446,133605830910133),(1447,127008023060630),(1448,1026940026482163906),(1449,1040428282691272873),(1450,846779546028318867),(1451,62870636657588969543966860),(1452,10551947455322220896270),(1453,968382783818088598),(1454,8006855301971831169081),(1455,1360178899908419598),(1456,972895730301157543),(1457,13020586135),(1458,69823878784448976383066262),(1459,103915862761628),(1460,8966135548799832473746),(1461,126458267320470),(1462,1035948325248090259),(1463,1094498968963571890),(1464,73450582456316567458594962),(1465,16616688737389691836617105506075492358),(1466,1040432681274695830),(1467,106664373141646),(1468,1040455772025569454),(1469,8043465016613079097377),(1470,18136064235226508149735462),(1471,968376734960574611),(1472,968361341260849176),(1473,69823878766432928203858114),(1474,6862837375892594237487),(1475,11031603344631304355874),(1476,96718234826095207838384153),(1477,128107534688406),(1478,1058470169796755610),(1479,986404327542382734),(1480,824246153319137366),(1481,163425616307353245215308726278),(1483,1099011912761532563),(1484,129207784546474),(1485,15435751488),(1486,15436791920),(1487,15436529728),(1488,15436529760),(1489,1657386792259026961),(1490,15436529776),(1491,79172421288017),(1492,279794095989311702883513843726),(1493,702630267789516861),(1494,126458199785502),(1496,15436791990),(1497,871575681013843624000693739608),(1498,837756402579406875),(1499,12987070831177165439005),(1500,160949132097932079029763121166),(1501,119861130215514),(1502,126454440845342),(1503,126456052301854),(1504,12214829159),(1505,15436529788),(1506,1504264404458881038),(1507,1945617167941189646),(1508,86865713946639),(1509,1099011912359174291),(1510,986391134678106271),(1511,873795096478564498),(1512,100615381467222),(1513,837768498281513018),(1514,7158183480145401471146),(1515,7158183480145401471149),(1516,37783101309053013345042446),(1517,968374535803035678),(1518,98967590600768),(1519,6899893027719043416128),(1520,102815008776256),(1521,986399381686542483),(1522,1094503917638443174),(1523,102816753819818),(1524,101716571013289),(1525,127008760971335),(1526,128657559011482),(1527,34155733486820580227538966),(1528,783713756672868496),(1529,842269349196808334),(1530,119857237205085),(1531,1585329197751664672),(1532,227054520451086),(1534,1504261105521393734),(1535,1504261105521393678),(1536,968361891486474387),(1537,1094501167717859475),(1538,788217355763310608),(1539,8634062633024984801434),(1540,8080642281020750913695),(1541,118209782210706),(1542,986391685037899935),(1543,7158183480144327598234),(1544,126456320155706),(1545,8633787863964255625246),(1546,65289927304997658451706002),(1547,133053122068510),(1548,1053925882802675799),(1549,126454441336862),(1550,1094503917571219657),(1551,1089954680358510679),(1552,127008760996006),(1553,8929061902373466046630),(1554,1035946675981058198),(1555,1508732266602610702),(1556,1058472916629209118),(1557,1058432781501906974),(1558,7932973746240756048014),(1559,7932942225441410891862),(1560,115459191160925),(1561,129758144315435),(1562,1288055334098952214),(1563,8966176093294126874824),(1564,1094475326778835008),(1565,851281496925184150),(1566,126458266828883),(1567,37783101309056312685330464),(1568,824246703410618515),(1569,1094475325906346131),(1570,1094475325906346048),(1571,702614872478982169),(1573,824246703410593945),(1574,8707921672960638042284),(1575,106664977424530),(1576,1094475876803190950),(1577,129207784276138),(1578,68915929865478614002499726),(1579,878302543322693718),(1580,981871590655615127),(1581,819742004003143831),(1582,1058442681200779430),(1583,846779546229465235),(1584,968375087236792473),(1585,124806650757288),(1586,8412557571359201657000),(1587,8412589094906856013991),(1589,1099011914909573335),(1590,1012654900665982928595003260938),(1591,990912328102273181),(1592,68915671624569631903293594),(1593,1094478076094898346),(1594,1932106369059192864),(1595,1058470169125691562),(1596,129207784317098),(1598,968375087236792467),(1599,1040432681274720431),(1600,69823878640316744065187990),(1601,117658348314654),(1602,66195846802871445708161179),(1603,1040418382992457758),(1604,8523364137141049614495),(1605,124806986391724),(1606,19647258430254539801411598),(1607,10551929462364255281166),(1608,8412589094906856038568),(1609,126456051949622),(1610,16242229430),(1611,828762948898177171),(1612,126458467868762),(1613,126456320385082),(1614,119853948862539),(1615,128658296430698),(1616,819754099772031091),(1617,96768768655403),(1618,963870386016215063),(1620,126454038192152),(1621,126458467663927),(1622,119858982183002),(1623,12214755424),(1624,98967590600800),(1625,6862891406993494630427),(1626,7896044219949998620695),(1627,1035926881885814886),(1628,8929251051358054056050),(1630,8966144560948835467414),(1631,1504242962169978911),(1632,73450914497694500866375827),(1633,1094498966815842487),(1634,8966176069101918019757),(1635,86867861430287),(1637,11806425149670160719904),(1638,11806208974138932191257),(1641,1099011912090706067),(1642,197919140020263),(1643,1771099121151472033814),(1644,16242098231),(1645,11806970107764993884208),(1647,972895731106341011),(1648,118761685672083),(1649,27808651491857247890653210),(1651,291302477584231965642934744574133545697329),(1652,122408351372412926619615298),(1654,7895994646814563770401),(1659,1094498968963342483)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576109,get4 s2576109 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576109 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x339c4fc85771249 0x221c676829906ae 0x24ac15c858110f2 0xa043f9829b0a0e) (w 0x7fc2a180a71082 0x13c200cc0191052 0x1a141cf40a7899a 0x2b842a641ff8bca)) (q (w 0xa6632a8717064a 0x176200cc0191105 0x78c610429b822e 0xd6e1448ba286af) (w 0xdee2cf87c30891 0x11264b689991545 0x29a275c6b7149d 0x1542ec40a78846))) (q (q (w 0x5c1d789dc89f3 0xfa4017845b00f2 0x58427784f10baa 0x1c2c0a2814302c6) (w 0x195430785eb125e 0x42c26d83230cb6 0x13345944017868a 0x236453f402f8236)) (q (w 0x1e614483610cca 0xd7c1f4ca5f0cd9 0x15b646c81628a07 0x1ffa2bac4cf14b9) (w 0xb9c19145778432 0xbb4190458d86be 0x16f6475865504ca 0x246417382e916f9)))) (q (q (q (w 0x16f619f85bd0cca 0x175214dc1130535 0x13c2f145cf899a 0x27c15d404f80a6) (w 0x15ec1d8853a8577 0x17fe11f82450afa 0x99a301cca50f31 0x46c224460f9206)) (q (w 0x14045914653899a 0x46c4af86528cd3 0x19de1e68a868ca7 0x126a342c37d0c45) (w 0xa8a346c6210d4e 0xc82151c33f0502 0x2143904691843a 0x293a353c3250642))) (q (q (w 0x242419146f9899a 0x199446c865511c2 0x2fda396c11b06c2 0xb6417d47c5891e) (w 0x15c48647f385aa 0x203e1618b068fff 0x27ba43dc8d90ffd 0x78461148ef879a)) (q (w 0x249628f82689213 0x87448886570649 0x9fc02682668caf 0xa963b382a492a7) (w 0x1d9e1a7835115d1 0x14c2478c8f109e5 0x92c1aa495d8726 0x9aa4ddc331066a))))) (q (q (q (q (w 0x2a481c1651206 0x75c13189dd84ea 0xa92131c279008e 0x29ba042c1af010a) (w 0xa9652284ef08ee 0xa9423784730d59 0x2644647840a854b 0x278636186b711ee)) (q (w 0x13cc2398471133d 0x197c1a6499f93c2 0x27862d887848cbf 0x27ae20d84190e71) (w 0x2b124f7c53f0a61 0x16e440e405380a6 0x29762dc87469493 0x8a452fc28d04e5))) (q (q (w 0x2a8e02b878e94df 0x2572567c0571751 0x30c3a04ae183ae 0x30d2061c46d194a) (w 0x78413a4b078182 0x7546484b19851e 0x2df64d788b49667 0x1cea5cac8b51971)) (q (w 0x1344f24ba9809a 0xa04525427f84fe 0x2ebe20c884c9497 0x22725fdc04d0e4d) (w 0x1afc5274c218b5e 0x1afc52c4c499496 0x10642164c69949e 0x32461e68a4298f7)))) (q (q (q (w 0x329e39e84cd0e5d 0x9a2326c64d0f55 0xbc633288eb05e2 0x32e63c1834b1195) (w 0x32ee3c1810d1125 0x3326527893111fd 0x333e39185b70e69 0x33464898b330669)) (q (w 0x2d6266ec4c709e1 0x4142b64ce591ee 0x46c152456d8cca 0x774613839a854b) (w 0x309e16183228737 0x339e0eb830305fd 0x194a675c26906c6 0x16dc4194ced867e))) (q (q (w 0x562f9801499df 0x15aa2f9c1e51675 0xf9e2e885d507ce 0x14b22b5c3470109) (w 0x32e2678c37506de 0x42679c35f11fe 0x10c0a94cf5801a 0xa9626682a499f3)) (q (w 0x33ee17482eb19ad 0x9aa178c2f11359 0x163267ec1ad0356 0x185446c89470cca) (w 0x33fe1e682268b1b 0x21c2ef86070241 0x4864b48886810f 0x177e0c9819b0e35)))))) (q (q (q (q (q (w 0x30aa303c0d10d15 0x12c24b4c5b70b66 0x220a496c4b3125a 0x1a3a615c81d0b72) (w 0x16e43ba4d01801e 0x1b1a682c76b1a07 0x16c445f4d07801a 0x1dd243fc9b710fe)) (q (w 0x3436049b793c2 0x231c266889093c3 0xd4c12b81529a13 0x342e2db884884af) (w 0x2a02686c17f0edd 0x252c2e84a81843a 0x34461248b329a1f 0x2ba400685b30d69))) (q (q (w 0x324e2d98c9295d3 0x1aca085c10b02c5 0x4345534ce599ca 0x341bd4d13879a) (w 0x24ec5ac4d159226 0x244c1bd4d17899e 0x20dc10e88c29a33 0x33966728a389a37)) (q (w 0x20da68ec0570f21 0x25a43c74b85970a 0x84c2ae82929a3f 0x348638589f88527) (w 0x348e3ae81991099 0x34960c481830e95 0x349e0c481990e81 0x3462654cca90e8d)))) (q (q (q (w 0x1f2a68cc00d18c6 0x316417e4d29801a 0x60c0bf873e9a57 0x1d040c687629a5b) (w 0x22c44f04d2d9a5a 0x34a64468d2893c3 0x33d2697c5af1091 0x93c58547338e66)) (q (w 0x136c3c14cf5956a 0x12544434d319196 0x16d44474d338ec2 0x16d4460487790ee) (w 0x1343974d35910e 0x2bf657e8a849a6f 0x34e63ae818d0f05 0x123269dc0950989))) (q (q (w 0x37c0dc4d3d8a56 0x35060828a569a7f 0x231a4c9c0571325 0x23c26a1c83b043a) (w 0x22f2478c0570832 0x351e4648d458b5e 0x2fe635b841b17f1 0x1e9a633c1d518cd)) (q (w 0x31d436d4d498832 0x12062408a109a97 0x259c4c8852304d1 0x2e8c291c6f30dce) (w 0x108c4fe4a118506 0x237e14188de9747 0x28fe51f88e10eed 0x14be0f2820d0a5d))))) (q (q (q (q (w 0x2202683c77d1a0d 0x220a6a6c8bb0b6a 0x224a6a7c75d092a 0x16d43ba4d5193f2) (w 0x12544144d538efe 0x157c58e48298e92 0x1cfc24a87749aab 0x35662d880189aaf)) (q (w 0x5ca6adc0e102e5 0x23526aec0e100ba 0x5a434548d584be 0x2e0606b8b809abf) (w 0x13ea1e2c5130789 0x16e412a44fb869e 0x30e17280c284ab 0x317a617c46d185d))) (q (q (w 0xae46604c5f812e 0x2f6e0708bda9983 0x2c4a61dc2d91875 0x14340f74b138a16) (w 0x5ee0bd8d1283df 0x5a355c9f10d55 0x6fc2ff401782fe 0xa760d7829c8bff)) (q (w 0x357a689c5010b31 0x3c62b4d5f812a 0x2e5e0078b9698af 0x345a538c19314e1) (w 0x106c2044d1782fe 0x358e06d81b49ac3 0x2cca0b3c167185d 0x170c5b5424f849e)))) (q (q (q (w 0x157c44f45c385fa 0x346c14187369acb 0x107447e4d67843a 0x35a612c8c5291fb) (w 0x2f526b5c2b3036d 0xf4a48dc22f1236 0x2c6b6c1e71356 0x35c626684ee9adf)) (q (w 0x2b326b9c1790ef1 0x72c4844acd8726 0x23f614188fc9213 0x11226bac43f0979) (w 0x123c5714d7789a6 0x18b400181de95c7 0xe0d785f10c92 0xc284850d0c5d))) (q (q (w 0x9ac11f82c503e2 0x8744888a81064a 0x18644a386d70c82 0x24da001c11b0c2a) (w 0x1ffa0d7c04d193a 0x1e72001c0570006 0xacc63e41f18ffe 0x14261148b32858b)) (q (w 0x314a317c2b718f9 0x37c4be4a81836a 0x3494693879292fb 0x65e0cb872698a7) (w 0x35e63dd819b1809 0x35ee41181990e91 0x258615a89611415 0x281a6bec19f139d))))))) (q (q (q (q (q (q (w 0x19b26bfc2b301be 0x6844b94d8198ea 0x291e02c8a469b07 0x3616180809f1691) (w 0x69a6c3c41917f9 0x4ac3dd4d8980b2 0x2f843c9817f0ede 0x84c19b89e49b17)) (q (w 0x363e19a83311b1b 0xccc19882b30369 0x181e06a86069b23 0x364e09881270d8d) (w 0x23fa31ec63d06c1 0x65c3a54d958bd2 0x2a40d180f8832f 0x3436686879281f3))) (q (q (w 0x25fe0998a8312fd 0x13ae258894109d5 0xcd2541c2b30669 0x6243b14d97836a) (w 0x1e8a686cd0d0326 0x210a6ccc8490312 0x1a2a6cdc84b0e06 0x362c0958d9d8312)) (q (w 0x36743dd4d9f9a1a 0x147428f89389b3b 0xee615b83b89273 0x312a37ec6fd17f9) (w 0x11746124da1833a 0x30f222ec44b070e 0x11745b54c3d8172 0x1c263848b6a88bb)))) (q (q (q (w 0x29b26d1c3c10749 0xf0407f4a6d813e 0x136c3b743c1877a 0x11b44bf4da590a2) (w 0x26c04e859e92ff 0x36a62328a6a9b4f 0x36ae0cd81990e31 0x362e6c581931b25)) (q (w 0x13826d6c1930d8d 0x6443934daf8f82 0x211a0c8c5df0ede 0x33b22efc7a10312) (w 0x37c65e4ced928e 0xd7c47983229b63 0x1a42479c66d0cb6 0x8242844db3852e))) (q (q (w 0x167a284c27504ee 0x2db26dac2b70886 0xdbc2424b6d81be 0x11f425e4db786e6) (w 0x23fc14089569b73 0x1bb622086ec92af 0x328a6ddc2810af5 0x84c2ed4ca384f2)) (q (w 0x30e06186028bb7 0x291a301c04d11f9 0x10ec51548fd81ae 0x3743ef4dbd8716) (w 0x2a060e28a809b7f 0x2a026e0c2890da9 0x94c0224a818372 0x2a92022c06f00e6))))) (q (q (q (q (w 0xd2c4fc40738512 0x233c6db8b8284a7 0x2e0e09886c0954b 0x2da26e1c34b1b81) (w 0x37161ba8373001e 0x2d26e3c1050645 0x2d607d810105b6 0xd72080c9a30015)) (q (w 0x2b4a16dc9a513b2 0x2b4c44b46fd8dfa 0x33bc40349d9918e 0x35466a8889099df) (w 0x37261e6821d126d 0x26644ec84b11aa1 0x7dc30f4dcb92da 0x29e411d850f0d3e))) (q (q (w 0x175422884331636 0x2ab4428469f86be 0x21343b788431096 0x226044869e955b) (w 0x3092258c11b0961 0x32ac4084dcd81c2 0x206c2db88ba9957 0x227c0c4884a9b9f)) (q (w 0x374e0c488429ba3 0x370237ec11b0df9 0x227c398833f174e 0x27e26e0c8451142) (w 0x1e7419f8a871296 0x2284444889f193a 0x1ac44794dd5908a 0x374c3cd4dd78172)))) (q (q (q (w 0x37466e887a49ba7 0x37664a0842b0961 0x1e4a6edc94115a5 0x5e63b7874b02f2) (w 0x338a6eec1810e7d 0xf346efc111068a 0x266456988429bc3 0x244432b863f067e)) (q (w 0x4946bc800b0dca 0x5cc0b78047020a 0x2e7a32bc17701ae 0x210a6f1cca90332) (w 0x106427a4b7b96f6 0x1da2078c0f1109a 0x1f7445784510aca 0x27e42e785d703ee))) (q (q (w 0x114619f8a79086a 0x21344fc855f063d 0xf3425680f108a2 0x2504361866f15a6) (w 0x1ae44b686b70e2e 0xcfc6a840f189de 0x2bb438944519086 0x224c386845089eb)) (q (w 0x2a661448a988e1b 0xcfc19280830d3d 0x212c08d88e10962 0x25b407887a50fb2) (w 0x19bc47b85ed1282 0x13bc36186b70d72 0x106427a89f88d3f 0x13d619f81890f4e)))))) (q (q (q (q (q (w 0x8a576c94309d9 0x13d442687930832 0x1c3434f8dd1079a 0x13d657082688047) (w 0x19de44986770f4d 0x25041e6831f15a5 0x25440b7431f8e2e 0x1a7e0bb8d7b01ae)) (q (w 0x237666680bf11b9 0x1382570c95f0891 0x12b26f2c385070e 0x874348854d1536) (w 0x1c5c4a08655079a 0x2fe65fc84f09537 0x1cc26f3c41b009a 0x36ae6d58755032a))) (q (q (w 0x1a9a6f4c1990f9d 0x37ae33784350bda 0x36ba6f6cdd31111 0x2c96592850107f6) (w 0x11ac2f6895f0b39 0x175c270871508be 0x257e263855d07f6 0x1994333865515c1)) (q (w 0x36be181843495c3 0x21ee005887b0cc9 0x2476191891d0869 0x12c26f7c0570015) (w 0x20424eac11b13aa 0xe4c5fe4df18b6e 0x10ac38584851322 0x37ce20c85ef13f2)))) (q (q (q (w 0x1c2a6fac6b9149d 0x2c4a6fbc9f91536 0x105437b4df98766 0xf3407884af08ae) (w 0x12bc6bc8b76895f 0x2284435859d0856 0xa5c16385630b42 0xc8c2eb85d513f2)) (q (w 0x8742f6870b0016 0x2b4c67186b31282 0xc8a163c581079a 0x17b46e583250112) (w 0x248c52786c30d72 0xb1c3724089949e 0x12be20a869c858f 0x250449784ad09e2))) (q (q (w 0x1da2671c6650cda 0x10d458d8a7903ee 0xf34078845719c6 0x175c2ea85630aca) (w 0x113c20884ae8ac7 0x24bc25684f1095f 0x158c38587131282 0x348a2b1c3cd01e2)) (q (w 0x22bc2b18177124e 0x249e23688a10fba 0x28c407084f716d1 0x1c2c2158717090e) (w 0xf3449389f90bde 0x249e6df831d0b02 0x2c39b8c0507fd 0x1d6a671c2810512))))) (q (q (q (q (w 0x338c31481990cae 0x249c461889f0832 0x36fc1638105023a 0x212c6f98844858f) (w 0x37e2163c2c7109a 0x27f4276806303f6 0xc7c20c86b70dce 0x213442588450abe)) (q (w 0xcfc1a083430f72 0xc7e28c82c703f7 0x158c2f680810645 0x624359861511c2) (w 0x1e9c33b811b19da 0x21342c087dd115e 0x2221a1c46d1be6 0x1e9408d818915c2))) (q (q (w 0x16043ec88c31096 0x18c1c988008113 0x1c5c4de8bfd0a8e 0x106438587111322) (w 0x18e1e689f90abe 0xd0e6ea83430111 0x138c59281fb063e 0xc7e263846d0a32)) (q (w 0x1c022a3c33f173d 0x343c5694563812e 0x2a0416346578abe 0x151c2718dbf098e) (w 0xb1e6f2831f1b9a 0x31821a1c46d0685 0xa1c6f54547862e 0x106452786290d86)))) (q (q (q (w 0x151c6298629050a 0x1e7c3ce89690832 0x165c4ea8d1f0f4e 0xfbc2ab85530426) (w 0x10ac22f84e107f6 0x1604263834314d6 0xd0e1638de5063e 0x1ace4fc894b15a5)) (q (w 0x10ac3fb8c3313a9 0x257c359808914d6 0x21343c988450236 0x131c2368343108e) (w 0x2261638de5063e 0x13841cb83dd0ded 0x1f0437e865708ae 0x131c37d884b0046))) (q (q (w 0x1064424883d0b02 0x1e4c08d8845109a 0x151c6928a4e8687 0x2b244a085970d6e) (w 0x29ac21587f70962 0x21142db88090686 0x211c42687931092 0xb1c044833f0682)) (q (w 0x131c236831f1bca 0xb1e4a386528113 0x304c3d3431f8c2a 0x374c6df87ca8683) (w 0x1144389892f149e 0x224c2638889164a 0x30cc35343438112 0x10d42288287050a)))))))) (q (q (q (q (q (q (q (w 0x19bc2f6896d1636 0x13c436186b90b6e 0x210c19f88931116 0x2dec06b8c24872f) (w 0x13841fd83971ba6 0x131c535845f0fee 0xd0c447888d0b02 0x224c44484191bca)) (q (w 0x15bc54340898112 0x36fc4a743438312 0x231c1e683430f56 0x131c4528b250832) (w 0x2244658851112e 0x23046e68bc0872f 0x194c53187aa8ca7 0x229453584190856))) (q (q (w 0x214444b84c71bca 0x2261cb80891196 0x37521cbc17d1bb9 0x359445040238046) (w 0x22846fb889e8ca7 0x2a6c6908d228def 0x18a2380c58101e2 0x106442582810332)) (q (w 0x1bdc38088c30eb6 0x1c3444446f783f6 0x67c02c87d68e03 0x22846e0889f0d66) (w 0x3c40318d228e1b 0x212c1848af68e23 0x106427686c30cde 0x1c3438888c30eb6)))) (q (q (q (w 0x2c2e48c8900c2 0x8c38081fb0dee 0x11b428c8b25094a 0x138c2478581098e) (w 0x251434841fb8112 0x166c2158297095a 0x1c2c2ea85a10b32 0x227c19f83cd1536)) (q (w 0x1c340054691908a 0x1a464228691067e 0x1bde6f18db51815 0x36d4595814719c5) (w 0x284c6e788c30b92 0x131c19f86f701e2 0x1bec252848f0b02 0x378c0238d5a8def))) (q (q (w 0xf340788a2f02ee 0x1a4437b884b109a 0x7ec37d84e30b02 0x131c044848f094a) (w 0x22424784c70e02 0x1604263846d0046 0x313a011c089091e 0x16dc03080f199a6)) (q (w 0x1a4644e85c90b7e 0x1a9a37bcc411815 0x90c619832105ce 0x25b421a85d703ee) (w 0x1ae4287866f0bda 0x13bc5098b150d86 0x1bdc6f14701867e 0x123c263870102ee))))) (q (q (q (q (w 0x16fc078470d894a 0x51c0b940f18b92 0x302a0a3c0e1122e 0x20240708b6b0886) (w 0x1a4438688490b6e 0x7ec01184e30b02 0x119427083fb07de 0x18bc54046918112)) (q (w 0x2b8440984350606 0xcfc08d818111ba 0x2224422879d0eaa 0x1c02386c4a5098e) (w 0x131c24783ef07f6 0x238461e84b08e03 0x250438088430f26 0x13bc36186b711ee))) (q (q (w 0x8c348870d18a6 0x160426381fb094a 0x22423284e1091e 0x7ee2af88ee8047) (w 0x224a2fac5f50d9d 0x19dc46146918832 0x1c061e68a308cef 0x10ca0f8c1f11111)) (q (w 0x1a8418480f308a6 0x12342f288210172 0x11c1c9801b122e 0x10ac4658a2f11ae) (w 0x46c08e84ad0f56 0x27641e68105023e 0x1f942c0846d118e 0x1b0c302889710e6)))) (q (q (q (w 0x13bc35b89411322 0x123c25287610332 0x3c4410401b898e 0x6c59288c10b6e) (w 0x8c04488a510a2 0x7342898b468037 0x14e452740238a22 0x1de40be879c8113)) (q (w 0x167a078cd0d108a 0x4762438b69012e 0x47e05480d301f5 0x65e6d581971089) (w 0x2a229c9051099 0x106469145399342 0x1662386c4ef09da 0x1c4637d8dcf157e))) (q (q (w 0xe0e1c0838309c1 0x62c3b1401b8036 0x5e60bc83970e82 0x20721cbc41d1b85) (w 0x332a3ebc75d0612 0x8a448947d9927a 0x106c54647f7855e 0x23be66f8c149003)) (q (w 0x2b4c0198049010d 0x26444a08409095a 0xf3420d84f10d6e 0xccc3fb83308067) (w 0x21e48a870e8093 0x12b420484af09dd 0x23644cc86970d6e 0x2af2257c6150c32)))))) (q (q (q (q (q (w 0x1fde243848b0856 0x31cc339812b0369 0x249e09389c8920b 0x1b6635786d90e01) (w 0x273449ec12b0371 0x252e20c88c2928b 0x1b9c527835913f9 0x106436d8717125e)) (q (w 0xe46ed86e686b3 0x18ec35d822313fa 0x28c42a584fd0d96 0x10641a4834706b2) (w 0x20b41e680630abe 0x20bc41d8823106e 0x97c28c87b5106a 0x1b2e6df81b88447))) (q (q (w 0x228438089d113f1 0x5924afc8a5113e 0x6e40238077095e 0x200439c828f04ea) (w 0x11b404488af0f4e 0x14242e640898b02 0x5942e780470b42 0x1b0c35c88f712da)) (q (w 0x231c3d288c3149e 0x2262888089079a 0x314c18d80270205 0x318c4af8089030e) (w 0xcdc0a78351029a 0x2e44a2852b0a4a 0x131c0ae8487090a 0x6e2044c6cb09ee)))) (q (q (q (w 0x88c04481038886 0x6e2044c4c70b02 0x2242df859d0572 0x131c2c082230206) (w 0x40e0f189ee8113 0x245409581b5065d 0xd5c668414f939a 0xe340a7814906a2)) (q (w 0x2243e08b4d09c2 0x6c2c084c70446 0xf344a5408989c6 0x2292111c40d0816) (w 0x129425544af8ca6 0x27f462486e71af6 0xf3414084190abe 0x208c41b882d0016))) (q (q (w 0x27e2255c8351076 0x53c25546538fb2 0x52404346cb898e 0x1b2e26384ab0d96) (w 0x1d5414080571771 0x204c4508b5d0f3a 0x2fc61a47c1908a 0x20743d3875d0fb3)) (q (w 0x1d540c087c09003 0x1b2a3e0c8450f3a 0x226271801b0112 0x1c5c13884f714b5) (w 0x1c2c13c81e306ae 0xd446a886d51a52 0x157c0a78337069e 0x1b2e44984191122))))) (q (q (q (q (w 0x31246e9892716f5 0x157c44486cb0fea 0x20ac42188911126 0x6c2638089112e) (w 0x16dc403408989c6 0x1a7c0198c048d97 0x504263815b028e 0x1c02019c8250f6a)) (q (w 0x264438b88d70a42 0x1e440c48a4f0d6e 0x12ac3658db50066 0x20d41e684c71046) (w 0x20cc416883b106e 0x2dfc6cb40338df6 0x49c0a7814d122a 0x1c2c2ed8332828f))) (q (q (w 0xf3432b85d1020a 0x1adc5d944ab8abe 0x1c4423f89411742 0x148624786fb0b32) (w 0x84c3f880e316d5 0x1c5c2f7854b0856 0x12ac082870b066e 0x14842d086570ba2)) (q (w 0x2f0c1e68ba50abe 0x3662255c4a51b9e 0x2ff42bc84f10a3a 0x10644de86970d6e) (w 0x2e9435789410abe 0x2e846e783cd095a 0x12ac5358bc30856 0x6c0198de5028e)))) (q (q (q (w 0x51e26384e30112 0xad448281491b2d 0x36d46618c4e8293 0x138c01981470df6) (w 0x522019c0890036 0x223c2718df11b6a 0x1bec00d80331056 0xcdc5ea40338112)) (q (w 0x2612044c35f04f2 0x36a20a3c3fb07de 0x6c677414988be 0x12ae0c28a7e8037) (w 0x6e0198b250035 0x5d40da814d18bd 0x15620a6c12702e2 0x148609387f10372))) (q (q (w 0x15660bb8a4f1741 0x24bc2ac8b7f0369 0x53402382670c86 0x131c14085210426) (w 0x5365d28b9f0016 0x3322290c05712f1 0x6d22acc1990612 0x293a2bcca6b0886)) (q (w 0xa046938d1f0a42 0x5345d28b9f0f82 0x2c2638579094a 0x6c0a385570426) (w 0x13841f783fb09c6 0x37940198b250292 0xa0468e82668037 0x138e69f8bd0829b))))))) (q (q (q (q (q (q (w 0x138a290c46d0f1a 0x17242df8cd308da 0xfec2a9801b0a42 0x2c940a484e107de) (w 0x26b200dcde50066 0x1e3a019c04b0512 0x2241b1414980c2 0x1e0c0c988a08113)) (q (w 0x204c0c4878e87df 0x5bc6c4817487f7 0x6e1c1801a89c3 0xe0e18080df0369) (w 0xc04181829713b5 0x2a271c1e716ea 0x30c3c7452184e6 0x134c6ef40c3994a))) (q (q (w 0xe542d58d148aaf 0x1dfc1a288328af3 0x5844708cb28bb7 0x1a7e02581648bdf) (w 0x15fc2be82451625 0xa0417888fe8d97 0xbc602b828119f6 0x13e236ac34b0ba9)) (q (w 0x5942f08109020e 0x41e175830502c2 0xcc084cacd0815 0x1e140d1873b0096) (w 0x264449784f109b6 0x336425286650cda 0x10644668177109e 0x1cea27cc8c91146)))) (q (q (q (w 0x28b414487850346 0x5dc42784f906c6 0x41a27cc8cd1192 0x41e18384db1276) (w 0x1a5c35b85f10029 0x186446c83490bee 0x12c144869f1242 0x13c41428954802b)) (q (w 0x1e141a584db020e 0xc1c00a873b0346 0x22cc27c82eb060a 0x213c07387e110de) (w 0x228c20c88cd02ee 0xd2c49a40159192 0x6740d087850e76 0x233420c80150f52))) (q (q (w 0x213c0bb88a31192 0xd2c4938784802b 0x41e58d83611072 0x135427cc3b30d11) (w 0x13c427980a70ace 0x24bc1ad89fd0afa 0x19ac3368991137a 0x22cc14481070cca)) (q (w 0x122c1c9884f10de 0x106466c84a501ae 0x135426684f88e23 0x15f427884f30ace) (w 0x26f449789fd0afe 0x1994335866d1322 0x213c43788b3020e 0x129406b848b0726))))) (q (q (q (q (w 0x2a083c41919b2 0x41c14084f9948e 0x35c42787110e76 0x41e45188c919b2) (w 0x20e40238a6f0e75 0xd8c21a840b0512 0x1b0c35b866f1322 0x225422086b48e23)) (q (w 0x2ba438884f1099a 0xe4c45a83030636 0x2324178800b0832 0x41c60b884f19b2) (w 0x24c35a410785ca 0x122c00a810701fa 0x41e66c84a5090e 0xc6407e80ab0d69))) (q (q (w 0x5466c84a5020e 0x41e26688948157 0x1c4602582891241 0x336405580d30d69) (w 0x1ad2055c8cd1146 0x2bbc3e0c16f013a 0x5466c84a501ae 0x305c0c488a2802b)) (q (w 0xb9442780ab002a 0x125c24c867c802b 0x293c42f83e10157 0x1adc2048ccd09e6) (w 0x236414386970cca 0x2fc0b289ad0c32 0x2aa1f0c3090832 0x13cc527885f07ca)))) (q (q (q (w 0x106433286b7199a 0x29bc1608ae887cb 0xbcc14e8839010a 0xf9446c864f02c2) (w 0xa1c131827503c6 0x325445a8279050a 0xcc39d82f10016 0x14402380bf0612)) (q (w 0x213c62983e100aa 0x1d7c45188c9119a 0x22cc43787e1002a 0x2aa019c2e5182e) (w 0x23144c288390596 0x15f44fe855d07c6 0xf1c3f0886f1166 0x24bc0b084f30de6))) (q (q (w 0x1994336866f11b2 0x15ac179429d86c6 0x1944666843502c2 0xcc34d866f11ee) (w 0x2fc202829d04c6 0xbc400583090832 0x314c1f0805500a2 0x228c46488cd109e)) (q (w 0x21bc3f080150ebe 0xce1728c171166 0xd1c131808505e5 0x333421a836302c2) (w 0x2fc33788f70ca2 0x135c57a40858612 0x13cc52784970932 0xcc042869b0d86)))))) (q (q (q (q (q (w 0x10641f0805100aa 0x2324466884f18a6 0x21bc4598c171146 0x16e42db82e50fc2) (w 0x130a019c0150ebe 0x1a040948aeb078e 0x13343108785112a 0x126426384db09ae)) (q (w 0x1b0c2798a4f092e 0x16e42db886f1166 0x106401980150ebe 0x49c1ff873a810b) (w 0xd8c41c87850512 0x1d7c1848435145a 0x213c131c033002a 0x11c042866f053b))) (q (q (w 0x22540cf8a4c810b 0xbce26d84cd0f0a 0x21645180851199 0x19bc023829d1199) (w 0x1ad2042c0850d36 0x67c4d3429d931e 0x164139829d1812 0xd8c005873b04f2)) (q (w 0x33645c4835f1532 0x1d7c42783090066 0x26435a429d802a 0x123c1c9848b090a) (w 0x19b449784f319b2 0xa7433289910816 0x228a14ec8a3010a 0x13240f743e18832)))) (q (q (q (w 0x293c1d583cd048e 0x10242be8065014e 0x26f42fb892f0816 0x19ac3368ae51322) (w 0xc2454c82890cca 0x19bc02c826287cb 0x293c66486c30016 0xf9439d88cd099a)) (q (w 0xc2414e88951146 0x543af886f109e 0x216042803307c2 0x21442781991145) (w 0x5646480150ebe 0xc0c042c3d30015 0xc3a131cccb06be 0xd8c12281f30592))) (q (q (w 0x19942bd826906c2 0x186446c89bd0c82 0x8ac283429d8502 0xc3e14682711646) (w 0xc3c5ca831507a5 0x5440f81e710e2 0x2b940ca875e861f 0x5440f8303062e)) (q (w 0x2ea432243e18512 0xbfc5ba81d71006 0x5440f828907c2 0x9a21f0c5ad0e76) (w 0x75c0f388031752 0x102a1f2c015103e 0xf945d483ff92ba 0x26444de835b0a6a))))) (q (q (q (q (w 0x16b4332866b11d6 0x18f21adc73b0512 0x79c6ae440583ae 0x4240b2456b8b2a) (w 0x16b646c89910b2b 0x26ca2fbc2a918f9 0xa04427464f81be 0x21c402b80848ca3)) (q (w 0x1a0643f8015103e 0x1fc64518189109d 0xf4a042cccb0109 0x5440f831710e2) (w 0xb2420f86ca8feb 0xa7447f81f5000e 0x1fd440186511362 0x23644de8665010a))) (q (q (w 0x22cc43881650c32 0x1fc418b88c90fc2 0x5440f88a3109e 0x124c2da87a90d02) (w 0x11cc4518491092a 0x307c18b846d10fe 0x15f2042c015103e 0x1adc37384f107d6)) (q (w 0x1fc066429d883e 0x5941348163003a 0xa7446c88eb00ae 0x1a94354860106fa) (w 0x21bc45980e70936 0x544278189010a 0x1ea2066c8a30f52 0x217c466437d80ae)))) (q (q (q (w 0x23fc665867d061a 0x21bc4598665053a 0xa76451884f0fc2 0x19ac66a841f137d) (w 0x17641b186cd0f8e 0x2ec05e80eb0072 0x594134816304ce 0xa7446c88eb06fa)) (q (w 0x21bc45980cd0ebe 0x1ea442781890fc2 0x15c20540cd9146 0x104426584f086fb) (w 0x33606688c887d7 0xbf424382d708c1 0x24bc47942d78b9a 0x21fc06f86b488c3))) (q (q (w 0x21c400a881f07a6 0x18064ce8bc48937 0xb1417e82a90b85 0x21fc24d82ff0366) (w 0x21c400a881f07a6 0x170e06d86b48937 0x207c24d8313061d 0x1502187c87f002a)) (q (w 0x2ec2f245419716 0x299c4be81068d03 0x231448f855f10fe 0x8ac41c86b50a0e) (w 0xc0c42788a30452 0x1d7c18a8313172a 0x172400a881f062e 0x2334464849b0b8e))))))))) (q (q (q (q (q (q (q (q (w 0x1394187873a820f 0x1d7c0cc8885183e 0x5440f849b062e 0xc3e464884f1146) (w 0x2254187897d0d69 0x10d4336892f0df2 0x1d7c0cc83031072 0x228c00a881f062e)) (q (w 0x232424d85c9109e 0x4bc638430f919a 0x1a9453b87848d4b 0x19b449786f9112a) (w 0x2334083830f0112 0xc5c3af81991192 0x22d424d8303062a 0x207c42788a310e2))) (q (q (w 0x8244844089802a 0xc3e20c87ea820f 0x232224dc60f02c9 0x3543af460f8ca2) (w 0x207c0c481990f52 0x1aa642788a3002a 0x5440f85c30f51 0x56c04288f08b87)) (q (w 0x200c05c86a90b86 0x992366c8a30112 0x1b3446447f183e6 0x125c06646cd910a) (w 0x22440188a30932 0x1a1624b8684819b 0x22440188f11191 0x1aa445185c30172)))) (q (q (q (w 0x1aa430780cc8d53 0x207c36680d90ebe 0x200c2e1815b002a 0x7cc5b945c38112) (w 0x99c03f8039003a 0x259c0b2816304d2 0x1792307c2c911ee 0x99c03f801d0072)) (q (w 0x23ac61a816304d2 0x1a6a00ec05711b2 0xdf41b183610c1e 0x122c2d683930cca) (w 0x213c3f0886f1166 0x214442848f0b86 0x1ea4044880300ae 0x49c0cf816e810b))) (q (q (w 0x87458d88d28b5b 0x20e436f83790d53 0x32042fd8b13054e 0xc0c16481fd048a) (w 0x19bc4b3836306c2 0x139446f86470d86 0x207c3f088b3116a 0x170c42788a3002a)) (q (w 0x22440188c90ca2 0xf403446cd8a32 0x1b2c10983b704ba 0xb240fe8337054e) (w 0x17e44de836306c2 0x1af42ae866f12ce 0x139446f86470d86 0x1b2a01ec2390846))))) (q (q (q (q (w 0xecc0fe88eb0dce 0x1f8417f83e107ca 0x14642e18015103e 0xd841b182c90606) (w 0x228c39d842306b6 0x22440188c90ca2 0xf43664069909e 0x22cc39d829100d2)) (q (w 0x213c45180150fc2 0x22440188c90ca2 0x157c466403d8a32 0x200c328831d1412) (w 0x1aa441c878b0112 0x179c1bc86330dc6 0x91415386cb0bc2 0x15f418182c903fa))) (q (q (w 0x259c4de836306c2 0x13cc36186bd0cde 0x207c3f088b3100a 0x170c42788a3002a) (w 0x22440188c90ca2 0x9760fe8b1280d3 0x1a2148c7f1054d 0x146446488a30832)) (q (w 0x31241f18aea80d3 0x1a1414e84d91322 0x1e143af8499092e 0x19fc3e0819f0342) (w 0x22cc2368623090e 0x14642e1884f10de 0x1944042848f007a 0x106403480891006)))) (q (q (q (w 0xa7600a88c91146 0x307c18b81a11655 0x1064042829d110a 0x228c00a881f10e2) (w 0x22440188c90ca2 0xd8201ec069007a 0x1a633783630c1e 0x2ec079807b02c1)) (q (w 0x19bc4b38cea80f7 0xefc53a82fe810b 0xc5c14ec48b05ae 0xbcc0f742a7894a) (w 0x2ea43d48545092e 0xdf452584f3008e 0x24bc4e2826511ae 0x8e44758991137a))) (q (q (w 0x19ac33685370a3e 0x33245728b950cca 0xc0c189831511fe 0x21bc2458393053a) (w 0x22fc4018651109e 0x1d7c46488a30832 0x170c01e887f054e 0xa7600a881f0112)) (q (w 0x15c03486c309e5 0x21bc45987a9019a 0x200c328884f0fc2 0x1d7c46488a30832) (w 0x170c01e887f054e 0x33600a881f0112 0x5cc0cf8167134d 0xd840238ba9122e)))))) (q (q (q (q (q (w 0x13cc361866f010a 0x1064066829d091e 0x2324328803d10fe 0x213c4518015103e) (w 0xf62e180891006 0x1e146d081250d69 0x6640c987a90ebe 0x228c427803d0312)) (q (w 0xd7200ac015103e 0x178c0e183050672 0x7640ed82150436 0x19bc4b3826904ce) (w 0x3ec1e18074807b 0x33611789ec8113 0x1f4a07dc30906bd 0x1064548416780ae))) (q (q (w 0x76e1a58cca83b3 0x12b210ac4b71591 0x25419a421b899a 0x2645f6429d8566) (w 0x1a4c20542a7826e 0xd6e36c8a3885e7 0xbfc17e82b30365 0xde62e0859c86bb)) (q (w 0xbf21dfc4cd1089 0x106c5fc43c3862a 0xf8e0f3853287c3 0x1c021f2c0dd0f75) (w 0x36dc42a44b78bba 0x111e57f844689b3 0x42272ccf114f9 0x1f6c486451f801e)))) (q (q (q (w 0x17bc41545378236 0x60446e45c3947e 0x183e1408ae48bdf 0x297a319c12b06f5) (w 0x60450f46518456 0x1a1623b81608cff 0x95612a859919b1 0x1334349c3cd151d)) (q (w 0x1ad605481528d53 0x1b2e44085b91035 0x259c1b182e904c9 0x11c1ff46cd8cde) (w 0x78c5a98277041a 0xaf604f82bc87ff 0x12ca36cc42309e1 0xa245d146df899e))) (q (q (w 0x8ce119832e8dc7 0x9a41358d671709 0x1244249867c8e77 0x1e2e24a84f28ebf) (w 0x7b236fc1110dbd 0x277a3d4c27713da 0x7e4009823f059e 0x3d41b1807b01e6)) (q (w 0x4e4260401382ca 0x3ce0be870480f7 0x3d60f38c731a8d 0x31944f082d905f9) (w 0x23d20fcc1e11162 0x199446c8163008e 0x5f417e8303145a 0x4141948b830f4e))))) (q (q (q (q (w 0xd443c1884d1196 0x28346a3423f83f2 0x79c0fc824b047e 0x8fe09586c083f3) (w 0x3d60fc822901e9 0x3d44f0831306b9 0x278207ac1e110da 0xb641388be904a2)) (q (w 0xc0415986c083f3 0x4c1af40f581ea 0xb3e19b8ac08027 0xca6189831513c1) (w 0xca411481f9065d 0x7e607a82f705ea 0x79c53086fb1441 0x1b0217ac22f1676))) (q (q (w 0x7e407a82f5053a 0xbde06f86c083f3 0xbdc1aec5b11105 0x3d60fc88c901ea) (w 0x9920fccd251089 0x16bc00a42658502 0x1f0621584b48e0b 0x293a3f0c5e91495)) (q (w 0x1c7c5f647f18d86 0x1f84665471f826e 0x10a60d184288fc3 0x2d0a3fac213126d) (w 0x8bc1478b530a0a 0x207e09581509007 0x20e613c828113b9 0x1c42437cbc51149)))) (q (q (q (w 0x26ac6804711830a 0x6dc15a82f90e0a 0x107450848718566 0x22740c187589103) (w 0x6040fc47598f46 0x7e662987550f3a 0x52442c28113f9 0x16c442048958b62)) (q (w 0x22ce6a788a09147 0xd8245ac34b0ca5 0x214245fc84d1972 0x1e72462c8cb0502) (w 0x267465f48c98c9a 0x15c3d148cd986a 0x23765d5884491a7 0x22822efc5df1135))) (q (q (w 0x155247ac9eb174e 0xaac1884935845e 0x24de1e687d08623 0x2364086868515cd) (w 0x2441a046859282 0x199c4b685d70d0a 0x24626988950cca 0x1db433982b51a55)) (q (w 0x332c1818b1b066e 0x25163c18cf30502 0xb041098ad10809 0x283402783370fe6) (w 0x45415a86731376 0x287c2e18165020a 0x3044a2866511b2 0x1d943b8877b0ec6))))))) (q (q (q (q (q (q (w 0x5e43b5873f0ede 0x13e25388950b72 0x1e4c3d1834b0121 0x2462da86650d0a) (w 0x25943cb82630f4d 0x98c3d8440588da 0x1bd430f87bf0fba 0x91c22d850f0b4e)) (q (w 0x50c36a8a790bae 0x1a14305870b028a 0x16c42dc8405021a 0xd2c1b081f709a6) (w 0x116c3b44405945a 0x1b5453c85d7048e 0x182c38581450286 0x1e8c453810d0d0a))) (q (q (w 0xd840fb84050faa 0x16d42d8834b145a 0x155c411410d89a6 0x140410983c7142a) (w 0x21320a1c98b1616 0x50c42581458abe 0x175c2ea855d0b42 0x2be4426414389a6)) (q (w 0x167428085a11096 0x19cc09d809d1b4e 0xcdc1a28823056a 0x2124342870b0286) (w 0x24408688090f26 0x22542dc814109a6 0x2112048c4a70b6a 0x4fc0ac410d8d52)))) (q (q (q (w 0xe54231843d08be 0x14da09dc5011a26 0xf1c3c9842b1792 0x58423b84b4827f) (w 0x196c2f581438d62 0x4fc2cf8297064e 0x8b400588230236 0x29cc68a813f8456)) (q (w 0x140410983c714d2 0x514425898b1616 0x129c44a846d0aba 0x1e4c42385b91012) (w 0x4fa0a2c5b51092 0x33d41e387930426 0x29a4423846d1a2a 0x16e4404850114e6))) (q (q (w 0x22542da8849094e 0xe4c0b3800a827f 0xe4429e88e7123e 0x4ec41185a90236) (w 0x2e6412d8259198a 0x33d41e3813f0aaa 0x14045348a731a2a 0x2024253889508da)) (q (w 0x1e4c41f88470b72 0x50a09dc5b51092 0x152c36e86db11ee 0x16c42da8002827f) (w 0xf3409f41438b72 0x202442589a30426 0x4fe2da88490b72 0x366c1e684750819))))) (q (q (q (q (w 0x185430c89990d2e 0x1fb409f804702c6 0x212c253811b0286 0x2f7c1a88c72827f) (w 0x2cec18a83131a32 0x17ca0a1c84703ce 0xd3c5ee4159862a 0xd4448241678466)) (q (w 0xad40a1815902ce 0x51409d813f1046 0x202441f87931092 0x22542dc846d0ede) (w 0x4ee04884a70b6a 0xdea09fc2131641 0xd44339812b0372 0x225415a84a708da))) (q (q (w 0x51662c896a8287 0x199417e88d90599 0x2c0278945062e 0x1d8c4dd8105028a) (w 0x4ec04884a70286 0x13e44a82b5039e 0x331433986fb0c65 0xad42368d5306a2)) (q (w 0x244253804f112a 0x50e146800a809f 0x2a0a2c4cd0fe1 0x584082804917de) (w 0x225440e814511ee 0xd443c781d10392 0x204c26680910ed6 0x1a20b3c5b9009e)))) (q (q (q (w 0x29e42f0800b04fa 0x19bc4b685d90092 0x1ae401d810502be 0x28d459b8a450d86) (w 0x31423980c908ee 0x4ec40984cd02ce 0x8e40e881c9112a 0x20543d8880b0f1e)) (q (w 0x16e4027876b06a2 0xec412e404f8122 0x157c44280c98af6 0x18dc0ef8001044e) (w 0x7cc2f885fb0c5a 0x332c24d89b1068e 0x18644de828111fe 0x59e0b288d90cca))) (q (q (w 0x594647847303b1 0x16e4409814511ee 0x1c020a2c5b9103a 0x1e3a0f9c0690dba) (w 0x1c8a0a2c5b9028a 0x9d414782478096 0x11b45d8804703c6 0x53a12dcdef0b72)) (q (w 0x20340a2825b0ece 0x22542dc878f0ed6 0x96e6458b3a828b 0x15e21cac6fb03ce) (w 0x1f0c28b80990786 0xad450a8a2106f6 0x265c49e8d528763 0xad423683950a02)))))) (q (q (q (q (q (w 0x14044694395912a 0x1e0a202c8950b6a 0x18f45998281069e 0x84c19b81d703ca) (w 0x225415a870e887b 0x2a1423f85cc88b7 0x346416c82e11876 0xcac12d81e50a4e)) (q (w 0x101411986fb08b6 0xad423683950016 0x2512119c511112a 0x79c46c800b0cca) (w 0x2e46a9876302ca 0xad423682fd127a 0xec41198c8b112a 0xec412d846d112a))) (q (q (w 0x2cca1cac46d112a 0x1e8a202c20313ae 0x2e40058903087a 0x75c20282fd05ea) (w 0x19cc506821304b6 0xec42888233072a 0x11b40278145056a 0x24425385b5112a)) (q (w 0x334c57e404f8276 0x149c63185ab0b9a 0x14c2048cc8b03ca 0x17320a2c53f0902) (w 0x14fc17f814514ca 0x322c4188c511a32 0x34740b341458122 0x16e440383d30016)))) (q (q (q (w 0x1e4441385b51066 0x2e411c882f0f6a 0x34740344233906e 0x96e140857b0de6) (w 0x16e4403823305fd 0x4c01a85488467 0x23dc302871702ca 0x13bc36186b70cde)) (q (w 0x20943da84cd1052 0x157c4168749105e 0x8cc18b8cb50606 0x129c2dc8807028a) (w 0x13dc44a8501106a 0x13c2da88330f22 0x13c41b846d0276 0x1e4468e81f28027))) (q (q (w 0xa0441788250f6a 0x2254280883509ee 0x20dc00585b51066 0x201c09d801303ce) (w 0x13c2da88330b72 0x1b0c37c882c8027 0x1ed43c88d1d00d2 0x2c140882f104a)) (q (w 0x16d44198837123e 0x1e4201ac5b9100e 0x20bc41287b504b6 0x32fc1e38cf4828b) (w 0x157c34d8479106a 0x34740a2806902ce 0x8e4374800b0502 0xd429a853f17a6))))) (q (q (q (q (w 0x20bc009883714e6 0x20cc3c887b5104a 0x16e4236804f100e 0x4e09d85b5112a) (w 0x1e8c2da82a51139 0x16d443b88c10b6a 0x12c42c485ce806b 0x251c4cc896d0646)) (q (w 0x1334486811b0c2a 0x4ee43882fe809f 0x51614e824b18bd 0x92c2028c6312e9) (w 0xb6410182b5141a 0x6e41b98a2082cf 0x31cc62f81f3836a 0xc040b386728467))) (q (q (w 0xbea0b3c2b505fa 0x6840b7413b8276 0x1454127423981ae 0x111421f80e4849f) (w 0x10fc69e86fa81cb 0x16cc019425b96de 0xe560928d7c8067 0x37821d8cdb716c1)) (q (w 0x36dc53543d389a6 0x7560ea8c54887b 0x220222dc1ad1689 0x8bc139445f809a) (w 0x11d606f870888c7 0x271a031c4cd00c5 0x360447f44778252 0x143e300816488ff)))) (q (q (q (w 0x149e65e81330371 0x355229bc1110ef1 0xd460845578832 0x15ee2b1859c8af3) (w 0x20b22c4c49514a9 0x37c0e245a79af6 0x34b46b987548be3 0xcfc18f890e8be7)) (q (w 0x17ee2b883d6863f 0x18063a980bf1021 0x2d4a12bc25702a9 0x2a302cb1f041a) (w 0x18a4397460b94de 0x18b639287270e7a 0x167a319c11b0e05 0x1b1231bc4430572))) (q (q (w 0x2b7444b46858402 0x1b16465886f0d53 0x10d237ac21d1641 0x27ac316470385d6) (w 0xcfc2f7462d8e62 0x1e9c144871c8e13 0x34c07c47698f26 0x47e474811e81f3)) (q (w 0x21123dfc0570f4d 0x34c05047098e12 0x1db41a5883a8f87 0x93c2ad47f1934a) (w 0x11c5e2424f8aa6 0x20a6140800a8fe7 0x1de4422818f0e61 0x8542cc418f8322)))))))) (q (q (q (q (q (q (q (w 0x85620c88368323 0x2d8c04a81b90b3d 0x21be21f84870982 0x1a0a440c39b1179) (w 0x234e27784f3082a 0x175c53c82430bc1 0x90e1b0835f03ee 0x25b436b8b390ba5)) (q (w 0x21bc1ea8b50920b 0xc8c14b8b6f0df6 0x22a46ba84c1020a 0x32f24a2c43f10ca) (w 0xa5c191810516c6 0x131c2ea85a10b3a 0x2194454843f128a 0x116a4a2c96d128e))) (q (q (w 0xc8c19080390476 0x1924004845a8073 0x9061d782408013 0x2c3a1d7c0a9103d) (w 0xe6a324c0d9062e 0x206a40fc04d0506 0x20743b5872302f6 0x252e2da801882f7)) (q (w 0x25563a983091085 0x2b0a03cc18500f1 0x61617d80b90606 0x25763d3817d0f05) (w 0xcca4afc2810af9 0x904277413f827e 0x1adc1b0835f09e2 0x185446c860d0cca)))) (q (q (q (w 0x27ec00d4969867a 0xadc04a896a92eb 0x26162808da692f3 0x127e21b849f090d) (w 0x13bc4cec93104c5 0xd8c48c85a6934f 0x246610e85bc8b4f 0x1cfc3aa81930e95)) (q (w 0x26fe54a83249367 0x10124e3c5b31011 0x162c5904405845a 0xf344cc86d7095a) (w 0x214413583bf0c7e 0x9bc00584051096 0x6d4162844d03ae 0x11c41f88470426))) (q (q (w 0x1eea1dfc175138e 0x3a43dd49c79506 0x101419a49cd81c2 0x27343dd82c50566) (w 0xacc3dd4405908e 0xefc4218c090e1e 0x59c4278405138e 0x12940fc43bf81c2)) (q (w 0x213e48a8996880b 0xa4e2a982930ab5 0xe424e3c5c50a59 0x12d24e6cad5183a) (w 0x23544fe49d18236 0xd2c3bf49d5909a 0x171c09d49d99182 0x15e62bc801893b7))))) (q (q (q (q (w 0x236e21a88db11c1 0x59a4efc2811009 0x28841bd809d0132 0x5f436349e1856a) (w 0x17243c649eb8f76 0x9e45eb462f8c5e 0xd8c19b87f10016 0x1b1a3c6c35f19e6)) (q (w 0x2a1444a49ed8566 0x51462f877506aa 0xbf43638a61058a 0x354a0a2c13b13da) (w 0x31f40688d57134e 0x1e0c3bc877305fa 0x1dd60a2876f0fe2 0x33843bf848f134d))) (q (q (w 0x1dd415b89b70e0a 0x1fc43c187790ee6 0x3c20a2c1450ede 0x30c40a28177139e) (w 0x5163638b2d14da 0x185421a82eb0b85 0x16cc3c282c70cce 0x5143b587790eee)) (q (w 0x1dbc3c3833f063a 0x34c2528a168b87 0x1dac2f7873f1a06 0x1dbc3c3833f028a) (w 0xf1468147058b86 0x139c232846b0b9a 0x1c1408284c1143a 0x170c0a2876b088a)))) (q (q (q (w 0x1dac0ad803288cb 0x11963638465028a 0x4140ba80dd1a05 0x199432a832508d7) (w 0x68439f830906be 0x9cc10986c7120e 0xa24005871b00b2 0x1dac3c182790502)) (q (w 0x1dbc3c3833f028a 0x2a822e1c4650ec6 0x1dac139821308d6 0x9ce3b78787028a) (w 0x1e1422182b11511 0x1dac2dc85b30032 0xa341478d0708d7 0x9ce0a2805904e6))) (q (q (w 0x36fc55a83f116a1 0x643c2877f1316 0x16cc2db87810426 0x1df415185bd0b72) (w 0x2e3a1f8c76b0ee6 0x131c4858b090cb2 0x1c6c05386d90eee 0x1de41f8800b04e6)) (q (w 0x19944c881450f06 0x1e1c58d866d125e 0x1d8c2e186c70ede 0x16fc12a427388ca) (w 0x1acc07e8781094a 0x5bc082809d011e 0x25c406787771382 0x3c40cc89b30d8e)))))) (q (q (q (q (q (w 0x1de419f827302ee 0x1dac3b787870f06 0x25cc4d9408f828a 0x2c5a12ac1770332) (w 0x355c04c835f1862 0x303c5bf816f066e 0x1dbc12a8d930ee6 0x51468242738ef2)) (q (w 0x363c04f87ea87e3 0x11c00582810832 0xfc406e817509c2 0x1dbc12a8d930f06) (w 0xf0401543f18ef2 0x338404989bb01fe 0x360c252848b15de 0x364c1f88d03019e))) (q (q (w 0x23c3b681450ed6 0x2fd407780328057 0x5143b58779098e 0x2c4cb87808127) (w 0xcc419b8ccb13f2 0x3fe3b787870f06 0x25b407f89150065 0x13c436186b90cde)) (q (w 0x1dac3bc87730126 0x1db401580f1028a 0x1e0c3bc8419011e 0x16742df8486811f) (w 0x2742dc80330032 0xac047809b012a 0x31a2015c1450ed6 0x10643c140338abe)))) (q (q (q (w 0xae01586c6811f 0x24e5fa843f1861 0x3fe13c82810a41 0x1de43b983e90f19) (w 0xac181876f0f06 0x9546bc8a6e828b 0x1dbc3bc8145031e 0x1b1c0d38272828b)) (q (w 0xc6c101850900b2 0xac181877d1a0e 0x275c09886c6834f 0xac0a281a704e7) (w 0xc4c23586c6828b 0x27e43c0431b8056 0x199c19b89c312da 0x1e0c3b9878d16aa))) (q (q (w 0xac181876f0f0e 0x516363814501e2 0xc543c285b30ed5 0x5141aa8d071796) (w 0xac2e0831b0d8e 0xc0c6648778828b 0x514005876f0056 0x95407841458f06)) (q (w 0x1b1c3b78779028a 0x1e0c2818778828b 0x1dbc3f8802b0606 0xbb416d43c1828a) (w 0x2c0828281191a 0x33c023805902de 0xc5c363876b120e 0x3c40cc818f1366))))) (q (q (q (q (w 0x1fc43b683c102ee 0x1dbc3c18779028a 0x1b1a0a2c02b0606 0x131c3bc8bf51612) (w 0x80c6834145828a 0x2c18d8a6f0a12 0x1f4438d804700ae 0xac3c1877d154e)) (q (w 0x10640a28763078e 0x1b1a16dc7830ef2 0x196409a8175012e 0x290c3bb81351376) (w 0x1de433289911282 0x5141e387870f06 0x1e340d3800a85db 0x1dbc3b982ed19e6))) (q (q (w 0x9cc16d802b0606 0x1b1a0d3c02b05b6 0x1dbc3bc80f104aa 0x338466c876a84ab) (w 0x26ec2e482b30572 0x9540d3810513ae 0x13c20d3c6c70056 0x1e12047c08f0126)) (q (w 0xa7c25c84bb1662 0xac2e08105027a 0x1db43b787f1028a 0x23c00c4093834e) (w 0x19b449787790b72 0x1dbc0d387f106be 0x1f7a047c02b0606 0x24c0474255972e)))) (q (q (q (w 0x16cc00c878504aa 0x19542e485c10b72 0x69c3f8835f0cca 0x1dac01583030ede) (w 0x1a6c140803c811f 0x291c02387f30016 0x1b1c03b80cf120e 0x3c40cc818f1366)) (q (w 0x1dec3b5808f02ee 0x1e0c3bc87710eca 0x1db40a283c70ede 0x17c45ad403d834e) (w 0x2fdc1c98d570762 0x17243c1877311ae 0xc546838145078e 0x19944c881990626))) (q (q (w 0x1cfc57b866d125e 0xc0c3bc803d062e 0x1dbc0d387f10056 0xf66b485548057) (w 0x149c099813516e1 0x120c5b4408f997a 0x16fc689409396f2 0x15fc66a8268828b)) (q (w 0xcfc2c641a78506 0xbbc175891c84ab 0x9ce19f825511c2 0x2bba14fc0bf14ad) (w 0x251435c42db894a 0x25c60142ed8bb6 0x10f2177cb690b3e 0xc6e1c3849d086e))))))) (q (q (q (w 0x13b207dc33f01f5 0x35d426384df05da 0x123c5a883d51182 0x16dc20c88651152) (w 0x10fc17786fb174a 0x642d98015063a 0x294a176c2e50b72 0x1d644ba8a4f078e)) (q (w 0x1a3c6df80d3025a 0xe4c263838509ce 0x285c467886f087a 0x21945d2841905da) (w 0xb942dc8019087e 0x16dc44e85b3002a 0x542dc80190636 0x3ec42442ed8b66))) (q (q (w 0x36646df868e81f7 0x542dc8019113a 0xe2177c5b70b66 0x332c4fc828705ce) (w 0xcfc314835f14f2 0x13342db88a7174a 0x212417282ed1956 0x1ae433785ed12da)) (w 0x13341778a4f0d86 0x2e94460889d0832 0xb9417685b71956 0x5df))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,2312459644815663473045342135779359),(3,31738066279019207557824551),(4,18943649122957368540276134029824450600),(5,1425454),(6,1026919682631073939),(8,9799073808),(9,5829734127279257632800),(10,1982578),(11,2535548817783202240660741470543901),(12,1753174),(13,133605495619799),(14,1022662087549966119252370128927),(16,127242025229758921382625287),(17,127008962429102),(18,11621863147636018077725),(21,1277980),(23,309514329630138465305336471574),(25,37783101309060161311834144),(26,69521278372114502424944672),(27,100957481266341228285886534),(28,52174349017582079009859655311515041832),(30,129207784415402),(34,62871669612204502599975048),(36,73450656103665879947215002),(39,2535585955985303143781221217329166),(41,1002758937318736161087940681743),(48,12215115830),(49,69820078277728850502443068),(52,71946493676246668789299004826024402958),(57,1657386792527601681),(60,4169256927621567168529),(61,66499000698567076326113426),(62,309519165923712737481087778833),(66,1072111387911702669827462397966),(67,8966171568800825458842),(68,310374242490502703344517289643383903584392),(69,127242468005662085500534803),(71,73450656243292862028177558),(72,601708682934581270278743359655),(73,4929197530297747504654026863206546),(82,12987327536356194172960),(83,106390084321065885076029457),(85,123314123386405014953541657),(86,64383048328715367900954771),(88,87971601760283),(90,534854175943384603354314457224),(97,963870386419859479),(100,61146779985817221875004616944688398370),(102,1058448728514699406),(114,8966104024150317400215),(116,842273746773524627),(118,14020088496554242351149),(119,1094495670428459155),(120,10604478497),(121,11806208973589243486237),(122,102816619552880),(124,64986551913254707258335368),(125,792351142989416635141649072153),(127,765690009562390577),(128,1040432130646196270),(129,127006881996969),(131,8929061901823307538601),(132,12323397936960361390094),(133,10551803340134145040398),(134,4612167953619590832145),(142,73450582442805770187129014),(143,4624921765511848427887129443590280),(144,14362787964),(157,102816686727334),(159,109414723493153454997389403),(161,97318390079534),(162,1094503917571219666),(163,1058467422225785007),(164,12214255646),(166,747772004608661836083826647082),(167,1094481374696923293),(172,1094501715594895529),(174,133604757168309),(179,1094477526070411414),(188,86871888822305),(189,70728875764939349811445791),(194,3712121714298234006444545384112154),(195,10604380193),(199,10470162465),(200,9003105611887496896731),(203,10201727009),(211,7464818142250168895203232654172174),(212,1196067),(215,539774199436235667700298629137),(216,788217906391629969),(217,13020487826),(218,13020520594),(219,13020586130),(220,1859730),(224,1271288134118283426971757827006145081196797986),(225,14905419600110310195234),(226,13020536978),(227,13020602514),(234,8412526041763293757582),(236,4169401058205423108110),(237,96718677764131256539545629),(239,10847144912192706764806),(244,100067236446375),(245,8486331036855090659496),(246,126456052383911),(247,307042076882487431396084695084),(248,86446239594483644998475808),(249,1094477526070550674),(252,10604445729),(253,109412398870107955571154991),(255,2069018727022511956627962493747206),(258,109962371203209),(261,62871485144761566481203340),(266,102261091606586),(269,12765709902292852555850),(273,12323478936883206602766),(274,10994736874783114616842),(275,10994736881380184383498),(280,102266259734699),(281,1094478076094898327),(282,1053944579131490446),(283,128655344124075),(284,968361341395083409),(287,102814874558576),(288,25942769225122153660669548427196984680334556897306),(289,64475265903537215234865257122017591328),(291,819734300642762767),(295,1058470170803470504),(297,114852565058373786924490781),(298,86745039536134485736423450),(299,66497783078335928956305556),(301,73450877604221746274427030),(302,31738066224965565326655522),(305,792351447766887042228163149856),(306,11142342363015744405542),(310,100067437764751),(313,309512515282083773737479692314),(319,2398346971401226027025),(325,2271877479334687806636249575604240),(328,411078048925822023393198867443441444667426),(329,581900130225930512271197724686),(332,1022604971449958754996294475818),(333,117570471193471488694116358),(334,842273747041968275),(335,240186966941122062539573903385),(337,309519165923789298674753200160),(338,37782510941182860168790047),(339,1053962721878532243),(349,950361788171845811),(350,1089987120515678387),(351,1089973376486105234),(354,968376736571383955),(355,1032515439619671655611281924127),(357,123615100291544634567647238),(358,1288112508703596570),(359,1292637001266692128),(360,63140865383266934065693321275441217602),(363,73148572348830995663216790),(365,118211594150041),(368,134702725243050),(374,126458534518839),(375,126458333192247),(376,4169256924873861890079),(377,202865264607246),(378,73449143452635238231269527),(379,118209782145136),(391,64987511112399349174501390),(392,1094475326912929942),(397,133606099574997),(399,601676641603635984366515249166),(404,101717107900528),(416,1053929182612791326),(417,240188176272882659873069162527),(427,127008761045161),(428,898782251622495135889449558077),(429,37783101309056862373797917),(430,14362239088),(444,133604757151922),(445,8966135553199758000274),(446,1504246260704862239),(449,7932973750640077791398),(458,824246153520504977),(459,37783101309053562094067729),(460,37783211921949166198521888),(461,31133049948863736691679246),(462,2028456387322249135360833805762570),(463,12027736550504451858438),(465,14362935495),(466,15436677319),(470,73450729886136926427529384),(471,56826413324833400894414988),(476,1094498968963309715),(479,7932942225441410990144),(481,100617260703894),(482,1094502817254269082),(485,1094503917571203273),(489,4612167953619255377949),(491,1062978719844090060),(492,15705145547),(493,15705260235),(496,3579082722149448949774),(497,1040455772025577647),(498,118208171532352),(499,517249969260297448407461202620828797698114),(500,1445717609303212064),(501,1585320401255899168),(503,85769423691809),(505,128105386918038),(507,237499880882190),(509,819741997962543137),(510,12802603372845937917984),(511,12323465468970580385872),(514,119311441313825),(528,111234162421339913628229664),(531,1712272),(532,65289410557456870878118033),(534,34155991763780352531103776),(535,819742553893199926),(537,12470512451469814947858),(538,11806479192865622130720),(547,73148498570862451714842824),(548,1032515441575152628765896966170),(549,1089990970819895442),(550,968376736504135827),(552,114856586921469712085499963),(553,85769423659067),(556,96720780746995556891885600),(557,262473513392659557448776220682),(558,8929260079450915258514),(559,508963939410108433),(560,874040981626041832441477595162),(561,1058448728581857422),(570,1035946124077547667),(571,986375740105891990),(575,34155733468816078933450784),(576,14564253847),(589,14508844018487257410486286),(591,1094492921246458006),(597,1288065229636452369),(599,15704367200),(600,12765561280206010277919),(603,13023964328121953173595),(620,14497112150),(625,4685689757393953241241532473016346),(626,1044962122311319752),(629,34155733486844772838801434),(634,91282459710525253729247246),(636,716156463458951214),(637,102816485187731),(638,194621209362531),(639,118211795427475),(642,16242229475),(643,16242262243),(647,34155733405747540530479118),(655,13087408144),(657,13614161041142954975246),(663,1040455771018895529),(667,702614324535320603),(668,1044962120432017454),(669,1621353597059530792),(672,1049465171444301974),(675,118209782366361),(679,10551929453568162258970),(683,37783101309056310470508573),(684,34155733486830477375823897),(689,102266997989527),(693,69823399006943233357013136),(694,1445740694684819470),(695,1562802403186180128),(696,15906472108),(697,1058470170803519662),(698,12765583798204147130397),(699,17780452848009533727295386665674227718),(700,8486484176285388226592),(701,9003105598140916899991),(708,29319661219452239766355993),(714,827030392408698227363630276622),(723,96720928442581621129281584),(726,842260552030011537),(733,1751962934055714870),(734,37781330205429361757511722),(743,14020088509750865256508),(748,14351864145614343323654),(750,2974049),(751,15369224225),(752,14315123789751604543522),(753,14942159955973048975366),(754,15089733908562725388294),(755,15089887040847405711394),(756,3023169),(757,3514655),(758,3547451),(759,2398346975798534291481),(761,711654513232322591),(762,2957581),(763,968375087236817043),(764,3547409),(765,1058470171877408940),(766,134155989614649),(767,13578424996245335941165),(768,8043600154838469697559),(769,4612194984013112664081),(770,1040455770481967273),(771,100615582834718),(772,3318043),(773,842268247806033966),(774,3416349),(775,34155991687204313848209440),(776,6715335506192367820854),(777,3023135),(781,8412701700842472407194),(782,1950141653927059470),(783,14794739135668052885538),(784,14499591248083033849922),(785,1801502529956790326),(786,1765473732937826358),(787,1837531326975754294),(788,309514329630138468605683433504),(789,3186983),(790,8043618164836114104336),(791,133605092679827),(792,3350823),(793,12765628834200420835359),(794,3219755),(795,1094498968694907027),(797,3350827),(798,19647258394225192691089440),(800,3481903),(802,34155991687194967395319822),(803,34156139337730741036646417),(804,8597223188624259342489),(805,11806479192865420779552),(806,981871586695684126),(807,972895731307700371),(808,1058442131310518414),(809,309519165923766780676683456544),(810,3383611),(811,37783212016547850265255962),(814,37783211994004011390222362),(815,2515266397298923014271456770277404),(816,3350845),(817,1196099),(820,1094503917571195046),(823,3547457),(824,3187015),(825,1094478076094898330),(826,3219811),(827,104580717454763507384549435),(828,3219787),(829,14942313105852063088706),(830,15052993570294320398402),(831,10551929459065653248025),(832,1012654900665982928595003195398),(833,123315045737123898500644930),(834,100617193595030),(835,1196133),(836,55497419007053436558229601451265015874),(837,10604396574),(838,247614909629780805311978291224),(839,15436234854),(840,119853277724753),(841,3948040131521341022225),(843,3481935),(844,3514703),(846,282280555275775397087943393298),(847,1288047087694561297),(849,2892119),(850,68916852234211894783967389),(851,52174511276858908223245567086349860904),(852,128657491198027),(853,8412701696994047139994),(854,27808651527870649867649046),(856,3514715),(857,37783101309053563839152154),(858,66496823744058005826723980),(861,123616834470152191827386402),(863,3023201),(864,1196144),(866,1504330933032943630),(867,10470178844),(869,128657223237738),(870,130868618297737561342558240),(874,14020088509750529499165),(875,3416427),(879,12765583798203610259485),(880,10551929453568162258958),(881,111225787599529899735916561),(882,15704670314),(884,1040455773099319471),(886,990912328974688403),(887,1876114),(890,13355924648408021164079),(891,968374535937319069),(892,12987070839973862924320),(893,15705358563),(894,32342160285472444234817567),(895,11585118278274758623261),(896,13356005721448725102683),(897,96718677547955176427749399),(899,32342160285460896812359702),(900,37782473903561930608689177),(902,1585350638228439128),(903,1053945129088696474),(904,4169256927621567135761),(907,3383659),(911,1053962721878720659),(912,282280554205729115229634494482),(917,34156139261156903793066016),(918,3732416480631746550397719739105311),(921,810742502202146832),(925,91282533294879697443012622),(929,10201743384),(930,1026942225639629000),(943,123314123386405015691821122),(947,6973711533059362496566),(948,86871082672158),(965,12986944724889504055321),(980,1035927981598785678),(982,133605831139541),(983,1094495119531794579),(985,12215009334),(987,12483444794),(989,1196096),(991,86868935172111),(992,1558361475654434842),(993,64987511238522682488291475),(994,1585386373430124576),(995,14315123807345938333762),(997,14630928474),(999,1196128),(1000,2951812335760220307470),(1001,2730433392477196206094),(1003,819738702581866553),(1004,10551785333982039891993),(1005,1292583126337929242),(1008,34156139337718097458356256),(1009,8296213655892576140887563882840074),(1011,98967590600828),(1013,64987511112390551940628494),(1016,102265050898493),(1018,6309146801864008130574),(1019,65289927034732198289293326),(1020,4169450606599229603872),(1021,1094495670428213395),(1022,1089990971155439762),(1023,10551947470166701637663),(1024,86444911428941127793106976),(1025,73148683038287243408384145),(1026,34155991763778153507848224),(1031,282280555164973319511150526504),(1039,34155954825249610090799121),(1044,95665095450673),(1052,747675611052908593),(1063,8966176072400452837530),(1071,123617277192009961460531234),(1079,8966108532151884112066),(1080,102816619585687),(1083,126458468679770),(1085,11843593371688433352735),(1087,16242229462),(1088,569486271204317923105931911182),(1090,111225787599529898595065903),(1105,14362239040),(1113,117657945636953),(1114,309519165923766780675810918429),(1119,1441237650182111264),(1122,8321900591),(1124,119857371389982),(1126,2730433400723600564246),(1127,1094495120471548102),(1128,783705507583754289),(1129,1010265462141132823407404531744),(1130,9664077871),(1131,1504264404458881094),(1132,3383583),(1133,309512515282083774287235506198),(1134,85770296361021),(1135,34155991763778151293124625),(1136,10551947470165694996502),(1137,1292568830941724704),(1138,837722313356206107),(1139,1094503917638443206),(1140,8412692696941886718105),(1141,3383599),(1142,12986944725439260139551),(1143,65289927304997659861041304),(1144,34155733468806181718056982),(1145,1059731987518848873676346228762),(1146,1179729),(1147,3547423),(1148,1058448728514674830),(1149,1094477526137757846),(1150,968370137823649937),(1151,11806425149669892284448),(1152,981870488190722141),(1153,14206428078128464511811598),(1154,126035128898816856807784508),(1156,8929061902373466005673),(1158,10551947470165694996494),(1159,86441775180659589822799886),(1160,11142315338119512449038),(1161,1026919683100868776),(1162,133603683426483),(1163,968374535870169230),(1164,37782879758955350617096239),(1165,1058449279075877039),(1167,1044962122311065775),(1168,19647258394216945615552526),(1169,3121505),(1170,11142306355109513519118),(1171,968376734893449369),(1172,68916704736828746720600217),(1173,14362493014),(1174,7017998479299053705291418459914246),(1175,3514721),(1176,2892097),(1177,1445708812874547232),(1178,1062978719843836079),(1179,32342123342418310018056206),(1180,3874280170224311721998),(1181,1292586425543950368),(1182,124807120396443),(1183,86322065391674),(1184,3383643),(1185,2892123),(1187,3416379),(1188,2580767),(1189,1753191),(1190,1873550777474744352),(1191,1196156),(1192,837756952402681914),(1193,1360122824748253201),(1194,981868287690743863),(1195,34154552733070276633559054),(1196,954875284611940498),(1197,14765744323),(1198,711654510548230177),(1199,13577312604387119996975),(1200,8966153550553756844182),(1201,14362787904),(1202,117659959279646),(1203,3547439),(1204,390660774542806199975480254115423709274138),(1205,1040432131183337622),(1206,3416445),(1207,873801694353678509),(1209,842261101920067731),(1210,1094496219915960474),(1211,16309330098),(1212,8966158051953823932563),(1213,986391133402873998),(1214,986407080079843475),(1215,986406528176349339),(1216,102815008776282),(1217,14430003350),(1218,1094503917570711699),(1219,16242098240),(1220,12214599767),(1221,1094504467595583658),(1222,19647258394225192422604814),(1223,986406526632845459),(1224,3383631),(1225,34155733468821026131673119),(1226,194069171585038),(1227,1058448728716075162),(1228,3416411),(1229,1094503917571162290),(1230,874055490359722140371505348640),(1231,3579060207449847095310),(1232,1044962120432017583),(1233,1040432130981970062),(1234,85766269542459),(1236,8929070911221921120426),(1237,15503745190),(1238,19647110820264355939139598),(1239,16309330130),(1240,14508844000472858901004302),(1241,85772107784216),(1242,2170465435547780508135207559380998),(1244,842274297670262931),(1246,3481969),(1247,37783211921946417352228890),(1248,14631010397),(1250,19647110820272602746191886),(1251,127008761389254),(1252,968361341596418201),(1253,2974017),(1254,73450914551760238665105602),(1255,824246703410593939),(1256,12765556771658043711519),(1257,720663362091008147),(1258,111226488629847895086465071),(1260,1035913683047817277),(1261,128105655492774),(1262,96768164479022),(1263,279805884528870633537433624608),(1264,8966135553199758074039),(1265,102816283836477),(1266,19647258394225192691040270),(1267,120407194820704),(1268,19647258443765338347929626),(1269,85771705131039),(1272,14698438810),(1273,7416487435123968778406),(1274,95667175825457),(1275,79169199677487),(1276,14020088508102268911676),(1277,1094495120404332698),(1278,13577366650333239574576),(1279,702630265642000443),(1280,8412710711340798935190),(1281,986406526565638286),(1282,824246703410585742),(1283,1035928531555958934),(1284,747805852612901954708832616486),(1285,1094477526070509718),(1286,1094477526070542490),(1287,1950091627960090650),(1290,1099011914909311159),(1291,1094495120471548054),(1292,4612172457219889520669),(1293,1094498968963555482),(1294,120410617782426),(1296,1094498968359362743),(1297,124807925784691),(1298,124806851977367),(1299,309519165813032273038830600224),(1300,1292566082363932698),(1301,1053963273782313164),(1302,11806479192865420607517),(1304,13356005721448725102666),(1305,1094503917571113162),(1307,3691638735738239548982752413351968),(1309,1292586425275514912),(1310,29319698112917294823981070),(1312,8412683687543608795336),(1313,12765709902292852490266),(1315,788217356233130129),(1316,12214730839),(1317,13577312604388260847663),(1319,1585329197751697440),(1320,1657386792259428400),(1322,3579064711052293357600),(1323,29319698112917294823981078),(1324,1657386792527921249),(1326,100065759387672),(1328,14161338519),(1332,127008761110697),(1334,116010826260627),(1336,4612122915974116999197),(1337,133605830877365),(1340,114859759342597481028821024),(1341,106397794988025603334340622),(1344,15772172434),(1346,133604757135541),(1349,3579082725450802528270),(1352,3579064711052024610830),(1353,6863017558368784269427),(1355,100065961238582),(1358,15938423776683032313870),(1359,117269494144196338226946082),(1361,819741997224288271),(1362,601708682971479263127449272524),(1364,1094475876803010707),(1365,100062068351030),(1366,1053962170041630779),(1367,4612122915974116933661),(1368,1878069771875614780),(1369,100953275899650754803933258),(1370,1094503917571096746),(1371,819708464737247286),(1372,4612208486017445355549),(1373,9664847919),(1377,19647258430245742634549270),(1378,122407096840658888262115334),(1379,11806208973589042167833),(1380,129207784677578),(1381,8966135553747701907510),(1383,34154552733070276230897686),(1384,122105197422654854925770786),(1385,1558304301117038618),(1387,1878069771875745852),(1388,13577366650333239771216),(1389,4612203982417885093917),(1391,102816485294234),(1393,118207567044691),(1395,12765709898993713274909),(1398,1562802403186245712),(1400,1058449279075868826),(1401,2744641),(1405,118761684885575),(1408,1558361475721682970),(1409,100066162270238),(1410,127008761372873),(1411,10551929449170115747865),(1412,120960977551507),(1413,1094504467595583690),(1414,1040450275608436886),(1416,12987070831177098764368),(1417,31738066224962816010682402),(1418,37783211944482009621430304),(1420,824254950418817166),(1421,11806479192865622065184),(1422,37782916796570231252451357),(1425,127008761364646),(1427,8929066404872709161106),(1428,29319845686869884500394006),(1429,873799495061864607),(1431,127558852821063),(1432,777500098112323837167787278395),(1433,1026919682631098536),(1434,1657393389933232205),(1437,1094477526137757862),(1438,842273196547989558),(1439,1058470171877400746),(1440,8412710713539151020189),(1443,8560329705972183711912),(1444,8929061901822569136274),(1445,1094478076094660755),(1446,133605830910133),(1447,127008023060630),(1448,1026940026482163906),(1449,1040428282691272873),(1450,846779546028318867),(1451,62870636657588969543966860),(1452,10551947455322220896270),(1455,1360178899908419598),(1457,13020586135),(1458,69823878784448976383066262),(1459,103915862761628),(1460,8966135548799832473746),(1461,126458267320470),(1462,1035948325248360595),(1463,1094498968963571890),(1464,73450582456316567458594962),(1466,1040432681274695830),(1467,106664373141646),(1468,1040455772025569454),(1470,15369650290),(1471,968376734960574611),(1472,118208171532312),(1473,102815008776304),(1475,11031603344631304355874),(1476,96718234826095207838384153),(1478,1058470169796755610),(1480,824246153319137366),(1481,163425616307353245215308726278),(1484,129207784546474),(1485,15435751488),(1486,15436791920),(1487,15436529728),(1488,15436529760),(1490,15436529776),(1494,126458199785502),(1495,6510223424),(1496,15436791990),(1498,837756402579406875),(1499,12987070831177165439005),(1501,119861130215514),(1502,126454440845342),(1503,126456052301854),(1505,15436529788),(1506,1504264404458881038),(1507,1945617167941189646),(1508,86865713946639),(1509,1099011912359174291),(1510,986391134678106271),(1511,873795096478564498),(1512,100615381467222),(1514,7158183480145401471146),(1516,37783101309053013345042446),(1517,118209782145054),(1518,98967590600768),(1520,102815008776256),(1521,986399381686542483),(1522,1094503917638443174),(1523,102816753819818),(1524,101716571013289),(1525,127008760971335),(1526,128657559011482),(1527,34155733486820580227538966),(1528,783713756672868496),(1529,842269349196808334),(1530,119857237205085),(1531,1585329197751664672),(1533,79169132552207),(1534,1504261105521393734),(1535,1504261105521393678),(1536,968361891486474387),(1537,1094501167717859475),(1539,8634062633024984801434),(1541,118209782210706),(1542,986391685037899935),(1548,1053925882802675799),(1549,126454441336862),(1552,15435980896),(1553,8929061902373466046630),(1555,11584825526706659303450),(1556,1058472916629209118),(1557,14362787952),(1558,7932973746240756048014),(1559,968376736504078478),(1562,1288055334098952214),(1563,8966176093294126874824),(1564,1094475326778835008),(1566,126458266279959),(1567,37783101309056312685330464),(1568,824246703410618515),(1569,1094475325906346131),(1570,1094475325906346048),(1571,702614872478982169),(1572,34156139337732941200875552),(1573,824246703410593945),(1574,8707921672960638042284),(1575,106664977424530),(1579,107214665932886),(1581,819742004003143831),(1582,1058442681200779430),(1585,124806650757288),(1586,8412557571359201657000),(1587,1026919682631073959),(1589,1099011914909573335),(1590,1012654900665982928595003260938),(1591,990912328102273181),(1592,68915671624569631903293594),(1593,1094478076094898346),(1594,1932106369059192864),(1595,1058470169125691562),(1596,129207784317098),(1597,4169432588352093552672),(1599,1040432681274720431),(1601,117658348314654),(1602,66195846802871445708161179),(1603,1040418382992457758),(1605,124806986391724),(1608,12765709907790813421594),(1609,15436529779),(1611,828762948898177171),(1612,126458467868762),(1613,126456320385082),(1614,119853948862539),(1615,128658296430698),(1616,819754099772031091),(1617,96218407903275),(1619,981863890114289680),(1620,126456052252696),(1621,126458468417626),(1622,119858982183002),(1623,12214755424),(1624,98967590600800),(1627,1035926881885814886),(1628,85769423691837),(1629,981870488190181403),(1630,8966144560948835467414),(1631,1504242962169978911),(1632,8966176086144348250259),(1633,1094498966815842487),(1634,8966176069101918019757),(1635,86867861430287),(1636,34155733486830477442932768),(1637,11806425149670160719904),(1638,11806208974138932191257),(1639,126456052187152),(1642,197919140020263),(1643,1771099121151472033814),(1645,11806970107764993884208),(1646,1585388571379499040),(1650,37782879876034095910985742),(1651,100615380738087),(1652,122408351372412926619615298),(1655,126456320933946),(1656,15571148995),(1657,11806618804453869215776),(1658,1094503917571096749),(1659,1094498968963342483),(1660,66498483964537087903039633),(1661,2103176548773827706911),(1662,166029410197518),(1663,90068331206513149497139210),(1668,1053962166686457949),(1669,15435563063),(1672,1026919682966642856),(1675,3579078221848289452046),(1676,73450656238788712510881960),(1677,1053944574902657067),(1678,837756396002205711),(1681,83570400698401),(1683,711652310518341665),(1687,15435980864),(1688,85769423954013),(1689,963853891463290969),(1690,15436791932),(1691,981863889644150799),(1692,702645112270495777),(1693,986403780672282771),(1695,124808999657623),(1696,46849454574777929994330134),(1697,1053944575707963435),(1698,15435980912),(1700,86867928817694),(1701,1634868793652740128),(1702,128658297241706),(1703,963853890657984601),(1704,114856586921469712085499964),(1705,126458199769116),(1706,309519165923789306921090285597),(1708,1753203),(1711,85222285762590),(1712,1504255606821888014),(1713,873798944500736151),(1717,106665178751155),(1718,127005942538415),(1719,127005942538286),(1720,12987070831177367224352),(1722,1094495670428688586),(1723,1032515441575152628214060523546),(1727,8486470650642897944723),(1729,842260551761551505),(1730,8929174493463661822102),(1731,12322934006826255736902),(1733,842260551895359521),(1734,57128054056024804384047118),(1735,463043377573595008880301309966),(1736,873801694353744026),(1737,102815008776220),(1738,13614206068893428342816),(1740,1035914782559707169),(1742,86871217283105),(1743,842260002139545633),(1744,824246153520562329),(1745,15436669065),(1746,85768417288256),(1747,133605830647955),(1750,702641812728717345),(1751,11806749441829015871520),(1752,73450656243292862095245459),(1753,11585361481450796834863),(1755,14497276099),(1756,8117553800062038524103),(1757,13577312604388730609711),(1758,1094503367077224661),(1759,1094493471136538771),(1762,133603750527158),(1763,1414215499172503602),(1764,32342123342433154566053902),(1765,126039150752886889338339354),(1767,128658296979562),(1768,128653464518689),(1771,859185698018648258062359674903),(1772,15237960914989107077151),(1777,1035927980054683681),(1779,3579082722150455705617),(1780,80268711174169),(1782,119857371365409),(1783,11677196303),(1786,1873559573903409184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576109 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x19bc25280fb1951 0x32ac26684ed0d86 0x2e9420c848f05da 0x16e400c82ef113a) (w 0x227207dc5b705ca 0x6425285b71bc6 0x2f0a176c2e50b72 0xb9417782ed01f6)) (q (w 0x1bd4026873681f7 0x44439f42ed9a6e 0xb9c4aa83090646 0x1b0c33785ed06be) (w 0x270455684ef134a 0x64252848f05df 0x16cc00a85010b72 0x3740dc43b181f6))) (q (q (w 0xfc6288808f0783 0xf062dc83c10031 0x1cec48882e919b5 0x19bc4b3871705da) (w 0x235427986c30d6e 0x2a42176c31d11ea 0x9640238401081e 0x55c0b680af06a6)) (q (w 0xbb40cf804302a6 0x6c27b848f063a 0xec4092850107b6 0xdd42888b5107e2) (w 0x110c246839301f6 0x16e400c83c10372 0x2be2d9801505ca 0x11c02c88f51521)))) (q (q (q (w 0x14ac057800b046a 0x6e4221848d0726 0x16cc00a85010782 0x6424780fb063a) (w 0xa2439e40af8b72 0x55e21a83631196 0x1d843ad807d0e31 0x55e0ab83090eba)) (q (w 0x212c0478bfd1085 0x4941774259908e 0x129424781751406 0x110c07d80dd028a) (w 0x16cc00a85b90032 0x26440ab825885db 0x13cc36186b70cde 0xe4c176805911ea))) (q (q (w 0x110c06e848d028a 0x123c07d85b3002a 0xb942dc8019094a 0x51423e89c684b3) (w 0x253c19f806285db 0x1b0437287cb0f76 0x5412c8b7105da 0x6407d831d0b66)) (q (w 0x96605782e50b72 0x1b0437282a30f75 0x12044e983b1929e 0x3ec177819f16f2) (w 0x16e400c84a5091e 0x96400580af05ca 0x26bc06e8b6485df 0xf0621f8b710266))))) (q (q (q (q (w 0x3ec1e082ed05dd 0x16cc00a831d015e 0xbbe17285b90032 0x55c42889d51095) (w 0x1af433789bd05da 0xbbc47a84f30d86 0x5405782590016 0x129424780fb0b66)) (q (w 0x2112057c5b90032 0x55e36e866f1712 0x228400588a503f6 0x222444f84a50eaa) (w 0x5418e80fb0782 0x16e400c80af0b66 0x30b40b9425985ca 0x2112177c059033e))) (q (q (w 0x10f647a873100fa 0x12bc50c877905de 0x222412c8c9d114a 0xc742d980150782) (w 0x227c42e88a101f6 0x2bc17285b90032 0x227c21e88a084b3 0x1de417780af114a)) (q (w 0x2284452855f1432 0xfc4444889f193a 0x16cc00a885d04b2 0xb942dc8019015e) (w 0x8740ab854c887b 0xfc464e843d0016 0x5444f825909ee 0x12943aa88a10b66)))) (q (q (q (w 0xb942dc8019015e 0x2bc28082ec815f 0x16cc00a85b90032 0xbbc39740af81f6) (w 0x18c03e8d550eee 0x6405784d90832 0x253c19f80fb0b72 0x1f3c3dd86c10dca)) (q (w 0x2bc26c8dbf1502 0x5418e80fb0782 0xb942dc80190b66 0x9662bd85cc82af) (w 0x2bc6df81b902ad 0x16e400c85b3002a 0x2dc41f8807a82af 0x31e448d407b887e))) (q (q (w 0x2a2a176c22f007a 0x131426083c7098e 0x1adc66e84bc85df 0x58c3e888d9078e) (w 0xb8a177c2ef020a 0x8bc17042e38632 0xb8e05982e285c3 0x25aa18cc31705f9)) (q (w 0x1a0405543c185a6 0x11960f380e8887b 0x80610682010a61 0x25ba1dfcbe1077d) (w 0x211c1048c6504a2 0x8bc0f3883f04e2 0x1eea235c1e70276 0x11ac4b58997012a)))))) (q (q (q (q (q (w 0x1276146805a88d7 0x36c24e831317b9 0x268c1388be90f76 0x12764b58c7f03ce) (w 0x79c1c1899b130d 0x12743dd883f0132 0x83c61c409992d6 0x2640f38be51ada)) (q (w 0x244c15481c6841f 0x264423883f18ee 0x1276235820f020e 0x244c1548b631691) (w 0x2640f38847107e 0x122225cc46b041e 0x211225dc5250b96 0x121c0bb848f03b2))) (q (q (w 0x16c4d0856b0726 0x21342b1809f0976 0x73c1468c23057e 0x268c023849d0972) (w 0x83c083809903ce 0xaa43dd42bf88d6 0x211c08382bf1a22 0xaa6107809908d6)) (q (w 0xb4c11583151225 0x261c1548d6d04e2 0x79c4238099041e 0x171c6b640998fda) (w 0x264283891f041f 0x311402d42a98fda 0xafe3f681e70552 0x31fc2c984810b99)))) (q (q (q (w 0x1a1410682091342 0x92415482950a5e 0x79c15f82751346 0xc4c63f420d8fda) (w 0xa341478bdd0556 0x83610682a90fda 0x5940bb815102f1 0x157c2a486dd11ee)) (q (w 0x92c126884d10a2 0x84c6b6884b1916 0x25e46228793008e 0x23406880b90132) (w 0xe0c59184f712d6 0x9c415487bb056e 0x8340f38275107e 0x4443b7420d8fda))) (q (q (w 0x93614b8c7e8493 0x42602581090d3d 0x1f1a146c5b90ea1 0x12b214ac4c90996) (w 0xaa634a899908de 0x1d0a15fcc010e85 0xafc14643839882 0x349c0bb83830e8e)) (q (w 0x2a92146c7551366 0xe0e26f84dd16a2 0x52235cb6f0029 0x23440d742c7858e) (w 0x23d444f87311142 0x13444041af8016 0x52237c81d0e72 0xf1c3fa449d8b3e))))) (q (q (q (q (w 0x153225cc5530aaa 0x62110c22107a2 0x107440f43d18b72 0x12f660180148977) (w 0x230a26ec28d0e95 0xcfc19144e1879a 0xd3c63144e78236 0x140e0bf8d5489db)) (q (w 0x1e5a284c98b0029 0x10fc00a452180ae 0xaae1558014887f 0x52157c2af0029) (w 0x16ac00a42b18562 0x14be2cd80148a4f 0x522a4c5990029 0x140400a45538b3a))) (q (q (w 0x155648a80148a03 0x52283c5810a0d 0x164400a45638b2e 0x112e2c0844a8ad7) (w 0x5221bc4370029 0x111400a443b8876 0x110e2218014888b 0x5215ac2b50029)) (q (w 0xae400a457b8b52 0xade15b80148573 0x14122c6c9fb0029 0x288400a45058b02) (w 0x164e50d80148b23 0x522cbca0b0029 0x239c00a4599950a 0x167655480148b37)))) (q (q (q (w 0x522cfc7ad0029 0x2c2c00a43cb8796 0x16ae46780148b53 0x522e0cb310029) (w 0x1ebc00a43ad875a 0x176e3fd80148b87 0x2d222f8cb710029 0x28cc00a46598b02)) (q (w 0x1a165a680148d03 0x5236ccacb0029 0x2f2c00a46f59696 0x1c6661b80148e0b) (w 0x5238dcc6b0029 0x31cc00a4737942a 0x1cf659d80148e77 0x520aec15d0029))) (q (q (w 0x23ec00a473f96d2 0x1d6666280148ea3 0x523b2ca170029 0x32f400a43c5878a) (w 0x1dd666180148ee7 0x523bbccc10029 0x29cc00a477b99ee 0xdee1bd80148eff)) (q (w 0x52224c4490029 0x3bc00a4781956a 0x1e162c0887e81df 0x24223c6ccf50029) (w 0x258400a47ad8b02 0xee61dc80148f5f 0x11723efc5811b09 0x36c400a445d8b02))))))) (q (q (q (q (q (q (w 0x1fce6d380148fdb 0x5200dc01b0029 0x47400a414f829e 0x1fd66de8014823b) (w 0x523fdcd750029 0x2a9400a40498092 0x211e6e28014903f 0x5243fcdbf0029)) (q (w 0x283400a4087810e 0x41e2c081069103 0x5216bc58105ad 0x16044d448959a32) (w 0xde61bc8014919f 0x200a223c581088d 0x266c00a48038b02 0xbd617a801491a3))) (q (q (w 0x52473cbe50029 0x56400a46738ce6 0x246048801482b3 0x5247dcd770029) (w 0x59c00a41f383e6 0x8ce119801482cf 0x1ff2483c581164d 0x96c00a47fd8b02)) (q (w 0x396072801484b7 0x52484c9770029 0x25d400a486f90de 0x18de31b80149217) (w 0x520c8c1910029 0x1ec00a431f863e 0x23e047801480f7 0x5248ac9850029)))) (q (q (q (w 0x24c00a491b939a 0x96612c80148127 0x52427c84f0029 0x160415e449f893e) (w 0x16063178014857b 0x5218dc31b0029 0x278400a43f187e2 0x5160a280148c5f)) (q (w 0x5248ecc430029 0xe0c00a46698cd2 0x5618880148707 0x1672188c453106d) (w 0x1f3c06d8b751842 0x16bc25e887888a7 0x121a4a2c89d0b6a 0x27c2d888790b92))) (q (q (w 0x25140f3896b123a 0x32da229c45301b6 0x6d419948798b5e 0x49c1aa49458dea) (w 0xcbc09881c5038e 0x255609881b5036e 0x36da0b4c1691305 0x6e40b487a9138e)) (q (w 0x302c4aa836f0262 0x16cc24e41698262 0xdcc0dc8169065a 0x4c46058b3d12aa) (w 0x1ea621f8bec82d3 0x11a40a582df016d 0x28624380a101ee 0x28205bc48f0b99))))) (q (q (q (q (w 0x2dfc15c86f50886 0x18c3e540a181ba 0xbb419b86e50f52 0x253c02487cf0d82) (w 0x6e4377868f06ae 0x5a42db85b30142 0x52e60587b281ef 0xacc074826f0669)) (q (w 0x52c06e817500c2 0x2d9207bc16901ee 0x1bfa0b4c1330882 0x62c0154025804a) (w 0xb7e4c181b28573 0x11a642583d30edd 0xa32064c0c90af9 0x2f7465886ef8332))) (q (q (w 0x25562d988068deb 0x258640d8d871039 0x25be00581db1011 0x94c4044147828e) (w 0x208440e81471036 0x19bc40b880d16a2 0x13bc35c896d0d86 0x1dac2528747031a)) (q (w 0x51e409848f098e 0x2042129c55d0ba5 0x250457387b30dda 0x2edc58a86b70b0a) (w 0x123c410834b09b6 0x12942f981470ed6 0x202440980f70f1e 0x19bc4b7881c828f)))) (q (q (q (w 0x6344108bb70d86 0x123c25287471026 0x116a0a3c1470ed6 0xa0414289f9021e) (w 0x17b44b683210646 0x1ae42d28587103a 0x2edc58a81f70d86 0x64c26d8a71155e)) (q (w 0x1dac19e848f102a 0x204c4108147100e 0x522087cd591012 0x125451d41478306) (w 0x5f40a4418d960e 0xd4a0bec76b1012 0x18441fd432184a2 0x5f60be81771012))) (q (q (w 0x204a1a9c2970aa5 0x51e0be8747028e 0x5b20bec76715e1 0x2644084416d885e) (w 0x2b5c333410991b2 0x10be28082ec87f7 0x116e1408aa300d1 0x2222124c2491085)) (q (w 0x367442e45378a6e 0x47e007811e8b0b 0x1f3a2f9cc010f75 0x311c422461181ba) (w 0x1eea15cc4dd0572 0x25c3b9496f8502 0x17c62f8846b0fe6 0x1fa236cc8170db2)))))) (q (q (q (q (q (w 0x1f4c0238aa3046a 0x119c1c883d504b6 0x1d942a98393077a 0x25404d878f091a) (w 0x4143d980ef0266 0x51c3fd84c1078e 0x3be21f8817101a 0x2c5419185a106a5)) (q (w 0x20840a38807068a 0xd4c2e181b886a7 0x1d143b5890b020a 0x131c36c843f1682) (w 0x204c5fb86c30bda 0x123c406881701de 0xd4e40e84a1028e 0xef61a98a970ec9))) (q (q (w 0x13bc527849707cd 0xf9e35b870b09e2 0xf9c4c888d71039 0x51c40588151042) (w 0x150c1c980ef098e 0x16ac28083a5074e 0x6e40698747078e 0x2d8c2a985a10db2)) (q (w 0x1d9440683bd0b1a 0xef6409843f06a6 0x1754389892f0149 0xd1440984c7028e) (w 0xe844108b410ed6 0xd4c2d586d90df6 0x29640680ef102e 0x154c14b80170291)))) (q (q (q (w 0x205440380a50b42 0x1dac21f880b0f62 0xe8441088131682 0xd4c2d586d90df6) (w 0xef440680ef102e 0x29415387b2814b 0x2961a98765077a 0x20342d88b510031)) (q (w 0xb2432f40ef902e 0x332c4ef824503fa 0x19bc20c8a4b11fe 0x2fdc35e89bd0d86) (w 0x264427a840a8293 0x14d40f4853083fb 0x106413c8201100a 0x14d429841e9828e))) (q (q (w 0x1b4404820513be 0x51c0238aa3033e 0xa04404406d8832 0x1b429881d704d2) (w 0x259c3f4838503d2 0xfe40a38bf70d86 0x2a8c0cf816c80db 0xe4c240840b008e)) (q (w 0x43c21385c500da 0x129464987e901de 0x264420c85b10032 0x20744098bf70d6e) (w 0x14c2036c48f028e 0x1be105806f040a 0x14c4136820500e9 0x1bc02381d90726))))) (q (q (q (q (w 0x202422d878e80df 0x10c2e2806f033e 0xe1440587b1102a 0x123c0a38bf70d86) (w 0xfc2fa81a680df 0x35841db85690062 0x191c026806500ce 0x1bc39188df0506)) (q (w 0x17e44c889bd00da 0x1b0c35b86bd12ce 0x51c247841917ee 0xf74409810f0282) (w 0x129441087e901de 0x324c40e85b10032 0xf1c3b38be28063 0x258452a87b31022))) (q (q (w 0x1fe429a852d0726 0x206c28383570abe 0x2fdc35b89910832 0x5f201fc147103a) (w 0x8bc17683ff127a 0x2fdc35b8991007e 0x51c649881d0832 0x204c087848f1042)) (q (w 0x4b43d9403f8062 0xc9c11e822480cb 0x12c4569858f0646 0x25042f18639156e) (w 0x1b0c35b80bb0bda 0x207420c8bf714ae 0x202c3d8805500a2 0x12943a3811b028e)))) (q (q (q (w 0x1e3c01f88071ab2 0xc4247881304be 0x19c5558a3c80cf 0x204c0a3848f0236) (w 0x19e01f88070f1e 0x1002036c14708b1 0xe41ea858704a6 0x36e201cc8151036)) (q (w 0x141c48289c7078e 0x10c01c85430abe 0xcfc14382890e46 0x20840368809158e) (w 0x137c252874704be 0x1ae44b685ed021e 0x13cc361866f103a 0x3bc0188d591556))) (q (q (w 0x324c409848f028e 0xfc40380671022 0xfb4032861a8063 0x43c1c288170062) (w 0xc6033881101de 0x36b43dd403980c2 0x1f3c0cd87ba807f 0x6e459140678022)) (q (w 0x1fc44ff885080db 0x15c61787a080df 0x24d400584b9008e 0x21e203ac5150a22) (w 0x14442d98817123e 0x74c0e881cd0a26 0x242415d8b7c81df 0x23f4399410f83a6)))))))) (q (q (q (q (q (q (q (w 0x2f740cd85df0dea 0x226c0e881d3039a 0x7442888c4c82db 0x1c6c1eb417d8a2a) (w 0x247c65b85b510fa 0x74c0be80ef021e 0x74428b81cd0a22 0x5f628a8513071a)) (q (w 0x10d42778303016d 0x1c54389866f125e 0x2234266816d13f2 0x32dc2da887d0e36) (w 0x226c28985170a22 0x2f743f3833f1162 0x20c40e881d3039a 0x2de077817d115a))) (q (q (w 0x3bc05b891f021d 0x256205bc5130a22 0x177c40b877d1882 0xa8c48c81770326) (w 0x22b405b800b0502 0xe2441887e702fa 0x2f74430838f071a 0x226c0e881d3039a)) (q (w 0x249c3be40b79162 0x6640c985df0eae 0x7440e981cd17ba 0xb5a087c0b71136) (w 0x5b606c8317094a 0x1f9c47f85e91109 0x144c28b85cd0606 0x7440e981cd17ba)))) (q (q (q (w 0x221445c417d9162 0x123c5fb86bd137a 0x1d4456810f02fa 0x1cdc2d8887d0832) (w 0x2dc44d85170a22 0x74c0e68bdd0502 0x312203ac8b103a2 0x22a2087c4cd0abe)) (q (w 0x1d440b85b70046 0x53c3be40238016 0x1f9c03183370696 0x21f4454871b111a) (w 0x1cdc40b85b90b6e 0x8c49a80ef115a 0x218428a85170a22 0x7440e981cd17ba))) (q (q (w 0x8e05b88b11136 0x1f6a03acd9d0f9d 0xdea05bc8e10236 0x27d41b040ef85f2) (w 0x1bc3f8882282fb 0x1cc465384f080df 0x225c05b883a834f 0x74607d8cee839b)) (q (w 0x21344118d5510a1 0x74e3b788451096 0x7a627986a308f5 0x108c4fe86bf014d) (w 0x32ac6678bc30403 0x8165d08ba51b9e 0x2044403802f1041 0x82e3c781471026))))) (q (q (q (q (w 0x23a2112c0230721 0x8c52042538046 0x36011800c84db 0x2d02153c02316a1) (w 0x8c49442bb8046 0xd4e0118912864f 0x1d121c4c02316c9 0x8c638438d8046)) (q (w 0xe460118a00871f 0x2cca1dbc0230ee5 0x8c35543bd8046 0xf9e01187ec87af) (w 0x207a024c0230091 0x8c04443ed8046 0x75601181d48113 0x1a921ffc0231129))) (q (q (w 0x8c68844018046 0x11660118c66884f 0x246a047c023011d 0x8c1c1445b8046) (w 0x5a601181688707 0x17c208fc023023d 0x10fc00c40238046 0x11ee42f835e88cf)) (q (w 0x2742240c5b910a5 0x86a258c36b06d2 0x218a10dc36b06d2 0x62442d44b98b6e) (w 0x198a27ac83d0f2a 0x13d60bb84f516fe 0xd8c10b83470191 0x19bc36686e706c2)))) (q (q (q (w 0x28c42af86dd0e2e 0xa043de836d06d2 0x13d443985b710d6 0x13d62dc8853107a) (w 0x18dc11281b51731 0x16e442983cb0b3e 0x12e443383650a02 0x12e63f784f50b66)) (q (w 0x12e4412891910e5 0x13d643587ef0502 0x16f411282131731 0xf2c28088730b3e) (w 0x20f414084f510ce 0xb941b281d10b66 0x12e441287ef10d6 0x1a5c46b43cb8902))) (q (q (w 0xd9c439821b0d5e 0x8a240c86b06d2 0x235a25cc501085e 0x219c51886db0d32) (w 0x120442b88730972 0xb941b6836906ce 0x16e442985b310d6 0x216c1e585b710c6)) (q (w 0x120619e89e88797 0xdb427aca3110e5 0x216c46b86950dae 0x198a288c36706d2) (w 0x219c289c5010772 0x214c2da88630a22 0x144643583cb1016 0x144e1e585131015)))))) (q (q (q (q (q (w 0xf2c4058b6d0cc5 0x13d627a88668a2b 0x13d2288c5150a21 0x1b5c1b685110a26) (w 0xda442d88d70d2a 0x15ba27ac36710d6 0x2bb2288c21b099a 0x1622289c21b099a)) (q (w 0xd9c42d84190dde 0x1d34435883d06d2 0x106437785108a2b 0x20f42a3885b10e6) (w 0xad443584f510ae 0x144a288c3cb1016 0x235c20c84cd0552 0xda41b3885b10e6))) (q (q (w 0x214c43584f510ae 0x235c42d42a98a22 0xd9c25886af0d2e 0x209427a885706d2) (w 0x5aa258c86b0552 0x214c28a819d01aa 0x15d40828771122e 0x235c34a8999096a)) (q (w 0xdac1b4836710b6 0x13d442b82a9104a 0x202c258879510d6 0x86c439416b8796) (w 0x103434a899910b6 0x13d442b816b008e 0x198a0b5c36906ce 0x21cc26688570882)))) (q (q (q (w 0xf8452a848f090e 0x5dc0cf87290836 0xd9c48b816f008e 0xf2c40580e106d2) (w 0x86c09286628437 0x86c2d888528437 0x5aa10dc85b02d6 0x11c61742a98b62)) (q (w 0x235c140869b010a 0x38441e836906ce 0x3dc3f783cb1016 0x2bcc131436b90d6) (w 0x209419e886b11ae 0xd941b4836706d6 0x16bc43182a910a6 0x20f410d87710326))) (q (q (w 0x5ac42d83cb1016 0x5ac2d788628437 0xf5413684c08553 0x214140886a84db) (w 0xd9c65f80570d36 0x86c3ca818906d2 0xf2c405885b107a 0xda41b388cc867b)) (q (w 0x20f410d87950312 0xcf619e80b910b6 0x1b9c2a68ca30afd 0x106434a89910dae) (w 0xda41b3886b11ae 0x14d40f3885b06da 0x5ac2a18507123e 0xcf43f783cb1016))))) (q (q (q (q (w 0x235c43543658552 0xda41b3869b06d7 0xd9c1b5436d90b6 0x974528436786d2) (w 0xcec1b182c110d6 0x41c13c842706c2 0x268c47c8275104a 0x6241bb87bd008e)) (q (w 0x219c28c883d0f2a 0x1b9c1b6866f06ca 0xaa40f383671322 0x86c42d833d0fde) (w 0x41e0b583cb1016 0xd8c1a9827918b9 0x2dd418182d3062a 0x41c0b280b912d6))) (q (q (w 0x20f410d87950312 0xf2c40581e710b6 0x219c154833d0fde 0xdb447b866f06ca) (w 0x5ae59f8780820f 0x466028811902c5 0x2ee08380bb18d9 0x1eea10dc4ed0091)) (q (w 0x11a442842a9872a 0x7fa160c543043a 0x1fc00f83ab0076 0x264c47881d9147a) (w 0xee083841900ae 0x6cc5e881810309 0x151c1b9846d0e86 0x1a2c3dd849d06f6)))) (q (q (q (w 0x4bc0958105127a 0x1cec19b82b5024e 0x7fe4718162830b 0xe22169c0f5106d) (w 0xcf623a844101be 0x4e21b2c0dd129d 0x37ba09cc4c31612 0xd9e023868b16ee)) (q (w 0x7b647c80cd03d9 0x752022c1a50089 0x8bc0668bf315be 0xda616281b4834b) (w 0x2b21b5c4430369 0x67c37b40ad8872 0xdde514816086db 0x2fc21e5c00f0b09))) (q (q (w 0xf8606d8125072a 0x260c112845b1619 0x260c1b58486881b 0x103421b848686d7) (w 0x512206c98308b6 0x260c0da836b0886 0x516280840d1732 0x32e446581270025)) (q (w 0x16c42dc881d0ce6 0xdae41b83371106 0x41c0b2805302c1 0x1036252875c80a7) (w 0xe7221cc69b14f5 0x325c549439d820e 0x1adc6b888ca88b7 0x624400846991b2))))))) (q (q (q (q (q (q (w 0x12c624784a50f4e 0x12c45c180a10d81 0x213445088930016 0xd4411688ce8963) (w 0x8b41948368896b 0x200c02d432990da 0x118c6f74369819a 0x16842c3855288c7)) (q (w 0x232c00b8345162a 0xa9c1ea8139098e 0x1f740078487091e 0x27404d8095115e) (w 0x22840bf8137106e 0x4cc3d3812d0f06 0x16c448a4017820e 0x5e00b8883173a))) (q (q (w 0x2b1c19281f70aed 0x19bc2f680f306c2 0x34c42774139820e 0xc4409c86c3068b) (w 0x1f7403b80bd109a 0x4dc41b8105115e 0x1e9c096878302fe 0x1adc1a241398266)) (q (w 0x123c09c816111b2 0x25408288c3090e 0x4b43c1817f013a 0x228400b81330f4e) (w 0x213418885ee802f 0x5fe2d9881c8273 0x196c2f587bf0215 0x41448a8d1b064a)))) (q (q (q (w 0xc443c188370f4e 0x4cc426895d026e 0x121a1a2c00b025a 0x16c44418017081a) (w 0x5e1a2809d012a 0x26c04a825f140d 0x19442558738868b 0x199446c810b008e)) (q (w 0xb74101845901e6 0x213417e83010606 0x3cc1a2800a81e7 0x4141dc86fb0aa6) (w 0x1e9c04e809b012a 0x25743c18137106e 0x16bc0968133109a 0x1d92079cba5117a))) (q (q (w 0x1d742dc8883094a 0x25ac0bf881d0272 0x26c04a8105002e 0x4b407987a7026e) (w 0x14041ec40178266 0xee450e84c501e7 0xe2209cc017088a 0x5fe441844105ee)) (q (w 0x5c40e81390b62 0x163450e80f28273 0x16cc44184450046 0x5c09c82e50b72) (w 0x2e946a283e681e7 0x1a9a09cc017173a 0x17b41b0835f03ee 0x5fc40e42dd8cde))))) (q (q (q (q (w 0x4e20bfc5b30b62 0x5c0bf40f381e6 0x3d4387417f8272 0x16e43d4888285ef) (w 0x127428082f7103a 0x3c0bf8555088a 0x220a00bc139002e 0x4e62dc80af10fe)) (q (w 0x1c3200bc01701e5 0x21fa079c8a11166 0x207461585b3094a 0x44414b8a0e82ff) (w 0xb4c18c86c30622 0x23d402e84f101ea 0x5d445087831202 0x273c6d081770342))) (q (q (w 0x33c00b889302fe 0x17404d831880bb 0x4e202ec17f019e 0x79c48e409b8b66) (w 0xb4e06e814482ff 0xbde4808d3909dd 0x10d2180c19f0361 0x30021a2c4cd1266)) (q (w 0x22cc17b43d982ee 0xf6409c43e79142 0x4e62dc85b31106 0x103606d817f0979) (w 0x35140f387df0fd5 0x245c1f08047081a 0x207406d8125063a 0x23d445081770272)))) (q (q (q (w 0x27d41b1440d833e 0x16740bf866f0606 0x2e743c585b10d86 0x228447a840d1106) (w 0x1743ae8177033e 0x310409c881d109a 0x15d209cc139103a 0x22841f382f715c6)) (q (w 0x1ac449787831126 0x2134188818b11e6 0xc7402e875d01b6 0x224c09c87830222) (w 0x34e404d4111802e 0x4e4088881d1142 0x16cc050409b80ba 0x44604d88370262))) (q (q (w 0x4c400783371b21 0x33fa09cc09b106e 0x2ac3fb863b079e 0x9ac17b83eb091e) (w 0x199433688eb125e 0xe54480813906be 0x75c4e288d504f6 0xb1422683bf0606)) (q (w 0x5dc0238111103a 0x3dc5bf81750016 0x5c44988af01ba 0x20dc098805d0eba) (w 0x44608388a10136 0x4c406d85b102cd 0x444441809b106e 0x26e08888831492)))))) (q (q (q (q (q (w 0x4460b081190175 0x4e606882b70631 0x220c45984690cfd 0x62409c875d0b02) (w 0x1e9c00b8893109a 0x30ac0c5c8a10136 0xc46069848685ef 0x1a744cc83df0965)) (q (w 0x5843568b290c2a 0x60c24b8499099a 0x2e4069875d1196 0x22bc03b848f090e) (w 0x228404d87a71126 0x5c17b844308da 0x2fc234816080ef 0x129418843cf8306))) (q (q (w 0x110c03b83cf0eba 0x224c0c5881d05ee 0x228404d87a7002e 0x62e08389b480ef) (w 0x1f8a17bc1070bc9 0x41c33d43cf820e 0x103608387c687bf 0x1882226c1070cf9)) (q (w 0x41c2ec4469820e 0xb4608382d08957 0x2b12259c1070d11 0x41c16544c3820e) (w 0x13160838b928597 0x33a20e0c1070381 0x41c34144ed820e 0xa6e083829a89eb)))) (q (q (q (w 0x1a20f7c10703dd 0x41c0554069820e 0x76083801c8157 0x1d7a288c1070d19) (w 0x41c1204513820e 0x145608388d28483 0xa5228bc10712d1 0x41c21e4295820e)) (q (w 0x4ec1258090820f 0x4141818331066a 0x21341b5844906be 0x16e440e82b50c5e) (w 0x129c18e8883173a 0x1ae4361866f099a 0x8e2048c8cb1ae2 0xc243d3875d1706))) (q (q (w 0x2b442dd82eb00a6 0x90c53c817d06be 0x2c3ee88af06c2 0xcdc426805388da) (w 0x1c5c09f417d8a32 0x21340298cb9127a 0x146428088c302fa 0x6e2029c4f7099a)) (q (w 0x14e0298ba51afe 0xf1c1e685a91185 0x14c31b86c0827f 0x1adc36188f70cde) (w 0x232c6b886b912da 0x7dc14540538122 0x175c1b0835f0aca 0x25143498a79066e))))) (q (q (q (q (w 0x220c07b87a7109a 0x230c56981050b72 0x3d440e8ba5085e 0x25044b6805304be) (w 0x1b0c35b86b90cde 0x22bc46584cd1ae2 0x6c2029c86d0fba 0xfbc3d38739024e)) (q (w 0x5dc42681890336 0x278c1cc409180a6 0x154c46585a1099a 0x213440e88ef0612) (w 0x8fc0bec75d1a46 0x233419484e08363 0x6c407a88810016 0x121c1c980b9047e))) (q (q (w 0x6c63d38d23090a 0x8e66a784430d81 0x84c0c2c1851101 0x2e4119890306aa) (w 0x1ebc0eb81cb0392 0x2c181873d075a 0x8fe426818101ea 0x2e411982cf1869)) (q (w 0x1efc11f8a070497 0xad4426800b0302 0xa2e3d38ba501ea 0x92c1af856d02cd) (w 0xb3e00b86c08497 0xa2e5d28c0b0515 0x348c0c489270f4d 0xca6450884d07de)))) (q (q (q (w 0x17543c18337029d 0x105428884570daa 0x250434b870b17fa 0x39c26684ad0d5e) (w 0x22bc02982391196 0xca4450884d08da 0x21b411283dd0726 0xe940a288c3079a)) (q (w 0x122c243842b086e 0x151a0a7c2cf1126 0xa2c3ae8ba5056a 0x121c221814f0742) (w 0x123c029414f8916 0x22841678893029e 0x316c0be414f8652 0x2284029814f0472))) (q (q (w 0x3dc19482cf1126 0x5f406986c082fb 0x244450417d829e 0xb3c449817d091e) (w 0x24416784b08123 0x157409f84ac82fb 0x105428882d1089e 0x25b435b83eb09e2)) (q (w 0x30d430a88d91332 0x22bc07380d70f4e 0x39e26680b908da 0x38c0d88cbb00ed) (w 0x232c07382390f4e 0x2e94450832900a6 0x53c048800b02fa 0x1b02029c2cf1126))))))))) (q (q (q (q (q (q (q (q (w 0x14e02980778136 0x8fc30f85190c45 0x92c0fb827b0616 0x1efc19b81811242) (w 0x8cc005875d0f4e 0xb9407a80d901c2 0x21340a780b900a6 0x14e23687dd115e)) (q (w 0x367a048c2e503a1 0x60c0c640e79b16 0x53e0e784b4827f 0x1c8a01ac0350031) (w 0x2024403882100fa 0x204a0bec81d1036 0x201c3b588210a06 0x8c5d841819036))) (q (q (w 0x10fc26041839926 0x6c62d788c0831b 0x73e452818910a1 0x74629189390afd) (w 0x23146c7810503fd 0x15c42882b50606 0x23144d842399076 0x1d4439e80b903ae)) (q (w 0x8e641d80570472 0x8fe0b1804708c5 0x253a11cc2390015 0xa2e440824b8262) (w 0x2364145823f0f55 0x944082835f0cca 0x8b43ac8881066e 0xc7411c423f90a2)))) (q (q (q (w 0xad411982fc8473 0xbd414e894e8517 0xa7611c82b505fa 0x2dac44b86a90f81) (w 0x165c4b5888704b6 0x199405c80c11282 0xcdc082835f1586 0x8a411f832f1102)) (q (w 0xc5c18a87e70ec2 0xad414e83030626 0x59a11cc23910a2 0x8fe11c87ab0496) (w 0x1eac11f80db129d 0x66445242398472 0x21440b380d50ec2 0x8fe11c81cf0f56))) (q (q (w 0x49c3c381931149 0x8e40e787ab047e 0xf7c368419390a2 0x8e62d98820839f) (w 0x7de0fb823b0e41 0x1e4211dc5010e7d 0x11220c4c8230312 0x211c0da423f852e)) (q (w 0xf8c2b982368497 0xdbc0dc85b3101a 0x8c212dc1b506e2 0x92c1f182370f1a) (w 0xdc41b781b904b6 0x16c462b4231836a 0x1f3c6b88148846f 0x24bc244848f10da))))) (q (q (q (q (w 0x9ac48186430172 0xdbc1b986870352 0x14844d581d70b0a 0x1eec18e85b11256) (w 0x6e41b783e30016 0xf5a0a0c1410d16 0xdfc0a08859127e 0x260a0a0c31d06e2)) (q (w 0x75c29089030172 0x27ac2d8892b1356 0x84c11b868b0282 0xf8c005823103e6) (w 0x5060dc81b506de 0x14cc114820708b1 0x5261b78b7919e2 0x12720d4c41905dd))) (q (q (w 0x16cc1b98149055e 0x1ecc0dc81b50462 0x16fc26c41418282 0x5261b985b50a92) (w 0x81e266893b1219 0x6e40a4c5af0291 0x5060da81410d1e 0x9720b4c0dd02d1)) (q (w 0xd8c5fb82c90766 0x8c633286b706c2 0xd3211bc3c116e9 0x2ac0838661037a) (w 0x6f605e84cd0996 0xe7c1e486710819 0x1adc4c8840b0812 0xd7c14281bd09e2)))) (q (q (q (w 0x59405e80eb06c6 0x19bc47b8119121a 0x106468b8499092e 0x14ec0f78a58837b) (w 0x8c2125c287050a 0xd842bf857d048a 0x236400286650496 0x19c43678163073e)) (q (w 0x103423484cd0952 0x10245ff83eb09e2 0x1a6c36186f30816 0x106424c8497037a) (w 0x2ff40f7857c800b 0xd320dec69b0de6 0xd8c18580eb11c2 0x6f433788f706c2))) (q (q (w 0x15fc309816081d7 0x2ec17b853b022a 0xe7c07581bb037e 0x11a433886610d9e) (w 0x133c26582950156 0x106424c8497099a 0x3ae002805500a2 0x6ee27889431259)) (q (w 0x22e051808b0c2d 0x217c0e180ed1241 0x25b446c866514f2 0x2a051c1650c2a) (w 0x1a4420540ed8ca2 0x46c41141bd8446 0x16cc0a341bf9086 0x253c26687ca83df)))))) (q (q (q (q (q (w 0x149c2a942239802 0x30043e742458562 0x96e5bf87ce8497 0x6a14ec9f116c5) (w 0x14045a342b18b66 0xbd62d0852e85a3 0xca624587fd0919 0x212439a819b1139)) (q (w 0xd366cc889c8337 0x109a0c4c1891059 0x9d613a82770412 0x1d4220812d097d) (w 0x94c214436b81e2 0x3c06980a90576 0x7e41b584df00ea 0x7ba1b5c18701e2))) (q (q (w 0xa408f437f81b2 0x95a014c4df0576 0x1f0c014815505aa 0x5dc03a80a90882) (w 0xdc40c380f103f2 0xa409680748053 0x11da014c0f106d6 0x1eec0cc84dd1702)) (q (w 0xa40bb898f0f9e 0x4b401f87ce825b 0xa60148177131e 0xa409e809d05b5) (w 0x35c0bb816f0572 0x5dc125403f8572 0x16cc24f412d807e 0x5dc2f98199051a)))) (q (q (q (w 0x4b401f836d028e 0x35c37783e4827b 0x95e37785f282ab 0x4b609681550279) (w 0x4f601f817704ad 0x1b92092c1250d69 0xcfc4df8145043a 0x122c4a783a5099a)) (q (w 0x291c00587bb094a 0x6e43e5838505ea 0x10c0928381036e 0x51c01485b302ee) (w 0x10c09287b706da 0xac40bb80b102ee 0x5541b68147027a 0x242058c03f0052))) (q (q (w 0x260c19382250742 0x51c1ec87bb0dde 0xfc096815506da 0xfc0bb824b0162) (w 0x2c41ec80668163 0xa0448c403f807e 0x18cc46484ac80cf 0x2ff41e686951332)) (q (w 0xfe435a844a8163 0x1d2092c38b07ea 0x5dc09282250c9e 0x1092096c1f901e2) (w 0x4b404e844b0716 0x103c0588dd1028a 0xe4c0148ded0312 0x3641dd83a506de))))) (q (q (q (q (w 0x11f4215803f03f2 0x4b42528486825b 0x4b601f81f901b2 0x34c24185b30475) (w 0xeec1d2812d028e 0x112a096c03f03f2 0x10941c58125013a 0x5dc0968487028a)) (q (w 0xeec1d280f103f2 0x49601f8029080a 0x10ac24380d300e9 0x10140928dd10162) (w 0x37b40c481f9081e 0x4961c9803f0052 0x1d2096c03f0809 0x34c245413d807e))) (q (q (w 0x7e4092812d027a 0x34c25e4125807e 0x5561bf845c825b 0x13fc5b58429088d) (w 0x3c40aa80d30152 0x5560fc84a5030e 0x121c112809d19f1 0x95e06980a909fe)) (q (w 0x556014803f02a9 0x7e40aa812d00e9 0x25ac0f7412d807e 0xb64190807100be) (w 0x3f404e809f02a2 0x4b40928177090e 0x129401f80a901a6 0xa411280430036)))) (q (q (q (w 0x10a200dc4ff001e 0x129412b40298946 0x3c0bb80290036 0xfc0c380a901a6) (w 0xb5a00dc03f01e2 0x364014c3170c92 0x7e400d813c80bf 0xd3c0a8401b807e)) (q (w 0xebc03a403f8166 0x6c0bb804106a2 0x1060c380f103f2 0x9c07c82090111) (w 0x2a401f8153001a 0x5dc03a812b01a6 0x61c07881f90036 0x2b201fc0410796))) (q (q (w 0x9c112800d055a 0x4ac06980a90852 0x10c03a8253023e 0x61c1e58041007e) (w 0x6c0bb81f901e2 0x96c073816e804f 0x9c0bb82b901ae 0x6642f9403f8036)) (q (w 0xfc49384dd0496 0x6e0bb801b004e 0x1b02013c29d1799 0x2c00d83091992) (w 0x1ecc49382bf01ee 0x49c013822306da 0x16b40cf8b7f0282 0xfe0cf825b0be6))))))) (q (q (q (q (q (q (w 0x10643e58629129d 0x16cc36080230502 0x6e43db87b30036 0x67c60085f30016) (w 0x1ecc3db815706da 0x67c00d8c010496 0x121a01fc03f06da 0xfc2020c44101ba)) (q (w 0x8a400540718b66 0x27e066800a8113 0xd82054c1030015 0x179c28a40ad8676) (w 0x9f433286b7158e 0x2c1c49088d904f6 0x2ce19f80c100ae 0x122066c1a50015))) (q (q (w 0x2a024c21b06a2 0x22bc05940e7885e 0x30447888370fba 0x3061d8800a8167) (w 0x277a07cc6e90015 0x239444440fd8a6a 0xdc40a0855a8207 0x9d45ba411f801e)) (q (w 0x4b618b8d6c824b 0x1dac40d85571039 0x1adc21c413d900e 0x1a7c02588d911ee) (w 0x16d41a641518836 0x16e40a8872282ab 0x11cc23c8a9082a3 0x16e4123815102df)))) (q (q (q (w 0x79c11b812482a3 0x20b46488834824b 0x67e05c84e2830f 0x236c27383030499) (w 0x67c4708615128e 0x620cfc11b067e 0x69605c80cb028a 0x15fa0f7cd3f0249)) (q (w 0x189a104c4190462 0xce410486bb0a26 0x26f433282630676 0x295c30c88d90996) (w 0xb9428c88e11652 0x49210dc4190236 0xc3e8800b008e 0x46c1728519079a))) (q (q (w 0x88e2b187ea8007 0x8a602380b90249 0x8c620884d709e1 0x179c11bc0ab0a29) (w 0xf5a123c2310616 0x822125c2bb04da 0xf1c5e342098dce 0x3474140829300d2)) (q (w 0x10643da882f02b6 0x19940568208849b 0x5145b1846a815b 0x245411d42098a02) (w 0x8ee28085930876 0x1f7a129c3e30015 0x116c62742578906 0xf7c051425b83ce))))) (q (q (q (q (w 0x11cc24884e90a26 0x9b612a81608147 0xa3600581e70469 0x10fc17780471a3a) (w 0xa04034429382b6 0x11aa14ec00b00ae 0x5920dbc1b70372 0x9943ee40c7818e)) (q (w 0x119c17742b18356 0xa6c44585e0857f 0xfec1af42d58236 0x10cc17b86a085b3) (w 0x123c263886e85b7 0x2217acbf7149e 0x332c1618285050e 0x251c33284e71636))) (q (q (w 0x23841bb861511b2 0x2608d833f11b6 0x10d458d808103ed 0x251c33284e7064a) (w 0x46c19f861511b2 0x7de5b687b68103 0xd4a161c51702c5 0xbf417f82ab03c2)) (q (w 0x259c67e80688643 0x228419f8078864b 0x20b40818731114a 0xc9e2d98aaa80f3) (w 0x1aec21882a10115 0x113408384ab0222 0x6ec07584cb052a 0x1424b805100aa)))) (q (q (q (w 0x8ac1de40058932 0x67c6f7804e8117 0x10644658837067e 0x21ec131404f8d22) (w 0x2294450833f033e 0x3ae416885d1112 0x1aec09680ab0e91 0x1ed4417857f166a)) (q (w 0x4b614383628223 0x4441d9825d1626 0x98c1a487b50a32 0xc4c0454111904e) (w 0x9e441a8d6d04e2 0x14d429f857f15b2 0x11c0ec408b83ce 0x247c4d0839303de))) (q (q (w 0x29e414e81110116 0x1ae433789bd12da 0x133427886c30d7a 0x1ed4415883b106e) (w 0x67c6f74111905e 0x224c46581bb840e 0x295c1148a3c8457 0x1402f87608453)) (q (w 0x22dc3f28229091e 0x46c2368519033e 0x23643f280ac800b 0x2c14087ff0c52) (w 0x592002c519000a 0x45c16580bb00aa 0x45c16684e2822f 0x1f2402f87530156)))))) (q (q (q (q (q (w 0x13d202fc48f1116 0x741be8a270756 0x8c402f800b0502 0x264449788ed09e2) (w 0x98c332866d11b2 0x1f244458897067e 0x444115800510b2 0x16075804f1ab2)) (q (w 0x1adc24389411601 0x6427880b90072 0xa94266802f0b66 0xc1416a404f8236) (w 0x8e40278cac80bf 0x14657832712aa 0x2c3df831e800b 0x13e0ad88cb033e))) (q (q (w 0x44634882150832 0x31ec0058535123d 0x20d435d814d0a02 0x1c0453c8349044e) (w 0x1c5c4b682630232 0x13f4337896711ee 0x18d436186b70d72 0x189431384f10cea)) (q (w 0x20ec41b84cd0026 0x56c413882f0f6a 0xa5208bc2e50a32 0x2ca43b088b70932) (w 0x2e406c802f14ae 0x6ec463414d8236 0x16ec0a681450006 0xe23682e50a32)))) (q (q (q (w 0x5360cf88290c51 0x11cc0b782291bdd 0x21d4001821b0032 0x46c0a688b70fca) (w 0xda001c117009e 0x11a41d483b315b2 0xa6c0b040378cf2 0x124c2398055081a)) (q (w 0x135401b86250872 0x24bc47684f10462 0x19bc46c8991137a 0x98c332866b0cda) (w 0x222c44b8893067e 0xc41588590f92 0x146417280eb0222 0xff45214003800a))) (q (q (w 0x243c470840305d6 0x46c20c88cb04aa 0xde5558691042a 0x90a027c3070259) (w 0x12ac36881c30bfe 0x3ae08a8a790986 0x2ca2063c055018d 0x31c0758187034a)) (q (w 0x26f44b68119009e 0x1ae433788f71282 0x13c436186b70d7a 0x20ec41b8807099a) (w 0x3ae28c882f0f6a 0x1acc00c81451035 0x2e419f82a5099a 0x56c1058821103a))))) (q (q (q (q (w 0xbac01741118236 0x110c4a74117868a 0x101a08ec501023a 0x47435481cd15f6) (w 0x295c30c848f0d2e 0x47608b811b11c2 0x122c21583930161 0x231c3b084a5090e)) (q (w 0x47405c81a5017e 0x45c090811702b6 0x2c601b80eb0222 0x1f2c5b184430939) (w 0x3ae42c8501028a 0x446278892308a1 0x108402a80210dd5 0x144416a83a9076a))) (q (q (w 0x10d4666830505d2 0xb2c2264021867e 0x23644de80c70842 0x23b401086650cd6) (w 0x10d4063805e8043 0x84361866f11ee 0x44426b84d504da 0x157c3958287050a)) (q (w 0x222c3e480eb1122 0x11b4415833f1126 0x121c22187ca8043 0x8405c8601094a) (w 0x2c444b8bbb1022 0x160018005006e 0x40c45282731025 0xc002882d1112)))) (q (q (q (w 0x1618985f68007 0x12f2010c0b908c1 0xe9c1d2403781be 0x17e083848b0a22) (w 0x10645278021005d 0xcfc2668d450043 0x2c664d811b0362 0x25044708c3d0c65)) (q (w 0xc05840c791b2 0x1652058c0031932 0x1adc4c886c311ee 0x41e4138a8081d7) (w 0x41a088c28103a1 0x41e0ad8579006e 0x45e20c886d1501 0x253208ec8751501))) (q (q (w 0x47419f84cd058e 0x34d208bc037022e 0x45c08ec019054a 0x41e0588003020e) (w 0xcc278851b096d 0x85441a883b099a 0x2aca08bc833106e 0x73430c842b0d2e)) (q (w 0x2e402f412d91c2 0x1adc5fb848f025a 0x1f9445b846d018e 0x1324265805100aa) (w 0x232c20c83430fa2 0x17e08d88c70d52 0x230c33b8dd70e0d 0x1334010811b02b6)))))))) (q (q (q (q (q (q (w 0x45c08d805f067e 0xc0838117023a 0x194458c81d48043 0xd401b87ca80bf) (w 0x2c4010882b02b6 0xc4c19040218006 0x11c3288b191962 0x2040f8890d0016)) (q (w 0x229403c80090172 0x56c2a188a10b5e 0xc44e882d05ca 0x2601088891132) (w 0x1cb42738287101d 0x18541818219128e 0x238446d8377016e 0xb6a03cc33f05ca))) (q (q (w 0x1ac402a86330106 0x204479890d0232 0x1acc26880790172 0x1f3417288a5067e) (w 0x3274444846d1132 0x227c61088a11296 0x20b444e81030012 0x324a004c0030042)) (q (w 0x37d2010c0090006 0x2f0c19f84cd058e 0x846558cef174a 0x245d080090006) (w 0xf5415340098006 0x6a422087b68043 0x37c0a04079906e 0x347400581251346)))) (q (q (q (w 0x240ad8079008e 0x22c1c982f280f3 0x1bca040c91f07c6 0x1a6140888500d2) (w 0xa4a03cc0791ab1 0x3e2041c8270412 0x392045c501049a 0x158c63f896b062e)) (q (w 0x2060ad80810352 0x204058c0470469 0x20c045883b03ce 0x1a2040c837042a) (w 0x20ec040800b1a3a 0x1e4041808b106a 0x20bc3da8837042a 0x1e0a034c00902b6))) (q (q (w 0x2065da80798586 0x2672041c0171501 0x131c15d8a4f00de 0x2de2e3825a8117) (w 0x15fc45b83250de5 0x31e02b8281144e 0x31c05bc0b70015 0x20e29a80830832)) (q (w 0xbba072c419059d 0x26840f78257008e 0x2a0207cc1e7123e 0x2c02b81a90882) (w 0x20c07282cf01f2 0x256a041c00900d2 0x20c1ba83711592 0x187424340838012))))) (q (q (q (q (w 0x764205848f0d36 0x95c16780b10832 0x141c0f383e30726 0x131c15d808081cb) (w 0x20645787dd02b6 0x56c5da8d3100f1 0x14ca03cc8af0fba 0xb3c00440f984ae)) (q (w 0x40c20c80c68207 0x2429a80e50016 0xdf2072c08300d2 0x142c192869b165e) (w 0xb3c20c8281018e 0x141c48f800b00ae 0x1a4004808301ca 0x8458440839ab2))) (q (q (w 0xbe44d5402192fa 0x5141048501093a 0x12841f640e5887e 0xa32081c385070e) (w 0xb3c0d4804700ae 0x2a02072c0e5087e 0x2682083c5010772 0x20208bc20f0746)) (q (w 0x68c5ab40818116 0x105405180b30eba 0xb743618439081e 0x9e413e827b0086) (w 0xcfc13f89e50e72 0x22bc4658d1b00f2 0x2c02b815b0fba 0xc9454e407987ba)))) (q (q (q (w 0x106414080c70a16 0x1fd411280790117 0x45c00580570102 0x394083801905ca) (w 0x1e600480690106 0xb3c20c8995149d 0x2060f384c70162 0x20451584450371)) (q (w 0xe1448f89a10726 0x28c27740818a7a 0xb7436184390462 0xcfc4f2827d04f6) (w 0x1f7445788cb1a36 0x5bc5f740a380ae 0x28e02b80a30832 0xd7c1e789490d4d))) (q (q (w 0xa6436e86650442 0x9f413d84fd05ba 0xcfc27689e50d92 0x230c4658d1b09ea) (w 0x131c02b87dd115e 0x2c02b808b0146 0x41c03c83a70102 0x39400c851905ca)) (q (w 0x1e600480690106 0xe041f186810181 0xdd41b7800f06e2 0x1a6034808300f2) (w 0x1a3a03cc3150f59 0x1a42d7800916da 0x62040c0690f0a 0x20e41985b503ee)))))) (q (q (q (q (q (w 0x22e21f81a9059d 0xd9a051c0810012 0x2040ad80a3006e 0x298417d40a380d2) (w 0x166418982ab0642 0x197202fc05f0ca2 0x130414b85a1020a 0x7a2058c49d0a92)) (q (w 0x57c165839d0a26 0x2ce02880550226 0x185435d8947184d 0x295c0b08ac30a26) (w 0x11cc63a88f28183 0x10ac05980c10172 0x131c26a84d70162 0x22ec2af8c3f0e56))) (q (q (w 0x34d419f805f0df6 0x267c023804b0e6a 0x16d420c88a70faa 0x20c0518019173a) (w 0x12e004808100d2 0x131c19f8c3f10d1 0x21b44a781410ab6 0x3c1b8882712b6)) (q (w 0x12e004804b06ea 0x22a02fc3930b55 0x10645ce408380ae 0x20c00c8057133e) (w 0x204034804b0016 0x17244be404b8012 0x2442e87cf04b6 0x2d3c12540698096)))) (q (q (q (w 0x2e40828779113e 0x30d40b1810b1222 0x1a40058cc70502 0x98c33288d911d6) (w 0x56c45088a5067e 0x12c42e882d0012 0x1a60258c211ab2 0x16842e084450f9d)) (q (w 0x25b44fc85d3098e 0x98c33286670caa 0x228445284af067e 0x21744168107113e) (w 0x20401b87ce8103 0x1a4040889d1296 0x38a025c0090096 0x3c4c18db7094a))) (q (q (w 0x206282818280d3 0x20e14481090159 0x9dc2a88d3b0281 0x121c24280471446) (w 0x6e2045c5070352 0xe440e808b0882 0xecc26a80068117 0xec4c68567149e)) (q (w 0x31c14087e101d6 0x28e19f846d00ae 0xb415d84250089 0x25406984c1143a) (w 0x11040d48487008e 0x1eca016c15b1502 0x19426080458882 0xd5c01681810576))))) (q (w 0x28c005808b160a 0x207455580830e46 0x201c3d880391042 0x12c03485190012) (w 0x2046ac85b302b6 0x16c04b0012 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,8523377649031523336223),(2,118209782390931),(3,31738066279019207557824551),(4,981886977710489631),(5,1425454),(6,98967590600851),(8,9799073808),(9,5829734127279257632800),(10,824258247879999602),(11,14698045552),(12,1753174),(13,1761313),(14,124836680528061379620634655),(16,71032509456158425131442323),(17,8338914727845095194738),(18,37782326473739374294351901),(19,8080516170884261822615),(20,69823436044559212833063027),(21,1277980),(22,6862706762707777093663),(23,309514329630138465305336471574),(24,977381185301667894),(25,37783101309060161311834144),(26,8486484176283508367392),(27,1035946124077326450),(28,119309226369078),(29,18777475346039407842518312406393028639),(30,129207784415402),(31,118208171581585),(32,986407080079646867),(34,986406530055585846),(36,68613440133636077340803186),(37,837770140367192095),(39,11806425149669825126432),(41,118210050277488),(46,87421443268720),(47,986407080079278151),(48,12215115830),(49,69820078277728850502443068),(50,986388384489627702),(51,37783101309038718284652591),(52,118210587705502),(54,127007955665042),(55,12483526717),(56,8375808215992245674039),(57,1657386792527601681),(58,10604396577),(59,1302640),(60,837770147750289523),(61,544759813907128943194756235378),(62,309519165923712737481087778833),(66,1072111387911702669827462397966),(67,8633950027639795433586),(68,102815948431406),(71,8080642278270897930354),(72,15436562487),(73,4685796232327918672648607372558450),(76,1058472918306521134),(77,10671513712),(79,1058448728111824942),(80,7932942212246935855218),(82,986406528108871734),(83,106390084321065885076029457),(84,127006881947694),(85,15052993577442018426905),(86,8356632561984554071898152933539872),(87,977368534273679392),(88,4584369330238999902557572564484155),(89,9135466937892494219793402466222922905063008722959),(90,534854175943384603354314457224),(91,70428452262114797812604974),(93,15089589791725851959306),(96,692762822216536973845106307817330811382659587145969385494),(97,963870386419859479),(100,7464206541237453734074509424951330),(102,1058448727105191982),(115,1058472918575366190),(116,842273746773524627),(117,106695673542748769691623438),(118,1058441029919817774),(119,559614792110191595643278082162),(120,10604478497),(121,1585384726780051548),(122,102816619552880),(123,118210050777247),(124,571996610391704227035112325235),(125,15435522103),(126,576914214040456032428866527264),(127,765690009562390577),(128,1040432130646196270),(129,1040451924875878514),(131,8671010166566955704434),(134,4612167953619590832145),(135,309519165923789312968807014432),(136,4169428075404805398542),(140,1288079523354763275),(143,15772434627),(144,14362787964),(156,100615582802034),(157,102816686727334),(158,579412160151487522007547297824),(159,3579060207450853728281),(160,1400978),(161,97318390079534),(162,1058472920454709362),(163,12214255649),(164,15168200807),(165,118208171491382),(167,8670811987840976789619),(168,55011437891655853779714079),(170,126454441107489),(171,788217349924118560),(172,1040434330542088306),(174,115461271756914),(179,842273745968218226),(180,1040451924875534483),(181,8671010170416856907890),(182,1044953323332116595),(188,86871888822305),(189,70728875764939349811445791),(190,70729023455985529061294112),(191,8523220017003560591474),(194,842273747042017394),(196,102265185058849),(197,264949393471234821048244518918),(198,990912328974418034),(199,10470162465),(200,9003069578142340046962),(201,102816619135090),(203,10201727009),(205,126453501706273),(210,8671010108833265868823),(211,12987489691780497276944),(212,66196436765371991681392654),(215,8634058106882013003818),(217,13020487826),(218,13020520594),(219,986406528914440306),(220,1859730),(222,12323479003404062736398),(223,981886977643372571),(224,155186539809358292502740654338078587346978),(226,13020536978),(227,13020602514),(231,1625854446699905096),(232,4169428075403664547854),(233,8633913981794037268512),(237,96718677764131256539545629),(239,10847144912192706764806),(245,8486331036855090659496),(246,8671005645374336917646),(249,842273747109036146),(252,10604445729),(253,109412398870107955571154991),(254,1022629754909434637268208181262),(255,19647110820264355939172366),(256,309519165923789312967666040849),(258,70730646931614497103020064),(259,309514329630138465305336471566),(262,127005874454574),(266,102261091606586),(273,4604639348350786864194690302083086),(274,116561924391106),(280,1585335794821341216),(281,846779546565009522),(283,1010265462141132823406598946841),(285,71032915284526946693070962),(287,1032479775902142136430881038362),(288,3166841946426044148029137236295895989476368410),(290,115460868825202),(291,479138343840596636246881671159805177495577),(292,981870484969185307),(295,1058470170803470504),(297,1040455772025577518),(300,73753035258635561605455986),(301,69822624257216132188332147),(305,792351447766887042228163149856),(306,11142342363015744405542),(314,833264898855452814),(325,846779546632380530),(328,411078048925822023393198867443441444667426),(335,240186966941122062539573903385),(337,309519165923789298674753200160),(339,119311441690818),(340,824246153520488512),(343,102816485367922),(344,1360122824748253219),(346,102816619585650),(347,100617327632498),(348,10470228001),(350,950359589014364275),(351,542252195171911281187515260942),(352,5755866086189583261743),(354,968376736571383955),(359,1794160),(360,71032952232041246404968562),(361,8671010164365583343730),(363,70125667499463421895819379),(364,37783211994006760236449824),(366,71946777714161043026866710741162213408),(367,118208708395154),(368,1103511113872875695),(369,9002857884217955819673),(374,129207784399023),(375,66196436693305051794628622),(376,4169256924873861890079),(378,871575984278505327178862567456),(379,1841990940500246534),(384,788217356501598353),(391,64987511112399349174501390),(392,972895731106128019),(396,100617260572822),(397,126458267345010),(400,6789226074075735179378),(402,1072086299564922611997035716622),(404,8043748798918967836787),(414,8080642278821660410003),(416,1053929182612791326),(418,309514329630138468605683499040),(425,98968060395688),(427,127008761045161),(428,898782251622495135889449558077),(429,37783101309056862373797917),(430,14362239088),(434,118208171532412),(435,106663232290831),(436,71032435525044950306898035),(438,968374535870193809),(444,115461137514610),(445,8338910223695174844530),(446,1504246260704862239),(449,69823620530031943375626354),(452,8523382168583801094294),(454,121510599155912),(455,6899906535768945041562),(456,995413729243398294),(458,824246153520504977),(459,37783101309053562094067729),(461,31133049948863736691679246),(465,14362935495),(470,69520134538887693346340978),(472,8633733805371940003872),(475,986406526230118514),(476,1017933924591100018),(478,98967590625448),(479,968376736504078400),(481,100617260703894),(482,1049459124130234482),(488,1753143),(489,4612167953619255377949),(493,15705260235),(496,824254399992012947),(499,12987489730268505505904),(500,1445717609303212064),(502,69823546729544850863652978),(505,128105386918038),(507,237499880882190),(511,8043744285425212391538),(512,8080516178031825715357),(528,111234162421339913628229664),(531,98967926169768),(534,34155991763780352531103776),(538,11806479192865622130720),(543,120410953375858),(545,118211661160562),(546,120410684416114),(553,824254949747744864),(556,98967590600871),(558,8486484176832728023155),(559,508963939410108433),(562,8523238035801190350995),(565,1017933926738837618),(567,569507429509234136301787545647),(570,1035946124077547667),(573,8296297847301297351307029624668192),(575,34155733468816078933450784),(576,19647221500734295821754394),(589,14508844018487257410486286),(599,15704367200),(601,6774587281134452704862011895906374),(604,71032915284528045936205938),(605,4169428079252425007121),(606,1035946121862733938),(609,14942272545964605792262),(610,17531121683048928624328710),(622,10200817688),(626,1044962122311319752),(629,34155733486844772838801434),(634,15053106169082507141192),(636,716156463458951214),(637,102816485187731),(640,129208120270962),(642,15436898419),(643,15705333875),(644,1062978720179241074),(647,34155733405747540530479118),(650,123323420671525002857349152),(655,13087408144),(659,16443154546),(667,981870487116668955),(668,1044962120432017454),(672,1049465171444301974),(675,118209782366361),(679,10551929453568162258970),(681,134154512908402),(682,106665178718322),(684,34155733486830477375823897),(693,134705409843314),(695,1562802403186180128),(696,15906472108),(697,1058470170803519662),(701,16443416690),(706,107212988104737),(710,986406529451376754),(712,1017928977057505394),(715,842273746773524594),(717,1058473471284658290),(718,828762947421626482),(723,96720928442581621129281584),(725,986407080079966322),(743,14020088509750865256508),(749,990912325082046578),(750,2974049),(755,15089887040847405711394),(758,3547451),(765,1058470171877408940),(766,134155989614649),(769,4612194984013112664081),(770,1040455770481967273),(771,100615582834718),(772,3318043),(773,842268247806033966),(774,3416349),(775,34155991687204313848209440),(776,118208171532384),(787,1837531326975754294),(788,309514329630138468605683433504),(789,3186983),(790,8043618164836114104336),(791,8338910223695779127410),(792,3350823),(795,1017931725836279922),(798,19647258394225192691089440),(800,3481903),(802,34155991687194967395319822),(805,11806479192865420779552),(806,981871586695684126),(809,309519165923766780676683456544),(810,3383611),(811,37783212016547850265255962),(812,6863013045421294633075),(820,1058472920387731570),(823,3547457),(834,124257364779122),(837,10604396574),(839,15436234854),(840,119853277724753),(843,3481935),(863,3023201),(864,1196144),(866,1504330933032943630),(867,10470178844),(869,128657223237738),(870,130868618297737561342558240),(879,12765583798203610259485),(880,10551929453568162258958),(881,111225787599529899735916561),(882,15704670314),(886,990912328974688403),(892,12987070839973862924320),(893,15705358563),(894,32342160285472444234817567),(895,11585118278274758623261),(896,13356005721448725102683),(897,96718677547955176427749399),(898,1098981675721973874),(900,37782473903561930608689177),(902,1585350638228439128),(904,4169256927621567135761),(907,3383659),(908,8671014676764995158130),(911,1053962721878720659),(917,34156139261156903793066016),(925,846779546565165170),(926,842274297670320242),(927,8338874179505261527154),(946,986407080079573106),(948,86871082672158),(954,1017916332539568242),(955,8670956105778502721650),(957,1017933924859535474),(959,124257096343666),(962,15436791923),(965,12986944724889504055321),(980,1053962723757604978),(985,12215009334),(987,12483444794),(989,1196096),(991,86868935172111),(994,1585386373430124576),(997,14630928474),(999,1196128),(1001,2730433392477196206094),(1003,819738702581866553),(1004,10551785333982039891993),(1007,7785363769252576936051),(1008,34156139337718097458356256),(1017,124255217016946),(1020,4169450606599229603872),(1021,990912328974811250),(1052,747675611052908593),(1059,107214867447922),(1063,8670843515787281645682),(1071,123617277192009961460531234),(1079,8117553799512282644594),(1080,102816619585687),(1083,126458468679770),(1088,842273747041992818),(1090,111225787599529898595065903),(1105,14362239040),(1113,117657945636953),(1114,309519165923766780675810918429),(1119,1441237650182111264),(1124,119857371389982),(1127,6936818044912748806259),(1128,1058472920119394418),(1130,9664077871),(1132,3383583),(1134,85770296361021),(1139,1058473471284396146),(1141,3383599),(1142,12986944725439260139551),(1146,1179729),(1147,3547423),(1149,1032495794575179479080858001434),(1151,11806425149669892284448),(1155,6899902032168378056819),(1157,995413728706117746),(1162,1058472916428152946),(1163,968374535870169230),(1164,37782879758955350617096239),(1167,1044962122311065775),(1168,19647258394216945615552526),(1170,11142306355109513519118),(1171,968376734893449369),(1175,3514721),(1176,2892097),(1179,32342123342418310018056206),(1182,124807120396443),(1183,86322065391674),(1184,3383643),(1186,873801694353506418),(1187,3416379),(1189,1753191),(1191,1196156),(1192,837756952402681914),(1193,1360122824748253201),(1195,34154552733070276633559054),(1199,13577312604387119996975),(1201,14362787904),(1202,117659959279646),(1203,3547439),(1206,3416445),(1207,80271932530735),(1209,842261101920067731),(1213,986391133402873998),(1214,986407080079843475),(1215,986406528176349339),(1216,102815008776282),(1220,12214599767),(1222,19647258394225192422604814),(1224,3383631),(1227,1058448728716075162),(1231,3579060207449847095310),(1237,15503745190),(1238,19647110820264355939139598),(1240,14508844000472858901004302),(1244,842274297670262931),(1246,3481969),(1248,14631010397),(1252,968361341596418201),(1253,2974017),(1255,824246703410593939),(1260,1035913683047817277),(1261,128105655492774),(1262,96768164479022),(1267,120407194820704),(1273,7416487435123968778406),(1275,79169199677487),(1278,13577366650333239574576),(1282,824246703410585742),(1284,747805852612901954708832616486),(1294,120410617782426),(1297,124807925784691),(1298,124806851977367),(1302,11806479192865420607517),(1304,13356005721448725102666),(1307,3691638735738239548982752413351968),(1313,12765709902292852490266),(1316,12214730839),(1317,13577312604388260847663),(1319,1585329197751697440),(1320,1657386792259428400),(1323,29319698112917294823981078),(1326,100065759387672),(1332,127008761110697),(1334,116010826260627),(1344,15772172434),(1359,117269494144196338226946082),(1361,819741997224288271),(1365,100062068351030),(1368,1878069771875614780),(1371,819708464737247286),(1372,4612208486017445355549),(1373,9664847919),(1383,34154552733070276230897686),(1384,122105197422654854925770786),(1385,1558304301117038618),(1389,4612203982417885093917),(1391,102816485294234),(1400,1058449279075868826),(1409,100066162270238),(1416,12987070831177098764368),(1421,11806479192865622065184),(1422,37782916796570231252451357),(1428,29319845686869884500394006),(1429,873799495061864607),(1439,1058470171877400746),(1449,1040428282691272873),(1450,846779546028318867),(1452,10551947455322220896270),(1455,1360178899908419598),(1457,13020586135),(1459,103915862761628),(1461,126458267320470),(1462,1035948325248360595),(1467,106664373141646),(1468,1040455772025569454),(1472,118208171532312),(1473,102815008776304),(1475,11031603344631304355874),(1476,96718234826095207838384153),(1478,1058470169796755610),(1480,824246153319137366),(1485,15435751488),(1487,15436529728),(1488,15436529760),(1490,15436529776),(1494,126458199785502),(1495,6510223424),(1496,15436791990),(1499,12987070831177165439005),(1501,119861130215514),(1502,126454440845342),(1503,126456052301854),(1505,15436529788),(1506,1504264404458881038),(1508,86865713946639),(1510,986391134678106271),(1511,873795096478564498),(1512,100615381467222),(1514,7158183480145401471146),(1516,37783101309053013345042446),(1517,118209782145054),(1520,102815008776256),(1523,102816753819818),(1525,127008760971335),(1526,128657559011482),(1527,34155733486820580227538966),(1530,119857237205085),(1531,1585329197751664672),(1533,79169132552207),(1535,1504261105521393678),(1539,8634062633024984801434),(1541,118209782210706),(1542,986391685037899935),(1548,1053925882802675799),(1549,126454441336862),(1552,15435980896),(1556,1058472916629209118),(1562,1288055334098952214),(1567,37783101309056312685330464),(1568,824246703410618515),(1572,34156139337732941200875552),(1573,824246703410593945),(1574,8707921672960638042284),(1575,106664977424530),(1585,124806650757288),(1591,990912328102273181),(1601,117658348314654),(1602,66195846802871445708161179),(1603,1040418382992457758),(1609,15436529779),(1615,128658296430698),(1616,819754099772031091),(1620,126456052252696),(1621,126458468417626),(1624,98967590600800),(1628,85769423691837),(1636,34155733486830477442932768),(1637,11806425149670160719904),(1642,197919140020263),(1643,1771099121151472033814),(1650,37782879876034095910985742),(1651,100615380738087),(1655,126456320933946),(1657,11806618804453869215776),(1661,2103176548773827706911),(1662,166029410197518),(1668,1053962166686457949),(1669,15435563063),(1677,1053944574902657067),(1687,15435980864),(1688,85769423954013),(1689,963853891463290969),(1690,15436791932),(1696,46849454574777929994330134),(1697,1053944575707963435),(1698,15435980912),(1700,86867928817694),(1701,1634868793652740128),(1702,128658297241706),(1704,114856586921469712085499964),(1705,126458199769116),(1706,309519165923789306921090285597),(1708,1753203),(1711,85222285762590),(1713,873798944500736151),(1717,106665178751155),(1719,127005942538286),(1720,12987070831177367224352),(1729,842260551761551505),(1734,57128054056024804384047118),(1737,102815008776220),(1738,13614206068893428342816),(1744,824246153520562329),(1745,15436669065),(1746,85768417288256),(1751,11806749441829015871520),(1753,11585361481450796834863),(1757,13577312604388730609711),(1763,1414215499172503602),(1764,32342123342433154566053902),(1765,126039150752886889338339354),(1767,128658296979562),(1772,15237960914989107077151),(1779,3579082722150455705617),(1780,80268711174169),(1786,1873559573903409184)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576109 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25459484c700f5 0xfb450e8105127e 0x2e429282590af6 0x10fc25387650b56) (w 0x2fc6a0407b8046 0xa9c3a48081943a 0x85403d848f094a 0x1ee052843f108e)) (q (w 0x6e200bc0170371 0x15ec1f68a1d012a 0x1d942d5852504b2 0x2043b04083887e) (w 0x20c24784a5054e 0x1c0c52b4081887e 0x287436181050cde 0x20c24782a717ee))) (q (q (w 0x10fc00b84190102 0x28742f68dc6802f 0xb641f6871505ce 0x9642d0857b0ba6) (w 0x10fc3b285ab0a4a 0x5c03d4081867e 0x2442380a50046 0x130200bc02d0096)) (q (w 0x36bc2e6406580ca 0x1fe436185350cde 0x2cc060847317ee 0x135c032842b0ad6) (w 0x30fc39584c709aa 0x1404365813d0abe 0x208419f87b1102a 0x644cf8807103a)))) (q (q (q (w 0x2ac435c40659556 0x131c0c88a4f0b42 0x1cfc48a84c080f7 0x22c2228a808117) (w 0xcfc40e884700f6 0x139203dc8071042 0x1fe427a8535074e 0x304062847305ee)) (q (w 0x135c058842b0166 0x30fc39584c709aa 0x205403d86cb0abe 0x2074410833f0f62) (w 0x267c0288055100e 0x3fa028caab0032 0x1b0c14282dd0426 0x123c2af8bf70e56))) (q (q (w 0x14428080650d96 0x205400c899f008e 0x2074410833f1556 0x5c00c85b9100e) (w 0x5e016804b0012 0x92028c0a51761 0x9655c84d30b0e 0x1962798d710d21)) (q (w 0x208426684eb1039 0x6c1e8407b8856 0x2ec2051c1470117 0x29c46040b18036) (w 0x20ec05388368167 0x802053c82b0e4a 0x110418840bf8506 0xa0c02689248183))))) (q (q (q (q (w 0x11c0b840c588be 0x34e0f0800a818f 0x2a072c22f0015 0x79c005410984e2) (w 0x16602c800a8217 0x2a089c26f0015 0xa3c005411783c6 0x47612f83ac8237)) (q (w 0x2a092c25f0ae5 0x97c5bc412d96ee 0x5be5a9800a829b 0x2a0c0cbd50015) (w 0x247c0054183979e 0x64612f81ea830f 0x2a0cfcb550015 0x97c62641a3990a))) (q (q (w 0x6ee1ab800a8363 0x11d2043c25f010d 0x2bc400541c384be 0x7564cb800a839b) (w 0x1c7a07ac0f50015 0x181400541d984be 0x78e170800a83c3 0x2a049c25f0125)) (q (w 0x213c005415782ae 0x7a6176800a83cf 0x6ba0f5c4650015 0x114c00541af84be) (w 0x3de07b800a83df 0x2a0f8c4b90015 0x97c19e40498092 0x7b60f6800a83ef)))) (q (q (q (w 0x2a104c25f07c1 0x5fc005420b86d2 0x83e180800a82ff 0xb4210ac2750015) (w 0x1e4005421984be 0x86e190800a80f3 0x62005c25b0015 0xdd408f42218036)) (q (w 0x89e2b78ad2823f 0x92114c5b910a9 0x904278402595b6 0x20b401687908457) (w 0xfc393422f9046 0x8e64a889c8846b 0x14040a282d30125 0x80e10184588127))) (q (q (w 0x8ba120c5250909 0x157406441898312 0x208c00b882c8487 0x210c0f889628497) (w 0x21144288baf005e 0x16cc0f883d0849b 0x93400182e50122 0x321c12581a505ca)) (q (w 0xe04885b30a86 0xbc4b180231085 0x7c64228851175e 0x5c126c2f11141) (w 0x694125800303e2 0x14041728543190e 0x1eda001c0910b66 0xc2dc801905a6)))))) (q (q (q (q (q (w 0xc0ab80910b66 0x69404983d0834b 0xb9404885b30006 0x6962b881b08007) (w 0x692001c08b0005 0x89429e82190392 0x140411d812507aa 0x12940604125908e)) (q (w 0x6960d682b08183 0x3262af83490191 0x6c6172824b19dd 0x20ac3b681290319) (w 0x30fc03184c709b6 0x1bcc33785a680c7 0x1d2414480730612 0x1bc01f82390e4a))) (q (q (w 0x20b40d8879100c6 0x20ec2af88230b66 0x640018835106e 0x18e1728cef0b72) (w 0x13420e85450811 0x18a039c95300e6 0x4a410740638116 0x19e03388a48363)) (q (w 0x1294082829f0e95 0xe0c041818d091e 0x20e41f82e50046 0x210c0df84cd044d) (w 0x1e4c5d781d30106 0xb94048815712c6 0xc42580630b66 0x258a0f8c84510a2)))) (q (q (q (w 0xb940f8820f8036 0x20c103884283e3 0x56c5d78bc903a6 0x21140f8809112c6) (w 0x16cc031800310a2 0x8d40e9408385ca 0x20c3c98baf0c06 0x213403182e512c6)) (q (w 0x211442880031096 0x20e172820f03e2 0x20a0adc0170f55 0x28c20f8c091002e) (w 0x2041e3848f1a96 0x232401187fb09ee 0x321c1a08c3f098e 0xc0ad833f03e2))) (q (q (w 0x55c04880830b66 0xb942dc801900c6 0x56c00b87a682b7 0x20c031809102ae) (w 0x2874082870882b7 0x20425282a70eaa 0x1e740048023087e 0x262400c815701f6)) (q (w 0x56c42e84af114a 0xc03185b305ca 0x73c66a40818106 0x23ac1d9845504ca) (w 0x2b45fb8a4f0ac2 0x1b0c3798a511496 0x1f9445b8d430d9a 0x14640018063118e))))) (q (q (q (q (w 0x20404182810122 0x342402f84b281f7 0x2bc31483b309aa 0x10645fb8a4f0462) (w 0x24bc00b8a51190e 0x19b44558991137a 0x2c6c48c86650cd6 0xa042dc801901f6)) (q (w 0x20404180630b66 0x8a02fc0910006 0x1e0c1e9889300e2 0x6400b87a7007e) (w 0x346c48c89f70b72 0x24402f88cb1186 0x20c03185b305ca 0x227a011c0030102))) (q (q (w 0x20401188a100ce 0x22c04180630006 0x2244371872e8007 0x109c189800a8047) (w 0x26ac03c810113ba 0x108c0be400b8216 0x17e001881d0e46 0x1f3a031c2c90191)) (q (w 0x110c12240678762 0x20603387b680e3 0x20243c7802d1025 0x264697402d8006) (w 0x2dc29c4083805a 0x11c4c8840b0726 0x1e8c131800b0cca 0x1eac20c833f0b5e)))) (q (q (q (w 0x12c3cb87a70f3a 0x20e041802d045e 0x204c004801700a1 0x2600188090f1e) (w 0xdc21f83670351 0x47c2da8019002f 0x21244228793109a 0x14604180090132)) (q (w 0x2e435b8dd916d5 0x210c266802f149e 0x21445d78051006a 0x2644268793108a) (w 0xbe04180091046 0x30a45d680370d15 0xbc04180090096 0x110441f8a80805f))) (q (q (w 0x81c42182ef1146 0x21145d78bc910a2 0xd601781890f26 0x293c26380210d15) (w 0x18a4336879b125e 0xa043d58c831636 0x1e5c3d3879d0832 0x62401680350096)) (q (w 0x10fc0d44021805e 0x21441038843006b 0x2ebc5e4899f0032 0x208c4268793108a) (w 0xbd2028c021005e 0x18a4336879b125e 0xa043d58bad1636 0x1e9c3ce8c290832))))))) (q (q (q (q (q (q (w 0x14402587910f2e 0x8601780210012 0x210a017c20d1a5d 0x1fe2028c1bf126e) (w 0x25f4033403b8076 0x21442af803b091e 0x267c2d788a300a2 0x212c5d7802f1792)) (q (w 0x1ee44268793108a 0x19e010822f005a 0x42c07c8bdb090d 0x61c6b785cb1906) (w 0x12c28385af0f46 0x20e016802100ce 0x20c045c2a30f55 0x12c3d3879d0f4a))) (q (q (w 0x84016822f00ce 0x211441f8016805b 0x1bf200bc04b041a 0x210c26680330a3a) (w 0x21442da8019002e 0x212c5d7820d1092 0x12c411884d108a 0x5e01680090042)) (q (w 0x131c46485db0d15 0xcfc6aa8c3f0ec6 0x1e743d284190f56 0x5c3c887930f4e) (w 0x6200bc02d0042 0x2f244cf8051006a 0x2134422884b175e 0xb400480210096)))) (q (q (q (w 0x22c3d24009802e 0x1e443c987a70f3a 0x2601080170012 0x5e001802f1011) (w 0x208402f803f0279 0x22010c0090006 0x302a016c00300c2 0xc0c1a2888f0082)) (q (w 0xbe46080e105ae 0x10d41818a6d05bd 0x123c5fb86c30cde 0x16bc41988c1005e) (w 0x5c5b585410fbe 0xb400480e100f2 0x1f7c023830e802f 0x38400b810b0016))) (q (q (w 0x356420c802d0012 0x3845b682de8017 0xbe06a84f8802f 0x1964085801708b9) (w 0x26c6ac801781c2 0x2e004802d0016 0xc40981ef002d 0x2e004800b1ab2)) (q (w 0x2d7a00bc1690f75 0x259c32c88d517f6 0x1dbc36182090552 0x208c2668025149e) (w 0x180c15487268067 0x5c421403583a6 0x2c42488510066 0x16bc016800901c2))))) (q (q (q (q (w 0xb46058008802f 0x24005897f03ee 0x2141fb4033805a 0x1bc1f48cca8083) (w 0x8240a5404b9382 0xc00b80330096 0x3564004802d0016 0x5c03b8008802f)) (q (w 0x130450e8390802f 0xcfc4c681d70fbe 0x279c48b8047114a 0x204c0708845105a) (w 0x13402040338006 0x228414088f50e62 0x1de401288a480a3 0xe4c02840259112))) (q (q (w 0x94104836d0652 0x204c41680e10066 0x211414080090006 0x356400580171142) (w 0x5e01b8c0a8017 0x83400580370f75 0x21244a580031012 0x960018809041a)) (q (w 0xb2019c43f16d5 0x146004800b002e 0x384028817f17a1 0x24005846d005a) (w 0x167415b837880a3 0x3b202fc68f088a 0xc0c39a821b00b2 0x223c31483450512)))) (q (q (q (w 0x34d4419841900be 0xb400c80250b6a 0x166004800b00a2 0x1f46a981b10e69) (w 0x20cc2af8419163a 0x942da8d4d1a6a 0x16400480510032 0xcfc2668c3e80bf)) (q (w 0x353469a88771066 0x9402c805f0b6a 0x1a3a012c0510032 0x2401280db0b6a) (w 0x9601680510032 0x42c02cc17f00d9 0x24028802d004a 0x28dc40840258016))) (q (q (w 0x201c55580a50502 0xca016c0031012 0x8fc37f403381c2 0xaa43b7824900de) (w 0x259c2f680c50e4e 0x133452786c30d72 0x2124019884310a2 0x9401680091046)) (q (w 0x2cc44740518016 0x13404281d10d86 0x12c1b688f50c5a 0x38402882810066) (w 0x940058009005a 0xb45cd8018805b 0x124c23884b28067 0x159c4978bf71622)))))) (q (q (q (q (q (w 0x2c6c4c887e10cda 0xa8c31480ad067e 0x34d441987d5114e 0xcc14084190b6a) (w 0xb6012802d0032 0xce070897f076d 0xaa446a8bfb1b91 0xcc42180518582)) (q (w 0x2ebc07081451096 0x17e00188231012 0x9401680930041 0x8a010c0090016) (w 0x1bcc36280a70c52 0x134042869b0d86 0x1064025836d0c5a 0x840708033028a))) (q (q (w 0x94004805f0502 0x2142010c00b005a 0x24083884b006a 0x208c01680250016) (w 0x2ebc0018809107e 0x202402888228047 0x1b7c3b740358006 0x1adc39389410552)) (q (w 0x13341e38a4f1bce 0x29a43bf8851049e 0x2c01a884b0a02 0x2ebc411802d004a) (w 0xd600480031012 0x8e01a80231085 0x18a440d81251021 0x201c55588210546)))) (q (q (q (w 0xa04016800b0006 0x313a01ac0250046 0x133466483030b3a 0x20ec41381071056) (w 0x4a46d087488097 0x1334037878b1056 0x1bc462487e1125e 0x12c41a88850abe)) (q (w 0x2b2025c4191076 0x1a6c4c88967034a 0x3f42cd40518502 0xf1c203839308e2) (w 0x1404534877f049e 0x4cc040405f8832 0x11c4020804702ea 0x14402f84190502))) (q (q (w 0xd428c80090096 0xb401080190046 0x992033c00b004a 0x259c0eb8b1b1a86) (w 0xc0c36182ff0cde 0x19c036c47f17ee 0x12c028805f0502 0x8c01a85190012)) (q (w 0x9401680210032 0xa8c60c40678016 0x36c1d8406f9a66 0x24025805100be) (w 0x6401180350a32 0x2c012802d0042 0x5cc0d0862c80f3 0x1bc0208047009a))))) (q (q (q (q (w 0x17c20c828108e2 0x1464004804b00a2 0x8400c8023006a 0x19c0058025005a) (w 0x17c03c806d00f2 0xa0401a804b00a2 0x146401080190046 0x2c0048025005a)) (q (w 0x19a2010c00900ee 0x8e280810701de 0x5c010894b1139 0xc01088130012) (w 0x5fc3e740178016 0xc01088130012 0x1202012c0170016 0x6bc1b687790a6e))) (q (q (w 0xcc0a2889f043a 0xb6450828101c2 0x18f2019c33f1149 0x87401981c119ce) (w 0x1f3442e8107113e 0x2cfa01ac5191026 0x106140863d0426 0x1040eb83f311cd)) (q (w 0x1dfc534833f049e 0x7ea020c501114a 0x22941408b1b1396 0xd44448041113e) (w 0xc409882d0016 0x22840128281002e 0xbea01ac021108a 0xc0c0eb86551b66)))) (q (q (q (w 0x332c0e0863d0cca 0x227c019821d0502 0xb401a80db0046 0x228400b8519004a) (w 0x20b442e87cd108a 0x2400580211026 0xcfc43a40098006 0x5e2d882208017)) (q (w 0x55411040218012 0x8409c80748047 0xc004814703f2 0x9618b8b2a8043) (w 0xae41ca8de90551 0x960bb802509ba 0x3104016c317189d 0x5dc012818f032e))) (q (q (w 0x240108003028e 0x16d41298864804b 0x6543a78a051576 0xdd411081770a3e) (w 0x2c191403386de 0xa5c134863f128e 0xbf4082804703ae 0x312c502896f05fe)) (q (w 0x3c18b80d5005e 0x66442e400b907e 0x84019800b0e9e 0xc0a3882710da) (w 0x94004883f02ee 0x2611882368007 0x1e12005cde909b9 0xc7400140218036)))))))) (q (q (q (q (q (q (q (w 0xc28281e8804b 0xce0f38002805f 0xbc01981371501 0xab4001402f8006) (w 0xd615780028067 0xa020c34f0005 0x394001404b845a 0x1462aa8002809b)) (q (w 0xa02fc1370005 0x4d40014067825e 0x1be196800280db 0xa03ac1270005) (w 0x4ac00140778262 0x1f6197800280f3 0xa040c3330005 0xcd400140838662))) (q (q (w 0x22e0128122810b 0xa048c2b50005 0xacc00140898112 0x2661a880028127) (w 0xa053c32b0005 0x9449f40ad92e6 0x2ce4c08002815f 0xa05bc5910005)) (q (w 0x47400140c58b2e 0x3965c680028193 0x1312076c6850005 0x303400140ef804a) (w 0x3ee0c0800281f3 0xa07ecbe10005 0x3a400141018e0a 0x41e5f3800281d3)))) (q (q (q (w 0xa08ec38f0005 0x1cf4001411f8e76 0x4960128a088247 0xa093c15d0005) (w 0x1dd40014129833e 0x4be27d80028257 0xa098c7770005 0x68c00141338ef6)) (q (w 0x4de3058002826b 0xa09cc2c50005 0x26e4001413d9b06 0x55e6c9800282ab) (w 0xa0adc93d0005 0x249c001415d9706 0x21e043800282d3 0xa0b9cc6f0005))) (q (q (w 0x233c001417d9102 0x6060e6800282ff 0xa0c4c1d50005 0x3d400141958802) (w 0x27e04f800281eb 0x4a0cbc1d90005 0x1bb40014013804a 0x5660ac8002804b)) (q (w 0xa09dc13b0005 0x7cc001419990e2 0x59e0b38002833f 0xa0d1c2330005) (w 0x18dc00141a5920e 0x6c60f18002835f 0xa0dfc1e90005 0x18bc00141c193b6))))) (q (q (q (q (w 0x73e1df8002839b 0xa0e9c1eb0005 0x2f3400141d595be 0x78e4a2800283b3) (w 0xa050c0a10005 0x39c00140f781ee 0x79e6b5800281cf 0xa024c0490005)) (q (w 0x25ec0014185830a 0x7ae0f6800283d3 0xa066c0cd0005 0x82c001414f829e) (w 0x64e0c9800283db 0xa029c0530005 0x9c00141ef8516 0xf1c26381728007))) (q (q (w 0x7c6028846a804f 0x2ec4649802f0df6 0xc54069813a83e7 0xef4002878481a7) (w 0x1bec04481b50772 0x7de0f980d3005e 0x21402f85af0d1d 0x7ee0f981e703ee)) (q (w 0x1dfc103c1c506a9 0x6540fd83b9023e 0xbc37d80d303ee 0x8f4077402f83e6) (w 0x41402380cc81df 0x622066c16102ca 0x2e4082815f0446 0x58c02381ea82bf)))) (q (q (q (w 0x1b0c47b80cd02be 0x32ac20c84cd09e2 0x6fc5d28bb11786 0x3ba066c02f1926) (w 0x290c2a58055022a 0x250438b811917fe 0x1b0c35b88f71322 0xf3426684f1187e)) (q (w 0x2f0c65584190abe 0x2efc0668ba51b9e 0x1565d080b1005e 0x4ea058c079038d) (w 0x22408983bd0626 0x162c25640cd81a6 0xd6435b87011282 0xf342668c3f149e))) (q (q (w 0x327c44788c11092 0x6fc01780f50b5e 0x8461080550a0a 0x3be02380fe8043) (w 0x1e6c421816306c2 0x1ae433788f711f6 0xcdc4e08a4f0d86 0x6140c9802b020a)) (q (w 0x2440268189023e 0x372c6fa40ff81ea 0x61408283371382 0x10ac0da817d023e) (w 0x1bec0e680b7006e 0x8407a802f01fe 0x3bc5ac40ff80aa 0x23ec333861506c2)))))) (q (q (q (q (q (w 0x64c0158105066e 0x1340c4811f030a 0x712077c0f50122 0x3b40e68cb1006e) (w 0x222442280ef0df6 0x34c01780ff0f3a 0x12201bc0550042 0x6c07881cd02b6)) (q (w 0x1540698021006e 0x79c0c44021805e 0x8407b8bb0805f 0x3346b181e8806f) (w 0x1240f381d88093 0x1560aa8c4e8093 0xbc37d87850399 0x8401b804901ee))) (q (q (w 0x3be07b8784805f 0x47c1ff82510305 0x1540da831301de 0x34c07b802f00ee) (w 0x8601080370092 0x2fb2017c04d180d 0x10422c4037888a 0x43442140498132)) (q (w 0x15642588510e4e 0x5bc08d805b013d 0x25404e848c813f 0xc62d9803081df) (w 0x204a017c02f1ab1 0x207440d8821187e 0xbc4e085b301eb 0xcc0978083066e)))) (q (q (q (w 0x141c0dd83bd036a 0xbe0448021009a 0xba019c5830cad 0xc4243402f802e) (w 0x6d404a809d1ab2 0xe246ac402f805e 0x6940428097057a 0xc6017802103aa)) (q (w 0x1e943cd82010e39 0x1e9c3d587690f3a 0x53c0f68352809b 0x26465040978312) (w 0x25c28381e10102 0x206018802f0042 0x424511848d1ab1 0x60415e8b6316ce))) (q (q (w 0x20401781bf0312 0x33940238136812f 0x2084408876b02f6 0x16cc5818ca11036) (w 0x25c28381e10133 0xc401780210102 0x5fa018c02f03aa 0x206033805f040e)) (q (w 0x206040805f038d 0x60c51180ef1ab1 0x27c63182510212 0xc401081bf02fe) (w 0x2fac3e94097805e 0x1a2c3728367079a 0x8403c80af0366 0x78404c809f820a))))) (q (q (q (q (w 0x20401080970a0e 0x90204bc02f0062 0x204c00c85cd00f6 0x16cc2d880391022) (w 0x4140df81b1020e 0x134c019835a80f7 0x206c41088110ed6 0x1ec2d98b03103a)) (q (w 0x41404080970162 0x5c01780210062 0x4840098bba805f 0x277403581528063) (w 0xce08d80430422 0x19b4388892f034d 0x23d402a883906c2 0x234019805b009a))) (q (q (w 0x15ec24382250172 0xe842a983790b7e 0x2a4029890b0886 0xce010853f022e) (w 0x16e45dd8ab701e9 0xcc00c8989066e 0xcdc1aa803707b6 0x39c0da81e300a2)) (q (w 0x8404483bd005e 0x16e40a888128067 0x3d201bc8f5009a 0x14404240438b72) (w 0x27ca019c02f0066 0x641d180370236 0x17c1bc85bf090e 0x6d404a809d0202)))) (q (q (q (w 0x2a403780a701ce 0xef40178021022e 0x27a01bc0330112 0x14403e404d82b6) (w 0x14ac077405586aa 0x8408481830fe6 0x16c094812c80bf 0x6202dc14304a2)) (q (w 0x17c4e083370086 0x15402d813501f6 0xcc01080e7009a 0xce051802f006e) (w 0x1114018c0310031 0x3b409381b900e2 0xb8a01bc02f0066 0xdc07881f90082))) (q (q (w 0xbc01980350a4e 0x60408e8b66805f 0x7040c340338312 0x34c08480330a0e) (w 0xc4c10a80cd02fa 0xbc010810b0276 0x11c0ff868a8067 0xc0c106807903f2)) (q (w 0x3340848279062e 0xc4c10a8033020a 0x84017810b0276 0x357c0e9868a806b) (w 0x41401a817903fe 0xc5c181820d0066 0x3340848279008e 0x42c09d8313042a))))))) (q (q (q (q (q (q (w 0x3562017c021005e 0x182019c02f01ee 0xbc07b80190b72 0x42c0198058806b) (w 0x8401780f7006a 0x8f45c381248043 0xa0402782651996 0x6b415887b8805f)) (q (w 0x14d447581fc8067 0xa0447f860f0cca 0xde0c5826a806b 0xf1c26381730ed5) (w 0x1a6c5e28a4f09b6 0x11400c40418d86 0x10e40e81a90b62 0x116140834b0e55))) (q (q (w 0x1be2021c0431025 0x644098aab01d6 0x207402188110b62 0x8455188210072) (w 0x39201cc5b30f1e 0x121c025852b013a 0xf0c2e4800d0916 0x37c0748139000a)) (q (w 0x4ea002ca8103ce 0xe2006c31503ca 0x2a02002cd59000a 0xe401080050386) (w 0x1eea002c0050f0a 0x1be42638843004a 0xec24780eb149e 0x212c4228baf0abe)))) (q (q (q (w 0x15c28c88510f72 0x1f1416b402588da 0x190c05c8535125e 0x75c13489b10c8a) (w 0x106401a83030276 0x255a01ac28100ae 0xee140898d00c6 0x1b4c181885f05b1)) (q (w 0x33540fa813b0b46 0x104c01d81d7000e 0x1bcc4af8dbb082e 0x12bc44f88a5064a) (w 0xa0401a87cd1132 0x15c28c82e5004a 0x13542e840259ab2 0xec20f80070b46))) (q (q (w 0x1c54528895f0842 0x1e19286c30de6 0x1401080250071 0x22742af8006804b) (w 0x16bc3ea88a71182 0xa041728057193e 0x8401c80251a5e 0xa43ae4007800a)) (q (w 0x22bc28a80ab091e 0x3643ae40259142 0x22bc28a80ab004a 0x224a012c8a10462) (w 0x179c16785a50b9e 0x1b0c38a802510be 0x228446587dd115e 0x84426827d04f6))))) (q (q (q (q (w 0x40ef826a8053 0x129c0ca808b0426 0x7c261400185ca 0x26440008893037a) (w 0x94304862b0d6e 0x217c03f8ad1153e 0x33cc0b28163068e 0x259c47b8a2d06be)) (q (w 0x1f7445780290cde 0x3428c88a11196 0x6010884d04fa 0x5b406c85290915) (w 0x4e4360401f894a 0x1d72000c0010606 0xc0c186813b003e 0x19941b0836310be))) (q (q (w 0xc943618025003a 0x1f7445780210002 0xd746a2884d1196 0x8401c80070f7e) (w 0x84c1484001800a 0x19bc4b3819511fe 0x23241a383490ec6 0x31243f080450de6)) (q (w 0x343d5855f110a 0x1e24172879d1a92 0xa0400287a50f3e 0x43d380390f26) (w 0x460d85190042 0xcdc109807c8003 0x2e40cc89210936 0x9f4123847a800b)))) (q (q (q (w 0x199435b800904f6 0x77c10f826a800f 0x3605e86310176 0x2a7c31581df006d) (w 0xc2c325401f84fa 0x24361866f003e 0x1fc05e827d001a 0x1c46c8163186a)) (q (w 0x3600388eb00ae 0x142c2868dbb115d 0x9618b813a803f 0x182000c0170001) (w 0x1b1a014c0010b66 0xde4a786c103b6 0x1f3a01cc4db1169 0x1f2c4a786c10df2))) (q (q (w 0x16c460580188077 0x255c0e788a28087 0xbf40eb80470606 0x26c06d80e91722) (w 0x842d880430126 0x10a022c0290002 0x4014804500ee 0x84c07c4001802e)) (q (w 0x259c6658267066e 0x2c3dd40178cde 0x2e0bb89cf1896 0x212439384bb1099) (w 0xe5a014c0191012 0x444a7815d09a6 0x2cc0ab80fd0dca 0x6bc071401180ee)))))) (q (q (q (q (q (w 0x59a021c501028a 0x30d40b180b9020a 0x8402b80010042 0x1d2c5d7813e808b) (w 0x30c567404d908a 0x26b446c8006809f 0x1f74465881d0dc2 0x1efc450875d115e)) (q (w 0x13e0618019009e 0xb244de82430a11 0x18640d58213047a 0x30d466b849b1242) (w 0xa0428c800100ae 0x13c3eb80558042 0x646148021009a 0x7e400080430186))) (q (q (w 0x32a400e80088087 0x19941408bc31742 0x2efc47f866d125e 0x23ac4de8033003e) (w 0x2e7c47f86650cd6 0x14c0fc80210086 0x2aac0e840098002 0x15c67d8ba11032)) (q (w 0x8400080530502 0x1d04184878e803b 0x10c0048b9f003a 0x260218bb103f2) (w 0x29b40f781b50079 0x24428088d10256 0x1be4421401d8002 0x16d4420805305ea)))) (q (q (q (w 0x212402288d90d6e 0x40c98793108a 0xf60fc8009003a 0xd5413582130309) (w 0x7bc0e581c903ae 0x8400080c90246 0x75c0d180c48087 0xcdc08f821304d6)) (q (w 0x1994021830306be 0x11430c88d90c82 0x74010800100ae 0x125423f87a6809f) (w 0x123c43740598042 0x332423f84c71192 0x8402c879900a6 0x1663ce87410002))) (q (q (w 0xa040c282130c79 0x75c19b87a706aa 0x48c0f781cb0392 0x13c02c83030192) (w 0x8400081f9007a 0x210a004c009003a 0x2ffc1c9848f0b56 0x4010837d09e6)) (q (w 0x21144b1803d975e 0x1a5c5e480091096 0x1f6446c86b70c32 0x843a588090f26) (w 0x2f64408404f83f2 0x208440980a51556 0x14c14082f11036 0x2401080570002))))) (q (q (q (q (w 0x91a02cc04f03f2 0x126c35b830d042e 0x59400688d9135a 0x205455187471026) (w 0x48436585b90f62 0x146402c80190186 0x13c0fc80210012 0x3402c8bb0801b)) (q (w 0x14c6ca8a4a801b 0x16600080210682 0x1e740fc80090f56 0x1d04027878f0612) (w 0x360068965001a 0x9a418181d70245 0x4010828111fe 0x211401e884a809f))) (q (q (w 0x1a5c01080570012 0x11446c86b70c32 0x14a01ec00d03f2 0x8402b803d009e) (w 0x199430c86410002 0x340fc804511b2 0x840268840807b 0x19c0b3404d807a)) (q (w 0x1940038d31000a 0x22cc45088af01e6 0x33f435b81930eba 0x1994026804f007a) (w 0x11430c864111b2 0x340fc800100ae 0xcdc0f740058042 0x14c02c87e10606)))) (q (q (q (w 0x1e7400080210682 0x2fda003c0010326 0xd043d38a4b0d7e 0x1e740038799092a) (w 0x64c00287410f26 0x34004802103f2 0xb4c54040058002 0x2668580078002)) (q (w 0x27f2006c06d0f51 0x26f45e2854b04c2 0x1adc35e89910e2e 0x3442183cd0df2) (w 0x14c5d788510abe 0x212c00d80210002 0x202400280098012 0x1d4043403d908a))) (q (q (w 0x13600080210572 0x1201ec03d12c5 0x59a027c03d039e 0x24403681d91ac6) (w 0x745cd40598002 0x1774386405b807a 0x210c27b84cd0e02 0x212c0c98059039a)) (q (w 0x14000884d00b6 0x13c4208495007a 0xa01ec74b108a 0x1b405083b70282) (w 0x1ecc26685588007 0x18443e58b8106ca 0x11c6c6404f81ba 0x840ba8083010a))))))))) (q (q (q (q (q (q (w 0x1c25e8a8080b7 0x840278001000a 0x140018053007a 0x4cc0a0404f8002) (w 0x17e000850101ca 0x14027806d1762 0xe1429f871880c7 0x3b402585fb077a)) (q (w 0x196280816b0a02 0x402780631762 0x15ec2fe8cc8809f 0x287411284c7071a) (w 0x1634081818d078a 0x4010806d087e 0x1cc0d340638036 0x26444de892f007e))) (q (q (w 0x19b46848bf511d6 0x23fc66486650cd6 0x1f82035c4190036 0x2084313855f10be) (w 0xc343d888151036 0x6c23680210612 0x1d4a037c00100a6 0x1bc3b0875b021e)) (q (w 0x6c010806300d6 0x18e28c800100a6 0x131c4e0806d0319 0x1cc401f88dd0ca6) (w 0x23ac4c889bd00e6 0x22945c486650cd6 0x18c3aa8813113e 0x4029801b0042)))) (q (q (q (w 0x6e002803d009e 0x2e8403583091951 0x14c00d8061001a 0x13c010803d000a) (w 0x27f4410400d8002 0x1af418489bd1036 0xa0424a878b08fe 0x29244c48a5d0832)) (q (w 0xf40278005009a 0x3600680190042 0x6e00680590009 0x1de444488dd11f5) (w 0x27043338cc9007f 0x41403a830306c6 0x14c0b382fd0502 0x64c048802101c2))) (q (q (w 0x293c01f404d8002 0x199c336892f07ce 0x1d418189c119e6 0x840b382fd020a) (w 0x13400081930122 0x1401e800d0036 0x1402681cd144a 0x6c000800d007a)) (q (w 0xae403a800a8037 0x1600680050036 0x2e44286bf11d9 0x2fba006c0570351) (w 0x3040db401b9b4a 0x213201ec001000a 0x8ac5db403f8036 0x232c45f8d311972))))) (q (q (q (q (w 0xfc679801f00aa 0x76c452401f8042 0xcc00f88451142 0x26f432086650d6e) (w 0x185430c88d90c1a 0xac01080cb0a9e 0xa041928040803f 0x204c40e8aa31042)) (q (w 0x19c00f88151012 0x4614805f020a 0x7e01e80190042 0x7e00f803d1761) (w 0x400f81311501 0x841788d0a803f 0x442015c00100a6 0x202455188191556))) (q (q (w 0x40298ba10056 0x2a02015cbbf0042 0x1940008501035e 0x2ec200fc01f0002) (w 0xd5200fc01f0056 0x6d40e581c9030a 0xc5c06881a30322 0x24400280210632)) (q (w 0x7600f801d0002 0x8400082f100a5 0xae051801c803f 0x1400080d1033d) (w 0xbf400a8202807b 0x614025803d018a 0xac00280010122 0xafa00ac01d01e2)))) (q (q (q (w 0x6c5d78bc90196 0x6e42680210002 0x19c00083830319 0x211400d8963003b) (w 0x34010401b973e 0xf44000843f00a6 0x143a006c021049a 0x9e02b8bef004e)) (q (w 0x6a015c00103e1 0x9c3b5400d801a 0x2a00dc0210072 0x208400d84731556) (w 0x64010881b103a 0x204c4048001014a 0x13c2005c015001a 0x12945d78bc901d6))) (q (q (w 0x13340188021000a 0x2c422884310a2 0x3400f8030801b 0x43c410400d8016) (w 0x206c4088809103a 0x344098021002a 0x1934624400b8016 0xe44b28763003a)) (q (w 0x843d387ab0682 0x2c3d2879d0f26 0x2c3c78bbd002a 0x65c01680048017) (w 0x4c00c400d8042 0xcdc02489c11aa2 0x151c0f7804303ca 0x2440028317004a)))))) (q (q (q (q (q (w 0x190430a896d00ae 0x3401080450c32 0x5400580010326 0x143038318801b) (w 0x2c00680010122 0x562006c0a30017 0x2c00680230002 0x9402481a28027)) (q (w 0x2c07880050632 0x4c000800d0122 0x36036805e8017 0x1400080d7011d) (w 0x1c00680648027 0x482003c00b0002 0x11c00b85b90082 0xa0400c806d02e2))) (q (q (w 0xe43b5400d8042 0x6742dc86cb0242 0x640028989001a 0x644b18a490042) (w 0x3600580070026 0x2fc393813d0f75 0x212c42688511086 0x2c0028021108a)) (q (w 0xec49880368027 0x2b4009802102d2 0x1eca009c00b000a 0x6400280ad0b72) (w 0x2c0068013002b 0x44043400d800e 0x68400580010042 0x2c0038005001a)))) (q (q (q (w 0x3602e86c0800f 0xdea003c0a3000d 0x403680510372 0x21406781b48023) (w 0x4028800500b6 0x3600680048027 0xc6c2458da30169 0x406b8169094a)) (q (w 0x5e002813d0342 0x4f400b80110025 0x1eec0068281000a 0x840058005027a) (w 0x21140048028801b 0x3400580211012 0x7740174009800e 0xcc4ec82c900c2))) (q (q (w 0x19bc4b38cf306c2 0x13c421686c30a16 0x1400581690042 0x5a400189c11742) (w 0x42a1800b000a 0x84003800d11aa 0x3447a8bb10012 0x11bc00c4003800e)) (q (w 0x447a800300a6 0x84003800d11aa 0x68400b80148007 0x26003800b000a) (w 0x2ec437d802b0409 0x2446a8003000e 0x1d406340038042 0x23540c788f50736))))) (q (q (q (w 0x8840a380090336 0x2c010800302ee 0x35418c4003800e 0x400580030122) (w 0xe1ba8001800a 0x2002c3730001 0x3c000400786de 0x412980688013)) (q (w 0x203411480070006 0x1a442a400b84a6 0x3600082e50b72 0x20fc2d8803510a9) (w 0x3440680b70b0a 0x43cb86c110ba 0x3600280030012 0x2a007c2291019))) (q (q (w 0xc0038001001a 0xc003814c8017 0x16c405b400d85ca 0x340a5880d10aa) (w 0x1400180010016 0x3dc00740058012 0x4005800504a6 0x522002c003000e)) (w 0x1443280010006 0x2 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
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
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z886 := (m.upC 17 0 [16, 21] (by decide))
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z891 := (m.upC 17 0 [19, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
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
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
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
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35] (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1753 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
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
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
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
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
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
  intro h39 h59 h67 h69 h95 h124 h128
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u103 := (R u39 Z1958 39)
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
  have good : Claims4 f s2576109 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4030 u120 120),(R u1 Z8 1),(R u1 Z8 1)⟩,(R u82 Z997 82),Z1955,Z3422⟩,⟨⟨(R u1 Z420 1),Z4119,(R u1 Z420 1),(R u1 Z420 1)⟩,Z1191,Z2205,Z3644⟩,⟨Z616,(R (R Z1393 u95 95) u123 123),Z2525,Z3855⟩,⟨Z783,(R u98 Z1731 98),Z2912,Z3956⟩⟩,⟨⟨⟨Z113,(R Z4049 u126 126),Z113,Z113⟩,Z1043,Z2028,Z3489⟩,⟨⟨Z455,(R (R Z4137 u112 112) u120 120),Z455,Z455⟩,Z1254,(R u124 Z2257 124),Z3706⟩,⟨Z639,(R (R Z1469 u31 31) u61 61),(R u59 Z2608 59),Z3900⟩,⟨Z808,Z1780,Z2965,Z3974⟩⟩,⟨⟨⟨Z287,(R Z4068 u96 96),Z287,Z287⟩,(R u18 Z1088 18),Z2103,Z3540⟩,⟨⟨Z519,(R Z4157 u126 126),Z519,Z519⟩,Z1288,(R (R Z2325 u111 111) u125 125),Z3763⟩,⟨Z671,Z1507,(R Z2696 u120 120),Z3919⟩,⟨(R u18 Z891 18),(R u98 Z1829 98),(R u128 (R u124 Z3110 124) 128),Z3991⟩⟩,⟨⟨⟨Z353,Z4090,Z353,Z353⟩,Z1132,(R u98 Z2151 98),Z3604⟩,⟨Z557,(R u82 Z1332 82),(R (R Z2376 u112 112) u126 126),Z3816⟩,⟨(R (R Z747 u31 31) u47 47),(R (R Z1630 u31 31) u64 64),Z2756,(R Z3939 u126 126)⟩,⟨Z948,(R u34 Z1910 34),Z3323,Z4011⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4035 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z1007 82),(R (R (R u39 Z1982 39) u47 47) u55 55),Z3447⟩,⟨⟨(R u1 Z426 1),(R Z4124 u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,Z1202,(R Z2220 u123 123),Z3661⟩,⟨Z620,Z1400,(R u34 (R u18 Z2551 18) 34),Z3868⟩,⟨Z787,(R u98 Z1737 98),Z2922,Z3961⟩⟩,⟨⟨⟨Z185,Z4054,Z185,Z185⟩,Z1051,(R (R (R Z2062 u103 103) u112 112) u120 120),Z3496⟩,⟨⟨Z486,Z4142,Z486,Z486⟩,Z1264,Z2285,Z3729⟩,⟨Z648,Z1479,Z2630,Z3904⟩,⟨Z830,(R u34 Z1801 34),(R u124 Z2994 124),Z3978⟩⟩,⟨⟨⟨(R u39 Z307 39),(R Z4073 u96 96),(R u39 Z307 39),(R u39 Z307 39)⟩,(R u82 Z1103 82),Z2112,Z3553⟩,⟨⟨Z530,(R Z4162 u120 120),Z530,Z530⟩,(R u18 Z1299 18),Z2330,Z3773⟩,⟨Z707,Z1515,(R (R Z2722 u55 55) u61 61),Z3924⟩,⟨(R u82 Z906 82),(R u39 Z1854 39),(R u128 (R u124 Z3116 124) 128),Z3997⟩⟩,⟨⟨⟨Z379,Z4094,Z379,Z379⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2158 98),Z3616⟩,⟨Z573,(R u59 Z1350 59),Z2446,Z3827⟩,⟨Z761,(R u34 (R u1 Z1666 1) 34),Z2768,Z3943⟩,⟨(R Z964 u67 67),(R u34 Z1918 34),Z3335,Z4017⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4040,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1021,(R u39 Z2013 39),Z3458⟩,⟨⟨(R u65 Z440 65),Z4128,(R u65 Z440 65),(R u65 Z440 65)⟩,(R (R Z1232 u96 96) u120 120),Z2224,Z3670⟩,⟨Z628,Z1423,(R u98 (R u82 Z2577 82) 98),Z3877⟩,⟨Z792,(R u98 (R Z1745 u66 66) 98),Z2946,Z3965⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4058,(R u1 Z201 1),(R u1 Z201 1)⟩,(R Z1070 u69 69),Z2083,Z3506⟩,⟨⟨Z492,(R Z4146 u120 120),Z492,Z492⟩,Z1271,(R (R Z2299 u47 47) u61 61),Z3739⟩,⟨Z656,(R (R Z1496 u95 95) u125 125),(R (R Z2645 u119 119) u123 123),(R Z3909 u112 112)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1811 34),(R u63 (R u59 Z3030 59) 63),Z3983⟩⟩,⟨⟨⟨(R u39 Z315 39),(R (R Z4078 u96 96) u126 126),(R u39 Z315 39),(R u39 Z315 39)⟩,(R u82 Z1113 82),(R u34 Z2125 34),Z3579⟩,⟨Z541,(R u18 Z1306 18),Z2335,Z3799⟩,⟨Z718,Z1534,Z2745,Z3929⟩,⟨(R u82 Z912 82),(R u39 Z1868 39),(R (R Z3198 u61 61) u64 64),Z4003⟩⟩,⟨⟨⟨Z403,Z4098,Z403,Z403⟩,(R (R Z1177 u95 95) u119 119),(R u59 Z2178 59),Z3620⟩,⟨Z587,(R u59 Z1361 59),(R (R Z2459 u47 47) u64 64),Z3831⟩,⟨(R (R Z774 u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),(R (R Z2805 u120 120) u126 126),Z3947⟩,⟨(R u18 Z971 18),(R u98 Z1937 98),Z3343,Z4021⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4044,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1032,(R u39 Z2019 39),Z3464⟩,⟨⟨(R u65 Z447 65),(R Z4133 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1236,Z2241,Z3686⟩,⟨Z633,(R u124 Z1436 124),Z2594,Z3895⟩,⟨Z796,(R u39 Z1753 39),(R (R Z2959 u123 123) u125 125),Z3970⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4062,(R u1 Z211 1),(R u1 Z211 1)⟩,Z1076,Z2094,Z3524⟩,⟨⟨Z512,(R Z4152 u126 126),Z512,Z512⟩,Z1280,Z2311,Z3759⟩,⟨(R Z665 u69 69),Z1501,Z2666,(R Z3914 u120 120)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1824,(R u63 (R u59 Z3037 59) 63),(R Z3987 u96 96)⟩⟩,⟨⟨⟨Z334,Z4084,Z334,Z334⟩,(R u82 Z1120 82),(R u34 Z2132 34),Z3594⟩,⟨Z548,(R u82 Z1325 82),Z2344,Z3806⟩,⟨Z722,Z1620,(R Z2751 u125 125),Z3934⟩,⟨Z922,(R (R Z1901 u69 69) u103 103),Z3317,Z4007⟩⟩,⟨⟨⟨(R u1 Z408 1),(R Z4115 u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,Z1182,(R u59 Z2190 59),Z3637⟩,⟨Z612,Z1381,Z2499,Z3849⟩,⟨Z778,(R u34 Z1719 34),(R (R Z2880 u55 55) u64 64),(R Z3952 u112 112)⟩,⟨(R u18 Z982 18),(R u98 Z1944 98),Z3399,Z4026⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4031,(R u1 Z9 1),(R u1 Z9 1)⟩,(R u82 Z998 82),(R u39 Z1962 39),Z3434⟩,⟨⟨(R u1 Z421 1),(R Z4120 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,Z1192,Z2211,Z3647⟩,⟨Z617,Z1394,Z2537,Z3857⟩,⟨Z784,(R u98 Z1732 98),(R u59 Z2914 59),(R Z3957 u120 120)⟩⟩,⟨⟨⟨Z150,(R Z4050 u96 96),Z150,Z150⟩,Z1044,Z2031,Z3491⟩,⟨⟨Z462,(R Z4138 u112 112),Z462,Z462⟩,Z1259,Z2258,Z3716⟩,⟨Z643,(R (R Z1470 u31 31) u61 61),(R u59 Z2614 59),Z3901⟩,⟨Z814,(R (R Z1794 u67 67) u103 103),Z2971,Z3975⟩⟩,⟨⟨⟨Z288,(R Z4069 u96 96),Z288,Z288⟩,(R u18 Z1089 18),Z2106,Z3542⟩,⟨⟨Z522,(R Z4158 u120 120),Z522,Z522⟩,(R u18 Z1290 18),(R (R Z2326 u111 111) u125 125),Z3764⟩,⟨Z694,Z1509,Z2700,Z3921⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),(R u124 Z3112 124),Z3992⟩⟩,⟨⟨⟨Z361,Z4091,Z361,Z361⟩,Z1135,(R u98 Z2152 98),Z3613⟩,⟨(R Z559 u67 67),Z1337,(R (R Z2378 u112 112) u126 126),Z3817⟩,⟨(R (R Z748 u31 31) u47 47),(R (R Z1631 u31 31) u64 64),Z2761,Z3940⟩,⟨Z950,(R u34 Z1911 34),Z3325,Z4012⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4036,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z1008 82),(R (R (R u39 Z1983 39) u47 47) u55 55),Z3451⟩,⟨⟨Z429,Z4125,Z429,Z429⟩,Z1205,(R (R Z2221 u111 111) u123 123),Z3663⟩,⟨Z621,Z1406,(R u34 (R u18 Z2557 18) 34),Z3873⟩,⟨Z789,(R u98 Z1739 98),(R u59 Z2926 59),Z3962⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4055,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1053,Z2064,Z3498⟩,⟨⟨Z488,Z4143,Z488,Z488⟩,Z1265,Z2294,Z3733⟩,⟨Z650,Z1481,Z2636,Z3905⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R u124 Z2995 124),(R Z3980 u126 126)⟩⟩,⟨⟨⟨(R u39 Z309 39),(R Z4074 u96 96),(R u39 Z309 39),(R u39 Z309 39)⟩,(R u82 Z1107 82),Z2115,Z3559⟩,⟨⟨Z531,(R (R Z4164 u120 120) u126 126),Z531,Z531⟩,(R u18 Z1302 18),Z2331,Z3774⟩,⟨Z709,Z1516,(R (R Z2724 u55 55) u61 61),(R Z3925 u96 96)⟩,⟨(R u82 Z907 82),(R u39 Z1855 39),(R u124 Z3117 124),Z3998⟩⟩,⟨⟨⟨Z384,(R Z4095 u120 120),Z384,Z384⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2160 98),Z3617⟩,⟨Z575,(R u59 Z1351 59),Z2450,Z3828⟩,⟨(R Z771 u95 95),(R u34 (R u1 Z1668 1) 34),Z2776,Z3944⟩,⟨(R Z966 u67 67),(R u34 Z1922 34),Z3337,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z4041 u112 112),(R u1 Z89 1),(R u1 Z89 1)⟩,Z1023,(R u39 Z2014 39),Z3460⟩,⟨⟨(R u65 Z441 65),(R Z4129 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,(R (R Z1233 u96 96) u120 120),Z2228,Z3680⟩,⟨Z630,(R u124 Z1424 124),(R u98 (R u82 Z2583 82) 98),Z3878⟩,⟨Z793,Z1746,Z2947,(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4059,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1072 u69 69),Z2088,Z3517⟩,⟨⟨Z497,Z4147,Z497,Z497⟩,Z1273,(R (R Z2300 u47 47) u61 61),Z3741⟩,⟨Z657,(R (R Z1497 u95 95) u125 125),(R (R Z2646 u119 119) u123 123),Z3911⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1813 34),(R u63 (R u59 Z3031 59) 63),Z3984⟩⟩,⟨⟨⟨Z317,Z4081,Z317,Z317⟩,(R u82 Z1114 82),(R u34 Z2126 34),Z3582⟩,⟨Z542,(R u82 Z1316 82),Z2339,Z3800⟩,⟨Z719,(R (R Z1548 u96 96) u126 126),(R (R Z2747 u119 119) u125 125),Z3930⟩,⟨(R u82 Z914 82),Z1877,(R (R Z3199 u61 61) u64 64),Z4004⟩⟩,⟨⟨⟨Z404,(R Z4101 u126 126),Z404,Z404⟩,(R (R Z1179 u95 95) u119 119),(R u59 Z2180 59),Z3632⟩,⟨Z588,(R Z1362 u31 31),(R (R Z2460 u47 47) u64 64),Z3832⟩,⟨(R (R Z775 u95 95) u111 111),(R u98 (R u65 Z1694 65) 98),Z2872,Z3948⟩,⟨(R u18 Z972 18),(R u98 Z1938 98),Z3352,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4045,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1037,(R u39 Z2020 39),Z3465⟩,⟨⟨(R u65 Z449 65),(R Z4134 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1242,(R Z2247 u60 60),Z3688⟩,⟨Z634,(R u124 Z1440 124),(R u59 Z2596 59),Z3896⟩,⟨Z797,(R u39 Z1763 39),(R (R Z2960 u123 123) u125 125),Z3971⟩⟩,⟨⟨⟨(R u1 Z212 1),(R Z4064 u126 126),(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1077 18),Z2096,Z3525⟩,⟨⟨Z513,Z4153,Z513,Z513⟩,Z1282,Z2320,Z3760⟩,⟨(R Z666 u69 69),Z1502,(R Z2671 u60 60),Z3915⟩,⟨(R u18 Z886 18),(R u98 Z1826 98),(R (R u59 Z3042 59) u60 60),(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R (R (R Z348 u67 67) u69 69) u103 103),(R Z4085 u112 112),(R (R (R Z348 u67 67) u69 69) u103 103),(R (R (R Z348 u67 67) u69 69) u103 103)⟩,(R u82 Z1121 82),(R u34 Z2137 34),Z3595⟩,⟨Z550,(R u82 Z1328 82),Z2345,Z3808⟩,⟨Z724,Z1623,(R (R Z2752 u119 119) u125 125),Z3935⟩,⟨Z934,(R (R Z1904 u69 69) u103 103),Z3318,Z4008⟩⟩,⟨⟨⟨(R u1 Z411 1),Z4116,(R u1 Z411 1),(R u1 Z411 1)⟩,Z1184,(R Z2192 u47 47),Z3639⟩,⟨Z613,(R (R Z1389 u95 95) u123 123),Z2511,Z3850⟩,⟨Z779,(R u34 Z1720 34),(R (R Z2881 u55 55) u64 64),Z3953⟩,⟨(R u18 Z983 18),(R u98 Z1948 98),Z3405,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4033 u126 126),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u82 Z999 82),(R u39 Z1971 39),Z3439⟩,⟨⟨(R u1 Z423 1),Z4121,(R u1 Z423 1),(R u1 Z423 1)⟩,Z1197,(R (R Z2217 u111 111) u123 123),Z3651⟩,⟨Z618,Z1395,Z2538,Z3861⟩,⟨Z785,(R u98 Z1735 98),(R u59 Z2915 59),Z3958⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4051,(R Z165 u2 2),(R Z165 u2 2)⟩,Z1046,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3493⟩,⟨⟨(R Z483 u2 2),(R (R Z4140 u112 112) u126 126),(R Z483 u2 2),(R Z483 u2 2)⟩,Z1260,(R u124 Z2259 124),Z3725⟩,⟨Z645,(R (R Z1471 u31 31) u61 61),Z2623,Z3902⟩,⟨(R (R Z826 u96 96) u112 112),(R (R Z1795 u67 67) u103 103),Z2972,Z3976⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z4070 u96 96) u112 112),(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,(R u18 Z1094 18),Z2109,Z3543⟩,⟨⟨Z525,Z4159,Z525,Z525⟩,(R u18 Z1293 18),(R (R Z2328 u111 111) u125 125),Z3765⟩,⟨Z695,Z1510,Z2710,Z3922⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),(R u128 (R u124 Z3114 124) 128),Z3995⟩⟩,⟨⟨⟨Z377,Z4092,Z377,Z377⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2154 98),Z3614⟩,⟨(R Z560 u67 67),Z1341,(R (R Z2379 u112 112) u126 126),Z3823⟩,⟨(R (R Z749 u31 31) u47 47),Z1659,Z2762,Z3941⟩,⟨Z952,(R u34 Z1916 34),Z3327,(R Z4015 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4037,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1009 82),(R (R (R u39 Z1984 39) u47 47) u55 55),Z3452⟩,⟨⟨(R u65 Z434 65),Z4126,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1211,(R (R Z2222 u111 111) u123 123),Z3665⟩,⟨Z622,Z1411,(R u34 (R u18 Z2560 18) 34),Z3874⟩,⟨Z790,(R u98 Z1740 98),(R u59 Z2927 59),Z3963⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z4056 u112 112),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,Z1058,Z2070,Z3500⟩,⟨⟨Z489,Z4144,Z489,Z489⟩,Z1267,(R (R Z2297 u47 47) u61 61),Z3735⟩,⟨Z651,Z1490,(R (R Z2641 u119 119) u123 123),Z3907⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1803 34),(R Z3016 u126 126),Z3981⟩⟩,⟨⟨⟨(R u39 Z310 39),(R (R Z4075 u96 96) u120 120),(R u39 Z310 39),(R u39 Z310 39)⟩,(R u82 Z1108 82),Z2117,Z3560⟩,⟨⟨Z536,(R Z4166 u126 126),Z536,Z536⟩,(R u18 Z1303 18),Z2332,Z3793⟩,⟨Z713,Z1525,(R (R Z2726 u55 55) u61 61),Z3926⟩,⟨(R u82 Z909 82),(R u39 Z1866 39),(R u124 (R Z3121 u123 123) 124),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z400,(R Z4096 u120 120),Z400,Z400⟩,Z1161,Z2170,Z3618⟩,⟨Z581,(R u59 Z1356 59),(R (R Z2456 u47 47) u64 64),Z3829⟩,⟨(R Z772 u111 111),(R u34 (R u1 Z1669 1) 34),Z2778,Z3945⟩,⟨(R Z967 u67 67),(R u98 Z1932 98),Z3339,(R Z4019 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4042,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1025,(R u39 Z2016 39),Z3462⟩,⟨⟨(R u65 Z443 65),Z4130,(R u65 Z443 65),(R u65 Z443 65)⟩,(R (R Z1234 u96 96) u120 120),Z2230,Z3682⟩,⟨Z631,(R u124 Z1429 124),(R u98 (R u82 Z2586 82) 98),Z3879⟩,⟨Z794,(R u39 Z1751 39),Z2948,Z3967⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4060,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1074 u69 69),Z2091,Z3519⟩,⟨⟨(R Z510 u66 66),Z4148,(R Z510 u66 66),(R Z510 u66 66)⟩,Z1274,(R (R Z2302 u47 47) u61 61),Z3756⟩,⟨Z660,(R (R Z1499 u95 95) u125 125),Z2647,Z3912⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1814 34),(R u63 (R u59 Z3035 59) 63),Z3985⟩⟩,⟨⟨⟨(R u39 Z318 39),Z4082,(R u39 Z318 39),(R u39 Z318 39)⟩,(R u82 Z1115 82),(R u34 Z2128 34),Z3589⟩,⟨Z544,(R u82 Z1319 82),Z2341,Z3801⟩,⟨Z720,(R (R Z1552 u96 96) u126 126),(R (R Z2748 u119 119) u125 125),(R Z3931 u112 112)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1886,(R (R Z3200 u61 61) u64 64),Z4005⟩⟩,⟨⟨⟨Z405,(R Z4102 u126 126),Z405,Z405⟩,(R (R Z1180 u95 95) u119 119),(R u59 Z2184 59),Z3633⟩,⟨Z590,Z1370,(R Z2461 u64 64),Z3847⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1695 65) 98),Z2875,Z3950⟩,⟨(R u18 Z974 18),(R u98 Z1942 98),Z3373,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4046 u120 120),(R u1 Z102 1),(R u1 Z102 1)⟩,Z1038,(R u39 Z2021 39),Z3467⟩,⟨⟨(R u65 Z450 65),(R Z4135 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,Z1247,(R u124 Z2252 124),Z3697⟩,⟨Z637,Z1447,(R u59 Z2602 59),Z3897⟩,⟨Z804,(R u39 Z1764 39),(R (R Z2961 u123 123) u125 125),(R Z3972 u112 112)⟩⟩,⟨⟨⟨Z247,(R Z4065 u96 96),Z247,Z247⟩,(R u18 Z1081 18),Z2100,Z3536⟩,⟨⟨Z517,(R Z4154 u120 120),Z517,Z517⟩,Z1285,(R (R Z2323 u111 111) u125 125),Z3761⟩,⟨(R Z669 u69 69),Z1503,(R u124 Z2681 124),(R Z3917 u126 126)⟩,⟨(R u18 Z887 18),(R u98 Z1827 98),(R u128 (R u124 Z3108 124) 128),Z3989⟩⟩,⟨⟨⟨(R (R (R Z349 u67 67) u69 69) u103 103),(R Z4086 u112 112),(R (R (R Z349 u67 67) u69 69) u103 103),(R (R (R Z349 u67 67) u69 69) u103 103)⟩,Z1126,(R u98 Z2145 98),Z3596⟩,⟨Z551,(R u82 Z1329 82),Z2362,Z3809⟩,⟨Z726,(R (R Z1628 u31 31) u64 64),Z2753,(R Z3936 u120 120)⟩,⟨Z935,Z1905,Z3319,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z415 1),Z4117,(R u1 Z415 1),(R u1 Z415 1)⟩,Z1187,Z2198,Z3641⟩,⟨Z614,(R (R Z1390 u95 95) u123 123),Z2512,Z3852⟩,⟨Z780,(R u34 (R Z1729 u2 2) 34),(R (R Z2883 u55 55) u64 64),Z3954⟩,⟨(R u18 Z985 18),(R u98 Z1949 98),Z3417,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4034,(R u1 Z11 1),(R u1 Z11 1)⟩,(R u82 Z1000 82),(R (R (R u39 Z1979 39) u47 47) u55 55),Z3445⟩,⟨⟨(R u1 Z424 1),(R Z4123 u126 126),(R u1 Z424 1),(R u1 Z424 1)⟩,Z1200,(R (R Z2219 u111 111) u123 123),Z3654⟩,⟨Z619,Z1399,Z2539,Z3866⟩,⟨Z786,(R u98 Z1736 98),(R u59 Z2916 59),(R Z3960 u126 126)⟩⟩,⟨⟨⟨Z184,Z4052,Z184,Z184⟩,Z1048,(R (R (R Z2061 u103 103) u112 112) u120 120),Z3495⟩,⟨⟨(R Z484 u2 2),Z4141,(R Z484 u2 2),(R Z484 u2 2)⟩,Z1262,Z2276,Z3726⟩,⟨Z647,(R (R Z1473 u31 31) u61 61),Z2624,(R Z3903 u96 96)⟩,⟨(R (R Z829 u96 96) u112 112),Z1799,(R Z2989 u60 60),(R Z3977 u120 120)⟩⟩,⟨⟨⟨Z300,(R Z4072 u96 96),Z300,Z300⟩,(R u18 Z1095 18),Z2111,Z3546⟩,⟨⟨Z529,(R Z4161 u126 126),Z529,Z529⟩,(R u18 Z1297 18),Z2329,Z3767⟩,⟨Z701,Z1513,(R (R Z2721 u55 55) u61 61),Z3923⟩,⟨(R u82 Z903 82),Z1852,(R u128 (R u124 Z3115 124) 128),Z3996⟩⟩,⟨⟨⟨Z378,Z4093,Z378,Z378⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2157 98),Z3615⟩,⟨Z565,(R u59 Z1345 59),(R (R Z2381 u112 112) u126 126),Z3826⟩,⟨Z752,(R u34 (R u1 Z1663 1) 34),Z2767,Z3942⟩,⟨Z961,(R u34 Z1917 34),Z3328,(R Z4016 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4039,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1011 82),Z2011,Z3456⟩,⟨⟨(R u65 Z437 65),Z4127,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1214,Z2223,Z3668⟩,⟨Z626,(R Z1418 u60 60),(R u34 (R u18 Z2561 18) 34),Z3875⟩,⟨Z791,(R u98 Z1742 98),(R u59 Z2928 59),Z3964⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4057,(R u1 Z195 1),(R u1 Z195 1)⟩,Z1064,Z2076,Z3505⟩,⟨⟨Z491,(R Z4145 u120 120),Z491,Z491⟩,Z1268,(R Z2298 u47 47),Z3738⟩,⟨Z654,(R (R Z1495 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z3908⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),(R u63 (R u59 Z3029 59) 63),Z3982⟩⟩,⟨⟨⟨Z314,(R Z4076 u96 96),Z314,Z314⟩,(R u82 Z1109 82),(R u34 Z2119 34),Z3572⟩,⟨Z539,(R u18 Z1305 18),Z2333,Z3794⟩,⟨Z716,Z1532,Z2733,Z3927⟩,⟨(R u82 Z910 82),(R u39 Z1867 39),Z3197,(R Z4000 u112 112)⟩⟩,⟨⟨⟨Z401,Z4097,Z401,Z401⟩,Z1167,(R u59 Z2173 59),Z3619⟩,⟨Z586,(R u59 Z1357 59),(R (R Z2458 u47 47) u64 64),Z3830⟩,⟨(R (R Z773 u95 95) u111 111),(R u98 (R u65 Z1689 65) 98),Z2789,(R Z3946 u96 96)⟩,⟨Z970,(R u98 Z1936 98),Z3341,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4043,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1027,(R u39 Z2017 39),Z3463⟩,⟨⟨(R u65 Z446 65),(R Z4132 u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1235,Z2236,Z3684⟩,⟨Z632,(R u124 Z1430 124),(R u98 (R u82 Z2587 82) 98),Z3881⟩,⟨Z795,(R u39 Z1752 39),Z2958,Z3968⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4061 u120 120),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1075 u69 69),Z2093,Z3521⟩,⟨⟨(R Z511 u66 66),(R Z4151 u126 126),(R Z511 u66 66),(R Z511 u66 66)⟩,Z1277,Z2307,Z3758⟩,⟨Z663,Z1500,Z2653,Z3913⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1815 34),(R u63 (R u59 Z3036 59) 63),Z3986⟩⟩,⟨⟨⟨(R u39 Z320 39),Z4083,(R u39 Z320 39),(R u39 Z320 39)⟩,(R u82 Z1119 82),(R u34 Z2131 34),Z3591⟩,⟨Z545,(R u82 Z1323 82),Z2343,Z3803⟩,⟨Z721,Z1617,(R (R Z2750 u119 119) u125 125),Z3933⟩,⟨Z917,(R (R Z1900 u69 69) u103 103),(R (R Z3201 u61 61) u64 64),Z4006⟩⟩,⟨⟨⟨Z406,Z4114,Z406,Z406⟩,(R (R Z1181 u95 95) u119 119),(R u59 Z2186 59),Z3635⟩,⟨Z604,Z1375,Z2488,Z3848⟩,⟨Z777,(R u34 Z1714 34),Z2878,Z3951⟩,⟨(R u18 Z981 18),(R u98 Z1943 98),Z3395,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4047,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1039,Z2025,Z3488⟩,⟨⟨(R u65 Z452 65),(R Z4136 u112 112),(R u65 Z452 65),(R u65 Z452 65)⟩,Z1248,Z2253,Z3703⟩,⟨Z638,Z1455,(R u59 Z2603 59),Z3899⟩,⟨Z805,Z1770,(R (R Z2964 u123 123) u125 125),Z3973⟩⟩,⟨⟨⟨(R Z272 u2 2),(R Z4066 u96 96),(R Z272 u2 2),(R Z272 u2 2)⟩,(R u18 Z1087 18),Z2102,Z3538⟩,⟨⟨Z518,Z4155,Z518,Z518⟩,Z1286,(R Z2324 u111 111),Z3762⟩,⟨(R Z670 u69 69),Z1504,(R u124 Z2682 124),Z3918⟩,⟨(R u18 Z890 18),(R u98 Z1828 98),(R u128 (R u124 Z3109 124) 128),Z3990⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),Z4089,(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,Z1129,(R u98 Z2148 98),Z3602⟩,⟨Z554,(R u82 Z1331 82),Z2364,Z3813⟩,⟨Z735,(R (R Z1629 u31 31) u64 64),Z2755,Z3937⟩,⟨Z941,(R u34 Z1906 34),Z3321,(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z417 1),Z4118,(R u1 Z417 1),(R u1 Z417 1)⟩,Z1190,Z2200,Z3642⟩,⟨Z615,(R (R Z1392 u95 95) u123 123),Z2513,Z3854⟩,⟨Z781,(R u98 Z1730 98),(R (R Z2884 u55 55) u64 64),Z3955⟩,⟨(R u18 Z986 18),(R u98 Z1950 98),Z3420,Z4029⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
