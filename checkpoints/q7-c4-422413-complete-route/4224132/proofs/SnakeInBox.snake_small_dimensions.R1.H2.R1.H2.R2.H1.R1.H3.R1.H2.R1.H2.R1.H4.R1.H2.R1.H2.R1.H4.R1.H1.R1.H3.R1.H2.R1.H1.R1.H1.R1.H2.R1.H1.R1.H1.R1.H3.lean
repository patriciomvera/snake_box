import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s2380489 : Store4 := (node (node (node (node (node (lf 1138823) (lf 9298010295745849426076) (lf 15369109520) (lf 1138823)) (node (lf 14161240211) (lf 16443416787) (lf 136351925076026) (lf 14161240211)) (node (lf 1466531) (lf 66528037642343) (lf 1466531) (lf 1466531)) (node (lf 132504104607917) (lf 942135) (lf 132504104607917) (lf 132504104607917))) (node (node (lf 7305658333200028598407) (lf 13423403142) (lf 100066027552796) (lf 7305658333200028598407)) (node (lf 963870385950048390) (lf 999917328870719638) (lf 136353804124246) (lf 963870385950048390)) (node (lf 819747502366670982) (lf 16980517101) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 133603213598867) (lf 139104127525053) (lf 133603213598867) (lf 133603213598867))) (node (node (lf 13624369291) (lf 14832738507) (lf 1335398) (lf 13624369291)) (node (lf 981886983818403986) (lf 121510733439179) (lf 16241279078) (lf 981886983818403986)) (node (lf 11879686315) (lf 1085498367919587536) (lf 11879686315) (lf 11879686315)) (node (lf 1531963) (lf 3506491) (lf 1531963) (lf 1531963))) (node (node (lf 95667176464518) (lf 132505178579089) (lf 138550143057966) (lf 95667176464518)) (node (lf 532509) (lf 139103053717661) (lf 532509) (lf 532509)) (node (lf 1071953480082866318) (lf 139104933028083) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 106115557187765) (lf 3482023) (lf 106115557187765) (lf 106115557187765)))) (node (node (node (lf 1335435) (lf 12953551024) (lf 85772107743256) (lf 1335435)) (node (lf 117108257235091) (lf 14832803989) (lf 15369502784) (lf 117108257235091)) (node (lf 1417385) (lf 136904835670185) (lf 1417385) (lf 1417385)) (node (lf 132504104607889) (lf 2039929) (lf 132504104607889) (lf 132504104607889))) (node (node (lf 110511187370119) (lf 13490512009) (lf 15369207836) (lf 110511187370119)) (node (lf 972861642219094152) (lf 136903762043081) (lf 14630568026) (lf 972861642219094152)) (node (lf 15637815465) (lf 16980484269) (lf 15637815465) (lf 15637815465)) (node (lf 12685058227) (lf 139104060407996) (lf 12685058227) (lf 12685058227))) (node (node (lf 95118293049483) (lf 15906513101) (lf 100067235512366) (lf 95118293049483)) (node (lf 121508719730843) (lf 999920078253867210) (lf 136355683172466) (lf 121508719730843)) (node (lf 12685025453) (lf 1990771) (lf 12685025453) (lf 12685025453)) (node (lf 1414162721943142426) (lf 3359067) (lf 1414162721943142426) (lf 1414162721943142426))) (node (node (lf 114910844559501) (lf 131955422724240) (lf 117659958689846) (lf 114910844559501)) (node (lf 794649) (lf 1135028616763703452) (lf 794649) (lf 794649)) (node (lf 62126769446959) (lf 134706483601589) (lf 62126769446959) (lf 62126769446959)) (node (lf 103916399665309) (lf 3416479) (lf 103916399665309) (lf 103916399665309)))) (node (node (node (lf 11208302727) (lf 1745097) (lf 105563317338136) (lf 11208302727)) (node (lf 1237015) (lf 122610110881943) (lf 138551351017536) (lf 1237015)) (node (lf 1876141) (lf 16040878251) (lf 1876141) (lf 1876141)) (node (lf 102816619602099) (lf 16712106200) (lf 102816619602099) (lf 102816619602099))) (node (node (lf 900812294115631238) (lf 15638012041) (lf 11678277678) (lf 900812294115631238)) (node (lf 1269787) (lf 136903761928345) (lf 16241279072) (lf 1269787)) (node (lf 11745468587) (lf 16175194287) (lf 11745468587) (lf 11745468587)) (node (lf 16443220149) (lf 3514795) (lf 16443220149) (lf 16443220149))) (node (node (lf 112711552966797) (lf 15906480269) (lf 117659421818926) (lf 112711552966797)) (node (lf 990878240020267148) (lf 999919527894007962) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15906349229) (lf 133605898215603) (lf 15906349229) (lf 15906349229)) (node (lf 103366643826858) (lf 3539291) (lf 103366643826858) (lf 103366643826858))) (node (node (lf 936845489248256140) (lf 133605361377491) (lf 12214648886) (lf 936845489248256140)) (node (lf 6509797401) (lf 14967062742) (lf 6509797401) (lf 6509797401)) (node (lf 97318524526737) (lf 9298262528114529304756) (lf 97318524526737) (lf 97318524526737)) (node (lf 139100906021021) (lf 85771570872336) (lf 139100906021021) (lf 139100906021021)))) (node (node (node (lf 13355835527) (lf 1876181) (lf 133051108442136) (lf 13355835527)) (node (lf 118209782145171) (lf 8191327264458147414166) (lf 15369683030) (lf 118209782145171)) (node (lf 96218610196615) (lf 130857723052202) (lf 96218610196615) (lf 96218610196615)) (node (lf 133602810945683) (lf 1711436585662906428) (lf 133602810945683) (lf 133602810945683))) (node (node (lf 10403045515) (lf 13758980235) (lf 1335374) (lf 10403045515)) (node (lf 120407060603027) (lf 1558296054712647754) (lf 16242221170) (lf 120407060603027)) (node (lf 12550791339) (lf 1657386792527921200) (lf 12550791339) (lf 12550791339)) (node (lf 12282380454) (lf 3408175) (lf 12282380454) (lf 12282380454))) (node (node (lf 5301985295) (lf 62128917192783) (lf 11677777966) (lf 5301985295)) (node (lf 990895282651824268) (lf 121510733455517) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 97318524510375) (lf 1099011914909499570) (lf 97318524510375) (lf 97318524510375)) (node (lf 102816283967642) (lf 3514795) (lf 102816283967642) (lf 102816283967642))) (node (node (lf 10403111059) (lf 981902380739747986) (lf 105565599039546) (lf 10403111059)) (node (lf 6510092313) (lf 1908965) (lf 6510092313) (lf 6510092313)) (node (lf 106114751783057) (lf 991319) (lf 106114751783057) (lf 106114751783057)) (node (lf 139101174472877) (lf 105562780467216) (lf 139101174472877) (lf 139101174472877))))) (node (node (node (node (lf 1204359) (lf 9298023808193998979228) (lf 9664512016) (lf 1204359)) (node (lf 14161436819) (lf 14832836821) (lf 117660629778496) (lf 14161436819)) (node (lf 1859747) (lf 136905372803273) (lf 1859747) (lf 1859747)) (node (lf 132503030833297) (lf 843863) (lf 132503030833297) (lf 132503030833297))) (node (node (lf 84122371432583) (lf 14027399367) (lf 105563585773596) (lf 84122371432583)) (node (lf 119307280507029) (lf 1777753) (lf 138552827412566) (lf 119307280507029)) (node (lf 11879653543) (lf 16175177933) (lf 11879653543) (lf 11879653543)) (node (lf 6863008549520194945170) (lf 139104597410012) (lf 6863008549520194945170) (lf 6863008549520194945170))) (node (node (lf 13624500363) (lf 15906480331) (lf 16241680498) (lf 13624500363)) (node (lf 981886983818403978) (lf 121510733373595) (lf 16643981414) (lf 981886983818403978)) (node (lf 12684992683) (lf 1085498367919587504) (lf 12684992683) (lf 12684992683)) (node (lf 1414163272303001642) (lf 3522875) (lf 1414163272303001642) (lf 1414163272303001642))) (node (node (lf 95667109314694) (lf 132505178546321) (lf 102266795671606) (lf 95667109314694)) (node (lf 794653) (lf 139103053652125) (lf 794653) (lf 794653)) (node (lf 1071953480082833550) (lf 136905641320661) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 106115557187757) (lf 3506545) (lf 106115557187757) (lf 106115557187757)))) (node (node (node (lf 1335443) (lf 1581232) (lf 10939990040) (lf 1335443)) (node (lf 99516339658901) (lf 122610110882003) (lf 12885737536) (lf 99516339658901)) (node (lf 1482921) (lf 1080992018976014504) (lf 1482921) (lf 1482921)) (node (lf 8855234388183685070992) (lf 136905641238745) (lf 8855234388183685070992) (lf 8855234388183685070992))) (node (node (lf 92919001391241) (lf 14564335817) (lf 10469818396) (lf 92919001391241)) (node (lf 118757524684948) (lf 119311441666201) (lf 136354072559706) (lf 118757524684948)) (node (lf 15637749897) (lf 15906480301) (lf 15637749897) (lf 15637749897)) (node (lf 12148170901) (lf 1958111) (lf 12148170901) (lf 12148170901))) (node (node (lf 112710479093899) (lf 14027432077) (lf 102266258800686) (lf 112710479093899)) (node (lf 103914386137229) (lf 8191345281055680184474) (lf 138555109113976) (lf 103914386137229)) (node (lf 11879686285) (lf 134706483716307) (lf 11879686285) (lf 11879686285)) (node (lf 103916399648939) (lf 3391835) (lf 103916399648939) (lf 103916399648939))) (node (node (lf 792713258540826760) (lf 1728595) (lf 119858981978166) (lf 792713258540826760)) (node (lf 532497) (lf 1135028616763637916) (lf 532497) (lf 532497)) (node (lf 62125695688721) (lf 139104933028053) (lf 62125695688721) (lf 62125695688721)) (node (lf 139100906021045) (lf 3539325) (lf 139100906021045) (lf 139100906021045)))) (node (node (node (lf 13355786375) (lf 1876169) (lf 10201333784) (lf 13355786375)) (node (lf 118207768879251) (lf 122609976631495) (lf 786510) (lf 118207768879251)) (node (lf 1876149) (lf 16040681643) (lf 1876149) (lf 1876149)) (node (lf 133602945179827) (lf 16712007896) (lf 133602945179827) (lf 133602945179827))) (node (node (lf 900812294652502150) (lf 8560262142083443769480) (lf 12215148598) (lf 900812294652502150)) (node (lf 6107144219) (lf 977398781112287384) (lf 16643981408) (lf 6107144219)) (node (lf 102815948431499) (lf 1958063) (lf 102815948431499) (lf 102815948431499)) (node (lf 16443154581) (lf 3547567) (lf 16443154581) (lf 16443154581))) (node (node (lf 1171471) (lf 1504246261309063238) (lf 119858445107246) (lf 1171471)) (node (lf 990895282651873428) (lf 1810525) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 15906218125) (lf 134156727894226) (lf 15906218125) (lf 15906218125)) (node (lf 103366643826842) (lf 3375457) (lf 103366643826842) (lf 103366643826842))) (node (node (lf 936845489248256136) (lf 120410953375891) (lf 131953610063926) (lf 936845489248256136)) (node (lf 6509797393) (lf 1585320401323098192) (lf 6509797393) (lf 6509797393)) (node (lf 106114751783081) (lf 9298276040562678857908) (lf 106114751783081) (lf 106114751783081)) (node (lf 106115557138589) (lf 10939924496) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 11208417415) (lf 125358554317000) (lf 136349643374616) (lf 11208417415)) (node (lf 118209782145159) (lf 999917878962176150) (lf 14362132566) (lf 118209782145159)) (node (lf 100616656707719) (lf 129757540335786) (lf 100616656707719) (lf 100616656707719)) (node (lf 102816619585683) (lf 139104664527069) (lf 102816619585683) (lf 102816619585683))) (node (node (lf 11476787339) (lf 14698504331) (lf 14362632278) (lf 11476787339)) (node (lf 102814874558603) (lf 1558296054712647706) (lf 16644874360) (lf 102814874558603)) (node (lf 11745452171) (lf 1657386792259289136) (lf 11745452171) (lf 11745452171)) (node (lf 12282380438) (lf 3522863) (lf 12282380438) (lf 12282380438))) (node (node (lf 96216999387275) (lf 53331750412305) (lf 131953073193006) (lf 96216999387275)) (node (lf 157231907782670) (lf 139103053766861) (lf 157231907782670) (lf 157231907782670)) (node (lf 97318524477583) (lf 133605831098546) (lf 97318524477583) (lf 97318524477583)) (node (lf 1548349) (lf 3375473) (lf 1548349) (lf 1548349))) (node (node (lf 12013723795) (lf 1089990970819895442) (lf 12483035194) (lf 12013723795)) (node (lf 6510092305) (lf 1941733) (lf 6510092305) (lf 6510092305)) (node (lf 132504104607919) (lf 991287) (lf 132504104607919) (lf 132504104607919)) (node (lf 139101174472861) (lf 9664315408) (lf 139101174472861) (lf 139101174472861))))) (node (node (node (node (lf 1335431) (lf 12953551024) (lf 136349106503696) (lf 1335431)) (node (lf 7748434236364146507923) (lf 16443449557) (lf 119859653066816) (lf 7748434236364146507923)) (node (lf 1384611) (lf 136905372803241) (lf 1384611) (lf 1384611)) (node (lf 106114751733905) (lf 843831) (lf 106114751733905) (lf 106114751733905))) (node (node (lf 92918464454791) (lf 14564270279) (lf 117658213859356) (lf 92918464454791)) (node (lf 119307280490633) (lf 136903762043093) (lf 14630518874) (lf 119307280490633)) (node (lf 15637749927) (lf 16175177901) (lf 15637749927) (lf 15637749927)) (node (lf 8929043885775664726162) (lf 139104597409980) (lf 8929043885775664726162) (lf 8929043885775664726162))) (node (node (lf 7453250302387237781643) (lf 13758980237) (lf 16644333688) (lf 7453250302387237781643)) (node (lf 981886983751221386) (lf 122610245066955) (lf 16912449638) (lf 981886983751221386)) (node (lf 11611234445) (lf 1085498367919390896) (lf 11611234445) (lf 11611234445)) (node (lf 1414163272303001626) (lf 3408207) (lf 1414163272303001626) (lf 1414163272303001626))) (node (node (lf 97316511015053) (lf 131955422757064) (lf 105565330604086) (lf 97316511015053)) (node (lf 204817) (lf 1135028616763703500) (lf 204817) (lf 204817)) (node (lf 1071952929991475342) (lf 136905641320629) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 106115557187741) (lf 3375485) (lf 106115557187741) (lf 106115557187741)))) (node (node (node (lf 89070240874630) (lf 12953551024) (lf 95667712540696) (lf 89070240874630)) (node (lf 954862087250813074) (lf 119311441748167) (lf 133053792796736) (lf 954862087250813074)) (node (lf 1876137) (lf 16040960227) (lf 1876137) (lf 1876137)) (node (lf 1466419) (lf 136905574121688) (lf 1466419) (lf 1466419))) (node (node (lf 110511187435657) (lf 15638077641) (lf 136349911810076) (lf 110511187435657)) (node (lf 118757524684936) (lf 136903762043033) (lf 1876064) (lf 118757524684936)) (node (lf 1400875) (lf 9298240007367613317292) (lf 1400875) (lf 1400875)) (node (lf 16443154611) (lf 1949918) (lf 16443154611) (lf 16443154611))) (node (node (lf 95118293082253) (lf 15906611405) (lf 105564793733166) (lf 95118293082253)) (node (lf 121508719730837) (lf 999920078253867162) (lf 121508719730837) (lf 121508719730837)) (node (lf 15906250925) (lf 134706483716275) (lf 15906250925) (lf 15906250925)) (node (lf 103916399648923) (lf 3473755) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 936828446616682632) (lf 133605092925651) (lf 12214599734) (lf 936828446616682632)) (node (lf 794641) (lf 1135028616360984732) (lf 794641) (lf 794641)) (node (lf 62126769446929) (lf 139104933028021) (lf 62126769446929) (lf 62126769446929)) (node (lf 103916399599773) (lf 3383707) (lf 103916399599773) (lf 103916399599773)))) (node (node (node (lf 10134610055) (lf 1745101) (lf 15369175064) (lf 10134610055)) (node (lf 118207768879239) (lf 122609976631447) (lf 835662) (lf 118207768879239)) (node (lf 1026919682631073954) (lf 130857723248842) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 102816485367955) (lf 2072701) (lf 102816485367955) (lf 102816485367955))) (node (node (lf 10403029131) (lf 1663051) (lf 12483584058) (lf 10403029131)) (node (lf 6107389979) (lf 1117012018828214424) (lf 16912449632) (lf 6107389979)) (node (lf 12550774955) (lf 1974385) (lf 12550774955) (lf 12550774955)) (node (lf 1499191) (lf 3408159) (lf 1499191) (lf 1499191))) (node (node (lf 3154255887) (lf 1504246261309063182) (lf 11677728814) (lf 3154255887)) (node (lf 990895282651873420) (lf 68725987057755) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1433647) (lf 134156727894194) (lf 1433647) (lf 1433647)) (node (lf 103366643761306) (lf 3408225) (lf 103366643761306) (lf 103366643761306))) (node (node (lf 936845489248239752) (lf 133605092909203) (lf 133053121708086) (lf 936845489248239752)) (node (lf 4362280977) (lf 133056209641634) (lf 4362280977) (lf 4362280977)) (node (lf 97318524493969) (lf 991347) (lf 97318524493969) (lf 97318524493969)) (node (lf 139101174472885) (lf 95667175669776) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 13355901063) (lf 1630279) (lf 138548666662936) (lf 13355901063)) (node (lf 819738705199775878) (lf 972895731106496662) (lf 131955757547606) (lf 819738705199775878)) (node (lf 100617059360903) (lf 130857051963562) (lf 100617059360903) (lf 100617059360903)) (node (lf 133603213631667) (lf 139104664527037) (lf 133603213631667) (lf 133603213631667))) (node (node (lf 13624270987) (lf 119860459298954) (lf 14631067738) (lf 13624270987)) (node (lf 120407060603019) (lf 1558296054712582170) (lf 16913309820) (lf 120407060603019)) (node (lf 12550758539) (lf 132507057856721) (lf 12550758539) (lf 12550758539)) (node (lf 12282282134) (lf 3359035) (lf 12282282134) (lf 12282282134))) (node (node (lf 96216999387271) (lf 62127843434513) (lf 133052584837166) (lf 96216999387271)) (node (lf 237593) (lf 121510733389981) (lf 237593) (lf 237593)) (node (lf 131403519221927) (lf 2007157) (lf 131403519221927) (lf 131403519221927)) (node (lf 68723839311931) (lf 3408241) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 14161207443) (lf 14564368595) (lf 15369453626) (lf 14161207443)) (node (lf 1368227) (lf 2007269) (lf 1368227) (lf 1368227)) (node (lf 132503030849681) (lf 942183) (lf 132503030849681) (lf 132503030849681)) (node (lf 139100905971869) (lf 117657408552976) (lf 139100905971869) (lf 139100905971869))))) (node (node (node (node (lf 1204363) (lf 1581244) (lf 138548129792016) (lf 1204363)) (node (lf 86321931657363) (lf 16443482325) (lf 12885688384) (lf 86321931657363)) (node (lf 1417379) (lf 132506789159081) (lf 1417379) (lf 1417379)) (node (lf 132504104607913) (lf 712759) (lf 132504104607913) (lf 132504104607913))) (node (node (lf 92919001325703) (lf 15638012103) (lf 10469769244) (lf 92919001325703)) (node (lf 84122707067016) (lf 119311441764505) (lf 15369715802) (lf 84122707067016)) (node (lf 11879653513) (lf 16980484301) (lf 11879653513) (lf 11879653513)) (node (lf 8929061900174174208146) (lf 139104597278908) (lf 8929061900174174208146) (lf 8929061900174174208146))) (node (node (lf 86321394720907) (lf 14832771277) (lf 16912769148) (lf 86321394720907)) (node (lf 103914386186389) (lf 122610245001371) (lf 133057014022256) (lf 103914386186389)) (node (lf 15906218155) (lf 1085498367650955440) (lf 15906218155) (lf 15906218155)) (node (lf 1414163272302936090) (lf 3457359) (lf 1414163272302936090) (lf 1414163272302936090))) (node (node (lf 114910844559503) (lf 114912656949392) (lf 12214452278) (lf 114910844559503)) (node (lf 532505) (lf 995415378645057692) (lf 532505) (lf 532505)) (node (lf 1450033) (lf 139104664576213) (lf 1450033) (lf 1450033)) (node (lf 139101174472891) (lf 3391869) (lf 139101174472891) (lf 139101174472891)))) (node (node (node (lf 9597689991) (lf 1679561) (lf 100065759117336) (lf 9597689991)) (node (lf 954862087519248530) (lf 119311441748119) (lf 136352327729216) (lf 954862087519248530)) (node (lf 1482925) (lf 15906660523) (lf 1482925) (lf 1482925)) (node (lf 63225878470707) (lf 16712106216) (lf 63225878470707) (lf 63225878470707))) (node (node (lf 110512261177481) (lf 15638143177) (lf 138548935098396) (lf 110512261177481)) (node (lf 118757524668552) (lf 136903762026649) (lf 835680) (lf 118757524668552)) (node (lf 96218878664843) (lf 1974511) (lf 96218878664843) (lf 96218878664843)) (node (lf 12685058197) (lf 3482023) (lf 12685058197) (lf 12685058197))) (node (node (lf 112710479126669) (lf 14832738445) (lf 11677581358) (lf 112710479126669)) (node (lf 846763051944411276) (lf 999920078253801626) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12684992653) (lf 134706483585203) (lf 12684992653) (lf 12684992653)) (node (lf 102816351084699) (lf 3490139) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 7674638247921714299016) (lf 118211795902611) (lf 15369420854) (lf 7674638247921714299016)) (node (lf 794689) (lf 14967070935) (lf 794689) (lf 794689)) (node (lf 106114751783085) (lf 9150688575524852891828) (lf 106114751783085) (lf 106114751783085)) (node (lf 139100906021037) (lf 83572547584016) (lf 139100906021037) (lf 139100906021037)))) (node (node (node (lf 11208351879) (lf 1876173) (lf 10201382936) (lf 11208351879)) (node (lf 118209782161559) (lf 999917878962176198) (lf 14362083414) (lf 118209782161559)) (node (lf 100617059377319) (lf 130857723248810) (lf 100617059377319) (lf 100617059377319)) (node (lf 133603213615283) (lf 1711436585663037532) (lf 133603213615283) (lf 133603213615283))) (node (node (lf 11476770955) (lf 14698520779) (lf 12886237248) (lf 11476770955)) (node (lf 102814874558611) (lf 1794139) (lf 1876070) (lf 102814874558611)) (node (lf 11611234443) (lf 1657386792527921232) (lf 11611234443) (lf 11611234443)) (node (lf 100617327796375) (lf 3359023) (lf 100617327796375) (lf 100617327796375))) (node (node (lf 5301739535) (lf 1712209) (lf 15369355310) (lf 5301739535)) (node (lf 8117414155484147122316) (lf 68725718605853) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1360113478899417102) (lf 134156727763122) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 846779546229620890) (lf 3490145) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 10403094675) (lf 1089990970954121427) (lf 136351656640566) (lf 10403094675)) (node (lf 6509764625) (lf 1876195) (lf 6509764625) (lf 6509764625)) (node (lf 132503030849705) (lf 991335) (lf 132503030849705) (lf 132503030849705)) (node (lf 106115557073053) (lf 100065222246416) (lf 106115557073053) (lf 106115557073053)))) (node (node (node (lf 13356032135) (lf 118210990497927) (lf 10940022812) (lf 13356032135)) (node (lf 963853893275631750) (lf 999917878962077846) (lf 133055269191766) (lf 963853893275631750)) (node (lf 783718705347707014) (lf 1941613) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 133602945163411) (lf 139104664395965) (lf 133602945163411) (lf 133602945163411))) (node (node (lf 11476885643) (lf 14027432139) (lf 1335392) (lf 11476885643)) (node (lf 981870491076804746) (lf 122610379350219) (lf 16107044966) (lf 981870491076804746)) (node (lf 6862972516324592599178) (lf 132507057856689) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 100617260679318) (lf 3391803) (lf 100617260679318) (lf 100617260679318))) (node (node (lf 95667176464522) (lf 62128917192721) (lf 136351119769646) (lf 95667176464522)) (node (lf 237585) (lf 139103053766813) (lf 237585) (lf 237585)) (node (lf 1071953480082866342) (lf 68727597867123) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 68723570860061) (lf 3457393) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 12013756563) (lf 14832804051) (lf 12483084346) (lf 12013756563)) (node (lf 1400995) (lf 1908841) (lf 1400995) (lf 1400995)) (node (lf 106114751766673) (lf 942167) (lf 106114751766673) (lf 106114751766673)) (node (lf 9298023808194401697964) (lf 9664462864) (lf 9298023808194401697964) (lf 9298023808194401697964))))))
set_option maxRecDepth 65536 in
private def p2380489 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5ae0b5816d0899 0x5ac1fa816907f1 0x5b612c825282d7 0x86a129c22b0435) (w 0xfb41db44cd8556 0x133e1f683bc876f 0x4e40b244d187a6 0x13561db83da89a7)) (q (w 0x126a26bc095053d 0x11da26cc37706f2 0x11a21bcc379070e 0x12861bc84a106f6) (w 0x136e1bb837b08e1 0x136c23b83850985 0x3bc07583fe89b7 0x4040d0800c89bb))) (q (q (w 0x138600f811e89bf 0x138e0b0803d0631 0xd5a272c2ad0725 0xf841e344e786c2) (w 0xf860c3820a878f 0xf02274c3ed0791 0xfa41df43b18762 0xec61d883ce877f)) (q (w 0x321e0c43d0019 0x10dc00643cf888e 0x10f621f800c886f 0x133221ac4350019) (w 0x1c060443f854e 0x6340e240c18186 0xbec17e83a28187 0x10ce219800c899b)))) (q (q (q (w 0x5821ddc3b30775 0x5bc104412f825e 0x13b61f483e689d7 0x452277c2ad0721) (w 0x10ec08a44f1824a 0xbf41d2443b8932 0x111c08a449985f6 0xd841c84447897a)) (q (w 0x8140a081d0897b 0xd9427844f383c6 0x3f41c8839305fa 0x74c01f81d089e3) (w 0x13de09c831889eb 0x13e6236837b0965 0xf2a27dc36106a9 0xd841c644fd87d2))) (q (q (w 0xa24066808e89ff 0x6a40dc408f835e 0x6be218800c819b 0x342144c4390019) (w 0xbf41a9443985ba 0x9bc14d450185ee 0x3f408f4503854e 0xe0c1be849e823f)) (q (w 0xbe417e838e893f 0x8ac11783468a0b 0xebe1d783de868f 0xf7e0a181510631) (w 0x1aa19cc4d50671 0xf0a01bc0370076 0xbdc17a43b38766 0x133c1f242f58206))))) (q (q (q (q (w 0xfc020831c8787 0xec01e831c899f 0x141e190831689ab 0xa6219cc33902ad) (w 0x58214cc43f0126 0x712284c1430292 0x9c4168450b831e 0x143e141821a8a1b)) (q (w 0x32288c1290725 0x414006440b8816 0x144e17f838e820b 0x81a28ac19d03b1) (w 0x86a28bc20b0292 0xbaa017c10d005e 0xf8a086c2e9042a 0x6740dd42e987b2))) (q (q (w 0xf66138829a85d7 0xe321f1c43f09ad 0xa6a26bc3090552 0x3228cc2a1044a) (w 0xb3228dc0990136 0xd6a28ec2d10482 0x3c019451f833a 0xf5a007c07500e2)) (q (w 0x6741aa407185d2 0x11241c2845885d3 0xd8c152839087af 0x148e1c284488a43) (w 0x1162292c13d0a29 0x1484293c45f06ee 0x14ae0c2820a8a53 0x47a296c38308a1)))) (q (q (q (w 0x14a4296452f8246 0x14b422c452988b2 0x14ce1bb845e8a63 0x81a29ac2210539) (w 0x7ec103453783ca 0x14ee09e84de8a73 0xa6a29ec221052d 0xbca29fc297003a)) (q (w 0xe4a038c33700e2 0xcdc17982ff0546 0x14f22a0c44f04b2 0x3a4206453d8a7e) (w 0x1c2206c297055a 0x1502038c2a30a26 0xf9c1f483d507ba 0xd4c1ae8373072e))) (q (q (w 0xe42289c45708c2 0x964299807180e2 0x64c289834d089e 0x116422d831f07ae) (w 0xc9c23082d50646 0x144e22b85290436 0xbfc180839308bd 0x96417983370546)) (q (w 0xfa41ea83dd089e 0xd5c1ae839707ce 0x116c18f82d50a26 0xc9c230832308b2) (w 0xc0622b85290436 0x6ec19bc01b023d 0x42c19b43dd8372 0x115219bc1b90376)))))) (q (q (q (q (q (w 0xbbc29643018602 0xc0422982c90a27 0x86c22c824d0486 0x1c2180c4570a52) (w 0xa8c1794071869e 0xfa40dc84f107aa 0xd541ae839707ce 0xc34227825900e2)) (q (w 0xeb422d8301063e 0xcac23082d507ae 0x9b42964071864e 0x115c038830d8436) (w 0x116429984590602 0xc8c186407188aa 0x1164180845700e2 0x114c138852c80e3))) (q (q (w 0x1c622c830100e2 0xa2c1c8834f0375 0x114422f8449052a 0xc041c18377070a) (w 0x1132038c07108b2 0x6ea180c0ef0412 0x740de430d80fa 0x148c2068221003e)) (q (w 0x26c0de401d88b2 0xe5e05a844a8657 0x11521ebc3610745 0x6340dd401d803a) (w 0xbac22580b50392 0xe1422482ef08a6 0x6f20e4c12d08b2 0xa8c14e8221003e)))) (q (q (q (w 0xef41f683d305e6 0x11641c284490392 0xbbc229845505aa 0x72627881b8803f) (w 0x146c1c88137069a 0xc5418c801f0522 0x9641d580710862 0x112422d8455089e)) (q (w 0xa7200fc459070a 0xbcc0b682a3043a 0xfb41f483d3078a 0x2d415e83c90796) (w 0x8e428d82eb0896 0x10c416a801f046a 0x113c12c82ef08a6 0xe14224845b08aa))) (q (q (w 0x13440e1401f88b2 0xc6422582f3025a 0x76c0c6819d0546 0xd5c1c882d30482) (w 0x11841b083d7074a 0x1c41c28449003e 0x113c12c83ab08b2 0x86c00e845b08aa)) (q (w 0x7622c852d08ae 0xd5a00fc1250615 0x6f20b6c3650326 0x6b41b941c3803e) (w 0x14ca10ec35306b6 0xd1200ec459003a 0xcbc1d643bd84c2 0xf2607683f4878b))))) (q (q (q (q (w 0xd1418281150306 0xcbc22b84310682 0xf2c13083c88797 0x741c2844902da) (w 0x116422b80710436 0x7622c853308aa 0xfd2130c2a50a79 0x3bc076844d0312)) (q (w 0x7413085308793 0x76290801c84c3 0x7415b82f104c1 0x742898452803b) (w 0x8f200ec45904c2 0x98618b83150086 0x7622c801d0a65 0x6ec28d81370391))) (q (q (w 0xddc1c2845f0892 0x6e20e4c4590862 0x69a1e5c1bb0036 0xbf41b741a78202) (w 0xdc617e837086df 0x4fa0d2c1010349 0x3f4090413f81fe 0x68e08081a28243)) (q (w 0xc2a1b9c2fd06e5 0xbec196430b85f2 0xf4e177850c865b 0x140a1f3c0fd09c1) (w 0x3f400643e98126 0x40e081800c81fb 0x3207fc0ff0019 0x41c00641018202)))) (q (q (q (w 0xfb6220800c820f 0x32206c4430019 0x1114006441f883e 0x361f9800c8863) (w 0x452002c0050229 0x2c08a40098012 0x2400281008017 0xfce1268344822b)) (q (w 0x11061aa828106b5 0x9e2221c07d04f1 0x140d742798106 0xd5a222c0090016) (w 0x79c1d4445f84d6 0x26404d81ae89a3 0x13c609181b889c3 0x62a281c01701f9))) (q (q (w 0x143610582070292 0x604289c1e30411 0x2cc16b82ba8a37 0xb5e041830c8167) (w 0x1112186c0190541 0xb8c10d444588ae 0x4ac05642e185c2 0x14a614583ac8a47)) (q (w 0xa7c14b807d04f5 0x14ce0c4820880fb 0x15061a2822d0685 0xd9e1b3826d06a5) (w 0xc522a1c097053d 0x222a2c323046e 0x914036454783e6 0x152e0f381d48a93))))))) (q (q (q (q (q (q (w 0xdca2a6c33706e5 0x8ec1e9454f8362 0x4f405d81d48aa3 0xd5c05880c28aa7) (w 0x6740dc4555859a 0xb7416c821a8aaf 0x15660c4820a85b3 0xa9615482a50435)) (q (w 0xabe15882af0435 0x94a158c37d08b1 0xe42129c283048e 0xc9c10d455b86e2) (w 0x157e1b6838e8abb 0x158619481ef0751 0x7440ea807f0349 0x15960d883708ac7))) (q (q (w 0x2b22b3c3050725 0xc2422245698056 0xac6158845c8ad7 0xa3c294832f0385) (w 0xe0c1c284510892 0x8bc00e845708b2 0x6ec1a7838e8387 0x1124154801d051e)) (q (w 0x11641c18451070a 0x114615885270386 0x740b681370ad5 0xa720b6c29509c2) (w 0x6ea22ec01d044e 0xeb40b6845d06a2 0x112c29284e082db 0x9ac05880b508ba)))) (q (q (q (w 0x113215ec2b9057a 0xcec0b380ef0416 0xaf41a8c3cd075e 0x89c14b42bd85fe) (w 0x96415e43af803a 0xf241de83f4857b 0xe4202bc25500ae 0x5b418c425586ca)) (q (w 0xaf40b6c235062a 0xd140c183f4846b 0x15a0c1c25704b6 0x5b415c83cd078e) (w 0x9ac136821b0306 0xc141818445003a 0x95422b823508b6 0x5340a88300803b))) (q (q (w 0x1c41078303065a 0x112423082d5003a 0x145200ec459070a 0xe14224819d0392) (w 0xaec058839708b2 0x9641d7826b06a2 0x741d5832f08b6 0xbfc23082d508a2)) (q (w 0x116429685270562 0x67409a81d0803b 0x149c00e839280af 0xbbc1d7401d88a2) (w 0x114c1c9853104e2 0x11542938451003a 0x70c1c7401d8562 0x741b0839106c2))))) (q (q (q (q (w 0xb2200ec5270562 0xf5a0b6c24d0486 0x5b4152418385b6 0x86a0b6c27105de) (w 0x6740e941c3848e 0xa940b681828393 0x60e026806a82db 0xf5c1d281f105cd)) (q (w 0x9e41aa423586c2 0x4a4185425b86a6 0x226044808484f3 0xb9a158c35f0731) (w 0x90428742b98422 0xb6e0f38206857b 0xc0613a80990535 0xc0e136836306a5))) (q (q (w 0x7621a8c1a90345 0x9f413d435f8342 0xebe1d881c6872f 0xdc200ec01d089d) (w 0x5821d8c38f050a 0x10ca1e3c05b0276 0x14237800b0012 0xa1413e83528793)) (q (w 0xfd602e8162879b 0x8f2221c27d0885 0x111618e83170486 0x11b21e4c46f0791) (w 0x7cc103444981d2 0x7dc0f983c88897 0x35403b80d8889b 0x4ac118800e80ef)))) (q (q (q (w 0x8bc10d400f80ea 0x65c1b28354889f 0x75403f81d088a3 0x99e11f826688a7) (w 0xa7a22ac1a90405 0x1ec0804397872e 0xb3c13f81c288b3 0x89411041c385a2)) (q (w 0xd6a168c2a10536 0x6b41ad445b84e2 0xd6a22ec27106a6 0x1176138845d0346) (w 0x59607f80fd02c9 0xb9a230c30b071d 0x13861d383a5049a 0x1592293c5050975))) (q (q (w 0x93418d439f873e 0xcb2294c237059e 0x113c1c7452d82a2 0x14c60d18113089f) (w 0x6a418d81cb0345 0xc9c1d183a50482 0xb040e5831a8acb 0x113a160c3a3074a)) (q (w 0xd541a980830aca 0x8d2227c3cd06c2 0x44c17d81a30582 0x20c2b283cd089e) (w 0xe441b0835506a6 0x90c18e423586c2 0xa2c12d4243862e 0xd4c1898237075a)))))) (q (q (q (q (q (w 0x5a419c42c1879a 0x120c1c1848a8627 0x12fa189c3130673 0xc4c227c49d0706) (w 0xfea24ec06f00a6 0xc4c02ac05900aa 0x944038849d089e 0xeb418a828b063e)) (q (w 0xd4c1e6821b05fe 0xc2c094812b05f2 0x1cc02a4071845e 0xe14232405580a6) (w 0x2cc21343138916 0xcec12c84b5094a 0xee41db84fd07b6 0x2ce189816902ae))) (q (q (w 0x5a623383850929 0xe1425740b38166 0x33a1dcc46d063f 0xf4c04680b3009e) (w 0x93c03a444f855a 0x9ac227825b059e 0x42c17f83550106 0xc2c095812900aa)) (q (w 0xd4c1e6822f0436 0x9641fd444f85f2 0xcea12fc33b04be 0x97c24983ff04ba) (w 0x5ac0ab83b707b6 0x7402a82ff089e 0x8bc185812b0252 0x11cc1c284be80ab)))) (q (q (q (w 0x1c41d5805502d7 0x73c0e582050582 0x86c11a812d0272 0x68c09482f9079a) (w 0x20c117830b0216 0x80a02ac35506a6 0x944038c0d10416 0x9140384203849a)) (q (w 0x234101831b0482 0x14a40ea825b055a 0x68c0948109046a 0xd54041830b0216) (w 0x8bc10d82430756 0x1c617c8353079a 0x17c05f804f00e9 0x137418942038072))) (q (q (w 0xd4c041820300e6 0x3b41fc420386aa 0x1d412ec4dd090e 0x8dc18d825104bf) (w 0x734102812b0406 0x20c08581a300e2 0xccc185812906aa 0x8bc10d80550486)) (q (w 0x15617c8353079a 0x1c61c1838508d1 0x1c424d838708e1 0x15602a838e80e3) (w 0xb1418a824904c9 0xd4c1d5828b04b6 0x68a101c22b079a 0x70c18d810b039e))))) (q (q (q (q (w 0x141411b82490616 0x8ac0418265071e 0x154101835506a6 0x14c059816a8583) (w 0x7c0948021040a 0x35c012838f05fe 0x73c09a8115011a 0x8d4228853b0396)) (q (w 0xab41aa808304d6 0x9a41a9828d051e 0x4b41258247042e 0x994124823f0636) (w 0x8ac1e682c104b6 0x42c230402180aa 0x8400e40258346 0x80c1d68333004a))) (q (q (w 0xd4c04180550456 0xc241c7402186aa 0x4d417d81150436 0x14c418a831d08a2) (w 0xa2c12d8545058a 0xf3401083c5065e 0x861aa83530106 0x961978325062d)) (q (w 0x125a010c0210721 0x14b40ea40538706 0x103202ac243062e 0x2ce25c8009000a) (w 0x35e0b9816f0009 0x80e0b9816f0165 0x8ae0b9816f0229 0x11f400480050869)))) (q (q (q (w 0x3fc07e815e84b7 0x140a134c009000a 0xa360b0815f0072 0x9a212dc00b04b5) (w 0xa1c1b742698016 0x10da160c3a9074a 0x53418b42c58016 0x1400482c485ff)) (q (w 0xa405442c58912 0xcee19083428053 0x6fa1b7c27505a1 0xccc22243b7823a) (w 0xfe61b083a487b7 0xf6a1fdc1e1040d 0xccc26943db8272 0x113e1ae845e886b))) (q (q (w 0x99208cc11907e9 0x8b6124822d067a 0xeac00a801b02c5 0xcf60de81b908b2) (w 0xe3c1c8822f003d 0x84400f839287eb 0x7e1fa8371050a 0xb3e11d80bd059d)) (q (w 0x2a2228c34d05e9 0x79c102445f805a 0xc8619083a488c3 0x9ec03e80030441) (w 0x119e0b9820a80fb 0x6b41a78083034d 0xa5c113853c88e7 0xa5e19983ac844f)))))))) (q (q (q (q (q (q (q (w 0x12760b781f90409 0x69a01dc03b02bd 0x12fe0de81b900f6 0x58a269c13b09c5) (w 0x8a4018403b8076 0x11a4157837889bb 0x138e19383a886f3 0x140e0bf81850791)) (q (w 0x110a294c0ed08d9 0xa1c1cf4443851e 0x13de19984f6873f 0xcea08ac00b0229) (w 0x26c1db433b865e 0x134e19984d2876f 0xfd210ec5010439 0x403043f58a0a))) (q (q (w 0x38c217405f80be 0x11f412d4061896a 0x11041b9835484b7 0xc3600a830c885f) (w 0x982296c1f50409 0xbdc298c21705f6 0x69c001811e8a77 0xbe417d83428a8b)) (q (w 0x1596110829e8687 0xa322b5c3f50379 0x10c09f428d807e 0x3f2021c317062a) (w 0x90c196411d823a 0x2c0b2456d862e 0x5bc0b980d70012 0x24005843081af)))) (q (q (q (w 0x9a20b2c4bb000a 0x74a134c1e303c2 0x25c0dd443180f2 0x15c617783ac8adf) (w 0x14004800b0205 0x64408a457385ee 0x15de0b785128aeb 0x812140c28106e1)) (q (w 0x10405f457982e6 0x14fa229c45303aa 0x7b42ba457b84e2 0xc6a2bec1d903aa) (w 0x6142ba457f85ea 0x6740e8458182fe 0x155c00d81ba8b07 0x894287401b833a))) (q (q (w 0xad2287c29b0542 0xb0c2294225844a 0x1616141839088a7 0xdc60ce819106e1) (w 0x161e21a833309a9 0x6ea17fc2ff0ad9 0x113c1cc45898132 0xec41c9444f8576)) (q (w 0x102a2c5c3050763 0x1420a80090016 0x45c0de440b882a 0x2c00280fe8b1b) (w 0x16462b9842e8b1f 0xcee0c383050675 0x2400280ff0a0d 0xbf41b685730016))))) (q (q (q (q (w 0x8140c0833b0642 0xcbc2834321865e 0x142b980ff0a0f 0xe24293800b0012) (w 0xcec19081f503f2 0xcee1b0838e8643 0x13021d2c1e70749 0x1421e4593870a)) (q (w 0xfba2cac0090016 0xffa078c0f301e2 0x32072c0e501d2 0x12b42ca40f38012) (w 0x2c00283ec8b2b 0x166625b85978012 0x2ca2cdc1f5040d 0x143c16640b38016))) (q (q (w 0x143e17782710a3a 0xe0c236809b092d 0x944196459d870a 0x24c04a80fe8b3f) (w 0xcde0d683368b43 0xdec25883650965 0xcde19b846d0702 0xbe617e82f90719)) (q (w 0xd5a1c6c0070345 0x5fc10445a3833a 0x120c07784968b4b 0x11a41c2849a8b4f) (w 0x16a6016821a88d3 0x113e27684fd089d 0x10ee0f981f70875 0x5e0af80170241)))) (q (q (q (w 0xe9a090c2af0725 0xb541cc43a786c2 0x55e0b3815689fb 0x113a0b3c0830345) (w 0x2d406182d5016a 0x5040a683188187 0x16b60c983dc8b57 0x16be1fa81ad003d)) (q (w 0x9e219ec03b0679 0x9e625e833b045e 0xcec1d3822f05c1 0x8bc1c845b1897a) (w 0x157e2af836d0616 0x10ea2d9c117097d 0x169c103820b030a 0x132c16a84aa8877))) (q (q (w 0x16d609e80fe8b4f 0xc5a1bfc37f0981 0x8c401845b782a2 0x16e6184821a8063) (w 0x58e0ba811702c5 0x163a2ddc3750975 0x2405f458f8012 0x12e405940bf8016)) (q (w 0x15cc2c783168167 0x3f40dc45bd8756 0x16fe002800901fb 0x85c10c82e70999) (w 0x163c05f81d8899b 0x17061bb84ae817f 0xdd425845c38966 0x171e1c184c48b8b)))))) (q (q (q (q (q (w 0x100a2e4c3830805 0x10b22e5c40506ee 0x122a2e6c42106f6 0x15d41ee45cf86ee) (w 0x2fe08a80be8ba3 0x3ce002800b01e5 0x99e2a082670689 0x3122a0c1290761)) (q (w 0x29a2e9c0010006 0x49425f45d58116 0x16fa2ebc393097a 0x40407e45bf822a) (w 0x11c61be84708bb3 0x11ae23583850951 0x2b40928011023d 0x130a008c1bd09ca))) (q (q (w 0x1302261c4c906fa 0x42260c37506ee 0x15ba008c097055a 0xe0c25745db8326) (w 0x3bc24b80ef0bbb 0x13d41e580fe8bbf 0x177424b45e183a2 0xdc61b883908bbb)) (q (w 0x12c42f1c37d095d 0x11b400885c28bcb 0xc7e07785df063e 0xef2222c3ab0889) (w 0x107a1dec3ab0646 0x107e00480050016 0xdfe24f837f0935 0x53e0ff814f01a1)))) (q (q (q (w 0xeac18b81430085 0xd4c0b383548937 0x127e18f831282cf 0x120a2efc365071d) (w 0x127c18f83830022 0x126c15f83a88023 0x123a15fc3ab062a 0xc7c245801106ee)) (q (w 0xc7e07184228023 0x4a4241c1410b1d 0x10361c0840c893f 0x11d2238c38108e1) (w 0x163a2c9c4710b26 0x179e0e981d903c6 0x17a60fc81f50ae5 0x17ae07180ed07e1))) (q (q (w 0x17b614a828b0155 0x16fa2c8c1150b21 0xbbc25445bf8016 0x17be17d849a8953) (w 0x126c17d83850b2d 0x524225844d0ae6 0x82c2ac85eb030e 0x109a2cbc011040e)) (q (w 0xffc22585f181be 0x15640c385970b2a 0x4410582070292 0x240b3840c8b2f) (w 0xbec1ce80050016 0x14ac28185e90936 0x81c0fa820b0292 0x4429c85eb0022))))) (q (q (q (q (w 0x14ac06f83fe873b 0x7d41ce8595084e 0x82c10381490a72 0xbec2c740df8022) (w 0xeac2b9849b0ada 0x103607185cc873b 0x81c22581b109de 0x17d627284da8be7)) (q (w 0x1c42f9839d0252 0x4410582070292 0x37e1dc80df0b2e 0xeac192826707bd) (w 0xc7416385e684cf 0x7942c78115017e 0x146c10483430ae6 0xeac0c4852b07f6))) (q (q (w 0xb1e0f28208817f 0x81c0f085eb0b29 0x82c0c381810a6e 0x2fe00880df017e) (w 0xeac22285310b1d 0x38c21441818ae6 0x16542b6858f030f 0x79c0f081e30ae6)) (q (w 0x4429b82070756 0x17aa05fc0bf01be 0x2fc1dc852b0a6e 0x16fa05fc0df0022) (w 0x37e1d5834304ce 0x99e2b985ef0229 0xf740d480df0292 0x37e00880bf0ab2)))) (q (q (q (w 0x17a415f82fb0b7d 0x6a41ee42bf83ea 0xbc415f839d063b 0x52406f8011017e) (w 0x15bc0d4826681bf 0x82c05f814901be 0x37e00882070022 0xbec18b81cb07b9)) (q (w 0x7840f185bf0ae6 0x2fc06f82070756 0x48c10540df8022 0xbc404b81bd04cf) (w 0x2fe00880bf01be 0xafe07685c907f9 0x2fc177852b0bba 0x1042008c01101be))) (q (q (w 0x105a05fc0ef01d2 0xf0206fc40f070a 0xe760058009000a 0xf0607480e30811) (w 0xfc21cec4a70739 0x3c6078840901ee 0x7cc0fb80e90815 0x81c0aa80110782)) (q (w 0x4a42ab83b081ef 0xfba1efc10b0246 0x14ac1f8c0ed01d2 0x3de0aa801101ee) (w 0x12fa1fdc5c70945 0x3dc05f44a3819a 0x45207bc1550022 0x7cc1ce44a78a4e))))))) (q (q (q (q (q (q (w 0x78c02b453183ee 0x155e154830a80af 0x5942cbc377096d 0x7dc2d245c7822a) (w 0x11fc1bb84808b93 0x26404d81028bbb 0x151e0fb85468bcf 0x1742260c4c10985)) (q (w 0x156a261c5050a36 0xec41858211045e 0xd4a2adc3dd0322 0x17461b084bd0886) (w 0x89614d82250541 0x69a2f4c36107e9 0x49408f83dd0006 0xe4c1c8836d097e))) (q (q (w 0xb5c00d80fe823f 0x74c01f83110a3e 0xeb40f38583033a 0x6f40918574834f) (w 0x79c24c84610376 0x3f600580fc85af 0xdb622581f70b7d 0x17ac200844b01e5)) (q (w 0x5340c540f381da 0x14141b682068317 0x4a427282be8803 0xfc42f584010416) (w 0x1006225840a857f 0x5fc1b6831d0401 0xafc1058207030a 0x105a15fc1550a0a)))) (q (q (q (w 0x3b42e5431d86ee 0x171c1ee436d857e 0x1724225820b030a 0x16b410045c782aa) (w 0x81c1058517030a 0x5541b682bf0b8e 0xf742a284be86db 0xafc1b684c08a8b)) (q (w 0xf041b6c539057f 0x172e13c820a8b8f 0xf142e580e30859 0x172e15f80f706da) (w 0xddc2f7c0e30855 0x47a1b6c5cb06da 0xdb4260837f055a 0x47e0aa82bf0b8e))) (q (q (w 0x7840f183df083d 0x14dc28282070416 0xafc29b842c857f 0xc7215fc11f01c6) (w 0x107a18ec2bf01d2 0x15bc26c436d8852 0x4f42ec441f833a 0xc7420f84c08853)) (q (w 0xafe15f8389023e 0x47e15f82db023d 0x15ea15fc1530b3d 0x1ec218431d85de) (w 0xcf61d5833c883f 0x7a218c45303a9 0x14142d7401f8a0a 0x15ee08585d688a7))))) (q (q (q (q (w 0xe5e1868019072d 0x12ca2cfc1470b1d 0x171608f85af8b8a 0x3f22e3c1f30b29) (w 0xf7c25380050012 0x524282838903c2 0xf7e085854081fb 0xffa2a0c19b0201)) (q (w 0x82a2e5c5eb0be2 0x176600e85d782f6 0x72275c1f709d5 0x37421345f1852e) (w 0x17de08f85c28be7 0x47c2f845f9803a 0x7408f85c08be3 0x42c2d945c1852e))) (q (q (w 0x17ee27585988b67 0xccc00e811f0965 0xb222e0c5c1075a 0x13c41ee42c984e2) (w 0x17f624e811489e3 0x722ffc19b0b11 0x5640e846018b8a 0x7462ba81598372)) (q (w 0x16222a8c0bd0aa1 0xddc2624575833e 0x66c2a981008b13 0x3bc2e7460383a6) (w 0x181604380a68b9f 0xb3218fc0ef063d 0x3bc24542df85be 0x10de07784368c0f)))) (q (q (q (w 0xf1a2e7c5c10b9d 0x3bc24743c78666 0x173e2e085cf0c13 0x9ec108827d0ac9) (w 0x90411e427b85a2 0x9f608b815e847b 0x8ca198c33102ee 0xd6a017c307005e)) (q (w 0x14f2119c07f0102 0x3e41f745658506 0x3bc16240fb81f6 0xe5e0018396858b) (w 0x35e06b812f0011 0x4be0cf827506b5 0x6600c8015053d 0x104a15dc0b50575))) (q (q (w 0x1212072c3f101ca 0x39c20943ef81de 0x37420843f1890e 0x39c20440dd8846) (w 0x83c10882e48813 0x104c07a83fe8823 0x67c07f40f581f6 0x4c11040fb80ba)) (q (w 0xe421ffc29f015a 0xef41728423850e 0xffa0bec17d078a 0x5f60be80970022) (w 0xddc1c284b308da 0x3bc07384af0826 0x1192073c41104ba 0xddc247838502fa)))))) (q (q (q (q (q (w 0x121c245825d017e 0xfca073c41101ce 0xfbc252417d848e 0x2d41d782ba877b) (w 0x113429983f6875f 0xffe08f85d887e7 0x121607385c309b6 0x165412085ab02f9)) (q (w 0xe4c143830505ca 0x1214197839104aa 0xe142ac840282fb 0x3b41f083ff07e6) (w 0x39e073810d02fa 0x5f6001807b0a69 0xfce25a80ef0921 0x12ba242c5890995))) (q (q (w 0x12961bb848f8c0e 0x129429ac6090965 0x112c23385fa894b 0x1626257811f003a) (w 0x112c23384eb0b21 0x12cc25d811f003a 0x43426d858906ee 0x9ac15d4589894a)) (q (w 0x2d40e3459185a6 0x14f41d58319025a 0x9041d984e90b22 0xb941f583e5049a) (w 0x10441ae82870732 0x71e2c4839105a6 0x704239856f017d 0x8842f3829c87d7)))) (q (q (q (w 0x741a683b70276 0xeac07b8319062a 0x93412083eb0a7a 0x121c208828705ca) (w 0x122c1c284650722 0x71e2c481c703ba 0x5a2061c3bf0185 0x8220b4c493023e)) (q (w 0xf440ed83bb02ae 0x5a415d83af00b2 0xc540968333003a 0x14f4135834b0636) (w 0x1444105412d8722 0x7dc2d5820882af 0x4b41d581570b7a 0x86c1b2824d0482))) (q (q (w 0x43420883910846 0x16240e382f905a6 0xc2c1c9412d877a 0x1624096841102ae) (w 0x4b61f980e781ce 0x5a6295844b088d 0x12d407684070b92 0x39e073812d021a)) (q (w 0xfc2096c0e10811 0x129415680bf055a 0x13e20eec0e7038f 0x170426d429d8b82) (w 0x165429580e485f3 0xbe4156844b0a2e 0xebe0ee80e7021a 0xab406fc0e901bd))))) (q (q (q (q (w 0x39c17c83af0be2 0x119c2b943af83ba 0x12941ddc44b09d6 0x43415a821d0022) (w 0xa0c1d784110516 0x11442b543bd81ce 0x2fc1f843eb8376 0x10262ac80e487e7)) (q (w 0x10241f580df0771 0xef4156831503ba 0x104417282bd049a 0xeac14582910a02) (w 0x39e0738283075e 0x109a0eec21f07c5 0x38618f848701c2 0x87e04380930151))) (q (q (w 0x12ea15cc20f0571 0x12f425242bd8b2e 0xebe17c831f81ce 0x176c2c685fd0375) (w 0xf042e143bd812e 0xc7c26d84cd077a 0x3dc2e143e381ce 0xebe1d783e3003a)) (q (w 0xebc1f1c53901cd 0xc7e07384bd063e 0xebe2e185cf09b5 0x10fc204c0bf0b85) (w 0x140407380e105c6 0xb8e18f83af0516 0xbe400883bd09b5 0xae417382b5042e)))) (q (q (q (w 0xb8c18f828301ce 0x104a141c2e307c6 0xb8e1e082b58be6 0xbe618f8283055a) (w 0x12640fd80f90911 0xbe417084ad082a 0xc7c14182ad0552 0x6742a640e781ce)) (q (w 0x4b406e40f985d2 0xfc05b80fe81bb 0x6ea01fc5830392 0x2dc081412d8886) (w 0x4b428f41c98176 0x39c2ee4283833a 0x93412084f68553 0xa1c2d184da85c3))) (q (q (w 0xaa417082e504fe 0xbe613f856485c3 0x7640f48311085d 0x3bc23641d383a6) (w 0x85c10c82e483b3 0x4f42f382ea842f 0x3242c142198632 0x90410c81d30622)) (q (w 0xbe417280f9049a 0x3e60ce8411021a 0x74e13f82870b45 0x168c07c829505d5) (w 0x3e60ce81d30a9a 0x136a13fc1e50bc1 0x3e615482e101f2 0xa1e23f838508c5))))))))) (q (q (q (q (q (q (q (q (w 0xe1424742e181ce 0xe42189c31303b2 0xb8218fc53d0696 0xd2e08683130a6e) (w 0x85c17282a50845 0xebe0778478842f 0xc6a1dec0e708f6 0xc7c180809b0b6a)) (q (w 0x32428a42eb85d6 0xbac14183110b06 0x934208810d075a 0xd2c0e982e50482) (w 0x17fc21440c981f2 0x3241d583190036 0x74c172824d0482 0x179a064c34b077a))) (q (q (w 0xc5418c83eb0276 0xffc10b824d0482 0x11ec08f801d0666 0x4ec0ce827e8277) (w 0x3e41a580c90aea 0xc52064c10d01ce 0xd9c1738241049a 0x3c407a848681f3)) (q (w 0xcbc182834081e3 0xcec00780f081eb 0xe4415680f504f2 0x7bc123824f0ae6) (w 0x138417383a103d6 0xd8417082b905f2 0x3e06484db046a 0x72c1c8828b09cd)))) (q (q (q (w 0xb9c1d082410632 0x16141d5836109c2 0x136c1b082e1001e 0xa9425e400f8192) (w 0x79c1d28499049a 0x136c1b082e1001e 0x12642d8400f8192 0xb8426d800f03e2)) (q (w 0x6c01f400f8192 0x3c15480e103e2 0x90410c401b8192 0x74c07c82e7049a) (w 0x3c61d580c9001e 0x3c401f809b05ad 0xaa40f38057034e 0x6e00780c90036))) (q (q (w 0x6742d1812d0979 0x134c2f3403f86c2 0x96c2b581730ba2 0x47c0fa81f9003a) (w 0xa9423d824d07f2 0x11f41de83210722 0x3c00d8361007e 0x1f2007c0e70192)) (q (w 0x6e007853d05f2 0xfe1bd83810991 0xfc23a837508ed 0x7141e182b0807f) (w 0x3260c984a680af 0x39e21581df08fd 0x130c1ee81a90a89 0x3d600a839681e3))))) (q (q (q (q (w 0x34207cc1b50b25 0x1274059412d808e 0x6f409dc453035a 0x47c00e80970ade) (w 0x64e07c84750962 0x740de813b0375 0x3e423a84b1023e 0x64c07484188277)) (q (w 0x12341c883350962 0x3a4258419386fe 0x69e1bf82ad0832 0x127423085b30165) (w 0x3e423a811f003a 0xcf411340b38962 0x80c059801f0502 0x12c408f801d0132))) (q (q (w 0x3e423a83930722 0x6f408b813a8133 0x11d4258811f003a 0x2661c8809901f2) (w 0xcd404c810b0325 0x13040d3837f091a 0x2642eb84c68133 0x11d4246811f003a)) (q (w 0x141a04cc4b101f2 0x3bc04c40b385ea 0x1a406c40998962 0x4ee124857e81f3) (w 0x1d20c9c0070519 0x15fa052c0d1014a 0x3dc24341a78862 0x1f603e827681ef)))) (q (q (q (w 0x6b618a823f04c1 0xd5a0e9c1170679 0x16da0efc1b10352 0x8120f5c3ab0262) (w 0x7462bb857903a2 0x125a0f0c11303c2 0x7be21d842501c6 0x7bc1fe80ed092d)) (q (w 0x7d615784a083df 0x161a00bc01702c1 0x3f4105421785ea 0xdf404c40fd840e) (w 0x91e11f85488433 0xccc0b081230869 0x2dc067424f8272 0x7408f85e484ef))) (q (q (w 0x6dc0ce821684ff 0x8441178370842f 0x6440ce83b10616 0xa0e190850c845f) (w 0x150404d819d06fd 0x12bc07484168137 0x4ee11f813a851b 0xbd408a81330049)) (q (w 0x2ca012c3b1060a 0x2ce04d819d027a 0x27e15282af013d 0x3ae24580eb0805) (w 0x6440ce80b30049 0x26a012c09b0a0a 0x15fa059c01d042e 0x138c120824d027a)))))) (q (q (q (q (q (w 0x45204fc001013e 0xea42b083270b72 0x27c1c8836b0726 0x66c04d85050322) (w 0x4f40d34217833a 0xe4410b839b034f 0x66c0ce8553013e 0x3aa04fc5050136)) (q (w 0x4ac102806f0432 0x15fc116822f0252 0x75401c8041006a 0x67404f83b1027a) (w 0x27e012809b0322 0x8ba075c2390afd 0x9404f84550212 0x674059815504fe))) (q (q (w 0x2cc0f380e08167 0x4ec13240b3813e 0x4a412e804700ea 0x15f41d883090256) (w 0x64405981e503e2 0x27c0e581cd0a0a 0x960ce809b004a 0x15204dc06b04b9)) (q (w 0x1561d5813d099e 0x6f204fc0250379 0x67408a858b08a6 0x156a012c0250322) (w 0x15dc084819d0a36 0x160414182c08167 0x6440ce8513029a 0x15dc0f181110212)))) (q (q (q (w 0x47c05985ae8223 0x2ce2bb819d003a 0x2ca09dc19d0c01 0x6742e240b38222) (w 0x7442dd82028223 0x66c0ce8111003a 0x9a2088c2050322 0x4ec0bd83310686)) (q (w 0x15b209dc1cb0756 0x9f209ec3ab0ae6 0x6441d5813d02e6 0x4440e5813b0c02) (w 0x44616d80b3033a 0x4441c485270049 0x16fa012c0b305b6 0x6ba059c1e1022e))) (q (q (w 0x13d420f843d023e 0xf2c05980fd03ce 0x6e429384f30376 0x17e2088c0250712) (w 0x6e427981110166 0x7940c340b3804a 0x4440ac82048223 0x2cc256811f08ae)) (q (w 0x15c40074025804a 0x5cc0e940b38756 0x119c27581648223 0x4ee071842d0896) (w 0x4f610581790bd5 0xadc1d5853b0b7d 0x4f4233844b09d6 0x12a426c413d803a))))) (q (q (q (q (w 0x4ec0aa813d06ee 0x4f60b7820a8277 0x3340d883f50b85 0x16540aa85d9040e) (w 0x4ee09d813d0222 0x81c06681b107ea 0x16fa0acc1550bb2 0x56409e81658a0a)) (q (w 0x126a088c13b0222 0xd34159820f065a 0x6f41c783630522 0x48c09483df0372) (w 0x55c105820707c2 0x16fc0888011004a 0x12fa09dc3890a4e 0x82c09ec12304f2))) (q (q (w 0xe2429385bf0642 0x82a09dc13b004a 0x44400880e502fe 0x47c00e413b8276) (w 0x4ec2fb41598222 0x16b20bdc111003a 0xcfc10241878216 0xe3c17a80f10086)) (q (w 0x43c08583ab030e 0x5ec0ac83370b5e 0x4442d680250222 0x3f2021c17b0216) (w 0x322078c20703ce 0x81c10584a30292 0x3f60dc83890a56 0x81a0acc1f90b49)))) (q (q (q (w 0x64427840cd819a 0x27c0dc41878a5a 0x6460ba8482813f 0x167a08dc11b013d) (w 0xb7c070419b85f6 0x72e0c2820c835f 0xd4a0e6c2ef0591 0x83c0ee41d186c2)) (q (w 0x3c607880fc83ab 0xba041c08302f9 0x154c0d3402f8422 0x5f610981d481fb) (w 0xad2017c263005d 0x742258011023e 0x5ee2e0817b0222 0xbec25c800f0745))) (q (q (w 0x14ec00441a785fa 0x5ea0c0c3ab0302 0x5ea09ec10b027a 0x166c09e816582ca) (w 0x62c1fc41d58416 0x12740ac84bf040a 0x27c087810903f2 0x5ec04f81d502f6)) (q (w 0x59424e854482b3 0x5ec13c813d0abe 0x47c2f485e4827b 0xa5c0bd801d02b2) (w 0x5660bd852d0276 0x562088c111052d 0xb0c11e413d827a 0x534268857f01fa))))))) (q (q (q (q (q (q (w 0x120c0b2854b0b06 0x48c1d6815d030e 0x4f404f81e7004a 0x5ec1c4852702b2) (w 0x6dc1508052804b 0x4ec1ee83e7069e 0x12bc0878109003e 0xfd4012801d023e)) (q (w 0x324229401f82f6 0x940bd838907ba 0x116200fc01f04ce 0x7c0dc81bd0b3a) (w 0x44400e811f095e 0x48c0d880d6803f 0xfd4297815d02b6 0x9600083890a4e))) (q (q (w 0xe0c07282ad092d 0x740ab811f095e 0x3c4066822b02ca 0x82c0a480250372) (w 0x5ec1c48527040e 0xf1400fc01f000e 0x93a00fc01f0086 0xf6a012c3db09aa)) (q (w 0xcb4130404380aa 0x135417f816080a7 0xd1424f8340813f 0x3261218323035a) (w 0x4400f803304bd 0x135402a81610346 0x5340a384450002 0xcb413282bf0212)))) (q (q (q (w 0x854177826106ce 0x84422080830756 0x3bc1f84083879a 0x7c0aa80f70022) (w 0x740bb81d2819b 0x20c1928181019a 0xbbc1d5821504c2 0x33606980dc8107)) (q (w 0x20e181808309b5 0x314060803501b1 0x35e0a780d28183 0x26a06ec0d10781) (w 0x54c102844509aa 0x9840a8814d0336 0x424185820f0462 0x82c05f40f18756))) (q (q (w 0x2fc10583f0817f 0x3c40c08129017f 0x5a078c2ef0022 0xbfa00bc1810262) (w 0x14ec07280bf0322 0xbfa05fc2ef0756 0x5a07bc3ab093e 0x168405640178756)) (q (w 0x4ac2b6803b017e 0x3dc00b8109024a 0xbbc29d838b01e2 0xc52010c0210756) (w 0xee1d58251048a 0x4fa05fc4e5017d 0x23406e40f1871a 0x3c40d081cf01bb))))) (q (q (q (q (w 0xee41c9828b06b6 0x4242b680530076 0x20c05982ef0756 0x37201dc0bf0022) (w 0x2cc17780030ba6 0x392029c0110106 0x14c031803300de 0xee40d68261041e)) (q (w 0x50409b8145028e 0x60400883ab026a 0xa941c9403385de 0xec019824300a7) (w 0xbbc29d8021017e 0x163a010c4db0756 0x3fc2a681350236 0x1540ce82e9088a))) (q (q (w 0x332019c3ab0a76 0xeac09f81ff099e 0x44046801f0166 0x20c010812f0066) (w 0x314066403b85de 0x2cc01d8143026e 0xcc008808d003e 0xbbc0418021025e)) (q (w 0x133c0a880cc8067 0xcc2b68445062e 0xbbc1d58011011a 0x7c09780830166) (w 0x45c19540338042 0x15626780c48077 0x332031c1eb03fd 0x15404180b3011a)))) (q (q (q (w 0x10c03183ab025e 0x8400f803305de 0x4c404f84448087 0x10c04b858d0302) (w 0xbbc1d580210066 0xce029821c8043 0xa2c149802f01c9 0x604041821b0022)) (q (w 0x14ec0648261064a 0xcc1d5802105de 0x604041821b060e 0x14ec0648261064a) (w 0xbe17780210756 0xdcc18383470725 0x5dc04181670436 0xc940c0802f004a))) (q (q (w 0x8429d80c904c2 0x5dc0e983ab05de 0x9841928181005e 0x84177853b0192) (w 0xe406240218756 0xbe00880e4804b 0xce00880970b19 0x452021c28b0af5)) (q (w 0x13ec1d383d702a2 0x604019840880a7 0xeac17782610652 0xec0824033803e) (w 0x126c0a182390302 0x90c19383a9062a 0x2cc26d812f0066 0xce1d582ef0042)))))) (q (q (q (q (q (w 0x74411a804300a5 0x840d380b30066 0xe42019c2ef0692 0x841b081d10516) (w 0x8417484da8043 0x8426d403b8066 0xa5401d834f0376 0xcc28f84da8077)) (q (w 0xdca010c03b0042 0x13ac0174033850a 0x5c008402f8b92 0xbc2e5817f05c6) (w 0x7c010857305de 0x15ba01dc313002f 0x5c01d83f3033e 0x14e0b883c68087))) (q (q (w 0x57a02ac01704b9 0x1540b88053023a 0xeac0088131033e 0xec2b9801707e6) (w 0x14c02a40638042 0x18c1db80430206 0x5c01d83f30022 0x57a00bc0210ae6)) (q (w 0x58c2f381bf01f6 0x5d401083ab022e 0xeac08c403b802e 0xf5c26d404382ea) (w 0x2cc1d5815f061e 0x5d41e380210076 0x24c3024053802e 0x49419d84da80ab)))) (q (q (q (w 0x5d41e3803b00a6 0x7241af403b802e 0x13c21f40538272 0xfcc0158077043e) (w 0x2cc070805303fe 0x10c082810905ee 0x5c0ba83c70042 0x10fc10f403b8076)) (q (w 0x148426b855c80a7 0xbdc059836107ae 0x18e26d80170042 0xfca01dc03b04b9) (w 0x17d201dc03b0022 0xeac09c815f024a 0xeec0848201003e 0x440b982050042))) (q (q (w 0x7c031803b002e 0xec00f80df0076 0x5e01d801f0772 0x95414581df040d) (w 0x2ba010c01709b6 0x2b201dc0a70522 0x6ac1ab828b052a 0xee00b803b0366)) (q (w 0x382031c0930109 0x304069406f8042 0x6ac0d4819900ef 0x2cc0378017032e) (w 0x16a401d408385de 0xd5c06c8369009e 0x974041811303be 0x1bc01083f30116))))) (q (q (q (q (w 0x22c2f680b3002e 0x5c010806f07e6 0x7c2ed83f28043 0xd6a00bc0170042) (w 0xb3422c80790206 0x9c429f823b0536 0x136a010c017039a 0xa9414282250bce)) (q (w 0x116c0108237087e 0x10405881c5031a 0x12dc0e682cd0aaa 0xc7201dc27105de) (w 0x179c08084db054a 0x143c28e823b00f6 0x6340e280b107a6 0xe641ae835306ae))) (q (q (w 0xbbc138803b05a6 0xee27683bf096e 0x60a020c08704ed 0x3a02ec05d0046) (w 0x5c1b7406f87a6 0xa9c14d40038006 0xc2041c01704da 0xec1ea40318256)) (q (w 0x9542cc403b81ce 0x136c1c080990ace 0xa32042c385036a 0xab4146408d870a) (w 0x136c1c38469010a 0x100a042c385036a 0x38c076842b0b92 0x2141c284af0c0e)))) (q (q (q (w 0xb7401d82f2810b 0x8dc26281cd05a6 0x12dc15182a502da 0x5ac1c2849504b2) (w 0x2640e084db010a 0x6d41c384690702 0xfb4049828c8077 0x83c27f82ed0aa2)) (q (w 0xc74010853d044e 0x136c00b803b07b2 0x6d41c3846904e2 0xe1425783810132) (w 0xe1c23484db0a42 0x861c08099036a 0x76c0e585c90b31 0x100c1f284fd0c0e))) (q (q (w 0xb5415d80ed09d2 0x12f4262846b095e 0xd941ae83850042 0x6d426d83810132) (w 0x83c090828c8043 0x84135853d044e 0xe1c23484b7002e 0x6d426d83810132)) (q (w 0xe1425785ef070a 0x860da84db0722 0x11a426d82ad0119 0x8601081b5070e) (w 0xee0f981f70015 0x106a042c45b0131 0x1724200408d86f6 0x30c04c409f8a56)))))))) (q (q (q (q (q (q (q (w 0x101407684b28167 0x3061ad8098817f 0x262061c53301c9 0x3a404f40038006) (w 0x82a04fc3c101ca 0x5d416240c582f2 0x9c404c40c982e2 0x3761b28098819b)) (q (w 0x26206fc3550131 0xd6404c40e786ae 0x3de26f809881e3 0x26207dc3490349) (w 0x149404c40fd84ea 0x40612a809881ff 0xe7a081c45d0131 0x143c04c41098692))) (q (q (w 0x44e25e80988223 0x3d208ac44f0131 0xd2413d40f58692 0x4661198098822f) (w 0x26201fc349007d 0x73404c400f801e 0x4761a485628237 0xa0203ec34900f9)) (q (w 0x177c04c411f8692 0x3ae1a480ea8243 0x262037c06f0131 0xf6404c4017802e) (w 0x20e04180988247 0x266077820708c9 0x11b2092c449081d 0x14e4232412b81c6)))) (q (q (q (w 0x4be095842103b2 0xfda095c12b0841 0x10fc0fa41318a52 0x119209bc46f015e) (w 0x4ee281813983b2 0x13c09b813d8116 0x1ce095806d00e6 0x4ac065820d0271)) (q (w 0x2bc21f8378826f 0x1a4125846f026e 0x4fe0f9850280d3 0x2bc12980f90272) (w 0x1ac09e812b08de 0x1a6095807300d2 0x19c0ec820b08c9 0x4fc067406780d2))) (q (q (w 0x82a039c12b00ea 0x764232807300ca 0x54033843300f2 0x1ba032c069014e) (w 0xe405080d108e2 0x1940038047007a 0x1a409580a7002a 0x19c09b8074802b)) (q (w 0x54045813b002a 0x5240ff40158256 0x4ac2268138807b 0x11b200ac0150056) (w 0x5609880150132 0x112c27584670791 0x5409240658256 0x128401f800e802b))))) (q (q (q (q (w 0x10f4076800c80cf 0x7c1c0812e801b 0x1ec088406981c2 0x1ce08180850232) (w 0xaf2013c027014d 0x10dc21e40798a0a 0x86010828680f7 0x7ec1a8854f01cd)) (q (w 0xfc00f800f00ee 0xab405d80bd003e 0xab4033403f854e 0x12c21c80d1003e) (w 0x28c01f8079087e 0x404e80a1051e 0x49c105403f803e 0x19e03c85468097))) (q (q (w 0x274057804b040e 0x12e01f801f0002 0x8ec00f8471001d 0x172402f80d5008a) (w 0x8340b780490282 0x4a41c984da808b 0x28410680450012 0x274025808b007e)) (q (w 0x603c801f0002 0x7c010c0210029 0x600081e5007f 0x600080bb007d) (w 0x86a022c095020d 0x1e421f404980f2 0x17e03c82988097 0x22005c0790015)))) (q (q (q (w 0x1e4002400980f2 0x1de03c82d8800b 0x442042c0790385 0x1e42c7409980f2) (w 0xee03c803a813b 0x1ca029c07900a5 0xdf4245407380f2 0xbc203cc339002e)) (q (w 0x3a425a40a1802e 0x16602c82888147 0x37a044c26f0111 0x4d408e40af86ba) (w 0x3f403140df83da 0x40e177812281f3 0x37a000c0070001 0xbbc1fd40df821e))) (q (q (w 0x12440178168820f 0x3b40778061080e 0x2e4030402f896a 0x41c01c830d079e) (w 0x91a01cc0cd0132 0x101c08d83cf0046 0x18407680770172 0x40c28c804b096a)) (q (w 0x107406680390132 0x111a01cc0170146 0x1ac0c2817f0baa 0x101c2488023009e) (w 0x12d403080ed01de 0x20c1e7817d0092 0x26600b80a3083a 0x3442a7807f01cd)))))) (q (q (q (q (q (w 0x13c007808701b2 0x12d403080ed080e 0x146414d8049055a 0x20c04c806181fa) (w 0xe400b80a3083a 0x1074041806080ff 0x1212030c0170146 0x1841e78019055a)) (q (w 0x28c20e803900fe 0xdd42654017802e 0x6cc08f4019802e 0xab414d83910156) (w 0xbc074841d0032 0x28200bc017096a 0x11c200cc2ef0bc6 0x5bc12e4039803e))) (q (q (w 0x174002406182e2 0x97421b80c90086 0x3ca021c01101c2 0x119c104817900c2) (w 0x8e01180ac80bb 0x4402e80ef00f1 0xdd429a405d8032 0x174084839100c3)) (q (w 0x43203cc2ef0142 0x119c033406980d2 0x186156806080ff 0x284034807f00f2) (w 0x1a602e801105de 0x1e617780610141 0x344015808b0139 0x16c0c9809b02c2)))) (q (q (q (w 0x20e070825d008e 0x5429a818f00ad 0xe441d780b105aa 0x7a4096802f0ade) (w 0x22c0d481b103fa 0x142403c80830192 0xfbc070825d00b6 0x6417780a10756)) (q (w 0x1a402e81db0022 0x1fc06285ca805f 0xbe02e8011005e 0x4400f838100c9) (w 0x541bd85348023 0x6a40d8856f09de 0xbbc050805d0022 0x21c03080aa80af))) (q (q (w 0xbc02b80430126 0x28400c801101c2 0x27c1f9401185de 0x155a008c0110032) (w 0x7cc09081010186 0x661e080390216 0x39400c852b0815 0xf0407285c901d2)) (q (w 0x3a400f8015011a 0xbe008829c8033 0x10e10685c90b8d 0x15e08085570241) (w 0x5fc2ca8381005e 0x541058189030a 0x660728019003e 0xbe04a80010209))))) (q (q (q (q (w 0x3d4082803701d5 0x1d4124823f010a 0xaac025804f00d6 0xf5201bc02b0022) (w 0x12ac24082f30166 0xdec25985a70996 0x95c11f8085006e 0xa8c15682ab0096)) (q (w 0x2b404780cb014a 0x15401780a7018e 0xac16381db03f6 0x6400881850396) (w 0x83201bc01f002a 0x7dc223405b83f6 0x16c106805d83e6 0x14c4106405b806e))) (q (q (w 0x18416a804280c3 0x1ca021c03700b6 0x16e00f85730072 0x7dc2b9838100e5) (w 0x10c106806183e6 0x10e01b801f002a 0xdc00f80610029 0x16406d4061841a)) (q (w 0x45406283b5003a 0x2d400280910702 0x2bc27e401d84b6 0x13a41d983e50a16) (w 0x2d42b982bb07a2 0xe4078405984b6 0x9ac14d82ad0066 0x15cc2ca801d00b2)))) (q (q (q (w 0xec298835100ba 0x7ec0f981f700ce 0x10c030820d03b6 0x6400f80150022) (w 0x30200ec2c7006e 0xb5401c805904d6 0x15cc2ca805b073a 0x7cc01d835100ba)) (q (w 0x81c0ed81e503f6 0x5401b801d02fe 0x38c2ca401d803e 0x72c2d2803386da) (w 0x14ac0194037803a 0xdc00e803f03c6 0x7c27785cc8067 0xde00e801901c6))) (q (q (w 0xdc206838101b9 0xcc00e801f002a 0xe0402b829c803b 0x7c00a8011003a) (w 0x762ac80330216 0xce00e844b0b95 0x9e04a80270009 0x6404980010019)) (q (w 0xa7a01bc01d0b96 0x14402580a90026 0xe60088095004e 0xee05381270419) (w 0x14402984dd00bd 0x34040803b0016 0x36401a8039006e 0x172c00c801101a6))))))) (q (q (q (q (q (w 0x2fa01ac033003a 0x2ac156803986f6 0xdc01dc01f002a 0x172c01a81f7004e) (w 0xd600c8033003a 0xa615580950051 0xdc0548229053d 0x4403b82ab0052)) (q (w 0xd400e85cb0032 0x7401d80188053 0x37c0074037806e 0x7c0a580cf0ba6) (w 0xcc01381f70052 0xdc00e85cb006a 0x9c0fb820d0032 0x742e58019006e))) (q (q (w 0x2400640278066 0xbc2914005800a 0xc2006c2ad0726 0x44056829f0026) (w 0x4c00080448027 0xab41c9800d000a 0x6401380870066 0x5401c801d0b96)) (q (w 0xfcc000c01d003e 0x254011825c800b 0x14d2002c001000a 0x1424782ad06ee) (w 0xb2a002c00107e6 0x3600882730172 0x4400682cf00f5 0x3600080e1000a)))) (q (q (q (w 0x2f4037837d091d 0x4070800500f6 0x12c22f4013801a 0x66049808700ee) (w 0xfcc00682dd0026 0x36000825d01c2 0x9cc05c81af002d 0xfcc00880070126)) (q (w 0x1ea003c00101c2 0x400280070476 0x22c01e4007801a 0x4e023812d01aa) (w 0x35a00bc2dd0031 0x18c00b80d30352 0x8ec03d808704e6 0x97407083f3000a))) (q (q (w 0x1ea00bc3950002 0x1c00b80bd0172 0x1400080e1001a 0x88c0028220800f) (w 0x5e00081c6801b 0xfcc01080110a85 0x360068001002e 0x1292001c0930005)) (q (w 0x25c23840198002 0xb4029801d822e 0x44007801b041e 0xab412e80e1000a) (w 0x72007c00107e6 0x1f200dc0050022 0x21c1f482d108be 0x14008801b0126))))) (q (q (q (q (w 0xfcc156825d01c2 0x6e00380190002 0x5604b83850029 0x1d403680250025) (w 0x5414f82210452 0x44c001807b008e 0x14008800f0036 0x123c12e80e1000e)) (q (w 0x400683f3055a 0x21c07c40038032 0x1403d80f7016e 0x407083f30006) (w 0x2ec07f8312800f 0xc00080e1000e 0x22c0f480ce800f 0x180c07d81d6801b))) (q (q (w 0x10403d80bb0266 0x14087804d03da 0x97407083f30006 0x15a2007c0070002) (w 0x97400b8471012e 0x2ec0068009000e 0xc00083f301c2 0xac02a4007801e)) (q (w 0x1ec05b800d0016 0xfcc0018005000e 0x3c000825d01c2 0x2c0ca8088800f) (w 0x21c22f802b0092 0x12c02980b70126 0x1c023804f00f6 0xfcc070825d001e)))) (w 0x600180050002 0xe000801f00e1 0x123a000c00103dd 0x80030706))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2380489 : (runProg 5 (evenMask 217) (s2380489,get4 s2380489 0) p2380489).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z901 := (m.upC 17 1 [16, 19] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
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
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h15 h16 h59 h79 h92 h95 h97 h103 h112 h115 h117 h125 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u82 := Z884
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u61 := (R u63 (R u59 Z3237 59) 63)
  have u55 := (R u63 (R u59 Z3241 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u66 := Z3894
  have good : Claims4 f s2380489 := ⟨⟨⟨⟨⟨(R u65 Z24 65),Z1551,Z3911,(R u65 Z24 65)⟩,⟨(R u65 Z450 65),(R u98 Z2151 98),Z4063,(R u65 Z450 65)⟩,⟨(R u82 (R u65 Z864 65) 82),Z2652,(R u82 (R u65 Z864 65) 82),(R u82 (R u65 Z864 65) 82)⟩,⟨Z1223,(R u63 (R u59 Z3031 59) 63),Z1223,Z1223⟩⟩,⟨⟨Z139,(R (R (R Z1795 u97 97) u103 103) u115 115),Z3944,Z139⟩,⟨(R Z564 u79 79),(R Z2222 u123 123),Z4122,(R Z564 u79 79)⟩,⟨(R Z967 u115 115),(R u117 Z2781 117),(R Z967 u115 115),(R Z967 u115 115)⟩,⟨Z1280,Z3223,Z1280,Z1280⟩⟩,⟨⟨(R u65 Z238 65),(R u98 Z1936 98),(R Z4006 u115 115),(R u65 Z238 65)⟩,⟨(R Z667 u79 79),Z2307,(R Z4155 u115 115),(R Z667 u79 79)⟩,⟨(R u82 Z1103 82),(R Z2906 u128 128),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1447,Z3595,Z1447,Z1447⟩⟩,⟨⟨(R (R Z351 u79 79) u103 103),Z2053,Z4033,(R (R Z351 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z780 15) 16),Z2374,(R u16 (R u15 Z780 15) 16),(R u16 (R u15 Z780 15) 16)⟩,⟨(R Z1179 u95 95),Z2992,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z1527,Z3830,Z1527,Z1527⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1656 u80 80) u95 95) u128 128),Z3918,(R u65 Z29 65)⟩,⟨Z489,(R u98 Z2161 98),Z4072,Z489⟩,⟨(R u82 Z906 82),Z2693,(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1228,Z3071,Z1228,Z1228⟩⟩,⟨⟨Z176,(R u98 Z1829 98),Z3954,Z176⟩,⟨(R Z613 u80 80),Z2257,(R Z4127 u115 115),(R Z613 u80 80)⟩,⟨(R u82 Z1009 82),(R u117 Z2788 117),(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨(R u82 Z1319 82),(R (R Z3227 u125 125) u128 128),(R u82 Z1319 82),(R u82 Z1319 82)⟩⟩,⟨⟨Z281,(R u98 Z1943 98),Z4017,Z281⟩,⟨Z707,(R Z2323 u125 125),Z4165,Z707⟩,⟨(R u82 Z1113 82),Z2912,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨(R (R Z1473 u31 31) u61 61),Z3733,(R (R Z1473 u31 31) u61 61),(R (R Z1473 u31 31) u61 61)⟩⟩,⟨⟨Z395,(R (R Z2062 u103 103) u112 112),Z4039,Z395⟩,⟨(R u16 (R u15 Z784 15) 16),(R Z2378 u112 112),(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨Z1191,Z3001,Z1191,Z1191⟩,⟨Z1532,Z3875,Z1532,Z1532⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u98 Z1736 98),Z3925,(R u65 Z117 65)⟩,⟨Z512,Z2203,Z4078,Z512⟩,⟨(R u82 Z912 82),(R u117 Z2739 117),(R u82 Z912 82),(R u82 Z912 82)⟩,⟨Z1262,(R (R (R Z3120 u92 92) u123 123) u128 128),Z1262,Z1262⟩⟩,⟨⟨(R Z190 u66 66),(R u98 Z1841 98),Z3982,(R Z190 u66 66)⟩,⟨Z618,Z2269,(R Z4138 u112 112),Z618⟩,⟨(R u117 Z1053 117),(R u127 Z2841 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u82 Z1332 82),Z3337,(R u82 Z1332 82),(R u82 Z1332 82)⟩⟩,⟨⟨Z293,(R u98 Z1950 98),Z4023,Z293⟩,⟨(R Z719 u80 80),(R Z2328 u125 125),(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u82 Z1120 82),Z2958,(R u82 Z1120 82),(R u82 Z1120 82)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3741,(R (R Z1495 u95 95) u125 125),(R (R Z1495 u95 95) u125 125)⟩⟩,⟨⟨(R Z403 u80 80),Z2102,(R Z4044 u115 115),(R Z403 u80 80)⟩,⟨(R u16 Z790 16),(R (R (R Z2430 u79 79) u103 103) u112 112),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨Z1211,Z3016,Z1211,Z1211⟩,⟨Z1536,Z3896,Z1536,Z1536⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u98 Z1742 98),Z3937,(R u65 Z127 65)⟩,⟨Z554,Z2218,Z4117,Z554⟩,⟨Z949,(R (R u117 Z2750 117) u125 125),Z949,Z949⟩,⟨Z1271,(R (R Z3200 u61 61) u64 64),Z1271,Z1271⟩⟩,⟨⟨(R u65 Z231 65),(R u117 Z1888 117),(R Z3994 u103 103),(R u65 Z231 65)⟩,⟨Z651,(R (R Z2297 u47 47) u61 61),Z4148,Z651⟩,⟨(R u117 Z1064 117),(R (R Z2881 u55 55) u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R (R Z1389 u92 92) u95 95) u123 123),Z3538,(R (R (R Z1389 u92 92) u95 95) u123 123),(R (R (R Z1389 u92 92) u95 95) u123 123)⟩⟩,⟨⟨(R u15 Z320 15),Z2019,(R Z4028 u115 115),(R u15 Z320 15)⟩,⟨(R Z723 u80 80),Z2362,(R Z723 u80 80),(R Z723 u80 80)⟩,⟨Z1156,(R Z2962 u123 123),Z1156,Z1156⟩,⟨(R (R Z1499 u95 95) u125 125),Z3763,(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩⟩,⟨⟨(R u65 Z443 65),(R Z2112 u97 97),Z4050,(R u65 Z443 65)⟩,⟨(R u16 Z796 16),(R u98 (R u82 Z2583 82) 98),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1216,(R u63 (R u59 Z3024 59) 63),Z1216,Z1216⟩,⟨Z1541,Z3903,Z1541,Z1541⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1552,(R Z3912 u115 115),(R u65 Z25 65)⟩,⟨(R u65 Z452 65),(R u98 Z2154 98),Z4068,(R u65 Z452 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2690,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1224,(R u63 (R u59 Z3035 59) 63),Z1224,Z1224⟩⟩,⟨⟨Z172,(R u98 Z1826 98),Z3946,Z172⟩,⟨Z595,Z2223,Z4123,Z595⟩,⟨(R u82 Z997 82),(R u117 Z2782 117),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1282,(R (R Z3224 u125 125) u128 128),Z1282,Z1282⟩⟩,⟨⟨(R u65 Z239 65),(R u98 Z1937 98),Z4012,(R u65 Z239 65)⟩,⟨(R Z668 u79 79),Z2311,(R Z4156 u115 115),(R Z668 u79 79)⟩,⟨(R u82 Z1107 82),(R Z2907 u128 128),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R (R Z1469 u31 31) u61 61),Z3596,(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩⟩,⟨⟨(R (R Z352 u79 79) u103 103),Z2056,Z4034,(R (R Z352 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z781 15) 16),Z2375,(R u16 (R u15 Z781 15) 16),(R u16 (R u15 Z781 15) 16)⟩,⟨(R Z1180 u95 95),Z2994,(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z1528,Z3831,Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R (R Z1657 u80 80) u92 92) u95 95) u128 128),Z3921,(R u65 Z31 65)⟩,⟨Z497,Z2197,(R Z4073 u115 115),Z497⟩,⟨(R u82 Z907 82),(R Z2696 u115 115),(R u82 Z907 82),(R u82 Z907 82)⟩,⟨Z1231,Z3111,Z1231,Z1231⟩⟩,⟨⟨Z184,(R u98 Z1836 98),(R Z3955 u115 115),Z184⟩,⟨(R (R Z614 u80 80) u92 92),Z2258,Z4131,(R (R Z614 u80 80) u92 92)⟩,⟨(R u82 Z1012 82),(R u117 Z2789 117),(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨(R u82 Z1322 82),(R u127 Z3260 127),(R u82 Z1322 82),(R u82 Z1322 82)⟩⟩,⟨⟨Z282,(R u98 Z1944 98),Z4018,Z282⟩,⟨Z714,Z2324,Z4167,Z714⟩,⟨(R u82 Z1114 82),Z2946,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨Z1478,Z3735,Z1478,Z1478⟩⟩,⟨⟨(R Z400 u80 80),Z2064,Z4040,(R Z400 u80 80)⟩,⟨(R u16 (R u15 Z785 15) 16),(R Z2379 u112 112),(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨Z1192,Z3003,Z1192,Z1192⟩,⟨Z1533,Z3879,Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u98 Z1737 98),(R Z3931 u112 112),(R u65 Z118 65)⟩,⟨Z542,Z2207,(R (R Z4105 u103 103) u112 112),Z542⟩,⟨(R u82 Z914 82),(R u117 Z2742 117),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1265,(R (R (R Z3122 u92 92) u123 123) u128 128),Z1265,Z1265⟩⟩,⟨⟨(R Z191 u66 66),Z1850,Z3984,(R Z191 u66 66)⟩,⟨(R u15 Z622 15),(R Z2271 u112 112),(R Z4139 u112 112),(R u15 Z622 15)⟩,⟨Z1057,(R u127 (R u117 Z2847 117) 127),Z1057,Z1057⟩,⟨(R u82 Z1334 82),Z3339,(R u82 Z1334 82),(R u82 Z1334 82)⟩⟩,⟨⟨Z300,(R (R Z1979 u47 47) u55 55),Z4024,Z300⟩,⟨(R Z720 u80 80),Z2329,(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u82 Z1121 82),(R (R Z2959 u123 123) u125 125),(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R (R Z1496 u95 95) u125 125),Z3758,(R (R Z1496 u95 95) u125 125),(R (R Z1496 u95 95) u125 125)⟩⟩,⟨⟨(R Z404 u80 80),Z2103,Z4046,(R Z404 u80 80)⟩,⟨(R u16 Z792 16),(R (R Z2456 u47 47) u64 64),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1213,Z3017,Z1213,Z1213⟩,⟨Z1538,Z3899,Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3938,(R u65 Z128 65)⟩,⟨Z558,(R Z2219 u123 123),(R Z4118 u115 115),Z558⟩,⟨Z951,(R (R u117 Z2751 117) u125 125),Z951,Z951⟩,⟨Z1273,Z3220,Z1273,Z1273⟩⟩,⟨⟨(R u65 Z232 65),(R u117 Z1898 117),Z3996,(R u65 Z232 65)⟩,⟨Z652,(R (R Z2299 u47 47) u61 61),Z4150,Z652⟩,⟨(R u117 Z1065 117),(R (R Z2884 u55 55) u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R (R (R Z1390 u92 92) u95 95) u123 123),Z3543,(R (R (R Z1390 u92 92) u95 95) u123 123),(R (R (R Z1390 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z329,Z2020,Z4030,Z329⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),Z2363,(R (R (R u15 Z750 15) u31 31) u47 47),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1161,(R (R Z2964 u123 123) u125 125),Z1161,Z1161⟩,⟨Z1500,Z3826,Z1500,Z1500⟩⟩,⟨⟨(R u65 Z446 65),(R Z2115 u97 97),(R Z4056 u112 112),(R u65 Z446 65)⟩,⟨(R u16 Z797 16),(R u98 (R u82 Z2586 82) 98),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1217,(R u63 (R u59 Z3025 59) 63),Z1217,Z1217⟩,⟨Z1542,(R Z3906 u103 103),Z1542,Z1542⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z1654 u92 92) u95 95) u128 128),Z3916,(R u65 Z26 65)⟩,⟨Z455,(R u98 Z2157 98),Z4069,Z455⟩,⟨(R u82 Z901 82),Z2691,(R u82 Z901 82),(R u82 Z901 82)⟩,⟨Z1225,(R u63 (R u59 Z3036 59) 63),Z1225,Z1225⟩⟩,⟨⟨Z173,(R u98 Z1827 98),Z3950,Z173⟩,⟨Z606,Z2252,(R Z4124 u112 112),Z606⟩,⟨(R u82 Z1000 82),(R u117 Z2783 117),(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1285,(R (R Z3225 u125 125) u128 128),Z1285,Z1285⟩⟩,⟨⟨Z244,(R u98 Z1938 98),Z4014,Z244⟩,⟨(R Z670 u79 79),Z2313,(R Z4157 u115 115),(R Z670 u79 79)⟩,⟨(R u82 Z1108 82),(R Z2909 u128 128),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R (R Z1470 u31 31) u61 61),Z3682,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩⟩,⟨⟨Z382,(R (R Z2058 u103 103) u112 112),Z4035,Z382⟩,⟨(R u16 (R u15 Z782 15) 16),(R Z2376 u112 112),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R Z1181 u95 95),Z2995,(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z1529,Z3873,Z1529,Z1529⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R Z1658 u80 80) u92 92) u128 128),Z3922,(R (R (R u65 Z34 65) u66 66) u97 97)⟩,⟨(R Z509 u66 66),Z2198,Z4076,(R Z509 u66 66)⟩,⟨(R u82 Z909 82),(R u117 Z2727 117),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1235,(R (R Z3118 u123 123) u128 128),Z1235,Z1235⟩⟩,⟨⟨Z185,(R u98 Z1837 98),Z3959,Z185⟩,⟨(R (R Z616 u80 80) u92 92),Z2259,(R Z4134 u112 112),(R (R Z616 u80 80) u92 92)⟩,⟨Z1023,Z2805,Z1023,Z1023⟩,⟨(R u82 Z1323 82),(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R u82 Z1323 82),(R u82 Z1323 82)⟩⟩,⟨⟨Z287,(R u98 Z1948 98),Z4019,Z287⟩,⟨Z716,(R Z2325 u125 125),Z716,Z716⟩,⟨(R u82 Z1115 82),Z2947,(R u82 Z1115 82),(R u82 Z1115 82)⟩,⟨Z1479,Z3738,Z1479,Z1479⟩⟩,⟨⟨(R Z401 u80 80),Z2093,(R Z4041 u112 112),(R Z401 u80 80)⟩,⟨(R u16 (R u15 Z786 15) 16),(R Z2381 u112 112),(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨Z1202,Z3004,Z1202,Z1202⟩,⟨Z1534,Z3881,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u98 Z1739 98),Z3933,(R u65 Z125 65)⟩,⟨Z547,Z2209,(R (R Z4108 u103 103) u115 115),Z547⟩,⟨(R u82 (R Z916 u66 66) 82),(R (R u117 Z2747 117) u125 125),(R u82 (R Z916 u66 66) 82),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1267,Z3177,Z1267,Z1267⟩⟩,⟨⟨(R u65 Z225 65),Z1852,Z3986,(R u65 Z225 65)⟩,⟨(R u15 Z634 15),(R Z2275 u112 112),(R Z4140 u112 112),(R u15 Z634 15)⟩,⟨(R u117 Z1058 117),Z2859,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1341,Z3462,Z1341,Z1341⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z1982 u47 47) u55 55),(R Z4025 u112 112),(R u15 Z308 15)⟩,⟨(R Z721 u80 80),Z2332,(R Z721 u80 80),(R Z721 u80 80)⟩,⟨Z1129,(R (R Z2960 u123 123) u125 125),Z1129,Z1129⟩,⟨(R (R Z1497 u95 95) u125 125),Z3759,(R (R Z1497 u95 95) u125 125),(R (R Z1497 u95 95) u125 125)⟩⟩,⟨⟨(R Z405 u80 80),Z2106,Z4047,(R Z405 u80 80)⟩,⟨(R u16 Z794 16),(R (R Z2538 u97 97) u115 115),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1214,(R u63 (R u59 Z3019 59) 63),Z1214,Z1214⟩,⟨Z1539,Z3900,Z1539,Z1539⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1746,Z3939,(R u65 Z129 65)⟩,⟨(R Z559 u79 79),(R Z2220 u123 123),Z4120,(R Z559 u79 79)⟩,⟨Z960,(R (R u117 Z2752 117) u125 125),Z960,Z960⟩,⟨Z1274,Z3221,Z1274,Z1274⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z1900 u97 97) u103 103),Z3998,(R u65 Z233 65)⟩,⟨Z653,(R (R Z2300 u47 47) u61 61),Z4152,Z653⟩,⟨(R u117 Z1069 117),Z2897,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R (R Z1392 u92 92) u95 95) u123 123),Z3589,(R (R (R Z1392 u92 92) u95 95) u123 123),(R (R (R Z1392 u92 92) u95 95) u123 123)⟩⟩,⟨⟨Z332,Z2021,Z4031,Z332⟩,⟨(R u16 (R u15 Z778 15) 16),Z2364,(R u16 (R u15 Z778 15) 16),(R u16 (R u15 Z778 15) 16)⟩,⟨Z1162,Z2965,Z1162,Z1162⟩,⟨Z1504,Z3827,Z1504,Z1504⟩⟩,⟨⟨(R u65 Z447 65),(R u98 Z2145 98),Z4058,(R u65 Z447 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 (R u82 Z2587 82) 98),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1218,(R u63 (R u59 Z3029 59) 63),Z1218,Z1218⟩,⟨Z1545,Z3907,Z1545,Z1545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R (R Z1655 u80 80) u92 92) u95 95) u128 128),Z3917,(R u65 Z28 65)⟩,⟨Z486,(R u98 Z2160 98),(R Z4070 u112 112),Z486⟩,⟨(R u82 Z902 82),Z2692,(R u82 Z902 82),(R u82 Z902 82)⟩,⟨Z1226,(R u63 (R u59 Z3037 59) 63),Z1226,Z1226⟩⟩,⟨⟨Z175,(R u98 Z1828 98),(R Z3952 u112 112),Z175⟩,⟨(R (R Z612 u80 80) u92 92),Z2253,Z4126,(R (R Z612 u80 80) u92 92)⟩,⟨(R u82 Z1008 82),(R u117 Z2787 117),(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1286,(R (R Z3226 u125 125) u128 128),Z1286,Z1286⟩⟩,⟨⟨Z275,(R u98 Z1942 98),Z4016,Z275⟩,⟨Z703,Z2317,Z4162,Z703⟩,⟨(R u82 Z1109 82),(R Z2910 u128 128),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R (R Z1471 u31 31) u61 61),Z3684,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩⟩,⟨⟨Z389,(R (R Z2059 u103 103) u112 112),(R Z4038 u103 103),Z389⟩,⟨(R u16 (R u15 Z783 15) 16),(R Z2377 u112 112),(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨Z1182,Z2997,Z1182,Z1182⟩,⟨Z1530,Z3874,Z1530,Z1530⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u98 Z1735 98),Z3923,(R u65 Z115 65)⟩,⟨(R Z510 u66 66),Z2200,Z4077,(R Z510 u66 66)⟩,⟨(R u82 Z910 82),(R u117 Z2733 117),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1248,(R (R (R Z3119 u92 92) u123 123) u128 128),Z1248,Z1248⟩⟩,⟨⟨Z186,(R u98 Z1839 98),Z3960,Z186⟩,⟨(R (R Z617 u80 80) u92 92),Z2265,(R (R Z4135 u112 112) u115 115),(R (R Z617 u80 80) u92 92)⟩,⟨Z1052,(R u127 (R u117 Z2834 117) 127),Z1052,Z1052⟩,⟨(R u82 Z1331 82),Z3335,(R u82 Z1331 82),(R u82 Z1331 82)⟩⟩,⟨⟨Z288,(R u98 Z1949 98),(R Z4022 u103 103),Z288⟩,⟨(R Z718 u80 80),(R Z2326 u125 125),(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u82 Z1119 82),Z2948,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z1490,Z3739,Z1490,Z1490⟩⟩,⟨⟨Z402,Z2094,Z4043,Z402⟩,⟨(R u16 (R u15 Z787 15) 16),(R u127 Z2420 127),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨Z1210,Z3015,Z1210,Z1210⟩,⟨Z1535,Z3895,Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u98 Z1740 98),(R Z3934 u115 115),(R u65 Z126 65)⟩,⟨Z548,(R Z2217 u123 123),(R Z4115 u112 112),Z548⟩,⟨Z948,(R (R u117 Z2748 117) u125 125),Z948,Z948⟩,⟨Z1268,(R (R Z3198 u61 61) u64 64),Z1268,Z1268⟩⟩,⟨⟨(R u65 Z226 65),(R u117 Z1886 117),Z3988,(R u65 Z226 65)⟩,⟨Z650,Z2276,(R Z4142 u115 115),Z650⟩,⟨(R u117 Z1059 117),(R (R Z2880 u55 55) u64 64),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1381,Z3536,Z1381,Z1381⟩⟩,⟨⟨(R u15 Z309 15),Z2011,Z4027,(R u15 Z309 15)⟩,⟨Z722,Z2339,Z722,Z722⟩,⟨(R (R Z1153 u31 31) u55 55),(R (R Z2961 u123 123) u125 125),(R (R Z1153 u31 31) u55 55),(R (R Z1153 u31 31) u55 55)⟩,⟨(R Z1498 u125 125),Z3762,(R Z1498 u125 125),(R Z1498 u125 125)⟩⟩,⟨⟨(R u65 Z437 65),(R Z2111 u97 97),Z4048,(R u65 Z437 65)⟩,⟨(R u16 Z795 16),(R u98 (R u82 Z2577 82) 98),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1215,(R u63 (R u59 Z3023 59) 63),Z1215,Z1215⟩,⟨Z1540,Z3901,Z1540,Z1540⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z1781,Z3942,(R u65 Z130 65)⟩,⟨(R Z560 u79 79),(R Z2221 u123 123),Z4121,(R Z560 u79 79)⟩,⟨(R Z966 u115 115),Z2753,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨Z1277,Z3222,Z1277,Z1277⟩⟩,⟨⟨(R u65 Z237 65),(R u98 Z1932 98),(R Z4000 u112 112),(R u65 Z237 65)⟩,⟨(R Z666 u79 79),Z2304,(R Z4154 u115 115),(R Z666 u79 79)⟩,⟨Z1070,Z2898,Z1070,Z1070⟩,⟨(R (R Z1393 u95 95) u123 123),Z3591,(R (R Z1393 u95 95) u123 123),(R (R Z1393 u95 95) u123 123)⟩⟩,⟨⟨(R (R Z350 u79 79) u103 103),Z2031,Z4032,(R (R Z350 u79 79) u103 103)⟩,⟨(R u16 (R u15 Z779 15) 16),Z2365,(R u16 (R u15 Z779 15) 16),(R u16 (R u15 Z779 15) 16)⟩,⟨(R Z1177 u95 95),Z2966,(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z1510,Z3829,Z1510,Z1510⟩⟩,⟨⟨(R u65 Z449 65),(R u98 Z2148 98),(R Z4059 u115 115),(R u65 Z449 65)⟩,⟨(R u82 (R u65 Z862 65) 82),Z2647,(R u82 (R u65 Z862 65) 82),(R u82 (R u65 Z862 65) 82)⟩,⟨Z1222,(R u63 (R u59 Z3030 59) 63),Z1222,Z1222⟩,⟨Z1548,(R Z3909 u112 112),Z1548,Z1548⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2380489 ok2380489)
