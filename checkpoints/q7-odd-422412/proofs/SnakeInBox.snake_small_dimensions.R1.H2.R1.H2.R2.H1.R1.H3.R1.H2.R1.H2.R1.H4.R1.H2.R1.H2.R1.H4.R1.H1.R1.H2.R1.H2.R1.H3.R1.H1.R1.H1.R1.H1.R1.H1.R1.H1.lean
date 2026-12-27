import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s2571225 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16912449632) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 31339772796967) (lf 138553297944788) (lf 3277113)) (node (lf 936845489248256140) (lf 1507504) (lf 108807751456828358694338600) (lf 3342697)) (node (lf 14966513807) (lf 14027432139) (lf 132507057856689) (lf 639004)) (node (lf 11142112670088899674126) (lf 16443416725) (lf 70926889558125) (lf 128655075131446))) (node (node (node (lf 9597689991) (lf 138553901154406) (lf 9597689991) (lf 9597689991)) (lf 66524279136297) (lf 53332287299617) (lf 3342661)) (node (lf 14161240211) (lf 47834058006599) (lf 131407546245347) (lf 3539313)) (node (lf 10773348927599370633250) (lf 1712209) (lf 134706483716275) (lf 12482723875)) (node (lf 26941189365777) (lf 972895731106496662) (lf 1056831) (lf 136351925076026))) (node (node (lf 10403029131) (lf 11584834534455804051498) (lf 827491) (lf 3359063)) (node (lf 14429642887) (lf 5973352521) (lf 68726792478765) (lf 3391869)) (node (lf 819750800901554310) (lf 63228026200147) (lf 112434676543674628493180980) (lf 16107044899)) (node (lf 63225878470707) (lf 16711885013) (lf 3350935) (lf 15435874382))) (node (node (lf 9961593089371192508422) (lf 68723570860077) (lf 131407143526599) (lf 3440993)) (node (lf 32437539397643) (lf 50033081278475) (lf 16175194287) (lf 117657408552976)) (node (lf 90068884478223274941366282) (lf 981902380739747986) (lf 66528306077753) (lf 15369355310)) (node (lf 3825639475) (lf 999920078253801626) (lf 3260709) (lf 14630518874)))) (node (node (node (node (lf 1204363) (lf 16107044965) (lf 1204363) (lf 1204363)) (lf 34638307581975) (lf 6510338135) (lf 3473723)) (node (lf 1812127763) (lf 680003) (lf 136904835915977) (lf 3178861)) (node (lf 14899429518) (lf 15906513101) (lf 1085498367919390896) (lf 827420)) (node (lf 97318524510351) (lf 12617996333166656897094) (lf 14020102025498824900700) (lf 138550679928886))) (node (node (node (lf 13355835527) (lf 138554169589866) (lf 13355835527) (lf 13355835527)) (lf 16711622839) (lf 106390194929471084095471648) (lf 3375433)) (node (lf 1237015) (lf 56630151012359) (lf 130307900334251) (lf 3277173)) (node (lf 1368103) (lf 53331750412305) (lf 134156727763122) (lf 14362001443)) (node (lf 62125695688721) (lf 53332287348821) (lf 1949918) (lf 786499))) (node (node (lf 13624270987) (lf 103916399648939) (lf 1876195) (lf 3490135)) (node (lf 118209782145171) (lf 14027399367) (lf 110016382146554406048989228) (lf 3383707)) (node (lf 7046766631) (lf 63227757748243) (lf 136905641320629) (lf 16643981347)) (node (lf 100617462112403) (lf 50033349713947) (lf 3547567) (lf 16643981390))) (node (node (lf 11745222795) (lf 12685107381) (lf 1071984270166769830) (lf 3539297)) (node (lf 50031738707979) (lf 129207314784459) (lf 1080995317913796782) (lf 126453501706256)) (node (lf 129205167022219) (lf 5973385299) (lf 13872528070710125199416) (lf 133052584837166)) (node (lf 7852204085) (lf 53332555817037) (lf 3162411) (lf 128657491050586)))) (node (node (node (node (lf 1105927) (lf 16643981413) (lf 1105927) (lf 1105927)) (lf 11437260579116744491030) (lf 6376054863) (lf 3326269)) (node (lf 5570453523) (lf 1679561) (lf 1117024664621449416) (lf 3342701)) (node (lf 319523) (lf 44535523139655) (lf 64329148555347) (lf 16107044892)) (node (lf 96218744414351) (lf 122610110882003) (lf 139104664527069) (lf 119859250413626))) (node (node (node (lf 9731907719) (lf 136355683172466) (lf 9731907719) (lf 9731907719)) (lf 16711622837) (lf 106993846205060452603936802) (lf 3408207)) (node (lf 1252047976952643590) (lf 127008023060679) (lf 1071986469458493610) (lf 3375481)) (node (lf 30239724199943) (lf 62128917192777) (lf 68727597867123) (lf 786467)) (node (lf 16174686353) (lf 66526963769417) (lf 8658034801) (lf 16107044931))) (node (node (lf 13691363466) (lf 846779546229620890) (lf 1892455) (lf 3391835)) (node (lf 118209782145159) (lf 15638077641) (lf 132507057873101) (lf 3506559)) (node (lf 1400875) (lf 102158438020455122562727954) (lf 139104933028053) (lf 100067235512366)) (node (lf 133603213631667) (lf 12765570287405265141786) (lf 3277077) (lf 14362124374))) (node (node (lf 18143082831881) (lf 4228341815) (lf 62129454243913) (lf 3342691)) (node (lf 14698111115) (lf 128656552321162) (lf 62129454063665) (lf 136349106503696)) (node (lf 7315234859) (lf 7852499029) (lf 136905641238713) (lf 12214362166)) (node (lf 12148170901) (lf 68725987057749) (lf 3457327) (lf 138553095848026)))) (node (node (node (node (lf 2617434119) (lf 128658296356966) (lf 2617434119) (lf 2617434119)) (lf 101167352037526) (lf 53332555800657) (lf 3195205)) (node (lf 10403111059) (lf 1876173) (lf 1630362445917470794) (lf 3441009)) (node (lf 1368227) (lf 12322848423588720623686) (lf 1666395641519816754) (lf 11677319203)) (node (lf 1071953480082866318) (lf 118211661586583) (lf 139104597409980) (lf 126456320278586))) (node (node (lf 1812062219) (lf 33539064487979) (lf 1053968771944571042) (lf 3162451)) (node (lf 1237127) (lf 1646665) (lf 68727060930667) (lf 3506553)) (node (lf 88858040197222780681601030) (lf 114912656949392) (lf 68727329415221) (lf 15435874339)) (node (lf 63225610018867) (lf 14564384981) (lf 3187075) (lf 14630469710))) (node (node (lf 43431850270727) (lf 102816283967642) (lf 1612345848116297766) (lf 3539291)) (node (lf 118759605059720) (lf 1663051) (lf 1135037413930598604) (lf 95667175669776)) (node (lf 32438747488267) (lf 133605361377491) (lf 9298262528114529304756) (lf 117659421818926)) (node (lf 8929061901273753084066) (lf 122610245066955) (lf 3522845) (lf 131955757547606))) (node (node (lf 44533509529617) (lf 12617973936) (lf 66528037642313) (lf 3457383)) (node (lf 33537319477275) (lf 7315497035) (lf 13577380161131920359472) (lf 11677319196)) (node (lf 1433647) (lf 14832836821) (lf 136905573990584) (lf 12214599734)) (node (lf 12685058197) (lf 68725987057693) (lf 3408183) (lf 15704342624))))) (node (node (node (node (node (lf 1138823) (lf 15436914790) (lf 1138823) (lf 1138823)) (lf 34638441930775) (lf 138553297944780) (lf 3359035)) (node (lf 936845489248256136) (lf 12617973936) (lf 108807751488355205353373736) (lf 3391851)) (node (lf 10335993998) (lf 14832738507) (lf 132507057660081) (lf 14362001436)) (node (lf 11142112670088899641358) (lf 1761367) (lf 68727329366109) (lf 131953610063926))) (node (node (node (lf 11208302727) (lf 131957099724906) (lf 11208302727) (lf 11208302727)) (lf 1405189058262892584) (lf 106390194929471084095537232) (lf 3162439)) (node (lf 14161436819) (lf 56630151028807) (lf 131407546245323) (lf 3359091)) (node (lf 1482915) (lf 53331750412365) (lf 134706483585203) (lf 12483584058)) (node (lf 62125695688749) (lf 999917878962077846) (lf 778303) (lf 138550948364346))) (node (node (lf 11476770955) (lf 11584834534455804051482) (lf 860261) (lf 3408215)) (node (lf 14429905047) (lf 7047094345) (lf 59930564993069) (lf 3416479)) (node (lf 1035923583015338118) (lf 63227623530515) (lf 112434676557187076642734132) (lf 16107462768)) (node (lf 63225610002451) (lf 16711885001) (lf 3449251) (lf 15704342606))) (node (node (lf 9731956875) (lf 68723570860061) (lf 131407143526567) (lf 3473761)) (node (lf 50029725442059) (lf 58829174300683) (lf 16040943847) (lf 119856431841296)) (node (lf 102816082649227) (lf 1089988771796639890) (lf 66528305946681) (lf 126455514972206)) (node (lf 4094074931) (lf 999919527894007962) (lf 3309861) (lf 14630559834)))) (node (node (node (node (lf 1335435) (lf 16108003440) (lf 1335435) (lf 1335435)) (lf 11437260579666835947558) (lf 6510338127) (lf 3506491)) (node (lf 5570224147) (lf 811075) (lf 136905372803273) (lf 3244397)) (node (lf 14899396750) (lf 15906611405) (lf 1085498367650955440) (lf 1875996)) (node (lf 97318524477583) (lf 12617996333166656897046) (lf 14020102025498824900668) (lf 12482797626))) (node (node (node (lf 11208417415) (lf 133057014022256) (lf 11208417415) (lf 11208417415)) (lf 16711622839) (lf 106390194929471083827036192) (lf 3162443)) (node (lf 47832446984211) (lf 56630687883271) (lf 131407411962059) (lf 3309941)) (node (lf 30239724216359) (lf 62127843434513) (lf 1099011914909499570) (lf 14362632278)) (node (lf 11216124826914660876304) (lf 53332287348809) (lf 8658067577) (lf 1876035))) (node (node (lf 11476885643) (lf 103916399648923) (lf 1908965) (lf 3178841)) (node (lf 12282159239) (lf 14564270279) (lf 110016824868412175078228012) (lf 3408255)) (node (lf 3825606697) (lf 63228026183699) (lf 139104664576213) (lf 16644333688)) (node (lf 133602945179827) (lf 12765570287955625001034) (lf 3383707) (lf 16912449614))) (node (node (lf 11745222791) (lf 16980091067) (lf 1071983720075411622) (lf 3162467)) (node (lf 12550627475) (lf 129206375243915) (lf 1974385) (lf 128652524994576)) (node (lf 837765199679471754) (lf 6241820755) (lf 13872528070710125068344) (lf 136351119769646)) (node (lf 7852236853) (lf 68725987057755) (lf 3359023) (lf 131956025983066)))) (node (node (node (node (lf 1543626759) (lf 16644874360) (lf 1543626759) (lf 1543626759)) (lf 828762948696850582) (lf 14967070935) (lf 3350935)) (node (lf 10134659219) (lf 1745097) (lf 1925227) (lf 3285391)) (node (lf 352291) (lf 44535523139599) (lf 64329148424243) (lf 16241279004)) (node (lf 131403384938639) (lf 119311441748167) (lf 139104664527037) (lf 12483035194))) (node (node (node (lf 13490069641) (lf 138554706460786) (lf 13490069641) (lf 13490069641)) (lf 2039993) (lf 106994141352965631956762658) (lf 3440975)) (node (lf 1237139) (lf 127008023044231) (lf 1062978719843958954) (lf 3408249)) (node (lf 56628540203047) (lf 62128917192721) (lf 66528306159701) (lf 1335392)) (node (lf 131953275027600) (lf 12691900403601495457864) (lf 8658034785) (lf 16241279043))) (node (node (lf 1171471) (lf 103366643826858) (lf 57731273482311) (lf 3440987)) (node (lf 12416376969) (lf 15638143177) (lf 139104127639757) (lf 3539327)) (node (lf 32438747504683) (lf 120410953392339) (lf 139104933028021) (lf 102266258800686)) (node (lf 133602945163411) (lf 122610379350227) (lf 3162391) (lf 15369683030))) (node (node (lf 26940249612303) (lf 4228341807) (lf 62129454243881) (lf 3359079)) (node (lf 14698373275) (lf 1679437) (lf 13577380161132188991568) (lf 138548129792016)) (node (lf 4094042157) (lf 14564368595) (lf 136904835801273) (lf 12214452278)) (node (lf 16443154611) (lf 53332555767837) (lf 3506479) (lf 827488)))) (node (node (node (node (lf 4764917767) (lf 131956831289446) (lf 4764917767) (lf 4764917767)) (lf 100617260679318) (lf 53332555800609) (lf 3227973)) (node (lf 12013723795) (lf 1876181) (lf 1630362445917470762) (lf 3457393)) (node (lf 1400995) (lf 12322848423588720623630) (lf 1666395641519685682) (lf 11678277678)) (node (lf 1071953480082833550) (lf 999917878962176198) (lf 139104597278908) (lf 128655343566906))) (node (node (lf 5033287691) (lf 33539064487963) (lf 1089997568963535010) (lf 3277139)) (node (lf 1499287) (lf 5436416071) (lf 62129722712141) (lf 3187075)) (node (lf 100617059360903) (lf 1728595) (lf 68727597867093) (lf 15436374118)) (node (lf 63225878454323) (lf 136903762043081) (lf 3260675) (lf 786510))) (node (node (lf 43433863553039) (lf 1548349) (lf 1612345848116068390) (lf 3318163)) (node (lf 118759605043336) (lf 50033081294923) (lf 1135039063399366860) (lf 100065222246416)) (node (lf 58827831894059) (lf 120410953375891) (lf 9298276040562678857908) (lf 119858445107246)) (node (lf 8929043885775664726162) (lf 120410684874907) (lf 3178789) (lf 133055269191766))) (node (node (lf 97316511015049) (lf 12617973936) (lf 66528037642281) (lf 3506535)) (node (lf 51129505521691) (lf 6241787981) (lf 132507192107241) (lf 12214255644)) (node (lf 26941189349415) (lf 16443449557) (lf 136904768684216) (lf 12214640694)) (node (lf 16443220149) (lf 139103053766869) (lf 3424567) (lf 16107044960))))) (node (node (node (node (node (lf 1204359) (lf 15704342629) (lf 1204359) (lf 1204359)) (lf 34638307680279) (lf 1826911) (lf 3391803)) (node (lf 1204243) (lf 581699) (lf 136905372803303) (lf 3457387)) (node (lf 122056126677134) (lf 15906480331) (lf 1085498367919587536) (lf 14630469660)) (node (lf 11142112669538808283150) (lf 48934106587207) (lf 68727329235005) (lf 133053121708086))) (node (node (node (lf 10134610055) (lf 133056611369066) (lf 10134610055) (lf 10134610055)) (lf 12416639157) (lf 106389051217826615441096736) (lf 3211591)) (node (lf 1243039680132456466) (lf 56630687948871) (lf 131407546245291) (lf 3391859)) (node (lf 1876149) (lf 53331750412361) (lf 134156727894226) (lf 639011)) (node (lf 26941189333009) (lf 999917328870719638) (lf 210015311609918) (lf 639043))) (node (node (lf 10403045515) (lf 11584834534455803985946) (lf 893029) (lf 3424599)) (node (lf 12282159251) (lf 7047159881) (lf 68727060930637) (lf 3506557)) (node (lf 1035927981061849222) (lf 63228026216531) (lf 139104933028083) (lf 16241279011)) (node (lf 63225878437907) (lf 1117012018962530504) (lf 3482023) (lf 16107044942))) (node (node (lf 9731956871) (lf 11658617006051033448476) (lf 1071984270166999238) (lf 3490145)) (node (lf 50031738724379) (lf 99740291179273090748661770) (lf 16040943791) (lf 9664462864)) (node (lf 129205167055019) (lf 1089990970819895442) (lf 66527500640313) (lf 128654538260526)) (node (lf 7852171315) (lf 1810525) (lf 3326245) (lf 15369715802)))) (node (node (node (node (lf 1335443) (lf 16241279077) (lf 1335443) (lf 1335443)) (lf 11437260579666835947542) (lf 6376087639) (lf 3522875)) (node (lf 3422773267) (lf 630857) (lf 1080992019110461640) (lf 3260781)) (node (lf 122056126677134) (lf 14832738445) (lf 1085497268139327664) (lf 15435874332)) (node (lf 131403519221927) (lf 12617996333166656798742) (lf 14020102025498824769596) (lf 12482887738))) (node (node (node (lf 13355901063) (lf 136355548954736) (lf 13355901063) (lf 13355901063)) (lf 1515701) (lf 1859683) (lf 3293515)) (node (lf 47832446984199) (lf 98530627489893313900199942) (lf 1071986469458690250) (lf 3342709)) (node (lf 56628003282983) (lf 62128917192781) (lf 133605831098546) (lf 14630469667)) (node (lf 11879702673) (lf 66526963769431) (lf 8658067569) (lf 15435874371))) (node (node (lf 13624369291) (lf 103916399583387) (lf 1941733) (lf 3211609)) (node (lf 14429642887) (lf 15638012103) (lf 110016824881924623227781164) (lf 3441023)) (node (lf 7046832169) (lf 102157552558725185994768402) (lf 139104664576181) (lf 16912449571)) (node (lf 133603213615283) (lf 12765570287955625000986) (lf 3522823) (lf 119861129461846))) (node (node (lf 783705509597364358) (lf 16980091061) (lf 1908841) (lf 3260771)) (node (lf 14698111123) (lf 129207314768011) (lf 62129722695761) (lf 131951059927056)) (node (lf 1053937981793255562) (lf 7852433491) (lf 13872528070709319761976) (lf 138550143057966)) (node (lf 12416622771) (lf 53332555816989) (lf 3408175) (lf 133055537627226)))) (node (node (node (node (lf 2617368583) (lf 16912449637) (lf 2617368583) (lf 2617368583)) (lf 101167352135846) (lf 1827035) (lf 3547567)) (node (lf 10403094675) (lf 1876169) (lf 59930564976683) (lf 3375473)) (node (lf 417827) (lf 44535523106831) (lf 63228563054643) (lf 16643981340)) (node (lf 792729753094504590) (lf 119311441748119) (lf 139104127525053) (lf 12483076154))) (node (node (node (lf 109960827576454) (lf 138555109113976) (lf 109960827576454) (lf 109960827576454)) (lf 1531963) (lf 106994141370980030466244642) (lf 3457359)) (node (lf 12282159251) (lf 117661167575174) (lf 1071985919098699946) (lf 3424633)) (node (lf 56628003266567) (lf 132505178579089) (lf 66528306159669) (lf 1876003)) (node (lf 1466419) (lf 12691900407449987481672) (lf 8657969249) (lf 16643981379))) (node (node (lf 25839664226315) (lf 103366643826842) (lf 57731273482279) (lf 3473755)) (node (lf 101165137297544) (lf 14564270217) (lf 139104396091597) (lf 9663905808)) (node (lf 58827026571307) (lf 133605092925651) (lf 136905641074869) (lf 11677491246)) (node (lf 133603213598867) (lf 121510733439179) (lf 3277079) (lf 126458199326806))) (node (node (lf 44532435656719) (lf 4228309039) (lf 66527500755017) (lf 3408231)) (node (lf 120409073868939) (lf 5436448843) (lf 13577380161132188991536) (lf 286748)) (node (lf 7315267629) (lf 14832804051) (lf 136905574121688) (lf 117659958689846)) (node (lf 12685090997) (lf 68725987057741) (lf 3522863) (lf 1876064)))) (node (node (node (node (lf 4765048839) (lf 133056342933606) (lf 4765048839) (lf 4765048839)) (lf 1515577) (lf 53332555735073) (lf 3260741)) (node (lf 14161207443) (lf 125358554317000) (lf 1630362445917274154) (lf 3482023)) (node (lf 1466531) (lf 12322848423588720590862) (lf 1666395090623021106) (lf 12214255651)) (node (lf 1071952929991475342) (lf 8191327264458147414166) (lf 139104060407996) (lf 131953878499386))) (node (node (lf 2885902347) (lf 33539064422427) (lf 1089999767986790562) (lf 3293523)) (node (lf 1761431) (lf 5973286983) (lf 62129722712109) (lf 3219847)) (node (lf 127005875364007) (lf 50033618231379) (lf 68727597867061) (lf 15704342563)) (node (lf 63225475784723) (lf 14564384969) (lf 3293443) (lf 827470))) (node (node (lf 43433863536651) (lf 68723570860085) (lf 1612345298024710182) (lf 3375457)) (node (lf 1269787) (lf 58829174317131) (lf 16175194347) (lf 102264245534736)) (node (lf 58827026554891) (lf 133605092909203) (lf 2039929) (lf 11677728814)) (node (lf 8929061900174174208146) (lf 999920078253867210) (lf 3195173) (lf 136353804124246))) (node (node (lf 792713258540826760) (lf 1540280) (lf 62129453998121) (lf 3211625)) (node (lf 85837127663781805736280084) (lf 7315529805) (lf 132507192074417) (lf 12482723868)) (node (lf 25841409253391) (lf 14564368533) (lf 1121530463204868280) (lf 15369420854)) (node (lf 16443154581) (lf 139103053766861) (lf 3473719) (lf 16241279072))))) (node (node (node (node (node (lf 1335431) (lf 15705350250) (lf 1335431) (lf 1335431)) (lf 30239992635415) (lf 6510338139) (lf 3440955)) (node (lf 5570207763) (lf 614467) (lf 132506789404873) (lf 3506539)) (node (lf 14899429526) (lf 14832771277) (lf 1085498367919587504) (lf 786460)) (node (lf 97318524510375) (lf 48934106488855) (lf 68726792364093) (lf 136351656640566))) (node (node (node (lf 11208351879) (lf 136355146301546) (lf 11208351879) (lf 11208351879)) (lf 1515703) (lf 106390194929471084095537184) (lf 3342663)) (node (lf 116560313360530) (lf 47834057990151) (lf 130307900334283) (lf 3424627)) (node (lf 15302295714) (lf 62128917192783) (lf 134156727894194) (lf 1335374)) (node (lf 62125695688745) (lf 1777753) (lf 1958111) (lf 14362001475))) (node (node (lf 11476787339) (lf 11584834533905444192282) (lf 958565) (lf 3473751)) (node (lf 14429642899) (lf 99135754527527676485877768) (lf 68727060930605) (lf 3359103)) (node (lf 3288670247) (lf 50033618214931) (lf 136905641320661) (lf 16241680498)) (node (lf 102816619602099) (lf 1794139) (lf 3514795) (lf 16241279054))) (node (node (lf 11745239183) (lf 11658900734476825231388) (lf 1071984270166999206) (lf 3514795)) (node (lf 50031738707987) (lf 99740291233316286277107722) (lf 16040911023) (lf 15369109520)) (node (lf 129204361715851) (lf 1744981) (lf 13872528070710125199448) (lf 131953073193006)) (node (lf 4094107701) (lf 53332555817045) (lf 3211559) (lf 126458467762266)))) (node (node (node (node (lf 89070240874630) (lf 16242221170) (lf 89070240874630) (lf 89070240874630)) (lf 11437260579666835849238) (lf 6376087631) (lf 3277117)) (node (lf 5570256915) (lf 11953940565911115726914) (lf 1117020816129425608) (lf 3309933)) (node (lf 53328528777233) (lf 15906480269) (lf 1990771) (lf 15704342556)) (node (lf 131403519221903) (lf 12617996332616565440534) (lf 14020102025498287898684) (lf 117660227125306))) (node (node (node (lf 13356032135) (lf 138554572243056) (lf 13356032135) (lf 13356032135)) (lf 16711622837) (lf 63229100089443) (lf 3359055)) (node (lf 1252030384766599174) (lf 98531217821732469624815622) (lf 1071986469458690218) (lf 3252619)) (node (lf 56628540153895) (lf 53331750395921) (lf 2007157) (lf 14631067738)) (node (lf 16174686383) (lf 66526963769429) (lf 8658067553) (lf 15704342595))) (node (node (lf 13624500363) (lf 102816351084699) (lf 2007269) (lf 3359067)) (node (lf 14429905047) (lf 14564335817) (lf 139104396091627) (lf 3473791)) (node (lf 7046897705) (lf 102158438002440724053245970) (lf 134706483601589) (lf 16912769148)) (node (lf 102816619585683) (lf 12765570287955624935450) (lf 3326223) (lf 14362083414))) (node (node (lf 1187857) (lf 138551150198964) (lf 66528037642343) (lf 3309923)) (node (lf 12550627467) (lf 119860459298954) (lf 62129722695729) (lf 133050571571216)) (node (lf 1053944578863022218) (lf 6241853525) (lf 136905641238745) (lf 102266795671606)) (node (lf 12685058227) (lf 68725718605853) (lf 3440943) (lf 136354072559706)))) (node (node (node (node (lf 4764852231) (lf 16913309820) (lf 4764852231) (lf 4764852231)) (lf 101167352135830) (lf 1827031) (lf 3178821)) (node (lf 12013707411) (lf 1745101) (lf 58830516477995) (lf 3408241)) (node (lf 811043) (lf 43435743043599) (lf 1666395641519816786) (lf 16912449564)) (node (lf 1071953480082866342) (lf 122609976631495) (lf 139104597410012) (lf 15369453626))) (node (node (lf 1138699) (lf 34638710399003) (lf 133606435250403) (lf 3490127)) (node (lf 14429642899) (lf 126457260597382) (lf 1941613) (lf 3449251)) (node (lf 56628540137479) (lf 131955422757064) (lf 68727329415253) (lf 1876131)) (node (lf 32439284441139) (lf 136903762043093) (lf 3162371) (lf 14362001486))) (node (node (lf 43431850270731) (lf 103366643761306) (lf 1612345848116297798) (lf 3490139)) (node (lf 118759605059732) (lf 15638012041) (lf 1080994218402152652) (lf 10939924496)) (node (lf 58827831877675) (lf 133605361361107) (lf 9150688575524852891828) (lf 11677581358)) (node (lf 6863008549520194945170) (lf 121510733439131) (lf 3293463) (lf 128657222615126))) (node (node (lf 44533509398537) (lf 12685090993) (lf 66527500754985) (lf 3424615)) (node (lf 981886983751221386) (lf 6241755211) (lf 13577380161132188794928) (lf 1335324)) (node (lf 7315365933) (lf 16443416787) (lf 136905574121656) (lf 119858981978166)) (node (lf 16443187381) (lf 53332555702301) (lf 3244337) (lf 15435874400)))) (node (node (node (node (lf 79187223900077411688054791) (lf 136354877866086) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 66524279136309) (lf 70925010280529) (lf 3293509)) (node (lf 12013756563) (lf 1630279) (lf 1630361895557480490) (lf 3506545)) (node (lf 1859747) (lf 12322848423038629232654) (lf 134706483716307) (lf 12215148598)) (node (lf 1450033) (lf 999917878962176150) (lf 1056863) (lf 133053390143546))) (node (node (lf 5033385995) (lf 32439015923739) (lf 1876069) (lf 3342675)) (node (lf 12282159239) (lf 7047028807) (lf 68726792478797) (lf 3375485)) (node (lf 127005338427527) (lf 63227757764691) (lf 112434528969722038816768052) (lf 15704809578)) (node (lf 32439284424723) (lf 16711885015) (lf 3326211) (lf 1876046))) (node (node (lf 43433863536647) (lf 33539064438813) (lf 131407277777123) (lf 3408225)) (node (lf 32437539397651) (lf 58829979639883) (lf 16175194343) (lf 9664315408)) (node (lf 58827831861259) (lf 133605361344659) (lf 66528306077785) (lf 11677769774)) (node (lf 1482805) (lf 999920078253867162) (lf 3227941) (lf 138552827412566))) (node (node (lf 936828446616682632) (lf 1540272) (lf 108807456308923179341512744) (lf 3309929)) (node (lf 10403111055) (lf 7315628109) (lf 132507057856721) (lf 548892)) (node (lf 11142112670088899674150) (lf 16443482325) (lf 2072701) (lf 126456051843126)) (node (lf 1499191) (lf 121510666338508) (lf 3522871) (lf 16643981408))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20de37281a90eb9 0xc6241cc4450995 0x115a41dc3270816 0x116241ec2850516) (w 0xa7241fc111022e 0x1b243394841859e 0x211635b85ee9087 0x11bc3ff48478cee)) (q (w 0x1adc35a48498fee 0x1ad435b86989097 0x213e21b8464909b 0x17aa428c3bd0539) (w 0x1adc33048538d92 0x215623785668cc3 0x215e2e586c70b49 0x197242cc6c90d61))) (q (q (w 0x1b24363485b8d92 0x217e2d2865d10bb 0x210c35848618856 0x218e237885508ae) (w 0x19e2301c6c90c05 0x219e22e88658b8a 0x169442ec85d0d61 0x21ae364869490d3)) (q (w 0x74c10b486d8d8e 0x1abc345486f816a 0x21c614784cb0c36 0x5fa439c1650339) (w 0x214c34a48758266 0x1fac1f6871090a7 0x21e636885a490ef 0x60243dc0c10745)))) (q (q (q (w 0x754007487d82b6 0x33c086487f823a 0x220e0fb855a9103 0x16ac29e825d0b15) (w 0x69c23d84f4910b 0x22264358672910f 0x1412445c1ed03ad 0x8b4093488d899e)) (q (w 0x1b04361865e911f 0x224e05e810a9123 0x1d6444ac0bd020d 0x2266395800e912f) (w 0x3a44dc4171129 0x1d4438f889d80d2 0x1d3c44e876c913f 0x22862e586be913b))) (q (q (w 0x18d2451c6670cc9 0x199c31b48a58d3a 0x17ea2f9c5f30c6f 0x1b2432748a78b86) (w 0x182a455c65d1153 0x1b0c302460b8b8e 0x182e3058656915b 0x1afa397c72f001d)) (q (w 0x1d3c00748af9152 0x22ce399800e9163 0x9f245ac723001d 0x170431048b784de) (w 0x169245cc5e5051e 0xee442848bb8d9a 0x22f61ac839a90a3 0x60c45fc5c50be1))))) (q (q (q (q (w 0x1eec20487b69183 0x102c20887ce9187 0x231605e88c39186 0x3a463c405020e) (w 0x232614e87378e6e 0x232e07680f1001d 0x2336226844f0b2d 0x1902467c6b70c89)) (q (w 0x1c7c00748d18d92 0x235634e86ce91a7 0x60c2f8c5a50be2 0x17d62e485f491af) (w 0xa7246cc8cf0c65 0xeb43c348db87fa 0x197246ec7790eea 0x1b0c36048df91a2))) (q (q (w 0x238e1df857891c3 0x171e2e386650851 0x9ac40b874f111d 0x205c3a7812691cb) (w 0x1df438f888e8e9f 0x1c8c3cb888e8e3f 0x1f4c395812691cf 0x23a630b828e8e57)) (q (w 0x23ae08d811d04a5 0x23b6226844f0b31 0x8b43a788eb111e 0x1c8c3cb812691d7) (w 0x4842e085e48e47 0x179603481088b83 0x3ac477c0b3020d 0x23ce2a2857891e3)))) (q (q (q (w 0x23d6224844f0a4d 0x1e8247bc26b04f9 0x1a43ab48f9875a 0x46408e821a91f7) (w 0x3bc075872e91fb 0x1a408648ff81e6 0x3ac007490181de 0x27c007490381de)) (q (w 0x241e0d7827a920b 0x12ba484c5450a4d 0x3b4083490b886e 0x243e2048428921b) (w 0x1974488c6c90c5d 0x194636186509227 0x245e1e689158c86 0x24664108485105d))) (q (q (w 0x246e3ec84850fa9 0x24762d785ab0ffd 0x247e2d885b50ffd 0x24863bc85b30f0d) (w 0x1cce39987f5024d 0x60c422c8450bf5 0x15e40fd81269247 0x46408e8214924b)) (q (w 0x49c0f78214924f 0x1f9a493c927027a 0x24ae40e8929868a 0x3a496c46f08b5) (w 0x23f4007492f8e36 0x1c9e393800e91fb 0x29a498c42f0ff1 0x16cc40f493383e2)))))) (q (q (q (q (q (w 0x113c29249358fee 0x4640a149378892 0x141c168848e8287 0x199c36849398a12) (w 0x1fec2d9882c9277 0x113c2bb493d923e 0xa6c1e2493f8896 0x73c10b4941852a)) (q (w 0xb4c28540b5816a 0x171434d4943859e 0x1d641d6876a8b8b 0x20041f787e0928b) (w 0x21342b649478e0e 0x98c0ad82449293 0x1a9e35b86a69297 0xbc24a6c6c90d45))) (q (q (w 0x253e1ef83e30606 0x25463bb81330fcd 0x9ba351c8a10d45 0x1ac42b648a183ea) (w 0x334063800e92a7 0x136622684d892ab 0x255e0f681f504a9 0x56c0c288450415)) (q (w 0x1f824acc5a30382 0x16da4adc7bb081e 0x42ed895d8d76 0x5540ae895f8242) (w 0x576236856882ab 0x1f0a2eac5d50161 0x1a924b0c7f90816 0x56c0c249638d86)))) (q (q (q (w 0x1a94361867492cb 0x9ba352c51d08ba 0x259e007827d0246 0x364134837d014d) (w 0xd24b4c27d01aa 0x35406b82d585aa 0x25b6063810692d7 0x16de2dc85b70001)) (q (w 0x16e606580c5001d 0x1a5a4b7c19f02fd 0x14c428d497191c2 0x25d607688b292e7) (w 0x181630286c30bd9 0x25de3d0815b0ed5 0x25e63fe840b0f8d 0x25ee3bc840b0ee5))) (q (q (w 0x256c203840b0f71 0x168c0e0824692b7 0x25fe099818492fb 0x16322e4c5c90c19) (w 0x2a4083460d8a62 0x260e099845c9303 0x10ee08f84490875 0x1e4a301c6030d7d)) (q (w 0x26160da81c104b2 0x261e025804d0969 0x262602380490969 0x9024c5c4cf095d) (w 0x14bc28c498d84b6 0x21ae435862e931f 0x2646297825b0b35 0x165a4a4c94909f1))))) (q (q (q (q (w 0xfec46d4993899e 0xf8a4cac3dd11b7 0x168c4bf49979196 0x266e04e81069333) (w 0x267642880b70739 0x48431c86bb0bb5 0x25660998958933f 0x1a124d0c3d704ad)) (q (w 0x7ec2ab46858d3a 0x90a4d1c59d0b2e 0x56c24e49a58382 0x1a0e3618682934f) (w 0x2f408649a98bf2 0x22cc20587269357 0x26be2e48240935b 0x1f02429c8530301))) (q (q (w 0x95a4d8c7f70816 0x3cc12c49b384d6 0x26de25b8504936b 0x41a4dcc9991361) (w 0x1aec31c49bb81ba 0x18aa4dec6170c73 0x67c27b462b8d76 0x270625c858e937f)) (q (w 0xf8a4e1c8d10d29 0x12e427b49c586b2 0x272635b8676938f 0x18ba4e5c3790539) (w 0x123c282485990b2 0x15ec0fb8558939b 0x1b0c32149cf8aea 0x274e0da825893a3)))) (q (q (q (w 0x6724eac48d0ae9 0x1a1424e49d782ce 0x276e0cf828093b3 0x277614081f504fd) (w 0x1a6427c49df8366 0x44ae86168d33 0x7bc13e4617851e 0x139c272843892bb)) (q (w 0x6dc0df895e93c3 0x52425e813113c7 0x13e427b820f041a 0x172c2e186950bf6) (w 0x56c0c085eb0bde 0x4222cfc5a30b3e 0x74410d45c380c6 0x17ae302897c8b97))) (q (q (w 0x9f22f7c8b90241 0xdec2cb45fb924a 0x24961b983dc9173 0x27963ab84110eb1) (w 0x279e3e680e50e05 0x27a63ac840d0eb5 0x1d7221cc4490871 0x100a4f5c7570816)) (q (w 0x1a7a200c401052e 0xd641cf44038cce 0xff417483e093db 0x21ee428887a93df) (w 0xf7c4f8c37f0a49 0x9c49749f386ae 0x41c085809f008a 0x138c48549f58b4e))))))) (q (q (q (q (q (q (w 0x324068800e9217 0xf8c18183de8193 0x27e60e4821693ef 0x21762d2885d0ad5) (w 0x217c21349fb8a62 0x27f632886ca90bf 0xfac4ffc5a50796 0x185a500c4070b5e)) (q (w 0xbc2501c2db05c2 0x28161ef83dd009a 0x281e2bc81f5024d 0x105c3bb83450ee9) (w 0x244c2114a09882a 0x1262505c3270636 0x237c2154a0d8972 0xcf430b4a0f871a))) (q (q (w 0xfac1e74a11868e 0xf3445584269427 0x285e26984ac942b 0x149a201c4030cc9) (w 0x7cc0934a1983a2 0x2876292852d1437 0x10dc15a829306c2 0x28862a78126943f)) (q (w 0x149c511c1cb024d 0xd82512c29d1442 0x28941498a1d082e 0x1d8438d846b0282) (w 0x287a512c4370b4e 0xbb41758a25082e 0x169c3b0871b096a 0x75a175c009086e)))) (q (q (q (w 0x149429681690a9e 0x2438d843705d6 0x49c13684da943f 0x289613e82810362) (w 0xc62513c0630205 0x2892514c42b1226 0x28ae14b87610e36 0x1d8438d888f006a)) (q (w 0x28be1f686f8945b 0x1f403f8503066d 0x28c608786f8866f 0x289c36c83291452) (w 0x20a514c75d080a 0x1d9c36c80838362 0xc6441d83210652 0xe3432286b70c66))) (q (q (w 0x251451480a90202 0x105c3ac875d054a 0x287c3b18405145a 0x1db2514c55d0eae) (w 0x34c5154a2d899e 0x1d9a515c035144e 0x108c23783210106 0xfb432e867b08ae)) (q (w 0x1be43648667085a 0x10c3208649096a 0x18c0548337071a 0xa942d38405144e) (w 0xc72021c75d0eae 0x18cc163842b00e2 0x1b2435b86290cba 0x10d422b86730cee))))) (q (q (q (q (w 0x16f423a865b0cde 0x2ac05680011406 0x283a038c329054a 0x1b6419480711462) (w 0x1d744a28a2b0086 0x28a420b8759054a 0x1d7c38c87550aba 0xd9c14b84930a1e)) (q (w 0x1d8c3a88037080a 0x10e3ad8a1f0eae 0x15e4038c1ed024d 0x1c6c2a385290782) (w 0x28b43b340838ec2 0xcde2d885ab058f 0x18a63228661084d 0x1dac19b84150085))) (q (q (w 0x16bc16340438106 0xc9c27946618b6a 0x223e4478a24941f 0x1be413883ed10bd) (w 0x1054481875b0ea6 0x1b6250fc4050e36 0x1c6c37c810f111e 0x1d744a28a1f0ec2)) (q (w 0x1d4414b84170106 0x20c3b540438086 0x1492021c043066e 0x1c6c447c4371442) (w 0xc942154a1f8ec2 0x289620a875a9443 0x2ec11381430431 0x19bc21a84569453)))) (q (q (q (w 0x10c50f8a289457 0x1986330875c8087 0x25142b582030719 0x105c3ac875d054a) (w 0x1acc36586430b4a 0x96c2c586c10d86 0x1c6c3a881d704ae 0xcdc514876b080a)) (q (w 0x151c2a5876b0eda 0x14b43b1852f0a9e 0x129c3ab82eb0a4a 0x24021804f009a) (w 0x24ec3244043896e 0x12a412c42038b4a 0x280a175c87f0a5a 0x14c18e831f064a))) (q (q (w 0xe3405480ad0206 0x1adc34e86450c6a 0x10142d286cd0d9e 0x1d544a28a2504e2) (w 0x1d641b3875f0e32 0x1d5c152875d0eae 0x3c04282eb0ea6 0xbae3ac87630e36)) (q (w 0x9c449dc6cb0b49 0x240c36087530d86 0x101438d83eb0b12 0x240c465875a9207) (w 0x152c3b6875d0e36 0xbac04f85290a5e 0x10c00784b7082e 0x5aa175c0830e36)))))) (q (q (q (q (q (w 0x169c29684b510fe 0x32415b83a09207 0x8740a182148193 0x1b0436186b30ad6) (w 0x217a514c3eb0b12 0x28a45124a2d87f2 0x3243ae876b128a 0xdec2a3854b0eda)) (q (w 0x1d440e985290a5e 0x240c21b866105d6 0x1c6c021800f096e 0x32420a82ee8193) (w 0x217a021c043052e 0x1b0c36540c987d6 0xbae2d281d38d82 0x188414746cb8b12))) (q (q (w 0x15ac10e80d68c43 0x162436086c30d66 0x152c1c0876d07d6 0xb1a359c52f06f6) (w 0x109c21583eb064e 0x1acc5118528858f 0x1d8438d875b0b72 0x10543a88003096e)) (q (w 0x1b044e8838c9207 0xfac35985890152 0x1ace297854b0eda 0x1d844e8c71b024d) (w 0x1174104838c9447 0x199c364867b0c82 0x288a514c6650cba 0x222c4ae4a31839a)))) (q (q (q (w 0x1acc2948a3103ae 0x101425b871b0eb6 0x1d5c3ac82a5000a 0x2514481841503fe) (w 0x1afc2c549038ed6 0x105c481875c9463 0x19843b180430106 0x10e3b0871b111e)) (q (w 0x115c2d288d50cf1 0x15e233cc76708de 0x34c03e488f9116 0x34e1dc839a80fb) (w 0x216e363885b0845 0x149446ac4a10b51 0x13cc44484569207 0x1922444c46f064e))) (q (q (w 0x74c2c746498cce 0x1acc48141d38b4a 0x28ce25b840f054a 0x28ca0b4c16910fd) (w 0x28d63b58759128a 0x91c51bc5c90da5 0x28d43ae4a398b4a 0x1d5c15b80d30106)) (q (w 0x265c3b180430eb6 0xe6a041c0430e36 0x28cc3ab40d3856e 0x14944cbc5470ed6) (w 0x1d6c3b1875d094e 0x28cc4a2875c9467 0x1d6425385250a8e 0xbb448283de9467))))) (q (q (q (q (w 0xdec1bf80d31466 0x10c38d85250a5a 0x13ca041c083094e 0x1d9c2378855109a) (w 0x87414044a78ec6 0x9ac3a9484d833e 0x24163a885a504e2 0x1b4c2ffc6150bfd)) (q (w 0x232a519c5a5041a 0xb41cf4a358e36 0xee61dc802d8736 0x1d8c02189970eb9) (w 0x20c1dc87591206 0x1b624cbc75b0086 0x7340934a3b80ca 0x151c3b0871b111e))) (q (q (w 0x223c1158578911f 0x144a285470a52 0xe9c02180830772 0x90a041c9970eba) (w 0xdfc48143b984c6 0x20e041804307ba 0x129e3b38327094d 0x10c04184a30b51)) (q (w 0x13cc20184228087 0x100e19387568107 0xe7a028c0510101 0x17fc108488f817a) (w 0x153e2a78a229207 0x1d72021ca1f0085 0x287e3b389978b6a 0x1db451ec5af0eb9)))) (q (q (q (w 0x10e3308042947f 0xe9c069c02d01a5 0x67c04086d88cc3 0x2872039c05300e6) (w 0x2354520c7610e36 0x1c6c50d852491ab 0x1c42bb4a1b8ec2 0xe9c041846d00e3)) (q (w 0x1d9c3b0871b13aa 0x20c20b89449487 0xc9c521876b08de 0x16b450d85210eae) (w 0xfac20387630ece 0x134c26884b70eda 0x23543b08043053a 0x23562a481268a43))) (q (q (w 0xc9c279846f0ed6 0x1b0436186970eae 0x1484294852f0b12 0x16b425b871b07d6) (w 0x1db426887630ece 0x1d84021829d09a6 0x1a5e43488548a43 0x85410b802b0285)) (q (w 0x1486290875c8287 0x14843ad841507b9 0x10c14e830b060a 0xc9c04140438ec2) (w 0x16b41f589450a43 0x10c21b8a1c90d3 0x290a021c7610e36 0x148e3b385b50a46)))))))) (q (q (q (q (q (q (q (w 0x286e3b0871b11a9 0x16a425085230a4d 0x12dc3ab83271436 0x108a291c7670086) (w 0x22ac2144a1d874e 0x1db41f585229487 0x2752522c40709a6 0x291414e837306ee)) (q (w 0x225a522c0430ec2 0x1a7432a83cd01ba 0x21a427983830d36 0xcec25b8757064e) (w 0x11bc2da84070086 0x1db41f587630ed6 0x1d9c3ae8a4509a6 0x13cc4e183888cab))) (q (q (w 0x1d5c2da8327054a 0xd543ac89450d37 0x1dac2378655053a 0x12dc3b08767148a) (w 0x101c3b180430676 0x8c409346558eba 0x270e38d88698af2 0x3e437c4a458ec2)) (q (w 0x194c163858f079a 0x1b2435b865d0d7e 0xa941c486410c8a 0x2914163c9450eae) (w 0xd541b983770eb2 0x1db414e85af07d6 0x1d8432a84cf09a2 0x1d8c021833b096e)))) (q (q (q (w 0x1a6a32ac75d080e 0x1a6e3b5894508de 0x10ac27b80730639 0x1adc32e86950c66) (w 0xe2432086450d92 0x2752039c3270812 0xfe42914a4791aa 0x134c3b684090df2)) (q (w 0x1d841ab829d09a2 0x19543ad83590eb2 0x1d4a291c75d0086 0x148c34d4a4981e6) (w 0xa7420484d10ece 0x1d6c1ac83570eb2 0x12dc3b0875d0caa 0x148e3b180430676))) (q (q (w 0x148a32ac86d0b49 0x291c4a2486d882e 0x1d5c1528073074e 0x1d8438d8309061e) (w 0x1d8c021833b096e 0x21b43ac87670b6a 0xddc4ea869a948f 0x1d64523829d06e6)) (q (w 0xcec25b876110da 0x148c20287630086 0x11bc22b469b8ece 0x1a6e34d875c90db) (w 0xa741bb83731385 0x10c3b0869b09a2 0xcec25b83eb058e 0xd5c3ad8523080a))))) (q (q (q (q (w 0xd543ac84cf0eda 0x1d8434d84d1053a 0xb1e3ae87630086 0xb1c19b88690ed5) (w 0x134414e837306ee 0x10c3b0871b0d36 0x148e27185a8858f 0x23542bc469b858e)) (q (w 0x23560b584b490d3 0x11943ab846d0a41 0x281c2cd4397872e 0x151414e837306ea) (w 0x186c147452189a6 0xe5e20283968c37 0x136a201c4030845 0x28c1cb8361052e))) (q (q (w 0x10dc25b8a1b0a4e 0x1a6c3b382c709c6 0x14843b683eb078e 0xe5e38d87610086) (w 0x21a61d3823310d1 0x1d7438d8761072e 0x270e1fc86f8872f 0xa7c232846d0106)) (q (w 0x10dc19d84b700e6 0x14843b682c709c6 0xc9c38d87610086 0x1d5c184830f10d2) (w 0xd5c3ac829d0eba 0x10141cb875b06b2 0x10c3b0871b0d36 0x197c20143978ece)))) (q (q (q (w 0x14bc2c486c10d86 0x100e3b683eb080e 0xf343a982370b49 0x1b1432781690b1e) (w 0x199c36482b30da2 0x11b4332865d08ca 0x1d5c19380830846 0x100c29380a306c2)) (q (w 0x12d420383c70676 0x1db41f5843709c6 0x11941cc80d682d3 0x220c2ad81fd0922) (w 0x13cc4b8858883fb 0x72c1598140846f 0x1244093846508ce 0xe9c4a281fd0a4e))) (q (q (w 0xa7418284d302d2 0x10c25b87610e36 0x1d9c16384e3086e 0xbc15a4169872e) (w 0x11b40fec46508ce 0x12dc3ab83270106 0x2514203876709c6 0xe5c021816906aa)) (q (w 0x5a651782c7086e 0x1d5a1ccc49108c9 0xa74184830f00e6 0xd641ab8759128a) (w 0xcec25b81690eb6 0xe6414f87670086 0xb1c21b84e3072e 0x15d2039c75d0ec2)))))) (q (q (q (q (q (w 0xbbc46a4169890a 0xad40a0846a861f 0x72c0e6830f0006 0x149c2718437024e) (w 0xa741ab835506ee 0x1d8438d807309a2 0x1ce16384370086 0xcdc3b58521147d)) (q (w 0x10c3b0871b00e6 0x1ce1df80d28087 0x2552163c5450b2d 0x9c4524430f8e36) (w 0x1ce20b8072866f 0x14c1cbc0a90215 0x190418e838d0733 0x108c32e86c90c5e))) (q (q (w 0xe9c3ab82a5064e 0x1d6420487630ece 0x280c055838e8807 0x10d422e81371422) (w 0xa3c30f865b0cde 0x20ec1d583a905c2 0x191433b86350846 0x1b2435b869d0cba)) (q (w 0x102436386cd0d9e 0x15ea290c327054a 0x197e119864f891a 0x100e1f587610806) (w 0x1b64465803100fd 0x243c18e810f00a6 0x1b2434e865d0c6a 0x102438d86c70d9e)))) (q (q (q (w 0x1d5c15283270b4a 0xf9418683070df2 0x27dc174833707ba 0xa7420484030eb6) (w 0x1d8c3ac87670ec2 0x265c039875d0ea2 0x148448240318ece 0x1d6c4f4875d0eae)) (q (w 0xb1c2cc83e511b6 0x1d44018876d0a8a 0x143c3af87190eaa 0x1d8414e82f30926) (w 0x1d9c4cb80730eb2 0x28aa018c7630086 0x16f4238807f8cb6 0xd1c00980011422))) (q (q (w 0xc741c4838d05c2 0x19ec31786411076 0x199432e86670d92 0xc9c15284090846) (w 0xe9c115864e861b 0x1c643aa8757061a 0x124c28787610ebe 0x1d8c3b3899705e6)) (q (w 0x86219bc3eb0eb2 0x16a4114821713ea 0x27dc38d80f10b72 0xcdc3ad8761053a) (w 0xc40398761053a 0x15240e585288063 0xc6018875c8397 0x1d6c3ae830d0ead))))) (q (q (q (q (w 0x27541f288db074e 0xcde3b68545058e 0x1d7c38c87550062 0xbcc3b184930a1e) (w 0x1cc3ac8761053a 0xc60218767132e 0xfac18683a70cbd 0x1d7c38c87550eba)) (q (w 0x1d643b387630ec2 0xbcc249850f0eae 0x265c0398761053a 0x237c21144038ece) (w 0x100c5124521871a 0x1cc3ac83370062 0x1d7c38c8755132e 0x1d8c02184930a1e))) (q (q (w 0x1d9c3b0829d05e6 0x1ce30f828e8063 0x178c22b865b0546 0x52c2928121085a) (w 0x13e4297853b0a7a 0x19ec34f88550ada 0x131c33286670d72 0x11bc2d880830846)) (q (w 0xba41ee4337864e 0xcdc1f283eb0eb6 0x1d5c4f580d3074e 0x1d7c38c87550eba) (w 0x1d8414e82f30ec6 0x100e018876b0ece 0x149429681f30ab5 0xfac19b87568b73)))) (q (q (q (w 0x1c643aa89450c9f 0x1d8c3b582f30ebe 0xa743ae8759081a 0x100c3b080310ece) (w 0x27944a283368cbf 0xf741f2875d0eae 0x100c32f875b05d2 0x1d8c3af87190eaa)) (q (w 0x1d9c3b0829d05e6 0x1a62201c0310ed6 0x1ad426586b702ea 0x1aec2b384a70d12) (w 0x10d4292866b0a5e 0x1d7c38c8755085a 0x11bc2d884930a1e 0x129e3b383270ec6))) (q (q (w 0x197421183e50b2d 0x218c339852f0d92 0x1d8c23785b108ae 0x132e3b38327080e) (w 0x132c14f80bd0749 0x1d5c06983a7094e 0xa7417980430eba 0x1db4018876b0ec2)) (q (w 0xba44ca465f8806 0xa9425384ca8d33 0x10c4a284a78eae 0x1d6c3b582f30ec6) (w 0x1d843b686990eb2 0x1a643ad865f0eba 0x1d8414e84030eda 0x5d443844038062))))))) (q (q (q (q (q (q (w 0x1c643aa864e8cbf 0x1dac17987630ebe 0x129c3b6464f880a 0xbcc3b189450c9e) (w 0x105c3ac876b0ece 0xa7401884030eba 0x100c51280430ec2 0x11740a484828063)) (q (w 0x2dc1cf414988ae 0x216c2d24403874e 0x193e26e85a8894f 0x7bc09346998062) (w 0x1514294869b8b32 0x1ae620b86988d6b 0xa3c236807f0c3d 0xc84192833d0a0a))) (q (q (w 0x191433b84230712 0x1b3436486b70cba 0x86203fc2a50d8e 0x82429287510ae2) (w 0xe3421681290152 0x19ec320845708b6 0x199432e86670d92 0x1b62104c46d080a)) (q (w 0x108c194861f8362 0x101428285090412 0x72c0934645854a 0x12b42168a290ea2) (w 0x191419083010846 0x1c643aa807f0b4a 0xbcc249850f0ebe 0xfac2d7840509ba)))) (q (q (q (w 0xa7435a876d0eba 0xa9438d87610086 0x8cc2fd407f8eb2 0x1d5c35c807f074e) (w 0x1d8401886990ec6 0xcf4501407f8e36 0xe2423a8019068e 0x190422b845d0632)) (q (w 0x199c364867b0c5e 0x108c29086650cba 0x28bc0e5c2a50b66 0x10b420b8759128a) (w 0xc043ab84ad0eba 0x1fc3b589cd0642 0x1c643aa8699080a 0xa743b180430ebe))) (q (q (w 0xc601884dd0ec2 0xa3a03fc4150b51 0x105434c4301937a 0x34a018c0310eb6) (w 0x18bc41d45fb876e 0xc3432e82db0d92 0xb1c3b683eb0846 0xa9419383a706f2)) (q (w 0x1d5c3b38a1f13aa 0x1d7c38c875509ba 0x10c249850f0ec2 0x195a163c5470ec6) (w 0xb1c2d446418cce 0x1d743ac83c713d2 0xf72163c0310bf6 0x137425589d506f2))))) (q (q (q (q (w 0x195e51b85a48bf7 0xb1c3ad85fb0b51 0xc42a385250ec2 0x27522fdc417058f) (w 0x19962a387610782 0x14142ba83211439 0x197433b845708da 0x1b1c36686c90d6e)) (q (w 0x108c10480708ccf 0x1d8438d86450642 0xa942d384050a52 0x8cc2bc40718eae) (w 0x169403883a70413 0x10b43ab82a50cce 0x1d8c2d384050a4a 0x151c021866507d6))) (q (q (w 0x17ec3ac82c70062 0x1a6c3b640718eba 0x1d8438d80710bf7 0xc42a385290086) (w 0x1c6c51e85fa80e3 0x151e2a385290ec2 0xb1c2a380711449 0xc32038c0310086)) (q (w 0x1d9a163c3eb098a 0xa9435982c70c9e 0x34c3ac89450eae 0x143c3af87190eaa) (w 0x1d8c038876b0926 0xc42a5876d06f6 0x151e33c8762861b 0x21522fdc4dd1399)))) (q (q (q (w 0x35a322c83b10b2 0x15ac1c6821d0152 0x1b2434e86b10c8e 0xc8418c862f0c6a) (w 0x19143b384dd139a 0x34c3ac8945054a 0x1d6c1ee82d90eae 0x1dac0218761061a)) (q (w 0xdec297876300e2 0x1d74018837f0702 0xc3406989e4861b 0x20a186c03106f6) (w 0xfac19b8083898a 0xf74193846f0eb6 0x1d5426e84ab0ece 0x1d5c3ae875f0e32))) (q (q (w 0xde41d385250ec6 0xde42cb876d0b52 0x1c43b580310086 0xb1c4444381861a) (w 0x1d7c38c8755128a 0xb1e3ac82a50ed6 0x1d72317c2710ea5 0x1d8c3b3850f058e)) (q (w 0x1d744a284ca858f 0x1dac24982c70eda 0xa9426e8525085a 0xb1e3b187570eb2) (w 0x1d744a283270845 0xb1c3ad83dd07ca 0x115c33986c90cba 0x1d9c3ac846f054a)))))) (q (q (q (q (q (w 0x1374255875701a6 0x1c43b587630086 0xe041868525085a 0xc361fd8596858f) (w 0xb1e4f582c70b51 0x12bc256804f05dd 0x18d632b82428703 0x11bc19b83270105)) (q (w 0x22242c188628107 0x1d72041c2a50106 0xfec3ad43378b66 0x20c3b685970996) (w 0x1d7c38c87550ece 0xa94292842d066e 0x165c3b640838ec6 0x1d540e583e507d6))) (q (q (w 0x28940e5c75f0e32 0x251404189cd0642 0x1d8c3b087570eba 0x1d642d384050ed6) (w 0xcdc1638525085a 0x10c01880710ed6 0xb1c20b80310a9e 0xc6038876b066e)) (q (w 0x1c62d289fd0799 0x20ea041c2a50631 0xfe421142c7854a 0x11b42b343378df2) (w 0xfee3b581fd128a 0x2902265ca2f0845 0x42a018c031086e 0x169c2a7c107008a)))) (q (q (q (w 0x85c01582148c8b 0x199604b89328caf 0x77221cc11f0871 0x4640a041dd823a) (w 0x155e22785568283 0x10f22acc44f0ab1 0x4740ed443d823e 0x5ae08d816a83b7)) (q (w 0x5b20b7c11b02dd 0x4640a2416d8236 0x76608e81d8828b 0x220a0ebc11d03ad) (w 0x113c2ad4667889e 0x135e22684d68ab7 0x1242339c44b0919 0x113426d44918896))) (q (q (w 0x123e225848e89b7 0x271233bc11d1115 0x47c4f046798826 0x58608981608d33) (w 0x150223fc44308fd 0xa141574541888e 0xb9e14382e6855f 0x1202172c28705c9)) (q (w 0x110c24144818886 0x150e22385428907 0x4e229fc4470a7d 0x111426641398222) (w 0x132622284c8899b 0xd321a8c28906a1 0xa241a7434d8512 0xab614282ac869f))))) (q (q (q (q (w 0x10c2219c1170865 0x45c21a4431822e 0x1a6e113871e886b 0x284a34ec06913ad) (w 0x16c444346b3880e 0x1ade47288ea8d6b 0x282a35cc277124d 0x44c0aa46c18b6a)) (q (w 0x1b0e1438a0282ab 0x2842064c4070191 0x102429046c58512 0x1b1e2038a148a43) (w 0x2364c5a31451 0x16fc00045bd8b7a 0x62dd80008b7f 0x48200fc5cd003d))) (q (q (w 0x177409045bb8bb6 0x176e2ef81208b9b 0x4822eec5e10241 0x186414741218bc6) (w 0xa3e30e828e8bbf 0x16922f0c6d30b49 0x18542ec45a58d9e 0x7e30a801e8bb3)) (q (w 0x188a2f1c6bb0cd5 0x1aec2e946158d76 0x17a635d85e88ba7 0x177a2e6c6bd0b99) (w 0x1abc2ed45df8d7a 0x1866357861a8bb7 0x1a3230dc6930cd9 0x1a4c000461d8d26)))) (q (q (q (w 0x177634985dc8003 0x175a147c693051d 0x196c31645d78cb6 0x18b632d863c8c47) (w 0x1ca2dec65b0b79 0x184c2e740738cb6 0x184630986108b9f 0x3a2dfc6130b7d)) (q (w 0x48c00741198232 0x47e08f800e8247 0x3a08dc11b001d 0x1cec007411d823a) (w 0x18f63a3800e8c27 0x3a32dc743001d 0x1d2c007466b8dee 0x1a3639f800e8cdb))) (q (q (w 0x49a007c6d7001d 0x2c0934007800e 0x3600681268017 0x10c2093c28b0865) (w 0xa2c21a44318516 0x49e22081268867 0x10ca218c4410861 0x112421e44338882)) (q (w 0x10f62248698886b 0x252a349c4e50d39 0x102c360469984e6 0x3262d780c88d3b) (w 0x18c2041c2df0105 0x3941dc46af8ca2 0x2c003811c8773 0x1af618585088d77))))))))) (q (q (q (q (q (q (q (q (w 0x5b22b8c57104f5 0x5b412c46c18096 0x1b3e32a84f68d9b 0x27c2368c0390d89) (w 0xddc29646d386ea 0x137c2d443778a4e 0x1bde26c85048daf 0x283438dc6850b49)) (q (w 0xf3a39dc7650ece 0x194449d473f915e 0x1d1e04e83608e87 0x19c23a5c0a306c1) (w 0x18fa42ac1270b7e 0x8b44e848598b7e 0x14a242dc76104fa 0x1407b48638676))) (q (q (w 0x1d9c25c81d290d3 0x12e436741d38eca 0x21c615983a48d9f 0x67c441c25b04fd) (w 0x164154831c910f 0x222e1a586c29113 0x19d2357c6af0795 0x24541c548cb91c2)) (q (w 0x1afc2c648d5879a 0x23ae10e827c91cb 0x24163b0822f13a1 0x16341dc85130799) (w 0x245635b827c8a27 0x462493c21d04f5 0xa843614933804e 0x14bc28b494b854e)))) (q (q (q (w 0x2656039867e92ab 0x265e26480730d1d 0x19f423f49bd82ee 0x19408545cd8b9a) (w 0xb404c892e938b 0x13449749d1873e 0xb41ee83df0132 0x24ba4ebc353073e)) (q (w 0x17ba4cec99d0182 0x13e22f7c4c7098a 0x8742b08281033e 0x27960d9828093c3) (w 0x1a5435889e10ad9 0x26024f0c6b10ace 0x96c13e49e981ba 0x195632a84f293d7))) (q (q (w 0x165a4f8c4b909e5 0xf724fac55109ae 0xe3c18c833b05b2 0x22ec43c88cf0c6e) (w 0x280e126816a93fb 0x144e1f780e50a25 0x155a503c1fb0b39 0x67c13f455783f6)) (q (w 0x283601483a49417 0x155e2cb85570b39 0x132a508ca2f0eb5 0x1d9c19388791146) (w 0xcec20b839a8997 0x285618184ac9427 0x132e3ad84cb0ead 0x42450ec053063d))))) (q (q (q (q (w 0x169c26f8763054a 0xf3c19080dd0a0a 0xb7c26a8a110846 0x18dc49d86510eb6) (w 0x1d5c3b288791146 0x10e4228847e9423 0xcec2ef85250cfa 0x108c1e582c30646)) (q (w 0xa741b3854b145e 0x159c236814f1422 0x217442586511146 0xb7c45d893b10f2) (w 0x1d543af87610eca 0x13ac3b4875b0eae 0x287e16c89fe9423 0x1d8c4e683210395))) (q (q (w 0x1d8421684370a3e 0x137401880430ed6 0x12b45178a1e8397 0xc426e833b0396) (w 0x1d5c3b58a110086 0x28463ac87690eb6 0x127c24c81710999 0x1864216868b143f)) (q (w 0xcf419283230a4a 0x28bc1e584230676 0x21e432886831146 0x1d543af82df1276) (w 0xe02512c52f09d6 0x13740e58993142a 0x14bc51287650086 0x1d6c3ab87591422)))) (q (q (q (w 0x14320e5c7690eda 0x152c2924a118362 0x135424c829d085a 0xca436c8a11096e) (w 0xf2c211833b0642 0x228c2b3846d145e 0x21e442586510d06 0xb7c3b088bb1276)) (q (w 0x28a61368a22944b 0xd3a515c4d50b32 0xc941918a378602 0xf2c1e78423011e) (w 0x126434386411146 0x28943b44687896e 0x27341838992944b 0x147e26e84370a3e))) (q (q (w 0xc0c4c9854d1445 0xd5414e851f095a 0x1d94021803109ba 0x1da43b58761144a) (w 0x16640f78a228a3f 0x1d9421682df0d0e 0xd5401885250a52 0x28bc515829d06ce)) (q (w 0x72c1c1851f0a5e 0x1d543af87610996 0x1da43b6875b0eae 0x132e517875c8397) (w 0x108a28fc2df13fd 0x228c1c483cb0622 0x24ec43c88cf0ca2 0xd1426586879176)))))) (q (q (q (q (q (w 0x5c15749ff8eb2 0xabe193831b1076 0x137c512c4170b51 0x12dc24c842f0ec6) (w 0xc9c2534a2b85be 0x159c0a7847e894f 0x10bc288847f90ba 0x1a2c50f88bb1096)) (q (w 0xd042ef86190cfa 0x24ec34182df0a3e 0x287e0d885088cfb 0x1d942678a3d89ba) (w 0xc8c19486d90cfa 0x228c2118321064a 0x1db43aa875f10f2 0x28fe3b584a70ece))) (q (q (w 0xc84194861f0a11 0x29060d883388c3f 0x1d5c3ae84cb147d 0x291e1a28686947f) (w 0x1d6c3ae8a3f0395 0x5c2df86268397 0xabc1a5803d0c4f 0x12741e7883b0636)) (q (w 0x1a0c32882df0a3e 0xc9c43c86371276 0xd2c01c8626947f 0xf3c41d831b055e) (w 0x223a157c3270796 0x223e19d8627882e 0x1cc33784310a2e 0x11bc51f82af05b6)))) (q (q (q (w 0x1d543af84f30abe 0xebc1d683b10e32 0x24ec32888bb0d4e 0x215c34a88790c6e) (w 0x14c0824a3f864e 0xa7c1e6831d01ba 0x2f431383a30676 0x19441938a49882e)) (q (w 0x292e43c86371276 0x1d94447c88f0a3d 0x10a2527c4cf149b 0x1084524461f8c3e) (w 0x1d9419d851e9493 0x169c26f84dd01a6 0x1d9c5278a490c3e 0x24ec32887571496))) (q (q (w 0x187e43c88a30c6e 0x67c524ca2904fd 0x293e193846f09f2 0x25143ad8a2f0c3d) (w 0x29360218a4c8c3f 0xcec25682d90795 0x2946018843709c6 0x1d740e5861f0ed9)) (q (w 0x1d741d384a68397 0x1704348461f8ece 0x1d74517861e94a7 0x28ac3ac461f8eae) (w 0x147c49d83450d06 0x28ae3b684cf0eca 0x19f436c8a3d0ec9 0xc8419283230652))))) (q (q (q (q (w 0x1d7c43c88a30846 0x22e251ec4eb0eaa 0x28ac51e48b986f2 0x28ae1d3876b0eba) (w 0x1a0c24c842d0a49 0x152c1b982df1276 0x10c26a8765053a 0x273252ac761096e)) (q (w 0x27363b084dd14a2 0xe94082829f1439 0x147c1e7833b01ba 0x2f44e6876505be) (w 0x228c2118321082e 0x24ec43c86510c6e 0x22e41e28a55074e 0x1d74515876914aa))) (q (q (w 0x72c30f876d0eae 0x22e42ab41058eb6 0x1d7451781048397 0x27a41c541058eb6) (w 0x19f230fc34507a2 0x19f621183250646 0x10c3b485310d95 0x52c2b44a1d896e)) (q (w 0x10c2515c47b09f2 0x79c28c856908de 0x19bc515812103c6 0x163426384c500e6) (w 0x17141d883af0b12 0x129c353884b11c2 0x14c445d893b0b4a 0x87c1064a55864e)))) (q (q (q (w 0x1b0c0908089011a 0x131c15481470272 0x13cc27c854708b2 0x179c337846f0866) (w 0xf342ef80730ec6 0xec41d782db14a2 0x17fc4e486510b8a 0x24ec2d284a71402)) (q (w 0x287419385e11176 0x29543b480310676 0x1d5438c83eb0ece 0x28763b587650ebe) (w 0x2954528c4b90b11 0x24ec47083eb0a62 0x295c1e3810494af 0x1d7c3aa87190ed6))) (q (q (w 0x28fe1d38a3e94b3 0x296e14f833b0735 0xf1c52ec3ff0aad 0xa4c148876d0a1e) (w 0x1d5438c8a57096e 0x251451f8a590ebe 0x28fe517876b094e 0xe8c1cd809d06c9)) (q (w 0xa441498a5c94af 0x29663b68105099e 0x14c42c6825b10b5 0x23842878a5910b7) (w 0x132252cc76b1276 0x13262c4858d02ee 0x29663b28a590ecd 0xac426f848708c9))))))) (q (q (q (q (q (q (w 0x25144478a5894bb 0x296651f83c7074e 0x28f63b684cf1479 0x159c2c4846d136d) (w 0x22ec4258a3d0a62 0x108c190893b11c2 0x26de26e88791146 0x79c0a784c10241)) (q (w 0x1cc2b385890b1a 0x19f41a0853113f6 0xc8c4db87650a3e 0x238452c8423064a) (w 0x22ec49d88a31096 0x1c643aa875f10f2 0x19f651f87670ed6 0x26de06e833b0799))) (q (q (w 0x30c0a04a3d8c4e 0x29660d8827e947f 0x119233eca2f0cf9 0x10dc2718a5f8562) (w 0x13cc236846f0ec6 0x169444785c50eca 0x12dc5268a61864e 0x2f41d14a4d874e)) (q (w 0x151c14f841714c7 0x223c3b2842d086e 0x293e527876294cb 0xa44532838109c6) (w 0x223c2e28765020a 0x29341d383c70b4a 0x1da44a287670eda 0x15a2082c76b0cfa)))) (q (q (q (w 0x4e4090853d043e 0xaa422c84f9028e 0x1d7c3b1854708de 0x22ec42589c90e32) (w 0x4e63b385a50b8a 0x4e421b84e30701 0x1cc2f3866f0866 0x12dc26384c50bbe)) (q (w 0x1d9450e829114c2 0xf1c3aa875f111e 0x25141d783b1074e 0xc9c3b5867d0ed2) (w 0x2972082c1050ece 0x8b45114139886e 0x179e047834e8a8f 0x223c3b284dd1449))) (q (q (w 0xb24282488f874e 0x223c08242c9859a 0xb442834105928a 0x4e4021488f8a12) (w 0x1acc2f383ca8273 0x213e271884e8bcf 0x142a50ec105094d 0xc4422b846d0362)) (q (w 0x18ec33785e70866 0xca414780730db2 0x108c29d83210646 0x194447088a30b12) (w 0x22ec49d88791392 0x10c3b687630572 0x124c26e84cf0272 0xe0c3b487550ebe))))) (q (q (q (q (w 0x13543b64139896e 0xd9c1b6829d0b12 0x189a1b3c4b70ec2 0xc8c51b8367077a) (w 0xf3c211808f064a 0xcec32888e11146 0xb7c28f893b10f2 0x1d543af81390eca)) (q (w 0xc844e641398706 0x21e432888a30846 0x1dac08281391276 0x28743b3867d0ed2) (w 0x13740d8888e8bcf 0x228c21183290db2 0x1d9c09c85e710f2 0x1dac33e8105143a))) (q (q (w 0x159c2368a108bcf 0xca451b86d906da 0x23c19083250646 0x194445183cf0846) (w 0x22ec49d88791096 0x179c3b282df0a3e 0x1d543af83830272 0x1d9c082867d0ed6)) (q (w 0x10dc2dc4139943a 0xf3c01c831e8bcf 0x117400c86c30b6e 0x23a43378433071a) (w 0x228c211832300e6 0x233c4e486510c6e 0xd1c45d893b10f2 0x27361528687067a)))) (q (q (q (w 0xae42f38a118ec6 0x124c26780430526 0x1c643aa875f0ec2 0x28743b3867d0ed2) (w 0x4e43ac86870676 0x4c18f45e7820a 0x1b1451bc2a7071a 0x108c01e83250646)) (q (w 0x18dc45183cf093a 0x21e446786510d06 0x1d9416f88bb1276 0x1c643af84b70bce) (w 0x41409c87590d0e 0x273421b87628bcf 0xc414882b90702 0x1d543af849309ba))) (q (q (w 0xcec3b483c70e32 0xa9409349cd8d0e 0xf4526c31f093e 0x19bc51b85b70072) (w 0xc94191807311d2 0x18dc45183cf0846 0x21e446786510d06 0x1d9416f88bb1276)) (q (w 0xd1c19e85e7139a 0x1d7c09c87590d0e 0x41433e87190eaa 0x1622082ca1d0ece) (w 0x10dc25641398a76 0x150233ec4e30bcf 0x14924e6c56d03d2 0x159a1aac54b06aa)))))) (q (q (q (q (q (w 0x153429349cd939a 0x4165178104943b 0x298617d82f70631 0x16742cb81fb1445) (w 0xec00985be94cb 0xd42533c31d0632 0x29a61c4838d0116 0x43c36c81b11491)) (q (w 0xd44533863e9493 0xd461c4838d0116 0x18fe0218487109d 0x1d92535c21d13d5) (w 0xa7c188863f0932 0x19bc31c812714d2 0x1d7c192807311d2 0x1da425b87630eaa))) (q (q (w 0xc94150835094db 0x22ec425847e94df 0xc061808a6888ff 0x18ec01882b9051d) (w 0x1d7c1c48a690676 0xc231dc7690eaa 0xd5e3b0829d06ae 0x29c627b81730b15)) (q (w 0x151c539ca2904f9 0xd3253ac76d0a8f 0x29de28c85170122 0xbb4174885113a1) (w 0x104c3b083dd07be 0x134417484ac93a3 0x155c1bd89d689a3 0x29e620984cf1326)))) (q (q (q (w 0xc7418c803b05cd 0x29ee4e18a7485cf 0x21c2446c4dd1119 0xac443d40d181a2) (w 0xba4176829d125e 0xa72438c4130ec2 0x155c21a84d514ba 0x197a53ec76114f2)) (q (w 0x11bc27984f905fe 0xbfc17b84988cbf 0x96c0d8828294ff 0x14c4540c58d043a) (w 0x292437c4a8393f6 0x1b645418a498eda 0x238445184230652 0x1dac49d887910be))) (q (q (w 0x2a0e53d84a70ece 0x1732542c5c10d01 0x5dc0f3814f0572 0x16342b3856b07f6) (w 0x1dac38c875f0b12 0xba41ab43fb8ec6 0x213c31f84870bce 0xa7c29d863a8ad7)) (q (w 0x1dac21b856b07f6 0x137c3b487590eb6 0x17021fdc7670ec6 0x53c34084c103ce) (w 0x11fc2c4858d0ace 0x238445d884b10ba 0x29b450f447f9276 0xfec3b2847f0a76))))) (q (q (q (q (w 0x1c643af876309be 0x1d9c3ac81050ed6 0x212c4678a83094e 0x24ec47086831176) (w 0x1b6419183250642 0x21e445184230652 0x2a0442e43fb94f6 0xc0223fc93b11c2)) (q (w 0xfec152847f0a76 0x4143b587550ebe 0x2a0c25387670eb2 0xc8c19288bb119e) (w 0x228c21183290db2 0x217c5248a7b10f2 0xfee53d84a70ece 0x10e22b5c4130dad))) (q (q (w 0xd64292856b0c9e 0x11fc29785310ed2 0xca436c8a490826 0x21e442f88a30846) (w 0x29ec3b584a70ece 0xfee082875b07f6 0x11fe2c68891084d 0x189a2b5c2b114c5)) (q (w 0x104c2d445cd874e 0x1cc34784c88c77 0x24ec470885a8993 0xd642e6463f8ed2) (w 0x1d6c4a28a7b0c7e 0x18fe3b583fb020a 0x21ec1d18a3f08d1 0x236c1fe82b1090e)))) (q (q (q (w 0x1374209876114f2 0xf7c501859c88d3 0xb244ce839c90b7 0x104c3b0885b11b6) (w 0xd4c1ea85568593 0x12bc17482ed0592 0x133c234843b095a 0x275c53e42c989ba)) (q (w 0x104c3b08a5d11b6 0x29dc0488858873b 0x157c09b85170a32 0x1d4422b845d006e) (w 0xb4061829f125e 0x1d54201839f0736 0xebc1d683a70e32 0x1262048c75b0826))) (q (q (w 0x18842dd82dd0986 0x4bc01b85bf0b6e 0x3043a8892f0386 0xa7c15483a30186) (w 0x157c29a845708b2 0xcec1ad85170a3a 0x1c643aa875f0122 0x104c1d783b1074e)) (q (w 0xe743b1842f0eb6 0x24ec4e486a70d06 0xb243b284351176 0xfec4a283a70ed2) (w 0x1db4082875b0ed6 0xd6431340918c7e 0x25141d380910187 0x2461fd81050eb6)))))))) (q (q (q (q (q (q (q (w 0xe6c4e882b111b5 0x297a164c4130ec2 0x134c279829d08da 0xe7627184ad096e) (w 0x12dc2ab856b11b5 0x10b428b855f09e6 0xd6c1a98871073a 0xe9c3b082c90676)) (q (w 0x25143b4876b0826 0x124c52a876d149e 0x1d6c38c87550ebe 0x1a9c3b583fb020a) (w 0x29ec2d285c51176 0x1da40488767064e 0x29d42988a508593 0x23843b482c90eca))) (q (q (w 0x29ec04887671276 0x25141d380c30ed6 0x2461fd81050eb6 0x149a061c2ed07c1) (w 0xb3423341058a5e 0x3cc1f042c988d6 0xa4414983fe86b7 0x179c1818380873b)) (q (w 0xacc1d143fb886e 0x95c0f781da8807 0xb4c446446984b2 0x2841b144c3859e) (w 0x27c10b456b87c2 0x18fe4df827e8bcf 0xe2242cc4ef0ad1 0xcec1c4485b854a)))) (q (q (q (w 0x1b06360825490e3 0x74c25c825b0c7d 0x16942e287670eca 0x18fe26284f283a7) (w 0xa4426f84870ded 0xbc617883e0890f 0x29a082c42d0209 0x24e06c80db0126)) (q (w 0x10a2048c0910eb9 0x21e437c88a307f2 0x21ee451890e814f 0xc72487c4150c9d) (w 0x1d8c15289fd0732 0xc9c2d288a50a46 0x10543ae890f0ece 0x42c0328a348733))) (q (q (w 0x14441c780a9020e 0x132436c867f0292 0x10a4191832900e6 0x238445183a90756) (w 0x21e442f88cf1392 0x1d8c15288bb1276 0x1d543af84eb0a46 0x124c20a80910aba)) (q (w 0xc9c43d88788293 0x148a0a4c1490ece 0x6c414044c9882a 0x1b64497c23310f7) (w 0x1be44a2c10f0db3 0xf940a48091133b 0x28d20a4c7690eda 0x14c084810b0172))))) (q (q (q (q (w 0x13243b182a5063a 0x1d9c19385a5114a 0x10543ae83990292 0xe6606684028293) (w 0x243c3b38327014d 0xbb418740a78eda 0xc3e20a83e1020e 0x1be4085810f1475)) (q (w 0x29c1878a35019a 0xb451a40a7882a 0x129c1d3889707ae 0x29c1f2890f0ece) (w 0x10543ae81490eb2 0x5262a98a22814f 0x18ac474430f9326 0x171c43c43d785ce))) (q (q (w 0x1d6c2a380a68807 0x13264ca8480814f 0x1b622e3c2330501 0xc9c3b380910652) (w 0x21e445189c30852 0x22442c746d98eda 0x22461fc82630852 0x1d9a36cc6d90eb9)) (q (w 0x2444cec327133a 0x1be44a281d2937f 0x1db404889bf1386 0x1be6029831c83a7) (w 0x29c3ae81d30db1 0x11940178140814f 0x7b40ee41d388ce 0x29a36cc21b0432)))) (q (q (q (w 0xa9437c40a78a8e 0x15ea2a3c8970212 0x225e1d386f98466 0x251610e83a70af1) (w 0xede1dd83b70539 0x108a1ddc04b02d5 0x7f24dfc3f10752 0x21024e1c4650596)) (q (w 0xf72420c379060e 0x8cc13e456b8ad6 0x13260a684c893a3 0x12ca4ebc2e9142d) (w 0x27bc269859d049a 0x27c0ed49fd85d2 0x27f2501c25304ae 0x10ea4ebc9d70b4e))) (q (q (w 0xb642b549fd89c6 0x22ec3538516942f 0x11962368464943f 0x1d8c1528981071d) (w 0x19041e680dd0a46 0xfac1a288790c92 0x1d743b68769014e 0xc9c51e85469303)) (q (w 0x148c3b1864f0ece 0xfac43c86370c82 0x1d643b6875d014e 0x73c10d45479302) (w 0xc9c533838e9303 0x5a43618767054e 0x145c28e852f011a 0xd1438c84510862)))))) (q (q (q (q (q (w 0xb6c039866f0c42 0x116a0b4c7550ebe 0x14bc00c857508da 0x12dc04485890d86) (w 0x10ec15284ad071e 0xb641e681690ec6 0x192432089c90d4e 0x22ec50086bf0c6e)) (q (w 0xeac1d4885710f2 0x1c643af8345148e 0xfac24987690122 0x169c3ae80a70eda) (w 0x7ec2ac4a358a8e 0x28d420b87589477 0xea40b445478a8e 0x291c1e683cb0756))) (q (q (w 0x192432086a7145e 0xd1443c88bb0c6e 0x124c3b480a70122 0x105c29141698eba) (w 0x29a0b4c1690eb2 0x11b444644cb8996 0xc84193845b0ece 0x18843618a670032)) (q (w 0xeac1d4808905b6 0x291c1e683cb071e 0x1d543af8345054a 0x190432486370e32) (w 0x29c45d89c910f2 0xc0c18740198ed2 0x133c26e84ad0702 0x1d9c52580a6861f)))) (q (q (q (w 0x1d641e3843b061e 0x1d8c05384cb0032 0x2443ae854702d2 0x12e428882368033) (w 0xb7c3b3873b064e 0x1da405383eb0a3e 0x12fc30b41698eca 0x126415482a3007a)) (q (w 0x1d8c2178457093e 0x1a0c3598169090a 0xd041a586411392 0x147c43c88bb1276) (w 0x24438c87550ebe 0xfac3b282df0ed2 0x288a0b4c46d014e 0x1d844e785750aaa))) (q (q (w 0x1d743b681690122 0xaf415741698032 0x28bc28f84a7068a 0x114424287671076) (w 0xb7c04887190eaa 0x21e432086370eba 0x1da405380190eca 0x28bc509851e846f)) (q (w 0x115c14f82a50eb2 0x272411b8763085e 0x643b287691176 0x66236875d014e) (w 0x6411bc1490ae9 0x222a00cc1690122 0xefc3ac41698682 0xc3e1df8090855f))))) (q (q (q (q (w 0x641d3861f0eb1 0x29c43c86410c92 0x24400c83bf0ed2 0xb7c29187648997) (w 0x27fa265c0a70996 0xe9c3b480a7082e 0x40a265c4cb0032 0x14c054851181ba)) (q (w 0x132e265875c8a8f 0xabc2aac34510b5 0x132c3b188790c92 0x2443b480a7074e) (w 0x80c2aa40198032 0x270c1c98030814f 0x213c21b84e30596 0xe4e1678486855f))) (q (q (w 0x29ca243c0bb042d 0xc8c36844cb8ae6 0x28dc359831f064a 0x190415282df0846) (w 0x1d9432e86370c92 0xc442b88790ec6 0x1c643af82d3090a 0x129c3b380190122)) (q (w 0xc3c3ac86870676 0x15ce1d3875d07d6 0xc415782b91421 0x1c643aa875f0926) (w 0x1a1c19d80190a1e 0x293230fc3a70eba 0x1cc01e80390cde 0x1acc19283230d8a)))) (q (q (q (w 0x19043418423146e 0x24ec32e86370c92 0x1d9416f885710f2 0x1a1c19e85730c3e) (w 0x1d7c1f5830f0eb2 0x6428787190eaa 0xb9a2b9c3a70eba 0x13743118767064e)) (q (w 0x10b421984ad0cde 0x191c452886508ae 0x19f43b182a50712 0xd5c19d82f305d2) (w 0x143c24980310086 0xc9c4f840438eb6 0xa94438852485cf 0x1d9c24287630872))) (q (q (w 0x21e434a864905ce 0x15bc021876510ae 0x1d74048846d05a6 0x1d6400c8573074e) (w 0xfc41a84043861e 0x21e425386370c92 0xc21abc327054a 0xe9c1c4833b0786)) (q (w 0xabc3b182a50406 0xc3c3ac80190122 0x29bc26440318086 0x129c4df84f707ea) (w 0xc9c25c82e706ae 0x18dc42b86950cba 0xcda101c8790c92 0xd9c1c442af874e))))))) (q (q (q (q (w 0x29b424c83f10622 0xc841918505096e 0xe4c4e1842d055e 0xe9c287876309be) (w 0xabe3b2876d0eb2 0x217a173c9bf06a1 0xcde048875d133a 0xc8c19b83f10601)) (q (w 0xabc15282e7064a 0x192434182030ece 0x24ec32e86bf0c6e 0xc43b2885710f2) (w 0x15cc18787590086 0x1c643aa875f0eda 0x24400c850f0aba 0x15da018c3a70eba))) (q (q (w 0x15142658043920a 0x291404880190062 0x67c14140318122 0x15ec11481d28407) (w 0x24450d80308507 0x1d2c29340198032 0x98c28940318a4a 0xabe29785768123)) (q (w 0xb9e149855113a9 0xb96474862b05c9 0x145c28e81e50a85 0xc062a8829c83cb) (w 0xf12187c9f50539 0xcde26784c31172 0x11621a8c5df0c49 0x9f21abc477025e)))) (q (q (w 0x1aac29f43678452 0xc0c4e5439380e6 0x21e432083ce8787 0x132e10e820a8993) (w 0xa72289c35d073d 0x130e26784c31172 0xa0a29fc1ef03ad 0x1aaa2a8c5a7090a)) (w 0xeb4215457380e6 0x188e03d80348c3f 0xd92312c15f093d 0x62b86e6))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,15302295687),(5,15302295691),(6,15302295699),(7,657604719695413264),(12,6420043450085575999534),(15,130868802688602808906743815),(22,999917878962176135),(24,9003105606939157643476),(33,1121530463204524078),(40,7674764365753912246410),(56,38689094629935189986885658),(57,14942313105852063088706),(62,6826088023829811150988),(63,1949915),(65,826976288808761382545797021775),(72,517286693199637728055689100903967705489437),(73,972894080094077064),(83,2596433186609757704566984049025086),(90,102816686727315),(97,8670969634721742667915),(100,4612122917624927993888),(104,8523395679382683443335),(105,8486502191785355919560),(130,133602609111139),(140,91819019944070),(141,94018043199622),(142,98416089710726),(143,124804368777350),(144,14905419600110310195234),(145,99515601338502),(147,194621209362531),(156,114852675792889122365603925),(160,100067236438150),(161,1035929081647349934),(162,126456052375686),(164,1139547611365490734),(170,2170465435547780508135207559380998),(174,13873000952519625441336),(176,10994736874783114616842),(180,2332724719933924086383570313297926),(181,102266259726474),(182,128654538793098),(183,128655344099466),(229,9335169527061367455961),(233,8781695141208057626798),(235,837769598330101906),(236,1089973376620331187),(237,1089971177462849682),(238,1089973376486105234),(242,921139219441970303187357958226),(254,8781695141208057888968),(257,12617973809),(260,16712106200),(283,9335174025162094133294),(321,75264413966151874183364782),(327,14794739153262386675778),(342,12027664488512367419398),(343,136904768422005),(355,100949475365906288218857546),(356,1071983720075436198),(362,119306676412550),(370,2150183031385254387290908018622474),(371,76473745650164372365574357),(373,209465555796030),(376,70730351792736861997449354),(384,9335174032309725266120),(390,1139544861982810325),(391,626472924366164552817562976456),(411,9335169526511544508630),(422,12470404365078758055954),(423,12470512451469814947858),(424,12064621030353373036610),(426,1139544311555875029),(427,13208413748962376736809),(429,999920078253801659),(435,16711647415),(443,133605831123122),(448,8781713157805590659276),(457,2434178864865468816033824912195636),(459,14899331095),(460,1040453574210543751),(462,14832845001),(475,1121521666105204940),(476,94905288935628472513347613),(477,102266259726491),(481,1026942225639629000),(491,3724368744495445259213762556098501381221564482),(509,73451025254746528289628378),(512,16913244378),(513,38689205319407381120532512),(536,194620672491619),(537,194621209395299),(538,16242262243),(540,15705358563),(541,16242229475),(542,16040878255),(562,1071983720075411561),(564,8929066404872709161106),(575,2596457949339663019897467078934560),(576,13282196222757367775272),(577,13282196226605859799080),(579,12349530290),(583,136355080093896),(584,136355549880520),(595,316946805790553202896428195902),(609,9335137998015148269772),(612,38689094629935189450014746),(613,11437814525719537401894),(614,13429788193594314162220),(616,8892402629447102718157),(619,131957302051020),(620,138554371817676),(621,138554573168844),(648,10067492891),(649,8966117537701803770003),(655,316944992291134308760995618878),(656,316941969902780279295553617942),(657,15772475614),(671,851282596369686674),(672,13724936101522781667380),(673,13724936103172250435636),(675,1812127759),(679,14899396747),(680,75264524642109967832907950),(682,846785747288966696202599587919),(683,9335169527061367455956),(684,1135041812513849524),(685,1135043461982617780),(693,73148203431966121018425546),(696,1121531013027561648),(697,13761721485134651785282),(719,692768060512525927779841912780434819520305794049133101066),(722,233105055793214),(731,14351864145614343323654),(732,76171477315282266889027794),(733,14315123789751604543522),(734,14942159955973048975366),(735,15089733908562725388294),(736,15089887040847405711394),(737,122056126636171),(738,3481969),(739,2039984),(740,3547451),(741,1094477526070509718),(742,14430126169),(743,3350799),(745,3186967),(746,1801487131491844102),(747,3318039),(748,3547421),(749,14647165183078376472610),(750,14794739135668052885538),(751,14499591248083033849922),(752,237503102304318),(753,3187043),(754,122057535996043),(755,828762947153215635),(756,3186987),(757,91580374014819517065412634),(759,20771479616325677961960456857401491490),(760,166584602312766),(761,2744623),(762,3547439),(765,614091105974102072920221810888),(767,3547447),(769,3121467),(770,2580783),(773,2842939),(774,114852675792889122835365948),(776,3350845),(777,1035908187906162790),(778,3187015),(779,2028448957264014187361744988487686),(780,14647165200672710262850),(781,3285347),(782,3285357),(783,871548477747684348347026112544),(784,15052993570294320398402),(785,900817241850847366),(786,13355924648406880313355),(787,14497276114),(788,103670111835338168452448288),(789,1089990971155439762),(790,3318099),(791,837765192430837806),(794,38689094494810157191938074),(795,3514703),(796,3187027),(797,15973703895),(798,1089951383434608754),(799,111225898334040836526440525),(800,3514715),(802,16040247435),(804,3514711),(807,16175161566),(808,3416411),(810,38689795678274732618809406),(811,101167352135815),(813,1080944184179867760),(815,33615965075103633936962293803352315611877976113218),(816,8486502191235264479321),(818,14228545685),(819,1135043461982617785),(821,80273610948636),(822,1116972981198831736),(825,131957033582792),(827,837771247731761298),(828,1094495120404332698),(830,1094504467595583690),(833,3416427),(834,3481963),(838,1053922586415644778),(841,129204361674891),(843,316949224343254281396377288766),(844,94905289007684416478355482),(845,1515574),(846,34155733486843123370377230),(849,3121523),(850,34760417784597621097512998),(851,3449203),(855,12359741918334014865482),(857,12765709902292852490266),(858,13577348635934796931113),(859,12550873212),(860,8523422686684984516783),(861,125356406628498),(862,8892402621749313249456),(864,8633923006042299809963),(865,2028466290842674116885172300431366),(866,2028466291749516060052333485178886),(867,316941969902793790644325449754),(868,874016801191291753827765051447),(869,38690238436163497690366014),(870,8633918497494601515146),(871,316950433158366405036788400176),(873,133605831188693),(875,16175128798),(876,8929061901822569136274),(891,76171219038350535755956428),(892,16712007896),(909,199569951146046),(911,12416630838),(913,12483723322),(915,80273610948686),(917,14362771542),(919,981864992377716826),(921,1474656),(923,125903880405126),(927,14056842373115293548570),(929,190773858123838),(931,981902380739747991),(935,16912908412),(1051,783705507583754289),(1052,13429788191944845393964),(1053,12322934001327489499206),(1054,196819561537603),(1055,196819561537571),(1056,125359158403281),(1057,3383655),(1058,2548015),(1059,2941231),(1060,1117019159009239136),(1061,3449209),(1062,466993),(1064,125358889951436),(1065,13613976375965979590670),(1066,282281160218219458583758716934),(1067,227057741840446),(1068,930969599633468180381940777009),(1070,38690090862203211029659704),(1071,38689205319407381657403424),(1072,38689205319405182097276960),(1073,134156727500883),(1074,3481959),(1075,1914086473058533414),(1076,981886983751155847),(1077,3023183),(1078,13208413754460270772294),(1079,133603012305043),(1081,8781708627814261244046),(1082,91277699689437103546294314),(1083,1080983764853334109),(1084,235304079048766),(1085,16174743697),(1086,91277847263391892245962766),(1087,1094477525801844870),(1088,999917327058419854),(1089,1441853),(1090,14020088512500382261301),(1091,499761),(1092,100949106390483070995275783),(1095,1085498367919333552),(1096,2596457946921811380661609713369117),(1097,14899929230),(1098,14899929242),(1099,16712007769),(1100,963850593868234838),(1101,1761434),(1102,9297816617319285096494),(1103,6715272446999947296814),(1104,138551150198969),(1105,3514721),(1106,3481935),(1107,3449143),(1108,3383643),(1109,2892123),(1110,3416379),(1111,3121499),(1112,1134987379708313724),(1113,80273610948704),(1114,837749804301860922),(1115,138550948855988),(1117,230906032537662),(1118,8966117539351138853062),(1119,3481903),(1120,15680011712221449338894),(1121,1753183),(1122,1237087),(1123,1261663),(1124,7822338331537795268742),(1125,3121511),(1126,16980418780),(1127,3449175),(1128,3383639),(1129,819735405792378934),(1130,232760536037206414168659542038),(1131,38689094494803559316766734),(1132,2810191),(1133,1139536064883155144),(1134,1117010367546597430),(1135,2892119),(1136,3416445),(1137,136905573982392),(1138,15200693646216236073020),(1139,12483764282),(1140,14315123807345938333762),(1141,1540153),(1142,16980418748),(1143,14899429523),(1144,14899699859),(1145,1139547611231617208),(1146,16309330098),(1147,16980074680),(1148,9150422783422915862586),(1149,78624410157102),(1150,824241204979908742),(1151,102814740168794),(1152,999901933358727307),(1153,15975159621249294188566),(1154,136901614223406),(1155,132503769120943),(1156,1139547611231699122),(1157,1094504467595583658),(1158,122060488753299),(1159,16175161563),(1160,3383631),(1161,2892111),(1162,12617998460),(1163,12654889823513367691290),(1164,9298280537558256320614),(1165,9187528005075795230806),(1166,16644055165),(1167,16644055153),(1168,136351656714294),(1169,11474154063415671570446),(1170,8191345281056150036682),(1171,12617908281),(1172,8486484121853924925523),(1173,8929260079443331440723),(1174,13208413754460270542886),(1175,16712081553),(1176,1053905541636317280),(1177,91819019985034),(1178,136354877939814),(1179,16309330130),(1180,74962293218737005958824112),(1181,228707009282110),(1182,16644964481),(1183,16711983288),(1184,136354811551958),(1185,1085498366644265136),(1186,136905572950073),(1187,138553095618653),(1188,316949224232533276310196650032),(1189,2028466291749552967052931537059858),(1190,3383667),(1191,8634076146023963771018),(1192,8486484158686758821927),(1193,15200693644016407478328),(1194,1666466560019808338),(1195,102816753819802),(1196,2332742054721694172326636405776398),(1197,1785951),(1198,12349513907),(1199,2028404384168011861222355525255174),(1200,15704342623),(1201,3416435),(1202,91277847263391892178780174),(1203,9297996783845173706886),(1204,842274295455563912),(1205,828744804741546118),(1206,122060220350611),(1207,11142630591742628675622),(1208,3121521),(1209,13651153631026661179442),(1210,986373539807412320),(1211,9150422825756194070571),(1212,16241279071),(1213,12214591542),(1214,94904920018759747295854618),(1215,91277699689437103479144462),(1216,842273746773524627),(1217,13208332681418425950255),(1218,6272586602632224104499),(1219,1071985919098314891),(1220,1071985919098216587),(1221,9335137999664885547178),(1222,11585406492707991732266),(1223,1666466560019808306),(1224,139102985822269),(1225,1139544862318485724),(1226,13318999627365622546498),(1227,2271899778577775247328590166507564),(1228,91277699838055891182370830),(1229,122059951915155),(1231,12507342870528068485154),(1232,8154447284909110681770),(1233,76473708765686722736128212),(1234,94904919870141509616984090),(1235,13355929156954310008879),(1236,2974007),(1237,122060220350606),(1238,80273610948703),(1239,15975159623998677336106),(1240,15435874399),(1241,139100771664026),(1242,120409074057386),(1243,12766097243746845032539),(1244,91282385311050613408481294),(1245,14899396635),(1246,2271899778577775247328590166507581),(1247,871548477895258300936702566480),(1248,114852675792884724251983932),(1249,8781695141208057913558),(1250,122055858200711),(1251,111225898334040836727767088),(1252,3449191),(1253,1026942225639637192),(1254,7627107077052457967525339046019156),(1256,2039996),(1257,102815746965555),(1258,75264635363109006095352008),(1259,76473229078274415552733371),(1260,1914089222441615402),(1261,1507377),(1262,1482928),(1263,131953543463056),(1264,124524082331787358938792016),(1265,16616688732438838669006218255830958086),(1266,131953744789648),(1267,981902372282785819),(1268,14898389015),(1269,1507389),(1270,8966117539351138853014),(1271,9335110969269954388122),(1273,8966135555399117086874),(1275,999919527894032538),(1276,828762948898046099),(1277,316950433453550339013697060920),(1278,133056947904739),(1280,4612122917624525439038),(1281,8929070911221921120426),(1282,8634076146574324023500),(1283,1139545411738632373),(1284,1004402780179947574),(1285,1540145),(1286,8191322758105713991815),(1287,111225898279994892219064399),(1290,8781713157805590683853),(1291,73148203431966121018425419),(1292,1099011914909311159),(1294,1139544311555596466),(1295,38689906390261073732845630),(1296,871548476862227118711013711904),(1297,12081020974),(1298,1949911),(1299,84672462856331),(1300,139100905914414),(1301,931042135440921994812029796393),(1302,316950432568012044583183843357),(1304,15200693646216236204092),(1305,38689094494807957900247062),(1307,846851935645522180025751257095),(1308,38689094494809606832078874),(1309,1135041812513849533),(1312,1085482422853238961),(1313,104879037654952797627088928),(1321,13466573562360965169186),(1323,73148203422957272563351750),(1324,16174776465),(1325,999917878961135687),(1328,12322848430735546228806),(1329,122060287959238),(1330,1139540462862188590),(1331,67963555842068352477073370509482319890),(1332,6937420966373282454330931436748870),(1333,499769),(1336,7708226811946787237148528652976173),(1339,916177787583101432530488442964),(1343,1630361895557636173),(1346,13318999609771288756258)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2571225,get4 s2571225 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2571225 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x155a323c6b10acd 0xe2a2abc29709aa 0xd141c44687868a 0x1b4606281068d57) (w 0x1d5a38cc60b0489 0x154c2bc40198032 0x28a42a9859a8e77 0xc2c2cc474b9446)) (q (w 0xb4c2b7829d1452 0x10a2b7c3790ec2 0x1d2c2b785050b22 0x16d43b385b30ed6) (w 0xc02021c5af0eda 0x28a42ce859b09aa 0x1662180c7610916 0x9ea0a4ca290292))) (q (q (w 0x28a40a48501120a 0x16cc3b58043046e 0x16bc3b685b50ece 0x24141bd85768087) (w 0xc0453284d5053a 0x1dac3b082cf1082 0x1db42da87670b66 0xa7211bc0430b5e)) (q (w 0x28a4183859906fe 0x1d8416884ff0602 0x15f42c9827a859f 0xb3c0a48503120a) (w 0x16cc3b58043046e 0x16bc3b685b50ece 0x15c42cc40438eba 0x52627d84fd1452)))) (q (q (q (w 0x241451185530aed 0x1d9c3b680430292 0x16cc2da85af0ed6 0x15342cd40438eba) (w 0x8de2a685988293 0x62167c5c90489 0xdec2ac40198086 0xb1a168c5770087)) (q (w 0x7ec2bb430185b2 0x122e1fc847e86ff 0x13561fc810f08fd 0x13ee29e853b0bdd) (w 0x46227ec0e50799 0x95a27fc02b013a 0x284083450382c6 0x59412c4559873e))) (q (q (w 0x15c605e88dc8adf 0x163a2c8c1ad0335 0x11ec2f7459384c6 0x43c3bc474b88f2) (w 0x95c0f782588eb7 0x3400588d28ebf 0x6bc0cb47638efa 0x1d9e1f686c68ecb)) (q (w 0x1dda3b1c0070ec5 0xdcc292476b882a 0xdcc1b0437b86f6 0x1aac1a289168edb) (w 0x213e0b7819c9083 0x216e1f080a107b9 0x234a3a3c3730e8d 0xbba438c0ef01d6))))) (q (q (q (q (w 0xbbe25a84af060a 0x2732445c9130635 0x1df43b145738ae6 0x2236116827c8ec7) (w 0xa7245cc1d504a9 0x1524293490585a6 0x157c2c44913839a 0x26761348762922f)) (q (w 0x273e12b809f04a5 0x1a624f8c3270ee5 0xcac36d49f581ca 0x14bc10449ff8f06) (w 0x23604681548413 0x76a508c1c10a31 0x9408e4a1383e6 0x17d40c04a1b8136))) (q (q (w 0x271c0ad88529453 0x2436063890c90a7 0x1ac46189ad12b6 0x432517c40500d2) (w 0x42a51ac0c701da 0x3c44d68a3d819a 0x28bc4ad88c3146a 0x28bc20289ab080a)) (q (w 0x18ac1d149ab9186 0x28be04d811c8c57 0x14b429281f303ad 0x213e025884e947f) (w 0x26b2522c4c10b15 0x42c08480cd01e2 0x230c4ad8405146a 0x291e16582b6946b)))) (q (q (q (w 0x14b2524c3a5073e 0x7cc2964a4b86b2 0x14b2526c3590a4a 0x293e1ac8a4d03ae) (w 0x26b2528c16308d1 0x29564ad80f101da 0x67252ec13d0431 0x11aa52fc11b0232)) (q (w 0x56c3fc41418282 0x25d6078897494cb 0x25ea532ca650f25 0x7744ac8a6d8436) (w 0x137c10e81f51362 0x1fec2d4827f0502 0x26ac3ae819f106e 0x3cc3c980ed00a6))) (q (q (w 0xd644bc802700ca 0x101452a8029074a 0x256c51a88c701fe 0x6d453641dd9186) (w 0x17b4456824712fa 0x168c0ad81dd0302 0x37402989ab0eba 0x25e401380f30f26)) (q (w 0x295401483a506b2 0x28d446380ff080a 0x6020eec8c312b6 0x6ca2f5c5a30bd6) (w 0x96c2d4827f09ba 0x60a4acc9ab080a 0x1fec4d888370266 0x1d742d184dd09c6)))))) (q (q (q (q (q (w 0x5ac25a4a6d9356 0x1a9c28e842d14da 0x90c3048607117e 0x1b644bd81c112b2) (w 0xd644bc81dd0ff2 0xa41d2833b07b6 0x3fc3c98065004e 0x3cc07880ed14aa)) (q (w 0x28d402988c701ba 0x26ac2d184051186 0x211410841dd92b6 0xf6e2d181331332) (w 0x874456898d04f9 0xccc0c0859f0bda 0x26c426f87c50352 0x1ef42d1815b07b6))) (q (q (w 0x26ac3ab87250f4a 0x8421edc1dd0816 0x26c40d481331246 0x258426e84e30f8a) (w 0x11a43c681c107b6 0xdc03180470dbe 0x25ec3ab872712f2 0x2744618679019e)) (q (w 0x102c4d585a307c6 0x2a44ad805303ba 0xf6e2028107004a 0x1243db80c71359) (w 0x1014083802507b6 0x1260ee840b0812 0x6a409988c10c11 0x25643e289b10486)))) (q (q (q (w 0x1d5c2d184dd09c6 0x77420586df1356 0x22fc26f89b887b7 0x25f40d486090f8a) (w 0xf6c4b0815b0bd6 0x1b644bc897b0382 0xa436f83a506b2 0x29543c68065004e)) (q (w 0x26ac20287b70eae 0x14c0ee840b0812 0x256c07680f301ba 0x16a2024c04901fe) (w 0x42a024c049080a 0x1264628049080a 0x4b609a812d12bd 0x166c2cc830b07fd))) (q (q (w 0x7760d486dc826b 0x274a1edc1c10a35 0x24fc40943e382a2 0xa141a882ac8b3f) (w 0x14bc1d3857486a3 0x17b64b1851a8bd7 0x82a36cc5f502fd 0x11044af47578382)) (q (w 0x16c0c148458516 0xe7c0148a469183 0xa423548c3874a 0x11b427a48c5804e) (w 0x248e19587ba918f 0x28ba4acc3331055 0x256e10c82150196 0x119a4b0c1330fed))))) (q (q (q (q (w 0x11b42854979890a 0x974120497b8642 0x15da4bec271036e 0x75c33b8125120a) (w 0x12cc12481d6920b 0x165c2cc830303de 0x924259430389a6 0x26362cb859907aa)) (q (w 0xf824ccc5951341 0x16a24d0c4b50b4e 0x2682251c4a307b2 0x26664cc859b0496) (w 0x9242d483d30b35 0x26342518999094a 0xb4c01885770cee 0x28c181829d076e))) (q (q (w 0xdec2a285270a4a 0x128e13585988607 0xc0c092844d03ae 0x151429385250146) (w 0x7b422586ba8607 0xc0c252c5790aea 0x151429385250146 0x12bc18284b48607)) (q (w 0x19ce1698672860b 0x15da4b0c9610ef1 0x109a4c6c6730466 0x1054018499987f2) (w 0xdec29285230722 0x113435d498d931a 0xf6448284ad1226 0x13741c8803109a2)))) (q (q (q (w 0x28c1bd898d0c9e 0xc6a1bdc5270a4a 0x16d45074391864e 0x28c1bd84a487b3) (w 0x12ba1bdc5270a4a 0x1782252c30509b6 0x290c1e744d1935e 0x136e2d185a107da)) (q (w 0x18f2482c1ad0ddd 0x2636407800b000e 0x1e5c00580071169 0x26ae13888b49343) (w 0x42405c8069113e 0x42a44fc179020e 0x26be05c89ad80d6 0x1dda4d5c9ab11a5))) (q (q (w 0x26aa4d8c79104e2 0x227e44f89af01e2 0x18ba4dcc0ed11dd 0x139c0a2462f84ea) (w 0x65a4e9c199032a 0x2c003811b0232 0x58c03489d2941f 0x96416f88fe946b)) (q (w 0x28d408d811d0e4e 0x169c12681989487 0x2e413f89af0206 0x43c26d4a4780d6) (w 0xc9c06e88ff1486 0x964346865b0cd6 0x13942708727001e 0x22cc4e98a0f00ce))))))) (q (q (q (q (q (q (w 0x28d408d8737023a 0xb7c34e4a35948e 0xfb4403880b075a 0x141c39587bf0fca) (w 0x1054029870b0702 0x23c408185a7082e 0x204c3fa80b301d6 0x112414c844b089a)) (q (w 0x24ca34eca35001a 0x24ce0cc8197008a 0x8cc11682270d39 0x267413a8a228d3b) (w 0x89c34e827f146b 0x9c4473469d845a 0x1c7a34ec69d0d36 0x273a521c22704e2))) (q (q (w 0x2cc07581030312 0x113c14d8030948f 0x76c536c44914ab 0x105c20a82550d76) (w 0x1a408e825094df 0x29bc4d781090312 0x4741294251948e 0x136a537c0ef0236)) (q (w 0x201c199810f05be 0x169c1c087f50f7e 0x1b9c40587e50e16 0x26bc2248299089a) (w 0x3740798a6f000e 0x6b40d78a4704a2 0x239c13b822d044e 0x1c7a128c69d1486)))) (q (q (q (w 0x89c1288a2304ea 0x58c08d4251845a 0x24ca38fc2570d3b 0x345074a43939e) (w 0x290e5218256941f 0xb7c4e3886b0635 0x1cfc4e0486b8656 0x1cfe2d185a105be)) (q (w 0x21ae2d185a110d5 0x199e29383770ccd 0x141c285830909b1 0xb7c19484da8613) (w 0x1a4035812289b7 0x291e07284da8a17 0x94a537c2c90569 0x213c0ce4a7383ea))) (q (q (w 0x29d61ba8360909f 0x29ca53cc09f0435 0xccc3e24a7383da 0xfb438b4a7b8652) (w 0x3ac4594a7d87d6 0x230a540c79301de 0x10f429340d181a2 0x1d9e2d087669507)) (q (w 0x33c20b813d1491 0x1ac03489aa950f 0x268413887629357 0x1e4c1f686fc9343) (w 0x1d8c13887969513 0x133c2834a8b801a 0x2a3e3388126951b 0xb7c18c4a918b82))))) (q (q (q (q (w 0x2a561ae8a489527 0x25b620b80eb12d9 0x1ac0338069001d 0x2a661178006952f) (w 0x1fea54dc4e505dd 0x34254ec7110ece 0x3cc47e80290c56 0x1abc18f40d181de)) (q (w 0xfe43f846af8b46 0x95a54fca7d0e0a 0x2a860778109008e 0x2a8e26e84df0871) (w 0x95246ac5a311a9 0x166250dc1091436 0x18a43434aa58a8a 0x2a9e217877e8c53))) (q (q (w 0x28d250dcaa11435 0x40a51ac27d04d2 0x94451a4aa18166 0x2aa6134827c946b) (w 0xb8617082db0d89 0xa6c4a080230125 0x9a41268007033a 0x2e4128810304fa)) (q (w 0x28d420b85a700d6 0x24fc13480068127 0x26bc049825104fa 0xc2c26b4093946a) (w 0x166c2cc81651283 0x1aea0fbc1f714e6 0x95c12c81ef14da 0x42420a841714a2)))) (q (q (q (w 0x29b651a80ef02c6 0x1c9a555c5a714bd 0x297c272868d0e7e 0x9ac134874f07de) (w 0x9f40d7865b04b6 0x2aac08488ff01ba 0x1cfe51a8a6d0502 0x19aa550c0eb1541)) (q (w 0x9445508a6d0e7e 0x62408e82588e7f 0x1a32536c28100d2 0x22cc54d810f09b6) (w 0x1c9c08f8279049a 0x23dc44e424d81ba 0x196c54d868d10d6 0x9340cf81af0312))) (q (q (w 0x1c9c53680f311fe 0x5e454b866b023e 0x28d4034805304a2 0x96404b896a849b) (w 0x3ac05982810312 0x94439f8067049a 0x2a6a049c093146a 0x1394439418982ca)) (q (w 0x9e62978862849b 0x253a26dc269141d 0x1cfe00484151336 0x166a431ca9f128d) (w 0x9f2435c5991282 0x12320fbc26903ee 0xb4e2bb857905a6 0x5ba246c3270851)))))) (q (q (q (q (q (w 0x264a439c19b008e 0x147244ec4cf140e 0x154c2cb49478d4e 0x266e16f83ce9327) (w 0x19562d684b90ca9 0x60a503c15b0935 0x16cc41a45f38be6 0x169248ec91d1002)) (q (w 0x1322433c42f10ce 0x35a264c27301ca 0x62c1404a3584a2 0x944085821914db) (w 0x8a42bd4a97819e 0x1fd41d6859e9537 0x2a5e20b8a969543 0x13ca556c2df1051))) (q (q (w 0x1a8c2c54aaf8d2a 0xe6c16680d28d47 0xe6e4658458859b 0x288a465c4e50b51) (w 0x2ec51a827d03f2 0x2ac612883a70ea2 0x25c3958aa10d75 0x2a5c51a821703e2)) (q (w 0x25e12883a70176 0x7ec51a85790ae1 0xe9c04b876303f2 0x9cc558825104fa) (w 0x2aac085409784e2 0x7c4075810283e3 0x7c4077810283e3 0x28d620c83ca83e3)))) (q (q (q (w 0x1e0a54bc4e70b51 0xe543a34aa193e2 0x1d1e20988bc872b 0xc32440c4171101) (w 0x16b44e3430d8a96 0x22f620b890c8a97 0x1832486c00d0d75 0x16b44e0460d8b56)) (q (w 0x1a1e20686869383 0x26e24e3c0b91389 0x13745464aab882a 0x268654589a0951b) (w 0x26fa041c40f0105 0x103c2aa49bf8812 0x211608b88448aab 0x16e2246c5b50919))) (q (q (w 0xa6c17345b9926e 0xe4e223839285cf 0x29a172c28705c9 0x24fc16940a7881e) (w 0x291e0878a4685a7 0x1a5a39fc0ed0e7d 0x16ac4fd46978b62 0x28de2088a3693f7)) (q (w 0x28aa253c5b5094d 0x11142f74a2b8b62 0x1d2e221874a8bdf 0x13ea26ac5af09a9) (w 0x44409644fb888a 0x27862d889e0825b 0x1aaa4dfc5af137d 0x102c1c846ab881a))))) (q (q (q (q (w 0x1236205848c8723 0x29424ebc3fd13ad 0x102c2534a518012 0x147e207851e894f) (w 0x22421fdc4e307f5 0x103442048918b5e 0x214e2d688529083 0xc7232fc5b10cbd)) (q (w 0x1024152832900b6 0xddc2ad85269517 0x28360128a0c8ab7 0x1772558c46f13c1) (w 0x2942e8828f08fa 0x1d9c07e808706da 0x1c743b8809701ca 0x77c0d787830ef6))) (q (q (w 0x6b436d810f1342 0x9c41398751046a 0x2aac20a889e810f 0x171427c80871362) (w 0x10ac33486630bb2 0x22441fc84c7098a 0x1bec3c484d5021e 0x94413e825b04da)) (q (w 0x67c04b85a30b42 0x6bc3c181ad0db6 0x9c413987511342 0xd143b34087846a) (w 0x3f61288280814b 0x21e1388779010e 0xf7a23ec33d0d85 0x10bc22c45d187ca)))) (q (q (q (w 0x198e00188688bb3 0x6bc4ff4869821a 0x27744d0489f835a 0x8d41398751113e) (w 0x9c43b9808704e2 0x1f2c19486f2810f 0x1b54194870084e3 0xa4614884d88ea3)) (q (w 0x27e226cc2a508b5 0x19c4219489f818a 0x299c2aa845d13f3 0x197448888d11086) (w 0x168c2d084230a42 0x27fe05d808691a3 0x2ace14c844d0701 0xd143db4ab58892))) (q (q (w 0x23f40518a48956f 0x288a47ec251042e 0x11342834ab9844a 0xa9441045078896) (w 0xadc1d14abb8f96 0xa46148848e856f 0x122e2d185a10915 0x1242247c13d05a5)) (q (w 0x46a248c4670592 0x1ac32d4abd818a 0x2afe2d3810b0c8a 0x1b42560c89f0019) (w 0x2342368c0c50bce 0xcec54387d9054a 0x291c072876707da 0x1d0409d8129012e)))))))) (q (q (q (q (q (q (q (w 0x21c09e881b0f62 0x2420b88fc8ecf 0x2ec08348d1818a 0x13e027816a91fb) (w 0x19f20b5c4af095a 0x862027c90b009e 0x2a142404a878176 0x2b0e55c827c950b)) (q (w 0x9f4562c1ef090d 0x9cc51180871572 0x256c09d811884e7 0xc9c0d686de9573) (w 0x2b1e13980fd0666 0x2b1c491c9230dc9 0x2b1e13980fd035a 0x20c2564c2250425))) (q (q (w 0x297a565c81d08de 0x2b36003800b001a 0x1c005800d0c25 0x25c2d08948959f) (w 0x252656380fd033e 0x2b464018225159d 0x19b2569c2250019 0x204c003800b001a)) (q (w 0x63453c810c95ab 0x29e606285a7031e 0x179a537ca6f08d5 0x3c408445e7818a) (w 0x2ae256cc06915af 0x2b6e4098ac19582 0x21c56d893f1581 0x2a560c27304a2)))) (q (q (q (w 0x85c560881312ba 0x2b6e128808713fe 0x24fc24781f30015 0x27fc10c821715b6) (w 0x9cc04382511582 0x257410b448f89d6 0x1d3a560c087044a 0x108c1f283eb0b2e)) (q (w 0x13e43f2869f1146 0x200c0c6846f00fe 0x168c2d08a5d0432 0x2b1c0cf8087012e) (w 0x1fd4226844f091e 0x9cc07e8ac10016 0x1124486418d84a2 0x139c09e821b08ce))) (q (q (w 0x2524236846f15a2 0x9cc2478087043a 0x62c2f38102891f 0x21c24782191572) (w 0x2ae2247c0fd04e6 0x6342478225113e 0x21c05d8273010e 0x1f6c29887de831b)) (q (w 0x89405d8a5c891f 0x89400345978016 0x6bc405865b1572 0x179c569895a8bcf) (w 0x4f40d7880b0b2e 0x1a7e16f849e8b2f 0x9cc07e8597010d 0x1d9c3494597831a))))) (q (q (q (q (w 0x1b1c29088230116 0xfb41948a47021e 0x1fac3fd871101ca 0x1f641528109082a) (w 0x25c2d080691102 0x206c0d686ed010e 0x9cc0d787c50b2e 0x179a349c18d01fa)) (q (w 0x21c5668225113e 0x3f413981af1016 0x2b222f3c693031a 0x3140e4c00d0392) (w 0x179c035818b0cb6 0x6bc40580870d26 0x179e0c680fd04e6 0x62c07f81c90cb5))) (q (q (w 0x3fe0d7880b00d6 0x1fec15283ed1081 0x1f643f587111056 0x196c46880ed10de) (w 0x1f142cb881b012e 0x3fc566822501ba 0x6340d7880b0bce 0x62e04380fd04e6)) (q (w 0x8940c580051571 0x202c04380ff159a 0x63407e8273035e 0x105c3ec40ff8bce) (w 0x1d9c54e810b068e 0x25c3fd8329021e 0x3743e281ad0dda 0x1fac034804b033a)))) (q (q (q (w 0x179c07f871101e2 0x63407e8273035e 0x2afa025c0870176 0x12c2708a7913fe) (w 0x63413980fd010e 0x21e0e886668097 0x162a04bc3450a2d 0x168425c842f0736)) (q (w 0x203c298881681fb 0x14c44c640ff9026 0x2c006866d1162 0x47a0c5c0ff000e) (w 0x1124003800b001a 0x7260e3890c831b 0x9ea139c00d0231 0x11b42be439b830e))) (q (q (w 0x165e23785688a2f 0xb22f3c3590a49 0x25c42a5469386b2 0x27f425946c79382) (w 0xb2c4e547678962 0x862165c39f074a 0x1b1a420c027004a 0x11bc07e46c78656)) (q (w 0xa4418440fd8a62 0x21be09e82148523 0x85a2e8c33b0ba1 0xbac30648818392) (w 0x9e42c642eb8b56 0x1afc44fc3cd04f3 0x234643c88570c82 0x2392168c2d11535)))))) (q (q (q (q (q (w 0x70410648e590ae 0x1a8e35185189293 0x256e2bb822f0319 0x3400580070d19) (w 0x1c08d4971900e 0x1c39349cb801a 0x27f63df800d0016 0x27fe3e081330ee5)) (q (w 0x1092423c8470305 0x109602d82df1116 0x1d4e00c804b0ea5 0x127a445c48503a5) (w 0x1a140c2845d062e 0x90430488bf10ca 0x27f4217813302b6 0x1374511861312e2))) (q (q (w 0x70402584e109be 0x146423682ae862f 0x4cc43286a708b2 0x184c3048607085e) (w 0x5e40ad888b0482 0xabe0e081ff0096 0x25c415787651445 0x1c8c12d83171316)) (q (w 0x24244c6811b04d6 0x1c08c818d121a 0x15742cf800d0016 0x1d8a157c27d04da) (w 0x1c08c82af042a 0x167c005890d001a 0xabe13e826d0aba 0x11342838a410a09)))) (q (q (q (w 0xc5e14a82990896 0x1092282c5450aed 0x1e4436e878d07da 0x1243cd86fd0f26) (w 0x1eec16f87e0884b 0x12c13a876e8ecb 0xcd619a829c9117 0x82a157c233055d)) (q (w 0x10bc0998a071352 0x74a4d4c1c104ea 0x9ac1294a4189be 0xbe41b68994948f) (w 0x146415f814d0906 0x116422e849f0a3a 0x10bc0ad89a902fe 0x17f43428865117e))) (q (q (w 0x70410585f912c6 0x283a241c2750266 0x5440cb45f98a0e 0x56c3c045fd8252) (w 0x16cc20149958ede 0x22cc1f6872e9353 0x340038a5d8cd6 0x43c0074a798016)) (q (w 0x340038a9b8cd6 0x16cc4304a9d8016 0x1d5e02587569573 0xc013816f0331) (w 0x2b06005800e957f 0x1d5a563c803159d 0x9b413e4ac98266 0x2636006898c959f))))) (q (q (q (q (w 0x22fc0bf8129150d 0x1b642f04a878c12 0x1e1c099881e8db3 0x1e34194842495a3) (w 0x109637e86dd021e 0xf7a569c08f0a39 0x104c1ac89f70596 0x12c2d685a48597)) (q (w 0x18d6025863493ef 0x22456dc1bf0421 0xf40b04add8096 0x58602582410486) (w 0x1d5a1edc34507b5 0x1ac42ff856908aa 0x115602588570bc2 0x2b7e227844b0ae9))) (q (q (w 0xc6c15282df1031 0x4cc40c4ae1863a 0x60c43e878115c7 0x2b9e25c8a0695cb) (w 0xeea574c1ad04fd 0x12b425989d709ca 0x12c049878c8777 0x275e152831c895b)) (q (w 0x2bae2d6832b0d9d 0x1ca38cc719079d 0x286c0834aed87e2 0x18fe196863e9437) (w 0x2bbe1fa83f10c41 0x2bb2510c3b11441 0x14f45484aed87ea 0x5c441c4af18a62)))) (q (q (q (w 0x20e627c84f5065a 0x245e57689170845 0x2bce110821f0b81 0x284257ac3910f6d) (w 0x422508c7db091e 0x231415a4af780ce 0x1c0a15ac2c908d6 0x1a1424d42c984c6)) (q (w 0x23161f5842888d7 0x4e24cfc99f0699 0x18fc198807315da 0x4e635f869509e6) (w 0x4e42788479122d 0x18e453b41398d7e 0x245e242857689e3 0x11ae25c846b13ed))) (q (q (w 0xd82167c2cf0bc1 0x9e21bbc52d06ee 0xfac42b8a010d7e 0x163c24a83ce84f3) (w 0x2384328889e892b 0x27de5768120913f 0x9fc57cc8a10501 0xccc1fc840295f7)) (q (w 0x6b437080490f9e 0x12c0d787d90b5a 0x15e257ec78f0e06 0x231257fc549045e) (w 0x2bea462c5ad0666 0x2bf657e8afb8afe 0x2c06381810f0f9d 0x2bf60d686e115fa))))))) (q (q (q (q (q (q (w 0x2bea580cb010dc1 0x14bc0ae4afb95fa 0x35401182d482bb 0xb560fa81f901ae) (w 0x28ca013c0270289 0x15a257ec04b0476 0xfb427e4b03829a 0x150e1b68542960b)) (q (w 0x28e2583c0a90205 0x12c4d24b0981d2 0x2c2e2a2859a934b 0x165a586c9dd0e55) (w 0x9b44464b0f8b62 0x2bec3ef872b1623 0x2c4e117827c95f7 0x2c5602583ed0805))) (q (q (w 0x17fc0df8add0c69 0xa7256ec04b0bc2 0x250e28489430616 0x10dc02785011481) (w 0x884095820a809f 0x162a58bc5bb0a03 0x1b82082ca07020a 0x10cc22c41a5834a)) (q (w 0x4c409589e29633 0x279a58dc15302b2 0x48258ec4e300fe 0x1f640d184b90272) (w 0x1f5c4f384150dae 0x1ca43e887a7163a 0x4e63e785af0092 0x1f5409c88830489)))) (q (q (q (w 0x6140cf81330256 0x4e64be804b0302 0xc4c36183b10845 0x16340da853b04f2) (w 0x22b443c88a30482 0x12c2d7893b11c2 0x8ec58b488387d6 0x39c2db888304c2)) (q (w 0x10543db87cd00be 0x1e9c06e80390212 0x17842ff87290fa2 0x12449d88ad12fa) (w 0x14c02587cf0b5e 0x2c5e16482449107 0x228c42b81391106 0x17d449d88ad10f2))) (q (q (w 0x1f3c2d780490bc2 0x4cc10841398096 0x148c08387d50152 0x18e41a783ca9107) (w 0x14f425885bb05b2 0x163c2c684b70a76 0x10543e683eb01ce 0x8f428088830b4e)) (q (w 0x1ca43e880dd047e 0x238443c86410a1e 0x1242f085ff1276 0x54402587cf0b5e) (w 0xd3e0ad87d702a6 0x12c62d783eb11a1 0x4403281a513c5 0x42c02280ed1132))))) (q (q (q (q (w 0x1ca43e887a7020e 0x2a425887cd082a 0x67c140821d041e 0x18d40da8b1b0306) (w 0x17d439487d10f4e 0x16bc02485e10bfe 0x54c0ac804b0f9e 0x10dc02784a48023)) (q (w 0x60c09987d509c6 0x4412d827f033e 0x1242f085f50eea 0x12c3ef87cf0b5e) (w 0x1e3c0ad87d702a2 0x2262008cafb0eb2 0x42404c80f10172 0x12c20d2c4150216))) (q (q (w 0x16bc0258635036a 0x132e265827c8963 0x1f34258825b0472 0x44029817d034a) (w 0x17fc09c834f0023 0x1d643ba804b0bc2 0x16bc024878f15f6 0x4e63ee87df0f9e)) (q (w 0x5fc51981310161 0x16ec0cf821d0ba6 0x96c130827f04fa 0x24ec456897d0482) (w 0xd3e02585e10bea 0xfac3e6841507bd 0xd3c11e82eb07ca 0x1ca43e880dd011e)))) (q (q (q (w 0x1242f085ff0a02 0x12c0e087cf0b5e 0x1154218423d8676 0x9f42dd821d0bc6) (w 0x56c0a9825b04ba 0x140411e8a39134a 0x258c2ff8a110a36 0x70449d85e1115a)) (q (w 0x1f7409c87db091e 0x1dd402587290fa2 0x1243c78afb0eb2 0x4e63ef87cf0b5e) (w 0x53400b817513c5 0x116422e818502fe 0xdec3ea842d0266 0xb6429784b70cfa))) (q (q (w 0x3a413c858d0b1e 0x1ca43e887a707d6 0x17842fa88e10eea 0x9040da88bb1392) (w 0x12c2d7893b115a 0x14c4bf87d4847b 0x1f3420a81090a46 0x17842fa8775047a)) (q (w 0x8f606e804b0b5e 0x1f6409986d70fa9 0x41402984b9030a 0x1f5c4f384150212) (w 0x1dd412081b5047a 0x24ec4708683115a 0x12c2d785e10bea 0x2244af410581ba)))))) (q (q (q (q (q (w 0x28cc098812b0072 0x67c10e817f0302 0x98411d827f04fa 0x1e9c4be810504b6) (w 0x22b43ba87290fa2 0x16bc2f085f51276 0x10544f341058096 0x56c11f87d71106)) (q (w 0x17fc3ba80dd020a 0x1f3c2d780490bc2 0x22b458b41058096 0x414008804b1276) (w 0x1dd402585e10bfe 0x1f3c2d780490f1e 0x2bec3ac81390fbe 0x246c4ad8a408023))) (q (q (w 0x16344e0852f0fb2 0x56c26841058faa 0x14c58341398096 0x178211ec1830422) (w 0x2a43ea81331206 0x279c20a81070a46 0x4e43eb804b01ba 0x1f3c2d787db0382)) (q (w 0x16bc02486350092 0xb243ed81c10f9e 0x1d643ba878f0022 0x60a008c7df15f6) (w 0x69c27d427980a6 0x16fc4fc83568593 0x4e21a7c1bf13c6 0x24243eb837b836a)))) (q (q (q (w 0x11b422c842d0606 0x272409985450aee 0x115602587751176 0x1472247ca8d0fb1) (w 0x10c4258c5190a86 0x17042f184d18d5a 0x10dc181453d8b76 0x149c0ae84668a87)) (q (w 0x2c220aec4e3086e 0x22c1a685bd02b2 0x258c28c851d0a66 0x14ce316804b1276) (w 0x5fc316c19f1619 0x220e099804b0cfb 0x67c236846f091d 0x4c00d818308b6))) (q (q (w 0x60c0cf8a8c891f 0x11b423780170fb2 0x19c4219845908ba 0xd3c247820f15e6) (w 0x1f5c441815902a6 0x12c39487d10f4e 0x56c33e434f8266 0x123c4af467d8096)) (q (w 0x8440ac8153043e 0x1e9c12085010416 0x4cc02587290fa2 0x123c0e0834e891f) (w 0x17fc4e4867d0fae 0x22ec56e88ad0bea 0x12c099893b0bc2 0x123e136872a869f))))) (q (q (q (q (w 0x10dc0da8a1d0e55 0x17842fa867d0fae 0x16cc1a787d50096 0x151c31681828cfb) (w 0x19f431a862d8422 0x16cc2f085ff0bea 0x12f4503467d8096 0x19bc36b81270fb2)) (q (w 0x3842de89e3082a 0x1f443d3870313ce 0x6fc28787d50e52 0x2c6c0ae82450fae) (w 0x1f443d381b50402 0x4a43ea804b0e52 0x1f6225ec12b0262 0x262c25b846d09ea))) (q (q (w 0x138c21b890b08ce 0x1f5c0a8817b1107 0x4a425e81390482 0x22b41a787d50cfa) (w 0x22ec425893b0d06 0x16cc02588570d2a 0x12c0e0862c897b 0x10c429a85188c5b)) (q (w 0x1c0a33ec66f0242 0x4c433e85bd01be 0x14040ac81530c5a 0x7044d281390482) (w 0x17d42ff84bd0fb6 0x24ec2f088ad12c6 0x1ca43e887a7069e 0x1d643ba878f0096)))) (q (q (q (w 0x16cc024801115f6 0xcd21a7c7cf0fba 0x1374284888f061a 0x6843ec86e1099e) (w 0x6860cf87d30346 0x8da0d2c0530349 0x1f64247872b099e 0x1aa42a0423788de)) (q (w 0x15b421983af0c36 0x27242d984590ad2 0x175c058430d9096 0x17c3db40b18cde) (w 0x1743db43358eb2 0x5fc0d0833513c6 0x1ca43e887a7030a 0x1d643ba878f0096))) (q (q (w 0x1caa0d0c01115f6 0x115622a8335845e 0x9ea25ec2d915e9 0x12d42d383e10b2a) (w 0x67c4f384bd0ece 0x8743eb81510306 0x90410880dd0a8e 0x7044d287570272)) (q (w 0x17fc22a87db0876 0x178431b88ad0bea 0x114409988791276 0x1f642da87750096) (w 0x12dc5524455855e 0x1426216848f140e 0xa4c14b86d3061d 0x122446d859a861f))))))))) (q (q (q (q (q (q (q (q (w 0x19dc0eb850504da 0x149418780a30062 0x90430486850a12 0xabc02587d3036a) (w 0x150c3eb815b0a8a 0x2bec3ac878f0022 0x242438d8508861f 0x12c2a187d7061e)) (q (w 0x1f5415787d90b6a 0x4402487cf08aa 0xd3c3c78afb0eb2 0x7a41b6899e861f) (w 0x12d421685190a3a 0x69c4f383c7097a 0x2b7410885470306 0x18d439487d10eae))) (q (q (w 0x17d44b188790c6e 0x4e43eb85e10bfe 0x22b4120815302a2 0x70402585b51276) (w 0x20e4236895a834f 0x14bc04785bd0d1e 0x1e9c21685190a3a 0x1f642da857f0e52)) (q (w 0x12dc46341e9855e 0x5ec0f484af08ce 0x5640d381290262 0x1f5c12084e302a2) (w 0x18d445689630d2a 0x70449d88570272 0x11543ea830f0fb6 0x1243ba878f0096)))) (q (q (q (w 0x1f642da8afb0eb2 0x1f3c008834f055e 0x5fc0b98af2834f 0x12c0db8239061a) (w 0x4cc22c84330ce2 0x54c0bf41e99392 0x7a2186c04b02e6 0x1ca43e88493046e)) (q (w 0xffa0f4c50f0afe 0x1664295830b06ea 0x16cc2b4852f0b36 0x6aa187c7cf0fba) (w 0x176c4f185f700aa 0x4c187846f08ee 0x1ca43e887a7041e 0x6d43ee81330096))) (q (q (w 0x10e449381a5036e 0x6140bf819f03d2 0x114412d804b0472 0xc3442587cf0fba) (w 0x8dc58c40558266 0x6120d2c50f0926 0x56c0d5ca390a8e 0x2bcc33881a50fae)) (q (w 0xc3402a820b0422 0x22ec2fa85ff1392 0x1f443ee85b30bc2 0x1f3c024804b0e52) (w 0xcd428240558266 0xc0c216845908da 0x7a605181d6834b 0x22ec4e481a509ad))))) (q (q (q (q (w 0x2c2c3ec830b0b6a 0x12c02a82af154a 0x1f3c02480110f1e 0x1dd409981a704b6) (w 0x6aa02acafb0eb2 0x69602585e10bea 0x17842ff88eb0ead 0x96c02587dd0b66)) (q (w 0x1a2430a82ac8357 0x13e441c83270662 0x88a11bc5b508b6 0x8dc23985dd0c02) (w 0x79c09981830026 0x8740d2815b0406 0x1a5418687570422 0x215c2fa85ff1392))) (q (q (w 0x1f642da85e11176 0x7040d5855d055e 0x1f4409980550fb6 0x1dd43c7804b0e52) (w 0x442bf8afb0eb2 0x69c12d87cf0092 0x1f3401d83d080ab 0x15a40a681a113c6)) (q (w 0x149c296852f0676 0x1ca43e887a7086e 0x22ec42588790c82 0x83c009817f036a) (w 0x1d640c287750bfe 0x12c2f085f515f6 0x14bc58141a18f1e 0x12dc01d859913c6)))) (q (q (q (w 0x49a101ca07093e 0x6843eb82030162 0x67c493820f0026 0x8ec11c818502fe) (w 0x1ca43e887a7037e 0x17fc49d868304b6 0x17d418688bb1096 0x12c3ee85b30bc2)) (q (w 0x1543ea81ab0fb6 0x1d6402487cf034e 0x443c7877515f6 0x69c12d87750996) (w 0x1f742d985e10bfe 0x1e3c02580490f9e 0x281c01d88548163 0x5cc0bb887d093a))) (q (q (w 0x14bc42c417f8096 0xec2cc84cd10fa 0x281c24f84b705f2 0x17042f18691024e) (w 0x1f5c0bf89e30b76 0x6fc11c820102ba 0x1f443d381b5036e 0x96c2bf804b0e52)) (q (w 0x4ac09881290faa 0x13bc266415d8a1e 0x16fc29786910ad2 0x12dc17c803f0b32) (w 0x6862bf8a07093e 0x6820d5c0e10e05 0x21f40bf85bf151e 0x1e9c10685470112)))))) (q (q (q (q (q (w 0x96c0d5804b0e52 0x68612f870282ff 0x6fe30780df04cd 0x6842dd85dd0b6e) (w 0x6ac0bf8203843e 0x1e9c51c8b1d0fae 0x1f542bf87290fa2 0x17fc2fa893b0d06)) (q (w 0x12c45d884b0bc2 0x220c3eb417f8a1e 0x5fc0a8815b02f6 0x24ec34187d502ba) (w 0x22ec42585e10bea 0x4a402588570d2a 0x17520aec12b0262 0x1e9c4a480890002))) (q (q (w 0x16cc2f085ff0e52 0x28e40d582030096 0x15fc39487d10f4e 0x1f6c0e0804b0b66) (w 0x19c429a85c08003 0x14cc04584310a36 0x12c49d89630cfa 0x5ec4758a3282f7)) (q (w 0x5640a9867d0b7a 0x1f6c0e0800102b6 0x2c4098812b02ba 0x1f742d9893b12c6) (w 0x12c39487d10f4e 0x2bec3ac87750f1e 0x96c3e780490022 0x1f5a000c055034e)))) (q (q (q (w 0x1f6c2a189090a12 0x2c63ba81b50382 0x57655289411615 0xabc0d3825b0a86) (w 0x1543ea80010022 0x5fe33884d082f7 0x182101c4150215 0x13e419383330026)) (q (w 0x17040a5814f0306 0x56c0ac817f0b9e 0x82c10881e7034a 0x258c39487d1061a) (w 0x17842ff85f51276 0x16d402588570d2a 0x151c50581808027 0x6842e040618096))) (q (q (w 0x12020a5c7290fa2 0x5dc27b84f50586 0x6fc422417f82e6 0x12c40d5817f0bba) (w 0x79c0a586810d5a 0x1f4451c806115fa 0x96c2bf87750e52 0x258c15787d90aba)) (q (w 0x215c34a85e10bea 0x12c49d86830162 0x22c4a440618faa 0x10c433885bf03ce) (w 0x14f40f585190a36 0x1840ad815902a6 0x1f6c00981310256 0x258c2ff80b102f6))))) (q (q (q (q (w 0x1e9c49d85e10d06 0x1e3c02587290fa2 0x69c024857f0eea 0x1d6402a855d0faa) (w 0xabc3ec85b515f6 0x63e780110002 0x99c07080df0b79 0x4e09085dd0c1e)) (q (w 0xeca02ac3791285 0x902030c5df0c9a 0x10bc28e40b182b6 0x23cc339850481bf) (w 0x52e02d831a81c3 0x115a0bdca530999 0xb7c4d3417f8546 0x21f430282448343))) (q (q (w 0xb5410941a582b6 0x89439541a783de 0x123c13e41ab8002 0x14c438b41ab8356) (w 0x12fc36241bf8e26 0x20d41f587ee8447 0x2c08c821a846f 0x8e60e4800d000e)) (q (w 0x10a41d683290f91 0x219c413423b884e 0xa241c7425f854a 0xa944c142ad850a) (w 0xb5620a87048587 0x8ec21383ad0de1 0x1c543a8861e8477 0x20d4138861e8607)))) (q (q (q (w 0xc3611d830307f2 0x1bb201ac2d70069 0xb5e53d86df064e 0x2392187c5ad0ff5) (w 0x2c4e5433587d6 0xece09988d6869f 0x219a22ac937101d 0x94a23bc133054a)) (q (w 0x203c4c644898d82 0x8ec1f68302891f 0xc0e08c82148477 0x2332258c0070016) (w 0x12f614c829b07fe 0x97e418825f103d 0xa94099884708b5 0x275a22dc46d0fee))) (q (q (w 0x18d225fc1330be6 0x39438044cb836a 0x110c2b344d18f72 0x245c21c44d7888e) (w 0x142643e86ea8a0b 0x16242c682fd1379 0x24341a782528a37 0x11b427c452b91da)) (q (w 0x73424445338af6 0x194417a83ce8a7b 0x15061f4893b0806 0x50a2a3c3ed0e25) (w 0xdf433241438392 0x27ea1bec0d901aa 0x345604595875a 0xfe438945cf800e))))))) (q (q (q (q (q (q (w 0x864011837c8bab 0x12c2011c0bf0cae 0x47418140bf921a 0xdf64bb88268607) (w 0x1ee2258c1c10c69 0x270c2a845d7882a 0x11f41d584228bb7 0xf3435983470626)) (q (w 0x12fc41045dd87d6 0xad62d382b48bbf 0xf32177c5a705dd 0x13620b4c3cf02d2) (w 0x25ec04144d98266 0x11722f9c5a709b2 0x73412a45f7854a 0x1f0c25c87c48c03))) (q (q (w 0x1b641f1823c8c0b 0x8f62f085ff0bea 0xd3c005818d05dd 0x7ec2bc42ef882a) (w 0x1c006866a8c2b 0xe9c299461f8016 0xc9c42b84a70d2a 0x1c006865a8a67)) (q (w 0xd1428e462d8016 0xfac3f4464d8382 0x136440c46659052 0x169c0b546738f02) (w 0x4a4054820e82d7 0x149c05186768d03 0x7a4293468f8a4a 0x152448b46918a4a)))) (q (q (q (w 0x3a607485bc8d5b 0x176e24285a70bb5 0x704152842f0d49 0x107c2aa46a5868a) (w 0x19ec31b86490106 0xf4220fc42f0586 0x50436280b90a22 0xa9c150805300ba)) (q (w 0x20ec1c884bb053e 0x4a0a0c2df0b4e 0x4e4280853502ee 0x7041ed8a0107a2) (w 0x17fc43c8641068a 0x4e45d86a70bc2 0xf62073c0e701d1 0x20ec0a0829f08ca))) (q (q (w 0xf6a074c2df0b4e 0x1b120a0c0a70bd6 0x17402f8323064a 0x119618f83190796) (w 0x2ac3618a350631 0xe3c1d583a9015a 0x192431b8345014e 0x16f2280c8790c82)) (q (w 0x11f4337831f00ba 0xd1c056843308ea 0xe241c682c309b2 0x169431b864910ca) (w 0x74a1a3c0a710f2 0x15242bb44758b4e 0x169c4e1828288fb 0x176c1df85508507))))) (q (q (q (q (w 0x14d619f86168a23 0x22405785d311d1 0x1aac1e88a370542 0x22941f383e90d0e) (w 0x169428f88cf0ca2 0xd1416f88bb1276 0x2be45785888113 0x187c0ad80e50489)) (q (w 0x9b42a8c72312e2 0x16f612d826b0b13 0x174e20b88f70001 0x97e568825f0f91) (w 0xf1c13e84bd0b79 0x16f600c893b115a 0x1fa412d81c10271 0x1dac13e87910fda))) (q (q (w 0x4cc2ec45db882a 0x6447b85da8bd7 0x107c2e945bd8b7a 0x16d43c187c50d83) (w 0x1b1420a87ea8d8b 0x20ac40d88230b6a 0x1f22362c5b5055e 0x1b0649085b30d82)) (q (w 0x16cc36084150fdd 0x1b1449a88271062 0x16f62de80190b66 0x1e4a360c4150fc1) (w 0x1a942e946c591ee 0x1b043bc81330f76 0x1fe43fe87f70d8a 0x20622dec0190b7a)))) (q (q (q (w 0x269a2e9c7c30aaa 0xb7c3cc87390026 0x24ec34185550112 0xa1442b86b109ae) (w 0xeb435586870036 0x1f02009c8bb119e 0x4c3c687731592 0x22ec46788a70ba6)) (q (w 0x67c2f94013875a 0x56c099882b0db2 0x20743e388251596 0x15b4009879f0f0a) (w 0x105c000825f075a 0x22ec4e488570d62 0x1f9a009c5a5114a 0x43f687e908ee))) (q (q (w 0x105c20a85d70ed6 0x9ac29540138026 0x1e4c4538ac88113 0x22ec3bc87fd0fee) (w 0x120c3d040138026 0x1ed440888271062 0x97c2d9873284bf 0x4c490891f126a)) (q (w 0x874119822d0112 0x50212fc0190b7a 0x1e6c3e1867308da 0x11dc0ad878c8283) (w 0xa040cf86d90282 0x1a9c4e484170022 0x5062ed81331176 0x10bc24f82df0ed5)))))) (q (q (q (q (q (w 0x1dbc3b9878102b6 0x24ec34181410907 0x4cc4ed86d88283 0x1e7c3c2882502b6) (w 0x1c320a0c1410a57 0x20840e0813904c6 0x1e643bf8819103a 0x174e048870e8b7b)) (q (w 0x194445688570d7e 0x1e6c41485db1276 0x127c1e4851c8be7 0x1a9c0ad81c11472) (w 0xf2649d86831176 0x5a424f808d0a31 0xb7c10f856107d6 0x1c843d087a30552))) (q (q (w 0x194435383c90f1a 0xafc142893b0d06 0x11640a7844310ce 0x4cc45d89c9085e) (w 0x1a0c24185f30bb6 0x504009852b1276 0xa94280408d8b7a 0x50420b87d68283)) (q (w 0x1fa20a0c73d100a 0x1f0c0a083c9882a 0x28ec0f984888283 0x1be42bb83c10086) (w 0x4cc2ec81408087 0x1dd2241c8bb1392 0x10bc22b82a5082e 0x272424187730f02)))) (q (q (q (w 0x105c3ea44839176 0x14ae28f83450a03 0xfe429584150fcd 0x1f0440c88210e1a) (w 0x105c3ed44838906 0x1f1c45d89c909b2 0x11b42418785103a 0x2062295c0190086)) (q (w 0x2ada0a0c7810282 0x44c06e83cd02d2 0xecc36c823d002e 0x194420b8281033e) (w 0x219c53e81331276 0x11dc3e645618266 0x16f620b84150bae 0x4cc43382bf0ac2))) (q (q (w 0x96c24445618886 0xfe428c858d036a 0x1e1c3c486fb0a62 0x120c295842f0ac2) (w 0x22ec35388570d7e 0x6412f808d0282 0xfe44f5858c8907 0x207c410870d0a62)) (q (w 0x14ac42b86bf0906 0x120e00c825f011a 0xf3c06e89db0479 0x8f649d865105be) (w 0x8f4295c4150fd9 0x20cc389813307f2 0x1e1440e87c7104a 0x97c00c808d0906))))) (q (q (q (q (w 0x127c1ab8154811b 0x10bc23b82df0fba 0x5560998867050a 0x1edc3e485950f95) (w 0x24ec341841702aa 0x70c10788670036 0x110c453820b0372 0x22ec4e4813308b2)) (q (w 0x8cc0a085bd085e 0x6412f808d043a 0x140200dc08d0d36 0x207c41089fb075a) (w 0x874119825f0036 0xd3c12c401b811a 0x3744cd852a8283 0x6d438983f90282))) (q (q (w 0x24ec45386510416 0x209441981331176 0x1e1440e87c7101e 0x8cc11680130036) (w 0x97c00c808d043a 0x6e20b87ce8027 0x1de43fe87f708ee 0x6400987bb0ff2)) (q (w 0x23620a87f08027 0x16bc20f84170fbd 0x20cc3e58829011a 0x2362d787891042) (w 0x1b0409986a50035 0x3744c285188037 0x12644cd81510b02 0x1b0416f83ef093e)))) (q (q (q (w 0x19d4320868312c6 0x1c1c23684590cf6 0x10bc00d87930086 0x1ff43fb88010266) (w 0x2343dd87f90ef2 0x97c009891d0466 0x2c1438740138032 0x1e6c20b8001068a)) (q (w 0x6e1e4893b0ca2 0x90425b825b0b39 0x1bf40ad81c10342 0xd1428f83e507da) (w 0x22b400c84170002 0x28e2021c93b0d06 0x1e340ad81c109a2 0x641e3801b0086))) (q (q (w 0x282458286fa8087 0x24ec32880430ede 0x37415a81028087 0x252451c81290152) (w 0x8740ad81c10eae 0x105c20a85db0f22 0x23645d88a7086a 0x64021801b0026)) (q (w 0x20a200dc0430ed6 0x215c35f879b0ba6 0x10e49d8651115a 0x99c266861d0c1d) (w 0xf6c120817703d6 0x3a40ad81c10342 0xfa43a688150f46 0xb7c28f8a0107da)))))))) (q (q (q (q (q (q (w 0x1a9c42b86950032 0x1a0c32888ad1176 0xd142d288a51276 0x96c4e887c88283) (w 0x7041ed82410a62 0x5043c687cb02b6 0x1a9c00c84170022 0x4649d88ad1176)) (q (w 0x1e2416f8a091401 0x10d402180110ee6 0xf22008c01b0026 0x640098011011a) (w 0x2452008c0110ed6 0x4400dc26b0afe 0x50613489708087 0x50413e822d12e1))) (q (q (w 0x41417587dc8283 0x2a7c28f83450fbe 0x215c35f83c704b6 0x280c225834e820b) (w 0x169c13e822d03a6 0x9a408289fc82ab 0x504228841702aa 0x10d400980110086)) (q (w 0x1fac28887ee820b 0x2a7c12d89c105d6 0x1afc20a81550fe2 0x10c0a0810510ae) (w 0x4600984350022 0x2734073833d07a1 0x74c1d6846d146e 0x3a441582af1062)))) (q (q (q (w 0x20342d384170002 0xb7c3cf87450f66 0x1ac434a84350afe 0x194445d88cf10ae) (w 0x1aa433785a5114a 0xb7c24f81270c36 0x209400c879f02b6 0x10e228893b0d06)) (q (w 0x39c095805f0309 0x25f435984c10b82 0x19bc33880431066 0xb7c0d0849f024e) (w 0x1ecc406878508a2 0x20943cf815b0e8a 0x1a0c32888ad0032 0x14ac2f085f51276))) (q (q (w 0x10e00887c70026 0xa8415382230b1d 0x554232883304b6 0x38c20b87db0036) (w 0x1afc32888a5079e 0x215c49d85a50a3e 0x203400c82df07da 0x10d438988250e8a)) (q (w 0x443e380430a56 0x39438340118026 0x56c0e08a39011a 0x643fc80130f26) (w 0x10e00887fd0ef2 0x6c1a288630a3d 0x1ff43fc84170f9e 0x1eec02186c1078e))))) (q (q (q (q (w 0xabc41340118022 0x1c62021c8291046 0x21dc3ce80e502b6 0x1c62046c3c70e22) (w 0x1c544bb80e507da 0x6404682af0f42 0x38e1168ad4811b 0x23412d827d0466)) (q (w 0xa0a074c5b30b6a 0x16d4228891d1232 0xabc3e441058b5e 0x41407482df0f8a) (w 0x10d42d985b5082e 0x16cc2d780430026 0x1faa074c0110b6a 0x105408287ef055e))) (q (q (w 0x3a42d985b5082e 0x3a621a80130022 0x16d448e8511105d 0x182c1e841058b5e) (w 0xd1438380e5048e 0xb7c3fe84170f9e 0x704360815b0f76 0x14443fd41278ffa)) (q (w 0x506400891d0b5a 0x1fe43bc81270f25 0x412074c01901d2 0x4c07480110036) (w 0x6c0a04105886a 0x4c00880e9020a 0xabc0704011886a 0xeb41a340138466)))) (q (q (q (w 0x1cf441387e9054a 0x1f0c40c87af100a 0x341bb40e98f02 0x96c2c44105921a) (w 0x96c2a8412784fa 0x6c454e823a8283 0x49c116814104fe 0x14b404f810282ab)) (q (w 0xe3419d80a9147e 0xa942eb41b98712 0x56c0c280530372 0x1e443b58133075a) (w 0x6e620a87e70fde 0x1b620e1c3ad10b9 0x67c0e18ad112ee 0x1a3c0a0852f04fe))) (q (q (w 0x22b400c821d045a 0x49c21c80131276 0x17d407481b9097a 0x24ec2f088cf115a) (w 0x105c20a80011176 0x4421c80130032 0x9fc2fa896e81d3 0x2341e7825b0cb2)) (q (w 0x1c5416f83ed01ca 0x1e8400c84150fde 0x4cc41387c912ee 0x24d42da85b31242) (w 0x4400c801301d2 0x9f413686908027 0x159c10e852f011b 0x3a623a846d0ada)))))) (q (q (q (q (q (w 0x70a0dcc26d0319 0x9f42cc821d0a5e 0x10b450384b70372 0x1fbc3c883ad01d2) (w 0x1a0c25e81550fd2 0x24ec32e86b1115a 0x4400c82af10ae 0x105c00084150026)) (q (w 0xf040dc803082ab 0x8cc479854504fa 0x209a0e9c415082e 0x70c36c87a102b6) (w 0x1a44248852f0252 0x50450541c38b4e 0x49c10e822d0386 0x49e0e9893b115a))) (q (q (w 0x49c3f783ad01d1 0x74c42b86b1082a 0x6e413e40e98032 0x49c116818c824f) (w 0x55425e80e9024f 0x4420b84150002 0x9b456a40138026 0x3a4071827c81d3)) (q (w 0x151404640e3855e 0x49c071893d0466 0x38e136886a811b 0x4400985b30119) (w 0x14f448684888027 0x4e00d8012811b 0x412074c90d06ed 0x149a082c415082e)))) (q (q (q (w 0x49e082854903de 0x49c21c86ad0319 0x49e119893f04fa 0x5062ad837b0e45) (w 0x7bc0aac1fb0a4d 0x70c0a089708387 0x27d43f7414184b6 0x1e8441388350e2a)) (q (w 0x1d418a86de83a7 0x88c08785088447 0x109421183890ea2 0x14a419d81d3075a) (w 0x7bc0fd8863061a 0x22b42fa8141031a 0x24ec2f0865d119e 0x105400088571176))) (q (q (w 0xa040cf81b1082e 0x49c009801904fa 0x113c48641418022 0x88e0c686670d1e) (w 0x22b421183ad03a5 0x218c42b893b0cba 0x8ee20b84150002 0x504111c22d0445)) (q (w 0x49e0098011024e 0x1d3c2a485050385 0x16bc48e823304fa 0x49e0098011024e) (w 0x28406a807b0205 0xf0420a8361072a 0x279447185790a52 0x9bc2a481ef03f2))))) (q (q (q (q (w 0x8cc13e85c70022 0x20ba0a0c013024e 0xf1211ec5b50b5e 0x35406b803306e6) (w 0x14a419d838b0152 0x9bc0f781fb03f2 0xb5c1d6822304fa 0x233c456823b03a6)) (q (w 0x6420a88bb1276 0x8f40a080010022 0x208a009c013024e 0x4a019c79d02b6) (w 0xce437b4013882e 0x49e14a82990896 0x232082c18d0209 0x2952046c12504d2))) (q (q (w 0x10540468105031a 0x4c046c011082e 0x506134888c8027 0x1cca111c9dd0e65) (w 0x394360423b9622 0x96c38382cf048f 0x1e4c2e3827f123a 0x96c12381a484bf)) (q (w 0x8b402d827d0e0e 0x67c0d887330dca 0x1e4c0ad823b04be 0x70c216846a834b) (w 0x2004399822d04fa 0x56c0d287fb0476 0x1eec00880190f26 0x4604680130ff2)))) (w 0x2a1c12081b5090d 0x2c444b8872302b6 0xa040cf827d04b6 0x13844e))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,117660227911766),(3,15302295687),(5,15302295691),(6,15302295699),(7,657604719695413264),(8,8634080629280209616958),(9,9335106445876700626991),(12,95663820357678),(13,2072763),(15,130868802688602808906743815),(17,12349530247),(19,126456052375695),(22,999917878962176135),(24,9003105606939157643476),(25,8855491099955487432747),(26,128102769434758),(33,1053910490579599466),(36,95),(37,516155),(39,601711705544336743432958910638),(40,7674764365753912246410),(42,72846562308902719162286256),(48,297135835857889432578000748610),(56,38689094629935189986885658),(57,14942313105852063088706),(62,6826088023829811150988),(63,1949915),(65,100949254004974105169363023),(67,76171477315281164759933111),(68,16980074676),(72,517286693199637728055689100903967705489437),(73,12550848575),(75,13651113095330339184727),(82,2332717292293872877564855278870554),(83,316947410474810426097557692478),(87,12802616916633994494044),(88,94904624722236330264117295),(90,102816686727315),(95,1026921882392625298),(97,8670969634721742667915),(100,4612122917624927993888),(104,4908892834447809662251129562611855),(105,8486502191785355919560),(111,13651108587333000773682),(112,9335174031211019157688),(113,1139544862251368629),(115,122407096840672632358789126),(116,73450656274819710834868370),(126,2535600816706752625042968336105510),(127,1135043461781430389),(130,133605965422772),(140,91819019944070),(141,94018043199622),(142,98416089710726),(143,124804368777350),(144,14905419600110310195234),(145,99515601338502),(147,9298244511517399359632),(150,2089335797133173826439968242941962),(154,1139544860774793404),(156,38689574254271261716135983),(160,1532085),(161,8486529197438120943790),(162,126456052375686),(164,1139544311153000629),(165,100948774286038799349047313),(170,1094498966950027442),(174,9335174031211019190460),(176,777516413555760094553181634604),(180,470969905499491962500187657180306317983750),(181,8707921672963121168558),(182,128654538793098),(183,128655344099466),(189,2515296122368525333366585419956258),(191,13208337187768711635017),(196,8670987648018593210506),(197,1135043461781028981),(198,1859764),(208,109411771653779054783848495),(211,6973698022811108556944),(213,139102583734358),(220,16980402365),(223,1135040155125456924),(225,133605830926517),(228,125356876423347),(229,9335169527061367455961),(233,777502516148493557006649458735),(235,837769598330101906),(236,1089973376620331187),(237,1089971177462849682),(238,6862837375892594237487),(242,921139219441970303187357958226),(244,950361788171845811),(248,842269347653206150),(251,1139542659670909103),(254,8781695141208057888968),(257,14698070158),(260,16711876725),(273,1441888),(283,9298276025712023183453),(284,1026923531660066966),(285,2072672),(286,138554572284001),(294,1058448728514674830),(296,1515583),(312,1134986279256858705),(313,1026919682295283846),(316,11142477469355365228582),(327,14794739153262386675778),(328,623996742093050396105141698736),(342,1540282755446235158),(343,16980582641),(346,8523413698179507732623),(347,69521425955105635021537414),(353,108202661326189092844003375),(355,100949475365906288218857546),(356,20771641895413477735140884063891873826),(357,8966144560948835467414),(358,8597218688323234226386),(359,38689094494810157191872538),(360,76171514204269010885206196),(361,1121530463741853880),(362,14966013980),(363,131951059804241),(368,2028466291749516073564784185065478),(370,262473514573395310948597170186),(371,9335174029561080512725),(373,37783396492988639789695036),(375,129207918911668),(376,70730351792736861997449354),(384,100952795824878851417890895),(385,828762946549137542),(386,1071985919098724522),(388,9298244511517399384240),(390,7140032177223901875802303720251424),(391,131950053400672),(395,16175186149),(410,316950433269001833483510202428),(411,9335169526511544508630),(422,12470404365078758055954),(423,15302295723),(424,247614002861602096447494873094),(426,1139544311555875029),(429,999920078253801659),(435,16711647415),(443,8966135553199758000274),(446,9150639005139001606187),(447,1121523863249158325),(448,8781713157805590659276),(456,12322934001327489499150),(457,297140974714950986839901093940),(458,119861331779735),(459,14899331095),(460,1040453574210543751),(461,846777896760860839),(462,14832845001),(473,316943783365179566349508534286),(475,1121521666105204940),(476,94905288935628472513347613),(477,626468995172747330789821726875),(481,1026942225639629000),(491,3724368744495445259213762556098501381221564482),(492,13577312604388730871887),(493,111829918476942290041921591),(497,102814672379947),(509,8966180598543021744346),(512,16913244378),(513,38689205319407381120532512),(536,194620672491619),(537,194621209395299),(538,16242262243),(540,15705358563),(541,16242229475),(542,16040878255),(554,15369650290),(557,38718430569155299276755336526440030222),(564,8929066404872709161106),(571,21269980674613375623865864887892107311),(574,1121529913448792245),(575,2596457949339663019897467078934560),(576,13282196222757367775272),(580,1053945679448522926),(581,309520072249178594676352221213),(582,12987016787981905813536),(583,16241819762),(584,9150666055327894225062),(586,517286689427102108695301729244003095109658),(593,139104597409979),(594,9298240007917839073450),(595,4169401060405654708286),(598,12214452287),(600,38689869402176441069002778),(606,16980418778),(607,17115717207659283387569644421469560846),(609,9335137998015148269772),(612,316941063208429071974319644701),(613,6604510890821396422682),(614,13429788193594314162220),(616,119852002402331),(618,309520072249205630018011766801),(619,1693423836756484184),(620,108202698242195238399959087),(621,8781677103717186666671),(632,963229180482502800010052812884),(637,2535600817311215543840439949131810),(638,104575551798932480008347677),(639,116009685147786),(641,846779546028163211),(643,132507124932784),(645,99517547561103),(649,8966117537701803770003),(651,1121530462130864233),(653,4237315833064222388369022851401518292576829506),(655,38689574245281106435366974),(656,316941969902780279295553617942),(657,15772475614),(665,41375953649119384242042203941286428720),(666,156546505898354161178027518096747805097990),(671,851282596369686674),(672,316941969976580760890507526170),(673,9335174031210683621558),(675,1089933788496765019),(677,13577366650333239574576),(679,14899396747),(682,103367400792108542938767439),(683,9335169527061703000269),(684,999917878961684627),(685,9298276039463032750258),(693,73148203431966121018425546),(695,1058448728716075162),(696,1116992773280178230),(697,4192714342501109059612010883309064809450373186),(712,1071952929722867854),(713,114852675792881974466011165),(715,113643749955257346237980728),(719,15369437304),(722,233105055793214),(731,14351864145614343323654),(732,9298276039463033012434),(733,14315123789751604543522),(735,15089733908562725388294),(736,15089887040847405711394),(737,122056126636171),(738,3481969),(739,2039984),(740,3547451),(741,1094477526070509718),(742,14430126169),(743,125356406341648),(744,999919524135018579),(746,1089939836951601245),(747,14966014030),(748,13208386729564038815782),(750,263429277486649778812684974069220818773689387760869382),(751,2810206975397366475814574360934668731213537294),(752,237503102304318),(753,3187043),(754,122057535996043),(755,1099011914909573335),(756,3186987),(757,108203104088588605979025455),(758,1878064824006098994),(759,2535581007851665260734022372622370),(760,166584602312766),(762,3547439),(763,13208332681419566997542),(764,1085498364161032367),(765,614091105974102072920221810888),(766,1071953480081825831),(767,3547447),(768,1094478076094881946),(769,3121467),(770,1080992561818869838),(773,2842939),(774,14020088512500852293692),(776,3350845),(777,1035908187906162790),(778,1121515067156136117),(779,2028448957264014187361744988487686),(780,14647165200672710262850),(783,15302295580),(784,15052993570294320398402),(785,900817241850847366),(786,13355924648406880313355),(787,14497276114),(788,21269980649851854681295169527417667606),(789,599230082440861471039386992786),(790,131956697628784),(791,102266258841655),(794,4722789854223926706202),(795,3514703),(796,3187027),(797,15973703895),(798,1089951383434608754),(799,111225898334040836526579789),(800,3514715),(802,16040247435),(803,15200693644017212915800),(804,3514711),(806,111829881506892948957519927),(807,16175161566),(808,3416411),(810,37783101309060161110409278),(811,101167352135815),(813,1080944184179867760),(815,4103505916690493054526937070523963172245274690),(816,8486502191235264479321),(817,119859250946183),(818,9298212975316300472413),(819,9298276039463032791218),(821,80273610948636),(822,1116972981198831736),(827,837771247731761298),(828,1094495120404332698),(830,549957784193497929607120731413282958934050),(832,11437733509854981980215),(833,3416427),(834,3481963),(835,12618090910408166268950),(838,1053922586415644778),(841,8966117539351138852999),(843,36574286196931022201487422),(844,94905289007684416478355482),(845,1515574),(846,842269349062525062),(847,13355924648408021327914),(849,316950433269082905973854011442),(851,3449203),(855,227808473316528056540720521230),(858,13577348635934796931113),(859,12550873212),(860,8523422686684984516783),(861,125356406628498),(862,8892402621749313249456),(865,2028466290842674116885172300431366),(867,309519165923766788373264859153),(868,874016801191291753827765051447),(869,38690238436163497690366014),(870,8633918497494601515146),(871,316950433158366405036788400176),(872,122058140213395),(873,133605831188693),(875,16175128798),(876,38689094494803559316799526),(908,1906774311216278323433512003518490),(911,6936818041062713081990),(913,12483723322),(915,80273610948686),(917,14362771542),(919,981864992377716826),(921,1474656),(923,125903880405126),(925,1139547609419415733),(927,15705268371),(929,190773858123838),(931,1094495120471548102),(933,2535600816102142132265419658395682),(935,16912908412),(936,79171347423260),(937,102266259095598),(939,11437499272096421175334),(941,819684821210210321),(943,102816485294234),(945,12215287862),(946,119853948862539),(949,122607761047606),(950,981904030141407378),(1051,783705507583754289),(1053,12322934001327489499206),(1054,196819561537603),(1055,196819561537571),(1056,101167351849095),(1057,3383655),(1060,1117019159009239136),(1062,466993),(1063,71939720181062681064857742),(1064,125358889951436),(1065,2535581007247054731934273276076046),(1067,227057741840446),(1069,999920078253801619),(1070,38690090862203211029659704),(1071,38689205319407381657403424),(1072,38689205319405182097276960),(1073,16913219677),(1074,3481959),(1075,316947410622438425180156444710),(1076,8191336255710456561799),(1077,1139544862251368636),(1078,13208413754460270772294),(1079,1040432681274720431),(1080,842273196279382070),(1081,71939720181063231424782502),(1082,91277699689437103546294314),(1083,1080983764853334109),(1084,235304079048766),(1085,16174743697),(1086,91277847263391892245962766),(1087,1094477525801844870),(1088,1026923531727200406),(1090,14020088512500382261301),(1091,499761),(1092,100949106390483070995275783),(1093,102266795712559),(1094,1540277),(1096,309517654397566396361548759069),(1097,14899929230),(1098,14899929242),(1099,16712007769),(1101,1761434),(1102,1139543212648267957),(1103,69290938346567771454956415572857290778),(1104,138551150198969),(1105,3514721),(1106,3481935),(1107,3449143),(1108,3383643),(1109,2892123),(1110,3416379),(1112,1134987379708313724),(1113,80273610948704),(1114,837749804301860922),(1115,138550948855988),(1116,1094478076094660755),(1117,230906032537662),(1118,14698602643),(1119,3481903),(1120,91276814245717717129936913),(1121,8486502191235264069775),(1122,871547570758171732196060299281),(1124,7822338331537795268742),(1125,15772401839),(1126,16980418780),(1127,3449175),(1128,40378910957826702094111176657683841050),(1129,819735405792378934),(1130,227808473537925018619830550550),(1132,2810191),(1133,1139536064883155144),(1134,1117010367546597430),(1135,2892119),(1136,3416445),(1139,12483764282),(1140,14315123807345938333762),(1142,16980418748),(1143,14899429523),(1144,14899699859),(1145,1139547611231617208),(1146,16309330098),(1148,9150422783422915862586),(1149,78624410157102),(1150,14899667098),(1151,102814740168794),(1152,999901933358727307),(1153,15975159621249294188566),(1154,1089968428347703312),(1155,132503769120943),(1156,1139547611231699122),(1158,15302295731),(1159,16175161563),(1160,3383631),(1161,1121529913046163637),(1163,1121530463808970936),(1166,16913465473),(1169,79172421288017),(1170,8191345281056150036682),(1172,8486484121853924925523),(1173,8929260079443331440723),(1174,13208413754460270542886),(1175,16712081553),(1176,1053905541636317280),(1177,8781442908838840983698),(1179,16309330130),(1180,74962293218737005958824112),(1181,228707009282110),(1182,16644964481),(1183,16711983288),(1186,136905572950073),(1187,1896078671618916402),(1188,93695994050526330485137430),(1189,2028466291749552967052931537059858),(1190,3383667),(1191,8634076146023963771018),(1192,8486484158686758821927),(1193,15200693644016407478328),(1194,1666466560019808338),(1195,102816753819802),(1196,8929305058264664907793),(1197,136905574121699),(1198,12349513907),(1200,1035927976296177703),(1201,3416435),(1202,91277847263391892178780174),(1203,9297996783845173706886),(1204,842274295455563912),(1205,828744804741546118),(1206,14429937811),(1208,15704948842),(1209,13651153631026661179442),(1210,120406926213216),(1212,9187564047074940698790),(1216,842273746773524627),(1217,13208332681418425950255),(1219,1071985919098314891),(1220,1071985919098216587),(1223,1666466560019808306),(1224,139102985822269),(1225,1139547610761887925),(1226,8633913996085943459883),(1227,2271899778577775247328590166507564),(1228,871548477895258300936769241117),(1229,104576031423286146071388186),(1230,103916399673398),(1232,102266796671039),(1233,76473708765686722736128212),(1234,11585073225236054728730),(1236,36573585135081780064796704),(1237,6863008546769201127487),(1238,122057535963271),(1239,14899601543),(1240,981886985562701887),(1241,139100771664026),(1242,120409074057386),(1243,12766097243746845032539),(1244,14899962003),(1245,14899396635),(1247,12987070831177098764368),(1248,14020088508102268911676),(1250,122055858200711),(1251,14899355783),(1252,3449191),(1255,103366643761299),(1257,6715407572583371096198),(1258,75264635363109006095352008),(1259,100949106390486919353589774),(1260,1914089222441615402),(1261,1507377),(1262,1482928),(1263,131953543463056),(1264,15200662114420969373776),(1266,131953744789648),(1268,14898389015),(1270,8966117539351138853014),(1271,9335110969269954388122),(1272,819717261098623030),(1273,8966135555399117086874),(1274,94905289007702009469853725),(1275,20771215915288153484462606280588328994),(1277,37783396492988639521259576),(1278,1474638),(1279,1035927975088218151),(1280,4612122917624525439038),(1281,8929070911221921120426),(1282,8634076146574324023500),(1283,13355929156955920621615),(1286,999917328870269063),(1287,1071982067720781999),(1289,1103514961828012178),(1290,8781713157805590683853),(1291,73148203431966121018425419),(1292,1099011914909311159),(1293,122058408681626),(1294,1139544311555596466),(1295,38689906390261073732845630),(1296,871548477747684348346489184288),(1297,12081020974),(1298,1949911),(1299,84672462856331),(1300,15975159617400802197518),(1301,113652604392412726822567977),(1302,316950432568012044583183843357),(1303,98416425255046),(1304,15200693646216236204092),(1305,38689094494807957900247062),(1308,38689094494809606832078874),(1310,122060220252295),(1311,8966135548799832473746),(1313,8781496958631842013354),(1314,114852675792886373519163437),(1315,139100771729578),(1316,8486502191235264069766),(1317,1094498968963571890),(1318,1094498968963571893),(1319,73450582456316567458594962),(1320,8929066404873044705419),(1323,73148203422957272563351750),(1324,16174776465),(1325,999917878961135687),(1326,981864992377716829),(1327,8781438389294415822982),(1328,12322848430735546228806),(1329,122060287959238),(1330,1053944573828915243),(1331,67963555842068352477073370509482319890),(1332,6937420966373282454330931436748870),(1333,499769),(1334,101166815174799),(1335,8781690634858845749382),(1336,7708226811946787237148528652976173),(1337,102816753819818),(1338,995415378779332754),(1339,916177787583101432530488442964),(1340,125358956773469),(1342,138544975421531),(1343,1630361895557636173),(1344,85221144526906),(1345,1099011915781652655),(1346,2434149150677748454006948261855266),(1348,102260823253050),(1349,100949106403997718168330257),(1352,282281160255261575416230772770),(1353,100949253964441708053258310),(1354,73450730043779953600913542),(1355,15503966383),(1356,136904499994759),(1357,5387097863744826122273),(1358,1026919680751444001),(1359,138553095626845),(1360,1080963972637270070),(1361,16175194339),(1362,1139547611231781052),(1363,8486321992267675230262),(1364,12550865077),(1365,1794195),(1366,9298212923638247186507),(1367,15200693639618629533776),(1368,15200662114420902264912),(1369,1071985919300223194),(1370,130857656164570),(1372,36573585135079581041541152),(1373,1135033558256771143),(1374,824252750187544710),(1375,71939720181063231424749703),(1377,103366375358510),(1378,103916198355125),(1379,15436513382),(1381,9150675058121249792105),(1382,1071982067720773774),(1383,16980050101),(1384,9150620988537844391975),(1385,13651108582381641228307),(1386,16644472952),(1387,122060488687755),(1388,122060488958091),(1389,93694038682141518159069203),(1391,16711983320),(1392,6774904233074746505169469876854798),(1393,8634112112688173015079),(1394,6125867125761139547940346212507662),(1395,109412398870107956040917039),(1396,12617900177),(1397,309519165923775795572653817873),(1398,122408351372412926619615298),(1399,123315045737123898500644930),(1400,2535600817310809674953263623241762),(1401,123617129618052973334986786),(1403,122057535996049),(1404,138551150198960),(1407,136905506881717),(1408,117657408552993),(1410,104575662488404121520398365),(1413,1139547611231649980),(1414,14362738774),(1415,13872496542763753201720),(1416,2072757),(1417,16711647413),(1418,316941969976580762539573641245),(1421,2028404386284037923464322595741730)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2571225 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x62046c00d017d 0xa02009c0110026 0x169c09340bf844e 0x9f4562826e824f) (w 0x4c00881a5844e 0x91e11389e48027 0x8e20eec1dd0f39 0x2ec0a0801b024e)) (q (w 0x44093c22710f6 0x289c39b42398026 0x8c10b824b0392 0x2d405d824704fa) (w 0x6a436f4023844e 0x8e401142478f8a 0x1d4a008c0110026 0x232009c0931116))) (q (q (w 0x2ec13e821703de 0x8e6128804b0f2e 0x4c11c8023024e 0x12f417740118022) (w 0x8e20a827d04da 0xbbc0c6844d02d5 0x12c444f86ee824f 0x1b8c2d780e51276)) (q (w 0x1b7436d86f30daa 0x13c0df871482d7 0x12fc19a870d122e 0x1c5c37d82d50b5e) (w 0x177a027c19f0032 0x16bc48e8789122e 0x16c027810f0806 0x218c0cf80190652)))) (q (q (q (w 0x23443e3404f8002 0x13442d781bf8962 0x1e343b985d70f96 0x13e431816b009e) (w 0x5ae25888d10ff9 0x247448b845b0aed 0x1f8402d80e502d6 0x1e4c38388010dca)) (q (w 0x218c02787bb0ef2 0x8c09381fb03de 0x4420b84150002 0x9f412d80130032) (w 0x13e140887b033e 0x1c52011c0230021 0x1c4429984a7075a 0x1fbc07285dc8473))) (q (q (w 0x15e43a48811106a 0x228c21183a7075a 0x13243f5424b8c82 0x17c1258313064e) (w 0x2c143f7424b847a 0xe9c1d683850af2 0xee212fc423063a 0x20243d887eb1636)) (q (w 0x97c193882f0f06 0x92c0c081830226 0x190445185f50b92 0x8e443c85e10c6e) (w 0x23e42534239847a 0x8f411c879d0a66 0x13440df85d68473 0x8e43c687730f96))))) (q (q (q (q (w 0x96c0fd81ef10c6 0x105c0008415047a 0xa040cf827d04de 0x8c02780130032) (w 0x1c1c072816a837f 0x200412d81ef10c6 0x4420a81270fc2 0x16b43c987790026)) (q (w 0x8c0df87fb1002 0x49a011c27d009e 0x8e0118011045a 0x13e177818d1565) (w 0x5ae2d384150282 0x49a011c0230022 0x2ec13e821703de 0x5ac0118011044e))) (q (q (w 0x63407440118022 0x1c3974023801a 0x18b2074c00d0016 0xa9440d41279016) (w 0x3a63f280e882d7 0x173a0dfc34f148d 0xfe438a42398dce 0x1c041fc87ca8497)) (q (w 0x20bc1fc871084bf 0x92e125883484cf 0x2432141c1790021 0x243448442a18b3e) (w 0xb561b88572854f 0x10e2177c32710c1 0x172c114808708c6 0x1bba043c1d1042e)))) (q (q (q (w 0x20a2189c7c70652 0x50a1a3c7a302b6 0x9ca0a1c229127e 0x254a139c00b000e) (w 0x2a243c8435790ae 0x215c2c18aae86c3 0xc9c2378697094e 0xcb419882d486f7)) (q (w 0x2ae442f86970d62 0xd9a16ac46f10ae 0x121448b82d103f6 0xd9e25c86ca85a3) (w 0x187a1c2c70b0c3d 0xee6385827d04d2 0xf0613883f90ea1 0x27121e2c06315ad))) (q (q (w 0x210418143c98196 0x41c08580450da2 0x69c13743038176 0x18d20d3c0bb04fa) (w 0x22c433581b504c6 0x3743688217116a 0x271c083810b008a 0x69e14180bb034e)) (q (w 0xd6407889370595 0x69e11381a6883f 0x16a432780bb010d 0x462028010810f) (w 0x90a202c4130d25 0x12c12242438096 0x9060258240848b 0x275a212c04b10f9)))))) (q (q (q (q (q (w 0x103c549445b8822 0x11962038b0488c7 0x18fa1e2c4150789 0x102c510446b8b5a) (w 0x11d620388c48817 0x2a12241c5071271 0x12c42944878886 0x134622289968993)) (q (w 0x1c62280c11715e1 0x45458d45058096 0xece13a83b28a13 0x28e20bdc44502f5) (w 0x12c57245118096 0x10362068ae08a57 0xb3a19ac5af0669 0x101c31442cf8096))) (q (q (w 0x104620884768a67 0xc32048c04b0121 0x135c2b9430d8812 0x11de21b85248813) (w 0x4a29ec4171125 0x12c4a440138b46 0x102e2d9840a8aa3 0x2c22b0c40f1335)) (q (w 0x111c28040b18096 0x15b62d686ce8a03 0xcd202ac50700a9 0x9d42084335880e) (w 0xeee26983ba880f 0x5a2208c275097d 0xb440a14169881e 0xca418d41438452)))) (q (q (q (w 0x1b9c54e848a85a3 0xeb435f84d510ae 0xe1439583f90c1a 0x1d3c2478ad50316) (w 0xa0412d82690362 0x50c0ff869b04fa 0x69c0bc8283010e 0x41c068810a8287)) (q (w 0x21c0a180cf12da 0x2af2043c1a70506 0xa5c17840cf8196 0x3464a7836306ea) (w 0x21e043817913c9 0x3ac39b80bb1101 0x21c1e488fd01de 0x21e11381a70506))) (q (q (w 0x50e50680290c55 0x9f4112890d037d 0x69e043826b11da 0x6d40c181290425) (w 0x42c31a85f500a6 0x12c05d80dd0bc2 0x9b40cf872311fa 0xa0c13e828104b6)) (q (w 0x21e1138087034e 0x13a20d3c4a10871 0x89456741bf82f2 0x1b7408786fc8427) (w 0x230c4348a488507 0xbc625c87f8852f 0x1baa1b1c05b0f75 0xf260ad80330352))))) (q (q (q (q (w 0x1bf2181c2270605 0xbaa207c79107de 0x1ffc3fe880110c6 0x12861348ad48917) (w 0x1f9a25fc269091d 0x110454844d3854a 0x12e457386b5110a 0x132619584c889ab)) (q (w 0x1f9a156c2ad0f4d 0x12422b9c70d01ca 0x4f609e857789ce 0x16063c783ad0f25) (w 0x16263a982691445 0x2b0a148c2910905 0x27742fc45898b12 0x16242cac1af09c2))) (q (q (w 0x20041d687de8b13 0x167641b87fa8b33 0xd4622c801d06a1 0x168e298842f0d45) (w 0x15a427c82c909e5 0xb26237883d107e 0x16f6083864501ed 0xf72264c1a90991)) (q (w 0x11841d245cb86b2 0x174e43981968b9f 0x1cac56a83ad0e65 0x1f641d687fa8bb7) (w 0x16043d045dd905a 0x17ce19389e08bbf 0x15822fcc3ed0fdd 0x3941f6848d1156)))) (q (q (q (w 0x186e07285608c1f 0x187610a818704a5 0x46c252461f8392 0x18ae193845a8c53) (w 0x14ca316c0670215 0x73c08d453387da 0x19aa12ac25704aa 0xfb4246463f81d6)) (q (w 0x5940e782588cb3 0x3ac077866c8ce7 0xa4c1b982b68ceb 0x45c28e429386ca) (w 0xd1406f4115822a 0xa4e1498a4881bf 0x14b212ac50304a9 0x14d204fc09f0142))) (q (q (w 0x140a142b78692 0xd960b182588287 0xdce054821d0aa1 0x286a264c05b0991) (w 0x3344e2450381e6 0x1a3e05e862c8a6b 0x18a2289c0c70a25 0x3c40614629823e)) (q (w 0x19dc4ae81d68187 0x3ac077865a8cef 0x1a4e4ee8a0e8d23 0xe02351c9890211) (w 0x12442b4381899e 0x1f2c2b087f08d4b 0x941d146ab9052 0x221c4e040298052))))))) (q (q (q (q (q (q (w 0x39413185048d5b 0x152a359c2df0092 0x132c46846ad8d5a 0x16a2265c0490096) (w 0x56c35946b589c2 0x9c40a586f28d67 0x6120a5c0490f96 0x9c602481330be2)) (q (w 0x17ea2f8c3070d79 0x132a2fdc3070616 0x1952265c26301ca 0xc9c25383670abe) (w 0x2bc2b046bd8092 0x2b7c4ea40af8972 0xe6620b83988d83 0x41a178c2f10ff5))) (q (q (w 0x14f405e88c3136e 0xc9c3f546c58092 0x1b1421186cf8f72 0x24ec43c86511146) (w 0x1c1a368c0490c9e 0xd541ff461b8c36 0xc2e1fd84370616 0x12c383874309f9)) (q (w 0x14c29e43558092 0x1eec2d987c887f7 0x1ccc2d98ad48dc3 0x1be605e85bc8def) (w 0x1c0e2d48513046a 0x56c1be85b30ff1 0x1c6602482350ea6 0x1c0a37cc6f90b51)))) (q (q (q (w 0xc2c2fd4703882e 0x186c3dd45fb873a 0xf9449d86510ff2 0x1cca30dc0490096) (w 0x141412d81350a9a 0x1c1c38c876501ca 0xf9435a861b0ff2 0x124200870306f2)) (q (w 0x17c40d780108e37 0xde438d85a707fe 0x24f430d45f18e06 0x17ec26145f18be2) (w 0x1024216817e8987 0xdb435889c90a4a 0x1a5c42b88bb0a5e 0x1fdc42482f30676))) (q (q (w 0xf9418583ff06aa 0xe9c2bf804b0a1e 0x24f43d487ff06f2 0x1eec3fa84c30ff6) (w 0x12420087030be2 0x24ec32886c482ff 0x1b5c02583e506ab 0x153456a436d8092)) (q (w 0xb7c282825b026a 0x1b8438a882701ca 0x1ad41b685b30e32 0x1c0c1bc840107ca) (w 0x15209ac04902fe 0x4d42d38011035e 0x1c0c1bc83ff060e 0xd742e7809e80ab))))) (q (q (q (q (w 0x2f42d485bd020e 0x12c1aa8235026b 0x15420b8049127a 0x24f4368405587ca) (w 0xffc14c85fb082e 0x100402583e50616 0x5fc3818379074e 0xd7414b405580aa)) (q (w 0x1fac36b86f9017a 0xe9c02583e5094e 0x1543dc82350fc2 0x1c0c1df84170e06) (w 0x1ba409986da80ab 0xa5e20b868e82ff 0x208a183c87f0d99 0x181424d4355864e))) (q (q (w 0xd521b6c7cb0f86 0x12418f831d05be 0xbc6178880086ab 0xdd61ba837901a5) (w 0xde640d81330f05 0x8f611e830f1001 0x28fc00280b71491 0x18bc4d5853c816f)) (q (w 0x2dc19d835d0a3e 0x1e6c1f281350872 0x16cc3b7878d0f22 0x105c02a87930f42) (w 0x15140718722816f 0x2dc02a8401055e 0x4d61368722816f 0x14f2187c19f04fe)))) (q (q (q (w 0x13e435085f504f2 0x11bc3ce8327061e 0x18bc2fd81330f3a 0xdd446583ff0ea6) (w 0x1e842d9878d0f2e 0xc2c3cc839d0f26 0x105c02480550802 0x15602a876f016e)) (q (w 0x15141ce83bf0d81 0x2dc02a8543055e 0x156200801b0802 0xa9a038c04900e1) (w 0x16cc3c940b7831a 0x15420b830284f3 0x90c301860c80ab 0xc2e0248388854f))) (q (q (w 0x109a187c0490855 0x1241e7435d8092 0xe2602483cc86eb 0x10a21cec0490795) (w 0x12421143cb8092 0xe36024838c879b 0xe2a1c7c049071d 0x1241e8438b8092)) (q (w 0xc6e024831a879f 0xc6218ec0490639 0x12418f43198092 0xf46024885e863f) (w 0x28ca200c04913f5 0x12442e44098092 0x109e02485e08847 0x24ea214c0491175)))))) (q (q (q (q (q (w 0x12443c442b8092 0x141602485a48987 0x14422a1c04914cd 0x12453445118092) (w 0x24602480908b4b 0x29822e7c0491111 0x12444845e18092 0xf5e02483d68be3)) (q (w 0x218200cc0490031 0x12427e45fb8092 0x180e024865489fb 0x287a30dc04910cd) (w 0x12420146558092 0x1a3e02486968807 0x1d4a34bc0490d95 0x12417546a18092))) (q (q (w 0x18d6024863485d7 0x26a2362c04915d5 0x12424a46cb8092 0x4e60248138892b) (w 0x2c522b6c0490ad9 0x12436c46cd8092 0xece02483b28da3 0x1502208c0490821)) (q (w 0x12416745418092 0x12c602484b0859f 0x21a16ac04905a9 0x1241b340878092) (w 0xdee024837a86cf 0xb42245c0490915 0x1244cc42d18092 0x162602485888db3)))) (q (q (q (w 0x28b21abc04906ad 0x12415646e18092 0x11fe024847e855b 0x130a024c04905dd) (w 0xabc41942ef8c82 0x1c0e2da85af1056 0x283a38dc6490719 0x10343eb4729845e)) (q (w 0x940a1440d85be 0x279403d85c68287 0xefc05e853d01b2 0xbfc27b407b8466) (w 0xcb432e86950796 0xdac047861681b3 0x194031863c811f 0x130c45183cc85ff))) (q (q (w 0x18f239bc5b3075a 0x21ea3a1c0b90166 0x20c203ec1b100fa 0x2042e383210e6e) (w 0x12c25387c68103 0x13141d583928e93 0x163c2c687490ac6 0x9b42848833041e)) (q (w 0x203412d8635059e 0x109c2ff81df0f66 0x12c2da86a50d7e 0x123c038833d111a) (w 0x2040d687690b6a 0x1e7c025807d1056 0x374077804107da 0x1f6c1e281090fda))))) (q (q (q (q (w 0x2f43a180630f0a 0x1c4c08786ef0176 0x8b424740818152 0xcf6040810683bf) (w 0x35c41583a7094d 0x12c1f681df10f6 0x254076879f0fda 0x1bbc17f87c701d6)) (q (w 0xcf40858713021e 0x24c3cf40818102 0x2043fe42ff8096 0xcf60ad85108103) (w 0xe4e2d987031061 0x9622b1c1730b81 0x85c377c1cf0132 0x2744a74703839e))) (q (q (w 0x4ec0e78118813b 0x15520e7c219042e 0x1c210cc45b11b2 0x7d42cd4749868a) (w 0x1e722cdc5530af2 0x8c42be474d8382 0x1d4632085608463 0x5c60bb81710489)) (q (w 0x16da0bbc2cd0ae9 0xecc3b740398072 0xe22166c52b0f32 0xd141c74753868a) (w 0x1d9e2e285048eb3 0xe3a265c3ef0995 0x103418d47698c92 0x17b62f6842a881b)))) (q (q (q (w 0x1dd60fd81ef0a51 0x494134861f04f5 0x6bc26d8a428c3f 0x23d3c4dd02ca) (w 0x6c458640bf817e 0x640d680be8f5f 0x1e3c0258001010e 0x1f640d587df0b5a)) (q (w 0x1cac0a087cf0f5e 0x6ae4ec8504817f 0xd7205fc0bf1601 0x7d41bf478f87d6) (w 0x11f6117847c86ff 0x14123d7c2690e55 0x1a9451847b58d0a 0x65a3e9c4b90b5a))) (q (q (w 0x94a013c199004e 0x9f20cbc1cd04d2 0x1232000c0010f5e 0x28c0ed47af87d6) (w 0xcce19983ca83b7 0x6000822d0e55 0xdd23eac327061d 0x19643e747dd87da)) (q (w 0x2fc20a87b70f9a 0x1f3e2a9886a8cb3 0x1f7e0d784e1004d 0xc6c40ac6370985) (w 0x6ae16f81aa9033 0x137455181550911 0x8b44834489839a 0x12c049876e9073)))))))) (q (q (q (q (q (q (q (w 0x6141e481dc907b 0xeac31043c98306 0x2054041483f8752 0x16bc1fc84028107) (w 0x1f7607287dc9083 0x130a422c1450339 0x1a9238dc2a50e36 0x1ac51e48478096)) (q (w 0x1a5e29886969097 0x12ba429c269024d 0x4ec12a44af89ca 0x95609d869110a6) (w 0x95410d880b0391 0x196c348836484ab 0x31612a80c50196 0x202c06281c70d75))) (q (q (w 0x33a062c2550dde 0x31612a80c502c6 0x109a065c7b5093d 0x70428840cf9206) (w 0xd96112861e84ab 0x43224fc0110101 0xc9c2b645118022 0x1f0406f87b68c3f)) (q (w 0x1aee3dc87c70f86 0xe2a377c9310fed 0x10a446783d10ba2 0x1d6615287588ba3) (w 0xe2a3dac4df12f1 0x1fea38dc71b1256 0x24fa16bc2d71246 0x23b4486422b8456)))) (q (q (q (w 0x136a3dbc1c704d6 0x169c00881af0a0e 0x25c425c85a289b7 0xa8409e84a51006) (w 0x24343a7848f031a 0x74406281b50b4e 0x92426d8011038e 0x1edc48e827d04b6)) (q (w 0x4f60b284ae818b 0x722062c2270189 0x3142ae82290b3e 0x441b2808c818b) (w 0x8a42ae859f038f 0x202c07e83668393 0x19cc0c3829112e2 0x4a42d380990e06))) (q (q (w 0x286424788170316 0x204c092844f0892 0x3bc12c40fd9006 0xfe407e811902c6) (w 0x85c10a825b0e16 0x113425188170cae 0x21c3b0886f089e 0x9ea07ec8130b66)) (q (w 0x21c3b080fd0c3a 0x71c40987f50b66 0x141a043c1c9018a 0x21a062c5a7035e) (w 0x18ec02a4087844e 0x89c04640fd8b4e 0xc208cc8ed0426 0x61e369852507a6))))) (q (q (q (q (w 0x169c50782770119 0x1c8c02584a68317 0x23341f280c51016 0x104c2ed826d0316) (w 0x9b40c584bd0f7e 0x692062c0870232 0x6b41404119810e 0x31606281188317)) (q (w 0x4660bc858905a5 0x2474265804b0915 0x21bc20a87e10232 0x7bc0fd88010e0e) (w 0x8943c9825b04da 0x89413e80870e66 0xb4c06240878e66 0xa0413e81fb0d72))) (q (q (w 0x5e409282250b12 0x8ac0464119810e 0x21c06281190452 0x1acc38340878022) (w 0x1f843fc88010f76 0x9e2046c8630f26 0x4a062c37d0e32 0x86a08cc0110606)) (q (w 0x297c09d819d049e 0x12b4025878d01d6 0x255c4fe413b8232 0x12b408c813b039e) (w 0x2d209dc04b0f1a 0x4ec035872704a2 0x12b408c804b0f1a 0x64c4c08726816b)))) (q (q (q (w 0x2d42d3810b00d6 0x12b408c804b0f1a 0xc47d81f0816b 0x1e3408c8179016a) (w 0x2d625680bb0096 0xc0a05dc55301c5 0x1ac0844087810e 0x64e1d6835c8277)) (q (w 0x1a320d2c33b1409 0x71e55589c7078a 0x172a0e4c0ef0c7d 0x105c28941cf8826) (w 0x7c62a2852483a3 0x1222109c41506b5 0x3f40c3421589c2 0x61e2d786d881fb))) (q (q (w 0x140a10bc3fd0aad 0x9d443a421b882a 0x89e20b8658844b 0x1e3a114c5b50665) (w 0x16d43ea422b8b5e 0x93e35780b48493 0xeea06cc5b501b1 0x16bc23f427785d2)) (q (w 0x9ee2d385bc84f3 0x1b82150c5ad06cd 0xa2404742d38b5e 0xa2614482b6811f) (w 0x1af215bc5b506f5 0x16ac16443038b66 0x59427281988593 0x9c613a82708333)))))) (q (q (q (q (q (w 0x1a5a199c4dd0701 0x16d4024435b8b56 0x2be2d680ae8093 0x47a1b2c22d000d) (w 0xb2c1d280ed0566 0xd9e1ac8413083e 0x1f321bdc2611489 0xdf6206831d09a6)) (q (w 0x13a0a4c26d0291 0x20dc460404f8b4e 0x132c38343818dca 0xc9c25c85f08777) (w 0x1e4c1dd87e087a7 0x6bc14043bb9002 0x17ec1e083d087fb 0xc161a783048783))) (q (q (w 0x6aa206caad0fe1 0x1f843dd87f905e2 0xb7c40c41ab847a 0xc161828332883f) (w 0x248a23fc0491059 0x1f2a1c8c31b0722 0xc2a244c7b907d6 0x5ac3e2430b854a)) (q (w 0x122e043800082d7 0x1e72251caff116d 0x8408544ad864e 0x47c29644af8172) (w 0xe7c1ef8a2f0132 0x73c1ac802d05da 0xa1c1eb402d882e 0xbde18c82ed85ee)))) (q (q (q (w 0x2692174c2e910a1 0x10421ebc4fd0c16 0x1582208c05b0352 0xb7c18d42ef85de) (w 0xa94217886c89a7 0x13f60ad82ce89b7 0x22b44d2899107b5 0x37c40d43db92c6)) (q (w 0x1f6441587eb1046 0xd461a884568a07 0x11fe3e4847f0ffd 0x2a52283c67900a9) (w 0x2aa2289c005082e 0x1741384525845e 0x2ac56d405d82b2 0xbd417e84988aa7))) (q (q (w 0xcbc16084d085eb 0x2b7c0fa80b685fb 0x27a0facb0b11e6 0x10bc3cc432f886e) (w 0x2a9c3c045578f36 0x167e1d685fa8b13 0x9e2d380270021 0xb0a2d1c15b0449)) (q (w 0x9c421484971392 0x125e1528815063e 0x16ae20983591419 0xcca2d6c87f0add) (w 0xcce26e84cf142a 0x1a7c01e82a90c2d 0xbd415d834b0682 0x147c2178561063e))))) (q (q (q (q (w 0x1a1445282df09a6 0xaa626186410a0a 0xb3a15dc2690c01 0x1cda17ac6350a12) (w 0x1d9c27c434187d6 0x203404b87d08697 0x25e22384410fc6 0x10e2d985af0085)) (q (w 0x111e1f883af094d 0x21c02580930df9 0x16ce0438092899f 0x2bbc3a58a7115e5) (w 0x87c19384a7088e 0x159c23c86bf0d2a 0xd6a2dec6a50d62 0x1a9432e83cd09da))) (q (q (w 0xee413086fc8b97 0x13b42c581e70b82 0x53c10e86f50e12 0x13dc0f385628773) (w 0x78433e44ed8b16 0x13b425c84c70e96 0x11e45778aed0772 0x1c243478567029e)) (q (w 0xfc429886ff0dea 0x1a9435f86b10d2a 0x7862d884290d4e 0xee60438af30df5) (w 0x2bbc51584ed098e 0x1afc0f083b10832 0x1c2435286950d62 0x14c42d886ff0dea)))) (q (q (q (w 0x1bf413083b883c3 0x1c521dcc6f50e12 0x22c1a644ed8802 0x78c37d8973041a) (w 0x15b40b985c1010e 0x1a9c53b84310fa6 0x11ec21384290bfe 0x1a9435885690b2e)) (q (w 0x2bb4474866f0c72 0xeb41d8841915de 0xfc41fa81e109da 0x1bfc37a870914fa) (w 0x1c54298857f0b62 0x78c33e408b8e0e 0x15a42cb847b0e96 0x78626385310b62))) (q (q (w 0x79c1dc823504c9 0x1884039861103c2 0xd6c35384c7098a 0x1bd4384842905d6) (w 0x14c415085b10dfe 0xebc1d886a50d62 0x22c38387150b62 0x1a942e5864683c3)) (q (w 0x16c4383808b03c2 0x42a045c7150a62 0x6343da41e1882e 0x16c37541e384e6) (w 0xa5c16b41e78f86 0x99657f800a841b 0x4242f2806b1169 0xa5e46f855484e7))))))) (q (q (q (q (q (q (w 0x321a6c62f1079 0x11dc2968a3f03e6 0x7ce2728ab5086e 0x59c0c884ff0205) (w 0xe2416c80dd096a 0xf1c0f9833b073a 0x40a0c8c43709ca 0xe2603580b90cc6)) (q (w 0x3da1dcca6d0205 0xfc621b832f130e 0xe541c582650bbd 0xfc41dc80a909fe) (w 0x7cc329833b119e 0x9441c48a6f0322 0x10dc1c180870096 0x24c27283c7156a))) (q (q (w 0x6461f58119010e 0x18340d685c70f41 0x43c07c88e10dba 0x1a1c29988d50c86) (w 0xfac1a281190b42 0x10b415a41f38096 0xee408381030a3a 0x29432e80dd129a)) (q (w 0x62c36e810f06ba 0x16840f980a9040a 0xd1412883830232 0x12c1f580870ede) (w 0x9f430a88b6814b 0x94405283a70bbe 0xe0c2bf804b0f3e 0x29604381910126)))) (q (q (q (w 0x12c05280930f31 0x148c3cc40a5810e 0x29400084170b66 0x29626780870096) (w 0x22d20c5c4171479 0x26ac0c5884502ce 0x64627280870096 0x5a20f0c0c703c1)) (q (w 0x173c18e82a31376 0xf2c32e89111152 0x1c841f585a1021e 0x2d4194804b0f2a) (w 0x1b74289879f0dfa 0x31c0f0805300ce 0x46402584170322 0xe3a0b4c0a508a2))) (q (q (w 0xeac46786c3015a 0x116c10c86330752 0xd1405a82a5049e 0xe744df86c28323) (w 0x18c448886510cba 0xa5c4df41e187d6 0xc6416d86c3107e 0xd1405a82a503c2)) (q (w 0x155446f83cc83c3 0x15c2df81e10756 0x1684194819100b2 0x1a4a02bc3eb016a) (w 0x15c36e8059835a 0x1c84052811909ca 0x1dbc3cb878b0f2a 0x21c0b480010096))))) (q (q (q (q (w 0x5140cd4191810a 0x1404381ad00ce 0x24442a1867083c3 0x1b24290865d0866) (w 0x2d415285a1079a 0xe9c25185de83e7 0x1b74194825103e6 0x2140c8879f03c2)) (q (w 0x46427284930afe 0x1e2c390845107d6 0x5a4000804b0ede 0x64605a80a5010e) (w 0xe2406d80350af9 0x9f456681f903f6 0xd63cb83a70bbe 0x1484055805703e5))) (q (q (w 0x1bc1948251006a 0x139424985a1078e 0x1e2c3ca872107d6 0x4152804b0ede) (w 0x26ac05a80a502d2 0xd608c80870322 0x1b740d689dd0e45 0xd608c804b006a)) (q (w 0x2b3425281970875 0x5942728199035e 0x21c049803480af 0xd42d98792806b) (w 0x1b1c36e40358096 0x9f40cf81ad04b6 0xff43ce840f0502 0x46405a83c704a2)))) (q (q (q (w 0xd602580350f36 0xd2037c29f14c5 0x1eea052c0870126 0x283a05ac7f905de) (w 0x45c24d40db845a 0x2423441138226 0x13942524169810e 0x1ac0ce419182ca)) (q (w 0x3bc08f413f827e 0x12fc4e78257027e 0x64421d816509ca 0x66604382fe827f) (w 0x61a0f6c1ed04f9 0x11c0b44187875a 0x5a608381090e86 0x42c01081df12d1))) (q (q (w 0x5a4077863d0e86 0x1ff20b4c01111e2 0x29ac20441f38726 0x6040c1850905ea) (w 0x83a102c4270bea 0xa0412d821d05ea 0x17fc102819f04fe 0x77c43d4205884e)) (q (w 0x83e19383131056 0x127c10786cd0e25 0x1fb40f987fd0f8e 0x123a0b4c1690f3e) (w 0x77e0ef827d04da 0x100c0ef85d51065 0xe4c0b484150102 0x277424741698332)))))) (q (q (q (q (q (w 0x1ff410781688433 0xeb41c641698f8e 0x94126420f854a 0x26404e424f8056) (w 0xc9c420409d8c7a 0x7ce0f982ce84cb 0x7ce0f982630e25 0x77e0f981df1065)) (q (w 0x25620f9cacb09f1 0xa5e0b48905035e 0xa8e0cc85470805 0xca41c984150fda) (w 0x1c4a15ac7fd0f8e 0xad615a87fd021e 0xad40b489050431 0x2041c982a2856b))) (q (q (w 0x5440ca42a3856a 0x1e7c31e81df005e 0x3740b4821301e2 0xb64029885b07c2) (w 0x229414f883b063a 0x66420183e50a0a 0x1fb415a80810726 0x114c1ec402f8546)) (q (w 0x65625d85e114fe 0x20343d982bd00c1 0x3c404e406186de 0x20ec16c83e1019a) (w 0x1f6c01783a300c2 0x15741f285fb074e 0x139c40e87c7032a 0x5a415187ed0b52)))) (q (q (q (w 0xad40408403104a 0x1a5428288a50d0a 0xbe0cc83930d4a 0xbc1c18a17058d) (w 0x139c40e82e70f8e 0x141445281690b52 0x100c1f285fb074e 0xe4c15a80810332)) (q (w 0xbe15187ed09d6 0xb641ee83531345 0x18625b82b5101e 0xf64030806f1075) (w 0x229435286951596 0x100c1f283a70a0a 0xeb43ed82a30fda 0xe4c0cc85fb1062))) (q (q (w 0x5a454b82b50102 0xbe3e382b5005e 0xbc41988410e25 0xbe15a80810332) (w 0x170423985231039 0x1e143cf8161036e 0x161c2638087027e 0x5e4406874509ee)) (q (w 0x1a9434a82b502d2 0x13ac0cc842b115a 0x5a2030c8330926 0xbe01782b51196) (w 0x5a427082b50b51 0xc22017c02f1056 0x2a5c0f9406f890a 0x1a540b481af1056))))) (q (q (q (q (w 0xad41c981990d4a 0x209204ec02f033e 0x17a441980610a96 0x12dc47486211326) (w 0x13e427b80d9058a 0x1ecc0d7882b091e 0x1a9434a8169101a 0x17ec201836f07ca)) (q (w 0xad404083930332 0xbe04e802f033e 0x1ff401782970431 0x6f41a1851c805f) (w 0x1a2434585b70c32 0x53427784cd02f6 0xafc01d801702ea 0x17d42ec81850da2))) (q (q (w 0x258c2828865084e 0x10bc06582f90856 0x3ec07c860c8077 0x20613182ea80c3) (w 0xba04ec81508c5 0x7dc04440d99496 0x3ee135827f035e 0x1b943fd84110f75)) (q (w 0xb5c3ae87f70ef2 0xcc2da8a64827f 0xce35080c5055e 0x10e3fc85b50085) (w 0xcc3c985af068d 0xce021815b02f2 0x10e39985af0e9d 0x222062c2af0a4a)))) (q (q (q (w 0x2474135827d14e6 0x57450140c5818a 0x8f449e826b0f9e 0x5440438033018a) (w 0x1fdc2d788208067 0x5861348042818b 0x21c3bc85af0f11 0x2474589804282d3)) (q (w 0xabc0f686f682f7 0x61611e817b82f6 0x280c509800902d9 0x574043886b0f9e) (w 0x2458981d88013 0x5e4043893d02ba 0x1e8a004c18502f6 0x7c20aec7930b5e))) (q (q (w 0x14fc0ec80a3031a 0x21c49e823d04d6 0xabc37b416d83de 0x7bc0b6804303de) (w 0x21343ab40098012 0x181c45f88a7044a 0x4cc0e082410c12 0x10c0aa802e82db)) (q (w 0x10e40b0815d02da 0x5a4004803308a2 0xdfc021400984b6 0x247400480c5090a) (w 0x24589891c8013 0x14b401740098086 0x9f411686f68067 0x1bda062c2af0087))))))))) (q (q (q (q (q (q (q (q (w 0x31615780c504da 0x145401940098012 0x24f20aac33b085a 0x16d4399415d8012) (w 0xd8c3724161824e 0x8f405d816082d3 0x1f12004c00902ba 0x2da05dc6ed00b6)) (q (w 0x38a05bc02f11ea 0x98c1eb40e38a9a 0xf941ed415d81ca 0x5ee117816082db) (w 0x240bc80110c9d 0x61613b89ee8013 0x8f413e826d02c1 0x24f2004c00902f6))) (q (q (w 0x24062c91d018a 0x65615787ce8013 0x10c157817b04f9 0x5ee1db873a8087) (w 0x10c13685c70ded 0x6640d781608333 0x9b42d080090032 0x171c06240438086)) (q (w 0x3140d7823c818b 0x10c2d080090032 0x10e19584108013 0x24413841f0fdd) (w 0x5862508256818b 0x5820ccc415129d 0x1ac33a41b782ca 0xca43ff41b7836e)))) (q (q (q (w 0x6f439f80c4837b 0x19c3e4866d0de2 0x6dc029806b00d2 0x144c01740c58b66) (w 0xd601a87a2836f 0x171a0dec04b1362 0x241a541d9835a 0x7b64a5831a83bf)) (q (w 0x9540e0817d019d 0x27fa067c00904ea 0x15b20bec17f00b6 0x2a428841ef85ae) (w 0x1de41fc84a683e7 0x1dcc3c186fb0f12 0xd2c1d3851683ef 0x241fc8327094e))) (q (q (w 0x1bf43ce87930427 0x21c009878d0f46 0x84c3bc421982f2 0x1dcc3c186fb0f12) (w 0x3740548219019e 0x14c0cf81090216 0x9a413681fb005e 0x4c0d8822f04fa)) (q (w 0x5e40088179010e 0x54c29b82fc819f 0x16341e5858f0b46 0x1e343e0810f05a6) (w 0x1c0436f825f0f96 0x1afc32e87a50ee6 0x2421385f50d4a 0x84406e81f282a7))))) (q (q (q (q (w 0x1b6c36e81c10962 0x229c0b4815300b6 0x245c0be84290da2 0x149413e825b03f6) (w 0x6cc27582af0026 0x21c0bc822f019e 0x240178053033e 0x33e1ac802e8027)) (q (w 0xba0a9c1cd005d 0x153401741698a92 0x7ce293802e839b 0xba109c529005d) (w 0x21fc0174219886e 0x8f62878434844b 0xd7212ac009061d 0x151401742578012))) (q (q (w 0xa5e004856684ef 0x13da151c35f005d 0x2427942b58012 0xafe004858e857b) (w 0xf32162c00909e9 0x75401742cf8012 0xb6e00484f883ab 0xf42177c50f0875)) (q (w 0x27cc01742f58012 0xbf62dc802e85f3 0x295a17fc0090811 0x2435243098a1e) (w 0xc4e0048422861f 0x10a218cc009084d 0x24215431b8012 0xd1e00484c28687)))) (q (q (q (w 0x147a1a5c0090a09 0x2404843598012 0xd763a3802e8123 0x29a018c031005d) (w 0x143c0e540a78012 0xd7e527802e8397 0x17ea1c5ca4d005d 0x244c01743938012)) (q (w 0xee62878468873b 0x186a1e5c50f14a1 0x22e401743cd8012 0xf5e004865487a3) (w 0xba1eec667005d 0x2a0c01743e19212 0xfd62ad802e87e3 0xba202c405005d))) (q (q (w 0x2420144098bce 0x3fe28780fe8807 0xba207caa5005d 0x2431a4411943a) (w 0xb2e165802e8833 0x4e220fc0090929 0x38401741398012 0xdde1bb802e81c3)) (q (w 0x1b42211c0090d99 0x2426b44278012 0xece00483b28853 0x1502215c0090a35) (w 0x24186442d8012 0x101e0048406861b 0x12c20e1c1c3005d 0x41401744358012)))))) (q (q (q (q (q (w 0xb5600482d4820b 0x164a1abc00906ad 0x143c10b44378012 0x50e2878142842f) (w 0xba149c50f0525 0x154017409f813e 0x9c6004827080ab 0x1c20e7c1cf005d)) (q (w 0x74401740718012 0xbc00484ca83a3 0xc1e183802e8877 0x342229c0090e91) (w 0x8c01740d18a1e 0x11a62878a028047 0xba166c0090599 0x2bfc01741f183e2))) (q (q (w 0x11de23e802e88e7 0xba065c0090195 0x1dd40174215842a 0x11f6004884688f7) (w 0x64a041c0090105 0x242e841938012 0x24287871a891f 0x3f607e802e892b)) (q (w 0xba24fc50f0d75 0xeec017436786ce 0x241e043bb8012 0x128600485ec8783) (w 0xdea251c8f5005d 0x143c281437b8012 0xb6016802e8963 0xba25ac507005d)))) (q (q (q (w 0x2419e41498292 0x176004805c867b 0xba15dc2bb005d 0x2427e4197832e) (w 0xcbe197802e897f 0xaa205ac0090169 0x2424b42a98012 0x25e2878096892f)) (q (w 0xba261c50f0ad5 0x16b401741f583ea 0x13364f6802e8997 0x812267c0090b79) (w 0x143c0ed42058012 0x135e2d5802e83b7 0xea273c0090b3d 0x2404e403b8012))) (q (q (w 0xbe071802e8013 0xeea009c50f0025 0x194445687930122 0x1f84052834311c2) (w 0x1ac0c5409d9002 0x13b62fc87fe81c7 0x642277c42f0d3d 0x47408f81af148e)) (q (w 0x139407580ef1266 0x1d7c0c644f382ca 0x1e9a27ac16509e6 0x13d409e8191089a) (w 0x38c0b284f31366 0xf461e8871e827b 0x2941f78751068d 0x21c08d8468814b))))) (q (q (q (q (w 0x294458812304d6 0x1a3447f81c901ba 0x38c0778727027a 0x2ba135c89b01d6) (w 0x7cc458852f07de 0x1a4434e811d148e 0x1a34393826b0d6a 0x3bc0e488ff023e)) (q (w 0x4f444d80dd01d6 0x2002057c0e3082e 0x1f2c20686f305a2 0x98c20f8244827b) (w 0x100a122c0e507de 0x59c422426b8652 0x59e272800300d2 0xb463f083ad0fdd))) (q (q (w 0xd602580350f21 0x107e3ff84650e29 0x1dba279c46f0bb1 0x13de3cd87990bd6) (w 0x13e63c9836105e9 0x1e743c980490f19 0x13fe0e0833c89fb 0x1b6c0d8869b0501)) (q (w 0xbd4253810f0f06 0xe9c1f2883d0ef2 0x114a281c7730df6 0xe9c17a450581ca) (w 0x1243b94507907a 0x1e0c10b88508a13 0xfb43c487770a12 0xe9c3be850707f2)))) (q (q (q (w 0x141e1df883d0df6 0x105c29a88711129 0x1bec283810f0db6 0x1243c145078ef2) (w 0x2061fc80808a1f 0x1a6c4f8887b0f05 0x95c167810f0db6 0x10744ed82b484af)) (q (w 0x72c25b869b0a12 0xfb43bb82170f06 0x2043c4850304ae 0x1e1c23e865d0d2a) (w 0x1dbc3bc8851077e 0x1bec1d3877d0a0e 0x20f42844257907a 0x2a5c00c43bf874e))) (q (q (w 0x127424c89950b12 0xb6625b878105b2 0x1a1416c89250985 0x95c41e801b0696) (w 0xcdc3b582af0396 0x95c1df8783055e 0x1bec1f6877707ca 0xb6600d876e8397)) (q (w 0xcde55583c511a5 0x43c3b586db138e 0xfb43bb81cb077f 0xefc17a41cb8df6) (w 0x72c41e86fb074e 0x141416c43bf878e 0x1bec0e583bf0eee 0x1de412b8001107a))))))) (q (q (q (q (q (q (w 0x171c0d881f68397 0x1de4169810f0db6 0x72c3c486fb074e 0x86c3bb41f7907a) (w 0xbac229876f04b6 0xb4c1fc808100c2 0xc3c35f86fb074e 0x441e81cb0f12)) (q (w 0x1de40fb878704ae 0x1a1c467831a80c3 0x9f413687628397 0x1d6c36d41f78d36) (w 0x169c02c80108437 0x1dbc048843a80b3 0x1afc34d827d133a 0x17241a38641061e))) (q (q (w 0x20f40fb87890632 0x95e32e82ce83ef 0xcdc3bb81f70df5 0x86c3be8059138e) (w 0x19446941f78df6 0x6d4109421b80c6 0xb4e25b850c8427 0x152a07ec21901f9)) (q (w 0xfac20142d98346 0x1e4c1b08402866f 0x127602d83b2877f 0x1fda261c0dd0869) (w 0x160427c45038b46 0x107c3f744f98f42 0x139c2768714883f 0x8b400545078806)))) (q (q (q (w 0x144603a84248a13 0x14d41e288bd1165 0x9b43994513882e 0x43c1c2451584fa) (w 0x9f413685178472 0x8b428b451b8476 0x147e11d851b8a36 0x36404f809b0595)) (q (w 0x1df4486409f86be 0x10e2165c0d90716 0x1df41d282b305d2 0x73c16580cf082e) (w 0x234a060c0c1080a 0xf7c02680c101da 0x1360678417039e 0x9e4121852f0425))) (q (q (w 0x1e240fb876f04c6 0x1bec25a80dd01e6 0xf9406788db0786 0x1de412486690b92) (w 0xe9c3b9877d009a 0x3063c183bd03ee 0x3041658aa30c75 0x26407888d28183)) (q (w 0x118421c84ab096a 0x10141ae84cd0c76 0x105c165804d0182 0xcfc1b883d6809b) (w 0x90445683428183 0x4042d3819d02a2 0x27438340cf8382 0xa5422581fc813b))))) (q (q (q (q (w 0xd604980348203 0x3a44b8834506b1 0x13e0a089fd009e 0x1dcc3e5815d0f19) (w 0x6761a283590e02 0x1c14371810f04d5 0x1e6a0e7c5d70fc2 0x20a4387878102ba)) (q (w 0x1640e78345033a 0x13c2d3823d0202 0x21c000803510c6 0x36a080c415082e) (w 0x2ad400883fd035e 0x99206dc4150b4e 0x1bf43c6879d0506 0xe9c104415d8f46))) (q (q (w 0x704253808b0942 0x1bec38087110e2e 0x22e04383450a0a 0x1c14371810f04c9) (w 0x22c3f585d70fe2 0x16406d809d02ba 0x218c0278101156a 0xd420b80010b4e)) (q (w 0x1de201ac415010e 0x22e0fb87730a1e 0x3a43918a790a09 0x12f458880db870a) (w 0x21c00084150203 0x67620b80350036 0x12c128813504f9 0xd400d819d026b)))) (q (q (q (w 0x1d5c2fe8240806b 0x3bc1e5419d8382 0x826033810283fb 0xfb454f83db0df5) (w 0xd0c22983e51512 0x8de11b87fe8427 0x62121c0ef0bc9 0x2aac13941198232)) (q (w 0x3b407888b484a3 0x9f40fd88b684d7 0x114c2c284a084f3 0xace0e08345086a) (w 0xb2e4e088e10685 0x1c2a174c48d0f7d 0x6d4251435d87f2 0x128c0f4845486bf))) (q (q (w 0x2bdc28f41e9824a 0xf94270880b091a 0xa6414d83ff082a 0x202c1808ac686e3) (w 0x201c32785230966 0x1efc1b880190272 0x9040a884150b52 0xffc2e488a501ba)) (q (w 0xc641a584190cba 0x23340e0847d04b6 0xa6422481e911da 0x1e5c3be844d0536) (w 0x1cac04380891342 0x19842534301824a 0x148c259880b07aa 0x6409c88070c9e)))))) (q (q (q (q (q (w 0x5442d487bf06e2 0x19742e480dd0482 0x112423e8319086a 0x7044d0844d052a) (w 0x1e5c043877d03d2 0xf9412d81250112 0x233447683ff0826 0x22618082990536)) (q (w 0x170a120c233127d 0x23c4464830181de 0xa6c14c8295138e 0x89c027803086e3) (w 0x11243858371082e 0xfac1e3829b089e 0x197409280890e9e 0x19741744031861e))) (q (q (w 0xc428b4227861e 0x2243a783eb044e 0x2bcc1644031824a 0x131c00c8ac70c42) (w 0xd6c4658523098a 0x1ab42048413100e 0x10842ed83af0762 0x1cd421f844f0892)) (q (w 0x1d3c043877d0f56 0xa6e40981250112 0x1a5414d84a70f7d 0x272418786bf0d62) (w 0xd7401887e50636 0x494044874f0482 0xc41ae82268063 0x202c09280890e9e)))) (q (q (q (w 0xdec4fb40318b66 0x3fc181888508f2 0x1eac39a843f1026 0x268430f814d0d7e) (w 0x11f434a87bf07b2 0x21c01881e90f2e 0x494044874f0972 0x1002113c2411016)) (q (w 0x1eac39a843f099e 0x4944d0874f0efa 0x22412080ff1026 0x1efc043803103d2) (w 0x17bc1ec429b9016 0x1eac39a821f0aca 0x26843a784470efa 0x1a543588a2b024a))) (q (q (w 0x22407f879708fa 0xc9c043803103d2 0xa6c1d8880b0f7e 0x119a14dc2411026) (w 0x1d5c401812909c6 0x1ac42ff829b161e 0x204c07f847d0632 0x7a411388070482)) (q (w 0x202c01887971342 0x1df42258449024a 0xc5c018c089010e 0x10bc19d83d681ff) (w 0x10041d385db01a6 0x2243a782950a62 0x2b1c26e88070b4e 0x49401880ff09be))))) (q (q (q (q (w 0xd7c10540898aba 0x4cc18c85ff0112 0x1df409284df158e 0x3fc2708019010e) (w 0x67c1d940898062 0x1b9c19c805b0a1a 0x11342258299052a 0x137c56380870efa)) (q (w 0x3fc2708761024a 0x87404441258062 0x9d4120887b1026 0xc407f84e10ec2) (w 0x1efc09280870efa 0x87412d819c8063 0xc601887f48113 0x20d207fc769068d))) (q (q (w 0x7044a341258b32 0x184c45a842f0636 0x107c3d0419d8d1a 0x1bec1f6822883d3) (w 0x1de43c186db0eee 0x89e0e089728417 0x109c18c817d1451 0x8a6018829c82fb)) (q (w 0x2a006c0310019 0xc4003400b8062 0x90601883b6800f 0x283a13ac0311531) (w 0xc456642958062 0xa6e018834e8533 0x8a082c0310209 0xc439440238062)))) (q (q (q (w 0xb260188366853b 0xc12174c03106c9 0xc40f143038062 0x15e018805683c7) (w 0x1620bdc03102f5 0xc428440598062 0x27e018809e860b 0x602018c03101b5)) (q (w 0x56c18c85f506c6 0x6bc0d880190dca 0x1e4c02587f9033e 0x137c00885a88033) (w 0x96c06e84be81b7 0x6600c82228303 0x21c157806f0289 0x22cc555876480df))) (q (q (w 0x1a403580670722 0x1fe41a3863700a6 0xc5e3dd87930096 0xc5c0cd86810205) (w 0x12c18d88a70ef2 0x1044400419b8f26 0x26436285510cee 0x10f408587bb0152)) (q (w 0x12c04387790b4e 0x1b143dd43398f26 0x4a43ab802f1002 0x1b943998339109e) (w 0xc6c0cf81ad114e 0x6402587fb0446 0x21c3bc87f90f26 0x1f8443180b48447)))))))) (q (q (q (q (q (q (q (w 0x21c04980fb01e6 0xc5c3fd433981ba 0xce400c8223062f 0xc5e00c83168447) (w 0x18dc1c8873f0ec9 0x24c2ca83470ff6 0x1ac03388b3062e 0x21c3fc805300d2)) (q (w 0xf8c0d543178f76 0x24c07d859505fe 0x20020d5c0870ef2 0xa6401786e50d8a) (w 0x66c0e0819f035a 0x6402587fb05fe 0x105405481ab0f26 0xc5c08481030b4e))) (q (q (w 0x1de43fc82230f76 0x87428a419b810e 0x6b40f741ab8336 0x24c3c941ef833e) (w 0x7bc14042238096 0x20042ca87fb0446 0x1fe40cd821d0356 0x2b41c6419b810e)) (q (w 0x1c41ba82e10622 0x1904324841d064a 0x7b418e41ab868e 0xe9c1f281f483db) (w 0x36e0bc80da83df 0x36e06d85950ea9 0xab2111c8650695 0x14c29e8011072e)))) (q (q (q (w 0x192431b8287063e 0x1d54099845d0cf6 0x36c3d682850516 0x1ea206dc5950f4a) (w 0xa1c14286371076 0x36e3d280db0f62 0x12c3c581ff0125 0x30a06dc0db068e)) (q (w 0x21c3b840c3882a 0x6c40040db81b6 0x72c297894483ff 0xe82142c4a105fe) (w 0x115c28e829f0676 0x9360a2824c850f 0x13940b2875f0531 0x5ee0bd80068517))) (q (q (w 0xbd41c983ed0d9d 0x4d600d8134855b 0x105412889af04d5 0x21c025834d037a) (w 0x12e0438093026a 0x64402b806b09e9 0xccc44e409381f6 0x64620a88ca826b)) (q (w 0xc7c1e780390c95 0xe606d86c3076a 0x44408b85f70e71 0x12c11184588223) (w 0x4d609a8302837b 0xe3a111c0870f05 0x81e02583cd040e 0x208a128c22d024d))))) (q (q (q (q (w 0x7b2170c7c509a6 0x7b602583470c6e 0xc0e55588770ff5 0xe9c2ee823301ad) (w 0xc760258452862f 0xab418781ab04ad 0x20243a08383062e 0x1fec38880dd0fd6)) (q (w 0xd5212bc04b0f8a 0xcbc1a3829f0c6e 0x2843f581b7074a 0x6de02587c51556) (w 0x10d412d825104f9 0x14c12b87d9036e 0x25406e80b30216 0x2aac00286910f3a))) (q (q (w 0xc0c043878311de 0x95c3ec41b78ff6 0x88c3fd8877082e 0x6dc0598aab012a) (w 0x40c02981ec812b 0x197418182cf0752 0x20243a08085061e 0x105c3ec8aab0fd6)) (q (w 0x82416b87c50ff6 0x6dc00880b3012a 0x12c0c140958096 0x60e02582108207) (w 0x28020dbc04b05e9 0x12c20041ed8096 0x32602580c88413 0xc3a108c04b05fd)))) (q (q (q (w 0x12c18942238096 0x95e02584a684a3 0xc6a156c04b0631 0x12c1a142f58096) (w 0xc0e025834685ff 0xd62187c04b0695 0x36c2df43138096 0xc6606d865e862f)) (q (w 0x1ca147c0db051d 0x36c474407381b6 0xc7e06d86208637 0x150a197c0db0b6d) (w 0x12c053433381b6 0xce606d84fa814f 0x4b21a1c04b0725 0x12c301412d81b6))) (q (q (w 0xd2e02583cc868f 0x100a1a6c04b07ad 0x36c268434f8096 0xd6606d8aec86ab) (w 0x1b2a175c04b05d5 0x12c2b6435b8096 0xd7e025842686bb 0x10aa19ac04b0669)) (q (w 0x12c216436381b6 0x39e06d80e686cb 0xb5606d804b05a9 0xada150c04b0541) (w 0x12c1ab42b78096 0x126025804886af 0x1cda038c04b00e1 0x12c1e443678096)))))) (q (q (q (q (q (w 0xdd602587d286e3 0x32a1bdc0db107d 0x12c04140cb8096 0xe2e025848e8107) (w 0xe021c6c04b0929 0x12c1e043818096 0xe46025847e871f 0x2d21c9c04b0aa5)) (q (w 0x36c15440b58096 0x12c24b42a98096 0xd060258340872f 0x8120efc04b03bd) (w 0x992102c0db0096 0x12c01d42658096 0x12c004403b81b6 0x36e02584e68013))) (q (q (w 0xc21d0c04b0a0d 0x12c0be40318096 0x206025808082fb 0x6720aec04b02b9) (w 0x12c109419d8096 0x73e02581ce8427 0x72a07fc04b01fd 0x12c27e41cb8096)) (q (w 0xcde0258336874b 0x2592165c04b0595 0x12c06743b58096 0xede02584f8819f) (w 0x402027c04b009d 0x12c04541018096 0xefe02583be8117 0x302159c04b0565)))) (q (q (q (w 0x12c0d540c18096 0x12e02582848357 0x14d2142c0870ec5 0x9b40ca43c1882e) (w 0xf0e0438676832b 0x1e4a1e4cabf0ba5 0xbc44008707086e 0xf36197831a85e3)) (q (w 0xe1c19985e106f5 0x1cc33f437b8156 0xad40a784bb0902 0xb8c312414f85b6) (w 0x9840b882be856b 0x98619785ba82e3 0x1b7a015c02b0c51 0x1b0a1c3c701021e))) (q (q (w 0x1d343c143cf8752 0xf5e1d781b687ab 0x70421a8a6b0421 0x6426487fa87b7) (w 0xb3a1efc7930ff2 0xac411443e39146 0x114003806c8453 0x2c4420b88950a7a)) (q (w 0x3dc54d89748563 0xac405789af001a 0x105c44a853d008a 0xecc30942b19622) (w 0x1a3413f8523033e 0x70421a833d04b6 0x36407b43ff882e 0x47c45a81d707fe))))) (q (q (q (q (w 0xf0400d8119001a 0x7dc58882b10c5a 0x11402980bd010e 0x105c44a80dd0a7a) (w 0x1c419d80328563 0x36407483eb023e 0x47c458811d1166 0x225406e8045001a)) (q (w 0xce20b853d0782 0x1c608f811d07e9 0x341ffc5171165 0xcc44a853d008a) (w 0xce1588007082e 0x3541de84af0c45 0x277413e81f901ae 0x8b405e853d082e))) (q (q (w 0x1ea019c03301ab 0xbac309867503c6 0x23fc08c83ef0766 0x2254335826f015e) (w 0x14c458825b082e 0x340cf853d008a 0x105c44a827d0502 0x3606a800c80f7)) (q (w 0x35e08d846901ed 0x98c15383f91165 0x35c079826b0382 0x19b445880dd0cd6) (w 0xcc06a807b0466 0x3404381f70562 0x105c44a853d008a 0x1cbc19a88b281af)))) (q (q (q (w 0x2282137c531008a 0x35c12d826f01e6 0x8cc00688b10cda 0x225429e804500f6) (w 0x7dc01982b1082e 0x822006c0d5010e 0x87420b8029074e 0x1c54131843480f7)) (q (w 0x22dc06e807b0f42 0x2004087871680f7 0x341e082b10de6 0x198c174896881af) (w 0x1405e8417112a 0x1ea002c53d0042 0x225407988b70466 0x35c002853d082e))) (q (q (w 0xac401980d5001a 0xb32002c08703ee 0x105c0a1400d833e 0xce29782508043) (w 0xafa038c12300e1 0xb14090841d02e6 0x11ac19c8073057a 0x160c15e407b8a76)) (q (w 0xa5c03d833106ce 0x1a543588221043e 0xbfc111835711c2 0x10540e3407b875a) (w 0x35e588897081ab 0xfb441182570f85 0x43c37580d50fd2 0x42c020807d0e1e))))))) (q (q (q (q (q (q (w 0x43c37580630212 0x6ac1f140418e1e 0x41c3e180dd0606 0x271c020868d0166) (w 0x1e0405f88050e7a 0x1fa41f68005010e 0x1c3c08786eb01aa 0x11b40fd82308083)) (q (w 0x9f441181df12e2 0x8cc2e3887b033e 0xe9c21083ad104e 0x43c37580590082) (w 0x10600280bf0e1e 0x1f63f483ed069e 0x271c47883010d19 0x5c41aa84368287))) (q (q (w 0x35c1728829064e 0x3941f68805006e 0x1fa402c81430f36 0x2b43eb403781aa) (w 0x46436182050c4e 0x42c31687c300a6 0xdc34680850166 0x11941b2833b06d2)) (q (w 0x1afc32088ad0fba 0xb04111830305fe 0x104402873d00fa 0xe9c4e380870f02) (w 0x1640a1879b01ca 0x6dc38780d50fd2 0x3543f4870f07da 0xca43e140378082)))) (q (q (q (w 0xdc37580410686 0xb6c236857a806f 0x1f611985c7033e 0x9f42bc81fb12e1) (w 0x114050868c810b 0x2161198084808b 0x189c44a80290089 0xeb43eb84170a7a)) (q (w 0xdc1d38085104e 0x1160ec8118806f 0x5600a80170695 0x5e01e803f0195) (w 0x55201ec1c10095 0x4cc1618183036a 0x12e1458118807f 0x2162d286390635))) (q (q (w 0x1ee2065c8cf05e9 0x130a06ac1cb071a 0xeac17640d784b6 0xa9424683270752) (w 0x1e343ca83a5058e 0x5820a1c79d0f32 0x556336816301ea 0x5863e080491035)) (q (w 0xbfc4b183d50961 0x5c6198834282c7 0xb741998471063d 0xc9c22b8349067e) (w 0xa94185838d058e 0xc0c32486370222 0x5ce21782f51392 0xe920d5c8dd0115))))) (q (q (q (q (w 0xa2407f41b58bbe 0x174c0378290838f 0x169c41c826d0792 0xa52037c011035e) (w 0x76600881af0b4e 0xb5c04e8863069d 0x1641fe8b1103f7 0x7660ec8011045a)) (q (w 0x402c810103f5 0x10540ec8417010e 0x574067896a8203 0x9f404e825b03f2) (w 0x7dc1168b1107fa 0xd41c4814500b2 0xc40088101010e 0x105420b80870002))) (q (q (w 0x4431804e8063 0x105c018801b010e 0xeb416a4031882a 0x13e237807a806b) (w 0xbc0a481cd01f9 0xe6c248407b8062 0x169c10c81c3094a 0x1ee03d822d0062)) (q (w 0x9c24184a90385 0x169c0d7883900de 0x9e04380110062 0x207c41383270105) (w 0x1be3e487ef105a 0xcec067c3130f91 0x11ec01b81cf06ce 0x218c04e807b05ae)))) (q (q (q (w 0x8b458883fd04fa 0x105c24580590062 0x1ee01881050022 0xd9c19d864103d1) (w 0x218c04e847b0606 0x9c588827d05ae 0x122c02c8031045a 0xc4082807b082e)) (q (w 0x7e41ca896a804f 0x9f4011847308f6 0x9c02c82330712 0x460088031082e) (w 0x105c00881410045 0xf4c3c140118062 0x1dcc3b786fb0f02 0x12340c987c8804f))) (q (q (w 0x4620a80108063 0x16621983170ce1 0x118a03dc4291021 0xc4416409d94b6) (w 0x11141ec40318326 0x8fc0c140fd8886 0x41626e81348203 0xc6205ac0b50fc1)) (q (w 0x4d634a83af0762 0x123420583af0631 0x50607e83270092 0x32420583af06c5) (w 0x1e3429883eb066e 0x1e543d087a30f22 0x51611186bf0cba 0x5760ab84c10935)))))) (q (q (q (q (w 0x55e0ab81750935 0x12341d383e50059 0x92440d402d8492 0xd6a0bac3ad041e) (w 0x4d61118049026a 0x70e14682fb0631 0x25c4074800913f9 0x1e4419b87a2839b)) (q (w 0x766256878c839f 0x34c360833b12a9 0x91438040d38022 0x8ac36741e98f86) (w 0x66c08c41f984aa 0xe8c1a9822883f7 0x7a2104c011073e 0x7a64708651115a))) (q (q (w 0x1e8a020c0410ff1 0xdc3fc42199382 0xcb40e1834e843f 0x16608b80588387) (w 0x27fa08bc3b102e1 0x9c20b8cad102ea 0x2fa080c1330202 0x4e2027c005009e)) (q (w 0x1e8a110c1bb04ba 0x1a540e14229809e 0x1d643c641c38446 0x32c116c7990f22) (w 0x1ee40f487ca8197 0x8c61f2834e83d3 0x1c8c1368a890431 0x9f40d8825b0f3a)))) (q (q (w 0x167428142198502 0x9f211fc7930032 0x37412d810706e6 0x440e084ff0162) (w 0xee01d89828163 0x5fc1bc84751041 0x35c083417f8266 0x60c10e80a904fa)) (q (w 0x60e00881c10eae 0xf840f880a30785 0x46411f821e8147 0x1f9c122870c847f) (w 0x124c7991042 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14362787926),(2,1761313),(3,1474695),(4,481935193277063238),(5,1474699),(6,747786514375157185350312779790),(7,657604719695413264),(8,223),(9,9187293797554407727119),(10,517972787932028935),(11,58830448975883),(12,132506856144992),(13,2072763),(15,130868802688602808906743815),(16,981902925864427635),(17,119861130199154),(19,594281947880438507036421308448),(20,999917878961627271),(21,623994324130717153117175169162),(22,7139990078500473355283763900833824),(23,1139542662825025650),(24,106394622792065170369339424),(25,134698295296056),(26,2515318406800869481699318296141856),(27,15704342625),(28,2121223767992764310939437550431490913023668970109857316870),(29,32702481938029263378989359484063194180006952878114),(30,616528899539132577155192905750),(31,7261870192064704909931283600498710),(32,15704342561),(33,34155954825249060334985233),(34,16711295022),(36,508960090113040416),(37,1058448727105191982),(38,986406528108871734),(39,2535600816101920748825683094159393),(40,7674764365753912246410),(42,121510666362994),(43,9298217485518434066574),(44,4206335084793312657414),(46,3800385095994014294027),(48,119309226369078),(55,614090803668837668365634642007),(56,9298275986130812846194),(57,1824012830304206920),(61,206724829847640),(62,1657461566566441040),(63,1949915),(64,4612231017210728374301),(65,3948067152569081397327),(66,56826809262115181792102282274938617926),(67,183),(68,52178486970851667300211689866326925367),(69,131953609867318),(70,9298212975321669173295),(71,2028471242300489109506482273075206),(72,940939013525403965817992208413),(73,1080993118621753519),(74,16107331696),(75,1666451723256750181),(78,6774874518287027471517301160411215),(79,8338914727845095194738),(81,1139547610090520690),(82,4612167953620597448730),(83,4243215057748501389391),(87,14429937839),(88,94912114339046875116003375),(90,1053962166015328282),(91,1139547607003447410),(93,1080943082922696719),(95,14362001441),(96,517967839459205205),(97,129207382007947),(98,1116995523670302840),(100,563003285842886688),(101,69521278245990073358565398),(103,9150125551345268908114),(104,579423041849184339849221587059),(105,7505108120034717828284770050531426),(106,103371644061172647422779414),(107,851265549442179127),(108,1017933926738837618),(109,544988887064903712),(111,111829881547431942942285874),(112,9335174029561080250482),(113,14429839495),(115,14942272559708702466054),(116,14631207002),(125,16980074671),(126,1657386792058101839),(127,47834259308566),(128,767553956373754371656273543182),(129,1360113478899384334),(130,1139543212648317146),(136,1612415116274950179),(137,199018853261347),(138,203417369329699),(139,544997683828957216),(140,1425454),(141,94018043199622),(142,98416089710726),(143,124804368777350),(144,14905419600110310195234),(145,99515601338502),(146,1135043459901522009),(147,16107602032),(150,255045873156951779398740230154),(154,20605488386034727095325729330670723104),(156,481918149437308975),(157,122057535996039),(158,100954604150796854938796046),(159,72544035498902456233623639),(160,61151627521332319459823603763085172768),(161,479173072761853190307559116605021017817120),(162,41875712444604632033028539821880459296),(164,139102986346610),(165,100954603745421208274419759),(167,500915584819735427168524935864474682204208),(169,102816485367922),(170,74961481332280641000095864),(171,13355924648405873598509),(174,13356005718149585920045),(176,8855473039376483287072),(177,4868357730336064831845895062315120),(179,1058472368484507787),(180,136905640812658),(181,1080990361923018823),(182,8458391237142673787398800298926106),(183,128655344099466),(184,3925396702430273733873000548496425882386432022),(185,313096001362905436555228016659490042208335),(186,58492968992901483835211836577024311318),(187,75264635318068610969821394),(189,9335174015815440072839),(190,8486322008206633984042),(191,3925274199448751257291472777364877342654390304),(192,851265548905308207),(193,1396179110363324454),(194,9335110971469179085005),(195,106390084357094681826557981),(196,8670987648018593210506),(197,14429569159),(198,1859764),(200,15772377263),(201,12987052816778924843040),(202,139104932937909),(203,102816485294194),(204,1053962723422060682),(205,15704907872),(206,4746653355892999837050313785360439),(208,109411771653779054783848495),(210,8634076146574323974227),(211,131407546204387),(213,1117024663346004022),(218,9150666042130733416480),(219,53332488683552),(220,16980402365),(222,57181517660198),(223,1080995317913796655),(225,20605488386034727095325729330939142176),(227,19109680895793069922909884284691103750),(228,102814740168732),(229,517963990832963606),(230,1053962171652374598),(231,76170370253860637745037344),(232,118761685409906),(233,777502516148493557006649458735),(234,102816350888050),(235,837769598330101906),(236,1080966171660525626),(237,950359589014364275),(238,8855274904080005603375),(239,62129386946608),(240,1071983166896627857),(241,136905372786868),(242,921139219441970303187357958226),(243,1053921484755820559),(244,15385719593237354233915),(246,563003285842837578),(247,1139547602573566041),(248,1139547610090717298),(249,134155586650226),(250,1139547609688113266),(251,12214255649),(252,106394327545096192712704032),(253,15704260654),(254,842273197621600371),(255,12550373472),(257,14698070158),(258,30225322453890246868385806),(259,6936868843000473018281953585455155),(260,8523382169133892862102),(261,106394327545127531947933728),(262,131955825172561),(263,103367622153040725921095702),(264,30790016974870),(265,539798078894170690232487960602),(266,1085498914386649202),(267,9335169526510470668403),(268,114854815880927244760866874),(269,819735406262214710),(271,1917034),(272,4612203991212367454255),(273,413),(274,842271545871089778),(275,111830250545370408382062647),(276,343035532861659338089386875817615025258529),(277,12987070831177367224352),(278,846820508149446098104359534614),(280,121502545084448),(283,1135043460169924701),(284,12080775184),(285,2072672),(286,15705333875),(287,747786514375157180950052077623),(288,136903762043084),(289,122058341474443),(290,940939013525403961419945697309),(291,1080943080641011759),(292,7708172398804795278959499056865382),(293,1135043453593067613),(294,71032878246906568029356166),(295,1058448728514551943),(299,508960090381549647),(303,138544975421518),(304,247603725516224686323537100806),(306,4612194978516896579613),(307,1135039055009685597),(309,986390583378493498),(312,463901001343385614),(313,8191192134475335221306),(314,16711622791),(315,139104933027954),(316,138554908295352),(317,1076480170192453778),(321,837748702038147105),(322,1474614),(323,61484056442545548688442607980019204146),(327,1805998431794724936),(329,569519521498012310903213572211),(330,130853964742831),(332,130853964734606),(333,1474731),(334,1121527161515540655),(336,563013732679901276),(337,120410684416114),(340,2332742054721878788405404268511246),(342,432),(343,16980582641),(345,37783175023969513712836634),(346,13355924648407215857675),(347,37783396483986388673036367),(349,102816485163122),(353,108202661326189092844003375),(355,100949475365906288218857546),(356,8523418199580178825330),(357,563012083009683516),(359,1585320401323098192),(360,1117012560395837527),(361,1085495067505197165),(362,2515318406800869481699318296150048),(363,16107307089),(364,111225787599529898594918445),(368,100954161428880808236154894),(371,9335174029561080512725),(372,1515655),(375,15436898419),(376,114857251103395487123505244),(378,420),(379,55497419007054343473973257905663180870),(380,8338928240844812271730),(382,9298276030116244635762),(383,416),(385,428),(386,1515659),(387,70729060313450380912541810),(388,67103426741923787801411699),(389,12618036865563303231567),(390,106394770402072395923513376),(391,424),(393,481935743771099215),(397,1747451636638908488),(398,517964540790104090),(407,1751918947952836614),(410,563013731606028348),(414,481917599077490714),(416,4612231007314721300560),(417,53332220182560),(419,563012083009781840),(422,63779392733266),(423,53332488618016),(424,59485062437019639940397353020015870024),(428,14942425704640249831496),(430,563012083009585200),(431,26391433527334),(432,119859250438202),(435,544988887400505424),(438,109417084915129649931599914),(440,747788327911460538984306098190),(442,563013732679901244),(443,8338910223695174844530),(444,8855473083357954695207),(445,454633859523945113938808465196839636058135),(446,827014676889565655717609332750),(447,136904768463029),(448,747768377314694175176274599974),(450,1474588),(451,79171347398689),(453,549711571813366815253273509910),(455,1134986277444845600),(456,1117024657037000736),(457,11437373171306787553299),(459,32342566095827116572925966),(460,127008090284167),(462,1121520564580032626),(464,9150566898610857443360),(466,1080966171056357408),(473,463901001410535438),(474,11142315338119445266446),(475,9150566962938931265568),(476,6899902032168378056819),(477,1135026965347975264),(479,981886978717335584),(480,14429593735),(481,12483715218),(482,14698029195),(485,6899902034917157068915),(486,247613398103517339262421909510),(487,136129065503743931046655107892832507150342),(488,6936818041062712983666),(491,544988887400488992),(493,517946396431826966),(494,9298276030114432434290),(495,70729023199253961954942993),(496,1139547610090455154),(504,1099009712664731762),(506,9298276030114096889970),(509,1761295),(511,6641485471255133995041),(515,34760565381070958293868591),(517,12987052816778052313120),(518,9298212975317508284491),(519,1139547610761625714),(529,3579078221850168524829),(530,11142315338119512449038),(536,194620672491619),(537,194621209395299),(538,517946946456313882),(539,14020088505352482938909),(540,15705358563),(541,563012631691485213),(557,12322888959833724805134),(562,12765583798204147130397),(565,13577366650333038387277),(569,136903694655602),(571,136904768397426),(574,3383355),(579,297137347494716228791800496162),(580,1135026959375114318),(581,1753174),(582,12987016787981905813536),(590,3800385093794521276433),(591,916146359718113035512695078962),(607,481918149437284378),(613,71031291772857637833588850),(617,12322906976431257542670),(618,34714767716475112885402438281566097306805923577890),(619,986406525491798130),(620,108202698242195238399959087),(621,886401642377635721902182555727),(630,1117012562409136157),(631,109412029908202684592807978),(632,963229180482502800010052812884),(633,108203325485551235583762470),(635,7261682063565781206096727329161263),(640,37783396502000237560561704),(645,99517547561103),(648,747748125482682656079890096145),(649,120410952835168),(650,16980050016),(651,98965710970913),(653,139097885384737),(657,15772475614),(658,16711639221),(661,747786514375139103323181146126),(670,1761422),(677,13577366650333239574576),(679,14899396747),(680,11437499272096421175318),(683,8634112156672665083962),(684,999917878961684627),(688,12765628834750780792858),(695,1058448728716075162),(696,1116992773280178230),(697,1035947767908229147),(699,9150666051479267565734),(708,8634112154473641828406),(712,1071952929722867854),(714,1974447),(717,1139547609688113333),(718,1080959577744998449),(738,3481969),(739,2039984),(740,3547451),(742,14430126169),(745,8781704123664945242278),(749,136353804615769),(751,1117010367815032890),(752,1504253408134668358),(753,3187043),(754,122057535996043),(761,124523824041336581714018383),(762,3547439),(767,3547447),(770,1080992561818869838),(775,279806791223248854758038175773),(777,1035908187906162790),(788,76171182144862932320731270),(789,100949475365906288218857486),(790,122057535963281),(795,3514703),(796,3187027),(800,3514715),(802,16040247435),(804,3514711),(806,111829881506892948957519927),(807,16175161566),(808,3416411),(813,1080944184179867760),(818,9298212975316300472413),(822,1116972981198831736),(833,3416427),(838,1053922586415644778),(840,1080966725309087856),(844,94905289007684416478355482),(846,842269349062525062),(847,13355924648408021327914),(849,8781708649257892003979),(851,3449203),(853,104581381609640741120475162),(859,12550873212),(871,1080983763846643793),(875,16175128798),(887,1053968764360220768),(892,999918978473607314),(913,12483723322),(915,80273610948686),(919,981864992377716826),(921,1474656),(927,15705268371),(935,16912908412),(937,12765664863547799822362),(943,102816485294234),(945,12215287862),(950,981904030141407378),(983,106390084321065885076414496),(1006,12765583798203610259485),(1007,1085493966248730794),(1057,3383655),(1060,1117019159009239136),(1061,122060220522631),(1073,16913219677),(1077,1139544862251368636),(1083,1080983764853334109),(1085,16174743697),(1094,1540277),(1098,14899929242),(1099,16712007769),(1101,1761434),(1105,3514721),(1112,1134987379708313724),(1113,80273610948704),(1114,837749804301860922),(1115,138550948855988),(1118,14698602643),(1125,15772401839),(1127,3449175),(1129,819735405792378934),(1134,1117010367546597430),(1139,12483764282),(1144,14899699859),(1151,102814740168794),(1152,999901933358727307),(1159,16175161563),(1172,8486484121853924925523),(1174,13208413754460270542886),(1175,16712081553),(1192,8486484158686758821927),(1197,136905574121699),(1200,1035927976296177703),(1203,9297996783845173706886),(1208,15704948842),(1210,120406926213216),(1217,13208332681418425950255),(1219,1071985919098314891),(1223,1666466560019808306),(1238,122057535963271),(1239,14899601543),(1242,120409074057386),(1244,14899962003),(1251,14899355783),(1252,3449191),(1257,6715407572583371096198),(1262,1482928),(1263,131953543463056),(1264,15200662114420969373776),(1268,14898389015),(1274,94905289007702009469853725),(1278,1474638),(1279,1035927975088218151),(1283,13355929156955920621615),(1298,1949911),(1310,122060220252295),(1315,139100771729578),(1316,8486502191235264069766),(1324,16174776465),(1326,981864992377716829),(1327,8781438389294415822982),(1338,995415378779332754),(1339,916177787583101432530488442964),(1343,1630361895557636173),(1344,85221144526906),(1349,100949106403997718168330257),(1355,15503966383),(1357,5387097863744826122273),(1359,138553095626845),(1360,1080963972637270070),(1365,1794195),(1368,15200662114420902264912),(1373,1135033558256771143),(1379,15436513382),(1384,9150620988537844391975),(1385,13651108582381641228307),(1386,16644472952),(1388,122060488958091),(1393,8634112112688173015079),(1395,109412398870107956040917039),(1396,12617900177),(1403,122057535996049),(1404,138551150198960),(1416,2072757)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2571225 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8ac1d384730e45 0x9fa115c7910f46 0x14c0cf81090302 0xab42fa83b506be) (w 0x19b20c0c01102b6 0x166c39142519556 0x12341d387a107ca 0x1e741d281d9026a)) (q (w 0x15fc3ca878d0f32 0xd3a12ac3031146 0x3f417b420d841a 0xea4193848d054a) (w 0x26bc32d425d8756 0x2b1a131c0111556 0x464099826f9622 0x17fc12a81830322))) (q (q (w 0x25d212ac493055a 0x8440548107135a 0x258408c8515043a 0x70415685ff0306) (w 0x4404382550f26 0x22f442586288423 0x60a12ac01109ca 0xa2630988b50266)) (q (w 0x42c1c783a70051 0xa24014c0cd0782 0x46410882ad0bfe 0x33600888bd0322) (w 0x4406680f11129 0xa60088028819b 0xf1406182d70461 0x2084132870c8187)))) (q (q (q (w 0x4cc4ff837901e3 0x33424581430306 0x124c04381910232 0xc0c4518637078e) (w 0x33610882ad0bfe 0x60c4b081910231 0x1e4c15685ff010e 0xa7414040cd819a)) (q (w 0x193a0a1c4dd035e 0x33606681918022 0x62a108c0111195 0x28452440218042) (w 0x8414480c7020e 0x8600882ad0bfe 0x28600889870d45 0x8405080bd0c89))) (q (q (w 0x28617782110232 0x8320c5c0670b21 0x8408c4231953e 0x28606680a08043) (w 0x2f4144c0110a9d 0xe8410986ce8517 0x60a146c08701ba 0x41c054822d02e2)) (q (w 0x228c3248087051a 0x4415685ff0606 0x1e444a8818282e3 0xa3615685ff010e) (w 0xa3404380dd0425 0x2a401e822c8427 0xa341a28213020e 0x1924108811902e2))))) (q (q (q (q (w 0x284008848b0606 0x232c08c403d819a 0x17fc043818312c2 0x1c1a050c011055a) (w 0x2843c940918122 0x2240a2403d807a 0x6bc0a1828104fe 0xbbc08284eb0926)) (q (w 0xab42e485ff09ba 0x22414580208113 0x19042e480908043 0x11f418182ad0d7e) (w 0x843c987e11002 0xf3a010c2ef020a 0x3240f680ad0156 0x73c3d1822d064a))) (q (q (w 0x45418186490f1a 0x24617a86a7068a 0x60c23281330e19 0x25c14683450122) (w 0x19042ff86a70232 0xc0c15682f50112 0xbbc08280210916 0xacc4f480fe8113)) (q (w 0x1eec4008345054a 0x2243c987e10fee 0xf408280210916 0x8600882ef019a) (w 0x36c55589af0cd9 0xf6008818b05ae 0x4408389ad04d5 0x24600885228113)))) (q (q (q (w 0x19418640218042 0x41c08580ed0c52 0x4456c40a18022 0x3361d682508193) (w 0x20ba082c011135d 0x8dc1d681f90092 0x12320a2c0310912 0xdfc13e4171953e)) (q (w 0x62e24281e3045e 0x2f409980890231 0x1e643ce87a109e6 0xcec2e6804883c7) (w 0x38c0ce865b0e4e 0x78c05881190192 0x272415685c90bfe 0x78e010821f05ea))) (q (q (w 0x2a413f818f0215 0x37421a83db04b6 0x16a427480c901a2 0x8439f81e3036a) (w 0xfec269418f8022 0x78e3c8878d03b2 0xfa41f3811706a1 0x1f143e4842f08de)) (q (w 0x27243e087bd0f72 0x2f414941ed85ea 0x31c2ac41f98022 0x38c02483a703f2) (w 0x25432d40c78022 0xf6a063c0e3018e 0xa242f280a901ba 0x8340f680c703f3)))))) (q (q (q (q (q (w 0xe0c0f180b10232 0x17242ff83030c6e 0x31e008821f055a 0xeb424f817302c1) (w 0x6d404b806f0382 0x63c063848b02c6 0xbd4353821f010e 0x2c408c40978042)) (q (w 0x5ce0088176818f 0xf6c1988017011d 0x2a41a181b705e6 0x5cc52483a70482) (w 0x1474071852f0676 0x10bc08c81370a32 0x1f140e080b10306 0x1e343e087bd0e4a))) (q (q (w 0x1a9c15685c90bfe 0x79200bc01105ea 0x15d419d846d068e 0x29da047c55d02e6) (w 0x23c297834d013a 0xc6c14786390d52 0xdbc53f80d30572 0xe940ec848d074e)) (q (w 0x18dc3ca879d0aae 0xbd435383031146 0x441c182ff0d06 0x10bc4c78172811f) (w 0x3240ce86130676 0x73204ec0e3117a 0xb9c0ca8309053e 0xe9c04e8a9f0022)))) (q (q (q (w 0x228c0248327091a 0x27617a86a70606 0x27404a81f90cb5 0x704058811901c6) (w 0x17242ff8017011e 0x8410f8097055a 0x35c06840178022 0x44064886b0e7e)) (q (w 0x14e40af8260811f 0x23c3e5836d02ba 0x146428e852f0692 0x4bc09b849f0232) (w 0x7040588183085e 0x1e343e087bd0e4a 0x1a9c15685c90bfe 0x122c17f868305ea))) (q (q (w 0xb8c00a81c6811f 0x12341d5837b0bc2 0x76415282c70c56 0x1e543cc879d074a) (w 0x44418188a30c6e 0x53a00ac2f51392 0x4240cf805308b6 0xf6c10e80dd0502)) (q (w 0xdbc1d5837b0aa2 0x12419380fd091a 0x17fc18188a30c6e 0x441118695055a) (w 0x58c0648262813b 0x540588119013a 0x5c245808f0222 0x87c04380970aba))))) (q (q (q (q (w 0x272415685c90bfe 0x281a00ac02105ea 0x25840ad8ae70076 0x66c3fb86ef0232) (w 0x1fcc3c987310ff6 0xbd44e4821f010e 0x8400a82ff0d06 0x22541cc826a802b)) (q (w 0xe940da81e3074e 0x4a42bb40178022 0x8f405881830232 0x5c15685c90bfe) (w 0x87c1818637002a 0xe9c03e40178042 0x1a543ce83a503b2 0x2a5c08c403b8446))) (q (q (w 0x17242ff821f0162 0x5c01d8011055a 0x31a00ac0150042 0x172400a87930336) (w 0x8410f82ad0bfe 0x9cc071826a802b 0xd3200bc011117a 0xd3c2af83e5034a)) (q (w 0xc6a01dc0110686 0xdbc2af8a7f09e2 0xbd43538343069e 0xb4a03ec2ff0d06) (w 0xc4436e84990362 0x11b403e83210652 0x5c08c84f71306 0xbd44e48087078e)))) (q (q (q (w 0x1e643ca82ff0d06 0xc0c451840b0aae 0x21c3ef40178706 0xc54006850c80fb) (w 0x260c23683bf0642 0x12dc03e811909ee 0xb7c277849902a2 0x87c04380170f22)) (q (w 0xbd44e482ad0bea 0x1e3400c82ff0d06 0x363d085570f32 0x46405480890f21) (w 0x177c203820f014e 0x1e643d0800d0916 0xc0c324821f0f1a 0x13842e9400d8032))) (q (q (w 0x60c08c8129035e 0x17fc10f800d0162 0xa6a006c2ad0b92 0x5e0d7807d13ba) (w 0x44014826b1129 0xfac18a82a88053 0x122c0148791039e 0x155c3d184071306)) (q (w 0x1e54390878d0f32 0x5c08c82af1392 0x5c08c80b105ea 0x17fc2e4800d0032) (w 0x1b5a006c21f055a 0x1b5c00640298022 0x3600a80210022 0x56016825d0915))))))) (q (q (q (q (q (q (w 0x15fc51280350915 0xf401580a08043 0x228c12a848b1556 0x139404381670606) (w 0x514118848a8057 0x3427280210056 0x1ef43e083031146 0xc6a010c7c90f8a)) (q (w 0x45c16a83af0386 0xd641eb80728057 0x19bc2f1802b08d6 0x46409984590866) (w 0x1f2408b846f0042 0x343e087bd0f8a 0x272411186950926 0x135c51e402185ea))) (q (q (w 0x30c01689b90cb6 0xae00883031146 0x254016c0bd04f5 0xd40a08ac6806b) (w 0x289401580550292 0x1a5418188a30926 0xf3201ec57f0446 0x2ac056836b00ba)) (q (w 0x1ec18581d90646 0xc40ba811102c2 0x1ac432483ad01b6 0x102c17a89c90446) (w 0x1c4202ac3031146 0x1e743f5882f0876 0xac01e807d82e2 0x84408c80550916)))) (q (q (q (w 0x8418188a3001a 0x108c00a84ec807b 0x88c34a86370926 0x228c24683270f42) (w 0x207c41687150606 0x34010803d0722 0xb5c2ce81de802b 0x443fd85131196)) (q (w 0x26bc55588b28043 0x122c26c811902ce 0x443dd87f70042 0x1fec424823b0776) (w 0x21c17a89c9002a 0x2c444fe4015801a 0xf144e3865a8043 0x69c0dc840e807b))) (q (q (w 0x277c45b40558146 0x8cc5558727138e 0x232c06180898022 0x10ec38040978022) (w 0x1f2c04b87b9013b 0x11dc45b40978f1a 0x28611984d908da 0x122c05080f11035)) (q (w 0x46417a89c90056 0x16a402a80971196 0xae008800d002a 0x1f618188a300f9) (w 0x164056803f01fd 0xa94161805d0726 0xab42ff84930266 0x1f201fc2f51392))))) (q (q (q (q (w 0x16a402a80970056 0xae008800d002a 0xe0424585130775 0x1fdc3dd8961007e) (w 0x15401587930ff6 0xab446585f50232 0x3404380150b52 0x193c00885230022)) (q (w 0x2f416440158022 0x5f2015c09f0872 0xbc4fe407d833e 0xb5c193803c812f) (w 0x176c1a1403d8022 0x21c0158097007a 0xf0c05b873f005e 0x3400a802f0e7e))) (q (q (w 0xe9c0e8802c812f 0x289401a89fd0092 0xc9c1d0402d805e 0x122c01889fd10ee) (w 0xbc18188a3005a 0x15422f895a806b 0x442d480a304ee 0x27c04b8034813f)) (q (w 0xbc399800d002a 0x1c0201ac015001a 0x18143e5825f086e 0x92a04bc78d0f96) (w 0xc9c13340a181b6 0xac24580310142 0x88c45186bf012e 0x5401a80870606)))) (q (q (q (w 0x1afc04b402b801a 0xe9c23940318446 0x8cc01e88b70686 0x34015873f0062) (w 0x1e32015c015006a 0x25e17f803183d2 0x28641782450e21 0xd3c24681d90d9e)) (q (w 0xc0c4518641153e 0x88c35f82ad0b92 0x54015821f012e 0x37434c402b806a) (w 0xab438381090b92 0x1cfc1e288b300ca 0x1b9404680110f26 0x1eec400811907be))) (q (q (w 0x87c01a802b0336 0x4cc0c0402b802a 0x1c8c5638119006b 0x87c046cb11002e) (w 0x60204bc0110dae 0x28e043878d13fe 0x2de52c81b115f1 0x9e205ec48b061a)) (q (w 0x228c05e81f30466 0xf0c21c830301b2 0x6404b873f0dae 0x4400680150056) (w 0x74400886f8818f 0x34e54f81b7074e 0xeb416882450e29 0x19042e486bf024a)))))) (q (q (q (q (q (w 0xab411183b7036e 0x34c54f848b0606 0x34e00c8097043e 0x92206bc9f50e19) (w 0x172435f81810266 0x190445181190456 0xc0c00b82ad0446 0x25c06380d30316)) (q (w 0x5410f802b0032 0x7bc1a7400d801a 0x9d40bd40158092 0x234c09a81850f0e) (w 0x148c45e877f05de 0x21c3c184930ef6 0x1dfa015c0110afe 0xac245825d0a46))) (q (q (w 0x30c31b88a30d2a 0x1dcc04583030446 0x1de455087830926 0x441e38087001a) (w 0x1ddc21186fa8057 0x1de4550876f0056 0x1bea015c087001a 0x1e0c3b9877904ca)) (q (w 0xac024c789010e 0x1fa015c00d010e 0x4d43c3409780aa 0x1de42bf877b002a) (w 0x124043877f0f06 0x1de4550802b0a46 0x124c043800d0ee6 0x56008864f0022)))) (q (q (q (w 0x6ec0a381570241 0x13cc14381df00e6 0x6ac2b8846f022e 0x18438e877b0f0e) (w 0xbd435389c90f06 0x1a0c53f808b06de 0x1de4550834f05fe 0x1ce0ca87628057)) (q (w 0x87c3bf85890056 0xa24469402b810e 0x22c0d585710732 0x1cfc0158073010e) (w 0x1bea015c08700c2 0x1dbc01587770c1e 0x1de43c1821f0ee6 0x714197402b810e))) (q (q (w 0x115c18d8287003a 0x29fc46e857108b2 0xd3c1a1803b06de 0x2724030871d0ef6) (w 0x228c20582f50d4e 0x1dfc3bc87870606 0xbfc3418589056a 0x86c028401d8ee6)) (q (w 0xca436d81b1078a 0x82201dc0870642 0xd0c00e88dd0ae2 0x1de439f82170076) (w 0xabc030821f0ee6 0x1f7437d401d810e 0x7401dc77705be 0x1dbc01583030c82))))) (q (q (q (q (w 0x5410f87730ef2 0x12400ec087001a 0x1bea015c087001a 0x12604387870102) (w 0x4b40e28ad30679 0x57415a81810442 0x5c3bf85890232 0x1a9c043877b0316)) (q (w 0x12417f868305ea 0x1dbc00e87890056 0x5410f87730ef2 0xb200ec087001a) (w 0x1e1c06d848b009a 0x21c3bc8aa1013e 0xac01387888057 0x212013c0870ef2))) (q (q (w 0xa940c983f307ee 0x13424588dd0df6 0x19243bf877b078e 0x1b5c18188a30816) (w 0x1dcc01382af0f0e 0xec00880870ef2 0x1de43b783030c82 0xae043821f0ee6)) (q (w 0x10e40f981690509 0x1cfc36b83c3017a 0xac0138779009a 0x5418188a3003a) (w 0x9e0088087001a 0x9c3bb82450df5 0x88c32085c90d7e 0x87c3b78303055a)))) (q (q (q (w 0x5400e802b0f12 0x40a006c087001a 0x1c3402d81a90266 0x5638087110daa) (w 0x1bcc36a82450dc5 0x9e00885a8803b 0x432015c0110215 0x44083402d8022)) (q (w 0x12600881088077 0xbe2026c01111e1 0x444e340518022 0x1ce00885e480c3) (w 0x2bda040c0111201 0x4406840858022 0x2f6008838a8117 0x18b2061c011152d))) (q (q (w 0x4409d40c78022 0x34e008824281a3 0x60a008c0111359 0x17242ff80b115c6) (w 0x11bc27b40d9855a 0x3643ce87990f42 0x36617a89c9010e 0x8e4074832b0105)) (q (w 0x9bc0108971024e 0x6040f383708107 0xc7206dc2ad0bea 0x37418e40e382da) (w 0x3c623784d881d3 0x1e743cc87a10f1a 0x2aac082862881fb 0x5f2083c0c909ca)))))))) (q (q (q (q (q (q (q (w 0xaac123805902b2 0x11bc49684d9037a 0x4cc1c982f51392 0x7a084c2ad0bfe) (w 0xecc02c8077015a 0x1bb402e82c308b6 0xe4c3e2816b0176 0x1bc200fc5ff0266)) (q (w 0x7c08487c90086 0x27241818637055a 0x89c410401f85ea 0x1de3cc881f1252) (w 0x1a3430984db0cd9 0x32408282630e4e 0xbd44e480d90232 0xcac1a341099556))) (q (q (w 0x1c9c346866d08de 0x414131800f1162 0x4cc06d400f8192 0x2724007811901fa) (w 0x462007caab05ea 0xcac00440db835a 0x1bcc3e58abb0fe2 0x1e7405087ea8217)) (q (w 0x1b740ee849c8143 0x4cc0c1810d8f1a 0x23e04787c2822f 0x1e6a085c10b105d) (w 0x14c0244121811a 0x15841cb812581ba 0x462094c7910f36 0x59408c412d89ca)))) (q (q (q (w 0x1ae0358118825f 0x462036c17900d9 0x19c08c406980d2 0x4d60bc81b280cf) (w 0x46209bc17913bd 0xf2c08c413b94be 0x41608281188283 0x4620a3c9d30231)) (q (w 0xfc408c41498312 0x55e14a8118829f 0x4620acc50b0231 0x84408c407380e6) (w 0x206040811882bb 0x4620afc5950231 0x5e4183416195d2 0x216042811882cb))) (q (q (w 0x4620b4c2990231 0x30c08c416b8ade 0x5b60bc83808187 0x462063c0c70231) (w 0x78408c40d181a2 0x5ce265811882e3 0x46202bc0570231 0x5e409f4175849e)) (q (w 0x3160628118827f 0x4620bbc69d0231 0x59c08c417b87a2 0x2be057811882cf) (w 0x462069c0d30231 0x3ec08c417d83fa 0x616126811881f7 0x1672049c0930231))))) (q (q (q (q (w 0x4408c418982f2 0x5560aa81188023 0x2220c7c179047d 0x98c08c408982f2) (w 0x50e0a1811882f3 0x46200bc0170231 0x41c08c40c98192 0x2fe00280be820f)) (q (w 0x40e03c80750205 0x1de0c1813300ed 0x1e4c3d082290f39 0x55a08cc7950e42) (w 0x55e0b080db04da 0x3b409dc0b90275 0x116c02980490056 0x9bc05f815705ae))) (q (q (w 0x2140b880f681db 0xac04c813a81ef 0x2fc22d80530092 0x3dc16b826f0133) (w 0x34181863701da 0x21c09681670042 0x19b4078865a81db 0x2aac588806113fa)) (q (w 0xf455840f1878a 0x19b432d85db1086 0x18411d80f113fa 0x141e28aab1622) (w 0x7a01ec00d017e 0xab408685ff0306 0x4fa00fc133010e 0x2fc043803d0a36)))) (q (q (q (w 0x184a01ec0ed001a 0x3b61e28aab00c2 0x3c6374810f0e19 0x3401e87f701da) (w 0x11bc11185f2807b 0x176c56a812713fa 0x340028b110476 0x95c1f6870c821b)) (q (w 0x206c3f387c1075a 0xf408687f7103e 0xada01ec00d017e 0x1c9c32d866d019a) (w 0x2aac03088b11166 0x34066c3c5017e 0x7c083410d807a 0x124c00680bf021a))) (q (q (w 0xfe4386401f807a 0x20843e083ad04ae 0x7c3fb881f1036 0x7e01e800d017e) (w 0x21c096816701ed 0x1c9402787ca81ef 0x4363de87c50f92 0x2b402f81010409)) (q (w 0x174161844100b2 0x4cc1c982f51392 0x1eea02cc2ad0bfe 0x1dc02c405d821a) (w 0xbd435382ad0bfe 0x3dc16b809880bf 0x17402f812d02ce 0x18dc24980870232)))))) (q (q (q (q (q (w 0x2fc01e801f0606 0xc9c1a0405d801a 0x1f9c41087c100bf 0x1743fb881f1036) (w 0x3405f803d003e 0x218c1b3401f8322 0x1e4c02c87ba807b 0xd0202ec00d017e)) (q (w 0x4b40ab40778206 0x18ac00989dc8133 0x60c3ce878d0e46 0xab42ff802700aa) (w 0x4cc15783030c6e 0x1eec0c1803e8027 0x17fc09980130f26 0x3405f801f055a))) (q (q (w 0x15604c80ed0027 0x116c0298b1102d1 0x4b413780bf0042 0x45a04cc2af05ae) (w 0x5207bc2ad0bfe 0x25c07b86e9021e 0x21c02a8099027e 0xc0c31b82ad0bea)) (q (w 0x7c00680bf055e 0x8bc07180e0802b 0x1e643f38ac70ae6 0x2fc15782ff0026) (w 0x3400f801502ba 0x4c0a181068027 0x2e41354015803e 0x18ac02980490056)))) (q (q (q (w 0x1563c9879d0f1a 0x1540c180590111 0xc0c31b82ad0bfe 0x4cc00683c5017e) (w 0x4c0768493121e 0xe1a044c01f002a 0x15409f80f700b2 0xc0c31b8493010e)) (q (w 0x22400680bf002a 0x3c43fb40158322 0x560068089002a 0x208433780e70565) (w 0x193409981310862 0x3a401d40598306 0x32c3d180a907d6 0xa341a2811500b2))) (q (q (w 0xbd435382ad0bfe 0xb3c236889680b3 0x1e340ec83eb09b2 0x19743cc87910f46) (w 0x22617a89c90446 0x25e3dc809d0f95 0x20843f3843b0e19 0x6440448097007e)) (q (w 0x17201fc49300b2 0x1e4c3fb89610306 0xab42ff8493010e 0x540ae803f02ba) (w 0x3405f801f0026 0x5608480be8027 0xaa00fc0550f31 0x36c03381470172))))) (q (q (q (q (w 0x11bc137403f810e 0x5e456a85db13c2 0x54017803f05ae 0x140af816f0446) (w 0x5600680c90026 0x15600b80cd01d9 0x184a007c00f017d 0x1cfc02a800f020a)) (q (w 0x3240098015002e 0x41454d400f801a 0x3c022873f002b 0x4c00681fb0192) (w 0xfe14d803e801f 0x23a02ac16104da 0x2724043816309b6 0xbc041405985ea))) (q (q (w 0x1bc02a826f00b2 0x7ec10f80bf000a 0x4c006815f001e 0x2a41ed80ca80ab) (w 0x14c024802b01ba 0x840b1832706fa 0x140af8055013e 0x3c181863703f6)) (q (w 0x4c043800d017e 0x36c4ee803e8043 0x1f9c02787ea807f 0x42c16b83410e5a) (w 0x1bc1d6807b007e 0x88c35881fb043e 0x8400b80bf001e 0x28201fc00d0026)))) (q (q (q (w 0xb5c2e3819f0a96 0x5c01f80450216 0x88c35f8695043e 0xbfc32882ad0b92) (w 0x3405f8013001e 0xd4076400f8042 0x5e009800f043e 0x272400b812101f9)) (q (w 0x3c00680bf05ea 0xb6426a40178026 0x25841bc8821064e 0x3640c0803515a2) (w 0x1afc34a8087003e 0x18dc17f86830446 0x272405181110606 0x87c007801705ea))) (q (q (w 0x7e00680bf0026 0x17fc20380b10f31 0xf72010c2ad0b92 0xa04010873f0786) (w 0x5c051801f0362 0x3c21c800d017e 0x46200bc013043e 0x87c007800d006a)) (q (w 0xd436e401f8026 0xfe18186371516 0x17d40c780a301e2 0x3405f8017055a) (w 0x5e009821f001e 0x2b1a022c08d01b1 0x272407e802f006a 0x2fc007804505ea))))))) (q (q (q (q (q (q (w 0x234009821f001a 0x1f9a022c013043e 0x1fdc40f882100be 0x3405f801f1036) (w 0x4a200fc045002e 0xd43c887a307d6 0x1402027c2ff0ca2 0xcd4095869f0982)) (q (w 0x1f9c0c0815b0342 0x13c3cc881f1042 0x7c00c8a5904b6 0x5c17f86830146) (w 0x2fc009821f001e 0x1b7200fc045001a 0x1e843c887a300ee 0xab42fa8133006a))) (q (q (w 0x1d42954055817e 0x1f9c374834100f2 0x1543cc881f1042 0x17d4022801f031e) (w 0x2fc0438017055a 0x4c10f800f001a 0x2c4010878c802f 0xab42e485ff013e)) (q (w 0x1fc49781be803f 0x86009800f002e 0x1e6441080d70fcd 0x1e4c027878c808b) (w 0x17240108045006a 0x3c00b801f055a 0x3405f8013043e 0x56c03e85c6803f)))) (q (q (q (w 0x21c051803f0f32 0x17d400f818f017e 0x3c0068017055a 0x244007c013043e) (w 0x5e061800e8027 0x7e19e80f90271 0x22d2010c0790a21 0x2aac14183c500c2)) (q (w 0x3741b0831c806b 0x1e440e580a90076 0x177c3c98035017e 0xab42ff85c90162) (w 0x5c009821f000a 0xd43c9403f801a 0x7cc1008032806b 0x2b542ed818d003e))) (q (q (w 0xd40c08005070a 0x5c10f873f03ae 0xa40178087001a 0x8c01f8013001e) (w 0x4c0028029005e 0x7e007803f001a 0x7c1e2806100e1 0xbe009803f0e7e)) (q (w 0xbc09b818d07e9 0x1cfc1e1807f09be 0x4c00f803f001e 0x239c10c402f802e) (w 0x1afc3c987910506 0x34009821f0446 0x1c4201fc02f0067 0x1b3c12b856101ca))))) (q (q (q (q (w 0xbc41d683670062 0xbfc32882230d7e 0xab42e481d3007e 0x3405f8013043e) (w 0xbc00f8863002e 0x8405b801c8063 0x218c018801906ce 0x1944017803f03a6)) (q (w 0xbfc35f85f50b92 0x2fc00f8223055a 0x3400b8013043e 0x27c05880348033) (w 0xab42e485ff043e 0x3400b80130032 0x8cc0308966803b 0x4d42e3401f878a))) (q (q (w 0x7439f801f0043 0x4c00c800f0316 0x49425f400f802e 0x9f40cf825b084a) (w 0xab42fa82330b8e 0x740078032803b 0x5c009821f0032 0x3c0fb800c801f)) (q (w 0x2ec170400d810e 0x29d40fa400f8fd6 0x192406a40138eda 0x4c0f840178606) (w 0x6611a800c8027 0x9640a081db0331 0x3200ec00d0ebe 0x9a4006401f82a6)))) (q (q (q (w 0xc6097800c805f 0x32019c2250019 0x3cc006403581ea 0x116077800c807f) (w 0x32027c0eb0019 0x754006405584a6 0x136026800c80b3 0x3202ec8ff0019)) (q (w 0x504006405f873a 0x6600c8a8080df 0x3203ac1490019 0x2040064077948e) (w 0x1ee0e4800c80f3 0x3203ec6910019 0x5ac006407f82ca 0x20e35b800c8103))) (q (q (w 0x32044c2150019 0xaec006408d8772 0x25e0cb800c811f 0x3204cc1730019) (w 0x5d4006405780ae 0x6e00d800c813b 0x3204fc5250019 0x26d400640a1818a)) (q (w 0x2c60bb800c8147 0x3205bc17b0019 0x34c00640af815e 0x3160be800c8177) (w 0x32065c0fb0019 0x61400640cd83fe 0x12e025800c81a7 0x32049c0930019)))))) (q (q (q (q (q (w 0x61c37d400d82aa 0x1d206ac7870f12 0x1d206bc12d130e 0x1be17780d700de) (w 0x1d63e186650919 0x204046809b0075 0x26e01f80310103 0x31404d873f0115)) (q (w 0x512045c0af007e 0x197400080cb02be 0x81a04dc0af0446 0x1eec15280df068a) (w 0x1fdc3f087f9018b 0x233c353809b0ef2 0x22c037800105ea 0x1e454d40d9815e))) (q (q (w 0x2a40638105009a 0x5e0578001002e 0xeb420d8345019d 0x104000801705a2) (w 0x22c057806f01b2 0x1fdc06287e0802f 0xbd446786a7002e 0x1bc06c804103ee)) (q (w 0x5e05780010116 0x59c04c806b0095 0xeb4068800c8097 0x1ac038400d807e) (w 0x2f4054820300f2 0x32c17e82a3001a 0x10e4057800100a2 0x7ec00b803f0096)))) (q (q (q (w 0x3600b803f0096 0x1cfc035815907fd 0x3406480850092 0x3600b803f0096) (w 0x6e402a801f0319 0x35c08f806b00ae 0xc40b3804b009e 0x26a00bc00d002e)) (q (w 0x5e00b81fb001a 0x2840af82d70079 0x2bc00080850092 0x34a00fc0cb001a) (w 0x294393403d813a 0x11406e807b00ba 0x1aac0828051809e 0x218c06e83030c82))) (q (q (w 0x19c015803d0082 0x7c022804f002a 0x3600b80cb001a 0x41400c80731165) (w 0x36043800d009a 0xfc01880810095 0x7439f80b0802f 0x12200ec017007e)) (q (w 0x2c4051401f807e 0x1a40cc80330546 0x5c01f801d003e 0x7605d8032802f) (w 0x5e01f80d1002d 0x23200fc06f0095 0xc601d80b30162 0x254297837500e9))))) (q (q (q (q (w 0xf841bb81f3027a 0xb4019805300ce 0x96c0af80af00f2 0x741bb402d816e) (w 0xc401680af0166 0x88c181865d0c6e 0x5c00f8439001a 0x29743a9401d81a2)) (q (w 0x13c02280dd00ba 0xc0c320802d820a 0x2bc0008017003a 0xd3c03082d68063) (w 0x4c1bb88630066 0x57421c803102be 0x11400b80af001a 0x4a00ec01d009e))) (q (q (w 0xe2009c15d0872 0x2b405582c10182 0x2418986370c82 0x1fe418186ef01fe) (w 0x1de40378345014e 0xa943f087310fe6 0x53a004c7f70f76 0x9c13b801300b2)) (q (w 0x400b801d0012 0x4e006855d015e 0x5c00e801f03f5 0x218c04980b48063) (w 0x57c009803101ba 0x145a009c017003a 0x40048085013e 0x190401680af0aba)))) (q (q (q (w 0x2605780010606 0x7c21c805f0045 0x4c00b8009015e 0x414019401d801a) (w 0xac01e843906ee 0x24057801500ce 0x1140068013002e 0x102004c01d009e)) (q (w 0x1eec008809d014a 0x6438387e11002 0x5c00e80dd0012 0x2604380130196) (w 0x22006c0d50ef1 0x5fc4b040098186 0xbc13e401192a2 0x5608d808c8027))) (q (q (w 0x12401d802500d9 0x760318048802f 0x1c9c32d87af1165 0x1c9a00fc72f1162) (w 0x1ec03e88b104ca 0x9602780450032 0x1eea015c1890a95 0xd3c00887fb02da)) (q (w 0xc0c45188630416 0x4616b82ad0bea 0xae3fd802b0199 0x5404680470091) (w 0x12200ac04d010e 0x54001801700ca 0x64401b40038012 0x1dc3a7802500a2))))))))) (q (q (q (q (w 0x6408e811b0246 0x56001804f008a 0x5400382e90025 0x37418e805c8027) (w 0x1c1408786e2802b 0x1f8200bc0bf063a 0x540308017063a 0xfc43180dd017e)) (q (w 0xe00980030036 0x4e3e5840d0295 0xdda00ac09f0045 0x11401f8033023e) (w 0x10c3e440178006 0x2a00cc81f105a 0x2e0018035011e 0x2232011c5c50055))) (q (q (w 0x21c0084025805e 0x28a008c0090036 0x134001811b0066 0x2c01f803b0172) (w 0x5600180148017 0x228c00f80450039 0x2c02680610606 0xd3c011401f8036)) (q (w 0x218c10f8009061e 0x7c16b801b0016 0x8c04880108047 0x1c2008c00b003e) (w 0x18400a8017003a 0x16002804d0006 0x5340f581a3090d 0xa841ae83ab0226)))) (q (q (q (w 0xb3c16584b9068e 0x3c01583670026 0x18dc45186830b8a 0x87c18182ff061e) (w 0x2fc00484510122 0x2c00282d710c6 0x22007c01b0022 0x6437840138042)) (q (w 0x3c09f801306ce 0x2c431800505ae 0x2400880bf03ee 0x1fa002c01b010e) (w 0xc14041821f00a2 0x24030887b0322 0x1b2007c0050006 0x9c0228089000e))) (q (q (w 0xc004889b0a7a 0x9c40a88096800f 0x1fdc3dd873300b6 0x228c006830d0dca) (w 0x4004801b0606 0x540018029010e 0x14005800f000e 0x9428b87328003)) (q (w 0xf0002 0x0 0x0 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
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
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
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
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h55 h59 h61 h76 h78 h79 h84 h86 h95 h96 h97 h103 h112 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := (R u79 Z724 79)
  have u80 := (R u96 (R u79 (R u76 Z809 76) 79) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2571225 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4140 u112 112),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1343,(R (R Z2378 u78 78) u112 112),Z3585⟩,⟨(R Z403 u80 80),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),Z2671,Z3800⟩,⟨(R u79 Z768 79),(R u98 Z1932 98),Z2898,(R (R Z3949 u78 78) u103 103)⟩,⟨(R Z1153 u55 55),(R u98 Z2163 98),Z3188,Z4045⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4157,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1403,Z2453,Z3641⟩,⟨(R u65 Z450 65),Z1751,Z2727,Z3832⟩,⟨(R u18 (R Z900 u2 2) 18),Z2011,Z2947,Z3985⟩,⟨Z1185,(R Z2220 u123 123),(R u63 Z3236 63),Z4063⟩⟩,⟨⟨(R u65 Z225 65),(R Z1469 u61 61),(R u34 (R u18 Z2551 18) 34),Z3716⟩,⟨(R u76 Z547 76),(R u34 Z1810 34),Z2762,Z3874⟩,⟨(R Z964 u84 84),Z2070,Z2990,Z4009⟩,⟨Z1248,(R u76 Z2265 76),Z3328,(R Z4108 u103 103)⟩⟩,⟨⟨(R Z322 u15 15),Z1509,Z2632,Z3760⟩,⟨Z626,Z1867,(R u127 Z2841 127),Z3907⟩,⟨Z1046,(R Z2112 u97 97),Z3086,Z4027⟩,⟨(R u18 Z1290 18),(R Z2326 u125 125),Z3493,(R Z4124 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4145,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1358,(R u63 Z2388 63),Z3594⟩,⟨(R u1 Z417 1),(R u34 (R u1 Z1668 1) 34),Z2681,Z3810⟩,⟨(R (R (R u79 Z774 79) u80 80) u95 95),(R u98 Z1943 98),(R Z2909 u128 128),(R Z3953 u78 78)⟩,⟨Z1158,(R Z2191 u59 59),(R Z3198 u61 61),Z4049⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4161,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u96 Z1427 96),Z2459,Z3652⟩,⟨Z512,Z1765,Z2733,Z3847⟩,⟨Z917,Z2020,(R (R Z2961 u123 123) u125 125),Z3995⟩,⟨Z1192,Z2224,(R (R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127) u128 128),(R Z4085 u112 112)⟩⟩,⟨⟨(R u65 Z233 65),Z1478,(R u98 (R u82 Z2577 82) 98),Z3722⟩,⟨Z554,(R u98 Z1826 98),Z2776,Z3881⟩,⟨(R u18 Z974 18),Z2080,Z2995,Z4013⟩,⟨Z1264,Z2294,Z3339,(R Z4112 u103 103)⟩⟩,⟨⟨(R u79 Z340 79),(R u96 Z1527 96),(R Z2645 u123 123),Z3764⟩,⟨Z638,Z1886,(R Z2855 u103 103),Z3912⟩,⟨Z1069,(R u34 Z2119 34),(R Z3093 u59 59),Z4031⟩,⟨(R u18 Z1303 18),Z2331,Z3517,Z4128⟩⟩⟩,⟨⟨⟨⟨Z88,Z4149,Z88,Z88⟩,(R Z1367 u59 59),(R u63 Z2399 63),Z3604⟩,⟨(R u1 Z426 1),(R u98 Z1735 98),(R Z2699 u84 84),Z3817⟩,⟨(R u18 (R u1 Z833 1) 18),Z1959,Z2920,(R Z3957 u78 78)⟩,⟨Z1167,Z2197,Z3220,Z4055⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4165,(R u76 Z172 76),(R u76 Z172 76)⟩,(R u76 Z1436 76),Z2511,Z3682⟩,⟨(R (R Z534 u12 12) u15 15),Z1780,(R Z2750 u125 125),Z3858⟩,⟨Z934,Z2028,Z2966,(R Z3999 u112 112)⟩,⟨(R u96 Z1228 96),Z2240,(R u63 Z3269 63),Z4095⟩⟩,⟨⟨(R (R (R Z298 u66 66) u78 78) u86 86),(R Z1494 u95 95),Z2594,Z3735⟩,⟨Z558,(R u98 Z1837 98),Z2782,Z3885⟩,⟨Z1023,Z2089,Z3003,Z4017⟩,⟨Z1274,(R Z2302 u61 61),Z3417,Z4116⟩⟩,⟨⟨Z358,(R u63 Z1566 63),Z2653,Z3774⟩,⟨(R u79 Z659 79),(R (R Z1901 u97 97) u103 103),Z2878,Z3916⟩,⟨(R u18 Z1083 18),(R u34 Z2134 34),Z3112,Z4036⟩,⟨(R u82 Z1322 82),Z2341,Z3540,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4153,(R u1 Z102 1),(R u1 Z102 1)⟩,(R (R Z1392 u95 95) u123 123),Z2446,Z3633⟩,⟨(R u65 Z443 65),(R u98 Z1740 98),(R (R Z2721 u55 55) u61 61),Z3828⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z1979 u55 55),(R (R Z2934 u59 59) u61 61),Z3981⟩,⟨(R Z1179 u95 95),Z2211,(R (R Z3225 u125 125) u128 128),Z4059⟩⟩,⟨⟨(R u1 Z205 1),Z1452,(R Z2537 u97 97),Z3697⟩,⟨(R u79 (R u76 Z543 76) 79),Z1799,Z2755,Z3863⟩,⟨Z938,(R (R Z2059 u103 103) u112 112),Z2972,Z4005⟩,⟨Z1239,(R u76 Z2253 76),Z3318,(R Z4104 u103 103)⟩⟩,⟨⟨Z307,(R (R Z1499 u95 95) u125 125),(R (R Z2616 u55 55) u59 59),Z3741⟩,⟨(R (R u76 Z616 76) u80 80),Z1852,(R Z2804 u86 86),Z3900⟩,⟨Z1037,Z2102,Z3016,Z4023⟩,⟨Z1283,Z2313,Z3458,Z4120⟩⟩,⟨⟨Z373,(R u96 (R (R Z1653 u80 80) u95 95) 96),Z2664,Z3789⟩,⟨Z674,(R u34 Z1911 34),(R Z2884 u55 55),(R Z3943 u78 78)⟩,⟨Z1129,(R u98 Z2154 98),(R (R Z3120 u123 123) u128 128),(R Z4041 u112 112)⟩,⟨(R u82 Z1331 82),Z2345,Z3574,(R Z4136 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4142,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1347,(R (R Z2379 u78 78) u112 112),Z3589⟩,⟨(R Z404 u80 80),(R (R u96 (R Z1658 u80 80) 96) u128 128),Z2673,Z3803⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R u98 Z1936 98),Z2901,(R Z3950 u78 78)⟩,⟨(R Z1154 u55 55),Z2170,Z3194,Z4046⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4158,(R u65 Z117 65),(R u65 Z117 65)⟩,(R (R Z1420 u12 12) u32 32),Z2456,Z3642⟩,⟨(R u65 Z452 65),Z1752,Z2729,Z3833⟩,⟨(R u82 Z903 82),Z2013,Z2948,Z3986⟩,⟨Z1186,(R Z2221 u123 123),(R u63 Z3246 63),Z4064⟩⟩,⟨⟨(R u65 Z226 65),(R Z1470 u61 61),(R u34 (R u18 Z2557 18) 34),Z3718⟩,⟨(R u76 Z548 76),(R u34 Z1811 34),Z2763,Z3875⟩,⟨(R Z966 u84 84),Z2074,Z2991,Z4010⟩,⟨Z1251,(R u76 Z2269 76),Z3333,(R Z4109 u103 103)⟩⟩,⟨⟨(R u79 Z328 79),Z1510,Z2633,Z3761⟩,⟨Z627,Z1868,(R u127 Z2843 127),Z3908⟩,⟨Z1063,(R Z2114 u97 97),Z3087,Z4028⟩,⟨(R u18 Z1293 18),(R Z2328 u125 125),Z3495,Z4125⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4146,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1363 u59 59),(R u63 Z2390 63),Z3595⟩,⟨(R u1 Z421 1),(R u34 (R u1 Z1669 1) 34),Z2690,Z3813⟩,⟨(R (R (R u79 Z775 79) u80 80) u95 95),(R u98 Z1948 98),(R Z2910 u128 128),(R Z3954 u78 78)⟩,⟨Z1161,(R Z2193 u59 59),(R Z3199 u61 61),Z4051⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4162,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u76 Z1430 76),Z2460,Z3661⟩,⟨Z528,Z1766,Z2738,Z3848⟩,⟨Z922,Z2021,(R Z2963 u125 125),Z3996⟩,⟨(R Z1208 u32 32),Z2228,(R u63 Z3265 63),Z4088⟩⟩,⟨⟨(R u65 Z237 65),Z1479,(R u98 (R u82 Z2583 82) 98),Z3725⟩,⟨(R u79 Z555 79),(R u98 Z1827 98),Z2778,Z3882⟩,⟨(R u18 Z981 18),Z2083,Z2997,Z4014⟩,⟨Z1265,(R Z2297 u61 61),Z3341,(R Z4113 u103 103)⟩⟩,⟨⟨(R u79 Z343 79),(R u96 Z1530 96),(R Z2646 u123 123),Z3765⟩,⟨(R u79 Z656 79),Z1888,Z2859,Z3913⟩,⟨(R Z1070 u86 86),(R u34 Z2122 34),(R Z3094 u59 59),Z4032⟩,⟨(R u18 Z1306 18),Z2332,Z3536,Z4129⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4150,(R u1 Z99 1),(R u1 Z99 1)⟩,(R Z1388 u95 95),(R u127 Z2420 127),Z3613⟩,⟨(R u65 Z434 65),(R u98 Z1736 98),Z2700,Z3823⟩,⟨(R u18 (R u1 Z836 1) 18),Z1962,Z2922,(R Z3958 u78 78)⟩,⟨Z1174,Z2198,Z3221,(R Z4056 u112 112)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4166,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u96 (R u76 Z1439 76) 96),Z2512,Z3683⟩,⟨(R u79 (R u76 Z539 76) 79),Z1792,(R Z2751 u125 125),Z3859⟩,⟨Z935,Z2031,Z2968,(R Z4000 u112 112)⟩,⟨(R (R Z1231 u84 84) u86 86),(R Z2247 u12 12),(R u63 Z3270 63),Z4097⟩⟩,⟨⟨Z300,(R (R Z1495 u95 95) u125 125),Z2597,Z3737⟩,⟨(R u76 Z599 76),(R u98 Z1839 98),Z2787,Z3886⟩,⟨Z1025,Z2091,Z3004,Z4018⟩,⟨Z1277,Z2303,Z3422,Z4117⟩⟩,⟨⟨Z361,(R u63 Z1568 63),Z2654,Z3784⟩,⟨(R u79 Z660 79),Z1905,(R Z2880 u55 55),Z3917⟩,⟨(R u18 Z1087 18),(R u98 Z2145 98),Z3117,(R Z4038 u103 103)⟩,⟨(R u82 Z1323 82),Z2342,Z3542,(R Z4133 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4154,(R u1 Z103 1),(R u1 Z103 1)⟩,(R (R Z1393 u95 95) u123 123),Z2448,Z3635⟩,⟨(R u65 Z446 65),(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3829⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1982 u55 55),(R (R Z2935 u59 59) u61 61),Z3982⟩,⟨(R Z1180 u95 95),(R Z2217 u123 123),(R (R Z3226 u125 125) u128 128),Z4060⟩⟩,⟨⟨(R u1 Z207 1),Z1453,(R Z2538 u97 97),Z3703⟩,⟨(R u79 (R u76 Z544 76) 79),(R u34 Z1800 34),Z2756,Z3866⟩,⟨Z960,Z2064,Z2977,Z4006⟩,⟨Z1242,Z2257,Z3323,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨Z310,Z1500,(R (R Z2619 u55 55) u59 59),Z3756⟩,⟨(R (R u76 Z617 76) u80 80),Z1854,(R Z2805 u86 86),Z3901⟩,⟨Z1038,Z2103,Z3017,Z4024⟩,⟨Z1285,Z2320,Z3488,Z4121⟩⟩,⟨⟨Z385,(R (R u96 (R Z1654 u95 95) 96) u128 128),Z2665,Z3791⟩,⟨Z675,(R u34 Z1916 34),Z2886,(R Z3944 u78 78)⟩,⟨Z1130,(R u98 Z2157 98),(R (R Z3122 u123 123) u128 128),Z4042⟩,⟨(R u82 Z1332 82),Z2361,Z3575,(R Z4137 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4143,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1353,Z2382,Z3591⟩,⟨Z406,(R u34 (R u1 Z1663 1) 34),Z2678,Z3806⟩,⟨(R (R u79 Z772 79) u80 80),(R u98 Z1937 98),(R Z2906 u128 128),(R Z3951 u78 78)⟩,⟨(R Z1155 u55 55),Z2172,Z3196,Z4047⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4159,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u96 Z1421 96),Z2457,Z3644⟩,⟨(R (R Z483 u2 2) u12 12),Z1763,Z2730,Z3835⟩,⟨(R u82 Z914 82),Z2016,(R (R Z2959 u123 123) u125 125),(R Z3993 u103 103)⟩,⟨Z1188,(R Z2222 u123 123),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1471 u61 61),(R u34 (R u18 Z2560 18) 34),Z3719⟩,⟨(R u79 Z550 79),(R u34 Z1813 34),Z2767,Z3878⟩,⟨(R Z967 u84 84),Z2076,Z2992,Z4011⟩,⟨Z1254,(R Z2270 u112 112),Z3335,(R Z4110 u103 103)⟩⟩,⟨⟨(R u79 Z331 79),(R Z1521 u32 32),(R Z2641 u123 123),Z3762⟩,⟨Z628,Z1875,(R u127 Z2847 127),(R Z3909 u112 112)⟩,⟨Z1064,(R Z2115 u97 97),Z3091,Z4029⟩,⟨(R u18 Z1297 18),Z2329,Z3496,Z4126⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4147,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1364 u59 59),(R u63 Z2394 63),Z3596⟩,⟨(R u1 Z423 1),(R u34 Z1719 34),(R Z2696 u84 84),Z3814⟩,⟨(R (R u79 Z776 79) u95 95),(R u98 Z1949 98),(R Z2911 u128 128),(R Z3955 u78 78)⟩,⟨Z1162,(R Z2195 u59 59),(R Z3200 u61 61),(R Z4053 u103 103)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4163,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u96 (R u76 Z1432 76) 96),Z2488,Z3668⟩,⟨Z532,Z1768,(R Z2747 u125 125),Z3849⟩,⟨Z924,Z2025,(R (R Z2964 u123 123) u125 125),Z3997⟩,⟨(R u96 Z1216 96),Z2229,(R u63 Z3266 63),Z4091⟩⟩,⟨⟨(R u65 Z238 65),Z1481,(R u98 (R u82 Z2586 82) 98),Z3726⟩,⟨(R u79 Z556 79),(R u98 Z1828 98),Z2779,Z3883⟩,⟨(R u18 Z983 18),Z2086,Z2998,Z4015⟩,⟨Z1268,(R Z2299 u61 61),Z3349,Z4114⟩⟩,⟨⟨(R Z349 u103 103),(R u96 Z1539 96),Z2647,Z3771⟩,⟨(R u79 Z657 79),Z1898,Z2871,Z3914⟩,⟨(R Z1072 u86 86),(R u34 Z2125 34),(R Z3096 u59 59),Z4033⟩,⟨(R u82 Z1316 82),Z2333,Z3538,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4151,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1389 u95 95) u123 123),(R u127 (R u79 Z2424 79) 127),Z3620⟩,⟨(R u65 Z437 65),(R u98 Z1737 98),Z2710,Z3826⟩,⟨(R u18 (R u1 Z838 1) 18),Z1965,Z2932,(R Z3959 u78 78)⟩,⟨(R Z1176 u95 95),Z2200,Z3223,Z4057⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),Z4167,(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,Z1447,Z2513,Z3684⟩,⟨(R u76 Z541 76),(R (R Z1794 u97 97) u103 103),(R Z2752 u125 125),Z3860⟩,⟨Z936,Z2053,Z2969,Z4002⟩,⟨Z1235,(R Z2249 u12 12),(R u63 Z3272 63),Z4099⟩⟩,⟨⟨Z303,(R (R Z1496 u95 95) u125 125),Z2598,Z3738⟩,⟨(R (R u76 Z612 76) u80 80),(R u98 Z1840 98),Z2793,(R Z3896 u78 78)⟩,⟨Z1027,Z2093,Z3007,Z4020⟩,⟨Z1280,Z2307,Z3427,Z4118⟩⟩,⟨⟨Z362,(R u63 Z1571 63),Z2655,Z3786⟩,⟨Z664,(R u34 Z1906 34),(R Z2881 u55 55),(R Z3941 u78 78)⟩,⟨(R u18 Z1089 18),(R u98 Z2148 98),(R (R Z3118 u123 123) u128 128),Z4039⟩,⟨(R u82 Z1325 82),Z2343,Z3543,(R Z4134 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4155,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1394,Z2450,Z3637⟩,⟨(R u65 Z447 65),(R u98 (R (R Z1745 u66 66) u97 97) 98),(R (R Z2724 u55 55) u61 61),Z3830⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1983 u55 55),(R (R Z2938 u59 59) u61 61),Z3983⟩,⟨(R Z1181 u95 95),Z2218,(R (R Z3227 u125 125) u128 128),Z4061⟩⟩,⟨⟨(R u1 Z211 1),Z1455,(R Z2539 u97 97),Z3704⟩,⟨(R u79 (R u76 Z545 76) 79),(R u34 Z1801 34),Z2757,Z3868⟩,⟨Z961,Z2065,Z2978,Z4007⟩,⟨Z1245,(R u76 Z2258 76),Z3325,(R Z4106 u103 103)⟩⟩,⟨⟨Z316,Z1507,(R (R Z2620 u55 55) u59 59),Z3758⟩,⟨Z618,Z1855,(R u127 Z2834 127),Z3902⟩,⟨Z1039,Z2106,Z3071,(R Z4025 u112 112)⟩,⟨Z1286,(R Z2323 u125 125),Z3489,Z4122⟩⟩,⟨⟨(R Z400 u80 80),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),Z2666,Z3794⟩,⟨Z694,(R u34 Z1917 34),Z2892,(R Z3945 u78 78)⟩,⟨Z1141,(R u98 Z2158 98),(R Z3123 u128 128),Z4043⟩,⟨(R u82 Z1334 82),Z2363,Z3577,(R Z4138 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4144,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1355,(R u63 Z2385 63),Z3593⟩,⟨(R u1 Z415 1),(R u34 (R u1 Z1666 1) 34),Z2679,Z3808⟩,⟨(R (R (R u79 Z773 79) u80 80) u95 95),(R u98 Z1942 98),(R Z2907 u128 128),(R (R Z3952 u78 78) u112 112)⟩,⟨Z1156,Z2179,Z3197,Z4048⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4160,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u96 (R u76 Z1426 76) 96),Z2458,Z3651⟩,⟨(R (R Z510 u66 66) u78 78),Z1764,Z2732,Z3837⟩,⟨(R (R (R u82 (R Z916 u66 66) 82) u84 84) u86 86),Z2019,(R (R Z2960 u123 123) u125 125),(R Z3994 u103 103)⟩,⟨Z1189,Z2223,(R u127 Z3260 127),Z4081⟩⟩,⟨⟨(R u65 Z232 65),(R Z1473 u61 61),(R u34 (R u18 Z2561 18) 34),Z3721⟩,⟨(R u79 Z551 79),Z1824,Z2768,Z3880⟩,⟨(R u18 Z971 18),Z2077,Z2994,Z4012⟩,⟨Z1262,Z2276,Z3337,(R Z4111 u103 103)⟩⟩,⟨⟨(R u79 Z334 79),(R Z1526 u32 32),(R Z2642 u123 123),Z3763⟩,⟨Z637,Z1877,(R u127 Z2850 127),Z3911⟩,⟨Z1065,Z2117,(R Z3092 u59 59),Z4030⟩,⟨(R u18 Z1299 18),Z2330,Z3500,Z4127⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4148,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1366 u59 59),(R u63 Z2396 63),Z3602⟩,⟨(R u1 Z424 1),(R u34 (R Z1729 u2 2) 34),(R Z2697 u84 84),Z3816⟩,⟨Z792,(R u98 Z1950 98),Z2912,(R Z3956 u78 78)⟩,⟨Z1165,(R Z2196 u59 59),(R Z3201 u61 61),Z4054⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4164,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u96 Z1433 96),Z2499,Z3680⟩,⟨(R (R Z533 u12 12) u15 15),Z1770,(R Z2748 u125 125),Z3854⟩,⟨Z926,Z2026,Z2965,Z3998⟩,⟨(R u96 Z1217 96),Z2235,(R u63 Z3267 63),Z4093⟩⟩,⟨⟨(R u65 Z239 65),Z1490,(R u98 (R u82 Z2587 82) 98),Z3733⟩,⟨(R u79 Z557 79),(R u98 Z1836 98),Z2781,Z3884⟩,⟨(R u18 Z985 18),Z2088,Z3001,Z4016⟩,⟨Z1273,(R Z2300 u61 61),Z3390,(R Z4115 u112 112)⟩⟩,⟨⟨Z353,(R (R Z1551 u78 78) u86 86),Z2652,Z3773⟩,⟨(R u79 Z658 79),(R (R Z1900 u97 97) u103 103),Z2872,Z3915⟩,⟨(R Z1074 u86 86),(R u34 Z2128 34),Z3111,Z4034⟩,⟨(R u82 Z1319 82),Z2339,Z3539,Z4131⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4152,(R u1 Z101 1),(R u1 Z101 1)⟩,(R (R Z1390 u95 95) u123 123),(R u127 (R u79 Z2427 79) 127),Z3632⟩,⟨(R u65 Z440 65),(R u98 Z1739 98),Z2719,Z3827⟩,⟨(R u18 (R u1 Z840 1) 18),Z1971,(R (R Z2933 u59 59) u61 61),(R Z3960 u78 78)⟩,⟨(R Z1177 u95 95),Z2207,(R (R Z3224 u125 125) u128 128),Z4058⟩⟩,⟨⟨Z194,Z1450,Z2525,Z3686⟩,⟨(R u76 Z542 76),(R (R Z1795 u97 97) u103 103),Z2753,Z3861⟩,⟨Z937,(R (R Z2058 u103 103) u112 112),Z2971,Z4004⟩,⟨Z1236,Z2252,Z3317,(R Z4103 u103 103)⟩⟩,⟨⟨Z304,(R (R Z1497 u95 95) u125 125),(R (R Z2615 u55 55) u59 59),Z3739⟩,⟨(R (R u76 Z614 76) u80 80),(R u98 Z1841 98),(R Z2802 u86 86),Z3899⟩,⟨Z1032,Z2096,Z3015,(R Z4022 u103 103)⟩,⟨Z1282,Z2309,Z3428,Z4119⟩⟩,⟨⟨Z372,(R u96 Z1643 96),Z2656,Z3787⟩,⟨(R Z669 u78 78),(R u34 Z1910 34),(R Z2883 u55 55),(R Z3942 u78 78)⟩,⟨(R u18 Z1094 18),(R u98 Z2151 98),(R (R Z3119 u123 123) u128 128),Z4040⟩,⟨(R u82 Z1329 82),Z2344,Z3547,(R Z4135 u112 112)⟩⟩⟩,⟨⟨⟨⟨Z113,Z4156,Z113,Z113⟩,Z1398,Z2452,Z3639⟩,⟨(R u65 Z449 65),Z1746,(R (R Z2726 u55 55) u61 61),Z3831⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1984 u55 55),Z2946,Z3984⟩,⟨Z1182,(R Z2219 u123 123),(R u63 Z3235 63),Z4062⟩⟩,⟨⟨(R u1 Z212 1),Z1464,Z2541,Z3706⟩,⟨(R u76 Z546 76),(R u34 Z1802 34),Z2761,Z3873⟩,⟨Z962,Z2067,Z2989,Z4008⟩,⟨Z1247,(R u76 Z2259 76),Z3327,(R Z4107 u103 103)⟩⟩,⟨⟨Z319,Z1508,Z2621,Z3759⟩,⟨Z624,Z1866,(R u127 Z2837 127),(R Z3906 u103 103)⟩,⟨Z1043,Z2109,Z3085,Z4026⟩,⟨Z1288,(R Z2325 u125 125),Z3491,Z4123⟩⟩,⟨⟨(R Z401 u80 80),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),Z2670,Z3799⟩,⟨(R u79 Z761 79),(R u34 Z1922 34),Z2897,(R Z3947 u78 78)⟩,⟨(R Z1151 u55 55),(R u98 Z2160 98),Z3177,Z4044⟩,⟨Z1341,(R (R Z2377 u78 78) u112 112),Z3579,(R Z4139 u112 112)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
